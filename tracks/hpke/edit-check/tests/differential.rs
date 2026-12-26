//! Differential tests for the two source edits in `tracks/hpke/real-work`.
//!
//! `orig` is hpke-rs at e1a4b12d (the upstream clone). `edit` is the copy that track C
//! translates. The two differ in two places:
//!
//! 1. `kdf.rs`: `labeled_expand` takes `label: &str` in place of `label: &'static str`.
//! 2. `dh_kem.rs`: the rejection-sampling loop of `derive_key_pair` for the P-curves and
//!    secp256k1 leaves with `break Ok(..)` / `break Err(..)` and a `?` after the loop, in
//!    place of `break PrivateKey(..)` and a `return Err(..)` inside the loop.
//!
//! Each test but `shared_crates_are_identical` runs the same public call on both crates and
//! checks that the results are equal: the same bytes on success, the same error on failure.
//! `shared_crates_are_identical` checks that the two trees have the same trait crate and
//! provider. A mock provider drives
//! the loop of edit 2 through every exit, including the error exit that a real provider
//! reaches with negligible probability.

use std::cell::RefCell;

use hpke_rs_crypto::{
    error::Error,
    types::{AeadAlgorithm, KdfAlgorithm, KemAlgorithm},
    HpkeCrypto,
};
use hpke_rs_rust_crypto::HpkeRustCrypto;

// ---------------------------------------------------------------------------------------
// Inputs

/// SplitMix64, so that the inputs are the same on every run without a `rand` dependency.
struct Gen(u64);

impl Gen {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next() as u8).collect()
    }

    fn bytes_upto(&mut self, max: usize) -> Vec<u8> {
        let n = self.len(max);
        self.bytes(n)
    }

    fn len(&mut self, max: usize) -> usize {
        (self.next() % (max as u64 + 1)) as usize
    }
}

/// The KEMs with a loop in `derive_key_pair` that RustCrypto supports, and X25519.
const KEMS: [KemAlgorithm; 4] = [
    KemAlgorithm::DhKemP256,
    KemAlgorithm::DhKemP384,
    KemAlgorithm::DhKemK256,
    KemAlgorithm::DhKem25519,
];

const KDFS: [KdfAlgorithm; 3] = [
    KdfAlgorithm::HkdfSha256,
    KdfAlgorithm::HkdfSha384,
    KdfAlgorithm::HkdfSha512,
];

const AEADS: [AeadAlgorithm; 3] = [
    AeadAlgorithm::Aes128Gcm,
    AeadAlgorithm::Aes256Gcm,
    AeadAlgorithm::ChaCha20Poly1305,
];

const MODES: [u8; 4] = [0, 1, 2, 3];

fn hpke_orig<C: HpkeCrypto + 'static>(
    mode: u8,
    kem: KemAlgorithm,
    kdf: KdfAlgorithm,
    aead: AeadAlgorithm,
) -> orig::Hpke<C> {
    orig::Hpke::new(mode.try_into().unwrap(), kem, kdf, aead)
}

fn hpke_edit<C: HpkeCrypto + 'static>(
    mode: u8,
    kem: KemAlgorithm,
    kdf: KdfAlgorithm,
    aead: AeadAlgorithm,
) -> edit::Hpke<C> {
    edit::Hpke::new(mode.try_into().unwrap(), kem, kdf, aead)
}

/// A key pair as bytes, or the error as text. Both crates define their own `HpkeError`,
/// so the test compares the `Debug` output.
type Keys = Result<(Vec<u8>, Vec<u8>), String>;

fn derive_orig<C: HpkeCrypto + 'static>(kem: KemAlgorithm, ikm: &[u8]) -> Keys {
    hpke_orig::<C>(0, kem, KdfAlgorithm::HkdfSha256, AeadAlgorithm::Aes128Gcm)
        .derive_key_pair(ikm)
        .map(|kp| {
            let (sk, pk) = kp.into_keys();
            (sk.as_slice().to_vec(), pk.as_slice().to_vec())
        })
        .map_err(|e| format!("{e:?}"))
}

fn derive_edit<C: HpkeCrypto + 'static>(kem: KemAlgorithm, ikm: &[u8]) -> Keys {
    hpke_edit::<C>(0, kem, KdfAlgorithm::HkdfSha256, AeadAlgorithm::Aes128Gcm)
        .derive_key_pair(ikm)
        .map(|kp| {
            let (sk, pk) = kp.into_keys();
            (sk.as_slice().to_vec(), pk.as_slice().to_vec())
        })
        .map_err(|e| format!("{e:?}"))
}

// ---------------------------------------------------------------------------------------
// Setup

#[test]
fn shared_crates_are_identical() {
    // `orig` uses the trait crate and the provider of real-work. That is only sound if the
    // two trees have the same files there.
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    for dir in ["traits", "rust_crypto_provider"] {
        let a = root.join("hpke-rs").join(dir);
        let b = root.join("real-work").join(dir);
        let status = std::process::Command::new("diff")
            .args(["-r", "-x", "target", "-x", "Cargo.lock"])
            .arg(&a)
            .arg(&b)
            .status()
            .expect("run diff");
        assert!(status.success(), "{} and {} differ", a.display(), b.display());
    }
}

// ---------------------------------------------------------------------------------------
// Real provider

/// Edit 2 and edit 1 (`labeled_expand` with the labels "candidate" and "sk"), with RustCrypto.
#[test]
fn derive_key_pair_matches() {
    let mut g = Gen(1);
    for kem in KEMS {
        for _ in 0..500 {
            let ikm = g.bytes_upto(96);
            let a = derive_orig::<HpkeRustCrypto>(kem, &ikm);
            let b = derive_edit::<HpkeRustCrypto>(kem, &ikm);
            assert_eq!(a, b, "{kem:?}, ikm {ikm:02x?}");
        }
    }
}

/// Edit 1 on the key schedule (`labeled_expand` with the labels "key", "base_nonce", "exp"
/// and, in `export`, "sec"), with valid and invalid PSK inputs. In the Base and Auth modes,
/// each case has the empty PSK inputs that these modes need with probability at least one
/// half. The test fails if a mode has no case where both sides succeed.
#[test]
fn key_schedule_matches() {
    let mut g = Gen(2);
    let mut ok = [0usize; 4];
    for mode in MODES {
        for kdf in KDFS {
            for aead in AEADS {
                for _ in 0..40 {
                    let ss = g.bytes(32);
                    let info = g.bytes_upto(64);
                    let (psk, psk_id) = if (mode == 0 || mode == 2) && g.next() % 2 == 0 {
                        (Vec::new(), Vec::new())
                    } else {
                        (g.bytes_upto(40), g.bytes_upto(40))
                    };
                    let msg = g.bytes_upto(100);
                    let aad = g.bytes_upto(20);
                    let kem = KemAlgorithm::DhKem25519;

                    let a = hpke_orig::<HpkeRustCrypto>(mode, kem, kdf, aead)
                        .key_schedule(&ss, &info, &psk, &psk_id)
                        .map_err(|e| format!("{e:?}"));
                    let b = hpke_edit::<HpkeRustCrypto>(mode, kem, kdf, aead)
                        .key_schedule(&ss, &info, &psk, &psk_id)
                        .map_err(|e| format!("{e:?}"));
                    match (a, b) {
                        (Ok(mut a), Ok(mut b)) => {
                            ok[mode as usize] += 1;
                            assert_eq!(a.export(&info, 64).unwrap(), b.export(&info, 64).unwrap());
                            let ca = a.seal(&aad, &msg).map_err(|e| format!("{e:?}"));
                            let cb = b.seal(&aad, &msg).map_err(|e| format!("{e:?}"));
                            assert_eq!(ca, cb);
                        }
                        (Err(a), Err(b)) => assert_eq!(a, b),
                        (a, b) => panic!("one side failed: {:?} / {:?}", a.err(), b.err()),
                    }
                }
            }
        }
    }
    for mode in MODES {
        assert!(ok[mode as usize] > 0, "mode {mode}: no case where both sides succeed");
    }
}

/// Both edits on the whole receiver path: derive the keys, decapsulate, schedule, open
/// and export, in all four modes.
#[test]
fn setup_receiver_matches() {
    let mut g = Gen(3);
    for kem in KEMS {
        for mode in MODES {
            for kdf in KDFS {
                for _ in 0..10 {
                    let aead = AEADS[(g.next() % 3) as usize];
                    let ikm_r = g.bytes(32);
                    let ikm_e = g.bytes(32);
                    let ikm_s = g.bytes(32);
                    let info = g.bytes_upto(32);
                    let psk = g.bytes(32);
                    let psk_id = g.bytes(8);
                    let ct = { let n = 16 + g.len(32); g.bytes(n) };
                    let with_psk = mode == 1 || mode == 3;
                    let with_auth = mode == 2 || mode == 3;

                    let run_orig = || -> Result<(Vec<u8>, String), String> {
                        let h = hpke_orig::<HpkeRustCrypto>(mode, kem, kdf, aead);
                        let r = h.derive_key_pair(&ikm_r).map_err(|e| format!("{e:?}"))?;
                        let e = h.derive_key_pair(&ikm_e).map_err(|e| format!("{e:?}"))?;
                        let s = h.derive_key_pair(&ikm_s).map_err(|e| format!("{e:?}"))?;
                        let mut ctx = h
                            .setup_receiver(
                                e.public_key().as_slice(),
                                r.private_key(),
                                &info,
                                with_psk.then_some(&psk[..]),
                                with_psk.then_some(&psk_id[..]),
                                with_auth.then_some(s.public_key()),
                            )
                            .map_err(|e| format!("{e:?}"))?;
                        let exp = ctx.export(b"x", 32).map_err(|e| format!("{e:?}"))?;
                        let open = format!("{:?}", ctx.open(b"", &ct));
                        Ok((exp, open))
                    };
                    let run_edit = || -> Result<(Vec<u8>, String), String> {
                        let h = hpke_edit::<HpkeRustCrypto>(mode, kem, kdf, aead);
                        let r = h.derive_key_pair(&ikm_r).map_err(|e| format!("{e:?}"))?;
                        let e = h.derive_key_pair(&ikm_e).map_err(|e| format!("{e:?}"))?;
                        let s = h.derive_key_pair(&ikm_s).map_err(|e| format!("{e:?}"))?;
                        let mut ctx = h
                            .setup_receiver(
                                e.public_key().as_slice(),
                                r.private_key(),
                                &info,
                                with_psk.then_some(&psk[..]),
                                with_psk.then_some(&psk_id[..]),
                                with_auth.then_some(s.public_key()),
                            )
                            .map_err(|e| format!("{e:?}"))?;
                        let exp = ctx.export(b"x", 32).map_err(|e| format!("{e:?}"))?;
                        let open = format!("{:?}", ctx.open(b"", &ct));
                        Ok((exp, open))
                    };
                    assert_eq!(run_orig(), run_edit(), "{kem:?} mode {mode} {kdf:?} {aead:?}");
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// Mock provider for the loop of edit 2

/// How the mock answers inside the loop of `derive_key_pair`. `ctr` is the loop counter,
/// read from the last byte of the `info` of the "candidate" expansion.
#[derive(Clone, Default)]
struct Script {
    /// `kdf_expand` fails on these counters (the `if let Ok(..) = candidate` miss).
    expand_fails: Vec<u8>,
    /// `dh_validate_sk` rejects the candidates of these counters.
    validate_rejects: Vec<u8>,
}

thread_local! {
    static SCRIPT: RefCell<Script> = RefCell::new(Script::default());
    static CTR: RefCell<Option<u8>> = const { RefCell::new(None) };
    static TRACE: RefCell<Vec<(&'static str, u8)>> = const { RefCell::new(Vec::new()) };
}

/// RustCrypto, except that it follows `SCRIPT` inside the loop and records the calls.
#[derive(Debug)]
struct Mock;

impl HpkeCrypto for Mock {
    type HpkePrng = <HpkeRustCrypto as HpkeCrypto>::HpkePrng;

    fn name() -> String {
        "Mock".into()
    }
    fn supports_kdf(alg: KdfAlgorithm) -> Result<(), Error> {
        HpkeRustCrypto::supports_kdf(alg)
    }
    fn supports_kem(alg: KemAlgorithm) -> Result<(), Error> {
        HpkeRustCrypto::supports_kem(alg)
    }
    fn supports_aead(alg: AeadAlgorithm) -> Result<(), Error> {
        HpkeRustCrypto::supports_aead(alg)
    }
    fn prng() -> Self::HpkePrng {
        HpkeRustCrypto::prng()
    }
    fn kdf_extract(alg: KdfAlgorithm, salt: &[u8], ikm: &[u8]) -> Result<Vec<u8>, Error> {
        HpkeRustCrypto::kdf_extract(alg, salt, ikm)
    }
    fn kdf_expand(
        alg: KdfAlgorithm,
        prk: &[u8],
        info: &[u8],
        output_size: usize,
    ) -> Result<Vec<u8>, Error> {
        let is_candidate = info.windows(9).any(|w| w == b"candidate");
        if is_candidate {
            let ctr = *info.last().unwrap();
            CTR.with(|c| *c.borrow_mut() = Some(ctr));
            TRACE.with(|t| t.borrow_mut().push(("expand", ctr)));
            if SCRIPT.with(|s| s.borrow().expand_fails.contains(&ctr)) {
                return Err(Error::HpkeInvalidOutputLength);
            }
        }
        HpkeRustCrypto::kdf_expand(alg, prk, info, output_size)
    }
    fn dh(alg: KemAlgorithm, pk: &[u8], sk: &[u8]) -> Result<Vec<u8>, Error> {
        HpkeRustCrypto::dh(alg, pk, sk)
    }
    fn secret_to_public(alg: KemAlgorithm, sk: &[u8]) -> Result<Vec<u8>, Error> {
        HpkeRustCrypto::secret_to_public(alg, sk)
    }
    fn kem_key_gen(
        alg: KemAlgorithm,
        prng: &mut Self::HpkePrng,
    ) -> Result<(Vec<u8>, Vec<u8>), Error> {
        HpkeRustCrypto::kem_key_gen(alg, prng)
    }
    fn kem_key_gen_derand(alg: KemAlgorithm, seed: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Error> {
        HpkeRustCrypto::kem_key_gen_derand(alg, seed)
    }
    fn kem_encaps(
        alg: KemAlgorithm,
        pk_r: &[u8],
        prng: &mut Self::HpkePrng,
    ) -> Result<(Vec<u8>, Vec<u8>), Error> {
        HpkeRustCrypto::kem_encaps(alg, pk_r, prng)
    }
    fn kem_decaps(alg: KemAlgorithm, ct: &[u8], sk_r: &[u8]) -> Result<Vec<u8>, Error> {
        HpkeRustCrypto::kem_decaps(alg, ct, sk_r)
    }
    fn dh_validate_sk(alg: KemAlgorithm, sk: &[u8]) -> Result<Vec<u8>, Error> {
        let ctr = CTR.with(|c| c.borrow().expect("validate before a candidate"));
        TRACE.with(|t| t.borrow_mut().push(("validate", ctr)));
        if SCRIPT.with(|s| s.borrow().validate_rejects.contains(&ctr)) {
            return Err(Error::KemInvalidSecretKey);
        }
        HpkeRustCrypto::dh_validate_sk(alg, sk)
    }
    fn aead_seal(
        alg: AeadAlgorithm,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Error> {
        HpkeRustCrypto::aead_seal(alg, key, nonce, aad, msg)
    }
    fn aead_open(
        alg: AeadAlgorithm,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Error> {
        HpkeRustCrypto::aead_open(alg, key, nonce, aad, msg)
    }
}

type Trace = Vec<(&'static str, u8)>;

/// Run `f` under `script` and return its result with the trace of loop calls.
fn scripted(script: &Script, f: impl FnOnce() -> Keys) -> (Keys, Trace) {
    SCRIPT.with(|s| *s.borrow_mut() = script.clone());
    CTR.with(|c| *c.borrow_mut() = None);
    TRACE.with(|t| t.borrow_mut().clear());
    let r = f();
    (r, TRACE.with(|t| t.borrow().clone()))
}

fn check(kem: KemAlgorithm, ikm: &[u8], script: &Script) -> (Keys, Trace) {
    let a = scripted(script, || derive_orig::<Mock>(kem, ikm));
    let b = scripted(script, || derive_edit::<Mock>(kem, ikm));
    assert_eq!(a, b, "{kem:?}");
    a
}

const LOOP_KEMS: [KemAlgorithm; 3] = [
    KemAlgorithm::DhKemP256,
    KemAlgorithm::DhKemP384,
    KemAlgorithm::DhKemK256,
];

/// The loop leaves with a key at every counter 0..=255: the `break Ok(..)` exit.
#[test]
fn loop_accepts_at_each_counter() {
    let ikm = [7u8; 32];
    for kem in LOOP_KEMS {
        for k in 0..=255u8 {
            let script = Script {
                // Mix the two ways to skip a counter.
                expand_fails: (0..k).filter(|i| i % 3 == 0).collect(),
                validate_rejects: (0..k).filter(|i| i % 3 != 0).collect(),
            };
            let (keys, trace) = check(kem, &ikm, &script);
            assert!(keys.is_ok(), "{kem:?} k={k}: {keys:?}");
            // The loop stopped at k and tried every counter before it once.
            assert_eq!(trace.iter().filter(|(n, _)| *n == "expand").count(), k as usize + 1);
            assert_eq!(trace.last(), Some(&("validate", k)));
        }
    }
}

/// No counter gives a key: the `break Err(..)` exit, which replaces `return Err(..)`.
#[test]
fn loop_fails_after_counter_255() {
    let ikm = [9u8; 32];
    let all: Vec<u8> = (0..=255).collect();
    let scripts = [
        Script { expand_fails: vec![], validate_rejects: all.clone() },
        Script { expand_fails: all.clone(), validate_rejects: vec![] },
        Script {
            expand_fails: all.iter().copied().filter(|i| i % 2 == 0).collect(),
            validate_rejects: all.iter().copied().filter(|i| i % 2 == 1).collect(),
        },
    ];
    for kem in LOOP_KEMS {
        for script in &scripts {
            let (keys, trace) = check(kem, &ikm, script);
            let err = keys.unwrap_err();
            assert!(err.contains("Unable to generate a valid private key"), "{err}");
            let expands: Vec<u8> =
                trace.iter().filter(|(n, _)| *n == "expand").map(|(_, c)| *c).collect();
            assert_eq!(expands, all, "{kem:?}: every counter once, no wrap-around");
        }
    }
}

/// Random scripts and inputs, for both exits and for P-curves and secp256k1.
#[test]
fn loop_random_scripts() {
    let mut g = Gen(4);
    for kem in LOOP_KEMS {
        for _ in 0..300 {
            let ikm = g.bytes_upto(64);
            // Skip a prefix of counters of random length, sometimes all of them.
            let n = if g.next() % 8 == 0 { 256 } else { g.len(20) };
            let mut script = Script::default();
            for c in 0..n {
                if g.next() % 2 == 0 {
                    script.expand_fails.push(c as u8);
                } else {
                    script.validate_rejects.push(c as u8);
                }
            }
            let (keys, _) = check(kem, &ikm, &script);
            assert_eq!(keys.is_err(), n == 256, "{kem:?} n={n}");
        }
    }
}
