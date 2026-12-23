//! Real bodies of the 8 primitives, for the known-answer tests of hpke-spec. Each function
//! follows the contract of the original `hacspec_cryptolib` at `50f1ca61` (track C appendix,
//! section 9), with x25519-dalek for X25519 and RustCrypto crates for P-256, HMAC-SHA256 and
//! the AEADs. The error codes are those of the original. One known difference: `aes-gcm`
//! rejects an AAD or a message above its limit of about 2^36 bytes, where the original
//! computes a result. The tests stay far below that size.
use super::*;

const CRYPTO_ERROR: CryptoError = 1;
const HKDF_ERROR: CryptoError = 2;
const MAC_FAILED: CryptoError = 5;
const UNSUPPORTED_ALGORITHM: CryptoError = 6;

fn seq(b: Vec<u8>) -> ByteSeq {
    Seq::from_vec(b)
}

/// At most 32 big-endian bytes, left-padded with zeros to 32. Panics on a longer input,
/// as the original does.
fn p256_repr(x: &DhSk) -> p256::FieldBytes {
    assert!(x.len() <= 32, "P-256 scalar longer than 32 bytes");
    let mut repr = p256::FieldBytes::default();
    repr[32 - x.len()..].copy_from_slice(&x.b);
    repr
}

/// The scalar of `x` modulo the group order `n`, as `P256Scalar::from_byte_seq_be` computes it.
fn p256_scalar(x: &DhSk) -> p256::Scalar {
    use p256::elliptic_curve::ops::Reduce;
    <p256::Scalar as Reduce<p256::U256>>::reduce_bytes(&p256_repr(x))
}

/// `X || Y` of an affine P-256 point, or `None` for the identity.
fn p256_xy(p: p256::ProjectivePoint) -> Option<ByteSeq> {
    use p256::elliptic_curve::sec1::ToEncodedPoint;
    let e = p.to_affine().to_encoded_point(false);
    match (e.x(), e.y()) {
        (Some(x), Some(y)) => Some(seq([x.as_slice(), y.as_slice()].concat())),
        _ => None,
    }
}

pub fn secret_to_public(g: &NamedGroup, x: &DhSk) -> CryptoByteSeqResult {
    match g {
        NamedGroup::X25519 => {
            let k: [u8; 32] = x.b.as_slice().try_into().unwrap();
            Ok(seq(x25519_dalek::x25519(k, x25519_dalek::X25519_BASEPOINT_BYTES).to_vec()))
        }
        NamedGroup::Secp256r1 => {
            p256_xy(p256::ProjectivePoint::GENERATOR * p256_scalar(x)).ok_or(CRYPTO_ERROR)
        }
        _ => Err(UNSUPPORTED_ALGORITHM),
    }
}

pub fn ecdh(g: &NamedGroup, x: &DhSk, y: &DhPk) -> CryptoByteSeqResult {
    match g {
        NamedGroup::X25519 => {
            let k: [u8; 32] = x.b.as_slice().try_into().unwrap();
            let u: [u8; 32] = y.b.as_slice().try_into().unwrap();
            Ok(seq(x25519_dalek::x25519(k, u).to_vec()))
        }
        NamedGroup::Secp256r1 => {
            use p256::elliptic_curve::sec1::FromEncodedPoint;
            if y.len() != 64 {
                return Err(CRYPTO_ERROR);
            }
            let e = p256::EncodedPoint::from_untagged_bytes(y.b.as_slice().into());
            let p: Option<p256::AffinePoint> = Option::from(p256::AffinePoint::from_encoded_point(&e));
            match p {
                Some(p) => p256_xy(p256::ProjectivePoint::from(p) * p256_scalar(x)).ok_or(CRYPTO_ERROR),
                None => Err(CRYPTO_ERROR),
            }
        }
        _ => Err(UNSUPPORTED_ALGORITHM),
    }
}

pub fn valid_private_key(g: &NamedGroup, bytes: &DhSk) -> bool {
    match g {
        NamedGroup::X25519 => bytes.len() == 32,
        NamedGroup::X448 => bytes.len() == 56,
        NamedGroup::Secp256r1 => {
            // A scalar in [1, n - 1]: the 32 bytes encode a value below n, and not 0.
            use p256::elliptic_curve::PrimeField;
            bytes.len() == 32
                && Option::<p256::Scalar>::from(p256::Scalar::from_repr(p256_repr(bytes)))
                    .map_or(false, |s| s != p256::Scalar::ZERO)
        }
        _ => false,
    }
}

pub fn parse_public_key(g: &NamedGroup, bytes: &DhPk) -> Result<DhPk, CryptoError> {
    match g {
        NamedGroup::X25519 | NamedGroup::X448 => Ok(bytes.clone()),
        NamedGroup::Secp256r1 => Ok(seq(bytes.b[1..].to_vec())),
        _ => Err(UNSUPPORTED_ALGORITHM),
    }
}

type HmacSha256 = hmac::Hmac<sha2::Sha256>;

fn hmac_sha256(key: &[u8], parts: &[&[u8]]) -> Vec<u8> {
    use hmac::Mac;
    let mut m = <HmacSha256 as Mac>::new_from_slice(key).unwrap();
    for p in parts {
        m.update(p);
    }
    m.finalize().into_bytes().to_vec()
}

pub fn hkdf_extract(ha: HashAlgorithm, k: &Key, salt: &Key) -> CryptoByteSeqResult {
    match ha {
        HashAlgorithm::SHA256 => Ok(seq(hmac_sha256(&salt.b, &[&k.b]))),
        _ => Err(UNSUPPORTED_ALGORITHM),
    }
}

pub fn hkdf_expand(ha: HashAlgorithm, k: &Key, info: &ByteSeq, len: usize) -> CryptoByteSeqResult {
    match ha {
        HashAlgorithm::SHA256 => {
            if len > 255 * 32 {
                return Err(HKDF_ERROR);
            }
            let n = (len + 31) / 32;
            let mut out = Vec::new();
            let mut t = Vec::new();
            for i in 1..=n {
                t = hmac_sha256(&k.b, &[&t, &info.b, &[i as u8]]);
                out.extend_from_slice(&t);
            }
            out.truncate(len);
            Ok(seq(out))
        }
        _ => Err(UNSUPPORTED_ALGORITHM),
    }
}

pub fn aead_encrypt(a: &AeadAlgorithm, k: &AeadKey, iv: &AeadIv, msg: &ByteSeq, aad: &ByteSeq) -> CryptoByteSeqResult {
    use aes_gcm::aead::{Aead, KeyInit, Payload};
    if let AeadAlgorithm::Aes256Gcm = a {
        return Err(UNSUPPORTED_ALGORITHM);
    }
    let p = Payload { msg: &msg.b, aad: &aad.b };
    let n = aes_gcm::Nonce::from_slice(&iv.b);
    let r = match a {
        AeadAlgorithm::Aes128Gcm => aes_gcm::Aes128Gcm::new_from_slice(&k.b).unwrap().encrypt(n, p),
        AeadAlgorithm::Chacha20Poly1305 => {
            chacha20poly1305::ChaCha20Poly1305::new_from_slice(&k.b).unwrap().encrypt(n, p)
        }
        AeadAlgorithm::Aes256Gcm => unreachable!(),
    };
    r.map(seq).map_err(|_| CRYPTO_ERROR)
}

pub fn aead_decrypt(a: &AeadAlgorithm, k: &AeadKey, iv: &AeadIv, ct: &ByteSeq, aad: &ByteSeq) -> CryptoByteSeqResult {
    use aes_gcm::aead::{Aead, KeyInit, Payload};
    if let AeadAlgorithm::Aes256Gcm = a {
        return Err(UNSUPPORTED_ALGORITHM);
    }
    let p = Payload { msg: &ct.b, aad: &aad.b };
    let n = aes_gcm::Nonce::from_slice(&iv.b);
    let r = match a {
        AeadAlgorithm::Aes128Gcm => aes_gcm::Aes128Gcm::new_from_slice(&k.b).unwrap().decrypt(n, p),
        AeadAlgorithm::Chacha20Poly1305 => {
            chacha20poly1305::ChaCha20Poly1305::new_from_slice(&k.b).unwrap().decrypt(n, p)
        }
        AeadAlgorithm::Aes256Gcm => unreachable!(),
    };
    r.map(seq).map_err(|_| MAC_FAILED)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(s: &str) -> ByteSeq {
        Seq::from_hex(s)
    }

    /// A P-256 private key of `n + 1` acts as the scalar 1, as in the original.
    #[test]
    fn p256_scalar_reduces_mod_n() {
        let n1 = hex("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632552");
        let one = hex("0000000000000000000000000000000000000000000000000000000000000001");
        let g = NamedGroup::Secp256r1;
        assert_eq!(secret_to_public(&g, &n1), secret_to_public(&g, &one));
        assert!(!valid_private_key(&g, &n1));
        assert!(valid_private_key(&g, &one));
    }

    /// HKDF-Expand with SHA-256 returns error 2 above `255 * 32` bytes, also for `usize::MAX`.
    #[test]
    fn hkdf_expand_length_limit() {
        let prk = Seq::new(32);
        let info = Seq::new(0);
        assert_eq!(hkdf_expand(HashAlgorithm::SHA256, &prk, &info, 255 * 32).map(|r| r.len()), Ok(8160));
        assert_eq!(hkdf_expand(HashAlgorithm::SHA256, &prk, &info, 255 * 32 + 1), Err(HKDF_ERROR));
        assert_eq!(hkdf_expand(HashAlgorithm::SHA256, &prk, &info, usize::MAX), Err(HKDF_ERROR));
    }

    /// AES-256-GCM returns error 6 before any length check.
    #[test]
    fn aes256_unsupported_first() {
        let e = Seq::new(0);
        assert_eq!(aead_encrypt(&AeadAlgorithm::Aes256Gcm, &e, &e, &e, &e), Err(UNSUPPORTED_ALGORITHM));
        assert_eq!(aead_decrypt(&AeadAlgorithm::Aes256Gcm, &e, &e, &e, &e), Err(UNSUPPORTED_ALGORITHM));
    }

    /// `from_hex` rejects a sign character.
    #[test]
    #[should_panic(expected = "bad hex digit")]
    fn from_hex_rejects_sign() {
        let _ = hex("+1");
    }
}
