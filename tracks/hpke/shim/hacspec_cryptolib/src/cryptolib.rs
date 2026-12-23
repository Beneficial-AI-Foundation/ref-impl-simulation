//! Stand-in for hacspec_cryptolib, restricted to what hpke-spec calls.
//! Every primitive is opaque to Charon (passed with `--opaque hacspec_cryptolib`).
//! Without the `kat` feature, the bodies are `unimplemented!()` and never run. With it, the
//! module `kat` gives real bodies, for the known-answer tests of hpke-spec only.
use hacspec_lib::*;

pub type CryptoError = u8;
pub type CryptoByteSeqResult = Result<ByteSeq, CryptoError>;
pub type Key = ByteSeq;
pub type AeadKey = ByteSeq;
pub type AeadIv = ByteSeq;
pub type DhSk = ByteSeq;
pub type DhPk = ByteSeq;

#[derive(Clone, Copy, PartialEq)]
pub enum NamedGroup {
    X25519,
    X448,
    Secp256r1,
    Secp384r1,
    Secp521r1,
}

#[derive(Clone, Copy, PartialEq)]
pub enum HashAlgorithm {
    SHA256,
    SHA384,
    SHA512,
}

#[derive(Clone, Copy, PartialEq)]
pub enum AeadAlgorithm {
    Chacha20Poly1305,
    Aes128Gcm,
    Aes256Gcm,
}

#[cfg(not(feature = "kat"))]
pub fn secret_to_public(_g: &NamedGroup, _x: &DhSk) -> CryptoByteSeqResult {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn ecdh(_g: &NamedGroup, _x: &DhSk, _y: &DhPk) -> CryptoByteSeqResult {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn valid_private_key(_g: &NamedGroup, _bytes: &DhSk) -> bool {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn parse_public_key(_g: &NamedGroup, _bytes: &DhPk) -> Result<DhPk, CryptoError> {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn hkdf_extract(_ha: HashAlgorithm, _k: &Key, _salt: &Key) -> CryptoByteSeqResult {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn hkdf_expand(_ha: HashAlgorithm, _k: &Key, _info: &ByteSeq, _len: usize) -> CryptoByteSeqResult {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn aead_encrypt(_a: &AeadAlgorithm, _k: &AeadKey, _iv: &AeadIv, _msg: &ByteSeq, _aad: &ByteSeq) -> CryptoByteSeqResult {
    unimplemented!()
}
#[cfg(not(feature = "kat"))]
pub fn aead_decrypt(_a: &AeadAlgorithm, _k: &AeadKey, _iv: &AeadIv, _cip: &ByteSeq, _aad: &ByteSeq) -> CryptoByteSeqResult {
    unimplemented!()
}

#[cfg(feature = "kat")]
mod kat;
#[cfg(feature = "kat")]
pub use kat::*;
