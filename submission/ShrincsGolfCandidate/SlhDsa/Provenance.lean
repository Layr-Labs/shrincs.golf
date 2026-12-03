/-!
# Vendored SLH-DSA construction

Source: https://github.com/Verified-zkEVM/VCVio/tree/25f26bfee60d6700644eb1a69f091091948f15da/HashSig/SLHDSA
This is the existing lake-manifest revision, not a dependency upgrade.

The submission import allowlist does not expose HashSig. These source modules are
included as ordinary, kernel-checked ShrincsGolfCandidate modules without changing the
verifier or trust policy. Their Apache-2.0 copyright headers are preserved.

Only transformations: remove the `module` header and `@[expose] public section` / `public section`,
change `public import` to `import`, and redirect HashSig.SLHDSA imports to
ShrincsGolfCandidate.SlhDsa. Declaration bodies and proofs are unchanged.

This construction proves honest signing/verification correctness. The upstream
Security module explicitly does not provide the aggregate EUF-CMA theorem; it is
not included here and no such theorem is inferred from correctness.

Source-file and transformed-file SHA-256 digests:

* Address.lean
  source: b0f3199bd2c002201468d43bf0c6c09ee7fbbb741a445938bd0c03636368f0c6
  local:  b1c7233f70674ca3a94d7c0ea17c5a3d87ae2ee88c7b061700789f0d2080ea21
* Codec.lean
  source: 30d69b38c9b5e77f61653e7fd559e76c28b1f038c2c4636b77ff49305ef9f16c
  local:  ec089b2e5916aca62c9d2f4e6610f9fe5104ef1ebf3ca103eedbc90d34cd50e0
* Concrete/FIPS.lean
  source: 117e60609cb3d09ab464523b511bd1c67dcfc2bc243912cf950b594c8e5fefda
  local:  957666d96f7e9a58a64a670f576f8c3cb33d3140f3ac56d59b9211d1054b2d49
* Concrete/Keccak.lean
  source: 83c8765a45063dcf3eb923d6d01305bd0725c464390a66e365f67634c4463825
  local:  ed98b041375bc68188b16abf2c91ec0d61a4ba0b43191dc20a34d2115044b211
* Concrete/Sha2.lean
  source: 20780dee0e167c201117a40106dff56582bcfe9fc5dd1452f790fc2368191396
  local:  2d80848e9a52b4970fdabaec627607e8004cce0c361b57ba27be9f7f15538a8c
* Encoding.lean
  source: 01122067ea47dc74027735c6ef089b5988f5591d69a2df1f82762559f6f02a5e
  local:  1971a94f844dc5733bb3acbc9f4e7b5cd3fd4447c5fdc82e6f670248dd69ef2c
* EncodingLemmas.lean
  source: af547ddaba633d07f38c3debab9f483158cb799cf1d4e5c8466236e4b1c10083
  local:  d9bbad577d66639d761ee144c85002a1019580cb0ea2e3b9aae896bd9cec72c0
* FipsParams.lean
  source: fb508b0071d8426ea6a42fa93c8440e894a9fd3b6d4f73dbf2bafb9467fef0b9
  local:  85e8fa0167d861086a07e53711e8ff949bcaa72772804b86f2326ea4ff649997
* Fors.lean
  source: 3926c61b8c1af1c3ca20386bd35121182975b27895fe5abae46975bdad8b6761
  local:  a26dbfbb477087810c4c72b6e5bdc7e2f80555a57190bbd70cd5b85bfc4b6668
* GeneralScheme.lean
  source: 57b031bcd909e38a961b68a0aba6b172862703df2f62b18d351318794e6b944e
  local:  6f7a5f58d5b75311b55b85e32cc8ffb0d5c5767b9fcc48805e4a7599bd9d87fa
* Hypertree.lean
  source: 65878405b344d5b229edd04d037a6ad00772708e80b9dcfd7c9d0aaa3e1b0ec7
  local:  652a6984658ac29c4c5865d7498747450e95c704855e963a9f3d623fce2c6eda
* HypertreeGeneral.lean
  source: cfa70130cefac7bab59f6be7adac159d8e9b2278da5f2b9ffec624437227083f
  local:  9fa724e7de4aea2bc7439d78675b537a25b33601cf4bb4b33bda5590eaac7fc7
* Oracle.lean
  source: 993d549916b09c932e4d9ad4876667b4270913d5a98417833f21061f8121275a
  local:  c8206655934a2ab90b0861efb873e65c824e1ba5d87273b7b8ae9cf152fc8d9e
* Params.lean
  source: fd2b8aeee2d14082676a53cc1da72423c806fffafbfe05349c17061cc0dfa814
  local:  0b3ab4a300c25cdd0d62a5cb029a1fb4f6086e78833042e4f9e25afc54e98ed0
* Position.lean
  source: 2043dd3373032c13b44d552ad6b31530f886de9a5f6979720cf9e69161383b1d
  local:  f56823a32b5925339c42ef83fbc3c1f7b8e6b9c14c65d5b24e98caf1480ec39a
* Primitives.lean
  source: 92ff9baee1dd5c906da52cbf5294896033bfc21bd935c8bdf308b3f934250726
  local:  53e39153f3baea15410292a18d6363d148b1b0ab721238b00cf82ab5df98df90
* Scheme.lean
  source: d65bcfaf94ee7b3ef36790762452a5e0d1eee9eb1629d920460d3a1079ee446f
  local:  1c5c1f24f7de7da9c5088b1bd018d3aa4f5ab757cbbfc062e587bed9083ebbab
* Wots.lean
  source: 4399015e0b5347d9feb646a39c3ae0d8d9d807acc921363d6be408b820e5bed6
  local:  bd60efe8268823c2ef1ef56dbaf25a8818707cff7c4f234e251f95ffef73e64b
* WotsChecksum.lean
  source: 6ad14877bff07a878621555c41fa8dbb8fa2ef2cbcd5418983a58e7aef040a4f
  local:  134a8f09423dabdfef34a3392dc3b8bf88e95b447d021a71a9c67f4672023d61
* WotsEncoding.lean
  source: db2d0bb8035311731df92b48b5ed9c3ec0a21b2573705d7b8e6cc302caf2adbe
  local:  eee1060732c6e04a8f3c103697cf9392a2742fb2615a4c4c7e932f111a5d75ca
* WotsInjectivity.lean
  source: 0df2f82e48cf2278c2916daeed6a7a8b711a192cdf8c6d24012800279c10ff20
  local:  a71c1edf3bdaefd8ab27c8e4a26bffc6331bfdc05d56dcdd53861f7efdbe50ac
* Xmss.lean
  source: 9de328effc162b37f84c2e2ee33637d9f92c98d1658c671920252da19ca7848a
  local:  40fe5b1545645e43dbbcf1288f838800da4e405395a40fcb8091c627190c5ba8

-/
