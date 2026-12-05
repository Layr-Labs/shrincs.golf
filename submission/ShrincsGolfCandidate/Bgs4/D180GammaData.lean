import ShrincsGolfCandidate.Bgs4.D180Sel

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-- 61 little-endian pairs of anchor rank and bit position (block size 88, 244 bytes),
    followed by Elias-gamma gaps (1554 bytes, padded to 1808 bytes for 16-byte alignment). The pad dword at
    byte 1800 holds `HMSG_X49_LIM` (read by `bgs_check_hmsg` as `ld t4, 1800(sp)`; never read by the decoder).
    Bits within each byte are read from least to most significant. -/
def d180GammaPacked : Nat := 0x1fffea2ded8000000014d38918024c993cc13200927df792e3defbd7f7f6c41008a0093fde408134a2b03c0fbe42b5d7afafd5747d755d5dafd7423d9312cf3a55024c99436baf5f5fafd0baf975495baff7dc8a9e64ff8220028124f7ef27c124c9f7938703df7efc2d75d7d7ebea3ff55d5dafd7e23df7eedb27e830335d7afdfd1fff5febf5fc8d249d3a74ebf613a6cb3a6bf4ee45279d3dfa304931877bee4ec56baf5f5f5f51bb274d9cd7f84d2cb3cb3be94b2cf3c62f4e6a60093259cc00e8009a596440e189264e4e4f8ef7dc9fbc998d6a003010d42cd8ca02bd590671534f751f7cbaa82345a074b4177bafafd7e8dd9148a967ffc27951339d35ece90ce48810249d32726cbe00884022a9b04ce7f5669b6af69a5ffa0c0110818bffc339ce49f2329ce79677934c9b3cb24fff0c9813df7db8527eababf5f9449a69b3cefe94a58239e53fd2cf39e28f59f1c8900c78524d9e101932143bdf7bfb71dec9f7f790580ccabf7a285baaaad7ebfb9bb22a534f5fb396c45259d3eca02dd7efef3af74d3a6bfe224d2cf24ffe94e73cb24ffa64d9e59a57e8249d022b575ebf790475dd34d95ffb0ce08e69ffa3820418fec6782121f659e7963ffebaebebc823ffebf5575fae6934b3ce59e426960810e3ec081190f6704743f042c2f280094c9a8777bdfbc9f1252ca59e1b024c9943bb5ebebfb98d7bafafd7eb988873650033d250a69ef27a0f03e16152aae142a2a59fd794f977c5a7b2a049f7a6215d7aad7ebea37a4544ce6bfc269a2e74f7658b040128168224129a7bc9e96370041a02760239a5f493db552d3f7ff86072d07d1a023967aa40473ca7fa69b2ce993ff520676bd7ef410b8993a7d7d7b0ce08e49ffd1c102394ff4b3c1090af4e9f38105500cac80184993efef8a329de4f49f03cf8734d76023993e9249c54f327f5620220141ce4bc0433fac04729fd8c679669dfce022860205008f6f011cfd6021c7d404643d9e73cd1bffd75ebf7279d7ba78cfffe2519c10239fa4040871f501190fe704743fdb3cd1cc480493eb5d7afaf208faebd7d7ebf475eebf7f7e1814b5d7afafef3ffebf7afbfd9bb274e9d3afb0922a2673a7ab305408fad7dd7ff5f9d4633c93ffc86704734ffa38239d1ff4b3ce78a3dae249d023fd7eaa275b11219ce59ff6808e7eb011e3d404643d9e08687fffaf5f5e4f1128ce59e7fbc0408fa20f1860fd0e87b3ce243ffafb9393ffffd2339e08e7e901021c7dc321fa1f82161fde4c87e300a49d061264c9e8b40a5a0b5d7afaf63ff5ebd7ebf475eebf7f7f7081dd7266156bfebebf847ffffffebff9ffefbf727ffb2bf5d754bebffa43a04f74f15aebd7d7f47fffff5f5fc8fafba74e9d7ec27b93659d35fa53c6853c9006483093264e93c027bafde823ebaf5f5fde9c93dd7d7c9e4f10261d575ebebfbc5fafbee4fffe9bb274e9d3afe4fb93a74e4ebe2809274a08ebffffd7ebc5dd93a74d7f909269673cd3ff4a58239649ff4c9e966cd2bea9bbdee411ad7fd7d7f79ffe4e9d35ff11269608e69fa652c11cf29fd2cf047347d9e73c0877009264c910e4993ef24f009eebf7a085d75ebd7f793997957d7f7f7ea008e92a555f5fac47764c9d3dffaa124e9e69c9ff934d365993efb414d023ebaf7dff5ea28ce734fffc70472cffa3820438fb19679e48fff89249608fffafad7f62094670433ffe3820408fac0478f501190f67822a1fffffff5fde75934b2c93fff8e081023e901023c7a808c87f023a1ece561e206baf78eb5d7afafe11ffaf5f5fafee75e55d5ddfbd1016f490475affff5fac8eec993a75fecd249d3cb3beb49a6898234f7f205b5f73ce97b264ffff5ca339cb3ffc102195e901021c7d8cf04443ffc4f49608ffeb34f5dd121c11cafbc0428e883dc0a1d9e08e87ffe4c91792cc4d1e39fef010a3e60c60dd07e08587fc9a69b2bffc94b020473f441e3a60fa0fc2c3ebfebf1f3086d75d4557ffff423fffffffff9fff5ebffffe9fafba74e9d7f249a69b3cd3df216b882fffffeb9ffffffffff4e934d3c93d7e84d38239a6be9a704734ff4b3c111055ffffebf79ffff7dfffe8c33822bef010a3a20f1ee050ecf04743fff64c9fffa6f1c11cafb20d1e60a303e08587d232cf39fec83479836203e1c3a4d2cf3967f44010d306302a01070fffffff2fb85f0a2f055dde2e4a5cd82d7d59842ce658cc2c5558262ba0575b2a8d500e29964b1c28c149eb27b0459d26e544af25da426a2523415724644054239d3f7b22ca3e7621fb3d8b21003961201135461f4834321e2b2fdc1d542ece1c452c551b342a0e1a3f2883194026fc18bb266d182425851753247f16742374158d220914b620ae13d71dab133e1cdc12cf1c6d123c1bc1116b19bf10b6185c102717d40f7e17120eb716450e04158b0d1b13b50c6e12ca0bbb11f30ae210ed0a070fc109120e3108830da307d20cbd07150bdf06160a710519088b044a072203e306ba034206130295055c01fa04a700f9027d00000000

def gammaByte (i : Nat) : Byte := BitVec.ofNat 8 (d180GammaPacked >>> (8 * i))

def d180GammaData : List Byte := (List.range 1808).map gammaByte

theorem d180GammaData_length : d180GammaData.length = 1808 := by
  simp [d180GammaData]

theorem gammaByte_eq (i : Nat) (hi : i < 1808) : gammaByte i = d180GammaData.getD i 0#8 := by
  simp [d180GammaData, List.getD_eq_getElem?_getD, hi]

/-- The little-endian 32-bit word at byte offset `4 * j` of the packed table. -/
def gammaWord32 (j : Nat) : BitVec 32 := BitVec.ofNat 32 (d180GammaPacked >>> (32 * j))

theorem d180GammaPacked_lt : d180GammaPacked < 2 ^ (8 * 1808) := by decide +kernel

/-- `init_tables` source image (528 bytes, after the gamma table): `BGS_LIM4` (read by `bgs_check_hmsg` as
    `ld t4, 1808(sp)`), the 64 dwords of `ADDR_HT_PARAMS[0..512)`, then the `ADDR_CCAP` dword
    (`[3, 4, 5, 6, 7, 7, 8, 0]`). -/
def htInitPacked : Nat := 0x8070706050403000000000000002b000000000000c8b100000000000000ac0000000000108000000000000000001600000000000001a000000000000000780000000000104d45000000000184d6f0000000a88ad0bb770000a88ad0bb77b54019ced5345104bc0000000000000193000000000000002b00000000000000160000000000000009000000000000002b000000000000c8b100000000000000a2000000000010800000000000000000160000000000000400000000000000006300000000000d95b9000000000184d6f0000000a88ad0bb770000a88ad0bb77b54019ced5345104bc0000000000000193000000000000002b0000000000000016000000000000000a0000000000000025000000000000c1c40000000000000099000000000420000000000000000005740000000000000200000000000000005000000000000c111b0000000001776bc0000000ae90d337b60000ae90d337b69bf7f620c5d8bbd7f900000000000002100000000000000041000000000000001400000000000000090000000000000025000000000000c1c40000000000000090000000000420000000000000000005740000000000000200000000000000003d00000000000b8acc0000000001776bc0000000ae90d337b60000ae90d337b69bf7f620c5d8bbd7f90000000000000210000000000000004100000000000000140000000000000009ffffd7b576743000

def htInitByte (i : Nat) : Byte := BitVec.ofNat 8 (htInitPacked >>> (8 * i))

def htInitData : List Byte := (List.range 528).map htInitByte

/-- Dword `j` of the source image (`j = 0`: `BGS_LIM4`, `j = 1 + i`: `ADDR_HT_PARAMS + 8 i`, `j = 65`: `ADDR_CCAP`). -/
def htInitDword (j : Nat) : BitVec 64 := BitVec.ofNat 64 (htInitPacked >>> (64 * j))

/-- The full data segment of `signImage` / `verifyImage`. -/
def selData : List Byte := d180GammaData ++ htInitData

theorem htInitData_length : htInitData.length = 528 := by simp [htInitData]

theorem selData_length : selData.length = 2336 := by
  simp [selData, d180GammaData_length, htInitData_length]

theorem selData_gamma (i : Nat) (hi : i < 1808) : selData.getD i 0#8 = gammaByte i := by
  rw [selData, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [d180GammaData_length]; exact hi),
    ← List.getD_eq_getElem?_getD, gammaByte_eq i hi]

theorem selData_ht (i : Nat) (hi : i < 528) : selData.getD (1808 + i) 0#8 = htInitByte i := by
  rw [selData, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [d180GammaData_length]; omega),
    d180GammaData_length, Nat.add_sub_cancel_left]
  simp [htInitData, hi]

end ShrincsGolfCandidate.Bgs4
