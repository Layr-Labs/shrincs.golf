/-
Big rung, `big/SPEC.md` section 9: the signature layout, pack / unpack, canonical form.

A signature (`Bytes SIGNATURE_BYTES`, little-endian bits) is `SLOTS` 16-byte slots followed by a bit-packed
tail. `SigFlat` is the information it carries: the slots and the first `TAIL_BITS` tail bits.

* `pack : SigFlat → Bytes S`, `unpack : Bytes S → Option SigFlat` (`none` iff a padding bit is set: SPEC 10
  step 0);
* `unpack_pack`: `unpack (pack s) = some s`; `pack_of_unpack`: `unpack b = some s → pack s = b` (unpack then
  pack is the identity on accepted encodings); `pack_injective`;
* the accessors of SPEC 9.2 (`randomizer`, `forestValue`, `forestPath`, `layerValue`, `layerPath`,
  `digestCounter`, `layerCounter`) read fixed slots and tail bits; `slots_cover` and `tailBits_cover`: the slot
  indices and tail bits they read are pairwise distinct and are all of them, so every bit of a signature is
  either read by an accessor (hence hashed by the verifier) or a padding bit that `unpack` tests;
* frozen offsets of SPEC 9.2 (`slot_offsets`, `tail_offsets`) by `decide`.
-/
import ShrincsGolfCandidate.BigRung.Spec.Parse

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf

/-! ### Flat form, pack, unpack -/

/-- What a signature carries: `SLOTS` 128-bit slots and the `TAIL_BITS` information bits of the tail. -/
structure SigFlat where
  slots : Fin SLOTS → BitVec 128
  tail : BitVec TAIL_BITS

theorem sig_bits : 8 * SIGNATURE_BYTES = 128 * SLOTS + TAIL_BITS + 2 := signature_bytes_eq.2

/-- `pack`: slot `k` at bytes `16 k .. 16 k + 15`, then the tail bits, then two zero padding bits. -/
def pack (s : SigFlat) : Bytes SIGNATURE_BYTES :=
  BitVec.ofNat _ (catNat SLOTS s.slots + 2 ^ (128 * SLOTS) * s.tail.toNat)

/-- `unpack`: reject when a padding bit is set (SPEC 10 step 0), else read the slots and the tail. -/
def unpack (b : Bytes SIGNATURE_BYTES) : Option SigFlat :=
  if b.toNat / 2 ^ (128 * SLOTS + TAIL_BITS) = 0 then
    some ⟨uncatNat SLOTS b.toNat, BitVec.ofNat TAIL_BITS (b.toNat / 2 ^ (128 * SLOTS))⟩
  else none

theorem pack_toNat (s : SigFlat) : (pack s).toNat = catNat SLOTS s.slots + 2 ^ (128 * SLOTS) * s.tail.toNat := by
  apply toNat_ofNat_of_lt
  have := add_two_pow_mul_lt (catNat_lt SLOTS s.slots) s.tail.isLt
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by rw [sig_bits]; omega))

theorem uncatNat_field (m P X : ℕ) (h : P < 2 ^ (128 * m)) :
    uncatNat m (P + 2 ^ (128 * m) * X) = uncatNat m P := by
  funext c
  simp only [uncatNat]
  rw [field_add_high _ _ _ _ _ (by have := c.isLt; omega)]

theorem catNat_uncatNat (m : ℕ) : ∀ P, catNat m (uncatNat m P) = P % 2 ^ (128 * m) := by
  induction m with
  | zero => intro P; simp [catNat, Nat.mod_one]
  | succ m ih =>
    intro P
    simp only [catNat]
    have h1 : (uncatNat (m + 1) P 0).toNat = P % 2 ^ 128 := by
      simp [uncatNat]
    have h2 : (fun c : Fin m => uncatNat (m + 1) P c.succ) = uncatNat m (P / 2 ^ 128) := by
      funext c
      simp only [uncatNat, Fin.val_succ]
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 128 * (c.val + 1) = 128 + 128 * c.val by omega]
    rw [h1, h2, ih, show 128 * (m + 1) = 128 + 128 * m by omega, pow_add, Nat.mod_mul]

/-- Unpacking a packed signature gives it back. -/
theorem unpack_pack (s : SigFlat) : unpack (pack s) = some s := by
  have hc := catNat_lt SLOTS s.slots
  have hlt := add_two_pow_mul_lt hc s.tail.isLt
  simp only [unpack, pack_toNat, Nat.div_eq_of_lt hlt, if_true]
  congr 1
  cases s with
  | mk sl tl =>
    simp only [SigFlat.mk.injEq]
    constructor
    · rw [uncatNat_field _ _ _ hc]
      funext c
      apply BitVec.eq_of_toNat_eq
      simp only [uncatNat, BitVec.toNat_ofNat, catNat_field, Nat.mod_eq_of_lt (sl c).isLt]
    · apply BitVec.eq_of_toNat_eq
      rw [add_two_pow_mul_div _ hc, toNat_ofNat_of_lt tl.isLt]

/-- Canonical form: an accepted encoding is the packing of what `unpack` reads from it. -/
theorem pack_of_unpack {b : Bytes SIGNATURE_BYTES} {s : SigFlat} (h : unpack b = some s) : pack s = b := by
  unfold unpack at h
  split_ifs at h with hz
  cases h
  have hb : b.toNat < 2 ^ (128 * SLOTS + TAIL_BITS) := by
    rcases Nat.eq_zero_or_pos (2 ^ (128 * SLOTS + TAIL_BITS)) with h0 | h0
    · exact absurd h0 (by positivity)
    · exact (Nat.div_eq_zero_iff_lt h0).1 hz
  have ht : b.toNat / 2 ^ (128 * SLOTS) < 2 ^ TAIL_BITS := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact hb
  apply BitVec.eq_of_toNat_eq
  rw [pack_toNat]
  simp only
  rw [catNat_uncatNat, toNat_ofNat_of_lt ht, Nat.mod_add_div]

theorem pack_injective : Function.Injective pack := by
  intro s s' h
  have h2 := unpack_pack s'
  rw [← h, unpack_pack] at h2
  exact Option.some.inj h2

/-- An encoding is accepted by `unpack` iff its two padding bits are zero. -/
theorem unpack_isSome_iff (b : Bytes SIGNATURE_BYTES) :
    (unpack b).isSome ↔ b.toNat / 2 ^ (128 * SLOTS + TAIL_BITS) = 0 := by
  unfold unpack; split_ifs with h <;> simp [h]

/-! ### Accessors of SPEC 9.2 -/

/-- Slot `k` (zero outside the range; `slots_cover` shows every accessor stays inside). -/
def getSlot (s : SigFlat) (k : ℕ) : BitVec 128 := if h : k < SLOTS then s.slots ⟨k, h⟩ else 0

/-- Slot of the randomizer. -/
def randSlot : ℕ := 0
/-- Slot of value `u` of the child signature of tree `t`. -/
def forestValueSlot (t u : ℕ) : ℕ := 1 + (CHILD_VALUES + FOREST_HEIGHT) * t + u
/-- Slot of path node `e` of tree `t`. -/
def forestPathSlot (t e : ℕ) : ℕ := 1 + (CHILD_VALUES + FOREST_HEIGHT) * t + CHILD_VALUES + e
/-- First slot of layer `i`. -/
def layerBase (i : ℕ) : ℕ :=
  1 + FOREST_TREES * (CHILD_VALUES + FOREST_HEIGHT) +
    ∑ j : Fin LAYERS, if j.val < i then (layer j).chains + (layer j).height else 0
/-- Slot of the value of chain `c` of layer `i`. -/
def layerValueSlot (i : Fin LAYERS) (c : ℕ) : ℕ := layerBase i + c
/-- Slot of path node `e` of layer `i`. -/
def layerPathSlot (i : Fin LAYERS) (e : ℕ) : ℕ := layerBase i + (layer i).chains + e

/-- Tail bit of the first bit of the counter of layer `i`. -/
def layerCounterOffset (i : ℕ) : ℕ :=
  DIGEST_COUNTER_BITS + ∑ j : Fin LAYERS, if j.val < i then (layer j).counterBits else 0
/-- Tail bit of the extra bit of value `u` of tree `t`. -/
def forestExtraBit (t u : ℕ) : ℕ := FOREST_EXTRA_BIT + CHILD_VALUES * t + u
/-- Tail bit of the extra bit of chain `c` of layer `i`. -/
def layerExtraBit (i : Fin LAYERS) (c : ℕ) : ℕ :=
  LAYER_EXTRA_BIT + (∑ j : Fin LAYERS, if j.val < i.val then (layer j).chains else 0) + c

/-- `R`. -/
def randomizer (s : SigFlat) : BitVec 128 := getSlot s randSlot
/-- Value `u` of the child signature of tree `t` (low part from its slot, extra bit from the tail). -/
def forestValue (s : SigFlat) (t : Fin FOREST_TREES) (u : Fin CHILD_VALUES) : BitVec 129 :=
  mk129 (getSlot s (forestValueSlot t u)) (s.tail.getLsbD (forestExtraBit t u))
/-- Path node `e` of tree `t`. -/
def forestPath (s : SigFlat) (t : Fin FOREST_TREES) (e : Fin FOREST_HEIGHT) : BitVec 128 :=
  getSlot s (forestPathSlot t e)
/-- Value of chain `c` of the one-time signature of layer `i`. -/
def layerValue (s : SigFlat) (i : Fin LAYERS) (c : Fin (layer i).chains) : BitVec 129 :=
  mk129 (getSlot s (layerValueSlot i c)) (s.tail.getLsbD (layerExtraBit i c))
/-- Path node `e` of layer `i`. -/
def layerPath (s : SigFlat) (i : Fin LAYERS) (e : Fin (layer i).height) : BitVec 128 :=
  getSlot s (layerPathSlot i e)
/-- `ctr_D`. -/
def digestCounter (s : SigFlat) : ℕ := bitField s.tail 0 DIGEST_COUNTER_BITS
/-- `ctr_i`. -/
def layerCounter (s : SigFlat) (i : Fin LAYERS) : ℕ := bitField s.tail (layerCounterOffset i) (layer i).counterBits

/-! ### Every bit is read or tested -/

/-- All slot indices the accessors read, in signature order. -/
def allSlots : List ℕ :=
  [randSlot] ++
    ((List.finRange FOREST_TREES).flatMap fun t =>
      (List.range CHILD_VALUES).map (forestValueSlot t) ++ (List.range FOREST_HEIGHT).map (forestPathSlot t)) ++
    ((List.finRange LAYERS).flatMap fun i =>
      (List.range (layer i).chains).map (layerValueSlot i) ++ (List.range (layer i).height).map (layerPathSlot i))

/-- All tail bits the accessors read, in tail order. -/
def allTailBits : List ℕ :=
  List.range DIGEST_COUNTER_BITS ++
    ((List.finRange LAYERS).flatMap fun i =>
      (List.range (layer i).counterBits).map (layerCounterOffset i + ·)) ++
    ((List.finRange FOREST_TREES).flatMap fun t => (List.range CHILD_VALUES).map (forestExtraBit t)) ++
    ((List.finRange LAYERS).flatMap fun i => (List.range (layer i).chains).map (layerExtraBit i))

/-- The accessors read every slot exactly once, in increasing order. -/
theorem slots_cover : allSlots = List.range SLOTS := by decide +kernel

/-- The accessors read every information bit of the tail exactly once, in increasing order; the remaining
`8 S - 128 SLOTS - TAIL_BITS = 2` bits are the padding bits that `unpack` tests. -/
theorem tailBits_cover : allTailBits = List.range TAIL_BITS := by decide +kernel

/-! ### Frozen offsets of SPEC 9.2 -/

theorem slot_offsets :
    16 * forestValueSlot 0 0 = 16 ∧ 16 * forestValueSlot 1 0 = 16 + 288 ∧ 16 * forestPathSlot 0 0 = 16 + 176 ∧
      (List.finRange LAYERS).map (fun i => 16 * layerBase i) = [1168, 1696, 2224, 2752] ∧
      16 * layerPathSlot 0 0 = 1168 + 368 ∧ 16 * layerPathSlot 3 0 = 2752 + 384 ∧
      16 * SLOTS = TAIL_OFFSET := by decide

theorem tail_offsets :
    (List.finRange LAYERS).map (fun i => layerCounterOffset i) = [25, 48, 71, 94] ∧
      forestExtraBit 0 0 = 117 ∧ forestExtraBit 3 10 = 160 ∧
      (List.finRange LAYERS).map (fun i => layerExtraBit i 0) = [161, 184, 207, 230] ∧
      layerExtraBit 3 23 = 253 := by decide

/-! ### Behaviour check against the reference: the signature of vector 0 of `big/ref/vectors.json`

`SIG0` is the frozen-set signature that `big/ref` produces for vector 0 (its SHA-256 equals the vector's
`signature_sha256`); its randomizer, counters, some slots and extra bits are read back below. -/

section Vectors

set_option exponentiation.threshold 30000

private def SIG0 : ShrincsGolf.Bytes SIGNATURE_BYTES := BitVec.ofNat _ 0x27465d859e28727d3d6f78e7d132eb935cc05b1a8037e580617200b46a00b317a1143051db74855d5d91b3f772c29bffa295dd96509c5fff7460dfd5fae0e918146ba90c3343db498b61c179cb015f04688253667ee27bb514994e008f11bba8447475043e09bcdaadba2e8c6d014c70cd55e20ace1134120cde5d1d340d9c9ff3eaf2402a567ab93a045f2f0185ecafaf2bdf42c5b8dd9dae6ba3a6b3e064c3751968bff16aa77668763d095a84996944007da8fff5e24cb60b78372057dc34d27878e3d59c0784461fd2c803a9e1a23f6f7c19dea51e44201287510864ca9097477fb5e45094ef0fee064eaaa9e2fda7ac14020ac07fb80e8e24b8c14a86befd46a9443938f0325361c5013a314cc00566b0335e300aea162ca730afd61e95877a1f4bf2e0195221ac0bffc062cd3c8efa5a29bbd55ee16a69f3e6efacd1db88990532e27c9f2cfec5deacb222d0c9f35bee0de6aed81a204b6cc7911bc71123a8f89c4cd1ce07dc85f333f0cc4958910642bbef5538ff044654d3aac0c86752b7988bf80fe687148032aa3d9ec07fdc3fa8ab11b2ed6144b51dac6854fff8c2008cb91985b022bd26c5f4a73149fc3ee0869615f0cb569ee9f71599c030870bc1d9d74fa7796a47d19429f875f6d243a509e11828ba5b177fbe5cd4c656e07a8efd7459e697c74c56abd2cc3df6522a57b418c0187efc6fa3ce9d75c9fd4e408e210171c1942ac72760b8e433c9f255d084630db6fe419c5bd270fe63165586f623ce4fa4ace09cff54190b914525666407568c2b7ed97b137157cd603764fa6068c60af3f5f2efb987641c5aecc7258d2cdfd7a292eda79f08f73dc693db6ba1f22a0adebcdf38bcbf5d91e9016d082e038566029598c8be41a4503ee2ddadeb50943edb299ab8db9fa56b0af383e7e50c5f9817cade79b95e697b726c6d9a8d47e66e84fbf5d5ba024c2947ea18f03b19266a4837ad7c8ae0933c4dde51697827641cd1502bf13b007ad8511028d263ed2a5eece6519b8a778d44173dabf1af1a7efded77b43f74d5ce091fd21946725c5943ba754a87b3a1b6cd19db6126a8c3075e4d4293e022771870243b461245ef724c7679f38b300751bec3aa654f1e8121ab429ea92f4688961504976cc1cfbf500c6c4e976e5a2f033825549f6d25159bfeca9c4b89e851d817d753dd045ae4f75d12cd24a838759ec493bb68038c26bb37c56b558cfd402970d017de4b2b40c01e79fa6aded501e7cc2da2e20415edea21ffc6ecc05029a1a77c87cd1a5464e308ca77336c1a71ffca9f2945e4934f791c5eb2ae2400af028190902453a23d9a8f0aa4b62f9b48a8e608e3b122048e5a0002ca414ae8720ad631109f35db21419685e4d81f54ff3ca609460dd426761e48648451967925c19552393a5935017ca1273f650f3c781bba5713c94f887b687ae3ba9bf886d456a132bc33469b9d9d3de80ad6b0fd4647f0134a62a17e5ca675ea1861ccf725a26dd221653bc9454cb8600e8745179f4914046b240c5f8849b58232e683a88e85588e01fb23f1990c61e79c81d47e36cfbf536679a1a3f0d6551732a23c7b2f9547e8fbae44b8652b10f1ac3204e04b506ba20389d16d41eff485f0ab65dd0059b69526ba813c0a8f14317972969022b1f935b7919240aa723d6ca6410ac76032257084f56829d5d10d36c225fb02203a47b1447c87f4b43c44f9cbb35abf151a7fb6d6e94e932b7bc53d545a6edc9af4c3f6615c738ef70dc2e2c9da9838b71837e652ea580896ac76d75bfa9c1ef23847f9c85f51944414db6975348589a7c63a5c16c59de6a8dcf4234e26ec75558ae80c153977e0f23fe63f2b8ab2ef0ce29bf9352603d5e840a7130ad60b0a54a4f71fe2f2a4ec80e8558944f5b529d7b0af6129627ce1eb8da76ae904fac26a587218dca5e80496c1a3419a12b5d6dc2f5d617f178f144f96858b3ffb544b75a16ab4526ec8df9f38e085e99fe3908dcaad5b88ee6a28271bedf95d13c564d43e38c9b4413c4738ec6d078e6110b518ccb7f6d5fa65150948603317c67fbe16a9e5c08e4039b1ef2853ded25251964ab78dc204c44a4edc3b3c9f4b41b25c24bd5e41dbf2c505c85b3d52cf2d868d4c7112b5f9844e9093de0713e1b6d29fa3215da21d16961d97e6a9d558c98920826ae9bb8d95f52b0210ea95043b4719e1b5697baa85f065e1a7bc94c3675139aeb51ed47fb29468afaae43b1a832ce2b367294053bb556f6539f13491cc00ac914086e3eb69d48446d6146998a40604ee4a9b2d4ad0ca7191d527df0b7b175fedf6e3055b91f58ddad264218f7b7fd31f5d1e290c35e7e3e509b04fb5e9588cdd6f2d075a7485085cdd7c54363a627ac7844efb1f7b755db14aa8ff34ab9c714f01ce3d9eb66949bf3fdedbbc89952665927ed3ade09055f20106419b0bca99b62aa793b646935336ba0084cb51256376144b2e9430eed15b01c495c9b7bff2feed7bf3302a122206d8ee194e4cf4cdfb0afd0e1ea380ea6058933b33d64256a15cd5982a47eeb7b0493d4b93b712e89b0e6365bda92c6be6f7f7a4d270bfce15185a43f4d19799a1b908005081db197fd59c04624d5fbd6afa403aa846d49d8c1731f4341dc50a933361161fe38f67a34203fa1faae3599304d2f8e3c25af8c3a7597ff3c43e33a1ee60bbd0084659fd6c826e83ec73c976222742982adae644fa9ea345272da2fde1697bd74ab6d79caf7a0bf97fed93708c328dc4db0b81c897e1edae751f960b5c56bf67bd7303a6091aa0f682c1389012678a630f17fe98ed0dc20996e8ff4ae5eb08466b42fc7992440e86b9baf4529bca63997e05635b9aa85579ebf6aab58583483b1c72466082cd0bdc60d500d70e62819a964d79d8937b0079a252eb1016f3b694daafbd8e9a372c492a82f6db5558f302c1a88f4fc72890fbc890b373d7a19c81498c91f5073ddcb11c7cc433662538de18a6e90832fb560aba1d59e4d331f48448483ec527da05555213c2e9f1248128e3835778d54651179d99e23cd4b324e96a4bfc67d915ed110e163ca8766619e4ab585464345818065d23fd4ea9da5ddaccc1bbdce3baa5b2b4f5f7a74c8a370454e729cf74ae21c15cd85e9b303c53fa682e9bee2580241561a22b05c2ff413162ae2a09952adc754270602f5d92f77b8836a28833180e49e4a314ad9ac66e5a247acbb5e8987cb6a3863c2f5f1836e64f6fce24369b3c11c23f5364285a9b99579342067fcdfdc31fa8aac1fc62799941127edfe2342beeaf6e1600c5c892cadaac6257535a2ed276ae9abbad81385b1bf90ebe5ff7b9334c1e08f461e642372cb14ff4b3906e342831be5f133d63df58f6b8204756d26375362183b2f93e2b6cecfcb743869aa20e21131aa4661fc784e4be07309f919a40167406c31b948e81388c690a8fa54f030225dcfe7a9a969749d55f7bb7c7d6ec750d90729f1a1513324ee2cc97efb2dbc5b17799451f636024e9147255d8dc7f672cfc0618d5616ee78921e8597583b4fe5a56be7cd21b9202865bab58bd3616caab7a4b49e59081d23085fd9d39a48f54362a2d14c2b7bab7709454ab2a534b6ac0c401f1a3c35f4f5324cc9305c3a02e3fbba3ea0088dd6592e7d387f30876d8b8fd7f59006031a345705ce47b9665da2efd5a59a4f8261a6146c9c315656f4a5131bbe8b33052ede88d6b3127c98dae5dd425031975cafd2d3a4d1d085754210b100e5034da1ac4799427bbf8a9affe6a2f1934a35703a924af828e383245f03eaf832f69ce430b9292876e97e80caf56b330f87c2312f1579e3e8779f5b68a28c0550c1659e838cc120c6a86f8f60081c414609f3140b2f00d18b7a1c57ae576bbde7c8f4122b89b75f7069fddbf763b85695fa7639c2aacf61e9f07dd99927233f60b9402016d7eb7765ca5bd808f5e2c7f65a5cdf5b1f829bfa387da596d6b17ef4e76d08aaed5e30f7fbf10b8ad81057f0ff938632ec101778f429762e3b149c430ec71c407a447aa2e062ec96fae3555c893de8575d2681a5b34f2fb39bc3ffb72cacb644078bd7d0e4f7d6cfcd19bd70531d5ebd208bad1c94c96087ec593be0bc8ed94dd5e6a82c78f3d96482bf6cef85e7d1a28010e9923568d0df7c303d8048f94a39a27d52d742654994d3c938b0deb3769b8b4b1c8ea7e8ef8d6ccbbb6c01fbbf6400a5fe953c02c9a62a50f887ba30734ff806c7a39c8626dc8b3a57d8f66b4d7abe1ba295955151fc831dd99b357431762725f52ee1192c5109fd99789805bc07428705f0478ddfc37fc04de7c5b967d6017ca24bc41a223562fc72b65ccd3c07c8ee64a99904aafbb95b9ada9a14da2d8fe17050f77f903a4eaa97bf02c6e46363ecb4ff58c74a1ca9c516b8d59809302ec2582841b42c98fec7af024aa44f2dd88de3a45262b7f904621124461d05390b3def185efd5176bc6f81de2a6de007cb8f56052982973bb6440af87773ae7dbfa9fcaa3f14bbf249ec3f1a171a7af8807703b0b378201bbfc04410ac60d835cdddeafd21f0adb1a622ffc4ec32c3321a1a17fa0d429e0a4bb6d58e3948085e8dac76a5d3913ff02bf277bcfb0b04fb56b826e1580f4984f19e2c96af3b9eb4cd2973f8c10f6593e5d6c8db7c7e1088f38d0c92ac2e31e
private def S0 : SigFlat := (unpack SIG0).getD ⟨fun _ => 0, 0⟩
example : (unpack SIG0).isSome = true := by decide +kernel
example : (randomizer S0).toNat = 82897221074794027706929046039629587230 := by decide +kernel
example : digestCounter S0 = 45847 := by decide +kernel
example : (List.finRange LAYERS).map (layerCounter S0) = [23093, 24946, 28619, 93290] := by decide +kernel
example : (List.finRange CHILD_VALUES).map (fun u => xbit (forestValue S0 ⟨0, by decide⟩ u)) =
  [false, true, true, false, false, true, true, true, false, true, false] := by decide +kernel
example : (lo (forestValue S0 ⟨1, by decide⟩ ⟨4, by decide⟩)).toNat = 95932690332061428927524413071859027213 := by decide +kernel
example : (getSlot S0 73).toNat = 39014367420164451130760516113134867794 := by decide +kernel

end Vectors

end ShrincsGolfCandidate.BigRung.Spec
