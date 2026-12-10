import ShrincsGolfCandidate.M167_2832.SmallKeygen.Model
import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
import ShrincsGolfCandidate.M167_2832.Machine.RvPath

/-! 580-byte depth-first key generation: entry #622 with the node radices `141`, `134` and `67`, 422 leaves and doubled nodes. -/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme (hQuery)

private def qQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

theorem writeHash_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : BitVec 256)
    (h : ∀ k ∈ ([0#64, 8#64, 16#64, 24#64] : List Word),
      ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
        addr ≠ s.getReg .x12 + k) :
    MemEqOutside ranges s (writeHash s a) := fun addr haddr =>
  writeHash_getMem_ne s a addr
    (by simpa using h 0#64 (by simp) addr haddr)
    (h 8#64 (by simp) addr haddr)
    (h 16#64 (by simp) addr haddr)
    (h 24#64 (by simp) addr haddr)

theorem bv_ofNat_add_neg_nat {a k : Nat} (hka : k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a - k < 2 ^ 64)]
    have h1 : a + (2 ^ 64 - k) = (a - k) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_ofNat_add_neg1 {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n :=
  bv_ofNat_add_neg_nat (a := n + 1) (k := 1) (by omega) hn

theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → BitVec 64}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) :
    Wire.mkQuery b hb w₁ = Wire.mkQuery b hb w₂ := by
  unfold Wire.mkQuery Wire.packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem packHdr0_step_hi_or (kind layer idx1 idx2 step : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hst : step < 128) :
    ((packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0) |||
      (BitVec.ofNat 64 step <<< 33)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< 40) =
    packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [nd]) := by
  have hbase_lt : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
      (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 < 2 ^ 33 := by
    have : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
        (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 ≤
        0 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by
      simp only [TAG_CIRCUIT, Nat.zero_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
        Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2]
      omega
    exact lt_of_le_of_lt this (by norm_num)
  have hbase_eq : packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 =
      BitVec.ofNat 64 ((TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
        (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28) := by
    simp [packHdr0]
  rw [hbase_eq, bv_or_shift_eq_add hbase_lt (by decide) (by omega)]
  have hmid_lt : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
      (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33 < 2 ^ 40 := by
    omega
  have hhi_lt : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide
  rw [bv_or_shift_eq_add hmid_lt (by decide) (by omega)]
  have hmask : hiMaskOf [nd] = nodeHiBit nd := by simp [hiMaskOf]
  rw [hmask]
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt (lt_trans hhi_lt (by decide : 2 < 2 ^ 24))]

def rcRed (thr st : Nat) (a : BitVec 256) : Node := if st < thr then step1NodeOf a else chainNodeOf a

def chainWireM (kind layer word1 idx1 idx2 thr : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, n + 1, nd => do
    let a ← qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 start [nd])
    chainWireM kind layer word1 idx1 idx2 thr (start + 1) n (rcRed thr start a)

theorem fetch_at_word {image : Image} {idx : Nat} {w : BitVec 32}
    (hget : image.code[idx]? = some w)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hfit : 0x1000 + 4 * image.code.length < 2 ^ 64) :
    fetch image s = decodeInstruction w := by
  have hca : CodeAt image 0x1000#64 image.code := CodeAt.self image.code hfit
  have hpc' : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) := by
    rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact CodeAt.fetch_at hca idx w hget s hpc'

theorem bv_add_align4 (base : Word) (hBaseAl : base.toNat % 4 = 0) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hnot1 : (~~~1#64 : Word).toNat = 2 ^ 64 - 2 := by decide
  have heven : (base + BitVec.ofNat 64 (4 * k)).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hnot1]
  have hlt := (base + BitVec.ofNat 64 (4 * k)).isLt
  have hmask : ∀ x : Nat, x < 2 ^ 64 → x % 2 = 0 → x &&& (2 ^ 64 - 2) = x := by
    intro x hx hev
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi0 : i = 0
    · subst hi0
      have hx0 : Nat.testBit x 0 = false := by
        rw [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two, hev]; rfl
      simp [hx0]
    · by_cases hi64 : i < 64
      · have hm : Nat.testBit (2 ^ 64 - 2) i = true := by
          have h1 : 2 ^ 64 - 2 = (2 ^ 64 - 1) - 1 := by omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 64 = 2 ^ (64 - i) * 2 ^ i := by rw [← pow_add, show 64 - i + i = 64 by omega]
          have h2le : 2 ≤ 2 ^ i := Nat.le_self_pow hi0 2
          have hdiv : (2 ^ 64 - 2) / 2 ^ i = 2 ^ (64 - i) - 1 := by
            have hq : 2 ^ 64 - 2 = (2 ^ i - 2) + (2 ^ (64 - i) - 1) * 2 ^ i := by
              have h2i_le : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.sub_mul, Nat.one_mul, ← hpow]; omega
            rw [hq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hdiv, Nat.one_and_eq_mod_two]
          have hge1 : 1 ≤ 64 - i := by omega
          have hev2 : 2 ∣ 2 ^ (64 - i) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := hev2
          have hqpos : 1 ≤ q := by
            have := Nat.one_le_pow (64 - i) 2 (by decide); omega
          rw [hq, show 2 * q - 1 = 2 * (q - 1) + 1 by omega, Nat.mul_add_mod]; rfl
        rw [hm]; exact Bool.and_true _
      · have hx0 : Nat.testBit x i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hx0]
  exact hmask _ hlt heven

theorem nodeLo0_seedNode_lo (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 0 64 := (Machine.MemPreds.seedNode_extract256_lo a).1

theorem nodeLo1_seedNode_lo (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 64 64 := (Machine.MemPreds.seedNode_extract256_lo a).2.1

theorem nodeLo0_seedNode_hi (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 128 64 := (Machine.MemPreds.seedNode_extract256_hi a).1

theorem nodeLo1_seedNode_hi (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 192 64 := (Machine.MemPreds.seedNode_extract256_hi a).2.1

theorem nodeHiBit_seedNode (lo : BitVec 128) : nodeHiBit (seedNode lo) = 0 := (Machine.MemPreds.seedNode_parts lo).2.2

theorem hiMaskOf_eq_zero_aux : ∀ (xs : List Node) (base acc : Nat), (∀ x ∈ xs, nodeHiBit x = 0) →
    (xs.zipIdx base).foldl (fun r (nd, idx) => r + nodeHiBit nd * 2 ^ idx) acc = acc := by
  intro xs
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro base acc h
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [h x (by simp), Nat.zero_mul, Nat.add_zero]
    exact ih (base + 1) acc (fun y hy => h y (by simp [hy]))

theorem hiMaskOf_eq_zero (xs : List Node) (h : ∀ x ∈ xs, nodeHiBit x = 0) : hiMaskOf xs = 0 := by
  unfold hiMaskOf; exact hiMaskOf_eq_zero_aux xs 0 0 h

theorem hiMaskOf_pad2 (a : BitVec 256) :
    hiMaskOf [seedNode (a.extractLsb' 0 128), seedNode (a.extractLsb' 128 128)] = 0 := by
  apply hiMaskOf_eq_zero
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact nodeHiBit_seedNode _

theorem chainWireM_eq_chainM_ht (layer tree leaf chain : Nat) :
    ∀ (n start : Nat) (nd : Node),
      chainWireM KIND_F_HT layer tree leaf chain 1 start n nd = chainM layer tree leaf chain start n nd := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro start nd
    simp only [chainWireM, chainM, qQuery, hQuery, wireF]
    congr 1; funext a
    have : rcRed 1 start a = chainRed start a := by
      unfold rcRed chainRed
      by_cases h : start = 0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this]
    exact ih (start + 1) _

theorem chainWireM_F (layer tree leaf ci start n : Nat) (nd : Node) :
    chainWireM KIND_F_HT layer tree leaf ci 1 start n nd = chainM layer tree leaf ci start n nd :=
  chainWireM_eq_chainM_ht layer tree leaf ci n start nd

theorem readBuffer_pk_eq_pkRoot (s : MachineState) (root : BitVec 256)
    (h0 : s.getMem 32#64 = root.extractLsb' 0 64) (h1 : s.getMem 40#64 = root.extractLsb' 64 64) :
    readBuffer s 32 16 = pkRootOf root := by
  have hrb := readBuffer_eq_packWords s 32#64 2 (by decide) (by decide)
  change readBuffer s 32 16 = _ at hrb
  rw [hrb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_cast]
  by_cases h64 : i < 64
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 0) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD i) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', Nat.mul_zero, Nat.zero_add,
      h64, decide_true, Bool.true_and, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h0] at hb
    rw [hb]; simp [pkRootOf, h64, hi]
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 1) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb',
      show i - 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega, show (32#64 + BitVec.ofNat 64 (8 * 1) : Word) = 40#64 by decide, h1] at hb
    rw [hb]; simp [pkRootOf, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi]

theorem evalWithAnswerFn_run_keygen_cycles (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

private theorem compactSeed (sk : SecretKey) :
    Machine.MemPreds.SkSeedInMem (initialState compactSubmission .keygen sk) (skSeedOf sk) := by
  set s0 := initialState compactSubmission .keygen sk
  have hbytes : ∀ i < 32, s0.getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold s0 initialState inputBuffers
    dsimp only [compactSubmission, Machine.Images.m167Layout, compactImages, List.foldl]
    unfold MachineState.getByte; rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
  have hw2 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hbytes 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hbytes 3 (by decide)
  have h10 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x10#64 := by decide
  have h18 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x18#64 := by decide
  rw [h10] at hw2; rw [h18] at hw3
  refine ⟨hw2.trans ?_, hw3.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp [skSeedOf, hi, h128]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : 64 + i < 128 := by omega
    have h192 : 128 + (64 + i) = 192 + i := by omega
    simp [skSeedOf, hi, h128, h192]

theorem compactInitial (sk : SecretKey) :
    let s := initialState compactSubmission .keygen sk
    s.pc = 0x1000 ∧ s.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES ∧
    s.getMem 16 = (skSeedOf sk).extractLsb' 0 64 ∧
    s.getMem 24 = (skSeedOf sk).extractLsb' 64 64 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold initialState inputBuffers
    dsimp only [compactSubmission, compactImages, Machine.Images.m167Layout, List.foldl]
    change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).pc = _
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords]
    rfl
  · rfl
  · exact compactSeed sk

theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem hashInput_of_memory (s : MachineState) (src : Word) (b : Nat) (hb : 1 ≤ b)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 * b < 2 ^ 64) :
    hashInput s = Wire.mkQuery b hb (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) :=
  Machine.Base.hashInput_eq_mkQuery s src b hb _ h10 h11 hal hbound (fun _ _ => rfl)

end ShrincsGolfCandidate.M167_2832.SmallKeygen
