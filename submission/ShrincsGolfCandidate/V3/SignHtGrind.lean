import ShrincsGolfCandidate.V3.SignCommon

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtGrind
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests Digits BgsCode

private def layerStart (l : Fin 4) : SymState :=
  { SymState.init with mem := [(⟨none, 0x2480⟩, .c (BitVec.ofNat 64 l.val))] }

private theorem layerStart_toState (s : MachineState) (l : Fin 4)
    (hp : s.pc = 0x1a64) (hl : MemWord s 0x2480 (BitVec.ofNat 64 l.val)) :
    (layerStart l).toState s 0x1a64 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> rfl
  · funext a
    change (if a = (0x2480 : Word) then BitVec.ofNat 64 l.val else s.getMem a) = s.getMem a
    split
    · rename_i he
      rw [he]
      exact hl.symm
    · rfl

shrincs_block htStart0 := pathRun {} Images.signImage 0x1bbc 75 0x1a64 (layerStart 0)
shrincs_block htStart1 := pathRun {} Images.signImage 0x1bbc 75 0x1a64 (layerStart 1)
shrincs_block htStart2 := pathRun {} Images.signImage 0x1bbc 75 0x1a64 (layerStart 2)
shrincs_block htStart3 := pathRun {} Images.signImage 0x1bbc 75 0x1a64 (layerStart 3)

private def htStartResult (l : Fin 4) : Result :=
  ![htStart0.res, htStart1.res, htStart2.res, htStart3.res] l

private theorem htStart_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1bbc 75 0x1a64 (layerStart l) = some (htStartResult l) := by
  fin_cases l
  · exact htStart0
  · exact htStart1
  · exact htStart2
  · exact htStart3

structure HtParams (l : Fin 4) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  height : MemWord s 0x24a0 (BitVec.ofNat 64 (htH l))
  width : s.getReg .x19 = BitVec.ofNat 64 (htW l)
  widthMem : MemWord s 0x2490 (BitVec.ofNat 64 (htW l))
  chains : MemWord s 0x2498 (BitVec.ofNat 64 (htL l))
  lowChains : s.getReg .x21 = BitVec.ofNat 64 (htLLo l)
  highChains : s.getReg .x22 = BitVec.ofNat 64 (htLHi l)
  lowLimit : s.getReg .x23 = BitVec.ofNat 64 (htLimLo l)
  highLimit : s.getReg .x24 = BitVec.ofNat 64 (htLimHi l)
  targetSum : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l)
  counterLimit : s.getReg .x26 = BitVec.ofNat 64 (htGm l)
  sigPtr : MemWord s 0x24a8 (BitVec.ofNat 64 (128 + htSigOff l))
  count : MemWord s 0x24e0 (BitVec.ofNat 64 (htN l))
  maxOddMem : MemWord s 0x24e8 (BitVec.ofNat 64 (htMaxOdd l))

structure WotsReady (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1bbc
  params : HtParams l s
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  childMem : MemNode s 0x2240 child
  treeReg : s.getReg .x9 = tree
  treeMem : MemWord s 0x2478 tree
  leafMem : MemWord s 0x2488 (BitVec.ofNat 64 leaf)
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr

private theorem htStart_params (l : Fin 4) (s : MachineState) :
    HtParams l ((htStartResult l).toState s) := by
  fin_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem htStart_tree (l : Fin 4) (s : MachineState) :
    ((htStartResult l).toState s).getReg .x9 = (s.getMem 0x2478 >>> htH l) ∧
      MemWord ((htStartResult l).toState s) 0x2478 (s.getMem 0x2478 >>> htH l) := by
  fin_cases l <;> exact ⟨rfl, rfl⟩

private theorem htStart_leaf (l : Fin 4) (s : MachineState) :
    let w := s.getMem 0x2478 &&& BitVec.ofNat 64 (2 ^ htH l - 1)
    MemWord ((htStartResult l).toState s) 0x2488 w := by
  fin_cases l <;> rfl

private theorem htStart_pc (l : Fin 4) (s : MachineState) :
    ((htStartResult l).toState s).pc = 0x1bbc := by
  fin_cases l <;> rfl

theorem htLeafWord (x : Nat) (hx : x < 2 ^ 64) (n : Nat) (hn : 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ n - 1) = BitVec.ofNat 64 (x % 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have ha := Nat.lt_of_le_of_lt (Nat.sub_le (2 ^ n) 1) hn
  have hb := (Nat.mod_lt x (Nat.two_pow_pos n)).trans hn
  rw [BitVec.toNat_and, word_toNat_of_lt _ hx, word_toNat_of_lt _ ha, word_toNat_of_lt _ hb,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Load the layer parameters, split off the current leaf index, and initialize WOTS grinding. -/
theorem htStart_steps (l : Fin 4) (idx : Fin HT_TOTAL_TREES) (child : Node) (s : MachineState)
    (hp : s.pc = 0x1a64)
    (hl : MemWord s 0x2480 (BitVec.ofNat 64 l.val))
    (ht : MemWord s 0x2478 (BitVec.ofNat 64 (idx.val / 2 ^ Spec.layerShift l)))
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hc : MemNode s 0x2240 child) :
    ∃ (t : MachineState) (c : Cost), Steps Images.signImage s c.steps c.cycles t ∧ c.Fits 75 95 0 0 ∧
      WotsReady l (Spec.htTreeAddr idx.val l) (Spec.htLeafIdx idx.val l) 0 child t ∧
      Frame s t (fun a => 0x2478 ≤ a ∧ a < 0x24f0) := by
  let t := (htStartResult l).toState s
  have hobl : (htStartResult l).obligs s := by fin_cases l <;> trivial
  have hr := (pathRun_sound {} Images.signImage 0x1bbc s _ _ _ _ (htStart_checked l)
    ((Oblig.all_iff s _).mp hobl)).1
  rw [layerStart_toState s l hp hl] at hr
  have hb : idx.val / 2 ^ Spec.layerShift l < 2 ^ 64 :=
    (Nat.div_le_self _ _).trans_lt (idx.isLt.trans (by decide))
  have htree : s.getMem 0x2478 >>> htH l = Spec.htTreeAddr idx.val l := by
    rw [show s.getMem 0x2478 = _ from ht, word_ushift_ofNat _ _ hb,
      Nat.div_div_eq_div_mul, ← pow_add]
    rfl
  have hleaf : s.getMem 0x2478 &&& BitVec.ofNat 64 (2 ^ htH l - 1) =
      BitVec.ofNat 64 (Spec.htLeafIdx idx.val l) := by
    rw [show s.getMem 0x2478 = _ from ht]
    exact htLeafWord _ hb _ (by fin_cases l <;> decide)
  have hc' : MemNode t 0x2240 child := by
    fin_cases l <;> exact ⟨hc.1, hc.2⟩
  have hi' : t.getReg .x31 = 0x2000 := by fin_cases l <;> exact hi
  have ho' : t.getReg .x3 = 0x2200 := by fin_cases l <;> exact ho
  have hctr : t.getReg .x18 = BitVec.ofNat 64 0 := by fin_cases l <;> rfl
  have htree' := htStart_tree l s
  have hleaf' := htStart_leaf l s
  dsimp only at hleaf'
  rw [htree] at htree'
  rw [hleaf] at hleaf'
  have hf : Frame s t (fun a => 0x2478 ≤ a ∧ a < 0x24f0) := by
    apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel
  exact ⟨t, ⟨(htStartResult l).steps, (htStartResult l).cycles, 0, 0⟩, hr,
    by fin_cases l <;> decide, ⟨htStart_pc l s, htStart_params l s, hi', ho', hc',
      htree'.1, htree'.2, hleaf', hctr⟩, hf⟩

shrincs_block wotsDigestSetup := pathRun {} Images.signImage 0 26 0x1bbc hashBases

private def wotsDigestHeader (l f c : Word) : Word :=
  36 ||| (l <<< 8) ||| (f <<< 12) ||| (c <<< 24)

private theorem wotsDigestHeader_eq (l f c : Nat)
    (hl : l < 4) (hf : f < 4096) (hc : c < 2 ^ 25) :
    wotsDigestHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c) =
      w0WotsDigest l f c := by
  have hlo : 36 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hmid : 36 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hhi : 36 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 < 2 ^ 49 := by omega
  unfold wotsDigestHeader
  change ((BitVec.ofNat 64 36 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 f <<< 12)) ||| (BitVec.ofNat 64 c <<< 24) = _
  rw [word_or_shift 36 l 8 (by decide) (hlo.trans (by decide)),
    word_or_shift _ f 12 hlo (hmid.trans (by decide)),
    word_or_shift _ c 24 hmid (hhi.trans (by decide))]
  unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hc]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm c]

private theorem wotsDigestSetup_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsDigestSetup.res.toState s) (0x2000 + 8 * i.val)
      (![wotsDigestHeader (s.getReg .x8) (s.getMem 0x2488) (s.getReg .x18), s.getReg .x9,
        s.getMem 0x2240, s.getMem 0x2248, 0, 0, 0, 0] i) := by
  fin_cases i <;> rfl

/-- Issue one WOTS_DIGEST query at the current layer and counter. -/
theorem wotsDigest_steps (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) (hs : WotsReady l tree leaf ctr child s) (hl : leaf < 4096) (hc : ctr ≤ (htGm l)) :
    let query := reqWotsDigest l.val leaf ctr tree child
    let t := writeHash (wotsDigestSetup.res.toState s) (h query)
    Segment h s t ⟨24, 153, 1, 1⟩ ∧ t.pc = 0x1c1c ∧
      MemNode t 0x2200 (loNode (h query)) ∧ MemWord t 0x2210 ((h query).extractLsb' 128 64) := by
  dsimp only
  have hp := Segment.ordinary h (hashBasesSteps wotsDigestSetup hs.pc hs.inputBase hs.outputBase trivial)
  have hh : Segment h (wotsDigestSetup.res.toState s)
      (writeHash (wotsDigestSetup.res.toState s) (h (reqWotsDigest l.val leaf ctr tree child)))
      ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsDigestSetup s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsDigestSetup_words s i
      have hc0 : s.getMem 0x2240 = child.1 := hs.childMem.1
      have hc1 : s.getMem 0x2248 = child.2 := hs.childMem.2
      have hleaf : s.getMem 0x2488 = _ := hs.leafMem
      have hmax : htGm l < 2 ^ 25 := by fin_cases l <;> decide
      rw [hs.params.layer, hleaf, hs.counter, hs.treeReg, hc0, hc1,
        wotsDigestHeader_eq _ _ _ l.isLt hl (hc.trans_lt hmax)] at hw
      exact hw
  exact ⟨hp.trans hh, rfl, ⟨rfl, rfl⟩, rfl⟩

private def digitsEntry (l : Fin 4) : SymState :=
  { SymState.init with regs :=
      ((RegFile.init.set .x19 (.c (BitVec.ofNat 64 (htW l)))).set
        .x21 (.c (BitVec.ofNat 64 (htLLo l)))).set .x22 (.c (BitVec.ofNat 64 (htLHi l))) }

private theorem digitsEntry_toState (s : MachineState) (l : Fin 4) (hp : s.pc = 0x1c44)
    (hs : HtParams l s) : (digitsEntry l).toState s 0x1c44 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hs.width.symm | exact hs.lowChains.symm | exact hs.highChains.symm

shrincs_block digits0 := pathRun {} Images.signImage 0x1cb4 260 0x1c44 (digitsEntry 0)
shrincs_block digits1 := pathRun {} Images.signImage 0x1cb4 260 0x1c44 (digitsEntry 1)
shrincs_block digits2 := pathRun {} Images.signImage 0x1cb4 260 0x1c44 (digitsEntry 2)
shrincs_block digits3 := pathRun {} Images.signImage 0x1cb4 260 0x1c44 (digitsEntry 3)

private def digitsResult (l : Fin 4) : Result :=
  ![digits0.res, digits1.res, digits2.res, digits3.res] l

private theorem digits_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1cb4 260 0x1c44 (digitsEntry l) = some (digitsResult l) := by
  fin_cases l
  · exact digits0
  · exact digits1
  · exact digits2
  · exact digits3

private def divWord (w x : Word) : Nat → Word
  | 0 => x
  | n + 1 => rv64_divu (divWord w x n) w

private theorem divWord_toNat (w x : Word) (hw : w ≠ 0#64) (n : Nat) :
    (divWord w x n).toNat = x.toNat / w.toNat ^ n := by
  induction n with
  | zero => simp [divWord]
  | succ n ih =>
    simp only [divWord, rv64_divu, beq_iff_eq, if_neg hw, BitVec.toNat_udiv, ih,
      Nat.div_div_eq_div_mul, Nat.pow_succ]

private def digitWord (l : Fin 4) (lo hi : Word) (i : Nat) : Word :=
  let w := BitVec.ofNat 64 (htW l)
  if i < htLLo l then rv64_remu (divWord w lo i) w
  else rv64_remu (divWord w hi (i - htLLo l)) w

private def digitAt (l : Fin 4) (lo hi : Word) (i : Nat) : Nat :=
  if i < htLLo l then baseWDigit (htW l) lo.toNat i
  else baseWDigit (htW l) hi.toNat (i - htLLo l)

private theorem digitWord_eq (l : Fin 4) (lo hi : Word) (i : Nat) :
    digitWord l lo hi i = BitVec.ofNat 64 (digitAt l lo hi i) := by
  have hw : htW l < 2 ^ 64 := by fin_cases l <;> decide
  have hw0 : BitVec.ofNat 64 (htW l) ≠ 0#64 := word_neNat hw (by decide)
    (Nat.ne_of_gt (htW_pos l))
  have hd (x : Word) (n : Nat) :
      rv64_remu (divWord (BitVec.ofNat 64 (htW l)) x n) (BitVec.ofNat 64 (htW l)) =
        BitVec.ofNat 64 (baseWDigit (htW l) x.toNat n) := by
    apply BitVec.eq_of_toNat_eq
    have hm := Nat.mod_lt (x.toNat / htW l ^ n) (htW_pos l)
    unfold baseWDigit
    simp only [rv64_remu, beq_iff_eq, if_neg hw0, BitVec.toNat_umod, divWord_toNat _ _ hw0,
      word_toNat_of_lt _ hw, word_toNat_of_lt _ (hm.trans hw)]
  unfold digitWord digitAt
  split <;> exact hd _ _

private theorem digitsResult_mem (l : Fin 4) (s : MachineState) (i : Fin (htL l)) :
    MemWord ((digitsResult l).toState s) (0x2320 + 8 * i.val)
      (digitWord l (s.getReg .x14) (s.getReg .x15) i.val) := by
  fin_cases l <;> fin_cases i <;> rfl

private def digitWordSum (l : Fin 4) (lo hi : Word) : Nat → Word
  | 0 => 0
  | 1 => digitWord l lo hi 0
  | n + 2 => digitWordSum l lo hi (n + 1) + digitWord l lo hi (n + 1)

private theorem digitWordSum_succ (l : Fin 4) (lo hi : Word) (n : Nat) :
    digitWordSum l lo hi (n + 1) = digitWordSum l lo hi n + digitWord l lo hi n := by
  cases n
  · simp [digitWordSum]
  · rfl

private theorem digitWordSum_eq (l : Fin 4) (lo hi : Word) (n : Nat) :
    digitWordSum l lo hi n = BitVec.ofNat 64 (∑ i ∈ Finset.range n, digitAt l lo hi i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digitWordSum_succ, ih, digitWord_eq, Finset.sum_range_succ, word_addNat]

private theorem digitsResult_sum (l : Fin 4) (s : MachineState) :
    ((digitsResult l).toState s).getReg .x29 =
      BitVec.ofNat 64 (digitSum l (s.getReg .x14) (s.getReg .x15)) := by
  have h :
      ((digitsResult l).toState s).getReg .x29 =
        digitWordSum l (s.getReg .x14) (s.getReg .x15) (htL l) := by
    fin_cases l <;> rfl
  rw [h, digitWordSum_eq]
  change _ = BitVec.ofNat 64 (∑ i : Fin (htL l), digitAt l (s.getReg .x14) (s.getReg .x15) i.val)
  rw [Fin.sum_univ_eq_sum_range]

private def digitOddWord (l : Fin 4) (lo hi : Word) : Nat → Word
  | 0 => 0
  | 1 => digitWord l lo hi 0 &&& 1#64
  | n + 2 => digitOddWord l lo hi (n + 1) + (digitWord l lo hi (n + 1) &&& 1#64)

private theorem digitOddWord_succ (l : Fin 4) (lo hi : Word) (n : Nat) :
    digitOddWord l lo hi (n + 1) = digitOddWord l lo hi n + (digitWord l lo hi n &&& 1#64) := by
  cases n
  · simp [digitOddWord]
  · rfl

private theorem digitAt_lt_64 (l : Fin 4) (lo hi : Word) (i : Nat) : digitAt l lo hi i < 2 ^ 64 := by
  have hlt : digitAt l lo hi i < htW l := by
    unfold digitAt baseWDigit; split <;> exact Nat.mod_lt _ (htW_pos l)
  exact hlt.trans (by fin_cases l <;> decide)

private theorem bitOne_eq (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (if n % 2 = 1 then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases h : n % 2 = 1
  · rw [if_pos h, h]
  · have h0 : n % 2 = 0 := by omega
    rw [if_neg h, h0]

private theorem digitOddWord_eq (l : Fin 4) (lo hi : Word) (n : Nat) :
    digitOddWord l lo hi n = BitVec.ofNat 64 (∑ i ∈ Finset.range n, if digitAt l lo hi i % 2 = 1 then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digitOddWord_succ, ih, digitWord_eq, bitOne_eq _ (digitAt_lt_64 l lo hi n),
      Finset.sum_range_succ, word_addNat]

private theorem digitsResult_odd (l : Fin 4) (s : MachineState) :
    ((digitsResult l).toState s).getReg .x12 =
      BitVec.ofNat 64 (oddCount l (s.getReg .x14) (s.getReg .x15)) := by
  have h :
      ((digitsResult l).toState s).getReg .x12 =
        digitOddWord l (s.getReg .x14) (s.getReg .x15) (htL l) := by
    fin_cases l <;> rfl
  rw [h, digitOddWord_eq]
  change BitVec.ofNat 64 (∑ i ∈ Finset.range (htL l), if digitAt l (s.getReg .x14) (s.getReg .x15) i % 2 = 1 then 1 else 0) =
    BitVec.ofNat 64 (∑ i : Fin (htL l), if digitAt l (s.getReg .x14) (s.getReg .x15) i.val % 2 = 1 then 1 else 0)
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => if digitAt l (s.getReg .x14) (s.getReg .x15) i % 2 = 1 then 1 else 0) (htL l)).symm

/-- Write the base-w digits of the two digest words and accumulate their exact sum and odd count. -/
theorem unpackWotsDigits_steps (l : Fin 4) (lo hi : Word) (s : MachineState)
    (hp : s.pc = 0x1c44) (hs : HtParams l s)
    (hlo : s.getReg .x14 = lo) (hhi : s.getReg .x15 = hi) :
    let t := (digitsResult l).toState s
    let c : Cost := ⟨(digitsResult l).steps, (digitsResult l).cycles, 0, 0⟩
    Steps Images.signImage s c.steps c.cycles t ∧
      c.Fits 260 400 0 0 ∧ t.pc = 0x1cb4 ∧
      (∀ i : Fin (htL l), MemWord t (0x2320 + 8 * i.val) (BitVec.ofNat 64 (extractDigit l lo hi i))) ∧
      t.getReg .x29 = BitVec.ofNat 64 (digitSum l lo hi) ∧
      t.getReg .x12 = BitVec.ofNat 64 (oddCount l lo hi) := by
  have hobl : (digitsResult l).obligs s := by fin_cases l <;> trivial
  have hr := (pathRun_sound {} Images.signImage 0x1cb4 s _ _ _ _ (digits_checked l)
    ((Oblig.all_iff s _).mp hobl)).1
  rw [digitsEntry_toState s l hp hs] at hr
  have hpc : ((digitsResult l).toState s).pc = 0x1cb4 := by fin_cases l <;> rfl
  refine ⟨hr, by fin_cases l <;> decide, hpc, ?_, ?_, ?_⟩
  · intro j
    have hm := digitsResult_mem l s j
    rw [hlo, hhi, digitWord_eq] at hm
    exact hm
  · rw [digitsResult_sum, hlo, hhi]
  · rw [digitsResult_odd, hlo, hhi]

private def wotsSavedRegs : List Reg :=
  [.x3, .x8, .x9, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x31]

abbrev wotsScratch (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d0)

private structure WotsPreserved (s t : MachineState) : Prop where
  regs : ∀ r ∈ wotsSavedRegs, t.getReg r = s.getReg r
  mem : Frame s t wotsScratch

private theorem WotsPreserved.trans {s t u : MachineState} (h : WotsPreserved s t)
    (h' : WotsPreserved t u) : WotsPreserved s u :=
  ⟨fun r hr => (h'.regs r hr).trans (h.regs r hr), h.mem.trans h'.mem⟩

private theorem WotsPreserved.word {s t : MachineState} (h : WotsPreserved s t)
    {a : Nat} {w : Word} (ha : a < 2 ^ 64) (hs : ¬ wotsScratch a) (hm : MemWord s a w) :
    MemWord t a w := (h.mem a ha hs).trans hm

private theorem WotsPreserved.params {s t : MachineState} (h : WotsPreserved s t)
    {l : Fin 4} (hs : HtParams l s) : HtParams l t :=
  ⟨(h.regs _ (by decide)).trans hs.layer,
    h.word (by decide) (by decide) hs.height,
    (h.regs _ (by decide)).trans hs.width,
    h.word (by decide) (by decide) hs.widthMem,
    h.word (by decide) (by decide) hs.chains,
    (h.regs _ (by decide)).trans hs.lowChains,
    (h.regs _ (by decide)).trans hs.highChains,
    (h.regs _ (by decide)).trans hs.lowLimit,
    (h.regs _ (by decide)).trans hs.highLimit,
    (h.regs _ (by decide)).trans hs.targetSum,
    (h.regs _ (by decide)).trans hs.counterLimit,
    h.word (by decide) (by decide) hs.sigPtr,
    h.word (by decide) (by decide) hs.count,
    h.word (by decide) (by decide) hs.maxOddMem⟩

private theorem WotsPreserved.ready {s t : MachineState} (h : WotsPreserved s t)
    {l : Fin 4} {tree : Word} {leaf i j : Nat} {child : Node}
    (hs : WotsReady l tree leaf i child s)
    (hp : t.pc = 0x1bbc) (hc : t.getReg .x18 = BitVec.ofNat 64 j) :
    WotsReady l tree leaf j child t :=
  ⟨hp, h.params hs.params, (h.regs _ (by decide)).trans hs.inputBase,
    (h.regs _ (by decide)).trans hs.outputBase,
    h.mem.node (by decide) (by decide) (by decide) hs.childMem,
    (h.regs _ (by decide)).trans hs.treeReg, h.word (by decide) (by decide) hs.treeMem,
    h.word (by decide) (by decide) hs.leafMem, hc⟩

def writesScratch (r : Result) : Bool :=
  r.st.mem.all (fun p => p.1.base.isNone && decide (wotsScratch p.1.off.toNat))

theorem scratchFrame {r : Result} (s : MachineState) (h : writesScratch r = true) :
    Frame s (r.toState s) wotsScratch := by
  apply Frame.of_result
  intro p hp
  have hw := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hb : p.1.base = none := by cases he : p.1.base <;> simp_all
  simpa only [Addr.eval, hb] using hw.2

private theorem wotsDigest_preserved (s : MachineState) (answer : BitVec 256)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200) :
    WotsPreserved s (writeHash (wotsDigestSetup.res.toState s) answer) := by
  refine ⟨?_, (scratchFrame s (by decide +kernel)).trans (Frame.of_hash _ answer ?_)⟩
  · intro r hr
    simp only [wotsSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact hi.symm | exact ho.symm
  · intro i
    change wotsScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide

private theorem digits_preserved (l : Fin 4) (s : MachineState) (hs : HtParams l s) :
    WotsPreserved s ((digitsResult l).toState s) := by
  refine ⟨?_, scratchFrame s (by fin_cases l <;> decide +kernel)⟩
  intro r hr
  simp only [wotsSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals fin_cases l <;>
    first | rfl | exact hs.width.symm | exact hs.lowChains.symm | exact hs.highChains.symm

shrincs_block wotsGuardCheck := symRunAux {} (signSlice 0x1c1c 4) 0x1c1c 4 hashBases
shrincs_block wotsLower := symRunAux {} (signSlice 0x1c2c 5) 0x1c2c 5 hashBases
shrincs_block wotsUpper := symRunAux {} (signSlice 0x1c40 1) 0x1c40 1 SymState.init
shrincs_block wotsSum := symRunAux {} (signSlice 0x1cb4 1) 0x1cb4 1 SymState.init
shrincs_block wotsOddCheck := symRunAux {} (signSlice 0x1cb8 3) 0x1cb8 3 SymState.init
shrincs_block wotsAccepted := pathRun {} Images.signImage 0x1cd8 2 0x1cc4 SymState.init
shrincs_block wotsAtLimit := symRunAux {} (signSlice 0x1cc8 1) 0x1cc8 1 SymState.init
shrincs_block wotsIncrement := pathRun {} Images.signImage 0x1bbc 3 0x1cd0 SymState.init

private theorem shift_loMask (x : Word) : (x <<< 1) >>> 1 = wotsLoMask x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold wotsLoMask
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h63 : i < 63
  · simp [h63, show 1 + i < 64 by omega, show ¬ (1 + i < 1) by omega]
  · have h63' : i = 63 := by omega
    subst h63'
    rfl

private theorem guard2_eq3 (ans : BitVec 256) :
    ((ans.extractLsb' 128 64 &&& 3#64) == 3#64) = decide (ans.extractLsb' 128 2 = 3#2) := by
  have heq : (ans.extractLsb' 128 64 &&& 3#64) = (ans.extractLsb' 128 2).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h2 : i < 2
    · interval_cases i <;> simp
    · have hpow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i by omega); omega
      have h0 : (3#64 : Word).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; simp [hi]
      simp [h2, h0]
  rw [heq]
  by_cases h : ans.extractLsb' 128 2 = 3#2
  · rw [decide_eq_true h, h]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h64
    apply h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h64
    simp only [BitVec.toNat_setWidth] at ht
    rwa [Nat.mod_eq_of_lt ((ans.extractLsb' 128 2).isLt.trans (by decide : 4 < 2 ^ 64))] at ht

private theorem wotsGuard_pc (s : MachineState) (ans : BitVec 256)
    (hm : MemWord s 0x2210 (ans.extractLsb' 128 64)) :
    (wotsGuardCheck.res.toState s).pc = if ans.extractLsb' 128 2 ≠ 3#2 then 0x1c2c else 0x1cc8 := by
  change (if (s.getMem 0x2210 &&& 3#64) == 3#64 then (0x1cc8 : Word) else 0x1c2c) = _
  rw [show s.getMem 0x2210 = _ from hm, guard2_eq3]
  by_cases h : ans.extractLsb' 128 2 = 3#2 <;> simp [h]

private theorem wotsLower_pc (s : MachineState) (l : Fin 4) (loRaw : Word)
    (hm : MemWord s 0x2200 loRaw) (hlim : s.getReg .x23 = BitVec.ofNat 64 (htLimLo l)) :
    (wotsLower.res.toState s).pc = if (wotsLoMask loRaw).toNat < htLimLo l then 0x1c40 else 0x1cc8 := by
  change (if !BitVec.ult ((s.getMem 0x2200 <<< 1) >>> 1) (s.getReg .x23)
    then (0x1cc8 : Word) else 0x1c40) = _
  rw [show s.getMem 0x2200 = loRaw from hm, shift_loMask, hlim]
  simp only [BitVec.ult, word_toNat_of_lt _ (htLimLo_lt l)]
  split <;> simp_all

private theorem wotsUpper_pc (s : MachineState) (l : Fin 4) (hi : Word)
    (hm : s.getReg .x15 = hi) (hlim : s.getReg .x24 = BitVec.ofNat 64 (htLimHi l)) :
    (wotsUpper.res.toState s).pc = if hi.toNat < htLimHi l then 0x1c44 else 0x1cc8 := by
  change (if !BitVec.ult (s.getReg .x15) (s.getReg .x24)
    then (0x1cc8 : Word) else 0x1c44) = _
  rw [hm, hlim]
  simp only [BitVec.ult, word_toNat_of_lt _ (htLimHi_lt l)]
  split <;> simp_all

private theorem wotsCheckBounds (h : Hash) (l : Fin 4) (ans : BitVec 256) (s : MachineState)
    (hp : s.pc = 0x1c1c) (hs : HtParams l s)
    (hm : MemNode s 0x2200 (loNode ans)) (hm2 : MemWord s 0x2210 (ans.extractLsb' 128 64))
    (hiBase : s.getReg .x31 = 0x2000) (hoBase : s.getReg .x3 = 0x2200) :
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    ∃ t c, Segment h s t c ∧ c.Fits 10 10 0 0 ∧ WotsPreserved s t ∧
      t.getReg .x18 = s.getReg .x18 ∧
      (ans.extractLsb' 128 2 ≠ 3#2 → t.getReg .x14 = lo ∧ t.getReg .x15 = hi) ∧
      t.pc = (if ans.extractLsb' 128 2 ≠ 3#2 ∧ lo.toNat < htLimLo l ∧ hi.toNat < htLimHi l then 0x1c44 else 0x1cc8) := by
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  let g := wotsGuardCheck.res.toState s
  have hg := Segment.ordinary h (signBlockSteps wotsGuardCheck (s := s)
    (signSlice_code (by decide) (by decide) (by decide))
    ((hashBases_toState s _ hiBase hoBase).trans (hp.symm ▸ setPC_self s)) trivial)
  have hpg : WotsPreserved s g := by
    refine ⟨?_, Frame.refl _ _⟩
    intro r hr
    cases r <;> first | rfl | exact hiBase.symm | exact hoBase.symm | (simp [wotsSavedRegs] at hr)
  have hpcg := wotsGuard_pc s ans hm2
  by_cases hgok : ans.extractLsb' 128 2 ≠ 3#2
  · rw [if_pos hgok] at hpcg
    let u := wotsLower.res.toState g
    have hu := Segment.ordinary h (signBlockSteps wotsLower (s := g)
      (signSlice_code (by decide) (by decide) (by decide))
      ((hashBases_toState g _ rfl rfl).trans (hpcg.symm ▸ setPC_self g)) trivial)
    have hlo : u.getReg .x14 = lo := by
      change (s.getMem 0x2200 <<< 1) >>> 1 = lo
      rw [show s.getMem 0x2200 = ans.extractLsb' 0 64 from hm.1, shift_loMask]
    have hhi : u.getReg .x15 = hi := hm.2
    have hpu : WotsPreserved g u := by
      refine ⟨?_, Frame.refl _ _⟩
      intro r hr
      cases r <;> first | rfl | (simp [wotsSavedRegs] at hr)
    have hpc := wotsLower_pc g l (ans.extractLsb' 0 64) hm.1 (hpg.params hs).lowLimit
    by_cases hlt : lo.toNat < htLimLo l
    · rw [if_pos hlt] at hpc
      let t := wotsUpper.res.toState u
      have ht := Segment.ordinary h (signBlockSteps wotsUpper (s := u)
        (signSlice_code (by decide) (by decide) (by decide)) (hpc ▸ SymState.init_toState u) trivial)
      have hpt : WotsPreserved u t := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
      exact ⟨t, _, (hg.trans hu).trans ht, by decide, (hpg.trans hpu).trans hpt, rfl, fun _ => ⟨hlo, hhi⟩,
        by
          have huPc := wotsUpper_pc u l hi hhi ((hpg.trans hpu).params hs).highLimit
          change t.pc = if ans.extractLsb' 128 2 ≠ 3#2 ∧ lo.toNat < htLimLo l ∧ hi.toNat < htLimHi l then 0x1c44 else 0x1cc8
          rw [if_congr (show (ans.extractLsb' 128 2 ≠ 3#2 ∧ lo.toNat < htLimLo l ∧ hi.toNat < htLimHi l) ↔ hi.toNat < htLimHi l by tauto) rfl rfl]
          exact huPc⟩
    · exact ⟨u, _, hg.trans hu, by decide, hpg.trans hpu, rfl, fun _ => ⟨hlo, hhi⟩,
        by
          change u.pc = if ans.extractLsb' 128 2 ≠ 3#2 ∧ lo.toNat < htLimLo l ∧ hi.toNat < htLimHi l then 0x1c44 else 0x1cc8
          rw [if_neg (fun h' => hlt h'.2.1)]
          exact hpc.trans (if_neg hlt)⟩
  · exact ⟨g, _, hg, by decide, hpg, rfl, fun h' => False.elim (hgok h'),
      by simpa only [hgok, false_and, if_false] using hpcg⟩

private theorem digitSum_lt_word (l : Fin 4) (lo hi : Word) :
    digitSum l lo hi < 2 ^ 64 := by
  have hs : digitSum l lo hi ≤ htL l * htW l := by
    unfold digitSum
    calc
      _ ≤ ∑ _ : Fin (htL l), htW l :=
        Finset.sum_le_sum (fun j _ => (extractDigit_lt_w l lo hi j).le)
      _ = _ := by simp
  exact hs.trans_lt (by fin_cases l <;> decide)

private theorem oddCount_lt_word (l : Fin 4) (lo hi : Word) :
    oddCount l lo hi < 2 ^ 64 := by
  have hs : oddCount l lo hi ≤ htL l := by
    unfold oddCount
    calc
      _ ≤ ∑ _ : Fin (htL l), 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = htL l := by simp
  exact hs.trans_lt ((htL_le_22 l).trans_lt (by decide))

private theorem wotsSum_pc (s : MachineState) (l : Fin 4) (lo hi : Word)
    (hs : s.getReg .x29 = BitVec.ofNat 64 (digitSum l lo hi))
    (ht : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l)) :
    (wotsSum.res.toState s).pc = if digitSum l lo hi = htTargetSum l then 0x1cb8 else 0x1cc8 := by
  change (if (s.getReg .x29 != s.getReg .x25) then (0x1cc8 : Word) else 0x1cb8) = _
  rw [hs, ht]
  by_cases he : digitSum l lo hi = htTargetSum l
  · simp [he]
  · have hb : htTargetSum l < 2 ^ 64 := by fin_cases l <;> decide
    have hword := word_neNat (digitSum_lt_word l lo hi) hb he
    simp [he, hword]

private theorem wotsOddCheck_pc (s : MachineState) (l : Fin 4) (lo hi : Word)
    (hodd : s.getReg .x12 = BitVec.ofNat 64 (oddCount l lo hi))
    (hmax : MemWord s 0x24e8 (BitVec.ofNat 64 (htMaxOdd l))) :
    (wotsOddCheck.res.toState s).pc = if oddCount l lo hi ≤ htMaxOdd l then 0x1cc4 else 0x1cc8 := by
  change (if BitVec.ult (s.getMem 0x24e8) (s.getReg .x12) then (0x1cc8 : Word) else 0x1cc4) = _
  have hm : htMaxOdd l < 2 ^ 64 := by fin_cases l <;> decide
  rw [show s.getMem 0x24e8 = _ from hmax, hodd]
  simp only [BitVec.ult, word_toNat_of_lt _ hm, word_toNat_of_lt _ (oddCount_lt_word l lo hi)]
  by_cases hle : oddCount l lo hi ≤ htMaxOdd l
  · simp [hle, show ¬ (htMaxOdd l < oddCount l lo hi) by omega]
  · simp [hle, show htMaxOdd l < oddCount l lo hi by omega]

private theorem wotsAnswer_iff (l : Fin 4) (ans : BitVec 256) :
    wotsAnswer l ans = true ↔
      (ans.extractLsb' 128 2 ≠ 3#2 ∧ (wotsLoMask (ans.extractLsb' 0 64)).toNat < htLimLo l ∧
        (ans.extractLsb' 64 64).toNat < htLimHi l) ∧
      digitSum l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) = htTargetSum l ∧
      oddCount l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) ≤ htMaxOdd l := by
  simp only [wotsAnswer, wotsAccept, Bool.and_eq_true, decide_eq_true_eq]
  tauto

def WotsDigits (l : Fin 4) (lo hi : Word) (s : MachineState) : Prop :=
  ∀ i : Fin (htL l), MemWord s (0x2320 + 8 * i.val) (BitVec.ofNat 64 (extractDigit l lo hi i))

private theorem wotsCheckDigest (h : Hash) (l : Fin 4) (ans : BitVec 256) (s : MachineState)
    (hp : s.pc = 0x1c1c) (hs : HtParams l s)
    (hm : MemNode s 0x2200 (loNode ans)) (hm2 : MemWord s 0x2210 (ans.extractLsb' 128 64))
    (hiBase : s.getReg .x31 = 0x2000) (hoBase : s.getReg .x3 = 0x2200) :
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    ∃ t c, Segment h s t c ∧ c.Fits 275 415 0 0 ∧ WotsPreserved s t ∧
      t.getReg .x18 = s.getReg .x18 ∧
      (if wotsAnswer l ans then t.pc = 0x1cd8 ∧ WotsDigits l lo hi t else t.pc = 0x1cc8) := by
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  obtain ⟨u, cb, hu, hb, hf, hcu, hregs, hpc⟩ := wotsCheckBounds h l ans s hp hs hm hm2 hiBase hoBase
  by_cases hlim : ans.extractLsb' 128 2 ≠ 3#2 ∧ lo.toNat < htLimLo l ∧ hi.toNat < htLimHi l
  · have hpu : u.pc = 0x1c44 := hpc.trans (if_pos hlim)
    obtain ⟨hlo, hhi⟩ := hregs hlim.1
    let v := (digitsResult l).toState u
    obtain ⟨hd, hdc, hdpc, hdigits, hsum, hodd⟩ :=
      unpackWotsDigits_steps l lo hi u hpu (hf.params hs) hlo hhi
    have hfd := hf.trans (digits_preserved l u (hf.params hs))
    have hcv : v.getReg .x18 = s.getReg .x18 := by
      have hh : v.getReg .x18 = u.getReg .x18 := by fin_cases l <;> rfl
      exact hh.trans hcu
    let w := wotsSum.res.toState v
    have hw := Segment.ordinary h (signBlockSteps wotsSum (s := v)
      (signSlice_code (by decide) (by decide) (by decide)) (hdpc ▸ SymState.init_toState v) trivial)
    have hfw : WotsPreserved v w := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
    have hwcost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hsegment := (hu.trans (Segment.ordinary h hd)).trans hw
    have hcost := (hb.add hdc).add hwcost
    have hpcw := wotsSum_pc v l lo hi hsum (hfd.params hs).targetSum
    by_cases hsumOk : digitSum l lo hi = htTargetSum l
    · have hpw : w.pc = 0x1cb8 := hpcw.trans (if_pos hsumOk)
      let y := wotsOddCheck.res.toState w
      have hy := Segment.ordinary h (signBlockSteps wotsOddCheck (s := w)
        (signSlice_code (by decide) (by decide) (by decide)) (hpw ▸ SymState.init_toState w) trivial)
      have hfy : WotsPreserved w y := ⟨by intro r hr; cases r <;> first | rfl | (simp [wotsSavedRegs] at hr), Frame.refl _ _⟩
      have hycost : (⟨3, 3, 0, 0⟩ : Cost).Fits 3 3 0 0 := by decide
      have hpcy := wotsOddCheck_pc w l lo hi hodd ((hfd.trans hfw).params hs).maxOddMem
      by_cases hoddOk : oddCount l lo hi ≤ htMaxOdd l
      · have hpy : y.pc = 0x1cc4 := hpcy.trans (if_pos hoddOk)
        let t := wotsAccepted.res.toState y
        have ht := Segment.ordinary h (blockSteps wotsAccepted hpy trivial)
        have hft : WotsPreserved y t := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
        have htCost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
        have hacc := (wotsAnswer_iff l ans).mpr ⟨hlim, hsumOk, hoddOk⟩
        refine ⟨t, _, (hsegment.trans hy).trans ht, (hcost.add hycost).add htCost,
          ((hfd.trans hfw).trans hfy).trans hft, hcv, ?_⟩
        rw [if_pos hacc]
        exact ⟨rfl, hdigits⟩
      · have hacc : ¬ wotsAnswer l ans = true := fun he => hoddOk ((wotsAnswer_iff l ans).mp he).2.2
        refine ⟨y, _, hsegment.trans hy, (hcost.add hycost).relax (by decide) (by decide),
          (hfd.trans hfw).trans hfy, hcv, ?_⟩
        rw [if_neg hacc]
        exact hpcy.trans (if_neg hoddOk)
    · have hacc : ¬ wotsAnswer l ans = true := fun he => hsumOk ((wotsAnswer_iff l ans).mp he).2.1
      refine ⟨w, _, hsegment, hcost.relax (by decide) (by decide), hfd.trans hfw, hcv, ?_⟩
      rw [if_neg hacc]
      exact hpcw.trans (if_neg hsumOk)
  · have hacc : ¬ wotsAnswer l ans = true := fun he => hlim ((wotsAnswer_iff l ans).mp he).1
    refine ⟨u, cb, hu, hb.relax (by decide) (by decide), hf, hcu, ?_⟩
    rw [if_neg hacc]
    exact hpc.trans (if_neg hlim)

/-- State on a successful WOTS trial, before the counter is saved and XMSS construction starts. -/
structure WotsFound (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1cd8
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr
  withinLimit : ctr ≤ (htGm l)
  params : HtParams l s
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x9 = tree
  leafMem : MemWord s 0x2488 (BitVec.ofNat 64 leaf)
  digits : let ans := h (reqWotsDigest l.val leaf ctr tree child)
    WotsDigits l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) s
  accepted : wotsAnswer l (h (reqWotsDigest l.val leaf ctr tree child)) = true

private theorem wotsLimit_pc (s : MachineState) (l : Fin 4) (ctr : Nat) (hc : ctr ≤ (htGm l))
    (hi : s.getReg .x18 = BitVec.ofNat 64 ctr) (hmax : s.getReg .x26 = BitVec.ofNat 64 (htGm l)) :
    (wotsAtLimit.res.toState s).pc = if ctr = (htGm l) then 0x1ccc else 0x1cd0 := by
  change (if !(s.getReg .x18 == s.getReg .x26) then (0x1cd0 : Word) else 0x1ccc) = _
  rw [hi, hmax]
  by_cases he : ctr = (htGm l)
  · simp [he]
  · have hb : htGm l < 2 ^ 64 := by fin_cases l <;> decide
    have hword := word_neNat (hc.trans_lt hb) hb he
    simp [he, hword]

def wotsTrialAccept (h : Hash) (l : Fin 4) (tree : Word) (leaf : Nat) (child : Node)
    (ctr : Nat) : Bool :=
  wotsAnswer l (h (reqWotsDigest l.val leaf ctr tree child))

private theorem wotsTrial (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) (hl : leaf < 4096) (hc : ctr ≤ (htGm l))
    (hs : WotsReady l tree leaf ctr child s) :
    ∃ t c, Segment h s t c ∧ c.Fits 302 571 1 1 ∧ Frame s t wotsScratch ∧
      (if wotsTrialAccept h l tree leaf child ctr then WotsFound h l tree leaf ctr child t
        else if ctr = (htGm l) then t.pc = 0x1ccc else WotsReady l tree leaf (ctr + 1) child t) := by
  let d := h (reqWotsDigest l.val leaf ctr tree child)
  let post := writeHash (wotsDigestSetup.res.toState s) d
  obtain ⟨hpre, hpost, hm, hm2⟩ := wotsDigest_steps h l tree leaf ctr child s hs hl hc
  have hfp := wotsDigest_preserved s d hs.inputBase hs.outputBase
  obtain ⟨t, c, ht, hcost, hf, hctr, hend⟩ :=
    wotsCheckDigest h l d post hpost (hfp.params hs.params) hm hm2 rfl rfl
  have hkeep := hfp.trans hf
  have hcounter : t.getReg .x18 = BitVec.ofNat 64 ctr := hctr.trans hs.counter
  have hseg := hpre.trans ht
  have hcost' := Cost.Fits.add (show (⟨24, 153, 1, 1⟩ : Cost).Fits 24 153 1 1 by decide) hcost
  change (if wotsTrialAccept h l tree leaf child ctr then _ else _) at hend
  by_cases ha : wotsTrialAccept h l tree leaf child ctr = true
  · rw [if_pos ha] at hend
    have hfound : WotsFound h l tree leaf ctr child t :=
      ⟨hend.1, hcounter, hc, hkeep.params hs.params,
        (hkeep.regs _ (by decide)).trans hs.inputBase, (hkeep.regs _ (by decide)).trans hs.outputBase,
        (hkeep.regs _ (by decide)).trans hs.treeReg, hkeep.word (by decide) (by decide) hs.leafMem,
        hend.2, ha⟩
    exact ⟨t, _, hseg, hcost'.relax (by decide) (by decide), hkeep.mem, if_pos ha ▸ hfound⟩
  · rw [if_neg ha] at hend
    let v := wotsAtLimit.res.toState t
    have hv := Segment.ordinary h (signBlockSteps wotsAtLimit (s := t)
      (signSlice_code (by decide) (by decide) (by decide)) (hend ▸ SymState.init_toState t) trivial)
    have hvCost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hv' : WotsPreserved t v := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
    have hpcv := wotsLimit_pc t l ctr hc hcounter (hkeep.params hs.params).counterLimit
    by_cases hlast : ctr = (htGm l)
    · refine ⟨v, _, hseg.trans hv, (hcost'.add hvCost).relax (by decide) (by decide),
        (hkeep.trans hv').mem, ?_⟩
      rw [if_neg ha, if_pos hlast]
      exact hpcv.trans (if_pos hlast)
    · have hpc : v.pc = 0x1cd0 := hpcv.trans (if_neg hlast)
      let u := wotsIncrement.res.toState v
      have hu := Segment.ordinary h (blockSteps wotsIncrement hpc trivial)
      have huCost : (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 := by decide
      have hfu : WotsPreserved v u := by
        refine ⟨?_, Frame.refl _ _⟩
        intro r hr
        cases r <;> first | rfl | (simp [wotsSavedRegs] at hr)
      have hfinal := (hkeep.trans hv').trans hfu
      have hcu : u.getReg .x18 = BitVec.ofNat 64 (ctr + 1) := by
        change t.getReg .x18 + 1 = _
        rw [hcounter]
        exact word_addNat ctr 1
      refine ⟨u, _, (hseg.trans hv).trans hu, ((hcost'.add hvCost).add huCost).relax
        (by decide) (by decide), hfinal.mem, ?_⟩
      rw [if_neg ha, if_neg hlast]
      exact hfinal.ready hs rfl hcu

/-- Grind WOTS_DIGEST until the first acceptance or exhaustion of the layer counter. -/
theorem wotsGrind (h : Hash) (l : Fin 4) (tree : Word) (leaf : Nat) (child : Node) (s : MachineState)
    (hl : leaf < 4096) (hs : WotsReady l tree leaf 0 child s) :
    let tries := Spec.findCtrSteps (wotsTrialAccept h l tree leaf child) ((htGm l) + 1) 0
    ∃ t c, Segment h s t c ∧ c.Fits (302 * tries) (571 * tries) tries tries ∧
      Frame s t (fun a => (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d0)) ∧
      match Spec.findWotsCtrF h l leaf tree child with
      | none => t.pc = 0x1ccc
      | some ctr => WotsFound h l tree leaf ctr child t := by
  let accept := wotsTrialAccept h l tree leaf child
  let ready := fun i t => Frame s t wotsScratch ∧ WotsReady l tree leaf i child t
  let found := fun i t => Frame s t wotsScratch ∧ WotsFound h l tree leaf i child t
  let failed := fun t : MachineState => Frame s t wotsScratch ∧ t.pc = 0x1ccc
  have step (i : Nat) (t : MachineState) (hi : i ≤ (htGm l)) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 302 571 1 1 ∧
        (if accept i then found i u else if i = (htGm l) then failed u else ready (i + 1) u) := by
    obtain ⟨u, c, hu, hcost, hframe, hend⟩ := wotsTrial h l tree leaf i child t hl hi ht.2
    refine ⟨u, c, hu, hcost, ?_⟩
    have hf := ht.1.trans hframe
    dsimp only [accept, ready, found, failed]
    by_cases ha : wotsTrialAccept h l tree leaf child i = true
    · rw [if_pos ha] at hend ⊢
      exact ⟨hf, hend⟩
    · rw [if_neg ha] at hend ⊢
      by_cases he : i = (htGm l)
      · rw [if_pos he] at hend ⊢
        exact ⟨hf, hend⟩
      · rw [if_neg he] at hend ⊢
        exact ⟨hf, hend⟩
  obtain ⟨t, c, ht, hc, he⟩ := grindLoop h accept (htGm l) 302 571 ready found failed step
    (htGm l) 0 s (Nat.zero_add _) ⟨Frame.refl _ _, hs⟩
  change match Spec.findWotsCtrF h l leaf tree child with
    | none => failed t
    | some ctr => found ctr t at he
  refine ⟨t, c, ht, hc, ?_⟩
  cases hcase : Spec.findWotsCtrF h l leaf tree child <;> rw [hcase] at he <;> exact he

end ShrincsGolfCandidate.V3.SignHtGrind
