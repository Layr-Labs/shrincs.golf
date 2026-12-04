import ShrincsGolfCandidate.V3.SignCommon

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

open Requests Digits BgsCode

private def layerStart (l : Fin 4) : SymState :=
  { SymState.init with
    regs := (RegFile.init.set .x3 (.c 0x2200)).set .x31 (.c 0x2000)
    mem := [(⟨none, 0x2480⟩, .c (BitVec.ofNat 64 l.val))] }

private theorem layerStart_toState (s : MachineState) (l : Fin 4)
    (hp : s.pc = 0x1ab0) (ho : s.getReg .x3 = 0x2200)
    (hl : MemWord s 0x2480 (BitVec.ofNat 64 l.val)) (hiB : s.getReg .x31 = 0x2000) :
    (layerStart l).toState s 0x1ab0 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact ho.symm | exact hiB.symm
  · funext a
    change (if a = (0x2480 : Word) then BitVec.ofNat 64 l.val else s.getMem a) = s.getMem a
    split
    · rename_i he
      rw [he]
      exact hl.symm
    · rfl

shrincs_block htStart0 := pathRun {} Images.signImage 0x1d34 95 0x1ab0 (layerStart 0)
shrincs_block htStart1 := pathRun {} Images.signImage 0x1d34 95 0x1ab0 (layerStart 1)
shrincs_block htStart2 := pathRun {} Images.signImage 0x1d34 95 0x1ab0 (layerStart 2)
shrincs_block htStart3 := pathRun {} Images.signImage 0x1d34 95 0x1ab0 (layerStart 3)

private def htStartResult (l : Fin 4) : Result :=
  ![htStart0.res, htStart1.res, htStart2.res, htStart3.res] l

private theorem htStart_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1d34 95 0x1ab0 (layerStart l) = some (htStartResult l) := by
  fin_cases l
  · exact htStart0
  · exact htStart1
  · exact htStart2
  · exact htStart3

def htTritBase : Fin 4 → Nat
  | ⟨0, _⟩ => 55
  | ⟨1, _⟩ => 76
  | ⟨2, _⟩ => 98
  | ⟨3, _⟩ => 118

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
  tritPtr : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l)))
  count : MemWord s 0x24e0 (BitVec.ofNat 64 (htN l))

structure WotsReady (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1d34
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
    ((htStartResult l).toState s).pc = 0x1d34 := by
  fin_cases l <;> rfl

private theorem htLeafWord (x : Nat) (hx : x < 2 ^ 64) (n : Nat) (hn : 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ n - 1) = BitVec.ofNat 64 (x % 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have ha := Nat.lt_of_le_of_lt (Nat.sub_le (2 ^ n) 1) hn
  have hb := (Nat.mod_lt x (Nat.two_pow_pos n)).trans hn
  rw [BitVec.toNat_and, word_toNat_of_lt _ hx, word_toNat_of_lt _ ha, word_toNat_of_lt _ hb,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Load the layer parameters, split off the current leaf index, and initialize WOTS grinding. -/
theorem htStart_steps (l : Fin 4) (idx : Fin HT_TOTAL_TREES) (child : Node) (s : MachineState)
    (hp : s.pc = 0x1ab0)
    (hl : MemWord s 0x2480 (BitVec.ofNat 64 l.val))
    (ht : MemWord s 0x2478 (BitVec.ofNat 64 (idx.val / 2 ^ Spec.layerShift l)))
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hc : MemNode s 0x2240 child) :
    ∃ (t : MachineState) (c : Cost), Steps Images.signImage s c.steps c.cycles t ∧ c.Fits 95 95 0 0 ∧
      WotsReady l (Spec.htTreeAddr idx.val l) (Spec.htLeafIdx idx.val l) 0 child t ∧
      Frame s t (fun a => 0x2478 ≤ a ∧ a < 0x24e8) := by
  let t := (htStartResult l).toState s
  have hobl : (htStartResult l).obligs s := by fin_cases l <;> trivial
  have hr := (pathRun_sound {} Images.signImage 0x1d34 s _ _ _ _ (htStart_checked l)
    ((Oblig.all_iff s _).mp hobl)).1
  rw [layerStart_toState s l hp ho hl hi] at hr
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
  have hi' : t.getReg .x31 = 0x2000 := by fin_cases l <;> first | rfl | exact hi
  have ho' : t.getReg .x3 = 0x2200 := by fin_cases l <;> rfl
  have hctr : t.getReg .x18 = BitVec.ofNat 64 0 := by fin_cases l <;> rfl
  have htree' := htStart_tree l s
  have hleaf' := htStart_leaf l s
  dsimp only at hleaf'
  rw [htree] at htree'
  rw [hleaf] at hleaf'
  have hf : Frame s t (fun a => 0x2478 ≤ a ∧ a < 0x24e8) := by
    apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel
  exact ⟨t, ⟨(htStartResult l).steps, (htStartResult l).cycles, 0, 0⟩, hr,
    by fin_cases l <;> decide, ⟨htStart_pc l s, htStart_params l s, hi', ho', hc',
      htree'.1, htree'.2, hleaf', hctr⟩, hf⟩

shrincs_block wotsDigestSetup := pathRun {} Images.signImage 0 28 0x1d34 hashBases

private def wotsDigestHeader (l f c : Word) : Word :=
  (l <<< 8) ||| 36 ||| (f <<< 12) ||| (c <<< 24)

private theorem wotsDigestHeader_eq (l f c : Nat)
    (hl : l < 4) (hf : f < 4096) (hc : c < 2 ^ 24) :
    wotsDigestHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c) =
      w0WotsDigest l f c := by
  have hlo : 36 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hmid : 36 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hhi : 36 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 < 2 ^ 48 := by omega
  unfold wotsDigestHeader
  change (((BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 36) ||| (BitVec.ofNat 64 f <<< 12)) ||| (BitVec.ofNat 64 c <<< 24) = _
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) (BitVec.ofNat 64 36)]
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
    Segment h s t ⟨22, 151, 1, 1⟩ ∧ t.pc = 0x1d8c ∧ MemNode t 0x2200 (loNode (h query)) ∧
      MemWord t 0x2210 ((h query).extractLsb' 128 64) ∧ MemWord t 0x2218 ((h query).extractLsb' 192 64) := by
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
      have hmax : htGm l < 2 ^ 24 := by fin_cases l <;> decide
      rw [hs.params.layer, hleaf, hs.counter, hs.treeReg, hc0, hc1,
        wotsDigestHeader_eq _ _ _ l.isLt hl (hc.trans_lt hmax)] at hw
      exact hw
  exact ⟨hp.trans hh, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

private def digitsEntry (l : Fin 4) : SymState :=
  { hashBases with regs :=
      ((hashBases.regs.set .x19 (.c (BitVec.ofNat 64 (htW l)))).set
        .x21 (.c (BitVec.ofNat 64 (htLLo l)))).set .x22 (.c (BitVec.ofNat 64 (htLHi l))) }

private theorem digitsEntry_toState (s : MachineState) (l : Fin 4) (hp : s.pc = 0x1dc8)
    (hs : HtParams l s) (hiB : s.getReg .x31 = 0x2000) (hoB : s.getReg .x3 = 0x2200) : (digitsEntry l).toState s 0x1dc8 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hs.width.symm | exact hs.lowChains.symm | exact hs.highChains.symm |
    exact hiB.symm | exact hoB.symm

shrincs_block digits0 := pathRun {} Images.signImage 0x1e20 190 0x1dc8 (digitsEntry 0)
shrincs_block digits1 := pathRun {} Images.signImage 0x1e20 190 0x1dc8 (digitsEntry 1)
shrincs_block digits2 := pathRun {} Images.signImage 0x1e20 190 0x1dc8 (digitsEntry 2)
shrincs_block digits3 := pathRun {} Images.signImage 0x1e20 190 0x1dc8 (digitsEntry 3)

private def digitsResult (l : Fin 4) : Result :=
  ![digits0.res, digits1.res, digits2.res, digits3.res] l

private theorem digits_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1e20 190 0x1dc8 (digitsEntry l) = some (digitsResult l) := by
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

private theorem digitAt_mod (l : Fin 4) (lo hi : Word) (i : Fin (htL l)) :
    digitAt l (BitVec.ofNat 64 (lo.toNat % htLimLo l)) hi i.val = extractDigit l lo hi i := by
  unfold digitAt extractDigit
  have hlt : lo.toNat % htLimLo l < 2 ^ 64 :=
    (Nat.mod_lt _ (htLimLo_pos l)).trans (htLimLo_lt l)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem digitsResult_sum (l : Fin 4) (lo hi : Word) (s : MachineState)
    (hlo : s.getReg .x14 = BitVec.ofNat 64 (lo.toNat % htLimLo l)) (hhi : s.getReg .x15 = hi) :
    ((digitsResult l).toState s).getReg .x29 = BitVec.ofNat 64 (digitSum l lo hi) := by
  have h :
      ((digitsResult l).toState s).getReg .x29 =
        digitWordSum l (s.getReg .x14) (s.getReg .x15) (htL l) := by
    fin_cases l <;> rfl
  rw [h, hlo, hhi, digitWordSum_eq, ← Fin.sum_univ_eq_sum_range]
  congr 1
  unfold digitSum
  exact Finset.sum_congr rfl (fun i _ => digitAt_mod l lo hi i)

/-- Write the base-w digits of the two digest words and accumulate their exact sum. -/
theorem unpackWotsDigits_steps (l : Fin 4) (lo hi : Word) (s : MachineState)
    (hp : s.pc = 0x1dc8) (hs : HtParams l s)
    (hlo : s.getReg .x14 = BitVec.ofNat 64 (lo.toNat % htLimLo l)) (hhi : s.getReg .x15 = hi)
    (hiB : s.getReg .x31 = 0x2000) (hoB : s.getReg .x3 = 0x2200) :
    let t := (digitsResult l).toState s
    let c : Cost := ⟨(digitsResult l).steps, (digitsResult l).cycles, 0, 0⟩
    Steps Images.signImage s c.steps c.cycles t ∧
      c.Fits 190 320 0 0 ∧ t.pc = 0x1e20 ∧
      (∀ i : Fin (htL l), MemWord t (0x2320 + 8 * i.val) (BitVec.ofNat 64 (extractDigit l lo hi i))) ∧
      t.getReg .x29 = BitVec.ofNat 64 (digitSum l lo hi) := by
  have hobl : (digitsResult l).obligs s := by fin_cases l <;> trivial
  have hr := (pathRun_sound {} Images.signImage 0x1e20 s _ _ _ _ (digits_checked l)
    ((Oblig.all_iff s _).mp hobl)).1
  rw [digitsEntry_toState s l hp hs hiB hoB] at hr
  have hpc : ((digitsResult l).toState s).pc = 0x1e20 := by fin_cases l <;> rfl
  refine ⟨hr, by fin_cases l <;> decide, hpc, ?_, ?_⟩
  · intro j
    have hm := digitsResult_mem l s j
    rw [hlo, hhi, digitWord_eq, digitAt_mod] at hm
    exact hm
  · exact digitsResult_sum l lo hi s hlo hhi

private def wotsSavedRegs : List Reg :=
  [.x3, .x8, .x9, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x31]

private abbrev wotsScratch (a : Nat) : Prop :=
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
    h.word (by decide) (by decide) hs.tritPtr,
    h.word (by decide) (by decide) hs.count⟩

private theorem WotsPreserved.ready {s t : MachineState} (h : WotsPreserved s t)
    {l : Fin 4} {tree : Word} {leaf i j : Nat} {child : Node}
    (hs : WotsReady l tree leaf i child s)
    (hp : t.pc = 0x1d34) (hc : t.getReg .x18 = BitVec.ofNat 64 j) :
    WotsReady l tree leaf j child t :=
  ⟨hp, h.params hs.params, (h.regs _ (by decide)).trans hs.inputBase,
    (h.regs _ (by decide)).trans hs.outputBase,
    h.mem.node (by decide) (by decide) (by decide) hs.childMem,
    (h.regs _ (by decide)).trans hs.treeReg, h.word (by decide) (by decide) hs.treeMem,
    h.word (by decide) (by decide) hs.leafMem, hc⟩

private def writesScratch (r : Result) : Bool :=
  r.st.mem.all (fun p => p.1.base.isNone && decide (wotsScratch p.1.off.toNat))

private theorem scratchFrame {r : Result} (s : MachineState) (h : writesScratch r = true) :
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
    cases r <;> first | (simp [wotsSavedRegs] at hr; done) | exact hi.symm | exact ho.symm | rfl
  · intro i
    change wotsScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide

private theorem digits_preserved (l : Fin 4) (s : MachineState) (hs : HtParams l s)
    (hiB : s.getReg .x31 = 0x2000) (hoB : s.getReg .x3 = 0x2200) :
    WotsPreserved s ((digitsResult l).toState s) := by
  refine ⟨?_, scratchFrame s (by fin_cases l <;> decide +kernel)⟩
  intro r hr
  fin_cases l <;> cases r <;>
    first | rfl | exact hs.width.symm | exact hs.lowChains.symm | exact hs.highChains.symm |
      exact hiB.symm | exact hoB.symm | (simp [wotsSavedRegs] at hr)

shrincs_block wotsLower := symRunAux {} (signSlice 0x1d8c 4) 0x1d8c 4 hashBases
shrincs_block wotsUpper := symRunAux {} (signSlice 0x1d9c 1) 0x1d9c 1 SymState.init
shrincs_block wotsTrit := symRunAux {} (signSlice 0x1da0 9) 0x1da0 9 hashBases
shrincs_block wotsModLo := symRunAux {} (signSlice 0x1dc4 1) 0x1dc4 1 SymState.init
shrincs_block wotsSum := symRunAux {} (signSlice 0x1e20 1) 0x1e20 1 SymState.init
shrincs_block wotsAccepted := pathRun {} Images.signImage 0x1e38 2 0x1e24 SymState.init
shrincs_block wotsAtLimit := symRunAux {} (signSlice 0x1e28 1) 0x1e28 1 SymState.init
shrincs_block wotsIncrement := pathRun {} Images.signImage 0x1d34 3 0x1e30 SymState.init

private theorem wotsLower_pc (s : MachineState) (l : Fin 4) (lo : Word)
    (hm : MemWord s 0x2200 lo) (hlim : s.getReg .x23 = BitVec.ofNat 64 (htLimLo l)) :
    (wotsLower.res.toState s).pc = if lo.toNat < 4 * htLimLo l then 0x1d9c else 0x1e28 := by
  change (if !BitVec.ult (s.getMem 0x2200) (s.getReg .x23 <<< 2)
    then (0x1e28 : Word) else 0x1d9c) = _
  have hsh : s.getReg .x23 <<< 2 = BitVec.ofNat 64 (4 * htLimLo l) := by
    rw [hlim, word_shiftNat, show htLimLo l * 2 ^ 2 = 4 * htLimLo l by omega]
  rw [show s.getMem 0x2200 = lo from hm, hsh]
  simp only [BitVec.ult, word_toNat_of_lt _ (htLimLo4_lt l)]
  split <;> simp_all

private theorem wotsUpper_pc (s : MachineState) (l : Fin 4) (hi : Word)
    (hm : s.getReg .x15 = hi) (hlim : s.getReg .x24 = BitVec.ofNat 64 (htLimHi l)) :
    (wotsUpper.res.toState s).pc = if hi.toNat < htLimHi l then 0x1da0 else 0x1e28 := by
  change (if !BitVec.ult (s.getReg .x15) (s.getReg .x24)
    then (0x1e28 : Word) else 0x1da0) = _
  rw [hm, hlim]
  simp only [BitVec.ult, word_toNat_of_lt _ (htLimHi_lt l)]
  split <;> simp_all

private theorem wotsTrit_pc (s : MachineState) (w2 w3 : Word)
    (h2 : MemWord s 0x2210 w2) (h3 : MemWord s 0x2218 w3) :
    (wotsTrit.res.toState s).pc = if wotsTritOk w2 w3 then 0x1dc4 else 0x1e28 := by
  change (if rv64_remu (rv64_remu (s.getMem 0x2210) 3#64 + rv64_remu (s.getMem 0x2218) 3#64) 3#64 != 1#64
    then (0x1e28 : Word) else 0x1dc4) = _
  rw [show s.getMem 0x2210 = w2 from h2, show s.getMem 0x2218 = w3 from h3]
  have heq : (rv64_remu (rv64_remu w2 3#64 + rv64_remu w3 3#64) 3#64 == 1#64) = wotsTritOk w2 w3 := by
    have h3nat : (3#64 : Word).toNat = 3 := by decide
    have hr2 : (rv64_remu w2 3#64).toNat = w2.toNat % 3 := by simp [rv64_remu, h3nat]
    have hr3 : (rv64_remu w3 3#64).toNat = w3.toNat % 3 := by simp [rv64_remu, h3nat]
    have hsum : (rv64_remu w2 3#64 + rv64_remu w3 3#64).toNat = w2.toNat % 3 + w3.toNat % 3 := by
      rw [BitVec.toNat_add, hr2, hr3, Nat.mod_eq_of_lt]
      omega
    have hrem : (rv64_remu (rv64_remu w2 3#64 + rv64_remu w3 3#64) 3#64).toNat =
        (w2.toNat % 3 + w3.toNat % 3) % 3 := by
      rw [rv64_remu, if_neg (by decide), BitVec.toNat_umod, h3nat, hsum]
    unfold wotsTritOk
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h1 := congrArg BitVec.toNat h
      simpa only [hrem, show (1#64 : Word).toNat = 1 from rfl] using h1
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa only [hrem, show (1#64 : Word).toNat = 1 from rfl] using h
  by_cases h : wotsTritOk w2 w3 = true
  · have h' : (rv64_remu (rv64_remu w2 3#64 + rv64_remu w3 3#64) 3#64 != 1#64) = false := by
      simp [bne, heq, h]
    simp [h, h']
  · have h' : (rv64_remu (rv64_remu w2 3#64 + rv64_remu w3 3#64) 3#64 != 1#64) = true := by
      simp [bne, heq, h]
    simp [h, h']

private theorem modLo_eq (l : Fin 4) (w0 : Word) :
    rv64_remu w0 (BitVec.ofNat 64 (htLimLo l)) = BitVec.ofNat 64 (w0.toNat % htLimLo l) := by
  have hm := htLimLo_lt l
  have h0 : BitVec.ofNat 64 (htLimLo l) ≠ 0#64 :=
    word_neNat hm (by decide) (Nat.ne_of_gt (htLimLo_pos l))
  apply BitVec.eq_of_toNat_eq
  simp only [rv64_remu, beq_iff_eq, if_neg h0, BitVec.toNat_umod,
    word_toNat_of_lt _ hm, word_toNat_of_lt _ ((Nat.mod_lt _ (htLimLo_pos l)).trans hm)]

private theorem wotsCheckBounds (h : Hash) (l : Fin 4) (lo hi w2 w3 : Word) (s : MachineState)
    (hp : s.pc = 0x1d8c) (hs : HtParams l s) (hm : MemNode s 0x2200 (lo, hi))
    (hm2 : MemWord s 0x2210 w2) (hm3 : MemWord s 0x2218 w3)
    (hiBase : s.getReg .x31 = 0x2000) (hoBase : s.getReg .x3 = 0x2200) :
    ∃ t c, Segment h s t c ∧ c.Fits 15 45 0 0 ∧ WotsPreserved s t ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x15 = hi ∧
      (if lo.toNat < 4 * htLimLo l ∧ hi.toNat < htLimHi l ∧ wotsTritOk w2 w3 = true
        then t.pc = 0x1dc8 ∧ t.getReg .x14 = BitVec.ofNat 64 (lo.toNat % htLimLo l)
        else t.pc = 0x1e28) := by
  let u := wotsLower.res.toState s
  have hu := Segment.ordinary h (signBlockSteps wotsLower (s := s)
    (signSlice_code (by decide) (by decide) (by decide))
    ((hashBases_toState s _ hiBase hoBase).trans (hp.symm ▸ setPC_self s)) trivial)
  have hlo : u.getReg .x14 = lo := hm.1
  have hhi : u.getReg .x15 = hi := hm.2
  have hpu : WotsPreserved s u := by
    refine ⟨?_, Frame.refl _ _⟩
    intro r hr
    cases r <;> first | rfl | exact hiBase.symm | exact hoBase.symm | (simp [wotsSavedRegs] at hr)
  have hpc := wotsLower_pc s l lo hm.1 hs.lowLimit
  by_cases hlt : lo.toNat < 4 * htLimLo l
  · rw [if_pos hlt] at hpc
    let v := wotsUpper.res.toState u
    have hv := Segment.ordinary h (signBlockSteps wotsUpper (s := u)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc ▸ SymState.init_toState u) trivial)
    have hpv : WotsPreserved u v := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
    have hpcv := wotsUpper_pc u l hi hhi (hpu.params hs).highLimit
    by_cases hhiOk : hi.toNat < htLimHi l
    · rw [if_pos hhiOk] at hpcv
      let w := wotsTrit.res.toState v
      have hw := Segment.ordinary h (signBlockSteps wotsTrit (s := v)
        (signSlice_code (by decide) (by decide) (by decide))
        ((hashBases_toState v _ (by exact (hpv.regs _ (by decide)).trans (hpu.regs _ (by decide) |>.trans hiBase))
          (by exact (hpv.regs _ (by decide)).trans (hpu.regs _ (by decide) |>.trans hoBase))).trans (hpcv.symm ▸ setPC_self v)) trivial)
      have hpw : WotsPreserved v w := by
        refine ⟨?_, Frame.refl _ _⟩
        intro r hr
        cases r <;> first | rfl | exact ((hpv.regs _ (by decide)).trans ((hpu.regs _ (by decide)).trans hiBase)).symm |
          exact ((hpv.regs _ (by decide)).trans ((hpu.regs _ (by decide)).trans hoBase)).symm |
          (simp [wotsSavedRegs] at hr)
      have hm2v : MemWord v 0x2210 w2 := hm2
      have hm3v : MemWord v 0x2218 w3 := hm3
      have hpcw := wotsTrit_pc v w2 w3 hm2v hm3v
      by_cases htrit : wotsTritOk w2 w3 = true
      · rw [if_pos htrit] at hpcw
        let t := wotsModLo.res.toState w
        have ht := Segment.ordinary h (signBlockSteps wotsModLo (s := w)
          (signSlice_code (by decide) (by decide) (by decide)) (hpcw ▸ SymState.init_toState w) trivial)
        have hpt : WotsPreserved w t :=
          ⟨fun r hr => by cases r <;> first | rfl | (simp [wotsSavedRegs] at hr), Frame.refl _ _⟩
        have hx14 : t.getReg .x14 = BitVec.ofNat 64 (lo.toNat % htLimLo l) := by
          change rv64_remu (w.getReg .x14) (w.getReg .x23) = _
          have hw14 : w.getReg .x14 = lo := hlo
          have hw23 : w.getReg .x23 = BitVec.ofNat 64 (htLimLo l) :=
            ((hpw.params (hpv.params (hpu.params hs))).lowLimit)
          rw [hw14, hw23, modLo_eq]
        refine ⟨t, _, ((hu.trans hv).trans hw).trans ht, by decide,
          ((hpu.trans hpv).trans hpw).trans hpt, rfl, hhi, ?_⟩
        rw [if_pos ⟨hlt, hhiOk, htrit⟩]
        exact ⟨rfl, hx14⟩
      · refine ⟨w, _, (hu.trans hv).trans hw, by decide, (hpu.trans hpv).trans hpw, rfl, hhi, ?_⟩
        rw [if_neg (by simp [htrit])]
        exact hpcw.trans (if_neg htrit)
    · refine ⟨v, _, hu.trans hv, by decide, hpu.trans hpv, rfl, hhi, ?_⟩
      rw [if_neg (by simp [hhiOk])]
      exact hpcv.trans (if_neg hhiOk)
  · refine ⟨u, _, hu, by decide, hpu, rfl, hhi, ?_⟩
    rw [if_neg (by simp [hlt])]
    exact hpc.trans (if_neg hlt)

private theorem digitSum_lt_word (l : Fin 4) (lo hi : Word) :
    digitSum l lo hi < 2 ^ 64 := by
  have hs : digitSum l lo hi ≤ htL l * htW l := by
    unfold digitSum
    calc
      _ ≤ ∑ _ : Fin (htL l), htW l :=
        Finset.sum_le_sum (fun j _ => (extractDigit_lt_w l lo hi j).le)
      _ = _ := by simp
  exact hs.trans_lt (by fin_cases l <;> decide)

private theorem wotsSum_pc (s : MachineState) (l : Fin 4) (lo hi : Word)
    (hs : s.getReg .x29 = BitVec.ofNat 64 (digitSum l lo hi))
    (ht : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l)) :
    (wotsSum.res.toState s).pc = if digitSum l lo hi = htTargetSum l then 0x1e24 else 0x1e28 := by
  change (if (s.getReg .x29 != s.getReg .x25) then (0x1e28 : Word) else 0x1e24) = _
  rw [hs, ht]
  by_cases he : digitSum l lo hi = htTargetSum l
  · simp [he]
  · have hb : htTargetSum l < 2 ^ 64 := by fin_cases l <;> decide
    have hword := word_neNat (digitSum_lt_word l lo hi) hb he
    simp [he, hword]

private theorem wotsAccept_iff (l : Fin 4) (lo hi w2 w3 : Word) :
    wotsAccept l lo hi w2 w3 = true ↔
      (lo.toNat < 4 * htLimLo l ∧ hi.toNat < htLimHi l ∧ wotsTritOk w2 w3 = true) ∧
      digitSum l lo hi = htTargetSum l := by
  simp only [wotsAccept, wotsAccept4Pair, Bool.and_eq_true, decide_eq_true_eq]
  tauto

def WotsDigits (l : Fin 4) (lo hi : Word) (s : MachineState) : Prop :=
  ∀ i : Fin (htL l), MemWord s (0x2320 + 8 * i.val) (BitVec.ofNat 64 (extractDigit l lo hi i))

private theorem wotsCheckDigest (h : Hash) (l : Fin 4) (lo hi w2 w3 : Word) (s : MachineState)
    (hp : s.pc = 0x1d8c) (hs : HtParams l s) (hm : MemNode s 0x2200 (lo, hi))
    (hm2 : MemWord s 0x2210 w2) (hm3 : MemWord s 0x2218 w3)
    (hiBase : s.getReg .x31 = 0x2000) (hoBase : s.getReg .x3 = 0x2200) :
    ∃ t c, Segment h s t c ∧ c.Fits 207 370 0 0 ∧ WotsPreserved s t ∧
      t.getReg .x18 = s.getReg .x18 ∧
      (if wotsAccept l lo hi w2 w3 then t.pc = 0x1e38 ∧ WotsDigits l lo hi t else t.pc = 0x1e28) := by
  obtain ⟨u, cb, hu, hb, hf, hcu, hhi, hpc⟩ :=
    wotsCheckBounds h l lo hi w2 w3 s hp hs hm hm2 hm3 hiBase hoBase
  by_cases hlim : lo.toNat < 4 * htLimLo l ∧ hi.toNat < htLimHi l ∧ wotsTritOk w2 w3 = true
  · rw [if_pos hlim] at hpc
    obtain ⟨hpu, hlo⟩ := hpc
    let v := (digitsResult l).toState u
    have huB : u.getReg .x31 = 0x2000 := (hf.regs .x31 (by simp [wotsSavedRegs])).trans hiBase
    have huO : u.getReg .x3 = 0x2200 := (hf.regs .x3 (by simp [wotsSavedRegs])).trans hoBase
    obtain ⟨hd, hdc, hdpc, hdigits, hsum⟩ :=
      unpackWotsDigits_steps l lo hi u hpu (hf.params hs) hlo hhi huB huO
    have hfd := hf.trans (digits_preserved l u (hf.params hs) huB huO)
    have hcv : v.getReg .x18 = s.getReg .x18 := by
      have hh : v.getReg .x18 = u.getReg .x18 := by fin_cases l <;> rfl
      exact hh.trans hcu
    let w := wotsSum.res.toState v
    have hw := Segment.ordinary h (signBlockSteps wotsSum (s := v)
      (signSlice_code (by decide) (by decide) (by decide)) (hdpc ▸ SymState.init_toState v) trivial)
    have hfw : WotsPreserved v w :=
      ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
    have hwcost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hsegment := (hu.trans (Segment.ordinary h hd)).trans hw
    have hcost := (hb.add hdc).add hwcost
    have hpcw := wotsSum_pc v l lo hi hsum (hfd.params hs).targetSum
    by_cases hsumOk : digitSum l lo hi = htTargetSum l
    · have hpw : w.pc = 0x1e24 := hpcw.trans (if_pos hsumOk)
      let t := wotsAccepted.res.toState w
      have ht := Segment.ordinary h (blockSteps wotsAccepted hpw trivial)
      have hft : WotsPreserved w t := ⟨by intro r _; cases r <;> rfl, Frame.refl _ _⟩
      have htCost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
      have hacc := (wotsAccept_iff l lo hi w2 w3).mpr ⟨hlim, hsumOk⟩
      refine ⟨t, _, hsegment.trans ht, (hcost.add htCost).relax (by decide) (by decide),
        (hfd.trans hfw).trans hft, hcv, ?_⟩
      rw [if_pos hacc]
      exact ⟨rfl, hdigits⟩
    · have hacc : ¬ wotsAccept l lo hi w2 w3 = true := fun he => hsumOk ((wotsAccept_iff l lo hi w2 w3).mp he).2
      refine ⟨w, _, hsegment, hcost.relax (by decide) (by decide), hfd.trans hfw, hcv, ?_⟩
      rw [if_neg hacc]
      exact hpcw.trans (if_neg hsumOk)
  · rw [if_neg hlim] at hpc
    have hacc : ¬ wotsAccept l lo hi w2 w3 = true := fun he => hlim ((wotsAccept_iff l lo hi w2 w3).mp he).1
    refine ⟨u, cb, hu, hb.relax (by decide) (by decide), hf, hcu, ?_⟩
    rw [if_neg hacc]
    exact hpc

/-- State on a successful WOTS trial, before the counter is saved and XMSS construction starts. -/
structure WotsFound (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) : Prop where
  pc : s.pc = 0x1e38
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr
  withinLimit : ctr ≤ (htGm l)
  params : HtParams l s
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x9 = tree
  leafMem : MemWord s 0x2488 (BitVec.ofNat 64 leaf)
  digits : let d := h (reqWotsDigest l.val leaf ctr tree child)
    WotsDigits l (d.extractLsb' 0 64) (d.extractLsb' 64 64) s

private theorem wotsLimit_pc (s : MachineState) (l : Fin 4) (ctr : Nat) (hc : ctr ≤ (htGm l))
    (hi : s.getReg .x18 = BitVec.ofNat 64 ctr) (hmax : s.getReg .x26 = BitVec.ofNat 64 (htGm l)) :
    (wotsAtLimit.res.toState s).pc = if ctr = (htGm l) then 0x1e2c else 0x1e30 := by
  change (if !(s.getReg .x18 == s.getReg .x26) then (0x1e30 : Word) else 0x1e2c) = _
  rw [hi, hmax]
  by_cases he : ctr = (htGm l)
  · simp [he]
  · have hb : htGm l < 2 ^ 64 := by fin_cases l <;> decide
    have hword := word_neNat (hc.trans_lt hb) hb he
    simp [he, hword]

def wotsTrialAccept (h : Hash) (l : Fin 4) (tree : Word) (leaf : Nat) (child : Node)
    (ctr : Nat) : Bool :=
  Spec.wotsAcceptAns l (h (reqWotsDigest l.val leaf ctr tree child))

private theorem wotsTrial (h : Hash) (l : Fin 4) (tree : Word) (leaf ctr : Nat) (child : Node)
    (s : MachineState) (hl : leaf < 4096) (hc : ctr ≤ (htGm l))
    (hs : WotsReady l tree leaf ctr child s) :
    ∃ t c, Segment h s t c ∧ c.Fits 237 530 1 1 ∧ Frame s t wotsScratch ∧
      (if wotsTrialAccept h l tree leaf child ctr then WotsFound h l tree leaf ctr child t
        else if ctr = (htGm l) then t.pc = 0x1e2c else WotsReady l tree leaf (ctr + 1) child t) := by
  let d := h (reqWotsDigest l.val leaf ctr tree child)
  let post := writeHash (wotsDigestSetup.res.toState s) d
  let lo := d.extractLsb' 0 64
  let hi := d.extractLsb' 64 64
  let w2 := d.extractLsb' 128 64
  let w3 := d.extractLsb' 192 64
  obtain ⟨hpre, hpost, hm, hm2, hm3⟩ := wotsDigest_steps h l tree leaf ctr child s hs hl hc
  have hfp := wotsDigest_preserved s d hs.inputBase hs.outputBase
  obtain ⟨t, c, ht, hcost, hf, hctr, hend⟩ :=
    wotsCheckDigest h l lo hi w2 w3 post hpost (hfp.params hs.params) hm hm2 hm3 rfl rfl
  have hkeep := hfp.trans hf
  have hcounter : t.getReg .x18 = BitVec.ofNat 64 ctr := hctr.trans hs.counter
  have hseg := hpre.trans ht
  have hcost' := Cost.Fits.add (show (⟨22, 151, 1, 1⟩ : Cost).Fits 27 156 1 1 by decide) hcost
  change (if wotsTrialAccept h l tree leaf child ctr then _ else _) at hend
  by_cases ha : wotsTrialAccept h l tree leaf child ctr = true
  · rw [if_pos ha] at hend
    have hfound : WotsFound h l tree leaf ctr child t :=
      ⟨hend.1, hcounter, hc, hkeep.params hs.params,
        (hkeep.regs _ (by decide)).trans hs.inputBase, (hkeep.regs _ (by decide)).trans hs.outputBase,
        (hkeep.regs _ (by decide)).trans hs.treeReg, hkeep.word (by decide) (by decide) hs.leafMem, hend.2⟩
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
    · have hpc : v.pc = 0x1e30 := hpcv.trans (if_neg hlast)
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
    ∃ t c, Segment h s t c ∧ c.Fits (237 * tries) (530 * tries) tries tries ∧
      Frame s t (fun a => (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d0)) ∧
      match Spec.findWotsCtrF h l leaf tree child with
      | none => t.pc = 0x1e2c
      | some ctr => WotsFound h l tree leaf ctr child t := by
  let accept := wotsTrialAccept h l tree leaf child
  let ready := fun i t => Frame s t wotsScratch ∧ WotsReady l tree leaf i child t
  let found := fun i t => Frame s t wotsScratch ∧ WotsFound h l tree leaf i child t
  let failed := fun t : MachineState => Frame s t wotsScratch ∧ t.pc = 0x1e2c
  have step (i : Nat) (t : MachineState) (hi : i ≤ (htGm l)) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 237 530 1 1 ∧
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
  obtain ⟨t, c, ht, hc, he⟩ := grindLoop h accept (htGm l) 237 530 ready found failed step
    (htGm l) 0 s (Nat.zero_add _) ⟨Frame.refl _ _, hs⟩
  change match Spec.findWotsCtrF h l leaf tree child with
    | none => failed t
    | some ctr => found ctr t at he
  refine ⟨t, c, ht, hc, ?_⟩
  cases hcase : Spec.findWotsCtrF h l leaf tree child <;> rw [hcase] at he <;> exact he

shrincs_block xmssParentBranch := symRunAux {} (signSlice 0x20f0 1) 0x20f0 1 SymState.init
shrincs_block xmssParentRequest := pathRun {noAlias := true} Images.signImage 0 28 0x20f4 hashBases
shrincs_block xmssParentStore := pathRun {} Images.signImage 0x20f0 10 0x215c hashBases

structure XmssParentReady (l : Fin 4) (tree : Word) (height p count : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x20f0
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  parent : s.getReg .x23 = BitVec.ofNat 64 p
  countReg : s.getReg .x24 = BitVec.ofNat 64 count
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def xmssHeader (l h p : Word) : Word :=
  (l <<< 8) ||| 32 ||| (h <<< 12) ||| (p <<< 16)

private theorem xmssHeader_eq (l height p : Nat) (hl : l < 4) (hh : height < 16) (hp : p < 512) :
    xmssHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 height) (BitVec.ofNat 64 p) = w0XmssNode l height p := by
  have ha : 32 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 32 + l * 2 ^ 8 + height * 2 ^ 12 < 2 ^ 16 := by omega
  have hc : 32 + l * 2 ^ 8 + height * 2 ^ 12 + p * 2 ^ 16 < 2 ^ 28 := by omega
  change ((((BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 32) ||| (BitVec.ofNat 64 height <<< 12)) |||
    (BitVec.ofNat 64 p <<< 16)) = _
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) (BitVec.ofNat 64 32)]
  rw [word_or_shift 32 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ height 12 ha (hb.trans (by decide)),
    word_or_shift _ p 16 hb (hc.trans (by decide))]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hh,
    Nat.mod_eq_of_lt (hp.trans (by decide : 512 < 4096))]
  simp only [Nat.mul_comm l, Nat.mul_comm height, Nat.mul_comm p]

private theorem xmssAddress (s : MachineState) (p shift off : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) :
    (s.getReg .x23 <<< shift) + BitVec.ofNat 64 (0x5000 + off) =
      BitVec.ofNat 64 (0x5000 + p * 2 ^ shift + off) := by
  rw [hp, word_shiftNat, word_addNat]
  congr 1
  omega

private theorem xmssRequest_obligs {s : MachineState} {p : Nat}
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hsmall : p < 512) :
    xmssParentRequest.res.obligs s := by
  have valid (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) 8 = true := by
    rw [xmssAddress s p 5 o hp]
    apply word_access
    · change 0x5000 + p * 32 + o + 8 ≤ 16777216
      omega
    · omega
  have separate (o low : Nat) (ho : o ≤ 24) (hlow : low < 0x5000) :
      ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) ≠ BitVec.ofNat 64 low := by
    rw [xmssAddress s p 5 o hp]
    have hb : 0x5000 + p * 2 ^ 5 + o < 0x9000 := by omega
    exact word_neNat (hb.trans (by decide)) (hlow.trans (by decide)) (by omega)
  simp only [xmssParentRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact separate 24 0x2000 (by decide) (by decide)
  · exact separate 24 0x2008 (by decide) (by decide)
  · exact separate 24 0x2010 (by decide) (by decide)
  · exact separate 24 0x2018 (by decide) (by decide)
  · exact separate 24 0x2020 (by decide) (by decide)
  · exact valid 24 (by decide) (by decide)
  · exact separate 16 0x2000 (by decide) (by decide)
  · exact separate 16 0x2008 (by decide) (by decide)
  · exact separate 16 0x2010 (by decide) (by decide)
  · exact separate 16 0x2018 (by decide) (by decide)
  · exact valid 16 (by decide) (by decide)
  · exact separate 8 0x2000 (by decide) (by decide)
  · exact separate 8 0x2008 (by decide) (by decide)
  · exact separate 8 0x2010 (by decide) (by decide)
  · exact valid 8 (by decide) (by decide)
  · exact separate 0 0x2000 (by decide) (by decide)
  · exact separate 0 0x2008 (by decide) (by decide)
  · exact valid 0 (by decide) (by decide)

private theorem xmssRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (xmssParentRequest.res.toState s) (0x2000 + 8 * i.val)
      (let a := s.getReg .x23 <<< 5
      ![xmssHeader (s.getReg .x8) (s.getReg .x22) (s.getReg .x23), s.getReg .x9,
        s.getMem (a + 0x5000), s.getMem (a + 0x5008), s.getMem (a + 0x5010),
        s.getMem (a + 0x5018), 0, 0] i) := by
  fin_cases i <;> rfl

private theorem xmssRequest_hash (h : Hash) (l : Fin 4) (tree : Word) (height p : Nat)
    (s : MachineState) (left right : Node)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val) (ht : s.getReg .x9 = tree)
    (hh : s.getReg .x22 = BitVec.ofNat 64 height) (hp : s.getReg .x23 = BitVec.ofNat 64 p)
    (hheight : height < 16) (hsmall : p < 512)
    (hm₀ : MemNode s (0x5000 + 16 * (2 * p)) left)
    (hm₁ : MemNode s (0x5000 + 16 * (2 * p + 1)) right) :
    let pre := xmssParentRequest.res.toState s
    let query := reqXmssNode l.val height p tree left right
    Segment h pre (writeHash pre (h query)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall xmssParentRequest s (xmssRequest_obligs hp hsmall) rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
      (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hu := xmssRequest_words s i
    have hword (o : Nat) : (s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + o) =
        BitVec.ofNat 64 (0x5000 + 32 * p + o) := by
      simpa only [Nat.reducePow, Nat.mul_comm 32 p] using xmssAddress s p 5 o hp
    have he0 : s.getMem ((s.getReg .x23 <<< 5) + 0x5000) = left.1 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 0)) = _
      rw [hword 0, Nat.add_zero, show 32 * p = 16 * (2 * p) by omega]
      exact hm₀.1
    have he1 : s.getMem ((s.getReg .x23 <<< 5) + 0x5008) = left.2 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 8)) = _
      rw [hword 8, show 32 * p = 16 * (2 * p) by omega]
      exact hm₀.2
    have he2 : s.getMem ((s.getReg .x23 <<< 5) + 0x5010) = right.1 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 16)) = _
      rw [hword 16, show 0x5000 + 32 * p + 16 = 0x5000 + 16 * (2 * p + 1) by omega]
      exact hm₁.1
    have he3 : s.getMem ((s.getReg .x23 <<< 5) + 0x5018) = right.2 := by
      change s.getMem ((s.getReg .x23 <<< 5) + BitVec.ofNat 64 (0x5000 + 24)) = _
      rw [hword 24, show 0x5000 + 32 * p + 24 = 0x5000 + 16 * (2 * p + 1) + 8 by omega]
      exact hm₁.2
    dsimp only at hu
    rw [he0, he1, he2, he3, hl, ht, hh, hp, xmssHeader_eq _ _ _ l.isLt hheight hsmall] at hu
    exact hu

private theorem xmssParentBranch_pc (s : MachineState) (p count : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hc : s.getReg .x24 = BitVec.ofNat 64 count)
    (hsmall : p ≤ count) (hcount : count ≤ 512) :
    (xmssParentBranch.res.toState s).pc = if p < count then 0x20f4 else 0x2180 := by
  change (if !BitVec.ult (s.getReg .x23) (s.getReg .x24) then (0x2180 : Word) else 0x20f4) = _
  have hb : count < 2 ^ 64 := hcount.trans_lt (by decide)
  rw [hp, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem xmssParentStore_mem (s : MachineState) (p : Nat)
    (hp : s.getReg .x23 = BitVec.ofNat 64 p) (hsmall : p < 512) :
    let a := 0x5000 + 16 * p
    let t := xmssParentStore.res.toState s
    xmssParentStore.res.obligs s ∧
      MemNode t a (s.getMem 0x2200, s.getMem 0x2208) ∧
      Frame s t (fun b => b = a ∨ b = a + 8) := by
  let a := 0x5000 + 16 * p
  let t := xmssParentStore.res.toState s
  have ha0 : (s.getReg .x23 <<< 4) + 0x5000 = BitVec.ofNat 64 a := by
    change (s.getReg .x23 <<< 4) + BitVec.ofNat 64 (0x5000 + 0) = _
    exact (xmssAddress s p 4 0 hp).trans (congrArg (BitVec.ofNat 64) (by dsimp [a]; omega))
  have ha1 : (s.getReg .x23 <<< 4) + 0x5008 = BitVec.ofNat 64 (a + 8) := by
    change (s.getReg .x23 <<< 4) + BitVec.ofNat 64 (0x5000 + 8) = _
    exact (xmssAddress s p 4 8 hp).trans (congrArg (BitVec.ofNat 64) (by dsimp [a]; omega))
  have hh : a + 16 < 0x9000 := by dsimp [a]; omega
  have ha_lt : a < 2 ^ 64 := (show a < 0x9000 by omega).trans (by decide)
  have ha1_lt : a + 8 < 2 ^ 64 := (show a + 8 < 0x9000 by omega).trans (by decide)
  have hab : a + 16 ≤ MEMORY_BYTES := hh.le.trans (by decide)
  have ha8 : a % 8 = 0 := by dsimp [a]; omega
  have hdiff : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (a + 8) := word_neNat ha_lt ha1_lt (by omega)
  have hmem (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (a + 8) then s.getMem 0x2208
      else if addr = BitVec.ofNat 64 a then s.getMem 0x2200 else s.getMem addr := by
    change (if addr = (s.getReg .x23 <<< 4) + 0x5008 then s.getMem 0x2208
      else if addr = (s.getReg .x23 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem addr) = _
    rw [ha0, ha1]
  refine ⟨?_, ?_, ?_⟩
  · change accessValid ((s.getReg .x23 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x23 <<< 4) + 0x5000) 8 = true
    rw [ha0, ha1]
    exact ⟨word_access (by omega : a + 8 + 8 ≤ MEMORY_BYTES) (by omega),
      word_access (by omega : a + 8 ≤ MEMORY_BYTES) ha8⟩
  · constructor
    · change t.getMem (BitVec.ofNat 64 a) = s.getMem 0x2200
      rw [hmem, if_neg hdiff, if_pos rfl]
    · change t.getMem (BitVec.ofNat 64 (a + 8)) = s.getMem 0x2208
      rw [hmem, if_pos rfl]
  · intro b hb hnot
    rw [hmem, if_neg (word_neNat hb ha1_lt (fun he => hnot (Or.inr he))),
      if_neg (word_neNat hb ha_lt (fun he => hnot (Or.inl he)))]

private theorem xmssParentStep (h : Hash) (l : Fin 4) (tree : Word)
    (height p count : Nat) (s : MachineState)
    (hs : XmssParentReady l tree height p count s) (hheight : height < 16)
    (hp : p < count) (hc : count ≤ 512) (left right : Node)
    (hleft : MemNode s (0x5000 + 16 * (2 * p)) left)
    (hright : MemNode s (0x5000 + 16 * (2 * p + 1)) right) :
    ∃ t c, Segment h s t c ∧ c.Fits 37 166 1 1 ∧ XmssParentReady l tree height (p + 1) count t ∧
      MemNode t (0x5000 + 16 * p) (loNode (h (reqXmssNode l.val height p tree left right))) ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧ t.getReg .x19 = s.getReg .x19 ∧ Frame s t (fun a => wotsScratch a ∨ a = 0x5000 + 16 * p ∨ a = 0x5000 + 16 * p + 8) := by
  let b := xmssParentBranch.res.toState s
  have hbranch : b.pc = 0x20f4 :=
    (xmssParentBranch_pc s p count hs.parent hs.countReg hp.le hc).trans (if_pos hp)
  have h₁ := Segment.ordinary h (signBlockSteps xmssParentBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hsmall := hp.trans_le hc
  have h₂ := Segment.ordinary h (hashBasesSteps xmssParentRequest hbranch hs.inputBase hs.outputBase
    (xmssRequest_obligs hs.parent hsmall))
  have h₃ := xmssRequest_hash h l tree height p b left right hs.layer hs.treeReg hs.heightReg hs.parent
    hheight hsmall ⟨hleft.1, hleft.2⟩ ⟨hright.1, hright.2⟩
  let pre := xmssParentRequest.res.toState b
  let ans := h (reqXmssNode l.val height p tree left right)
  let post := writeHash pre ans
  let t := xmssParentStore.res.toState post
  have hp' : post.getReg .x23 = BitVec.ofNat 64 p := hs.parent
  obtain ⟨hobl, hstore, hframe⟩ := xmssParentStore_mem post p hp' hsmall
  have h₄ := Segment.ordinary h (hashBasesSteps xmssParentStore (s := post) (by rfl) (by rfl) (by rfl) hobl)
  have hseg := ((h₁.trans h₂).trans h₃).trans h₄
  have hn : MemNode t (0x5000 + 16 * p) (loNode ans) := by
    exact ⟨hstore.1, hstore.2⟩
  have hfb : Frame s b wotsScratch := Frame.refl _ _
  have hpre := scratchFrame b (r := xmssParentRequest.res) (by decide +kernel)
  have hpost : Frame pre post wotsScratch := by
    apply Frame.of_hash
    intro i
    change wotsScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  have hf : Frame s post (fun a =>
      wotsScratch a ∨ a = 0x5000 + 16 * p ∨ a = 0x5000 + 16 * p + 8) :=
    ((hfb.trans hpre).trans hpost).weaken (fun _ hw => Or.inl hw)
  refine ⟨t, _, hseg, by decide, ⟨rfl, hs.layer, hs.treeReg, hs.heightReg, ?_, hs.countReg, rfl, rfl⟩,
    hn, rfl, rfl, rfl, hf.trans (hframe.weaken (fun _ hw => Or.inr hw))⟩
  change post.getReg .x23 + 1 = _
  rw [hp']
  exact word_addNat p 1

structure XmssRowEnd (l : Fin 4) (tree : Word) (height count : Nat) (s t : MachineState) : Prop where
  pc : t.pc = 0x2180
  layer : t.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : t.getReg .x9 = tree
  heightReg : t.getReg .x22 = BitVec.ofNat 64 height
  countReg : t.getReg .x24 = BitVec.ofNat 64 count
  inputBase : t.getReg .x31 = 0x2000
  outputBase : t.getReg .x3 = 0x2200
  target : t.getReg .x20 = s.getReg .x20
  sigPtr : t.getReg .x21 = s.getReg .x21
  active : t.getReg .x19 = s.getReg .x19
  outside : Frame s t (fun a =>
    ((0x2000 ≤ a ∧ a < 0x2220) ∨ (0x2320 ≤ a ∧ a < 0x23d0)) ∨
    (0x5000 ≤ a ∧ a < 0x5000 + 16 * count))

/-- Merge a complete row of XMSS children in place, one hash per parent. -/
theorem xmssMergeRow (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height count : Nat) (s : MachineState) (hh : height < 15) (hc : count ≤ 512)
    (hs : XmssParentReady l tree (height + 1) 0 count s)
    (hactive : 2 * count ≤ Spec.xmssLevelCount (htN l) height)
    (hm : NodeRow s 0x5000 (2 * count) (Spec.xmssNodeF h seed l tree height)) :
    ∃ t c, Segment h s t c ∧ c.Fits (37 * count + 1) (166 * count + 1) count count ∧
      XmssRowEnd l tree (height + 1) count s t ∧
      NodeRow t 0x5000 count (Spec.xmssNodeF h seed l tree (height + 1)) := by
  let children := Spec.xmssNodeF h seed l tree height
  let parents := Spec.xmssNodeF h seed l tree (height + 1)
  let written := fun a => wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x5000 + 16 * count)
  let inv := fun p t => XmssParentReady l tree (height + 1) p count t ∧
    FoldRow t 0x5000 count p children parents ∧
    t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧ t.getReg .x19 = s.getReg .x19 ∧ Frame s t written
  have advance (i : Nat) (t : MachineState) (hi : i < count) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 37 166 1 1 ∧ inv (i + 1) u := by
    obtain ⟨hl, hr⟩ := ht.2.1.children hi
    obtain ⟨u, c, hu, hcost, hready, hnode, hx20, hx21, hx19, hf⟩ :=
      xmssParentStep h l tree (height + 1) i count t ht.1 (by omega) hi hc _ _ hl hr
    have hlim : 0x5000 + 32 * count < 2 ^ 64 :=
      (show 0x5000 + 32 * count ≤ 0x9000 by omega).trans_lt (by decide)
    have hdisj : ∀ a, 0x5000 ≤ a → a < 0x5000 + 32 * count → ¬ wotsScratch a := by
      intro a ha _ h
      rcases h with h | h <;> omega
    have hw : Frame t u written := by
      apply hf.weaken
      intro a ha
      rcases ha with ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have hnode' : MemNode u (0x5000 + 16 * i) (parents i) := by
      change MemNode u _ (Spec.xmssNodeF h seed l tree (height + 1) i)
      rw [Spec.xmssNodeF, if_pos (show 2 * i + 1 < Spec.xmssLevelCount (htN l) height by omega)]
      exact hnode
    exact ⟨u, c, hu, hcost, hready, ht.2.1.next hi hlim hdisj hnode' hf,
      hx20.trans ht.2.2.1, hx21.trans ht.2.2.2.1, hx19.trans ht.2.2.2.2.1, ht.2.2.2.2.2.trans hw⟩
  have hinit : inv 0 s := ⟨hs, by intro i hi; simpa using hm i hi, rfl, rfl, rfl, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hcost, hend⟩ := countedLoop h inv 37 166 1 1 advance s hinit
  let u := xmssParentBranch.res.toState t
  have hp : u.pc = 0x2180 :=
    (xmssParentBranch_pc t count count hend.1.parent hend.1.countReg le_rfl hc).trans (if_neg (by omega))
  have hu : Segment h t u ⟨1, 1, 0, 0⟩ := Segment.ordinary h
    (signBlockSteps xmssParentBranch (s := t) (signSlice_code (by decide) (by decide) (by decide))
      (hend.1.pc ▸ SymState.init_toState t) trivial)
  have hcost' := Cost.Fits.add hcost (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide)
  have hm' := hend.2.1.finish
  exact ⟨u, _, ht.trans hu, by simpa only [Nat.one_mul, Nat.add_zero] using hcost',
    ⟨hp, hend.1.layer, hend.1.treeReg, hend.1.heightReg, hend.1.countReg,
      hend.1.inputBase, hend.1.outputBase, hend.2.2.1, hend.2.2.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2⟩,
    fun i hi => ⟨(hm' i hi).1, (hm' i hi).2⟩⟩

shrincs_block xmssOddBranch := symRunAux {} (signSlice 0x2180 2) 0x2180 2 SymState.init
shrincs_block xmssPromote := pathRun {} Images.signImage 0x21b0 11 0x2188 SymState.init
shrincs_block xmssAdvance := pathRun {} Images.signImage 0x20a8 5 0x21b0 SymState.init
shrincs_block xmssFinish := pathRun {} Images.signImage 0x1ab0 11 0x21c0 hashBases

private theorem xmssOddBranch_pc (s : MachineState) (n : Nat)
    (hn : n ≤ 1024) (hcount : s.getReg .x19 = BitVec.ofNat 64 n) :
    (xmssOddBranch.res.toState s).pc = if n % 2 = 0 then 0x21b0 else 0x2188 := by
  change (if (s.getReg .x19 &&& 1#64) == 0#64 then (0x21b0 : Word) else 0x2188) = _
  have hm := htLeafWord n (hn.trans_lt (by decide)) 1 (by decide)
  have he : BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 := by decide
  rw [he] at hm
  rw [hcount, hm]
  by_cases hn' : n % 2 = 0
  · simp [hn']
  · have hb : n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne := word_neNat (hb.trans (by decide)) (by decide) hn'
    simp [hn', hne]

private theorem xmssPred_word (n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + (-1 : Word) = BitVec.ofNat 64 (n - 1) := by
  conv_lhs => rw [show n = n - 1 + 1 by omega, ← word_addNat, add_assoc,
    show (1#64 + (-1 : Word)) = (0 : Word) by decide, add_zero]

private theorem xmssPromote_steps (s : MachineState) (n : Nat) (node : Node)
    (hp : s.pc = 0x2188) (hn : 1 < n) (hb : n ≤ 1024)
    (hcount : s.getReg .x19 = BitVec.ofNat 64 n)
    (hpairs : s.getReg .x24 = BitVec.ofNat 64 (n / 2))
    (hnode : MemNode s (0x5000 + 16 * (n - 1)) node) :
    let t := xmssPromote.res.toState s
    Steps Images.signImage s 10 10 t ∧ t.pc = 0x21b0 ∧
      MemNode t (0x5000 + 16 * (n / 2)) node ∧
      Frame s t (fun a => a = 0x5000 + 16 * (n / 2) ∨ a = 0x5000 + 16 * (n / 2) + 8) := by
  let src := 0x5000 + 16 * (n - 1)
  let dst := 0x5000 + 16 * (n / 2)
  let hs := xmssPromote.res.toState s
  have ha (off : Nat) :
      ((s.getReg .x19 + (-1 : Word)) <<< 4) + BitVec.ofNat 64 (0x5000 + off) =
        BitVec.ofNat 64 (src + off) := by
    rw [hcount, xmssPred_word _ (by omega), word_shiftNat, word_addNat]
    congr 1
    dsimp [src]
    omega
  have hd (off : Nat) :
      (s.getReg .x24 <<< 4) + BitVec.ofNat 64 (0x5000 + off) = BitVec.ofNat 64 (dst + off) := by
    rw [hpairs, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have validSrc (off : Nat) (ho : off ≤ 8) (ha : off % 8 = 0) : accessValid (BitVec.ofNat 64 (src + off)) 8 = true := by
    apply word_access
    · unfold MEMORY_BYTES
      dsimp [src]
      omega
    · dsimp [src]
      omega
  have validDst (off : Nat) (ho : off ≤ 8) (ha : off % 8 = 0) : accessValid (BitVec.ofNat 64 (dst + off)) 8 = true := by
    apply word_access
    · unfold MEMORY_BYTES
      dsimp [dst]
      omega
    · dsimp [dst]
      omega
  have h0 := ha 0
  have h8 := ha 8
  have hd0 := hd 0
  have hd8 := hd 8
  simp only [Nat.add_zero] at h0 hd0
  have hobl : xmssPromote.res.obligs s := by
    change accessValid ((s.getReg .x24 <<< 4) + 0x5008#64) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 4) + 0x5000#64) 8 = true ∧
      accessValid (((s.getReg .x19 + -1) <<< 4) + 0x5008#64) 8 = true ∧
      accessValid (((s.getReg .x19 + -1) <<< 4) + 0x5000#64) 8 = true
    rw [hd8, hd0, h8, h0]
    exact ⟨validDst 8 (by decide) (by decide), validDst 0 (by decide) (by decide),
      validSrc 8 (by decide) (by decide), validSrc 0 (by decide) (by decide)⟩
  have hmem (a : Word) : hs.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then node.2
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = (s.getReg .x24 <<< 4) + 0x5008#64 then
      s.getMem (((s.getReg .x19 + -1) <<< 4) + 0x5008#64) else
      if a = (s.getReg .x24 <<< 4) + 0x5000#64 then
      s.getMem (((s.getReg .x19 + -1) <<< 4) + 0x5000#64) else s.getMem a) = _
    rw [hd8, hd0, h8, h0, show s.getMem (BitVec.ofNat 64 src) = _ from hnode.1,
      show s.getMem (BitVec.ofNat 64 (src + 8)) = _ from hnode.2]
  have hlt : dst + 8 < 0x9000 := by dsimp [dst]; omega
  exact ⟨blockSteps xmssPromote hp hobl, rfl, nodeStore (hlt.trans (by decide)) hmem⟩

/-- Finish the active row, including promotion of an unpaired final child. -/
theorem xmssPromoteOdd (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height n : Nat) (s t : MachineState)
    (hn : n = Spec.xmssLevelCount (htN l) height) (hb : n ≤ 1024) (hpos : 1 < n)
    (hr : XmssRowEnd l tree (height + 1) (n / 2) s t)
    (hs : s.getReg .x19 = BitVec.ofNat 64 n)
    (children : NodeRow s 0x5000 n (Spec.xmssNodeF h seed l tree height))
    (parents : NodeRow t 0x5000 (n / 2) (Spec.xmssNodeF h seed l tree (height + 1))) :
    ∃ u c, Segment h t u c ∧ c.Fits 12 12 0 0 ∧ u.pc = 0x21b0 ∧
      u.getReg .x8 = BitVec.ofNat 64 l.val ∧ u.getReg .x9 = tree ∧
      u.getReg .x19 = BitVec.ofNat 64 n ∧ u.getReg .x22 = BitVec.ofNat 64 (height + 1) ∧
      u.getReg .x20 = t.getReg .x20 ∧ u.getReg .x21 = t.getReg .x21 ∧
      u.getReg .x31 = 0x2000 ∧ u.getReg .x3 = 0x2200 ∧
      NodeRow u 0x5000 ((n + 1) / 2) (Spec.xmssNodeF h seed l tree (height + 1)) ∧
      Frame t u (fun a => a = 0x5000 + 16 * (n / 2) ∨ a = 0x5000 + 16 * (n / 2) + 8) := by
  let v := xmssOddBranch.res.toState t
  have hbStep := signBlockSteps xmssOddBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hr.pc ▸ SymState.init_toState t) trivial
  have hc : t.getReg .x19 = BitVec.ofNat 64 n := hr.active.trans hs
  have hpc := xmssOddBranch_pc t n hb hc
  by_cases he : n % 2 = 0
  · have hrow : (n + 1) / 2 = n / 2 := by omega
    refine ⟨v, _, Segment.ordinary h hbStep, by decide, hpc.trans (if_pos he), hr.layer,
      hr.treeReg, hc, hr.heightReg, rfl, rfl, hr.inputBase, hr.outputBase, ?_, Frame.refl _ _⟩
    rw [hrow]
    exact parents
  · have hlast : n - 1 = 2 * (n / 2) := by omega
    have hcNode := children (n - 1) (by omega)
    have hslot : 0x5000 + 16 * (n - 1) + 8 < 0x9000 := by omega
    have hkeep := hr.outside.node (hslot.trans (by decide)) (by omega)
      (by omega) hcNode
    let node := Spec.xmssNodeF h seed l tree height (n - 1)
    let u := xmssPromote.res.toState v
    obtain ⟨hstep, hpu, hw, hf⟩ :=
      xmssPromote_steps v n node (hpc.trans (if_neg he)) hpos hb hc hr.countReg hkeep
    refine ⟨u, _, Segment.ordinary h (hbStep.trans hstep), by decide, hpu, hr.layer,
      hr.treeReg, hc, hr.heightReg, rfl, rfl, hr.inputBase, hr.outputBase, ?_, hf⟩
    intro i hi
    by_cases hj : i = n / 2
    · subst i
      rw [Spec.xmssNodeF, if_neg (show ¬ 2 * (n / 2) + 1 < Spec.xmssLevelCount (htN l) height by
        rw [← hn]
        omega)]
      simpa only [node, hlast] using hw
    · have hsmall : i < n / 2 := by omega
      have hlt : 0x5000 + 16 * i + 8 < 0x9000 := by omega
      exact hf.node (hlt.trans (by decide)) (by omega) (by omega) (parents i hsmall)

/-- Transfer the XMSS root to the digest input of the next layer. -/
theorem xmssFinish_steps {s : MachineState} {l : Fin 4} {root : Node}
    (hp : s.pc = 0x21c0) (hl : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hr : MemNode s 0x5000 root) :
    let t := xmssFinish.res.toState s
    Steps Images.signImage s 8 8 t ∧ t.pc = 0x1ab0 ∧
      MemNode t 0x2240 root ∧ MemWord t 0x2480 (BitVec.ofNat 64 (l.val + 1)) ∧
      Frame s t (fun a => a = 0x2240 ∨ a = 0x2248 ∨ a = 0x2480) := by
  refine ⟨hashBasesSteps xmssFinish hp hi ho trivial, rfl, ⟨hr.1, hr.2⟩, ?_,
    Frame.of_constant_writes s xmssFinish.res _ (by decide +kernel)⟩
  change s.getReg .x8 + 1 = _
  rw [hl]
  exact word_addNat l.val 1

shrincs_block xmssCapture := pathRun {noAlias := true} Images.signImage 0x20e0 9 0x20b8 SymState.init
shrincs_block xmssAuthChoice := symRunAux {} (signSlice 0x20b0 2) 0x20b0 2 SymState.init
shrincs_block xmssAuthZero := pathRun {} Images.signImage 0x20e0 3 0x20d8 SymState.init
shrincs_block xmssPairsInit := pathRun {} Images.signImage 0x20f0 5 0x20e0 SymState.init
shrincs_block xmssLevelBranch := symRunAux {} (signSlice 0x20a8 2) 0x20a8 2 SymState.init

/-- Save the sibling for this XMSS level and initialize the parent index. -/
private theorem xmssCapture_steps (s : MachineState) (idx dst : Nat) (node : Node)
    (hp : s.pc = 0x20b8) (hi : s.getReg .x5 = BitVec.ofNat 64 idx)
    (hd : s.getReg .x21 = BitVec.ofNat 64 dst) (hidx : idx < 1024)
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0)
    (hm : MemNode s (0x5000 + 16 * idx) node) :
    let t := xmssCapture.res.toState s
    Steps Images.signImage s 8 8 t ∧ t.pc = 0x20e0 ∧ MemNode t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let t := xmssCapture.res.toState s
  let a := 0x5000 + 16 * idx
  have haBound : a + 8 < 0x9000 := by dsimp [a]; omega
  have hdBound : dst + 8 < 2 ^ 64 :=
    (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have hd0 : dst < 2 ^ 64 := (show dst ≤ dst + 8 by omega).trans_lt hdBound
  have ha0 : a < 2 ^ 64 := (show a < 0x9000 by omega).trans (by decide)
  have ha1 : a + 8 < 2 ^ 64 := haBound.trans (by decide)
  have hload0 :
      (s.getReg .x5 <<< 4) + 0x5000 = BitVec.ofNat 64 a := by
    change (s.getReg .x5 <<< 4) + BitVec.ofNat 64 0x5000 = _
    rw [hi, word_shiftNat, word_addNat]
    exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hload1 :
      (s.getReg .x5 <<< 4) + 0x5008 = BitVec.ofNat 64 (a + 8) := by
    change (s.getReg .x5 <<< 4) + BitVec.ofNat 64 0x5008 = _
    rw [hi, word_shiftNat, word_addNat]
    exact congrArg (BitVec.ofNat 64) (by dsimp [a]; omega)
  have hdst1 : s.getReg .x21 + 8 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd]
    exact word_addNat dst 8
  have hvalidDst0 : accessValid (s.getReg .x21) 8 = true := by
    rw [hd]
    exact word_access ((show dst + 8 ≤ 0xbe0 by omega).trans (by decide)) halign
  have hvalidDst1 : accessValid (s.getReg .x21 + 8) 8 = true := by
    rw [hdst1]
    exact word_access (hbound.trans (by decide)) (by omega)
  have hvalidLoad0 : accessValid ((s.getReg .x5 <<< 4) + 0x5000) 8 = true := by
    rw [hload0]
    exact word_access (haBound.le.trans (by decide)) (by dsimp [a]; omega)
  have hvalidLoad1 : accessValid ((s.getReg .x5 <<< 4) + 0x5008) 8 = true := by
    rw [hload1]
    apply word_access
    · have h : a + 16 ≤ 0x9000 := by dsimp [a]; omega
      exact h.trans (by decide)
    · dsimp [a]
      omega
  have hne :
      (s.getReg .x5 <<< 4) + 0x5008 ≠ s.getReg .x21 := by
    rw [hload1, hd]
    exact word_neNat ha1 hd0 (by dsimp [a]; omega)
  have hdz : s.getReg .x21 + 0#64 = s.getReg .x21 := add_zero _
  have hobl : xmssCapture.res.obligs s := by
    simp only [xmssCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨hvalidDst1, ?_, hvalidLoad1, ?_, hvalidLoad0⟩
    · rw [hdz]
      change (s.getReg .x5 <<< 4) + 0x5008 ≠ s.getReg .x21
      exact hne
    · rw [hdz]
      exact hvalidDst0
  have hword (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (dst + 8) then node.2
      else if addr = BitVec.ofNat 64 dst then node.1 else s.getMem addr := by
    change (if addr = s.getReg .x21 + 8 then s.getMem ((s.getReg .x5 <<< 4) + 0x5008)
      else if addr = s.getReg .x21 + 0#64 then s.getMem ((s.getReg .x5 <<< 4) + 0x5000)
      else s.getMem addr) = _
    rw [hdz, hdst1, hd, hload1, hload0, show s.getMem (BitVec.ofNat 64 a) = _ from hm.1,
      show s.getMem (BitVec.ofNat 64 (a + 8)) = _ from hm.2]
  refine ⟨blockSteps xmssCapture hp hobl, rfl, ?_, ?_⟩
  · constructor
    · change t.getMem (BitVec.ofNat 64 dst) = node.1
      rw [hword, if_neg (word_neNat hd0 hdBound (by omega)), if_pos rfl]
    · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2
      rw [hword, if_pos rfl]
  · intro j hj hnot
    rw [hword, if_neg (word_neNat hj hdBound (fun h => hnot (Or.inr h))),
      if_neg (word_neNat hj hd0 (fun h => hnot (Or.inl h)))]

private theorem xmssAuthChoice_pc (s : MachineState) (idx n : Nat)
    (hi : idx < 1024) (hn : n ≤ 1024)
    (hidx : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hcount : s.getReg .x19 = BitVec.ofNat 64 n) :
    let t := xmssAuthChoice.res.toState s
    t.getReg .x5 = BitVec.ofNat 64 (idx ^^^ 1) ∧
      t.pc = if idx ^^^ 1 < n then 0x20b8 else 0x20d8 := by
  let t := xmssAuthChoice.res.toState s
  have ha : idx ^^^ 1 < 1024 := sibling_lt (k := 9) hi
  have hx : t.getReg .x5 = BitVec.ofNat 64 (idx ^^^ 1) := by
    change s.getReg .x20 ^^^ BitVec.ofNat 64 1 = _
    rw [hidx]
    exact word_xor_ofNat _ _ (hi.trans (by decide)) (by decide)
  refine ⟨hx, ?_⟩
  change (if !BitVec.ult (t.getReg .x5) (s.getReg .x19) then (0x20d8 : Word) else 0x20b8) = _
  rw [hx, hcount]
  simp only [BitVec.ult, word_toNat_of_lt _ (ha.trans (by decide)),
    word_toNat_of_lt _ (hn.trans_lt (by decide))]
  split <;> simp_all

private theorem xmssZero_steps (s : MachineState) (dst : Nat) (hp : s.pc = 0x20d8)
    (hd : s.getReg .x21 = BitVec.ofNat 64 dst) (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0) :
    let t := xmssAuthZero.res.toState s
    Steps Images.signImage s 2 2 t ∧
      MemNode t dst (0, 0) ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  have hd0 : s.getReg .x21 + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans hd
  have hd8 : s.getReg .x21 + 8#64 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd]
    exact word_addNat dst 8
  have hobl : xmssAuthZero.res.obligs s := by
    change accessValid (s.getReg .x21 + 8#64) 8 = true ∧ accessValid (s.getReg .x21 + 0#64) 8 = true
    rw [hd8, hd0]
    exact ⟨word_access (hbound.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0xbe0 by omega).trans (by decide)) halign⟩
  have hm (a : Word) : (xmssAuthZero.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then 0 else
        if a = BitVec.ofNat 64 dst then 0 else s.getMem a := by
    change (if a = s.getReg .x21 + 8#64 then 0 else
      if a = s.getReg .x21 + 0#64 then 0 else s.getMem a) = _
    rw [hd8, hd0]
  exact ⟨blockSteps xmssAuthZero hp hobl, nodeStore ((show dst + 8 < 0xbe0 by omega).trans (by decide)) hm⟩

structure XmssLevelState (l : Fin 4) (tree : Word) (height n idx dst : Nat) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  heightReg : s.getReg .x22 = BitVec.ofNat 64 height
  countReg : s.getReg .x19 = BitVec.ofNat 64 n
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  target : s.getReg .x20 = BitVec.ofNat 64 idx
  sigPtr : s.getReg .x21 = BitVec.ofNat 64 dst

private theorem xmssAuthSlot (h : Hash) (l : Fin 4) (tree : Word) (height n idx dst : Nat)
    (s : MachineState) (hp : s.pc = 0x20b0) (hs : XmssLevelState l tree (height + 1) n idx dst s)
    (hi : idx < 1024) (hn : n ≤ 1024) (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0xbe0)
    (nodes : Nat → Node) (hrow : NodeRow s 0x5000 n nodes) :
    ∃ t c, Segment h s t c ∧ c.Fits 14 14 0 0 ∧
      XmssParentReady l tree (height + 1) 0 (n / 2) t ∧
      t.getReg .x19 = BitVec.ofNat 64 n ∧ t.getReg .x20 = BitVec.ofNat 64 (idx / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (dst + 16) ∧
      MemNode t dst (if idx ^^^ 1 < n then nodes (idx ^^^ 1) else (0#64, 0#64)) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let u := xmssAuthChoice.res.toState s
  let sib := idx ^^^ 1
  let node := if sib < n then nodes sib else (0, 0)
  have hc := Segment.ordinary h (signBlockSteps xmssAuthChoice (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  obtain ⟨hsib, hpu⟩ := xmssAuthChoice_pc s idx n hi hn hs.target hs.countReg
  have ready : ∃ v c, Segment h s v c ∧ c.Fits 10 10 0 0 ∧ v.pc = 0x20e0 ∧
      XmssLevelState l tree (height + 1) n idx dst v ∧ MemNode v dst node ∧
      Frame s v (fun a => a = dst ∨ a = dst + 8) := by
    by_cases hlt : sib < n
    · let v := xmssCapture.res.toState u
      obtain ⟨hv, hpv, hm, hf⟩ := xmssCapture_steps u sib dst (nodes sib)
        (hpu.trans (if_pos hlt)) hsib hs.sigPtr (sibling_lt (k := 9) hi) halign hbound
        ⟨(hrow _ hlt).1, (hrow _ hlt).2⟩
      exact ⟨v, _, hc.trans (Segment.ordinary h hv), by decide, hpv,
        ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩,
        by simpa only [node, if_pos hlt] using hm, hf⟩
    · let v := xmssAuthZero.res.toState u
      obtain ⟨hv, hm, hf⟩ := xmssZero_steps u dst (hpu.trans (if_neg hlt)) hs.sigPtr halign hbound
      exact ⟨v, _, hc.trans (Segment.ordinary h hv), by decide, rfl,
        ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩,
        by simpa only [node, if_neg hlt] using hm, hf⟩
  obtain ⟨v, c, hv, hcost, hpv, hready, hnode, hf⟩ := ready
  let t := xmssPairsInit.res.toState v
  have ht := Segment.ordinary h (blockSteps xmssPairsInit hpv trivial)
  have hcnt : t.getReg .x24 = BitVec.ofNat 64 (n / 2) := by
    change v.getReg .x19 >>> 1 = _
    rw [hready.countReg]
    exact word_ushift_ofNat _ _ (hn.trans_lt (by decide))
  have hidx : t.getReg .x20 = BitVec.ofNat 64 (idx / 2) := by
    change v.getReg .x20 >>> 1 = _
    rw [hready.target]
    exact word_ushift_ofNat _ _ (hi.trans (by decide))
  have hdst : t.getReg .x21 = BitVec.ofNat 64 (dst + 16) := by
    change v.getReg .x21 + 16 = _
    rw [hready.sigPtr]
    exact word_addNat dst 16
  exact ⟨t, _, hv.trans ht, hcost.add (show (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 by decide),
    ⟨rfl, hready.layer, hready.treeReg, hready.heightReg, rfl, hcnt, hready.inputBase, hready.outputBase⟩,
    hready.countReg, hidx, hdst, ⟨hnode.1, hnode.2⟩, hf⟩

private theorem xmssLevelBranch_pc (s : MachineState) (n : Nat)
    (hc : s.getReg .x19 = BitVec.ofNat 64 n) (hb : n ≤ 1024) :
    (xmssLevelBranch.res.toState s).pc = if n ≤ 1 then 0x21c0 else 0x20b0 := by
  change (if !BitVec.ult 1#64 (s.getReg .x19) then (0x21c0 : Word) else 0x20b0) = _
  rw [hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt (by decide)), show (1#64).toNat = 1 from rfl]
  split <;> simp_all

private theorem xmssLevelBranch_steps (h : Hash) (s : MachineState) (hp : s.pc = 0x20a8) :
    Segment h s (xmssLevelBranch.res.toState s) ⟨2, 2, 0, 0⟩ :=
  Segment.ordinary h (signBlockSteps xmssLevelBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)

private theorem xmssCount_le (n height : Nat) : Spec.xmssLevelCount n height ≤ n := by
  induction height with
  | zero => rfl
  | succ height ih =>
    rw [Spec.xmssLevelCount_succ_right]
    omega

private theorem xmssCount_large (l : Fin 4) (k : Nat) (hk : k < htH l) :
    1 < Spec.xmssLevelCount (htN l) k := by
  fin_cases l
  · change k < 9 at hk
    interval_cases k <;> decide
  · change k < 10 at hk
    interval_cases k <;> decide
  · change k < 9 at hk
    interval_cases k <;> decide
  · change k < 9 at hk
    interval_cases k <;> decide

private theorem xmssCount_index (n i : Nat) (hi : i < n) (k : Nat) :
    i / 2 ^ k < Spec.xmssLevelCount n k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Spec.xmssLevelCount_succ_right]
    omega

private def xmssLevelWrites (dst a : Nat) : Prop :=
  wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨ a = dst ∨ a = dst + 8

/-- Save this level's authentication node and fold the active row in place. -/
theorem xmssLevel_steps (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (height idx dst : Nat) (s : MachineState) (hp : s.pc = 0x20a8) (hh : height < htH l)
    (hs : XmssLevelState l tree (height + 1) (Spec.xmssLevelCount (htN l) height) idx dst s)
    (hi : idx < 1024) (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0xbe0)
    (rows : NodeRow s 0x5000 (Spec.xmssLevelCount (htN l) height) (Spec.xmssNodeF h seed l tree height)) :
    let n := Spec.xmssLevelCount (htN l) height
    let sib := idx ^^^ 1
    ∃ t c, Segment h s t c ∧ c.Fits (37 * (n / 2) + 33) (166 * (n / 2) + 33) (n / 2) (n / 2) ∧
      t.pc = 0x20a8 ∧ XmssLevelState l tree (height + 2) (Spec.xmssLevelCount (htN l) (height + 1))
        (idx / 2) (dst + 16) t ∧
      NodeRow t 0x5000 (Spec.xmssLevelCount (htN l) (height + 1)) (Spec.xmssNodeF h seed l tree (height + 1)) ∧
      MemNode t dst (if sib < n then Spec.xmssNodeF h seed l tree height sib else (0#64, 0#64)) ∧
      Frame s t (xmssLevelWrites dst) := by
  let n := Spec.xmssLevelCount (htN l) height
  let u := xmssLevelBranch.res.toState s
  have hn : n ≤ 1024 := (xmssCount_le _ _).trans (by fin_cases l <;> decide)
  have hn' : 1 < n := xmssCount_large l height hh
  have hh' : height < 15 := hh.trans_le (by fin_cases l <;> decide)
  have hu := xmssLevelBranch_steps h s hp
  have hpu : u.pc = 0x20b0 :=
    (xmssLevelBranch_pc s n hs.countReg hn).trans (if_neg (Nat.not_le_of_lt hn'))
  obtain ⟨v, ca, hv, hac, hvReady, hvCount, hvIdx, hvDst, hvSlot, hvFrame⟩ :=
    xmssAuthSlot h l tree height n idx dst u hpu
      ⟨hs.layer, hs.treeReg, hs.heightReg, hs.countReg, hs.inputBase, hs.outputBase, hs.target, hs.sigPtr⟩
      hi hn ha hd _ (fun i hi => ⟨(rows i hi).1, (rows i hi).2⟩)
  have hvRow : NodeRow v 0x5000 n (Spec.xmssNodeF h seed l tree height) := by
    intro i hi'
    have hb : 0x5000 + 16 * i + 8 < 0x9000 := by omega
    exact hvFrame.node (hb.trans (by decide)) (by omega) (by omega) ⟨(rows i hi').1, (rows i hi').2⟩
  obtain ⟨w, cb, hw, hbc, hwReady, hwRows⟩ :=
    xmssMergeRow h seed l tree height (n / 2) v hh' (by omega) hvReady (by change 2 * (n / 2) ≤ n; omega)
      (fun i hi' => hvRow i (by omega))
  obtain ⟨x, cc, hx, hcc, hpx, hxl, hxt, hxCount, hxHeight, hxIdx, hxDst, hxIn, hxOut, hxRow, hxFrame⟩ :=
    xmssPromoteOdd h seed l tree height n v w rfl hn hn' hwReady hvCount hvRow hwRows
  let t := xmssAdvance.res.toState x
  have ht : Segment h x t ⟨4, 4, 0, 0⟩ := Segment.ordinary h (blockSteps xmssAdvance hpx trivial)
  have htCount : t.getReg .x19 = BitVec.ofNat 64 (Spec.xmssLevelCount (htN l) (height + 1)) := by
    change (x.getReg .x19 + 1) >>> 1 = _
    rw [hxCount, show (1 : Word) = BitVec.ofNat 64 1 from rfl, word_addNat,
      word_ushift_ofNat _ _ ((show n + 1 < 1026 by omega).trans (by decide)),
      Spec.xmssLevelCount_succ_right]
    rfl
  have htHeight : t.getReg .x22 = BitVec.ofNat 64 (height + 2) := by
    change x.getReg .x22 + 1 = _
    rw [hxHeight]
    exact word_addNat (height + 1) 1
  have hslot : dst + 8 < 2 ^ 64 := (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have htSlot := hxFrame.node hslot (by omega) (by omega)
    (hwReady.outside.node hslot (by omega) (by omega) hvSlot)
  have hframeA : Frame s v (xmssLevelWrites dst) :=
    hvFrame.weaken (fun _ hw => Or.inr (Or.inr hw))
  have hframeB : Frame v w (xmssLevelWrites dst) :=
    hwReady.outside.weaken (fun a h => h.elim Or.inl (fun h => Or.inr (Or.inl ⟨h.1, by omega⟩)))
  have hframeC : Frame w t (xmssLevelWrites dst) := hxFrame.weaken (fun a h => by
    unfold xmssLevelWrites
    exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  refine ⟨t, _, (((hu.trans hv).trans hw).trans hx).trans ht, ?_, rfl,
    ⟨hxl, hxt, htHeight, htCount, hxIn, hxOut, hxIdx.trans (hwReady.target.trans hvIdx),
      hxDst.trans (hwReady.sigPtr.trans hvDst)⟩, ?_, ⟨htSlot.1, htSlot.2⟩,
    (hframeA.trans hframeB).trans hframeC⟩
  · have hdCost : (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 := by decide
    have huCost : (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 := by decide
    have hc := (((huCost.add hac).add hbc).add hcc).add hdCost
    have hes : 2 + 14 + (37 * (n / 2) + 1) + 12 + 4 = 37 * (n / 2) + 33 := by omega
    have hec : 2 + 14 + (166 * (n / 2) + 1) + 12 + 4 = 166 * (n / 2) + 33 := by omega
    rw [hes, hec] at hc
    simpa only [Nat.zero_add, Nat.add_zero] using hc
  · rw [Spec.xmssLevelCount_succ_right]
    intro i hi'
    exact ⟨(hxRow i hi').1, (hxRow i hi').2⟩

/-- Fold the tree to the root and store all remaining authentication nodes. -/
theorem xmssLevels (h : Hash) (seed : Node) (l : Fin 4) (tree : Word)
    (sig target : Nat) (htarget : target < htN l)
    (hsig : sig + 16 * htH l ≤ 0xbe0) (ha : sig % 8 = 0) :
    ∀ (rem level : Nat) (s : MachineState), level + rem = htH l →
    s.pc = 0x20a8 →
    XmssLevelState l tree (level + 1) (Spec.xmssLevelCount (htN l) level)
      (target / 2 ^ level) (sig + 16 * level) s →
    NodeRow s 0x5000 (Spec.xmssLevelCount (htN l) level) (Spec.xmssNodeF h seed l tree level) →
    let links := Spec.xmssLevelCount (htN l) level - 1
    ∃ t c, Segment h s t c ∧ c.Fits (33 * rem + 37 * links + 2) (33 * rem + 166 * links + 2) links links ∧
      t.pc = 0x21c0 ∧ t.getReg .x8 = BitVec.ofNat 64 l.val ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      MemNode t 0x5000 (Spec.xmssRootF h seed l tree) ∧
      (∀ i : Fin (htH l), level ≤ i.val → MemNode t (sig + 16 * i.val) (Spec.xmssAuthF h seed l tree target i)) ∧
      Frame s t (fun a => wotsScratch a ∨ (0x5000 ≤ a ∧ a < 0x9000) ∨
        (sig + 16 * level ≤ a ∧ a < sig + 16 * htH l)) := by
  intro rem
  induction rem with
  | zero =>
    intro level s htotal hp hr hn
    have hl : level = htH l := by omega
    subst level
    let t := xmssLevelBranch.res.toState s
    have hc : s.getReg .x19 = BitVec.ofNat 64 1 := by simpa only [Spec.xmssLevelCount_top] using hr.countReg
    have hpc : t.pc = 0x21c0 := (xmssLevelBranch_pc s 1 hc (by decide)).trans (if_pos (by decide))
    have hroot := hn 0 (by rw [Spec.xmssLevelCount_top]; decide)
    refine ⟨t, ⟨2, 2, 0, 0⟩, xmssLevelBranch_steps h s hp, ?_, hpc, hr.layer, hr.inputBase, hr.outputBase,
      ⟨hroot.1, hroot.2⟩, ?_, Frame.refl _ _⟩
    · simp [Spec.xmssLevelCount_top, Cost.Fits]
    · intro i hi
      have := i.isLt
      omega
  | succ rem ih =>
    intro level s htotal hp hr hm
    let n := Spec.xmssLevelCount (htN l) level
    let m := Spec.xmssLevelCount (htN l) (level + 1)
    let dst := sig + 16 * level
    let idx := target / 2 ^ level
    have hlevel : level < htH l := by omega
    have hn : 1 < n := xmssCount_large l level hlevel
    have hm' : m = (n + 1) / 2 := Spec.xmssLevelCount_succ_right _ _
    have hb : idx < 1024 := (Nat.div_le_self _ _).trans_lt
      (htarget.trans_le (by fin_cases l <;> decide))
    obtain ⟨u, ca, hu, hac, hpu, huReady, huRow, huAuth, huFrame⟩ :=
      xmssLevel_steps h seed l tree level idx dst s hp hlevel hr hb (by dsimp [dst]; omega)
        (by dsimp [dst]; omega) hm
    have hidx : idx / 2 = target / 2 ^ (level + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have hdst : dst + 16 = sig + 16 * (level + 1) := by dsimp [dst]; omega
    rw [hidx, hdst] at huReady
    obtain ⟨t, cb, ht, hbc, hpt, htl, hti, hto, htr, htAuth, htFrame⟩ :=
      ih (level + 1) u (by omega) hpu huReady huRow
    refine ⟨t, _, hu.trans ht, ?_, hpt, htl, hti, hto, htr, ?_,
      (huFrame.weaken ?_).trans (htFrame.weaken ?_)⟩
    · have hcount : n / 2 + (m - 1) = n - 1 := by omega
      obtain ⟨haS, haC, haB, haQ⟩ := hac
      obtain ⟨hbS, hbC, hbB, hbQ⟩ := hbc
      change ca.steps + cb.steps ≤ 33 * (rem + 1) + 37 * (n - 1) + 2 ∧
        ca.cycles + cb.cycles ≤ 33 * (rem + 1) + 166 * (n - 1) + 2 ∧
        ca.blocks + cb.blocks = n - 1 ∧ ca.calls + cb.calls = n - 1
      change ca.steps ≤ 37 * (n / 2) + 33 at haS
      change ca.cycles ≤ 166 * (n / 2) + 33 at haC
      change ca.blocks = n / 2 at haB
      change ca.calls = n / 2 at haQ
      change cb.steps ≤ 33 * rem + 37 * (m - 1) + 2 at hbS
      change cb.cycles ≤ 33 * rem + 166 * (m - 1) + 2 at hbC
      change cb.blocks = m - 1 at hbB
      change cb.calls = m - 1 at hbQ
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro i hi
      by_cases he : i.val = level
      · have hb : dst + 8 < 0xbe0 := by dsimp [dst]; omega
        have hslot := htFrame.node (hb.trans (by decide))
          (by dsimp [dst]; omega) (by dsimp [dst]; omega) huAuth
        simpa only [Spec.xmssAuthF, he, idx, n, dst] using hslot
      · exact htAuth i (by omega)
    · intro a hwa
      unfold xmssLevelWrites at hwa
      rcases hwa with hw | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (by dsimp [dst] at hw; omega))
      · exact Or.inr (Or.inr (by dsimp [dst] at hw; omega))
    · intro a hwa
      rcases hwa with hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (by omega))

shrincs_block wotsLinkRequest := pathRun {} Images.signImage 0 23 0x1f3c hashBases
shrincs_block wotsLinkReturn := pathRun {} Images.signImage 0x1efc 14 0x1f90 hashBases

private def wotsLinkSavedRegs : List Reg := [.x13, .x19, .x20, .x22, .x23]

private def WotsLinkStable (s t : MachineState) : Prop :=
  ∀ r ∈ wotsLinkSavedRegs, t.getReg r = s.getReg r

private theorem WotsLinkStable.trans {s t u : MachineState} (h : WotsLinkStable s t)
    (h' : WotsLinkStable t u) : WotsLinkStable s u :=
  fun r hr => (h' r hr).trans (h r hr)

structure WotsLinkReady (l : Fin 4) (tree : Word) (lf chain step : Nat)
    (cur : Node129) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  leafReg : s.getReg .x18 = BitVec.ofNat 64 lf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepReg : s.getReg .x14 = BitVec.ofNat 64 step
  currentLo : s.getReg .x26 = cur.1
  currentHi : s.getReg .x27 = cur.2.1.zeroExtend 64
  currentTop : s.getReg .x15 = topBit64 cur.2.2
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def wotsLinkHeader (l f c st : Word) : Word :=
  (l <<< 8) ||| 24 ||| (f <<< 12) ||| (c <<< 24) ||| (st <<< 32)

private theorem wotsLinkHeader_eq (l f c st : Nat)
    (hl : l < 4) (hf : f < 4096) (hc : c < 22) (hs : st < 74) :
    wotsLinkHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c)
      (BitVec.ofNat 64 st) = w0WotsStep l f c st := by
  have ha : 24 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 24 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hd : 24 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 < 2 ^ 32 := by omega
  have he : 24 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 + st * 2 ^ 32 < 2 ^ 40 := by omega
  change ((((BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 24) ||| (BitVec.ofNat 64 f <<< 12)) |||
    (BitVec.ofNat 64 c <<< 24)) ||| (BitVec.ofNat 64 st <<< 32) = _
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) (BitVec.ofNat 64 24)]
  rw [word_or_shift 24 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ f 12 ha (hb.trans (by decide)), word_or_shift _ c 24 hb (hd.trans (by decide)),
    word_or_shift _ st 32 hd (he.trans (by decide))]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (hc.trans (by decide : 22 < 256)), Nat.mod_eq_of_lt (hs.trans (by decide : 74 < 256))]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm c, Nat.mul_comm st]

private theorem wotsLinkRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsLinkRequest.res.toState s) (0x2000 + 8 * i.val)
      (![wotsLinkHeader (s.getReg .x8) (s.getReg .x18) (s.getReg .x21) (s.getReg .x14),
        s.getReg .x9, s.getReg .x26, s.getReg .x27, 0, 0, s.getReg .x15, 0] i) := by
  fin_cases i <;> rfl

private abbrev linkScratch (a : Nat) := (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)

/-- Hash a WOTS chain link and return to the signature capture test. -/
theorem wotsLink_steps (h : Hash) (l : Fin 4) (tree : Word) (lf chain step : Nat) (cur : Node129)
    (s : MachineState) (hpc : s.pc = 0x1f3c) (hs : WotsLinkReady l tree lf chain step cur s)
    (hl : lf < 4096) (hc : chain < 22) (hstep : step < 74) :
    ∃ t c, Segment h s t c ∧ c.Fits 35 186 1 1 ∧ t.pc = 0x1efc ∧
      WotsLinkReady l tree lf chain (step + 1) (loNode129 (h (reqWotsStep l.val lf chain step tree cur))) t ∧
      WotsLinkStable s t ∧ Frame s t (fun a => (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)) := by
  let pre := wotsLinkRequest.res.toState s
  let q := reqWotsStep l.val lf chain step tree cur
  let post := writeHash pre (h q)
  let t := wotsLinkReturn.res.toState post
  have hp := Segment.ordinary h (hashBasesSteps wotsLinkRequest hpc hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsLinkRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsLinkRequest_words s i
      rw [hs.layer, hs.leafReg, hs.chainReg, hs.stepReg, hs.treeReg, hs.currentLo, hs.currentHi, hs.currentTop,
        wotsLinkHeader_eq _ _ _ _ l.isLt hl hc hstep] at hw
      exact hw
  have ht := Segment.ordinary h (hashBasesSteps wotsLinkReturn (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hpFrame : Frame s pre linkScratch :=
    Frame.of_constant_writes s wotsLinkRequest.res linkScratch (by decide +kernel)
  have heFrame : Frame pre post linkScratch := by
    apply Frame.of_hash
    intro i
    change linkScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  refine ⟨t, _, (hp.trans he).trans ht, by decide, rfl,
    ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, ?_, rfl, hashMidWord_shift (h q), hashTopWord (h q), rfl, rfl⟩,
    ?_, hpFrame.trans heFrame⟩
  · change s.getReg .x14 + 1 = _
    rw [hs.stepReg]
    exact word_addNat step 1
  · intro r hr
    simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

shrincs_block wotsPrfRequest := pathRun {} Images.signImage 0 24 0x1e70 hashBases

structure WotsPrfRegs (l : Fin 4) (tree : Word) (lf p : Nat) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  leafReg : s.getReg .x18 = BitVec.ofNat 64 lf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 p
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def wotsPrfHeader (l f p : Word) : Word :=
  (l <<< 8) ||| 5 ||| (f <<< 12) ||| (p <<< 24)

private theorem wotsPrfHeader_eq (l f p : Nat) (hl : l < 4) (hf : f < 4096) (hp : p < 22) :
    wotsPrfHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 p) = w0PrfWots l f p := by
  have ha : 5 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 5 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hc : 5 + l * 2 ^ 8 + f * 2 ^ 12 + p * 2 ^ 24 < 2 ^ 32 := by omega
  change (((BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 5) ||| (BitVec.ofNat 64 f <<< 12)) |||
    (BitVec.ofNat 64 p <<< 24) = _
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) (BitVec.ofNat 64 5)]
  rw [word_or_shift 5 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ f 12 ha (hb.trans (by decide)),
    word_or_shift _ p 24 hb (hc.trans (by decide))]
  unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (hp.trans (by decide : 22 < 256))]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm p]

private theorem wotsPrfRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsPrfRequest.res.toState s) (0x2000 + 8 * i.val)
      (![wotsPrfHeader (s.getReg .x8) (s.getReg .x18) (s.getReg .x21), s.getReg .x9,
        s.getMem 0, s.getMem 8, 0, 0, 0, 0] i) := by
  fin_cases i <;> rfl

private abbrev wotsPrfScratch (a : Nat) := 0x2000 ≤ a ∧ a < 0x2220

/-- Derive the 129-bit secret at the start of one WOTS chain. -/
theorem wotsPrf_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word) (lf p : Nat) (seed : Node)
    (hp : s.pc = 0x1e70) (hs : WotsPrfRegs l tree lf p s)
    (hl : lf < 4096) (hp' : p < 22) (hk : MemNode s 0 seed) :
    let q := reqPrfWots l.val lf p tree seed
    let t := writeHash (wotsPrfRequest.res.toState s) (h q)
    Segment h s t ⟨22, 151, 1, 1⟩ ∧ t.pc = 0x1ec8 ∧
      WotsPrfRegs l tree lf p t ∧
      MemNode t 0x2200 (loNode (h q)) ∧ MemWord t 0x2210 ((h q).extractLsb' 128 64) ∧
      MemWord t 0x2218 ((h q).extractLsb' 192 64) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧ Frame s t wotsPrfScratch := by
  dsimp only
  let pre := wotsPrfRequest.res.toState s
  let q := reqPrfWots l.val lf p tree seed
  let t := writeHash pre (h q)
  have hpre := Segment.ordinary h (hashBasesSteps wotsPrfRequest hp hs.inputBase hs.outputBase trivial)
  have he : Segment h pre t ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsPrfRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsPrfRequest_words s i
      have hk0 : s.getMem 0 = seed.1 := hk.1
      have hk1 : s.getMem 8 = seed.2 := hk.2
      rw [hs.layer, hs.leafReg, hs.chainReg, hs.treeReg, hk0, hk1,
        wotsPrfHeader_eq _ _ _ l.isLt hl hp'] at hw
      exact hw
  have hf₁ := Frame.of_constant_writes s wotsPrfRequest.res wotsPrfScratch (by decide +kernel)
  have hf₂ : Frame pre t wotsPrfScratch := by
    apply Frame.of_hash
    intro i
    change wotsPrfScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  exact ⟨hpre.trans he, rfl, ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, rfl, rfl⟩,
    ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hf₁.trans hf₂⟩

shrincs_block wotsPrfReturn := pathRun {} Images.signImage 0x1efc 14 0x1ec8 hashBases

set_option maxRecDepth 8192 in
theorem wotsPrfInit (h : Hash) (l : Fin 4) (tree : Word) (lf chain : Nat)
    (seed : Node) (s : MachineState) (hp : s.pc = 0x1e70)
    (hs : WotsPrfRegs l tree lf chain s) (hl : lf < 4096) (hc : chain < 22)
    (hk : MemNode s 0 seed) (hw : s.getReg .x22 = BitVec.ofNat 64 (htW l)) :
    let node := Spec.wotsSkF h seed l tree lf chain
    ∃ t c, Segment h s t c ∧ c.Fits 36 187 1 1 ∧ t.pc = 0x1efc ∧
      WotsLinkReady l tree lf chain 0 node t ∧
      t.getReg .x13 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧ Frame s t wotsPrfScratch := by
  let ans := h (reqPrfWots l.val lf chain tree seed)
  let pre := writeHash (wotsPrfRequest.res.toState s) ans
  let t := wotsPrfReturn.res.toState pre
  obtain ⟨ha, hp', hr, hlo, htop2, htop3, hw', hc', hn, hi, hf⟩ := wotsPrf_steps h s l tree lf chain seed hp hs hl hc hk
  have ht := Segment.ordinary h (hashBasesSteps wotsPrfReturn hp' hr.inputBase hr.outputBase trivial)
  have htl : t.getReg .x26 = (loNode129 ans).1 := by
    change pre.getMem 0x2200 = ans.extractLsb' 0 64
    exact hlo.1
  have hth : t.getReg .x27 = (loNode129 ans).2.1.zeroExtend 64 := by
    change ((pre.getMem 0x2208 <<< 1) >>> 1) = (loNode129 ans).2.1.zeroExtend 64
    rw [show pre.getMem 0x2208 = ans.extractLsb' 64 64 from hlo.2]
    exact hashMidWord_shift ans
  have htt : t.getReg .x15 = topBit64 (loNode129 ans).2.2 := by
    change rv64_remu (rv64_remu (pre.getMem 0x2210) 3#64 + rv64_remu (pre.getMem 0x2218) 3#64) 3#64 = _
    rw [show pre.getMem 0x2210 = ans.extractLsb' 128 64 from htop2,
      show pre.getMem 0x2218 = ans.extractLsb' 192 64 from htop3]
    exact hashTopWord ans
  have hready : WotsLinkReady l tree lf chain 0 (loNode129 ans) t :=
    ⟨hr.layer, hr.treeReg, hr.leafReg, hr.chainReg, rfl, htl, hth, htt, rfl, rfl⟩
  refine ⟨t, _, ha.trans ht, by decide, rfl, hready, ?_, hw', hc', hn, hi, hf⟩
  change pre.getReg .x22 + (-1 : Word) = _
  rw [hw'.trans hw]
  fin_cases l <;> decide

private def xmssInitSig (l : Fin 4) : SymState :=
  { hashBases with regs := hashBases.regs.set .x8 (.c (BitVec.ofNat 64 l.val)) }

shrincs_block xmssInit0 := pathRun {} Images.signImage 0x1e60 20 0x1e38 (xmssInitSig 0)
shrincs_block xmssInit1 := pathRun {} Images.signImage 0x1e60 20 0x1e38 (xmssInitSig 1)
shrincs_block xmssInit2 := pathRun {} Images.signImage 0x1e60 20 0x1e38 (xmssInitSig 2)
shrincs_block xmssInit3 := pathRun {} Images.signImage 0x1e60 20 0x1e38 (xmssInitSig 3)

private def xmssInitResult (l : Fin 4) : Result :=
  ![xmssInit0.res, xmssInit1.res, xmssInit2.res, xmssInit3.res] l

private theorem xmssInit_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1e60 20 0x1e38 (xmssInitSig l) = some (xmssInitResult l) := by
  fin_cases l
  · exact xmssInit0
  · exact xmssInit1
  · exact xmssInit2
  · exact xmssInit3

private theorem xmssInit_state (l : Fin 4) (s : MachineState) (hp : s.pc = 0x1e38)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hiB : s.getReg .x31 = 0x2000) (hoB : s.getReg .x3 = 0x2200) : (xmssInitSig l).toState s 0x1e38 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hl.symm | exact hiB.symm | exact hoB.symm

structure XmssLeavesReady (l : Fin 4) (tree : Word) (i target : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1e60
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  index : s.getReg .x18 = BitVec.ofNat 64 i
  count : s.getReg .x19 = BitVec.ofNat 64 (htN l)
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  width : s.getReg .x22 = BitVec.ofNat 64 (htW l)
  chains : s.getReg .x23 = BitVec.ofNat 64 (htL l)
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

/-- Save the accepted WOTS grouped counter and initialize XMSS leaf generation. -/
theorem xmssInit_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target ctr : Nat) (child : Node) (hs : WotsFound h l tree target ctr child s) :
    let t := (xmssInitResult l).toState s
    Steps Images.signImage s 10 10 t ∧ XmssLeavesReady l tree 0 target t ∧
      MemWord t (0x23e0 + 8 * l.val) (BitVec.ofNat 64 (ctr / 8)) ∧
      Frame s t (fun a => a = 0x23e0 + 8 * l.val) := by
  have hob : (xmssInitResult l).obligs s := by fin_cases l <;> trivial
  have hstep := (pathRun_sound {} Images.signImage 0x1e60 s _ _ _ _ (xmssInit_checked l)
    ((Oblig.all_iff s _).mp hob)).1
  rw [xmssInit_state l s hs.pc hs.params.layer hs.inputBase hs.outputBase] at hstep
  have hdiv : (s.getReg .x18 >>> 3) = BitVec.ofNat 64 (ctr / 8) := by
    have hlt : ctr < 2 ^ 64 := hs.withinLimit.trans_lt (by fin_cases l <;> decide)
    rw [hs.counter, word_ushift_ofNat _ _ hlt]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases l <;> exact hstep
  · fin_cases l <;> exact ⟨rfl, rfl, hs.treeReg, rfl, hs.params.count, hs.leafMem,
      hs.params.widthMem, hs.params.chains, (by first | rfl | exact hs.inputBase), (by first | rfl | exact hs.outputBase)⟩
  · fin_cases l <;> exact hdiv
  · apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel

private def compressEntry (l : Fin 4) : SymState :=
  { hashBases with regs := hashBases.regs.set .x23 (.c (BitVec.ofNat 64 (htL l))) }

private theorem compressEntry_toState (s : MachineState) (l : Fin 4) (hp : s.pc = 0x1ff8)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (htL l)) :
    (compressEntry l).toState s 0x1ff8 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hi.symm | exact ho.symm | exact hn.symm

set_option maxRecDepth 8192 in
shrincs_block compress0 := pathRun {} Images.signImage 0 600 0x1ff8 (compressEntry 0)
set_option maxRecDepth 8192 in
shrincs_block compress1 := pathRun {} Images.signImage 0 600 0x1ff8 (compressEntry 1)
set_option maxRecDepth 8192 in
shrincs_block compress2 := pathRun {} Images.signImage 0 600 0x1ff8 (compressEntry 2)
set_option maxRecDepth 8192 in
shrincs_block compress3 := pathRun {} Images.signImage 0 600 0x1ff8 (compressEntry 3)

private def compressResult (l : Fin 4) : Result :=
  ![compress0.res, compress1.res, compress2.res, compress3.res] l

private theorem compress_checked (l : Fin 4) :
    pathRun {} Images.signImage 0 600 0x1ff8 (compressEntry l) = some (compressResult l) := by
  fin_cases l
  · exact compress0
  · exact compress1
  · exact compress2
  · exact compress3

private def compressHeader (layer leaf : Word) : Word :=
  (layer <<< 8) ||| 28 ||| (leaf <<< 12)

private theorem compressHeader_eq (layer leaf : Nat) (hl : layer < 4) (hf : leaf < 4096) :
    compressHeader (BitVec.ofNat 64 layer) (BitVec.ofNat 64 leaf) = w0WotsCompress layer leaf := by
  have hlo : 28 + layer * 2 ^ 8 < 2 ^ 12 := by omega
  have hhi : 28 + layer * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  change ((BitVec.ofNat 64 layer <<< 8) ||| BitVec.ofNat 64 28) ||| (BitVec.ofNat 64 leaf <<< 12) = _
  rw [BitVec.or_comm (BitVec.ofNat 64 layer <<< 8) (BitVec.ofNat 64 28)]
  rw [word_or_shift 28 layer 8 (by decide) (hlo.trans (by decide)),
    word_or_shift _ leaf 12 hlo (hhi.trans (by decide))]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf]
  simp only [Nat.mul_comm layer, Nat.mul_comm leaf]

private def compressWords (l : Fin 4) (s : MachineState) (i : Fin 48) : Word :=
  if i.val = 0 then compressHeader (s.getReg .x8) (s.getReg .x18)
  else if i.val = 1 then s.getReg .x9
  else if i.val < 2 + 2 * htL l then
    s.getMem (BitVec.ofNat 64 (0x3800 + 8 * (i.val - 2)))
  else if i.val = 46 then s.getMem 0x24c8
  else 0

set_option maxHeartbeats 1500000 in
private theorem compressResult_words (l : Fin 4) (s : MachineState) (i : Fin 48) :
    MemWord ((compressResult l).toState s) (0x2000 + 8 * i.val) (compressWords l s i) := by
  fin_cases l <;> fin_cases i <;> rfl

private theorem compressWords_eq (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : MemWord s 0x24c8 (wotsTopMask ends)) :
    Requests.packWords 48 (compressWords l s) =
      (reqWotsCompress (htL l) (htL_le_22 l) l.val leaf tree ends).2 := by
  unfold reqWotsCompress qBlock6
  congr 1
  funext i
  unfold compressWords
  split
  · rw [hLayer, hLeaf, compressHeader_eq _ _ l.isLt hl]
  · split
    · exact hTree
    · split
      · rename_i hi
        let j : Fin (htL l) := ⟨(i.val - 2) / 2, by omega⟩
        have hmem := hm j
        split
        · have ha : 0x3800 + 8 * (i.val - 2) = 0x3800 + 16 * j.val := by dsimp [j]; omega
          rw [ha]
          exact hmem.1
        · have ha : 0x3800 + 8 * (i.val - 2) = 0x3800 + 16 * j.val + 8 := by dsimp [j]; omega
          rw [ha]
          exact hmem.2
      · split
        · exact htop
        · rfl

private abbrev wotsCompressWrites (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2180) ∨ (0x2200 ≤ a ∧ a < 0x2220)

private def xmssLeafRegs : List Reg := [.x3, .x8, .x9, .x18, .x19, .x20, .x31]

/-- Zero-pad the WOTS endpoints to six blocks and issue the leaf compression query. -/
theorem wotsCompress_steps (h : Hash) (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hp : s.pc = 0x1ff8)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (htL l))
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : MemWord s 0x24c8 (wotsTopMask ends)) :
    let query := reqWotsCompress (htL l) (htL_le_22 l) l.val leaf tree ends
    let t := writeHash ((compressResult l).toState s) (h query)
    ∃ c, Segment h s t c ∧ c.Fits 601 1380 6 1 ∧ t.pc = 0x2074 ∧ MemNode t 0x2200 (loNode (h query)) ∧
      (∀ r ∈ xmssLeafRegs, t.getReg r = s.getReg r) ∧ Frame s t wotsCompressWrites := by
  dsimp only
  let pre := (compressResult l).toState s
  let query := reqWotsCompress (htL l) (htL_le_22 l) l.val leaf tree ends
  have hobl : (compressResult l).obligs s := by fin_cases l <;> trivial
  have hrun := pathRun_sound {} Images.signImage 0 s _ _ _ _ (compress_checked l)
    ((Oblig.all_iff s _).mp hobl)
  have hecall : fetch Images.signImage pre = some (.base .ECALL) :=
    hrun.2.2 (by fin_cases l <;> rfl)
  have hcut := hrun.1
  rw [compressEntry_toState s l hp hi ho hn] at hcut
  have h10 : pre.getReg .x10 = 0x2000#64 := by fin_cases l <;> rfl
  have h11 : pre.getReg .x11 = 384#64 := by fin_cases l <;> rfl
  have h12 : pre.getReg .x12 = 0x2200#64 := by fin_cases l <;> rfl
  have hcall : Segment h pre (writeHash pre (h query)) ⟨1, 780, 6, 1⟩ := by
    apply Segment.hash h hecall (by fin_cases l <;> rfl)
    · simp only [hashArgumentsValid, h10, h11, h12]
      decide
    · rw [hashInput_six h10 h11 _ (compressResult_words l s)]
      exact congrArg (fun bytes : Bytes 384 => (⟨5, bytes⟩ : Query))
        (compressWords_eq l leaf tree s hLayer hLeaf hTree hl ends hm htop)
  have hf : Frame s pre wotsCompressWrites := by
    apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel
  have he : Frame pre (writeHash pre (h query)) wotsCompressWrites := by
    apply Frame.of_hash
    rw [h12]
    intro i
    fin_cases i <;> decide
  refine ⟨_, (Segment.ordinary h hcut).trans hcall, by fin_cases l <;> decide,
    by fin_cases l <;> rfl, by fin_cases l <;> exact ⟨rfl, rfl⟩, ?_, hf.trans he⟩
  intro r hr
  simp only [xmssLeafRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases l <;> first | rfl | exact hi.symm | exact ho.symm

private theorem topSum_lt {k : Nat} (ends : Fin k → Node129) :
    (∑ c : Fin k, (ends c).2.2.val * 4 ^ c.val) < 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun c => ends c.castSucc)
    have h2 : (ends (Fin.last k)).2.2.val ≤ 2 := Nat.lt_succ_iff.mp (ends (Fin.last k)).2.2.isLt
    have h3 : (ends (Fin.last k)).2.2.val * 4 ^ k ≤ 2 * 4 ^ k := Nat.mul_le_mul_right _ h2
    have hpow : 4 ^ (k + 1) = 4 ^ k + 3 * 4 ^ k := by ring
    omega

/-- Appending an endpoint to the packed mask sets just the next 2-bit slot. -/
theorem wotsTopMask_snoc {k : Nat} (ends : Fin (k + 1) → Node129) (hk : k < 32) :
    wotsTopMask (fun c : Fin k => ends c.castSucc) |||
        (topBit64 (ends (Fin.last k)).2.2 <<< (2 * k)) = wotsTopMask ends := by
  unfold wotsTopMask topBit64
  have hpow : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
  have hlt2k : (∑ c : Fin k, (ends c.castSucc).2.2.val * 4 ^ c.val) < 2 ^ (2 * k) := by
    rw [← hpow]; exact topSum_lt (fun c => ends c.castSucc)
  have hlt64 : (∑ c : Fin (k + 1), (ends c).2.2.val * 4 ^ c.val) < 2 ^ 64 := by
    calc (∑ c : Fin (k + 1), (ends c).2.2.val * 4 ^ c.val) < 4 ^ (k + 1) := topSum_lt ends
      _ ≤ 4 ^ 32 := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hk)
      _ = 2 ^ 64 := by decide
  rw [word_or_shift _ _ (2 * k) hlt2k (by
    rw [Fin.sum_univ_castSucc] at hlt64
    simpa only [Fin.val_castSucc, Fin.val_last, hpow] using hlt64), Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hpow]

shrincs_block wotsEndpoint := pathRun {noAlias := true} Images.signImage 0x1e6c 14 0x1fc4 hashBases

private def wotsEndpointWrites (chain a : Nat) : Prop :=
  a = 0x3800 + 16 * chain ∨ a = 0x3800 + 16 * chain + 8 ∨ a = 0x24c8

/-- Save the endpoint and append its trit to the 2-bit-slotted mask used by WOTS compression. -/
theorem wotsEndpoint_steps (s : MachineState) (chain : Nat) (node : Node129)
    (hp : s.pc = 0x1fc4) (hc : s.getReg .x21 = BitVec.ofNat 64 chain) (hch : chain < 22)
    (hlo : s.getReg .x26 = node.1) (hhi : s.getReg .x27 = node.2.1.zeroExtend 64)
    (htop : s.getReg .x15 = topBit64 node.2.2) (ho : s.getReg .x3 = 0x2200)
    (hi : s.getReg .x31 = 0x2000) :
    let t := wotsEndpoint.res.toState s
    Steps Images.signImage s 13 13 t ∧ t.pc = 0x1e6c ∧ t.getReg .x21 = BitVec.ofNat 64 (chain + 1) ∧
      MemNode t (0x3800 + 16 * chain) (node129To128 node) ∧
      MemWord t 0x24c8 (s.getMem 0x24c8 ||| (topBit64 node.2.2 <<< (2 * chain))) ∧
      Frame s t (wotsEndpointWrites chain) := by
  let dst := 0x3800 + 16 * chain
  let t := wotsEndpoint.res.toState s
  have ha (off : Nat) :
      (s.getReg .x21 <<< 4) + BitVec.ofNat 64 (0x3800 + off) = BitVec.ofNat 64 (dst + off) := by
    rw [hc, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have hd0 : (s.getReg .x21 <<< 4) + 0x3800#64 = BitVec.ofNat 64 dst := ha 0
  have hd1 : (s.getReg .x21 <<< 4) + 0x3808#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have hb : dst + 8 < 0x5000 := by dsimp [dst]; omega
  have h0 : dst < 2 ^ 64 := (show dst < 0x5000 by omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := hb.trans (by decide)
  have hne0 : 0x24c8#64 ≠ BitVec.ofNat 64 dst :=
    word_neNat (a := 0x24c8) (by decide) h0 (by dsimp [dst]; clear h0 h1; omega)
  have hne1 : 0x24c8#64 ≠ BitVec.ofNat 64 (dst + 8) :=
    word_neNat (a := 0x24c8) (by decide) h1 (by dsimp [dst]; clear h0 h1; omega)
  have hob : wotsEndpoint.res.obligs s := by
    simp only [wotsEndpoint.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change 0x24c8#64 ≠ (s.getReg .x21 <<< 4) + 0x3800#64 ∧
      0x24c8#64 ≠ (s.getReg .x21 <<< 4) + 0x3808#64 ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3808#64) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3800#64) 8 = true
    rw [hd1, hd0]
    refine ⟨hne0, hne1, word_access ?_ ?_, word_access ?_ ?_⟩ <;> clear h0 h1
    · change dst + 8 + 8 ≤ 16777216
      omega
    · dsimp [dst]
      omega
    · change dst + 8 ≤ 16777216
      omega
    · dsimp [dst]
      omega
  have hshift : (s.getReg .x21 <<< 1).toNat % 64 = 2 * chain := by
    rw [hc, word_shiftNat, word_toNat_of_lt _ (by omega : chain * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : chain * 2 ^ 1 < 64)]
    omega
  have hmem (a : Word) : t.getMem a =
      if a = 0x24c8#64 then s.getMem 0x24c8 ||| (topBit64 node.2.2 <<< (2 * chain))
      else if a = BitVec.ofNat 64 (dst + 8) then node.2.1.zeroExtend 64
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = 0x24c8#64 then s.getMem 0x24c8 ||| (s.getReg .x15 <<< ((s.getReg .x21 <<< 1).toNat % 64))
      else if a = (s.getReg .x21 <<< 4) + 0x3808#64 then s.getReg .x27
      else if a = (s.getReg .x21 <<< 4) + 0x3800#64 then s.getReg .x26 else s.getMem a) = _
    rw [hd1, hd0, hlo, hhi, htop, hshift]
  refine ⟨hashBasesSteps wotsEndpoint hp hi ho hob, rfl, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · change s.getReg .x21 + 1 = _
    rw [hc]
    exact word_addNat chain 1
  · change t.getMem (BitVec.ofNat 64 dst) = node.1
    rw [hmem, if_neg hne0.symm, if_neg (word_neNat h0 h1 (by clear h0 h1; omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2.1.zeroExtend 64
    rw [hmem, if_neg hne1.symm, if_pos rfl]
  · change t.getMem 0x24c8#64 = _
    rw [hmem, if_pos rfl]
  · intro j hj hout
    rw [hmem, if_neg (word_neNat (b := 0x24c8) hj (by decide) (fun e => hout (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hout (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hout (Or.inl e)))]

shrincs_block wotsTarget := symRunAux {} (signSlice 0x1efc 1) 0x1efc 1 SymState.init
shrincs_block wotsAtCapture := symRunAux {} (signSlice 0x1f00 5) 0x1f00 5 hashBases
shrincs_block wotsCapture := pathRun {noAlias := true} Images.signImage 0x1f38 12 0x1f14 hashBases
shrincs_block wotsChainDone := symRunAux {} (signSlice 0x1f38 1) 0x1f38 1 SymState.init

structure WotsLinkControl (target limit capture sig tritBase chain : Nat) (s : MachineState) : Prop where
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  limitReg : s.getReg .x13 = BitVec.ofNat 64 limit
  digitMem : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 capture)
  sigBase : MemWord s 0x24a8 (BitVec.ofNat 64 sig)
  tritPtr : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr tritBase))

def wotsSignatureWrites (sig tritBase chain a : Nat) : Prop :=
  a = sig + 16 * chain ∨ a = sig + 16 * chain + 8 ∨ a = tritArrayAddr (tritBase + chain)

structure WotsCaptured (s : MachineState) (sig tritBase chain : Nat) (node : Node129) : Prop where
  low : MemNode s (sig + 16 * chain) (node129To128 node)
  trit : MemTrit s (tritBase + chain) node.2.2

private theorem wotsCapture_mem (s : MachineState) (sig tritBase chain : Nat) (node : Node129)
    (hc : s.getReg .x21 = BitVec.ofNat 64 chain)
    (hs : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (htp : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr tritBase)))
    (htb : tritBase + chain < 140)
    (halign : sig % 8 = 0) (hbound : sig + 16 * chain + 16 ≤ 0xbe0)
    (hlo : s.getReg .x26 = node.1) (hhi : s.getReg .x27 = node.2.1.zeroExtend 64)
    (htop : s.getReg .x15 = topBit64 node.2.2) :
    let t := wotsCapture.res.toState s
    wotsCapture.res.obligs s ∧ WotsCaptured t sig tritBase chain node ∧
      Frame s t (wotsSignatureWrites sig tritBase chain) := by
  let dst := sig + 16 * chain
  let ta := tritArrayAddr (tritBase + chain)
  let t := wotsCapture.res.toState s
  let adr := s.getMem 0x24a8#64 + (s.getReg .x21 <<< 4)
  let tadr := s.getMem 0x24d0#64 + (s.getReg .x21 <<< 3)
  have he : adr = BitVec.ofNat 64 dst := by
    change s.getMem 0x24a8#64 + (s.getReg .x21 <<< 4) = _
    rw [show s.getMem 0x24a8#64 = _ from hs, hc, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have hd0 : adr + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans he
  have hd8 : adr + 8#64 = BitVec.ofNat 64 (dst + 8) := by
    rw [he]
    exact word_addNat dst 8
  have hta : tadr + 0#64 = BitVec.ofNat 64 ta := by
    change s.getMem 0x24d0#64 + (s.getReg .x21 <<< 3) + 0#64 = _
    rw [BitVec.add_zero, show s.getMem 0x24d0#64 = _ from htp, hc, word_shiftNat, word_addNat]
    congr 1
    dsimp [ta, tritArrayAddr]
    omega
  have hb : dst + 16 ≤ 0xbe0 := hbound
  have htaLo : 0x2500 ≤ ta := by dsimp [ta, tritArrayAddr]; omega
  have htaHi : ta + 8 ≤ 0x2960 := by dsimp [ta, tritArrayAddr]; omega
  have htaAl : ta % 8 = 0 := by dsimp [ta, tritArrayAddr]; omega
  have h0 : dst < 2 ^ 64 := (show dst < 0xbe0 by omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < 0xbe0 by omega).trans (by decide)
  have h2 : ta < 2 ^ 64 := (show ta < 0x2960 by omega).trans (by decide)
  have hn0 : BitVec.ofNat 64 ta ≠ BitVec.ofNat 64 dst :=
    word_neNat h2 h0 (by clear h0 h1 h2; omega)
  have hn1 : BitVec.ofNat 64 ta ≠ BitVec.ofNat 64 (dst + 8) :=
    word_neNat h2 h1 (by clear h0 h1 h2; omega)
  have hob : wotsCapture.res.obligs s := by
    simp only [wotsCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid (tadr + 0#64) 8 = true ∧
      0x24d0#64 ≠ adr + 0#64 ∧ 0x24d0#64 ≠ adr + 8#64 ∧
      accessValid (adr + 8#64) 8 = true ∧ accessValid (adr + 0#64) 8 = true
    rw [hta, hd0, hd8]
    exact ⟨word_access (htaHi.trans (by decide)) htaAl,
      word_neNat (by decide) h0 (by clear h0 h1 h2; omega),
      word_neNat (by decide) h1 (by clear h0 h1 h2; omega),
      word_access (hb.trans (by decide)) (by dsimp [dst]; clear h0 h1 h2; omega),
      word_access ((show dst + 8 ≤ 0xbe0 by clear h0 h1 h2; omega).trans (by decide))
        (by dsimp [dst]; clear h0 h1 h2; omega)⟩
  have hmem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 ta then topBit64 node.2.2
      else if a = BitVec.ofNat 64 (dst + 8) then node.2.1.zeroExtend 64
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = tadr + 0#64 then s.getReg .x15
      else if a = adr + 8#64 then s.getReg .x27
      else if a = adr + 0#64 then s.getReg .x26 else s.getMem a) = _
    rw [hta, hd8, hd0, hlo, hhi, htop]
  refine ⟨hob, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = node.1
    rw [hmem, if_neg hn0.symm, if_neg (word_neNat h0 h1 (by clear h0 h1 h2; omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2.1.zeroExtend 64
    rw [hmem, if_neg hn1.symm, if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 ta) = topBit64 node.2.2
    rw [hmem, if_pos rfl]
  · intro j hj hout
    rw [hmem, if_neg (word_neNat hj h2 (fun e => hout (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hout (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hout (Or.inl e)))]

private theorem wotsAtCapture_pc (s : MachineState) (chain step capture limit : Nat)
    (hchain : s.getReg .x21 = BitVec.ofNat 64 chain) (hstep : s.getReg .x14 = BitVec.ofNat 64 step)
    (hmem : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 capture))
    (hch : chain < 22) (hs : step ≤ limit) (hc : capture ≤ limit) (hlim : limit < 74) :
    wotsAtCapture.res.obligs s ∧
      (wotsAtCapture.res.toState s).pc = if step = capture then 0x1f14 else 0x1f38 := by
  have haddr : (s.getReg .x21 <<< 3) + 0x2320#64 = BitVec.ofNat 64 (0x2320 + 8 * chain) := by
    rw [hchain, word_shiftNat, show (0x2320#64 : Word) = BitVec.ofNat 64 0x2320 from rfl, word_addNat]
    congr 1
    omega
  refine ⟨?_, ?_⟩
  · change accessValid ((s.getReg .x21 <<< 3) + 0x2320#64) 8 = true
    rw [haddr]
    exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  · change (if s.getReg .x14 != s.getMem ((s.getReg .x21 <<< 3) + 0x2320#64) then (0x1f38 : Word) else 0x1f14) = _
    rw [haddr, hstep, show s.getMem (BitVec.ofNat 64 (0x2320 + 8 * chain)) = _ from hmem]
    by_cases he : step = capture
    · simp [he]
    · have hlim' : limit < 2 ^ 64 := hlim.trans (by decide)
      have hne := word_neNat (hs.trans_lt hlim') (hc.trans_lt hlim') he
      simp [he, hne]

private theorem wotsChainDone_pc (s : MachineState) (step limit : Nat)
    (hs : s.getReg .x14 = BitVec.ofNat 64 step) (hl : s.getReg .x13 = BitVec.ofNat 64 limit)
    (hb : step ≤ limit) (hlim : limit < 74) :
    (wotsChainDone.res.toState s).pc = if step < limit then 0x1f3c else 0x1fc4 := by
  change (if !BitVec.ult (s.getReg .x14) (s.getReg .x13) then (0x1fc4 : Word) else 0x1f3c) = _
  rw [hs, hl]
  have hl' : limit < 2 ^ 64 := hlim.trans (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt hl'), word_toNat_of_lt _ hl']
  split <;> simp_all

private theorem wotsLinkOfCaptured (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain step target limit capture sig tritBase : Nat) (cur : Node129)
    (hp : s.pc = 0x1efc) (hs : WotsLinkReady l tree lf chain step cur s)
    (hc : WotsLinkControl target limit capture sig tritBase chain s)
    (hlf : lf < 4096) (htarget : target < 4096) (hch : chain < 22) (htb : tritBase + chain < 140)
    (hstep : step ≤ limit) (hcap : capture ≤ limit) (hlim : limit < 74)
    (ha : sig % 8 = 0) (hd : sig + 16 * chain + 16 ≤ 0xbe0) :
    ∃ t c, Segment h s t c ∧ c.Fits 19 19 0 0 ∧
      t.pc = (if step < limit then 0x1f3c else 0x1fc4) ∧
      WotsLinkReady l tree lf chain step cur t ∧ WotsLinkControl target limit capture sig tritBase chain t ∧
      WotsLinkStable s t ∧
      (if lf = target ∧ step = capture then WotsCaptured t sig tritBase chain cur else True) ∧
      Frame s t (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites sig tritBase chain a) := by
  let u := wotsTarget.res.toState s
  have hu := Segment.ordinary h (signBlockSteps wotsTarget (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpu : u.pc = if lf = target then 0x1f00 else 0x1f38 := by
    change (if s.getReg .x18 != s.getReg .x20 then (0x1f38 : Word) else 0x1f00) = _
    rw [hs.leafReg, hc.targetReg]
    by_cases he : lf = target
    · simp [he]
    · have hne := word_neNat (hlf.trans (by decide)) (htarget.trans (by decide)) he
      simp [he, hne]
  have finish (v : MachineState) (c : Cost) (hv : Segment h s v c) (hcost : c.Fits 18 18 0 0)
      (hpv : v.pc = 0x1f38) (hr : WotsLinkReady l tree lf chain step cur v)
      (hctl : WotsLinkControl target limit capture sig tritBase chain v) (hst : WotsLinkStable s v)
      (hm : if lf = target ∧ step = capture then WotsCaptured v sig tritBase chain cur else True)
      (hf : Frame s v (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites sig tritBase chain a)) :
      ∃ t c, Segment h s t c ∧ c.Fits 19 19 0 0 ∧
        t.pc = (if step < limit then 0x1f3c else 0x1fc4) ∧
        WotsLinkReady l tree lf chain step cur t ∧ WotsLinkControl target limit capture sig tritBase chain t ∧
        WotsLinkStable s t ∧
        (if lf = target ∧ step = capture then WotsCaptured t sig tritBase chain cur else True) ∧
        Frame s t (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites sig tritBase chain a) := by
    let t := wotsChainDone.res.toState v
    have ht : Segment h v t ⟨1, 1, 0, 0⟩ :=
      Segment.ordinary h (signBlockSteps wotsChainDone (s := v)
        (signSlice_code (by decide) (by decide) (by decide)) (hpv ▸ SymState.init_toState v) trivial)
    refine ⟨t, _, hv.trans ht, hcost.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide),
      wotsChainDone_pc v step limit hr.stepReg hctl.limitReg hstep hlim,
      ⟨hr.layer, hr.treeReg, hr.leafReg, hr.chainReg, hr.stepReg, hr.currentLo, hr.currentHi, hr.currentTop,
        hr.inputBase, hr.outputBase⟩, ⟨hctl.targetReg, hctl.limitReg, hctl.digitMem, hctl.sigBase, hctl.tritPtr⟩,
      (fun r hr => (by cases r <;> rfl : t.getReg r = v.getReg r).trans (hst r hr)), ?_, hf⟩
    by_cases he : lf = target ∧ step = capture
    · rw [if_pos he] at hm ⊢
      exact ⟨⟨hm.low.1, hm.low.2⟩, hm.trit⟩
    · rw [if_neg he]
      trivial
  by_cases hlt : lf = target
  · let v := wotsAtCapture.res.toState u
    obtain ⟨hob, hpv⟩ := wotsAtCapture_pc u chain step capture limit hs.chainReg hs.stepReg hc.digitMem
      hch hstep hcap hlim
    have hv := Segment.ordinary h (signBlockSteps wotsAtCapture (s := u)
      (signSlice_code (by decide) (by decide) (by decide))
      (hashBases_self u (hpu.trans (if_pos hlt)) hs.inputBase hs.outputBase) hob)
    by_cases hsc : step = capture
    · let w := wotsCapture.res.toState v
      obtain ⟨hob', hsave, hf⟩ := wotsCapture_mem v sig tritBase chain cur hs.chainReg
        hc.sigBase hc.tritPtr htb ha hd hs.currentLo hs.currentHi hs.currentTop
      have hw := Segment.ordinary h (hashBasesSteps wotsCapture (hpv.trans (if_pos hsc))
        (by first | rfl | exact hs.inputBase) (by first | rfl | exact hs.outputBase) hob')
      have hkeep (a : Nat) (hal : a < 2 ^ 64) (hna : ¬ wotsSignatureWrites sig tritBase chain a) :
          w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hf a hal hna
      have hdl : 0x2320 + 8 * chain < 0x23d0 := by omega
      have htaHi : tritArrayAddr (tritBase + chain) < 0x2960 := by
        unfold tritArrayAddr; omega
      have hsaved : WotsCaptured w sig tritBase chain cur := ⟨hsave.low, hsave.trit⟩
      refine finish w _ ((hu.trans hv).trans hw) (by decide) rfl
        ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
          hs.currentTop, rfl, rfl⟩
        ⟨hc.targetReg, hc.limitReg,
          (hkeep _ (hdl.trans (by decide)) (by unfold wotsSignatureWrites tritArrayAddr; omega)).trans hc.digitMem,
          (hkeep _ (by decide) (by unfold wotsSignatureWrites tritArrayAddr; omega)).trans hc.sigBase,
          (hkeep _ (by decide) (by unfold wotsSignatureWrites tritArrayAddr; omega)).trans hc.tritPtr⟩ ?_
        (if_pos (show lf = target ∧ step = capture from ⟨hlt, hsc⟩) ▸ hsaved)
        (fun a h₁ h₂ => hf a h₁ (fun e => h₂ ⟨hlt, hsc, e⟩))
      intro r hr
      simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine finish v _ (hu.trans hv) (by decide) (hpv.trans (if_neg hsc))
        ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
          hs.currentTop, (by first | rfl | exact hs.inputBase), (by first | rfl | exact hs.outputBase)⟩
        ⟨hc.targetReg, hc.limitReg, hc.digitMem, hc.sigBase, hc.tritPtr⟩ ?_ ?_ (Frame.refl _ _)
      · intro r hr
        simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp [hsc]
  · refine finish u _ hu (by decide) (hpu.trans (if_neg hlt))
      ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
        hs.currentTop, (by first | rfl | exact hs.inputBase), (by first | rfl | exact hs.outputBase)⟩
      ⟨hc.targetReg, hc.limitReg, hc.digitMem, hc.sigBase, hc.tritPtr⟩ (fun r _ => by cases r <;> rfl)
      (by simp [hlt]) (Frame.refl _ _)

/-- Evaluate every WOTS chain link and retain the node for the selected digit. -/
theorem wotsChainLoop (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain target limit capture sig tritBase : Nat) (start : Node129)
    (hp : s.pc = 0x1efc) (hs : WotsLinkReady l tree lf chain 0 start s)
    (hctl : WotsLinkControl target limit capture sig tritBase chain s)
    (hlf : lf < 4096) (htarget : target < 4096) (hch : chain < 22) (htb : tritBase + chain < 140)
    (hcap : capture ≤ limit) (hlim : limit < 74)
    (halign : sig % 8 = 0) (hbound : sig + 16 * chain + 16 ≤ 0xbe0) :
    let node := Spec.wotsChainF h l lf chain tree start 0
    ∃ t c, Segment h s t c ∧ c.Fits (54 * limit + 19) (205 * limit + 19) limit limit ∧
      t.pc = 0x1fc4 ∧ WotsLinkReady l tree lf chain limit (node limit) t ∧
      WotsLinkControl target limit capture sig tritBase chain t ∧ WotsLinkStable s t ∧
      (lf = target → WotsCaptured t sig tritBase chain (node capture)) ∧
      Frame s t (fun a => linkScratch a ∨ lf = target ∧ wotsSignatureWrites sig tritBase chain a) := by
  let node := Spec.wotsChainF h l lf chain tree start 0
  let written := fun a => linkScratch a ∨ lf = target ∧ wotsSignatureWrites sig tritBase chain a
  let inv := fun i t =>
    t.pc = 0x1efc ∧ WotsLinkReady l tree lf chain i (node i) t ∧
    WotsLinkControl target limit capture sig tritBase chain t ∧ WotsLinkStable s t ∧
    (lf = target → capture < i → WotsCaptured t sig tritBase chain (node capture)) ∧ Frame s t written
  have hdst : sig + 16 * chain + 8 < 2 ^ 64 :=
    (show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)
  have hta : tritArrayAddr (tritBase + chain) < 2 ^ 64 :=
    (show tritArrayAddr (tritBase + chain) < 0x2960 by unfold tritArrayAddr; omega).trans (by decide)
  have htaLo : 0x2500 ≤ tritArrayAddr (tritBase + chain) := by unfold tritArrayAddr; omega
  have carry (i : Nat) (t u : MachineState) (ht : inv i t)
      (hm : if lf = target ∧ i = capture then WotsCaptured u sig tritBase chain (node i) else True)
      (hf : Frame t u (fun a => lf = target ∧ i = capture ∧ wotsSignatureWrites sig tritBase chain a))
      (htgt : lf = target) (hbefore : capture ≤ i) :
      WotsCaptured u sig tritBase chain (node capture) := by
    by_cases he : i = capture
    · rw [if_pos ⟨htgt, he⟩, he] at hm
      exact hm
    · have hsaved := ht.2.2.2.2.1 htgt (by clear hdst hta; omega)
      exact ⟨hf.node hdst (fun h => he h.2.1) (fun h => he h.2.1) hsaved.low,
        hf.trit hta (fun h => he h.2.1) hsaved.trit⟩
  have widen {t u : MachineState} {i : Nat}
      (hf : Frame t u (fun a => lf = target ∧ i = capture ∧ wotsSignatureWrites sig tritBase chain a)) :
      Frame t u written := hf.weaken (fun _ hw => Or.inr ⟨hw.1, hw.2.2⟩)
  have advance (i : Nat) (t : MachineState) (hi : i < limit) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 54 205 1 1 ∧ inv (i + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hstable, hmem, hframe⟩ :=
      wotsLinkOfCaptured h t l tree lf chain i target limit capture sig tritBase (node i) ht.1 ht.2.1 ht.2.2.1
        hlf htarget hch htb hi.le hcap hlim halign hbound
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hsv, hfv⟩ :=
      wotsLink_steps h l tree lf chain i (node i) u (hpc.trans (if_pos hi)) hready hlf hch (hi.trans hlim)
    have hnode : loNode129 (h (reqWotsStep l.val lf chain i tree (node i))) = node (i + 1) := by
      calc
        _ = Spec.wotsChainF h l lf chain tree (node i) i 1 := rfl
        _ = node (i + 1) := by
          simpa only [Nat.zero_add] using Spec.wotsChainF_add h l lf chain tree start 0 i 1
    have hrv' : WotsLinkReady l tree lf chain (i + 1) (node (i + 1)) v := hnode ▸ hrv
    have hctl' : WotsLinkControl target limit capture sig tritBase chain v :=
      ⟨(hsv .x20 (by decide)).trans hcontrol.targetReg, (hsv .x13 (by decide)).trans hcontrol.limitReg,
        (hfv _ ((show 0x2320 + 8 * chain < 0x23d0 by clear hdst hta; omega).trans (by decide))
          (by clear hdst hta; omega)).trans hcontrol.digitMem,
        (hfv 0x24a8 (by decide) (by decide)).trans hcontrol.sigBase,
        (hfv 0x24d0 (by decide) (by decide)).trans hcontrol.tritPtr⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl',
      (ht.2.2.2.1.trans hstable).trans hsv, ?_,
      (ht.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))⟩
    intro htgt hbefore
    have hm := carry i t u ht hmem hframe htgt (by clear hdst hta; omega)
    refine ⟨hfv.node hdst ?_ ?_ hm.low, hfv.trit hta ?_ hm.trit⟩
    · change ¬ linkScratch (sig + 16 * chain)
      clear hdst hta
      omega
    · change ¬ linkScratch (sig + 16 * chain + 8)
      clear hdst hta
      omega
    · change ¬ linkScratch (tritArrayAddr (tritBase + chain))
      clear hdst hta
      omega
  have hinit : inv 0 s :=
    ⟨hp, hs, hctl, fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h inv 54 205 1 1 advance s hinit
  obtain ⟨u, ca, ha, hcost, hpc, hready, hcontrol, hstable, hmem, hframe⟩ :=
    wotsLinkOfCaptured h t l tree lf chain limit target limit capture sig tritBase (node limit)
      hdone.1 hdone.2.1 hdone.2.2.1 hlf htarget hch htb le_rfl hcap hlim halign hbound
  refine ⟨u, c.add ca, ht.trans ha, ?_, hpc.trans (if_neg (Nat.lt_irrefl _)), hready, hcontrol,
    hdone.2.2.2.1.trans hstable, fun htgt => carry limit t u hdone hmem hframe htgt hcap,
      hdone.2.2.2.2.2.trans (widen hframe)⟩
  simpa only [Nat.one_mul, Nat.add_zero] using hc.add hcost

shrincs_block wotsChainBranch := symRunAux {} (signSlice 0x1e6c 1) 0x1e6c 1 SymState.init

structure WotsRowReady (l : Fin 4) (tree : Word) (lf chain target : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1e6c
  regs : WotsPrfRegs l tree lf chain s
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  count : s.getReg .x19 = BitVec.ofNat 64 (htN l)
  width : s.getReg .x22 = BitVec.ofNat 64 (htW l)
  chains : s.getReg .x23 = BitVec.ofNat 64 (htL l)

private theorem wotsChainBranch_pc (s : MachineState) (l : Fin 4) (i : Nat)
    (hi : s.getReg .x21 = BitVec.ofNat 64 i) (hl : s.getReg .x23 = BitVec.ofNat 64 (htL l))
    (hsmall : i ≤ htL l) :
    (wotsChainBranch.res.toState s).pc = if i < htL l then 0x1e70 else 0x1ff8 := by
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x23) then (0x1ff8 : Word) else 0x1e70) = _
  have hb : htL l < 2 ^ 64 := (htL_le_22 l).trans_lt (by decide)
  rw [hi, hl]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private def wotsRowLocalWrites (sig tritBase lf target chain a : Nat) : Prop :=
  wotsPrfScratch a ∨ (lf = target ∧ wotsSignatureWrites sig tritBase chain a) ∨ wotsEndpointWrites chain a

private theorem wotsRowStep (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain target sig digit : Nat) (seed : Node)
    (hs : WotsRowReady l tree lf chain target s) (hci : chain < htL l) (hlf : lf < 4096) (htarget : target < 4096)
    (hk : MemNode s 0 seed) (hd : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 digit))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (htp : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))))
    (hcap : digit ≤ htW l - 1) (ha : sig % 8 = 0) (hn : sig + 16 * htL l ≤ 0xbe0) :
    let node := Spec.wotsChainF h l lf chain tree (Spec.wotsSkF h seed l tree lf chain) 0
    ∃ t c, Segment h s t c ∧ c.Fits (69 + 54 * (htW l - 1)) (220 + 205 * (htW l - 1))
        (htW l) (htW l) ∧ WotsRowReady l tree lf (chain + 1) target t ∧
      MemNode t (0x3800 + 16 * chain) (node129To128 (node (htW l - 1))) ∧
      MemWord t 0x24c8 (s.getMem 0x24c8 ||| (topBit64 (node (htW l - 1)).2.2 <<< (2 * chain))) ∧
      (lf = target → WotsCaptured t sig (htTritBase l) chain (node digit)) ∧
      Frame s t (wotsRowLocalWrites sig (htTritBase l) lf target chain) := by
  let b := wotsChainBranch.res.toState s
  have hp : b.pc = 0x1e70 :=
    (wotsChainBranch_pc s l chain hs.regs.chainReg hs.chains hci.le).trans (if_pos hci)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps wotsChainBranch (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hch := hci.trans_le (htL_le_22 l)
  have htb : htTritBase l + chain < 140 := by
    fin_cases l <;> simp [htTritBase, htL, htLLo, htLHi] at hci ⊢ <;> omega
  obtain ⟨v, cp, hv, hcp, hpv, hvReady, hvLim, hvW, hvChains, hvN, hvTgt, hvFrame⟩ :=
    wotsPrfInit h l tree lf chain seed b hp
      ⟨hs.regs.layer, hs.regs.treeReg, hs.regs.leafReg, hs.regs.chainReg, hs.regs.inputBase, hs.regs.outputBase⟩
      hlf hch ⟨hk.1, hk.2⟩ hs.width
  have hdBound : 0x2320 + 8 * chain < 0x23d0 := by omega
  have hdv : MemWord v (0x2320 + 8 * chain) (BitVec.ofNat 64 digit) :=
    (hvFrame _ (hdBound.trans (by decide)) (by omega)).trans hd
  have hsgv : MemWord v 0x24a8 (BitVec.ofNat 64 sig) :=
    (hvFrame _ (by decide) (by decide)).trans hsg
  have htpv : MemWord v 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))) :=
    (hvFrame _ (by decide) (by decide)).trans htp
  have hlimit : htW l - 1 < 74 := by fin_cases l <;> decide
  have hslot : sig + 16 * chain + 16 ≤ 0xbe0 := by omega
  obtain ⟨w, cw, hw, hcw, hpw, hwReady, hwCtl, hwStable, hwCap, hwFrame⟩ :=
    wotsChainLoop h v l tree lf chain target (htW l - 1) digit sig (htTritBase l) _ hpv hvReady
      ⟨hvTgt.trans hs.targetReg, hvLim, hdv, hsgv, htpv⟩ hlf htarget hch htb hcap hlimit ha hslot
  let t := wotsEndpoint.res.toState w
  let node := Spec.wotsChainF h l lf chain tree (Spec.wotsSkF h seed l tree lf chain) 0
  obtain ⟨ht, hpt, htChain, htNode, htMask, htFrame⟩ :=
    wotsEndpoint_steps w chain (node (htW l - 1)) hpw hwReady.chainReg hch
      hwReady.currentLo hwReady.currentHi hwReady.currentTop hwReady.outputBase hwReady.inputBase
  have htop : w.getMem 0x24c8 = s.getMem 0x24c8 := by
    have htaLo : 0x2500 ≤ tritArrayAddr (htTritBase l + chain) := by unfold tritArrayAddr; omega
    exact (hwFrame 0x24c8 (by decide) (by
      unfold linkScratch wotsSignatureWrites tritArrayAddr
      omega)).trans (hvFrame _ (by decide) (by decide))
  have hm : MemWord t 0x24c8 (s.getMem 0x24c8 ||| (topBit64 (node (htW l - 1)).2.2 <<< (2 * chain))) := by
    rw [← htop]
    exact htMask
  have hf₁ : Frame s v (wotsRowLocalWrites sig (htTritBase l) lf target chain) :=
    hvFrame.weaken (fun _ hw => Or.inl hw)
  have hf₂ : Frame v w (wotsRowLocalWrites sig (htTritBase l) lf target chain) := hwFrame.weaken (fun a hw =>
    hw.elim (fun h => Or.inl (h.elim (fun h => ⟨h.1, h.2.trans (by decide)⟩)
      (fun h => ⟨(by decide : 0x2000 ≤ 0x2200).trans h.1, h.2⟩))) (fun h => Or.inr (Or.inl h)))
  have hf₃ : Frame w t (wotsRowLocalWrites sig (htTritBase l) lf target chain) :=
    htFrame.weaken (fun _ hw => Or.inr (Or.inr hw))
  have hframe := (hf₁.trans hf₂).trans hf₃
  refine ⟨t, _, ((hb.trans hv).trans hw).trans (Segment.ordinary h ht), ?_,
    ⟨hpt, ⟨hwReady.layer, hwReady.treeReg, hwReady.leafReg, htChain, rfl, rfl⟩,
      hwCtl.targetReg, (hwStable .x19 (by decide)).trans (hvN.trans hs.count),
      (hwStable .x22 (by decide)).trans (hvW.trans hs.width),
      (hwStable .x23 (by decide)).trans (hvChains.trans hs.chains)⟩, htNode, hm, ?_, hframe⟩
  · have a : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have d : (⟨13, 13, 0, 0⟩ : Cost).Fits 13 13 0 0 := by decide
    have he := ((a.add hcp).add hcw).add d
    have hw : 1 + (htW l - 1) = htW l := by have := htW_pos l; omega
    have hes : 1 + 36 + (54 * (htW l - 1) + 19) + 13 = 69 + 54 * (htW l - 1) := by omega
    have hec : 1 + 187 + (205 * (htW l - 1) + 19) + 13 = 220 + 205 * (htW l - 1) := by omega
    rw [hes, hec] at he
    simpa only [Nat.zero_add, Nat.add_zero, hw] using he
  · intro hsel
    have hs' := hwCap hsel
    have haddr : sig + 16 * chain + 8 < 2 ^ 64 :=
      (show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)
    have hta : tritArrayAddr (htTritBase l + chain) < 2 ^ 64 :=
      (show tritArrayAddr (htTritBase l + chain) < 0x2960 by unfold tritArrayAddr; omega).trans (by decide)
    have htaLo : 0x2500 ≤ tritArrayAddr (htTritBase l + chain) := by unfold tritArrayAddr; omega
    exact ⟨htFrame.node haddr (by unfold wotsEndpointWrites; omega)
        (by unfold wotsEndpointWrites; omega) hs'.low,
      htFrame.trit hta (by unfold wotsEndpointWrites tritArrayAddr; omega) hs'.trit⟩

private def wotsRowWrites (l : Fin 4) (lf target sig a : Nat) : Prop :=
  wotsPrfScratch a ∨
    (lf = target ∧ ((sig ≤ a ∧ a < sig + 16 * htL l) ∨
      (tritArrayAddr (htTritBase l) ≤ a ∧ a < tritArrayAddr (htTritBase l + htL l)))) ∨
    (0x3800 ≤ a ∧ a < 0x3960) ∨ a = 0x24c8

private theorem wotsTopMask_empty (f : Nat → Node129) :
    wotsTopMask (fun i : Fin 0 => f i.val) = 0 := by simp [wotsTopMask]

/-- Build all chain endpoints of one leaf and save the selected signature nodes and chain trits. -/
theorem wotsRows (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : WotsRowReady l tree lf 0 target s) (hlf : lf < 4096) (htarget : target < 4096)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (htp : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))))
    (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (ha : sig % 8 = 0) (hsigMin : 16 ≤ sig) (hn : sig + 16 * htL l ≤ 0xbe0)
    (hmask : MemWord s 0x24c8 0) :
    let node := fun i => Spec.wotsChainF h l lf i tree (Spec.wotsSkF h seed l tree lf i) 0
    let ends := fun i : Fin (htL l) => node i.val (htW l - 1)
    let saved := fun i : Fin (htL l) => node i.val (digit i.val)
    ∃ t c, Segment h s t c ∧ c.Fits ((69 + 54 * (htW l - 1)) * htL l + 1)
        ((220 + 205 * (htW l - 1)) * htL l + 1) (htW l * htL l) (htW l * htL l) ∧
      t.pc = 0x1ff8 ∧ WotsRowReady l tree lf (htL l) target (t.setPC 0x1e6c) ∧
      (∀ j : Fin (htL l), MemNode t (0x3800 + 16 * j.val) (node129To128 (ends j))) ∧
      MemWord t 0x24c8 (wotsTopMask ends) ∧
      (lf = target → (∀ j : Fin (htL l), MemNode t (sig + 16 * j.val) (node129To128 (saved j))) ∧
        TritSlice t (htTritBase l) (htL l) (fun i => if hi : i < htL l then (saved ⟨i, hi⟩).2.2 else ⟨0, by decide⟩)) ∧
      Frame s t (wotsRowWrites l lf target sig) := by
  let node := fun i => Spec.wotsChainF h l lf i tree (Spec.wotsSkF h seed l tree lf i) 0
  let ends := fun i => node i (htW l - 1)
  let saved := fun i => node i (digit i)
  let inv := fun p u =>
    WotsRowReady l tree lf p target u ∧
    (∀ i < p, MemNode u (0x3800 + 16 * i) (node129To128 (ends i))) ∧
    MemWord u 0x24c8 (wotsTopMask (fun i : Fin p => ends i.val)) ∧
    (lf = target → (∀ i < p, MemNode u (sig + 16 * i) (node129To128 (saved i))) ∧
      (∀ i < p, MemTrit u (htTritBase l + i) (saved i).2.2)) ∧ Frame s u (wotsRowWrites l lf target sig)
  have hl22 := htL_le_22 l
  have htritHi : tritArrayAddr (htTritBase l + htL l) ≤ 0x2960 := by
    fin_cases l <;> decide
  have htritLo : 0x26b8 ≤ tritArrayAddr (htTritBase l) := by
    fin_cases l <;> decide
  have step (i : Nat) (u : MachineState) (hi : i < htL l) (hu : inv i u) :
      ∃ v c, Segment h u v c ∧ c.Fits (69 + 54 * (htW l - 1)) (220 + 205 * (htW l - 1))
        (htW l) (htW l) ∧ inv (i + 1) v := by
    have hd' : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) :=
      (hu.2.2.2.2 (0x2320 + 8 * i) ((show 0x2320 + 8 * i < 0x23d0 by omega).trans (by decide))
        (by unfold wotsRowWrites wotsPrfScratch tritArrayAddr; omega)).trans (hd i hi)
    have hsg' : MemWord u 0x24a8 (BitVec.ofNat 64 sig) :=
      (hu.2.2.2.2 0x24a8 (by decide) (by unfold wotsRowWrites wotsPrfScratch tritArrayAddr; omega)).trans hsg
    have htp' : MemWord u 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))) :=
      (hu.2.2.2.2 0x24d0 (by decide) (by unfold wotsRowWrites wotsPrfScratch tritArrayAddr; omega)).trans htp
    have hk' := hu.2.2.2.2.node (by decide)
      (by unfold wotsRowWrites wotsPrfScratch tritArrayAddr; omega)
      (by unfold wotsRowWrites wotsPrfScratch tritArrayAddr; omega) hk
    obtain ⟨v, c, hv, hc, hr, hnode, hmask, hs, hf⟩ :=
      wotsRowStep h u l tree lf i target sig (digit i) seed hu.1 hi hlf htarget hk' hd' hsg' htp' (hcap i hi) ha hn
    refine ⟨v, c, hv, hc, hr, ?_, ?_, ?_, hu.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases he : j = i
      · simpa only [he, ends] using hnode
      · have hb : 0x3800 + 16 * j + 8 < 0x3960 := by omega
        exact hf.node (hb.trans (by decide))
          (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; unfold tritArrayAddr at htritHi ⊢; omega)
          (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; unfold tritArrayAddr at htritHi ⊢; omega)
          (hu.2.1 j (by omega))
    · have hprev : u.getMem 0x24c8 = wotsTopMask (fun j : Fin i => ends j.val) := hu.2.2.1
      have he : wotsTopMask (fun j : Fin i => ends j.val) ||| (topBit64 (ends i).2.2 <<< (2 * i)) =
          wotsTopMask (fun j : Fin (i + 1) => ends j.val) := by
        simpa only [Fin.val_castSucc, Fin.val_last] using
          wotsTopMask_snoc (fun j : Fin (i + 1) => ends j.val) (by omega)
      change MemWord v 0x24c8 (u.getMem 0x24c8 ||| (topBit64 (ends i).2.2 <<< (2 * i))) at hmask
      rwa [hprev, he] at hmask
    · intro hsel
      have hcap' := hs hsel
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · simpa only [he, saved] using hcap'.low
        · have hb : sig + 16 * j + 8 < 0xbe0 := by omega
          exact hf.node (hb.trans (by decide))
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; unfold tritArrayAddr at htritHi ⊢; omega)
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; unfold tritArrayAddr at htritHi ⊢; omega)
            ((hu.2.2.2.1 hsel).1 j (by omega))
      · intro j hj
        by_cases he : j = i
        · simpa only [he, saved] using hcap'.trit
        · have hb : tritArrayAddr (htTritBase l + j) < 0x2960 := by
            unfold tritArrayAddr at htritHi ⊢; omega
          exact hf.trit (hb.trans (by decide))
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; unfold tritArrayAddr at htritLo htritHi ⊢; omega)
            ((hu.2.2.2.1 hsel).2 j (by omega))
    · intro a hwa
      unfold wotsRowLocalWrites wotsSignatureWrites wotsEndpointWrites at hwa
      unfold wotsRowWrites
      unfold tritArrayAddr at hwa htritLo htritHi ⊢
      rcases hwa with hw | ⟨he, hw | hw | hw⟩ | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨he, Or.inl ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inl ⟨he, Or.inl ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inl ⟨he, Or.inr ⟨by omega, by omega⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr hw))
  have init : inv 0 s := ⟨hs, fun i h => (Nat.not_lt_zero i h).elim,
    by simpa only [wotsTopMask_empty] using hmask,
    fun _ => ⟨fun i h => (Nat.not_lt_zero i h).elim, fun i h => (Nat.not_lt_zero i h).elim⟩,
    Frame.refl _ _⟩
  obtain ⟨u, c, hu, hc, hdone⟩ := countedLoop h inv _ _ _ _ step s init
  let t := wotsChainBranch.res.toState u
  have hpc : t.pc = 0x1ff8 :=
    (wotsChainBranch_pc u l _ hdone.1.regs.chainReg hdone.1.chains le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have ht : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps wotsChainBranch (s := u)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState u) trivial)
  refine ⟨t, _, hu.trans ht, ?_, hpc,
    ⟨rfl, ⟨hdone.1.regs.layer, hdone.1.regs.treeReg, hdone.1.regs.leafReg, hdone.1.regs.chainReg,
      hdone.1.regs.inputBase, hdone.1.regs.outputBase⟩, hdone.1.targetReg, hdone.1.count, hdone.1.width, hdone.1.chains⟩,
    fun j => ⟨(hdone.2.1 j.val j.isLt).1, (hdone.2.1 j.val j.isLt).2⟩,
    hdone.2.2.1, ?_, hdone.2.2.2.2⟩
  · simpa only [Nat.add_zero] using hc.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0)
  · intro he
    refine ⟨fun j => ⟨((hdone.2.2.2.1 he).1 j.val j.isLt).1, ((hdone.2.2.2.1 he).1 j.val j.isLt).2⟩, ?_⟩
    intro i hi
    have hmt : MemTrit t (htTritBase l + i) (saved i).2.2 := (hdone.2.2.2.1 he).2 i hi
    simpa only [saved, node, dif_pos hi] using hmt

shrincs_block xmssLeafBranch := symRunAux {} (signSlice 0x1e60 1) 0x1e60 1 SymState.init
shrincs_block xmssLeafPrepare := pathRun {} Images.signImage 0x1e6c 5 0x1e64 hashBases
shrincs_block xmssLeafStore := pathRun {} Images.signImage 0x1e60 10 0x2074 hashBases
shrincs_block xmssMergeStart := pathRun {} Images.signImage 0x20a8 7 0x2098 hashBases

private theorem htLeafCount_le (l : Fin 4) : htN l ≤ 1024 := by
  fin_cases l <;> decide

private theorem xmssLeafBranch_pc (s : MachineState) (l : Fin 4) (lf : Nat)
    (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (hc : s.getReg .x19 = BitVec.ofNat 64 (htN l))
    (hb : lf ≤ htN l) :
    (xmssLeafBranch.res.toState s).pc = if lf < htN l then 0x1e64 else 0x2098 := by
  change (if !BitVec.ult (s.getReg .x18) (s.getReg .x19) then (0x2098 : Word) else 0x1e64) = _
  rw [hl, hc]
  have h := (htLeafCount_le l).trans_lt (by decide : 1024 < 2 ^ 64)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt h), word_toNat_of_lt _ h]
  split <;> simp_all

private theorem xmssLeafStore_steps (s : MachineState) (lf : Nat) (node : Node)
    (hp : s.pc = 0x2074) (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (hb : lf < 1024)
    (hn : MemNode s 0x2200 node)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200) :
    let dst := 0x5000 + 16 * lf
    let t := xmssLeafStore.res.toState s
    Steps Images.signImage s 9 9 t ∧ t.pc = 0x1e60 ∧ t.getReg .x18 = BitVec.ofNat 64 (lf + 1) ∧
      MemNode t dst node ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let dst := 0x5000 + 16 * lf
  let t := xmssLeafStore.res.toState s
  have ha (off : Nat) : (s.getReg .x18 <<< 4) + BitVec.ofNat 64 (0x5000 + off) =
      BitVec.ofNat 64 (dst + off) := by
    rw [hl, word_shiftNat, word_addNat]
    congr 1
    dsimp [dst]
    omega
  have h0 : (s.getReg .x18 <<< 4) + 0x5000 = BitVec.ofNat 64 dst := ha 0
  have h8 : (s.getReg .x18 <<< 4) + 0x5008 = BitVec.ofNat 64 (dst + 8) := ha 8
  have hlim : dst + 16 ≤ 0x9000 := by unfold dst; omega
  have hobl : xmssLeafStore.res.obligs s := by
    change accessValid ((s.getReg .x18 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x18 <<< 4) + 0x5000) 8 = true
    rw [h8, h0]
    have hmod : dst % 8 = 0 := by unfold dst; omega
    exact ⟨word_access (hlim.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x9000 by omega).trans (by decide)) hmod⟩
  have hincr : t.getReg .x18 = BitVec.ofNat 64 (lf + 1) := by
    change s.getReg .x18 + 1 = _
    rw [hl]
    exact word_addNat lf 1
  refine ⟨hashBasesSteps xmssLeafStore hp hi ho hobl, rfl, hincr, ?_⟩
  apply nodeStore (show dst + 8 < 2 ^ 64 from (show dst + 8 < 0x9000 by omega).trans (by decide))
  intro a
  change (if a = (s.getReg .x18 <<< 4) + 0x5008 then s.getMem 0x2208
    else if a = (s.getReg .x18 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
  rw [h8, h0, show s.getMem 0x2200 = _ from hn.1, show s.getMem 0x2208 = _ from hn.2]

private def xmssLeafCost (l : Fin 4) : Cost :=
  ⟨(69 + 54 * (htW l - 1)) * htL l + 616, (220 + 205 * (htW l - 1)) * htL l + 1395,
    htW l * htL l + 6, htW l * htL l + 1⟩

private def xmssLeafWrites (l : Fin 4) (sig lf target a : Nat) : Prop :=
  wotsRowWrites l lf target sig a ∨ wotsCompressWrites a ∨
    a = 0x5000 + 16 * lf ∨ a = 0x5000 + 16 * lf + 8

private def wotsSavedNode (h : Hash) (l : Fin 4) (tree : Word) (seed : Node)
    (leaf : Nat) (digit : Nat → Nat) (i : Fin (htL l)) : Node129 :=
  Spec.wotsChainF h l leaf i.val tree (Spec.wotsSkF h seed l tree leaf i.val) 0 (digit i.val)

structure XmssSaved (l : Fin 4) (sig : Nat) (nodes : Fin (htL l) → Node129) (s : MachineState) : Prop where
  low : ∀ i : Fin (htL l), MemNode s (sig + 16 * i.val) (node129To128 (nodes i))
  trits : TritSlice s (htTritBase l) (htL l) (fun i => if hi : i < htL l then (nodes ⟨i, hi⟩).2.2 else ⟨0, by decide⟩)

set_option maxRecDepth 8192 in
/-- Construct the current XMSS leaf and, for the target leaf, save its WOTS signature and trits. -/
theorem xmssLeaf_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree lf target s) (hli : lf < htN l) (htarget : target < htN l)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (htp : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))))
    (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0) :
    ∃ t c, Segment h s t c ∧ c.Fits (xmssLeafCost l).steps (xmssLeafCost l).cycles
        (xmssLeafCost l).blocks (xmssLeafCost l).calls ∧ XmssLeavesReady l tree (lf + 1) target t ∧
      MemNode t (0x5000 + 16 * lf) (Spec.xmssNodeF h seed l tree 0 lf) ∧
      (lf = target → XmssSaved l sig (wotsSavedNode h l tree seed target digit) t) ∧
      Frame s t (xmssLeafWrites l sig lf target) := by
  let b := xmssLeafBranch.res.toState s
  let u := xmssLeafPrepare.res.toState b
  have hp := (xmssLeafBranch_pc s l lf hs.index hs.count hli.le).trans (if_pos hli)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hu : Segment h b u ⟨2, 2, 0, 0⟩ := Segment.ordinary h (hashBasesSteps xmssLeafPrepare hp hs.inputBase hs.outputBase trivial)
  have huel : WotsRowReady l tree lf 0 target u :=
    ⟨rfl, ⟨hs.layer, hs.treeReg, hs.index, rfl, (by first | rfl | exact hs.inputBase), (by first | rfl | exact hs.outputBase)⟩, hs.targetReg, hs.count, hs.width, hs.chains⟩
  have huFrame : Frame s u (fun a => a = 0x24c8) := Frame.of_constant_writes b _ _ (by decide +kernel)
  have hl := hli.trans_le (htLeafCount_le l)
  have ht := htarget.trans_le (htLeafCount_le l)
  have hd' (i : Nat) (hi : i < htL l) : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) := by
    have := htL_le_22 l
    have hsml : 0x2320 + 8 * i < 0x23d0 := by omega
    exact (huFrame _ (hsml.trans (by decide)) (by omega)).trans (hd i hi)
  have htritHi : tritArrayAddr (htTritBase l + htL l) ≤ 0x2960 := by
    fin_cases l <;> decide
  have htritLo : 0x26b8 ≤ tritArrayAddr (htTritBase l) := by
    fin_cases l <;> decide
  obtain ⟨v, cv, huv, hcv, hpv, hv, hends, hmask, hsav, hfv⟩ :=
    wotsRows h u l tree lf target sig seed digit huel (hl.trans (by decide)) (ht.trans (by decide))
      (huFrame.node (by decide) (by decide) (by decide) hk) hd' ((huFrame _ (by decide) (by decide)).trans hsg)
      ((huFrame _ (by decide) (by decide)).trans htp) hcap halign hmin hbound rfl
  let ends := fun j : Fin (htL l) => Spec.wotsChainF h l lf j.val tree
    (Spec.wotsSkF h seed l tree lf j.val) 0 (htW l - 1)
  let q := reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree ends
  let w := writeHash ((compressResult l).toState v) (h q)
  obtain ⟨cw, hvw, hcw, hpw, hnode, hregs, hfw⟩ :=
    wotsCompress_steps h l lf tree v hpv hv.regs.layer hv.regs.leafReg hv.regs.treeReg (hl.trans (by decide))
      hv.regs.inputBase hv.regs.outputBase hv.chains ends hends hmask
  let t := xmssLeafStore.res.toState w
  have hidx : w.getReg .x18 = BitVec.ofNat 64 lf := (hregs .x18 (by decide)).trans hv.regs.leafReg
  have hwi : w.getReg .x31 = 0x2000 := (hregs .x31 (by decide)).trans hv.regs.inputBase
  have hwo : w.getReg .x3 = 0x2200 := (hregs .x3 (by decide)).trans hv.regs.outputBase
  obtain ⟨hwt, hpt, hti, htn, hft⟩ := xmssLeafStore_steps w lf (loNode (h q)) hpw hidx hl hnode hwi hwo
  have hwidth : w.getReg .x22 = v.getReg .x22 := by fin_cases l <;> rfl
  have hchains : w.getReg .x23 = v.getReg .x23 := by
    have hh : w.getReg .x23 = BitVec.ofNat 64 (htL l) := by fin_cases l <;> rfl
    exact hh.trans hv.chains.symm
  have hf₁ : Frame s u (xmssLeafWrites l sig lf target) :=
    huFrame.weaken (fun _ hw => Or.inl (Or.inr (Or.inr (Or.inr hw))))
  have hf₂ : Frame u v (xmssLeafWrites l sig lf target) := hfv.weaken (fun _ hw => Or.inl hw)
  have hf₃ : Frame v t (xmssLeafWrites l sig lf target) :=
    (hfw.weaken (fun _ hw => Or.inr (Or.inl hw))).trans (hft.weaken (fun _ hw => Or.inr (Or.inr hw)))
  refine ⟨t, _, (((hb.trans hu).trans huv).trans hvw).trans (Segment.ordinary h hwt), ?_,
    ⟨hpt, (hregs .x8 (by decide)).trans hv.regs.layer, (hregs .x9 (by decide)).trans hv.regs.treeReg, hti,
      (hregs .x19 (by decide)).trans hv.count, (hregs .x20 (by decide)).trans hv.targetReg,
      hwidth.trans hv.width, hchains.trans hv.chains, (show t.getReg .x31 = 0x2000 from rfl),
      (show t.getReg .x3 = 0x2200 from rfl)⟩, htn, ?_, (hf₁.trans hf₂).trans hf₃⟩
  · have hbC : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have huC : (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 := by decide
    have hwtC : (⟨9, 9, 0, 0⟩ : Cost).Fits 9 9 0 0 := by decide
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ((((hbC.add huC).add hcv).add hcw).add hwtC)
    exact ⟨by dsimp only [Cost.add, xmssLeafCost] at *; omega, by dsimp only [Cost.add, xmssLeafCost] at *; omega,
      by dsimp only [Cost.add, xmssLeafCost] at *; omega, by dsimp only [Cost.add, xmssLeafCost] at *; omega⟩
  · intro he
    subst target
    obtain ⟨hlo, htr⟩ := hsav rfl
    refine ⟨?_, ?_⟩
    · intro j
      have hj := j.isLt
      have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
      exact hft.node (hb.trans (by decide)) (by omega) (by omega)
        (hfw.node (hb.trans (by decide)) (by unfold wotsCompressWrites; omega)
          (by unfold wotsCompressWrites; omega) (hlo j))
    · intro i hi
      have hbi : tritArrayAddr (htTritBase l + i) < 2 ^ 64 :=
        (show tritArrayAddr (htTritBase l + i) < 0x2960 by unfold tritArrayAddr at htritHi ⊢; omega).trans (by decide)
      exact hft.trit hbi (by unfold tritArrayAddr at htritLo htritHi ⊢; omega)
        (hfw.trit hbi (by unfold wotsCompressWrites; unfold tritArrayAddr at htritLo htritHi ⊢; omega) (htr i hi))

private def xmssRowsWrites (l : Fin 4) (sig a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x3800 ≤ a ∧ a < 0x3960) ∨
    (0x5000 ≤ a ∧ a < 0x9000) ∨ (sig ≤ a ∧ a < sig + 16 * htL l) ∨
    (tritArrayAddr (htTritBase l) ≤ a ∧ a < tritArrayAddr (htTritBase l + htL l)) ∨ a = 0x24c8

/-- Construct the full XMSS leaf row and prepare its first merge level. -/
theorem xmssLeaves (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree 0 target s) (htarget : target < htN l)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (htp : MemWord s 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))))
    (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0) :
    let n := htN l
    let cost := xmssLeafCost l
    ∃ t c, Segment h s t c ∧ c.Fits (cost.steps * n + 7) (cost.cycles * n + 7)
        (cost.blocks * n) (cost.calls * n) ∧ t.pc = 0x20a8 ∧
      XmssLevelState l tree 1 n target (sig + 16 * htL l) t ∧
      NodeRow t 0x5000 n (Spec.xmssNodeF h seed l tree 0) ∧
      XmssSaved l sig (wotsSavedNode h l tree seed target digit) t ∧ Frame s t (xmssRowsWrites l sig) := by
  let n := htN l
  let cost := xmssLeafCost l
  let ready := fun lf t => XmssLeavesReady l tree lf target t ∧
    NodeRow t 0x5000 lf (Spec.xmssNodeF h seed l tree 0) ∧
    (target < lf → XmssSaved l sig (wotsSavedNode h l tree seed target digit) t) ∧ Frame s t (xmssRowsWrites l sig)
  have hn := htLeafCount_le l
  have hL := htL_le_22 l
  have htritHi : tritArrayAddr (htTritBase l + htL l) ≤ 0x2960 := by
    fin_cases l <;> decide
  have htritLo : 0x26b8 ≤ tritArrayAddr (htTritBase l) := by
    fin_cases l <;> decide
  have advance (i : Nat) (t : MachineState) (hi : i < n) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧ ready (i + 1) u := by
    have hk' := ht.2.2.2.node (by decide)
      (by unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega)
      (by unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega) hk
    have hd' (j : Nat) (hj : j < htL l) : MemWord t (0x2320 + 8 * j) (BitVec.ofNat 64 (digit j)) := by
      have hb : 0x2320 + 8 * j < 0x23d0 := by omega
      exact (ht.2.2.2 _ (hb.trans (by decide)) (by unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega)).trans (hd j hj)
    have hsg' := (ht.2.2.2 0x24a8 (by decide) (by unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega)).trans hsg
    have htp' := (ht.2.2.2 0x24d0 (by decide) (by unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega)).trans htp
    obtain ⟨u, c, hu, hc, hready, hnode, hsave, hf⟩ :=
      xmssLeaf_steps h t l tree i target sig seed digit ht.1 hi htarget hk' hd' hsg' htp' hcap halign hmin hbound
    have hi' := hi.trans_le hn
    refine ⟨u, c, hu, hc, hready, ?_, ?_, ht.2.2.2.trans (hf.weaken ?_)⟩
    · intro k hk
      by_cases he : k = i
      · simpa only [he] using hnode
      · have hb : 0x5000 + 16 * k + 8 < 0x9000 := by omega
        exact hf.node (hb.trans (by decide))
          (by unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; unfold tritArrayAddr at htritHi ⊢; omega)
          (by unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; unfold tritArrayAddr at htritHi ⊢; omega) (ht.2.1 k (by omega))
    · intro hbefore
      by_cases he : i = target
      · exact hsave he
      · have hh := ht.2.2.1 (by omega)
        refine ⟨?_, ?_⟩
        · intro j
          have hj := j.isLt
          have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
          apply hf.node (hb.trans (by decide)) _ _ (hh.low j)
          all_goals unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; unfold tritArrayAddr at htritHi ⊢; omega
        · intro idx hidx
          have hbi : tritArrayAddr (htTritBase l + idx) < 2 ^ 64 :=
            (show tritArrayAddr (htTritBase l + idx) < 0x2960 by unfold tritArrayAddr at htritHi ⊢; omega).trans (by decide)
          exact hf.trit hbi (by
            unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites
            unfold tritArrayAddr at htritLo htritHi ⊢; omega) (hh.trits idx hidx)
    · intro a ha
      unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites at ha
      unfold xmssRowsWrites
      unfold tritArrayAddr at ha htritLo htritHi ⊢
      omega
  have hst : ready 0 s :=
    ⟨hs, fun i h => (Nat.not_lt_zero i h).elim, fun h => (Nat.not_lt_zero _ h).elim, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h ready cost.steps cost.cycles cost.blocks cost.calls advance s hst
  let u := xmssLeafBranch.res.toState t
  have hpu := (xmssLeafBranch_pc t l n hdone.1.index hdone.1.count le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have hu : Segment h t u ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState t) trivial)
  let v := xmssMergeStart.res.toState u
  have hv : Segment h u v ⟨4, 4, 0, 0⟩ := Segment.ordinary h (hashBasesSteps xmssMergeStart hpu hdone.1.inputBase hdone.1.outputBase trivial)
  have hd' : v.getReg .x21 = BitVec.ofNat 64 (sig + 16 * htL l) := by
    change t.getMem 0x24a8#64 + (t.getReg .x23 <<< 4) = _
    have hs' := (hdone.2.2.2 0x24a8 (by decide) (by unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega)).trans hsg
    rw [hs', hdone.1.chains, word_shiftNat, word_addNat]
    congr 1
    omega
  have hsav := hdone.2.2.1 htarget
  refine ⟨v, _, (ht.trans hu).trans hv, ?_, rfl,
    ⟨hdone.1.layer, hdone.1.treeReg, rfl, hdone.1.count, (by first | rfl | exact hdone.1.inputBase), (by first | rfl | exact hdone.1.outputBase),
      hdone.1.targetReg, hd'⟩, fun i hi => ⟨(hdone.2.1 i hi).1, (hdone.2.1 i hi).2⟩,
    ⟨fun i => ⟨(hsav.low i).1, (hsav.low i).2⟩, hsav.trits⟩, hdone.2.2.2⟩
  have hb : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
  have hh : (⟨4, 4, 0, 0⟩ : Cost).Fits 6 6 0 0 := by decide
  simpa only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] using (hc.add hb).add hh

abbrev htSignatureBase (l : Fin 4) : Nat := 128 + htSigOff l

private theorem htSignature_bounds (l : Fin 4) :
    htSignatureBase l % 8 = 0 ∧ 16 ≤ htSignatureBase l ∧
    htSignatureBase l + 16 * (htL l + htH l) ≤ 0xbe0 := by
  fin_cases l <;> decide

structure HtLayerStored (l : Fin 4) (sig : Spec.HtLayerSig l) (s : MachineState) : Prop where
  wots : ∀ j : Fin (htL l), MemNode s (htSignatureBase l + 16 * j.val) (node129To128 (sig.wots j))
  auth : ∀ j : Fin (htH l), MemNode s (htSignatureBase l + 16 * htL l + 16 * j.val) (sig.auth j)
  trits : TritSlice s (htTritBase l) (htL l)
    (fun i => if hi : i < htL l then (sig.wots ⟨i, hi⟩).2.2 else ⟨0, by decide⟩)
  counter : MemWord s (0x23e0 + 8 * l.val) (sig.ctr.setWidth 64)

def htDetBlocks (l : Fin 4) : Nat := ![594943, 975871, 679423, 391295] l
def htDetCalls (l : Fin 4) : Nat := ![592383, 970751, 676863, 389375] l

private theorem htBodyCost (l : Fin 4) :
    (xmssLeafCost l).steps * htN l + 7 + (33 * htH l + 37 * (htN l - 1) + 2) + 27 ≤ 70000000 ∧
    (xmssLeafCost l).cycles * htN l + 7 + (33 * htH l + 166 * (htN l - 1) + 2) + 27 ≤ 250000000 ∧
    (xmssLeafCost l).blocks * htN l + (htN l - 1) = htDetBlocks l ∧
    (xmssLeafCost l).calls * htN l + (htN l - 1) = htDetCalls l := by
  fin_cases l <;> decide

def layerBodyWrites (l : Fin 4) (a : Nat) : Prop :=
  (htSignatureBase l ≤ a ∧ a < htSignatureBase l + 16 * (htL l + htH l)) ∨
    (0x2000 ≤ a ∧ a < 0x23d0) ∨ a = 0x23e0 + 8 * l.val ∨
    (tritArrayAddr (htTritBase l) ≤ a ∧ a < tritArrayAddr (htTritBase l + htL l)) ∨
    a = 0x2480 ∨ a = 0x24c8 ∨ (0x3800 ≤ a ∧ a < 0x3960) ∨ (0x5000 ≤ a ∧ a < 0x9000)

/-- Finish one accepted hypertree layer and advance the machine to its next layer. -/
theorem xmssBuild (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target ctr : Nat) (child seed : Node) (hs : WotsFound h l tree target ctr child s)
    (htarget : target < htN l) (hk : MemNode s 0 seed) :
    let ans := h (reqWotsDigest l.val target ctr tree child)
    let wots := fun j : Fin (htL l) => Spec.wotsChainF h l target j.val tree (Spec.wotsSkF h seed l tree target j.val) 0
      (extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) j)
    let sig : Spec.HtLayerSig l :=
      ⟨wots, Spec.xmssAuthF h seed l tree target, BitVec.ofNat (htCtrStoredBits l) (ctr / 8)⟩
    ∃ t c, Segment h s t c ∧ c.Fits 70000000 250000000 (htDetBlocks l) (htDetCalls l) ∧
      t.pc = 0x1ab0 ∧ MemWord t 0x2480 (BitVec.ofNat 64 (l.val + 1)) ∧
      MemNode t 0x2240 (Spec.xmssRootF h seed l tree) ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      HtLayerStored l sig t ∧ Frame s t (layerBodyWrites l) := by
  let ans := h (reqWotsDigest l.val target ctr tree child)
  let digit := fun i => if hi : i < htL l then extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) ⟨i, hi⟩ else 0
  let sig := htSignatureBase l
  let auth := sig + 16 * htL l
  let u := (xmssInitResult l).toState s
  obtain ⟨hu, hr, hctr, hfu⟩ := xmssInit_steps h s l tree target ctr child hs
  have hb := htSignature_bounds l
  have hL := htL_le_22 l
  have hpos := l.isLt
  have hctrN : 0x23e0 + 8 * l.val < 0x2400 := by omega
  have htritHi : tritArrayAddr (htTritBase l + htL l) ≤ 0x2960 := by
    fin_cases l <;> decide
  have htritLo : 0x26b8 ≤ tritArrayAddr (htTritBase l) := by
    fin_cases l <;> decide
  have hsg : MemWord u 0x24a8 (BitVec.ofNat 64 sig) := (hfu 0x24a8 (by decide) (by omega)).trans hs.params.sigPtr
  have htp : MemWord u 0x24d0 (BitVec.ofNat 64 (tritArrayAddr (htTritBase l))) :=
    (hfu 0x24d0 (by decide) (by omega)).trans hs.params.tritPtr
  have hk' : MemNode u 0 seed := hfu.node (by decide) (by omega) (by omega) hk
  have hdigits (i : Nat) (hi : i < htL l) : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) := by
    rw [show digit i = _ from dif_pos hi]
    have haddr : 0x2320 + 8 * i < 0x23d0 := by omega
    exact (hfu _ (haddr.trans (by decide)) (by omega)).trans (hs.digits ⟨i, hi⟩)
  have hcap (i : Nat) (hi : i < htL l) : digit i ≤ htW l - 1 := by
    have hlt := extractDigit_lt_w l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) ⟨i, hi⟩
    have hd : digit i = _ := dif_pos hi
    rw [hd]
    omega
  have hspan : auth + 16 * htH l ≤ 0xbe0 := by dsimp [auth, sig]; omega
  have hspan' : sig + 16 * htL l ≤ 0xbe0 := by dsimp [auth] at hspan; omega
  obtain ⟨v, cv, huv, hcv, hpv, hv, hrows, hsave, hfv⟩ :=
    xmssLeaves h u l tree target sig seed digit hr htarget hk' hdigits hsg htp hcap hb.1 hb.2.1 hspan'
  obtain ⟨w, cw, hvw, hcw, hpw, hwl, hwi, hwo, hroot, hauth, hfw⟩ :=
    xmssLevels h seed l tree auth target htarget hspan (by dsimp [auth]; omega)
      (htH l) 0 v (Nat.zero_add _) hpv (by simpa only [Spec.xmssLevelCount, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero, auth] using hv) hrows
  let t := xmssFinish.res.toState w
  obtain ⟨hwt, hpt, htRoot, htLayer, hft⟩ := xmssFinish_steps hpw hwl hwi hwo hroot
  have hf₁ : Frame s u (layerBodyWrites l) := hfu.weaken (fun a h => by unfold layerBodyWrites; omega)
  have hf₂ : Frame u v (layerBodyWrites l) := hfv.weaken (fun a h => by
    unfold xmssRowsWrites tritArrayAddr at h
    unfold layerBodyWrites tritArrayAddr
    dsimp [sig] at h
    omega)
  have hf₃ : Frame v t (layerBodyWrites l) :=
    (hfw.weaken (fun a h => by
      unfold layerBodyWrites tritArrayAddr
      unfold wotsScratch at h
      dsimp [auth, sig] at h
      omega)).trans (hft.weaken (fun a h => by unfold layerBodyWrites; omega))
  refine ⟨t, _, (((Segment.ordinary h hu).trans huv).trans hvw).trans (Segment.ordinary h hwt), ?_,
    hpt, htLayer, htRoot, rfl, rfl, ?_, (hf₁.trans hf₂).trans hf₃⟩
  · have hc := htBodyCost l
    have ha := hcv.1
    have hb := hcv.2.1
    have hw := hcw.1
    have hw' := hcw.2.1
    change cw.steps ≤ 33 * htH l + 37 * (htN l - 1) + 2 at hw
    change cw.cycles ≤ 33 * htH l + 166 * (htN l - 1) + 2 at hw'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 10 + cv.steps + cw.steps + 8 ≤ _
      omega
    · change 10 + cv.cycles + cw.cycles + 8 ≤ _
      omega
    · change 0 + cv.blocks + cw.blocks + 0 = _
      rw [hcv.2.2.1, hcw.2.2.1]
      simpa only [Nat.zero_add, Nat.add_zero, Spec.xmssLevelCount] using hc.2.2.1
    · change 0 + cv.calls + cw.calls + 0 = _
      rw [hcv.2.2.2, hcw.2.2.2]
      simpa only [Nat.zero_add, Nat.add_zero, Spec.xmssLevelCount] using hc.2.2.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have hlast : sig + 16 * i.val + 8 < 0xbe0 := by dsimp [auth] at hspan; omega
      have hs' := hft.node (hlast.trans (by decide)) (by omega) (by omega)
        (hfw.node (hlast.trans (by decide)) (by unfold wotsScratch; dsimp [auth]; omega)
          (by unfold wotsScratch; dsimp [auth]; omega) (hsave.low i))
      simpa only [wotsSavedNode, digit, dif_pos hi, sig] using hs'
    · intro i
      have hi := i.isLt
      have hb : auth + 16 * i.val + 8 < 0xbe0 := by omega
      exact hft.node (hb.trans (by decide)) (by omega) (by omega) (hauth i (by omega))
    · have htr := hsave.trits
      intro i hi
      have hbi : tritArrayAddr (htTritBase l + i) < 2 ^ 64 :=
        (show tritArrayAddr (htTritBase l + i) < 0x2960 by unfold tritArrayAddr at htritHi ⊢; omega).trans (by decide)
      have hm1 := hfw.trit hbi (by unfold wotsScratch; unfold tritArrayAddr at htritLo htritHi ⊢; omega) (htr i hi)
      have hm2 := hft.trit hbi (by unfold tritArrayAddr at htritLo htritHi ⊢; omega) hm1
      simpa only [wotsSavedNode, digit, dif_pos hi] using hm2
    · rw [grpCounterWord_ht l ctr hs.withinLimit]
      exact (hft _ (hctrN.trans (by decide)) (by omega)).trans
        ((hfw _ (hctrN.trans (by decide)) (by unfold wotsScratch; omega)).trans
          ((hfv _ (hctrN.trans (by decide)) (by
            unfold xmssRowsWrites; unfold tritArrayAddr at htritLo ⊢; omega)).trans hctr))

structure HtLayerInput (layer : Nat) (addr : Word) (seed child : Node) (s : MachineState) : Prop where
  pc : s.pc = 0x1ab0
  layerMem : MemWord s 0x2480 (BitVec.ofNat 64 layer)
  addressMem : MemWord s 0x2478 addr
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  seedMem : MemNode s 0 seed
  childMem : MemNode s 0x2240 child

def htTrials (h : Hash) (idx : Nat) (l : Fin 4) (child : Node) : Nat :=
  Spec.findCtrSteps (wotsTrialAccept h l (Spec.htTreeAddr idx l) (Spec.htLeafIdx idx l) child) (htGm l + 1) 0

def layerWrites (l : Fin 4) (a : Nat) : Prop :=
  layerBodyWrites l a ∨ (0x2478 ≤ a ∧ a < 0x24e8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Sign one hypertree layer, with an explicit continuation for a failed grind. -/
theorem htLayer_steps (h : Hash) (s : MachineState) (idx : Fin (HT_TOTAL_TREES)) (l : Fin 4)
    (seed child : Node) (hs : HtLayerInput l.val (BitVec.ofNat 64 (idx.val / 2 ^ Spec.layerShift l)) seed child s) :
    let tries := htTrials h idx.val l child
    ∃ t c, Segment h s t c ∧ Frame s t (layerWrites l) ∧
      match Spec.v3SignHtLayerF h seed idx.val l child with
      | none => t.pc = 0x1e2c ∧ c.Fits (95 + 237 * tries) (95 + 530 * tries) tries tries
      | some (ls, root) => HtLayerInput (l.val + 1) (Spec.htTreeAddr idx.val l) seed root t ∧
        HtLayerStored l ls t ∧ c.Fits (95 + 237 * tries + 70000000) (95 + 530 * tries + 250000000)
          (tries + htDetBlocks l) (tries + htDetCalls l) := by
  let lf := Spec.htLeafIdx idx.val l
  let ta := Spec.htTreeAddr idx.val l
  have hlf : lf < htN l := Spec.htLeafIdx_lt_htN idx l
  have hl := (hlf.trans_le (htLeafCount_le l)).trans (by decide : 1024 < 4096)
  obtain ⟨u, ca, hsu, hc, hstart, hfu⟩ := htStart_steps l idx child s hs.pc hs.layerMem hs.addressMem hs.inputBase hs.outputBase hs.childMem
  have hsu' : Segment h s u ca := by
    have hb := hc.2.2.1
    have hq := hc.2.2.2
    cases ca
    subst_vars
    exact Segment.ordinary h hsu
  obtain ⟨v, cb, huv, hcv, hfv, hend⟩ := wotsGrind h l ta lf child u hl hstart
  have hfv' : Frame s v (layerWrites l) := (hfu.weaken (fun _ hw => Or.inr hw)).trans
    (hfv.weaken (fun a ha => by
      unfold layerBodyWrites
      exact Or.inl (Or.inr (Or.inl (by rcases ha with ha | ha <;> omega)))))
  have hcv' := hc.add hcv
  have hseed : MemNode v 0 seed := hfv'.node (by decide)
    (by unfold layerWrites layerBodyWrites tritArrayAddr; have h := (htSignature_bounds l).2.1; omega)
    (by unfold layerWrites layerBodyWrites tritArrayAddr; have h := (htSignature_bounds l).2.1; omega) hs.seedMem
  have htreeMem : MemWord v 0x2478 ta := (hfv 0x2478 (by decide) (by decide)).trans hstart.treeMem
  cases hcase : Spec.findWotsCtrF h l lf ta child with
  | none =>
    have hp : v.pc = 0x1e2c := by simpa only [hcase] using hend
    have hspec : Spec.v3SignHtLayerF h seed idx.val l child = none := by
      unfold Spec.v3SignHtLayerF
      change (Spec.findWotsCtrF h l lf ta child >>= _) = none
      rw [hcase]
      rfl
    refine ⟨v, _, hsu'.trans huv, hfv', ?_⟩
    rw [hspec]
    exact ⟨hp, by simpa only [htTrials, Nat.zero_add] using hcv'⟩
  | some ctr =>
    have hfound : WotsFound h l ta lf ctr child v := by simpa only [hcase] using hend
    obtain ⟨t, cc, hvt, hct, htpc, htlay, htroot, hti, hto, hstored, hft⟩ :=
      xmssBuild h v l ta lf ctr child seed hfound hlf hseed
    let d := loNode (h (reqWotsDigest l.val lf ctr ta child))
    let ls : Spec.HtLayerSig l := {
      wots := fun j => Spec.wotsChainF h l lf j.val ta (Spec.wotsSkF h seed l ta lf j.val) 0 (extractDigit l d.1 d.2 j)
      auth := Spec.xmssAuthF h seed l ta lf
      ctr := BitVec.ofNat (htCtrStoredBits l) (ctr / 8) }
    have hspec : Spec.v3SignHtLayerF h seed idx.val l child = some (ls, Spec.xmssRootF h seed l ta) := by
      unfold Spec.v3SignHtLayerF
      change (Spec.findWotsCtrF h l lf ta child >>= _) = _
      rw [hcase]
      rfl
    have theta : MemWord t 0x2478 ta := (hft 0x2478 (by decide) (by
      have hb := (htSignature_bounds l).2.2
      have htritHi : tritArrayAddr (htTritBase l + htL l) ≤ 0x2960 := by
        fin_cases l <;> decide
      unfold layerBodyWrites tritArrayAddr
      omega)).trans htreeMem
    have hk : MemNode t 0 seed := hft.node (by decide)
      (by unfold layerBodyWrites tritArrayAddr; have h := (htSignature_bounds l).2.1; omega)
      (by unfold layerBodyWrites tritArrayAddr; have h := (htSignature_bounds l).2.1; omega) hseed
    refine ⟨t, _, (hsu'.trans huv).trans hvt, hfv'.trans (hft.weaken (fun _ hw => Or.inl hw)), ?_⟩
    rw [hspec]
    exact ⟨⟨htpc, htlay, theta, hti, hto, hk, htroot⟩, hstored,
      by simpa only [htTrials, Nat.zero_add] using hcv'.add hct⟩

shrincs_block htDone := pathRun {} Images.signImage 0x21e0 6 0x1ab0
  { SymState.init with regs := RegFile.init.set .x31 (.c 0x2000), mem := [(⟨none, 0x2480⟩, .c 4)] }

/-- Exit the hypertree loop after its fourth layer. -/
theorem htDone_steps (h : Hash) (s : MachineState) (hp : s.pc = 0x1ab0)
    (hl : MemWord s 0x2480 4) (hi : s.getReg .x31 = 0x2000) :
    let t := htDone.res.toState s
    Segment h s t ⟨3, 3, 0, 0⟩ ∧ t.pc = 0x21e0 ∧ Frame s t (fun _ => False) := by
  have he : ({ SymState.init with regs := RegFile.init.set .x31 (.c 0x2000), mem := [(⟨none, 0x2480⟩, .c 4)] } : SymState).toState s 0x1ab0 = s := by
    rw [← hp]
    apply MachineState.ext' <;> try rfl
    · funext r
      cases r <;> first | rfl | exact hi.symm
    · funext a
      change (if a = 0x2480 then 4 else s.getMem a) = s.getMem a
      split
      · rename_i h
        rw [h]
        exact hl.symm
      · rfl
  have hrun := (pathRun_sound {} Images.signImage 0x21e0 s _ _ _ _ htDone
    ((Oblig.all_iff s _).mp trivial)).1
  rw [he] at hrun
  refine ⟨Segment.ordinary h hrun, rfl, ?_⟩
  intro j hj _
  change (if BitVec.ofNat 64 j = 0x2480 then 4 else s.getMem (BitVec.ofNat 64 j)) = _
  split
  · rename_i h
    rw [h]
    exact hl.symm
  · rfl

end ShrincsGolfCandidate.V3.SignHtRefinement
