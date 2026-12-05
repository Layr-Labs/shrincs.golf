import ShrincsGolfCandidate.V3.CarryVerifySetup

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block initChains := pathRun {} image 0x1a14 6 0x1a08 (pin SymState.init .x3 0x2200)
shrincs_block chainBranch := symRunAux {} (Images.verifyCode.drop 645) 0x1a14 1 SymState.init
shrincs_block readChain := pathRun {noAlias := true} image 0x1a54 20 0x1a18 (pin SymState.init .x3 0x2200)
shrincs_block writeEnd := pathRun {noAlias := true} image 0x1a14 18 0x1ad0 (pin SymState.init .x3 0x2200)

structure ChainsHead (s : MachineState) (layer : Fin 4) (treeIdx chain : Nat) : Prop where
  pc : s.pc = 0x1a14
  regs : ChainRegs s layer treeIdx
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepLimit : s.getReg .x22 = BitVec.ofNat 64 (htW layer - 1)

private theorem wSmall (layer : Fin 4) : htW layer < 67 := by fin_cases layer <;> decide

private theorem w_minus_one (layer : Fin 4) :
    BitVec.ofNat 64 (htW layer) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW layer - 1) := by
  fin_cases layer <;> decide

private def ChainFrameMem (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x2220 ≤ a.toNat ∧ a.toNat < 0x3800) ∨ 0x3970 ≤ a.toNat → a ≠ 0x24c8 → a ≠ 0x24d8 →
    t.getMem a = s.getMem a

theorem init_chains (s : MachineState) (l : Fin 4) (treeIdx : Nat)
    (pc : s.pc = 0x1a08) (st : ChainRegs s l treeIdx) :
    let t := initChains.res.toState s
    Steps image s 3 3 t ∧ ChainsHead t l treeIdx 0 ∧ t.getMem 0x24c8 = 0 ∧ ChainFrameMem s t := by
  intro t
  refine ⟨path_steps initChains trivial (pin_entry (init_entry s pc) st.dst),
    ⟨rfl, ⟨st.src, rfl, st.layerReg, st.treeReg, st.heightReg, st.radix, st.chainCount,
      st.leafReg, st.countMem, st.signature⟩, rfl, ?_⟩, rfl, fun _ _ h _ => if_neg h⟩
  change s.getReg .x19 + 0xffffffffffffffff#64 = _
  rw [st.radix, w_minus_one]

theorem chains_branch_pc {s : MachineState} {layer : Fin 4} {treeIdx chain : Nat}
    (st : ChainsHead s layer treeIdx chain) (hc : chain ≤ htL layer) :
    (chainBranch.res.toState s).pc = if chain < htL layer then 0x1a18 else 0x1b08 := by
  have n := htL_le_23 layer
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x20) then (0x1b08 : Word) else 0x1a18) = _
  rw [st.chainReg, st.regs.chainCount, wordUlt (by omega) (by omega)]
  by_cases h : chain < htL layer <;> simp [h]

theorem chainAddress (base chain : Nat) (k : Nat) :
    (BitVec.ofNat 64 chain <<< k) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 2 ^ k * chain) := by
  rw [wordShl, ofNat64_add]
  congr 1
  rw [Nat.add_comm, Nat.mul_comm]

theorem sigPtrValid (l : Fin 4) : 0x80 + htSigOffR2a l + 16 * htL l ≤ 0x2000 := by
  fin_cases l <;> decide

private theorem sigPtrAlign (l : Fin 4) : (0x80 + htSigOffR2a l) % 8 = 0 := by
  fin_cases l <;> decide


def topAddr (l : Fin 4) : Word := BitVec.ofNat 64 (0x2410 + 8 * l.val)

private theorem topAddr_eq {s : MachineState} {l : Fin 4} {treeIdx : Nat} (st : ChainRegs s l treeIdx) :
    (s.getReg .x8 <<< 3) + 0x2410 = topAddr l := by
  rw [st.layerReg]
  exact chainAddress _ _ _

private theorem chain_read_oblig {s : MachineState} {l : Fin 4} {treeIdx chain : Nat}
    (st : ChainsHead s l treeIdx chain) (hc : chain < htL l) :
    readChain.res.obligs (chainBranch.res.toState s) := by
  let p := 0x80 + htSigOffR2a l
  let r := s.getReg .x21
  let sig := s.getReg .x27 + (r <<< (4 : Nat))
  let dig := (r <<< (3 : Nat)) + 0x2320
  have eqSig : sig = BitVec.ofNat 64 (p + 16 * chain) := by
    change s.getReg .x27 + (s.getReg .x21 <<< 4) = _
    rw [st.chainReg, st.regs.signature, BitVec.add_comm]
    exact chainAddress _ _ _
  have eqDig : dig = Half.addr chain := by
    change (s.getReg .x21 <<< 3) + BitVec.ofNat 64 0x2320 = _
    rw [st.chainReg]
    exact chainAddress _ _ _
  have hSig := sigPtrValid l
  have aSig := sigPtrAlign l
  have lh := htL_le_23 l
  have hi := l.isLt
  have size : MEMORY_BYTES = 16777216 := rfl
  simp only [readChain.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
    Result.toState_getReg, BitVec.add_zero]
  change dig ≠ (0x24d8 : Word) ∧ accessValid dig 8 = true ∧
    accessValid ((s.getReg .x8 <<< 3) + 0x2410) 8 = true ∧
    accessValid (sig + BitVec.ofNat 64 8) 8 = true ∧ accessValid sig 8 = true
  rw [eqDig, eqSig, topAddr_eq st.regs, ofNat64_add]
  refine ⟨?_, validDword _ (by omega) (by omega), validDword _ (by omega) (by omega),
    validDword _ (by omega) (by omega), validDword _ (by omega) (by omega)⟩
  intro h
  have h' := congrArg BitVec.toNat h
  rw [Half.addr_toNat _ (by omega)] at h'
  change 0x2320 + 8 * chain = 0x24d8 at h'
  omega

def endAddr (j : Nat) : Word := BitVec.ofNat 64 (0x3800 + 16 * j)

private theorem end_toNat (j : Nat) (bound : j < 23) :
    (endAddr j).toNat = 0x3800 + 16 * j ∧ (endAddr j + 8).toNat = 0x3800 + 16 * j + 8 := by
  constructor
  · exact Nat.mod_eq_of_lt (lt_trans (by omega : 0x3800 + 16 * j < 0x3970) (by decide))
  · change (BitVec.ofNat 64 (0x3800 + 16 * j) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (lt_trans (by omega : 0x3800 + 16 * j + 8 < 0x3970) (by decide))

private theorem end_write {s : MachineState} {chain : Nat} {n : Node129}
    (reg : s.getReg .x21 = BitVec.ofNat 64 chain) (hc : chain < 23)
    (node : (s.getReg .x23, s.getReg .x24) = node129To128 n)
    (top : s.getMem 0x24d8 = topBit64 n.2.2) :
    writeEnd.res.obligs s ∧ ∀ a : Word, (writeEnd.res.toState s).getMem a =
      if a = 0x24c8 then s.getMem 0x24c8 ||| (topBit64 n.2.2 <<< chain)
      else if a = endAddr chain + 8 then n.2.1 else if a = endAddr chain then n.1 else s.getMem a := by
  have lo : (s.getReg .x21 <<< 4) + 0x3800 = endAddr chain := by
    rw [reg]
    exact chainAddress _ _ _
  have hi : (s.getReg .x21 <<< 4) + 0x3808 = endAddr chain + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  constructor
  · have size : MEMORY_BYTES = 16777216 := rfl
    change (0x24c8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3800 ∧
      (0x24c8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3808 ∧
      (0x24d8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3800 ∧
      (0x24d8 : Word) ≠ (s.getReg .x21 <<< 4) + 0x3808 ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3808) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3800) 8 = true
    rw [lo, hi]
    have bounds := end_toNat chain hc
    have ne (v : Word) (hv : v.toNat < 0x3800) : v ≠ endAddr chain ∧ v ≠ endAddr chain + 8 := by
      constructor
      · intro he
        have he' := congrArg BitVec.toNat he
        rw [bounds.1] at he'
        omega
      · intro he
        have he' := congrArg BitVec.toNat he
        rw [bounds.2] at he'
        omega
    obtain ⟨n₀, n₁⟩ := ne 0x24c8 (by decide)
    obtain ⟨n₂, n₃⟩ := ne 0x24d8 (by decide)
    change _ ∧ _ ∧ _ ∧ _ ∧ accessValid (BitVec.ofNat 64 (0x3800 + 16 * chain) + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [ofNat64_add]
    exact ⟨n₀, n₁, n₂, n₃, validDword _ (by omega) (by omega), validDword _ (by omega) (by omega)⟩
  · intro a
    change (if a = 0x24c8 then s.getMem 0x24c8 ||| BinOp.eval .sll (s.getMem 0x24d8) (s.getReg .x21)
      else if a = (s.getReg .x21 <<< 4) + 0x3808 then s.getReg .x24
      else if a = (s.getReg .x21 <<< 4) + 0x3800 then s.getReg .x23 else s.getMem a) = _
    rw [lo, hi, show s.getReg .x23 = n.1 from congrArg Prod.fst node,
      show s.getReg .x24 = n.2.1 from congrArg Prod.snd node, top]
    simp only [BinOp.eval, reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hc (by decide : 23 < 2 ^ 64)),
      Nat.mod_eq_of_lt (lt_trans hc (by decide : 23 < 64))]

theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4}
    {treeIdx chain digit : Nat} {sigNode : Node129} (st : ChainsHead s l treeIdx chain)
    (hc : chain < htL l) (hd : digit ≤ htW l - 1)
    (dMem : s.getMem (Half.addr chain) = BitVec.ofNat 64 digit)
    (sigMem : nodeAt s (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * chain)) = node129To128 sigNode)
    (sigTop : ((s.getMem (topAddr l) >>> chain) &&& 1) = topBit64 sigNode.2.2) :
    let n := htW l - 1 - digit
    let out := wotsChainOn answer l (htLeafIdx treeIdx l) chain (htTreeAddr treeIdx l) n i digit sigNode
    ∃ t, Trace image answer i s (40 * n + 31) (172 * n + 31) n n t ∧
      ChainsHead t l treeIdx (chain + 1) ∧ ChainFrameMem s t ∧
      t.getMem 0x24c8 = s.getMem 0x24c8 ||| (topBit64 out.2.2 <<< chain) ∧
      ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a =
        if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else s.getMem a := by
  intro n out
  let b := chainBranch.res.toState s
  let entry := readChain.res.toState b
  have countLt := htL_le_23 l
  have bound : chain < 23 := by omega
  have br : Steps image s 1 1 b := block_steps chainBranch
    (codeAt_drop image 0x1a14 645 rfl (by decide)) trivial (init_entry s st.pc)
  have read : Steps image b 15 15 entry := path_steps readChain (chain_read_oblig st hc)
    (pin_entry (init_entry b ((chains_branch_pc st hc.le).trans (if_pos hc))) st.regs.dst)
  have sigAddr : s.getReg .x27 + (s.getReg .x21 <<< 4) = BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * chain) := by
    rw [st.chainReg, st.regs.signature, BitVec.add_comm]
    exact chainAddress _ _ _
  have digitAddr : (s.getReg .x21 <<< 3) + 0x2320 = Half.addr chain := by
    rw [st.chainReg]
    exact chainAddress _ _ _
  have stepReg : entry.getReg .x25 = BitVec.ofNat 64 digit := by
    change s.getMem ((s.getReg .x21 <<< 3) + 0x2320) = _
    rw [digitAddr, dMem]
  have low : entry.getReg .x23 = sigNode.1 := by
    change s.getMem (s.getReg .x27 + (s.getReg .x21 <<< 4)) = _
    rw [sigAddr]
    exact congrArg Prod.fst sigMem
  have high : entry.getReg .x24 = sigNode.2.1 := by
    change s.getMem ((s.getReg .x27 + (s.getReg .x21 <<< 4)) + 8) = _
    rw [sigAddr]
    exact congrArg Prod.snd sigMem
  have top : entry.getMem 0x24d8 = topBit64 sigNode.2.2 := by
    change BinOp.eval .srl (s.getMem ((s.getReg .x8 <<< 3) + 0x2410)) (s.getReg .x21) &&& 1 = _
    simp only [BinOp.eval, topAddr_eq st.regs, st.chainReg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans bound (by decide : 23 < 2 ^ 64)), Nat.mod_eq_of_lt (lt_trans bound (by decide : 23 < 64))]
    exact sigTop
  have entryHead : WotsHead entry l (htLeafIdx treeIdx l) chain digit (htTreeAddr treeIdx l) sigNode :=
    ⟨rfl, st.regs.src, rfl, st.regs.layerReg, st.regs.leafReg, st.chainReg, stepReg,
      st.stepLimit, st.regs.treeReg, low, high, top⟩
  obtain ⟨m, loop, pc, src, dst, layerReg, leafReg, chainReg, limit, ta, value, flag, frame⟩ :=
    wots_loop answer l (htLeafIdx treeIdx l) chain (htTreeAddr treeIdx l) (leafIndex_lt _ _) bound
      n i digit (by dsimp only [n]; omega) entry sigNode entryHead
  obtain ⟨valid, write⟩ := end_write chainReg bound value flag
  let t := writeEnd.res.toState m
  have store : Steps image m 14 14 t := path_steps writeEnd valid (pin_entry (init_entry m pc) dst)
  have whole := Trace.ordinary (br.trans read) (loop.trans (.ofSteps store))
  have mem (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat)
      (hb : a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat) (hn : a ≠ 0x24c8) (ht : a ≠ 0x24d8) :
      t.getMem a = if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else s.getMem a := by
    rw [write a, if_neg hn, frame.mem a ha hb ht]
    change (if a = endAddr chain + 8 then out.2.1 else if a = endAddr chain then out.1 else
      if a = 0x24d8 then _ else s.getMem a) = _
    rw [if_neg ht]
  refine ⟨t, whole.costs (by omega) (by omega) rfl rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ⟨src, rfl, layerReg, ta,
      (frame.regs .x18 (by decide)).trans st.regs.heightReg,
      (frame.regs .x19 (by decide)).trans st.regs.radix,
      (frame.regs .x20 (by decide)).trans st.regs.chainCount, leafReg, ?_,
      (frame.regs .x27 (by decide)).trans st.regs.signature⟩, ?_, limit⟩
    · rw [mem 0x24e0 (by decide) (by decide) (by decide) (by decide)]
      have lo : (0x24e0 : Word) ≠ endAddr chain := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).1] at h; change 0x24e0 = _ at h; omega
      have hi : (0x24e0 : Word) ≠ endAddr chain + 8 := by
        intro eq; have h := congrArg BitVec.toNat eq; rw [(end_toNat _ bound).2] at h; change 0x24e0 = _ at h; omega
      rw [if_neg hi, if_neg lo, st.regs.countMem]
    · change m.getReg .x21 + BitVec.ofNat 64 1 = _
      rw [chainReg, ofNat64_add]
  · intro a ha hn ht
    rw [mem a (by omega) (by omega) hn ht]
    have lo (eq : a = endAddr chain) : False := by rw [eq, (end_toNat _ bound).1] at ha; omega
    have hi (eq : a = endAddr chain + 8) : False := by rw [eq, (end_toNat _ bound).2] at ha; omega
    rw [if_neg hi, if_neg lo]
  · rw [write 0x24c8, if_pos rfl, frame.mem 0x24c8 (by decide) (by decide) (by decide)]
    rfl
  · intro a ha
    exact mem a (by omega) (by omega)
      (by intro eq; rw [eq] at ha; revert ha; decide)
      (by intro eq; rw [eq] at ha; revert ha; decide)

theorem ChainFrameMem.trans {s t u : MachineState} (first : ChainFrameMem s t)
    (last : ChainFrameMem t u) : ChainFrameMem s u :=
  fun a h h₀ h₁ => (last a h h₀ h₁).trans (first a h h₀ h₁)

private def stepCount (l : Fin 4) (lo hi : Word) (j : Nat) : Nat :=
  if h : j < htL l then htW l - 1 - extractDigit l lo hi ⟨j, h⟩ else 0

def chainCalls (l : Fin 4) (lo hi : Word) (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, stepCount l lo hi j

theorem chainCalls_full (l : Fin 4) (lo hi : Word) (accept : wotsAccept l lo hi = true) :
    chainCalls l lo hi (htL l) = htL l * (htW l - 1) - htTargetSum l := by
  have sum : digitSum l lo hi = htTargetSum l := by
    have h := accept
    dsimp only [wotsAccept] at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [← verify_steps_sum l lo hi sum, chainCalls, ← Fin.sum_univ_eq_sum_range (stepCount l lo hi)]
  apply Finset.sum_congr rfl
  intro j _
  unfold stepCount
  rw [dif_pos j.isLt]

def chainEndOn (answer : Tape) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) : Node129 :=
  wotsChainOn answer l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l)
    (stepCount l lo hi j.val) (i + chainCalls l lo hi j.val) (extractDigit l lo hi j) (sig.wots j)

theorem chainEndOn_const (h : Hash) (i : Nat) (l : Fin 4) (treeIdx : Nat)
    (lo hi : Word) (sig : HtLayerSig l) (j : Fin (htL l)) :
    chainEndOn (fun _ => h) i l treeIdx lo hi sig j =
      wotsChainF h l (htLeafIdx treeIdx l) j.val (htTreeAddr treeIdx l) (sig.wots j)
        (extractDigit l lo hi j) (htW l - 1 - extractDigit l lo hi j) := by
  rw [chainEndOn, wotsChainOn_const, stepCount, dif_pos j.isLt]

private theorem end_table_update {s t : MachineState} {j k : Nat} {n : Node}
    (hj : j < 23) (hk : k < 23)
    (write : ∀ a : Word, 0x3800 ≤ a.toNat → t.getMem a =
      if a = endAddr j + 8 then n.2 else if a = endAddr j then n.1 else s.getMem a) :
    nodeAt t (endAddr k) = if k = j then n else nodeAt s (endAddr k) := by
  have low := (end_toNat k hk).1
  have high := (end_toNat k hk).2
  have loMem := write (endAddr k) (by omega)
  have hiMem := write (endAddr k + 8) (by omega)
  by_cases same : k = j
  · subst k
    rw [if_pos rfl]
    have ne (eq : endAddr j = endAddr j + 8) : False := by
      have h := congrArg BitVec.toNat eq
      rw [low, high] at h
      omega
    apply Prod.ext
    · change t.getMem _ = n.1
      rw [loMem, if_neg ne, if_pos rfl]
    · change t.getMem (_ + 8) = n.2
      rw [hiMem, if_pos rfl]
  · have eqA : endAddr k ≠ endAddr j + 8 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [low, (end_toNat j hj).2] at eq
      omega
    have eqB : endAddr k ≠ endAddr j := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [low, (end_toNat j hj).1] at eq
      omega
    have eqC : endAddr k + 8 ≠ endAddr j + 8 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [high, (end_toNat j hj).2] at eq
      omega
    have eqD : endAddr k + 8 ≠ endAddr j := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [high, (end_toNat j hj).1] at eq
      omega
    rw [if_neg same]
    apply Prod.ext
    · change t.getMem _ = s.getMem _
      rw [loMem, if_neg eqA, if_neg eqB]
    · change t.getMem (_ + 8) = s.getMem (_ + 8)
      rw [hiMem, if_neg eqC, if_neg eqD]

theorem chains_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (start : ChainsHead s l treeIdx 0) (lo hi : Word) (sig : HtLayerSig l)
    (digitMem : ∀ j : Fin (htL l), s.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit l lo hi j))
    (sigMem : ∀ j : Fin (htL l), nodeAt s (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * j.val)) = node129To128 (sig.wots j))
    (sigTop : ∀ j : Fin (htL l), (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 (sig.wots j).2.2)
    (mask₀ : s.getMem 0x24c8 = 0)
    (n : Nat) (hn : n ≤ htL l) :
    let calls := chainCalls l lo hi n
    ∃ t, Trace image answer i s (40 * calls + 31 * n) (172 * calls + 31 * n) calls calls t ∧
      ChainsHead t l treeIdx n ∧ ChainFrameMem s t ∧
      t.getMem 0x24c8 = wotsTopMask (fun j : Fin n => chainEndOn answer i l treeIdx lo hi sig ⟨j.val, by omega⟩) ∧
      ∀ j : Fin (htL l), nodeAt t (endAddr j.val) =
        if j.val < n then node129To128 (chainEndOn answer i l treeIdx lo hi sig j) else nodeAt s (endAddr j.val) := by
  intro calls
  induction n with
  | zero =>
    exact ⟨s, .empty _ _, start, fun _ _ _ _ => rfl, mask₀, fun _ => (if_neg (Nat.not_lt_zero _)).symm⟩
  | succ n ih =>
    obtain ⟨p, path, head, frame, mask, table⟩ := ih (by omega)
    let j : Fin (htL l) := ⟨n, by omega⟩
    have hl := htL_le_23 l
    have step : htW l - 1 - extractDigit l lo hi j = stepCount l lo hi n := by
      unfold stepCount
      rw [dif_pos j.isLt]
    have readDigit : p.getMem (Half.addr n) = BitVec.ofNat 64 (extractDigit l lo hi j) := by
      have ad := Half.addr_toNat n (by omega)
      have ne (v : Word) (hv : 0x23d8 ≤ v.toNat) : Half.addr n ≠ v := by
        intro h
        rw [h] at ad
        omega
      rw [frame _ (Or.inr (Or.inl (by rw [ad]; omega))) (ne _ (by decide)) (ne _ (by decide))]
      exact digitMem j
    let a := BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * n)
    have size := sigPtrValid l
    have addrLo : a.toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * n)).toNat < _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have addrHi : (a + 8).toNat < 0x2000 := by
      change (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * n) + BitVec.ofNat 64 8).toNat < _
      rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have readSig : nodeAt p a = node129To128 (sig.wots j) := by
      refine (Prod.ext (frame a (Or.inl addrLo) ?_ ?_) (frame (a + 8) (Or.inl addrHi) ?_ ?_)).trans (sigMem j) <;>
        intro eq <;> first | (rw [eq] at addrLo; revert addrLo; decide) | (rw [eq] at addrHi; revert addrHi; decide)
    have topMem : p.getMem (topAddr l) = s.getMem (topAddr l) := by
      fin_cases l <;> exact frame _ (by decide) (by decide) (by decide)
    have readTop : (p.getMem (topAddr l) >>> n) &&& 1 = topBit64 (sig.wots j).2.2 := by
      rw [topMem]
      exact sigTop j
    obtain ⟨t, next, ready, keep, maskNext, mem⟩ := chain_step answer (i + chainCalls l lo hi n) head j.isLt
      (extractDigit_le_w_sub_one l lo hi j) readDigit readSig readTop
    have total : calls = chainCalls l lo hi n + stepCount l lo hi n := by
      change chainCalls l lo hi (n + 1) = _
      unfold chainCalls
      rw [Finset.sum_range_succ]
    have trace := path.trans next
    refine ⟨t, trace.costs (by rw [total, ← step]; omega) (by rw [total, ← step]; omega)
      (by rw [total, ← step]) (by rw [total, ← step]), ready, ChainFrameMem.trans frame keep, ?_, ?_⟩
    · rw [maskNext, mask]
      have hs := wotsTopMask_snoc
        (fun j' : Fin (n + 1) => chainEndOn answer i l treeIdx lo hi sig ⟨j'.val, by omega⟩)
        (by omega : n < 64)
      change _ ||| (topBit64 (wotsChainOn answer l (htLeafIdx treeIdx l) n (htTreeAddr treeIdx l)
        (htW l - 1 - extractDigit l lo hi j) (i + chainCalls l lo hi n) (extractDigit l lo hi j) (sig.wots j)).2.2 <<< n) = _
      rw [step]
      exact hs
    · intro q
      let out := wotsChainOn answer l (htLeafIdx treeIdx l) n (htTreeAddr treeIdx l)
        (htW l - 1 - extractDigit l lo hi j) (i + chainCalls l lo hi n) (extractDigit l lo hi j) (sig.wots j)
      rw [end_table_update (s := p) (n := node129To128 out) (by omega : n < 23) (by have := q.isLt; omega) mem]
      by_cases same : q.val = n
      · have hq : q = j := Fin.ext same
        subst q
        rw [if_pos rfl, if_pos (by change n < n + 1; omega)]
        unfold out
        rw [chainEndOn, ← step]
      · rw [if_neg same, table]
        have h : q.val < n ↔ q.val < n + 1 := by omega
        simp only [h]



end ShrincsGolfCandidate.V3.VerifyHt
