import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyMerge

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTopLevel

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTop (stack)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open private merkleHigh from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

private def argsState : SymState :=
  let regs := RegFile.init.set .x2 (.c stack)
  let regs := (regs.set .x8 (.c 0x1000#64)).set .x21 (.c 139#64)
  { SymState.init with regs := regs.set .x23 (.c VerifyBgsEntry.decoded) }

shrincs_block upperArgs := symRunAux { noAlias := true } verify_block_221c 0x221c#64 28 argsState

abbrev ranges : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)]
abbrev clobbers : List Reg :=
  [.x1, .x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x22]

def headerBase (j : Fin 4) : Word := w0BgsTopMerge (3 - j.val) 0

private theorem next_index (i : Fin 32) :
    BinOp.eval (.w .srl) (BitVec.ofNat 64 i.val) 1#64 = BitVec.ofNat 64 (i.val / 2) := by
  have := i.isLt
  interval_cases i.val <;> decide

private theorem header_eq (i : Fin 32) (j : Fin 4) :
    headerBase j + ((BinOp.eval (.w .srl) (BitVec.ofNat 64 i.val) 2#64) <<< 12) =
      w0BgsTopMerge (3 - j.val) (i.val / 4) := by
  have := i.isLt
  interval_cases i.val <;> fin_cases j <;> decide

private theorem side_eq (i : Fin 32) :
    (BitVec.ofNat 64 i.val <<< 62) >>> 63 =
      if i.val / 2 % 2 = 0 then 0#64 else 1#64 := by
  have := i.isLt
  interval_cases i.val <;> decide

private theorem mask_eq (w : Word) :
    w &&& 0x00ffffffffffffff#64 = (w <<< 8) >>> 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  change (w.toNat &&& (2 ^ 56 - 1)) = w.toNat * 2 ^ 8 % 2 ^ 64 / 2 ^ 8
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem remu_eq (w : Word) : rv64_remu w 139#64 = w % 139#64 := rfl

/-- Run one of the four Merkle merges above the chain-node merge. -/
theorem merge (s : MachineState) (i : Fin 32) (j : Fin 4) (tree : Word)
    (a : BitVec 256) (sib : NodeM)
    (hpc : s.pc = 0x221c#64) (hsp : s.getReg .x2 = stack)
    (hbase : s.getReg .x8 = 0x1000#64) (hradix : s.getReg .x21 = 139#64)
    (hdecoded : s.getReg .x23 = VerifyBgsEntry.decoded)
    (hpos : s.getMem VerifyBgsEntry.decoded = tree)
    (hmask : s.getMem (stack + 96#64) = 0x00ffffffffffffff#64)
    (hidx : s.getReg .x9 = BitVec.ofNat 64 i.val)
    (hhdr : s.getReg .x18 = headerBase j)
    (hptr : s.getReg .x19 = WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) + 8#64)
    (ha : AnswerAt s a)
    (hs0 : s.getMem (WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36))) = (packNodeM sib).1)
    (hs1 : s.getMem (WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) + 8#64) = (packNodeM sib).2) :
    SimRun verifyImage s (qQuery (reqBgsTopMerge (3 - j.val) (i.val / 4) tree
      (ordered (i.val / 2) (loNodeM a) sib).1 (ordered (i.val / 2) (loNodeM a) sib).2)) 47
      (fun t b c => t.pc = 0x2288#64 ∧ AnswerAt t b ∧
        t.getReg .x22 = BitVec.ofNat 64 (i.val / 2) ∧ MemEqOutside ranges s t ∧
        RegsPreserved clobbers s t ∧ c.cycles ≤ 185 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  let v := upperArgs.res.toState s
  have he : argsState.toState s 0x221c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact hbase.symm | exact hradix.symm | exact hdecoded.symm
  have hlo : (WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) + 8#64) + (-8#64) = WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) := by
    fin_cases j <;> decide
  have hv0 : accessValid (WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36))) 8 = true := by fin_cases j <;> decide
  have hv1 : accessValid (WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) + 8#64) 8 = true := by fin_cases j <;> decide
  have hlo' : (WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) + 8#64) +
      18446744073709551608#64 = WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36)) := hlo
  have ho : ∀ o ∈ upperArgs.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [upperArgs.res, Oblig.holds, E.eval, Addr.eval, hptr, hlo', hv0, hv1]
  have hs := (symRunAux_sound { noAlias := true } verifyImage s verify_block_221c 0x221c#64 28 argsState
    upperArgs.res upperArgs codeAt_verify_block_221c ho).1
  rw [he] at hs
  have hHeader : v.getReg .x10 = w0BgsTopMerge (3 - j.val) (i.val / 4) := by
    change s.getReg .x18 + ((BinOp.eval (.w .srl) (s.getReg .x9) 2#64) <<< 12) = _
    rw [hhdr, hidx, header_eq]
  have hvSide : v.getReg .x16 = if i.val / 2 % 2 = 0 then 0#64 else 1#64 := by
    change (s.getReg .x9 <<< 62) >>> 63 = _
    rw [hidx, side_eq]
  let flip := decide (i.val / 2 % 2 ≠ 0)
  have hSide : v.getReg .x16 = if flip then 1#64 else 0#64 := by
    rw [hvSide]
    by_cases h : i.val / 2 % 2 = 0 <;> simp [flip, h]
  have htree : v.getReg .x11 = tree := hpos
  have hcur0 : v.getReg .x12 = (packNodeM (loNodeM a)).1 := ha.1
  have hcur1 : v.getReg .x13 = (packNodeM (loNodeM a)).2 := by
    obtain ⟨_, h1, h2, h3⟩ := ha
    have hh := merkleHigh a
    rw [← mask_eq] at hh
    simpa (config := {decide := true}) [v, upperArgs.res, RegFile.get, E.eval, BinOp.eval, h1, h2, h3,
      show s.getMem 16641472#64 = 0x00ffffffffffffff#64 from hmask,
      digitWord, remu_eq] using hh
  have hsib0 : v.getReg .x14 = (packNodeM sib).1 := by
    change s.getMem (s.getReg .x19 + (-8#64)) = _
    rw [hptr, hlo]
    exact hs0
  have hsib1 : v.getReg .x15 = (packNodeM sib).2 := by
    change s.getMem (s.getReg .x19) = _
    rw [hptr]
    exact hs1
  have hq : VerifyMerge.mergeRequest (w0BgsTopMerge (3 - j.val) (i.val / 4)) tree
      (if flip then sib else loNodeM a) (if flip then loNodeM a else sib) =
    reqBgsTopMerge (3 - j.val) (i.val / 4) tree
      (ordered (i.val / 2) (loNodeM a) sib).1 (ordered (i.val / 2) (loNodeM a) sib).2 := by
    by_cases h : i.val / 2 % 2 = 0 <;> simp [flip, h, ordered, VerifyMerge.mergeRequest, reqBgsTopMerge]
  have hr := VerifyMerge.merge v _ tree (loNodeM a) sib flip rfl hHeader htree hcur0 hcur1 hsib0 hsib1 hSide
  rw [hq] at hr
  refine (SimRun.steps_then hs hr).conseq (by decide) ?_
  rintro t b c ⟨_, ⟨htPc, htAns, htRegs, htMem, rfl⟩, _, rfl⟩ _
  refine ⟨htPc.trans (by change 0x2288#64 &&& ~~~1#64 = 0x2288#64; decide),
    htAns, ?_, htMem, ?_, ?_, rfl, rfl⟩
  · rw [htRegs _ (by decide)]
    change BinOp.eval (.w .srl) (s.getReg .x9) 1#64 = _
    rw [hidx, next_index]
  · have hArgs : RegsPreserved clobbers s v := by
      have h := SymState.regsPreserved (st := upperArgs.res.st)
        (clob := [.x2, .x8, .x21, .x23] ++ clobbers) rfl s (upperArgs.res.pc.eval s)
      intro r hr
      by_cases h2 : r = .x2
      · subst r; exact hsp.symm
      by_cases h8 : r = .x8
      · subst r; exact hbase.symm
      by_cases h21 : r = .x21
      · subst r; exact hradix.symm
      by_cases h23 : r = .x23
      · subst r; exact hdecoded.symm
      exact h r (by simp [h2, h8, h21, h23, hr])
    exact hArgs.trans htRegs (fun _ h => h) (fun _ h => reg_mem_of_subset (by decide) h)
  · cases flip <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTopLevel
