import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFullRun
import ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (NodeAt treeAddress)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (last)

open private smallSigned from ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev writePtr (i : Nat) := treeAddress i + 8#64
abbrev slotRange (i : Nat) : List (Nat × Nat) := [(0x4000 + 16 * i, 0x4000 + 16 * (i + 1))]

structure At (s : MachineState) (p digits sig tree : Word) (l : Fin 4) (selected i n : Nat)
    (sibling : NodeM) : Prop where
  stack : s.getReg .x2 = p
  treeReg : s.getReg .x8 = tree
  layerReg : s.getReg .x9 = BitVec.ofNat 64 l.val
  selectedDelta : s.getReg .x18 = BitVec.ofNat 64 selected - BitVec.ofNat 64 i
  siblingHigh : s.getReg .x19 = (packNodeM sibling).2
  siblingLow : s.getReg .x20 = (packNodeM sibling).1
  remaining : s.getReg .x21 = BitVec.ofNat 64 n
  indexReg : s.getReg .x22 = BitVec.ofNat 64 i
  addressReg : s.getReg .x23 = writePtr i
  sigReg : s.getReg .x25 = sig
  lastReg : s.getReg .x27 = BitVec.ofNat 64 (last l)
  lenMem : s.getMem (p + 32#64) = BitVec.ofNat 64 (htL l)
  digitsMem : s.getMem (p + 40#64) = digits
  selectedMem : s.getMem (p + 48#64) = BitVec.ofNat 64 selected

shrincs_block reuseBlock := symRun {} sign_block_23b8 0x23b8#64 5
shrincs_block argumentBlock := symRun {} sign_block_23cc 0x23cc#64 13
shrincs_block renewOne := symRun {} sign_block_2400 0x2400#64 1
shrincs_block writeBlock := symRun {} sign_block_2404 0x2404#64 7

abbrev reuseClobbers := [Reg.x10, .x11, .x12]
abbrev argumentClobbers := [Reg.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
abbrev writeClobbers := [Reg.x18, .x21, .x22, .x23]

private theorem xor_test (a b : Word) : a ^^^ b = 1#64 ↔ b = a ^^^ 1#64 := by
  constructor
  · intro h
    have hh := congrArg (a ^^^ ·) h
    simpa [← BitVec.xor_assoc] using hh
  · intro h
    simp [h, ← BitVec.xor_assoc]

/-- Reuse the precomputed sibling leaf at its original index. -/
theorem reuse (s : MachineState) (p digits sig tree : Word) (l : Fin 4) (selected i n : Nat)
    (sibling : NodeM) (h : At s p digits sig tree l selected i n sibling)
    (hpc : s.pc = 0x23b8#64) (hV : accessValid (p + 48#64) 8 = true)
    (hOne : s.getReg .x15 = 1#64) (hi : i < 1024) (hSel : selected < 1024) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = (if i = selected ^^^ 1 then 0x2404#64 else 0x23cc#64) ∧
      t.getReg .x10 = (packNodeM sibling).1 ∧ t.getReg .x11 = (packNodeM sibling).2 ∧
      RegsPreserved reuseClobbers s t ∧ t.mem = s.mem := by
  let t := reuseBlock.res.toState s
  have ho : reuseBlock.res.obligs s := by
    simp [Result.obligs, reuseBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, h.stack, hV]
  refine ⟨t, symRun_sound reuseBlock codeAt_sign_block_23b8 s hpc ho,
    ?_, h.siblingLow, h.siblingHigh, SymState.regsPreserved (st := reuseBlock.res.st) rfl s _, rfl⟩
  have hXor : BitVec.ofNat 64 selected ^^^ 1#64 = BitVec.ofNat 64 (selected ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    have hx : selected ^^^ 1 < 2 ^ 10 := Nat.xor_lt_two_pow hSel (by decide)
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : selected < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (selected ^^^ 1) < 2 ^ 64)]
  change (if CmpOp.eval .eq (s.getMem (s.getReg .x2 + 48#64) ^^^ s.getReg .x22) (s.getReg .x15) then _ else _) = _
  rw [h.stack, h.selectedMem, h.indexReg, hOne]
  have hEq : BitVec.ofNat 64 i = BitVec.ofNat 64 (selected ^^^ 1) ↔ i = selected ^^^ 1 := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      have hB : selected ^^^ 1 < 2 ^ 10 := Nat.xor_lt_two_pow hSel (by decide)
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hh
    · rintro rfl
      rfl
  simp only [CmpOp.eval, E.eval, beq_iff_eq, xor_test, hXor, hEq]

/-- Use the digit pointer only for the selected leaf. All other leaves
    execute the unsigned WOTS call. -/
theorem call (s : MachineState) (p digits sig tree leafSp : Word) (l : Fin 4) (selected i n : Nat)
    (sibling : NodeM) (h : At s p digits sig tree l selected i n sibling)
    (hpc : s.pc = 0x23cc#64) (hV0 : accessValid (p + 32#64) 8 = true)
    (hV1 : accessValid (p + 40#64) 8 = true) (hSp : p = leafSp + 736#64)
    (hi : i < 1024) (hSel : selected < 1024) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = sign_pc_wots_leaf ∧ t.getReg .x1 = 0x2400#64 ∧
      t.getReg .x2 = leafSp + 736#64 ∧ t.getReg .x10 = BitVec.ofNat 64 l.val ∧
      t.getReg .x11 = BitVec.ofNat 64 i ∧ t.getReg .x12 = tree ∧
      t.getReg .x13 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x14 = BitVec.ofNat 64 (last l) ∧
      t.getReg .x15 = (if i = selected then digits else 0#64) ∧ t.getReg .x16 = sig ∧ t.getReg .x17 = 0#64 ∧
      RegsPreserved argumentClobbers s t ∧ t.mem = s.mem := by
  let t := argumentBlock.res.toState s
  have ho : argumentBlock.res.obligs s := by
    simp [Result.obligs, argumentBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, h.stack, hV0, hV1]
  refine ⟨t, symRun_sound argumentBlock codeAt_sign_block_23cc s hpc ho, rfl, rfl, h.stack.trans hSp,
    h.layerReg, h.indexReg, h.treeReg, ?_, h.lastReg, ?_, h.sigReg, rfl,
    SymState.regsPreserved (st := argumentBlock.res.st) rfl s _, rfl⟩
  · change s.getMem (s.getReg .x2 + 32#64) = _
    rw [h.stack, h.lenMem]
  · have hEq : s.getReg .x18 = 0#64 ↔ i = selected := by
      rw [h.selectedDelta]
      constructor
      · intro hZero
        have hEq := BitVec.eq_sub_iff_add_eq.mp hZero.symm
        rw [BitVec.zero_add] at hEq
        have hh := congrArg BitVec.toNat hEq
        rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hh
      · intro he
        rw [he, BitVec.sub_self]
    change ((BinOp.eval .sltu 0#64 (s.getReg .x18) + (-1#64)) &&& s.getMem (s.getReg .x2 + 40#64)) = _
    rw [h.stack, h.digitsMem]
    have hUlt : (0#64 : Word).ult (s.getReg .x18) = true ↔ i ≠ selected := by
      simp only [BitVec.ult, decide_eq_true_eq]
      change 0 < (s.getReg .x18).toNat ↔ i ≠ selected
      rw [Nat.pos_iff_ne_zero]
      constructor
      · intro hh he
        exact hh (congrArg BitVec.toNat (hEq.mpr he))
      · intro hh he
        exact hh (hEq.mp (BitVec.eq_of_toNat_eq he))
    by_cases he : i = selected
    · have hNo : (0#64 : Word).ult (s.getReg .x18) = false :=
        Bool.eq_false_iff.mpr (fun hh => (hUlt.mp hh) he)
      simp only [BinOp.eval, hNo, Bool.false_eq_true, if_false, if_pos he]
      change BitVec.allOnes 64 &&& digits = _
      exact BitVec.allOnes_and
    · have hYes := hUlt.mpr he
      simp [BinOp.eval, hYes, he]

theorem renew (s : MachineState) (hpc : s.pc = 0x2400#64) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = 0x2404#64 ∧ t.getReg .x15 = 1#64 ∧
      RegsPreserved [.x15] s t ∧ t.mem = s.mem :=
  ⟨renewOne.res.toState s, symRun_sound renewOne codeAt_sign_block_2400 s hpc
    (by simp [Result.obligs, renewOne.res, Oblig.all]),
    rfl, rfl, SymState.regsPreserved (st := renewOne.res.st) rfl s _, rfl⟩

private theorem nextIndex (i : Nat) (hi : i < 1024) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 i) 1#64 = BitVec.ofNat 64 (i + 1) := by
  let x := (BitVec.ofNat 64 i).truncate 32 + 1#32
  have hx : x.toNat = i + 1 := by
    simp only [x, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change x.signExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  rw [smallSigned _ (by rw [hx]; omega), hx, bv_ofNat_toNat_of_lt (by omega)]

/-- Publish the current leaf in the input row and advance to the next
    leaf or to the first Merkle row. -/
theorem write (s : MachineState) (p digits sig tree : Word) (l : Fin 4) (selected i n : Nat)
    (sibling node : NodeM) (h : At s p digits sig tree l selected i n sibling)
    (hpc : s.pc = 0x2404#64) (hLo : s.getReg .x10 = (packNodeM node).1)
    (hHi : s.getReg .x11 = (packNodeM node).2) (hi : i < 1024) (hn : 0 < n ∧ n ≤ 1024)
    (hpLo : 0x8000 ≤ p.toNat) (hpHi : p.toNat + 160 ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = (if n = 1 then 0x2420#64 else 0x23b8#64) ∧
      At t p digits sig tree l selected (i + 1) (n - 1) sibling ∧ NodeAt t i node ∧
      RegsPreserved writeClobbers s t ∧ MemEqOutside (slotRange i) s t := by
  let t := writeBlock.res.toState s
  have hDst : writePtr i + 0xfffffffffffffff8#64 = treeAddress i := by
    change (treeAddress i + 8#64) + 0xfffffffffffffff8#64 = _
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have valid (d : Nat) (hd : d = 0 ∨ d = 8) :
      accessValid (treeAddress i + BitVec.ofNat 64 d) 8 = true := by
    rw [bv_ofNat_add]
    have hn' : (BitVec.ofNat 64 (0x4000 + 16 * i + d)).toNat = 0x4000 + 16 * i + d :=
      bv_ofNat_toNat_of_lt (by rcases hd with rfl | rfl <;> omega)
    apply accessValid_of_nat <;> rw [hn'] <;> rcases hd with rfl | rfl <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : writeBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [writeBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp only [Oblig.holds, E.eval, Addr.eval, h.addressReg, hDst, BitVec.add_zero]
    · exact valid 8 (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using valid 0 (by decide)
  have htI : t.getReg .x22 = BitVec.ofNat 64 (i + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x22) 1#64 = _
    rw [h.indexReg, nextIndex i hi]
  have htN : t.getReg .x21 = BitVec.ofNat 64 (n - 1) := by
    change s.getReg .x21 + 0xffffffffffffffff#64 = _
    rw [← show (-1#64 : Word) = 0xffffffffffffffff#64 from rfl, ← BitVec.sub_eq_add_neg, h.remaining]
    exact bv_ofNat_sub (by omega) (by omega)
  have htP : t.getReg .x23 = writePtr (i + 1) := by
    change s.getReg .x23 + 16#64 = _
    rw [h.addressReg]
    change (treeAddress i + 8#64) + 16#64 = treeAddress (i + 1) + 8#64
    rw [BitVec.add_assoc, BitVec.add_comm (8#64 : Word) 16#64, ← BitVec.add_assoc, treeAddress,
      treeAddress, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    congr 1
  have htD : t.getReg .x18 = BitVec.ofNat 64 selected - BitVec.ofNat 64 (i + 1) := by
    change s.getReg .x18 + 0xffffffffffffffff#64 = _
    rw [← show (-1#64 : Word) = 0xffffffffffffffff#64 from rfl, ← BitVec.sub_eq_add_neg, h.selectedDelta, BitVec.sub_sub, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have htPc : t.pc = (if n = 1 then 0x2420#64 else 0x23b8#64) := by
    have hN' : s.getReg .x21 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := htN
    simp only [t, writeBlock.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval, hN']
    have hZ : BitVec.ofNat 64 (n - 1) = 0#64 ↔ n = 1 := by
      constructor
      · intro hh
        have hNat := congrArg BitVec.toNat hh
        rw [bv_ofNat_toNat_of_lt (by omega)] at hNat
        have hZero : (0#64 : Word).toNat = 0 := rfl
        rw [hZero] at hNat
        omega
      · intro h; rw [h]
    by_cases hn' : n = 1 <;> simp [CmpOp.eval, E.eval, hZ, hn']
  have hMem : MemEqOutside (slotRange i) s t := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hh := ha _ (List.mem_singleton_self _)
    rw [he] at hh
    simp only [writeBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, h.addressReg, hDst, writePtr,
      treeAddress, BitVec.toNat_add, BitVec.toNat_ofNat, Prod.fst, Prod.snd] at hh <;> omega
  have hKeep (d : Nat) (hd : d ≤ 48) :
      t.getMem (p + BitVec.ofNat 64 d) = s.getMem (p + BitVec.ofNat 64 d) := by
    apply hMem
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    right
    rw [SignWotsSeedLoop.address_toNat p d (by omega)]
    simp only [Prod.snd]
    omega
  have hNe : treeAddress i ≠ treeAddress i + 8#64 := by
    intro he
    exact (by decide : (0#64 : Word) ≠ 8#64) (word_add_cancel_left (by simpa only [BitVec.add_zero] using he))
  refine ⟨t, symRun_sound writeBlock codeAt_sign_block_2404 s hpc ho, htPc,
    ⟨h.stack, h.treeReg, h.layerReg, htD, h.siblingHigh, h.siblingLow, htN, htI, htP, h.sigReg, h.lastReg,
      (hKeep 32 (by decide)).trans h.lenMem, (hKeep 40 (by decide)).trans h.digitsMem,
      (hKeep 48 (by decide)).trans h.selectedMem⟩, ?_,
    SymState.regsPreserved (st := writeBlock.res.st) rfl s _, hMem⟩
  constructor <;> simp [t, Result.toState_getMem, writeBlock.res, memEval, Addr.eval, E.eval,
    h.addressReg, hDst, writePtr, hNe, hLo, hHi]

end ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafStep
