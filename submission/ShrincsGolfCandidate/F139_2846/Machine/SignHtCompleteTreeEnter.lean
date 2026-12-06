import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRodata

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeEnter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame (Valid SavedAt)

set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

private def prefixCode := (sign_block_22e4.drop 14).take 12
private def tailCode := sign_block_22e4.drop 27
shrincs_block prefixBlock := symRun {} prefixCode 0x231c#64 12
shrincs_block tailBlock := symRun {} tailCode 0x2350#64 26

abbrev chainOffset : Fin 4 → Nat := ![50, 73, 95, 116]
abbrev signature (l : Fin 4) := BitVec.ofNat 64 (0x2000 + 24 * chainOffset l)
abbrev localFrame (p : Word) : List (Nat × Nat) := [(p.toNat, p.toNat + 56)]
abbrev clobbers : List Reg := [.x8, .x9, .x10, .x12, .x13, .x14, .x15, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

structure Args (s : MachineState) (p digits tree : Word) (l : Fin 4) (selected : Nat) (auth₀ : NodeM) : Prop where
  stack : s.getReg .x2 = p
  layer : s.getReg .x10 = BitVec.ofNat 64 l.val
  leaf : s.getReg .x11 = BitVec.ofNat 64 selected
  tree : s.getReg .x12 = tree
  digits : s.getReg .x13 = digits
  authLow : s.getReg .x14 = (packNodeM auth₀).1
  authHigh : s.getReg .x15 = (packNodeM auth₀).2

private theorem offsetByte {s : MachineState} (h : RodataAt signImage s) (l : Fin 4) :
    s.getByte (BitVec.ofNat 64 (0xfff740 + l.val)) = BitVec.ofNat 8 (chainOffset l) := by
  fin_cases l
  · exact SignHtCompleteRodata.byte h 32 (by decide)
  · exact SignHtCompleteRodata.byte h 33 (by decide)
  · exact SignHtCompleteRodata.byte h 34 (by decide)
  · exact SignHtCompleteRodata.byte h 35 (by decide)

private structure Prefix (s : MachineState) (p digits tree : Word) (seed : Node) (l : Fin 4)
    (lf : Nat) (auth₀ : NodeM) : Prop where
  stack : s.getReg .x2 = p
  layer : s.getReg .x9 = BitVec.ofNat 64 l.val
  leaf : s.getReg .x11 = BitVec.ofNat 64 lf
  index : s.getReg .x22 = 0#64
  treeReg : s.getReg .x8 = tree
  authLow : s.getReg .x20 = (packNodeM auth₀).1
  authHigh : s.getReg .x19 = (packNodeM auth₀).2
  digitsMem : s.getMem (p + 40#64) = digits
  offset : s.getReg .x10 = BitVec.ofNat 64 (chainOffset l)
  heightBase : s.getReg .x12 = 0xfff748#64
  stride : s.getReg .x14 = BitVec.ofNat 64 (8 * l.val)
  height : s.getMem (BitVec.ofNat 64 (0xfff748 + 8 * l.val)) = BitVec.ofNat 64 (htH l)
  width : s.getMem (SignWotsUnrankFrame.widthAddr l) = BitVec.ofNat 64 (htW l)
  length : s.getMem (SignWotsUnrankFrame.lengthAddr l) = BitVec.ofNat 64 (htL l)
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

private theorem enter_prefix (s : MachineState) (p digits tree : Word) (seed : Node) (l : Fin 4)
    (selected : Nat) (auth₀ : NodeM) (hp : Valid p) (hTop : p.toNat + 160 ≤ 0xfff720)
    (hpc : s.pc = 0x231c#64) (h : Args s p digits tree l selected auth₀)
    (hLow : s.getMem 0#64 = seed.1) (hHigh : s.getMem 8#64 = seed.2)
    (hFloor : 0x8000 ≤ p.toNat) (hr : RodataAt signImage s) :
    ∃ v, Steps signImage s 13 13 v ∧ v.pc = 0x2350#64 ∧ Prefix v p digits tree seed l selected auth₀ ∧
      RegsPreserved clobbers s v ∧ MemEqOutside (localFrame p) s v := by
  let u := prefixBlock.res.toState s
  have hh := hp.2
  have hv (d : Nat) (hd : d ≤ 152) (hAlign : d % 8 = 0) := SignHtCompleteTreeFrame.access p hp d hd hAlign
  have hFrame (d : Nat) (hd : d ≤ 152) : (p + BitVec.ofNat 64 d).toNat = p.toNat + d :=
    address_toNat p d (by omega)
  have ho : prefixBlock.res.obligs s := by
    simp only [Result.obligs, prefixBlock.res, Oblig.all, Bool.and_eq_true, decide_eq_true_eq,
      Oblig.holds, E.eval, Addr.eval, h.stack]
    exact hv 40 (by decide) (by decide)
  have hsu := symRun_sound prefixBlock (CodeAt.sub codeAt_sign_block_22e4 14 12 (by decide)) s hpc ho
  have huAddr : u.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (0xfff740 + l.val) := by
    simp only [u, Result.toState_getReg, prefixBlock.res, RegFile.get, E.eval, BinOp.eval, h.layer]
    fin_cases l <;> decide
  have huAccess : accessValid (u.getReg .x10 + signExtend12 0#12) 1 = true := by
    rw [huAddr]
    fin_cases l <;> decide
  have huFetch : fetch signImage u = some (.base (.LBU .x10 .x10 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_22e4 26 _ rfl u rfl
  let v := (u.setReg .x10 ((u.getByte (u.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64)
  have huv : Steps signImage u 1 1 v := Steps.of_lbu huFetch huAccess
  have huMem : MemEqOutside [(p.toNat + 40, p.toNat + 48)] s u := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hhout := ha _ (List.mem_singleton_self _)
    rw [he] at hhout
    simp only [prefixBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    simp only [Addr.eval, E.eval, h.stack, Prod.fst, Prod.snd] at hhout
    change (p + BitVec.ofNat 64 40).toNat < p.toNat + 40 ∨ p.toNat + 48 ≤ (p + BitVec.ofNat 64 40).toNat at hhout
    rw [hFrame 40 (by decide)] at hhout
    omega
  have hKeep (a : Word) (ha : 0xfff720 ≤ a.toNat) : v.getMem a = s.getMem a := by
    change u.getMem a = s.getMem a
    apply huMem
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    right
    simp only [Prod.snd]
    omega
  have huOffset : u.getByte (BitVec.ofNat 64 (0xfff740 + l.val)) = BitVec.ofNat 8 (chainOffset l) := by
    unfold MachineState.getByte
    rw [show u.getMem (alignToDword (BitVec.ofNat 64 (0xfff740 + l.val))) = s.getMem _ from
      hKeep _ (by fin_cases l <;> decide)]
    exact offsetByte hr l
  have hvOff : v.getReg .x10 = BitVec.ofNat 64 (chainOffset l) := by
    change (u.setReg .x10 ((u.getByte (u.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).getReg .x10 = _
    rw [MachineState.getReg_setReg_eq (by decide), huAddr, huOffset]
    fin_cases l <;> decide
  have hvSp : v.getReg .x2 = p := h.stack
  have hvLayer : v.getReg .x9 = BitVec.ofNat 64 l.val := h.layer
  have hvLenPtr : v.getReg .x12 = 0xfff748#64 := rfl
  have hvStride : v.getReg .x14 = BitVec.ofNat 64 (8 * l.val) := by
    change (s.getReg .x10 <<< 3) = _
    rw [h.layer]
    fin_cases l <;> decide
  have hvHeight : v.getMem (BitVec.ofNat 64 (0xfff748 + 8 * l.val)) = BitVec.ofNat 64 (htH l) :=
    (hKeep _ (by fin_cases l <;> decide)).trans (SignHtCompleteRodata.height hr l)
  have hvWidth : v.getMem (SignWotsUnrankFrame.widthAddr l) = BitVec.ofNat 64 (htW l) :=
    (hKeep _ (by fin_cases l <;> decide)).trans (SignHtCompleteRodata.width hr l)
  have hvLen : v.getMem (SignWotsUnrankFrame.lengthAddr l) = BitVec.ofNat 64 (htL l) :=
    (hKeep _ (by fin_cases l <;> decide)).trans (SignHtCompleteRodata.length hr l)
  have hvRegs : RegsPreserved clobbers s v := by
    have huReg : RegsPreserved clobbers s u := SymState.regsPreserved (st := prefixBlock.res.st) rfl s _
    have hlReg : RegsPreserved clobbers u v := by
      intro r hr
      change (u.setReg .x10 _).getReg r = _
      exact MachineState.getReg_setReg_ne u _ _ _ (fun he => hr (by simp [he, clobbers]))
    exact huReg.trans hlReg (fun _ x => x) (fun _ x => x)
  have hAllMem : MemEqOutside (localFrame p) s v := by
    change MemEqOutside (localFrame p) s u
    apply huMem.mono
    intro a ha r hr
    rcases List.mem_singleton.mp hr with rfl
    have hz := ha _ (List.mem_singleton_self _)
    simp only [Prod.fst, Prod.snd] at hz ⊢
    omega
  have hvDigits : v.getMem (p + 40#64) = digits := by
    change u.getMem (p + 40#64) = _
    simp [u, Result.toState_getMem, prefixBlock.res, E.eval, Addr.eval, h.stack, memEval, h.digits]
  have hvLow := hAllMem 0#64 (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact Or.inl (hFloor.trans_lt' (by decide)))
  have hvHigh := hAllMem 8#64 (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact Or.inl (hFloor.trans_lt' (by decide)))
  exact ⟨v, hsu.trans huv, rfl, ⟨hvSp, hvLayer, h.leaf, rfl, h.tree, h.authLow, h.authHigh, hvDigits,
    hvOff, hvLenPtr, hvStride, hvHeight, hvWidth, hvLen, hvLow.trans hLow, hvHigh.trans hHigh⟩,
    hvRegs, hAllMem⟩

private theorem enter_tail (v : MachineState) (p leafSp digits tree : Word) (seed : Node) (l : Fin 4)
    (selected : Nat) (auth₀ : NodeM) (hp : Valid p) (hSel : selected < 1024) (hFloor : 0x8000 ≤ p.toNat)
    (hpc : v.pc = 0x2350#64) (h : Prefix v p digits tree seed l selected auth₀) :
    ∃ t, Steps signImage v 26 29 t ∧ t.pc = 0x23b8#64 ∧
      SignHtLeafRun.Ready t p leafSp digits (signature l) tree seed l selected 0 (2 ^ htH l) auth₀ ∧
      t.getReg .x24 = BitVec.ofNat 64 (2 ^ htH l) ∧ t.getReg .x26 = BitVec.ofNat 64 (htH l) ∧
      RegsPreserved clobbers v t ∧ MemEqOutside (localFrame p) v t := by
  have hh := hp.2
  have hv (d : Nat) (hd : d ≤ 152) (hAlign : d % 8 = 0) := SignHtCompleteTreeFrame.access p hp d hd hAlign
  have hvSp := h.stack
  have hvLenPtr := h.heightBase
  have hvStride := h.stride
  have hvOff := h.offset
  have hvHeight := h.height
  have hvWidth := h.width
  have hvLen := h.length
  let t := tailBlock.res.toState v
  have hTailObl : tailBlock.res.obligs v := by
    simp only [Result.obligs, tailBlock.res, Oblig.all, Bool.and_eq_true, decide_eq_true_eq,
      Oblig.holds, E.eval, Addr.eval, BinOp.eval, hvSp, hvLenPtr, hvStride]
    fin_cases l <;> simp (config := {decide := true}) [hv 32 (by decide) (by decide), hv 48 (by decide) (by decide)]
  have hvt := symRun_sound tailBlock (CodeAt.sub codeAt_sign_block_22e4 27 26 (by decide)) v hpc hTailObl
  have htMem : MemEqOutside (localFrame p) v t := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hhout := ha _ (List.mem_singleton_self _)
    rw [he] at hhout
    simp only [tailBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;>
      simp only [Addr.eval, E.eval, hvSp, Prod.fst, Prod.snd] at hhout <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega
  have hLeafBits : ((BitVec.ofNat 64 selected <<< 32) >>> 32) = BitVec.ofNat 64 selected := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have hSelected : t.getReg .x18 = BitVec.ofNat 64 selected - BitVec.ofNat 64 0 := by
    change (v.getReg .x11 <<< 32) >>> 32 = _
    rw [h.leaf, hLeafBits, BitVec.sub_zero]
  have hHeightAddr : v.getReg .x12 + v.getReg .x14 = BitVec.ofNat 64 (0xfff748 + 8 * l.val) := by
    rw [hvLenPtr, hvStride, bv_ofNat_add]
  have hWidthAddr : v.getReg .x14 + 0xfff788#64 = SignWotsUnrankFrame.widthAddr l := by
    rw [BitVec.add_comm, hvStride, bv_ofNat_add]
  have hLenAddr : v.getReg .x14 + 0xfff768#64 = SignWotsUnrankFrame.lengthAddr l := by
    rw [BitVec.add_comm, hvStride, bv_ofNat_add]
  have hHeightReg : t.getReg .x26 = BitVec.ofNat 64 (htH l) := by
    change ((v.getMem (v.getReg .x12 + v.getReg .x14)).truncate 32).signExtend 64 = _
    rw [hHeightAddr, hvHeight]
    fin_cases l <;> decide
  have hCount : t.getReg .x24 = BitVec.ofNat 64 (2 ^ htH l) := by
    change BinOp.eval (.w .sll) 1#64 (t.getReg .x26) = _
    rw [hHeightReg]
    fin_cases l <;> decide
  have hRemain : t.getReg .x21 = BitVec.ofNat 64 (2 ^ htH l) := by
    change (t.getReg .x24 <<< 32) >>> 32 = _
    rw [hCount]
    fin_cases l <;> decide
  have hPc : t.pc = 0x23b8#64 := by
    change (if CmpOp.eval .eq (t.getReg .x21) 0#64 then 0x2420#64 else 0x23b8#64) = _
    rw [hRemain]
    fin_cases l <;> decide
  have hS0 := htMem 0#64 (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    left
    exact hFloor.trans_lt' (by decide))
  have hS1 := htMem 8#64 (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    left
    exact hFloor.trans_lt' (by decide))
  refine ⟨t, hvt, hPc,
    ⟨⟨h.stack, h.treeReg, h.layer, hSelected, h.authHigh, h.authLow, hRemain, h.index, rfl, ?_, ?_, ?_, ?_, ?_⟩,
      rfl, hS0.trans h.seed0, hS1.trans h.seed1⟩, hCount, hHeightReg,
    SymState.regsPreserved (st := tailBlock.res.st) rfl v _, htMem⟩
  · change ((v.getReg .x10 * 24#64) ||| 0x2000#64) = _
    rw [hvOff]
    fin_cases l <;> decide
  · simp only [t, Result.toState_getReg, tailBlock.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    try rw [hWidthAddr, hvWidth]
    fin_cases l <;> decide
  · have hAdd (x y : Word) : p + x = p + y ↔ x = y := ⟨word_add_cancel_left, congrArg (p + ·)⟩
    simp (config := {decide := true}) [t, Result.toState_getMem, tailBlock.res, E.eval, Addr.eval, BinOp.eval,
      hvSp, memEval, hLenAddr, hvLen, hAdd]
    fin_cases l <;> decide
  · have hAdd (x y : Word) : p + x = p + y ↔ x = y := ⟨word_add_cancel_left, congrArg (p + ·)⟩
    simp (config := {decide := true}) [t, Result.toState_getMem, tailBlock.res, E.eval, Addr.eval, hvSp,
      memEval, hAdd, h.digitsMem]
  · simp [t, Result.toState_getMem, tailBlock.res, E.eval, Addr.eval, hvSp, h.leaf, memEval]

theorem init (s : MachineState) (p leafSp digits tree : Word) (seed : Node) (l : Fin 4)
    (selected : Nat) (auth₀ : NodeM) (hp : Valid p) (hTop : p.toNat + 160 ≤ 0xfff720)
    (hpc : s.pc = 0x231c#64) (h : Args s p digits tree l selected auth₀)
    (hSel : selected < 1024) (hLow : s.getMem 0#64 = seed.1) (hHigh : s.getMem 8#64 = seed.2)
    (hFloor : 0x8000 ≤ p.toNat) (hr : RodataAt signImage s) :
    ∃ t, Steps signImage s 39 42 t ∧ t.pc = 0x23b8#64 ∧
      SignHtLeafRun.Ready t p leafSp digits (signature l) tree seed l selected 0 (2 ^ htH l) auth₀ ∧
      t.getReg .x24 = BitVec.ofNat 64 (2 ^ htH l) ∧ t.getReg .x26 = BitVec.ofNat 64 (htH l) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (localFrame p) s t := by
  obtain ⟨u, hsu, huPc, hu, huReg, huMem⟩ :=
    enter_prefix s p digits tree seed l selected auth₀ hp hTop hpc h hLow hHigh hFloor hr
  obtain ⟨t, hut, htPc, ht, htCount, htHeight, htReg, htMem⟩ :=
    enter_tail u p leafSp digits tree seed l selected auth₀ hp hSel hFloor huPc hu
  exact ⟨t, hsu.trans hut, htPc, ht, htCount, htHeight,
    huReg.trans htReg (fun _ x => x) (fun _ x => x), huMem.trans htMem⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeEnter
