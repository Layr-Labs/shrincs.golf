import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowRun
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRodata

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowControl

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame (Valid access)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth (authOffset)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

shrincs_block initBlock := symRun {} sign_block_2420 0x2420#64 20
shrincs_block startBlock := symRun {} sign_block_2470 0x2470#64 10
shrincs_block authBranch := symRun {} sign_block_2510 0x2510#64 1
private def authOffsetCode := sign_block_2514.take 1
shrincs_block authOffsetBlock := symRun {} authOffsetCode 0x2514#64 1
shrincs_block advanceBlock := symRun {} sign_block_2560 0x2560#64 2

abbrev offsetAddr (l : Fin 4) := BitVec.ofNat 64 (0xfff738 + l.val)
abbrev addrFrame (p : Word) : List (Nat × Nat) := [(p.toNat, p.toNat + 48)]

abbrev initClobbers : List Reg := [.x10, .x11, .x19, .x21, .x22, .x23]
abbrev startClobbers : List Reg := [.x9, .x10, .x11, .x18, .x20, .x24, .x25, .x27]
abbrev advanceClobbers : List Reg := [.x21]

structure Fixed (s : MachineState) (p tree : Word) (l : Fin 4) (selected : Nat) : Prop where
  stack : s.getReg .x2 = p
  treeReg : s.getReg .x8 = tree
  answerReg : s.getReg .x19 = 0x1000#64
  radixReg : s.getReg .x22 = 139#64
  strideReg : s.getReg .x23 = 65536#64
  heightReg : s.getReg .x26 = BitVec.ofNat 64 (htH l)
  wirePtr : s.getMem (p + 8#64) = 0x2cd8#64
  offsetPtr : s.getMem (p + 16#64) = offsetAddr l
  childPtr : s.getMem (p + 24#64) = 0x4010#64
  parentPtr : s.getMem (p + 32#64) = 0x4008#64
  header : s.getMem (p + 40#64) = BitVec.ofNat 64 (32 + 256 * l.val)
  selectedMem : s.getMem (p + 48#64) = BitVec.ofNat 64 selected

theorem offset_byte {s : MachineState} (h : RodataAt signImage s) (l : Fin 4) :
    s.getByte (offsetAddr l) = BitVec.ofNat 8 (authOffset l) := by
  fin_cases l
  · exact SignHtCompleteRodata.byte h 24 (by decide)
  · exact SignHtCompleteRodata.byte h 25 (by decide)
  · exact SignHtCompleteRodata.byte h 26 (by decide)
  · exact SignHtCompleteRodata.byte h 27 (by decide)

theorem init (s : MachineState) (p tree : Word) (l : Fin 4) (selected : Nat)
    (hp : Valid p) (hpc : s.pc = 0x2420#64) (hSp : s.getReg .x2 = p)
    (hLayer : s.getReg .x9 = BitVec.ofNat 64 l.val) (hTree : s.getReg .x8 = tree)
    (hLimit : s.getReg .x26 = BitVec.ofNat 64 (htH l))
    (hSelected : s.getMem (p + 48#64) = BitVec.ofNat 64 selected) :
    ∃ t, Steps signImage s 20 20 t ∧ t.pc = 0x2470#64 ∧ Fixed t p tree l selected ∧
      t.getReg .x21 = 1#64 ∧ RegsPreserved initClobbers s t ∧ MemEqOutside (addrFrame p) s t := by
  let t := initBlock.res.toState s
  have hh := hp.2
  have hAdd (x y : Word) : p + x = p + y ↔ x = y := ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have ho : initBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hSp] <;> exact access p hp _ (by decide) (by decide)
  have htMem : MemEqOutside (addrFrame p) s t := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hhout := ha (p.toNat, p.toNat + 48) (by simp [addrFrame])
    rw [he] at hhout
    simp only [initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hSp, Prod.fst, Prod.snd] at hhout <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega
  have hMemSel := htMem (p + 48#64) (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    right
    change p.toNat + 48 ≤ (p + BitVec.ofNat 64 48).toNat
    rw [address_toNat _ _ (by omega)])
  refine ⟨t, symRun_sound initBlock codeAt_sign_block_2420 s hpc ho, ?_,
    ⟨hSp, hTree, rfl, rfl, rfl, hLimit, ?_, ?_, ?_, ?_, ?_, hMemSel.trans hSelected⟩, rfl,
    SymState.regsPreserved (st := initBlock.res.st) rfl s _, htMem⟩
  · change (if CmpOp.eval .ltu (s.getReg .x26) 1#64 then _ else _) = _
    rw [hLimit]
    simp only [E.eval]
    fin_cases l <;> decide
  all_goals
    fin_cases l <;> simp (config := {decide := true}) [t, Result.toState_getMem, initBlock.res, E.eval,
      Addr.eval, BinOp.eval, hSp, hLayer, memEval, hAdd, offsetAddr]

theorem start (s : MachineState) (p tree : Word) (l : Fin 4) (lf k n : Nat)
    (hp : Valid p) (hpc : s.pc = 0x2470#64) (h : Fixed s p tree l lf)
    (hK : k ≤ 10) (hN : n ≤ 9)
    (hHeight : s.getReg .x21 = BitVec.ofNat 64 k)
    (hCount : s.getReg .x24 = BitVec.ofNat 64 (2 ^ (n + 1))) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = 0x2498#64 ∧
      SignHtRowStep.At t l tree k 0 (2 ^ n) ∧ t.getReg .x24 = BitVec.ofNat 64 (2 ^ n) ∧
      RegsPreserved startClobbers s t ∧ t.mem = s.mem := by
  let t := startBlock.res.toState s
  have ho : startBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [startBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, h.stack] <;>
      exact access p hp _ (by decide) (by decide)
  have htCount : t.getReg .x24 = BitVec.ofNat 64 (2 ^ n) := by
    change BinOp.eval (.w .srl) (s.getReg .x24) 1#64 = _
    rw [hCount]
    interval_cases n <;> decide
  have htLim : t.getReg .x27 = SignHtRowStep.rowOffset (2 ^ n) := by
    change t.getReg .x24 <<< 16 = _
    rw [htCount]
    interval_cases n <;> decide
  have htPc : t.pc = 0x2498#64 := by
    simp only [t, Result.toState, SymState.toState, startBlock.res, E.eval, BinOp.eval, hCount]
    interval_cases n <;> decide
  refine ⟨t, symRun_sound startBlock codeAt_sign_block_2470 s hpc ho, htPc,
    ⟨h.treeReg, ?_, rfl, h.answerReg, ?_, h.radixReg, h.strideReg, ?_, htLim⟩, htCount,
    SymState.regsPreserved (st := startBlock.res.st) rfl s _, rfl⟩
  · change s.getMem (s.getReg .x2 + 24#64) = _
    rw [h.stack, h.childPtr] <;> rfl
  · change s.getMem (s.getReg .x2 + 32#64) = _
    rw [h.stack, h.parentPtr] <;> rfl
  · change ((s.getReg .x21 <<< 32) >>> 20 ||| s.getMem (s.getReg .x2 + 40#64)) = _
    rw [h.stack, h.header, hHeight]
    interval_cases k <;> fin_cases l <;> decide

theorem branch (s : MachineState) (l : Fin 4) (k : Nat) (hk : k ≤ htH l)
    (hpc : s.pc = 0x2510#64) (hHeight : s.getReg .x21 = BitVec.ofNat 64 k)
    (hLimit : s.getReg .x26 = BitVec.ofNat 64 (htH l)) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if k < htH l then 0x2514#64 else 0x2560#64) ∧
      RegsPreserved [] s t ∧ t.mem = s.mem := by
  let t := authBranch.res.toState s
  refine ⟨t, symRun_sound authBranch codeAt_sign_block_2510 s hpc
    (by simp [Result.obligs, authBranch.res, Oblig.all]), ?_,
    SymState.regsPreserved (st := authBranch.res.st) rfl s _, rfl⟩
  change (if CmpOp.eval .geu (s.getReg .x21) (s.getReg .x26) then _ else _) = _
  rw [hHeight, hLimit]
  have hHt : htH l ≤ 10 := by fin_cases l <;> decide
  have hK10 := hk.trans hHt
  simp only [E.eval]
  interval_cases k <;> fin_cases l <;> decide

theorem read_offset (s : MachineState) (p tree : Word) (l : Fin 4) (lf : Nat)
    (hp : Valid p) (hpc : s.pc = 0x2514#64) (h : Fixed s p tree l lf)
    (hr : s.getByte (offsetAddr l) = BitVec.ofNat 8 (authOffset l)) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = 0x251c#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (authOffset l) ∧ RegsPreserved [.x10] s t ∧ t.mem = s.mem := by
  let u := authOffsetBlock.res.toState s
  have ho : authOffsetBlock.res.obligs s := by
    simp only [Result.obligs, authOffsetBlock.res, Oblig.all, Bool.and_eq_true, decide_eq_true_eq,
      Oblig.holds, Addr.eval, E.eval, h.stack]
    exact access p hp 16 (by decide) (by decide)
  have hsu := symRun_sound authOffsetBlock (CodeAt.sub codeAt_sign_block_2514 0 1 (by decide)) s hpc ho
  have huAddr : u.getReg .x10 + signExtend12 0#12 = offsetAddr l := by
    change s.getMem (s.getReg .x2 + 16#64) + 0#64 = _
    rw [h.stack, h.offsetPtr, BitVec.add_zero]
  have huAccess : accessValid (u.getReg .x10 + signExtend12 0#12) 1 = true := by
    rw [huAddr]
    fin_cases l <;> decide
  have huFetch : fetch signImage u = some (.base (.LBU .x10 .x10 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_2514 1 _ rfl u rfl
  let t := (u.setReg .x10 ((u.getByte (u.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64)
  have hut : Steps signImage u 1 1 t := Steps.of_lbu huFetch huAccess
  have hReg : RegsPreserved [.x10] u t := by
    intro r hr
    change (u.setReg .x10 _).getReg r = _
    apply MachineState.getReg_setReg_ne
    intro he
    exact hr (by simp [he])
  have huReg : RegsPreserved [.x10] s u := SymState.regsPreserved (st := authOffsetBlock.res.st) rfl s _
  refine ⟨t, hsu.trans hut, rfl, ?_, huReg.trans hReg (fun _ x => x) (fun _ x => x), rfl⟩
  change (u.setReg .x10 ((u.getByte (u.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).getReg .x10 = _
  rw [MachineState.getReg_setReg_eq (by decide), huAddr]
  change (s.getByte (offsetAddr l)).zeroExtend 64 = _
  rw [hr]
  fin_cases l <;> decide

theorem advance (s : MachineState) (l : Fin 4) (k : Nat) (hk : k ≤ htH l)
    (hpc : s.pc = 0x2560#64) (hHeight : s.getReg .x21 = BitVec.ofNat 64 k)
    (hLimit : s.getReg .x26 = BitVec.ofNat 64 (htH l)) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if k < htH l then 0x2470#64 else 0x2568#64) ∧
      t.getReg .x21 = BitVec.ofNat 64 (k + 1) ∧ RegsPreserved advanceClobbers s t ∧ t.mem = s.mem := by
  let t := advanceBlock.res.toState s
  have hHt : htH l ≤ 10 := by fin_cases l <;> decide
  have hK10 := hk.trans hHt
  have hNew : t.getReg .x21 = BitVec.ofNat 64 (k + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x21) 1#64 = _
    rw [hHeight]
    interval_cases k <;> decide
  refine ⟨t, symRun_sound advanceBlock codeAt_sign_block_2560 s hpc
    (by simp [Result.obligs, advanceBlock.res, Oblig.all]), ?_, hNew,
    SymState.regsPreserved (st := advanceBlock.res.st) rfl s _, rfl⟩
  change (if CmpOp.eval .geu (s.getReg .x26) (t.getReg .x21) then _ else _) = _
  rw [hLimit, hNew]
  simp only [E.eval]
  interval_cases k <;> fin_cases l <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowControl
