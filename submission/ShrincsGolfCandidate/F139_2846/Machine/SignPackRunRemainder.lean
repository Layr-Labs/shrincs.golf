import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Simplex (step step_pos)
open ShrincsGolfCandidate.F139_2846.Wire (Parts)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (push value base)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop (LimbsAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def stepAddr (l : Fin 4) : Word := 0xfff7c8#64 + BitVec.ofNat 64 (8 * l.val)

private theorem data_step (s : MachineState) (hr : RodataAt signImage s) (l : Fin 4) :
    s.getMem (stepAddr l) = BitVec.ofNat 64 (step l) := by
  let address := stepAddr l
  let w := BitVec.ofNat 64 (step l)
  have haa : address.toNat = 0xfff7c8 + 8 * l.val := by fin_cases l <;> rfl
  have hbyte : ∀ i : Fin 8,
      signImage.data.getD (0xa8 + 8 * l.val + i.val) 0#8 = w.extractLsb' (8 * i.val) 8 := by
    fin_cases l <;> decide +kernel
  have hs (i : Nat) (hi : i < 8) :
      s.getByte (address + BitVec.ofNat 64 i) = w.extractLsb' (8 * i) 8 := by
    have hl := l.isLt
    have hc := hr (0xa8 + 8 * l.val + i) (by change 0xa8 + 8 * l.val + i < 2264; omega)
    rw [dataBase_sign] at hc
    have he : address + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff720 + (0xa8 + 8 * l.val + i)) := by
      unfold address stepAddr
      rw [BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
      congr 1
      omega
    rw [he]
    exact hc.trans (hbyte ⟨i, hi⟩)
  have hm := getMem_of_getByte (n := 8) s address w (by rw [haa]; omega)
    (by rw [haa]; have := l.isLt; omega) hs 0 (by decide)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show ∀ v : Word, v.extractLsb' 0 64 = v by intro v; apply BitVec.eq_of_toNat_eq; simp] using hm

private def init (l : Fin 4) : SymState :=
  { SymState.init with regs := { RegFile.init with
    r2 := .c limbsBase
    r8 := .c 0xffffffff#64
    r9 := .c 0xfff7c8#64
    r18 := .c (BitVec.ofNat 64 l.val)
    r20 := .c 0x3000#64 } }

shrincs_block call0 := pathRun {} signImage sign_pc_tail_push 14 0x26c4#64 (init 0)
shrincs_block call1 := pathRun {} signImage sign_pc_tail_push 14 0x26c4#64 (init 1)
shrincs_block call2 := pathRun {} signImage sign_pc_tail_push 14 0x26c4#64 (init 2)
shrincs_block call3 := pathRun {} signImage sign_pc_tail_push 14 0x26c4#64 (init 3)

private def call (l : Fin 4) : Result := ![call0.res, call1.res, call2.res, call3.res] l
private theorem call_eq (l : Fin 4) :
    pathRun {} signImage sign_pc_tail_push 14 0x26c4#64 (init l) = some (call l) := by
  fin_cases l
  · exact call0
  · exact call1
  · exact call2
  · exact call3

structure LoopArgs (s : MachineState) (l : Fin 4) : Prop where
  pc : s.pc = 0x26c4#64
  sp : s.getReg .x2 = limbsBase
  wordMask : s.getReg .x8 = 0xffffffff#64
  steps : s.getReg .x9 = 0xfff7c8#64
  layer : s.getReg .x18 = BitVec.ofNat 64 l.val
  ctrBase : s.getReg .x20 = 0x3000#64

private theorem sext32 (n : Nat) (h : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 = BitVec.ofNat 64 n := by
  have hw : ((BitVec.ofNat 64 n).truncate 32).toNat = n := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hmsb : ((BitVec.ofNat 64 n).truncate 32).msb = false := by
    rw [BitVec.msb_eq_decide, hw]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, if_false, Nat.add_zero,
    BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]

private theorem remainder_word (n d : Nat) (hn : n < 2 ^ 32)
    (hd : 0 < d) (hd' : d < 2 ^ 31) :
    ((rv64_remu ((BitVec.ofNat 32 n).zeroExtend 64) (BitVec.ofNat 64 d)).truncate 32).signExtend 64 =
      BitVec.ofNat 64 (n % d) := by
  have hzero : (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [hzero, rv64_remu_ofNat n d (by omega) hd (by omega), sext32 _ ((Nat.mod_lt _ hd).trans hd')]

/-- One complete counter-remainder insertion at the reverse layer loop's
tail-push call site. The signer loads the divisor from its compiled table. -/
theorem push_remainder_framed (s : MachineState) (p : Parts) (l : Fin 4) (xs : List (BitVec 32))
    (ha : LoopArgs s l) (hr : RodataAt signImage s) (hp : WireSlots.At s p)
    (hctr : p.ctr l < 2 ^ 32)
    (hx : LimbsAt s 0xfff4d0 xs) (hl : xs.length = 44)
    (hfit : value xs * step l + p.ctr l % step l < base ^ 44) :
    ∃ t, Steps signImage s 372 507 t ∧ t.pc = 0x26f8#64 ∧
      LimbsAt t 0xfff4d0 (push (step l) (p.ctr l % step l) xs).2 ∧
      value (push (step l) (p.ctr l % step l) xs).2 = value xs * step l + p.ctr l % step l ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] s t ∧
      MemEqOutside SignPackRunFrame.limbRange s t := by
  have hInit : (init l).toState s 0x26c4#64 = s := by
    refine MachineState.ext' ?_ rfl rfl ha.pc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact ha.sp.symm | exact ha.wordMask.symm |
      exact ha.steps.symm | exact ha.layer.symm | exact ha.ctrBase.symm
  let u := (call l).toState s
  have hstep := (pathRun_sound {} signImage sign_pc_tail_push s 14 0x26c4#64 (init l)
    (call l) (call_eq l) (by fin_cases l <;> simp [call, call0.res, call1.res, call2.res, call3.res])).1
  rw [hInit] at hstep
  have hs : Steps signImage s 13 16 u := by fin_cases l <;> exact hstep
  have hpc : u.pc = sign_pc_tail_push := by fin_cases l <;> rfl
  have hsp : u.getReg .x10 = limbsBase := by fin_cases l <;> rfl
  have hra : u.getReg .x1 = 0x26f8#64 := by fin_cases l <;> rfl
  have hmem (a : Word) : u.getMem a = s.getMem a := by fin_cases l <;> rfl
  have hdiv := data_step s hr l
  have hctr' := hp.counters l
  have hsmall : step l < 2 ^ 31 := by fin_cases l <;> decide
  have sext (w : Word) :
      BinOp.eval (.w .add) w 0#64 = (w.truncate 32).signExtend 64 := by
    change (w.truncate 32 + 0#32).signExtend 64 = _
    rw [BitVec.add_zero]
  have hR : u.getReg .x11 = BitVec.ofNat 64 (step l) := by
    have hh : u.getReg .x11 = BinOp.eval (.w .add) (s.getMem (stepAddr l)) 0#64 := by
      fin_cases l <;> rfl
    rw [hh, sext, hdiv, sext32 _ hsmall]
  have hD : u.getReg .x12 = BitVec.ofNat 64 (p.ctr l % step l) := by
    have hh : u.getReg .x12 = BinOp.eval (.w .add) (rv64_remu
        ((s.getWord32 (WireSlots.counterAddr l)).zeroExtend 64) (s.getMem (stepAddr l))) 0#64 := by
      fin_cases l <;> rfl
    rw [hh, sext, hdiv, hctr']
    exact remainder_word _ _ hctr (step_pos l) hsmall
  have hx' : LimbsAt u 0xfff4d0 xs := by intro i; simpa only [MachineState.getWord32, hmem] using hx i
  obtain ⟨t, ht, hret, _, hlimbs, hvalue, hregs, hframe⟩ :=
    SignTailLoop.run u xs 0xfff4d0 (step l) (p.ctr l % step l) hpc hsp hl (by decide)
      (by decide) (hsmall.trans (by decide)) (Nat.mod_lt _ (step_pos l)) hfit hR hD hx'
  rw [hra] at hret
  have hcall : RegsPreserved [.x1, .x10, .x11, .x12] s u := by
    intro r hr
    fin_cases l <;> cases r <;> simp at hr
    all_goals first
      | rfl
      | exact ha.sp.symm
      | exact ha.wordMask.symm
      | exact ha.steps.symm
      | exact ha.layer.symm
      | exact ha.ctrBase.symm
  have hpush : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] u t :=
    hregs.mono (by intro r h; cases r <;> simp_all [SignTailPush.loopClobbers])
  refine ⟨t, hs.trans ht, hret, hlimbs, hvalue,
    hcall.trans hpush (by intro r h; cases r <;> simp_all) (fun _ h => h), ?_⟩
  have he := SignPackRunFrame.limbWordFrame ht hframe
  intro a ha'
  rw [he a ha', hmem]

theorem push_remainder (s : MachineState) (p : Parts) (l : Fin 4) (xs : List (BitVec 32))
    (ha : LoopArgs s l) (hr : RodataAt signImage s) (hp : WireSlots.At s p)
    (hctr : p.ctr l < 2 ^ 32)
    (hx : LimbsAt s 0xfff4d0 xs) (hl : xs.length = 44)
    (hfit : value xs * step l + p.ctr l % step l < base ^ 44) :
    ∃ t, Steps signImage s 372 507 t ∧ t.pc = 0x26f8#64 ∧
      LimbsAt t 0xfff4d0 (push (step l) (p.ctr l % step l) xs).2 ∧
      value (push (step l) (p.ctr l % step l) xs).2 = value xs * step l + p.ctr l % step l := by
  obtain ⟨t, hs, hpc, hlimbs, hvalue, _, _⟩ :=
    push_remainder_framed s p l xs ha hr hp hctr hx hl hfit
  exact ⟨t, hs, hpc, hlimbs, hvalue⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder
