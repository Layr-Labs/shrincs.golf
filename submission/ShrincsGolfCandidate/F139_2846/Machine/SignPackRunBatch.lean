import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatchPrep
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame (limbRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush (AccAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop (LimbsAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (value push base)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private abbrev word := BitVec.ofNat 64

open SignPackRunBatchPrep (setup call path_cert loadExpr addDigit expected call_cert)
export SignPackRunBatchPrep (digit digit_bound read_digit)


def batch (p : Parts) (i : Nat) : Nat :=
  ((digit p (i + 3) * 139 + digit p (i + 2)) * 139 + digit p (i + 1)) * 139 + digit p i

theorem batch_bound (p : Parts) (i : Nat) : batch p i < 373301041 := by
  have h₀ := digit_bound p i
  have h₁ := digit_bound p (i + 1)
  have h₂ := digit_bound p (i + 2)
  have h₃ := digit_bound p (i + 3)
  unfold batch
  omega

def batches (p : Parts) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => batches p n (acc * 373301041 + batch p (4 * n))

theorem le_batches (p : Parts) (n acc : Nat) : acc ≤ batches p n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    exact (by omega : acc ≤ acc * 373301041 + batch p (4 * n)).trans (ih _)

private theorem load_eval (s : MachineState) (p : Parts) (hw : WireSlots.At s p)
    (i : Nat) (hi : i < 173) : (loadExpr i).eval s = word (digit p i) :=
  read_digit s p hw i hi

open private sext32 from ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder in
private theorem add_eval (s : MachineState) (a d : E) (x y : Nat)
    (ha : a.eval s = word x) (hd : d.eval s = word y) (h : x * 139 + y < 2 ^ 31) :
    (addDigit a d).eval s = word (x * 139 + y) := by
  change BinOp.eval (.w .add) (a.eval s * 139#64) (d.eval s) = _
  rw [ha, hd, show (139#64 : Word) = word 139 by rfl, ← BitVec.ofNat_mul]
  change ((word (x * 139)).truncate 32 + (word y).truncate 32).signExtend 64 = _
  have hw (n : Nat) : (word n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, Nat.mod_mod_of_dvd, show 2 ^ 32 ∣ 2 ^ 64 by decide]
  rw [hw, hw, ← BitVec.ofNat_add, ← hw]
  exact sext32 _ h

private theorem expected_eval (s : MachineState) (p : Parts) (i : Fin 43) (hw : WireSlots.At s p) :
    (expected i).eval s = word (batch p (4 * i.val)) := by
  set j := 4 * i.val with hj
  have hi := i.isLt
  have h₀ := digit_bound p j
  have h₁ := digit_bound p (j + 1)
  have h₂ := digit_bound p (j + 2)
  have h₃ := digit_bound p (j + 3)
  unfold expected batch
  dsimp only
  rw [← hj]
  apply add_eval s _ _ _ _ ?_ (load_eval s p hw j (by rw [hj]; omega)) (by omega)
  apply add_eval s _ _ _ _ ?_ (load_eval s p hw (j + 1) (by rw [hj]; omega)) (by omega)
  exact add_eval s _ _ _ _ (load_eval s p hw (j + 3) (by rw [hj]; omega))
    (load_eval s p hw (j + 2) (by rw [hj]; omega)) (by omega)

structure Cursor (s : MachineState) (i : Fin 43) : Prop where
  pc : s.pc = 0x2808#64
  sp : s.getReg .x2 = limbsBase
  radix : s.getReg .x8 = 373301041#64
  salt : s.getReg .x9 = 0x2cc8#64
  smallRadix : s.getReg .x18 = 139#64
  index : s.getReg .x19 = word (4 * i.val + 4)
  digitIndex : s.getReg .x20 = word (4 * i.val + 2)
  scale : s.getReg .x21 = 24#64
  merkleHi : s.getReg .x22 = 0x2450#64
  chainCutoff : s.getReg .x23 = 137#64
  innerCutoff : s.getReg .x24 = 135#64
  merkleCutoff : s.getReg .x25 = 171#64
  merkleInner : s.getReg .x26 = 0x2460#64

shrincs_block next := symRun {} sign_block_2884 0x2884#64 3
shrincs_block enter := pathRun {} signImage 0x2808#64 13 0x27d8#64 SymState.init

private theorem update_index (i : Fin 43) (hi : i.val ≠ 0) :
    BinOp.eval (.w .add) (word (4 * i.val + 2)) (-4#64) = word (4 * (i.val - 1) + 2) := by
  fin_cases i <;> first | rfl | exact absurd rfl hi

private theorem round (s : MachineState) (p : Parts) (i : Fin 43) (acc : Nat)
    (hc : Cursor s i) (hw : WireSlots.At s p) (ha : AccAt s acc)
    (hfit : acc * 373301041 + batch p (4 * i.val) < base ^ 44) :
    ∃ t k c, Steps signImage s k c t ∧ c ≤ 583 ∧
      (if i.val = 0 then t.pc = 0x288c#64 else Cursor t ⟨i.val - 1, by have := i.isLt; omega⟩) ∧
      AccAt t (acc * 373301041 + batch p (4 * i.val)) ∧
      t.getReg .x2 = limbsBase ∧ t.getReg .x9 = 0x2cc8#64 ∧ MemEqOutside limbRange s t := by
  have hin : (setup i).toState s 0x2808#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hc.pc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first
      | rfl
      | exact hc.sp.symm
      | exact hc.radix.symm
      | exact hc.salt.symm
      | exact hc.smallRadix.symm
      | exact hc.index.symm
      | exact hc.digitIndex.symm
      | exact hc.scale.symm
      | exact hc.merkleHi.symm
      | exact hc.chainCutoff.symm
      | exact hc.innerCutoff.symm
      | exact hc.merkleCutoff.symm
      | exact hc.merkleInner.symm
  let u := (call i).toState s
  obtain ⟨hob, hmem, hpc, _, hcyc, he⟩ := call_cert i
  have hs := (pathRun_sound {} signImage sign_pc_tail_push s 60 0x2808#64 _ _
    (path_cert i) (by rw [hob]; simp)).1
  rw [hin] at hs
  have hm : u.mem = s.mem := by
    funext a
    change memEval s (call i).st.mem a = s.mem a
    rw [hmem]
    rfl
  have hau : AccAt u acc := by
    obtain ⟨xs, hl, hh, hv⟩ := ha.exists_limbs
    exact ⟨xs, hl, fun a => by simpa only [MachineState.getWord32, MachineState.getMem, hm] using hh a, hv⟩
  have hd : u.getReg .x12 = word (batch p (4 * i.val)) := by
    rw [show u.getReg .x12 = ((call i).st.regs.get .x12).eval s by rfl, he]
    exact expected_eval s p i hw
  have hp : u.pc = sign_pc_tail_push := by
    change (call i).pc.eval s = _
    rw [hpc]
    rfl
  have h10 : u.getReg .x10 = limbsBase := by fin_cases i <;> rfl
  have h11 : u.getReg .x11 = 373301041#64 := by fin_cases i <;> rfl
  have h1 : u.getReg .x1 = 0x2884#64 := by fin_cases i <;> rfl
  obtain ⟨v, hstep, hpv, hav, hregs, hf⟩ :=
    SignPackRunPush.run u acc 373301041 _ 0x2884#64 hp hau h10 h11 hd h1
      (by decide) (by decide) (batch_bound p _) hfit
  let t := next.res.toState v
  have hnext : Steps signImage v 2 2 t :=
    symRun_sound next codeAt_sign_block_2884 v hpv trivial
  have htMem : t.mem = v.mem := rfl
  have h19 : v.getReg .x19 = word (4 * i.val) :=
    (hregs .x19 (by decide)).trans (by fin_cases i <;> rfl)
  have h20 : v.getReg .x20 = word (4 * i.val + 2) :=
    (hregs .x20 (by decide)).trans (by fin_cases i <;> rfl)
  have hsp : t.getReg .x2 = limbsBase :=
    (hregs .x2 (by decide)).trans (by fin_cases i <;> rfl)
  have h9 : t.getReg .x9 = 0x2cc8#64 :=
    (hregs .x9 (by decide)).trans (by fin_cases i <;> rfl)
  have htPC : t.pc = (if i.val = 0 then 0x288c#64 else 0x2808#64) := by
    change (if v.getReg .x19 != 0#64 then 0x2808#64 else 0x288c#64) = _
    rw [h19]
    fin_cases i <;> rfl
  refine ⟨t, _, _, (hs.trans hstep).trans hnext, by omega, ?_, ?_, hsp, h9, ?_⟩
  · split
    · rename_i h
      simpa only [h, if_true] using htPC
    · rename_i h
      have iPos : 0 < i.val := by omega
      refine ⟨by simpa only [h, if_false] using htPC, hsp, ?_, h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hregs .x8 (by decide)).trans (by fin_cases i <;> rfl)
      · exact (hregs .x18 (by decide)).trans (by fin_cases i <;> rfl)
      · change t.getReg .x19 = word (4 * (i.val - 1) + 4)
        rw [show t.getReg .x19 = v.getReg .x19 by rfl, h19]
        congr 1
        omega
      · change BinOp.eval (.w .add) (v.getReg .x20) (-4#64) = word (4 * (i.val - 1) + 2)
        rw [h20, update_index i h]
      · exact (hregs .x21 (by decide)).trans (by fin_cases i <;> rfl)
      · exact (hregs .x22 (by decide)).trans (by fin_cases i <;> rfl)
      · exact (hregs .x23 (by decide)).trans (by fin_cases i <;> rfl)
      · exact (hregs .x24 (by decide)).trans (by fin_cases i <;> rfl)
      · exact (hregs .x25 (by decide)).trans (by fin_cases i <;> rfl)
      · exact (hregs .x26 (by decide)).trans (by fin_cases i <;> rfl)
  · obtain ⟨xs, hl, hh, hv⟩ := hav.exists_limbs
    exact ⟨xs, hl, fun a => by simpa only [MachineState.getWord32, MachineState.getMem, htMem] using hh a, hv⟩
  · intro a ha'
    simpa only [MachineState.getMem, htMem, hm] using hf a ha'

private theorem batchLoop (s : MachineState) (p : Parts) (n acc : Nat) (hn : n ≤ 43)
    (hc : if n = 0 then s.pc = 0x288c#64 else Cursor s ⟨n - 1, by omega⟩)
    (hsp : s.getReg .x2 = limbsBase) (h9 : s.getReg .x9 = 0x2cc8#64)
    (hw : WireSlots.At s p) (ha : AccAt s acc) (hfit : batches p n acc < base ^ 44) :
    ∃ t k c, Steps signImage s k c t ∧ c ≤ 583 * n ∧
      t.pc = 0x288c#64 ∧ t.getReg .x2 = limbsBase ∧ t.getReg .x9 = 0x2cc8#64 ∧
      AccAt t (batches p n acc) ∧ MemEqOutside limbRange s t := by
  induction n generalizing s acc with
  | zero =>
    exact ⟨s, 0, 0, Steps.refl s, by decide, by simpa using hc, hsp, h9, ha, MemEqOutside.refl _ s⟩
  | succ n ih =>
    let i : Fin 43 := ⟨n, by omega⟩
    have hu : Cursor s i := by simpa only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using hc
    rw [batches] at hfit ⊢
    obtain ⟨u, k, c, hs, hb, hcu, hau, hus, h9, hfu⟩ :=
      round s p i acc hu hw ha ((le_batches p n _).trans_lt hfit)
    have hwu : WireSlots.At u p := hw.of_frame hfu (by simp [limbRange])
    obtain ⟨t, k', c', ht, hb', hpc, htsp, ht9, hat, hft⟩ :=
      ih u _ (by omega) hcu hus h9 hwu hau hfit
    exact ⟨t, _, _, hs.trans ht, by omega, hpc, htsp, ht9, hat, hfu.trans hft⟩

/-- Pack the 172 non-salt base-139 digits in descending batches of four. -/
theorem run (s : MachineState) (p : Parts) (acc : Nat)
    (hp : s.pc = 0x27d8#64) (hsp : s.getReg .x2 = limbsBase) (h9 : s.getReg .x9 = 0x2cc8#64)
    (h18 : s.getReg .x18 = 139#64) (hw : WireSlots.At s p) (ha : AccAt s acc)
    (hfit : batches p 43 acc < base ^ 44) :
    ∃ t k c, Steps signImage s k c t ∧ c ≤ 25081 ∧ t.pc = 0x288c#64 ∧
      t.getReg .x2 = limbsBase ∧ t.getReg .x9 = 0x2cc8#64 ∧
      AccAt t (batches p 43 acc) ∧ MemEqOutside limbRange s t := by
  let u := enter.res.toState s
  have hs := (pathRun_sound {} signImage 0x2808#64 s 13 0x27d8#64 _ _
    enter (by simp [enter.res])).1
  rw [← hp, SymState.init_toState] at hs
  have hc : Cursor u 42 := ⟨rfl, hsp, rfl, h9, h18, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hw' : WireSlots.At u p := hw.of_mem (fun _ _ _ => rfl)
  have hacc : AccAt u acc := by
    obtain ⟨xs, hl, hh, hv⟩ := ha.exists_limbs
    exact ⟨xs, hl, fun i => hh i, hv⟩
  obtain ⟨t, k, c, ht, hb, hpc, hs', h9', ha', hf⟩ :=
    batchLoop u p 43 acc (by decide) hc hsp h9 hw' hacc hfit
  have hcost : enter.res.cycles = 12 := rfl
  exact ⟨t, _, _, hs.trans ht, by omega, hpc, hs', h9', ha', hf⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatch
