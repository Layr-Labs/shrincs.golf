import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SrTopMain

/-!
# Retryable search dispatch

A successful offer is checked for twins before picking the selected heap.
The joint flag sends both exhaustion and twin failure to the same return.
The unflagged tree 3 still has its batch path.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- A nonempty queue found from an empty queue consumed at least one read.
This suffices for the round fuel, even when a child stops early. -/
theorem fill_advance {β : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} :
    ∀ (f : Nat) (h : HalfP), PathInv (fun y : Bool × HalfP =>
      h.s ≤ y.2.s ∧ (h.q = [] → y.2.q ≠ [] → h.s < y.2.s)) (fillP β nl nr f h)
  | 0, h => ⟨le_rfl, fun e ne => absurd e ne⟩
  | f + 1, h => by
    rw [fillP]
    split_ifs
    · exact ⟨le_rfl, fun e ne => absurd e ne⟩
    all_goals
      refine PathInv.bind (path_triv _) fun y _ => ?_
      obtain ⟨ok, st⟩ := y
      dsimp only
      split
      · refine PathInv.mono (fill_advance f _) fun y hy => ?_
        have h1 := hy.1
        dsimp only at h1
        exact ⟨by omega, fun _ _ => by omega⟩
      · exact ⟨le_rfl, fun e ne => absurd e ne⟩

/-! ### The far jumps and `u_stop` -/

abbrev fP (i : Nat) : Word := NAT_PC_ms_far + BitVec.ofNat 64 (4 * i)
abbrev usP (i : Nat) : Word := NAT_PC_u_stop + BitVec.ofNat 64 (4 * i)
abbrev usC (i n : Nat) : List (BitVec 32) := (NAT_CODE_u_stop.drop i).take n

shrincs_block f0 := symRun {} ((NAT_CODE_ms_far.drop 0).take 1) (fP 0) 60
shrincs_block f1 := symRun {} [natFar1] (fP 1) 60
shrincs_block f2 := symRun {} ((NAT_CODE_ms_far.drop 2).take 1) (fP 2) 60
shrincs_block sC := symRun {} (usC 7 2) (usP 7) 60
shrincs_block sD := symRun {} (usC 9 5) (usP 9) 60
shrincs_block sE := symRun {} (usC 14 1) (usP 14) 60
/-- Jump to the partner loop or to the clean selection path. -/
theorem far_run (i : Nat) (hi : i = 0 ∨ i = 2) (s : MachineState) (hpc : s.pc = ad (NAT_PC_ms_search - 80#64) i) :
    ∃ t, Steps emuSignImage s 1 1 t ∧ t.pc = (if i = 0 then NAT_PC_u1_offers else usP 9) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ i < 3, ad (NAT_PC_ms_search - 80#64) i = fP i := by decide
  rw [e i (by omega)] at hpc
  rcases hi with rfl | rfl
  · exact ⟨_, symRun_sound f0 (CodeAt.sub codeAt_NAT_ms_far 0 1 (by decide)) s hpc (by simp [Result.obligs, f0.res, Oblig.all]), by simp only [Result.toState_pc, f0.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_sound f2 (CodeAt.sub codeAt_NAT_ms_far 2 1 (by decide)) s hpc (by simp [Result.obligs, f2.res, Oblig.all]), by simp only [Result.toState_pc, f2.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
theorem stop_jump (s : MachineState) (hpc : s.pc = ad (NAT_PC_ms_search - 80#64) 1) :
    ∃ t, Steps emuSignImage s 1 1 t ∧ t.pc = ufP ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt emuSignImage (fP 1) [natFar1] := codeAt_natFar1
  exact ⟨_, symRun_sound f1 hc s hpc (by simp [Result.obligs, f1.res, Oblig.all]),
    by simp only [Result.toState_pc, f1.res, E.eval] <;> decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩

/-- `u_clean`. -/
theorem clean_run (s : MachineState) (hpc : s.pc = usP 9) (state : ub s 144 = 1#64) :
    ∃ t, t.pc = ad NAT_PC_ms_search 83 ∧ Steps emuSignImage s 6 6 t ∧
    RegsPreserved [.x5, .x6, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have q1 : Steps emuSignImage s 5 5 _ := symRun_sound sD (CodeAt.sub codeAt_NAT_u_stop 9 5 (by decide)) s hpc (by simp [Result.obligs, sD.res, Oblig.all])
  have p1 : (sD.res.toState s).pc = if ub s 144 = 2#64 then usP 15 else usP 14 := by
    simp only [Result.toState_pc, sD.res, E.eval, CmpOp.eval, beq_iff_eq]
    change (if ub s 144 = 2#64 then _ else _) = _
    exact congrArg₂ (ite _) (by decide) (by decide)
  have r1 : RegsPreserved [.x5, .x6, .x27] s (sD.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (sD.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize sD.res.toState s = u at *
  rw [if_neg (by rw [state]; decide)] at p1
  refine ⟨_, ?_, q1.trans (symRun_sound sE (CodeAt.sub codeAt_NAT_u_stop 14 1 (by decide)) u p1
    (by simp [Result.obligs, sE.res, Oblig.all])),
    r1.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
  simp only [Result.toState_pc, sE.res, E.eval] <;> decide

/-- `u_fail`. -/
theorem fail_run (s : MachineState) (hpc : s.pc = ufP) : ∃ t, t.pc = ad NAT_PC_ms_search 346 ∧ t.getReg .x10 = 0#64 ∧ Steps emuSignImage s 2 2 t ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, by simp only [Result.toState_pc, sC.res, E.eval] <;> decide, rfl, symRun_sound sC (CodeAt.sub codeAt_NAT_u_stop 7 2 (by decide)) s hpc (by simp [Result.obligs, sC.res, Oblig.all]),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### From `ms_search` to the next part of it -/

abbrev mvCl : List Reg := [.x5, .x6, .x9, .x10, .x27]

/-- A short way: only the state word of the block changes. -/
structure Mv (p : Nat) (s t : MachineState) : Prop where
  run : ∃ k ≤ 16, Steps emuSignImage s k k t
  pc : t.pc = ad NAT_PC_ms_search p
  regs : RegsPreserved mvCl s t
  mem : MemEqOutside [(UB + 144, UB + 152)] s t

variable {T : Tab} {U : Up}

/-- What the detours need: the table's address in the frame, and the flag. -/
structure Flg (T : Tab) (s : MachineState) : Prop where
  env : Env T s
  tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb
  fl : T.w 0 3 = 1#64

theorem Flg.four {s : MachineState} (f : Flg T s) (hT : TabOK T) : Ok (s.getReg .x2 + 104#64) ∧ s.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 T.tb ∧ Ok (BitVec.ofNat 64 T.tb + 24#64) ∧
    ¬ s.getMem (BitVec.ofNat 64 T.tb + 24#64) = 0#64 := by
  have hF := hT.F
  have ht := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htl := hT.tbLo
  have e : s.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [f.env.sp]; exact ad8 _ _
  have e' : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  rw [e, e']
  exact ⟨ok (by omega) (by omega), f.tb, ok (by omega) (by omega), by rw [flagM f.env, f.fl]; decide⟩

/-- The flagged path fails in seven ordinary instructions and makes no queries. -/
theorem mvStop (hT : TabOK T) {s : MachineState} (f : Flg T s) (hpc : s.pc = ad NAT_PC_ms_search 116) :
    ∃ t, Mv 346 s t ∧ t.getReg .x10 = 0#64 ∧ Steps emuSignImage s 7 7 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨o1, o2, o3, o4⟩ := f.four hT
  obtain ⟨s1, q1, e9, m1⟩ := goS (Or.inr srAtU) s hpc o1 (by rw [o2]; exact o3)
  rw [o2, if_neg o4] at q1
  obtain ⟨s2, q2, p2, r2, m2⟩ := stop_jump s1 q1.pc
  obtain ⟨s3, p3, e3, q3, r3, m3⟩ := fail_run s2 p2
  have R : RegsPreserved mvCl s s3 := fun r hr => (r3 r fun h => hr (by revert h; cases r <;> decide)).trans ((r2 r).trans (q1.regs r fun h => hr (by revert h; cases r <;> decide)))
  have run : Steps emuSignImage s 7 7 s3 := (q1.run.toSteps.trans q2).trans q3
  have mem := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  exact ⟨s3, ⟨⟨7, by decide, run⟩, p3, R, fun a _ => mem a⟩, e3, run, mem⟩

/-- Word 82: no twin. -/
theorem mvClean (hT : TabOK T) {s : MachineState} (f : Flg T s) (hpc : s.pc = ad NAT_PC_ms_search 82) :
    ub s 144 = 1#64 → ∃ t, Mv 83 s t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb := by
  intro state
  obtain ⟨o1, o2, o3, o4⟩ := f.four hT
  obtain ⟨s1, q1, e9, m1⟩ := goP (Or.inr srAtU) s hpc o1 (by rw [o2]; exact o3)
  rw [o2, if_neg o4] at q1
  rw [o2] at e9
  obtain ⟨s2, q2, p2, r2, m2⟩ := far_run 2 (by decide) s1 q1.pc
  have e : ub s2 144 = 1#64 := (m2 _).trans ((m1 _).trans state)
  obtain ⟨s3, p3, q3, r3, m3⟩ := clean_run s2 p2 e
  have R : RegsPreserved mvCl s s3 := fun r hr => (r3 r fun h => hr (by revert h; cases r <;> decide)).trans ((r2 r).trans (q1.regs r fun h => hr (by revert h; cases r <;> decide)))
  have e9' := (r3 _ (by decide)).trans ((r2 _).trans e9)
  exact ⟨s3, ⟨⟨11, by decide, (q1.run.toSteps.trans q2).trans q3⟩, p3, R,
    fun a _ => (m3 a).trans ((m2 a).trans (m1 a))⟩, e9'⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
