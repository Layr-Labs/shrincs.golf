import ShrincsGolfCandidate.Match.Machine.RodecV
import ShrincsGolfCandidate.Match.Machine.SgGen

/-!
# Rows 0 to 2 of the verifier's slot table

After the table decoder, `CODE_vf_sbrot` writes rows 0 to 2 of the slot table `RO_SB` (table words 160 to 177, at `0xffff70`) from
row 3, which stands raw at the end of the data. Everything it reads is the end of the data of the image, so its run is one checked
symbolic path (`pathRun`) over constant memory, like the generator of the sign tables (`SgGen`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.RodecV

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.SgGen (pathRun_reloc_from memEval_agree lookC)

set_option maxRecDepth 100000

/-- The end of the data as symbolic memory. -/
def rMem : SymMem := (List.range 18).map fun j => (⟨none, BitVec.ofNat 64 (0xffff70 + 8 * j)⟩, E.c (tDw j))

/-- The state at the entry of the routine: `t3` is `0xffff70`, as the decoder leaves it. -/
def ρ0 : SymState := ⟨RegFile.init.set .x28 (.c (BitVec.ofNat 64 0xffff70)), rMem, []⟩

shrincs_block rotRun := pathRun {} ⟨CODE_vf_sbrot, []⟩ (0x1000#64 + BitVec.ofNat 64 (4 * 19)) 1000 0x1000#64 ρ0

/-- An entry of the result: a constant word at a constant address at or above `0xffff70`. -/
def hiOK : Addr × E → Bool
  | (⟨none, off⟩, .c _) => decide (0xffff70 ≤ off.toNat)
  | _ => false

theorem memEval_lookC_hi (s : MachineState) :
    ∀ ws : SymMem, ws.all hiOK = true → ∀ a, memEval s ws a = (lookC ws a).getD (s.getMem a)
  | [], _, _ => rfl
  | (k, v) :: ws, h, a => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases k with ⟨_ | b, off⟩
    · cases v with
      | c v =>
        by_cases he : a = off
        · rw [memEval_cons, if_pos (show a = Addr.eval s ⟨none, off⟩ from he)]
          show v = (if a = off then some v else lookC ws a).getD (s.getMem a)
          rw [if_pos he]; rfl
        · rw [memEval_cons, if_neg (show ¬ a = Addr.eval s ⟨none, off⟩ from he)]
          show _ = (if a = off then some v else lookC ws a).getD (s.getMem a)
          rw [if_neg he]; exact memEval_lookC_hi s ws h2 a
      | _ => simp [hiOK] at h1
    · simp [hiOK] at h1

theorem memEval_below (s : MachineState) :
    ∀ ws : SymMem, ws.all hiOK = true → ∀ a : Word, a.toNat < 0xffff70 → memEval s ws a = s.getMem a
  | [], _, _, _ => rfl
  | (k, v) :: ws, h, a, ha => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases k with ⟨_ | b, off⟩
    · cases v with
      | c v =>
        have hne : ¬ a = Addr.eval s ⟨none, off⟩ := by
          intro he
          have e : Addr.eval s ⟨none, off⟩ = off := rfl
          rw [e] at he; subst he
          simp only [hiOK, decide_eq_true_eq] at h1; omega
        rw [memEval_cons, if_neg hne]; exact memEval_below s ws h2 a ha
      | _ => simp [hiOK] at h1
    · simp [hiOK] at h1

theorem rot_ok : rotRun.res.st.mem.all hiOK = true := by decide +kernel

theorem rot_tab : ∀ j < 18, lookC rotRun.res.st.mem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = some (roWords.getD (160 + j) 0) := by
  decide +kernel

theorem rot_indep : allPcIndep CODE_vf_sbrot = true := by decide +kernel

/-- The routine (`786` steps): rows 0 to 2 of the slot table from row 3; memory below `0xffff70` is as it was, and only `t0` to `t6`
and `a5` are written. -/
theorem rot_run (s : MachineState) (hpc : s.pc = VF_PC_sbrot) (h28 : s.getReg .x28 = BitVec.ofNat 64 0xffff70)
    (hraw : ∀ j < 18, s.getMem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = tDw j) :
    ∃ t, Steps verifyImage s 786 786 t ∧ t.pc = VF_PC_rodec_tail ∧
      (∀ j < 18, t.getMem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = roWords.getD (160 + j) 0) ∧
      (∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x7, .x15, .x29, .x30, .x31] s t := by
  have hσ : ρ0.toState s VF_PC_sbrot = s := by
    apply MachineState.ext' <;> try rfl
    · funext r
      cases r <;> first | rfl | exact h28.symm
    · funext a
      refine memEval_agree s rMem (fun p hp => ?_) a
      simp only [rMem, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact (hraw j hj).symm
    · exact hpc.symm
  have h := pathRun_reloc_from rotRun rot_indep codeAt_VF_sbrot s hpc hσ (by simp [Result.obligs, rotRun.res, Oblig.all])
  refine ⟨_, h, ?_, fun j hj => ?_, fun a ha => ?_, fun r hr => ?_⟩
  · rw [SymState.toState_pc]; rfl
  · rw [SymState.toState_getMem, memEval_lookC_hi s _ rot_ok, rot_tab j hj]; rfl
  · rw [SymState.toState_getMem]
    exact memEval_below s _ rot_ok a ha
  · rw [SymState.toState_getReg]
    revert hr; cases r <;> intro hr <;> first | rfl | exact h28.symm | (exact absurd (by simp) hr)

/-! ### The decoder in the image -/

/-- The decoder as the program runs it, with the slot-table routine and the instructions after it. -/
theorem vf_run (s : MachineState) (hpc : s.pc = VF_PC_rodec) (hsp : s.getReg .x2 = 0xfffe30#64) (hleb : LebAt s)
    (hraw : ∀ j < 18, s.getMem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = tDw j) :
    ∃ t, Steps verifyImage s 4029 4029 t ∧ t.pc = VF_PC_unpack_sig ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffa70 ∧
      (∀ k < 178, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s.getMem a) ∧
      (∀ r, r ∉ [Reg.x2, .x4, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31] → t.getReg r = s.getReg r) ∧
      t.getReg .x4 = 0x1000#64 := by
  obtain ⟨t, h1, hp, h2, hw, hm, hr, h28⟩ := rd_run codeAt_VF_rodec s hpc hsp hleb
  obtain ⟨u, h3, hup, hw', hm', hr'⟩ := rot_run t (hp.trans (by decide)) h28
    (fun j hj => (hm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hraw j hj))
  have h4 := symRun_sound tailSym codeAt_VF_rodec_tail u hup trivial
  have mT : ∀ a, (tailSym.res.toState u).getMem a = u.getMem a := fun _ => rfl
  refine ⟨_, Steps.of_eq ((h1.trans h3).trans h4) (by simp [tailSym.res]) (by simp [tailSym.res]), rfl,
    (by simp only [Result.toState_getReg, tailSym.res, RegFile.get, E.eval]; rw [hr' .x2 (by decide), h2]), fun k hk => ?_,
    fun a ha => (mT a).trans ((hm' a (by omega)).trans (hm a (.inl ha))), fun r hr'' => ?_, rfl⟩
  · rw [mT]
    by_cases hk' : k < 160
    · rw [hm' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hw k hk'
    · obtain ⟨j, rfl⟩ : ∃ j, k = 160 + j := ⟨k - 160, by omega⟩
      rw [show 0xfffa70 + 8 * (160 + j) = 0xffff70 + 8 * j by omega]; exact hw' j (by omega)
  · have e : (tailSym.res.toState u).getReg r = u.getReg r := by
      revert hr''; cases r <;> intro hr'' <;> first | rfl | (exact absurd (by simp) hr'')
    rw [e, hr' r (fun h => hr'' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))]
    exact hr r (fun h => hr'' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))

end ShrincsGolfCandidate.S2769.Machine.RodecV
