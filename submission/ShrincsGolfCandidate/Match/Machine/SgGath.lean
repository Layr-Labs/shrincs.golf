import ShrincsGolfCandidate.Match.Machine.RodecS
import ShrincsGolfCandidate.Match.Machine.SgGen

/-!
# The signer's slot table, gathered from the search tables

After the table decoder, `CODE_sg_gath` writes the slot table `RO_SB` (table words 160 to 177, at `0xffff70`): each of its 20 segments is a
`0`, then the field `w5 - 3` of the rows below a start row of a search table (`mBit + 3` there), while that is below 16. The start rows
are the last 20 bytes of the data. Everything it reads is in the search tables (already written by `SgGen`) or the end of the data, so its
run is one checked symbolic path (`pathRun`) over constant memory, like the generator.
-/

namespace ShrincsGolfCandidate.S2769.Machine.RodecS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.SgGen (pathRun_reloc_from memEval_agree lookC)

set_option maxRecDepth 100000

/-- The fields `w5` of the 70 rows of the search tables, as symbolic memory. -/
def msMem : SymMem := (List.range 70).map fun r => (⟨none, BitVec.ofNat 64 (RO_MS + 8 * (8 * r + 5))⟩, E.c (msWords.getD (8 * r + 5) 0))

/-- The end of the data, as symbolic memory. -/
def endMem : SymMem := (List.range 18).map fun j => (⟨none, BitVec.ofNat 64 (0xffff70 + 8 * j)⟩, E.c (tDw j))

/-- The state at the entry of the routine: `sp = RO_MS` and `t3 = 0xffff70`, as the decoder leaves them. -/
def γ0 : SymState := ⟨(RegFile.init.set .x2 (.c (BitVec.ofNat 64 RO_MS))).set .x28 (.c (BitVec.ofNat 64 0xffff70)), endMem ++ msMem, []⟩

shrincs_block gathRun := pathRun {} ⟨CODE_sg_gath, []⟩ (0x1000#64 + BitVec.ofNat 64 (4 * 15)) 2000 0x1000#64 γ0

/-- An entry of the result: a constant word at a constant address, at or above `0xffff70` or one of the `w5` fields as it was. -/
def gOK : Addr × E → Bool
  | (⟨none, off⟩, .c v) => decide (0xffff70 ≤ off.toNat) ||
      (List.range 70).any fun r => decide (off = BitVec.ofNat 64 (RO_MS + 8 * (8 * r + 5))) && decide (v = msWords.getD (8 * r + 5) 0)
  | _ => false

theorem memEval_lookC_g (s : MachineState) :
    ∀ ws : SymMem, ws.all gOK = true → ∀ a, memEval s ws a = (lookC ws a).getD (s.getMem a)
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
          rw [if_neg he]; exact memEval_lookC_g s ws h2 a
      | _ => simp [gOK] at h1
    · simp [gOK] at h1

theorem memEval_below_g (s : MachineState)
    (hms : ∀ r < 70, s.getMem (BitVec.ofNat 64 (RO_MS + 8 * (8 * r + 5))) = msWords.getD (8 * r + 5) 0) :
    ∀ ws : SymMem, ws.all gOK = true → ∀ a : Word, a.toNat < 0xffff70 → memEval s ws a = s.getMem a
  | [], _, _, _ => rfl
  | (k, v) :: ws, h, a, ha => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases k with ⟨_ | b, off⟩
    · cases v with
      | c v =>
        by_cases he : a = off
        · rw [memEval_cons, if_pos (show a = Addr.eval s ⟨none, off⟩ from he)]
          show v = _
          subst he
          simp only [gOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h1
          rcases h1 with h1 | ⟨r, hr, hoff, hv⟩
          · omega
          · rw [hv, hoff, hms r hr]
        · rw [memEval_cons, if_neg (show ¬ a = Addr.eval s ⟨none, off⟩ from he)]; exact memEval_below_g s hms ws h2 a ha
      | _ => simp [gOK] at h1
    · simp [gOK] at h1

theorem gath_ok : gathRun.res.st.mem.all gOK = true := by decide +kernel

theorem gath_tab : ∀ j < 18, lookC gathRun.res.st.mem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = some (roWords.getD (160 + j) 0) := by
  decide +kernel

theorem gath_indep : allPcIndep CODE_sg_gath = true := by decide +kernel

/-- `lui a5, 0x1000` and the routine (`987` steps): the slot table at `0xffff70`; memory below it is as it was; only `t0`, `t1`, `t3`,
`t4`, `t6` and `a5` are written, and `a5 = 2 ^ 24`. -/
theorem gath_run (s : MachineState) (hpc : s.pc = SG_PC_sg_gath) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_MS)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 0xffff70)
    (hms : ∀ r < 70, s.getMem (BitVec.ofNat 64 (RO_MS + 8 * (8 * r + 5))) = msWords.getD (8 * r + 5) 0)
    (hraw : ∀ j < 18, s.getMem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = tDw j) :
    ∃ t, Steps signImage s 987 987 t ∧ t.pc = SG_PC_rodec_tail ∧
      (∀ j < 18, t.getMem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = roWords.getD (160 + j) 0) ∧
      (∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x15, .x28, .x29, .x31] s t ∧ t.getReg .x15 = 0x1000000#64 := by
  have hσ : γ0.toState s SG_PC_sg_gath = s := by
    apply MachineState.ext' <;> try rfl
    · funext r
      cases r <;> first | rfl | exact h2.symm | exact h28.symm
    · funext a
      refine memEval_agree s (endMem ++ msMem) (fun p hp => ?_) a
      simp only [endMem, msMem, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩ | ⟨r, hr, rfl⟩
      · exact (hraw j hj).symm
      · exact (hms r hr).symm
    · exact hpc.symm
  have h := pathRun_reloc_from gathRun gath_indep codeAt_SG_sg_gath s hpc hσ (by simp [Result.obligs, gathRun.res, Oblig.all])
  refine ⟨_, h, ?_, fun j hj => ?_, fun a ha => ?_, fun r hr => ?_, ?_⟩
  · rw [SymState.toState_pc]; rfl
  · rw [SymState.toState_getMem, memEval_lookC_g s _ gath_ok, gath_tab j hj]; rfl
  · rw [SymState.toState_getMem]
    exact memEval_below_g s hms _ gath_ok a ha
  · rw [SymState.toState_getReg]
    revert hr; cases r <;> intro hr <;> first | rfl | exact h2.symm | exact h28.symm | (exact absurd (by simp) hr)
  · rw [SymState.toState_getReg]; rfl

/-! ### The decoder in the sign image -/

-- The tail: `lui tp, 1` (the base register of sign, kept by every routine) and the jump back.
shrincs_block tailSym := symRun {} CODE_rodec_sg_tail SG_PC_rodec_tail 10

/-- The decoder as the program runs it, with the gather of the slot table and the instructions after it. -/
theorem sg_run (s : MachineState) (hpc : s.pc = SG_PC_rodec) (hsp : s.getReg .x2 = 0xfffddc#64) (ht1 : s.getReg .x6 = 0xfffa70#64)
    (hleb : LebAt s) (hms : ∀ i < 560, s.getMem (BitVec.ofNat 64 (RO_MS + 8 * i)) = msWords.getD i 0)
    (hraw : ∀ j < 18, s.getMem (BitVec.ofNat 64 (0xffff70 + 8 * j)) = tDw j) :
    ∃ t, Steps signImage s 4230 4230 t ∧ t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xffe8f0 ∧
      t.getReg .x15 = 0x1000000#64 ∧
      (∀ k < 178, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s.getMem a) ∧
      (∀ r, r ∉ [Reg.x2, .x4, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31] → t.getReg r = s.getReg r) ∧
      t.getReg .x4 = 0x1000#64 := by
  have hM : RO_MS = 0xffe8f0 := rfl
  obtain ⟨t, h1, hp, h2, hw, hm, hr, h28⟩ := rd_run codeAt_SG_rodec s hpc hsp ht1 hleb
  obtain ⟨u, h3, hup, hw', hm', hr', h15⟩ := gath_run t (hp.trans (by decide)) h2 h28
    (fun r hr => (hm _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hms _ (by omega)))
    (fun j hj => (hm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hraw j hj))
  have h4 := symRun_sound tailSym codeAt_SG_rodec_tail u hup trivial
  have mT : ∀ a, (tailSym.res.toState u).getMem a = u.getMem a := fun _ => rfl
  have eT : ∀ r, r ≠ .x4 → (tailSym.res.toState u).getReg r = u.getReg r := by
    intro r hr''; revert hr''; cases r <;> intro hr'' <;> first | rfl | exact absurd rfl hr''
  refine ⟨_, Steps.of_eq ((h1.trans h3).trans h4) (by simp [tailSym.res]) (by simp [tailSym.res]), rfl,
    (eT .x2 (by decide)).trans ((hr' .x2 (by decide)).trans h2), (eT .x15 (by decide)).trans h15, fun k hk => ?_,
    fun a ha => (mT a).trans ((hm' a (by omega)).trans (hm a (.inl ha))), fun r hr'' => ?_, rfl⟩
  · rw [mT]
    by_cases hk' : k < 160
    · rw [hm' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hw k hk'
    · obtain ⟨j, rfl⟩ : ∃ j, k = 160 + j := ⟨k - 160, by omega⟩
      rw [show 0xfffa70 + 8 * (160 + j) = 0xffff70 + 8 * j by omega]; exact hw' j (by omega)
  · have hne : ∀ x, x ∈ [Reg.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31] ∨ x ∈ [Reg.x5, .x6, .x15, .x28, .x29, .x31] ∨ x = .x4 →
        x ∈ [Reg.x2, .x4, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31] := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    rw [eT r (fun h => hr'' (hne r (.inr (.inr h)))), hr' r (fun h => hr'' (hne r (.inr (.inl h))))]
    exact hr r (fun h => hr'' (hne r (.inl h)))

end ShrincsGolfCandidate.S2769.Machine.RodecS
