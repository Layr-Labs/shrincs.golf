import ShrincsGolfCandidate.S2795.PairSmall
import ShrincsGolfCandidate.Match.CodeWBase
/-! # Weighted middle code: pairs at loads 0 and 1 (`CodeWSmall.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairSmall.lean` -/
section
/-! Loads 0 and 1: one signature covers only its own path, so there are no pairs of different covered paths. -/
namespace ShrincsGolfCandidate.CodeW.PairSmall
open Finset

theorem rL {r : ℕ} (hr : r < 14) : roundL r = 3 ∨ roundL r = 4 := by unfold roundL; split_ifs <;> simp

theorem one_owner {U : ℕ} {S : Set Choice} (hS : S.Subsingleton) {t : Choice} {r : ℕ} (hr : r < 14) (c : coveredAt U S (opened U S) t r) :
    ∃ h ∈ S, owner U h r = owner U t r := by
  have hl : t.leaf r < 2 ^ roundL r := by unfold Choice.leaf; rw [dif_pos (by omega)]; exact (t.lf ⟨r, by omega⟩).isLt
  rcases c 0 (by rcases rL hr with e | e <;> omega) with ⟨h, hh, e, -⟩ | a
  · exact ⟨h, hh, e⟩
  exfalso
  unfold agr child at a
  revert a hl
  generalize t.leaf r = l
  generalize owner U t r = o
  intro hl a
  rcases rL hr with e | e <;> rw [e] at a hl <;> norm_num at a hl
  · obtain ⟨h, hh, e1⟩ := a (if l < 4 then 4 else 0) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    obtain ⟨h', hh', e2⟩ := a (if l < 4 then 5 else 1) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    rw [hS hh' hh, e1] at e2
    split_ifs at e2 <;> omega
  · obtain ⟨h, hh, e1⟩ := a (if l < 8 then 8 else 0) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    obtain ⟨h', hh', e2⟩ := a (if l < 8 then 9 else 1) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    rw [hS hh' hh, e1] at e2
    split_ifs at e2 <;> omega

/-- A path covered by at most one signature is the path of that signature. -/
theorem one_path {U : ℕ} {S : Set Choice} (hS : S.Subsingleton) {t : Choice} (c : coveredD U S t) :
    ∃ h ∈ S, owner U h 0 = owner U t 0 ∧ ∀ r : Fin 15, r.val < 14 → h.lf r = t.lf r := by
  obtain ⟨h, hh, e0⟩ := one_owner hS (by norm_num) (c.1 0 (by norm_num)).1
  have e : ∀ r ≤ 14, owner U h r = owner U t r := fun r hr => by
    rcases Nat.eq_or_lt_of_le hr with rfl | hr
    · obtain ⟨h', hh', e, -⟩ := c.2 0 (by norm_num)
      rwa [hS hh hh']
    · obtain ⟨h', hh', e⟩ := one_owner hS hr (c.1 r hr).1
      rwa [hS hh hh']
  refine ⟨h, hh, e0, fun r hr => ?_⟩
  have e1 := e (r + 1) (by omega)
  rw [owner, owner, dif_pos r.isLt, dif_pos r.isLt, e r (by omega)] at e1
  unfold child at e1
  have a := (h.lf r).isLt
  have b := (t.lf r).isLt
  refine Fin.ext ?_
  change (h.lf r).val = (t.lf r).val
  change (_ * _ + (h.lf r).val) % 512 = (_ * _ + (t.lf r).val) % 512 at e1
  generalize (h.lf r).val = x at *
  generalize (t.lf r).val = y at *
  rcases rL hr with e | e <;> rw [e] at e1 a b <;> norm_num at e1 a b <;> omega

section
attribute [local instance 10] Classical.propDecidable
/-- **The pair table at loads 0 and 1.** -/
theorem pair_small {U q : ℕ} [NeZero U] (hU : U ∣ 64) (hq : q ≤ 1) : PairLe U q 0 := by
  have hU' : U ≤ 64 := Nat.le_of_dvd (by norm_num) hU
  unfold PairLe avgSig
  refine le_trans (umean_mono (g := fun _ => 0) fun H => ?_) (by unfold umean; rw [Finset.sum_const_zero, zero_div])
  have hS : (Set.range H).Subsingleton := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [show i = j from Fin.ext (by omega)]
  have cov : ∀ p : Pth U, pathCov U (Set.range H) p ≠ 0 → ∃ h ∈ Set.range H, h.u.val % U = p.1.val ∧ ∀ r : Fin 14, (h.lf ⟨r.val, by omega⟩).val = (p.2 r).val := by
    intro p hp
    by_contra hn
    refine hp ?_
    unfold pathCov
    refine (umean_congr (g := fun _ => 0) fun x => if_neg fun c => hn ?_).trans (by unfold umean; rw [Finset.sum_const_zero, zero_div])
    obtain ⟨h, hh, e0, e⟩ := one_path hS c
    refine ⟨h, hh, ?_, fun r => ?_⟩
    · simp only [owner, ofPath, Fin.val_ofNat] at e0
      rw [e0, Nat.mod_eq_of_lt (lt_of_lt_of_le p.1.isLt hU'), Nat.mod_eq_of_lt p.1.isLt]
    · have := congrArg Fin.val (e ⟨r.val, by omega⟩ r.isLt)
      rw [this]
      simp only [ofPath, dif_pos r.isLt]
  refine le_trans (umean_mono (g := fun _ => 0) fun p => le_of_eq (Finset.sum_eq_zero fun p' _ => ?_)) (by unfold umean; rw [Finset.sum_const_zero, zero_div])
  split_ifs with hp
  · rfl
  by_contra hn
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h, hh, e0, e⟩ := cov p n1
  obtain ⟨h', hh', e0', e'⟩ := cov p' n2
  rw [hS hh' hh] at e0' e'
  exact hp (Prod.ext (Fin.ext (e0'.symm.trans e0)) (funext fun r => Fin.ext ((e' r).symm.trans (e r))))
end
end ShrincsGolfCandidate.CodeW.PairSmall
end
