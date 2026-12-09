import ShrincsGolfCandidate.S2795.MeanChain

/-!
# From `covDir` to the chain (`MeanRound.lean`)

`Cov r κ d`: round `r` covers the target, given the classes `κ` and the leaves and words `d` of that round. `mean_le_chain` is the link between
`coveredD` and the recursions: the mean over signatures and target is at most the mean over first owners of the chain value.
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

variable {I : Type}

/-- Leaves and words of one round: target, signatures. -/
abbrev Rd (I : Type) (r : ℕ) : Type := (Fin (2 ^ roundL r) × Fin (roundN r)) × (I → Fin (2 ^ roundL r) × Fin (roundN r))

instance (I : Type) (r : ℕ) : Nonempty (Rd I r) := ⟨⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩

/-- Digit `d` of word `k` of round `r`. -/
def dgt (r k d : ℕ) : ℕ := (digitsOf r k).getD d 0

/-- `meets` for leaves `l`, `x` and words `w`, `v` of round `r`. -/
def mt (r j l w x v : ℕ) : Prop := agr (roundL r) j l x ∧ (¬ agr (roundL r) (j + 1) l x ∨ dgt r w j ≤ dgt r v j)
instance (r j l w x v : ℕ) : Decidable (mt r j l w x v) := inferInstanceAs (Decidable (_ ∧ _))
/-- The same with `leafSent` (last round). -/
def mtL (r j l w x v : ℕ) : Prop := mt r j l w x v ∨ j = 2 ∧ dgt r w 2 = 0 ∧ agr 2 1 l x ∧ dgt r v 1 = cap 14 1
instance (r j l w x v : ℕ) : Decidable (mtL r j l w x v) := inferInstanceAs (Decidable (_ ∨ _))

/-- Rounds 0 to 13. -/
def CovM (r : ℕ) (κ : I → Fin 4) (d : Rd I r) : Prop :=
  (∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j d.1.1 d.1.2 (d.2 i).1 (d.2 i).2) ∨
    ∀ y < 2 ^ roundL r, agr (roundL r) j d.1.1 y → ¬ agr (roundL r) (j + 1) d.1.1 y → ∃ i, κ i ≤ 1 ∧ (d.2 i).1.val = y) ∧
  ((∃ i, κ i = 0) ∨ ∃ i, κ i ≤ 1 ∧ (d.2 i).1.val = d.1.1.val)

/-- Last round. -/
def CovL (r : ℕ) (κ : I → Fin 4) (d : Rd I r) : Prop := ∀ j < 3, ∃ i, κ i = 0 ∧ mtL r j d.1.1 d.1.2 (d.2 i).1 (d.2 i).2

def Cov (r : Fin 15) (κ : I → Fin 4) (d : Rd I r) : Prop := (r.val < 14 → CovM r κ d) ∧ (r.val = 14 → CovL r κ d)

def Nx (r : Fin 15) (κ : I → Fin 4) (d : Rd I r) (i : I) : Fin 4 := nt r (κ i) d.1.1 (d.2 i).1

theorem Nx_mono (r : Fin 15) (κ κ' : I → Fin 4) (d : Rd I r) (h : κ ≤ κ') : Nx r κ d ≤ Nx r κ' d := fun i => nt_mono r (h i) _ _

theorem le0 {a b : Fin 4} (h : a ≤ b) (hb : b = 0) : a = 0 := by subst hb; exact Fin.le_zero_iff.mp h

theorem Cov_mono (r : Fin 15) (κ κ' : I → Fin 4) (d : Rd I r) (h : κ ≤ κ') (c : Cov r κ' d) : Cov r κ d := by
  refine ⟨fun hr => ⟨fun j hj => ?_, ?_⟩, ?_⟩
  · rcases (c.1 hr).1 j hj with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, le0 (h i) hi, e⟩
    · exact .inr fun y hy h1 h2 => by obtain ⟨i, hi, e⟩ := a y hy h1 h2; exact ⟨i, (h i).trans hi, e⟩
  · rcases (c.1 hr).2 with ⟨i, hi⟩ | ⟨i, hi, e⟩
    · exact .inl ⟨i, le0 (h i) hi⟩
    · exact .inr ⟨i, (h i).trans hi, e⟩
  · intro hr j hj
    obtain ⟨i, hi, e⟩ := c.2 hr j hj
    exact ⟨i, le0 (h i) hi, e⟩

/-- A signature opens child `y` of the target's owner: same group, leaf `y`. -/
theorem open_child {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t h : Choice) {r y : ℕ} (hr : r < 14) (hy : y < 2 ^ roundL r)
    (e : owner U h (r + 1) = child r (owner U t r) y) : cls U r t h ≤ 1 ∧ h.leaf r = y := by
  have a3 := (owner_lt hU t).2.2 r
  have b3 := (owner_lt hU h).2.2 r
  have l2 := leaf_lt h r
  rw [owner_succ U h (by omega), child] at e
  have key : owner U h r % mg r = owner U t r % mg r ∧ h.leaf r = y := by
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · have e1 : roundL r = 4 := if_pos h2
      have e2 : mg r = 32 := if_pos h2
      rw [e1] at e l2 hy; rw [e2]; norm_num at e l2 hy; omega
    · have e1 : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hr]
      have e2 : mg r = 64 := if_neg (by omega)
      rw [e1] at e l2 hy; rw [e2]; norm_num at e l2 hy; omega
  refine ⟨?_, key.2⟩
  unfold cls clsN
  split_ifs
  · decide
  · exact le_rfl
  · exact absurd key.1 ‹_›
  · exact absurd key.1 ‹_›

theorem cls_zero {U r : ℕ} {t h : Choice} : cls U r t h = 0 ↔ owner U h r = owner U t r := by
  unfold cls clsN; split_ifs with h1 h2 h3 <;> simp [h1]

theorem leaf_eq (c : Choice) (r : Fin 15) : c.leaf r = (c.lf r).val := dif_pos r.isLt
theorem digit_eq (c : Choice) (r : Fin 15) (d : ℕ) : c.digit r d = dgt r (c.wd r) d := by
  unfold Choice.digit Choice.digits dgt; rw [dif_pos r.isLt]

/-- What round `r` sees of target `t` and signatures `H`. -/
def obs (t : Choice) (H : I → Choice) (r : Fin 15) : Rd I r := ((t.lf r, t.wd r), fun i => ((H i).lf r, (H i).wd r))

theorem cov_obs {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t : Choice) (H : I → Choice) (c : coveredD U (Set.range H) t) (r : Fin 15) :
    Cov r (fun i => cls U r t (H i)) (obs t H r) := by
  have lt := leaf_eq t r
  refine ⟨fun hr => ⟨fun j hj => ?_, ?_⟩, ?_⟩
  · rcases (c.1 r hr).1 j hj with ⟨_, ⟨i, rfl⟩, e, m⟩ | a
    · refine .inl ⟨i, cls_zero.mpr e, ?_⟩
      unfold meets at m
      rw [leaf_eq, leaf_eq, digit_eq, digit_eq] at m
      exact m
    · refine .inr fun y hy h1 h2 => ?_
      obtain ⟨_, ⟨i, rfl⟩, e⟩ := a y hy (lt ▸ h1) (lt ▸ h2)
      obtain ⟨p, e⟩ := open_child hU t (H i) hr hy e
      exact ⟨i, p, (leaf_eq (H i) r).symm.trans e⟩
  · rcases (c.1 r hr).2 with ⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩
    · exact .inl ⟨i, cls_zero.mpr e⟩
    · have e' : owner U t (r + 1) = child r (owner U t r) (t.leaf r) := by rw [owner_succ U t (by omega)]; rfl
      obtain ⟨p, e⟩ := open_child hU t (H i) hr (leaf_lt t r) (e.trans e')
      exact .inr ⟨i, p, (leaf_eq (H i) r).symm.trans (e.trans lt)⟩
  · intro hr j hj
    obtain rfl : r = 14 := Fin.ext hr
    obtain ⟨_, ⟨i, rfl⟩, e, m⟩ := c.2 j hj
    refine ⟨i, cls_zero.mpr e, ?_⟩
    have l1 := leaf_eq t 14
    have l2 := leaf_eq (H i) 14
    have d1 := digit_eq t 14
    have d2 := digit_eq (H i) 14
    change t.leaf 14 = _ at l1; change (H i).leaf 14 = _ at l2
    change ∀ d, t.digit 14 d = _ at d1; change ∀ d, (H i).digit 14 d = _ at d2
    unfold meets leafSent at m
    rw [l1, l2, d1, d1, d2, d2] at m
    exact m

theorem Nx_obs {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (t : Choice) (H : I → Choice) (r : Fin 15) (hr : r.val < 14) :
    (fun i => cls U (r + 1) t (H i)) = Nx r (fun i => cls U r t (H i)) (obs t H r) := by
  funext i
  rw [cls_succ hU t (H i) hr, leaf_eq, leaf_eq]; rfl

section
attribute [local instance 10] Classical.propDecidable

/-- Value of the whole chain from the classes of round 0. -/
noncomputable def Val (I : Type) [Fintype I] [DecidableEq I] : (I → Fin 4) → ℚ := Fg 15 (fun r => Rd I r) (fun r => Cov r) fun r => Nx r

/-- Signatures and target, sorted by rounds. -/
def sortE (I : Type) : (I → Choice) × Choice ≃ ((I → Fin 64) × Fin 64) × ((r : Fin 15) → Rd I r) where
  toFun p := ((fun i => (p.1 i).u, p.2.u), obs p.2 p.1)
  invFun p := (fun i => ⟨p.1.1 i, fun r => ((p.2 r).2 i).1, fun r => ((p.2 r).2 i).2⟩, ⟨p.1.2, fun r => (p.2 r).1.1, fun r => (p.2 r).1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Link to the recursions.** -/
theorem mean_le_chain {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (q : ℕ) :
    avgSig q (covDir U) ≤ umean ((Fin q → Fin 64) × Fin 64) fun u => Val (Fin q) fun i => clsN 0 ((u.1 i).val % U) (u.2.val % U) := by
  unfold avgSig covDir
  rw [← umean_prod fun p : (Fin q → Choice) × Choice => if coveredD U (Set.range p.1) p.2 then (1 : ℚ) else 0,
    ← umean_equiv (sortE (Fin q)).symm, umean_prod]
  refine umean_mono fun u => chain_le 15 _ _ _ _ _ fun ρ hρ => ?_
  set p := (sortE (Fin q)).symm (u, ρ) with hp
  have e : sortE (Fin q) p = (u, ρ) := Equiv.apply_symm_apply _ _
  have e1 : ((fun i => (p.1 i).u, p.2.u) : (Fin q → Fin 64) × Fin 64) = u := congrArg Prod.fst e
  have e2 : obs p.2 p.1 = ρ := congrArg Prod.snd e
  refine ⟨fun r => if r.val < 15 then fun i => cls U r p.2 (p.1 i) else Nx 14 (fun i => cls U 14 p.2 (p.1 i)) (obs p.2 p.1 14), ?_,
    fun r => ?_⟩
  · rw [← e1]; rfl
  · rw [← e2]
    have h1 : (r.castSucc : Fin 16).val < 15 := r.isLt
    simp only [if_pos h1]
    refine ⟨cov_obs hU p.2 p.1 hρ r, ?_⟩
    rcases Nat.lt_or_ge r.val 14 with hr | hr
    · rw [if_pos (by rw [Fin.val_succ]; omega)]
      exact Nx_obs hU p.2 p.1 r hr
    · obtain rfl : r = 14 := Fin.ext (by have := r.isLt; change r.val = 14; omega)
      rfl
end
end ShrincsGolfCandidate.S2795.Mean
