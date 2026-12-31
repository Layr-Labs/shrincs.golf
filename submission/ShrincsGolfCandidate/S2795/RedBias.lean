import ShrincsGolfCandidate.S2795.RedField
import ShrincsGolfCandidate.S2795.RedBiasGen
import ShrincsGolfCandidate.S2795.RedCircuitEval
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
abbrev Grp : Type := (l : Fin 4) × TreeN l.val × Fin (nGrps l.val)
abbrev Grp.calls (g : Grp) : Nat := grpCalls g.1.val g.2.2.val
abbrev Grp.coefs (g : Grp) : Nat := grpCoefs g.1.val g.2.2.val
theorem grp_sizes (g : Grp) : g.calls = 5 ∧ g.coefs = 9 ∧ ¬ (g.1 = 3 ∧ g.2.2.val = 105) ∨ g.calls = 4 ∧ g.coefs = 7 ∧ g.1 = 3 ∧ g.2.2.val = 105 := by
  obtain ⟨l, t, i, hi⟩ := g
  have key : ∀ l : Fin 4, ∀ i < 240, i < nGrps l.val → (grpCalls l.val i = 5 ∧ grpCoefs l.val i = 9 ∧ ¬ (l = 3 ∧ i = 105)) ∨
      grpCalls l.val i = 4 ∧ grpCoefs l.val i = 7 ∧ l = 3 ∧ i = 105 := by decide +kernel
  exact key l i (lt_of_lt_of_le hi (nGrps_le _)) hi
theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (256 * as.length)
  | [] => by simp [joinAns]
  | a :: as => by
    have h1 := a.isLt; have h2 := joinAns_lt as
    rw [joinAns, List.length_cons, Nat.mul_succ, pow_add]
    generalize 2 ^ (256 * as.length) = M at *
    generalize 2 ^ 256 = B at *
    nlinarith
theorem joinAns_inj : ∀ {as bs : List (BitVec 256)}, as.length = bs.length → joinAns as = joinAns bs → as = bs
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    have h1 := a.isLt; have h2 := b.isLt
    rw [joinAns, joinAns] at h
    have e1 : a.toNat = b.toNat := by
      have := congrArg (· % 2 ^ 256) h
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    rw [e1] at h
    rw [BitVec.eq_of_toNat_eq e1, joinAns_inj (Nat.succ.inj hl) (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h))]
theorem card_answers (m : Nat) : Nat.card (Fin m → BitVec 256) = 2 ^ (256 * m) := by
  have e : BitVec 256 ≃ Fin (2 ^ 256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_fun, Nat.card_congr e, Nat.card_fin, Nat.card_fin, ← pow_mul]
theorem finite_bitVec256 : Finite (BitVec 256) := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h
/-- Coefficients of a group from its PRF answers. -/
def coefsFrom {m : Nat} (n : Nat) (a : Fin m → BitVec 256) : Fin n → Fe := Gen.digits P_F n (joinAns (List.ofFn a))
theorem pow_nine_le : P_F ^ 9 * 2 ^ 126 ≤ 2 ^ (256 * 5) := by decide +kernel
theorem pow_seven_le : P_F ^ 7 * 2 ^ 126 ≤ 2 ^ (256 * 4) := by decide +kernel
abbrev HtAnswers : Type := (g : Grp) → Fin g.calls → BitVec 256
abbrev CoefTab : Type := (g : Grp) → Fin g.coefs → Fe
def coefTab (a : HtAnswers) : CoefTab := fun g => coefsFrom g.coefs (a g)
noncomputable instance : SampleableType HtAnswers :=
  have := finite_bitVec256
  have := Fintype.ofFinite HtAnswers
  SampleableType.ofFintype _
noncomputable instance : SampleableType CoefTab :=
  have := Fintype.ofFinite CoefTab
  SampleableType.ofFintype _
noncomputable abbrev BIAS : ℝ≥0∞ := 1 + ENNReal.ofReal ((1 / 2 ^ 80 : ℚ) : ℝ)
theorem sharp_le_bias : 1 + ((2 ^ 89 : ℕ) : ℝ≥0∞)⁻¹ ≤ BIAS := by
  refine add_le_add_right ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num
abbrev GuardCall : Type := PosN × Fin 512 × Fin 2
def splitPrf : (PrfCall → BitVec 256) ≃ (GuardCall → BitVec 256) × HtAnswers where
  toFun pa := (fun c => pa (.guard c.1 c.2.1 c.2.2), fun g c => pa (.ht g.1 g.2.1 g.2.2 c))
  invFun x
    | .guard p o i => x.1 (p, o, i)
    | .ht l t g c => x.2 ⟨l, t, g⟩ c
  left_inv pa := by funext c; cases c <;> rfl
  right_inv _ := rfl
/-- Guard answers (kept) and coefficients from all PRF answers. -/
def prfCoefs (pa : PrfCall → BitVec 256) : (GuardCall → BitVec 256) × CoefTab := ((splitPrf pa).1, coefTab (splitPrf pa).2)
theorem grp_lt {l lf : Nat} (h : lf < htN l) : lf / 4 < nGrps l := by unfold nGrps; omega
def ChainSeed.grp (c : ChainSeed) : Grp := ⟨c.l, c.tree, ⟨c.leaf.val / 4, grp_lt c.leaf.isLt⟩⟩
def ChainSeed.pt (c : ChainSeed) : GPt := (⟨c.leaf.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨c.ci.val, lt_of_lt_of_le c.ci.isLt (htL_le c.l.val)⟩)
end ShrincsGolfCandidate.S2795.Red
