import ShrincsGolfCandidate.S2795.RedField
import ShrincsGolfCandidate.S2795.RedBiasGen
import ShrincsGolfCandidate.S2795.RedCircuitEval

/-!
# Bias of the start coefficients of one key (`RedBias.lean`)

A group of `k` leaves reduces `256 (k + 1)` random bits modulo `P_F ^ (2 k + 1)`: 1280 bits modulo `P_F ^ 9`, or 1024 modulo `P_F ^ 7`.
Each group costs a factor of at most `1 + 2^-126`. A key has 34,422,718,570 groups, a little more than `2^35`, so all of them together
cost at most `1 + 2^-89`, and the reduction uses `1 + 2^-80`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

/-! ### Groups -/

/-- A leaf group of the key: layer, tree, number in the tree. -/
abbrev Grp : Type := (l : Fin 4) × TreeN l.val × Fin (nGrps l.val)
abbrev Grp.calls (g : Grp) : Nat := grpCalls g.1.val g.2.2.val
abbrev Grp.coefs (g : Grp) : Nat := grpCoefs g.1.val g.2.2.val

theorem nGrps_values : nGrps 0 = 128 ∧ nGrps 1 = 240 ∧ nGrps 2 = 128 ∧ nGrps 3 = 106 := by decide +kernel

theorem card_grp_sum : Fintype.card Grp = ∑ l : Fin 4, 2 ^ htTreeBits l.val * nGrps l.val := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun l _ => by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
theorem grp_sum : (∑ l : Fin 4, 2 ^ htTreeBits l.val * nGrps l.val) = 34422718570 := by decide +kernel
/-- **Groups of a key**: `2^28 * 128 + 2^18 * 240 + 2^9 * 128 + 106`. -/
theorem card_grp : Fintype.card Grp = 34422718570 := card_grp_sum.trans grp_sum

/-- Every group has 5 calls and 9 coefficients, except the last one of layer 3 with 4 and 7. -/
theorem grp_sizes (g : Grp) : g.calls = 5 ∧ g.coefs = 9 ∧ ¬ (g.1 = 3 ∧ g.2.2.val = 105) ∨ g.calls = 4 ∧ g.coefs = 7 ∧ g.1 = 3 ∧ g.2.2.val = 105 := by
  obtain ⟨l, t, i, hi⟩ := g
  have key : ∀ l : Fin 4, ∀ i < 240, i < nGrps l.val → (grpCalls l.val i = 5 ∧ grpCoefs l.val i = 9 ∧ ¬ (l = 3 ∧ i = 105)) ∨
      grpCalls l.val i = 4 ∧ grpCoefs l.val i = 7 ∧ l = 3 ∧ i = 105 := by decide +kernel
  exact key l i (lt_of_lt_of_le hi (nGrps_le _)) hi

/-! ### One group -/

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

/-- **Bias of `m` answers reduced to `n` coefficients**, if `P_F ^ n * R ≤ 2 ^ (256 m)`. -/
theorem near_coefsFrom (m n R : Nat) (hR : 0 < R) (hb : P_F ^ n * R ≤ 2 ^ (256 * m)) :
    Gen.Near (coefsFrom (m := m) n) (1 + (R : ℝ≥0∞)⁻¹) := by
  have := finite_bitVec256
  refine Gen.near_digits P_F n R (fun a : Fin m → BitVec 256 => joinAns (List.ofFn a)) (fun a b h => ?_) (fun a => ?_) hR ?_
  · exact List.ofFn_injective (joinAns_inj (by simp) h)
  · rw [card_answers]; simpa using joinAns_lt (List.ofFn a)
  · rw [card_answers]; exact hb

theorem pow_nine_le : P_F ^ 9 * 2 ^ 126 ≤ 2 ^ (256 * 5) := by decide +kernel
theorem pow_seven_le : P_F ^ 7 * 2 ^ 126 ≤ 2 ^ (256 * 4) := by decide +kernel

/-- One group: factor `1 + 2^-126`. -/
theorem near_grp (g : Grp) : Gen.Near (coefsFrom (m := g.calls) g.coefs) (1 + ((2 ^ 126 : ℕ) : ℝ≥0∞)⁻¹) := by
  refine near_coefsFrom _ _ _ (by positivity) ?_
  rcases grp_sizes g with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · rw [h1, h2]; exact pow_nine_le
  · rw [h1, h2]; exact pow_seven_le

/-! ### All groups of a key -/

/-- PRF answers and coefficients of all groups. -/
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

theorem near_coefTab_sharp : Gen.Near coefTab (1 + ((2 ^ 89 : ℕ) : ℝ≥0∞)⁻¹) := by
  refine (Gen.Near.pi near_grp).mono (Gen.one_add_inv_pow_le (by positivity) _ ?_ (by positivity))
  rw [card_grp]; decide +kernel

/-- The factor of `Security.reduction`: `1 + ofQ (1 / 2 ^ 80)`. -/
noncomputable abbrev BIAS : ℝ≥0∞ := 1 + ENNReal.ofReal ((1 / 2 ^ 80 : ℚ) : ℝ)

theorem sharp_le_bias : 1 + ((2 ^ 89 : ℕ) : ℝ≥0∞)⁻¹ ≤ BIAS := by
  refine add_le_add_right ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num

/-- **Bias of a key.** Every event over the coefficients of all groups has at most `1 + 2^-80` times its uniform probability
(`Gen.Near.event_le`); the same holds for expectations (`ev_le`) and games (`bind_le`). -/
theorem near_coefTab : Gen.Near coefTab BIAS := near_coefTab_sharp.mono sharp_le_bias

theorem coefTab_event_le (E : CoefTab → Prop) : Pr[fun a => E (coefTab a) | $ᵗ HtAnswers] ≤ BIAS * Pr[E | $ᵗ CoefTab] :=
  near_coefTab.event_le E

/-! ### From the table of all PRF answers -/

/-- Calls for guard chain starts. -/
abbrev GuardCall : Type := PosN × Fin 512 × Fin 2

/-- All PRF answers: those for guards, those for leaf groups. -/
def splitPrf : (PrfCall → BitVec 256) ≃ (GuardCall → BitVec 256) × HtAnswers where
  toFun pa := (fun c => pa (.guard c.1 c.2.1 c.2.2), fun g c => pa (.ht g.1 g.2.1 g.2.2 c))
  invFun x
    | .guard p o i => x.1 (p, o, i)
    | .ht l t g c => x.2 ⟨l, t, g⟩ c
  left_inv pa := by funext c; cases c <;> rfl
  right_inv _ := rfl

/-- Guard answers (kept) and coefficients from all PRF answers. -/
def prfCoefs (pa : PrfCall → BitVec 256) : (GuardCall → BitVec 256) × CoefTab := ((splitPrf pa).1, coefTab (splitPrf pa).2)

/-- **Bias, with the guard answers next to the coefficients.** -/
theorem near_prfCoefs : Gen.Near prfCoefs BIAS := (near_coefTab.keep (GuardCall → BitVec 256)).comp_equiv splitPrf

/-- A game that uses the PRF answers only through guards and coefficients. -/
theorem prf_game_le [SampleableType (PrfCall → BitVec 256)] [SampleableType ((GuardCall → BitVec 256) × CoefTab)] {β : Type}
    (k : (GuardCall → BitVec 256) × CoefTab → ProbComp β) (E : β → Prop) :
    Pr[E | ($ᵗ (PrfCall → BitVec 256)) >>= fun pa => k (prfCoefs pa)] ≤ BIAS * Pr[E | ($ᵗ ((GuardCall → BitVec 256) × CoefTab)) >>= k] :=
  near_prfCoefs.bind_le k E

/-! ### The scheme's starts -/

theorem grp_lt {l lf : Nat} (h : lf < htN l) : lf / 4 < nGrps l := by unfold nGrps; omega

/-- Group and place in the group of a chain. -/
def ChainSeed.grp (c : ChainSeed) : Grp := ⟨c.l, c.tree, ⟨c.leaf.val / 4, grp_lt c.leaf.isLt⟩⟩
def ChainSeed.pt (c : ChainSeed) : GPt := (⟨c.leaf.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨c.ci.val, lt_of_lt_of_le c.ci.isLt (htL_le c.l.val)⟩)

/-- A chain is given by its group and its place there. -/
theorem ChainSeed.grp_pt_inj {c d : ChainSeed} (h1 : c.grp = d.grp) (h2 : c.pt = d.pt) : c = d := by
  obtain ⟨l, t, lf, ci⟩ := c; obtain ⟨l', t', lf', ci'⟩ := d
  simp only [ChainSeed.grp, Sigma.mk.injEq] at h1
  obtain ⟨rfl, h1⟩ := h1
  simp only [heq_eq_eq, Prod.mk.injEq, Fin.mk.injEq] at h1
  simp only [ChainSeed.pt, Prod.mk.injEq, Fin.mk.injEq] at h2
  obtain ⟨rfl, h1⟩ := h1
  obtain rfl : lf = lf' := Fin.ext (by omega)
  obtain rfl : ci = ci' := Fin.ext h2.2
  rfl

/-- **Starts of the honest signer**: the polynomial of the chain's group at the chain's point. -/
theorem prfStarts_eq (h : Hash) (sk : BitVec 128) (c : ChainSeed) :
    prfStarts h sk c = feNode (startF ((prfCoefs fun q => h (prfQuery sk q)).2 c.grp) c.pt) := by
  have e : (List.range (grpCalls c.l.val (c.leaf.val / 4))).map (fun i => h (Wire.wirePrfHt c.l.val c.tree.val (c.leaf.val / 4) i sk)) =
      List.ofFn fun i : Fin c.grp.calls => h (prfQuery sk (.ht c.grp.1 c.grp.2.1 c.grp.2.2 i)) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
  rw [prfStarts, coefsAt, e]
  exact startOf_coefsOf _ _ _ c.pt.2

end ShrincsGolfCandidate.S2795.Red
