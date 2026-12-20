-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenGame

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem get_ofFn {G : (q : Nat) → (Fin q → Choice) → ℚ} {q : Nat} (H : Fin q → Choice) : G (List.ofFn H).length (List.ofFn H).get = G q H := by
  have h : ∀ (l : List Choice) (e : l.length = q), G l.length l.get = G q fun i => l.get (i.cast e.symm) := fun l e => by subst e; rfl
  rw [h _ List.length_ofFn]; congr 1; funext i; simp

theorem class_split (hT : TableFacts) {k : Nat} (hk : k < 3) : ∃ LT HV : List Choice → ℚ,
    (∀ l, 0 ≤ LT l ∧ 0 ≤ HV l) ∧ (∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = LT l + HV l) ∧ (∀ l, 28 < l.length → LT l = 0 ∧ HV l = 0) ∧
    ∀ q ≤ 28, umean (Fin q → Choice) (fun H => HV (List.ofFn H)) ≤ Sheet.at2 Sheet.Hc k q / 2 ^ 140 ∧
      umean (Fin q → Choice) (fun H => LT (List.ofFn H) ^ 2) ≤
        (Sheet.at2 Sheet.Lc k q / 2 ^ 165 + Sheet.at2 Sheet.Pu k q / 2 ^ 320) / (Sheet.own k * 2 ^ 44 : Nat) := by
  have key : ∀ q ≤ 28, ∃ lt hv : (Fin q → Choice) → ℚ, (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir (Sheet.own k) (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ Sheet.at2 Sheet.Hc k q / 2 ^ 140 ∧ umean _ (fun H => lt H ^ 2) ≤
        (Sheet.at2 Sheet.Lc k q / 2 ^ 165 + Sheet.at2 Sheet.Pu k q / 2 ^ 320) / (Sheet.own k * 2 ^ 44 : Nat) := by
    intro q hq
    interval_cases k
    · exact split_path 16 4 q rfl (hT.path16 q hq) (hT.pair16 q hq)
    · exact split_path 32 2 q rfl (hT.path32 q hq) (hT.pair32 q hq)
    · exact split_path 64 1 q rfl (hT.path64 q hq) (hT.pair64 q hq)
  choose! lt hv h1 h2 h3 using key
  refine ⟨fun l => if l.length ≤ 28 then lt l.length l.get else 0, fun l => if l.length ≤ 28 then hv l.length l.get else 0, fun l => ?_, fun l hl => ?_,
    fun l hl => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · by_cases h : l.length ≤ 28
    · simp only [if_pos h]; exact ⟨(h1 _ h _).1, (h1 _ h _).2.1⟩
    · simp only [if_neg h]; exact ⟨le_rfl, le_rfl⟩
  · simp only [if_pos hl]
    rw [← (h1 _ hl _).2.2, ← lst_ofFn, List.ofFn_get]
  · exact ⟨if_neg (not_le.mpr hl), if_neg (not_le.mpr hl)⟩
  · refine le_trans (le_of_eq (umean_congr fun H => ?_)) (h2 q hq)
    exact (if_pos (show (List.ofFn H).length ≤ 28 by rw [List.length_ofFn]; exact hq)).trans (get_ofFn (G := hv) H)
  · refine le_trans (le_of_eq (umean_congr fun H => ?_)) (h3 q hq)
    exact congrArg (· ^ 2) ((if_pos (show (List.ofFn H).length ≤ 28 by rw [List.length_ofFn]; exact hq)).trans (get_ofFn (G := lt) H))

def mB (k i : Nat) : ℚ := (if i ≤ 64 then Sheet.at2 Sheet.Mt k i else if i ≤ 80 then Sheet.at2 Sheet.Mf k 0 else if i ≤ 96 then Sheet.at2 Sheet.Mf k 1 else
  Sheet.at2 Sheet.Mf k 2 : Nat) / 2 ^ 200
theorem mB_nonneg (k i : Nat) : 0 ≤ mB k i := by unfold mB; positivity

theorem avg_mono (U : Nat) : Monotone fun q => avgSig q (covDir U) := monotone_nat_of_le_succ fun q => by
  unfold avgSig
  rw [← umean_equiv (Fin.consEquiv fun _ : Fin (q + 1) => Choice), umean_prod, ← umean_const Choice (umean _ _)]
  refine umean_mono fun b => umean_mono fun H => covDir_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, rfl⟩

theorem mean_le (hT : TableFacts) {k i : Nat} (hk : k < 3) (hi : i ≤ 128) :
    umean (Fin i → Choice) (fun H => covDir (Sheet.own k) (lst (List.ofFn H))) ≤ mB k i := by
  simp only [lst_ofFn]
  change avgSig i (covDir (Sheet.own k)) ≤ _
  unfold mB
  split_ifs with h1 h2 h3
  · exact hT.mean k hk i h1
  · exact (avg_mono _ h2).trans (hT.far k hk 0 (by decide))
  · exact (avg_mono _ h3).trans (hT.far k hk 1 (by decide))
  · exact (avg_mono _ hi).trans (hT.far k hk 2 (by decide))

def wy (y k i : Nat) : Nat := max (Sheet.pe 0 k i) (Sheet.pe y k i)

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

theorem wgt_le (S : Finset HTPos) : wgt S ≤ Sheet.Z := by
  have h : ∑ p : HTPos, p.slot = Sheet.Z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
    have e : ∀ k ∈ Finset.range 3, ∑ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), p.slot = Sheet.npos k * Sheet.slot k := fun k hk => by
      rw [Finset.sum_congr rfl fun p hp => show p.slot = Sheet.slot k by rw [← slot_sh, (Finset.mem_filter.mp hp).2], Finset.sum_const,
        card_class k (Finset.mem_range.mp hk), smul_eq_mul]
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact Sheet.digest.2.2.2.2.2.2
  rw [← h]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem rr_cases (S : Finset HTPos) (p : HTPos) : rr S p = ENNReal.ofReal ((Sheet.slot p.sh : ℝ) / (wgt S : Nat)) ∨ rr S p = 0 := by
  unfold rr; rw [slot_sh]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

theorem ev_last (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) :
    expectedValue (tape P) (fun t => if 129 ≤ (chs p t).length then (1 : ℝ≥0∞) else 0) ≤ ofQ (Sheet.last y) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  refine (L.ge_load p Sheet.LD 129).trans ?_
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
  have hc : ((Sheet.LD.choose 129 : Nat) : ℚ) ≤ (Sheet.LD : ℚ) ^ 129 / (Nat.factorial 129 : Nat) := Nat.choose_le_pow_div 129 Sheet.LD
  have hr : rr S p ≤ ofQ (36 / Sheet.Y y) := (rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (by exact_mod_cast h36) hY.le))
  have hp : ∀ (n : Nat) (a : ℚ), 0 ≤ a → ofQ (a ^ n) = ofQ a ^ n := fun n a ha => by
    unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]
  calc _ ≤ ofQ ((Sheet.LD : ℚ) ^ 129 / (Nat.factorial 129 : Nat)) * ofQ (36 / Sheet.Y y) ^ 129 :=
        mul_le_mul' ((qnat _).symm.le.trans (qmono hc)) (pow_le_pow_left' hr _)
    _ = ofQ (Sheet.last y) := by
        rw [← hp _ _ (by positivity), ← qmul (by positivity)]
        unfold Sheet.last
        generalize Sheet.LD = n
        generalize Nat.factorial 129 = f
        generalize Sheet.Y y = Y
        generalize 129 = e
        congr 1
        rw [div_pow, div_mul_div_comm]; push_cast; rw [mul_pow]

theorem s3_eq (f : Nat → ℚ) : ∑ k ∈ Finset.range 3, f k = Sheet.s3 f := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl
theorem sh_nonneg (y k : Nat) : 0 ≤ Sheet.sh y k := by unfold Sheet.sh; positivity

theorem ev_all (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * f p t) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * X k) := by
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (h p)).trans ((sum_class hy hS fun k => ofQ (X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (hX k (Finset.mem_range.mp hk))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

theorem ev_diag (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * X k)) := by
  have e : ∀ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ rr S p * ofQ (Sheet.slot p.sh / Sheet.Y y * X p.sh) := fun p => by
    rw [sq, mul_assoc, qmul (by positivity)]
    exact mul_le_mul' le_rfl (mul_le_mul' (rr_le hy hS p) (h p))
  refine (Finset.sum_le_sum fun p _ => e p).trans ((sum_class hy hS fun k => ofQ (Sheet.slot k / Sheet.Y y * X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (mul_nonneg (by positivity) (hX k (Finset.mem_range.mp hk)))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

noncomputable def nd (P : Prm Salt GoodDigest) (t : List GoodDigest) : ℝ≥0∞ := Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]

theorem acc_le {V Z : Nat} (C M : Nat) (h : V ≤ Z) : ((V * C * M : Nat) : ℝ≥0∞) / 2 ^ 256 ≤ ofQ (((Z * C * M : Nat) : ℚ) / 2 ^ 256) := by
  have : ofQ (((Z * C * M : Nat) : ℚ) / 2 ^ 256) = ((Z * C * M : Nat) : ℝ≥0∞) / 2 ^ 256 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by positivity), Rat.cast_natCast, ENNReal.ofReal_natCast]
    congr 1; rw [Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  rw [this]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right M (Nat.mul_le_mul_right C h))) _

end ShrincsGolfCandidate.S2795.Cen
