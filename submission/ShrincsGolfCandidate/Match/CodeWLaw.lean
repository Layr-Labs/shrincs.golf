import ShrincsGolfCandidate.Match.CodeWCen
import ShrincsGolfCandidate.Match.CodeWSplitDef
import ShrincsGolfCandidate.Match.CodeWFireNum
import ShrincsGolfCandidate.Match.CodeWSheetP
import ShrincsGolfCandidate.Match.CodeWSheetSplit
import ShrincsGolfCandidate.S2795.CenLoad
import ShrincsGolfCandidate.S2795.CenThin
import ShrincsGolfCandidate.S2795.CenBound
import ShrincsGolfCandidate.S2795.Cost
/-! # Weighted middle code: the parts of the coverage bound that hold for every number of leaves. From `S2795/Security`, `Closing`, `CenGame`, `CenSplit`, `FireLoad`, `CenValue`, `CenStrong`, `CenSecond`, `CrossFact` (`CodeWLaw.lean`) -/
namespace ShrincsGolfCandidate.CodeW.Sheet
export ShrincsGolfCandidate.S2795.Sheet (slot LD s3 sm fr fire cdv expsum)
end ShrincsGolfCandidate.CodeW.Sheet
namespace ShrincsGolfCandidate.CodeW.Cen
export ShrincsGolfCandidate.S2795.Cen (peak expsum_le binom_le cdv_le mC mL mC_mono mC_add mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift ev_max_le_centred_ofReal)
end ShrincsGolfCandidate.CodeW.Cen
section
namespace ShrincsGolfCandidate.CodeW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000

/-- Salts. -/
abbrev Salt : Type := ZMod (2 ^ 97)

noncomputable def ofQ (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

/-- Same fields as `CodeW.TableFacts` of `CodeWTables.lean`, which is not imported here. -/
structure TableFacts : Prop where
  mean : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200)
  far : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)
  split16 : ∀ q ≤ 28, SplitLe 16 q (Sheet.at2 SheetSplit.Hc 0 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 0 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 0 q / 2 ^ 320)
  split32 : ∀ q ≤ 28, SplitLe 32 q (Sheet.at2 SheetSplit.Hc 1 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 1 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 1 q / 2 ^ 320)
  split64 : ∀ q ≤ 28, SplitLe 64 q (Sheet.at2 SheetSplit.Hc 2 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 2 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 2 q / 2 ^ 320)

end ShrincsGolfCandidate.CodeW.Security

end
section
namespace ShrincsGolfCandidate.CodeW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000
set_option maxRecDepth 65536

/-- Constant in the second-moment step: `2^-46` up to `2^96` queries, then `2^-101`. -/
def thE (Q : Nat) : Nat := if Q ≤ 2 ^ 96 then 46 else 101
theorem ofQ_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem ofQ_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem ofQ_mono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem ofQ_nat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem ofQ_pow (n : Nat) : ofQ (2 ^ n) = 2 ^ n := by have := ofQ_nat (2 ^ n); push_cast at this; exact this
theorem ofQ_pow_inv (n : Nat) : ofQ (1 / 2 ^ n) = (2 ^ n)⁻¹ := by
  unfold ofQ; rw [Rat.cast_div, Rat.cast_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; exact ofQ_pow n

theorem twoTier_avg {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (card : Ω → Nat) {Ms Mw : Nat} {β k b εs εw : ℝ≥0∞}
    (hs : ∀ ω, Ms ≤ card ω → f ω ≤ β) (hw : ∀ ω, Mw ≤ card ω → f ω ≤ k * β) (hb : ∀ ω, f ω ≤ b)
    (hεs : Pr[fun ω => card ω < Ms | σ] ≤ εs) (hεw : Pr[fun ω => card ω < Mw | σ] ≤ εw) :
    expectedValue σ f ≤ (1 + k * εs) * β + b * εw := by
  have hpt : ∀ ω, f ω ≤ (β + (k * β) * ind (card ω < Ms)) + b * ind (card ω < Mw) := fun ω => by
    by_cases h1 : Ms ≤ card ω
    · exact (hs ω h1).trans (le_self_add.trans le_self_add)
    · by_cases h2 : Mw ≤ card ω
      · rw [ind_of (Nat.lt_of_not_le h1), mul_one]
        exact (hw ω h2).trans (le_add_self.trans le_self_add)
      · rw [ind_of (Nat.lt_of_not_le h2), mul_one]
        exact (hb ω).trans le_add_self
  refine (expectedValue_mono σ hpt).trans ?_
  rw [expectedValue_add, expectedValue_add, ev_const, ev_const_mul, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  calc _ ≤ β + k * β * εs + b * εw :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hεs)) (mul_le_mul' le_rfl hεw)
    _ = _ := by ring

end ShrincsGolfCandidate.CodeW.Security

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem qadd {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem qmul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem qmono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem qzero : ofQ 0 = 0 := by unfold ofQ; simp
theorem qone : ofQ 1 = 1 := by unfold ofQ; simp
theorem qnat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem qsum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 0 ≤ f i) : ofQ (∑ i ∈ s, f i) = ∑ i ∈ s, ofQ (f i) := by
  unfold ofQ; rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg fun i hi => by exact_mod_cast h i hi]
theorem qtop (a : ℚ) : ofQ a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem mC_ofQ {Body : Type} [Fintype Body] [Nonempty Body] (h : Body → ℚ) (h0 : ∀ b, 0 ≤ h b) : mC (fun b => ofQ (h b)) = ofQ (umean Body h) := by
  unfold mC umean
  have hc : (0 : ℚ) < Fintype.card Body := by exact_mod_cast Fintype.card_pos
  rw [div_eq_mul_inv, mul_comm (∑ a, h a), qmul (inv_nonneg.mpr hc.le), qsum _ _ fun b _ => h0 b]
  congr 1
  unfold ofQ
  rw [Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hc), Rat.cast_natCast, ENNReal.ofReal_natCast]

theorem mL_ofQ : ∀ (q : Nat) (h : List Choice → ℚ), (∀ l, 0 ≤ h l) → mL q (fun l => ofQ (h l)) = ofQ (umean (Fin q → Choice) fun H => h (List.ofFn H))
  | 0, h, _ => by
      have : (fun H : Fin 0 → Choice => h (List.ofFn H)) = fun _ => h [] := by funext H; rw [List.ofFn_zero]
      rw [this, umean_const]; rfl
  | q + 1, h, h0 => by
      have e : umean (Fin (q + 1) → Choice) (fun H => h (List.ofFn H)) =
          umean Choice fun b => umean (Fin q → Choice) fun H => h (b :: List.ofFn H) := by
        rw [← umean_equiv (Fin.consEquiv fun _ : Fin (q + 1) => Choice), umean_prod]
        refine umean_congr fun b => umean_congr fun H => ?_
        rw [List.ofFn_succ]; rfl
      rw [e, ← mC_ofQ _ fun b => umean_nonneg fun H => h0 _]
      unfold mL
      congr 1; funext b
      exact mL_ofQ q (fun l => h (b :: l)) fun l => h0 _

abbrev lst (l : List Choice) : Set Choice := {c | c ∈ l}

theorem lst_ofFn {q : Nat} (H : Fin q → Choice) : lst (List.ofFn H) = Set.range H := by
  ext c; simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]

theorem sum_layer (a b : Nat) (g : Nat → Nat) : ∑ i : Fin (a + b), g (if a ≤ i.val then 1 else 0) = a * g 0 + b * g 1 := by
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, if_neg (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [Finset.sum_congr rfl fun i _ => by rw [Fin.val_natAdd, if_pos (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem get_ofFn {G : (q : Nat) → (Fin q → Choice) → ℚ} {q : Nat} (H : Fin q → Choice) : G (List.ofFn H).length (List.ofFn H).get = G q H := by
  have h : ∀ (l : List Choice) (e : l.length = q), G l.length l.get = G q fun i => l.get (i.cast e.symm) := fun l e => by subst e; rfl
  rw [h _ List.length_ofFn]; congr 1; funext i; simp

/-- **Heavy and light part** of direct coverage using joint fractional light-pair bound `SplitLe`. -/
theorem split_path_light (U m q : Nat) [NeZero U] (h : m * U = 64) {a b c : ℚ} (hs : SplitLe U q a b c) :
    ∃ lt hv : (Fin q → Choice) → ℚ, (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir U (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ a ∧ umean _ (fun H => lt H ^ 2) ≤ (b + c) / (U * 2 ^ 44 : Nat) := by
  obtain ⟨wt, hw, h1, h2, h3⟩ := hs
  refine ⟨fun H => umean (Pth U) fun p => wt H p * pathCov U (Set.range H) p,
    fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p, fun H => ⟨?_, ?_, ?_⟩, h1, ?_⟩
  · exact umean_nonneg fun p => mul_nonneg (hw H p).1 (pathCov_nonneg U _ p)
  · exact umean_nonneg fun p => mul_nonneg (sub_nonneg.mpr (hw H p).2) (pathCov_nonneg U _ p)
  · rw [covDir_eq U m h, ← umean_add]
    exact umean_congr fun p => by ring
  · have s : ∀ H : Fin q → Choice, _ := fun H =>
      sq_mean (fun p => wt H p * pathCov U (Set.range H) p)
        (fun p => wt H p * pathCov U (Set.range H) p)
        (fun p => mul_nonneg (hw H p).1 (pathCov_nonneg U _ p))
        (fun _ => le_rfl)
    refine (umean_mono s).trans ?_
    simp only [div_eq_mul_inv]
    rw [umean_mul_right, umean_add, card_path]
    exact mul_le_mul_of_nonneg_right (add_le_add h2 h3) (by positivity)

/-- **Light and heavy part** for loads up to 28. -/
theorem class_split (hT : TableFacts) {k : Nat} (hk : k < 3) : ∃ LT HV : List Choice → ℚ,
    (∀ l, 0 ≤ LT l ∧ 0 ≤ HV l) ∧ (∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = LT l + HV l) ∧ (∀ l, 28 < l.length → LT l = 0 ∧ HV l = 0) ∧
    ∀ q ≤ 28, umean (Fin q → Choice) (fun H => HV (List.ofFn H)) ≤ Sheet.at2 SheetSplit.Hc k q / 2 ^ 140 ∧
      umean (Fin q → Choice) (fun H => LT (List.ofFn H) ^ 2) ≤
        (Sheet.at2 SheetSplit.Lc k q / 2 ^ 165 + Sheet.at2 SheetSplit.Pu k q / 2 ^ 320) / (Sheet.own k * 2 ^ 44 : Nat) := by
  have key : ∀ q ≤ 28, ∃ lt hv : (Fin q → Choice) → ℚ, (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir (Sheet.own k) (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ Sheet.at2 SheetSplit.Hc k q / 2 ^ 140 ∧ umean _ (fun H => lt H ^ 2) ≤
        (Sheet.at2 SheetSplit.Lc k q / 2 ^ 165 + Sheet.at2 SheetSplit.Pu k q / 2 ^ 320) / (Sheet.own k * 2 ^ 44 : Nat) := by
    intro q hq
    interval_cases k
    · exact split_path_light 16 4 q rfl (hT.split16 q hq)
    · exact split_path_light 32 2 q rfl (hT.split32 q hq)
    · exact split_path_light 64 1 q rfl (hT.split64 q hq)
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

/-- Bound on the mean coverage at load `i`, and the table load that it comes from. -/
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

theorem s3_eq (f : Nat → ℚ) : ∑ k ∈ Finset.range 3, f k = Sheet.s3 f := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl
theorem acc_le {V Z : Nat} (C M : Nat) (h : V ≤ Z) : ((V * C * M : Nat) : ℝ≥0∞) / 2 ^ 256 ≤ ofQ (((Z * C * M : Nat) : ℚ) / 2 ^ 256) := by
  have : ofQ (((Z * C * M : Nat) : ℚ) / 2 ^ 256) = ((Z * C * M : Nat) : ℝ≥0∞) / 2 ^ 256 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by positivity), Rat.cast_natCast, ENNReal.ofReal_natCast]
    congr 1; rw [Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  rw [this]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right M (Nat.mul_le_mul_right C h))) _

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open ShrincsGolfCandidate.CodeW.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem gap_nonneg (U : Nat) (S : Set Choice) : 0 ≤ gap U S := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem gap_le_one (U : Nat) (S : Set Choice) : gap U S ≤ 1 := by classical exact umean_le_one_of_ind _

noncomputable def gapL (k : Nat) (l : List Choice) : ℚ := if l.length ≤ 128 then gap (Sheet.own k) (lst l) else 0
theorem gapL_nonneg (k : Nat) (l : List Choice) : 0 ≤ gapL k l := by unfold gapL; split_ifs; exacts [gap_nonneg _ _, le_rfl]
theorem gapL_nil (k : Nat) : gapL k [] = 0 := by
  unfold gapL gap
  rw [if_pos (by simp), show lst [] = ∅ by ext c; simp]
  simp only [not_covered_empty, false_and, if_false]; exact umean_const _ 0

theorem foldl_sum (f : Nat → ℚ) (n : Nat) : (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

end ShrincsGolfCandidate.CodeW.Fire

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem sm_eq (n : Nat) (g : Nat → Nat) : Sheet.sm n g = ∑ i ∈ Finset.range n, g i := by
  unfold Sheet.sm
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

/-- Mean over loads 29 to 128. -/
def hiB (k i : Nat) : ℚ := if i ≤ 28 then 0 else mB k i
/-- Factor per signature for `Law.two`. -/
noncomputable def gam : ℝ≥0∞ := ofQ (1 + 1 / 10 ^ 9)
theorem gam_one : 1 ≤ gam := by rw [← qone]; exact qmono (by norm_num)
theorem qpow {a : ℚ} (ha : 0 ≤ a) (n : Nat) : ofQ a ^ n = ofQ (a ^ n) := by
  unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

/-- The same-path part of the variance costs at most its price in the mean. -/
theorem pay (a D s x κ L H P : ℚ) (ha : 0 ≤ a) (hD : 0 < D) (hs : 0 ≤ s) (hL : 0 ≤ L) (h : a * x ≤ κ / 2 ^ 8 * (4 * D)) :
    a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) + a * (s * (H / 2 ^ 260)) ≤
      a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) + a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) := by
  have h1 : a * x / (4 * D) ≤ κ / 2 ^ 8 := by rw [div_le_iff₀ (by positivity)]; exact h
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a * s * L / 2 ^ 285 by positivity)
  have e1 : a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) =
      a * x / (4 * D) * (a * s * L / 2 ^ 285) + a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) := by ring
  have e2 : a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) = κ / 2 ^ 8 * (a * s * L / 2 ^ 285) + a * (s * (H / 2 ^ 260)) := by ring
  rw [e1, e2]; linarith

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-- Direct coverage at loads `a < load ≤ 128`. -/
noncomputable def covR (a k : Nat) (l : List Choice) : ℚ := if a < l.length ∧ l.length ≤ 128 then covDir (Sheet.own k) (lst l) else 0

theorem covR_nonneg (a k : Nat) (l : List Choice) : 0 ≤ covR a k l := by
  unfold covR; split_ifs; exacts [covDir_nonneg _ _, le_rfl]
theorem covR_le (a k : Nat) (l : List Choice) : covR a k l ≤ covDir (Sheet.own k) (lst l) := by
  unfold covR; split_ifs; exacts [le_rfl, covDir_nonneg _ _]
theorem covR_nil (a k : Nat) : covR a k [] = 0 := by unfold covR; rw [if_neg (by simp)]
theorem covR_far (a k : Nat) (l : List Choice) (h : 128 < l.length) : covR a k l = 0 := by unfold covR; rw [if_neg (by omega)]

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

open Classical in
/-- Share of the targets that are covered, but not directly. -/
noncomputable def ndL (U : Nat) (l : List Choice) : ℚ := umean Choice fun t => if covered U (lst l) t ∧ ¬ coveredD U (lst l) t then 1 else 0

theorem ndL_nonneg (U : Nat) (l : List Choice) : 0 ≤ ndL U l := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem ndL_nil (U : Nat) : ndL U [] = 0 := by
  unfold ndL
  refine (umean_congr fun t => if_neg fun h => ?_).trans (umean_const _ 0)
  have e : lst [] = ∅ := by ext c; simp
  rw [e] at h; exact not_covered_empty h.1
theorem sum_le_one (U : Nat) (l : List Choice) : covDir U (lst l) + ndL U l ≤ 1 := by
  unfold covDir ndL; rw [← umean_add]
  refine (umean_mono (g := fun _ => 1) fun t => ?_).trans (umean_const _ 1).le
  by_cases h1 : covered U (lst l) t <;> by_cases h2 : coveredD U (lst l) t <;> simp [h1, h2]

/-- True coverage at loads up to 128. -/
noncomputable def covT (k : Nat) (l : List Choice) : ℚ := if l.length ≤ 128 then covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l else 0
/-- What coverage that is not direct adds to the square. -/
noncomputable def cross (k : Nat) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then ndL (Sheet.own k) l * (2 * covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l) else 0

theorem covT_nonneg (k : Nat) (l : List Choice) : 0 ≤ covT k l := by
  unfold covT; split_ifs; exacts [add_nonneg (covDir_nonneg _ _) (ndL_nonneg _ _), le_rfl]
theorem cross_nonneg (k : Nat) (l : List Choice) : 0 ≤ cross k l := by
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  unfold cross; split_ifs; exacts [mul_nonneg h2 (add_nonneg (mul_nonneg (by norm_num) h1) h2), le_rfl]

theorem fr_nums : (∀ j ≤ 128, Sheet.fr j ≤ 2 ^ 39) ∧ (∀ j ≤ 80, Sheet.fr j ≤ Sheet.fr 80) ∧ (∀ j ≤ 96, Sheet.fr j ≤ Sheet.fr 96) ∧
    ∀ j ≤ 128, Sheet.fr j ≤ Sheet.fr 128 := by decide +kernel

theorem covDir_fr {k : Nat} (hk : k < 3) (l : List Choice) : covDir (Sheet.own k) (lst l) ≤ Sheet.fr l.length / 2 ^ 45 := by
  have h : covDir (Sheet.own k) (lst l) ≤ (l.length * (l.length + 8 * (l.length / 8)) ^ 4 : Nat) / 2 ^ 45 :=
    covDir_le _ (Sheet.own k / 2) ((by decide : ∀ k < 3, 2 * (Sheet.own k / 2) = Sheet.own k) k hk) l
  unfold Sheet.fr
  rw [Nat.cast_min, ← min_div_div_right (by positivity)]
  refine le_min ((covDir_le_one _ _).trans (le_of_eq ?_)) h
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- Direct part of the square. -/
noncomputable def sqD (k : Nat) (l : List Choice) : ℚ := covR 0 k l * (Sheet.fr l.length / 2 ^ 45)

theorem sqD_nonneg (k : Nat) (l : List Choice) : 0 ≤ sqD k l := mul_nonneg (covR_nonneg 0 k l) (by positivity)

theorem covR_zero (k : Nat) (l : List Choice) (h : l.length ≤ 128) : covR 0 k l = covDir (Sheet.own k) (lst l) := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [List.length_eq_zero_iff.mp h0, covR_nil, show lst [] = ∅ by ext c; simp, covDir_empty]
  · exact if_pos ⟨h0, h⟩

theorem covT_sq {k : Nat} (hk : k < 3) (l : List Choice) : covT k l ^ 2 ≤ sqD k l + cross k l := by
  unfold covT cross sqD
  split_ifs with h
  · rw [covR_zero k l h]
    have h1 := mul_le_mul_of_nonneg_left (covDir_fr hk l) (covDir_nonneg (Sheet.own k) (lst l))
    nlinarith
  · have := covR_nonneg 0 k l; positivity

theorem cross_le {k : Nat} (hk : k < 3) (l : List Choice) : cross k l ≤ 65 / 64 * ndL (Sheet.own k) l := by
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  unfold cross; split_ifs with h
  · have h3 : covDir (Sheet.own k) (lst l) ≤ 1 / 64 := by
      refine (covDir_fr hk l).trans ?_
      have : (Sheet.fr l.length : ℚ) ≤ 2 ^ 39 := by exact_mod_cast fr_nums.1 _ h
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [sum_le_one (Sheet.own k) l]) h2
  · exact mul_nonneg (by norm_num) h2

/-- Load of the table entry that is used for load `i`. -/
def ld (i : Nat) : Nat := if i ≤ 64 then i else if i ≤ 80 then 80 else if i ≤ 96 then 96 else 128

theorem qle {a b : ℚ} (h : a ≤ b) {x : ℝ≥0∞} (hx : x ≤ ofQ a) : x ≤ ofQ b := hx.trans (qmono h)

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cross

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.CodeW.Security
open ShrincsGolfCandidate.CodeW.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem sum_true (U : Nat) (l : List Choice) : covDir U (lst l) + ndL U l = covTrue U (lst l) := by
  unfold covDir ndL covTrue
  rw [← umean_add]
  refine umean_congr fun t => ?_
  by_cases h : coveredD U (lst l) t
  · simp [h, covered_of_direct h]
  · by_cases h' : covered U (lst l) t <;> simp [h, h']

theorem ndL_gap (U : Nat) (l : List Choice) : ndL U l = Fire.gap U (lst l) := by
  unfold ndL Fire.gap; exact umean_congr fun t => by split_ifs <;> rfl

theorem cT_nonneg (q : Nat) : 0 ≤ cT q := by unfold cT; positivity

open Classical in
theorem cross_pt {k : Nat} (hk : k < 3) (l : List Choice) :
    cross k l ≤ Fire.gap (Sheet.own k) (lst l) * (2 * cT l.length) + (if Fire.F4 (Sheet.own k) (lst l) then 1 else 0) * ((l.length : ℚ) / 512) ^ 2 := by
  have hU : 2 * (Sheet.own k / 2) = Sheet.own k := (by decide : ∀ k < 3, 2 * (Sheet.own k / 2) = Sheet.own k) k hk
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  have h3 := sum_true (Sheet.own k) l
  have h0 := cT_nonneg l.length
  rw [← ndL_gap]
  unfold cross
  split_ifs with hl hF hF
  · have h4 : covTrue (Sheet.own k) (lst l) ≤ _ := covTrue_last hU l
    have h5 := pow_le_pow_left₀ (by linarith) h4 2
    rw [← h3] at h5
    have := mul_nonneg h2 (mul_nonneg zero_le_two h0)
    nlinarith
  · have h4 : covTrue (Sheet.own k) (lst l) ≤ _ := covTrue_le hU hF
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) h2
  · exact add_nonneg (mul_nonneg h2 (mul_nonneg zero_le_two h0)) (mul_nonneg zero_le_one (sq_nonneg _))
  · exact add_nonneg (mul_nonneg h2 (mul_nonneg zero_le_two h0)) (mul_nonneg le_rfl (sq_nonneg _))

/-- Mean per load. -/
def xB (k q : Nat) : ℚ := Fire.gB k q * (2 * cT q) + Fire.f4b q * ((q : ℚ) / 512) ^ 2
theorem cross_mean (hT : TableFacts) {k q : Nat} (hk : k < 3) (hq : q ≤ 128) : umean (Fin q → Choice) (fun H => cross k (List.ofFn H)) ≤ xB k q := by
  classical
  have own : ∀ k < 3, Sheet.own k = 2 ^ (4 + k) := by decide
  have hM : ∀ q ≤ 104, avgSig q (covDir (2 ^ (4 + k))) ≤ (Fire.mN k q : ℚ) / 2 ^ 200 := fun q hq => by
    rw [← own k hk]; unfold Fire.mN
    split_ifs with h1 h2 h3
    · exact hT.mean k hk q h1
    · exact (avg_mono _ h2).trans (hT.far k hk 0 (by decide))
    · exact (avg_mono _ h3).trans (hT.far k hk 1 (by decide))
    · exact (avg_mono _ (show q ≤ 128 by omega)).trans (hT.far k hk 2 (by decide))
  have g := Fire.gap_tab (q := q) hk hM
  have f := Fire.f4_le (4 + k) q
  rw [Fire.pb_eq] at f
  rw [← own k hk] at g f
  refine (umean_mono fun H => cross_pt hk (List.ofFn H)).trans ?_
  simp only [List.length_ofFn, lst_ofFn]
  rw [umean_add, umean_mul_right, umean_mul_right]
  unfold xB
  refine add_le_add (mul_le_mul_of_nonneg_right g (mul_nonneg zero_le_two (cT_nonneg q))) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) f) (by positivity))
  exact umean_congr fun H => by split_ifs <;> rfl

theorem cross_nil (k : Nat) : cross k [] = 0 := by unfold cross; rw [ndL_nil, zero_mul, ite_self]

end ShrincsGolfCandidate.CodeW.Cross

end
