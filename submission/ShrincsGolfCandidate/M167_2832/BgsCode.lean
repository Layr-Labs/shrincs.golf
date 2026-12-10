import ShrincsGolfCandidate.M167_2832.FtsShape
import ShrincsGolfCandidate.M167_2832.OccLocalWCut0
import ShrincsGolfCandidate.M167_2832.OccLocalWCutM
import ShrincsGolfCandidate.M167_2832.OccLocalWCutL
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `M167_2832` BGS-CC Codebooks & Bijective Lexicographic Unranking (`BgsCode.lean`)

Generic bounded-composition suffix DP + lexicographic unrank/rank bijection instantiated on all
three `M167_2832` BGS-CC shapes:
- `shape0` (`r = 0`): `L = 4` GL, caps `(6, 8, 9, 9)`, `E = 11`, `BGS_CW0 = 311` codewords; weighted law: rank radix
  `BGS_N0 = 512`.
- `shapeM` (`r = 1..10`): `L = 4` GL, caps `(6, 7, 7, 4)`, `E = 9`, `BGS_CWM = 167` codewords; weighted law: rank radix
  `BGS_NM = 2048`.
- `shapeL` (`r = 11`): `L = 2` Guarded+`lgt`, caps `(9, 14, 19)`, `E = 20`, `BGS_CWL = 143` codewords; weighted law:
  rank radix `BGS_NL = 512`.
- Weighted codeword law (all rounds `0..11`): cumulative table, fibered rank map `wordOfRank`,
  `rankSigmaEquiv`, the round unrankers through `cumIdx`, and the `enumCW4`/`enumCW3` order lemmas.
-/

namespace ShrincsGolfCandidate.M167_2832.BgsCode

open ShrincsGolfCandidate.M167_2832
open scoped BigOperators

/-! ### Generic Bounded-Composition Suffix DP & Lexicographic Bijection -/

structure BgsShape where
  m    : Nat
  caps : Fin m → Nat
  E    : Nat
  N    : Nat

/-- Valid codeword of shape `sh`: bounded digit vector summing to `sh.E`. -/
abbrev ValidCW (sh : BgsShape) : Type :=
  { v : Fin sh.m → Fin (sh.E + 1) // (∀ j, (v j).val ≤ sh.caps j) ∧ ∑ j, (v j).val = sh.E }

/-- Suffix DP `sw sh i rem`: number of suffix vectors `(v_i, ..., v_{m-1})` with
    `0 ≤ v_j ≤ sh.caps j` and sum `rem`. -/
def sw (sh : BgsShape) : Nat → Nat → Nat
  | i, rem =>
    if h : i < sh.m then
      let lim := min (sh.caps ⟨i, h⟩) rem
      ∑ d ∈ Finset.range (lim + 1), sw sh (i + 1) (rem - d)
    else
      if rem = 0 then 1 else 0
termination_by i _ => sh.m - i

theorem sw_ge (sh : BgsShape) {i : Nat} (hi : sh.m ≤ i) (rem : Nat) :
    sw sh i rem = if rem = 0 then 1 else 0 := by
  rw [sw, dif_neg (by omega)]

theorem sw_lt (sh : BgsShape) {i : Nat} (hi : i < sh.m) (rem : Nat) :
    sw sh i rem = ∑ d ∈ Finset.range (min (sh.caps ⟨i, hi⟩) rem + 1), sw sh (i + 1) (rem - d) := by
  rw [sw, dif_pos hi]

/-- Prefix sum of suffix DP entries `d < k`. -/
def swPref (sh : BgsShape) (i rem k : Nat) : Nat :=
  ∑ d ∈ Finset.range k, sw sh (i + 1) (rem - d)

/-- Exact suffix cardinality for `rem ≤ sh.E`. -/
theorem card_suffix_eq_le (sh : BgsShape) :
    ∀ (k : Nat) (_hk : k ≤ sh.m) (rem : Nat), rem ≤ sh.E →
      (Finset.univ.filter (fun v : Fin k → Fin (sh.E + 1) =>
        (∀ j : Fin k, (v j).val ≤ sh.caps ⟨sh.m - k + j.val, by omega⟩) ∧
        ∑ j : Fin k, (v j).val = rem)).card =
      sw sh (sh.m - k) rem := by
  intro k
  induction k with
  | zero =>
    intro _ rem _
    by_cases hrem : rem = 0
    · subst hrem; rw [sw_ge sh (by omega) 0]; simp
    · rw [sw_ge sh (by omega) rem, if_neg hrem]
      simp [Ne.symm hrem]
  | succ k ih =>
    intro hk rem hle
    have hlt : sh.m - (k + 1) < sh.m := by omega
    rw [sw_lt sh hlt rem]
    let c0 := sh.caps ⟨sh.m - (k + 1), hlt⟩
    have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Fin (sh.E + 1) =>
        (∀ j : Fin (k + 1), (v j).val ≤ sh.caps ⟨sh.m - (k + 1) + j.val, by omega⟩) ∧
        ∑ j : Fin (k + 1), (v j).val = rem),
        (v 0).val ∈ Finset.range (min c0 rem + 1) := by
      intro v hv
      obtain ⟨hcap, hsum⟩ := (Finset.mem_filter.mp hv).2
      have hc := hcap 0
      simp only [Fin.val_zero, Nat.add_zero] at hc
      rw [Fin.sum_univ_succ] at hsum
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdle : d ≤ min c0 rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hdE : d < sh.E + 1 := by omega
    have hstep : sh.m - (k + 1) + 1 = sh.m - k := by omega
    rw [hstep, ← ih (by omega) (rem - d) (by omega)]
    apply Finset.card_bij (fun (v : Fin (k + 1) → Fin (sh.E + 1)) _ => fun j : Fin k => v j.succ)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Fin.sum_univ_succ] at hv
      refine ⟨fun j => ?_, by omega⟩
      have hj := hv.1.1 j.succ
      have hidx : (⟨sh.m - (k + 1) + j.succ.val, by omega⟩ : Fin sh.m) =
          ⟨sh.m - k + j.val, by omega⟩ := Fin.ext (by simp; omega)
      rwa [hidx] at hj
    · intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      funext j
      refine Fin.cases ?_ (fun j' => congrFun heq j') j
      exact Fin.ext (hv1.2.trans hv2.2.symm)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨Fin.cons ⟨d, hdE⟩ u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        refine ⟨⟨fun j => Fin.cases ?_ (fun j' => ?_) j, by omega⟩, trivial⟩
        · simp only [Fin.val_zero, Nat.add_zero]; exact le_trans hdle (min_le_left _ _)
        · have hj := hu.1 j'
          have hidx : (⟨sh.m - (k + 1) + j'.succ.val, by omega⟩ : Fin sh.m) =
              ⟨sh.m - k + j'.val, by omega⟩ := Fin.ext (by simp; omega)
          rwa [hidx]
      · funext j; simp

theorem card_validCW (sh : BgsShape) : Fintype.card (ValidCW sh) = sw sh 0 sh.E := by
  rw [Fintype.card_subtype]
  simpa [Nat.sub_self, Nat.zero_add] using card_suffix_eq_le sh sh.m le_rfl sh.E le_rfl

/-! ### Lexicographic Unrank & Rank (bit-exact with `wave3_ref.c` `unrank_cw`) -/

def unrankDigit (sh : BgsShape) (i rem r d : Nat) : Nat → Nat × Nat
  | 0 => (d, r)
  | fuel + 1 =>
    let cnt := sw sh (i + 1) (rem - d)
    if r < cnt then (d, r)
    else unrankDigit sh i rem (r - cnt) (d + 1) fuel

private theorem unrankDigit_spec (sh : BgsShape) (i rem lim : Nat) :
    ∀ (fuel d r : Nat), d + fuel = lim + 1 →
      r < ∑ k ∈ Finset.range fuel, sw sh (i + 1) (rem - (d + k)) →
      let p := unrankDigit sh i rem r d fuel
      d ≤ p.1 ∧ p.1 ≤ lim ∧ p.2 < sw sh (i + 1) (rem - p.1) ∧
        r = p.2 + ∑ k ∈ Finset.range (p.1 - d), sw sh (i + 1) (rem - (d + k)) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold unrankDigit
    by_cases hlt : r < sw sh (i + 1) (rem - d)
    · rw [if_pos hlt]
      exact ⟨le_rfl, by omega, hlt, by simp⟩
    · rw [if_neg hlt]
      have hrc : r - sw sh (i + 1) (rem - d) <
          ∑ k ∈ Finset.range fuel, sw sh (i + 1) (rem - (d + 1 + k)) := by
        have hsum : (∑ k ∈ Finset.range fuel, sw sh (i + 1) (rem - (d + (k + 1)))) =
            ∑ k ∈ Finset.range fuel, sw sh (i + 1) (rem - (d + 1 + k)) := by
          apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - sw sh (i + 1) (rem - d)) (by omega) hrc
      refine ⟨by omega, h2, h3, ?_⟩
      have hsub : (unrankDigit sh i rem (r - sw sh (i + 1) (rem - d)) (d + 1) fuel).1 - d =
          ((unrankDigit sh i rem (r - sw sh (i + 1) (rem - d)) (d + 1) fuel).1 - (d + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ k ∈ Finset.range ((unrankDigit sh i rem (r - sw sh (i + 1) (rem - d)) (d + 1) fuel).1 - (d + 1)),
          sw sh (i + 1) (rem - (d + (k + 1)))) =
          ∑ k ∈ Finset.range ((unrankDigit sh i rem (r - sw sh (i + 1) (rem - d)) (d + 1) fuel).1 - (d + 1)),
            sw sh (i + 1) (rem - (d + 1 + k)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hshift]; omega

def unrankRec (sh : BgsShape) (i rem r : Nat) : List Nat :=
  if h : i < sh.m then
    let lim := min (sh.caps ⟨i, h⟩) rem
    let (d, r') := unrankDigit sh i rem r 0 (lim + 1)
    d :: unrankRec sh (i + 1) (rem - d) r'
  else []
termination_by sh.m - i

def rankRec (sh : BgsShape) (i rem : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => swPref sh i rem d + rankRec sh (i + 1) (rem - d) rest

private theorem unrankRec_spec (sh : BgsShape) :
    ∀ (k : Nat) (_hk : k ≤ sh.m) (rem r : Nat), r < sw sh (sh.m - k) rem →
      let u := unrankRec sh (sh.m - k) rem r
      u.length = k ∧ u.sum = rem ∧
      (∀ (j : Nat) (hj : j < k), u.getD j 0 ≤ sh.caps ⟨sh.m - k + j, by omega⟩) ∧
      rankRec sh (sh.m - k) rem u = r := by
  intro k
  induction k with
  | zero =>
    intro _ rem r hr
    rw [sw_ge sh (by omega) rem] at hr
    have hrem : rem = 0 := by by_contra h; rw [if_neg h] at hr; omega
    subst hrem
    have hr0 : r = 0 := by simp at hr; omega
    rw [unrankRec, dif_neg (by omega)]
    refine ⟨rfl, rfl, fun _ hj => by omega, by simp [rankRec, hr0]⟩
  | succ k ih =>
    intro hk rem r hr
    have hlt : sh.m - (k + 1) < sh.m := by omega
    rw [sw_lt sh hlt rem] at hr
    set lim := min (sh.caps ⟨sh.m - (k + 1), hlt⟩) rem
    have hst := unrankDigit_spec sh (sh.m - (k + 1)) rem lim (lim + 1) 0 r (by omega)
      (by simpa [Nat.zero_add] using hr)
    set p := unrankDigit sh (sh.m - (k + 1)) rem r 0 (lim + 1)
    obtain ⟨_, hp1, hp2, hreq⟩ := hst
    have hstep : sh.m - (k + 1) + 1 = sh.m - k := by omega
    rw [hstep] at hp2 hreq
    obtain ⟨hlen, hsum, hcap, hrk⟩ := ih (by omega) (rem - p.1) p.2 hp2
    have hunf : unrankRec sh (sh.m - (k + 1)) rem r =
        p.1 :: unrankRec sh (sh.m - k) (rem - p.1) p.2 := by
      conv_lhs => rw [unrankRec, dif_pos hlt]
      simp only [lim, p, hstep]
    rw [hunf]
    refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        exact le_trans hp1 (min_le_left _ _)
      | succ j' =>
        simp only [List.getD_cons_succ]
        have hj' := hcap j' (by omega)
        have hidx : (⟨sh.m - (k + 1) + (j' + 1), by omega⟩ : Fin sh.m) =
            ⟨sh.m - k + j', by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx]
    · simp only [rankRec, hstep, hrk, swPref]
      simp only [Nat.sub_zero, Nat.zero_add] at hreq
      omega

/-- Unrank `r < sw sh 0 sh.E` to a valid codeword of shape `sh`. -/
def unrankCW (sh : BgsShape) (r : Fin (sw sh 0 sh.E)) : ValidCW sh :=
  let u := unrankRec sh 0 sh.E r.val
  have hspec := by simpa [Nat.sub_self] using unrankRec_spec sh sh.m le_rfl sh.E r.val (by rw [Nat.sub_self]; exact r.isLt)
  ⟨fun j =>
    ⟨u.getD j.val 0, by
      have hsum : u.sum = sh.E := hspec.2.1
      have hmem : u.getD j.val 0 ≤ u.sum := by
        have hj : j.val < u.length := by rw [hspec.1]; exact j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.le_sum_of_mem (List.getElem_mem hj)
      omega⟩,
   ⟨fun j => by simpa [Nat.sub_self] using hspec.2.2.1 j.val j.isLt,
    by
      have hlen : u.length = sh.m := hspec.1
      have hsum : u.sum = sh.E := hspec.2.1
      have hls : (∑ j : Fin sh.m, u.getD j.val 0) = u.sum := by
        clear hsum hspec
        have : ∀ (l : List Nat), (∑ j : Fin l.length, l.getD j.val 0) = l.sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ihl =>
            rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
            rw [ihl]
        rw [← this u]
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      exact hls.trans hsum⟩⟩

theorem unrankCW_inj (sh : BgsShape) : Function.Injective (unrankCW sh) := by
  intro r1 r2 heq
  apply Fin.ext
  have hs1 := by simpa [Nat.sub_self] using unrankRec_spec sh sh.m le_rfl sh.E r1.val (by rw [Nat.sub_self]; exact r1.isLt)
  have hs2 := by simpa [Nat.sub_self] using unrankRec_spec sh sh.m le_rfl sh.E r2.val (by rw [Nat.sub_self]; exact r2.isLt)
  have hlist : unrankRec sh 0 sh.E r1.val = unrankRec sh 0 sh.E r2.val := by
    apply List.ext_getElem (hs1.1.trans hs2.1.symm)
    intro i hi1 hi2
    have him : i < sh.m := by omega
    have hval := congrArg (fun v : ValidCW sh => (v.val ⟨i, him⟩).val) heq
    simp only [unrankCW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] at hval
    exact hval
  rw [← hs1.2.2.2, ← hs2.2.2.2, hlist]

/-- Exact constructive bijection `Fin (sw sh 0 sh.E) ≃ ValidCW sh`. -/
noncomputable def unrankCWEquiv (sh : BgsShape) : Fin (sw sh 0 sh.E) ≃ ValidCW sh :=
  Equiv.ofBijective (unrankCW sh)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨unrankCW_inj sh, by rw [Fintype.card_fin, card_validCW]⟩)

/-! ### The Three Concrete `M167_2832` Shapes (`CW0 = 311`, `CWm = 167`, `CWl = 143` codewords) -/

def shape0 : BgsShape := ⟨4, fun j => cap0 j.val, BGS_E0, BGS_CW0⟩
def shapeM : BgsShape := ⟨4, fun j => capM j.val, BGS_EM, BGS_CWM⟩
def shapeL : BgsShape := ⟨3, fun j => capL j.val, BGS_EL, BGS_CWL⟩

private def swEval (sh : BgsShape) : Nat → Nat → Nat → Nat
  | 0, _, rem => if rem = 0 then 1 else 0
  | k + 1, i, rem =>
    if h : i < sh.m then
      let lim := min (sh.caps ⟨i, h⟩) rem
      ((List.range (lim + 1)).map (fun d => swEval sh k (i + 1) (rem - d))).sum
    else
      if rem = 0 then 1 else 0

private theorem sw_eq_swEval (sh : BgsShape) :
    ∀ k i rem, i + k = sh.m → sw sh i rem = swEval sh k i rem := by
  intro k
  induction k with
  | zero =>
    intro i rem hik
    rw [sw_ge sh (by omega), swEval]
  | succ k ih =>
    intro i rem hik
    have hi : i < sh.m := by omega
    rw [sw_lt sh hi, swEval, dif_pos hi]
    rw [← List.sum_toFinset _ (List.nodup_range)]
    simp only [List.toFinset_range]
    apply Finset.sum_congr rfl
    intro d _
    exact ih (i + 1) (rem - d) (by omega)

theorem sw_shape0 : sw shape0 0 shape0.E = BGS_CW0 := by
  rw [sw_eq_swEval shape0 4 0 shape0.E rfl]; decide

theorem sw_shapeM : sw shapeM 0 shapeM.E = BGS_CWM := by
  rw [sw_eq_swEval shapeM 4 0 shapeM.E rfl]; decide

theorem sw_shapeL : sw shapeL 0 shapeL.E = BGS_CWL := by
  rw [sw_eq_swEval shapeL 3 0 shapeL.E rfl]; decide

/-! ### Weighted Codeword Law: Cumulative Table & Fibered Rank Map (port of the WLAW gate `M1WLaw.Rank`)

Rounds `0..10` draw a RANK `rk < Wt` and map it to a codeword through a cumulative table of rank
multiplicities `W : ValidCW sh → ℕ` (`BGS_N0` ranks over `BGS_CW0` round-0 words, `BGS_NM` ranks over
`BGS_CWM` middle words; words of weight `0` are allowed). The terminal round stays uniform (`rk11 < BGS_NL`).
- `cumW W k = ∑_{i<k} W i` is the cumulative table, `idxOfRank` the interval lookup and
  `idxOfRank_eq_iff` the machine interface (`cumW i ≤ r < cumW (i+1)`; zero-weight words have empty
  intervals and are never returned);
- `wLex sh W i = W (unrankCW sh i)` lists the weights in lexicographic rank order, `wTot sh W = ∑ i, wLex sh W i`;
- `wordOfRank sh W = unrankCW sh ∘ idxOfRank (wLex sh W)`, fiber card `= W w` (`card_wordOfRank_fiber`);
- `rankSigmaEquiv : Fin (wTot sh W) ≃ Σ w, Fin (W w)` replaces the retired uniform `r0WordEquiv` /
  `rMWordEquiv`; `rLWordEquiv` stays (uniform terminal round);
- `sum_wordOfRank` / `sum_pi_wordOfRank`: rank sums are `W`-weighted word sums (the `umean` forms are
  one-line corollaries in the `OccFirewall.umean` consumers);
- `wordOfRank_one`: at `W ≡ 1` the map is `unrankCW` after the rank cast.
-/

/-- Fiber sum: a sum along `φ` is the fiber-card weighted sum. -/
theorem sum_comp_eq_sum_card_fiber {R S M : Type*} [Fintype R] [Fintype S] [DecidableEq S]
    [AddCommMonoid M] (φ : R → S) (g : S → M) :
    ∑ r, g (φ r) = ∑ s, (Finset.univ.filter (fun r => φ r = s)).card • g s := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ => Finset.mem_univ _) (fun r => g (φ r))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]

/-- Fiber of a coordinatewise map on tuples is the product of the fibers. -/
theorem card_pi_fiber {I R S : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq S]
    (φ : R → S) (ws : I → S) :
    (Finset.univ.filter (fun rs : I → R => (fun i => φ (rs i)) = ws)).card =
      ∏ i, (Finset.univ.filter (fun r => φ r = ws i)).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext rs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]

section WeightedGeneric
variable {n : ℕ} (W : Fin n → ℕ)

/-- `W` extended by `0` to `ℕ`. -/
def wAt (k : ℕ) : ℕ := if h : k < n then W ⟨k, h⟩ else 0

/-- Cumulative table `cumW W k = ∑_{i < k} W i` (the table the machine searches). -/
def cumW (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, wAt W i

theorem cumW_succ (k : ℕ) : cumW W (k + 1) = cumW W k + wAt W k := by
  simp [cumW, Finset.sum_range_succ]

theorem cumW_mono {a b : ℕ} (h : a ≤ b) : cumW W a ≤ cumW W b := by
  unfold cumW
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

/-- Rank ↔ (index, offset): rank `r = cumW W i + j` with `j < W i` (`rankSigma_symm_val`). -/
def rankSigma : Fin (∑ i, W i) ≃ Σ i : Fin n, Fin (W i) := finSigmaFinEquiv.symm

/-- Index of the cumulative interval containing rank `r`. -/
def idxOfRank (r : Fin (∑ i, W i)) : Fin n := (rankSigma W r).1

theorem rankSigma_symm_val (i : Fin n) (j : Fin (W i)) :
    (((rankSigma W).symm ⟨i, j⟩ : Fin (∑ i, W i)) : ℕ) = cumW W i.val + j.val := by
  simp only [rankSigma, Equiv.symm_symm, finSigmaFinEquiv_apply]
  congr 1
  rw [cumW, ← Fin.sum_univ_eq_sum_range (fun k => wAt W k) i.val]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val < n := lt_of_lt_of_le k.isLt i.isLt.le
  simp [wAt, hk, Fin.castLE]

theorem wAt_fin (i : Fin n) : wAt W i.val = W i := by simp [wAt, i.isLt]

/-- Machine interface, existence half: `cumW (idx r) ≤ r < cumW (idx r + 1)`. -/
theorem idxOfRank_spec (r : Fin (∑ i, W i)) :
    cumW W (idxOfRank W r).val ≤ r.val ∧ r.val < cumW W ((idxOfRank W r).val + 1) := by
  have hr : (rankSigma W).symm (rankSigma W r) = r := Equiv.symm_apply_apply _ _
  have hv := rankSigma_symm_val W (rankSigma W r).1 (rankSigma W r).2
  rw [hr] at hv
  have hj := (rankSigma W r).2.isLt
  rw [cumW_succ, wAt_fin]
  unfold idxOfRank
  omega

/-- **Machine interface**: `idxOfRank W r = i ↔ cumW W i ≤ r < cumW W (i+1)` (unique interval). -/
theorem idxOfRank_eq_iff (r : Fin (∑ i, W i)) (i : Fin n) :
    idxOfRank W r = i ↔ cumW W i.val ≤ r.val ∧ r.val < cumW W (i.val + 1) := by
  constructor
  · rintro rfl; exact idxOfRank_spec W r
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := idxOfRank_spec W r
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := cumW_mono W (show (idxOfRank W r).val + 1 ≤ i.val by omega)
      omega
    · have := cumW_mono W (show i.val + 1 ≤ (idxOfRank W r).val by omega)
      omega

/-- Sum over ranks = `W`-weighted sum over indices. -/
theorem sum_idxOfRank {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ r, f (idxOfRank W r) = ∑ i, W i • f i := by
  unfold idxOfRank
  rw [Equiv.sum_comp (rankSigma W) (fun s => f s.1), Fintype.sum_sigma]
  simp

/-- Fiber card of the interval lookup is the multiplicity. -/
theorem card_idxOfRank_fiber (i : Fin n) :
    (Finset.univ.filter (fun r => idxOfRank W r = i)).card = W i := by
  rw [Finset.card_filter, sum_idxOfRank W (fun i' => if i' = i then 1 else 0)]
  simp

end WeightedGeneric

section WeightedCodeWord
variable (sh : BgsShape) (W : ValidCW sh → ℕ)

/-- Weights in rank (`unrankCW`, lexicographic) order. -/
def wLex : Fin (sw sh 0 sh.E) → ℕ := fun i => W (unrankCW sh i)

/-- Rank-domain size `Wt` (`BGS_N0` for round `0`, `BGS_NM` for the middle rounds). -/
abbrev wTot : ℕ := ∑ i, wLex sh W i

theorem unrankCWEquiv_apply (i : Fin (sw sh 0 sh.E)) : unrankCWEquiv sh i = unrankCW sh i := by
  simp [unrankCWEquiv]

theorem wTot_eq_sum : wTot sh W = ∑ w, W w := by
  unfold wTot wLex
  rw [← Equiv.sum_comp (unrankCWEquiv sh) W]
  simp [unrankCWEquiv_apply]

/-- The fibered rank-to-word map (cumulative-table lookup, then lexicographic unrank). -/
def wordOfRank (r : Fin (wTot sh W)) : ValidCW sh := unrankCW sh (idxOfRank (wLex sh W) r)

/-- Sum over ranks = `W`-weighted sum over codewords. -/
theorem sum_wordOfRank {M : Type*} [AddCommMonoid M] (f : ValidCW sh → M) :
    ∑ r, f (wordOfRank sh W r) = ∑ w, W w • f w := by
  unfold wordOfRank
  rw [sum_idxOfRank (wLex sh W) (fun i => f (unrankCW sh i))]
  rw [← Equiv.sum_comp (unrankCWEquiv sh) (fun w => W w • f w)]
  simp [unrankCWEquiv_apply, wLex]

/-- **Fiber card = multiplicity** (uniform fiber under rank multiplicities, word level). -/
theorem card_wordOfRank_fiber (w : ValidCW sh) :
    (Finset.univ.filter (fun r => wordOfRank sh W r = w)).card = W w := by
  classical
  rw [Finset.card_filter, sum_wordOfRank sh W (fun w' => if w' = w then 1 else 0)]
  simp

theorem wLex_eq (i : Fin (sw sh 0 sh.E)) : wLex sh W i = W (unrankCWEquiv sh i) := by
  rw [unrankCWEquiv_apply]; rfl

/-- The equivalence consumers use in place of the retired `r0WordEquiv` / `rMWordEquiv`. -/
noncomputable def rankSigmaEquiv : Fin (wTot sh W) ≃ Σ w : ValidCW sh, Fin (W w) :=
  (rankSigma (wLex sh W)).trans
    ((Equiv.sigmaCongrRight fun i => finCongr (wLex_eq sh W i)).trans
      (Equiv.sigmaCongrLeft (β := fun w => Fin (W w)) (unrankCWEquiv sh)))

theorem rankSigmaEquiv_fst (r : Fin (wTot sh W)) :
    (rankSigmaEquiv sh W r).1 = wordOfRank sh W r := by
  unfold rankSigmaEquiv wordOfRank idxOfRank
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  generalize rankSigma (wLex sh W) r = s
  obtain ⟨i, j⟩ := s
  simp [unrankCWEquiv_apply]

/-- Transfer for rank tuples (the `H` / `O` populations): product weights. -/
theorem sum_pi_wordOfRank {I : Type*} [Fintype I] [DecidableEq I] {M : Type*} [CommSemiring M]
    (g : (I → ValidCW sh) → M) :
    ∑ rs : I → Fin (wTot sh W), g (fun i => wordOfRank sh W (rs i)) =
      ∑ ws : I → ValidCW sh, (∏ i, (W (ws i) : M)) * g ws := by
  classical
  rw [sum_comp_eq_sum_card_fiber (fun rs : I → Fin (wTot sh W) => fun i => wordOfRank sh W (rs i)) g]
  refine Finset.sum_congr rfl fun ws _ => ?_
  rw [card_pi_fiber (wordOfRank sh W) ws, nsmul_eq_mul]
  simp [card_wordOfRank_fiber]

end WeightedCodeWord

section WeightedOne
variable (sh : BgsShape)

theorem cumW_one {n : ℕ} (k : ℕ) (hk : k ≤ n) : cumW (fun _ : Fin n => 1) k = k := by
  unfold cumW
  rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
    have : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    simp [wAt, this])]
  simp

theorem wTot_one : wTot sh (fun _ => 1) = sw sh 0 sh.E := by
  simp [wTot, wLex]

/-- At `W ≡ 1`, `wordOfRank` is `unrankCW` (after the rank cast). -/
theorem wordOfRank_one (r : Fin (wTot sh (fun _ => 1))) :
    wordOfRank sh (fun _ => 1) r = unrankCW sh (r.cast (wTot_one sh)) := by
  unfold wordOfRank
  congr 1
  have hr : r.val < sw sh 0 sh.E := lt_of_lt_of_eq r.isLt (wTot_one sh)
  have e1 : cumW (wLex sh (fun _ => 1)) r.val = r.val :=
    cumW_one (n := sw sh 0 sh.E) r.val hr.le
  have e2 : cumW (wLex sh (fun _ => 1)) (r.val + 1) = r.val + 1 :=
    cumW_one (n := sw sh 0 sh.E) (r.val + 1) hr
  have h := (idxOfRank_eq_iff (wLex sh (fun _ => 1)) r ⟨r.val, hr⟩).mpr (by
    show cumW (wLex sh (fun _ => 1)) r.val ≤ r.val ∧ r.val < cumW (wLex sh (fun _ => 1)) (r.val + 1)
    rw [e1, e2]; omega)
  rw [h]; rfl

end WeightedOne

/-! ### List-Level Cumulative Lookup (`cumIdx`): the machine search, linked to `idxOfRank` -/

/-- Cumulative-table lookup on a weight list: the unique `i` with `cum[i] ≤ r < cum[i+1]`, where
    `cum[i] = (L.take i).sum` (`cumIdx_spec`). Zero-weight entries are skipped. -/
def cumIdx : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, r => if r < w then 0 else cumIdx ws (r - w) + 1

theorem cumIdx_spec : ∀ (L : List Nat) (r : Nat), r < L.sum →
    cumIdx L r < L.length ∧ (L.take (cumIdx L r)).sum ≤ r ∧ r < (L.take (cumIdx L r + 1)).sum
  | [], r, h => by simp at h
  | w :: ws, r, h => by
    by_cases hw : r < w
    · simp [cumIdx, hw]
    · have h' : r - w < ws.sum := by simp only [List.sum_cons] at h; omega
      obtain ⟨h1, h2, h3⟩ := cumIdx_spec ws (r - w) h'
      simp only [cumIdx, hw, if_false, List.length_cons, List.take_succ_cons, List.sum_cons]
      omega

/-- Uniqueness: `cumIdx L r = i ↔ cum[i] ≤ r < cum[i+1]` (for `r < L.sum`). -/
theorem cumIdx_eq_iff (L : List Nat) {r : Nat} (hr : r < L.sum) (i : Nat) :
    cumIdx L r = i ↔ (L.take i).sum ≤ r ∧ r < (L.take (i + 1)).sum := by
  obtain ⟨_, g1, g2⟩ := cumIdx_spec L r hr
  have hmono : ∀ a b, a ≤ b → (L.take a).sum ≤ (L.take b).sum := by
    intro a b hab
    rw [← List.take_append_drop a (L.take b), List.take_take, Nat.min_eq_left hab, List.sum_append]
    exact Nat.le_add_right _ _
  constructor
  · rintro rfl; exact ⟨g1, g2⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hmono (cumIdx L r + 1) i (by omega)
      omega
    · have := hmono (i + 1) (cumIdx L r) (by omega)
      omega

theorem sum_range_getD_eq_take : ∀ (L : List Nat) (k : Nat),
    ∑ i ∈ Finset.range k, L.getD i 0 = (L.take k).sum
  | [], k => by simp
  | _ :: _, 0 => by simp
  | x :: xs, k + 1 => by
    rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD_eq_take xs k, Nat.add_comm]

/-- The cumulative table of a list-backed weight vector is the prefix sum of the list. -/
theorem cumW_eq_take {n : ℕ} (W : Fin n → ℕ) (L : List Nat) (hW : ∀ i : Fin n, W i = L.getD i.val 0)
    (hn : L.length ≤ n) (k : ℕ) : cumW W k = (L.take k).sum := by
  rw [← sum_range_getD_eq_take]
  unfold cumW
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wAt
  split
  · rename_i h; rw [hW]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

theorem sum_eq_cumW {n : ℕ} (W : Fin n → ℕ) : ∑ i, W i = cumW W n := by
  unfold cumW
  rw [← Fin.sum_univ_eq_sum_range (fun k => wAt W k) n]
  exact Finset.sum_congr rfl fun i _ => (wAt_fin W i).symm

/-- `cumIdx` (list search) computes `idxOfRank` (interval lookup) on a list-backed weight vector. -/
theorem cumIdx_eq_idxOfRank {n : ℕ} (W : Fin n → ℕ) (L : List Nat)
    (hW : ∀ i : Fin n, W i = L.getD i.val 0) (hn : L.length = n) (r : Fin (∑ i, W i)) :
    cumIdx L r.val = (idxOfRank W r).val := by
  have hsum : (∑ i, W i) = L.sum := by
    rw [sum_eq_cumW, cumW_eq_take W L hW hn.le, List.take_of_length_le hn.le]
  obtain ⟨h1, h2, h3⟩ := cumIdx_spec L r.val (lt_of_lt_of_eq r.isLt hsum)
  have hi : cumIdx L r.val < n := hn ▸ h1
  have heq := (idxOfRank_eq_iff W r ⟨cumIdx L r.val, hi⟩).mpr
    ⟨by rw [cumW_eq_take W L hW hn.le]; exact h2, by rw [cumW_eq_take W L hW hn.le]; exact h3⟩
  exact (congrArg Fin.val heq).symm

/-! ### Codeword Rank, List-Backed Weights, Round Unrankers Through the Cumulative Table

Row weights `BGS_W0_LEX` / `BGS_WM_LEX` (= `OccLocalWCut0.wt0` / `OccLocalWCutM.wtM`) list one multiplicity per codeword in lexicographic
order (`enumCW4` order = `unrankRec` order: order lemma below). A codeword's weight is the entry at
its lexicographic rank `cwRank` (`rankRec`). `r0Digit` / `rMDigit` / `unrank0` / `unrankM` keep their
names and now unrank the cumulative-table index `idx0 rk` / `idxM rk` (`cumIdx`); `unrank0 rk` and
`r0Digit rk` still agree definitionally (`unrank0_getD`), so `roundDigits` consumers keep their text.
-/

/-- Canonical row weight lists (ONE literal: `OccLocalWCut0.wt0` / `OccLocalWCutM.wtM` / `OccLocalWCutL.wtL`,
    import-free data files in `enumCW4`/`enumCW3` order); the cumulative tables, the rank map and the local-table
    certificates all read them. -/
abbrev BGS_W0_LEX : List Nat := OccLocalWCut0.wt0
abbrev BGS_WM_LEX : List Nat := OccLocalWCutM.wtM
abbrev BGS_WL_LEX : List Nat := OccLocalWCutL.wtL

theorem bgs_weights_check :
    BGS_W0_LEX.length = BGS_CW0 ∧ BGS_W0_LEX.sum = BGS_N0 ∧
    BGS_WM_LEX.length = BGS_CWM ∧ BGS_WM_LEX.sum = BGS_NM ∧
    BGS_WL_LEX.length = BGS_CWL ∧ BGS_WL_LEX.sum = BGS_NL := by
  decide +kernel

/-- Digit list of a codeword. -/
def cwDigits {sh : BgsShape} (w : ValidCW sh) : List Nat := List.ofFn fun j => (w.val j).val

/-- Lexicographic rank of a codeword (`rankRec`); inverse of `unrankCW` (`cwRank_unrankCW`). -/
def cwRank (sh : BgsShape) (w : ValidCW sh) : Nat := rankRec sh 0 sh.E (cwDigits w)

theorem cwDigits_unrankCW (sh : BgsShape) (i : Fin (sw sh 0 sh.E)) :
    cwDigits (unrankCW sh i) = unrankRec sh 0 sh.E i.val := by
  have hspec := by simpa [Nat.sub_self] using unrankRec_spec sh sh.m le_rfl sh.E i.val (by rw [Nat.sub_self]; exact i.isLt)
  have hlen : (unrankRec sh 0 sh.E i.val).length = sh.m := hspec.1
  apply List.ext_getElem
  · simp [cwDigits, hlen]
  · intro k h1 h2
    simp only [cwDigits, List.getElem_ofFn]
    simp only [unrankCW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem cwRank_unrankCW (sh : BgsShape) (i : Fin (sw sh 0 sh.E)) :
    cwRank sh (unrankCW sh i) = i.val := by
  unfold cwRank
  rw [cwDigits_unrankCW]
  have hspec := by simpa [Nat.sub_self] using unrankRec_spec sh sh.m le_rfl sh.E i.val (by rw [Nat.sub_self]; exact i.isLt)
  exact hspec.2.2.2

/-- Weight of a digit list under a literal weight list: the entry at its lexicographic rank. -/
def bgsWeight (sh : BgsShape) (L : List Nat) (d : List Nat) : Nat := L.getD (rankRec sh 0 sh.E d) 0

/-- Round-0 rank multiplicity of a codeword (`BGS_W0_LEX`, total `BGS_N0`). -/
def bgsW0 (w : ValidCW shape0) : ℕ := bgsWeight shape0 BGS_W0_LEX (cwDigits w)

/-- Middle-round rank multiplicity of a codeword (`BGS_WM_LEX`, total `BGS_NM`). -/
def bgsWM (w : ValidCW shapeM) : ℕ := bgsWeight shapeM BGS_WM_LEX (cwDigits w)

/-- Terminal round-11 rank multiplicity of a codeword (`BGS_WL_LEX`, total `BGS_NL`). -/
def bgsWL (w : ValidCW shapeL) : ℕ := bgsWeight shapeL BGS_WL_LEX (cwDigits w)

theorem wLex_bgsWeight (sh : BgsShape) (L : List Nat) (i : Fin (sw sh 0 sh.E)) :
    wLex sh (fun w => bgsWeight sh L (cwDigits w)) i = L.getD i.val 0 := by
  show L.getD (cwRank sh (unrankCW sh i)) 0 = L.getD i.val 0
  rw [cwRank_unrankCW]

theorem wLex_bgsW0 (i : Fin (sw shape0 0 shape0.E)) : wLex shape0 bgsW0 i = BGS_W0_LEX.getD i.val 0 :=
  wLex_bgsWeight shape0 BGS_W0_LEX i

theorem wLex_bgsWM (i : Fin (sw shapeM 0 shapeM.E)) : wLex shapeM bgsWM i = BGS_WM_LEX.getD i.val 0 :=
  wLex_bgsWeight shapeM BGS_WM_LEX i

theorem wLex_bgsWL (i : Fin (sw shapeL 0 shapeL.E)) : wLex shapeL bgsWL i = BGS_WL_LEX.getD i.val 0 :=
  wLex_bgsWeight shapeL BGS_WL_LEX i

theorem wTot_bgsWeight (sh : BgsShape) (L : List Nat) (hn : L.length = sw sh 0 sh.E) :
    wTot sh (fun w => bgsWeight sh L (cwDigits w)) = L.sum := by
  rw [wTot, sum_eq_cumW, cumW_eq_take _ L (fun i => wLex_bgsWeight sh L i) hn.le,
    List.take_of_length_le hn.le]

theorem wTot_bgsW0 : wTot shape0 bgsW0 = BGS_N0 := by
  rw [show bgsW0 = fun w => bgsWeight shape0 BGS_W0_LEX (cwDigits w) from rfl,
    wTot_bgsWeight shape0 BGS_W0_LEX (by rw [sw_shape0]; exact bgs_weights_check.1)]
  exact bgs_weights_check.2.1

theorem wTot_bgsWM : wTot shapeM bgsWM = BGS_NM := by
  rw [show bgsWM = fun w => bgsWeight shapeM BGS_WM_LEX (cwDigits w) from rfl,
    wTot_bgsWeight shapeM BGS_WM_LEX (by rw [sw_shapeM]; exact bgs_weights_check.2.2.1)]
  exact bgs_weights_check.2.2.2.1

theorem wTot_bgsWL : wTot shapeL bgsWL = BGS_NL := by
  rw [show bgsWL = fun w => bgsWeight shapeL BGS_WL_LEX (cwDigits w) from rfl,
    wTot_bgsWeight shapeL BGS_WL_LEX (by rw [sw_shapeL]; exact bgs_weights_check.2.2.2.2.1)]
  exact bgs_weights_check.2.2.2.2.2

/-- Round-0 codeword index of rank `rk` (the machine's cumulative-table search). -/
def idx0 (rk : Nat) : Nat := cumIdx BGS_W0_LEX rk

/-- Middle-round codeword index of rank `rk` (the machine's cumulative-table search). -/
def idxM (rk : Nat) : Nat := cumIdx BGS_WM_LEX rk

/-- Round-11 codeword index of rank `rk` (the machine's cumulative-table search). -/
def idxL (rk : Nat) : Nat := cumIdx BGS_WL_LEX rk

theorem idx0_eq_idxOfRank (rk : Fin BGS_N0) :
    idx0 rk.val = (idxOfRank (wLex shape0 bgsW0) (rk.cast wTot_bgsW0.symm)).val :=
  cumIdx_eq_idxOfRank (wLex shape0 bgsW0) BGS_W0_LEX (fun i => wLex_bgsW0 i)
    (by rw [sw_shape0]; exact bgs_weights_check.1) (rk.cast wTot_bgsW0.symm)

theorem idxM_eq_idxOfRank (rk : Fin BGS_NM) :
    idxM rk.val = (idxOfRank (wLex shapeM bgsWM) (rk.cast wTot_bgsWM.symm)).val :=
  cumIdx_eq_idxOfRank (wLex shapeM bgsWM) BGS_WM_LEX (fun i => wLex_bgsWM i)
    (by rw [sw_shapeM]; exact bgs_weights_check.2.2.1) (rk.cast wTot_bgsWM.symm)

theorem idxL_eq_idxOfRank (rk : Fin BGS_NL) :
    idxL rk.val = (idxOfRank (wLex shapeL bgsWL) (rk.cast wTot_bgsWL.symm)).val :=
  cumIdx_eq_idxOfRank (wLex shapeL bgsWL) BGS_WL_LEX (fun i => wLex_bgsWL i)
    (by rw [sw_shapeL]; exact bgs_weights_check.2.2.2.2.1) (rk.cast wTot_bgsWL.symm)

theorem idx0_lt (rk : Fin BGS_N0) : idx0 rk.val < sw shape0 0 shape0.E := by
  rw [idx0_eq_idxOfRank]; exact (idxOfRank _ _).isLt

theorem idxM_lt (rk : Fin BGS_NM) : idxM rk.val < sw shapeM 0 shapeM.E := by
  rw [idxM_eq_idxOfRank]; exact (idxOfRank _ _).isLt

theorem idxL_lt (rk : Fin BGS_NL) : idxL rk.val < sw shapeL 0 shapeL.E := by
  rw [idxL_eq_idxOfRank]; exact (idxOfRank _ _).isLt

/-- Round-0 codeword of rank `rk < BGS_N0`: cumulative-table index, then lexicographic unrank. -/
def r0Word (rk : Fin BGS_N0) : ValidCW shape0 := unrankCW shape0 ⟨idx0 rk.val, idx0_lt rk⟩

/-- Middle-round codeword of rank `rk < BGS_NM`: cumulative-table index, then lexicographic unrank. -/
def rMWord (rk : Fin BGS_NM) : ValidCW shapeM := unrankCW shapeM ⟨idxM rk.val, idxM_lt rk⟩

/-- Round-11 codeword of rank `rk < BGS_NL`: cumulative-table index, then lexicographic unrank. -/
def rLWord (rk : Fin BGS_NL) : ValidCW shapeL := unrankCW shapeL ⟨idxL rk.val, idxL_lt rk⟩

theorem r0Word_eq_wordOfRank (rk : Fin BGS_N0) :
    r0Word rk = wordOfRank shape0 bgsW0 (rk.cast wTot_bgsW0.symm) := by
  unfold r0Word wordOfRank; congr 1; exact Fin.ext (idx0_eq_idxOfRank rk)

theorem rMWord_eq_wordOfRank (rk : Fin BGS_NM) :
    rMWord rk = wordOfRank shapeM bgsWM (rk.cast wTot_bgsWM.symm) := by
  unfold rMWord wordOfRank; congr 1; exact Fin.ext (idxM_eq_idxOfRank rk)

theorem rLWord_eq_wordOfRank (rk : Fin BGS_NL) :
    rLWord rk = wordOfRank shapeL bgsWL (rk.cast wTot_bgsWL.symm) := by
  unfold rLWord wordOfRank; congr 1; exact Fin.ext (idxL_eq_idxOfRank rk)

/-- Round-11 rank sum = `bgsWL`-weighted sum over `ValidCW shapeL`. -/
theorem sum_rLWord {M : Type*} [AddCommMonoid M] (f : ValidCW shapeL → M) :
    ∑ rk : Fin BGS_NL, f (rLWord rk) = ∑ w : ValidCW shapeL, bgsWL w • f w := by
  rw [← sum_wordOfRank shapeL bgsWL f]
  refine Finset.sum_bij (fun rk _ => rk.cast wTot_bgsWL.symm)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun r _ => ⟨r.cast wTot_bgsWL, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun rk _ => by rw [rLWord_eq_wordOfRank])

/-- Round-0 rank fiber: `bgsW0 w` ranks map to `w` (weighted law at the digest level). -/
theorem card_r0Word_fiber (w : ValidCW shape0) :
    (Finset.univ.filter (fun rk : Fin BGS_N0 => r0Word rk = w)).card = bgsW0 w := by
  rw [← card_wordOfRank_fiber shape0 bgsW0 w]
  refine Finset.card_bij (fun rk _ => rk.cast wTot_bgsW0.symm) ?_ ?_ ?_
  · intro rk hrk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrk ⊢
    rw [← r0Word_eq_wordOfRank]; exact hrk
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r hr
    refine ⟨r.cast wTot_bgsW0, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [r0Word_eq_wordOfRank]; exact hr

/-- Middle-round rank fiber: `bgsWM w` ranks map to `w`. -/
theorem card_rMWord_fiber (w : ValidCW shapeM) :
    (Finset.univ.filter (fun rk : Fin BGS_NM => rMWord rk = w)).card = bgsWM w := by
  rw [← card_wordOfRank_fiber shapeM bgsWM w]
  refine Finset.card_bij (fun rk _ => rk.cast wTot_bgsWM.symm) ?_ ?_ ?_
  · intro rk hrk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrk ⊢
    rw [← rMWord_eq_wordOfRank]; exact hrk
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r hr
    refine ⟨r.cast wTot_bgsWM, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [rMWord_eq_wordOfRank]; exact hr

/-- Round-11 rank fiber: `bgsWL w` ranks map to `w`. -/
theorem card_rLWord_fiber (w : ValidCW shapeL) :
    (Finset.univ.filter (fun rk : Fin BGS_NL => rLWord rk = w)).card = bgsWL w := by
  rw [← card_wordOfRank_fiber shapeL bgsWL w]
  refine Finset.card_bij (fun rk _ => rk.cast wTot_bgsWL.symm) ?_ ?_ ?_
  · intro rk hrk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrk ⊢
    rw [← rLWord_eq_wordOfRank]; exact hrk
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r hr
    refine ⟨r.cast wTot_bgsWL, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [rLWord_eq_wordOfRank]; exact hr

/-- Unranked digit `j` of round `0`, `1..10`, or `11` (all through cumulative tables). -/
def r0Digit (rk : Fin BGS_N0) (j : Fin 4) : Nat := ((r0Word rk).val j).val

def rMDigit (rk : Fin BGS_NM) (j : Fin 4) : Nat := ((rMWord rk).val j).val

def rLDigit (rk : Fin BGS_NL) (j : Fin 3) : Nat := ((rLWord rk).val j).val

/-- List-valued unrankers matching `wave3_ref.c` `round_digits` (all rounds `0..11`: cumulative-table
    index `idx0` / `idxM` / `idxL` first, then lexicographic unrank). -/
def unrank0 (rk : Nat) : List Nat := unrankRec shape0 0 BGS_E0 (idx0 rk)
def unrankM (rk : Nat) : List Nat := unrankRec shapeM 0 BGS_EM (idxM rk)
def unrankL (rk : Nat) : List Nat := unrankRec shapeL 0 BGS_EL (idxL rk)

/-- `unrank0` / `r0Digit`, `unrankM` / `rMDigit`, `unrankL` / `rLDigit` agree definitionally. -/
theorem unrank0_getD (rk : Fin BGS_N0) (j : Fin 4) : (unrank0 rk.val).getD j.val 0 = r0Digit rk j := rfl

theorem unrankM_getD (rk : Fin BGS_NM) (j : Fin 4) : (unrankM rk.val).getD j.val 0 = rMDigit rk j := rfl

theorem unrankL_getD (rk : Fin BGS_NL) (j : Fin 3) : (unrankL rk.val).getD j.val 0 = rLDigit rk j := rfl

theorem r0Digit_le (rk : Fin BGS_N0) (j : Fin 4) : r0Digit rk j ≤ cap0 j.val :=
  (r0Word rk).property.1 j

theorem r0Digit_sum (rk : Fin BGS_N0) : ∑ j : Fin 4, r0Digit rk j = BGS_E0 :=
  (r0Word rk).property.2

theorem rMDigit_le (rk : Fin BGS_NM) (j : Fin 4) : rMDigit rk j ≤ capM j.val :=
  (rMWord rk).property.1 j

theorem rMDigit_sum (rk : Fin BGS_NM) : ∑ j : Fin 4, rMDigit rk j = BGS_EM :=
  (rMWord rk).property.2

theorem rLDigit_le (rk : Fin BGS_NL) (j : Fin 3) : rLDigit rk j ≤ capL j.val :=
  (rLWord rk).property.1 j

theorem rLDigit_sum (rk : Fin BGS_NL) : ∑ j : Fin 3, rLDigit rk j = BGS_EL :=
  (rLWord rk).property.2

/-! ### Order Lemma: `enumCW4` Order (literal / designer order) = `unrankRec` (Lexicographic Rank) Order

`unrankRec` / `sw` are well-founded, so the kernel check runs on structural copies
(`unrankEval` / `swEval`), proved equal to the originals first. `enumCW4L` is a verbatim copy of
`OccLocal.enumCW4` (`BgsCode` cannot import `OccLocal`; the two agree by `rfl`). The statements read
the caps and targets from `Params`, so they re-check at any row. -/

/-- Verbatim copy of `OccLocal.enumCW4`. -/
def enumCW4L (c0 c1 c2 c3 E : Nat) : List (List Nat) :=
  (List.range (min c0 E + 1)).flatMap fun d0 =>
    (List.range (min c1 (E - d0) + 1)).flatMap fun d1 =>
      (List.range (min c2 (E - d0 - d1) + 1)).flatMap fun d2 =>
        let d3 := E - d0 - d1 - d2
        if d3 ≤ c3 then [[d0, d1, d2, d3]] else []

/-- Verbatim copy of `OccLocal.enumCW3`. -/
def enumCW3L (c0 c1 c2 E : Nat) : List (List Nat) :=
  (List.range (min c0 E + 1)).flatMap fun d0 =>
    (List.range (min c1 (E - d0) + 1)).flatMap fun d1 =>
      let d2 := E - d0 - d1
      if d2 ≤ c2 then [[d0, d1, d2]] else []

private def unrankDigitEval (sh : BgsShape) (k i rem r d : Nat) : Nat → Nat × Nat
  | 0 => (d, r)
  | fuel + 1 =>
    let cnt := swEval sh k (i + 1) (rem - d)
    if r < cnt then (d, r)
    else unrankDigitEval sh k i rem (r - cnt) (d + 1) fuel

private def unrankEval (sh : BgsShape) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | k + 1, i, rem, r =>
    if h : i < sh.m then
      let lim := min (sh.caps ⟨i, h⟩) rem
      let p := unrankDigitEval sh k i rem r 0 (lim + 1)
      p.1 :: unrankEval sh k (i + 1) (rem - p.1) p.2
    else []

private theorem unrankDigit_eq_eval (sh : BgsShape) (k i rem : Nat) (hik : i + 1 + k = sh.m) :
    ∀ (fuel r d : Nat), unrankDigit sh i rem r d fuel = unrankDigitEval sh k i rem r d fuel := by
  intro fuel
  induction fuel with
  | zero => intro r d; rfl
  | succ fuel ih =>
    intro r d
    simp only [unrankDigit, unrankDigitEval, sw_eq_swEval sh k (i + 1) (rem - d) hik]
    split
    · rfl
    · exact ih _ _

private theorem unrankRec_eq_eval (sh : BgsShape) :
    ∀ (k i rem r : Nat), i + k = sh.m → unrankRec sh i rem r = unrankEval sh k i rem r := by
  intro k
  induction k with
  | zero =>
    intro i rem r hik
    rw [unrankRec, dif_neg (by omega)]; rfl
  | succ k ih =>
    intro i rem r hik
    have hi : i < sh.m := by omega
    rw [unrankRec, dif_pos hi]
    simp only [unrankEval, dif_pos hi]
    rw [unrankDigit_eq_eval sh k i rem (by omega)]
    rw [ih (i + 1) _ _ (by omega)]

theorem unrankRec_enum_shape0 :
    (List.range BGS_CW0).map (unrankRec shape0 0 BGS_E0) =
      enumCW4L (cap0 0) (cap0 1) (cap0 2) (cap0 3) BGS_E0 := by
  rw [List.map_congr_left (fun r _ => unrankRec_eq_eval shape0 4 0 BGS_E0 r rfl)]
  decide +kernel

theorem unrankRec_enum_shapeM :
    (List.range BGS_CWM).map (unrankRec shapeM 0 BGS_EM) =
      enumCW4L (capM 0) (capM 1) (capM 2) (capM 3) BGS_EM := by
  rw [List.map_congr_left (fun r _ => unrankRec_eq_eval shapeM 4 0 BGS_EM r rfl)]
  decide +kernel

theorem unrankRec_enum_shapeL :
    (List.range BGS_CWL).map (unrankRec shapeL 0 BGS_EL) =
      enumCW3L (capL 0) (capL 1) (capL 2) BGS_EL := by
  rw [List.map_congr_left (fun r _ => unrankRec_eq_eval shapeL 3 0 BGS_EL r rfl)]
  decide +kernel

private theorem map_range_getD (L : List Nat) : (List.range L.length).map (fun i => L.getD i 0) = L := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem rank_unrank_lt (sh : BgsShape) {r : Nat} (hr : r < sw sh 0 sh.E) :
    rankRec sh 0 sh.E (unrankRec sh 0 sh.E r) = r := by
  have hspec := by simpa [Nat.sub_self] using unrankRec_spec sh sh.m le_rfl sh.E r (by rw [Nat.sub_self]; exact hr)
  exact hspec.2.2.2

/-- **Order lemma, weight form (round 0)**: the weight of the `k`-th `enumCW4` word is `BGS_W0_LEX[k]`,
    i.e. the literal weights are listed in `enumCW4` order. -/
theorem bgsWeight_enum_shape0 :
    (enumCW4L (cap0 0) (cap0 1) (cap0 2) (cap0 3) BGS_E0).map (bgsWeight shape0 BGS_W0_LEX) = BGS_W0_LEX := by
  rw [← unrankRec_enum_shape0, List.map_map]
  conv_rhs => rw [← map_range_getD BGS_W0_LEX]
  rw [show BGS_W0_LEX.length = BGS_CW0 from bgs_weights_check.1]
  apply List.map_congr_left
  intro r hr
  have hr' : r < sw shape0 0 shape0.E := by rw [sw_shape0]; exact List.mem_range.mp hr
  show BGS_W0_LEX.getD (rankRec shape0 0 shape0.E (unrankRec shape0 0 BGS_E0 r)) 0 = _
  rw [show BGS_E0 = shape0.E from rfl, rank_unrank_lt shape0 hr']

/-- **Order lemma, weight form (middle rounds)**. -/
theorem bgsWeight_enum_shapeM :
    (enumCW4L (capM 0) (capM 1) (capM 2) (capM 3) BGS_EM).map (bgsWeight shapeM BGS_WM_LEX) = BGS_WM_LEX := by
  rw [← unrankRec_enum_shapeM, List.map_map]
  conv_rhs => rw [← map_range_getD BGS_WM_LEX]
  rw [show BGS_WM_LEX.length = BGS_CWM from bgs_weights_check.2.2.1]
  apply List.map_congr_left
  intro r hr
  have hr' : r < sw shapeM 0 shapeM.E := by rw [sw_shapeM]; exact List.mem_range.mp hr
  show BGS_WM_LEX.getD (rankRec shapeM 0 shapeM.E (unrankRec shapeM 0 BGS_EM r)) 0 = _
  rw [show BGS_EM = shapeM.E from rfl, rank_unrank_lt shapeM hr']

/-- **Order lemma, weight form (round 11)**. -/
theorem bgsWeight_enum_shapeL :
    (enumCW3L (capL 0) (capL 1) (capL 2) BGS_EL).map (bgsWeight shapeL BGS_WL_LEX) = BGS_WL_LEX := by
  rw [← unrankRec_enum_shapeL, List.map_map]
  conv_rhs => rw [← map_range_getD BGS_WL_LEX]
  rw [show BGS_WL_LEX.length = BGS_CWL from bgs_weights_check.2.2.2.2.1]
  apply List.map_congr_left
  intro r hr
  have hr' : r < sw shapeL 0 shapeL.E := by rw [sw_shapeL]; exact List.mem_range.mp hr
  show BGS_WL_LEX.getD (rankRec shapeL 0 shapeL.E (unrankRec shapeL 0 BGS_EL r)) 0 = _
  rw [show BGS_EL = shapeL.E from rfl, rank_unrank_lt shapeL hr']

end ShrincsGolfCandidate.M167_2832.BgsCode
