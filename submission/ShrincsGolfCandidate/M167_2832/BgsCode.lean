import ShrincsGolfCandidate.M167_2832.Params
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# `M167_2832` BGS-CC Codebooks & Bijective Lexicographic Unranking (`BgsCode.lean`)

Generic bounded-composition suffix DP + lexicographic unrank/rank bijection instantiated on all
three `M167_2832` BGS-CC shapes:
- `shape0` (`r = 0`): `L = 4` GL, caps `(6, 8, 9, 9)`, `E = 11`, `N_0 = 311` (as in submission 652ebd20).
- `shapeM` (`r = 1..10`): `L = 4` GL, caps `(7, 9, 8, 5)`, `E = 12`, `N_m = 306`.
- `shapeL` (`r = 11`): `L = 2` Guarded+`lgt`, caps `(9, 15, 21)`, `E = 21`, `N_l = 154` (as in submission 652ebd20).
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

/-! ### The Three Concrete `M167_2832` Shapes (`N0 = 311`, `Nm = 306`, `Nl = 154`) -/

def shape0 : BgsShape := ⟨4, fun j => cap0 j.val, BGS_E0, BGS_N0⟩
def shapeM : BgsShape := ⟨4, fun j => capM j.val, BGS_EM, BGS_NM⟩
def shapeL : BgsShape := ⟨3, fun j => capL j.val, BGS_EL, BGS_NL⟩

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

theorem sw_shape0 : sw shape0 0 shape0.E = BGS_N0 := by
  rw [sw_eq_swEval shape0 4 0 shape0.E rfl]; decide

theorem sw_shapeM : sw shapeM 0 shapeM.E = BGS_NM := by
  rw [sw_eq_swEval shapeM 4 0 shapeM.E rfl]; decide

theorem sw_shapeL : sw shapeL 0 shapeL.E = BGS_NL := by
  rw [sw_eq_swEval shapeL 3 0 shapeL.E rfl]; decide

/-- Unranked digit `j` of round `0`, `1..10`, or `11`. -/
def r0Digit (rk : Fin BGS_N0) (j : Fin 4) : Nat :=
  ((unrankCW shape0 (rk.cast sw_shape0.symm)).val j).val

def rMDigit (rk : Fin BGS_NM) (j : Fin 4) : Nat :=
  ((unrankCW shapeM (rk.cast sw_shapeM.symm)).val j).val

def rLDigit (rk : Fin BGS_NL) (j : Fin 3) : Nat :=
  ((unrankCW shapeL (rk.cast sw_shapeL.symm)).val j).val

/-- List-valued unrankers matching `wave3_ref.c` `round_digits`. -/
def unrank0 (rk : Nat) : List Nat := unrankRec shape0 0 BGS_E0 rk
def unrankM (rk : Nat) : List Nat := unrankRec shapeM 0 BGS_EM rk
def unrankL (rk : Nat) : List Nat := unrankRec shapeL 0 BGS_EL rk

theorem r0Digit_le (rk : Fin BGS_N0) (j : Fin 4) : r0Digit rk j ≤ cap0 j.val :=
  (unrankCW shape0 (rk.cast sw_shape0.symm)).property.1 j

theorem r0Digit_sum (rk : Fin BGS_N0) : ∑ j : Fin 4, r0Digit rk j = BGS_E0 :=
  (unrankCW shape0 (rk.cast sw_shape0.symm)).property.2

theorem rMDigit_le (rk : Fin BGS_NM) (j : Fin 4) : rMDigit rk j ≤ capM j.val :=
  (unrankCW shapeM (rk.cast sw_shapeM.symm)).property.1 j

theorem rMDigit_sum (rk : Fin BGS_NM) : ∑ j : Fin 4, rMDigit rk j = BGS_EM :=
  (unrankCW shapeM (rk.cast sw_shapeM.symm)).property.2

theorem rLDigit_le (rk : Fin BGS_NL) (j : Fin 3) : rLDigit rk j ≤ capL j.val :=
  (unrankCW shapeL (rk.cast sw_shapeL.symm)).property.1 j

theorem rLDigit_sum (rk : Fin BGS_NL) : ∑ j : Fin 3, rLDigit rk j = BGS_EL :=
  (unrankCW shapeL (rk.cast sw_shapeL.symm)).property.2

noncomputable def r0WordEquiv : Fin BGS_N0 ≃ ValidCW shape0 :=
  (finCongr sw_shape0.symm).trans (unrankCWEquiv shape0)

noncomputable def rMWordEquiv : Fin BGS_NM ≃ ValidCW shapeM :=
  (finCongr sw_shapeM.symm).trans (unrankCWEquiv shapeM)

noncomputable def rLWordEquiv : Fin BGS_NL ≃ ValidCW shapeL :=
  (finCongr sw_shapeL.symm).trans (unrankCWEquiv shapeL)

end ShrincsGolfCandidate.M167_2832.BgsCode
