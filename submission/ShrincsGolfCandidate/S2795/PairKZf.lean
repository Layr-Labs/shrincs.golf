import ShrincsGolfCandidate.S2795.PairKZe
/-! # Round 0 of the pair table, kernel program: main theorem (`PairKZf.lean`) -/
namespace P512Z
open P512S hiding cm gU
open P512P hiding mP
open Finset PowerSeries P512K
open P512G hiding cond_ble an_eq g2 uP
open scoped Nat
set_option exponentiation.threshold 100000
set_option linter.unusedSimpArgs false
theorem wi_eq {α β : Type} (a : α) (k : α → β) : wi a k = k a := rfl
/-! ### Cells -/
structure Rel (go : ℕ) (a : Cel) (e : L16) (c : CeN) : Prop where
  b : (c.b : ℚ) = a.b
  cc : (c.cc : ℚ) = a.c e
  h : (c.h : ℚ) = a.d e
  o : (c.o : ℚ) = a.o go e
theorem Rel.f {go : ℕ} {a : Cel} {e : L16} {c : CeN} (h : Rel go a e c) (f : Fm0) : fF go a e f = fV' f go c := by
  funext x z R; unfold fF fV'; push_cast; rw [h.b, h.cc, h.h, h.o]
theorem Rel.p {go : ℕ} {a : Cel} {e : L16} {c : CeN} (h : Rel go a e c) (P : Tab) : pF go a e P = pV' P go c := by
  funext x z R; unfold pF pV' cM; push_cast; rw [h.b, h.cc, h.h, h.o]
theorem rel {go : ℕ} (hg : go = 8 ∨ go = 16) (e : L16) : (e.val % 4 = 0 → Rel go (celS go) e (mkC go 1 (go -. 1) (6 *. go -. 2) 0) ∧ Rel go (celP go) e (mkC go 2 (go -. 2) (6 *. go -. 4) 0) ∧ Rel go (celQ go) e (mkC go 2 (go -. 1) (6 *. go -. 6) 0)) ∧
    (¬ e.val % 4 = 0 → Rel go (celS go) e (mkC go 1 (go -. 1) 0 (7 *. go -. 3)) ∧ Rel go (celP go) e (mkC go 2 (go -. 2) 0 (7 *. go -. 6)) ∧ Rel go (celQ go) e (mkC go 2 (go -. 1) 0 (7 *. go -. 7))) := by
  rcases hg with rfl | rfl <;> refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩ <;> constructor <;> norm_num [Cel.o, Cel.c, Cel.d, celS, celP, celQ, mkC, h]
theorem cells {go : ℕ} (hg : go = 8 ∨ go = 16) : (∀ c, c = mkC go 1 (go -. 1) (6 *. go -. 2) 0 ∨ c = mkC go 2 (go -. 2) (6 *. go -. 4) 0 ∨ c = mkC go 2 (go -. 1) (6 *. go -. 6) 0 → (28 = 28 ∨ 28 = 0 ∧ c.cc = 0) ∧ 0 < cM c ∧ 2 ^ 70 * cM c ^ 28 < 2 ^ 320) ∧
    ∀ c, c = mkC go 1 (go -. 1) 0 (7 *. go -. 3) ∨ c = mkC go 2 (go -. 2) 0 (7 *. go -. 6) ∨ c = mkC go 2 (go -. 1) 0 (7 *. go -. 7) → (0 = 28 ∨ 0 = 0 ∧ c.cc = 0) ∧ 0 < cM c ∧ 2 ^ 69 * cM c ^ 28 < 2 ^ 320 := by
  rcases hg with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> rintro c (rfl | rfl | rfl) <;> decide +kernel
theorem eb : ∀ q ≤ 28, ∀ o ∈ [180, 168, 372, 360], bd (2 ^ 100) (eL q o 16) = true := by decide +kernel
/-! ### Leaves -/
theorem spl (f : L16 → ℚ) : ∑ e, f e = ∑ e ∈ cH, f e + ∑ e ∈ cD, f e := (sum_filter_add_sum_filter_not _ _ _).symm
theorem spl0 (f : L16 → ℚ) : ∑ e ∈ univ.erase 0, f e = ∑ e ∈ cH.erase 0, f e + ∑ e ∈ cD.erase 0, f e := by
  have : ∀ p : L16 → Prop, ∀ [DecidablePred p], (univ.filter p).erase 0 = (univ.erase 0).filter p := fun p _ => by ext; simp
  unfold cH cD; rw [this, this, sum_filter_add_sum_filter_not]
theorem mH {e : L16} (h : e ∈ cH) : e.val % 4 = 0 := (mem_filter.mp h).2
theorem mD {e : L16} (h : e ∈ cD) : ¬ e.val % 4 = 0 := (mem_filter.mp h).2
theorem fsH (D : Dt1) {e : L16} (h : e.val % 4 = 0) : D.X.fs e = [fo D 0, fo D 1, fo D 2] ∧ D.X.P e = D.PH := ⟨if_pos h, if_pos h⟩
theorem fsD (D : Dt1) {e : L16} (h : ¬ e.val % 4 = 0) : D.X.fs e = [fo D 3, fo D 4] ∧ D.X.P e = D.PD := ⟨if_neg h, if_neg h⟩
/-- The sums of `r0B` by forms. -/
theorem sH_eq (q : ℕ) {go : ℕ} (D : Dt1) (L : R0T) (c : CeN) (hc : ∀ e : L16, e.val % 4 = 0 → Rel go (celS go) e c) : ∑ e ∈ cH.erase 0, selfE q go D.X L e = ∑ e ∈ (lv 0).erase 0, bin1 q (tB q (go * 2) (L.FS (fo D 0) e) (fV' (fo D 0) go c)) + ∑ e ∈ (lv 1).erase 0, bin1 q (tB q (go * 2) (L.FS (fo D 1) e) (fV' (fo D 1) go c)) +
    ∑ e ∈ (lv 2).erase 0, bin1 q (tB q (go * 2) (L.FS (fo D 2) e) (fV' (fo D 2) go c)) + ∑ e ∈ cH.erase 0, bin1 q (tB q (go * 2) (L.PS e) (pV' D.PH go c)) := by
  change _ = ∑ e ∈ cH.erase 0, _ + ∑ e ∈ cH.erase 0, _ + ∑ e ∈ cH.erase 0, _ + _
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have he := mH (mem_of_mem_erase he)
  unfold selfE; rw [(fsH D he).1, (fsH D he).2, (hc e he).p]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (hc e he).f]; ring
theorem sD_eq (q : ℕ) {go : ℕ} (D : Dt1) (L : R0T) (c : CeN) (hc : ∀ e : L16, ¬ e.val % 4 = 0 → Rel go (celS go) e c) : ∑ e ∈ cD.erase 0, selfE q go D.X L e = ∑ e ∈ (lv 3).erase 0, bin1 q (tB q (go * 2) (L.FS (fo D 3) e) (fV' (fo D 3) go c)) + ∑ e ∈ (lv 4).erase 0, bin1 q (tB q (go * 2) (L.FS (fo D 4) e) (fV' (fo D 4) go c)) +
    ∑ e ∈ cD.erase 0, bin1 q (tB q (go * 2) (L.PS e) (pV' D.PD go c)) := by
  change _ = ∑ e ∈ cD.erase 0, _ + ∑ e ∈ cD.erase 0, _ + _
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have he := mD (mem_of_mem_erase he)
  unfold selfE; rw [(fsD D he).1, (fsD D he).2, (hc e he).p]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (hc e he).f]; ring
theorem pH_eq (q g : ℕ) {go : ℕ} (D : Dt1) (a : Cel) (F : Fm0 → L16 → Tb3) (P : L16 → Tb3) (c : CeN) (hc : ∀ e : L16, e.val % 4 = 0 → Rel go a e c) (s : Finset L16) (hs : ∀ e ∈ s, e ∈ cH) : ∑ e ∈ s, pairE q go g D.X a F P e = ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (F (fo D 0) e)) (fV' (fo D 0) go c)) + ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (F (fo D 1) e)) (fV' (fo D 1) go c)) +
    ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (F (fo D 2) e)) (fV' (fo D 2) go c)) + ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (P e)) (pV' D.PH go c)) := by
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have he := mH (hs e he)
  unfold pairE; rw [(fsH D he).1, (fsH D he).2, (hc e he).p]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (hc e he).f]; ring
theorem pD_eq (q g : ℕ) {go : ℕ} (D : Dt1) (a : Cel) (F : Fm0 → L16 → Tb3) (P : L16 → Tb3) (c : CeN) (hc : ∀ e : L16, ¬ e.val % 4 = 0 → Rel go a e c) (s : Finset L16) (hs : ∀ e ∈ s, e ∈ cD) : ∑ e ∈ s, pairE q go g D.X a F P e = ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (F (fo D 3) e)) (fV' (fo D 3) go c)) + ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (F (fo D 4) e)) (fV' (fo D 4) go c)) +
    ∑ e ∈ s, bin2 q (pB q (go * 2) (Lg g (P e)) (pV' D.PD go c)) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have he := mD (hs e he)
  unfold pairE; rw [(fsD D he).1, (fsD D he).2, (hc e he).p]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (hc e he).f]; ring
theorem mF_eq {go : ℕ} (hg : go = 8 ∨ go = 16) (M : Tab) : mF go M = fun x R => tri R (((go -. 1 : ℕ) : ℚ) / (32 * go)) (((7 *. go -. 3 : ℕ) : ℚ) / (32 * go)) (((24 *. go -. 12 : ℕ) : ℚ) / (32 * go)) (M x) := by
  funext x R; unfold mF
  rcases hg with rfl | rfl <;> congr 1 <;> norm_num
theorem uF_eq {go : ℕ} (hg : go = 8 ∨ go = 16) (U : Tb4) : uF go U = fun x z R => tri R (((go -. 2 : ℕ) : ℚ) / (32 * go)) (((7 *. go -. 6 : ℕ) : ℚ) / (32 * go)) (((24 *. go -. 24 : ℕ) : ℚ) / (32 * go)) (U x z) := by
  funext x z R; unfold uF
  rcases hg with rfl | rfl <;> congr 1 <;> norm_num
theorem up2 {U b : ℚ} {e e' n : ℕ} (hU : 0 < U) (h : b * 2 ^ e ≤ U * n) : b * 2 ^ e' ≤ U * rs e e' n := by
  rw [← div_le_iff₀' hU, mul_div_right_comm]
  refine rs_ge ?_
  rwa [← mul_div_right_comm, div_le_iff₀' hU]
/-- The last step, with all sums as numbers. -/
theorem fin {q go T B : ℕ} {r : ℚ} (g0 : 0 < go) (h1 : r * 2 ^ XS ≤ Un q go * T) (h2 : T * q ! * 2 ^ 320 ≤ B * (2 * go) ^ q * 2 ^ XS) : r ≤ (B : ℚ) / 2 ^ 320 := by
  have h2 : (T : ℚ) * q ! * 2 ^ 320 ≤ B * (2 * go) ^ q * 2 ^ XS := by exact_mod_cast h2
  have X0 : (0 : ℚ) < 2 ^ XS := by positivity
  generalize (2 : ℚ) ^ XS = X at *
  have p : (0 : ℚ) < (2 * go) ^ q := by positivity
  have u : Un q go = q ! / (2 * go) ^ q := by unfold Un; rw [div_pow, one_pow]; push_cast; rw [mul_comm (go : ℚ)]; ring
  rw [u, div_mul_eq_mul_div, le_div_iff₀ p] at h1
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (mul_pos p X0)
  have := mul_le_mul_of_nonneg_right h1 (show (0 : ℚ) ≤ 2 ^ 320 by positivity)
  linarith
/-- All sums of `r0B` together: `s` one group, `p` same parity, `q` other parity. -/
theorem asm {U X B1 B2 B3 SS PP QQ : ℚ} {VS VG : ℚ} {go g r1 r2 r3 t : ℕ} (g1 : 1 ≤ g) (go1 : 1 ≤ go) (ht : (t : ℚ) = VS + VG) (h1 : B1 * X ≤ U * r1) (h2 : g ≠ 1 → B2 * X ≤ U * r2) (h3 : B3 * X ≤ U * r3) (hS : SS * X ≤ U * VS) (hP : (((go - 1 : ℕ) : ℚ) * PP + go * QQ) * X ≤ U * VG) :
    (B1 + ((g : ℚ) - 1) * B2 + g * SS + ((go : ℚ) - 1) * g * (B3 + PP) + go * g * QQ) * X ≤ U * (r1 +. (g -. 1) *. r2 +. g *. ((go -. 1) *. r3 +. t) : ℕ) := by
  have h2 : ((g : ℚ) - 1) * (B2 * X) ≤ (g - 1) * (U * r2) := by
    by_cases c : g = 1
    · subst c; simp
    · exact mul_le_mul_of_nonneg_left (h2 c) (sub_nonneg.mpr (by exact_mod_cast g1))
  have a := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℚ) g)
  have b := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℚ) g)
  have c := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg (α := ℚ) g) (sub_nonneg.mpr (show (1 : ℚ) ≤ go by exact_mod_cast go1)))
  nrm
  push_cast [Nat.cast_sub g1, Nat.cast_sub go1] at b ⊢
  rw [ht]
  linarith
/-! ### Main theorem -/
/-- **Round 0.** -/
theorem run2_ok {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {L : R0T} {D : Dt1} (hq : q ≤ 28) (hg : go = 8 ∨ go = 16) (h : run2 q go S L0 o Gs = true) (hL : LcOK L D L0) (hO : OuOK q S L0 o D) :
    ∀ G ∈ Gs, 1 ≤ G.1 → LgOK L D L0.J G.1 G.2.1 → r0B q go G.1 D.X L ≤ (G.2.2 : ℚ) / 2 ^ 320 := by
  intro G hG g1 hLg
  have g0 : 0 < go := by omega
  obtain ⟨i, hi, rfl⟩ : ∃ i < Gs.length, get (0, ⟨[], [], [], [], [], [], [], []⟩, 0) Gs i = G := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hG
    exact ⟨i, hi, by rw [get_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact e⟩
  -- `unfold wi` or `dsimp` here makes the kernel compare huge numbers.
  unfold run2 at h
  rw [fN_eq, wi_eq, wi_eq, fN_eq, fN_eq, fLL_eq, fLL_eq, fLL_eq, fLL_eq, fL3_eq] at h
  obtain ⟨bO, h⟩ := cnd h
  obtain ⟨bT, h⟩ := cnd h
  obtain ⟨bU, h⟩ := cnd h
  rw [wi_eq, wi_eq, wi_eq, wi_eq, wi_eq, wi_eq, wi_eq] at h
  have li : ∀ {β : Type} (f : ℕ × Lg0 × ℕ → β), i < (mp f Gs).length := fun f => by rw [mp_eq, List.length_map]; exact hi
  obtain ⟨s0, v0, h, S0, P0⟩ := frm_ok (f := fo D 0) hq g0 (by norm_num) h (hL.K 0 (by norm_num)) hO.bE hO.V0 (by norm_num [fo, Dt1.X]) (by norm_num [fo, Dt1.X]) rfl rfl rfl
  obtain ⟨s1, v1, h, S1, P1⟩ := frm_ok (f := fo D 1) hq g0 (by norm_num) h (hL.K 1 (by norm_num)) hO.b1 hO.V1 (by norm_num [fo, Dt1.X]) (by norm_num [fo, Dt1.X]) rfl rfl rfl
  obtain ⟨s2, v2, h, S2, P2⟩ := frm_ok (f := fo D 2) hq g0 (by norm_num) h (hL.K 2 (by norm_num)) hO.b2 hO.V2 (by norm_num [fo, Dt1.X]) (by norm_num [fo, Dt1.X]) rfl rfl rfl
  obtain ⟨s3, v3, h, S3, P3⟩ := frm_ok (f := fo D 3) hq g0 (by norm_num) h (hL.K 3 (by norm_num)) hO.b1 hO.V3 (by norm_num [fo, Dt1.X]) (by norm_num [fo, Dt1.X]) rfl rfl rfl
  obtain ⟨s4, v4, h, S4, P4⟩ := frm_ok (f := fo D 4) hq g0 (by norm_num) h (hL.K 4 (by norm_num)) hO.b2 hO.V4 (by norm_num [fo, Dt1.X]) (by norm_num [fo, Dt1.X]) rfl rfl rfl
  obtain ⟨s5, v5, h, S5, P5⟩ := prd_ok hq g0 h hO.bH (cells hg).1
  obtain ⟨s6, v6, h, S6, P6⟩ := prd_ok hq g0 h hO.bD (cells hg).2
  have h := al_ok h i (List.mem_range.mpr hi)
  rw [wi_eq] at h
  have h := Nat.le_of_ble_eq_true h
  have gi : ∀ (f : ℕ × Lg0 × ℕ → List (ℕ × List ℕ) × List (ℕ × List ℕ)), get ([], []) (mp f Gs) i = f (get (0, ⟨[], [], [], [], [], [], [], []⟩, 0) Gs i) := fun f => gmp f _ _ hi
  have P0 := P0 i (li _) ((lv 0).erase 0) (lv 0) _ _ (by rw [gi]; exact hLg.FP 0 (by norm_num)) (by rw [gi]; exact hLg.FQ 0 (by norm_num))
  have P1 := P1 i (li _) ((lv 1).erase 0) (lv 1) _ _ (by rw [gi]; exact hLg.FP 1 (by norm_num)) (by rw [gi]; exact hLg.FQ 1 (by norm_num))
  have P2 := P2 i (li _) ((lv 2).erase 0) (lv 2) _ _ (by rw [gi]; exact hLg.FP 2 (by norm_num)) (by rw [gi]; exact hLg.FQ 2 (by norm_num))
  have P3 := P3 i (li _) ((lv 3).erase 0) (lv 3) _ _ (by rw [gi]; exact hLg.FP 3 (by norm_num)) (by rw [gi]; exact hLg.FQ 3 (by norm_num))
  have P4 := P4 i (li _) ((lv 4).erase 0) (lv 4) _ _ (by rw [gi]; exact hLg.FP 4 (by norm_num)) (by rw [gi]; exact hLg.FQ 4 (by norm_num))
  have P5 := P5 i (li _) (cH.erase 0) cH _ _ (by rw [gi]; exact hLg.PPH) (by rw [gi]; exact hLg.PQH)
  have P6 := P6 i (li _) (cD.erase 0) cD _ _ (by rw [gi]; exact hLg.PPD) (by rw [gi]; exact hLg.PQD)
  have S0 := S0 _ _ (hL.S 0 (by norm_num))
  have S1 := S1 _ _ (hL.S 1 (by norm_num))
  have S2 := S2 _ _ (hL.S 2 (by norm_num))
  have S3 := S3 _ _ (hL.S 3 (by norm_num))
  have S4 := S4 _ _ (hL.S 4 (by norm_num))
  have S5 := S5 _ _ hL.SH
  have S6 := S6 _ _ hL.SD
  rw [← hO.PH] at S5 P5
  rw [← hO.PD] at S6 P6
  have u0 := Un_pos q g0
  have e1 : bd (2 ^ 100) (eL q (24 *. go -. 12) 16) = true ∧ bd (2 ^ 100) (eL q (24 *. go -. 24) 16) = true := by
    rcases hg with rfl | rfl
    exacts [⟨eb q hq 180 (by simp), eb q hq 168 (by simp)⟩, ⟨eb q hq 372 (by simp), eb q hq 360 (by simp)⟩]
  have M1 := up2 (e' := XS) u0 (mP_ok hq g0 hLg.K2 hO.MO bO e1.1)
  have M2 := fun g2 => up2 (e' := XS) u0 (mP_ok hq g0 (hLg.J g2) hO.MT bT e1.1)
  have M3 := up2 (e' := XS) u0 (uP_ok hq g0 hLg.KU hO.U bU e1.2)
  rw [← mF_eq hg] at M1
  simp only [← mF_eq hg] at M2
  rw [← uF_eq hg] at M3
  rw [show 168 + (S.eO + 40) = 208 +. S.eO by nrm; omega] at M1
  rw [show 168 + (S.eV + 40) = 208 +. S.eV by nrm; omega] at M2
  rw [show 224 + (S.eV + 40) = 264 +. S.eV by nrm; omega] at M3
  rw [fct_eq] at h
  refine fin g0 ?_ h
  unfold r0B
  rw [spl0, spl0, spl, sH_eq q D L _ fun e he => ((rel hg e).1 he).1, sD_eq q D L _ fun e he => ((rel hg e).2 he).1,
    pH_eq q _ D _ _ _ _ (fun e he => ((rel hg e).1 he).2.1) _ fun e he => mem_of_mem_erase he, pD_eq q _ D _ _ _ _ (fun e he => ((rel hg e).2 he).2.1) _ fun e he => mem_of_mem_erase he,
    pH_eq q _ D _ _ _ _ (fun e he => ((rel hg e).1 he).2.2) _ fun e he => he, pD_eq q _ D _ _ _ _ (fun e he => ((rel hg e).2 he).2.2) _ fun e he => he]
  refine asm (VS := s0 + s1 + s2 + s3 + s4 + s5 + s6) (VG := (get 0 v0 i : ℕ) + (get 0 v1 i : ℕ) + (get 0 v2 i : ℕ) + (get 0 v3 i : ℕ) + (get 0 v4 i : ℕ) + (get 0 v5 i : ℕ) + (get 0 v6 i : ℕ)) g1 g0 ?_ M1 M2 M3 ?_ ?_
  · nrm; push_cast; ring
  · change (∑ e ∈ (lv 0).erase 0, _ + ∑ e ∈ (lv 1).erase 0, _ + ∑ e ∈ (lv 2).erase 0, _ + _ + _) * _ ≤ _
    refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add S0 S1) S2) S3) S4) S5) S6).trans_eq ?_) <;> ring
  · refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add P0 P1) P2) P3) P4) P5) P6).trans_eq ?_)
    · simp only [lv]; norm_num; ring
    · ring
end P512Z
