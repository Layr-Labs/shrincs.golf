import ShrincsGolfCandidate.S2795.PairLinkDef
import ShrincsGolfCandidate.S2795.PairSmall
import ShrincsGolfCandidate.S2795.Sheet
set_option debug.skipKernelTC true
/-! # The pair table from the certificates of rounds 0 and 1 (`PairLinkAll.lean`)

`pairLe_of`: one load, one number of first owners. `table_pair_of`: the statement of `table_pair` in `Security.lean`. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
namespace P512P
set_option linter.unusedSectionVars false
open Finset
open P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_nonneg)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.S2795 (PairLe)

/-! ### Smaller loads and weights -/
section
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
theorem pz_nn {Z : Type} [DecidableEq Z] (M : Finset Z) (l : L16) (r : Z → L16) : 0 ≤ pz M l r := umean_nonneg fun _ => frZ1_nonneg _ _ _ _
theorem kw_le (hq : q ≤ 28) {y z y' z' : ℚ} {K : Tb3} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hy : y ≤ y') (hz : z ≤ z') (h : KWOK 28 y' z' K) : KWOK q y z K := fun Z _ _ M l x c hx => by
  refine le_trans (umean_mono fun r => ?_) (h Z M l x (c.trans hq) hx)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ y0 hy _) (pow_le_pow_left₀ z0 hz _) (pow_nonneg z0 _) (pow_nonneg (y0.trans hy) _)) (pz_nn _ _ _)
  · exact le_rfl
theorem r0_le (hq : q ≤ 28) {X : R1T} {L : R0T} (h : L.Ok 28 X) : L.Ok q X where
  k2 := fun Z _ _ M l x c => h.k2 Z M l x (c.trans hq)
  j := fun Z _ _ M M' l x d c => h.j Z M M' l x d (c.trans hq)
  ku := fun Z _ _ M l x c => h.ku Z M l x (c.trans hq)
  fs := fun e he f hf Z _ _ l x z c => h.fs e he f hf Z l x z (c.trans hq)
  fp := fun e he f hf Z _ _ M l x c => h.fp e he f hf Z M l x (c.trans hq)
  fq := fun e f hf Z _ _ M l x c => h.fq e f hf Z M l x (c.trans hq)
  ps := fun e he Z _ _ l x z c => h.ps e he Z l x z (c.trans hq)
  pp := fun e he Z _ _ M l x c => h.pp e he Z M l x (c.trans hq)
  pq := fun e Z _ _ M l x c => h.pq e Z M l x (c.trans hq)
end

/-! ### The weights at round 2 -/
/-- `S` has weights below those of the local tables. -/
structure WtOk (S : St) : Prop where
  e2 : S.e2 ≤ 262144
  e1 : S.e1 ≤ 82688
  b1 : S.n1.be ≤ 168761
  f1 : S.n1.e1 ≤ 90080
  o1 : S.n1.e0 ≤ 67664
  b2 : S.n2.be ≤ 213781
  f2 : S.n2.e1 ≤ 86476
  o2 : S.n2.e0 ≤ 65536
  p : 0 < S.f1.e0 ∧ 0 < S.f2.e0 ∧ 0 < S.n1.e0 ∧ 0 < S.n2.e0
/-- The two families of a pair are different. -/
def Dif (f f' : PD0.FamL) (g g' : ℕ) : Prop := f.be ≠ f'.be ∨ g = g' ∧ ∃ x < 3, ∃ y < 3, nth 0 (nth [] f.E x) y ≠ nth 0 (nth [] f'.E x) y
noncomputable instance (f f' : PD0.FamL) (g g' : ℕ) : Decidable (Dif f f' g g') := inferInstanceAs (Decidable (_ ∨ _))
theorem Dif.ne {f f' : PD0.FamL} {g g' : ℕ} (h : Dif f f' g g') : famQ f g ≠ famQ f' g' := fun e => by
  rcases h with h | ⟨rfl, x, -, y, -, h⟩
  · have := congrArg Fam.be e
    simp only [famQ] at this
    exact h (by exact_mod_cast (div_left_inj' (by positivity)).mp this)
  · have := congrFun (congrFun (congrArg Fam.E e) x) y
    simp only [famQ] at this
    exact h (by exact_mod_cast (div_left_inj' (by positivity)).mp this)
theorem wt_all {q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 28) : WtOk (S2 q) ∧ Dif (S2 q).f1 (S2 q).f2 (S2 q).g1 (S2 q).g2 ∧ Dif (S2 q).n1 (S2 q).n2 (S2 q).h1 (S2 q).h2 := by
  interval_cases q <;> exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-! ### Round 1 -/
variable {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
theorem st_le (hI : Fintype.card I = q) (p : I → Owner) (t : Owner) : sA p t + sB p t + sH p t ≤ q := by
  have a := card_le_card (clA_sub p t); have b := card_le_card (clG_sub p t)
  have c : (clL p t).card ≤ q := hI ▸ card_le_univ _
  unfold sA sB sH; omega
/-- **Round 1 from its numerical facts**: the value of rounds 1 to 14 obeys the tables `D.X`. -/
theorem val1_of (h2 : 2 ≤ q) (hq : q ≤ 28) (hI : Fintype.card I = q) {L : L1T} (hL : L.Ok) {D : Dt1} (N : Num1 q (S2 q) L D) :
    Val1 (I := I) (n := n) q D.X (pairRound1 (midV P512L.cL 12)) (ownRound1 (midV P512L.cL 12) (midX P512L.cL 12)) := by
  have : DecidableEq Fam := Classical.decEq _
  obtain ⟨wo, d1, d2⟩ := wt_all h2 hq
  have inv := P512L.mid2_iff (mid2_all h2 hq) hI
  revert N wo d1 d2 inv
  generalize S2 q = S
  intro N wo d1 d2 inv
  have hF : F1 S ≠ F2 S := d1.ne
  have hG : G1 S ≠ G2 S := d2.ne
  have uF1 : D.u S (F1 S) = D.u1 := if_pos rfl
  have uF2 : D.u S (F2 S) = D.u2 := if_neg hF.symm
  have c16 : (0 : ℚ) < 2 ^ 16 := by positivity
  have dv : ∀ {a b : ℕ}, a ≤ b → (a : ℚ) / 2 ^ 16 ≤ b / 2 ^ 16 := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) c16.le
  have e2 := dv wo.e2; have e1 := dv wo.e1
  have b1 := dv wo.b1; have f1 := dv wo.f1; have o1 := dv wo.o1
  have b2 := dv wo.b2; have f2 := dv wo.f2; have o2 := dv wo.o2
  norm_num at e2 e1 b1 f1 o1 b2 f2 o2
  have nn : ∀ a : ℕ, (0 : ℚ) ≤ a / 65536 := fun a => by positivity
  have g1b : (G1 S).be = S.n1.be / 65536 := by norm_num [G1, famQ]
  have g1f : (G1 S).e1 = S.n1.e1 / 65536 := by norm_num [G1, famQ]
  have g1o : (G1 S).e0 = S.n1.e0 / 65536 := by norm_num [G1, famQ]
  have g2b : (G2 S).be = S.n2.be / 65536 := by norm_num [G2, famQ]
  have g2f : (G2 S).e1 = S.n2.e1 / 65536 := by norm_num [G2, famQ]
  have g2o : (G2 S).e0 = S.n2.e0 / 65536 := by norm_num [G2, famQ]
  have both : ∀ {P : Fam → Prop}, P (G1 S) → P (G2 S) → ∀ g ∈ [G1 S, G2 S], P g := fun h1 h2 g hg => by
    rcases List.mem_pair.mp hg with rfl | rfl
    exacts [h1, h2]
  have i2 := P512L.in2_of (κ := 1229 / 1024) (u := D.u S) hI inv N.rW N.rG N.yW N.yG N.cW N.cG wo.p fun f hf => by
    rcases List.mem_pair.mp hf with rfl | rfl
    · change (F1 S).u ≤ D.u S (F1 S) ∧ (F1 S).v ≤ _ * D.u S (F1 S); rw [uF1]; exact N.u1
    · change (F2 S).u ≤ D.u S (F2 S) ∧ (F2 S).v ≤ _ * D.u S (F2 S); rw [uF2]; exact N.u2
  let pk (A B : Tb3) (g : Fam) : Tb3 := if g = G1 S then A else B
  have pk1 : ∀ A B, pk A B (G1 S) = A := fun A B => if_pos rfl
  have pk2 : ∀ A B, pk A B (G2 S) = B := fun A B => if_neg hG.symm
  let fm (A B : Fm0) (g : Fam) : Fm0 := if g = G1 S then A else B
  have fm1 : ∀ A B, fm A B (G1 S) = A := fun A B => if_pos rfl
  have fm2 : ∀ A B, fm A B (G2 S) = B := fun A B => if_neg hG.symm
  refine r1_val (κV := 1382 / 1024) (κO := 1536 / 1024) (e2 := S.e2 / 65536) (e1 := S.e1 / 65536) (kb := 3994 / 1024) (kh := 1229 / 1024) (VX := D.VX) (VO := D.VO) (Y := D.Y) (E2 := E2 S)
    (KO := L.KO) (KV := L.KV) (K0 := L.K0) (T := L.T) (T8 := fun _ => L.T8) (J := L.J) (S := L.S) (S8 := fun _ => L.S8) (w := D.w) (w8 := fun _ => D.w8) (KFH := pk L.B0 L.B1) (KFD := pk L.F0 L.F1) (KH := L.KH) (KD := L.KD)
    (f0 := ⟨D.V0, 3431 / 1024, 1233 / 1024, 1058 / 1024⟩) (fh := fm ⟨D.V1, 4, 1256 / 1024, 1102 / 1024⟩ ⟨D.V2, 4, 1353 / 1024, 1073 / 1024⟩) (fd := fm ⟨D.V3, 4, 1179 / 1024, 1102 / 1024⟩ ⟨D.V4, 4, 1213 / 1024, 1073 / 1024⟩)
    hI i2 N.cV (fun p t => (inv.mV p t).trans (N.rV _ _ _ (st_le hI p t))) N.cO (fun p t => (inv.mO p t).trans (N.rO _ _ _ (st_le hI p t)))
    (fun x y _ => by unfold E2; positivity) (nn _) (nn _) (fun p t t' h h' => ?_) N.yb N.yh (fun p t t' h => ?_)
    (fun Z _ _ M l x c => hL.kO Z M l x (c.trans hq)) (fun Z _ _ M l x c => hL.kV Z M l x (c.trans hq)) (fun Z _ _ M l m x z a b c => hL.t Z M l m x z a b (c.trans hq)) ?_
    (fun Z _ _ M M' l x d c => hL.j Z M M' l x d (c.trans hq)) (fun Z _ _ M l m x z a b c => hL.s Z M l m x z a b (c.trans hq)) ?_ N.w (fun _ _ => N.w8) (kw_le hq (nn _) zero_le_one ?_ le_rfl hL.k0) ?_ ?_
    (fun Z _ _ M l m x a b c => hL.kH Z M l m x a b (c.trans hq)) (fun Z _ _ M l m x a b c => hL.kD Z M l m x a b (c.trans hq)) N.ok N.pH N.pD N.dO N.dV N.dU ?_ ?_ ?_ ?_ ?_
  · refine (inv.m2 p t t' h h').trans (le_of_eq ?_)
    unfold m2E E2; norm_num
  · refine (inv.dY p t t' h).trans ?_
    exact mul_le_mul (N.rY _ _ _ (st_le hI p t)) (N.rY _ _ _ (st_le hI p t')) (tabN_nn _ _ _ _ _) ((tabN_nn _ _ _ _ _).trans (N.rY _ _ _ (st_le hI p t)))
  · exact both (fun Z _ _ M l x z c => hL.t8 _ (by rw [g1o]; exact nn _) (by rw [g1o]; linarith) Z M l x z (c.trans hq)) fun Z _ _ M l x z c => hL.t8 _ (by rw [g2o]; exact nn _) (by rw [g2o]; linarith) Z M l x z (c.trans hq)
  · exact both (fun Z _ _ M l x z c => hL.s8 _ (by rw [g1o]; exact nn _) (by rw [g1o]; linarith) Z M l x z (c.trans hq)) fun Z _ _ M l x z c => hL.s8 _ (by rw [g2o]; exact nn _) (by rw [g2o]; linarith) Z M l x z (c.trans hq)
  · linarith
  · refine both ?_ ?_
    · rw [pk1, g1b, g1o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.b0
    · rw [pk2, g2b, g2o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.b1
  · refine both ?_ ?_
    · rw [pk1, g1f, g1o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.f0
    · rw [pk2, g2f, g2o]; exact kw_le hq (nn _) (nn _) (by linarith) (by linarith) hL.f1
  · change _ = _ :: [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · change _ = [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · exact ⟨N.v0, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨N.v1, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨N.v2, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨N.v3, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨N.v4, by dsimp only; linarith, by dsimp only; linarith⟩

/-! ### The table -/
/-- **One load, one number of first owners** (`U = 2 go g`). -/
theorem pairLe_of {U m go g : ℕ} [NeZero U] (h : P512F.Cs U m (go * 2) g) (h2 : 2 ≤ q) (hq : q ≤ 28) {L : L1T} (hL : L.Ok) {L0 : R0T} (hL0 : ∀ D : Dt1, L0.Ok 28 D.X) {B : ℚ} (c : Cert L L0 q go g B) : PairLe U q B := by
  obtain ⟨D, N, hB⟩ := c
  have e : 2 ≤ go ∧ 1 ≤ g := by rcases h.e with ⟨-, a, b, -⟩ | ⟨-, a, b, -⟩ | ⟨-, a, b, -⟩ <;> omega
  exact pairLe_model h ((r0_bound e.1 e.2 (Fintype.card_fin q) N.ok (r0_le hq (hL0 D)) (val1_of h2 hq (Fintype.card_fin q) hL N)).trans hB)

open ShrincsGolfCandidate.S2795 in
/-- **The pair table** (`table_pair` of `Security.lean`) from the local laws and one certificate for each load and each number of first owners. -/
theorem table_pair_of {L : L1T} (hL : L.Ok) {L0 : R0T} (hL0 : ∀ D : Dt1, L0.Ok 28 D.X)
    (c16 : ∀ q, 2 ≤ q → q ≤ 28 → Cert L L0 q 8 1 (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)) (c32 : ∀ q, 2 ≤ q → q ≤ 28 → Cert L L0 q 16 1 (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320))
    (c64 : ∀ q, 2 ≤ q → q ≤ 28 → Cert L L0 q 16 2 (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320)) :
    (∀ q ≤ 28, PairLe 16 q (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)) ∧ (∀ q ≤ 28, PairLe 32 q (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320)) ∧
      ∀ q ≤ 28, PairLe 64 q (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320) := by
  have s : ∀ {U q : ℕ} [NeZero U] (k : ℕ), U ∣ 64 → q ≤ 1 → PairLe U q (Sheet.at2 Sheet.Pu k q / 2 ^ 320) := fun k hU hq => (PairSmall.pair_small hU hq).trans (by positivity)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rcases Nat.lt_or_ge q 2 with h | h
  · exact s 0 (by norm_num) (by omega)
  · exact pairLe_of P512F.c16 h hq hL hL0 (c16 q h hq)
  · exact s 1 (by norm_num) (by omega)
  · exact pairLe_of P512F.c32 h hq hL hL0 (c32 q h hq)
  · exact s 2 (by norm_num) (by omega)
  · exact pairLe_of P512F.c64 h hq hL hL0 (c64 q h hq)
end P512P
