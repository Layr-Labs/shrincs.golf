import ShrincsGolfCandidate.S2795.PathCode
/-! # The law program of rounds 0 and 1 before rounding (`PathLawN.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open P512 (dt tk)
open P512S (rl force3_eq at3 dt_rl tk_rl list_rl)

theorem chT_nth {q n : ℕ} (hn : n ≤ q) (k : ℕ) : nth 0 (nth [] (chT q) n) k = n.choose k := by
  unfold chT
  rw [tb_rl, nth_rl _ _ (Nat.lt_succ_of_le hn), tb_rl, nth_rl0]
  split_ifs with h
  · rfl
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- A table of own signatures: rows of 16 entries. -/
def OSh (O : List (List (List ℕ))) : Prop := ∀ v w, v + w < 8 → (nth [] (nth [] O v) w).length = 16
theorem OWT_sh (N m W neg c0 c1 c2 c3 z0 z1 z2 z3 : ℕ) : OSh (OWT N m W neg c0 c1 c2 c3 z0 z1 z2 z3) := fun v w h => by
  unfold OWT ownT
  rw [tb_rl, nth_rl _ _ (by omega), tb_rl, nth_rl _ _ (by simp only [Nat.sub_eq]; omega), tb_rl]; simp [rl]

theorem tPt_nth {q : ℕ} {O : List (List (List ℕ))} (hO : OSh O) {CP CN bs : List ℕ → List (List ℕ)} {G : List (List ℕ)} {g : ℕ → ℕ → ℕ} (hG : G = rl (q + 1) fun n => rl 16 (g n)) {v w n : ℕ} (h : v + w < 8) (hn : v + w + n ≤ q) :
    nth 0 (nth [] (nth [] (tPt q O G) v) w) n = ∑ S ∈ range 16, at3 O v w S * g n S := by
  unfold tPt
  rw [tb_rl, nth_rl _ _ (by omega), tb_rl, nth_rl _ _ (by simp only [Nat.sub_eq]; omega), hG, tk_rl _ _ _ (by simp only [Nat.sub_eq, Nat.succ_eq_add_one]; omega), mp_rl,
    nth_rl _ _ (by simp only [Nat.sub_eq, Nat.succ_eq_add_one, Nat.add_eq]; omega)]
  conv_lhs => rw [list_rl 0 (nth [] (nth [] O v) w), hO v w h]
  exact dt_rl _ _ _ _ le_rfl

/-- One sign of a row number. -/
noncomputable def kRf (O : List (List (List ℕ))) (g : ℕ → ℕ → ℕ) (a b x : ℕ) : ℕ := ∑ v ∈ range (a + 1), if v ≤ x then b.choose (x - v) * ∑ S ∈ range 16, at3 O v (a - v) S * g (b - (x - v)) S else 0
theorem kR_eq {q : ℕ} {O : List (List (List ℕ))} (hO : OSh O) {G : List (List ℕ)} {g : ℕ → ℕ → ℕ} (hG : G = rl (q + 1) fun n => rl 16 (g n)) {a b : ℕ} (ha : a < 8) (h : a + b ≤ q) (x : ℕ) : kR (chT q) (tPt q O G) a b x = kRf O g a b x := by
  unfold kR kRf
  rw [sumv_eq]
  refine sum_congr rfl fun v hv => ?_
  have hv' := mem_range.mp hv
  rw [cond_ble]
  split_ifs with hx
  · change nth 0 (nth [] (chT q) b) (x - v) * nth 0 (nth [] (nth [] (tPt q O G) v) (a - v)) (b - (x - v)) = _
    rw [chT_nth (by omega), tPt_nth (CP := fun _ => []) (CN := fun _ => []) (bs := fun _ => []) hO hG (by omega) (by omega)]
  · rfl

/-- `2 ^ Pw / N ^ k`, rounded up. -/
def Rk (Pw N k : ℕ) : ℕ := (2 ^ Pw + (N ^ k - 1)) / N ^ k
/-- Number of the program for group load `s`, own load `a` (8: at least 8), `x` hits. -/
noncomputable def nmE (W tE tR : ℕ) (OP ON : List (List (List ℕ))) (g : ℕ → ℕ → ℕ) (s a x : ℕ) : ℕ :=
  if a < 8 then (if a + x = 0 then 0 else kRf OP g a (s - a) x - kRf ON g a (s - a) x) else s.choose x * (tE * (2 ^ W) ^ 16 + tR) ^ (s - x) * (2 ^ W) ^ 15
/-- Its factor. -/
def fcE (Pw N m a : ℕ) : ℕ := if a < 8 then Rk Pw N (m + a) else 2 ^ Pw

theorem shl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem lawE_eq {m W Pw N q tE tR : ℕ} {CP CN : List (List ℕ)} {OP ON : List (List (List ℕ))} (h1 : OSh OP) (h2 : OSh ON) (k : List (List ℕ) → List (List (List ℕ)) → ℕ) :
    lawE m W Pw N q tE tR CP CN OP ON k = k (chT q) (rl (q + 1) fun s => rl (min s 8 + 1) fun a => rl (s + 1) fun x =>
      nmE W tE tR OP ON (fun n S => nth 0 (nth [] (frG (bsL tE tR (2 ^ (W * 16))) CP CN q) n) S) s a x * fcE Pw N m a) := by
  unfold lawE
  simp only [force_eq, force1_eq, force2_eq, force3_eq]
  congr 1
  set G := frG (bsL tE tR (2 ^ (W * 16))) CP CN q with hG
  have G' : G = rl (q + 1) fun n => rl 16 fun S => nth 0 (nth [] G n) S := by
    conv_lhs => rw [hG]
    unfold frG
    rw [tb_rl]
    refine P512S.rl_congr rfl fun n hn => ?_
    rw [force1_eq, tb_rl]
    refine P512S.rl_congr rfl fun S hS => ?_
    rw [hG]; unfold frG
    rw [tb_rl, nth_rl _ _ hn, force1_eq, tb_rl, nth_rl _ _ hS]
  unfold rowK
  rw [tb_rl]
  refine P512S.rl_congr rfl fun s hs => ?_
  rw [tb_rl, c9_eq]
  refine P512S.rl_congr rfl fun a ha => ?_
  rw [tb_rl]
  refine P512S.rl_congr rfl fun x hx => ?_
  have hs' : s ≤ q := Nat.lt_succ_iff.mp hs
  rw [cond_ble]
  unfold nmE fcE
  by_cases h8 : a ≤ 7
  · rw [if_pos h8, if_pos (show a < 8 by omega), if_pos (show a < 8 by omega)]
    by_cases h0 : a + x = 0
    · rw [beq_t (show Nat.add a x = 0 from h0), if_pos h0, zero_mul]; rfl
    · rw [beq_f (show Nat.add a x ≠ 0 from h0), if_neg h0]
      change Nat.mul (Nat.sub (kR (chT q) (tPt q OP G) a (Nat.sub s a) x) (kR (chT q) (tPt q ON G) a (Nat.sub s a) x)) (nth 0 _ a) = _
      rw [kR_eq h1 G' (by omega) (by simp only [Nat.sub_eq]; omega), kR_eq h2 G' (by omega) (by simp only [Nat.sub_eq]; omega), tb_rl, nth_rl _ _ (by omega)]
      rfl
  · rw [if_neg h8, if_neg (show ¬ a < 8 by omega), if_neg (show ¬ a < 8 by omega)]
    change Nat.shiftLeft (nth 0 (nth [] (chT q) s) x * (Nat.shiftLeft tE (W * 16) + tR) ^ (s - x)) (W * 15 + Pw) = _
    rw [shl, shl, chT_nth hs', pow_add, pow_mul, pow_mul]; ring

/-! ### The numbers are the packed counts -/
theorem nm_cnt {Om : Type} [Fintype Om] {dg : Om → Fin 4 → ℕ} {N c0 c1 c2 c3 mo te tr m W q : ℕ} (C : CodeOK dg N c0 c1 c2 c3) (hm : Mo mo) (t1 : tE mo = te) (t2 : tR mo = tr) (hQ : ∀ Q, nE mo Q ≤ te ∧ nR mo Q ≤ tr)
    {CP CN : List (List ℕ)} (hc : CfOK mo te tr CP CN) {OP ON : List (List (List ℕ))}
    (hO : ∀ v w S, v + w < 8 → S < 16 → (at3 OP v w S : ℤ) - at3 ON v w S = OZ dg ![c0, c1, c2, c3] mo (gV N m W) (((2 ^ W) ^ 16 : ℕ) : ℤ) v w S)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) {s a x : ℕ} (hs : Fintype.card Z = s) (hq : s ≤ q) (hM : M.card = a) (ha : a < 8) (hx : x ≤ s) (h0 : a + x ≠ 0) :
    nmE W te tr OP ON (fun n S => nth 0 (nth [] (frG (bsL te tr (2 ^ (W * 16))) CP CN q) n) S) s a x = pack W (16 * (s - x + 1)) (cnt dg ![c0, c1, c2, c3] m (sN N) mo M l x) := by
  have hMs : a ≤ s := by rw [← hM, ← hs]; exact card_le_univ M
  have r := law_row C.cap hm m (sN N) W M l (hs.symm ▸ hx)
  rw [hM, hs] at r
  unfold nmE
  rw [if_pos ha, if_neg h0]
  set g : ℕ → ℕ → ℕ := fun n S => nth 0 (nth [] (frG (bsL te tr (2 ^ (W * 16))) CP CN q) n) S with hg
  have key : rowZ dg ![c0, c1, c2, c3] mo (gV N m W) (((2 ^ W) ^ 16 : ℕ) : ℤ) a (s - a) x = (kRf OP g a (s - a) x : ℤ) - kRf ON g a (s - a) x := by
    unfold rowZ kRf
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv' := mem_range.mp hv
    split_ifs with hx'
    · rw [← mul_sub, ← sum_sub_distrib]
      refine congrArg _ (sum_congr rfl fun S hS => ?_)
      have e := frG_ok hm t1 t2 hQ hc q (2 ^ (W * 16)) (n := s - a - (x - v)) (by omega) (mem_range.mp hS)
      rw [← hO v (a - v) S (by omega) (mem_range.mp hS), ← pow_mul 2 W 16, ← e]; ring
    · simp
  change rowZ dg ![c0, c1, c2, c3] mo (gV N m W) _ a (s - a) x = _ at r
  rw [key] at r
  omega

/-- Hits only. -/
noncomputable def cn8 (mo : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (l : L16) (x j : ℕ) : ℕ := ∑ r ∈ (univ : Finset (Z → L16)).filter fun r => hs univ {l} r = x, if 16 * hs univ (Ex mo l) r + 15 = j then 1 else 0
theorem nm_cn8 {mo te tr : ℕ} (hm : Mo mo) (t1 : tE mo = te) (t2 : tR mo = tr) (W : ℕ) (OP ON : List (List (List ℕ))) (g : ℕ → ℕ → ℕ)
    {Z : Type} [Fintype Z] [DecidableEq Z] (l : L16) {s x : ℕ} (hZ : Fintype.card Z = s) (hx : x ≤ s) : nmE W te tr OP ON g s 8 x = pack W (16 * (s - x + 1)) (cn8 mo (Z := Z) l x) := by
  have e : ∀ Y : ℤ, ∑ y ∈ range (s + 1), (∑ r ∈ (univ : Finset (Z → L16)).filter fun r => hs univ {l} r = y, (((2 ^ W) ^ 16 : ℕ) : ℤ) ^ hs univ (Ex mo l) r) * Y ^ y =
      ∑ y ∈ range (s + 1), ((s.choose y : ℤ) * (te * (((2 ^ W) ^ 16 : ℕ) : ℤ) + tr) ^ (s - y)) * Y ^ y := fun Y => by
    have e1 : ∑ r : Z → L16, ∏ i, yw mo l Y (((2 ^ W) ^ 16 : ℕ) : ℤ) (r i) = (Y + (te * (((2 ^ W) ^ 16 : ℕ) : ℤ) + tr)) ^ s := by rw [sum_fn, yw_sum hm, t1, t2, hZ, add_assoc]
    rw [add_pow] at e1
    refine Eq.trans ?_ (e1.trans (sum_congr rfl fun y _ => by ring))
    simp only [sum_filter, sum_mul, yw_prod]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have := hs_two mo l r
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq (range (s + 1)), if_pos (mem_range.mpr (by omega)), mul_comm]
  have c := coef_eq e (Nat.lt_succ_of_le hx)
  unfold nmE cn8
  rw [if_neg (by omega), ← P512S.group (W := W) _ (16 * (s - x + 1)) (fun _ => 1) (fun r => 16 * hs univ (Ex mo l) r + 15) fun r hr => ?_]
  · have c' : s.choose x * (te * (2 ^ W) ^ 16 + tr) ^ (s - x) = ∑ r ∈ (univ : Finset (Z → L16)).filter fun r => hs univ {l} r = x, ((2 ^ W) ^ 16) ^ hs univ (Ex mo l) r := by exact_mod_cast c.symm
    rw [c', sum_mul]
    exact sum_congr rfl fun r _ => by rw [one_mul, pow_add, pow_mul]
  · have h1 := hs_two mo l r
    rw [(mem_filter.mp hr).2] at h1
    omega

theorem OWTW_sh (wb : ℕ → ℕ → ℕ → ℕ → ℕ) (N m W neg c0 c1 c2 c3 z0 z1 z2 z3 : ℕ) : OSh (OWTW wb N m W neg c0 c1 c2 c3 z0 z1 z2 z3) := fun v w h => by
  unfold OWTW ownT
  rw [tb_rl, nth_rl _ _ (by omega), tb_rl, nth_rl _ _ (by simp only [Nat.sub_eq]; omega), tb_rl]; simp [rl]

theorem nm_cntW {Om : Type} [Fintype Om] {dg : Om → Fin 4 → ℕ} {wb : ℕ → ℕ → ℕ → ℕ → ℕ} {N c0 c1 c2 c3 mo te tr m W q : ℕ} (C : CodeOKW dg wb N c0 c1 c2 c3) (hm : Mo mo) (t1 : tE mo = te) (t2 : tR mo = tr) (hQ : ∀ Q, nE mo Q ≤ te ∧ nR mo Q ≤ tr)
    {CP CN : List (List ℕ)} (hc : CfOK mo te tr CP CN) {OP ON : List (List (List ℕ))}
    (hO : ∀ v w S, v + w < 8 → S < 16 → (at3 OP v w S : ℤ) - at3 ON v w S = OZ dg ![c0, c1, c2, c3] mo (gV N m W) (((2 ^ W) ^ 16 : ℕ) : ℤ) v w S)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) {s a x : ℕ} (hs : Fintype.card Z = s) (hq : s ≤ q) (hM : M.card = a) (ha : a < 8) (hx : x ≤ s) (h0 : a + x ≠ 0) :
    nmE W te tr OP ON (fun n S => nth 0 (nth [] (frG (bsL te tr (2 ^ (W * 16))) CP CN q) n) S) s a x = pack W (16 * (s - x + 1)) (cnt dg ![c0, c1, c2, c3] m (sN N) mo M l x) := by
  have hMs : a ≤ s := by rw [← hM, ← hs]; exact card_le_univ M
  have r := law_row C.cap hm m (sN N) W M l (hs.symm ▸ hx)
  rw [hM, hs] at r
  unfold nmE
  rw [if_pos ha, if_neg h0]
  set g : ℕ → ℕ → ℕ := fun n S => nth 0 (nth [] (frG (bsL te tr (2 ^ (W * 16))) CP CN q) n) S with hg
  have key : rowZ dg ![c0, c1, c2, c3] mo (gV N m W) (((2 ^ W) ^ 16 : ℕ) : ℤ) a (s - a) x = (kRf OP g a (s - a) x : ℤ) - kRf ON g a (s - a) x := by
    unfold rowZ kRf
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv' := mem_range.mp hv
    split_ifs with hx'
    · rw [← mul_sub, ← sum_sub_distrib]
      refine congrArg _ (sum_congr rfl fun S hS => ?_)
      have e := frG_ok hm t1 t2 hQ hc q (2 ^ (W * 16)) (n := s - a - (x - v)) (by omega) (mem_range.mp hS)
      rw [← hO v (a - v) S (by omega) (mem_range.mp hS), ← pow_mul 2 W 16, ← e]; ring
    · simp
  change rowZ dg ![c0, c1, c2, c3] mo (gV N m W) _ a (s - a) x = _ at r
  rw [key] at r
  omega
end P512E
