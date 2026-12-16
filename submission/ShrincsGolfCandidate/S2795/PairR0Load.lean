-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairR0Chain
/-! Round 1 on top of the round-2 bounds gives what round 0 needs; the theorem for one load. -/
namespace P512S
set_option linter.unusedSectionVars false
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-- `f` dominates a family of round 1: `B` is its table, `t0`, `v0` its weights before rounding. -/
structure Dom (q : ℕ) (f : Fm0) (B : ℕ → ℕ → ℕ → ℕ → ℚ) (t0 v0 : ℚ) : Prop where
  V : ∀ a b a' b', a + b + a' + b' ≤ q → B a b a' b' ≤ f.V a b a' b'
  t : t0 ≤ f.t
  v : v0 ≤ f.v
theorem Dom.le {q : ℕ} {f : Fm0} {B : ℕ → ℕ → ℕ → ℕ → ℚ} {t0 v0 : ℚ} (h : Dom q f B t0 v0) (ok : f.Ok q) (ht : 0 ≤ t0) (hv : 0 ≤ v0) {a b a' b' : ℕ} (hq : a + b + a' + b' ≤ q) (H C : ℕ) :
    B a b a' b' * t0 ^ H * v0 ^ C ≤ f.V a b a' b' * f.t ^ H * f.v ^ C := by
  have V0 := ok.V0 a b a' b' hq
  have t1 := ok.t0
  calc _ ≤ f.V a b a' b' * t0 ^ H * v0 ^ C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.V a b a' b' hq) (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h.t H) V0) (pow_le_pow_left₀ hv h.v C) (by positivity) (by positivity)

/-- **Round 1 for round 0.** `VX` bounds the whole value at round 2, `VO` the part with another path. The tables of `X` dominate the values of the four relations. -/
theorem r1_val {q : ℕ} (hI : Fintype.card I = q) {κ κV κO e2 e1 kb kh : ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} {W W' VX VO Y : Tab} {fs gs : List Fam} {u : Fam → ℚ} {E2 : ℕ → ℕ → ℚ}
    {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ}
    -- bounds at round 2
    (h : In2 q κ K1 W W' fs u gs Φ) (cV : HClo q κV VX) (mV : MOK Φ VX) (cO : HClo q κO VO) (mO : ∀ p t, Ψ p t ≤ VO (sA p t) (sB p t) (sH p t))
    (E20 : ∀ x y, x + y ≤ q → 0 ≤ E2 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) (m2 : M2OK Φ fun a a' c H => E2 a a' * e2 ^ c * e1 ^ H)
    (hb : YClo q kb Y) (hh : HClo q kh Y) (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h')
    -- local tables of round 1
    {KO KV K0 : Tb3} {T : L16 → Tb4} {T8 : Fam → Tb4} {J : Tb4} {S : L16 → Tb4} {S8 : Fam → Tb4} {w : ℕ → Tb4} {w8 : Fam → ℕ → Tb4} {KFH KFD : Fam → Tb3} {KH KD : L16 → Tb3}
    (hKO : K2OK q κO KO) (hKV : K2OK q κV KV) (hT : TDOK q κ T) (hT8 : ∀ g ∈ gs, T8OK q g.e0 (T8 g)) (hJ : J1OK q κV J) (hS : SDOK q κ S) (hS8 : ∀ g ∈ gs, S8OK q g.e0 (S8 g))
    (hw : Rt q (fun a b x z => ∑ e ∈ E14, S e a b x z) w) (hw8 : ∀ g ∈ gs, Rt q (S8 g) (w8 g)) (hK0 : KWOK q e1 1 K0) (hKFH : ∀ g ∈ gs, KWOK q g.be g.e0 (KFH g))
    (hKFD : ∀ g ∈ gs, KWOK q g.e1 g.e0 (KFD g)) (hKH : KPOK q kh kb KH) (hKD : KPOK q kh kh KD)
    -- tables of round 1
    {X : R1T} (hX : X.Ok q) (hPH : PrOK q (14 / 16) KH Y X.PH) (hPD : PrOK q ((12 + 2 * kh) / 16) KD Y X.PD) {f0 : Fm0} {fh fd : Fam → Fm0}
    (dO : ∀ a b h, a + b + h ≤ q → ∑ x ∈ range (a + b + 1), KO a b x * b16 (14 / 16) VO x h (q - a - b - h) +
      dmV K1 W W' fs u gs (fun x z => ∑ e ∈ E14, T e a b x z) (fun g => T8 g a b) (a + b) h (q - a - b - h) ≤ X.MO a b h)
    (dV' : ∀ a b h, a + b + h ≤ q → ∑ x ∈ range (a + b + 1), KV a b x * b16 (14 / 16) VX x h (q - a - b - h) +
      dmV K1 W W' fs u gs (fun x z => ∑ e ∈ E14, T e a b x z) (fun g => T8 g a b) (a + b) h (q - a - b - h) ≤ X.MT a b h)
    (dU : ∀ a a' c H, a + a' + c + H ≤ q → ∑ x ∈ range (a + a' + c + 1), J a a' c x * b16 (14 / 16) VX x H (q - (a + a' + c) - H) +
      dmV K1 W W' fs u gs (w a a' c) (fun g => w8 g a a' c) (a + a' + c) H (q - (a + a' + c) - H) ≤ X.U a a' c H)
    (lH : X.fH = f0 :: gs.map fh) (lD : X.fD = gs.map fd) (d0 : Dom q f0 (mg2 K0 E2) ((14 + e2 + e1) / 16) ((14 + 2 * e1) / 16))
    (dH : ∀ g ∈ gs, Dom q (fh g) (mg2 (KFH g) g.E) ((14 * g.e0 + 2 * g.be) / 16) ((14 * g.e0 + 2 * g.e1) / 16))
    (dD : ∀ g ∈ gs, Dom q (fd g) (fun a b a' b' => 2 * mg2 (KFD g) g.E a b a' b') ((14 * g.e0 + g.be + g.e1) / 16) ((14 * g.e0 + 2 * g.e1) / 16)) :
    Val1 q X (pairRound1 (n := n) Φ) (ownRound1 Φ Ψ) := by
  have st : ∀ (p : I → Own1 n) t, s1A p t + s1B p t + s1H p t ≤ q := fun p t => by rw [← card1L, ← hI]; exact card_le_univ _
  have okH : ∀ f ∈ X.fH, f.Ok q := fun f hf => hX.f 0 f (by simpa [R1T.fs] using hf)
  have okD : ∀ f ∈ X.fD, f.Ok q := fun f hf => hX.f 1 f (by simpa [R1T.fs] using hf)
  refine ⟨fun p t => ?_, fun p t => ?_, fun p t t' hg hne => ?_, fun p t t' ht hg => ?_, fun p t t' ht => ?_⟩
  · have h' : In2 q κ K1 W W' fs u gs fun P s s' => if s = s' then Ψ P s else Φ P s s' :=
      { h with
        d := fun p t t' ht => by beta_reduce; rw [if_neg fun e => ht (by rw [e])]; exact h.d p t t' ht
        m := fun p t t' ht hne => by beta_reduce; rw [if_neg fun e => hne (by rw [e])]; exact h.m p t t' ht hne }
    exact (r1_M hI h' cO (fun p t => by beta_reduce; rw [if_pos rfl]; exact mO p t) hKO hT hT8 p t).trans (dO _ _ _ (st p t))
  · exact (r1_M hI h cV mV hKV hT hT8 p t).trans (dV' _ _ _ (st p t))
  · obtain ⟨c, r⟩ := r1_P2 hI h cV mV hJ hS hS8 hw hw8 p t t' hg hne rfl
    refine r.trans (dU _ _ _ _ ?_)
    have := st p t; have := card1G p t; omega
  · refine (r1_H hI E20 e20 e10 h.hg hb hh m2 h.m d hK0 hKFH hKH hPH p t t' ht hg).trans ?_
    obtain ⟨a1, a2, a3, a4⟩ := stF hg p
    have : Nonempty (Own1 n) := ⟨t⟩
    have s := nc_sum (clF t t') univ p
    rw [card_univ, hI] at s
    have g1 := card1G p t
    have g2 := card1G p t'
    have cq : s1A p t + s1B p t + s1A p t' + s1B p t' ≤ q := by omega
    unfold hV
    rw [lH, List.map_cons, List.sum_cons, List.map_map]
    refine add_le_add (add_le_add (d0.le (okH f0 (by simp [lH])) (by positivity) (by positivity) cq _ _) (List.sum_le_sum fun g hgm => ?_)) le_rfl
    have ok := h.hg g hgm
    have := ok.be0; have := ok.e10; have := ok.e00
    exact (dH g hgm).le (okH _ (by rw [lH]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hgm))) (by positivity) (by positivity) cq _ _
  · refine (r1_D hI h.hg hb.toYOk hh h.m d hKFD hKD hPD p t t' ht).trans ?_
    obtain ⟨a1, a2, a3, a4⟩ := stF (fun h => ht (by rw [h.2])) p
    have : Nonempty (Own1 n) := ⟨t⟩
    have s := nc_sum (clF t t') univ p
    rw [card_univ, hI] at s
    have g1 := card1G p t
    have g2 := card1G p t'
    have cq : s1A p t + s1B p t + s1A p t' + s1B p t' ≤ q := by omega
    unfold dV
    rw [lD, List.map_map, ← List.sum_map_mul_left]
    refine add_le_add (List.sum_le_sum fun g hgm => ?_) le_rfl
    have ok := h.hg g hgm
    have := ok.be0; have := ok.e10; have := ok.e00
    refine le_trans (le_of_eq ?_) ((dD g hgm).le (okD _ (by rw [lD]; exact List.mem_map_of_mem hgm)) (by positivity) (by positivity) cq _ _)
    ring

/-- **One load, all rounds.** If round 1 (for the exact later value) obeys the tables `X` (`r1_val`), the pair sum over all paths is at most `r0B`. -/
theorem pair_load (h2 : 2 ≤ go) (hg : 1 ≤ g) {q k : ℕ} (hI : Fintype.card I = q) {Λ : Type} [Fintype Λ] (cL : (I → Owner) → Owner → Λ → ℚ) {X : R1T} (hX : X.Ok q) {L : R0T} (hL : L.Ok q X)
    (hV : Val1 (n := go * 2) q X (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))) :
    (ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Own0 (go * 2) g) fun p => ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → L16) fun r =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Wd0) fun v => ShrincsGolfCandidate.M167_2832.OccFirewall.umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Pth0 (go * 2) g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v h t * cov0 cL p r v h t') ≤ r0B q go g X L :=
  (pairSum_paths k cL).symm.trans_le (r0_bound h2 hg hI hX hL hV)
end P512S
