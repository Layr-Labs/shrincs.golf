import ShrincsGolfCandidate.S2795.PairKRc
import ShrincsGolfCandidate.S2795.PairKVc
import ShrincsGolfCandidate.S2795.PairKVe
import ShrincsGolfCandidate.S2795.PairKZf
import ShrincsGolfCandidate.S2795.PairLinkAll
set_option debug.skipKernelTC true
/-! # The checks of one load give its three certificates (`PairKCt.lean`) -/
namespace P512K
open P512S Finset P512P P512V ShrincsGolfCandidate.S2795
open P512G hiding cond_ble an_eq
set_option exponentiation.threshold 100000
/-- All kernel checks of load `q`, for the numbers `B 0`, `B 1`, `B 2` to reach. -/
structure LdG (q : ℕ) (S : St) (B : ℕ → ℕ) (c : Ck) : Prop where
  s : StOk q S Lcr c
  e : bd2 (2 ^ 112) S.E = true
  v : ckV q S (La q) = true
  h16 : run2 q 8 S (La q) c.o [(1, Lgr1, B 0)] = true
  h32 : run2 q 16 S (La q) c.o [(1, Lgr1, B 1)] = true
  h64 : run2 q 16 S (La q) c.o [(2, Lgr2, B 2)] = true
def Ld (q : ℕ) (c : Ck) : Prop := LdG q (S2 q) (fun k => Sheet.at2 Sheet.Pu k q) c
theorem stP_b {q : ℕ} {K : List (ℕ × T2)} {b P : P512K.T3} (h : stP q K b P = true) : bd3 (2 ^ 69) P = true := by
  unfold stP at h; rw [fLL_eq, fL3_eq] at h
  exact (cnd (cnd (cnd (cnd h).2).2).2).2
theorem al_mk {α : Type} {f : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = true) : al f l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (f a) (al f l) false = true
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem bd3_up {m n : ℕ} (hm : m ≤ n) {P : P512K.T3} (h : bd3 m P = true) : bd3 n P = true :=
  al_mk fun R hR => al_mk fun r hr => al_mk fun a ha => Nat.ble_eq_true_of_le ((bd_ok (al_ok (al_ok h R hR) r hr) a ha).trans hm)
/-- The five forms alone. -/
noncomputable def DV (V : ℕ → Tb4) : Dt1 := ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, 0, 0, fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, V 0, V 1, V 2, V 3, V 4, fun _ _ _ => 0, fun _ _ _ => 0⟩
theorem fm_all {q : ℕ} {S : St} (hq : q ≤ 28) (h : ckV q S (La q) = true) : ∀ e, ∀ f ∈ (DV (Vi q S)).X.fs e, f.Ok q := by
  have z3 : ∀ κ : ℚ, 1 ≤ κ → HClo q κ (fun _ _ _ => 0) := fun κ hκ => ⟨hκ, fun _ _ _ _ => le_rfl, fun _ _ _ _ => by simp⟩
  have y3 : YClo q 4 (fun _ _ _ => 0) := ⟨⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩, by norm_num, fun _ _ _ _ => by simp⟩
  exact (X_ok (D := DV (Vi q S)) hq h rfl rfl rfl rfl rfl (z3 _ (by norm_num)) (z3 _ (by norm_num)) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => by simp [DV]) y3 y3 (z3 _ (by norm_num)) (z3 _ (by norm_num))).f
theorem ck12 {q : ℕ} {S : St} {A : Ls0} (h : ckV q S A = true) : ckS q S.n1.E = true ∧ ckS q S.n2.E = true := by
  unfold ckV at h
  exact ⟨(cnd (cnd h).2).1, (cnd (cnd (cnd h).2).2).1⟩
theorem num_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (hq : q ≤ 28) (h : LdG q S B c) : Num1 q S Lr (mkD S c (Vi q S)) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Vi_num hq S
  obtain ⟨s1, s2⟩ := ck12 h.v
  exact num1_ok hq lc_ok h.s s1 s2 (fm_all hq h.v) v0 v1 v2 v3 v4
theorem out_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (h : LdG q S B c) : P512Z.OuOK q S (La q) c.o (mkD S c (Vi q S)) where
  MO _ _ _ _ := le_rfl
  MT _ _ _ _ := le_rfl
  U _ _ _ _ _ := le_rfl
  V0 := z_V0 rfl
  V1 := z_V1 rfl
  V2 := z_V2 rfl
  V3 := z_V3 rfl
  V4 := z_V4 rfl
  PH := rfl
  PD := rfl
  bE := h.e
  b1 := h.s.t.e1
  b2 := h.s.t.e2
  bH := bd3_up (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (stP_b h.s.H)
  bD := stP_b h.s.D
theorem r0_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (hq : q ≤ 28) (h : LdG q S B c) : r0B q 8 1 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 0 : ℚ) / 2 ^ 320 ∧ r0B q 16 1 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 1 : ℚ) / 2 ^ 320 ∧ r0B q 16 2 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 2 : ℚ) / 2 ^ 320 := by
  have o := out_all h
  have l := z_la q (mkD S c (Vi q S))
  have g1 := z_lg1 (mkD S c (Vi q S)); have g2 := z_lg2 (mkD S c (Vi q S))
  rw [← La_J q] at g1 g2
  exact ⟨P512Z.run2_ok hq (Or.inl rfl) h.h16 l o (1, Lgr1, B 0) (List.mem_singleton.mpr rfl) le_rfl g1, P512Z.run2_ok hq (Or.inr rfl) h.h32 l o (1, Lgr1, B 1) (List.mem_singleton.mpr rfl) le_rfl g1,
    P512Z.run2_ok hq (Or.inr rfl) h.h64 l o (2, Lgr2, B 2) (List.mem_singleton.mpr rfl) one_le_two g2⟩
/-- **One load.** -/
theorem cert_ok {q : ℕ} {c : Ck} (hq : q ≤ 28) (h : Ld q c) :
    Cert Lr P512G.L0 q 8 1 (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320) ∧ Cert Lr P512G.L0 q 16 1 (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320) ∧ Cert Lr P512G.L0 q 16 2 (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320) := by
  have n := num_all hq h
  obtain ⟨a, b, d⟩ := r0_all hq h
  exact ⟨⟨_, n, a⟩, ⟨_, n, b⟩, ⟨_, n, d⟩⟩
end P512K
