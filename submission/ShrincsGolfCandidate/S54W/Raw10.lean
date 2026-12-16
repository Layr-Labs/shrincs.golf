-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Moments10
import ShrincsGolfCandidate.S54W.Directed6
import ShrincsGolfCandidate.S2795.PairKCtA
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512
namespace Pair54.Row
open P512K P512P P512S P512G P512V Finset
noncomputable section

-- The two routes can use different raised K at every load.
structure Cut where
  S : St
  C : Ck
  B : Lc
  A : Ls0
  G : Lg0
  groups : Nat
  mult : Nat

def Checked (q n : Nat) (c : Cut) : Prop :=
  StOk q c.S c.B c.C ∧ bd2 (2^112) c.S.E = true ∧ ckV q c.S c.A = true ∧
  (c.groups = 8 ∨ c.groups = 16) ∧ 1 ≤ c.mult ∧
  run2 q c.groups c.S c.A c.C.o [(c.mult,c.G,n)] = true

def forms (q : Nat) (c : Cut) (i : Nat) : Tb4 :=
  mgR q (KR c.A i) (Ei c.S i)
def hand (q : Nat) (c : Cut) := mkD c.S c.C (forms q c)

theorem form_bound {q i m s : Nat} {c : Cut} {f : Fm0} {E : P512K.T2}
    (hf : f.V = forms q c i) (hE : ∀ x y, Ei c.S i x y = m * P512Z.eQ E s x y) :
    P512Z.VOk q f (get [] c.A.K i) E m s := by
  intro a b a' b' _
  rw [hf]
  unfold forms mgR P512Z.mq
  simp only [mul_sum]
  refine sum_le_sum fun y' _ => sum_le_sum fun y _ => ?_
  have eq : KR c.A i a b y * KR c.A i a' b' y' * Ei c.S i y y' =
      (m : ℚ) * (P512Z.eQ E s y y' * P512Z.kQ (get [] c.A.K i) a b y *
        P512Z.kQ (get [] c.A.K i) a' b' y') := by
    rw [hE]; unfold KR P512Z.kQ; ring
  rw [← eq]
  split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (KR_nn _ _ _ _ _) (KR_nn _ _ _ _ _)) (Ei_nn _ _ _ _)

theorem output {q n : Nat} {c : Cut} (hc : Checked q n c) :
    P512Z.OuOK q c.S c.A c.C.o (hand q c) where
  MO _ _ _ _ := le_rfl
  MT _ _ _ _ := le_rfl
  U _ _ _ _ _ := le_rfl
  V0 := form_bound (i := 0) (c := c) rfl fun x y => by
    change _ * 1048577 / _ = _ * (_ / _)
    push_cast; rw [mul_comm, mul_div_assoc]; rfl
  V1 := form_bound (i := 1) (c := c) rfl fun x y => by rw [Nat.cast_one, one_mul]; rfl
  V2 := form_bound (i := 2) (c := c) rfl fun x y => by rw [Nat.cast_one, one_mul]; rfl
  V3 := form_bound (i := 3) (c := c) rfl fun x y => by rw [Nat.cast_ofNat]; rfl
  V4 := form_bound (i := 4) (c := c) rfl fun x y => by rw [Nat.cast_ofNat]; rfl
  PH := rfl
  PD := rfl
  bE := hc.2.1
  b1 := hc.1.t.e1
  b2 := hc.1.t.e2
  bH := bd3_up (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (stP_b hc.1.H)
  bD := stP_b hc.1.D

def price (q : Nat) (c : Cut) (L : R0T) :=
  r0B q c.groups c.mult (hand q c).X L

theorem paid {q n : Nat} {c : Cut} (hq : q ≤ 28) (hc : Checked q n c) {L : R0T}
    (hl : P512Z.LcOK L (hand q c) c.A) (hg : P512Z.LgOK L (hand q c) c.A.J c.mult c.G) :
    price q c L ≤ Loss.units 320 n :=
  P512Z.run2_ok hq hc.2.2.2.1 hc.2.2.2.2.2 hl (output hc)
    (c.mult,c.G,n) (List.mem_singleton.mpr rfl) hc.2.2.2.2.1 hg

-- Semantic premises refer to the route tables, never to the final scalar.
def Laws (U q : Nat) (c : Cut) : Prop :=
  ∃ L : R0T, P512Z.LcOK L (hand q c) c.A ∧
    P512Z.LgOK L (hand q c) c.A.J c.mult c.G ∧
    ∃ K : Visitors U q → ShrincsGolfCandidate.CodeW.Pth U →
      ShrincsGolfCandidate.CodeW.Pth U → Fin 15 → ℚ, Upper K ∧ paths K ≤ price q c L

theorem raw_bound {U q n : Nat} {c : Cut} (hq : q ≤ 28) (hc : Checked q n c)
    (h : Laws U q c) : PairLe U q (Loss.units 320 n) := by
  obtain ⟨L,hl,hg,K,hk,hm⟩ := h
  exact raw_upper hk (hm.trans (paid hq hc hl hg))
end
end Pair54.Row
