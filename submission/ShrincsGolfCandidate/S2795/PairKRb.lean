import ShrincsGolfCandidate.S2795.PairKRa
set_option debug.skipKernelTC true
namespace P512K
open P512S Finset P512P P512V
open P512G hiding cond_ble an_eq
set_option exponentiation.threshold 100000
def sT (s : ℕ) (T δ : ℕ → ℕ → ℚ) : ℚ := ∑ x ∈ range (s + 1), ∑ z ∈ range (s - x + 1), T x z * δ x z
theorem dm_eq (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : D.m S T T8 s H O = sT s T (fun x z => d1V (k1Q PD0.KT) D.W D.G [F1 S, F2 S] (D.u S) s x z H O) + sT s T8 (fun x z => m81 (G1 S) x z H O) + sT s T8 (fun x z => m81 (G2 S) x z H O) := by
  unfold Dt1.m dmV sT
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]; ring
structure StOk (q : ℕ) (S : St) (L : Lc) (c : Ck) : Prop where
  A : stA q S c = true
  bW : stB 272 1 14 16 q c.W c.bW = true
  bG : stB 272 1 14 16 q c.G c.bG = true
  bX : stB 272 1 14 16 q c.VX c.bX = true
  bO : stB 272 1 14 16 q c.VO c.bO = true
  bH : stB 272 1 14 16 q c.Y c.bH = true
  bD : stB 544 1024 14746 16384 q c.Y c.bD = true
  F1 : stF q L.K1 S.f1 c.F1 = true
  F2 : stF q L.K1 S.f2 c.F2 = true
  S1 : stS q c.F1 = true
  S2 : stS q c.F2 = true
  d : ∀ s ≤ q, ∃ a n, a ≤ s ∧ s < a + n ∧ stD q S c a n = true
  T : stT q S L c = true
  O : stM q S S.eO 1382 c.DT c.bO L.KO c.o.MO = true
  M : stM q S S.eV 1434 c.DT c.bX L.KV c.o.MT = true
  H : stP q L.KH c.bH c.o.PH = true
  D : stP q L.KD c.bD c.o.PD = true
  U : stU q S L.J c.bX c.DS c.D8 c.o.U = true
def th (T : P512K.T3) (a a' c : ℕ) : ℚ := 2 ^ lg (rd3 T a (a' + c) 0) (rd3 T a' (a + c) 0) / 2 ^ lg (rd3 T a' (a + c) 0) (rd3 T a (a' + c) 0)
def wR (T : P512K.T3) (K : Tb4) (a a' c x z : ℕ) : ℚ := (th T a a' c * K a (a' + c) x z + (th T a a' c)⁻¹ * K a' (a + c) z x) / 2
noncomputable def mkD (S : St) (c : Ck) (V : ℕ → Tb4) : Dt1 where
  W := tabQ c.W S.eW
  G := tabQ c.G S.eG
  VX := tabQ c.VX S.eV
  VO := tabQ c.VO S.eO
  Y := tabQ c.Y S.eY
  u1 := (fU S.f1 : ℚ) / 2 ^ 19
  u2 := (fU S.f2 : ℚ) / 2 ^ 19
  w := wR c.DS fun a b x z => ∑ e ∈ E14, P512G.t4 8 (P512G.uS (P512G.rA e)) a b x z
  w8 := wR c.D8 (P512G.t4 8 P512G.uS8)
  MO := tabQ c.o.MO (S.eO + 40)
  MT := tabQ c.o.MT (S.eV + 40)
  U := P512Z.uQ c.o.U (S.eV + 40)
  V0 := V 0
  V1 := V 1
  V2 := V 2
  V3 := V 3
  V4 := V 4
  PH := tabQ c.o.PH S.eY
  PD := tabQ c.o.PD S.eY
section
variable {q : ℕ} {S : St} {L : Lc} {c : Ck}
theorem StOk.a (h : StOk q S L c) : (bd3 (2 ^ 64) c.W = true ∧ bd3 (2 ^ 64) c.G = true ∧ bd3 (2 ^ 64) c.VX = true ∧ bd3 (2 ^ 64) c.VO = true ∧ bd3 (2 ^ 64) c.Y = true) ∧
    (ckG q S.W c.W = true ∧ ckG q S.X c.G = true ∧ ckG q S.V c.VX = true ∧ ckG q S.O c.VO = true ∧ ckG q S.Y c.Y = true) ∧ ckM q c.W = true ∧ ckM q c.G = true ∧ ckM q c.Y = true ∧ ckB q 3994 c.Y = true ∧
      ckH q 1229 c.W = true ∧ ckH q 1229 c.G = true ∧ ckH q 1382 c.VX = true ∧ ckH q 1536 c.VO = true ∧ ckH q 1229 c.Y = true := by
  have h := h.A
  unfold stA at h
  obtain ⟨a1, h⟩ := cnd h; obtain ⟨a2, h⟩ := cnd h; obtain ⟨a3, h⟩ := cnd h; obtain ⟨a4, h⟩ := cnd h; obtain ⟨a5, h⟩ := cnd h
  obtain ⟨b1, h⟩ := cnd h; obtain ⟨b2, h⟩ := cnd h; obtain ⟨b3, h⟩ := cnd h; obtain ⟨b4, h⟩ := cnd h; obtain ⟨b5, h⟩ := cnd h
  obtain ⟨c1, h⟩ := cnd h; obtain ⟨c2, h⟩ := cnd h; obtain ⟨c3, h⟩ := cnd h; obtain ⟨c4, h⟩ := cnd h; obtain ⟨c5, h⟩ := cnd h
  obtain ⟨c6, h⟩ := cnd h; obtain ⟨c7, h⟩ := cnd h; obtain ⟨c8, h⟩ := cnd h
  exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, c1, c2, c3, c4, c5, c6, c7, c8, h⟩
def k8v (q : ℕ) (S : St) (T : T2) : ℕ → ℕ → ℕ → ℕ := k8 q (eDq S) (t8 q T (e8 q S.n1.E)) (t8 q T (e8 q S.n2.E)) (pwL q (14 * S.n1.e0 + 2 * S.n1.be) (2 ^ 20)) (pwL q (14 * S.n1.e0 + 2 * S.n1.e1) (2 ^ 20)) (pwL q (14 * S.n2.e0 + 2 * S.n2.be) (2 ^ 20)) (pwL q (14 * S.n2.e0 + 2 * S.n2.e1) (2 ^ 20)) (2 * S.h1 - 48) (2 * S.h2 - 48)
theorem k8F_eq {β : Type} (T : T2) (k : (ℕ → ℕ → ℕ → ℕ) → β) : k8F q S T k = k (k8v q S T) := by
  unfold k8F; rw [fL_eq, fL_eq, fLL_eq, fLL_eq, fL_eq, fL_eq, fL_eq, fL_eq, fN_eq, fN_eq, fN_eq]; rfl
structure TOk (q : ℕ) (S : St) (L : Lc) (c : Ck) : Prop where
  e1 : bd2 (2 ^ 112) S.n1.E = true
  e2 : bd2 (2 ^ 112) S.n2.E = true
  h1 : 48 ≤ 2 * S.h1
  h2 : 48 ≤ 2 * S.h2
  dt : ∀ {a b H}, a + b + H ≤ q → rd3 c.DT a b H = d14 L.T c.d (min a 8) (a + b - min a 8) H + k8v q S L.T8 (min a 8) (a + b - min a 8) H
  ds : ∀ {a b H}, a + b + H ≤ q → rd3 c.DS a b H = d14 L.S c.d (min a 8) (a + b - min a 8) H
  d8 : ∀ {a b H}, a + b + H ≤ q → rd3 c.D8 a b H = k8v q S L.S8 (min a 8) (a + b - min a 8) H
theorem StOk.t (h : StOk q S L c) : TOk q S L c := by
  have h := h.T
  unfold stT at h
  obtain ⟨a1, h⟩ := cnd h; obtain ⟨a2, h⟩ := cnd h; obtain ⟨a3, h⟩ := cnd h; obtain ⟨a4, h⟩ := cnd h; obtain ⟨a5, h⟩ := cnd h; obtain ⟨a6, h⟩ := cnd h
  rw [k8F_eq] at a5 h
  have a5 := eq3_eq a5; have a6 := eq3_eq a6; have h := eq3_eq h
  exact ⟨a1, a2, Nat.le_of_ble_eq_true a3, Nat.le_of_ble_eq_true a4, fun hs => by rw [← a5, t3b_rd _ hs]; rfl, fun hs => by rw [← a6, t3b_rd _ hs], fun hs => by rw [← h, t3b_rd _ hs]⟩
end
end P512K
