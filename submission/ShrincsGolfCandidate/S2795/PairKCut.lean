-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKTb
/-! # Round 0 of the pair table in parts (`PairKCut.lean`)

`run2` from one kernel check for each form, so that a large load needs less memory at a time. -/
namespace P512K
open P512G P512S PD0
set_option exponentiation.threshold 100000
set_option linter.unusedVariables false
/-- The value is `a`, and `[b]` for the groups. -/
def e1 (a b : ℕ) (s : ℕ) (v : List ℕ) : Bool := Nat.beq s a &. List.casesOn v false fun x t => Nat.beq x b &. List.casesOn t true fun _ _ => false
theorem cut_and {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> simp_all
theorem cut_mk {a b : Bool} (h : a = true) (k : b = true) : cond a b false = true := by rw [h]; exact k
theorem e1_ok {a b s : ℕ} {v : List ℕ} {k : ℕ → List ℕ → Bool} (h : e1 a b s v = true) (hk : k a [b] = true) : k s v = true := by
  unfold e1 at h
  obtain ⟨e, h1⟩ := cut_and h
  obtain rfl := Nat.eq_of_beq_eq_true e
  clear h
  rcases v with _ | ⟨x, t⟩
  · exact Bool.noConfusion (show false = true from h1)
  have h2 : cond (Nat.beq x b) (List.casesOn t true fun _ _ => false) false = true := h1
  clear h1
  obtain ⟨f, h3⟩ := cut_and h2
  obtain rfl := Nat.eq_of_beq_eq_true f
  clear h2
  rcases t with _ | ⟨y, t⟩
  · exact hk
  · exact Bool.noConfusion (show false = true from h3)
/-- Form 0 of `run2`. -/
def p0 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := frm q go (w9 *. Nat.succ q) (get [] L0.K 0) S.E (get [] L0.S 0) 1233 1058 1048577 (S.eE +. 20) (mkC go 1 (go -. 1) (6 *. go -. 2) 0) (mkC go 2 (go -. 2) (6 *. go -. 4) 0) (mkC go 2 (go -. 1) (6 *. go -. 6) 0) (mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP 0, get [] G.2.1.FQ 0)) Gs) k
/-- Form 1 of `run2`. -/
def p1 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := frm q go (w9 *. Nat.succ q) (get [] L0.K 1) S.n1.E (get [] L0.S 1) 1256 1102 1 (2 *. S.h1) (mkC go 1 (go -. 1) (6 *. go -. 2) 0) (mkC go 2 (go -. 2) (6 *. go -. 4) 0) (mkC go 2 (go -. 1) (6 *. go -. 6) 0) (mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP 1, get [] G.2.1.FQ 1)) Gs) k
/-- Form 2 of `run2`. -/
def p2 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := frm q go (w9 *. Nat.succ q) (get [] L0.K 2) S.n2.E (get [] L0.S 2) 1353 1073 1 (2 *. S.h2) (mkC go 1 (go -. 1) (6 *. go -. 2) 0) (mkC go 2 (go -. 2) (6 *. go -. 4) 0) (mkC go 2 (go -. 1) (6 *. go -. 6) 0) (mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP 2, get [] G.2.1.FQ 2)) Gs) k
/-- Form 3 of `run2`. -/
def p3 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := frm q go (w9 *. Nat.succ q) (get [] L0.K 3) S.n1.E (get [] L0.S 3) 1179 1102 2 (2 *. S.h1) (mkC go 1 (go -. 1) 0 (7 *. go -. 3)) (mkC go 2 (go -. 2) 0 (7 *. go -. 6)) (mkC go 2 (go -. 1) 0 (7 *. go -. 7)) (mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP 3, get [] G.2.1.FQ 3)) Gs) k
/-- Form 4 of `run2`. -/
def p4 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := frm q go (w9 *. Nat.succ q) (get [] L0.K 4) S.n2.E (get [] L0.S 4) 1213 1073 2 (2 *. S.h2) (mkC go 1 (go -. 1) 0 (7 *. go -. 3)) (mkC go 2 (go -. 2) 0 (7 *. go -. 6)) (mkC go 2 (go -. 1) 0 (7 *. go -. 7)) (mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP 4, get [] G.2.1.FQ 4)) Gs) k
/-- Form 5 of `run2`. -/
def p5 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := prd q go 28 S.eY o.PH L0.SH (mkC go 1 (go -. 1) (6 *. go -. 2) 0) (mkC go 2 (go -. 2) (6 *. go -. 4) 0) (mkC go 2 (go -. 1) (6 *. go -. 6) 0) (mp (fun G => (G.2.1.PPH, G.2.1.PQH)) Gs) k
/-- Form 6 of `run2`. -/
def p6 (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) : Bool := prd q go 0 S.eY o.PD L0.SD (mkC go 1 (go -. 1) 0 (7 *. go -. 3)) (mkC go 2 (go -. 2) 0 (7 *. go -. 6)) (mkC go 2 (go -. 1) 0 (7 *. go -. 7)) (mp (fun G => (G.2.1.PPD, G.2.1.PQD)) Gs) k
/-- What is left of `run2` once the values of the forms are known. -/
def rst (q go : ℕ) (S : St) (L0 : Ls0) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (s0 s1 s2 s3 s4 s5 s6 : ℕ) (v0 v1 v2 v3 v4 v5 v6 : List ℕ) : Bool :=
  fN (w9 *. Nat.succ q) fun R => wi (fun i => get [] L0.K i) fun K => wi (fun i => get [] L0.S i) fun T =>
  fN (pk B9 (eL q (24 *. go -. 12) 16)) fun eM => fN (pk B9 (eL q (24 *. go -. 24) 16)) fun eU => fLL (w2 q (go -. 1) (7 *. go -. 3)) fun wM => fLL (w2 q (go -. 2) (7 *. go -. 6)) fun wU =>
  fLL (tab (Nat.succ q) fun x => gM q wM o.MO x) fun GO => fLL (tab (Nat.succ q) fun x => gM q wM o.MT x) fun GT => fL3 (tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => gU q wU o.U x z) fun GU =>
  bd2 (2 ^. 200) GO &. bd2 (2 ^. 200) GT &. bd3 (2 ^. 200) GU &.
  wi (mkC go 1 (go -. 1) (6 *. go -. 2) 0) fun hS => wi (mkC go 2 (go -. 2) (6 *. go -. 4) 0) fun hP => wi (mkC go 2 (go -. 1) (6 *. go -. 6) 0) fun hQ =>
  wi (mkC go 1 (go -. 1) 0 (7 *. go -. 3)) fun dS => wi (mkC go 2 (go -. 2) 0 (7 *. go -. 6)) fun dP => wi (mkC go 2 (go -. 1) 0 (7 *. go -. 7)) fun dQ =>
  wi (fun i => mp (fun G : ℕ × Lg0 × ℕ => (get [] G.2.1.FP i, get [] G.2.1.FQ i)) Gs) fun F =>
  al (fun i => wi (get (0, ⟨[], [], [], [], [], [], [], []⟩, 0) Gs i) fun G => Nat.ble ((rs (208 +. S.eO) XS (mP q R eM G.2.1.K2 GO) +. (G.1 -. 1) *. rs (208 +. S.eV) XS (mP q R eM L0.J GT) +. G.1 *. ((go -. 1) *. rs (264 +. S.eV) XS (uP q R eU G.2.1.KU GU) +.
    (s0 +. s1 +. s2 +. s3 +. s4 +. s5 +. s6 +. get 0 v0 i +. get 0 v1 i +. get 0 v2 i +. get 0 v3 i +. get 0 v4 i +. get 0 v5 i +. get 0 v6 i))) *. fct q *. 2 ^. 320) (G.2.2 *. (2 *. go) ^. q *. 2 ^. XS)) (List.range Gs.length)
theorem wi_e {α β : Type} (a : α) (k : α → β) : wi a k = k a := rfl
theorem frm_cut {q go R : ℕ} {K : P512K.T3} {E S : T2} {t v m s : ℕ} {cS cP cQ : CeN} {Gs : List (List (ℕ × List ℕ) × List (ℕ × List ℕ))} {k : ℕ → List ℕ → Bool} {a b : ℕ} (h : frm q go R K E S t v m s cS cP cQ Gs (e1 a b) = true) (hk : k a [b] = true) :
    frm q go R K E S t v m s cS cP cQ Gs k = true := by
  unfold frm at h ⊢
  rw [fL_eq, fL_eq] at h ⊢
  obtain ⟨h1, h⟩ := cut_and h
  obtain ⟨h2, h⟩ := cut_and h
  refine cut_mk h1 (cut_mk h2 ?_)
  rw [fLL_eq, fLL_eq] at h ⊢
  beta_reduce at h ⊢
  rw [fL_eq] at h ⊢
  obtain ⟨h3, h⟩ := cut_and h
  refine cut_mk h3 ?_
  rw [fN_eq, fL_eq] at h ⊢
  obtain ⟨h4, h⟩ := cut_and h
  refine cut_mk h4 ?_
  rw [fN_eq, fL_eq] at h ⊢
  obtain ⟨h5, h⟩ := cut_and h
  refine cut_mk h5 ?_
  rw [fN_eq, fN_eq, fL_eq] at h ⊢
  exact e1_ok h hk
theorem prd_cut {q go C eY : ℕ} {P : P512K.T3} {S : T2} {cS cP cQ : CeN} {Gs : List (List (ℕ × List ℕ) × List (ℕ × List ℕ))} {k : ℕ → List ℕ → Bool} {a b : ℕ} (h : prd q go C eY P S cS cP cQ Gs (e1 a b) = true) (hk : k a [b] = true) :
    prd q go C eY P S cS cP cQ Gs k = true := by
  unfold prd at h ⊢
  beta_reduce at h ⊢
  rw [fN_eq, fLL_eq, fL3_eq] at h ⊢
  obtain ⟨h1, h⟩ := cut_and h
  refine cut_mk h1 ?_
  rw [fN_eq, fLL_eq, fL3_eq] at h ⊢
  obtain ⟨h2, h⟩ := cut_and h
  refine cut_mk h2 ?_
  rw [fN_eq, fLL_eq, fL3_eq] at h ⊢
  obtain ⟨h3, h⟩ := cut_and h
  refine cut_mk h3 ?_
  rw [fN_eq, fL_eq] at h ⊢
  exact e1_ok h hk
/-- **`run2` from its parts.** -/
theorem run2_cut {q go : ℕ} {S : St} {L0 : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℕ}
    (h0 : p0 q go S L0 o Gs (e1 a0 b0) = true) (h1 : p1 q go S L0 o Gs (e1 a1 b1) = true) (h2 : p2 q go S L0 o Gs (e1 a2 b2) = true) (h3 : p3 q go S L0 o Gs (e1 a3 b3) = true) (h4 : p4 q go S L0 o Gs (e1 a4 b4) = true) (h5 : p5 q go S L0 o Gs (e1 a5 b5) = true) (h6 : p6 q go S L0 o Gs (e1 a6 b6) = true)
    (h : rst q go S L0 o Gs a0 a1 a2 a3 a4 a5 a6 [b0] [b1] [b2] [b3] [b4] [b5] [b6] = true) : run2 q go S L0 o Gs = true := by
  unfold rst at h
  unfold run2
  rw [fN_eq, wi_e, wi_e, fN_eq, fN_eq, fLL_eq, fLL_eq, fLL_eq, fLL_eq, fL3_eq] at h ⊢
  obtain ⟨g1, h⟩ := cut_and h
  obtain ⟨g2, h⟩ := cut_and h
  obtain ⟨g3, h⟩ := cut_and h
  refine cut_mk g1 (cut_mk g2 (cut_mk g3 ?_))
  rw [wi_e, wi_e, wi_e, wi_e, wi_e, wi_e, wi_e] at h ⊢
  unfold p0 at h0; unfold p1 at h1; unfold p2 at h2; unfold p3 at h3; unfold p4 at h4; unfold p5 at h5; unfold p6 at h6
  exact frm_cut h0 (frm_cut h1 (frm_cut h2 (frm_cut h3 (frm_cut h4 (prd_cut h5 (prd_cut h6 h))))))
end P512K
