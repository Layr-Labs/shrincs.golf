import ShrincsGolfCandidate.M167_2832.SplitLit

/-!
# Heavy-path split: literal tables and their checks (`SplitTab.lean`)

`tab_eq` turns the slice checks of `SplitTab0.lean` and `SplitTabM.lean` into `KtabF is0 = literal`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

/-- Round 0: sums per flag, both signs, and the table. -/
noncomputable def A0P : List (List (List ℕ)) := splitA% 0 0
noncomputable def A0N : List (List (List ℕ)) := splitA% 0 1
noncomputable def K0L : List (List (List ℕ)) := splitK% 0
/-- Middle rounds. -/
noncomputable def AMP : List (List (List ℕ)) := splitA% 1 0
noncomputable def AMN : List (List (List ℕ)) := splitA% 1 1
noncomputable def KML : List (List (List ℕ)) := splitK% 1

/-! ### Comparison of nested lists -/

noncomputable def eqL {α : Type} (E : α → α → Bool) (l : List α) : List α → Bool :=
  List.rec (motive := fun _ => List α → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m' _ => cond (E a b) (ih m') false) m) l

theorem eqL_eq {α : Type} {E : α → α → Bool} (hE : ∀ a b, E a b = true → a = b) :
    ∀ l m : List α, eqL E l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: m, h => by
    have h' : cond (E a b) (eqL E l m) false = true := h
    cases hab : E a b with
    | false => rw [hab] at h'; exact Bool.noConfusion h'
    | true => rw [hab] at h'; rw [hE a b hab, eqL_eq hE l m h']

noncomputable def eq2 : List (List ℕ) → List (List ℕ) → Bool := eqL (eqL Nat.beq)
theorem eq2_eq : ∀ l m, eq2 l m = true → l = m := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true)
noncomputable def eq3 : List (List (List ℕ)) → List (List (List ℕ)) → Bool := eqL eq2
theorem eq3_eq : ∀ l m, eq3 l m = true → l = m := eqL_eq eq2_eq

/-! ### Slices -/

/-- Sums of the flags in `l`. -/
noncomputable def ckA (TT : A4) (n0 n1 n2 n3 lg : ℕ) (AP AN : List (List (List ℕ))) (l : List ℕ) : Bool :=
  f4 (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) fun G =>
    List.rec (motive := fun _ => Bool) true (fun i _ ih => f2 (pts TT G n0 n1 n2 n3 (get (true, true, true, true) FL i)) fun L =>
      cond (f2 (spl 0 1 L) fun P => eq2 (t28 P) (get [] AP i)) (cond (f2 (spl 1 0 L) fun N => eq2 (t28 N) (get [] AN i)) ih false) false) l

/-- The table from the sums. -/
noncomputable def ckK (lg : ℕ) (AP AN K : List (List (List ℕ))) : Bool :=
  f3 (cells AP) fun CP => f3 (cells AN) fun CN => eq3 (ktab CP CN lg) K

/-- Sums of flag `i` are the literals. -/
def OKA (TT : A4) (n0 n1 n2 n3 lg : ℕ) (AP AN : List (List (List ℕ))) (i : ℕ) : Prop :=
  t28 (spl 0 1 (pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3 (get (true, true, true, true) FL i))) = get [] AP i ∧
  t28 (spl 1 0 (pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3 (get (true, true, true, true) FL i))) = get [] AN i

theorem ckA_ok {TT : A4} {n0 n1 n2 n3 lg : ℕ} {AP AN : List (List (List ℕ))} {l : List ℕ}
    (h : ckA TT n0 n1 n2 n3 lg AP AN l = true) : ∀ i ∈ l, OKA TT n0 n1 n2 n3 lg AP AN i := by
  unfold ckA at h
  simp only [f4_eq, f2_eq] at h
  induction l with
  | nil => intro i hi; exact absurd hi List.not_mem_nil
  | cons a l ih =>
    dsimp only at h
    cases h1 : eq2 (t28 (spl 0 1 (pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3
        (get (true, true, true, true) FL a)))) (get [] AP a) with
    | false => rw [h1] at h; exact Bool.noConfusion h
    | true =>
      cases h2 : eq2 (t28 (spl 1 0 (pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3
          (get (true, true, true, true) FL a)))) (get [] AN a) with
      | false => rw [h1, h2] at h; exact Bool.noConfusion h
      | true =>
        rw [h1, h2] at h
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨eq2_eq _ _ h1, eq2_eq _ _ h2⟩
        · exact ih h i hi

/-- **All slices together give the table.** -/
theorem tab_eq {TT : A4} {n0 n1 n2 n3 lg : ℕ} {AP AN K : List (List (List ℕ))}
    (hP : tab 16 (get [] AP) = AP) (hN : tab 16 (get [] AN) = AN)
    (h : ∀ i < 16, OKA TT n0 n1 n2 n3 lg AP AN i) (hK : ckK lg AP AN K = true) : run TT n0 n1 n2 n3 lg = K := by
  have e : ∀ (f : List (List ℕ) → List (List ℕ)) (A : List (List (List ℕ))), tab 16 (get [] A) = A →
      (∀ i < 16, f (pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3 (get (true, true, true, true) FL i)) =
        get [] A i) →
      mp f (mp (pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3) FL) = A := by
    intro f A hA hf
    refine Eq.trans ?_ hA
    generalize pts TT (mp (mp (mp (mp (gv (Nat.pow 2 lg))))) TT) n0 n1 n2 n3 = g at hf ⊢
    have hg := fun i hi => (hf i hi).symm
    show _ = [get [] A 0, get [] A 1, get [] A 2, get [] A 3, get [] A 4, get [] A 5, get [] A 6, get [] A 7,
      get [] A 8, get [] A 9, get [] A 10, get [] A 11, get [] A 12, get [] A 13, get [] A 14, get [] A 15]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide), hg 5 (by decide),
      hg 6 (by decide), hg 7 (by decide), hg 8 (by decide), hg 9 (by decide), hg 10 (by decide), hg 11 (by decide),
      hg 12 (by decide), hg 13 (by decide), hg 14 (by decide), hg 15 (by decide)]
    rfl
  unfold ckK at hK
  simp only [f3_eq] at hK
  unfold run
  simp only [f4_eq, f3_eq]
  have e1 := e (fun l => t28 (spl 0 1 l)) AP hP fun i hi => (h i hi).1
  have e2 := e (fun l => t28 (spl 1 0 l)) AN hN fun i hi => (h i hi).2
  have hm : ∀ (f g : List (List ℕ) → List (List ℕ)) (l : List (List (List ℕ))), mp f (mp g l) = mp (fun x => f (g x)) l := by
    intro f g l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (f (g a) :: ·) ih
  rw [hm, hm, e1, e2]
  exact eq3_eq _ _ hK

end ShrincsGolfCandidate.M167_2832.SplitLocal
