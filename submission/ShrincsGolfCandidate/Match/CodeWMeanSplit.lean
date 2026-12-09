import ShrincsGolfCandidate.Match.CodeWMeanLoad

/-!
# Checks of one load in slices (`CodeWMeanSplit.lean`, weighted middle code)

For 96 and 128 signatures one round does not fit in memory as a single kernel check. `allR a n` checks the rows `h = a, .., a + n - 1`. Round 0 is cut in the
same way: `Cs` holds, for each route and each `h`, an upper bound of the inner sum.
-/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

namespace ShrincsGolfCandidate.CodeW.Mean

open Finset

noncomputable def allR (a n : Nat) (p : Nat → Bool) : Bool := all n fun i => fn (Nat.add a i) p
/-- Append a slice. The sum is an explicit argument, so that unification never unfolds the program. -/
theorem join (p : ℕ → Bool) (a n m : ℕ) (e : a + n = m) (h : allR a n p = true) (h' : all a p = true) : all m p = true := all_eq.mpr fun i hi => by
  rcases Nat.lt_or_ge i a with hh | hh
  · exact all_eq.mp h' i hh
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
    exact all_eq.mp h j (by omega)

/-- Row `h` of round `r`. -/
noncomputable def fR (q W : Nat) (Gs Rs : List (List Nat)) (r : Nat) : Nat → Bool :=
  cond (Nat.ble 2 r) (okR W 3 50 q 16 7 1 (lt tM) (gr Gs (Nat.succ r)) (gr Rs (Nat.succ r)) (gr Gs r) (gr Rs r))
    (okR W 4 50 q 20 14 2 (lt t1) (gr Gs (Nat.succ r)) (gr Rs (Nat.succ r)) (gr Gs r) (gr Rs r))
/-- Row `h` of the last round. -/
noncomputable def fS (W E q : Nat) (l : List Nat) (G R : Nat → Nat) (h : Nat) : Bool :=
  all (Nat.succ (Nat.sub q h)) fun s =>
    cond (cond (Nat.ble 8 s) (Nat.ble (Nat.pow 2 E) (sl W (R h) (Nat.sub s 8))) true)
      (all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => Nat.ble (nth 0 l a) (sl W (G h) (Nat.add a (Nat.mul 8 (Nat.sub s a))))) false
/-- Inner sum of `fin0`. -/
noncomputable def in0 (q w0 w3 : Nat) (f : Nat → Nat → Nat) (h : Nat) : Nat :=
  sumN (Nat.succ (Nat.sub q h)) fun s => Nat.mul (Nat.mul (ch (Nat.sub q h) s) (Nat.mul (Nat.pow w0 s) (Nat.pow w3 (Nat.sub (Nat.sub q h) s)))) (f h s)
noncomputable def f0c (q W : Nat) (Gs Rs : List (List Nat)) (a : Nat) : Nat → Nat → Nat := cel0 W 50 q 24 (lt t0) (gr Gs 1) (gr Rs 1) a
noncomputable def fZ (q W : Nat) (Gs Rs Cs : List (List Nat)) (h : Nat) : Bool :=
  cond (Nat.ble (in0 q 4 32 (f0c q W Gs Rs 0) h) (gr Cs 0 h))
    (cond (Nat.ble (in0 q 2 32 (f0c q W Gs Rs 0) h) (gr Cs 1 h)) (Nat.ble (in0 q 2 32 (f0c q W Gs Rs 1) h) (gr Cs 2 h)) false) false
/-- Outer sum of `fin0`. -/
noncomputable def okZ (q t w2 : Nat) (C : Nat → Nat) : Bool :=
  Nat.ble (Nat.mul (sumN (Nat.succ q) fun h => Nat.mul (Nat.mul (ch q h) (Nat.pow w2 h)) (C h)) (Nat.pow 2 200)) (Nat.mul t (Nat.mul (Nat.pow 64 q) (Nat.pow 2 160)))

theorem okZ_ok {q t w0 w2 w3 : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (h : ∀ i < q + 1, in0 q w0 w3 f i ≤ C i) (ok : okZ q t w2 C = true) : ok0 160 q t w0 w2 w3 f = true := by
  refine Nat.ble_eq_true_of_le (le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_ble_eq_true ok))
  unfold fin0
  rw [sumN_eq, sumN_eq]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (h i (mem_range.mp hi))

theorem ck0_ok {q W t0' t1' t2' : ℕ} {Gs Rs Cs : List (List ℕ)} (h : all (q + 1) (fZ q W Gs Rs Cs) = true) (o0 : okZ q t0' 28 (gr Cs 0) = true)
    (o1 : okZ q t1' 30 (gr Cs 1) = true) (o2 : okZ q t2' 30 (gr Cs 2) = true) : ck0 q W Gs Rs t0' t1' t2' = true := by
  have k : ∀ i < q + 1, in0 q 4 32 (f0c q W Gs Rs 0) i ≤ gr Cs 0 i ∧ in0 q 2 32 (f0c q W Gs Rs 0) i ≤ gr Cs 1 i ∧ in0 q 2 32 (f0c q W Gs Rs 1) i ≤ gr Cs 2 i := fun i hi => by
    have o := all_eq.mp h i hi
    unfold fZ at o
    cases a0 : Nat.ble (in0 q 4 32 (f0c q W Gs Rs 0) i) (gr Cs 0 i)
    · rw [a0] at o; exact absurd o (by simp)
    rw [a0, cond_true] at o
    cases a1 : Nat.ble (in0 q 2 32 (f0c q W Gs Rs 0) i) (gr Cs 1 i)
    · rw [a1] at o; exact absurd o (by simp)
    rw [a1, cond_true] at o
    exact ⟨Nat.le_of_ble_eq_true a0, Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true o⟩
  have e0 := okZ_ok (w0 := 4) (w3 := 32) (f := f0c q W Gs Rs 0) (fun i hi => (k i hi).1) o0
  have e1 := okZ_ok (w0 := 2) (w3 := 32) (f := f0c q W Gs Rs 0) (fun i hi => (k i hi).2.1) o1
  have e2 := okZ_ok (w0 := 2) (w3 := 32) (f := f0c q W Gs Rs 1) (fun i hi => (k i hi).2.2) o2
  unfold f0c at e0 e1 e2
  unfold ck0; rw [e0, e1, e2]; rfl

open Lean Elab Command MeanWGen in
/-- `meanFinW q W`: the bounds `Cs` from the states of `meanLoadW q W`. -/
elab "meanFinW" q:num W:num : command => do
  let (q, W) := (q.getNat, W.getNat)
  let nm := (← getCurrNamespace)
  let some g := (← getEnv).find? (nm ++ `Gl1) | throwError "no state"
  let some r := (← getEnv).find? (nm ++ `Rl1) | throwError "no state"
  let rec lits (e : Expr) (a : Array Nat) : Option (Array Nat) := match e with
    | .app (.app (.app _ _) x) t => match val? x with
      | some n => lits t (a.push n)
      | none => none
    | _ => some a
  let some gl := lits g.value! #[] | throwError "state"
  let some rl := lits r.value! #[] | throwError "state"
  let x := rows W 4 50 q 24 4 (kt W t0) gl rl
  let sm (w0 a : Nat) : Array Nat := (Array.range (q + 1)).map fun h => Id.run do
    let n := q - h
    let mut b := 1
    let mut z := 0
    for s in [0:n+1] do
      z := z + b * w0 ^ s * 32 ^ (n - s) * ((x[h]!)[n-s]!).1[a]!
      b := b * (n - s) / (s + 1)
    return z
  dfn (nm ++ `Cl0) (sm 4 0); dfn (nm ++ `Cl1) (sm 2 0); dfn (nm ++ `Cl2) (sm 2 1)
  lls (nm ++ `Cs) #[nm ++ `Cl0, nm ++ `Cl1, nm ++ `Cl2]

end ShrincsGolfCandidate.CodeW.Mean
