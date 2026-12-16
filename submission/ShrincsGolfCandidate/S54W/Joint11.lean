-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Head0
import ShrincsGolfCandidate.S54W.Project
set_option Elab.async false
/-! # Two owners, round 0 -/
/-! Two owners of one group: tables -/
namespace Pair54.Local11
open P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtJ0 := wL 0 1024 1434 1024
clit tJ0 := gnJ 8 1 28 512 Pair54.Head0.wide P64 Q40 WtJ0 PI Pair54.Head0.local1
clit tJ0b := gnO 8 29 28 512 1 Pair54.Head0.wide P64 Q40 WtJ0 Pair54.Head0.local1
theorem tJ0b_k : chO 8 29 28 512 1 Pair54.Head0.wide P64 Q40 WtJ0 Pair54.Head0.local1 tJ0b = true := by decide +kernel
theorem tJ0b_ok : chO 8 29 28 512 1 Pair54.Head0.wide P64 Q40 (wL 0 1024 1434 1024) Pair54.Head0.local1 tJ0b = true := (by decide +kernel : WtJ0 = wL 0 1024 1434 1024) ▸ tJ0b_k
end Pair54.Local11
/-! Two owners of one group: check -/
namespace Pair54.Local11
open P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
section
set_option maxHeartbeats 0

private theorem allRows {f : ℕ → Bool} {xs : List ℕ}
    (h : ∀ a ∈ xs, f a = true) : al f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cond (f a) (al f xs) false = true
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

-- Project 252 rows at a time, before grouping rows by weight.
private theorem projectRows {K Y : List (List (List ℕ))}
    (hk : K.length = 1008) (hy : Y.length = 1008)
    (chunks : ∀ i < 4, e3 (mp (prJ 8 PI) ((K.drop (252*i)).take 252))
      ((Y.drop (252*i)).take 252) = true) : mp (prJ 8 PI) K = Y := by
  rw [mp_eq]
  apply List.ext_getElem (by rw [List.length_map, hk, hy])
  intro j hj hj'
  have eq := e3_eq _ _ (chunks (j / 252) (by omega))
  rw [mp_eq, List.map_take, List.map_drop] at eq
  have he := congrArg (fun l => l[j % 252]?) eq
  simp only [List.getElem?_take, if_pos (Nat.mod_lt j (by decide : 0 < 252)),
    List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at he
  exact Option.some.inj he


-- There is just one column (b = 0) per pair. Its two projections
-- have unit weight in vJ, so the grouped sum is a single dot product.
private def term (a a' s : Nat) (t : List (List Nat)) :=
  zdJ (get [] t (Nat.succ (Nat.add (Nat.mul 8 s) a)))
    (get [] t (Nat.succ (Nat.add (Nat.mul 8 2) a'))) 0

private theorem unitWeight (Y : List (List (List Nat))) (a a' s : Nat) :
    vJ (lF 8 (GPJ Y) a a' s) 0 = an (term a a' s) Y 0 := by
  have e := (GPJ_ok Y (term a a' s) 0).1
  unfold gvJ at e
  simp only [pow_zero, mul_one] at e
  unfold vJ lF
  rw [an_eq, an_eq, mp_eq, List.map_map, ← e]
  congr 2
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply, Nat.pow_eq, Nat.mul_eq, pow_zero, mul_one, an_eq, zero_add]
  rfl

private def den (n : Nat) := Nat.mul (Nat.pow 512 (Nat.add n 2)) (Nat.pow 16384 n)
private def cell (Y : List (List (List Nat))) (a a' D : Nat) :=
  fN (Nat.sub (an (term a a' 0) Y 0) (an (term a a' 1) Y 0)) fun N =>
    ck1 Pair54.Head0.wide P64 D (Nat.succ (Nat.add a a')) Q40 N (get 0 (get [] (get [] tJ0 a) a') 0)

-- Walk consecutive second owners at fixed first owner.
private def scan (Y : List (List (List Nat))) (a n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih j D => cond (cell Y a j D)
      (fN (Nat.mul D 8388608) (ih (Nat.succ j))) false) n

private theorem scan_ok (Y : List (List (List Nat))) (a n j : Nat)
    (h : scan Y a n j (den (a+j)) = true) :
    ∀ k, j ≤ k → k < j+n → cell Y a k (den (a+k)) = true := by
  induction n generalizing j with
  | zero => intros; omega
  | succ n ih =>
    change cond (cell Y a j (den (a+j)))
      (fN (Nat.mul (den (a+j)) 8388608) (scan Y a n (j+1))) false = true at h
    cases e : cell Y a j (den (a+j)) <;> rw [e] at h
    · contradiction
    rw [cond_true, fN_eq, show Nat.mul (den (a+j)) 8388608 = den (a+(j+1)) by
      simp only [den, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, ← Nat.add_assoc,
        show a+j+1+2 = a+j+2+1 by omega, pow_succ]; ring] at h
    intro k lo hi
    rcases lo.eq_or_lt with rfl | lt
    · exact e
    · exact ih _ h k lt (by omega)

private theorem checkRow (Y : List (List (List Nat))) (a : Nat) (ha : a ≤ 7)
    (h : scan Y a (a+1) 0 (den a) = true) :
    ∀ a' ≤ a,
      (fLL (lF 8 (GPJ Y) a a' 0) fun l0 => fLL (lF 8 (GPJ Y) a a' 1) fun l1 =>
        al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N =>
          fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
          ck1 Pair54.Head0.wide P64 D (Nat.succ (Nat.add (Nat.add a a') b)) Q40 N (get 0 (get [] (get [] tJ0 a) a') b))
          (cols 1 28 (Nat.add a a'))) = true := by
  intro a' ha'
  have one : cols 1 28 (Nat.add a a') = [0] := by
    unfold cols cc
    rw [Nat.ble_eq.mpr (by simp only [Nat.add_eq, Nat.sub_eq]; omega)]
    rfl
  rw [fLL_eq, fLL_eq, one]
  have ok := scan_ok Y a (a+1) 0 h a' (Nat.zero_le _) (by omega)
  unfold cell at ok
  simp only [al, unitWeight, fN_eq, den, Nat.add_eq, Nat.add_zero] at ok ⊢
  rw [ok]
  rfl

private theorem checkProjected (Y : List (List (List ℕ)))
    (hY : mp (prJ 8 PI) (KJ 8 Pair54.Head0.local1 (mk WtJ0 16 Pair54.Head0.wide 1)) = Y)
    (h : ∀ a, a ≤ 7 → ∀ a' ≤ a,
      (fLL (lF 8 (GPJ Y) a a' 0) fun l0 => fLL (lF 8 (GPJ Y) a a' 1) fun l1 =>
        al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N =>
          fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
          ck1 Pair54.Head0.wide P64 D (Nat.succ (Nat.add (Nat.add a a') b)) Q40 N (get 0 (get [] (get [] tJ0 a) a') b))
          (cols 1 28 (Nat.add a a'))) = true)
    (xs : List ℕ) (hx : ∀ a ∈ xs, a ≤ 7) :
    chJ xs 8 1 28 512 Pair54.Head0.wide P64 Q40 WtJ0 PI Pair54.Head0.local1 tJ0 = true := by
  unfold chJ
  rw [fL_eq, show ok0 (Nat.mul 2 8) 512 28 Pair54.Head0.wide 0 WtJ0 = true by decide +kernel,
    cond_true, fL3_eq, fL3_eq, f4_eq, hY]
  exact allRows fun a ha => allRows fun a' ha' =>
    h a (hx a ha) a' (Nat.le_of_lt_succ (List.mem_range.mp ha'))

-- Share the repeated coefficients across the separately checked slices.
run_cmd Pair54.Split.projectionTable `projected0 (mp (prJ 8 PI) (KJ 8 Pair54.Head0.local1 (mk WtJ0 16 Pair54.Head0.wide 1)))

theorem tJ0_rows : ∀ xs : List ℕ, (∀ a ∈ xs, a ≤ 7) →
    chJ xs 8 1 28 512 Pair54.Head0.wide P64 Q40 WtJ0 PI Pair54.Head0.local1 tJ0 = true := by
  refine checkProjected projected0 ?_ ?_
  · apply projectRows (by decide +kernel) (by decide +kernel)
    intro i hi
    interval_cases i <;> decide +kernel
  · intro a ha
    apply checkRow projected0 a ha
    interval_cases a <;> decide +kernel

end
theorem tJ0_k0 : chJ [0, 1, 2, 3, 4, 5, 6, 7] 8 1 28 512 Pair54.Head0.wide P64 Q40 WtJ0 PI Pair54.Head0.local1 tJ0 = true := tJ0_rows _ (by simp)
theorem tJ0_ok0 : chJ [0, 1, 2, 3, 4, 5, 6, 7] 8 1 28 512 Pair54.Head0.wide P64 Q40 (wL 0 1024 1434 1024) PI Pair54.Head0.local1 tJ0 = true := (by decide +kernel : WtJ0 = wL 0 1024 1434 1024) ▸ tJ0_k0
end Pair54.Local11
