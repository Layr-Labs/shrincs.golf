-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
set_option maxHeartbeats 4000000
/-! # Two owners, round 1 (`PairEJ1.lean`) -/
/-! Two owners of one group: tables -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuJ := wY 1382 1024
clit uJ := gnJ 8 29 28 255 B560 P64 Q40 WuJ PI R11
clit uJb := gnO 8 29 28 255 1 B560 P64 Q40 WuJ R11
theorem uJb_k : chO 8 29 28 255 1 B560 P64 Q40 WuJ R11 uJb = true := by decide +kernel
theorem uJb_ok : chO 8 29 28 255 1 B560 P64 Q40 (wY 1382 1024) R11 uJb = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJb_k
end P512G
/-! Two owners of one group: check -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
/-! Check the same owner table in smaller batches. Checking a batch
does not drop any column. A complete row uses exactly `List.range (a+1)`. -/

namespace BatchJ

private theorem joinChecks {p : Bool} {f : ℕ → Bool} {xs ys : List ℕ}
    (left : cond p (al f xs) false = true) (right : cond p (al f ys) false = true) :
    cond p (al f (xs ++ ys)) false = true := by
  obtain ⟨hp, hx⟩ := cnd left
  have hy := (cnd right).2
  have append : ∀ us, al f us = true → al f (us ++ ys) = true := by
    intro us
    induction us with
    | nil => exact fun _ => hy
    | cons a us ih =>
      intro h
      change cond (f a) (al f us) false = true at h
      obtain ⟨ha, hrest⟩ := cnd h
      change cond (f a) (al f (us ++ ys)) false = true
      rw [ha]
      exact ih hrest
  rw [hp]
  exact append xs hx

private theorem singleton (f : ℕ → Bool) (a : ℕ) : al f [a] = f a := by
  change cond (f a) true false = f a
  cases f a <;> rfl

/-- The inner column check of `chJ` for a fixed outer row and a sublist of columns. -/
noncomputable def checkColumns (a : ℕ) (js : List ℕ)
    (A n q c B P Q : ℕ) (W : List ℕ) (PI G T : List (List (List ℕ))) : Bool :=
  fL (mk W 16 B 1) fun W' => cond (ok0 (Nat.mul 2 A) c q B 0 W)
    (fL3 (KJ A G W') fun K => fL3 (mp (prJ A PI) K) fun K => f4 (GPJ K) fun Γ =>
      al (fun a' => fLL (lF A Γ a a' 0) fun l0 => fLL (lF A Γ a a' 1) fun l1 =>
        al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N =>
          fN (Nat.mul (Nat.pow c (Nat.add (Nat.add a a') 2))
            (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
              ck1 B P D (Nat.succ (Nat.add (Nat.add a a') b)) Q N
                (get 0 (get [] (get [] T a) a') b))
          (cols n q (Nat.add a a'))) js) false

variable {A n q c B P Q : ℕ} {W : List ℕ} {PI G T : List (List (List ℕ))}

theorem rows {xs ys : List ℕ}
    (left : chJ xs A n q c B P Q W PI G T = true)
    (right : chJ ys A n q c B P Q W PI G T = true) :
    chJ (xs ++ ys) A n q c B P Q W PI G T = true := by
  unfold chJ at left right ⊢
  rw [fL_eq, fL3_eq, fL3_eq, f4_eq] at left right ⊢
  exact joinChecks left right

theorem columns {a : ℕ} {xs ys : List ℕ}
    (left : checkColumns a xs A n q c B P Q W PI G T = true)
    (right : checkColumns a ys A n q c B P Q W PI G T = true) :
    checkColumns a (xs ++ ys) A n q c B P Q W PI G T = true := by
  unfold checkColumns at left right ⊢
  rw [fL_eq, fL3_eq, fL3_eq, f4_eq] at left right ⊢
  exact joinChecks left right

theorem full {a : ℕ}
    (h : checkColumns a (List.range (Nat.succ a)) A n q c B P Q W PI G T = true) :
    chJ [a] A n q c B P Q W PI G T = true := by
  unfold checkColumns at h
  unfold chJ
  rw [fL_eq, fL3_eq, fL3_eq, f4_eq] at h ⊢
  rw [singleton]
  exact h

end BatchJ

private theorem uJ_early : chJ [0, 1, 2] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_three : chJ [3] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_four : chJ [4] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel

theorem uJ_k0 : chJ [0, 1, 2, 3, 4] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  have checked := BatchJ.rows uJ_early (BatchJ.rows uJ_three uJ_four)
  simpa only [List.cons_append, List.nil_append] using checked
theorem uJ_ok0 : chJ [0, 1, 2, 3, 4] 8 29 28 255 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k0
end P512G
