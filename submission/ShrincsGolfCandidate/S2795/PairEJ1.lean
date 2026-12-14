import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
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
section
set_option maxHeartbeats 16000000

private theorem allRows {f : ℕ → Bool} {xs : List ℕ}
    (h : ∀ a ∈ xs, f a = true) : al f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cond (f a) (al f xs) false = true
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

-- Project eight rows at a time, before grouping rows by weight.
private theorem projectRows {K Y : List (List (List ℕ))}
    (hk : K.length = 480) (hy : Y.length = 480)
    (chunks : ∀ i < 60, e3 (mp (prJ 8 PI) ((K.drop (8*i)).take 8))
      ((Y.drop (8*i)).take 8) = true) : mp (prJ 8 PI) K = Y := by
  rw [mp_eq]
  apply List.ext_getElem (by rw [List.length_map, hk, hy])
  intro j hj hj'
  have eq := e3_eq _ _ (chunks (j / 8) (by omega))
  rw [mp_eq, List.map_take, List.map_drop] at eq
  have he := congrArg (fun l => l[j % 8]?) eq
  simp only [List.getElem?_take, if_pos (Nat.mod_lt j (by decide : 0 < 8)),
    List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at he
  exact Option.some.inj he

private theorem checkProjected (Y : List (List (List ℕ)))
    (hY : mp (prJ 8 PI) (KJ 8 R11 (mk WuJ 16 B560 1)) = Y)
    (h : ∀ a, a ≤ 7 → ∀ a' ≤ a,
      (fLL (lF 8 (GPJ Y) a a' 0) fun l0 => fLL (lF 8 (GPJ Y) a a' 1) fun l1 =>
        al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N =>
          fN (Nat.mul (Nat.pow 255 (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
          ck1 B560 P64 D (Nat.succ (Nat.add (Nat.add a a') b)) Q40 N (get 0 (get [] (get [] uJ a) a') b))
          (cols 29 28 (Nat.add a a'))) = true)
    (xs : List ℕ) (hx : ∀ a ∈ xs, a ≤ 7) :
    chJ xs 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  unfold chJ
  rw [fL_eq, show ok0 (Nat.mul 2 8) 255 28 B560 0 WuJ = true by decide +kernel,
    cond_true, fL3_eq, fL3_eq, f4_eq, hY]
  exact allRows fun a ha => allRows fun a' ha' =>
    h a (hx a ha) a' (Nat.le_of_lt_succ (List.mem_range.mp ha'))

-- The literal is only a witness. Each slice and each owner pair gets its
-- own kernel proof, shared by all three owner ranges.
theorem uJ_rows : ∀ xs : List ℕ, (∀ a ∈ xs, a ≤ 7) →
    chJ xs 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  refine checkProjected (by run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `rows fun _ _ =>
      pure (Rl.ex (mp (prJ 8 PI) (KJ 8 R11 (mk WuJ 16 B560 1))))) ?_ ?_
  · apply projectRows (by decide +kernel) (by decide +kernel)
    intro i hi
    interval_cases i <;> decide +kernel
  · intro a ha a' ha'
    interval_cases a <;> interval_cases a' <;> decide +kernel

end
theorem uJ_k0 : chJ [0, 1, 2, 3, 4] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := uJ_rows _ (by simp)
theorem uJ_ok0 : chJ [0, 1, 2, 3, 4] 8 29 28 255 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k0
end P512G
