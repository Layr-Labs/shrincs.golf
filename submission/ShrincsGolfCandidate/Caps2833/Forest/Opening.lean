import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 250000

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem top_bounds (h : Hash) (d : Decoded) (j : Nat) (row : Array Nat) (saved : Saved) (n : Nat)
    (hr : BoundArray row (limitAt (49+j))) (hs : BoundSaved saved) :
    BoundSaved (topBuild (m:=Id) h d j row saved n).2 := by
  induction n generalizing j row saved with
  | zero => exact hs
  | succ n ih =>
    let pair := (49+j, row[((d.owner >>> j) ^^^ 1)]?.getD 0)
    have more : BoundSaved (pair::saved) := by
      intro q hq
      rcases List.mem_cons.mp hq with eq|hit
      · subst q; exact hr _
      · exact hs q hit
    simp only [topBuild,id_bind,id_pure]
    split
    · exact more
    · apply ih _ _ _ _ more
      have l : limitAt (49+(j+1))=mLimit := by simp [limitAt];omega
      rw [l]
      apply fold_id_invariant (fun (v : Array Nat×BitVec 256)=>BoundArray v.1 mLimit) _ _ (#[],0)
        (bound_empty mLimit (by decide))
      intro a k ha
      exact bound_push _ _ _ ha (project_lt true _)

theorem saved_lookup (xs : Saved) (h : BoundSaved xs) (i : Nat) :
    ((xs.find? (fun p => p.1=i)).map Prod.snd).getD 0 < limitAt i := by
  cases eq : xs.find? (fun p => decide (p.1=i)) with
  | none => simp [eq,limitAt]; split <;> decide
  | some p =>
    have val := h p (List.mem_of_find?_eq_some eq)
    have idx := List.find?_some eq
    simp only [decide_eq_true_eq] at idx
    simp only [eq,Option.map_some,Option.getD_some]
    simpa [idx] using val

theorem sign_opening (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) (i : Fin (52+f.decode.route.toNat)) :
    f.openings i < (if i.val<50 then 2 else 1)*36079*2^112 := by
  unfold sign signWith at hs
  simp only [id_bind,id_pure] at hs
  cases seek : seekSalt (m:=Id) h msg (initialSalt (h (seedQuery sk msg))) 0 (2^25) with
  | none => rw [seek] at hs; contradiction
  | some trip =>
    obtain ⟨salt,n,d⟩:=trip
    rw [seek] at hs
    cases hs
    let layers := (List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk d) (#[],[])
    have hl : BoundArray layers.1 cLimit ∧ BoundSaved layers.2 :=
      fold_id_invariant (fun (v : Array Nat×Saved)=>BoundArray v.1 cLimit ∧ BoundSaved v.2) _
        _ (#[],[]) ⟨bound_empty _ (by decide),saved_empty⟩ (fun acc r ha => row_bounds h sk d acc r ha.2)
    have ok := top_bounds h d 0 layers.1 layers.2 (3+d.route.toNat) hl.1 hl.2
    exact (saved_lookup _ ok i.val).trans_le (by unfold limitAt; split <;> decide)

#print axioms sign_opening
end ShrincsGolfCandidate.Caps2833.Forest
