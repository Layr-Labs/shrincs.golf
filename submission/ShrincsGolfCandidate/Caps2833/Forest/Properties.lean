import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem decoded_route (x : BitVec 256) (d : Decoded) (hd : decode x=some d) :
    d.route=decide (124≤d.position.1.val) := by
  unfold decode at hd
  dsimp only [Id.run] at hd
  split at hd
  · contradiction
  · cases hd
    change decide (33285996544≤word64 x 0 % 137438953472) = decide (124≤(if decide (33285996544≤word64 x 0 % 137438953472) then _ else _)/536870912)
    by_cases h : 33285996544≤word64 x 0 % 137438953472 <;> simp [h] <;> omega

theorem seek_hit (h : Hash) (msg : Message) (init i fuel salt n : Nat) (d : Decoded)
    (hs : seekSalt (m:=Id) h msg init i fuel=some (salt,n,d)) :
    decode (h (hmsgQuery salt msg))=some d ∧
      ∃ j, i≤j ∧ j < i+fuel ∧ salt=init^^^j ∧ n=j+1 := by
  induction fuel generalizing i with
  | zero => simp [seekSalt] at hs
  | succ k ih =>
    simp only [seekSalt, id_bind, id_pure] at hs
    cases hx : decode (h (hmsgQuery (init^^^i) msg)) with
    | none =>
      rw [hx] at hs
      obtain ⟨hit,j,a,b,c,e⟩ := ih (i+1) hs
      exact ⟨hit,j,by omega,by omega,c,e⟩
    | some v =>
      rw [hx] at hs
      cases hs
      exact ⟨hx,i,le_rfl,by omega,rfl,rfl⟩

theorem trial_salt_lt (seed : BitVec 256) (i : Nat) (hi : i<2^25) :
    (initialSalt seed ^^^ i) < 36079*2^113 := by
  have hw : word64 seed 0 < 2^64 := BitVec.isLt _
  have hmod := Nat.mod_lt (seed.toNat/2^64) (by decide : 0<20310671369487515648)
  have hq : (initialSalt seed ^^^ i) / 2^64 = initialSalt seed / 2^64 := by
    have iz : i >>> 64 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, iz, Nat.xor_zero, Nat.shiftRight_eq_div_pow]
  unfold initialSalt at hq ⊢
  omega

theorem sign_seek (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) :
    seekSalt (m:=Id) h msg (initialSalt (h (seedQuery sk msg))) 0 (2^25)=some (f.salt,f.trials,f.decode) := by
  unfold sign signWith at hs
  simp only [id_bind, id_pure] at hs
  cases hx : seekSalt (m:=Id) h msg (initialSalt (h (seedQuery sk msg))) 0 (2^25) with
  | none => rw [hx] at hs; contradiction
  | some p =>
    obtain ⟨salt,n,d⟩ := p
    rw [hx] at hs
    cases hs
    rfl

theorem sign_hmsg (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) : decode (h (hmsgQuery f.salt msg))=some f.decode :=
  (seek_hit _ _ _ _ _ _ _ _ (sign_seek h sk msg f hs)).1

theorem sign_salt (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) : f.salt < 36079*2^113 := by
  obtain ⟨_,j,_,hj,eq,_⟩ := seek_hit _ _ _ _ _ _ _ _ (sign_seek h sk msg f hs)
  rw [eq]
  exact trial_salt_lt _ j (by omega)

theorem sign_route (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) : f.decode.route=decide (124≤f.decode.position.1.val) :=
  decoded_route _ _ (sign_hmsg _ _ _ _ hs)

#print axioms sign_hmsg
#print axioms sign_salt
#print axioms sign_route
end ShrincsGolfCandidate.Caps2833.Forest
