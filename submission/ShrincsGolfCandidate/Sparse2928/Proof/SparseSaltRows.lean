/- Adapted from the public selective-salt proof of the 2,940-byte V3 entry (792bdbac):
   the row coupling that exchanges the first accepting digest answer. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigestReplay

namespace ShrincsGolfCandidate.V3.SparseSalt
open ShrincsGolf Requests
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

abbrev Salt := BitVec 112
def saltOf (reply:BitVec 256) : Salt := reply.extractLsb' 0 112
def nodeOfSalt (r:Salt) : Node := (r.extractLsb' 0 64,(r.extractLsb' 64 48).zeroExtend 64)

/-- The sparse message-digest gate, as the signer and verifier test it. -/
noncomputable abbrev gate (a:BitVec 256):Bool:=(Sparse2928.SampleTape.decode a).isSome

theorem findCtrAux_spec' (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), Spec.findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel ∧ ∀ y, ctr ≤ y → y < x → pred y = false
  | 0, _, _, h => by simp [Spec.findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold Spec.findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx
      exact ⟨hp, le_refl _, by omega, fun y hy hyx => by omega⟩
    · have ih := findCtrAux_spec' pred fuel (ctr + 1) x h
      refine ⟨ih.1, by omega, by omega, fun y hy hyx => ?_⟩
      rcases Nat.eq_or_lt_of_le hy with rfl | hlt
      · simpa using hp
      · exact ih.2.2.2 y hlt hyx

theorem findCtrAux_none' (pred : Nat → Bool) :
    ∀ (fuel ctr : Nat), Spec.findCtrAux pred fuel ctr = none → ∀ y, ctr ≤ y → y < ctr + fuel → pred y = false
  | 0, _, _, y, hy, hlt => by omega
  | fuel + 1, ctr, h, y, hy, hlt => by
    unfold Spec.findCtrAux at h
    split_ifs at h with hp
    rcases Nat.eq_or_lt_of_le hy with rfl | hlt'
    · simpa using hp
    · exact findCtrAux_none' pred fuel (ctr + 1) h y hlt' (by omega)

abbrev Answer:=BitVec 256
abbrev Counter:=Fin (2^25)
abbrev Answers:=Counter→Answer
abbrev Good:={a:Answer // gate a=true}

noncomputable def first (base:Answers) : Option Counter :=
  (Spec.findCtrAux (fun c=>gate (base (Fin.ofNat _ c))) (2^25) 0).map (Fin.ofNat _)

theorem first_good {base:Answers} {k:Counter} (hit:first base=some k) : gate (base k)=true := by
  unfold first at hit
  cases h:Spec.findCtrAux (fun c=>gate (base (Fin.ofNat _ c))) (2^25) 0 with
  | none=>rw [h] at hit; contradiction
  | some c=>
    simp only [h,Option.map_some,Option.some.injEq] at hit
    rw [←hit];exact (findCtrAux_spec' _ _ _ _ h).1

theorem first_same {a b:Answers} (bits:∀ c:Counter,gate (a c)=gate (b c)) : first a=first b := by
  unfold first
  congr 2
  funext c;exact bits _

noncomputable def swapRow (base:Answers) (g:Good) : Answers×Good :=
  match h:first base with
  | none=>(base,g)
  | some k=>(Function.update base k g.val,⟨base k,first_good h⟩)

theorem swap_none {base:Answers} (g:Good) (h:first base=none) : swapRow base g=(base,g) := by
  unfold swapRow
  split
  · rfl
  · rename_i k x;rw [h] at x;cases x

theorem swap_some {base:Answers} (g:Good) {k:Counter} (h:first base=some k) :
    swapRow base g=(Function.update base k g.val,⟨base k,first_good h⟩) := by
  unfold swapRow
  split
  · rename_i x;rw [h] at x;cases x
  · rename_i c x;have eq:=Option.some.inj (x.symm.trans h);subst c;rfl

theorem swapRow_accept (base:Answers) (g:Good) (c:Counter) :
    gate ((swapRow base g).1 c)=gate (base c) := by
  classical
  cases h:first base with
  | none=>rw [swap_none g h]
  | some k=>
    rw [swap_some g h]
    change gate (Function.update base k g.val c)=_
    by_cases e:c=k
    · subst c;rw [Function.update_self,g.property,first_good h]
    · rw [Function.update_of_ne e]

theorem swapRow_first (base:Answers) (g:Good) : first (swapRow base g).1=first base :=
  first_same (swapRow_accept base g)

theorem swapRow_involutive : Function.Involutive (fun v:Answers×Good=>swapRow v.1 v.2) := by
  classical
  rintro ⟨base,g⟩
  change swapRow (swapRow base g).1 (swapRow base g).2=(base,g)
  cases h:first base with
  | none=>rw [swap_none g h];exact swap_none _ h
  | some k=>
    have eq:=swapRow_first base g
    rw [swap_some g h,h] at eq
    rw [swap_some g h,swap_some _ eq]
    apply Prod.ext
    · funext c
      by_cases e:c=k
      · subst c;exact Function.update_self _ _ _
      · simp only [Function.update_of_ne e]
    · apply Subtype.ext;exact Function.update_self _ _ _

noncomputable def rowEquiv : Answers×Good ≃ Answers×Good where
  toFun v:=swapRow v.1 v.2
  invFun v:=swapRow v.1 v.2
  left_inv:=swapRow_involutive
  right_inv:=swapRow_involutive

/-- The entire product-uniform law is preserved, even when several counters pass. -/
theorem swapRow_count (event:Answers×Good→Prop) :
    Nat.card {v:Answers×Good // event (swapRow v.1 v.2)} = Nat.card {v:Answers×Good // event v} :=
  Nat.card_congr (Equiv.subtypeEquiv rowEquiv (fun _=>Iff.rfl))

theorem unchanged_unless_winner (base:Answers) (g:Good) (c:Counter) (miss:first base≠some c) :
    (swapRow base g).1 c=base c := by
  cases h:first base with
  | none=>rw [swap_none g h]
  | some k=>
    have neq:c≠k:=by rintro rfl;exact miss h
    rw [swap_some g h];exact Function.update_of_ne neq _ _

theorem cached_negative_unchanged (base:Answers) (g:Good) (c:Counter) (reject:gate (base c)=false) :
    (swapRow base g).1 c=base c :=
  unchanged_unless_winner base g c (fun h=>Bool.noConfusion (reject.symm.trans (first_good h)))

theorem winner_is_tape (base:Answers) (g:Good) (k:Counter) (win:first base=some k) :
    (swapRow base g).1 k=g.val := by rw [swap_some g win];exact Function.update_self _ _ _

end ShrincsGolfCandidate.V3.SparseSalt
#print axioms ShrincsGolfCandidate.V3.SparseSalt.swapRow_count
#print axioms ShrincsGolfCandidate.V3.SparseSalt.cached_negative_unchanged
