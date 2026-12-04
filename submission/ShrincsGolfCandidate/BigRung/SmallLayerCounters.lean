import ShrincsGolfCandidate.BigRung.SmallCompleteness
import ShrincsGolfCandidate.BigRung.GroupedScanFacts

namespace ShrincsGolfCandidate.BigRung.SmallCompleteness
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec
open Skeleton (pathKey digestIndex searchInput)
set_option backward.isDefEq.respectTransparency false

/-- The signed chain tuple keeps the counter of the first successful search at
each address on its genuine path. -/
theorem layer_limits (H : Hash) (sk : SecretKey) (digest : BitVec 256)
    (good : ∀ s, Succeeds H sk s) :
    ∀ (fuel i : Nat), (bound : i+fuel ≤ frozen.d) →
    ∀ ls, eval H (layersSign frozen sk (digestIndex digest).toNat i
        (pathMessage H frozen sk (digestIndex digest).toNat i) fuel) = some ls →
    ∀ (k : Nat) (hk : k < fuel),
      (ls.getD k default).1 < SmallCuts.capacity (⟨i+k+1,by have hd : frozen.d=4 := rfl; omega⟩ : Fin 5) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i bound ls run k hk
    omega
  | succ fuel ih =>
    intro i bound ls run
    let idx := (digestIndex digest).toNat
    let q := idx/2^frozen.off i
    let L := frozen.layer i
    let m := pathMessage H frozen sk idx i
    have hi : i < frozen.d := by omega
    let j : Fin 4 := ⟨i,hi⟩
    cases sr : eval H (search (layerInput i q m) (decodeDigits L) 0 (2^L.ctrBits)) with
    | none =>
      dsimp only [q,L,m,idx] at sr
      simp only [layersSign,eval_bind,sr,eval_pure] at run
      contradiction
    | some pair =>
      obtain ⟨c,x⟩ := pair
      have sr' := sr
      dsimp only [q,m,L,idx] at sr'
      rw [pathMessage, layerSearch_frozen H sk digest i hi] at sr'
      have ac := ((search_skeleton H sk (.inr (pathKey (digestIndex digest) j))
        (decodeDigits (frozen.layer i)) (frozen_decode_isSome j)).2.2 c x sr').1
      have small := counter_lt (good _) ac
      let t := eval H (otsTree L sk i (q/2^L.h) (q%2^L.h) (some x))
      have hx : DigitsOk L x := frozen_digitsOk i _ x hi
        ((GroupedSpec.hit H _ _ (fun _ => rfl) sr).2.2.1)
      have root : t.1 = pathMessage H frozen sk idx (i+1) := by
        dsimp only [t]
        rw [otsTree_fst _ _ _ _ _ _ _ hx]
        simp only [pathMessage]
        rw [layerMessage_succ, frozen.off_succ i hi, pow_add, ← Nat.div_div_eq_div_mul]
      cases tail : eval H (layersSign frozen sk idx (i+1) t.1 fuel) with
      | none =>
        dsimp only [q,L,m,idx] at sr
        dsimp only [t,q,L,m,idx] at tail
        simp only [layersSign,eval_bind,sr,tail,eval_pure] at run
        contradiction
      | some rest =>
        have listEq : (c,t.2.1,t.2.2)::rest=ls := by
          dsimp only [q,L,m,idx] at sr
          dsimp only [t,q,L,m,idx] at tail
          simpa only [layersSign,eval_bind,sr,tail,eval_pure,Option.some.injEq] using run
        subst ls
        intro k hk
        cases k with
        | zero => exact small
        | succ k =>
          rw [root] at tail
          have next := ih (i+1) (by omega) rest tail k (by omega)
          simpa only [List.getD_cons_succ, show i+1+k=i+(k+1) by omega] using next
end ShrincsGolfCandidate.BigRung.SmallCompleteness
