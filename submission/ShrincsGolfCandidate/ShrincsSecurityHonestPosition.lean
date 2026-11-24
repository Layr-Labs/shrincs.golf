import ShrincsGolfCandidate.ShrincsSecurityLabelSignature
import ShrincsGolfCandidate.ShrincsSecurityLabelPolicy
/-! Each honest hypertree component signs the value at its uniquely identified input site. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHonestPosition
open ShrincsGolf SLHDSA SLHDSA.GeneralHypertree ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityLayerTrajectory
open ShrincsSecurityLabelFields (Read)
open ShrincsSecurityLabelPolicy (atPos)
open ShrincsSecurityCircuitWots (pub)
open ShrincsSecurityXmssPayload (C Pos)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem head_insert {X : Type} {n : Nat} (rest : Vector X n) (x : X) : (rest.insertIdx 0 x).head=x := by simp [Vector.head,Vector.insertIdx_zero]
private theorem tail_insert {X : Type} {n : Nat} (rest : Vector X n) (x : X) : (rest.insertIdx 0 x).tail=rest := by rw [Vector.insertIdx_zero]; apply Vector.ext; intro i hi; simp [Vector.tail_eq_cast_extract]

private theorem layers (hash : Hash) (sk : SecretKey) (pos : Pos) (n : Nat) (hr : pos.layer.val+n=5) (m : Node) (fin : Bool) (t : C hash)
    (hm : m=Read hash sk (atPos pos)) (ht : t ∈ components ShrincsSha2.validated (rawPrimitives hash) pub pos n hr m
      (signFromPosition ShrincsSha2.validated (rawPrimitives hash) (ShrincsCompact.secretSeed sk) pub fin pos n hr m)) : t.message=Read hash sk (atPos t.pos) := by
  induction n using Nat.twoStepInduction generalizing pos m fin with
  | zero => exact False.elim (List.not_mem_nil ht)
  | one => cases fin <;> simp only [components,signFromPosition,Bool.false_eq_true,↓reduceIte,List.mem_singleton] at ht <;> subst t <;> exact hm
  | more n _ ih =>
    simp only [components,signFromPosition,head_insert,tail_insert,List.mem_cons] at ht
    rcases ht with rfl | later
    · exact hm
    · apply ih _ _ _ false _ later
      change xmssPkFromSig (rawPrimitives hash) pos.leaf.val (xmssSign _ m _ pub pos.toAdrs pos.leaf.val) m pub pos.toAdrs = _
      rw [xmssPkFromSig_xmssSign _ _ _ _ _ _ pos.leaf.isLt,ShrincsSecurityLabelPolicy.next,ShrincsSecurityLabelSignature.next_root]

theorem message (hash : Hash) (sk : SecretKey) (p : Parts) (t : C hash) (ht : t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p)) :
    t.message = Read hash sk (atPos t.pos) := by
  unfold trajectory honestHypertree at ht; rw [sign_eq_signFromPosition] at ht
  apply layers _ _ _ _ _ _ _ t _ ht
  rw [ShrincsSecurityLabelPolicy.initial,ShrincsSecurityLabelSignature.forest_root]
end ShrincsGolfCandidate.ShrincsSecurityHonestPosition
#print axioms ShrincsGolfCandidate.ShrincsSecurityHonestPosition.message
