import ShrincsGolfCandidate.BigRung.GroupedSpec
import ShrincsGolfCandidate.BigRung.GroupedAccepted

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

theorem expand_sound (H : Hash) (m : Message) (pk : PublicKey) (s : GroupedWire.Short)
    (w : GroupedWire.Long) (yes : evalWithAnswerFn H (expand m pk s)=some w) :
    GroupedWire.pack w=s ∧ evalWithAnswerFn H (Skeleton.Spec.program .verify (m,pk,w))=some () := by
  change eval H (expand m pk s) = some w at yes
  unfold expand at yes
  cases hp : decodeSig frozen (GroupedWire.expand0 s) with
  | none => rw [hp] at yes; contradiction
  | some p =>
    rw [hp,eval_bind] at yes
    cases hs : eval H (scan m p) with
    | none => rw [hs] at yes; contradiction
    | some r =>
      obtain ⟨d,cs,top⟩ := r
      rw [hs] at yes
      change (if top=pk then some (GroupedWire.expandWith s d cs) else none)=some w at yes
      split at yes
      next he =>
        subst top
        cases yes
        refine ⟨GroupedWire.pack_expandWith _ _ _,?_⟩
        obtain ⟨db,len,cb,accept⟩ := scan_accepted H m p d cs pk hs
        have decoded := GroupedWire.decode_expandWith s d cs p hp len (by unfold base at db; omega)
          (fun i => by have h := cb i.val i.isLt; unfold base at h; omega)
        have hv := accept _ decoded
        change eval H (verify frozen m pk (GroupedWire.expandWith s d cs) >>= fun v =>
          pure (if v then some () else none))=some ()
        rw [eval_bind,hv]
        rfl
      next => contradiction

end ShrincsGolfCandidate.BigRung.GroupedSpec
