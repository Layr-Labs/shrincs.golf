import ShrincsGolfCandidate.BigRung.GroupedScanBounds
import ShrincsGolfCandidate.BigRung.GroupedSpec

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open Spec

theorem blocks_expand (h : Hash) (m : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    blocks h (expand m pk s) ≤ 2710 := by
  unfold expand
  cases hp : decodeSig frozen (GroupedWire.expand0 s) with
  | none => exact Nat.zero_le _
  | some p =>
    rw [blocks_bind]
    cases eval h (scan m p) with
    | none => simpa only [blocks_pure,Nat.add_zero] using blocks_scan h m p
    | some t =>
      rcases t with ⟨d,cs,top⟩
      simpa only [blocks_pure,Nat.add_zero] using blocks_scan h m p

theorem blocks_verify (h : Hash) (m : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    blocks h (programs .verify (m,pk,s)) ≤ 2710 := by
  change blocks h ((fun y => y.map (fun _ => ())) <$> expand m pk s) ≤ 2710
  rw [map_eq_bind_pure_comp,blocks_bind,Function.comp_apply,blocks_pure,Nat.add_zero]
  exact blocks_expand h m pk s

end ShrincsGolfCandidate.BigRung.GroupedSpec
