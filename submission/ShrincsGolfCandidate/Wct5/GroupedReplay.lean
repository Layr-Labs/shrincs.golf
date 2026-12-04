import ShrincsGolfCandidate.Wct5.GroupedFields
import ShrincsGolfCandidate.Wct5.GroupedCanonical
import ShrincsGolfCandidate.Wct5.GroupedHonest

namespace ShrincsGolfCandidate.Wct5.GroupedIdeal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedScheme GroupedWire GroupedHonest

set_option backward.isDefEq.respectTransparency false

private theorem rounded_nat {n : Nat} (g : Nat) (v : BitVec n) :
    (BitVec.ofNat n (v.toNat/g*g)).toNat = v.toNat/g*g := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) v.isLt)

theorem honest_expand (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey) (w : Long)
    (kg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (sg : evalWithAnswerFn h (signIdeal (sk,msg)) = some w) :
    evalWithAnswerFn h (expand msg pk (pack w)) = some w := by
  apply honest_expand_with h sk msg pk w kg sg
  intro p hd fit
  have canon : w.getLsbD 27391 = false := by
    rw [← encodeSig_of_decodeSig hd]
    exact canonical_encode p fit
  exact ⟨rounded p,decode_base_pack hd canon,rfl,rfl,rounded_nat 4 p.ctrFts,fun i => rounded_nat 2 (p.ctrsHt i),
    fun _ cs => finish_pack hd canon cs⟩

end ShrincsGolfCandidate.Wct5.GroupedIdeal
