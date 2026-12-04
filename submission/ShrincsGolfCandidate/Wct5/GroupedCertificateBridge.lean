import ShrincsGolfCandidate.Wct5.GroupedFields
import ShrincsGolfCandidate.Wct5.GroupedIdeal
import ShrincsGolfCandidate.Wct5.GroupedComplete

namespace ShrincsGolfCandidate.Wct5.GroupedIdeal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedScheme GroupedWire GroupedHonest

set_option backward.isDefEq.respectTransparency false

private theorem rounded_nat {n : Nat} (v : BitVec n) :
    (BitVec.ofNat n (v.toNat/8*8)).toNat = v.toNat/8*8 := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) v.isLt)

theorem honest_expand (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey) (w : Long)
    (kg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (sg : evalWithAnswerFn h (signIdeal (sk,msg)) = some w) :
    evalWithAnswerFn h (expand msg pk (pack w)) = some w := by
  apply honest_expand_with h sk msg pk w kg sg
  intro p hd
  exact ⟨rounded p,decode_base_pack hd,rfl,rfl,rounded_nat p.ctrFts,fun i => rounded_nat (p.ctrsHt i),
    fun _ cs => finish_pack hd cs⟩

/-- Exact grouped completeness once the machine's three outputs refine the grouped programs. -/
theorem completeness (layout : Layout) (images : Program → Riscv.Image)
    (out : ∀ (h : Hash) (p : Program) (x : Input sizes p),
      (evalWithAnswerFn h ((⟨sizes,layout,images⟩ : Submission).run p x)).output =
        evalWithAnswerFn h (programs p x)) :
    (⟨sizes,layout,images⟩ : Submission).Completeness :=
  completeness_of_refinement layout images honest_expand out

end ShrincsGolfCandidate.Wct5.GroupedIdeal
