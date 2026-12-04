import ShrincsGolfCandidate.V3.Selective2940Prefix
import ShrincsGolfCandidate.V3.SecCoverage

namespace ShrincsGolfCandidate.V3.SecFinish
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

theorem compare_fresh_sign {α β : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec) (state : SecAdvance.State)
    (agrees : DigestMemo sk memo state) (m : Message) (unsigned : state.signed m = none)
    (ideal : BitVec 256 → Option Nat → Hash → ProbComp α) (blind : Row → ProbComp β)
    (win : α → Prop) (bad : β → Prop)
    (advance : ∀ row, SecAdvance.advance state m row → Pr[bad | blind row] = 1)
    (safe : ∀ row, ¬ SecAdvance.advance state m row →
      Pr[win | ($ᵗ Words E) >>= fun words =>
        ideal row.1 (SecAdvance.stop row) (digestHash sk ordinary
          (SecTransfer.extend E (SecAdvance.install (withPrfMemo sk memo state m row.1) m row).cache words))] ≤
      Pr[bad | blind row]) :
    Pr[win | ($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E memo words)
      let x := h (reqPrfMsg (skPrfOf sk) m)
      ideal x (findFtsCtrF h (saltNode x) m) h] ≤
    Pr[bad | SecAdvance.draw >>= fun r=>blind (SecAdvance.effective state m r)] := by
  have inside : reqPrfMsg (skPrfOf sk) m ∈ E :=
    all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide))
  have fresh : memo (reqPrfMsg (skPrfOf sk) m) = none := by
    rw [agrees.prf m, unsigned, Option.map_none]
  rw [← probEvent_evalSPMF, open_fresh_prf sk ordinary E memo m inside fresh
    (fun x h => ideal x (findFtsCtrF h (saltNode x) m) h), probEvent_evalSPMF]
  simp only [SecAdvance.draw, bind_assoc, pure_bind, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro x
  by_cases hit : SecAdvance.advance state m (x, fun _ => 0)
  · have one (ds : SecAdvance.Counter → BitVec 256) :
        Pr[bad | blind (SecAdvance.effective state m (x,ds))] = 1 := advance _ (by exact hit)
    simp only [one, SecCoverage.mean_const]
    rw [← probEvent_bind_eq_expectedValue]
    exact probEvent_le_one
  · rw [← probEvent_bind_eq_expectedValue, ← probEvent_evalSPMF]
    change Pr[win | 𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E (withPrfMemo sk memo state m x).cache words)
      ideal x (findFtsCtrF h (saltNode x) m) h]] ≤ _
    rw [open_fresh_prefix sk ordinary E all memo state agrees m x hit (ideal x), probEvent_evalSPMF,
      probEvent_bind_eq_expectedValue]
    exact expectedValue_mono _ (fun ds => safe (SecAdvance.effective state m (x,ds)) (fun found => hit found))

end ShrincsGolfCandidate.V3.SecFinish
#print axioms ShrincsGolfCandidate.V3.SecFinish.compare_fresh_sign
