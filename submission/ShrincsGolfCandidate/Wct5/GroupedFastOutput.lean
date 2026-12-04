import ShrincsGolfCandidate.Wct5.GroupedRange
import ShrincsGolfCandidate.Wct5.GroupedFields

namespace ShrincsGolfCandidate.Wct5.GroupedFast

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire GroupedScheme

theorem eval_fast_eq (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) :
    evalWithAnswerFn h (verifyFast (msg,pk,s)) =
    (evalWithAnswerFn h (expand msg pk s)).map (fun _ => ()) := by
  rw [fast_scan,expand_scan,evalWithAnswerFn_map,evalWithAnswerFn_map]
  cases hit : evalWithAnswerFn h (scan msg pk s) with
  | none => rfl
  | some d =>
    obtain ⟨p,f,cs⟩ := d
    obtain ⟨hd,hf,hc⟩ := scan_range h _ _ _ _ _ _ hit
    have good := finish_of_in_groups hd hf hc
    change some () = (finish s p f cs).map _
    cases hf : finish s p f cs with
    | none => simp [hf] at good
    | some w => rfl

end ShrincsGolfCandidate.Wct5.GroupedFast
