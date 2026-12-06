import ShrincsGolfCandidate.Caps2833.Occupancy.StreamLaw
import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel

set_option Elab.async false
namespace F5Caps2833.Occupancy.NumericWeights
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open private weight_sound from ShrincsGolfCandidate.Caps2833.Occupancy.LightTransport in
theorem terminal_from_stream (r:Bool) (j d q:Nat) (hd:d=8 ∨ d=16) (hq:q≤63) (rows:Vec) (endWord:Nat)
 (ends:∀m,m≤q→Light.Stream.terminalCheck r j d endWord m=true)
 (start:∀z,z≤q→Light.Stream.startCheck rows endWord z=true):
 DP.terminal (FastTable.gu r j) d q=matrix q rows:=by
 apply start_correct_gen d q _ rows endWord
 · intro m hm
   have e:=of_decide_eq_true (ends m hm)
   change Light.Stream.terminalEntry r j d m=Light.Stream.qword endWord m at e
   rw [word_fast]
   change _=Light.Stream.qword endWord m
   rw [←e]
   apply congrArg round
   apply list_sum_congr;intro v _
   rw [←weight_sound d m v (Or.inr hd) (by omega)]
   rfl
 · intro z hz;rw [startOK_fast];exact start z hz

open private weight_sound from ShrincsGolfCandidate.Caps2833.Occupancy.LightTransport in
theorem root_from_stream (d q:Nat) (hd:d=8 ∨ d=16) (hq:q≤63) (rows:Vec):
 round (sum (q+1) (fun z=>read (bins d q) q z*read (matrix q rows) z z))=Light.Stream.cost d q rows:=by
 apply congrArg round
 apply list_sum_congr;intro z hz
 have cap:z≤q:=by have:=List.mem_range.mp hz;omega
 rw [read_bins_full d q q z (by omega),←weight_sound d q z (Or.inr hd) hq,read_matrix q rows cap le_rfl,word_fast]
 rfl

theorem invoice_from_stream (r:Bool) (q:Nat) (hq:q≤63) (ls ms hs:Vec)
 (hl:FastTable.low r q=matrix q ls) (hm:FastTable.mid r q=matrix q ms) (hh:FastTable.high r q=matrix q hs):
 FastTable.invoice3 r q=(Light.Stream.cost (if r then 16 else 8) q ms,Light.Stream.cost 16 q ls,Light.Stream.cost (if r then 16 else 8) q hs):=by
 unfold FastTable.invoice3 FastTable.initialValue
 rw [hl,hm,hh,Replay.initial_diagonal,Replay.initial_diagonal,root_from_stream _ _ (by cases r <;> decide) hq ms,root_from_stream _ _ (by decide) hq ls,root_from_stream _ _ (by cases r <;> decide) hq hs]
#print axioms terminal_from_stream
#print axioms invoice_from_stream
end F5Caps2833.Occupancy.NumericWeights
