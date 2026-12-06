import ShrincsGolfCandidate.Caps2833.Occupancy.Lane
import ShrincsGolfCandidate.Caps2833.Occupancy.WeightBank8
import ShrincsGolfCandidate.Caps2833.Occupancy.WeightBank1
import ShrincsGolfCandidate.Caps2833.Occupancy.LiteWeights

set_option Elab.async false
namespace F5Caps2833.Occupancy.NumericWeights
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem pk8:Light.b8=W8.packed:=rfl
private theorem pk1:Light.b1=W1.packed:=rfl
private theorem pk16:Light.b16=W16.packed:=rfl
private theorem weight_one (n i:Nat) (hn:n≤63):Light.weight 1 n i=bin 1 n i:=by
 rw [←W1.sound n i hn];unfold Light.weight W1.get word slice stride;simp only [↓reduceIte,pk1,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
private theorem weight_eight (n i:Nat) (hn:n≤63):Light.weight 8 n i=bin 8 n i:=by
 rw [←W8.sound n i hn];unfold Light.weight W8.get word slice stride;simp only [show ¬(8:Nat)=1 from by decide,↓reduceIte,pk8,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
private theorem weight_sixteen (n i:Nat) (hn:n≤63):Light.weight 16 n i=bin 16 n i:=by
 rw [←W16.sound n i hn];unfold Light.weight W16.get word slice stride;simp only [show ¬(16:Nat)=1 from by decide,show ¬(16:Nat)=8 from by decide,↓reduceIte,pk16,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
private theorem weight_sound (d n i:Nat) (hd:d=1 ∨ d=8 ∨ d=16) (hn:n≤63):Light.weight d n i=bin d n i:=by
 rcases hd with rfl|rfl|rfl
 · apply weight_one _ _ hn
 · apply weight_eight _ _ hn
 · apply weight_sixteen _ _ hn
theorem bins_sound (d q:Nat) (hd:d=1 ∨ d=8 ∨ d=16) (hq:q≤63):Light.bins d q=bins d q:=by
 unfold Light.bins bins;change tab _ _=tab _ _;apply tab_pair;intro n hn;apply tab_pair;intro i _;exact weight_sound _ _ _ hd (by omega)
private theorem ker_reg (r:Bool) (j q:Nat) (h:q≤63):Light.kernel false r j q=DP.ordinaryKernel (FastTable.gl r j) q:=by
 unfold Light.kernel;rw [regular r j q h];change tab _ _=tab _ _;apply tab_pair;intro i _;exact reg_block ..
private theorem ker_guard (r:Bool) (j q:Nat) (h:q≤63):Light.kernel true r j q=DP.guardKernel (FastTable.gu r j) q:=by
 unfold Light.kernel;rw [guarded r j q h];change tab _ _=tab _ _;apply tab_pair;intro i _;exact guard_block ..
private theorem term (r:Bool) (j d q:Nat) (hd:d=8 ∨ d=16) (cap:q≤63):Light.terminal r j d q=DP.terminal (FastTable.gu r j) d q:=by
 unfold Light.terminal DP.terminal;change tab _ _=tab _ _;apply tab_pair;intro z hz;apply tab_pair;intro m hm;apply congrArg round;apply list_sum_congr;intro v _
 rw [read_bins_full d q m v (by omega), weight_sound d m v (Or.inr hd) (by omega)];rfl
private theorem reg (r:Bool) (q o:Nat) (v:Mat) (cap:q≤63):Light.reg5 r q o v=FastTable.reg5 r q o v:=by
 unfold Light.reg5 FastTable.reg5;simp_rw [ker_reg r _ q cap,bins_sound 16 q (by decide) cap];rfl
private theorem lo (r:Bool) (q:Nat) (cap:q≤63):Light.low r q=FastTable.low r q:=by unfold Light.low FastTable.low;rw [reg r _ _ _ cap,term r 11 8 q (by decide) cap]
private theorem hi (r:Bool) (q:Nat) (cap:q≤63):Light.high r q=FastTable.high r q:=by unfold Light.high FastTable.high;rw [reg r _ _ _ cap,term r 5 16 q (by decide) cap]
private theorem mid (r:Bool) (q:Nat) (cap:q≤63):Light.mid r q=FastTable.mid r q:=by unfold Light.mid FastTable.mid;rw [reg r _ _ _ cap,ker_guard r 5 q cap,lo r q cap,bins_sound 16 q (by decide) cap];rfl
private theorem initialValue (r:Bool) (q:Nat) (v:Mat) (cap:q≤63):Light.initialValue r q v=FastTable.initialValue r q v:=by
 unfold Light.initialValue FastTable.initialValue;rw [bins_sound 1 q (by decide) cap,bins_sound _ q (by cases r <;> decide) cap];rfl
theorem real_invoice (r:Bool) (q:Nat) (cap:q≤63):Light.invoice3 r q=FastTable.invoice3 r q:=by
 unfold Light.invoice3 FastTable.invoice3;simp_rw [initialValue r q _ cap,mid r q cap,lo r q cap,hi r q cap,bins_sound 16 q (by decide) cap];rfl
#print axioms real_invoice
end F5Caps2833.Occupancy.NumericWeights
