import ShrincsGolfCandidate.Caps2833.Occupancy.LightTransport
import ShrincsGolfCandidate.Caps2833.Occupancy.Lane
import ShrincsGolfCandidate.Caps2833.Occupancy.PackedCap
import ShrincsGolfCandidate.Caps2833.Occupancy.StreamKernel

set_option Elab.async false
namespace F5Caps2833.Occupancy.NumericWeights
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
private theorem at_power (q n:Nat) (hn:n≤q): (Light.Stream.powers q).getD n 0=Light.b16 n:=by
  unfold Light.Stream.powers;change (tab (q+1) _).getD n 0=_;exact tab_get _ _ _ (by omega) _
private theorem b_is: Light.b16=W16.packed:=rfl
open private cert from ShrincsGolfCandidate.Caps2833.Occupancy.WeightBank16 in
private theorem valid_powers (q:Nat) (hq:q≤63) (n:Nat) (hn:n≤q):WeightOK 16 n ((Light.Stream.powers q).getD n 0)=true:=by
  rw [at_power q n hn,b_is];exact cert n (by omega)

private theorem dot_same : Light.Stream.dot=dot := by
  funext n f g;induction n with
  | zero=>rfl
  | succ n ih=>simp only [Light.Stream.dot,dot,ih]
private theorem enc_same : Light.Stream.qenc=qenc := by
  funext n f;induction n with
  | zero=>rfl
  | succ n ih=>simp only [Light.Stream.qenc,qenc,ih]
private theorem seq_same : Light.Stream.seqDot=seqDot:=by
  funext n i w m a;induction n generalizing i a with
  | zero=>rfl
  | succ n ih=>cases a with
    | nil=>rfl
    | cons x xs=>simp only [Light.Stream.seqDot,seqDot,ih];rfl
private theorem diag_same : Light.Stream.diagonalList=diagonalList:=by
  funext n i a;induction n generalizing i a with
  | zero=>rfl
  | succ n ih=>cases a with
    | nil=>rfl
    | cons x xs=>simp only [Light.Stream.diagonalList,diagonalList,ih];rfl
private theorem trans_same:Light.Stream.fastTranspose=fastTranspose:=by
  funext z j a n;unfold Light.Stream.fastTranspose fastTranspose;rw [enc_same];rfl
private theorem guard_same:Light.Stream.fastKernelG=fastKernelG:=by
  funext g z m w p o;unfold Light.Stream.fastKernelG fastKernelG;rw [dot_same];rfl
private theorem plain_same:Light.Stream.fastKernelGL=fastKernelGL:=by
  funext g c z m w p o;unfold Light.Stream.fastKernelGL fastKernelGL;rw [dot_same,enc_same];rfl
private theorem list_same:Light.Stream.listBand=listBand:=by
  funext t n w a o;unfold Light.Stream.listBand listBand;rw [seq_same];rfl
private theorem stream_diag:Light.Stream.streamDiag=streamDiag:=by
  funext q z a o;unfold Light.Stream.streamDiag streamDiag;rw [diag_same];rfl
def certifiedKernel (r:Bool) (j q:Nat):Tensor:=if j=5 then DP.guardKernel (FastTable.gu r j) q else DP.ordinaryKernel (FastTable.gl r j) q

theorem kernel_from_stream (r:Bool) (j q:Nat) (hq:q≤63) (cap:Replay.weightsCap (Replay.row r j)=true) (rows cols:Mat)
 (h:∀z,z≤q→∀m,m≤z→Light.Stream.kernelAt r j z m (rows.getD z #[]) (cols.getD z #[])=true):
 KernelCorrect q (certifiedKernel r j q) cols:=by
  unfold certifiedKernel;split
  · rename_i h5
    apply Replay.packedGuard_sound (FastTable.gu r j) (Replay.guarded_cap r j cap) (by omega) (Light.Stream.powers q) rows cols (valid_powers q hq)
    intro z hz m hm;specialize h z hz m hm
    unfold Replay.packedGuard;rw [at_power q m (by omega),at_power q (z-m) (by omega)]
    unfold Light.Stream.kernelAt at h;rw [if_pos h5,guard_same,trans_same] at h;exact h
  · rename_i h5
    have cut (v o u:Nat) (h:10<v+o):FastTable.gl r j v o u=unit:=by simp [FastTable.gl,show ¬v+o≤10 from by omega]
    apply Replay.packedRegular_sound (FastTable.gl r j) 10 (Replay.ordinary_cap r j cap) cut (by omega) (Light.Stream.powers q) rows cols (valid_powers q hq)
    intro z hz m hm;specialize h z hz m hm
    unfold Replay.packedRegular;rw [at_power q m (by omega),at_power q (z-m) (by omega)]
    unfold Light.Stream.kernelAt at h;rw [if_neg h5,plain_same,trans_same] at h;exact h

theorem step_from_stream (q:Nat) (hq:q≤63) (k:Tensor) (rows ds tmp output:Vec) (cols:Mat) (valid:KernelCorrect q k cols)
 (h:∀z,z≤q→Light.Stream.singleCheck q z (Light.Stream.powers q) rows ds tmp output (cols.getD z #[])=true):
 step q (bins 16 q) k (matrix q rows)=matrix q output:=by
  apply mat_step (by omega) (bins 16 q) k (Light.Stream.powers q) rows ds tmp output cols (weights_correct_of_ok _ (valid_powers q hq)) valid
  apply checkI_correct;intro z hz;rw [stream_correct];generalize_proofs
  have t:=h z hz;unfold Light.Stream.singleCheck at t;rw [stream_diag,list_same] at t;exact t
#print axioms kernel_from_stream
#print axioms step_from_stream
end F5Caps2833.Occupancy.NumericWeights
