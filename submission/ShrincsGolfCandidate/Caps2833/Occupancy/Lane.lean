import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard
import ShrincsGolfCandidate.Caps2833.Occupancy.BankKernel
import ShrincsGolfCandidate.Caps2833.Occupancy.LiteWeights

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 1500000
def packedGuard (n:Nat→Nat→Nat) (z i : Nat) (p rows cols : Vec) : Bool :=
  fastKernelG n z i (p.getD i 0) (p.getD (z - i) 0) (rows.getD i 0) &&
  fastTranspose z i rows (cols.getD i 0)

def packedRegular (n:Nat→Nat→Nat→Nat) (cut:Nat) (z i : Nat) (p rows cols : Vec) : Bool :=
  fastKernelGL n cut z i (p.getD i 0) (p.getD (z - i) 0) (rows.getD i 0) &&
  fastTranspose z i rows (cols.getD i 0)

theorem packedGuard_sound (n:Nat→Nat→Nat) (loc:∀m v,n m v≤unit) {q : Nat} (hq : q ≤ 113) (p : Vec) (rows cols : Mat)
    (hp : ∀ k ≤ q, WeightOK 16 k (p.getD k 0) = true)
    (hk : ∀ z ≤ q, ∀ i ≤ z, packedGuard n z i p (rows.getD z #[]) (cols.getD z #[]) = true) :
    KernelCorrect q (DP.guardKernel n q) cols := by
  intro z hz m hm j hj
  have hk_m := Bool.and_eq_true_iff.mp (hk z hz m hm)
  have hk_j := Bool.and_eq_true_iff.mp (hk z hz j hj)
  have hrow := checked_fastKernelG loc (by omega) hm
    (p.getD m 0) (p.getD (z - m) 0) ((rows.getD z #[]).getD m 0) hk_m.1 j hj
  have htr := transpose_cell (rows.getD z #[]) ((cols.getD z #[]).getD j 0)
    (by rw [transpose_fast]; exact hk_j.2) m (by omega)
  have hread : read ((DP.guardKernel n q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * n m v * read (bins 16 q) (z - m) (j - v) else 0) := by
    simp only [DP.guardKernel, ShrincsGolfCandidate.F5_2871.OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj)]
  rw [hread]
  have hsum : (sum (m + 1) fun v =>
      if v ≤ j then read (bins 16 q) m v * n m v * read (bins 16 q) (z - m) (j - v) else 0) =
    sum (m + 1) fun v =>
      if v ≤ j then word (p.getD m 0) v * n m v * word (p.getD (z - m) 0) (j - v) else 0 := by
    apply list_sum_congr; intro v _
    split_ifs
    · rw [weights_full p hp m (by omega) v, weights_full p hp (z - m) (by omega) (j - v)]
    · rfl
  rw [hsum, hrow, htr]; rfl

theorem packedRegular_sound (n:Nat→Nat→Nat→Nat) (cut:Nat) (loc:∀v o u,n v o u≤unit) (outside:∀v o u,cut<v+o→n v o u=unit) {q : Nat} (hq : q ≤ 113) (p : Vec) (rows cols : Mat)
    (hp : ∀ k ≤ q, WeightOK 16 k (p.getD k 0) = true)
    (hk : ∀ z ≤ q, ∀ i ≤ z, packedRegular n cut z i p (rows.getD z #[]) (cols.getD z #[]) = true) :
    KernelCorrect q (DP.ordinaryKernel n q) cols := by
  intro z hz m hm j hj
  have hk_m := Bool.and_eq_true_iff.mp (hk z hz m hm)
  have hk_j := Bool.and_eq_true_iff.mp (hk z hz j hj)
  have hrow := checked_fastKernelGL loc outside (by omega) hm
    (p.getD m 0) (p.getD (z - m) 0) ((rows.getD z #[]).getD m 0) hk_m.1 j hj
  have htr := transpose_cell (rows.getD z #[]) ((cols.getD z #[]).getD j 0)
    (by rw [transpose_fast]; exact hk_j.2) m (by omega)
  have hread : read ((DP.ordinaryKernel n q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * n v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0) := by
    simp only [DP.ordinaryKernel, ShrincsGolfCandidate.F5_2871.OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj)]
  rw [hread]
  have hsum : (sum (m + 1) fun v =>
      if v ≤ j then
        read (bins 16 q) m v * n v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
      else 0) =
    sum (m + 1) fun v =>
      if v ≤ j then
        word (p.getD m 0) v * n v (m - v) (z - m - (j - v)) * word (p.getD (z - m) 0) (j - v)
      else 0 := by
    apply list_sum_congr; intro v _
    split_ifs
    · rw [weights_full p hp m (by omega) v, weights_full p hp (z - m) (by omega) (j - v)]
    · rfl
  rw [hsum, hrow, htr]; rfl

#print axioms packedGuard_sound
#print axioms packedRegular_sound
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.NumericWeights
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem packed16 : Light.b16=W16.packed:=rfl
private theorem same_weight (n i:Nat):Light.at16 n i=W16.get n i:=by
  unfold Light.at16 W16.get word slice stride;rw [packed16,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
theorem reg_line (r:Bool) (j z m:Nat):Light.regLine r j z m=regLine r j z m:=by
 unfold Light.regLine regLine;simp_rw [same_weight];rfl
theorem guard_line (r:Bool) (j z m:Nat):Light.guardLine r j z m=guardLine r j z m:=by
 unfold Light.guardLine guardLine;simp_rw [same_weight];rfl
theorem reg_block (r:Bool) (j z:Nat):Light.regBlock r j z=regBlock r j z:=by
 unfold Light.regBlock regBlock;change tab _ _=tab _ _;apply tab_pair;intro i _;exact reg_line ..
theorem guard_block (r:Bool) (j z:Nat):Light.guardBlock r j z=guardBlock r j z:=by
 unfold Light.guardBlock guardBlock;change tab _ _=tab _ _;apply tab_pair;intro i _;exact guard_line ..
#print axioms reg_block
#print axioms guard_block
end F5Caps2833.Occupancy.NumericWeights
end
