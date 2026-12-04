import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireNodes
namespace ShrincsGolfCandidate.Sparse2928.Wire
open ShrincsGolf ShrincsGolfCandidate.V3.Requests
set_option maxHeartbeats 400000
set_option exponentiation.threshold 30000

theorem composeSlice {n : Nat} (x : BitVec n) (a b c d : Nat) (h : c+d≤b) :
    (x.extractLsb' a b).extractLsb' c d=x.extractLsb' (a+c) d := by
  apply BitVec.eq_of_getLsbD_eq;intro j hj
  simp only [BitVec.getLsbD_extractLsb',hj,show c+j<b by omega,decide_true,Bool.true_and]
  congr 1;omega

abbrev rawView (w : Signature) : Decoded := partsToNodes (view w).1

theorem decoded_view {w : Signature} {p : Decoded} (ok : decodeNodes w=some p) : rawView w=p := by
  unfold decodeNodes decode at ok
  split at ok
  next => exact Option.some.inj ok
  next => contradiction

theorem raw_nonce (w : Signature) : (rawView w).nonce=w.extractLsb' 0 128 := rfl
theorem raw_low (w : Signature) (i : Fin 180) : ((rawView w).nodes i).1=w.extractLsb' (128+128*i.val) 64 := by
  change ((w.extractLsb' 128 23296).extractLsb' 0 23040).extractLsb' (128*i.val) 64=_
  simp (disch:=omega) only [composeSlice] <;> congr 1 <;> omega
theorem raw_high (w : Signature) (i : Fin 180) : ((rawView w).nodes i).2.1=w.extractLsb' (192+128*i.val) 64 := by
  change ((w.extractLsb' 128 23296).extractLsb' 0 23040).extractLsb' (128*i.val+64) 64=_
  simp (disch:=omega) only [composeSlice] <;> congr 1 <;> omega
theorem raw_top (w : Signature) (i : Fin 180) (j : Fin 138) (wide : lane i=some j) :
    ((rawView w).nodes i).2.2=w.extractLsb' (23168+j.val) 1 := by
  change (match lane i with | none => 0 | some k => ((view w).1.highs).extractLsb' k.val 1)=_
  rw [wide]
  change (((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 0 138).extractLsb' j.val 1=_
  simp (disch:=omega) only [composeSlice] <;> congr 1 <;> omega

theorem raw_narrow (w : Signature) (i : Fin 180) (narrow : lane i=none) :
    ((rawView w).nodes i).2.2=0 := (rawView w).canonical i narrow
theorem raw_forest (w : Signature) : (rawView w).forest=w.extractLsb' 23306 25 := by
  change (((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 138 118).extractLsb' 0 25=_
  simp (disch:=decide) only [composeSlice]
theorem raw_ht0 (w : Signature) : (rawView w).ht0=w.extractLsb' 23331 23 := by
  change ((((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 138 118).extractLsb' 25 93).extractLsb' 0 23=_
  simp (disch:=decide) only [composeSlice]
theorem raw_ht1 (w : Signature) : (rawView w).ht1=w.extractLsb' 23354 23 := by
  change (((((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 138 118).extractLsb' 25 93).extractLsb' 23 70).extractLsb' 0 23=_
  simp (disch:=decide) only [composeSlice]
theorem raw_ht2 (w : Signature) : (rawView w).ht2=w.extractLsb' 23377 23 := by
  change ((((((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 138 118).extractLsb' 25 93).extractLsb' 23 70).extractLsb' 23 47).extractLsb' 0 23=_
  simp (disch:=decide) only [composeSlice]
theorem raw_ht3 (w : Signature) : (rawView w).ht3=w.extractLsb' 23400 22 := by
  change (((((((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 138 118).extractLsb' 25 93).extractLsb' 23 70).extractLsb' 23 47).extractLsb' 23 24).extractLsb' 0 22=_
  simp (disch:=decide) only [composeSlice]
end ShrincsGolfCandidate.Sparse2928.Wire
