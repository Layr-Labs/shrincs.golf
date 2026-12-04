import ShrincsGolfCandidate.Bgs4.Machine.WidthForestFrame
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme Codebook Images TablesAndCtrs CodebookHelpers WidthVerifyInterface
open private RanksAt from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

abbrev Row := Fin BGS_R
def rowFlags (gd : GoodDigest) (rem : Nat) : List Bool :=
  if rem=0 then WidthFlags.forest gd else
    ((List.finRange BGS_R).take (BGS_R-rem)).flatMap (WidthFlags.ownerAt gd)

theorem before_length (gd : GoodDigest) (i : Row) : (rowFlags gd (i.val+1)).length=bgsLayerSigBase i.val := by
  have h : ∀ (xs : List Row), (xs.flatMap (WidthFlags.ownerAt gd)).length=7*xs.length := by
    intro xs;induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have hx : (WidthFlags.ownerAt gd x).length=7 := List.length_ofFn
      rw [hx];omega
  simp only [rowFlags,Nat.succ_ne_zero,if_false,h,List.length_take,List.length_finRange,bgsLayerSigBase]
  have j := i.isLt
  change i.val<8 at j
  simp only [BGS_R,BGS_L] <;> omega

theorem prefix_next (gd : GoodDigest) (i : Row) :
    rowFlags gd (i.val+1) ++ WidthForestRouted.suffix i (gd.ranks i)=rowFlags gd i.val := by
  let xs := List.finRange BGS_R
  let k := BGS_R-(i.val+1)
  have ib := i.isLt
  have hlen : xs.length=BGS_R := List.length_finRange
  have hk : k<xs.length := by dsimp [k];omega
  have step : (xs.take (BGS_R-i.val)).flatMap (WidthFlags.ownerAt gd) =
      (xs.take k).flatMap (WidthFlags.ownerAt gd) ++ WidthFlags.owner (bgsUnrank (gd.ranks i)) := by
    rw [show BGS_R-i.val=k+1 by dsimp [k];omega,List.take_succ_eq_append_getElem hk,List.flatMap_append]
    have ent : xs[k]=⟨k,by omega⟩ := List.getElem_finRange _
    have pos : (⟨BGS_R-1-k,by dsimp [k];omega⟩ : Fin BGS_R)=i := by apply Fin.ext;dsimp [k];omega
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ent,WidthFlags.ownerAt,pos]
  have front : rowFlags gd (i.val+1)=(xs.take k).flatMap (WidthFlags.ownerAt gd) := if_neg (Nat.succ_ne_zero _)
  rw [front]
  change (xs.take k).flatMap _ ++ (WidthFlags.owner (bgsUnrank (gd.ranks i)) ++ (if i.val=0 then WidthFlags.auth 6 else []))=_
  rw [←List.append_assoc]
  rw [←step]
  by_cases z : i.val=0
  · simp only [z,Nat.sub_zero,if_pos rfl,rowFlags,WidthFlags.forest,←hlen,List.take_length];rfl
  · simp [rowFlags,z,xs]

theorem has_suffix (gd : GoodDigest) (i : Row) :
    ∃ rest,WidthFlags.forest gd=rowFlags gd i.val++rest := by
  obtain ⟨i,hi⟩ := i
  change i<8 at hi
  unfold rowFlags
  by_cases z : i=0
  · rw [if_pos z];exact ⟨[],by simp⟩
  · rw [if_neg z]
    let xs := List.finRange BGS_R
    refine ⟨(xs.drop (BGS_R-i)).flatMap (WidthFlags.ownerAt gd) ++ WidthFlags.auth BGS_U,?_⟩
    unfold WidthFlags.forest
    rw [←List.append_assoc,←List.flatMap_append,List.take_append_drop]

theorem row_front (gd : GoodDigest) (i : Row) :
    bgsLayerSigBase i.val+(BGS_L+1)≤(rowFlags gd i.val).length := by
  rw [← prefix_next gd i,List.length_append,before_length]
  unfold WidthForestRouted.suffix
  rw [List.length_append,show (WidthFlags.owner (bgsUnrank (gd.ranks i))).length=7 from List.length_ofFn]
  unfold BGS_L;omega

structure Tables (ans : BitVec 256) (s : MachineState) : Prop where
  ccap : CCapTableAt s
  dp : BgsDpTableAt s
  ranks : RanksAt ans s

private theorem aligned_safe (a : Word) (ha : 0x1320≤a.toNat) (hb : a.toNat<0x20000) :
    0x1320≤(alignToDword a).toNat ∧ (alignToDword a).toNat<0x20000 := by
  rw [alignToDword_toNat];omega

theorem tables_move {ans s t} (h : DataEq s t) (ts : Tables ans s) : Tables ans t := by
  have word (a : Word) (lo : 0x1320≤a.toNat) (hi : a.toNat<0x20000) :
      t.getMem (alignToDword a) = s.getMem (alignToDword a) := by
    have st := stable_word h (alignToDword a).toNat (Or.inr (aligned_safe a lo hi))
    rw [show BitVec.ofNat 64 (alignToDword a).toNat=alignToDword a by simp] at st
    exact st
  constructor
  · intro j hj
    have b := ts.ccap j hj
    unfold MachineState.getByte at b ⊢
    rw [word];exact b
    all_goals rw [show ADDR_CCAP=BitVec.ofNat 64 4896 by rfl,bv_ofNat_add,BitVec.toNat_ofNat] <;> omega
  · intro m hm r hr
    have b := ts.dp m hm r hr
    unfold MachineState.getHalfword at b ⊢
    rw [word];exact b
    all_goals have hr11 : r≤11 := hr
    all_goals rw [show ADDR_DP=BitVec.ofNat 64 5120 by rfl,bv_ofNat_add,BitVec.toNat_ofNat] <;> omega
  · intro i
    have b := ts.ranks i
    unfold MachineState.getHalfword at b ⊢
    rw [word];exact b
    all_goals have hi : i.val<8 := i.isLt
    all_goals rw [show ADDR_RANKS=BitVec.ofNat 64 4912 by rfl,bv_ofNat_add,BitVec.toNat_ofNat] <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
