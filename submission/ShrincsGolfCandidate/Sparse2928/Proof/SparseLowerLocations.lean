import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackLocal
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests PublicSign
set_option maxHeartbeats 850000
set_option maxRecDepth 9000
variable {I : Type}

def edgeIx (r : RowRef) (o : OpenRow r.shape) : Fin 16:=⟨o.edge.val,by
  have d:=row_depth r
  exact lt_of_lt_of_le o.edge.isLt (show 2^r.shape.depth≤2^4 from Nat.pow_le_pow_right (by omega) d.2)⟩

def rowIx (r : RowRef) (o : OpenRow r.shape) (k : Nat) (hk : k≤r.shape.depth) : Fin 16 :=
  ⟨rowIndex o k,lt_of_lt_of_le (row_index_lt o k hk) (Nat.pow_le_pow_right (by omega) (hk.trans (row_depth r).2))⟩

theorem rowIx_tip (r : RowRef) (o : OpenRow r.shape) : rowIx r o r.shape.depth (by omega)=edgeIx r o := by
  apply Fin.ext
  simp only [rowIx,rowIndex,edgeIx,Nat.sub_self,pow_zero,Nat.div_one]

def requestedIx (r : RowRef) (o : OpenRow r.shape) (j : Coordinate r.shape) : Fin 16 :=
  if h:j.val=r.shape.depth then edgeIx r o
  else mate (rowIx r o (j.val+1) (by have:=j.isLt;omega))

theorem requested_ix (r : RowRef) (o : OpenRow r.shape) (j : Coordinate r.shape) :
    (requestedIx r o j).val=openIndex o j := by
  by_cases eq:j.val=r.shape.depth
  · simp only [requestedIx,dif_pos eq,openIndex,if_pos eq,edgeIx]
  · simp only [requestedIx,dif_neg eq,openIndex,if_neg eq,mate,rowIx,rowIndex,pathChild,
      show r.shape.depth-1-j.val=r.shape.depth-(j.val+1) by omega]

def startPoint (r : RowRef) (o : OpenRow r.shape) (j : Coordinate r.shape) : Site :=
  chainAt r (domain o.pos o.owner) (requestedIx r o j) j (r.shape.caps j-o.word.val j)

theorem visible_opening (prior : I→SampleTape.Fields) (r : RowRef) (o : OpenRow r.shape) (j : Coordinate r.shape) :
    Visible prior (startPoint r o j) ↔ ∃i, registered r.number (r.opened (prior i))
      (requestedAddr r.number o j) (r.shape.caps j-o.word.val j) := by
  unfold startPoint
  rw [chain_known _ _ _ _ _ _ (Nat.sub_le ..),visible_at,requested_ix]
  rfl

def rowLocation (r : RowRef) (o : OpenRow r.shape) (k : Nat) (hk : k≤r.shape.depth) : Site :=
  let a:=domain o.pos o.owner
  if k=r.shape.depth then .mix r.number a (edgeIx r o)
  else .localTree r.number a (rowIx r o k hk) ⟨k%4,Nat.mod_lt _ (by decide)⟩

def rowShort (r : RowRef) (k : Nat) := decide (r.number.val=0 ∧ k=0)

theorem root_location (r : RowRef) (o : OpenRow r.shape) : rowLocation r o 0 (by omega)=
    .localTree r.number (domain o.pos o.owner) 0 0 := by
  have d:=row_depth r
  have ix:rowIx r o 0 (by omega)=0 := Fin.ext (by have m:=row_index_lt o 0 (by omega);change rowIndex o 0=0;simpa only [pow_zero,Nat.lt_one_iff] using m)
  simp only [rowLocation,if_neg (show 0≠r.shape.depth by omega),ix]
  rfl

theorem base_location (r : RowRef) (o : OpenRow r.shape) : rowLocation r o r.shape.depth (by omega)=.mix r.number
    (domain o.pos o.owner) (edgeIx r o) := by simp [rowLocation]

theorem location_step (r : RowRef) (o : OpenRow r.shape) (j : Fin r.shape.depth) :
    chainAt r (domain o.pos o.owner) (rowIx r o (j.val+1) j.isLt) j.castSucc 0 =
    rowLocation r o (j.val+1) j.isLt := by
  by_cases final:j.val+1=r.shape.depth
  · simp only [chainAt,if_true,if_neg (show j.val≠r.shape.depth by omega),
      Fin.val_castSucc,if_pos final,rowLocation]
    congr 1;apply Fin.ext
    simp only [rowIx,rowIndex,final,Nat.sub_self,pow_zero,Nat.div_one,edgeIx]
  · simp only [chainAt,if_true,if_neg (show j.val≠r.shape.depth by omega),
      Fin.val_castSucc,if_neg final,rowLocation]

theorem local_location (r : RowRef) (o : OpenRow r.shape) (j : Fin r.shape.depth) :
    localOutput r (domain o.pos o.owner) (parentIx (rowIx r o (j.val+1) j.isLt)) j =
      rowLocation r o j.val (by omega) := by
  simp only [localOutput,parentIx,rowLocation,if_neg (show j.val≠r.shape.depth by omega),Site.localTree.injEq,true_and,and_true]
  exact Fin.ext (row_index_next o j.val j.isLt)
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.visible_opening
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.location_step
