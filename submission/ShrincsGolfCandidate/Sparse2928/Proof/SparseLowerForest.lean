import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerRow
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
set_option maxRecDepth 6500
set_option maxHeartbeats 950000

abbrev Slot := Fin 180
def endSlot (i : Coordinate terminalShape) : Slot := ⟨i.val,by have:=i.isLt;change i.val<4 at this;omega⟩
def midSlot (s : Fin 10) (i : Coordinate middleShape) : Slot := ⟨4+5*(9-s.val)+i.val,by have:=i.isLt;change i.val<5 at this;omega⟩
def sideSlot (j : Fin 6) : Slot := ⟨54+j.val,by omega⟩
def baseTree (t : SampleTape.Fields) : Expr Slot := rowTree (Fin.last 10) (SampleTape.terminalRow t) (fun j=>.label (endSlot j)) none
def middleTree (t : SampleTape.Fields) (cur : Expr Slot) (s : Fin 10) : Expr Slot :=
  rowTree s.castSucc (SampleTape.middleRow t s) (fun j=>.label (midSlot s j)) (some cur)
def outerTree (t : SampleTape.Fields) (cur : Expr Slot) (j : Fin 6) : Expr Slot :=
  joinAt 6 0 ((Owner.initial t.2.1.1 t.2.1.2).addr/2^j.val) j.val (BitVec.ofNat 64 t.1.val) cur (.label (sideSlot j))
def forestTree (t : SampleTape.Fields) : Expr Slot :=
  (List.finRange 6).foldl (outerTree t) ((List.finRange 10).reverse.foldl (middleTree t) (baseTree t))

theorem actual_forest (h : Hash) (t : SampleTape.Fields) (p : Wire.Decoded) :
    run h (forest t p)=(forestTree t).value h p.nodes := by
  let base:=row (Fin.last 10) (SampleTape.terminalRow t) (fun j=>p.nodes (endSlot j)) none
  let mid (x:Node129) (s:Fin 10):=row s.castSucc (SampleTape.middleRow t s) (fun j=>p.nodes (midSlot s j)) (some x)
  let outer (x:Node129) (j:Fin 6):=parent 6 0 ((Owner.initial t.2.1.1 t.2.1.2).addr/2^j.val) j.val (BitVec.ofNat 64 t.1.val) x (p.nodes (sideSlot j))
  have b : run h base=(baseTree t).value h p.nodes := row_value h p.nodes _ _ (fun j=>.label (endSlot j)) none
  have m (x : Expr Slot) (s : Fin 10) : run h (mid (x.value h p.nodes) s)=(middleTree t x s).value h p.nodes :=
    row_value h p.nodes _ _ (fun j=>.label (midSlot s j)) (some x)
  have o (x : Expr Slot) (j : Fin 6) : run h (outer (x.value h p.nodes) j)=(outerTree t x j).value h p.nodes :=
    join_value h p.nodes _ _ _ _ _ x (.label (sideSlot j))
  change evalWithAnswerFn h (base >>=fun x=>(List.finRange 10).reverse.foldlM mid x >>=fun y=>(List.finRange 6).foldlM outer y)=_
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind]
  change run h ((List.finRange 6).foldlM outer (run h ((List.finRange 10).reverse.foldlM mid (run h base))))=_
  rw [b,fold_realize h p.nodes _ _ mid (middleTree t) m,fold_realize h p.nodes _ _ outer (outerTree t) o];rfl
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.actual_forest
