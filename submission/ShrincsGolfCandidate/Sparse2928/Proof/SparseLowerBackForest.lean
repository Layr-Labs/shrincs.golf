import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackRow
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests PublicSign
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
variable {I : Type}

def forWire (h : Hash) (w : V3.SecPlanting.Words Site) (prior : I→SampleTape.Fields) (t : SampleTape.Fields)
    (p : Wire.Decoded) (calls : List Query) (clear : Clear h w prior calls) : TraceContext I Slot :=
  ⟨h,w,prior,calls,p.nodes,SlotKnown prior t,clear⟩

theorem mid_ix (s z : Fin 10) (j l : Coordinate middleShape) (eq : midSlot s j=midSlot z l) : s=z ∧ j=l := by
  have v:=congrArg Fin.val eq
  change 4+5*(9-s.val)+j.val=4+5*(9-z.val)+l.val at v
  have jlim:j.val<5:=j.isLt;have llim:l.val<5:=l.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem no_end_mid (s : Fin 10) (j : Coordinate middleShape) (k : Coordinate terminalShape) : endSlot k ≠ midSlot s j := by
  intro eq;have e:=congrArg Fin.val eq;change k.val=4+5*(9-s.val)+j.val at e;have h:k.val<4:=k.isLt;omega

theorem guard_mid (c : TraceContext I Slot) (t : SampleTape.Fields) (goal : c.need=SlotKnown c.prior t)
    (s : Fin 10) (j : Coordinate middleShape) :
    c.Checks (.label (midSlot s j)) (startPoint (.middle s) (SampleTape.middleRow t s) j) false := by
  apply leaf_back;intro known;rw [goal]
  constructor
  · intro z l eq;obtain ⟨rfl,rfl⟩:=mid_ix _ _ _ _ eq;exact (visible_opening ..).mp known
  · intro k eq;exact False.elim (no_end_mid s j k eq)

theorem guard_end (c : TraceContext I Slot) (t : SampleTape.Fields) (goal : c.need=SlotKnown c.prior t)
    (j : Coordinate terminalShape) : c.Checks (.label (endSlot j)) (startPoint .terminal (SampleTape.terminalRow t) j) false := by
  apply leaf_back;intro known;rw [goal]
  constructor
  · intro s k eq;exact False.elim (no_end_mid s k j eq.symm)
  · intro k eq
    have same : k=j:=Fin.ext (congrArg (fun k:Slot=>k.val) eq)
    subst k
    exact (visible_opening ..).mp known

def rootAt (t : SampleTape.Fields) (s : Rounds) := Site.localTree s (domain t.1 (routeOwner t s)) 0 0

structure RowChecks (c : TraceContext I Slot) (t : SampleTape.Fields) : Prop where
  terminal : ∀j,c.Checks (.label (endSlot j)) (startPoint .terminal (SampleTape.terminalRow t) j) false
  middle : ∀s j,c.Checks (.label (midSlot s j)) (startPoint (.middle s) (SampleTape.middleRow t s) j) false

theorem scope_rows (c : TraceContext I Slot) (t : SampleTape.Fields) (goal : c.need=SlotKnown c.prior t) :
    RowChecks c t := ⟨guard_end c t goal,guard_mid c t goal⟩

theorem end_checked (c : TraceContext I Slot) (t : SampleTape.Fields) (covered : RowChecks c t) :
    c.Checks (baseTree t) (rootAt t (Fin.last 10)) false := by
  let r:=RowRef.terminal
  let row:=SampleTape.terminalRow t
  let given:=fun j=>Expr.label (endSlot j)
  have guards : ∀j,c.Checks (given j) (startPoint r row j) false:=covered.terminal
  have back:=back_tip c r row given guards
  have small:(edgeIx r row).val<8:=row.edge.isLt
  have mixed:=back_terminal c (domain row.pos row.owner) (edgeIx r row) small _ back
  exact back_row c r row given none guards mixed

theorem mid_checked (c : TraceContext I Slot) (t : SampleTape.Fields) (covered : RowChecks c t)
    (s : Fin 10) (u : Expr Slot) (before : c.Checks u (rootAt t s.succ) false) :
    c.Checks (middleTree t u s) (rootAt t s.castSucc) (decide (s.val=0)) := by
  let r:=RowRef.middle s
  let row:=SampleTape.middleRow t s
  let given:=fun j=>Expr.label (midSlot s j)
  have guards : ∀j,c.Checks (given j) (startPoint r row j) false:=covered.middle s
  have tip:=back_tip c r row given guards
  have child : c.Checks u (.localTree s.succ (domain row.pos (row.owner.shift row.edge)) 0 0) false := by
    simpa only [rootAt,routeOwner,SampleTape.owner_shift,row,SampleTape.middleRow] using before
  have mix:=back_middle c s row.pos row.owner row.edge _ u tip child
  have done:=back_row c r row given (some u) guards mix
  have flag : rowShort r 0=decide (s.val=0):=by simp [rowShort,r,RowRef.number]
  rw [flag] at done
  exact done

theorem middle_fold (c : TraceContext I Slot) (t : SampleTape.Fields) (covered : RowChecks c t)
    (n : Nat) (hn : n≤10) (u : Expr Slot) (before : c.Checks u (rootAt t ⟨n,by omega⟩) (decide (n=0))) :
    c.Checks ((stages n hn).foldl (middleTree t) u) (rootAt t 0) true := by
  induction n generalizing u with
  | zero=>exact before
  | succ n ih=>
    let s : Fin 10:=⟨n,by omega⟩
    have child : c.Checks u (rootAt t s.succ) false:=by simpa only [s,Fin.succ,Nat.succ_ne_zero,decide_false] using before
    have stage:=mid_checked c t covered s u child
    rw [stages_succ,List.foldl_cons]
    exact ih (by omega) _ stage

def firstOuter (t : SampleTape.Fields) : Expr Slot := (List.finRange 10).reverse.foldl (middleTree t) (baseTree t)

theorem rows_checked (c : TraceContext I Slot) (t : SampleTape.Fields) (covered : RowChecks c t) :
    c.Checks (firstOuter t) (rootAt t 0) true := by
  have done:=middle_fold c t covered 10 (by decide) (baseTree t) (end_checked c t covered)
  rwa [stages_all] at done

theorem rows_narrow (c : TraceContext I Slot) (t : SampleTape.Fields) : Narrow (c.val (firstOuter t)) := by
  have merge (i : Nat) (addr : Word) (x y : Expr Slot) : Narrow (c.val (joinAt 5 0 i 0 addr x y)) := by
    unfold joinAt;split <;> rfl
  have final (x : Expr Slot) : Narrow (c.val (rowStep (0 : Fin 11) (SampleTape.middleRow t 0) (fun j=>.label (midSlot 0 j)) x ⟨0,by decide⟩)) :=
    merge _ _ _ _
  exact final _
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.rows_checked
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.rows_narrow
