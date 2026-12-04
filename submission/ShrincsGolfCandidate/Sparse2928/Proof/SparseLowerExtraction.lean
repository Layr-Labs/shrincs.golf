import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackOuter
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackForest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPublicRun
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame PublicVerify PublicSign
open V3.SecFinish (queryTrace)
set_option maxHeartbeats 850000
set_option maxRecDepth 9200
variable {I : Type}

def pathOwner (t : SampleTape.Fields) : Fin 64 := ⟨(Owner.initial t.2.1.1 t.2.1.2).addr,by
  simp only [Owner.initial_addr];have:=t.2.1.1.isLt;have:=t.2.1.2.isLt;omega⟩

theorem path_owner_eq (t : SampleTape.Fields) : ownerOf (pathOwner t)=Owner.initial t.2.1.1 t.2.1.2 :=
  Owner.addr_injective (owner_addr _)

theorem outer_start (t : SampleTape.Fields) : outerLocation t.1 (pathOwner t) 0=rootAt t 0 := by
  unfold outerLocation
  rw [if_pos rfl,path_owner_eq]
  rfl

theorem side_scope (prior : I→SampleTape.Fields) (t : SampleTape.Fields) (j : Fin 6) : SlotKnown prior t (sideSlot j) := by
  constructor
  · intro s k eq
    have e:=congrArg (fun k:Slot=>k.val) eq
    change 4+5*(9-s.val)+k.val=54+j.val at e
    have d:k.val<5:=k.isLt
    omega
  · intro k eq
    have e:=congrArg (fun k:Slot=>k.val) eq
    change k.val=54+j.val at e;have d:k.val<4:=k.isLt;omega

theorem side_narrow (p : Wire.Decoded) (j : Fin 6) : Narrow (p.nodes (sideSlot j)) := by
  have all : ∀k : Fin 6,Wire.lane (sideSlot k)=none:=by decide +kernel
  exact p.canonical _ (all j)

def levels (n : Nat) (hn:n≤6) : List (Fin 6) := (List.finRange n).map fun j=>⟨j.val,by omega⟩

theorem levels_succ (n : Nat) (hn : n+1≤6) : levels (n+1) hn=levels n (by omega)++[⟨n,by omega⟩] := by
  unfold levels;rw [List.finRange_succ_last];simp only [List.map_append,List.map_map,List.map_cons,List.map_nil];rfl

def SideChecks (c : TraceContext I Slot) (t : SampleTape.Fields) := ∀j : Fin 6,
  c.Checks (.label (sideSlot j)) (outerAt t.1 (outerMate (outerIndex (pathOwner t) j.val)) j) true

theorem scope_sides (c : TraceContext I Slot) (t : SampleTape.Fields) (goal : c.need=SlotKnown c.prior t) :
    SideChecks c t := by
  intro j;apply leaf_back;intro _;rw [goal];exact side_scope c.prior t j

theorem outer_stage (c : TraceContext I Slot) (t : SampleTape.Fields) (p : Wire.Decoded)
    (rows : RowChecks c t) (sides : SideChecks c t) (wire : c.input=p.nodes) (n : Nat) (hn : n≤6) :
    let u:=(levels n hn).foldl (outerTree t) (firstOuter t)
    c.Checks u (outerLocation t.1 (pathOwner t) n) true ∧ Narrow (c.val u) := by
  induction n with
  | zero=>
    change c.Checks (firstOuter t) _ true ∧ Narrow (c.val (firstOuter t))
    rw [outer_start]
    exact ⟨rows_checked c t rows,rows_narrow c t⟩
  | succ n ih=>
    let k:=pathOwner t
    let j : Fin 6:=⟨n,by omega⟩
    let u:=(levels n (by omega)).foldl (outerTree t) (firstOuter t)
    let y : Expr Slot:=.label (sideSlot j)
    obtain ⟨pass,narrow⟩:=ih (by omega)
    have prev : c.Checks u (outerAt t.1 (outerIndex k n) j) true:=(location_outer ..) ▸ pass
    have side : c.Checks y (outerAt t.1 (outerMate (outerIndex k n)) j) true:=sides j
    have ny : Narrow (c.val y):=by change Narrow (c.input (sideSlot j));rw [wire];exact side_narrow p j
    have step:=back_outer c t.1 (outerIndex k n) j (index_bound k n) u y narrow ny prev side
    have next : Site.outer (BitVec.ofNat 64 t.1.val) (outerParent (outerIndex k n)) j=outerLocation t.1 k (n+1):=location_next t.1 k j
    rw [next] at step
    rw [levels_succ,List.foldl_append]
    refine ⟨step,?_⟩
    have merged (index : Nat) (x y : Expr Slot) : Narrow (c.val (joinAt 6 0 index j.val (BitVec.ofNat 64 t.1.val) x y)) := by
      unfold joinAt;split <;> rfl
    exact merged _ _ _

theorem all_slots (c : TraceContext I Slot) (t : SampleTape.Fields) (p : Wire.Decoded)
    (rows : RowChecks c t) (sides : SideChecks c t) (wire : c.input=p.nodes)
    (inside : ∀q∈queryTrace c.h (forest t p),q∈c.calls)
    (root : run c.h (forest t p)=Frames.asWide (loNode (c.w (.outer (BitVec.ofNat 64 t.1.val) 0 5)))) :
    ∀k : Slot,k.val<60→c.need k := by
  have check:= (outer_stage c t p rows sides wire 6 (by decide)).1
  have everything : levels 6 (by decide)=List.finRange 6:=List.map_id _
  rw [everything,location_last] at check
  let site:=Site.outer (BitVec.ofNat 64 t.1.val) 0 5
  change c.Checks (forestTree t) site true at check
  have seen : Visible c.prior site:=⟨t.1,rfl,Or.inl ⟨rfl,rfl⟩⟩
  have grounded : (readLabel true ((forestTree t).value c.h c.input)).Matches (low c.w site) := by
    rw [wire,←actual_forest,root];exact UpperSecurity.low_answer _
  have allow : (forestTree t).Allowed c.h c.input (·∈c.calls):=wire ▸ forest_allowed c.h _ t p inside
  have all:=check allow seen grounded
  exact fun k h=>all k (forest_guards t k h)

theorem real_routed (h : Hash) (w : V3.SecPlanting.Words Site) (prior : I→SampleTape.Fields)
    (t : SampleTape.Fields) (p : Wire.Decoded) (calls : List Query) (clear : Clear h w prior calls)
    (inside : ∀q∈queryTrace h (forest t p),q∈calls)
    (root : run h (forest t p)=Frames.asWide (loNode (w (.outer (BitVec.ofNat 64 t.1.val) 0 5)))) :
    SampleTape.registeredRoute prior t := by
  let c:=forWire h w prior t p calls clear
  have all:=all_slots c t p (scope_rows c t rfl) (scope_sides c t rfl) rfl inside root
  constructor
  · intro s j
    have small : (midSlot s j).val<60:=by have :=j.isLt;change j.val<5 at this;unfold midSlot;dsimp only;omega
    exact (all _ small).1 s j rfl
  · intro j
    have small : (endSlot j).val<60:=by have :=j.isLt;change j.val<4 at this;unfold endSlot;dsimp only;omega
    exact (all _ small).2 j rfl
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.real_routed
