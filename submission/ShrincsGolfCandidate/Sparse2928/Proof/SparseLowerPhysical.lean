import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerClosure
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperInvoice
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleSpec V3.Requests V3.SparseBlindGame
open UpperSecurity (fullLabel fieldWide fields_step fields_pair)
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
variable {I : Type}

/-- Typed canonical public lower gates. Outer Merkle inputs are raw 128-bit values and
are widened as zero-topped inputs by the wire decoder and preceding hash projection. -/
inductive Physical where
  | step (r : RowRef) (addr : Word) (i : Fin 16) (j : Coordinate r.shape) (k : Fin 12) (x : Node129)
  | terminal (addr : Word) (i : Fin 16) (tip : Node129)
  | middle (s : Fin 10) (pos : Position) (owner : Owner) (i : Fin 16) (tip next : Node129)
  | localTree (r : RowRef) (addr : Word) (p : Fin 8) (j : Fin r.shape.depth) (x y : Node129)
  | outer (pos : Position) (p : Fin 32) (j : Fin 6) (a b : Node)

def Physical.query : Physical → Query
  | .step r t i j k x=>Frames.stepRequest 3 r.number i j k t x
  | .terminal t i x=>Frames.stepRequest 4 (Fin.last 10) i 0 0 t x
  | .middle s pos o i x y=>Frames.pairRequest 4 s.castSucc i 0 (domain pos o) x y
  | .localTree r t p j x y=>Frames.pairRequest 5 r.number p j t x y
  | .outer pos p j x y=>Frames.pairRequest 6 0 p j (BitVec.ofNat 64 pos.val) (Frames.asWide x) (Frames.asWide y)

def Physical.frame : Physical → Frame Site
  | .step r t i j k x=>stepFrame r t i j k x
  | .terminal t i x=>⟨.mix (Fin.last 10) t i,[(endpoint .terminal t i (Fin.last terminalShape.depth),fullLabel x)]⟩
  | .middle s pos o i x y=>let t:=domain pos o
    ⟨.mix s.castSucc t i,[(endpoint (.middle s) t i (Fin.last middleShape.depth),fullLabel x),
      (.localTree s.succ (domain pos (o.shift i)) 0 0,fullLabel y)]⟩
  | .localTree r t p j x y=>localFrame r t p j x y
  | .outer pos p j x y=>outerFrame pos p j (Frames.asWide x) (Frames.asWide y)

def Physical.admissible : Physical→Prop
  | .step r _ i j k _=>k.val<r.shape.caps j ∧ i.val<(if j.val=r.shape.depth then 2^j.val else 2^(j.val+1))
  | .terminal _ i _=>i.val<8
  | .middle ..=>True
  | .localTree _ _ p j _ _=>p.val<2^j.val
  | .outer _ p j _ _=>j.val≠0→2*p.val+1<32

theorem Physical.output (g : Physical) : decodeSite g.query=some g.frame.site := by
  cases g with
  | step r t i j k x=>
    have jb:=(shape_bounds r j).1
    simpa only [Physical.query,Physical.frame,stepFrame,Nat.mod_eq_of_lt jb] using
      link_site r.number t i ⟨j.val,jb⟩ k x
  | terminal t i x=>exact mix_single_site .. 
  | middle s pos o i x y=>exact mix_pair_site ..
  | localTree r t p j x y=>
    have bound:=row_depth r
    have jb:j.val<4:=by omega
    simpa only [Physical.query,Physical.frame,localFrame,Nat.mod_eq_of_lt jb] using
      tree_site r.number t ⟨p.val,by omega⟩ ⟨j.val,jb⟩ x y
  | outer pos p j x y=>exact outer_site ..

def Physical.header : Physical→UpperSecurity.Fields
  | .step r _ i j k _=>⟨0,3,r.number,i,j,k⟩
  | .terminal _ i _=>⟨0,4,10,i,0,0⟩
  | .middle s _ _ i _ _=>⟨0,4,s,i,0,0⟩
  | .localTree r _ p j _ _=>⟨0,5,r.number,p,j,0⟩
  | .outer _ p j _ _=>⟨0,6,0,p,j,0⟩

theorem Physical.fields (g : Physical) : UpperSecurity.extractHeader g.query=g.header := by
  cases g with
  | step r t i j k x=>have := (shape_bounds r j).1;exact fields_step _ _ _ _ _ _ _ (by decide) (by omega) (by omega) (by omega) (by omega)
  | terminal t i x=>exact fields_step _ _ _ _ _ _ _ (by decide) (by decide) (by omega) (by decide) (by decide)
  | middle s pos o i x y=>exact fields_pair _ _ _ _ _ _ _ (by decide) (by omega) (by omega) (by decide)
  | localTree r t p j x y=>have depth:=row_depth r;exact fields_pair _ _ _ _ _ _ _ (by decide) (by omega) (by omega) (by omega)
  | outer pos p j x y=>exact fields_pair _ _ _ _ _ _ _ (by decide) (by decide) (by omega) (by omega)

theorem Physical.zero_tag (g : Physical) : tagOf g.query=0 := by
  rw [UpperSecurity.legacy_tag,g.fields];cases g <;> rfl

theorem Physical.ready (prior : I→SampleTape.Fields) (seen : V3.BlindCore.Record Site)
    (sync : Synchronized prior seen) (g : Physical) (valid : g.admissible) : BindingReady g.query seen g.frame := by
  cases g with
  | step r t i j k x=>exact step_ready seen r t i j k x
  | localTree r t p j x y=>exact local_ready prior seen sync r t p j x y
  | outer pos p j x y=>exact outer_ready prior seen sync pos p j valid _ _
  | terminal t i x=>
    apply BindingReady.of_wide (actual_width _ _ _ (Physical.fields (.terminal t i x)) rfl)
    intro a m;change a∈[_] at m
    obtain rfl:=List.mem_singleton.mp m
    exact ⟨_,rfl⟩
  | middle s pos o i x y=>
    apply BindingReady.of_wide (actual_width _ _ _ (Physical.fields (.middle s pos o i x y)) rfl)
    intro a m;change a∈[_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact ⟨_,rfl⟩

theorem Physical.closed (prior : I→SampleTape.Fields) (g : Physical) (valid : g.admissible)
    (input : ∀a∈g.frame.inputs,Visible prior a.1) : Visible prior g.frame.site := by
  cases g with
  | step r t i j k x=>exact step_closed prior r t i j k x valid.1 input
  | terminal t i x=>exact mix_visible prior .terminal t i (input _ (List.mem_cons_self ..))
  | middle s pos o i x y=>exact mix_visible prior (.middle s) (domain pos o) i (input _ (List.mem_cons_self ..))
  | localTree r t p j x y=>exact local_closed_frame prior r t p j x y valid input
  | outer pos p j x y=>exact outer_closed_frame prior pos p j valid _ _ input
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Physical.ready
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Physical.closed
