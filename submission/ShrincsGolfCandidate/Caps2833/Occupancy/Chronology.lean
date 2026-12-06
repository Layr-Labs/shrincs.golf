import ShrincsGolfCandidate.Caps2833.Occupancy.Success
import Mathlib.Data.Fin.Tuple.Basic
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Path
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def sequence {S:Type} : (n:Nat)→(Fin n→Row S)→List (Row S)
| 0,_=>[]
| n+1,R=>R 0 :: sequence n (fun i=>R i.succ)
def orderedEquiv {S:Type} : (n:Nat)→(R:Fin n→Row S)→((i:Fin n)→(R i).Draw) ≃ Tape (sequence n R)
| 0,_ =>⟨fun _=>(),fun _ i=>Fin.elim0 i,fun _=>funext (fun i=>Fin.elim0 i),fun _=>rfl⟩
| n+1,R=>(Fin.consEquiv (fun i=>(R i).Draw)).symm.trans ((Equiv.refl _).prodCongr (orderedEquiv n (fun i=>R i.succ)))

theorem trajectory {S:Type} : ∀ (n:Nat) (R:Fin n→Row S) (draw:(i:Fin n)→(R i).Draw) (state:Nat→S),
 (∀i,(R i).ok (state i.val) (draw i))→
 (∀i,(R i).next (state i.val) (draw i)=state (i.val+1))→
 pass (sequence n R) (state 0) (orderedEquiv n R draw)
 | 0,_,_,_,_,_=>trivial
 | n+1,R,draw,state,ok,next=>by
   change (R 0).ok (state 0) (draw 0) ∧ pass (sequence n (fun i=>R i.succ)) ((R 0).next (state 0) (draw 0))
      (orderedEquiv n (fun i=>R i.succ) (fun i=>draw i.succ))
   refine ⟨ok 0,?_⟩
   have head : (R 0).next (state 0) (draw 0) = state 1 := next 0
   rw [head]
   exact trajectory n (fun i=>R i.succ) (fun i=>draw i.succ) (fun k=>state (k+1))
      (fun i=>ok i.succ) (fun i=>next i.succ)

/-- The state after the terminal check is never inspected. This version permits an identity
terminal transition even when the receipt describes further, unused owner shifts. -/
theorem trajectory_open {S:Type} : ∀ (n:Nat) (R:Fin n→Row S) (draw:(i:Fin n)→(R i).Draw) (state:Nat→S),
 (∀i,(R i).ok (state i.val) (draw i))→
 (∀i,i.val+1<n→(R i).next (state i.val) (draw i)=state (i.val+1))→
 pass (sequence n R) (state 0) (orderedEquiv n R draw)
 | 0,_,_,_,_,_=>trivial
 | 1,R,draw,state,ok,_=>⟨ok 0,trivial⟩
 | n+2,R,draw,state,ok,next=>by
   change (R 0).ok (state 0) (draw 0) ∧ pass (sequence (n+1) (fun i=>R i.succ)) ((R 0).next (state 0) (draw 0))
      (orderedEquiv (n+1) (fun i=>R i.succ) (fun i=>draw i.succ))
   refine ⟨ok 0,?_⟩
   have head : (R 0).next (state 0) (draw 0)=state 1 := next 0 (by change 1<n+2;omega)
   rw [head]
   exact trajectory_open (n+1) (fun i=>R i.succ) (fun i=>draw i.succ) (fun k=>state (k+1))
      (fun i=>ok i.succ) (fun i hi=>next i.succ (by change i.val+1+1<n+2;omega))

theorem sequence_chance {S:Type} (n:Nat) (R:Fin n→Row S) (state:S) :
  umean ((i:Fin n)→(R i).Draw) (fun f=>if pass (sequence n R) state (orderedEquiv n R f) then 1 else 0)
     =success (sequence n R) state := by
 unfold success
 exact umean_equiv (orderedEquiv n R) (fun t:Tape (sequence n R)=>if pass (sequence n R) state t then (1:ℚ) else 0)
#print axioms trajectory
#print axioms sequence_chance
end
end F5Caps2833.Occupancy.Path
end

section
namespace F5Caps2833.Occupancy.Path
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical
theorem step_expectation {S:Type} (r:Row S) (rs:List (Row S)) (s:S) (next:S→ℚ)
 (eq:∀t,success rs t=next t) :
 success (r::rs) s=umean r.Draw (fun a=>(if r.ok s a then (1:ℚ) else 0)*next (r.next s a)) :=
 (success_cons r rs s).trans (umean_congr fun a=>congrArg (fun v=>(if r.ok s a then (1:ℚ) else 0)*v) (eq (r.next s a)))
theorem terminal_expectation {S:Type} (r:Row S) (s:S) :
 success [r] s=umean r.Draw (fun a=>if r.ok s a then (1:ℚ) else 0) := by
   apply (step_expectation r [] s (fun _=>1) success_nil).trans
   apply umean_congr;intro a; apply mul_one
#print axioms step_expectation
end
end F5Caps2833.Occupancy.Path
end

section
namespace F5Caps2833.Occupancy.Path
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
abbrev OwnerState (I:Type) := (I→Owner)×Owner
abbrev WordField (I E X:Type) := E × (I→E) × X × (I→X)
variable {I X:Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]

private theorem out_prod {A B C D:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
 (f:A×B×C×D→ℚ) : umean (A×B×C×D) f=
  umean A (fun x=>umean B (fun y=>umean C (fun z=>umean D (fun t=>f (x,y,z,t))))) := by
   rw [umean_prod]
   apply umean_congr;intro x
   rw [umean_prod]
   apply umean_congr;intro y
   exact umean_prod _

private theorem out_prod_any {A B C D:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
 (all:Fintype (A×B×C×D)) (f:A×B×C×D→ℚ) : @umean _ all f=
  umean A (fun x=>umean B (fun y=>umean C (fun z=>umean D (fun t=>f (x,y,z,t))))) := by
  apply Eq.trans _ (out_prod f)
  exact congrArg (fun i:Fintype (A×B×C×D)=>@umean _ i f) (Subsingleton.elim _ _)

def ordinaryRow (I:Type) [Fintype I] {X:Type} [Fintype X] (g:X→Fin 4→Nat) : Row (OwnerState I) where
 Draw:=WordField I Nibble X
 inst:=inferInstance
 ok z u:=Round.covGL g z.1 z.2 u.1 u.2.1 u.2.2.1 u.2.2.2
 next z u:=(fun i=>(z.1 i).shift (u.2.1 i),z.2.shift u.1)

def guardedRow (I:Type) [Fintype I] {X:Type} [Fintype X] (g:X→Coordinate shapeG→Nat) : Row (OwnerState I) where
 Draw:=WordField I Nibble X
 inst:=inferInstance
 ok z u:=Round.covG shapeG g z.1 z.2 u.1 u.2.1 u.2.2.1 u.2.2.2
 next z u:=(fun i=>(z.1 i).shift (u.2.1 i),z.2.shift u.1)

def finalRow (I:Type) [Fintype I] {X:Type} [Fintype X] (s:GuardShape) (g:X→Coordinate s→Nat) : Row (OwnerState I) where
 Draw:=WordField I (Edge s) X
 inst:=inferInstance
 ok z u:=Round.covG s g z.1 z.2 u.1 u.2.1 u.2.2.1 u.2.2.2
 next z _:=z

abbrev Represents (rows:List (Row (OwnerState I))) (v:Round.Bounded I) :=
 ∀z:OwnerState I,success rows z=v.eval z.1 z.2

theorem regular_law (g:X→Fin 4→Nat) (n:Nat→Nat→Nat→Nat) (h:Round.OrdinaryLocal g n)
 (rows:List (Row (OwnerState I))) (old:Round.Bounded I) (law:Represents rows old) :
 Represents (ordinaryRow I g::rows) (Round.regularPrice g n h old) := by
 intro z
 apply (step_expectation (ordinaryRow I g) rows z (fun t=>old.eval t.1 t.2) law).trans
 exact out_prod_any (ordinaryRow I g).inst (fun u:WordField I Nibble X=>
   (if (ordinaryRow I g).ok z u then (1:ℚ) else 0)*old.eval ((ordinaryRow I g).next z u).1 ((ordinaryRow I g).next z u).2)

theorem guard_law (g:X→Coordinate shapeG→Nat) (n:Nat→Nat→Nat) (h:Round.GuardLocal shapeG g n)
 (rows:List (Row (OwnerState I))) (old:Round.Bounded I) (law:Represents rows old) :
 Represents (guardedRow I g::rows) (Round.guardPrice g n h old) := by
 intro z
 apply (step_expectation (guardedRow I g) rows z (fun t=>old.eval t.1 t.2) law).trans
 exact out_prod_any (guardedRow I g).inst (fun u:WordField I Nibble X=>
   (if (guardedRow I g).ok z u then (1:ℚ) else 0)*old.eval ((guardedRow I g).next z u).1 ((guardedRow I g).next z u).2)

theorem end_law (s:GuardShape) (side:2≤2^s.depth) (g:X→Coordinate s→Nat) (n:Nat→Nat→Nat) (h:Round.GuardLocal s g n) :
 Represents [finalRow I s g] (Round.endPrice s side g n h) := by
 intro z
 apply (terminal_expectation (finalRow I s g) z).trans
 exact out_prod_any (finalRow I s g).inst (fun u:WordField I (Edge s) X=>if (finalRow I s g).ok z u then (1:ℚ) else 0)
#print axioms regular_law
#print axioms guard_law
#print axioms end_law
end
end F5Caps2833.Occupancy.Path
end

section
namespace F5Caps2833.Occupancy.Path
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
variable {I:Type} [Fintype I] [DecidableEq I]
def fiveRows (r:Bool) (off:Nat) (rest:List (Row (OwnerState I))) : List (Row (OwnerState I)) :=
  ordinaryRow I (Replay.oDigits r off) :: ordinaryRow I (Replay.oDigits r (off+1)) ::
  ordinaryRow I (Replay.oDigits r (off+2)) :: ordinaryRow I (Replay.oDigits r (off+3)) ::
  ordinaryRow I (Replay.oDigits r (off+4)) :: rest

private theorem represents_five (r:Bool) (a:Replay.Quotients r) (off:Nat) (ho:off=0 ∨ off=6)
 (rows:List (Row (OwnerState I))) (old:Round.Bounded I) (law:Represents rows old) :
 Represents (fiveRows r off rows) (Replay.priced5 r a off ho old) := by
   rcases ho with h|h <;> subst off
   · exact (regular_law _ _ (a.ordinary 0 (Or.inl (by decide))) _ _ (regular_law _ _ (a.ordinary 1 (Or.inl (by decide))) _ _ (regular_law _ _ (a.ordinary 2 (Or.inl (by decide))) _ _ (regular_law _ _ (a.ordinary 3 (Or.inl (by decide))) _ _ (regular_law _ _ (a.ordinary 4 (Or.inl (by decide))) _ _ law)))))
   · exact (regular_law _ _ (a.ordinary 6 (Or.inr ⟨by decide,by decide⟩)) _ _ (regular_law _ _ (a.ordinary 7 (Or.inr ⟨by decide,by decide⟩)) _ _ (regular_law _ _ (a.ordinary 8 (Or.inr ⟨by decide,by decide⟩)) _ _ (regular_law _ _ (a.ordinary 9 (Or.inr ⟨by decide,by decide⟩)) _ _ (regular_law _ _ (a.ordinary 10 (Or.inr ⟨by decide,by decide⟩)) _ _ law)))))

def lowRows (r:Bool) : List (Row (OwnerState I)) := fiveRows r 6 [finalRow I shapeL (Replay.gDigits r 11)]
def highRows (r:Bool) : List (Row (OwnerState I)) := fiveRows r 0 [finalRow I shapeG (Replay.gDigits r 5)]
def fullRows (r:Bool) : List (Row (OwnerState I)) := fiveRows r 0 (guardedRow I (Replay.gDigits r 5)::lowRows r)

theorem represents_low (r:Bool) (a:Replay.Quotients r) : Represents (lowRows (I:=I) r) (Replay.lowP r a) :=
 represents_five r a 6 (Or.inr rfl) _ _ (end_law shapeL (by decide) _ _ a.guard11)
theorem represents_high (r:Bool) (a:Replay.Quotients r) : Represents (highRows (I:=I) r) (Replay.highP r a) :=
 represents_five r a 0 (Or.inl rfl) _ _ (end_law shapeG (by decide) _ _ a.guard5)
theorem represents_full (r:Bool) (a:Replay.Quotients r) : Represents (fullRows (I:=I) r) (Replay.midP r a) :=
 represents_five r a 0 (Or.inl rfl) _ _ (guard_law _ _ a.guard5 _ _ (represents_low r a))
#print axioms represents_full
end
end F5Caps2833.Occupancy.Path
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
def edgeFin (j:Fin 12) (n:Nat) (hn:2^edgeWidth j.val=n) : BitVec (edgeWidth j.val) ≃ Fin n :=
 (finBits _).symm.trans (finCongr hn)
def packet {I:Type} (j:Fin 12) (n:Nat) (hn:2^edgeWidth j.val=n) :
 XY I j ≃ Path.WordField I (Fin n) (Replay.Draw j.val) where
 toFun v:=(edgeFin j n hn v.1.1,fun i=>edgeFin j n hn (v.1.2 i),v.2.1.toFin,fun i=>(v.2.2 i).toFin)
 invFun v:=(((edgeFin j n hn).symm v.1,fun i=>(edgeFin j n hn).symm (v.2.1 i)),BitVec.ofFin v.2.2.1,fun i=>BitVec.ofFin (v.2.2.2 i))
 left_inv v:=by simp only [Equiv.symm_apply_apply,Prod.eta]
 right_inv v:=by simp only [Equiv.apply_symm_apply,Prod.eta]

def chronologicalState {I:Type} (p:Site) (r:Bool) (z:(I→Fields r)×Fields r) (k:Nat) : Path.OwnerState I :=
 (fun i=>owner (readField p r (z.1 i)) k,owner (readField p r z.2) k)
def directAt {I:Type} [Fintype I] (p:Site) (r:Bool) (z:(I→Fields r)×Fields r) (j:Fin 12) : Prop :=
 ∀ k:Fin 5,k.val<depth j+(if j.val=5 ∨ j.val=11 then 1 else 0) →
 rowDirect (history (fun i=>readField p r (z.1 i))) (readField p r z.2) j k

private theorem edge_nibble (p:Site) (r:Bool) (j:Fin 12) (hn:2^edgeWidth j.val=16) (z:Fields r) :
 edgeFin j 16 hn (z.2.1 j)=(readField p r z).edge j := by
   apply Fin.ext
   change (z.2.1 j).toNat=(z.2.1 j).toNat%16
   exact (Nat.mod_eq_of_lt (hn ▸ (z.2.1 j).isLt)).symm

theorem regular_ok {I:Type} [Fintype I] (p:Site) (r:Bool) (j:Fin 12) (h11:j.val≠11)
 (z:(I→Fields r)×Fields r) (hc:directAt p r z j) :
 (Path.ordinaryRow I (Replay.oDigits r j.val)).ok (chronologicalState p r z j.val)
    (packet j 16 (by simp [edgeWidth,h11]) ((byRow I r z).2.1 j)) := by
  have h:=ordinaryFields p r j h11 z.1 z.2 (fun k=> hc _ (by have := k.isLt;simp [depth,h11];omega))
  have hn:2^edgeWidth j.val=16 := by simp [edgeWidth,h11]
  have eh : (fun i=>(readField p r (z.1 i)).edge j)=
    (fun i=>edgeFin j 16 hn ((z.1 i).2.1 j)) := funext fun i=>(edge_nibble p r j hn (z.1 i)).symm
  rw [←edge_nibble p r j hn z.2,eh] at h
  exact h

private theorem guarded_fin (p:Site) (r:Bool) (j:Fin 12) (s:GuardShape)
 (hn:2^edgeWidth j.val=2^s.depth) (hs:2^s.depth≤16) (z:Fields r) :
 edgeFin j _ hn (z.2.1 j)=gEdge j s (readField p r z) := by
   apply Fin.ext
   have b:(z.2.1 j).toNat<2^s.depth:=hn ▸ (z.2.1 j).isLt
   change (z.2.1 j).toNat=((z.2.1 j).toNat%16)%2^s.depth
   rw [Nat.mod_eq_of_lt (lt_of_lt_of_le b hs),Nat.mod_eq_of_lt b]

theorem guarded_ok {I:Type} [Fintype I] (p:Site) (r:Bool) (j:Fin 12) (s:GuardShape)
 (hg:j.val=5 ∨ j.val=11) (hd:s.depth=depth j) (hs:s.depth<5)
 (z:(I→Fields r)×Fields r) (hc:directAt p r z j) :
 (Path.finalRow I s (Replay.gDigits r j.val)).ok (chronologicalState p r z j.val)
    (packet j (2^s.depth) (by rw [hd];rfl) ((byRow I r z).2.1 j)) := by
   have h:=guardedFields p r j s hg hd hs z.1 z.2
     (fun k=>hc _ (by have := k.isLt;simp only [hg,↓reduceIte];omega))
   have h16:2^s.depth≤16:=by change 2^s.depth≤2^4;exact Nat.pow_le_pow_right (by decide) (by omega)
   have hn:2^edgeWidth j.val=2^s.depth := by rw [hd];rfl
   have eh : (fun i=>gEdge j s (readField p r (z.1 i)))=
     (fun i=>edgeFin j _ hn ((z.1 i).2.1 j)) := funext fun i=>(guarded_fin p r j s hn h16 (z.1 i)).symm
   rw [←guarded_fin p r j s hn h16 z.2,eh] at h
   exact h

theorem step_next {I:Type} (p:Site) (r:Bool) (j:Fin 12) (hn:2^edgeWidth j.val=16)
 (z:(I→Fields r)×Fields r) :
 (fun i=>((chronologicalState p r z j.val).1 i).shift ((packet j 16 hn ((byRow I r z).2.1 j)).2.1 i),
   (chronologicalState p r z j.val).2.shift (packet j 16 hn ((byRow I r z).2.1 j)).1) =
 chronologicalState p r z (j.val+1) := by
   have eq:(⟨j.val%12,Nat.mod_lt _ (by decide)⟩:Fin 12)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
   unfold chronologicalState
   change (_,_)=(fun i=>(owner _ j.val).shift (ed _ j.val),(owner _ j.val).shift (ed _ j.val))
   simp only [ed,eq,packet,Equiv.coe_fn_mk,byRow]
   rw [edge_nibble p r j hn z.2]
   simp_rw [fun i=>edge_nibble p r j hn (z.1 i)]

#print axioms regular_ok
#print axioms guarded_ok
#print axioms step_next
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
structure CheckedRow (I:Type) [Fintype I] (r middleFinal:Bool) (j:Fin 12) where
 row:Path.Row (Path.OwnerState I)
 draw: XY I j ≃ row.Draw
 covered: ∀ (p:Site) (z:(I→Fields r)×Fields r),directAt p r z j→
    row.ok (chronologicalState p r z j.val) (draw ((byRow I r z).2.1 j))
 shift:∀ (p:Site) (z:(I→Fields r)×Fields r),j.val<11→(middleFinal=false ∨ j.val≠5)→
    row.next (chronologicalState p r z j.val) (draw ((byRow I r z).2.1 j))=chronologicalState p r z (j.val+1)

private def ordinaryChecked (I:Type) [Fintype I] (r f:Bool) (j:Fin 12) (hj:j.val≠11) :
 CheckedRow I r f j where
 row:=Path.ordinaryRow I (Replay.oDigits r j.val)
 draw:=packet j 16 (by simp [edgeWidth,hj])
 covered p z:=regular_ok p r j hj z
 shift p z _ _:=step_next p r j _ z

private def middleChecked (I:Type) [Fintype I] (r f:Bool) : CheckedRow I r f 5 := by
   cases f
   · exact {row:=Path.guardedRow I (Replay.gDigits r 5),draw:=packet 5 16 rfl,
            covered:=fun p z=>guarded_ok p r 5 shapeG (Or.inl rfl) rfl (by decide) z,
            shift:=fun p z _ _=>step_next p r 5 rfl z}
   · exact {row:=Path.finalRow I shapeG (Replay.gDigits r 5),draw:=packet 5 16 rfl,
            covered:=fun p z=>guarded_ok p r 5 shapeG (Or.inl rfl) rfl (by decide) z,
            shift:=fun _ _ _ h=>False.elim (by rcases h with x|x;cases x;exact x rfl)}

private def finalChecked (I:Type) [Fintype I] (r f:Bool) : CheckedRow I r f 11 where
 row:=Path.finalRow I shapeL (Replay.gDigits r 11)
 draw:=packet 11 8 rfl
 covered p z:=guarded_ok p r 11 shapeL (Or.inr rfl) rfl (by decide) z
 shift _ _ h _:=False.elim (by exact (Nat.lt_irrefl 11) h)

def mark (I:Type) [Fintype I] (r f:Bool) (j:Fin 12) : CheckedRow I r f j :=
 if h:j=11 then h ▸ finalChecked I r f else if m:j=5 then m ▸ middleChecked I r f
 else ordinaryChecked I r f j (fun eq=>h (Fin.ext eq))

theorem mark_full {I:Type} [Fintype I] [DecidableEq I] (r:Bool) :
 Path.sequence 12 (fun j=>(mark I r false j).row)=Path.fullRows (I:=I) r := rfl
theorem mark_low {I:Type} [Fintype I] [DecidableEq I] (r:Bool) :
 Path.sequence 6 (fun j=>(mark I r false (Fin.natAdd 6 j)).row)=Path.lowRows (I:=I) r := rfl
theorem mark_upper {I:Type} [Fintype I] [DecidableEq I] (r:Bool) :
 Path.sequence 6 (fun j=>(mark I r true (Fin.castAdd 6 j)).row)=Path.highRows (I:=I) r := rfl

/-- All direct rows in the physical forest imply acceptance of the single chronological
continuation. Each of the 24 route/row rank alphabets is used at its physical position. -/
theorem full_path {I:Type} [Fintype I] (p:Site) (r:Bool) (z:(I→Fields r)×Fields r)
 (good:∀j,directAt p r z j) :
 Path.pass (Path.sequence 12 (fun j=>(mark I r false j).row)) (chronologicalState p r z 0)
 (Path.orderedEquiv 12 (fun j=>(mark I r false j).row)
   (fun j=>(mark I r false j).draw ((byRow I r z).2.1 j))) :=
 Path.trajectory_open 12 _ _ (chronologicalState p r z)
   (fun j=>(mark I r false j).covered p z (good j))
   (fun j hj=>(mark I r false j).shift p z (by omega) (Or.inl rfl))
#print axioms full_path
end
end F5Caps2833.Occupancy.Tape
end
