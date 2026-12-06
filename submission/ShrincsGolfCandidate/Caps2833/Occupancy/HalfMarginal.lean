import ShrincsGolfCandidate.Caps2833.Occupancy.HalfFixed
import ShrincsGolfCandidate.Caps2833.Occupancy.Compact
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs
import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
private theorem initial_width (r:Bool) (q:Nat) (k:Mat) :
 Replay.initialValue r q k=initial q (bins (2^ownerWidth r) q) (bins 1 q) k := by cases r <;>rfl
open private ownerFin firstOwner from ShrincsGolfCandidate.Caps2833.Occupancy.FullDirect in
private theorem start_bound {I:Type} [Fintype I] [DecidableEq I] (r:Bool) (P:Round.Bounded I) :
 umean (Batch I (Owner r)) (fun o=>P.eval (owner0 r o).1 (owner0 r o).2) ≤
 interp (Replay.initialValue r (Fintype.card I) P.mat) := by
   let D:=2^ownerWidth r
   have large:2≤D:=by cases r <;> decide
   have small:D≤16:=by cases r <;> decide
   let g (x:Fin D × (I→Fin D)):=P.eval (fun i=>Round.startOwner small (x.2 i)) (Round.startOwner small x.1)
   have own (v:Owner r): (⟨0,⟨v.toNat%16,Nat.mod_lt _ (by decide)⟩⟩:ShrincsGolfCandidate.F5_2871.OccOwner.Owner)=
             Round.startOwner small (ownerFin r v) := by
          congr 1;apply Fin.ext;exact Nat.mod_eq_of_lt (v.isLt.trans_le small)
   have convert (o:Batch I (Owner r)):P.eval (owner0 r o).1 (owner0 r o).2=g (firstOwner r o) :=
       congrArg₂ P.eval (funext fun i=>own (o.2 i)) (own o.1)
   rw [initial_width,(umean_congr convert).trans ((umean_equiv (firstOwner r) g).trans (umean_prod g))]
   exact Round.startPrice D large small P

open private high_fixed from ShrincsGolfCandidate.Caps2833.Occupancy.HalfFixed in
theorem upper_price {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (q:Replay.Quotients r)
 (b:LowerBand I) :
 umean (UpperBand I) (fun a=>umean (ExtraBand I r) (fun c=>indicator (onBand p r (halfDirect true) a b c))) ≤
 interp (Replay.initialValue r (Fintype.card I) (Replay.high r (Fintype.card I))) := by
   let cost o:=(Replay.highP (I:=I) r q).eval (owner0 r o).1 (owner0 r o).2
   have hh:=(Replay.highP_mat (I:=I) r q)
   have cap:=(start_bound r (Replay.highP (I:=I) r q)).trans_eq (congrArg (fun mat=>interp (Replay.initialValue r (Fintype.card I) mat)) hh)
   apply le_trans _ cap
   let F:=fun (a:UpperBand I) (c:ExtraBand I r)=>indicator (onBand p r (halfDirect true) a b c)
   apply upper_flexible (O:=Batch I (Owner r)) (G:=XY I (firstRow 5)) (L:=XY I (lastRow 5)) (S:=Batch I (BitVec (spareWidth r))) _ _ _ _ F cost
   exact fun o l s=>high_fixed p r q b o l s

private def recentEquiv {I:Type} : Batch I (BitVec 4) ≃ Nibble × (I→Nibble):=
 (finBits 4).symm.prodCongr (Equiv.arrowCongr (Equiv.refl _) (finBits 4).symm)
private def nib (v:BitVec 4):Nibble:=⟨v.toNat%16,Nat.mod_lt _ (by decide)⟩
private theorem nib_eq (v:BitVec 4):nib v=(finBits 4).symm v:=Fin.ext (Nat.mod_eq_of_lt v.isLt)

private theorem lower_owners {I:Type} [Fintype I] [DecidableEq I] (a:UpperBand I) (P:Round.Bounded I) :
 umean (XY I (firstRow 5)) (fun g=>let s:=lowOwner a g
   P.eval (fun i=>Round.promote s.2 (s.1 i)) s.2) ≤
 interp (initial (Fintype.card I) (bins 16 (Fintype.card I)) (bins 1 (Fintype.card I)) P.mat) := by
   let w:=fun (c:Nibble) (f:I→Nibble)=>let t:ShrincsGolfCandidate.F5_2871.OccOwner.Owner:=⟨nib (a 4).1.1,c⟩
      P.eval (fun i=>Round.promote t ⟨nib ((a 4).1.2 i),f i⟩) t
   have eq (g:XY I (firstRow 5)): (let s:=lowOwner a g; P.eval (fun i=>Round.promote s.2 (s.1 i)) s.2)=
     w (recentEquiv g.1).1 (recentEquiv g.1).2 := by
      let target:=nib (a 4).1.1
      let past:=fun i=>nib ((a 4).1.2 i)
      have ht: (⟨target,nib g.1.1⟩:ShrincsGolfCandidate.F5_2871.OccOwner.Owner)=⟨target,(finBits 4).symm g.1.1⟩ :=
        congrArg (fun v=>(⟨target,v⟩:ShrincsGolfCandidate.F5_2871.OccOwner.Owner)) (nib_eq _)
      have hi (i:I): (⟨past i,nib (g.1.2 i)⟩:ShrincsGolfCandidate.F5_2871.OccOwner.Owner)=⟨past i,(finBits 4).symm (g.1.2 i)⟩ :=
        congrArg (fun v=>(⟨past i,v⟩:ShrincsGolfCandidate.F5_2871.OccOwner.Owner)) (nib_eq _)
      exact congrArg₂ P.eval (funext fun i=>congrArg₂ Round.promote ht (hi i)) ht
   rw [umean_congr eq,umean_prod]
   have nz:Nonempty (Batch I (BitVec (1+rBits (firstRow 5).val))) := ⟨0,fun _=>0⟩
   let F:=fun z:Nibble×(I→Nibble)=>w z.1 z.2
   have ignore (e:Batch I (BitVec 4)):umean (Batch I (BitVec (1+rBits (firstRow 5).val))) (fun _=>w (recentEquiv e).1 (recentEquiv e).2)=F (recentEquiv e) := umean_const _ _
   change umean (Batch I (BitVec 4)) (fun e=>umean (Batch I (BitVec (1+rBits (firstRow 5).val))) (fun _=>w (recentEquiv e).1 (recentEquiv e).2)) ≤ _
   apply le_trans (le_of_eq ((umean_congr ignore).trans ((umean_equiv recentEquiv F).trans (umean_prod F))))
   exact Round.middle_diagonal P (fun _ _ i=>nib ((a 4).1.2 i)) (fun _ _=>nib (a 4).1.1)

open private low_fixed from ShrincsGolfCandidate.Caps2833.Occupancy.HalfFixed in
theorem lower_price {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (q:Replay.Quotients r)
 (a:UpperBand I) :
 umean (LowerBand I) (fun b=>umean (ExtraBand I r) (fun c=>indicator (onBand p r (halfDirect false) a b c))) ≤
 interp (round (sum (Fintype.card I+1) (fun z=>read (bins 16 (Fintype.card I)) (Fintype.card I) z*read (Replay.low r (Fintype.card I)) z z))) := by
   let cost (g:XY I (firstRow 5)):=let s:=lowOwner a g
     (Replay.lowP (I:=I) r q).eval (fun i=>Round.promote s.2 (s.1 i)) s.2
   have eq:=congrArg (fun mat=>initial (Fintype.card I) (bins 16 (Fintype.card I)) (bins 1 (Fintype.card I)) mat) (Replay.lowP_mat (I:=I) r q)
   have cap:=(lower_owners a (Replay.lowP r q)).trans_eq (congrArg interp (eq.trans (Replay.initial_diagonal ..)))
   apply le_trans _ cap
   let F:=fun (b:LowerBand I) (c:ExtraBand I r)=>indicator (onBand p r (halfDirect false) a b c)
   apply lower_flexible (O:=Batch I (Owner r)) (G:=XY I (firstRow 5)) (L:=XY I (lastRow 5)) (S:=Batch I (BitVec (spareWidth r))) _ _ _ _ F cost
   exact fun o g s=>low_fixed p r q a o g s
#print axioms upper_price
#print axioms lower_price
end
end F5Caps2833.Occupancy.Tape
