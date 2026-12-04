import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerUnique
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperCanonical
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

/-- Static parameters of one addressed gate, independent of its input values. -/
inductive GateID where
  | step (r : RowRef) (addr : Word) (i : Fin 16) (j : Coordinate r.shape) (k : Fin 12)
  | terminal (addr : Word) (i : Fin 16)
  | middle (s : Fin 10) (pos : Position) (o : Owner) (i : Fin 16)
  | localTree (r : RowRef) (addr : Word) (p : Fin 8) (j : Fin r.shape.depth)
  | outer (pos : Position) (p : Fin 32) (j : Fin 6)

def Physical.ident : Physical → GateID
  | .step r t i j k _=>.step r t i j k
  | .terminal t i _=>.terminal t i
  | .middle s p o i _ _=>.middle s p o i
  | .localTree r t p j _ _=>.localTree r t p j
  | .outer p i j _ _=>.outer p i j

def GateID.site : GateID → Site
  | .step r t i j k=>.step r.number t i ⟨j.val%5,Nat.mod_lt _ (by decide)⟩ k
  | .terminal t i=>.mix (Fin.last 10) t i
  | .middle s p o i=>.mix s.castSucc (domain p o) i
  | .localTree r t p j=>.localTree r.number t ⟨p.val,by omega⟩ ⟨j.val%4,Nat.mod_lt _ (by decide)⟩
  | .outer p i j=>.outer (BitVec.ofNat 64 p.val) i j

theorem Physical.ident_site (g : Physical) : g.ident.site=g.frame.site := by cases g <;> rfl

theorem GateID.site_injective : Function.Injective GateID.site := by
  intro a b eq
  cases a with
  | step r t i j k=>
    cases b with
    | step z u v l h=>
      simp only [site,Site.step.injEq] at eq
      obtain ⟨num,rfl,rfl,dig,rfl⟩:=eq
      obtain rfl:=RowRef.number_inj num
      have bb : j.val=l.val:=by simpa [Nat.mod_eq_of_lt (shape_bounds r j).1,Nat.mod_eq_of_lt (shape_bounds r l).1] using congrArg (fun n : Fin 5=>n.val) dig
      rw [show j=l from Fin.ext bb]
    | terminal | middle | localTree | outer=>cases eq
  | terminal t i=>
    cases b with
    | terminal u v=>simp only [site,Site.mix.injEq,true_and] at eq;obtain ⟨rfl,rfl⟩:=eq;rfl
    | middle s p o v=>
      have impossible : (Fin.last 10).val=s.val := congrArg (fun x : Rounds=>x.val) (Site.mix.inj eq).1
      change 10=s.val at impossible;omega
    | step | localTree | outer=>cases eq
  | middle s p o i=>
    cases b with
    | terminal u v=>
      have impossible : s.val=(Fin.last 10).val := congrArg (fun x : Rounds=>x.val) (Site.mix.inj eq).1
      change s.val=10 at impossible;omega
    | middle z q y v=>
      simp only [site,Site.mix.injEq] at eq
      obtain ⟨sn,dom,rfl⟩:=eq
      obtain rfl:=Fin.castSucc_injective _ sn
      obtain ⟨rfl,rfl⟩:=(domain_eq ..).mp dom
      rfl
    | step | localTree | outer=>cases eq
  | localTree r t p j=>
    cases b with
    | localTree z u i k=>
      simp only [site,Site.localTree.injEq] at eq
      obtain ⟨sn,rfl,ix,jx⟩:=eq
      obtain rfl:=RowRef.number_inj sn
      have hi : p=i:=Fin.ext (congrArg (fun n : Fin 16=>n.val) ix)
      obtain rfl:=hi
      have depth:=row_depth r
      have hb : j=k :=Fin.ext (by simpa only [Nat.mod_eq_of_lt (show j.val<4 by omega),Nat.mod_eq_of_lt (show k.val<4 by omega)] using congrArg (fun n : Fin 4=>n.val) jx)
      rw [hb]
    | step | terminal | middle | outer=>cases eq
  | outer p i j=>
    cases b with
    | outer q v k=>
      simp only [site,Site.outer.injEq] at eq
      obtain ⟨pos,rfl,rfl⟩:=eq;rw [pos_inj p q pos]
    | step | terminal | middle | localTree=>cases eq
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.GateID.site_injective
