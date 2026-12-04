import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerInvoice
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerFrames
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

theorem RowRef.number_inj : Function.Injective RowRef.number := by
  intro a b eq;simpa only [RowRef.restore] using congrArg RowRef.fromNumber eq

def Physical.address : Physical→Word
  | .step _ t .. | .terminal t .. | .localTree _ t .. =>t
  | .middle _ pos o .. =>domain pos o
  | .outer pos .. =>BitVec.ofNat 64 pos.val

theorem Physical.read_address (g : Physical) : UpperSecurity.extractAddress g.query=g.address := by
  cases g <;> exact UpperSecurity.address_block ..

theorem pos_inj (p q : Position) (eq : BitVec.ofNat 64 p.val=BitVec.ofNat 64 q.val) : p=q := by
  apply Fin.ext
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show p.val<2^64 by have:=p.isLt;omega),
    Nat.mod_eq_of_lt (show q.val<2^64 by have:=q.isLt;omega)] using congrArg BitVec.toNat eq

private theorem wide_input_inj (x y : Node) (eq : Frames.asWide x=Frames.asWide y) : x=y :=
  Prod.ext (congrArg (fun z:Node129=>z.1) eq) (congrArg (fun z:Node129=>z.2.1) eq)

attribute [local irreducible] Frames.stepRequest Frames.pairRequest domain

theorem Physical.query_injective : Function.Injective Physical.query := by
  intro a b eq
  have header:=a.fields.symm.trans ((congrArg UpperSecurity.extractHeader eq).trans b.fields)
  have address:=a.read_address.symm.trans ((congrArg UpperSecurity.extractAddress eq).trans b.read_address)
  cases a with
  | step r t i j k x=>
    cases b with
    | step r' t' i' j' k' y=>
      change t=t' at address;subst t'
      obtain ⟨hn,hi,hj,hk⟩ : r.number.val=r'.number.val ∧ i.val=i'.val ∧ j.val=j'.val ∧ k.val=k'.val := by simpa [Physical.header] using header
      have rr:=RowRef.number_inj (Fin.ext hn);subst r'
      have ii : i=i':=Fin.ext hi;subst i'
      have jj : j=j':=Fin.ext hj;subst j'
      have kk : k=k':=Fin.ext hk;subst k'
      rw [unary_injective 3 r.number i j k t eq]
    | terminal | middle | localTree | outer =>simp [Physical.header] at header
  | terminal t i x=>
    cases b with
    | terminal t' i' y=>
      change t=t' at address;subst t'
      have ii : i=i':=Fin.ext (by simpa [Physical.header] using header)
      subst i';rw [unary_injective 4 10 i 0 0 t eq]
    | middle s p o i' y z=>
      have e : 10=s.val ∧ i.val=i'.val:=by simpa [Physical.header] using header
      omega
    | step | localTree | outer=>simp [Physical.header] at header
  | middle s p o i x y=>
    cases b with
    | terminal t i' z=>
      have e : s.val=10 ∧ i.val=i'.val:=by simpa [Physical.header] using header
      omega
    | middle s' p' o' i' x' y'=>
      obtain ⟨rfl,rfl⟩:=(domain_eq ..).mp address
      have e : s.val=s'.val ∧ i.val=i'.val:=by simpa [Physical.header] using header
      have ss:s=s':=Fin.ext e.1;subst s'
      have ii:i=i':=Fin.ext e.2;subst i'
      obtain ⟨rfl,rfl⟩:=binary_injective 4 s i 0 (domain p o) _ _ _ _ eq
      rfl
    | step | localTree | outer=>simp [Physical.header] at header
  | localTree r t p j x y=>
    cases b with
    | localTree r' t' p' j' x' y'=>
      change t=t' at address;subst t'
      obtain ⟨hn,hi,hj⟩ : r.number.val=r'.number.val ∧ p.val=p'.val ∧ j.val=j'.val := by simpa [Physical.header] using header
      have rr:=RowRef.number_inj (Fin.ext hn);subst r'
      have pp:p=p':=Fin.ext hi;subst p'
      have jj:j=j':=Fin.ext hj;subst j'
      obtain ⟨rfl,rfl⟩:=binary_injective 5 r.number p j t _ _ _ _ eq
      rfl
    | step | terminal | middle | outer=>simp [Physical.header] at header
  | outer p i j x y=>
    cases b with
    | outer p' i' j' x' y'=>
      have pp:=pos_inj p p' address;subst p'
      have e : i.val=i'.val ∧ j.val=j'.val:=by simpa [Physical.header] using header
      have ii:i=i':=Fin.ext e.1;subst i'
      have jj:j=j':=Fin.ext e.2;subst j'
      obtain ⟨xx,yy⟩:=binary_injective 6 0 i j (BitVec.ofNat 64 p.val) (Frames.asWide x) (Frames.asWide y) (Frames.asWide x') (Frames.asWide y') eq
      rw [wide_input_inj x x' xx,wide_input_inj y y' yy]
    | step | terminal | middle | localTree=>simp [Physical.header] at header

theorem monitor_gate (g : Physical) (valid : g.admissible) : monitorFrame g.query=some g.frame := by
  classical
  have found : ∃a : Physical,a.query=g.query ∧ a.admissible:=⟨g,rfl,valid⟩
  simp only [monitorFrame,dif_pos found]
  exact congrArg (fun a : Physical=>some a.frame) (Physical.query_injective found.choose_spec.1)
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Physical.query_injective
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.monitor_gate
