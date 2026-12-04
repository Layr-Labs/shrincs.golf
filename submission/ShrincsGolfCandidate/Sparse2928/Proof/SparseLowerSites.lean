import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperSites
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests
open UpperSecurity (extractHeader extractAddress address_block fields_seed fields_step fields_pair)
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

/-- The actual lower keyed seeds, exposed chain points, branch-leaf commitments, local
tree merges and six outer Merkle levels. Word addresses retain all 64 physical bits. -/
inductive Site where
  | seed (s : Fin 11) (t : Word) (i : Fin 16)
  | step (s : Fin 11) (t : Word) (i : Fin 16) (j : Fin 5) (k : Fin 12)
  | mix (s : Fin 11) (t : Word) (i : Fin 16)
  | localTree (s : Fin 11) (t : Word) (i : Fin 16) (j : Fin 4)
  | outer (t : Word) (i : Fin 32) (j : Fin 6)
  deriving DecidableEq, Fintype

def siteOf (v : UpperSecurity.Fields) (t : Word) : Option Site := do
  if v.tag=0 ∧ v.kind=6 ∧ v.layer=0 ∧ v.step=0 then
    if i:v.index<32 then
      if j:v.digit<6 then return .outer t ⟨_,i⟩ ⟨_,j⟩
    none
  else
    if s:v.layer<11 then
      if i:v.index<16 then
        match v.tag,v.kind with
        | 1,1 => if v.digit=0 ∧ v.step=0 then some (.seed ⟨_,s⟩ t ⟨_,i⟩) else none
        | 0,3 => if j:v.digit<5 then if k:v.step<12 then some (.step ⟨_,s⟩ t ⟨_,i⟩ ⟨_,j⟩ ⟨_,k⟩) else none else none
        | 0,4 => if v.digit=0 ∧ v.step=0 then some (.mix ⟨_,s⟩ t ⟨_,i⟩) else none
        | 0,5 => if j:v.digit<4 then if v.step=0 then some (.localTree ⟨_,s⟩ t ⟨_,i⟩ ⟨_,j⟩) else none else none
        | _,_=>none
      else none
    else none

def decodeSite (q : Query) := siteOf (extractHeader q) (extractAddress q)

theorem seed_site (key : Node) (s : Fin 11) (t : Word) (i : Fin 16) :
    decodeSite (Frames.seedRequest key 1 s i 0 t)=some (.seed s t i) := by
  have v:=fields_seed key 1 s i 0 t (by decide) (by omega) (by omega) (by decide)
  simp [decodeSite,v,siteOf,(show extractAddress (Frames.seedRequest key 1 s i 0 t)=t from address_block ..)]

theorem link_site (s : Fin 11) (t : Word) (i : Fin 16) (j : Fin 5) (k : Fin 12) (x : Node129) :
    decodeSite (Frames.stepRequest 3 s i j k t x)=some (.step s t i j k) := by
  have v:=fields_step 3 s i j k t x (by decide) (by omega) (by omega) (by omega) (by omega)
  simp [decodeSite,v,siteOf,(show extractAddress (Frames.stepRequest 3 s i j k t x)=t from address_block ..)]

theorem mix_single_site (s : Fin 11) (t : Word) (i : Fin 16) (x : Node129) :
    decodeSite (Frames.stepRequest 4 s i 0 0 t x)=some (.mix s t i) := by
  have v:=fields_step 4 s i 0 0 t x (by decide) (by omega) (by omega) (by decide) (by decide)
  simp [decodeSite,v,siteOf,(show extractAddress (Frames.stepRequest 4 s i 0 0 t x)=t from address_block ..)]

theorem mix_pair_site (s : Fin 11) (t : Word) (i : Fin 16) (x y : Node129) :
    decodeSite (Frames.pairRequest 4 s i 0 t x y)=some (.mix s t i) := by
  have v:=fields_pair 4 s i 0 t x y (by decide) (by omega) (by omega) (by decide)
  simp [decodeSite,v,siteOf,(show extractAddress (Frames.pairRequest 4 s i 0 t x y)=t from address_block ..)]

theorem tree_site (s : Fin 11) (t : Word) (i : Fin 16) (j : Fin 4) (x y : Node129) :
    decodeSite (Frames.pairRequest 5 s i j t x y)=some (.localTree s t i j) := by
  have v:=fields_pair 5 s i j t x y (by decide) (by omega) (by omega) (by omega)
  simp [decodeSite,v,siteOf,(show extractAddress (Frames.pairRequest 5 s i j t x y)=t from address_block ..)]

theorem outer_site (t : Word) (i : Fin 32) (j : Fin 6) (x y : Node129) :
    decodeSite (Frames.pairRequest 6 0 i j t x y)=some (.outer t i j) := by
  have v:=fields_pair 6 0 i j t x y (by decide) (by decide) (by omega) (by omega)
  simp [decodeSite,v,siteOf,(show extractAddress (Frames.pairRequest 6 0 i j t x y)=t from address_block ..)]

theorem full_disjoint (q : Query) (r : Site) (listed : decodeSite q=some r) : UpperSecurity.decodeSite q=none := by
  let f:=extractHeader q
  have lead : (f.tag=1 ∧ f.kind=1) ∨ (f.tag=0 ∧ (f.kind=3 ∨ f.kind=4 ∨ f.kind=5 ∨ f.kind=6)) := by
    change siteOf f _=some r at listed
    unfold siteOf at listed
    split at listed
    next e =>exact Or.inr ⟨e.1,Or.inr (Or.inr (Or.inr e.2.1))⟩
    next =>
      split at listed <;> try contradiction
      split at listed <;> try contradiction
      split at listed <;> simp_all
  rcases lead with ⟨ta,ki⟩|⟨ta,ki|ki|ki|ki⟩ <;>
    simp [UpperSecurity.decodeSite,show (extractHeader q).tag=_ from ta,show (extractHeader q).kind=_ from ki]
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.full_disjoint
