import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperTags

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000

/-- Independent coordinates: the keyed start, every advanced chain link, the
compression of all endpoints, and an internal Merkle parent. -/
inductive Site where
  | seed (layer : Fin 4) (tree : Word) (leaf : Fin 4096) (j : Fin 32)
  | link (layer : Fin 4) (tree : Word) (leaf : Fin 4096) (j : Fin 32) (k : Fin 128)
  | leaf (layer : Fin 4) (tree : Word) (index : Fin 4096)
  | branch (layer : Fin 4) (tree : Word) (parent : Fin 4096) (level : Fin 32)
  deriving DecidableEq, Fintype

def decodeSite (q : Query) : Option Site :=
  let f:=extractHeader q
  let t:=extractAddress q
  if l:f.layer<4 then
    if i:f.index<4096 then
      if j:f.digit<32 then
        if k:f.step<128 then
          match f.tag,f.kind with
          | 1,0 => if f.step=0 then some (.seed ⟨_,l⟩ t ⟨_,i⟩ ⟨_,j⟩) else none
          | 0,0 => some (.link ⟨_,l⟩ t ⟨_,i⟩ ⟨_,j⟩ ⟨_,k⟩)
          | 0,1 => if f.step=0 ∧ f.digit=0 then some (.leaf ⟨_,l⟩ t ⟨_,i⟩) else none
          | 0,2 => if f.step=0 then some (.branch ⟨_,l⟩ t ⟨_,i⟩ ⟨_,j⟩) else none
          | _,_ => none
        else none
      else none
    else none
  else none

theorem seed_site (key : Node) (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) :
    decodeSite (Frames.seedRequest key 0 l i j t) = some (.seed l t i j) := by
  have f:=fields_seed key 0 l i j t (by decide) (by omega) i.isLt j.isLt
  have a : extractAddress (Frames.seedRequest key 0 l i j t)=t := address_block ..
  simp [decodeSite,f,a]

theorem step_site (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) (x : Node129) :
    decodeSite (Frames.stepRequest 0 l i j k t x) = some (.link l t i j k) := by
  have f:=fields_step 0 l i j k t x (by decide) (by omega) i.isLt j.isLt k.isLt
  have a : extractAddress (Frames.stepRequest 0 l i j k t x)=t := address_block ..
  simp [decodeSite,f,a]

theorem leaf_site {n : Nat} (l : Fin 4) (t : Word) (i : Fin 4096) (tips : Fin n → Node129) :
    decodeSite (Frames.leafRequest l i t tips) = some (.leaf l t i) := by
  have f:=fields_leaf l i t tips (by omega) i.isLt
  simp [decodeSite,f,(leaf_words l i t tips).2]

theorem branch_site (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (x y : Node129) :
    decodeSite (Frames.pairRequest 2 l i j t x y) = some (.branch l t i j) := by
  have f:=fields_pair 2 l i j t x y (by decide) (by omega) i.isLt j.isLt
  have a : extractAddress (Frames.pairRequest 2 l i j t x y)=t := address_block ..
  simp [decodeSite,f,a]

theorem forest_seed (key : Node) (layer index digit : Nat) (t : Word)
    (l : layer<16) (i : index<4096) (d : digit<32) :
    decodeSite (Frames.seedRequest key 1 layer index digit t)=none := by
  have f:=fields_seed key 1 layer index digit t (by decide) l i d
  simp [decodeSite,f]

theorem forest_step (kind layer index digit step : Nat) (t : Word) (x : Node129)
    (k : kind=3 ∨ kind=4) (l : layer<16) (i : index<4096) (d : digit<32) (s : step<128) :
    decodeSite (Frames.stepRequest kind layer index digit step t x)=none := by
  have hk : kind<16 := by omega
  have f := fields_step kind layer index digit step t x hk l i d s
  simp only [decodeSite,f]
  rcases k with rfl|rfl <;> simp [i,d,s]

theorem forest_pair (kind layer index digit : Nat) (t : Word) (x y : Node129)
    (k : kind=4 ∨ kind=5 ∨ kind=6) (l : layer<16) (i : index<4096) (d : digit<32) :
    decodeSite (Frames.pairRequest kind layer index digit t x y)=none := by
  have hk : kind<16 := by omega
  have f := fields_pair kind layer index digit t x y hk l i d
  simp only [decodeSite,f]
  rcases k with rfl|rfl|rfl <;> simp [i,d]

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.step_site
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.forest_pair
