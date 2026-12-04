import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperExposed

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000

def merkleAt (l : Fin 4) (t : Word) (i : Fin 4096) (h : Fin 32) : Site :=
  if h=0 then .leaf l t i else .branch l t i ⟨h.val-1,by omega⟩

def chainAt (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) : Site :=
  if k=0 then .seed l t i j else .link l t i j ⟨k.val-1,by omega⟩

def leftIx (p : Fin 2048) : Fin 4096 := ⟨2*p.val,by omega⟩
def rightIx (p : Fin 2048) : Fin 4096 := ⟨2*p.val+1,by omega⟩

theorem merkle_visible (history : List Issued) (l : Fin 4) (t : Word) (i : Fin 4096) (h : Fin 32) :
    Visible history (merkleAt l t i h) ↔ MerkleVisible history l t h.val i := by
  by_cases eq:h=0
  · subst h;simp [merkleAt,Visible]
  · have a : h.val≠0 := fun z=>eq (Fin.ext z)
    simp only [merkleAt,if_neg eq,Visible]
    rw [show h.val-1+1=h.val by omega]

theorem children_ne (l : Fin 4) (t : Word) (p : Fin 2048) (h : Fin 32) :
    merkleAt l t (leftIx p) h ≠ merkleAt l t (rightIx p) h := by
  by_cases e:h=0 <;> simp [merkleAt,e,leftIx,rightIx]

def siblingLabel (x : Node129) : V3.BlindCore.Label := .inl (x.2.1 ++ x.1)
def fullLabel (x : Node129) : V3.BlindCore.Label := .inr (PublicVerify.flatten x)

def merkleFrame (l : Fin 4) (t : Word) (p : Fin 2048) (h : Fin 32) (a b : Node129) : Frame Site :=
  ⟨.branch l t ⟨p.val,by omega⟩ h,[(merkleAt l t (leftIx p) h,siblingLabel a),
    (merkleAt l t (rightIx p) h,siblingLabel b)]⟩

def chainFrame (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) (x : Node129) : Frame Site :=
  ⟨.link l t i j k,[(chainAt l t i j k,fullLabel x)]⟩

private theorem accept_header (q : Query) (f : Fields) (b : Bool)
    (tag : extractHeader q=f) (value : fieldWide f=b) : wideOutput q=b :=
  (congrArg fieldWide tag).trans value

theorem step_width (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) (x : Node129) :
    wideOutput (Frames.stepRequest 0 l i j k t x)=true := by
  exact accept_header _ _ _ (fields_step 0 l i j k t x (by decide) (by omega) i.isLt j.isLt k.isLt) rfl
theorem branch_width (l : Fin 4) (t : Word) (p : Fin 2048) (h : Fin 32) (a b : Node129) :
    wideOutput (Frames.pairRequest 2 l p h t a b)=false := by
  exact accept_header _ _ _ (fields_pair 2 l p h t a b (by decide) (by omega) (by omega) h.isLt) rfl
theorem leaf_width (l : Fin 4) (t : Word) (i : Fin 4096) (tips : Fin (htL l)→Node129) :
    wideOutput (Frames.leafRequest l i t tips)=false := by
  exact accept_header _ _ _ (fields_leaf l i t tips (by omega) i.isLt) rfl
end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.step_width
