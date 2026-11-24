import ShrincsGolfCandidate.ShrincsSecurityLabelSign
/-! All signatures at a given WOTS position use the same input label. Honest disclosures and forward public evaluations preserve its digit threshold. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelPolicy
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsSecurityLabelSign ShrincsSecurityHashSites
open ShrincsSecurityXmssPayload (Pos)
open ShrincsHypertreePosition (treeBits leafBits tree_val leaf_val)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Honest WOTS messages are the FORS public key at layer zero or the preceding XMSS tree root. -/
def inputLabel (l : Fin 5) (t : BitVec 36) (k : BitVec 9) : Source := if l.val=0 then .inr (.roots t k) else
  .inr (.xmss ⟨l.val-1,by omega⟩ (BitVec.ofNat 36 (t.toNat*512+k.toNat)) 8 0)

def atPos (pos : Pos) := inputLabel pos.layer (treeBits pos) (leafBits pos)

theorem initial (p : Parts) : atPos (LayerPosition.initial ShrincsSha2.validated p) = .inr (.roots (ShrincsSecurityForestPayload.tree p) (ShrincsSecurityForestPayload.keypair p)) := rfl

theorem next (pos : Pos) (h : pos.layer.val+1<5) : atPos (pos.next h) = nextMessage pos := by
  have e : (pos.next h).tree.val*512 + (pos.next h).leaf.val = pos.tree.val := by
    change pos.tree.val/512*512 + pos.tree.val%512 = pos.tree.val; omega
  simp only [atPos,inputLabel,LayerPosition.next_layer_val,Nat.add_one_ne_zero,if_false,tree_val,leaf_val,e]
  rfl

abbrev Table := Source → Node

def digit (g : Table) (l : Fin 5) (t : BitVec 36) (k : BitVec 9) (i : Fin 35) := chainStepsCore ShrincsSha2.primitives.core (g (inputLabel l t k)) i.val

def Allowed (history : List Parts) (g : Table) : Source → Prop
  | .inl (.forest t k x) => ∃ p ∈ history, ∃ i : Fin 10, forestSecret p i = .inl (.forest t k x)
  | .inl (.wots l t k i) => digit g l t k i = 0
  | .inr (.chain l t k i j) => digit g l t k i ≤ j.val+1
  | .inr _ => True

theorem closed (history : List Parts) (g : Table) (v : Site) (parents : ∀ u ∈ inputs v, Allowed history g u) : Allowed history g (.inr v) := by
  cases v with
  | chain l t k i j =>
    by_cases h : j.val=0
    · have e := parents (.inl (.wots l t k i)) (by simp [inputs,h]); change digit g l t k i = 0 at e; change digit g l t k i ≤ _; rw [e]; omega
    · let a : Fin 15 := ⟨j.val-1,by omega⟩
      have e := parents (.inr (.chain l t k i a)) (by simp [inputs,h,a]); change digit g l t k i ≤ j.val-1+1 at e; change digit g l t k i ≤ j.val+1; omega
  | wots | xmss | forest | roots => trivial

theorem forest_secret (history : List Parts) (g : Table) (p : Parts) (hp : p ∈ history) (i : Fin 10) : Allowed history g (forestSecret p i) := ⟨p,hp,i,rfl⟩

theorem forest_sibling (history : List Parts) (g : Table) (p : Parts) (i : Fin 10) (h : Fin 13) : Allowed history g (forestSibling p i h) := trivial

theorem xmss_sibling (history : List Parts) (g : Table) (pos : Pos) (h : Fin 9) : Allowed history g (xmssSibling pos h) := by
  cases h with | mk h bh => cases h <;> trivial

theorem signed (history : List Parts) (g : Table) (pos : Pos) (i : Fin 35) : Allowed history g (signedPrefix pos (g (atPos pos)) i) := by
  simp only [signedPrefix]; split
  · rename_i h; exact h
  · rename_i h; change digit g pos.layer (treeBits pos) (leafBits pos) i ≤ digit g pos.layer (treeBits pos) (leafBits pos) i - 1 + 1
    change digit g pos.layer (treeBits pos) (leafBits pos) i ≠ 0 at h; omega

theorem earlier_hidden (history : List Parts) (g : Table) (pos : Pos) (i : Fin 35) (j : Fin 15)
    (e : digit g pos.layer (treeBits pos) (leafBits pos) i = j.val+1) : ∃ u ∈ inputs (ShrincsSecurityWotsPayload.chainSite pos i j), ¬ Allowed history g u := by
  by_cases hz : j.val=0
  · refine ⟨.inl (.wots pos.layer (treeBits pos) (leafBits pos) i),by simp [ShrincsSecurityWotsPayload.chainSite,inputs,hz],?_⟩
    change digit g pos.layer (treeBits pos) (leafBits pos) i ≠ 0; omega
  · let k : Fin 15 := ⟨j.val-1,by omega⟩
    refine ⟨.inr (.chain pos.layer (treeBits pos) (leafBits pos) i k),by simp [ShrincsSecurityWotsPayload.chainSite,inputs,hz,k],?_⟩
    change ¬ digit g pos.layer (treeBits pos) (leafBits pos) i ≤ j.val-1+1; omega
end ShrincsGolfCandidate.ShrincsSecurityLabelPolicy
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelPolicy.earlier_hidden
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelPolicy.closed
