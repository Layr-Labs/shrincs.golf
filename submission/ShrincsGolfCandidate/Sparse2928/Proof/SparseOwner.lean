import ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy

/-! Owner and disclosure semantics for the 180-label routed BGS candidate. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
set_option linter.unusedSectionVars false

abbrev Nibble := Fin 16
abbrev MiddleBranches := Fin 10 → Nibble
abbrev TerminalBranch := Fin 8

structure Owner where
  older : Nibble
  recent : Nibble
  deriving DecidableEq, Fintype

namespace Owner

def initial (a : Fin 4) (b : Nibble) : Owner := ⟨⟨a, by omega⟩, b⟩
def shift (u : Owner) (edge : Nibble) : Owner := ⟨u.recent, edge⟩
def addr (u : Owner) : Nat := u.older.val * 16 + u.recent.val

theorem initial_addr (a : Fin 4) (b : Nibble) : (initial a b).addr = a.val * 16 + b.val := rfl

theorem addr_lt (u : Owner) : u.addr < 256 := by
  have := u.older.isLt; have := u.recent.isLt; simp only [addr]; omega

theorem addr_injective : Function.Injective addr := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  dsimp [addr] at h
  have := b.isLt; have := d.isLt
  congr 1 <;> apply Fin.ext <;> omega

theorem shift_addr (u : Owner) (edge : Nibble) :
    (u.shift edge).addr = (u.addr % 16) * 16 + edge.val := by
  have h := u.recent.isLt
  simp [addr, shift, Nat.mod_eq_of_lt h]

@[simp] theorem shift_eq {u w : Owner} {x y : Nibble} :
    u.shift x = w.shift y ↔ u.recent = w.recent ∧ x=y := by
  simp [shift]

end Owner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sameRecent (prior : ι → Owner) (target : Owner) : Finset ι := Finset.univ.filter fun i => (prior i).recent=target.recent

def sameOwner (prior : ι → Owner) (target : Owner) : Finset ι := Finset.univ.filter fun i => prior i=target

def hitSet (route : ι → Nibble) (edge : Nibble) : Finset ι := Finset.univ.filter fun i => route i=edge

theorem sameOwner_subset (p : ι → Owner) (t : Owner) : sameOwner p t ⊆ sameRecent p t := by
  intro i hi; simp only [sameOwner, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [sameRecent, hi]

@[simp] theorem recent_shift (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    sameRecent (fun i => (p i).shift (r i)) (t.shift e) = hitSet r e := rfl

@[simp] theorem owner_shift (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    sameOwner (fun i => (p i).shift (r i)) (t.shift e) = sameRecent p t ∩ hitSet r e := by
  ext; simp [sameOwner,sameRecent,hitSet]

/-- The three disjoint classes comprise complete current owners, their recent-only
hitSet, and the remaining histories. Every history in this lemma shares the position. -/
theorem hit_partition (M Z X : Finset ι) (hm : M ⊆ Z) :
    (Z ∩ X).card = (M ∩ X).card + ((Z \ M) ∩ X).card ∧
    X.card = (M ∩ X).card + ((Z \ M) ∩ X).card + ((Finset.univ \ Z) ∩ X).card := by
  classical
  have a : Disjoint (M ∩ X) ((Z \ M) ∩ X) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_inter,Finset.mem_sdiff]; tauto
  have b : Disjoint (Z ∩ X) ((Finset.univ \ Z) ∩ X) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_inter,Finset.mem_sdiff]; tauto
  have ab : (M ∩ X) ∪ ((Z \ M) ∩ X) = Z ∩ X := by
    ext i; simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    have : i ∈ M → i ∈ Z := fun h => hm h
    tauto
  have bc : (Z ∩ X) ∪ ((Finset.univ \ Z) ∩ X) = X := by ext; simp; tauto
  have ha := Finset.card_union_of_disjoint a
  have hb := Finset.card_union_of_disjoint b
  rw [ab] at ha; rw [bc,ha] at hb
  exact ⟨ha,hb⟩

/-- Cardinal transition for the *actual* owner shift. v is the number of matching
new branches in previous complete matches, a in recent-only, b in neither. -/
theorem owner_transition (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    let M := sameOwner p t
    let Z := sameRecent p t
    let X := hitSet r e
    let v := (M ∩ X).card
    let a := ((Z \ M) ∩ X).card
    let b := ((Finset.univ \ Z) ∩ X).card
    let p' := fun i => (p i).shift (r i)
    (sameRecent p' (t.shift e)).card = v+a+b ∧ (sameOwner p' (t.shift e)).card = v+a := by
  dsimp only
  rw [recent_shift, owner_shift]
  exact (hit_partition _ _ _ (sameOwner_subset p t)).symm

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.owner_transition
