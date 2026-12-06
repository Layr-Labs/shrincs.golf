import ShrincsGolfCandidate.Caps2833.Semantics.Fiber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option Elab.async false

section

namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 80000

def planeView (D f L R g K E : Nat) (size : D^f = (K*R^g+E)*(L^g)) :
    (Fin f → Fin D) ≃ Full L R g K E :=
  ((finFunctionFinEquiv.trans (finCongr size)).trans (@finProdFinEquiv (K*R^g+E) (L^g)).symm).trans
    (Equiv.prodComm _ _)

def seqNat {D f : Nat} (d : Fin f → Fin D) : Nat := (finFunctionFinEquiv d).val

theorem seq_order {D f : Nat} (d : Fin f → Fin D) : seqNat d = ∑ i, (d i).val * D^i.val := rfl

theorem plane_values (D f L R g K E : Nat) (s : D^f=(K*R^g+E)*(L^g)) (d : Fin f → Fin D) :
    (planeView D f L R g K E s d).1.val = seqNat d % L^g ∧
    (planeView D f L R g K E s d).2.val = seqNat d / L^g := ⟨rfl,rfl⟩

theorem equiv_point {α : Type} [Fintype α] {L R g K E : Nat} (hL : 0 < L) (hR : 0 < R) (hK : 0 < K)
    (view : α ≃ Full L R g K E) (zero t : Targets L R g) :
    (Fintype.card {ds : α // draw zero (view ds) = t} : ℚ) / (Fintype.card α : ℚ) =
    fallbackMass zero ((E:ℚ)/(K*R^g+E:ℕ)) t := by
  let e : {ds : α // draw zero (view ds)=t} ≃ {s : Full L R g K E // draw zero s=t} :=
    view.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr e,Fintype.card_congr view]
  exact point_law hL hR hK zero t

abbrev DigestTape := Fin 258 → Fin (2^256)
abbrev Planes := Full (2^119) 638 512 copies remainder

theorem tape_size : (2^256)^258 = (copies*span + remainder) * (2^119)^512 := by decide +kernel

def rawTape : DigestTape ≃ Planes := planeView (2^256) 258 (2^119) 638 512 copies remainder tape_size

theorem ordered (d : DigestTape) : seqNat d = ∑ i, (d i).val * (2^256)^i.val := seq_order d

theorem planes (d : DigestTape) :
    (rawTape d).1.val = seqNat d % (2^119)^512 ∧ (rawTape d).2.val = seqNat d / (2^119)^512 :=
  plane_values _ _ _ _ _ _ _ tape_size d

theorem sha_point_law (zero t : Targets (2^119) 638 512) :
    (Fintype.card {ds : DigestTape // draw zero (rawTape ds) = t} : ℚ) / (Fintype.card DigestTape : ℚ) =
    fallbackMass zero ((remainder:ℚ)/(copies*span+remainder:ℕ)) t :=
  equiv_point (by decide) (by decide) (by decide +kernel) rawTape zero t

#print axioms ordered
#print axioms planes
#print axioms sha_point_law
end F5Caps2837.PrivateGroup
end

section
namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators Classical

/-- Separate one distinguished address from every other coordinate. -/
def splitAt {I A : Type} [DecidableEq I] (i : I) (P : A → Prop) :
    {w : I → A // P (w i)} ≃ {a : A // P a} × ({j : I // j ≠ i} → A) where
  toFun w := (⟨w.val i,w.property⟩,fun j => w.val j.val)
  invFun v := ⟨fun j => if h : j=i then v.1.val else v.2 ⟨j,h⟩,by simp [v.1.property]⟩
  left_inv w := by apply Subtype.ext;funext j;by_cases h : j=i <;> simp [h]
  right_inv v := by
    rcases v with ⟨⟨a,ha⟩,t⟩
    apply Prod.ext
    · apply Subtype.ext; simp
    · funext j; simp [j.property]

theorem exact_single {L R g K E : Nat} :
  Fintype.card {w : World L R g K E // ¬observed w.1} * (K*R^g+E) =
    Fintype.card (World L R g K E)*E := by
  rw [single_exception]
  simp [World,Full,Targets,Fintype.card_prod]
  ring

/-- A uniformly sampled full table has the exact physical exception rate at any fixed address. -/
theorem marginal_cross {I : Type} [Fintype I] [DecidableEq I] {L R g K E : Nat} (i : I) :
  Fintype.card {w : I → World L R g K E // ¬observed (w i).1} * (K*R^g+E) =
    Fintype.card (I → World L R g K E) * E := by
  classical
  have h := Fintype.card_congr (splitAt i (fun x : World L R g K E => ¬observed x.1))
  have b := Fintype.card_congr (splitAt i (fun _ : World L R g K E => True))
  simp only [Fintype.card_prod] at h b
  simp at b
  rw [h]
  rw [← Nat.mul_right_comm,exact_single, Nat.mul_right_comm]
  apply congrArg (fun x => x * E)
  simpa using b.symm

#print axioms marginal_cross
end F5Caps2837.PrivateGroup
end

section
namespace F5Caps2833.PacketGame
open F5Caps2833.PacketLaw F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators Classical
abbrev Cell (s : Shape) := World L r (group s) (K s) (E s)
abbrev Data (s : Shape) := Full L r (group s) (K s) (E s)
abbrev Label (s : Shape) := Targets L r (group s)

private def swapTable {I : Type} (σ : I → Shape) :
    ((i:I) → Cell (σ i)) ≃ ((i:I) → Cell (σ i)) :=
  Equiv.piCongrRight (fun _=>coupling)

/-- The three physical group sizes can occur in the same oracle. The entire vector of
assigned start labels is jointly uniform, with padding and any unrelated outside queries
available separately to the observer. -/
def jointFiber {I : Type} (σ : I → Shape) (t : (i:I) → Label (σ i)) :
   {w : (i:I) → Cell (σ i) // (fun i=>assigned (w i))=t} ≃ ((i:I) → Data (σ i)) where
  toFun w i := (coupling (w.val i)).1
  invFun u := ⟨fun i=>coupling (u i,t i),funext (fun i=>congrArg Prod.snd (swap_twice (u i,t i)))⟩
  left_inv w := by
    apply Subtype.ext;funext i
    change coupling ((coupling (w.val i)).1,t i)=w.val i
    rw [←congrFun w.property i];exact swap_twice (w.val i)
  right_inv u := funext (fun i=>congrArg Prod.fst (swap_twice (u i,t i)))

theorem all_coordinates {I : Type} [Fintype I] [DecidableEq I] (σ : I → Shape)
    (t : (i:I) → Label (σ i)) :
    Fintype.card {w : (i:I) → Cell (σ i) // (fun i=>assigned (w i))=t} =
      Fintype.card ((i:I) → Data (σ i)) := Fintype.card_congr (jointFiber σ t)

/-- Weighted finite coupling. An observer may receive the complete common raw table,
all packet padding, and any outside oracle state in Ω. Individual address error charges
can differ, and repeated accesses consult the same component. -/
theorem arbitrary_observer {I Ω : Type} [Fintype I] [Fintype Ω] (σ : I → Shape)
    (wt : Ω → ℚ) (hw : ∀ o,0≤wt o) (tab : Ω → (i:I) → Cell (σ i)) (zero : (i:I) → Label (σ i))
    (test : Ω → ((i:I) → Data (σ i)) → ((i:I) → Label (σ i)) → Bool)
    (fee : I → ℚ) (one : ∀ i, ∑ o, (if observed (tab o i).1 then 0 else wt o) ≤ fee i) :
    (∑ o, if test o (fun i=>(tab o i).1) (fun i=>draw (zero i) (tab o i).1) then wt o else 0) ≤
    (∑ o, if test o (fun i=>(tab o i).1) (fun i=>assigned (tab o i)) then wt o else 0) + ∑ i,fee i := by
  classical
  let e (o : Ω) (i : I) := if observed (tab o i).1 then (0:ℚ) else wt o
  have pos (o i) : 0 ≤ e o i := by dsimp [e];split <;> simp [hw]
  have total : (∑ o, ∑ i,e o i) ≤ ∑ i,fee i := by
    rw [Finset.sum_comm];exact Finset.sum_le_sum (fun i _=>one i)
  apply le_trans _ (add_le_add_right total _)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro o _
  by_cases all : ∀ i, observed (tab o i).1
  · have eq : (fun i=>draw (zero i) (tab o i).1)=(fun i=>assigned (tab o i)) :=
      funext (fun i=>real_ideal (zero i) (tab o i) (all i))
    rw [eq];exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>pos o i)
  · obtain ⟨i,hi⟩:=Classical.not_forall.mp all
    have hh:=Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset I))=>pos o j) (Finset.mem_univ i)
    simp only [e,hi,if_false] at hh
    split <;> split <;> linarith [hw o]

#print axioms all_coordinates
#print axioms arbitrary_observer
end F5Caps2833.PacketGame
end
