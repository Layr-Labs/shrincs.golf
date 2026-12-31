import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.GetD
set_option debug.skipKernelTC true
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable
noncomputable def ind (p : Prop) : ℤ := @ite _ p (Classical.propDecidable p) 1 0
theorem ind_t {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
variable {X V J Z : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq J] [Fintype Z] [DecidableEq Z]
noncomputable def FG (D : J → Finset X) (w : X → ℤ) (U : Finset J) (b : ℕ) : ℤ :=
  ∑ r : Fin b → X, ind (∀ j ∈ U, ¬ ∀ x ∈ D j, ∃ i, r i = x) * ∏ i, w (r i)
noncomputable def nn (h : J → X → V → Prop) (U : Finset J) (x : X) : ℤ := ∑ v, ind (∀ j ∈ U, ¬ h j x v)
end
end P512G
namespace P512G
set_option linter.unusedSectionVars false
open Finset Polynomial
noncomputable def ev (b : ℕ) : ℤ[X] →ₗ[ℤ] ℤ := Polynomial.lsum fun β => (LinearMap.mulRight ℤ ((β : ℤ) ^ b))
section
attribute [local instance 10] Classical.propDecidable
variable {L J : Type} [Fintype L] [DecidableEq L] [DecidableEq J]
noncomputable def aP (w : L → ℕ) (S : Finset L) : ℤ[X] := ∏ x ∈ S, X ^ w x
noncomputable def uP (w : L → ℕ) (S : Finset L) : ℤ[X] := ∏ x ∈ S, (X ^ w x - 1)
end
end P512G
namespace P512G
set_option linter.unusedSectionVars false
open Finset Polynomial
abbrev Lf := Fin 16
def lv (l x : Lf) : ℕ := if l.val = x.val then 4 else if l.val / 2 = x.val / 2 then 3 else if l.val / 4 = x.val / 4 then 2 else if l.val / 8 = x.val / 8 then 1 else 0
def Dk (l : Lf) (k : ℕ) : Finset Lf := univ.filter fun x => lv l x = k
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] (dg : V → ℕ → ℕ) (c : ℕ → ℕ)
def hv (z : ℕ → ℕ) (k p : ℕ) (v : V) : Prop := k ≤ p ∧ (p = k ∨ z k ≤ dg v k)
noncomputable def NN (t : ℕ → ℕ) : ℤ := ∑ v, ind (∀ k < 4, dg v k < t k)
def thr (U : Finset ℕ) (z : ℕ → ℕ) (k : ℕ) : ℕ := if k ∈ U then z k else c k + 1
def cut (t : ℕ → ℕ) (p k : ℕ) : ℕ := if k < p then t k else c k + 1
noncomputable def nv (t : ℕ → ℕ) (p : ℕ) : ℤ := if p < 4 ∧ t p ≤ c p then 0 else NN dg (cut c t p)
variable {dg c}
def Aut (σ : Equiv.Perm Lf) : Prop := ∀ x y, lv (σ x) (σ y) = lv x y
variable {Z : Type}
def cov (dg : V → ℕ → ℕ) (M : Finset Z) (z : ℕ → ℕ) (l : Lf) (r : Z → Lf) (v : M → V) : Prop :=
  ∀ k ∈ range 4, (∃ i : M, hv dg z k (lv l (r i)) (v i)) ∨ ∀ x ∈ Dk l k, ∃ i, r i = x
end
end P512G
namespace P512G
set_option linter.unusedSectionVars false
open Finset Polynomial
abbrev Jb := ℕ ⊕ ℕ
def DD (e : Lf) : Jb → Finset Lf := Sum.elim (Dk 0) (Dk e)
def Part (e : Lf) (I : Finset Jb) : Prop := ∀ x, (I.filter fun j => x ∈ DD e j).card = 1
instance (e : Lf) (I : Finset Jb) : Decidable (Part e I) := inferInstanceAs (Decidable (∀ x, _))
def Pc (d : ℕ) (L M : Bool) : Finset Jb :=
  (range d ∪ (if L then ∅ else Ioc d 4) ∪ if M then {d} else ∅).disjSum ((if M then ∅ else Ioc d 4) ∪ if L then {d} else ∅)
section
attribute [local instance 10] Classical.propDecidable
variable (w : Lf → ℕ) (e : Lf) (d : ℕ)
noncomputable def shP (A : Finset ℕ) : ℤ[X] := ∏ k ∈ range d, if k ∈ A then aP w (Dk 0 k) - uP w (Dk 0 k) else aP w (Dk 0 k)
noncomputable def sdP (l : Lf) (A : Finset ℕ) : ℤ[X] := (∏ k ∈ Ioo d 4, if k ∈ A then aP w (Dk l k) - uP w (Dk l k) else aP w (Dk l k)) * aP w (Dk l 4)
noncomputable def sxP (l : Lf) : ℤ[X] := ∏ k ∈ Ioo d 4, uP w (Dk l k)
noncomputable def swP (l : Lf) (S : Finset Lf) (A : Finset ℕ) : ℤ[X] := if A = ∅ then aP w S - uP w S else sdP w d l A
end
end P512G
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable (w : Lf → ℕ) {e : Lf}
end
end P512G
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {c : ℕ → ℕ}
def mxd (dg : V → ℕ → ℕ) (w y : V) (k : ℕ) : ℕ := max (dg w k) (dg y k)
def tt (c : ℕ → ℕ) (d : ℕ) (τ : ℕ → ℕ) (K : Finset ℕ) (z : ℕ → ℕ) (k : ℕ) : ℕ := if k < d then τ k else thr c K z k
noncomputable def CC (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (d : ℕ) (S : ℕ → ℤ) (t : ℕ → ℕ) : ℤ := ∑ k ∈ range d, nv dg c t k * S k
noncomputable def PH (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (d : ℕ) (S : ℕ → ℤ) (t : ℕ → ℕ) : ℤ := ∑ k ∈ Ioc d 4, nv dg c t k * S k
def SW (w : Lf → ℤ) (l : Lf) (k : ℕ) : ℤ := ∑ x ∈ Dk l k, w x
def h2 (dg : V → ℕ → ℕ) (d : ℕ) (e : Lf) (w y : V) : Jb → Lf → V → Prop :=
  Sum.elim (fun k x v => hv dg (fun k => if k < d then mxd dg w y k else dg w k) k (lv 0 x) v) fun k x v => hv dg (dg y) k (lv e x) v
end
end P512G
namespace P512G
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {c : ℕ → ℕ}
noncomputable def cn2 {Z : Type} [DecidableEq Z] (dg : V → ℕ → ℕ) (M : Finset Z) (l m : Lf) (r : Z → Lf) : ℤ := ∑ v : M → V, ∑ w, ∑ y, ind (cov dg M (dg w) l r v) * ind (cov dg M (dg y) m r v)
noncomputable def O0 (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (e : Lf) (wt : Lf → ℤ) (As A B : Finset ℕ) (a : ℕ) : ℤ := ∑ w, ∑ y, (CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) +
  (PH dg c (lv 0 e) (SW wt 0) (tt c (lv 0 e) (thr c As (mxd dg w y)) A (dg w)) + PH dg c (lv 0 e) (SW wt e) (tt c (lv 0 e) (thr c As (mxd dg w y)) B (dg y)))) ^ a
noncomputable def O1 (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (e l : Lf) (wt : Lf → ℤ) (As A : Finset ℕ) (a : ℕ) : ℤ := ∑ w, ∑ y, (CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) +
  PH dg c (lv 0 e) (SW wt l) (tt c (lv 0 e) (thr c As (mxd dg w y)) (insert (lv 0 e) A) (dg w))) ^ a
noncomputable def O2 (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (e : Lf) (wt : Lf → ℤ) (As : Finset ℕ) (a : ℕ) : ℤ := ∑ w, ∑ y, CC dg c (lv 0 e) (SW wt 0) (thr c As (mxd dg w y)) ^ a
def sb (d : ℕ) (t : Bool) : Finset ℕ := if t then {d} else ∅
end
end P512G
