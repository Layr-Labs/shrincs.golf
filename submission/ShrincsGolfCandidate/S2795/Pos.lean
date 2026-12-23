-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Shape
import ShrincsGolfCandidate.S2795.Layers
import Mathlib.Data.BitVec
import Mathlib.Tactic.IntervalCases

namespace ShrincsGolfCandidate.S2795

theorem tree_full : ∀ l < 4, htDeep l % 2 = 0 ∧ htDeep l / 2 + (htN l - htDeep l) = 2 ^ (htHeight l - 1) := by decide

def shallow (l lf : Nat) : Nat := if htDeep l ≤ lf then 1 else 0

def leafIdx (l lf : Nat) : Nat := if htDeep l ≤ lf then htDeep l / 2 + (lf - htDeep l) else lf

structure HTPos where
  lf0 : Fin (htN 0)
  lf1 : Fin (htN 1)
  lf2 : Fin (htN 2)
  lf3 : Fin (htN 3)
  deriving DecidableEq

def htPosEquiv : HTPos ≃ Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × Fin (htN 3) where
  toFun p := (p.lf0, p.lf1, p.lf2, p.lf3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype HTPos := Fintype.ofEquiv _ htPosEquiv.symm
instance : Inhabited HTPos := ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def HTPos.leafAt (p : HTPos) : Nat → Nat | 0 => p.lf0.val | 1 => p.lf1.val | 2 => p.lf2.val | _ => p.lf3.val

def HTPos.nat (p : HTPos) : Nat := p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28

def htLeaf (l pos : Nat) : Nat := pos / 2 ^ htBitOffset l % 2 ^ htHeight l
def htTree (l pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

theorem HTPos.lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 960 ∧ p.lf2.val < 512 ∧ p.lf3.val < 423 :=
  ⟨p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt⟩

theorem HTPos.nat_lt (p : HTPos) : p.nat < 2 ^ 37 := by have := p.lt; unfold HTPos.nat; omega

theorem htLeaf_nat (p : HTPos) : ∀ l < 4, htLeaf l p.nat = p.leafAt l := by
  have := p.lt
  intro l hl
  interval_cases l <;> simp only [htLeaf, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] <;> omega

theorem HTPos.nat_inj {p q : HTPos} (h : p.nat = q.nat) : p = q := by
  have e := fun l hl => (htLeaf_nat p l hl).symm.trans ((congrArg _ h).trans (htLeaf_nat q l hl))
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  cases p; cases q
  simp only [HTPos.leafAt] at e0 e1 e2 e3
  simp only [HTPos.mk.injEq]
  exact ⟨Fin.ext e0, Fin.ext e1, Fin.ext e2, Fin.ext e3⟩

def HTPos.sh (p : HTPos) : Nat := shallow 1 p.lf1.val + shallow 3 p.lf3.val

def HTPos.uLog (p : HTPos) : Nat := 4 + p.sh

def HTPos.U (p : HTPos) : Nat := 2 ^ p.uLog

def lw (l lf : Nat) : Nat := if htDeep l ≤ lf then 6 else 5
def lwTot (l : Nat) : Nat := 5 * htDeep l + 6 * (htN l - htDeep l)
def pickLeaf (l v : Nat) : Nat := if v < 5 * htDeep l then v / 5 else htDeep l + (v - 5 * htDeep l) / 6
theorem lwTot_eq : lwTot 1 = 4864 ∧ lwTot 3 = 2204 := by decide
theorem pickLeaf_lt {l v : Nat} (hv : v < lwTot l) (h : htDeep l < htN l) : pickLeaf l v < htN l := by
  unfold lwTot at hv; unfold pickLeaf; split_ifs <;> omega

def HTPos.slot (p : HTPos) : Nat := lw 1 p.lf1.val * lw 3 p.lf3.val

def wgt (S : Finset HTPos) : Nat := ∑ p ∈ S, p.slot

abbrev Z_POS : Nat := 2 ^ 18 * 4864 * 2204

abbrev LIFETIME : Nat := 2 ^ 40

abbrev EARLY_CAP : Nat := 2 ^ 31 + 2 ^ 20

structure GoodDigest where
  pos : HTPos
  ch : Choice
  deriving DecidableEq

instance : Inhabited GoodDigest := ⟨⟨default, default⟩⟩
def GoodDigest.owner (g : GoodDigest) (r : Nat) : Nat := S2795.owner g.pos.U g.ch r

end ShrincsGolfCandidate.S2795
