import ShrincsGolfCandidate.S2795.PathMid
set_option debug.skipKernelTC true
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
open Finset
open P512S (scQ)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 nth mp)
noncomputable def cmp (μ : Mo2) (q t t' t'' h h' h'' : ℕ) (R : List (List (List ℕ))) : ℕ :=
  force (Nat.pow 16 q) fun d => force (Nat.pow 32 q) fun e => cond (Nat.ble μ.p 0)
    (bN (cond (Nat.ble (fin μ.W q 0 7 8 (Nat.sub 50 t) t R) (Nat.mul h d)) (cond (Nat.ble (fin μ.W q 0 15 16 (Nat.sub 50 t') t' R) (Nat.mul h' e)) (Nat.ble (fin μ.W q 1 15 16 (Nat.sub 50 t'') t'' R) (Nat.mul h'' e)) false) false))
    (bN (cond (Nat.ble (fin μ.W q 0 7 8 0 (Nat.sub 51 t) R) (Nat.mul h d)) (cond (Nat.ble (fin μ.W q 0 15 16 0 (Nat.sub 51 t') R) (Nat.mul h' e)) (Nat.ble (fin μ.W q 1 15 16 0 (Nat.sub 51 t'') R) (Nat.mul h'' e)) false) false))
noncomputable def pf (n w : ℕ) (l : List ℕ) : List ℕ := tb n fun i => Nat.add (nth 0 l (Nat.mul 2 i)) (Nat.shiftLeft (nth 0 l (Nat.succ (Nat.mul 2 i))) w)
noncomputable def pb (w : ℕ) (l : List ℕ) : ℕ := force1 (pf 16 w l) fun l => force1 (pf 8 (Nat.mul w 2) l) fun l => force1 (pf 4 (Nat.mul w 4) l) fun l => force1 (pf 2 (Nat.mul w 8) l) fun l => nth 0 (pf 1 (Nat.mul w 16) l) 0
noncomputable def pk3b (q w : ℕ) (l : List (List (List ℕ))) : ℕ := pb (Nat.mul (Nat.mul w (Nat.succ q)) (Nat.succ q)) (mp (fun r => pb (Nat.mul w (Nat.succ q)) (mp (pb w) r)) l)
def Pm (p t z : ℕ) : Prop := if p = 0 then z < t else t ≤ z
def Ld (μ : Mo2) (q t t' t'' h h' h'' : ℕ) : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MB I ls μ.L scQ (μ.p + 1) 12 16 1 (Pm μ.p t) ((h : ℚ) / 2 ^ μ.E) ∧
  MB I ls μ.L scQ (μ.p + 1) 12 32 1 (Pm μ.p t') ((h' : ℚ) / 2 ^ μ.E) ∧ MB I ls μ.L scQ (μ.p + 1) 12 32 2 (Pm μ.p t'') ((h'' : ℚ) / 2 ^ μ.E)
end P512E
