import ShrincsGolfCandidate.Caps2833.Signer.ForestRootDomain
import ShrincsGolfCandidate.Caps2833.Forest.Root
import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.Logical.Path

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Domain
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false

theorem root_congr {a b : Hash} (hb : Agree a b) (sk : SecretKey) (p : Position) :
    rootAt a sk p=rootAt b sk p :=
  root_terms_congr hb sk (canonical p)

#print axioms root_congr
end ShrincsGolfCandidate.Caps2833.Forest.Domain
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec
open Logical
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Each tree's packet calls occupy consecutive PRF indices. The top has
five 512-node packets, a 44-node packet, seven 512-node packets, and a 296-node packet. -/
def height (r : Bool) (l : Nat) := if l=3 then 9 else (params r l).height
def leafCount (r : Bool) (l : Nat) := if l=3 then 318 else 2^(height r l)
def tapeLength (r : Bool) (l : Nat) :=
  if l=3 then 3270 else 258*(leafCount r l*(params r l).len/512)

def startsFrom (tape : List Dig) : StartFn := fun r l _ lf c =>
  let p:=startLocation r l lf c
  PacketModel.node p.size (fun j => (tape[p.first+j]?).getD 0) p.slot

structure ChainResult where
  last : Nat
  path : List Nat
 deriving Inhabited

def chainProgram (l tree lf c : Nat) : Nat → Nat → Nat → OracleComp HashSpec ChainResult
 | 0, _, x => pure ⟨x,[x]⟩
 | n+1, j, x => do
    let a ← ask (chainQuery l lf tree c j x)
    let rest ← chainProgram l tree lf c n (j+1) (project 113 a)
    pure ⟨rest.last,x::rest.path⟩

structure LeafResult where
  raw : Dig
  paths : List (List Nat)
 deriving Inhabited

def leafProgram (seeds : StartFn) (r : Bool) (l tree lf : Nat) : OracleComp HashSpec LeafResult := do
  let cls:=leafRoute r l lf
  let p:=params cls l
  let cs ← batch (fun c => chainProgram l tree lf c (p.cap c) 0 (seeds cls l tree lf c)) p.len 0
  let raw ← ask (leafQuery l lf tree (cs.map ChainResult.last))
  pure ⟨raw,cs.map ChainResult.path⟩

/-- level zero is the physically deepest leaf row. At level one of the
mixed top tree, the 62 newly merged values precede 194 precomputed leaves. -/
def rowWidth (r : Bool) (l d : Nat) : Nat :=
  if l=3 ∧ d=1 then 62 else 2^(height r l-d)

abbrev Rows := Nat → Nat → Dig

def storeRow (rows : Rows) (d : Nat) (values : Nat → Dig) : Rows :=
  fun j => if j=d then values else rows j

def rowsProgram (r : Bool) (l tree : Nat) (leaves : List LeafResult) : Nat → OracleComp HashSpec Rows
 | 0 => pure (fun _ i => ((leaves[i]?).getD default).raw)
 | d+1 => do
    let prev ← rowsProgram r l tree leaves d
    let vals ← batch (fun i => ask (mergeQuery l (d+1) i tree
      (project 112 (prev d (2*i))) (project 112 (prev d (2*i+1)))))
      (rowWidth r l (d+1)) 0
    let value : Nat → Dig := fun i =>
      if (l = 3 ∧ d = 0 ∧ 62 ≤ i) then ((leaves[i+62]?).getD default).raw
      else (vals[i]?).getD 0
    pure (storeRow prev (d+1) value)

structure TreeResult where
  root : Dig
  auth : List Nat
  paths : List (List Nat)
 deriving Inhabited

def treeProgram (sk : SecretKey) (r : Bool) (l tree : Nat) (selected : Option Nat) :
    OracleComp HashSpec TreeResult := do
  let tape ← batch (fun i => ask (privateQuery sk 45 l tree i)) (tapeLength r l) 0
  let leaves ← batch (leafProgram (startsFrom tape) r l tree) (leafCount r l) 0
  let h:=height r l
  let rows ← rowsProgram r l tree leaves h
  let root:=rows h 0
  match selected with
  | none => pure ⟨root,[],[]⟩
  | some lf =>
    let short := l=3 ∧ 124≤lf
    let d:=if short then 1 else 0
    let idx:=if short then lf-62 else lf
    pure ⟨root,siblings rows (h-d) d idx,((leaves[lf]?).getD default).paths⟩

theorem top_schedule : tapeLength false 3 = 3270 ∧ leafCount false 3 = 318 ∧
  ((List.range 9).map (fun d => rowWidth false 3 (d+1))).sum=317 := by decide +kernel

#print axioms top_schedule
end ShrincsGolfCandidate.Caps2833.Signer
end
end
