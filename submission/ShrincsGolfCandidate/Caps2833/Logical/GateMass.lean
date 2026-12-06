import ShrincsGolfCandidate.Caps2833.Forest.Decode
import Mathlib.Tactic
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Semantics.Address

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.GateMass
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

abbrev Dig := BitVec 256
def gate (r : Bool) : Nat := if r then 1484 else 2367
def span (r : Bool) : Nat := if r then 104152956928 else 33285996544
def offset (r : Bool) : Nat := if r then 33285996544 else 0

def routeClass (v : Dig) : Option Bool :=
 let x:=v.toNat%2^37
 let r:=decide (33285996544≤x)
 let k:=v.toNat/2^37%2^27
 if k<gate r then some r else none

theorem word0 (v : Dig) : Forest.word64 v 0 = v.toNat %2^64 := by
  simp [Forest.word64]

theorem actual_class (v : Dig) : (Forest.decode v).map Forest.Decoded.route = routeClass v := by
  let a:=Forest.word64 v 0
  let r:=decide (33285996544≤a%137438953472)
  have read : (Forest.decode v).map Forest.Decoded.route =
      (if Forest.gateSize r≤a/137438953472 then none else some r) := by
    by_cases h : Forest.gateSize r≤a/137438953472
    · rw [if_pos h]
      dsimp only [r,a] at h
      simp only [Forest.decode,Id.run,Pure.pure,if_pos h,Option.map_none]
    · rw [if_neg h]
      dsimp only [r,a] at h
      simp only [Forest.decode,Id.run,Pure.pure,if_neg h,Option.map_some]
      rfl
  rw [read]
  have low : a %137438953472=v.toNat%2^37 := by dsimp [a];rw [word0];omega
  have high : a /137438953472=v.toNat/2^37%2^27 := by dsimp [a];rw [word0];omega
  let k := fun (x y : Nat)=> let bit:=decide (33285996544≤x); if y<gate bit then some bit else none
  have same : k (a%137438953472) (a/137438953472)=routeClass v := congrArg₂ k low high
  rw [←same]
  change (if gate r≤a/137438953472 then none else some r)=(if a/137438953472<gate r then some r else none)
  by_cases cut:gate r≤a/137438953472
  · rw [if_pos cut,if_neg (not_lt.mpr cut)]
  · rw [if_neg cut,if_pos (lt_of_not_ge cut)]

abbrev Accepted (r : Bool) := {v : Dig // routeClass v=some r}
abbrev Code (r : Bool) := Fin (2^192) × Fin (gate r) × Fin (span r)

def encode (r : Bool) (x : Code r) : Dig :=
  BitVec.ofNat 256 (offset r + x.2.2.val + 2^37*x.2.1.val + 2^64*x.1.val)

theorem encoded_bounds (r : Bool) (x : Code r) :
  (encode r x).toNat = offset r + x.2.2.val + 2^37*x.2.1.val + 2^64*x.1.val := by
  have a:=x.1.isLt;have b:=x.2.1.isLt;have c:=x.2.2.isLt
  unfold encode;apply Nat.mod_eq_of_lt
  cases r <;> simp [offset,gate,span] at * <;> omega

theorem accepted_iff (r : Bool) (v : Dig) : routeClass v=some r ↔
    offset r≤v.toNat%2^37 ∧ v.toNat%2^37<offset r+span r ∧ v.toNat/2^37%2^27<gate r := by
  have hx:=Nat.mod_lt v.toNat (by decide : 0<2^37)
  cases r <;> simp only [routeClass,offset,span,gate,Bool.false_eq_true,if_false,if_true]
  all_goals split_ifs <;> simp_all <;> omega

def sourceEquiv (r : Bool) : Accepted r ≃ Code r where
 toFun v:=
   let b:=(accepted_iff r v.val).mp v.property
   (⟨v.val.toNat/2^64,by have := v.val.isLt;omega⟩,
    ⟨v.val.toNat/2^37%2^27,b.2.2⟩,⟨v.val.toNat%2^37-offset r,by omega⟩)
 invFun x:=⟨encode r x,by
   rw [accepted_iff,encoded_bounds]
   have b:=x.2.1.isLt;have c:=x.2.2.isLt
   cases r <;> simp [offset,span,gate] at * <;> omega⟩
 left_inv v:=by
   apply Subtype.ext;apply BitVec.eq_of_toNat_eq
   rw [encoded_bounds]
   have b:=(accepted_iff r v.val).mp v.property
   dsimp only
   omega
 right_inv x:=by
   apply Prod.ext
   · apply Fin.ext;dsimp only;rw [encoded_bounds]
     have a:=x.2.1.isLt;have b:=x.2.2.isLt;cases r <;> simp [offset,span,gate] at * <;> omega
   · apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [encoded_bounds]
     all_goals have a:=x.2.1.isLt;have b:=x.2.2.isLt;cases r <;> simp [offset,span,gate] at * <;> omega

theorem raw_count (r : Bool) : Fintype.card (Accepted r)=2^192*(gate r*span r) := by
  rw [Fintype.card_congr (sourceEquiv r)];simp [Code]

theorem rates : Fintype.card (Accepted false)=2^222*73377 ∧ Fintype.card (Accepted true)=2^222*143948 := by
  rw [raw_count,raw_count];decide +kernel

#print axioms actual_class
#print axioms rates
end ShrincsGolfCandidate.Caps2833.Logical.GateMass
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Position := Address.Position
def route (p : Position) : Bool := decide (124 ≤ p.1.val)

structure Layer where
  len : Nat
  maxCap : Nat
  large : Nat
  weight : Nat
  height : Nat
  words : Nat
  divisor : Nat
  block : Nat
 deriving Repr, DecidableEq

def params (short : Bool) (l : Nat) : Layer :=
 if short then match l with
 | 0 => ⟨23,36,7,454,10,3814411267210776329190458860606108,49111,34042⟩
 | 1 => ⟨22,42,17,515,10,3353904537035030488315156156277422,55855,38716⟩
 | 2 => ⟨21,53,11,653,9,4064421039921872526461796897406893,46090,31948⟩
 | _ => ⟨20,65,20,780,8,3646688659466712044662154897644370,51370,35608⟩
 else match l with
 | 0 | 1 => ⟨22,42,14,506,10,3504347682330904390901184007561194,53457,37054⟩
 | 2 => ⟨21,53,2,636,9,4324107740631707942401869142561158,43322,30030⟩
 | _ => ⟨21,53,16,653,9,4708368718770033967667469472429254,39787,27579⟩

def Layer.caps (s : Layer) := List.replicate s.large s.maxCap ++ List.replicate (s.len-s.large) (s.maxCap-1)
def Layer.cap (s : Layer) (c : Nat) := if c<s.large then s.maxCap else s.maxCap-1

def treeId (p : Position) (l : Fin 4) := (Address.physical p l).1
def leafId (p : Position) (l : Fin 4) := (Address.physical p l).2
/-- The selected leaf's top-tree ordinal and its heap index differ on the short branch. -/
def pathIndex (p : Position) (l : Fin 4) :=
  if l.val=3 ∧ route p then p.1.val-62 else leafId p l

def firstLevel (p : Position) (l : Fin 4) : Nat := if l.val=3 ∧ route p then 1 else 0

theorem layerFacts (r : Bool) (l : Fin 4) : let z:=params r l.val
    0<z.divisor ∧ 0<z.words ∧ 0<z.block ∧ 0<z.height ∧ z.large≤z.len ∧ z.caps.length=z.len ∧
    z.words*z.divisor < MerkleSize ∧ z.block *183 < 2^40 := by
  cases r <;> fin_cases l <;> decide +kernel

theorem pathIndex_lt (p : Position) (l : Fin 4) : pathIndex p l < 2^(params (route p) l.val).height := by
  have t:=p.1.isLt
  by_cases rt : p.1.val<124 <;> fin_cases l <;>
    simp [pathIndex,route,leafId,Address.physical,Address.heightSize,params,show (124≤p.1.val) ↔ ¬p.1.val<124 by omega,rt] <;> omega

structure Opening where
  counter : Nat
  quotient : Nat
  chains : List Nat
  outer : List Nat
 deriving Repr,DecidableEq

#print axioms layerFacts
#print axioms pathIndex_lt
end ShrincsGolfCandidate.Caps2833.Logical
end
