import ShrincsGolfCandidate.Caps2833.Logical.Path

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.MerklePath
open Logical
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev Merge := Nat → Nat → Nat → Nat → Dig
structure Input where
 level : Nat
 index : Nat
 left : Nat
 right : Nat
 deriving DecidableEq

def input (d i : Nat) (cur : Dig) (sib : Nat) : Input :=
  if i%2=0 then ⟨d+1,i/2,project 112 cur,sib⟩ else ⟨d+1,i/2,sib,project 112 cur⟩

def answer (f : Merge) (x : Input) := f x.level x.index x.left x.right

theorem cons_step (f : Merge) (s : Nat) (tail : List Nat) (d i : Nat) (cur : Dig) :
    climbWire f (s::tail) d i cur=climbWire f tail (d+1) (i/2) (answer f (input d i cur s)) := by
  by_cases even:i%2=0 <;> simp [climbWire,answer,input,even]

/-- Every pair here consists of the actual verifier frame and the corresponding
canonical frame on the same addressed authentication path. -/
def pairs (f : Merge) : List Nat → List Nat → Nat → Nat → Dig → Dig → List (Input × Input)
 | x::xs,y::ys,d,i,a,b =>
   let left:=input d i a x
   let right:=input d i b y
   (left,right)::pairs f xs ys (d+1) (i/2) (answer f left) (answer f right)
 | _,_,_,_,_,_=>[]

def CollisionFree (f : Merge) (steps : List (Input × Input)) :=
  ∀ x∈steps, project 112 (answer f x.1)=project 112 (answer f x.2) → x.1=x.2

theorem recover (f : Merge) (xs ys : List Nat) (d i : Nat) (a b : Dig)
    (len : xs.length=ys.length) (free : CollisionFree f (pairs f xs ys d i a b))
    (root : project 112 (climbWire f xs d i a)=project 112 (climbWire f ys d i b)) :
    xs=ys ∧ project 112 a=project 112 b := by
  induction xs generalizing ys d i a b with
  | nil =>
    cases ys with
    | nil=>exact ⟨rfl,root⟩
    | cons=>simp at len
  | cons x xs ih =>
    cases ys with
    | nil=>simp at len
    | cons y ys =>
      let u:=input d i a x
      let v:=input d i b y
      obtain ⟨tail,prev⟩:=ih ys (d+1) (i/2) (answer f u) (answer f v) (by simpa using len)
        (fun z hz=>free z (List.mem_cons_of_mem _ hz)) (by simpa only [cons_step,u,v] using root)
      have same : u=v := free (u,v) (List.mem_cons_self ..) prev
      by_cases even:i%2=0
      · simp only [u,v,input,even,if_pos,Input.mk.injEq,true_and] at same
        exact ⟨by rw [same.2,tail],same.1⟩
      · simp only [u,v,input,even,if_false,Input.mk.injEq,true_and] at same
        exact ⟨by rw [same.1,tail],same.2⟩

#print axioms recover
end ShrincsGolfCandidate.Caps2833.Security.MerklePath
