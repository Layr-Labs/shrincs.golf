import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Semantics.UniformGame

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.Conditioning
open ScanMoment F5Caps2837.PrivateGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The selected SHA addresses can be a tiny finite subset of the entire bounded
hash table. Unselected answers range over an independent arbitrary table. -/
theorem sample {A Q V : Type} [Fintype A] [Fintype Q] [Fintype V] [Nonempty V]
    (e : A ↪ Q) (f : (A→V)→ℚ) : avg (fun h : Q→V=>f (fun i=>h (e i)))=avg f := by
  classical
  let eq:=(splitOracle e (V:=V))
  let value := fun p : (A→V) × ({q : Q // q ∉ Set.range e}→V)=>f p.1
  change avg (fun h=>value (eq h))=_
  rw [avg_equiv eq value]
  change avg (fun p : (A→V)×({q : Q // q ∉ Set.range e}→V)=>f p.1)=_
  rw [avg_product (fun x _=>f x)]
  simp [avg_const]

/-- Addresses, the fixed target and the finite cap may be chosen using the entire
outside history. The sampled table is in a separate domain and its coordinates
are distinct within that search. -/
theorem after {X Q V : Type} [Fintype X] [Fintype Q] [Fintype V] [Nonempty V]
    (A : X→Type) [∀ x,Fintype (A x)] (e : (x:X)→A x ↪ Q)
    (f : (x:X)→(A x→V)→ℚ) :
  avg (fun p : X×(Q→V)=>f p.1 (fun i=>p.2 (e p.1 i)))=
    avg (fun x : X=>avg (f x)) := by
  rw [avg_product (fun x (h : Q→V)=>f x (fun i=>h (e x i)))]
  exact congrArg avg (funext fun x=>sample (e x) (f x))

/-- A function table over tagged domains separates into a product of two uniform
tables. This equality tolerates arbitrary sharing of addresses within either side. -/
theorem domains {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
    (f : (A→V) → (B→V) → ℚ) :
  avg (fun h : (A⊕B)→V=>f (fun i=>h (.inl i)) (fun j=>h (.inr j))) =
   avg (fun a : A→V=>avg (f a)) := by
  let e : ((A→V)×(B→V)) ≃ ((A⊕B)→V) :=
    ⟨fun p=>Sum.elim p.1 p.2,fun h=>(h∘Sum.inl,h∘Sum.inr),fun _=>rfl,fun _=>funext (fun z=>by cases z <;> rfl)⟩
  calc
   _ = avg (fun p : (A→V)×(B→V)=> f p.1 p.2) := (avg_equiv e _).symm
   _ = _ := avg_product f

#print axioms sample
#print axioms after
#print axioms domains
end ShrincsGolfCandidate.Caps2833.Logical.Conditioning
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.TableAverage
open ScanMoment
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 200000

def splice {A V : Type} (p : A→Bool) (left right : A→V) : A→V :=
 fun i=>if p i then left i else right i

theorem avg_instance {X : Type} (a b : Fintype X) (v : X→ℚ) : @avg X a v=@avg X b v := by rw [Subsingleton.elim a b]

theorem split {A V : Type} [Fintype A] [Fintype V] [Nonempty V] (p : A→Bool) (f : (A→V)→ℚ) :
 avg f = avg (fun a : A→V=>avg (fun b : A→V=>f (splice p a b))) := by
   let c : A ↪ Bool×A := ⟨fun i=>(p i,i),fun _ _ h=>congrArg Prod.snd h⟩
   let e : ((A→V)×(A→V)) ≃ (Bool×A→V) := ⟨fun z i=>if i.1 then z.1 i.2 else z.2 i.2,
     fun h=>(fun i=>h (true,i), fun i=>h (false,i)),fun _=>rfl,fun _=>funext (fun ⟨b,i⟩=>by cases b <;> rfl)⟩
   let g:=fun h : Bool×A→V=> f (fun i=>h (c i))
   have a0 := Conditioning.sample c f
   have a1 := avg_equiv e g
   have a2 := avg_product (fun (a b : A→V)=>f (splice p a b))
   exact a0.symm.trans ((avg_instance _ _ g).trans (a1.symm.trans a2))

#print axioms split
end ShrincsGolfCandidate.Caps2833.Logical.TableAverage
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.Instances
open ScanMoment TableAverage
set_option autoImplicit false

theorem sample {A Q V : Type} [Fintype A] [Fintype Q] [Fintype V] [Nonempty V]
 (fa : Fintype (A→V)) (fq : Fintype (Q→V)) (e : A↪Q) (v : (A→V)→ℚ) :
 @avg _ fq (fun f=>v (fun i=>f (e i)))=@avg _ fa v :=
 (avg_instance _ _ _).trans ((Conditioning.sample e v).trans (avg_instance _ _ _))

theorem equiv {A B : Type} (fa : Fintype A) (fb : Fintype B) (e : A≃B) (v : B→ℚ) :
 @avg _ fa (fun x=>v (e x))=@avg _ fb v := @avg_equiv _ _ fa fb e v

end ShrincsGolfCandidate.Caps2833.Logical.Instances
end
