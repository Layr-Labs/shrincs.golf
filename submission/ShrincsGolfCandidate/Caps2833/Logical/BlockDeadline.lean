import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Semantics.TargetRates

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.BlockDeadline
open F5Caps2833 ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def fair (n k : Nat) : ℚ := (Deadline.mass n k:ℚ)/2^n
def bound (k b : Nat) : ℚ := if b=0 then 1 else fair (k+b-1) k

theorem fair_cast (n k : Nat) : (fair n k : ℝ)=Deadline.fair n k := by simp [fair,Deadline.fair]

theorem same (k b : Nat) (positive : 0<k) (small : k≤4) : bound k b=fair (k+b-1) k := by
   cases b with
   | zero=>interval_cases k <;> first | omega | decide +kernel
   | succ _=>rfl

theorem base (b : Nat) : bound 0 b=if b=0 then 1 else 0 := by
   by_cases z:b=0 <;> simp [bound,z,fair,Deadline.mass]

theorem recurrence (k b : Nat) (small : k<4) :
 bound (k+1) (b+1)=(bound k (b+1)+bound (k+1) b)/2 ∧ bound k (b+1)≤bound (k+1) b := by
   have n:k+(b+1)-1=k+b:=by omega
   have m:k+1+b-1=k+b:=by omega
   have t:k+1+(b+1)-1=(k+b)+1:=by omega
   rw [same _ _ (by omega) (by omega),same (k+1) b (by omega) (by omega)]
   change fair _ _ = (fair _ _+fair _ _)/2 ∧ _
   simp only [bound, Nat.succ_ne_zero, if_false,n,m,t]
   constructor
   · have f:=Deadline.fair_step (k+b) k
     rw [←fair_cast,←fair_cast,←fair_cast] at f
     exact_mod_cast (show ((fair ((k+b)+1) (k+1):ℚ):ℝ)=((fair (k+b) k:ℝ)+(fair (k+b) (k+1):ℝ))/2 by linarith)
   · have f:=Deadline.mono (k+b) k
     rw [←fair_cast,←fair_cast] at f;exact_mod_cast f

def misses {A : Type} (hit : A → Bool) : {n : Nat}→(Fin n→A)→Nat
 | 0,_=>0
 | _+1,f=>if hit (f 0) then 0 else misses hit (fun j=>f j.succ)+1

/-- Charge successive failed blocks from one physical layer. The continuation
budget depends on how many failures preceded the first accepted block. -/
theorem one {A : Type} [Fintype A] [Nonempty A] (hit : A→Bool) (hp : 1/2≤Geometric.rate hit)
    (k : Nat) (small : k<4) (b n : Nat) (enough : b≤n) :
 avg (fun f : Fin n→A=>bound k (b-misses hit f))≤bound (k+1) b := by
   induction b generalizing n with
   | zero=>simp [bound,avg_const]
   | succ b ih=>
     cases n with
     | zero=>omega
     | succ n=>
       have prev:=ih n (by omega)
       rw [←avg_equiv (headTail A n)]
       change avg (fun p : A×(Fin n→A)=>bound k (b+1-(if hit p.1 then 0 else misses hit p.2+1)))≤_
       rw [avg_product (fun x f=>bound k (b+1-(if hit x then 0 else misses hit f+1)))]
       obtain ⟨step,order⟩:=recurrence k b small
       calc
        _ ≤ avg (fun x : A=>if hit x then bound k (b+1) else bound (k+1) b) := by
          apply avg_le;intro x
          by_cases h:hit x=true
          · simp [h,avg_const]
          · simpa only [if_neg h,Nat.add_sub_add_right] using prev
        _ = _ := Geometric.rate_mix .. 
        _ ≤ _ := by
          rw [step]
          nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr order)]

theorem final_price : bound 4 183=1072632/(2:ℚ)^186 := by
  change (Deadline.mass 186 4:ℚ)/2^186=_
  rw [Deadline.numerator];norm_num

#print axioms one
#print axioms final_price
end ShrincsGolfCandidate.Caps2833.Logical.BlockDeadline
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.FourDeadline
open ScanMoment BlockDeadline
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable def stage {A : Type} [Fintype A] (g : A→Bool) (k : Nat→ℚ) (b : Nat) :=
 avg (fun raw : Fin 183→A=>k (b-misses g raw))

theorem peel {A : Type} [Fintype A] [Nonempty A] (g : A→Bool) (half : 1/2≤Geometric.rate g)
    (k : Nat) (small : k<4) (continuation : Nat→ℚ)
    (within : ∀j,j≤183→continuation j≤bound k j) :
 ∀ b,b≤183→stage g continuation b≤bound (k+1) b := by
   intro b hb
   apply (avg_le _ _ (fun f=>within (b-misses g f) (by omega))).trans
   exact one g half k small b 183 hb

theorem deadline {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (a : A→Bool) (b : B→Bool) (c : C→Bool) (d : D→Bool)
    (pa : 1/2≤Geometric.rate a) (pb : 1/2≤Geometric.rate b) (pc : 1/2≤Geometric.rate c) (pd : 1/2≤Geometric.rate d) :
 avg (fun w : (Fin 183→A)×(Fin 183→B)×(Fin 183→C)×(Fin 183→D)=>
       if 183≤misses a w.1+misses b w.2.1+misses c w.2.2.1+misses d w.2.2.2 then 1 else 0)
     ≤1072632/(2:ℚ)^186 := by
   let f:=fun k : Nat=>if k=0 then (1:ℚ) else 0
   have h:=peel a pa 3 (by decide) _ (peel b pb 2 (by decide) _
        (peel c pc 1 (by decide) _ (peel d pd 0 (by decide) f (fun k _=>(base k).ge)))) 183 (by decide)
   rw [←final_price]
   apply le_trans _ h
   have point (x y z u : Nat) : (if 183≤x+y+z+u then (1:ℚ) else 0)=f (183-x-y-z-u) := by
      unfold f;split_ifs <;> first | rfl | omega
   simp_rw [point]
   unfold stage
   rw [avg_product (fun (x : Fin 183→A) (y : (Fin 183→B)×(Fin 183→C)×(Fin 183→D))=>f (183-misses a x-misses b y.1-misses c y.2.1-misses d y.2.2))]
   apply le_of_eq;apply congrArg avg;funext x
   rw [avg_product (fun (y : Fin 183→B) (z : (Fin 183→C)×(Fin 183→D))=>f (183-misses a x-misses b y-misses c z.1-misses d z.2))]
   apply congrArg avg;funext y
   exact avg_product (fun z u=>f (183-misses a x-misses b y-misses c z-misses d u))

#print axioms deadline
end ShrincsGolfCandidate.Caps2833.Logical.FourDeadline
end
