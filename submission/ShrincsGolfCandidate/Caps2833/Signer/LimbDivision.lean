import ShrincsGolfCandidate.Caps2833.Signer.RankArithmetic
import ShrincsGolfCandidate.Caps2833.Signer.GrindCharge
import ShrincsGolfCandidate.Caps2833.Forest.SignFees

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev B:Nat:=2^32
def nextWord (d rem limb:Nat) := (rem*B+limb)/d
def remainder (d rem limb:Nat) := (rem*B+limb)%d

theorem step (d q rem limb:Nat) (dpos:0<d)(rlt:rem<d)(ll:limb<B):
  let x:=(q*d+rem)*B+limb
  x=(q*B+nextWord d rem limb)*d+remainder d rem limb ∧
  nextWord d rem limb<B ∧ remainder d rem limb<d:=by
  dsimp only
  constructor
  · have eq:=(Nat.div_add_mod (rem*B+limb) d)
    rw [Nat.mul_comm d] at eq
    unfold nextWord remainder
    calc
      _ = q*B*d + (rem*B+limb) := by ring
      _ = q*B*d + (((rem*B+limb)/d)*d + (rem*B+limb)%d) := by rw [eq]
      _ = _ := by ring
  · refine ⟨(Nat.div_lt_iff_lt_mul dpos).2 ?_,Nat.mod_lt _ dpos⟩
    have le:=Nat.mul_le_mul_right B (Nat.succ_le_of_lt rlt)
    rw [Nat.succ_mul] at le
    rw [Nat.mul_comm B d]
    unfold B at *;omega

def quotient4 (d x3 x2 x1 x0:Nat):Nat×Nat :=
  let q3:=nextWord d 0 x3
  let r3:=remainder d 0 x3
  let q2:=nextWord d r3 x2
  let r2:=remainder d r3 x2
  let q1:=nextWord d r2 x1
  let r1:=remainder d r2 x1
  let q0:=nextWord d r1 x0
  (((q3*B+q2)*B+q1)*B+q0,remainder d r1 x0)

theorem exact4 (d x3 x2 x1 x0:Nat) (pos:0<d) (b3:x3<B)(b2:x2<B)(b1:x1<B)(b0:x0<B):
  let x:=((x3*B+x2)*B+x1)*B+x0
  quotient4 d x3 x2 x1 x0=(x/d,x%d):=by
  dsimp only
  obtain ⟨h3,_,r3⟩:=step d 0 0 x3 pos pos b3
  simp only [Nat.zero_mul,Nat.zero_add] at h3
  obtain ⟨h2,_,r2⟩:=step d (nextWord d 0 x3) (remainder d 0 x3) x2 pos r3 b2
  rw [←h3] at h2
  obtain ⟨h1,_,r1⟩:=step d _ _ x1 pos r2 b1
  rw [←h2] at h1
  obtain ⟨h0,_,r0⟩:=step d _ _ x0 pos r1 b0
  rw [←h1] at h0
  have identify (x q rem:Nat) (eq:x=q*d+rem) (v:rem<d): (q,rem)=(x/d,x%d):=by
    rw [eq,Nat.mul_comm q d,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt v,Nat.mod_eq_of_lt v,Nat.add_zero]
  exact identify _ _ _ h0 r0
#print axioms exact4
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem stepBound {β : Type} (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig)
    (next : Dig×Option Opening → OracleComp HashSpec (Option β)) (budget : Nat)
    (bound : ∀ o, blocks h (next (rootAt h (start h sk) p l,o)) ≤ budget) :
    blocks h (layerProgram sk p l child >>= next) ≤
      (TreeCharges.totals (route p) l).2+wotsReads h sk p l child+budget := by
  rw [blocks_bind,layer_eval]
  exact Nat.add_le_add (layer_upper h sk p l child) (bound _)

theorem ht_upper (h : Hash) (sk : SecretKey) (p : Position) (child : Dig) :
    let seeds:=start h sk
    blocks h (htProgram sk p child)≤Count.htFixed (route p)+wotsReads h sk p 0 child+
      wotsReads h sk p 1 (rootAt h seeds p 0)+wotsReads h sk p 2 (rootAt h seeds p 1)+
      wotsReads h sk p 3 (rootAt h seeds p 2) := by
  dsimp only
  have fixed (r : Bool) : (TreeCharges.totals r 0).2+(TreeCharges.totals r 1).2+
      (TreeCharges.totals r 2).2+(TreeCharges.totals r 3).2=Count.htFixed r := by cases r <;> decide +kernel
  have total:=fixed (route p)
  let price (l : Fin 4) (dig : Dig) := (TreeCharges.totals (route p) l).2+wotsReads h sk p l dig
  let r (l : Fin 4):=rootAt h (start h sk) p l
  apply Nat.le_trans (m:=price 0 child+(price 1 (r 0)+(price 2 (r 1)+(price 3 (r 2)+0))))
  · unfold htProgram
    apply stepBound; intro oa
    dsimp only
    cases e₀ : capOpening p 0 0 oa with
    | none => exact Nat.zero_le _
    | some a =>
      apply stepBound; intro ob
      dsimp only
      cases e₁ : capOpening p 1 (coarse p 0 a) ob with
      | none => exact Nat.zero_le _
      | some b =>
        apply stepBound; intro oc
        dsimp only
        cases e₂ : capOpening p 2 (coarse p 0 a+coarse p 1 b) oc with
        | none => exact Nat.zero_le _
        | some c =>
          apply stepBound; intro od
          dsimp only
          cases e₃ : capOpening p 3 (coarse p 0 a+coarse p 1 b+coarse p 2 c) od <;> exact Nat.le_refl 0
  · dsimp only [price,r];omega

#print axioms ht_upper
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 1300000

private def forestFee : Option Forest.Signed → Nat
 | none => 1+2^25
 | some f => Count.forestFixed f.decode.route + f.trials

private def totalUpper (h : Hash) (sk : SecretKey) : Option Forest.Signed → Nat
 | none => 1+2^25
 | some f =>
   let p:=f.decode.position
   let seeds:=start h sk
   Count.fixed (route p)+f.trials+wotsReads h sk p 0 f.claim+
    wotsReads h sk p 1 (rootAt h seeds p 0)+wotsReads h sk p 2 (rootAt h seeds p 1)+
    wotsReads h sk p 3 (rootAt h seeds p 2)

private theorem bill_split (h : Hash) (sk : SecretKey) (msg : Message) :
    blocks h (signProgram sk msg)=forestFee (Forest.sign h sk msg)+blocks h (afterForest sk (Forest.sign h sk msg)) := by
  calc
    _ = blocks h (Forest.signM sk msg) + blocks h (afterForest sk (evalWithAnswerFn h (Forest.signM sk msg))) :=
      blocks_bind h (Forest.signM sk msg) (afterForest sk)
    _ = _ := congrArg₂ Nat.add (Forest.sign_blocks h sk msg)
      (congrArg (fun o=>blocks h (afterForest sk o)) (Forest.Evaluation.sign_eval h sk msg))

private theorem bill_hit (h : Hash) (sk : SecretKey) (f : Forest.Signed) :
    blocks h (afterForest sk (some f))=blocks h (htProgram sk f.decode.position f.claim) := by
  rw [afterForest,blocks_bind,blocks_pure,Nat.add_zero]

private theorem arithmetic (f t a b c d e k : Nat) (h : k≤a+b+c+d+e) :
    f+t+k≤(f+a)+t+b+c+d+e := by omega

private theorem present (h : Hash) (sk : SecretKey) (f : Forest.Signed)
    (rr : f.decode.route=route f.decode.position) :
    forestFee (some f)+blocks h (afterForest sk (some f))≤totalUpper h sk (some f) := by
  rw [bill_hit]
  simp only [forestFee,totalUpper,Count.fixed]
  rw [rr]
  exact arithmetic _ _ _ _ _ _ _ _ (ht_upper h sk f.decode.position f.claim)

private theorem absent (h : Hash) (sk : SecretKey) :
    forestFee none+blocks h (afterForest sk none) ≤ totalUpper h sk none := by
  calc
    _ = forestFee none+0 := congrArg (forestFee none+·) (blocks_pure h (none : Option (Bytes 2833)))
    _ = forestFee none := Nat.add_zero _
    _ ≤ totalUpper h sk none := Nat.le_refl (1+2^25)

private theorem choose {α : Type} (x y : Option α→Nat) (good : α→Prop)
    (miss : x none≤y none) (hit : ∀a,good a→x (some a)≤y (some a)) (o : Option α)
    (ok : ∀a,o=some a→good a) : x o ≤ y o := by
  cases o with
  | none => exact miss
  | some a => exact hit a (ok a rfl)

theorem sign_cost_le (h : Hash) (sk : SecretKey) (msg : Message) :
    blocks h (signProgram sk msg)≤Logical.signUpper h sk msg :=
  (bill_split h sk msg).trans_le (choose
    (fun o=>forestFee o+blocks h (afterForest sk o)) (totalUpper h sk)
    (fun f=>f.decode.route=route f.decode.position) (absent h sk) (present h sk)
    (Forest.sign h sk msg) (Forest.sign_route h sk msg))
#check sign_cost_le
end ShrincsGolfCandidate.Caps2833.Signer
end
end
