import Mathlib.Logic.Equiv.Prod
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
set_option autoImplicit false
def cut (a b:Nat) : BitVec (a+b) ≃ BitVec a × BitVec b where
 toFun x:=(x.extractLsb' b a,x.extractLsb' 0 b)
 invFun z:=z.1 ++ z.2
 left_inv x:=by
   apply BitVec.eq_of_getLsbD_eq;intro n hn
   simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
   by_cases small:n<b
   · simp [small]
   · have k : n-b<a:=by omega
     simp only [small,↓reduceIte,k,decide_true,Bool.true_and,show b+(n-b)=n by omega]
 right_inv z:=by rcases z with ⟨x,y⟩;simp only [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right]

abbrev Slice256 := BitVec 27 × BitVec 37 × BitVec 1 × BitVec 191
abbrev Limbs := BitVec 128 × BitVec 64 × BitVec 64
def outer : BitVec 256 ≃ Limbs :=
 (cut 128 128).trans ((Equiv.refl _).prodCongr (cut 64 64))
def exchange : Limbs ≃ Slice256 where
 toFun p :=
   let a:=cut 27 37 p.2.2
   let b:=cut 1 63 p.2.1
   (a.1,a.2,b.1,(cut 128 63).symm (p.1,b.2))
 invFun z :=
   let t:=cut 128 63 z.2.2.2
   (t.1,(cut 1 63).symm (z.2.2.1,t.2),(cut 27 37).symm (z.1,z.2.1))
 left_inv p:=by rcases p with ⟨u,b,a⟩;simp <;> exact ⟨(cut 1 63).symm_apply_apply b,(cut 27 37).symm_apply_apply a⟩
 right_inv z:=by rcases z with ⟨g,i,t,lo⟩;simp <;> exact (cut 128 63).symm_apply_apply lo
def rawEquiv : BitVec 256 ≃ Slice256 := outer.trans exchange
private theorem extract_extract {a b:Nat} (x:BitVec a) (start off n:Nat) (fit:off+n≤b) :
 (x.extractLsb' start b).extractLsb' off n=x.extractLsb' (start+off) n := by
   apply BitVec.eq_of_getLsbD_eq;intro k hk
   simp only [BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,show off+k<b by omega,Nat.add_assoc]

abbrev limb (x:BitVec 256) (i:Nat) := x.extractLsb' (64*i) 64
def tailRaw (x:BitVec 256) := lanes (limb x 1) (limb x 2) (limb x 3)
theorem raw_slices (x:BitVec 256) :
 (rawEquiv x).1 = (limb x 0).extractLsb' 37 27 ∧
 (rawEquiv x).2.1=(limb x 0).extractLsb' 0 37 ∧
 (rawEquiv x).2.2.1=(limb x 1).extractLsb' 63 1 ∧
 (rawEquiv x).2.2.2=tailRaw x := by
 have b : (x.extractLsb' 0 128).extractLsb' 64 64=limb x 1 := extract_extract x 0 64 64 (by decide)
 have a : (x.extractLsb' 0 128).extractLsb' 0 64=limb x 0 := extract_extract x 0 0 64 (by decide)
 have h : (limb x 3 ++ limb x 2)=x.extractLsb' 128 128 := by
   have y:=(cut 64 64).symm_apply_apply (x.extractLsb' 128 128)
   change ((x.extractLsb' 128 128).extractLsb' 64 64 ++ (x.extractLsb' 128 128).extractLsb' 0 64)=x.extractLsb' 128 128 at y
   simpa only [extract_extract _ 128 64 64 (by decide : 64+64≤128),extract_extract _ 128 0 64 (by decide : 0+64≤128)] using y
 let aa:=(x.extractLsb' 0 128).extractLsb' 0 64
 let bb:=(x.extractLsb' 0 128).extractLsb' 64 64
 change aa.extractLsb' 37 27=(limb x 0).extractLsb' 37 27 ∧ aa.extractLsb' 0 37=(limb x 0).extractLsb' 0 37 ∧
   bb.extractLsb' 63 1=(limb x 1).extractLsb' 63 1 ∧
   ((x.extractLsb' 128 128) ++ bb.extractLsb' 0 63)=((limb x 3 ++ limb x 2) ++ (limb x 1).extractLsb' 0 63)
 dsimp only [aa,bb]
 rw [a,b,h]
 exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms raw_slices
end F5Caps2833.Occupancy.Tape
