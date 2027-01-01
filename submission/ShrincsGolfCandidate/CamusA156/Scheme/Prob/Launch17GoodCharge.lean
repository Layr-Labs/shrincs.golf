-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.Launch17ModFiber
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
noncomputable section
namespace A156.Launch17
open A156.Partition A156.Three A156.Cone A156.Sampling A156.Tail A156.Accepted
open A156.C4 A156.Prices A156.U16Q17 A156.RootProj
open A156.Episodes.DirectRoot A156.Episodes.Fast
open scoped Classical
open A156.ShellBound
structure GoodCharge (F : Fin 2→ List (Label × Fin 2)→ Rat) : Prop where
 nonneg : ∀ g0 xs,0 ≤ F g0 xs
 drop_lt4 : ∀ g0 s xs,s.1.val < 4→ F g0 (s :: xs)=F g0 xs
 mono_cons : ∀ g0 s xs,F g0 xs ≤ F g0 (s :: xs)
 perm : ∀ g0 xs ys,xs.Perm ys→ F g0 xs=F g0 ys
 label9_color : ∀ g0 c1 c2 xs,
  F g0 ((⟨9,by decide⟩,c1) :: xs)=F g0 ((⟨9,by decide⟩,c2) :: xs)
theorem listCharge_label9_color (β : Books) (g0 c1 c2 : Fin 2) (xs : List (Label × Fin 2)) :
   listCharge β g0 ((⟨9,by decide⟩,c1) :: xs)=listCharge β g0 ((⟨9,by decide⟩,c2) :: xs):=by
 unfold listCharge Mean.prob
 apply roots.cong; intro x
 simp only [List.length_cons,Mean.iid,Mean.bind,Mean.point]
 apply roots.cong; intro y
 apply (roots.iid xs.length).cong; intro ys
 have hiff : goodList β g0 x ((⟨9, by decide⟩, c1) :: xs) (Fin.cases y ys) ↔
     goodList β g0 x ((⟨9,by decide⟩,c2) :: xs) (Fin.cases y ys):=by
   unfold goodList
   apply forall_congr'; intro d
   apply imp_congr_right; intro _
   apply or_congr
   · apply exists_congr; intro i
     refine Fin.cases ?_ ?_ i <;> simp [List.get_eq_getElem]
   · apply exists_congr; intro i
     refine Fin.cases ?_ ?_ i
     · simp only [List.get_eq_getElem,Fin.val_zero,List.getElem_cons_zero,Fin.cases_zero]
       have hf : fixedColor ⟨9, by decide⟩ g0 c1 = fixedColor ⟨9, by decide⟩ g0 c2 := by
         unfold fixedColor; simp
       rw [hf]
     · intro i'
       simp [List.get_eq_getElem]
 exact congrArg ind (propext hiff)
theorem goodCharge_listCharge (β : Books) : GoodCharge (listCharge β) where
 nonneg:=listCharge_nonneg β
 drop_lt4:=listCharge_cons_lt4 β
 mono_cons:=listCharge_cons_ge β
 perm:=fun g0 _ _ hp=>listCharge_perm β g0 hp
 label9_color:=listCharge_label9_color β
theorem uniform63_bucket_unif2 {F : Fin 2→ List (Label × Fin 2)→ Rat} (hF : GoodCharge F)
    (g0 : Fin 2) (xs : List (Label × Fin 2)) :
    uniform63.run (fun b=>uniform2.run (fun c=>F g0 ((bucketLabel b,c) :: xs))) =
      uniform63.run (fun b=>F g0 ((bucketLabel b,bucketGuard g0 b) :: xs)):=by
  change ((63 : Rat)⁻¹) * ratSum ((List.finRange 63).map fun b =>
      uniform2.run (fun c=>F g0 ((bucketLabel b,c) :: xs))) =
    ((63 : Rat)⁻¹) * ratSum ((List.finRange 63).map fun b =>
      F g0 ((bucketLabel b,bucketGuard g0 b) :: xs))
  congr 1
  have hpart : ∀ (G : Fin 6→ Bool→ Rat) (xs63 : List (Fin 63)),
      ratSum (xs63.map fun b=>G (bucketDiv b) (bucketFlip b)) =
      ratSum ((List.finRange 6).map fun d =>
        ((xs63.filter fun b=>bucketDiv b == d && !bucketFlip b).length : Rat) * G d false +
        ((xs63.filter fun b=>bucketDiv b == d && bucketFlip b).length : Rat) * G d true):=by
    intro G xs63
    induction xs63 with
    | nil =>
      simp only [List.map_nil,List.filter_nil,List.length_nil,ratSum]
      have h0 : ∀ ds : List (Fin 6),
          ratSum (ds.map fun d=>((0 : Nat) : Rat) * G d false + ((0 : Nat) : Rat) * G d true)=0:=by
        intro ds; induction ds with
        | nil=>rfl
        | cons d ds ih =>
          simp only [List.map_cons,ratSum,ih]
          have : ((0 : Nat) : Rat) * G d false + ((0 : Nat) : Rat) * G d true=0:=by
            change (0 : Rat) * G d false + (0 : Rat) * G d true=0
            rw [Rat.zero_mul,Rat.zero_mul]; decide +kernel
          rw [this]; decide +kernel
      exact (h0 _).symm
    | cons a bs ih =>
      simp only [List.map_cons,ratSum,ih]
      let d0:=bucketDiv a
      have hterm : ∀ d : Fin 6,
          (((a :: bs).filter fun b=>bucketDiv b == d && !bucketFlip b).length : Rat) * G d false +
          (((a :: bs).filter fun b=>bucketDiv b == d && bucketFlip b).length : Rat) * G d true =
          (if d=d0 then G d (bucketFlip a) else 0) +
          (((bs.filter fun b=>bucketDiv b == d && !bucketFlip b).length : Rat) * G d false +
           ((bs.filter fun b=>bucketDiv b == d && bucketFlip b).length : Rat) * G d true):=by
        intro d
        simp only [List.filter_cons]
        by_cases hde : d=d0
        · subst hde
          rw [if_pos rfl,beq_self_eq_true]
          cases hf : bucketFlip a <;> simp [List.length_cons,Rat.natCast_add] <;> grind
        · have hbf : (bucketDiv a == d)=false:=beq_false_of_ne (Ne.symm hde)
          rw [if_neg hde,hbf]
          simp [Rat.zero_add]
      have hcongr:=List.map_congr_left (l:=List.finRange 6) (fun d _=>hterm d)
      conv=>rhs; rw [hcongr,ratSum_add]
      have hind : ∀ (ds : List (Fin 6)) (t : Fin 6) (v : Rat),ds.Nodup→
          ratSum (ds.map fun d=>if d=t then v else 0)=if t ∈ ds then v else 0:=by
        intro ds t v hnd
        induction ds with
        | nil=>simp [ratSum]
        | cons d ds ihd =>
          obtain ⟨hnot,hnd'⟩:=List.nodup_cons.mp hnd
          simp only [List.map_cons,ratSum,ihd hnd']
          by_cases h : d=t
          · subst h; rw [if_pos rfl,if_neg hnot,if_pos List.mem_cons_self,Rat.add_zero]
          · have hm : (t ∈ d :: ds) ↔ (t ∈ ds) := by simp [Ne.symm h]
            rw [if_neg h,Rat.zero_add]
            by_cases hm' : t ∈ ds
            · rw [if_pos hm',if_pos (hm.mpr hm')]
            · rw [if_neg hm', if_neg (fun z => hm' (hm.mp z))]
      have h1 : ratSum ((List.finRange 6).map fun d=>if d=d0 then G d (bucketFlip a) else 0) =
          ratSum ((List.finRange 6).map fun d=>if d=d0 then G d0 (bucketFlip a) else 0) :=
        congrArg ratSum (List.map_congr_left fun d _=>by by_cases h : d=d0 <;> simp [h])
      have h2:=hind (List.finRange 6) d0 (G d0 (bucketFlip a)) (List.nodup_finRange 6)
      rw [if_pos (List.mem_finRange d0)] at h2
      rw [h1,h2]
  let Gl : Fin 6→ Bool→ Rat:=fun d _=>uniform2.run (fun c=>F g0 ((⟨4 + d.val,by omega⟩,c) :: xs))
  let Gr : Fin 6→ Bool→ Rat:=fun d fl=>F g0 ((⟨4 + d.val,by omega⟩,if fl then oppositeColor g0 else g0) :: xs)
  change ratSum ((List.finRange 63).map fun b=>Gl (bucketDiv b) (bucketFlip b)) =
    ratSum ((List.finRange 63).map fun b=>Gr (bucketDiv b) (bucketFlip b))
  rw [hpart Gl (List.finRange 63),hpart Gr (List.finRange 63)]
  congr 1; apply List.map_congr_left; intro d _
  rw [bucket_same_count d,bucket_opp_count d]
  have hu2 : ∀ (l : Label),
      uniform2.run (fun c=>F g0 ((l,c) :: xs)) =
      (1 : Rat) / 2 * (F g0 ((l,g0) :: xs) + F g0 ((l,oppositeColor g0) :: xs)):=by
    intro l
    rw [uniform2_run_eq]
    rcases fin2_cases_01 g0 with h | h <;> simp [h,oppositeColor_zero,oppositeColor_one] <;> grind
  by_cases hd5 : d.val < 5
  · have hs : wSame d.val = 2 ^ (4 - d.val) := by unfold wSame; rw [if_pos hd5]
    have ho : wOpp d.val=2 ^ (4 - d.val):=by unfold wOpp; rw [if_pos hd5]
    rw [hs,ho]
    dsimp only [Gl,Gr]
    rw [hu2]
    simp only [Bool.false_eq_true,↓reduceIte]
    grind
  · have hd_eq : d.val = 5 := by have := d.isLt; omega
    have hs : wSame d.val=0:=by unfold wSame; rw [if_neg hd5]
    have ho : wOpp d.val=1:=by unfold wOpp; rw [if_neg hd5]
    rw [hs,ho]
    dsimp only [Gl,Gr]
    have hlab : (⟨4 + d.val,by have:=d.isLt; omega⟩ : Label)=⟨9,by decide⟩:=Fin.ext (by dsimp; omega)
    rw [hlab,hu2,hF.label9_color g0 g0 (oppositeColor g0) xs]
    simp only [↓reduceIte]
    grind
def liveSpecs (g0 : Fin 2) (n : Nat) : List (Label × Fin 2) :=
 List.replicate n (⟨10,by decide⟩,g0)
end A156.Launch17
end
