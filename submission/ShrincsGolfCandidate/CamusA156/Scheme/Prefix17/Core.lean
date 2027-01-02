-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RootProjTable
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
namespace A156.Prefix17
open A156.Accepted A156.Episodes.DirectRoot A156.Fts A156.GuardedRoots A156.RootProj
section MaskDecomp
open scoped Classical
noncomputable def maskSum (β : Books) (g : Fin 2) (m n t : Nat) : Nat :=
 ((List.finRange 3264).map fun x =>
  countA β g x m ^ n * countB β g x m ^ t).sum
noncomputable def maskDiff0 (β : Books) (g : Fin 2) (m t : Nat) : Nat :=
 ((List.finRange 3264).map fun x =>
  countB β g x m ^ t - countB β g x (m + 32) ^ t).sum
private theorem list_sum_int_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun x=>(ys.map fun y=>f x y).sum).sum =
      (ys.map fun y=>(xs.map fun x=>f x y).sum).sum:=by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction ys with
    | nil=>rfl
    | cons _ ys ihy=>simp only [List.map_cons,List.sum_cons,← ihy,Int.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil=>simp
    | cons y ys ihy =>
      simp only [List.map_cons,List.sum_cons]
      omega
private theorem list_sum_int_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    (xs.map fun x=>c * f x).sum=c * (xs.map f).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
private theorem list_sum_natCast {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map fun x=>(f x : Int)).sum=((xs.map f).sum : Int):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.natCast_add]
private theorem list_sum_int_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun x=>f x + g x).sum=(xs.map f).sum + (xs.map g).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega
private theorem list_sum_nat_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x=>f x + g x).sum=(xs.map f).sum + (xs.map g).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega
theorem finRange2_sum_int (f : Fin 2→ Int) :
  ((List.finRange 2).map f).sum=f 0 + f 1:=by
 have h : List.finRange 2=[0,1]:=by decide
 rw [h]; simp
theorem ieSum_eq_sum_mask (β : Books) (n t : Nat) :
  ieSum β n t =
   ((List.finRange 64).map fun m =>
    ieSign m.val * ((maskSum β 0 m.val n t : Int) + (maskSum β 1 m.val n t : Int))).sum:=by
 unfold ieSum maskSum
 have hswap_gen : ∀ (xs : List (Fin 3264)) (ms : List (Fin 64)) (g : Fin 2),
   (xs.map fun x =>
    (ms.map fun m =>
     ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum =
   (ms.map fun m =>
    ieSign m.val * ((xs.map fun x =>
     countA β g x m.val ^ n * countB β g x m.val ^ t).sum : Int)).sum:=by
  intro xs ms g
  rw [list_sum_int_swap]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [← list_sum_natCast,← list_sum_int_mul_left]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Int.natCast_mul,Int.natCast_pow,Int.mul_assoc]
 have hrw : ((List.finRange 2).map fun g =>
   ((List.finRange 3264).map fun x =>
    ((List.finRange 64).map fun m =>
     ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum) =
  ((List.finRange 2).map fun g =>
   ((List.finRange 64).map fun m =>
    ieSign m.val * (((List.finRange 3264).map fun x =>
     countA β g x m.val ^ n * countB β g x m.val ^ t).sum : Int)).sum) :=
  List.map_congr_left fun g _=>hswap_gen _ _ g
 rw [hrw,finRange2_sum_int,← list_sum_int_add]
 exact congrArg List.sum (List.map_congr_left fun m _=>(Int.mul_add ..).symm)
theorem countB_eq_add_32 (β : Books) (g : Fin 2) (x : Fin 3264) {m : Nat} (hm : m < 32) :
    countB β g x m=countB β g x (m + 32) + countStrict β g (oppositeColor g) x m:=by
  unfold countB
  have hfr : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
      ⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩]:=by decide
  rw [hfr]
  have hbit : ∀ d : Fin 5,hasBit (m + 32) d.val=hasBit m d.val ∧
      maskBelow (m + 32) d.val=maskBelow m d.val:=by
    have hall : ∀ (m' : Fin 32) (d : Fin 5),
        hasBit (m'.val + 32) d.val=hasBit m'.val d.val ∧
        maskBelow (m'.val + 32) d.val=maskBelow m'.val d.val:=by decide +kernel
    exact hall ⟨m,hm⟩
  have hb5 : hasBit m 5=false∧hasBit (m + 32) 5=true∧maskBelow m 5=m:=by
    have hall : ∀ m' : Fin 32,
        hasBit m'.val 5=false∧hasBit (m'.val + 32) 5=true∧maskBelow m'.val 5=m'.val:=by
      decide +kernel
    exact hall ⟨m,hm⟩
  have h0 : hasBit (m + 32) 0=hasBit m 0∧maskBelow (m + 32) 0=maskBelow m 0:=hbit ⟨0,by decide⟩
  have h1 : hasBit (m + 32) 1=hasBit m 1∧maskBelow (m + 32) 1=maskBelow m 1:=hbit ⟨1,by decide⟩
  have h2 : hasBit (m + 32) 2=hasBit m 2∧maskBelow (m + 32) 2=maskBelow m 2:=hbit ⟨2,by decide⟩
  have h3 : hasBit (m + 32) 3=hasBit m 3∧maskBelow (m + 32) 3=maskBelow m 3:=hbit ⟨3,by decide⟩
  have h4 : hasBit (m + 32) 4=hasBit m 4∧maskBelow (m + 32) 4=maskBelow m 4:=hbit ⟨4,by decide⟩
  have hw5s : wSame 5=0:=rfl
  have hw5o : wOpp 5=1:=rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,
    hb5.1,hb5.2.1,hb5.2.2,hw5s,hw5o,Bool.false_eq_true,↓reduceIte,
    Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero]
  omega
theorem ieSign_add_32 {m : Nat} (hm : m < 32) : ieSign (m + 32) = -ieSign m:=by
  have hall : ∀ m' : Fin 32, ieSign (m'.val + 32) = -ieSign m'.val := by decide +kernel
  exact hall ⟨m,hm⟩
private theorem finRange64_split_32 (f : Fin 64→ Int) :
  ((List.finRange 64).map f).sum =
   ((List.finRange 32).map fun m =>
    f ⟨m.val,by omega⟩ + f ⟨m.val + 32,by omega⟩).sum:=by
 have h64 : List.finRange 64 =
   ((List.finRange 32).map fun m=>(⟨m.val,by omega⟩ : Fin 64)) ++
   ((List.finRange 32).map fun m=>(⟨m.val + 32,by omega⟩ : Fin 64)):=by decide +kernel
 rw [h64,List.map_append,List.sum_append,List.map_map,List.map_map,← list_sum_int_add]
 rfl
theorem ieSum_zero_eq_sum_diff0 (β : Books) (t : Nat) :
  ieSum β 0 t =
   ((List.finRange 32).map fun m =>
    ieSign m.val * ((maskDiff0 β 0 m.val t : Int) + (maskDiff0 β 1 m.val t : Int))).sum:=by
 rw [ieSum_eq_sum_mask,finRange64_split_32]
 refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
 have hs:=ieSign_add_32 m.isLt
 have hdiff_gen : ∀ (xs : List (Fin 3264)) (g : Fin 2),
   ((xs.map fun x=>countA β g x m.val ^ 0 * countB β g x m.val ^ t).sum : Int) -
   ((xs.map fun x=>countA β g x (m.val + 32) ^ 0 * countB β g x (m.val + 32) ^ t).sum : Int) =
   ((xs.map fun x=>countB β g x m.val ^ t - countB β g x (m.val + 32) ^ t).sum : Int):=by
  intro xs g
  rw [← list_sum_natCast,← list_sum_natCast,← list_sum_natCast]
  induction xs with
  | nil=>simp
  | cons x xs ih =>
   have hcb:=countB_eq_add_32 β g x m.isLt
   have hle : countB β g x (m.val + 32) ^ t ≤ countB β g x m.val ^ t :=
    Nat.pow_le_pow_left (by omega) t
   simp only [List.map_cons,List.sum_cons,Nat.pow_zero,Nat.one_mul] at ih ⊢
   omega
 have h0 : (maskSum β 0 m.val 0 t : Int) - (maskSum β 0 (m.val + 32) 0 t : Int)=(maskDiff0 β 0 m.val t : Int) :=
  hdiff_gen (List.finRange 3264) 0
 have h1 : (maskSum β 1 m.val 0 t : Int) - (maskSum β 1 (m.val + 32) 0 t : Int)=(maskDiff0 β 1 m.val t : Int) :=
  hdiff_gen (List.finRange 3264) 1
 rw [hs]
 have hrew :
   ieSign m.val * ((maskSum β 0 m.val 0 t : Int) + (maskSum β 1 m.val 0 t : Int)) +
   -ieSign m.val * ((maskSum β 0 (m.val + 32) 0 t : Int) + (maskSum β 1 (m.val + 32) 0 t : Int)) =
   ieSign m.val * (((maskSum β 0 m.val 0 t : Int) - (maskSum β 0 (m.val + 32) 0 t : Int)) +
           ((maskSum β 1 m.val 0 t : Int) - (maskSum β 1 (m.val + 32) 0 t : Int))):=by
  grind
 rw [hrew,h0,h1]
theorem countStrict_zero (β : Books) (g g' : Fin 2) (x : Fin 3264) :
  countStrict β g g' x 0 = 3264 := by
 unfold countStrict
 have htrue : ∀ y : Fin 3264, decide (strictBelow β g g' x y 0) = true := by
  intro y
  apply decide_eq_true
  intro i hi
  simp [hasBit] at hi
 have hfilt : ∀ (xs : List (Fin 3264)), xs.filter (fun y => decide (strictBelow β g g' x y 0)) = xs := by
  intro xs; induction xs with | nil=>rfl | cons a xs ih=>rw [List.filter_cons,htrue a,if_pos rfl,ih]
 rw [hfilt,List.length_finRange]
theorem countA_zero (β : Books) (g : Fin 2) (x : Fin 3264) :
  countA β g x 0=3264:=countStrict_zero β g g x
theorem countB_zero (β : Books) (g : Fin 2) (x : Fin 3264) :
   countB β g x 0=205632:=by
 unfold countB
 have hfr : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
     ⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩]:=by decide
 rw [hfr]
 have hmb : ∀ d : Nat,maskBelow 0 d=0:=fun d=>Nat.zero_mod _
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   hmb,countStrict_zero,hasBit,wSame,wOpp]
 decide
theorem countB_32 (β : Books) (g : Fin 2) (x : Fin 3264) :
  countB β g x 32=202368:=by
 have h:=countB_eq_add_32 β g x (m:=0) (by decide)
 rw [Nat.zero_add,countB_zero,countStrict_zero] at h
 omega
private theorem list_sum_const_nat {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _=>c).sum=xs.length * c:=by
  induction xs with
  | nil=>simp
  | cons _ xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
theorem maskSum_zero (β : Books) (g : Fin 2) (n t : Nat) :
  maskSum β g 0 n t=3264 * (3264 ^ n * 205632 ^ t):=by
 unfold maskSum
 have hcongr : ((List.finRange 3264).map fun x=>countA β g x 0 ^ n * countB β g x 0 ^ t) =
   ((List.finRange 3264).map fun _=>3264 ^ n * 205632 ^ t) :=
  List.map_congr_left fun x _=>by rw [countA_zero,countB_zero]
 rw [hcongr,list_sum_const_nat,List.length_finRange]
theorem maskDiff0_zero (β : Books) (g : Fin 2) (t : Nat) :
  maskDiff0 β g 0 t=3264 * (205632 ^ t - 202368 ^ t):=by
 unfold maskDiff0
 have hcongr : ((List.finRange 3264).map fun x=>countB β g x 0 ^ t - countB β g x 32 ^ t) =
   ((List.finRange 3264).map fun _=>205632 ^ t - 202368 ^ t) :=
  List.map_congr_left fun x _=>by rw [countB_zero,countB_32]
 rw [hcongr,list_sum_const_nat,List.length_finRange]
theorem countA_63_close (g : Fin 2) (x : Fin 3264) :
  countA A156.Close.books g x 63=0:=by
 unfold countA countStrict
 have hget : ∀ (r : Fin 3264) (d : Nat),A156.Close.books.roots g r d=(rootWord g.val r.val).getD d 0 :=
  fun _ _=>rfl
 have hfalse : ∀ y : Fin 3264,decide (strictBelow A156.Close.books g g x y 63)=false:=by
  intro y
  apply decide_eq_false
  intro hstr
  have hxs:=rootWord_spec g.val x
  have hys:=rootWord_spec g.val y
  have hsum6 : ∀ (w : List Nat),w.length=6→
    w.getD 0 0 + w.getD 1 0 + w.getD 2 0 + w.getD 3 0 + w.getD 4 0 + w.getD 5 0=w.sum:=by
   intro w hw
   rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hw
   simp [Nat.add_assoc]
  have h0:=hstr ⟨0,by decide⟩ (by decide); rw [hget,hget] at h0; dsimp only at h0
  have h1:=hstr ⟨1,by decide⟩ (by decide); rw [hget,hget] at h1; dsimp only at h1
  have h2:=hstr ⟨2,by decide⟩ (by decide); rw [hget,hget] at h2; dsimp only at h2
  have h3:=hstr ⟨3,by decide⟩ (by decide); rw [hget,hget] at h3; dsimp only at h3
  have h4:=hstr ⟨4,by decide⟩ (by decide); rw [hget,hget] at h4; dsimp only at h4
  have h5:=hstr ⟨5,by decide⟩ (by decide); rw [hget,hget] at h5; dsimp only at h5
  have hsx:=hsum6 _ hxs.1
  have hsy:=hsum6 _ hys.1
  have hx16:=hxs.2.1
  have hy16:=hys.2.1
  omega
 have hfilt : ∀ (xs : List (Fin 3264)),xs.filter (fun y=>decide (strictBelow A156.Close.books g g x y 63))=[]:=by
  intro xs; induction xs with | nil=>rfl | cons a xs ih=>rw [List.filter_cons,hfalse a,if_neg (by decide),ih]
 rw [hfilt]; rfl
theorem maskSum_63_close (g : Fin 2) {n : Nat} (hn : 0 < n) (t : Nat) :
    maskSum A156.Close.books g 63 n t=0:=by
  unfold maskSum
  have hcongr : ((List.finRange 3264).map fun x =>
      countA A156.Close.books g x 63 ^ n * countB A156.Close.books g x 63 ^ t) =
      ((List.finRange 3264).map fun _=>0) :=
    List.map_congr_left fun x _=>by
      rw [countA_63_close,Nat.zero_pow hn,Nat.zero_mul]
  rw [hcongr,list_sum_const_nat,Nat.mul_zero]
def maskIdxs (m : Nat) : List Nat :=
 (List.range 6).filter (fun i=>hasBit m i)
theorem countStrict_eq_prefSum (g g' : Fin 2) (x : Fin 3264) (m k : Nat)
   (hlen : (maskIdxs m).length=k + 1) :
   countStrict A156.Close.books g g' x m =
     prefSum k (histOf ((bookList g').map (proj (maskIdxs m))))
       (proj (maskIdxs m) (rootWord g.val x.val)):=by
 let idxs:=maskIdxs m
 let ws:=(bookList g').map (proj idxs)
 let u:=proj idxs (rootWord g.val x.val)
 have hidx : ∀ i ∈ idxs,i < 6:=by
   intro i hi
   exact List.mem_range.mp (List.mem_filter.mp hi).1
 have hws_valid : ∀ w ∈ ws,ValidCoord k w:=by
   intro w hw
   obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
   obtain ⟨_,_,hbd⟩:=bookList_mem_spec hr
   exact validCoord_proj k idxs r hlen hidx hbd
 unfold prefSum
 have hbox:=boxSum_filter_eq k ws hws_valid (fun v=>allLt v u)
 change countStrict A156.Close.books g g' x m =
   boxSum k (fun v=>if allLt v u then (ws.filter (fun w=>w == v)).length else 0)
 rw [hbox]
 unfold countStrict
 simp only [ws,bookList_eq,List.map_map,list_filter_map,List.length_map]
 congr 1
 apply List.filter_congr
 intro y _
 simp only [Function.comp_def]
 have hiff : strictBelow A156.Close.books g g' x y m ↔
     allLt (proj idxs (rootWord g'.val y.val)) u=true:=by
   rw [allLt_proj_iff]
   unfold strictBelow
   constructor
   · intro h i hi
     have hm:=List.mem_filter.mp hi
     have hi6 : i < 6:=List.mem_range.mp hm.1
     exact h ⟨i,hi6⟩ hm.2
   · intro h i hi
     have hmem : i.val ∈ idxs:=List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,hi⟩
     exact h i.val hmem
 cases hall : allLt (proj idxs (rootWord g'.val y.val)) u
 · exact decide_eq_false (fun hs=>Bool.false_ne_true (hall.symm.trans (hiff.mp hs)))
 · exact decide_eq_true (hiff.mpr hall)
end MaskDecomp
theorem boxSum_mul_histOf (k : Nat) (ws : List (List Nat)) (hws : ∀ w ∈ ws,ValidCoord k w)
   (val : List Nat→ Nat) :
   boxSum k (fun u=>histOf ws u * val u)=(ws.map val).sum:=by
 induction ws with
 | nil =>
   have hz : boxSum k (fun u=>histOf [] u * val u)=boxSum k (fun _=>0) :=
     boxSum_congr k fun u _=>by simp [histOf]
   rw [hz,boxSum_zero_fn]; rfl
 | cons w ws ih =>
   have hw : ValidCoord k w:=hws w List.mem_cons_self
   have hrest : ∀ x ∈ ws,ValidCoord k x:=fun x hx=>hws x (List.mem_cons_of_mem w hx)
   have hstep : ∀ u,ValidCoord k u→
       histOf (w :: ws) u * val u=histOf ws u * val u + (if w=u then val u else 0):=by
     intro u _
     unfold histOf
     simp only [List.filter_cons]
     by_cases heq : w=u
     · subst heq; simp [Nat.add_mul]
     · simp [heq]
   rw [boxSum_congr k hstep,boxSum_add,ih hrest]
   have hunit : boxSum k (fun u=>if w=u then val u else 0)=val w:=by
     have hnd : (box k).Nodup:=by
       have nodup_map : ∀ {α β : Type} {f : α → β} {xs : List α},
           (∀ a b,f a=f b→ a=b)→ xs.Nodup→ (xs.map f).Nodup:=by
         intro α β f xs hinj hxs
         induction xs with
         | nil=>exact List.nodup_nil
         | cons a xs ihx =>
           obtain ⟨hanot,hndxs⟩:=List.nodup_cons.mp hxs
           refine List.nodup_cons.mpr ⟨?_,ihx hndxs⟩
           intro hmem
           obtain ⟨b,hb,hab⟩:=List.mem_map.mp hmem
           exact hanot (hinj b a hab ▸ hb)
       have nodup_append : ∀ {α : Type} {xs ys : List α},
           xs.Nodup→ ys.Nodup→ (∀ a ∈ xs,a ∉ ys)→ (xs ++ ys).Nodup:=by
         intro α xs ys hxs hys hdisj
         induction xs with
         | nil=>simpa using hys
         | cons a xs ihx =>
           obtain ⟨hanot,hndxs⟩:=List.nodup_cons.mp hxs
           refine List.nodup_cons.mpr ⟨?_,ihx hndxs (fun b hb=>hdisj b (List.mem_cons_of_mem a hb))⟩
           intro hmem
           rcases List.mem_append.mp hmem with h1 | h2
           · exact hanot h1
           · exact hdisj a List.mem_cons_self h2
       have aux : ∀ n,(box n).Nodup:=by
         intro n
         induction n with
         | zero=>exact nodup_map (fun _ _ h=>by simpa using h) (List.nodup_range (n:=11))
         | succ n ihn =>
           have hfm : ∀ (ds : List Nat),ds.Nodup→
               (ds.flatMap (fun d=>(box n).map (fun rest=>d :: rest))).Nodup:=by
             intro ds hds
             induction ds with
             | nil=>exact List.nodup_nil
             | cons d ds ihd =>
               obtain ⟨hdnot,hndds⟩:=List.nodup_cons.mp hds
               rw [List.flatMap_cons]
               refine nodup_append (nodup_map (fun _ _ h=>by simpa using h) ihn) (ihd hndds) ?_
               intro u hu1 hu2
               obtain ⟨_,_,rfl⟩:=List.mem_map.mp hu1
               obtain ⟨d',hd',hu2'⟩:=List.mem_flatMap.mp hu2
               obtain ⟨_,_,heq⟩:=List.mem_map.mp hu2'
               exact hdnot ((List.cons.inj heq).1 ▸ hd')
           exact hfm (List.range 11) (List.nodup_range (n:=11))
       exact aux k
     have hmem : w ∈ box k:=(mem_box_iff k w).mpr hw
     have hgen : ∀ (xs : List (List Nat)),xs.Nodup→
         (xs.map fun u=>if w=u then val u else 0).sum=if w ∈ xs then val w else 0:=by
       intro xs hnd'
       induction xs with
       | nil=>simp
       | cons x xs ihx =>
         obtain ⟨hxnot,hndxs⟩:=List.nodup_cons.mp hnd'
         simp only [List.map_cons,List.sum_cons,ihx hndxs]
         by_cases hxw : w=x
         · subst hxw; simp [hxnot]
         · simp [hxw]
     rw [boxSum,hgen (box k) hnd,if_pos hmem]
   rw [hunit]
   simp only [List.map_cons,List.sum_cons]
   omega
theorem sum_book_eq_boxSum (g : Fin 2) (k : Nat) (idxs : List Nat)
  (hlen : idxs.length=k + 1) (hidx : ∀ i ∈ idxs,i < 6) (val : List Nat→ Nat) :
  ((List.finRange 3264).map fun x=>val (proj idxs (rootWord g.val x.val))).sum =
   boxSum k (fun u=>histOf ((bookList g).map (proj idxs)) u * val u):=by
 have hws_valid : ∀ w ∈ (bookList g).map (proj idxs),ValidCoord k w:=by
  intro w hw
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
  obtain ⟨_,_,hbd⟩:=bookList_mem_spec hr
  exact validCoord_proj k idxs r hlen hidx hbd
 rw [boxSum_mul_histOf k _ hws_valid val,bookList_eq,List.map_map,List.map_map]
 rfl
theorem zeroAbove16_histOf_proj (g : Fin 2) (k : Nat) (idxs : List Nat)
   (hnd : idxs.Nodup) (hidx : ∀ i ∈ idxs,i < 6) :
   ZeroAbove 17 k (histOf ((bookList g).map (proj idxs))):=by
 intro u _ hgt
 unfold histOf
 have hfalse : ∀ w ∈ (bookList g).map (proj idxs),(w == u)=false:=by
   intro w hw
   obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
   obtain ⟨hrlen,hrsum,_⟩:=bookList_mem_spec hr
   have hle:=sum_proj_le_sum idxs r hnd (fun i hi=>by rw [hrlen]; exact hidx i hi)
   apply beq_false_of_ne
   intro heq
   rw [heq] at hle
   omega
 have aux : ∀ (xs : List (List Nat)),(∀ w ∈ xs,(w == u)=false)→ (xs.filter (· == u)).length=0:=by
   intro xs hxs
   induction xs with
   | nil=>rfl
   | cons a xs ih =>
     simp only [List.filter_cons,hxs a List.mem_cons_self]
     exact ih fun y hy=>hxs y (List.mem_cons_of_mem a hy)
 exact aux _ hfalse
theorem boxSum_histOf_proj (g : Fin 2) (k : Nat) (idxs : List Nat)
  (hlen : idxs.length=k + 1) (hidx : ∀ i ∈ idxs,i < 6) :
  boxSum k (histOf ((bookList g).map (proj idxs)))=3264:=by
 let ws:=(bookList g).map (proj idxs)
 have hws_valid : ∀ w ∈ ws,ValidCoord k w:=by
  intro w hw
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
  obtain ⟨_,_,hbd⟩:=bookList_mem_spec hr
  exact validCoord_proj k idxs r hlen hidx hbd
 have h:=boxSum_filter_eq k ws hws_valid (fun _=>true)
 have hft : ws.filter (fun _=>true)=ws:=by
  induction ws with | nil=>rfl | cons _ _ ih=>simp [ih]
 have h1 : boxSum k (histOf ws)=ws.length:=by
  have h' : boxSum k (fun u => (ws.filter (fun w => w == u)).length) = ws.length := by
   simpa [hft] using h
  exact h'
 rw [h1]
 simp [ws,bookList_length]
def beqTree : (k : Nat)→ DTree k→ DTree k→ Bool
 | 0,a,b=>a == b
 | _ + 1,none,none=>true
 | _ + 1,none,some _=>false
 | _ + 1,some _,none=>false
 | k + 1,some c1,some c2 =>
   beqTree k c1.v0 c2.v0 && beqTree k c1.v1 c2.v1 && beqTree k c1.v2 c2.v2 &&
   beqTree k c1.v3 c2.v3 && beqTree k c1.v4 c2.v4 && beqTree k c1.v5 c2.v5 &&
   beqTree k c1.v6 c2.v6 && beqTree k c1.v7 c2.v7 && beqTree k c1.v8 c2.v8 &&
   beqTree k c1.v9 c2.v9 && beqTree k c1.v10 c2.v10
theorem beqTree_eq : ∀ (k : Nat) (t1 t2 : DTree k),beqTree k t1 t2=true→ t1=t2
 | 0,a,b,h=>beq_iff_eq.mp h
 | _ + 1,none,none,_=>rfl
 | _ + 1,none,some _,h=>by simp [beqTree] at h
 | _ + 1,some _,none,h=>by simp [beqTree] at h
 | k + 1,some ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩,
     some ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩,h=>by
  simp only [beqTree,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
  rw [beqTree_eq k _ _ h0,beqTree_eq k _ _ h1,beqTree_eq k _ _ h2,beqTree_eq k _ _ h3,
    beqTree_eq k _ _ h4,beqTree_eq k _ _ h5,beqTree_eq k _ _ h6,beqTree_eq k _ _ h7,
    beqTree_eq k _ _ h8,beqTree_eq k _ _ h9,beqTree_eq k _ _ h10]
def childTree : {k : Nat}→ DTree (k + 1)→ Nat→ DTree k
  | k,none,_=>zeroTree k
  | _,some cs,d=>cs.get d
theorem lookupTree_zeroTree : ∀ (k : Nat) (u : List Nat),lookupTree (zeroTree k) u=0
 | 0,[d]=>by
  unfold zeroTree lookupTree unpack
  rw [Nat.zero_div,Nat.zero_mod]
 | 0,[]=>rfl
 | 0,_ :: _ :: _=>rfl
 | _ + 1,_=>rfl
theorem lookupTree_childTree {k : Nat} (t : DTree (k + 1)) (d : Nat) (ds : List Nat) :
    lookupTree (childTree t d) ds=lookupTree t (d :: ds):=by
  cases t with
  | none=>exact lookupTree_zeroTree k ds
  | some cs=>rfl
def lookupLeaf : {k : Nat}→ DTree k→ List Nat→ Nat
  | 0,v,_=>v
  | _ + 1,none,_=>0
  | _ + 1,some cs,d :: ds=>lookupLeaf (cs.get d) ds
  | _ + 1,some _,[]=>0
theorem lookupLeaf_zeroTree : ∀ (k : Nat) (u : List Nat),lookupLeaf (zeroTree k) u=0
 | 0,_=>rfl
 | _ + 1,_=>rfl
theorem lookupLeaf_childTree {k : Nat} (t : DTree (k + 1)) (d : Nat) (ds : List Nat) :
    lookupLeaf (childTree t d) ds=lookupLeaf t (d :: ds):=by
  cases t with
  | none=>exact lookupLeaf_zeroTree k ds
  | some _=>rfl
theorem lookupTree_eq_unpack_lookupLeaf : ∀ {k : Nat} (t : DTree k) (u : List Nat) (e : Nat),
    u.length=k→ lookupTree t (u ++ [e])=unpack (lookupLeaf t u) e
  | 0,v,[],e,_=>rfl
  | 0,_,_ :: _,_,h=>by simp at h
  | k + 1,none,u,e,_=>by
    simp only [lookupTree,lookupLeaf,unpack,Nat.zero_div,Nat.zero_mod]
  | k + 1,some cs,[],_,h=>by simp at h
  | k + 1,some cs,d :: ds,e,h =>
    lookupTree_eq_unpack_lookupLeaf (cs.get d) ds e (by simpa using h)
def allLeaves : (k : Nat)→ (Nat→ Bool)→ DTree k→ Bool
 | 0,P,v=>P v
 | _ + 1,_,none=>true
 | k + 1,P,some cs =>
   allLeaves k P cs.v0 && allLeaves k P cs.v1 && allLeaves k P cs.v2 &&
   allLeaves k P cs.v3 && allLeaves k P cs.v4 && allLeaves k P cs.v5 &&
   allLeaves k P cs.v6 && allLeaves k P cs.v7 && allLeaves k P cs.v8 &&
   allLeaves k P cs.v9 && allLeaves k P cs.v10
theorem allLeaves_child {k : Nat} {P : Nat→ Bool} (hP0 : P 0=true) {t : DTree (k + 1)}
    (ht : allLeaves (k + 1) P t=true) {d : Nat} (hd : d ≤ 10) :
    allLeaves k P (childTree t d)=true:=by
  cases t with
  | none =>
    cases k with
    | zero=>exact hP0
    | succ _=>rfl
  | some cs =>
    simp only [allLeaves,Bool.and_eq_true] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
    have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
        d=6∨d=7∨d=8∨d=9∨d=10:=by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
theorem allLeaves_lookupLeaf : ∀ {k : Nat} {P : Nat→ Bool} (_ : P 0=true) {t : DTree k},
    allLeaves k P t=true→ ∀ u : List Nat,u.length=k→ (∀ x ∈ u,x ≤ 10)→
      P (lookupLeaf t u)=true
  | 0,_,_,v,hv,[],_,_=>hv
  | 0,_,_,_,_,_ :: _,hlen,_=>by simp at hlen
  | k + 1,P,hP0,t,ht,d :: ds,hlen,hbd=>by
    rw [← lookupLeaf_childTree]
    exact allLeaves_lookupLeaf hP0
      (allLeaves_child hP0 ht (hbd d List.mem_cons_self))
      ds (by simpa using hlen) (fun x hx=>hbd x (List.mem_cons_of_mem d hx))
  | _ + 1,_,_,_,_,[],hlen,_=>by simp at hlen
theorem pack_unpack_of_lt_B11 {x : Nat} (hx : x < B11) :
    Pack (fun d=>unpack x d)=x:=by
  simp only [Pack,unpack,powB,B,B11] at *
  omega
theorem sem_lookupTree_of_allLeaves_lt_B11 : ∀ {k : Nat} {t : DTree k},
    allLeaves k (fun v=>decide (v < B11)) t=true→ Sem t (lookupTree t)
  | 0,v,hv=>by
    have hlt : v < B11:=of_decide_eq_true hv
    refine ⟨fun d _=>Nat.mod_lt _ (by decide),(pack_unpack_of_lt_B11 hlt).symm⟩
  | k + 1,none,_=>fun _ _ _ _=>rfl
  | k + 1,some cs,hcs=>by
    intro d hd
    have hchild:=allLeaves_child (k:=k) (P:=fun v=>decide (v < B11)) (by decide) hcs hd
    exact sem_lookupTree_of_allLeaves_lt_B11 hchild
def pack5 (a b c d e : Nat) : Nat :=
 (((a * 11 + b) * 11 + c) * 11 + d) * 11 + e
def pack5List (u : List Nat) : Nat :=
 pack5 (u.getD 0 0) (u.getD 1 0) (u.getD 2 0) (u.getD 3 0) (u.getD 4 0)
theorem pack5_inj {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : Nat}
    (_ha1 : a1 ≤ 10) (hb1 : b1 ≤ 10) (hc1 : c1 ≤ 10) (hd1 : d1 ≤ 10) (he1 : e1 ≤ 10)
    (_ha2 : a2 ≤ 10) (hb2 : b2 ≤ 10) (hc2 : c2 ≤ 10) (hd2 : d2 ≤ 10) (he2 : e2 ≤ 10)
    (h : pack5 a1 b1 c1 d1 e1=pack5 a2 b2 c2 d2 e2) :
    a1=a2∧b1=b2∧c1=c2∧d1=d2∧e1=e2:=by
  unfold pack5 at h
  omega
theorem pack5List_inj {u v : List Nat} (hu : ValidCoord 4 u) (hv : ValidCoord 4 v)
    (h : pack5List u=pack5List v) : u=v:=by
  rcases hu with ⟨hul,hub⟩
  rcases hv with ⟨hvl,hvb⟩
  rcases u with _ | ⟨a1,_ | ⟨b1,_ | ⟨c1,_ | ⟨d1,_ | ⟨e1,_ | _⟩⟩⟩⟩⟩ <;> simp at hul
  rcases v with _ | ⟨a2,_ | ⟨b2,_ | ⟨c2,_ | ⟨d2,_ | ⟨e2,_ | _⟩⟩⟩⟩⟩ <;> simp at hvl
  simp only [pack5List,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some] at h
  have h1:=pack5_inj
    (hub a1 (by simp)) (hub b1 (by simp)) (hub c1 (by simp)) (hub d1 (by simp)) (hub e1 (by simp))
    (hvb a2 (by simp)) (hvb b2 (by simp)) (hvb c2 (by simp)) (hvb d2 (by simp)) (hvb e2 (by simp)) h
  rcases h1 with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl
def goRangeNat (hi : Nat) (f : Nat→ List Nat→ List Nat) (acc : List Nat) : List Nat :=
 match hi with
 | 0=>f 0 acc
 | n + 1=>goRangeNat n f (f (n + 1) acc)
theorem goRangeNat_map (hi : Nat) (f : Nat→ List (List Nat)→ List (List Nat))
  (g : Nat→ List Nat→ List Nat) (φ : List Nat→ Nat)
  (h : ∀ j ≤ hi,∀ acc,(f j acc).map φ = g j (acc.map φ)) (acc : List (List Nat)) :
  (goRange hi f acc).map φ = goRangeNat hi g (acc.map φ):=by
 induction hi generalizing acc with
 | zero=>exact h 0 (Nat.le_refl 0) acc
 | succ n ih =>
  simp only [goRange,goRangeNat]
  rw [ih (fun j hj=>h j (by omega)) (f (n + 1) acc),h (n + 1) (Nat.le_refl _) acc]
theorem pickSorted_map {α β : Type} (n : Nat) (φ : α → β) :
    ∀ (xs : List α) (r idx : Nat),
      (pickSorted n r idx xs).map φ = pickSorted n r idx (xs.map φ)
  | [],_,_=>rfl
  | x :: xs,r,idx=>by
    simp only [pickSorted,List.map_cons]
    split
    · split
      · simp only [List.map_cons,pickSorted_map n φ xs (r + 1) (idx + 1)]
      · exact pickSorted_map n φ xs r (idx + 1)
    · rfl
def fastRootFullPacked (g : Nat) : List Nat :=
 goRangeNat 5 (fun a acc =>
  let s1:=15 - a
  goRangeNat (min 7 s1) (fun b acc =>
   let s2:=s1 - b
   goRangeNat (min 8 s2) (fun c acc =>
    let s3:=s2 - c
    goRangeNat (min 9 s3) (fun d acc =>
     let s4:=s3 - d
     goRangeNat (min 9 s4) (fun e acc =>
      let f:=s4 - e
      if f ≤ 9 && (b + d + f) % 2 == g % 2 then pack5 a b c d e :: acc else acc) acc) acc) acc) acc) []
def fastBookPacked (g : Fin 2) : List Nat :=
 pickSorted (if g.val=0 then 5745 else 5754) 0 0 (fastRootFullPacked g.val)
theorem fastRootFullPacked_eq (g : Nat) :
  (fastRootFull g).map (fun w=>pack5List (proj [0,1,2,3,4] w))=fastRootFullPacked g:=by
 unfold fastRootFull fastRootFullPacked
 refine goRangeNat_map 5 _ _ _ (fun a _ acc1 => ?_) []
 refine goRangeNat_map _ _ _ _ (fun b _ acc2 => ?_) acc1
 refine goRangeNat_map _ _ _ _ (fun c _ acc3 => ?_) acc2
 refine goRangeNat_map _ _ _ _ (fun d _ acc4 => ?_) acc3
 refine goRangeNat_map _ _ _ _ (fun e _ acc5 => ?_) acc4
 dsimp only
 split <;> rfl
theorem fastBookPacked_eq (g : Fin 2) :
  fastBookPacked g=(bookList g).map (fun w=>pack5List (proj [0,1,2,3,4] w)):=by
 rw [← fastBook_eq]
 unfold fastBookPacked fastBook
 rw [← fastRootFullPacked_eq,pickSorted_map]
def is01Leaf (v : Nat) : Bool :=
 decide (v < B11) &&
 (v % B < 2) &&
 ((v / powB 1) % B < 2) &&
 ((v / powB 2) % B < 2) &&
 ((v / powB 3) % B < 2) &&
 ((v / powB 4) % B < 2) &&
 ((v / powB 5) % B < 2) &&
 ((v / powB 6) % B < 2) &&
 ((v / powB 7) % B < 2) &&
 ((v / powB 8) % B < 2) &&
 ((v / powB 9) % B < 2) &&
 ((v / powB 10) % B < 2)
theorem is01Leaf_spec {v : Nat} (hv : is01Leaf v=true) :
    v < B11 ∧ ∀ e ≤ 10,unpack v e ≤ 1:=by
  simp only [is01Leaf,Bool.and_eq_true,decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
  refine ⟨hB,fun e he => ?_⟩
  have hc : e=0∨e=1∨e=2∨e=3∨e=4∨e=5 ∨
      e=6∨e=7∨e=8∨e=9∨e=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold unpack; simp only [powB,Nat.div_one] at *; omega)
def flatLeaf (base v : Nat) (acc : List Nat) : List Nat :=
 let acc:=if (v / powB 10) % B == 1 then (base + 10) :: acc else acc
 let acc:=if (v / powB 9) % B == 1 then (base + 9) :: acc else acc
 let acc:=if (v / powB 8) % B == 1 then (base + 8) :: acc else acc
 let acc:=if (v / powB 7) % B == 1 then (base + 7) :: acc else acc
 let acc:=if (v / powB 6) % B == 1 then (base + 6) :: acc else acc
 let acc:=if (v / powB 5) % B == 1 then (base + 5) :: acc else acc
 let acc:=if (v / powB 4) % B == 1 then (base + 4) :: acc else acc
 let acc:=if (v / powB 3) % B == 1 then (base + 3) :: acc else acc
 let acc:=if (v / powB 2) % B == 1 then (base + 2) :: acc else acc
 let acc:=if (v / powB 1) % B == 1 then (base + 1) :: acc else acc
 if v % B == 1 then base :: acc else acc
def flatTree : (k : Nat)→ DTree k→ Nat→ List Nat→ List Nat
 | 0,v,base,acc=>flatLeaf (base * 11) v acc
 | _ + 1,none,_,acc=>acc
 | k + 1,some cs,base,acc =>
   let b:=base * 11
   let acc:=flatTree k cs.v10 (b + 10) acc
   let acc:=flatTree k cs.v9 (b + 9) acc
   let acc:=flatTree k cs.v8 (b + 8) acc
   let acc:=flatTree k cs.v7 (b + 7) acc
   let acc:=flatTree k cs.v6 (b + 6) acc
   let acc:=flatTree k cs.v5 (b + 5) acc
   let acc:=flatTree k cs.v4 (b + 4) acc
   let acc:=flatTree k cs.v3 (b + 3) acc
   let acc:=flatTree k cs.v2 (b + 2) acc
   let acc:=flatTree k cs.v1 (b + 1) acc
   flatTree k cs.v0 b acc
def flat4 (t : DTree 4) : List Nat:=flatTree 4 t 0 []
def beqList : List Nat→ List Nat→ Bool
 | [],[]=>true
 | a :: as,b :: bs=>(a == b) && beqList as bs
 | _,_=>false
theorem beqList_eq : ∀ (xs ys : List Nat),beqList xs ys=true→ xs=ys
 | [],[],_=>rfl
 | a :: as,b :: bs,h=>by
  simp only [beqList,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1,beqList_eq as bs h.2]
 | [],_ :: _,h=>by simp [beqList] at h
 | _ :: _,[],h=>by simp [beqList] at h
private def baseList : Nat→ List Nat→ Nat
 | base,[]=>base
 | base,d :: ds=>baseList (base * 11 + d) ds
private theorem baseList_pack5 (a b c d e : Nat) :
  baseList 0 [a,b,c,d,e]=pack5 a b c d e:=by
 simp [baseList,pack5]
private theorem flatLeaf_count (base v p : Nat) (hv : ∀ e ≤ 10,unpack v e ≤ 1) (acc : List Nat) :
   ((flatLeaf base v acc).filter (· == p)).length =
     (if base ≤ p∧p < base + 11 then unpack v (p - base) else 0) +
     (acc.filter (· == p)).length:=by
 have hstep : ∀ (j : Nat) (xs : List Nat),j ≤ 10→
     ((if unpack v j == 1 then (base + j) :: xs else xs).filter (· == p)).length =
       (if p=base + j then unpack v j else 0) + (xs.filter (· == p)).length:=by
   intro j xs hj
   have hle:=hv j hj
   have hcases : unpack v j=0∨unpack v j=1:=by omega
   rcases hcases with h0 | h1
   · simp [h0]
   · simp only [h1,beq_self_eq_true,↓reduceIte,List.filter_cons]
     by_cases heq : base + j=p
     · subst heq; simp; omega
     · have hne : p ≠ base + j:=fun e=>heq e.symm
       simp [heq,hne]
 unfold flatLeaf
 have h10 : ∀ xs,((if (v / powB 10) % B == 1 then (base + 10) :: xs else xs).filter (· == p)).length =
     (if p=base + 10 then unpack v 10 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 10 xs (by decide)
 have h9 : ∀ xs,((if (v / powB 9) % B == 1 then (base + 9) :: xs else xs).filter (· == p)).length =
     (if p=base + 9 then unpack v 9 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 9 xs (by decide)
 have h8 : ∀ xs,((if (v / powB 8) % B == 1 then (base + 8) :: xs else xs).filter (· == p)).length =
     (if p=base + 8 then unpack v 8 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 8 xs (by decide)
 have h7 : ∀ xs,((if (v / powB 7) % B == 1 then (base + 7) :: xs else xs).filter (· == p)).length =
     (if p=base + 7 then unpack v 7 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 7 xs (by decide)
 have h6 : ∀ xs,((if (v / powB 6) % B == 1 then (base + 6) :: xs else xs).filter (· == p)).length =
     (if p=base + 6 then unpack v 6 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 6 xs (by decide)
 have h5 : ∀ xs,((if (v / powB 5) % B == 1 then (base + 5) :: xs else xs).filter (· == p)).length =
     (if p=base + 5 then unpack v 5 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 5 xs (by decide)
 have h4 : ∀ xs,((if (v / powB 4) % B == 1 then (base + 4) :: xs else xs).filter (· == p)).length =
     (if p=base + 4 then unpack v 4 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 4 xs (by decide)
 have h3 : ∀ xs,((if (v / powB 3) % B == 1 then (base + 3) :: xs else xs).filter (· == p)).length =
     (if p=base + 3 then unpack v 3 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 3 xs (by decide)
 have h2 : ∀ xs,((if (v / powB 2) % B == 1 then (base + 2) :: xs else xs).filter (· == p)).length =
     (if p=base + 2 then unpack v 2 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 2 xs (by decide)
 have h1 : ∀ xs,((if (v / powB 1) % B == 1 then (base + 1) :: xs else xs).filter (· == p)).length =
     (if p=base + 1 then unpack v 1 else 0) + (xs.filter (· == p)).length:=fun xs =>
   hstep 1 xs (by decide)
 have h0 : ∀ xs,((if v % B == 1 then base :: xs else xs).filter (· == p)).length =
     (if p=base + 0 then unpack v 0 else 0) + (xs.filter (· == p)).length:=fun xs=>by
   simpa [unpack,powB] using hstep 0 xs (by decide)
 dsimp only
 rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
 by_cases hrange : base ≤ p∧p < base + 11
 · rw [if_pos hrange]
   have hc : p - base=0∨p - base=1∨p - base=2∨p - base=3∨p - base=4 ∨
       p - base=5∨p - base=6∨p - base=7∨p - base=8∨p - base=9∨p - base=10:=by omega
   rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> (
     have hp : p=base + (p - base):=by omega
     rw [h] at hp ⊢
     subst hp
     simp only [Nat.add_zero,↓reduceIte]
     repeat (first | rw [if_pos rfl] | rw [if_neg (by omega)])
     omega)
 · rw [if_neg hrange]
   repeat (rw [if_neg (by omega)])
   omega
private theorem flatTree_count : ∀ (k : Nat) (t : DTree k) (base : Nat) (acc : List Nat) (u : List Nat),
   allLeaves k is01Leaf t=true→ ValidCoord k u→
   ∀ base' : Nat,
     ((flatTree k t base acc).filter (· == baseList base' u)).length =
       (if base' = base then lookupTree t u else 0) + (acc.filter (· == baseList base' u)).length
 | 0, v, base, acc, u, hv, hu, base' => by
   obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff u).mp hu
   have ⟨_,h01⟩:=is01Leaf_spec hv
   change ((flatLeaf (base * 11) v acc).filter (· == base' * 11 + e)).length =
     (if base' = base then unpack v e else 0) + (acc.filter (· == base' * 11 + e)).length
   rw [flatLeaf_count (base * 11) v (base' * 11 + e) h01 acc]
   by_cases hbb : base' = base
   · subst hbb
     rw [if_pos rfl,if_pos (by omega)]
     have hsub : base' * 11 + e - base' * 11 = e := by omega
     rw [hsub]
   · rw [if_neg hbb,if_neg (by omega)]
 | k + 1, none, base, acc, u, _, _, base' => by
   simp [flatTree,lookupTree]
 | k + 1, some cs, base, acc, u, hcs, hu, base' => by
   obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
   have hP0 : is01Leaf 0=true:=by decide
   have hch : ∀ j ≤ 10,allLeaves k is01Leaf (cs.get j)=true :=
     fun j hj=>allLeaves_child hP0 hcs hj
   simp only [flatTree,baseList]
   rw [flatTree_count k cs.v0 (base * 11) _ ds (hch 0 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v1 (base * 11 + 1) _ ds (hch 1 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v2 (base * 11 + 2) _ ds (hch 2 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v3 (base * 11 + 3) _ ds (hch 3 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v4 (base * 11 + 4) _ ds (hch 4 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v5 (base * 11 + 5) _ ds (hch 5 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v6 (base * 11 + 6) _ ds (hch 6 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v7 (base * 11 + 7) _ ds (hch 7 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v8 (base * 11 + 8) _ ds (hch 8 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v9 (base * 11 + 9) _ ds (hch 9 (by decide)) hds (base' * 11 + d),
       flatTree_count k cs.v10 (base * 11 + 10) _ ds (hch 10 (by decide)) hds (base' * 11 + d)]
   by_cases hbb : base' = base
   · subst hbb
     rw [if_pos rfl]
     have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
         d=6∨d=7∨d=8∨d=9∨d=10:=by omega
     rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       (simp only [lookupTree,Vec11.get,Nat.add_zero,↓reduceIte];
        repeat (first | rw [if_pos rfl] | rw [if_neg (by omega)]);
        omega)
   · rw [if_neg hbb]
     repeat (rw [if_neg (by omega)])
     omega
theorem sem_of_flat4_eq (g : Fin 2) (t : DTree 4)
   (h01 : allLeaves 4 is01Leaf t=true)
   (heq : beqList (fastBookPacked g) (flat4 t)=true) :
   Sem t (histOf ((bookList g).map (proj [0,1,2,3,4]))):=by
 have hflat : fastBookPacked g=flat4 t:=beqList_eq _ _ heq
 have hB11 : allLeaves 4 (fun v=>decide (v < B11)) t=true:=by
   have aux : ∀ (k : Nat) (tr : DTree k),allLeaves k is01Leaf tr=true→
       allLeaves k (fun v=>decide (v < B11)) tr=true:=by
     intro k tr
     induction k with
     | zero =>
       intro h; exact decide_eq_true (is01Leaf_spec h).1
     | succ k ih =>
       cases tr with
       | none=>intro _; rfl
       | some cs =>
         intro h
         simp only [allLeaves,Bool.and_eq_true] at h ⊢
         rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
         exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ih _ h0,ih _ h1⟩,ih _ h2⟩,ih _ h3⟩,ih _ h4⟩,ih _ h5⟩,
           ih _ h6⟩,ih _ h7⟩,ih _ h8⟩,ih _ h9⟩,ih _ h10⟩
   exact aux 4 t h01
 refine sem_congr (sem_lookupTree_of_allLeaves_lt_B11 hB11) fun u hu => ?_
 have hcnt:=flatTree_count 4 t 0 [] u h01 hu 0
 simp only [List.filter_nil,List.length_nil,Nat.add_zero,if_true] at hcnt
 have hbase : baseList 0 u=pack5List u:=by
   rcases hu with ⟨hul,_⟩
   rcases u with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | _⟩⟩⟩⟩⟩ <;> simp at hul
   exact baseList_pack5 a b c d e
 rw [hbase] at hcnt
 change lookupTree t u=(((bookList g).map (proj [0,1,2,3,4])).filter (· == u)).length
 rw [← hcnt]
 change ((flat4 t).filter (· == pack5List u)).length=_
 rw [← hflat,fastBookPacked_eq]
 have hmap : ((bookList g).map fun w=>pack5List (proj [0,1,2,3,4] w)) =
     ((bookList g).map (proj [0,1,2,3,4])).map pack5List:=by
   rw [List.map_map]; rfl
 rw [hmap,list_filter_map,List.length_map]
 congr 1
 apply List.filter_congr
 intro v hv
 obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv
 obtain ⟨_,_,hbd⟩:=bookList_mem_spec hw
 have hvv : ValidCoord 4 (proj [0,1,2,3,4] w) :=
   validCoord_proj 4 [0,1,2,3,4] w rfl (by decide) hbd
 by_cases hvu : proj [0,1,2,3,4] w=u
 · subst hvu; simp
 · have hne : pack5List (proj [0,1,2,3,4] w) ≠ pack5List u :=
     fun he=>hvu (pack5List_inj hvv hu he)
   rw [beq_false_of_ne hne,beq_false_of_ne hvu]
def treeSum : (k : Nat)→ DTree k→ Nat
 | 0,v=>sumLeaf v
 | _ + 1,none=>0
 | k + 1,some cs =>
   treeSum k cs.v0 + treeSum k cs.v1 + treeSum k cs.v2 + treeSum k cs.v3 +
   treeSum k cs.v4 + treeSum k cs.v5 + treeSum k cs.v6 + treeSum k cs.v7 +
   treeSum k cs.v8 + treeSum k cs.v9 + treeSum k cs.v10
theorem treeSum_eq_boxSum : ∀ (k : Nat) (t : DTree k),
  allLeaves k is01Leaf t=true→ treeSum k t=boxSum k (lookupTree t)
 | 0,v,hv=>by
  have ⟨hB,h01⟩:=is01Leaf_spec hv
  rw [treeSum,boxSum_zero]
  have hs : sum11 (fun d=>unpack v d) < B:=by
   unfold sum11 B
   dsimp only
   have:=h01 0 (by decide); have:=h01 1 (by decide); have:=h01 2 (by decide)
   have:=h01 3 (by decide); have:=h01 4 (by decide); have:=h01 5 (by decide)
   have:=h01 6 (by decide); have:=h01 7 (by decide); have:=h01 8 (by decide)
   have:=h01 9 (by decide); have:=h01 10 (by decide)
   omega
  have hp:=pack_unpack_of_lt_B11 hB
  have hsp:=sumLeaf_pack (fun d=>unpack v d) hs
  rw [hp] at hsp
  exact hsp
 | k + 1,none,_=>by
  rw [treeSum]
  symm
  exact (boxSum_congr (k + 1) fun u hu=>by
   obtain ⟨d,ds,_,_,rfl⟩:=(validCoord_succ_iff k u).mp hu; rfl).trans (boxSum_zero_fn (k + 1))
 | k + 1,some cs,hcs=>by
  have hP0 : is01Leaf 0=true:=by decide
  rw [treeSum,boxSum_succ]
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,Nat.zero_add,Nat.add_zero]
  have hc : ∀ j ≤ 10,treeSum k (cs.get j)=boxSum k (lookupTree (cs.get j)) :=
   fun j hj=>treeSum_eq_boxSum k (cs.get j) (allLeaves_child hP0 hcs hj)
  have e0:=hc 0 (by decide); have e1:=hc 1 (by decide); have e2:=hc 2 (by decide)
  have e3:=hc 3 (by decide); have e4:=hc 4 (by decide); have e5:=hc 5 (by decide)
  have e6:=hc 6 (by decide); have e7:=hc 7 (by decide); have e8:=hc 8 (by decide)
  have e9:=hc 9 (by decide); have e10:=hc 10 (by decide)
  simp only [Vec11.get] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  change treeSum k cs.v0 + treeSum k cs.v1 + treeSum k cs.v2 + treeSum k cs.v3 +
   treeSum k cs.v4 + treeSum k cs.v5 + treeSum k cs.v6 + treeSum k cs.v7 +
   treeSum k cs.v8 + treeSum k cs.v9 + treeSum k cs.v10 =
   boxSum k (lookupTree cs.v0) + boxSum k (lookupTree cs.v1) + boxSum k (lookupTree cs.v2) +
   boxSum k (lookupTree cs.v3) + boxSum k (lookupTree cs.v4) + boxSum k (lookupTree cs.v5) +
   boxSum k (lookupTree cs.v6) + boxSum k (lookupTree cs.v7) + boxSum k (lookupTree cs.v8) +
   boxSum k (lookupTree cs.v9) + boxSum k (lookupTree cs.v10)
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
theorem eq_of_le_of_boxSum_eq (k : Nat) {f g : List Nat→ Nat}
    (hle : ∀ u,ValidCoord k u→ f u ≤ g u) (hsum : boxSum k f=boxSum k g) :
    ∀ u,ValidCoord k u→ f u=g u:=by
  have aux : ∀ (xs : List (List Nat)),(∀ u ∈ xs,f u ≤ g u)→
      (xs.map f).sum=(xs.map g).sum→ ∀ u ∈ xs,f u=g u:=by
    intro xs h1 h2
    induction xs with
    | nil=>intro _ h; cases h
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons] at h2
      have hx:=h1 x List.mem_cons_self
      have hxs : ∀ y ∈ xs,f y ≤ g y:=fun y hy=>h1 y (List.mem_cons_of_mem x hy)
      have hrest_le : (xs.map f).sum ≤ (xs.map g).sum:=by
        clear h2 ih h1 hx x
        induction xs with
        | nil=>exact Nat.le_refl 0
        | cons a xs iha =>
          simp only [List.map_cons,List.sum_cons]
          exact Nat.add_le_add (hxs a List.mem_cons_self) (iha fun y hy=>hxs y (List.mem_cons_of_mem a hy))
      have hxeq : f x=g x:=by omega
      have hseq : (xs.map f).sum=(xs.map g).sum:=by omega
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hxeq
      · exact ih hxs hseq u hmem
  intro u hu
  exact aux (box k) (fun v hv=>hle v ((mem_box_iff k v).mp hv)) hsum u ((mem_box_iff k u).mpr hu)
def permCoords (j a b c d e : Nat) : List Nat :=
 dropCoord j [a,b,c,d,e,15 - (a + b + c + d + e)]
def all11 (p : Nat→ Bool) : Bool :=
 p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9 && p 10
theorem all11_spec {p : Nat→ Bool} (h : all11 p=true) : ∀ d ≤ 10,p d=true:=by
  simp only [all11,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
  intro d hd
  match d with
  | 0=>exact h0 | 1=>exact h1 | 2=>exact h2 | 3=>exact h3 | 4=>exact h4
  | 5=>exact h5 | 6=>exact h6 | 7=>exact h7 | 8=>exact h8 | 9=>exact h9
  | 10=>exact h10 | _ + 11=>omega
def checkPermPost : (r : Nat)→ Nat→ DTree r→ DTree (r + 1)→ Bool
 | 0,sum,v,hj =>
   if v == 0 then true
   else all11 fun e =>
    if unpack v e == 1 then
     let s:=sum + e
     decide (s ≤ 15) && decide (15 - s ≤ 10) && (unpack (childTree hj e) (15 - s) == 1)
    else true
 | _ + 1,_,none,_=>true
 | r + 1,sum,some cs,hj =>
   all11 fun d=>checkPermPost r (sum + d) (cs.get d) (childTree hj d)
def checkPermPre : (r j : Nat)→ Nat→ DTree r→ DTree r→ Bool
 | 0,_,sum,v,w =>
   if v == 0 then true
   else all11 fun e =>
    if unpack v e == 1 then
     let s:=sum + e
     decide (s ≤ 15) && decide (15 - s ≤ 10) && (unpack w (15 - s) == 1)
    else true
 | _ + 1,_,_,none,_=>true
 | r + 1,0,sum,some cs,hj =>
   all11 fun d=>checkPermPost r (sum + d) (cs.get d) hj
 | r + 1,j + 1,sum,some cs,hj =>
   all11 fun d=>checkPermPre r j (sum + d) (cs.get d) (childTree hj d)
def checkPermJ (j : Nat) (h5 hj : DTree 4) : Bool :=
 checkPermPre 4 j 0 h5 hj
private theorem checkPermPost_spec : ∀ (r sum : Nat) (h : DTree r) (hj : DTree (r + 1)),
  checkPermPost r sum h hj=true→
  ∀ (u : List Nat),ValidCoord r u→ lookupTree h u=1→
   lookupTree hj (u ++ [15 - (sum + u.sum)])=1
 | 0,sum,v,hj,hchk,u,hu,h1=>by
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff u).mp hu
  simp only [lookupTree] at h1
  have hv0 : v ≠ 0:=by
   intro hve; subst hve; simp [unpack] at h1
  simp only [checkPermPost,beq_false_of_ne hv0,Bool.false_eq_true,↓reduceIte] at hchk
  have hstep:=all11_spec hchk e he
  simp only [h1,beq_self_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hstep
  rw [show [e] ++ [15 - (sum + [e].sum)]=e :: [15 - (sum + e)] by simp]
  rw [← lookupTree_childTree]
  exact hstep.2
 | _ + 1,_,none,_,_,u,hu,h1=>by
  obtain ⟨_,_,_,_,rfl⟩:=(validCoord_succ_iff _ u).mp hu
  simp [lookupTree] at h1
 | r + 1,sum,some cs,hj,hchk,u,hu,h1=>by
  obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff r u).mp hu
  simp only [checkPermPost] at hchk
  have hstep:=all11_spec hchk d hd
  have ih:=checkPermPost_spec r (sum + d) (cs.get d) (childTree hj d) hstep ds hds h1
  rw [lookupTree_childTree] at ih
  simpa only [List.cons_append,List.sum_cons,Nat.add_assoc] using ih
private theorem checkPermPre_spec : ∀ (r j sum : Nat) (h hj : DTree r),
  j ≤ r→ checkPermPre r j sum h hj=true→
  ∀ (u : List Nat),ValidCoord r u→ lookupTree h u=1→
   lookupTree hj (dropCoord j (u ++ [15 - (sum + u.sum)]))=1
 | 0,j,sum,v,w,hjle,hchk,u,hu,h1=>by
  have hj0 : j=0:=by omega
  subst hj0
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff u).mp hu
  simp only [lookupTree] at h1
  have hv0 : v ≠ 0:=by
   intro hve; subst hve; simp [unpack] at h1
  simp only [checkPermPre,beq_false_of_ne hv0,Bool.false_eq_true,↓reduceIte] at hchk
  have hstep:=all11_spec hchk e he
  simp only [h1,beq_self_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hstep
  simpa only [List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,Nat.add_zero,
   dropCoord,lookupTree] using hstep.2
 | _ + 1,_,_,none,_,_,_,u,hu,h1=>by
  obtain ⟨_,_,_,_,rfl⟩:=(validCoord_succ_iff _ u).mp hu
  simp [lookupTree] at h1
 | r + 1,0,sum,some cs,hj,_,hchk,u,hu,h1=>by
  obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff r u).mp hu
  simp only [checkPermPre] at hchk
  have hstep:=all11_spec hchk d hd
  have hp:=checkPermPost_spec r (sum + d) (cs.get d) hj hstep ds hds h1
  simpa only [List.cons_append,List.sum_cons,Nat.add_assoc,dropCoord] using hp
 | r + 1,j + 1,sum,some cs,hj,hjle,hchk,u,hu,h1=>by
  obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff r u).mp hu
  simp only [checkPermPre] at hchk
  have hstep:=all11_spec hchk d hd
  have ih:=checkPermPre_spec r j (sum + d) (cs.get d) (childTree hj d) (by omega) hstep ds hds h1
  rw [lookupTree_childTree] at ih
  simpa only [List.cons_append,List.sum_cons,Nat.add_assoc,dropCoord] using ih
private theorem checkPermJ_spec (j : Nat) (hjle : j ≤ 4) (h5 hj : DTree 4)
  (hchk : checkPermJ j h5 hj=true)
  (a b c d e : Nat) (ha : a ≤ 10) (hb : b ≤ 10) (hc : c ≤ 10) (hd : d ≤ 10) (he : e ≤ 10)
  (h1 : lookupTree h5 [a,b,c,d,e]=1) :
  lookupTree hj (permCoords j a b c d e)=1:=by
 have hu : ValidCoord 4 [a,b,c,d,e] :=
  ⟨rfl,by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
 have h:=checkPermPre_spec 4 j 0 h5 hj hjle hchk [a,b,c,d,e] hu h1
 simpa only [permCoords,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,
  Nat.zero_add,Nat.add_zero,Nat.add_assoc] using h
private theorem dropCoord_eq_iff_sum16 {j : Nat} (hj : j ≤ 4) {w1 w2 : List Nat}
    (hl1 : w1.length=6) (hl2 : w2.length=6) (hs1 : w1.sum=15) (hs2 : w2.sum=15)
    (heq : dropCoord j w1=dropCoord j w2) : w1=w2:=by
  rcases w1 with _ | ⟨a1,_ | ⟨b1,_ | ⟨c1,_ | ⟨d1,_ | ⟨e1,_ | ⟨f1,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl1
  rcases w2 with _ | ⟨a2,_ | ⟨b2,_ | ⟨c2,_ | ⟨d2,_ | ⟨e2,_ | ⟨f2,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl2
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs1 hs2
  have hc : j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · simp only [dropCoord,List.cons.injEq,and_true] at heq
    rcases heq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have : a1=a2:=by omega
    subst this; rfl
  · simp only [dropCoord,List.cons.injEq,and_true] at heq
    rcases heq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have : b1=b2:=by omega
    subst this; rfl
  · simp only [dropCoord,List.cons.injEq,and_true] at heq
    rcases heq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have : c1=c2:=by omega
    subst this; rfl
  · simp only [dropCoord,List.cons.injEq,and_true] at heq
    rcases heq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have : d1=d2:=by omega
    subst this; rfl
  · simp only [dropCoord,List.cons.injEq,and_true] at heq
    rcases heq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have : e1=e2:=by omega
    subst this; rfl
theorem sem_dropJ_of_checkPerm (g : Fin 2) (j : Nat) (hj_lt : j ≤ 4) (h5 hj : DTree 4)
   (hh5 : Sem h5 (histOf ((bookList g).map (proj [0,1,2,3,4]))))
   (h01_j : allLeaves 4 is01Leaf hj=true)
   (hsum_j : treeSum 4 hj=3264)
   (hperm : checkPermJ j h5 hj=true) :
   Sem hj (histOf ((bookList g).map (proj (dropCoord j [0,1,2,3,4,5])))):=by
 let idxs:=dropCoord j [0,1,2,3,4,5]
 have hlen : idxs.length=5:=by
   have hc : j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
 have hidx : ∀ i ∈ idxs,i < 6:=by
   have hc : j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
 have hB11 : allLeaves 4 (fun v=>decide (v < B11)) hj=true:=by
   have aux : ∀ (k : Nat) (tr : DTree k),allLeaves k is01Leaf tr=true→
       allLeaves k (fun v=>decide (v < B11)) tr=true:=by
     intro k tr
     induction k with
     | zero=>intro h; exact decide_eq_true (is01Leaf_spec h).1
     | succ k ih =>
       cases tr with
       | none=>intro _; rfl
       | some cs =>
         intro h
         simp only [allLeaves,Bool.and_eq_true] at h ⊢
         rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5'⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
         exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ih _ h0,ih _ h1⟩,ih _ h2⟩,ih _ h3⟩,ih _ h4⟩,ih _ h5'⟩,
           ih _ h6⟩,ih _ h7⟩,ih _ h8⟩,ih _ h9⟩,ih _ h10⟩
   exact aux 4 hj h01_j
 have hsem_j:=sem_lookupTree_of_allLeaves_lt_B11 hB11
 let fj:=histOf ((bookList g).map (proj idxs))
 have hbox_fj : boxSum 4 fj=3264:=boxSum_histOf_proj g 4 idxs hlen hidx
 have hbox_hj : boxSum 4 (lookupTree hj)=3264:=(treeSum_eq_boxSum 4 hj h01_j).symm.trans hsum_j
 have hle : ∀ v,ValidCoord 4 v→ fj v ≤ lookupTree hj v:=by
   intro v _
   have hnd_book : (bookList g).Nodup:=by
     rw [bookList_eq]
     have aux : ∀ (xs : List (Fin 3264)),xs.Nodup→ (xs.map (fun r=>rootWord g.val r.val)).Nodup:=by
       intro xs hxs
       induction xs with
       | nil=>exact List.nodup_nil
       | cons a xs ih =>
         obtain ⟨ha,hnd⟩:=List.nodup_cons.mp hxs
         refine List.nodup_cons.mpr ⟨?_,ih hnd⟩
         intro hmem
         obtain ⟨b,hb,hab⟩:=List.mem_map.mp hmem
         exact ha (rootWord_injective g.val hab ▸ hb)
     exact aux _ (List.nodup_finRange 3264)
   have hproj_eq_drop : ∀ w : List Nat,w.length=6→ proj idxs w=dropCoord j w:=by
     intro w hw
     have hp6 : proj [0,1,2,3,4,5] w=w:=by
       rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hw
       rfl
     rw [show idxs=dropCoord j [0,1,2,3,4,5] from rfl,← dropCoord_proj,hp6]
   have hnd_proj : ((bookList g).map (proj idxs)).Nodup:=by
     have aux : ∀ (ws : List (List Nat)),ws.Nodup→
         (∀ w ∈ ws,w.length=6∧w.sum=15)→ (ws.map (proj idxs)).Nodup:=by
       intro ws hws hspec
       induction ws with
       | nil=>exact List.nodup_nil
       | cons w ws ih =>
         obtain ⟨hw,hnd⟩:=List.nodup_cons.mp hws
         have hws1:=hspec w List.mem_cons_self
         have hwsr : ∀ x ∈ ws,x.length=6∧x.sum=15:=fun x hx=>hspec x (List.mem_cons_of_mem w hx)
         refine List.nodup_cons.mpr ⟨?_,ih hnd hwsr⟩
         intro hmem
         obtain ⟨w',hw',heq⟩:=List.mem_map.mp hmem
         have hws2 := hwsr w' hw'
         rw [hproj_eq_drop w' hws2.1, hproj_eq_drop w hws1.1] at heq
         exact hw (dropCoord_eq_iff_sum16 hj_lt hws2.1 hws1.1 hws2.2 hws1.2 heq ▸ hw')
     exact aux (bookList g) hnd_book fun w hw =>
       let ⟨h1,h2,_⟩:=bookList_mem_spec hw; ⟨h1,h2⟩
   by_cases hv0 : fj v=0
   · omega
   · have hpos : 0 < (((bookList g).map (proj idxs)).filter (· == v)).length:=by
       unfold fj histOf at hv0; omega
     have hmem_filt : ∃ x,x ∈ ((bookList g).map (proj idxs)).filter (· == v):=by
       cases hf : ((bookList g).map (proj idxs)).filter (· == v) with
       | nil=>rw [hf] at hpos; simp at hpos
       | cons x _=>exact ⟨x,List.mem_cons_self⟩
     obtain ⟨x,hx⟩:=hmem_filt
     have ⟨hxmem,hxv⟩:=List.mem_filter.mp hx
     have hxeq : x=v:=beq_iff_eq.mp hxv
     subst hxeq
     obtain ⟨w,hw,hpw⟩:=List.mem_map.mp hxmem
     obtain ⟨hwlen,hwsum,hwbd⟩:=bookList_mem_spec hw
     have hfj1 : fj x ≤ 1:=by
       have aux : ∀ (xs : List (List Nat)),xs.Nodup→ (xs.filter (· == x)).length ≤ 1:=by
         intro xs hnd
         induction xs with
         | nil=>exact Nat.zero_le 1
         | cons y ys ih =>
           obtain ⟨hy,hnd'⟩:=List.nodup_cons.mp hnd
           simp only [List.filter_cons]
           by_cases hyx : y=x
           · subst hyx
             have hz : (ys.filter (· == y)).length=0:=by
               have aux0 : ∀ zs : List (List Nat),y ∉ zs→ (zs.filter (· == y)).length=0:=by
                 intro zs hnz; induction zs with
                 | nil=>rfl
                 | cons z zs ihz =>
                   have hne : z ≠ y:=fun e=>hnz (e ▸ List.mem_cons_self)
                   simp [hne,ihz (fun h=>hnz (List.mem_cons_of_mem z h))]
               exact aux0 ys hy
             simp [hz]
           · simp [hyx,ih hnd']
       exact aux _ hnd_proj
     rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hwlen
     simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hwsum
     have hf_eq : f=15 - (a + b + c + d + e):=by omega
     have ha : a ≤ 10:=hwbd 0 (by decide)
     have hb : b ≤ 10:=hwbd 1 (by decide)
     have hc : c ≤ 10:=hwbd 2 (by decide)
     have hd : d ≤ 10:=hwbd 3 (by decide)
     have he : e ≤ 10:=hwbd 4 (by decide)
     have hv5 : ValidCoord 4 [a,b,c,d,e]:=⟨rfl,by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
     have h5_eq:=lookup_of_sem hh5 [a,b,c,d,e] hv5
     have h5_pos : 0 < lookupTree h5 [a,b,c,d,e]:=by
       rw [h5_eq]
       unfold histOf
       apply List.length_pos_of_mem
       apply List.mem_filter.mpr
       refine ⟨List.mem_map.mpr ⟨[a,b,c,d,e,f],hw,rfl⟩,beq_self_eq_true _⟩
     have h5_le1 : lookupTree h5 [a,b,c,d,e] ≤ 1:=by
       rw [h5_eq]
       have hnd5 : ((bookList g).map (proj [0,1,2,3,4])).Nodup:=by
         have aux : ∀ (ws : List (List Nat)),ws.Nodup→
             (∀ r ∈ ws,r.length=6∧r.sum=15)→ (ws.map (proj [0,1,2,3,4])).Nodup:=by
           intro ws hws hspec
           induction ws with
           | nil=>exact List.nodup_nil
           | cons r rs ih =>
             obtain ⟨hr,hnd⟩:=List.nodup_cons.mp hws
             have hr1:=hspec r List.mem_cons_self
             have hsr : ∀ y ∈ rs,y.length=6∧y.sum=15:=fun y hy=>hspec y (List.mem_cons_of_mem r hy)
             refine List.nodup_cons.mpr ⟨?_,ih hnd hsr⟩
             intro hmem
             obtain ⟨r',hr',heq⟩:=List.mem_map.mp hmem
             have hr2 := hsr r' hr'
             rcases r with _ | ⟨a1,_ | ⟨b1,_ | ⟨c1,_ | ⟨d1,_ | ⟨e1,_ | ⟨f1,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hr1
             rcases r' with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, _ | ⟨d2, _ | ⟨e2, _ | ⟨f2, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hr2
             simp only [proj,List.map_cons,List.map_nil,List.getD_eq_getElem?_getD,
               List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
               List.cons.injEq,and_true] at heq
             rcases heq with ⟨rfl,rfl,rfl,rfl,rfl⟩
             have : f2=f1:=by omega
             subst this; exact hr hr'
         exact aux (bookList g) hnd_book fun r hr=>let ⟨h1,h2,_⟩:=bookList_mem_spec hr; ⟨h1,h2⟩
       have aux : ∀ (t : List Nat) (xs : List (List Nat)),xs.Nodup→ (xs.filter (· == t)).length ≤ 1:=by
         intro t xs hnd
         induction xs with
         | nil=>exact Nat.zero_le 1
         | cons y ys ih =>
           obtain ⟨hy,hnd'⟩:=List.nodup_cons.mp hnd
           simp only [List.filter_cons]
           by_cases hyx : y=t
           · subst hyx
             have hz : (ys.filter (· == y)).length=0:=by
               have aux0 : ∀ zs : List (List Nat),y ∉ zs→ (zs.filter (· == y)).length=0:=by
                 intro zs hnz; induction zs with
                 | nil=>rfl
                 | cons z zs ihz =>
                   have hne : z ≠ y:=fun e=>hnz (e ▸ List.mem_cons_self)
                   rw [List.filter_cons,beq_false_of_ne hne,if_neg (by decide)]
                   exact ihz (fun h=>hnz (List.mem_cons_of_mem z h))
               exact aux0 ys hy
             simp [hz]
           · rw [beq_false_of_ne hyx, if_neg (by decide)]
             exact ih hnd'
       exact aux [a,b,c,d,e] _ hnd5
     have h5_1 : lookupTree h5 [a,b,c,d,e]=1:=by omega
     have hlookup_j:=checkPermJ_spec j hj_lt h5 hj hperm a b c d e ha hb hc hd he h5_1
     have hx_perm : x=permCoords j a b c d e:=by
       rw [← hpw,hproj_eq_drop _ rfl,permCoords,hf_eq]
     rw [hx_perm] at hfj1 ⊢
     rw [hlookup_j]
     exact hfj1
 have heq_all:=eq_of_le_of_boxSum_eq 4 hle (hbox_fj.trans hbox_hj.symm)
 exact sem_congr hsem_j fun u hu=>(heq_all u hu).symm
def StrictCdfSemAt (b k : Nat) (c : DTree k) (f : List Nat→ Nat) : Prop :=
 ∀ u : List Nat,ValidCoord k u→ u.sum ≤ b→ lookupTree c u=f u
theorem strictCdfSemAt_child {b k d : Nat} {c : DTree (k + 1)} {f : List Nat→ Nat}
    (hc : StrictCdfSemAt b (k + 1) c f) (hd : d ≤ 10) (hdb : d ≤ b) :
    StrictCdfSemAt (b - d) k (childTree c d) (fun ds=>f (d :: ds)):=by
  intro ds hds hsum
  rw [lookupTree_childTree]
  exact hc (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩) (by simp only [List.sum_cons]; omega)
def powBMod : Nat→ Nat
 | 0=>1
 | 1=>powB 1
 | 2=>powB 2
 | 3=>powB 3
 | 4=>powB 4
 | 5=>powB 5
 | 6=>powB 6
 | 7=>powB 7
 | 8=>powB 8
 | 9=>powB 9
 | 10=>powB 10
 | _=>B11
def lanesLt (lim x : Nat) : Bool :=
 (x % B < lim) &&
 ((x / powB 1) % B < lim) &&
 ((x / powB 2) % B < lim) &&
 ((x / powB 3) % B < lim) &&
 ((x / powB 4) % B < lim) &&
 ((x / powB 5) % B < lim) &&
 ((x / powB 6) % B < lim) &&
 ((x / powB 7) % B < lim) &&
 ((x / powB 8) % B < lim) &&
 ((x / powB 9) % B < lim) &&
 ((x / powB 10) % B < lim)
theorem lanesLt_zero {lim : Nat} (hlim : 0 < lim) : lanesLt lim 0=true:=by
  unfold lanesLt powB B
  simp [hlim]
theorem lanesLt_spec {lim x : Nat} (h : lanesLt lim x=true) :
    ∀ e ≤ 10,unpack x e < lim:=by
  simp only [lanesLt,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
  intro e he
  have hc : e=0∨e=1∨e=2∨e=3∨e=4∨e=5 ∨
      e=6∨e=7∨e=8∨e=9∨e=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold unpack; simp only [powB,Nat.div_one] at *; assumption)
theorem unpack_sum_mod_powB (xs ys : List Nat) (m : Nat) (hm : m ≤ 11)
   (hxs : ∀ e < m,(xs.map fun x=>unpack x e).sum < B)
   (hys : ∀ e < m,(ys.map fun y=>unpack y e).sum < B)
   (heq : xs.sum % powBMod m=ys.sum % powBMod m) :
   ∀ e < m,(xs.map fun x=>unpack x e).sum=(ys.map fun y=>unpack y e).sum:=by
 have hpowB : ∀ j ≤ 10,powB j=B ^ j:=by
   intro j hj
   have hc : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 ∨
       j=6∨j=7∨j=8∨j=9∨j=10:=by omega
   rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
 have hpowM : ∀ j ≤ 11,powBMod j=B ^ j:=by
   intro j hj
   have hc : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 ∨
       j=6∨j=7∨j=8∨j=9∨j=10∨j=11:=by omega
   rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
 have hmod_expand : ∀ (k : Nat),k ≤ 11→ ∀ (x : Nat),
     x % B ^ k=((List.range k).map fun e=>unpack x e * B ^ e).sum:=by
   intro k hk x
   induction k with
   | zero=>simp [Nat.mod_one]
   | succ k ih =>
     rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
         List.sum_cons,List.sum_nil,Nat.add_zero,← ih (by omega)]
     have hdiv : x / B ^ k % B=unpack x k:=by
       unfold unpack; rw [hpowB k (by omega)]
     rw [← hdiv,Nat.pow_succ]
     have hpos : 0 < B ^ k:=Nat.pow_pos (by decide)
     have hq:=Nat.div_add_mod x (B ^ k)
     have hq2:=Nat.div_add_mod (x / B ^ k) B
     have hmod1 : x % B ^ k < B ^ k:=Nat.mod_lt x hpos
     have hmod2 : x / B ^ k % B < B:=Nat.mod_lt _ (by decide)
     have hdecomp : x=(x % B ^ k + (x / B ^ k % B) * B ^ k) + (B ^ k * B) * ((x / B ^ k) / B):=by
       have : B ^ k * (x / B ^ k)=B ^ k * (B * (x / B ^ k / B) + x / B ^ k % B):=by
         rw [hq2]
       rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (B ^ k) (x / B ^ k % B)] at this
       omega
     have hlt : x % B ^ k + (x / B ^ k % B) * B ^ k < B ^ k * B:=by
       have : (x / B ^ k % B + 1) * B ^ k ≤ B * B ^ k:=Nat.mul_le_mul_right _ hmod2
       rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm B (B ^ k)] at this
       omega
     have h1 : (x % B ^ k + (x / B ^ k % B) * B ^ k + (B ^ k * B) * ((x / B ^ k) / B)) % (B ^ k * B) =
         x % B ^ k + (x / B ^ k % B) * B ^ k:=by
       rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
     rw [← hdecomp] at h1
     exact h1
 have hsum_mod : ∀ (zs : List Nat),
     (∀ e < m,(zs.map fun z=>unpack z e).sum < B)→
     zs.sum % B ^ m=((List.range m).map fun e=>(zs.map fun z=>unpack z e).sum * B ^ e).sum:=by
   intro zs hzs
   have hzs_mod : zs.sum % B ^ m=(zs.map (· % B ^ m)).sum % B ^ m:=by
     clear hzs
     induction zs with
     | nil=>simp
     | cons z zs ih =>
       simp only [List.sum_cons,List.map_cons]
       rw [Nat.add_mod z,ih,← Nat.add_mod,Nat.add_mod (z % B ^ m),Nat.mod_mod,← Nat.add_mod]
   have hswap : (zs.map (· % B ^ m)).sum =
       ((List.range m).map fun e=>(zs.map fun z=>unpack z e).sum * B ^ e).sum:=by
     have hm1 : (zs.map (· % B ^ m)).sum =
         (zs.map fun z=>((List.range m).map fun e=>unpack z e * B ^ e).sum).sum:=by
       congr 1; apply List.map_congr_left; intro z _; exact hmod_expand m hm z
     rw [hm1]
     have hsw : ∀ (as : List Nat) (bs : List Nat) (g : Nat→ Nat→ Nat),
         (as.map fun a=>(bs.map fun b=>g a b).sum).sum =
         (bs.map fun b=>(as.map fun a=>g a b).sum).sum:=by
       intro as bs g
       induction as with
       | nil =>
         simp only [List.map_nil,List.sum_nil]
         induction bs with | nil=>rfl | cons _ bs ihb=>simp [← ihb]
       | cons a as iha =>
         simp only [List.map_cons,List.sum_cons,iha]
         clear iha
         induction bs with | nil=>simp | cons b bs ihb=>simp only [List.map_cons,List.sum_cons]; omega
     rw [hsw]
     congr 1
     apply List.map_congr_left
     intro e _
     clear hsw hm1 hzs_mod hzs
     induction zs with
     | nil=>simp
     | cons z zs ihz =>
       simp only [List.map_cons,List.sum_cons,ihz,Nat.add_mul]
   have hlt_rad : ∀ (k : Nat) (d : Nat→ Nat),(∀ e < k,d e < B)→
       ((List.range k).map fun e=>d e * B ^ e).sum < B ^ k:=by
     intro k d hd
     induction k with
     | zero=>simp
     | succ k ih =>
       rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
           List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_succ]
       have h1:=ih fun e he=>hd e (by omega)
       have h2:=hd k (by omega)
       have h3 : (d k + 1) * B ^ k ≤ B * B ^ k:=Nat.mul_le_mul_right _ h2
       rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm B (B ^ k)] at h3
       omega
   rw [hzs_mod,hswap,Nat.mod_eq_of_lt (hlt_rad m _ hzs)]
 have hrad_inj : ∀ (k : Nat) (d1 d2 : Nat→ Nat),
     (∀ e < k,d1 e < B)→ (∀ e < k,d2 e < B)→
     ((List.range k).map fun e=>d1 e * B ^ e).sum =
     ((List.range k).map fun e=>d2 e * B ^ e).sum→
     ∀ e < k,d1 e=d2 e:=by
   intro k d1 d2 hd1 hd2 hsum
   induction k with
   | zero=>intro _ h; omega
   | succ k ih =>
     simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
         List.sum_cons,List.sum_nil,Nat.add_zero] at hsum
     have hlt_rad : ∀ (d : Nat→ Nat),(∀ e < k,d e < B)→
         ((List.range k).map fun e=>d e * B ^ e).sum < B ^ k:=by
       intro d hd
       clear hsum ih hd1 hd2 d1 d2
       induction k with
       | zero=>simp
       | succ k ih =>
         rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
             List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_succ]
         have h1:=ih fun e he=>hd e (by omega)
         have h2:=hd k (by omega)
         have h3 : (d k + 1) * B ^ k ≤ B * B ^ k:=Nat.mul_le_mul_right _ h2
         rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm B (B ^ k)] at h3
         omega
     have hl1:=hlt_rad d1 (fun e he=>hd1 e (by omega))
     have hl2:=hlt_rad d2 (fun e he=>hd2 e (by omega))
     have hpos : 0 < B ^ k:=Nat.pow_pos (by decide)
     have hdiv_eq:=congrArg (· / B ^ k) hsum
     have hmod_eq:=congrArg (· % B ^ k) hsum
     rw [Nat.add_mul_div_right _ _ hpos,Nat.add_mul_div_right _ _ hpos,
         Nat.div_eq_of_lt hl1,Nat.div_eq_of_lt hl2,Nat.zero_add,Nat.zero_add] at hdiv_eq
     rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
         Nat.mod_eq_of_lt hl1,Nat.mod_eq_of_lt hl2] at hmod_eq
     intro e he
     by_cases hek : e=k
     · subst hek; exact hdiv_eq
     · exact ih (fun i hi=>hd1 i (by omega)) (fun i hi=>hd2 i (by omega)) hmod_eq e (by omega)
 rw [hpowM m hm] at heq
 rw [hsum_mod xs hxs,hsum_mod ys hys] at heq
 exact hrad_inj m _ _ hxs hys heq
theorem prefSum_zero_head (k : Nat) (f : List Nat→ Nat) (ds : List Nat) :
  prefSum (k + 1) f (0 :: ds)=0:=by
 rw [prefSum_succ]
 have aux : ∀ xs : List Nat,(xs.map fun j=>if j < 0 then prefSum k (fun rest=>f (j :: rest)) ds else 0).sum=0:=by
  intro xs; induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [List.map_cons,List.sum_cons,if_neg (Nat.not_lt_zero a),Nat.zero_add,ih]
 exact aux _
theorem prefSum_step_head (k : Nat) (f : List Nat→ Nat) {d : Nat} (hd : d < 10) (ds : List Nat) :
    prefSum (k + 1) f ((d + 1) :: ds) =
      prefSum (k + 1) f (d :: ds) + prefSum k (fun rest=>f (d :: rest)) ds:=by
  rw [prefSum_succ,prefSum_succ]
  have h11 : ∀ (g : Nat→ Nat),
      ((List.range 11).map fun j=>if j < d + 1 then g j else 0).sum =
      ((List.range 11).map fun j=>if j < d then g j else 0).sum + g d:=by
    intro g
    have hsplit : ∀ j,(if j < d + 1 then g j else 0)=(if j < d then g j else 0) + (if j=d then g j else 0):=by
      intro j; by_cases h1 : j < d <;> by_cases h2 : j=d <;> simp [h1,h2] <;> omega
    have hrw:=congrArg List.sum (List.map_congr_left (l:=List.range 11) fun j _=>hsplit j)
    rw [hrw,list_sum_nat_add]
    congr 1
    have hmem : d ∈ List.range 11:=List.mem_range.mpr (by omega)
    have hnd : (List.range 11).Nodup:=List.nodup_range
    have hpick : ∀ (xs : List Nat),xs.Nodup→ (xs.map fun j=>if j=d then g j else 0).sum=if d ∈ xs then g d else 0:=by
      intro xs hnd'
      induction xs with
      | nil=>simp
      | cons a xs ih =>
        obtain ⟨ha,hndxs⟩:=List.nodup_cons.mp hnd'
        simp only [List.map_cons,List.sum_cons,ih hndxs]
        by_cases had : a=d
        · subst had; simp [ha]
        · have hda : d ≠ a:=fun e=>had e.symm
          simp [had,hda]
    rw [hpick _ hnd,if_pos hmem]
  exact h11 (fun j=>prefSum k (fun rest=>f (j :: rest)) ds)
theorem prefSum_zero_any (k : Nat) (f : List Nat→ Nat) :
   ∀ (u : List Nat),u.length=k + 1→ (∃ x ∈ u,x=0)→ prefSum k f u=0:=by
 induction k generalizing f with
 | zero =>
   intro u hu hex
   obtain ⟨x,hx,rfl⟩:=hex
   rcases u with _ | ⟨a,_ | _⟩ <;> simp at hu
   simp at hx; subst hx
   rw [prefSum_zero f (by decide)]; rfl
 | succ k ih =>
   intro u hu hex
   obtain ⟨x,hx,rfl⟩:=hex
   rcases u with _ | ⟨a,ds⟩
   · simp at hu
   · rcases List.mem_cons.mp hx with rfl | hmem
     · exact prefSum_zero_head k f ds
     · rw [prefSum_succ]
       have hz : ∀ j ∈ List.range 11,
           (if j < a then prefSum k (fun rest=>f (j :: rest)) ds else 0)=0:=by
         intro j _
         split
         · exact ih (fun rest=>f (j :: rest)) ds (by simpa using hu) ⟨0,hmem,rfl⟩
         · rfl
       have aux : ∀ (xs : List Nat) (g : Nat→ Nat),(∀ j ∈ xs,g j=0)→ (xs.map g).sum=0:=by
         intro xs g hg; induction xs with | nil=>rfl | cons y ys ihy=>simp [hg y List.mem_cons_self,ihy fun z hz=>hg z (List.mem_cons_of_mem y hz)]
       exact aux (List.range 11) _ hz
theorem prefSum_fd1 (f : List Nat→ Nat) {a e : Nat} (ha : a < 10) (he : e ≤ 10) :
    prefSum 1 f [a + 1,e]=prefSum 1 f [a,e] + pref11 (fun j=>f [a,j]) e:=by
  rw [prefSum_step_head 0 f ha [e],prefSum_zero _ he]
theorem prefSum_fd2 (f : List Nat→ Nat) {a b e : Nat} (ha : a < 10) (hb : b < 10) (he : e ≤ 10) :
    prefSum 2 f [a + 1,b + 1,e] + prefSum 2 f [a,b,e] =
    prefSum 2 f [a + 1,b,e] + prefSum 2 f [a,b + 1,e] + pref11 (fun j=>f [a,b,j]) e:=by
  have s1:=prefSum_step_head 1 f ha [b + 1,e]
  have s2:=prefSum_step_head 1 f ha [b,e]
  have h1:=prefSum_fd1 (fun rest=>f (a :: rest)) hb he
  change prefSum 2 f [a + 1,b + 1,e]=prefSum 2 f [a,b + 1,e] + prefSum 1 (fun rest=>f (a :: rest)) [b + 1,e] at s1
  change prefSum 2 f [a + 1,b,e]=prefSum 2 f [a,b,e] + prefSum 1 (fun rest=>f (a :: rest)) [b,e] at s2
  omega
theorem prefSum_fd3 (f : List Nat→ Nat) {a b c e : Nat}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) (he : e ≤ 10) :
    prefSum 3 f [a + 1,b + 1,c + 1,e] + prefSum 3 f [a + 1,b,c,e] +
    prefSum 3 f [a,b + 1,c,e] + prefSum 3 f [a,b,c + 1,e] =
    prefSum 3 f [a + 1,b + 1,c,e] + prefSum 3 f [a + 1,b,c + 1,e] +
    prefSum 3 f [a,b + 1,c + 1,e] + prefSum 3 f [a,b,c,e] +
    pref11 (fun j=>f [a,b,c,j]) e:=by
  have s1:=prefSum_step_head 2 f ha [b + 1,c + 1,e]
  have s2:=prefSum_step_head 2 f ha [b,c,e]
  have s3:=prefSum_step_head 2 f ha [b + 1,c,e]
  have s4:=prefSum_step_head 2 f ha [b,c + 1,e]
  have h2:=prefSum_fd2 (fun rest=>f (a :: rest)) hb hc he
  change prefSum 3 f [a + 1,b + 1,c + 1,e]=prefSum 3 f [a,b + 1,c + 1,e] + prefSum 2 (fun rest=>f (a :: rest)) [b + 1,c + 1,e] at s1
  change prefSum 3 f [a + 1,b,c,e]=prefSum 3 f [a,b,c,e] + prefSum 2 (fun rest=>f (a :: rest)) [b,c,e] at s2
  change prefSum 3 f [a + 1,b + 1,c,e]=prefSum 3 f [a,b + 1,c,e] + prefSum 2 (fun rest=>f (a :: rest)) [b + 1,c,e] at s3
  change prefSum 3 f [a + 1,b,c + 1,e]=prefSum 3 f [a,b,c + 1,e] + prefSum 2 (fun rest=>f (a :: rest)) [b,c + 1,e] at s4
  omega
theorem prefSum_fd4 (f : List Nat→ Nat) {a b c d e : Nat}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) (he : e ≤ 10) :
    prefSum 4 f [a + 1,b + 1,c + 1,d + 1,e] + prefSum 4 f [a + 1,b + 1,c,d,e] +
    prefSum 4 f [a + 1,b,c + 1,d,e] + prefSum 4 f [a + 1,b,c,d + 1,e] +
    prefSum 4 f [a,b + 1,c + 1,d,e] + prefSum 4 f [a,b + 1,c,d + 1,e] +
    prefSum 4 f [a,b,c + 1,d + 1,e] + prefSum 4 f [a,b,c,d,e] =
    prefSum 4 f [a + 1,b + 1,c + 1,d,e] + prefSum 4 f [a + 1,b + 1,c,d + 1,e] +
    prefSum 4 f [a + 1,b,c + 1,d + 1,e] + prefSum 4 f [a + 1,b,c,d,e] +
    prefSum 4 f [a,b + 1,c + 1,d + 1,e] + prefSum 4 f [a,b + 1,c,d,e] +
    prefSum 4 f [a,b,c + 1,d,e] + prefSum 4 f [a,b,c,d + 1,e] +
    pref11 (fun j=>f [a,b,c,d,j]) e:=by
  have s1:=prefSum_step_head 3 f ha [b + 1,c + 1,d + 1,e]
  have s2:=prefSum_step_head 3 f ha [b + 1,c,d,e]
  have s3:=prefSum_step_head 3 f ha [b,c + 1,d,e]
  have s4:=prefSum_step_head 3 f ha [b,c,d + 1,e]
  have s5:=prefSum_step_head 3 f ha [b + 1,c + 1,d,e]
  have s6:=prefSum_step_head 3 f ha [b + 1,c,d + 1,e]
  have s7:=prefSum_step_head 3 f ha [b,c + 1,d + 1,e]
  have s8:=prefSum_step_head 3 f ha [b,c,d,e]
  have h3:=prefSum_fd3 (fun rest=>f (a :: rest)) hb hc hd he
  change prefSum 4 f [a + 1,b + 1,c + 1,d + 1,e]=prefSum 4 f [a,b + 1,c + 1,d + 1,e] + prefSum 3 (fun rest=>f (a :: rest)) [b + 1,c + 1,d + 1,e] at s1
  change prefSum 4 f [a + 1,b + 1,c,d,e]=prefSum 4 f [a,b + 1,c,d,e] + prefSum 3 (fun rest=>f (a :: rest)) [b + 1,c,d,e] at s2
  change prefSum 4 f [a + 1,b,c + 1,d,e]=prefSum 4 f [a,b,c + 1,d,e] + prefSum 3 (fun rest=>f (a :: rest)) [b,c + 1,d,e] at s3
  change prefSum 4 f [a + 1,b,c,d + 1,e]=prefSum 4 f [a,b,c,d + 1,e] + prefSum 3 (fun rest=>f (a :: rest)) [b,c,d + 1,e] at s4
  change prefSum 4 f [a + 1,b + 1,c + 1,d,e]=prefSum 4 f [a,b + 1,c + 1,d,e] + prefSum 3 (fun rest=>f (a :: rest)) [b + 1,c + 1,d,e] at s5
  change prefSum 4 f [a + 1,b + 1,c,d + 1,e]=prefSum 4 f [a,b + 1,c,d + 1,e] + prefSum 3 (fun rest=>f (a :: rest)) [b + 1,c,d + 1,e] at s6
  change prefSum 4 f [a + 1,b,c + 1,d + 1,e]=prefSum 4 f [a,b,c + 1,d + 1,e] + prefSum 3 (fun rest=>f (a :: rest)) [b,c + 1,d + 1,e] at s7
  change prefSum 4 f [a + 1,b,c,d,e]=prefSum 4 f [a,b,c,d,e] + prefSum 3 (fun rest=>f (a :: rest)) [b,c,d,e] at s8
  omega
def isZeroTree : (k : Nat)→ DTree k→ Bool
 | 0,v=>v == 0
 | _ + 1,none=>true
 | k + 1,some cs =>
   isZeroTree k cs.v0 && isZeroTree k cs.v1 && isZeroTree k cs.v2 &&
   isZeroTree k cs.v3 && isZeroTree k cs.v4 && isZeroTree k cs.v5 &&
   isZeroTree k cs.v6 && isZeroTree k cs.v7 && isZeroTree k cs.v8 &&
   isZeroTree k cs.v9 && isZeroTree k cs.v10
theorem isZeroTree_spec : ∀ {k : Nat} {t : DTree k},
    isZeroTree k t=true→ ∀ u : List Nat,u.length=k→ (∀ x ∈ u,x ≤ 10)→ lookupLeaf t u=0
  | 0,v,hv,[],_,_=>beq_iff_eq.mp hv
  | 0,_,_,_ :: _,h,_=>by simp at h
  | _ + 1,none,_,_,_,_=>rfl
  | k + 1,some cs,hcs,[],h,_=>by simp at h
  | k + 1,some cs,hcs,d :: ds,hlen,hbd=>by
    simp only [isZeroTree,Bool.and_eq_true] at hcs
    rcases hcs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
    have hd : d ≤ 10:=hbd d List.mem_cons_self
    have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
        d=6∨d=7∨d=8∨d=9∨d=10:=by omega
    have hds:=fun x hx=>hbd x (List.mem_cons_of_mem d hx)
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isZeroTree_spec (by assumption) ds (by simpa using hlen) hds
def checkZeroBorder : (k : Nat)→ DTree k→ Bool
 | 0,_=>true
 | _ + 1,none=>true
 | k + 1,some cs =>
   isZeroTree k cs.v0 &&
   checkZeroBorder k cs.v1 && checkZeroBorder k cs.v2 && checkZeroBorder k cs.v3 &&
   checkZeroBorder k cs.v4 && checkZeroBorder k cs.v5 && checkZeroBorder k cs.v6 &&
   checkZeroBorder k cs.v7 && checkZeroBorder k cs.v8 && checkZeroBorder k cs.v9 &&
   checkZeroBorder k cs.v10
theorem checkZeroBorder_spec : ∀ {k : Nat} {t : DTree k},
    checkZeroBorder k t=true→ ∀ u : List Nat,u.length=k→ (∀ x ∈ u,x ≤ 10)→
      (∃ x ∈ u,x=0)→ lookupLeaf t u=0
  | 0,_,_,[],_,_,⟨_,hmem,_⟩=>by cases hmem
  | 0,_,_,_ :: _,hlen,_,_=>by simp at hlen
  | _ + 1,none,_,_,_,_,_=>rfl
  | _ + 1,some _,_,[],hlen,_,_=>by simp at hlen
  | k + 1,some cs,hcs,d :: ds,hlen,hbd,hex=>by
    obtain ⟨x,hx,rfl⟩:=hex
    simp only [checkZeroBorder,Bool.and_eq_true] at hcs
    rcases hcs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
    have hd : d ≤ 10:=hbd d List.mem_cons_self
    have hds:=fun y hy=>hbd y (List.mem_cons_of_mem d hy)
    rcases List.mem_cons.mp hx with h0d | hmem
    · have hd0 : d=0:=h0d.symm
      subst hd0
      exact isZeroTree_spec h0 ds (by simpa using hlen) hds
    · by_cases hd0 : d=0
      · subst hd0
        exact isZeroTree_spec h0 ds (by simpa using hlen) hds
      · have hc : d=1∨d=2∨d=3∨d=4∨d=5 ∨
            d=6∨d=7∨d=8∨d=9∨d=10:=by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact checkZeroBorder_spec (by assumption) ds (by simpa using hlen) hds ⟨0,hmem,rfl⟩
theorem leaf_prefix_spec : ∀ {k : Nat} {h : DTree k} {f : List Nat→ Nat},
    Sem h f→ boxSum k f < B→
    ∀ (u : List Nat),u.length=k→ (∀ x ∈ u,x ≤ 10)→
      sumLeaf (lookupLeaf h u)=sum11 (fun j=>f (u ++ [j])) ∧
      ∀ e ≤ 10,unpack (prefixLeaf (lookupLeaf h u)) e=pref11 (fun j=>f (u ++ [j])) e
  | 0,v,f,⟨_,hv⟩,hmass,[],_,_=>by
    rw [boxSum_zero] at hmass
    refine ⟨?_,fun e he => ?_⟩
    · rw [lookupLeaf,hv,sumLeaf_pack _ hmass]; rfl
    · rw [lookupLeaf,hv,prefixLeaf_pack _ hmass,
          unpack_pack _ (fun j hj=>Nat.lt_of_le_of_lt (pref11_le_sum11 _ hj) hmass) he]; rfl
  | 0,_,_,_,_,_ :: _,hlen,_=>by simp at hlen
  | k + 1,none,f,h0,_,d :: ds,hlen,hbd=>by
    have hds_len : ds.length=k:=by simp at hlen; exact hlen
    have hfz : ∀ j ≤ 10,f (d :: (ds ++ [j]))=0:=fun j hj=>by
      have hds : ValidCoord k (ds ++ [j]) := ⟨by simp [hds_len], fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hbd x (List.mem_cons_of_mem d h1)
        · simp at h2; omega⟩
      exact h0 d (ds ++ [j]) (hbd d List.mem_cons_self) hds
    refine ⟨?_,fun e he => ?_⟩
    · rw [lookupLeaf]
      change 0=sum11 (fun j=>f (d :: (ds ++ [j])))
      unfold sum11
      dsimp only
      rw [hfz 0 (by decide), hfz 1 (by decide), hfz 2 (by decide), hfz 3 (by decide),
          hfz 4 (by decide),hfz 5 (by decide),hfz 6 (by decide),hfz 7 (by decide),
          hfz 8 (by decide),hfz 9 (by decide),hfz 10 (by decide)]
    · rw [lookupLeaf]
      have hpre : prefixLeaf 0=0:=rfl
      rw [hpre,unpack,Nat.zero_div,Nat.zero_mod,pref11_eq_sum _ he]
      symm
      have aux : ∀ xs : List Nat,(∀ j ∈ xs,j ≤ 10)→
          (xs.map fun j=>if j < e then f (d :: (ds ++ [j])) else 0).sum=0:=by
        intro xs hxs; induction xs with
        | nil=>rfl
        | cons y ys ih =>
          have hy:=hfz y (hxs y List.mem_cons_self)
          simp only [List.map_cons,List.sum_cons,hy,ite_self,Nat.zero_add]
          exact ih fun z hz=>hxs z (List.mem_cons_of_mem y hz)
      exact aux (List.range 11) fun j hj=>by rw [List.mem_range] at hj; omega
  | k + 1,some cs,f,hnode,hmass,d :: ds,hlen,hbd=>by
    have hd : d ≤ 10:=hbd d List.mem_cons_self
    have hlt : boxSum k (fun rest=>f (d :: rest)) < B :=
      Nat.lt_of_le_of_lt (boxSum_slice_le k f hd) hmass
    exact leaf_prefix_spec (hnode d hd) hlt ds (by simpa using hlen)
      (fun x hx=>hbd x (List.mem_cons_of_mem d hx))
  | _ + 1,_,_,_,_,[],hlen,_=>by simp at hlen
theorem strictCdf_of_checkCDF0 {h c : DTree 0} {f : List Nat→ Nat}
    (hh : Sem h f) (hmass : boxSum 0 f < B) (hchk : (c == prefixLeaf h)=true) :
    StrictCdfSemAt 17 0 c (prefSum 0 f):=by
  have hce : c=prefixLeaf h:=beq_iff_eq.mp hchk
  intro u hu _
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff u).mp hu
  have hspec:=(leaf_prefix_spec hh hmass [] rfl (by simp)).2 e he
  rw [hce,lookupTree,prefSum_zero f he]
  exact hspec
theorem sumLeaf_zero : sumLeaf 0=0:=rfl
def all10 (p : Nat→ Bool) : Bool :=
 p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9
theorem all10_spec {p : Nat→ Bool} (h : all10 p=true) : ∀ a ≤ 9,p a=true:=by
  simp only [all10,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩
  intro a ha
  match a with
  | 0=>exact h0 | 1=>exact h1 | 2=>exact h2 | 3=>exact h3 | 4=>exact h4
  | 5=>exact h5 | 6=>exact h6 | 7=>exact h7 | 8=>exact h8 | 9=>exact h9
  | _ + 10=>omega
private theorem unpack_fd1 {x y z m e : Nat} (hm : m ≤ 11) (he : e < m)
    (hx : ∀ j ≤ 10,unpack x j < 9307)
    (hy : ∀ j ≤ 10,unpack y j < 9307)
    (hz : ∀ j ≤ 10,unpack z j < 5000)
    (hmod : x % powBMod m=(y + z) % powBMod m) :
    unpack x e=unpack y e + unpack z e:=by
  have hmodL : [x].sum % powBMod m=[y,z].sum % powBMod m:=by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    exact hmod
  have hlane:=unpack_sum_mod_powB [x] [y,z] m hm
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      exact Nat.lt_trans (hx j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm))) (by decide))
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add (hy j hj10) (hz j hj10)) (by decide))
    hmodL e he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hlane
  exact hlane
private theorem unpack_fd2 {a1 a2 b1 b2 b3 m e : Nat} (hm : m ≤ 11) (he : e < m)
    (ha1 : ∀ j ≤ 10,unpack a1 j < 5000) (ha2 : ∀ j ≤ 10,unpack a2 j < 5000)
    (hb1 : ∀ j ≤ 10,unpack b1 j < 5000) (hb2 : ∀ j ≤ 10,unpack b2 j < 5000)
    (hb3 : ∀ j ≤ 10,unpack b3 j < 5000)
    (hmod : (a1 + a2) % powBMod m=(b1 + b2 + b3) % powBMod m) :
    unpack a1 e + unpack a2 e=unpack b1 e + unpack b2 e + unpack b3 e:=by
  have hmodL : [a1,a2].sum % powBMod m=[b1,b2,b3].sum % powBMod m:=by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] at hmod ⊢
    exact hmod
  have hlane:=unpack_sum_mod_powB [a1,a2] [b1,b2,b3] m hm
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,B]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      have:=ha1 j hj10; have:=ha2 j hj10; omega)
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,B]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      have:=hb1 j hj10; have:=hb2 j hj10; have:=hb3 j hj10; omega)
    hmodL e he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hlane
  omega
private theorem unpack_fd3 {a1 a2 a3 a4 b1 b2 b3 b4 b5 m e : Nat} (hm : m ≤ 11) (he : e < m)
    (ha1 : ∀ j ≤ 10,unpack a1 j < 2048) (ha2 : ∀ j ≤ 10,unpack a2 j < 2048)
    (ha3 : ∀ j ≤ 10,unpack a3 j < 2048) (ha4 : ∀ j ≤ 10,unpack a4 j < 2048)
    (hb1 : ∀ j ≤ 10,unpack b1 j < 2048) (hb2 : ∀ j ≤ 10,unpack b2 j < 2048)
    (hb3 : ∀ j ≤ 10,unpack b3 j < 2048) (hb4 : ∀ j ≤ 10,unpack b4 j < 2048)
    (hb5 : ∀ j ≤ 10,unpack b5 j < 2048)
    (hmod : (a1 + a2 + a3 + a4) % powBMod m=(b1 + b2 + b3 + b4 + b5) % powBMod m) :
    unpack a1 e + unpack a2 e + unpack a3 e + unpack a4 e =
    unpack b1 e + unpack b2 e + unpack b3 e + unpack b4 e + unpack b5 e:=by
  have hmodL : [a1,a2,a3,a4].sum % powBMod m=[b1,b2,b3,b4,b5].sum % powBMod m:=by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] at hmod ⊢
    exact hmod
  have hlane:=unpack_sum_mod_powB [a1,a2,a3,a4] [b1,b2,b3,b4,b5] m hm
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,B]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      have:=ha1 j hj10; have:=ha2 j hj10; have:=ha3 j hj10; have:=ha4 j hj10; omega)
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,B]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      have:=hb1 j hj10; have:=hb2 j hj10; have:=hb3 j hj10; have:=hb4 j hj10
      have:=hb5 j hj10; omega)
    hmodL e he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hlane
  omega
private theorem unpack_fd4 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 b9 m e : Nat}
    (hm : m ≤ 11) (he : e < m)
    (ha1 : ∀ j ≤ 10,unpack a1 j < 1024) (ha2 : ∀ j ≤ 10,unpack a2 j < 1024)
    (ha3 : ∀ j ≤ 10,unpack a3 j < 1024) (ha4 : ∀ j ≤ 10,unpack a4 j < 1024)
    (ha5 : ∀ j ≤ 10,unpack a5 j < 1024) (ha6 : ∀ j ≤ 10,unpack a6 j < 1024)
    (ha7 : ∀ j ≤ 10,unpack a7 j < 1024) (ha8 : ∀ j ≤ 10,unpack a8 j < 1024)
    (hb1 : ∀ j ≤ 10,unpack b1 j < 1024) (hb2 : ∀ j ≤ 10,unpack b2 j < 1024)
    (hb3 : ∀ j ≤ 10,unpack b3 j < 1024) (hb4 : ∀ j ≤ 10,unpack b4 j < 1024)
    (hb5 : ∀ j ≤ 10,unpack b5 j < 1024) (hb6 : ∀ j ≤ 10,unpack b6 j < 1024)
    (hb7 : ∀ j ≤ 10,unpack b7 j < 1024) (hb8 : ∀ j ≤ 10,unpack b8 j < 1024)
    (hb9 : ∀ j ≤ 10,unpack b9 j < 1024)
    (hmod : (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) % powBMod m =
            (b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) % powBMod m) :
    unpack a1 e + unpack a2 e + unpack a3 e + unpack a4 e +
    unpack a5 e + unpack a6 e + unpack a7 e + unpack a8 e =
    unpack b1 e + unpack b2 e + unpack b3 e + unpack b4 e +
    unpack b5 e + unpack b6 e + unpack b7 e + unpack b8 e + unpack b9 e:=by
  have hmodL : [a1,a2,a3,a4,a5,a6,a7,a8].sum % powBMod m =
               [b1,b2,b3,b4,b5,b6,b7,b8,b9].sum % powBMod m:=by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] at hmod ⊢
    exact hmod
  have hlane:=unpack_sum_mod_powB
    [a1,a2,a3,a4,a5,a6,a7,a8] [b1,b2,b3,b4,b5,b6,b7,b8,b9] m hm
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,B]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      have:=ha1 j hj10; have:=ha2 j hj10; have:=ha3 j hj10; have:=ha4 j hj10
      have:=ha5 j hj10; have:=ha6 j hj10; have:=ha7 j hj10; have:=ha8 j hj10; omega)
    (fun j hj=>by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,B]
      have hj10:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hm)
      have:=hb1 j hj10; have:=hb2 j hj10; have:=hb3 j hj10; have:=hb4 j hj10
      have:=hb5 j hj10; have:=hb6 j hj10; have:=hb7 j hj10; have:=hb8 j hj10
      have:=hb9 j hj10; omega)
    hmodL e he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hlane
  omega
def checkFD1Loop (rem : Nat) (h c : DTree 1) : Bool :=
 all10 fun a =>
  if a ≤ rem then
   let m:=min 11 (rem - a + 1)
   let mod:=powBMod m
   let lhs:=childTree c (a + 1)
   let rhs:=childTree c a + prefixLeaf (childTree h a)
   lhs % mod == rhs % mod
  else true
def checkCDF1 (h c : DTree 1) : Bool :=
 allLeaves 1 (lanesLt 9307) c &&
 allLeaves 1 (fun v=>decide (sumLeaf v < 5000)) h &&
 checkZeroBorder 1 c &&
 checkFD1Loop 16 h c
theorem strictCdf_of_checkCDF1 {h c : DTree 1} {f : List Nat→ Nat}
    (hh : Sem h f) (hmass : boxSum 1 f < B) (hchk : checkCDF1 h c=true) :
    StrictCdfSemAt 17 1 c (prefSum 1 f):=by
  simp only [checkCDF1,Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hcLt,hhLt⟩,hzb⟩,hfd⟩
  have hfdAt : ∀ a ≤ 9,a ≤ 16→
      lookupLeaf c [a + 1] % powBMod (min 11 (16 - a + 1)) =
      (lookupLeaf c [a] + prefixLeaf (lookupLeaf h [a])) % powBMod (min 11 (16 - a + 1)):=by
    intro a ha harem
    have hstep:=all10_spec hfd a ha
    rw [if_pos harem,beq_iff_eq] at hstep
    rw [← lookupLeaf_childTree,← lookupLeaf_childTree,← lookupLeaf_childTree]
    exact hstep
  have hh0 : (fun v=>decide (sumLeaf v < 5000)) 0=true :=
    decide_eq_true (by rw [sumLeaf_zero]; decide)
  have hmain : ∀ (a : Nat),a ≤ 10→ ∀ e ≤ 10,a + e ≤ 17→
      unpack (lookupLeaf c [a]) e=prefSum 1 f [a,e]:=by
    intro a
    induction a with
    | zero =>
      intro _ e _ _
      rw [checkZeroBorder_spec hzb [0] rfl (by simp) ⟨0, List.mem_cons_self, rfl⟩,
          prefSum_zero_head,unpack,Nat.zero_div,Nat.zero_mod]
    | succ a ih =>
      intro ha e he hsum
      have hca1 : ∀ j ≤ 10,unpack (lookupLeaf c [a + 1]) j < 9307 :=
        lanesLt_spec (allLeaves_lookupLeaf (lanesLt_zero (by decide)) hcLt [a + 1] rfl (by simp; omega))
      have hca0 : ∀ j ≤ 10,unpack (lookupLeaf c [a]) j < 9307 :=
        lanesLt_spec (allLeaves_lookupLeaf (lanesLt_zero (by decide)) hcLt [a] rfl (by simp; omega))
      have hha:=leaf_prefix_spec hh hmass [a] rfl (by simp; omega)
      dsimp only [List.cons_append,List.nil_append] at hha
      have hsum_h : sumLeaf (lookupLeaf h [a]) < 5000 :=
        of_decide_eq_true (allLeaves_lookupLeaf hh0 hhLt [a] rfl (by simp; omega))
      have hph : ∀ j ≤ 10,unpack (prefixLeaf (lookupLeaf h [a])) j < 5000:=fun j hj=>by
        rw [hha.2 j hj]
        have:=pref11_le_sum11 (fun r=>f [a,r]) hj
        rw [← hha.1] at this; omega
      have hlane:=unpack_fd1 (m:=min 11 (16 - a + 1)) (e:=e)
        (Nat.min_le_left _ _) (by omega) hca1 hca0 hph (hfdAt a (by omega) (by omega))
      rw [hlane,ih (by omega) e he (by omega),hha.2 e he,← prefSum_fd1 f (a:=a) (by omega) he]
  intro u hu hsum
  obtain ⟨a,ds,ha,hds,rfl⟩:=(validCoord_succ_iff 0 u).mp hu
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff ds).mp hds
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hsum
  rw [show [a,e]=[a] ++ [e] from rfl,lookupTree_eq_unpack_lookupLeaf c [a] e rfl]
  exact hmain a ha e he hsum
def checkFD2B (rem : Nat) (h0 : DTree 1) (c0 c1 : DTree 1) : Bool :=
 all10 fun b =>
  if b ≤ rem then
   let m:=min 11 (rem - b + 1)
   let mod:=powBMod m
   let lhs:=childTree c1 (b + 1) + childTree c0 b
   let rhs:=childTree c1 b + childTree c0 (b + 1) + prefixLeaf (childTree h0 b)
   lhs % mod == rhs % mod
  else true
def checkFD2Loop (rem : Nat) (h c : DTree 2) : Bool :=
 all10 fun a =>
  if a ≤ rem then checkFD2B (rem - a) (childTree h a) (childTree c a) (childTree c (a + 1))
  else true
def checkCDF2 (h c : DTree 2) : Bool :=
 allLeaves 2 (lanesLt 5000) c &&
 allLeaves 2 (fun v=>decide (sumLeaf v < 5000)) h &&
 checkZeroBorder 2 c &&
 checkFD2Loop 15 h c
theorem strictCdf_of_checkCDF2 {h c : DTree 2} {f : List Nat→ Nat}
    (hh : Sem h f) (hmass : boxSum 2 f < B) (hchk : checkCDF2 h c=true) :
    StrictCdfSemAt 17 2 c (prefSum 2 f):=by
  simp only [checkCDF2,Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hcLt,hhLt⟩,hzb⟩,hfd⟩
  have hfdAt : ∀ a ≤ 9,∀ b ≤ 9,a + b ≤ 15→
      (lookupLeaf c [a + 1,b + 1] + lookupLeaf c [a,b]) % powBMod (min 11 (15 - a - b + 1)) =
      (lookupLeaf c [a + 1,b] + lookupLeaf c [a,b + 1] + prefixLeaf (lookupLeaf h [a,b])) %
        powBMod (min 11 (15 - a - b + 1)):=by
    intro a ha b hb hab
    have hstepA:=all10_spec hfd a ha
    rw [if_pos (by omega : a ≤ 15)] at hstepA
    have hstepB:=all10_spec hstepA b hb
    rw [if_pos (by omega : b ≤ 15 - a),beq_iff_eq] at hstepB
    simp only [← lookupLeaf_childTree]
    exact hstepB
  have hh0 : (fun v=>decide (sumLeaf v < 5000)) 0=true :=
    decide_eq_true (by rw [sumLeaf_zero]; decide)
  have hmain : ∀ (a : Nat),a ≤ 10→ ∀ (b : Nat),b ≤ 10→ ∀ e ≤ 10,a + b + e ≤ 17→
      unpack (lookupLeaf c [a,b]) e=prefSum 2 f [a,b,e]:=by
    intro a
    induction a with
    | zero =>
      intro _ b hb e _ _
      rw [checkZeroBorder_spec hzb [0, b] rfl (by simp [hb]) ⟨0, List.mem_cons_self, rfl⟩,
          prefSum_zero_head,unpack,Nat.zero_div,Nat.zero_mod]
    | succ a iha =>
      intro ha b
      induction b with
      | zero =>
        intro _ e _ _
        rw [checkZeroBorder_spec hzb [a + 1, 0] rfl (by simp [ha]) ⟨0, by simp, rfl⟩,
            prefSum_zero_any 2 f [a + 1,0,e] rfl ⟨0,by simp,rfl⟩,
            unpack,Nat.zero_div,Nat.zero_mod]
      | succ b ihb =>
        intro hb e he hsum
        have hltC : ∀ x y,x ≤ 10→ y ≤ 10→ ∀ j ≤ 10,unpack (lookupLeaf c [x,y]) j < 5000 :=
          fun x y hx hy=>lanesLt_spec (allLeaves_lookupLeaf (lanesLt_zero (by decide)) hcLt [x,y] rfl (by simp [hx,hy]))
        have hhab:=leaf_prefix_spec hh hmass [a,b] rfl (by simp; omega)
        dsimp only [List.cons_append,List.nil_append] at hhab
        have hsum_h : sumLeaf (lookupLeaf h [a,b]) < 5000 :=
          of_decide_eq_true (allLeaves_lookupLeaf hh0 hhLt [a,b] rfl (by simp; omega))
        have hph : ∀ j ≤ 10,unpack (prefixLeaf (lookupLeaf h [a,b])) j < 5000:=fun j hj=>by
          rw [hhab.2 j hj]
          have:=pref11_le_sum11 (fun r=>f [a,b,r]) hj
          rw [← hhab.1] at this; omega
        have hlane:=unpack_fd2 (m:=min 11 (15 - a - b + 1)) (e:=e)
          (Nat.min_le_left _ _) (by omega)
          (hltC (a + 1) (b + 1) ha hb) (hltC a b (by omega) (by omega))
          (hltC (a + 1) b ha (by omega)) (hltC a (b + 1) (by omega) hb) hph
          (hfdAt a (by omega) b (by omega) (by omega))
        rw [iha (by omega) b (by omega) e he (by omega),
            ihb (by omega) e he (by omega),
            iha (by omega) (b + 1) hb e he (by omega),
            hhab.2 e he] at hlane
        have hfd_p:=prefSum_fd2 f (a:=a) (b:=b) (e:=e) (by omega) (by omega) he
        omega
  intro u hu hsum
  obtain ⟨a,r1,ha,hr1,rfl⟩:=(validCoord_succ_iff 1 u).mp hu
  obtain ⟨b,r2,hb,hr2,rfl⟩:=(validCoord_succ_iff 0 r1).mp hr1
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff r2).mp hr2
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hsum
  rw [show [a,b,e]=[a,b] ++ [e] from rfl,lookupTree_eq_unpack_lookupLeaf c [a,b] e rfl]
  exact hmain a ha b hb e he (by omega)
def checkFD3C (rem : Nat) (h00 : DTree 1) (c00 c01 c10 c11 : DTree 1) : Bool :=
 all10 fun c =>
   if c ≤ rem then
     let m:=min 11 (rem - c + 1)
     let mod:=powBMod m
     let lhs:=childTree c11 (c + 1) + childTree c10 c + childTree c01 c + childTree c00 (c + 1)
     let rhs := childTree c11 c + childTree c10 (c + 1) + childTree c01 (c + 1) + childTree c00 c +
                prefixLeaf (childTree h00 c)
     lhs % mod == rhs % mod
   else true
def checkFD3B (rem : Nat) (h0 : DTree 2) (c0 c1 : DTree 2) : Bool :=
 all10 fun b =>
  if b ≤ rem then
   checkFD3C (rem - b) (childTree h0 b)
    (childTree c0 b) (childTree c0 (b + 1)) (childTree c1 b) (childTree c1 (b + 1))
  else true
def checkFD3Loop (rem : Nat) (h c : DTree 3) : Bool :=
 all10 fun a =>
  if a ≤ rem then checkFD3B (rem - a) (childTree h a) (childTree c a) (childTree c (a + 1))
  else true
def checkCDF3 (h c : DTree 3) : Bool :=
 allLeaves 3 (lanesLt 2048) c &&
 allLeaves 3 (fun v=>decide (sumLeaf v < 2048)) h &&
 checkZeroBorder 3 c &&
 checkFD3Loop 14 h c
theorem strictCdf_of_checkCDF3 {h c : DTree 3} {f : List Nat→ Nat}
    (hh : Sem h f) (hmass : boxSum 3 f < B) (hchk : checkCDF3 h c=true) :
    StrictCdfSemAt 17 3 c (prefSum 3 f):=by
  simp only [checkCDF3,Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hcLt,hhLt⟩,hzb⟩,hfd⟩
  have hfdAt : ∀ a ≤ 9,∀ b ≤ 9,∀ x ≤ 9,a + b + x ≤ 14→
      (lookupLeaf c [a + 1,b + 1,x + 1] + lookupLeaf c [a + 1,b,x] +
       lookupLeaf c [a,b + 1,x] + lookupLeaf c [a,b,x + 1]) %
        powBMod (min 11 (14 - a - b - x + 1)) =
      (lookupLeaf c [a + 1,b + 1,x] + lookupLeaf c [a + 1,b,x + 1] +
       lookupLeaf c [a,b + 1,x + 1] + lookupLeaf c [a,b,x] +
       prefixLeaf (lookupLeaf h [a, b, x])) %
        powBMod (min 11 (14 - a - b - x + 1)):=by
    intro a ha b hb x hx habx
    have hstepA:=all10_spec hfd a ha
    rw [if_pos (by omega : a ≤ 14)] at hstepA
    have hstepB:=all10_spec hstepA b hb
    rw [if_pos (by omega : b ≤ 14 - a)] at hstepB
    have hstepC:=all10_spec hstepB x hx
    rw [if_pos (by omega : x ≤ 14 - a - b),beq_iff_eq] at hstepC
    simp only [← lookupLeaf_childTree]
    exact hstepC
  have hh0 : (fun v=>decide (sumLeaf v < 2048)) 0=true :=
    decide_eq_true (by rw [sumLeaf_zero]; decide)
  have hmain : ∀ (a : Nat),a ≤ 10→ ∀ (b : Nat),b ≤ 10→ ∀ (x : Nat),x ≤ 10→
      ∀ e ≤ 10,a + b + x + e ≤ 17→
      unpack (lookupLeaf c [a,b,x]) e=prefSum 3 f [a,b,x,e]:=by
    intro a
    induction a with
    | zero =>
      intro _ b hb x hx e _ _
      rw [checkZeroBorder_spec hzb [0, b, x] rfl (by simp [hb, hx]) ⟨0, List.mem_cons_self, rfl⟩,
          prefSum_zero_head,unpack,Nat.zero_div,Nat.zero_mod]
    | succ a iha =>
      intro ha b
      induction b with
      | zero =>
        intro _ x hx e _ _
        rw [checkZeroBorder_spec hzb [a + 1, 0, x] rfl (by simp [ha, hx]) ⟨0, by simp, rfl⟩,
            prefSum_zero_any 3 f [a + 1,0,x,e] rfl ⟨0,by simp,rfl⟩,
            unpack,Nat.zero_div,Nat.zero_mod]
      | succ b ihb =>
        intro hb x
        induction x with
        | zero =>
          intro _ e _ _
          rw [checkZeroBorder_spec hzb [a + 1, b + 1, 0] rfl (by simp [ha, hb]) ⟨0, by simp, rfl⟩,
              prefSum_zero_any 3 f [a + 1,b + 1,0,e] rfl ⟨0,by simp,rfl⟩,
              unpack,Nat.zero_div,Nat.zero_mod]
        | succ x ihx =>
          intro hx e he hsum
          have hltC : ∀ u1 u2 u3,u1 ≤ 10→ u2 ≤ 10→ u3 ≤ 10→ ∀ j ≤ 10,
              unpack (lookupLeaf c [u1,u2,u3]) j < 2048 :=
            fun u1 u2 u3 h1 h2 h3 =>
              lanesLt_spec (allLeaves_lookupLeaf (lanesLt_zero (by decide)) hcLt [u1,u2,u3] rfl (by simp [h1,h2,h3]))
          have hhabx:=leaf_prefix_spec hh hmass [a,b,x] rfl (by simp; omega)
          dsimp only [List.cons_append,List.nil_append] at hhabx
          have hsum_h : sumLeaf (lookupLeaf h [a,b,x]) < 2048 :=
            of_decide_eq_true (allLeaves_lookupLeaf hh0 hhLt [a,b,x] rfl (by simp; omega))
          have hph : ∀ j ≤ 10,unpack (prefixLeaf (lookupLeaf h [a,b,x])) j < 2048:=fun j hj=>by
            rw [hhabx.2 j hj]
            have:=pref11_le_sum11 (fun r=>f [a,b,x,r]) hj
            rw [← hhabx.1] at this; omega
          have hlane:=unpack_fd3 (m:=min 11 (14 - a - b - x + 1)) (e:=e)
            (Nat.min_le_left _ _) (by omega)
            (hltC (a + 1) (b + 1) (x + 1) ha hb hx) (hltC (a + 1) b x ha (by omega) (by omega))
            (hltC a (b + 1) x (by omega) hb (by omega)) (hltC a b (x + 1) (by omega) (by omega) hx)
            (hltC (a + 1) (b + 1) x ha hb (by omega)) (hltC (a + 1) b (x + 1) ha (by omega) hx)
            (hltC a (b + 1) (x + 1) (by omega) hb hx) (hltC a b x (by omega) (by omega) (by omega)) hph
            (hfdAt a (by omega) b (by omega) x (by omega) (by omega))
          rw [ihb (by omega) x (by omega) e he (by omega),
              iha (by omega) (b + 1) hb x (by omega) e he (by omega),
              iha (by omega) b (by omega) (x + 1) hx e he (by omega),
              ihx (by omega) e he (by omega),
              ihb (by omega) (x + 1) hx e he (by omega),
              iha (by omega) (b + 1) hb (x + 1) hx e he (by omega),
              iha (by omega) b (by omega) x (by omega) e he (by omega),
              hhabx.2 e he] at hlane
          have hfd_p:=prefSum_fd3 f (a:=a) (b:=b) (c:=x) (e:=e) (by omega) (by omega) (by omega) he
          omega
  intro u hu hsum
  obtain ⟨a,r1,ha,hr1,rfl⟩:=(validCoord_succ_iff 2 u).mp hu
  obtain ⟨b,r2,hb,hr2,rfl⟩:=(validCoord_succ_iff 1 r1).mp hr1
  obtain ⟨x,r3,hx,hr3,rfl⟩:=(validCoord_succ_iff 0 r2).mp hr2
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff r3).mp hr3
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hsum
  rw [show [a,b,x,e]=[a,b,x] ++ [e] from rfl,lookupTree_eq_unpack_lookupLeaf c [a,b,x] e rfl]
  exact hmain a ha b hb x hx e he (by omega)
def checkFD4D (rem : Nat) (h000 : DTree 1)
   (c000 c001 c010 c011 c100 c101 c110 c111 : DTree 1) : Bool :=
 all10 fun d =>
   if d ≤ rem then
     let m:=min 11 (rem - d + 1)
     let mod:=powBMod m
     let lhs := childTree c111 (d + 1) + childTree c110 d + childTree c101 d + childTree c100 (d + 1) +
                childTree c011 d + childTree c010 (d + 1) + childTree c001 (d + 1) + childTree c000 d
     let rhs := childTree c111 d + childTree c110 (d + 1) + childTree c101 (d + 1) + childTree c100 d +
                childTree c011 (d + 1) + childTree c010 d + childTree c001 d + childTree c000 (d + 1) +
                prefixLeaf (childTree h000 d)
     lhs % mod == rhs % mod
   else true
def checkFD4C (rem : Nat) (h00 : DTree 2) (c00 c01 c10 c11 : DTree 2) : Bool :=
 all10 fun c =>
  if c ≤ rem then
   checkFD4D (rem - c) (childTree h00 c)
    (childTree c00 c) (childTree c00 (c + 1)) (childTree c01 c) (childTree c01 (c + 1))
    (childTree c10 c) (childTree c10 (c + 1)) (childTree c11 c) (childTree c11 (c + 1))
  else true
def checkFD4B (rem : Nat) (h0 : DTree 3) (c0 c1 : DTree 3) : Bool :=
 all10 fun b =>
  if b ≤ rem then
   checkFD4C (rem - b) (childTree h0 b)
    (childTree c0 b) (childTree c0 (b + 1)) (childTree c1 b) (childTree c1 (b + 1))
  else true
def checkFD4Loop (rem : Nat) (h c : DTree 4) : Bool :=
 all10 fun a =>
  if a ≤ rem then checkFD4B (rem - a) (childTree h a) (childTree c a) (childTree c (a + 1))
  else true
def checkCDF4 (h c : DTree 4) : Bool :=
 allLeaves 4 (lanesLt 1024) c &&
 allLeaves 4 (fun v=>decide (sumLeaf v < 1024)) h &&
 checkZeroBorder 4 c &&
 checkFD4Loop 13 h c
theorem strictCdf_of_checkCDF4 {h c : DTree 4} {f : List Nat→ Nat}
    (hh : Sem h f) (hmass : boxSum 4 f < B) (hchk : checkCDF4 h c=true) :
    StrictCdfSemAt 17 4 c (prefSum 4 f):=by
  simp only [checkCDF4,Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hcLt,hhLt⟩,hzb⟩,hfd⟩
  have hfdAt : ∀ a ≤ 9,∀ b ≤ 9,∀ x ≤ 9,∀ d ≤ 9,a + b + x + d ≤ 13→
      (lookupLeaf c [a + 1,b + 1,x + 1,d + 1] + lookupLeaf c [a + 1,b + 1,x,d] +
       lookupLeaf c [a + 1,b,x + 1,d] + lookupLeaf c [a + 1,b,x,d + 1] +
       lookupLeaf c [a,b + 1,x + 1,d] + lookupLeaf c [a,b + 1,x,d + 1] +
       lookupLeaf c [a,b,x + 1,d + 1] + lookupLeaf c [a,b,x,d]) %
        powBMod (min 11 (13 - a - b - x - d + 1)) =
      (lookupLeaf c [a + 1,b + 1,x + 1,d] + lookupLeaf c [a + 1,b + 1,x,d + 1] +
       lookupLeaf c [a + 1,b,x + 1,d + 1] + lookupLeaf c [a + 1,b,x,d] +
       lookupLeaf c [a,b + 1,x + 1,d + 1] + lookupLeaf c [a,b + 1,x,d] +
       lookupLeaf c [a,b,x + 1,d] + lookupLeaf c [a,b,x,d + 1] +
       prefixLeaf (lookupLeaf h [a, b, x, d])) %
        powBMod (min 11 (13 - a - b - x - d + 1)):=by
    intro a ha b hb x hx d hd habxd
    have hstepA:=all10_spec hfd a ha
    rw [if_pos (by omega : a ≤ 13)] at hstepA
    have hstepB:=all10_spec hstepA b hb
    rw [if_pos (by omega : b ≤ 13 - a)] at hstepB
    have hstepC:=all10_spec hstepB x hx
    rw [if_pos (by omega : x ≤ 13 - a - b)] at hstepC
    have hstepD:=all10_spec hstepC d hd
    rw [if_pos (by omega : d ≤ 13 - a - b - x),beq_iff_eq] at hstepD
    simp only [← lookupLeaf_childTree]
    exact hstepD
  have hh0 : (fun v=>decide (sumLeaf v < 1024)) 0=true :=
    decide_eq_true (by rw [sumLeaf_zero]; decide)
  have hmain : ∀ (a : Nat),a ≤ 10→ ∀ (b : Nat),b ≤ 10→ ∀ (x : Nat),x ≤ 10→
      ∀ (d : Nat),d ≤ 10→ ∀ e ≤ 10,a + b + x + d + e ≤ 17→
      unpack (lookupLeaf c [a,b,x,d]) e=prefSum 4 f [a,b,x,d,e]:=by
    intro a
    induction a with
    | zero =>
      intro _ b hb x hx d hd e _ _
      rw [checkZeroBorder_spec hzb [0, b, x, d] rfl (by simp [hb, hx, hd]) ⟨0, List.mem_cons_self, rfl⟩,
          prefSum_zero_head,unpack,Nat.zero_div,Nat.zero_mod]
    | succ a iha =>
      intro ha b
      induction b with
      | zero =>
        intro _ x hx d hd e _ _
        rw [checkZeroBorder_spec hzb [a + 1, 0, x, d] rfl (by simp [ha, hx, hd]) ⟨0, by simp, rfl⟩,
            prefSum_zero_any 4 f [a + 1,0,x,d,e] rfl ⟨0,by simp,rfl⟩,
            unpack,Nat.zero_div,Nat.zero_mod]
      | succ b ihb =>
        intro hb x
        induction x with
        | zero =>
          intro _ d hd e _ _
          rw [checkZeroBorder_spec hzb [a + 1, b + 1, 0, d] rfl (by simp [ha, hb, hd]) ⟨0, by simp, rfl⟩,
              prefSum_zero_any 4 f [a + 1,b + 1,0,d,e] rfl ⟨0,by simp,rfl⟩,
              unpack,Nat.zero_div,Nat.zero_mod]
        | succ x ihx =>
          intro hx d
          induction d with
          | zero =>
            intro _ e _ _
            rw [checkZeroBorder_spec hzb [a + 1, b + 1, x + 1, 0] rfl (by simp [ha, hb, hx]) ⟨0, by simp, rfl⟩,
                prefSum_zero_any 4 f [a + 1,b + 1,x + 1,0,e] rfl ⟨0,by simp,rfl⟩,
                unpack,Nat.zero_div,Nat.zero_mod]
          | succ d ihd =>
            intro hd e he hsum
            have hltC : ∀ u1 u2 u3 u4,u1 ≤ 10→ u2 ≤ 10→ u3 ≤ 10→ u4 ≤ 10→ ∀ j ≤ 10,
                unpack (lookupLeaf c [u1,u2,u3,u4]) j < 1024 :=
              fun u1 u2 u3 u4 h1 h2 h3 h4 =>
                lanesLt_spec (allLeaves_lookupLeaf (lanesLt_zero (by decide)) hcLt [u1,u2,u3,u4] rfl (by simp [h1,h2,h3,h4]))
            have hhabxd:=leaf_prefix_spec hh hmass [a,b,x,d] rfl (by simp; omega)
            dsimp only [List.cons_append,List.nil_append] at hhabxd
            have hsum_h : sumLeaf (lookupLeaf h [a,b,x,d]) < 1024 :=
              of_decide_eq_true (allLeaves_lookupLeaf hh0 hhLt [a,b,x,d] rfl (by simp; omega))
            have hph : ∀ j ≤ 10,unpack (prefixLeaf (lookupLeaf h [a,b,x,d])) j < 1024:=fun j hj=>by
              rw [hhabxd.2 j hj]
              have:=pref11_le_sum11 (fun r=>f [a,b,x,d,r]) hj
              rw [← hhabxd.1] at this; omega
            have hlane:=unpack_fd4 (m:=min 11 (13 - a - b - x - d + 1)) (e:=e)
              (Nat.min_le_left _ _) (by omega)
              (hltC (a + 1) (b + 1) (x + 1) (d + 1) ha hb hx hd)
              (hltC (a + 1) (b + 1) x d ha hb (by omega) (by omega))
              (hltC (a + 1) b (x + 1) d ha (by omega) hx (by omega))
              (hltC (a + 1) b x (d + 1) ha (by omega) (by omega) hd)
              (hltC a (b + 1) (x + 1) d (by omega) hb hx (by omega))
              (hltC a (b + 1) x (d + 1) (by omega) hb (by omega) hd)
              (hltC a b (x + 1) (d + 1) (by omega) (by omega) hx hd)
              (hltC a b x d (by omega) (by omega) (by omega) (by omega))
              (hltC (a + 1) (b + 1) (x + 1) d ha hb hx (by omega))
              (hltC (a + 1) (b + 1) x (d + 1) ha hb (by omega) hd)
              (hltC (a + 1) b (x + 1) (d + 1) ha (by omega) hx hd)
              (hltC (a + 1) b x d ha (by omega) (by omega) (by omega))
              (hltC a (b + 1) (x + 1) (d + 1) (by omega) hb hx hd)
              (hltC a (b + 1) x d (by omega) hb (by omega) (by omega))
              (hltC a b (x + 1) d (by omega) (by omega) hx (by omega))
              (hltC a b x (d + 1) (by omega) (by omega) (by omega) hd)
              hph
              (hfdAt a (by omega) b (by omega) x (by omega) d (by omega) (by omega))
            rw [ihx (by omega) d (by omega) e he (by omega),
                ihb (by omega) (x + 1) hx d (by omega) e he (by omega),
                ihb (by omega) x (by omega) (d + 1) hd e he (by omega),
                iha (by omega) (b + 1) hb (x + 1) hx d (by omega) e he (by omega),
                iha (by omega) (b + 1) hb x (by omega) (d + 1) hd e he (by omega),
                iha (by omega) b (by omega) (x + 1) hx (d + 1) hd e he (by omega),
                iha (by omega) b (by omega) x (by omega) d (by omega) e he (by omega),
                ihd (by omega) e he (by omega),
                ihx (by omega) (d + 1) hd e he (by omega),
                ihb (by omega) (x + 1) hx (d + 1) hd e he (by omega),
                ihb (by omega) x (by omega) d (by omega) e he (by omega),
                iha (by omega) (b + 1) hb (x + 1) hx (d + 1) hd e he (by omega),
                iha (by omega) (b + 1) hb x (by omega) d (by omega) e he (by omega),
                iha (by omega) b (by omega) (x + 1) hx d (by omega) e he (by omega),
                iha (by omega) b (by omega) x (by omega) (d + 1) hd e he (by omega),
                hhabxd.2 e he] at hlane
            have hfd_p:=prefSum_fd4 f (a:=a) (b:=b) (c:=x) (d:=d) (e:=e)
              (by omega) (by omega) (by omega) (by omega) he
            omega
  intro u hu hsum
  obtain ⟨a,r1,ha,hr1,rfl⟩:=(validCoord_succ_iff 3 u).mp hu
  obtain ⟨b,r2,hb,hr2,rfl⟩:=(validCoord_succ_iff 2 r1).mp hr1
  obtain ⟨x,r3,hx,hr3,rfl⟩:=(validCoord_succ_iff 1 r2).mp hr2
  obtain ⟨d,r4,hd,hr4,rfl⟩:=(validCoord_succ_iff 0 r3).mp hr3
  obtain ⟨e,he,rfl⟩:=(validCoord_zero_iff r4).mp hr4
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hsum
  rw [show [a,b,x,d,e]=[a,b,x,d] ++ [e] from rfl,lookupTree_eq_unpack_lookupLeaf c [a,b,x,d] e rfl]
  exact hmain a ha b hb x hx d hd e he (by omega)
structure Row15 where
 c0 : Nat
 c1 : Nat
 c2 : Nat
 c3 : Nat
 c4 : Nat
 c5 : Nat
 c6 : Nat
 c7 : Nat
 c8 : Nat
 c9 : Nat
 c10 : Nat
 c11 : Nat
 c12 : Nat
 c13 : Nat
 c14 : Nat
namespace Row15
def zero : Row15:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def get (r : Row15) : Nat→ Nat
 | 0=>r.c0
 | 1=>r.c1
 | 2=>r.c2
 | 3=>r.c3
 | 4=>r.c4
 | 5=>r.c5
 | 6=>r.c6
 | 7=>r.c7
 | 8=>r.c8
 | 9=>r.c9
 | 10=>r.c10
 | 11=>r.c11
 | 12=>r.c12
 | 13=>r.c13
 | _=>r.c14
def beq (a b : Row15) : Bool :=
 a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2 && a.c3 == b.c3 && a.c4 == b.c4 &&
 a.c5 == b.c5 && a.c6 == b.c6 && a.c7 == b.c7 && a.c8 == b.c8 && a.c9 == b.c9 &&
 a.c10 == b.c10 && a.c11 == b.c11 && a.c12 == b.c12 && a.c13 == b.c13 && a.c14 == b.c14
theorem beq_eq {a b : Row15} (h : beq a b=true) : a=b:=by
  cases a; cases b
  simp only [beq,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl
def addScaled (r : Row15) (w p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Nat) : Row15 :=
 ⟨r.c0 + w,r.c1 + w * p1,r.c2 + w * p2,r.c3 + w * p3,r.c4 + w * p4,
  r.c5 + w * p5,r.c6 + w * p6,r.c7 + w * p7,r.c8 + w * p8,r.c9 + w * p9,
  r.c10 + w * p10,r.c11 + w * p11,r.c12 + w * p12,r.c13 + w * p13,r.c14 + w * p14⟩
def addDiff (r : Row15) (w : Nat)
   (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Nat)
   (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Nat) : Row15 :=
 ⟨r.c0,
  r.c1 + w * (p1 - q1),r.c2 + w * (p2 - q2),r.c3 + w * (p3 - q3),r.c4 + w * (p4 - q4),
  r.c5 + w * (p5 - q5),r.c6 + w * (p6 - q6),r.c7 + w * (p7 - q7),r.c8 + w * (p8 - q8),
  r.c9 + w * (p9 - q9),r.c10 + w * (p10 - q10),r.c11 + w * (p11 - q11),r.c12 + w * (p12 - q12),
  r.c13 + w * (p13 - q13),r.c14 + w * (p14 - q14)⟩
theorem get_zero (t : Nat) : zero.get t=0:=by
 match t with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | _ + 14=>rfl
theorem get_addScaled (r : Row15) (w cb : Nat) {t : Nat} (ht : t < 15) :
    let p1:=cb; let p2:=p1 * cb; let p3:=p2 * cb; let p4:=p3 * cb
    let p5:=p4 * cb; let p6:=p5 * cb; let p7:=p6 * cb; let p8:=p7 * cb
    let p9:=p8 * cb; let p10:=p9 * cb; let p11:=p10 * cb; let p12:=p11 * cb
    let p13:=p12 * cb; let p14:=p13 * cb
    (r.addScaled w p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14).get t=r.get t + w * cb ^ t:=by
  have hc : t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7 ∨
      t=8∨t=9∨t=10∨t=11∨t=12∨t=13∨t=14:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [addScaled,get,Nat.pow_succ]
theorem get_addDiff (r : Row15) (w cbFull cbHi : Nat) {t : Nat} (ht1 : 1 ≤ t) (ht : t < 15) :
    let p1:=cbFull; let p2:=p1 * cbFull; let p3:=p2 * cbFull; let p4:=p3 * cbFull
    let p5:=p4 * cbFull; let p6:=p5 * cbFull; let p7:=p6 * cbFull; let p8:=p7 * cbFull
    let p9:=p8 * cbFull; let p10:=p9 * cbFull; let p11:=p10 * cbFull; let p12:=p11 * cbFull
    let p13:=p12 * cbFull; let p14:=p13 * cbFull
    let q1:=cbHi; let q2:=q1 * cbHi; let q3:=q2 * cbHi; let q4:=q3 * cbHi
    let q5:=q4 * cbHi; let q6:=q5 * cbHi; let q7:=q6 * cbHi; let q8:=q7 * cbHi
    let q9:=q8 * cbHi; let q10:=q9 * cbHi; let q11:=q10 * cbHi; let q12:=q11 * cbHi
    let q13:=q12 * cbHi; let q14:=q13 * cbHi
    (r.addDiff w p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
                 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14).get t =
      r.get t + w * (cbFull ^ t - cbHi ^ t):=by
  have hc : t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7 ∨
      t=8∨t=9∨t=10∨t=11∨t=12∨t=13∨t=14:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [addDiff,get,Nat.pow_succ]
end Row15
structure Grid5 where
 r1 : Row15
 r2 : Row15
 r3 : Row15
 r4 : Row15
 r5 : Row15
namespace Grid5
def zero : Grid5:=⟨Row15.zero,Row15.zero,Row15.zero,Row15.zero,Row15.zero⟩
def get (g : Grid5) (n t : Nat) : Nat :=
 match n with
 | 1=>g.r1.get t
 | 2=>g.r2.get t
 | 3=>g.r3.get t
 | 4=>g.r4.get t
 | _=>g.r5.get t
def beq (a b : Grid5) : Bool :=
 Row15.beq a.r1 b.r1 && Row15.beq a.r2 b.r2 && Row15.beq a.r3 b.r3 &&
 Row15.beq a.r4 b.r4 && Row15.beq a.r5 b.r5
theorem beq_eq {a b : Grid5} (h : beq a b=true) : a=b:=by
  cases a; cases b
  simp only [beq,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩
  rw [Row15.beq_eq h1,Row15.beq_eq h2,Row15.beq_eq h3,Row15.beq_eq h4,Row15.beq_eq h5]
def addPow (acc : Grid5) (s1 s2 s3 s4 s5 cb : Nat) : Grid5 :=
 let p1:=cb
 let p2:=p1 * cb
 let p3:=p2 * cb
 let p4:=p3 * cb
 let p5:=p4 * cb
 let p6:=p5 * cb
 let p7:=p6 * cb
 let p8:=p7 * cb
 let p9:=p8 * cb
 let p10:=p9 * cb
 let p11:=p10 * cb
 let p12:=p11 * cb
 let p13:=p12 * cb
 let p14:=p13 * cb
 ⟨acc.r1.addScaled s1 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
  acc.r2.addScaled s2 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
  acc.r3.addScaled s3 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
  acc.r4.addScaled s4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
  acc.r5.addScaled s5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14⟩
theorem get_zero (n t : Nat) : zero.get n t=0:=by
 cases n with
 | zero=>exact Row15.get_zero t
 | succ n =>
  match n with
  | 0 | 1 | 2 | 3 | _ + 4=>exact Row15.get_zero t
theorem get_addPow (acc : Grid5) (s1 s2 s3 s4 s5 cb : Nat) {n t : Nat}
    (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (ht : t < 15) :
    (acc.addPow s1 s2 s3 s4 s5 cb).get n t =
      acc.get n t + (match n with | 1=>s1 | 2=>s2 | 3=>s3 | 4=>s4 | _=>s5) * cb ^ t:=by
  have hc : n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    exact Row15.get_addScaled _ _ cb ht
end Grid5
structure Grid6 where
 r0 : Row15
 r1 : Row15
 r2 : Row15
 r3 : Row15
 r4 : Row15
 r5 : Row15
namespace Grid6
def zero : Grid6:=⟨Row15.zero,Row15.zero,Row15.zero,Row15.zero,Row15.zero,Row15.zero⟩
def get (g : Grid6) (n t : Nat) : Nat :=
 match n with
 | 0=>g.r0.get t
 | 1=>g.r1.get t
 | 2=>g.r2.get t
 | 3=>g.r3.get t
 | 4=>g.r4.get t
 | _=>g.r5.get t
def beq (a b : Grid6) : Bool :=
 Row15.beq a.r0 b.r0 && Row15.beq a.r1 b.r1 && Row15.beq a.r2 b.r2 &&
 Row15.beq a.r3 b.r3 && Row15.beq a.r4 b.r4 && Row15.beq a.r5 b.r5
theorem beq_eq {a b : Grid6} (h : beq a b=true) : a=b:=by
  cases a; cases b
  simp only [beq,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
  rw [Row15.beq_eq h0,Row15.beq_eq h1,Row15.beq_eq h2,Row15.beq_eq h3,Row15.beq_eq h4,Row15.beq_eq h5]
def addLo (acc : Grid6) (mult ca cbFull cbHi : Nat) : Grid6 :=
 if ca == 0 && cbFull == cbHi then acc
 else
   let p1:=cbFull
   let p2:=p1 * cbFull
   let p3:=p2 * cbFull
   let p4:=p3 * cbFull
   let p5:=p4 * cbFull
   let p6:=p5 * cbFull
   let p7:=p6 * cbFull
   let p8:=p7 * cbFull
   let p9:=p8 * cbFull
   let p10:=p9 * cbFull
   let p11:=p10 * cbFull
   let p12:=p11 * cbFull
   let p13:=p12 * cbFull
   let p14:=p13 * cbFull
   let r0' :=
     if cbFull == cbHi then acc.r0
     else
       let q1:=cbHi
       let q2:=q1 * cbHi
       let q3:=q2 * cbHi
       let q4:=q3 * cbHi
       let q5:=q4 * cbHi
       let q6:=q5 * cbHi
       let q7:=q6 * cbHi
       let q8:=q7 * cbHi
       let q9:=q8 * cbHi
       let q10:=q9 * cbHi
       let q11:=q10 * cbHi
       let q12:=q11 * cbHi
       let q13:=q12 * cbHi
       let q14:=q13 * cbHi
       acc.r0.addDiff mult p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
                           q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
   if ca == 0 then
     ⟨r0',acc.r1,acc.r2,acc.r3,acc.r4,acc.r5⟩
   else
     let w1:=mult * ca
     let w2:=w1 * ca
     let w3:=w2 * ca
     let w4:=w3 * ca
     let w5:=w4 * ca
     ⟨r0',
      acc.r1.addScaled w1 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
      acc.r2.addScaled w2 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
      acc.r3.addScaled w3 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
      acc.r4.addScaled w4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14,
      acc.r5.addScaled w5 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14⟩
theorem get_zero (n t : Nat) : zero.get n t=0:=by
 match n with
 | 0 | 1 | 2 | 3 | 4 | _ + 5=>exact Row15.get_zero t
theorem get_addLo_pos (acc : Grid6) (mult ca cbFull cbHi : Nat) {n t : Nat}
    (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (ht : t < 15) :
    (acc.addLo mult ca cbFull cbHi).get n t=acc.get n t + mult * ca ^ n * cbFull ^ t:=by
  unfold addLo
  by_cases hca : ca=0
  · subst hca
    have hz : (0 : Nat) ^ n=0:=Nat.zero_pow (by omega)
    by_cases hcb : cbFull=cbHi
    · subst hcb; simp [hz]
    · simp only [beq_self_eq_true,beq_false_of_ne hcb,Bool.and_false,↓reduceIte,hz,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      have hc : n=1∨n=2∨n=3∨n=4∨n=5:=by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hcaf : (ca == 0)=false:=beq_false_of_ne hca
    simp only [hcaf,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    have hc : n=1∨n=2∨n=3∨n=4∨n=5:=by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> (
      refine (Row15.get_addScaled _ _ cbFull ht).trans ?_
      simp [get,Nat.pow_succ,Nat.mul_assoc])
theorem get_addLo_zero (acc : Grid6) (mult ca cbFull cbHi : Nat) {t : Nat}
    (ht1 : 1 ≤ t) (ht : t < 15) :
    (acc.addLo mult ca cbFull cbHi).get 0 t=acc.get 0 t + mult * (cbFull ^ t - cbHi ^ t):=by
  unfold addLo
  by_cases hcb : cbFull=cbHi
  · subst hcb
    simp only [beq_self_eq_true,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    by_cases hca : ca=0
    · subst hca; simp
    · simp [beq_false_of_ne hca,get]
  · have hcbf : (cbFull == cbHi)=false:=beq_false_of_ne hcb
    simp only [hcbf,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    by_cases hca : ca=0
    · subst hca
      simp only [beq_self_eq_true,↓reduceIte,get]
      exact Row15.get_addDiff acc.r0 mult cbFull cbHi ht1 ht
    · simp only [beq_false_of_ne hca,Bool.false_eq_true,↓reduceIte,get]
      exact Row15.get_addDiff acc.r0 mult cbFull cbHi ht1 ht
end Grid6
structure S5 where
 s1 : Nat
 s2 : Nat
 s3 : Nat
 s4 : Nat
 s5 : Nat
namespace S5
def zero : S5:=⟨0,0,0,0,0⟩
def get (s : S5) : Nat→ Nat
 | 1=>s.s1
 | 2=>s.s2
 | 3=>s.s3
 | 4=>s.s4
 | _=>s.s5
def add (a b : S5) : S5 :=
 ⟨a.s1 + b.s1,a.s2 + b.s2,a.s3 + b.s3,a.s4 + b.s4,a.s5 + b.s5⟩
def addLeaf (acc : S5) (mult ca : Nat) : S5 :=
 if mult == 0 || ca == 0 then acc
 else
  let w1:=mult * ca
  let w2:=w1 * ca
  let w3:=w2 * ca
  let w4:=w3 * ca
  let w5:=w4 * ca
  ⟨acc.s1 + w1,acc.s2 + w2,acc.s3 + w3,acc.s4 + w4,acc.s5 + w5⟩
theorem get_zero (n : Nat) : zero.get n=0:=by
 match n with | 0 | 1 | 2 | 3 | 4 | _ + 5=>rfl
theorem get_add (a b : S5) (n : Nat) : (a.add b).get n=a.get n + b.get n:=by
 match n with | 0 | 1 | 2 | 3 | 4 | _ + 5=>rfl
theorem get_addLeaf (acc : S5) (mult ca : Nat) {n : Nat} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    (acc.addLeaf mult ca).get n=acc.get n + mult * ca ^ n:=by
  unfold addLeaf
  by_cases hm : mult=0
  · subst hm; simp
  · by_cases hc : ca=0
    · subst hc; simp [Nat.zero_pow (by omega : 0 < n)]
    · simp only [beq_false_of_ne hm,beq_false_of_ne hc,Bool.or_self,Bool.false_eq_true,↓reduceIte]
      have hnc : n=1∨n=2∨n=3∨n=4∨n=5:=by omega
      rcases hnc with rfl | rfl | rfl | rfl | rfl <;>
        simp [get,Nat.pow_succ,Nat.mul_assoc]
end S5
def sumInnerLeaf (h cA : Nat) (acc : S5) : S5 :=
 let step (e : Nat) (a : S5) : S5:=a.addLeaf (unpack h e) (unpack cA e)
 let a1:=step 1 acc
 let a2:=step 2 a1
 let a3:=step 3 a2
 let a4:=step 4 a3
 let a5:=step 5 a4
 let a6:=step 6 a5
 let a7:=step 7 a6
 let a8:=step 8 a7
 let a9:=step 9 a8
 step 10 a9
def sumInner : (k : Nat)→ DTree k→ DTree k→ S5→ S5
 | 0,h,cA,acc=>sumInnerLeaf h cA acc
 | _ + 1,none,_,acc=>acc
 | _ + 1,_,none,acc=>acc
 | k + 1,some ch,some cc,acc =>
   let a1:=sumInner k ch.v1 cc.v1 acc
   let a2:=sumInner k ch.v2 cc.v2 a1
   let a3:=sumInner k ch.v3 cc.v3 a2
   let a4:=sumInner k ch.v4 cc.v4 a3
   let a5:=sumInner k ch.v5 cc.v5 a4
   let a6:=sumInner k ch.v6 cc.v6 a5
   let a7:=sumInner k ch.v7 cc.v7 a6
   let a8:=sumInner k ch.v8 cc.v8 a7
   let a9:=sumInner k ch.v9 cc.v9 a8
   sumInner k ch.v10 cc.v10 a9
private theorem sumInner_of_allZero : ∀ (k : Nat) {h cA : DTree k} {f : List Nat→ Nat},
    Sem h f→ (∀ u,ValidCoord k u→ f u=0)→ ∀ acc : S5,sumInner k h cA acc=acc
  | 0,vh,vc,f,⟨_,hvh⟩,hf0,acc=>by
    have hpack0 : vh=0:=hvh.trans (pack_congr fun d hd=>hf0 [d] ((validCoord_zero_iff _).mpr ⟨d,hd,rfl⟩))
    subst hpack0
    have hu0 : ∀ e,unpack 0 e=0:=fun e=>by unfold unpack; rw [Nat.zero_div,Nat.zero_mod]
    simp [sumInner,sumInnerLeaf,S5.addLeaf,hu0]
  | _ + 1,none,_,_,_,_,acc=>rfl
  | _ + 1,some _,none,_,_,_,acc=>rfl
  | k + 1,some ch,some cc,f,hn,hf0,acc=>by
    have hch : ∀ d ≤ 10,∀ a : S5,sumInner k (ch.get d) (cc.get d) a=a:=fun d hd a =>
      sumInner_of_allZero k (hn d hd)
        (fun ds hds=>hf0 (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩)) a
    simp only [sumInner]
    have e1:=hch 1 (by decide); have e2:=hch 2 (by decide); have e3:=hch 3 (by decide)
    have e4:=hch 4 (by decide); have e5:=hch 5 (by decide); have e6:=hch 6 (by decide)
    have e7:=hch 7 (by decide); have e8:=hch 8 (by decide); have e9:=hch 9 (by decide)
    have e10:=hch 10 (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
theorem sumInner_eq : ∀ (k b : Nat) {h cA : DTree k} {f fA : List Nat→ Nat},
    Sem h f→ ZeroAbove b k f→ StrictCdfSemAt b k cA fA→
    (∀ u,ValidCoord k u→ (∃ x ∈ u,x=0)→ fA u=0)→
    ∀ (acc : S5) {n : Nat},1 ≤ n→ n ≤ 5→
      (sumInner k h cA acc).get n=acc.get n + boxSum k (fun u=>f u * fA u ^ n)
  | 0,b,vh,vc,f,fA,⟨hbd,hvh⟩,hz,hcA,hfA0,acc,n,hn1,hn5=>by
    have hterm : ∀ d ≤ 10,unpack vh d * unpack vc d ^ n=f [d] * fA [d] ^ n:=by
      intro d hd
      rw [hvh,unpack_pack (fun j=>f [j]) hbd hd]
      by_cases hdb : d ≤ b
      · have hlook := hcA [d] ((validCoord_zero_iff _).mpr ⟨d, hd, rfl⟩) (by simpa using hdb)
        rw [lookupTree] at hlook; rw [hlook]
      · have hfz := hz [d] ((validCoord_zero_iff _).mpr ⟨d, hd, rfl⟩) (by simp; omega)
        simp [hfz]
    have h0 : f [0] * fA [0] ^ n=0:=by
      rw [hfA0 [0] ((validCoord_zero_iff _).mpr ⟨0, by decide, rfl⟩) ⟨0, List.mem_cons_self, rfl⟩,
          Nat.zero_pow (by omega),Nat.mul_zero]
    rw [boxSum_zero]
    unfold sumInner sumInnerLeaf sum11
    simp only [S5.get_addLeaf _ _ _ hn1 hn5, hterm 1 (by decide), hterm 2 (by decide),
      hterm 3 (by decide),hterm 4 (by decide),hterm 5 (by decide),hterm 6 (by decide),
      hterm 7 (by decide),hterm 8 (by decide),hterm 9 (by decide),hterm 10 (by decide),h0]
    omega
  | k + 1,_,none,_,f,fA,h0,_,_,_,acc,n,_,_=>by
    dsimp only [sumInner]
    have hbox0 : boxSum (k + 1) (fun u=>f u * fA u ^ n)=0 :=
      (boxSum_congr (k + 1) fun u hu=>by
        obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
        simp [h0 d ds hd hds]).trans (boxSum_zero_fn (k + 1))
    rw [hbox0,Nat.add_zero]
  | k + 1,b,some _,none,f,fA,_,hz,hcA,_,acc,n,hn1,_=>by
    dsimp only [sumInner]
    have hbox0 : boxSum (k + 1) (fun u=>f u * fA u ^ n)=0 :=
      (boxSum_congr (k + 1) fun u hu=>by
        by_cases hs : u.sum ≤ b
        · have hl:=hcA u hu hs
          obtain ⟨d,ds,_,_,rfl⟩:=(validCoord_succ_iff k u).mp hu
          simp only [lookupTree] at hl
          rw [← hl,Nat.zero_pow (by omega),Nat.mul_zero]
        · rw [hz u hu (by omega),Nat.zero_mul]).trans (boxSum_zero_fn (k + 1))
    rw [hbox0,Nat.add_zero]
  | k + 1,b,some ch,some cc,f,fA,hnode,hz,hcA,hfA0,acc,n,hn1,hn5=>by
    rw [boxSum_succ]
    have hbranch : ∀ d ≤ 10,1 ≤ d→ ∀ a : S5,
        (sumInner k (ch.get d) (cc.get d) a).get n =
          a.get n + boxSum k (fun ds=>f (d :: ds) * fA (d :: ds) ^ n):=by
      intro d hd _ a
      by_cases hdb : d ≤ b
      · exact sumInner_eq k (b - d) (hnode d hd) (zeroAbove_slice hd hz)
          (strictCdfSemAt_child hcA hd hdb)
          (fun ds hds ⟨x,hx,hxe⟩=>hfA0 (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩)
            ⟨x,List.mem_cons_of_mem d hx,hxe⟩) a hn1 hn5
      · have hfz : ∀ ds,ValidCoord k ds→ f (d :: ds)=0:=fun ds hds =>
          hz (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩) (by simp; omega)
        rw [sumInner_of_allZero k (hnode d hd) hfz a]
        have hbox0 : boxSum k (fun ds=>f (d :: ds) * fA (d :: ds) ^ n)=0 :=
          (boxSum_congr k fun ds hds=>by simp [hfz ds hds]).trans (boxSum_zero_fn k)
        rw [hbox0,Nat.add_zero]
    have h0 : boxSum k (fun ds=>f (0 :: ds) * fA (0 :: ds) ^ n)=0 :=
      (boxSum_congr k fun ds hds=>by
        rw [hfA0 (0 :: ds) ((validCoord_succ_iff k _).mpr ⟨0, ds, by decide, hds, rfl⟩)
              ⟨0,List.mem_cons_self,rfl⟩,
            Nat.zero_pow (by omega),Nat.mul_zero]).trans (boxSum_zero_fn k)
    dsimp only [sumInner]
    have e1:=hbranch 1 (by decide) (by decide); have e2:=hbranch 2 (by decide) (by decide)
    have e3:=hbranch 3 (by decide) (by decide); have e4:=hbranch 4 (by decide) (by decide)
    have e5:=hbranch 5 (by decide) (by decide); have e6:=hbranch 6 (by decide) (by decide)
    have e7:=hbranch 7 (by decide) (by decide); have e8:=hbranch 8 (by decide) (by decide)
    have e9:=hbranch 9 (by decide) (by decide); have e10:=hbranch 10 (by decide) (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e10,e9,e8,e7,e6,e5,e4,e3,e2,e1]
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,h0]
    omega
structure BTerm (r : Nat) where
 wS : Nat
 wO : Nat
 tS : DTree r
 tO : DTree r
def BTerm.eval0 (bt : BTerm 0) (d : Nat) : Nat :=
 (if bt.wS == 0 then 0 else bt.wS * unpack bt.tS d) +
 (if bt.wO == 0 then 0 else bt.wO * unpack bt.tO d)
theorem BTerm.eval0_eq (bt : BTerm 0) (d : Nat) :
  bt.eval0 d=bt.wS * lookupTree bt.tS [d] + bt.wO * lookupTree bt.tO [d]:=by
 unfold eval0 lookupTree
 by_cases h1 : bt.wS=0 <;> by_cases h2 : bt.wO=0 <;> simp [h1,h2]
def BTerm.step {r : Nat} (bt : BTerm (r + 1)) (d : Nat) : BTerm r :=
  ⟨bt.wS,bt.wO,childTree bt.tS d,childTree bt.tO d⟩
inductive BStack : Nat→ Nat→ Type where
 | nil {s : Nat} : BStack s 0
 | cons {s len : Nat} (hd : BTerm s) (tl : BStack (s + 1) len) : BStack s (len + 1)
def BStack.stepAll : {s len : Nat}→ BStack (s + 1) len→ Nat→ BStack s len
  | _,0,.nil,_ => .nil
  | _,_ + 1,.cons hd tl,d => .cons (hd.step d) (tl.stepAll d)
def BStack.eval : {s len : Nat}→ BStack s len→ List Nat→ Nat
  | _,0,.nil,_=>0
  | s,_ + 1,.cons hd tl,u =>
      hd.wS * lookupTree hd.tS (u.take (s + 1)) +
      hd.wO * lookupTree hd.tO (u.take (s + 1)) +
      tl.eval u
theorem BStack.eval_stepAll : ∀ {s len : Nat} (tl : BStack (s + 1) len) (d : Nat) (ds : List Nat),
    (tl.stepAll d).eval ds=tl.eval (d :: ds)
  | _,0,.nil,_,_=>rfl
  | s,_ + 1,.cons hd tl,d,ds=>by
    simp only [stepAll,eval,BTerm.step,List.take_succ_cons,lookupTree_childTree]
    rw [BStack.eval_stepAll tl d ds]
theorem BStack.eval_cons_step {len : Nat} (hd : BTerm 0) (tl : BStack 1 len) (d : Nat) (ds : List Nat) :
    hd.eval0 d + (tl.stepAll d).eval ds=(BStack.cons hd tl).eval (d :: ds):=by
  rw [BTerm.eval0_eq,BStack.eval_stepAll]
  simp only [BStack.eval,List.take_succ_cons,List.take_zero]
def BStackSemAt (b k L : Nat) (bs : BStack 0 L) (fB : List Nat→ Nat) : Prop :=
 ∀ u : List Nat,ValidCoord (k + L) u→ u.sum ≤ b→ bs.eval u=fB u
def walkHi : (k L : Nat)→ DTree (k + L)→ DTree (k + L)→ BStack 0 L→ Nat→ Grid5→ Grid5
 | k,0,h,cA,.nil,cb,acc =>
     let s:=sumInner k h cA S5.zero
     if s.s1 == 0 then acc else acc.addPow s.s1 s.s2 s.s3 s.s4 s.s5 cb
 | _,_ + 1,none,_,_,_,acc=>acc
 | _,_ + 1,_,none,_,_,acc=>acc
 | k,L + 1,some ch,some cc,.cons hd tl,cb,acc =>
     let step (d : Nat) (h' c' : DTree (k + L)) (a : Grid5) : Grid5 :=
       walkHi k L h' c' (tl.stepAll d) (cb + hd.eval0 d) a
     let a1:=step 1 ch.v1 cc.v1 acc
     let a2:=step 2 ch.v2 cc.v2 a1
     let a3:=step 3 ch.v3 cc.v3 a2
     let a4:=step 4 ch.v4 cc.v4 a3
     let a5:=step 5 ch.v5 cc.v5 a4
     let a6:=step 6 ch.v6 cc.v6 a5
     let a7:=step 7 ch.v7 cc.v7 a6
     let a8:=step 8 ch.v8 cc.v8 a7
     let a9:=step 9 ch.v9 cc.v9 a8
     step 10 ch.v10 cc.v10 a9
private theorem walkHi_of_allZero : ∀ (k L : Nat) {h cA : DTree (k + L)} {f : List Nat→ Nat},
    Sem h f→ (∀ u,ValidCoord (k + L) u→ f u=0)→
    ∀ (bs : BStack 0 L) (cb : Nat) (acc : Grid5),walkHi k L h cA bs cb acc=acc
  | k,0,h,cA,f,hh,hf0,.nil,cb,acc=>by
    dsimp only [walkHi]
    rw [sumInner_of_allZero k hh hf0 S5.zero]
    rfl
  | _,_ + 1,none,_,_,_,_,_,_,acc=>rfl
  | _,_ + 1,some _,none,_,_,_,_,_,acc=>rfl
  | k,L + 1,some ch,some cc,f,hn,hf0,.cons hd tl,cb,acc=>by
    have hch : ∀ d ≤ 10,∀ a : Grid5,
        walkHi k L (ch.get d) (cc.get d) (tl.stepAll d) (cb + hd.eval0 d) a=a:=fun d hd10 a =>
      walkHi_of_allZero k L (hn d hd10)
        (fun ds hds=>hf0 (d :: ds) ((validCoord_succ_iff (k + L) _).mpr ⟨d,ds,hd10,hds,rfl⟩))
        (tl.stepAll d) (cb + hd.eval0 d) a
    simp only [walkHi]
    have e1:=hch 1 (by decide); have e2:=hch 2 (by decide); have e3:=hch 3 (by decide)
    have e4:=hch 4 (by decide); have e5:=hch 5 (by decide); have e6:=hch 6 (by decide)
    have e7:=hch 7 (by decide); have e8:=hch 8 (by decide); have e9:=hch 9 (by decide)
    have e10:=hch 10 (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
theorem walkHi_eq : ∀ (k L b : Nat) {h cA : DTree (k + L)} {f fA : List Nat→ Nat}
    (bs : BStack 0 L) (cb : Nat) (acc : Grid5),
    Sem h f→ ZeroAbove b (k + L) f→ StrictCdfSemAt b (k + L) cA fA→
    (∀ u,ValidCoord (k + L) u→ (∃ x ∈ u,x=0)→ fA u=0)→
    ∀ {n t : Nat},1 ≤ n→ n ≤ 5→ t < 15→
      (walkHi k L h cA bs cb acc).get n t =
        acc.get n t + boxSum (k + L) (fun u=>f u * fA u ^ n * (cb + bs.eval u) ^ t)
  | k,0,b,h,cA,f,fA,.nil,cb,acc,hh,hz,hcA,hfA0,n,t,hn1,hn5,ht=>by
    dsimp only [walkHi]
    let s:=sumInner k h cA S5.zero
    have hs : ∀ m,1 ≤ m→ m ≤ 5→ s.get m=boxSum k (fun u=>f u * fA u ^ m):=fun m hm1 hm5=>by
      have h1:=sumInner_eq k b hh hz hcA hfA0 S5.zero hm1 hm5
      rw [S5.get_zero,Nat.zero_add] at h1
      exact h1
    have hmul : boxSum k (fun u=>f u * fA u ^ n) * cb ^ t =
        boxSum k (fun u=>f u * fA u ^ n * (cb + 0) ^ t):=by
      simp only [Nat.add_zero]
      unfold boxSum
      have aux : ∀ (xs : List (List Nat)) (g : List Nat→ Nat) (c : Nat),
          (xs.map g).sum * c=(xs.map fun u=>g u * c).sum:=by
        intro xs g c; induction xs with
        | nil=>simp
        | cons x xs ih=>simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]
      exact aux (box k) _ _
    change (if s.s1 == 0 then acc else acc.addPow s.s1 s.s2 s.s3 s.s4 s.s5 cb).get n t =
      acc.get n t + boxSum k (fun u=>f u * fA u ^ n * (cb + 0) ^ t)
    by_cases hs1 : s.s1=0
    · simp only [hs1,beq_self_eq_true,↓reduceIte]
      have hs1_box : boxSum k (fun u=>f u * fA u ^ 1)=0:=by
        have:=hs 1 (by decide) (by decide)
        change s.s1=_ at this
        omega
      have hzero_u : ∀ u,ValidCoord k u→ f u * fA u ^ n=0:=by
        intro u hu
        have hle:=f_le_boxSum k (fun v=>f v * fA v ^ 1) hu
        rw [hs1_box,Nat.pow_one] at hle
        have hmul0 : f u * fA u=0:=by omega
        rcases Nat.mul_eq_zero.mp hmul0 with hf0 | ha0
        · rw [hf0,Nat.zero_mul]
        · rw [ha0,Nat.zero_pow (by omega),Nat.mul_zero]
      have hbox0 : boxSum k (fun u=>f u * fA u ^ n * (cb + 0) ^ t)=0 :=
        (boxSum_congr k fun u hu=>by rw [hzero_u u hu,Nat.zero_mul]).trans (boxSum_zero_fn k)
      rw [hbox0,Nat.add_zero]
    · simp only [beq_false_of_ne hs1,Bool.false_eq_true,↓reduceIte]
      rw [Grid5.get_addPow acc s.s1 s.s2 s.s3 s.s4 s.s5 cb hn1 hn5 ht,← hmul]
      have hc : n=1∨n=2∨n=3∨n=4∨n=5:=by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        exact congrArg (fun x=>acc.get _ t + x * cb ^ t) (hs _ hn1 hn5)
  | k,L + 1,_,none,_,f,fA,bs,cb,acc,h0,_,_,_,n,t,_,_,_=>by
    dsimp only [walkHi]
    have hbox0 : boxSum (k + (L + 1)) (fun u=>f u * fA u ^ n * (cb + bs.eval u) ^ t)=0 :=
      (boxSum_congr (k + (L + 1)) fun u hu=>by
        obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff (k + L) u).mp hu
        simp [h0 d ds hd hds]).trans (boxSum_zero_fn (k + (L + 1)))
    rw [hbox0,Nat.add_zero]
  | k,L + 1,b,some _,none,f,fA,bs,cb,acc,_,hz,hcA,_,n,t,hn1,_,_=>by
    dsimp only [walkHi]
    have hbox0 : boxSum (k + (L + 1)) (fun u=>f u * fA u ^ n * (cb + bs.eval u) ^ t)=0 :=
      (boxSum_congr (k + (L + 1)) fun u hu=>by
        by_cases hs : u.sum ≤ b
        · have hl:=hcA u hu hs
          obtain ⟨d,ds,_,_,rfl⟩:=(validCoord_succ_iff (k + L) u).mp hu
          simp only [lookupTree] at hl
          rw [← hl,Nat.zero_pow (by omega),Nat.mul_zero,Nat.zero_mul]
        · rw [hz u hu (by omega),Nat.zero_mul,Nat.zero_mul]).trans (boxSum_zero_fn (k + (L + 1)))
    rw [hbox0,Nat.add_zero]
  | k,L + 1,b,some ch,some cc,f,fA,.cons hd tl,cb,acc,hnode,hz,hcA,hfA0,n,t,hn1,hn5,ht=>by
    rw [show k + (L + 1)=(k + L) + 1 from rfl,boxSum_succ]
    have hbranch : ∀ d ≤ 10,1 ≤ d→ ∀ a : Grid5,
        (walkHi k L (ch.get d) (cc.get d) (tl.stepAll d) (cb + hd.eval0 d) a).get n t =
          a.get n t + boxSum (k + L) (fun ds =>
            f (d :: ds) * fA (d :: ds) ^ n * (cb + (BStack.cons hd tl).eval (d :: ds)) ^ t):=by
      intro d hd10 _ a
      by_cases hdb : d ≤ b
      · have ih:=walkHi_eq k L (b - d) (tl.stepAll d) (cb + hd.eval0 d) a
          (hnode d hd10) (zeroAbove_slice hd10 hz) (strictCdfSemAt_child hcA hd10 hdb)
          (fun ds hds ⟨x,hx,hxe⟩=>hfA0 (d :: ds) ((validCoord_succ_iff (k + L) _).mpr ⟨d,ds,hd10,hds,rfl⟩)
            ⟨x,List.mem_cons_of_mem d hx,hxe⟩) hn1 hn5 ht
        dsimp only [childTree] at ih
        rw [ih]
        congr 1
        apply boxSum_congr
        intro ds _
        rw [Nat.add_assoc,BStack.eval_cons_step]
      · have hfz : ∀ ds,ValidCoord (k + L) ds→ f (d :: ds)=0:=fun ds hds =>
          hz (d :: ds) ((validCoord_succ_iff (k + L) _).mpr ⟨d,ds,hd10,hds,rfl⟩) (by simp; omega)
        rw [walkHi_of_allZero k L (hnode d hd10) hfz]
        have hbox0 : boxSum (k + L) (fun ds =>
            f (d :: ds) * fA (d :: ds) ^ n * (cb + (BStack.cons hd tl).eval (d :: ds)) ^ t)=0 :=
          (boxSum_congr (k + L) fun ds hds=>by simp [hfz ds hds]).trans (boxSum_zero_fn (k + L))
        rw [hbox0,Nat.add_zero]
    have h0 : boxSum (k + L) (fun ds =>
        f (0 :: ds) * fA (0 :: ds) ^ n * (cb + (BStack.cons hd tl).eval (0 :: ds)) ^ t)=0 :=
      (boxSum_congr (k + L) fun ds hds=>by
        rw [hfA0 (0 :: ds) ((validCoord_succ_iff (k + L) _).mpr ⟨0, ds, by decide, hds, rfl⟩)
              ⟨0,List.mem_cons_self,rfl⟩,
            Nat.zero_pow (by omega),Nat.mul_zero,Nat.zero_mul]).trans (boxSum_zero_fn (k + L))
    simp only [walkHi]
    have e1:=hbranch 1 (by decide) (by decide); have e2:=hbranch 2 (by decide) (by decide)
    have e3:=hbranch 3 (by decide) (by decide); have e4:=hbranch 4 (by decide) (by decide)
    have e5:=hbranch 5 (by decide) (by decide); have e6:=hbranch 6 (by decide) (by decide)
    have e7:=hbranch 7 (by decide) (by decide); have e8:=hbranch 8 (by decide) (by decide)
    have e9:=hbranch 9 (by decide) (by decide); have e10:=hbranch 10 (by decide) (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e10,e9,e8,e7,e6,e5,e4,e3,e2,e1]
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,h0]
    omega
def walkLoLeaf (h cA cO wSLast wOLast cb : Nat) (acc : Grid6) : Grid6 :=
 let step (e : Nat) (a : Grid6) : Grid6 :=
   let mult:=unpack h e
   if mult == 0 then a
   else
     let ca:=unpack cA e
     let co:=unpack cO e
     let cbHi := cb + (if wSLast == 0 then 0 else wSLast * ca) +
                      (if wOLast == 0 then 0 else wOLast * co)
     a.addLo mult ca (cbHi + co) cbHi
 let a1:=step 1 acc
 let a2:=step 2 a1
 let a3:=step 3 a2
 let a4:=step 4 a3
 let a5:=step 5 a4
 let a6:=step 6 a5
 let a7:=step 7 a6
 let a8:=step 8 a7
 let a9:=step 9 a8
 step 10 a9
def walkLo : (k : Nat)→ DTree k→ DTree k→ DTree k→ BStack 0 k→ Nat→ Nat→ Nat→ Grid6→ Grid6
 | 0,h,cA,cO,.nil,wSLast,wOLast,cb,acc =>
     walkLoLeaf h cA cO wSLast wOLast cb acc
 | _ + 1,none,_,_,_,_,_,_,acc=>acc
 | k + 1,some ch,cA,cO,.cons hd tl,wSLast,wOLast,cb,acc =>
     let step (d : Nat) (h' : DTree k) (a : Grid6) : Grid6 :=
       walkLo k h' (childTree cA d) (childTree cO d) (tl.stepAll d) wSLast wOLast (cb + hd.eval0 d) a
     let a1:=step 1 ch.v1 acc
     let a2:=step 2 ch.v2 a1
     let a3:=step 3 ch.v3 a2
     let a4:=step 4 ch.v4 a3
     let a5:=step 5 ch.v5 a4
     let a6:=step 6 ch.v6 a5
     let a7:=step 7 ch.v7 a6
     let a8:=step 8 ch.v8 a7
     let a9:=step 9 ch.v9 a8
     step 10 ch.v10 a9
private theorem walkLo_of_allZero : ∀ (k : Nat) {h cA cO : DTree k} {f : List Nat→ Nat},
    Sem h f→ (∀ u,ValidCoord k u→ f u=0)→
    ∀ (bs : BStack 0 k) (wSLast wOLast cb : Nat) (acc : Grid6),
      walkLo k h cA cO bs wSLast wOLast cb acc=acc
  | 0,vh,cA,cO,f,⟨_,hvh⟩,hf0,.nil,wS,wO,cb,acc=>by
    have hpack0 : vh=0:=hvh.trans (pack_congr fun d hd=>hf0 [d] ((validCoord_zero_iff _).mpr ⟨d,hd,rfl⟩))
    subst hpack0
    have hu0 : ∀ e,unpack 0 e=0:=fun e=>by unfold unpack; rw [Nat.zero_div,Nat.zero_mod]
    simp [walkLo,walkLoLeaf,hu0]
  | _ + 1,none,_,_,_,_,_,_,_,_,_,acc=>rfl
  | k + 1,some ch,cA,cO,f,hn,hf0,.cons hd tl,wS,wO,cb,acc=>by
    have hch : ∀ d ≤ 10,∀ a : Grid6,
        walkLo k (ch.get d) (childTree cA d) (childTree cO d) (tl.stepAll d) wS wO (cb + hd.eval0 d) a=a :=
      fun d hd10 a =>
        walkLo_of_allZero k (hn d hd10)
          (fun ds hds=>hf0 (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd10,hds,rfl⟩))
          (tl.stepAll d) wS wO (cb + hd.eval0 d) a
    simp only [walkLo]
    have e1:=hch 1 (by decide); have e2:=hch 2 (by decide); have e3:=hch 3 (by decide)
    have e4:=hch 4 (by decide); have e5:=hch 5 (by decide); have e6:=hch 6 (by decide)
    have e7:=hch 7 (by decide); have e8:=hch 8 (by decide); have e9:=hch 9 (by decide)
    have e10:=hch 10 (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
private theorem ite_zero_mul (w x : Nat) : (if w == 0 then 0 else w * x)=w * x:=by
 by_cases hw : w=0
 · subst hw; simp
 · simp [beq_false_of_ne hw]
theorem walkLo_eq_pos : ∀ (k b : Nat) {h cA cO : DTree k} {f fA fO : List Nat→ Nat}
    (bs : BStack 0 k) (wSLast wOLast cb : Nat) (acc : Grid6),
    Sem h f→ ZeroAbove b k f→ StrictCdfSemAt b k cA fA→ StrictCdfSemAt b k cO fO→
    (∀ u,ValidCoord k u→ (∃ x ∈ u,x=0)→ fA u=0)→
    ∀ {n t : Nat},1 ≤ n→ n ≤ 5→ t < 15→
      (walkLo k h cA cO bs wSLast wOLast cb acc).get n t =
        acc.get n t + boxSum k (fun u =>
          f u * fA u ^ n * (cb + bs.eval u + wSLast * fA u + wOLast * fO u + fO u) ^ t)
  | 0,b,vh,vcA,vcO,f,fA,fO,.nil,wS,wO,cb,acc,⟨hbd,hvh⟩,hz,hcA,hcO,hfA0,n,t,hn1,hn5,ht=>by
    have hstep : ∀ (e : Nat) (a : Grid6),e ≤ 10→
        (let mult := unpack vh e
         if mult == 0 then a
         else
           let ca:=unpack vcA e; let co:=unpack vcO e
           let cbHi:=cb + (if wS == 0 then 0 else wS * ca) + (if wO == 0 then 0 else wO * co)
           a.addLo mult ca (cbHi + co) cbHi).get n t =
        a.get n t + f [e] * fA [e] ^ n * (cb + 0 + wS * fA [e] + wO * fO [e] + fO [e]) ^ t:=by
      intro e a he
      dsimp only
      rw [hvh,unpack_pack (fun j=>f [j]) hbd he]
      by_cases hfe : f [e]=0
      · simp [hfe]
      · have heb : e ≤ b :=
          if hle : e ≤ b then hle
          else False.elim (hfe (hz [e] ((validCoord_zero_iff _).mpr ⟨e,he,rfl⟩) (by simp; omega)))
        have hlA:=hcA [e] ((validCoord_zero_iff _).mpr ⟨e,he,rfl⟩) (by simpa using heb)
        have hlO:=hcO [e] ((validCoord_zero_iff _).mpr ⟨e,he,rfl⟩) (by simpa using heb)
        simp only [lookupTree] at hlA hlO
        simp only [beq_false_of_ne hfe,Bool.false_eq_true,↓reduceIte,
          Grid6.get_addLo_pos _ _ _ _ _ hn1 hn5 ht,ite_zero_mul,hlA,hlO,Nat.add_zero]
    have h0 : f [0] * fA [0] ^ n * (cb + 0 + wS * fA [0] + wO * fO [0] + fO [0]) ^ t=0:=by
      rw [hfA0 [0] ((validCoord_zero_iff _).mpr ⟨0, by decide, rfl⟩) ⟨0, List.mem_cons_self, rfl⟩,
          Nat.zero_pow (by omega),Nat.mul_zero,Nat.zero_mul]
    rw [boxSum_zero]
    unfold walkLo walkLoLeaf sum11
    dsimp only [BStack.eval]
    rw [hstep 10 _ (by decide), hstep 9 _ (by decide), hstep 8 _ (by decide), hstep 7 _ (by decide),
        hstep 6 _ (by decide),hstep 5 _ (by decide),hstep 4 _ (by decide),hstep 3 _ (by decide),
        hstep 2 _ (by decide),hstep 1 _ (by decide),h0]
    omega
  | k + 1,_,none,_,_,f,fA,fO,bs,wS,wO,cb,acc,h0,_,_,_,_,n,t,_,_,_=>by
    dsimp only [walkLo]
    have hbox0 : boxSum (k + 1) (fun u =>
        f u * fA u ^ n * (cb + bs.eval u + wS * fA u + wO * fO u + fO u) ^ t)=0 :=
      (boxSum_congr (k + 1) fun u hu=>by
        obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
        simp [h0 d ds hd hds]).trans (boxSum_zero_fn (k + 1))
    rw [hbox0,Nat.add_zero]
  | k + 1,b,some ch,cA,cO,f,fA,fO,.cons hd tl,wS,wO,cb,acc,hnode,hz,hcA,hcO,hfA0,n,t,hn1,hn5,ht=>by
    rw [boxSum_succ]
    have hbranch : ∀ d ≤ 10,1 ≤ d→ ∀ a : Grid6,
        (walkLo k (ch.get d) (childTree cA d) (childTree cO d) (tl.stepAll d) wS wO (cb + hd.eval0 d) a).get n t =
          a.get n t + boxSum k (fun ds =>
            f (d :: ds) * fA (d :: ds) ^ n *
              (cb + (BStack.cons hd tl).eval (d :: ds) + wS * fA (d :: ds) + wO * fO (d :: ds) + fO (d :: ds)) ^ t):=by
      intro d hd10 _ a
      by_cases hdb : d ≤ b
      · have ih:=walkLo_eq_pos k (b - d) (tl.stepAll d) wS wO (cb + hd.eval0 d) a
          (hnode d hd10) (zeroAbove_slice hd10 hz)
          (strictCdfSemAt_child hcA hd10 hdb) (strictCdfSemAt_child hcO hd10 hdb)
          (fun ds hds ⟨x,hx,hxe⟩=>hfA0 (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd10,hds,rfl⟩)
            ⟨x,List.mem_cons_of_mem d hx,hxe⟩) hn1 hn5 ht
        rw [ih]
        congr 1
        apply boxSum_congr
        intro ds _
        have heval:=BStack.eval_cons_step hd tl d ds
        rw [show cb + hd.eval0 d + (tl.stepAll d).eval ds=cb + (BStack.cons hd tl).eval (d :: ds) by omega]
      · have hfz : ∀ ds,ValidCoord k ds→ f (d :: ds)=0:=fun ds hds =>
          hz (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd10,hds,rfl⟩) (by simp; omega)
        rw [walkLo_of_allZero k (hnode d hd10) hfz]
        have hbox0 : boxSum k (fun ds =>
            f (d :: ds) * fA (d :: ds) ^ n *
              (cb + (BStack.cons hd tl).eval (d :: ds) + wS * fA (d :: ds) + wO * fO (d :: ds) + fO (d :: ds)) ^ t)=0 :=
          (boxSum_congr k fun ds hds=>by simp [hfz ds hds]).trans (boxSum_zero_fn k)
        rw [hbox0,Nat.add_zero]
    have h0 : boxSum k (fun ds =>
        f (0 :: ds) * fA (0 :: ds) ^ n *
          (cb + (BStack.cons hd tl).eval (0 :: ds) + wS * fA (0 :: ds) + wO * fO (0 :: ds) + fO (0 :: ds)) ^ t)=0 :=
      (boxSum_congr k fun ds hds=>by
        rw [hfA0 (0 :: ds) ((validCoord_succ_iff k _).mpr ⟨0, ds, by decide, hds, rfl⟩)
              ⟨0,List.mem_cons_self,rfl⟩,
            Nat.zero_pow (by omega),Nat.mul_zero,Nat.zero_mul]).trans (boxSum_zero_fn k)
    simp only [walkLo]
    have e1:=hbranch 1 (by decide) (by decide); have e2:=hbranch 2 (by decide) (by decide)
    have e3:=hbranch 3 (by decide) (by decide); have e4:=hbranch 4 (by decide) (by decide)
    have e5:=hbranch 5 (by decide) (by decide); have e6:=hbranch 6 (by decide) (by decide)
    have e7:=hbranch 7 (by decide) (by decide); have e8:=hbranch 8 (by decide) (by decide)
    have e9:=hbranch 9 (by decide) (by decide); have e10:=hbranch 10 (by decide) (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e10,e9,e8,e7,e6,e5,e4,e3,e2,e1]
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,h0]
    omega
theorem walkLo_eq_zero : ∀ (k b : Nat) {h cA cO : DTree k} {f fA fO : List Nat→ Nat}
    (bs : BStack 0 k) (wSLast wOLast cb : Nat) (acc : Grid6),
    Sem h f→ ZeroAbove b k f→ StrictCdfSemAt b k cA fA→ StrictCdfSemAt b k cO fO→
    (∀ u,ValidCoord k u→ (∃ x ∈ u,x=0)→ fO u=0)→
    ∀ {t : Nat},1 ≤ t→ t < 15→
      (walkLo k h cA cO bs wSLast wOLast cb acc).get 0 t =
        acc.get 0 t + boxSum k (fun u =>
          f u * ((cb + bs.eval u + wSLast * fA u + wOLast * fO u + fO u) ^ t -
                 (cb + bs.eval u + wSLast * fA u + wOLast * fO u) ^ t))
  | 0,b,vh,vcA,vcO,f,fA,fO,.nil,wS,wO,cb,acc,⟨hbd,hvh⟩,hz,hcA,hcO,hfO0,t,ht1,ht=>by
    have hstep : ∀ (e : Nat) (a : Grid6),e ≤ 10→
        (let mult := unpack vh e
         if mult == 0 then a
         else
           let ca:=unpack vcA e; let co:=unpack vcO e
           let cbHi:=cb + (if wS == 0 then 0 else wS * ca) + (if wO == 0 then 0 else wO * co)
           a.addLo mult ca (cbHi + co) cbHi).get 0 t =
        a.get 0 t + f [e] * ((cb + 0 + wS * fA [e] + wO * fO [e] + fO [e]) ^ t -
                             (cb + 0 + wS * fA [e] + wO * fO [e]) ^ t):=by
      intro e a he
      dsimp only
      rw [hvh,unpack_pack (fun j=>f [j]) hbd he]
      by_cases hfe : f [e]=0
      · simp [hfe]
      · have heb : e ≤ b :=
          if hle : e ≤ b then hle
          else False.elim (hfe (hz [e] ((validCoord_zero_iff _).mpr ⟨e,he,rfl⟩) (by simp; omega)))
        have hlA:=hcA [e] ((validCoord_zero_iff _).mpr ⟨e,he,rfl⟩) (by simpa using heb)
        have hlO:=hcO [e] ((validCoord_zero_iff _).mpr ⟨e,he,rfl⟩) (by simpa using heb)
        simp only [lookupTree] at hlA hlO
        simp only [beq_false_of_ne hfe,Bool.false_eq_true,↓reduceIte,
          Grid6.get_addLo_zero _ _ _ _ _ ht1 ht,ite_zero_mul,hlA,hlO,Nat.add_zero]
    have h0 : f [0] * ((cb + 0 + wS * fA [0] + wO * fO [0] + fO [0]) ^ t -
                       (cb + 0 + wS * fA [0] + wO * fO [0]) ^ t)=0:=by
      rw [hfO0 [0] ((validCoord_zero_iff _).mpr ⟨0, by decide, rfl⟩) ⟨0, List.mem_cons_self, rfl⟩,
          Nat.add_zero,Nat.sub_self,Nat.mul_zero]
    rw [boxSum_zero]
    unfold walkLo walkLoLeaf sum11
    dsimp only [BStack.eval]
    rw [hstep 10 _ (by decide), hstep 9 _ (by decide), hstep 8 _ (by decide), hstep 7 _ (by decide),
        hstep 6 _ (by decide),hstep 5 _ (by decide),hstep 4 _ (by decide),hstep 3 _ (by decide),
        hstep 2 _ (by decide),hstep 1 _ (by decide),h0]
    omega
  | k + 1,_,none,_,_,f,fA,fO,bs,wS,wO,cb,acc,h0,_,_,_,_,t,_,_=>by
    dsimp only [walkLo]
    have hbox0 : boxSum (k + 1) (fun u =>
        f u * ((cb + bs.eval u + wS * fA u + wO * fO u + fO u) ^ t -
               (cb + bs.eval u + wS * fA u + wO * fO u) ^ t))=0 :=
      (boxSum_congr (k + 1) fun u hu=>by
        obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
        simp [h0 d ds hd hds]).trans (boxSum_zero_fn (k + 1))
    rw [hbox0,Nat.add_zero]
  | k + 1,b,some ch,cA,cO,f,fA,fO,.cons hd tl,wS,wO,cb,acc,hnode,hz,hcA,hcO,hfO0,t,ht1,ht=>by
    rw [boxSum_succ]
    have hbranch : ∀ d ≤ 10,1 ≤ d→ ∀ a : Grid6,
        (walkLo k (ch.get d) (childTree cA d) (childTree cO d) (tl.stepAll d) wS wO (cb + hd.eval0 d) a).get 0 t =
          a.get 0 t + boxSum k (fun ds =>
            f (d :: ds) * ((cb + (BStack.cons hd tl).eval (d :: ds) + wS * fA (d :: ds) + wO * fO (d :: ds) + fO (d :: ds)) ^ t -
                           (cb + (BStack.cons hd tl).eval (d :: ds) + wS * fA (d :: ds) + wO * fO (d :: ds)) ^ t)):=by
      intro d hd10 _ a
      by_cases hdb : d ≤ b
      · have ih:=walkLo_eq_zero k (b - d) (tl.stepAll d) wS wO (cb + hd.eval0 d) a
          (hnode d hd10) (zeroAbove_slice hd10 hz)
          (strictCdfSemAt_child hcA hd10 hdb) (strictCdfSemAt_child hcO hd10 hdb)
          (fun ds hds ⟨x,hx,hxe⟩=>hfO0 (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd10,hds,rfl⟩)
            ⟨x,List.mem_cons_of_mem d hx,hxe⟩) ht1 ht
        rw [ih]
        congr 1
        apply boxSum_congr
        intro ds _
        have heval:=BStack.eval_cons_step hd tl d ds
        rw [show cb + hd.eval0 d + (tl.stepAll d).eval ds=cb + (BStack.cons hd tl).eval (d :: ds) by omega]
      · have hfz : ∀ ds,ValidCoord k ds→ f (d :: ds)=0:=fun ds hds =>
          hz (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd10,hds,rfl⟩) (by simp; omega)
        rw [walkLo_of_allZero k (hnode d hd10) hfz]
        have hbox0 : boxSum k (fun ds =>
            f (d :: ds) * ((cb + (BStack.cons hd tl).eval (d :: ds) + wS * fA (d :: ds) + wO * fO (d :: ds) + fO (d :: ds)) ^ t -
                           (cb + (BStack.cons hd tl).eval (d :: ds) + wS * fA (d :: ds) + wO * fO (d :: ds)) ^ t))=0 :=
          (boxSum_congr k fun ds hds=>by simp [hfz ds hds]).trans (boxSum_zero_fn k)
        rw [hbox0,Nat.add_zero]
    have h0 : boxSum k (fun ds =>
        f (0 :: ds) * ((cb + (BStack.cons hd tl).eval (0 :: ds) + wS * fA (0 :: ds) + wO * fO (0 :: ds) + fO (0 :: ds)) ^ t -
                       (cb + (BStack.cons hd tl).eval (0 :: ds) + wS * fA (0 :: ds) + wO * fO (0 :: ds)) ^ t))=0 :=
      (boxSum_congr k fun ds hds=>by
        rw [hfO0 (0 :: ds) ((validCoord_succ_iff k _).mpr ⟨0, ds, by decide, hds, rfl⟩)
              ⟨0,List.mem_cons_self,rfl⟩,
            Nat.add_zero,Nat.sub_self,Nat.mul_zero]).trans (boxSum_zero_fn k)
    simp only [walkLo]
    have e1:=hbranch 1 (by decide) (by decide); have e2:=hbranch 2 (by decide) (by decide)
    have e3:=hbranch 3 (by decide) (by decide); have e4:=hbranch 4 (by decide) (by decide)
    have e5:=hbranch 5 (by decide) (by decide); have e6:=hbranch 6 (by decide) (by decide)
    have e7:=hbranch 7 (by decide) (by decide); have e8:=hbranch 8 (by decide) (by decide)
    have e9:=hbranch 9 (by decide) (by decide); have e10:=hbranch 10 (by decide) (by decide)
    simp only [Vec11.get] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e10,e9,e8,e7,e6,e5,e4,e3,e2,e1]
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,h0]
    omega
theorem proj_take (r : Nat) (idxs w : List Nat) :
  (proj idxs w).take r=proj (idxs.take r) w:=by
 unfold proj
 exact List.map_take.symm
theorem maskSum_of_walkHi (g : Fin 2) (m k L : Nat)
  (h : DTree (k + L)) (cA : DTree (k + L)) (bs : BStack 0 L) (cb : Nat) (res : Grid5)
  (hlen : (maskIdxs m).length=(k + L) + 1)
  (hnd : (maskIdxs m).Nodup)
  (hh : Sem h (histOf ((bookList g).map (proj (maskIdxs m)))))
  (hcA : StrictCdfSemAt 17 (k + L) cA (prefSum (k + L) (histOf ((bookList g).map (proj (maskIdxs m))))))
  (hcb : ∀ x : Fin 3264,
   countB A156.Close.books g x m=cb + bs.eval (proj (maskIdxs m) (rootWord g.val x.val)))
  (heval : Grid5.beq (walkHi k L h cA bs cb Grid5.zero) res=true) :
  ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books g m n t=res.get n t:=by
 have hres:=Grid5.beq_eq heval
 have hidx : ∀ i ∈ maskIdxs m,i < 6:=fun i hi=>List.mem_range.mp (List.mem_filter.mp hi).1
 intro n t hn1 hn5 ht
 rw [← hres]
 have hw:=walkHi_eq k L 17 bs cb Grid5.zero hh
  (zeroAbove16_histOf_proj g (k + L) (maskIdxs m) hnd hidx) hcA
  (fun u hu h0=>prefSum_zero_any (k + L) _ u hu.1 h0) hn1 hn5 ht
 rw [Grid5.get_zero,Nat.zero_add] at hw
 simp only [Nat.mul_assoc] at hw
 rw [hw,← sum_book_eq_boxSum g (k + L) (maskIdxs m) hlen hidx]
 unfold maskSum
 congr 1
 apply List.map_congr_left
 intro x _
 rw [countA,countStrict_eq_prefSum g g x m (k + L) hlen,hcb x]
theorem maskSum_diff0_of_walkLo (g : Fin 2) (m k : Nat) (hm : m < 32)
   (h cA cO : DTree k) (bs : BStack 0 k) (wSLast wOLast cb : Nat) (res : Grid6)
   (hlen : (maskIdxs m).length=k + 1)
   (hnd : (maskIdxs m).Nodup)
   (hh : Sem h (histOf ((bookList g).map (proj (maskIdxs m)))))
   (hcA : StrictCdfSemAt 17 k cA (prefSum k (histOf ((bookList g).map (proj (maskIdxs m))))))
   (hcO : StrictCdfSemAt 17 k cO (prefSum k (histOf ((bookList (oppositeColor g)).map (proj (maskIdxs m))))))
   (hcbHi : ∀ x : Fin 3264,
     countB A156.Close.books g x (m + 32) =
       cb + bs.eval (proj (maskIdxs m) (rootWord g.val x.val)) +
       wSLast * countA A156.Close.books g x m +
       wOLast * countStrict A156.Close.books g (oppositeColor g) x m)
   (heval : Grid6.beq (walkLo k h cA cO bs wSLast wOLast cb Grid6.zero) res=true) :
   (∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books g m n t=res.get n t) ∧
   (∀ t,1 ≤ t→ t < 15→ maskDiff0 A156.Close.books g m t=res.get 0 t):=by
 have hres:=Grid6.beq_eq heval
 have hidx : ∀ i ∈ maskIdxs m,i < 6:=fun i hi=>List.mem_range.mp (List.mem_filter.mp hi).1
 have hz:=zeroAbove16_histOf_proj g k (maskIdxs m) hnd hidx
 constructor
 · intro n t hn1 hn5 ht
   rw [← hres]
   have hw:=walkLo_eq_pos k 17 bs wSLast wOLast cb Grid6.zero hh hz hcA hcO
     (fun u hu h0=>prefSum_zero_any k _ u hu.1 h0) hn1 hn5 ht
   rw [Grid6.get_zero,Nat.zero_add] at hw
   simp only [Nat.mul_assoc] at hw
   rw [hw,← sum_book_eq_boxSum g k (maskIdxs m) hlen hidx]
   unfold maskSum
   congr 1
   apply List.map_congr_left
   intro x _
   have hA:=countStrict_eq_prefSum g g x m k hlen
   have hO:=countStrict_eq_prefSum g (oppositeColor g) x m k hlen
   have hcb:=countB_eq_add_32 A156.Close.books g x hm
   rw [hcbHi x] at hcb
   unfold countA at hcb ⊢
   rw [hcb,hA,hO]
 · intro t ht1 ht
   rw [← hres]
   have hw:=walkLo_eq_zero k 17 bs wSLast wOLast cb Grid6.zero hh hz hcA hcO
     (fun u hu h0=>prefSum_zero_any k _ u hu.1 h0) ht1 ht
   rw [Grid6.get_zero,Nat.zero_add] at hw
   rw [hw,← sum_book_eq_boxSum g k (maskIdxs m) hlen hidx]
   unfold maskDiff0
   congr 1
   apply List.map_congr_left
   intro x _
   have hA:=countStrict_eq_prefSum g g x m k hlen
   have hO:=countStrict_eq_prefSum g (oppositeColor g) x m k hlen
   have hcb:=countB_eq_add_32 A156.Close.books g x hm
   rw [hcbHi x] at hcb
   unfold countA at hcb
   rw [hcb,hcbHi x]
   unfold countA
   rw [hA,hO]
theorem countB_unfold (g : Fin 2) (x : Fin 3264) (m : Nat) :
   countB A156.Close.books g x m =
     (if hasBit m 0 then 0 else 16 * countStrict A156.Close.books g g x (maskBelow m 0) +
                                16 * countStrict A156.Close.books g (oppositeColor g) x (maskBelow m 0)) +
     (if hasBit m 1 then 0 else 8 * countStrict A156.Close.books g g x (maskBelow m 1) +
                                8 * countStrict A156.Close.books g (oppositeColor g) x (maskBelow m 1)) +
     (if hasBit m 2 then 0 else 4 * countStrict A156.Close.books g g x (maskBelow m 2) +
                                4 * countStrict A156.Close.books g (oppositeColor g) x (maskBelow m 2)) +
     (if hasBit m 3 then 0 else 2 * countStrict A156.Close.books g g x (maskBelow m 3) +
                                2 * countStrict A156.Close.books g (oppositeColor g) x (maskBelow m 3)) +
     (if hasBit m 4 then 0 else 1 * countStrict A156.Close.books g g x (maskBelow m 4) +
                                1 * countStrict A156.Close.books g (oppositeColor g) x (maskBelow m 4)) +
     (if hasBit m 5 then 0 else 1 * countStrict A156.Close.books g (oppositeColor g) x (maskBelow m 5)):=by
 unfold countB
 have hfr : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
     ⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩]:=by decide
 rw [hfr]
 have hs0 : wSame 0=16:=rfl
 have hs1 : wSame 1=8:=rfl
 have hs2 : wSame 2=4:=rfl
 have hs3 : wSame 3=2:=rfl
 have hs4 : wSame 4=1:=rfl
 have hs5 : wSame 5=0:=rfl
 have ho0 : wOpp 0=16:=rfl
 have ho1 : wOpp 1=8:=rfl
 have ho2 : wOpp 2=4:=rfl
 have ho3 : wOpp 3=2:=rfl
 have ho4 : wOpp 4=1:=rfl
 have ho5 : wOpp 5=1:=rfl
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   hs0,hs1,hs2,hs3,hs4,hs5,ho0,ho1,ho2,ho3,ho4,ho5,Nat.zero_mul,Nat.zero_add]
 omega
theorem countB_eq_of_bits (g : Fin 2) (x : Fin 3264) (m : Nat)
   (b0 b1 b2 b3 b4 b5 : Bool) (m0 m1 m2 m3 m4 m5 : Nat)
   (hb0 : hasBit m 0=b0) (hb1 : hasBit m 1=b1) (hb2 : hasBit m 2=b2)
   (hb3 : hasBit m 3=b3) (hb4 : hasBit m 4=b4) (hb5 : hasBit m 5=b5)
   (hm0 : maskBelow m 0=m0) (hm1 : maskBelow m 1=m1) (hm2 : maskBelow m 2=m2)
   (hm3 : maskBelow m 3=m3) (hm4 : maskBelow m 4=m4) (hm5 : maskBelow m 5=m5) :
   countB A156.Close.books g x m =
     (if b0 then 0 else 16 * countStrict A156.Close.books g g x m0 +
                        16 * countStrict A156.Close.books g (oppositeColor g) x m0) +
     (if b1 then 0 else 8 * countStrict A156.Close.books g g x m1 +
                        8 * countStrict A156.Close.books g (oppositeColor g) x m1) +
     (if b2 then 0 else 4 * countStrict A156.Close.books g g x m2 +
                        4 * countStrict A156.Close.books g (oppositeColor g) x m2) +
     (if b3 then 0 else 2 * countStrict A156.Close.books g g x m3 +
                        2 * countStrict A156.Close.books g (oppositeColor g) x m3) +
     (if b4 then 0 else 1 * countStrict A156.Close.books g g x m4 +
                        1 * countStrict A156.Close.books g (oppositeColor g) x m4) +
     (if b5 then 0 else 1 * countStrict A156.Close.books g (oppositeColor g) x m5):=by
 rw [countB_unfold,hb0,hb1,hb2,hb3,hb4,hb5,hm0,hm1,hm2,hm3,hm4,hm5]
theorem lookupTree_take_eq_countStrict (g g' : Fin 2) (x : Fin 3264) (m m' r : Nat)
  (c : DTree r)
  (hpref : (maskIdxs m).take (r + 1)=maskIdxs m')
  (hlen : (maskIdxs m').length=r + 1)
  (hnd : (maskIdxs m').Nodup)
  (hc : StrictCdfSemAt 17 r c (prefSum r (histOf ((bookList g').map (proj (maskIdxs m')))))) :
  lookupTree c ((proj (maskIdxs m) (rootWord g.val x.val)).take (r + 1)) =
   countStrict A156.Close.books g g' x m' := by
 rw [proj_take,hpref]
 have hidx : ∀ i ∈ maskIdxs m',i < 6:=fun i hi=>List.mem_range.mp (List.mem_filter.mp hi).1
 have hxs:=rootWord_spec g.val x
 have hval : ValidCoord r (proj (maskIdxs m') (rootWord g.val x.val)) :=
  validCoord_proj r (maskIdxs m') (rootWord g.val x.val) hlen hidx (fun j hj=>Nat.le_trans (hxs.2.2.2 j hj) (Nat.le_trans (rootCap_bounds j).2 (by decide)))
 have hsum : (proj (maskIdxs m') (rootWord g.val x.val)).sum ≤ 17:=by
  have hle:=sum_proj_le_sum (maskIdxs m') (rootWord g.val x.val) hnd
   (fun i hi=>by rw [hxs.1]; exact hidx i hi)
  have hx16:=hxs.2.1
  omega
 rw [hc _ hval hsum, ← countStrict_eq_prefSum g g' x m' r hlen]
def strictNatP {α : Type} (x : Nat) (k : Nat→ α) : α :=
  match x + 1 with | 0=>k 0 | v + 1=>k v
theorem strictNatP_eq {α : Type} (x : Nat) (k : Nat→ α) : strictNatP x k=k x:=rfl
def strictTreeP {α : Type} : (k : Nat)→ DTree k→ (DTree k→ α)→ α
  | 0,v,cont=>strictNatP v cont
  | _ + 1,none,cont=>cont none
  | k + 1,some c,cont =>
    strictTreeP k c.v0 fun x0=>strictTreeP k c.v1 fun x1=>strictTreeP k c.v2 fun x2 =>
    strictTreeP k c.v3 fun x3=>strictTreeP k c.v4 fun x4=>strictTreeP k c.v5 fun x5 =>
    strictTreeP k c.v6 fun x6=>strictTreeP k c.v7 fun x7=>strictTreeP k c.v8 fun x8 =>
    strictTreeP k c.v9 fun x9=>strictTreeP k c.v10 fun x10 =>
    cont (some ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10⟩)
theorem strictTreeP_eq {α : Type} : ∀ (k : Nat) (t : DTree k) (cont : DTree k→ α),strictTreeP k t cont=cont t
  | 0,_,_=>rfl
  | _ + 1,none,_=>rfl
  | k + 1,some ⟨_,_,_,_,_,_,_,_,_,_,_⟩,cont=>by simp only [strictTreeP,strictTreeP_eq]
def mkNode11P {k : Nat} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : DTree k) : DTree (k + 1) :=
  if isZeroTree k x0 && isZeroTree k x1 && isZeroTree k x2 && isZeroTree k x3 &&
     isZeroTree k x4 && isZeroTree k x5 && isZeroTree k x6 && isZeroTree k x7 &&
     isZeroTree k x8 && isZeroTree k x9 && isZeroTree k x10 then none
  else some ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10⟩
def addDTreeP : (k : Nat)→ DTree k→ DTree k→ DTree k
 | 0,a,b=>a + b
 | _ + 1,none,b=>b
 | _ + 1,a,none=>a
 | k + 1,some a,some b =>
  some ⟨addDTreeP k a.v0 b.v0,addDTreeP k a.v1 b.v1,addDTreeP k a.v2 b.v2,addDTreeP k a.v3 b.v3,
     addDTreeP k a.v4 b.v4,addDTreeP k a.v5 b.v5,addDTreeP k a.v6 b.v6,addDTreeP k a.v7 b.v7,
     addDTreeP k a.v8 b.v8,addDTreeP k a.v9 b.v9,addDTreeP k a.v10 b.v10⟩
def exp01P (m : Nat) : Nat :=
 strictNatP m fun m =>
 (m % 2) + B * ((m / 2 % 2) + B * ((m / 4 % 2) + B * ((m / 8 % 2) + B *
 ((m / 16 % 2) + B * ((m / 32 % 2) + B * ((m / 64 % 2) + B *
 ((m / 128 % 2) + B * ((m / 256 % 2) + B * ((m / 512 % 2) + B * (m / 1024 % 2))))))))))
def leaf11P (p : Nat) : DTree 1 :=
 some ⟨exp01P (p % 2048),exp01P (p / 2048 % 2048),exp01P (p / 4194304 % 2048),
    exp01P (p / 8589934592 % 2048),exp01P (p / 17592186044416 % 2048),
    exp01P (p / 0x80000000000000 % 2048),exp01P (p / 0x40000000000000000 % 2048),
    exp01P (p / 0x20000000000000000000 % 2048),exp01P (p / 0x10000000000000000000000 % 2048),
    exp01P (p / 0x8000000000000000000000000 % 2048),exp01P (p / 0x4000000000000000000000000000 % 2048)⟩
def row15Beq_selfP (r : Row15) : Row15.beq r r=true:=by
 cases r; simp [Row15.beq]
theorem grid6Beq_selfP (g : Grid6) : Grid6.beq g g=true:=by
 cases g; simp [Grid6.beq,row15Beq_selfP]
def strictRow15P {α : Type} (r : Row15) (k : Row15→ α) : α :=
  strictNatP r.c0 fun c0=>strictNatP r.c1 fun c1=>strictNatP r.c2 fun c2 =>
  strictNatP r.c3 fun c3=>strictNatP r.c4 fun c4=>strictNatP r.c5 fun c5 =>
  strictNatP r.c6 fun c6=>strictNatP r.c7 fun c7=>strictNatP r.c8 fun c8 =>
  strictNatP r.c9 fun c9=>strictNatP r.c10 fun c10=>strictNatP r.c11 fun c11 =>
  strictNatP r.c12 fun c12=>strictNatP r.c13 fun c13=>strictNatP r.c14 fun c14 =>
  k ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14⟩
theorem strictRow15P_eq {α : Type} (r : Row15) (k : Row15→ α) : strictRow15P r k=k r:=by
  cases r; rfl
def strictGrid6P {α : Type} (g : Grid6) (k : Grid6→ α) : α :=
  strictRow15P g.r0 fun r0=>strictRow15P g.r1 fun r1=>strictRow15P g.r2 fun r2 =>
  strictRow15P g.r3 fun r3=>strictRow15P g.r4 fun r4=>strictRow15P g.r5 fun r5 =>
  k ⟨r0,r1,r2,r3,r4,r5⟩
theorem strictGrid6P_eq {α : Type} (g : Grid6) (k : Grid6→ α) : strictGrid6P g k=k g:=by
  cases g; simp only [strictGrid6P,strictRow15P_eq]
def row15AddP (a b : Row15) : Row15 :=
 ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3,a.c4+b.c4,a.c5+b.c5,a.c6+b.c6,a.c7+b.c7,
  a.c8+b.c8,a.c9+b.c9,a.c10+b.c10,a.c11+b.c11,a.c12+b.c12,a.c13+b.c13,a.c14+b.c14⟩
theorem row15AddP_get (a b : Row15) (t : Nat) : (row15AddP a b).get t=a.get t + b.get t:=by
 match t with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | _ + 14=>rfl
def grid6AddP (a b : Grid6) : Grid6 :=
 ⟨row15AddP a.r0 b.r0,row15AddP a.r1 b.r1,row15AddP a.r2 b.r2,
  row15AddP a.r3 b.r3,row15AddP a.r4 b.r4,row15AddP a.r5 b.r5⟩
theorem grid6AddP_get (a b : Grid6) (n t : Nat) : (grid6AddP a b).get n t=a.get n t + b.get n t:=by
 match n with
 | 0 | 1 | 2 | 3 | 4 | _ + 5=>exact row15AddP_get _ _ t
def foldGrid6StrictP : List Grid6→ Grid6→ Grid6
 | [],acc=>acc
 | g :: gs, acc => strictGrid6P (grid6AddP acc g) fun acc' => foldGrid6StrictP gs acc'
theorem foldGrid6StrictP_get : ∀ (gs : List Grid6) (acc : Grid6) (n t : Nat),
  (foldGrid6StrictP gs acc).get n t=acc.get n t + (gs.map fun g=>g.get n t).sum
 | [],acc,_,_=>by simp [foldGrid6StrictP]
 | g :: gs,acc,n,t=>by
  simp only [foldGrid6StrictP,strictGrid6P_eq,foldGrid6StrictP_get,grid6AddP_get,List.map_cons,List.sum_cons]
  omega
def mkCDFP : (k : Nat)→ DTree k→ DTree k
 | 0,v=>prefixLeaf v
 | _ + 1,none=>none
 | k + 1,some c =>
  strictTreeP k (mkCDFP k c.v0) fun p1 =>
  strictTreeP k (addDTreeP k p1 (mkCDFP k c.v1)) fun p2 =>
  strictTreeP k (addDTreeP k p2 (mkCDFP k c.v2)) fun p3 =>
  strictTreeP k (addDTreeP k p3 (mkCDFP k c.v3)) fun p4 =>
  strictTreeP k (addDTreeP k p4 (mkCDFP k c.v4)) fun p5 =>
  strictTreeP k (addDTreeP k p5 (mkCDFP k c.v5)) fun p6 =>
  strictTreeP k (addDTreeP k p6 (mkCDFP k c.v6)) fun p7 =>
  strictTreeP k (addDTreeP k p7 (mkCDFP k c.v7)) fun p8 =>
  strictTreeP k (addDTreeP k p8 (mkCDFP k c.v8)) fun p9 =>
  strictTreeP k (addDTreeP k p9 (mkCDFP k c.v9)) fun p10 =>
  mkNode11P (zeroTree k) p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
end A156.Prefix17
end

