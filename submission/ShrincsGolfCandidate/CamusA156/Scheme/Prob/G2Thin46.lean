-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
section
noncomputable section
namespace A156.G2.Thin46
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.Detach A156.Frozen A156.Support A156.Shared
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive
open A156.G2.Schedule A156.G2.Supply A156.G2.Consumer
open A156.Early.Weighted A156.Early.Falling A156.Early.FlowBridge
open A156.Early.FrozenO1 A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.MaskFloor A156.C4Gates
open scoped Classical
def binomAvg (p : Rat) : Nat→ (Nat→ Rat)→ Rat
 | 0,g=>g 0
 | n + 1,g=>(1 - p) * binomAvg p n g + p * binomAvg p n (fun k=>g (k + 1))
theorem binomAvg_add (p : Rat) (n : Nat) (f g : Nat→ Rat) :
  binomAvg p n (fun k=>f k + g k)=binomAvg p n f + binomAvg p n g:=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih =>
  simp only [binomAvg,ih]
  grind
theorem binomAvg_scale (p : Rat) (n : Nat) (c : Rat) (f : Nat→ Rat) :
  binomAvg p n (fun k=>c * f k)=c * binomAvg p n f:=by
 induction n generalizing f with
 | zero=>rfl
 | succ n ih =>
  simp only [binomAvg,ih]
  grind
theorem binomAvg_compose (p2 r : Rat) (n : Nat) (g : Nat→ Rat) :
  binomAvg (p2 * r) n g=binomAvg p2 n (fun m=>binomAvg r m g):=by
 induction n generalizing g with
 | zero=>rfl
 | succ n ih =>
  simp only [binomAvg]
  rw [binomAvg_add,binomAvg_scale,binomAvg_scale,← ih g,← ih (fun k=>g (k + 1))]
  grind
private theorem sumRange_cons (f : Nat→ Rat) (n : Nat) :
  sumRange f (n + 1)=f 0 + sumRange (fun k=>f (k + 1)) n:=by
 induction n with
 | zero=>simp [sumRange]; grind
 | succ n ih =>
  rw [sumRange_succ,ih,sumRange_succ]
  grind
private theorem sumRange_zero (n : Nat) :
  sumRange (fun _=>(0 : Rat)) n=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [sumRange_succ,ih]; grind
private theorem binomPMF_zero_right (n : Nat) (p : Rat) :
  binomPMF n p 0=(1 - p) ^ n:=by
 unfold binomPMF
 simp only [natChoose,Rat.pow_zero,Nat.sub_zero]
 grind
private theorem binomPMF_self (n : Nat) (p : Rat) :
  binomPMF n p n=p ^ n:=by
 unfold binomPMF
 have hc : natChoose n n=1:=by
  rw [← choose_eq_natChoose]
  exact choose_self n
 rw [hc,Nat.sub_self,Rat.pow_zero]
 grind
private theorem binomPMF_succ_step (n k : Nat) (hk : k < n) (p : Rat) :
  binomPMF (n + 1) p (k + 1)=(1 - p) * binomPMF n p (k + 1) + p * binomPMF n p k:=by
 unfold binomPMF
 have hc : natChoose (n + 1) (k + 1)=natChoose n k + natChoose n (k + 1):=rfl
 rw [hc,Rat.natCast_add]
 have hsub : n + 1 - (k + 1)=n - k:=by omega
 have hsub2 : n - k=(n - (k + 1)) + 1:=by omega
 have hpow : (1 - p) ^ (n - k)=(1 - p) ^ (n - (k + 1)) * (1 - p):=by
  rw [hsub2,Rat.pow_succ]
 rw [hsub,Rat.pow_succ p k,hpow]
 grind
theorem binomAvg_eq_sumRange (p : Rat) (n : Nat) (g : Nat→ Rat) :
  binomAvg p n g=sumRange (fun q=>binomPMF n p q * g q) (n + 1):=by
 induction n generalizing g with
 | zero =>
  simp only [binomAvg,sumRange,binomPMF_zero_right,Rat.pow_zero]
  grind
 | succ n ih =>
  rw [binomAvg,ih g,ih (fun k=>g (k + 1))]
  rw [sumRange_cons (fun q=>binomPMF (n + 1) p q * g q) (n + 1)]
  rw [sumRange_succ (fun k=>binomPMF (n + 1) p (k + 1) * g (k + 1)) n]
  rw [sumRange_cons (fun q=>binomPMF n p q * g q) n]
  rw [sumRange_succ (fun q=>binomPMF n p q * g (q + 1)) n]
  have h0 : (1 - p) * (binomPMF n p 0 * g 0)=binomPMF (n + 1) p 0 * g 0:=by
   rw [binomPMF_zero_right,binomPMF_zero_right,Rat.pow_succ]
   grind
  have hN : p * (binomPMF n p n * g (n + 1))=binomPMF (n + 1) p (n + 1) * g (n + 1):=by
   rw [binomPMF_self,binomPMF_self,Rat.pow_succ]
   grind
  have hmid :
    (1 - p) * sumRange (fun k=>binomPMF n p (k + 1) * g (k + 1)) n +
    p * sumRange (fun k=>binomPMF n p k * g (k + 1)) n =
    sumRange (fun k=>binomPMF (n + 1) p (k + 1) * g (k + 1)) n:=by
   rw [← sumRange_mul_left,← sumRange_mul_left,← sumRange_add]
   apply sumRange_congr
   intro k hk
   rw [binomPMF_succ_step n k hk p]
   grind
  grind
theorem binomPMF_thinning_identity (n : Nat) (p2 r : Rat) (g : Nat→ Rat) :
  sumRange (fun q=>binomPMF n (p2 * r) q * g q) (n + 1) =
  sumRange (fun m=>binomPMF n p2 m * sumRange (fun q=>binomPMF m r q * g q) (m + 1)) (n + 1):=by
 rw [← binomAvg_eq_sumRange,binomAvg_compose,binomAvg_eq_sumRange]
 apply sumRange_congr
 intro m _
 rw [binomAvg_eq_sumRange]
def subMean (r : Rat) : (m : Nat)→ ((Fin m→ Bool)→ Rat)→ Rat
 | 0,F=>F Fin.elim0
 | m + 1,F =>
   r * subMean r m (fun b=>F (Fin.cases true b)) +
   (1 - r) * subMean r m (fun b=>F (Fin.cases false b))
def countTrue : {m : Nat}→ (Fin m→ Bool)→ Nat
  | 0,_=>0
  | _ + 1,b=>(if b 0 then 1 else 0) + countTrue (fun i=>b i.succ)
def subList : {m : Nat}→ Tape m→ (Fin m→ Bool)→ List Mark
  | 0,_,_=>[]
  | _ + 1,H,b =>
      if b 0 then H 0 :: subList (fun i=>H i.succ) (fun i=>b i.succ)
      else subList (fun i=>H i.succ) (fun i=>b i.succ)
theorem subMean_zero_fun (r : Rat) (m : Nat) :
  subMean r m (fun _=>(0 : Rat))=0:=by
 induction m with
 | zero=>rfl
 | succ m ih =>
  simp only [subMean,ih]
  grind
theorem subMean_mono {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : Nat)
    {F G : (Fin m→ Bool)→ Rat} (hle : ∀ b,F b ≤ G b) :
    subMean r m F ≤ subMean r m G:=by
  induction m with
  | zero=>exact hle Fin.elim0
  | succ m ih =>
    simp only [subMean]
    have h1:=Rat.mul_le_mul_of_nonneg_left (ih (fun b=>hle (Fin.cases true b))) hr0
    have h2:=Rat.mul_le_mul_of_nonneg_left (ih (fun b=>hle (Fin.cases false b))) (by grind : 0 ≤ 1 - r)
    exact rat_add_le_add h1 h2
theorem subMean_comm_mean {A : Type} (μ : Mean A) (r : Rat) (m : Nat)
    (Φ : (Fin m→ Bool)→ A→ Rat) :
    subMean r m (fun b => μ.run (Φ b)) = μ.run (fun x=>subMean r m (fun b => Φ b x)):=by
  induction m with
  | zero=>rfl
  | succ m ih =>
    simp only [subMean]
    rw [ih (fun b x => Φ (Fin.cases true b) x),ih (fun b x => Φ (Fin.cases false b) x)]
    rw [← μ.scale,← μ.scale,← μ.add]
theorem subMean_countTrue (r : Rat) (m : Nat) (g : Nat→ Rat) :
  subMean r m (fun b=>g (countTrue b))=binomAvg r m g:=by
 induction m generalizing g with
 | zero=>rfl
 | succ m ih =>
  simp only [subMean,binomAvg]
  have hT : (fun b : Fin m→ Bool=>g (countTrue (Fin.cases true b))) =
    fun b=>g (countTrue b + 1):=by
   funext b
   change g ((if true then 1 else 0) + countTrue (fun i=>b i))=_
   simp only [ite_true,Nat.add_comm 1]
  have hF : (fun b : Fin m→ Bool=>g (countTrue (Fin.cases false b))) =
    fun b=>g (countTrue b):=by
   funext b
   change g ((if false then 1 else 0) + countTrue (fun i=>b i))=_
   simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
  rw [hT,hF,ih (fun k=>g (k + 1)),ih g]
  grind
theorem subMean_subset_hits (r : Rat) (m : Nat) (S : Fin m→ Bool) :
   subMean r m (fun b=>ind (∀ j : Fin m,S j=true→ b j=true))=r ^ countTrue S:=by
 induction m with
 | zero =>
   simp only [subMean,countTrue,Rat.pow_zero,ind]
   rw [if_pos (fun j=>Fin.elim0 j)]
 | succ m ih =>
   let S' : Fin m → Bool := fun i => S i.succ
   simp only [subMean]
   by_cases h0 : S 0=true
   · have hT : (fun b : Fin m→ Bool =>
         ind (∀ j : Fin (m + 1),S j=true→ Fin.cases true b j=true)) =
         fun b => ind (∀ j : Fin m, S' j = true → b j = true) := by
       funext b
       congr 1
       apply propext
       constructor
       · intro h j hj; exact h j.succ hj
       · intro h j hj
         cases j using Fin.cases with
         | zero=>rfl
         | succ i=>exact h i hj
     have hF : (fun b : Fin m→ Bool =>
         ind (∀ j : Fin (m + 1),S j=true→ Fin.cases false b j=true)) =
         fun _=>(0 : Rat):=by
       funext b
       unfold ind
       rw [if_neg]
       intro h
       have hfalse:=h 0 h0
       simp at hfalse
     rw [hT,hF,ih S',subMean_zero_fun]
     have hcnt : countTrue S = countTrue S' + 1 := by
       change (if S 0 then 1 else 0) + countTrue S' = countTrue S' + 1
       rw [if_pos h0]; omega
     rw [hcnt,Rat.pow_succ]
     grind
   · have hT : (fun b : Fin m→ Bool =>
         ind (∀ j : Fin (m + 1),S j=true→ Fin.cases true b j=true)) =
         fun b => ind (∀ j : Fin m, S' j = true → b j = true) := by
       funext b
       congr 1
       apply propext
       constructor
       · intro h j hj; exact h j.succ hj
       · intro h j hj
         cases j using Fin.cases with
         | zero=>exact absurd hj h0
         | succ i=>exact h i hj
     have hF : (fun b : Fin m→ Bool =>
         ind (∀ j : Fin (m + 1),S j=true→ Fin.cases false b j=true)) =
         fun b => ind (∀ j : Fin m, S' j = true → b j = true) := by
       funext b
       congr 1
       apply propext
       constructor
       · intro h j hj; exact h j.succ hj
       · intro h j hj
         cases j using Fin.cases with
         | zero=>exact absurd hj h0
         | succ i=>exact h i hj
     rw [hT,hF,ih S']
     have hcnt : countTrue S = countTrue S' := by
       change (if S 0 then 1 else 0) + countTrue S' = countTrue S'
       rw [if_neg h0,Nat.zero_add]
     rw [hcnt]
     grind
theorem iid_subList_eq_listMean (a : Mean Mark) (m : Nat) (b : Fin m→ Bool)
   (F : List Mark→ Rat) :
   (a.iid m).run (fun H=>F (subList H b))=(listMean a (countTrue b)).run F:=by
 induction m generalizing F with
 | zero=>rfl
 | succ m ih =>
   let b' : Fin m → Bool := fun i => b i.succ
   have hsub : ∀ (x : Mark) (H : Tape m),
       subList (Fin.cases x H) b = if b 0 then x :: subList H b' else subList H b' := by
     intro x H
     change (if b 0 then Fin.cases x H 0 :: subList (fun i=>Fin.cases x H i.succ) b'
             else subList (fun i=>Fin.cases x H i.succ) b')=_
     simp only [Fin.cases_zero,Fin.cases_succ]
   change a.run (fun x=>(a.iid m).run (fun H=>F (subList (Fin.cases x H) b)))=_
   by_cases h0 : b 0=true
   · have hcnt : countTrue b = countTrue b' + 1 := by
       change (if b 0 then 1 else 0) + countTrue b' = countTrue b' + 1
       rw [if_pos h0]; omega
     rw [hcnt]
     change a.run (fun x=>(a.iid m).run (fun H=>F (subList (Fin.cases x H) b))) =
       a.run (fun x=>(listMean a (countTrue b')).run (fun xs=>F (x :: xs)))
     apply a.cong
     intro x
     have heq : (fun H=>F (subList (Fin.cases x H) b))=fun H=>F (x :: subList H b'):=by
       funext H; rw [hsub,if_pos h0]
     rw [heq]
     exact ih b' (fun xs => F (x :: xs))
   · have hcnt : countTrue b = countTrue b' := by
       change (if b 0 then 1 else 0) + countTrue b' = countTrue b'
       rw [if_neg h0,Nat.zero_add]
     rw [hcnt]
     have hcon : (fun x : Mark=>(a.iid m).run (fun H=>F (subList (Fin.cases x H) b))) =
         fun _=>(listMean a (countTrue b')).run F:=by
       funext x
       have heq : (fun H=>F (subList (Fin.cases x H) b))=fun H=>F (subList H b'):=by
         funext H; rw [hsub,if_neg h0]
       rw [heq]
       exact ih b' F
     rw [hcon,a.const]
private theorem countTrue_or_singleton :
   ∀ {m : Nat} (S : Fin m→ Bool) (x : Fin m),
     countTrue (fun j=>S j || decide (j=x)) ≤ countTrue S + 1
 | 0,_,x=>Fin.elim0 x
 | m + 1,S,x=>by
   cases x using Fin.cases with
   | zero =>
     have htail : (fun i : Fin m=>S i.succ || decide (i.succ=(0 : Fin (m + 1)))) =
         fun i=>S i.succ:=by
       funext i
       simp [Fin.succ_ne_zero]
     change (if (S 0 || decide ((0 : Fin (m + 1))=0)) then 1 else 0) +
         countTrue (fun i : Fin m=>S i.succ || decide (i.succ=0)) ≤
       (if S 0 then 1 else 0) + countTrue (fun i : Fin m=>S i.succ) + 1
     rw [htail]
     cases S 0 <;> simp <;> omega
   | succ x' =>
     have htail : (fun i : Fin m=>S i.succ || decide (i.succ=x'.succ)) =
         fun i=>S i.succ || decide (i=x'):=by
       funext i
       have heq : (i.succ=x'.succ) ↔ (i=x'):=⟨Fin.succ_inj.mp,congrArg Fin.succ⟩
       simp [heq]
     have h0 : decide ((0 : Fin (m + 1))=x'.succ)=false:=by
       simp [Ne.symm (Fin.succ_ne_zero x')]
     change (if (S 0 || decide ((0 : Fin (m + 1))=x'.succ)) then 1 else 0) +
         countTrue (fun i : Fin m=>S i.succ || decide (i.succ=x'.succ)) ≤
       (if S 0 then 1 else 0) + countTrue (fun i : Fin m=>S i.succ) + 1
     rw [h0,Bool.or_false,htail]
     have ih:=countTrue_or_singleton (fun i=>S i.succ) x'
     omega
private theorem countTrue_zero (m : Nat) : countTrue (fun _ : Fin m=>false)=0:=by
 induction m with
 | zero=>rfl
 | succ m ih =>
  change 0 + countTrue (fun _ : Fin m=>false)=0
  rw [ih]
theorem countTrue_image_le (m : Nat) :
   ∀ (k : Nat) (w : Fin k→ Fin m),
     countTrue (fun j : Fin m=>decide (∃ idx : Fin k,w idx=j)) ≤ k
 | 0,w=>by
   have heq : (fun j : Fin m=>decide (∃ idx : Fin 0,w idx=j))=fun _=>false:=by
     funext j
     simp only [decide_eq_false_iff_not]
     rintro ⟨idx,_⟩; exact Fin.elim0 idx
   rw [heq,countTrue_zero]
   exact Nat.le_refl 0
 | k + 1,w=>by
   let w' : Fin k → Fin m := fun i => w i.succ
   have heq : (fun j : Fin m=>decide (∃ idx : Fin (k + 1),w idx=j)) =
       fun j => (decide (∃ i : Fin k, w' i = j)) || decide (j = w 0) := by
     funext j
     apply Bool.eq_iff_iff.mpr
     simp only [Bool.or_eq_true,decide_eq_true_eq]
     constructor
     · rintro ⟨idx,rfl⟩
       cases idx using Fin.cases with
       | zero=>exact .inr rfl
       | succ i=>exact .inl ⟨i,rfl⟩
     · rintro (⟨i,rfl⟩ | rfl)
       · exact ⟨i.succ,rfl⟩
       · exact ⟨0,rfl⟩
   rw [heq]
   have h1 := countTrue_or_singleton (fun j => decide (∃ i : Fin k, w' i = j)) (w 0)
   have ih:=countTrue_image_le m k w'
   omega
private theorem subList_mem_of_true :
   ∀ {m : Nat} (H : Tape m) (b : Fin m→ Bool) (j : Fin m),
     b j=true→ ∃ i : Fin (subList H b).length,(ofList (subList H b)) i=H j
 | 0,_,_,j,_=>Fin.elim0 j
 | m + 1,H,b,j,hj=>by
   cases j using Fin.cases with
   | zero =>
     have hsub : subList H b=H 0 :: subList (fun i=>H i.succ) (fun i=>b i.succ):=by
       change (if b 0 then H 0 :: subList (fun i=>H i.succ) (fun i=>b i.succ)
               else subList (fun i=>H i.succ) (fun i=>b i.succ))=_
       rw [if_pos hj]
     refine ⟨⟨0,by rw [hsub]; simp⟩,?_⟩
     simp only [ofList,hsub]
     rfl
   | succ j' =>
     obtain ⟨i', hi'⟩ := subList_mem_of_true (fun i => H i.succ) (fun i => b i.succ) j' hj
     by_cases h0 : b 0=true
     · have hsub : subList H b=H 0 :: subList (fun i=>H i.succ) (fun i=>b i.succ):=by
         change (if b 0 then H 0 :: subList (fun i=>H i.succ) (fun i=>b i.succ)
                 else subList (fun i=>H i.succ) (fun i=>b i.succ))=_
         rw [if_pos h0]
       refine ⟨⟨i'.val + 1,by rw [hsub,List.length_cons]; exact Nat.succ_lt_succ i'.isLt⟩,?_⟩
       simp only [ofList,hsub]
       exact hi'
     · have hsub : subList H b=subList (fun i=>H i.succ) (fun i=>b i.succ):=by
         change (if b 0 then H 0 :: subList (fun i=>H i.succ) (fun i=>b i.succ)
                 else subList (fun i=>H i.succ) (fun i=>b i.succ))=_
         rw [if_neg h0]
       refine ⟨⟨i'.val,by rw [hsub]; exact i'.isLt⟩,?_⟩
       simp only [ofList,hsub]
       exact hi'
theorem direct_witness_46 {m : Nat} {H : Tape m} {t : Mark} (h : Direct H t) :
    ∃ w : Fin 46→ Fin m,Direct (fun r=>H (w r)) t:=by
  have hpriv : ∀ k : Fin 2,∃ j : Fin m,(H j).site 38=t.site 38∧t.bottom k ≤ (H j).bottom k :=
    h.1
  have hroot : ∀ d : Fin 6,∃ j : Fin m,
      ((H j).owner=t.owner∧window t.leaf d.val (H j).leaf) ∨
      ((H j).owner=t.owner∧branch (H j).leaf d.val=branch t.leaf d.val ∧
        t.rootRank d.val ≤ (H j).rootRank d.val):=by
    intro d
    rcases h.2.1 d.val d.isLt with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact ⟨j,.inl hj⟩
    · exact ⟨j,.inr hj⟩
  have hring : ∀ e : Fin 38,∃ j : Fin m,
      (H j).site (e.val + 1)=sib t e.val ∨
      (sib (H j) e.val=sib t e.val∧t.rank e.val ≤ (H j).rank e.val):=by
    intro e
    rcases h.2.2 e.val e.isLt with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact ⟨j,.inl hj⟩
    · exact ⟨j,.inr hj⟩
  let w : Fin 46 → Fin m := fun idx =>
    if h1 : idx.val < 2 then Classical.choose (hpriv ⟨idx.val,h1⟩)
    else if h2 : idx.val < 8 then Classical.choose (hroot ⟨idx.val - 2,by omega⟩)
    else Classical.choose (hring ⟨idx.val - 8,by omega⟩)
  refine ⟨w,?_,?_,?_⟩
  · intro k
    refine ⟨⟨k.val,by have:=k.isLt; omega⟩,?_⟩
    have hw : w ⟨k.val, by have := k.isLt; omega⟩ = Classical.choose (hpriv k) := by
      simp only [w,dif_pos k.isLt]
    dsimp only
    rw [hw]
    exact Classical.choose_spec (hpriv k)
  · intro d hd
    let idx : Fin 46:=⟨d + 2,by omega⟩
    have hw : w idx=Classical.choose (hroot ⟨d,hd⟩):=by
      have hnot : ¬ d + 2 < 2:=by omega
      have hlt8 : d + 2 < 8:=by omega
      simp only [w,idx,dif_neg hnot,dif_pos hlt8,Nat.add_sub_cancel]
    rcases Classical.choose_spec (hroot ⟨d,hd⟩) with hocc | hrk
    · exact .inl ⟨idx,by dsimp only; rwa [hw]⟩
    · exact .inr ⟨idx,by dsimp only; rwa [hw]⟩
  · intro e he
    let idx : Fin 46:=⟨e + 8,by omega⟩
    have hw : w idx=Classical.choose (hring ⟨e,he⟩):=by
      have hnot2 : ¬ e + 8 < 2:=by omega
      have hnot8 : ¬ e + 8 < 8:=by omega
      simp only [w,idx,dif_neg hnot2,dif_neg hnot8,Nat.add_sub_cancel]
    rcases Classical.choose_spec (hring ⟨e,he⟩) with hp | hrk
    · exact .inl ⟨idx,by dsimp only; rwa [hw]⟩
    · exact .inr ⟨idx,by dsimp only; rwa [hw]⟩
theorem direct_pointwise_subMean_ge_pow46 {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {m : Nat} (H : Tape m) (t : Mark) :
    r ^ 46 * ind (Direct H t) ≤
      subMean r m (fun b=>ind (Direct (ofList (subList H b)) t)):=by
  by_cases hd : Direct H t
  · obtain ⟨w,hw⟩:=direct_witness_46 hd
    let S : Fin m→ Bool:=fun j=>decide (∃ idx : Fin 46,w idx=j)
    have hcnt : countTrue S ≤ 46:=countTrue_image_le m 46 w
    have hpow : r ^ 46 ≤ r ^ countTrue S:=rat_pow_antitone hr0 hr1 hcnt
    have hsub_le : subMean r m (fun b=>ind (∀ j : Fin m,S j=true→ b j=true)) ≤
        subMean r m (fun b=>ind (Direct (ofList (subList H b)) t)):=by
      apply subMean_mono hr0 hr1 m
      intro b
      by_cases hhit : ∀ j : Fin m,S j=true→ b j=true
      · have hinc : Included (fun idx : Fin 46=>H (w idx)) (ofList (subList H b)):=by
          intro idx
          have hS : S (w idx)=true:=decide_eq_true ⟨idx,rfl⟩
          obtain ⟨i,hi⟩:=subList_mem_of_true H b (w idx) (hhit (w idx) hS)
          exact ⟨i,hi.symm⟩
        have hdir : Direct (ofList (subList H b)) t:=direct_included _ _ t hinc hw
        simp only [ind,if_pos hhit,if_pos hdir]
        exact Rat.le_refl
      · simp only [ind,if_neg hhit]
        split <;> decide +kernel
    rw [ind,if_pos hd,Rat.mul_one]
    exact Rat.le_trans hpow (by rw [← subMean_subset_hits r m S]; exact hsub_le)
  · rw [ind,if_neg hd,Rat.mul_zero,← subMean_zero_fun r m]
    apply subMean_mono hr0 hr1 m
    intro b
    unfold ind
    split <;> decide +kernel
private theorem binomAvg_comm_mean {A : Type} (μ : Mean A) (p : Rat) (n : Nat)
    (Φ : Nat→ A→ Rat) :
    binomAvg p n (fun q => μ.run (Φ q)) = μ.run (fun x=>binomAvg p n (fun q => Φ q x)):=by
  induction n generalizing Φ with
  | zero=>rfl
  | succ n ih =>
    simp only [binomAvg]
    rw [ih Φ,ih (fun k x => Φ (k + 1) x),← μ.scale,← μ.scale,← μ.add]
theorem direct_binomAvg_ge_pow46 (a : Mean Mark) (m : Nat) {r : Rat} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 46 * direct a m ≤ binomAvg r m (direct a):=by
  have hdirect_unfold : ∀ q : Nat,
      direct a q=a.run (fun t=>(a.iid q).run (fun H=>ind (Direct H t))):=by
    intro q
    unfold direct Tail.sample joint Mean.prob
    rfl
  have hfixed_t : ∀ t : Mark,
      r ^ 46 * (a.iid m).run (fun H=>ind (Direct H t)) ≤
        binomAvg r m (fun q=>(a.iid q).run (fun H=>ind (Direct H t))):=by
    intro t
    have h1 : r ^ 46 * (a.iid m).run (fun H=>ind (Direct H t)) ≤
        subMean r m (fun b=>(a.iid m).run (fun H=>ind (Direct (ofList (subList H b)) t))):=by
      rw [subMean_comm_mean (a.iid m) r m (fun b H=>ind (Direct (ofList (subList H b)) t))]
      rw [← (a.iid m).scale]
      exact (a.iid m).mono (fun H=>direct_pointwise_subMean_ge_pow46 hr0 hr1 H t)
    have hcongr :
        (fun b : Fin m→ Bool=>(a.iid m).run (fun H=>ind (Direct (ofList (subList H b)) t))) =
        fun b=>(a.iid (countTrue b)).run (fun H=>ind (Direct H t)):=by
      funext b
      rw [iid_subList_eq_listMean a m b (fun L=>ind (Direct (ofList L) t)),listMean_eq_iid]
      apply (a.iid (countTrue b)).cong
      intro H
      have hiff:=direct_ofList_toList_iff H t
      by_cases hd : Direct H t
      · simp [ind,hd,hiff.mpr hd]
      · have hnd : ¬ Direct (ofList (toList H)) t:=fun x=>hd (hiff.mp x)
        simp [ind,hd,hnd]
    rw [hcongr] at h1
    rw [subMean_countTrue r m (fun q=>(a.iid q).run (fun H=>ind (Direct H t)))] at h1
    exact h1
  have hstep :
      r ^ 46 * a.run (fun t=>(a.iid m).run (fun H=>ind (Direct H t))) ≤
      a.run (fun t=>binomAvg r m (fun q=>(a.iid q).run (fun H=>ind (Direct H t)))):=by
    rw [← a.scale]
    exact a.mono hfixed_t
  rw [← binomAvg_comm_mean a r m (fun q t=>(a.iid q).run (fun H=>ind (Direct H t)))] at hstep
  have hfun : (fun q=>a.run (fun t=>(a.iid q).run (fun H=>ind (Direct H t))))=direct a:=by
    funext q; exact (hdirect_unfold q).symm
  rw [hfun,← hdirect_unfold m] at hstep
  exact hstep
theorem direct_binom_thin_le_pow46 (a : Mean Mark) (N : Nat) {p1 p2 : Rat}
    (hp1 : 0 < p1) (hle : p1 ≤ p2) (hp2 : p2 ≤ 1) :
    sumRange (fun m=>binomPMF N p2 m * direct a m) (N + 1) ≤
      (p2 / p1) ^ 46 * sumRange (fun q=>binomPMF N p1 q * direct a q) (N + 1):=by
  have hp2_pos : 0 < p2:=by grind
  have hp2_ne : p2 ≠ 0:=rat_ne_zero_of_pos hp2_pos
  have hp1_ne : p1 ≠ 0:=rat_ne_zero_of_pos hp1
  let r : Rat:=p1 / p2
  have hr_pos : 0 < r:=by
    unfold r; rw [Rat.div_def]; exact Rat.mul_pos hp1 (Rat.inv_pos.mpr hp2_pos)
  have hr0 : 0 ≤ r:=Rat.le_of_lt hr_pos
  have hr1 : r ≤ 1:=(rat_div_le_one_iff hp2_pos).mpr hle
  have hp1_eq : p2 * r=p1:=by
    unfold r; rw [Rat.div_def,← Rat.mul_assoc,Rat.mul_comm p2 p1,Rat.mul_assoc,
      Rat.mul_inv_cancel _ hp2_ne,Rat.mul_one]
  have hcomp :
      sumRange (fun q=>binomPMF N p1 q * direct a q) (N + 1) =
      sumRange (fun m=>binomPMF N p2 m * binomAvg r m (direct a)) (N + 1):=by
    rw [← hp1_eq,binomPMF_thinning_identity N p2 r (direct a)]
    apply sumRange_congr
    intro m _
    rw [← binomAvg_eq_sumRange]
  have hlow : r ^ 46 * sumRange (fun m=>binomPMF N p2 m * direct a m) (N + 1) ≤
      sumRange (fun q=>binomPMF N p1 q * direct a q) (N + 1):=by
    rw [hcomp,← sumRange_mul_left]
    apply sumRange_le
    intro m _
    have hpmf_nn : 0 ≤ binomPMF N p2 m:=binomPMF_nonneg N (Rat.le_of_lt hp2_pos) hp2 m
    have hmul:=Rat.mul_le_mul_of_nonneg_left (direct_binomAvg_ge_pow46 a m hr0 hr1) hpmf_nn
    have hrew : r ^ 46 * (binomPMF N p2 m * direct a m)=binomPMF N p2 m * (r ^ 46 * direct a m):=by
      grind
    rw [hrew]
    exact hmul
  have hinv_eq : (p2 / p1) * r=1:=by
    unfold r
    simp only [Rat.div_def]
    calc
      p2 * p1⁻¹ * (p1 * p2⁻¹)=(p2 * p2⁻¹) * (p1⁻¹ * p1):=by grind
      _=1 * 1:=by rw [Rat.mul_inv_cancel _ hp2_ne,Rat.inv_mul_cancel _ hp1_ne]
      _=1:=by decide +kernel
  have hpow_inv : (p2 / p1) ^ 46 * r ^ 46=1:=by
    rw [← rat_mul_pow,hinv_eq]
    have h1 : ∀ n : Nat,(1 : Rat) ^ n=1:=by
      intro n; induction n with
      | zero=>rw [Rat.pow_zero]
      | succ n ih=>rw [Rat.pow_succ,ih]; decide +kernel
    exact h1 46
  have hfac_nn : 0 ≤ (p2 / p1) ^ 46 :=
    rat_pow_nonneg (by rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt hp2_pos) (rat_inv_nonneg_of_pos hp1)) 46
  have hmul:=Rat.mul_le_mul_of_nonneg_left hlow hfac_nn
  rw [← Rat.mul_assoc,hpow_inv,Rat.one_mul] at hmul
  exact hmul
private theorem ratSum_map_nonneg {α : Type} (xs : List α) (F : α → Rat)
    (hnn : ∀ x,0 ≤ F x) : 0 ≤ ratSum (xs.map F):=by
  induction xs with
  | nil=>exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons,ratSum]
    have hx:=hnn x
    grind
theorem ratSum_map_le_of_nodup_subset {α : Type} (E L : List α) (F : α → Rat)
    (nd : E.Nodup) (hsub : ∀ x ∈ E,x ∈ L) (hnn : ∀ x,0 ≤ F x) :
    ratSum (E.map F) ≤ ratSum (L.map F):=by
  induction E generalizing L with
  | nil=>exact ratSum_map_nonneg L F hnn
  | cons x E' ih =>
    have hnd:=List.nodup_cons.mp nd
    have hxL : x ∈ L:=hsub x List.mem_cons_self
    obtain ⟨L1,L2,rfl⟩:=List.append_of_mem hxL
    have hsub' : ∀ y ∈ E', y ∈ L1 ++ L2 := by
      intro y hy
      have hyne : y ≠ x:=fun h=>hnd.1 (h ▸ hy)
      have hyL : y ∈ L1 ++ x :: L2:=hsub y (List.mem_cons_of_mem x hy)
      rcases List.mem_append.mp hyL with h1 | h2
      · exact List.mem_append_left L2 h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact absurd rfl hyne
        · exact List.mem_append_right L1 h2'
    have hih:=ih (L1 ++ L2) hnd.2 hsub'
    have hsplit : ratSum ((L1 ++ x :: L2).map F)=F x + ratSum ((L1 ++ L2).map F):=by
      rw [List.map_append,List.map_cons,ratSum_append,ratSum,List.map_append,ratSum_append]
      grind
    rw [List.map_cons,ratSum,hsplit]
    grind
private theorem sumFinQ_eq_ratSum_map {α : Type} (E : List α) (F : α → Rat) :
    sumFinQ E.length (fun i=>F E[i])=ratSum (E.map F):=by
  induction E with
  | nil=>rfl
  | cons x xs ih =>
    change sumFinQ (xs.length + 1) (fun i=>F (x :: xs)[i])=F x + ratSum (xs.map F)
    rw [sumFinQ_cons,← ih]
    rfl
theorem sumFinQ_le_of_nodup_subset {α : Type} (E L : List α) (F : α → Rat)
    (nd : E.Nodup) (hsub : ∀ x ∈ E,x ∈ L) (hnn : ∀ x,0 ≤ F x) :
    sumFinQ E.length (fun i=>F E[i]) ≤ sumFinQ L.length (fun j=>F L[j]):=by
  rw [sumFinQ_eq_ratSum_map,sumFinQ_eq_ratSum_map]
  exact ratSum_map_le_of_nodup_subset E L F nd hsub hnn
private theorem sumFinQ_scale {n : Nat} (c : Rat) (f : Fin n→ Rat) :
    sumFinQ n (fun i=>c * f i)=c * sumFinQ n f:=by
  induction n with
  | zero=>simp [sumFinQ]
  | succ n ih =>
    rw [sumFinQ_cons,sumFinQ_cons,ih,Rat.mul_add]
private theorem multiExpQ_add_fun {k : Nat} (w : Fin k→ Nat) (n : Nat)
    (Φ Ψ : (Fin k→ Nat)→ Rat) :
    MultiExpQ w n (fun c => Φ c + Ψ c)=MultiExpQ w n Φ + MultiExpQ w n Ψ := by
  induction n generalizing Φ Ψ with
  | zero=>rfl
  | succ n ih =>
    rw [MultiExpQ,MultiExpQ,MultiExpQ,← sumFinQ_add]
    apply sumFinQ_congr
    intro p
    rw [ih]
    grind
private theorem frozen_capMean_nonneg : 0 ≤ A156.Frozen.capMean:=by
 unfold A156.Frozen.capMean
 decide +kernel
private theorem frozen_Y0_div_Y2_nonneg : 0 ≤ A156.Frozen.Y0 / A156.Frozen.Y2:=by
 unfold A156.Frozen.Y0 A156.Frozen.Y2
 decide +kernel
theorem directMeanBound_strong_of_clip {β : Books} {H_high : Rat}
    (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 H_high) :
    DirectMeanBoundAtFullN β A156.G2.Thinning.B1.Y1 (A156.Frozen.capMean + H_high) where
  mu_nonneg:=by
    have hc:=frozen_capMean_nonneg
    have hh:=hClip.H_nonneg
    grind
  direct_le:=fun y E nd hS=>by
    have hsplit :
        sumFinQ E.length (fun i =>
          a150Weight E[i] *
            (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>direct (law β y E[i]) (c i)) /
              (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) =
        sumFinQ E.length (fun i =>
          a150Weight E[i] *
            (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>directCapMean 28 (law β y E[i]) (c i)) /
              (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) +
        sumFinQ E.length (fun i =>
          a150Weight E[i] *
            (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c =>
              direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)) /
              (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)):=by
      rw [← sumFinQ_add]
      apply sumFinQ_congr
      intro i
      have hfun : (fun c : Fin E.length→ Nat=>direct (law β y E[i]) (c i)) =
          fun c=>directCapMean 28 (law β y E[i]) (c i) +
            (direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)):=by
        funext c; grind
      rw [hfun,multiExpQ_add_fun]
      simp only [Rat.div_def]
      grind
    rw [hsplit]
    exact rat_add_le_add (hClip.capMean_le y E nd hS) (hClip.high_le y E nd hS)
theorem directMeanBound_weak_of_clip_46 {β : Books} {H_high : Rat}
    (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 H_high) :
    DirectMeanBoundAtFullN β A156.G2.Thinning.B1.Y2
      ((A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 * (A156.Frozen.capMean + H_high)) where
  mu_nonneg:=by
    have hpow:=rat_pow_nonneg frozen_Y0_div_Y2_nonneg 46
    have hc:=frozen_capMean_nonneg
    have hh:=hClip.H_nonneg
    exact Rat.mul_nonneg hpow (by grind)
  direct_le:=fun y E nd hS=>by
    obtain ⟨a⟩:=A156.Census.exists_atlas
    have hret_a : Tail.retained a.ps=A156.C4.Y0:=A156.MaskFloor.atlas_totalWeight a
    have hY2_pos : 0 < A156.G2.Thinning.B1.Y2:=by unfold A156.G2.Thinning.B1.Y2; decide
    have hS_pos : 0 < Tail.retained E:=Nat.lt_of_lt_of_le hY2_pos hS
    have hS_le_Y0 : Tail.retained E ≤ A156.C4.Y0:=Tail.retained_cap E nd
    have hY0_pos_nat : 0 < A156.C4.Y0:=c4_Y0_pos
    have hY0_pos : (0 : Rat) < (A156.C4.Y0 : Rat):=Rat.natCast_pos.mpr hY0_pos_nat
    have hY2_pos_q : (0 : Rat) < (A156.G2.Thinning.B1.Y2 : Rat):=Rat.natCast_pos.mpr hY2_pos
    have hS_pos_q : (0 : Rat) < (Tail.retained E : Rat):=Rat.natCast_pos.mpr hS_pos
    have hY1_le_a : A156.G2.Thinning.B1.Y1 ≤ Tail.retained a.ps:=by
      rw [hret_a]; unfold A156.G2.Thinning.B1.Y1 A156.C4.Y0; decide
    have hA_pos : 0 < Tail.retained a.ps:=by rw [hret_a]; exact hY0_pos_nat
    let F0 : Position → Rat := fun p =>
      a150Weight p *
        sumRange (fun q=>binomPMF C4.N_pad (((Tail.stratum p).slot : Rat) / (A156.C4.Y0 : Rat)) q *
          direct (law β y p) q) (C4.N_pad + 1)
    have hterm : ∀ i : Fin E.length,
        a150Weight E[i] *
          (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>direct (law β y E[i]) (c i)) /
            (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N) ≤
        (A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 * F0 E[i]:=by
      intro i
      rw [b1_N_eq_c4_N_pad,multiExpQ_single_div_eq_binomPMF E hS_pos C4.N_pad i (direct (law β y E[i]))]
      let sl : Nat:=(Tail.stratum E[i]).slot
      have hsl_pos_nat : 0 < sl:=by
        dsimp only [sl]; cases Tail.stratum E[i] <;> decide
      have hsl_le_36 : sl ≤ 36:=by
        dsimp only [sl]; cases Tail.stratum E[i] <;> decide
      have hsl_pos : (0 : Rat) < (sl : Rat):=Rat.natCast_pos.mpr hsl_pos_nat
      have hp1 : (0 : Rat) < (sl : Rat) / (A156.C4.Y0 : Rat):=by
        rw [Rat.div_def]; exact Rat.mul_pos hsl_pos (Rat.inv_pos.mpr hY0_pos)
      have hp12 : (sl : Rat) / (A156.C4.Y0 : Rat) ≤ (sl : Rat) / (Tail.retained E : Rat):=by
        apply rat_div_le_div_of_cross hY0_pos hS_pos_q
        exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hS_le_Y0) (Rat.le_of_lt hsl_pos)
      have hp2 : (sl : Rat) / (Tail.retained E : Rat) ≤ 1:=by
        apply (rat_div_le_one_iff hS_pos_q).mpr
        exact Rat.natCast_le_natCast.mpr (by unfold A156.G2.Thinning.B1.Y2 at hS; omega)
      have hthin:=direct_binom_thin_le_pow46 (law β y E[i]) C4.N_pad hp1 hp12 hp2
      have hratio_eq :
          ((sl : Rat) / (Tail.retained E : Rat)) / ((sl : Rat) / (A156.C4.Y0 : Rat)) =
          (A156.C4.Y0 : Rat) / (Tail.retained E : Rat):=by
        have hsl_ne : (sl : Rat) ≠ 0:=rat_ne_zero_of_pos hsl_pos
        have hY0_ne : (A156.C4.Y0 : Rat) ≠ 0:=rat_ne_zero_of_pos hY0_pos
        have hS_ne : (Tail.retained E : Rat) ≠ 0:=rat_ne_zero_of_pos hS_pos_q
        simp only [Rat.div_def,rat_inv_mul_pos hsl_pos (Rat.inv_pos.mpr hY0_pos),Rat.inv_inv]
        calc
          (sl : Rat) * (Tail.retained E : Rat)⁻¹ * ((sl : Rat)⁻¹ * (A156.C4.Y0 : Rat)) =
              ((sl : Rat) * (sl : Rat)⁻¹) * ((A156.C4.Y0 : Rat) * (Tail.retained E : Rat)⁻¹):=by grind
          _=1 * ((A156.C4.Y0 : Rat) * (Tail.retained E : Rat)⁻¹):=by rw [Rat.mul_inv_cancel _ hsl_ne]
          _=(A156.C4.Y0 : Rat) * (Tail.retained E : Rat)⁻¹ := by rw [Rat.one_mul]
      have hratio_le :
          (A156.C4.Y0 : Rat) / (Tail.retained E : Rat) ≤ A156.Frozen.Y0 / A156.Frozen.Y2:=by
        rw [c4_Y0_cast_eq_frozen_Y0,← b1_Y2_cast_eq_frozen_Y2]
        apply rat_div_le_div_of_cross hS_pos_q hY2_pos_q
        exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hS)
          (by unfold A156.Frozen.Y0; decide +kernel)
      have hratio_nn : 0 ≤ (A156.C4.Y0 : Rat) / (Tail.retained E : Rat):=by
        rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt hY0_pos) (rat_inv_nonneg_of_pos hS_pos_q)
      have hpow_le : ((A156.C4.Y0 : Rat) / (Tail.retained E : Rat)) ^ 46 ≤
          (A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 :=
        rat_pow_le_pow_of_le hratio_nn hratio_le 46
      have hsum0_nn : 0 ≤ sumRange (fun q=>binomPMF C4.N_pad ((sl : Rat) / (A156.C4.Y0 : Rat)) q *
          direct (law β y E[i]) q) (C4.N_pad + 1):=by
        rw [← sumRange_zero (C4.N_pad + 1)]
        apply sumRange_le
        intro q _
        exact Rat.mul_nonneg
          (binomPMF_nonneg C4.N_pad (Rat.le_of_lt hp1) (Rat.le_trans hp12 hp2) q)
          (direct_nonneg _ q)
      rw [hratio_eq] at hthin
      have hstep:=Rat.le_trans hthin (Rat.mul_le_mul_of_nonneg_right hpow_le hsum0_nn)
      have hw:=Rat.mul_le_mul_of_nonneg_left hstep (a150Weight_nonneg E[i])
      have hrew :
          a150Weight E[i] * ((A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 *
            sumRange (fun q=>binomPMF C4.N_pad ((sl : Rat) / (A156.C4.Y0 : Rat)) q *
              direct (law β y E[i]) q) (C4.N_pad + 1)) =
          (A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 * F0 E[i]:=by
        dsimp only [F0,sl]
        rw [← Rat.mul_assoc,Rat.mul_comm (a150Weight E[i]) _,Rat.mul_assoc]
      exact hrew ▸ hw
    have hsum1 :
        sumFinQ E.length (fun i =>
          a150Weight E[i] *
            (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>direct (law β y E[i]) (c i)) /
              (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤
        (A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 * sumFinQ E.length (fun i=>F0 E[i]):=by
      rw [← sumFinQ_scale]
      exact sumFinQ_le_sumFinQ hterm
    have hF0_nn : ∀ p : Position,0 ≤ F0 p:=by
      intro p
      dsimp only [F0]
      apply Rat.mul_nonneg (a150Weight_nonneg p)
      have hsl_le : ((Tail.stratum p).slot : Rat) / (A156.C4.Y0 : Rat) ≤ 1:=by
        apply (rat_div_le_one_iff hY0_pos).mpr
        apply Rat.natCast_le_natCast.mpr
        cases Tail.stratum p <;> unfold A156.C4.Y0 <;> decide
      have hsl_nn : 0 ≤ ((Tail.stratum p).slot : Rat) / (A156.C4.Y0 : Rat):=by
        rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hY0_pos)
      rw [← sumRange_zero (C4.N_pad + 1)]
      apply sumRange_le
      intro q _
      exact Rat.mul_nonneg (binomPMF_nonneg C4.N_pad hsl_nn hsl_le q) (direct_nonneg _ q)
    have hext:=sumFinQ_le_of_nodup_subset E a.ps F0 nd (fun p _=>a.all p) hF0_nn
    have hatlas_eq :
        sumFinQ a.ps.length (fun j=>F0 a.ps[j]) =
        sumFinQ a.ps.length (fun j =>
          a150Weight a.ps[j] *
            (MultiExpQ (slotW a.ps) A156.G2.Thinning.B1.N (fun c=>direct (law β y a.ps[j]) (c j)) /
              (Tail.retained a.ps : Rat) ^ A156.G2.Thinning.B1.N)):=by
      apply sumFinQ_congr
      intro j
      dsimp only [F0]
      rw [b1_N_eq_c4_N_pad,
          multiExpQ_single_div_eq_binomPMF a.ps hA_pos C4.N_pad j (direct (law β y a.ps[j])),
          hret_a]
    have hstrong:=(directMeanBound_strong_of_clip hClip).direct_le y a.ps a.nd hY1_le_a
    rw [← hatlas_eq] at hstrong
    have hpow_nn:=rat_pow_nonneg frozen_Y0_div_Y2_nonneg 46
    exact Rat.le_trans hsum1 (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hext hstrong) hpow_nn)
theorem directMeanBound_mono {β : Books} {Y : Nat} {μ₁ μ₂ : Rat}
    (h : DirectMeanBoundAtFullN β Y μ₁) (hle : μ₁ ≤ μ₂) :
    DirectMeanBoundAtFullN β Y μ₂ where
  mu_nonneg:=Rat.le_trans h.mu_nonneg hle
  direct_le:=fun y E nd hS=>Rat.le_trans (h.direct_le y E nd hS) hle
def muStrong315 : Rat:=A156.Frozen.ms
def muWeak601 : Rat:=A156.Frozen.mw
def muWeak61 : Rat:=A156.Frozen.mw
def smallFee (mu g beta : Rat) : Rat :=
 1 / 2 ^ 20 + 1 / (A156.Frozen.s * 2 ^ 240) +
  (2 ^ 181 * beta / (A156.Frozen.s * A156.Frozen.n)) * A156.Frozen.raw mu g A156.Frozen.Y1
def largeFee (mu g : Rat) : Rat :=
 (1 + 2 ^ 31) / 2 ^ 70 + 1 / 2 ^ 336 + 2 ^ 132 * A156.Frozen.raw mu g A156.Frozen.Y1
def outerRate (mu g beta : Rat) : Rat :=
 A156.Frozen.add + A156.Frozen.factor *
  (A156.Frozen.strike + A156.Frozen.ratio * (A156.Frozen.price + g + A156.Frozen.loss) +
   A156.Frozen.hit + max (smallFee mu g beta) (largeFee mu g))
theorem repricing_margins_exact :
  (A156.Frozen.capMean + A156.Frozen.loss < muStrong315) ∧
  ((A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 * (A156.Frozen.capMean + A156.Frozen.loss) < muWeak601) ∧
  ((A156.Frozen.Y0 / A156.Frozen.Y2) ^ 46 * muStrong315 < muWeak61) ∧
  (A156.Frozen.ratio * (muWeak601 + A156.Frozen.gw) < 2 * A156.Frozen.strike) ∧
  (A156.Frozen.ratio * (muWeak61 + A156.Frozen.gw) < 2 * A156.Frozen.strike) ∧
  (A156.Frozen.raw muWeak601 A156.Frozen.gw A156.Frozen.Y2 <
   5 * A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1) ∧
  (A156.Frozen.raw muWeak601 A156.Frozen.gw A156.Frozen.Y2 <
   (23 / 10 : Rat) * A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1) ∧
  (A156.Frozen.raw muWeak61 A156.Frozen.gw A156.Frozen.Y2 <
   5 * A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1) ∧
  (A156.Frozen.raw muWeak601 A156.Frozen.gw A156.Frozen.Y2 <
   5 * A156.Frozen.raw muStrong315 A156.Frozen.alt A156.Frozen.Y1) ∧
  (1 + A156.Frozen.n * 36 / A156.Frozen.Y2 < 16) ∧
  (outerRate muStrong315 A156.Frozen.gs 16 < 1) ∧
  (outerRate muStrong315 A156.Frozen.alt 16 < 1):=by
 decide +kernel
theorem directMeanBound_strong_315 {β : Books}
    (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss) :
    DirectMeanBoundAtFullN β A156.G2.Thinning.B1.Y1 muStrong315 :=
  directMeanBound_mono (directMeanBound_strong_of_clip hClip) (Rat.le_of_lt repricing_margins_exact.1)
theorem directMeanBound_weak_601 {β : Books}
    (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss) :
    DirectMeanBoundAtFullN β A156.G2.Thinning.B1.Y2 muWeak601 :=
  directMeanBound_mono (directMeanBound_weak_of_clip_46 hClip)
    (Rat.le_of_lt repricing_margins_exact.2.1)
end A156.G2.Thin46
end
end
section
noncomputable section
namespace A156.G2.FixedTape
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.Detach A156.Frozen A156.Support A156.Shared
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive
open A156.G2.Schedule A156.G2.Supply A156.G2.Consumer A156.G2.Thin46
open A156.MaskFloor A156.C4Gates
open scoped Classical
private theorem rat_mul_sub_ft (a b c : Rat) : a * b - a * c=a * (b - c):=by grind
private theorem rat_mul_add_sub_ft (a b c : Rat) : a * (b + c) - a * b=a * c:=by grind
private theorem rat_max_le_add_ft {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ≤ a + b:=by
  change (if a ≤ b then b else a) ≤ a + b
  split <;> grind
private theorem rat_add_le_three_mul_of_lt_two_mul_ft {s x : Rat} (hx : x < 2 * s) :
    s + x ≤ 3 * s:=by grind
private theorem rat_min_le_left_ft (a b : Rat) : min a b ≤ a:=by
 change (if a ≤ b then a else b) ≤ a
 split <;> grind
private theorem rat_min_le_right_ft (a b : Rat) : min a b ≤ b:=by
 change (if a ≤ b then a else b) ≤ b
 split <;> grind
private theorem rat_min_nonneg_ft {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b:=by
  change 0 ≤ (if a ≤ b then a else b)
  split <;> grind
private theorem rat_add_nonneg_ft {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b:=by grind
theorem multiTapeMean_snoc (β : Books) (y : Target) (E : List Position) (hpos : 0 < Tail.retained E) :
  ∀ (m : Nat) (Ψ : List (Fin E.length × Mark)→ Rat),
   (multiTapeMean β y E hpos (m + 1)).run (fun τ => Ψ (toList τ)) =
   (multiTapeMean β y E hpos m).run (fun τ =>
    (posDist E hpos).run (fun p =>
     (law β y E[p]).run (fun mk => Ψ (toList τ ++ [(p,mk)]))))
 | 0,Ψ => by
  change (posDist E hpos).run (fun p =>
    (law β y E[p]).run (fun mk => Ψ (toList (Fin.cases (p,mk) (fun i=>Fin.elim0 i))))) =
   (posDist E hpos).run (fun p =>
    (law β y E[p]).run (fun mk => Ψ (toList (fun i : Fin 0=>Fin.elim0 i) ++ [(p,mk)])))
  apply (posDist E hpos).cong; intro p
  apply (law β y E[p]).cong; intro mk
  rw [toList_cases]
  rfl
 | m + 1,Ψ => by
  change (posDist E hpos).run (fun p0 =>
    (law β y E[p0]).run (fun mk0 =>
     (multiTapeMean β y E hpos (m + 1)).run (fun rest =>
      Ψ (toList (Fin.cases (p0,mk0) rest))))) =
   (posDist E hpos).run (fun p0 =>
    (law β y E[p0]).run (fun mk0 =>
     (multiTapeMean β y E hpos m).run (fun rest =>
      (posDist E hpos).run (fun p =>
       (law β y E[p]).run (fun mk =>
        Ψ (toList (Fin.cases (p0,mk0) rest) ++ [(p,mk)]))))))
  apply (posDist E hpos).cong; intro p0
  apply (law β y E[p0]).cong; intro mk0
  have hL : (fun rest : Fin (m + 1)→ Fin E.length × Mark =>
     Ψ (toList (Fin.cases (p0,mk0) rest))) =
    fun rest => Ψ ((p0,mk0) :: toList rest):=by
   funext rest; rw [toList_cases]
  have hR : (fun rest : Fin m→ Fin E.length × Mark =>
     (posDist E hpos).run (fun p =>
      (law β y E[p]).run (fun mk =>
       Ψ (toList (Fin.cases (p0,mk0) rest) ++ [(p,mk)])))) =
    fun rest =>
     (posDist E hpos).run (fun p =>
      (law β y E[p]).run (fun mk =>
       Ψ ((p0,mk0) :: (toList rest ++ [(p,mk)])))):=by
   funext rest
   apply (posDist E hpos).cong; intro p
   apply (law β y E[p]).cong; intro mk
   rw [toList_cases,List.cons_append]
  rw [hL,hR]
  exact multiTapeMean_snoc β y E hpos m (fun xs => Ψ ((p0,mk0) :: xs))
theorem multiTapeMean_mono_le (β : Books) (y : Target) (E : List Position) (hpos : 0 < Tail.retained E)
  {m n : Nat} (hmn : m ≤ n) (Ψ : List (Fin E.length × Mark)→ Rat)
  (hmono : ∀ steps s,Ψ steps ≤ Ψ (steps ++ [s])) :
  (multiTapeMean β y E hpos m).run (fun τ => Ψ (toList τ)) ≤
  (multiTapeMean β y E hpos n).run (fun τ => Ψ (toList τ)):=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hmn
 clear hmn
 induction d with
 | zero=>rw [Nat.add_zero]; exact Rat.le_refl
 | succ d ih =>
  rw [← Nat.add_assoc]
  refine Rat.le_trans ih ?_
  rw [multiTapeMean_snoc]
  have hconst :
    (multiTapeMean β y E hpos (m + d)).run (fun τ => Ψ (toList τ)) =
    (multiTapeMean β y E hpos (m + d)).run (fun τ =>
     (posDist E hpos).run (fun p =>
      (law β y E[p]).run (fun _ => Ψ (toList τ)))):=by
   apply (multiTapeMean β y E hpos (m + d)).cong; intro τ
   have h1 : (fun p : Fin E.length=>(law β y E[p]).run (fun _ => Ψ (toList τ))) =
     fun _ => Ψ (toList τ):=by
    funext p; exact (law β y E[p]).const _
   rw [h1,(posDist E hpos).const]
  rw [hconst]
  exact (multiTapeMean β y E hpos (m + d)).mono (fun τ =>
   (posDist E hpos).mono (fun p =>
    (law β y E[p]).mono (fun mk=>hmono (toList τ) (p,mk))))
private theorem rat_max_mono_right_ft (c : Rat) {a b : Rat} (h : a ≤ b) : max c a ≤ max c b:=by
  change (if c ≤ a then a else c) ≤ if c ≤ b then b else c
  split <;> split
  · exact h
  · rename_i h1 h2; exact False.elim (h2 (Rat.le_trans h1 h))
  · assumption
  · exact Rat.le_refl
private theorem sumFinQ_scale_ft {n : Nat} (c : Rat) (f : Fin n→ Rat) :
    sumFinQ n (fun i=>c * f i)=c * sumFinQ n f:=by
  induction n with
  | zero=>simp [sumFinQ]
  | succ n ih=>rw [sumFinQ_cons,sumFinQ_cons,ih,Rat.mul_add]
private theorem sumFinQ_sub_ft :
   ∀ {n : Nat} (A B : Fin n→ Rat),
     sumFinQ n A - sumFinQ n B=sumFinQ n (fun i=>A i - B i)
 | 0,_,_=>by unfold sumFinQ; grind
 | n + 1,A,B=>by
   simp only [sumFinQ]
   rw [← sumFinQ_sub_ft (fun i=>A i.castSucc) (fun i=>B i.castSucc)]
   grind
private theorem frozen_strike_nonneg_ft : (0 : Rat) ≤ A156.Frozen.strike:=by
 unfold A156.Frozen.strike; decide +kernel
private theorem frozen_ratio_pos_ft : (0 : Rat) < A156.Frozen.ratio:=by
 unfold A156.Frozen.ratio; decide +kernel
theorem a150_mul_stepGlobalScore_eq_stepWeightedScore (E : List Position) (hpos : 0 < Tail.retained E)
  (F : Fin E.length→ List Mark→ Rat) (steps : List (Fin E.length × Mark)) :
  (A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
   stepGlobalScore E F steps =
  stepWeightedScore (fun i=>a150Weight E[i]) F steps:=by
 have hSpos : (0 : Rat) < (Tail.retained E : Rat):=Rat.natCast_pos.mpr hpos
 have hSne : (Tail.retained E : Rat) ≠ 0:=rat_ne_zero_of_pos hSpos
 unfold stepGlobalScore stepWeightedScore
 rw [← sumFinQ_scale_ft]
 apply sumFinQ_congr
 intro i
 unfold a150Weight slotW
 have hfac :
   (A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
    ((slots E[i] : Rat) / (Tail.retained E : Rat)) =
   A156.Frozen.z * (slots E[i] : Rat) / (A156.C4.Y0 : Rat):=by
  simp only [Rat.div_def]
  calc
   A156.Frozen.z * (Tail.retained E : Rat) * (A156.C4.Y0 : Rat)⁻¹ *
     ((slots E[i] : Rat) * (Tail.retained E : Rat)⁻¹)
     = A156.Frozen.z * (slots E[i] : Rat) * (A156.C4.Y0 : Rat)⁻¹ *
       ((Tail.retained E : Rat) * (Tail.retained E : Rat)⁻¹):=by grind
   _=A156.Frozen.z * (slots E[i] : Rat) * (A156.C4.Y0 : Rat)⁻¹ * 1:=by
     rw [Rat.mul_inv_cancel _ hSne]
   _=A156.Frozen.z * (slots E[i] : Rat) * (A156.C4.Y0 : Rat)⁻¹ := by rw [Rat.mul_one]
 rw [← Rat.mul_assoc,hfac]
private theorem multiTapeMean_b1_clip_ft (β : Books) (y : Target) (E : List Position)
   (hpos : 0 < Tail.retained E) (m : Nat) (α : Fin E.length→ Rat) (hα : ∀ i,0 ≤ α i)
   (hM : sumFinQ E.length (fun i =>
     α i * (MultiExpQ (slotW E) m (fun c=>directCapMean 28 (law β y E[i]) (c i)) /
       (Tail.retained E : Rat) ^ m)) ≤ A156.Frozen.capMean)
   (hEll : sumFinQ E.length (fun i =>
     MultiExpQ (slotW E) m (fun c =>
       ellDirectCapMean 28 A156.Frozen.margin (α i) (law β y E[i]) (c i)) /
       (Tail.retained E : Rat) ^ m) ≤ 17210 / 100000) :
   (multiTapeMean β y E hpos m).run (fun τ =>
     max (A156.Frozen.strike / A156.Frozen.ratio)
       (sumFinQ E.length (fun i => α i * localDirectCap 28 (law β y E[i]) (extractAt i τ)))) ≤
   A156.Frozen.strike / A156.Frozen.ratio + 17210 / 100000:=by
 let μ := multiTapeMean β y E hpos m
 let Xp : Fin E.length → (Fin m → Fin E.length × Mark) → Rat :=
   fun i τ => α i * localDirectCap 28 (law β y E[i]) (extractAt i τ)
 have hM' : μ.run (fun τ => sumFinQ E.length (fun i => Xp i τ)) ≤ A156.Frozen.capMean := by
   rw [mean_sumFinQ]
   have hcongr : ∀ i : Fin E.length,
       μ.run (Xp i) = α i * (MultiExpQ (slotW E) m
         (fun c=>directCapMean 28 (law β y E[i]) (c i)) / (Tail.retained E : Rat) ^ m):=by
     intro i
     simp only [Xp,μ]
     rw [(multiTapeMean β y E hpos m).scale,multiTapeMean_single_eq_multiExpQ β y E hpos m i]
     rfl
   rw [sumFinQ_congr hcongr]
   exact hM
 have hneg : ∀ i j : Fin E.length,i ≠ j→
     cov μ (fun τ => clipD A156.Frozen.margin (Xp i τ))
           (fun τ => clipD A156.Frozen.margin (Xp j τ)) ≤ 0:=fun i j hij =>
   multiTapeMean_pair_cov_nonpos β y E hpos m hij
     (clippedDirect_append_mono 28 A156.Frozen.margin (hα i) (law β y E[i]))
     (clippedDirect_append_mono 28 A156.Frozen.margin (hα j) (law β y E[j]))
 have hEll' : sumFinQ E.length (fun i => μ.run (fun τ => ell A156.Frozen.margin (Xp i τ))) ≤
     17210 / 100000:=by
   have hcongr : ∀ i : Fin E.length,
       μ.run (fun τ => ell A156.Frozen.margin (Xp i τ)) =
       MultiExpQ (slotW E) m
         (fun c=>ellDirectCapMean 28 A156.Frozen.margin (α i) (law β y E[i]) (c i)) /
         (Tail.retained E : Rat) ^ m:=fun i =>
     multiTapeMean_single_eq_multiExpQ β y E hpos m i
       (fun L=>ell A156.Frozen.margin (α i * localDirectCap 28 (law β y E[i]) L))
   rw [sumFinQ_congr hcongr]
   exact hEll
 exact (b1_clip_at_frozen_price μ Xp hM' hneg hEll').2
private theorem multiTapeMean_paidMax_strong_at
   (β : Books) (y : Target) (E : List Position) (hpos : 0 < Tail.retained E)
   {m n : Nat} (hm : m ≤ n) {H_s G_s : Rat}
   (hCap : sumFinQ E.length (fun i =>
     a150Weight E[i] *
       (MultiExpQ (slotW E) n (fun c=>directCapMean 28 (law β y E[i]) (c i)) /
         (Tail.retained E : Rat) ^ n)) ≤ A156.Frozen.capMean)
   (hEll : sumFinQ E.length (fun i =>
     MultiExpQ (slotW E) n (fun c =>
       ellDirectCapMean 28 A156.Frozen.margin (a150Weight E[i]) (law β y E[i]) (c i)) /
       (Tail.retained E : Rat) ^ n) ≤ 17210 / 100000)
   (hHigh : sumFinQ E.length (fun i =>
     a150Weight E[i] *
       (MultiExpQ (slotW E) n (fun c =>
         direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)) /
         (Tail.retained E : Rat) ^ n)) ≤ H_s)
   (hExtra : sumFinQ E.length (fun i =>
     a150Weight E[i] *
       (MultiExpQ (slotW E) n (fun c=>gap β y E[i] (c i)) /
         (Tail.retained E : Rat) ^ n)) ≤ G_s) :
   (multiTapeMean β y E hpos m).run (fun τ =>
     max A156.Frozen.strike
       (A156.Frozen.ratio *
         ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
           stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
   A156.Frozen.strike + A156.Frozen.ratio * (17210 / 100000 + H_s + G_s):=by
 let α : Fin E.length→ Rat:=fun i=>a150Weight E[i]
 have hα : ∀ i,0 ≤ α i:=fun i=>a150Weight_nonneg E[i]
 have hrnn : 0 ≤ A156.Frozen.ratio:=Rat.le_of_lt frozen_ratio_pos_ft
 have hscore_eq : ∀ (k : Nat),
     (fun τ : Fin k→ Fin E.length × Mark =>
       max A156.Frozen.strike
         (A156.Frozen.ratio *
           ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
             stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) =
     fun τ => max A156.Frozen.strike
       (A156.Frozen.ratio *
         stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ)):=by
   intro k; funext τ; congr 2
   exact a150_mul_stepGlobalScore_eq_stepWeightedScore E hpos _ _
 rw [hscore_eq m]
 have hlift:=multiTapeMean_mono_le β y E hpos hm
   (fun steps=>max A156.Frozen.strike
     (A156.Frozen.ratio * stepWeightedScore α (fun i=>localTrue (law β y E[i])) steps))
   (fun steps s=>rat_max_mono_right_ft A156.Frozen.strike
     (Rat.mul_le_mul_of_nonneg_left
       (stepWeightedScore_append_mono hα (fun i=>localTrue_append_mono (law β y E[i])) steps s) hrnn))
 refine Rat.le_trans hlift ?_
 let μ := multiTapeMean β y E hpos n
 let xCap : (Fin n → Fin E.length × Mark) → Rat :=
   fun τ => sumFinQ E.length (fun i => α i * localDirectCap 28 (law β y E[i]) (extractAt i τ))
 let xFull : (Fin n → Fin E.length × Mark) → Rat :=
   fun τ => sumFinQ E.length (fun i => α i * localDirect (law β y E[i]) (extractAt i τ))
 let xTrue : (Fin n → Fin E.length × Mark) → Rat :=
   fun τ => sumFinQ E.length (fun i => α i * localTrue (law β y E[i]) (extractAt i τ))
 have hrew : (fun τ : Fin n→ Fin E.length × Mark =>
       max A156.Frozen.strike (A156.Frozen.ratio *
         stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ))) =
     fun τ => max A156.Frozen.strike (A156.Frozen.ratio * xTrue τ):=by
   funext τ; congr 2; unfold stepWeightedScore xTrue
   apply sumFinQ_congr; intro i; rw [extractAtList_toList]
 rw [hrew]
 have hcf : ∀ τ,xCap τ ≤ xFull τ := fun τ =>
   sumFinQ_le_sumFinQ (fun i =>
     Rat.mul_le_mul_of_nonneg_left (localDirectCap_le_localDirect 28 _ _) (hα i))
 have hft : ∀ τ,xFull τ ≤ xTrue τ := fun τ =>
   sumFinQ_le_sumFinQ (fun i =>
     Rat.mul_le_mul_of_nonneg_left (localDirect_le_localTrue _ _) (hα i))
 have hClipN:=multiTapeMean_b1_clip_ft β y E hpos n α hα hCap hEll
 have hHighN : μ.run (fun τ => xFull τ - xCap τ) ≤ H_s:=by
   have hsub : (fun τ => xFull τ - xCap τ) =
       fun τ => sumFinQ E.length (fun i =>
         α i * localDirectHigh 28 (law β y E[i]) (extractAt i τ)):=by
     funext τ; dsimp only [xFull,xCap]; rw [sumFinQ_sub_ft]
     apply sumFinQ_congr; intro i; unfold localDirectHigh; exact rat_mul_sub_ft _ _ _
   rw [hsub,mean_sumFinQ]
   have hcongr : ∀ i : Fin E.length,
       μ.run (fun τ => α i * localDirectHigh 28 (law β y E[i]) (extractAt i τ)) =
       α i * (MultiExpQ (slotW E) n (fun c =>
         direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)) /
         (Tail.retained E : Rat) ^ n):=by
     intro i; simp only [μ]
     rw [(multiTapeMean β y E hpos n).scale,multiTapeMean_single_eq_multiExpQ β y E hpos n i]
     congr 2
     have hfun : (fun c : Fin E.length→ Nat =>
           (listMean (law β y E[i]) (c i)).run (localDirectHigh 28 (law β y E[i]))) =
         fun c=>direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i):=by
       funext c; unfold localDirectHigh directCapMean; rw [mean_sub,direct_eq_listMean]
     rw [hfun]
   rw [sumFinQ_congr hcongr]
   exact hHigh
 have hExtraN : μ.run (fun τ => xTrue τ - xFull τ) ≤ G_s:=by
   have hsub : (fun τ => xTrue τ - xFull τ) =
       fun τ => sumFinQ E.length (fun i =>
         α i * localExtra (law β y E[i]) (extractAt i τ)):=by
     funext τ; dsimp only [xTrue,xFull]; rw [sumFinQ_sub_ft]
     apply sumFinQ_congr; intro i; rw [localTrue_eq_direct_add_extra]; exact rat_mul_add_sub_ft _ _ _
   rw [hsub,mean_sumFinQ]
   have hcongr : ∀ i : Fin E.length,
       μ.run (fun τ => α i * localExtra (law β y E[i]) (extractAt i τ)) =
       α i * (MultiExpQ (slotW E) n (fun c=>gap β y E[i] (c i)) /
         (Tail.retained E : Rat) ^ n):=by
     intro i; simp only [μ]
     rw [(multiTapeMean β y E hpos n).scale,multiTapeMean_single_eq_multiExpQ β y E hpos n i]
     congr 2
     have hfun : (fun c : Fin E.length→ Nat =>
           (listMean (law β y E[i]) (c i)).run (localExtra (law β y E[i]))) =
         fun c=>gap β y E[i] (c i):=by
       funext c; rw [← extra_eq_listMean]; rfl
     rw [hfun]
   rw [sumFinQ_congr hcongr]
   exact hExtra
 exact b1_true_max_decompose μ xCap xFull xTrue hcf hft hClipN hHighN hExtraN
theorem multiTapeMean_paidMax_strong
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hS : A156.G2.Thinning.B1.Y1 ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
  {H_s G_s : Rat}
  (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 H_s)
  (hExtS : ExtraBoundAtFullN β A156.G2.Thinning.B1.Y1 G_s) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  A156.Frozen.strike + A156.Frozen.ratio * (17210 / 100000 + H_s + G_s):=by
 have hex:=hExtS.extra_le y E nd hS
 rw [← fullN_extra_eq_c4_maskExtraCharge β y E hpos] at hex
 exact multiTapeMean_paidMax_strong_at β y E hpos hm
  (hClip.capMean_le y E nd hS) (hClip.ell_le y E nd hS) (hClip.high_le y E nd hS) hex
theorem multiTapeMean_paidMax_strong_b1
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hS : A156.G2.Thinning.B1.Y1 ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
  (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
  (hC4 : C4LowRows β) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  A156.Frozen.strike + A156.Frozen.ratio * (A156.Frozen.price + A156.Frozen.loss + A156.Frozen.gs) :=
 multiTapeMean_paidMax_strong β y E nd hS hpos hm hClip (extraBoundAtFullN_strong_of_c4LowRows hC4)
private theorem multiTapeMean_paidMax_weak_at
  (β : Books) (y : Target) (E : List Position) (hpos : 0 < Tail.retained E)
  {m n : Nat} (hm : m ≤ n) {S_n : Rat}
  (hTrue : sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) n (fun c=>success (law β y E[i]) (c i)) /
     (Tail.retained E : Rat) ^ n)) ≤ S_n) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  A156.Frozen.strike + A156.Frozen.ratio * S_n:=by
 let α : Fin E.length→ Rat:=fun i=>a150Weight E[i]
 have hα : ∀ i,0 ≤ α i:=fun i=>a150Weight_nonneg E[i]
 have hsn : 0 ≤ A156.Frozen.strike:=frozen_strike_nonneg_ft
 have hrnn : 0 ≤ A156.Frozen.ratio:=Rat.le_of_lt frozen_ratio_pos_ft
 have hscore_eq : ∀ (k : Nat),
   (fun τ : Fin k→ Fin E.length × Mark =>
    max A156.Frozen.strike
     (A156.Frozen.ratio *
      ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
       stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) =
   fun τ => max A156.Frozen.strike
    (A156.Frozen.ratio *
     stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ)):=by
  intro k; funext τ; congr 2
  exact a150_mul_stepGlobalScore_eq_stepWeightedScore E hpos _ _
 rw [hscore_eq m]
 have hlift:=multiTapeMean_mono_le β y E hpos hm
  (fun steps=>max A156.Frozen.strike
   (A156.Frozen.ratio * stepWeightedScore α (fun i=>localTrue (law β y E[i])) steps))
  (fun steps s=>rat_max_mono_right_ft A156.Frozen.strike
   (Rat.mul_le_mul_of_nonneg_left
    (stepWeightedScore_append_mono hα (fun i=>localTrue_append_mono (law β y E[i])) steps s) hrnn))
 refine Rat.le_trans hlift ?_
 let μ := multiTapeMean β y E hpos n
 have hpt : μ.run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio * stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ))) ≤
   μ.run (fun τ => A156.Frozen.strike +
    A156.Frozen.ratio * stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ)):=by
  apply μ.mono
  intro τ
  have hxnn : 0 ≤ A156.Frozen.ratio *
    stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ) :=
   Rat.mul_nonneg hrnn (stepWeightedScore_nonneg hα (fun i L=>localTrue_nonneg _ L) _)
  exact rat_max_le_add_ft hsn hxnn
 refine Rat.le_trans hpt ?_
 rw [μ.add,μ.const,μ.scale]
 have hmean_eq :
   μ.run (fun τ => stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ)) =
   sumFinQ E.length (fun i =>
    a150Weight E[i] *
     (MultiExpQ (slotW E) n (fun c=>success (law β y E[i]) (c i)) /
      (Tail.retained E : Rat) ^ n)):=by
  have hrew : (fun τ : Fin n→ Fin E.length × Mark =>
     stepWeightedScore α (fun i=>localTrue (law β y E[i])) (toList τ)) =
    fun τ => sumFinQ E.length (fun i =>
     a150Weight E[i] * localTrue (law β y E[i]) (extractAt i τ)):=by
   funext τ; unfold stepWeightedScore α
   apply sumFinQ_congr; intro i; rw [extractAtList_toList]
  rw [hrew,mean_sumFinQ]
  apply sumFinQ_congr
  intro i
  simp only [μ]
  rw [(multiTapeMean β y E hpos n).scale,multiTapeMean_single_eq_multiExpQ β y E hpos n i]
  congr 2
  have hfun : (fun c : Fin E.length→ Nat =>
     (listMean (law β y E[i]) (c i)).run (localTrue (law β y E[i]))) =
    fun c=>success (law β y E[i]) (c i):=by
   funext c; exact (success_eq_listMean β y E[i] (c i)).symm
  rw [hfun]
 rw [hmean_eq]
 exact rat_add_le_add Rat.le_refl (Rat.mul_le_mul_of_nonneg_left hTrue hrnn)
theorem multiTapeMean_paidMax_weak
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hS : A156.G2.Thinning.B1.Y2 ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
  {μ_w G_w : Rat}
  (hDirW : DirectMeanBoundAtFullN β A156.G2.Thinning.B1.Y2 μ_w)
  (hExtW : ExtraBoundAtFullN β A156.G2.Thinning.B1.Y2 G_w) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  A156.Frozen.strike + A156.Frozen.ratio * (μ_w + G_w):=by
 refine multiTapeMean_paidMax_weak_at β y E hpos hm ?_
 rw [fullN_a150TrueMean_eq_direct_add_extra β y E hpos]
 exact rat_add_le_add (hDirW.direct_le y E nd hS) (hExtW.extra_le y E nd hS)
theorem multiTapeMean_paidMax_weak_of_clip_601
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hS : A156.G2.Thinning.B1.Y2 ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
  (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
  (hC4 : C4LowRows β) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  A156.Frozen.strike + A156.Frozen.ratio * (muWeak601 + A156.Frozen.gw) :=
 multiTapeMean_paidMax_weak β y E nd hS hpos hm
  (directMeanBound_weak_601 hClip) (extraBoundAtFullN_weak_of_c4LowRows hC4)
theorem multiTapeMean_paidMax_weak_le_three_strike
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hS : A156.G2.Thinning.B1.Y2 ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
  (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
  (hC4 : C4LowRows β) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  3 * A156.Frozen.strike:=by
 refine Rat.le_trans (multiTapeMean_paidMax_weak_of_clip_601 β y E nd hS hpos hm hClip hC4) ?_
 exact rat_add_le_three_mul_of_lt_two_mul_ft repricing_margins_exact.2.2.2.1
private theorem slotW_le_Wmax (E : List Position) (i : Fin E.length) :
  slotW E i ≤ A156.G2.Thinning.B1.Wmax:=by
 unfold slotW A156.G2.Thinning.B1.Wmax slots Sampling.weight
 split <;> split <;> decide
theorem multiTapeMean_rawTrueSq_le
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  {Y : Nat} (hY : A156.G2.Thinning.B1.Y2 ≤ Y) (hS : Y ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
  {bfac : Nat} (hβ : bfac=betaMonoQuad∨bfac=betaMonoLinear∨bfac=betaFrozen)
  {μ G : Rat}
  (hDir : DirectMeanBoundAtFullN β Y μ)
  (hExt : ExtraBoundAtFullN β Y G) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ) ^ 2) ≤
  min 1 ((bfac : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) *
   A156.Frozen.raw μ G (Y : Rat):=by
 rw [multiTapeMean_stepGlobalScore_sq_eq β y E hpos m (fun i=>localTrue (law β y E[i]))]
 have hsum_eq : sumFinNat E.length (slotW E)=Tail.retained E :=
  A156.G2.Lift.sumFinNat_slotW_eq_retained E
 have hS' : Y ≤ sumFinNat E.length (slotW E) := hsum_eq.symm ▸ hS
 have hA:=(goodSheetTrueBound_of_fullN hY hDir hExt).trueMean_le y E nd hS
 have hcongr_f : (fun (i : Fin E.length) (q : Nat) =>
    (listMean (law β y E[i]) q).run (localTrue (law β y E[i]))) =
   fun i q=>success (law β y E[i]) q:=by
  funext i q; exact (success_eq_listMean β y E[i] q).symm
 rw [hcongr_f]
 have hgrowth := b1_outer_secondMoment_growth (slotW E) hY hS' (slotW_le_Wmax E) hm hβ
  (fun i q=>success (law β y E[i]) q)
  (fun i q=>(listMean (law β y E[i]) q).run (fun L=>localTrue (law β y E[i]) L ^ 2))
  (A156.Frozen.Y0 * (μ + G) / ((Y : Rat) * A156.Frozen.z))
  (fun i=>success_zero (law β y E[i]))
  (fun i=>success_rising (law β y E[i]))
  (fun i q=>by
   rw [success_eq_listMean]
   exact (listMean (law β y E[i]) q).mono (fun L=>localTrue_sq_le (law β y E[i]) L))
  hA
 rwa [raw_eq_quad_plus_lin μ G (Y : Rat)] at hgrowth
theorem multiTapeMean_rawTrueSq_beta16
   (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
   {Y : Nat} (hY : A156.G2.Thinning.B1.Y2 ≤ Y) (hS : Y ≤ Tail.retained E)
   (hpos : 0 < Tail.retained E)
   {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
   {μ G : Rat}
   (hDir : DirectMeanBoundAtFullN β Y μ)
   (hExt : ExtraBoundAtFullN β Y G) :
   let val := (multiTapeMean β y E hpos m).run (fun τ =>
     stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ) ^ 2)
   let r:=A156.Frozen.raw μ G (Y : Rat)
   val ≤ min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) * r ∧
   val ≤ ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) * r ∧
   val ≤ r:=by
 dsimp only
 have h1:=multiTapeMean_rawTrueSq_le β y E nd hY hS hpos hm
   (bfac:=betaMonoLinear) (.inr (.inl rfl)) hDir hExt
 have h16 : (betaMonoLinear : Rat)=16:=rfl
 rw [h16] at h1
 have hr_nn : 0 ≤ A156.Frozen.raw μ G (Y : Rat):=by
   rw [← raw_eq_quad_plus_lin]
   have hYpos : (0 : Rat) < (Y : Rat) :=
     Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (by unfold A156.G2.Thinning.B1.Y2; decide) hY)
   have hA_nn:=(goodSheetTrueBound_of_fullN hY hDir hExt).A_nonneg
   have hsq:=rat_sq_nonneg (A156.Frozen.Y0 * (μ + G) / ((Y : Rat) * A156.Frozen.z))
   have hlin : 0 ≤ ((Wmax : Rat) / (Y : Rat)) *
       (A156.Frozen.Y0 * (μ + G) / ((Y : Rat) * A156.Frozen.z)):=by
     rw [Rat.div_def]
     exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hYpos)) hA_nn
   exact rat_add_nonneg_ft hsq hlin
 refine ⟨h1,?_,?_⟩
 · exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right (rat_min_le_right_ft _ _) hr_nn)
 · have hle1 : min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) ≤ 1 :=
     rat_min_le_left_ft _ _
   have hmul:=Rat.mul_le_mul_of_nonneg_right hle1 hr_nn
   rw [Rat.one_mul] at hmul
   exact Rat.le_trans h1 hmul
theorem multiTapeMean_rawTrueSq_strong_of_clip_beta16
   (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
   (hS : A156.G2.Thinning.B1.Y1 ≤ Tail.retained E)
   (hpos : 0 < Tail.retained E)
   {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
   (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
   (hC4 : C4LowRows β) :
   let val := (multiTapeMean β y E hpos m).run (fun τ =>
     stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ) ^ 2)
   let rs:=A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1
   val ≤ min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) * rs ∧
   val ≤ ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) * rs ∧
   val ≤ rs:=by
 have hY2leY1 : A156.G2.Thinning.B1.Y2 ≤ A156.G2.Thinning.B1.Y1:=by
   unfold A156.G2.Thinning.B1.Y2 A156.G2.Thinning.B1.Y1; decide
 have h:=multiTapeMean_rawTrueSq_beta16 β y E nd hY2leY1 hS hpos hm
   (directMeanBound_strong_315 hClip) (extraBoundAtFullN_strong_of_c4LowRows hC4)
 simpa only [b1_Y1_cast_eq_frozen_Y1] using h
theorem multiTapeMean_rawTrueSq_weak_of_clip_601_beta16
   (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
   (hS : A156.G2.Thinning.B1.Y2 ≤ Tail.retained E)
   (hpos : 0 < Tail.retained E)
   {m : Nat} (hm : m ≤ A156.G2.Thinning.B1.N)
   (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
   (hC4 : C4LowRows β) :
   let val := (multiTapeMean β y E hpos m).run (fun τ =>
     stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ) ^ 2)
   let rw_:=A156.Frozen.raw muWeak601 A156.Frozen.gw A156.Frozen.Y2
   let rs:=A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1
   val ≤ min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) * rw_ ∧
   val ≤ min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) * (5 * rs) ∧
   val ≤ 5 * rs:=by
 dsimp only
 have h:=multiTapeMean_rawTrueSq_beta16 β y E nd (Nat.le_refl _) hS hpos hm
   (directMeanBound_weak_601 hClip) (extraBoundAtFullN_weak_of_c4LowRows hC4)
 rw [b1_Y2_cast_eq_frozen_Y2] at h
 have hmin_nn : 0 ≤ min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)):=by
   have hq : 0 ≤ (16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat):=by
     rw [Rat.div_def]
     exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
       (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (by unfold A156.G2.Thinning.B1.N; decide)))
   exact rat_min_nonneg_ft (by decide +kernel) hq
 have hlt:=Rat.le_of_lt repricing_margins_exact.2.2.2.2.2.1
 exact ⟨h.1,Rat.le_trans h.1 (Rat.mul_le_mul_of_nonneg_left hlt hmin_nn),Rat.le_trans h.2.2 hlt⟩
theorem multiTapeMean_r97_bundle_of_clip_beta16 (β : Books)
   (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
   (hC4 : C4LowRows β) :
   (∀ (y : Target) (E : List Position) (nd : E.Nodup)
      (hS : A156.G2.Thinning.B1.Y1 ≤ Tail.retained E) (hpos : 0 < Tail.retained E)
      {m : Nat} (_hm : m ≤ A156.G2.Thinning.B1.N),
      (multiTapeMean β y E hpos m).run (fun τ =>
        max A156.Frozen.strike
          (A156.Frozen.ratio *
            ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
              stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
        A156.Frozen.strike + A156.Frozen.ratio * (A156.Frozen.price + A156.Frozen.loss + A156.Frozen.gs) ∧
      (multiTapeMean β y E hpos m).run (fun τ =>
        stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ) ^ 2) ≤
        min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) *
          A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1) ∧
   (∀ (y : Target) (E : List Position) (nd : E.Nodup)
      (hS : A156.G2.Thinning.B1.Y2 ≤ Tail.retained E) (hpos : 0 < Tail.retained E)
      {m : Nat} (_hm : m ≤ A156.G2.Thinning.B1.N),
      (multiTapeMean β y E hpos m).run (fun τ =>
        max A156.Frozen.strike
          (A156.Frozen.ratio *
            ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
              stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
        3 * A156.Frozen.strike ∧
      (multiTapeMean β y E hpos m).run (fun τ =>
        stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ) ^ 2) ≤
        min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) *
          (5 * A156.Frozen.raw muStrong315 A156.Frozen.gs A156.Frozen.Y1)) :=
 ⟨fun y E nd hS hpos _ hm =>
    ⟨multiTapeMean_paidMax_strong_b1 β y E nd hS hpos hm hClip hC4,
     (multiTapeMean_rawTrueSq_strong_of_clip_beta16 β y E nd hS hpos hm hClip hC4).1⟩,
  fun y E nd hS hpos _ hm =>
    ⟨multiTapeMean_paidMax_weak_le_three_strike β y E nd hS hpos hm hClip hC4,
     (multiTapeMean_rawTrueSq_weak_of_clip_601_beta16 β y E nd hS hpos hm hClip hC4).2.1⟩⟩
-- Small-q refinement adapted from 1e285dc6.
theorem multiTapeMean_paidMax_small_of_clip_601
  (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hS : A156.G2.Thinning.B1.Y2 ≤ Tail.retained E)
  (hpos : 0 < Tail.retained E)
  {m : Nat} (hm : m ≤ 30)
  (hClip : DirectClipInputsAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.loss)
  (hExtra : ExtraBoundAtFullN β A156.G2.Thinning.B1.Y2 A156.Frozen.gw) :
  (multiTapeMean β y E hpos m).run (fun τ =>
   max A156.Frozen.strike
    (A156.Frozen.ratio *
     ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      stepGlobalScore E (fun i=>localTrue (law β y E[i])) (toList τ)))) ≤
  A156.Frozen.strike + 1 / 1000:=by
 have hsum_eq : sumFinNat E.length (slotW E)=Tail.retained E :=
  A156.G2.Lift.sumFinNat_slotW_eq_retained E
 have hS' : A156.G2.Thinning.B1.Y2 ≤ sumFinNat E.length (slotW E):=hsum_eq.symm ▸ hS
 have hmN : m ≤ A156.G2.Thinning.B1.N:=Nat.le_trans hm (by unfold A156.G2.Thinning.B1.N; decide)
 let f : Fin E.length→ Nat→ Rat:=fun i q=>success (law β y E[i]) q
 have hthin := (b1_globalMean_thin_mono (slotW E) hmN (slotW_le_Wmax E) hS' f
  (fun i=>success_zero (law β y E[i])) (fun i=>success_rising (law β y E[i]))).2.1
 have h16 : (betaMonoLinear : Rat)=16:=rfl
 rw [h16] at hthin
 have hcoef_le : (16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat) ≤
   (16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat):=by
  have hmR : (m : Rat) ≤ (30 : Rat):=Rat.natCast_le_natCast.mpr hm
  have hNpos : (0 : Rat) < (A156.G2.Thinning.B1.N : Rat) :=
   Rat.natCast_pos.mpr (by unfold A156.G2.Thinning.B1.N; decide)
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right
   (Rat.mul_le_mul_of_nonneg_left hmR (by decide +kernel)) (rat_inv_nonneg_of_pos hNpos)
 have hgmN_nn : 0 ≤ globalMean (slotW E) A156.G2.Thinning.B1.N f:=by
  unfold globalMean
  have hRpos : (0 : Rat) < (sumFinNat E.length (slotW E) : Rat):=Rat.natCast_pos.mpr (hsum_eq ▸ hpos)
  refine sumFinQ_nonneg (fun i => ?_)
  have hpow : (0 : Rat) < (sumFinNat E.length (slotW E) : Rat) ^ A156.G2.Thinning.B1.N :=
   rat_pow_pos hRpos _
  simp only [Rat.div_def]
  refine Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hRpos))
   (Rat.mul_nonneg ?_ (rat_inv_nonneg_of_pos hpow))
  have hME_nn : ∀ (n : Nat) (Φ : (Fin E.length→ Nat)→ Rat),
    (∀ c,0 ≤ Φ c)→ 0 ≤ MultiExpQ (slotW E) n Φ:=by
   intro n
   induction n with
   | zero=>intro Φ hΦ; exact hΦ _
   | succ n ih=>
    intro Φ hΦ; rw [MultiExpQ]
    exact sumFinQ_nonneg (fun p=>Rat.mul_nonneg Rat.natCast_nonneg (ih _ (fun c=>hΦ _)))
  exact hME_nn _ _ (fun c => by
   change 0 ≤ success (law β y E[i]) (c i)
   rw [success_eq_listMean,← (listMean (law β y E[i]) (c i)).const 0]
   exact (listMean (law β y E[i]) (c i)).mono (fun L=>localTrue_nonneg _ L))
 have hmin_le : min 1 ((16 : Rat) * (m : Rat) / (A156.G2.Thinning.B1.N : Rat)) ≤
   (16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat) :=
  Rat.le_trans (rat_min_le_right_ft _ _) hcoef_le
 have hgm_le : globalMean (slotW E) m f ≤
   ((16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat)) *
    globalMean (slotW E) A156.G2.Thinning.B1.N f :=
  Rat.le_trans hthin (Rat.mul_le_mul_of_nonneg_right hmin_le hgmN_nn)
 have hRpos : (0 : Rat) < (Tail.retained E : Rat):=Rat.natCast_pos.mpr hpos
 have hRne : (Tail.retained E : Rat) ≠ 0:=Rat.ne_of_gt hRpos
 have hY0pos : (0 : Rat) < (A156.C4.Y0 : Rat):=by unfold A156.C4.Y0; decide +kernel
 have hznn : 0 ≤ A156.Frozen.z:=by decide +kernel
 have hscale_eq : ∀ (k : Nat),
   sumFinQ E.length (fun i =>
    a150Weight E[i] * (MultiExpQ (slotW E) k (fun c=>f i (c i)) / (Tail.retained E : Rat) ^ k)) =
   (A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) * globalMean (slotW E) k f:=by
  intro k
  unfold globalMean
  rw [hsum_eq,← sumFinQ_smul]
  apply sumFinQ_congr
  intro i
  unfold a150Weight slotW
  have h1 : (Tail.retained E : Rat) * (Tail.retained E : Rat)⁻¹ = 1:=Rat.mul_inv_cancel _ hRne
  simp only [Rat.div_def]
  grind
 have hfull : sumFinQ E.length (fun i =>
   a150Weight E[i] * (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>f i (c i)) /
    (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ muWeak601 + A156.Frozen.gw:=by
  rw [fullN_a150TrueMean_eq_direct_add_extra β y E hpos]
  exact rat_add_le_add ((directMeanBound_weak_601 hClip).direct_le y E nd hS)
   (hExtra.extra_le y E nd hS)
 have hw_nn : 0 ≤ A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat):=by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg hznn (Rat.le_of_lt hRpos)) (rat_inv_nonneg_of_pos hY0pos)
 have hTrue_m : sumFinQ E.length (fun i =>
   a150Weight E[i] * (MultiExpQ (slotW E) m (fun c=>f i (c i)) / (Tail.retained E : Rat) ^ m)) ≤
   ((16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat)) * (muWeak601 + A156.Frozen.gw):=by
  rw [hscale_eq m]
  have h1 := Rat.mul_le_mul_of_nonneg_left hgm_le hw_nn
  have h2 : (A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
      (((16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat)) *
       globalMean (slotW E) A156.G2.Thinning.B1.N f) =
    ((16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat)) *
      ((A156.Frozen.z * (Tail.retained E : Rat) / (A156.C4.Y0 : Rat)) *
       globalMean (slotW E) A156.G2.Thinning.B1.N f):=by grind
  rw [h2,← hscale_eq A156.G2.Thinning.B1.N] at h1
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left hfull (by unfold A156.G2.Thinning.B1.N; decide +kernel))
 refine Rat.le_trans (multiTapeMean_paidMax_weak_at β y E hpos (Nat.le_refl m) hTrue_m) ?_
 have hnum : A156.Frozen.ratio *
   (((16 : Rat) * (30 : Rat) / (A156.G2.Thinning.B1.N : Rat)) * (muWeak601 + A156.Frozen.gw)) ≤ 1 / 1000:=by
  unfold A156.G2.Thinning.B1.N muWeak601
  decide +kernel
 exact rat_add_le_add Rat.le_refl hnum
end A156.G2.FixedTape
end
end

