-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RootMissFormula
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
section
noncomputable section
namespace A156.ShellBound
open A156.Partition A156.Prices A156.Three A156.Calendar A156.Cone A156.C4
open A156.Accepted A156.Sampling A156.Tail A156.U16Q17
open A156.Episodes A156.Episodes.DirectRoot A156.Episodes.Fast
open A156.RootProj
open scoped Classical
def updateAt {A : Type} {m : Nat} (v : Fin m→ A) (k : Fin m) (y : A) : Fin m→ A :=
  fun j=>if j=k then y else v j
theorem updateAt_self {A : Type} {m : Nat} (v : Fin m→ A) (k : Fin m) (y : A) :
    updateAt v k y k=y:=by
  simp [updateAt]
theorem updateAt_ne {A : Type} {m : Nat} (v : Fin m→ A) {k j : Fin m} (h : j ≠ k) (y : A) :
    updateAt v k y j=v j:=by
  simp [updateAt,h]
theorem updateAt_cases_zero {A : Type} {m : Nat} (x y : A) (xs : Fin m→ A) :
    updateAt (Fin.cases x xs) (0 : Fin (m + 1)) y=Fin.cases y xs:=by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [updateAt]
  · intro j'
    have hne : j'.succ ≠ (0 : Fin (m + 1)):=Fin.succ_ne_zero j'
    simp [updateAt,hne]
theorem updateAt_cases_succ {A : Type} {m : Nat} (x y : A) (xs : Fin m→ A) (k : Fin m) :
    updateAt (Fin.cases x xs) k.succ y=Fin.cases x (updateAt xs k y):=by
  funext j
  refine Fin.cases ?_ ?_ j
  · have hne : (0 : Fin (m + 1)) ≠ k.succ:=(Fin.succ_ne_zero k).symm
    simp [updateAt,hne]
  · intro j'
    by_cases h : j' = k
    · subst h; simp [updateAt]
    · have hne : j'.succ ≠ k.succ:=fun heq=>h (Fin.succ_inj.mp heq)
      simp [updateAt,h,hne]
theorem iid_resample_at {A : Type} (μ : Mean A)
    (hswap : ∀ f : A→ A→ Rat,μ.run (fun x => μ.run (fun y=>f x y)) = μ.run (fun y => μ.run (fun x=>f x y))) :
    ∀ (m : Nat) (k : Fin m) (f : (Fin m→ A)→ Rat),
      (μ.iid m).run f=(μ.iid m).run (fun v => μ.run (fun y=>f (updateAt v k y)))
  | 0,k,_=>Fin.elim0 k
  | m + 1,k,f=>by
    refine Fin.cases ?_ ?_ k
    · simp only [Mean.iid,Mean.bind,Mean.point]
      have hconst : ∀ x : A,
          (μ.iid m).run (fun xs => μ.run (fun y=>f (updateAt (Fin.cases x xs) 0 y))) =
          (μ.iid m).run (fun xs => μ.run (fun y=>f (Fin.cases y xs))):=by
        intro x
        apply (μ.iid m).cong
        intro xs
        apply μ.cong
        intro y
        rw [updateAt_cases_zero]
      rw [μ.cong hconst,μ.const]
      exact iid_swap_left μ μ hswap m (fun x xs=>f (Fin.cases x xs))
    · intro k'
      simp only [Mean.iid,Mean.bind,Mean.point]
      apply μ.cong
      intro x
      rw [iid_resample_at μ hswap m k' (fun xs => f (Fin.cases x xs))]
      apply (μ.iid m).cong
      intro xs
      apply μ.cong
      intro y
      rw [updateAt_cases_succ]
theorem roots_swap (f : Fin 9306→ Fin 9306→ Rat) :
  roots.run (fun x=>roots.run (fun y=>f x y)) =
   roots.run (fun y=>roots.run (fun x=>f x y)):=by
 unfold roots
 exact uniform_swap (by decide) (by decide) f
theorem row17_charge_eq (q : Nat) (a : Profile q) (g : Palette q) :
  DirectRoot.charge Row17.books a g=DirectRoot.charge A156.Close.books a g:=rfl
theorem fin2_cases_01 (c : Fin 2) : c=0∨c=1:=by
 have h : ∀ x : Fin 2,x=0∨x=1:=by decide
 exact h c
theorem oppositeColor_zero : oppositeColor 0=1:=by decide
theorem oppositeColor_one : oppositeColor 1=0:=by decide
theorem oppositeColor_invol (c : Fin 2) : oppositeColor (oppositeColor c)=c:=by
 have h : ∀ x : Fin 2,oppositeColor (oppositeColor x)=x:=by decide
 exact h c
def flipAt {q : Nat} (g : Palette q) (i : Fin q) : Palette q :=
  updateAt g i.succ (oppositeColor (g i.succ))
theorem charge_eq_zero_of_lt9 {q : Nat} (β : Books) (a : Profile q) (g : Palette q)
    (hlt : ∀ j : Fin q,(a j).val < 9) :
    DirectRoot.charge β a g=0:=by
  unfold DirectRoot.charge Mean.prob
  have h0 : ∀ r : GroupRoot (q + 1),ind (DirectRoot.good β a g r)=0:=by
    intro r
    have hnot : ¬ DirectRoot.good β a g r:=by
      intro hgood
      have h5:=hgood 5 (by decide)
      rcases h5 with ⟨j,hj⟩ | ⟨j,hj,_⟩
      · have:=hlt j; omega
      · have:=hlt j; omega
    unfold ind
    rw [if_neg hnot]
  rw [(roots.iid (q + 1)).cong h0,(roots.iid (q + 1)).const]
theorem charge_flip_eq_of_ignored {q : Nat} (β : Books) (a : Profile q) (g : Palette q)
    (i : Fin q) (hign : (a i).val < 4∨(a i).val=9∨(a i).val=10) :
    DirectRoot.charge β a g=DirectRoot.charge β a (flipAt g i):=by
  unfold DirectRoot.charge Mean.prob
  apply (roots.iid (q + 1)).cong
  intro r
  have hiff : DirectRoot.good β a g r ↔ DirectRoot.good β a (flipAt g i) r:=by
    unfold DirectRoot.good
    apply forall_congr'
    intro d
    apply imp_congr_right
    intro _
    apply or_congr Iff.rfl
    apply exists_congr
    intro j
    apply and_congr_right
    intro hlt
    have h0 : flipAt g i 0=g 0:=updateAt_ne g (Fin.succ_ne_zero i).symm _
    by_cases hji : j=i
    · subst hji
      rcases hign with h4 | h9 | h10
      · omega
      · rw [h0]; simp only [fixedColor,h9]; exact Iff.rfl
      · rw [h0]; simp only [fixedColor,h10]; exact Iff.rfl
    · have hne : j.succ ≠ i.succ:=fun h=>hji (Fin.succ_inj.mp h)
      have hj : flipAt g i j.succ=g j.succ:=updateAt_ne g hne _
      rw [h0,hj]
  exact congrArg ind (propext hiff)
private theorem natAbs_int_sub_bound {a b bound : Nat}
    (h : Int.natAbs ((a : Int) - (b : Int)) ≤ bound) :
    (a : Rat) - (b : Rat) ≤ (bound : Rat)∧(b : Rat) - (a : Rat) ≤ (bound : Rat):=by
  have hint : (a : Int) - (b : Int) ≤ (bound : Int)∧(b : Int) - (a : Int) ≤ (bound : Int):=by
    omega
  constructor
  · have h1:=Rat.intCast_le_intCast.mpr hint.1
    rw [Rat.intCast_sub] at h1
    exact h1
  · have h2:=Rat.intCast_le_intCast.mpr hint.2
    rw [Rat.intCast_sub] at h2
    exact h2
private theorem roots_prob_countGeBooks (c : Fin 2) (d : Nat) (u : Nat→ Nat) :
  roots.prob (fun y => ∀ k,k < d→ u k ≤ A156.Close.books.roots c y k) =
   (countGeBooks c d u : Rat) / ((9306 : Nat) : Rat):=by
 unfold roots
 rw [uniform_prob_eq_count (by decide),countGeBooks_eq_forall]
 congr 1
 congr 1
 congr 1
 apply List.filter_congr
 intro r _
 by_cases h : ∀ k,k < d→ u k ≤ A156.Close.books.roots c r k <;> simp [h]
theorem charge_flip_le {q : Nat} (a : Profile q) (g : Palette q) (i : Fin q)
    (h4 : 4 ≤ (a i).val) (h9 : (a i).val < 9) :
    DirectRoot.charge A156.Close.books a g -
      DirectRoot.charge A156.Close.books a (flipAt g i) ≤
      (guardBound ((a i).val - 4) : Rat) / ((9306 : Nat) : Rat):=by
  let d : Fin 5:=⟨(a i).val - 4,by omega⟩
  have hda : (a i).val=4 + d.val:=by dsimp [d]; omega
  unfold DirectRoot.charge Mean.prob
  rw [iid_resample_at roots roots_swap (q + 1) i.succ (fun r=>ind (DirectRoot.good A156.Close.books a g r)),
      iid_resample_at roots roots_swap (q + 1) i.succ (fun r=>ind (DirectRoot.good A156.Close.books a (flipAt g i) r)),
      ← mean_run_sub]
  apply Mean.upper
  intro r
  let otherHit (k : Nat) : Prop :=
    (∃ j : Fin q,(a j).val=4 + k) ∨
    (∃ j : Fin q,j ≠ i∧4 + k < (a j).val ∧
      A156.Close.books.roots (g 0) (r 0) k ≤
        A156.Close.books.roots (fixedColor (a j) (g 0) (g j.succ)) (r j.succ) k)
  let E_hi : Prop := ∀ k,d.val < k→ k < 6→ otherHit k
  let u (k : Nat) : Nat:=if otherHit k then 0 else A156.Close.books.roots (g 0) (r 0) k
  have hgood_iff : ∀ (c : Fin 2) (g' : Palette q),
      g' 0 = g 0 → (∀ j : Fin q, j ≠ i → g' j.succ = g j.succ) → g' i.succ = c →
      ∀ y : Fin 9306,
        DirectRoot.good A156.Close.books a g' (updateAt r i.succ y) ↔
        (E_hi ∧ ∀ k,k < d.val→ u k ≤ A156.Close.books.roots c y k):=by
    intro c g' hg0 hgj hgi y
    have hr0 : updateAt r i.succ y 0=r 0:=updateAt_ne r (Fin.succ_ne_zero i).symm y
    have hri : updateAt r i.succ y i.succ=y:=updateAt_self r i.succ y
    have hfc_i : fixedColor (a i) (g' 0) (g' i.succ) = c := by
      unfold fixedColor
      rw [if_neg (by omega),if_neg (by omega),hgi]
    have hfc_j : ∀ j : Fin q,j ≠ i→
        fixedColor (a j) (g' 0) (g' j.succ) = fixedColor (a j) (g 0) (g j.succ) := by
      intro j hne; rw [hg0,hgj j hne]
    constructor
    · intro hgood
      refine ⟨?_,?_⟩
      · intro k hdk hk6
        rcases hgood k hk6 with ⟨j,hj⟩ | ⟨j,hlt,hle⟩
        · exact Or.inl ⟨j,hj⟩
        · by_cases hji : j=i
          · subst hji; omega
          · have hne : j.succ ≠ i.succ:=fun h=>hji (Fin.succ_inj.mp h)
            rw [hr0,updateAt_ne r hne y,hfc_j j hji,hg0] at hle
            exact Or.inr ⟨j,hji,hlt,hle⟩
      · intro k hkd
        dsimp only [u]
        by_cases ho : otherHit k
        · rw [if_pos ho]; exact Nat.zero_le _
        · rw [if_neg ho]
          rcases hgood k (by omega) with ⟨j,hj⟩ | ⟨j,hlt,hle⟩
          · exact False.elim (ho (Or.inl ⟨j,hj⟩))
          · by_cases hji : j=i
            · subst hji
              rw [hr0,hri,hfc_i,hg0] at hle
              exact hle
            · have hne : j.succ ≠ i.succ:=fun h=>hji (Fin.succ_inj.mp h)
              rw [hr0,updateAt_ne r hne y,hfc_j j hji,hg0] at hle
              exact False.elim (ho (Or.inr ⟨j,hji,hlt,hle⟩))
    · rintro ⟨hhi,hlo⟩ k hk6
      by_cases hkd : k < d.val
      · by_cases ho : otherHit k
        · rcases ho with ⟨j,hj⟩ | ⟨j,hji,hlt,hle⟩
          · exact Or.inl ⟨j,hj⟩
          · have hne : j.succ ≠ i.succ:=fun h=>hji (Fin.succ_inj.mp h)
            refine Or.inr ⟨j,hlt,?_⟩
            rw [hr0,updateAt_ne r hne y,hfc_j j hji,hg0]
            exact hle
        · have hle:=hlo k hkd
          dsimp only [u] at hle
          rw [if_neg ho] at hle
          refine Or.inr ⟨i,by omega,?_⟩
          rw [hr0,hri,hfc_i,hg0]
          exact hle
      · by_cases hke : k=d.val
        · exact Or.inl ⟨i,by omega⟩
        · rcases hhi k (by omega) hk6 with ⟨j, hj⟩ | ⟨j, hji, hlt, hle⟩
          · exact Or.inl ⟨j,hj⟩
          · have hne : j.succ ≠ i.succ:=fun h=>hji (Fin.succ_inj.mp h)
            refine Or.inr ⟨j,hlt,?_⟩
            rw [hr0,updateAt_ne r hne y,hfc_j j hji,hg0]
            exact hle
  have hfg0 : flipAt g i 0=g 0:=updateAt_ne g (Fin.succ_ne_zero i).symm _
  have hfgj : ∀ j : Fin q,j ≠ i→ flipAt g i j.succ=g j.succ:=by
    intro j hne; exact updateAt_ne g (fun h=>hne (Fin.succ_inj.mp h)) _
  have hfgi : flipAt g i i.succ=oppositeColor (g i.succ):=updateAt_self g i.succ _
  by_cases hE : E_hi
  · have h1 : roots.run (fun y=>ind (DirectRoot.good A156.Close.books a g (updateAt r i.succ y))) =
        (countGeBooks (g i.succ) d.val u : Rat) / ((9306 : Nat) : Rat):=by
      have hc:=roots.cong (fun y=>congrArg ind (propext ((hgood_iff (g i.succ) g rfl (fun _ _=>rfl) rfl y).trans (and_iff_right hE))))
      exact hc.trans (roots_prob_countGeBooks (g i.succ) d.val u)
    have h2 : roots.run (fun y=>ind (DirectRoot.good A156.Close.books a (flipAt g i) (updateAt r i.succ y))) =
        (countGeBooks (oppositeColor (g i.succ)) d.val u : Rat) / ((9306 : Nat) : Rat):=by
      have hc:=roots.cong (fun y=>congrArg ind (propext ((hgood_iff (oppositeColor (g i.succ)) (flipAt g i) hfg0 hfgj hfgi y).trans (and_iff_right hE))))
      exact hc.trans (roots_prob_countGeBooks (oppositeColor (g i.succ)) d.val u)
    rw [h1,h2]
    have hgb:=natAbs_int_sub_bound (guard_bound_ge d u)
    have hdiff : (countGeBooks (g i.succ) d.val u : Rat) -
        (countGeBooks (oppositeColor (g i.succ)) d.val u : Rat) ≤ (guardBound d.val : Rat):=by
      rcases fin2_cases_01 (g i.succ) with h | h
      · rw [h,oppositeColor_zero]; exact hgb.1
      · rw [h,oppositeColor_one]; exact hgb.2
    have hinv : (0 : Rat) ≤ ((9306 : Nat) : Rat)⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by decide)))
    have hmul:=Rat.mul_le_mul_of_nonneg_right hdiff hinv
    rw [Rat.div_def,Rat.div_def,Rat.div_def]
    grind
  · have h1 : roots.run (fun y=>ind (DirectRoot.good A156.Close.books a g (updateAt r i.succ y)))=0:=by
      have h0 : ∀ y,ind (DirectRoot.good A156.Close.books a g (updateAt r i.succ y))=0:=by
        intro y; unfold ind
        rw [if_neg (fun hg=>hE ((hgood_iff (g i.succ) g rfl (fun _ _=>rfl) rfl y).mp hg).1)]
      rw [roots.cong h0,roots.const]
    have h2 : roots.run (fun y=>ind (DirectRoot.good A156.Close.books a (flipAt g i) (updateAt r i.succ y)))=0:=by
      have h0 : ∀ y,ind (DirectRoot.good A156.Close.books a (flipAt g i) (updateAt r i.succ y))=0:=by
        intro y; unfold ind
        rw [if_neg (fun hg=>hE ((hgood_iff (oppositeColor (g i.succ)) (flipAt g i) hfg0 hfgj hfgi y).mp hg).1)]
      rw [roots.cong h0,roots.const]
    rw [h1,h2]
    have hsub : (0 : Rat) - 0=0:=by decide +kernel
    rw [hsub,Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by decide))))
def unifTail : (q : Nat)→ (Fin q→ Option (Fin 2))→ Mean (Fin q→ Fin 2)
 | 0,_=>Mean.point Fin.elim0
 | q + 1,fix =>
   (match fix 0 with | some c => Mean.point c | none => uniform2).bind fun c =>
     (unifTail q (fun i=>fix i.succ)).bind fun cs=>Mean.point (Fin.cases c cs)
def unifPalette (q : Nat) (g0 : Fin 2) (fix : Fin q→ Option (Fin 2)) : Mean (Palette q) :=
 (unifTail q fix).bind fun cs=>Mean.point (Fin.cases g0 cs)
def matchesFix {q : Nat} (fix : Fin q→ Option (Fin 2)) (cs : Fin q→ Fin 2) : Prop :=
  ∀ i c,fix i=some c→ cs i=c
theorem uniform2_run_eq (f : Fin 2→ Rat) :
  uniform2.run f=(1 : Rat) / 2 * (f 0 + f 1):=by
 change ((2 : Nat) : Rat)⁻¹ * ratSum ((List.finRange 2).map f)=_
 have hfr : List.finRange 2=[0,1]:=by decide
 rw [hfr]
 simp only [List.map_cons,List.map_nil,ratSum,Rat.add_zero]
 rw [Rat.div_def,Rat.one_mul]
 rfl
theorem max_le_unifTail_add_half_sum :
   ∀ (q : Nat) (fix : Fin q→ Option (Fin 2)) (f : (Fin q→ Fin 2)→ Rat) (Δ : Fin q→ Rat),
     (∀ cs i,matchesFix fix cs→ fix i=none→
       f cs - f (updateAt cs i (oppositeColor (cs i))) ≤ Δ i)→
     ∀ cs,matchesFix fix cs→
       f cs ≤ (unifTail q fix).run f +
         (1 : Rat) / 2 * ratSum ((List.finRange q).map fun i=>if (fix i).isNone then Δ i else 0)
 | 0,_,f,_,_,cs,_=>by
   have hcs : cs=Fin.elim0:=funext fun i=>Fin.elim0 i
   subst hcs
   simp only [unifTail,Mean.point,List.finRange_zero,List.map_nil,ratSum,Rat.mul_zero,Rat.add_zero]
   exact Rat.le_refl
 | q + 1,fix,f,Δ,hflip,cs,hmatch=>by
   let fix' : Fin q → Option (Fin 2) := fun i => fix i.succ
   let cs' : Fin q → Fin 2 := fun i => cs i.succ
   have hcs_eq : cs = Fin.cases (cs 0) cs' := by
     funext j
     refine Fin.cases ?_ ?_ j
     · rfl
     · intro j'; rfl
   have hmatch' : matchesFix fix' cs' := fun i c h => hmatch i.succ c h
   have htail_sum :
       ratSum ((List.finRange (q + 1)).map fun i=>if (fix i).isNone then Δ i else 0) =
       (if (fix 0).isNone then Δ 0 else 0) +
       ratSum ((List.finRange q).map fun i => if (fix' i).isNone then Δ i.succ else 0) := by
     rw [List.finRange_succ,List.map_cons,ratSum,List.map_map]
     rfl
   cases hf0 : fix 0 with
   | some c0 =>
     have hc0 : cs 0=c0:=hmatch 0 c0 hf0
     have hflip' : ∀ (ds : Fin q → Fin 2) (i : Fin q), matchesFix fix' ds → fix' i = none →
         f (Fin.cases c0 ds) - f (Fin.cases c0 (updateAt ds i (oppositeColor (ds i)))) ≤ Δ i.succ:=by
       intro ds i hm hi
       have hm0 : matchesFix fix (Fin.cases c0 ds):=by
         intro j c
         refine Fin.cases ?_ ?_ j
         · intro h0; rw [hf0] at h0; exact Option.some.inj h0
         · intro j' hj'; exact hm j' c hj'
       have hstep:=hflip (Fin.cases c0 ds) i.succ hm0 hi
       simp only [updateAt_cases_succ,Fin.cases_succ] at hstep
       exact hstep
     have ih := max_le_unifTail_add_half_sum q fix' (fun ds => f (Fin.cases c0 ds)) (fun i => Δ i.succ) hflip' cs' hmatch'
     rw [htail_sum,hf0]
     simp only [Option.isNone,Bool.false_eq_true,↓reduceIte,Rat.zero_add]
     have hrun : (unifTail (q + 1) fix).run f=(unifTail q fix').run (fun ds=>f (Fin.cases c0 ds)):=by
       simp only [unifTail,hf0,Mean.bind,Mean.point,fix']
     rw [hrun,hcs_eq,hc0]
     exact ih
   | none =>
     let avg (ds : Fin q → Fin 2) : Rat :=
       (1 : Rat) / 2 * (f (Fin.cases 0 ds) + f (Fin.cases 1 ds))
     have havg_flip : ∀ (ds : Fin q → Fin 2) (i : Fin q), matchesFix fix' ds → fix' i = none →
         avg ds - avg (updateAt ds i (oppositeColor (ds i))) ≤ Δ i.succ:=by
       intro ds i hm hi
       have hm_b : ∀ b : Fin 2,matchesFix fix (Fin.cases b ds):=by
         intro b j c
         refine Fin.cases ?_ ?_ j
         · intro h0; rw [hf0] at h0; contradiction
         · intro j' hj'; exact hm j' c hj'
       have h0:=hflip (Fin.cases 0 ds) i.succ (hm_b 0) hi
       have h1:=hflip (Fin.cases 1 ds) i.succ (hm_b 1) hi
       simp only [updateAt_cases_succ] at h0 h1
       dsimp only [avg]
       have hhalf : (0 : Rat) ≤ (1 : Rat) / 2:=by decide +kernel
       have hsum : (f (Fin.cases 0 ds) - f (Fin.cases 0 (updateAt ds i (oppositeColor (ds i))))) +
           (f (Fin.cases 1 ds) - f (Fin.cases 1 (updateAt ds i (oppositeColor (ds i))))) ≤
           Δ i.succ + Δ i.succ:=by grind
       have hmul:=Rat.mul_le_mul_of_nonneg_left hsum hhalf
       grind
     have ih := max_le_unifTail_add_half_sum q fix' avg (fun i => Δ i.succ) havg_flip cs' hmatch'
     have htop : f cs ≤ avg cs' + (1 : Rat) / 2 * Δ 0 := by
       have hstep:=hflip cs 0 hmatch hf0
       have hflip0 : updateAt cs 0 (oppositeColor (cs 0)) = Fin.cases (oppositeColor (cs 0)) cs' := by
         rw [hcs_eq,updateAt_cases_zero]
       rw [hflip0] at hstep
       dsimp only [avg]
       rcases fin2_cases_01 (cs 0) with h0 | h1
       · rw [hcs_eq,h0] at hstep ⊢
         simp only [Fin.cases_zero,oppositeColor_zero] at hstep
         grind
       · rw [hcs_eq,h1] at hstep ⊢
         simp only [Fin.cases_zero,oppositeColor_one] at hstep
         grind
     have hrun : (unifTail (q + 1) fix).run f=(unifTail q fix').run avg:=by
       have h1 : (unifTail (q + 1) fix).run f =
           uniform2.run (fun b=>(unifTail q fix').run (fun ds=>f (Fin.cases b ds))):=by
         simp only [unifTail,hf0,Mean.bind,Mean.point,fix']
       rw [h1,uniform2_run_eq,← (unifTail q fix').add,← mean_run_scale_left]
     rw [hrun,htail_sum,hf0]
     simp only [Option.isNone,↓reduceIte]
     grind
def labelDisc (l : Label) : Rat :=
 if 4 ≤ l.val∧l.val < 9 then (guardBound (l.val - 4) : Rat) / ((9306 : Nat) : Rat) else 0
theorem labelDisc_nonneg (l : Label) : 0 ≤ labelDisc l:=by
 unfold labelDisc
 split
 · rw [Rat.div_def]
   exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by decide))))
 · exact Rat.le_refl
def goodList (β : Books) (g0 : Fin 2) (x : Fin 9306) (specs : List (Label × Fin 2))
  (ys : Fin specs.length→ Fin 9306) : Prop :=
 ∀ d,d < 6→
  (∃ i : Fin specs.length,(specs.get i).1.val=4 + d) ∨
  ∃ i : Fin specs.length,4 + d < (specs.get i).1.val ∧
   β.roots g0 x d ≤ β.roots (fixedColor (specs.get i).1 g0 (specs.get i).2) (ys i) d
def listCharge (β : Books) (g0 : Fin 2) (specs : List (Label × Fin 2)) : Rat :=
 roots.run fun x=>(roots.iid specs.length).prob (goodList β g0 x specs)
theorem charge_eq_listCharge {q : Nat} (β : Books) (a : Profile q) (g : Palette q) :
    DirectRoot.charge β a g=listCharge β (g 0) ((List.finRange q).map fun i=>(a i,g i.succ)):=by
  unfold DirectRoot.charge listCharge Mean.prob
  simp only [Mean.iid,Mean.bind,Mean.point]
  apply roots.cong
  intro x
  let specs:=(List.finRange q).map fun i=>(a i,g i.succ)
  have hlen : q=specs.length:=by simp [specs]
  rw [iid_cast roots hlen]
  apply (roots.iid specs.length).cong
  intro ys
  have hiff : DirectRoot.good β a g (Fin.cases x (fun i=>ys (Fin.cast hlen i))) ↔
      goodList β (g 0) x specs ys:=by
    unfold DirectRoot.good goodList
    apply forall_congr'
    intro d
    apply imp_congr_right
    intro _
    have hget : ∀ i : Fin specs.length,specs.get i=(a (Fin.cast hlen.symm i),g (Fin.cast hlen.symm i).succ):=by
      intro i
      simp [specs,List.get_eq_getElem]
      constructor <;> rfl
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,hlt,hle⟩)
      · refine Or.inl ⟨Fin.cast hlen i,?_⟩
        rw [hget]; simpa using hi
      · refine Or.inr ⟨Fin.cast hlen i,?_,?_⟩
        · rw [hget]; simpa using hlt
        · rw [hget]; simpa using hle
    · rintro (⟨i,hi⟩ | ⟨i,hlt,hle⟩)
      · refine Or.inl ⟨Fin.cast hlen.symm i,?_⟩
        rw [hget] at hi; exact hi
      · refine Or.inr ⟨Fin.cast hlen.symm i,?_,?_⟩
        · rw [hget] at hlt; exact hlt
        · rw [hget] at hle; simpa using hle
  exact congrArg ind (propext hiff)
theorem listCharge_nonneg (β : Books) (g0 : Fin 2) (specs : List (Label × Fin 2)) :
  0 ≤ listCharge β g0 specs:=by
 unfold listCharge
 have h0 : ∀ x,(0 : Rat) ≤ (roots.iid specs.length).prob (goodList β g0 x specs):=fun _=>Mean.nonneg ..
 have hconst:=roots.const 0
 rw [← hconst]
 exact roots.mono h0
theorem listCharge_le_one (β : Books) (g0 : Fin 2) (specs : List (Label × Fin 2)) :
  listCharge β g0 specs ≤ 1:=by
 unfold listCharge Mean.prob
 apply Mean.upper; intro x
 apply Mean.upper; intro ys
 unfold ind; split <;> decide +kernel
theorem listCharge_cons_lt4 (β : Books) (g0 : Fin 2) (s : Label × Fin 2) (specs : List (Label × Fin 2))
   (hlt : s.1.val < 4) :
   listCharge β g0 (s :: specs)=listCharge β g0 specs:=by
 unfold listCharge Mean.prob
 apply roots.cong
 intro x
 simp only [List.length_cons,Mean.iid,Mean.bind,Mean.point]
 have hconst : ∀ y : Fin 9306,
     (roots.iid specs.length).run (fun ys=>ind (goodList β g0 x (s :: specs) (Fin.cases y ys))) =
     (roots.iid specs.length).run (fun ys=>ind (goodList β g0 x specs ys)):=by
   intro y
   apply (roots.iid specs.length).cong
   intro ys
   have hiff : goodList β g0 x (s :: specs) (Fin.cases y ys) ↔ goodList β g0 x specs ys:=by
     unfold goodList
     apply forall_congr'
     intro d
     apply imp_congr_right
     intro _
     constructor
     · rintro (⟨i,hi⟩ | ⟨i,hlt',hle⟩)
       · refine Fin.cases ?_ ?_ i hi
         · intro h0; change s.1.val=4 + d at h0; omega
         · intro i' hi'; exact Or.inl ⟨i', hi'⟩
       · refine Fin.cases ?_ ?_ i hlt' hle
         · intro h0 _; change 4 + d < s.1.val at h0; omega
         · intro i' hlt'' hle''; exact Or.inr ⟨i', hlt'', hle''⟩
     · rintro (⟨i,hi⟩ | ⟨i,hlt',hle⟩)
       · exact Or.inl ⟨i.succ,hi⟩
       · exact Or.inr ⟨i.succ,hlt',hle⟩
   exact congrArg ind (propext hiff)
 rw [roots.cong hconst,roots.const]
theorem listCharge_cons_ge (β : Books) (g0 : Fin 2) (s : Label × Fin 2) (specs : List (Label × Fin 2)) :
   listCharge β g0 specs ≤ listCharge β g0 (s :: specs):=by
 unfold listCharge Mean.prob
 apply roots.mono
 intro x
 simp only [List.length_cons,Mean.iid,Mean.bind,Mean.point]
 have hconst:=roots.const ((roots.iid specs.length).run fun ys=>ind (goodList β g0 x specs ys))
 rw [← hconst]
 apply roots.mono
 intro y
 apply (roots.iid specs.length).mono
 intro ys
 unfold ind
 split
 · rename_i hgood
   have hgood' : goodList β g0 x (s :: specs) (Fin.cases y ys) := by
     intro d hd
     rcases hgood d hd with ⟨i,hi⟩ | ⟨i,hlt,hle⟩
     · exact Or.inl ⟨i.succ,hi⟩
     · exact Or.inr ⟨i.succ,hlt,hle⟩
   rw [if_pos hgood']; exact Rat.le_refl
 · split <;> decide +kernel
theorem listCharge_perm (β : Books) (g0 : Fin 2) {xs ys : List (Label × Fin 2)}
    (hp : xs.Perm ys) : listCharge β g0 xs=listCharge β g0 ys:=by
  suffices hpt : ∀ x : Fin 9306,
      (roots.iid xs.length).prob (goodList β g0 x xs) =
      (roots.iid ys.length).prob (goodList β g0 x ys) by
    unfold listCharge
    exact roots.cong hpt
  intro x
  let goodSat (sat : Nat → Prop) (zs : List (Label × Fin 2)) (rs : Fin zs.length → Fin 9306) : Prop :=
    ∀ d,d < 6→ sat d ∨
      (∃ i : Fin zs.length,(zs.get i).1.val=4 + d) ∨
      ∃ i : Fin zs.length,4 + d < (zs.get i).1.val ∧
        β.roots g0 x d ≤ β.roots (fixedColor (zs.get i).1 g0 (zs.get i).2) (rs i) d
  have hgen : ∀ {as bs : List (Label × Fin 2)},as.Perm bs→ ∀ sat : Nat→ Prop,
      (roots.iid as.length).prob (goodSat sat as)=(roots.iid bs.length).prob (goodSat sat bs):=by
    intro as bs hperm
    induction hperm with
    | nil=>intro _; rfl
    | cons a _ ih =>
      intro sat
      simp only [List.length_cons,Mean.prob,Mean.iid,Mean.bind,Mean.point]
      apply roots.cong
      intro y
      let sat' (d : Nat) : Prop :=
        sat d∨a.1.val=4 + d∨(4 + d < a.1.val ∧ β.roots g0 x d ≤ β.roots (fixedColor a.1 g0 a.2) y d)
      have hstep : ∀ (zs : List (Label × Fin 2)) (rs : Fin zs.length→ Fin 9306),
          goodSat sat (a :: zs) (Fin.cases y rs) ↔ goodSat sat' zs rs := by
        intro zs rs
        unfold goodSat sat'
        apply forall_congr'; intro d; apply imp_congr_right; intro _
        constructor
        · rintro (hs | ⟨i,hi⟩ | ⟨i,hlt,hle⟩)
          · exact Or.inl (Or.inl hs)
          · refine Fin.cases ?_ ?_ i hi
            · intro h0; exact Or.inl (Or.inr (Or.inl h0))
            · intro i' hi'; exact Or.inr (Or.inl ⟨i', hi'⟩)
          · refine Fin.cases ?_ ?_ i hlt hle
            · intro h0 hle0; exact Or.inl (Or.inr (Or.inr ⟨h0,hle0⟩))
            · intro i' hlt' hle'; exact Or.inr (Or.inr ⟨i', hlt', hle'⟩)
        · rintro ((hs | h0 | ⟨h0,hle0⟩) | ⟨i,hi⟩ | ⟨i,hlt,hle⟩)
          · exact Or.inl hs
          · exact Or.inr (Or.inl ⟨0,h0⟩)
          · exact Or.inr (Or.inr ⟨0,h0,hle0⟩)
          · exact Or.inr (Or.inl ⟨i.succ,hi⟩)
          · exact Or.inr (Or.inr ⟨i.succ,hlt,hle⟩)
      rw [(roots.iid _).cong (fun rs=>congrArg ind (propext (hstep _ rs))),
          (roots.iid _).cong (fun rs=>congrArg ind (propext (hstep _ rs)))]
      exact ih sat'
    | swap b a zs =>
      intro sat
      simp only [List.length_cons,Mean.prob,Mean.iid,Mean.bind,Mean.point]
      rw [roots_swap]
      apply roots.cong; intro y2
      apply roots.cong; intro y1
      apply (roots.iid zs.length).cong; intro rs
      have hiff : goodSat sat (a :: b :: zs) (Fin.cases y1 (Fin.cases y2 rs)) ↔
          goodSat sat (b :: a :: zs) (Fin.cases y2 (Fin.cases y1 rs)):=by
        unfold goodSat
        apply forall_congr'; intro d; apply imp_congr_right; intro _
        have haux : ∀ (u v : Label × Fin 2) (yu yv : Fin 9306),
            (sat d∨(∃ i : Fin (zs.length + 1 + 1),((u :: v :: zs).get i).1.val=4 + d) ∨
              ∃ i : Fin (zs.length + 1 + 1),4 + d < ((u :: v :: zs).get i).1.val ∧
                β.roots g0 x d ≤ β.roots (fixedColor ((u :: v :: zs).get i).1 g0 ((u :: v :: zs).get i).2)
                  (Fin.cases yu (Fin.cases yv rs) i) d)→
            (sat d∨(∃ i : Fin (zs.length + 1 + 1),((v :: u :: zs).get i).1.val=4 + d) ∨
              ∃ i : Fin (zs.length + 1 + 1),4 + d < ((v :: u :: zs).get i).1.val ∧
                β.roots g0 x d ≤ β.roots (fixedColor ((v :: u :: zs).get i).1 g0 ((v :: u :: zs).get i).2)
                  (Fin.cases yv (Fin.cases yu rs) i) d):=by
          intro u v yu yv h
          rcases h with hs | ⟨i,hi⟩ | ⟨i,hlt,hle⟩
          · exact Or.inl hs
          · refine Fin.cases ?_ (fun i1=>Fin.cases ?_ ?_ i1) i hi
            · intro h0; exact Or.inr (Or.inl ⟨(0 : Fin (zs.length + 1)).succ,h0⟩)
            · intro h1; exact Or.inr (Or.inl ⟨0,h1⟩)
            · intro i2 h2; exact Or.inr (Or.inl ⟨i2.succ.succ,h2⟩)
          · refine Fin.cases ?_ (fun i1=>Fin.cases ?_ ?_ i1) i hlt hle
            · intro h0 hle0; exact Or.inr (Or.inr ⟨(0 : Fin (zs.length + 1)).succ,h0,hle0⟩)
            · intro h1 hle1; exact Or.inr (Or.inr ⟨0,h1,hle1⟩)
            · intro i2 h2 hle2; exact Or.inr (Or.inr ⟨i2.succ.succ,h2,hle2⟩)
        exact ⟨haux a b y1 y2,haux b a y2 y1⟩
      exact congrArg ind (propext hiff)
    | trans _ _ ih1 ih2=>intro sat; exact (ih1 sat).trans (ih2 sat)
  have hfalse : ∀ (zs : List (Label × Fin 2)),
      (roots.iid zs.length).prob (goodList β g0 x zs) =
      (roots.iid zs.length).prob (goodSat (fun _=>False) zs):=by
    intro zs
    apply (roots.iid zs.length).cong; intro rs
    have hiff : goodList β g0 x zs rs ↔ goodSat (fun _=>False) zs rs:=by
      unfold goodList goodSat
      apply forall_congr'; intro d; apply imp_congr_right; intro _
      simp
    exact congrArg ind (propext hiff)
  rw [hfalse xs,hfalse ys]
  exact hgen hp (fun _=>False)
def canonicalSpecs (g0 : Fin 2) (n : Nat) {k : Nat} (bs : Fin k→ Fin 63) : List (Label × Fin 2) :=
  List.replicate n (⟨10, by decide⟩, g0) ++
    (List.finRange k).map fun j=>(bucketLabel (bs j),bucketGuard g0 (bs j))
theorem listCharge_canonical (β : Books) (n k : Nat) :
   uniform2.run (fun g0=>(uniform63.iid k).run fun bs =>
     listCharge β g0 (canonicalSpecs g0 n bs)) =
   balancedDirectProb β n k:=by
 unfold balancedDirectProb
 apply uniform2.cong; intro g0
 apply (uniform63.iid k).cong; intro bs
 rw [charge_eq_listCharge]
 have h0 : mkPalette n k g0 bs 0=g0:=rfl
 rw [h0]
 congr 1
 apply List.ext_getElem
 · simp [canonicalSpecs]
 · intro idx h1 h2
   simp only [canonicalSpecs,List.getElem_append,List.getElem_replicate,List.getElem_map,
     List.getElem_finRange,List.length_replicate,mkProfile,mkPalette]
   by_cases hlt : idx < n
   · rw [dif_pos hlt]
     simp [hlt]
   · rw [dif_neg hlt]
     simp [hlt]
end A156.ShellBound
end
end


