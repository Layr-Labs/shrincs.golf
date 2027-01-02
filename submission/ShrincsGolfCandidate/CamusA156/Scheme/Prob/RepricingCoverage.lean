-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
section
namespace A156.Repricing
open A156.Frozen
def strong : Rat:=315/1000
def coarseWeak : Rat:=6/5
def shortFee (mu : Rat) : Rat :=
 1/2^12 + 1/(s*2^240) + (2^173*16/(s*n)) * raw mu gs Y1
def longFee (mu : Rat) : Rat :=
 (1+2^31)/2^70 + 1/2^336 + 2^132 * raw mu gs Y1
def fee (mu : Rat) : Rat :=
 add + factor * (strike + ratio*(price+gs+loss) + hit + max (shortFee mu) (longFee mu))
def comparison (mw' : Rat) : Prop :=
 0 < raw mw' gw Y2 ∧ raw mw' gw Y2 < 5 * raw strong gs Y1 ∧
 ratio*(mw'+gw) < 2*strike
def failPrice : Rat:=1/(32*381615)
end A156.Repricing
end
section
namespace A156.Coverage
open scoped Classical
variable {X Y : Type}
noncomputable def mass (xs : List X) (w : X→ Nat) (E : X→ Prop) : Nat :=
 (xs.map fun x ↦ if E x then w x else 0).sum
variable {xs : List X} {w : X→ Nat} {A B C E : X→ Prop} {n d : Nat}
variable {R : Type}
end A156.Coverage
end
section
namespace A156.G2.Thinning
def sumFinNat : (k : Nat)→ (Fin k→ Nat)→ Nat
 | 0,_=>0
 | k + 1,f=>sumFinNat k (fun i=>f i.castSucc) + f (Fin.last k)
def sumFinQ : (k : Nat)→ (Fin k→ Rat)→ Rat
 | 0,_=>0
 | k + 1,f=>sumFinQ k (fun i=>f i.castSucc) + f (Fin.last k)
theorem sumFinNat_le_self : ∀ {k : Nat} (w : Fin k→ Nat) (p : Fin k),w p ≤ sumFinNat k w
  | 0,_,p=>Fin.elim0 p
  | k + 1,w,p=>by
    rw [sumFinNat]
    by_cases h : p=Fin.last k
    · subst h
      exact Nat.le_add_left _ _
    · have hlt : p.val < k:=by
        have hp:=p.isLt
        have hne : p.val ≠ k:=fun hv=>h (Fin.ext hv)
        omega
      let p' : Fin k := ⟨p.val, hlt⟩
      have hp' : p'.castSucc = p := Fin.ext rfl
      rw [← hp']
      exact Nat.le_trans (sumFinNat_le_self (fun i=>w i.castSucc) p') (Nat.le_add_right _ _)
theorem sumFinNat_pair_le : ∀ {k : Nat} (w : Fin k→ Nat) {p q : Fin k},
    p ≠ q→ w p + w q ≤ sumFinNat k w
  | 0,_,p,_,_=>Fin.elim0 p
  | k + 1,w,p,q,hpq=>by
    rw [sumFinNat]
    by_cases hp : p=Fin.last k
    · subst hp
      have hqlt : q.val < k:=by
        have hql:=q.isLt
        have hne : q.val ≠ k:=fun hv=>hpq (Fin.ext hv.symm)
        omega
      let q' : Fin k := ⟨q.val, hqlt⟩
      have hq' : q'.castSucc = q := Fin.ext rfl
      rw [← hq',Nat.add_comm]
      exact Nat.add_le_add_right (sumFinNat_le_self (fun i=>w i.castSucc) q') _
    · by_cases hq : q=Fin.last k
      · subst hq
        have hplt : p.val < k:=by
          have hpl:=p.isLt
          have hne : p.val ≠ k:=fun hv=>hp (Fin.ext hv)
          omega
        let p' : Fin k := ⟨p.val, hplt⟩
        have hp' : p'.castSucc = p := Fin.ext rfl
        rw [← hp']
        exact Nat.add_le_add_right (sumFinNat_le_self (fun i=>w i.castSucc) p') _
      · have hplt : p.val < k:=by
          have hpl:=p.isLt
          have hne : p.val ≠ k:=fun hv=>hp (Fin.ext hv)
          omega
        have hqlt : q.val < k:=by
          have hql:=q.isLt
          have hne : q.val ≠ k:=fun hv=>hq (Fin.ext hv)
          omega
        let p' : Fin k := ⟨p.val, hplt⟩
        let q' : Fin k := ⟨q.val, hqlt⟩
        have hp' : p'.castSucc = p := Fin.ext rfl
        have hq' : q'.castSucc = q := Fin.ext rfl
        have hne' : p' ≠ q' := fun h => hpq (by rw [← hp', ← hq', h])
        rw [← hp',← hq']
        exact Nat.le_trans
          (sumFinNat_pair_le (fun i=>w i.castSucc) hne')
          (Nat.le_add_right _ _)
theorem sumFinQ_add (k : Nat) (f g : Fin k→ Rat) :
  sumFinQ k (fun i=>f i + g i)=sumFinQ k f + sumFinQ k g:=by
 induction k with
 | zero=>unfold sumFinQ; grind
 | succ k ih =>
  rw [sumFinQ,sumFinQ,sumFinQ,ih (fun i=>f i.castSucc) (fun i=>g i.castSucc)]
  grind
theorem sumFinQ_smul (k : Nat) (c : Rat) (f : Fin k→ Rat) :
  sumFinQ k (fun i=>c * f i)=c * sumFinQ k f:=by
 induction k with
 | zero=>unfold sumFinQ; grind
 | succ k ih =>
  rw [sumFinQ,sumFinQ,ih (fun i=>f i.castSucc)]
  grind
theorem sumFinQ_smul_right (k : Nat) (f : Fin k→ Rat) (c : Rat) :
  sumFinQ k (fun i=>f i * c)=sumFinQ k f * c:=by
 induction k with
 | zero=>unfold sumFinQ; grind
 | succ k ih =>
  rw [sumFinQ,sumFinQ,ih (fun i=>f i.castSucc)]
  grind
theorem sumFinQ_congr {k : Nat} {f g : Fin k→ Rat} (h : ∀ i,f i=g i) :
    sumFinQ k f=sumFinQ k g:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    rw [sumFinQ,sumFinQ,ih (fun i=>h i.castSucc),h (Fin.last k)]
theorem sumFinQ_le_sumFinQ {k : Nat} {f g : Fin k→ Rat} (h : ∀ i,f i ≤ g i) :
    sumFinQ k f ≤ sumFinQ k g:=by
  induction k with
  | zero=>unfold sumFinQ; exact Rat.le_refl
  | succ k ih =>
    rw [sumFinQ,sumFinQ]
    exact rat_add_le_add (ih (fun i=>h i.castSucc)) (h (Fin.last k))
theorem sumFinQ_nonneg {k : Nat} {f : Fin k→ Rat} (h : ∀ i,0 ≤ f i) :
    0 ≤ sumFinQ k f:=by
  induction k with
  | zero=>unfold sumFinQ; exact Rat.le_refl
  | succ k ih =>
    rw [sumFinQ]
    have h1:=ih (fun i=>h i.castSucc)
    have h2:=h (Fin.last k)
    grind
theorem sumFinQ_natCast (k : Nat) (w : Fin k→ Nat) :
  sumFinQ k (fun i=>(w i : Rat))=(sumFinNat k w : Rat):=by
 induction k with
 | zero=>rfl
 | succ k ih =>
  rw [sumFinQ,sumFinNat,Rat.natCast_add,ih (fun i=>w i.castSucc)]
theorem sumFinQ_mul_sumFinQ {k : Nat} (a b : Fin k→ Rat) :
    sumFinQ k a * sumFinQ k b=sumFinQ k (fun p=>sumFinQ k (fun q=>a p * b q)):=by
  have h1 : ∀ p : Fin k,sumFinQ k (fun q=>a p * b q)=a p * sumFinQ k b :=
    fun p=>sumFinQ_smul k (a p) b
  rw [sumFinQ_congr h1,sumFinQ_smul_right]
theorem sumFinQ_ite_one : ∀ {k : Nat} (w : Fin k→ Nat) (p : Fin k) (a c : Rat),
    sumFinQ k (fun i=>(w i : Rat) * if i=p then a else c) =
      (w p : Rat) * a + ((sumFinNat k w - w p : Nat) : Rat) * c
  | 0,_,p,_,_=>Fin.elim0 p
  | k + 1,w,p,a,c=>by
    rw [sumFinQ,sumFinNat]
    by_cases hp : p=Fin.last k
    · subst hp
      have hne : ∀ i : Fin k,i.castSucc ≠ Fin.last k:=by
        intro i heq
        have hv:=congrArg Fin.val heq
        simp only [Fin.val_castSucc,Fin.val_last] at hv
        omega
      have hrest : sumFinQ k (fun i=>(w i.castSucc : Rat) * if i.castSucc=Fin.last k then a else c) =
          (sumFinNat k (fun i=>w i.castSucc) : Rat) * c:=by
        have hcongr : ∀ i : Fin k,
            (w i.castSucc : Rat) * (if i.castSucc=Fin.last k then a else c) =
              (w i.castSucc : Rat) * c:=fun i=>by simp [hne i]
        rw [sumFinQ_congr hcongr,sumFinQ_smul_right,sumFinQ_natCast]
      rw [hrest]
      simp only [↓reduceIte,Nat.add_sub_cancel]
      grind
    · have hplt : p.val < k:=by
        have hpl:=p.isLt
        have hne : p.val ≠ k:=fun hv=>hp (Fin.ext hv)
        omega
      let p' : Fin k := ⟨p.val, hplt⟩
      have hp' : p'.castSucc = p := Fin.ext rfl
      have hcongr : ∀ i : Fin k,
          (w i.castSucc : Rat) * (if i.castSucc=p then a else c) =
            (w i.castSucc : Rat) * (if i = p' then a else c) := by
        intro i
        have hiff : (i.castSucc=p) ↔ (i=p'):=by
          constructor
          · intro h; apply Fin.ext; have hv:=congrArg Fin.val h; simpa [p'] using hv
          · intro h; rw [h,hp']
        by_cases hi : i=p'
        · rw [if_pos (hiff.mpr hi),if_pos hi]
        · rw [if_neg (fun hc=>hi (hiff.mp hc)),if_neg hi]
      rw [sumFinQ_congr hcongr, sumFinQ_ite_one (fun i => w i.castSucc) p' a c]
      rw [if_neg (fun h=>hp h.symm),hp']
      have hle : w p ≤ sumFinNat k (fun i=>w i.castSucc):=by
        rw [← hp']; exact sumFinNat_le_self (fun i=>w i.castSucc) p'
      have hsub : sumFinNat k (fun i=>w i.castSucc) + w (Fin.last k) - w p =
          (sumFinNat k (fun i=>w i.castSucc) - w p) + w (Fin.last k):=by omega
      rw [hsub,Rat.natCast_add]
      grind
theorem sumFinQ_ite_two : ∀ {k : Nat} (w : Fin k→ Nat) {p q : Fin k},p ≠ q→
    ∀ (a b c : Rat),
    sumFinQ k (fun i=>(w i : Rat) * if i=p then a else if i=q then b else c) =
      (w p : Rat) * a + (w q : Rat) * b +
        ((sumFinNat k w - w p - w q : Nat) : Rat) * c
  | 0,_,p,_,_,_,_,_=>Fin.elim0 p
  | k + 1,w,p,q,hpq,a,b,c=>by
    rw [sumFinQ,sumFinNat]
    by_cases hp : p=Fin.last k
    · subst hp
      have hqlt : q.val < k:=by
        have hql:=q.isLt
        have hne : q.val ≠ k:=fun hv=>hpq (Fin.ext hv.symm)
        omega
      let q' : Fin k := ⟨q.val, hqlt⟩
      have hq' : q'.castSucc = q := Fin.ext rfl
      have hcongr : ∀ i : Fin k,
          (w i.castSucc : Rat) * (if i.castSucc=Fin.last k then a else if i.castSucc=q then b else c) =
            (w i.castSucc : Rat) * (if i = q' then b else c) := by
        intro i
        have hneL : i.castSucc ≠ Fin.last k:=by
          intro h; have hv:=congrArg Fin.val h; simp at hv; omega
        have hiff : (i.castSucc=q) ↔ (i=q'):=by
          constructor
          · intro h; apply Fin.ext; have hv:=congrArg Fin.val h; simpa [q'] using hv
          · intro h; rw [h,hq']
        rw [if_neg hneL]
        by_cases hi : i=q'
        · rw [if_pos (hiff.mpr hi),if_pos hi]
        · rw [if_neg (fun hc=>hi (hiff.mp hc)),if_neg hi]
      rw [sumFinQ_congr hcongr, sumFinQ_ite_one (fun i => w i.castSucc) q' b c, hq']
      rw [if_pos rfl,Nat.add_sub_cancel]
      grind
    · by_cases hq : q=Fin.last k
      · subst hq
        have hplt : p.val < k:=by
          have hpl:=p.isLt
          have hne : p.val ≠ k:=fun hv=>hp (Fin.ext hv)
          omega
        let p' : Fin k := ⟨p.val, hplt⟩
        have hp' : p'.castSucc = p := Fin.ext rfl
        have hcongr : ∀ i : Fin k,
            (w i.castSucc : Rat) * (if i.castSucc=p then a else if i.castSucc=Fin.last k then b else c) =
              (w i.castSucc : Rat) * (if i = p' then a else c) := by
          intro i
          have hneL : i.castSucc ≠ Fin.last k:=by
            intro h; have hv:=congrArg Fin.val h; simp at hv; omega
          have hiff : (i.castSucc=p) ↔ (i=p'):=by
            constructor
            · intro h; apply Fin.ext; have hv:=congrArg Fin.val h; simpa [p'] using hv
            · intro h; rw [h,hp']
          rw [if_neg hneL]
          by_cases hi : i=p'
          · rw [if_pos (hiff.mpr hi),if_pos hi]
          · rw [if_neg (fun hc=>hi (hiff.mp hc)),if_neg hi]
        rw [sumFinQ_congr hcongr, sumFinQ_ite_one (fun i => w i.castSucc) p' a c, hp']
        rw [if_neg (fun h=>hp h.symm),if_pos rfl]
        have hle : w p ≤ sumFinNat k (fun i=>w i.castSucc):=by
          rw [← hp']; exact sumFinNat_le_self (fun i=>w i.castSucc) p'
        have hsub : sumFinNat k (fun i=>w i.castSucc) + w (Fin.last k) - w p - w (Fin.last k) =
            sumFinNat k (fun i=>w i.castSucc) - w p:=by omega
        rw [hsub]
        grind
      · have hplt : p.val < k:=by
          have hpl:=p.isLt
          have hne : p.val ≠ k:=fun hv=>hp (Fin.ext hv)
          omega
        have hqlt : q.val < k:=by
          have hql:=q.isLt
          have hne : q.val ≠ k:=fun hv=>hq (Fin.ext hv)
          omega
        let p' : Fin k := ⟨p.val, hplt⟩
        let q' : Fin k := ⟨q.val, hqlt⟩
        have hp' : p'.castSucc = p := Fin.ext rfl
        have hq' : q'.castSucc = q := Fin.ext rfl
        have hne' : p' ≠ q' := fun h => hpq (by rw [← hp', ← hq', h])
        have hcongr : ∀ i : Fin k,
            (w i.castSucc : Rat) * (if i.castSucc=p then a else if i.castSucc=q then b else c) =
              (w i.castSucc : Rat) * (if i = p' then a else if i = q' then b else c) := by
          intro i
          have hiffp : (i.castSucc=p) ↔ (i=p'):=by
            constructor
            · intro h; apply Fin.ext; have hv:=congrArg Fin.val h; simpa [p'] using hv
            · intro h; rw [h,hp']
          have hiffq : (i.castSucc=q) ↔ (i=q'):=by
            constructor
            · intro h; apply Fin.ext; have hv:=congrArg Fin.val h; simpa [q'] using hv
            · intro h; rw [h,hq']
          by_cases hip : i=p'
          · rw [if_pos (hiffp.mpr hip),if_pos hip]
          · have hnip : i.castSucc ≠ p:=fun hc=>hip (hiffp.mp hc)
            rw [if_neg hnip,if_neg hip]
            by_cases hiq : i=q'
            · rw [if_pos (hiffq.mpr hiq),if_pos hiq]
            · rw [if_neg (fun hc=>hiq (hiffq.mp hc)),if_neg hiq]
        rw [sumFinQ_congr hcongr, sumFinQ_ite_two (fun i => w i.castSucc) hne' a b c, hp', hq']
        rw [if_neg (fun h=>hp h.symm),if_neg (fun h=>hq h.symm)]
        have hle : w p + w q ≤ sumFinNat k (fun i=>w i.castSucc):=by
          rw [← hp',← hq']; exact sumFinNat_pair_le (fun i=>w i.castSucc) hne'
        have hsub : sumFinNat k (fun i=>w i.castSucc) + w (Fin.last k) - w p - w q =
            (sumFinNat k (fun i=>w i.castSucc) - w p - w q) + w (Fin.last k):=by omega
        rw [hsub,Rat.natCast_add]
        grind
def PairVisitsQ (r w₁ w₂ : Nat) : Nat→ (Nat→ Rat)→ (Nat→ Rat)→ Rat
 | 0,F,G=>F 0 * G 0
 | n + 1,F,G =>
   (w₁ : Rat) * PairVisitsQ r w₁ w₂ n (shiftQ F) G +
   (w₂ : Rat) * PairVisitsQ r w₁ w₂ n F (shiftQ G) +
   (r : Rat) * PairVisitsQ r w₁ w₂ n F G
theorem pairVisitsQ_neg (r w₁ w₂ n : Nat) {F G : Nat→ Rat}
    (hF : RisingQ F) (hG : RisingQ G) :
    ((r + w₁ + w₂ : Nat) : Rat) ^ n * PairVisitsQ r w₁ w₂ n F G ≤
      VisitsQ (r + w₂) w₁ n F * VisitsQ (r + w₁) w₂ n G:=by
  induction n generalizing F G with
  | zero =>
    simp only [Rat.pow_zero,PairVisitsQ,VisitsQ]
    grind
  | succ n ih =>
    have i00:=ih hF hG
    have i10:=ih (shiftQ_rising hF) hG
    have i01:=ih hF (shiftQ_rising hG)
    have hA : VisitsQ (r + w₂) w₁ n F ≤ VisitsQ (r + w₂) w₁ n (shiftQ F) :=
      visitsQ_mono (r + w₂) w₁ n hF
    have hB : VisitsQ (r + w₁) w₂ n G ≤ VisitsQ (r + w₁) w₂ n (shiftQ G) :=
      visitsQ_mono (r + w₁) w₂ n hG
    let S : Rat:=((r + w₁ + w₂ : Nat) : Rat)
    have hS_eq : S=(r : Rat) + (w₁ : Rat) + (w₂ : Rat):=by
      simp only [S,Rat.natCast_add]
    have hS_nn : 0 ≤ S:=Rat.natCast_nonneg
    have hstep1 : S ^ (n + 1) * PairVisitsQ r w₁ w₂ (n + 1) F G ≤
        S * ((w₁ : Rat) * (VisitsQ (r + w₂) w₁ n (shiftQ F) * VisitsQ (r + w₁) w₂ n G) +
             (w₂ : Rat) * (VisitsQ (r + w₂) w₁ n F * VisitsQ (r + w₁) w₂ n (shiftQ G)) +
             (r : Rat) * (VisitsQ (r + w₂) w₁ n F * VisitsQ (r + w₁) w₂ n G)):=by
      rw [PairVisitsQ,Rat.pow_succ]
      have hw1:=Rat.mul_le_mul_of_nonneg_left i10 (Rat.natCast_nonneg (a:=w₁))
      have hw2:=Rat.mul_le_mul_of_nonneg_left i01 (Rat.natCast_nonneg (a:=w₂))
      have hr:=Rat.mul_le_mul_of_nonneg_left i00 (Rat.natCast_nonneg (a:=r))
      have hsum:=rat_add_le_add (rat_add_le_add hw1 hw2) hr
      have hmul:=Rat.mul_le_mul_of_nonneg_left hsum hS_nn
      have hlhs : S ^ n * S * ((w₁ : Rat) * PairVisitsQ r w₁ w₂ n (shiftQ F) G +
            (w₂ : Rat) * PairVisitsQ r w₁ w₂ n F (shiftQ G) +
            (r : Rat) * PairVisitsQ r w₁ w₂ n F G) =
          S * ((w₁ : Rat) * (S ^ n * PairVisitsQ r w₁ w₂ n (shiftQ F) G) +
            (w₂ : Rat) * (S ^ n * PairVisitsQ r w₁ w₂ n F (shiftQ G)) +
            (r : Rat) * (S ^ n * PairVisitsQ r w₁ w₂ n F G)):=by grind
      rw [hlhs]
      exact hmul
    have hdiff_nn : 0 ≤ (w₁ : Rat) * (w₂ : Rat) *
        (VisitsQ (r + w₂) w₁ n (shiftQ F) - VisitsQ (r + w₂) w₁ n F) *
        (VisitsQ (r + w₁) w₂ n (shiftQ G) - VisitsQ (r + w₁) w₂ n G):=by
      have hdA : 0 ≤ VisitsQ (r + w₂) w₁ n (shiftQ F) - VisitsQ (r + w₂) w₁ n F:=by grind
      have hdB : 0 ≤ VisitsQ (r + w₁) w₂ n (shiftQ G) - VisitsQ (r + w₁) w₂ n G:=by grind
      exact Rat.mul_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hdA) hdB
    have halg : VisitsQ (r + w₂) w₁ (n + 1) F * VisitsQ (r + w₁) w₂ (n + 1) G =
        S * ((w₁ : Rat) * (VisitsQ (r + w₂) w₁ n (shiftQ F) * VisitsQ (r + w₁) w₂ n G) +
             (w₂ : Rat) * (VisitsQ (r + w₂) w₁ n F * VisitsQ (r + w₁) w₂ n (shiftQ G)) +
             (r : Rat) * (VisitsQ (r + w₂) w₁ n F * VisitsQ (r + w₁) w₂ n G)) +
        (w₁ : Rat) * (w₂ : Rat) *
          (VisitsQ (r + w₂) w₁ n (shiftQ F) - VisitsQ (r + w₂) w₁ n F) *
          (VisitsQ (r + w₁) w₂ n (shiftQ G) - VisitsQ (r + w₁) w₂ n G):=by
      rw [VisitsQ,VisitsQ,Rat.natCast_add,Rat.natCast_add,hS_eq]
      grind
    rw [halg]
    grind
def bump {k : Nat} (p : Fin k) (c : Fin k→ Nat) : Fin k→ Nat :=
  fun q=>if q=p then c q + 1 else c q
def MultiExpQ {k : Nat} (w : Fin k→ Nat) : Nat→ ((Fin k→ Nat)→ Rat)→ Rat
  | 0,Φ => Φ (fun _=>0)
  | n + 1,Φ => sumFinQ k (fun p=>(w p : Rat) * MultiExpQ w n (fun c => Φ (bump p c)))
theorem multiExpQ_const {k : Nat} (w : Fin k→ Nat) (n : Nat) (c : Rat) :
    MultiExpQ w n (fun _=>c)=c * (sumFinNat k w : Rat) ^ n:=by
  induction n with
  | zero=>simp [MultiExpQ]
  | succ n ih =>
    rw [MultiExpQ,Rat.pow_succ]
    have hcongr : ∀ p : Fin k,
        (w p : Rat) * MultiExpQ w n (fun _=>c) =
          (w p : Rat) * (c * (sumFinNat k w : Rat) ^ n):=fun _=>by rw [ih]
    rw [sumFinQ_congr hcongr,sumFinQ_smul_right,sumFinQ_natCast]
    grind
theorem multiExpQ_single {k : Nat} (w : Fin k→ Nat) (n : Nat) (p : Fin k) (f : Nat→ Rat) :
    MultiExpQ w n (fun c=>f (c p))=VisitsQ (sumFinNat k w - w p) (w p) n f:=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih =>
    rw [MultiExpQ]
    have hcongr : ∀ i : Fin k,
        (w i : Rat) * MultiExpQ w n (fun c=>f (bump i c p)) =
          (w i : Rat) * if i=p then VisitsQ (sumFinNat k w - w p) (w p) n (shiftQ f)
            else VisitsQ (sumFinNat k w - w p) (w p) n f:=by
      intro i
      by_cases hi : i=p
      · subst hi
        have hbump : (fun c=>f (bump i c i))=(fun c=>shiftQ f (c i)):=by
          funext c; simp [bump,shiftQ]
        rw [hbump,ih (shiftQ f)]
        simp
      · have hne : p ≠ i:=fun h=>hi h.symm
        have hbump : (fun c=>f (bump i c p))=(fun c=>f (c p)):=by
          funext c; simp [bump,hne]
        rw [hbump,ih f]
        simp [hi]
    rw [sumFinQ_congr hcongr,sumFinQ_ite_one,VisitsQ]
    grind
theorem multiExpQ_pair {k : Nat} (w : Fin k→ Nat) (n : Nat) {p q : Fin k} (hpq : p ≠ q)
    (F G : Nat→ Rat) :
    MultiExpQ w n (fun c=>F (c p) * G (c q)) =
      PairVisitsQ (sumFinNat k w - w p - w q) (w p) (w q) n F G:=by
  induction n generalizing F G with
  | zero=>rfl
  | succ n ih =>
    rw [MultiExpQ]
    have hcongr : ∀ i : Fin k,
        (w i : Rat) * MultiExpQ w n (fun c=>F (bump i c p) * G (bump i c q)) =
          (w i : Rat) * if i=p then
              PairVisitsQ (sumFinNat k w - w p - w q) (w p) (w q) n (shiftQ F) G
            else if i=q then
              PairVisitsQ (sumFinNat k w - w p - w q) (w p) (w q) n F (shiftQ G)
            else
              PairVisitsQ (sumFinNat k w - w p - w q) (w p) (w q) n F G:=by
      intro i
      by_cases hip : i=p
      · subst hip
        have hbump : (fun c=>F (bump i c i) * G (bump i c q)) =
            (fun c=>shiftQ F (c i) * G (c q)):=by
          funext c; simp [bump,shiftQ,hpq.symm]
        rw [hbump,ih (shiftQ F) G]
        simp
      · by_cases hiq : i=q
        · subst hiq
          have hbump : (fun c=>F (bump i c p) * G (bump i c i)) =
              (fun c=>F (c p) * shiftQ G (c i)):=by
            funext c; simp [bump,shiftQ,hpq]
          rw [hbump,ih F (shiftQ G)]
          simp [hip]
        · have hnep : p ≠ i:=fun h=>hip h.symm
          have hneq : q ≠ i:=fun h=>hiq h.symm
          have hbump : (fun c=>F (bump i c p) * G (bump i c q)) =
              (fun c=>F (c p) * G (c q)):=by
            funext c; simp [bump,hnep,hneq]
          rw [hbump,ih F G]
          simp [hip,hiq]
    rw [sumFinQ_congr hcongr,sumFinQ_ite_two w hpq,PairVisitsQ]
theorem multiExpQ_pair_neg {k : Nat} (w : Fin k→ Nat) (n : Nat) {p q : Fin k} (hpq : p ≠ q)
    {F G : Nat→ Rat} (hF : RisingQ F) (hG : RisingQ G) :
    (sumFinNat k w : Rat) ^ n * MultiExpQ w n (fun c=>F (c p) * G (c q)) ≤
      MultiExpQ w n (fun c=>F (c p)) * MultiExpQ w n (fun c=>G (c q)):=by
  rw [multiExpQ_pair w n hpq F G,multiExpQ_single w n p F,multiExpQ_single w n q G]
  have hle : w p + w q ≤ sumFinNat k w:=sumFinNat_pair_le w hpq
  let r:=sumFinNat k w - w p - w q
  have hS : r + w p + w q=sumFinNat k w:=by omega
  have hrp : r + w q=sumFinNat k w - w p:=by omega
  have hrq : r + w p=sumFinNat k w - w q:=by omega
  have hneg:=pairVisitsQ_neg r (w p) (w q) n hF hG
  rw [hS,hrp,hrq] at hneg
  exact hneg
def globalMean {k : Nat} (w : Fin k→ Nat) (n : Nat) (f : Fin k→ Nat→ Rat) : Rat :=
  sumFinQ k (fun p =>
    ((w p : Rat) / (sumFinNat k w : Rat)) *
      (MultiExpQ w n (fun c=>f p (c p)) / (sumFinNat k w : Rat) ^ n))
def globalSecondMoment {k : Nat} (w : Fin k→ Nat) (n : Nat)
    (f g : Fin k→ Nat→ Rat) : Rat :=
  sumFinQ k (fun p =>
    sumFinQ k (fun q =>
      ((w p : Rat) / (sumFinNat k w : Rat)) * ((w q : Rat) / (sumFinNat k w : Rat)) *
        (if p=q then MultiExpQ w n (fun c=>g p (c p)) / (sumFinNat k w : Rat) ^ n
         else MultiExpQ w n (fun c=>f p (c p) * f q (c q)) / (sumFinNat k w : Rat) ^ n)))
theorem globalMean_eq_binomExpQ {k : Nat} (w : Fin k→ Nat) (n : Nat) (f : Fin k→ Nat→ Rat) :
    globalMean w n f =
      sumFinQ k (fun p =>
        ((w p : Rat) / (sumFinNat k w : Rat)) * binomExpQ (sumFinNat k w - w p) (w p) n (f p)):=by
  unfold globalMean binomExpQ
  apply sumFinQ_congr
  intro p
  rw [multiExpQ_single w n p (f p)]
  have hle : w p ≤ sumFinNat k w:=sumFinNat_le_self w p
  have hadd : sumFinNat k w - w p + w p=sumFinNat k w:=Nat.sub_add_cancel hle
  rw [hadd]
theorem globalMean_nonneg {k : Nat} (w : Fin k→ Nat) (n : Nat)
    (hS : 0 < sumFinNat k w) (f : Fin k→ Nat→ Rat) (hf : ∀ p,NonnegQ (f p)) :
    0 ≤ globalMean w n f:=by
  rw [globalMean_eq_binomExpQ]
  apply sumFinQ_nonneg
  intro p
  have hSpos : (0 : Rat) < (sumFinNat k w : Rat):=rat_natCast_pos hS
  have hwp : 0 ≤ (w p : Rat) / (sumFinNat k w : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hSpos))
  exact Rat.mul_nonneg hwp (binomExpQ_nonneg _ _ n (hf p))
theorem globalSecondMoment_le {k W : Nat} (w : Fin k→ Nat) (n : Nat)
    (hS : 0 < sumFinNat k w) (hw : ∀ p,w p ≤ W)
    (f g : Fin k→ Nat→ Rat)
    (hf_nn : ∀ p,NonnegQ (f p)) (hf_r : ∀ p,RisingQ (f p))
    (hgf : ∀ p j,g p j ≤ f p j) :
    globalSecondMoment w n f g ≤
      globalMean w n f ^ 2 + ((W : Rat) / (sumFinNat k w : Rat)) * globalMean w n f:=by
  have hSpos : (0 : Rat) < (sumFinNat k w : Rat):=rat_natCast_pos hS
  have hSnpos : (0 : Rat) < (sumFinNat k w : Rat) ^ n:=Rat.pow_pos hSpos
  have hpi_nn : ∀ p : Fin k,0 ≤ (w p : Rat) / (sumFinNat k w : Rat):=fun p=>by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hSpos))
  have hEp_nn : ∀ p : Fin k,0 ≤ MultiExpQ w n (fun c=>f p (c p)) / (sumFinNat k w : Rat) ^ n:=by
    intro p
    rw [multiExpQ_single w n p (f p),Rat.div_def]
    exact Rat.mul_nonneg (visitsQ_nonneg _ _ n (hf_nn p)) (Rat.le_of_lt (Rat.inv_pos.mpr hSnpos))
  let term : Fin k → Rat := fun p =>
    ((w p : Rat) / (sumFinNat k w : Rat)) *
      (MultiExpQ w n (fun c=>f p (c p)) / (sumFinNat k w : Rat) ^ n)
  let diagBound : Fin k → Fin k → Rat := fun p q =>
    if p=q then ((W : Rat) / (sumFinNat k w : Rat)) * term p else 0
  have hdouble : globalSecondMoment w n f g ≤
      sumFinQ k (fun p=>sumFinQ k (fun q=>term p * term q + diagBound p q)):=by
    unfold globalSecondMoment
    apply sumFinQ_le_sumFinQ
    intro p
    apply sumFinQ_le_sumFinQ
    intro q
    by_cases hpq : p=q
    · subst hpq
      simp only [↓reduceIte,diagBound]
      have hg_le : MultiExpQ w n (fun c=>g p (c p)) ≤ MultiExpQ w n (fun c=>f p (c p)):=by
        rw [multiExpQ_single w n p (g p),multiExpQ_single w n p (f p)]
        exact visitsQ_mono _ _ n (hgf p)
      have hdiv_g : MultiExpQ w n (fun c=>g p (c p)) / (sumFinNat k w : Rat) ^ n ≤
          MultiExpQ w n (fun c=>f p (c p)) / (sumFinNat k w : Rat) ^ n:=by
        simp only [Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right hg_le (Rat.le_of_lt (Rat.inv_pos.mpr hSnpos))
      have hw_le : (w p : Rat) / (sumFinNat k w : Rat) ≤ (W : Rat) / (sumFinNat k w : Rat):=by
        simp only [Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right (rat_natCast_le (hw p))
          (Rat.le_of_lt (Rat.inv_pos.mpr hSpos))
      have hterm_nn : 0 ≤ term p:=Rat.mul_nonneg (hpi_nn p) (hEp_nn p)
      have hsq_nn : 0 ≤ term p * term p:=Rat.mul_nonneg hterm_nn hterm_nn
      have h1 : ((w p : Rat) / (sumFinNat k w : Rat)) * ((w p : Rat) / (sumFinNat k w : Rat)) *
            (MultiExpQ w n (fun c=>g p (c p)) / (sumFinNat k w : Rat) ^ n) ≤
          ((w p : Rat) / (sumFinNat k w : Rat)) * term p:=by
        have hmul:=Rat.mul_le_mul_of_nonneg_left hdiv_g (Rat.mul_nonneg (hpi_nn p) (hpi_nn p))
        simp only [term]
        grind
      have h2 : ((w p : Rat) / (sumFinNat k w : Rat)) * term p ≤
          ((W : Rat) / (sumFinNat k w : Rat)) * term p :=
        Rat.mul_le_mul_of_nonneg_right hw_le hterm_nn
      have h3:=Rat.le_trans h1 h2
      grind
    · simp only [hpq,↓reduceIte,diagBound]
      have hneg:=multiExpQ_pair_neg w n hpq (hf_r p) (hf_r q)
      have hdiv : MultiExpQ w n (fun c=>f p (c p) * f q (c q)) / (sumFinNat k w : Rat) ^ n ≤
          (MultiExpQ w n (fun c=>f p (c p)) / (sumFinNat k w : Rat) ^ n) *
            (MultiExpQ w n (fun c=>f q (c q)) / (sumFinNat k w : Rat) ^ n):=by
        have hcross : MultiExpQ w n (fun c=>f p (c p) * f q (c q)) *
              ((sumFinNat k w : Rat) ^ n * (sumFinNat k w : Rat) ^ n) ≤
            (MultiExpQ w n (fun c=>f p (c p)) * MultiExpQ w n (fun c=>f q (c q))) *
              (sumFinNat k w : Rat) ^ n:=by
          have hm:=Rat.mul_le_mul_of_nonneg_right hneg (Rat.le_of_lt hSnpos)
          grind
        have hres:=rat_div_le_div_of_cross hSnpos (Rat.mul_pos hSnpos hSnpos) hcross
        rw [rat_div_mul_div_pos hSnpos hSnpos] at hres
        exact hres
      have hmul:=Rat.mul_le_mul_of_nonneg_left hdiv (Rat.mul_nonneg (hpi_nn p) (hpi_nn q))
      simp only [term]
      grind
  have hsplit : sumFinQ k (fun p=>sumFinQ k (fun q=>term p * term q + diagBound p q)) =
      sumFinQ k (fun p=>sumFinQ k (fun q=>term p * term q)) +
        sumFinQ k (fun p=>sumFinQ k (fun q=>diagBound p q)):=by
    have hin : ∀ p : Fin k,
        sumFinQ k (fun q=>term p * term q + diagBound p q) =
          sumFinQ k (fun q=>term p * term q) + sumFinQ k (fun q=>diagBound p q) :=
      fun p=>sumFinQ_add k (fun q=>term p * term q) (fun q=>diagBound p q)
    rw [sumFinQ_congr hin,sumFinQ_add]
  have hsq : sumFinQ k (fun p=>sumFinQ k (fun q=>term p * term q))=globalMean w n f ^ 2:=by
    rw [← sumFinQ_mul_sumFinQ]
    change globalMean w n f * globalMean w n f=globalMean w n f ^ 2
    rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]
    grind
  have hdiag : sumFinQ k (fun p=>sumFinQ k (fun q=>diagBound p q)) =
      ((W : Rat) / (sumFinNat k w : Rat)) * globalMean w n f:=by
    have hinner : ∀ p : Fin k,
        sumFinQ k (fun q=>diagBound p q)=((W : Rat) / (sumFinNat k w : Rat)) * term p:=by
      intro p
      have hcongr : ∀ q : Fin k,
          diagBound p q=((1 : Nat) : Rat) *
            if q=p then ((W : Rat) / (sumFinNat k w : Rat)) * term p else 0:=by
        intro q
        by_cases hqp : q=p
        · subst hqp; simp only [diagBound,↓reduceIte]; grind
        · have hpq : p ≠ q:=fun h=>hqp h.symm
          simp only [diagBound,hpq,hqp,↓reduceIte]; grind
      rw [sumFinQ_congr hcongr,sumFinQ_ite_one (fun _=>1) p]
      grind
    rw [sumFinQ_congr hinner,sumFinQ_smul]
    rfl
  rw [hsplit,hsq,hdiag] at hdouble
  exact hdouble
open A156.G2.Thinning.B1
theorem b1_globalMean_thin_mono {k : Nat} (w : Fin k→ Nat) {m : Nat}
    (hm : m ≤ N) (hw : ∀ p,w p ≤ Wmax) (hS : Y2 ≤ sumFinNat k w)
    (f : Fin k→ Nat→ Rat) (hf0 : ∀ p,f p 0=0) (hf_r : ∀ p,RisingQ (f p)) :
    globalMean w m f ≤ min 1 ((betaMonoQuad : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f ∧
    globalMean w m f ≤ min 1 ((betaMonoLinear : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f ∧
    globalMean w m f ≤ min 1 ((betaFrozen : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f:=by
  have hY2pos : 0 < Y2:=b1_constants.2.1
  have hSpos : 0 < sumFinNat k w:=Nat.lt_of_lt_of_le hY2pos hS
  have hNpos : 0 < N:=by decide
  have hSposQ : (0 : Rat) < (sumFinNat k w : Rat):=rat_natCast_pos hSpos
  have hpi_nn : ∀ p : Fin k,0 ≤ (w p : Rat) / (sumFinNat k w : Rat):=fun p=>by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hSposQ))
  have haN_nn : 0 ≤ globalMean w N f :=
    globalMean_nonneg w N hSpos f (fun p=>nonnegQ_of_zero_rising (hf0 p) (hf_r p))
  have h15 : globalMean w m f ≤
      min 1 ((betaMonoQuad : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f:=by
    rw [globalMean_eq_binomExpQ,globalMean_eq_binomExpQ,← sumFinQ_smul]
    apply sumFinQ_le_sumFinQ
    intro p
    have hwp_le_S : w p ≤ sumFinNat k w:=sumFinNat_le_self w p
    have hadd : sumFinNat k w - w p + w p=sumFinNat k w:=Nat.sub_add_cancel hwp_le_S
    have ⟨_,hC1,hend,_,_⟩:=monotone_quadratic_15_cert
    have h1:=binomExpQ_monotone_quadratic_thin hY2pos hNpos hC1 hm (hw p)
      (by rw [hadd]; exact hS) hend (hf0 p) (hf_r p)
    have hmul:=Rat.mul_le_mul_of_nonneg_left h1 (hpi_nn p)
    grind
  have hmin_mono : ∀ {β₁ β₂ : Nat},β₁ ≤ β₂ →
      min 1 ((β₁ : Rat) * (m : Rat) / (N : Rat)) ≤ min 1 ((β₂ : Rat) * (m : Rat) / (N : Rat)):=by
    intro β₁ β₂ hβ
    have hmN_nn : (0 : Rat) ≤ (m : Rat) / (N : Rat):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos hNpos)))
    have hle:=Rat.mul_le_mul_of_nonneg_right (rat_natCast_le hβ) hmN_nn
    have hd1 : (β₁ : Rat) * (m : Rat) / (N : Rat)=(β₁ : Rat) * ((m : Rat) / (N : Rat)):=by
      simp only [Rat.div_def]; grind
    have hd2 : (β₂ : Rat) * (m : Rat) / (N : Rat)=(β₂ : Rat) * ((m : Rat) / (N : Rat)):=by
      simp only [Rat.div_def]; grind
    rw [hd1,hd2]
    grind
  have h16 : globalMean w m f ≤
      min 1 ((betaMonoLinear : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f :=
    Rat.le_trans h15 (Rat.mul_le_mul_of_nonneg_right (hmin_mono monotone_quadratic_15_cert.2.2.2.2) haN_nn)
  have hfrozen : globalMean w m f ≤
      min 1 ((betaFrozen : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f :=
    Rat.le_trans h16 (Rat.mul_le_mul_of_nonneg_right (hmin_mono monotone_linear_16_cert.2) haN_nn)
  exact ⟨h15,h16,hfrozen⟩
theorem outer_quadratic_scale {a A r : Rat} {W Y S : Nat}
    (ha0 : 0 ≤ a) (hA0 : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hY : 0 < Y) (hYS : Y ≤ S) (har : a ≤ r * A) :
    a ^ 2 + ((W : Rat) / (S : Rat)) * a ≤ r * (A ^ 2 + ((W : Rat) / (Y : Rat)) * A):=by
  have hYpos : (0 : Rat) < (Y : Rat):=rat_natCast_pos hY
  have hSpos : (0 : Rat) < (S : Rat):=rat_natCast_pos (Nat.lt_of_lt_of_le hY hYS)
  have hWS_le : (W : Rat) / (S : Rat) ≤ (W : Rat) / (Y : Rat):=by
    apply rat_div_le_div_of_cross hSpos hYpos
    exact Rat.mul_le_mul_of_nonneg_left (rat_natCast_le hYS) Rat.natCast_nonneg
  have hWS_nn : 0 ≤ (W : Rat) / (S : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hSpos))
  have hWY_nn : 0 ≤ (W : Rat) / (Y : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hYpos))
  have ha2 : a ^ 2 ≤ (r * A) ^ 2:=by
    have h1:=Rat.mul_le_mul_of_nonneg_right har ha0
    have h2:=Rat.mul_le_mul_of_nonneg_left har (Rat.mul_nonneg hr0 hA0)
    have h3:=Rat.le_trans h1 h2
    have heq1 : a ^ 2=a * a:=by rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
    have heq2 : (r * A) ^ 2=(r * A) * (r * A):=by
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
    rw [heq1,heq2]; exact h3
  have hr2 : (r * A) ^ 2 ≤ r * A ^ 2:=by
    have hA2 : 0 ≤ A ^ 2:=Rat.pow_nonneg hA0
    have hrr : r * r ≤ r:=by
      have hm:=Rat.mul_le_mul_of_nonneg_left hr1 hr0
      grind
    have hm:=Rat.mul_le_mul_of_nonneg_right hrr hA2
    have heq : (r * A) ^ 2=(r * r) * A ^ 2:=by
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]
      grind
    rw [heq]; exact hm
  have hlin : ((W : Rat) / (S : Rat)) * a ≤ r * (((W : Rat) / (Y : Rat)) * A):=by
    have h1:=Rat.mul_le_mul_of_nonneg_right hWS_le ha0
    have h2:=Rat.mul_le_mul_of_nonneg_left har hWY_nn
    have h3:=Rat.le_trans h1 h2
    grind
  have hsum:=rat_add_le_add (Rat.le_trans ha2 hr2) hlin
  grind
theorem b1_outer_secondMoment_growth {k Y m β : Nat} (w : Fin k→ Nat)
    (hY : Y2 ≤ Y) (hS : Y ≤ sumFinNat k w) (hw : ∀ p,w p ≤ Wmax) (hm : m ≤ N)
    (hβ : β = betaMonoQuad ∨ β = betaMonoLinear ∨ β = betaFrozen)
    (f g : Fin k→ Nat→ Rat) (A : Rat)
    (hf0 : ∀ p,f p 0=0) (hf_r : ∀ p,RisingQ (f p))
    (hgf : ∀ p j,g p j ≤ f p j) (hA : globalMean w N f ≤ A) :
    globalSecondMoment w m f g ≤
      min 1 ((β : Rat) * (m : Rat) / (N : Rat)) * (A ^ 2 + ((Wmax : Rat) / (Y : Rat)) * A):=by
  have hY2pos : 0 < Y2:=b1_constants.2.1
  have hYpos : 0 < Y:=Nat.lt_of_lt_of_le hY2pos hY
  have hSY2 : Y2 ≤ sumFinNat k w:=Nat.le_trans hY hS
  have hSpos : 0 < sumFinNat k w:=Nat.lt_of_lt_of_le hYpos hS
  have hNpos : 0 < N:=by decide
  have hf_nn : ∀ p,NonnegQ (f p):=fun p=>nonnegQ_of_zero_rising (hf0 p) (hf_r p)
  have hm_le:=globalSecondMoment_le w m hSpos hw f g hf_nn hf_r hgf
  have ⟨h15,h16,hfr⟩:=b1_globalMean_thin_mono w hm hw hSY2 f hf0 hf_r
  have hthin : globalMean w m f ≤
      min 1 ((β : Rat) * (m : Rat) / (N : Rat)) * globalMean w N f:=by
    rcases hβ with rfl | rfl | rfl
    · exact h15
    · exact h16
    · exact hfr
  have hr0 : (0 : Rat) ≤ min 1 ((β : Rat) * (m : Rat) / (N : Rat)):=by
    have hq : (0 : Rat) ≤ (β : Rat) * (m : Rat) / (N : Rat):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
        (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos hNpos)))
    grind
  have hr1 : min 1 ((β : Rat) * (m : Rat) / (N : Rat)) ≤ 1:=by grind
  have haN0 : 0 ≤ globalMean w N f:=globalMean_nonneg w N hSpos f hf_nn
  have hA0 : 0 ≤ A:=Rat.le_trans haN0 hA
  have ham0 : 0 ≤ globalMean w m f:=globalMean_nonneg w m hSpos f hf_nn
  have har : globalMean w m f ≤ min 1 ((β : Rat) * (m : Rat) / (N : Rat)) * A :=
    Rat.le_trans hthin (Rat.mul_le_mul_of_nonneg_left hA hr0)
  exact Rat.le_trans hm_le (outer_quadratic_scale ham0 hA0 hr0 hr1 hYpos hS har)
end A156.G2.Thinning
end
section
namespace A156.Bill17.Or17
open A156.Bill17 A156.Bill17.Count
def lexWords : List Nat→ Nat→ List (List Nat)
 | [],s=>if s=0 then [[]] else []
 | c :: cs,s =>
     (List.range (min c s + 1)).flatMap fun j =>
       (lexWords cs (s - j)).map (j :: ·)
def c52List : List (List Nat):=lexWords [8,8,8] 9
def c178List : List (List Nat):=lexWords [8,8,14,0] 14
def B3 : Nat:=416
def B4 : Nat:=312
structure Rank3 where
 d0 : Nat
 d1 : Nat
 d2 : Nat
 deriving DecidableEq,Repr
structure Rank4 where
 d0 : Nat
 d1 : Nat
 d2 : Nat
 d3 : Nat
 deriving DecidableEq,Repr
def Rank3.ofList (xs : List Nat) : Rank3 :=
 ⟨xs.getD 0 0,xs.getD 1 0,xs.getD 2 0⟩
def Rank4.ofList (xs : List Nat) : Rank4 :=
 ⟨xs.getD 0 0,xs.getD 1 0,xs.getD 2 0,xs.getD 3 0⟩
def Rank3.toList (r : Rank3) : List Nat:=[r.d0,r.d1,r.d2]
def Rank4.toList (r : Rank4) : List Nat:=[r.d0,r.d1,r.d2,r.d3]
def Rank3.digit (r : Rank3) : Nat→ Nat
 | 0=>r.d0
 | 1=>r.d1
 | _=>r.d2
def Rank4.digit (r : Rank4) : Nat→ Nat
 | 0=>r.d0
 | 1=>r.d1
 | 2=>r.d2
 | _=>r.d3
def ranks3 : List Rank3:=c52List.map Rank3.ofList
def ranks4 : List Rank4:=c178List.map Rank4.ofList
theorem ranks3_length : ranks3.length=52 :=
 Nat.eq_of_beq_eq_true (Eq.refl true : Nat.beq ranks3.length 52=true)
set_option maxRecDepth 2048 in
theorem ranks4_length : ranks4.length=78 :=
 Nat.eq_of_beq_eq_true (Eq.refl true : Nat.beq ranks4.length 78=true)
def sumFin (n : Nat) (f : Fin n→ Nat) : Nat :=
 ((List.finRange n).map f).sum
abbrev Poly8:=Fin 8→ Fin 7→ Nat
abbrev Poly16:=Fin 16→ Fin 7→ Nat
def dirac8 (m : Nat) (alive : Bool) (w : Nat) : Poly8 :=
 fun m' i => if m'.val == m && i.val == alive.toNat then w else 0
def polyOne8 : Poly8:=dirac8 0 false 1
def polyAdd8 (x y : Poly8) : Poly8:=fun m i=>x m i + y m i
def orAdd8 (x y : Poly8) : Poly8:=fun m i =>
 sumFin 8 fun a=>sumFin 8 fun b =>
  if (a.val ||| b.val) == m.val then
   sumFin 7 fun u=>sumFin 7 fun v =>
    if u.val + v.val == i.val then x a u * y b v else 0
  else 0
def orPow8 (x : Poly8) : Nat→ Poly8
 | 0=>polyOne8
 | n + 1=>orAdd8 (orPow8 x n) x
def dirac16 (m : Nat) (alive : Bool) (w : Nat) : Poly16 :=
 fun m' i => if m'.val == m && i.val == alive.toNat then w else 0
def polyOne16 : Poly16:=dirac16 0 false 1
def polyAdd16 (x y : Poly16) : Poly16:=fun m i=>x m i + y m i
def orAdd16 (x y : Poly16) : Poly16:=fun m i =>
 sumFin 16 fun a=>sumFin 16 fun b =>
  if (a.val ||| b.val) == m.val then
   sumFin 7 fun u=>sumFin 7 fun v =>
    if u.val + v.val == i.val then x a u * y b v else 0
  else 0
def orPow16 (x : Poly16) : Nat→ Poly16
 | 0=>polyOne16
 | n + 1=>orAdd16 (orPow16 x n) x
def tiltWeight (tilted : Bool) : Nat:=if tilted then 2 else 1
def routes3 : List (Bool × Bool × Bool) :=
 [(false,false,false),(false,false,true),
  (false,true,false),(false,true,true),
  (true,false,false),(true,false,true),
  (true,true,false),(true,true,true)]
def stay3Outcome (t w : Rank3) (r0 r1 r2 : Bool) (start : Nat) : Nat × Bool :=
 match start with
 | 0 =>
   let b0:=if r0 || decide (t.d0 ≤ w.d0) then 1 else 0
   if r0 then (b0,false)
   else
    let b1:=if r1 || decide (t.d1 ≤ w.d1) then 2 else 0
    if r1 then (b0 + b1,false)
    else
     let b2:=if r2 || decide (t.d2 ≤ w.d2) then 4 else 0
     (b0 + b1 + b2,!r2)
 | 1 =>
   let b1:=if r1 || decide (t.d1 ≤ w.d1) then 2 else 0
   if r1 then (b1,false)
   else
    let b2:=if r2 || decide (t.d2 ≤ w.d2) then 4 else 0
    (b1 + b2,!r2)
 | 2 =>
   let b2:=if r2 || decide (t.d2 ≤ w.d2) then 4 else 0
   (b2,!r2)
 | _=>(0,true)
def sign3Outcome (t w : Rank3) (j : Nat) : Nat :=
 match j with
 | 0=>if decide (t.d0 ≤ w.d0) then 1 else 0
 | 1=>if decide (t.d1 ≤ w.d1) then 2 else 0
 | _=>if decide (t.d2 ≤ w.d2) then 4 else 0
def stay3 (t : Rank3) (start : Nat) : Poly8:=fun m i =>
 (ranks3.map fun w =>
  (routes3.map fun r =>
   let o:=stay3Outcome t w r.1 r.2.1 r.2.2 start
   if o.1 == m.val && o.2.toNat == i.val then 1 else 0).sum).sum
def sign3 (t : Rank3) (j : Nat) : Poly8:=fun m i =>
 (ranks3.map fun w =>
  (routes3.map fun _ =>
   if sign3Outcome t w j == m.val && 0 == i.val then 1 else 0).sum).sum
def at3 (t : Rank3) (tilted : Bool) (j : Nat) : Poly8 :=
 let bit:=1 <<< j
 let sBit:=sign3 t j ⟨bit % 8,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩
 polyAdd8 (stay3 t (j + 1)) (dirac8 bit false (B3 + tiltWeight tilted * sBit))
def fresh3 (first : Bool) (t : Rank3) (tilted : Bool) : Poly8 :=
 if first then
  polyAdd8 (at3 t tilted 1) (at3 t tilted 2)
 else
  polyAdd8 (at3 t tilted 0) (polyAdd8 (at3 t tilted 1) (at3 t tilted 2))
def pin3 (t : Rank3) (tilted : Bool) (j : Nat) : Poly8 :=
 let sZero:=sign3 t j ⟨0,by decide⟩ ⟨0,by decide⟩
 polyAdd8 (at3 t tilted j) (dirac8 0 false (B3 + tiltWeight tilted * sZero))
def wordPoly3 (first : Bool) (t : Rank3) (tilted : Bool) (n k slots : Nat) : Poly8 :=
 let base:=orAdd8 (orPow8 (stay3 t 0) n) (orPow8 (fresh3 first t tilted) k)
 let p0:=if slots % 2 == 1 then orAdd8 base (pin3 t tilted 0) else base
 let p1:=if (slots / 2) % 2 == 1 then orAdd8 p0 (pin3 t tilted 1) else p0
 if (slots / 4) % 2 == 1 then orAdd8 p1 (pin3 t tilted 2) else p1
def popcount3 (s : Nat) : Nat :=
 (s % 2) + ((s / 2) % 2) + ((s / 4) % 2)
def matchBucket3 (first : Bool) (slots mask : Nat) (h : Nat) (inc carry gap : Bool) : Bool :=
 if first && slots % 2 == 1 then false
 else
  let missing:=7 - mask
  let sInc:=slots % 2 == 1
  let sH:=popcount3 slots
  let sCarry:=missing / 4 == 1
  let sGap:=missing != 0
  (slots / 2 == missing % 4) && (sH == h) && (sInc == inc) && (sCarry == carry) && (sGap == gap)
def evalOrdinary (first : Bool) (n k h i : Nat) (inc carry gap tilted : Bool) : Nat :=
 if hi : i < 7 then
  (ranks3.map fun t =>
   ((List.range 8).map fun slots =>
    ((List.finRange 8).map fun mask =>
     if matchBucket3 first slots mask.val h inc carry gap then
      wordPoly3 first t tilted n k slots mask ⟨i,hi⟩
     else 0).sum).sum).sum
 else 0
def routes4 : List (Bool × Bool) :=
 [(false,false),(false,true),(true,false),(true,true)]
def stay4Mask (t w : Rank4) (r0 r1 : Bool) (start : Nat) : Nat :=
 let tail:=(if decide (t.d2 ≤ w.d2) then 4 else 0) + (if decide (t.d3 ≤ w.d3) then 8 else 0)
 match start with
 | 0 =>
   let b0:=if r0 || decide (t.d0 ≤ w.d0) then 1 else 0
   if r0 then b0
   else
    let b1:=if r1 || decide (t.d1 ≤ w.d1) then 2 else 0
    if r1 then b0 + b1
    else b0 + b1 + tail
 | 1 =>
   let b1:=if r1 || decide (t.d1 ≤ w.d1) then 2 else 0
   if r1 then b1
   else b1 + tail
 | _=>tail
def sign4Mask (t w : Rank4) (j : Nat) : Nat :=
 match j with
 | 0=>if decide (t.d0 ≤ w.d0) then 1 else 0
 | _=>if decide (t.d1 ≤ w.d1) then 2 else 0
def stay4 (t : Rank4) (start : Nat) : Poly16:=fun m i =>
 (ranks4.map fun w =>
  (routes4.map fun r =>
   if stay4Mask t w r.1 r.2 start == m.val && 0 == i.val then 1 else 0).sum).sum
def sign4 (t : Rank4) (j : Nat) : Poly16:=fun m i =>
 (ranks4.map fun w =>
  (routes4.map fun _ =>
   if sign4Mask t w j == m.val && 0 == i.val then 1 else 0).sum).sum
def at4 (t : Rank4) (tilted : Bool) (j : Nat) : Poly16 :=
 let bit:=1 <<< j
 let sBit:=sign4 t j ⟨bit % 16,Nat.mod_lt _ (by decide)⟩ ⟨0,by decide⟩
 polyAdd16 (stay4 t (j + 1)) (dirac16 bit false (B4 + tiltWeight tilted * sBit))
def fresh4 (t : Rank4) (tilted : Bool) : Poly16 :=
 polyAdd16 (at4 t tilted 0) (at4 t tilted 1)
def pin4 (t : Rank4) (tilted : Bool) (j : Nat) : Poly16 :=
 let sZero:=sign4 t j ⟨0,by decide⟩ ⟨0,by decide⟩
 polyAdd16 (at4 t tilted j) (dirac16 0 false (B4 + tiltWeight tilted * sZero))
def wordPoly4 (t : Rank4) (tilted : Bool) (n k slots : Nat) : Poly16 :=
 let base:=orAdd16 (orPow16 (stay4 t 0) n) (orPow16 (fresh4 t tilted) k)
 let p0:=if slots % 2 == 1 then orAdd16 base (pin4 t tilted 0) else base
 if (slots / 2) % 2 == 1 then orAdd16 p0 (pin4 t tilted 1) else p0
def popcount2 (s : Nat) : Nat :=
 (s % 2) + ((s / 2) % 2)
def matchBucket4 (slots mask : Nat) (h : Nat) (inc carry gap : Bool) : Bool :=
 let missing:=15 - mask
 if missing > 1 then false
 else
  let sInc:=slots % 2 == 1
  let sH:=popcount2 slots
  let sCarry:=missing / 2 == 1
  let sGap:=missing != 0
  (slots / 2 == missing % 2) && (sH == h) && (sInc == inc) && (sCarry == carry) && (sGap == gap)
def evalEnd (n k h i : Nat) (inc carry gap tilted : Bool) : Nat :=
 if hi : i < 7 then
  (ranks4.map fun t =>
   ((List.range 4).map fun slots =>
    ((List.finRange 16).map fun mask =>
     if matchBucket4 slots mask.val h inc carry gap then
      wordPoly4 t tilted n k slots mask ⟨i,hi⟩
     else 0).sum).sum).sum
 else 0
def positiveEval : Counter
 | .first,n,k,h,i,inc,carry,gap,tilted =>
   evalOrdinary true n k h i inc carry gap tilted
 | .bulk,n,k,h,i,inc,carry,gap,tilted =>
   evalOrdinary false n k h i inc carry gap tilted
 | .end_,n,k,h,i,inc,carry,gap,tilted =>
   evalEnd n k h i inc carry gap tilted
end A156.Bill17.Or17
end

