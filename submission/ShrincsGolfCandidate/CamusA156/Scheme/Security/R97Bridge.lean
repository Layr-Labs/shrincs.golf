-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.Upstream.S2795Caps
import ShrincsGolfCandidate.Upstream.Bgs4EarlyTail
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1000
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
section
namespace ShrincsGolfCandidate.S2795.Cost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal
section RefinedCost
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
def runO (P : Prm G D) : Adv G Msg D→ Nat→ Nat→ St G Msg D→ ProbComp (St G Msg D × Nat)
 | .done,_,_,s=>pure (s,0)
 | .hq r m k,rem,srem,s =>
   match rem with
   | 0=>pure (s,0)
   | rem' + 1 => hqStep P r m s >>= fun p => runO P (k p.1) rem' srem p.2
 | .sign m k,rem,srem,s =>
   match rem,srem with
   | rem' + 1, srem' + 1 => signStep P m s >>= fun p => runO P (k p.1) rem' srem' p.2
   | _,_=>pure (s,0)
 | .other k,rem,srem,s =>
   match rem with
   | 0=>pure (s,0)
   | rem' + 1 => otherStep P s >>= fun s' => runO P k rem' srem s' >>= fun p => pure (p.1, p.2 + 1)
theorem runO_fst (P : Prm G D) :
  ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
   (runO P adv rem srem s >>= fun p=>pure p.1)=run P adv rem srem s:=by
 intro adv
 induction adv with
 | done=>intro rem srem s; simp [runO,run]
 | hq r m k ih =>
  intro rem srem s
  cases rem with
  | zero=>simp [runO,run]
  | succ rem =>
   simp only [runO,run,bind_assoc]
   congr 1; funext p; exact ih p.1 rem srem p.2
 | sign m k ih =>
  intro rem srem s
  cases rem with
  | zero=>simp [runO,run]
  | succ rem =>
   cases srem with
   | zero=>simp [runO,run]
   | succ srem =>
    simp only [runO,run,bind_assoc]
    congr 1; funext p; exact ih p.1 rem srem p.2
 | other k ih =>
  intro rem srem s
  cases rem with
  | zero=>simp [runO,run]
  | succ rem =>
   simp only [runO,run,bind_assoc,pure_bind]
   congr 1; funext s'; exact ih rem srem s'
theorem runO_snd_le (P : Prm G D) :
  ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D) (p : St G Msg D × Nat),
   p ∈ support (runO P adv rem srem s)→ p.2 ≤ rem:=by
 intro adv
 induction adv with
 | done =>
  intro rem srem s p hp
  simp only [runO,support_pure,Set.mem_singleton_iff] at hp; subst hp; exact Nat.zero_le _
 | hq r m k ih =>
  intro rem srem s p hp
  cases rem with
  | zero=>simp only [runO,support_pure,Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
  | succ rem =>
   simp only [runO,mem_support_bind_iff] at hp
   obtain ⟨q,-,hp⟩:=hp
   exact (ih q.1 rem srem q.2 p hp).trans (Nat.le_succ _)
 | sign m k ih =>
  intro rem srem s p hp
  cases rem with
  | zero=>simp only [runO,support_pure,Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
  | succ rem =>
   cases srem with
   | zero=>simp only [runO,support_pure,Set.mem_singleton_iff] at hp; subst hp; exact Nat.zero_le _
   | succ srem =>
    simp only [runO,mem_support_bind_iff] at hp
    obtain ⟨q,-,hp⟩:=hp
    exact (ih q.1 rem srem q.2 p hp).trans (Nat.le_succ _)
 | other k ih =>
  intro rem srem s p hp
  cases rem with
  | zero=>simp only [runO,support_pure,Set.mem_singleton_iff] at hp; subst hp; exact le_rfl
  | succ rem =>
   simp only [runO,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
   obtain ⟨s',-,q,hq,rfl⟩:=hp
   exact Nat.succ_le_succ (ih rem srem s' q hq)
private theorem swap3' {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a=>B >>= fun b=>X >>= fun x=>f a b x] =
      𝒮[X >>= fun x=>A >>= fun a=>B >>= fun b=>f a b x]:=by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _
private theorem const2' {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _=>B >>= fun _=>Y] = 𝒮[Y]:=by
  rw [evalSPMF_bind_congr' A (fun _ =>
    ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero A (by simp) Y
theorem runO_stream_law (P : Prm G D) {β : Type} :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (nb ne : Nat)
      (F : Core G Msg D × Nat→ β),
      𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist nb >>= fun bR =>
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne >>= fun eR =>
          runO P adv rem srem ⟨c,bR,eR⟩ >>= fun p=>pure (F (p.1.core,p.2))] =
      𝒮[runO P adv rem srem ⟨c,[],[]⟩ >>= fun p=>pure (F (p.1.core,p.2))]:=by
  intro adv
  induction adv with
  | done =>
    intro rem srem c nb ne F
    simp only [runO, pure_bind]; exact const2' _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO,hqStep,bind_assoc]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1=>simp only [pure_bind]; exact ih a rem srem c1 nb ne F
      | early x c1 =>
        simp only [bind_assoc,pure_bind]
        rw [evalSPMF_bind_congr' _ (fun bR => sampleList_pop_law P.dist ne
          (fun p=>runO P (k (some p.1)) rem srem ⟨earlyUpd m x p.1 c1,bR,p.2⟩ >>= fun q =>
            pure (F (q.1.core,q.2))))]
        rw [evalSPMF_bind_bind_swap]
        simp only [popOr,bind_assoc,pure_bind]
        apply evalSPMF_bind_congr'; intro g
        exact ih (some g) rem srem (earlyUpd m x g c1) nb (ne - 1) F
  | sign m k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      cases srem with
      | zero => simp only [runO, pure_bind]; exact const2' _ _ _
      | succ srem =>
        simp only [runO,signStep,bind_assoc]
        rw [swap3']
        apply evalSPMF_bind_congr'; intro pre
        cases pre with
        | fin a c1=>simp only [pure_bind]; exact ih a rem srem c1 nb ne F
        | fresh x c1 =>
          simp only [bind_assoc,pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap
            (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne)
            (popOr P.dist a) (fun eR p =>
              runO P (k (some (x,p.1))) rem srem ⟨freshUpd m x p.1 c1,p.2,eR⟩ >>= fun q =>
                pure (F (q.1.core,q.2))))]
          rw [sampleList_pop_law P.dist nb
            (fun p=>ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist ne >>= fun eR =>
              runO P (k (some (x,p.1))) rem srem ⟨freshUpd m x p.1 c1,p.2,eR⟩ >>= fun q =>
                pure (F (q.1.core,q.2)))]
          simp only [popOr,bind_assoc,pure_bind]
          apply evalSPMF_bind_congr'; intro g
          exact ih (some (x,g)) rem srem (freshUpd m x g c1) (nb - 1) ne F
  | other k ih =>
    intro rem srem c nb ne F
    cases rem with
    | zero => simp only [runO, pure_bind]; exact const2' _ _ _
    | succ rem =>
      simp only [runO,otherStep,bind_assoc,pure_bind]
      rw [swap3']
      apply evalSPMF_bind_congr'; intro b
      exact ih rem srem _ nb ne (fun z=>F (z.1,z.2 + 1))
def detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D × Nat) :=
 runO P adv Q L (initSt [] []) >>= fun p=>pure (p.1.core,p.2)
theorem detGame_eq_detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) :
  detGame P adv Q L=detGameO P adv Q L >>= fun p=>pure p.1:=by
 unfold detGame detGameO
 rw [← runO_fst P adv Q L (initSt [] [])]
 simp only [bind_assoc,pure_bind]
theorem detGameO_eq_blind (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) :
  𝒮[detGameO P adv Q L] =
   𝒮[ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L >>= fun b =>
     ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N >>= fun e =>
     runO P adv Q L (initSt b e) >>= fun p=>pure (p.1.core,p.2)] :=
 (runO_stream_law P adv Q L emptyCore L N (fun z=>z)).symm
noncomputable def phiH (covered : List D→ D→ Prop) (C : List D) (c : Core G Msg D) : ℝ≥0∞ :=
 (c.tag3.map fun e=>ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered C e.2.2)).sum
private theorem hqStep_otherBad (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D) :
   ∀ p ∈ support (hqStep P r m s),p.2.core.otherBad=s.core.otherBad:=by
 intro p hp
 unfold hqStep hqPre at hp
 rw [mem_support_bind_iff] at hp; obtain ⟨pre,hpre,hp⟩:=hp
 rw [mem_support_bind_iff] at hpre; obtain ⟨c1,hc1,hpre⟩:=hpre
 have h1 : c1.otherBad=s.core.otherBad:=(touch_support P m s.core c1 hc1).2.2.2.2.1
 rcases hqLookup_support P r m c1 pre hpre with ⟨a,c2,rfl,-,-,-,-,h2⟩ | ⟨x,rfl,-⟩
 · simp only [support_pure,Set.mem_singleton_iff] at hp; subst hp; exact h2.trans h1
 · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
   obtain ⟨q,-,rfl⟩:=hp; exact h1
private theorem signLookup_otherBad (m : Msg) (c : Core G Msg D) :
  (signLookup m c).core.otherBad=c.otherBad:=by
 unfold signLookup; cases c.mst m <;> rfl
private theorem signStep_otherBad (P : Prm G D) (m : Msg) (s : St G Msg D) :
  ∀ p ∈ support (signStep P m s),p.2.core.otherBad=s.core.otherBad:=by
 intro p hp
 unfold signStep sgPre at hp
 rw [mem_support_bind_iff] at hp; obtain ⟨pre,hpre,hp⟩:=hp
 simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hpre
 obtain ⟨c1,hc1,rfl⟩:=hpre
 have h1 : c1.otherBad=s.core.otherBad:=(touch_support P m s.core c1 hc1).2.2.2.2.1
 have h2:=signLookup_otherBad m c1
 cases hpre : signLookup m c1 with
 | fin a c2 =>
  rw [hpre] at hp h2; simp only [support_pure,Set.mem_singleton_iff] at hp; subst hp; exact h2.trans h1
 | fresh x c2 =>
  rw [hpre] at hp h2; simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  obtain ⟨q,-,rfl⟩:=hp; exact h2.trans h1
private theorem ind_ne_top' (p : Prop) : ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind p ≠ ⊤ :=
 ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one p)
private theorem hqStep_phiH_le (covered : List D→ D→ Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
  (s : St G Msg D) :
  expectedValue (hqStep P r m s) (fun p=>phiH covered C p.2.core) ≤
   phiH covered C s.core + Ycov P covered C:=by
 have h:=hqStep_phi_le covered C P r m s
 have hsupp : ∀ p ∈ support (hqStep P r m s),
   phi covered C p.2.core =
    ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad=true) + phiH covered C p.2.core:=by
  intro p hp; unfold phi phiH; rw [hqStep_otherBad P r m s p hp]
 rw [expectedValue_congr_of_support hsupp,expectedValue_add,ev_const] at h
 change ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad=true) + _ ≤
   (ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad=true) + phiH covered C s.core) + _ at h
 rw [add_assoc] at h
 exact (ENNReal.add_le_add_iff_left (ind_ne_top' _)).mp h
private theorem signStep_phiH_le (covered : List D→ D→ Prop) (C : List D) (P : Prm G D) (m : Msg)
  (s : St G Msg D) :
  expectedValue (signStep P m s) (fun p=>phiH covered C p.2.core) ≤ phiH covered C s.core:=by
 have h:=signStep_phi_le covered C P m s
 have hsupp : ∀ p ∈ support (signStep P m s),
   phi covered C p.2.core =
    ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad=true) + phiH covered C p.2.core:=by
  intro p hp; unfold phi phiH; rw [signStep_otherBad P m s p hp]
 rw [expectedValue_congr_of_support hsupp,expectedValue_add,ev_const] at h
 exact (ENNReal.add_le_add_iff_left (ind_ne_top' _)).mp h
private theorem natsucc_mul' (rem : Nat) (M : ℝ≥0∞) :
  ((rem + 1 : Nat) : ℝ≥0∞) * M=(rem : ℝ≥0∞) * M + M:=by
 push_cast; ring
theorem runO_phiH_le (covered : List D→ D→ Prop) (C : List D) (P : Prm G D) (cc : ℝ≥0∞) :
   ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
     expectedValue (runO P adv rem srem s) (fun p=>phiH covered C p.1.core + cc * (p.2 : ℝ≥0∞)) ≤
       phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C):=by
 intro adv
 induction adv with
 | done =>
   intro rem srem s
   simp only [runO,expectedValue_pure,Nat.cast_zero,mul_zero,add_zero]; exact le_self_add
 | hq r m k ih =>
   intro rem srem s
   cases rem with
   | zero=>simp only [runO,expectedValue_pure,Nat.cast_zero,mul_zero,add_zero]; exact le_self_add
   | succ rem =>
     simp only [runO]; rw [expectedValue_bind]
     calc expectedValue (hqStep P r m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
             (fun q=>phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
         ≤ expectedValue (hqStep P r m s) (fun p=>phiH covered C p.2.core +
             (rem : ℝ≥0∞) * max cc (Ycov P covered C)):=expectedValue_mono _ fun p=>ih p.1 rem srem p.2
       _=expectedValue (hqStep P r m s) (fun p=>phiH covered C p.2.core) +
             (rem : ℝ≥0∞) * max cc (Ycov P covered C):=by rw [expectedValue_add,ev_const]
       _ ≤ (phiH covered C s.core + Ycov P covered C) + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
           add_le_add (hqStep_phiH_le covered C P r m s) le_rfl
       _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C):=by
           rw [natsucc_mul',add_assoc]
           exact add_le_add le_rfl (by rw [add_comm]; exact add_le_add le_rfl (le_max_right _ _))
 | sign m k ih =>
   intro rem srem s
   cases rem with
   | zero=>simp only [runO,expectedValue_pure,Nat.cast_zero,mul_zero,add_zero]; exact le_self_add
   | succ rem =>
     cases srem with
     | zero=>simp only [runO,expectedValue_pure,Nat.cast_zero,mul_zero,add_zero]; exact le_self_add
     | succ srem =>
       simp only [runO]; rw [expectedValue_bind]
       calc expectedValue (signStep P m s) (fun p => expectedValue (runO P (k p.1) rem srem p.2)
               (fun q=>phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
           ≤ expectedValue (signStep P m s) (fun p=>phiH covered C p.2.core +
               (rem : ℝ≥0∞) * max cc (Ycov P covered C)):=expectedValue_mono _ fun p=>ih p.1 rem srem p.2
         _=expectedValue (signStep P m s) (fun p=>phiH covered C p.2.core) +
               (rem : ℝ≥0∞) * max cc (Ycov P covered C):=by rw [expectedValue_add,ev_const]
         _ ≤ phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
             add_le_add (signStep_phiH_le covered C P m s) le_rfl
         _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C):=by
             rw [natsucc_mul']; exact add_le_add le_rfl le_self_add
 | other k ih =>
   intro rem srem s
   cases rem with
   | zero=>simp only [runO,expectedValue_pure,Nat.cast_zero,mul_zero,add_zero]; exact le_self_add
   | succ rem =>
     simp only [runO]; rw [expectedValue_bind]
     have hstep : ∀ s1 ∈ support (otherStep P s),
         expectedValue (runO P k rem srem s1 >>= fun p=>pure (p.1,p.2 + 1))
           (fun q=>phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) ≤
         phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc:=by
       intro s1 hs1
       have hphi : phiH covered C s1.core=phiH covered C s.core:=by
         unfold otherStep at hs1
         simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hs1
         obtain ⟨b,-,rfl⟩:=hs1; rfl
       rw [expectedValue_bind]; simp only [expectedValue_pure]
       calc expectedValue (runO P k rem srem s1)
             (fun q=>phiH covered C q.1.core + cc * ((q.2 + 1 : Nat) : ℝ≥0∞))
           = expectedValue (runO P k rem srem s1)
               (fun q=>(phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) + cc):=by
             congr 1; funext q; push_cast; ring
         _=expectedValue (runO P k rem srem s1)
               (fun q=>phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)) + cc:=by
             rw [expectedValue_add,ev_const]
         _ ≤ phiH covered C s1.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc :=
             add_le_add (ih rem srem s1) le_rfl
         _=_:=by rw [hphi]
     calc expectedValue (otherStep P s) (fun s1 =>
             expectedValue (runO P k rem srem s1 >>= fun p=>pure (p.1,p.2 + 1))
               (fun q=>phiH covered C q.1.core + cc * (q.2 : ℝ≥0∞)))
         ≤ phiH covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) + cc :=
           expectedValue_le_of_support hstep
       _ ≤ phiH covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C):=by
           rw [natsucc_mul',add_assoc]
           exact add_le_add le_rfl (add_le_add le_rfl (le_max_left _ _))
def detBadH (covered : List D→ D→ Prop) (c : Core G Msg D) : Prop :=
 ∃ e ∈ advSeen c,¬ isHonestSig c e.1 e.2.1 e.2.2∧covered c.sd e.2.2
noncomputable def r97Cost (P : Prm G D) (covered : List D→ D→ Prop) (cc : ℝ≥0∞)
  (adv : Adv G Msg D) (Q L : Nat) : ℝ≥0∞ :=
 Pr[detBadH covered | detGame P adv Q L] +
  cc * expectedValue (detGameO P adv Q L) (fun p=>(p.2 : ℝ≥0∞))
theorem detBadH_imp (covered : List D→ D→ Prop)
   (hmono : ∀ (l1 l2 : List D) (g : D),(∀ y ∈ l1,y ∈ l2)→ covered l1 g→ covered l2 g)
   {base0 early0 : List D} {srem : Nat} {s : St G Msg D} (hI : Inv base0 early0 srem s)
   (hK : s.core.early.length ≤ early0.length) (hbad : detBadH covered s.core) :
   (∃ e ∈ s.core.tag3,covered (base0 ++ early0) e.2.2) ∨
     ∃ k,k < s.core.early.length∧Xk covered base0 early0 k:=by
 let s' : St G Msg D := ⟨{ s.core with otherBad := false }, s.bRest, s.eRest⟩
 have hI' : Inv base0 early0 srem s' :=
   ⟨⟨hI.core.hsd,hI.core.hmst,hI.core.hrev⟩,hI.hbase,hI.hsrem,hI.hrest,hI.hval⟩
 rcases detBad_imp covered hmono hI' hK (Or.inr hbad) with h | h | h
 · exact absurd h (by simp [s'])
 · exact Or.inl h
 · exact Or.inr h
theorem detGame_badH_le_avg (P : Prm G D) (covered : List D→ D→ Prop)
   (hmono : ∀ (l1 l2 : List D) (g : D),(∀ y ∈ l1,y ∈ l2)→ covered l1 g→ covered l2 g)
   (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
   r97Cost P covered cc adv Q L ≤
     (Q : ℝ≥0∞) * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
         (fun t=>max cc (Ycov P covered t)) +
       Pr[fun c=>N < c.early.length | detGame P adv Q L] +
       (θ * expectedValue (detGame P adv Q L) (fun c=>(c.early.length : ℝ≥0∞) ^ 2) +
         θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
           (fun t=>cov P covered t ^ 2)):=by
 classical
 unfold r97Cost
 have hJ:=detGame_eq_blind P adv Q L N
 have hPr : ∀ q : Core G Msg D→ Prop,Pr[q | detGame P adv Q L] =
     expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         Pr[fun s=>q s.core | run P adv Q L (initSt b e)])):=by
   intro q
   rw [probEvent_eq_ev_ind,ev_congr_S hJ,expectedValue_bind]
   apply congrArg; funext b; rw [expectedValue_bind]
   apply congrArg; funext e; rw [expectedValue_bind,probEvent_eq_ev_ind]
   apply congrArg; funext s; rw [expectedValue_pure]
 have hEv : ∀ F : Core G Msg D→ ℝ≥0∞,expectedValue (detGame P adv Q L) F =
     expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         expectedValue (run P adv Q L (initSt b e)) (fun s=>F s.core))):=by
   intro F
   rw [ev_congr_S hJ,expectedValue_bind]
   apply congrArg; funext b; rw [expectedValue_bind]
   apply congrArg; funext e; rw [expectedValue_bind]
   apply congrArg; funext s; rw [expectedValue_pure]
 have hN : expectedValue (detGameO P adv Q L) (fun p=>(p.2 : ℝ≥0∞)) =
     expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)))):=by
   rw [ev_congr_S (detGameO_eq_blind P adv Q L N),expectedValue_bind]
   apply congrArg; funext b; rw [expectedValue_bind]
   apply congrArg; funext e; rw [expectedValue_bind]
   apply congrArg; funext p; rw [expectedValue_pure]
 rw [hPr (detBadH covered),hPr (fun c=>N < c.early.length),hEv,hN]
 have hcomb : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         Pr[fun s=>detBadH covered s.core | run P adv Q L (initSt b e)])) +
     cc * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)))) =
     expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         Pr[fun s=>detBadH covered s.core | run P adv Q L (initSt b e)] +
           cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)))):=by
   rw [← ev_const_mul,← expectedValue_add]
   apply congrArg; funext b; rw [← ev_const_mul,← expectedValue_add]
 rw [hcomb]
 let F : List D → List D → ℝ≥0∞ := fun b e =>
   (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) +
     Pr[fun s=>N < s.core.early.length | run P adv Q L (initSt b e)] +
     ∑ k ∈ Finset.range N,fK P adv Q L k b e *
       ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k)
 have hper : ∀ b ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L),
     ∀ e ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N),
     Pr[fun s=>detBadH covered s.core | run P adv Q L (initSt b e)] +
       cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)) ≤ F b e:=by
   intro b hb e he
   have hbl : b.length=L:=sampleList_length_of_mem P.dist L b hb
   let A : St G Msg D → Prop := fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2
   let Bv : St G Msg D→ Prop:=fun s=>N < s.core.early.length
   let Cv : St G Msg D → Prop := fun s =>
     ∃ k,k < N∧(k < s.core.early.length∧XkT covered L (b ++ e) k)
   have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)),detBadH covered s.core→
       (A s∨Bv s)∨Cv s:=by
     intro s hs hbad
     obtain ⟨srem',hI⟩:=run_inv P b e adv Q L (initSt b e) (inv_init b e L (by omega)) s hs
     by_cases hK : s.core.early.length ≤ e.length
     · rcases detBadH_imp covered hmono hI hK hbad with h1 | ⟨k,hk,hX⟩
       · exact Or.inl (Or.inl h1)
       · have hel : e.length=N:=sampleList_length_of_mem P.dist N e he
         refine Or.inr ⟨k,by omega,hk,?_⟩
         rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
     · have hel : e.length=N:=sampleList_length_of_mem P.dist N e he
       exact Or.inl (Or.inr (by simp only [Bv]; omega))
   have hA : Pr[A | run P adv Q L (initSt b e)] ≤
       expectedValue (runO P adv Q L (initSt b e)) (fun p=>phiH covered (b ++ e) p.1.core):=by
     calc Pr[A | run P adv Q L (initSt b e)]
         ≤ expectedValue (run P adv Q L (initSt b e)) (fun s=>phiH covered (b ++ e) s.core):=by
           apply probEvent_le_ev_ind'; intro s _ hA'
           obtain ⟨e',he',hc⟩:=hA'
           exact one_le_sum_of_mem'
             (f:=fun x : G × Msg × D=>ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered (b ++ e) x.2.2))
             he' (by simp only [ind_of hc, le_refl])
       _=expectedValue (runO P adv Q L (initSt b e)) (fun p=>phiH covered (b ++ e) p.1.core):=by
           rw [← runO_fst P adv Q L (initSt b e),expectedValue_bind]; simp only [expectedValue_pure]
   have hpot : expectedValue (runO P adv Q L (initSt b e)) (fun p=>phiH covered (b ++ e) p.1.core) +
       cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)) ≤
       (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)):=by
     rw [← ev_const_mul,← expectedValue_add]
     refine (runO_phiH_le covered (b ++ e) P cc adv Q L (initSt b e)).trans (le_of_eq ?_)
     simp [phiH,initSt,emptyCore]
   have hC : Pr[Cv | run P adv Q L (initSt b e)] ≤
       ∑ k ∈ Finset.range N,fK P adv Q L k b e *
         ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k):=by
     calc Pr[Cv | run P adv Q L (initSt b e)]
         ≤ ∑ k ∈ Finset.range N,Pr[fun s=>k < s.core.early.length∧XkT covered L (b ++ e) k |
             run P adv Q L (initSt b e)] :=
           probEvent_exists_range_le' _
             (fun k (s : St G Msg D)=>k < s.core.early.length∧XkT covered L (b ++ e) k) N
       _ ≤ ∑ k ∈ Finset.range N,fK P adv Q L k b e *
             ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k):=by
           apply Finset.sum_le_sum; intro k _
           by_cases hX : XkT covered L (b ++ e) k
           · rw [ind_of hX,mul_one]; exact probEvent_mono fun s _ h=>h.1
           · rw [ind_of_not hX,mul_zero,nonpos_iff_eq_zero,probEvent_eq_zero_iff]
             intro s _ h; exact hX h.2
   calc Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
         cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞))
       ≤ ((Pr[A | run P adv Q L (initSt b e)] + Pr[Bv | run P adv Q L (initSt b e)]) +
           Pr[Cv | run P adv Q L (initSt b e)]) +
         cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)):=by
         refine add_le_add ?_ le_rfl
         exact (probEvent_mono hincl).trans
           ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl))
     _=(Pr[A | run P adv Q L (initSt b e)] +
           cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞))) +
         Pr[Bv | run P adv Q L (initSt b e)] + Pr[Cv | run P adv Q L (initSt b e)]:=by ring
     _ ≤ F b e:=add_le_add (add_le_add ((add_le_add hA le_rfl).trans hpot) le_rfl) hC
 have hstep : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         Pr[fun s=>detBadH covered s.core | run P adv Q L (initSt b e)] +
           cc * expectedValue (runO P adv Q L (initSt b e)) (fun p=>(p.2 : ℝ≥0∞)))) ≤
     expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e=>F b e)):=by
   apply expectedValue_mono_of_support; intro b hb
   exact expectedValue_mono_of_support fun e he=>hper b hb e he
 refine hstep.trans ?_
 have hsplit : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e=>F b e)) =
     (Q : ℝ≥0∞) * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
       (fun t=>max cc (Ycov P covered t)) +
     expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         Pr[fun s=>N < s.core.early.length | run P adv Q L (initSt b e)])) +
     ∑ k ∈ Finset.range N,expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
       (fun t=>fK P adv Q L k (t.take L) (t.drop L) *
         ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k)):=by
   have e1 : ∀ b,expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e=>F b e) =
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
         (fun e=>(Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e))) +
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
         (fun e=>Pr[fun s=>N < s.core.early.length | run P adv Q L (initSt b e)]) +
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
         (fun e => ∑ k ∈ Finset.range N,fK P adv Q L k b e *
           ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k)):=by
     intro b; rw [← expectedValue_add,← expectedValue_add]
   simp_rw [e1]; rw [expectedValue_add,expectedValue_add]
   congr 1; congr 1
   · rw [ev_cat P L N (fun t=>(Q : ℝ≥0∞) * max cc (Ycov P covered t)),ev_const_mul]
   · simp_rw [expectedValue_finset_sum']
     refine Finset.sum_congr rfl fun k _ => ?_
     rw [ev_cat2 P L N (fun b e=>fK P adv Q L k b e *
       ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k))]
     apply expectedValue_congr_of_support; intro t _; rw [List.take_append_drop]
 rw [hsplit]
 have hC : ∑ k ∈ Finset.range N,
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
         (fun t=>fK P adv Q L k (t.take L) (t.drop L) *
           ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k)) ≤
     θ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
       expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
         expectedValue (run P adv Q L (initSt b e)) (fun s=>(s.core.early.length : ℝ≥0∞) ^ 2))) +
     θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
       (fun t=>cov P covered t ^ 2):=by
   calc ∑ k ∈ Finset.range N,
         expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
           (fun t=>fK P adv Q L k (t.take L) (t.drop L) *
             ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k))
       ≤ ∑ k ∈ Finset.range N,
         expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
           (fun t=>fK P adv Q L k (t.take L) (t.drop L) * cov P covered t):=by
         apply Finset.sum_le_sum; intro k hk
         exact ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
     _=expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
           expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
             (∑ k ∈ Finset.range N,fK P adv Q L k b e) * cov P covered (b ++ e))):=by
         rw [ev_cat2 P L N (fun b e=>(∑ k ∈ Finset.range N,fK P adv Q L k b e) * cov P covered (b ++ e)),
           ← expectedValue_finset_sum']
         apply expectedValue_congr_of_support; intro t _
         rw [Finset.sum_mul,List.take_append_drop]
     _ ≤ expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
           expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
             θ * expectedValue (run P adv Q L (initSt b e)) (fun s=>(s.core.early.length : ℝ≥0∞) ^ 2) +
               θ⁻¹ * cov P covered (b ++ e) ^ 2)):=by
         apply expectedValue_mono; intro b; apply expectedValue_mono; intro e
         calc (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)
             ≤ expectedValue (run P adv Q L (initSt b e)) (fun s=>(s.core.early.length : ℝ≥0∞)) *
                 cov P covered (b ++ e) := mul_le_mul' (sum_fK_le P adv Q L N b e) le_rfl
           _=expectedValue (run P adv Q L (initSt b e))
                 (fun s=>(s.core.early.length : ℝ≥0∞) * cov P covered (b ++ e)) :=
               (expectedValue_mul_const _ _ _).symm
           _ ≤ expectedValue (run P adv Q L (initSt b e))
                 (fun s => θ * (s.core.early.length : ℝ≥0∞) ^ 2 + θ⁻¹ * cov P covered (b ++ e) ^ 2) :=
               expectedValue_mono _ fun x=>mul_le_amgm _ _ θ hθ0 hθt
           _=_:=by rw [expectedValue_add,ev_const_mul,ev_const]
     _=_:=by
         rw [show (fun b=>expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
               θ * expectedValue (run P adv Q L (initSt b e)) (fun s=>(s.core.early.length : ℝ≥0∞) ^ 2) +
                 θ⁻¹ * cov P covered (b ++ e) ^ 2)) =
             (fun b => θ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
               expectedValue (run P adv Q L (initSt b e)) (fun s=>(s.core.early.length : ℝ≥0∞) ^ 2)) +
               θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                 cov P covered (b ++ e) ^ 2)) by
             funext b; rw [expectedValue_add,ev_const_mul,ev_const_mul]]
         rw [expectedValue_add,ev_const_mul,ev_const_mul,ev_cat P L N (fun t=>cov P covered t ^ 2)]
 exact add_le_add le_rfl hC
theorem r97Cost_le_two_of_mul_le_one (P : Prm G D) (covered : List D→ D→ Prop)
   (adv : Adv G Msg D) {cc : ℝ≥0∞} {Q L : Nat} (hccQ : cc * (Q : ℝ≥0∞) ≤ 1) :
   r97Cost P covered cc adv Q L ≤ 2:=by
 unfold r97Cost
 have h1 : Pr[detBadH covered | detGame P adv Q L] ≤ 1:=probEvent_le_one
 have h2 : expectedValue (detGameO P adv Q L) (fun p=>(p.2 : ℝ≥0∞)) ≤ (Q : ℝ≥0∞):=by
   have hsupp : ∀ p ∈ support (detGameO P adv Q L),(p.2 : ℝ≥0∞) ≤ (Q : ℝ≥0∞):=by
     intro p hp
     unfold detGameO at hp
     simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
     obtain ⟨q,hq,rfl⟩:=hp
     exact_mod_cast runO_snd_le P adv Q L (initSt [] []) q hq
   calc expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))
       ≤ expectedValue (detGameO P adv Q L) (fun _=>(Q : ℝ≥0∞)):=expectedValue_mono_of_support hsupp
     _=(Q : ℝ≥0∞):=ev_const _ _
 calc Pr[detBadH covered | detGame P adv Q L] +
       cc * expectedValue (detGameO P adv Q L) (fun p=>(p.2 : ℝ≥0∞))
     ≤ 1 + cc * (Q : ℝ≥0∞) := add_le_add h1 (mul_le_mul' le_rfl h2)
   _ ≤ 1 + 1:=add_le_add le_rfl hccQ
   _=2:=by norm_num
end RefinedCost
theorem exp_w_le_r97 : Real.exp (1 / 2048 - (1 / 2048) ^ 2 / 2) ≤ 1 + 1 / 2048:=by
 set x : ℝ := 1 / 2048 - (1 / 2048) ^ 2 / 2 with hx
 have hx0 : 0 ≤ x:=by rw [hx]; norm_num
 have hx1 : |x| ≤ 1:=by rw [abs_of_nonneg hx0,hx]; norm_num
 have hb:=Real.exp_bound hx1 (n:=3) (by norm_num)
 have hb' := (abs_sub_le_iff.mp hb).1
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,abs_of_nonneg hx0] at hb'
 norm_num at hb'
 rw [hx]; norm_num; linarith
theorem cap_ratio_le_r97 (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
   (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2048)) ^ (EARLY_CAP + 1) ≤
     ENNReal.ofReal (Real.exp (-255)):=by
 set qr:=q.toReal with hqr
 have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
 have hqr0 : 0 ≤ qr:=ENNReal.toReal_nonneg
 have hQqr : (Q : ℝ) * qr ≤ 2 ^ 31:=by
   have h:=ENNReal.toReal_mono (by norm_num) hQq
   rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h
   simpa using h
 set n : ℕ := EARLY_CAP + 1 with hn
 have hnum : (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q=ENNReal.ofReal ((1 + qr / 2048) ^ Q):=by
   rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
     ← ENNReal.ofReal_add (by norm_num) (by positivity),← ENNReal.ofReal_pow (by positivity)]
   congr 2; ring
 have hnum_le : (1 + qr / 2048) ^ Q ≤ Real.exp (2 ^ 20):=by
   calc (1 + qr / 2048) ^ Q ≤ Real.exp (qr / 2048) ^ Q := by
         refine pow_le_pow_left₀ (by positivity) ?_ Q
         linarith [Real.add_one_le_exp (qr / 2048)]
     _=Real.exp (Q * (qr / 2048)):=by rw [← Real.exp_nat_mul]
     _ ≤ Real.exp (2 ^ 20):=by apply Real.exp_le_exp.mpr; nlinarith
 have hden : (1 + ENNReal.ofReal (1 / 2048)) ^ n=ENNReal.ofReal ((1 + 1 / 2048) ^ n):=by
   rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
     ← ENNReal.ofReal_pow (by norm_num)]
 have hden_ge : Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) ≤ (1 + 1 / 2048) ^ n:=by
   rw [Real.exp_nat_mul]
   exact pow_le_pow_left₀ (Real.exp_pos _).le exp_w_le_r97 n
 have hdpos : 0 < ((1 : ℝ) + 1 / 2048) ^ n:=by positivity
 rw [hnum,hden,← ENNReal.ofReal_div_of_pos hdpos]
 apply ENNReal.ofReal_le_ofReal
 calc (1 + qr / 2048) ^ Q / (1 + 1 / 2048) ^ n
     ≤ Real.exp (2 ^ 20) / Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) :=
       div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
   _=Real.exp (2 ^ 20 - n * (1 / 2048 - (1 / 2048) ^ 2 / 2)):=by rw [Real.exp_sub]
   _ ≤ Real.exp (-255):=by
       apply Real.exp_le_exp.mpr
       rw [hn]; unfold EARLY_CAP; push_cast; norm_num
theorem tail_cap_le_r97 {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    Pr[fun x=>EARLY_CAP < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 2048)) ENNReal.ofReal_ne_top EARLY_CAP).trans
    (cap_ratio_le_r97 Q q hq hQq)
theorem detFMHyp_r97 {D : Type} (P : Prm (ZMod (2 ^ 97)) D)
    (hline : ∀ r i,P.line r i=r + (i : ZMod (2 ^ 97)))
    (hr0 : ∀ r,Pr[= r | P.r0Dist]=((2 : ℝ≥0∞) ^ 97)⁻¹)
    (adv : Adv (ZMod (2 ^ 97)) ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) :
    DetFMHyp P adv Q L ((2 - P.accProb) / 2 ^ 97) ∧
      (2 - P.accProb) / 2 ^ 97 ≠ ⊤ ∧
      (2 - P.accProb) / 2 ^ 97 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ ∧
      (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 97) ≤ 2 ^ 31:=by
  have hcardN : Fintype.card (ZMod (2 ^ 97))=2 ^ 97:=ZMod.card _
  have hcard : (Fintype.card (ZMod (2 ^ 97)) : ℝ≥0∞)=2 ^ 97:=by
    rw [hcardN,Nat.cast_pow,Nat.cast_ofNat]
  have hq_le : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 97 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
    calc (2 - P.accProb) / (2 : ℝ≥0∞) ^ 97
        ≤ 2 / (2 : ℝ≥0∞) ^ 97:=ENNReal.div_le_div_right tsub_le_self _
      _=((2 : ℝ≥0∞) ^ 96)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 97 = 2 * 2 ^ 96 by rw [← pow_succ'],
            ENNReal.div_eq_inv_mul,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹),mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  have hq_top : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 97 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hq_le
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 97) ≤ 2 ^ 31:=by
    calc (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 97)
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 96)⁻¹ := mul_le_mul' (by exact_mod_cast hQ) hq_le
      _=2 ^ 31:=by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 31 * 2 ^ 96 by rw [← pow_add],
            mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by simp),mul_one]
  refine ⟨?_,hq_top,hq_le,hQq⟩
  have hFM:=detFMHyp_of_adaptiveEarlyHit P (1 : ZMod (2 ^ 97))
    (fun r i=>by simpa using hline r i)
    (fun r=>by rw [hr0 r,hcard]) adv Q L
  rwa [hcard] at hFM
end ShrincsGolfCandidate.S2795.Cost
end
section
namespace A156.R97Bridge
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795 (EARLY_CAP)
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal
def saltEquiv : BitVec 97 ≃+ ZMod (2 ^ 97) where
 toFun r:=(r.toNat : ZMod (2 ^ 97))
 invFun z:=BitVec.ofNat 97 z.val
 left_inv r:=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt]
 right_inv z:=by
  apply ZMod.val_injective
  simp only [ZMod.val_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt z.val_lt]
 map_add' x y := by
  rw [BitVec.toNat_add,ZMod.natCast_mod,Nat.cast_add]
theorem salt_line_compat (r : BitVec 97) (i : ℕ) :
  saltEquiv (r + BitVec.ofNat 97 i)=saltEquiv r + (i : ZMod (2 ^ 97)):=by
 rw [map_add]
 congr 1
 change ((BitVec.ofNat 97 i).toNat : ZMod (2 ^ 97))=(i : ZMod (2 ^ 97))
 rw [BitVec.toNat_ofNat,ZMod.natCast_mod]
abbrev A156_S : ℕ := 380688
abbrev A156_LIFETIME : ℕ := 2 ^ 40
abbrev A156_FULL_PAD : ℕ := 1101660160000
def a156SignCap (Q : ℕ) : ℕ := min A156_LIFETIME (Q / A156_S - 1)
def a156EarlyCap (Q : ℕ) : ℕ :=
 if Q ≤ 2 ^ 23 then 4
 else if Q ≤ A156_S * A156_LIFETIME then 9
 else EARLY_CAP
def a156PadLen (Q : ℕ) : ℕ := a156SignCap Q + a156EarlyCap Q
def a156ThE (Q : ℕ) : ℕ := if Q ≤ 2 ^ 96 then 52 else 101
theorem a156PadLen_small_le {Q : ℕ} (hlo : A156_S ≤ Q) (hhi : Q ≤ A156_S * A156_LIFETIME) :
    a156PadLen Q ≤ 4 * Q / A156_S:=by
  unfold a156PadLen a156SignCap a156EarlyCap
  dsimp only [A156_S,A156_LIFETIME] at hlo hhi ⊢
  by_cases h1 : Q ≤ 2 ^ 23
  · rw [if_pos h1]; omega
  · rw [if_neg h1,if_pos hhi]; omega
theorem a156PadLen_le_full (Q : ℕ) : a156PadLen Q ≤ A156_FULL_PAD:=by
 unfold a156PadLen a156SignCap a156EarlyCap EARLY_CAP
 dsimp only [A156_S,A156_LIFETIME,A156_FULL_PAD]
 split_ifs <;> omega
def a156StrikeQ : ℚ := (128 / 160 + 1 / 2 ^ 52) / 2 ^ 127
noncomputable def ofQ (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)
noncomputable def a156Strike : ℝ≥0∞ := ofQ a156StrikeQ
theorem ofQ_mono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b :=
  ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem ofQ_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b)=ofQ a + ofQ b:=by
  unfold ofQ; rw [Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem ofQ_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b)=ofQ a * ofQ b:=by
  unfold ofQ; rw [Rat.cast_mul,ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem ofQ_nat (n : ℕ) : ofQ n=n:=by
 unfold ofQ; rw [Rat.cast_natCast,ENNReal.ofReal_natCast]
theorem ofQ_pow_inv (n : ℕ) : ofQ (1 / 2 ^ n)=((2 : ℝ≥0∞) ^ n)⁻¹ := by
 unfold ofQ
 rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,one_div,
  ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
theorem a156Strike_mul_Q_le_one {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
    a156Strike * (Q : ℝ≥0∞) ≤ 1:=by
  have h1 : (1 : ℝ≥0∞)=ofQ 1:=by unfold ofQ; simp
  rw [← ofQ_nat Q,h1]; unfold a156Strike
  rw [← ofQ_mul (by unfold a156StrikeQ; positivity)]
  apply ofQ_mono
  have hQ' : (Q : ℚ) ≤ 2 ^ 127 := by exact_mod_cast hQ
  have h0 : (0 : ℚ) ≤ a156StrikeQ:=by unfold a156StrikeQ; positivity
  calc a156StrikeQ * (Q : ℚ) ≤ a156StrikeQ * 2 ^ 127 := mul_le_mul_of_nonneg_left hQ' h0
    _ ≤ 1:=by unfold a156StrikeQ; norm_num
theorem tail_le_of_FM_choose {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (N : ℕ) :
    Pr[fun x=>N < K x | mx] ≤ (Q.choose (N + 1) : ℝ≥0∞) * q ^ (N + 1):=by
  classical
  refine le_trans ?_ (h (N + 1))
  rw [← expectedValue_ite_one]
  apply expectedValue_mono; intro x
  split_ifs with hx
  · exact_mod_cast Nat.choose_pos (show N + 1 ≤ K x by omega)
  · exact bot_le
private theorem choose_mul_pow_le_div_fact (Q k : ℕ) (q : ℝ≥0∞) :
  (Q.choose k : ℝ≥0∞) * q ^ k ≤ ((Q : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)) * q ^ k:=by
 refine mul_le_mul' ?_ le_rfl
 have hf0 : (k.factorial : ℝ≥0∞) ≠ 0:=by exact_mod_cast (Nat.factorial_pos k).ne'
 have hft : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
 rw [ENNReal.le_div_iff_mul_le (Or.inl hf0) (Or.inl hft)]
 have hnat : Q.choose k * k.factorial ≤ Q ^ k:=by
  rw [Nat.mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow Q k
 exact_mod_cast hnat
private theorem regime1_arith {Q : ℕ} (hQ : Q ≤ 2 ^ 23) :
    ((Q : ℝ≥0∞) ^ 5 / ((5 : ℕ).factorial : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 5 ≤
      ((2 : ℝ≥0∞) ^ 367)⁻¹ := by
  have hle : (Q : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 23:=by exact_mod_cast hQ
  have h1 : ((Q : ℝ≥0∞) ^ 5 / ((5 : ℕ).factorial : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 5 ≤
      (((2 : ℝ≥0∞) ^ 23) ^ 5 / ((5 : ℕ).factorial : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 5 :=
    mul_le_mul' (ENNReal.div_le_div_right (pow_le_pow_left' hle 5) _) le_rfl
  refine h1.trans ?_
  rw [← ofQ_pow_inv 367]
  have hEq : (((2 : ℝ≥0∞) ^ 23) ^ 5 / ((5 : ℕ).factorial : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 5 =
      ofQ (((2 : ℚ) ^ 23) ^ 5 / ((5 : ℕ).factorial : ℚ) * (1 / 2 ^ 96) ^ 5):=by
    unfold ofQ
    rw [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,Rat.cast_pow,
      Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity),one_div,ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
  rw [hEq]
  exact ofQ_mono (by norm_num [Nat.factorial])
private theorem regime2_arith {Q : ℕ} (hQ : Q ≤ A156_S * A156_LIFETIME) :
    ((Q : ℝ≥0∞) ^ 10 / ((10 : ℕ).factorial : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 10 ≤
      ((2 : ℝ≥0∞) ^ 367)⁻¹ := by
  have hle : (Q : ℝ≥0∞) ≤ ((A156_S * A156_LIFETIME : ℕ) : ℝ≥0∞):=by exact_mod_cast hQ
  have h1 : ((Q : ℝ≥0∞) ^ 10 / ((10 : ℕ).factorial : ℝ≥0∞)) * (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 10 ≤
      ((((A156_S * A156_LIFETIME : ℕ) : ℝ≥0∞) ^ 10) / ((10 : ℕ).factorial : ℝ≥0∞)) *
        (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 10 :=
    mul_le_mul' (ENNReal.div_le_div_right (pow_le_pow_left' hle 10) _) le_rfl
  refine h1.trans ?_
  rw [← ofQ_pow_inv 367]
  have hEq : ((((A156_S * A156_LIFETIME : ℕ) : ℝ≥0∞) ^ 10) / ((10 : ℕ).factorial : ℝ≥0∞)) *
        (((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 10 =
      ofQ ((((A156_S * A156_LIFETIME : ℕ) : ℚ) ^ 10) / ((10 : ℕ).factorial : ℚ) * (1 / 2 ^ 96) ^ 10):=by
    unfold ofQ
    rw [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,
      Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast,Rat.cast_natCast,Rat.cast_ofNat,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),
      one_div,ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [hEq]
  exact ofQ_mono (by unfold A156_S A156_LIFETIME; norm_num [Nat.factorial])
theorem a156_early_tail_le {D : Type} (P : Prm (ZMod (2 ^ 97)) D)
    (hline : ∀ r i,P.line r i=r + (i : ZMod (2 ^ 97)))
    (hr0 : ∀ r,Pr[= r | P.r0Dist]=((2 : ℝ≥0∞) ^ 97)⁻¹)
    (adv : Adv (ZMod (2 ^ 97)) Message D) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (L : ℕ) :
    Pr[fun c=>a156EarlyCap Q < c.early.length | detGame P adv Q L] ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹ := by
  obtain ⟨hFM,hqt,hqle,hQq⟩:=detFMHyp_r97 P hline hr0 adv Q L hQ
  unfold a156EarlyCap
  split_ifs with h1 h2
  · refine (tail_le_of_FM_choose hFM 4).trans ?_
    refine (choose_mul_pow_le_div_fact Q 5 _).trans ?_
    exact (mul_le_mul' le_rfl (pow_le_pow_left' hqle 5)).trans (regime1_arith h1)
  · refine (tail_le_of_FM_choose hFM 9).trans ?_
    refine (choose_mul_pow_le_div_fact Q 10 _).trans ?_
    exact (mul_le_mul' le_rfl (pow_le_pow_left' hqle 10)).trans (regime2_arith h2)
  · exact (tail_cap_le_r97 hFM hqt hQq).trans ofReal_exp_neg255_le
theorem a156_r97Cost_le {D : Type} (P : Prm (ZMod (2 ^ 97)) D) (covered : List D→ D→ Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D),(∀ y ∈ l1,y ∈ l2)→ covered l1 g→ covered l2 g)
    (hline : ∀ r i,P.line r i=r + (i : ZMod (2 ^ 97)))
    (hr0 : ∀ r,Pr[= r | P.r0Dist]=((2 : ℝ≥0∞) ^ 97)⁻¹)
    (adv : Adv (ZMod (2 ^ 97)) Message D) {Q : ℕ} (hQ : Q ≤ 2 ^ 127)
    {B m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P covered (a156SignCap Q) (a156EarlyCap Q) a156Strike B)
    (hC2 : Cov2Hyp P covered (a156SignCap Q) (a156EarlyCap Q) m₂) :
    r97Cost P covered a156Strike adv Q (a156SignCap Q) ≤
      (Q : ℝ≥0∞) * B + ((2 : ℝ≥0∞) ^ 367)⁻¹ +
        (((2 : ℝ≥0∞) ^ a156ThE Q)⁻¹ *
            ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          ((2 : ℝ≥0∞) ^ a156ThE Q) * m₂):=by
  obtain ⟨hFM,-,hqle,-⟩:=detFMHyp_r97 P hline hr0 adv Q (a156SignCap Q) hQ
  have hθ0 : ((2 : ℝ≥0∞) ^ a156ThE Q)⁻¹ ≠ 0:=ENNReal.inv_ne_zero.mpr (by simp)
  have hθt : ((2 : ℝ≥0∞) ^ a156ThE Q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  refine (detGame_badH_le_avg P covered hmono adv Q (a156SignCap Q) (a156EarlyCap Q)
    a156Strike ((2 : ℝ≥0∞) ^ a156ThE Q)⁻¹ hθ0 hθt).trans ?_
  rw [inv_inv]
  have hsq : expectedValue (detGame P adv Q (a156SignCap Q)) (fun c=>(c.early.length : ℝ≥0∞) ^ 2) ≤
      (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2 :=
    (ev_sq_le_of_FM hFM).trans (add_le_add (mul_le_mul' le_rfl hqle)
      (pow_le_pow_left' (mul_le_mul' le_rfl hqle) 2))
  exact add_le_add
    (add_le_add (mul_le_mul' le_rfl hMF) (a156_early_tail_le P hline hr0 adv hQ (a156SignCap Q)))
    (add_le_add (mul_le_mul' le_rfl hsq) (mul_le_mul' le_rfl hC2))
def a156Fs (beta : ℕ) (M : ℚ) : ℚ :=
 1 / 1048576 + 1 / (2 ^ 240 * (A156_S : ℚ)) + (2 ^ 181 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * M
def a156Fl (M : ℚ) : ℚ :=
 (1 + 2 ^ 31 : ℚ) / 2 ^ 70 + 1 / 2 ^ 336 + (2 ^ 132 : ℚ) * M
theorem a156_outer_fee_le {Q beta : ℕ} (hlo : A156_S ≤ Q) (hhi : Q ≤ 2 ^ 127)
    (hbeta : A156_FULL_PAD ≤ 4 * beta * A156_LIFETIME) {M : ℚ} (hM : 0 ≤ M)
    {m₂ : ℝ≥0∞}
    (hm2_small : Q ≤ A156_S * A156_LIFETIME→
      m₂ ≤ ofQ (((beta : ℚ) * (a156PadLen Q : ℚ) / (A156_FULL_PAD : ℚ)) * M))
    (hm2_full : m₂ ≤ ofQ M) :
    ((2 : ℝ≥0∞) ^ 367)⁻¹ +
        (((2 : ℝ≥0∞) ^ a156ThE Q)⁻¹ *
            ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          ((2 : ℝ≥0∞) ^ a156ThE Q) * m₂) ≤
      (Q : ℝ≥0∞) * ofQ (max (a156Fs beta M) (a156Fl M) / 2 ^ 127):=by
  have hQpos : (0 : ℚ) < (Q : ℚ):=by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < A156_S) hlo)
  have hSpos : (0 : ℚ) < (A156_S : ℚ):=by unfold A156_S; norm_num
  have hLDpos : (0 : ℚ) < (A156_FULL_PAD : ℚ):=by unfold A156_FULL_PAD; norm_num
  by_cases h96 : Q ≤ 2 ^ 96
  · have hm2Q : m₂ ≤ ofQ ((4 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * (Q : ℚ) * M):=by
      by_cases hSL : Q ≤ A156_S * A156_LIFETIME
      · refine (hm2_small hSL).trans (ofQ_mono ?_)
        have hpad : (a156PadLen Q : ℚ) ≤ 4 * (Q : ℚ) / (A156_S : ℚ):=by
          have h1 : (a156PadLen Q : ℚ) ≤ ((4 * Q / A156_S : ℕ) : ℚ):=by
            exact_mod_cast a156PadLen_small_le hlo hSL
          have h2 : ((4 * Q / A156_S : ℕ) : ℚ) ≤ 4 * (Q : ℚ) / (A156_S : ℚ):=by
            rw [le_div_iff₀ hSpos]
            exact_mod_cast Nat.div_mul_le_self (4 * Q) A156_S
          exact h1.trans h2
        have hb0 : (0 : ℚ) ≤ (beta : ℚ):=Nat.cast_nonneg _
        have hstep : (beta : ℚ) * (a156PadLen Q : ℚ) / (A156_FULL_PAD : ℚ) ≤
            (4 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * (Q : ℚ):=by
          rw [div_le_iff₀ hLDpos]
          have:=mul_le_mul_of_nonneg_left hpad hb0
          have hEq : (4 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * (Q : ℚ) * (A156_FULL_PAD : ℚ) =
              (beta : ℚ) * (4 * (Q : ℚ) / (A156_S : ℚ)):=by
            field_simp [hSpos.ne',hLDpos.ne']
          linarith
        exact mul_le_mul_of_nonneg_right hstep hM
      · refine hm2_full.trans (ofQ_mono ?_)
        have hQgt : ((A156_S * A156_LIFETIME : ℕ) : ℚ) ≤ (Q : ℚ):=by
          exact_mod_cast (Nat.lt_of_not_le hSL).le
        have hbQ : (A156_FULL_PAD : ℚ) ≤ 4 * (beta : ℚ) * (A156_LIFETIME : ℚ):=by
          exact_mod_cast hbeta
        have h1 : (1 : ℚ) ≤ (4 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * (Q : ℚ):=by
          rw [mul_comm,← mul_div_assoc,one_le_div (mul_pos hSpos hLDpos)]
          have hSL' : (A156_S : ℚ) * (A156_LIFETIME : ℚ) ≤ (Q : ℚ) := by simpa using hQgt
          calc (A156_S : ℚ) * (A156_FULL_PAD : ℚ)
              ≤ (A156_S : ℚ) * (4 * (beta : ℚ) * (A156_LIFETIME : ℚ)) :=
                mul_le_mul_of_nonneg_left hbQ hSpos.le
            _=((A156_S : ℚ) * (A156_LIFETIME : ℚ)) * (4 * (beta : ℚ)):=by ring
            _ ≤ (Q : ℚ) * (4 * (beta : ℚ)) :=
                mul_le_mul_of_nonneg_right hSL' (by positivity)
        simpa using mul_le_mul_of_nonneg_right h1 hM
    have hTh : a156ThE Q=52:=if_pos h96
    rw [hTh]
    refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hm2Q))).trans ?_
    rw [← ofQ_pow_inv 367,← ofQ_pow_inv 52,← ofQ_pow_inv 96,← ofQ_nat Q,
      show ((2 : ℝ≥0∞) ^ 52)=ofQ (2 ^ 52) by unfold ofQ; simp,
      ← ofQ_mul (by positivity),sq,← ofQ_mul (by positivity),
      ← ofQ_add (by positivity) (by positivity),← ofQ_mul (by positivity),
      ← ofQ_mul (by positivity),← ofQ_add (by positivity) (by positivity),
      ← ofQ_add (by positivity) (by positivity),← ofQ_mul (by positivity)]
    apply ofQ_mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) hQpos.le)
    have hQlo : (A156_S : ℚ) ≤ (Q : ℚ):=by exact_mod_cast hlo
    have hQ96 : (Q : ℚ) ≤ 2 ^ 96:=by exact_mod_cast h96
    have hinv : (1 : ℚ) / 2 ^ 367 ≤ (Q : ℚ) * ((1 / (2 ^ 240 * (A156_S : ℚ))) / 2 ^ 127):=by
      have : (1 : ℚ) / 2 ^ 367=(A156_S : ℚ) * ((1 / (2 ^ 240 * (A156_S : ℚ))) / 2 ^ 127):=by
        field_simp [hSpos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hQlo (by positivity)
    have hquad : (1 / 2 ^ 52 : ℚ) * ((Q : ℚ) * (1 / 2 ^ 96) + (Q : ℚ) * (1 / 2 ^ 96) * ((Q : ℚ) * (1 / 2 ^ 96))) ≤
        (Q : ℚ) * ((1 / 1048576 : ℚ) / 2 ^ 127):=by
      have hsq1 : (Q : ℚ) * (1 / 2 ^ 96) ≤ 1:=by linarith
      have hsq2 : (Q : ℚ) * (1 / 2 ^ 96) * ((Q : ℚ) * (1 / 2 ^ 96)) ≤ (Q : ℚ) * (1 / 2 ^ 96):=by
        nlinarith
      linarith
    have hmEq : (2 ^ 52 : ℚ) * (4 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ)) * (Q : ℚ) * M) =
        (Q : ℚ) * (((2 ^ 181 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * M) / 2 ^ 127):=by
      field_simp [hSpos.ne',hLDpos.ne']; ring
    unfold a156Fs
    have hsum : (Q : ℚ) * ((1 / 1048576 + 1 / (2 ^ 240 * (A156_S : ℚ)) +
        2 ^ 181 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ)) * M) / 2 ^ 127) =
        (Q : ℚ) * ((1 / 1048576 : ℚ) / 2 ^ 127) +
        (Q : ℚ) * ((1 / (2 ^ 240 * (A156_S : ℚ))) / 2 ^ 127) +
        (Q : ℚ) * (((2 ^ 181 * (beta : ℚ) / ((A156_S : ℚ) * (A156_FULL_PAD : ℚ))) * M) / 2 ^ 127):=by ring
    linarith
  · have hTh : a156ThE Q=101:=if_neg h96
    rw [hTh]
    refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hm2_full))).trans ?_
    rw [← ofQ_pow_inv 367,← ofQ_pow_inv 101,← ofQ_pow_inv 96,← ofQ_nat Q,
      show ((2 : ℝ≥0∞) ^ 101)=ofQ (2 ^ 101) by unfold ofQ; simp,
      ← ofQ_mul (by positivity),sq,← ofQ_mul (by positivity),
      ← ofQ_add (by positivity) (by positivity),← ofQ_mul (by positivity),
      ← ofQ_mul (by positivity),← ofQ_add (by positivity) (by positivity),
      ← ofQ_add (by positivity) (by positivity),← ofQ_mul (by positivity)]
    apply ofQ_mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) hQpos.le)
    have hQ96 : (2 ^ 96 : ℚ) ≤ (Q : ℚ):=by exact_mod_cast (Nat.lt_of_not_le h96).le
    have hQ127 : (Q : ℚ) ≤ 2 ^ 127:=by exact_mod_cast hhi
    have hinv : (1 : ℚ) / 2 ^ 367 ≤ (Q : ℚ) * ((1 / 2 ^ 336 : ℚ) / 2 ^ 127):=by
      have : (1 : ℚ) / 2 ^ 367=(2 ^ 96 : ℚ) * ((1 / 2 ^ 336 : ℚ) / 2 ^ 127):=by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_right hQ96 (by positivity)
    have hquad : (1 / 2 ^ 101 : ℚ) * ((Q : ℚ) * (1 / 2 ^ 96) + (Q : ℚ) * (1 / 2 ^ 96) * ((Q : ℚ) * (1 / 2 ^ 96))) ≤
        (Q : ℚ) * (((1 + 2 ^ 31 : ℚ) / 2 ^ 70) / 2 ^ 127):=by
      have hq31 : (Q : ℚ) * (1 / 2 ^ 96) ≤ 2 ^ 31:=by linarith
      have hsq : (Q : ℚ) * (1 / 2 ^ 96) * ((Q : ℚ) * (1 / 2 ^ 96)) ≤ (Q : ℚ) * (1 / 2 ^ 96) * 2 ^ 31 :=
        mul_le_mul_of_nonneg_left hq31 (by positivity)
      linarith
    have hm101 : (2 ^ 101 : ℚ) * M ≤ (Q : ℚ) * (((2 ^ 132 : ℚ) * M) / 2 ^ 127):=by
      have : (2 ^ 101 : ℚ) * M=(2 ^ 96 : ℚ) * (((2 ^ 132 : ℚ) * M) / 2 ^ 127):=by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hQ96 (by positivity)
    unfold a156Fl
    have hsum : (Q : ℚ) * (((1 + 2 ^ 31) / 2 ^ 70 + 1 / 2 ^ 336 + 2 ^ 132 * M) / 2 ^ 127) =
        (Q : ℚ) * (((1 + 2 ^ 31 : ℚ) / 2 ^ 70) / 2 ^ 127) +
        (Q : ℚ) * ((1 / 2 ^ 336 : ℚ) / 2 ^ 127) +
        (Q : ℚ) * (((2 ^ 132 : ℚ) * M) / 2 ^ 127):=by ring
    linarith
theorem a156_twoTier_avg_le {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (mass : Ω → ℕ)
    {Ys Yw Q : ℕ} (hlo : A156_S ≤ Q) {r : ℚ} (hr0 : 0 ≤ r)
    (hs : ∀ ω,Ys ≤ mass ω → f ω ≤ (Q : ℝ≥0∞) * ofQ (r / 2 ^ 127))
    (hw : ∀ ω,Yw ≤ mass ω → f ω ≤ 5 * ((Q : ℝ≥0∞) * ofQ (r / 2 ^ 127)))
    (hb : ∀ ω,f ω ≤ 4)
    (hεs : Pr[fun ω => mass ω < Ys | σ] ≤ ofQ (1 / 2 ^ 24))
    (hεw : Pr[fun ω => mass ω < Yw | σ] ≤ ofQ (1 / 2 ^ 160))
    (hgate : (1 + 1 / 2 ^ 80 : ℚ) * (1 + 5 / 2 ^ 24) * r +
        2 ^ 127 * ((1 + 1 / 2 ^ 80) * (4 / ((A156_S : ℚ) * 2 ^ 160)) + 1 / ((A156_S : ℚ) * 2 ^ 145)) ≤ 1) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ f + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127:=by
  have havg : expectedValue σ f ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * ((Q : ℝ≥0∞) * ofQ (r / 2 ^ 127)) + 4 * ofQ (1 / 2 ^ 160):=by
    have hpt : ∀ ω,f ω ≤ ((Q : ℝ≥0∞) * ofQ (r / 2 ^ 127) +
        (5 * ((Q : ℝ≥0∞) * ofQ (r / 2 ^ 127))) * ind (mass ω < Ys)) + 4 * ind (mass ω < Yw):=fun ω => by
      by_cases h1 : Ys ≤ mass ω
      · exact (hs ω h1).trans (le_self_add.trans le_self_add)
      · by_cases h2 : Yw ≤ mass ω
        · rw [ind_of (Nat.lt_of_not_le h1),mul_one]
          exact (hw ω h2).trans (le_add_self.trans le_self_add)
        · rw [ind_of (Nat.lt_of_not_le h2),mul_one]
          exact (hb ω).trans le_add_self
    refine (expectedValue_mono σ hpt).trans ?_
    rw [expectedValue_add,expectedValue_add,ev_const,ev_const_mul,ev_const_mul,
      ← probEvent_eq_ev_ind,← probEvent_eq_ev_ind]
    calc _ ≤ (Q : ℝ≥0∞) * ofQ (r / 2 ^ 127) +
          5 * ((Q : ℝ≥0∞) * ofQ (r / 2 ^ 127)) * ofQ (1 / 2 ^ 24) + 4 * ofQ (1 / 2 ^ 160) :=
          add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hεs)) (mul_le_mul' le_rfl hεw)
      _=_:=by ring
  refine (add_le_add (mul_le_mul' le_rfl havg) le_rfl).trans ?_
  have e1 : (1 : ℝ≥0∞)=ofQ 1:=by unfold ofQ; simp
  have e4 : (4 : ℝ≥0∞)=ofQ 4:=by unfold ofQ; simp
  have e5 : (5 : ℝ≥0∞)=ofQ 5:=by unfold ofQ; simp
  have eR : (Q : ℝ≥0∞) / 2 ^ 127=ofQ ((Q : ℚ) / 2 ^ 127):=by
    rw [div_eq_mul_inv,← ofQ_nat Q,← ofQ_pow_inv 127,← ofQ_mul (by positivity)]
    congr 1; ring
  rw [eR,← ofQ_nat Q,e1,e4,e5,
    ← ofQ_add (by norm_num) (by positivity),
    ← ofQ_mul (by norm_num),← ofQ_add (by norm_num) (by positivity),
    ← ofQ_mul (by positivity),← ofQ_mul (by positivity),
    ← ofQ_mul (by norm_num),← ofQ_add (by positivity) (by positivity),
    ← ofQ_mul (by positivity),← ofQ_add (by positivity) (by positivity)]
  apply ofQ_mono
  have hQlo : (A156_S : ℚ) ≤ (Q : ℚ):=by exact_mod_cast hlo
  have hSpos : (0 : ℚ) < (A156_S : ℚ):=by unfold A156_S; norm_num
  have h160 : (4 : ℚ) * (1 / 2 ^ 160) ≤ (Q : ℚ) * (4 / ((A156_S : ℚ) * 2 ^ 160)):=by
    have : (4 : ℚ) * (1 / 2 ^ 160)=(A156_S : ℚ) * (4 / ((A156_S : ℚ) * 2 ^ 160)):=by
      field_simp [hSpos.ne']
    rw [this]; exact mul_le_mul_of_nonneg_right hQlo (by positivity)
  have h145 : (1 : ℚ) / 2 ^ 145 ≤ (Q : ℚ) * (1 / ((A156_S : ℚ) * 2 ^ 145)):=by
    have : (1 : ℚ) / 2 ^ 145=(A156_S : ℚ) * (1 / ((A156_S : ℚ) * 2 ^ 145)):=by
      field_simp [hSpos.ne']
    rw [this]; exact mul_le_mul_of_nonneg_right hQlo (by positivity)
  calc (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * ((Q : ℚ) * (r / 2 ^ 127)) + 4 * (1 / 2 ^ 160)) + 1 / 2 ^ 145
      ≤ (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * ((Q : ℚ) * (r / 2 ^ 127)) +
          (Q : ℚ) * (4 / ((A156_S : ℚ) * 2 ^ 160))) + (Q : ℚ) * (1 / ((A156_S : ℚ) * 2 ^ 145)):=by
        gcongr
    _=((Q : ℚ) / 2 ^ 127) * ((1 + 1 / 2 ^ 80) * (1 + 5 / 2 ^ 24) * r +
          2 ^ 127 * ((1 + 1 / 2 ^ 80) * (4 / ((A156_S : ℚ) * 2 ^ 160)) + 1 / ((A156_S : ℚ) * 2 ^ 145))):=by ring
    _ ≤ ((Q : ℚ) / 2 ^ 127) * 1:=mul_le_mul_of_nonneg_left hgate (by positivity)
    _=(Q : ℚ) / 2 ^ 127:=mul_one _
end A156.R97Bridge
end
section
namespace ShrincsGolfCandidate.S2795.Eager
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Cost (runO)
open scoped ENNReal
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
structure Tabs (G Msg D : Type) where
 r0 : Msg→ G
 T : G × Msg→ Option D
 Gd : G × Msg→ D
def accDist (P : Prm G D) : ProbComp (Option D) :=
 P.acc >>= fun b=>if b then P.dist >>= fun g=>pure (some g) else pure none
def IsHon (c : Core G Msg D) (p : G × Msg) : Prop:=(c.mst p.2).hon=some p.1
noncomputable def ext (c : Core G Msg D) (t : Tabs G Msg D) (p : G × Msg) : Option D:=by
 classical
 exact if IsHon c p then some ((t.T p).getD (t.Gd p)) else
  match c.cache p with
  | some a=>a
  | none=>t.T p
def ewalk (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg→ Option D) :
  Nat→ Nat→ (G × Msg→ Option (Option D))→ Option G × (G × Msg→ Option (Option D))
 | 0,_,cache=>(none,cache)
 | n + 1,i,cache =>
   match cache (P.line r0 i,m) with
   | some _=>ewalk P m r0 V n (i + 1) cache
   | none =>
    match V (P.line r0 i,m) with
    | some _=>(some (P.line r0 i),cache)
    | none=>ewalk P m r0 V n (i + 1) (Function.update cache (P.line r0 i,m) (some none))
def walkCore (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg→ Option (Option D))) : Core G Msg D :=
 { c with cache:=w.2,mst:=Function.update c.mst m (match w.1 with | none => .noHon | some x => .hidden x) }
def etouch (P : Prm G D) (m : Msg) (r0t : Msg→ G) (V : G × Msg→ Option D) (c : Core G Msg D) :
  Core G Msg D :=
 match c.mst m with
 | .untouched=>walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache)
 | _=>c
def ehqFresh (V : G × Msg→ Option D) (r : G) (m : Msg) (c : Core G Msg D) : Option D × Core G Msg D :=
 match c.cache (r,m) with
 | some a=>(a,c)
 | none =>
  match V (r,m) with
  | some g=>(some g,{ c with cache:=Function.update c.cache (r,m) (some (some g)),tag3:=(r,m,g) :: c.tag3 })
  | none=>(none,{ c with cache:=Function.update c.cache (r,m) (some none) })
def ehqLookup (V : G × Msg→ Option D) (r : G) (m : Msg) (c : Core G Msg D) : Option D × Core G Msg D :=
 match c.mst m with
 | .hidden x =>
     if r=x then
       (match V (x, m) with
        | some g=>(some g,earlyUpd m x g c)
        | none=>(none,c))
     else ehqFresh V r m c
 | .earlyHit x g _=>if r=x then (some g,c) else ehqFresh V r m c
 | .signedFresh x g=>if r=x then (some g,c) else ehqFresh V r m c
 | .signedEarly x g _=>if r=x then (some g,c) else ehqFresh V r m c
 | _=>ehqFresh V r m c
def esignLookup (V : G × Msg→ Option D) (m : Msg) (c : Core G Msg D) : Option (G × D) × Core G Msg D :=
 match c.mst m with
 | .hidden x =>
   match V (x,m) with
   | some g=>(some (x,g),freshUpd m x g c)
   | none=>(none,c)
 | .earlyHit x g k=>(some (x,g),{ c with mst:=Function.update c.mst m (.signedEarly x g k),sd:=g :: c.sd })
 | .signedFresh x g=>(some (x,g),c)
 | .signedEarly x g _=>(some (x,g),c)
 | _=>(none,c)
def erun (P : Prm G D) (r0t : Msg→ G) (V : G × Msg→ Option D) :
  Adv G Msg D→ Nat→ Nat→ Core G Msg D→ Core G Msg D × Nat
 | .done,_,_,c=>(c,0)
 | .hq r m k,rem,srem,c =>
   match rem with
   | 0=>(c,0)
   | rem' + 1 =>
    erun P r0t V (k (ehqLookup V r m (etouch P m r0t V c)).1) rem' srem (ehqLookup V r m (etouch P m r0t V c)).2
 | .sign m k,rem,srem,c =>
   match rem,srem with
   | rem' + 1, srem' + 1 =>
    erun P r0t V (k (esignLookup V m (etouch P m r0t V c)).1) rem' srem' (esignLookup V m (etouch P m r0t V c)).2
   | _,_=>(c,0)
 | .other k,rem,srem,c =>
   match rem with
   | 0=>(c,0)
   | rem' + 1 => ((erun P r0t V k rem' srem c).1, (erun P r0t V k rem' srem c).2 + 1)
def Rel (c : Core G Msg D) (p : G × Msg) : Prop :=
 c.mst p.2 = .hidden p.1∨(c.cache p=none ∧ ¬ IsHon c p)
theorem ewalk_congr (P : Prm G D) (m : Msg) (r0 : G) {V V' : G × Msg → Option D} :
    ∀ (n i : Nat) (cache : G × Msg→ Option (Option D)),
      (∀ r, cache (r, m) = none → V (r, m) = V' (r, m)) →
      ewalk P m r0 V n i cache = ewalk P m r0 V' n i cache := by
  intro n
  induction n with
  | zero=>intro i cache _; rfl
  | succ n ih =>
    intro i cache h
    simp only [ewalk]
    cases hc : cache (P.line r0 i,m) with
    | some _=>exact ih (i + 1) cache h
    | none =>
      rw [h _ hc]
      cases V' (P.line r0 i, m) with
      | some _=>rfl
      | none =>
        refine ih (i + 1) _ fun r hr=>h r ?_
        by_cases e : (r,m)=(P.line r0 i,m)
        · rw [e]; exact hc
        · rwa [Function.update_of_ne e] at hr
theorem ewalk_cache (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg→ Option D) :
  ∀ (n i : Nat) (cache : G × Msg→ Option (Option D)) (p : G × Msg),
   cache p ≠ none→ (ewalk P m r0 V n i cache).2 p=cache p:=by
 intro n
 induction n with
 | zero=>intro i cache p _; rfl
 | succ n ih =>
  intro i cache p hp
  simp only [ewalk]
  cases hc : cache (P.line r0 i,m) with
  | some _=>exact ih (i + 1) cache p hp
  | none =>
   cases V (P.line r0 i,m) with
   | some _=>rfl
   | none =>
    have hne : p ≠ (P.line r0 i,m):=fun e=>hp (e ▸ hc)
    rw [ih (i + 1) _ p (by rwa [Function.update_of_ne hne]),Function.update_of_ne hne]
theorem ewalk_cache_other (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg→ Option D) :
  ∀ (n i : Nat) (cache : G × Msg→ Option (Option D)) (p : G × Msg),
   p.2 ≠ m→ (ewalk P m r0 V n i cache).2 p=cache p:=by
 intro n
 induction n with
 | zero=>intro i cache p _; rfl
 | succ n ih =>
  intro i cache p hp
  simp only [ewalk]
  cases hc : cache (P.line r0 i,m) with
  | some _=>exact ih (i + 1) cache p hp
  | none =>
   cases V (P.line r0 i,m) with
   | some _=>rfl
   | none =>
    have hne : p ≠ (P.line r0 i,m):=fun e=>hp (by rw [e])
    rw [ih (i + 1) _ p hp,Function.update_of_ne hne]
theorem ewalk_some_uncached (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg→ Option D) :
  ∀ (n i : Nat) (cache : G × Msg→ Option (Option D)) (x : G),
   (ewalk P m r0 V n i cache).1=some x→ (ewalk P m r0 V n i cache).2 (x,m)=none:=by
 intro n
 induction n with
 | zero=>intro i cache x h; simp [ewalk] at h
 | succ n ih =>
  intro i cache x h
  simp only [ewalk] at h ⊢
  cases hc : cache (P.line r0 i,m) with
  | some _=>rw [hc] at h; exact ih (i + 1) cache x h
  | none =>
   rw [hc] at h
   cases hv : V (P.line r0 i,m) with
   | some _ =>
    rw [hv] at h; simp only [Option.some.injEq] at h; subst h; exact hc
   | none=>rw [hv] at h; exact ih (i + 1) _ x h
def Mono (c c1 : Core G Msg D) : Prop :=
 (∀ m', c1.mst m' = .untouched → c.mst m' = .untouched) ∧ (∀ p, Rel c1 p → Rel c p)
theorem Mono.refl (c : Core G Msg D) : Mono c c:=⟨fun _ h=>h,fun _ h=>h⟩
theorem Mono.trans {c c1 c2 : Core G Msg D} (h1 : Mono c c1) (h2 : Mono c1 c2) : Mono c c2 :=
  ⟨fun m h=>h1.1 m (h2.1 m h),fun p h=>h1.2 p (h2.2 p h)⟩
theorem mono_of_mst_cache {c1 c2 : Core G Msg D} (hcache : ∀ p,c2.cache p=none→ c1.cache p=none)
    (hmst : ∀ m', c2.mst m' = c1.mst m' ∨
      ((c2.mst m').hon = (c1.mst m').hon ∧ (∀ x, c2.mst m' ≠ .hidden x) ∧ c2.mst m' ≠ .untouched)) :
    Mono c1 c2:=by
  refine ⟨fun m' h => ?_, fun p h => ?_⟩
  · rcases hmst m' with e | ⟨_, _, hu⟩
    · rwa [← e]
    · exact absurd h hu
  · rcases h with h | ⟨hc,hh⟩
    · rcases hmst p.2 with e | ⟨_,hx,_⟩
      · left; rwa [← e]
      · exact absurd h (hx _)
    · refine Or.inr ⟨hcache p hc,fun hh1=>hh ?_⟩
      unfold IsHon at hh1 ⊢
      rcases hmst p.2 with e | ⟨e,_,_⟩ <;> rw [e] <;> exact hh1
theorem ehqFresh_mono (V : G × Msg→ Option D) (r : G) (m : Msg) (c : Core G Msg D) :
   Mono c (ehqFresh V r m c).2:=by
 unfold ehqFresh
 cases hc : c.cache (r,m) with
 | some a=>exact Mono.refl c
 | none =>
   cases V (r,m) with
   | some g =>
     refine mono_of_mst_cache (fun p hp => ?_) (fun _=>Or.inl rfl)
     by_cases e : p=(r,m)
     · rw [e]; exact hc
     · simpa [Function.update_of_ne e] using hp
   | none =>
     refine mono_of_mst_cache (fun p hp => ?_) (fun _=>Or.inl rfl)
     by_cases e : p=(r,m)
     · rw [e]; exact hc
     · simpa [Function.update_of_ne e] using hp
theorem ehqLookup_mono (V : G × Msg→ Option D) (r : G) (m : Msg) (c : Core G Msg D) :
   Mono c (ehqLookup V r m c).2:=by
 unfold ehqLookup
 cases hm : c.mst m with
 | untouched=>exact ehqFresh_mono V r m c
 | noHon=>exact ehqFresh_mono V r m c
 | hidden x =>
   dsimp only
   split_ifs with hrx
   · cases V (x,m) with
     | none=>exact Mono.refl c
     | some g =>
       refine mono_of_mst_cache (fun p hp => hp) (fun m' => ?_)
       by_cases e : m' = m
       · subst e; right; simp [earlyUpd,hm,MState.hon]
       · left; simp [earlyUpd,Function.update_of_ne e]
   · exact ehqFresh_mono V r m c
 | earlyHit x g k=>dsimp only; split_ifs; exact Mono.refl c; exact ehqFresh_mono V r m c
 | signedFresh x g=>dsimp only; split_ifs; exact Mono.refl c; exact ehqFresh_mono V r m c
 | signedEarly x g k=>dsimp only; split_ifs; exact Mono.refl c; exact ehqFresh_mono V r m c
theorem esignLookup_mono (V : G × Msg→ Option D) (m : Msg) (c : Core G Msg D) :
   Mono c (esignLookup V m c).2:=by
 unfold esignLookup
 cases hm : c.mst m with
 | untouched=>exact Mono.refl c
 | noHon=>exact Mono.refl c
 | hidden x =>
   dsimp only
   cases V (x,m) with
   | none=>exact Mono.refl c
   | some g =>
     refine mono_of_mst_cache (fun p hp => hp) (fun m' => ?_)
     by_cases e : m' = m
     · subst e; right; simp [freshUpd,hm,MState.hon]
     · left; simp [freshUpd,Function.update_of_ne e]
 | earlyHit x g k =>
   refine mono_of_mst_cache (fun p hp => hp) (fun m' => ?_)
   by_cases e : m' = m
   · subst e; right; simp [hm,MState.hon]
   · left; simp [Function.update_of_ne e]
 | signedFresh x g=>exact Mono.refl c
 | signedEarly x g k=>exact Mono.refl c
theorem etouch_mono (P : Prm G D) (m : Msg) (r0t : Msg→ G) (V : G × Msg→ Option D) (c : Core G Msg D) :
   Mono c (etouch P m r0t V c):=by
 unfold etouch
 cases hm : c.mst m with
 | untouched =>
   dsimp only
   set w:=ewalk P m (r0t m) V P.T 0 c.cache with hw
   have hcache : ∀ p,w.2 p=none→ c.cache p=none:=by
     intro p hp
     by_contra hne
     rw [hw,ewalk_cache P m (r0t m) V P.T 0 c.cache p hne] at hp
     exact hne hp
   refine ⟨fun m' h => ?_, fun p h => ?_⟩
   · by_cases e : m' = m
     · subst e; exact hm
     · simpa [walkCore,Function.update_of_ne e] using h
   · rcases h with h | ⟨hc,hh⟩
     · by_cases e : p.2=m
       · right
         refine ⟨?_,?_⟩
         · have h' : (match w.1 with | none => (MState.noHon : MState G D) | some x => MState.hidden x) = MState.hidden p.1 := by
             simpa [walkCore,e] using h
           cases hw1 : w.1 with
           | none=>rw [hw1] at h'; cases h'
           | some x =>
             rw [hw1] at h'
             cases h'
             have:=ewalk_some_uncached P m (r0t m) V P.T 0 c.cache p.1 hw1
             exact hcache p (by rw [show p=(p.1,m) from Prod.ext rfl e]; exact this)
         · unfold IsHon; rw [e,hm]; simp [MState.hon]
       · left; simpa [walkCore,Function.update_of_ne e] using h
     · refine Or.inr ⟨hcache p hc,fun hh1=>hh ?_⟩
       unfold IsHon at hh1 ⊢
       by_cases e : p.2=m
       · rw [e,hm] at hh1; simp [MState.hon] at hh1
       · simpa [walkCore,Function.update_of_ne e] using hh1
 | noHon=>exact Mono.refl c
 | hidden x=>exact Mono.refl c
 | earlyHit x g k=>exact Mono.refl c
 | signedFresh x g=>exact Mono.refl c
 | signedEarly x g k=>exact Mono.refl c
theorem etouch_congr (P : Prm G D) (m : Msg) {r0 r0' : Msg → G} {V V' : G × Msg → Option D} (c : Core G Msg D)
    (h0 : ∀ m', c.mst m' = .untouched → r0 m' = r0' m') (hV : ∀ p, Rel c p → V p = V' p) :
    etouch P m r0 V c = etouch P m r0' V' c := by
  unfold etouch
  cases hm : c.mst m with
  | untouched =>
    dsimp only
    rw [h0 m hm, ewalk_congr P m (r0' m) P.T 0 c.cache (fun r hr => hV _ (Or.inr ⟨hr, ?_⟩))]
    unfold IsHon; simp [hm,MState.hon]
  | _=>rfl
theorem ehqFresh_congr {V V' : G × Msg → Option D} (r : G) (m : Msg) (c : Core G Msg D)
    (hV : c.cache (r, m) = none → V (r, m) = V' (r, m)) :
    ehqFresh V r m c = ehqFresh V' r m c := by
  unfold ehqFresh
  cases hc : c.cache (r,m) with
  | some a=>rfl
  | none=>rw [hV hc]
theorem ehqLookup_congr {V V' : G × Msg → Option D} (r : G) (m : Msg) (c : Core G Msg D)
    (hV : ∀ p, Rel c p → V p = V' p) :
    ehqLookup V r m c = ehqLookup V' r m c := by
  have hF : ∀ (hh : ¬ IsHon c (r, m)), ehqFresh V r m c = ehqFresh V' r m c :=
    fun hh=>ehqFresh_congr r m c fun hc=>hV _ (Or.inr ⟨hc,hh⟩)
  unfold ehqLookup
  cases hm : c.mst m with
  | untouched=>exact hF (by unfold IsHon; simp [hm,MState.hon])
  | noHon=>exact hF (by unfold IsHon; simp [hm,MState.hon])
  | hidden x =>
    dsimp only
    split_ifs with hrx
    · rw [hV (x,m) (Or.inl hm)]
    · exact hF (by unfold IsHon; simp [hm,MState.hon]; exact fun e=>hrx e.symm)
  | earlyHit x g k =>
    dsimp only; split_ifs with hrx
    · rfl
    · exact hF (by unfold IsHon; simp [hm,MState.hon]; exact fun e=>hrx e.symm)
  | signedFresh x g =>
    dsimp only; split_ifs with hrx
    · rfl
    · exact hF (by unfold IsHon; simp [hm,MState.hon]; exact fun e=>hrx e.symm)
  | signedEarly x g k =>
    dsimp only; split_ifs with hrx
    · rfl
    · exact hF (by unfold IsHon; simp [hm,MState.hon]; exact fun e=>hrx e.symm)
theorem esignLookup_congr {V V' : G × Msg → Option D} (m : Msg) (c : Core G Msg D)
    (hV : ∀ p, Rel c p → V p = V' p) :
    esignLookup V m c = esignLookup V' m c := by
  unfold esignLookup
  cases hm : c.mst m with
  | hidden x=>dsimp only; rw [hV (x,m) (Or.inl hm)]
  | _=>rfl
theorem erun_congr (P : Prm G D) :
   ∀ (A : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) {r0 r0' : Msg → G} {V V' : G × Msg → Option D},
     (∀ m', c.mst m' = .untouched → r0 m' = r0' m') → (∀ p, Rel c p → V p = V' p) →
     erun P r0 V A rem srem c = erun P r0' V' A rem srem c := by
 intro A
 induction A with
 | done => intro rem srem c r0 r0' V V' _ _; rfl
 | hq r m k ih =>
   intro rem srem c r0 r0' V V' h0 hV
   cases rem with
   | zero=>rfl
   | succ rem =>
     simp only [erun]
     have ht := etouch_congr P m (r0 := r0) (r0' := r0') (V := V) (V' := V') c h0 hV
     have hmt:=etouch_mono P m r0 V c
     rw [← ht,ehqLookup_congr r m _ (fun p hp=>hV p (hmt.2 p hp))]
     have hml := (hmt.trans (ehqLookup_mono V' r m (etouch P m r0 V c)))
     exact ih _ rem srem _ (fun m' hu => h0 m' (hml.1 m' hu)) (fun p hp => hV p (hml.2 p hp))
 | sign m k ih =>
   intro rem srem c r0 r0' V V' h0 hV
   cases rem with
   | zero=>rfl
   | succ rem =>
     cases srem with
     | zero=>rfl
     | succ srem =>
       simp only [erun]
       have ht := etouch_congr P m (r0 := r0) (r0' := r0') (V := V) (V' := V') c h0 hV
       have hmt:=etouch_mono P m r0 V c
       rw [← ht,esignLookup_congr m _ (fun p hp=>hV p (hmt.2 p hp))]
       have hml := (hmt.trans (esignLookup_mono V' m (etouch P m r0 V c)))
       exact ih _ rem srem _ (fun m' hu => h0 m' (hml.1 m' hu)) (fun p hp => hV p (hml.2 p hp))
 | other k ih =>
   intro rem srem c r0 r0' V V' h0 hV
   cases rem with
   | zero=>rfl
   | succ rem=>simp only [erun]; rw [ih rem srem c h0 hV]
theorem ext_apply_hon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (h : IsHon c p) :
    ext c t p=some ((t.T p).getD (t.Gd p)):=by
  unfold ext; rw [if_pos h]
theorem ext_apply_nhon {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (h : ¬ IsHon c p) :
    ext c t p=(match c.cache p with | some a=>a | none=>t.T p):=by
  unfold ext; rw [if_neg h]
theorem ext_congr_core {c c' : Core G Msg D} (t : Tabs G Msg D) (hh : ∀ m, (c'.mst m).hon = (c.mst m).hon)
    (hc : c'.cache = c.cache) : ext c' t = ext c t := by
  funext q
  have hiff : IsHon c' q ↔ IsHon c q := by unfold IsHon; rw [hh]
  by_cases h : IsHon c q
  · rw [ext_apply_hon t h,ext_apply_hon t (hiff.mpr h)]
  · rw [ext_apply_nhon t h, ext_apply_nhon t (fun h' => h (hiff.mp h')), hc]
theorem ext_updT {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (a : Option D) (hh : ¬ IsHon c p)
    (hc : c.cache p=none) :
    ext c { t with T:=Function.update t.T p a }=Function.update (ext c t) p a:=by
  funext q
  by_cases e : q=p
  · subst e; rw [ext_apply_nhon _ hh,hc]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h,ext_apply_hon _ h]; simp [Function.update_of_ne e]
    · rw [ext_apply_nhon _ h,ext_apply_nhon _ h]; simp [Function.update_of_ne e]
theorem ext_updTG {c : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (a : Option D) (w : D) (hh : IsHon c p) :
    ext c { t with T := Function.update t.T p a, Gd := Function.update t.Gd p w } =
      Function.update (ext c t) p (some (a.getD w)):=by
  funext q
  by_cases e : q=p
  · subst e; rw [ext_apply_hon _ hh]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h,ext_apply_hon _ h]; simp [Function.update_of_ne e]
    · rw [ext_apply_nhon _ h,ext_apply_nhon _ h]; simp [Function.update_of_ne e]
theorem ext_cache_upd {c c' : Core G Msg D} {p : G × Msg} (t : Tabs G Msg D) (a : Option D) (hh : ¬ IsHon c p)
    (hm : c'.mst=c.mst) (hc : c'.cache=Function.update c.cache p (some a)) :
    ext c' t = Function.update (ext c t) p a := by
  have hiff : ∀ q, IsHon c' q ↔ IsHon c q := fun q => by unfold IsHon; rw [hm]
  funext q
  by_cases e : q=p
  · subst e; rw [ext_apply_nhon _ (fun h' => hh ((hiff _).mp h')), hc]; simp
  · rw [Function.update_of_ne e]
    by_cases h : IsHon c q
    · rw [ext_apply_hon _ h,ext_apply_hon _ ((hiff _).mpr h)]
    · rw [ext_apply_nhon _ h, ext_apply_nhon _ (fun h' => h ((hiff _).mp h')), hc, Function.update_of_ne e]
structure Absorbs (P : Prm G D) (S : ProbComp (Tabs G Msg D)) : Prop where
 r0 : ∀ (m : Msg) (γ : Type) (k : Tabs G Msg D→ ProbComp γ),
  𝒮[P.r0Dist >>= fun v=>S >>= fun t=>k { t with r0:=Function.update t.r0 m v }] = 𝒮[S >>= k]
 T : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D→ ProbComp γ),
  𝒮[accDist P >>= fun v=>S >>= fun t=>k { t with T:=Function.update t.T p v }] = 𝒮[S >>= k]
 Gd : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D→ ProbComp γ),
  𝒮[P.dist >>= fun v=>S >>= fun t=>k { t with Gd:=Function.update t.Gd p v }] = 𝒮[S >>= k]
theorem const_bind {α β : Type} (m : ProbComp α) (k : ProbComp β) : 𝒮[m >>= fun _=>k] = 𝒮[k] :=
  R97ProbBase.evalSPMF_bind_const_of_probFailure_zero m (by simp) k
theorem getD_law (P : Prm G D) {γ : Type} (F : D→ ProbComp γ) :
    𝒮[accDist P >>= fun a=>P.dist >>= fun w=>F (a.getD w)] = 𝒮[P.dist >>= F]:=by
  unfold accDist
  simp only [bind_assoc]
  rw [← const_bind P.acc (P.dist >>= F)]
  apply evalSPMF_bind_congr'; intro b
  cases b
  · simp
  · simp only [if_true,bind_assoc,pure_bind,Option.getD_some]
    apply evalSPMF_bind_congr'; intro g
    exact const_bind P.dist (F g)
theorem hon_absorb {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) {c : Core G Msg D}
    {p : G × Msg} (hh : IsHon c p) {γ : Type} (K : (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) :
    𝒮[S >>= fun t=>K t.r0 (ext c t)] =
      𝒮[P.dist >>= fun g=>S >>= fun t=>K t.r0 (Function.update (ext c t) p (some g))]:=by
  rw [← hS.T p]
  trans 𝒮[accDist P >>= fun a=>P.dist >>= fun w=>S >>= fun t =>
      K t.r0 (Function.update (ext c t) p (some (a.getD w)))]
  · apply evalSPMF_bind_congr'; intro a
    rw [← hS.Gd p]
    apply evalSPMF_bind_congr'; intro w
    apply evalSPMF_bind_congr'; intro t
    show 𝒮[K t.r0 (ext c { { t with Gd:=Function.update t.Gd p w } with T:=Function.update t.T p a })]=_
    have : ({ { t with Gd := Function.update t.Gd p w } with T := Function.update t.T p a } : Tabs G Msg D) =
        { t with T:=Function.update t.T p a,Gd:=Function.update t.Gd p w }:=rfl
    rw [this,ext_updTG t a w hh]
  · exact getD_law P (fun g=>S >>= fun t=>K t.r0 (Function.update (ext c t) p (some g)))
theorem fresh_absorb {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) {c : Core G Msg D}
    {p : G × Msg} (hh : ¬ IsHon c p) (hc : c.cache p=none) {γ : Type}
    (K : (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) :
    𝒮[S >>= fun t=>K t.r0 (ext c t)] =
      𝒮[accDist P >>= fun a=>S >>= fun t=>K t.r0 (Function.update (ext c t) p a)]:=by
  rw [← hS.T p]
  apply evalSPMF_bind_congr'; intro a
  apply evalSPMF_bind_congr'; intro t
  show 𝒮[K t.r0 (ext c { t with T:=Function.update t.T p a })]=_
  rw [ext_updT t a hh hc]
def lfin (P : Prm G D) (m : Msg) : HqPre G Msg D→ ProbComp (Option D × Core G Msg D)
 | .fin a c=>pure (a,c)
 | .early x c=>P.dist >>= fun g=>pure (some g,earlyUpd m x g c)
def sfin (P : Prm G D) (m : Msg) : SgPre G Msg D→ ProbComp (Option (G × D) × Core G Msg D)
 | .fin a c=>pure (a,c)
 | .fresh x c=>P.dist >>= fun g=>pure (some (x,g),freshUpd m x g c)
theorem hqStep_nil (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) :
  hqStep P r m ⟨c,[],[]⟩=(hqPre P r m c >>= lfin P m) >>= fun p=>pure (p.1,⟨p.2,[],[]⟩):=by
 unfold hqStep
 simp only [bind_assoc]
 congr 1; funext pre
 cases pre <;> simp [lfin,popOr]
theorem signStep_nil (P : Prm G D) (m : Msg) (c : Core G Msg D) :
  signStep P m ⟨c,[],[]⟩=(sgPre P m c >>= sfin P m) >>= fun p=>pure (p.1,⟨p.2,[],[]⟩):=by
 unfold signStep
 simp only [bind_assoc]
 congr 1; funext pre
 cases pre <;> simp [sfin,popOr]
def Congr {X γ : Type} (core : X→ Core G Msg D) (Ψ : X→ (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) : Prop :=
  ∀ x (r0 r0' : Msg → G) (V V' : G × Msg → Option D),
    (∀ m', (core x).mst m' = .untouched → r0 m' = r0' m') → (∀ q, Rel (core x) q → V q = V' q) →
      Ψ x r0 V = Ψ x r0' V'
theorem hqLookup_eq_fresh (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) (hh : ¬ IsHon c (r,m)) :
  hqLookup P r m c=hqLookup.hqFresh P r m c:=by
 unfold IsHon at hh
 unfold hqLookup
 cases hm : c.mst m with
 | hidden x=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | earlyHit x g k=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | signedFresh x g=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | signedEarly x g k=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | untouched=>rfl
 | noHon=>rfl
theorem ehqLookup_eq_fresh (V : G × Msg→ Option D) (r : G) (m : Msg) (c : Core G Msg D) (hh : ¬ IsHon c (r,m)) :
  ehqLookup V r m c=ehqFresh V r m c:=by
 unfold IsHon at hh
 unfold ehqLookup
 cases hm : c.mst m with
 | hidden x=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | earlyHit x g k=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | signedFresh x g=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | signedEarly x g k=>rw [hm] at hh; simp only [MState.hon] at hh; have hne : r ≠ x:=fun e=>hh (by rw [e]); simp [hne]
 | untouched=>rfl
 | noHon=>rfl
def freshCore (r : G) (m : Msg) (c : Core G Msg D) : Option D→ Core G Msg D
 | some g=>{ c with cache:=Function.update c.cache (r,m) (some (some g)),tag3:=(r,m,g) :: c.tag3 }
 | none=>{ c with cache:=Function.update c.cache (r,m) (some none) }
theorem ehqFresh_upd (V : G × Msg→ Option D) (r : G) (m : Msg) (c : Core G Msg D) (hc : c.cache (r,m)=none)
  (a : Option D) : ehqFresh (Function.update V (r,m) a) r m c=(a,freshCore r m c a):=by
 unfold ehqFresh; rw [hc]; cases a <;> simp [freshCore]
theorem fresh_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (r : G) (m : Msg)
    (c : Core G Msg D) (hh : ¬ IsHon c (r,m)) {γ : Type}
    (Ψ : Option D × Core G Msg D→ (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) :
    𝒮[(hqLookup.hqFresh P r m c >>= lfin P m) >>= fun p=>S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (ehqFresh (ext c t) r m c) t.r0 (ext c t)]:=by
  cases hc : c.cache (r,m) with
  | some a =>
    have h1 : hqLookup.hqFresh P r m c=pure (.fin a c):=by unfold hqLookup.hqFresh; rw [hc]
    have h2 : ∀ V : G × Msg→ Option D,ehqFresh V r m c=(a,c):=by intro V; unfold ehqFresh; rw [hc]
    simp only [h1,h2,pure_bind,lfin]
  | none =>
    have hext : ∀ v t,ext (freshCore r m c v) t=Function.update (ext c t) (r,m) v:=by
      intro v t; cases v <;> exact ext_cache_upd t _ hh rfl rfl
    have hL : hqLookup.hqFresh P r m c >>= lfin P m =
        accDist P >>= fun v=>pure (v,freshCore r m c v):=by
      unfold hqLookup.hqFresh accDist; rw [hc]
      simp only [bind_assoc]
      congr 1; funext b
      cases b <;> simp [lfin,freshCore]
    rw [hL]
    refine Eq.trans ?_ (fresh_absorb hS hh hc (fun r0 V => Ψ (ehqFresh V r m c) r0 V)).symm
    simp only [bind_assoc,pure_bind,ehqFresh_upd _ r m c hc,hext]
theorem lookup_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (r : G) (m : Msg)
    (c : Core G Msg D) {γ : Type}
    (Ψ : Option D × Core G Msg D→ (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) (hΨ : Congr Prod.snd Ψ) :
    𝒮[(hqLookup P r m c >>= lfin P m) >>= fun p=>S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (ehqLookup (ext c t) r m c) t.r0 (ext c t)]:=by
  by_cases hh : IsHon c (r,m)
  · have hh' := hh
    unfold IsHon at hh'
    cases hm : c.mst m with
    | untouched=>rw [hm] at hh'; simp [MState.hon] at hh'
    | noHon=>rw [hm] at hh'; simp [MState.hon] at hh'
    | earlyHit x g k =>
      rw [hm] at hh'; simp only [MState.hon,Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c=pure (.fin (some g) c):=by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg→ Option D,ehqLookup V x m c=(some g,c):=by intro V; unfold ehqLookup; simp [hm]
      simp only [h1,h2,pure_bind,lfin]
    | signedFresh x g =>
      rw [hm] at hh'; simp only [MState.hon,Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c=pure (.fin (some g) c):=by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg→ Option D,ehqLookup V x m c=(some g,c):=by intro V; unfold ehqLookup; simp [hm]
      simp only [h1,h2,pure_bind,lfin]
    | signedEarly x g k =>
      rw [hm] at hh'; simp only [MState.hon,Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c=pure (.fin (some g) c):=by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg→ Option D,ehqLookup V x m c=(some g,c):=by intro V; unfold ehqLookup; simp [hm]
      simp only [h1,h2,pure_bind,lfin]
    | hidden x =>
      rw [hm] at hh'; simp only [MState.hon,Option.some.injEq] at hh'; subst hh'
      have h1 : hqLookup P x m c=pure (.early x c):=by unfold hqLookup; simp [hm]
      have h2 : ∀ V : G × Msg→ Option D,ehqLookup V x m c =
          (match V (x,m) with | some g=>(some g,earlyUpd m x g c) | none=>(none,c)):=by
        intro V; unfold ehqLookup; simp [hm]
      have hext : ∀ g t,ext (earlyUpd m x g c) t=ext c t:=by
        intro g t
        refine ext_congr_core t (fun m' => ?_) rfl
        by_cases e : m' = m
        · subst e; simp [earlyUpd,hm,MState.hon]
        · simp [earlyUpd,Function.update_of_ne e]
      simp only [h1,h2,pure_bind,lfin,bind_assoc]
      refine Eq.trans ?_ (hon_absorb hS hh (fun r0 V => Ψ (match V (x, m) with
            | some g=>(some g,earlyUpd m x g c) | none=>(none,c)) r0 V)).symm
      apply evalSPMF_bind_congr'; intro g
      apply evalSPMF_bind_congr'; intro t
      simp only [Function.update_self,hext]
      rw [hΨ (some g,earlyUpd m x g c) t.r0 t.r0 (ext c t) (Function.update (ext c t) (x,m) (some g))
        (fun _ _=>rfl) (fun q hq => ?_)]
      have hne : q ≠ (x,m):=by
        rintro rfl
        rcases hq with hq | ⟨_,hq⟩
        · simp [earlyUpd] at hq
        · exact hq (by unfold IsHon; simp [earlyUpd,MState.hon])
      rw [Function.update_of_ne hne]
  · rw [hqLookup_eq_fresh P r m c hh]
    simp only [ehqLookup_eq_fresh _ r m c hh]
    exact fresh_step hS r m c hh Ψ
theorem upd_ext_walk {c : Core G Msg D} {m : Msg} (hm : c.mst m = .untouched) (x : G)
    (κ : G × Msg→ Option (Option D)) (t : Tabs G Msg D) (a : Option D) :
    Function.update (ext (walkCore c m (some x,κ)) t) (x,m) a =
      Function.update (ext { c with cache := κ } t) (x,m) a:=by
  funext q
  by_cases e : q=(x,m)
  · subst e; simp
  · rw [Function.update_of_ne e,Function.update_of_ne e]
    have hiff : IsHon (walkCore c m (some x, κ)) q ↔ IsHon { c with cache := κ } q := by
      unfold IsHon
      by_cases hq : q.2=m
      · have hx : q.1 ≠ x:=fun h1=>e (Prod.ext h1 hq)
        simp [walkCore,hq,hm,MState.hon,Ne.symm hx]
      · simp [walkCore,Function.update_of_ne hq]
    by_cases h : IsHon { c with cache := κ } q
    · rw [ext_apply_hon t h,ext_apply_hon t (hiff.mpr h)]
    · rw [ext_apply_nhon t h, ext_apply_nhon t (fun h' => h (hiff.mp h'))]; rfl
theorem ewalk_succ_upd (P : Prm G D) (m : Msg) (v : G) (V : G × Msg→ Option D) (n i : Nat)
  (κ : G × Msg→ Option (Option D)) (hκ : κ (P.line v i,m)=none) (a : Option D) :
  ewalk P m v (Function.update V (P.line v i,m) a) (n + 1) i κ =
   match a with
   | some _=>(some (P.line v i),κ)
   | none=>ewalk P m v (Function.update V (P.line v i,m) a) n (i + 1)
     (Function.update κ (P.line v i,m) (some none)):=by
 cases a <;> simp only [ewalk,hκ,Function.update_self]
theorem walk_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    (hm : c.mst m = .untouched) (v : G) {γ : Type}
    (Φ : Core G Msg D→ (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) :
    ∀ (n i : Nat) (κ : G × Msg→ Option (Option D)),
      𝒮[walk P m v n i κ >>= fun w=>S >>= fun t => Φ (walkCore c m w) t.r0 (ext (walkCore c m w) t)] =
        𝒮[S >>= fun t => Φ (walkCore c m (ewalk P m v (ext { c with cache := κ } t) n i κ)) t.r0
          (ext { c with cache := κ } t)]:=by
  intro n
  induction n with
  | zero =>
    intro i κ
    simp only [walk,ewalk,pure_bind]
    apply evalSPMF_bind_congr'; intro t
    rw [show ext (walkCore c m (none, κ)) t = ext { c with cache := κ } t from
      ext_congr_core t (fun m' => ?_) rfl]
    by_cases e : m' = m
    · subst e; simp [walkCore,hm,MState.hon]
    · simp [walkCore,Function.update_of_ne e]
  | succ n ih =>
    intro i κ
    cases hκ : κ (P.line v i,m) with
    | some _=>simp only [walk,ewalk,hκ]; exact ih (i + 1) κ
    | none =>
      have hnh : ¬ IsHon { c with cache := κ } (P.line v i,m):=by unfold IsHon; simp [hm,MState.hon]
      refine Eq.trans ?_ (fresh_absorb hS hnh hκ (fun r0 V =>
        Φ (walkCore c m (ewalk P m v V (n + 1) i κ)) r0 V)).symm
      simp only [ewalk_succ_upd P m v _ n i κ hκ]
      simp only [walk,hκ]
      unfold accDist
      simp only [bind_assoc]
      apply evalSPMF_bind_congr'; intro b
      cases b
      · simp only [Bool.false_eq_true,↓reduceIte,pure_bind]
        rw [ih (i + 1) _]
        apply evalSPMF_bind_congr'; intro t
        rw [ext_cache_upd (c := { c with cache := κ })
          (c' := { c with cache := Function.update κ (P.line v i, m) (some none) }) t none hnh rfl rfl]
      · simp only [↓reduceIte,pure_bind,bind_assoc]
        have hhx : IsHon (walkCore c m (some (P.line v i),κ)) (P.line v i,m):=by
          unfold IsHon; simp [walkCore,MState.hon]
        refine Eq.trans (hon_absorb hS hhx (fun r0 V => Φ (walkCore c m (some (P.line v i),κ)) r0 V)) ?_
        apply evalSPMF_bind_congr'; intro g
        apply evalSPMF_bind_congr'; intro t
        rw [upd_ext_walk hm]
theorem touch_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    {γ : Type} (Φ : Core G Msg D→ (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ) (hΦ : Congr id Φ) :
    𝒮[touch P m c >>= fun c1=>S >>= fun t => Φ c1 t.r0 (ext c1 t)] =
      𝒮[S >>= fun t => Φ (etouch P m t.r0 (ext c t) c) t.r0 (ext c t)]:=by
  cases hm : c.mst m with
  | untouched =>
    have h1 : touch P m c=P.r0Dist >>= fun r0=>walk P m r0 P.T 0 c.cache >>= fun w =>
        pure (walkCore c m w):=by unfold touch; rw [hm]; rfl
    have h2 : ∀ (r0t : Msg→ G) V,etouch P m r0t V c=walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache):=by
      intro r0t V; unfold etouch; rw [hm]
    simp only [h1,h2,bind_assoc,pure_bind]
    refine Eq.trans ?_ (hS.r0 m γ (fun t =>
      Φ (walkCore c m (ewalk P m (t.r0 m) (ext c t) P.T 0 c.cache)) t.r0 (ext c t)))
    apply evalSPMF_bind_congr'; intro v
    refine (walk_step hS m c hm v Φ P.T 0 c.cache).trans ?_
    apply evalSPMF_bind_congr'; intro t
    simp only [Function.update_self]
    refine congrArg _ (hΦ _ _ _ _ _ (fun m' hu => ?_) (fun _ _ => rfl))
    have hne : m' ≠ m := by
      rintro rfl
      revert hu
      simp only [id,walkCore,Function.update_self]
      split <;> simp
    simp [Function.update_of_ne hne]
  | _ =>
    have h1 : touch P m c=pure c:=by unfold touch; rw [hm]
    have h2 : ∀ (r0t : Msg→ G) V,etouch P m r0t V c=c:=by intro r0t V; unfold etouch; rw [hm]
    simp only [h1,h2,pure_bind]
theorem sign_step {P : Prm G D} {S : ProbComp (Tabs G Msg D)} (hS : Absorbs P S) (m : Msg) (c : Core G Msg D)
    {γ : Type} (Ψ : Option (G × D) × Core G Msg D→ (Msg→ G)→ (G × Msg→ Option D)→ ProbComp γ)
    (hΨ : Congr Prod.snd Ψ) :
    𝒮[sfin P m (signLookup m c) >>= fun p=>S >>= fun t => Ψ p t.r0 (ext p.2 t)] =
      𝒮[S >>= fun t => Ψ (esignLookup (ext c t) m c) t.r0 (ext c t)]:=by
  cases hm : c.mst m with
  | hidden x =>
    have h1 : signLookup m c = .fresh x c:=by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg→ Option D,esignLookup V m c =
        (match V (x,m) with | some g=>(some (x,g),freshUpd m x g c) | none=>(none,c)):=by
      intro V; unfold esignLookup; rw [hm]
    have hext : ∀ g t,ext (freshUpd m x g c) t=ext c t:=by
      intro g t
      refine ext_congr_core t (fun m' => ?_) rfl
      by_cases e : m' = m
      · subst e; simp [freshUpd,hm,MState.hon]
      · simp [freshUpd,Function.update_of_ne e]
    have hh : IsHon c (x,m):=by unfold IsHon; simp [hm,MState.hon]
    simp only [h1,h2,sfin,bind_assoc,pure_bind]
    refine Eq.trans ?_ (hon_absorb hS hh (fun r0 V => Ψ (match V (x, m) with
      | some g=>(some (x,g),freshUpd m x g c) | none=>(none,c)) r0 V)).symm
    apply evalSPMF_bind_congr'; intro g
    apply evalSPMF_bind_congr'; intro t
    simp only [Function.update_self,hext]
    rw [hΨ (some (x,g),freshUpd m x g c) t.r0 t.r0 (ext c t) (Function.update (ext c t) (x,m) (some g))
      (fun _ _=>rfl) (fun q hq => ?_)]
    have hne : q ≠ (x,m):=by
      rintro rfl
      rcases hq with hq | ⟨_,hq⟩
      · simp [freshUpd] at hq
      · exact hq (by unfold IsHon; simp [freshUpd,MState.hon])
    rw [Function.update_of_ne hne]
  | earlyHit x g k =>
    have h1 : signLookup m c = .fin (some (x,g))
        { c with mst:=Function.update c.mst m (.signedEarly x g k),sd:=g :: c.sd }:=by
      unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg→ Option D,esignLookup V m c=(some (x,g),
        { c with mst:=Function.update c.mst m (.signedEarly x g k),sd:=g :: c.sd }):=by
      intro V; unfold esignLookup; rw [hm]
    have hext : ∀ t, ext { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd } t =
        ext c t:=by
      intro t
      refine ext_congr_core t (fun m' => ?_) rfl
      by_cases e : m' = m
      · subst e; simp [hm,MState.hon]
      · simp [Function.update_of_ne e]
    simp only [h1,h2,sfin,pure_bind,hext]
  | untouched =>
    have h1 : signLookup m c = .fin none c:=by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg→ Option D,esignLookup V m c=(none,c):=by intro V; unfold esignLookup; rw [hm]
    simp only [h1,h2,sfin,pure_bind]
  | noHon =>
    have h1 : signLookup m c = .fin none c:=by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg→ Option D,esignLookup V m c=(none,c):=by intro V; unfold esignLookup; rw [hm]
    simp only [h1,h2,sfin,pure_bind]
  | signedFresh x g =>
    have h1 : signLookup m c = .fin (some (x,g)) c:=by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg→ Option D,esignLookup V m c=(some (x,g),c):=by
      intro V; unfold esignLookup; rw [hm]
    simp only [h1,h2,sfin,pure_bind]
  | signedEarly x g k =>
    have h1 : signLookup m c = .fin (some (x,g)) c:=by unfold signLookup; rw [hm]
    have h2 : ∀ V : G × Msg→ Option D,esignLookup V m c=(some (x,g),c):=by
      intro V; unfold esignLookup; rw [hm]
    simp only [h1,h2,sfin,pure_bind]
end ShrincsGolfCandidate.S2795.Eager
end

