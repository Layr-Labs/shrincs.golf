import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointForward
namespace ShrincsGolfCandidate.Sparse2928.Sticky
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open JointSecurity JointForward
open scoped ENNReal
set_option maxRecDepth 10000
set_option maxHeartbeats 460000

def Flags (a b : Combined) : Prop :=
  (a.1.2 = true → b.1.2 = true) ∧ (a.2.2 = true → b.2.2 = true)

def Hit (sk : SecretKey) (s : Running) (v : Combined) : Prop :=
  (∃ q ∈ s.credit.calls, UpperSecurity.SecretHit sk q) ∨ v.1.2=true ∨ v.2.2=true

private theorem query_flags (g : Table Site) (base : Hash) (q : JointSpec.Domain) (a : Combined)
    (z : _) (ran : z∈support (JointForward.run g base (JointSpec.query q) a)) :
    Flags a (z.1.2,z.2) := by
  rcases q with q|q
  · rw [tape_query] at ran
    simp only [drive,StateT.run,mem_support_bind_iff,mem_support_pure_iff] at ran
    obtain ⟨v,⟨out,_,rfl⟩,rfl⟩:=ran
    exact ⟨id,fun h=>by simp [h]⟩
  · have lifted : inBlind ((Blind Site).query q) = JointSpec.query (.inr q) := by
      simp only [inBlind,simulateQ_spec_query]
    rw [←lifted,blind_run,support_map] at ran
    obtain ⟨out,head,rfl⟩:=ran
    refine ⟨?_,id⟩
    intro first
    rcases a with ⟨⟨record,flag⟩,drv⟩
    change flag = true at first
    subst flag
    exact flag_sticky g base ((Blind Site).query q) record out head

theorem supported {α : Type} (g : Table Site) (base : Hash) (p : OracleComp JointSpec α)
    (a : Combined) (z : _) (ran : z∈support (JointForward.run g base p a)) :
    z.1.1∈support p ∧ Flags a (z.1.2,z.2) := by
  induction p using OracleComp.inductionOn generalizing a z with
  | pure x =>
    rw [run_pure,mem_support_pure_iff] at ran
    subst z
    exact ⟨by simp, id, id⟩
  | query_bind q k ih =>
    rw [run_bind,mem_support_bind_iff] at ran
    obtain ⟨head,one,rest⟩:=ran
    obtain ⟨mem,mono⟩:=ih head.1.1 _ _ rest
    have fst:=query_flags g base q a head one
    exact ⟨(mem_support_bind_iff ..).mpr ⟨head.1.1,by simp,mem⟩,mono.1 ∘ fst.1,mono.2 ∘ fst.2⟩

theorem signingCalls {α : Type} (p : OracleComp (Blind Site) α) (c : Credit)
    (out : Option α × Credit) (ran : out ∈ support (signingReads p c)) :
    ∀ q ∈ c.calls,q ∈ out.2.calls := by
  induction p using OracleComp.inductionOn generalizing c out with
  | pure x =>
    have e : out=(some x,c) := by simpa only [signingReads,construct_pure,mem_support_pure_iff] using ran
    rw [e];exact fun _ h=>h
  | query_bind q k ih =>
    rw [signingReads,construct_query_bind] at ran
    cases h:underlying q with
    | none =>
      simp only [h,mem_support_bind_iff] at ran
      obtain ⟨y,_,done⟩:=ran
      exact ih y c out done
    | some addr =>
      by_cases empty:c.left=0
      · simp only [h,empty,if_true,mem_support_pure_iff] at ran
        rw [ran];exact fun _ t=>t
      · simp only [h,empty,if_false,mem_support_bind_iff] at ran
        obtain ⟨y,_,done⟩:=ran
        exact fun z hz=>ih y (spend addr c) out done z (List.mem_cons_of_mem _ hz)

theorem moveCalls (hi : HighTable Site) (q : Play.Domain) (s : Running) (out : _)
    (ran : out ∈ support (JointSecurity.move hi q s)) : ∀ p ∈ s.credit.calls,p ∈ out.2.credit.calls := by
  rcases q with (⟨coin|hash⟩|msg)
  · simp only [JointSecurity.move,mem_support_bind_iff,mem_support_pure_iff] at ran
    obtain ⟨_,_,rfl⟩:=ran;exact fun _ h=>h
  · by_cases empty : s.credit.left=0
    · simp only [JointSecurity.move,empty,if_true,mem_support_pure_iff] at ran
      rw [ran];exact fun _ h=>h
    · by_cases t : _root_.Sparse2928.tag hash=3
      · simp only [JointSecurity.move,empty,if_false,t,if_true,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨_,_,rfl⟩:=ran;exact fun _ h=>List.mem_cons_of_mem _ h
      · simp only [JointSecurity.move,empty,if_false,t,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨⟨_,_⟩,_,rfl⟩:=ran;exact fun _ h=>List.mem_cons_of_mem _ h
  · by_cases full : LIFETIME≤s.log.length
    · simp only [JointSecurity.move,full,if_true,mem_support_pure_iff] at ran
      rw [ran];exact fun _ h=>h
    · simp only [JointSecurity.move,full,if_false,mem_support_bind_iff] at ran
      obtain ⟨row,_,⟨ans,c⟩,read,last⟩:=ran
      have keep:=signingCalls (reply s.hist s.shadow.seen row) s.credit (ans,c) read
      cases ans with
      | none =>
        simp only [mem_support_pure_iff] at last;rw [last];exact keep
      | some got =>
        rcases got with ⟨sig,hist,seen⟩
        simp only [mem_support_pure_iff] at last;rw [last];exact keep

theorem move (g : Table Site) (base : Hash) (hi : HighTable Site) (sk : SecretKey) (s : Running)
    (a : Combined) (q : Play.Domain) (z : _) (ran : z∈support (JointForward.run g base (JointSecurity.move hi q s) a)) :
    Hit sk s a → Hit sk z.1.1.2 (z.1.2,z.2) := by
  obtain ⟨actual,flags⟩:=supported _ _ _ _ _ ran
  rintro (⟨p,had,key⟩|circuit|advance)
  · exact Or.inl ⟨p,moveCalls hi q s _ actual p had,key⟩
  · exact Or.inr (Or.inl (flags.1 circuit))
  · exact Or.inr (Or.inr (flags.2 advance))

theorem play {α : Type} (g : Table Site) (base : Hash) (hi : HighTable Site) (sk : SecretKey)
    (p : OracleComp Play α) (s : Running) (a : Combined) (z : _)
    (ran : z∈support (JointForward.run g base (JointSecurity.play hi p s) a)) :
    Hit sk s a → Hit sk z.1.1.2 (z.1.2,z.2) := by
  intro bad
  induction p using OracleComp.inductionOn generalizing s a z with
  | pure x =>
    simp only [JointSecurity.play,construct_pure,run_pure,mem_support_pure_iff] at ran
    rw [ran];exact bad
  | query_bind q k ih =>
    simp only [JointSecurity.play,construct_query_bind,run_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨⟨⟨result,next⟩,mon⟩,drv⟩,head,tail⟩:=ran
    have step:=move g base hi sk s a q _ head bad
    cases result with
    | none =>
      simp only [run_pure,mem_support_pure_iff] at tail;rw [tail];exact step
    | some x =>exact ih x next (mon,drv) z tail step

theorem one {α : Type} (g : Table Site) (base : Hash) (hi : HighTable Site) (sk : SecretKey)
    (p : OracleComp Play α) (s : Running) (a : Combined) (bad : Hit sk s a)
    (event : ((Option α × Running) × Monitor) × Driver → Prop)
    (includes : ∀ z,Hit sk z.1.1.2 (z.1.2,z.2) → event z) :
    Pr[event | JointForward.run g base (JointSecurity.play hi p s) a]=1 := by
  apply probEvent_eq_one_iff.mpr
  exact ⟨by simp,fun z hz=>includes z (play g base hi sk p s a z hz bad)⟩

end ShrincsGolfCandidate.Sparse2928.Sticky
#print axioms ShrincsGolfCandidate.Sparse2928.Sticky.one
