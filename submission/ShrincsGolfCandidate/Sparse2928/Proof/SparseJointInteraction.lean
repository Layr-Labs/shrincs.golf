import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCache
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointWord
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore PublicSign PublicVerify
set_option maxHeartbeats 260000
set_option maxRecDepth 6400

abbrev Play := World + SigningSpec Images.sizes
abbrev JointSpec := V3.SparseAdvance.TapeSpec + Blind Site

def inBlind {α : Type} (p : OracleComp (Blind Site) α) : OracleComp JointSpec α :=
  simulateQ (fun q=> (liftM (JointSpec.query (.inr q)) : OracleComp JointSpec _)) p

structure Credit where
  left : Nat
  calls : List Query

def underlying : (Blind Site).Domain → Option Query
  | .inl (.inl (.inr q))=>some q
  | .inr (q,_)=>some q
  | _=>none

def spend (q : Query) (c : Credit) : Credit := ⟨c.left-1,q::c.calls⟩

/-- Reveal and guess operations are internal monitor work; actual oracle reads
    inside a signature consume the same finite public work allowance. -/
noncomputable def signingReads {α : Type} (p : OracleComp (Blind Site) α) :
    Credit → OracleComp JointSpec (Option α × Credit) :=
  OracleComp.construct (fun x c=>pure (some x,c)) (fun q _ rec c=>do
    if let some h:=underlying q then
      if c.left=0 then return (none,c)
      let y←JointSpec.query (.inr q)
      rec y (spend h c)
    else
      let y←JointSpec.query (.inr q)
      rec y c) p

theorem signingReads_budget {α : Type} (p : OracleComp (Blind Site) α) (c : Credit)
    (out : Option α × Credit) (ran : out∈support (signingReads p c)) :
    out.2.calls.length + out.2.left = c.calls.length+c.left := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x =>
    have e:out=(some x,c):=by simpa only [signingReads,construct_pure,mem_support_pure_iff] using ran
    rw [e]
  | query_bind q k ih =>
    rw [signingReads,construct_query_bind] at ran
    cases h:underlying q with
    | none =>
      simp only [h,mem_support_bind_iff] at ran
      obtain ⟨y,_,done⟩:=ran
      exact ih y c done
    | some addr =>
      by_cases empty:c.left=0
      · simp only [h,empty,if_true,mem_support_pure_iff] at ran;rw [ran]
      · simp only [h,empty,if_false,mem_support_bind_iff] at ran
        obtain ⟨y,_,done⟩:=ran
        rw [ih y (spend addr c) done]
        simp only [spend,List.length_cons];omega

structure Running where
  shadow : State Site
  hist : Histories
  credit : Credit
  log : SigningLog Images.sizes

noncomputable def move (hi : HighTable Site) : (q : Play.Domain) → Running →
    OracleComp JointSpec (Option (Play.Range q) × Running)
  | .inl (.inl n),s=>do
    let y←JointSpec.query (.inl (.inl (.inl n)))
    pure (some y,s)
  | .inl (.inr q),s=>do
    if s.credit.left=0 then return (none,s)
    let next:={s with credit:=spend q s.credit}
    if _root_.Sparse2928.tag q=3 then
      let y←JointSpec.query (.inl (.inl (.inr q)))
      let circuit:={s.shadow with cache:=s.shadow.cache.cacheQuery q y}
      return (some y,{next with shadow:=circuit})
    let (y,newState)←inBlind (request registered hi q s.shadow)
    return (some y,{next with shadow:=newState})
  | .inr m,s=>do
    if LIFETIME≤s.log.length then return (none,s)
    let row←JointSpec.query (.inl (.inr m))
    let (ans,credit)←signingReads (reply s.hist s.shadow.seen row) s.credit
    let some (sig,hist,seen):=ans | return (none,{s with credit:=credit})
    return (some sig,⟨{s.shadow with seen:=seen},hist,credit,⟨m,sig⟩::s.log⟩)

noncomputable def play {α : Type} (hi : HighTable Site) (p : OracleComp Play α) :
    Running → OracleComp JointSpec (Option α×Running) :=
  OracleComp.construct (fun x s=>pure (some x,s)) (fun q _ rec s=>do
    let (v,next)←move hi q s
    match v with
    | none=>pure (none,next)
    | some y=>rec y next) p

noncomputable def proposal (a : Adversary Images.sizes) (pk : PublicKey) :
    OracleComp Play (Option (Forgery Images.sizes)×Bool) := do
  let some f←a pk | return (none,false)
  let verdict←liftM (liftM (verify f.message pk f.signature) : OracleComp World _)
  return (some f,verdict.isSome)

noncomputable def jointGame (a : Adversary Images.sizes) (hi : HighTable Site) (Q : Nat) := do
  let seen←inBlind startDisclosure
  play hi (proposal a (issuedPublicKey seen)) ⟨⟨seen,∅⟩,([],[]),⟨Q-364031,[]⟩,[]⟩


def total (s : Running) := s.credit.calls.length + s.credit.left

theorem move_budget (hi : HighTable Site) (q : Play.Domain) (s : Running)
    (out : Option (Play.Range q) × Running) (ran : out∈support (move hi q s)) :
    total out.2=total s := by
  rcases q with (⟨coin|hash⟩|msg)
  · simp only [move,mem_support_bind_iff,mem_support_pure_iff] at ran
    obtain ⟨_,_,rfl⟩:=ran;rfl
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true,mem_support_pure_iff] at ran;rw [ran]
    · by_cases t:_root_.Sparse2928.tag hash=3
      · simp only [move,empty,if_false,t,if_true,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨_,_,rfl⟩:=ran
        simp only [total,spend,List.length_cons];omega
      · simp only [move,empty,if_false,t,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨⟨_,_⟩,_,rfl⟩:=ran
        simp only [total,spend,List.length_cons];omega
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true,mem_support_pure_iff] at ran;rw [ran]
    · simp only [move,full,if_false,mem_support_bind_iff] at ran
      obtain ⟨row,_,⟨ans,c⟩,read,last⟩:=ran
      have budget:=signingReads_budget (reply s.hist s.shadow.seen row) s.credit (ans,c) read
      cases ans with
      | none =>
        simp only [mem_support_pure_iff] at last;rw [last];exact budget
      | some got =>
        rcases got with ⟨sig,hist,seen⟩
        simp only [mem_support_pure_iff] at last;rw [last];exact budget

theorem play_budget {α : Type} (hi : HighTable Site) (p : OracleComp Play α) (s : Running)
    (out : Option α × Running) (ran : out∈support (play hi p s)) : total out.2=total s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    have z : out=(some x,s):=by simpa only [play,construct_pure,mem_support_pure_iff] using ran
    rw [z]
  | query_bind q k ih =>
    simp only [play,construct_query_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨v,st⟩,head,tail⟩:=ran
    have step:=move_budget hi q s (v,st) head
    cases v with
    | none =>
      simp only [mem_support_pure_iff] at tail;rw [tail];exact step
    | some x =>exact (ih x st tail).trans step

theorem game_calls (a : Adversary Images.sizes) (hi : HighTable Site) (Q : Nat)
    (out : _) (ran : out∈support (jointGame a hi Q)) : out.2.credit.calls.length≤Q-364031 := by
  simp only [jointGame,mem_support_bind_iff] at ran
  obtain ⟨seen,_,tail⟩:=ran
  have budget:=play_budget hi (proposal a (issuedPublicKey seen)) _ out tail
  simp only [total,List.length_nil,Nat.zero_add] at budget
  omega

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.signingReads_budget
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.game_calls
