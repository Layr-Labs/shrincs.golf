import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCoverage
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3 V3.SparseAdvance V3.Requests
open PublicSign PublicVerify
open SampleTape (Fields signingHistory acceptedField)
set_option maxHeartbeats 240000
set_option maxRecDepth 5500

theorem row_field (r : Row) : (rowResult r).map Prod.snd = acceptedField r := by
  unfold rowResult acceptedField
  cases stop r with
  | none=>rfl
  | some c=>
    simp only [Option.bind_some]
    cases SampleTape.decode (r.2 (Fin.ofNat _ c)) <;> rfl

/-- The accepted digest of a signing row, when there is one, was drawn on the independent tape. -/
def FromTape (all : List Row) (r : Row) : Prop := ∀ d, acceptedField r = some d → d ∈ signingHistory all

theorem fromTape_of_mem {all : List Row} {r : Row} (member : r∈all) : FromTape all r :=
  fun _ field => List.mem_filterMap.mpr ⟨r,member,field⟩

/-- The row a signer actually uses replays earlier rejected answers, so its accepted digest is
    still the first accepted digest of the tape row behind it (after the public selective-salt
    proof of the 2,940-byte V3 entry, 792bdbac). -/
theorem effective_fromTape (s : SparseAdvance.State) (m : Message) (tape : List Row) (r : Row)
    (member : r∈tape) : FromTape tape (effective s m r) := by
  intro d used
  cases found : stop (effective s m r) with
  | none => simp only [acceptedField,found,Option.bind_none] at used; cases used
  | some k =>
    have win : V3.SparseSalt.first (effective s m r).2=some (Fin.ofNat _ k) := by
      change (stop _).map (Fin.ofNat _)=_
      rw [found];rfl
    obtain ⟨j,jwin,answerEq⟩:=effective_covered s m r _ win
    change (stop r).map (Fin.ofNat _)=some j at jwin
    cases orig : stop r with
    | none => rw [orig] at jwin;cases jwin
    | some n =>
      simp only [orig,Option.map_some,Option.some.injEq] at jwin
      rw [←jwin] at answerEq
      apply List.mem_filterMap.mpr
      refine ⟨r,member,?_⟩
      simpa only [acceptedField,found,orig,Option.bind_some,answerEq] using used

def InTape (all : List Row) (st : SparseAdvance.State) : Prop := ∀ (m : Message) (r : Row), st.signed m = some r → FromTape all r

theorem install_within (all : List Row) (st : SparseAdvance.State) (prev : InTape all st)
    (m : Message) (r : Row) (member : FromTape all r) : InTape all (install st m r) := by
  intro n w got
  by_cases same:n=m
  · subst n
    have eq : r=w:=by simpa only [install,Function.update_self,Option.some.injEq] using got
    exact eq ▸ member
  · exact prev n w (by simpa only [install,Function.update_of_ne same] using got)

theorem signFrom_origin (all tail : List Row) (st : SparseAdvance.State)
    (prev : InTape all st) (sub : tail⊆all) (m : Message) (freshRoom : st.signed m=none→tail≠[])
    (z : Row×SparseAdvance.State×List Row) (ran : z∈support (signFrom st m tail)) :
    FromTape all z.1 ∧ InTape all z.2.1 ∧ z.2.2⊆all ∧ tail.length≤z.2.2.length+1 ∧
      z.2.1.signed m=some z.1 := by
  cases assigned:st.signed m with
  | some r =>
    simp only [signFrom,assigned,mem_support_pure_iff] at ran;subst z
    exact ⟨prev m r assigned,prev,sub,Nat.le_succ _,assigned⟩
  | none =>
    cases tail with
    | nil=>exact (freshRoom assigned rfl).elim
    | cons r t=>
      simp only [signFrom,assigned,mem_support_pure_iff] at ran;subst z
      have got : FromTape all (effective st m r):=effective_fromTape st m all r (sub (List.mem_cons_self ..))
      exact ⟨got,install_within all st prev m _ got,fun _ h=>sub (List.mem_cons_of_mem _ h),
        Nat.le_refl _,by simp only [install,Function.update_self]⟩

theorem history_within (tape : List Row) (h : Hash) (sk : SecretKey) (hist : Histories)
    (old : hist.1⊆signingHistory tape) (r : Row) (member : FromTape tape r) :
    (newHistories h sk hist (rowResult r)).1 ⊆ signingHistory tape := by
  cases pair:rowResult r with
  | none=>exact old
  | some x=>
    rcases x with ⟨c,t⟩
    have eq:=row_field r
    rw [pair] at eq
    have field : t∈signingHistory tape:=member t eq.symm
    intro v hv
    rcases List.mem_cons.mp hv with e|tail
    · exact e ▸ field
    · exact old tail

theorem terminal_logged (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (st : V3.SparseAdvance.State) (coh : V3.SparseAdvance.Coherent st)
    (h : Hash) (hh : h=hybrid (Frames.seed sk) l u (V3.SparseSignedCache.signedHash base sk st))
    (log : List (Message × Wire.Signature)) (hist : List Fields) (tape : List Row)
    (old : hist⊆signingHistory tape)
    (issued : ∀ m row,st.signed m=some row→∃ s,(m,s)∈log ∧ run h (PublicSign.sign sk m)=some s)
    (m : Message) (s : Wire.Signature) (p : Wire.Decoded) (parsed : Wire.decodeNodes s=some p)
    (facts : ∃t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute (asPast hist) t)
    (tag : _root_.Sparse2928.tag (UpperSecurity.msgQuery m p)=3)
    (cache : st.cache (UpperSecurity.msgQuery m p)=some (h (UpperSecurity.msgQuery m p)))
    (cert : CertifiedDigestCache (signingHistory tape) st) : (m,s)∈log := by
  rcases prior_or_fresh l u base sk st coh h hh log hist issued m s p parsed facts with logged|⟨fresh,listed⟩
  · exact logged
  · exact (fresh_impossible _ st cert _ _ tag cache fresh (SampleTape.list_mono old _ listed)).elim

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.terminal_logged
