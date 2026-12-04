import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCoupling
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCredit
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOrigin

namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity PublicSign PublicVerify
open V3.SecPlanting (Words)
set_option maxHeartbeats 460000
set_option maxRecDepth 9500
set_option exponentiation.threshold 530
attribute [local irreducible] PublicSign.sign PublicVerify.verify PublicKeygen.keygen
variable {E : Finset Query}

noncomputable def signNext (t:Tables E) (memo:QueryCache HashSpec) (w:Words E) (s:Running) (m:Message) (row:SparseAdvance.Row) : Running :=
  let h:=t.complete memo w
  let hs:=newHistories h t.key s.hist (rowResult row)
  let seen:=stored t.lo (asPast hs.1) hs.2
  ⟨{s.shadow with seen:=seen},hs,SignCredit.charge (SignCredit.charged h t.key (rowResult row)) s.credit,
    ⟨m,run h (PublicSign.sign t.key m)⟩::s.log⟩

private theorem next_links (t:Tables E) (memo nm:QueryCache HashSpec) (d nd:SparseAdvance.State)
    (s:Running) (links:Links t memo d s) (m:Message) (row:SparseAdvance.Row)
    (coh:SparseAdvance.Coherent nd) (inv:JointOpening.DigestMemo t.key nm nd)
    (ext:SparseAdvance.Extends d nd) (at_m:nd.signed m=some row)
    (carry:∀ n r,d.signed n=some r → nd.signed n=some r)
    (back:∀ n,n≠m→nd.signed n=d.signed n) (w:Words E):
    Links t nm nd (signNext t nm w s m row):=by
  let h:=t.complete nm w
  let hs:=newHistories h t.key s.hist (rowResult row)
  have cache (dig:Hash):=cache_extension t.lo t.normal dig s.shadow d nd ext links.matched (links.circuit dig)
  refine ⟨inv,coh,links.safe,(cache t.normal).1,?_,stored_sync t.lo (asPast hs.1) hs.2,?_,?_,?_⟩
  · intro dig
    exact (after_release t.lo (plainResidual t.normal dig nd) (asPast hs.1) hs.2 s.shadow (cache dig).2).1
  · intro z
    change UpperSecurity.Recorded (UpperSecurity.signedTable (t.complete nm z) t.key) hs.2
    rw [same_table t nm nm z w]
    apply next_recorded h t.key s.hist
    rw [same_table t nm memo w w]
    exact links.recorded w
  · intro n r got z
    change (⟨n,run (t.complete nm z) (PublicSign.sign t.key n)⟩ : Sigma (SigningSpec Images.sizes).Range)∈
      ⟨m,run (t.complete nm w) (PublicSign.sign t.key m)⟩::s.log
    by_cases eq:n=m
    · subst n
      have stable:=row_signature_stable t.key t.lower t.upper t.normal E m row nd nd coh coh nm nm inv inv z w at_m at_m
      exact List.mem_cons.mpr (Or.inl (congrArg (fun sig=>Sigma.mk (β:=(SigningSpec Images.sizes).Range) m sig) stable))
    · exact List.mem_cons_of_mem _ (same_log t memo nm d nd s links coh inv n r (back n eq ▸ got) got z)
  · intro v present
    have prior (v') (member:v'∈s.hist.1):∃ n r,nd.signed n=some r ∧ SampleTape.acceptedField r=some v':=by
      obtain ⟨n,r,signed,seen⟩:=links.origins v' member
      exact ⟨n,r,carry n r signed,seen⟩
    change v∈(newHistories h t.key s.hist (rowResult row)).1 at present
    cases e:rowResult row with
    | none=>rw [e] at present;exact prior v present
    | some p=>
      rcases p with ⟨ctr,field⟩
      rw [e] at present
      rcases List.mem_cons.mp present with hit|old
      · subst v
        have compatible:=row_field row
        rw [e] at compatible
        exact ⟨m,row,at_m,compatible.symm⟩
      · exact prior v old

theorem links_sign_repeat (t:Tables E) (memo:QueryCache HashSpec) (d:SparseAdvance.State) (s:Running)
    (links:Links t memo d s) (m:Message) (row:SparseAdvance.Row) (entry:d.signed m=some row) (w:Words E):
    Links t memo d (signNext t memo w s m row):=
  next_links t memo memo d d s links m row links.digestOK links.memo_agrees (fun _ _ hit=>hit) entry
    (fun _ _ got=>got) (fun _ _=>rfl) w

theorem links_sign_fresh (t:Tables E) (memo:QueryCache HashSpec) (d:SparseAdvance.State) (s:Running)
    (links:Links t memo d s) (m:Message) (row:SparseAdvance.Row) (unsigned:d.signed m=none) (safe:¬SparseAdvance.advance d m row) (w:Words E):
    let nm:=(SparseAdvance.install (JointOpening.withPrfMemo t.key memo d m row.1) m row).cache
    Links t nm (SparseAdvance.install d m row) (signNext t nm w s m row):=by
  intro nm
  apply next_links t memo nm d _ s links m row (SparseAdvance.install_coherent links.digestOK m row)
    (links.memo_agrees.installed m row) (SparseAdvance.install_extends d m row safe)
  · simp only [SparseAdvance.install,Function.update_self]
  · intro n rr got
    by_cases eq:n=m
    · subst n;rw [unsigned] at got;cases got
    · simpa only [SparseAdvance.install,Function.update_of_ne eq] using got
  · intro n ne;simp only [SparseAdvance.install,Function.update_of_ne ne]

end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.links_sign_repeat
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.links_sign_fresh
