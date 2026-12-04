import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRequests

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyRequests

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung AssemblyGame AssemblyInv

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem runLedgerInvariant (g : GTable) (ok : Allowed) (inv : Seen → St7 → Prop)
    (step : ∀ (op : MSpec.Domain) s st, inv s st →
      ∀ z ∈ support ((simulateQ (H7 g) (labelImpl op)).run st), ok op z.1 ∧ inv (record s op z.1) z.2)
    {α : Type} {post : α → Seen → Prop} (p : MProg α) (s : Seen) (hp : Ledger ok post p s)
    (st : St7) (hs : inv s st) : ∀ z ∈ support ((simulateQ (H7 g) (simulateQ labelImpl p)).run st),
      ∃ fin, post z.1 fin ∧ inv fin z.2 := by
  induction p using OracleComp.inductionOn generalizing s st with
  | pure val =>
    intro z hz; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z; exact ⟨s, hp, hs⟩
  | query_bind op cont ih =>
    intro z hz
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨ha, hi⟩ := step op s st hs v hv
    exact ih v.1 _ (hp v.1 ha) _ hi z hz

private theorem persists (g : GTable) {α : Type} (p : LProg3 α) (st : St7) (z : α × St7)
    (hz : z ∈ support ((simulateQ (H7 g) p).run st)) (m : Message) (hm : st.2.out m ≠ none) :
    z.2.2.out m ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hm
  have he := TapeOrigin.out_mono_run nD ((hbK g).parallelStateT (LayerDigest.layer nL))
    p st.1 st.2 m o ho z hz
  rw [he]; exact Option.some_ne_none _

theorem signStored (g : GTable) (m : Message) (st : St7) (z : _ × St7)
    (hz : z ∈ support ((simulateQ (H7 g) (signL3 m)).run st)) : z.2.2.out m ≠ none := by
  obtain ⟨tail, he, _⟩ := signDecomp g m
  rw [he, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨step, hstep, hz⟩ := hz
  rw [drequestL, simulateQ_spec_query] at hstep
  obtain ⟨mid, hmid, rfl⟩ := digestView g (.request m) st step hstep
  apply persists g (tail mid.1) _ z hz
  change mid.2.out m ≠ none
  rw [TapeOrigin.requestStep_out mid hmid]; exact Option.some_ne_none _

private def stored (s : Seen) (st : St7) : Prop := ∀ m ∈ messages s.1, st.2.out m ≠ none

private theorem markedStored (g : GTable) (op : MSpec.Domain) (s : Seen) (st : St7) (hs : stored s st)
    (z : _ × St7) (hz : z ∈ support ((simulateQ (H7 g) (labelImpl op)).run st)) : stored (record s op z.1) z.2 := by
  have hold := fun m (hm : m ∈ messages s.1) => persists g _ st z hz m (hs m hm)
  rcases op with (coin | q) | (u | m) <;> try exact hold
  intro other hm
  by_cases he : other = m
  · subst other; exact signStored g m st z hz
  · apply hold; simpa [record, messages, he] using hm

theorem requestsDigest : AssemblyTerminal.RequestsDigest := by
  intro a Q t g w hw b rq hres
  obtain ⟨fin, hfin, hs⟩ := runLedgerInvariant g (fun _ _ => True) stored
    (fun op s st hi z hz => ⟨trivial, markedStored g op s st hi z hz⟩)
    _ ([], []) (ledgerRequests a Q) (st0 t) (by intro m hm; cases hm) w hw
  rw [show rq = messages fin.1 from hfin (b, rq) hres]; exact hs

end ShrincsGolfCandidate.BigRung.Sec.AssemblyRequests

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRequests.requestsDigest
