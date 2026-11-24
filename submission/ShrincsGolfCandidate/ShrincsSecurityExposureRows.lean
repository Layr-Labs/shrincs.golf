import ShrincsGolfCandidate.ShrincsSecurityStatePaths
import ShrincsGolfCandidate.ShrincsSecurityExposure
import ShrincsGolfCandidate.ShrincsSecuritySigningRows
/-! Each completed adaptive signing call appends exactly its message, randomizer and digest to the row trace used in the verification certificate. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExposureRows
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityStatePaths ShrincsSecurityExposure
open ShrincsSecuritySigningRows (Row)
open ShrincsSecurityDigestSignature (Node)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
abbrev Log := ShrincsSecurityExactDigestFresh.Log
abbrev Bits := ShrincsCompact.Signature
abbrev Input := World + SigningSpec ShrincsPrivateGame.sizes

variable {σ : Type} (step : Step Exposed σ) (rows : σ → List Row) (root : Node) (signature : BitVec 256 → BitVec 256 → Bits)
structure Laws : Prop where
  coin : ∀ n s y t, step (.inl (.inl (.inl n))) s y t → rows t=rows s
  publicCall : ∀ q s y t, step (.inl (.inl (.inr (.inl q)))) s y t → rows t=rows s
  keygen : ∀ s y t, step (.inr .keygen) s y t → y=ShrincsBytes.pack root ∧ rows t=rows s
  rootValue : ∀ s y t, step (.inr .root) s y t → y=root ∧ rows t=rows s
  pair : ∀ m s r d t, step (.inl (.inr (root,m))) s (r,d) t → rows t=⟨m,r,d⟩::rows s
  sign : ∀ r d s y t, step (.inr (.signature r d)) s y t → y=signature r d ∧ rows t=rows s

private theorem forward_one (law : Laws step rows root signature) (q : World.Domain) (s t : σ) (y : World.Range q) (h : Path step (forward q) s y t) : rows t=rows s := by
  cases q with
  | inl n => apply law.coin n s y t; exact (query_iff step _ _ _ _).mp h
  | inr r => apply law.publicCall r s y t; exact (query_iff step _ _ _ _).mp h

private theorem signed_one (law : Laws step rows root signature) (m : Message) (s t : σ) (y : Bits) (h : Path step (sign m) s y t) :
    ∃ r d, y=signature r d ∧ rows t = ⟨m,r,d⟩::rows s := by
  rw [sign,bind_iff] at h; obtain ⟨pk,u,hp,h⟩ := h
  obtain ⟨rfl,hu⟩ := law.rootValue s pk u ((query_iff step _ _ _ _).mp hp)
  rw [bind_iff] at h; obtain ⟨⟨r,d⟩,v,hr,hz⟩ := h
  have hv := law.pair m u r d v ((query_iff step _ _ _ _).mp hr)
  obtain ⟨hy,ht⟩ := law.sign r d v y t ((query_iff step _ _ _ _).mp hz)
  exact ⟨r,d,hy,ht.trans (hv.trans (congrArg (List.cons _) hu))⟩

def entries (signature : BitVec 256 → BitVec 256 → Bits) (rs : List Row) : Log := rs.map (fun e => ⟨e.message,some (signature e.randomizer e.digest)⟩)

private theorem handler (law : Laws step rows root signature) (q : Input.Domain) (s t : σ) (z : Input.Range q × Log)
    (hit : Path step ((handlers q).run) s z t) : ∃ rs, rows t=rs.reverse++rows s ∧ z.2=entries signature rs := by
  cases q with
  | inl q =>
    change Path step ((fun val => (val,([] : Log))) <$> forward q) s z t at hit
    obtain ⟨y,hy,rfl⟩ := (mapped _ _ _ _ _ _).mp hit
    exact ⟨[],forward_one _ _ _ _ law q s t y hy,rfl⟩
  | inr m =>
    change Path step ((signing m).run) s z t at hit
    rw [signing,QueryImpl.run_withLogging_apply] at hit
    rw [bind_iff] at hit; obtain ⟨result,u,hs,hend⟩ := hit
    obtain ⟨rfl,rfl⟩ := hend
    obtain ⟨y,hy,rfl⟩ := (mapped _ _ _ _ _ _).mp hs
    obtain ⟨r,d,he,hrows⟩ := signed_one _ _ _ _ law m s _ y hy
    exact ⟨[⟨m,r,d⟩],hrows,congrArg (fun bits => ([⟨m,some bits⟩] : Log)) he⟩

theorem interaction {α : Type} (law : Laws step rows root signature) (a : OracleComp Input α) (s t : σ) (z : α × Log)
    (hit : Path step ((simulateQ ShrincsSecurityExposure.handlers a).run) s z t) : ∃ rs, rows t=rs.reverse++rows s ∧ z.2=entries signature rs := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure v => obtain ⟨rfl,rfl⟩ := hit; exact ⟨[],rfl,rfl⟩
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind] at hit
    rw [bind_iff] at hit; obtain ⟨v,mid,here,rest⟩ := hit
    obtain ⟨w,tail,rfl⟩ := (mapped _ _ _ _ _ _).mp rest
    obtain ⟨first,hf,hl⟩ := handler _ _ _ _ law q s mid v here
    obtain ⟨last,ht,hlog⟩ := ih v.1 mid w tail
    refine ⟨first++last,?_,?_⟩
    · rw [List.reverse_append,List.append_assoc,←hf,ht]
    · change v.2++w.2=entries signature _; rw [hl,hlog]; unfold entries; rw [List.map_append]
end ShrincsGolfCandidate.ShrincsSecurityExposureRows
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposureRows.interaction
