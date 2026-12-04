import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalProjection
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvHandlerLog

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec AssemblyGame Sites BlindRates
open BlindDisclosure (Disc slots)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

structure DiscPolicy where
  labels : Table sites.Site
  hash : Hash
  requests : Message → TapeDigest.Outcome
  allowed : Finset Site

namespace DiscPolicy

def permitted (pol : DiscPolicy) : L3.Domain → Prop
  | .inl (.inl (.inr (.inl d))) => slots d ⊆ pol.allowed
  | _ => True

def reply (pol : DiscPolicy) : (op : L3.Domain) → L3.Range op → Prop
  | .inl (.inl (.inr (.inr v))), val => sites.width v = .w128 → val = low .w128 (pol.labels v)
  | .inl (.inr (.request key)), val => val = layerAnswer pol.hash key
  | .inr (.request m), val => val = pol.requests m
  | _, _ => True

def Guard (pol : DiscPolicy) {α : Type} (post : α → Prop) (p : LProg3 α) : Prop :=
  OracleComp.construct post (fun op _ next => pol.permitted op ∧ ∀ val, pol.reply op val → next val) p

variable {pol : DiscPolicy} {α β : Type}

theorem pureG {post : α → Prop} {val : α} (h : post val) : pol.Guard post (pure val) := h

theorem bindG {pre : α → Prop} {post : β → Prop} {p : LProg3 α} {k : α → LProg3 β}
    (hp : pol.Guard pre p) (hk : ∀ val, pre val → pol.Guard post (k val)) : pol.Guard post (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure val => simpa using hk val hp
  | query_bind op cont ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun val hv => ih val (hp.2 val hv)⟩

theorem queryG (op : L3.Domain) {post : L3.Range op → Prop} (hq : pol.permitted op)
    (hr : ∀ val, pol.reply op val → post val) : pol.Guard post (liftM (L3.query op)) := ⟨hq, hr⟩

theorem atomG (op : L3.Domain) (hq : pol.permitted op) : pol.Guard (fun _ => True) (liftM (L3.query op)) :=
  queryG _ hq (fun _ _ => trivial)

private noncomputable def collapsed (pol : DiscPolicy) : QueryImpl L3 (StateT KState ProbComp)
  | .inl (.inl op) => hbK pol.labels op
  | .inl (.inr (.probe q _)) => pure (pol.hash q)
  | .inl (.inr (.request key)) => pure (layerAnswer pol.hash key)
  | .inr (.probe q) => pure (pol.hash q)
  | .inr (.request m) => pure (pol.requests m)

private theorem collapse (pol : DiscPolicy) (p : LProg3 α) :
    simulateQ (hbK pol.labels) (project pol.hash pol.requests p) = simulateQ pol.collapsed p := by
  simp only [project, ← QueryImpl.simulateQ_compose]
  congr 1
  funext op
  rcases op with (op | (q | k)) | (q | m) <;>
    simp only [QueryImpl.apply_compose, AssemblyStatements.substD, AssemblyStatements.substL,
      simulateQ_spec_query, simulateQ_pure, collapsed]

private theorem siteStep {op : AssemblyInv.SiteOp} {ks : KState} {z : SiteSpec.Range op × KState}
    (hz : z ∈ support ((hbK pol.labels op).run ks)) (hp : pol.permitted (.inl (.inl op)))
    (hold : ks.2.1.base ⊆ pol.allowed) :
    pol.reply (.inl (.inl op)) z.1 ∧ z.2.2.1.base ⊆ pol.allowed := by
  have hlift : (z.1, ((z.2, LayerDigest.LState.init), TapeDigest.init [])) ∈
      support ((H7 pol.labels (.inl (.inl op))).run ((ks, LayerDigest.LState.init), TapeDigest.init [])) := by
    rw [H7, TapeDigest.parallel_inl, support_map]
    refine ⟨(z.1, (z.2, LayerDigest.LState.init)), ?_, rfl⟩
    rw [LayerDigest.par_inl, support_map]; exact ⟨_, hz, rfl⟩
  have hf := AssemblyInv.answerFaithful pol.labels _ _ _ hlift
  have hb : ∃ v ∈ support ((BlindSites.handler sites slots op).run ks.2.1),
      z.2.2.1 = v.2 := by
    obtain ⟨v, hv, he⟩ := AssemblyInv.siteView pol.labels op _ _ hlift
    refine ⟨v.1, ?_, congrArg (fun x : SiteSpec.Range op × St7 => x.2.1.1.2.1) he⟩
    apply support_simulateQ_run'_subset (monitor pol.labels) _ ks.2.2
    rw [StateT.run'_eq, support_map]; exact ⟨v, hv, rfl⟩
  obtain ⟨v, hv, he⟩ := hb
  rw [he]
  constructor
  · rcases op with (n | q) | (d | site) <;> first | exact hf | trivial
  · rcases op with (n | q) | (d | site)
    · change v ∈ support (BlindRates.ask (.coin n) >>= fun y => pure (y, ks.2.1) : BlindSites.Prog sites _) at hv
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
      obtain ⟨_, _, rfl⟩ := hv; exact hold
    · rcases AssemblyInv.hashRawStates q {ks.2.1 with probes := q :: ks.2.1.probes} v hv with hs | hs <;> rw [hs] <;> exact hold
    · change v ∈ support (BlindSites.disclose sites slots d ks.2.1) at hv
      simp only [BlindSites.disclose, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
      obtain ⟨_, _, rfl⟩ := hv; exact Finset.union_subset hold hp
    · change v ∈ support (BlindSites.nodeRead sites site ks.2.1) at hv
      unfold BlindSites.nodeRead at hv
      split at hv
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨_, _, rfl⟩ := hv; exact hold
      · simp only [support_pure, Set.mem_singleton_iff] at hv; subst v; exact hold

private theorem step {op : L3.Domain} {ks : KState} {z : L3.Range op × KState}
    (hz : z ∈ support ((pol.collapsed op).run ks)) (hp : pol.permitted op) (hold : ks.2.1.base ⊆ pol.allowed) :
    pol.reply op z.1 ∧ z.2.2.1.base ⊆ pol.allowed := by
  rcases op with (op | (q | k)) | (q | m)
  · exact siteStep hz hp hold
  all_goals
    simp only [collapsed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨by first | rfl | trivial, hold⟩

end DiscPolicy

/-- A restriction on what may be disclosed in the residual site program bounds the actual
handler base, not only a ghost log from a newly chosen run. -/
theorem base_of_guard (pol : DiscPolicy) {α : Type} (p : LProg3 α) {post : α → Prop} (hp : pol.Guard post p)
    (ks : KState) (hs : ks.2.1.base ⊆ pol.allowed) (z : α × KState)
    (hz : z ∈ support ((simulateQ (hbK pol.labels) (project pol.hash pol.requests p)).run ks)) :
    z.2.2.1.base ⊆ pol.allowed := by
  rw [DiscPolicy.collapse] at hz
  induction p using OracleComp.inductionOn generalizing ks with
  | pure v =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z; exact hs
  | query_bind op cont ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨mid, hm, hz⟩ := hz
    obtain ⟨hv, hb⟩ := DiscPolicy.step hm hp.1 hs
    exact ih mid.1 (hp.2 mid.1 hv) _ hb hz

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.base_of_guard
