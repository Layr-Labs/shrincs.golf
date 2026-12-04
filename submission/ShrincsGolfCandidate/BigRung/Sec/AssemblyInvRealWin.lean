import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRequests

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyInv

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung Spec AssemblyGame
open ShrincsGolfCandidate.BigRung.SecBase.FiniteTable (fixed)

set_option backward.isDefEq.respectTransparency false

abbrev publicKey (hash : Hash) (sk : SecretKey) := Spec.eval hash (Spec.keygen frozen sk)

def realOK (hash : Hash) (sk : SecretKey) : Allowed
  | .inl (.inl _), _ => True
  | .inl (.inr q), ans => ans = hash q
  | .inr (.inl _), ans => ans = some (publicKey hash sk)
  | .inr (.inr m), ans => ans = Spec.eval hash (Spec.sign frozen sk m)

def winner (hash : Hash) (sk : SecretKey) (rq : List Message) (probes : List Query) : Prop :=
  ∃ (msg : Message) (sig : Bytes frozen.S),
    Spec.eval hash (Spec.verify frozen msg (publicKey hash sk) sig) = true ∧
    (∀ s, msg ∈ rq → Spec.eval hash (Spec.sign frozen sk msg) = some s → s ≠ sig) ∧
    (∀ q ∈ qtrace hash (Spec.verify frozen msg (publicKey hash sk) sig), q ∈ probes) ∧
    rq.length ≤ LIFETIME

theorem fixedLift {α : Type} (hash : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed hash) (liftM p : OracleComp World α) = pure (Spec.eval hash p) := by
  induction p using OracleComp.inductionOn with
  | pure val => simp
  | query_bind q cont ih =>
    rw [liftM_bind, Spec.eval_bind, simulateQ_bind]
    change (simulateQ (fixed hash) (liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_spec_query]
    change (pure (hash q) >>= _) = _
    rw [pure_bind, ih]
    rfl

theorem fixedAllowed (hash : Hash) (sk : SecretKey) (op : MSpec.Domain) :
    ∀ ans ∈ support (simulateQ (fixed hash) (realImpl sk op)), realOK hash sk op ans := by
  intro ans ha
  rcases op with (n | q) | (u | m)
  · trivial
  · simp only [realImpl, simulateQ_spec_query, fixed, support_pure, Set.mem_singleton_iff] at ha
    exact ha
  · rw [realImpl, fixedLift, support_pure, Set.mem_singleton_iff] at ha
    subst ans
    change Spec.eval hash ((Skeleton.Spec.keygen sk : OracleComp HashSpec _) >>= fun val => pure (some val)) = _
    rw [Spec.eval_bind, Spec.eval_pure]
    rfl
  · rw [realImpl, fixedLift, support_pure, Set.mem_singleton_iff] at ha
    exact ha

theorem realLedgerSound {α : Type} {post : α → Seen → Prop} (hash : Hash) (sk : SecretKey)
    (p : MProg α) (s : Seen) (hp : Ledger (realOK hash sk) post p s) :
    ∀ r ∈ support (simulateQ (fixed hash) (simulateQ (realImpl sk) p)), ∃ fin, post r fin := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val =>
    intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    exact ⟨s, hr ▸ hp⟩
  | query_bind op cont ih =>
    intro r hr
    rw [simulateQ_query_bind, simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨ans, ha, hfin⟩ := hr
    exact ih ans _ (hp ans (fixedAllowed hash sk op ans ha)) _ hfin

theorem checkTrace {α : Type} (hash : Hash) (sk : SecretKey) (p : OracleComp HashSpec α) (s : Seen) :
    Ledger (realOK hash sk) (fun val fin => val = Spec.eval hash p ∧
      fin.2.filterMap probeOf = (qtrace hash p).reverse ++ s.2.filterMap probeOf) (simulateQ (fun q => probeM q) p) s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val =>
    rw [simulateQ_pure]
    exact ledgerPure ⟨rfl, rfl⟩
  | query_bind q cont ih =>
    rw [simulateQ_query_bind]
    apply ledgerAsk (.inl (.inr q))
    intro ans ha
    change ans = hash q at ha
    subst ans
    apply ledgerWeaken (ih (hash q) (record s (.inl (.inr q)) (hash q)))
    rintro val fin ⟨hv, ht⟩
    refine ⟨?_, ?_⟩
    · change val = Spec.eval hash (Spec.ask q >>= cont)
      rwa [Spec.eval_ask_bind]
    · change fin.2.filterMap probeOf = (qtrace hash (Spec.ask q >>= cont)).reverse ++ s.2.filterMap probeOf
      simpa only [Spec.qtrace_ask_bind, List.reverse_cons, List.append_assoc, List.singleton_append,
        record, List.filterMap_cons, probeOf] using ht

theorem checkFacts (hash : Hash) (pk : PublicKey) (log : SigningLog sizes) (f : Forgery sizes) :
    Spec.eval hash (ShrincsSecurityGame.checkForgery Skeleton.Spec.program pk log f) =
      (Spec.eval hash (Spec.verify frozen f.message pk f.signature) && decide (¬ log.Contains f.message f.signature)) ∧
    qtrace hash (ShrincsSecurityGame.checkForgery Skeleton.Spec.program pk log f) =
      qtrace hash (Spec.verify frozen f.message pk f.signature) := by
  rcases f with ⟨m, sig⟩
  simp only [ShrincsSecurityGame.checkForgery, Skeleton.Spec.program, Skeleton.Spec.verify, Spec.verifyF,
    Spec.eval_bind, Spec.eval_pure, Spec.qtrace_bind, Spec.qtrace_pure, List.append_nil]
  cases Spec.eval hash (Spec.verify frozen m pk sig) <;> simp

theorem unreturned (hash : Hash) (sk : SecretKey) (log : SigningLog sizes) (f : Forgery sizes)
    (hf : ¬ log.Contains f.message f.signature) (hs : honestEntries (realOK hash sk) log) :
    ∀ sig, f.message ∈ messages log → Spec.eval hash (Spec.sign frozen sk f.message) = some sig → sig ≠ f.signature := by
  intro sig hm hret heq
  obtain ⟨ent, hent, hmsg⟩ := List.mem_map.mp hm
  have hval : ent.2 = Spec.eval hash (Spec.sign frozen sk ent.1) := hs ent hent
  apply hf
  exact ⟨ent, hent, hmsg, by rw [hval, hmsg, hret, heq]⟩

theorem realRest (hash : Hash) (sk : SecretKey) (a : Adversary sizes) (s : Seen) :
    Ledger (realOK hash sk) (fun val fin => val.1 = true → winner hash sk val.2 (fin.2.filterMap probeOf))
      (mrest a (some (publicKey hash sk))) s := by
  unfold mrest
  apply ledgerBind (ledgerInteract (realOK hash sk) (a _) s)
  rintro ⟨out, log⟩ mid ⟨_, hs⟩
  cases out with
  | none => exact ledgerPure fun he => by cases he
  | some f =>
    apply ledgerBind (checkTrace hash sk (ShrincsSecurityGame.checkForgery Skeleton.Spec.program _ log f) mid)
    rintro forged fin ⟨hver, htrace⟩
    apply ledgerPure
    intro hw
    obtain ⟨hl, hv⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨he, ht⟩ := checkFacts hash (publicKey hash sk) log f
    rw [hver, he] at hv
    obtain ⟨haccept, hfresh⟩ := Bool.and_eq_true_iff.mp hv
    refine ⟨f.message, f.signature, haccept, unreturned hash sk log f (of_decide_eq_true hfresh) hs, ?_, ?_⟩
    · intro q hq
      rw [htrace, ht]
      exact List.mem_append_left _ (List.mem_reverse.mpr hq)
    · simpa only [List.length_map] using of_decide_eq_true hl

theorem realWin : AssemblyStatements.RealWin := by
  intro a Q hash sk r hr rq hwin
  have hgame : Ledger (realOK hash sk) (fun out _ => ∀ reqs, out.1 = some (true, reqs) →
      winner hash sk reqs (out.2.filterMap probeOf)) (cutG a Q) ([], []) := by
    unfold cutG
    apply ledgerAsk (.inr (.inl ()))
    intro pk hpk
    change pk = some (publicKey hash sk) at hpk
    have hrest : Ledger (realOK hash sk) (fun val fin => val.1 = true → winner hash sk val.2 (fin.2.filterMap probeOf))
        (mrest a pk) ([], []) := by rw [hpk]; exact realRest hash sk a _
    apply ledgerWeaken (ledgerCut _ hrest (Q - 1))
    intro out fin hyp reqs he
    obtain ⟨h, hl⟩ := hyp (true, reqs) he
    rw [hl]
    exact h rfl
  have hend := realLedgerSound (post := fun (out : CutOut) _ => ∀ reqs, out.1 = some (true, reqs) →
    winner hash sk reqs (out.2.filterMap probeOf)) hash sk (cutG a Q) ([], []) hgame r
  change winner hash sk rq (r.2.filterMap probeOf)
  exact (hend hr).elim (fun _ hw => hw rq hwin)

#print axioms realWin

end ShrincsGolfCandidate.BigRung.Sec.AssemblyInv
