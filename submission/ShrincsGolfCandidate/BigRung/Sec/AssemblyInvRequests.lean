import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRouting

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyInv

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung Spec AssemblyGame
open ShrincsGolfCandidate.ShrincsQueryCutoff (cut cut_query cut_pure)

set_option backward.isDefEq.respectTransparency false

abbrev Seen := SigningLog sizes × List MSpec.Domain
abbrev Allowed := (op : MSpec.Domain) → MSpec.Range op → Prop

def record (s : Seen) : (op : MSpec.Domain) → MSpec.Range op → Seen
  | .inl (.inr q), _ => (s.1, .inl (.inr q) :: s.2)
  | .inr (.inr m), ans => (s.1 ++ [⟨m, ans⟩], s.2)
  | _, _ => s

def Ledger {α : Type} (ok : Allowed) (post : α → Seen → Prop) (p : MProg α) : Seen → Prop :=
  OracleComp.construct (C := fun _ => Seen → Prop) post
    (fun op _ next s => ∀ ans, ok op ans → next ans (record s op ans)) p

variable {α β : Type} {ok : Allowed} {s : Seen}

theorem ledgerPure {post : α → Seen → Prop} {val : α} (hp : post val s) : Ledger ok post (pure val) s := hp

theorem ledgerQuery (op : MSpec.Domain) {post : MSpec.Range op → Seen → Prop}
    (hp : ∀ ans, ok op ans → post ans (record s op ans)) : Ledger ok post (liftM (MSpec.query op)) s := hp

theorem ledgerAsk (op : MSpec.Domain) {post : α → Seen → Prop} (next : MSpec.Range op → MProg α)
    (hp : ∀ ans, ok op ans → Ledger ok post (next ans) (record s op ans)) :
    Ledger ok post ((liftM (MSpec.query op) : MProg _) >>= next) s := hp

theorem ledgerBind {pre : α → Seen → Prop} {post : β → Seen → Prop} {p : MProg α} {k : α → MProg β}
    (hp : Ledger ok pre p s) (hk : ∀ val st, pre val st → Ledger ok post (k val) st) :
    Ledger ok post (p >>= k) s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val => simpa using hk val s hp
  | query_bind op cont ih =>
    rw [bind_assoc]
    exact fun ans ha => ih ans (hp ans ha)

theorem ledgerWeaken {pre post : α → Seen → Prop} {p : MProg α} (hp : Ledger ok pre p s)
    (h : ∀ val st, pre val st → post val st) : Ledger ok post p s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val => exact h val s hp
  | query_bind op cont ih => exact fun ans ha => ih ans (hp ans ha)

theorem ledgerMap {pre : α → Seen → Prop} {post : β → Seen → Prop} {p : MProg α} (f : α → β)
    (hp : Ledger ok pre p s) (h : ∀ val st, pre val st → post (f val) st) : Ledger ok post (f <$> p) s := by
  rw [← bind_pure_comp]
  exact ledgerBind hp fun val st hv => ledgerPure (h val st hv)

theorem logBind (op : MSpec.Domain) (next : MSpec.Range op → MProg α) (log : List MSpec.Domain) :
    (simulateQ (AssemblyCut.logImpl charge) ((liftM (MSpec.query op) : MProg _) >>= next)).run log =
      (liftM (MSpec.query op) : MProg _) >>= fun val =>
        (simulateQ (AssemblyCut.logImpl charge) (next val)).run (if 0 < charge op then op :: log else log) := by
  simp [AssemblyCut.logImpl, StateT.run_bind, StateT.run_modify, bind_assoc]

theorem recordLog (s : Seen) (op : MSpec.Domain) (ans : MSpec.Range op) :
    (record s op ans).2 = if 0 < charge op then op :: s.2 else s.2 := by
  rcases op with (n | q) | (u | m) <;> rfl

theorem ledgerCut {post : α → Seen → Prop} (p : MProg α) (hp : Ledger ok post p s) (budget : ℕ) :
    Ledger ok (fun z st => ∀ val, z.1 = some val → post val st ∧ z.2 = st.2)
      ((simulateQ (AssemblyCut.logImpl charge) (cut charge p budget)).run s.2) s := by
  induction p using OracleComp.inductionOn generalizing s budget with
  | pure val =>
    simp only [cut_pure, simulateQ_pure, StateT.run_pure]
    exact ledgerPure fun _ he => ⟨Option.some.inj he ▸ hp, rfl⟩
  | query_bind op cont ih =>
    rw [cut_query]
    split
    · rw [logBind]
      apply ledgerAsk
      intro ans ha
      rw [← recordLog s op ans]
      exact ih ans (hp ans ha) (budget - charge op)
    · rw [simulateQ_pure, StateT.run_pure]
      exact ledgerPure fun _ he => by cases he

def honestEntries (ok : Allowed) (log : SigningLog sizes) : Prop :=
  ∀ ent ∈ log, ok (.inr (.inr ent.1)) ent.2

theorem ledgerAdvOne (ok : Allowed) (op : (World + SigningSpec sizes).Domain) (s : Seen) :
    Ledger ok (fun z st => st.1 = s.1 ++ z.2 ∧ honestEntries ok z.2) ((advM op).run) s := by
  cases op with
  | inl t =>
    change Ledger _ _ ((fun val => (val, ([] : SigningLog sizes))) <$> (liftM (MSpec.query (.inl t)) : MProg _)) _
    cases t with
    | inl n =>
      apply ledgerMap _ (ledgerQuery (.inl (.inl n)) (post := fun _ st => st.1 = s.1) (fun _ _ => rfl))
      exact fun _ _ he => ⟨by simpa using he, fun _ h => (List.not_mem_nil h).elim⟩
    | inr q =>
      apply ledgerMap _ (ledgerQuery (.inl (.inr q)) (post := fun _ st => st.1 = s.1) (fun _ _ => rfl))
      exact fun _ _ he => ⟨by simpa using he, fun _ h => (List.not_mem_nil h).elim⟩
  | inr m =>
    rw [advM, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
    change Ledger _ _ ((liftM (MSpec.query (.inr (.inr m))) : MProg _) >>= _) _
    apply ledgerAsk
    intro ans ha
    apply ledgerPure
    exact ⟨rfl, fun ent he => List.mem_singleton.mp he ▸ ha⟩

theorem ledgerInteract (ok : Allowed) (p : OracleComp (World + SigningSpec sizes) α) (s : Seen) :
    Ledger ok (fun z st => st.1 = s.1 ++ z.2 ∧ honestEntries ok z.2) ((simulateQ advM p).run) s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val =>
    rw [simulateQ_pure]
    exact ledgerPure ⟨(List.append_nil _).symm, fun _ h => (List.not_mem_nil h).elim⟩
  | query_bind op cont ih =>
    rw [simulateQ_query_bind, WriterT.run_bind']
    apply ledgerBind (ledgerAdvOne ok op s)
    rintro ⟨ans, headLog⟩ mid ⟨hm, hok⟩
    apply ledgerMap _ (ih ans mid)
    rintro ⟨result, tail⟩ fin ⟨hf, htail⟩
    refine ⟨?_, ?_⟩
    · simpa only [Prod.map_apply, hm, List.append_assoc] using hf
    · intro ent he
      exact (List.mem_append.mp he).elim (hok ent) (htail ent)

theorem ledgerProbes (ok : Allowed) (p : OracleComp HashSpec α) (s : Seen) :
    Ledger ok (fun _ st => st.1 = s.1) (simulateQ (fun q => probeM q) p) s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val => rw [simulateQ_pure]; exact ledgerPure rfl
  | query_bind q cont ih =>
    rw [simulateQ_query_bind]
    exact fun ans _ => ih ans (record s (.inl (.inr q)) ans)

abbrev messages (log : SigningLog sizes) : List Message := log.map Sigma.fst

theorem ledgerRest (ok : Allowed) (a : Adversary sizes) (pk : Option PublicKey) (s : Seen) (hs : s.1 = []) :
    Ledger ok (fun r st => r.2 = messages st.1) (mrest a pk) s := by
  cases pk with
  | none => exact ledgerPure (by simp [hs, messages])
  | some pk =>
    unfold mrest
    apply ledgerBind (ledgerInteract ok (a pk) s)
    rintro ⟨out, log⟩ mid ⟨hm, _⟩
    have he : mid.1 = log := by simpa [hs] using hm
    cases out with
    | none => exact ledgerPure (by rw [he])
    | some forgery =>
      apply ledgerBind (ledgerProbes ok _ mid)
      intro forged fin hf
      exact ledgerPure (by rw [hf, he])

theorem ledgerRequests (a : Adversary sizes) (Q : ℕ) :
    Ledger (fun _ _ => True) (fun r st => ∀ val, r.1 = some val → val.2 = messages st.1)
      (cutG a Q) ([], []) := by
  unfold cutG
  intro pk _
  apply ledgerWeaken (ledgerCut (mrest a pk) (ledgerRest _ a pk ([], []) rfl) (Q - 1))
  exact fun _ _ h val he => (h val he).1

def reqOK (rq : List Message) (ds : TapeDigest.DState) : Prop :=
  (∀ m, ds.out m ≠ none → m ∈ rq) ∧ ds.used.length ≤ rq.length

theorem quietRequests {g : GTable} {rq : List Message} {post : α → Prop} {p : LProg3 α}
    (hp : Guard g (fun _ => False) post p) (st : St7) (hs : reqOK rq st.2) :
    ∀ z ∈ support ((simulateQ (H7 g) p).run st), reqOK rq z.2.2 := by
  intro z hz
  apply (runGuard (g := g) (allow := fun _ => False) (I := fun s => reqOK rq s.2) ?_ p hp st hs z hz).2
  intro op s hs hl z hz
  rcases op with (op | op) | op
  · obtain ⟨_, _, rfl⟩ := siteView g op s z hz
    exact hs
  · obtain ⟨_, _, rfl⟩ := layerView g op s z hz
    exact hs
  · obtain ⟨v, hv, rfl⟩ := digestView g op s z hz
    cases op with
    | request m => exact False.elim hl
    | probe q =>
      rcases TapeDigest.probeStep_support hv with ⟨_, he⟩ | ⟨_, he⟩ <;> change reqOK rq v.2 <;> rw [he] <;> exact hs

theorem chargeRequest (m : Message) (rq : List Message) (ds : TapeDigest.DState) (hs : reqOK rq ds) :
    ∀ z ∈ support (TapeDigest.requestStep nD m ds), reqOK (rq ++ [m]) z.2 := by
  intro z hz
  rcases TapeDigest.requestStep_support hz with ⟨_, he⟩ | ⟨_, tr, _, _, he⟩ <;> rw [he]
  · exact ⟨fun other ho => List.mem_append_left _ (hs.1 other ho), le_trans hs.2 (by simp)⟩
  · refine ⟨?_, ?_⟩
    · intro other ho
      by_cases heq : other = m
      · simp [heq]
      · exact List.mem_append_left _ (hs.1 _ (by simpa only [TapeDigest.program, Function.update_of_ne heq] using ho))
    · change (((TapeDigest.useRow tr ds.tape).1.2).toList ++ ds.used).length ≤ (rq ++ [m]).length
      cases (TapeDigest.useRow tr ds.tape).1.2 <;> simp [List.length_append] <;> have := hs.2 <;> omega

theorem markRequests (g : GTable) (op : MSpec.Domain) (s : Seen) (st : St7) (hs : reqOK (messages s.1) st.2) :
    ∀ z ∈ support ((simulateQ (H7 g) (labelImpl op)).run st), reqOK (messages (record s op z.1).1) z.2.2 := by
  rcases op with (n | q) | (u | m)
  · exact quietRequests (guardAtom (.inl (.inl (.inl (.inl n)))) trivial) st hs
  · exact quietRequests (guardRoute q) st hs
  · apply quietRequests (g := g) (post := fun _ => True) (p := keygenL3) _ st hs
    unfold keygenL3
    rw [← bind_pure_comp]
    exact guardBind (guardAtom _ trivial) (fun _ _ => guardPure trivial)
  · intro z hz
    obtain ⟨tail, he, ht⟩ := signDecomp g m
    change z ∈ support ((simulateQ (H7 g) (signL3 m)).run st) at hz
    rw [he, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hfin⟩ := hz
    rw [drequestL, simulateQ_spec_query] at hv
    obtain ⟨mid, hmid, rfl⟩ := digestView g (.request m) st v hv
    simpa [record, messages] using quietRequests (ht mid.1) _ (chargeRequest m _ _ hs _ hmid) z hfin

theorem runRequestLedger (g : GTable) {post : α → Seen → Prop} (p : MProg α) (s : Seen)
    (hp : Ledger (fun _ _ => True) post p s) (st : St7) (hs : reqOK (messages s.1) st.2) :
    ∀ z ∈ support ((simulateQ (H7 g) (simulateQ labelImpl p)).run st),
      ∃ fin, post z.1 fin ∧ reqOK (messages fin.1) z.2.2 := by
  induction p using OracleComp.inductionOn generalizing s st with
  | pure val =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨s, hp, hs⟩
  | query_bind op cont ih =>
    intro z hz
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hfin⟩ := hz
    exact ih v.1 _ (hp v.1 trivial) _ (markRequests g op s st hs v hv) z hfin

theorem digestRequests : AssemblyStatements.DigestRequests := by
  intro a Q t g w hw b rq hwin
  obtain ⟨fin, hfin, hs⟩ := runRequestLedger g _ ([], []) (ledgerRequests a Q) (st0 t)
    ⟨fun _ h => (h rfl).elim, le_rfl⟩ w hw
  change reqOK rq w.2.2
  rw [show rq = messages fin.1 from hfin (b, rq) hwin]
  exact hs

#print axioms digestRequests

end ShrincsGolfCandidate.BigRung.Sec.AssemblyInv
