import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestLayers

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyInv

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung Spec BlindRates Sites AssemblyGame
open BlindDisclosure (Disc slots)
open LayerDigest (LState LKey LOp)
open TapeDigest (DState)
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)

set_option backward.isDefEq.respectTransparency false

abbrev GTable := Table sites.Site
abbrev SiteOp := (BlindSites.AdvSpec sites Disc).Domain

def keyOK (g : GTable) (k : LKey) : Prop :=
  k.2.1.toNat < 2 ^ keyBits k.1 ∧ k.2.2 = low .w128 (g (rootSite k.1 k.2.1))

def signedTarget (g : GTable) (q : Query) : Option (BitVec 128) :=
  match parseOdig q with
  | none => none
  | some f => if f.2.1.toNat < 2 ^ keyBits f.1 then some (low .w128 (g (rootSite f.1 f.2.1))) else none

def legal (g : GTable) (allow : Message → Prop) : L3.Domain → Prop
  | .inl (.inl (.inl (.inr q))) => classOf q ≠ some .mdig ∧ classOf q ≠ some .odig
  | .inl (.inl _) => True
  | .inl (.inr (.probe q val)) => classOf q = some .odig ∧ val = signedTarget g q
  | .inl (.inr (.request k)) => keyOK g k
  | .inr (.probe q) => classOf q = some .mdig
  | .inr (.request m) => allow m

def answerOK (g : GTable) : (op : L3.Domain) → L3.Range op → Prop
  | .inl (.inl (.inr (.inr v))), val => sites.width v = .w128 → val = low .w128 (g v)
  | _, _ => True

def Guard {α : Type} (g : GTable) (allow : Message → Prop) (post : α → Prop) (p : LProg3 α) : Prop :=
  OracleComp.construct post (fun op _ next => legal g allow op ∧ ∀ val, answerOK g op val → next val) p

variable {g : GTable} {allow : Message → Prop} {α β : Type}

theorem guardPure {post : α → Prop} {val : α} (h : post val) : Guard g allow post (pure val) := h

theorem guardBind {pre : α → Prop} {post : β → Prop} {p : LProg3 α} {k : α → LProg3 β}
    (hp : Guard g allow pre p) (hk : ∀ val, pre val → Guard g allow post (k val)) :
    Guard g allow post (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure val => simpa using hk val hp
  | query_bind op cont ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun val hv => ih val (hp.2 val hv)⟩

theorem guardQuery (op : L3.Domain) {post : L3.Range op → Prop} (hq : legal g allow op)
    (hr : ∀ val, answerOK g op val → post val) : Guard g allow post (liftM (L3.query op)) :=
  ⟨hq, hr⟩

theorem guardAtom (op : L3.Domain) (hq : legal g allow op) :
    Guard g allow (fun _ => True) (liftM (L3.query op)) := guardQuery op hq (fun _ _ => trivial)

theorem rootWidth (i : Fin LAYERS) (key : BitVec 40) : sites.width (rootSite i key) = .w128 := by
  rcases i with ⟨_ | n, hi⟩
  · rfl
  · exact Labels.onodeAt_width ..

theorem guardNode (v : Site) (hv : sites.width v = .w128) :
    Guard g allow (fun val => val = low .w128 (g v)) (nodeL3 v) :=
  guardQuery _ trivial (fun _ hr => hr hv)

theorem guardTarget (q : Query) : Guard g allow (fun val => val = signedTarget g q) (targetL q) := by
  unfold targetL signedTarget
  cases hp : parseOdig q with
  | none => exact guardPure rfl
  | some f =>
    by_cases hr : f.2.1.toNat < 2 ^ keyBits f.1
    · simp only [hr, if_true, ← bind_pure_comp]
      exact guardBind (guardNode _ (rootWidth ..)) (fun _ he => guardPure (congrArg some he))
    · simp only [hr, if_false]
      exact guardPure rfl

theorem guardRoute (q : Query) : Guard g allow (fun _ => True) (routeL q) := by
  have hm (hc : classOf q = some .mdig) := guardAtom (g := g) (allow := allow) (.inr (.probe q)) hc
  have ho (hc : classOf q = some .odig) : Guard g allow (fun _ => True)
      (targetL q >>= fun val => lprobeL q val) :=
    guardBind (guardTarget q) fun _ he => guardAtom _ ⟨hc, he⟩
  have hn (hc : classOf q ≠ some .mdig ∧ classOf q ≠ some .odig) : Guard g allow (fun _ => True) (hashL3 q) :=
    guardAtom _ hc
  unfold routeL
  cases hc : classOf q with
  | none => exact hn (by simp [hc])
  | some cls => cases cls <;> first | exact hm hc | exact ho hc | exact hn (by simp [hc])

theorem idxKeyBound {idx : ℕ} (hi : idx < 2 ^ HYPERTREE_BITS) (i : Fin LAYERS) :
    (BitVec.ofNat 40 (Labels.keyOf idx i)).toNat < 2 ^ keyBits i := by
  rw [Labels.toNat_addr (Labels.key_lt (lt_trans hi (by decide)) _)]
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, Spec.frozen_off, Skeleton.keyBits_add_offset]
  exact hi

theorem nextKey (idx : ℕ) (i : Fin LAYERS) :
    Labels.keyOf idx (i.val + 1) = Labels.keyOf idx i / 2 ^ (Spec.layer i).height := by
  simp only [Labels.keyOf, frozen.off_succ i i.isLt, pow_add, ← Nat.div_div_eq_div_mul,
    Extract.SpecBridge.can_layer_h]

theorem guardLayers (idx : ℕ) (hi : idx < 2 ^ HYPERTREE_BITS) (fuel i : ℕ) (val : BitVec 128)
    (hv : ∀ h : i < LAYERS, val = low .w128 (g (rootSite ⟨i, h⟩ (BitVec.ofNat 40 (Labels.keyOf idx i))))) :
    Guard g allow (fun _ => True) (layersL3 idx i val fuel) := by
  induction fuel generalizing i val with
  | zero => exact guardPure trivial
  | succ fuel ih =>
    rw [layersL3]
    split
    · rename_i h
      apply guardBind (guardAtom (.inl (.inr (.request _))) ⟨idxKeyBound hi ⟨i, h⟩, hv h⟩)
      intro tr _
      split
      · exact guardPure trivial
      · apply guardBind (guardNode _ (Labels.onodeAt_width ..))
        intro root he
        apply guardBind (ih (i + 1) root (fun _ => by simpa only [rootSite, nextKey idx ⟨i, h⟩] using he))
        intro rest _
        cases rest <;> exact guardPure trivial
    · exact guardPure trivial

def onlyNode : Labels.LSpec.Domain → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

theorem onlyMapM {ι γ δ : Type} {spec : OracleSpec ι} {pred : ι → Prop} (xs : List γ)
    (f : γ → OracleComp spec δ) (hf : ∀ x, Only pred (f x)) : Only pred (xs.mapM f) := by
  induction xs with
  | nil => exact SecBase.Only.ret ..
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact SecBase.Only.bind (hf x) (fun _ => SecBase.Only.bind ih (fun _ => SecBase.Only.ret ..))

theorem guardParts {p : Labels.LProg α} (hp : Only onlyNode p) : Guard g allow (fun _ => True) (simulateQ emb p) := by
  induction p using OracleComp.inductionOn with
  | pure val => rw [simulateQ_pure]; exact guardPure trivial
  | query_bind op cont ih =>
    rw [simulateQ_query_bind]
    have h := hp.1
    rcases op with ((n | q) | (d | v)) | op <;> try contradiction
    · exact guardBind (guardAtom _ trivial) (fun val _ => ih val (hp.2 val))

theorem onlyFparts (labs d f) : Only onlyNode (Labels.fpartsL labs d f) := by
  apply onlyMapM
  intro tree
  exact SecBase.Only.bind (onlyMapM _ _ (fun _ => SecBase.Only.qry _ _ trivial)) (fun _ => SecBase.Only.ret ..)

theorem onlyLparts (labs d idx) : Only onlyNode (Labels.lpartsL labs d idx) := by
  apply onlyMapM
  intro i
  exact SecBase.Only.bind (onlyMapM _ _ (fun _ => SecBase.Only.qry _ _ trivial)) (fun _ => SecBase.Only.ret ..)

theorem signDecomp (g : GTable) (m : Message) : ∃ tail : TapeDigest.Outcome → LProg3 (Option (Bytes frozen.S)),
    signL3 m = drequestL m >>= tail ∧ ∀ out, Guard g (fun _ => False) (fun _ => True) (tail out) := by
  refine ⟨_, rfl, ?_⟩
  intro out
  split
  · exact guardPure trivial
  · split
    · rename_i a ha f codes hf hc
      have hi := (Spec.parseDigest_facts _ _ _ hf).1
      rw [Spec.frozen_Htot] at hi
      apply guardBind (guardNode _ rfl)
      intro root he
      apply guardBind (guardLayers f.idx hi _ 0 root (fun _ => by simpa only [rootSite, Labels.keyOf, Gen.off_zero, pow_zero, Nat.div_one] using he))
      intro result _
      cases result with
      | none => exact guardPure trivial
      | some ls =>
        apply guardBind (guardAtom (.inl (.inl (.inr (.inl _)))) trivial)
        intro labs _
        exact guardBind (guardParts (onlyFparts ..)) fun _ _ =>
          guardBind (guardParts (onlyLparts ..)) (fun _ _ => guardPure trivial)
    · exact guardPure trivial

theorem guardMono {other : Message → Prop} {post : α → Prop} {p : LProg3 α}
    (hm : ∀ m, allow m → other m) (hp : Guard g allow post p) : Guard g other post p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact hp
  | query_bind op cont ih =>
    refine ⟨?_, fun val hv => ih val (hp.2 val hv)⟩
    rcases op with (((n | q) | (d | v)) | (p | k)) | (q | msg) <;> first | exact hp.1 | exact hm _ hp.1

theorem guardMarked (op : MSpec.Domain) : Guard g (fun _ => True) (fun _ => True) (labelImpl op) := by
  rcases op with (n | q) | (u | m)
  · exact guardAtom _ trivial
  · exact guardRoute q
  · unfold labelImpl keygenL3
    rw [← bind_pure_comp]
    exact guardBind (guardAtom _ trivial) (fun _ _ => guardPure trivial)
  · obtain ⟨tail, he, ht⟩ := signDecomp g m
    change Guard _ _ _ (signL3 m)
    rw [he]
    exact guardBind (guardAtom _ trivial) fun out _ => guardMono (fun _ _ => trivial) (ht out)

theorem guardMarkedProg (p : MProg α) : Guard g (fun _ => True) (fun _ => True) (simulateQ labelImpl p) := by
  induction p using OracleComp.inductionOn with
  | pure x => rw [simulateQ_pure]; exact guardPure trivial
  | query_bind op cont ih => rw [simulateQ_query_bind]; exact guardBind (guardMarked op) (fun val _ => ih val)

theorem hbKRun (g : GTable) (op : SiteOp) (log : List Query) (fs : FlatState) :
    (hbK g op).run (log, fs) = (fun z : (BlindSites.AdvSpec sites Disc).Range op × FlatState =>
      (z.1, (BlindSites.newProbes op ++ log, z.2))) <$> (AssemblySites.flat slots g op).run fs := by
  simp only [hbK, AssemblyCompose.stack, BlindSitesLazy.logImpl, StateT.run_mk, bind_pure_comp,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]

theorem siteView (g : GTable) (op : SiteOp) (s : St7) (z : L3.Range (.inl (.inl op)) × St7)
    (hz : z ∈ support ((H7 g (.inl (.inl op))).run s)) :
    ∃ w ∈ support ((simulateQ (monitor g) ((BlindSites.handler sites slots op).run s.1.1.2.1)).run s.1.1.2.2),
      z = (w.1.1, (((BlindSites.newProbes op ++ s.1.1.1, (w.1.2, w.2)), s.1.2), s.2)) := by
  rcases s with ⟨⟨⟨log, st, rc⟩, ls⟩, ds⟩
  simp only [H7, TapeDigest.parallel_inl, LayerDigest.par_inl, hbKRun, AssemblySites.flat,
    AssemblyCompose.stack, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

theorem layerView (g : GTable) (op : LOp) (s : St7) (z : L3.Range (.inl (.inr op)) × St7)
    (hz : z ∈ support ((H7 g (.inl (.inr op))).run s)) :
    ∃ w ∈ support ((LayerDigest.layer nL op).run s.1.2), z = (w.1, ((s.1.1, w.2), s.2)) := by
  rcases s with ⟨⟨ks, ls⟩, ds⟩
  simp only [H7, TapeDigest.parallel_inl, LayerDigest.par_inr, support_map, Set.mem_image] at hz
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

theorem digestView (g : GTable) (op : TapeDigest.Op) (s : St7) (z : L3.Range (.inr op) × St7)
    (hz : z ∈ support ((H7 g (.inr op)).run s)) :
    ∃ w ∈ support ((TapeDigest.digest nD op).run s.2), z = (w.1, (s.1, w.2)) := by
  rcases s with ⟨ksls, ds⟩
  rw [H7, TapeDigest.parallel_inr, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

theorem answerFaithful (g : GTable) (op : L3.Domain) (s : St7) :
    ∀ z ∈ support ((H7 g op).run s), answerOK g op z.1 := by
  intro z hz
  rcases op with (((n | q) | (d | v)) | (o | k)) | (q | m) <;> try trivial
  obtain ⟨w, hw, rfl⟩ := siteView g _ s z hz
  intro hv
  change w ∈ support ((simulateQ (monitor g) (BlindSites.nodeRead sites v _)).run _) at hw
  rw [BlindSites.nodeRead, if_pos hv, BlindSitesLazy.monitor_ask_bind] at hw
  simp only [BlindRates.answer, pure_bind, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hw
  subst w
  rfl

theorem runGuard {I : St7 → Prop}
    (step : ∀ op s, I s → legal g allow op → ∀ z ∈ support ((H7 g op).run s), I z.2)
    {post : α → Prop} (p : LProg3 α) (hp : Guard g allow post p) (s : St7) (hs : I s) :
    ∀ z ∈ support ((simulateQ (H7 g) p).run s), post z.1 ∧ I z.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨hp, hs⟩
  | query_bind op cont ih =>
    intro z hz
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact ih w.1 (hp.2 _ (answerFaithful g op s w hw)) _ (step op s hs hp.1 w hw) _ hz

def atClass (cls : CallClass) (cache : QueryCache HashSpec) : Prop :=
  ∀ q y, cache q = some y → classOf q = some cls

theorem cacheAt {cls : CallClass} {cache : QueryCache HashSpec} {q : Query} (hc : atClass cls cache)
    (hq : classOf q = some cls) (val : BitVec 256) : atClass cls (cache.cacheQuery q val) := by
  intro other y he
  by_cases eq : other = q
  · exact eq ▸ hq
  · exact hc _ _ (by rwa [QueryCache.cacheQuery_of_ne _ _ eq] at he)

theorem ensureClass (k : LKey) (ls : LState) (hc : atClass .odig ls.table) :
    ∀ w ∈ support (LayerDigest.ensure nL k ls), atClass .odig w.2.table := by
  intro w hw
  rcases LayerDigest.ensure_support hw with ⟨_, he⟩ | ⟨_, v, hv, _, he⟩
  · rwa [he]
  · rw [he]
    intro q y hy
    rcases LayerDigest.lazySearch_new _ _ _ _ v hv q y hy with hold | ⟨j, _, rfl, _⟩
    · exact hc _ _ hold
    · exact Spec.classOf_odig ..

theorem answerClass {q : Query} (hq : classOf q = some .odig) (ko) (ls : LState) (hc : atClass .odig ls.table) :
    ∀ w ∈ support (LayerDigest.answer q ko ls), atClass .odig w.2.table := by
  intro w hw
  rcases LayerDigest.answer_support hw with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact hc
  · exact cacheAt hc hq _

theorem layerClass (op : LOp) (hl : legal g allow (.inl (.inr op))) (ls : LState) (hc : atClass .odig ls.table) :
    ∀ w ∈ support ((LayerDigest.layer nL op).run ls), atClass .odig w.2.table := by
  cases op with
  | request k => exact ensureClass k ls hc
  | probe q val =>
    rw [LayerDigest.layer_probe, LayerDigest.probeStep]
    split
    · exact answerClass hl.1 _ _ hc
    · intro w hw
      rw [mem_support_bind_iff] at hw
      obtain ⟨v, hv, hfin⟩ := hw
      exact answerClass hl.1 _ _ (ensureClass _ _ hc _ hv) _ hfin

theorem digestClass (op : TapeDigest.Op) (hl : legal g allow (.inr op)) (ds : DState) (hc : atClass .mdig ds.table) :
    ∀ w ∈ support ((TapeDigest.digest nD op).run ds), atClass .mdig w.2.table := by
  intro w hw
  cases op with
  | probe q =>
    rcases TapeDigest.probeStep_support hw with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he]
    · exact hc
    · exact cacheAt hc hl _
  | request m =>
    rcases TapeDigest.requestStep_support hw with ⟨_, he⟩ | ⟨_, tr, _, _, he⟩ <;> rw [he]
    · exact hc
    · intro q y hy
      by_contra hn
      apply hn
      apply hc q y
      change TapeSearch.install (TapeFirst.pts m _) _ ds.table q = some y at hy
      rwa [TapeSearch.install_of_ne] at hy
      intro j _ heq
      exact hn (heq ▸ Spec.classOf_mdig ..)

def routes (s : St7) : Prop :=
  (∀ q ∈ s.1.1.1, classOf q ≠ some .mdig ∧ classOf q ≠ some .odig) ∧
  atClass .mdig s.2.table ∧ atClass .odig s.1.2.table

theorem routingInv : AssemblyStatements.RoutingInv := by
  intro a Q t g w hw
  apply (runGuard (g := g) (allow := fun _ => True) (I := routes) ?_ _ (guardMarkedProg (cutG a Q))
    (st0 t) ?_ w hw).2
  · intro op s hs hl z hz
    rcases op with (op | op) | op
    · obtain ⟨v, _, rfl⟩ := siteView g op s z hz
      refine ⟨?_, hs.2⟩
      rcases op with (n | q) | (d | site) <;> try exact hs.1
      intro q' hq
      rcases List.mem_cons.mp hq with rfl | old
      · exact hl
      · exact hs.1 _ old
    · obtain ⟨v, hv, rfl⟩ := layerView g op s z hz
      exact ⟨hs.1, hs.2.1, layerClass op hl _ hs.2.2 _ hv⟩
    · obtain ⟨v, hv, rfl⟩ := digestView g op s z hz
      exact ⟨hs.1, digestClass op hl _ hs.2.1 _ hv, hs.2.2⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [st0]
    · intro q y he; cases he
    · intro q y he; cases he

#print axioms routingInv

end ShrincsGolfCandidate.BigRung.Sec.AssemblyInv
