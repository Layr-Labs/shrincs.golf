import ShrincsGolfCandidate.V1.SecFinalTransfer

namespace ShrincsGolfCandidate.V1.SecPlantedTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests
open SecBlindGame (Address Frame)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Independent table entries can be exchanged at a specified set of coordinates. -/
private def swapCoordinates {D R : Type} (useSecond : D → Bool) :
    ((D → R) × (D → R)) ≃ ((D → R) × (D → R)) where
  toFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  invFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  left_inv t := by
    apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]
  right_inv t := by
    apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]

theorem mix_uniform {D R : Type} [Fintype D] [Fintype R] [SampleableType (D → R)]
    (useSecond : D → Bool) {α : Type} (run : (D → R) → ProbComp α) :
    𝒮[(do
      let a ← $ᵗ (D → R)
      let b ← $ᵗ (D → R)
      run (fun q => if useSecond q then b q else a q))] =
      𝒮[($ᵗ (D → R)) >>= run] := by
  classical
  let swap := swapCoordinates (R := R) useSecond
  have h : 𝒮[(fun t => (swap t).1) <$> ($ᵗ ((D → R) × (D → R)))] = 𝒮[$ᵗ (D → R)] := by
    calc
      _ = 𝒮[Prod.fst <$> (swap <$> ($ᵗ ((D → R) × (D → R))))] := by
        rw [Functor.map_map]
      _ = _ := by
        rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ swap swap.bijective,
          ← evalSPMF_map, evalSPMF_map_fst_uniformSample_prod]
  calc
    _ = 𝒮[(do let a ← $ᵗ (D → R); let b ← $ᵗ (D → R); pure (a, b)) >>=
          fun t => run (swap t).1] := by
      simp only [evalSPMF_bind, bind_assoc, pure_bind]
      rfl
    _ = 𝒮[($ᵗ ((D → R) × (D → R))) >>= fun t => run (swap t).1] := by
      have law := SecPlanting.Circuit.uniform_product (D → R) (D → R)
      simpa only [← evalSPMF_bind] using
        congrArg (fun m => m >>= fun t => 𝒮[run (swap t).1]) law.symm
    _ = _ := by
      have law := congrArg (fun m => m >>= fun t => 𝒮[run t]) h
      simpa only [← evalSPMF_bind, bind_map_left] using law

/-- Digest queries and the private message PRF use an independent part of
    the residual oracle. -/
def DigestRegion (sk : SecretKey) (q : Query) : Prop :=
  tagOf q = 3 ∨ ∃ m, reqPrfMsg (Spec.skPrf sk) m = q

noncomputable def mixTables (sk : SecretKey) (E : Finset Query)
    (ordinary digest : SecPlanting.Words E) : SecPlanting.Words E := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

noncomputable def digestHash (sk : SecretKey) (ordinary digest : Hash) : Hash := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

theorem mixTables_uniform (sk : SecretKey) (E : Finset Query) {α : Type}
    (run : SecPlanting.Words E → ProbComp α) :
    𝒮[(do
      let a ← $ᵗ SecPlanting.Words E
      let b ← $ᵗ SecPlanting.Words E
      run (mixTables sk E a b))] = 𝒮[($ᵗ SecPlanting.Words E) >>= run] := by
  classical
  have same (a b : SecPlanting.Words E) :
      (fun q : E => if decide (DigestRegion sk q) then b q else a q) = mixTables sk E a b := by
    funext q
    by_cases h : DigestRegion sk q
    · rw [if_pos (decide_eq_true h), mixTables, if_pos h]
    · rw [if_neg (fun eq => h (of_decide_eq_true eq)), mixTables, if_neg h]
  have law := mix_uniform (fun q : E => decide (DigestRegion sk q)) run
  simp_rw [same] at law
  exact law

theorem plantedReference_mix (sk : SecretKey) (E : Finset Query)
    (all : SecPlanting.structuredQueries ⊆ E) (seeds : SecPlanting.Words SecPlanting.SeedSite)
    (rows : SecPlanting.Words Address) (grinds : SecPlanting.Words SecBlindGame.GrindSite)
    (ordinary digest : SecPlanting.Words E) :
    SecFinalTransfer.plantedReference E all sk seeds rows grinds (mixTables sk E ordinary digest) =
      digestHash sk (SecFinalTransfer.plantedReference E all sk seeds rows grinds ordinary)
        (SecTransfer.extend E ∅ digest) := by
  classical
  funext q
  by_cases region : DigestRegion sk q
  · have tags : tagOf q = 3 ∨ tagOf q = 2 := by
      rcases region with tag | ⟨msg, rfl⟩
      · exact Or.inl tag
      · exact Or.inr (tagOf_reqPrfMsg _ _)
    rw [SecFinalTransfer.plantedReference_nonzero_tag E all sk seeds rows grinds _ q
      (by rcases tags with tag | tag <;> simp [tag]) (by rcases tags with tag | tag <;> simp [tag])]
    by_cases mem : q ∈ E
    · simp only [digestHash, if_pos region, SecTransfer.extend, QueryCache.empty_apply,
        Option.getD_none, dif_pos mem, mixTables]
    · simp only [digestHash, if_pos region, SecTransfer.extend, QueryCache.empty_apply,
        Option.getD_none, dif_neg mem]
  · rw [digestHash, if_neg region]
    exact SecFinalTransfer.plantedReference_congr_at E all sk seeds rows grinds q
      (fun mem => if_neg region)

theorem signedHash_digest (base : Hash) (sk : SecretKey) (s : SecAdvance.State) (q : Query)
    (tag : tagOf q = 3) (x : BitVec 256) (cached : s.cache q = some x) :
    SecFinalTransfer.signedHash base sk s q = x := by
  rw [SecFinalTransfer.signedHash, if_pos tag, cached, Option.getD_some]

theorem signedHash_prefix {base : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    (installed : SecFinalTransfer.InstalledCircuit base sk low high)
    (s : SecAdvance.State) (tree : BitVec 64) (l : Fin 5) (pre : BlindCore.GrindPrefix)
    (grindTable : SecFinalTransfer.InstalledPrefix base l.val (Extraction.leafAt tree l.val)
      (Extraction.treeAt tree (l.val + 1)) (Extraction.childAt base sk tree l.val) pre) :
    SecFinalTransfer.InstalledPrefix (SecFinalTransfer.signedHash base sk s) l.val
      (Extraction.leafAt tree l.val) (Extraction.treeAt tree (l.val + 1))
      (Extraction.childAt (SecFinalTransfer.signedHash base sk s) sk tree l.val) pre := by
  constructor
  · intro c bound
    rw [SecFinalTransfer.installed_child (SecFinalTransfer.signedHash_installed installed) tree l,
      ← SecFinalTransfer.installed_child installed tree l, SecFinalTransfer.signedHash_other]
    · exact grindTable.answers c bound
    · rw [tagOf_reqWotsGrind]
      decide
    · intro m eq
      have tag := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tagOf_reqWotsGrind] at tag
      cases tag
  · exact grindTable.failures
  · exact grindTable.exhausted

/-- A trace carrying a canonical output at a decoded frame must have acquired
    each input label used by that frame. -/
def FrameReads (hash : Hash) (low : BlindCore.Table Address)
    (trace : List Query) (seen : BlindCore.Record Address) : Prop :=
  ∀ q ∈ trace, ∀ frame, SecBlindGame.decodeFrame q = some frame →
    (hash q).extractLsb' 0 128 = low frame.site →
    ∀ p ∈ frame.inputs, seen p.1 = some p.2

def RecordExtends {D : Type} (s t : BlindCore.Record D) : Prop :=
  ∀ d x, s d = some x → t d = some x

theorem RecordExtends.refl {D : Type} (s : BlindCore.Record D) : RecordExtends s s :=
  fun _ _ h => h

theorem RecordExtends.trans {D : Type} {s t u : BlindCore.Record D}
    (h : RecordExtends s t) (h' : RecordExtends t u) : RecordExtends s u :=
  fun d x hx => h' d x (h d x hx)

theorem RecordExtends.update {D : Type} [DecidableEq D]
    {low : BlindCore.Table D} {s : BlindCore.Record D} (sound : SecBlindGame.Sound low s) (d : D) :
    RecordExtends s (Function.update s d (some (low d))) := by
  intro e x known
  by_cases same : e = d
  · subst e
    rw [Function.update_self, sound d x known]
  · rwa [Function.update_of_ne same]

/-- Disclosing receipt labels preserves the previously visible labels. -/
theorem receipt_extends (low : BlindCore.Table Address) (residual : Hash)
    {α : Type} (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : SecBlindGame.State Address) (bad : Bool) (sound : SecBlindGame.Sound low s.seen) :
    ∀ z ∈ support ((simulateQ (BlindCore.fixedMonitor low residual)
      ((simulateQ SecBlindGame.receiptOracle p).run s)).run (s.seen, bad)),
      RecordExtends s.seen z.1.2.seen := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact RecordExtends.refl _
  | query_bind q k ih =>
    let next : SecBlindGame.State Address := {s with seen := Function.update s.seen q (some (low q))}
    have agree : ((simulateQ (BlindCore.fixedMonitor low residual)
        ((SecBlindGame.receiptOracle q).run s)).run (s.seen, bad)) =
        pure ((low q, next), next.seen, bad) := by rfl
    have soundNext : SecBlindGame.Sound low next.seen := by
      intro d x known
      by_cases same : d = q
      · subst d
        simpa only [next, Function.update_self, Option.some.injEq] using known.symm
      · exact sound d x (by simpa only [next, Function.update_of_ne same] using known)
    intro z hz
    rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, agree, pure_bind] at hz
    exact (RecordExtends.update sound q).trans (ih (low q) next soundNext z hz)

/-- A frame that was answered on a clear path retains its input labels in
    every later extension of the visible record. -/
theorem FrameReads.extend {hash : Hash} {low : BlindCore.Table Address} {trace : List Query}
    {s t : BlindCore.Record Address} (reads : FrameReads hash low trace s)
    (next : RecordExtends s t) : FrameReads hash low trace t := by
  intro q hq frame decoded hit p hp
  exact next p.1 p.2 (reads q hq frame decoded hit p hp)

theorem request_clear (low high : BlindCore.Table Address) (residual : Hash)
    (q : Query) (s : SecBlindGame.State Address)
    (valid : SecBlindGame.Coherent SecBlindGame.decodeFrame low residual s)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor low residual)
      (SecBlindGame.request SecBlindGame.decodeFrame high q s)).run (s.seen, false)))
    (clear : out.2.2 = false) :
    let ref := SecBlindGame.reference SecBlindGame.decodeFrame low high residual
    out.1.1 = ref q ∧ out.2.1 = out.1.2.seen ∧
      SecBlindGame.Coherent SecBlindGame.decodeFrame low residual out.1.2 ∧
      RecordExtends s.seen out.1.2.seen ∧ FrameReads ref low [q] out.1.2.seen := by
  have agrees := SecBlindGame.request_agrees SecBlindGame.decodeFrame low high residual
    q s false valid out run clear
  have preserved : RecordExtends s.seen out.1.2.seen := by
    have residual_extends (target : Option Address) (bad : Bool)
        (step : out ∈ support ((simulateQ (BlindCore.fixedMonitor low residual)
          (SecBlindGame.readResidual q target s)).run (s.seen, bad))) :
        RecordExtends s.seen out.1.2.seen := by
      cases target <;>
        simp only [SecBlindGame.readResidual, SecBlindGame.raw, BlindCore.test,
          simulateQ_bind, simulateQ_spec_query, simulateQ_pure, BlindCore.fixedMonitor,
          StateT.run] at step <;>
        subst out <;> exact RecordExtends.refl _
    cases cache : s.cache q with
    | some y =>
      simp only [SecBlindGame.request, cache, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at run
      subst out
      exact RecordExtends.refl _
    | none =>
      cases decoded : SecBlindGame.decodeFrame q with
      | none =>
        exact residual_extends none false (by simpa only [SecBlindGame.request, cache, decoded] using run)
      | some f =>
        cases inspection : SecBlindGame.inspect s.seen f.inputs with
        | known =>
          simp only [SecBlindGame.request, cache, decoded, inspection, SecBlindGame.disclose,
            simulateQ_bind, simulateQ_spec_query, simulateQ_pure, BlindCore.fixedMonitor,
            BlindCore.records, StateT.run] at run
          subst out
          exact RecordExtends.update valid.seen f.site
        | different =>
          exact residual_extends (some f.site) false (by
            simpa only [SecBlindGame.request, cache, decoded, inspection] using run)
        | guess d x =>
          simp only [SecBlindGame.request, cache, decoded, inspection, BlindCore.guess,
            simulateQ_bind, simulateQ_spec_query, BlindCore.fixedMonitor,
            BlindCore.records, StateT.run] at run
          exact residual_extends _ _ run
  refine ⟨agrees.2.1, agrees.2.2.1, agrees.2.2.2.1, preserved, ?_⟩
  intro r hr frame decoded hit p hp
  rcases List.mem_singleton.mp hr with rfl
  rw [← agrees.2.1] at hit
  exact preserved p.1 p.2 (SecBlindGame.inspect_seen (agrees.2.2.2.2 frame decoded hit) p hp)

theorem FrameReads.canonical {hash : Hash} {low high : BlindCore.Table Address}
    {sk : SecretKey} (installed : SecFinalTransfer.InstalledCircuit hash sk low high)
    {trace : List Query} {seen : BlindCore.Record Address}
    (reads : FrameReads hash low trace seen) (sound : SecBlindGame.Sound low seen)
    {q canonical : Query} (mem : q ∈ trace) {f f' : Frame Address}
    (actual : SecBlindGame.decodeFrame q = some f)
    (expected : SecBlindGame.decodeFrame canonical = some f')
    (site : f.site = f'.site) (matched : f'.Matches low)
    (hit : loNode (hash q) = loNode (hash canonical)) :
    q = canonical ∧ ∀ p ∈ f.inputs, seen p.1 = some p.2 := by
  have lowEq : (hash q).extractLsb' 0 128 = low f.site := by
    have packed := congrArg Spec.packNode hit
    rw [← SecFinalTransfer.unpack_low, ← SecFinalTransfer.unpack_low,
      Spec.packNode_unpackNode, Spec.packNode_unpackNode] at packed
    rw [packed, installed.publicRow canonical f' expected matched, site]
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 128 ≤ 128),
      BitVec.extractLsb'_eq_self]
  have inputs := reads q mem f actual lowEq
  have agrees : f.Matches low := fun p hp => (sound p.1 p.2 (inputs p hp)).symm
  exact ⟨SecBlindGame.decodeFrame_unique low q canonical f f' actual expected site agrees matched, inputs⟩

/-- In the clear case, caching a grind answer records an ordinary residual
    value whose low half missed the selected target. -/
theorem grind_clear_cache (low : BlindCore.Table Address) (residual : Hash)
    (seen : BlindCore.Record Address) (pre : BlindCore.GrindPrefix) (child : Address)
    (q : Query) (claim : BitVec 128) (ctr : BitVec 16) (cache : Option (BitVec 256))
    (cached : ∀ x, cache = some x → x = residual q ∧ x.extractLsb' 0 128 ≠ pre.target)
    (out : BitVec 256 × BlindCore.Record Address × Bool)
    (ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor low residual)
      (BlindCore.grindQuery seen pre child q claim ctr cache)).run (seen, false)))
    (clear : out.2.2 = false) :
    out.2.1 = seen ∧ (¬ (seen child = some claim ∧ ctr.toNat ≤ pre.last.toNat) →
      out.1 = residual q ∧ out.1.extractLsb' 0 128 ≠ pre.target) := by
  cases inCache : cache with
  | some value =>
    simp only [BlindCore.grindQuery, inCache, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
    subst out
    exact ⟨rfl, fun _ => cached value inCache⟩
  | none =>
    cases visible : seen child with
    | none =>
      simp only [BlindCore.grindQuery, inCache, visible, BlindCore.guess, BlindCore.test,
        simulateQ_bind, simulateQ_spec_query, BlindCore.fixedMonitor, BlindCore.records, StateT.run] at ran
      subst out
      exact ⟨rfl, fun _ => ⟨rfl, of_decide_eq_false (Bool.or_eq_false_iff.mp clear).2⟩⟩
    | some value =>
      by_cases good : claim = value ∧ ctr.toNat ≤ pre.last.toNat
      · simp only [BlindCore.grindQuery, inCache, visible, if_pos good, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff] at ran
        subst out
        exact ⟨rfl, fun denied => (denied ⟨congrArg some good.1.symm, good.2⟩).elim⟩
      · simp only [BlindCore.grindQuery, inCache, visible, if_neg good, BlindCore.test,
          simulateQ_spec_query, BlindCore.fixedMonitor, StateT.run, mem_support_pure_iff] at ran
        subst out
        exact ⟨rfl, fun _ => ⟨rfl, of_decide_eq_false clear⟩⟩


section MerkleReads

open Spec Extraction

/-- The expected requests in a Merkle climb are frames filled with the installed
    child labels. A clear trace excludes second preimages at every level. -/
theorem clear_merkle {h : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    {seen : BlindCore.Record Address} {trace : List Query}
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (reads : FrameReads h low trace seen) (sound : SecBlindGame.Sound low seen)
    (req : Nat → Nat → Node × Node → Query) (leaves : Nat → Node)
    (addr : Nat → Nat → Address) (depth idx : Nat) (leaf : Node)
    (index : idx < 2 ^ depth)
    (labels : ∀ d pos, d ≤ depth → pos < 2 ^ (depth - d) →
      merkleNodeF (fun level i x y => loNode (h (req level i (x, y)))) leaves d pos =
        unpackNode (low (addr d pos)))
    (frames : ∀ d pos, d + 1 ≤ depth → pos < 2 ^ (depth - (d + 1)) → ∀ left right,
      SecBlindGame.decodeFrame (req (d + 1) pos (left, right)) = some
        ⟨addr (d + 1) pos, [(addr d (2 * pos), packNode left), (addr d (2 * pos + 1), packNode right)]⟩)
    (height : Nat) (within : height ≤ depth) (auth : Fin height → Node)
    (queried : ∀ pair ∈ merkleTrace h req leaves idx leaf height auth, pair.1 ∈ trace) :
    SecBlindGame.Clear h (merkleTrace h req leaves idx leaf height auth) := by
  induction height with
  | zero => simp [SecBlindGame.Clear, merkleTrace]
  | succ height ih =>
    let combine := fun level pos left right => loNode (h (req level pos (left, right)))
    let path := fun i : Fin height => auth ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    let cur := merkleClimbF combine idx leaf height path
    let sib := auth ⟨height, Nat.lt_succ_self _⟩
    let pos := idx / 2 ^ height
    let parent := pos / 2
    let left := if pos % 2 = 0 then cur else sib
    let right := if pos % 2 = 0 then sib else cur
    let u := addr height (2 * parent)
    let v := addr height (2 * parent + 1)
    let x := merkleNodeF combine leaves height (2 * parent)
    let y := merkleNodeF combine leaves height (2 * parent + 1)
    let first := (req (height + 1) parent (left, right), req (height + 1) parent (x, y))
    change ∀ pair ∈ first :: merkleTrace h req leaves idx leaf height path,
      ¬ TargetCollision h pair.1 pair.2
    change ∀ pair ∈ first :: merkleTrace h req leaves idx leaf height path, pair.1 ∈ trace at queried
    intro pair member
    rcases List.mem_cons.mp member with rfl | member
    · have bounded : parent < 2 ^ (depth - (height + 1)) := by
        change idx / 2 ^ height / 2 < _
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rw [← pow_add, Nat.sub_add_cancel within]
        exact index
      have exp : depth - height = depth - (height + 1) + 1 := by omega
      have hx : x = unpackNode (low u) :=
        labels height (2 * parent) (by omega) (by rw [exp, pow_succ]; omega)
      have hy : y = unpackNode (low v) :=
        labels height (2 * parent + 1) (by omega) (by rw [exp, pow_succ]; omega)
      let site := addr (height + 1) parent
      let frame : Frame Address := ⟨site, [(u, packNode x), (v, packNode y)]⟩
      have matched : frame.Matches low := by
        intro p hp
        change p ∈ [(u, packNode x), (v, packNode y)] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simp only [hx, packNode_unpackNode]
        · rcases List.mem_singleton.mp hp with rfl
          simp only [hy, packNode_unpackNode]
      rintro ⟨different, same⟩
      exact different (reads.canonical installed sound (queried first List.mem_cons_self)
        (frames height parent within bounded left right)
        (frames height parent within bounded x y) rfl matched same).1
    · exact ih (by omega) path (fun p hp => queried p (List.mem_cons_of_mem _ hp)) pair member


/-- The canonical FORS secret was visible when its leaf request was answered. -/
theorem fors_secret_seen {h : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    {seen : BlindCore.Record Address} {trace : List Query}
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (reads : FrameReads h low trace seen) (tree : BitVec 64) (k : Fin 9) (i : Nat)
    (index : i < 65536) (queried : reqForsLeaf k.val i tree (forsSecretF h sk tree k i) ∈ trace) :
    seen (SecBlindGame.forsSecretAt k.val i tree) = some (low (SecBlindGame.forsSecretAt k.val i tree)) := by
  let secret := forsSecretF h sk tree k i
  let label := SecBlindGame.forsSecretAt k.val i tree
  let site := SecBlindGame.forsLeafAt k.val i tree
  let frame : Frame Address := ⟨site, [(label, packNode secret)]⟩
  let q := reqForsLeaf k.val i tree secret
  have decoded : SecBlindGame.decodeFrame q = some frame :=
    SecBlindGame.decode_forsLeaf k.val i (k.isLt.trans (by decide)) index tree secret
  have packed : packNode secret = low label := by
    rw [show secret = forsSecretF h sk tree k i from rfl,
      SecFinalTransfer.installed_forsSecret installed tree k i, packNode_unpackNode]
  have matched : frame.Matches low := by
    intro p hp
    change p ∈ [(label, packNode secret)] at hp
    rcases List.mem_singleton.mp hp with rfl
    exact packed.symm
  have answer : (h q).extractLsb' 0 128 = low site := by
    rw [installed.publicRow q frame decoded matched]
    exact (BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 128 ≤ 128)).trans
      BitVec.extractLsb'_eq_self
  have exposed := reads q queried frame decoded answer (label, packNode secret) List.mem_cons_self
  rw [packed] at exposed
  exact exposed

/-- A clear FORS trace satisfies the extraction lemma's local binding checks. -/
theorem fors_checks {h : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    {seen : BlindCore.Record Address} {trace : List Query}
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (reads : FrameReads h low trace seen) (sound : SecBlindGame.Sound low seen)
    (s : Sig) (tree : BitVec 64) (indices : Fin 9 → Nat) (bounded : ∀ k, indices k < 65536)
    (queried : ∀ pair ∈ SecBlindGame.forsPairs h sk s tree indices, pair.1 ∈ trace) :
    ForsChecks h sk tree indices s := by
  apply SecBlindGame.forsChecks_of_trace
  intro pair member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨k, _, member⟩ := List.mem_flatMap.mp member
    let i := indices k
    let actual := (s.fors k).skLeaf
    let canonical := forsSecretF h sk tree k i
    let req := fun level pos (p : Node × Node) => reqForsNode k.val level pos tree p.1 p.2
    let first := (reqForsLeaf k.val i tree actual, reqForsLeaf k.val i tree canonical)
    let climb := merkleTrace h req (forsLeafPkF h sk tree k) i (loNode (h first.1)) 16 (s.fors k).auth
    change pair ∈ first :: climb.reverse at member
    have queriedTree (pair) (mem : pair ∈ first :: climb.reverse) : pair.1 ∈ trace :=
      queried pair (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, mem⟩))
    rcases List.mem_cons.mp member with rfl | member
    · let label := SecBlindGame.forsSecretAt k.val i tree
      let site := SecBlindGame.forsLeafAt k.val i tree
      let frame (x : Node) : Frame Address := ⟨site, [(label, packNode x)]⟩
      have decoded (x : Node) : SecBlindGame.decodeFrame (reqForsLeaf k.val i tree x) = some (frame x) :=
        SecBlindGame.decode_forsLeaf k.val i (k.isLt.trans (by decide)) (bounded k) tree x
      have matched : (frame canonical).Matches low := by
        intro p hp
        change p ∈ [(label, packNode canonical)] at hp
        rcases List.mem_singleton.mp hp with rfl
        change low label = packNode (forsSecretF h sk tree k i)
        rw [SecFinalTransfer.installed_forsSecret installed tree k i, packNode_unpackNode]
      rintro ⟨different, same⟩
      exact different (reads.canonical installed sound (queriedTree first List.mem_cons_self)
        (decoded actual) (decoded canonical) rfl matched same).1
    · have labels d pos hd hp := SecFinalTransfer.installed_fors installed tree k d pos hd hp
      have frames (d pos : Nat) (hd : d + 1 ≤ 16) (hp : pos < 2 ^ (16 - (d + 1))) (x y : Node) :=
        SecBlindGame.decode_forsNode k.val (d + 1) pos (k.isLt.trans (by decide)) (by omega) (by omega)
          (hp.trans_le (pow_le_pow_right' (by decide : 1 ≤ (2 : Nat)) (by omega : 16 - (d + 1) ≤ 16))) tree x y
      have checks := clear_merkle installed reads sound req (forsLeafPkF h sk tree k)
        (SecFinalTransfer.forsSite k.val tree) 16 i (loNode (h first.1)) (bounded k)
        labels (fun d pos hd hp x y => by
          simpa only [req, SecFinalTransfer.forsSite, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false,
            if_false, show d + 1 = 1 ↔ d = 0 by omega, Nat.add_sub_cancel] using frames d pos hd hp x y)
        16 le_rfl (s.fors k).auth (fun p hp => queriedTree p (List.mem_cons_of_mem _ (List.mem_reverse.mpr hp)))
      exact checks pair (List.mem_reverse.mp member)
  · rcases List.mem_singleton.mp member with rfl
    let actual := forsRoots h tree indices s
    let canonical := honestForsRoots h sk tree
    let frame (xs : Fin 9 → Node) : Frame Address := ⟨SecBlindGame.forsCompressAt tree,
      (List.finRange 9).map fun k => (SecBlindGame.forsAt k.val 16 0 tree, packNode (xs k))⟩
    have matched : (frame canonical).Matches low := by
      intro p hp
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      have eq := SecFinalTransfer.installed_fors installed tree k 16 0 (by decide) (by decide)
      simpa only [canonical, honestForsRoots, SecFinalTransfer.forsSite, Nat.reduceEqDiff, if_false,
        packNode_unpackNode] using (congrArg packNode eq).symm
    rintro ⟨different, same⟩
    exact different (reads.canonical installed sound (queried _ (List.mem_append_right _ List.mem_cons_self))
      (SecBlindGame.decode_forsCompress tree actual) (SecBlindGame.decode_forsCompress tree canonical)
      rfl matched same).1


open Digits

private theorem max_digit_le (c : Fin 21) : digitMax c ≤ 127 := by
  unfold digitMax
  split <;> decide

private theorem chain_frame (l leaf : Nat) (hl : l < 256) (hb : leaf < 256)
    (c : Fin 21) (j : Nat) (hj : j ≤ digitMax c) (tree : BitVec 64) (x : Node) :
    SecBlindGame.decodeFrame (reqWotsChain l leaf c.val j tree x) = some
      ⟨SecBlindGame.wotsAt l leaf c.val j tree,
        [(SecBlindGame.chainAt l leaf c.val j tree, packNode x)]⟩ :=
  SecBlindGame.decode_wotsChain l leaf c.val j hl hb (c.isLt.trans (by decide))
    ((hj.trans (max_digit_le c)).trans_lt (by decide)) tree x

private theorem chain_input {h : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (l leaf : Nat) (hl : l < 256) (hb : leaf < 256) (c : Fin 21) (j : Nat)
    (hj : j ≤ digitMax c) (tree : BitVec 64) :
    (Frame.mk (SecBlindGame.wotsAt l leaf c.val j tree)
      [(SecBlindGame.chainAt l leaf c.val j tree, packNode (chainNode h sk l leaf tree c j))]).Matches low := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  change low (SecBlindGame.chainAt l leaf c.val j tree) = packNode (chainNode h sk l leaf tree c j)
  rw [SecFinalTransfer.installed_chain installed l leaf hl hb tree c j hj, packNode_unpackNode]

/-- The verifier's WOTS and XMSS reads supply the local binding evidence used
    by extraction. The grind read and the receipt exposure predicate are
    supplied by the caller. -/
theorem layer_checks {h : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    {seen : BlindCore.Record Address} {trace : List Query}
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (reads : FrameReads h low trace seen) (sound : SecBlindGame.Sound low seen)
    (s : LayerSig) (l : Fin 5) (tree : BitVec 64) (leaf : Nat) (bounded : leaf < 256)
    (child honestChild : Node)
    (queried : ∀ pair ∈ SecBlindGame.layerPairs h sk s l tree leaf child, pair.1 ∈ trace)
    (exposed : ∀ c i, i < digitMax c → seen (SecBlindGame.chainAt l.val leaf c.val i tree) ≠ none →
      ∃ g, grindCtrF h l.val leaf tree honestChild = some g ∧ extractDigit g.2.1 g.2.2 c ≤ i)
    (grind : ∀ g, grindCtrF h l.val leaf tree honestChild = some g →
      ¬ TargetCollision h (reqWotsGrind l.val leaf s.ctr.toNat tree child)
        (reqWotsGrind l.val leaf g.1.toNat tree honestChild)) :
    LayerChecks h sk s l tree leaf child honestChild := by
  have hl : l.val < 256 := l.isLt.trans (by decide)
  let ends := layerEnds h s l tree leaf child
  let canonical (c : Fin 21) := chainNode h sk l.val leaf tree c (digitMax c)
  let q := reqWotsCompress l.val leaf tree ends
  let d := layerDigest h l tree leaf s.ctr child
  let step (c : Fin 21) := extractDigit d.1 d.2 c
  have chain_read (c : Fin 21) (offset : Nat) (bound : offset < digitMax c - step c) :
      reqWotsChain l.val leaf c.val (step c + offset) tree
        (wotsChainF h l.val leaf c.val tree (s.wots c) (step c) offset) ∈ trace := by
    apply queried
      (reqWotsChain l.val leaf c.val (step c + offset) tree
        (wotsChainF h l.val leaf c.val tree (s.wots c) (step c) offset),
        reqWotsChain l.val leaf c.val (step c + offset) tree
          (chainNode h sk l.val leaf tree c (step c + offset)))
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_map.mpr
      ⟨offset, List.mem_range.mpr bound, rfl⟩⟩
  apply layerChecks_of_clear h sk s l tree leaf child honestChild _ _ _ _ grind
  · let addr := SecFinalTransfer.xmssSite l.val tree
    let req := fun level pos (p : Node × Node) => reqXmssNode l.val level pos tree p.1 p.2
    have labels dep pos hd hp := SecFinalTransfer.installed_xmss installed l.val hl tree dep pos hd hp
    have frames (dep pos : Nat) (hd : dep + 1 ≤ 8) (hp : pos < 2 ^ (8 - (dep + 1))) (x y : Node) :=
      SecBlindGame.decode_xmssNode l.val (dep + 1) pos hl (by omega) (by omega)
        (hp.trans_le (pow_le_pow_right' (by decide : 1 ≤ (2 : Nat)) (by omega : 8 - (dep + 1) ≤ 8))) tree x y
    refine clear_merkle installed reads sound req (wotsLeafPkF h sk l.val tree) addr 8 leaf
      (loNode (h q)) bounded labels ?_ 8 le_rfl s.auth ?_
    · intro dep pos hd hp x y
      simpa only [req, addr, SecFinalTransfer.xmssSite, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false,
        if_false, show dep + 1 = 1 ↔ dep = 0 by omega, Nat.add_sub_cancel] using frames dep pos hd hp x y
    · intro pair mem
      exact queried pair (List.mem_append_right _ (List.mem_reverse.mpr mem))
  · let frame (xs : Fin 21 → Node) : Frame Address := ⟨SecBlindGame.xmssLeafAt l.val leaf tree,
      (List.finRange 21).map fun c =>
        (SecBlindGame.wotsAt l.val leaf c.val (digitMax c - 1) tree, packNode (xs c))⟩
    have matched : (frame canonical).Matches low := by
      intro p hp
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
      have eq := SecFinalTransfer.installed_chain installed l.val leaf hl bounded tree c (digitMax c) le_rfl
      have nonzero : digitMax c ≠ 0 := by unfold digitMax; split <;> decide
      simpa only [canonical, SecBlindGame.chainAt, if_neg nonzero, packNode_unpackNode] using
        (congrArg packNode eq).symm
    rintro ⟨different, same⟩
    exact different (reads.canonical installed sound
      (queried (q, reqWotsCompress l.val leaf tree canonical)
        (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
      (SecBlindGame.decode_wotsCompress l.val leaf hl bounded tree ends)
      (SecBlindGame.decode_wotsCompress l.val leaf hl bounded tree canonical) rfl matched same).1
  · dsimp only
    intro c offset bound
    change offset < digitMax c - step c at bound
    let j := step c + offset
    have hj : j ≤ digitMax c := by dsimp only [j]; omega
    rintro ⟨different, same⟩
    exact different (reads.canonical installed sound (chain_read c offset bound)
      (chain_frame l.val leaf hl bounded c j hj tree _)
      (chain_frame l.val leaf hl bounded c j hj tree (chainNode h sk l.val leaf tree c j))
      rfl (chain_input installed l.val leaf hl bounded c j hj tree) same).1
  · dsimp only
    intro c below equal
    change step c < digitMax c at below
    change s.wots c = chainNode h sk l.val leaf tree c (step c) at equal
    have mem := chain_read c 0 (by omega : 0 < digitMax c - step c)
    change reqWotsChain l.val leaf c.val (step c) tree (s.wots c) ∈ trace at mem
    rw [equal] at mem
    let canonical := chainNode h sk l.val leaf tree c (step c)
    let label := SecBlindGame.chainAt l.val leaf c.val (step c) tree
    let query := reqWotsChain l.val leaf c.val (step c) tree canonical
    let site := SecBlindGame.wotsAt l.val leaf c.val (step c) tree
    let frame : Frame Address := ⟨site, [(label, packNode canonical)]⟩
    have decoded := chain_frame l.val leaf hl bounded c (step c) below.le tree canonical
    have matched := chain_input installed l.val leaf hl bounded c (step c) below.le tree
    have same : (h query).extractLsb' 0 128 = low site := by
      rw [installed.publicRow query frame decoded matched]
      exact (BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 128 ≤ 128)).trans
        BitVec.extractLsb'_eq_self
    have known := reads query mem frame decoded same (label, packNode canonical) List.mem_cons_self
    exact exposed c (step c) below (by change seen label ≠ none; rw [known]; exact Option.some_ne_none _)


/-- Hitting a grind target on a clear trace requires a canonical prefix read. -/
def GrindReads (hash : Hash) (low : BlindCore.Table Address)
    (grindTable : Address → BlindCore.GrindPrefix) (trace : List Query) : Prop :=
  ∀ q ∈ trace, ∀ input, SecBlindGame.decodeGrind q = some input →
    let pre := grindTable input.position
    (hash q).extractLsb' 0 128 = pre.target →
      input.payload = low input.child ∧ input.ctr.toNat ≤ pre.last.toNat ∧ hash q = pre.answer input.ctr

attribute [local irreducible] grindCtrF childAt in
theorem grind_no_collision {h : Hash} {sk : SecretKey} {low high : BlindCore.Table Address}
    (installed : SecFinalTransfer.InstalledCircuit h sk low high)
    (grindTable : Address → BlindCore.GrindPrefix) (tree : BitVec 64) (l : Fin 5)
    (ctr : BitVec 16) (child : Node) (trace : List Query) (reads : GrindReads h low grindTable trace)
    (queried : reqWotsGrind l.val (leafAt tree l.val) ctr.toNat (treeAt tree (l.val + 1)) child ∈ trace)
    (target : ∀ a, (grindTable a).target = ((grindTable a).answer (grindTable a).last).extractLsb' 0 128)
    (honest : SecFinalTransfer.InstalledPrefix h l.val (leafAt tree l.val) (treeAt tree (l.val + 1))
      (childAt h sk tree l.val) (grindTable (SecBlindGame.grindPosition l.val (leafAt tree l.val) (treeAt tree (l.val + 1)))))
    (result : BitVec 16 × Node)
    (found : grindCtrF h l.val (leafAt tree l.val) (treeAt tree (l.val + 1)) (childAt h sk tree l.val) = some result) :
    ¬ TargetCollision h (reqWotsGrind l.val (leafAt tree l.val) ctr.toNat (treeAt tree (l.val + 1)) child)
      (reqWotsGrind l.val (leafAt tree l.val) result.1.toNat (treeAt tree (l.val + 1)) (childAt h sk tree l.val)) := by
  let leaf := leafAt tree l.val
  let addr := treeAt tree (l.val + 1)
  let position := SecBlindGame.grindPosition l.val leaf addr
  let pre := grindTable position
  let label := SecBlindGame.grindChild l.val leaf addr
  let canonical := childAt h sk tree l.val
  let query := reqWotsGrind l.val leaf ctr.toNat addr child
  have found' := SecFinalTransfer.grind_of_prefix h l.val leaf addr canonical pre honest
  change grindCtrF h l.val leaf addr canonical = some result at found
  rw [found] at found'
  split at found'
  · rename_i valid
    have resultEq := Option.some.inj found'
    subst result
    rintro ⟨different, same⟩
    have answer := honest.answers pre.last le_rfl
    change loNode (h query) = loNode (h (reqWotsGrind l.val leaf pre.last.toNat addr canonical)) at same
    rw [answer] at same
    have packed := congrArg packNode same
    rw [← SecFinalTransfer.unpack_low, ← SecFinalTransfer.unpack_low,
      packNode_unpackNode, packNode_unpackNode] at packed
    have hit : (h query).extractLsb' 0 128 = pre.target := packed.trans (target position).symm
    have decoded := SecBlindGame.decode_reqWotsGrind l.val leaf (l.isLt.trans (by decide))
      (SecFinalTransfer.leafAt_lt tree l.val) ctr addr child
    obtain ⟨payload, within, response⟩ := reads query queried _ decoded hit
    have childEq : child = canonical := by
      change packNode child = low label at payload
      have eq := congrArg unpackNode payload
      rw [unpackNode_packNode] at eq
      exact eq.trans (SecFinalTransfer.installed_child installed tree l).symm
    have ctrEq : ctr = pre.last := by
      apply BitVec.eq_of_toNat_eq
      apply Nat.le_antisymm within
      by_contra! less
      apply honest.failures ctr less
      change SecFinalTransfer.grindValid (pre.answer ctr)
      rw [← response]
      change digitSum (loNode (h query)).1 (loNode (h query)).2 = TARGET_SUM
      rw [same]
      exact valid
    apply different
    change query = reqWotsGrind l.val leaf pre.last.toNat addr canonical
    rw [show query = reqWotsGrind l.val leaf ctr.toNat addr child from rfl, ctrEq, childEq]
  · cases found'

end MerkleReads

end ShrincsGolfCandidate.V1.SecPlantedTransfer
