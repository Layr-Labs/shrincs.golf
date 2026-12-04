import ShrincsGolfCandidate.V3.SecFinishBase

namespace ShrincsGolfCandidate.V3.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsOccupancy
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false
attribute [local irreducible] qBlock1 qBlock6

open SecBlindGame (BindingReady outputWidth)

/-- Every input of a non-wide-output frame has the same exposure status. -/
def PairedExposed (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → outputWidth q ≠ .wide →
    ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, seen a.1 = none ↔ seen b.1 = none

theorem pairedExposed_empty : PairedExposed (fun _ => none) := by
  intro q f decoded narrow a ha b hb
  rfl

theorem wotsArity (l : Fin 4) : 1 < htL l := by
  fin_cases l <;> decide

open private address_injective from ShrincsGolfCandidate.V3.SecBlindGame in
theorem bgsRootInputs_distinct (ow : Nat) (tree : BitVec 64) :
    edgeAt 0 ow 0 0 (bgsCAt 0 0) tree ≠ edgeAt 0 ow 0 1 (bgsCAt 0 0) tree := by
  intro equal
  have header := congrArg BitVec.toNat (address_injective equal).1
  norm_num [edgeAt, bgsCAt, bgsC6, w0BgsEdge, BitVec.toNat_ofNat] at header
  omega

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.arity Layout.parent slot word
  from ShrincsGolfCandidate.V3.SecBlindGame in
theorem narrowInputs_distinct {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : outputWidth q ≠ .wide) :
    ∃ a ∈ f.inputs, ∃ b ∈ f.inputs, a.1 ≠ b.1 := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  have pair (a b : Fin (Layout.arity lay)) (distinct : Layout.parent lay a ≠ Layout.parent lay b) :
      ∃ x ∈ (Layout.frame lay q).inputs, ∃ y ∈ (Layout.frame lay q).inputs, x.1 ≠ y.1 := by
    unfold Layout.frame
    exact ⟨_, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩,
      _, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩, distinct⟩
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  · have kind : kindOf q = 1 := by assumption
    simp [outputWidth, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [outputWidth, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [outputWidth, kind] at narrow
  · split at layout
    · have kind : kindOf q = 4 := by assumption
      have root : slot q 8 4 = 0 ∧ slot q 18 3 = 0 ∧ slot q 21 6 = 0 := by
        simp only [outputWidth, kind, show ([1, 2, 3, 6].contains 4) = false by decide,
          Bool.false_eq_true, ↓reduceIte, show ((4 : Nat) == 4) = true by decide] at narrow
        split at narrow
        · next h => simpa [slot] using of_decide_eq_true h
        · simp at narrow
      obtain ⟨roundZero, depthZero, parentZero⟩ := root
      cases layout
      apply pair 0 1
      simpa [roundZero, depthZero, parentZero] using
        bgsRootInputs_distinct (slot q 12 6) (word q 1)
    · cases layout
  · split at layout
    · split at layout
      · cases layout
        exact pair 0 1 (SecBlindGame.top_children_distinct _ _ _)
      · cases layout
        exact pair 0 1 (SecBlindGame.top_children_distinct _ _ _)
    · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [outputWidth, kind] at narrow
  · split at layout
    · rename_i bound
      cases layout
      let l : Fin 4 := ⟨slot q 8 4, bound⟩
      have size : 1 < htL l := wotsArity l
      exact pair ⟨0, Nat.zero_lt_of_lt size⟩ ⟨1, size⟩
        (SecBlindGame.chain_first_two_distinct _ _ _ _)
    · cases layout
  · split at layout
    · cases layout
      exact pair 0 1 (SecBlindGame.xmss_children_distinct _ _ _ _)
    · cases layout
  · cases layout

theorem PairedExposed.ready {seen : BlindCore.Record Address} (paired : PairedExposed seen)
    {q : Query} {f : Frame Address} (decoded : decode q = some f) : BindingReady q seen f := by
  cases hw : outputWidth q
  · have nonwide : outputWidth q ≠ .wide := by rw [hw]; decide
    obtain ⟨a, ha, b, hb, distinct⟩ := narrowInputs_distinct decoded nonwide
    exact BindingReady.of_symmetric nonwide ha hb distinct
      (fun p hp => ⟨paired q f decoded nonwide p hp a ha, paired q f decoded nonwide p hp b hb⟩)
  · exact SecBlindGame.decodeFrame_wide_ready seen (decode_iff.mp decoded).1 hw
  · have nonwide : outputWidth q ≠ .wide := by rw [hw]; decide
    obtain ⟨a, ha, b, hb, distinct⟩ := narrowInputs_distinct decoded nonwide
    exact BindingReady.of_symmetric nonwide ha hb distinct
      (fun p hp => ⟨paired q f decoded nonwide p hp a ha, paired q f decoded nonwide p hp b hb⟩)

theorem request_risk_of_paired (g : BlindCore.Table Address)
    (q : Query) (s : SecBlindGame.State Address) (paired : PairedExposed s.seen)
    (out : (BitVec 256 × SecBlindGame.State Address) × Nat)
    (run : out ∈ support (BlindCore.billed g (SecBlindGame.request decode q s))) :
    BlindCore.invoice out ≤ Security.bindingRate q := by
  apply SecBlindGame.request_risk decode g q s out _ (fun _ hd => paired.ready hd) run
  cases hd : decode q with
  | none => simp
  | some f => exact fun _ => (decoded_public hd).1

abbrev keygenRoot : Address := xmssAt 3 (htH 3) 0 (0#64)

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot word
  from ShrincsGolfCandidate.V3.SecBlindGame in
open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem root_not_narrow_input {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : outputWidth q ≠ .wide)
    (p : Address × BlindCore.Label) (mem : p ∈ f.inputs) : p.1 ≠ keygenRoot := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  simp only [Layout.frame, List.mem_map] at mem
  obtain ⟨i, _, rfl⟩ := mem
  change Layout.parent lay i ≠ keygenRoot
  have kindRoot : headerField keygenRoot 2 6 = 8 := by decide
  have layerRoot : headerField keygenRoot 8 4 = 3 := by decide
  have heightRoot : headerField keygenRoot 12 4 = 9 := by decide
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  · have kind : kindOf q = 1 := by assumption
    simp [outputWidth, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [outputWidth, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [outputWidth, kind] at narrow
  · split at layout
    · have kind : kindOf q = 4 := by assumption
      have root : slot q 8 4 = 0 ∧ slot q 18 3 = 0 ∧ slot q 21 6 = 0 := by
        simp only [outputWidth, kind, show ([1, 2, 3, 6].contains 4) = false by decide,
          Bool.false_eq_true, ↓reduceIte, show ((4 : Nat) == 4) = true by decide] at narrow
        split at narrow
        · next h => simpa [slot] using of_decide_eq_true h
        · simp at narrow
      obtain ⟨roundZero, depthZero, parentZero⟩ := root
      cases layout
      have positive : bgsCAt 0 0 ≠ 0 := by decide
      intro eq
      have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
      simp [edgeAt, roundZero, depthZero, positive, field_at, w0BgsEdge, BitVec.toNat_ofNat] at same
      omega
    · cases layout
  · split at layout
    · split at layout
      · cases layout
        intro eq
        have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
        simp only [topAt] at same
        split at same
        · have depth : 0 ≠ bgsDepth 0 := by decide
          simp [ownerAt, depth, field_at, w0BgsMerge, BitVec.toNat_ofNat] at same
          omega
        · simp [field_at, w0BgsTopMerge, BitVec.toNat_ofNat] at same
          omega
      · cases layout
        intro eq
        have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
        simp only [topAt] at same
        split at same
        · have depth : 0 ≠ bgsDepth 0 := by decide
          simp [ownerAt, depth, field_at, w0BgsMerge, BitVec.toNat_ofNat] at same
          omega
        · simp [field_at, w0BgsTopMerge, BitVec.toNat_ofNat] at same
          omega
    · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [outputWidth, kind] at narrow
  · split at layout
    · cases layout
      intro eq
      have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
      simp only [chainAt] at same
      split at same <;>
        (simp [field_at, w0PrfWots, w0WotsStep, BitVec.toNat_ofNat] at same; omega)
    · cases layout
  · split at layout
    · rename_i valid
      cases layout
      intro eq
      dsimp only at eq
      unfold xmssAt at eq
      split at eq
      · have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
        simp [field_at, w0WotsCompress, BitVec.toNat_ofNat] at same
        omega
      · split at eq
        · rename_i promoted
          rw [promoted.1] at eq
          have same := (congrArg (fun d => headerField d 12 4) eq).trans heightRoot
          norm_num [field_at, w0XmssNode] at same
        · have layer := (congrArg (fun d => headerField d 8 4) eq).trans layerRoot
          have height := (congrArg (fun d => headerField d 12 4) eq).trans heightRoot
          have a : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
          have b : slot q 12 4 < 16 := Nat.mod_lt _ (by decide)
          simp only [field_at, w0XmssNode, BitVec.toNat_ofNat] at layer height
          have lower : slot q 8 4 = 3 := by omega
          have upper : slot q 12 4 ≤ 9 := by
            rw [lower] at valid
            exact valid.2.1
          omega
    · cases layout
  · cases layout

theorem pairedExposed_keygen (g : BlindCore.Table Address) :
    PairedExposed (Function.update (fun _ => none) keygenRoot (some (g keygenRoot))) := by
  intro q f decoded narrow a ha b hb
  simp only [Function.update_of_ne (root_not_narrow_input decoded narrow a ha),
    Function.update_of_ne (root_not_narrow_input decoded narrow b hb)]

/-- A request may disclose its output. For the paired invariant, it suffices
that every newly disclosed output lies outside all narrow input lists. -/
def ClosedExposure (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → (∀ p ∈ f.inputs, SecBlindGame.Visible seen p) →
    ∀ r frame, decode r = some frame → outputWidth r ≠ .wide →
      ∀ p ∈ frame.inputs, p.1 = f.site → seen f.site ≠ none

theorem PairedExposed.request {s : SecBlindGame.State Address} (paired : PairedExposed s.seen)
    (closed : ClosedExposure s.seen) (q : Query)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode q s)) : PairedExposed out.2.seen := by
  intro r frame hframe narrow a ha b hb
  have same {p : Address × BlindCore.Label} (hp : p ∈ frame.inputs) :
      out.2.seen p.1 = none ↔ s.seen p.1 = none := by
    open SecBlindGame in
    cases hc : s.cache q with
    | some y =>
      simp only [SecBlindGame.request, hc, mem_support_pure_iff] at run
      subst out
      rfl
    | none =>
      have residual (target : Option Address)
          (ran : out ∈ support (readResidual q target s)) :
          out.2.seen p.1 = none ↔ s.seen p.1 = none := by
        cases target <;> simp only [readResidual, mem_support_bind_iff, mem_support_pure_iff] at ran <;>
          obtain ⟨_, _, rfl⟩ := ran <;> rfl
      cases hd : decode q with
      | none => exact residual none (by simpa only [SecBlindGame.request, hc, hd] using run)
      | some f =>
        cases inspectResult : inspect s.seen f.inputs with
        | known =>
          simp only [SecBlindGame.request, hc, hd, inspectResult, mem_support_bind_iff,
            mem_support_pure_iff] at run
          obtain ⟨y, _, rfl⟩ := run
          change Function.update s.seen f.site (some y) p.1 = none ↔ _
          by_cases eq : p.1 = f.site
          · simpa only [eq, Function.update_self, reduceCtorEq, false_iff] using
              closed q f hd (inspect_seen inspectResult) r frame hframe narrow p hp eq
          · rw [Function.update_of_ne eq]
        | different =>
          exact residual (some f.site) (by simpa only [SecBlindGame.request, hc, hd, inspectResult] using run)
        | guess d x =>
          simp only [SecBlindGame.request, hc, hd, inspectResult, mem_support_bind_iff] at run
          obtain ⟨_, _, tail⟩ := run
          exact residual (some f.site) tail
  exact (same ha).trans ((paired r frame hframe narrow a ha b hb).trans (same hb).symm)

/-- The collision equality uses precisely the bits consumed by the verifier
at the output address of the query. -/
def ClearAtWidth (h : Hash) (checks : List (Query × Query)) : Prop :=
  ∀ p ∈ checks,
    (match outputWidth p.1 with
      | .narrow => loNode (h p.1) = loNode (h p.2)
      | .wide => loNode129 (h p.1) = loNode129 (h p.2)
      | .root => node129RootTo128 (loNode129 (h p.1)) = node129RootTo128 (loNode129 (h p.2))) →
    p.1 = p.2

theorem ClearAtWidth.mono {h : Hash} {xs ys : List (Query × Query)}
    (clear : ClearAtWidth h ys) (sub : xs ⊆ ys) : ClearAtWidth h xs :=
  fun p hp => clear p (sub hp)

theorem ClearAtWidth.cons {h : Hash} {p : Query × Query} {ps : List (Query × Query)}
    (clear : ClearAtWidth h (p :: ps)) :
    ((match outputWidth p.1 with
        | .narrow => loNode (h p.1) = loNode (h p.2)
        | .wide => loNode129 (h p.1) = loNode129 (h p.2)
        | .root => node129RootTo128 (loNode129 (h p.1)) = node129RootTo128 (loNode129 (h p.2))) →
      p.1 = p.2) ∧ ClearAtWidth h ps :=
  ⟨clear p (List.mem_cons_self ..), clear.mono (fun _ hp => List.mem_cons_of_mem _ hp)⟩

theorem eqAtWidth_iff_queryEq (h : Hash) (q₁ q₂ : Query) :
    (match outputWidth q₁ with
      | .narrow => loNode (h q₁) = loNode (h q₂)
      | .wide => loNode129 (h q₁) = loNode129 (h q₂)
      | .root => node129RootTo128 (loNode129 (h q₁)) = node129RootTo128 (loNode129 (h q₂))) ↔
    Extraction.queryEq h q₁ q₂ := by
  unfold outputWidth Extraction.queryEq
  dsimp only
  by_cases h1 : [1, 2, 3, 6].contains (kindOf q₁) = true
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : (kindOf q₁ == 4) = true
    · by_cases hr : (word0Of q₁).toNat / 2 ^ 8 % 16 = 0 ∧
          (word0Of q₁).toNat / 2 ^ 18 % 8 = 0 ∧ (word0Of q₁).toNat / 2 ^ 21 % 64 = 0
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
        rw [if_pos (decide_eq_true hr), if_pos hr]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
        rw [if_neg (by simpa using hr), if_neg hr]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]

theorem ClearAtWidth.toClear {h : Hash} {checks : List (Query × Query)}
    (clear : ClearAtWidth h checks) : Extraction.Clear h checks :=
  fun p hp eq => clear p hp ((eqAtWidth_iff_queryEq h p.1 p.2).mpr eq)

theorem ClearAtWidth.narrow {h : Hash} {checks : List (Query × Query)}
    (clear : ClearAtWidth h checks) (_width : ∀ p ∈ checks, outputWidth p.1 = .narrow) :
    Extraction.Clear h checks :=
  clear.toClear

private theorem zeroExtend64_injective :
    Function.Injective (fun v : BitVec 63 => v.zeroExtend 64) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun w : BitVec 64 => w.getLsbD i) h
  dsimp only at this
  simpa only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, decide_eq_true (show i < 64 by omega),
    Bool.true_and] using this

private theorem match_outputWidth_root {h : Hash} {q₁ q₂ : Query}
    (hw : outputWidth q₁ = .root)
    (eq : node129RootTo128 (loNode129 (h q₁)) = node129RootTo128 (loNode129 (h q₂))) :
    (match outputWidth q₁ with
      | .narrow => loNode (h q₁) = loNode (h q₂)
      | .wide => loNode129 (h q₁) = loNode129 (h q₂)
      | .root => node129RootTo128 (loNode129 (h q₁)) = node129RootTo128 (loNode129 (h q₂))) := by
  rw [hw]
  exact eq

private theorem match_outputWidth_wide {h : Hash} {q₁ q₂ : Query}
    (hw : outputWidth q₁ = .wide) (eq : loNode129 (h q₁) = loNode129 (h q₂)) :
    (match outputWidth q₁ with
      | .narrow => loNode (h q₁) = loNode (h q₂)
      | .wide => loNode129 (h q₁) = loNode129 (h q₂)
      | .root => node129RootTo128 (loNode129 (h q₁)) = node129RootTo128 (loNode129 (h q₂))) := by
  rw [hw]
  exact eq

theorem chain_extract_atWidth (h : Hash) (header : Nat → BitVec 64) (tree : BitVec 64)
    (x y : Node129) (start n : Nat)
    (wide : ∀ i node, outputWidth (chainRequest header tree i node) = .wide)
    (clear : ClearAtWidth h (chainChecks h (chainRequest header tree) x y start n))
    (eq : chain h (chainRequest header tree) x start n =
      chain h (chainRequest header tree) y start n) : x = y := by
  induction n generalizing x y start with
  | zero => exact eq
  | succ n ih =>
    obtain ⟨head, tail⟩ := ClearAtWidth.cons clear
    rw [chain, chain] at eq
    have e := ih _ _ _ tail eq
    have hq : chainRequest header tree start x = chainRequest header tree start y :=
      head (match_outputWidth_wide (wide start x) e)
    unfold chainRequest at hq
    have words := qBlock1_words hq
    exact Prod.ext words.2.2.1 (Prod.ext (zeroExtend64_injective words.2.2.2.1)
      (topBit64_injective words.2.2.2.2.2.2.1))

theorem xmssChecks_narrow (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64)
    (idx : Nat) (leaf : Node) (auth : Fin (htH l) → Node) :
    ∀ p ∈ xmssChecks h sk l tree idx leaf auth, outputWidth p.1 = .narrow := by
  intro p hp
  obtain ⟨k, _, mem⟩ := List.mem_filterMap.mp hp
  dsimp only at mem
  split at mem
  · cases e : xmssClimbOptF h l tree idx leaf auth k.val with
    | none => simp [e] at mem
    | some x =>
      simp only [e, Option.map_some, Option.some.injEq] at mem
      rw [← mem]
      change outputWidth (reqXmssNode _ _ _ _ _ _) = .narrow
      simp [outputWidth, kindOf_reqXmssNode]
  · cases mem

theorem wots_chain_fields_atWidth (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : Node) (within : t < HT_TOTAL_TREES)
    (clear : ClearAtWidth h (htLayerChecks h sk t l s child))
    (ok : v3VerifyHtLayerF h t l s child = some (xmssRootF h sk l (htTreeAddr t l))) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf (wotsCtr h l lf tree s child) tree child
    wotsAccept4Pair l dig.1 dig.2 = true ∧ s.auth = xmssAuthF h sk l tree lf ∧
      ∀ c, s.wots c = chainNode h sk l lf tree c (extractDigit l dig.1 dig.2 c) :=
  Extraction.wots_chain_fields h sk t l s child within clear.toClear ok

open private outputTarget from ShrincsGolfCandidate.V3.SecBlindGame in
theorem outputHit_same_width (g : BlindCore.Table Address) (q : Query) (d : Address)
    (x canon : BitVec 256) (planted : canon = g d) :
    (match outputWidth q with
      | .narrow => loNode x = loNode canon
      | .wide => loNode129 x = loNode129 canon
      | .root => node129RootTo128 (loNode129 x) = node129RootTo128 (loNode129 canon)) ↔
      SecBlindGame.OutputHit g q d x := by
  subst planted
  cases hw : outputWidth q
  · have eq : loNode x = loNode (g d) ↔ x.extractLsb' 0 128 = (g d).extractLsb' 0 128 := by
      rw [← encodeNode_loNode x, ← encodeNode_loNode (g d)]
      exact ⟨congrArg encodeNode, fun he => Function.LeftInverse.injective unpackNode16_packNode16 he⟩
    simpa only [hw, SecBlindGame.OutputHit, outputTarget, BlindCore.resolveTarget,
      BlindCore.Label.Hit] using eq
  · have eq : loNode129 x = loNode129 (g d) ↔ BlindCore.wideProj x = BlindCore.wideProj (g d) := by
      rw [← encodeNode129_loNode129 x, ← encodeNode129_loNode129 (g d)]
      exact ⟨congrArg encodeNode129, fun he => encodeNode129_injective he⟩
    simpa only [hw, SecBlindGame.OutputHit, outputTarget, BlindCore.resolveTarget,
      BlindCore.Label.Hit] using eq
  · have eq : node129RootTo128 (loNode129 x) = node129RootTo128 (loNode129 (g d)) ↔
        BlindCore.rootProj x = BlindCore.rootProj (g d) := by
      rw [← encodeNode_node129RootTo128_loNode129 x, ← encodeNode_node129RootTo128_loNode129 (g d)]
      exact ⟨congrArg encodeNode, fun he => Function.LeftInverse.injective unpackNode16_packNode16 he⟩
    simpa only [hw, SecBlindGame.OutputHit, outputTarget, BlindCore.resolveTarget,
      BlindCore.Label.Hit] using eq

theorem clearAtWidth_request {g : BlindCore.Table Address}
    {residual : Hash} {q canon : Query} {f fc : Frame Address}
    {s : SecBlindGame.State Address} {bad : Bool}
    (valid : SecBlindGame.Coherent decode g residual s)
    (decoded : decode q = some f) (canonical : decode canon = some fc) (same : f.site = fc.site)
    (matchCanon : fc.Matches g)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (SecBlindGame.request decode q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    ClearAtWidth (SecBlindGame.reference decode g residual) [(q, canon)] := by
  classical
  intro p hp eq
  rw [List.mem_singleton] at hp
  subst p
  have label : SecBlindGame.reference decode g residual canon = g f.site := by
    simp only [SecBlindGame.reference, canonical, if_pos matchCanon, same]
  have hit := (outputHit_same_width g q f.site _ _ label).mp eq
  exact (SecBlindGame.request_no_collision decode g residual q canon s bad valid f decoded
    (fun matchQuery => SecBlindGame.decodeFrame_unique g q canon f fc
      (decode_iff.mp decoded).1 (decode_iff.mp canonical).1 same matchQuery matchCanon)
    out run clear hit).1

/-! Digest completions distinguish the public H_MSG cache from the signer's
PRF_MSG values. Both occupy the same completion table at disjoint tags. -/

structure DigestMemo (sk : SecretKey) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) : Prop where
  digest : ∀ q, tagOf q = 3 → memo q = state.cache q
  prf : ∀ m, memo (reqPrfMsg (skPrfOf sk) m) = (state.signed m).map Prod.fst

theorem DigestMemo.initial (sk : SecretKey) :
    DigestMemo sk ∅ SecAdvance.initial := by
  constructor <;> simp [SecAdvance.initial]

theorem digest_prf_ne (sk : SecretKey) (m : Message) {q : Query} (tag : tagOf q = 3) :
    q ≠ reqPrfMsg (skPrfOf sk) m := by
  intro eq
  rw [eq, tagOf_reqPrfMsg] at tag
  contradiction

theorem DigestMemo.raw {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (q : Query) (tag : tagOf q = 3) (y : BitVec 256) :
    DigestMemo sk (memo.cacheQuery q y) {state with cache := state.cache.cacheQuery q y} := by
  constructor
  · intro p pt
    by_cases same : p = q
    · subst p
      simp only [QueryCache.cacheQuery_self]
    · simpa only [QueryCache.cacheQuery_of_ne _ _ same] using inv.digest p pt
  · intro m
    simpa only [QueryCache.cacheQuery_of_ne _ _ (Ne.symm (digest_prf_ne sk m tag))] using inv.prf m

def withPrfMemo (sk : SecretKey) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) (m : Message) (x : BitVec 256) : SecAdvance.State :=
  {state with cache := memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x}

theorem DigestMemo.withPrf_digest {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (m : Message) (x : BitVec 256) {q : Query} (tag : tagOf q = 3) :
    (withPrfMemo sk memo state m x).cache q = state.cache q := by
  simpa only [withPrfMemo, QueryCache.cacheQuery_of_ne _ _ (digest_prf_ne sk m tag)] using inv.digest q tag

theorem DigestMemo.withPrf_advance {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (m : Message) (r : Row) :
    SecAdvance.advance (withPrfMemo sk memo state m r.1) m r ↔ SecAdvance.advance state m r := by
  unfold SecAdvance.advance
  apply exists_congr
  intro q
  constructor <;> rintro ⟨matched, cached⟩ <;> refine ⟨matched, ?_⟩
  · obtain ⟨i, rfl⟩ := matched
    simpa only [inv.withPrf_digest m r.1 (tagOf_reqHMsg ..)] using cached
  · obtain ⟨i, rfl⟩ := matched
    simpa only [inv.withPrf_digest m r.1 (tagOf_reqHMsg ..)] using cached

open private prfMsg_injective from ShrincsGolfCandidate.V3.SecPlantedTransfer in
theorem DigestMemo.installed {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state) (m : Message) (r : Row) :
    DigestMemo sk (SecAdvance.install (withPrfMemo sk memo state m r.1) m r).cache
      (SecAdvance.install state m r) := by
  constructor
  · intro p tag
    simp only [install_cache, inv.withPrf_digest m r.1 tag]
  · intro n
    have none : programmedAnswer m r (reqPrfMsg (skPrfOf sk) n) = none := by
      cases h : programmedAnswer m r (reqPrfMsg (skPrfOf sk) n) with
      | none => rfl
      | some v =>
        obtain ⟨i, eq⟩ := SecAdvance.programmedAnswer_address h
        have tags := congrArg tagOf eq
        rw [tagOf_reqHMsg, tagOf_reqPrfMsg] at tags
        exact ((by decide : (3 : Nat) ≠ 2) tags).elim
    rw [install_cache, none, Option.none_or]
    change (memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) r.1) (reqPrfMsg (skPrfOf sk) n) =
      (Function.update state.signed m (some r) n).map Prod.fst
    by_cases eq : n = m
    · subst n
      simp only [QueryCache.cacheQuery_self, Function.update_self, Option.map_some]
    · simpa only [Function.update_of_ne eq,
        QueryCache.cacheQuery_of_ne _ _ (fun h => eq (prfMsg_injective (skPrfOf sk) h))] using inv.prf n

theorem open_fresh_prf {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (memo : QueryCache HashSpec) (m : Message) (inside : reqPrfMsg (skPrfOf sk) m ∈ E)
    (fresh : memo (reqPrfMsg (skPrfOf sk) m) = none) (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E memo words)
      run (h (reqPrfMsg (skPrfOf sk) m)) h] =
    𝒮[($ᵗ BitVec 256) >>= fun x => ($ᵗ Words E) >>= fun words =>
      run x (digestHash sk ordinary
        (SecTransfer.extend E (memo.cacheQuery (reqPrfMsg (skPrfOf sk) m) x) words))] := by
  let q := reqPrfMsg (skPrfOf sk) m
  change memo q = none at fresh
  change 𝒮[($ᵗ Words E) >>= fun words =>
    let h := digestHash sk ordinary (SecTransfer.extend E memo words)
    run (h q) h] = _
  have value (h : Hash) : digestHash sk ordinary h q = h q :=
    if_pos (show DigestRegion sk q from Or.inr ⟨m, rfl⟩)
  simpa only [value, randomOracle.run_eq, fresh, bind_assoc, pure_bind] using
    SecTransfer.extend_sample_query E memo q inside (fun x h => run x (digestHash sk ordinary h))

theorem open_fresh_prefix {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) (inv : DigestMemo sk memo state) (m : Message) (x : BitVec 256)
    (clear : ¬ SecAdvance.advance state m (x, fun _ => 0))
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E (withPrfMemo sk memo state m x).cache words)
      run (findFtsCtrF h (loNode x) m) h] =
    𝒮[($ᵗ (SecAdvance.Counter → BitVec 256)) >>= fun tape => ($ᵗ Words E) >>= fun words =>
      let row : Row := (x, tape)
      let next := SecAdvance.install (withPrfMemo sk memo state m x) m row
      run (SecAdvance.stop row) (digestHash sk ordinary (SecTransfer.extend E next.cache words))] := by
  have eq (h : Hash) :
      findFtsCtrF (digestHash sk ordinary h) (loNode x) m = findFtsCtrF h (loNode x) m := by
    unfold findFtsCtrF
    congr 1
    funext c
    rw [digestHash, if_pos (show DigestRegion sk (reqHMsg c (loNode x) m) from
      Or.inl (tagOf_reqHMsg ..))]
  simp only [eq]
  exact openUnadvancedHMsgPrefix E m (withPrfMemo sk memo state m x) (x, fun _ => 0)
    (fun bad => clear ((inv.withPrf_advance m _).mp bad))
    (fun i _ => all ((SecPlanting.mem_structuredQueries _).mpr
      (by rw [reqHMsg, qBlock1]; change 0 < 6; decide)))
    (fun ctr h => run ctr (digestHash sk ordinary h))

theorem DigestMemo.signedHash {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SecAdvance.State} (inv : DigestMemo sk memo state)
    (ordinary : Hash) (E : Finset Query) (words : Words E) :
    digestHash sk ordinary (SecTransfer.extend E memo words) =
      signedHash (digestHash sk ordinary (SecTransfer.extend E ∅ words)) sk state := by
  classical
  funext q
  by_cases tag : tagOf q = 3
  · have region : DigestRegion sk q := Or.inl tag
    rw [digestHash, if_pos region, SecPlantedTransfer.signedHash, if_pos tag, digestHash, if_pos region]
    simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, inv.digest q tag]
  · by_cases addr : ∃ m, reqPrfMsg (skPrfOf sk) m = q
    · have region : DigestRegion sk q := Or.inr addr
      rw [digestHash, if_pos region, SecPlantedTransfer.signedHash, if_neg tag, dif_pos addr,
        digestHash, if_pos region]
      have prf : memo q = (state.signed (Classical.choose addr)).map Prod.fst := by
        conv_lhs => rw [← Classical.choose_spec addr]
        exact inv.prf _
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, prf]
    · have outside : ¬ DigestRegion sk q := fun reg => reg.elim tag addr
      rw [signedHash_outside _ _ _ _ outside]
      simp only [digestHash, if_neg outside]

theorem extend_completion (E : Finset Query) (memo : QueryCache HashSpec) (words : Words E)
    (inside : ∀ q, q ∉ E → memo q = none) :
    SecTransfer.extend E ∅ (fun q : E => SecTransfer.extend E memo words q.val) =
      SecTransfer.extend E memo words := by
  classical
  funext q
  by_cases mem : q ∈ E
  · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem]
  · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem, inside q mem]

def nodeAt (g : BlindCore.Table Address) (a : Address) : Node :=
  decodeNode ((g a).extractLsb' 0 128)

def rootNodeAt (g : BlindCore.Table Address) (a : Address) : Node :=
  decodeNode (BlindCore.rootProj (g a))

def bgsGuardSite6 (d : HMsgDecoded) (ri : Fin 7) : Address :=
  guardAt ri.val (roundOwner d ri) (d.leaves6 ri).val
    (11 - unrankCw6 (d.cws6 ri) 6) (bgsTree d)

def bgsGuardSite5 (d : HMsgDecoded) : Address :=
  guardAt 7 (d.leaves6 6).val d.leaf7.val (13 - unrankCw5 d.cw7 5) (bgsTree d)

def bgsEdgeSite6 (d : HMsgDecoded) (ri : Fin 7) (k : Fin 6) : Address :=
  let depth : Fin 7 := ⟨5 - k.val, by omega⟩
  let idx := ((d.leaves6 ri).val / 2 ^ k.val) ^^^ 1
  edgeAt ri.val (roundOwner d ri) depth.val idx
    (bgsC6 depth - unrankCw6 (d.cws6 ri) depth) (bgsTree d)

def bgsEdgeSite5 (d : HMsgDecoded) (k : Fin 5) : Address :=
  let depth : Fin 6 := ⟨4 - k.val, by omega⟩
  let idx := (d.leaf7.val / 2 ^ k.val) ^^^ 1
  edgeAt 7 (d.leaves6 6).val depth.val idx
    (bgsC5 depth - unrankCw5 d.cw7 depth) (bgsTree d)

def bgsTopSite (d : HMsgDecoded) (k : Fin 4) : Address :=
  topAt (3 - k.val + 1) ((d.uIdx.val / 2 ^ k.val) ^^^ 1) (bgsTree d)

def bgsTopNodeAt (g : BlindCore.Table Address) (d : HMsgDecoded) (k : Fin 4) : Node :=
  if k.val = 0 then rootNodeAt g (bgsTopSite d k) else nodeAt g (bgsTopSite d k)

theorem sibling_lt_pow {index height k : Nat} (valid : index < 2 ^ height)
    (level : k < height) : (index / 2 ^ k) ^^^ 1 < 2 ^ (height - k) := by
  have child : index / 2 ^ k < 2 ^ (height - k) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [← pow_add, Nat.sub_add_cancel level.le]
  exact Nat.xor_lt_two_pow child (Nat.one_lt_two_pow (by omega))

theorem roundOwner_lt (d : HMsgDecoded) (ri : Fin 7) : roundOwner d ri < 64 := by
  unfold roundOwner
  split
  · exact d.uIdx.isLt.trans (by decide)
  · exact (d.leaves6 _).isLt

theorem bgsC6_le (d : Fin 7) : bgsC6 d ≤ 16 := by
  fin_cases d <;> decide

theorem bgsC5_le (d : Fin 6) : bgsC5 d ≤ 16 := by
  fin_cases d <;> decide

theorem bgsOwnerCanonical (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (ri ow : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64)
    (d idx : Nat) (hd : d ≤ bgsDepth ri) (hi : idx < 2 ^ d) :
    let h := seededReference E all sk seeds rows base
    encodeNode129 (bgsOwnerNodeF h (skSeedOf sk) tree ri ow
      (bgsNextRootsF h (skSeedOf sk) tree ri) d idx) =
      BlindCore.wideProj (labels (lowHalf seeds) rows (ownerAt ri ow d idx tree)) := by
  refine owner_planted E all sk seeds rows base ri ow tree hr ho _ ?_ ?_ d idx hd hi
  · intro j hj next
    unfold bgsNextRootsF
    rw [if_pos next]
    have small : j < 64 := hj.trans_le (Nat.pow_le_pow_right (by decide) (bgs_depth_bounds ri).2)
    exact round_planted E all sk seeds rows base (ri + 1) j tree (by omega) small
  · intro hn j
    rw [bgsNextRootsF, if_neg hn]

theorem bgsSign6_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (d : HMsgDecoded) (ri : Fin 7) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestRound6 h (skSeedOf sk) d ri =
      ⟨loNode129 (g (bgsGuardSite6 d ri)), fun k => loNode129 (g (bgsEdgeSite6 d ri k))⟩ := by
  intro h g
  let ow := roundOwner d ri
  let lf := (d.leaves6 ri).val
  let e := unrankCw6 (d.cws6 ri)
  have hr : ri.val < 8 := ri.isLt.trans (by decide)
  have ho : ow < 64 := roundOwner_lt d ri
  have hlf : lf < 64 := (d.leaves6 ri).isLt
  have guard : (honestRound6 h (skSeedOf sk) d ri).guard = loNode129 (g (bgsGuardSite6 d ri)) := by
    have last : (⟨6, by decide⟩ : Fin 7) = 6 := Fin.ext rfl
    have enc := guard_planted E all sk seeds rows base ri.val ow lf (bgsTree d) hr ho hlf
      (11 - e 6) (by omega)
    exact encodeNode129_injective (by
      simpa only [honestRound6, bgsSignRound6F, bgsGuardSite6, ow, lf, e, h, g, last]
        using enc.trans (encodeNode129_loNode129 _).symm)
  have edges (k : Fin 6) :
      (honestRound6 h (skSeedOf sk) d ri).edges k = loNode129 (g (bgsEdgeSite6 d ri k)) := by
    let depth : Fin 7 := ⟨5 - k.val, by omega⟩
    let i := (lf / 2 ^ k.val) ^^^ 1
    have hi : i < 2 ^ (depth.val + 1) := by
      have ex : 6 - k.val = depth.val + 1 := by dsimp [depth]; omega
      rw [← ex]
      exact sibling_lt_pow hlf k.isLt
    have hd : depth.val < 6 := by dsimp [depth]; omega
    have bounded : i < 128 := hi.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show depth.val + 1 ≤ 7 by omega))
    have inner : depth.val + 1 ≤ bgsDepth ri.val := by
      rw [bgsDepth, if_neg (by have := ri.isLt; omega)]
      omega
    have len : bgsC6 depth - e depth ≤ 16 := (Nat.sub_le ..).trans (bgsC6_le depth)
    have src := bgsOwnerCanonical E all sk seeds rows base ri.val ow (bgsTree d) hr ho
      (depth.val + 1) i inner hi
    have enc := edge_planted E all sk seeds rows base ri.val ow depth.val i (bgsTree d)
      hr ho hd bounded _ src (bgsC6 depth - e depth) len
    exact encodeNode129_injective (by
      simpa only [honestRound6, bgsSignRound6F, bgsEdgeSite6, ow, lf, depth, i, e, h, g,
        show 5 - (5 - k.val) = k.val by omega] using enc.trans (encodeNode129_loNode129 _).symm)
  exact congrArg₂ BgsRound6Sig.mk guard (funext edges)

theorem bgsSign5_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestRound5 h (skSeedOf sk) d =
      ⟨loNode129 (g (bgsGuardSite5 d)), fun k => loNode129 (g (bgsEdgeSite5 d k))⟩ := by
  intro h g
  let ow := (d.leaves6 6).val
  let lf := d.leaf7.val
  let e := unrankCw5 d.cw7
  have ho : ow < 64 := (d.leaves6 6).isLt
  have hlf : lf < 64 := d.leaf7.isLt.trans (by decide)
  have guard : (honestRound5 h (skSeedOf sk) d).guard = loNode129 (g (bgsGuardSite5 d)) := by
    have last : (⟨5, by decide⟩ : Fin 6) = 5 := Fin.ext rfl
    have enc := guard_planted E all sk seeds rows base 7 ow lf (bgsTree d) (by decide) ho hlf
      (13 - e 5) (by omega)
    exact encodeNode129_injective (by
      simpa only [honestRound5, bgsSignRound5F, bgsGuardSite5, ow, lf, e, h, g, last]
        using enc.trans (encodeNode129_loNode129 _).symm)
  have edges (k : Fin 5) : (honestRound5 h (skSeedOf sk) d).edges k =
      loNode129 (g (bgsEdgeSite5 d k)) := by
    let depth : Fin 6 := ⟨4 - k.val, by omega⟩
    let i := (lf / 2 ^ k.val) ^^^ 1
    have hi : i < 2 ^ (depth.val + 1) := by
      have ex : 5 - k.val = depth.val + 1 := by dsimp [depth]; omega
      rw [← ex]
      exact sibling_lt_pow d.leaf7.isLt k.isLt
    have hd : depth.val < 5 := by dsimp [depth]; omega
    have bounded : i < 128 := hi.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show depth.val + 1 ≤ 7 by omega))
    have inner : depth.val + 1 ≤ bgsDepth 7 := by change depth.val + 1 ≤ 5; omega
    have len : bgsC5 depth - e depth ≤ 16 := (Nat.sub_le ..).trans (bgsC5_le depth)
    have src := bgsOwnerCanonical E all sk seeds rows base 7 ow (bgsTree d) (by decide) ho
      (depth.val + 1) i inner hi
    have enc := edge_planted E all sk seeds rows base 7 ow depth.val i (bgsTree d)
      (by decide) ho (by omega) bounded _ src (bgsC5 depth - e depth) len
    exact encodeNode129_injective (by
      simpa only [honestRound5, bgsSignRound5F, bgsEdgeSite5, ow, lf, depth, i, e, h, g,
        show 4 - (4 - k.val) = k.val by omega] using enc.trans (encodeNode129_loNode129 _).symm)
  exact congrArg₂ BgsRound5Sig.mk guard (funext edges)

theorem bgsSignTop_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uIdx.val = bgsTopNodeAt g d := by
  intro h g
  funext k
  have height : 3 - k.val + 1 ≤ 4 := by omega
  have bound : (d.uIdx.val / 2 ^ k.val) ^^^ 1 < 2 ^ (3 - k.val + 1) := by
    rw [show 3 - k.val + 1 = 4 - k.val by omega]
    exact sibling_lt_pow d.uIdx.isLt k.isLt
  have enc := bgs_top_planted E all sk seeds rows base (bgsTree d) (3 - k.val + 1)
    ((d.uIdx.val / 2 ^ k.val) ^^^ 1) height bound
  by_cases hk : k.val = 0
  · have h4 : 3 - k.val + 1 = 4 := by omega
    simpa only [bgsSignUPathF, bgsTopNodeAt, hk, ↓reduceIte, rootNodeAt, bgsTopSite, h4,
      decodeNode, encodeNode, unpackNode16_packNode16] using congrArg decodeNode enc
  · have hne : 3 - k.val + 1 ≠ 4 := by omega
    simpa only [bgsSignUPathF, bgsTopNodeAt, hk, ↓reduceIte, nodeAt, bgsTopSite, hne,
      decodeNode, encodeNode, unpackNode16_packNode16] using congrArg decodeNode enc

def xmssRootSite (d : HMsgDecoded) (l : Fin 4) : Address :=
  xmssAt l.val (htH l) 0 (htTreeAddr d.treeIdx.val l)

def xmssAuthSite (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) : Option Address :=
  let sibling := (htLeafIdx d.treeIdx.val l / 2 ^ k.val) ^^^ 1
  if sibling < xmssLevelCount (htN l) k.val then
    some (xmssAt l.val k.val sibling (htTreeAddr d.treeIdx.val l))
  else none

def wotsSignSite (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) : Address :=
  let digit := extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
  chainAt l.val (htLeafIdx d.treeIdx.val l) c.val digit (htTreeAddr d.treeIdx.val l)

theorem wotsSign_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4)
    (ans : BitVec 256) (c : Fin (htL l)) :
    let h := seededReference E all sk seeds rows base
    let lf := htLeafIdx d.treeIdx.val l
    let ta := htTreeAddr d.treeIdx.val l
    let digit := extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
    chainNode h (skSeedOf sk) l lf ta c digit =
      loNode129 (labels (lowHalf seeds) rows (wotsSignSite d l ans c)) := by
  intro h lf ta digit
  have hl : lf < 4096 := (htLeafIdx_lt_htN d.treeIdx l).trans_le (by fin_cases l <;> decide)
  have hc : c.val < 256 := c.isLt.trans_le ((htL_le_22 l).trans (by decide))
  have bound : htW l - 1 ≤ 256 := by fin_cases l <;> decide
  have step : digit ≤ 256 := (extractDigit_le_w_sub_one l _ _ c).trans bound
  have enc := wots_planted E all sk seeds rows base l lf c.val ta hl hc digit step
  exact encodeNode129_injective (by
    simpa only [chainNode, wotsSignSite] using enc.trans (encodeNode129_loNode129 _).symm)

theorem xmssAuth_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    xmssAuthF (seededReference E all sk seeds rows base) (skSeedOf sk)
      l (htTreeAddr d.treeIdx.val l) (htLeafIdx d.treeIdx.val l) =
      fun k => ((xmssAuthSite d l k).map (nodeAt (labels (lowHalf seeds) rows))).getD (0#64, 0#64) := by
  funext k
  unfold xmssAuthF xmssAuthSite
  dsimp only
  split
  · rename_i valid
    have enc := xmss_planted E all sk seeds rows base l (htTreeAddr d.treeIdx.val l)
      k.val _ k.isLt.le valid
    simpa only [Option.map_some, Option.getD_some, nodeAt, decodeNode, encodeNode, unpackNode16_packNode16]
      using congrArg decodeNode enc
  · rfl

theorem xmssRoot_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    xmssRootF (seededReference E all sk seeds rows base) (skSeedOf sk)
      l (htTreeAddr d.treeIdx.val l) = nodeAt (labels (lowHalf seeds) rows) (xmssRootSite d l) := by
  have enc := xmss_planted E all sk seeds rows base l (htTreeAddr d.treeIdx.val l)
    (htH l) 0 le_rfl (by rw [xmssLevelCount_top]; decide)
  simpa only [xmssRootF, xmssRootSite, nodeAt, decodeNode, encodeNode, unpackNode16_packNode16]
    using congrArg decodeNode enc

open private publicLayout layoutAt from ShrincsGolfCandidate.V3.SecBlindGame in
theorem decode_kind_nine {q : Query} (tag : tagOf q = 0) (kind : kindOf q = 9) :
    decode q = none := by
  have e : publicLayout q = none := by
    unfold publicLayout
    rw [tag, kind]
    rfl
  simp only [decode, SecBlindGame.decodeFrame, e, Option.filter_none]

theorem kindNine_residual (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (q : Query)
    (tag : tagOf q = 0) (kind : kindOf q = 9) :
    seededReference E all sk seeds rows base q = SecTransfer.extend E ∅ base q := by
  have safe : ¬ Security.SeedRequest sk q := by
    intro hs
    exact ((by decide : (0 : Nat) ≠ 1) (tag.symm.trans hs.1)).elim
  have value := seededReference_outside_seed sk E all seeds rows base q safe
  have unframed : decode q = none := decode_kind_nine tag kind
  simpa only [SecBlindGame.reference, unframed] using value


def layerReceipt (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4)
    (ctr : Nat) (ans : BitVec 256) : HtLayerSig l :=
  ⟨fun c => loNode129 (g (wotsSignSite d l ans c)),
    fun k => ((xmssAuthSite d l k).map (nodeAt g)).getD (0#64, 0#64),
    BitVec.ofNat (htCtrStoredBits l) (ctr / 8)⟩

theorem signLayer_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) (child : Node) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    let r := SecTransfer.extend E ∅ base
    let lf := htLeafIdx d.treeIdx.val l
    let ta := htTreeAddr d.treeIdx.val l
    v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l child = (do
      let ctr ← findWotsCtrF r l lf ta child
      let ans := r (reqWotsDigest l.val lf ctr ta child)
      pure (layerReceipt g d l ctr ans, nodeAt g (xmssRootSite d l))) := by
  intro h g r lf ta
  have value (c : Nat) : h (reqWotsDigest l.val lf c ta child) = r (reqWotsDigest l.val lf c ta child) :=
    kindNine_residual E all sk seeds rows base _ (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  have ctr : findWotsCtrF h l lf ta child = findWotsCtrF r l lf ta child := by
    unfold findWotsCtrF
    simp only [value]
  unfold v3SignHtLayerF
  change (findWotsCtrF h l lf ta child >>= _) = _
  rw [ctr]
  cases hctr : findWotsCtrF r l lf ta child with
  | none => rfl
  | some c =>
    have wots : (fun i : Fin (htL l) =>
        chainNode h (skSeedOf sk) l lf ta i
          (extractDigit l ((r (reqWotsDigest l.val lf c ta child)).extractLsb' 0 64)
            ((r (reqWotsDigest l.val lf c ta child)).extractLsb' 64 64) i)) =
        fun i => loNode129 (g (wotsSignSite d l (r (reqWotsDigest l.val lf c ta child)) i)) :=
      funext (wotsSign_at E all sk seeds rows base d l (r (reqWotsDigest l.val lf c ta child)))
    let ans := r (reqWotsDigest l.val lf c ta child)
    have auth :
        xmssAuthF h (skSeedOf sk) l ta lf =
          fun k => ((xmssAuthSite d l k).map (nodeAt g)).getD (0#64, 0#64) :=
      xmssAuth_at E all sk seeds rows base d l
    have root : xmssRootF h (skSeedOf sk) l ta = nodeAt g (xmssRootSite d l) :=
      xmssRoot_at E all sk seeds rows base d l
    change some ((⟨(fun i => chainNode h (skSeedOf sk) l lf ta i
      (extractDigit l ((h (reqWotsDigest l.val lf c ta child)).extractLsb' 0 64)
        ((h (reqWotsDigest l.val lf c ta child)).extractLsb' 64 64) i)),
      xmssAuthF h (skSeedOf sk) l ta lf, BitVec.ofNat (htCtrStoredBits l) (c / 8)⟩ : HtLayerSig l),
      xmssRootF h (skSeedOf sk) l ta) = some (layerReceipt g d l c ans, nodeAt g (xmssRootSite d l))
    rw [value, auth, root, wots]
    rfl

def htInputSite (d : HMsgDecoded) : Fin 4 → Address
  | ⟨0, _⟩ => topAt 0 0 (bgsTree d)
  | ⟨1, _⟩ => xmssRootSite d 0
  | ⟨2, _⟩ => xmssRootSite d 1
  | ⟨3, _⟩ => xmssRootSite d 2

theorem htInput_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    htInput (seededReference E all sk seeds rows base) (skSeedOf sk) d l =
      nodeAt (labels (lowHalf seeds) rows) (htInputSite d l) := by
  fin_cases l
  · have enc := bgs_top_planted E all sk seeds rows base (bgsTree d) 0 0 (by decide) (by decide)
    simpa only [htInput, htInputSite, dif_pos trivial, bgsRootF, nodeAt, decodeNode, encodeNode,
      unpackNode16_packNode16, show ¬ (0 : Nat) = 4 by decide, ↓reduceIte]
      using congrArg decodeNode enc
  · exact xmssRoot_at E all sk seeds rows base d 0
  · exact xmssRoot_at E all sk seeds rows base d 1
  · exact xmssRoot_at E all sk seeds rows base d 2

def wotsWire (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (c : Nat) : Query :=
  reqWotsDigest l.val (htLeafIdx d.treeIdx.val l) c (htTreeAddr d.treeIdx.val l) (nodeAt g (htInputSite d l))

def signLayerReceipt (g : BlindCore.Table Address) (residual : Hash)
    (d : HMsgDecoded) (l : Fin 4) : Option (HtLayerSig l) := do
  let ctr ← findWotsCtrF residual l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l)
    (nodeAt g (htInputSite d l))
  pure (layerReceipt g d l ctr (residual (wotsWire g d l ctr)))

def makeReceipt (g : BlindCore.Table Address) (d : HMsgDecoded) (randomizer : Node) (ctr : Nat)
    (s0 : HtLayerSig 0) (s1 : HtLayerSig 1) (s2 : HtLayerSig 2) (s3 : HtLayerSig 3) : Sig :=
  { rand := randomizer
    uPath := bgsTopNodeAt g d
    bgs6 := fun ri => ⟨loNode129 (g (bgsGuardSite6 d ri)),
      fun k => loNode129 (g (bgsEdgeSite6 d ri k))⟩
    bgs7 := ⟨loNode129 (g (bgsGuardSite5 d)),
      fun k => loNode129 (g (bgsEdgeSite5 d k))⟩
    ht := fun l => match l with
      | ⟨0, _⟩ => s0
      | ⟨1, _⟩ => s1
      | ⟨2, _⟩ => s2
      | ⟨3, _⟩ => s3
    ctrFts := BitVec.ofNat BGS_CTR_STORED_BITS (ctr / 8)
    validTrits := true }

def signatureReceipt (g : BlindCore.Table Address) (residual : Hash)
    (d : HMsgDecoded) (randomizer : Node) (ctr : Nat) : Option Sig :=
  (signLayerReceipt g residual d 0).bind fun s0 =>
    (signLayerReceipt g residual d 1).bind fun s1 =>
      (signLayerReceipt g residual d 2).bind fun s2 =>
        (signLayerReceipt g residual d 3).bind fun s3 =>
          some (makeReceipt g d randomizer ctr s0 s1 s2 s3)

theorem compareLayers {α : Type}
    (f : (l : Fin 4) → Node → Option (HtLayerSig l × Node))
    (start r0 r1 r2 r3 : Node)
    (s0 : Option (HtLayerSig 0)) (s1 : Option (HtLayerSig 1))
    (s2 : Option (HtLayerSig 2)) (s3 : Option (HtLayerSig 3))
    (a0 : f 0 start = s0.map (fun x => (x, r0)))
    (a1 : f 1 r0 = s1.map (fun x => (x, r1)))
    (a2 : f 2 r1 = s2.map (fun x => (x, r2)))
    (a3 : f 3 r2 = s3.map (fun x => (x, r3)))
    (make : HtLayerSig 0 → HtLayerSig 1 → HtLayerSig 2 → HtLayerSig 3 → α) :
    (f 0 start).bind (fun x0 => (f 1 x0.2).bind (fun x1 => (f 2 x1.2).bind
      (fun x2 => (f 3 x2.2).bind (fun x3 => some (make x0.1 x1.1 x2.1 x3.1))))) =
      s0.bind (fun x0 => s1.bind (fun x1 => s2.bind (fun x2 => s3.bind
        (fun x3 => some (make x0 x1 x2 x3))))) := by
  rw [a0]
  cases s0 with
  | none => rfl
  | some x0 =>
    simp only [Option.map_some, Option.bind]
    rw [a1]
    cases s1 with
    | none => rfl
    | some x1 =>
      simp only [Option.map_some]
      rw [a2]
      cases s2 with
      | none => rfl
      | some x2 =>
        simp only [Option.map_some]
        rw [a3]
        cases s3 <;> rfl

theorem signature_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (m : Message) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    let residual := SecTransfer.extend E ∅ base
    let randomizer := loNode (h (reqPrfMsg (skPrfOf sk) m))
    v3SignStructF h sk m = (do
      let ctr ← findFtsCtrF h randomizer m
      let d := decodeHMsg (h (reqHMsg ctr randomizer m))
      signatureReceipt g residual d randomizer ctr) := by
  intro h g residual randomizer
  unfold v3SignStructF
  change (findFtsCtrF h randomizer m).bind _ = (findFtsCtrF h randomizer m).bind _
  refine congrArg ((findFtsCtrF h randomizer m).bind) (funext fun ctr => ?_)
  let d := decodeHMsg (h (reqHMsg ctr randomizer m))
  let f := fun l => v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l
  let c := fun l => nodeAt g (htInputSite d l)
  let r := fun l => nodeAt g (xmssRootSite d l)
  let o := fun l => signLayerReceipt g residual d l
  have step (l : Fin 4) : f l (c l) = (o l).map (fun s => (s, r l)) := by
    change v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l (c l) = _
    rw [signLayer_at E all sk seeds rows base d l (c l)]
    unfold o signLayerReceipt Option.map
    cases findWotsCtrF residual l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l) (c l) <;> rfl
  have init : bgsRootF h (skSeedOf sk) (bgsTree d) = c 0 :=
    htInput_at E all sk seeds rows base d 0
  let build (x0 : HtLayerSig 0) (x1 : HtLayerSig 1) (x2 : HtLayerSig 2) (x3 : HtLayerSig 3) : Sig :=
    { rand := randomizer
      uPath := bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uIdx.val
      bgs6 := honestRound6 h (skSeedOf sk) d
      bgs7 := honestRound5 h (skSeedOf sk) d
      ht := fun l => match l with
        | ⟨0, _⟩ => x0
        | ⟨1, _⟩ => x1
        | ⟨2, _⟩ => x2
        | ⟨3, _⟩ => x3
      ctrFts := BitVec.ofNat BGS_CTR_STORED_BITS (ctr / 8)
      validTrits := true }
  have fields : build = makeReceipt g d randomizer ctr := by
    funext x0 x1 x2 x3
    unfold build makeReceipt
    rw [bgsSignTop_at E all sk seeds rows base d,
      funext (bgsSign6_at E all sk seeds rows base d), bgsSign5_at E all sk seeds rows base d]
  change (f 0 (bgsRootF h (skSeedOf sk) (bgsTree d))).bind
    (fun x0 => (f 1 x0.2).bind (fun x1 => (f 2 x1.2).bind
      (fun x2 => (f 3 x2.2).bind (fun x3 => some (build x0.1 x1.1 x2.1 x3.1))))) =
      signatureReceipt g residual d randomizer ctr
  unfold signatureReceipt
  rw [init, ← fields]
  exact compareLayers f (c 0) (r 0) (r 1) (r 2) (r 3) (o 0) (o 1) (o 2) (o 3)
    (step 0) (step 1) (step 2) (step 3) build

def grindCalls (fuel : Nat) (found : Option Nat) : Nat :=
  (found.map Nat.succ).getD fuel

theorem findCtrSteps_eq (test : Nat → Bool) (fuel start : Nat) :
    findCtrSteps test fuel start =
      ((findCtrAux test fuel start).map (fun c => c + 1 - start)).getD fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases accept : test start = true
    · simp [findCtrSteps, findCtrAux, accept]
    · simp only [findCtrSteps, findCtrAux, accept, Bool.false_eq_true, if_false, ih]
      cases found : findCtrAux test fuel (start + 1) with
      | none => simp [Nat.add_comm]
      | some c =>
        have startAt := (findCtrAux_some _ _ _ _ found).1
        simp only [Option.map_some, Option.getD_some]
        omega

theorem findCtrSteps_zero (test : Nat → Bool) (fuel : Nat) :
    findCtrSteps test fuel 0 = grindCalls fuel (findCtrAux test fuel 0) := by
  simpa only [grindCalls, Nat.sub_zero, Nat.succ_eq_add_one] using findCtrSteps_eq test fuel 0

def wotsStop (g : BlindCore.Table Address) (r : Hash) (d : HMsgDecoded) (l : Fin 4) :
    Option Nat :=
  findWotsCtrF r l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l)
    (nodeAt g (htInputSite d l))

def wotsFees (fts : Nat) (stop : Fin 4 → Option Nat) (cost : Fin 4 → Nat) : Nat :=
  fts + 759551 + cost 0 +
  match stop 0 with
  | none => 0
  | some _ =>
    592383 + cost 1 +
    match stop 1 with
    | none => 0
    | some _ =>
      970751 + cost 2 +
      match stop 2 with
      | none => 0
      | some _ =>
        676863 + cost 3 +
        match stop 3 with
        | none => 0
        | some _ => 389375

def receiptCost (stop : Option Nat) (g : BlindCore.Table Address)
    (r : Hash) (field : Nat → HMsgDecoded) : Nat :=
  let fts := grindCalls (BGS_GM + 1) stop
  1 + match stop with
  | none => fts
  | some c =>
    let d := field c
    wotsFees fts (wotsStop g r d) (fun l => grindCalls (htGm l + 1) (wotsStop g r d l))

def bgsOwnerOpens (tree : BitVec 64) (ri ow lf depth : Nat) (steps : Nat → Nat) :
    List Address :=
  let guardCap := bgsCAt ri depth
  let guard := ((List.range (guardCap + 1)).drop (guardCap - steps depth)).map
    (fun step => guardAt ri ow lf step tree)
  let edge := (List.range depth).flatMap fun k =>
    let d := depth - k - 1
    let idx := lf / 2 ^ k
    let cap := bgsCAt ri d
    let active := (List.range (cap + 1)).map (fun step => edgeAt ri ow d idx step tree)
    let sibling := ((List.range (cap + 1)).drop (cap - steps d)).map
      (fun step => edgeAt ri ow d (idx ^^^ 1) step tree)
    active ++ sibling
  ownerAt ri ow 0 0 tree :: guard ++ edge

def bgsReceiptSites (d : HMsgDecoded) : List Address :=
  (List.finRange 4).map (bgsTopSite d) ++
  (List.finRange 7).flatMap (fun ri =>
    bgsGuardSite6 d ri :: (List.finRange 6).map (bgsEdgeSite6 d ri)) ++
  bgsGuardSite5 d :: (List.finRange 5).map (bgsEdgeSite5 d)

def bgsOpens (d : HMsgDecoded) : List Address :=
  let tree := bgsTree d
  let top := (List.finRange 4).flatMap fun k =>
    [topAt (3 - k.val + 1) (d.uIdx.val / 2 ^ k.val) tree, bgsTopSite d k]
  let rounds := (List.finRange 7).flatMap fun ri =>
    bgsOwnerOpens tree ri.val (roundOwner d ri) (d.leaves6 ri).val 6
      (fun j => unrankCw6 (d.cws6 ri) (Fin.ofNat 7 j))
  bgsReceiptSites d ++ topAt 0 0 tree :: (top ++ rounds ++
    bgsOwnerOpens tree 7 (d.leaves6 6).val d.leaf7.val 5 (fun j => unrankCw5 d.cw7 (Fin.ofNat 6 j)))

def layerOpens (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256) : List Address :=
  let lf := htLeafIdx d.treeIdx.val l
  let tree := htTreeAddr d.treeIdx.val l
  let chains := (List.finRange (htL l)).flatMap fun c =>
    let digit := extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
    (List.range' digit (htW l - digit)).map (fun step => chainAt l.val lf c.val step tree)
  let auth := (List.finRange (htH l)).filterMap (xmssAuthSite d l)
  let path := (List.range (htH l + 1)).map fun k => xmssAt l.val k (lf / 2 ^ k) tree
  chains ++ auth ++ path

def exposeSites : List Address → BlindCore.Record Address →
    OracleComp (BlindCore.Blind Address) (BlindCore.Record Address)
  | [], seen => pure seen
  | a :: as, seen => do
    let label ← SecBlindGame.disclose a
    exposeSites as (Function.update seen a (some label))

def installLabels (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) : BlindCore.Record Address :=
  fun a => if a ∈ sites then some (g a) else seen a

theorem installLabels_cons (g : BlindCore.Table Address) (a : Address)
    (sites : List Address) (seen : BlindCore.Record Address) :
    installLabels g sites (Function.update seen a (some (g a))) = installLabels g (a :: sites) seen := by
  funext b
  by_cases eq : b = a
  · subst b
    simp [installLabels, Function.update_self]
  · simp [installLabels, List.mem_cons, eq, Function.update_of_ne]

theorem exposeSites_fixed (g : BlindCore.Table Address) (residual : Hash)
    (sites : List Address) (seen : BlindCore.Record Address) (bad : Bool) :
    ((simulateQ (BlindCore.fixedMonitor g residual) (exposeSites sites seen)).run (seen, bad)) =
      pure (installLabels g sites seen, installLabels g sites seen, bad) := by
  induction sites generalizing seen with
  | nil =>
    have same : installLabels g [] seen = seen := by funext a; simp [installLabels]
    simp [exposeSites, same]
  | cons a sites ih =>
    simp only [exposeSites, SecBlindGame.disclose, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records]
    change (pure (g a, Function.update seen a (some (g a)), bad) >>= _) = _
    rw [pure_bind, ih, installLabels_cons]

theorem installLabels_paired (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) (paired : PairedExposed seen)
    (together : ∀ q f, decode q = some f → outputWidth q ≠ .wide →
      ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ sites ↔ b.1 ∈ sites) :
    PairedExposed (installLabels g sites seen) := by
  intro q f decoded narrow a ha b hb
  by_cases opened : a.1 ∈ sites
  · simp only [installLabels, if_pos opened, if_pos ((together q f decoded narrow a ha b hb).mp opened),
      reduceCtorEq]
  · have other := fun hm => opened ((together q f decoded narrow a ha b hb).mpr hm)
    simpa only [installLabels, if_neg opened, if_neg other] using paired q f decoded narrow a ha b hb

def readSignHash (q : Query) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (BitVec 256 × SecBlindGame.State Address) :=
  match s.cache q with
  | some y => pure (y, s)
  | none => SecBlindGame.readResidual q none s

def readWotsGrind (wire : Nat → Query) (l : Fin 4) :
    (fuel start : Nat) → SecBlindGame.State Address →
      OracleComp (BlindCore.Blind Address) (Option (Nat × BitVec 256) × SecBlindGame.State Address)
  | 0, _, s => pure (none, s)
  | fuel + 1, start, s => do
    let (answer, next) ← readSignHash (wire start) s
    if wotsAcceptAns l answer then
      pure (some (start, answer), next)
    else
      readWotsGrind wire l fuel (start + 1) next

open private readResidual_fixed coherent_store from ShrincsGolfCandidate.V3.SecBlindGame in
theorem readSignHash_fixed (g : BlindCore.Table Address) (r : Hash)
    (q : Query) (s : SecBlindGame.State Address) (bad : Bool)
    (unframed : decode q = none) (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, next.seen = s.seen ∧
      SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (readSignHash q s)).run (s.seen, bad)) =
        pure ((r q, next), next.seen, bad) := by
  cases cached : s.cache q with
  | none =>
    refine ⟨{s with cache := s.cache.cacheQuery q (r q)}, rfl, ?_, ?_⟩
    · apply coherent_store valid q
      intro f decoded
      rw [unframed] at decoded
      cases decoded
    · rw [readSignHash, cached, readResidual_fixed]
      simp only [Option.map_none, Option.getD_none, Bool.or_false]
  | some y =>
    refine ⟨s, rfl, valid, ?_⟩
    simp only [readSignHash, cached, simulateQ_pure, StateT.run_pure, valid.cache q y cached]

theorem readWotsGrind_fixed (g : BlindCore.Table Address) (r : Hash)
    (wire : Nat → Query) (l : Fin 4) (unframed : ∀ i, decode (wire i) = none)
    (fuel start : Nat) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, next.seen = s.seen ∧
      SecBlindGame.Coherent decode g r next ∧
      let found := findCtrAux (fun i => wotsAcceptAns l (r (wire i))) fuel start
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind wire l fuel start s)).run (s.seen, bad)) =
        pure ((found.map (fun c => (c, r (wire c))), next), next.seen, bad) := by
  induction fuel generalizing start s with
  | zero => exact ⟨s, rfl, valid, rfl⟩
  | succ fuel ih =>
    obtain ⟨next, same, validNext, effect⟩ := readSignHash_fixed g r (wire start) s bad (unframed start) valid
    by_cases accept : wotsAcceptAns l (r (wire start)) = true
    · refine ⟨next, same, validNext, ?_⟩
      simp only [readWotsGrind, simulateQ_bind, StateT.run_bind, effect, pure_bind, accept, if_true,
        simulateQ_pure, StateT.run_pure, findCtrAux, Option.map_some]
    · obtain ⟨finish, unchanged, validFinish, tail⟩ := ih (start + 1) next validNext
      refine ⟨finish, unchanged.trans same, validFinish, ?_⟩
      simpa only [readWotsGrind, simulateQ_bind, StateT.run_bind, effect, pure_bind, accept,
        Bool.false_eq_true, if_false, findCtrAux] using tail

def recordTable (seen : BlindCore.Record Address) : BlindCore.Table Address :=
  fun a => (seen a).getD 0

theorem recordTable_installed (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) {a : Address} (mem : a ∈ sites) :
    recordTable (installLabels g sites seen) a = g a := by
  simp only [recordTable, installLabels, if_pos mem, Option.getD_some]

theorem makeReceipt_installed (g : BlindCore.Table Address) (d : HMsgDecoded)
    (randomizer : Node) (ctr : Nat)
    (s0 : HtLayerSig 0) (s1 : HtLayerSig 1) (s2 : HtLayerSig 2) (s3 : HtLayerSig 3)
    (seen : BlindCore.Record Address) :
    makeReceipt (recordTable (installLabels g (bgsOpens d) seen)) d randomizer ctr s0 s1 s2 s3 =
      makeReceipt g d randomizer ctr s0 s1 s2 s3 := by
  have read (a : Address) (mem : a ∈ bgsReceiptSites d) :
      recordTable (installLabels g (bgsOpens d) seen) a = g a :=
    recordTable_installed g _ seen (List.mem_append_left _ mem)
  have top (k : Fin 4) : bgsTopSite d k ∈ bgsReceiptSites d :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
  have round (ri : Fin 7) {a : Address} (mem : a ∈ bgsGuardSite6 d ri ::
      (List.finRange 6).map (bgsEdgeSite6 d ri)) : a ∈ bgsReceiptSites d :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨ri, List.mem_finRange ri, mem⟩))
  have guard : bgsGuardSite5 d ∈ bgsReceiptSites d :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have edge (k : Fin 5) : bgsEdgeSite5 d k ∈ bgsReceiptSites d :=
    List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
  have hu : bgsTopNodeAt (recordTable (installLabels g (bgsOpens d) seen)) d = bgsTopNodeAt g d := by
    funext k
    by_cases hk : k.val = 0
    · simp only [bgsTopNodeAt, if_pos hk, rootNodeAt, read _ (top k)]
    · simp only [bgsTopNodeAt, if_neg hk, nodeAt, read _ (top k)]
  have h6 :
      (fun ri => (⟨loNode129 ((recordTable (installLabels g (bgsOpens d) seen)) (bgsGuardSite6 d ri)),
        fun k => loNode129 ((recordTable (installLabels g (bgsOpens d) seen)) (bgsEdgeSite6 d ri k))⟩ : BgsRound6Sig)) =
      (fun ri => ⟨loNode129 (g (bgsGuardSite6 d ri)),
        fun k => loNode129 (g (bgsEdgeSite6 d ri k))⟩) := by
    funext ri
    congr 1
    · rw [read _ (round ri (List.mem_cons_self ..))]
    · funext k
      rw [read _ (round ri (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))]
  have h7 :
      (⟨loNode129 ((recordTable (installLabels g (bgsOpens d) seen)) (bgsGuardSite5 d)),
        fun k => loNode129 ((recordTable (installLabels g (bgsOpens d) seen)) (bgsEdgeSite5 d k))⟩ : BgsRound5Sig) =
      ⟨loNode129 (g (bgsGuardSite5 d)),
        fun k => loNode129 (g (bgsEdgeSite5 d k))⟩ := by
    congr 1
    · rw [read _ guard]
    · funext k
      rw [read _ (edge k)]
  dsimp only [makeReceipt]
  rw [hu, h6, h7]

theorem layerOpens_wots (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) : wotsSignSite d l ans c ∈ layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  rw [List.mem_range']
  have fits := extractDigit_le_w_sub_one l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
  have width : 0 < htW l := by fin_cases l <;> decide
  exact ⟨0, by omega, by simp⟩

theorem layerOpens_auth (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (k : Fin (htH l)) {a : Address} (auth : xmssAuthSite d l k = some a) : a ∈ layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_filterMap.mpr ⟨k, List.mem_finRange k, auth⟩

theorem layerReceipt_installed (g : BlindCore.Table Address) (d : HMsgDecoded)
    (l : Fin 4) (ctr : Nat) (ans : BitVec 256) (seen : BlindCore.Record Address) :
    layerReceipt (recordTable (installLabels g (layerOpens d l ans) seen)) d l ctr ans =
      layerReceipt g d l ctr ans := by
  unfold layerReceipt
  congr 1
  · funext c
    rw [recordTable_installed _ _ _ (layerOpens_wots d l ans c)]
  · funext k
    cases auth : xmssAuthSite d l k with
    | none => rfl
    | some a =>
      have mem : a ∈ layerOpens d l ans := layerOpens_auth d l ans k auth
      simp only [Option.map_some, Option.getD_some, nodeAt, recordTable_installed _ _ _ mem]

def openLayer (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (Option (HtLayerSig l) × Nat × SecBlindGame.State Address) := do
  let input := htInputSite d l
  let label ← SecBlindGame.disclose input
  let circuit := {s with seen := Function.update s.seen input (some label)}
  let wire := wotsWire (recordTable circuit.seen) d l
  let (found, next) ← readWotsGrind wire l (htGm l + 1) 0 circuit
  match found with
  | none => pure (none, htGm l + 1, next)
  | some (c, y) =>
    let seen ← exposeSites (layerOpens d l y) next.seen
    pure (some (layerReceipt (recordTable seen) d l c y), c + 1, {next with seen := seen})

theorem installLabels_coherent (g : BlindCore.Table Address) (r : Hash)
    (s : SecBlindGame.State Address) (valid : SecBlindGame.Coherent decode g r s)
    (sites : List Address) :
    SecBlindGame.Coherent decode g r {s with seen := installLabels g sites s.seen} := by
  refine ⟨?_, valid.cache, valid.separated⟩
  intro a x eq
  change installLabels g sites s.seen a = some x at eq
  by_cases mem : a ∈ sites
  · exact (Option.some.inj (by simpa only [installLabels, if_pos mem] using eq)).symm
  · exact valid.seen a x (by simpa only [installLabels, if_neg mem] using eq)

open private coherent_reveal from ShrincsGolfCandidate.V3.SecBlindGame in
theorem openLayer_fixed (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l s)).run (s.seen, bad)) =
      pure ((signLayerReceipt g r d l, grindCalls (htGm l + 1) (wotsStop g r d l), next),
        next.seen, bad) := by
  let input := htInputSite d l
  let circuit : SecBlindGame.State Address := {s with seen := Function.update s.seen input (some (g input))}
  have view : wotsWire (recordTable circuit.seen) d l = wotsWire g d l := by
    funext c
    simp only [wotsWire, nodeAt, input, recordTable, circuit, Function.update_self, Option.getD_some]
  have noFrame (c : Nat) : decode (wotsWire g d l c) = none :=
    decode_kind_nine (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  obtain ⟨next, same, validNext, grind⟩ := readWotsGrind_fixed g r (wotsWire g d l) l noFrame
    (htGm l + 1) 0 circuit bad (coherent_reveal valid input)
  have step :
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind (wotsWire g d l) l (htGm l + 1) 0 circuit)).run
        (circuit.seen, bad)) =
        pure (((wotsStop g r d l).map (fun c => (c, r (wotsWire g d l c))), next), next.seen, bad) := grind
  simp only [openLayer, simulateQ_bind, StateT.run_bind]
  have reveal :
      ((simulateQ (BlindCore.fixedMonitor g r) (SecBlindGame.disclose input)).run (s.seen, bad)) =
        pure (g input, circuit.seen, bad) := rfl
  change ∃ _, _ ∧ (((simulateQ (BlindCore.fixedMonitor g r) (SecBlindGame.disclose input)).run
    (s.seen, bad)) >>= _) = _
  rw [reveal, pure_bind]
  change ∃ _, _ ∧ (((simulateQ (BlindCore.fixedMonitor g r)
    (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l (htGm l + 1) 0 circuit)).run
      (circuit.seen, bad)) >>= _) = _
  rw [view, step, pure_bind]
  have receipt : signLayerReceipt g r d l = (wotsStop g r d l).map
      (fun c => layerReceipt g d l c (r (wotsWire g d l c))) := by
    unfold signLayerReceipt wotsStop
    cases findWotsCtrF r l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l)
      (nodeAt g (htInputSite d l)) <;> rfl
  rw [receipt]
  cases found : wotsStop g r d l with
  | none => exact ⟨next, validNext, rfl⟩
  | some c =>
    let ans := r (wotsWire g d l c)
    let sites := layerOpens d l ans
    refine ⟨{next with seen := installLabels g sites next.seen},
      installLabels_coherent g r next validNext sites, ?_⟩
    simp only [Option.map_some, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
      simulateQ_pure, StateT.run_pure, layerReceipt_installed, grindCalls, Option.getD_some,
      Nat.succ_eq_add_one, sites, ans]

def openSign (r : Row) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (Option (Bytes 2935) × Nat × SecBlindGame.State Address) := do
  match SecAdvance.stop r with
  | none => pure (none, 1 + (BGS_GM + 1), s)
  | some ctr =>
    let d := decodeHMsg (r.2 (Fin.ofNat _ ctr))
    let charge := 1 + (ctr + 1) + 759551
    let (first, count, s') ← openLayer d 0 s
    let charge := charge + count
    let some l0 := first | pure (none, charge, s')
    let (second, count, s') ← openLayer d 1 s'
    let charge := charge + 592383 + count
    let some l1 := second | pure (none, charge, s')
    let (third, count, s') ← openLayer d 2 s'
    let charge := charge + 970751 + count
    let some l2 := third | pure (none, charge, s')
    let (fourth, count, s') ← openLayer d 3 s'
    let charge := charge + 676863 + count
    let some l3 := fourth | pure (none, charge, s')
    let seen ← exposeSites (bgsOpens d) s'.seen
    let sig := makeReceipt (recordTable seen) d (loNode r.1) ctr l0 l1 l2 l3
    pure (some (encodeSig sig), charge + 389375, {s' with seen := seen})

abbrev BlindGameSpec := SecAdvance.TapeSpec + BlindCore.Blind Address

def liftBlind {α : Type} (p : OracleComp (BlindCore.Blind Address) α) :
    OracleComp BlindGameSpec α :=
  simulateQ (fun q => (liftM (BlindGameSpec.query (.inr q)) : OracleComp BlindGameSpec _)) p

structure BlindGameState where
  circuit : SecBlindGame.State Address
  remaining : Nat
  log : GameLog
  trace : List Query

noncomputable def blindStep :
    (q : GameSpec.Domain) → BlindGameState →
      OracleComp BlindGameSpec (Option (GameSpec.Range q) × BlindGameState)
  | .inl (.inl n), s => do
    let response ← BlindGameSpec.query (.inl (.inl (.inl n)))
    pure (some response, s)
  | .inl (.inr q), s => do
    if s.remaining = 0 then return (none, s)
    let next := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    if tagOf q = 3 then
      let response ← BlindGameSpec.query (.inl (.inl (.inr q)))
      pure (some response, next)
    else
      let (response, circuit) ← liftBlind (SecBlindGame.request decode q s.circuit)
      pure (some response, {next with circuit := circuit})
  | .inr m, s => do
    if LIFETIME ≤ s.log.length then return (none, s)
    let row ← BlindGameSpec.query (.inl (.inr m))
    let (reply, cost, circuit) ← liftBlind (openSign row s.circuit)
    if cost > s.remaining then return (none, {s with circuit := circuit})
    let next : BlindGameState := {s with
      circuit := circuit
      remaining := s.remaining - cost
      log := ⟨m, reply⟩ :: s.log }
    pure (some reply, next)

noncomputable def blindRun {α : Type}
    (p : OracleComp GameSpec α) :
    BlindGameState → OracleComp BlindGameSpec (Option α × BlindGameState) :=
  OracleComp.construct (fun x s => pure (some x, s)) (fun q _ tails s => do
    let (answer, next) ← blindStep q s
    match answer with
    | none => pure (none, next)
    | some x => tails x next) p

noncomputable def blindGame (a : V3Adversary)
    (Q : Nat) : OracleComp BlindGameSpec (Option GameOutput × BlindGameState) := do
  let g ← liftBlind (SecBlindGame.disclose keygenRoot)
  let circuit : SecBlindGame.State Address :=
    ⟨Function.update (fun _ => none) keygenRoot (some g), ∅⟩
  blindRun (queryGame a (g.extractLsb' 0 128)) ⟨circuit, Q - KEYGEN_CALLS, [], []⟩

theorem blindStep_budget (q : GameSpec.Domain)
    (s : BlindGameState) (out : Option (GameSpec.Range q) × BlindGameState)
    (run : out ∈ support (blindStep q s)) :
    out.2.trace.length + out.2.remaining ≤ s.trace.length + s.remaining := by
  rcases q with (⟨coin | hash⟩ | msg)
  · simp only [blindStep, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run
    exact le_rfl
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, mem_support_pure_iff] at run
      subst out
      exact le_rfl
    · by_cases tag : tagOf hash = 3
      · simp only [blindStep, room, if_false, tag, if_true,
          mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        simp only [List.length_cons]
        omega
      · simp only [blindStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨⟨_, _⟩, _, rfl⟩ := run
        simp only [List.length_cons]
        omega
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, mem_support_pure_iff] at run
      subst out
      exact le_rfl
    · simp only [blindStep, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨_, _, ⟨reply, cost, circuit⟩, _, tail⟩ := run
      by_cases expensive : cost > s.remaining
      · simp only [expensive, if_true, mem_support_pure_iff] at tail
        subst out
        exact le_rfl
      · simp only [expensive, if_false, mem_support_pure_iff] at tail
        subst out
        exact Nat.add_le_add_left (Nat.sub_le _ _) _

theorem blindRun_budget {α : Type}
    (p : OracleComp GameSpec α) (s : BlindGameState)
    (out : Option α × BlindGameState) (run : out ∈ support (blindRun p s)) :
    out.2.trace.length + out.2.remaining ≤ s.trace.length + s.remaining := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [blindRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact le_rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, tail⟩ := run
    have budget := blindStep_budget q s (answer, next) step
    cases answer with
    | none =>
      simp only [mem_support_pure_iff] at tail
      subst out
      exact budget
    | some x => exact (ih x next tail).trans budget

theorem blindGame_budget (a : V3Adversary) (Q : Nat)
    (out : Option GameOutput × BlindGameState) (run : out ∈ support (blindGame a Q)) :
    out.2.trace.length ≤ Q - KEYGEN_CALLS := by
  simp only [blindGame, mem_support_bind_iff] at run
  obtain ⟨g, _, rest⟩ := run
  let circuit : SecBlindGame.State Address :=
    ⟨Function.update (fun _ => none) keygenRoot (some g), ∅⟩
  let start : BlindGameState := ⟨circuit, Q - KEYGEN_CALLS, [], []⟩
  have charged : out.2.trace.length + out.2.remaining ≤ 0 + (Q - KEYGEN_CALLS) :=
    blindRun_budget (queryGame a (g.extractLsb' 0 128)) start out rest
  exact Nat.le_trans (Nat.le_add_right _ _) (by simpa only [Nat.zero_add] using charged)

abbrev BindingState := BlindCore.Record Address × Bool

noncomputable def tapeBlindHandler (g : BlindCore.Table Address) :
    QueryImpl BlindGameSpec (StateT BindingState (OracleComp SecAdvance.TapeSpec))
  | .inl q => fun state => do
    let response ← SecAdvance.TapeSpec.query q
    pure (response, state)
  | .inr q => fun state =>
    liftM ((BlindCore.monitor g q).run state)

noncomputable def tapeBlindRun {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp BlindGameSpec α) (state : BindingState) :
    OracleComp SecAdvance.TapeSpec (α × BindingState) :=
  (simulateQ (tapeBlindHandler g) p).run state

theorem tapeBlindRun_support {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp BlindGameSpec α) (state : BindingState) (out : α × BindingState)
    (run : out ∈ support (tapeBlindRun g p state)) : out.1 ∈ support p := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a =>
    simp only [tapeBlindRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    exact congrArg Prod.fst run
  | query_bind q k ih =>
    rw [tapeBlindRun, run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨step, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨step.1, by simp, ih step.1 step.2 tail⟩

noncomputable def tapeBlindGame (g : BlindCore.Table Address)
    (a : V3Adversary) (Q : Nat) :
    OracleComp SecAdvance.TapeSpec ((Option GameOutput × BlindGameState) × BindingState) :=
  tapeBlindRun g (blindGame a Q) (fun _ => none, false)

theorem tapeBlindGame_budget (g : BlindCore.Table Address)
    (a : V3Adversary) (Q : Nat) (out : (Option GameOutput × BlindGameState) × BindingState)
    (run : out ∈ support (tapeBlindGame g a Q)) :
    out.1.2.trace.length ≤ Q - KEYGEN_CALLS :=
  blindGame_budget a Q out.1 (tapeBlindRun_support g _ _ out run)

structure TapeObservation (α : Type) where
  coverage : SecCoverage.Observed α
  advanced : Bool

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
noncomputable def tapeObserve {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) :
    SecCoverage.TapeState → ProbComp (TapeObservation α) := by
  classical
  exact OracleComp.construct (fun x state => pure ⟨⟨x, state, [], false⟩, false⟩)
    (fun q _ tails state => do
      let (x, next) ← SecCoverage.step q state
      (fun z => ⟨SecCoverage.record history state q x z.coverage,
        decide (AdvanceMark state.1 q x) || z.advanced⟩) <$> tails x next) p

theorem tapeObserve_coverage {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : SecCoverage.TapeState) :
    TapeObservation.coverage <$> tapeObserve history p s = SecCoverage.observe history p s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp only [tapeObserve, SecCoverage.observe, construct_pure, map_pure]
  | query_bind q k ih =>
    simp only [tapeObserve, SecCoverage.observe, construct_query_bind, map_bind, Functor.map_map]
    apply bind_congr
    intro x
    have same := congrArg (fun p => SecCoverage.record history s q x.1 <$> p) (ih x.1 x.2)
    simpa only [Functor.map_map, Function.comp_def, tapeObserve, SecCoverage.observe] using same

theorem tapeObserve_budgeted_coverage {α : Type} (n Q : Nat) (lifetime : n ≤ LIFETIME)
    (program : List Row → OracleComp SecAdvance.TapeSpec α)
    (bounded : ∀ t z, z ∈ support (tapeObserve (signingHistory t) (program t)
      (SecAdvance.initial, t)) → z.coverage.calls.length ≤ Q) :
    Pr[fun z => z.coverage.hit = true | SecAdvance.sample n >>= fun t =>
      tapeObserve (signingHistory t) (program t) (SecAdvance.initial, t)] ≤
      (Q : ENNReal) * BlindCore.coverageRisk := by
  have law (t : List Row) :
      Pr[fun z => z.coverage.hit = true |
        tapeObserve (signingHistory t) (program t) (SecAdvance.initial, t)] =
      Pr[fun z => z.hit = true | SecCoverage.observe (signingHistory t) (program t)
        (SecAdvance.initial, t)] := by
    rw [← tapeObserve_coverage, probEvent_map]
    rfl
  simp only [probEvent_bind_eq_expectedValue, law]
  simpa only [probEvent_bind_eq_expectedValue] using adaptiveTapeCoverage n Q lifetime program
    (fun t z run => by
      rw [← tapeObserve_coverage, support_map] at run
      obtain ⟨out, ran, rfl⟩ := run
      exact bounded t out ran)

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
noncomputable def advanceTrack
    (q : SecAdvance.TapeSpec.Domain) (x : SecAdvance.TapeSpec.Range q) (s : SecAdvance.State)
    (ghost : List Query × Bool) : List Query × Bool := by
  classical
  exact (ghost.1 ++ SecCoverage.probes q, ghost.2 || decide (AdvanceMark s q x))

def advanceView {α : Type} (ghost : List Query × Bool) (out : TapeObservation α) :
    α × SecAdvance.State × (List Query × Bool) :=
  (out.coverage.value, out.coverage.state.1, ghost.1 ++ out.coverage.calls, ghost.2 || out.advanced)

noncomputable def trackAdvance {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (s : SecCoverage.TapeState) (ghost : List Query × Bool) :
    ProbComp (α × SecAdvance.State × (List Query × Bool)) :=
  (fun z : α × (SecAdvance.State × (List Query × Bool) × List Row) => (z.1, z.2.1, z.2.2.1)) <$>
    (simulateQ (SecAdvance.trackedHandler advanceTrack) p).run (s.1, ghost, s.2)

theorem trackAdvance_step (q : SecAdvance.TapeSpec.Domain)
    (s : SecCoverage.TapeState) (ghost : List Query × Bool) :
    (SecAdvance.trackedHandler advanceTrack q).run (s.1, ghost, s.2) =
      (fun z : SecAdvance.TapeSpec.Range q × SecCoverage.TapeState =>
        (z.1, z.2.1, advanceTrack q z.1 s.1 ghost, z.2.2)) <$> SecCoverage.step q s := by
  cases q <;> rfl

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
theorem tapeObserve_advance {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : SecCoverage.TapeState) (ghost : List Query × Bool) :
    advanceView ghost <$> tapeObserve history p s = trackAdvance p s ghost := by
  classical
  induction p using OracleComp.inductionOn generalizing s ghost with
  | pure x =>
    simp only [tapeObserve, construct_pure, trackAdvance, simulateQ_pure, StateT.run_pure, map_pure,
      advanceView, List.append_nil, Bool.or_false]
  | query_bind q k ih =>
    simp only [tapeObserve, construct_query_bind, trackAdvance, run_simulateQ_query_bind,
      trackAdvance_step, bind_map_left, map_bind, Functor.map_map]
    apply bind_congr
    intro x
    refine Eq.trans ?_ (ih x.1 x.2 (advanceTrack q x.1 s.1 ghost))
    congr 1
    funext z
    simp only [advanceView, advanceTrack, SecCoverage.record, List.append_assoc,
      Bool.or_assoc]

theorem tapeObserve_advance_presample {α : Type} (program : OracleComp SecAdvance.TapeSpec α)
    (state : SecAdvance.State) (history : List Row → List HMsgDecoded) (n : Nat) :
    𝒮[SecAdvance.sample n >>= fun t =>
      advanceView ([], false) <$> tapeObserve (history t) program (state, t)] =
        𝒮[trackAdvance program (state, []) ([], false)] := by
  simp only [tapeObserve_advance]
  exact SecAdvance.tracked_presample advanceTrack program state ([], false) n

theorem trackAdvance_step_empty (q : SecAdvance.TapeSpec.Domain)
    (s : SecAdvance.State) (ghost : List Query × Bool) :
    (SecAdvance.trackedHandler advanceTrack q).run (s, ghost, []) =
      (fun z : SecAdvance.TapeSpec.Range q × SecAdvance.State =>
        (z.1, z.2, advanceTrack q z.1 s ghost, [])) <$> (SecAdvance.programmed q).run s := by
  cases q with
  | inl w =>
    simp only [SecAdvance.trackedHandler, SecAdvance.programmed, StateT.run, Functor.map_map]
    rfl
  | inr m =>
    cases assigned : s.signed m <;>
      simp only [SecAdvance.trackedHandler, SecAdvance.programmed, StateT.run, SecAdvance.signFrom,
        assigned, Functor.map_map, map_pure]

open private AdvanceMark advanceObserved_query probes from ShrincsGolfCandidate.V3.SecAdvance in
theorem trackAdvance_empty {α : Type} (p : OracleComp SecAdvance.TapeSpec α)
    (s : SecAdvance.State) (ghost : List Query × Bool) :
    trackAdvance p (s, []) ghost =
      (fun z : SecAdvance.AdvanceObserved α => (z.output, z.state, ghost.1 ++ z.calls, ghost.2 || z.hit)) <$>
        SecAdvance.advanceObserved p s := by
  classical
  induction p using OracleComp.inductionOn generalizing s ghost with
  | pure x =>
    simp only [trackAdvance, SecAdvance.advanceObserved, construct_pure, simulateQ_pure, StateT.run_pure,
      map_pure, List.append_nil, Bool.or_false]
  | query_bind q k ih =>
    simp only [trackAdvance, run_simulateQ_query_bind, trackAdvance_step_empty, advanceObserved_query,
      bind_map_left, map_bind, Functor.map_map]
    apply bind_congr
    intro x
    refine (ih x.1 x.2 (advanceTrack q x.1 s ghost)).trans ?_
    congr 1
    funext z
    have same : SecCoverage.probes q = probes q := by rcases q with (⟨_ | _⟩ | _) <;> rfl
    simp only [advanceTrack, same, List.append_assoc, Bool.or_assoc]

open private same_mean expectedValue_map from ShrincsGolfCandidate.V3.BlindCore in
theorem tapeObserve_advance_bound {α : Type} (program : OracleComp SecAdvance.TapeSpec α)
    (history : List Row → List HMsgDecoded) (n : Nat) :
    let p := SecAdvance.sample n >>= fun t => tapeObserve (history t) program (SecAdvance.initial, t)
    Pr[fun z => z.advanced = true | p] ≤
      expectedValue p (fun z => (z.coverage.calls.map SecAdvance.advanceRate).sum) := by
  intro p
  let project : SecAdvance.AdvanceObserved α → α × SecAdvance.State × (List Query × Bool) :=
    fun z => (z.output, z.state, z.calls, z.hit)
  let observed := SecAdvance.advanceObserved program SecAdvance.initial
  have law : 𝒮[advanceView ([], false) <$> p] = 𝒮[project <$> observed] := by
    rw [show p = (SecAdvance.sample n >>= fun t =>
      tapeObserve (history t) program (SecAdvance.initial, t)) from rfl, map_bind,
      tapeObserve_advance_presample, trackAdvance_empty]
    simp only [project, observed, List.nil_append, Bool.false_or]
  have marks :
      Pr[fun z => z.advanced = true | p] = Pr[fun z => z.hit = true | observed] := by
    have same := congrArg (fun m => Pr[fun z : α × SecAdvance.State × (List Query × Bool) =>
      z.2.2.2 = true | m]) law
    rw [probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map] at same
    exact same
  rw [marks]
  refine (SecAdvance.advance_monitor_bound program).trans_eq ?_
  have fees := same_mean law
    (fun z : α × SecAdvance.State × (List Query × Bool) => (z.2.2.1.map SecAdvance.advanceRate).sum)
  simpa only [expectedValue_map, advanceView, List.nil_append, project] using fees.symm

theorem ClearAtWidth.append {h : Hash} {xs ys : List (Query × Query)}
    (clear : ClearAtWidth h (xs ++ ys)) : ClearAtWidth h xs ∧ ClearAtWidth h ys :=
  ⟨clear.mono (fun _ hp => List.mem_append_left _ hp),
    clear.mono (fun _ hp => List.mem_append_right _ hp)⟩

def BgsMergeEq (ri d p : Nat) (x y : Node129) : Prop :=
  if ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0 then node129RootTo128 x = node129RootTo128 y else x = y

theorem BgsMergeEq.of_eq (ri d p : Nat) {x y : Node129} (eq : x = y) :
    BgsMergeEq ri d p x y := by
  subst y
  unfold BgsMergeEq
  split <;> rfl

theorem BgsMergeEq.toExtraction {ri d p : Nat} {x y : Node129}
    (h : BgsMergeEq ri d p x y) : Extraction.BgsMergeEq ri d p x y := h

open private header_nat from ShrincsGolfCandidate.V3.SecBlindGame in
theorem bgsMerge_width (ri ow d p : Nat) (tree : BitVec 64) (x y : Node129) :
    outputWidth (reqBgsMerge ri ow d p tree x y) =
      if ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0 then .root else .wide := by
  have hr : ri % 16 < 16 := Nat.mod_lt _ (by decide)
  have ho : ow % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp : p % 64 < 64 := Nat.mod_lt _ (by decide)
  have header : (w0BgsMerge ri ow d p).toNat =
      16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64) :=
    header_nat _ (by omega)
  rw [outputWidth, kindOf_reqBgsMerge, reqBgsMerge, word0Of_qBlock1, header]
  have roundField :
      (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) / 2 ^ 8 % 16 =
        ri % 16 := by omega
  have depthField :
      (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) / 2 ^ 18 % 8 =
        d % 8 := by omega
  have parentField :
      (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) / 2 ^ 21 % 64 =
        p % 64 := by omega
  rw [roundField, depthField, parentField]
  simp only [show ([1, 2, 3, 6].contains 4) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show ((4 : Nat) == 4) = true by decide]
  by_cases hroot : ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0
  · rw [if_pos (decide_eq_true hroot), if_pos hroot]
  · rw [if_neg (by simpa using hroot), if_neg hroot]

open private pairs129_eq from ShrincsGolfCandidate.V3.Extraction in
theorem bgsMerge_collision (h : Hash) (ri ow d p i : Nat) (tree : BitVec 64)
    (a b u v : Node129) (checks : List (Query × Query))
    (clear : ClearAtWidth h ((mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b),
      mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v)) :: checks))
    (eq : BgsMergeEq ri d p
      (loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b))))
      (loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v))))) :
    a = u ∧ b = v := by
  apply ordered_injective i
  apply pairs129_eq (hdr := w0BgsMerge ri ow d p) (tree := tree)
  apply clear _ (List.mem_cons_self ..)
  by_cases root : ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0
  · exact match_outputWidth_root
      (show outputWidth (reqBgsMerge ri ow d p tree (ordered i a b).1 (ordered i a b).2) = .root by
        rw [bgsMerge_width, if_pos root])
      (by rw [BgsMergeEq, if_pos root] at eq; exact eq)
  · exact match_outputWidth_wide
      (show outputWidth (reqBgsMerge ri ow d p tree (ordered i a b).1 (ordered i a b).2) = .wide by
        rw [bgsMerge_width, if_neg root])
      (by rw [BgsMergeEq, if_neg root] at eq; exact eq)

theorem edge_wide (ri ow d idx : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) :
    outputWidth (chainRequest (w0BgsEdge ri ow d idx) tree j x) = .wide := by
  change outputWidth (reqBgsEdge ri ow d idx j tree x) = .wide
  simp [outputWidth, kindOf_reqBgsEdge]

theorem guard_wide (ri ow lf : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) :
    outputWidth (chainRequest (w0BgsGuard ri ow lf) tree j x) = .wide := by
  change outputWidth (reqBgsGuard ri ow lf j tree x) = .wide
  simp [outputWidth, kindOf_reqBgsGuard]

theorem bgs_level_extract6_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (leaf : Node129) (k : Fin 6)
    (clear : ClearAtWidth h (bgsLevelChecks6 h sk tree ri ow lf cw sg
      (bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf k.val) k))
    (eq : BgsMergeEq ri.val (6 - (k.val + 1)) (lf / 2 ^ (k.val + 1))
      (bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf (k.val + 1))
      (bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)))) :
    bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf k.val =
      bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - k.val) (lf / 2 ^ k.val) ∧
    sg.edges k = (bgsSignRound6F h sk tree ri ow lf cw).edges k :=
  Extraction.bgs_level_extract6 h sk tree ri ow lf cw sg leaf k clear.toClear eq.toExtraction

theorem bgs_level_extract5_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (leaf : Node129) (k : Fin 5)
    (clear : ClearAtWidth h (bgsLevelChecks5 h sk tree ow lf cw sg
      (bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf k.val) k))
    (eq : BgsMergeEq 7 (5 - (k.val + 1)) (lf / 2 ^ (k.val + 1))
      (bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf (k.val + 1))
      (bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)))) :
    bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf k.val =
      bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - k.val) (lf / 2 ^ k.val) ∧
    sg.edges k = (bgsSignRound5F h sk tree ow lf cw).edges k :=
  Extraction.bgs_level_extract5 h sk tree ow lf cw sg leaf k clear.toClear eq.toExtraction

theorem bgs_round_extract6_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (child : Node129) (hf : lf < 64)
    (clear : ClearAtWidth h (bgsRoundChecks6 h sk tree ri ow lf cw sg child))
    (eq : BgsMergeEq ri.val 0 0 (bgsVerifyRound6F h tree ri ow lf cw sg child) (bgsRoundRootF h sk tree ri.val ow)) :
    sg = bgsSignRound6F h sk tree ri ow lf cw ∧ child = bgsNextRootsF h sk tree ri.val lf :=
  Extraction.bgs_round_extract6 h sk tree ri ow lf cw sg child hf clear.toClear eq.toExtraction

theorem bgs_round_extract5_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (child : Node129) (hf : lf < 32)
    (clear : ClearAtWidth h (bgsRoundChecks5 h sk tree ow lf cw sg child))
    (eq : BgsMergeEq 7 0 0 (bgsVerifyRound5F h tree ow lf cw sg child) (bgsRoundRootF h sk tree 7 ow)) :
    sg = bgsSignRound5F h sk tree ow lf cw ∧ child = bgsNextRootsF h sk tree 7 lf :=
  Extraction.bgs_round_extract5 h sk tree ow lf cw sg child hf clear.toClear eq.toExtraction

theorem topChecks_narrow (h : Hash) (sk : Node) (tree : BitVec 64) (idx : Nat)
    (uPath : Fin 4 → Node) (r0 : Node) :
    ∀ p ∈ topChecks h sk tree idx uPath r0, outputWidth p.1 = .narrow := by
  intro p hp
  unfold topChecks pathChecks at hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  change outputWidth (reqBgsTopMerge _ _ _ _ _) = .narrow
  simp [outputWidth, kindOf_reqBgsTopMerge]

theorem bgs_extract_atWidth (h : Hash) (sk : Node) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig)
    (clear : ClearAtWidth h (bgsChecks h sk d uPath bgs6 bgs7))
    (eq : bgsVerifyF h d uPath bgs6 bgs7 = bgsRootF h sk (bgsTree d)) :
    uPath = bgsSignUPathF h sk (bgsTree d) d.uIdx.val ∧
      bgs6 = honestRound6 h sk d ∧ bgs7 = honestRound5 h sk d :=
  Extraction.bgs_extract h sk d uPath bgs6 bgs7 clear.toClear eq

theorem ht_layer_extract_atWidth (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : Node) (within : t < HT_TOTAL_TREES)
    (ok : v3VerifyHtLayerF h t l s claim = some (xmssRootF h sk l (htTreeAddr t l)))
    (clear : ClearAtWidth h (htLayerChecks h sk t l s claim))
    (exposed : WotsExposed h t l s claim canonical)
    (binding : WotsDigestBinding h t l s claim canonical) :
    claim = canonical ∧
      v3SignHtLayerF h sk t l canonical = some (s, xmssRootF h sk l (htTreeAddr t l)) :=
  Extraction.ht_layer_extract h sk t l s claim canonical within ok clear.toClear exposed binding

structure LayerAuditAtWidth (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : Node) : Prop where
  clear : ClearAtWidth h (htLayerChecks h sk d.treeIdx.val l s claim)
  exposed : WotsExposed h d.treeIdx.val l s claim (htInput h sk d l)
  binding : WotsDigestBinding h d.treeIdx.val l s claim (htInput h sk d l)

structure VerificationAuditAtWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig) : Prop where
  bgs : ClearAtWidth h (bgsChecks h (skSeedOf sk) (decipher h msg s) s.uPath s.bgs6 s.bgs7)
  layers : let d := decipher h msg s
    ∀ a b c, VerifyPath h sk d s a b c →
      LayerAuditAtWidth h (skSeedOf sk) d 0 (s.ht 0) (bgsVerifyF h d s.uPath s.bgs6 s.bgs7) ∧
      LayerAuditAtWidth h (skSeedOf sk) d 1 (s.ht 1) a ∧
      LayerAuditAtWidth h (skSeedOf sk) d 2 (s.ht 2) b ∧
      LayerAuditAtWidth h (skSeedOf sk) d 3 (s.ht 3) c

theorem VerificationAuditAtWidth.toExtraction {h : Hash} {sk : SecretKey} {msg : Message} {s : Sig}
    (audit : VerificationAuditAtWidth h sk msg s) : Extraction.VerificationAudit h sk msg s where
  bgs := audit.bgs.toClear
  layers a b c path :=
    let hlayers := audit.layers a b c path
    ⟨⟨hlayers.1.clear.toClear, hlayers.1.exposed, hlayers.1.binding⟩,
     ⟨hlayers.2.1.clear.toClear, hlayers.2.1.exposed, hlayers.2.1.binding⟩,
     ⟨hlayers.2.2.1.clear.toClear, hlayers.2.2.1.exposed, hlayers.2.2.1.binding⟩,
     ⟨hlayers.2.2.2.clear.toClear, hlayers.2.2.2.exposed, hlayers.2.2.2.binding⟩⟩

theorem accepted_fields_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (audit : VerificationAuditAtWidth h sk msg s) :
    let d := decipher h msg s
    s.uPath = bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uIdx.val ∧
    s.bgs6 = honestRound6 h (skSeedOf sk) d ∧
    s.bgs7 = honestRound5 h (skSeedOf sk) d ∧
    ∀ l, v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l (htInput h (skSeedOf sk) d l) =
      some (s.ht l, htRoot h (skSeedOf sk) d l) :=
  Extraction.accepted_fields h sk msg s accept audit.toExtraction

theorem signing_of_extracted_fields_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (audit : VerificationAuditAtWidth h sk msg s)
    (rand : s.rand = loNode (h (reqPrfMsg (skPrfOf sk) msg)))
    (counter : findFtsCtrF h s.rand msg = some (ftsCtr h msg s)) :
    v3SignStructF h sk msg = some s :=
  Extraction.signing_of_extracted_fields h sk msg s accept audit.toExtraction rand counter

theorem fresh_hmsg_unprogrammed_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (wire : Bytes 2935)
    (log : SigningLog Images.submission.sizes)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) (decodeSig wire) = true)
    (audit : VerificationAuditAtWidth h sk msg (decodeSig wire))
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructF h sk e.1).map encodeSig) :
    ¬ ∃ e ∈ log, ∃ ctr,
      let r := loNode (h (reqPrfMsg (skPrfOf sk) e.1))
      PrefixContains h r e.1 ctr ∧
        reqHMsg ctr r e.1 = reqHMsg (ftsCtr h msg (decodeSig wire)) (decodeSig wire).rand msg :=
  SecPlantedTransfer.fresh_hmsg_unprogrammed h sk msg wire log accept audit.toExtraction fresh logged

theorem terminal_clear_atWidth (base : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes 2935) (log : GameLog) (state : SecAdvance.State) (history : List HMsgDecoded)
    (coherent : SecAdvance.Coherent state) (certified : CertifiedDigestCache history state)
    (accept : v3VerifyStructF (signedHash base sk state) msg
      (v3KeygenF (signedHash base sk state) sk) (decodeSig wire) = true)
    (audit : VerificationAuditAtWidth (signedHash base sk state) sk msg (decodeSig wire))
    (exposure : let h := signedHash base sk state
      Extraction.BgsExposureAudit h (skSeedOf sk) history (Extraction.decipher h msg (decodeSig wire))
        (decodeSig wire))
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructF (signedHash base sk state) sk e.1).map encodeSig)
    (attempt : ∀ m r, state.signed m = some r → ∃ e ∈ log, e.1 = m)
    (cached : let h := signedHash base sk state
      let s := decodeSig wire
      let q := reqHMsg (Extraction.ftsCtr h msg s) s.rand msg
      state.cache q = some (h q)) : False :=
  terminal_clear base sk msg wire log state history coherent certified accept audit.toExtraction
    exposure fresh logged attempt cached

theorem planted_bound_of_monitor {α : Type} (a : V3Adversary) (residual : Finset Query)
    (Q : Nat) (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (p : ProbComp α) (qs : α → List Query)
    (key advance coverage binding : α → Prop)
    (transfer : Pr[CutWin Won Q | plantedRun a residual] ≤
      Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p])
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q - KEYGEN_CALLS)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map Security.keyRate).sum))
    (ha : Pr[advance | p] ≤ expectedValue p (fun z => ((qs z).map SecAdvance.advanceRate).sum))
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map Security.bindingRate).sum))
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * BlindCore.coverageRisk) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment Images.submission Security.entries a (addedQueries a residual)] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [idealExperiment_planted]
  exact transfer.trans (Security.trace_risk_bound_precise p qs Q enough small bounded
    key advance coverage binding hk ha hb hc)

end ShrincsGolfCandidate.V3.SecFinish
