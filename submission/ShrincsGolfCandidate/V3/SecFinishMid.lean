import ShrincsGolfCandidate.V3.SecFinishBase
import ShrincsGolfCandidate.V3.Selective2940Prefix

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

open SecBlindGame (BindingReady wideOutput symmetricNarrow)

/-- Every input of a symmetric narrow-output frame (`kind ∈ {5, 7, 8}`) has the same exposure status. -/
def PairedExposed (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → symmetricNarrow q = true →
    ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, seen a.1 = none ↔ seen b.1 = none

theorem pairedExposed_empty : PairedExposed (fun _ => none) := by
  intro q f decoded narrow a ha b hb
  rfl

theorem wotsArity (l : Fin 4) : 1 < htL l := by
  fin_cases l <;> decide

theorem wideOutput_of_symmetricNarrow {q : Query} (h : symmetricNarrow q = true) :
    wideOutput q = false := by
  simp only [symmetricNarrow, List.contains_cons, List.contains_nil, Bool.or_eq_true,
    beq_iff_eq, Bool.false_eq_true, or_false] at h
  rcases h with h | h | h <;> simp [wideOutput, h]

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.arity Layout.parent slot word
  from ShrincsGolfCandidate.V3.SecBlindGame in
theorem narrowInputs_distinct {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : symmetricNarrow q = true) :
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
    simp [symmetricNarrow, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [symmetricNarrow, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [symmetricNarrow, kind] at narrow
  · have kind : kindOf q = 4 := by assumption
    simp [symmetricNarrow, kind] at narrow
  · split at layout
    · cases layout
      exact pair 0 1 (SecBlindGame.top_children_distinct _ _ _)
    · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [symmetricNarrow, kind] at narrow
  · split at layout
    · rename_i bound
      cases layout
      let l : Fin 4 := ⟨slot q 8 4, bound⟩
      have size : 1 < htL l := wotsArity l
      exact pair ⟨0, Nat.zero_lt_of_lt size⟩ ⟨1, size⟩
        (SecBlindGame.chain_first_two_distinct _ _ _ _)
    · cases layout
  · split at layout
    · rename_i valid
      cases layout
      have hpos : 0 < slot q 12 4 := by
        unfold SecBlindGame.ValidXmssMerge at valid
        split at valid
        · exact valid.1
        · exact valid.elim
      have hv : SecBlindGame.ValidXmssMerge (slot q 8 4) ((slot q 12 4 - 1) + 1) (slot q 16 12) := by
        rwa [Nat.sub_add_cancel hpos]
      exact pair 0 1 (SecBlindGame.xmss_children_distinct _ _ _ _ hv)
    · cases layout
  · cases layout

theorem PairedExposed.ready {seen : BlindCore.Record Address} (paired : PairedExposed seen)
    {q : Query} {f : Frame Address} (decoded : decode q = some f) : BindingReady q seen f := by
  cases sym : symmetricNarrow q
  · exact SecBlindGame.decodeFrame_nonSymmetric_ready seen (decode_iff.mp decoded).1 sym
  · obtain ⟨a, ha, b, hb, distinct⟩ := narrowInputs_distinct decoded sym
    exact BindingReady.of_symmetric (wideOutput_of_symmetricNarrow sym) ha hb distinct
      (fun p hp => ⟨paired q f decoded sym p hp a ha, paired q f decoded sym p hp b hb⟩)

theorem request_risk_of_paired (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (q : Query) (s : SecBlindGame.State Address) (paired : PairedExposed s.seen)
    (out : (BitVec 256 × SecBlindGame.State Address) × Nat)
    (run : out ∈ support (BlindCore.billed g (SecBlindGame.request decode hi q s))) :
    BlindCore.invoice out ≤ Security.bindingRate q := by
  apply SecBlindGame.request_risk decode g hi q s out _ (fun _ hd => paired.ready hd) run
  cases hd : decode q with
  | none => simp
  | some f => exact fun _ => (decoded_public hd).1

abbrev keygenRoot : Address := xmssAt 3 (htH 3) 0 (0#64)

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot word
  from ShrincsGolfCandidate.V3.SecBlindGame in
open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem root_not_narrow_input {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : symmetricNarrow q = true)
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
    simp [symmetricNarrow, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [symmetricNarrow, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [symmetricNarrow, kind] at narrow
  · have kind : kindOf q = 4 := by assumption
    simp [symmetricNarrow, kind] at narrow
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
  · have kind : kindOf q = 6 := by assumption
    simp [symmetricNarrow, kind] at narrow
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
      rcases SecBlindGame.xmssAt_shape (slot q 8 4) (slot q 12 4 - 1)
          (2 * slot q 16 12 + i.val) (word q 1) with hc | ⟨k', q', hk', hnode⟩
      · rw [hc] at eq
        have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
        simp [field_at, w0WotsCompress, BitVec.toNat_ofNat] at same
        omega
      · rw [hnode] at eq
        have layer := (congrArg (fun d => headerField d 8 4) eq).trans layerRoot
        have height := (congrArg (fun d => headerField d 12 4) eq).trans heightRoot
        have a : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
        have b : slot q 12 4 < 16 := Nat.mod_lt _ (by decide)
        have hk16 : k' < 16 := by omega
        simp only [field_at, w0XmssNode, BitVec.toNat_ofNat] at layer height
        have lower : slot q 8 4 = 3 := by omega
        have upper : slot q 12 4 ≤ 9 := by
          unfold SecBlindGame.ValidXmssMerge at valid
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
that every newly disclosed output lies outside all symmetric-narrow input lists. -/
def ClosedExposure (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → (∀ p ∈ f.inputs, SecBlindGame.Visible seen p) →
    ∀ r frame, decode r = some frame → symmetricNarrow r = true →
      ∀ p ∈ frame.inputs, p.1 = f.site → seen f.site ≠ none

theorem PairedExposed.request {s : SecBlindGame.State Address} (paired : PairedExposed s.seen)
    (closed : ClosedExposure s.seen) (hi : SecBlindGame.HighTable Address) (q : Query)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode hi q s)) : PairedExposed out.2.seen := by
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
  ∀ p ∈ checks, (if wideOutput p.1 then loNode129 (h p.1) = loNode129 (h p.2)
    else loNode (h p.1) = loNode (h p.2)) → p.1 = p.2

theorem ClearAtWidth.mono {h : Hash} {xs ys : List (Query × Query)}
    (clear : ClearAtWidth h ys) (sub : xs ⊆ ys) : ClearAtWidth h xs :=
  fun p hp => clear p (sub hp)

theorem ClearAtWidth.narrow {h : Hash} {checks : List (Query × Query)}
    (clear : ClearAtWidth h checks) (width : ∀ p ∈ checks, wideOutput p.1 = false) :
    Extraction.Clear h checks := by
  intro p hp eq
  exact clear p hp (by simpa only [width p hp, Bool.false_eq_true, if_false] using eq)

theorem chain_extract_atWidth (h : Hash) (header : Nat → BitVec 64) (tree : BitVec 64)
    (x y : Node129) (start n : Nat)
    (hwidth : ∀ i node, i < start + n → wideOutput (chainRequest header tree i node) = stepWide (i + 1))
    (clear : ClearAtWidth h (chainChecks h (chainRequest header tree) x y start n))
    (eq : chain h (chainRequest header tree) x start n =
      chain h (chainRequest header tree) y start n) : x = y := by
  induction n generalizing x y start with
  | zero => exact eq
  | succ n ih =>
    let req := chainRequest header tree
    change ClearAtWidth h ((req start x, req start y) ::
      chainChecks h req (stepNode (start + 1) (h (req start x)))
        (stepNode (start + 1) (h (req start y))) (start + 1) n) at clear
    have tail := clear.mono (fun _ hp => List.mem_cons_of_mem _ hp)
    have e := ih _ _ (start + 1) (fun i node hi => hwidth i node (by omega)) tail (by simpa only [chain] using eq)
    have hw : wideOutput (req start x) = stepWide (start + 1) := hwidth start x (by omega)
    have hprem : (if wideOutput (req start x) then loNode129 (h (req start x)) = loNode129 (h (req start y))
        else loNode (h (req start x)) = loNode (h (req start y))) := by
      rw [hw]
      unfold stepNode at e
      by_cases hodd : (start + 1) % 2 = 1
      · have hsw : stepWide (start + 1) = true := by simp [stepWide, hodd]
        rw [if_pos hsw]
        simpa [hodd] using e
      · have hsw : stepWide (start + 1) = false := by simp [stepWide, hodd]
        rw [if_neg (by simp [hsw])]
        simp only [hodd, ↓reduceIte] at e
        exact congrArg node129To128 e
    have queries := clear (req start x, req start y) (List.mem_cons_self ..) hprem
    have words := qBlock1_words queries
    exact Prod.ext words.2.2.1 (Prod.ext words.2.2.2.1
      (topBit64_injective words.2.2.2.2.2.2.1))

theorem xmssChecks_narrow (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64)
    (idx : Nat) (leaf : Node) (auth : Fin (htH l) → Node) :
    ∀ p ∈ xmssChecks h sk l tree idx leaf auth, wideOutput p.1 = false := by
  intro p hp
  obtain ⟨k, _, mem⟩ := List.mem_filterMap.mp hp
  dsimp only at mem
  split at mem
  · cases e : xmssClimbOptF h l tree idx leaf auth k.val with
    | none => simp [e] at mem
    | some x =>
      simp only [e, Option.map_some, Option.some.injEq] at mem
      rw [← mem]
      change wideOutput (reqXmssNode _ _ _ _ _ _) = false
      simp [wideOutput, kindOf_reqXmssNode]
  · cases mem

open private header_nat from ShrincsGolfCandidate.V3.SecBlindGame in
theorem wotsStep_width (l lf c : Nat) (tree : BitVec 64) (i : Nat) (node : Node129) (hi : i < 256) :
    wideOutput (chainRequest (w0WotsStep l lf c) tree i node) = stepWide (i + 1) := by
  change wideOutput (reqWotsStep l lf c i tree node) = stepWide (i + 1)
  have hl : l % 16 < 16 := Nat.mod_lt _ (by decide)
  have hlf : lf % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hc : c % 256 < 256 := Nat.mod_lt _ (by decide)
  have hdr : (w0WotsStep l lf c i).toNat =
      24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) + 2 ^ 32 * (i % 256) :=
    header_nat _ (by omega)
  rw [wideOutput, kindOf_reqWotsStep, reqWotsStep, word0Of_qBlock1, hdr]
  have hfld : (24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) + 2 ^ 32 * (i % 256)) / 2 ^ 32 % 256 = i := by
    omega
  simp only [show ((6 : Nat) == 1) = false by decide, show ((6 : Nat) == 3) = false by decide,
    show ((6 : Nat) == 6) = true by decide, ↓reduceIte, hfld, stepWide]
  by_cases he : i % 2 = 0
  · simp [he, show (i + 1) % 2 = 1 by omega]
  · simp [he, show ¬ (i + 1) % 2 = 1 by omega]

theorem wots_chain_fields_atWidth (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : Node) (within : t < HT_TOTAL_TREES)
    (clear : ClearAtWidth h (htLayerChecks h sk t l s child))
    (ok : v3VerifyHtLayerF h t l s child = some (xmssRootF h sk l (htTreeAddr t l))) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf s.ctr.toNat tree child
    wotsAnswer l (h (reqWotsDigest l.val lf s.ctr.toNat tree child)) = true ∧
      s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2) ∧
      s.auth = xmssAuthF h sk l tree lf ∧
      ∀ c, wotsSig129 l dig.1 dig.2 s c = chainNode h sk l lf tree c (extractDigit l dig.1 dig.2 c) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let ans := h (reqWotsDigest l.val lf s.ctr.toNat tree child)
  let dig := wotsDigestNode h l lf s.ctr.toNat tree child
  let comp := reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree
  let read := comp (wotsEnds h l lf tree s dig)
  let canonEnds := fun c => chainNode h sk l lf tree c (htW l - 1)
  have he : v3VerifyHtLayerF h t l s child =
      if wotsAnswer l ans then
        if s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2) then
          xmssClimbOptF h l tree lf (loNode (h read)) s.auth (htH l)
        else none
      else none := by
    unfold v3VerifyHtLayerF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    change (if !wotsAnswer l ans then none
      else if !(decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2))) then none
      else xmssClimbOptF h l tree lf (loNode (h read)) s.auth (htH l)) = _
    by_cases hw : wotsAnswer l ans = true <;>
      by_cases hc : s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2) <;>
      simp [hw, hc]
  rw [he] at ok
  split at ok
  next accept =>
    split at ok
    next hcan =>
      have hc : lf < htN l := htLeafIdx_lt_htN ⟨t, within⟩ l
      have auth : ClearAtWidth h (xmssChecks h sk l tree lf (loNode (h read)) s.auth) :=
        clear.mono (fun _ hp => List.mem_cons_of_mem _ (List.mem_append_left _ hp))
      obtain ⟨hl, ha⟩ := xmss_extract h sk l tree lf _ _ hc
        (auth.narrow (xmssChecks_narrow h sk l tree lf (loNode (h read)) s.auth)) ok
      have leafEq : loNode (h read) = loNode (h (comp canonEnds)) := hl
      have narrow : wideOutput read = false := by simp [read, comp, wideOutput, kindOf_reqWotsCompress]
      have collision := clear (read, comp canonEnds) (List.mem_cons_self ..)
        (by simpa only [narrow, Bool.false_eq_true, if_false] using leafEq)
      have ends := wotsCompress_payload_injective (htL l) (htL_le_22 l) l.val lf tree collision
      refine ⟨accept, hcan, ha, fun c => ?_⟩
      let d := extractDigit l dig.1 dig.2 c
      let req := chainRequest (w0WotsStep l.val lf c.val) tree
      let x := chainNode h sk l lf tree c d
      let n := htW l - 1 - d
      have hd : d ≤ htW l - 1 := extractDigit_le_w_sub_one l dig.1 dig.2 c
      have hdn : d + n < 256 := by
        have hw : htW l - 1 < 256 := by fin_cases l <;> decide
        omega
      have ep : chain h req x d n = canonEnds c := by
        unfold req
        rw [wots_chain]
        unfold x canonEnds chainNode
        simpa only [Nat.zero_add, n, Nat.add_sub_cancel' hd] using
          wotsChainF_add h l lf c.val tree (wotsSkF h sk l tree lf c.val) 0 d n
      have eq : chain h req (wotsSig129 l dig.1 dig.2 s c) d n = canonEnds c := by
        unfold req
        rw [wots_chain]
        exact congrFun ends c
      have cb : ClearAtWidth h (chainChecks h req (wotsSig129 l dig.1 dig.2 s c) x d n) :=
        clear.mono (fun _ hp => List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hp⟩)))
      exact chain_extract_atWidth h _ tree (wotsSig129 l dig.1 dig.2 s c) x d n
        (fun i node hi => wotsStep_width l.val lf c.val tree i node (by omega))
        cb (eq.trans ep.symm)
    next => cases ok
  next => cases ok

open private outputTarget from ShrincsGolfCandidate.V3.SecBlindGame in
theorem outputHit_same_width (g : BlindCore.Table Address) (q : Query) (d : Address)
    (x canon : BitVec 256) (planted : canon.extractLsb' 0 129 = g d) :
    (if wideOutput q then loNode129 x = loNode129 canon else loNode x = loNode canon) ↔
      SecBlindGame.OutputHit g q d x := by
  cases wide : wideOutput q
  · have eq : loNode x = loNode canon ↔ x.extractLsb' 0 128 = canon.extractLsb' 0 128 := by
      rw [← encodeNode_loNode x, ← encodeNode_loNode canon]
      exact ⟨congrArg encodeNode, fun he => Function.LeftInverse.injective unpackNode16_packNode16 he⟩
    have low : (g d).extractLsb' 0 128 = canon.extractLsb' 0 128 := by
      rw [← planted, ← encodeNode129_loNode129, encodeNode129_low]
      exact encodeNode_loNode _
    simpa only [wide, Bool.false_eq_true, if_false, SecBlindGame.OutputHit, outputTarget,
      BlindCore.resolveTarget, BlindCore.Label.Hit, low] using eq
  · have eq : loNode129 x = loNode129 canon ↔ x.extractLsb' 0 129 = canon.extractLsb' 0 129 := by
      rw [← encodeNode129_loNode129 x, ← encodeNode129_loNode129 canon]
      exact ⟨congrArg encodeNode129, fun he => encodeNode129_injective he⟩
    simpa only [wide, if_true, SecBlindGame.OutputHit, outputTarget,
      BlindCore.resolveTarget, BlindCore.Label.Hit, planted] using eq

theorem clearAtWidth_request {g : BlindCore.Table Address} {hi : SecBlindGame.HighTable Address}
    {residual : Hash} {q canon : Query} {f fc : Frame Address}
    {s : SecBlindGame.State Address} {bad : Bool}
    (valid : SecBlindGame.Coherent decode g residual s)
    (decoded : decode q = some f) (canonical : decode canon = some fc) (same : f.site = fc.site)
    (matchCanon : fc.Matches g) (unique : f.Matches g → q = canon)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (SecBlindGame.request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    ClearAtWidth (SecBlindGame.reference decode g hi residual) [(q, canon)] := by
  classical
  intro p hp eq
  rw [List.mem_singleton] at hp
  subst p
  have hit := (outputHit_same_width g q f.site _ _ (by
    change (SecBlindGame.reference decode g hi residual canon).extractLsb' 0 129 = g f.site
    rw [SecBlindGame.reference, canonical]
    dsimp only
    rw [if_pos matchCanon, same,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 129 ≤ 129),
      BitVec.extractLsb'_eq_self])).mp eq
  exact (SecBlindGame.request_no_collision decode g hi residual q canon s bad valid f
    decoded unique out run clear hit).1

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

/-- Reconstruct the canonical `Node129` at chain step `n` from a planted 129-bit label. -/
def node129OfLabel (n : Nat) (v : BitVec 129) : Node129 :=
  if n % 2 = 0 then node128To129 (decodeNode (v.extractLsb' 0 128)) else decodeNode129 v

theorem stepLabel_matches_eq {n : Nat} {x : Node129} {v : BitVec 129}
    (hm : (SecBlindGame.stepLabel n x).Matches v) (htop : n % 2 = 0 → x.2.2 = 0#1) :
    x = node129OfLabel n v := by
  unfold node129OfLabel
  by_cases he : n % 2 = 0
  · rw [if_pos he]
    simp only [SecBlindGame.stepLabel, he, ↓reduceIte, BlindCore.Label.Matches] at hm
    have hlow : node129To128 x = decodeNode (v.extractLsb' 0 128) := by
      rw [hm, decodeNode, encodeNode, unpackNode16_packNode16]
    have h12 : x.1 = (decodeNode (v.extractLsb' 0 128)).1 ∧ x.2.1 = (decodeNode (v.extractLsb' 0 128)).2 :=
      Prod.mk.inj hlow
    exact Prod.ext h12.1 (Prod.ext h12.2 (htop he))
  · rw [if_neg he]
    simp only [SecBlindGame.stepLabel, he, ↓reduceIte, BlindCore.Label.Matches] at hm
    simpa only [hm, decodeNode129_encodeNode129] using (congrArg decodeNode129 hm).symm

theorem node129To128_node129OfLabel (n : Nat) (v : BitVec 129) :
    node129To128 (node129OfLabel n v) = decodeNode (v.extractLsb' 0 128) := by
  unfold node129OfLabel
  split_ifs
  · rfl
  · unfold decodeNode129 decodeNode node129To128 unpackNode16
    apply Prod.ext <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega, show 64 + i < 128 by omega])

theorem top_node129OfLabel (n : Nat) (v : BitVec 129) :
    (node129OfLabel n v).2.2 = if n % 2 = 0 then 0#1 else v.extractLsb' 128 1 := by
  unfold node129OfLabel
  split_ifs
  · rfl
  · rfl

theorem bgsOwnerCanonical (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (ri ow : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64)
    (d idx : Nat) (hd : d ≤ bgsDepth ri) (hi : idx < 2 ^ d) (hdPos : 0 < d) :
    let h := seededReference E all sk seeds rows base
    let x := bgsOwnerNodeF h (skSeedOf sk) tree ri ow (bgsNextRootsF h (skSeedOf sk) tree ri) d idx
    encodeNode (node129To128 x) = (labels (lowHalf seeds) rows (ownerAt ri ow d idx tree)).extractLsb' 0 128 ∧
      x.2.2 = 0#1 := by
  have hown := owner_planted E all sk seeds rows base ri ow tree hr ho
    (bgsNextRootsF (seededReference E all sk seeds rows base) (skSeedOf sk) tree ri) (by
    intro j hj next
    unfold bgsNextRootsF
    rw [if_pos next]
    have small : j < 64 := hj.trans_le (Nat.pow_le_pow_right (by decide) (bgs_depth_bounds ri).2)
    have hrec := round_planted E all sk seeds rows base (ri + 1) j tree (by omega) small
    rw [if_pos (by omega)] at hrec
    exact hrec) (by
    intro hn j
    rw [bgsNextRootsF, if_neg hn]) d idx hd hi
  simpa only [show ¬ (ri ≠ 0 ∧ d = 0 ∧ idx = 0) by omega, ↓reduceIte] using hown

/-- Honest BGS round-6 signature expressed directly in terms of planted labels `g`. -/
def bgs6Receipt (g : BlindCore.Table Address) (d : HMsgDecoded) (ri : Fin 7) : BgsRound6Sig :=
  let e := unrankCw6 (d.cws6 ri)
  let g129 := node129OfLabel (11 - e ⟨6, by decide⟩) (g (bgsGuardSite6 d ri))
  let e129 : Fin 6 → Node129 := fun k =>
    let dep : Fin 7 := ⟨5 - k.val, by omega⟩
    node129OfLabel (bgsC6 dep - e dep) (g (bgsEdgeSite6 d ri k))
  { guard := node129To128 g129
    edges := fun k => node129To128 (e129 k)
    hi := packWideBits 5 (bgs6SlotWide (d.cws6 ri)) fun s =>
      match s with
      | ⟨0, _⟩ => g129.2.2
      | ⟨k + 1, hk⟩ => (e129 ⟨k, by omega⟩).2.2 }

/-- Honest BGS round-7 signature expressed directly in terms of planted labels `g`. -/
def bgs5Receipt (g : BlindCore.Table Address) (d : HMsgDecoded) : BgsRound5Sig :=
  let e := unrankCw5 d.cw7
  let g129 := node129OfLabel (13 - e ⟨5, by decide⟩) (g (bgsGuardSite5 d))
  let e129 : Fin 5 → Node129 := fun k =>
    let dep : Fin 6 := ⟨4 - k.val, by omega⟩
    node129OfLabel (bgsC5 dep - e dep) (g (bgsEdgeSite5 d k))
  { guard := node129To128 g129
    edges := fun k => node129To128 (e129 k)
    hi := packWideBits 4 (bgs5SlotWide d.cw7) fun s =>
      match s with
      | ⟨0, _⟩ => g129.2.2
      | ⟨k + 1, hk⟩ => (e129 ⟨k, by omega⟩).2.2 }

theorem bgsSign6_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (d : HMsgDecoded) (ri : Fin 7) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestRound6 h (skSeedOf sk) d ri = bgs6Receipt g d ri := by
  intro h g
  let ow := roundOwner d ri
  let lf := (d.leaves6 ri).val
  let e := unrankCw6 (d.cws6 ri)
  have hr : ri.val < 8 := ri.isLt.trans (by decide)
  have ho : ow < 64 := roundOwner_lt d ri
  have hlf : lf < 64 := (d.leaves6 ri).isLt
  have hguard129 : bgsGuardChainF h ri.val ow lf (bgsTree d)
      (bgsSkLeafF h (skSeedOf sk) (bgsTree d) ri.val ow lf) 0 (11 - e ⟨6, by decide⟩) =
      node129OfLabel (11 - e ⟨6, by decide⟩) (g (bgsGuardSite6 d ri)) := by
    have enc := guard_planted E all sk seeds rows base ri.val ow lf (bgsTree d) hr ho hlf
      (11 - e ⟨6, by decide⟩) (by omega)
    exact stepLabel_matches_eq enc.1 enc.2
  have hedge129 (k : Fin 6) :
      let dep : Fin 7 := ⟨5 - k.val, by omega⟩
      let i := (lf / 2 ^ k.val) ^^^ 1
      bgsEdgeChainF h ri.val ow dep.val i (bgsTree d)
        (bgsOwnerNodeF h (skSeedOf sk) (bgsTree d) ri.val ow
          (bgsNextRootsF h (skSeedOf sk) (bgsTree d) ri.val) (dep.val + 1) i)
        0 (bgsC6 dep - e dep) =
      node129OfLabel (bgsC6 dep - e dep) (g (bgsEdgeSite6 d ri k)) := by
    let dep : Fin 7 := ⟨5 - k.val, by omega⟩
    let i := (lf / 2 ^ k.val) ^^^ 1
    have hi : i < 2 ^ (dep.val + 1) := by
      have ex : 6 - k.val = dep.val + 1 := by dsimp [dep]; omega
      rw [← ex]
      exact sibling_lt_pow hlf k.isLt
    have hd : dep.val < 6 := by dsimp [dep]; omega
    have bounded : i < 128 := hi.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show dep.val + 1 ≤ 7 by omega))
    have inner : dep.val + 1 ≤ bgsDepth ri.val := by
      rw [bgsDepth, if_neg (by have := ri.isLt; omega)]
      omega
    have len : bgsC6 dep - e dep ≤ 16 := (Nat.sub_le ..).trans (bgsC6_le dep)
    have src := bgsOwnerCanonical E all sk seeds rows base ri.val ow (bgsTree d) hr ho
      (dep.val + 1) i inner hi (by omega)
    have enc := edge_planted E all sk seeds rows base ri.val ow dep.val i (bgsTree d)
      hr ho hd bounded _ src.1 src.2 (bgsC6 dep - e dep) len
    simpa only [bgsEdgeSite6, ow, lf, dep, i, e, h, g, show 5 - (5 - k.val) = k.val by omega] using
      stepLabel_matches_eq enc.1 enc.2
  unfold honestRound6 bgsSignRound6F bgs6Receipt
  dsimp only
  have hge : ∀ k : Fin 6,
      bgsEdgeChainF h ri.val ow (5 - k.val) ((lf / 2 ^ k.val) ^^^ 1) (bgsTree d)
        (bgsOwnerNodeF h (skSeedOf sk) (bgsTree d) ri.val ow
          (bgsNextRootsF h (skSeedOf sk) (bgsTree d) ri.val) (5 - k.val + 1) ((lf / 2 ^ k.val) ^^^ 1))
        0 (bgsC6 ⟨5 - k.val, by omega⟩ - e ⟨5 - k.val, by omega⟩) =
      node129OfLabel (bgsC6 ⟨5 - k.val, by omega⟩ - e ⟨5 - k.val, by omega⟩) (g (bgsEdgeSite6 d ri k)) :=
    fun k => hedge129 k
  congr 1
  · exact congrArg node129To128 hguard129
  · funext k
    exact congrArg node129To128 (hge k)
  · congr 1
    funext s
    match s with
    | ⟨0, _⟩ => exact congrArg (fun n : Node129 => n.2.2) hguard129
    | ⟨k + 1, hk⟩ => exact congrArg (fun n : Node129 => n.2.2) (hge ⟨k, by omega⟩)

theorem bgsSign5_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    honestRound5 h (skSeedOf sk) d = bgs5Receipt g d := by
  intro h g
  let ow := (d.leaves6 6).val
  let lf := d.leaf7.val
  let e := unrankCw5 d.cw7
  have ho : ow < 64 := (d.leaves6 6).isLt
  have hlf : lf < 64 := d.leaf7.isLt.trans (by decide)
  have hguard129 : bgsGuardChainF h 7 ow lf (bgsTree d)
      (bgsSkLeafF h (skSeedOf sk) (bgsTree d) 7 ow lf) 0 (13 - e ⟨5, by decide⟩) =
      node129OfLabel (13 - e ⟨5, by decide⟩) (g (bgsGuardSite5 d)) := by
    have enc := guard_planted E all sk seeds rows base 7 ow lf (bgsTree d) (by decide) ho hlf
      (13 - e ⟨5, by decide⟩) (by omega)
    exact stepLabel_matches_eq enc.1 enc.2
  have hedge129 (k : Fin 5) :
      let dep : Fin 6 := ⟨4 - k.val, by omega⟩
      let i := (lf / 2 ^ k.val) ^^^ 1
      bgsEdgeChainF h 7 ow dep.val i (bgsTree d)
        (bgsOwnerNodeF h (skSeedOf sk) (bgsTree d) 7 ow
          (bgsNextRootsF h (skSeedOf sk) (bgsTree d) 7) (dep.val + 1) i)
        0 (bgsC5 dep - e dep) =
      node129OfLabel (bgsC5 dep - e dep) (g (bgsEdgeSite5 d k)) := by
    let dep : Fin 6 := ⟨4 - k.val, by omega⟩
    let i := (lf / 2 ^ k.val) ^^^ 1
    have hi : i < 2 ^ (dep.val + 1) := by
      have ex : 5 - k.val = dep.val + 1 := by dsimp [dep]; omega
      rw [← ex]
      exact sibling_lt_pow d.leaf7.isLt k.isLt
    have hd : dep.val < 5 := by dsimp [dep]; omega
    have bounded : i < 128 := hi.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show dep.val + 1 ≤ 7 by omega))
    have inner : dep.val + 1 ≤ bgsDepth 7 := by change dep.val + 1 ≤ 5; omega
    have len : bgsC5 dep - e dep ≤ 16 := (Nat.sub_le ..).trans (bgsC5_le dep)
    have src := bgsOwnerCanonical E all sk seeds rows base 7 ow (bgsTree d) (by decide) ho
      (dep.val + 1) i inner hi (by omega)
    have enc := edge_planted E all sk seeds rows base 7 ow dep.val i (bgsTree d)
      (by decide) ho (by omega) bounded _ src.1 src.2 (bgsC5 dep - e dep) len
    simpa only [bgsEdgeSite5, ow, lf, dep, i, e, h, g, show 4 - (4 - k.val) = k.val by omega] using
      stepLabel_matches_eq enc.1 enc.2
  unfold honestRound5 bgsSignRound5F bgs5Receipt
  dsimp only
  congr 1
  · exact congrArg node129To128 hguard129
  · funext k
    exact congrArg node129To128 (hedge129 k)
  · congr 1
    funext s
    match s with
    | ⟨0, _⟩ => exact congrArg (fun n : Node129 => n.2.2) hguard129
    | ⟨k + 1, hk⟩ => exact congrArg (fun n : Node129 => n.2.2) (hedge129 ⟨k, by omega⟩)

theorem bgsSignTop_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uIdx.val = fun k => nodeAt g (bgsTopSite d k) := by
  intro h g
  funext k
  have height : 3 - k.val + 1 ≤ 4 := by omega
  have bound : (d.uIdx.val / 2 ^ k.val) ^^^ 1 < 2 ^ (3 - k.val + 1) := by
    rw [show 3 - k.val + 1 = 4 - k.val by omega]
    exact sibling_lt_pow d.uIdx.isLt k.isLt
  have enc := bgs_top_planted E all sk seeds rows base (bgsTree d) (3 - k.val + 1)
    ((d.uIdx.val / 2 ^ k.val) ^^^ 1) height bound
  simpa only [bgsSignUPathF, nodeAt, bgsTopSite, decodeNode, encodeNode, unpackNode16_packNode16]
    using congrArg decodeNode enc

def xmssRootSite (d : HMsgDecoded) (l : Fin 4) : Address :=
  xmssAt l.val (htH l) 0 (htTreeAddr d.treeIdx.val l)

def xmssAuthSite (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) : Option Address :=
  let sibling := (htLeafIdx d.treeIdx.val l / 2 ^ k.val) ^^^ 1
  if sibling < xmssLevelCount (htN l) k.val then
    some (xmssAt l.val k.val sibling (htTreeAddr d.treeIdx.val l))
  else none

def wotsSignSite (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) : Address :=
  let digit := extractDigit l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) c
  chainAt l.val (htLeafIdx d.treeIdx.val l) c.val digit (htTreeAddr d.treeIdx.val l)

theorem wotsSign_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4)
    (ans : BitVec 256) (c : Fin (htL l)) :
    let h := seededReference E all sk seeds rows base
    let lf := htLeafIdx d.treeIdx.val l
    let ta := htTreeAddr d.treeIdx.val l
    let digit := extractDigit l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) c
    chainNode h (skSeedOf sk) l lf ta c digit =
      node129OfLabel digit (labels (lowHalf seeds) rows (wotsSignSite d l ans c)) := by
  intro h lf ta digit
  have hl : lf < 4096 := (htLeafIdx_lt_htN d.treeIdx l).trans_le (by fin_cases l <;> decide)
  have hc : c.val < 256 := c.isLt.trans_le ((htL_le_22 l).trans (by decide))
  have bound : htW l - 1 ≤ 256 := by fin_cases l <;> decide
  have step : digit ≤ 256 := (extractDigit_le_w_sub_one l _ _ c).trans bound
  have enc := wots_planted E all sk seeds rows base l lf c.val ta hl hc digit step
  exact stepLabel_matches_eq enc.1 enc.2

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
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  let w129 : Fin (htL l) → Node129 := fun c =>
    node129OfLabel (extractDigit l lo hi c) (g (wotsSignSite d l ans c))
  { wots := fun c => node129To128 (w129 c)
    auth := fun k => ((xmssAuthSite d l k).map (nodeAt g)).getD (0#64, 0#64)
    hi   := packWideBits (htMaxOdd l) (wotsSlotWide l lo hi) (fun c => (w129 c).2.2)
    ctr  := BitVec.ofNat (htCtrBits l) ctr }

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
    let ans := r (reqWotsDigest l.val lf c ta child)
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    have wots : (fun i : Fin (htL l) =>
        chainNode h (skSeedOf sk) l lf ta i (extractDigit l lo hi i)) =
        fun i => node129OfLabel (extractDigit l lo hi i) (g (wotsSignSite d l ans i)) :=
      funext (wotsSign_at E all sk seeds rows base d l ans)
    have auth :
        xmssAuthF h (skSeedOf sk) l ta lf =
          fun k => ((xmssAuthSite d l k).map (nodeAt g)).getD (0#64, 0#64) :=
      xmssAuth_at E all sk seeds rows base d l
    have root : xmssRootF h (skSeedOf sk) l ta = nodeAt g (xmssRootSite d l) :=
      xmssRoot_at E all sk seeds rows base d l
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [value, auth, root]
    change some ({
      wots := fun i => node129To128 (chainNode h (skSeedOf sk) l lf ta i (extractDigit l lo hi i))
      auth := fun k => ((xmssAuthSite d l k).map (nodeAt g)).getD (0#64, 0#64)
      hi   := packWideBits (htMaxOdd l) (wotsSlotWide l lo hi)
                (fun i => (chainNode h (skSeedOf sk) l lf ta i (extractDigit l lo hi i)).2.2)
      ctr  := BitVec.ofNat (htCtrBits l) c }, nodeAt g (xmssRootSite d l)) =
      some (layerReceipt g d l c ans, nodeAt g (xmssRootSite d l))
    have hw := congrFun wots
    simp only [hw]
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
      unpackNode16_packNode16]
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
    uPath := fun k => nodeAt g (bgsTopSite d k)
    bgs6 := fun ri => bgs6Receipt g d ri
    bgs7 := bgs5Receipt g d
    ht := fun l => match l with
      | ⟨0, _⟩ => s0
      | ⟨1, _⟩ => s1
      | ⟨2, _⟩ => s2
      | ⟨3, _⟩ => s3
    ctrFts := BitVec.ofNat 26 ctr }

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
    let randomizer := saltNode (h (reqPrfMsg (skPrfOf sk) m))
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
      ctrFts := BitVec.ofNat 26 ctr }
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
  fts + 737567 + cost 0 +
  match stop 0 with
  | none => 0
  | some _ =>
    587263 + cost 1 +
    match stop 1 with
    | none => 0
    | some _ =>
      959487 + cost 2 +
      match stop 2 with
      | none => 0
      | some _ =>
        681983 + cost 3 +
        match stop 3 with
        | none => 0
        | some _ => 392602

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
    let digit := extractDigit l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) c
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
    (together : ∀ q f, decode q = some f → symmetricNarrow q = true →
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
    if wotsAnswer l answer then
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
      let found := findCtrAux (fun i => wotsAnswer l (r (wire i))) fuel start
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind wire l fuel start s)).run (s.seen, bad)) =
        pure ((found.map (fun c => (c, r (wire c))), next), next.seen, bad) := by
  induction fuel generalizing start s with
  | zero => exact ⟨s, rfl, valid, rfl⟩
  | succ fuel ih =>
    obtain ⟨next, same, validNext, effect⟩ := readSignHash_fixed g r (wire start) s bad (unframed start) valid
    by_cases accept : wotsAnswer l (r (wire start)) = true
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
  unfold makeReceipt
  congr 1
  · funext k
    simp only [nodeAt, read _ (top k)]
  · funext ri
    unfold bgs6Receipt
    have hg := read _ (round ri (List.mem_cons_self ..))
    have he (k : Fin 6) := read _ (round ri (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
    simp only [hg, he]
  · unfold bgs5Receipt
    have hg := read _ guard
    have he (k : Fin 5) := read _ (edge k)
    simp only [hg, he]

theorem layerOpens_wots (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) : wotsSignSite d l ans c ∈ layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  rw [List.mem_range']
  have fits := extractDigit_le_w_sub_one l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) c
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
  have hw (c : Fin (htL l)) :
      recordTable (installLabels g (layerOpens d l ans) seen) (wotsSignSite d l ans c) =
        g (wotsSignSite d l ans c) :=
    recordTable_installed _ _ _ (layerOpens_wots d l ans c)
  have ha : (fun k => ((xmssAuthSite d l k).map
        (nodeAt (recordTable (installLabels g (layerOpens d l ans) seen)))).getD (0#64, 0#64)) =
      (fun k => ((xmssAuthSite d l k).map (nodeAt g)).getD (0#64, 0#64)) := by
    funext k
    cases auth : xmssAuthSite d l k with
    | none => rfl
    | some a =>
      have mem : a ∈ layerOpens d l ans := layerOpens_auth d l ans k auth
      simp only [Option.map_some, Option.getD_some, nodeAt, recordTable_installed _ _ _ mem]
  simp only [hw, ha]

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
    let charge := 1 + (ctr + 1) + 737567
    let (first, count, s') ← openLayer d 0 s
    let charge := charge + count
    let some l0 := first | pure (none, charge, s')
    let (second, count, s') ← openLayer d 1 s'
    let charge := charge + 587263 + count
    let some l1 := second | pure (none, charge, s')
    let (third, count, s') ← openLayer d 2 s'
    let charge := charge + 959487 + count
    let some l2 := third | pure (none, charge, s')
    let (fourth, count, s') ← openLayer d 3 s'
    let charge := charge + 681983 + count
    let some l3 := fourth | pure (none, charge, s')
    let seen ← exposeSites (bgsOpens d) s'.seen
    let sig := makeReceipt (recordTable seen) d (saltNode r.1) ctr l0 l1 l2 l3
    pure (some (encodeSig sig), charge + 392602, {s' with seen := seen})

abbrev BlindGameSpec := SecAdvance.TapeSpec + BlindCore.Blind Address

def liftBlind {α : Type} (p : OracleComp (BlindCore.Blind Address) α) :
    OracleComp BlindGameSpec α :=
  simulateQ (fun q => (liftM (BlindGameSpec.query (.inr q)) : OracleComp BlindGameSpec _)) p

structure BlindGameState where
  circuit : SecBlindGame.State Address
  remaining : Nat
  log : GameLog
  trace : List Query

noncomputable def blindStep (hi : SecBlindGame.HighTable Address) :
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
      let (response, circuit) ← liftBlind (SecBlindGame.request decode hi q s.circuit)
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

noncomputable def blindRun {α : Type} (hi : SecBlindGame.HighTable Address)
    (p : OracleComp GameSpec α) :
    BlindGameState → OracleComp BlindGameSpec (Option α × BlindGameState) :=
  OracleComp.construct (fun x s => pure (some x, s)) (fun q _ tails s => do
    let (answer, next) ← blindStep hi q s
    match answer with
    | none => pure (none, next)
    | some x => tails x next) p

noncomputable def blindGame (hi : SecBlindGame.HighTable Address) (a : V3Adversary)
    (Q : Nat) : OracleComp BlindGameSpec (Option GameOutput × BlindGameState) := do
  let g ← liftBlind (SecBlindGame.disclose keygenRoot)
  let circuit : SecBlindGame.State Address :=
    ⟨Function.update (fun _ => none) keygenRoot (some g), ∅⟩
  blindRun hi (queryGame a (g.extractLsb' 0 128)) ⟨circuit, Q - KEYGEN_CALLS, [], []⟩

theorem blindStep_budget (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain)
    (s : BlindGameState) (out : Option (GameSpec.Range q) × BlindGameState)
    (run : out ∈ support (blindStep hi q s)) :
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

theorem blindRun_budget {α : Type} (hi : SecBlindGame.HighTable Address)
    (p : OracleComp GameSpec α) (s : BlindGameState)
    (out : Option α × BlindGameState) (run : out ∈ support (blindRun hi p s)) :
    out.2.trace.length + out.2.remaining ≤ s.trace.length + s.remaining := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [blindRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact le_rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, tail⟩ := run
    have budget := blindStep_budget hi q s (answer, next) step
    cases answer with
    | none =>
      simp only [mem_support_pure_iff] at tail
      subst out
      exact budget
    | some x => exact (ih x next tail).trans budget

theorem blindGame_budget (hi : SecBlindGame.HighTable Address) (a : V3Adversary) (Q : Nat)
    (out : Option GameOutput × BlindGameState) (run : out ∈ support (blindGame hi a Q)) :
    out.2.trace.length ≤ Q - KEYGEN_CALLS := by
  simp only [blindGame, mem_support_bind_iff] at run
  obtain ⟨g, _, rest⟩ := run
  let circuit : SecBlindGame.State Address :=
    ⟨Function.update (fun _ => none) keygenRoot (some g), ∅⟩
  let start : BlindGameState := ⟨circuit, Q - KEYGEN_CALLS, [], []⟩
  have charged : out.2.trace.length + out.2.remaining ≤ 0 + (Q - KEYGEN_CALLS) :=
    blindRun_budget hi (queryGame a (g.extractLsb' 0 128)) start out rest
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

noncomputable def tapeBlindGame (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : V3Adversary) (Q : Nat) :
    OracleComp SecAdvance.TapeSpec ((Option GameOutput × BlindGameState) × BindingState) :=
  tapeBlindRun g (blindGame hi a Q) (fun _ => none, false)

theorem tapeBlindGame_budget (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : V3Adversary) (Q : Nat) (out : (Option GameOutput × BlindGameState) × BindingState)
    (run : out ∈ support (tapeBlindGame g hi a Q)) :
    out.1.2.trace.length ≤ Q - KEYGEN_CALLS :=
  blindGame_budget hi a Q out.1 (tapeBlindRun_support g _ _ out run)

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
      (Q : ENNReal) * Security.halfRisk := by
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

open private header_nat from ShrincsGolfCandidate.V3.SecBlindGame in
theorem bgsMerge_width (ri ow d p : Nat) (tree : BitVec 64) (x y : Node129) :
    wideOutput (reqBgsMerge ri ow d p tree x y) =
      decide (ri % 16 ≠ 0 ∧ d % 8 = 0 ∧ p % 64 = 0) := by
  have hr : ri % 16 < 16 := Nat.mod_lt _ (by decide)
  have ho : ow % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp : p % 64 < 64 := Nat.mod_lt _ (by decide)
  have header : (w0BgsMerge ri ow d p).toNat =
      16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64) :=
    header_nat _ (by omega)
  rw [wideOutput, kindOf_reqBgsMerge, reqBgsMerge, word0Of_qBlock1, header]
  have roundField :
      (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) / 2 ^ 8 % 16 =
        ri % 16 := by omega
  have depthField :
      (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) / 2 ^ 18 % 8 =
        d % 8 := by omega
  have parentField :
      (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) / 2 ^ 21 % 64 =
        p % 64 := by omega
  simp only [show ((4 : Nat) == 1) = false by decide, show ((4 : Nat) == 3) = false by decide,
    show ((4 : Nat) == 6) = false by decide, show ((4 : Nat) == 4) = true by decide,
    Bool.false_eq_true, ↓reduceIte, roundField, depthField, parentField]

open private pairs129_eq from ShrincsGolfCandidate.V3.Extraction in
theorem bgsMerge_collision (h : Hash) (ri ow d p i : Nat) (hri : ri < 16) (hd : d < 8) (hp : p < 64)
    (tree : BitVec 64) (a b u v : Node129) (checks : List (Query × Query))
    (clear : ClearAtWidth h ((mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b),
      mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v)) :: checks))
    (eq : (if ri ≠ 0 ∧ d = 0 ∧ p = 0 then
        loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b)))
      else node128To129 (loNode (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b))))) =
      (if ri ≠ 0 ∧ d = 0 ∧ p = 0 then
        loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v)))
      else node128To129 (loNode (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v)))))) :
    a = u ∧ b = v := by
  apply ordered_injective i
  apply pairs129_eq (hdr := w0BgsMerge ri ow d p) (tree := tree)
  apply clear _ (List.mem_cons_self ..)
  change (if wideOutput (reqBgsMerge ri ow d p tree (ordered i a b).1 (ordered i a b).2) then _ else _)
  rw [bgsMerge_width, Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hp]
  by_cases wide : ri ≠ 0 ∧ d = 0 ∧ p = 0
  · rw [if_pos wide, if_pos wide] at eq
    rw [if_pos (decide_eq_true wide)]
    exact eq
  · rw [if_neg wide, if_neg wide] at eq
    rw [if_neg (by simp [wide])]
    exact congrArg node129To128 eq

open private header_nat from ShrincsGolfCandidate.V3.SecBlindGame in
theorem edge_width (ri ow d idx : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) (hj : j < 16) :
    wideOutput (chainRequest (w0BgsEdge ri ow d idx) tree j x) = stepWide (j + 1) := by
  change wideOutput (reqBgsEdge ri ow d idx j tree x) = stepWide (j + 1)
  have hri : ri % 16 < 16 := Nat.mod_lt _ (by decide)
  have how : ow % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have hi : idx % 128 < 128 := Nat.mod_lt _ (by decide)
  have hdr : (w0BgsEdge ri ow d idx j).toNat =
      12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (idx % 128) + 2 ^ 28 * (j % 16) :=
    header_nat _ (by omega)
  rw [wideOutput, kindOf_reqBgsEdge, reqBgsEdge, word0Of_qBlock1, hdr]
  have hfld : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (idx % 128) + 2 ^ 28 * (j % 16)) / 2 ^ 28 % 16 = j := by
    omega
  simp only [show ((3 : Nat) == 1) = false by decide, show ((3 : Nat) == 3) = true by decide,
    ↓reduceIte, hfld, stepWide]
  by_cases he : j % 2 = 0
  · simp [he, show (j + 1) % 2 = 1 by omega]
  · simp [he, show ¬ (j + 1) % 2 = 1 by omega]

open private header_nat from ShrincsGolfCandidate.V3.SecBlindGame in
theorem guard_width (ri ow lf : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) (hj : j < 16) :
    wideOutput (chainRequest (w0BgsGuard ri ow lf) tree j x) = stepWide (j + 1) := by
  change wideOutput (reqBgsGuard ri ow lf j tree x) = stepWide (j + 1)
  have hri : ri % 16 < 16 := Nat.mod_lt _ (by decide)
  have how : ow % 64 < 64 := Nat.mod_lt _ (by decide)
  have hlf : lf % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdr : (w0BgsGuard ri ow lf j).toNat =
      4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) + 2 ^ 24 * (j % 16) :=
    header_nat _ (by omega)
  rw [wideOutput, kindOf_reqBgsGuard, reqBgsGuard, word0Of_qBlock1, hdr]
  have hfld : (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) + 2 ^ 24 * (j % 16)) / 2 ^ 24 % 16 = j := by
    omega
  simp only [show ((1 : Nat) == 1) = true by decide, ↓reduceIte, hfld, stepWide]
  by_cases he : j % 2 = 0
  · simp [he, show (j + 1) % 2 = 1 by omega]
  · simp [he, show ¬ (j + 1) % 2 = 1 by omega]

open private owner_branch div_pow_succ bgsDepth_six bgsDepth_five bgsCAt_six bgsCAt_five from ShrincsGolfCandidate.V3.Extraction
open private bgs6Guard129_sign bgs6Edge129_sign bgs5Guard129_sign bgs5Edge129_sign from ShrincsGolfCandidate.V3.LongSpec

theorem bgs_level_extract6_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (hlf : lf < 64) (cw : Fin 6804) (sg : BgsRound6Sig) (leaf : Node129) (k : Fin 6)
    (clear : ClearAtWidth h (bgsLevelChecks6 h sk tree ri ow lf cw sg
      (bgsVerifyClimbEdge6F h tree ri ow lf cw sg leaf k.val) k))
    (eq : bgsVerifyClimbEdge6F h tree ri ow lf cw sg leaf (k.val + 1) =
      bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - (k.val + 1))
        (lf / 2 ^ (k.val + 1))) :
    bgsVerifyClimbEdge6F h tree ri ow lf cw sg leaf k.val =
      bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - k.val) (lf / 2 ^ k.val) ∧
    bgs6Edge129 cw sg k = bgs6Edge129 cw (bgsSignRound6F h sk tree ri ow lf cw) k := by
  let d := 5 - k.val
  let c := bgsC6 ⟨d, by omega⟩
  let e := unrankCw6 cw ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (d + 1)
  let cur := bgsVerifyClimbEdge6F h tree ri ow lf cw sg leaf k.val
  let pathReq := chainRequest (w0BgsEdge ri.val ow d i) tree
  let sibReq := chainRequest (w0BgsEdge ri.val ow d sib) tree
  let sibStart := chain h sibReq (raw sib) 0 (c - e)
  let hdr := w0BgsMerge ri.val ow d (i / 2)
  have hec : e ≤ c := unrankCw6_bounds _ _
  have hc16 : c < 16 := by
    have : ∀ x : Fin 7, bgsC6 x < 16 := by intro x; fin_cases x <;> decide
    exact this ⟨d, by omega⟩
  have hk := k.isLt
  have hri16 : ri.val < 16 := ri.isLt.trans (by decide)
  have hd8 : d < 8 := by omega
  have hp64 : i / 2 < 64 := by
    have hi64 : i < 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlf
    omega
  have hc : (if ri.val ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs6Edge129 cw sg k) (c - e) e))))
      else node128To129 (loNode (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs6Edge129 cw sg k) (c - e) e)))))) =
      (if ri.val ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))
      else node128To129 (loNode (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c)))))) := by
    have left : bgsVerifyClimbEdge6F h tree ri ow lf cw sg leaf (k.val + 1) =
        if ri.val ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
          loNode129 (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs6Edge129 cw sg k) (c - e) e))))
        else node128To129 (loNode (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs6Edge129 cw sg k) (c - e) e))))) := by
      rw [bgsVerifyClimbEdge6F, dif_pos hk]
      dsimp only
      rw [ordered_pair]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      rfl
    have right : bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)) =
        if ri.val ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
          loNode129 (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))
        else node128To129 (loNode (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))) := by
      rw [show 6 - (k.val + 1) = d by dsimp [d]; omega, div_pow_succ]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      have depth : d < bgsDepth ri.val := by rw [bgsDepth_six ri]; dsimp [d]; omega
      have branch := owner_branch h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) d i depth
      have cap : bgsCAt ri.val d = c := bgsCAt_six ri ⟨d, by dsimp [d]; omega⟩
      rw [cap] at branch
      exact branch
    exact left.symm.trans (eq.trans right)
  obtain ⟨pathEq, sibEq⟩ := bgsMerge_collision h ri.val ow d (i / 2) i hri16 hd8 hp64 tree _ _ _ _ _ clear hc
  have tail : ClearAtWidth h (chainChecks h pathReq cur (raw i) 0 c ++
      chainChecks h sibReq (bgs6Edge129 cw sg k) sibStart (c - e) e) := clear.mono (fun _ hp => List.mem_cons_of_mem _ hp)
  have pathNode := chain_extract_atWidth h _ tree cur (raw i) 0 c
    (fun j x hj => edge_width ri.val ow d i tree j x (by omega)) tail.append.1 pathEq
  have sibFull : chain h sibReq sibStart (c - e) e = chain h sibReq (raw sib) 0 c := by
    simpa only [sibStart, Nat.zero_add, Nat.sub_add_cancel hec] using
      chain_add h sibReq (raw sib) 0 (c - e) e
  have sibNode := chain_extract_atWidth h _ tree (bgs6Edge129 cw sg k) sibStart (c - e) e
    (fun j x hj => edge_width ri.val ow d sib tree j x (by omega)) tail.append.2
    (sibEq.trans sibFull.symm)
  constructor
  · simpa only [raw, d, show 5 - k.val + 1 = 6 - k.val by omega] using pathNode
  · unfold sibStart sibReq at sibNode
    rw [edge_chain] at sibNode
    rw [sibNode, bgs6Edge129_sign]

theorem bgs_level_extract5_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (hlf : lf < 32) (cw : Fin 3404) (sg : BgsRound5Sig) (leaf : Node129) (k : Fin 5)
    (clear : ClearAtWidth h (bgsLevelChecks5 h sk tree ow lf cw sg
      (bgsVerifyClimbEdge5F h tree ow lf cw sg leaf k.val) k))
    (eq : bgsVerifyClimbEdge5F h tree ow lf cw sg leaf (k.val + 1) =
      bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - (k.val + 1))
        (lf / 2 ^ (k.val + 1))) :
    bgsVerifyClimbEdge5F h tree ow lf cw sg leaf k.val =
      bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - k.val) (lf / 2 ^ k.val) ∧
    bgs5Edge129 cw sg k = bgs5Edge129 cw (bgsSignRound5F h sk tree ow lf cw) k := by
  let d := 4 - k.val
  let c := bgsC5 ⟨d, by omega⟩
  let e := unrankCw5 cw ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (d + 1)
  let cur := bgsVerifyClimbEdge5F h tree ow lf cw sg leaf k.val
  let pathReq := chainRequest (w0BgsEdge 7 ow d i) tree
  let sibReq := chainRequest (w0BgsEdge 7 ow d sib) tree
  let sibStart := chain h sibReq (raw sib) 0 (c - e)
  let hdr := w0BgsMerge 7 ow d (i / 2)
  have hec : e ≤ c := unrankCw5_bounds _ _
  have hc16 : c < 16 := by
    have : ∀ x : Fin 6, bgsC5 x < 16 := by intro x; fin_cases x <;> decide
    exact this ⟨d, by omega⟩
  have hk := k.isLt
  have hd8 : d < 8 := by omega
  have hp64 : i / 2 < 64 := by
    have hi32 : i < 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlf
    omega
  have hc : (if (7 : Nat) ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs5Edge129 cw sg k) (c - e) e))))
      else node128To129 (loNode (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs5Edge129 cw sg k) (c - e) e)))))) =
      (if (7 : Nat) ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))
      else node128To129 (loNode (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c)))))) := by
    have left : bgsVerifyClimbEdge5F h tree ow lf cw sg leaf (k.val + 1) =
        if (7 : Nat) ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
          loNode129 (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs5Edge129 cw sg k) (c - e) e))))
        else node128To129 (loNode (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq cur 0 c) (chain h sibReq (bgs5Edge129 cw sg k) (c - e) e))))) := by
      rw [bgsVerifyClimbEdge5F, dif_pos hk]
      dsimp only
      rw [ordered_pair]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      rfl
    have right : bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)) =
        if (7 : Nat) ≠ 0 ∧ d = 0 ∧ i / 2 = 0 then
          loNode129 (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))
        else node128To129 (loNode (h (mergeRequest129 hdr tree
            (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))) := by
      rw [show 5 - (k.val + 1) = d by dsimp [d]; omega, div_pow_succ]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      have depth : d < bgsDepth 7 := by rw [bgsDepth_five]; dsimp [d]; omega
      have branch := owner_branch h sk tree 7 ow (bgsNextRootsF h sk tree 7) d i depth
      have cap : bgsCAt 7 d = c := bgsCAt_five ⟨d, by dsimp [d]; omega⟩
      rw [cap] at branch
      exact branch
    exact left.symm.trans (eq.trans right)
  obtain ⟨pathEq, sibEq⟩ := bgsMerge_collision h 7 ow d (i / 2) i (by decide) hd8 hp64 tree _ _ _ _ _ clear hc
  have tail : ClearAtWidth h (chainChecks h pathReq cur (raw i) 0 c ++
      chainChecks h sibReq (bgs5Edge129 cw sg k) sibStart (c - e) e) := clear.mono (fun _ hp => List.mem_cons_of_mem _ hp)
  have pathNode := chain_extract_atWidth h _ tree cur (raw i) 0 c
    (fun j x hj => edge_width 7 ow d i tree j x (by omega)) tail.append.1 pathEq
  have sibFull : chain h sibReq sibStart (c - e) e = chain h sibReq (raw sib) 0 c := by
    simpa only [sibStart, Nat.zero_add, Nat.sub_add_cancel hec] using
      chain_add h sibReq (raw sib) 0 (c - e) e
  have sibNode := chain_extract_atWidth h _ tree (bgs5Edge129 cw sg k) sibStart (c - e) e
    (fun j x hj => edge_width 7 ow d sib tree j x (by omega)) tail.append.2
    (sibEq.trans sibFull.symm)
  constructor
  · simpa only [raw, d, show 4 - k.val + 1 = 5 - k.val by omega] using pathNode
  · unfold sibStart sibReq at sibNode
    rw [edge_chain] at sibNode
    rw [sibNode, bgs5Edge129_sign]

open private owner_leaf pairs129_eq bgs_rounds_step6 from ShrincsGolfCandidate.V3.Extraction

theorem bgs_round_extract6_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 6804) (sg : BgsRound6Sig) (child : Node129) (hf : lf < 64)
    (hcan : sg.hi.toNat < 2 ^ wideTotal (bgs6SlotWide cw))
    (clear : ClearAtWidth h (bgsRoundChecks6 h sk tree ri ow lf cw sg child))
    (eq : bgsVerifyRound6F h tree ri ow lf cw sg child = bgsRoundRootF h sk tree ri.val ow) :
    sg = bgsSignRound6F h sk tree ri ow lf cw ∧ child = bgsNextRootsF h sk tree ri.val lf := by
  let e := unrankCw6 cw ⟨6, by decide⟩
  let req := chainRequest (w0BgsGuard ri.val ow lf) tree
  let start := bgsSkLeafF h sk tree ri.val ow lf
  let honest := chain h req start 0 (11 - e)
  let leaf := reqBgsLeaf ri.val ow lf tree (chain h req (bgs6Guard129 cw sg) (11 - e) e) child
  let leaf' := reqBgsLeaf ri.val ow lf tree (chain h req start 0 11) (bgsNextRootsF h sk tree ri.val lf)
  let climb := bgsVerifyClimbEdge6F h tree ri ow lf cw sg (node128To129 (loNode (h leaf)))
  let raw := bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val)
  let target := bgsSignRound6F h sk tree ri ow lf cw
  have descent : ∀ k ≤ 6, climb k = raw (6 - k) (lf / 2 ^ k) →
      node128To129 (loNode (h leaf)) = raw 6 lf ∧
        ∀ j : Fin 6, j.val < k → bgs6Edge129 cw sg j = bgs6Edge129 cw target j := by
    intro k
    induction k with
    | zero =>
      intro _ he
      simp only [climb, bgsVerifyClimbEdge6F, Nat.sub_zero, pow_zero, Nat.div_one] at he
      exact ⟨he, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      intro hk he
      let j : Fin 6 := ⟨k, by omega⟩
      have level : ClearAtWidth h (bgsLevelChecks6 h sk tree ri ow lf cw sg (climb k) j) :=
        clear.mono (by
          intro p hp
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hp⟩)))
      obtain ⟨prev, sibling⟩ := bgs_level_extract6_atWidth h sk tree ri ow lf hf cw sg
        (node128To129 (loNode (h leaf))) j level he
      obtain ⟨h0, ha⟩ := ih (by omega) prev
      refine ⟨h0, fun u hu => ?_⟩
      by_cases hh : u = j
      · subst u; exact sibling
      · exact ha u (by have hn : u.val ≠ k := fun he => hh (Fin.ext he); omega)
  have hf' : lf / 2 ^ 6 = 0 := Nat.div_eq_of_lt hf
  have root : climb 6 = raw (6 - 6) (lf / 2 ^ 6) := by
    rw [hf', Nat.sub_self]
    rw [bgsRoundRootF_eq] at eq
    unfold climb leaf req
    rw [guard_chain]
    exact eq
  obtain ⟨bottom, edgeEq⟩ := descent 6 le_rfl root
  have leafEq : loNode (h leaf) = loNode (h leaf') := by
    unfold leaf' req
    rw [guard_chain]
    have dep : bgsDepth ri.val = 6 := bgsDepth_six ri
    have cap : bgsCAt ri.val (bgsDepth ri.val) = 11 := by
      rw [dep]
      exact bgsCAt_six ri ⟨6, by decide⟩
    have canonical := owner_leaf h sk tree ri.val ow lf (bgsNextRootsF h sk tree ri.val)
    rw [cap, dep] at canonical
    exact congrArg node129To128 (bottom.trans canonical)
  have leafReq : leaf = leaf' := clear _ (List.mem_cons_self ..) (by
    rw [show wideOutput _ = false by simp [wideOutput, kindOf_reqBgsLeaf]]
    simpa only [Bool.false_eq_true, ↓reduceIte] using leafEq)
  have hp := pairs129_eq (p := (_, child)) (q := (_, bgsNextRootsF h sk tree ri.val lf))
    (hdr := w0BgsLeaf ri.val ow lf) (tree := tree) leafReq
  have he : e ≤ 11 := unrankCw6_bounds cw ⟨6, by decide⟩
  have hfull : chain h req honest (11 - e) e = chain h req start 0 11 := by
    simpa only [honest, Nat.zero_add, Nat.sub_add_cancel he] using chain_add h req start 0 (11 - e) e
  have guardClear : ClearAtWidth h (chainChecks h req (bgs6Guard129 cw sg) honest (11 - e) e) :=
    clear.mono (fun _ hm => List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hg := chain_extract_atWidth h _ tree (bgs6Guard129 cw sg) honest (11 - e) e
    (fun j x hj => guard_width ri.val ow lf tree j x (by omega)) guardClear ((congrArg Prod.fst hp).trans hfull.symm)
  have hgTarget : bgs6Guard129 cw sg = bgs6Guard129 cw target := by
    rw [hg, bgs6Guard129_sign]
    unfold honest req
    rw [guard_chain]
  have hguard : sg.guard = target.guard := congrArg node129To128 hgTarget
  have hedges : sg.edges = target.edges := funext fun j => congrArg node129To128 (edgeEq j j.isLt)
  have hhi : sg.hi = target.hi := by
    apply packed_eq_of_unpacked_eq (bgs6SlotWide cw) sg.hi target.hi hcan
      (packWideBits_lt (bgs6SlotWide cw) _ (wideTotal_bgs6SlotWide cw))
    intro i _
    match i with
    | ⟨0, _⟩ => exact congrArg (fun n : Node129 => n.2.2) hgTarget
    | ⟨k + 1, hk⟩ => exact congrArg (fun n : Node129 => n.2.2) (edgeEq ⟨k, by omega⟩ (by omega))
  refine ⟨?_, congrArg Prod.snd hp⟩
  cases sg; cases target
  dsimp only at hguard hedges hhi
  subst hguard; subst hedges; subst hhi; rfl

theorem bgs_round_extract5_atWidth (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3404) (sg : BgsRound5Sig) (child : Node129) (hf : lf < 32)
    (hcan : sg.hi.toNat < 2 ^ wideTotal (bgs5SlotWide cw))
    (clear : ClearAtWidth h (bgsRoundChecks5 h sk tree ow lf cw sg child))
    (eq : bgsVerifyRound5F h tree ow lf cw sg child = bgsRoundRootF h sk tree 7 ow) :
    sg = bgsSignRound5F h sk tree ow lf cw ∧ child = bgsNextRootsF h sk tree 7 lf := by
  let e := unrankCw5 cw ⟨5, by decide⟩
  let req := chainRequest (w0BgsGuard 7 ow lf) tree
  let start := bgsSkLeafF h sk tree 7 ow lf
  let honest := chain h req start 0 (13 - e)
  let leaf := reqBgsLeaf 7 ow lf tree (chain h req (bgs5Guard129 cw sg) (13 - e) e) child
  let leaf' := reqBgsLeaf 7 ow lf tree (chain h req start 0 13) (bgsNextRootsF h sk tree 7 lf)
  let climb := bgsVerifyClimbEdge5F h tree ow lf cw sg (node128To129 (loNode (h leaf)))
  let raw := bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7)
  let target := bgsSignRound5F h sk tree ow lf cw
  have descent : ∀ k ≤ 5, climb k = raw (5 - k) (lf / 2 ^ k) →
      node128To129 (loNode (h leaf)) = raw 5 lf ∧
        ∀ j : Fin 5, j.val < k → bgs5Edge129 cw sg j = bgs5Edge129 cw target j := by
    intro k
    induction k with
    | zero =>
      intro _ he
      simp only [climb, bgsVerifyClimbEdge5F, Nat.sub_zero, pow_zero, Nat.div_one] at he
      exact ⟨he, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      intro hk he
      let j : Fin 5 := ⟨k, by omega⟩
      have level : ClearAtWidth h (bgsLevelChecks5 h sk tree ow lf cw sg (climb k) j) :=
        clear.mono (by
          intro p hp
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hp⟩)))
      obtain ⟨prev, sibling⟩ := bgs_level_extract5_atWidth h sk tree ow lf hf cw sg
        (node128To129 (loNode (h leaf))) j level he
      obtain ⟨h0, ha⟩ := ih (by omega) prev
      refine ⟨h0, fun u hu => ?_⟩
      by_cases hh : u = j
      · subst u; exact sibling
      · exact ha u (by have hn : u.val ≠ k := fun he => hh (Fin.ext he); omega)
  have hf' : lf / 2 ^ 5 = 0 := Nat.div_eq_of_lt hf
  have root : climb 5 = raw (5 - 5) (lf / 2 ^ 5) := by
    rw [hf', Nat.sub_self]
    rw [bgsRoundRootF_eq] at eq
    unfold climb leaf req
    rw [guard_chain]
    exact eq
  obtain ⟨bottom, edgeEq⟩ := descent 5 le_rfl root
  have leafEq : loNode (h leaf) = loNode (h leaf') := by
    unfold leaf' req
    rw [guard_chain]
    have dep : bgsDepth 7 = 5 := bgsDepth_five
    have cap : bgsCAt 7 (bgsDepth 7) = 13 := by
      rw [dep]
      exact bgsCAt_five ⟨5, by decide⟩
    have canonical := owner_leaf h sk tree 7 ow lf (bgsNextRootsF h sk tree 7)
    rw [cap, dep] at canonical
    exact congrArg node129To128 (bottom.trans canonical)
  have leafReq : leaf = leaf' := clear _ (List.mem_cons_self ..) (by
    rw [show wideOutput _ = false by simp [wideOutput, kindOf_reqBgsLeaf]]
    simpa only [Bool.false_eq_true, ↓reduceIte] using leafEq)
  have hp := pairs129_eq (p := (_, child)) (q := (_, bgsNextRootsF h sk tree 7 lf))
    (hdr := w0BgsLeaf 7 ow lf) (tree := tree) leafReq
  have he : e ≤ 13 := unrankCw5_bounds cw ⟨5, by decide⟩
  have hfull : chain h req honest (13 - e) e = chain h req start 0 13 := by
    simpa only [honest, Nat.zero_add, Nat.sub_add_cancel he] using chain_add h req start 0 (13 - e) e
  have guardClear : ClearAtWidth h (chainChecks h req (bgs5Guard129 cw sg) honest (13 - e) e) :=
    clear.mono (fun _ hm => List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hg := chain_extract_atWidth h _ tree (bgs5Guard129 cw sg) honest (13 - e) e
    (fun j x hj => guard_width 7 ow lf tree j x (by omega)) guardClear ((congrArg Prod.fst hp).trans hfull.symm)
  have hgTarget : bgs5Guard129 cw sg = bgs5Guard129 cw target := by
    rw [hg, bgs5Guard129_sign]
    unfold honest req
    rw [guard_chain]
  have hguard : sg.guard = target.guard := congrArg node129To128 hgTarget
  have hedges : sg.edges = target.edges := funext fun j => congrArg node129To128 (edgeEq j j.isLt)
  have hhi : sg.hi = target.hi := by
    apply packed_eq_of_unpacked_eq (bgs5SlotWide cw) sg.hi target.hi hcan
      (packWideBits_lt (bgs5SlotWide cw) _ (wideTotal_bgs5SlotWide cw))
    intro i _
    match i with
    | ⟨0, _⟩ => exact congrArg (fun n : Node129 => n.2.2) hgTarget
    | ⟨k + 1, hk⟩ => exact congrArg (fun n : Node129 => n.2.2) (edgeEq ⟨k, by omega⟩ (by omega))
  refine ⟨?_, congrArg Prod.snd hp⟩
  cases sg; cases target
  dsimp only at hguard hedges hhi
  subst hguard; subst hedges; subst hhi; rfl

theorem topChecks_narrow (h : Hash) (sk : Node) (tree : BitVec 64) (idx : Nat)
    (uPath : Fin 4 → Node) (r0 : Node) :
    ∀ p ∈ topChecks h sk tree idx uPath r0, wideOutput p.1 = false := by
  intro p hp
  unfold topChecks pathChecks at hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  change wideOutput (reqBgsTopMerge _ _ _ _ _) = false
  simp [wideOutput, kindOf_reqBgsTopMerge]

theorem bgs_extract_atWidth (h : Hash) (sk : Node) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig)
    (hcan : bgsCanonical d bgs6 bgs7 = true)
    (clear : ClearAtWidth h (bgsChecks h sk d uPath bgs6 bgs7))
    (eq : bgsVerifyF h d uPath bgs6 bgs7 = bgsRootF h sk (bgsTree d)) :
    uPath = bgsSignUPathF h sk (bgsTree d) d.uIdx.val ∧
      bgs6 = honestRound6 h sk d ∧ bgs7 = honestRound5 h sk d := by
  have hcan6 : ∀ ri : Fin 7, (bgs6 ri).hi.toNat < 2 ^ wideTotal (bgs6SlotWide (d.cws6 ri)) := by
    unfold bgsCanonical at hcan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
    intro ri
    exact hcan.1 ri
  have hcan5 : bgs7.hi.toNat < 2 ^ wideTotal (bgs5SlotWide d.cw7) := by
    unfold bgsCanonical at hcan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
    exact hcan.2
  let tree := bgsTree d
  let v := bgsVerifyRoundsF h d bgs6 bgs7
  obtain ⟨first, hu⟩ := top_extract h sk tree d.uIdx.val uPath (node129To128 (v 8))
    d.uIdx.isLt (clear.append.1.narrow (topChecks_narrow h sk tree d.uIdx.val uPath (node129To128 (v 8)))) eq
  have descend (k : Nat) (hk : k < 8) :
      v (k + 1) = bgsRoundRootF h sk tree (7 - k)
        (if hp : 0 < k then roundOwner d ⟨7 - k, by omega⟩ else (d.leaves6 6).val) →
      (∀ j : Fin 7, 7 - k ≤ j.val → bgs6 j = honestRound6 h sk d j) ∧
        bgs7 = honestRound5 h sk d := by
    induction k with
    | zero =>
      intro he
      have root : bgsVerifyRound5F h tree (d.leaves6 6).val
          d.leaf7.val d.cw7 bgs7 (v 0) = bgsRoundRootF h sk tree 7 (d.leaves6 6).val := he
      exact ⟨fun j hj => (Nat.not_le_of_lt j.isLt hj).elim,
        (bgs_round_extract5_atWidth h sk tree (d.leaves6 6).val d.leaf7.val d.cw7 bgs7 (v 0)
          d.leaf7.isLt hcan5 clear.append.2.append.1 root).1⟩
    | succ k ih =>
      intro he
      let i : Fin 7 := ⟨7 - (k + 1), by omega⟩
      have back : 7 - i.val = k + 1 := by dsimp [i]; omega
      have cs : ClearAtWidth h (bgsRoundChecks6 h sk tree i (roundOwner d i)
          (d.leaves6 i).val (d.cws6 i) (bgs6 i) (v (k + 1))) :=
        clear.append.2.append.2.mono (by
          intro p hp
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by rw [back]; exact hp⟩)
      change bgsVerifyRoundsF h d bgs6 bgs7 (k + 1 + 1) = _ at he
      rw [bgs_rounds_step6 h d bgs6 bgs7 _ (by omega) hk, dif_pos (by omega : 0 < k + 1)] at he
      obtain ⟨sg, child⟩ := bgs_round_extract6_atWidth h sk tree i (roundOwner d i)
        (d.leaves6 i).val (d.cws6 i) (bgs6 i) (v (k + 1)) (d.leaves6 i).isLt (hcan6 i) cs he
      have next : i.val + 1 = 7 - k := by dsimp [i]; omega
      have owner :
          (if hp : 0 < k then roundOwner d ⟨7 - k, by omega⟩ else (d.leaves6 6).val) =
            (d.leaves6 i).val := by
        by_cases hp : 0 < k
        · rw [dif_pos hp, roundOwner, dif_neg (by dsimp only; omega)]
          rfl
        · have hz : k = 0 := by omega
          subst k
          rfl
      rw [bgsNextRootsF, if_pos i.isLt, next, ← owner] at child
      obtain ⟨rest, last⟩ := ih (by omega) child
      refine ⟨fun j hj => ?_, last⟩
      by_cases same : j = i
      · exact same ▸ sg
      · apply rest
        have different : j.val ≠ i.val := fun e => same (Fin.ext e)
        dsimp only [i] at different
        omega
  have hv8_top : (v 8).2.2 = 0#1 := by
    have hstep := bgs_rounds_step6 h d bgs6 bgs7 7 (by decide) (by decide)
    change (bgsVerifyRoundsF h d bgs6 bgs7 (7 + 1)).2.2 = 0#1
    rw [hstep]
    unfold bgsVerifyRound6F bgsVerifyClimbEdge6F
    simp
    rfl
  have hr0_top : (bgsRoundRootF h sk tree 0 (roundOwner d ⟨0, by decide⟩)).2.2 = 0#1 := by
    rw [bgsRoundRootF_eq, bgsOwnerNodeF]
    simp [bgsDepth]
    rfl
  have root : v (7 + 1) =
      bgsRoundRootF h sk tree (7 - 7)
        (if hp : 0 < 7 then roundOwner d ⟨7 - 7, by decide⟩ else (d.leaves6 6).val) := by
    have h12 : (v 8).1 = (bgsRoundRootF h sk tree 0 (roundOwner d ⟨0, by decide⟩)).1 ∧
        (v 8).2.1 = (bgsRoundRootF h sk tree 0 (roundOwner d ⟨0, by decide⟩)).2.1 :=
      Prod.mk.inj first
    exact Prod.ext h12.1 (Prod.ext h12.2 (hv8_top.trans hr0_top.symm))
  obtain ⟨all, last⟩ := descend 7 (by decide) root
  exact ⟨hu, funext fun j => all j (Nat.zero_le _), last⟩

open private wots_pos_chain wots_digest_input from ShrincsGolfCandidate.V3.Extraction in
theorem ht_layer_extract_atWidth (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : Node) (within : t < HT_TOTAL_TREES)
    (ok : v3VerifyHtLayerF h t l s claim = some (xmssRootF h sk l (htTreeAddr t l)))
    (clear : ClearAtWidth h (htLayerChecks h sk t l s claim))
    (exposed : WotsExposed h t l s claim canonical)
    (binding : WotsDigestBinding h t l s claim canonical) :
    claim = canonical ∧
      v3SignHtLayerF h sk t l canonical = some (s, xmssRootF h sk l (htTreeAddr t l)) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  obtain ⟨acceptAns, hcan, auth, chains⟩ := wots_chain_fields_atWidth h sk t l s claim within clear ok
  have accept : wotsAccept l dig.1 dig.2 = true := by
    simp only [wotsAnswer, Bool.and_eq_true] at acceptAns
    exact acceptAns.2
  obtain ⟨c, hc⟩ := wots_pos_chain l dig accept
  obtain ⟨ctr, found, _⟩ := exposed c hc
  let honest := wotsDigestNode h l lf ctr tree canonical
  have fo := findCtrAux_some _ _ _ _ found
  have acceptedAns : wotsAnswer l (h (reqWotsDigest l.val lf ctr tree canonical)) = true := fo.2.2.1
  have accepted : wotsAccept l honest.1 honest.2 = true := by
    simp only [wotsAnswer, Bool.and_eq_true] at acceptedAns
    exact acceptedAns.2
  have hle (j : Fin (htL l)) :
      extractDigit l honest.1 honest.2 j ≤ extractDigit l dig.1 dig.2 j := by
    by_cases hj : extractDigit l dig.1 dig.2 j < htW l - 1
    · obtain ⟨ctr', found', h⟩ := exposed j hj
      rw [found, Option.some.injEq] at found'
      subst ctr'
      exact h
    · exact (extractDigit_le_w_sub_one l honest.1 honest.2 j).trans (Nat.le_of_not_gt hj)
  have hw : honest = dig := by
    obtain ⟨lo, hi⟩ := wots_incomparable l accepted accept hle
    exact Prod.ext lo hi
  have hctr : ctr < 2 ^ 25 := Nat.lt_of_lt_of_le fo.2.1 (by fin_cases l <;> decide : 0 + (htGm l + 1) ≤ 2 ^ 25)
  have shr : 2 ^ htCtrBits l ≤ 2 ^ 25 := by fin_cases l <;> decide
  have ⟨hc', hclaim⟩ := wots_digest_input (binding ctr found acceptAns hw.symm)
    (s.ctr.isLt.trans_le shr) hctr
  refine ⟨hclaim, ?_⟩
  unfold v3SignHtLayerF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  change (findWotsCtrF h l lf tree canonical >>= _) = _
  rw [found]
  have hctrEq : BitVec.ofNat (htCtrBits l) ctr = s.ctr := by
    rw [← hc']
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.ctr.isLt]
  let w129 : Fin (htL l) → Node129 := fun j =>
    chainNode h sk l lf tree j (extractDigit l honest.1 honest.2 j)
  let target : HtLayerSig l := {
    wots := fun j => node129To128 (w129 j)
    auth := xmssAuthF h sk l tree lf
    hi   := packWideBits (htMaxOdd l) (wotsSlotWide l honest.1 honest.2) (fun j => (w129 j).2.2)
    ctr  := BitVec.ofNat (htCtrBits l) ctr }
  change some (target, xmssRootF h sk l tree) = some (s, xmssRootF h sk l tree)
  have hchain (j : Fin (htL l)) : wotsSig129 l honest.1 honest.2 s j = w129 j := by
    dsimp only [w129]; rw [hw]; exact chains j
  have hwots : target.wots = s.wots := funext fun j => (congrArg node129To128 (hchain j)).symm
  have hhi : target.hi = s.hi := by
    symm
    apply packed_eq_of_unpacked_eq (wotsSlotWide l honest.1 honest.2) s.hi target.hi
      (hw ▸ hcan)
      (packWideBits_lt (wotsSlotWide l honest.1 honest.2) _ (wideTotal_wotsSlotWide_le l honest.1 honest.2 accepted))
    intro j hwide
    have htop := congrArg (fun n : Node129 => n.2.2) (hchain j)
    change unpackWideBit (wotsSlotWide l honest.1 honest.2) s.hi j = (w129 j).2.2 at htop
    rw [htop, unpackWideBit_packWideBits (wotsSlotWide l honest.1 honest.2) _
      (wideTotal_wotsSlotWide_le l honest.1 honest.2 accepted) j hwide]
  have fields : target = s := by
    cases s
    simp only [target, HtLayerSig.mk.injEq] at hwots hhi ⊢
    exact ⟨hwots, auth.symm, hhi, hctrEq⟩
  rw [fields]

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

theorem accepted_fields_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (audit : VerificationAuditAtWidth h sk msg s) :
    let d := decipher h msg s
    s.uPath = bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uIdx.val ∧
    s.bgs6 = honestRound6 h (skSeedOf sk) d ∧
    s.bgs7 = honestRound5 h (skSeedOf sk) d ∧
    ∀ l, v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l (htInput h (skSeedOf sk) d l) =
      some (s.ht l, htRoot h (skSeedOf sk) d l) := by
  let d := decipher h msg s
  let ss := skSeedOf sk
  let b := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  let root := htRoot h ss d
  let input := htInput h ss d
  obtain ⟨_, hcan, a, x, c, path⟩ := verification_path h sk msg s accept
  obtain ⟨a0, a1, a2, a3⟩ := audit.layers a x c path
  obtain ⟨ha, hx, hc, top⟩ := path
  have htop : unpackNode16 (v3KeygenF h sk) = root 3 := by
    unfold v3KeygenF root htRoot
    rw [unpackNode16_packNode16, ht_top_tree]
    rfl
  have pull (l : Fin 4) (q : Node) (prec : LayerAuditAtWidth h ss d l (s.ht l) q)
      (step : v3VerifyHtLayerF h d.treeIdx.val l (s.ht l) q = some (root l)) :
      q = input l ∧ v3SignHtLayerF h ss d.treeIdx.val l (input l) = some (s.ht l, root l) :=
    ht_layer_extract_atWidth h ss d.treeIdx.val l (s.ht l) q (input l) d.treeIdx.isLt step
      prec.clear prec.exposed prec.binding
  rw [htop] at top
  obtain ⟨ec, s3⟩ := pull 3 c a3 top
  change c = root 2 at ec
  rw [ec] at hc
  obtain ⟨ex, s2⟩ := pull 2 x a2 hc
  change x = root 1 at ex
  rw [ex] at hx
  obtain ⟨ea, s1⟩ := pull 1 a a1 hx
  change a = root 0 at ea
  rw [ea] at ha
  obtain ⟨eb, s0⟩ := pull 0 b a0 ha
  obtain ⟨u, rounds6, round7⟩ := bgs_extract_atWidth h ss d s.uPath s.bgs6 s.bgs7 hcan audit.bgs eb
  refine ⟨u, rounds6, round7, fun l => ?_⟩
  fin_cases l
  · exact s0
  · exact s1
  · exact s2
  · exact s3

theorem signing_of_extracted_fields_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (audit : VerificationAuditAtWidth h sk msg s)
    (rand : s.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)))
    (counter : findFtsCtrF h s.rand msg = some s.ctrFts.toNat) :
    v3SignStructF h sk msg = some s := by
  let d := decipher h msg s
  let ss := skSeedOf sk
  let root := htRoot h ss d
  let input := htInput h ss d
  obtain ⟨u, rounds6, round7, layers⟩ := accepted_fields_atWidth h sk msg s accept audit
  unfold v3SignStructF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← rand, counter]
  dsimp only
  change ((v3SignHtLayerF h ss d.treeIdx.val 0 (input 0)).bind fun
    | (l0, r0) => (v3SignHtLayerF h ss d.treeIdx.val 1 r0).bind fun
      | (l1, r1) => (v3SignHtLayerF h ss d.treeIdx.val 2 r1).bind fun
        | (l2, r2) => (v3SignHtLayerF h ss d.treeIdx.val 3 r2).bind fun
          | (l3, _) => some ({
              rand := s.rand
              uPath := bgsSignUPathF h ss (bgsTree d) d.uIdx.val
              bgs6 := honestRound6 h ss d
              bgs7 := honestRound5 h ss d
              ht := fun l => match l with
                | ⟨0, _⟩ => l0
                | ⟨1, _⟩ => l1
                | ⟨2, _⟩ => l2
                | ⟨3, _⟩ => l3
              ctrFts := BitVec.ofNat 26 s.ctrFts.toNat } : Sig)) = some s
  have l0 := layers 0
  have l1 := layers 1
  have l2 := layers 2
  have l3 := layers 3
  change v3SignHtLayerF h ss d.treeIdx.val 0 (input 0) = some (s.ht 0, root 0) at l0
  change v3SignHtLayerF h ss d.treeIdx.val 1 (root 0) = some (s.ht 1, root 1) at l1
  change v3SignHtLayerF h ss d.treeIdx.val 2 (root 1) = some (s.ht 2, root 2) at l2
  change v3SignHtLayerF h ss d.treeIdx.val 3 (root 2) = some (s.ht 3, root 3) at l3
  rw [l0]
  simp only [Option.bind]
  rw [l1]
  simp only
  rw [l2]
  simp only
  rw [l3]
  simp only
  have hctr : BitVec.ofNat 26 s.ctrFts.toNat = s.ctrFts := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.ctrFts.isLt]
  have htEq : (fun l : Fin 4 => match l with
    | ⟨0, _⟩ => s.ht 0
    | ⟨1, _⟩ => s.ht 1
    | ⟨2, _⟩ => s.ht 2
    | ⟨3, _⟩ => s.ht 3) = s.ht := by
    funext l
    fin_cases l <;> rfl
  change some (⟨s.rand, _, _, _, _, _⟩ : Sig) = some s
  rw [← u, ← rounds6, ← round7, htEq, hctr]

theorem fresh_hmsg_unprogrammed_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (wire : Bytes 2935)
    (s : Sig) (rep : encodeSig s = wire)
    (log : SigningLog Images.expandedSubmission.sizes)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (audit : VerificationAuditAtWidth h sk msg s)
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructF h sk e.1).map encodeSig) :
    ¬ ∃ e ∈ log, ∃ ctr,
      let r := saltNode (h (reqPrfMsg (skPrfOf sk) e.1))
      PrefixContains h r e.1 ctr ∧
        reqHMsg ctr r e.1 = reqHMsg s.ctrFts.toNat s.rand msg := by
  intro hit
  obtain ⟨e, he, ctr, within, hq⟩ := hit
  let r := saltNode (h (reqPrfMsg (skPrfOf sk) e.1))
  have fields := hMsg_input_injective hq
  have hm : e.1 = msg := fields.2.2
  have hr : r = s.rand := fields.2.1
  have hc : ctr = s.ctrFts.toNat := by
    have counters := fields.1
    change ctr % 2 ^ 26 = s.ctrFts.toNat % 2 ^ 26 at counters
    have small : s.ctrFts.toNat < 2 ^ 26 := s.ctrFts.isLt
    have hct : ctr < 2 ^ 26 := within.1.trans_le (by decide : BGS_GM + 1 ≤ 2 ^ 26)
    rw [Nat.mod_eq_of_lt hct, Nat.mod_eq_of_lt small] at counters
    exact counters
  have hp : PrefixContains h s.rand msg s.ctrFts.toNat := by
    rw [← hc, ← hm, ← hr]
    exact within
  have cr := accepted_prefix_counter h s.rand msg s.ctrFts.toNat hp
    (verification_path h sk msg s accept).1
  have rand : s.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := by
    rw [← hm]
    exact hr.symm
  have hs := signing_of_extracted_fields_atWidth h sk msg s accept audit rand cr
  have entry := logged e he
  rw [hm, hs] at entry
  have hw : e.2 = some (encodeSig s) := entry
  exact fresh ⟨e, he, hm, hw.trans (congrArg some rep)⟩

theorem terminal_clear_atWidth (base : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes 2935) (s : Sig) (rep : encodeSig s = wire) (log : GameLog) (state : SecAdvance.State) (history : List HMsgDecoded)
    (coherent : SecAdvance.Coherent state) (certified : CertifiedDigestCache history state)
    (accept : v3VerifyStructF (signedHash base sk state) msg
      (v3KeygenF (signedHash base sk state) sk) s = true)
    (audit : VerificationAuditAtWidth (signedHash base sk state) sk msg s)
    (exposure : let h := signedHash base sk state
      Extraction.BgsExposureAudit h (skSeedOf sk) history (Extraction.decipher h msg s)
        s)
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructF (signedHash base sk state) sk e.1).map encodeSig)
    (attempt : ∀ m r, state.signed m = some r → ∃ e ∈ log, e.1 = m)
    (cached : let q := reqHMsg s.ctrFts.toNat s.rand msg
      state.cache q = some ((signedHash base sk state) q)) : False := by
  let h := signedHash base sk state
  let q := reqHMsg s.ctrFts.toNat s.rand msg
  have covered : CoveredAnswer history (h q) :=
    ⟨(Extraction.verification_path h sk msg s accept).1,
      Extraction.bgs_covered_of_exposures _ _ _ _ _ exposure⟩
  obtain ⟨m, row, assigned, c, active, addr⟩ := certified q (h q) cached covered
  obtain ⟨e, mem, hm⟩ := attempt m row assigned
  apply fresh_hmsg_unprogrammed_atWidth h sk msg wire s rep log accept audit fresh logged
  refine ⟨e, mem, c.val, ?_⟩
  rw [hm]
  dsimp only [h]
  rw [signedHash_prf base sk state m row assigned]
  refine ⟨⟨c.isLt, ?_⟩, addr⟩
  rw [signedHash_stop base sk state coherent m row assigned]
  exact active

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
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * Security.halfRisk) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment Images.submission Security.publicEntries a (addedQueries a residual)] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [idealExperiment_planted]
  exact transfer.trans (Security.trace_risk_bound_precise p qs Q enough small bounded
    key advance coverage binding hk ha hb hc)

end ShrincsGolfCandidate.V3.SecFinish
