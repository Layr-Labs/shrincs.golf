import ShrincsGolfCandidate.V3.Selective2940History
import ShrincsGolfCandidate.V3.SecFinishWots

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

private theorem layer_seen_mono (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) (out : Option (HtLayerSig l) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support (openLayer d l s)) {a : Address} (seen : s.seen a ≠ none) :
    out.2.2.seen a ≠ none := by
  simp only [openLayer, mem_support_bind_iff] at ran
  obtain ⟨label, _, ⟨found, next⟩, step, rest⟩ := ran
  have kept : next.seen a ≠ none := by
    rw [readWotsGrind_seen _ _ _ _ _ _ step]
    by_cases eq : a = htInputSite d l
    · simp [eq]
    · simpa only [Function.update_of_ne eq] using seen
  cases found with
  | none =>
    rw [mem_support_pure_iff] at rest
    subst out
    exact kept
  | some hit =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
    obtain ⟨record, exposed, rfl⟩ := rest
    exact (exposeSites_present _ _ record exposed a).2 (Or.inr kept)

private theorem sign_seen_mono (row : Row) (s : SecBlindGame.State Address)
    (out : Option (Bytes 2935) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support (openSign row s)) {a : Address} (seen : s.seen a ≠ none) :
    out.2.2.seen a ≠ none := by
  cases stop : SecAdvance.stop row with
  | none =>
    simp only [openSign, stop, mem_support_pure_iff] at ran
    subst out
    exact seen
  | some c =>
    simp only [openSign, stop, mem_support_bind_iff] at ran
    obtain ⟨⟨first, fee0, s0⟩, run0, rest⟩ := ran
    have h0 := layer_seen_mono _ 0 s _ run0 seen
    cases first with
    | none => rw [mem_support_pure_iff] at rest; subst out; exact h0
    | some first =>
      rw [mem_support_bind_iff] at rest
      obtain ⟨⟨second, fee1, s1⟩, run1, rest⟩ := rest
      have h1 := layer_seen_mono _ 1 s0 _ run1 h0
      cases second with
      | none => rw [mem_support_pure_iff] at rest; subst out; exact h1
      | some second =>
        rw [mem_support_bind_iff] at rest
        obtain ⟨⟨third, fee2, s2⟩, run2, rest⟩ := rest
        have h2 := layer_seen_mono _ 2 s1 _ run2 h1
        cases third with
        | none => rw [mem_support_pure_iff] at rest; subst out; exact h2
        | some third =>
          rw [mem_support_bind_iff] at rest
          obtain ⟨⟨fourth, fee3, s3⟩, run3, rest⟩ := rest
          have h3 := layer_seen_mono _ 3 s2 _ run3 h2
          cases fourth with
          | none => rw [mem_support_pure_iff] at rest; subst out; exact h3
          | some fourth =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
            obtain ⟨record, opened, rfl⟩ := rest
            exact (exposeSites_present _ _ record opened a).2 (Or.inr h3)

private def ReadAudit (t : Tables) (s : BlindGameState) : Prop :=
  ∀ q ∈ s.trace,
    (tagOf q = 0 → kindOf q = 9 → s.circuit.cache q ≠ none) ∧
    ∀ f, decode q = some f →
      SecBlindGame.OutputHit t.low q f.site (SecBlindGame.reference decode t.low t.high t.residual q) →
      ∀ p ∈ f.inputs, s.circuit.seen p.1 ≠ none

private theorem fixedStep_reads (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (audit : ReadAudit t s.1)
    (out : Option (GameSpec.Range q) × MonitorState)
    (ran : out ∈ support (executeStep t q s)) (clear : out.2.2.2.1.2 = false) :
    ReadAudit t out.2.1 := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact audit
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          constructor
          · intro zero
            rw [tag] at zero
            cases zero
          · intro f decoded
            have zero := (decoded_public decoded).1
            rw [tag] at zero
            cases zero
        · exact audit p old
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        have support := fixedRuns_support t.low t.residual _ _ x step
        obtain ⟨_, reply, _, _, inspect⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound x step clear
        have preservedCache : CacheExtends s.circuit x.1.2 := by
          rcases request_cache_change t.high q s.circuit x.1 support with same | ⟨empty, changeCache⟩
          · intro p y old
            rwa [same]
          · intro p y old
            have ne : p ≠ q := by rintro rfl; rw [empty] at old; cases old
            rw [changeCache, QueryCache.cacheQuery_of_ne _ _ ne]
            exact old
        intro p mem
        rcases List.mem_cons.mp mem with same | old
        · subst p
          constructor
          · intro zero nine
            rw [run_kindNine t.low t.high t.residual q s.circuit bad zero nine,
              mem_support_pure_iff] at step
            subst x
            cases h : s.circuit.cache q with
            | none => simp only [QueryCache.cacheQuery_self]; exact Option.some_ne_none _
            | some y => simpa only [h] using Option.some_ne_none y
          · intro f decoded hit a member
            obtain ⟨y, visible, _⟩ := SecBlindGame.inspect_seen
              (inspect f decoded (by rw [reply]; exact hit)) a member
            exact request_seen_mono t.high q s.circuit x.1 support a.1 (by rw [visible]; exact Option.some_ne_none _)
        · obtain ⟨cached, exposed⟩ := audit p old
          refine ⟨fun zero nine empty => ?_, fun f decoded hit a member =>
            request_seen_mono t.high q s.circuit x.1 support a.1 (exposed f decoded hit a member)⟩
          cases eq : s.circuit.cache p with
          | none => exact cached zero nine eq
          | some y => exact Option.some_ne_none y ((preservedCache p y eq).symm.trans empty)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      have support := fixedRuns_support t.low t.residual _ _ step opened
      have preservedCache := (openSign_no_new_wots t.low t.residual row.1 s.circuit bad sound step opened).1
      have preserved : ∀ p ∈ s.trace, (tagOf p = 0 → kindOf p = 9 → step.1.2.2.cache p ≠ none) ∧
          ∀ f, decode p = some f →
            SecBlindGame.OutputHit t.low p f.site (SecBlindGame.reference decode t.low t.high t.residual p) →
            ∀ a ∈ f.inputs, step.1.2.2.seen a.1 ≠ none := by
        intro p old
        obtain ⟨cached, exposed⟩ := audit p old
        refine ⟨fun zero nine empty => ?_, fun f decoded hit a member =>
          sign_seen_mono row.1 s.circuit step.1 support (exposed f decoded hit a member)⟩
        cases eq : s.circuit.cache p with
        | none => exact cached zero nine eq
        | some y => exact Option.some_ne_none y ((preservedCache p y eq).symm.trans empty)
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact preserved

open private coherent_reveal from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem fixedGame_reads (t : Tables) (a : V3Adversary) (Q : Nat)
    (out : Option GameOutput × MonitorState) (ran : out ∈ support (executeGame t a Q))
    (clear : ¬ MonitorHit t out.2) : ReadAudit t out.2.1 := by
  have traverse {α : Type} (p : OracleComp GameSpec α) (s : MonitorState)
      (valid : CircuitValid t s) (audit : ReadAudit t s.1)
      (out : Option α × MonitorState) (ran : out ∈ support (executeRun t p s))
      (clear : ¬ MonitorHit t out.2) : ReadAudit t out.2.1 := by
    induction p using OracleComp.inductionOn generalizing s with
    | pure x =>
      simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
      subst out
      exact audit
    | query_bind q f ih =>
      simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
      obtain ⟨⟨response, next⟩, step, tail⟩ := ran
      cases response with
      | none =>
        rw [mem_support_pure_iff] at tail
        subst out
        exact fixedStep_reads t q s valid audit _ step
          (Bool.eq_false_iff.mpr fun bad => clear (Or.inr (Or.inr bad)))
      | some x =>
        have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
          clear (executeRun_hit t (f x) next (Or.inr (Or.inr bad)) out tail)
        exact ih x next (fixedStep_circuit t q s valid _ step hb)
          (fixedStep_reads t q s valid audit _ step hb) tail
  exact traverse _ _ ⟨rfl, coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot⟩
    (by intro q mem; cases mem) out ran clear

set_option linter.unusedSimpArgs false in
open private address_injective decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent
  Layout.serialize slot word from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem bgsOpens_closed_bound (d : HMsgDecoded) (q : Query) (f : Frame Address)
    (p : Address × BlindCore.Label) (frame : decode q = some f) (head : f.inputs.head? = some p)
    (valid : BgsSiteBound f.site) (active : p.1 ∈ bgsOpens d) : f.site ∈ bgsOpens d := by
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (head_mem head)
  have shape := exactBgsOpens_shape d active
  have coarse := bgsOpens_shape d active
  clear active frame
  have slots (start width : Nat) : slot q start width < 2 ^ width :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  let ri := slot q 8 4
  let ow := slot q 12 6
  let lf := slot q 18 6
  let dep := slot q 18 3
  let idx := slot q 21 7
  let pos := slot q 21 6
  let tree := word q 1
  have leafFrame (same : ∃ a : Address, BgsOpensExact d a ∧
      a = guardAt ri ow lf (bgsCAt ri (bgsDepth ri)) tree) :
      address (w0BgsLeaf ri ow lf) tree ∈ bgsOpens d := by
    obtain ⟨a, shape, eq⟩ := same
    obtain ⟨route, round, owner, leaf, treeEq, _⟩ :=
      openedGuard_path d shape (ri := ri) (ow := ow) (lf := lf) (tree := tree)
        (slots 8 4) (slots 12 6) (slots 18 6)
        (smallBgsCapacity ri (bgsDepth ri) le_rfl).2.le eq
    rw [round, owner, leaf, treeEq]
    exact route.openLeaf
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  all_goals try split at layout
  all_goals try cases layout
  all_goals dsimp only [Layout.frame, Layout.serialize] at serialized valid ⊢
  all_goals dsimp only at shape coarse
  all_goals have header := congrArg word0Of serialized
  · let step := slot q 24 4
    simp only [reqBgsGuard, word0Of_qBlock1] at header
    rw [header] at valid ⊢
    have bound := (guardSiteBound ri ow lf step tree (slots 8 4) (slots 24 4)).1 valid
    obtain ⟨route, round, owner, leaf, treeEq, lower⟩ :=
      openedGuard_path d shape (ri := ri) (ow := ow) (lf := lf) (tree := tree) (step := step)
        (slots 8 4) (slots 12 6) (slots 18 6)
        (by exact Nat.le_of_lt (slots 24 4)) rfl
    change address (w0BgsGuard ri ow lf step) tree ∈ bgsOpens d
    rw [round, owner, leaf, treeEq]
    rw [round] at bound
    simpa only [guardAt, if_neg (Nat.succ_ne_zero step), Nat.add_sub_cancel] using
      route.openGuard (step := step + 1) (by omega) bound
  · let step := slot q 24 4
    simp only [reqBgsGuard, word0Of_qBlock1] at header
    rw [header] at valid ⊢
    have bound := (guardSiteBound ri ow lf step tree (slots 8 4) (slots 24 4)).1 valid
    obtain ⟨route, round, owner, leaf, treeEq, lower⟩ :=
      openedGuard_path d shape (ri := ri) (ow := ow) (lf := lf) (tree := tree) (step := step)
        (slots 8 4) (slots 12 6) (slots 18 6)
        (by exact Nat.le_of_lt (slots 24 4)) rfl
    change address (w0BgsGuard ri ow lf step) tree ∈ bgsOpens d
    rw [round, owner, leaf, treeEq]
    rw [round] at bound
    simpa only [guardAt, if_neg (Nat.succ_ne_zero step), Nat.add_sub_cancel] using
      route.openGuard (step := step + 1) (by omega) bound
  · simp only [reqBgsLeaf, word0Of_qBlock1] at header
    rw [header]
    have first : (if i.val = 0 then guardAt ri ow lf (bgsCAt ri (bgsDepth ri)) tree
        else ownerAt (ri + 1) lf 0 0 tree) = guardAt ri ow lf (bgsCAt ri (bgsDepth ri)) tree :=
      (congrArg Prod.fst (Option.some.inj head)).symm
    exact leafFrame ⟨_, shape, first⟩
  · simp only [reqBgsLeaf, word0Of_qBlock1] at header
    rw [header]
    exact leafFrame ⟨_, shape, rfl⟩
  · let step := slot q 28 4
    simp only [reqBgsEdge, word0Of_qBlock1] at header
    rw [header] at valid ⊢
    obtain ⟨depth, index, bound⟩ :=
      (edgeSiteBound ri ow dep idx step tree (slots 8 4) (slots 18 3)
        (slots 21 7) (slots 28 4)).1 valid
    have powBound : 2 ^ (dep + 1) ≤ 2 ^ 6 :=
      Nat.pow_le_pow_right (by decide) (by have := (bgs_depth_bounds ri).2; omega)
    obtain ⟨route, k, round, owner, depthEq, treeEq, level, edge⟩ :=
      openedEdge_path d shape (ri := ri) (ow := ow) (dep := dep) (idx := idx) (tree := tree) (step := step)
        (slots 8 4) (slots 12 6) depth (index.trans_le powBound)
        (by exact Nat.le_of_lt (slots 28 4)) rfl
    rw [round, depthEq] at bound
    change address (w0BgsEdge ri ow dep idx step) tree ∈ bgsOpens d
    rw [round, owner, depthEq, treeEq]
    have next : route.onEdge k idx (step + 1) := by
      rcases edge with eq | ⟨eq, lower⟩
      · exact Or.inl eq
      · exact Or.inr ⟨eq, Nat.le_succ_of_le lower⟩
    simpa only [edgeAt, if_neg (Nat.succ_ne_zero step), Nat.add_sub_cancel, Nat.succ_sub_one] using
      route.openEdge level bound next
  · let step := slot q 28 4
    simp only [reqBgsEdge, word0Of_qBlock1] at header
    rw [header] at valid ⊢
    obtain ⟨depth, index, bound⟩ :=
      (edgeSiteBound ri ow dep idx step tree (slots 8 4) (slots 18 3)
        (slots 21 7) (slots 28 4)).1 valid
    have powBound : 2 ^ (dep + 1) ≤ 2 ^ 6 :=
      Nat.pow_le_pow_right (by decide) (by have := (bgs_depth_bounds ri).2; omega)
    obtain ⟨route, k, round, owner, depthEq, treeEq, level, edge⟩ :=
      openedEdge_path d shape (ri := ri) (ow := ow) (dep := dep) (idx := idx) (tree := tree) (step := step)
        (slots 8 4) (slots 12 6) depth (index.trans_le powBound)
        (by exact Nat.le_of_lt (slots 28 4)) rfl
    rw [round, depthEq] at bound
    change address (w0BgsEdge ri ow dep idx step) tree ∈ bgsOpens d
    rw [round, owner, depthEq, treeEq]
    have next : route.onEdge k idx (step + 1) := by
      rcases edge with eq | ⟨eq, lower⟩
      · exact Or.inl eq
      · exact Or.inr ⟨eq, Nat.le_succ_of_le lower⟩
    simpa only [edgeAt, if_neg (Nat.succ_ne_zero step), Nat.add_sub_cancel, Nat.succ_sub_one] using
      route.openEdge level bound next
  · have depth : dep < bgsDepth ri := by assumption
    simp only [reqBgsMerge, word0Of_qBlock1] at header
    rw [header] at valid ⊢
    have pBound := (mergeSiteBound ri ow dep pos tree (slots 18 3) (slots 21 6)).1 valid
    have posEq : (2 * pos + i.val) / 2 = pos := by
      have ii : i.val < 2 := i.isLt
      omega
    have powBound : 2 ^ (dep + 1) ≤ 2 ^ 6 :=
      Nat.pow_le_pow_right (by decide) (by have := (bgs_depth_bounds ri).2; omega)
    have iBound : 2 * pos + i.val < 64 := by
      have ii : i.val < 2 := i.isLt
      rw [pow_succ] at powBound
      omega
    obtain ⟨route, k, round, owner, depthEq, treeEq, level, edge⟩ :=
      openedEdge_path d shape (ri := ri) (ow := ow) (dep := dep) (tree := tree)
        (slots 8 4) (slots 12 6) depth iBound
        (smallBgsCapacity ri dep depth.le).2.le rfl
    change address (w0BgsMerge ri ow dep pos) tree ∈ bgsOpens d
    rw [round, owner, depthEq, treeEq, ← posEq]
    exact route.openParent level edge (by rw [posEq, ← depthEq]; exact pBound)
  · have admissible : ri < 4 ∧ ow < 2 ^ ri := by assumption
    simp only [reqBgsTopMerge, word0Of_qBlock1] at header
    rw [header]
    simpa only [topAt, if_neg (show ri ≠ 4 by have := admissible.1; omega)] using
      (bgsOpened_top_pair d coarse ri ow tree i 0 admissible.1 admissible.2 rfl).2
  all_goals
    exfalso
    first
    | generalize siteEq : chainAt ri (slot q 12 12) (slot q 24 8) (slot q 32 8) tree = site at coarse
      guard_hyp coarse : BgsOpened d site
    | have layer : ri < 4 := by assumption
      let l : Fin 4 := ⟨ri, layer⟩
      generalize siteEq : chainAt ri (slot q 12 12) i.val (htW l - 1) tree = site at coarse
      guard_hyp coarse : BgsOpened d site
    | generalize siteEq : xmssAt ri (slot q 12 4 - 1) (2 * slot q 16 12 + i.val) tree = site at coarse
      guard_hyp coarse : BgsOpened d site
    cases coarse <;>
      (try (rcases SecBlindGame.xmssAt_shape _ _ _ _ with hx | ⟨kx, _, _, hx⟩ <;> rw [hx] at siteEq)) <;>
      simp only [topAt, guardAt, edgeAt, chainAt, ownerAt,
        show (0 : Nat) ≠ 4 by decide] at siteEq <;>
      (try split at siteEq) <;> (try split at siteEq) <;> (try split at siteEq) <;> (try split at siteEq) <;>
      have hdr := congrArg BitVec.toNat (address_injective siteEq).1 <;>
      simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs,
        w0BgsGuard, w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at hdr <;>
      omega

set_option linter.unusedSimpArgs false in
open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent Layout.serialize
  slot word address_injective from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem layerOpens_closed_bound (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256)
    (q : Query) (f : Frame Address) (p : Address × BlindCore.Label) (frame : decode q = some f)
    (head : f.inputs.head? = some p) (needed : WotsStepBound f.site)
    (active : p.1 ∈ layerOpens d l y) : f.site ∈ layerOpens d l y := by
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (head_mem head)
  have shape := layerOpens_shape d l y active
  clear head active frame
  have leafSmall : htLeafIdx d.treeIdx.val l < 4096 :=
    (htLeafIdx_lt_htN d.treeIdx l).trans (by fin_cases l <;> decide)
  have width : htW l ≤ 67 := by fin_cases l <;> decide
  have layerSmall : l.val < 16 := l.isLt.trans (by decide)
  have cSmall (c : Fin (htL l)) : c.val < 256 :=
    c.isLt.trans_le ((htL_le_22 l).trans (by decide))
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  all_goals try split at layout
  all_goals try cases layout
  all_goals dsimp only [Layout.frame, Layout.serialize] at serialized needed ⊢
  all_goals dsimp only at shape
  all_goals
    rcases shape with ⟨c, step, low, high, eq⟩ | ⟨k, p', height, position, path, eq⟩
  all_goals
    try (exfalso
         clear * - eq
         (try (rcases SecBlindGame.xmssAt_shape _ _ _ _ with hx | ⟨kx, _, _, hx⟩ <;> rw [hx] at eq)) <;>
         (try (rcases SecBlindGame.xmssAt_shape _ _ _ _ with hx | ⟨kx, _, _, hx⟩ <;> rw [hx] at eq)) <;>
         simp only [topAt, guardAt, edgeAt, chainAt, ownerAt] at eq <;>
         (try split at eq) <;> (try split at eq) <;> (try split at eq) <;> (try split at eq) <;>
         have header := congrArg BitVec.toNat (address_injective eq).1 <;>
         simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs,
           w0BgsGuard, w0PrfWots, w0WotsStep, w0XmssNode, w0WotsCompress, BitVec.toNat_ofNat] at header <;>
         omega)
  · have hs : slot q 32 8 < 256 := Nat.mod_lt _ (by decide)
    obtain ⟨layer, leaf, column, rfl, tree⟩ :=
      chainAt_coordinates hs.le (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 24 8 < 256),
      Nat.mod_eq_of_lt (cSmall c)] at column
    have header := congrArg word0Of serialized
    simp only [reqWotsStep, word0Of_qBlock1] at header
    rw [layer, leaf, column] at header
    rw [header, tree] at needed ⊢
    obtain ⟨kind, lfield, sfield⟩ :=
      wotsStep_fields l.val (htLeafIdx d.treeIdx.val l) c.val (slot q 32 8) (htTreeAddr d.treeIdx.val l)
    rw [Nat.mod_eq_of_lt layerSmall] at lfield
    rw [Nat.mod_eq_of_lt hs] at sfield
    have top := needed kind l lfield
    rw [sfield] at top
    have shown := layerOpens_chain d l y c (slot q 32 8 + 1) (by omega) top
    simpa only [chainAt, if_neg (by omega : slot q 32 8 + 1 ≠ 0), Nat.add_sub_cancel] using shown
  · have hs : slot q 32 8 < 256 := Nat.mod_lt _ (by decide)
    obtain ⟨layer, leaf, column, rfl, tree⟩ :=
      chainAt_coordinates hs.le (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 24 8 < 256),
      Nat.mod_eq_of_lt (cSmall c)] at column
    have header := congrArg word0Of serialized
    simp only [reqWotsStep, word0Of_qBlock1] at header
    rw [layer, leaf, column] at header
    rw [header, tree] at needed ⊢
    obtain ⟨kind, lfield, sfield⟩ :=
      wotsStep_fields l.val (htLeafIdx d.treeIdx.val l) c.val (slot q 32 8) (htTreeAddr d.treeIdx.val l)
    rw [Nat.mod_eq_of_lt layerSmall] at lfield
    rw [Nat.mod_eq_of_lt hs] at sfield
    have top := needed kind l lfield
    rw [sfield] at top
    have shown := layerOpens_chain d l y c (slot q 32 8 + 1) (by omega) top
    simpa only [chainAt, if_neg (by omega : slot q 32 8 + 1 ≠ 0), Nat.add_sub_cancel] using shown
  · rename_i hlayer _
    let l' : Fin 4 := ⟨slot q 8 4, hlayer⟩
    have hwidth (layer : Fin 4) : htW layer ≤ 67 := by fin_cases layer <;> decide
    obtain ⟨layer, leaf, _, _, tree⟩ := chainAt_coordinates
      (by have := hwidth l'; omega : htW l' - 1 ≤ 256) (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    have header := congrArg word0Of serialized
    simp only [reqWotsCompress, word0Of_qBlock6] at header
    rw [layer, leaf] at header
    rw [header, tree]
    have opened := layerOpens_path d l y 0 (Nat.zero_le _)
    rw [pow_zero, Nat.div_one] at opened
    exact opened
  · have valid : SecBlindGame.ValidXmssMerge (slot q 8 4) (slot q 12 4) (slot q 16 12) := by
      assumption
    have layerBound : slot q 8 4 < 4 := by
      unfold SecBlindGame.ValidXmssMerge at valid
      split at valid <;> first | assumption | contradiction
    let l' : Fin 4 := ⟨slot q 8 4, layerBound⟩
    obtain ⟨layers, tree, samePair⟩ :=
      xmssPair_active (l := l') (l' := l) (k := slot q 12 4) (p := slot q 16 12)
        (k' := k) (p' := p') (lf := htLeafIdx d.treeIdx.val l)
        (t := word q 1) (t' := htTreeAddr d.treeIdx.val l)
        i valid height position (htLeafIdx_lt_htN d.treeIdx l) path eq
    have sameLayer : slot q 8 4 = l.val := congrArg Fin.val layers
    have header := congrArg word0Of serialized
    simp only [reqXmssNode, word0Of_qBlock1] at header
    rw [sameLayer] at header
    rw [header, tree]
    rw [SecBlindGame.ValidXmssMerge, dif_pos layerBound] at valid
    have h := valid.2.1
    change slot q 12 4 ≤ htH l' at h
    rw [layers] at h
    have kPos := valid.1
    have hpair := valid.2.2
    change 2 * slot q 16 12 + 1 < xmssLevelCount (htN l') (slot q 12 4 - 1) at hpair
    rw [layers] at hpair
    have parent : htLeafIdx d.treeIdx.val l / 2 ^ slot q 12 4 = slot q 16 12 := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ slot q 12 4), pow_succ, ← Nat.div_div_eq_div_mul]
      exact samePair
    have opened := layerOpens_path d l y (slot q 12 4) h
    rw [parent, ← Nat.sub_add_cancel (by omega : 1 ≤ slot q 12 4)] at opened
    simp only [xmssAt, dif_pos l.isLt, Fin.eta, if_pos hpair, Nat.sub_add_cancel (by omega : 1 ≤ slot q 12 4)] at opened
    exact opened

private def BoundedSite (a : Address) : Prop := BgsSiteBound a ∧ WotsStepBound a

private theorem BoundedSite.parent {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (valid : BoundedSite f.site)
    {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) : BoundedSite p.1 :=
  ⟨bgsBound_parent decoded valid.1 mem, decoded_parent_wotsBound decoded valid.2 mem⟩

private def FromTape (tape:List Row) (r:Row):Prop :=
  ∀ d,acceptedField r=some d → d∈signingHistory tape

private theorem effective_fromTape (s:SecAdvance.State) (m:Message) (tape:List Row) (r:Row)
    (member:r∈tape):FromTape tape (SecAdvance.effective s m r) :=
  Selective2940.effective_history s m tape r member

private def TapeWithin (tape : List Row) (s : BlindGameState) (ts : SecCoverage.TapeState) : Prop :=
  ts.2 ⊆ tape ∧ (∀ m r, ts.1.signed m = some r → FromTape tape r) ∧
  LIFETIME ≤ ts.2.length + s.log.length

private def TapeSites (tape : List Row) (a : Address) : Prop :=
  a = keygenRoot ∨ (∃ d l, a = htInputSite d l) ∨ (∃ d l y, a ∈ layerOpens d l y) ∨
    ∃ d ∈ signingHistory tape, a ∈ bgsOpens d

private theorem tapeSites_closed (tape : List Row) (q : Query) (f : Frame Address)
    (p : Address × BlindCore.Label) (decoded : decode q = some f) (head : f.inputs.head? = some p)
    (needed : BoundedSite f.site) (visible : TapeSites tape p.1) : TapeSites tape f.site := by
  have mem := head_mem head
  rcases visible with keygen | ⟨d, l, input⟩ | ⟨d, l, y, layer⟩ | ⟨d, hist, bgs⟩
  · exact (keygen_not_input decoded p mem keygen).elim
  · exact (htInput_not_input d l q f p decoded mem input).elim
  · exact Or.inr (Or.inr (Or.inl ⟨d, l, y, layerOpens_closed_bound d l y q f p decoded head needed.2 layer⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d, hist, bgsOpens_closed_bound d q f p decoded head needed.1 bgs⟩))

private theorem request_tapeSites (tape : List Row) (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address)
    (prior : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) s)
    (out : BitVec 256 × SecBlindGame.State Address)
    (ran : out ∈ support (SecBlindGame.request decode hi q s)) :
    SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) out.2 := by
  refine SecBlindGame.request_within_from_seen decode hi q s _ prior ?_ out ran
  intro f decoded visible needed
  obtain ⟨p, mem⟩ := frame_has_input decoded
  cases eq : f.inputs with
  | nil => rw [eq] at mem; cases mem
  | cons a rest =>
    have head : f.inputs.head? = some a := by rw [eq]; rfl
    have mem : a ∈ f.inputs := head_mem head
    obtain ⟨v, read, _⟩ := visible a mem
    have seen : s.seen a.1 ≠ none := by rw [read]; exact Option.some_ne_none _
    exact tapeSites_closed tape q f a decoded head needed
      (prior a.1 seen (BoundedSite.parent decoded needed (head_mem head)))

private theorem layer_tapeSites (tape : List Row) (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address)
    (prior : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) s)
    (out : Option (HtLayerSig l) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support (openLayer d l s)) :
    SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) out.2.2 := by
  simp only [openLayer, mem_support_bind_iff] at ran
  obtain ⟨label, _, ⟨found, next⟩, step, rest⟩ := ran
  have opened : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) next := by
    intro a seen needed
    rw [readWotsGrind_seen _ _ _ _ _ _ step] at seen
    by_cases eq : a = htInputSite d l
    · exact Or.inr (Or.inl ⟨d, l, eq⟩)
    · exact prior a (by simpa only [Function.update_of_ne eq] using seen) needed
  cases found with
  | none => rw [mem_support_pure_iff] at rest; subst out; exact opened
  | some hit =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
    obtain ⟨record, exposed, rfl⟩ := rest
    intro a seen needed
    rcases (exposeSites_present _ _ record exposed a).1 seen with mem | old
    · exact Or.inr (Or.inr (Or.inl ⟨d, l, hit.2, mem⟩))
    · exact opened a old needed

private theorem sign_tapeSites (tape : List Row) (row : Row) (member : FromTape tape row)
    (s : SecBlindGame.State Address)
    (prior : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) s)
    (out : Option (Bytes 2935) × Nat × SecBlindGame.State Address)
    (ran : out ∈ support (openSign row s)) :
    SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) out.2.2 := by
  cases stop : SecAdvance.stop row with
  | none =>
    simp only [openSign, stop, mem_support_pure_iff] at ran
    subst out
    exact prior
  | some ctr =>
    let d := decodeHMsg (row.2 (Fin.ofNat _ ctr))
    have history : d ∈ signingHistory tape :=
      member d (by simp only [acceptedField, stop, Option.map_some, d])
    simp only [openSign, stop, mem_support_bind_iff] at ran
    obtain ⟨⟨first, fee0, s0⟩, run0, rest⟩ := ran
    have h0 := layer_tapeSites tape d 0 s prior _ run0
    cases first with
    | none => rw [mem_support_pure_iff] at rest; subst out; exact h0
    | some first =>
      rw [mem_support_bind_iff] at rest
      obtain ⟨⟨second, fee1, s1⟩, run1, rest⟩ := rest
      have h1 := layer_tapeSites tape d 1 s0 h0 _ run1
      cases second with
      | none => rw [mem_support_pure_iff] at rest; subst out; exact h1
      | some second =>
        rw [mem_support_bind_iff] at rest
        obtain ⟨⟨third, fee2, s2⟩, run2, rest⟩ := rest
        have h2 := layer_tapeSites tape d 2 s1 h1 _ run2
        cases third with
        | none => rw [mem_support_pure_iff] at rest; subst out; exact h2
        | some third =>
          rw [mem_support_bind_iff] at rest
          obtain ⟨⟨fourth, fee3, s3⟩, run3, rest⟩ := rest
          have h3 := layer_tapeSites tape d 3 s2 h2 _ run3
          cases fourth with
          | none => rw [mem_support_pure_iff] at rest; subst out; exact h3
          | some fourth =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
            obtain ⟨record, opened, rfl⟩ := rest
            intro a seen needed
            rcases (exposeSites_present _ _ record opened a).1 seen with mem | old
            · exact Or.inr (Or.inr (Or.inr ⟨d, history, mem⟩))
            · exact h3 a old needed

private theorem onTape_sign (tape : List Row) (s : BlindGameState) (ts : SecCoverage.TapeState)
    (prior : TapeWithin tape s ts) (room : s.log.length < LIFETIME) (m : Message)
    (step : Row × SecCoverage.TapeState) (ran : step ∈ support (SecAdvance.signFrom ts.1 m ts.2)) :
    FromTape tape step.1 ∧ ∀ reply : Option (Bytes 2935),
      TapeWithin tape {s with log := ⟨m, reply⟩ :: s.log} step.2 := by
  obtain ⟨subset, signed, enough⟩ := prior
  cases known : ts.1.signed m with
  | some r =>
    simp only [SecAdvance.signFrom, known, mem_support_pure_iff] at ran
    subst step
    exact ⟨signed m r known, fun reply => ⟨subset, signed, by simp only [List.length_cons]; omega⟩⟩
  | none =>
    cases remaining : ts.2 with
    | nil =>
      rw [remaining, List.length_nil] at enough
      omega
    | cons r rs =>
      simp only [SecAdvance.signFrom, known, remaining, mem_support_pure_iff] at ran
      subst step
      have member : r ∈ tape := subset (by rw [remaining]; exact List.mem_cons_self ..)
      have stored:=effective_fromTape ts.1 m tape r member
      refine ⟨stored, fun reply => ⟨fun _ h => subset (by rw [remaining]; exact List.mem_cons_of_mem _ h), ?_, ?_⟩⟩
      · intro n row read
        change Function.update ts.1.signed m (some (SecAdvance.effective ts.1 m r)) n = some row at read
        by_cases eq : n = m
        · subst n
          rw [Function.update_self, Option.some.injEq] at read
          exact read ▸ stored
        · rw [Function.update_of_ne eq] at read
          exact signed n row read
      · change LIFETIME ≤ rs.length + (⟨m, reply⟩ :: s.log).length
        rw [remaining, List.length_cons] at enough
        simp only [List.length_cons]
        omega

private theorem monitor_runs_support {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState)
    (x : α × BindingState) (run : x ∈ support ((simulateQ (BlindCore.monitor g) p).run b)) :
    x.1 ∈ support p := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    exact congrArg Prod.fst run
  | query_bind q f ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨y, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨y.1, by simp, ih y.1 y.2 tail⟩

set_option backward.isDefEq.respectTransparency true in
private theorem observeStep_tapeSites (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (tape : List Row) (q : GameSpec.Domain) (s : BlindGameState) (seen : BindingState)
    (ts : SecCoverage.TapeState) (prior : TapeWithin tape s ts)
    (sites : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) s.circuit)
    (out : TapeObservation ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (ran : out ∈ support (tapeObserve (signingHistory tape) (tapeBlindRun g (blindStep hi q s) seen) ts)) :
    SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) out.coverage.value.1.2.circuit ∧
    (out.coverage.value.1.1.isSome = true → TapeWithin tape out.coverage.value.1.2 out.coverage.state) := by
  let history := signingHistory tape
  rcases q with (⟨coin | q⟩ | msg)
  · let f := fun x : World.Range (.inl coin) => (some x, s)
    obtain ⟨step, stepRan, value, state⟩ := observeLeft_support g history seen ts (.inl (.inl coin)) f out
      (by rw [map_eq_pure_bind]; exact ran)
    change step ∈ support ((fun z => (z.1, z.2, ts.2)) <$>
      (SecAdvance.ordinary (.inl coin)).run ts.1) at stepRan
    rw [support_map] at stepRan
    obtain ⟨x, xr, rfl⟩ := stepRan
    simp only [SecAdvance.ordinary, StateT.run, support_map] at xr
    obtain ⟨_, _, rfl⟩ := xr
    rw [value, state]
    exact ⟨sites, fun _ => prior⟩
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at ran
      subst out
      exact ⟨sites, fun _ => prior⟩
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    by_cases tag : tagOf q = 3
    · let f := fun x : BitVec 256 => (some x, next)
      obtain ⟨step, stepRan, value, state⟩ := observeLeft_support g history seen ts (.inl (.inr q)) f out
        (by
          rw [map_eq_pure_bind]
          simp only [blindStep, room, if_false, tag, if_true] at ran
          exact ran)
      change step ∈ support ((fun z => (z.1, z.2, ts.2)) <$> SecAdvance.raw q ts.1) at stepRan
      rw [support_map] at stepRan
      obtain ⟨x, xr, rfl⟩ := stepRan
      rw [value, state]
      exact ⟨sites, fun _ => ⟨prior.1, fun m r hr =>
        prior.2.1 m r ((congrFun (raw_keeps_signed ts.1 q x xr) m).trans hr), prior.2.2⟩⟩
    · let f := fun x : BitVec 256 × SecBlindGame.State Address =>
        (some x.1, {next with circuit := x.2})
      have support : out ∈ support (tapeObserve history
          (tapeBlindRun g (f <$> liftBlind (SecBlindGame.request decode hi q s.circuit)) seen) ts) := by
        simpa only [blindStep, room, tag, if_false, f, next, map_eq_pure_bind] using ran
      rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins,
        Functor.map_map, support_map] at support
      obtain ⟨x, xr, rfl⟩ := support
      have read := monitor_runs_support g (SecBlindGame.request decode hi q s.circuit) seen x xr
      exact ⟨request_tapeSites tape hi q s.circuit sites x.1 read, fun _ => prior⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at ran
      subst out
      exact ⟨sites, fun _ => prior⟩
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at ran
    rw [tapeObserve_bind, mem_support_bind_iff] at ran
    obtain ⟨head, headRun, tailRun⟩ := ran
    have mapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨step, stepped, headValue, headState⟩ :=
      observeLeft_support g history seen ts (.inr msg) id head (by rw [mapped]; exact headRun)
    obtain ⟨member, tapeStep⟩ := onTape_sign tape s ts prior (Nat.lt_of_not_ge cap) msg step stepped
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Bytes 2935) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else (some x.1, {s with circuit := x.2.2, remaining := s.remaining - x.2.1, log := ⟨msg, x.1⟩ :: s.log})
    have support : tail ∈ support (tapeObserve history
        (tapeBlindRun g (f <$> liftBlind (openSign head.coverage.value.1 s.circuit))
          head.coverage.value.2) head.coverage.state) := by
      simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
      simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun
    rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins,
      Functor.map_map, support_map] at support
    obtain ⟨⟨⟨reply, cost, circuit⟩, flag⟩, xr, rfl⟩ := support
    have read := monitor_runs_support g (openSign head.coverage.value.1 s.circuit)
      head.coverage.value.2 ((reply, cost, circuit), flag) xr
    rw [headValue] at read
    have exposed := sign_tapeSites tape step.1 member s.circuit sites (reply, cost, circuit) read
    by_cases costly : cost > s.remaining
    · exact ⟨by simpa only [mergeTapeObservation, f, costly, if_true] using exposed, by simp [mergeTapeObservation, f, costly]⟩
    · constructor
      · simpa only [mergeTapeObservation, f, costly, if_false] using exposed
      · intro _
        simpa only [mergeTapeObservation, f, costly, if_false, headState, TapeWithin] using tapeStep reply

private theorem observeGame_tapeSites (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : V3Adversary) (Q : Nat) (tape : List Row) (length : tape.length = LIFETIME)
    (out : ObservedGame)
    (ran : out ∈ support (tapeObserve (signingHistory tape) (tapeBlindGame g hi a Q) (SecAdvance.initial, tape))) :
    SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) out.coverage.value.1.2.circuit := by
  have traverse {α : Type} (p : OracleComp GameSpec α) (s : BlindGameState) (seen : BindingState)
      (ts : SecCoverage.TapeState) (prior : TapeWithin tape s ts)
      (sites : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) s.circuit)
      (out : TapeObservation ((Option α × BlindGameState) × BindingState))
      (ran : out ∈ support (tapeObserve (signingHistory tape) (tapeBlindRun g (blindRun hi p s) seen) ts)) :
      SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) out.coverage.value.1.2.circuit := by
    induction p using OracleComp.inductionOn generalizing s seen ts out with
    | pure x =>
      simp only [blindRun, construct_pure, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at ran
      subst out
      exact sites
    | query_bind q k ih =>
      simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at ran
      rw [tapeObserve_bind, mem_support_bind_iff] at ran
      obtain ⟨step, stepRan, ran⟩ := ran
      rw [support_map] at ran
      obtain ⟨tail, tailRan, rfl⟩ := ran
      obtain ⟨opened, next⟩ := observeStep_tapeSites g hi tape q s seen ts prior sites step stepRan
      cases answer : step.coverage.value.1.1 with
      | none =>
        simp only [answer, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at tailRan
        subst tail
        exact opened
      | some x =>
        simp only [answer] at tailRan
        exact ih x _ _ _ (next (by rw [answer]; rfl)) opened tail tailRan
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at ran
  rw [tapeObserve_bind, mem_support_bind_iff] at ran
  obtain ⟨head, headRan, tailRan⟩ := ran
  rw [tapeBlindRun_liftBlind, tapeObserve_coins, support_map] at headRan
  obtain ⟨v, _, rfl⟩ := headRan
  rw [support_map] at tailRan
  obtain ⟨tail, ran, rfl⟩ := tailRan
  let start : BlindGameState :=
    ⟨⟨Function.update (fun _ => none) keygenRoot (some v.1), ∅⟩, Q - KEYGEN_CALLS, [], []⟩
  apply traverse (queryGame a (v.1.extractLsb' 0 128)) start v.2 (SecAdvance.initial, tape) _ _ tail ran
  · refine ⟨fun _ h => h, ?_, ?_⟩
    · intro m r hr
      cases hr
    · change LIFETIME ≤ tape.length + 0
      rw [Nat.add_zero, length]
  · intro a seen _
    apply Or.inl
    by_contra ne
    exact seen (by simp only [start, Function.update_of_ne ne])

open SecFinalTransfer (chainOracle queryNodeHash queryNodeHash129 gather bgsEdgeOracle6 bgsEdgeOracle5
  bgsRoundOracle6 bgsRoundOracle5 bgsRoundsOracle bgsTopOracle bgsOracle htLayerOracle xmssOracle)

private theorem chain_reads (h : Hash) (req : Nat → Node129 → Query) (x y : Node129)
    (start n : Nat) (p : Query × Query) (mem : p ∈ chainChecks h req x y start n) :
    p.1 ∈ queryTrace h (chainOracle req x start n) := by
  induction n generalizing start x y with
  | zero => cases mem
  | succ n ih =>
    rw [chainOracle, queryTrace_bind_final, SecFinalTransfer.eval_queryStepNode]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact List.mem_append_left _ (List.mem_singleton_self _)
    · exact List.mem_append_right _ (ih _ _ _ tail)

private theorem xmss_reads (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) (k : Fin (htH l)) (n : Nat) (within : k.val < n)
    (p : Query × Query)
    (mem : some p = (let i := lf / 2 ^ k.val
      if i ^^^ 1 < xmssLevelCount (htN l) k.val then
        (xmssClimbOptF h l tree lf leaf auth k.val).map fun x =>
          let canon := xmssNodeF h sk l tree k.val
          let req := mergeRequest (w0XmssNode l.val (k.val + 1) (i / 2)) tree
          (req (ordered i x (auth k)), req (ordered i (canon i) (canon (i ^^^ 1))))
      else none)) : p.1 ∈ queryTrace h (xmssOracle l tree lf leaf auth n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [xmssOracle, queryTrace_bind_final, SecFinalTransfer.eval_xmssOracle]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      by_cases existsSibling : (lf / 2 ^ k.val) ^^^ 1 < xmssLevelCount (htN l) k.val
      · simp only [existsSibling, if_true] at mem
        cases found : xmssClimbOptF h l tree lf leaf auth k.val with
        | none => rw [found] at mem; cases mem
        | some cur =>
          rw [found] at mem
          simp only [Option.map_some, Option.some.injEq] at mem
          subst p
          simp only [dif_pos k.isLt, if_pos existsSibling]
          exact List.mem_singleton_self _
      · simp only [existsSibling, if_false] at mem
        cases mem

private theorem wots_accept_of_path (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim root : Node) (ok : v3VerifyHtLayerF h t l s claim = some root) :
    let ans := h (reqWotsDigest l.val (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) claim)
    let dig := wotsDigestNode h l (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) claim
    wotsAnswer l ans = true ∧ s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2) := by
  intro ans dig
  have h1 : wotsAnswer l ans = true := by
    cases eq : wotsAnswer l ans with
    | true => rfl
    | false =>
      unfold v3VerifyHtLayerF at ok
      change (if !wotsAnswer l ans then none else _) = some root at ok
      simp [eq] at ok
  have h2 : s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2) := by
    by_contra hn
    unfold v3VerifyHtLayerF at ok
    change (if !wotsAnswer l ans then none else
      if !decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2)) then none else _) = some root at ok
    simp [h1, hn] at ok
  exact ⟨h1, h2⟩

private theorem trace_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α)
    (i : Fin n) (q : Query) (mem : q ∈ queryTrace h (f i)) :
    q ∈ queryTrace h (gather n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [gather, queryTrace_bind_final]
    cases i using Fin.cases with
    | zero => exact List.mem_append_left _ mem
    | succ i =>
      rw [queryTrace_bind_final]
      exact List.mem_append_right _ (List.mem_append_left _ (ih _ _ mem))

private theorem layer_reads (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim root : Node) (ok : v3VerifyHtLayerF h t l s claim = some root)
    (p : Query × Query) (mem : p ∈ htLayerChecks h sk t l s claim) :
    p.1 ∈ queryTrace h (htLayerOracle t l s claim) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  let steps (c : Fin (htL l)) := extractDigit l dig.1 dig.2 c
  let req := reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree
  let ends := wotsEnds h l lf tree s dig
  let chains := fun c : Fin (htL l) =>
    chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (wotsSig129 l dig.1 dig.2 s c)
      (steps c) (htW l - 1 - steps c)
  have he : evalWithAnswerFn h (gather (htL l) chains) = ends := by
    rw [SecFinalTransfer.eval_gather]
    funext c
    exact (SecFinalTransfer.eval_chainOracle ..).trans (wots_chain ..)
  obtain ⟨hacc, hcan⟩ := wots_accept_of_path h t l s claim root ok
  have hqEval : ∀ q : Query, evalWithAnswerFn h (queryH q) = h q := fun _ => rfl
  rw [htLayerOracle, queryTrace_bind_final, hqEval]
  apply List.mem_append_right
  change p.1 ∈ queryTrace h (if !wotsAnswer l (h (reqWotsDigest l.val lf s.ctr.toNat tree claim)) then pure none else
    if !decide (s.hi.toNat < 2 ^ wideTotal (wotsSlotWide l dig.1 dig.2)) then pure none else
    gather (htL l) chains >>= fun e => queryNodeHash (req e) >>= fun leaf =>
      xmssOracle l tree lf leaf s.auth (htH l))
  rw [hacc, decide_eq_true hcan]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, queryTrace_bind_final, he,
    SecFinalTransfer.eval_queryNodeHash]
  rcases List.mem_cons.mp mem with eq | tail
  · rw [eq]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  · rcases List.mem_append.mp tail with xmss | chain
    · apply List.mem_append_right
      apply List.mem_append_right
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp xmss
      exact xmss_reads h sk l tree lf (loNode (h (req ends))) s.auth k _ k.isLt p hk.symm
    · apply List.mem_append_left
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp chain
      exact trace_gather h _ chains c _ (chain_reads h _ _ _ _ _ p hc)

private theorem bgs_edge_reads6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 6804) (s : BgsRound6Sig) (leaf : Node129)
    (k : Fin 6) (n : Nat) (within : k.val < n) (p : Query × Query)
    (mem : p ∈ bgsLevelChecks6 h sk tree ri ow lf cw s
      (bgsVerifyClimbEdge6F h tree ri ow lf cw s leaf k.val) k) :
    p.1 ∈ queryTrace h (bgsEdgeOracle6 tree ri ow lf cw s leaf n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsEdgeOracle6, queryTrace_bind_final, SecFinalTransfer.eval_bgsEdgeOracle6]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      rw [dif_pos k.isLt]
      simp only [queryTrace_bind_final, SecFinalTransfer.eval_chainOracle]
      rcases List.mem_cons.mp mem with rfl | rest
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
      · rcases List.mem_append.mp rest with left | right
        · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p left)
        · exact List.mem_append_right _ (List.mem_append_left _ (chain_reads h _ _ _ _ _ p right))

private theorem bgs_round_reads6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 6804) (s : BgsRound6Sig) (child : Node129)
    (p : Query × Query) (mem : p ∈ bgsRoundChecks6 h sk tree ri ow lf cw s child) :
    p.1 ∈ queryTrace h (bgsRoundOracle6 tree ri ow lf cw s child) := by
  rw [bgsRoundOracle6, queryTrace_bind_final, SecFinalTransfer.eval_chainOracle, queryTrace_bind_final,
    SecFinalTransfer.eval_queryNodeHash128Lift]
  rcases List.mem_cons.mp mem with rfl | rest
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  · rcases List.mem_append.mp rest with guard | edge
    · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p guard)
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp edge
      exact List.mem_append_right _ (List.mem_append_right _
        (bgs_edge_reads6 h sk tree ri ow lf cw s _ k _ k.isLt p hk))

private theorem bgs_edge_reads5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3404) (s : BgsRound5Sig) (leaf : Node129)
    (k : Fin 5) (n : Nat) (within : k.val < n) (p : Query × Query)
    (mem : p ∈ bgsLevelChecks5 h sk tree ow lf cw s
      (bgsVerifyClimbEdge5F h tree ow lf cw s leaf k.val) k) :
    p.1 ∈ queryTrace h (bgsEdgeOracle5 tree ow lf cw s leaf n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsEdgeOracle5, queryTrace_bind_final, SecFinalTransfer.eval_bgsEdgeOracle5]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      rw [dif_pos k.isLt]
      simp only [queryTrace_bind_final, SecFinalTransfer.eval_chainOracle]
      rcases List.mem_cons.mp mem with rfl | rest
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
      · rcases List.mem_append.mp rest with left | right
        · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p left)
        · exact List.mem_append_right _ (List.mem_append_left _ (chain_reads h _ _ _ _ _ p right))

private theorem bgs_round_reads5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3404) (s : BgsRound5Sig) (child : Node129)
    (p : Query × Query) (mem : p ∈ bgsRoundChecks5 h sk tree ow lf cw s child) :
    p.1 ∈ queryTrace h (bgsRoundOracle5 tree ow lf cw s child) := by
  rw [bgsRoundOracle5, queryTrace_bind_final, SecFinalTransfer.eval_chainOracle, queryTrace_bind_final,
    SecFinalTransfer.eval_queryNodeHash128Lift]
  rcases List.mem_cons.mp mem with rfl | rest
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  · rcases List.mem_append.mp rest with guard | edge
    · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p guard)
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp edge
      exact List.mem_append_right _ (List.mem_append_right _
        (bgs_edge_reads5 h sk tree ow lf cw s _ k _ k.isLt p hk))

private theorem bgs_top_reads (h : Hash) (tree : BitVec 64) (idx : Nat)
    (uPath : Fin 4 → Node) (r0 : Node) (k n : Nat) (within : k < n) (small : k < 4) :
    let i := idx / 2 ^ k
    mergeRequest (w0BgsTopMerge (3 - k) (i / 2)) tree
      (ordered i (bgsVerifyTopClimbF h tree idx uPath r0 k) (uPath ⟨k, small⟩)) ∈
      queryTrace h (bgsTopOracle tree idx uPath r0 n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsTopOracle, queryTrace_bind_final, SecFinalTransfer.eval_bgsTopOracle]
    by_cases earlier : k < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k = n := by omega
      subst n
      rw [dif_pos small]
      exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem round6_trace_mono (h : Hash) (sk : Node) (d : HMsgDecoded) (s : Sig)
    (ri : Fin 7) (n : Nat) (within : 7 - ri.val < n) (p : Query × Query)
    (mem : p ∈ bgsRoundChecks6 h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri)
      (s.bgs6 ri) (bgsVerifyRoundsF h d s.bgs6 s.bgs7 (7 - ri.val))) :
    p.1 ∈ queryTrace h (bgsRoundsOracle d s.bgs6 s.bgs7 n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsRoundsOracle, queryTrace_bind_final, SecFinalTransfer.eval_bgsRoundsOracle]
    by_cases earlier : 7 - ri.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : n = 7 - ri.val := by omega
      subst n
      rw [dif_neg (by omega : 7 - ri.val ≠ 0), dif_pos (by omega : 7 - ri.val < 8)]
      have eq : (⟨7 - (7 - ri.val), by omega⟩ : Fin 7) = ri := Fin.ext (by change 7 - (7 - ri.val) = ri.val; omega)
      rw [eq]
      exact List.mem_append_right _ (bgs_round_reads6 h sk _ ri _ _ _ _ _ p mem)

private theorem round5_trace_mono (h : Hash) (sk : Node) (d : HMsgDecoded) (s : Sig)
    (n : Nat) (within : 0 < n) (p : Query × Query)
    (mem : p ∈ bgsRoundChecks5 h sk (bgsTree d) (d.leaves6 6).val d.leaf7.val d.cw7
      s.bgs7 (bgsVerifyRoundsF h d s.bgs6 s.bgs7 0)) :
    p.1 ∈ queryTrace h (bgsRoundsOracle d s.bgs6 s.bgs7 n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsRoundsOracle, queryTrace_bind_final, SecFinalTransfer.eval_bgsRoundsOracle]
    by_cases earlier : 0 < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : n = 0 := by omega
      subst n
      rw [dif_pos rfl]
      exact List.mem_append_right _ (bgs_round_reads5 h sk _ _ _ _ _ _ p mem)

private theorem bgs_reads (h : Hash) (sk : Node) (d : HMsgDecoded) (s : Sig)
    (p : Query × Query) (mem : p ∈ bgsChecks h sk d s.uPath s.bgs6 s.bgs7) :
    p.1 ∈ queryTrace h (bgsOracle d s.uPath s.bgs6 s.bgs7) := by
  rw [bgsOracle, queryTrace_bind_final, SecFinalTransfer.eval_bgsRoundsOracle]
  rcases List.mem_append.mp mem with top | rounds
  · apply List.mem_append_right
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp top
    have small := List.mem_range.mp hk
    simpa only [dif_pos small] using bgs_top_reads h (bgsTree d) d.uIdx.val s.uPath
      (node129To128 (bgsVerifyRoundsF h d s.bgs6 s.bgs7 8)) k 4 small small
  · apply List.mem_append_left
    rcases List.mem_append.mp rounds with last | earlier
    · exact round5_trace_mono h sk d s 8 (by decide) p last
    · obtain ⟨ri, _, hit⟩ := List.mem_flatMap.mp earlier
      exact round6_trace_mono h sk d s ri 8 (by omega) p hit

private theorem verifier_reads {h : Hash} {sk : SecretKey} {msg : Message} {s : Sig}
    (accept : hmsgAccept (h (reqHMsg s.ctrFts.toNat s.rand msg)) = true)
    (hcan : bgsCanonical (decipher h msg s) s.bgs6 s.bgs7 = true)
    (x y z : Node) (path : VerifyPath h sk (decipher h msg s) s x y z) :
    let d := decipher h msg s
    let claims : Fin 4 → Node := ![bgsVerifyF h d s.uPath s.bgs6 s.bgs7, x, y, z]
    (∀ p ∈ bgsChecks h (skSeedOf sk) d s.uPath s.bgs6 s.bgs7,
      p.1 ∈ queryTrace h (SecFinalTransfer.verifyOracle msg (v3KeygenF h sk) s)) ∧
    ∀ l : Fin 4, ∀ p ∈ htLayerChecks h (skSeedOf sk) d.treeIdx.val l (s.ht l) (claims l),
      p.1 ∈ queryTrace h (SecFinalTransfer.verifyOracle msg (v3KeygenF h sk) s) := by
  let d := decipher h msg s
  let b := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  let t := d.treeIdx.val
  let pk := v3KeygenF h sk
  intro d' claims
  have appendTrace (q : Query) :
      q ∈ queryTrace h (bgsOracle d s.uPath s.bgs6 s.bgs7) ∨
      q ∈ queryTrace h (SecFinalTransfer.htOracle t s [0, 1, 2, 3] b) →
      q ∈ queryTrace h (SecFinalTransfer.verifyOracle msg pk s) := by
    intro mem
    change q ∈ reqHMsg s.ctrFts.toNat s.rand msg ::
      queryTrace h (if !hmsgAccept (h (reqHMsg s.ctrFts.toNat s.rand msg)) then pure false else
        bgsOracle d s.uPath s.bgs6 s.bgs7 >>= fun n =>
          if !bgsCanonical d s.bgs6 s.bgs7 then pure false else
            SecFinalTransfer.acceptRoot pk <$> SecFinalTransfer.htOracle t s [0, 1, 2, 3] n)
    rw [accept]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    apply List.mem_cons_of_mem
    rw [queryTrace_bind_final, SecFinalTransfer.eval_bgsOracle, hcan]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, map_eq_pure_bind, queryTrace_bind_final]
    exact List.mem_append.mpr (mem.imp id (List.mem_append_left _))
  have start (l : Fin 4) (ls : List (Fin 4)) (a : Node) (q : Query)
      (mem : q ∈ queryTrace h (htLayerOracle t l (s.ht l) a)) :
      q ∈ queryTrace h (SecFinalTransfer.htOracle t s (l :: ls) a) := by
    rw [SecFinalTransfer.htOracle, queryTrace_bind_final]
    exact List.mem_append_left _ mem
  have tail (l : Fin 4) (ls : List (Fin 4)) (a c : Node) (q : Query)
      (next : v3VerifyHtLayerF h t l (s.ht l) a = some c)
      (mem : q ∈ queryTrace h (SecFinalTransfer.htOracle t s ls c)) :
      q ∈ queryTrace h (SecFinalTransfer.htOracle t s (l :: ls) a) := by
    rw [SecFinalTransfer.htOracle, queryTrace_bind_final, SecFinalTransfer.eval_htLayerOracle, next]
    exact List.mem_append_right _ mem
  refine ⟨fun p mem => appendTrace _ (Or.inl (bgs_reads h _ d s p mem)), ?_⟩
  intro l p mem
  apply appendTrace
  apply Or.inr
  fin_cases l
  · exact start 0 [1, 2, 3] b _ (layer_reads h _ t 0 _ b x path.1 p mem)
  · exact tail 0 [1, 2, 3] b x _ path.1
      (start 1 [2, 3] x _ (layer_reads h _ t 1 _ x y path.2.1 p mem))
  · exact tail 0 [1, 2, 3] b x _ path.1 (tail 1 [2, 3] x y _ path.2.1
      (start 2 [3] y _ (layer_reads h _ t 2 _ y z path.2.2.1 p mem)))
  · exact tail 0 [1, 2, 3] b x _ path.1 (tail 1 [2, 3] x y _ path.2.1
      (tail 2 [3] y z _ path.2.2.1 (start 3 [] z _ (layer_reads h _ t 3 _ z _ path.2.2.2 p mem))))

private noncomputable def plantedHash (t : Tables) (words : Words t.queries) : Hash :=
  seededReference t.queries t.all t.key t.seeds t.rows words

private def CanonicalPair (g : BlindCore.Table Address) (p : Query × Query) : Prop :=
  ∃ f fc, decode p.1 = some f ∧ decode p.2 = some fc ∧ f.site = fc.site ∧ fc.Matches g

private theorem stepNode_top_even (s : Nat) (y : BitVec 256) (hev : s % 2 = 0) :
    (stepNode s y).2.2 = 0#1 := by
  unfold stepNode
  rw [if_neg (by omega)]
  rfl

private theorem chain_top_even (h : Hash) (req : Nat → Node129 → Query)
    (x : Node129) (s n : Nat) (hx : s % 2 = 0 → x.2.2 = 0#1) :
    (s + n) % 2 = 0 → (chain h req x s n).2.2 = 0#1 := by
  induction n generalizing x s with
  | zero => simpa only [Nat.add_zero, chain] using hx
  | succ n ih =>
    intro hev
    rw [chain]
    exact ih (stepNode (s + 1) (h (req s x))) (s + 1) (stepNode_top_even (s + 1) _)
      (by rwa [show s + 1 + n = s + (n + 1) by omega])

private theorem chain_pairs (h : Hash) (g : BlindCore.Table Address) (req : Nat → Node129 → Query)
    (actual seed : Node129) (start n : Nat)
    (hact : start % 2 = 0 → actual.2.2 = 0#1)
    (paired : ∀ j, start ≤ j → j < start + n → ∀ x, (j % 2 = 0 → x.2.2 = 0#1) →
      CanonicalPair g (req j x, req j (chain h req seed 0 j)))
    (p : Query × Query) (mem : p ∈ chainChecks h req actual (chain h req seed 0 start) start n) :
    CanonicalPair g p := by
  induction n generalizing start actual with
  | zero => cases mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact paired start le_rfl (by omega) actual hact
    · have step : chain h req seed 0 (start + 1) = stepNode (start + 1) (h (req start (chain h req seed 0 start))) := by
        rw [← chain_add h req seed 0 start 1, Nat.zero_add]
        rfl
      rw [← step] at tail
      exact ih _ _ (stepNode_top_even (start + 1) _) (fun j low high x hx => paired j (by omega) (by omega) x hx) tail

private theorem wots_chain_pairs (t : Tables) (words : Words t.queries) (l : Fin 4) (lf : Nat)
    (leaf : lf < 4096) (tree : BitVec 64) (c : Fin (htL l)) (x : Node129) (start n : Nat)
    (hact : start % 2 = 0 → x.2.2 = 0#1)
    (cap : start + n < 257) (p : Query × Query)
    (mem : p ∈ chainChecks (plantedHash t words) (chainRequest (w0WotsStep l.val lf c.val) tree)
      x (chainNode (plantedHash t words) (skSeedOf t.key) l lf tree c start) start n) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let req := chainRequest (w0WotsStep l.val lf c.val) tree
  let seed := wotsSkF h (skSeedOf t.key) l tree lf c.val
  change p ∈ chainChecks h req x (wotsChainF h l lf c.val tree seed 0 start) start n at mem
  rw [← wots_chain] at mem
  refine chain_pairs h t.low req x seed start n hact (fun j _ small v hv => ?_) p mem
  have ch : c.val < 256 := c.isLt.trans_le ((htL_le_22 l).trans (by decide))
  let a := chainAt l.val lf c.val j tree
  let site := address (w0WotsStep l.val lf c.val j) tree
  let canon := chain h req seed 0 j
  have hwp := wots_planted t.queries t.all t.key t.seeds t.rows words l lf c.val tree leaf ch j (by omega)
  have hcTop : j % 2 = 0 → canon.2.2 = 0#1 := by
    dsimp only [canon, req]; rw [wots_chain]; exact hwp.2
  have dec (val : Node129) (hval : j % 2 = 0 → val.2.2 = 0#1) :
      decode (req j val) = some ⟨site, [(a, SecBlindGame.stepLabel j val)]⟩ :=
    decodeWots l.val lf c.val j (l.isLt.trans (by decide)) leaf ch (by omega) tree val hval
  refine ⟨_, _, dec v hv, dec canon hcTop, rfl, ?_⟩
  intro entry within
  rw [List.mem_singleton] at within
  subst entry
  dsimp only [canon, req]
  rw [wots_chain]
  exact hwp.1

open private xmss_index_lt from ShrincsGolfCandidate.V3.Extraction in
private theorem xmss_pairs (t : Tables) (words : Words t.queries) (l : Fin 4) (tree : BitVec 64)
    (lf : Nat) (leaf : lf < htN l) (x : Node) (auth : Fin (htH l) → Node)
    (p : Query × Query) (mem : p ∈ xmssChecks (plantedHash t words) (skSeedOf t.key) l tree lf x auth) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp mem
  let i := lf / 2 ^ k.val
  let parent := i / 2
  by_cases sibling : i ^^^ 1 < xmssLevelCount (htN l) k.val
  · simp only [← show i = lf / 2 ^ k.val from rfl, if_pos sibling] at hk
    cases read : xmssClimbOptF h l tree lf x auth k.val with
    | none => rw [show xmssClimbOptF (plantedHash t words) l tree lf x auth k.val = none from read] at hk; cases hk
    | some cur =>
      rw [show xmssClimbOptF (plantedHash t words) l tree lf x auth k.val = some cur from read] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      subst p
      have idx : i < xmssLevelCount (htN l) k.val := xmss_index_lt leaf _
      have siblings := child_indices i
      have left : 2 * parent < xmssLevelCount (htN l) k.val := by omega
      have right : 2 * parent + 1 < xmssLevelCount (htN l) k.val := by
        rcases siblings with ⟨_, r⟩
        split at r <;> omega
      have height : htH l ≤ 10 := by fin_cases l <;> decide
      have leaves : htN l ≤ 1024 := by fin_cases l <;> decide
      have count := xmss_count_le (htN l) k.val
      have valid : SecBlindGame.ValidXmssMerge l.val (k.val + 1) parent := by
        simp only [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta, Nat.add_sub_cancel]
        exact ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt k.isLt, right⟩
      let canon := xmssNodeF h (skSeedOf t.key) l tree k.val
      let act := ordered i cur (auth k)
      let ref := ordered i (canon i) (canon (i ^^^ 1))
      have decode (xy : Node × Node) := decodeXmss l.val (k.val + 1) parent (l.isLt.trans (by decide))
        (by omega) (by dsimp only [parent]; omega) valid tree xy.1 xy.2
      refine ⟨_, _, decode act, decode ref, rfl, ?_⟩
      intro entry hr
      have order : ref = (canon (2 * parent), canon (2 * parent + 1)) := ordered_nodes i canon
      rw [order, Nat.add_sub_cancel] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (xmss_planted t.queries t.all t.key t.seeds t.rows words l tree _ _ k.isLt.le left).symm
      · rw [List.mem_singleton] at hr
        subst entry
        exact (xmss_planted t.queries t.all t.key t.seeds t.rows words l tree _ _ k.isLt.le right).symm
  · simp only [← show i = lf / 2 ^ k.val from rfl, if_neg sibling] at hk
    cases hk

private theorem layer_pairs (t : Tables) (words : Words t.queries) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : Node) (p : Query × Query)
    (mem : p ∈ htLayerChecks (plantedHash t words) (skSeedOf t.key) d.treeIdx.val l s claim) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let tree := htTreeAddr d.treeIdx.val l
  let lf := htLeafIdx d.treeIdx.val l
  have within := htLeafIdx_lt_htN d.treeIdx l
  have leaf : lf < 4096 := within.trans_le (by fin_cases l <;> decide)
  have hevW : (htW l - 1) % 2 = 0 := by fin_cases l <;> decide
  have width : htW l ≤ 67 := by fin_cases l <;> decide
  have hwotsSigTop (dig : Node) (c : Fin (htL l)) :
      extractDigit l dig.1 dig.2 c % 2 = 0 → (wotsSig129 l dig.1 dig.2 s c).2.2 = 0#1 := by
    intro hev
    change unpackWideBit (wotsSlotWide l dig.1 dig.2) s.hi c = 0#1
    have hf : wotsSlotWide l dig.1 dig.2 c = false := by
      simp only [wotsSlotWide, wotsStepWide, decide_eq_false_iff_not]; omega
    simp [unpackWideBit, hf]
  rcases List.mem_cons.mp mem with rfl | rest
  · let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
    have hactTop : ∀ c : Fin (htL l), (wotsEnds h l lf tree s dig c).2.2 = 0#1 := by
      intro c
      unfold wotsEnds
      rw [← wots_chain]
      have bound := extractDigit_le_w_sub_one l dig.1 dig.2 c
      exact chain_top_even h _ _ _ _ (hwotsSigTop dig c) (by rwa [Nat.add_sub_cancel' bound])
    have hcanTop : ∀ c : Fin (htL l), (chainNode h (skSeedOf t.key) l lf tree c (htW l - 1)).2.2 = 0#1 := by
      intro c
      exact (wots_planted t.queries t.all t.key t.seeds t.rows words l lf c.val tree leaf
        (c.isLt.trans_le ((htL_le_22 l).trans (by decide))) (htW l - 1) (by omega)).2 hevW
    have dec := decodeCompress l lf leaf tree
    refine ⟨_, _, dec _ hactTop, dec _ hcanTop, rfl, ?_⟩
    intro entry seen
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp seen
    have hwp := (wots_planted t.queries t.all t.key t.seeds t.rows words l lf c.val tree leaf
      (c.isLt.trans_le ((htL_le_22 l).trans (by decide))) (htW l - 1) (by omega)).1
    simpa only [SecBlindGame.stepLabel, hevW, ↓reduceIte, chainNode, Tables.low, plantedHash] using hwp
  · rcases List.mem_append.mp rest with xmss | chain
    · exact xmss_pairs t words l tree lf within _ s.auth p xmss
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp chain
      let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
      let step := extractDigit l dig.1 dig.2 c
      have bound : step ≤ htW l - 1 := extractDigit_le_w_sub_one l dig.1 dig.2 c
      exact wots_chain_pairs t words l lf leaf tree c _ step (htW l - 1 - step)
        (hwotsSigTop dig c) (by omega) p hc

private theorem bgsCAt_odd' (ri d : Nat) (hd : d ≤ bgsDepth ri) : bgsCAt ri d % 2 = 1 := by
  by_cases h7 : ri = 7
  · subst ri; change d ≤ 5 at hd; interval_cases d <;> decide
  · have d6 : d ≤ 6 := by simpa only [bgsDepth, if_neg h7] using hd
    interval_cases d <;> simp [bgsCAt, h7, bgsC6]

private theorem guard_chain_pairs (t : Tables) (words : Words t.queries)
    (ri ow lf : Nat) (tree : BitVec 64) (round : ri < 8) (owner : ow < 64) (leaf : lf < 64)
    (x : Node129) (start n : Nat) (hact : start % 2 = 0 → x.2.2 = 0#1)
    (cap : start + n ≤ 16) (p : Query × Query)
    (mem : let h := plantedHash t words
      let req := chainRequest (w0BgsGuard ri ow lf) tree
      p ∈ chainChecks h req x (chain h req (bgsSkLeafF h (skSeedOf t.key) tree ri ow lf) 0 start) start n) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let req := chainRequest (w0BgsGuard ri ow lf) tree
  let seed := bgsSkLeafF h (skSeedOf t.key) tree ri ow lf
  refine chain_pairs h t.low req x seed start n hact (fun j _ small v hv => ?_) p mem
  let a := guardAt ri ow lf j tree
  let site := address (w0BgsGuard ri ow lf j) tree
  let canon := chain h req seed 0 j
  have hgp := guard_planted t.queries t.all t.key t.seeds t.rows words ri ow lf tree round owner leaf j (by omega)
  have hcTop : j % 2 = 0 → canon.2.2 = 0#1 := by
    dsimp only [canon, req]; rw [guard_chain]; exact hgp.2
  have dec (val : Node129) (hval : j % 2 = 0 → val.2.2 = 0#1) :
      decode (req j val) = some ⟨site, [(a, SecBlindGame.stepLabel j val)]⟩ :=
    decodeGuard ri ow lf j round owner leaf (by omega) tree val hval
  refine ⟨_, _, dec v hv, dec canon hcTop, rfl, ?_⟩
  intro entry within
  rw [List.mem_singleton] at within
  subst entry
  dsimp only [canon, req]
  rw [guard_chain]
  exact hgp.1

private theorem edge_chain_pairs (t : Tables) (words : Words t.queries)
    (ri ow d i : Nat) (tree : BitVec 64) (round : ri < 8) (owner : ow < 64) (dep : d < bgsDepth ri)
    (index : i < 2 ^ (d + 1)) (x : Node129) (start n : Nat)
    (hact : start % 2 = 0 → x.2.2 = 0#1) (cap : start + n ≤ 16) (p : Query × Query)
    (mem : let h := plantedHash t words
      let req := chainRequest (w0BgsEdge ri ow d i) tree
      let seed := bgsOwnerNodeF h (skSeedOf t.key) tree ri ow (bgsNextRootsF h (skSeedOf t.key) tree ri) (d + 1) i
      p ∈ chainChecks h req x (chain h req seed 0 start) start n) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let req := chainRequest (w0BgsEdge ri ow d i) tree
  let seed := bgsOwnerNodeF h (skSeedOf t.key) tree ri ow (bgsNextRootsF h (skSeedOf t.key) tree ri) (d + 1) i
  have depth := (bgs_depth_bounds ri).2
  have idx : i < 128 := index.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d + 1 ≤ 7))
  have hown := bgsOwnerCanonical t.queries t.all t.key t.seeds t.rows words ri ow tree round owner _ _ (by omega) index (Nat.succ_pos d)
  refine chain_pairs h t.low req x seed start n hact (fun j _ small v hv => ?_) p mem
  let a := edgeAt ri ow d i j tree
  let site := address (w0BgsEdge ri ow d i j) tree
  let canon := chain h req seed 0 j
  have hep := edge_planted t.queries t.all t.key t.seeds t.rows words ri ow d i tree round owner (by omega) idx seed hown.1 hown.2 j (by omega)
  have hcTop : j % 2 = 0 → canon.2.2 = 0#1 := by
    dsimp only [canon, req]; rw [edge_chain]; exact hep.2
  have dec (val : Node129) (hval : j % 2 = 0 → val.2.2 = 0#1) :
      decode (req j val) = some ⟨site, [(a, SecBlindGame.stepLabel j val)]⟩ :=
    decodeEdge ri ow d i j round owner (by omega) idx (by omega) tree val hval
  refine ⟨_, _, dec v hv, dec canon hcTop, rfl, ?_⟩
  intro entry within
  rw [List.mem_singleton] at within
  subst entry
  dsimp only [canon, req]
  rw [edge_chain]
  exact hep.1

open private mergeInputs from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem bgs_merge_pair (t : Tables) (words : Words t.queries)
    (ri ow d i : Nat) (tree : BitVec 64) (round : ri < 8) (owner : ow < 64) (dep : d < bgsDepth ri)
    (index : i < 2 ^ (d + 1)) (x y : Node129) :
    let h := plantedHash t words
    let seed := bgsOwnerNodeF h (skSeedOf t.key) tree ri ow (bgsNextRootsF h (skSeedOf t.key) tree ri) (d + 1)
    let e := fun a => chain h (chainRequest (w0BgsEdge ri ow d a) tree) (seed a) 0 (bgsCAt ri d)
    let req := mergeRequest129 (w0BgsMerge ri ow d (i / 2)) tree
    CanonicalPair t.low (req (ordered i x y), req (ordered i (e i) (e (i ^^^ 1)))) := by
  intro h seed e req
  rw [ordered_nodes i e]
  have depth := (bgs_depth_bounds ri).2
  have powBound : 2 ^ (d + 1) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show d + 1 ≤ 6 by omega)
  have right : 2 * (i / 2) + 1 < 2 ^ (d + 1) := by
    rw [pow_succ] at index ⊢
    omega
  have left : 2 * (i / 2) < 2 ^ (d + 1) := by omega
  have hodd : bgsCAt ri d % 2 = 1 := bgsCAt_odd' ri d dep.le
  have dec (xy : Node129 × Node129) : decode (req xy) = some
      ⟨address (w0BgsMerge ri ow d (i / 2)) tree, mergeInputs ri ow d (i / 2) tree xy.1 xy.2⟩ :=
    decodeMerge ri ow d (i / 2) round owner dep (by omega) tree xy.1 xy.2
  refine ⟨_, _, dec _, dec _, rfl, ?_⟩
  have label (a : Nat) (inside : a < 2 ^ (d + 1)) :
      t.low (edgeAt ri ow d a (bgsCAt ri d) tree) = encodeNode129 (e a) := by
    dsimp only [e]
    rw [edge_chain]
    have hown := bgsOwnerCanonical t.queries t.all t.key t.seeds t.rows words ri ow tree round owner _ _
      (by omega) inside (Nat.succ_pos d)
    have hep := (edge_planted t.queries t.all t.key t.seeds t.rows words ri ow d a tree round owner (by omega)
      (by omega) (seed a) hown.1 hown.2 _ (smallBgsCapacity ri d dep.le).2.le).1
    simpa only [SecBlindGame.stepLabel, show ¬ (bgsCAt ri d % 2 = 0) by omega, ↓reduceIte,
      BlindCore.Label.Matches, Tables.low, h, plantedHash] using hep
  intro inp mem
  simp only [mergeInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact label _ left
  · exact label _ right

open private leafInputs from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem bgs_leaf_pair (t : Tables) (words : Words t.queries)
    (ri ow lf : Nat) (tree : BitVec 64) (round : ri < 8) (owner : ow < 64) (leaf : lf < 64)
    (x y : Node129) (last : ri < 7 ∨ y = (0#64, 0#64, 0#1)) :
    let h := plantedHash t words
    let seed := bgsSkLeafF h (skSeedOf t.key) tree ri ow lf
    let e := chain h (chainRequest (w0BgsGuard ri ow lf) tree) seed 0 (bgsCAt ri (bgsDepth ri))
    let next := bgsNextRootsF h (skSeedOf t.key) tree ri lf
    CanonicalPair t.low (reqBgsLeaf ri ow lf tree x y, reqBgsLeaf ri ow lf tree e next) := by
  intro h seed e next
  have stop : ri < 7 ∨ next = (0#64, 0#64, 0#1) :=
    or_iff_not_imp_left.mpr fun no => by simp only [next, bgsNextRootsF, if_neg no]
  have hodd : bgsCAt ri (bgsDepth ri) % 2 = 1 := bgsCAt_odd' ri (bgsDepth ri) le_rfl
  refine ⟨_, _, decodeLeaf ri ow lf round owner leaf tree x y last,
    decodeLeaf ri ow lf round owner leaf tree e next stop, rfl, ?_⟩
  intro inp mem
  simp only [leafInputs, List.mem_cons] at mem
  rcases mem with rfl | rest
  · change t.low (guardAt ri ow lf (bgsCAt ri (bgsDepth ri)) tree) = encodeNode129 e
    dsimp only [e]
    rw [guard_chain]
    have hgp := (guard_planted t.queries t.all t.key t.seeds t.rows words ri ow lf tree round owner leaf
      _ (smallBgsCapacity ri (bgsDepth ri) le_rfl).2.le).1
    simpa only [SecBlindGame.stepLabel, show ¬ (bgsCAt ri (bgsDepth ri) % 2 = 0) by omega, ↓reduceIte,
      BlindCore.Label.Matches, Tables.low, seed, h, plantedHash] using hgp
  · by_cases earlier : ri < 7
    · rw [if_pos earlier, List.mem_singleton] at rest
      subst inp
      change t.low (ownerAt (ri + 1) lf 0 0 tree) = encodeNode129 next
      have canon := round_planted t.queries t.all t.key t.seeds t.rows words (ri + 1) lf tree (by omega) leaf
      rw [if_pos (by omega)] at canon
      simpa only [next, bgsNextRootsF, if_pos earlier, h, plantedHash, Tables.low] using canon.symm
    · simp [earlier] at rest

private theorem bgs_top_pair (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (level i : Nat) (small : level < 4) (idx : i < 2 ^ (level + 1)) (x y : Node) :
    let canon := bgsTopNodeF (plantedHash t words) (skSeedOf t.key) tree (level + 1)
    let req := mergeRequest (w0BgsTopMerge level (i / 2)) tree
    CanonicalPair t.low (req (ordered i x y), req (ordered i (canon i) (canon (i ^^^ 1)))) := by
  intro canon req
  rw [ordered_nodes i canon]
  have parent : i / 2 < 2 ^ level := by rw [pow_succ] at idx; omega
  have left : 2 * (i / 2) < 2 ^ (level + 1) := by omega
  have right : 2 * (i / 2) + 1 < 2 ^ (level + 1) := by rw [pow_succ] at idx ⊢; omega
  have dec (xy : Node × Node) :
      decode (req xy) = some
        ⟨address (w0BgsTopMerge level (i / 2)) tree,
          [(topAt (level + 1) (2 * (i / 2)) tree, .inl (encodeNode xy.1)),
            (topAt (level + 1) (2 * (i / 2) + 1) tree, .inl (encodeNode xy.2))]⟩ :=
    decodeTop level (i / 2) small parent tree xy.1 xy.2
  refine ⟨_, _, dec _, dec _, rfl, ?_⟩
  intro entry hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (bgs_top_planted t.queries t.all t.key t.seeds t.rows words tree _ _ (by omega) left).symm
  · exact (bgs_top_planted t.queries t.all t.key t.seeds t.rows words tree _ _ (by omega) right).symm

private theorem bgs_top_pairs (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (idx : Fin 16) (path : Fin 4 → Node) (root : Node) (p : Query × Query)
    (mem : p ∈ topChecks (plantedHash t words) (skSeedOf t.key) tree idx.val path root) :
    CanonicalPair t.low p := by
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp mem
  have small := List.mem_range.mp hk
  have bound : idx.val / 2 ^ k < 2 ^ (3 - k + 1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
    rw [← pow_add, show 3 - k + 1 + k = 4 by omega]
    exact idx.isLt
  rw [← eq]
  have level : 4 - k = 3 - k + 1 := by omega
  simp only [level, dif_pos small]
  exact bgs_top_pair t words tree (3 - k) (idx.val / 2 ^ k) (by omega) bound _ _

private theorem bgs_merge_pair_of_capacity (t : Tables) (words : Words t.queries)
    (ri ow d i : Nat) (tree : BitVec 64) (round : ri < 8) (owner : ow < 64) (dep : d < bgsDepth ri)
    (index : i < 2 ^ (d + 1)) (cap : Nat) (capacity : bgsCAt ri d = cap) (x y : Node129) :
    let h := plantedHash t words
    let seed := bgsOwnerNodeF h (skSeedOf t.key) tree ri ow (bgsNextRootsF h (skSeedOf t.key) tree ri) (d + 1)
    let e := fun a => chain h (chainRequest (w0BgsEdge ri ow d a) tree) (seed a) 0 cap
    let req := mergeRequest129 (w0BgsMerge ri ow d (i / 2)) tree
    CanonicalPair t.low (req (ordered i x y), req (ordered i (e i) (e (i ^^^ 1)))) := by
  subst cap
  exact bgs_merge_pair t words ri ow d i tree round owner dep index x y

open private bgsCAt_six from ShrincsGolfCandidate.V3.Extraction in
private theorem bgs_round_pairs6 (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (owner : ow < 64) (leaf : lf < 2 ^ 6) (cw : Fin 6804)
    (s : BgsRound6Sig) (child : Node129) (p : Query × Query)
    (mem : p ∈ bgsRoundChecks6 (plantedHash t words) (skSeedOf t.key) tree ri ow lf cw s child) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  have depth : bgsDepth ri.val = 6 := by simp only [bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)]
  have guardCap : bgsCAt ri.val (bgsDepth ri.val) = 11 := by
    rw [depth]
    change bgsCAt ri.val (6 : Fin 7).val = 11
    rw [bgsCAt_six ri (6 : Fin 7)]
    rfl
  let e := unrankCw6 cw ⟨6, by decide⟩
  have bound : e ≤ 11 := unrankCw6_bounds cw ⟨6, by decide⟩
  rcases List.mem_cons.mp mem with rfl | rest
  · have hc := bgs_leaf_pair t words ri.val ow lf tree (ri.isLt.trans (by decide)) owner (by omega)
      (chain h (chainRequest (w0BgsGuard ri.val ow lf) tree) (bgs6Guard129 cw s) (11 - e) e) child
      (Or.inl ri.isLt)
    rw [guardCap] at hc
    exact hc
  · rcases List.mem_append.mp rest with guard | edge
    · have hguardTop : (11 - e) % 2 = 0 → (bgs6Guard129 cw s).2.2 = 0#1 := by
        intro hev
        change unpackWideBit (bgs6SlotWide cw) s.hi 0 = 0#1
        have hf : bgs6SlotWide cw 0 = false := by
          simp only [bgs6SlotWide, stepWide, decide_eq_false_iff_not]; dsimp only [e] at hev; omega
        simp [unpackWideBit, hf]
      exact guard_chain_pairs t words ri.val ow lf tree (ri.isLt.trans (by decide)) owner (by omega)
        _ (11 - e) e hguardTop (by omega) p guard
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp edge
      let d : Fin 7 := ⟨5 - k.val, by omega⟩
      let i := lf / 2 ^ k.val
      have de : d.val < bgsDepth ri.val := by rw [depth]; dsimp only [d]; omega
      have dc : bgsCAt ri.val d.val = bgsC6 d := bgsCAt_six ri d
      have shift : 6 - k.val = d.val + 1 := by dsimp only [d]; omega
      have ix : i < 2 ^ (d.val + 1) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k.val)).mpr
        rw [← pow_add, ← shift, Nat.sub_add_cancel (by have := k.isLt; omega)]
        exact leaf
      have sx : i ^^^ 1 < 2 ^ (d.val + 1) := by
        rw [← shift]
        exact sibling_lt_pow leaf k.isLt
      have ec := unrankCw6_bounds cw d
      have cap := bgsC6_le d
      rcases List.mem_cons.mp hk with eq | chains
      · subst p
        exact bgs_merge_pair_of_capacity t words ri.val ow d.val i tree (ri.isLt.trans (by decide)) owner de ix _ dc _ _
      · rcases List.mem_append.mp chains with path | sibling
        · have hpathTop : 0 % 2 = 0 → (bgsVerifyClimbEdge6F h tree ri ow lf cw s
              (node128To129 (loNode (h (reqBgsLeaf ri.val ow lf tree
                (chain h (chainRequest (w0BgsGuard ri.val ow lf) tree) (bgs6Guard129 cw s) (11 - e) e) child))))
              k.val).2.2 = 0#1 := by
            intro _
            cases hk0 : k.val with
            | zero => rfl
            | succ m =>
              rw [bgsVerifyClimbEdge6F, dif_pos (by omega)]
              dsimp only
              rw [if_neg (by omega)]
              rfl
          exact edge_chain_pairs t words ri.val ow d.val i tree (ri.isLt.trans (by decide)) owner de ix
            _ 0 (bgsC6 d) hpathTop (by omega) p path
        · have hsibTop : (bgsC6 d - unrankCw6 cw d) % 2 = 0 → (bgs6Edge129 cw s k).2.2 = 0#1 := by
            intro hev
            change unpackWideBit (bgs6SlotWide cw) s.hi ⟨k.val + 1, by omega⟩ = 0#1
            have hf : bgs6SlotWide cw ⟨k.val + 1, by omega⟩ = false := by
              simp only [bgs6SlotWide, stepWide, decide_eq_false_iff_not]
              dsimp only [d] at hev; omega
            simp [unpackWideBit, hf]
          exact edge_chain_pairs t words ri.val ow d.val (i ^^^ 1) tree (ri.isLt.trans (by decide))
            owner de sx _ (bgsC6 d - unrankCw6 cw d) (unrankCw6 cw d) hsibTop (by omega) p sibling

open private bgsCAt_five from ShrincsGolfCandidate.V3.Extraction in
private theorem bgs_round_pairs5 (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (ow lf : Nat) (owner : ow < 64) (leaf : lf < 2 ^ 5) (cw : Fin 3404)
    (s : BgsRound5Sig) (child : Node129) (last : child = (0#64, 0#64, 0#1)) (p : Query × Query)
    (mem : p ∈ bgsRoundChecks5 (plantedHash t words) (skSeedOf t.key) tree ow lf cw s child) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  have depth : bgsDepth 7 = 5 := rfl
  have guardCap : bgsCAt 7 (bgsDepth 7) = 13 := by
    rw [depth]
    rfl
  let e := unrankCw5 cw ⟨5, by decide⟩
  have bound : e ≤ 13 := unrankCw5_bounds cw ⟨5, by decide⟩
  rcases List.mem_cons.mp mem with rfl | rest
  · have hc := bgs_leaf_pair t words 7 ow lf tree (by decide) owner (by omega)
      (chain h (chainRequest (w0BgsGuard 7 ow lf) tree) (bgs5Guard129 cw s) (13 - e) e) child
      (Or.inr last)
    rw [guardCap] at hc
    exact hc
  · rcases List.mem_append.mp rest with guard | edge
    · have hguardTop : (13 - e) % 2 = 0 → (bgs5Guard129 cw s).2.2 = 0#1 := by
        intro hev
        change unpackWideBit (bgs5SlotWide cw) s.hi 0 = 0#1
        have hf : bgs5SlotWide cw 0 = false := by
          simp only [bgs5SlotWide, stepWide, decide_eq_false_iff_not]; dsimp only [e] at hev; omega
        simp [unpackWideBit, hf]
      exact guard_chain_pairs t words 7 ow lf tree (by decide) owner (by omega)
        _ (13 - e) e hguardTop (by omega) p guard
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp edge
      let d : Fin 6 := ⟨4 - k.val, by omega⟩
      let i := lf / 2 ^ k.val
      have de : d.val < bgsDepth 7 := by rw [depth]; dsimp only [d]; omega
      have dc : bgsCAt 7 d.val = bgsC5 d := bgsCAt_five d
      have shift : 5 - k.val = d.val + 1 := by dsimp only [d]; omega
      have ix : i < 2 ^ (d.val + 1) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k.val)).mpr
        rw [← pow_add, ← shift, Nat.sub_add_cancel (by have := k.isLt; omega)]
        exact leaf
      have sx : i ^^^ 1 < 2 ^ (d.val + 1) := by
        rw [← shift]
        exact sibling_lt_pow leaf k.isLt
      have ec := unrankCw5_bounds cw d
      have cap := bgsC5_le d
      rcases List.mem_cons.mp hk with eq | chains
      · subst p
        exact bgs_merge_pair_of_capacity t words 7 ow d.val i tree (by decide) owner de ix _ dc _ _
      · rcases List.mem_append.mp chains with path | sibling
        · have hpathTop : 0 % 2 = 0 → (bgsVerifyClimbEdge5F h tree ow lf cw s
              (node128To129 (loNode (h (reqBgsLeaf 7 ow lf tree
                (chain h (chainRequest (w0BgsGuard 7 ow lf) tree) (bgs5Guard129 cw s) (13 - e) e) child))))
              k.val).2.2 = 0#1 := by
            intro _
            cases hk0 : k.val with
            | zero => rfl
            | succ m =>
              rw [bgsVerifyClimbEdge5F, dif_pos (by omega)]
              dsimp only
              rw [if_neg (by omega)]
              rfl
          exact edge_chain_pairs t words 7 ow d.val i tree (by decide) owner de ix
            _ 0 (bgsC5 d) hpathTop (by omega) p path
        · have hsibTop : (bgsC5 d - unrankCw5 cw d) % 2 = 0 → (bgs5Edge129 cw s k).2.2 = 0#1 := by
            intro hev
            change unpackWideBit (bgs5SlotWide cw) s.hi ⟨k.val + 1, by omega⟩ = 0#1
            have hf : bgs5SlotWide cw ⟨k.val + 1, by omega⟩ = false := by
              simp only [bgs5SlotWide, stepWide, decide_eq_false_iff_not]
              dsimp only [d] at hev; omega
            simp [unpackWideBit, hf]
          exact edge_chain_pairs t words 7 ow d.val (i ^^^ 1) tree (by decide)
            owner de sx _ (bgsC5 d - unrankCw5 cw d) (unrankCw5 cw d) hsibTop (by omega) p sibling

private theorem bgs_pairs (t : Tables) (words : Words t.queries)
    (d : HMsgDecoded) (s : Sig) (p : Query × Query)
    (mem : p ∈ bgsChecks (plantedHash t words) (skSeedOf t.key) d s.uPath s.bgs6 s.bgs7) :
    CanonicalPair t.low p := by
  rcases List.mem_append.mp mem with top | rounds
  · exact bgs_top_pairs t words (bgsTree d) d.uIdx s.uPath _ p top
  · rcases List.mem_append.mp rounds with last | earlier
    · exact bgs_round_pairs5 t words _ _ _ (d.leaves6 6).isLt d.leaf7.isLt _ _ _ rfl p last
    · obtain ⟨ri, _, hit⟩ := List.mem_flatMap.mp earlier
      exact bgs_round_pairs6 t words _ ri _ _ (roundOwner_lt d ri) (d.leaves6 ri).isLt _ _ _ p hit

private def GrindPrefix (t : Tables) (s : SecBlindGame.State Address) (d : HMsgDecoded) (l : Fin 4)
    (c : Nat) : Prop :=
  ∀ j ≤ c, s.cache (wotsWire t.low d l j) ≠ none

private theorem GrindPrefix.extend {t : Tables} {s next : SecBlindGame.State Address}
    {d : HMsgDecoded} {l : Fin 4} {c : Nat} (knownPrefix : GrindPrefix t s d l c) (cache : CacheExtends s next) :
    GrindPrefix t next d l c := by
  intro j hj empty
  cases eq : s.cache (wotsWire t.low d l j) with
  | none => exact knownPrefix j hj eq
  | some value => exact Option.some_ne_none value ((cache _ value eq).symm.trans empty)

private def GrindSite (t : Tables) (s : SecBlindGame.State Address) (a : Address) : Prop :=
  a = keygenRoot ∨ (∃ d l, a = htInputSite d l) ∨ (∃ d, a ∈ bgsOpens d) ∨
    ∃ d l c, wotsStop t.low t.residual d l = some c ∧ GrindPrefix t s d l c ∧
      a ∈ layerOpens d l (t.residual (wotsWire t.low d l c))

private abbrev GrindWithin (t : Tables) (s : SecBlindGame.State Address) : Prop :=
  SecBlindGame.Within (fun a => BoundedSite a → GrindSite t s a) s

private theorem GrindSite.extend {t : Tables} {s next : SecBlindGame.State Address} {a : Address}
    (site : GrindSite t s a) (cache : CacheExtends s next) : GrindSite t next a := by
  rcases site with keygen | input | bgs | ⟨d, l, c, stop, knownPrefix, opened⟩
  · exact Or.inl keygen
  · exact Or.inr (Or.inl input)
  · exact Or.inr (Or.inr (Or.inl bgs))
  · exact Or.inr (Or.inr (Or.inr ⟨d, l, c, stop, knownPrefix.extend cache, opened⟩))

private theorem grindSite_closed (t : Tables) (s : SecBlindGame.State Address) (q : Query) (f : Frame Address)
    (p : Address × BlindCore.Label) (decoded : decode q = some f) (head : f.inputs.head? = some p)
    (needed : BoundedSite f.site) (visible : GrindSite t s p.1) : GrindSite t s f.site := by
  have mem := head_mem head
  rcases visible with keygen | ⟨d, l, input⟩ | ⟨d, bgs⟩ | ⟨d, l, c, stop, known, opened⟩
  · exact (keygen_not_input decoded p mem keygen).elim
  · exact (htInput_not_input d l q f p decoded mem input).elim
  · exact Or.inr (Or.inr (Or.inl ⟨d, bgsOpens_closed_bound d q f p decoded head needed.1 bgs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d, l, c, stop, known,
      layerOpens_closed_bound d l _ q f p decoded head needed.2 opened⟩))

private theorem request_grindSites (t : Tables) (q : Query) (s : SecBlindGame.State Address)
    (prior : GrindWithin t s) (out : BitVec 256 × SecBlindGame.State Address)
    (ran : out ∈ support (SecBlindGame.request decode t.high q s)) : GrindWithin t out.2 := by
  have cache : CacheExtends s out.2 := by
    rcases request_cache_change t.high q s out ran with same | ⟨empty, changeCache⟩
    · intro p y old
      rwa [same]
    · intro p y old
      have ne : p ≠ q := by rintro rfl; rw [empty] at old; cases old
      rw [changeCache, QueryCache.cacheQuery_of_ne _ _ ne]
      exact old
  have source : SecBlindGame.Within (fun a => BoundedSite a → GrindSite t s a) out.2 := by
    refine SecBlindGame.request_within_from_seen decode t.high q s _ prior ?_ out ran
    intro f decoded visible needed
    obtain ⟨p, mem⟩ := frame_has_input decoded
    cases eq : f.inputs with
    | nil => rw [eq] at mem; cases mem
    | cons a rest =>
      have head : f.inputs.head? = some a := by rw [eq]; rfl
      obtain ⟨v, read, _⟩ := visible a (head_mem head)
      have seen : s.seen a.1 ≠ none := by rw [read]; exact Option.some_ne_none _
      exact grindSite_closed t s q f a decoded head needed
        (prior a.1 seen (BoundedSite.parent decoded needed (head_mem head)))
  exact fun a seen needed => (source a seen needed).extend cache

open private coherent_reveal from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem openLayer_grindSites (t : Tables) (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode t.low t.residual s)
    (prior : GrindWithin t s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode t.low t.residual next ∧
      GrindWithin t next ∧
      ((simulateQ (BlindCore.fixedMonitor t.low t.residual) (openLayer d l s)).run (s.seen, bad)) =
        pure ((signLayerReceipt t.low t.residual d l, grindCalls (htGm l + 1) (wotsStop t.low t.residual d l), next),
          next.seen, bad) := by
  let g := t.low
  let r := t.residual
  let input := htInputSite d l
  let circuit : SecBlindGame.State Address := {s with seen := Function.update s.seen input (some (g input))}
  let wire := wotsWire g d l
  have view : wotsWire (recordTable circuit.seen) d l = wire := by
    funext c
    simp only [wire, wotsWire, nodeAt, input, recordTable, circuit, Function.update_self, Option.getD_some]
  have noFrame (c : Nat) : decode (wire c) = none :=
    decode_kind_nine (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  have coherentCircuit := coherent_reveal valid input
  obtain ⟨next, same, validNext, grind⟩ := readWotsGrind_fixed g r wire l noFrame
    (htGm l + 1) 0 circuit bad coherentCircuit
  have step :
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind wire l (htGm l + 1) 0 circuit)).run
        (circuit.seen, bad)) =
        pure (((wotsStop g r d l).map (fun c => (c, r (wire c))), next), next.seen, bad) := grind
  obtain ⟨kept, knownPrefix, _⟩ := readWotsGrind_cache g r wire l noFrame (htGm l + 1) 0 circuit bad
    coherentCircuit (((wotsStop g r d l).map (fun c => (c, r (wire c))), next), next.seen, bad)
    (by rw [step, mem_support_pure_iff])
  have source : GrindWithin t next := by
    intro a seen needed
    change next.seen a ≠ none at seen
    rw [same] at seen
    by_cases eq : a = input
    · exact Or.inr (Or.inl ⟨d, l, eq⟩)
    · exact (prior a (by simpa only [circuit, Function.update_of_ne eq] using seen) needed).extend kept
  simp only [openLayer, simulateQ_bind, StateT.run_bind]
  have reveal :
      ((simulateQ (BlindCore.fixedMonitor g r) (SecBlindGame.disclose input)).run (s.seen, bad)) =
        pure (g input, circuit.seen, bad) := rfl
  change ∃ _, _ ∧ _ ∧ (((simulateQ (BlindCore.fixedMonitor g r) (SecBlindGame.disclose input)).run
    (s.seen, bad)) >>= _) = _
  rw [reveal, pure_bind]
  change ∃ _, _ ∧ _ ∧ (((simulateQ (BlindCore.fixedMonitor g r)
    (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l (htGm l + 1) 0 circuit)).run
      (circuit.seen, bad)) >>= _) = _
  rw [view, step, pure_bind]
  have receipt : signLayerReceipt g r d l = (wotsStop g r d l).map
      (fun c => layerReceipt g d l c (r (wire c))) := by
    unfold signLayerReceipt wotsStop
    cases findWotsCtrF r l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l)
      (nodeAt g (htInputSite d l)) <;> rfl
  change ∃ _, _ ∧ _ ∧ _ = pure ((signLayerReceipt g r d l, grindCalls _ (wotsStop g r d l), _), _, _)
  rw [receipt]
  cases found : wotsStop g r d l with
  | none => exact ⟨next, validNext, source, rfl⟩
  | some c =>
    let ans := r (wire c)
    let sites := layerOpens d l ans
    let final : SecBlindGame.State Address := {next with seen := installLabels g sites next.seen}
    have keepCache : CacheExtends next final := fun _ _ h => h
    have known : GrindPrefix t final d l c := by
      intro j hj
      have bound := (findCtrAux_some (WotsTest r wire l) (htGm l + 1) 0 c found).2.1
      have eq := knownPrefix j (Nat.zero_le _) (by omega) (fun k hk =>
        Nat.le_trans hj (Nat.le_of_eq (Option.some.inj (found.symm.trans hk))))
      change final.cache (wire j) ≠ none
      exact fun empty => Option.some_ne_none _ (eq.symm.trans empty)
    refine ⟨final, installLabels_coherent g r next validNext sites, ?_, ?_⟩
    · intro a seen needed
      by_cases opened : a ∈ sites
      · exact Or.inr (Or.inr (Or.inr ⟨d, l, c, found, known, opened⟩))
      · have kept := source a (by simpa only [final, installLabels, if_neg opened] using seen) needed
        exact kept.extend keepCache
    · simp only [Option.map_some, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
        simulateQ_pure, StateT.run_pure, layerReceipt_installed, grindCalls, Option.getD_some,
        Nat.succ_eq_add_one, sites, ans, final, g]

private theorem sign_grindSites (t : Tables) (row : Row) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode t.low t.residual s) (prior : GrindWithin t s)
    (out : (Option (Bytes 2935) × Nat × SecBlindGame.State Address) × BindingState)
    (ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual) (openSign row s)).run (s.seen, bad))) :
    GrindWithin t out.1.2.2 := by
  cases stop : SecAdvance.stop row with
  | none =>
    simp only [openSign, stop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
    subst out
    exact prior
  | some ctr =>
    simp only [openSign, stop] at ran
    generalize decodeHMsg (row.2 (Fin.ofNat _ ctr)) = d at ran
    obtain ⟨s0, valid0, sites0, step0⟩ := openLayer_grindSites t d 0 s bad valid prior
    simp only [simulateQ_bind, StateT.run_bind, step0, pure_bind] at ran
    cases t0 : signLayerReceipt t.low t.residual d 0 with
    | none =>
      simp only [t0, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
      subst out
      exact sites0
    | some l0 =>
      obtain ⟨s1, valid1, sites1, step1⟩ := openLayer_grindSites t d 1 s0 bad valid0 sites0
      simp only [t0, simulateQ_bind, StateT.run_bind, step1, pure_bind] at ran
      cases t1 : signLayerReceipt t.low t.residual d 1 with
      | none =>
        simp only [t1, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
        subst out
        exact sites1
      | some l1 =>
        obtain ⟨s2, valid2, sites2, step2⟩ := openLayer_grindSites t d 2 s1 bad valid1 sites1
        simp only [t1, simulateQ_bind, StateT.run_bind, step2, pure_bind] at ran
        cases t2 : signLayerReceipt t.low t.residual d 2 with
        | none =>
          simp only [t2, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
          subst out
          exact sites2
        | some l2 =>
          obtain ⟨s3, _, sites3, step3⟩ := openLayer_grindSites t d 3 s2 bad valid2 sites2
          simp only [t2, simulateQ_bind, StateT.run_bind, step3, pure_bind] at ran
          cases t3 : signLayerReceipt t.low t.residual d 3 with
          | none =>
            simp only [t3, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst out
            exact sites3
          | some l3 =>
            simp only [t3, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
              simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst out
            intro a seen needed
            by_cases opened : a ∈ bgsOpens d
            · exact Or.inr (Or.inr (Or.inl ⟨d, opened⟩))
            · have old := sites3 a (by simpa only [installLabels, if_neg opened] using seen) needed
              exact old.extend (fun _ _ h => h)

private theorem fixedStep_grindSites (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (sites : GrindWithin t s.1.circuit)
    (out : Option (GameSpec.Range q) × MonitorState) (ran : out ∈ support (executeStep t q s)) :
    GrindWithin t out.2.1.circuit := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact sites
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at ran
      subst out
      exact sites
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        exact sites
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        exact request_grindSites t q s.circuit sites x.1 (fixedRuns_support t.low t.residual _ _ x step)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at ran
      subst out
      exact sites
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      have exposure := sign_grindSites t row.1 s.circuit bad sound sites step opened
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact exposure

open private coherent_reveal from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem fixedGame_grindSites (t : Tables) (a : V3Adversary) (Q : Nat)
    (out : Option GameOutput × MonitorState) (ran : out ∈ support (executeGame t a Q))
    (clear : ¬ MonitorHit t out.2) : GrindWithin t out.2.1.circuit := by
  have traverse {α : Type} (p : OracleComp GameSpec α) (s : MonitorState)
      (valid : CircuitValid t s) (sites : GrindWithin t s.1.circuit)
      (out : Option α × MonitorState) (ran : out ∈ support (executeRun t p s))
      (clear : ¬ MonitorHit t out.2) : GrindWithin t out.2.1.circuit := by
    induction p using OracleComp.inductionOn generalizing s with
    | pure x =>
      simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
      subst out
      exact sites
    | query_bind q f ih =>
      simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
      obtain ⟨⟨response, next⟩, step, tail⟩ := ran
      have preserved := fixedStep_grindSites t q s valid sites _ step
      cases response with
      | none =>
        rw [mem_support_pure_iff] at tail
        subst out
        exact preserved
      | some x =>
        have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
          clear (executeRun_hit t (f x) next (Or.inr (Or.inr bad)) out tail)
        exact ih x next (fixedStep_circuit t q s valid _ step hb) preserved tail
  refine traverse _ _ ⟨rfl, coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot⟩ ?_ out ran clear
  intro a seen _
  apply Or.inl
  by_contra ne
  exact seen (by simp only [startState, Function.update_of_ne ne])

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem chain_header (l lf c st : Nat) (tree : BitVec 64) :
    headerField (chainAt l lf c st tree) 0 8 ∈ ({5, 24} : Set Nat) := by
  unfold chainAt
  split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfWots, w0WotsStep,
    BitVec.toNat_ofNat] <;> omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem xmss_header (l ht idx : Nat) (tree : BitVec 64) :
    headerField (xmssAt l ht idx tree) 0 8 ∈ ({28, 32} : Set Nat) := by
  rcases SecBlindGame.xmssAt_shape l ht idx tree with hx | ⟨kx, _, _, hx⟩ <;> rw [hx] <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at,
      w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] <;> omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem input_header (d : HMsgDecoded) (l : Fin 4) :
    headerField (htInputSite d l) 0 8 ∈ ({20, 32} : Set Nat) := by
  fin_cases l
  · simp only [htInputSite, topAt, show (0 : Nat) ≠ 4 by decide, if_false, field_at,
      w0BgsTopMerge, BitVec.toNat_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  all_goals
    change headerField (xmssAt _ _ _ _) 0 8 ∈ ({20, 32} : Set Nat)
    have hroot : ∀ (j : Fin 4) (t : BitVec 64),
        xmssAt j.val (htH j) 0 t = address (w0XmssNode j.val (htH j) 0) t := by
      intro j t; fin_cases j <;> simp [xmssAt, htH, htN, xmssLevelCount]
    rw [hroot]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0XmssNode, BitVec.toNat_ofNat]
    omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem keygen_header : headerField keygenRoot 0 8 = 32 := by decide

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem bgs_header {d : HMsgDecoded} {a : Address} (mem : a ∈ bgsOpens d) :
    headerField a 0 8 ∈ ({1, 4, 8, 12, 16, 20} : Set Nat) := by
  cases bgsOpens_shape d mem <;>
    simp only [topAt, edgeAt, guardAt, ownerAt, show (0 : Nat) ≠ 4 by decide, if_false]
  all_goals try split
  all_goals try split
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfBgs,
      w0BgsGuard, w0BgsEdge, w0BgsLeaf, w0BgsMerge, w0BgsTopMerge, BitVec.toNat_ofNat]
    omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem bounded_chain (d : HMsgDecoded) (l : Fin 4) (c : Fin (htL l)) (step : Nat)
    (bound : step < htW l) :
    BoundedSite (chainAt l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l)) := by
  constructor
  · apply bgsBound_other
    simp only [chainAt]
    split <;> intro tag <;>
      simp only [field_at, w0PrfWots, w0WotsStep, BitVec.toNat_ofNat, Set.mem_insert_iff,
        Set.mem_singleton_iff] at tag ⊢ <;> omega
  · by_cases zero : step = 0
    · simp only [chainAt, zero, if_true, WotsStepBound, field_at, w0PrfWots, BitVec.toNat_ofNat]
      intro h
      omega
    · have hsmall : htW l ≤ 67 := by fin_cases l <;> decide
      have layerSmall : l.val < 16 := l.isLt.trans (by decide)
      rw [chainAt, if_neg zero]
      obtain ⟨_, layer, st⟩ :=
        wotsStep_fields l.val (htLeafIdx d.treeIdx.val l) c.val (step - 1) (htTreeAddr d.treeIdx.val l)
      intro kind m eq
      rw [layer, Nat.mod_eq_of_lt layerSmall] at eq
      have same : m = l := Fin.ext eq.symm
      subst m
      rw [st, Nat.mod_eq_of_lt (by omega : step - 1 < 256)]
      omega

private theorem wots_opened (t : Tables) (s : SecBlindGame.State Address) (d : HMsgDecoded)
    (l : Fin 4) (c : Fin (htL l)) (step : Nat) (bound : step < htW l)
    (visible : s.seen (chainAt l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l)) ≠ none)
    (sites : GrindWithin t s) :
    ∃ ctr, wotsStop t.low t.residual d l = some ctr ∧ GrindPrefix t s d l ctr ∧
      let ans := t.residual (wotsWire t.low d l ctr)
      extractDigit l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) c ≤ step := by
  let a := chainAt l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l)
  have opened := sites a visible (bounded_chain d l c step bound)
  have header := chain_header l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l)
  change headerField a 0 8 ∈ ({5, 24} : Set Nat) at header
  rcases opened with root | ⟨e, k, input⟩ | ⟨e, bgs⟩ | ⟨e, k, ctr, stop, known, pos⟩
  · rw [root, keygen_header] at header
    exact (by decide : 32 ∉ ({5, 24} : Set Nat)) header |>.elim
  · rw [input] at header
    have other := input_header e k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header other
    omega
  · have other := bgs_header bgs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header other
    omega
  · rcases layerOpens_shape e k _ pos with ⟨col, st, lower, upper, eq⟩ | ⟨j, ix, _, _, _, eq⟩
    · have hmax (l : Fin 4) : htW l ≤ 67 := by fin_cases l <;> decide
      have leafSmall (e : HMsgDecoded) (k : Fin 4) : htLeafIdx e.treeIdx.val k < 4096 :=
        (htLeafIdx_lt_htN e.treeIdx k).trans_le (by fin_cases k <;> decide)
      have colSmall (k : Fin 4) (c : Fin (htL k)) : c.val < 256 :=
        c.isLt.trans_le ((htL_le_22 k).trans (by decide))
      obtain ⟨layer, leaf, column, steps, tree⟩ := chainAt_coordinates
        (bound.le.trans ((hmax l).trans (by decide))) (upper.le.trans ((hmax k).trans (by decide))) eq
      rw [Nat.mod_eq_of_lt (l.isLt.trans (by decide : 4 < 16)),
        Nat.mod_eq_of_lt (k.isLt.trans (by decide : 4 < 16))] at layer
      have same : l = k := Fin.ext layer
      subst k
      rw [Nat.mod_eq_of_lt (leafSmall d l), Nat.mod_eq_of_lt (leafSmall e l)] at leaf
      rw [Nat.mod_eq_of_lt (colSmall l c), Nat.mod_eq_of_lt (colSmall l col)] at column
      have sameCol : c = col := Fin.ext column
      subst col
      have wire : wotsWire t.low d l = wotsWire t.low e l := by
        funext j
        simp only [wotsWire, leaf, tree, htInputSite_of_position d e l leaf tree]
      have stopping : wotsStop t.low t.residual d l = wotsStop t.low t.residual e l := by
        change findCtrAux (WotsTest t.residual (wotsWire t.low d l) l) _ _ =
          findCtrAux (WotsTest t.residual (wotsWire t.low e l) l) _ _
        rw [wire]
      refine ⟨ctr, stopping.trans stop, ?_, ?_⟩
      · intro j hj
        rw [wire]
        exact known j hj
      · rw [wire, steps]
        exact lower
    · rw [eq] at header
      have other := xmss_header k.val j ix (htTreeAddr e.treeIdx.val k)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header other
      omega

private theorem matched_read {t : Tables} {s : BlindGameState}
    (audit : ReadAudit t s) {q : Query} (read : q ∈ s.trace) {f : Frame Address}
    (decoded : decode q = some f) (matched : f.Matches t.low)
    (p : Address × BlindCore.Label) (mem : p ∈ f.inputs) : s.circuit.seen p.1 ≠ none := by
  let ans := SecBlindGame.reference decode t.low t.high t.residual q
  have label : ans.extractLsb' 0 129 = t.low f.site := by
    simp only [ans, SecBlindGame.reference, decoded, if_pos matched,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 129 ≤ 129),
      BitVec.extractLsb'_eq_self]
  have hit := (outputHit_same_width t.low q f.site ans ans label).mp (by split <;> rfl)
  exact (audit q read).2 f decoded hit p mem

open private coherent_reveal from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem plantedHash_of_run (a : V3Adversary) (Q : Nat) (t : Tables)
    (table : t.queries = commonQueries a (residualFootprint a Q))
    (out : Option GameOutput × MonitorState) (run : out ∈ support (executeGame t a Q))
    (clear : ¬ MonitorHit t out.2) :
    ∃ words : Words t.queries, plantedHash t words = signedHash t.base t.key out.2.2.1 := by
  have covers : QueryCover t.queries (queryGame a ((t.low keygenRoot).extractLsb' 0 128)) := by
    rw [table]
    exact game_in_common a _ _
  have valid : CircuitValid t (startState t.low Q, SecAdvance.initial,
      ((startState t.low Q).circuit.seen, false), false) := by
    exact ⟨rfl, coherent_reveal (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot⟩
  have digests := fixedRun_digest t _ _ valid
    ⟨SecAdvance.initial_coherent, fun q _ => QueryCache.empty_apply q, by simp [startState]⟩
    covers out run clear
  let memo := digestMemoOf t.key out.2.2.1
  let words : Words t.queries := fun q => (SecTransfer.extend t.queries memo (fun r => t.base r.val)) q.val
  have inside := digestMemoOf_inside t out.2.2.1 digests.2.1
  refine ⟨mixTables t.key t.queries t.ordinary words, ?_⟩
  rw [plantedHash, seededReference_mix, ← complete_signedHash]
  change digestHash t.key t.base (SecTransfer.extend t.queries ∅ words) = _
  rw [extend_completion t.queries memo (fun r => t.base r.val) inside]
  rfl

private theorem wots_public (t : Tables) (digestState : SecAdvance.State) (l lf c : Nat)
    (tree : BitVec 64) (claim : Node) :
    signedHash t.base t.key digestState (reqWotsDigest l lf c tree claim) =
      t.residual (reqWotsDigest l lf c tree claim) := by
  rw [← complete_signedHash]
  exact complete_wots t _ _ l lf c tree claim

open private wots_pos_chain from ShrincsGolfCandidate.V3.Extraction in
private theorem final_layer_audit (z : ObservedWorld × SecretKey) (t : Tables) (words : Words t.queries)
    (replay : plantedHash t words = signedHash t.base t.key z.1.1.coverage.state.1)
    (table : t.low = z.1.2.1)
    (valid : SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit)
    (noWots : ¬ observedWots z) (readAudit : ReadAudit t z.1.1.coverage.value.1.2)
    (sites : GrindWithin t z.1.1.coverage.value.1.2.circuit)
    (d : HMsgDecoded) (l : Fin 4) (s : HtLayerSig l) (claim : Node)
    (checks : ∀ p ∈ htLayerChecks (plantedHash t words) (skSeedOf t.key) d.treeIdx.val l s claim,
      p.1 ∈ observedTrace z)
    (clear : ClearAtWidth (plantedHash t words)
      (htLayerChecks (plantedHash t words) (skSeedOf t.key) d.treeIdx.val l s claim))
    (digestRead : reqWotsDigest l.val (htLeafIdx d.treeIdx.val l) s.ctr.toNat
      (htTreeAddr d.treeIdx.val l) claim ∈ observedTrace z)
    (ok : v3VerifyHtLayerF (plantedHash t words) d.treeIdx.val l s claim =
      some (htRoot (plantedHash t words) (skSeedOf t.key) d l)) :
    LayerAuditAtWidth (plantedHash t words) (skSeedOf t.key) d l s claim := by
  let h := plantedHash t words
  let sk := skSeedOf t.key
  let lf := htLeafIdx d.treeIdx.val l
  let tree := htTreeAddr d.treeIdx.val l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  let canonical := htInput h sk d l
  have sameInput : canonical = nodeAt t.low (htInputSite d l) :=
    htInput_at t.queries t.all t.key t.seeds t.rows words d l
  have eq (ctr : Nat) (node : Node) :
      h (reqWotsDigest l.val lf ctr tree node) = t.residual (reqWotsDigest l.val lf ctr tree node) :=
    (congrFun replay _).trans (wots_public t z.1.1.coverage.state.1 _ _ _ _ _)
  have stopEq : findWotsCtrF h l lf tree canonical = wotsStop t.low t.residual d l := by
    rw [sameInput]
    change findWotsCtrF h l lf tree (nodeAt t.low (htInputSite d l)) =
      findWotsCtrF t.residual l lf tree (nodeAt t.low (htInputSite d l))
    simp only [findWotsCtrF, eq]
  obtain ⟨acceptAns, _, _, chains⟩ := wots_chain_fields_atWidth h sk d.treeIdx.val l s claim d.treeIdx.isLt clear ok
  have accept : wotsAccept l dig.1 dig.2 = true := by
    simp only [wotsAnswer, Bool.and_eq_true] at acceptAns
    exact acceptAns.2
  have source (c : Fin (htL l)) (short : extractDigit l dig.1 dig.2 c < htW l - 1) :
      ∃ ctr, wotsStop t.low t.residual d l = some ctr ∧
        GrindPrefix t z.1.1.coverage.value.1.2.circuit d l ctr ∧
        let ans := t.residual (wotsWire t.low d l ctr)
        extractDigit l (wotsLoMask (ans.extractLsb' 0 64)) (ans.extractLsb' 64 64) c ≤
          extractDigit l dig.1 dig.2 c := by
    let step := extractDigit l dig.1 dig.2 c
    let v := wotsSig129 l dig.1 dig.2 s c
    let q := reqWotsStep l.val lf c.val step tree v
    obtain ⟨p, mem, named⟩ := wots_chain_use h sk d.treeIdx.val l s claim c short
    have read : q ∈ observedTrace z := by
      rw [show q = p.1 from named.symm]
      exact checks p mem
    have height : htW l ≤ 67 := by fin_cases l <;> decide
    have leaf : lf < 4096 := (htLeafIdx_lt_htN d.treeIdx l).trans_le (by fin_cases l <;> decide)
    have col : c.val < 256 := c.isLt.trans_le ((htL_le_22 l).trans (by decide))
    have hvTop : step % 2 = 0 → v.2.2 = 0#1 := by
      intro hev
      change unpackWideBit (wotsSlotWide l dig.1 dig.2) s.hi c = 0#1
      have hf : wotsSlotWide l dig.1 dig.2 c = false := by
        simp only [wotsSlotWide, wotsStepWide, decide_eq_false_iff_not]; dsimp only [step] at hev; omega
      simp [unpackWideBit, hf]
    let inp : Address × BlindCore.Label := (chainAt l.val lf c.val step tree, SecBlindGame.stepLabel step v)
    let f : Frame Address := ⟨address (w0WotsStep l.val lf c.val step) tree, [inp]⟩
    have decoded : decode q = some f :=
      decodeWots l.val lf c.val step (l.isLt.trans (by decide)) leaf col (by omega) tree v hvTop
    have matched : f.Matches t.low := by
      intro entry mem
      rw [List.mem_singleton] at mem
      subst entry
      dsimp only [inp, v]
      rw [chains c]
      exact (wots_planted t.queries t.all t.key t.seeds t.rows words l lf c.val tree leaf col step (by omega)).1
    have seen := matched_read readAudit read decoded matched inp (List.mem_singleton_self _)
    exact wots_opened t _ d l c step (by omega) seen sites
  refine ⟨clear, ?_, ?_⟩
  · intro c short
    obtain ⟨ctr, stop, _, le⟩ := source c short
    refine ⟨ctr, stopEq.trans stop, ?_⟩
    change extractDigit l (wotsDigestNode h l lf ctr tree canonical).1
      (wotsDigestNode h l lf ctr tree canonical).2 c ≤ _
    rw [sameInput]
    simp only [wotsDigestNode, eq, wotsDigestKey]
    exact le
  · obtain ⟨c, short⟩ := wots_pos_chain l dig accept
    obtain ⟨ctr, stop, cached, _⟩ := source c short
    have known : ∀ k, wotsStop t.low t.residual d l = some k →
        GrindPrefix t z.1.1.coverage.value.1.2.circuit d l k := by
      intro k found
      rw [stop, Option.some.injEq] at found
      subst k
      exact cached
    let q := reqWotsDigest l.val lf s.ctr.toNat tree claim
    have queried := (readAudit q digestRead).1 (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
    change WotsDigestBinding h d.treeIdx.val l s claim canonical
    rw [sameInput, show h = plantedHash t words from rfl, replay, ← complete_signedHash]
    exact observedWots_binding z t _ _ d l s claim table.symm valid noWots digestRead queried known

private theorem final_verification_audit (z : ObservedWorld × SecretKey) (t : Tables) (words : Words t.queries)
    (replay : plantedHash t words = signedHash t.base t.key z.1.1.coverage.state.1)
    (table : t.low = z.1.2.1) (frames : FrameAudit t z.1.1.coverage.value.1.2)
    (valid : SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit)
    (noWots : ¬ observedWots z) (readAudit : ReadAudit t z.1.1.coverage.value.1.2)
    (sites : GrindWithin t z.1.1.coverage.value.1.2.circuit)
    (msg : Message) (s : Sig)
    (accept : v3VerifyStructF (plantedHash t words) msg (v3KeygenF (plantedHash t words) t.key) s = true)
    (reads : queryTrace (plantedHash t words)
      (SecFinalTransfer.verifyOracle msg (v3KeygenF (plantedHash t words) t.key) s) ⊆ observedTrace z) :
    VerificationAuditAtWidth (plantedHash t words) t.key msg s := by
  let h := plantedHash t words
  let sk := skSeedOf t.key
  let d := decipher h msg s
  let b := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  have clear (pairs : List (Query × Query)) (read : ∀ p ∈ pairs, p.1 ∈ observedTrace z)
      (paired : ∀ p ∈ pairs, CanonicalPair t.low p) : ClearAtWidth h pairs := by
    rw [show h = plantedHash t words from rfl, replay]
    exact frames.clear z.1.1.coverage.state.1 pairs (fun p mem => ⟨read p mem, paired p mem⟩)
  obtain ⟨accepted, hcan, x, y, z', path⟩ := verification_path h t.key msg s accept
  refine ⟨clear _ (fun p mem => reads ((verifier_reads accepted hcan x y z' path).1 p mem))
    (bgs_pairs t words d s), ?_⟩
  intro d' x y z' path
  let claims : Fin 4 → Node := ![b, x, y, z']
  have traced (l : Fin 4) (p : Query × Query)
      (mem : p ∈ htLayerChecks h sk d.treeIdx.val l (s.ht l) (claims l)) :
      p.1 ∈ observedTrace z :=
    reads ((verifier_reads accepted hcan x y z' path).2 l p mem)
  have layer (l : Fin 4)
      (ok : v3VerifyHtLayerF h d.treeIdx.val l (s.ht l) (claims l) = some (htRoot h sk d l)) :
      LayerAuditAtWidth h sk d l (s.ht l) (claims l) :=
    final_layer_audit z t words replay table valid noWots readAudit sites d l (s.ht l) (claims l)
      (traced l) (clear _ (traced l) (layer_pairs t words d l (s.ht l) (claims l)))
      (reads (verifyOracle_wotsReads h t.key msg s accepted hcan x y z' path l)) ok
  have root : unpackNode16 (v3KeygenF h t.key) = htRoot h sk d 3 := by
    unfold v3KeygenF htRoot
    rw [unpackNode16_packNode16, ht_top_tree]
    rfl
  have pull (l : Fin 4) (ok : v3VerifyHtLayerF h d.treeIdx.val l (s.ht l) (claims l) = some (htRoot h sk d l))
      (aud : LayerAuditAtWidth h sk d l (s.ht l) (claims l)) : claims l = htInput h sk d l :=
    (ht_layer_extract_atWidth h sk d.treeIdx.val l (s.ht l) (claims l) _ d.treeIdx.isLt ok
      aud.clear aud.exposed aud.binding).1
  have step3 := path.2.2.2
  rw [root] at step3
  have aud3 := layer 3 step3
  have eq3 : z' = htRoot h sk d 2 := pull 3 step3 aud3
  have step2 := path.2.2.1
  rw [eq3] at step2
  have aud2 := layer 2 step2
  have eq2 : y = htRoot h sk d 1 := pull 2 step2 aud2
  have step1 := path.2.1
  rw [eq2] at step1
  have aud1 := layer 1 step1
  have eq1 : x = htRoot h sk d 0 := pull 1 step1 aud1
  have step0 := path.1
  rw [eq1] at step0
  exact ⟨layer 0 step0, aud1, aud2, aud3⟩

private def roundPath (d : HMsgDecoded) (ri : Fin 7) : OpenBgsPath d :=
    ⟨⟨ri.val, ri.isLt.trans (by decide)⟩, ⟨roundOwner d ri, roundOwner_lt d ri⟩, (d.leaves6 ri).val,
      by simp only [bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)]; exact (d.leaves6 ri).isLt,
      fun j => unrankCw6 (d.cws6 ri) (Fin.ofNat 7 j),
      fun {_} h => bgsOpens_round d ri (by simpa only [bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)] using h)⟩

private def lastPath (d : HMsgDecoded) : OpenBgsPath d :=
    ⟨7, d.leaves6 6, d.leaf7.val, d.leaf7.isLt, fun j => unrankCw5 d.cw7 (Fin.ofNat 6 j),
      fun {_} h => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))⟩

private def SignaturePath {d : HMsgDecoded} (path : OpenBgsPath d) : Prop :=
  (∃ ri, path = roundPath d ri) ∨ path = lastPath d

private inductive SignatureOpening (d : HMsgDecoded) : Address → Prop
  | top (k : Fin 4) (p : Nat) (bounded : p < 2 ^ (4 - k.val))
      (pair : p / 2 = d.uIdx.val / 2 ^ k.val / 2) :
      SignatureOpening d (topAt (3 - k.val + 1) p (bgsTree d))
  | root : SignatureOpening d (topAt 0 0 (bgsTree d))
  | owner (path : OpenBgsPath d) :
      SignatureOpening d (ownerAt path.round.val path.owner.val 0 0 (bgsTree d))
  | guard (path : OpenBgsPath d) (aligned : SignaturePath path) (step : Nat)
      (lower : bgsCAt path.round.val path.depth - path.steps path.depth ≤ step)
      (upper : step ≤ bgsCAt path.round.val path.depth) :
      SignatureOpening d (guardAt path.round.val path.owner.val path.leaf step (bgsTree d))
  | edge (path : OpenBgsPath d) (aligned : SignaturePath path) (k idx step : Nat) (level : k < path.depth)
      (upper : step ≤ bgsCAt path.round.val (path.edgeDepth k)) (atEdge : path.onEdge k idx step) :
      SignatureOpening d (edgeAt path.round.val path.owner.val (path.edgeDepth k) idx step (bgsTree d))

private theorem signature_path_opening {d : HMsgDecoded} (path : OpenBgsPath d)
    (aligned : SignaturePath path) {a : Address}
    (mem : a ∈ bgsOwnerOpens (bgsTree d) path.round.val path.owner.val path.leaf path.depth path.steps) :
    SignatureOpening d a := by
  have dropBounds {step cap n : Nat} (mem : step ∈ (List.range (cap + 1)).drop n) :
      n ≤ step ∧ step ≤ cap := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_drop, List.getElem_range]
    rw [List.length_drop, List.length_range] at hi
    omega
  simp only [bgsOwnerOpens, List.mem_cons, List.mem_append] at mem
  rcases mem with (rfl | guard) | edge
  · exact .owner path
  · obtain ⟨step, h, rfl⟩ := List.mem_map.mp guard
    exact .guard path aligned step (dropBounds h).1 (dropBounds h).2
  · obtain ⟨k, level, opened⟩ := List.mem_flatMap.mp edge
    have level := List.mem_range.mp level
    rcases List.mem_append.mp opened with active | sibling
    · obtain ⟨step, h, rfl⟩ := List.mem_map.mp active
      exact .edge path aligned k _ step level (Nat.lt_succ_iff.mp (List.mem_range.mp h)) (Or.inl rfl)
    · obtain ⟨step, h, rfl⟩ := List.mem_map.mp sibling
      exact .edge path aligned k _ step level (dropBounds h).2 (Or.inr ⟨rfl, (dropBounds h).1⟩)

open private xor_one_div_two from ShrincsGolfCandidate.V3.Extraction in
private theorem signature_opening (d : HMsgDecoded) {a : Address} (mem : a ∈ bgsOpens d) :
    SignatureOpening d a := by
  let round := roundPath d
  let last := lastPath d
  have early (ri : Fin 7) : SignaturePath (round ri) := Or.inl ⟨ri, rfl⟩
  have lastAligned : SignaturePath last := Or.inr rfl
  have sibling (k : Fin 4) : SignatureOpening d (bgsTopSite d k) :=
    .top k _ (sibling_lt_pow (index := d.uIdx.val) (height := 4) d.uIdx.isLt k.isLt)
      (xor_one_div_two _)
  have stable (k : Fin 4) :
      SignatureOpening d (topAt (3 - k.val + 1) (d.uIdx.val / 2 ^ k.val) (bgsTree d)) := by
    refine .top k _ ?_ rfl
    have u := d.uIdx.isLt
    fin_cases k <;> norm_num at * <;> omega
  rcases List.mem_append.mp mem with receipt | opened
  · rcases List.mem_append.mp receipt with earlier | final
    · rcases List.mem_append.mp earlier with top | rounds
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp top
        exact sibling k
      · obtain ⟨ri, _, member⟩ := List.mem_flatMap.mp rounds
        have depth : (round ri).depth = 6 := by
          change bgsDepth ri.val = 6
          exact if_neg (Nat.ne_of_lt ri.isLt)
        rcases List.mem_cons.mp member with rfl | edges
        · apply SignatureOpening.guard (round ri) (early ri) (11 - unrankCw6 (d.cws6 ri) 6)
          · simp only [depth]
            show bgsCAt ri.val 6 - unrankCw6 (d.cws6 ri) 6 ≤ _
            simp [bgsCAt, if_neg (Nat.ne_of_lt ri.isLt), bgsC6]
          · rw [depth]
            show _ ≤ bgsCAt ri.val 6
            simp [bgsCAt, if_neg (Nat.ne_of_lt ri.isLt), bgsC6]
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp edges
          have level : k.val < (round ri).depth := by rw [depth]; exact k.isLt
          have dep : (round ri).edgeDepth k.val = 5 - k.val := by
            simp only [OpenBgsPath.edgeDepth, depth]
            omega
          have cap : bgsCAt (round ri).round.val ((round ri).edgeDepth k.val) = bgsC6 ⟨5 - k.val, by omega⟩ := by
            change bgsCAt ri.val ((round ri).edgeDepth k.val) = _
            simp only [dep, bgsCAt, if_neg (Nat.ne_of_lt ri.isLt), dif_pos (by omega : 5 - k.val < 7)]
          have idx : Fin.ofNat 7 ((round ri).edgeDepth k.val) = ⟨5 - k.val, by omega⟩ := by
            apply Fin.ext
            rw [Fin.val_ofNat, dep, Nat.mod_eq_of_lt (by omega : 5 - k.val < 7)]
          unfold bgsEdgeSite6
          generalize h : bgsC6 ⟨5 - k.val, by omega⟩ - unrankCw6 (d.cws6 ri) ⟨5 - k.val, by omega⟩ = step
          have shape := SignatureOpening.edge (round ri) (early ri) k.val
            ((((round ri).leaf) / 2 ^ k.val) ^^^ 1) step level
          rw [cap] at shape
          have opened := shape (by rw [← h]; exact Nat.sub_le _ _) (Or.inr ⟨rfl, by
            change bgsCAt (round ri).round.val ((round ri).edgeDepth k.val) -
              unrankCw6 (d.cws6 ri) (Fin.ofNat 7 ((round ri).edgeDepth k.val)) ≤ step
            rw [cap, idx, h]⟩)
          rw [dep] at opened
          simpa only [← h, round, roundPath] using opened
    · rcases List.mem_cons.mp final with rfl | edges
      · exact .guard last lastAligned _ le_rfl (Nat.sub_le _ _)
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp edges
        have dep : last.edgeDepth k.val = 4 - k.val := by
          change 5 - k.val - 1 = _
          omega
        have cap : bgsCAt 7 (last.edgeDepth k.val) = bgsC5 ⟨4 - k.val, by omega⟩ := by
          rw [dep]
          exact dif_pos (by omega : 4 - k.val < 6)
        have idx : Fin.ofNat 6 (last.edgeDepth k.val) = ⟨4 - k.val, by omega⟩ := by
          apply Fin.ext
          rw [Fin.val_ofNat, dep, Nat.mod_eq_of_lt (by omega : 4 - k.val < 6)]
        unfold bgsEdgeSite5
        generalize h : bgsC5 ⟨4 - k.val, by omega⟩ - unrankCw5 d.cw7 ⟨4 - k.val, by omega⟩ = step
        have shape := SignatureOpening.edge last lastAligned k.val ((last.leaf / 2 ^ k.val) ^^^ 1) step k.isLt
        change (step ≤ bgsCAt 7 (last.edgeDepth k.val)) → _ at shape
        rw [cap] at shape
        have opened := shape (by rw [← h]; exact Nat.sub_le _ _) (Or.inr ⟨rfl, by
          change bgsCAt 7 (last.edgeDepth k.val) -
            unrankCw5 d.cw7 (Fin.ofNat 6 (last.edgeDepth k.val)) ≤ step
          rw [cap, idx, h]⟩)
        rw [dep] at opened
        simpa only [← h, last, lastPath, show ((7 : Fin 8) : Nat) = 7 from rfl] using opened
  · rcases List.mem_cons.mp opened with rfl | rest
    · exact .root
    · rcases List.mem_append.mp rest with opening | final
      · rcases List.mem_append.mp opening with top | rounds
        · obtain ⟨k, _, member⟩ := List.mem_flatMap.mp top
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          exact member.elim (fun eq => eq.symm ▸ stable k) (fun eq => eq.symm ▸ sibling k)
        · obtain ⟨ri, _, member⟩ := List.mem_flatMap.mp rounds
          apply signature_path_opening (round ri) (early ri)
          simpa only [OpenBgsPath.depth, round, roundPath, bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)] using member
      · exact signature_path_opening last (Or.inr rfl) final

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem signature_guard_path (d : HMsgDecoded) {a : Address}
    (shape : SignatureOpening d a) {ri ow lf step : Nat} {tree : BitVec 64}
    (round : ri < 16) (owner : ow < 64) (leaf : lf < 64) (stepBound : step ≤ 16)
    (same : a = guardAt ri ow lf step tree) :
    ∃ path : OpenBgsPath d, SignaturePath path ∧ ri = path.round.val ∧ ow = path.owner.val ∧ lf = path.leaf ∧
      tree = bgsTree d ∧ bgsCAt path.round.val path.depth - path.steps path.depth ≤ step := by
  cases shape with
  | guard path aligned step' lower upper =>
    have riSmall := path.round.isLt
    have owSmall := path.owner.isLt
    have lfSmall := path.leafSmall
    have cap := (smallBgsCapacity path.round.val path.depth le_rfl).2
    simp only [guardAt] at same
    split at same <;> split at same <;>
      obtain ⟨header, treeEq⟩ := address_injective same <;>
      have fields := congrArg BitVec.toNat header <;>
      simp only [w0BgsGuard, w0PrfBgs, BitVec.toNat_ofNat] at fields <;>
      first | omega | exact ⟨path, aligned, by omega, by omega, by omega, treeEq.symm, by omega⟩
  | top | root | owner | edge =>
    exfalso
    simp only [topAt, edgeAt, guardAt, ownerAt, show (0 : Nat) ≠ 4 by decide] at same
    all_goals try split at same <;> try split at same <;> try split at same <;> try split at same
    all_goals
      have header := congrArg BitVec.toNat (address_injective same).1
      simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs,
        w0BgsGuard, BitVec.toNat_ofNat] at header
      omega

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem signature_edge_path (d : HMsgDecoded) {a : Address}
    (shape : SignatureOpening d a) {ri ow dep idx step : Nat} {tree : BitVec 64}
    (round : ri < 16) (owner : ow < 64) (depth : dep < bgsDepth ri)
    (index : idx < 64) (stepBound : step ≤ 16)
    (same : a = edgeAt ri ow dep idx step tree) :
    ∃ (path : OpenBgsPath d) (k : Nat), SignaturePath path ∧ ri = path.round.val ∧ ow = path.owner.val ∧
      dep = path.edgeDepth k ∧ tree = bgsTree d ∧ k < path.depth ∧ path.onEdge k idx step := by
  have depSmall : dep < 6 := depth.trans_le (bgs_depth_bounds ri).2
  cases shape with
  | edge path aligned k pos st level upper edge =>
    have riSmall := path.round.isLt
    have owSmall := path.owner.isLt
    have posSmall := path.edgeIndex level edge
    have depthBound := (bgs_depth_bounds path.round.val).2
    have depBounds : path.edgeDepth k < path.depth := by
      unfold OpenBgsPath.edgeDepth
      omega
    have depSmall' : path.edgeDepth k < 6 := depBounds.trans_le depthBound
    have cap := (smallBgsCapacity path.round.val (path.edgeDepth k) depBounds.le).2
    have opened (r : ri = path.round.val) (o : ow = path.owner.val)
        (h : dep = path.edgeDepth k) (p : idx = pos) (s : step = st)
        (t : bgsTree d = tree) :
        ∃ (path : OpenBgsPath d) (k : Nat), SignaturePath path ∧ ri = path.round.val ∧ ow = path.owner.val ∧
          dep = path.edgeDepth k ∧ tree = bgsTree d ∧ k < path.depth ∧ path.onEdge k idx step := by
      exact ⟨path, k, aligned, r, o, h, t.symm, level, p.symm ▸ s.symm ▸ edge⟩
    simp only [edgeAt, ownerAt] at same
    split at same <;> split at same <;> (try split at same) <;> (try split at same) <;>
      obtain ⟨header, treeEq⟩ := address_injective same <;>
      have fields := congrArg BitVec.toNat header <;>
      simp only [w0BgsEdge, w0BgsLeaf, w0BgsMerge, BitVec.toNat_ofNat] at fields <;>
      first
      | omega
      | have roundEq : ri = path.round.val := by omega
        have sameDepth := congrArg bgsDepth roundEq
        exact opened roundEq (by omega) (by omega) (by omega) (by omega) treeEq
  | top | root | owner | guard =>
    exfalso
    have nonzero (r : Nat) : 0 ≠ bgsDepth r := by have := (bgs_depth_bounds r).1; omega
    simp only [topAt, edgeAt, guardAt, ownerAt, nonzero, if_false, show (0 : Nat) ≠ 4 by decide] at same
    all_goals try split at same <;> try split at same <;> try split at same <;> try split at same
    all_goals
      have header := congrArg BitVec.toNat (address_injective same).1
      simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs,
        w0BgsGuard, BitVec.toNat_ofNat] at header
      omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem guard_header (ri ow lf step : Nat) (tree : BitVec 64) :
    headerField (guardAt ri ow lf step tree) 0 8 ∈ ({1, 4} : Set Nat) := by
  unfold guardAt
  split <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0PrfBgs,
    w0BgsGuard, BitVec.toNat_ofNat] <;> omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem edge_header (ri ow dep idx step : Nat) (tree : BitVec 64) :
    headerField (edgeAt ri ow dep idx step tree) 0 8 ∈ ({8, 12, 16} : Set Nat) := by
  unfold edgeAt ownerAt
  split <;> (try split) <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, field_at, w0BgsLeaf,
    w0BgsMerge, w0BgsEdge, BitVec.toNat_ofNat] <;> omega

private theorem tape_bgs_opening (tape : List Row) {s : SecBlindGame.State Address}
    (sites : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) s)
    {a : Address} (seen : s.seen a ≠ none) (bounded : BoundedSite a)
    (bgs : headerField a 0 8 ∈ ({1, 4, 8, 12, 16} : Set Nat)) :
    ∃ src ∈ signingHistory tape, a ∈ bgsOpens src := by
  rcases sites a seen bounded with root | ⟨d, l, input⟩ | ⟨d, l, y, layer⟩ | signing
  · rw [root, keygen_header] at bgs
    exact (by decide : 32 ∉ ({1, 4, 8, 12, 16} : Set Nat)) bgs |>.elim
  · rw [input] at bgs
    have byte := input_header d l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at byte bgs
    omega
  · rcases layerOpens_shape d l y layer with ⟨c, step, _, _, same⟩ | ⟨height, idx, _, _, _, same⟩
    · rw [same] at bgs
      have byte := chain_header l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at byte bgs
      omega
    · rw [same] at bgs
      have byte := xmss_header l.val height idx (htTreeAddr d.treeIdx.val l)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at byte bgs
      omega
  · exact signing

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem bounded_guard_input (ri ow lf step : Nat) (tree : BitVec 64)
    (round : ri < 16) (within : step ≤ bgsCAt ri (bgsDepth ri)) :
    BoundedSite (guardAt ri ow lf step tree) := by
  have cap := (smallBgsCapacity ri (bgsDepth ri) le_rfl).2
  constructor
  · by_cases zero : step = 0
    · apply bgsBound_other
      simp only [guardAt, zero, if_true, field_at, w0PrfBgs, BitVec.toNat_ofNat]
      intro he
      omega
    · rw [guardAt, if_neg zero]
      exact (guardSiteBound ri ow lf _ tree round (by omega)).2 (by omega)
  · unfold WotsStepBound guardAt
    split <;> simp only [field_at, w0PrfBgs, w0BgsGuard, BitVec.toNat_ofNat] <;> intro he <;> omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
private theorem bounded_edge_input (ri ow dep idx step : Nat) (tree : BitVec 64)
    (round : ri < 16) (depth : dep < bgsDepth ri) (index : idx < 2 ^ (dep + 1))
    (within : step ≤ bgsCAt ri dep) : BoundedSite (edgeAt ri ow dep idx step tree) := by
  have cap := (smallBgsCapacity ri dep depth.le).2
  have height := (bgs_depth_bounds ri).2
  have powBound : 2 ^ (dep + 1) ≤ 64 :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : dep + 1 ≤ 6)
  constructor
  · by_cases zero : step = 0
    · rw [edgeAt, if_pos zero, ownerAt]
      split
      · apply bgsBound_other
        simp only [field_at, w0BgsLeaf, BitVec.toNat_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · exact (mergeSiteBound ri ow _ idx tree (by omega) (by omega)).2 index
    · rw [edgeAt, if_neg zero]
      exact (edgeSiteBound ri ow dep idx _ tree round (by omega) (by omega) (by omega)).2
        ⟨depth, index, by omega⟩
  · unfold WotsStepBound edgeAt ownerAt
    split <;> (try split) <;> simp only [field_at, w0BgsLeaf, w0BgsMerge, w0BgsEdge,
      BitVec.toNat_ofNat] <;> intro he <;> omega

open private decodeFrame_some publicLayout layoutAt Layout.mk Layout.frame Format.topWords Format.read Format.label
  slot word readTopWords_left
  from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem guard_leaf_input {f : Frame Address} (ri ow lf : Nat) (tree : BitVec 64) (x y : Node129)
    (round : ri < 16) (owner : ow < 64) (leaf : lf < 64)
    (decoded : decode (reqBgsLeaf ri ow lf tree x y) = some f) :
    (guardAt ri ow lf (bgsCAt ri (bgsDepth ri)) tree, .inr (encodeNode129 x)) ∈ f.inputs := by
  by_cases earlier : ri < 7
  · have eq := Option.some.inj (decoded.symm.trans (decodeLeaf ri ow lf (by omega) owner leaf tree x y (Or.inl earlier)))
    rw [eq]
    exact List.mem_cons_self ..
  · let q := reqBgsLeaf ri ow lf tree x y
    have header : word0Of q = w0BgsLeaf ri ow lf := word0Of_qBlock1 ..
    have slots : slot q 8 4 = ri ∧ slot q 12 6 = ow ∧ slot q 18 6 = lf := by
      unfold slot
      rw [header]
      simp only [w0BgsLeaf, Nat.mod_eq_of_lt round, Nat.mod_eq_of_lt owner, Nat.mod_eq_of_lt leaf,
        BitVec.toNat_ofNat]
      omega
    have tree_word : word q 1 = tree := by
      change firstBlockWord q 1 = tree
      dsimp only [q, reqBgsLeaf]
      rw [firstBlockWord_qBlock1]
      rfl
    obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
    change publicLayout q = some lay at layout
    have eq : lay = Layout.mk 1 Format.topWords (fun _ => guardAt ri ow lf (bgsCAt ri (bgsDepth ri)) tree)
        (fun xs => reqBgsLeaf ri ow lf tree (xs 0) (0#64, 0#64, 0#1)) := by
      apply Option.some.inj
      rw [← layout]
      simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsLeaf ..,
        show kindOf q = 2 from kindOf_reqBgsLeaf .., tree_word, layoutAt,
        slots.1, slots.2.1, slots.2.2, earlier, if_false, ne_eq, not_true_eq_false]
    subst lay
    have read : Format.read Format.topWords q 0 = x :=
      readTopWords_left (w0BgsLeaf ri ow lf) tree x y
    simp only [Layout.frame]
    refine List.mem_map.mpr ⟨0, List.mem_finRange _, ?_⟩
    rw [show (0 : Fin 1).val = 0 from rfl]
    have answer : Format.read Format.topWords (reqBgsLeaf ri ow lf tree x y) 0 = x := read
    rw [answer]
    rfl

private theorem guard_use_visible (t : Tables) {s : BlindGameState}
    (reads : ReadAudit t s) {q : Query} (read : q ∈ s.trace) {f : Frame Address}
    (decoded : decode q = some f) (matched : f.Matches t.low)
    (ri ow lf step : Nat) (tree : BitVec 64) (x : Node129)
    (hcanon : step % 2 = 0 → x.2.2 = 0#1)
    (round : ri < 8) (owner : ow < 64) (leaf : lf < 64)
    (within : step ≤ bgsCAt ri (bgsDepth ri)) (use : GuardUse tree ri ow lf step x q) :
    s.circuit.seen (guardAt ri ow lf step tree) ≠ none := by
  apply matched_read reads read decoded matched (guardAt ri ow lf step tree, SecBlindGame.stepLabel step x)
  rcases use with rfl | ⟨rfl, y, rfl⟩
  · have cap := (smallBgsCapacity ri (bgsDepth ri) le_rfl).2
    have eq := Option.some.inj (decoded.symm.trans (decodeGuard ri ow lf step round owner leaf (by omega) tree x hcanon))
    rw [eq]
    exact List.mem_singleton_self _
  · have hodd : bgsCAt ri (bgsDepth ri) % 2 = 1 := bgsCAt_odd' ri (bgsDepth ri) le_rfl
    simpa only [SecBlindGame.stepLabel, show ¬ (bgsCAt ri (bgsDepth ri) % 2 = 0) by omega, ↓reduceIte] using
      guard_leaf_input ri ow lf tree x y (by omega) owner leaf decoded

open private mergeInputs from ShrincsGolfCandidate.V3.SecBlindGame in
private theorem edge_use_visible (t : Tables) {s : BlindGameState}
    (reads : ReadAudit t s) {q : Query} (read : q ∈ s.trace) {f : Frame Address}
    (decoded : decode q = some f) (matched : f.Matches t.low)
    (ri ow dep idx step : Nat) (tree : BitVec 64) (x : Node129)
    (hcanon : step % 2 = 0 → x.2.2 = 0#1)
    (round : ri < 8) (owner : ow < 64) (depth : dep < bgsDepth ri)
    (idxBound : idx < 64) (within : step ≤ bgsCAt ri dep) (use : EdgeUse tree ri ow dep idx step x q) :
    s.circuit.seen (edgeAt ri ow dep idx step tree) ≠ none := by
  apply matched_read reads read decoded matched (edgeAt ri ow dep idx step tree, SecBlindGame.stepLabel step x)
  rcases use with rfl | ⟨rfl, y, rfl⟩
  · have cap := (smallBgsCapacity ri dep depth.le).2
    have height := (bgs_depth_bounds ri).2
    have eq := Option.some.inj (decoded.symm.trans
      (decodeEdge ri ow dep idx step round owner (by omega) (by omega) (by omega) tree x hcanon))
    rw [eq]
    exact List.mem_singleton_self _
  · have hodd : bgsCAt ri dep % 2 = 1 := bgsCAt_odd' ri dep depth.le
    have eq := Option.some.inj (decoded.symm.trans
      (decodeMerge ri ow dep (idx / 2) round owner depth (by omega) tree
        (ordered idx x y).1 (ordered idx x y).2))
    rw [eq]
    simp only [SecBlindGame.stepLabel, show ¬ (bgsCAt ri dep % 2 = 0) by omega, ↓reduceIte]
    by_cases even : idx % 2 = 0
    · have eq : 2 * (idx / 2) = idx := by omega
      simp only [mergeInputs, eq, ordered, if_pos even]
      exact List.mem_cons_self ..
    · have eq : 2 * (idx / 2) + 1 = idx := by omega
      simp only [mergeInputs, eq, ordered, if_neg even]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

private theorem same_bgs_tree {a b : HMsgDecoded} (eq : bgsTree a = bgsTree b) : b.treeIdx = a.treeIdx := by
  apply Fin.ext
  have values := congrArg BitVec.toNat eq
  have bound : HT_TOTAL_TREES < 2 ^ 64 := by decide
  simp only [bgsTree, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a.treeIdx.isLt.trans bound),
    Nat.mod_eq_of_lt (b.treeIdx.isLt.trans bound)] at values
  exact values.symm

private theorem roundOwner_val (d : HMsgDecoded) (ri : Fin 7) :
    (bgsOwnerOf d ⟨ri.val, by omega⟩).val = roundOwner d ri := by
  unfold bgsOwnerOf roundOwner
  split <;> simp only [*]

open private bgsCAt_six from ShrincsGolfCandidate.V3.Extraction in
private theorem guard_opening6 (hist : List HMsgDecoded) (cand : HMsgDecoded) (ri : Fin 7) (step : Nat)
    (bound : step ≤ 16) (exposed : ∃ src ∈ hist,
      guardAt ri.val (roundOwner cand ri) (cand.leaves6 ri).val step (bgsTree cand) ∈ bgsOpens src) :
    GuardExposure6 hist cand ri step := by
  obtain ⟨src, mem, opening⟩ := exposed
  obtain ⟨path, aligned, round, owner, leaf, tree, cap⟩ := signature_guard_path src
    (signature_opening src opening) (ri.isLt.trans (by decide)) (roundOwner_lt cand ri)
    (cand.leaves6 ri).isLt bound rfl
  rcases aligned with ⟨r, rfl⟩ | rfl
  · have eq : ri = r := Fin.ext round
    subst r
    have d : (roundPath src ri).depth = 6 := if_neg (Nat.ne_of_lt ri.isLt)
    rw [d] at cap
    have capEq : bgsCAt (roundPath src ri).round.val 6 = 11 := by
      change bgsCAt ri.val (6 : Fin 7).val = 11
      rw [bgsCAt_six ri (6 : Fin 7)]
      rfl
    rw [capEq] at cap
    refine ⟨src, mem, ⟨same_bgs_tree tree, Fin.ext ?_⟩, Fin.ext leaf.symm, ?_⟩
    · simp only [roundOwner_val]
      exact owner.symm
    · exact cap
  · change ri.val = 7 at round
    omega

private theorem guard_opening5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat)
    (bound : step ≤ 16) (exposed : ∃ src ∈ hist,
      guardAt 7 (cand.leaves6 6).val cand.leaf7.val step (bgsTree cand) ∈ bgsOpens src) :
    GuardExposure5 hist cand step := by
  obtain ⟨src, mem, opening⟩ := exposed
  obtain ⟨path, aligned, round, owner, leaf, tree, cap⟩ := signature_guard_path src
    (signature_opening src opening) (by decide) (cand.leaves6 6).isLt (cand.leaf7.isLt.trans (by decide)) bound rfl
  rcases aligned with ⟨r, rfl⟩ | rfl
  · change 7 = r.val at round
    omega
  · exact ⟨src, mem, ⟨same_bgs_tree tree, Fin.ext owner.symm⟩, Fin.ext leaf.symm, cap⟩

private theorem sibling_exposure {a b lower step : Nat}
    (path : a ^^^ 1 = b ∨ (a ^^^ 1 = b ^^^ 1 ∧ lower ≤ step)) :
    b = a ∧ lower ≤ step ∨ b = a ^^^ 1 := by
  rcases path with same | ⟨same, le⟩
  · exact Or.inr same.symm
  · have eq := congrArg (fun n => n ^^^ 1) same
    exact Or.inl ⟨by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using eq.symm, le⟩

open private bgsCAt_six from ShrincsGolfCandidate.V3.Extraction in
private theorem edge_opening6 (hist : List HMsgDecoded) (cand : HMsgDecoded) (ri : Fin 7) (k : Fin 6)
    (step : Nat) (bound : step ≤ 16)
    (exposed : ∃ src ∈ hist,
      edgeAt ri.val (roundOwner cand ri) (5 - k.val) (((cand.leaves6 ri).val / 2 ^ k.val) ^^^ 1)
        step (bgsTree cand) ∈ bgsOpens src) :
    EdgeExposure6 hist cand ri ⟨5 - k.val, by omega⟩ step := by
  obtain ⟨src, mem, opening⟩ := exposed
  have depth : bgsDepth ri.val = 6 := if_neg (Nat.ne_of_lt ri.isLt)
  have small : 5 - k.val < bgsDepth ri.val := by rw [depth]; omega
  have index : ((cand.leaves6 ri).val / 2 ^ k.val) ^^^ 1 < 64 :=
    (sibling_lt_pow (cand.leaves6 ri).isLt k.isLt).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  obtain ⟨path, j, aligned, round, owner, dep, tree, level, onEdge⟩ := signature_edge_path src
    (signature_opening src opening) (ri.isLt.trans (by decide)) (roundOwner_lt cand ri) small index bound rfl
  rcases aligned with ⟨r, rfl⟩ | rfl
  · have eq : ri = r := Fin.ext round
    subst r
    have dz : (roundPath src ri).depth = 6 := depth
    have equal : k.val = j := by
      unfold OpenBgsPath.edgeDepth at dep
      rw [dz] at level dep
      omega
    subst j
    let d : Fin 7 := ⟨5 - k.val, by omega⟩
    have idx : Fin.ofNat 7 ((roundPath src ri).edgeDepth k.val) = d := by
      apply Fin.ext
      rw [Fin.val_ofNat, ← dep, Nat.mod_eq_of_lt (by omega : 5 - k.val < 7)]
    have cap : bgsCAt (roundPath src ri).round.val ((roundPath src ri).edgeDepth k.val) = bgsC6 d := by
      rw [← dep]
      exact bgsCAt_six ri d
    unfold OpenBgsPath.onEdge at onEdge
    rw [cap] at onEdge
    change _ ∨ (_ ∧ bgsC6 d - unrankCw6 (src.cws6 ri) (Fin.ofNat 7 _) ≤ step) at onEdge
    rw [idx] at onEdge
    refine ⟨src, mem, ⟨same_bgs_tree tree, Fin.ext ?_⟩, ?_⟩
    · simp only [roundOwner_val]
      exact owner.symm
    · have shift : 5 - d.val = k.val := by dsimp only [d]; omega
      change _ / 2 ^ (5 - d.val) = _ / 2 ^ (5 - d.val) ∧ _ ∨ _
      rw [shift]
      exact sibling_exposure onEdge
  · change ri.val = 7 at round
    omega

open private bgsCAt_five from ShrincsGolfCandidate.V3.Extraction in
private theorem edge_opening5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (k : Fin 5)
    (step : Nat) (bound : step ≤ 16)
    (exposed : ∃ src ∈ hist,
      edgeAt 7 (cand.leaves6 6).val (4 - k.val) ((cand.leaf7.val / 2 ^ k.val) ^^^ 1)
        step (bgsTree cand) ∈ bgsOpens src) :
    EdgeExposure5 hist cand ⟨4 - k.val, by omega⟩ step := by
  obtain ⟨src, mem, opening⟩ := exposed
  have small : 4 - k.val < bgsDepth 7 := by change 4 - k.val < 5; omega
  have index : (cand.leaf7.val / 2 ^ k.val) ^^^ 1 < 64 :=
    (sibling_lt_pow cand.leaf7.isLt k.isLt).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 5 - k.val ≤ 6))
  obtain ⟨path, j, aligned, round, owner, dep, tree, level, onEdge⟩ := signature_edge_path src
    (signature_opening src opening) (by decide) (cand.leaves6 6).isLt small index bound rfl
  rcases aligned with ⟨r, rfl⟩ | rfl
  · change 7 = r.val at round
    omega
  · have equal : k.val = j := by
      change 4 - k.val = 5 - j - 1 at dep
      change j < 5 at level
      omega
    subst j
    let d : Fin 6 := ⟨4 - k.val, by omega⟩
    have idx : Fin.ofNat 6 ((lastPath src).edgeDepth k.val) = d := by
      apply Fin.ext
      rw [Fin.val_ofNat, ← dep, Nat.mod_eq_of_lt (by omega : 4 - k.val < 6)]
    have cap : bgsCAt (lastPath src).round.val ((lastPath src).edgeDepth k.val) = bgsC5 d := by
      rw [← dep]
      exact bgsCAt_five d
    unfold OpenBgsPath.onEdge at onEdge
    rw [cap] at onEdge
    change _ ∨ (_ ∧ bgsC5 d - unrankCw5 src.cw7 (Fin.ofNat 6 _) ≤ step) at onEdge
    rw [idx] at onEdge
    refine ⟨src, mem, ⟨same_bgs_tree tree, Fin.ext owner.symm⟩, ?_⟩
    have shift : 4 - d.val = k.val := by dsimp only [d]; omega
    change _ / 2 ^ (4 - d.val) = _ / 2 ^ (4 - d.val) ∧ _ ∨ _
    rw [shift]
    exact sibling_exposure onEdge

private theorem chain_diagonal (h : Hash) (req : Nat → Node129 → Query) (x : Node129)
    (st n : Nat) (p : Query × Query) (mem : p ∈ chainChecks h req x x st n) : p.1 = p.2 := by
  induction n generalizing st x with
  | zero => cases mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · exact ih _ _ tail

open private bgsVerifyClimbEdge6F_eq bgs6Guard129_sign bgs6Edge129_sign from ShrincsGolfCandidate.V3.LongSpec in
open private bgsCAt_six bgsDepth_six from ShrincsGolfCandidate.V3.Extraction in
private theorem round_diagonal6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecks6 h sk tree ri ow lf cw (bgsSignRound6F h sk tree ri ow lf cw)
      (bgsNextRootsF h sk tree ri.val lf)) : p.1 = p.2 := by
  let sg := bgsSignRound6F h sk tree ri ow lf cw
  let e := unrankCw6 cw ⟨6, by decide⟩
  let req := chainRequest (w0BgsGuard ri.val ow lf) tree
  let seed := bgsSkLeafF h sk tree ri.val ow lf
  let next := bgsNextRootsF h sk tree ri.val
  let leaf := reqBgsLeaf ri.val ow lf tree (chain h req (bgs6Guard129 cw sg) (11 - e) e) (next lf)
  have he : e ≤ 11 := unrankCw6_bounds cw ⟨6, by decide⟩
  have guard : bgs6Guard129 cw sg = chain h req seed 0 (11 - e) := by
    rw [bgs6Guard129_sign]
    dsimp only [req, seed]
    rw [guard_chain]
  have length : 11 - e + e = 11 := Nat.sub_add_cancel he
  have endGuard : chain h req (bgs6Guard129 cw sg) (11 - e) e = chain h req seed 0 11 := by
    rw [guard]
    simpa only [Nat.zero_add, length] using chain_add h req seed 0 (11 - e) e
  have dep : bgsDepth ri.val = 6 := bgsDepth_six ri
  have guardCap : bgsCAt ri.val (bgsDepth ri.val) = 11 := by
    rw [dep]
    change bgsCAt ri.val (6 : Fin 7).val = 11
    rw [bgsCAt_six ri (6 : Fin 7)]
    rfl
  have leafVal : node128To129 (loNode (h leaf)) = bgsOwnerNodeF h sk tree ri.val ow next 6 lf := by
    dsimp only [leaf]
    have law : bgsOwnerNodeF h sk tree ri.val ow next 6 lf =
        node128To129 (loNode (h (reqBgsLeaf ri.val ow lf tree
          (bgsGuardChainF h ri.val ow lf tree seed 0 11) (next lf)))) := by
      rw [bgsOwnerNodeF.eq_1, dif_pos dep.symm, guardCap]
    rw [endGuard, law]
    exact congrArg (fun x => node128To129 (loNode (h (reqBgsLeaf ri.val ow lf tree x (next lf)))))
      (guard_chain h ri.val ow lf tree seed 0 11)
  rcases List.mem_cons.mp mem with rfl | rest
  · exact congrArg (fun x => reqBgsLeaf ri.val ow lf tree x (next lf)) endGuard
  · rcases List.mem_append.mp rest with gp | ep
    · change p ∈ chainChecks h req (bgs6Guard129 cw sg) (chain h req seed 0 (11 - e)) (11 - e) e at gp
      rw [← guard] at gp
      exact chain_diagonal h req _ _ _ p gp
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ep
      let d : Fin 7 := ⟨5 - k.val, by omega⟩
      let i := lf / 2 ^ k.val
      let raw := bgsOwnerNodeF h sk tree ri.val ow next (d.val + 1)
      let C := bgsC6 d
      let E := unrankCw6 cw d
      let left := chainRequest (w0BgsEdge ri.val ow d.val i) tree
      let right := chainRequest (w0BgsEdge ri.val ow d.val (i ^^^ 1)) tree
      let cur := bgsVerifyClimbEdge6F h tree ri ow lf cw sg (node128To129 (loNode (h leaf))) k.val
      have curEq : cur = raw i := by
        dsimp only [cur, raw]
        rw [leafVal, bgsVerifyClimbEdge6F_eq h sk tree ri ow lf cw k.val k.isLt.le]
        congr 1
        dsimp only [d]
        omega
      have edgeEq : bgs6Edge129 cw sg k = chain h right (raw (i ^^^ 1)) 0 (C - E) := by
        rw [bgs6Edge129_sign]
        dsimp only [right, raw, next, C, E, d, i]
        rw [edge_chain]
      have stop : C - E + E = C := Nat.sub_add_cancel (unrankCw6_bounds cw d)
      have endEdge : chain h right (bgs6Edge129 cw sg k) (C - E) E = chain h right (raw (i ^^^ 1)) 0 C := by
        rw [edgeEq]
        simpa only [Nat.zero_add, stop] using chain_add h right (raw (i ^^^ 1)) 0 (C - E) E
      rcases List.mem_cons.mp hk with rfl | chains
      · change mergeRequest129 _ _ (ordered i (chain h left cur 0 C) (chain h right (bgs6Edge129 cw sg k) (C - E) E)) =
          mergeRequest129 _ _ (ordered i (chain h left (raw i) 0 C) (chain h right (raw (i ^^^ 1)) 0 C))
        rw [curEq, endEdge]
      · rcases List.mem_append.mp chains with leftMem | rightMem
        · change p ∈ chainChecks h left cur (raw i) 0 C at leftMem
          rw [curEq] at leftMem
          exact chain_diagonal h left _ _ _ p leftMem
        · change p ∈ chainChecks h right (bgs6Edge129 cw sg k) (chain h right (raw (i ^^^ 1)) 0 (C - E)) (C - E) E at rightMem
          rw [← edgeEq] at rightMem
          exact chain_diagonal h right _ _ _ p rightMem

open private bgsVerifyClimbEdge5F_eq bgs5Guard129_sign bgs5Edge129_sign from ShrincsGolfCandidate.V3.LongSpec in
open private bgsCAt_five from ShrincsGolfCandidate.V3.Extraction in
private theorem round_diagonal5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat) (cw : Fin 3404)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecks5 h sk tree ow lf cw (bgsSignRound5F h sk tree ow lf cw)
      (bgsNextRootsF h sk tree 7 lf)) : p.1 = p.2 := by
  let sg := bgsSignRound5F h sk tree ow lf cw
  let e := unrankCw5 cw ⟨5, by decide⟩
  let req := chainRequest (w0BgsGuard 7 ow lf) tree
  let seed := bgsSkLeafF h sk tree 7 ow lf
  let next := bgsNextRootsF h sk tree 7
  let leaf := reqBgsLeaf 7 ow lf tree (chain h req (bgs5Guard129 cw sg) (13 - e) e) (next lf)
  have he : e ≤ 13 := unrankCw5_bounds cw ⟨5, by decide⟩
  have guard : bgs5Guard129 cw sg = chain h req seed 0 (13 - e) := by
    rw [bgs5Guard129_sign]
    dsimp only [req, seed]
    rw [guard_chain]
  have length : 13 - e + e = 13 := Nat.sub_add_cancel he
  have endGuard : chain h req (bgs5Guard129 cw sg) (13 - e) e = chain h req seed 0 13 := by
    rw [guard]
    simpa only [Nat.zero_add, length] using chain_add h req seed 0 (13 - e) e
  have dep : bgsDepth 7 = 5 := rfl
  have guardCap : bgsCAt 7 (bgsDepth 7) = 13 := by
    rw [dep]
    rfl
  have leafVal : node128To129 (loNode (h leaf)) = bgsOwnerNodeF h sk tree 7 ow next 5 lf := by
    dsimp only [leaf]
    have law : bgsOwnerNodeF h sk tree 7 ow next 5 lf =
        node128To129 (loNode (h (reqBgsLeaf 7 ow lf tree
          (bgsGuardChainF h 7 ow lf tree seed 0 13) (next lf)))) := by
      rw [bgsOwnerNodeF.eq_1, dif_pos dep.symm, guardCap]
    rw [endGuard, law]
    exact congrArg (fun x => node128To129 (loNode (h (reqBgsLeaf 7 ow lf tree x (next lf)))))
      (guard_chain h 7 ow lf tree seed 0 13)
  rcases List.mem_cons.mp mem with rfl | rest
  · exact congrArg (fun x => reqBgsLeaf 7 ow lf tree x (next lf)) endGuard
  · rcases List.mem_append.mp rest with gp | ep
    · change p ∈ chainChecks h req (bgs5Guard129 cw sg) (chain h req seed 0 (13 - e)) (13 - e) e at gp
      rw [← guard] at gp
      exact chain_diagonal h req _ _ _ p gp
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ep
      let d : Fin 6 := ⟨4 - k.val, by omega⟩
      let i := lf / 2 ^ k.val
      let raw := bgsOwnerNodeF h sk tree 7 ow next (d.val + 1)
      let C := bgsC5 d
      let E := unrankCw5 cw d
      let left := chainRequest (w0BgsEdge 7 ow d.val i) tree
      let right := chainRequest (w0BgsEdge 7 ow d.val (i ^^^ 1)) tree
      let cur := bgsVerifyClimbEdge5F h tree ow lf cw sg (node128To129 (loNode (h leaf))) k.val
      have curEq : cur = raw i := by
        dsimp only [cur, raw]
        rw [leafVal, bgsVerifyClimbEdge5F_eq h sk tree ow lf cw k.val k.isLt.le]
        congr 1
        dsimp only [d]
        omega
      have edgeEq : bgs5Edge129 cw sg k = chain h right (raw (i ^^^ 1)) 0 (C - E) := by
        rw [bgs5Edge129_sign]
        dsimp only [right, raw, next, C, E, d, i]
        rw [edge_chain]
      have stop : C - E + E = C := Nat.sub_add_cancel (unrankCw5_bounds cw d)
      have endEdge : chain h right (bgs5Edge129 cw sg k) (C - E) E = chain h right (raw (i ^^^ 1)) 0 C := by
        rw [edgeEq]
        simpa only [Nat.zero_add, stop] using chain_add h right (raw (i ^^^ 1)) 0 (C - E) E
      rcases List.mem_cons.mp hk with rfl | chains
      · change mergeRequest129 _ _ (ordered i (chain h left cur 0 C) (chain h right (bgs5Edge129 cw sg k) (C - E) E)) =
          mergeRequest129 _ _ (ordered i (chain h left (raw i) 0 C) (chain h right (raw (i ^^^ 1)) 0 C))
        rw [curEq, endEdge]
      · rcases List.mem_append.mp chains with leftMem | rightMem
        · change p ∈ chainChecks h left cur (raw i) 0 C at leftMem
          rw [curEq] at leftMem
          exact chain_diagonal h left _ _ _ p leftMem
        · change p ∈ chainChecks h right (bgs5Edge129 cw sg k) (chain h right (raw (i ^^^ 1)) 0 (C - E)) (C - E) E at rightMem
          rw [← edgeEq] at rightMem
          exact chain_diagonal h right _ _ _ p rightMem

private theorem honest_rounds (h : Hash) (sk : Node) (d : HMsgDecoded) :
    ∀ k (bound : k ≤ 8),
      bgsVerifyRoundsF h d (honestRound6 h sk d) (honestRound5 h sk d) k =
        if positive : 0 < k then
          bgsRoundRootF h sk (bgsTree d) (8 - k) (bgsOwnerOf d ⟨8 - k, by omega⟩).val
        else (0#64, 0#64, 0#1) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro bound
    rw [bgsVerifyRoundsF, ih (by omega), dif_pos (Nat.zero_lt_succ _)]
    by_cases zero : k = 0
    · subst k
      exact bgsVerifyRound5F_eq_of_lt h sk (bgsTree d) (d.leaves6 6).val d.leaf7.val d.leaf7.isLt d.cw7
    · rw [dif_neg zero, dif_pos (by omega : k < 8), dif_pos (by omega : 0 < k)]
      let ri : Fin 7 := ⟨7 - k, by omega⟩
      have right : (8 - (k + 1)) = ri.val := by dsimp only [ri]; omega
      have next : bgsRoundRootF h sk (bgsTree d) (8 - k) (bgsOwnerOf d ⟨8 - k, by omega⟩).val =
          bgsNextRootsF h sk (bgsTree d) ri.val (d.leaves6 ri).val := by
        unfold bgsNextRootsF bgsOwnerOf
        rw [if_pos ri.isLt, dif_neg (by omega : 8 - k ≠ 0)]
        have eq : 8 - k = ri.val + 1 := by dsimp only [ri]; omega
        have ix : (⟨8 - k - 1, by omega⟩ : Fin 7) = ri := Fin.ext (by dsimp only [ri]; omega)
        rw [ix, eq]
      rw [next]
      change bgsVerifyRound6F h (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri)
        (bgsSignRound6F h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri))
        (bgsNextRootsF h sk (bgsTree d) ri.val (d.leaves6 ri).val) =
        bgsRoundRootF h sk (bgsTree d) (8 - (k + 1)) _
      rw [bgsVerifyRound6F_eq_of_lt h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val
        (d.leaves6 ri).isLt (d.cws6 ri)]
      have index : (⟨8 - (k + 1), by omega⟩ : Fin 8) = ⟨ri.val, by omega⟩ := Fin.ext right
      rw [index, roundOwner_val, right]

open private bgsVerifyTopClimbF_eq from ShrincsGolfCandidate.V3.LongSpec in
private theorem honest_bgs_pairs (h : Hash) (sk : Node) (d : HMsgDecoded) (s : Sig)
    (top : s.uPath = bgsSignUPathF h sk (bgsTree d) d.uIdx.val)
    (early : s.bgs6 = honestRound6 h sk d) (last : s.bgs7 = honestRound5 h sk d)
    (p : Query × Query) (mem : p ∈ bgsChecks h sk d s.uPath s.bgs6 s.bgs7) : p.1 = p.2 := by
  rw [top, early, last] at mem
  rcases List.mem_append.mp mem with top | rounds
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp top
    have small := List.mem_range.mp hk
    have root : bgsVerifyRoundsF h d (honestRound6 h sk d) (honestRound5 h sk d) 8 =
        bgsRoundRootF h sk (bgsTree d) 0 d.uIdx.val := honest_rounds h sk d 8 le_rfl
    let i := d.uIdx.val / 2 ^ k
    let canon := bgsTopNodeF h sk (bgsTree d) (4 - k)
    let req := mergeRequest (w0BgsTopMerge (3 - k) (i / 2)) (bgsTree d)
    change req (ordered i (bgsVerifyTopClimbF h (bgsTree d) d.uIdx.val
      (bgsSignUPathF h sk (bgsTree d) d.uIdx.val) (node129To128
        (bgsVerifyRoundsF h d (honestRound6 h sk d) (honestRound5 h sk d) 8)) k)
      (if hk : k < 4 then bgsSignUPathF h sk (bgsTree d) d.uIdx.val ⟨k, hk⟩ else (0#64, 0#64))) =
      req (ordered i (canon i) (canon (i ^^^ 1)))
    rw [root, bgsVerifyTopClimbF_eq h sk (bgsTree d) d.uIdx.val d.uIdx.isLt k small.le, dif_pos small]
    have level : 3 - k + 1 = 4 - k := by omega
    simp only [bgsSignUPathF, level, canon, i]
  · rcases List.mem_append.mp rounds with lastRound | earlier
    · exact round_diagonal5 h sk (bgsTree d) (d.leaves6 6).val d.leaf7.val d.cw7 p lastRound
    · obtain ⟨ri, _, hit⟩ := List.mem_flatMap.mp earlier
      have child : bgsVerifyRoundsF h d (honestRound6 h sk d) (honestRound5 h sk d) (7 - ri.val) =
          bgsNextRootsF h sk (bgsTree d) ri.val (d.leaves6 ri).val := by
        rw [honest_rounds h sk d _ (by omega), dif_pos (by omega : 0 < 7 - ri.val)]
        unfold bgsNextRootsF bgsOwnerOf
        rw [if_pos ri.isLt, dif_neg (by omega : 8 - (7 - ri.val) ≠ 0)]
        have eq : 8 - (7 - ri.val) = ri.val + 1 := by omega
        have ix : (⟨8 - (7 - ri.val) - 1, by omega⟩ : Fin 7) = ri := Fin.ext (by change 8 - (7 - ri.val) - 1 = ri.val; omega)
        rw [ix, eq]
      change p ∈ bgsRoundChecks6 h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri)
        (honestRound6 h sk d ri) (bgsVerifyRoundsF h d (honestRound6 h sk d) (honestRound5 h sk d) (7 - ri.val)) at hit
      rw [child] at hit
      exact round_diagonal6 h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri) p hit

attribute [local irreducible] tapeObserve observedWithKey plantedHash bgsChecks in
open private bgsCAt_six bgsCAt_five from ShrincsGolfCandidate.V3.Extraction in
private theorem final_bgs_audit (z : ObservedWorld × SecretKey) (t : Tables) (words : Words t.queries)
    (tape : List Row) (msg : Message) (s : Sig)
    (readAudit : ReadAudit t z.1.1.coverage.value.1.2)
    (sites : SecBlindGame.Within (fun a => BoundedSite a → TapeSites tape a) z.1.1.coverage.value.1.2.circuit)
    (accept : v3VerifyStructF (plantedHash t words) msg (v3KeygenF (plantedHash t words) t.key) s = true)
    (verification : VerificationAuditAtWidth (plantedHash t words) t.key msg s)
    (reads : queryTrace (plantedHash t words)
      (SecFinalTransfer.verifyOracle msg (v3KeygenF (plantedHash t words) t.key) s) ⊆ observedTrace z) :
    BgsExposureAudit (plantedHash t words) (skSeedOf t.key) (signingHistory tape)
      (decipher (plantedHash t words) msg s) s := by
  let h := plantedHash t words
  let sk := skSeedOf t.key
  let d := decipher h msg s
  let tree := bgsTree d
  let pairs := bgsChecks h sk d s.uPath s.bgs6 s.bgs7
  obtain ⟨top, early, last, _⟩ := accepted_fields_atWidth h t.key msg s accept verification
  obtain ⟨accepted, hcan, x, y, z', path⟩ := verification_path h t.key msg s accept
  have matched (p : Query × Query) (mem : p ∈ pairs) :
      ∃ f, decode p.1 = some f ∧ f.Matches t.low := by
    obtain ⟨f, fc, actual, canon, _, hit⟩ := bgs_pairs t words d s p mem
    have equal := honest_bgs_pairs h sk d s top early last p mem
    have same : f = fc := Option.some.inj (actual.symm.trans (by rwa [equal]))
    exact ⟨f, actual, same.symm ▸ hit⟩
  have read (p : Query × Query) (mem : p ∈ pairs) : p.1 ∈ observedTrace z :=
    reads ((verifier_reads accepted hcan x y z' path).1 p mem)
  have guard (p : Query × Query) (mem : p ∈ pairs)
      (ri ow lf step : Nat) (node : Node129) (hcNode : step % 2 = 0 → node.2.2 = 0#1)
      (round : ri < 8) (owner : ow < 64) (leaf : lf < 64)
      (cap : step ≤ bgsCAt ri (bgsDepth ri)) (use : GuardUse tree ri ow lf step node p.1) :
      ∃ src ∈ signingHistory tape, guardAt ri ow lf step tree ∈ bgsOpens src := by
    obtain ⟨f, decoded, known⟩ := matched p mem
    have queried : p.1 ∈ z.1.1.coverage.value.1.2.trace := read p mem
    have exposed := guard_use_visible t (s := z.1.1.coverage.value.1.2) readAudit
      (q := p.1) queried (f := f) decoded known ri ow lf step tree node hcNode round owner leaf cap use
    exact tape_bgs_opening tape sites exposed (bounded_guard_input ri ow lf step tree (by omega) cap)
      (by have header := guard_header ri ow lf step tree
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header ⊢
          rcases header with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h))
  have edge (p : Query × Query) (mem : p ∈ pairs)
      (ri ow dep idx step : Nat) (node : Node129) (hcNode : step % 2 = 0 → node.2.2 = 0#1)
      (round : ri < 8) (owner : ow < 64) (depth : dep < bgsDepth ri)
      (index : idx < 2 ^ (dep + 1)) (cap : step ≤ bgsCAt ri dep)
      (use : EdgeUse tree ri ow dep idx step node p.1) :
      ∃ src ∈ signingHistory tape, edgeAt ri ow dep idx step tree ∈ bgsOpens src := by
    obtain ⟨f, decoded, known⟩ := matched p mem
    have depthBound := (bgs_depth_bounds ri).2
    have idxBound : idx < 64 := index.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : dep + 1 ≤ 6))
    have queried : p.1 ∈ z.1.1.coverage.value.1.2.trace := read p mem
    have exposed := edge_use_visible t (s := z.1.1.coverage.value.1.2) readAudit
      (q := p.1) queried (f := f) decoded known ri ow dep idx step tree node hcNode round owner depth idxBound cap use
    exact tape_bgs_opening tape sites exposed (bounded_edge_input ri ow dep idx step tree (by omega) depth index cap)
      (by have header := edge_header ri ow dep idx step tree
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header ⊢
          rcases header with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  constructor
  · intro ri p mem _ use
    let step := 11 - unrankCw6 (d.cws6 ri) ⟨6, by decide⟩
    have cap : bgsCAt ri.val (bgsDepth ri.val) = 11 := by
      have depth : bgsDepth ri.val = 6 := if_neg (Nat.ne_of_lt ri.isLt)
      rw [depth]
      change bgsCAt ri.val (6 : Fin 7).val = 11
      rw [bgsCAt_six ri (6 : Fin 7)]
      rfl
    have le : step ≤ 11 := Nat.sub_le _ _
    have hcNode : step % 2 = 0 → (bgs6Guard129 (d.cws6 ri) (s.bgs6 ri)).2.2 = 0#1 := by
      intro hev
      change unpackWideBit (bgs6SlotWide (d.cws6 ri)) (s.bgs6 ri).hi 0 = 0#1
      have hf : bgs6SlotWide (d.cws6 ri) 0 = false := by
        simp only [bgs6SlotWide, stepWide, decide_eq_false_iff_not]; dsimp only [step] at hev; omega
      simp [unpackWideBit, hf]
    apply guard_opening6 _ d ri step (le.trans (by decide))
    exact guard p mem ri.val (roundOwner d ri) (d.leaves6 ri).val step _ hcNode
      (ri.isLt.trans (by decide)) (roundOwner_lt d ri) (d.leaves6 ri).isLt (cap.symm ▸ le) use
  · intro ri k p mem _ _ use
    let dep : Fin 7 := ⟨5 - k.val, by omega⟩
    let step := bgsC6 dep - unrankCw6 (d.cws6 ri) dep
    have depth : bgsDepth ri.val = 6 := if_neg (Nat.ne_of_lt ri.isLt)
    have small : dep.val < bgsDepth ri.val := by rw [depth]; dsimp only [dep]; omega
    have index : ((d.leaves6 ri).val / 2 ^ k.val) ^^^ 1 < 2 ^ (dep.val + 1) := by
      rw [show dep.val + 1 = 6 - k.val by dsimp only [dep]; omega]
      exact sibling_lt_pow (d.leaves6 ri).isLt k.isLt
    have cap := bgsCAt_six ri dep
    have le : step ≤ bgsC6 dep := Nat.sub_le _ _
    have hcNode : step % 2 = 0 → (bgs6Edge129 (d.cws6 ri) (s.bgs6 ri) k).2.2 = 0#1 := by
      intro hev
      change unpackWideBit (bgs6SlotWide (d.cws6 ri)) (s.bgs6 ri).hi ⟨k.val + 1, by omega⟩ = 0#1
      have hf : bgs6SlotWide (d.cws6 ri) ⟨k.val + 1, by omega⟩ = false := by
        simp only [bgs6SlotWide, stepWide, decide_eq_false_iff_not]; dsimp only [step, dep] at hev; omega
      simp [unpackWideBit, hf]
    apply edge_opening6 _ d ri k step (le.trans (bgsC6_le dep))
    exact edge p mem ri.val (roundOwner d ri) dep.val _ step _ hcNode
      (ri.isLt.trans (by decide)) (roundOwner_lt d ri) small index (cap.symm ▸ le) use
  · intro p mem _ use
    let step := 13 - unrankCw5 d.cw7 ⟨5, by decide⟩
    have le : step ≤ 13 := Nat.sub_le _ _
    have hcNode : step % 2 = 0 → (bgs5Guard129 d.cw7 s.bgs7).2.2 = 0#1 := by
      intro hev
      change unpackWideBit (bgs5SlotWide d.cw7) s.bgs7.hi 0 = 0#1
      have hf : bgs5SlotWide d.cw7 0 = false := by
        simp only [bgs5SlotWide, stepWide, decide_eq_false_iff_not]; dsimp only [step] at hev; omega
      simp [unpackWideBit, hf]
    apply guard_opening5 _ d step (le.trans (by decide))
    exact guard p mem 7 (d.leaves6 6).val d.leaf7.val step _ hcNode (by decide)
      (d.leaves6 6).isLt (d.leaf7.isLt.trans (by decide)) le use
  · intro k p mem _ _ use
    let dep : Fin 6 := ⟨4 - k.val, by omega⟩
    let step := bgsC5 dep - unrankCw5 d.cw7 dep
    have small : dep.val < bgsDepth 7 := by change 4 - k.val < 5; omega
    have index : (d.leaf7.val / 2 ^ k.val) ^^^ 1 < 2 ^ (dep.val + 1) := by
      rw [show dep.val + 1 = 5 - k.val by dsimp only [dep]; omega]
      exact sibling_lt_pow d.leaf7.isLt k.isLt
    have cap := bgsCAt_five dep
    have le : step ≤ bgsC5 dep := Nat.sub_le _ _
    have hcNode : step % 2 = 0 → (bgs5Edge129 d.cw7 s.bgs7 k).2.2 = 0#1 := by
      intro hev
      change unpackWideBit (bgs5SlotWide d.cw7) s.bgs7.hi ⟨k.val + 1, by omega⟩ = 0#1
      have hf : bgs5SlotWide d.cw7 ⟨k.val + 1, by omega⟩ = false := by
        simp only [bgs5SlotWide, stepWide, decide_eq_false_iff_not]; dsimp only [step, dep] at hev; omega
      simp [unpackWideBit, hf]
    apply edge_opening5 _ d k step (le.trans (bgsC5_le dep))
    exact edge p mem 7 (d.leaves6 6).val dep.val _ step _ hcNode (by decide)
      (d.leaves6 6).isLt small index (cap.symm ▸ le) use

attribute [local irreducible] tapeObserve observedWithKey in
private theorem terminal_audit (a : V3Adversary) (Q : Nat)
    (_enough : KEYGEN_CALLS ≤ Q) (_small : Q < 2 ^ 127) : TerminalAudit a Q := by
  intro z t tape f _ key low _ table drawn online _ run frames coherent
    noKey noAdvance noBinding noWots _ h sig accept reads _
  let out := gameView (advanceView ([], false) z.1.1)
  have clear : ¬ MonitorHit t out.2 := by
    rintro (secret | advanced | bad)
    · apply noKey
      change ∃ q ∈ observedTrace z, Security.SecretRequest t.key q at secret
      rwa [key] at secret
    · exact noAdvance advanced
    · exact noBinding bad
  obtain ⟨words, replay⟩ := plantedHash_of_run a Q t table out run clear
  change plantedHash t words = h at replay
  rw [← replay] at accept reads ⊢
  have exposed := observeGame_tapeSites t.low t.high a Q tape (SecAdvance.sample_length drawn) z.1.1 online
  have readAudit := fixedGame_reads t a Q out run clear
  have grinds := fixedGame_grindSites t a Q out run clear
  have verification := final_verification_audit z t words replay low frames coherent noWots readAudit grinds
    f.message sig accept reads
  exact ⟨verification, final_bgs_audit z t words tape f.message sig readAudit exposed accept verification reads⟩

theorem v3_security (href : V3OutputRefines) (hcalls : V3CallsLowerBound) :
    Images.submission.Security :=
  security_of_terminal_audit href hcalls terminal_audit

end ShrincsGolfCandidate.V3.SecFinish
