import ShrincsGolfCandidate.R2a.SecFinishTail

namespace ShrincsGolfCandidate.R2a.SecFinish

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
set_option linter.unusedSectionVars false

variable [WireCodec]

def ExposureInvariant (seen : BlindCore.Record Address) : Prop :=
  PairedExposed seen ∧ AnchorClosed (fun a => seen a ≠ none)

def PairedSites (sites : List Address) : Prop :=
  ∀ q f, decode q = some f → SecBlindGame.wideOutput q = false →
    ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ sites ↔ b.1 ∈ sites

theorem head_mem {α : Type} {xs : List α} {x : α} (head : xs.head? = some x) :
    x ∈ xs := by
  cases xs with
  | nil => cases head
  | cons first rest =>
    have eq : first = x := Option.some.inj head
    subst x
    exact List.mem_cons_self ..

theorem ExposureInvariant.congr {seen next : BlindCore.Record Address}
    (inv : ExposureInvariant seen) (same : ∀ a, next a = none ↔ seen a = none) :
    ExposureInvariant next := by
  constructor
  · intro q f frame narrow a ha b hb
    rw [same, same]
    exact inv.1 q f frame narrow a ha b hb
  · intro q f a frame head needed seenInput
    exact fun missing => inv.2 q f a frame head needed
      (fun missingInput => seenInput ((same a.1).mpr missingInput)) ((same f.site).mp missing)

theorem exposeSites_present (sites : List Address) (seen next : BlindCore.Record Address)
    (run : next ∈ support (exposeSites sites seen)) (a : Address) :
    next a ≠ none ↔ a ∈ sites ∨ seen a ≠ none := by
  induction sites generalizing seen with
  | nil =>
    simp only [exposeSites, mem_support_pure_iff] at run
    subst next
    simp
  | cons site sites ih =>
    simp only [exposeSites, mem_support_bind_iff] at run
    obtain ⟨label, _, rest⟩ := run
    rw [ih _ rest, List.mem_cons]
    by_cases same : a = site
    · subst site
      simp
    · simp [same]

theorem ExposureInvariant.expose {sites : List Address}
    {seen next : BlindCore.Record Address} (inv : ExposureInvariant seen)
    (run : next ∈ support (exposeSites sites seen))
    (paired : PairedSites sites) (closed : AnchorClosed (fun a => a ∈ sites)) :
    ExposureInvariant next := by
  let g : BlindCore.Table Address := fun _ => 0
  refine (show ExposureInvariant (installLabels g sites seen) from
    ⟨installLabels_paired g sites seen inv.1 paired,
      anchorClosed_install g sites seen inv.2 closed⟩).congr ?_
  intro a
  have present := exposeSites_present sites seen next run a
  by_cases mem : a ∈ sites
  · simp only [installLabels, if_pos mem, reduceCtorEq, iff_false]
    exact present.mpr (Or.inl mem)
  · simp only [false_or, mem] at present
    simpa only [installLabels, if_neg mem, ne_eq, not_not] using not_congr present

theorem ExposureInvariant.request
    (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) (inv : ExposureInvariant s.seen)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode hi q s)) :
    ExposureInvariant out.2.seen :=
  ⟨inv.1.request (anchorClosed_closed inv.2) hi q out run,
    anchorClosed_request hi q s inv.2 out run⟩

theorem readSignHash_seen (q : Query) (s : SecBlindGame.State Address)
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (readSignHash q s)) : out.2.seen = s.seen := by
  cases cached : s.cache q with
  | some y =>
    simp only [readSignHash, cached, mem_support_pure_iff] at run
    subst out
    rfl
  | none =>
    simp only [readSignHash, cached, SecBlindGame.readResidual, mem_support_bind_iff,
      mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run
    rfl

theorem readWotsGrind_seen (wire : Nat → Query) (l : Fin 4) (target fuel start : Nat)
    (s : SecBlindGame.State Address) (out : Option (Nat × BitVec 256) × SecBlindGame.State Address)
    (run : out ∈ support (readWotsGrind wire l target fuel start s)) :
    out.2.seen = s.seen := by
  induction fuel generalizing start s with
  | zero =>
    simp only [readWotsGrind, mem_support_pure_iff] at run
    subst out
    rfl
  | succ fuel ih =>
    simp only [readWotsGrind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, rest⟩ := run
    split at rest
    · rw [mem_support_pure_iff] at rest
      subst out
      exact readSignHash_seen _ _ _ step
    · exact (ih _ _ rest).trans (readSignHash_seen _ _ _ step)

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot word
  address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem topRoot_not_input (tree : BitVec 64) {q : Query} {f : Frame Address}
    (frame : decode q = some f) {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) :
    p.1 ≠ topAt 0 0 tree := by
  obtain ⟨layout, decoded, _, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  change Layout.parent layout i ≠ _
  intro eq
  unfold publicLayout layoutAt at decoded
  split at decoded
  · cases decoded
  dsimp only at decoded
  split at decoded
  all_goals try split at decoded
  all_goals try split at decoded
  all_goals try cases decoded
  all_goals dsimp only at eq
  all_goals change _ = address (w0BgsTopMerge 0 0) tree at eq
  all_goals simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at eq
  all_goals try split at eq <;> try split at eq <;> try split at eq
  all_goals
    have header := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0BgsTopMerge, w0PrfBgs, w0PrfWots, w0BgsGuard, w0BgsLeaf, w0BgsEdge,
      w0BgsMerge, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at header
    have level : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
    omega

set_option linter.unusedSimpArgs false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot word
  address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem xmssRoot_not_input (l : Fin 4) (tree : BitVec 64)
    {q : Query} {f : Frame Address} (frame : decode q = some f)
    {p : Address × BlindCore.Label} (mem : p ∈ f.inputs) :
    p.1 ≠ xmssAt l.val (htH l) 0 tree := by
  obtain ⟨layout, decoded, _, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  change Layout.parent layout i ≠ _
  intro eq
  have rootHeight : 9 ≤ htH l ∧ htH l < 16 := by fin_cases l <;> decide
  have root : xmssAt l.val (htH l) 0 tree = address (w0XmssNode l.val (htH l) 0) tree := by
    simp [xmssAt, show htH l ≠ 0 by omega]
  rw [root] at eq
  unfold publicLayout layoutAt at decoded
  split at decoded
  · cases decoded
  dsimp only at decoded
  split at decoded
  all_goals try split at decoded
  all_goals try split at decoded
  all_goals try cases decoded
  all_goals dsimp only at eq
  all_goals simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at eq
  all_goals try split at eq <;> try split at eq <;> try split at eq
  all_goals
    have header := congrArg BitVec.toNat (address_injective eq).1
    simp only [w0BgsTopMerge, w0PrfBgs, w0PrfWots, w0BgsGuard, w0BgsLeaf, w0BgsEdge,
      w0BgsMerge, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at header
    have layerBound : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
    have heightBound : slot q 12 4 < 16 := Nat.mod_lt _ (by decide)
    have layerSmall := l.isLt
    first
    | omega
    | have valid : SecBlindGame.ValidXmssMerge (slot q 8 4) (slot q 12 4) (slot q 16 12) := by
        assumption
      have layer : slot q 8 4 = l.val := by omega
      rw [layer, SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta] at valid
      have bound := valid.2.1
      omega

theorem htInput_not_input (d : HMsgDecoded) (l : Fin 4)
    (q : Query) (f : Frame Address) (p : Address × BlindCore.Label)
    (frame : decode q = some f) (mem : p ∈ f.inputs) :
    p.1 ≠ htInputSite d l := by
  fin_cases l
  · exact topRoot_not_input _ frame mem
  · exact xmssRoot_not_input 0 _ frame mem
  · exact xmssRoot_not_input 1 _ frame mem
  · exact xmssRoot_not_input 2 _ frame mem

open private div_pow_lt_xmssLevelCount from ShrincsGolfCandidate.R2a.Spec in
open private xor_one_div_two from ShrincsGolfCandidate.R2a.Extraction in
theorem layerOpens_shape (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256)
    {a : Address} (opened : a ∈ layerOpens d l y) :
    (∃ (c : Fin (htL l)) (step : Nat),
      receiptDigit l y c ≤ step ∧ step < htW l ∧
      a = chainAt l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l)) ∨
    ∃ k p, k ≤ htH l ∧ p < xmssLevelCount (htN l) k ∧
      p / 2 = htLeafIdx d.treeIdx.val l / 2 ^ k / 2 ∧
      a = xmssAt l.val k p (htTreeAddr d.treeIdx.val l) := by
  simp only [layerOpens, List.mem_append] at opened
  rcases opened with (chain | auth) | path
  · obtain ⟨c, _, member⟩ := List.mem_flatMap.mp chain
    obtain ⟨step, within, rfl⟩ := List.mem_map.mp member
    rw [List.mem_range'] at within
    obtain ⟨offset, bound, rfl⟩ := within
    exact Or.inl ⟨c, _, by omega, by omega, rfl⟩
  · obtain ⟨k, _, member⟩ := List.mem_filterMap.mp auth
    let p := htLeafIdx d.treeIdx.val l / 2 ^ k.val
    by_cases valid : (p ^^^ 1) < xmssLevelCount (htN l) k.val
    · have eq : a = xmssAt l.val k.val (p ^^^ 1) (htTreeAddr d.treeIdx.val l) :=
        (Option.some.inj (by simpa only [xmssAuthSite, p, if_pos valid] using member)).symm
      exact Or.inr ⟨k.val, p ^^^ 1, k.isLt.le, valid, xor_one_div_two p, eq⟩
    · simp only [xmssAuthSite, p, if_neg valid, reduceCtorEq] at member
  · obtain ⟨k, member, rfl⟩ := List.mem_map.mp path
    exact Or.inr ⟨k, _, Nat.le_of_lt_succ (List.mem_range.mp member),
      div_pow_lt_xmssLevelCount _ _ (htLeafIdx_lt_htN d.treeIdx l) k, rfl, rfl⟩

open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem chainAt_position {l l' : Fin 4} {lf lf' c c' step step' : Nat}
    {t t' : BitVec 64}
    (leafBound : lf' < 4096) (eq : chainAt l.val lf c step t = chainAt l'.val lf' c' step' t') :
    l = l' ∧ lf % 4096 = lf' ∧ t = t' := by
  have hl := l.isLt
  have hl' := l'.isLt
  simp only [chainAt] at eq
  split at eq <;> split at eq <;>
    obtain ⟨header, tree⟩ := address_injective eq <;>
    have same := congrArg BitVec.toNat header <;>
    simp only [w0WotsStep, w0PrfWots, BitVec.toNat_ofNat] at same
  all_goals
    first
    | omega
    | exact ⟨Fin.ext (by omega), by omega, tree⟩

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem xmssPair_position {l l' : Fin 4} {k p k' p' : Nat} {t t' : BitVec 64}
    (i : Fin 2) (valid : SecBlindGame.ValidXmssMerge l.val k p)
    (height : k' ≤ htH l') (position : p' < xmssLevelCount (htN l') k')
    (eq : xmssAt l.val (k - 1) (2 * p + i.val) t = xmssAt l'.val k' p' t') :
    l = l' ∧ t = t' ∧
      ((k - 1 = k' ∧ 2 * p + i.val = p') ∨ (l.val = 3 ∧ k = 8 ∧ p = 1 ∧ k' = 6 ∧ p' = 6)) := by
  have hl := l.isLt
  have hl' := l'.isLt
  have shape (j : Fin 4) : htH j ≤ 10 ∧ htN j ≤ 1024 := by fin_cases j <;> decide
  obtain ⟨hHeight, hLeaves⟩ := shape l
  obtain ⟨hHeight', hLeaves'⟩ := shape l'
  rw [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta] at valid
  obtain ⟨positive, bounded, both⟩ := valid
  have idx := i.isLt
  have nodes := xmss_count_le (htN l) (k - 1)
  have nodes' := xmss_count_le (htN l') k'
  simp only [xmssAt] at eq
  split at eq <;> (try split at eq) <;> (try split at eq) <;> (try split at eq)
  all_goals
    obtain ⟨header, tree⟩ := address_injective eq
    have same := congrArg BitVec.toNat header
    simp only [w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at same
    first
    | omega
    | exact ⟨Fin.ext (by omega), tree, Or.inl ⟨by omega, by omega⟩⟩
    | exact ⟨Fin.ext (by omega), tree, Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
    | have layer : l = 3 := Fin.ext (by omega)
      have level : k - 1 = 6 := by omega
      rw [layer, level] at both
      change 2 * p + 1 < 7 at both
      omega

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem layerOpens_paired (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256) :
    PairedSites (layerOpens d l y) := by
  intro q f frame narrow a ha b hb
  suffices all : ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ layerOpens d l y →
      b.1 ∈ layerOpens d l y from ⟨all a ha b hb, all b hb a ha⟩
  intro a ha b hb opened
  have shape := layerOpens_shape d l y opened
  cases narrowInputs_cases frame narrow with
  | bgs ow tree sites =>
    obtain ⟨i, hi⟩ := sites a ha
    rcases shape with ⟨c, step, _, _, eq⟩ | ⟨k, p, _, _, _, eq⟩
    all_goals
      rw [hi] at eq
      simp only [edgeAt, chainAt, xmssAt, show bgsCAt 0 0 ≠ 0 by decide, if_false] at eq
      split at eq <;> (try split at eq) <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0BgsEdge, w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat] at header <;> omega
  | top lvl p tree level pos sites =>
    obtain ⟨i, hi⟩ := sites a ha
    rcases shape with ⟨c, step, _, _, eq⟩ | ⟨k, p', _, _, _, eq⟩
    all_goals
      rw [hi] at eq
      simp only [topAt, ownerAt, chainAt, xmssAt, show 0 ≠ bgsDepth 0 by decide, if_false] at eq
      split at eq <;> split at eq <;> (try split at eq) <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0BgsTopMerge, w0BgsMerge, w0PrfWots, w0WotsStep, w0WotsCompress,
          w0XmssNode, BitVec.toNat_ofNat] at header <;> omega
  | wots l' lf tree sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    rw [hj]
    rcases shape with ⟨c, step, lower, upper, eq⟩ | ⟨k, p, _, _, _, eq⟩
    · rw [hi] at eq
      have lfBound : htLeafIdx d.treeIdx.val l < 4096 :=
        (htLeafIdx_lt_htN d.treeIdx l).trans (by fin_cases l <;> decide)
      obtain ⟨rfl, leaf, treeEq⟩ :=
        chainAt_position lfBound eq
      have normalized : chainAt l'.val lf j.val (htW l' - 1) tree =
          chainAt l'.val (lf % 4096) j.val (htW l' - 1) tree := by
        simp only [chainAt, w0PrfWots, w0WotsStep, Nat.mod_mod]
      rw [normalized, leaf, treeEq]
      exact layerOpens_endpoint d l' y (receiptValid_of_below (lower.trans_lt upper)) j
    · rw [hi] at eq
      simp only [chainAt, xmssAt] at eq
      split at eq <;> split at eq <;> (try split at eq) <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat] at header <;> omega
  | xmss l' k p tree valid sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    rw [hj]
    rcases shape with ⟨c, step, _, _, eq⟩ | ⟨k', p', height, position, active, eq⟩
    · rw [hi] at eq
      simp only [chainAt, xmssAt] at eq
      split at eq <;> split at eq <;> (try split at eq) <;>
        have header := congrArg BitVec.toNat (address_injective eq).1 <;>
        simp only [w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat] at header <;> omega
    · rw [hi] at eq
      obtain ⟨rfl, rfl, ordinary | ⟨layer, rfl, rfl, rfl, rfl⟩⟩ :=
        xmssPair_position i valid height position eq
      · obtain ⟨rfl, pos⟩ := ordinary
        rw [SecBlindGame.ValidXmssMerge, dif_pos l'.isLt, Fin.eta] at valid
        obtain ⟨positive, bounded, both⟩ := valid
        have level : k - 1 < htH l' := by omega
        have same : htLeafIdx d.treeIdx.val l' / 2 ^ (k - 1) / 2 = p := by
          rw [← active, ← pos]
          have index := i.isLt
          omega
        exact layerOpens_child_pair d l' y ⟨k - 1, level⟩ p both same j
      · have eq : l' = 3 := Fin.ext layer
        subst l'
        have act7 : htLeafIdx d.treeIdx.val 3 / 2 ^ 7 / 2 = 1 := by
          have leaf : htLeafIdx d.treeIdx.val 3 < 448 := htLeafIdx_lt_htN d.treeIdx 3
          change 6 / 2 = htLeafIdx d.treeIdx.val 3 / 2 ^ 6 / 2 at active
          omega
        fin_cases j
        · exact (layerOpens_promoted_pair d y act7).1
        · exact (layerOpens_promoted_pair d y act7).2

inductive BgsOpened (d : HMsgDecoded) : Address → Prop
  | top (k : Fin 4) (p : Nat) (bounded : p < 2 ^ (4 - k.val))
      (pair : p / 2 = d.uIdx.val / 2 ^ k.val / 2) :
      BgsOpened d (topAt (3 - k.val + 1) p (bgsTree d))
  | root : BgsOpened d (topAt 0 0 (bgsTree d))
  | owner (ri ow : Nat) (round : ri < 8) (owner : ow < 64)
      (first : ri = 0 → ow = d.uIdx.val) :
      BgsOpened d (ownerAt ri ow 0 0 (bgsTree d))
  | guard (ri ow lf step : Nat) : BgsOpened d (guardAt ri ow lf step (bgsTree d))
  | edge (ri ow dep idx step : Nat) (round : ri < 8) (owner : ow < 64)
      (depth : dep < 6) (first : ri = 0 → ow = d.uIdx.val) :
      BgsOpened d (edgeAt ri ow dep idx step (bgsTree d))

theorem bgsOwnerOpens_shape (d : HMsgDecoded) (ri ow lf depth : Nat)
    (steps : Nat → Nat) (round : ri < 8) (owner : ow < 64) (bound : depth ≤ 6)
    (first : ri = 0 → ow = d.uIdx.val)
    {a : Address} (opened : a ∈ bgsOwnerOpens (bgsTree d) ri ow lf depth steps) :
    BgsOpened d a := by
  simp only [bgsOwnerOpens, List.mem_cons, List.mem_append] at opened
  rcases opened with (rfl | guard) | edge
  · exact .owner ri ow round owner first
  · obtain ⟨step, _, rfl⟩ := List.mem_map.mp guard
    exact .guard ri ow lf step
  · obtain ⟨k, level, opened⟩ := List.mem_flatMap.mp edge
    have lower := List.mem_range.mp level
    rcases List.mem_append.mp opened with active | sibling
    · obtain ⟨step, _, rfl⟩ := List.mem_map.mp active
      exact .edge ri ow (depth - k - 1) (lf / 2 ^ k) step round owner (by omega) first
    · obtain ⟨step, _, rfl⟩ := List.mem_map.mp sibling
      exact .edge ri ow (depth - k - 1) ((lf / 2 ^ k) ^^^ 1) step round owner (by omega) first

open private xor_one_div_two from ShrincsGolfCandidate.R2a.Extraction in
theorem bgsOpens_shape (d : HMsgDecoded) {a : Address} (opened : a ∈ bgsOpens d) :
    BgsOpened d a := by
  have ho (ri : Fin 7) (zero : ri.val = 0) : roundOwner d ri = d.uIdx.val := if_pos zero
  have stable (k : Fin 4) :
      BgsOpened d (topAt (3 - k.val + 1) (d.uIdx.val / 2 ^ k.val) (bgsTree d)) := by
    refine .top k _ ?_ rfl
    have u := d.uIdx.isLt
    fin_cases k <;> norm_num at * <;> omega
  have sibling (k : Fin 4) : BgsOpened d (bgsTopSite d k) :=
    .top k _ (sibling_lt_pow (index := d.uIdx.val) (height := 4) d.uIdx.isLt k.isLt)
      (xor_one_div_two _)
  rcases List.mem_append.mp opened with receipt | opened
  · rcases List.mem_append.mp receipt with earlier | last
    · rcases List.mem_append.mp earlier with top | rounds
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp top
        exact sibling k
      · obtain ⟨ri, _, member⟩ := List.mem_flatMap.mp rounds
        rcases List.mem_cons.mp member with rfl | edges
        · exact .guard ri.val (roundOwner d ri) (d.leaves6 ri).val _
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp edges
          exact .edge ri.val (roundOwner d ri) (5 - k.val) _ _
            (ri.isLt.trans (by decide)) (roundOwner_lt d ri) (by omega) (ho ri)
    · rcases List.mem_cons.mp last with rfl | edges
      · exact .guard 7 (d.leaves6 6).val d.leaf7.val _
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp edges
        exact .edge 7 (d.leaves6 6).val (4 - k.val) _ _
          (by decide) (d.leaves6 6).isLt (by omega) (fun zero => by omega)
  · rcases List.mem_cons.mp opened with rfl | opened
    · exact .root
    · rcases List.mem_append.mp opened with opening | last
      · rcases List.mem_append.mp opening with top | rounds
        · obtain ⟨k, _, member⟩ := List.mem_flatMap.mp top
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          exact member.elim (fun eq => eq.symm ▸ stable k) (fun eq => eq.symm ▸ sibling k)
        · obtain ⟨ri, _, member⟩ := List.mem_flatMap.mp rounds
          exact bgsOwnerOpens_shape d ri.val (roundOwner d ri) (d.leaves6 ri).val 6 _
            (ri.isLt.trans (by decide)) (roundOwner_lt d ri) le_rfl (ho ri) member
      · exact bgsOwnerOpens_shape d 7 (d.leaves6 6).val d.leaf7.val 5 _
          (by decide) (d.leaves6 6).isLt (by decide) (fun zero => by omega) last

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem bgsOpened_rootChildren (d : HMsgDecoded) {a : Address}
    (shape : BgsOpened d a) (ow : Nat) (tree : BitVec 64) (i j : Fin 2)
    (eq : a = edgeAt 0 ow 0 i.val (bgsCAt 0 0) tree) :
    edgeAt 0 ow 0 j.val (bgsCAt 0 0) tree ∈ bgsOpens d ∧
      ownerAt 0 ow 0 0 tree ∈ bgsOpens d := by
  have normalized : edgeAt 0 ow 0 j.val (bgsCAt 0 0) tree =
      edgeAt 0 (ow % 64) 0 j.val (bgsCAt 0 0) tree := by
    simp only [edgeAt, show bgsCAt 0 0 ≠ 0 by decide, if_false, w0BgsEdge, Nat.mod_mod]
  cases shape <;>
    simp only [topAt, edgeAt, guardAt, ownerAt, show bgsCAt 0 0 ≠ 0 by decide,
      show 0 ≠ bgsDepth 0 by decide, if_false] at eq
  all_goals try split at eq <;> try split at eq <;> try split at eq
  all_goals
    obtain ⟨header, treeEq⟩ := address_injective eq
    have same := congrArg BitVec.toNat header
    simp only [w0BgsTopMerge, w0BgsMerge, w0BgsEdge, w0PrfBgs, w0BgsGuard, w0BgsLeaf,
      BitVec.toNat_ofNat] at same
    first
    | omega
    | rename_i ri ownerIdx dep idx step rBound oBound depth first _
      have r0 : ri = 0 := by omega
      have h : ow % 64 = d.uIdx.val := (show ow % 64 = ownerIdx by omega).trans (first r0)
      constructor
      · rw [normalized, h, ← treeEq]
        exact bgsOpens_root_children d j
      · have normalizeOwner : ownerAt 0 ow 0 0 tree = ownerAt 0 (ow % 64) 0 0 tree := by
          simp only [ownerAt, show 0 ≠ bgsDepth 0 by decide, if_false, w0BgsMerge, Nat.mod_mod]
        rw [normalizeOwner, h, ← treeEq]
        exact bgsOpens_owner_zero d

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem bgsOpened_top_pair (d : HMsgDecoded) {a : Address}
    (shape : BgsOpened d a) (lvl p : Nat) (tree : BitVec 64) (i j : Fin 2)
    (level : lvl < 4) (pos : p < 2 ^ lvl)
    (eq : a = topAt (lvl + 1) (2 * p + i.val) tree) :
    topAt (lvl + 1) (2 * p + j.val) tree ∈ bgsOpens d ∧ topAt lvl p tree ∈ bgsOpens d := by
  have pBound : p < 8 := pos.trans_le (Nat.pow_le_pow_right (by decide) (show lvl ≤ 3 by omega))
  have iBound := i.isLt
  have jBound := j.isLt
  have opened (k : Fin 4) (hlevel : lvl + 1 = 3 - k.val + 1)
      (hp : p = d.uIdx.val / 2 ^ k.val / 2) (ht : bgsTree d = tree) :
      topAt (lvl + 1) (2 * p + j.val) tree ∈ bgsOpens d ∧ topAt lvl p tree ∈ bgsOpens d := by
    constructor
    · have joined : (2 * p + j.val) / 2 = d.uIdx.val / 2 ^ k.val / 2 := by omega
      rw [hlevel, ← ht]
      rcases position_in_pair (2 * p + j.val) _ joined with eq | eq
      · rw [eq]; exact (bgsOpens_top_pair d k).1
      · rw [eq]; exact (bgsOpens_top_pair d k).2
    · by_cases highest : k.val = 3
      · have root : lvl = 0 := by omega
        have zero : p = 0 := by rw [root] at pos; omega
        rw [root, zero, ← ht]
        apply List.mem_append_right
        exact List.mem_cons_self ..
      · let next : Fin 4 := ⟨k.val + 1, by have := k.isLt; omega⟩
        have parentLevel : lvl = 3 - next.val + 1 := by dsimp [next]; omega
        have parentPos : p = d.uIdx.val / 2 ^ next.val := by
          rw [hp]
          simp only [next, pow_succ, Nat.div_div_eq_div_mul]
        rw [parentLevel, parentPos, ← ht]
        exact (bgsOpens_top_pair d next).1
  cases shape with
  | top k p' bound samePair =>
    have kb := k.isLt
    have pBound' : p' < 16 := bound.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le 4 k.val))
    simp only [topAt, ownerAt, show 0 ≠ bgsDepth 0 by decide, if_false] at eq
    split at eq <;> split at eq <;>
      obtain ⟨header, treeEq⟩ := address_injective eq <;>
      have same := congrArg BitVec.toNat header <;>
      simp only [w0BgsTopMerge, w0BgsMerge, BitVec.toNat_ofNat] at same <;>
      first | omega | exact opened k (by omega) (by omega) treeEq
  | owner ri ow round owner first =>
    have depth := (bgs_depth_bounds ri).1
    simp only [topAt, ownerAt, show 0 ≠ bgsDepth ri by omega,
      show 0 ≠ bgsDepth 0 by decide, if_false] at eq
    split at eq <;>
      obtain ⟨header, treeEq⟩ := address_injective eq <;>
      have same := congrArg BitVec.toNat header <;>
      simp only [w0BgsTopMerge, w0BgsMerge, BitVec.toNat_ofNat] at same
    · have h := first (by omega)
      exact opened 0 (by omega) (by simp; omega) treeEq
    · omega
  | root | guard | edge =>
    simp only [topAt, guardAt, edgeAt, ownerAt, show 0 ≠ bgsDepth 0 by decide,
      show (0 : Nat) ≠ 4 by decide, if_false] at eq
    all_goals try split at eq <;> try split at eq <;> try split at eq
    all_goals
      have header := congrArg BitVec.toNat (address_injective eq).1
      simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs,
        w0BgsGuard, BitVec.toNat_ofNat] at header
      omega

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem bgsOpens_paired (d : HMsgDecoded) : PairedSites (bgsOpens d) := by
  intro q f frame narrow a ha b hb
  suffices all : ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ bgsOpens d →
      b.1 ∈ bgsOpens d from ⟨all a ha b hb, all b hb a ha⟩
  intro a ha b hb opened
  have shape := bgsOpens_shape d opened
  cases narrowInputs_cases frame narrow with
  | bgs ow tree sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    exact hj.symm ▸ (bgsOpened_rootChildren d shape ow tree i j hi).1
  | top lvl p tree level pos sites =>
    obtain ⟨i, hi⟩ := sites a ha
    obtain ⟨j, hj⟩ := sites b hb
    exact hj.symm ▸ (bgsOpened_top_pair d shape lvl p tree i j level pos hi).1
  | wots _ _ _ sites | xmss _ _ _ _ _ sites =>
    obtain ⟨i, hi⟩ := sites a ha
    generalize a.1 = site at shape hi
    cases shape <;>
      simp only [topAt, ownerAt, edgeAt, guardAt, chainAt, xmssAt,
        show (0 : Nat) ≠ 4 by decide, if_false] at hi
    all_goals try split at hi <;> try split at hi <;> try split at hi <;> try split at hi
    all_goals
      have header := congrArg BitVec.toNat (address_injective hi).1
      simp only [w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge, w0PrfBgs, w0BgsGuard,
        w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode, BitVec.toNat_ofNat] at header
      omega

def WotsStepBound (a : Address) : Prop :=
  headerField a 2 6 = 6 → ∀ l : Fin 4, headerField a 8 4 = l.val →
    headerField a 32 8 + 1 < htW l

open private field_at from ShrincsGolfCandidate.R2a.SecFinishBase in
theorem wotsStep_fields (l lf c step : Nat) (tree : BitVec 64) :
    let a := address (w0WotsStep l lf c step) tree
    headerField a 2 6 = 6 ∧ headerField a 8 4 = l % 16 ∧ headerField a 32 8 = step % 256 := by
  simp only [field_at, w0WotsStep, BitVec.toNat_ofNat]
  omega

set_option linter.unusedSimpArgs false in
open private field_at from ShrincsGolfCandidate.R2a.SecFinishBase in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent slot word
  from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem decoded_parent_wotsBound {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (valid : WotsStepBound f.site)
    {a : Address × BlindCore.Label} (mem : a ∈ f.inputs) :
    WotsStepBound a.1 := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  intro kind l layer
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  all_goals try split at layout
  all_goals try split at layout
  all_goals try cases layout
  all_goals dsimp only at kind layer ⊢
  all_goals simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at kind
  all_goals try split at kind <;> try split at kind <;> try split at kind
  all_goals
    try (exfalso
         clear * - kind
         simp only [field_at, w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsGuard, w0BgsEdge,
           w0PrfBgs, w0PrfWots, w0WotsStep, w0XmssNode, w0WotsCompress, BitVec.toNat_ofNat] at kind
         omega)
  · rename_i hkind _ _ nonzero
    have hs : slot q 32 8 < 256 := Nat.mod_lt _ (by decide)
    have hl : slot q 8 4 < 16 := Nat.mod_lt _ (by decide)
    obtain ⟨_, layerAt, stepAt⟩ :=
      wotsStep_fields (slot q 8 4) (slot q 12 12) (slot q 24 8) (slot q 32 8 - 1) (word q 1)
    rw [chainAt, if_neg nonzero, layerAt, Nat.mod_eq_of_lt hl] at layer
    change WotsStepBound (address (word0Of q) (word q 1)) at valid
    unfold WotsStepBound at valid
    simp only [field_at] at valid
    have bounded : slot q 32 8 + 1 < htW l := valid hkind l layer
    rw [chainAt, if_neg nonzero, stepAt, Nat.mod_eq_of_lt (by omega : slot q 32 8 - 1 < 256)]
    omega
  all_goals
    rename_i hlayer _ _ _ nonzero
    let l' : Fin 4 := ⟨slot q 8 4, hlayer⟩
    have width (l₀ : Fin 4) : htW l₀ ≤ 66 := by fin_cases l₀ <;> decide
    obtain ⟨_, layerAt, stepAt⟩ :=
      wotsStep_fields l'.val (slot q 12 12) i.val (htW l' - 1 - 1) (word q 1)
    have small : l'.val < 16 := l'.isLt.trans (by decide)
    have same : l' = l := by
      apply Fin.ext
      rw [chainAt, if_neg nonzero, layerAt, Nat.mod_eq_of_lt small] at layer
      exact layer
    have step : htW l' - 1 - 1 < 256 := by have := width l'; omega
    rw [chainAt, if_neg nonzero, stepAt, Nat.mod_eq_of_lt step, ← same]
    have strict (layer : Fin 4) : htW layer - 1 - 1 + 1 < htW layer := by
      fin_cases layer <;> decide
    exact strict l'

set_option linter.unusedSimpArgs false in
open private field_at from ShrincsGolfCandidate.R2a.SecFinishBase in
theorem needed_wotsBound {a : Address} (needed : NeededSite a) : WotsStepBound a := by
  induction needed with
  | first decoded head _ ih => exact decoded_parent_wotsBound decoded ih (head_mem head)
  | @narrow q f p frame narrow mem =>
    intro kind l layer
    cases narrowInputs_cases frame narrow with
    | wots l' lf tree sites =>
      obtain ⟨i, eq⟩ := sites p mem
      have nonzero : htW l' - 1 ≠ 0 := by fin_cases l' <;> decide
      have small : l'.val < 16 := l'.isLt.trans (by decide)
      have step : htW l' - 1 - 1 < 256 := by fin_cases l' <;> decide
      have fields := wotsStep_fields l'.val lf i.val (htW l' - 1 - 1) tree
      dsimp only at fields
      rw [eq, chainAt, if_neg nonzero, fields.2.1, Nat.mod_eq_of_lt small] at layer
      have same : l' = l := Fin.ext layer
      subst l
      rw [eq, chainAt, if_neg nonzero, fields.2.2, Nat.mod_eq_of_lt step]
      fin_cases l' <;> decide
    | bgs _ _ sites | top _ _ _ _ _ sites | xmss _ _ _ _ _ sites =>
      obtain ⟨i, eq⟩ := sites p mem
      rw [eq] at kind
      simp only [topAt, edgeAt, xmssAt, ownerAt, show bgsCAt 0 0 ≠ 0 by decide,
        if_false] at kind
      all_goals try split at kind <;> try split at kind <;> try split at kind
      all_goals
        simp only [field_at, w0BgsTopMerge, w0BgsMerge, w0BgsLeaf, w0BgsEdge,
          w0XmssNode, w0WotsCompress, BitVec.toNat_ofNat] at kind
        omega

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem chainAt_coordinates {l lf c step l' lf' c' step' : Nat} {t t' : BitVec 64}
    (bound : step ≤ 256) (bound' : step' ≤ 256)
    (eq : chainAt l lf c step t = chainAt l' lf' c' step' t') :
    l % 16 = l' % 16 ∧ lf % 4096 = lf' % 4096 ∧ c % 256 = c' % 256 ∧
      step = step' ∧ t = t' := by
  simp only [chainAt] at eq
  split at eq <;> split at eq <;>
    obtain ⟨header, tree⟩ := address_injective eq <;>
    have same := congrArg BitVec.toNat header <;>
    simp only [w0WotsStep, w0PrfWots, BitVec.toNat_ofNat] at same
  all_goals first | omega | exact ⟨by omega, by omega, by omega, by omega, tree⟩

set_option linter.unusedSimpArgs false in
open private field_at from ShrincsGolfCandidate.R2a.SecFinishBase in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent Layout.serialize
  slot word address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem layerOpens_closed (d : HMsgDecoded) (l : Fin 4) (y : BitVec 256) :
    AnchorClosed (fun a => a ∈ layerOpens d l y) := by
  intro q f p frame head needed active
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (head_mem head)
  have shape := layerOpens_shape d l y active
  clear head active frame
  have leafSmall : htLeafIdx d.treeIdx.val l < 4096 :=
    (htLeafIdx_lt_htN d.treeIdx l).trans (by fin_cases l <;> decide)
  have width : htW l ≤ 66 := by fin_cases l <;> decide
  have layerSmall : l.val < 16 := l.isLt.trans (by decide)
  have cSmall (c : Fin (htL l)) : c.val < 256 :=
    c.isLt.trans_le ((htL_le_23 l).trans (by decide))
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  all_goals try split at layout
  all_goals try split at layout
  all_goals try cases layout
  all_goals dsimp only [Layout.frame, Layout.serialize] at serialized needed ⊢
  all_goals dsimp only at shape
  all_goals
    rcases shape with ⟨c, step, low, high, eq⟩ | ⟨k, p', height, position, path, eq⟩
  all_goals
    try (exfalso
         clear * - eq
         simp only [topAt, guardAt, edgeAt, chainAt, xmssAt, ownerAt] at eq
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
    have top := needed_wotsBound needed kind l lfield
    rw [sfield] at top
    have shown := layerOpens_chain d l y c (slot q 32 8 + 1) (by omega) top
    simpa only [chainAt, if_neg (by omega : slot q 32 8 + 1 ≠ 0), Nat.add_sub_cancel] using shown
  · rename_i hlayer _ _
    let l' : Fin 4 := ⟨slot q 8 4, hlayer⟩
    have hwidth (layer : Fin 4) : htW layer ≤ 66 := by fin_cases layer <;> decide
    obtain ⟨layer, leaf, _, _, tree⟩ := chainAt_coordinates
      (by have := hwidth l'; omega : htW l' - 1 ≤ 256) (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    have header := congrArg word0Of serialized
    simp only [reqWotsCompress] at header
    split at header <;> simp only [word0Of_qBlock6, word0Of_qBlock7] at header
    all_goals
      rw [layer, leaf] at header
      rw [header, tree]
      have opened := layerOpens_path d l y 0 (Nat.zero_le _)
      rw [pow_zero, Nat.div_one, xmssAt, if_pos (show (0 : Nat) = 0 from rfl)] at opened
      exact opened
  · rename_i hlayer _ _
    let l' : Fin 4 := ⟨slot q 8 4, hlayer⟩
    have hwidth (layer : Fin 4) : htW layer ≤ 66 := by fin_cases layer <;> decide
    obtain ⟨layer, leaf, _, _, tree⟩ := chainAt_coordinates
      (by have := hwidth l'; omega : htW l' - 1 ≤ 256) (by omega : step ≤ 256) eq
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 8 4 < 16),
      Nat.mod_eq_of_lt layerSmall] at layer
    rw [Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : slot q 12 12 < 4096),
      Nat.mod_eq_of_lt leafSmall] at leaf
    have header := congrArg word0Of serialized
    simp only [reqWotsCompress] at header
    split at header <;> simp only [word0Of_qBlock6, word0Of_qBlock7] at header
    all_goals
      rw [layer, leaf] at header
      rw [header, tree]
      have opened := layerOpens_path d l y 0 (Nat.zero_le _)
      rw [pow_zero, Nat.div_one, xmssAt, if_pos (show (0 : Nat) = 0 from rfl)] at opened
      exact opened
  · have valid : SecBlindGame.ValidXmssMerge (slot q 8 4) (slot q 12 4) (slot q 16 12) := by
      assumption
    have layerBound : slot q 8 4 < 4 := by
      unfold SecBlindGame.ValidXmssMerge at valid
      split at valid <;> first | assumption | contradiction
    let l' : Fin 4 := ⟨slot q 8 4, layerBound⟩
    obtain ⟨layers, tree, positionEq | ⟨top, topHeight, root, hk6, hp6⟩⟩ :=
      xmssPair_position (l := l') (l' := l) (k := slot q 12 4) (p := slot q 16 12)
        (k' := k) (p' := p') (t := word q 1) (t' := htTreeAddr d.treeIdx.val l)
        i valid height position eq
    all_goals
      have sameLayer : slot q 8 4 = l.val := congrArg Fin.val layers
      have header := congrArg word0Of serialized
      simp only [reqXmssNode, word0Of_qBlock1] at header
      rw [sameLayer] at header
      rw [header, tree]
    · obtain ⟨level, pos⟩ := positionEq
      rw [SecBlindGame.ValidXmssMerge, dif_pos layerBound] at valid
      have h := valid.2.1
      change slot q 12 4 ≤ htH l' at h
      rw [layers] at h
      have kPos := valid.1
      have parent : htLeafIdx d.treeIdx.val l / 2 ^ slot q 12 4 = slot q 16 12 := by
        have index := i.isLt
        rw [← level, ← pos] at path
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ slot q 12 4), pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      have nonpromoted : ¬ (l.val = 3 ∧ slot q 12 4 = 7 ∧ slot q 16 12 = 3) := by
        rintro ⟨hl, ht, idx⟩
        have eq : l' = 3 := Fin.ext (sameLayer.trans hl)
        have pair := valid.2.2
        change 2 * slot q 16 12 + 1 < xmssLevelCount (htN l') (slot q 12 4 - 1) at pair
        rw [eq, ht, idx] at pair
        exact (by decide : ¬ 2 * 3 + 1 < xmssLevelCount (htN 3) (7 - 1)) pair
      have opened := layerOpens_path d l y (slot q 12 4) h
      rw [parent, xmssAt, if_neg (by omega : slot q 12 4 ≠ 0), if_neg nonpromoted] at opened
      exact opened
    · have eq : l = 3 := Fin.ext (sameLayer.symm.trans top)
      rw [topHeight, root, eq]
      have leaf := htLeafIdx_lt_htN d.treeIdx 3
      have opened := layerOpens_path d 3 y 8 (by decide)
      rw [eq, hk6, hp6] at path
      have rootLeaf : htLeafIdx d.treeIdx.val 3 / 2 ^ 8 = 1 := by
        change htLeafIdx d.treeIdx.val 3 < 448 at leaf
        change 6 / 2 = htLeafIdx d.treeIdx.val 3 / 2 ^ 6 / 2 at path
        omega
      rw [rootLeaf, xmssAt, if_neg (by decide : (8 : Nat) ≠ 0),
        if_neg (by decide : ¬ ((3 : Fin 4).val = 3 ∧ 8 = 7 ∧ 1 = 3))] at opened
      exact opened

theorem earlySites_paired (d : HMsgDecoded) (l : Fin 4) : PairedSites (earlySites d l) := by
  intro q f frame narrow a ha b hb
  simp only [earlySites, List.mem_cons, htInput_not_input d l q f a frame ha,
    htInput_not_input d l q f b frame hb, false_or]
  exact layerOpens_paired d l 0 q f frame narrow a ha b hb

theorem earlySites_closed (d : HMsgDecoded) (l : Fin 4) : AnchorClosed (fun a => a ∈ earlySites d l) := by
  intro q f p frame head needed opened
  change p.1 ∈ htInputSite d l :: preMerkleSites d l at opened
  rcases List.mem_cons.mp opened with same | prior
  · exact (htInput_not_input d l q f p frame (head_mem head) same).elim
  · exact List.mem_cons_of_mem _ (layerOpens_closed d l 0 q f p frame head needed prior)

theorem openLayer_exposure (d : HMsgDecoded) (l : Fin 4)
    (s : SecBlindGame.State Address) (inv : ExposureInvariant s.seen)
    (out : Option (HtLayerSig l) × Nat × SecBlindGame.State Address)
    (run : out ∈ support (openLayer d l s)) : ExposureInvariant out.2.2.seen := by
  simp only [openLayer,mem_support_bind_iff] at run
  obtain ⟨seen,pre,⟨found,next⟩,step,rest⟩ := run
  have preInv := inv.expose pre (earlySites_paired d l) (earlySites_closed d l)
  have same := readWotsGrind_seen _ _ _ _ _ _ _ step
  have opened : ExposureInvariant next.seen := by rw [same]; exact preInv
  cases found with
  | none =>
    simp only [mem_support_pure_iff] at rest
    subst out
    exact opened
  | some hit =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
    obtain ⟨seen, openedSites, rfl⟩ := rest
    exact opened.expose openedSites (layerOpens_paired d l hit.2) (layerOpens_closed d l hit.2)

theorem openSign_exposure (row : Row) (s : SecBlindGame.State Address)
    (inv : ExposureInvariant s.seen)
    (closed : ∀ d, AnchorClosed (fun a => a ∈ bgsOpens d))
    (out : Option (Short) × Nat × SecBlindGame.State Address)
    (run : out ∈ support (openSign row s)) : ExposureInvariant out.2.2.seen := by
  cases stop : SecAdvance.stop row with
  | none =>
    simp only [openSign, stop, mem_support_pure_iff] at run
    subst out
    exact inv
  | some ctr =>
    simp only [openSign, stop, mem_support_bind_iff] at run
    obtain ⟨⟨first, fee0, s0⟩, run0, rest⟩ := run
    have inv0 := openLayer_exposure _ 0 s inv (first, fee0, s0) run0
    cases first with
    | none =>
      simp only [mem_support_pure_iff] at rest
      subst out
      exact inv0
    | some l0 =>
      rw [mem_support_bind_iff] at rest
      obtain ⟨⟨second, fee1, s1⟩, run1, rest⟩ := rest
      have inv1 := openLayer_exposure _ 1 s0 inv0 (second, fee1, s1) run1
      cases second with
      | none =>
        simp only [mem_support_pure_iff] at rest
        subst out
        exact inv1
      | some l1 =>
        rw [mem_support_bind_iff] at rest
        obtain ⟨⟨third, fee2, s2⟩, run2, rest⟩ := rest
        have inv2 := openLayer_exposure _ 2 s1 inv1 (third, fee2, s2) run2
        cases third with
        | none =>
          simp only [mem_support_pure_iff] at rest
          subst out
          exact inv2
        | some l2 =>
          rw [mem_support_bind_iff] at rest
          obtain ⟨⟨fourth, fee3, s3⟩, run3, rest⟩ := rest
          have inv3 := openLayer_exposure _ 3 s2 inv2 (fourth, fee3, s3) run3
          cases fourth with
          | none =>
            simp only [mem_support_pure_iff] at rest
            subst out
            exact inv3
          | some l3 =>
            simp only [mem_support_bind_iff, mem_support_pure_iff] at rest
            obtain ⟨seen, exposed, rfl⟩ := rest
            exact inv3.expose exposed (bgsOpens_paired _) (closed _)

theorem liftBlind_support {α : Type} (p : OracleComp (BlindCore.Blind Address) α)
    (out : α) (run : out ∈ support (liftBlind p)) : out ∈ support p := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    simpa only [liftBlind, simulateQ_pure, mem_support_pure_iff] using run
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at run
    obtain ⟨reply, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, ih reply tail⟩

theorem blindStep_exposure (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain)
    (s : BlindGameState) (inv : ExposureInvariant s.circuit.seen)
    (sign : ∀ row circuit out, ExposureInvariant circuit.seen →
      out ∈ support (openSign row circuit) → ExposureInvariant out.2.2.seen)
    (out : Option (GameSpec.Range q) × BlindGameState)
    (run : out ∈ support (blindStep hi q s)) : ExposureInvariant out.2.circuit.seen := by
  rcases q with (⟨coin | hash⟩ | msg)
  · simp only [blindStep, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run
    exact inv
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, mem_support_pure_iff] at run
      subst out
      exact inv
    · by_cases tag : tagOf hash = 3
      · simp only [blindStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        exact inv
      · simp only [blindStep, room, tag, if_false, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨response, requested, rfl⟩ := run
        exact inv.request hi hash s.circuit response (liftBlind_support _ _ requested)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, mem_support_pure_iff] at run
      subst out
      exact inv
    · simp only [blindStep, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨row, _, ⟨reply, cost, circuit⟩, signed, tail⟩ := run
      have opened := sign row s.circuit (reply, cost, circuit) inv (liftBlind_support _ _ signed)
      by_cases expensive : cost > s.remaining
      · simp only [expensive, if_true, mem_support_pure_iff] at tail
        subst out
        exact opened
      · simp only [expensive, if_false, mem_support_pure_iff] at tail
        subst out
        exact opened

theorem blindRun_exposure {α : Type} (hi : SecBlindGame.HighTable Address)
    (p : OracleComp GameSpec α) (s : BlindGameState) (inv : ExposureInvariant s.circuit.seen)
    (sign : ∀ row circuit out, ExposureInvariant circuit.seen →
      out ∈ support (openSign row circuit) → ExposureInvariant out.2.2.seen)
    (out : Option α × BlindGameState) (run : out ∈ support (blindRun hi p s)) :
    ExposureInvariant out.2.circuit.seen := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [blindRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact inv
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨answer, next⟩, step, rest⟩ := run
    have preserved := blindStep_exposure hi q s inv sign (answer, next) step
    cases answer with
    | none =>
      simp only [mem_support_pure_iff] at rest
      subst out
      exact preserved
    | some x => exact ih x next preserved rest

theorem blindGame_exposure (hi : SecBlindGame.HighTable Address) (a : V3Adversary)
    (Q : Nat)
    (bgsClosed : ∀ d, AnchorClosed (fun site => site ∈ bgsOpens d))
    (out : Option GameOutput × BlindGameState) (run : out ∈ support (blindGame hi a Q)) :
    ExposureInvariant out.2.circuit.seen ∧ ClosedExposure out.2.circuit.seen := by
  simp only [blindGame, mem_support_bind_iff] at run
  obtain ⟨root, _, rest⟩ := run
  have initial : ExposureInvariant (Function.update (fun _ => none) keygenRoot (some root)) :=
    ⟨pairedExposed_keygen (fun _ => root), anchorClosed_keygen (fun _ => root)⟩
  have preserved := blindRun_exposure hi (queryGame a (root.extractLsb' 0 128)) _ initial
    (fun row circuit out inv ran => openSign_exposure row circuit inv bgsClosed out ran)
    out rest
  exact ⟨preserved, anchorClosed_closed preserved.2⟩

def LoggedAttempts (ts : SecAdvance.State) (log : GameLog) : Prop :=
  ∀ m r, ts.signed m = some r → ∃ e ∈ log, e.1 = m

theorem signFrom_logged (ts : SecCoverage.TapeState) (log : GameLog)
    (prior : LoggedAttempts ts.1 log) (m : Message) (reply : Option (Short))
    (out : Row × SecCoverage.TapeState) (run : out ∈ support (SecAdvance.signFrom ts.1 m ts.2)) :
    LoggedAttempts out.2.1 (⟨m, reply⟩ :: log) := by
  have preserved (state : SecAdvance.State) (same : ∀ n ≠ m, state.signed n = ts.1.signed n) :
      LoggedAttempts state (⟨m, reply⟩ :: log) := by
    intro n r assigned
    by_cases eq : n = m
    · subst n
      exact ⟨_, List.mem_cons_self .., rfl⟩
    · obtain ⟨entry, member, name⟩ := prior n r ((same n eq).symm.trans assigned)
      exact ⟨entry, List.mem_cons_of_mem _ member, name⟩
  cases assigned : ts.1.signed m with
  | some row =>
    simp only [SecAdvance.signFrom, assigned, mem_support_pure_iff] at run
    subst out
    exact preserved ts.1 (fun _ _ => rfl)
  | none =>
    have installed (row : Row) : LoggedAttempts (SecAdvance.install ts.1 m row) (⟨m, reply⟩ :: log) :=
      preserved _ (fun n ne => Function.update_of_ne ne _ _)
    cases tape : ts.2 with
    | nil =>
      simp only [SecAdvance.signFrom, assigned, tape, support_map] at run
      obtain ⟨row, _, rfl⟩ := run
      exact installed (SecAdvance.effective ts.1 m row)
    | cons row rest =>
      simp only [SecAdvance.signFrom, assigned, tape, mem_support_pure_iff] at run
      subst out
      exact installed (SecAdvance.effective ts.1 m row)

theorem observeLeft_support {α : Type} (g : BlindCore.Table Address)
    (history : List HMsgDecoded) (seen : BindingState) (ts : SecCoverage.TapeState)
    (q : SecAdvance.TapeSpec.Domain) (f : SecAdvance.TapeSpec.Range q → α)
    (out : TapeObservation (α × BindingState))
    (run : out ∈ support (tapeObserve history
      (tapeBlindRun g (f <$> (liftM (BlindGameSpec.query (.inl q)) : OracleComp BlindGameSpec _)) seen) ts)) :
    ∃ step ∈ support (SecCoverage.step q ts),
      out.coverage.value.1 = f step.1 ∧ out.coverage.state = step.2 := by
  rw [tapeBlindRun_map, tapeBlindRun_left, tapeObserve_map_value, tapeObserve_map_value,
    observe_tapeQuery] at run
  simp only [Functor.map_map, support_map] at run
  obtain ⟨step, ran, rfl⟩ := run
  exact ⟨step, ran, rfl, rfl⟩

theorem observeLift_support {α β : Type} (g : BlindCore.Table Address)
    (history : List HMsgDecoded) (seen : BindingState) (ts : SecCoverage.TapeState)
    (p : OracleComp (BlindCore.Blind Address) α) (f : α → β)
    (out : TapeObservation (β × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindRun g (f <$> liftBlind p) seen) ts)) :
    ∃ x, out.coverage.value.1 = f x ∧ out.coverage.state = ts := by
  rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins] at run
  simp only [Functor.map_map, support_map] at run
  obtain ⟨step, _, rfl⟩ := run
  exact ⟨step.1, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency true in
theorem observed_blindStep_logged (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (q : GameSpec.Domain)
    (s : BlindGameState) (seen : BindingState) (ts : SecCoverage.TapeState)
    (prior : LoggedAttempts ts.1 s.log)
    (out : TapeObservation ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindRun g (blindStep hi q s) seen) ts))
    (returned : out.coverage.value.1.1.isSome = true) :
    LoggedAttempts out.coverage.state.1 out.coverage.value.1.2.log := by
  rcases q with (⟨coin | q⟩ | msg)
  · let f := fun x : World.Range (.inl coin) => (some x, s)
    obtain ⟨step, ran, value, state⟩ := observeLeft_support g history seen ts (.inl (.inl coin)) f out
      (by rw [map_eq_pure_bind]; exact run)
    change step ∈ support ((fun x => (x, ts)) <$> query (spec := unifSpec) coin) at ran
    rw [support_map] at ran
    obtain ⟨x, _, rfl⟩ := ran
    rw [value, state]
    exact prior
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
      subst out
      cases returned
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    by_cases tag : tagOf q = 3
    · let f := fun x : BitVec 256 => (some x, next)
      obtain ⟨step, ran, value, state⟩ := observeLeft_support g history seen ts (.inl (.inr q)) f out (by
        rw [map_eq_pure_bind]
        simp only [blindStep, room, tag, if_false, if_true] at run
        exact run)
      change step ∈ support ((fun z : BitVec 256 × SecAdvance.State => (z.1, z.2, ts.2)) <$>
        SecAdvance.raw q ts.1) at ran
      rw [support_map] at ran
      obtain ⟨raw, ran, rfl⟩ := ran
      rw [value, state]
      intro m r signed
      exact prior m r ((raw_keeps_signed ts.1 q raw ran).symm ▸ signed)
    · let f := fun x : BitVec 256 × SecBlindGame.State Address =>
        (some x.1, {next with circuit := x.2})
      obtain ⟨x, value, state⟩ := observeLift_support g history seen ts
        (SecBlindGame.request decode hi q s.circuit) f out
        (by simpa only [blindStep, room, tag, if_false, f, next, map_eq_pure_bind] using run)
      rw [value, state]
      exact prior
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
      subst out
      cases returned
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at run
    rw [tapeObserve_bind, mem_support_bind_iff] at run
    obtain ⟨head, headRun, tailRun⟩ := run
    have headMapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨step, stepped, headValue, headState⟩ :=
      observeLeft_support g history seen ts (.inr msg) id head (by rw [headMapped]; exact headRun)
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Short) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else
        let next : BlindGameState := {s with
          circuit := x.2.2
          remaining := s.remaining - x.2.1
          log := ⟨msg, x.1⟩ :: s.log}
        (some x.1, next)
    obtain ⟨⟨reply, cost, circuit⟩, tailValue, tailState⟩ :=
      observeLift_support g history head.coverage.value.2 head.coverage.state
        (openSign head.coverage.value.1 s.circuit) f tail (by
          simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
          simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun)
    change tail.coverage.value.1.1.isSome = true at returned
    rw [tailValue] at returned
    by_cases expensive : s.remaining < cost
    · simp only [f, expensive, if_true, Option.isSome_none, Bool.false_eq_true] at returned
    · change LoggedAttempts tail.coverage.state.1 tail.coverage.value.1.2.log
      rw [tailState, headState, tailValue]
      simp only [f, expensive, if_false]
      exact signFrom_logged ts s.log prior msg reply step stepped

theorem observed_blindRun_logged {α : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (p : OracleComp GameSpec α)
    (s : BlindGameState) (seen : BindingState) (ts : SecCoverage.TapeState)
    (prior : LoggedAttempts ts.1 s.log) (out : TapeObservation ((Option α × BlindGameState) × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindRun g (blindRun hi p s) seen) ts))
    (returned : out.coverage.value.1.1.isSome = true) :
    LoggedAttempts out.coverage.state.1 out.coverage.value.1.2.log := by
  induction p using OracleComp.inductionOn generalizing s seen ts out with
  | pure x =>
    simp only [blindRun, construct_pure, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
    subst out
    exact prior
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at run
    rw [tapeObserve_bind, mem_support_bind_iff] at run
    obtain ⟨step, stepRan, ran⟩ := run
    rw [support_map] at ran
    obtain ⟨tail, tailRan, rfl⟩ := ran
    cases answer : step.coverage.value.1.1 with
    | none =>
      simp only [answer, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at tailRan
      subst tail
      cases returned
    | some x =>
      simp only [answer] at tailRan
      have stepLogged := observed_blindStep_logged g hi history q s seen ts prior step stepRan
        (by rw [answer]; rfl)
      exact ih x step.coverage.value.1.2 step.coverage.value.2 step.coverage.state
        stepLogged tail tailRan returned

theorem observed_blindGame_logged (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (a : V3Adversary) (Q : Nat)
    (tape : List Row) (out : ObservedGame)
    (run : out ∈ support (tapeObserve history (tapeBlindGame g hi a Q) (SecAdvance.initial, tape)))
    (returned : out.coverage.value.1.1.isSome = true) :
    LoggedAttempts out.coverage.state.1 out.coverage.value.1.2.log := by
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at run
  rw [tapeObserve_bind, mem_support_bind_iff] at run
  obtain ⟨head, headRan, tailRan⟩ := run
  rw [tapeBlindRun_liftBlind, tapeObserve_coins, support_map] at headRan
  obtain ⟨v, _, rfl⟩ := headRan
  rw [support_map] at tailRan
  obtain ⟨tail, ran, rfl⟩ := tailRan
  let start : BlindGameState :=
    ⟨⟨Function.update (fun _ => none) keygenRoot (some v.1), ∅⟩, Q - KEYGEN_CALLS, [], []⟩
  apply observed_blindRun_logged g hi history (queryGame a (v.1.extractLsb' 0 128)) start v.2
    (SecAdvance.initial, tape) _ tail ran returned
  intro m r cached
  cases cached

theorem wotsCollision_impossible_on_grind_prefix
    (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : BitVec 256) (target : Nat) (j : Nat)
    (within : ∀ c, findWotsCtrF h l lf tree canonical target = some c → j ≤ c) :
    ¬ WotsCollision h l lf tree canonical target (reqWotsDigest l.val lf j tree canonical) := by
  rintro ⟨c, stop, distinct, collision⟩
  have lt : j < c := by
    have le := within c stop
    by_contra hn
    have same : j = c := by omega
    exact distinct (by rw [same])
  let accept := fun c =>
    let ans := h (reqWotsDigest l.val lf c tree canonical)
    wotsAcceptC l (loNode ans).1 (loNode ans).2 target
  have halt : findCtrAux accept (htGm l + 1) 0 = some c := stop
  obtain ⟨_, _, passed, failed⟩ := findCtrAux_some accept _ _ _ halt
  have earlier := failed j (Nat.zero_le _) lt
  have same : accept j = accept c := congrArg (fun n : Node => wotsAcceptC l n.1 n.2 target) collision
  rw [same, passed] at earlier
  cases earlier

theorem bgsAudit_of_history_member (h : Hash) (sk : Node)
    (history : List HMsgDecoded) (d : HMsgDecoded) (sig : Sig) (member : d ∈ history) :
    BgsExposureAudit h sk history d sig := by
  have owner (ri : Fin 8) : SameOwner d d ri := ⟨rfl, rfl⟩
  exact ⟨fun ri _ _ _ => ⟨d, member, owner _, rfl, le_rfl⟩,
    fun ri _ _ _ _ => ⟨d, member, owner _, Or.inl ⟨rfl, le_rfl⟩⟩,
    fun _ _ _ => ⟨d, member, owner 7, rfl, le_rfl⟩,
    fun _ _ _ _ => ⟨d, member, owner 7, Or.inl ⟨rfl, le_rfl⟩⟩⟩

end ShrincsGolfCandidate.R2a.SecFinish
