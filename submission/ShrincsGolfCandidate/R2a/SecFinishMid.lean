import ShrincsGolfCandidate.R2a.SaltPrefix
import ShrincsGolfCandidate.R2a.SecFinishBase
import ShrincsGolfCandidate.R2a.SecCarrySites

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

variable [WireCodec]

open SecBlindGame (BindingReady wideOutput outputForm)

/-- Every input of a narrow-output frame has the same exposure status. -/
def PairedExposed (seen : BlindCore.Record Address) : Prop :=
  ∀ q f, decode q = some f → wideOutput q = false →
    ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, seen a.1 = none ↔ seen b.1 = none

theorem pairedExposed_empty : PairedExposed (fun _ => none) := by
  intro q f decoded narrow a ha b hb
  rfl

theorem wotsArity (l : Fin 4) : 1 < htL l := by
  fin_cases l <;> decide

open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem bgsRootInputs_distinct (ow : Nat) (tree : BitVec 64) :
    edgeAt 0 ow 0 0 (bgsCAt 0 0) tree ≠ edgeAt 0 ow 0 1 (bgsCAt 0 0) tree := by
  intro equal
  have header := congrArg BitVec.toNat (address_injective equal).1
  norm_num [edgeAt, bgsCAt, bgsC6, w0BgsEdge, BitVec.toNat_ofNat] at header
  omega

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.arity Layout.parent slot word
  from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem narrowInputs_distinct {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : wideOutput q = false) :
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
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · have kind : kindOf q = 4 := by assumption
      have root : slot q 8 4 = 0 ∧ slot q 18 3 = 0 ∧ slot q 21 6 = 0 := by
        simpa [wideOutput, kind, slot] using narrow
      obtain ⟨roundZero, depthZero, parentZero⟩ := root
      cases layout
      apply pair 0 1
      simpa [roundZero, depthZero, parentZero] using
        bgsRootInputs_distinct (slot q 12 6) (word q 1)
    · cases layout
  · split at layout
    · cases layout
      exact pair 0 1 (SecBlindGame.top_children_distinct _ _ _)
    · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · rename_i bound
      let l : Fin 4 := ⟨slot q 8 4, bound⟩
      have size : 1 < htL l := wotsArity l
      split at layout
      all_goals
        cases layout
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
  cases wide : wideOutput q
  · obtain ⟨a, ha, b, hb, distinct⟩ := narrowInputs_distinct decoded wide
    exact BindingReady.of_symmetric wide ha hb distinct
      (fun p hp => ⟨paired q f decoded wide p hp a ha, paired q f decoded wide p hp b hb⟩)
  · exact SecBlindGame.decodeFrame_wide_ready seen (decode_iff.mp decoded).1 wide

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
  from ShrincsGolfCandidate.R2a.SecBlindGame in
open private field_at from ShrincsGolfCandidate.R2a.SecFinishBase in
theorem root_not_narrow_input {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : wideOutput q = false)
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
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [wideOutput, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [wideOutput, kind] at narrow
  · split at layout
    · have kind : kindOf q = 4 := by assumption
      have root : slot q 8 4 = 0 ∧ slot q 18 3 = 0 ∧ slot q 21 6 = 0 := by
        simpa [wideOutput, kind, slot] using narrow
      obtain ⟨roundZero, depthZero, parentZero⟩ := root
      cases layout
      have positive : bgsCAt 0 0 ≠ 0 := by decide
      intro eq
      have same := (congrArg (fun d => headerField d 2 6) eq).trans kindRoot
      simp [edgeAt, roundZero, depthZero, positive, field_at, w0BgsEdge, BitVec.toNat_ofNat] at same
      omega
    · cases layout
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
    simp [wideOutput, kind] at narrow
  · split at layout
    · split at layout
      all_goals
        cases layout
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
    ∀ r frame, decode r = some frame → wideOutput r = false →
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

open private outputTarget from ShrincsGolfCandidate.R2a.SecBlindGame in
/-- R2a: agreement in the consumed form is exactly a hit of the planted label. -/
theorem outputHit_same_width (g : BlindCore.Table Address) (q : Query) (d : Address)
    (x canon : BitVec 256) (planted : canon = g d) :
    Extraction.Agree q x canon ↔ SecBlindGame.OutputHit g q d x := by
  subst planted
  unfold Extraction.Agree SecBlindGame.OutputHit
  simp only [outputTarget, BlindCore.resolveTarget, BlindCore.Label.Hit]
  cases outputForm q <;>
    simp [BlindCore.Form.label, BlindCore.Label.Matches, eq_comm]

theorem clearAtWidth_request {g : BlindCore.Table Address} {hi : SecBlindGame.HighTable Address}
    {residual : Hash} {q canon : Query} {f fc : Frame Address}
    {s : SecBlindGame.State Address} {bad : Bool}
    (valid : SecBlindGame.Coherent decode g residual s)
    (decoded : decode q = some f) (canonical : decode canon = some fc) (same : f.site = fc.site)
    (matchCanon : fc.Matches g)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (SecBlindGame.request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    ClearAtWidth (SecBlindGame.reference decode g hi residual) [(q, canon)] := by
  classical
  intro p hp eq
  rw [List.mem_singleton] at hp
  subst p
  have label : SecBlindGame.reference decode g hi residual canon = g f.site := by
    simp only [SecBlindGame.reference, canonical, if_pos matchCanon, same]
  have hit := (outputHit_same_width g q f.site _ _ label).mp eq
  exact (SecBlindGame.request_no_collision decode g hi residual q canon s bad valid f decoded
    (fun matchQuery => SecBlindGame.decodeFrame_unique g q canon f fc
      (decode_iff.mp decoded).1 (decode_iff.mp canonical).1 same matchQuery matchCanon)
    out run clear hit).1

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

theorem bgsOwnerCanonical (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E)
    (ri ow : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64)
    (d idx : Nat) (hd : d ≤ bgsDepth ri) (hi : idx < 2 ^ d) :
    let h := seededReference E all sk seeds rows base
    bgsOwnerNodeF h (skSeedOf sk) tree ri ow
      (bgsNextRootsF h (skSeedOf sk) tree ri) d idx =
      loNode129 (labels (lowHalf seeds) rows (ownerAt ri ow d idx tree)) := by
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
    simpa only [honestRound6, bgsSignRound6F, bgsGuardSite6, ow, lf, e, h, g, last] using enc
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
    simpa only [honestRound6, bgsSignRound6F, bgsEdgeSite6,
      ow, lf, depth, i, e, h, g, show 5 - (5 - k.val) = k.val by omega] using enc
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
    simpa only [honestRound5, bgsSignRound5F, bgsGuardSite5, ow, lf, e, h, g, last] using enc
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
    simpa only [honestRound5, bgsSignRound5F, bgsEdgeSite5,
      ow, lf, depth, i, e, h, g, show 4 - (4 - k.val) = k.val by omega] using enc
  exact congrArg₂ BgsRound5Sig.mk guard (funext edges)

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
  simpa only [bgsSignUPathF, nodeAt, bgsTopSite] using enc

theorem wotsSign_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4)
    (ans : BitVec 256) (c : Fin (htL l)) :
    let h := seededReference E all sk seeds rows base
    let lf := htLeafIdx d.treeIdx.val l
    let ta := htTreeAddr d.treeIdx.val l
    let digit := receiptDigit l ans c
    chainNode h (skSeedOf sk) l lf ta c digit =
      loNode129 (labels (lowHalf seeds) rows (wotsSignSite d l ans c)) := by
  intro h lf ta digit
  have hl : lf < 4096 := (htLeafIdx_lt_htN d.treeIdx l).trans_le (by fin_cases l <;> decide)
  have hc : c.val < 256 := c.isLt.trans_le ((htL_le_23 l).trans (by decide))
  have bound : htW l ≤ 256 := by fin_cases l <;> decide
  have step : digit ≤ 256 := (receiptDigit_le l ans c).trans bound
  have enc := wots_planted E all sk seeds rows base l lf c.val ta hl hc digit step
  simpa only [chainNode, wotsSignSite] using enc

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
    simpa only [Option.map_some, Option.getD_some, nodeAt] using enc
  · rfl

theorem xmssRoot_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    xmssRootF (seededReference E all sk seeds rows base) (skSeedOf sk)
      l (htTreeAddr d.treeIdx.val l) = labels (lowHalf seeds) rows (xmssRootSite d l) :=
  xmss_root_planted E all sk seeds rows base l (htTreeAddr d.treeIdx.val l)

open private publicLayout layoutAt from ShrincsGolfCandidate.R2a.SecBlindGame in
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


theorem signLayer_at (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) (child : BitVec 256) :
    let h := seededReference E all sk seeds rows base
    let g := labels (lowHalf seeds) rows
    let r := SecTransfer.extend E ∅ base
    let lf := htLeafIdx d.treeIdx.val l
    let ta := htTreeAddr d.treeIdx.val l
    v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l child = (do
      let ctr ← findWotsCtrF r l lf ta child (tableCarryTarget g d l)
      let ans := r (reqWotsDigest l.val lf ctr ta child)
      pure (layerReceipt g d l ctr ans, g (xmssRootSite d l))) := by
  intro h g r lf ta
  let target := tableCarryTarget g d l
  have oracleView (c : Nat) : h (reqWotsDigest l.val lf c ta child) = r (reqWotsDigest l.val lf c ta child) :=
    kindNine_residual E all sk seeds rows base _ (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
  have auth : xmssAuthF h (skSeedOf sk) l ta lf = tableAuth g d l :=
    xmssAuth_at E all sk seeds rows base d l
  have target_eq : htTargetF h (skSeedOf sk) l ta lf = target :=
    congrArg (fun f : Fin (htH l) → Node => carryTarget l (f (authZero l))) auth
  have ctr : findWotsCtrF h l lf ta child target = findWotsCtrF r l lf ta child target := by
    unfold findWotsCtrF
    simp only [oracleView]
  unfold v3SignHtLayerF
  change (findWotsCtrF h l lf ta child (htTargetF h (skSeedOf sk) l ta lf) >>= _) = _
  rw [target_eq,ctr]
  cases found : findWotsCtrF r l lf ta child target with
  | none => rfl
  | some c =>
    let ans := r (reqWotsDigest l.val lf c ta child)
    have good : receiptValid l ans = true := (Bool.and_eq_true_iff.mp (findCtrAux_some _ _ _ _ found).2.2.1).1
    have wots : (fun i : Fin (htL l) => chainNode h (skSeedOf sk) l lf ta i
          (extractDigitC l (loNode ans).1 (loNode ans).2 i)) =
        fun i => loNode129 (g (wotsSignSite d l ans i)) := by
      funext i
      rw [← receiptDigit_eq good i]
      exact wotsSign_at E all sk seeds rows base d l ans i
    have root : xmssRootF h (skSeedOf sk) l ta = g (xmssRootSite d l) :=
      xmssRoot_at E all sk seeds rows base d l
    change some ((⟨fun i => chainNode h (skSeedOf sk) l lf ta i
      (extractDigitC l (loNode (h (reqWotsDigest l.val lf c ta child))).1
        (loNode (h (reqWotsDigest l.val lf c ta child))).2 i),
      Function.update (xmssAuthF h (skSeedOf sk) l ta lf) (authZero l)
        (carryClear l (xmssAuthF h (skSeedOf sk) l ta lf (authZero l))),
      BitVec.ofNat (htCtrBits l) c⟩ : HtLayerSig l),xmssRootF h (skSeedOf sk) l ta) =
      some (layerReceipt g d l c ans,g (xmssRootSite d l))
    rw [oracleView,auth,root,wots]
    rfl

omit [WireCodec] in
theorem htInput_zero (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 0 = bgsRootF h sk (bgsTree d) := rfl
omit [WireCodec] in
theorem htInput_one (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 1 = htRoot h sk d 0 := rfl
omit [WireCodec] in
theorem htInput_two (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 2 = htRoot h sk d 1 := rfl
omit [WireCodec] in
theorem htInput_three (h : Hash) (sk : Node) (d : HMsgDecoded) :
    htInput h sk d 3 = htRoot h sk d 2 := rfl

theorem htInput_at (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (base : Words E) (d : HMsgDecoded) (l : Fin 4) :
    htInput (seededReference E all sk seeds rows base) (skSeedOf sk) d l =
      labels (lowHalf seeds) rows (htInputSite d l) := by
  fin_cases l
  · refine (htInput_zero _ _ _).trans ?_
    exact bgs_root_planted E all sk seeds rows base (bgsTree d)
  · refine (htInput_one _ _ _).trans ?_
    exact xmssRoot_at E all sk seeds rows base d 0
  · refine (htInput_two _ _ _).trans ?_
    exact xmssRoot_at E all sk seeds rows base d 1
  · refine (htInput_three _ _ _).trans ?_
    exact xmssRoot_at E all sk seeds rows base d 2

def makeReceipt (g : BlindCore.Table Address) (d : HMsgDecoded) (randomizer : Node) (ctr : Nat)
    (s0 : HtLayerSig 0) (s1 : HtLayerSig 1) (s2 : HtLayerSig 2) (s3 : HtLayerSig 3) : Sig :=
  { rand := randomizer
    uPath := fun k => nodeAt g (bgsTopSite d k)
    bgs6 := fun ri => ⟨loNode129 (g (bgsGuardSite6 d ri)),
      fun k => loNode129 (g (bgsEdgeSite6 d ri k))⟩
    bgs7 := ⟨loNode129 (g (bgsGuardSite5 d)),
      fun k => loNode129 (g (bgsEdgeSite5 d k))⟩
    ht := fun l => match l with
      | ⟨0, _⟩ => s0
      | ⟨1, _⟩ => s1
      | ⟨2, _⟩ => s2
      | ⟨3, _⟩ => s3
    ctrFts := BitVec.ofNat 24 ctr }

def signatureReceipt (g : BlindCore.Table Address) (residual : Hash)
    (d : HMsgDecoded) (randomizer : Node) (ctr : Nat) : Option Sig :=
  (signLayerReceipt g residual d 0).bind fun s0 =>
    (signLayerReceipt g residual d 1).bind fun s1 =>
      (signLayerReceipt g residual d 2).bind fun s2 =>
        (signLayerReceipt g residual d 3).bind fun s3 =>
          some (makeReceipt g d randomizer ctr s0 s1 s2 s3)

theorem compareLayers {α : Type}
    (f : (l : Fin 4) → BitVec 256 → Option (HtLayerSig l × BitVec 256))
    (start r0 r1 r2 r3 : BitVec 256)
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
  let c := fun l => g (htInputSite d l)
  let r := fun l => g (xmssRootSite d l)
  let o := fun l => signLayerReceipt g residual d l
  have step (l : Fin 4) : f l (c l) = (o l).map (fun s => (s, r l)) := by
    change v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l (c l) = _
    rw [signLayer_at E all sk seeds rows base d l (c l)]
    unfold o signLayerReceipt Option.map
    cases findWotsCtrF residual l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l) (c l) (tableCarryTarget g d l) <;> rfl
  have init : bgsRootF h (skSeedOf sk) (bgsTree d) = c 0 :=
    (htInput_zero _ _ _).symm.trans (htInput_at E all sk seeds rows base d 0)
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
      ctrFts := BitVec.ofNat 24 ctr }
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

def wotsFees (fts : Nat) (stop : Fin 4 → Option Nat) (cost : Fin 4 → Nat) : Nat :=
  fts + 759551 + cost 0 +
  match stop 0 with
  | none => 0
  | some _ =>
    666623 + cost 1 +
    match stop 1 with
    | none => 0
    | some _ =>
      970751 + cost 2 +
      match stop 2 with
      | none => 0
      | some _ =>
        666623 + cost 3 +
        match stop 3 with
        | none => 0
        | some _ => 392447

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

theorem installLabels_paired (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) (paired : PairedExposed seen)
    (together : ∀ q f, decode q = some f → wideOutput q = false →
      ∀ a ∈ f.inputs, ∀ b ∈ f.inputs, a.1 ∈ sites ↔ b.1 ∈ sites) :
    PairedExposed (installLabels g sites seen) := by
  intro q f decoded narrow a ha b hb
  by_cases opened : a.1 ∈ sites
  · simp only [installLabels, if_pos opened, if_pos ((together q f decoded narrow a ha b hb).mp opened),
      reduceCtorEq]
  · have other := fun hm => opened ((together q f decoded narrow a ha b hb).mpr hm)
    simpa only [installLabels, if_neg opened, if_neg other] using paired q f decoded narrow a ha b hb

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
    congr 1
    · rw [read _ (round ri (List.mem_cons_self ..))]
    · funext k
      rw [read _ (round ri (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))]
  · congr 1
    · rw [read _ guard]
    · funext k
      rw [read _ (edge k)]

theorem openLayer_fixed (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l s)).run (s.seen, bad)) =
      pure ((signLayerReceipt g r d l, grindCalls (htGm l + 1) (wotsStop g r d l), next),
        next.seen, bad) :=
  openLayer_fixed_for g r d l s bad valid (fun c => decode_kind_nine (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..))

def openSign (r : Row) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (Option (Short) × Nat × SecBlindGame.State Address) := do
  match SecAdvance.stop r with
  | none => pure (none, 1 + (BGS_GM + 1), s)
  | some ctr =>
    let d := decodeHMsg (r.2 (Fin.ofNat _ ctr))
    let charge := 1 + (ctr + 1) + 759551
    let (first, count, s') ← openLayer d 0 s
    let charge := charge + count
    let some l0 := first | pure (none, charge, s')
    let (second, count, s') ← openLayer d 1 s'
    let charge := charge + 666623 + count
    let some l1 := second | pure (none, charge, s')
    let (third, count, s') ← openLayer d 2 s'
    let charge := charge + 970751 + count
    let some l2 := third | pure (none, charge, s')
    let (fourth, count, s') ← openLayer d 3 s'
    let charge := charge + 666623 + count
    let some l3 := fourth | pure (none, charge, s')
    let seen ← exposeSites (bgsOpens d) s'.seen
    let sig := makeReceipt (recordTable seen) d (saltNode r.1) ctr l0 l1 l2 l3
    pure (some (encodeSig sig), charge + 392447, {s' with seen := seen})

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

open private AdvanceMark from ShrincsGolfCandidate.R2a.SecAdvance in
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

theorem tapeObserve_budgeted_coverage (cov : SecCoverage.CoverageBound) {α : Type} (n Q : Nat)
    (lifetime : n ≤ LIFETIME)
    (program : List Row → OracleComp SecAdvance.TapeSpec α)
    (bounded : ∀ t z, z ∈ support (tapeObserve (signingHistory t) (program t)
      (SecAdvance.initial, t)) → z.coverage.calls.length ≤ Q) :
    Pr[fun z => z.coverage.hit = true | SecAdvance.sample n >>= fun t =>
      tapeObserve (signingHistory t) (program t) (SecAdvance.initial, t)] ≤
      (Q : ENNReal) * R2aRates.rLo := by
  have law (t : List Row) :
      Pr[fun z => z.coverage.hit = true |
        tapeObserve (signingHistory t) (program t) (SecAdvance.initial, t)] =
      Pr[fun z => z.hit = true | SecCoverage.observe (signingHistory t) (program t)
        (SecAdvance.initial, t)] := by
    rw [← tapeObserve_coverage, probEvent_map]
    rfl
  simp only [probEvent_bind_eq_expectedValue, law]
  simpa only [probEvent_bind_eq_expectedValue] using adaptiveTapeCoverage cov n Q lifetime program
    (fun t z run => by
      rw [← tapeObserve_coverage, support_map] at run
      obtain ⟨out, ran, rfl⟩ := run
      exact bounded t out ran)

open private AdvanceMark from ShrincsGolfCandidate.R2a.SecAdvance in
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

open private AdvanceMark from ShrincsGolfCandidate.R2a.SecAdvance in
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

open private AdvanceMark advanceObserved_query probes from ShrincsGolfCandidate.R2a.SecAdvance in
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

open private same_mean expectedValue_map from ShrincsGolfCandidate.R2a.BlindCore in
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
  Extraction.Clear.append clear

alias bgs_extract_atWidth := Extraction.bgs_extract
alias accepted_fields_atWidth := Extraction.accepted_fields
alias signing_of_extracted_fields_atWidth := Extraction.signing_of_extracted_fields

theorem fresh_hmsg_unprogrammed_atWidth (h : Hash) (sk : SecretKey) (msg : Message) (wire : Short)
    (s : Sig) (rep : encodeSig s = wire)
    (log : SigningLog Images.submission.sizes)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (cleared : CarryCleared s)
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
    change ctr % 2 ^ 25 = s.ctrFts.toNat % 2 ^ 25 at counters
    have small : s.ctrFts.toNat < 2 ^ 25 := s.ctrFts.isLt.trans (by decide)
    rw [Nat.mod_eq_of_lt (within.1.trans (by decide)), Nat.mod_eq_of_lt small] at counters
    exact counters
  have hp : PrefixContains h s.rand msg s.ctrFts.toNat := by
    rw [← hc, ← hm, ← hr]
    exact within
  have cr := accepted_prefix_counter h s.rand msg s.ctrFts.toNat hp
    (verification_path h sk msg s accept).1
  have rand : s.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := by
    rw [← hm]
    exact hr.symm
  have hs := signing_of_extracted_fields_atWidth h sk msg s accept cleared audit rand cr
  have entry := logged e he
  rw [hm, hs] at entry
  have hw : e.2 = some (encodeSig s) := entry
  exact fresh ⟨e, he, hm, hw.trans (congrArg some rep)⟩

theorem terminal_clear_atWidth (base : Hash) (sk : SecretKey) (msg : Message)
    (wire : Short) (s : Sig) (rep : encodeSig s = wire) (log : GameLog) (state : SecAdvance.State) (history : List HMsgDecoded)
    (coherent : SecAdvance.Coherent state) (certified : CertifiedDigestCache history state)
    (accept : v3VerifyStructF (signedHash base sk state) msg
      (v3KeygenF (signedHash base sk state) sk) s = true)
    (cleared : CarryCleared s)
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
  apply fresh_hmsg_unprogrammed_atWidth h sk msg wire s rep log accept cleared audit fresh logged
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
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * R2aRates.rLo) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment Images.submission Security.entries a (addedQueries a residual)] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [idealExperiment_planted]
  exact transfer.trans (Security.trace_risk_bound_precise p qs Q enough small bounded
    key advance coverage binding hk ha hb hc)

end ShrincsGolfCandidate.R2a.SecFinish
