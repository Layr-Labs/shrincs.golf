import ShrincsGolfCandidate.V3.SecFinishInv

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

def BgsSiteBound (a : Address) : Prop :=
  let ri := headerField a 8 4
  let depth := headerField a 18 3
  let kind := headerField a 2 6
  headerField a 0 2 = 0 →
  (kind = 1 → headerField a 24 4 < bgsCAt ri (bgsDepth ri)) ∧
  (kind = 3 → depth < bgsDepth ri ∧ headerField a 21 7 < 2 ^ (depth + 1) ∧
    headerField a 28 4 < bgsCAt ri depth) ∧
  (kind = 4 → headerField a 21 6 < 2 ^ depth)

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem guardSiteBound (ri ow lf st : Nat) (tree : BitVec 64)
    (round : ri < 16) (step : st < 16) :
    BgsSiteBound (address (w0BgsGuard ri ow lf st) tree) ↔
      st < bgsCAt ri (bgsDepth ri) := by
  have kind : headerField (address (w0BgsGuard ri ow lf st) tree) 2 6 = 1 := by
    simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat]
    omega
  have r : headerField (address (w0BgsGuard ri ow lf st) tree) 8 4 = ri := by
    simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat]
    omega
  have s : headerField (address (w0BgsGuard ri ow lf st) tree) 24 4 = st := by
    simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat]
    omega
  have tag : headerField (address (w0BgsGuard ri ow lf st) tree) 0 2 = 0 := by
    simp only [field_at, w0BgsGuard, BitVec.toNat_ofNat]
    omega
  simp [BgsSiteBound, tag, kind, r, s]

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem edgeSiteBound (ri ow dep idx st : Nat) (tree : BitVec 64)
    (round : ri < 16) (depth : dep < 8) (index : idx < 128) (step : st < 16) :
    BgsSiteBound (address (w0BgsEdge ri ow dep idx st) tree) ↔
      dep < bgsDepth ri ∧ idx < 2 ^ (dep + 1) ∧ st < bgsCAt ri dep := by
  let a := address (w0BgsEdge ri ow dep idx st) tree
  have header : headerField a 0 2 = 0 ∧ headerField a 2 6 = 3 ∧ headerField a 8 4 = ri ∧
      headerField a 18 3 = dep ∧ headerField a 21 7 = idx ∧ headerField a 28 4 = st := by
    dsimp only [a]
    simp only [field_at, w0BgsEdge, BitVec.toNat_ofNat]
    omega
  obtain ⟨tag, kind, r, d, i, s⟩ := header
  change BgsSiteBound a ↔ _
  simp [BgsSiteBound, tag, kind, r, d, i, s]

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem mergeSiteBound (ri ow dep p : Nat) (tree : BitVec 64)
    (depth : dep < 8) (index : p < 64) :
    BgsSiteBound (address (w0BgsMerge ri ow dep p) tree) ↔ p < 2 ^ dep := by
  let a := address (w0BgsMerge ri ow dep p) tree
  have header : headerField a 0 2 = 0 ∧ headerField a 2 6 = 4 ∧
      headerField a 18 3 = dep ∧ headerField a 21 6 = p := by
    dsimp only [a]
    simp only [field_at, w0BgsMerge, BitVec.toNat_ofNat]
    omega
  obtain ⟨tag, kind, d, i⟩ := header
  change BgsSiteBound a ↔ _
  simp [BgsSiteBound, tag, kind, d, i]

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem topSiteBound (level idx : Nat) (tree : BitVec 64) :
    BgsSiteBound (topAt level idx tree) := by
  unfold topAt
  split
  · rw [ownerAt, if_neg (by decide : 0 ≠ bgsDepth 0)]
    exact (mergeSiteBound 0 idx 0 0 tree (by decide) (by decide)).mpr (by decide)
  · have kind : headerField (address (w0BgsTopMerge level idx) tree) 2 6 = 5 := by
      simp only [field_at, w0BgsTopMerge, BitVec.toNat_ofNat]
      omega
    simp [BgsSiteBound, kind]

theorem bgsBound_other (a : Address)
    (other : headerField a 0 2 = 0 → headerField a 2 6 ∉ ({1, 3, 4} : Set Nat)) :
    BgsSiteBound a := by
  intro tag
  have kind := other tag
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at kind
  simp [kind.1, kind.2.1, kind.2.2]

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent Layout.serialize
  slot word from ShrincsGolfCandidate.V3.SecBlindGame in
theorem bgsBound_parent {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (valid : BgsSiteBound f.site)
    {a : Address × BlindCore.Label} (mem : a ∈ f.inputs) : BgsSiteBound a.1 := by
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  have slots (start width : Nat) : slot q start width < 2 ^ width :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  let ri := slot q 8 4
  let ow := slot q 12 6
  let lf := slot q 18 6
  let dep := slot q 18 3
  let idx := slot q 21 7
  let parent := slot q 21 6
  let tree := word q 1
  have riSmall : ri < 16 := slots 8 4
  have dSmall : dep < 8 := slots 18 3
  have iSmall : idx < 128 := slots 21 7
  have pSmall : parent < 64 := slots 21 6
  have guardBound (step : Nat) (small : step ≤ bgsCAt ri (bgsDepth ri)) :
      BgsSiteBound (guardAt ri ow lf step tree) := by
    unfold guardAt
    split
    · have kind : headerField (address (w0PrfBgs ri ow lf) tree) 2 6 = 0 := by
        simp only [field_at, w0PrfBgs, BitVec.toNat_ofNat]
        omega
      simp [BgsSiteBound, kind]
    · have cap := (smallBgsCapacity ri (bgsDepth ri) le_rfl).2
      exact (guardSiteBound ri ow lf (step - 1) tree riSmall (by omega)).2 (by omega)
  have ownerBound (round owner depth pos : Nat) (small : depth ≤ bgsDepth round)
      (index : pos < 2 ^ depth) : BgsSiteBound (ownerAt round owner depth pos tree) := by
    unfold ownerAt
    split
    · have kind : headerField (address (w0BgsLeaf round owner pos) tree) 2 6 = 2 := by
        simp only [field_at, w0BgsLeaf, BitVec.toNat_ofNat]
        omega
      simp [BgsSiteBound, kind]
    · have depthBound := (bgs_depth_bounds round).2
      have powBound : 2 ^ depth ≤ 2 ^ 6 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (mergeSiteBound round owner depth pos tree (by omega) (by omega)).2 index
  have edgeBound (pos step : Nat) (depth : dep < bgsDepth ri)
      (index : pos < 2 ^ (dep + 1)) (small : step ≤ bgsCAt ri dep) :
      BgsSiteBound (edgeAt ri ow dep pos step tree) := by
    unfold edgeAt
    split
    · exact ownerBound ri ow (dep + 1) pos (by omega) index
    · have cap := (smallBgsCapacity ri dep depth.le).2
      have bd := (bgs_depth_bounds ri).2
      have powBound : 2 ^ (dep + 1) ≤ 2 ^ 6 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (edgeSiteBound ri ow dep pos (step - 1) tree riSmall dSmall
        (by omega) (by omega)).2 ⟨depth, index, by omega⟩
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  all_goals try split at layout
  all_goals try cases layout
  all_goals dsimp only [Layout.frame, Layout.serialize] at serialized valid ⊢
  all_goals have header := congrArg word0Of serialized
  · change BgsSiteBound (guardAt ri ow lf (slot q 24 4) tree)
    simp only [reqBgsGuard, word0Of_qBlock1] at header
    rw [header] at valid
    exact guardBound _ ((guardSiteBound ri ow lf _ tree riSmall (slots 24 4)).1 valid).le
  · change BgsSiteBound (guardAt ri ow lf (slot q 24 4) tree)
    simp only [reqBgsGuard, word0Of_qBlock1] at header
    rw [header] at valid
    exact guardBound _ ((guardSiteBound ri ow lf _ tree riSmall (slots 24 4)).1 valid).le
  · split
    · exact guardBound _ le_rfl
    · exact ownerBound (ri + 1) lf 0 0 (Nat.zero_le _) (by decide)
  · exact guardBound _ le_rfl
  · change BgsSiteBound (edgeAt ri ow dep idx (slot q 28 4) tree)
    simp only [reqBgsEdge, word0Of_qBlock1] at header
    rw [header] at valid
    obtain ⟨depth, pos, step⟩ :=
      (edgeSiteBound ri ow dep idx _ tree riSmall dSmall iSmall (slots 28 4)).1 valid
    exact edgeBound idx _ depth pos step.le
  · change BgsSiteBound (edgeAt ri ow dep idx (slot q 28 4) tree)
    simp only [reqBgsEdge, word0Of_qBlock1] at header
    rw [header] at valid
    obtain ⟨depth, pos, step⟩ :=
      (edgeSiteBound ri ow dep idx _ tree riSmall dSmall iSmall (slots 28 4)).1 valid
    exact edgeBound idx _ depth pos step.le
  · have depth : dep < bgsDepth ri := by assumption
    simp only [reqBgsMerge, word0Of_qBlock1] at header
    rw [header] at valid
    have pos := (mergeSiteBound ri ow dep parent tree dSmall pSmall).1 valid
    have hi : i.val < 2 := i.isLt
    refine edgeBound (2 * parent + i.val) _ depth ?_ le_rfl
    rw [pow_succ]
    omega
  · exact topSiteBound _ _ _
  all_goals
    apply bgsBound_other
    (try (rcases SecBlindGame.xmssAt_shape _ _ _ _ with hx | ⟨kx, _, _, hx⟩ <;> rw [hx])) <;>
    (try simp only [chainAt]) <;>
    (try split) <;> (try split) <;> intro tag <;>
      simp only [field_at, w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
        BitVec.toNat_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff] at tag ⊢ <;> omega

open private field_at from ShrincsGolfCandidate.V3.SecFinishBase in
theorem needed_bgsBound {a : Address} (needed : NeededSite a) : BgsSiteBound a := by
  induction needed with
  | first decoded head _ ih => exact bgsBound_parent decoded ih (head_mem head)
  | @narrow q f p frame narrow mem =>
    cases narrowInputs_cases frame narrow with
    | top lvl pos tree _ _ sites =>
      obtain ⟨i, eq⟩ := sites p mem
      rw [eq]
      exact topSiteBound _ _ _
    | wots _ _ _ sites | xmss _ _ _ _ _ sites =>
      obtain ⟨i, eq⟩ := sites p mem
      rw [eq]
      apply bgsBound_other
      (try (rcases SecBlindGame.xmssAt_shape _ _ _ _ with hx | ⟨kx, _, _, hx⟩ <;> rw [hx])) <;>
      (try simp only [chainAt]) <;>
      (try split) <;> (try split) <;> intro tag <;>
        simp only [field_at, w0PrfWots, w0WotsStep, w0WotsCompress, w0XmssNode,
          BitVec.toNat_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff] at tag ⊢ <;> omega

structure OpenBgsPath (d : HMsgDecoded) where
  round : Fin 8
  owner : Fin 64
  leaf : Nat
  leafBound : leaf < 2 ^ bgsDepth round.val
  steps : Nat → Nat
  opened : bgsOwnerOpens (bgsTree d) round.val owner.val leaf (bgsDepth round.val) steps ⊆ bgsOpens d

def OpenBgsPath.depth {d : HMsgDecoded} (path : OpenBgsPath d) : Nat :=
  bgsDepth path.round.val

def OpenBgsPath.edgeDepth {d : HMsgDecoded} (path : OpenBgsPath d) (k : Nat) : Nat :=
  path.depth - k - 1

def OpenBgsPath.onEdge {d : HMsgDecoded} (path : OpenBgsPath d) (k idx step : Nat) : Prop :=
  idx = path.leaf / 2 ^ k ∨
    (idx = (path.leaf / 2 ^ k) ^^^ 1 ∧
      bgsCAt path.round.val (path.edgeDepth k) - path.steps (path.edgeDepth k) ≤ step)

theorem OpenBgsPath.openEdge {d : HMsgDecoded} (path : OpenBgsPath d)
    {k idx step : Nat} (level : k < path.depth) (upper : step ≤ bgsCAt path.round.val (path.edgeDepth k))
    (edge : path.onEdge k idx step) :
    edgeAt path.round.val path.owner.val (path.edgeDepth k) idx step (bgsTree d) ∈ bgsOpens d := by
  apply path.opened
  rcases edge with rfl | ⟨rfl, lower⟩
  · exact bgsOwnerOpens_edge _ _ _ _ _ _ _ level _ upper
  · exact bgsOwnerOpens_sibling _ _ _ _ _ _ _ level _ lower upper

theorem OpenBgsPath.openGuard {d : HMsgDecoded} (path : OpenBgsPath d) {step : Nat}
    (lower : bgsCAt path.round.val path.depth - path.steps path.depth ≤ step)
    (upper : step ≤ bgsCAt path.round.val path.depth) :
    guardAt path.round.val path.owner.val path.leaf step (bgsTree d) ∈ bgsOpens d :=
  path.opened (bgsOwnerOpens_guard _ _ _ _ _ _ _ lower upper)

theorem OpenBgsPath.edgeIndex {d : HMsgDecoded} (path : OpenBgsPath d)
    {k idx step : Nat} (level : k < path.depth) (edge : path.onEdge k idx step) : idx < 64 := by
  rcases edge with rfl | ⟨rfl, _⟩
  · exact (Nat.div_le_self _ _).trans_lt
      (path.leafBound.trans_le (Nat.pow_le_pow_right (by decide) (bgs_depth_bounds _).2))
  · exact (sibling_lt_pow path.leafBound level).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (bgs_depth_bounds _).2))

inductive BgsOpensExact (d : HMsgDecoded) : Address → Prop
  | top (k : Fin 4) (p : Nat) (bounded : p < 2 ^ (4 - k.val))
      (pair : p / 2 = d.uIdx.val / 2 ^ k.val / 2) :
      BgsOpensExact d (topAt (3 - k.val + 1) p (bgsTree d))
  | root : BgsOpensExact d (topAt 0 0 (bgsTree d))
  | owner (path : OpenBgsPath d) :
      BgsOpensExact d (ownerAt path.round.val path.owner.val 0 0 (bgsTree d))
  | guard (path : OpenBgsPath d) (step : Nat)
      (lower : bgsCAt path.round.val path.depth - path.steps path.depth ≤ step)
      (upper : step ≤ bgsCAt path.round.val path.depth) :
      BgsOpensExact d (guardAt path.round.val path.owner.val path.leaf step (bgsTree d))
  | edge (path : OpenBgsPath d) (k idx step : Nat) (level : k < path.depth)
      (upper : step ≤ bgsCAt path.round.val (path.edgeDepth k)) (atEdge : path.onEdge k idx step) :
      BgsOpensExact d (edgeAt path.round.val path.owner.val (path.edgeDepth k) idx step (bgsTree d))

theorem pathOpening_shape {d : HMsgDecoded} (path : OpenBgsPath d) {a : Address}
    (mem : a ∈ bgsOwnerOpens (bgsTree d) path.round.val path.owner.val path.leaf path.depth path.steps) :
    BgsOpensExact d a := by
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
    exact .guard path step (dropBounds h).1 (dropBounds h).2
  · obtain ⟨k, level, opened⟩ := List.mem_flatMap.mp edge
    have level := List.mem_range.mp level
    rcases List.mem_append.mp opened with active | sibling
    · obtain ⟨step, h, rfl⟩ := List.mem_map.mp active
      exact .edge path k _ step level (Nat.lt_succ_iff.mp (List.mem_range.mp h)) (Or.inl rfl)
    · obtain ⟨step, h, rfl⟩ := List.mem_map.mp sibling
      exact .edge path k _ step level (dropBounds h).2 (Or.inr ⟨rfl, (dropBounds h).1⟩)

open private xor_one_div_two from ShrincsGolfCandidate.V3.Extraction in
theorem exactBgsOpens_shape (d : HMsgDecoded) {a : Address} (mem : a ∈ bgsOpens d) :
    BgsOpensExact d a := by
  let round (ri : Fin 7) : OpenBgsPath d :=
    ⟨⟨ri.val, ri.isLt.trans (by decide)⟩, ⟨roundOwner d ri, roundOwner_lt d ri⟩, (d.leaves6 ri).val,
      by simp only [bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)]; exact (d.leaves6 ri).isLt,
      fun j => unrankCw6 (d.cws6 ri) (Fin.ofNat 7 j),
      fun {_} h => bgsOpens_round d ri (by simpa only [bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)] using h)⟩
  let last : OpenBgsPath d :=
    ⟨7, d.leaves6 6, d.leaf7.val, d.leaf7.isLt, fun j => unrankCw5 d.cw7 (Fin.ofNat 6 j),
      fun {_} h => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))⟩
  have sibling (k : Fin 4) : BgsOpensExact d (bgsTopSite d k) :=
    .top k _ (sibling_lt_pow (index := d.uIdx.val) (height := 4) d.uIdx.isLt k.isLt)
      (xor_one_div_two _)
  have stable (k : Fin 4) :
      BgsOpensExact d (topAt (3 - k.val + 1) (d.uIdx.val / 2 ^ k.val) (bgsTree d)) := by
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
        · apply BgsOpensExact.guard (round ri) (11 - unrankCw6 (d.cws6 ri) 6)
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
          have cap : bgsCAt ri.val ((round ri).edgeDepth k.val) = bgsC6 ⟨5 - k.val, by omega⟩ := by
            simp only [dep, bgsCAt, if_neg (Nat.ne_of_lt ri.isLt), dif_pos (by omega : 5 - k.val < 7)]
          have idx : Fin.ofNat 7 ((round ri).edgeDepth k.val) = ⟨5 - k.val, by omega⟩ := by
            apply Fin.ext
            rw [Fin.val_ofNat, dep, Nat.mod_eq_of_lt (by omega : 5 - k.val < 7)]
          unfold bgsEdgeSite6
          generalize h : bgsC6 ⟨5 - k.val, by omega⟩ - unrankCw6 (d.cws6 ri) ⟨5 - k.val, by omega⟩ = step
          have shape := BgsOpensExact.edge (round ri) k.val
            ((((round ri).leaf) / 2 ^ k.val) ^^^ 1) step level
          rw [cap] at shape
          have opened := shape (by rw [← h]; exact Nat.sub_le _ _) (Or.inr ⟨rfl, by
            change bgsCAt ri.val ((round ri).edgeDepth k.val) -
              unrankCw6 (d.cws6 ri) (Fin.ofNat 7 ((round ri).edgeDepth k.val)) ≤ step
            rw [cap, idx, h]⟩)
          rw [dep] at opened
          simpa only [← h] using opened
    · rcases List.mem_cons.mp final with rfl | edges
      · exact .guard last _ le_rfl (Nat.sub_le _ _)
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
        have shape := BgsOpensExact.edge last k.val ((last.leaf / 2 ^ k.val) ^^^ 1) step k.isLt
        change (step ≤ bgsCAt 7 (last.edgeDepth k.val)) → _ at shape
        rw [cap] at shape
        have opened := shape (by rw [← h]; exact Nat.sub_le _ _) (Or.inr ⟨rfl, by
          change bgsCAt 7 (last.edgeDepth k.val) -
            unrankCw5 d.cw7 (Fin.ofNat 6 (last.edgeDepth k.val)) ≤ step
          rw [cap, idx, h]⟩)
        rw [dep] at opened
        simpa only [← h, last, show ((7 : Fin 8) : Nat) = 7 from rfl] using opened
  · rcases List.mem_cons.mp opened with rfl | rest
    · exact .root
    · rcases List.mem_append.mp rest with opening | final
      · rcases List.mem_append.mp opening with top | rounds
        · obtain ⟨k, _, member⟩ := List.mem_flatMap.mp top
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          exact member.elim (fun eq => eq.symm ▸ stable k) (fun eq => eq.symm ▸ sibling k)
        · obtain ⟨ri, _, member⟩ := List.mem_flatMap.mp rounds
          apply pathOpening_shape (round ri)
          simpa only [OpenBgsPath.depth, round, bgsDepth, if_neg (Nat.ne_of_lt ri.isLt)] using member
      · exact pathOpening_shape last final

theorem OpenBgsPath.leafSmall {d : HMsgDecoded} (path : OpenBgsPath d) :
    path.leaf < 64 :=
  path.leafBound.trans_le (Nat.pow_le_pow_right (by decide) (bgs_depth_bounds _).2)

theorem OpenBgsPath.openLeaf {d : HMsgDecoded} (path : OpenBgsPath d) :
    address (w0BgsLeaf path.round.val path.owner.val path.leaf) (bgsTree d) ∈ bgsOpens d := by
  have pos := (bgs_depth_bounds path.round.val).1
  have level : 0 < path.depth := by exact Nat.zero_lt_of_lt pos
  have depth : path.edgeDepth 0 + 1 = path.depth := by
    change path.depth - 0 - 1 + 1 = path.depth
    omega
  have opened := path.openEdge (idx := path.leaf / 2 ^ 0) level (Nat.zero_le _) (Or.inl rfl)
  simpa only [pow_zero, Nat.div_one, edgeAt, if_pos (show (0 : Nat) = 0 from rfl),
    ownerAt, depth, OpenBgsPath.depth, if_true] using opened

open private xor_one_div_two from ShrincsGolfCandidate.V3.Extraction in
theorem OpenBgsPath.openParent {d : HMsgDecoded} (path : OpenBgsPath d)
    {k idx step : Nat} (level : k < path.depth) (edge : path.onEdge k idx step)
    (parentBound : idx / 2 < 2 ^ path.edgeDepth k) :
    address (w0BgsMerge path.round.val path.owner.val (path.edgeDepth k) (idx / 2))
      (bgsTree d) ∈ bgsOpens d := by
  by_cases root : path.edgeDepth k = 0
  · have zero : idx / 2 = 0 := by rw [root, pow_zero] at parentBound; omega
    rw [root, zero, ← show ownerAt path.round.val path.owner.val 0 0 (bgsTree d) =
        address (w0BgsMerge path.round.val path.owner.val 0 0) (bgsTree d) from by
      rw [ownerAt, if_neg (by have := (bgs_depth_bounds path.round.val).1; omega)]]
    exact path.opened (List.mem_cons_self ..)
  · have dep : path.edgeDepth (k + 1) + 1 = path.edgeDepth k := by
      unfold OpenBgsPath.edgeDepth at root ⊢
      omega
    have range : k + 1 < path.depth := by
      unfold OpenBgsPath.edgeDepth at root
      omega
    have p : idx / 2 = path.leaf / 2 ^ (k + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      rcases edge with rfl | ⟨rfl, _⟩
      · rfl
      · exact xor_one_div_two _
    have opened := path.openEdge (idx := idx / 2) range (Nat.zero_le _) (Or.inl p)
    have notLeaf : path.edgeDepth k ≠ bgsDepth path.round.val := by
      change path.depth - k - 1 ≠ path.depth
      omega
    simpa only [edgeAt, if_true, ownerAt, dep, if_neg notLeaf] using opened

set_option linter.unusedSimpArgs false in
open private address_injective from ShrincsGolfCandidate.V3.SecBlindGame in
theorem openedGuard_path (d : HMsgDecoded) {a : Address}
    (shape : BgsOpensExact d a) {ri ow lf step : Nat} {tree : BitVec 64}
    (round : ri < 16) (owner : ow < 64) (leaf : lf < 64) (stepBound : step ≤ 16)
    (same : a = guardAt ri ow lf step tree) :
    ∃ path : OpenBgsPath d, ri = path.round.val ∧ ow = path.owner.val ∧ lf = path.leaf ∧
      tree = bgsTree d ∧ bgsCAt path.round.val path.depth - path.steps path.depth ≤ step := by
  cases shape with
  | guard path step' lower upper =>
    have riSmall := path.round.isLt
    have owSmall := path.owner.isLt
    have lfSmall := path.leafSmall
    have cap := (smallBgsCapacity path.round.val path.depth le_rfl).2
    simp only [guardAt] at same
    split at same <;> split at same <;>
      obtain ⟨header, treeEq⟩ := address_injective same <;>
      have fields := congrArg BitVec.toNat header <;>
      simp only [w0BgsGuard, w0PrfBgs, BitVec.toNat_ofNat] at fields <;>
      first | omega | exact ⟨path, by omega, by omega, by omega, treeEq.symm, by omega⟩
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
theorem openedEdge_path (d : HMsgDecoded) {a : Address}
    (shape : BgsOpensExact d a) {ri ow dep idx step : Nat} {tree : BitVec 64}
    (round : ri < 16) (owner : ow < 64) (depth : dep < bgsDepth ri)
    (index : idx < 64) (stepBound : step ≤ 16)
    (same : a = edgeAt ri ow dep idx step tree) :
    ∃ (path : OpenBgsPath d) (k : Nat), ri = path.round.val ∧ ow = path.owner.val ∧
      dep = path.edgeDepth k ∧ tree = bgsTree d ∧ k < path.depth ∧ path.onEdge k idx step := by
  have depSmall : dep < 6 := depth.trans_le (bgs_depth_bounds ri).2
  cases shape with
  | edge path k pos st level upper edge =>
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
        ∃ (path : OpenBgsPath d) (k : Nat), ri = path.round.val ∧ ow = path.owner.val ∧
          dep = path.edgeDepth k ∧ tree = bgsTree d ∧ k < path.depth ∧ path.onEdge k idx step := by
      exact ⟨path, k, r, o, h, t.symm, level, p.symm ▸ s.symm ▸ edge⟩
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

set_option linter.unusedSimpArgs false in
open private address_injective decodeFrame_some publicLayout layoutAt Layout.frame Layout.parent
  Layout.serialize slot word from ShrincsGolfCandidate.V3.SecBlindGame in
theorem bgsOpens_closed (d : HMsgDecoded) : AnchorClosed (fun a => a ∈ bgsOpens d) := by
  intro q f p frame head needed active
  obtain ⟨lay, layout, serialized, rfl⟩ := decodeFrame_some (decode_iff.mp frame).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (head_mem head)
  have valid := needed_bgsBound needed
  have shape := exactBgsOpens_shape d active
  have coarse := bgsOpens_shape d active
  clear needed active frame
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

theorem observed_exposure (a : V3Adversary) (Q : Nat) (z : ObservedWorld × SecretKey)
    (run : z ∈ support (observedWithKey a Q)) :
    let seen := z.1.1.coverage.value.1.2.circuit.seen
    ExposureInvariant seen ∧ ClosedExposure seen := by
  rw [observedWithKey, mem_support_bind_iff] at run
  obtain ⟨world, draw, paired⟩ := run
  rw [support_map] at paired
  obtain ⟨_, _, rfl⟩ := paired
  simp only [sampleObservedWorld, mem_support_bind_iff, mem_support_pure_iff] at draw
  obtain ⟨g, _, hi, _, out, ran, rfl⟩ := draw
  rw [sampleObservedGame, mem_support_bind_iff] at ran
  obtain ⟨tape, _, ran⟩ := ran
  have inTape := tapeObserve_support_value (signingHistory tape) (tapeBlindGame g hi a Q)
    (SecAdvance.initial, tape) out ran
  have inGame := tapeBlindRun_support g (blindGame hi a Q) (fun _ => none, false) _ inTape
  exact blindGame_exposure hi a Q bgsOpens_closed _ inGame

end ShrincsGolfCandidate.V3.SecFinish
