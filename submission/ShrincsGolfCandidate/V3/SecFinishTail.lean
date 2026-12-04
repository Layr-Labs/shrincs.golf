import ShrincsGolfCandidate.V3.SecFinishMid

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

theorem signLayerReceipt_none (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) :
    signLayerReceipt g r d l = none ↔ wotsStop g r d l = none := by
  unfold signLayerReceipt wotsStop
  cases findWotsCtrF r l (htLeafIdx d.treeIdx.val l) (htTreeAddr d.treeIdx.val l)
    (nodeAt g (htInputSite d l)) <;> simp

theorem openSign_fixed (g : BlindCore.Table Address) (r : Hash)
    (row : Row) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openSign row s)).run (s.seen, bad)) =
        pure (((SecAdvance.stop row).bind (fun c =>
          (signatureReceipt g r (decodeHMsg (row.2 (Fin.ofNat _ c))) (loNode row.1) c).map encodeSig),
          receiptCost (SecAdvance.stop row) g r (fun c => decodeHMsg (row.2 (Fin.ofNat _ c))), next),
          next.seen, bad) := by
  cases stop : SecAdvance.stop row with
  | none => exact ⟨s, valid, by simp only [openSign, stop, receiptCost, grindCalls, Option.bind,
      simulateQ_pure, StateT.run_pure, Option.map_none, Option.getD_none]⟩
  | some ctr =>
    simp only [openSign, stop, receiptCost, Option.bind_some, grindCalls, Option.map_some, Option.getD_some]
    generalize decodeHMsg (row.2 (Fin.ofNat _ ctr)) = d
    have failed (l : Fin 4) (h : signLayerReceipt g r d l = none) :=
      (signLayerReceipt_none g r d l).mp h
    have passed (l : Fin 4) (x : HtLayerSig l) (h : signLayerReceipt g r d l = some x) :
        ∃ c, wotsStop g r d l = some c := by
      cases eq : wotsStop g r d l with
      | none => simp only [(signLayerReceipt_none g r d l).mpr eq, reduceCtorEq] at h
      | some c => exact ⟨c, rfl⟩
    obtain ⟨s0, valid0, step0⟩ := openLayer_fixed g r d 0 s bad valid
    simp only [simulateQ_bind, StateT.run_bind, step0, pure_bind, signatureReceipt]
    cases first : signLayerReceipt g r d 0 with
    | none =>
      refine ⟨s0, valid0, ?_⟩
      simp only [wotsFees, failed 0 first, Option.bind_none, Option.map_none,
        simulateQ_pure, StateT.run_pure]
      simp only [grindCalls, Option.map_none, Option.getD_none, Nat.succ_eq_add_one, Nat.add_assoc]
    | some l0 =>
      obtain ⟨_, found0⟩ := passed 0 l0 first
      obtain ⟨s1, valid1, step1⟩ := openLayer_fixed g r d 1 s0 bad valid0
      simp only [Option.bind_some, simulateQ_bind, StateT.run_bind, step1, pure_bind]
      cases second : signLayerReceipt g r d 1 with
      | none =>
        refine ⟨s1, valid1, ?_⟩
        simp only [wotsFees, found0, failed 1 second, Option.bind_none, Option.map_none,
          Nat.add_zero, simulateQ_pure, StateT.run_pure]
        simp only [grindCalls, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        Nat.succ_eq_add_one, Nat.add_assoc]
      | some l1 =>
        obtain ⟨_, found1⟩ := passed 1 l1 second
        obtain ⟨s2, valid2, step2⟩ := openLayer_fixed g r d 2 s1 bad valid1
        simp only [Option.bind_some, simulateQ_bind, StateT.run_bind, step2, pure_bind]
        cases third : signLayerReceipt g r d 2 with
        | none =>
          refine ⟨s2, valid2, ?_⟩
          simp only [wotsFees, found0, found1, failed 2 third, Option.bind_none, Option.map_none,
            Nat.add_zero, simulateQ_pure, StateT.run_pure]
          simp only [grindCalls, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        Nat.succ_eq_add_one, Nat.add_assoc]
        | some l2 =>
          obtain ⟨_, found2⟩ := passed 2 l2 third
          obtain ⟨s3, valid3, step3⟩ := openLayer_fixed g r d 3 s2 bad valid2
          simp only [Option.bind_some, simulateQ_bind, StateT.run_bind, step3, pure_bind]
          cases fourth : signLayerReceipt g r d 3 with
          | none =>
            refine ⟨s3, valid3, ?_⟩
            simp only [wotsFees, found0, found1, found2, failed 3 fourth, Option.bind_none,
              Option.map_none, simulateQ_pure, StateT.run_pure]
            simp only [grindCalls, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        Nat.succ_eq_add_one, Nat.add_assoc]
          | some l3 =>
            obtain ⟨_, found3⟩ := passed 3 l3 fourth
            refine ⟨{s3 with seen := installLabels g (bgsOpens d) s3.seen},
              installLabels_coherent g r s3 valid3 _, ?_⟩
            simp only [Option.bind_some, Option.map_some, simulateQ_bind, StateT.run_bind,
              exposeSites_fixed, pure_bind, makeReceipt_installed, simulateQ_pure, StateT.run_pure,
              wotsFees, found0, found1, found2, found3]
            simp only [grindCalls, Option.map_some, Option.getD_some, Nat.succ_eq_add_one, Nat.add_assoc]

theorem mixed_sign_cost (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (ordinary digest : Words E)
    (m : Message) :
    let h := digestHash sk (seededReference E all sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest)
    let x := loNode (h (reqPrfMsg (skPrfOf sk) m))
    signCallsF h sk m =
      receiptCost (findFtsCtrF h x m) (labels (lowHalf seeds) rows)
        (SecTransfer.extend E ∅ ordinary) (fun c => decodeHMsg (h (reqHMsg c x m))) := by
  intro h x
  let g := labels (lowHalf seeds) rows
  let r := SecTransfer.extend E ∅ ordinary
  have child (field : HMsgDecoded) (l : Fin 4) :
      htInput h (skSeedOf sk) field l = nodeAt g (htInputSite field l) := by
    change htInput (digestHash sk (seededReference E all sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest)) (skSeedOf sk) field l = _
    rw [← seededReference_mix]
    exact htInput_at E all sk seeds rows _ field l
  have answer (field : HMsgDecoded) (l : Fin 4) (c : Nat) :
      h (wotsWire g field l c) = r (wotsWire g field l c) := by
    have tag : tagOf (wotsWire g field l c) = 0 := tagOf_reqWotsDigest ..
    have kind : kindOf (wotsWire g field l c) = 9 := kindOf_reqWotsDigest ..
    change digestHash sk (seededReference E all sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest) _ = _
    rw [digestHash, if_neg (outsideDigest_of_tag sk _ (by rw [tag]; decide) (by rw [tag]; decide))]
    exact kindNine_residual E all sk seeds rows ordinary _ tag kind
  have count (field : HMsgDecoded) (l : Fin 4) :
      findCtrSteps (fun c =>
        let y := h (wotsWire g field l c)
        wotsAccept l (y.extractLsb' 0 64) (y.extractLsb' 64 64)) (htGm l + 1) 0 =
      grindCalls (htGm l + 1) (wotsStop g r field l) := by
    simp only [answer, findCtrSteps_zero]
    rfl
  have halt (field : HMsgDecoded) (l : Fin 4) :
      findWotsCtrF h l (htLeafIdx field.treeIdx.val l) (htTreeAddr field.treeIdx.val l)
          (nodeAt g (htInputSite field l)) =
        wotsStop g r field l := by
    change findCtrAux (fun c => wotsAccept l ((h (wotsWire g field l c)).extractLsb' 0 64)
      ((h (wotsWire g field l c)).extractLsb' 64 64)) (htGm l + 1) 0 = _
    simp only [answer]
    rfl
  have fts : findCtrSteps (fun c => hmsgAccept (h (reqHMsg c x m))) (BGS_GM + 1) 0 =
      grindCalls (BGS_GM + 1) (findFtsCtrF h x m) := findCtrSteps_zero _ _
  unfold signCallsF receiptCost
  dsimp only
  rw [← show x = loNode (h (reqPrfMsg (skPrfOf sk) m)) from rfl]
  rw [fts]
  cases found : findFtsCtrF h x m with
  | none => rfl
  | some c =>
    dsimp only
    generalize decodeHMsg (h (reqHMsg c x m)) = field
    have input0 : bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 field.treeIdx.val) =
        nodeAt g (htInputSite field ⟨0, by decide⟩) := child field 0
    have input1 : xmssRootF h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr field.treeIdx.val ⟨0, by decide⟩) =
        nodeAt g (htInputSite field ⟨1, by decide⟩) := child field 1
    have input2 : xmssRootF h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr field.treeIdx.val ⟨1, by decide⟩) =
        nodeAt g (htInputSite field ⟨2, by decide⟩) := child field 2
    have input3 : xmssRootF h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr field.treeIdx.val ⟨2, by decide⟩) =
        nodeAt g (htInputSite field ⟨3, by decide⟩) := child field 3
    rw [input0, input1, input2, input3]
    have countAt (l : Fin 4) (n : Nat) (index : l.val = n) :
        findCtrSteps (fun c =>
          let y := h (reqWotsDigest n (htLeafIdx field.treeIdx.val l) c
            (htTreeAddr field.treeIdx.val l) (nodeAt g (htInputSite field l)))
          wotsAccept l (y.extractLsb' 0 64) (y.extractLsb' 64 64)) (htGm l + 1) 0 =
          grindCalls (htGm l + 1) (wotsStop g r field l) := by
      subst n
      exact count field l
    rw [countAt ⟨0, by decide⟩ 0 rfl, countAt ⟨1, by decide⟩ 1 rfl,
      countAt ⟨2, by decide⟩ 2 rfl, countAt ⟨3, by decide⟩ 3 rfl]
    simp only [halt, wotsFees]
    rfl

theorem mixed_openSign (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds rows : Words Address) (ordinary words : Words E)
    (memo : QueryCache HashSpec) (state : SecAdvance.State) (m : Message) (row : Row)
    (agrees : DigestMemo sk memo state)
    (inside : ∀ q, q ∉ E → memo q = none)
    (coherent : SecAdvance.Coherent state) (entry : state.signed m = some row)
    (circuit : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode (labels (lowHalf seeds) rows)
      (SecTransfer.extend E ∅ ordinary) circuit) :
    let g := labels (lowHalf seeds) rows
    let r := SecTransfer.extend E ∅ ordinary
    let h := digestHash sk (seededReference E all sk seeds rows ordinary)
      (SecTransfer.extend E memo words)
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openSign row circuit)).run (circuit.seen, bad)) =
        pure (((v3SignStructF h sk m).map encodeSig, signCallsF h sk m, next), next.seen, bad) := by
  intro g r h
  let base := digestHash sk (seededReference E all sk seeds rows ordinary)
    (SecTransfer.extend E ∅ words)
  let digest : Words E := fun q => SecTransfer.extend E memo words q.val
  have filled : SecTransfer.extend E ∅ digest = SecTransfer.extend E memo words :=
    extend_completion E memo words inside
  have compare : h = signedHash base sk state := agrees.signedHash _ E words
  have prf : h (reqPrfMsg (skPrfOf sk) m) = row.1 := by
    rw [compare, signedHash_prf base sk state m row entry]
  have stop : findFtsCtrF h (loNode row.1) m = SecAdvance.stop row := by
    rw [compare, signedHash_stop base sk state coherent m row entry]
  have answer (c : Nat) (found : SecAdvance.stop row = some c) :
      h (reqHMsg c (loNode row.1) m) = row.2 (Fin.ofNat _ c) := by
    have bound := (findCtrAux_some _ _ _ _ found).2.1
    have small : c < 2 ^ 25 := bound
    let ctr : SecAdvance.Counter := ⟨c, small⟩
    have eq : Fin.ofNat (2 ^ 25) c = ctr := Fin.ext (Nat.mod_eq_of_lt small)
    have active : Active row ctr := by
      intro k hk
      have same := Option.some.inj (found.symm.trans hk)
      simpa only [← same, ctr] using Nat.le_refl c
    rw [compare, eq]
    exact signedHash_row base sk state coherent m row entry ctr active
  have signed :
      v3SignStructF h sk m = (SecAdvance.stop row).bind (fun c =>
        signatureReceipt g r (decodeHMsg (row.2 (Fin.ofNat _ c))) (loNode row.1) c) := by
    have law := signature_at E all sk seeds rows (mixTables sk E ordinary digest) m
    rw [seededReference_mix, filled] at law
    let r' := SecTransfer.extend E ∅ (mixTables sk E ordinary digest)
    let rand := loNode (h (reqPrfMsg (skPrfOf sk) m))
    change v3SignStructF h sk m = (findFtsCtrF h rand m).bind (fun c =>
      signatureReceipt g r' (decodeHMsg (h (reqHMsg c rand m))) rand c) at law
    dsimp only [rand] at law
    rw [prf, stop] at law
    cases found : SecAdvance.stop row with
    | none => simpa only [found, Option.bind_none] using law
    | some c =>
      rw [found, Option.bind_some, answer c found] at law
      rw [Option.bind_some, law]
      dsimp only [r']
      unfold signatureReceipt
      have residual (l : Fin 4) (j : Nat) (d : HMsgDecoded) :
          SecTransfer.extend E ∅ (mixTables sk E ordinary digest) (wotsWire g d l j) =
            r (wotsWire g d l j) := by
        have tag : tagOf (wotsWire g d l j) = 0 := tagOf_reqWotsDigest ..
        have outside := outsideDigest_of_tag sk _ (by rw [tag]; decide) (by rw [tag]; decide)
        by_cases mem : wotsWire g d l j ∈ E
        · simp only [r, SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
            mixTables, if_neg outside]
        · simp only [r, SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
      have layer (d : HMsgDecoded) (l : Fin 4) :
          signLayerReceipt g (SecTransfer.extend E ∅ (mixTables sk E ordinary digest)) d l =
            signLayerReceipt g r d l := by
        unfold signLayerReceipt
        change (findCtrAux (fun j => wotsAccept l
          ((SecTransfer.extend E ∅ (mixTables sk E ordinary digest) (wotsWire g d l j)).extractLsb' 0 64)
          ((SecTransfer.extend E ∅ (mixTables sk E ordinary digest) (wotsWire g d l j)).extractLsb' 64 64))
          (htGm l + 1) 0).bind _ = _
        simp only [residual]
        rfl
      simp only [layer]
  have cost : signCallsF h sk m = receiptCost (SecAdvance.stop row) g r
      (fun c => decodeHMsg (row.2 (Fin.ofNat _ c))) := by
    have law := mixed_sign_cost E all sk seeds rows ordinary digest m
    rw [filled] at law
    let rand := loNode (h (reqPrfMsg (skPrfOf sk) m))
    change signCallsF h sk m = receiptCost (findFtsCtrF h rand m) g r
      (fun c => decodeHMsg (h (reqHMsg c rand m))) at law
    dsimp only [rand] at law
    rw [prf, stop] at law
    cases found : SecAdvance.stop row with
    | none => simpa only [found, receiptCost] using law
    | some c => simpa only [found, receiptCost, answer c found] using law
  obtain ⟨next, validNext, effect⟩ := openSign_fixed g r row circuit bad valid
  refine ⟨next, validNext, ?_⟩
  rw [signed, cost, effect]
  cases SecAdvance.stop row <;> rfl

inductive NarrowInputs : (q : Query) → (f : Frame Address) → Prop
  | bgs (q : Query) (f : Frame Address) (ow : Nat) (tree : BitVec 64)
      (sites : ∀ a ∈ f.inputs, ∃ i : Fin 2, a.1 = edgeAt 0 ow 0 i.val (bgsCAt 0 0) tree) :
      NarrowInputs q f
  | top (q : Query) (f : Frame Address) (lvl p : Nat) (tree : BitVec 64)
      (level : lvl < 4) (index : p < 2 ^ lvl)
      (sites : ∀ a ∈ f.inputs, ∃ i : Fin 2, a.1 = topAt (lvl + 1) (2 * p + i.val) tree) :
      NarrowInputs q f
  | wots (q : Query) (f : Frame Address) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
      (sites : ∀ a ∈ f.inputs, ∃ i : Fin (htL l),
        a.1 = chainAt l.val lf i.val (htW l - 1) tree) :
      NarrowInputs q f
  | xmss (q : Query) (f : Frame Address) (l : Fin 4) (k p : Nat) (tree : BitVec 64)
      (valid : SecBlindGame.ValidXmssMerge l.val k p)
      (sites : ∀ a ∈ f.inputs, ∃ i : Fin 2, a.1 = xmssAt l.val (k - 1) (2 * p + i.val) tree) :
      NarrowInputs q f

open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.arity Layout.parent slot word
  from ShrincsGolfCandidate.V3.SecBlindGame in
theorem narrowInputs_cases {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (narrow : SecBlindGame.wideOutput q = false) :
    NarrowInputs q f := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  have input (a : Address × BlindCore.Label) (mem : a ∈ (Layout.frame lay q).inputs) :
      ∃ i : Fin (Layout.arity lay), a.1 = Layout.parent lay i := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨i, rfl⟩
  unfold publicLayout layoutAt at layout
  split at layout
  · cases layout
  dsimp only at layout
  split at layout
  · have kind : kindOf q = 1 := by assumption
    simp [SecBlindGame.wideOutput, kind] at narrow
  · have kind : kindOf q = 2 := by assumption
    simp [SecBlindGame.wideOutput, kind] at narrow
  · have kind : kindOf q = 3 := by assumption
    simp [SecBlindGame.wideOutput, kind] at narrow
  · split at layout
    · have kind : kindOf q = 4 := by assumption
      have root : slot q 8 4 = 0 ∧ slot q 18 3 = 0 ∧ slot q 21 6 = 0 := by
        simpa [SecBlindGame.wideOutput, kind, slot] using narrow
      obtain ⟨roundZero, depthZero, parentZero⟩ := root
      cases layout
      exact .bgs q _ _ _ (by simpa only [roundZero, depthZero, parentZero, Nat.mul_zero,
        Nat.zero_add] using input)
    · cases layout
  · split at layout
    · rename_i valid
      cases layout
      exact .top q _ _ _ _ valid.1 valid.2 input
    · cases layout
  · have kind : kindOf q = 6 := by assumption
    simp [SecBlindGame.wideOutput, kind] at narrow
  · split at layout
    · rename_i bound
      cases layout
      exact .wots q _ ⟨slot q 8 4, bound⟩ _ _ input
    · cases layout
  · split at layout
    · rename_i valid
      have bound : slot q 8 4 < 4 := by
        unfold SecBlindGame.ValidXmssMerge at valid
        split at valid <;> first | assumption | contradiction
      cases layout
      exact .xmss q _ ⟨slot q 8 4, bound⟩ _ _ _ valid input
    · cases layout
  · cases layout

open private decodeFrame_some Layout.frame word from ShrincsGolfCandidate.V3.SecBlindGame in
theorem decoded_site_rank {q : Query} {f : Frame Address}
    (decoded : decode q = some f) :
    labelRank f.site =
      rankAtKind (fun start width => (word0Of q).toNat / 2 ^ start % 2 ^ width) (kindOf q) := by
  have pub := (decoded_public decoded).1
  obtain ⟨_, _, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  have field (start width : Nat) :
      headerField (address (word0Of q) (word q 1)) start width =
        (word0Of q).toNat / 2 ^ start % 2 ^ width := by
    simp only [headerField, address,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
      BitVec.extractLsb'_eq_self]
  change (if headerField (address (word0Of q) (word q 1)) 0 2 ≠ 0 then 0 else
    rankAtKind (headerField (address (word0Of q) (word q 1)))
      (headerField (address (word0Of q) (word q 1)) 2 6)) = _
  have tag : headerField (address (word0Of q) (word q 1)) 0 2 = tagOf q := by
    rw [field]
    simp only [tagOf, pow_zero, Nat.div_one, show (2 : Nat)^2 = 4 from rfl]
  have kind : headerField (address (word0Of q) (word q 1)) 2 6 = kindOf q := by
    rw [field]
    rfl
  rw [tag, pub, if_neg (not_not_intro rfl), kind]
  exact congrArg (fun f => rankAtKind f (kindOf q)) (funext fun s => funext (field s))

theorem wide_site_below_keygen {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (wide : SecBlindGame.wideOutput q = true) :
    labelRank f.site < labelRank keygenRoot := by
  rw [decoded_site_rank decoded]
  have rootRank : labelRank keygenRoot = 2409 := by decide
  rw [rootRank]
  have kind : kindOf q = 1 ∨ kindOf q = 2 ∨ kindOf q = 3 ∨ kindOf q = 6 ∨ kindOf q = 4 := by
    simp only [SecBlindGame.wideOutput, List.contains_cons, List.contains_nil, Bool.or_eq_true,
      beq_iff_eq, Bool.false_eq_true, or_false, Bool.and_eq_true] at wide
    tauto
  have round : 7 - (word0Of q).toNat / 2 ^ 8 % 2 ^ 4 ≤ 7 := Nat.sub_le _ _
  have step4 (start : Nat) : (word0Of q).toNat / 2 ^ start % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  have step8 : (word0Of q).toNat / 2 ^ 32 % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  have depth5 : 5 - (word0Of q).toNat / 2 ^ 18 % 2 ^ 3 ≤ 5 := Nat.sub_le _ _
  have depth6 : 6 - (word0Of q).toNat / 2 ^ 18 % 2 ^ 3 ≤ 6 := Nat.sub_le _ _
  rcases kind with h | h | h | h | h <;> rw [h] <;> simp only [rankAtKind] <;>
    have a := step4 24 <;> have b := step4 28 <;> omega

theorem keygen_not_input {q : Query} {f : Frame Address}
    (decoded : decode q = some f) (p : Address × BlindCore.Label)
    (mem : p ∈ f.inputs) : p.1 ≠ keygenRoot := by
  cases wide : SecBlindGame.wideOutput q
  · exact root_not_narrow_input decoded wide p mem
  · intro eq
    have precedes := (decode_iff.mp decoded).2.2 p mem
    rw [eq] at precedes
    exact (Nat.not_lt_of_ge precedes.le) (wide_site_below_keygen decoded wide)

set_option linter.unnecessarySeqFocus false in
open private decodeFrame_some publicLayout layoutAt Layout.frame Layout.arity Layout.parent
  from ShrincsGolfCandidate.V3.SecBlindGame in
theorem frame_has_input {q : Query} {f : Frame Address} (decoded : decode q = some f) :
    ∃ p, p ∈ f.inputs := by
  obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
  have positive : 0 < Layout.arity lay := by
    unfold publicLayout layoutAt at layout
    split at layout
    · cases layout
    dsimp only at layout
    split at layout
    · cases layout; exact Nat.zero_lt_succ _
    · split at layout <;> cases layout <;> exact Nat.zero_lt_succ _
    · cases layout; exact Nat.zero_lt_succ _
    · split at layout <;> cases layout <;> exact Nat.zero_lt_succ _
    · split at layout <;> cases layout <;> exact Nat.zero_lt_succ _
    · cases layout; exact Nat.zero_lt_succ _
    · split at layout
      · cases layout; exact Nat.zero_lt_of_lt (wotsArity _)
      · cases layout
    · split at layout <;> cases layout <;> exact Nat.zero_lt_succ _
    · cases layout
  exact ⟨_, List.mem_map.mpr ⟨⟨0, positive⟩, List.mem_finRange _, rfl⟩⟩

theorem closed_keygen (g : BlindCore.Table Address) :
    ClosedExposure (Function.update (fun _ => none) keygenRoot (some (g keygenRoot))) := by
  intro q f decoded visible
  obtain ⟨p, mem⟩ := frame_has_input decoded
  obtain ⟨value, read, _⟩ := visible p mem
  rw [Function.update_of_ne (keygen_not_input decoded p mem)] at read
  cases read

inductive NeededSite : Address → Prop
  | narrow {q : Query} {f : Frame Address} {p : Address × BlindCore.Label}
      (decoded : decode q = some f) (narrow : SecBlindGame.wideOutput q = false)
      (mem : p ∈ f.inputs) : NeededSite p.1
  | first {q : Query} {f : Frame Address} {p : Address × BlindCore.Label}
      (decoded : decode q = some f) (head : f.inputs.head? = some p)
      (needed : NeededSite f.site) : NeededSite p.1

def AnchorClosed (present : Address → Prop) : Prop :=
  ∀ q f p, decode q = some f → f.inputs.head? = some p →
    NeededSite f.site → present p.1 → present f.site

theorem anchorClosed_keygen (g : BlindCore.Table Address) :
    AnchorClosed (fun a => Function.update (fun _ => none) keygenRoot (some (g keygenRoot)) a ≠ none) := by
  intro q f p decoded head _ visible
  have member : p ∈ f.inputs := by
    cases inputs : f.inputs with
    | nil => simp only [inputs, List.head?_nil, reduceCtorEq] at head
    | cons x xs =>
      simp only [inputs, List.head?_cons, Option.some.injEq] at head
      subst p
      exact List.mem_cons_self ..
  change Function.update (fun _ => none) keygenRoot (some (g keygenRoot)) p.1 ≠ none at visible
  exfalso
  apply visible
  rw [Function.update_of_ne (keygen_not_input decoded p member)]

theorem anchorClosed_closed {seen : BlindCore.Record Address}
    (closed : AnchorClosed (fun a => seen a ≠ none)) : ClosedExposure seen := by
  intro q f frame visible r fr decoded narrow p mem same
  have needed : NeededSite f.site := same ▸ NeededSite.narrow decoded narrow mem
  obtain ⟨entry, input⟩ := frame_has_input frame
  cases eq : f.inputs with
  | nil => rw [eq] at input; cases input
  | cons a rest =>
    have member : a ∈ f.inputs := by rw [eq]; exact List.mem_cons_self ..
    obtain ⟨x, read, _⟩ := visible a member
    exact closed q f a frame (by simp only [eq, List.head?_cons]) needed (by change seen a.1 ≠ none; rw [read]; exact Option.some_ne_none _)

theorem anchorClosed_install (g : BlindCore.Table Address)
    (sites : List Address) (seen : BlindCore.Record Address)
    (old : AnchorClosed (fun a => seen a ≠ none))
    (new : AnchorClosed (fun a => a ∈ sites)) :
    AnchorClosed (fun a => installLabels g sites seen a ≠ none) := by
  intro q f p decoded head needed visible
  by_cases opened : p.1 ∈ sites
  · have output := new q f p decoded head needed opened
    simp only [installLabels, if_pos output, ne_eq, reduceCtorEq, not_false_eq_true]
  · by_cases output : f.site ∈ sites
    · simp only [installLabels, if_pos output, ne_eq, reduceCtorEq, not_false_eq_true]
    · simpa only [installLabels, if_neg output] using
        old q f p decoded head needed (by simpa only [installLabels, if_neg opened] using visible)

theorem request_seen_mono (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode hi q s)) (a : Address)
    (visible : s.seen a ≠ none) : out.2.seen a ≠ none := by
  have residual (target : Option Address)
      (step : out ∈ support (SecBlindGame.readResidual q target s)) : out.2.seen a ≠ none := by
    cases target <;> simp only [SecBlindGame.readResidual, mem_support_bind_iff, mem_support_pure_iff] at step <;>
      obtain ⟨_, _, rfl⟩ := step <;> exact visible
  cases cached : s.cache q with
  | some y =>
    simp only [SecBlindGame.request, cached, mem_support_pure_iff] at run
    subst out
    exact visible
  | none =>
    cases frame : decode q with
    | none => exact residual none (by simpa only [SecBlindGame.request, cached, frame] using run)
    | some f =>
      cases ins : SecBlindGame.inspect s.seen f.inputs with
      | known =>
        simp only [SecBlindGame.request, cached, frame, ins, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        by_cases eq : a = f.site
        · simp only [eq, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
        · simpa only [Function.update_of_ne eq] using visible
      | different =>
        exact residual (some f.site) (by simpa only [SecBlindGame.request, cached, frame, ins] using run)
      | guess d x =>
        simp only [SecBlindGame.request, cached, frame, ins, mem_support_bind_iff] at run
        obtain ⟨_, _, ran⟩ := run
        exact residual (some f.site) ran

theorem anchorClosed_request (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) (closed : AnchorClosed (fun a => s.seen a ≠ none))
    (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request decode hi q s)) :
    AnchorClosed (fun a => out.2.seen a ≠ none) := by
  have restriction : SecBlindGame.Within (fun a => NeededSite a → s.seen a ≠ none) out.2 := by
    refine SecBlindGame.request_within_from_seen decode hi q s
      (fun a => NeededSite a → s.seen a ≠ none) (fun _ known _ => known) ?_ out run
    intro f decoded visible needed
    obtain ⟨p, mem⟩ := frame_has_input decoded
    cases eq : f.inputs with
    | nil => rw [eq] at mem; cases mem
    | cons a rest =>
      have member : a ∈ f.inputs := by rw [eq]; exact List.mem_cons_self ..
      obtain ⟨x, read, _⟩ := visible a member
      exact closed q f a decoded (by simp only [eq, List.head?_cons]) needed (by change s.seen a.1 ≠ none; rw [read]; exact Option.some_ne_none _)
  intro r f a decoded head needed visible
  have prior := restriction a.1 visible (NeededSite.first decoded head needed)
  exact request_seen_mono hi q s out run f.site (closed r f a decoded head needed prior)

theorem run_kindNine (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (r : Hash) (q : Query) (s : SecBlindGame.State Address) (bad : Bool)
    (tag : tagOf q = 0) (kind : kindOf q = 9) :
    ((simulateQ (BlindCore.fixedMonitor g r) (SecBlindGame.request decode hi q s)).run
      (s.seen, bad)) =
    pure ((match s.cache q with
      | some y => (y, s)
      | none => (r q, {s with cache := s.cache.cacheQuery q (r q)})), s.seen, bad) := by
  have noFrame := decode_kind_nine tag kind
  cases cached : s.cache q with
  | none =>
    simp only [SecBlindGame.request, cached, noFrame, SecBlindGame.readResidual, SecBlindGame.raw,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    rfl
  | some _ => simp only [SecBlindGame.request, cached, simulateQ_pure, StateT.run_pure]

noncomputable def wotsRate (q : Query) : ENNReal :=
  if tagOf q = 0 ∧ kindOf q = 9 then BlindCore.risk else 0

theorem request_fee_with_wots (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (q : Query) (s : SecBlindGame.State Address)
    (paired : PairedExposed s.seen) (out : (BitVec 256 × SecBlindGame.State Address) × Nat)
    (run : out ∈ support (BlindCore.billed g (SecBlindGame.request decode hi q s))) :
    BlindCore.invoice out + wotsRate q ≤ Security.bindingRate q := by
  by_cases kind : tagOf q = 0 ∧ kindOf q = 9
  · have bill := SecBlindGame.request_bill decode g hi q s out
      (fun _ decoded => paired.ready decoded) run
    rw [decode_kind_nine kind.1 kind.2] at bill
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, Nat.le_zero] at bill
    simp only [BlindCore.invoice, bill, Nat.cast_zero, zero_mul, zero_add, wotsRate,
      if_pos kind, Security.bindingRate, if_pos kind.1]
    exact le_self_add
  · simpa only [wotsRate, if_neg kind, add_zero] using request_risk_of_paired g hi q s paired out run

def WotsCollision (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : Node) (q : Query) : Prop :=
  ∃ c, findWotsCtrF h l lf tree canonical = some c ∧
    reqWotsDigest l.val lf c tree canonical ≠ q ∧
    loNode (h q) = loNode (h (reqWotsDigest l.val lf c tree canonical))

theorem wots_fresh_charge (E : Finset Query) (memo : QueryCache HashSpec)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : Node)
    (q : Query) (inside : q ∈ E) (fresh : memo q = none) :
    Pr[fun words : Words E =>
      WotsCollision (SecTransfer.extend E memo words) l lf tree canonical q |
      ($ᵗ Words E)] ≤ BlindCore.risk := by
  classical
  let mark : Hash → ProbComp Bool := fun h => pure (decide (WotsCollision h l lf tree canonical q))
  have opened := SecTransfer.extend_sample_query E memo q inside (fun _ h => mark h)
  rw [randomOracle.run_eq, fresh] at opened
  simp only [bind_assoc, pure_bind] at opened
  have swap := evalSPMF_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Words E)
    (fun x words => mark (SecTransfer.extend E (memo.cacheQuery q x) words))
  have law := congrArg (fun law => Pr[(· = true) | law]) (opened.trans swap)
  rw [probEvent_evalSPMF, probEvent_evalSPMF] at law
  simp only [probEvent_bind_eq_expectedValue, mark, probEvent_pure, decide_eq_true_eq] at law
  rw [← SecCoverage.mean_indicator, law]
  refine (expectedValue_mono _ (fun words => ?_)).trans_eq (SecCoverage.mean_const _ _)
  rw [SecCoverage.mean_indicator ($ᵗ BitVec 256) (fun x =>
    WotsCollision (SecTransfer.extend E (memo.cacheQuery q x) words) l lf tree canonical q)]
  have update (x : BitVec 256) :
      SecTransfer.extend E (memo.cacheQuery q x) words =
        Function.update (SecTransfer.extend E memo words) q x := by
    funext p
    by_cases eq : p = q
    · subst p
      simp only [SecTransfer.extend, QueryCache.cacheQuery_self, Option.getD_some, Function.update_self]
    · simp only [SecTransfer.extend, QueryCache.cacheQuery_of_ne _ _ eq, Function.update_of_ne eq]
  refine (probEvent_mono (fun x _ hit => ?_)).trans
    (SecPlantedTransfer.wots_digest_collision (SecTransfer.extend E memo words) l lf tree canonical q)
  rw [update] at hit
  obtain ⟨c, found, ne, collision⟩ := hit
  exact ⟨c, found, ne, by simpa only [Function.update_self, Function.update_of_ne ne] using collision⟩

theorem layerOpens_chain (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) (step : Nat)
    (lower : extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c ≤ step)
    (upper : step < htW l) :
    chainAt l.val (htLeafIdx d.treeIdx.val l) c.val step (htTreeAddr d.treeIdx.val l) ∈
      layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨step, ?_, rfl⟩⟩
  rw [List.mem_range']
  let start := extractDigit l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
  exact ⟨step - start, by omega, by omega⟩

theorem layerOpens_endpoint (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) :
    chainAt l.val (htLeafIdx d.treeIdx.val l) c.val (htW l - 1) (htTreeAddr d.treeIdx.val l) ∈
      layerOpens d l ans :=
  layerOpens_chain d l ans c _ (extractDigit_le_w_sub_one l _ _ c)
    (by fin_cases l <;> decide)

theorem layerOpens_path (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (k : Nat) (level : k ≤ htH l) :
    xmssAt l.val k (htLeafIdx d.treeIdx.val l / 2 ^ k) (htTreeAddr d.treeIdx.val l) ∈
      layerOpens d l ans := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem layerOpens_sibling (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (k : Fin (htH l))
    (valid : ((htLeafIdx d.treeIdx.val l / 2 ^ k.val) ^^^ 1) < xmssLevelCount (htN l) k.val) :
    xmssAt l.val k.val ((htLeafIdx d.treeIdx.val l / 2 ^ k.val) ^^^ 1)
      (htTreeAddr d.treeIdx.val l) ∈ layerOpens d l ans :=
  layerOpens_auth d l ans k (by simp only [xmssAuthSite, if_pos valid])

theorem bgsOpens_top_pair (d : HMsgDecoded) (k : Fin 4) :
    topAt (3 - k.val + 1) (d.uIdx.val / 2 ^ k.val) (bgsTree d) ∈ bgsOpens d ∧
      topAt (3 - k.val + 1) ((d.uIdx.val / 2 ^ k.val) ^^^ 1) (bgsTree d) ∈ bgsOpens d := by
  have top (a : Address)
      (member : a ∈ [topAt (3 - k.val + 1) (d.uIdx.val / 2 ^ k.val) (bgsTree d), bgsTopSite d k]) :
      a ∈ bgsOpens d := by
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_append_left
    change a ∈ (List.finRange 4).flatMap (fun j =>
      [topAt (3 - j.val + 1) (d.uIdx.val / 2 ^ j.val) (bgsTree d), bgsTopSite d j])
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, member⟩
  exact ⟨top _ (List.mem_cons_self ..), top _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩

theorem openDigestMemo {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (memo : QueryCache HashSpec) (state : SecAdvance.State) (agrees : DigestMemo sk memo state)
    (q : Query) (inside : q ∈ E) (tag : tagOf q = 3)
    (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[(do
      let words ← $ᵗ Words E
      let h := digestHash sk ordinary (SecTransfer.extend E memo words)
      run (h q) h)] =
    𝒮[(do
      let out ← SecAdvance.raw q state
      let words ← $ᵗ Words E
      run out.1 (digestHash sk ordinary (SecTransfer.extend E (memo.cacheQuery q out.1) words)))] := by
  have hit : DigestRegion sk q := Or.inl tag
  have reply (h : Hash) : digestHash sk ordinary h q = h q := if_pos hit
  simp only [reply]
  refine (SecTransfer.extend_sample_query E memo q inside
    (fun x h => run x (digestHash sk ordinary h))).trans ?_
  simp only [SecAdvance.raw, bind_map_left, randomOracle.run_eq, agrees.digest q tag]
  cases cached : state.cache q with
  | none => simp only [bind_assoc, pure_bind]
  | some y =>
    have same : memo.cacheQuery q y = memo := by
      funext p
      by_cases eq : p = q
      · subst p
        rw [QueryCache.cacheQuery_self, agrees.digest q tag, cached]
      · exact QueryCache.cacheQuery_of_ne _ _ eq
    simp only [pure_bind, same]

theorem installedMemo_inside (sk : SecretKey) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec)
    (state : SecAdvance.State) (m : Message) (row : Row)
    (inside : ∀ q ∉ E, memo q = none) :
    ∀ q ∉ E, (SecAdvance.install (withPrfMemo sk memo state m row.1) m row).cache q = none := by
  intro q hq
  have prf : q ≠ reqPrfMsg (skPrfOf sk) m := by
    rintro rfl
    exact hq (all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide)))
  have digest : programmedAnswer m row q = none := by
    cases eq : programmedAnswer m row q with
    | none => rfl
    | some ans =>
      obtain ⟨ctr, rfl⟩ := SecAdvance.programmedAnswer_address eq
      exact (hq (all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide)))).elim
  simp only [install_cache, digest, Option.none_or, withPrfMemo,
    QueryCache.cacheQuery_of_ne _ _ prf, inside q hq]

theorem compare_fresh_sign {α β : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec) (state : SecAdvance.State)
    (agrees : DigestMemo sk memo state) (m : Message) (unsigned : state.signed m = none)
    (ideal : BitVec 256 → Option Nat → Hash → ProbComp α) (blind : Row → ProbComp β)
    (win : α → Prop) (bad : β → Prop)
    (advance : ∀ row, SecAdvance.advance state m row → Pr[bad | blind row] = 1)
    (safe : ∀ row, ¬ SecAdvance.advance state m row →
      Pr[win | ($ᵗ Words E) >>= fun words =>
        ideal row.1 (SecAdvance.stop row) (digestHash sk ordinary
          (SecTransfer.extend E (SecAdvance.install (withPrfMemo sk memo state m row.1) m row).cache words))] ≤
      Pr[bad | blind row]) :
    Pr[win | ($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E memo words)
      let x := h (reqPrfMsg (skPrfOf sk) m)
      ideal x (findFtsCtrF h (loNode x) m) h] ≤
    Pr[bad | SecAdvance.draw >>= blind] := by
  have inside : reqPrfMsg (skPrfOf sk) m ∈ E :=
    all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide))
  have fresh : memo (reqPrfMsg (skPrfOf sk) m) = none := by
    rw [agrees.prf m, unsigned, Option.map_none]
  rw [← probEvent_evalSPMF, open_fresh_prf sk ordinary E memo m inside fresh
    (fun x h => ideal x (findFtsCtrF h (loNode x) m) h), probEvent_evalSPMF]
  simp only [SecAdvance.draw, bind_assoc, pure_bind, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro x
  by_cases hit : SecAdvance.advance state m (x, fun _ => 0)
  · have one (ds : SecAdvance.Counter → BitVec 256) :
        Pr[bad | blind (x, ds)] = 1 := advance _ hit
    simp only [one, SecCoverage.mean_const]
    rw [← probEvent_bind_eq_expectedValue]
    exact probEvent_le_one
  · rw [← probEvent_bind_eq_expectedValue, ← probEvent_evalSPMF]
    change Pr[win | 𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E (withPrfMemo sk memo state m x).cache words)
      ideal x (findFtsCtrF h (loNode x) m) h]] ≤ _
    rw [open_fresh_prefix sk ordinary E all memo state agrees m x hit (ideal x), probEvent_evalSPMF,
      probEvent_bind_eq_expectedValue]
    exact expectedValue_mono _ (fun ds => safe (x, ds) (fun found => hit found))

def TapeQueryAllowed : SecAdvance.TapeSpec.Domain → Prop
  | .inl (.inr q) => tagOf q = 3
  | _ => True

def DigestOnly {α : Type} (p : OracleComp SecAdvance.TapeSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ tail => TapeQueryAllowed q ∧ ∀ y, tail y) p

theorem DigestOnly.bind {α β : Type} {p : OracleComp SecAdvance.TapeSpec α}
    (good : DigestOnly p) (k : α → OracleComp SecAdvance.TapeSpec β)
    (tail : ∀ a, DigestOnly (k a)) : DigestOnly (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact tail a
  | query_bind q f ih =>
    rw [bind_assoc]
    simp only [DigestOnly, construct_query_bind] at good ⊢
    exact ⟨good.1, fun a => ih a (good.2 a)⟩

theorem tapeBlindRun_bind {α β : Type} (g : BlindCore.Table Address)
    (p : OracleComp BlindGameSpec α) (k : α → OracleComp BlindGameSpec β) (state : BindingState) :
    tapeBlindRun g (p >>= k) state =
      tapeBlindRun g p state >>= fun z => tapeBlindRun g (k z.1) z.2 := by
  simp only [tapeBlindRun, simulateQ_bind, StateT.run_bind]

theorem tapeBlindRun_liftBlind {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (state : BindingState) :
    tapeBlindRun g (liftBlind p) state =
      (liftM ((simulateQ (BlindCore.monitor g) p).run state) : OracleComp SecAdvance.TapeSpec _) := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a => simp only [liftBlind, simulateQ_pure, tapeBlindRun, StateT.run_pure, liftM_pure]
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, tapeBlindRun_bind]
    change (tapeBlindRun g (BlindGameSpec.query (.inr q)) state >>= _) = _
    simp only [tapeBlindRun, simulateQ_spec_query, tapeBlindHandler, liftM_bind, StateT.run_bind]
    exact bind_congr (fun z => ih z.1 z.2)

theorem digestOnly_coins {α : Type} (p : ProbComp α) :
    DigestOnly (liftM p : OracleComp SecAdvance.TapeSpec α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [liftM_pure, DigestOnly, construct_pure]
  | query_bind q k ih =>
    rw [liftM_bind]
    change DigestOnly (SecAdvance.TapeSpec.query (.inl (.inl q)) >>= fun x => liftM (k x))
    simp only [DigestOnly, construct_query_bind]
    exact ⟨trivial, ih⟩

theorem digestOnly_query (g : BlindCore.Table Address) (q : SecAdvance.TapeSpec.Domain)
    (state : BindingState) (allowed : TapeQueryAllowed q) :
    DigestOnly (tapeBlindRun g (BlindGameSpec.query (.inl q)) state) := by
  change DigestOnly (SecAdvance.TapeSpec.query q >>= fun x => pure (x, state))
  simp only [DigestOnly, construct_query_bind, construct_pure]
  exact ⟨allowed, fun _ => trivial⟩

theorem digestOnly_liftBlind {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (state : BindingState) :
    DigestOnly (tapeBlindRun g (liftBlind p) state) := by
  rw [tapeBlindRun_liftBlind]
  exact digestOnly_coins _

theorem digestOnly_blindStep (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain)
    (s : BlindGameState) (state : BindingState) :
    DigestOnly (tapeBlindRun g (blindStep hi q s) state) := by
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, tapeBlindRun_bind]
    exact (digestOnly_query g (.inl (.inl coin)) state trivial).bind _ (fun _ => trivial)
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun, simulateQ_pure, StateT.run_pure,
        DigestOnly, construct_pure]
    by_cases digest : tagOf q = 3
    · simp only [blindStep, room, if_false, digest, if_true, tapeBlindRun_bind]
      exact (digestOnly_query g (.inl (.inr q)) state digest).bind _ (fun _ => trivial)
    · simp only [blindStep, room, digest, if_false, tapeBlindRun_bind]
      exact (digestOnly_liftBlind g _ state).bind _ (by rintro ⟨⟨_, _⟩, _⟩; trivial)
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun, simulateQ_pure, StateT.run_pure,
        DigestOnly, construct_pure]
    simp only [blindStep, cap, if_false, tapeBlindRun_bind]
    refine (digestOnly_query g (.inr msg) state trivial).bind _ (fun x => ?_)
    refine (digestOnly_liftBlind g (openSign x.1 s.circuit) x.2).bind _ ?_
    rintro ⟨⟨reply, cost, circuit⟩, seen⟩
    by_cases expensive : s.remaining < cost <;>
      simp only [gt_iff_lt, expensive, if_true, if_false, tapeBlindRun,
        simulateQ_pure, StateT.run_pure, DigestOnly, construct_pure]

theorem digestOnly_blindRun {α : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (p : OracleComp GameSpec α)
    (s : BlindGameState) (state : BindingState) :
    DigestOnly (tapeBlindRun g (blindRun hi p s) state) := by
  induction p using OracleComp.inductionOn generalizing s state with
  | pure x => simp only [blindRun, construct_pure, tapeBlindRun, simulateQ_pure,
      StateT.run_pure, DigestOnly]
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind]
    refine (digestOnly_blindStep g hi q s state).bind _ ?_
    rintro ⟨⟨answer, next⟩, seen⟩
    cases answer with
    | none => trivial
    | some x => exact ih x next seen

theorem digestOnly_blindGame (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : V3Adversary) (Q : Nat) :
    DigestOnly (tapeBlindGame g hi a Q) := by
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind]
  exact (digestOnly_liftBlind g _ _).bind _ (fun out => digestOnly_blindRun g hi _ _ out.2)

theorem coherent_of_extends {a b : SecAdvance.State} (extend : SecAdvance.Extends a b)
    (same : a.signed = b.signed) (coh : SecAdvance.Coherent a) :
    SecAdvance.Coherent b := by
  intro m r hr c act
  exact extend _ _ (coh m r (by rwa [same]) c act)

theorem raw_keeps_signed (s : SecAdvance.State) (q : Query)
    (out : BitVec 256 × SecAdvance.State) (run : out ∈ support (SecAdvance.raw q s)) :
    s.signed = out.2.signed := by
  rw [SecAdvance.raw, support_map] at run
  obtain ⟨_, _, rfl⟩ := run
  rfl

theorem signFrom_cache (history : List HMsgDecoded) (s : SecCoverage.TapeState)
    (coherent : SecAdvance.Coherent s.1) (certified : CertifiedDigestCache history s.1)
    (m : Message) (out : Row × SecCoverage.TapeState)
    (run : out ∈ support (SecAdvance.signFrom s.1 m s.2)) :
    SecAdvance.Coherent out.2.1 ∧ CertifiedDigestCache history out.2.1 := by
  cases assigned : s.1.signed m with
  | some r =>
    simp only [SecAdvance.signFrom, assigned, mem_support_pure_iff] at run
    subst out
    exact ⟨coherent, certified⟩
  | none =>
    have installed (r : Row) : SecAdvance.Coherent (SecAdvance.install s.1 m r) ∧
        CertifiedDigestCache history (SecAdvance.install s.1 m r) :=
      ⟨SecAdvance.install_coherent coherent m r, install_certified history s.1 certified m r assigned⟩
    cases tape : s.2 with
    | nil =>
      simp only [SecAdvance.signFrom, assigned, tape, support_map] at run
      obtain ⟨r, _, rfl⟩ := run
      exact installed r
    | cons r rs =>
      simp only [SecAdvance.signFrom, assigned, tape, mem_support_pure_iff] at run
      subst out
      exact installed r

theorem observe_clear_cache {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (digest : DigestOnly p)
    (s : SecCoverage.TapeState) (coherent : SecAdvance.Coherent s.1)
    (certified : CertifiedDigestCache history s.1)
    (out : SecCoverage.Observed α) (run : out ∈ support (SecCoverage.observe history p s))
    (clear : out.hit = false) :
    SecAdvance.Coherent out.state.1 ∧ CertifiedDigestCache history out.state.1 := by
  classical
  induction p using OracleComp.inductionOn generalizing s out with
  | pure x =>
    simp only [SecCoverage.observe, construct_pure, mem_support_pure_iff] at run
    subst out
    exact ⟨coherent, certified⟩
  | query_bind q k ih =>
    simp only [DigestOnly, construct_query_bind] at digest
    simp only [SecCoverage.observe, construct_query_bind, mem_support_bind_iff, support_map] at run
    obtain ⟨⟨response, next⟩, step, tail, rest, rfl⟩ := run
    obtain ⟨unmarked, noTail⟩ := Bool.or_eq_false_iff.mp clear
    have invariants : SecAdvance.Coherent next.1 ∧ CertifiedDigestCache history next.1 := by
      rcases q with (⟨coin | q⟩ | msg)
      · change (response, next) ∈ support ((fun x => (x, s)) <$> query (spec := unifSpec) coin) at step
        rw [support_map] at step
        obtain ⟨_, _, same⟩ := step
        have eq : s = next := congrArg Prod.snd same
        subst next
        exact ⟨coherent, certified⟩
      · change (response, next) ∈ support
          ((fun z : BitVec 256 × SecAdvance.State => (z.1, z.2, s.2)) <$> SecAdvance.raw q s.1) at step
        rw [support_map] at step
        obtain ⟨raw, ran, same⟩ := step
        have answer : raw.1 = response := congrArg Prod.fst same
        have state : raw.2 = next.1 := congrArg (fun z => z.2.1) same
        rw [← state]
        exact ⟨coherent_of_extends (SecAdvance.raw_extends _ _ _ ran).1 (raw_keeps_signed _ _ _ ran) coherent,
          raw_certified history _ certified q raw ran (fun fresh covered =>
            of_decide_eq_false unmarked ⟨digest.1, fresh, answer ▸ covered⟩)⟩
      · exact signFrom_cache history s coherent certified msg (response, next) step
    exact ih response (digest.2 response) next invariants.1 invariants.2 tail rest noTail

theorem tapeObserve_clear_cache {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (digest : DigestOnly p)
    (s : SecCoverage.TapeState) (coherent : SecAdvance.Coherent s.1)
    (certified : CertifiedDigestCache history s.1)
    (out : TapeObservation α) (run : out ∈ support (tapeObserve history p s))
    (clear : out.coverage.hit = false) :
    SecAdvance.Coherent out.coverage.state.1 ∧ CertifiedDigestCache history out.coverage.state.1 := by
  apply observe_clear_cache history p digest s coherent certified out.coverage _ clear
  rw [← tapeObserve_coverage, support_map]
  exact ⟨out, run, rfl⟩

theorem htInputSite_of_position (d e : HMsgDecoded) (l : Fin 4)
    (leaf : htLeafIdx d.treeIdx.val l = htLeafIdx e.treeIdx.val l)
    (tree : htTreeAddr d.treeIdx.val l = htTreeAddr e.treeIdx.val l) :
    htInputSite d l = htInputSite e l := by
  have recover (n : Nat) : d.treeIdx.val / n < 2 ^ 64 :=
    (Nat.div_le_self _ _).trans_lt (d.treeIdx.isLt.trans (by decide : HT_TOTAL_TREES < 2 ^ 64))
  have recover' (n : Nat) : e.treeIdx.val / n < 2 ^ 64 :=
    (Nat.div_le_self _ _).trans_lt (e.treeIdx.isLt.trans (by decide : HT_TOTAL_TREES < 2 ^ 64))
  have upper := congrArg BitVec.toNat tree
  simp only [htTreeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (recover _),
    Nat.mod_eq_of_lt (recover' _)] at upper
  fin_cases l
  · have eq : d.treeIdx.val = e.treeIdx.val := by
      norm_num [htLeafIdx, layerShift, htH] at leaf upper
      omega
    change topAt 0 0 (bgsTree d) = topAt 0 0 (bgsTree e)
    rw [bgsTree, bgsTree, eq]
  · have eq : d.treeIdx.val / 2 ^ 9 = e.treeIdx.val / 2 ^ 9 := by
      norm_num [htLeafIdx, layerShift, htH] at leaf upper ⊢
      omega
    change xmssAt 0 (htH 0) 0 (BitVec.ofNat 64 (d.treeIdx.val / 2 ^ 9)) =
      xmssAt 0 (htH 0) 0 (BitVec.ofNat 64 (e.treeIdx.val / 2 ^ 9))
    rw [eq]
  · have eq : d.treeIdx.val / 2 ^ 19 = e.treeIdx.val / 2 ^ 19 := by
      norm_num [htLeafIdx, layerShift, htH] at leaf upper ⊢
      omega
    change xmssAt 1 (htH 1) 0 (BitVec.ofNat 64 (d.treeIdx.val / 2 ^ 19)) =
      xmssAt 1 (htH 1) 0 (BitVec.ofNat 64 (e.treeIdx.val / 2 ^ 19))
    rw [eq]
  · have eq : d.treeIdx.val / 2 ^ 28 = e.treeIdx.val / 2 ^ 28 := by
      norm_num [htLeafIdx, layerShift, htH] at leaf upper ⊢
      omega
    change xmssAt 2 (htH 2) 0 (BitVec.ofNat 64 (d.treeIdx.val / 2 ^ 28)) =
      xmssAt 2 (htH 2) 0 (BitVec.ofNat 64 (e.treeIdx.val / 2 ^ 28))
    rw [eq]

theorem position_in_pair (a b : Nat) (same : a / 2 = b / 2) :
    a = b ∨ a = b ^^^ 1 := by
  by_cases even : b % 2 = 0
  · rw [sibling_even even]
    omega
  · rw [sibling_odd (by omega : b % 2 = 1)]
    omega

theorem layerOpens_child_pair (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (k : Fin (htH l)) (p : Nat)
    (valid : 2 * p + 1 < xmssLevelCount (htN l) k.val)
    (active : htLeafIdx d.treeIdx.val l / 2 ^ k.val / 2 = p) :
    ∀ i : Fin 2, xmssAt l.val k.val (2 * p + i.val) (htTreeAddr d.treeIdx.val l) ∈
      layerOpens d l ans := by
  intro i
  have same : (2 * p + i.val) / 2 = (htLeafIdx d.treeIdx.val l / 2 ^ k.val) / 2 := by
    rw [active]
    have bound := i.isLt
    omega
  rcases position_in_pair (2 * p + i.val) _ same with onPath | sibling
  · rw [onPath]
    exact layerOpens_path d l ans k.val k.isLt.le
  · rw [sibling]
    apply layerOpens_sibling d l ans k
    rw [← sibling]
    have bound := i.isLt
    omega

theorem layerOpens_promoted_pair (d : HMsgDecoded) (ans : BitVec 256) :
    xmssAt 3 8 0 (htTreeAddr d.treeIdx.val 3) ∈ layerOpens d 3 ans ∧
      xmssAt 3 7 2 (htTreeAddr d.treeIdx.val 3) ∈ layerOpens d 3 ans := by
  have bound : htLeafIdx d.treeIdx.val 3 < 384 := htLeafIdx_lt_htN d.treeIdx 3
  let k : Fin (htH 3) := ⟨8, by decide⟩
  have valid : 2 * 0 + 1 < xmssLevelCount (htN 3) k.val := by decide
  have active : htLeafIdx d.treeIdx.val 3 / 2 ^ k.val / 2 = 0 := by
    change htLeafIdx d.treeIdx.val 3 / 256 / 2 = 0
    omega
  exact ⟨layerOpens_child_pair d 3 ans k 0 valid active 0,
    layerOpens_child_pair d 3 ans k 0 valid active 1⟩

def mergeTapeObservation {α β : Type} (head : TapeObservation α)
    (tail : TapeObservation β) : TapeObservation β :=
  ⟨{tail.coverage with
      calls := head.coverage.calls ++ tail.coverage.calls
      hit := head.coverage.hit || tail.coverage.hit},
    head.advanced || tail.advanced⟩

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
noncomputable def recordTapeStep {α : Type} (history : List HMsgDecoded)
    (s : SecCoverage.TapeState) (q : SecAdvance.TapeSpec.Domain)
    (x : SecAdvance.TapeSpec.Range q) (z : TapeObservation α) : TapeObservation α := by
  classical
  exact ⟨SecCoverage.record history s q x z.coverage, decide (AdvanceMark s.1 q x) || z.advanced⟩

theorem tapeObserve_query_bind {α : Type} (history : List HMsgDecoded)
    (q : SecAdvance.TapeSpec.Domain) (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α)
    (s : SecCoverage.TapeState) :
    tapeObserve history (SecAdvance.TapeSpec.query q >>= k) s =
      SecCoverage.step q s >>= fun x => recordTapeStep history s q x.1 <$> tapeObserve history (k x.1) x.2 := by
  simp only [tapeObserve, construct_query_bind]
  rfl

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
theorem tapeObserve_bind {α β : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (k : α → OracleComp SecAdvance.TapeSpec β)
    (s : SecCoverage.TapeState) :
    tapeObserve history (p >>= k) s =
      tapeObserve history p s >>= fun head =>
        mergeTapeObservation head <$> tapeObserve history (k head.coverage.value) head.coverage.state := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [pure_bind, tapeObserve, construct_pure]
    exact (id_map' _).symm
  | query_bind q f ih =>
    rw [bind_assoc, tapeObserve_query_bind, tapeObserve_query_bind, bind_assoc]
    apply bind_congr
    intro step
    rw [ih, map_bind, bind_map_left]
    apply bind_congr
    intro head
    rw [Functor.map_map]
    congr 1
    funext tail
    simp only [mergeTapeObservation, recordTapeStep, SecCoverage.record, List.append_assoc, Bool.or_assoc]

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
theorem tapeObserve_coins {α : Type} (history : List HMsgDecoded)
    (p : ProbComp α) (s : SecCoverage.TapeState) :
    tapeObserve history (liftM p) s = (fun a => TapeObservation.mk ⟨a, s, [], false⟩ false) <$> p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => simp only [liftM_pure, tapeObserve, construct_pure, map_pure]
  | query_bind q f ih =>
    rw [liftM_bind]
    change tapeObserve history (SecAdvance.TapeSpec.query (.inl (.inl q)) >>= fun x => liftM (f x)) s = _
    rw [map_bind]
    simp only [tapeObserve_query_bind, SecCoverage.step, SecAdvance.ordinary, StateT.run,
      bind_map_left]
    apply bind_congr
    intro x
    have neutral : recordTapeStep history s (.inl (.inl q)) x = (id : TapeObservation α → TapeObservation α) := by
      funext z
      simp only [recordTapeStep, SecCoverage.record, SecCoverage.probes, SecCoverage.marked, AdvanceMark,
        List.nil_append, decide_false, Bool.false_or, id_eq]
    change recordTapeStep history s (.inl (.inl q)) x <$> tapeObserve history (liftM (f x)) s = _
    rw [neutral]
    change (fun z : TapeObservation α => z) <$> tapeObserve history (liftM (f x)) s = _
    rw [id_map', ih]

theorem tapeObserve_pure {α : Type} (history : List HMsgDecoded)
    (x : α) (s : SecCoverage.TapeState) :
    tapeObserve history (pure x) s = pure ⟨⟨x, s, [], false⟩, false⟩ := by
  simp only [tapeObserve, construct_pure]

theorem tapeObserve_map_value {α β : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (f : α → β) (s : SecCoverage.TapeState) :
    tapeObserve history (f <$> p) s =
      (fun z => TapeObservation.mk
        ⟨f z.coverage.value, z.coverage.state, z.coverage.calls, z.coverage.hit⟩ z.advanced) <$>
        tapeObserve history p s := by
  rw [map_eq_pure_bind, tapeObserve_bind]
  simp only [tapeObserve_pure, map_eq_pure_bind, pure_bind, mergeTapeObservation, List.append_nil,
    Bool.or_false]

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
theorem observe_tapeQuery (history : List HMsgDecoded)
    (q : SecAdvance.TapeSpec.Domain) (s : SecCoverage.TapeState) :
    tapeObserve history (SecAdvance.TapeSpec.query q) s =
      (fun z : SecAdvance.TapeSpec.Range q × SecCoverage.TapeState => by
        classical
        exact ⟨⟨z.1, z.2, SecCoverage.probes q, decide (SecCoverage.marked history s q z.1)⟩,
          decide (AdvanceMark s.1 q z.1)⟩) <$> SecCoverage.step q s := by
  classical
  nth_rewrite 1 [← bind_pure (liftM (SecAdvance.TapeSpec.query q) :
    OracleComp SecAdvance.TapeSpec (SecAdvance.TapeSpec.Range q))]
  simp only [tapeObserve, construct_query_bind, construct_pure, SecCoverage.record,
    List.append_nil, Bool.or_false, map_eq_pure_bind, pure_bind]

theorem tapeBlindRun_left (g : BlindCore.Table Address) (q : SecAdvance.TapeSpec.Domain)
    (state : BindingState) :
    tapeBlindRun g (BlindGameSpec.query (.inl q)) state =
      (fun x => (x, state)) <$> (liftM (SecAdvance.TapeSpec.query q) :
        OracleComp SecAdvance.TapeSpec (SecAdvance.TapeSpec.Range q)) := by
  simp only [tapeBlindRun, simulateQ_spec_query, tapeBlindHandler, StateT.run, map_eq_pure_bind]

theorem tapeBlindRun_pure {α : Type} (g : BlindCore.Table Address)
    (x : α) (state : BindingState) :
    tapeBlindRun g (pure x) state = pure (x, state) := by
  simp only [tapeBlindRun, simulateQ_pure, StateT.run_pure]

theorem tapeBlindRun_map {α β : Type} (g : BlindCore.Table Address)
    (f : α → β) (p : OracleComp BlindGameSpec α) (state : BindingState) :
    tapeBlindRun g (f <$> p) state = (fun z => (f z.1, z.2)) <$> tapeBlindRun g p state := by
  simp only [map_eq_pure_bind, tapeBlindRun_bind, tapeBlindRun_pure]

def digestTrace (qs : List Query) : List Query := qs.filter fun q => tagOf q == 3

set_option backward.isDefEq.respectTransparency true in
theorem observe_blindStep_trace (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (q : GameSpec.Domain)
    (s : BlindGameState) (seen : BindingState) (ts : SecCoverage.TapeState)
    (out : TapeObservation ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindRun g (blindStep hi q s) seen) ts)) :
    out.coverage.calls.reverse ++ digestTrace s.trace =
      digestTrace out.coverage.value.1.2.trace := by
  have observeLeft {α : Type} (r : SecAdvance.TapeSpec.Domain)
      (f : SecAdvance.TapeSpec.Range r → α) :
      ∀ o ∈ support (tapeObserve history
        (tapeBlindRun g (f <$> (liftM (BlindGameSpec.query (.inl r)) : OracleComp BlindGameSpec _)) seen) ts),
        ∃ x, o.coverage.calls = SecCoverage.probes r ∧ o.coverage.value.1 = f x := by
    intro o ho
    rw [tapeBlindRun_map, tapeBlindRun_left, tapeObserve_map_value, tapeObserve_map_value,
      observe_tapeQuery] at ho
    simp only [Functor.map_map, support_map] at ho
    obtain ⟨step, _, rfl⟩ := ho
    exact ⟨step.1, rfl, rfl⟩
  have observeLift {α β : Type} (p : OracleComp (BlindCore.Blind Address) α)
      (f : α → β) (initial : BindingState) (tape : SecCoverage.TapeState) :
      ∀ o ∈ support (tapeObserve history
        (tapeBlindRun g (f <$> liftBlind p) initial) tape),
        ∃ x, o.coverage.calls = [] ∧ o.coverage.value.1 = f x := by
    intro o ho
    rw [tapeBlindRun_map, tapeBlindRun_liftBlind, tapeObserve_map_value, tapeObserve_coins] at ho
    simp only [Functor.map_map, support_map] at ho
    obtain ⟨step, _, rfl⟩ := ho
    exact ⟨step.1, rfl, rfl⟩
  rcases q with (⟨coin | q⟩ | msg)
  · let f := fun x : World.Range (.inl coin) => (some x, s)
    obtain ⟨x, fees, value⟩ := observeLeft (.inl (.inl coin)) f out
      (by rw [map_eq_pure_bind]; exact run)
    rw [fees, value]
    rfl
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
      subst out
      rfl
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    let f := fun x : BitVec 256 => (some x, next)
    by_cases tag : tagOf q = 3
    · obtain ⟨x, fees, value⟩ := observeLeft (.inl (.inr q)) f out
        (by
          rw [map_eq_pure_bind]
          simp only [blindStep, room, if_false, tag, if_true] at run
          exact run)
      rw [fees, value]
      simp only [SecCoverage.probes, List.reverse_singleton, List.singleton_append, next,
        digestTrace, List.filter_cons, tag, BEq.rfl, if_true, f]
    · let f' := fun x : BitVec 256 × SecBlindGame.State Address =>
        (some x.1, {next with circuit := x.2})
      obtain ⟨x, fees, value⟩ := observeLift (SecBlindGame.request decode hi q s.circuit) f' seen ts out
        (by simpa only [blindStep, room, tag, if_false, f', next, map_eq_pure_bind] using run)
      rw [fees, value]
      simp only [List.reverse_nil, List.nil_append, next, f', digestTrace, List.filter_cons, beq_iff_eq,
        tag, if_false]
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
      subst out
      rfl
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at run
    rw [tapeObserve_bind, mem_support_bind_iff] at run
    obtain ⟨head, headRun, tailRun⟩ := run
    have headMapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨_, fees, _⟩ := observeLeft (.inr msg) id head (by rw [headMapped]; exact headRun)
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Bytes 2944) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else
        let next : BlindGameState := {s with
          circuit := x.2.2
          remaining := s.remaining - x.2.1
          log := ⟨msg, x.1⟩ :: s.log }
        (some x.1, next)
    obtain ⟨⟨reply, cost, circuit⟩, tailFees, value⟩ :=
      observeLift (openSign head.coverage.value.1 s.circuit) f head.coverage.value.2 head.coverage.state tail
        (by
          simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
          simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun)
    change (head.coverage.calls ++ tail.coverage.calls).reverse ++ digestTrace s.trace =
      digestTrace tail.coverage.value.1.2.trace
    rw [fees, tailFees, value]
    by_cases expensive : s.remaining < cost <;>
      simp only [SecCoverage.probes, List.nil_append, List.reverse_nil, f, gt_iff_lt, expensive, if_true, if_false]

theorem observe_blindRun_trace {α : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (p : OracleComp GameSpec α)
    (s : BlindGameState) (seen : BindingState) (ts : SecCoverage.TapeState)
    (out : TapeObservation ((Option α × BlindGameState) × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindRun g (blindRun hi p s) seen) ts)) :
    out.coverage.calls.reverse ++ digestTrace s.trace =
      digestTrace out.coverage.value.1.2.trace := by
  induction p using OracleComp.inductionOn generalizing s seen ts out with
  | pure x =>
    simp only [blindRun, construct_pure, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at run
    subst out
    rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at run
    rw [tapeObserve_bind, mem_support_bind_iff] at run
    obtain ⟨step, stepRan, ran⟩ := run
    have trace := observe_blindStep_trace g hi history q s seen ts step stepRan
    rw [support_map] at ran
    obtain ⟨tail, tailRan, rfl⟩ := ran
    cases answer : step.coverage.value.1.1 with
    | none =>
      simp only [answer, tapeBlindRun_pure, tapeObserve_pure, mem_support_pure_iff] at tailRan
      subst tail
      simpa only [mergeTapeObservation, List.append_nil] using trace
    | some x =>
      simp only [answer] at tailRan
      have result := ih x step.coverage.value.1.2 step.coverage.value.2 step.coverage.state tail tailRan
      change (step.coverage.calls ++ tail.coverage.calls).reverse ++ digestTrace s.trace =
        digestTrace tail.coverage.value.1.2.trace
      rw [List.reverse_append, List.append_assoc, trace, result]

theorem observe_blindGame_trace (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (a : V3Adversary) (Q : Nat)
    (ts : SecCoverage.TapeState)
    (out : TapeObservation ((Option GameOutput × BlindGameState) × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindGame g hi a Q) ts)) :
    out.coverage.calls.reverse = digestTrace out.coverage.value.1.2.trace := by
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at run
  rw [tapeObserve_bind, mem_support_bind_iff] at run
  obtain ⟨head, headRan, tailRan⟩ := run
  rw [tapeBlindRun_liftBlind, tapeObserve_coins, support_map] at headRan
  obtain ⟨v, _, rfl⟩ := headRan
  rw [support_map] at tailRan
  obtain ⟨tail, ran, rfl⟩ := tailRan
  let start : BlindGameState :=
    ⟨⟨Function.update (fun _ => none) keygenRoot (some v.1), ∅⟩, Q - KEYGEN_CALLS, [], []⟩
  have trace := observe_blindRun_trace g hi history (queryGame a (v.1.extractLsb' 0 128)) start v.2 ts tail ran
  simpa only [mergeTapeObservation, List.nil_append, start, digestTrace, List.filter_nil,
    List.append_nil] using trace

theorem tapeObserve_support_value {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : SecCoverage.TapeState)
    (out : TapeObservation α) (run : out ∈ support (tapeObserve history p s)) :
    out.coverage.value ∈ support p := by
  induction p using OracleComp.inductionOn generalizing s out with
  | pure x =>
    simp only [tapeObserve_pure, mem_support_pure_iff] at run
    subst out
    simp only [mem_support_pure_iff]
  | query_bind q k ih =>
    rw [tapeObserve_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨x, next⟩, _, tailRun⟩ := run
    rw [support_map] at tailRun
    obtain ⟨tail, ran, rfl⟩ := tailRun
    rw [mem_support_bind_iff]
    exact ⟨x, by simp, ih x next tail ran⟩

theorem observe_blindGame_budget (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (a : V3Adversary) (Q : Nat)
    (ts : SecCoverage.TapeState)
    (out : TapeObservation ((Option GameOutput × BlindGameState) × BindingState))
    (run : out ∈ support (tapeObserve history (tapeBlindGame g hi a Q) ts)) :
    out.coverage.calls.length ≤ Q - KEYGEN_CALLS := by
  have length := congrArg List.length (observe_blindGame_trace g hi history a Q ts out run)
  rw [List.length_reverse] at length
  rw [length]
  exact (List.length_filter_le _ _).trans
    (tapeBlindGame_budget g hi a Q _ (tapeObserve_support_value history _ ts out run))

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
theorem tapeStep_clear (s : SecCoverage.TapeState) (q : SecAdvance.TapeSpec.Domain)
    (out : SecAdvance.TapeSpec.Range q × SecCoverage.TapeState)
    (run : out ∈ support (SecCoverage.step q s)) (clear : ¬ AdvanceMark s.1 q out.1) :
    SecAdvance.Extends s.1 out.2.1 ∧ ∀ p ∈ SecCoverage.probes q, ∃ x, out.2.1.cache p = some x := by
  rcases q with (⟨coin | q⟩ | msg)
  · change out ∈ support ((fun x => (x, s)) <$> query (spec := unifSpec) coin) at run
    rw [support_map] at run
    obtain ⟨_, _, rfl⟩ := run
    exact ⟨SecAdvance.Extends.refl _, by simp [SecCoverage.probes]⟩
  · change out ∈ support ((fun z : BitVec 256 × SecAdvance.State => (z.1, z.2, s.2)) <$>
        SecAdvance.raw q s.1) at run
    rw [support_map] at run
    obtain ⟨raw, run, rfl⟩ := run
    obtain ⟨preserves, cached⟩ := SecAdvance.raw_extends s.1 q raw run
    refine ⟨preserves, fun p hp => ?_⟩
    simp only [SecCoverage.probes, List.mem_singleton] at hp
    exact ⟨raw.1, hp ▸ cached⟩
  · refine ⟨?_, by simp [SecCoverage.probes]⟩
    change out ∈ support (SecAdvance.signFrom s.1 msg s.2) at run
    cases signed : s.1.signed msg with
    | some row =>
      simp only [SecAdvance.signFrom, signed, mem_support_pure_iff] at run
      subst out
      exact SecAdvance.Extends.refl _
    | none =>
      cases tape : s.2 with
      | nil =>
        simp only [SecAdvance.signFrom, signed, tape, support_map] at run
        obtain ⟨row, _, rfl⟩ := run
        exact SecAdvance.install_extends s.1 msg row (fun hit => clear ⟨signed, hit⟩)
      | cons row rest =>
        simp only [SecAdvance.signFrom, signed, tape, mem_support_pure_iff] at run
        subst out
        exact SecAdvance.install_extends s.1 msg row (fun hit => clear ⟨signed, hit⟩)

open private AdvanceMark from ShrincsGolfCandidate.V3.SecAdvance in
theorem tapeObserve_clear_calls {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : SecCoverage.TapeState)
    (out : TapeObservation α) (run : out ∈ support (tapeObserve history p s)) (clear : out.advanced = false) :
    SecAdvance.Extends s.1 out.coverage.state.1 ∧
      ∀ q ∈ out.coverage.calls, ∃ x, out.coverage.state.1.cache q = some x := by
  classical
  induction p using OracleComp.inductionOn generalizing s out with
  | pure x =>
    simp only [tapeObserve_pure, mem_support_pure_iff] at run
    subst out
    exact ⟨SecAdvance.Extends.refl _, by simp⟩
  | query_bind q k ih =>
    rw [tapeObserve_query_bind, mem_support_bind_iff] at run
    obtain ⟨step, stepRan, rest⟩ := run
    rw [support_map] at rest
    obtain ⟨tail, tailRan, rfl⟩ := rest
    obtain ⟨headClear, tailClear⟩ := Bool.or_eq_false_iff.mp clear
    obtain ⟨headExtends, headCached⟩ := tapeStep_clear s q step stepRan (of_decide_eq_false headClear)
    obtain ⟨tailExtends, tailCached⟩ := ih step.1 step.2 tail tailRan tailClear
    refine ⟨headExtends.trans tailExtends, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with first | rest
    · obtain ⟨x, cached⟩ := headCached p first
      exact ⟨x, tailExtends p x cached⟩
    · exact tailCached p rest

theorem observed_terminal_clear {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (digest : DigestOnly p) (tape : List Row)
    (out : TapeObservation α) (run : out ∈ support (tapeObserve history p (SecAdvance.initial, tape)))
    (noCoverage : out.coverage.hit = false) (noAdvance : out.advanced = false)
    (base : Hash) (sk : SecretKey) (msg : Message) (wire : Bytes 2944) (log : GameLog)
    (read : let s := decodeSig wire
      reqHMsg s.ctrFts.toNat s.rand msg ∈ out.coverage.calls)
    (fresh : ¬ log.Contains msg wire)
    (attempt : ∀ m r, out.coverage.state.1.signed m = some r → ∃ e ∈ log, e.1 = m)
    (checks : let h := signedHash base sk out.coverage.state.1
      let s := decodeSig wire
      v3VerifyStructF h msg (v3KeygenF h sk) s = true ∧
        VerificationAuditAtWidth h sk msg s ∧
        BgsExposureAudit h (skSeedOf sk) history (decipher h msg s) s ∧
        ∀ e ∈ log, e.2 = (v3SignStructF h sk e.1).map encodeSig) : False := by
  obtain ⟨coherent, certified⟩ := tapeObserve_clear_cache history p digest (SecAdvance.initial, tape)
    SecAdvance.initial_coherent (initial_certified history) out run noCoverage
  obtain ⟨_, cached⟩ := tapeObserve_clear_calls history p (SecAdvance.initial, tape) out run noAdvance
  obtain ⟨value, readback⟩ := cached _ read
  obtain ⟨accepted, audit, exposure, logged⟩ := checks
  apply terminal_clear_atWidth base sk msg wire log out.coverage.state.1 history coherent certified
    accepted audit exposure fresh logged attempt
  let s := decodeSig wire
  let q := reqHMsg s.ctrFts.toNat s.rand msg
  change out.coverage.state.1.cache q = some ((signedHash base sk out.coverage.state.1) q)
  rw [signedHash_digest base sk out.coverage.state.1 q (tagOf_reqHMsg ..) value readback]
  exact readback

abbrev ObservedGame :=
  TapeObservation ((Option GameOutput × BlindGameState) × BindingState)

noncomputable def sampleObservedGame (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : V3Adversary) (Q : Nat) : ProbComp ObservedGame :=
  SecAdvance.sample LIFETIME >>= fun t =>
    tapeObserve (signingHistory t) (tapeBlindGame g hi a Q) (SecAdvance.initial, t)

theorem observedGame_coverage (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : V3Adversary) (Q : Nat) :
    Pr[fun z => z.coverage.hit = true | sampleObservedGame g hi a Q] ≤
      (Q : ENNReal) * BlindCore.risk := by
  have charged := tapeObserve_budgeted_coverage LIFETIME (Q - KEYGEN_CALLS) le_rfl
    (fun _ => tapeBlindGame g hi a Q) (fun tape z ran =>
      observe_blindGame_budget g hi (signingHistory tape) a Q (SecAdvance.initial, tape) z ran)
  exact charged.trans (mul_le_mul' (by exact_mod_cast Nat.sub_le Q KEYGEN_CALLS) le_rfl)

theorem advanceRate_digestTrace (qs : List Query) :
    ((digestTrace qs).map SecAdvance.advanceRate).sum = (qs.map SecAdvance.advanceRate).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases tag : tagOf q = 3
    · simpa only [digestTrace, List.filter_cons, beq_iff_eq, if_pos tag, List.map_cons,
        List.sum_cons] using congrArg (SecAdvance.advanceRate q + ·) ih
    · simpa only [digestTrace, List.filter_cons, beq_iff_eq, if_neg tag, List.map_cons,
        List.sum_cons, SecAdvance.advanceRate, zero_add] using ih

theorem observedGame_advance (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : V3Adversary) (Q : Nat) :
    Pr[fun z => z.advanced = true | sampleObservedGame g hi a Q] ≤
      expectedValue (sampleObservedGame g hi a Q)
        (fun z => (z.coverage.value.1.2.trace.map SecAdvance.advanceRate).sum) := by
  refine (tapeObserve_advance_bound (tapeBlindGame g hi a Q) signingHistory LIFETIME).trans_eq ?_
  apply expectedValue_congr_of_support
  intro z ran
  rw [mem_support_bind_iff] at ran
  obtain ⟨tape, _, ran⟩ := ran
  have trace := observe_blindGame_trace g hi (signingHistory tape) a Q (SecAdvance.initial, tape) z ran
  calc
    _ = (z.coverage.calls.reverse.map SecAdvance.advanceRate).sum := by rw [List.map_reverse, List.sum_reverse]
    _ = _ := by rw [trace, advanceRate_digestTrace]

abbrev ObservedWorld :=
  ObservedGame × BlindCore.Table Address × SecBlindGame.HighTable Address

noncomputable def sampleObservedWorld (a : V3Adversary) (Q : Nat) : ProbComp ObservedWorld := do
  let g ← $ᵗ BlindCore.Table Address
  let hi ← $ᵗ SecBlindGame.HighTable Address
  let out ← sampleObservedGame g hi a Q
  pure (out, g, hi)

noncomputable def observedWithKey (a : V3Adversary) (Q : Nat) : ProbComp (ObservedWorld × SecretKey) :=
  sampleObservedWorld a Q >>= fun out => (fun sk => (out, sk)) <$> ($ᵗ SecretKey)

def observedTrace (z : ObservedWorld × SecretKey) : List Query :=
  z.1.1.coverage.value.1.2.trace

def observedKey (z : ObservedWorld × SecretKey) : Prop :=
  ∃ q ∈ observedTrace z, Security.SecretRequest z.2 q

def observedAdvance (z : ObservedWorld × SecretKey) : Prop :=
  z.1.1.advanced = true

def observedCoverage (z : ObservedWorld × SecretKey) : Prop :=
  z.1.1.coverage.hit = true

theorem observedWithKey_budget (a : V3Adversary) (Q : Nat)
    (z : ObservedWorld × SecretKey) (run : z ∈ support (observedWithKey a Q)) :
    (observedTrace z).length ≤ Q - KEYGEN_CALLS := by
  rw [observedWithKey, mem_support_bind_iff] at run
  obtain ⟨world, draw, paired⟩ := run
  rw [support_map] at paired
  obtain ⟨_, _, rfl⟩ := paired
  simp only [sampleObservedWorld, mem_support_bind_iff, mem_support_pure_iff] at draw
  obtain ⟨g, _, hi, _, out, ran, rfl⟩ := draw
  rw [sampleObservedGame, mem_support_bind_iff] at ran
  obtain ⟨tape, _, ran⟩ := ran
  exact tapeBlindGame_budget g hi a Q out.coverage.value
    (tapeObserve_support_value (signingHistory tape) _ (SecAdvance.initial, tape) out ran)

theorem observedWithKey_forget (a : V3Adversary) (Q : Nat)
    (f : ObservedGame → ENNReal) :
    expectedValue (observedWithKey a Q) (fun z => f z.1.1) =
      expectedValue ($ᵗ BlindCore.Table Address) (fun g =>
        expectedValue ($ᵗ SecBlindGame.HighTable Address) (fun hi =>
          expectedValue (sampleObservedGame g hi a Q) f)) := by
  simp only [observedWithKey, sampleObservedWorld, map_eq_pure_bind, SecCoverage.mean_bind,
    SecCoverage.mean_pure, SecCoverage.mean_const]

theorem observedWorld_ideal_bound (a : V3Adversary) (residual : Finset Query) (Q : Nat)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (binding : ObservedWorld × SecretKey → Prop)
    (transfer : Pr[CutWin Won Q | plantedRun a residual] ≤
      Pr[fun z => ((observedKey z ∨ observedAdvance z) ∨ binding z) ∨ observedCoverage z |
        observedWithKey a Q])
    (charged : Pr[binding | observedWithKey a Q] ≤
      expectedValue (observedWithKey a Q) (fun z => ((observedTrace z).map Security.bindingRate).sum)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment Images.submission Security.entries a (addedQueries a residual)] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  classical
  refine planted_bound_of_monitor a residual Q enough small (observedWithKey a Q) observedTrace
    observedKey observedAdvance observedCoverage binding transfer (observedWithKey_budget a Q) ?_ ?_ charged ?_
  · let trace : ObservedWorld → List Query := fun z => z.1.coverage.value.1.2.trace
    refine (Security.key_trace_bound (sampleObservedWorld a Q) trace).trans_eq ?_
    simp only [observedWithKey, observedTrace, map_eq_pure_bind, SecCoverage.mean_bind,
      SecCoverage.mean_pure, SecCoverage.mean_const, trace]
  · unfold observedAdvance observedTrace
    rw [← SecCoverage.mean_indicator,
      observedWithKey_forget a Q (fun z => if z.advanced = true then 1 else 0),
      observedWithKey_forget a Q (fun z => (z.coverage.value.1.2.trace.map SecAdvance.advanceRate).sum)]
    apply expectedValue_mono
    intro g
    apply expectedValue_mono
    intro hi
    rw [SecCoverage.mean_indicator]
    exact observedGame_advance g hi a Q
  · unfold observedCoverage
    rw [← SecCoverage.mean_indicator,
      observedWithKey_forget a Q (fun z => if z.coverage.hit = true then 1 else 0)]
    refine (expectedValue_mono _ (fun g => ?_)).trans_eq (SecCoverage.mean_const _ _)
    refine (expectedValue_mono _ (fun hi => ?_)).trans_eq (SecCoverage.mean_const _ _)
    rw [SecCoverage.mean_indicator]
    exact observedGame_coverage g hi a Q

theorem observedWorld_ideal_bound_slack (a : V3Adversary) (residual : Finset Query)
    (Q slack : Nat) (hslack : 2 * slack + 1 ≤ KEYGEN_CALLS)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q + slack < 2 ^ 128)
    (binding : ObservedWorld × SecretKey → Prop)
    (transfer : Pr[CutWin Won (Q + slack) | plantedRun a residual] ≤
      Pr[fun z => ((observedKey z ∨ observedAdvance z) ∨ binding z) ∨ observedCoverage z |
        observedWithKey a (Q + slack)])
    (charged : Pr[binding | observedWithKey a (Q + slack)] ≤
      expectedValue (observedWithKey a (Q + slack)) (fun z => ((observedTrace z).map Security.bindingRate).sum)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q + slack |
      SecTransfer.idealExperiment Images.submission Security.entries a (addedQueries a residual)] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  classical
  refine planted_bound_of_monitor_slack a residual Q slack hslack enough small
    (observedWithKey a (Q + slack)) observedTrace
    observedKey observedAdvance observedCoverage binding transfer
    (observedWithKey_budget a (Q + slack)) ?_ ?_ charged ?_
  · let trace : ObservedWorld → List Query := fun z => z.1.coverage.value.1.2.trace
    refine (Security.key_trace_bound (sampleObservedWorld a (Q + slack)) trace).trans_eq ?_
    simp only [observedWithKey, observedTrace, map_eq_pure_bind, SecCoverage.mean_bind,
      SecCoverage.mean_pure, SecCoverage.mean_const, trace]
  · unfold observedAdvance observedTrace
    rw [← SecCoverage.mean_indicator,
      observedWithKey_forget a (Q + slack) (fun z => if z.advanced = true then 1 else 0),
      observedWithKey_forget a (Q + slack) (fun z => (z.coverage.value.1.2.trace.map SecAdvance.advanceRate).sum)]
    apply expectedValue_mono
    intro g
    apply expectedValue_mono
    intro hi
    rw [SecCoverage.mean_indicator]
    exact observedGame_advance g hi a (Q + slack)
  · unfold observedCoverage
    rw [← SecCoverage.mean_indicator,
      observedWithKey_forget a (Q + slack) (fun z => if z.coverage.hit = true then 1 else 0)]
    refine (expectedValue_mono _ (fun g => ?_)).trans_eq (SecCoverage.mean_const _ _)
    refine (expectedValue_mono _ (fun hi => ?_)).trans_eq (SecCoverage.mean_const _ _)
    rw [SecCoverage.mean_indicator]
    exact observedGame_coverage g hi a (Q + slack)

theorem security_of_observed_transfer (href : V3OutputRefines)
    (hcalls : V3CallsLowerBound)
    (monitor : ∀ (a : V3Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      ∃ (residual : Finset Query) (binding : ObservedWorld × SecretKey → Prop),
        Pr[CutWin Won Q | plantedRun a residual] ≤
          Pr[fun z => ((observedKey z ∨ observedAdvance z) ∨ binding z) ∨ observedCoverage z |
            observedWithKey a Q] ∧
        Pr[binding | observedWithKey a Q] ≤
          expectedValue (observedWithKey a Q) (fun z => ((observedTrace z).map Security.bindingRate).sum)) :
    Images.submission.Security := by
  apply v3_security_of_bounded_ideal href hcalls
  intro a Q enough small
  obtain ⟨residual, binding, transfer, charged⟩ := monitor a Q enough small
  exact ⟨addedQueries a residual, observedWorld_ideal_bound a residual Q enough small
    binding transfer charged⟩

theorem mem_drop_range {first step stop : Nat} (lower : first ≤ step)
    (upper : step < stop) : step ∈ (List.range stop).drop first := by
  have index : step - first < ((List.range stop).drop first).length := by
    rw [List.length_drop, List.length_range]
    omega
  apply List.mem_iff_getElem.mpr
  refine ⟨step - first, index, ?_⟩
  rw [List.getElem_drop, List.getElem_range]
  omega

theorem bgsOwnerOpens_guard (tree : BitVec 64) (ri ow lf depth : Nat)
    (steps : Nat → Nat) (step : Nat)
    (lower : bgsCAt ri depth - steps depth ≤ step) (upper : step ≤ bgsCAt ri depth) :
    guardAt ri ow lf step tree ∈ bgsOwnerOpens tree ri ow lf depth steps := by
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨step, mem_drop_range lower (by omega), rfl⟩

theorem bgsOwnerOpens_edge (tree : BitVec 64) (ri ow lf depth : Nat)
    (steps : Nat → Nat) (k : Nat) (level : k < depth) (step : Nat)
    (upper : step ≤ bgsCAt ri (depth - k - 1)) :
    edgeAt ri ow (depth - k - 1) (lf / 2 ^ k) step tree ∈ bgsOwnerOpens tree ri ow lf depth steps := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range.mpr level, ?_⟩
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨step, List.mem_range.mpr (by omega), rfl⟩

theorem bgsOwnerOpens_sibling (tree : BitVec 64) (ri ow lf depth : Nat)
    (steps : Nat → Nat) (k : Nat) (level : k < depth) (step : Nat)
    (lower : bgsCAt ri (depth - k - 1) - steps (depth - k - 1) ≤ step)
    (upper : step ≤ bgsCAt ri (depth - k - 1)) :
    edgeAt ri ow (depth - k - 1) ((lf / 2 ^ k) ^^^ 1) step tree ∈
      bgsOwnerOpens tree ri ow lf depth steps := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range.mpr level, ?_⟩
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨step, mem_drop_range lower (by omega), rfl⟩

theorem bgsOpens_round (d : HMsgDecoded) (ri : Fin 7) {a : Address}
    (member : a ∈ bgsOwnerOpens (bgsTree d) ri.val (roundOwner d ri) (d.leaves6 ri).val 6
      (fun j => unrankCw6 (d.cws6 ri) (Fin.ofNat 7 j))) :
    a ∈ bgsOpens d := by
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨ri, List.mem_finRange ri, member⟩

theorem bgsOpens_owner_zero (d : HMsgDecoded) :
    ownerAt 0 d.uIdx.val 0 0 (bgsTree d) ∈ bgsOpens d := by
  have opened := (bgsOpens_top_pair d 0).1
  change topAt 4 (d.uIdx.val / 1) (bgsTree d) ∈ bgsOpens d at opened
  rw [Nat.div_one] at opened
  exact opened

theorem bgsOpens_root_children (d : HMsgDecoded) (i : Fin 2) :
    edgeAt 0 d.uIdx.val 0 i.val (bgsCAt 0 0) (bgsTree d) ∈ bgsOpens d := by
  let lf := (d.leaves6 0).val
  let steps := fun j => unrankCw6 (d.cws6 0) (Fin.ofNat 7 j)
  have leaf : lf < 64 := (d.leaves6 0).isLt
  have same : i.val / 2 = (lf / 32) / 2 := by
    have idx := i.isLt
    omega
  apply bgsOpens_round d 0
  change edgeAt 0 d.uIdx.val 0 i.val (bgsCAt 0 0) (bgsTree d) ∈
    bgsOwnerOpens (bgsTree d) 0 d.uIdx.val lf 6 steps
  rcases position_in_pair i.val (lf / 32) same with active | sibling
  · rw [active]
    exact bgsOwnerOpens_edge (bgsTree d) 0 d.uIdx.val lf 6 steps 5 (by decide)
      (bgsCAt 0 0) le_rfl
  · rw [sibling]
    exact bgsOwnerOpens_sibling (bgsTree d) 0 d.uIdx.val lf 6 steps 5 (by decide)
      (bgsCAt 0 0) (Nat.sub_le _ _) le_rfl

end ShrincsGolfCandidate.V3.SecFinish
