import ShrincsGolfCandidate.V3.Security
import ShrincsGolfCandidate.V3.SecPlantedTransfer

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

abbrev V3OutputRefines : Prop := Security.V3OutputRefines
abbrev V3CallsLowerBound : Prop := Security.V3CallsLowerBound

/-- Transfer a budgeted bound for the ideal programs to the submitted images. -/
theorem v3_security_of_ideal_bound (href : V3OutputRefines) (hcalls : V3CallsLowerBound)
    (bound : ∀ (a : Adversary LongImages.submission.sizes) (Q : Nat), Spec.KEYGEN_CALLS ≤ Q →
      ∃ extra : Finset Query,
        Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
          SecTransfer.idealExperiment LongImages.submission Security.entries a extra] ≤
        (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    LongImages.submission.Security := by
  intro a Q _
  change Pr[fun r => r.1 = true ∧ r.2 ≤ Q | LongImages.submission.securityExperiment a] ≤ _
  by_cases enough : Spec.KEYGEN_CALLS ≤ Q
  · obtain ⟨extra, h⟩ := bound a Q enough
    exact (Security.experiment_dom href hcalls a extra Q).trans h
  · rw [Security.security_below_keygen href hcalls a Q (Nat.lt_of_not_ge enough)]
    exact zero_le

theorem v3_security_of_bounded_ideal (href : V3OutputRefines) (hcalls : V3CallsLowerBound)
    (bound : ∀ (a : Adversary LongImages.submission.sizes) (Q : Nat),
      Spec.KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      ∃ extra : Finset Query,
        Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
          SecTransfer.idealExperiment LongImages.submission Security.entries a extra] ≤
        (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    LongImages.submission.Security := by
  apply v3_security_of_ideal_bound href hcalls
  intro a Q enough
  by_cases small : Q < 2 ^ 127
  · exact bound a Q enough small
  · refine ⟨∅, probEvent_le_one.trans ?_⟩
    rw [SECURITY_BITS, div_eq_mul_inv]
    have h : (2 : ENNReal) ^ (127 : Nat) ≤ (Q : ENNReal) := by
      exact_mod_cast Nat.le_of_not_gt small
    have hn : (2 : ENNReal) ^ (127 : Nat) ≠ 0 := pow_ne_zero _ (by norm_num)
    have ht : (2 : ENNReal) ^ (127 : Nat) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    exact (ENNReal.mul_inv_cancel hn ht).ge.trans (mul_le_mul' h le_rfl)

/-! The public oracle circuit and the independent private seed coordinates. -/

def headerField (d : Address) (start width : Nat) : Nat :=
  (d.extractLsb' 0 64).toNat / 2 ^ start % 2 ^ width

def rankAtKind (field : Nat → Nat → Nat) (kind : Nat) : Nat :=
  let roundBase := (7 - field 8 4) * 256
  match kind with
  | 1 => roundBase + 1 + field 24 4
  | 2 => roundBase + 32
  | 3 => roundBase + 33 + (5 - field 18 3) * 32 + field 28 4
  | 4 => roundBase + 32 + (6 - field 18 3) * 32
  | 5 => 2048 + (4 - field 8 4)
  | 6 => 2100 + field 32 8
  | 7 => 2400
  | 8 => 2400 + field 12 4
  | _ => 0

def labelRank (d : Address) : Nat :=
  if headerField d 0 2 ≠ 0 then 0 else rankAtKind (headerField d) (headerField d 2 6)

/-- Omit layouts with an out-of-range dependency. In particular, adversarial
    metadata may wrap around a field even though the honest circuit never does. -/
noncomputable def decode (q : Query) : Option (Frame Address) := by
  classical
  exact (SecBlindGame.decodeFrame q).filter fun f =>
    decide (q.1 < 6 ∧ ∀ p ∈ f.inputs, labelRank p.1 < labelRank f.site)

theorem decode_iff {q : Query} {f : Frame Address} :
    decode q = some f ↔ SecBlindGame.decodeFrame q = some f ∧
      q.1 < 6 ∧ ∀ p ∈ f.inputs, labelRank p.1 < labelRank f.site := by
  simp [decode, Option.filter_eq_some_iff]

def lowHalf (words : Words Address) : BlindCore.Table Address :=
  fun d => (words d).extractLsb' 0 129

def highHalf (words : Words Address) : SecBlindGame.HighTable Address :=
  fun d => (words d).extractLsb' 129 127

def seedTag (d : Address) : Bool := headerField d 0 2 == 1

def labels (seedLow : BlindCore.Table Address) (words : Words Address) :
    BlindCore.Table Address := fun d => if seedTag d then seedLow d else lowHalf words d

open private decodeFrame_some word Layout.frame from ShrincsGolfCandidate.V3.SecBlindGame in
theorem decoded_public {q : Query} {f : Frame Address} (h : decode q = some f) :
    tagOf q = 0 ∧ seedTag f.site = false := by
  have hd := (decode_iff.mp h).1
  have tag : tagOf q = 0 := by
    by_contra ht
    rw [SecBlindGame.decodeFrame_nonpublic ht] at hd
    cases hd
  obtain ⟨lay, _, _, rfl⟩ := decodeFrame_some hd
  have field : headerField (address (word0Of q) (word q 1)) 0 2 = tagOf q := by
    simp [headerField, tagOf, address,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64)]
  simp [seedTag, Layout.frame, field, tag]

theorem decoderLaw (E : Finset Query) (seedLow : BlindCore.Table Address) :
    SecFinalTransfer.DecoderLaw E decode labelRank (labels seedLow) where
  causal := by
    intro g g' q frame dec lower
    have eq (p : Address × BlindCore.Label) (mem : p ∈ frame.inputs) :
        labels seedLow g p.1 = labels seedLow g' p.1 := by
      simp only [labels, lowHalf, lower p.1 ((decode_iff.mp dec).2.2 p mem)]
    constructor <;> intro hit p hp
    · rw [← eq p hp]
      exact hit p hp
    · rw [eq p hp]
      exact hit p hp
  unique := by
    intro g q r f f' hq hr same h h'
    exact Subtype.ext (SecBlindGame.decodeFrame_unique (labels seedLow g) q r f f'
      (decode_iff.mp hq).1 (decode_iff.mp hr).1 same h h')

noncomputable def publicCircuit (E : Finset Query) (seedLow : BlindCore.Table Address) :
    Circuit Address E := SecFinalTransfer.circuitOfDecoder E decode labelRank
      (labels seedLow) (decoderLaw E seedLow)

theorem splitWord (x : BitVec 256) :
    x.extractLsb' 129 127 ++ x.extractLsb' 0 129 = x :=
  (BlindCore.splitAnswer.left_inv x)

theorem publicReference_eq (E : Finset Query) (all : structuredQueries ⊆ E)
    (seedLow : BlindCore.Table Address) (g : Words Address) (ordinary : Words E) :
    SecBlindGame.reference decode (labels seedLow g) (highHalf g) (SecTransfer.extend E ∅ ordinary) =
      SecTransfer.extend E ∅ ((publicCircuit E seedLow).overlay g ordinary) := by
  apply SecFinalTransfer.referenceHash_eq_programmed
  · intro q outside
    cases h : decode q with
    | none => rfl
    | some f => exact (outside (all ((SecPlanting.mem_structuredQueries q).mpr (decode_iff.mp h).2.1))).elim
  · exact SecFinalTransfer.circuitOfDecoder_lookup E decode labelRank
      (labels seedLow) (decoderLaw E seedLow) g
  · intro q i frame read dec
    have hi := SecFinalTransfer.circuitOfDecoder_output E decode labelRank
      (labels seedLow) (decoderLaw E seedLow) g q i frame read dec
    subst i
    simp only [labels, (decoded_public dec).2, Bool.false_eq_true, if_false, highHalf, lowHalf]
    exact (splitWord (g frame.site)).symm

theorem publicPlanting {α : Type} (E : Finset Query) (all : structuredQueries ⊆ E)
    (seedLow : BlindCore.Table Address) (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun base => run (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let g ← $ᵗ Words Address
        let base ← $ᵗ Words E
        run (SecBlindGame.reference decode (labels seedLow g) (highHalf g)
          (SecTransfer.extend E ∅ base)))] := by
  simp_rw [publicReference_eq E all]
  exact (publicCircuit E seedLow).overlay_draw_bind _

@[local simp] private theorem field_at (hdr tree : BitVec 64) (start width : Nat) :
    headerField (address hdr tree) start width = hdr.toNat / 2 ^ start % 2 ^ width := by
  simp [headerField, address, BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64)]

theorem guardRank (ri ow lf st : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsGuard ri ow lf st) tree) = (7 - ri % 16) * 256 + 1 + st % 16 := by
  have small : 4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) + 2 ^ 24 * (st % 16) < 2 ^ 48 := by omega
  have bound : 4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) + 2 ^ 24 * (st % 16) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0BgsGuard, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split <;> rename_i h
  · clear bound
    omega
  · have kind : (4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) +
          2 ^ 24 * (st % 16)) / 2 ^ 2 % 2 ^ 6 = 1 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    clear bound
    omega

theorem leafRank (ri ow lf : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsLeaf ri ow lf) tree) = (7 - ri % 16) * 256 + 32 := by
  have small : 8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) < 2 ^ 48 := by omega
  have bound : 8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0BgsLeaf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (8 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (lf % 64)) / 2 ^ 2 % 2 ^ 6 = 2 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    clear bound
    omega

theorem edgeRank (ri ow d idx st : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsEdge ri ow d idx st) tree) =
      (7 - ri % 16) * 256 + 33 + (5 - d % 8) * 32 + st % 16 := by
  have small : 12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (idx % 128) + 2 ^ 28 * (st % 16) < 2 ^ 48 := by omega
  have bound : 12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (idx % 128) + 2 ^ 28 * (st % 16) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0BgsEdge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) +
        2 ^ 21 * (idx % 128) + 2 ^ 28 * (st % 16)) / 2 ^ 2 % 2 ^ 6 = 3 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    clear bound
    omega

theorem mergeRank (ri ow d p : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsMerge ri ow d p) tree) =
      (7 - ri % 16) * 256 + 32 + (6 - d % 8) * 32 := by
  have small : 16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64) < 2 ^ 48 := by omega
  have bound : 16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0BgsMerge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) +
        2 ^ 21 * (p % 64)) / 2 ^ 2 % 2 ^ 6 = 4 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    clear bound
    omega

theorem topRank (lvl p : Nat) (tree : BitVec 64) :
    labelRank (address (w0BgsTopMerge lvl p) tree) = 2048 + (4 - lvl % 16) := by
  have small : 20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64) < 2 ^ 48 := by omega
  have bound : 20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0BgsTopMerge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)) / 2 ^ 2 % 2 ^ 6 = 5 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    clear bound
    omega

theorem wotsRank (l lf c st : Nat) (tree : BitVec 64) :
    labelRank (address (w0WotsStep l lf c st) tree) = 2100 + st % 256 := by
  have small : 24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) + 2 ^ 32 * (st % 256) < 2 ^ 48 := by omega
  have bound : 24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) + 2 ^ 32 * (st % 256) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0WotsStep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (24 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (c % 256) +
        2 ^ 32 * (st % 256)) / 2 ^ 2 % 2 ^ 6 = 6 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    clear bound
    omega

theorem compressRank (l lf : Nat) (tree : BitVec 64) :
    labelRank (address (w0WotsCompress l lf) tree) = 2400 := by
  have small : 28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) < 2 ^ 48 := by omega
  have bound : 28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0WotsCompress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (28 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (lf % 4096)) / 2 ^ 2 % 2 ^ 6 = 7 := by omega
    rw [kind]
    rfl

theorem xmssRank (l ht p : Nat) (tree : BitVec 64) :
    labelRank (address (w0XmssNode l ht p) tree) = 2400 + ht % 16 := by
  have small : 32 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096) < 2 ^ 48 := by omega
  have bound : 32 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096) < 2 ^ 64 :=
    small.trans (by decide)
  simp only [labelRank, field_at, w0XmssNode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  split
  · clear bound
    omega
  · have kind : (32 + 2 ^ 8 * (l % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)) / 2 ^ 2 % 2 ^ 6 = 8 := by omega
    rw [kind]
    simp only [rankAtKind, field_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega

def seedHeader (i : Address) : BitVec 64 := i.extractLsb' 0 64

def seedWire (sk : SecretKey) (i : Address) : Query :=
  qBlock1 (seedHeader i) (i.extractLsb' 64 64) (skSeedOf sk).1 (skSeedOf sk).2 0#64 0#64 0#64 0#64

theorem seedWire_injective (sk : SecretKey) : Function.Injective (seedWire sk) := by
  intro i j eq
  have words := SecCodec.qBlock1_words eq
  apply (BlindCore.splitWord 64 64).injective
  change (i.extractLsb' 0 64, i.extractLsb' 64 64) =
    (j.extractLsb' 0 64, j.extractLsb' 64 64)
  exact Prod.ext words.1 words.2.1

theorem seedWire_tag (sk : SecretKey) (i : Address) :
    tagOf (seedWire sk i) = (seedHeader i).toNat % 4 := by
  simp only [tagOf, seedWire, word0Of_qBlock1]

noncomputable def seedCircuit (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) : Circuit Address E := by
  classical
  refine ⟨fun _ => 0, fun _ i => if (seedHeader i).toNat % 4 = 1 then
    some ⟨seedWire sk i, all ((SecPlanting.mem_structuredQueries _).mpr (show 0 < 6 by decide))⟩
    else none, fun _ _ _ _ => rfl, ?_⟩
  intro _ _ i j q hi hj
  split at hi <;> split at hj <;> try contradiction
  exact seedWire_injective sk (congrArg Subtype.val ((Option.some.inj hi).trans (Option.some.inj hj).symm))

theorem seedCircuit_request (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : Words Address) {i : Address} {q : E}
    (h : (seedCircuit E all sk).request seeds i = some q) :
    seedWire sk i = q.val ∧ tagOf q.val = 1 := by
  dsimp only [seedCircuit] at h
  split at h
  next tag =>
    have he := congrArg Subtype.val (Option.some.inj h)
    exact ⟨he, by rw [← he, seedWire_tag, tag]⟩
  next => cases h

theorem seedCircuit_read (E : Finset Query) (all : structuredQueries ⊆ E) (sk : SecretKey)
    (seeds : Words Address) (base : Words E) (i : Address) (tag : (seedHeader i).toNat % 4 = 1) :
    SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base) (seedWire sk i) = seeds i := by
  let q : E := ⟨seedWire sk i, all ((SecPlanting.mem_structuredQueries _).mpr (show 0 < 6 by decide))⟩
  change SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base) q.val = seeds i
  apply Circuit.extend_at
  simp only [seedCircuit, if_pos tag, q]

noncomputable def seededReference (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E) : Hash :=
  SecBlindGame.reference decode (labels (lowHalf seeds) g) (highHalf g)
    (SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base))

theorem seedPlanting {α : Type} (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun base => run (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let seeds ← $ᵗ Words Address
        let g ← $ᵗ Words Address
        let base ← $ᵗ Words E
        run (seededReference E all sk seeds g base))] := by
  let S := seedCircuit E all sk
  rw [S.overlay_draw_bind (fun base => run (SecTransfer.extend E ∅ base))]
  apply evalSPMF_bind_congr' _
  intro seeds
  let C := publicCircuit E (lowHalf seeds)
  rw [C.overlay_draw_bind (fun base => run (SecTransfer.extend E ∅ (S.overlay seeds base)))]
  apply evalSPMF_bind_congr' _
  intro rows
  apply evalSPMF_bind_congr' _
  intro base
  have disjoint (i j q) (plant : C.request rows i = some q) (seed : S.request seeds j = some q) : False := by
    obtain ⟨f, decoded, _⟩ :=
      (SecFinalTransfer.circuitOfDecoder_lookup E _ _ _ (decoderLaw E (lowHalf seeds)) rows q).mp ⟨i, plant⟩
    have ht := (decoded_public decoded).1
    rw [(seedCircuit_request E all sk seeds seed).2] at ht
    cases ht
  rw [C.overlay_comm S rows seeds base disjoint]
  rw [seededReference, publicReference_eq E all]

theorem smallBgsCapacity (ri d : Nat) (hd : d ≤ bgsDepth ri) :
    0 < bgsCAt ri d ∧ bgsCAt ri d < 16 := by
  by_cases last : ri = 7
  · subst ri
    change d ≤ 5 at hd
    interval_cases d <;> decide
  · have d6 : d ≤ 6 := by simpa only [bgsDepth, if_neg last] using hd
    interval_cases d <;> simp [bgsCAt, last, bgsC6]

theorem seedBgsRank (ri ow lf : Nat) (tree : BitVec 64) :
    labelRank (address (w0PrfBgs ri ow lf) tree) = 0 := by
  have tag := tagOf_reqPrfBgs ri ow lf tree (0#64, 0#64)
  simp only [tagOf, reqPrfBgs, word0Of_qBlock1] at tag
  simp [labelRank, field_at, tag]

theorem seedWotsRank (l lf c : Nat) (tree : BitVec 64) :
    labelRank (address (w0PrfWots l lf c) tree) = 0 := by
  have tag := tagOf_reqPrfWots l lf c tree (0#64, 0#64)
  simp only [tagOf, reqPrfWots, word0Of_qBlock1] at tag
  simp [labelRank, field_at, tag]

theorem decodeGuard (ri ow lf st : Nat) (hri : ri < 8) (how : ow < 64)
    (hlf : lf < 64) (hst : st < 16) (tree : BitVec 64) (x : Node129) :
    decode (reqBgsGuard ri ow lf st tree x) = some
      ⟨address (w0BgsGuard ri ow lf st) tree, [(guardAt ri ow lf st tree, .inr (encodeNode129 x))]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsGuard ri ow lf st (by omega) how hlf hst tree x,
    by change 0 < 6; decide, ?_⟩
  intro p mem
  simp only [List.mem_singleton] at mem
  subst p
  simp only [guardRank, guardAt, Nat.mod_eq_of_lt (show ri < 16 by omega), Nat.mod_eq_of_lt hst]
  split
  · rw [seedBgsRank]
    omega
  · rw [guardRank, Nat.mod_eq_of_lt (show ri < 16 by omega), Nat.mod_eq_of_lt (show st - 1 < 16 by omega)]
    omega

open private leafInputs from ShrincsGolfCandidate.V3.SecBlindGame in
theorem decodeLeaf (ri ow lf : Nat) (hri : ri < 8) (how : ow < 64) (hlf : lf < 64)
    (tree : BitVec 64) (x y : Node129) (valid : ri < 7 ∨ y = (0#64, 0#64, 0#1)) :
    decode (reqBgsLeaf ri ow lf tree x y) = some
      ⟨address (w0BgsLeaf ri ow lf) tree, leafInputs ri ow lf tree x y⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsLeaf ri ow lf (by omega) how hlf tree x y valid,
    by change 0 < 6; decide, ?_⟩
  intro p mem
  have hr : ri < 16 := by omega
  simp only [leafInputs, List.mem_cons] at mem
  rcases mem with rfl | mem
  · have cap := smallBgsCapacity ri (bgsDepth ri) le_rfl
    simp only [guardAt, Nat.ne_of_gt cap.1, if_false, guardRank, leafRank, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt (show bgsCAt ri (bgsDepth ri) - 1 < 16 by omega)]
    omega
  · split at mem
    next h =>
      simp only [List.mem_singleton] at mem
      subst p
      have nonzero : 0 ≠ bgsDepth (ri + 1) := by unfold bgsDepth; split <;> decide
      simp only [ownerAt, nonzero, if_false, mergeRank, leafRank,
        Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show ri + 1 < 16 by omega)]
      omega
    next => simp at mem

theorem decodeEdge (ri ow d idx st : Nat) (hri : ri < 8) (how : ow < 64) (hd : d < 6)
    (hidx : idx < 128) (hst : st < 16) (tree : BitVec 64) (x : Node129) :
    decode (reqBgsEdge ri ow d idx st tree x) = some
      ⟨address (w0BgsEdge ri ow d idx st) tree, [(edgeAt ri ow d idx st tree, .inr (encodeNode129 x))]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsEdge ri ow d idx st (by omega) how (by omega) hidx hst tree x,
    by change 0 < 6; decide, ?_⟩
  intro p mem
  simp only [List.mem_singleton] at mem
  subst p
  have hr : ri < 16 := by omega
  have h8 : d < 8 := by omega
  simp only [edgeAt, edgeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hst]
  split
  · unfold ownerAt
    split
    · rw [leafRank, Nat.mod_eq_of_lt hr]
      omega
    · rw [mergeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show d + 1 < 8 by omega)]
      omega
  · rw [edgeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt (show st - 1 < 16 by omega)]
    omega

open private mergeInputs from ShrincsGolfCandidate.V3.SecBlindGame in
theorem decodeMerge (ri ow d p : Nat) (hri : ri < 8) (how : ow < 64) (hd : d < bgsDepth ri)
    (hp : p < 64) (tree : BitVec 64) (x y : Node129) :
    decode (reqBgsMerge ri ow d p tree x y) = some
      ⟨address (w0BgsMerge ri ow d p) tree, mergeInputs ri ow d p tree x y⟩ := by
  have depth : bgsDepth ri ≤ 6 := by unfold bgsDepth; split <;> decide
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsMerge ri ow d p (by omega) how (by omega) hp hd tree x y,
    by change 0 < 6; decide, ?_⟩
  have cap := smallBgsCapacity ri d (Nat.le_of_lt hd)
  have hn : bgsCAt ri d ≠ 0 := by omega
  have hr : ri < 16 := by omega
  have h8 : d < 8 := by omega
  have st : bgsCAt ri d - 1 < 16 := by omega
  intro a mem
  simp only [mergeInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    simp only [edgeAt, hn, if_false, edgeRank, mergeRank, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt st] <;> omega

theorem decodeTop (lvl p : Nat) (hlvl : lvl < 4) (hp : p < 2 ^ lvl)
    (tree : BitVec 64) (x y : Node) :
    decode (reqBgsTopMerge lvl p tree x y) = some
      ⟨address (w0BgsTopMerge lvl p) tree, [(topAt (lvl + 1) (2 * p) tree, .inl (encodeNode x)),
        (topAt (lvl + 1) (2 * p + 1) tree, .inl (encodeNode y))]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_bgsTopMerge lvl p hlvl hp tree x y, by change 0 < 6; decide, ?_⟩
  have hl : lvl < 16 := by omega
  have hn : lvl + 1 < 16 := by omega
  have lower (i : Nat) : labelRank (topAt (lvl + 1) i tree) < labelRank (address (w0BgsTopMerge lvl p) tree) := by
    rw [topRank, Nat.mod_eq_of_lt hl, topAt]
    split
    · simp [ownerAt, mergeRank, bgsDepth]
      omega
    · rw [topRank, Nat.mod_eq_of_lt hn]
      omega
  intro p mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact lower _

theorem decodeWots (l lf c st : Nat) (hl : l < 16) (hlf : lf < 4096)
    (hc : c < 256) (hst : st < 256) (tree : BitVec 64) (x : Node129) :
    decode (reqWotsStep l lf c st tree x) = some
      ⟨address (w0WotsStep l lf c st) tree, [(chainAt l lf c st tree, .inr (encodeNode129 x))]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_wotsStep l lf c st hl hlf hc hst tree x, by change 0 < 6; decide, ?_⟩
  intro p mem
  simp only [List.mem_singleton] at mem
  subst p
  rw [wotsRank, Nat.mod_eq_of_lt hst, chainAt]
  split
  · rw [seedWotsRank]
    omega
  · rw [wotsRank, Nat.mod_eq_of_lt (show st - 1 < 256 by omega)]
    omega

theorem decodeXmss (l ht p : Nat) (hl : l < 16) (hht : ht < 16) (hp : p < 4096)
    (valid : SecBlindGame.ValidXmssMerge l ht p) (tree : BitVec 64) (x y : Node) :
    decode (reqXmssNode l ht p tree x y) = some
      ⟨address (w0XmssNode l ht p) tree, [(xmssAt l (ht - 1) (2 * p) tree, .inl (encodeNode x)),
        (xmssAt l (ht - 1) (2 * p + 1) tree, .inl (encodeNode y))]⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_xmssNode l ht p hl hht hp valid tree x y, by change 0 < 6; decide, ?_⟩
  have nonzero : ht ≠ 0 := by
    unfold SecBlindGame.ValidXmssMerge at valid
    split at valid
    · exact Nat.ne_of_gt valid.1
    · exact valid.elim
  have lower (i : Nat) : labelRank (xmssAt l (ht - 1) i tree) < labelRank (address (w0XmssNode l ht p) tree) := by
    rw [xmssRank, Nat.mod_eq_of_lt hht, xmssAt]
    split
    · rw [compressRank]
      omega
    · split
      · rename_i promoted
        rw [xmssRank]
        have := promoted.2.1
        omega
      · rw [xmssRank, Nat.mod_eq_of_lt (show ht - 1 < 16 by omega)]
        omega
  intro a mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact lower _

theorem decodeCompress (l : Fin 4) (lf : Nat) (hlf : lf < 4096) (tree : BitVec 64)
    (xs : Fin (htL l) → Node129) :
    decode (reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree xs) = some
      ⟨address (w0WotsCompress l.val lf) tree, (List.finRange (htL l)).map fun i =>
        (chainAt l.val lf i.val (htW l - 1) tree, .inr (encodeNode129 (xs i)))⟩ := by
  refine decode_iff.mpr ⟨SecBlindGame.decode_wotsCompress l lf hlf tree xs,
    by change 5 < 6; decide, ?_⟩
  intro p mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  rw [compressRank, chainAt]
  split
  · rw [seedWotsRank]
    decide
  · rw [wotsRank]
    have hn : (htW l - 1 - 1) % 256 < 256 := Nat.mod_lt _ (by decide)
    omega

theorem publicAnswer (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    {q : Query} {f : Frame Address} (decoded : decode q = some f)
    (matched : f.Matches (labels (lowHalf seeds) g)) :
    encodeNode129 (loNode129 (seededReference E all sk seeds g base q)) =
      labels (lowHalf seeds) g f.site := by
  simp only [seededReference, SecBlindGame.reference, decoded, if_pos matched,
    encodeNode129_loNode129]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 129 ≤ 129),
    BitVec.extractLsb'_eq_self]

theorem prfWots_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (lf c : Nat) (tree : BitVec 64) :
    let h := seededReference E all sk seeds g base
    encodeNode129 (wotsSkF h (skSeedOf sk) l tree lf c) =
      labels (lowHalf seeds) g (chainAt l.val lf c 0 tree) := by
  let d := address (w0PrfWots l.val lf c) tree
  let q := reqPrfWots l.val lf c tree (skSeedOf sk)
  have no : tagOf q ≠ 0 := by rw [show tagOf q = 1 from tagOf_reqPrfWots ..]; decide
  have wire : seedWire sk d = q := by
    simp only [seedWire, d, seedHeader, address, q, reqPrfWots,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
      BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
      Nat.sub_self, BitVec.extractLsb'_eq_self]
  have tag : (seedHeader d).toNat % 4 = 1 := by
    rw [← seedWire_tag sk, wire]
    exact tagOf_reqPrfWots ..
  have seed : seedTag d = true := by
    have field : headerField d 0 2 = (seedHeader d).toNat % 4 := by
      change (seedHeader d).toNat / 1 % 4 = _
      rw [Nat.div_one]
    rw [seedTag, field, tag]
    decide
  have unframed : decode q = none := by simp only [decode, SecBlindGame.decodeFrame_nonpublic no, Option.filter_none]
  change encodeNode129 (loNode129 (seededReference E all sk seeds g base q)) =
    labels (lowHalf seeds) g d
  rw [seededReference, SecBlindGame.reference, unframed, encodeNode129_loNode129,
    ← wire, seedCircuit_read E all sk seeds base d tag]
  simp only [labels, seed, if_true, lowHalf]

theorem wots_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (lf c : Nat) (tree : BitVec 64) (hlf : lf < 4096) (hc : c < 256)
    (n : Nat) (hn : n ≤ 256) :
    let h := seededReference E all sk seeds g base
    encodeNode129 (wotsChainF h l lf c tree (wotsSkF h (skSeedOf sk) l tree lf c) 0 n) =
      labels (lowHalf seeds) g (chainAt l.val lf c n tree) := by
  let h := seededReference E all sk seeds g base
  induction n with
  | zero => exact prfWots_planted E all sk seeds g base l lf c tree
  | succ n ih =>
    let x := wotsChainF h l lf c tree (wotsSkF h (skSeedOf sk) l tree lf c) 0 n
    let d := address (w0WotsStep l.val lf c n) tree
    let inp := chainAt l.val lf c n tree
    let q := reqWotsStep l.val lf c n tree x
    have read : decode q = some ⟨d, [(inp, .inr (encodeNode129 x))]⟩ :=
      decodeWots l.val lf c n (l.isLt.trans (by decide)) hlf hc (by omega) tree x
    have known : (Frame.mk d [(inp, .inr (encodeNode129 x))]).Matches (labels (lowHalf seeds) g) := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst p
      exact (ih (by omega)).symm
    have label := publicAnswer E all sk seeds g base read known
    change encodeNode129 (wotsChainF h l lf c tree (wotsSkF h (skSeedOf sk) l tree lf c) 0 (n + 1)) = _
    rw [← wotsChainF_add, Nat.zero_add]
    exact label

theorem wots_leaf_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (hlf : lf < 4096) :
    let h := seededReference E all sk seeds g base
    encodeNode (wotsLeafRootF h (skSeedOf sk) l tree lf) =
      (labels (lowHalf seeds) g (xmssAt l.val 0 lf tree)).extractLsb' 0 128 := by
  let h := seededReference E all sk seeds g base
  let ends (i : Fin (htL l)) :=
    wotsChainF h l lf i.val tree (wotsSkF h (skSeedOf sk) l tree lf i.val) 0 (htW l - 1)
  let q := reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree ends
  let d := address (w0WotsCompress l.val lf) tree
  let f : Frame Address := ⟨d, (List.finRange (htL l)).map fun i =>
    (chainAt l.val lf i.val (htW l - 1) tree, .inr (encodeNode129 (ends i)))⟩
  have read : decode q = some f := decodeCompress l lf hlf tree ends
  have known : f.Matches (labels (lowHalf seeds) g) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (wots_planted E all sk seeds g base l lf i.val tree hlf
      (i.isLt.trans_le ((htL_le_22 l).trans (by decide)))
      (htW l - 1) (by fin_cases l <;> decide)).symm
  have eq := congrArg (fun v : BitVec 129 => v.extractLsb' 0 128)
    (publicAnswer E all sk seeds g base read known)
  change encodeNode (loNode (h q)) = (labels (lowHalf seeds) g d).extractLsb' 0 128
  exact (encodeNode129_low (loNode129 (h q))).symm.trans eq

theorem xmss_count_le (n k : Nat) : xmssLevelCount n k ≤ n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssLevelCount_succ_right]
    omega

theorem xmss_only_promotion (l : Fin 4) (k p : Nat) (hk : k < htH l)
    (hp : p < xmssLevelCount (htN l) (k + 1))
    (missing : ¬2 * p + 1 < xmssLevelCount (htN l) k) :
    l.val = 3 ∧ k = 7 ∧ p = 1 := by
  fin_cases l
  · have small : k < 9 := hk
    interval_cases k <;> norm_num [htN, xmssLevelCount] at hp missing <;> omega
  · have small : k < 10 := hk
    interval_cases k <;> norm_num [htN, xmssLevelCount] at hp missing <;> omega
  · have small : k < 9 := hk
    interval_cases k <;> norm_num [htN, xmssLevelCount] at hp missing <;> omega
  · have small : k < 9 := hk
    interval_cases k <;> norm_num [htN, xmssLevelCount] at hp missing ⊢ <;> omega

theorem xmss_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (l : Fin 4) (tree : BitVec 64) (k p : Nat) (hk : k ≤ htH l)
    (hp : p < xmssLevelCount (htN l) k) :
    let h := seededReference E all sk seeds g base
    encodeNode (xmssNodeF h (skSeedOf sk) l tree k p) =
      (labels (lowHalf seeds) g (xmssAt l.val k p tree)).extractLsb' 0 128 := by
  let h := seededReference E all sk seeds g base
  let canon := xmssNodeF h (skSeedOf sk) l tree
  let label := labels (lowHalf seeds) g
  have height : htH l ≤ 10 := by fin_cases l <;> decide
  have nodes : htN l ≤ 1024 := by fin_cases l <;> decide
  induction k generalizing p with
  | zero =>
    exact wots_leaf_planted E all sk seeds g base l p tree (hp.trans_le (nodes.trans (by decide)))
  | succ k ih =>
    by_cases pair : 2 * p + 1 < xmssLevelCount (htN l) k
    · have ordinary : ¬(l.val = 3 ∧ k + 1 = 8 ∧ p = 1) := by
        rintro ⟨hl, ht, rfl⟩
        have eq : l = 3 := Fin.ext hl
        have kt : k = 7 := by omega
        subst l
        subst k
        exact (by decide : ¬ 2 * 1 + 1 < xmssLevelCount (htN 3) 7) pair
      have valid : SecBlindGame.ValidXmssMerge l.val (k + 1) p := by
        simpa only [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta, Nat.add_sub_cancel]
          using (show 0 < k + 1 ∧ k + 1 ≤ htH l ∧
            2 * p + 1 < xmssLevelCount (htN l) k from ⟨by omega, hk, pair⟩)
      let x := canon k (2 * p)
      let y := canon k (2 * p + 1)
      let req := reqXmssNode l.val (k + 1) p tree x y
      let d := address (w0XmssNode l.val (k + 1) p) tree
      let f : Frame Address := ⟨d, [(xmssAt l.val k (2 * p) tree, .inl (encodeNode x)),
        (xmssAt l.val k (2 * p + 1) tree, .inl (encodeNode y))]⟩
      have pSmall : p < 4096 := hp.trans_le ((xmss_count_le _ _).trans (nodes.trans (by decide)))
      have read : decode req = some f := by
        simpa only [Nat.add_sub_cancel] using
          decodeXmss l.val (k + 1) p (l.isLt.trans (by decide)) (by omega) pSmall valid tree x y
      have known : f.Matches label := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (ih _ (by omega) (by omega)).symm
        · obtain rfl := List.mem_singleton.mp ha
          exact (ih _ (by omega) pair).symm
      have eq := congrArg (fun v : BitVec 129 => v.extractLsb' 0 128)
        (publicAnswer E all sk seeds g base read known)
      change encodeNode (xmssNodeF h (skSeedOf sk) l tree (k + 1) p) = _
      rw [xmssNodeF, if_pos pair, xmssAt, if_neg (Nat.succ_ne_zero k), if_neg ordinary]
      exact (encodeNode129_low (loNode129 (h req))).symm.trans eq
    · obtain ⟨hl, hk', hp'⟩ := xmss_only_promotion l k p (by omega) hp pair
      have eq : l = 3 := Fin.ext hl
      subst k
      subst p
      subst l
      change encodeNode (xmssNodeF h (skSeedOf sk) 3 tree 8 1) = _
      rw [xmssNodeF, if_neg (by decide)]
      exact ih 2 (by decide) (by decide)

theorem keygen_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E) :
    v3KeygenF (seededReference E all sk seeds g base) sk =
      (labels (lowHalf seeds) g (xmssAt 3 (htH 3) 0 (0#64))).extractLsb' 0 128 := by
  exact xmss_planted E all sk seeds g base 3 (0#64) (htH 3) 0 le_rfl (by decide)

theorem prfBgs_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow lf : Nat) (tree : BitVec 64) :
    let h := seededReference E all sk seeds g base
    encodeNode129 (bgsSkLeafF h (skSeedOf sk) tree ri ow lf) =
      labels (lowHalf seeds) g (guardAt ri ow lf 0 tree) := by
  let d := address (w0PrfBgs ri ow lf) tree
  let q := reqPrfBgs ri ow lf tree (skSeedOf sk)
  have no : tagOf q ≠ 0 := by rw [show tagOf q = 1 from tagOf_reqPrfBgs ..]; decide
  have wire : seedWire sk d = q := by
    simp only [seedWire, d, seedHeader, address, q, reqPrfBgs,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 64),
      BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
      Nat.sub_self, BitVec.extractLsb'_eq_self]
  have tag : (seedHeader d).toNat % 4 = 1 := by
    rw [← seedWire_tag sk, wire]
    exact tagOf_reqPrfBgs ..
  have seed : seedTag d = true := by
    have field : headerField d 0 2 = (seedHeader d).toNat % 4 := by
      change (seedHeader d).toNat / 1 % 4 = _
      rw [Nat.div_one]
    rw [seedTag, field, tag]
    decide
  have unframed : decode q = none := by simp only [decode, SecBlindGame.decodeFrame_nonpublic no, Option.filter_none]
  change encodeNode129 (loNode129 (seededReference E all sk seeds g base q)) =
    labels (lowHalf seeds) g d
  rw [seededReference, SecBlindGame.reference, unframed, encodeNode129_loNode129,
    ← wire, seedCircuit_read E all sk seeds base d tag]
  simp only [labels, seed, if_true, lowHalf]

theorem guard_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow lf : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64) (hlf : lf < 64)
    (n : Nat) (hn : n ≤ 16) :
    let h := seededReference E all sk seeds g base
    encodeNode129 (bgsGuardChainF h ri ow lf tree (bgsSkLeafF h (skSeedOf sk) tree ri ow lf) 0 n) =
      labels (lowHalf seeds) g (guardAt ri ow lf n tree) := by
  let h := seededReference E all sk seeds g base
  induction n with
  | zero => exact prfBgs_planted E all sk seeds g base ri ow lf tree
  | succ n ih =>
    let x := bgsGuardChainF h ri ow lf tree (bgsSkLeafF h (skSeedOf sk) tree ri ow lf) 0 n
    let d := address (w0BgsGuard ri ow lf n) tree
    let inp := guardAt ri ow lf n tree
    let q := reqBgsGuard ri ow lf n tree x
    have read : decode q = some ⟨d, [(inp, .inr (encodeNode129 x))]⟩ :=
      decodeGuard ri ow lf n hr ho hlf (by omega) tree x
    have known : (Frame.mk d [(inp, .inr (encodeNode129 x))]).Matches (labels (lowHalf seeds) g) := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst p
      exact (ih (by omega)).symm
    have label := publicAnswer E all sk seeds g base read known
    change encodeNode129 (bgsGuardChainF h ri ow lf tree (bgsSkLeafF h (skSeedOf sk) tree ri ow lf) 0 (n + 1)) = _
    rw [← bgsGuardChainF_add, Nat.zero_add]
    exact label

theorem edge_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow d i : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hi : i < 128)
    (start : Node129)
    (source : encodeNode129 start = labels (lowHalf seeds) g (ownerAt ri ow (d + 1) i tree))
    (n : Nat) (hn : n ≤ 16) :
    encodeNode129 (bgsEdgeChainF (seededReference E all sk seeds g base) ri ow d i tree start 0 n) =
      labels (lowHalf seeds) g (edgeAt ri ow d i n tree) := by
  let h := seededReference E all sk seeds g base
  induction n with
  | zero => exact source
  | succ n ih =>
    let x := bgsEdgeChainF h ri ow d i tree start 0 n
    let out := address (w0BgsEdge ri ow d i n) tree
    let inp := edgeAt ri ow d i n tree
    let q := reqBgsEdge ri ow d i n tree x
    have read : decode q = some ⟨out, [(inp, .inr (encodeNode129 x))]⟩ :=
      decodeEdge ri ow d i n hr ho hd hi (by omega) tree x
    have known : (Frame.mk out [(inp, .inr (encodeNode129 x))]).Matches (labels (lowHalf seeds) g) := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst p
      exact (ih (by omega)).symm
    have label := publicAnswer E all sk seeds g base read known
    change encodeNode129 (bgsEdgeChainF h ri ow d i tree start 0 (n + 1)) = _
    rw [← bgsEdgeChainF_add, Nat.zero_add]
    exact label

theorem bgs_depth_bounds (r : Nat) : 5 ≤ bgsDepth r ∧ bgsDepth r ≤ 6 := by
  unfold bgsDepth
  split <;> decide

open private leafInputs mergeInputs from ShrincsGolfCandidate.V3.SecBlindGame in
theorem owner_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64)
    (next : Nat → Node129)
    (nextLabel : ∀ i < 2 ^ bgsDepth ri, ri < 7 →
      encodeNode129 (next i) = labels (lowHalf seeds) g (ownerAt (ri + 1) i 0 0 tree))
    (endRound : ¬ri < 7 → ∀ i, next i = (0#64, 0#64, 0#1))
    (d p : Nat) (dh : d ≤ bgsDepth ri) (ph : p < 2 ^ d) :
    let h := seededReference E all sk seeds g base
    encodeNode129 (bgsOwnerNodeF h (skSeedOf sk) tree ri ow next d p) =
      labels (lowHalf seeds) g (ownerAt ri ow d p tree) := by
  let h := seededReference E all sk seeds g base
  let label := labels (lowHalf seeds) g
  let L := bgsDepth ri
  have depth := bgs_depth_bounds ri
  have lt64 : ∀ a ≤ L, 2 ^ a ≤ 64 := fun a ha =>
    Nat.pow_le_pow_right (by decide) (ha.trans depth.2)
  have pSmall : p < 64 := ph.trans_le (lt64 _ dh)
  by_cases bottom : d = L
  · let step := bgsCAt ri L
    let x := bgsGuardChainF h ri ow p tree (bgsSkLeafF h (skSeedOf sk) tree ri ow p) 0 step
    let q := reqBgsLeaf ri ow p tree x (next p)
    let f : Frame Address := ⟨address (w0BgsLeaf ri ow p) tree, leafInputs ri ow p tree x (next p)⟩
    have read : decode q = some f := decodeLeaf ri ow p hr ho pSmall tree x (next p)
      (or_iff_not_imp_left.mpr fun later => endRound later p)
    have cap := smallBgsCapacity ri L le_rfl
    have known : f.Matches label := by
      intro inp mem
      change inp ∈ leafInputs ri ow p tree x (next p) at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact (guard_planted E all sk seeds g base ri ow p tree hr ho pSmall step (by omega)).symm
      · by_cases earlier : ri < 7
        · rw [if_pos earlier, List.mem_singleton] at rest
          subst inp
          exact (nextLabel p (by simpa only [bottom] using ph) earlier).symm
        · simp [earlier] at rest
    have hit := publicAnswer E all sk seeds g base read known
    change encodeNode129 (bgsOwnerNodeF h (skSeedOf sk) tree ri ow next d p) = label (ownerAt ri ow d p tree)
    rw [bgsOwnerNodeF, dif_pos bottom, ownerAt, if_pos bottom]
    exact hit
  · have inner : d < L := by omega
    have cap := smallBgsCapacity ri d dh
    have rightBound : 2 * p + 1 < 2 ^ (d + 1) := by
      rw [pow_succ]
      omega
    have leftBound : 2 * p < 2 ^ (d + 1) := by omega
    have dep : d + 1 ≤ L := by omega
    have rightSmall : 2 * p + 1 < 128 := rightBound.trans_le
      ((lt64 _ dep).trans (by decide))
    have leftSmall : 2 * p < 128 := by omega
    have level : d < 6 := inner.trans_le depth.2
    let x := bgsOwnerNodeF h (skSeedOf sk) tree ri ow next (d + 1) (2 * p)
    let y := bgsOwnerNodeF h (skSeedOf sk) tree ri ow next (d + 1) (2 * p + 1)
    let stop := bgsCAt ri d
    let left := bgsEdgeChainF h ri ow d (2 * p) tree x 0 stop
    let right := bgsEdgeChainF h ri ow d (2 * p + 1) tree y 0 stop
    have leftLabel : encodeNode129 x = label (ownerAt ri ow (d + 1) (2 * p) tree) :=
      owner_planted E all sk seeds g base ri ow tree hr ho next nextLabel endRound (d + 1) (2 * p)
        dep leftBound
    have rightLabel : encodeNode129 y = label (ownerAt ri ow (d + 1) (2 * p + 1) tree) :=
      owner_planted E all sk seeds g base ri ow tree hr ho next nextLabel endRound (d + 1) (2 * p + 1)
        dep rightBound
    have leftEnd := edge_planted E all sk seeds g base ri ow d (2 * p) tree hr ho level leftSmall
      x leftLabel stop (by omega)
    have rightEnd := edge_planted E all sk seeds g base ri ow d (2 * p + 1) tree hr ho level rightSmall
      y rightLabel stop (by omega)
    let q := reqBgsMerge ri ow d p tree left right
    let f : Frame Address := ⟨address (w0BgsMerge ri ow d p) tree, mergeInputs ri ow d p tree left right⟩
    have read : decode q = some f := decodeMerge ri ow d p hr ho inner pSmall tree left right
    have known : f.Matches label := by
      intro inp mem
      change inp ∈ mergeInputs ri ow d p tree left right at mem
      simp only [mergeInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact leftEnd.symm
      · exact rightEnd.symm
    change encodeNode129 (bgsOwnerNodeF h (skSeedOf sk) tree ri ow next d p) = label (ownerAt ri ow d p tree)
    rw [bgsOwnerNodeF, dif_neg bottom, dif_pos inner, ownerAt, if_neg bottom]
    exact publicAnswer E all sk seeds g base read known
termination_by bgsDepth ri - d

theorem round_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (ri ow : Nat) (tree : BitVec 64) (hr : ri < 8) (ho : ow < 64) :
    let h := seededReference E all sk seeds g base
    encodeNode129 (bgsRoundRootF h (skSeedOf sk) tree ri ow) =
      labels (lowHalf seeds) g (ownerAt ri ow 0 0 tree) := by
  dsimp only
  rw [bgsRoundRootF_eq]
  refine owner_planted E all sk seeds g base ri ow tree hr ho _ ?_ ?_ 0 0
    (Nat.zero_le _) (by decide)
  · intro i hi next
    unfold bgsNextRootsF
    rw [if_pos next]
    have small : i < 64 := hi.trans_le
      (Nat.pow_le_pow_right (by decide) (bgs_depth_bounds ri).2)
    exact round_planted E all sk seeds g base (ri + 1) i tree (by omega) small
  · intro final i
    unfold bgsNextRootsF
    rw [if_neg final]
termination_by 7 - ri

theorem bgs_top_planted (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (seeds g : Words Address) (base : Words E)
    (tree : BitVec 64) (lvl i : Nat) (height : lvl ≤ 4) (valid : i < 2 ^ lvl) :
    let h := seededReference E all sk seeds g base
    encodeNode (bgsTopNodeF h (skSeedOf sk) tree lvl i) =
      (labels (lowHalf seeds) g (topAt lvl i tree)).extractLsb' 0 128 := by
  let h := seededReference E all sk seeds g base
  let label := labels (lowHalf seeds) g
  by_cases bottom : lvl = 4
  · subst lvl
    have lower := round_planted E all sk seeds g base 0 i tree (by decide)
      (valid.trans (by decide : 2 ^ 4 < 64))
    change encodeNode (bgsTopNodeF h (skSeedOf sk) tree 4 i) = _
    rw [bgsTopNodeF, topAt, if_pos rfl, ← encodeNode129_low, lower]
  · have inner : lvl < 4 := by omega
    have rightBound : 2 * i + 1 < 2 ^ (lvl + 1) := by rw [pow_succ]; omega
    have leftBound : 2 * i < 2 ^ (lvl + 1) := by omega
    let x := bgsTopNodeF h (skSeedOf sk) tree (lvl + 1) (2 * i)
    let y := bgsTopNodeF h (skSeedOf sk) tree (lvl + 1) (2 * i + 1)
    have lx : encodeNode x = (label (topAt (lvl + 1) (2 * i) tree)).extractLsb' 0 128 :=
      bgs_top_planted E all sk seeds g base tree (lvl + 1) (2 * i) (by omega) leftBound
    have ly : encodeNode y = (label (topAt (lvl + 1) (2 * i + 1) tree)).extractLsb' 0 128 :=
      bgs_top_planted E all sk seeds g base tree (lvl + 1) (2 * i + 1) (by omega) rightBound
    let q := reqBgsTopMerge lvl i tree x y
    let f : Frame Address := ⟨address (w0BgsTopMerge lvl i) tree,
      [(topAt (lvl + 1) (2 * i) tree, .inl (encodeNode x)),
        (topAt (lvl + 1) (2 * i + 1) tree, .inl (encodeNode y))]⟩
    have read : decode q = some f := decodeTop lvl i inner valid tree x y
    have known : f.Matches label := by
      intro inp mem
      change inp ∈ [(topAt (lvl + 1) (2 * i) tree, .inl (encodeNode x)),
        (topAt (lvl + 1) (2 * i + 1) tree, .inl (encodeNode y))] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact lx.symm
      · exact ly.symm
    have eq := congrArg (fun v : BitVec 129 => v.extractLsb' 0 128)
      (publicAnswer E all sk seeds g base read known)
    change encodeNode (bgsTopNodeF h (skSeedOf sk) tree lvl i) = _
    rw [bgsTopNodeF, if_pos inner, topAt, if_neg bottom]
    · exact (encodeNode129_low (loNode129 (h q))).symm.trans eq
    · exact bottom
termination_by 4 - lvl

/-! The ideal interaction with explicit signing log and charged verifier queries. -/

abbrev GameSpec := World + SigningSpec LongImages.submission.sizes
abbrev GameLog := SigningLog LongImages.submission.sizes
abbrev V3Adversary := Adversary LongImages.submission.sizes

def idealAnswer (h : Hash) (sk : SecretKey) :
    (q : GameSpec.Domain) → ProbComp (GameSpec.Range q)
  | .inl (.inl n) => query (spec := unifSpec) n
  | .inl (.inr q) => pure (h q)
  | .inr m => pure (Security.entries h .sign (sk, m)).1

def idealCost (h : Hash) (sk : SecretKey) : GameSpec.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr m => (Security.entries h .sign (sk, m)).2

def addLog (q : GameSpec.Domain) (x : GameSpec.Range q) (log : GameLog) : GameLog :=
  match q with
  | .inl _ => log
  | .inr m => ⟨m, x⟩ :: log

def addTrace (q : GameSpec.Domain) (trace : List Query) : List Query :=
  match q with
  | .inl (.inr q) => q :: trace
  | _ => trace

def idealRun {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α) :
    Nat → GameLog → List Query → ProbComp (α × Nat × GameLog × List Query) :=
  OracleComp.construct (fun x u log trace => pure (x, u, log, trace))
    (fun q _ tail u log trace => do
      let x ← idealAnswer h sk q
      tail x (u + idealCost h sk q) (addLog q x log) (addTrace q trace)) p

def queryTrace {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) p

abbrev liftHash {α : Type} (p : OracleComp HashSpec α) : OracleComp GameSpec α :=
  liftM (liftM p : OracleComp World α)

theorem idealRun_hash {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp HashSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (liftHash p) u log trace =
      pure (evalWithAnswerFn h p, u + hashCalls h p, log, (queryTrace h p).reverse ++ trace) := by
  induction p using OracleComp.inductionOn generalizing u trace with
  | pure a =>
    simp only [idealRun, construct_pure, evalWithAnswerFn_pure, hashCalls_pure,
      queryTrace, Nat.add_zero, List.reverse_nil, List.nil_append]
    rfl
  | query_bind q k ih =>
    unfold liftHash
    rw [liftM_bind, liftM_bind]
    change idealRun h sk ((liftM (GameSpec.query (.inl (.inr q))) : OracleComp GameSpec _) >>=
      fun x => liftHash (k x)) u log trace = _
    simp only [idealRun, construct_query_bind, idealAnswer, pure_bind, idealCost, addLog, addTrace]
    change idealRun h sk (liftHash (k (h q))) (u + 1) log (q :: trace) = _
    rw [ih, evalWithAnswerFn_bind]
    have calls : hashCalls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + hashCalls h (k (h q)) := rfl
    have traceStep : queryTrace h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        q :: queryTrace h (k (h q)) := rfl
    rw [calls, traceStep, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_assoc]
    have answer : evalWithAnswerFn h (liftM (HashSpec.query q) : OracleComp HashSpec _) = h q :=
      rfl
    rw [answer]

open private specHandlers logging_run from ShrincsGolfCandidate.V3.SecTransfer

theorem idealRun_projection {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk p u log trace =
      (fun z => ((z.1.1, log.reverse ++ z.1.2), z.2)) <$>
        ((simulateQ (specHandlers h (Security.entries h) sk) p).run).run u := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp [idealRun, WriterT.run_pure]
  | query_bind q k ih =>
    rw [idealRun, construct_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind, map_bind]
    have effect :
        ((specHandlers h (Security.entries h) sk q).run).run u =
          (fun x => ((x, (addLog q x []).reverse), u + idealCost h sk q)) <$> idealAnswer h sk q := by
      rcases q with (⟨coin | q⟩ | msg)
      · change (fun z : GameSpec.Range (.inl (.inl coin)) × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inl coin))).run u = _
        rw [show (liftM (World.query (.inl coin)) : OracleComp World _) =
            ((liftM (World.query (.inl coin)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure, ← map_eq_pure_bind, Functor.map_map]
        rfl
      · change (fun z : BitVec 256 × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inr q))).run u = _
        rw [show (liftM (World.query (.inr q)) : OracleComp World _) =
            ((liftM (World.query (.inr q)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure]
        rfl
      · change (((QueryImpl.withLogging (spec := SigningSpec LongImages.submission.sizes)
          (fun m => SecTransfer.entry (Security.entries h) .sign (sk, m)) msg).run)).run u = _
        rw [logging_run, StateT.run_map, SecTransfer.entry_run, map_pure]
        rfl
    rw [effect, bind_map_left]
    apply bind_congr
    intro x
    change (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk (k x) _ _ _ = _
    rw [ih]
    simp only [StateT.run_map, Functor.map_map]
    have append : (addLog q x log).reverse = log.reverse ++ (addLog q x []).reverse := by
      cases q with
      | inl q => simp [addLog]
      | inr m => simp [addLog]
    simp only [append, List.append_assoc]

noncomputable def queryGame (a : V3Adversary) (pk : PublicKey) :
    OracleComp GameSpec (Option (Forgery LongImages.submission.sizes) × Bool) := do
  let f ← a pk
  let some f := f | return (none, false)
  let accepted ← liftHash (SecFinalTransfer.verifyOracle f.message pk (decodeSig f.signature))
  return (some f, accepted)

def Won (out : Option (Forgery LongImages.submission.sizes) × Bool) (log : GameLog) : Prop :=
  ∃ f, out.1 = some f ∧ out.2 = true ∧ ¬ log.Contains f.message f.signature

theorem idealRun_bind {α β : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (p >>= k) u log trace =
      idealRun h sk p u log trace >>= fun x => idealRun h sk (k x.1) x.2.1 x.2.2.1 x.2.2.2 := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x => simp [idealRun]
  | query_bind q k' ih =>
    simp only [idealRun, bind_assoc, construct_query_bind]
    exact bind_congr fun x => ih x _ _ _

theorem idealRun_monotone {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    u ≤ out.2.1 ∧ log.length ≤ out.2.2.1.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact ⟨le_rfl, le_rfl⟩
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    obtain ⟨hu, hl⟩ := ih x _ _ _ tail
    exact ⟨(Nat.le_add_right _ _).trans hu, Nat.le_trans (by cases q <;> simp [addLog]) hl⟩

theorem idealRun_trace_cost {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    out.2.2.2.length + u ≤ out.2.1 + trace.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact Nat.add_comm _ _ |>.le
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    have cost := ih x _ _ _ tail
    have step : (addTrace q trace).length ≤ trace.length + idealCost h sk q := by
      rcases q with (coin | hash) | sign <;> simp [addTrace, idealCost]
    omega

def CutWin {α : Type} (P : α → GameLog → Prop) (Q : Nat)
    (out : α × Nat × GameLog × List Query) : Prop :=
  out.2.1 ≤ Q ∧ out.2.2.1.WithinLifetime ∧ P out.1 out.2.2.1

abbrev GameOutput := Option (Forgery LongImages.submission.sizes) × Bool

noncomputable def score (z : GameOutput × Nat × GameLog × List Query) : Bool × Nat := by
  classical
  exact (decide z.2.2.1.WithinLifetime && decide (Won z.1 z.2.2.1), z.2.1)

theorem score_event (Q : Nat) (z : GameOutput × Nat × GameLog × List Query) :
    ((score z).1 = true ∧ (score z).2 ≤ Q) ↔ CutWin Won Q z := by
  simp only [score, CutWin, Bool.and_eq_true_iff, decide_eq_true_eq]
  tauto

def winningScore (r : Bool × Nat) : Bool × Nat :=
  if r.1 then r else (false, 0)

theorem score_from_spec (h : Hash) (sk : SecretKey) (a : V3Adversary) :
    winningScore <$> (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0 =
      (winningScore ∘ score) <$> idealRun h sk (queryGame a (v3KeygenF h sk)) Spec.KEYGEN_CALLS [] [] := by
  classical
  let pk := v3KeygenF h sk
  rw [queryGame, idealRun_bind, map_bind]
  simp only [SecTransfer.specGameWithKey, StateT.run_bind, SecTransfer.entry_run, Security.entries,
    Nat.zero_add, pure_bind, map_bind]
  have proj := idealRun_projection h sk (a pk) Spec.KEYGEN_CALLS [] []
  simp only [List.reverse_nil, List.nil_append, id_map'] at proj
  rw [← proj, bind_map_left]
  apply bind_congr
  rintro ⟨_ | f, u, log, trace⟩
  · simp only [idealRun, construct_pure, map_pure, StateT.run_pure]
    simp [winningScore, score, Won]
  · rw [idealRun_bind, idealRun_hash, pure_bind]
    simp only [idealRun, construct_pure, map_pure, StateT.run_bind, StateT.run_pure,
      SecTransfer.entry_run, Security.entries, SecFinalTransfer.eval_verifyOracle,
      pure_bind, winningScore, Function.comp_def, score, Won, SigningLog.Contains, List.mem_reverse]
    rcases accept : v3VerifyStructF h f.message pk (decodeSig f.signature) with _ | _
    · simp
    · rw [SecFinalTransfer.hashCalls_verifyOracle_of_accept h sk f.message _ accept]
      simp

theorem ideal_event (h : Hash) (sk : SecretKey) (a : V3Adversary) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] =
      Pr[CutWin Won Q | idealRun h sk (queryGame a (v3KeygenF h sk)) Spec.KEYGEN_CALLS [] []] := by
  let event (r : Bool × Nat) := r.1 = true ∧ r.2 ≤ Q
  have unchanged (r : Bool × Nat) : event (winningScore r) ↔ event r := by
    rcases r with ⟨_ | _, u⟩ <;> simp [event, winningScore]
  rw [show Pr[event | (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] =
      Pr[event | winningScore <$> (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] by
    rw [probEvent_map]
    exact probEvent_ext (fun r _ => (unchanged r).symm)]
  rw [score_from_spec, probEvent_map]
  apply probEvent_ext
  intro z _
  exact (unchanged (score z)).trans (score_event Q z)

/-! The selected accepted H_MSG fields have the uniform distribution used by
    the occupancy theorem. A failed grind is filled with an independent field
    for the upper bound on the history. -/

def acceptedFiber (d : HMsgDecoded) :=
  {x : BitVec 256 // hmsgAccept x = true ∧ decodeHMsg x = d}

noncomputable instance (d : HMsgDecoded) : Fintype (acceptedFiber d) :=
  inferInstanceAs (Fintype {x : BitVec 256 // hmsgAccept x = true ∧ decodeHMsg x = d})

noncomputable def fiberEquiv (a b : HMsgDecoded) : acceptedFiber a ≃ acceptedFiber b := by
  apply Fintype.equivOfCardEq
  simp only [acceptedFiber, Fintype.card_subtype, BgsOccupancy.card_hmsgAccept_fiber]

noncomputable def swapAnswers (a b : HMsgDecoded) (ne : a ≠ b) : BitVec 256 ≃ BitVec 256 := by
  classical
  let e := fiberEquiv a b
  let f (x : BitVec 256) : BitVec 256 :=
    if ha : hmsgAccept x = true ∧ decodeHMsg x = a then (e ⟨x, ha⟩).val
    else if hb : hmsgAccept x = true ∧ decodeHMsg x = b then (e.symm ⟨x, hb⟩).val
    else x
  have inv : Function.Involutive f := by
    intro x
    by_cases ha : hmsgAccept x = true ∧ decodeHMsg x = a
    · let y := e ⟨x, ha⟩
      have hn : ¬ (hmsgAccept y.val = true ∧ decodeHMsg y.val = a) := by
        intro h
        exact ne (h.2.symm.trans y.property.2)
      change f (f x) = x
      simp only [f, dif_pos ha]
      change f y.val = x
      simp only [f, dif_neg hn, dif_pos y.property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, ha⟩)
    · by_cases hb : hmsgAccept x = true ∧ decodeHMsg x = b
      · let y := e.symm ⟨x, hb⟩
        change f (f x) = x
        simp only [f, dif_neg ha, dif_pos hb]
        change f y.val = x
        simp only [f, dif_pos y.property]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hb⟩)
      · simp only [f, dif_neg ha, dif_neg hb]
  exact ⟨f, f, inv, inv⟩

theorem swapAnswers_accept (a b : HMsgDecoded) (ne : a ≠ b) (x : BitVec 256) :
    hmsgAccept (swapAnswers a b ne x) = hmsgAccept x := by
  classical
  unfold swapAnswers
  dsimp only [Equiv.coe_fn_mk]
  split
  next hx => exact ((fiberEquiv a b ⟨x, hx⟩).property.1).trans hx.1.symm
  next =>
    split
    next hx => exact ((fiberEquiv a b).symm ⟨x, hx⟩).property.1.trans hx.1.symm
    next => rfl

theorem swapAnswers_decode (a b : HMsgDecoded) (ne : a ≠ b) (x : BitVec 256)
    (ok : hmsgAccept x = true) :
    decodeHMsg (swapAnswers a b ne x) = Equiv.swap a b (decodeHMsg x) := by
  classical
  unfold swapAnswers
  dsimp only [Equiv.coe_fn_mk]
  split
  next hx =>
    rw [(fiberEquiv a b ⟨x, hx⟩).property.2, hx.2, Equiv.swap_apply_left]
  next ha =>
    split
    next hx =>
      rw [((fiberEquiv a b).symm ⟨x, hx⟩).property.2, hx.2, Equiv.swap_apply_right]
    next hb => exact (Equiv.swap_apply_of_ne_of_ne (fun h => ha ⟨ok, h⟩)
      (fun h => hb ⟨ok, h⟩)).symm

def completedField (r : Row) (fallback : HMsgDecoded) : HMsgDecoded :=
  (SecAdvance.stop r).elim fallback (fun c => decodeHMsg (r.2 (Fin.ofNat _ c)))

def transformRow (f : BitVec 256 ≃ BitVec 256) : Row ≃ Row where
  toFun r := (r.1, f ∘ r.2)
  invFun r := (r.1, f.symm ∘ r.2)
  left_inv r := by simp [Function.comp_def]
  right_inv r := by simp [Function.comp_def]

theorem swap_completedField (a b : HMsgDecoded) (ne : a ≠ b) (r : Row) (d : HMsgDecoded) :
    completedField (transformRow (swapAnswers a b ne) r) (Equiv.swap a b d) =
      Equiv.swap a b (completedField r d) := by
  classical
  have same : SecAdvance.stop (transformRow (swapAnswers a b ne) r) = SecAdvance.stop r := by
    unfold SecAdvance.stop
    congr 1
    funext c
    exact swapAnswers_accept a b ne _
  unfold completedField
  rw [same]
  cases hs : SecAdvance.stop r with
  | none => rfl
  | some c =>
    apply swapAnswers_decode
    exact (Extraction.findCtrAux_some _ _ _ _ hs).2.2.1

theorem completedField_uniform :
    𝒮[(fun p : Row × HMsgDecoded => completedField p.1 p.2) <$> ($ᵗ (Row × HMsgDecoded))] =
      𝒮[$ᵗ HMsgDecoded] := by
  classical
  let sample := (fun p : Row × HMsgDecoded => completedField p.1 p.2) <$> ($ᵗ (Row × HMsgDecoded))
  have constant (a b : HMsgDecoded) : Pr[= a | sample] = Pr[= b | sample] := by
    by_cases same : a = b
    · rw [same]
    let e := Equiv.prodCongr (transformRow (swapAnswers a b same)) (Equiv.swap a b)
    have uniform : 𝒮[e <$> ($ᵗ (Row × HMsgDecoded))] = 𝒮[$ᵗ (Row × HMsgDecoded)] :=
      evalSPMF_map_bijective_uniform_cross _ e e.bijective
    rw [show Pr[= a | sample] = Pr[= a | (fun p : Row × HMsgDecoded => completedField p.1 p.2) <$>
        (e <$> ($ᵗ (Row × HMsgDecoded)))] by
      simp only [sample, probOutput_def, evalSPMF_map, uniform]]
    unfold sample
    rw [probOutput_map, probOutput_map, probEvent_map]
    apply probEvent_ext
    rintro ⟨r, d⟩ _
    change completedField (transformRow (swapAnswers a b same) r) (Equiv.swap a b d) = a ↔
      completedField r d = b
    rw [swap_completedField]
    constructor
    · intro h
      exact (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm)
    · intro h
      exact (congrArg (Equiv.swap a b) h).trans (Equiv.swap_apply_right a b)
  apply evalSPMF_ext
  intro a
  change Pr[= a | sample] = _
  have sum : ∑' x : HMsgDecoded, Pr[= x | sample] = 1 := by simp
  simp_rw [constant _ a] at sum
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at sum
  rw [probOutput_uniformSample]
  have hn : (Fintype.card HMsgDecoded : ENNReal) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    let : Nonempty HMsgDecoded := ⟨a⟩
    exact Fintype.card_ne_zero
  have ht : (Fintype.card HMsgDecoded : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    Pr[= a | sample] = (Fintype.card HMsgDecoded : ENNReal)⁻¹ *
        ((Fintype.card HMsgDecoded : ENNReal) * Pr[= a | sample]) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn ht, one_mul]
    _ = _ := by rw [sum, mul_one]

def sampleList {α : Type} (p : ProbComp α) : Nat → ProbComp (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← p
    let xs ← sampleList p n
    pure (x :: xs)

theorem sampleList_map {α β : Type} (f : α → β) (p : ProbComp α) (q : ProbComp β)
    (step : 𝒮[f <$> p] = 𝒮[q]) (n : Nat) :
    𝒮[List.map f <$> sampleList p n] = 𝒮[sampleList q n] := by
  induction n with
  | zero => simp [sampleList]
  | succ n ih =>
    have he : List.map f <$> sampleList p (n + 1) =
        (f <$> p) >>= fun a => List.cons a <$> (List.map f <$> sampleList p n) := by
      simp only [sampleList, map_eq_pure_bind, bind_assoc, pure_bind, List.map_cons]
    rw [he, evalSPMF_bind, step]
    simp only [sampleList, evalSPMF_bind, ← map_eq_pure_bind, evalSPMF_map, ih]

def consEquiv (n : Nat) (α : Type) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by simp
  right_inv f := by
    funext j
    cases j using Fin.cases <;> rfl

theorem uniformList {α : Type} [Fintype α] [SampleableType α] (n : Nat) :
    𝒮[sampleList ($ᵗ α) n] = 𝒮[List.ofFn <$> ($ᵗ (Fin n → α))] := by
  induction n with
  | zero =>
    simp only [sampleList]
    have h : (List.ofFn : (Fin 0 → α) → List α) = fun _ => [] := by
      funext f
      exact List.ofFn_zero
    rw [h]
    apply evalSPMF_ext_iff.mpr
    intro xs
    rw [probOutput_map]
    by_cases he : [] = xs <;> simp [he, Ne.symm]
  | succ n ih =>
    have hu := evalSPMF_map_bijective_uniform_cross _ (consEquiv n α) (consEquiv n α).bijective
    rw [evalSPMF_map, ← hu, ← evalSPMF_map, Functor.map_map]
    rw [evalSPMF_map, Circuit.uniform_product]
    simp only [sampleList, evalSPMF_bind, evalSPMF_pure, map_bind, map_pure]
    apply bind_congr
    intro a
    have ih' := congrArg (fun law => List.cons a <$> law) ih
    simp only [evalSPMF_map, Functor.map_map] at ih'
    convert ih' using 1
    · rw [← evalSPMF_map, map_eq_pure_bind]; simp
    · simp [consEquiv, List.ofFn_succ]

def acceptedField (r : Row) : Option HMsgDecoded :=
  (SecAdvance.stop r).map (fun c => decodeHMsg (r.2 (Fin.ofNat _ c)))

def signingHistory : List Row → List HMsgDecoded := List.filterMap acceptedField

theorem history_subset (t : List (Row × HMsgDecoded)) :
    signingHistory (t.map Prod.fst) ⊆ t.map (fun p => completedField p.1 p.2) := by
  intro d mem
  obtain ⟨r, hr, fields⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨r', fallback⟩, ht, eq⟩ := List.mem_map.mp hr
  change r' = r at eq
  subst r'
  refine List.mem_map.mpr ⟨(r, fallback), ht, ?_⟩
  cases hs : SecAdvance.stop r with
  | none => simp [acceptedField, hs] at fields
  | some c => simpa [completedField, acceptedField, hs] using fields

open private expectedValue_map from ShrincsGolfCandidate.V3.BlindCore in
theorem tapeCoverage (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (SecAdvance.sample n) (SecCoverage.density ∘ signingHistory) ≤ BlindCore.risk := by
  let tape := sampleList ($ᵗ (Row × HMsgDecoded)) n
  have rowLaw : 𝒮[(Prod.fst : Row × HMsgDecoded → Row) <$> ($ᵗ (Row × HMsgDecoded))] =
      𝒮[SecAdvance.draw] := by
    rw [evalSPMF_map_fst_uniformSample_prod, Circuit.uniform_product]
    rfl
  have bare : 𝒮[List.map Prod.fst <$> tape] = 𝒮[SecAdvance.sample n] := by
    have eq (k : Nat) : sampleList SecAdvance.draw k = SecAdvance.sample k := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [sampleList, SecAdvance.sample, ih]
    rw [← eq]
    exact sampleList_map _ _ _ rowLaw n
  have fields : 𝒮[List.map (fun p : Row × HMsgDecoded => completedField p.1 p.2) <$> tape] =
      𝒮[List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))] :=
    (sampleList_map _ _ _ completedField_uniform n).trans (uniformList n)
  have swapMean {α : Type} (p q : ProbComp α) (eq : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
      expectedValue p f = expectedValue q f := by
    simp only [expectedValue, probOutput_def, eq]
  rw [← swapMean _ _ bare, expectedValue_map]
  refine (expectedValue_mono _ (fun rows => SecCoverage.density_mono (history_subset rows))).trans ?_
  rw [← expectedValue_map, swapMean _ _ fields]
  exact SecCoverage.mean_density n hn

/-! An accepted and covered digest in a clear cache must come from an
    installed signing prefix. The extraction lemmas then exclude freshness. -/

/-- Average the coverage charge using a deterministic query budget. The
    conditional experiment may choose its queries after seeing tape-dependent
    signing responses. -/
theorem tapeCoverage_budget {α : Type} (n Q : Nat) (hn : n ≤ LIFETIME)
    (run : List Row → ProbComp α) (covered : α → Prop)
    (charge : ∀ t, Pr[covered | run t] ≤
      (Q : ENNReal) * SecCoverage.density (signingHistory t)) :
    Pr[covered | SecAdvance.sample n >>= run] ≤ (Q : ENNReal) * BlindCore.risk := by
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ charge).trans ?_
  have factor :
      expectedValue (SecAdvance.sample n) (fun t => (Q : ENNReal) *
        SecCoverage.density (signingHistory t)) =
      (Q : ENNReal) *
        expectedValue (SecAdvance.sample n) (fun t => SecCoverage.density (signingHistory t)) := by
    simp only [expectedValue, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => mul_left_comm _ _ _
  rw [factor]
  exact mul_le_mul' le_rfl (tapeCoverage n hn)

theorem adaptiveTapeCoverage {α : Type} (n Q : Nat) (hn : n ≤ LIFETIME)
    (program : List Row → OracleComp SecAdvance.TapeSpec α)
    (bounded : ∀ t z, z ∈ support (SecCoverage.observe (signingHistory t) (program t)
      (SecAdvance.initial, t)) → z.calls.length ≤ Q) :
    Pr[fun z => z.hit = true | SecAdvance.sample n >>= fun t =>
      SecCoverage.observe (signingHistory t) (program t) (SecAdvance.initial, t)] ≤
      (Q : ENNReal) * BlindCore.risk := by
  apply tapeCoverage_budget n Q hn
  intro t
  let history := signingHistory t
  have sum_le (qs : List Query) :
      (qs.map (SecCoverage.rate history)).sum ≤ (qs.length : ENNReal) * SecCoverage.density history := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have step : SecCoverage.rate history q ≤ SecCoverage.density history := by
        unfold SecCoverage.rate
        split <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((qs.length : ENNReal) * SecCoverage.density history)]
      exact add_le_add step ih
  refine (SecCoverage.coverage_charge history (program t) _).trans ?_
  refine (expectedValue_mono_of_support (fun z hz => (sum_le z.calls).trans ?_)).trans_eq
    (SecCoverage.mean_const _ _)
  exact mul_le_mul' (by exact_mod_cast bounded t z hz) le_rfl

def CoveredAnswer (history : List HMsgDecoded) (ans : BitVec 256) : Prop :=
  hmsgAccept ans = true ∧ BgsOccupancy.bgsCovered history (decodeHMsg ans)

def CertifiedDigestCache (history : List HMsgDecoded) (s : SecAdvance.State) : Prop :=
  ∀ q y, s.cache q = some y → CoveredAnswer history y →
    ∃ m row, s.signed m = some row ∧ ∃ c, Active row c ∧ digestQuery m row c = q

theorem initial_certified (history : List HMsgDecoded) :
    CertifiedDigestCache history SecAdvance.initial := by
  intro q y cached _
  simp [SecAdvance.initial] at cached

theorem install_certified (history : List HMsgDecoded) (s : SecAdvance.State)
    (ok : CertifiedDigestCache history s) (m : Message) (r : Row) (fresh : s.signed m = none) :
    CertifiedDigestCache history (SecAdvance.install s m r) := by
  intro q y cached covered
  rw [install_cache] at cached
  cases h : programmedAnswer m r q with
  | none =>
    rw [h, Option.none_or] at cached
    obtain ⟨msg, row, assigned, c, active, addr⟩ := ok q y cached covered
    have ne : msg ≠ m := by
      rintro rfl
      rw [fresh] at assigned
      cases assigned
    exact ⟨msg, row, by simpa only [SecAdvance.install, Function.update_of_ne ne] using assigned,
      c, active, addr⟩
  | some w =>
    unfold programmedAnswer at h
    split at h
    next hit =>
      obtain ⟨c, active, addr⟩ := hit
      exact ⟨m, r, Function.update_self _ _ _, c, active, addr⟩
    next => cases h

theorem raw_certified (history : List HMsgDecoded) (s : SecAdvance.State)
    (ok : CertifiedDigestCache history s) (q : Query) (out : BitVec 256 × SecAdvance.State)
    (run : out ∈ support (SecAdvance.raw q s))
    (clear : s.cache q = none → ¬ CoveredAnswer history out.1) : CertifiedDigestCache history out.2 := by
  rw [SecAdvance.raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact ok
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl, rfl⟩ := hc
    intro p z cached covered
    by_cases eq : p = q
    · subst p
      change s.cache.cacheQuery q y q = some z at cached
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at cached
      subst z
      exact (clear hq covered).elim
    · change s.cache.cacheQuery q y p = some z at cached
      rw [QueryCache.cacheQuery_of_ne _ _ eq] at cached
      exact ok p z cached covered

theorem terminal_clear (base : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes 2944) (log : GameLog) (state : SecAdvance.State) (history : List HMsgDecoded)
    (coherent : SecAdvance.Coherent state) (certified : CertifiedDigestCache history state)
    (accept : v3VerifyStructF (signedHash base sk state) msg
      (v3KeygenF (signedHash base sk state) sk) (decodeSig wire) = true)
    (audit : Extraction.VerificationAudit (signedHash base sk state) sk msg (decodeSig wire))
    (exposure : let h := signedHash base sk state
      Extraction.BgsExposureAudit h (skSeedOf sk) history (Extraction.decipher h msg (decodeSig wire))
        (decodeSig wire))
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructF (signedHash base sk state) sk e.1).map encodeSig)
    (attempt : ∀ m r, state.signed m = some r → ∃ e ∈ log, e.1 = m)
    (cached : let s := decodeSig wire
      let q := reqHMsg s.ctrFts.toNat s.rand msg
      state.cache q = some ((signedHash base sk state) q)) : False := by
  let h := signedHash base sk state
  let s := decodeSig wire
  let q := reqHMsg s.ctrFts.toNat s.rand msg
  have covered : CoveredAnswer history (h q) :=
    ⟨(Extraction.verification_path h sk msg s accept).1,
      Extraction.bgs_covered_of_exposures _ _ _ _ _ exposure⟩
  obtain ⟨m, row, assigned, c, active, addr⟩ := certified q (h q) cached covered
  obtain ⟨e, mem, hm⟩ := attempt m row assigned
  apply fresh_hmsg_unprogrammed h sk msg wire log accept audit fresh logged
  refine ⟨e, mem, c.val, ?_⟩
  rw [hm]
  dsimp only [h]
  rw [signedHash_prf base sk state m row assigned]
  refine ⟨⟨c.isLt, ?_⟩, addr⟩
  rw [signedHash_stop base sk state coherent m row assigned]
  exact active

/-! The digest region is disjoint from the seeded circuit. The independent
    digest completion can therefore be introduced after the seed and label draws. -/

theorem outsideDigest_of_tag (sk : SecretKey) (q : Query) (ne3 : tagOf q ≠ 3)
    (ne2 : tagOf q ≠ 2) : ¬ DigestRegion sk q := by
  rintro (tag | ⟨msg, rfl⟩)
  · exact ne3 tag
  · exact ne2 (tagOf_reqPrfMsg _ _)

theorem mix_overlay {D : Type} (sk : SecretKey) (E : Finset Query) (C : Circuit D E)
    (words : Words D) (base digest : Words E)
    (disjoint : ∀ i q, C.request words i = some q → ¬ DigestRegion sk q.val) :
    C.overlay words (mixTables sk E base digest) = mixTables sk E (C.overlay words base) digest := by
  classical
  funext q
  by_cases hit : ∃ i, C.request words i = some q
  · obtain ⟨i, h⟩ := hit
    rw [mixTables, if_neg (disjoint i q h), C.overlay_at h, C.overlay_at h]
  · have off (i : D) : C.request words i ≠ some q := fun h => hit ⟨i, h⟩
    rw [C.overlay_off off, mixTables, mixTables, C.overlay_off off]

theorem publicReference_mix (sk : SecretKey) (E : Finset Query)
    (low : BlindCore.Table Address) (high : SecBlindGame.HighTable Address) (base digest : Words E) :
    SecBlindGame.reference decode low high (SecTransfer.extend E ∅ (mixTables sk E base digest)) =
      digestHash sk (SecBlindGame.reference decode low high (SecTransfer.extend E ∅ base))
        (SecTransfer.extend E ∅ digest) := by
  classical
  funext q
  by_cases region : DigestRegion sk q
  · have tag : tagOf q ≠ 0 := by
      rintro atZero
      rcases region with h | ⟨msg, rfl⟩
      · rw [atZero] at h
        cases h
      · rw [tagOf_reqPrfMsg] at atZero
        cases atZero
    have no : decode q = none := by
      cases h : decode q with
      | none => rfl
      | some f => exact (tag (decoded_public h).1).elim
    simp only [digestHash, if_pos region, SecBlindGame.reference, no]
    by_cases mem : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
        mixTables, if_pos region]
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
  · have same : SecTransfer.extend E ∅ (mixTables sk E base digest) q = SecTransfer.extend E ∅ base q := by
      by_cases mem : q ∈ E
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
          mixTables, if_neg region]
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
    simp only [digestHash, if_neg region, SecBlindGame.reference, same]

theorem seededReference_mix (sk : SecretKey) (E : Finset Query) (all : structuredQueries ⊆ E)
    (seeds : Words Address) (g : Words Address) (base digest : Words E) :
    seededReference E all sk seeds g (mixTables sk E base digest) =
      digestHash sk (seededReference E all sk seeds g base) (SecTransfer.extend E ∅ digest) := by
  unfold seededReference
  rw [mix_overlay sk E (seedCircuit E all sk) seeds base digest, publicReference_mix]
  intro i q read
  have t := (seedCircuit_request E all sk seeds read).2
  apply outsideDigest_of_tag sk q.val <;> rw [t] <;> decide

theorem mixed_keygen (sk : SecretKey) (E : Finset Query) (all : structuredQueries ⊆ E)
    (seeds rows : Words Address) (ordinary digest : Words E) :
    v3KeygenF (digestHash sk (seededReference E all sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest)) sk =
      (labels (lowHalf seeds) rows (xmssAt 3 (htH 3) 0 (0#64))).extractLsb' 0 128 := by
  rw [← seededReference_mix]
  exact keygen_planted E all sk seeds rows _

theorem keygen_effect (sk : SecretKey) (E : Finset Query) (all : structuredQueries ⊆ E)
    (seeds rows : Words Address) (ordinary digest : Words E) :
    let g := labels (lowHalf seeds) rows
    let root := xmssAt 3 (htH 3) 0 (0#64)
    let h := digestHash sk (seededReference E all sk seeds rows ordinary) (SecTransfer.extend E ∅ digest)
    ((simulateQ (BlindCore.fixedMonitor g (SecTransfer.extend E ∅ ordinary))
      ((fun y : BitVec 129 => y.extractLsb' 0 128) <$> SecBlindGame.disclose root)).run
      ((fun _ => none), false)) =
      pure (v3KeygenF h sk, Function.update (fun _ => none) root (some (g root)), false) := by
  intro g root h
  rw [show v3KeygenF h sk = (g root).extractLsb' 0 128 from
    mixed_keygen sk E all seeds rows ordinary digest]
  rw [simulateQ_map, StateT.run_map]
  simp only [SecBlindGame.disclose, simulateQ_spec_query, BlindCore.fixedMonitor, BlindCore.records,
    StateT.run, map_pure]

theorem seededReference_outside_seed (sk : SecretKey) (E : Finset Query)
    (all : structuredQueries ⊆ E) (seeds rows : Words Address) (base : Words E)
    (q : Query) (safe : ¬ Security.SeedRequest sk q) :
    seededReference E all sk seeds rows base q =
      SecBlindGame.reference decode (labels (lowHalf seeds) rows) (highHalf rows)
        (SecTransfer.extend E ∅ base) q := by
  have residual : SecTransfer.extend E ∅ ((seedCircuit E all sk).overlay seeds base) q =
      SecTransfer.extend E ∅ base q := by
    by_cases hq : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos hq]
      apply Circuit.overlay_off
      intro i hit
      obtain ⟨wire, tag⟩ := seedCircuit_request E all sk seeds hit
      apply safe
      refine ⟨tag, ?_⟩
      have eq : seedWire sk i = q := wire
      rw [← eq]
      exact queryNode_qBlock1_2 _ _ _ (0#64, 0#64) (0#64, 0#64)
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg hq]
  simp only [seededReference, SecBlindGame.reference, residual]

/-- Ordinary steps of the planted interaction agree with the monitored
    public circuit when the queried key and binding flags are clear. -/
theorem hash_compare_ordinary (sk : SecretKey) (E : Finset Query)
    (all : structuredQueries ⊆ E) (seeds rows : Words Address) (base digest : Words E)
    (q : Query) (tag : tagOf q ≠ 3) (safe : ¬ Security.SecretRequest sk q)
    (s : SecBlindGame.State Address)
    (valid : SecBlindGame.Coherent decode (labels (lowHalf seeds) rows)
      (SecTransfer.extend E ∅ base) s)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor (labels (lowHalf seeds) rows)
      (SecTransfer.extend E ∅ base)) (SecBlindGame.request decode (highHalf rows) q s)).run
      (s.seen, false)))
    (clear : out.2.2 = false) :
    out.1.1 = digestHash sk (seededReference E all sk seeds rows base)
      (SecTransfer.extend E ∅ digest) q ∧
      out.2.1 = out.1.2.seen ∧ SecBlindGame.Coherent decode (labels (lowHalf seeds) rows)
        (SecTransfer.extend E ∅ base) out.1.2 := by
  obtain ⟨_, value, seen, coherent, _⟩ := SecBlindGame.request_agrees decode _ _ _ q s false valid out ran clear
  have outside : ¬ DigestRegion sk q := fun h => h.elim tag (fun hp => safe (Or.inr hp))
  rw [digestHash, if_neg outside, seededReference_outside_seed sk E all seeds rows base q
    (fun h => safe (Or.inl h))]
  exact ⟨value, seen, coherent⟩

theorem seededMixed_law {α : Type} (E : Finset Query) (all : structuredQueries ⊆ E)
    (sk : SecretKey) (run : Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun base => run (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let seeds ← $ᵗ Words Address
        let rows ← $ᵗ Words Address
        let ordinary ← $ᵗ Words E
        let digest ← $ᵗ Words E
        run (digestHash sk (seededReference E all sk seeds rows ordinary) (SecTransfer.extend E ∅ digest)))] := by
  rw [seedPlanting E all sk run]
  apply evalSPMF_bind_congr' _
  intro seeds
  apply evalSPMF_bind_congr' _
  intro rows
  have law := (mixTables_uniform sk E (fun base => run (seededReference E all sk seeds rows base))).symm
  simp_rw [seededReference_mix] at law
  exact law

noncomputable def interactionFootprint {α : Type} (p : OracleComp GameSpec α) :
    Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) (fun q _ tail =>
    match q with
    | .inl (.inl _) => Finset.univ.biUnion tail
    | .inl (.inr r) => insert r (Finset.univ.biUnion tail)
    | .inr _ => Finset.univ.biUnion tail) p

set_option backward.isDefEq.respectTransparency true in
def QueryCover {α : Type} (E : Finset Query) (p : OracleComp GameSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ tail =>
    (match q with | .inl (.inr r) => r ∈ E | _ => True) ∧ ∀ x, tail x) p

theorem queryCover_of_footprint {α : Type} (p : OracleComp GameSpec α)
    (E : Finset Query) (covers : interactionFootprint p ⊆ E) : QueryCover E p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind]
    simp only [interactionFootprint, construct_query_bind] at covers
    rcases q with (⟨coin | r⟩ | msg)
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩
    · refine ⟨?_, ?_⟩
      · apply @covers r
        rw [Finset.mem_insert]
        exact Or.inl rfl
      · intro x
        apply ih x
        intro q mem
        apply @covers q
        rw [Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨x, Finset.mem_univ x, mem⟩
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩

noncomputable def gameFootprint (a : V3Adversary) : Finset Query := by
  classical
  exact Finset.univ.biUnion fun pk => interactionFootprint (queryGame a pk)

set_option backward.isDefEq.respectTransparency true in
theorem game_covers (a : V3Adversary) (E : Finset Query) (pk : PublicKey)
    (covers : gameFootprint a ⊆ E) : QueryCover E (queryGame a pk) := by
  classical
  apply queryCover_of_footprint
  intro q hq
  apply @covers q
  rw [gameFootprint, Finset.mem_biUnion]
  exact ⟨pk, Finset.mem_univ pk, hq⟩

noncomputable def addedQueries (a : V3Adversary) (residual : Finset Query) : Finset Query :=
  (structuredQueries ∪ gameFootprint a) ∪ residual

noncomputable def commonQueries (a : V3Adversary) (residual : Finset Query) : Finset Query :=
  SecTransfer.footprint (SecTransfer.count (LongImages.submission.game a) 0) ∪ addedQueries a residual

theorem structured_in_common (a : V3Adversary) (residual : Finset Query) :
    structuredQueries ⊆ commonQueries a residual :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)

theorem game_in_common (a : V3Adversary) (residual : Finset Query) (pk : PublicKey) :
    QueryCover (commonQueries a residual) (queryGame a pk) :=
  game_covers a _ pk (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_right))

theorem residual_in_common (a : V3Adversary) (residual : Finset Query) :
    residual ⊆ commonQueries a residual :=
  Finset.subset_union_right.trans Finset.subset_union_right

noncomputable def plantedRun (a : V3Adversary) (residual : Finset Query) :
    ProbComp (GameOutput × Nat × GameLog × List Query) := do
  let E := commonQueries a residual
  let sk ← $ᵗ SecretKey
  let seeds ← $ᵗ Words Address
  let rows ← $ᵗ Words Address
  let ordinary ← $ᵗ Words E
  let digest ← $ᵗ Words E
  let h := digestHash sk
    (seededReference E (structured_in_common a residual) sk seeds rows ordinary)
    (SecTransfer.extend E ∅ digest)
  idealRun h sk (queryGame a (v3KeygenF h sk)) KEYGEN_CALLS [] []

theorem plantedRun_trace_cost (a : V3Adversary) (residual : Finset Query) (Q : Nat)
    (out : GameOutput × Nat × GameLog × List Query) (ran : out ∈ support (plantedRun a residual))
    (within : out.2.1 ≤ Q) : out.2.2.2.length ≤ Q - KEYGEN_CALLS := by
  simp only [plantedRun, mem_support_bind_iff] at ran
  obtain ⟨sk, _, seeds, _, rows, _, ordinary, _, digest, _, tail⟩ := ran
  have charged := idealRun_trace_cost _ sk _ KEYGEN_CALLS [] [] out tail
  simp only [List.length_nil, Nat.add_zero] at charged
  omega

def splitTables : Words Address ≃ BlindCore.Table Address × SecBlindGame.HighTable Address where
  toFun rows := (lowHalf rows, highHalf rows)
  invFun t := fun d => t.2 d ++ t.1 d
  left_inv rows := funext fun d => BlindCore.splitAnswer.left_inv (rows d)
  right_inv t := by
    apply Prod.ext <;> funext d
    · exact congrArg Prod.fst (BlindCore.splitAnswer.right_inv (t.1 d, t.2 d))
    · exact congrArg Prod.snd (BlindCore.splitAnswer.right_inv (t.1 d, t.2 d))

theorem splitTables_law {α : Type}
    (run : BlindCore.Table Address → SecBlindGame.HighTable Address → ProbComp α) :
    𝒮[($ᵗ Words Address) >>= fun rows => run (lowHalf rows) (highHalf rows)] =
      𝒮[($ᵗ BlindCore.Table Address) >>= fun g => ($ᵗ SecBlindGame.HighTable Address) >>= run g] := by
  have split := evalSPMF_map_bijective_uniform_cross _ splitTables splitTables.bijective
  have layout := Circuit.uniform_product (BlindCore.Table Address) (SecBlindGame.HighTable Address)
  have he := congrArg (fun m => m >>= fun t => 𝒮[run t.1 t.2]) (split.trans layout)
  simpa only [evalSPMF_bind, evalSPMF_map, evalSPMF_pure, bind_map_left, bind_assoc,
    pure_bind, splitTables, Equiv.coe_fn_mk] using he

theorem plantedLabels_law {α : Type}
    (run : BlindCore.Table Address → SecBlindGame.HighTable Address → ProbComp α) :
    𝒮[(do let seeds ← $ᵗ Words Address
           let rows ← $ᵗ Words Address
           run (labels (lowHalf seeds) rows) (highHalf rows))] =
      𝒮[($ᵗ BlindCore.Table Address) >>= fun g => ($ᵗ SecBlindGame.HighTable Address) >>= run g] := by
  calc
    _ = 𝒮[(do
      let s ← $ᵗ BlindCore.Table Address
      let _ ← $ᵗ SecBlindGame.HighTable Address
      let g ← $ᵗ BlindCore.Table Address
      let hi ← $ᵗ SecBlindGame.HighTable Address
      run (fun d => if seedTag d then s d else g d) hi)] := by
      refine Eq.trans ?_ (splitTables_law (fun s _ =>
        ($ᵗ BlindCore.Table Address) >>= fun g => ($ᵗ SecBlindGame.HighTable Address) >>= fun hi =>
          run (fun d => if seedTag d then s d else g d) hi))
      apply evalSPMF_bind_congr' _
      intro seeds
      exact splitTables_law (fun g hi => run (fun d => if seedTag d then lowHalf seeds d else g d) hi)
    _ = _ := by
      have drop (s : BlindCore.Table Address) :
          𝒮[(($ᵗ SecBlindGame.HighTable Address) >>= fun _ =>
            ($ᵗ BlindCore.Table Address) >>= fun g =>
              ($ᵗ SecBlindGame.HighTable Address) >>= fun hi =>
                run (fun d => if seedTag d then s d else g d) hi)] =
          𝒮[(($ᵗ BlindCore.Table Address) >>= fun g =>
              ($ᵗ SecBlindGame.HighTable Address) >>= fun hi =>
                run (fun d => if seedTag d then s d else g d) hi)] := by
        apply evalSPMF_ext
        intro z
        rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      have erase := evalSPMF_bind_congr' ($ᵗ BlindCore.Table Address) drop
      refine erase.trans ?_
      have swap (s g : BlindCore.Table Address) :
          (fun d => if !seedTag d then g d else s d) =
          (fun d => if seedTag d then s d else g d) := by
        funext d
        cases h : seedTag d <;> simp [h]
      have law := mix_uniform (fun d => !seedTag d)
        (fun g => ($ᵗ SecBlindGame.HighTable Address) >>= run g)
      simp_rw [swap] at law
      exact law

open private tableDraw from ShrincsGolfCandidate.V3.SecTransfer in
theorem idealExperiment_planted (a : V3Adversary) (residual : Finset Query) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment LongImages.submission Security.entries a (addedQueries a residual)] =
      Pr[CutWin Won Q | plantedRun a residual] := by
  let E := commonQueries a residual
  let run (sk : SecretKey) (h : Hash) :=
    (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0
  let H (sk : SecretKey) (seeds rows : Words Address) (ordinary digest : Words E) :=
    digestHash sk (seededReference E (structured_in_common a residual) sk seeds rows ordinary)
      (SecTransfer.extend E ∅ digest)
  let fixed := do
    let sk ← $ᵗ SecretKey
    let seeds ← $ᵗ Words Address
    let rows ← $ᵗ Words Address
    let ordinary ← $ᵗ Words E
    let digest ← $ᵗ Words E
    run sk (H sk seeds rows ordinary digest)
  have law : 𝒮[SecTransfer.idealExperiment LongImages.submission Security.entries a (addedQueries a residual)]
      = 𝒮[fixed] := by
    unfold SecTransfer.idealExperiment
    simp only [SecTransfer.specGame_run_key, tableDraw]
    change 𝒮[(($ᵗ Words E) >>= fun base => ($ᵗ SecretKey) >>= fun sk =>
      run sk (SecTransfer.extend E ∅ base))] = _
    rw [evalSPMF_bind_bind_swap]
    exact evalSPMF_bind_congr' _ fun sk =>
      seededMixed_law E (structured_in_common a residual) sk (run sk)
  rw [← probEvent_evalSPMF, law, probEvent_evalSPMF]
  unfold fixed plantedRun
  simp only [probEvent_bind_eq_expectedValue]
  apply expectedValue_congr_of_support
  intro sk _
  apply expectedValue_congr_of_support
  intro seeds _
  apply expectedValue_congr_of_support
  intro rows _
  apply expectedValue_congr_of_support
  intro ordinary _
  apply expectedValue_congr_of_support
  intro digest _
  exact ideal_event (H sk seeds rows ordinary digest) sk a Q

/- Certificate for a bounded final counter reconstruction. -/

def ReservedSecurity (sub : Submission) : Prop :=
  ∀ (a : Adversary sub.sizes) (q : Nat), 1 ≤ q →
    Pr[fun r => r.1=true ∧ r.2 ≤ q+65536 | sub.securityExperiment a] ≤
      (q : ENNReal)/2^SECURITY_BITS

theorem v3_security_of_bounded_ideal_reserved (href : V3OutputRefines) (hcalls : V3CallsLowerBound)
    (bound : ∀ (a : Adversary LongImages.submission.sizes) (Q : Nat),
      Spec.KEYGEN_CALLS ≤ Q → Q < 2^128 →
      ∃ extra : Finset Query,
        Pr[fun r => r.1=true ∧ r.2 ≤ Q | SecTransfer.idealExperiment LongImages.submission Security.entries a extra] ≤
        ((Q-65536 : Nat) : ENNReal)/2^SECURITY_BITS) : ReservedSecurity LongImages.submission := by
  intro a q hq
  by_cases trivialBudget : 2^127 ≤ q
  · refine probEvent_le_one.trans ?_
    have h : (2:ENNReal)^127 ≤ (q:ENNReal) := by exact_mod_cast trivialBudget
    have hn : (2:ENNReal)^127 ≠ 0 := pow_ne_zero _ (by norm_num)
    have ht : (2:ENNReal)^127 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [SECURITY_BITS,div_eq_mul_inv]
    exact (ENNReal.mul_inv_cancel hn ht).ge.trans (mul_le_mul' h le_rfl)
  · by_cases enough : Spec.KEYGEN_CALLS ≤ q+65536
    · obtain ⟨extra,h⟩ := bound a (q+65536) enough (by omega)
      exact (Security.experiment_dom href hcalls a extra (q+65536)).trans (by simpa using h)
    · rw [Security.security_below_keygen href hcalls a (q+65536) (Nat.lt_of_not_ge enough)]
      exact zero_le


end ShrincsGolfCandidate.V3.SecFinish
