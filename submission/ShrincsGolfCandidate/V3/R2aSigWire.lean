import ShrincsGolfCandidate.V3.VerifyUnpack
import ShrincsGolfCandidate.R2a.Spec

/-!
# R2a wire <-> `R2a.Spec.Sig` (the R2a analog of B1's `decodeSigC` / `encodeSigC`)

`decodeSig` is total: it assembles a `Sig` from the unpack's field values (`UnpackSpec.Field.lo/hi`, the base-5
digits, the counters). The verifier rejects exactly the non-`canonical` wires (`VerifyUnpack.unpack_reject`); on
canonical wires the post-unpack slot memory is the V3 slot layout of `decodeSig b` (`slot_lo`, `slot_hi`,
`slot_node`, `mask_bit`, `ctr_word`).
-/

namespace ShrincsGolfCandidate.V3.R2aSigWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.V3 Rv RvCommon UnpackSpec VerifyUnpack
open ShrincsGolfCandidate.R2a.Spec ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits

set_option maxRecDepth 100000

abbrev Wire := UnpackSpec.Wire

/-- The table field stored in slot `k` (slot `k` sits at `0x80 + 16 k`). -/
def fieldAt (k : Nat) : Field := (fields.find? (fun f => f.slot == k)).getD ⟨0, 0, 0, 0, 0, 0, 0⟩

def nodeOf (b : Wire) (k : Nat) : Node := ((fieldAt k).lo b, (fieldAt k).hi b)
def topOf (b : Wire) (k : Nat) : BitVec 1 := BitVec.ofNat 1 (digit b (fieldAt k).dig / 4)
def chainOf (b : Wire) (k : Nat) : Node129 := ((fieldAt k).lo b, (fieldAt k).hi b, topOf b k)

def wotsSlot : Fin 4 → Nat
  | ⟨0, _⟩ => 60
  | ⟨1, _⟩ => 89
  | ⟨2, _⟩ => 121
  | ⟨3, _⟩ => 150

def authSlot : Fin 4 → Nat
  | ⟨0, _⟩ => 80
  | ⟨1, _⟩ => 111
  | ⟨2, _⟩ => 141
  | ⟨3, _⟩ => 173

def ctrPos : Fin 4 → Nat
  | ⟨0, _⟩ => 23276
  | ⟨1, _⟩ => 23299
  | ⟨2, _⟩ => 23322
  | ⟨3, _⟩ => 23345

/-- The signature a wire encodes (total; the verifier additionally requires `canonical`). -/
def decodeSig (b : Wire) : Sig where
  rand := nodeOf b 0
  uPath j := nodeOf b (1 + j.val)
  bgs6 r := ⟨chainOf b (5 + 7 * r.val), fun j => chainOf b (5 + 7 * r.val + 1 + j.val)⟩
  bgs7 := ⟨chainOf b 54, fun j => chainOf b (55 + j.val)⟩
  ht l := ⟨fun c => chainOf b (wotsSlot l + c.val), fun h => nodeOf b (authSlot l + h.val),
    BitVec.ofNat (htCtrBits l) (bitsW b (ctrPos l) (htCtrBits l)).toNat⟩
  ctrFts := BitVec.ofNat 24 (bitsW b 23252 24).toNat

/-- Canonical wires: every base-5 limb below `5^k` and the pad bit zero. -/
def canonical (b : Wire) : Prop := UnpackSpec.canonical b

/-! ### The table facts -/

theorem fieldAt_spec : ((List.range 182).all fun k =>
    (fields.find? (fun f => f.slot == k)).isSome && (fieldAt k).slot == k) = true := by
  decide +kernel

theorem fieldAt_mem {k : Nat} (hk : k < 182) : fieldAt k ∈ fields ∧ (fieldAt k).slot = k := by
  have h := fieldAt_spec
  rw [List.all_eq_true] at h
  have hk' := h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hk'
  obtain ⟨hs, hslot⟩ := hk'
  refine ⟨?_, hslot⟩
  unfold fieldAt
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  rw [hf, Option.getD_some]
  exact List.mem_of_find?_eq_some hf

/-! ### Post-unpack slot memory = the slot layout of `decodeSig b` -/

section
variable (msg : Message) (pk : PublicKey) (b : Wire) (hc : canonical b)

theorem slot_lo {k : Nat} (hk : k < 182) :
    (st9 msg pk b).getMem (BitVec.ofNat 64 (0x80 + 16 * k)) = (fieldAt k).lo b := by
  obtain ⟨hm, hs⟩ := fieldAt_mem hk
  have := (post_accept msg pk b).lo _ hm
  rw [Field.loAddr, hs] at this
  exact this

theorem slot_hi {k : Nat} (hk : k < 182) :
    (st9 msg pk b).getMem (BitVec.ofNat 64 (0x88 + 16 * k)) = (fieldAt k).hi b := by
  obtain ⟨hm, hs⟩ := fieldAt_mem hk
  have := (post_accept msg pk b).hi _ hm
  rw [Field.hiAddr, hs] at this
  exact this

theorem slot_node {k : Nat} (hk : k < 182) :
    ((st9 msg pk b).getMem (BitVec.ofNat 64 (0x80 + 16 * k)),
      (st9 msg pk b).getMem (BitVec.ofNat 64 (0x88 + 16 * k))) = nodeOf b k := by
  rw [slot_lo msg pk b hk, slot_hi msg pk b hk]; rfl

theorem ctr_word {p : Word × Nat × Nat} (hp : p ∈ ctrT) :
    (st9 msg pk b).getMem p.1 = bitsW b p.2.1 p.2.2 := (post_accept msg pk b).ctr p hp

end

/-! ### Chain-top masks: bit `j` of a run's mask word is that node's top bit (`digit / 4`) -/

theorem digit_lt (b : UnpackSpec.Wire) (i : Nat) : digit b i < 5 := by unfold digit; exact Nat.mod_lt _ (by decide)

/-- One mask term has exactly the bit `f.bit`, set iff the digit is 4. -/
theorem term_getLsbD (d bit i : Nat) (hd : d < 5) (hb : bit < 64) (hi : i < 64) :
    ((BitVec.ofNat 64 d >>> 2) <<< bit).getLsbD i = (decide (i = bit) && decide (d / 4 = 1)) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  by_cases h : i < bit
  · simp [h, show ¬ i = bit by omega]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and]
    by_cases he : i = bit
    · subst he
      simp only [Nat.sub_self, Nat.add_zero, decide_true, Bool.true_and]
      have : d.testBit 2 = decide (d / 4 = 1) := by
        interval_cases d <;> decide
      simp only [show (2 : Nat) < 64 from by decide, decide_true, Bool.true_and]
      exact this
    · have hk : d.testBit (2 + (i - bit)) = false := by
        apply Nat.testBit_lt_two_pow
        calc d < 5 := hd
          _ ≤ 2 ^ (2 + (i - bit)) := by
            have : 3 ≤ 2 + (i - bit) := by omega
            calc 5 ≤ 2 ^ 3 := by decide
              _ ≤ 2 ^ (2 + (i - bit)) := Nat.pow_le_pow_right (by decide) this
      simp [he, hk]

theorem maskVal_getLsbD (b : UnpackSpec.Wire) : ∀ (fs : List Field) (acc : Word) (i : Nat), i < 64 →
    (∀ f ∈ fs, f.bit < 64) →
    (maskVal b fs acc).getLsbD i =
      (acc.getLsbD i || fs.any (fun f => decide (i = f.bit) && decide (digit b f.dig / 4 = 1)))
  | [], acc, i, _, _ => by simp [maskVal]
  | f :: fs, acc, i, hi, hb => by
    simp only [maskVal]
    rw [maskVal_getLsbD b fs _ i hi (fun g hg => hb g (List.mem_cons_of_mem _ hg)), BitVec.getLsbD_or,
      term_getLsbD _ _ _ (digit_lt b _) (hb f List.mem_cons_self) hi]
    simp only [List.any_cons, Bool.or_assoc]

/-- A run whose bits are `start, start + 1, ...`: the `any` picks the field at `i - start`. -/
theorem any_run (P : Field → Bool) (dflt : Field) : ∀ (fs : List Field) (start i : Nat),
    fs.map (·.bit) = List.range' start fs.length →
    fs.any (fun f => decide (i = f.bit) && P f) =
      (decide (start ≤ i ∧ i < start + fs.length) && P (fs.getD (i - start) dflt))
  | [], start, i, _ => by simp
  | f :: fs, start, i, hb => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hb
    obtain ⟨hf, hrest⟩ := hb
    rw [List.any_cons, any_run P dflt fs (start + 1) i hrest, hf, List.length_cons]
    rcases Nat.lt_trichotomy i start with h | h | h
    · simp [show ¬ i = start by omega, show ¬ (start ≤ i) by omega, show ¬ (start + 1 ≤ i) by omega]
    · subst h
      simp
    · rw [show i - start = (i - (start + 1)) + 1 by omega, List.getD_cons_succ]
      simp [show ¬ i = start by omega, show start ≤ i by omega, show start + 1 ≤ i by omega,
        show (i < start + (fs.length + 1)) ↔ (i < start + 1 + fs.length) by omega]

theorem mask_flag (b : UnpackSpec.Wire) (fs : List Field) (dflt : Field) (hb : ∀ f ∈ fs, f.bit < 64)
    (hrun : fs.map (·.bit) = List.range' 0 fs.length) (hlen : fs.length ≤ 64) (j : Nat) (hj : j < fs.length) :
    ((maskVal b fs 0) >>> j) &&& 1 = BitVec.ofNat 64 (digit b (fs.getD j dflt).dig / 4) := by
  have hd := digit_lt b (fs.getD j dflt).dig
  have hq : digit b (fs.getD j dflt).dig / 4 ≤ 1 := by omega
  have hj64 : j < 64 := by omega
  have hbit := maskVal_getLsbD b fs 0 j hj64 hb
  rw [any_run _ dflt fs 0 j hrun] at hbit
  simp only [Nat.zero_le, true_and, Nat.zero_add, hj, decide_true, Bool.true_and, Nat.sub_zero] at hbit
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hk, decide_true,
    Bool.true_and]
  generalize digit b (fs.getD j dflt).dig / 4 = q at hq hbit ⊢
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.add_zero, hbit]
    interval_cases q <;> simp
  · interval_cases q <;> simp [hk0, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hk0)]


theorem topBit64_topOf (b : UnpackSpec.Wire) (k : Nat) :
    topBit64 (topOf b k) = BitVec.ofNat 64 (digit b (fieldAt k).dig / 4) := by
  have hd := digit_lt b (fieldAt k).dig
  unfold topBit64 topOf
  congr 1
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

def dfltField : Field := ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem runs_shape : (fieldsB.map (·.bit) = List.range' 0 55 ∧ fieldsW0.map (·.bit) = List.range' 0 20 ∧
    fieldsW1.map (·.bit) = List.range' 0 22 ∧ fieldsW2.map (·.bit) = List.range' 0 20 ∧
    fieldsW3.map (·.bit) = List.range' 0 23) ∧
    (fieldsB.length = 55 ∧ fieldsW0.length = 20 ∧ fieldsW1.length = 22 ∧ fieldsW2.length = 20 ∧
      fieldsW3.length = 23) := by decide +kernel

theorem runs_slots : ((List.range 55).all fun i => (fieldsB.getD i dfltField).dig == (fieldAt (5 + i)).dig) &&
    ((List.range 20).all fun c => (fieldsW0.getD c dfltField).dig == (fieldAt (60 + c)).dig) &&
    ((List.range 22).all fun c => (fieldsW1.getD c dfltField).dig == (fieldAt (89 + c)).dig) &&
    ((List.range 20).all fun c => (fieldsW2.getD c dfltField).dig == (fieldAt (121 + c)).dig) &&
    ((List.range 23).all fun c => (fieldsW3.getD c dfltField).dig == (fieldAt (150 + c)).dig) = true := by
  decide +kernel

theorem sub_bits {fs : List Field} (hsub : ∀ f ∈ fs, f ∈ fields) : ∀ f ∈ fs, f.bit < 64 := by
  intro f hf
  have h := fields_ok
  rw [List.all_eq_true] at h
  have := h f (hsub f hf)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

section Flags
variable (msg : Message) (pk : PublicKey) (b : Wire)

/-- BGS node `i` (slot `5 + i`): bit `i` of the mask word `0x2408` is its top bit. -/
theorem bgs_flag {i : Nat} (hi : i < 55) :
    ((st9 msg pk b).getMem 0x2408 >>> i) &&& 1 = topBit64 (topOf b (5 + i)) := by
  have hm := (post_accept msg pk b).mask (0x2408, fieldsB) (by simp [maskWords])
  simp only at hm
  rw [hm, mask_flag b fieldsB dfltField (sub_bits (sub_fields _ (by simp)))
    (by rw [runs_shape.2.1]; exact runs_shape.1.1) (by rw [runs_shape.2.1]; decide) i (by rw [runs_shape.2.1]; exact hi),
    topBit64_topOf]
  have h := runs_slots
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [h.1.1.1.1 i hi]

theorem wots_flag_run (fs : List Field) (n slot0 : Nat) (addr : Word) (hp : (addr, fs) ∈ maskWords)
    (hsub : ∀ f ∈ fs, f ∈ fields) (hshape : fs.map (·.bit) = List.range' 0 n) (hlen : fs.length = n)
    (hn : n ≤ 64) (hslots : ((List.range n).all fun c => (fs.getD c dfltField).dig == (fieldAt (slot0 + c)).dig) = true)
    {c : Nat} (hc : c < n) :
    ((st9 msg pk b).getMem addr >>> c) &&& 1 = topBit64 (topOf b (slot0 + c)) := by
  have hm := (post_accept msg pk b).mask (addr, fs) hp
  simp only at hm
  rw [hm, mask_flag b fs dfltField (sub_bits hsub) (by rw [hlen]; exact hshape) (by omega) c (by omega),
    topBit64_topOf]
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hslots
  rw [hslots c hc]

/-- WOTS layer `l`, chain `c` (slot `wotsSlot l + c`): bit `c` of `0x2410 + 8 l` is its top bit. -/
theorem wots_flag (l : Fin 4) {c : Nat} (hc : c < htL l) :
    ((st9 msg pk b).getMem (BitVec.ofNat 64 (0x2410 + 8 * l.val)) >>> c) &&& 1 =
      topBit64 (topOf b (wotsSlot l + c)) := by
  have h := runs_slots
  simp only [Bool.and_eq_true] at h
  have hs := runs_shape
  fin_cases l
  · exact wots_flag_run msg pk b fieldsW0 20 60 0x2410 (by simp [maskWords]) (sub_fields _ (by simp)) hs.1.2.1
      hs.2.2.1 (by decide) h.1.1.1.2 (by simpa [htL, htLLo, htLHi] using hc)
  · exact wots_flag_run msg pk b fieldsW1 22 89 0x2418 (by simp [maskWords]) (sub_fields _ (by simp)) hs.1.2.2.1
      hs.2.2.2.1 (by decide) h.1.1.2 (by simpa [htL, htLLo, htLHi] using hc)
  · exact wots_flag_run msg pk b fieldsW2 20 121 0x2420 (by simp [maskWords]) (sub_fields _ (by simp)) hs.1.2.2.2.1
      hs.2.2.2.2.1 (by decide) h.1.2 (by simpa [htL, htLLo, htLHi] using hc)
  · exact wots_flag_run msg pk b fieldsW3 23 150 0x2428 (by simp [maskWords]) (sub_fields _ (by simp)) hs.1.2.2.2.2
      hs.2.2.2.2.2 (by decide) h.2 (by simpa [htL, htLLo, htLHi] using hc)

end Flags

end ShrincsGolfCandidate.V3.R2aSigWire
