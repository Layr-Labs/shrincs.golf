-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.Defs
set_option debug.skipKernelTC true

/-!
# Verifier path slots

The original layout used a mask. The survive layout stores the node base, the modulus
and the residue of 2^64, so that a sibling can be reconstructed from two limbs.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem posNat_lt (p : HTPos) : p.nat < 2 ^ 37 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

/-- A nonce in the `step` field of a header. -/
theorem hdr_nonce (kind layer idx1 idx2 n : Nat) (hn : n < 128) :
    packHdr0 0 kind layer idx1 idx2 0 0 ||| (BitVec.ofNat 64 n <<< 33) = packHdr0 0 kind layer idx1 idx2 n 0 := by
  unfold packHdr0
  rw [bv_or_shift_eq_add (k := 33) (by omega) (by decide) (by omega)]
  refine congrArg _ ?_
  omega

/-- The nonce of the round-0 owner root in the `idx1` field of its header (`wireRootN`). -/
theorem hdr_root (n : Nat) (hn : n < 4096) :
    packHdr0 0 KIND_BGS_NODE 0 0 0 0 0 ||| (BitVec.ofNat 64 n <<< 16) = packHdr0 0 KIND_BGS_NODE 0 n 0 0 0 := by
  have k5 : KIND_BGS_NODE = 5 := rfl
  unfold packHdr0
  rw [k5, bv_or_shift_eq_add (k := 16) (by norm_num) (by omega) (by omega)]
  refine congrArg _ ?_
  omega

/-- The joined node. -/
def joined (v b : Nat) (cur : Node) : Node := BitVec.ofNat 129 (v + cur.toNat % 2 ^ b)

theorem join_words {v b : Nat} (hb : b ≤ 63) (hv : v % 2 ^ b = 0) (hlt : v + 2 ^ b ≤ 2 ^ 128) (cur : Node) :
    BitVec.ofNat 64 v ||| (BitVec.ofNat 64 (2 ^ b - 1) &&& nodeLo0 cur) = nodeLo0 (joined v b cur) ∧ BitVec.ofNat 64 (v / 2 ^ 64) = nodeLo1 (joined v b cur) ∧
      nodeHiBit (joined v b cur) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hv
  have hr : cur.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  have hn : (joined (2 ^ b * q) b cur).toNat = 2 ^ b * q + cur.toNat % 2 ^ b := by
    unfold joined; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : (nodeLo0 cur).toNat % 2 ^ b = cur.toNat % 2 ^ b := by
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have h64 : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← pow_add]; congr 1; omega
  have hd : (2 ^ b * q + cur.toNat % 2 ^ b) / 2 ^ 64 = 2 ^ b * q / 2 ^ 64 := by
    rw [h64, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hr, Nat.add_zero,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
  have hm : (2 ^ b * q + cur.toNat % 2 ^ b) % 2 ^ 64 = 2 ^ b * (q % 2 ^ (64 - b)) + cur.toNat % 2 ^ b := by
    rw [h64, Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.add_comm]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ b - 1)
      (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, hl,
      nodeLo0, BitVec.extractLsb'_toNat, hn, Nat.shiftRight_zero, hm, h64, Nat.mul_mod_mul_left, Nat.two_pow_add_eq_or_of_lt hr]
  · rw [BitVec.toNat_ofNat, nodeLo1, BitVec.extractLsb'_toNat, hn, Nat.shiftRight_eq_div_pow, hd]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

theorem getD_le {l : List Nat} {c : Nat} (h : ∀ x ∈ l, x ≤ c) (j : Nat) : l.getD j 0 ≤ c := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
theorem mBit_le (t d : Nat) : mBit t d ≤ 19 := getD_le (by unfold mBits; split <;> decide) _
theorem slotBits_le (p : HTPos) (j : Nat) : (slotBits p).getD j 0 ≤ 19 := by
  refine getD_le (fun x hx => ?_) j
  simp only [slotBits, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with ⟨k, -, rfl⟩ | ⟨l, -, k, -, rfl⟩
  · unfold ftsBits; split_ifs <;> [decide; exact mBit_le _ _]
  · unfold layBits; split <;> [exact Nat.zero_le _; exact mBit_le _ _]

theorem slotBase_ok (p : HTPos) (sg : ParsedSig) (hh : ∀ j, sg.hi j < 144) (j : Nat) :
    slotBase p sg j % 2 ^ (slotBits p).getD j 0 = 0 ∧ slotBase p sg j + 2 ^ (slotBits p).getD j 0 ≤ 2 ^ 128 := by
  have hb := slotBits_le p j
  unfold slotBase
  generalize (slotBits p).getD j 0 = b at *
  have h1 := (sg.stream.extractLsb' (slotOff p j) (120 - b)).isLt
  generalize (sg.stream.extractLsb' (slotOff p j) (120 - b)).toNat = x at *
  have h2 : (if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) < 144 := by split_ifs <;> [exact hh _; decide]
  generalize (if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) = y at *
  have h3 : 2 ^ 120 = 2 ^ (120 - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
  constructor
  · rw [h3, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_mod_left]
  · have : (x + 1) * 2 ^ b ≤ 2 ^ 120 := h3 ▸ Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- What the code computes from a slot. -/
theorem SlotAt.join {s : MachineState} {a v b : Nat} (h : SlotAt s a v b) (hb : b ≤ 63) (hv : v % 2 ^ b = 0) (hlt : v + 2 ^ b ≤ 2 ^ 128) (cur : Node) :
    s.getMem (BitVec.ofNat 64 a) ||| (s.getMem (BitVec.ofNat 64 (a + 24)) &&& nodeLo0 cur) = nodeLo0 (joined v b cur) ∧
      s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 (joined v b cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (joined v b cur)) := by
  obtain ⟨h1, h2, h3⟩ := join_words hb hv hlt cur
  rw [h.lo, h.hi, h.mask, h3]; exact ⟨h1, h2, rfl⟩

/-- The built codec's sibling function for clients of the original mask layout. -/
def Legacy.sibAt (p : HTPos) (sg : ParsedSig) (j : Nat) (cur : Node) : Node :=
  joined (slotBase p sg j) ((slotBits p).getD j 0) cur

/-- The mask in the legacy layout reconstructs a power-of-two residue only. -/
theorem SlotsInMem.join {s : MachineState} {p : HTPos} {sg : ParsedSig} (h : SlotsInMem s p sg) (hh : ∀ j, sg.hi j < 144) {j : Nat} (hj : j < 36) (cur : Node) :
    s.getMem (BitVec.ofNat 64 (mnodeA j)) ||| (s.getMem (BitVec.ofNat 64 (mnodeA j + 24)) &&& nodeLo0 cur) = nodeLo0 (Legacy.sibAt p sg j cur) ∧
      s.getMem (BitVec.ofNat 64 (mnodeA j + 8)) = nodeLo1 (Legacy.sibAt p sg j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (Legacy.sibAt p sg j cur)) :=
  (h j hj).join ((slotBits_le p j).trans (by decide)) (slotBase_ok p sg hh j).1 (slotBase_ok p sg hh j).2 cur

namespace Survive

/-- Two limbs reduced by the verifier's five-instruction sequence. -/
def residue (lo hi m factor : Word) : Word :=
  rv64_remu (rv64_remu lo m + rv64_remu hi m * factor) m

theorem residue_eq {m : Nat} (hm : 0 < m) (hu : m ≤ 2^24) {cur : Node} (hc : cur.toNat < 2^128) :
    (residue (nodeLo0 cur) (nodeLo1 cur) (BitVec.ofNat 64 m) (BitVec.ofNat 64 (2^64 % m))).toNat =
      cur.toNat % m := by
  have he : BitVec.ofNat 64 m ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    change m = 0 at this
    omega
  have h0 := Nat.mod_lt (nodeLo0 cur).toNat hm
  have h1 := Nat.mod_lt (nodeLo1 cur).toNat hm
  have hf := Nat.mod_lt (2^64) hm
  have hmul := (Nat.mul_le_mul h1.le hf.le).trans (Nat.mul_le_mul hu hu)
  have heq : (nodeLo0 cur).toNat + (nodeLo1 cur).toNat * 2^64 = cur.toNat := by
    simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [residue, rv64_remu_toNat _ _ he, BitVec.toNat_add, BitVec.toNat_mul,
    rv64_remu_toNat _ _ he, rv64_remu_toNat _ _ he, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (show
      (nodeLo1 cur).toNat % m * (2^64 % m) < 2^64 by omega), Nat.mod_eq_of_lt (show
      (nodeLo0 cur).toNat % m + (nodeLo1 cur).toNat % m * (2^64 % m) < 2^64 by omega)]
  conv_rhs => rw [← heq, Nat.add_mod, Nat.mul_mod]
  rw [Nat.add_mod_mod]

theorem slotMod_le (p : HTPos) {j : Nat} (hj : j < 36) : slotMod p j ≤ 1080 := by
  have bound (f : Fin 4) : ∀ i < 36, (routeMods f).getD i 1 ≤ 1080 := by
    fin_cases f <;> decide +kernel
  rw [slotMod, (route_layout p).1]
  exact bound _ _ hj

theorem slotBase_bound {p : HTPos} {sg : ParsedSig} (hh : ∀ i, sg.hi i < pathRad.getD i.val 0)
    {j : Nat} (hj : j < 36) : slotBase p sg j + slotMod p j ≤ MERKLE_RADIX := by
  have hk := ((slot_order_spec _ (slot_mod_spec p).1).1 j hj).1
  change slotIndex p j < N_MERKLE at hk
  have hhigh : sg.hi ⟨slotIndex p j, hk⟩ < pathRad.getD (slotIndex p j) 0 := hh ⟨_,hk⟩
  have hlow := (sg.stream.extractLsb' (slotOff p j) (slotWidth p j)).isLt
  have hq := Nat.mul_le_mul_right (2 ^ slotWidth p j) hhigh
  rw [Nat.succ_mul] at hq
  have he := ((slot_mod_spec p).2.2 j hj).2
  rw [slotBase, dif_pos hk, ← Nat.succ_mul, Nat.mul_comm, ← he]
  apply Nat.mul_le_mul_left
  change _ ≤ pathRad.getD (slotIndex p j) 0 * 2 ^ slotWidth p j
  omega

/-- Add the residue to the quotient times its modulus, including the low-word carry. -/
theorem join_add {v : Nat} {r : Word} (h : v + r.toNat < 2^128) :
    let lo := BitVec.ofNat 64 v + r
    let hi := BitVec.ofNat 64 (v / 2^64) + (if lo.ult r then 1#64 else 0#64)
    let nd := BitVec.ofNat 129 (v + r.toNat)
    lo = nodeLo0 nd ∧ hi = nodeLo1 nd ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit nd) := by
  intro lo hi nd
  have hn : nd.toNat = v + r.toNat := by unfold nd; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr := r.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [nodeLo0, BitVec.extractLsb'_toNat, hn, Nat.shiftRight_zero]
    unfold lo
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod]
  · simp only [hi, lo, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ult, decide_eq_true_eq,
      nodeLo1, BitVec.extractLsb'_toNat, hn, Nat.shiftRight_eq_div_pow]
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; exact h)]
    rfl

theorem SlotsInMem.join {s : MachineState} {p : HTPos} {sg : ParsedSig}
    (h : SlotsInMem s p sg) (hh : ∀ i, sg.hi i < pathRad.getD i.val 0)
    {j : Nat} (hj : j < 36) {cur : Node} (hc : cur.toNat < 2^128) :
    let load := fun k => s.getMem (BitVec.ofNat 64 (mnodeA j + k))
    let r := residue (nodeLo0 cur) (nodeLo1 cur) (load 16) (load 24)
    let lo := load 0 + r
    lo = nodeLo0 (sibAt p sg j cur) ∧
      load 8 + (if lo.ult r then 1#64 else 0#64) = nodeLo1 (sibAt p sg j cur) ∧
      0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt p sg j cur)) := by
  have slot := h j hj
  have hm := ((slot_mod_spec p).2.2 j hj).1
  have hr := residue_eq hm ((slotMod_le p hj).trans (by decide)) hc
  have hb := slotBase_bound (p := p) hh hj
  have ht := Nat.mod_lt cur.toNat hm
  dsimp only
  simp only [slot.modulusWord, slot.radixResidue, Nat.add_zero, slot.lo, slot.hi, sibAt_eq, ← hr]
  apply join_add
  apply lt_of_lt_of_le _ (show MERKLE_RADIX ≤ 2^128 by decide)
  omega

/-- Product of a two-word quotient and a one-word modulus, modulo 2^128. -/
theorem mul_pair (x : Nat) {m : Nat} (hm : m < 2^64) :
    let lo := BitVec.ofNat 64 x
    let hi := BitVec.ofNat 64 (x / 2^64)
    let factor := BitVec.ofNat 64 m
    lo * factor = BitVec.ofNat 64 (x*m) ∧
      hi * factor + rv64_mulhu lo factor = BitVec.ofNat 64 (x*m / 2^64) := by
  intro lo hi factor
  constructor
  · exact (BitVec.ofNat_mul ..).symm
  · apply BitVec.eq_of_toNat_eq
    have split : x*m = x%2^64*m + 2^64*(x/2^64*m) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
    simp only [lo, hi, factor, BitVec.toNat_add, BitVec.toNat_mul, rv64_mulhu_toNat,
      bv_ofNat_toNat_of_lt hm, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mod_add_mod]
    rw [split, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]

theorem slot_end (p : HTPos) {j : Nat} (hj : j < 36) :
    slotOff p j + slotWidth p j ≤ STREAM_BITS := by
  have step (i : Nat) (hi : i < 36) : slotOff p (i+1) = slotOff p i + slotWidth p i := by
    have h : i < (slotBits p).length := by rw [(stream_route p).1]; exact hi
    simp only [slotOff, slotWidth, List.take_succ_eq_append_getElem h, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  rw [← step j hj, ← (stream_route p).2]
  have mono : ∀ i ≤ 36, j+1 ≤ i → slotOff p (j+1) ≤ slotOff p i := by
    intro i hi h
    induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => rw [step i (by omega)]; exact le_trans (ih (by omega)) (Nat.le_add_right ..)
  exact mono 36 le_rfl hj

theorem slot_slice {raw : Sig} {sg : ParsedSig} (h : decodeSig raw = some sg)
    (p : HTPos) {j : Nat} (hj : j < 36) :
    sg.stream.extractLsb' (slotOff p j) (slotWidth p j) =
      raw.extractLsb' (OFF_STREAM + slotOff p j) (slotWidth p j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ := decodeSig_fields h
  rw [hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := slot_end p hj
  simp only [BitVec.getLsbD_extractLsb', hi, show slotOff p j + i < STREAM_BITS by omega,
    decide_true, Bool.true_and, Nat.add_assoc]

theorem high_digit_bound {raw : Sig} {sg : ParsedSig} (h : decodeSig raw = some sg)
    (i : Fin N_MERKLE) : sg.hi i < pathRad.getD i.val 0 := by
  obtain ⟨ds, dec, _, _, _, _, _, _, _, digits, _⟩ := decodeSig_fields h
  obtain ⟨len, bound⟩ := (FracCodec.valid_iff_getD _ _).mp (FracCodec.encode_of_decodeChecked dec).2
  rw [smallRad_length] at len
  have hi : i.val < 36 := i.isLt
  have drop : smallRad.drop 143 = pathRad := rfl
  rw [digits, ← drop, List.getD_eq_getElem?_getD (l := smallRad.drop 143), List.getElem?_drop]
  exact bound _ (by omega)

private theorem high_digit {x d w : Nat} (hx : x < 2^w) (hw : 64 ≤ w) (hu : w < 128)
    (h : d*2^w + x < 2^128) :
    BitVec.ofNat 64 (x / 2^64) ||| BitVec.ofNat 64 d <<< (w-64) =
      BitVec.ofNat 64 ((d*2^w + x) / 2^64) := by
  have he : 2^w = 2^(w-64) * 2^64 := by rw [← pow_add, Nat.sub_add_cancel hw]
  rw [he, ← Nat.mul_assoc] at h ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide)]
  apply bv_or_shift_eq_add _ (by omega) _
  · exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (he ▸ hx)
  · omega

/-- Arithmetic of the path stores, starting from the wire slice and the digit at
the route's permuted index. The upper product includes the carry from MULHU. -/
theorem slot_product {raw : Sig} {sg : ParsedSig} (h : decodeSig raw = some sg)
    (p : HTPos) {j : Nat} (hj : j < 36)
    (hk : slotIndex p j < N_MERKLE) :
    let w := slotWidth p j
    let x := (raw.extractLsb' (OFF_STREAM + slotOff p j) w).toNat
    let d := sg.hi ⟨slotIndex p j, hk⟩
    let lo := BitVec.ofNat 64 x
    let hi := BitVec.ofNat 64 (x / 2^64) ||| BitVec.ofNat 64 d <<< (w-64)
    let factor := BitVec.ofNat 64 (slotMod p j)
    lo * factor = BitVec.ofNat 64 (slotBase p sg j) ∧
      hi * factor + rv64_mulhu lo factor = BitVec.ofNat 64 (slotBase p sg j / 2^64) := by
  intro w x d lo hi factor
  have eq : slotBase p sg j = (d*2^w + x) * slotMod p j := by
    rw [slotBase, dif_pos hk, slot_slice h p hj]
  have hw : 64 ≤ w ∧ w < 128 := by
    have := slotBits_le p j
    unfold w slotWidth; omega
  have hm := ((slot_mod_spec p).2.2 j hj).1
  have hv : d*2^w + x < 2^128 := by
    have hbound := slotBase_bound (p := p) (high_digit_bound h) hj
    rw [eq] at hbound
    have := Nat.le_mul_of_pos_right (d*2^w + x) hm
    have : MERKLE_RADIX ≤ 2^128 := by decide
    omega
  have hlo : lo = BitVec.ofNat 64 (d*2^w + x) := by
    have he : 2^w = 2^(w-64) * 2^64 := by rw [← pow_add, Nat.sub_add_cancel hw.1]
    unfold lo
    rw [he, ← Nat.mul_assoc, Nat.add_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mul_mod_self_right]
  have hhi : hi = BitVec.ofNat 64 ((d*2^w+x) / 2^64) :=
    high_digit (BitVec.isLt _) hw.1 hw.2 hv
  rw [hlo, hhi, eq]
  exact mul_pair _ ((slotMod_le p hj).trans_lt (by decide))

end Survive
end ShrincsGolfCandidate.S2769.Machine
