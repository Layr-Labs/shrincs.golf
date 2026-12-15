import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # The data section and the initial state of the verifier -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Fields of a metadata row. Field 7: the offers of the tree below (layer 0: the few-time top, `mTop 4`). Field 15 stays zero on every layer. -/
def metaRow (l : Nat) : List Nat :=
  [htHeight l, htN l, htBitOffset l, htL l, htW l, htV l, htCarryT l, if l = 0 then mTop 4 else mTop (l - 1), K_HIT_144 * htCarryT l, N_HTX l % 2 ^ 64, N_HTX l / 2 ^ 64,
   2 ^ 175 / N_HTX l, dpA l, htDeep l, slotA (1 + htChainOff l), dblN l]
theorem roWords_meta : ∀ l < 4, ∀ i < 16, roWords.getD (16 * l + i) 0 = BitVec.ofNat 64 ((metaRow l).getD i 0) := by decide +kernel

theorem MetaAt.get {s : MachineState} {m : Word} {l i : Nat} (h : MetaAt s m l) (hl : l < 4) (hi : i < 16) :
    s.getMem (m + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := (h i hi).trans (roWords_meta l hl i hi)

theorem RodataAt.meta {s : MachineState} (h : RodataAt s) {l : Nat} (hl : l < 4) : MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := fun i hi => by
  rw [← h (16 * l + i) (by omega), ← BitVec.ofNat_add]
  congr 2; omega

/-- Compact 8-dword metadata row for layer parity `p = l % 2` in Verify R2 (`0xfffc00` / `0xfffc40`). -/
def vfMetaRow (p : Nat) : List Nat :=
  [if p = 0 then 8 else 9, htL p, htW p - 1,
   dpA p + 0x200 + (htL p - 11) * 0x2000 + 8 * htV p,
   htCarryT p, N_HTX p % 2 ^ 64, N_HTX p / 2 ^ 64,
   dpA p + 0x200 + 0x16000]

/-- Compact verifier metadata row for parity `p` at `m`. -/
def VfMetaAt (s : MachineState) (m : Word) (p : Nat) : Prop :=
  ∀ i < 8, s.getMem (m + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((vfMetaRow p).getD i 0)

theorem vfRoWords_meta : ∀ p < 2, ∀ i < 8, vfRoWords.getD (8 * p + i) 0 = BitVec.ofNat 64 ((vfMetaRow p).getD i 0) := by decide +kernel
theorem vfRoWords_deep : ∀ l < 4, vfRoWords.getD (16 + l) 0 = BitVec.ofNat 64 (htDeep l) := by decide +kernel
theorem vfRoWords_khit : vfRoWords.getD 20 0 = BitVec.ofNat 64 K_HIT_144 := by decide +kernel
theorem vfRoWords_hmsg : (vfRoWords.drop 21).take 5 = [HMSG_BASE, HMSG_MID, HMSG_Q3, HMSG_K * HMSG_T, HMSG_T].map (BitVec.ofNat 64) := by decide +kernel
theorem vfRoWords_head13 : (vfRoWords.drop 26).take 13 = ((smallRad.drop 4).take 13).map (BitVec.ofNat 64) := by decide +kernel

theorem VfRodataAt.meta {s : MachineState} (h : VfRodataAt s) {p : Nat} (hp : p < 2) :
    VfMetaAt s (BitVec.ofNat 64 (VF_RO_LO + 64 * p)) p := fun i hi => by
  rw [← BitVec.ofNat_add, show VF_RO_LO + 64 * p + 8 * i = VF_RO_LO + 8 * (8 * p + i) by omega,
    h.1 (8 * p + i) (by omega), vfRoWords_meta p hp i hi]

theorem VfRodataAt.deep {s : MachineState} (h : VfRodataAt s) {l : Nat} (hl : l < 4) :
    s.getMem (BitVec.ofNat 64 (0xfffc80 + 8 * l)) = BitVec.ofNat 64 (htDeep l) := by
  have h1 := h.1 (16 + l) (by omega)
  rw [show VF_RO_LO + 8 * (16 + l) = 0xfffc80 + 8 * l by unfold VF_RO_LO; omega] at h1
  exact h1.trans (vfRoWords_deep l hl)

theorem VfRodataAt.khit {s : MachineState} (h : VfRodataAt s) :
    s.getMem 0xfffca0#64 = BitVec.ofNat 64 K_HIT_144 := by
  have h1 := h.1 20 (by omega)
  exact h1.trans vfRoWords_khit

/-- Constants of `check_hmsg`, and the radices of the small part through the guard digit. -/
theorem roWords_hmsg : (roWords.drop 64).take 8 = [HMSG_Q1 * HMSG_BASE, HMSG_Q2 * HMSG_MID, HMSG_BASE, HMSG_MID, HMSG_Q3, HMSG_K * HMSG_T, HMSG_T,
    HMSG_Q3 * HMSG_MID].map (BitVec.ofNat 64) := by decide +kernel
theorem roWords_head : (roWords.drop 72).take 17 = (smallRad.take 17).map (BitVec.ofNat 64) := by decide +kernel

/-- Row of `RO_SB` for a route: 1 if the leaf of layer 1 is shallow, plus 2 if that of layer 3 is. -/
def routeRow (p : HTPos) : Nat := shallow 1 p.lf1.val + 2 * shallow 3 p.lf3.val
theorem roBytes_slots : ∀ a < 2, ∀ b < 2, (roBytes.drop (RO_SB - RODATA_LO + 36 * (a + 2 * b))).take 36 =
    ((List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
      (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
        mBit l (if j + 1 = 1 then htHeight l - 1 else htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))).map (BitVec.ofNat 8) := by decide +kernel

theorem r0_len : r0Bytes.length = 256 := by decide +kernel
theorem r1_len : r1Bytes.length = 256 := by decide +kernel
theorem r14_len : r14Bytes.length = 256 := by decide +kernel
theorem mt_len : mtBytes.length = 256 := by decide +kernel
theorem ro_len : roBytes.length = 1424 := by decide +kernel
theorem ro_words : ∀ i < 178, bytesToWordLE ((roBytes.drop (8 * i)).take 8) = roWords.getD i 0 := by decide +kernel

theorem drop_take_left {a b : List Byte} {k : Nat} (h : k + 8 ≤ a.length) :
    ((a ++ b).drop k).take 8 = (a.drop k).take 8 := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem drop_take_right {a b : List Byte} {k : Nat} (h : a.length ≤ k) :
    ((a ++ b).drop k).take 8 = (b.drop (k - a.length)).take 8 := by
  have hk : k = a.length + (k - a.length) := by omega
  conv_lhs => rw [hk]
  rw [List.drop_length_add_append]

/-- All four weighted FTS lookup tables (bytes `0..254` at `0xfff800..0xfffbfe`) and `VfRodataAt`. -/
def VfTabsAt (s : MachineState) : Prop :=
  (∀ i < 255, s.getByte (BitVec.ofNat 64 (VF_RO_MT + i)) = mtBytes.getD i 0#8) ∧
  (∀ i < 255, s.getByte (BitVec.ofNat 64 (VF_RO_R0 + i)) = r0Bytes.getD i 0#8) ∧
  (∀ i < 255, s.getByte (BitVec.ofNat 64 (VF_RO_R1 + i)) = r1Bytes.getD i 0#8) ∧
  (∀ i < 255, s.getByte (BitVec.ofNat 64 (VF_RO_R14 + i)) = r14Bytes.getD i 0#8) ∧
  VfRodataAt s

theorem VfTabsAt.of_getMem_eq {s t : MachineState} (h : VfTabsAt s) (heq : ∀ a : Word, VF_RO_MT ≤ a.toNat → t.getMem a = s.getMem a) : VfTabsAt t := by
  have hgb : ∀ a : Nat, VF_RO_MT ≤ a → a < 2 ^ 24 → t.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) := fun a h1 h2 => by
    unfold MachineState.getByte; rw [heq]; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; unfold VF_RO_MT at *; omega
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hL : VF_RO_LO = 0xfffc00 := rfl
  have hM : VF_RO_MT = 0xfff800 := rfl
  refine ⟨fun i hi => (hgb _ (by unfold VF_RO_MT; omega) (by unfold VF_RO_MT; omega)).trans (h.1 i hi),
    fun i hi => (hgb _ (by unfold VF_RO_R0 VF_RO_MT; omega) (by unfold VF_RO_R0; omega)).trans (h.2.1 i hi),
    fun i hi => (hgb _ (by unfold VF_RO_R1 VF_RO_MT; omega) (by unfold VF_RO_R1; omega)).trans (h.2.2.1 i hi),
    fun i hi => (hgb _ (by unfold VF_RO_R14 VF_RO_MT; omega) (by unfold VF_RO_R14; omega)).trans (h.2.2.2.1 i hi),
    ⟨fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.2.1 i hi),
     fun i h1 h2 => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.2.2 i h1 h2)⟩⟩

end ShrincsGolfCandidate.S2769.Machine
