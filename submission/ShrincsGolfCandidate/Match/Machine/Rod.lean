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

/-- Fields of a metadata row. Field 7: the offers of the tree below (layer 0: the few-time top, `mTop 4`). The last one is unused. -/
def metaRow (l : Nat) : List Nat :=
  [htHeight l, htN l, htBitOffset l, htL l, htW l, htV l, htCarryT l, if l = 0 then mTop 4 else mTop (l - 1), K_HIT_144 * htCarryT l, N_HTX l % 2 ^ 64, N_HTX l / 2 ^ 64,
   2 ^ 175 / N_HTX l, dpA l, htDeep l, slotA (1 + htChainOff l), 0]
theorem roWords_meta : ∀ l < 4, ∀ i < 16, roWords.getD (16 * l + i) 0 = BitVec.ofNat 64 ((metaRow l).getD i 0) := by decide +kernel

theorem MetaAt.get {s : MachineState} {m : Word} {l i : Nat} (h : MetaAt s m l) (hl : l < 4) (hi : i < 16) :
    s.getMem (m + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := (h i hi).trans (roWords_meta l hl i hi)

theorem RodataAt.meta {s : MachineState} (h : RodataAt s) {l : Nat} (hl : l < 4) : MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := fun i hi => by
  rw [← h (16 * l + i) (by omega), ← BitVec.ofNat_add]
  congr 2; omega

/-- Constants of `check_hmsg`, and the radices of the small part before the first 144. -/
theorem roWords_hmsg : (roWords.drop 64).take 8 = [HMSG_Q1 * HMSG_BASE, HMSG_Q2 * HMSG_MID, HMSG_BASE, HMSG_MID, HMSG_Q3, HMSG_K * HMSG_T, HMSG_T,
    HMSG_Q3 * HMSG_MID].map (BitVec.ofNat 64) := by decide +kernel
theorem roWords_head : (roWords.drop 72).take 17 = (smallRad.take 17).map (BitVec.ofNat 64) := by decide +kernel

/-- Row of `RO_SB` for a route: 1 if the leaf of layer 1 is shallow, plus 2 if that of layer 3 is. -/
def routeRow (p : HTPos) : Nat := shallow 1 p.lf1.val + 2 * shallow 3 p.lf3.val
theorem roBytes_slots : ∀ a < 2, ∀ b < 2, (roBytes.drop (RO_SB - RODATA_LO + 36 * (a + 2 * b))).take 36 =
    ((List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
      (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
        if j + 1 ≤ 1 then 0 else mBit l (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))).map (BitVec.ofNat 8) := by decide +kernel

theorem ro_len : roBytes.length = 1424 := by decide +kernel
theorem ro_words : ∀ i < 178, bytesToWordLE ((roBytes.drop (8 * i)).take 8) = roWords.getD i 0 := by decide +kernel

/-- The data section of the verifier: the tables of the digest decoder (`RO_R0`, `RO_R1`, `RO_MT`), then the rows (`RODATA_LO`). The stack starts below `RO_R0`. -/
theorem r0_len : r0Bytes.length = 512 := by decide +kernel
theorem r1_len : r1Bytes.length = 512 := by decide +kernel
theorem mt_len : mtBytes.length = 256 := by decide +kernel
theorem vf_len : vfData.length = 2704 := by
  rw [vfData, List.length_append, List.length_append, List.length_append, r0_len, r1_len, mt_len, ro_len]

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt RO_R0 vfData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 RO_R0) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) vfData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

theorem r0_at {i : Nat} (hi : i < 64) : (RodInit.dataSt RO_R0 vfData).getMem (BitVec.ofNat 64 (RO_R0 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8) := by
  refine (RodInit.load_word _ i RO_R0 _ (by rw [vf_len]; decide) (by rw [vf_len]; omega)).trans ?_
  rw [vfData, List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by rw [r0_len]; omega), List.take_append_of_le_length (by rw [List.length_drop, r0_len]; omega)]

theorem r1_at {i : Nat} (hi : i < 64) : (RodInit.dataSt RO_R0 vfData).getMem (BitVec.ofNat 64 (RO_R1 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8) := by
  have e : RO_R1 + 8 * i = RO_R0 + 8 * (64 + i) := by simp only [RO_R1, RO_R0]; omega
  rw [e]
  refine (RodInit.load_word _ (64 + i) RO_R0 _ (by rw [vf_len]; decide) (by rw [vf_len]; omega)).trans ?_
  rw [vfData, List.append_assoc, List.append_assoc, show 8 * (64 + i) = r0Bytes.length + 8 * i by rw [r0_len]; omega, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length (by rw [r1_len]; omega), List.take_append_of_le_length (by rw [List.length_drop, r1_len]; omega)]

theorem mt_at {i : Nat} (hi : i < 32) : (RodInit.dataSt RO_R0 vfData).getMem (BitVec.ofNat 64 (RO_MT + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8) := by
  have e : RO_MT + 8 * i = RO_R0 + 8 * (128 + i) := by simp only [RO_MT, RO_R0]; omega
  rw [e]
  refine (RodInit.load_word _ (128 + i) RO_R0 _ (by rw [vf_len]; decide) (by rw [vf_len]; omega)).trans ?_
  rw [vfData, List.append_assoc, List.append_assoc, show 8 * (128 + i) = r0Bytes.length + (r1Bytes.length + 8 * i) by rw [r0_len, r1_len]; omega,
    ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length (by rw [mt_len]; omega), List.take_append_of_le_length (by rw [List.length_drop, mt_len]; omega)]

theorem ro_at {i : Nat} (hi : i < 178) : (RodInit.dataSt RO_R0 vfData).getMem (BitVec.ofNat 64 (RODATA_LO + 8 * i)) = roWords.getD i 0 := by
  have e : RODATA_LO + 8 * i = RO_R0 + 8 * (160 + i) := by simp only [RODATA_LO, RO_R0]; omega
  rw [e]
  refine (RodInit.load_word _ (160 + i) RO_R0 _ (by rw [vf_len]; decide) (by rw [vf_len]; omega)).trans ?_
  rw [vfData, show 8 * (160 + i) = (r0Bytes ++ r1Bytes ++ mtBytes).length + 8 * i by rw [List.length_append, List.length_append, r0_len, r1_len, mt_len]; omega,
    ← List.drop_drop, List.drop_left]
  exact ro_words i hi

theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      RodataAt s ∧ ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hk' : RO_R0 = 0xfff570 := rfl
  rw [verify_fold]
  set d := RodInit.dataSt RO_R0 vfData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 RO_R0)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2839 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 S_BYTES _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), fun i hi => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * i)).toNat = RODATA_LO + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact ro_at hi
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero RO_R0 2704 _ _ vf_len (by decide) h'

end ShrincsGolfCandidate.S2769.Machine
