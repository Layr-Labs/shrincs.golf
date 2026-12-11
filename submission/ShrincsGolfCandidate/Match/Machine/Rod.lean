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

/-- Constants of `check_hmsg`, and the radices of the small part before the first 136. -/
theorem roWords_hmsg : (roWords.drop 64).take 8 = [HMSG_Q1 * HMSG_BASE, HMSG_Q2 * HMSG_MID, HMSG_BASE, HMSG_MID, HMSG_Q3, HMSG_K * HMSG_T, HMSG_T,
    HMSG_Q3 * HMSG_MID].map (BitVec.ofNat 64) := by decide +kernel
theorem roWords_head : (roWords.drop 72).take 17 = (smallRad.take 17).map (BitVec.ofNat 64) := by decide +kernel

/-- Row of `RO_SB` for a route: 1 if the leaf of layer 1 is shallow, plus 2 if that of layer 3 is. -/
def routeRow (p : HTPos) : Nat := shallow 1 p.lf1.val + 2 * shallow 3 p.lf3.val
theorem roBytes_slots : ∀ a < 2, ∀ b < 2, (roBytes.drop (RO_SB - RODATA_LO + 36 * (a + 2 * b))).take 36 =
    ((List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
      (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
        if j + 1 ≤ 1 then 0 else mBit l (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))).map (BitVec.ofNat 8) := by decide +kernel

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

/-- All four weighted FTS lookup tables and `roWords` in memory at their runtime addresses. -/
def VfTabsAt (s : MachineState) : Prop :=
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8)) ∧
  RodataAt s

theorem VfTabsAt.of_getMem_eq {s t : MachineState} (h : VfTabsAt s) (heq : ∀ a : Word, RO_R0 ≤ a.toNat → t.getMem a = s.getMem a) : VfTabsAt t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  refine ⟨fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.2 i hi)⟩

/-- The 413-byte `vfDataQ` stream at `0xfffe60..0xfffffd` for `RodecQ` and `TailLZ`. -/
def LebAtQ (s : MachineState) : Prop :=
  ∀ i < 413, s.getByte (BitVec.ofNat 64 (0xfffe60 + i)) = vfDataQ.getD i 0#8

/-- The 565-byte `mtPacked ++ vfDataQ` payload at `0xfffdc8..0xfffffd`, shared by verify and sign `MtExpand`. -/
def MtBootAt (s : MachineState) : Prop :=
  ∀ i < 565, s.getByte (BitVec.ofNat 64 (0xfffdc8 + i)) = (mtPacked ++ vfDataQ).getD i 0#8

theorem MtBootAt.of_getMem_eq {s t : MachineState} (h : MtBootAt s) (heq : ∀ a : Word, 0xfffdc8 ≤ a.toNat → t.getMem a = s.getMem a) : MtBootAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem boot_file_len : vfBootFile.length = 573 := by decide +kernel

theorem boot_data_at : MtBootAt (RodInit.dataSt 0xfffdc0 vfBootFile) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffdc0) vfBootFile (by decide)
    (by rw [boot_file_len]; decide) (8 + i) (by rw [boot_file_len]; omega)
  rw [bv_ofNat_add, show 0xfffdc0 + (8 + i) = 0xfffdc8 + i by omega] at h
  rw [h]
  unfold vfBootFile
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    have hl : (mtPacked ++ vfDataQ).length = 565 := by decide +kernel
    omega), Option.getD_some]
  simp only [List.append_assoc, List.getElem_append_right (by simp : (List.replicate 8 (0#8 : Byte)).length ≤ 8 + i),
    List.length_replicate, Nat.add_sub_cancel_left]

/-! Sign's start-up data (16d5e892's format), shared names kept for `SignBoot`. -/
theorem boot_len : sgBootData.length = 704 := by decide +kernel

/-- The `sgVfData` stream at `0xfffe08` (504 bytes: 432 bytes of `Rodec` + 72 bytes of `NibbleTail`). -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 504, s.getByte (BitVec.ofNat 64 (0xfffe08 + i)) = sgVfData.getD i 0#8

/-- The compressed verifier boot stream at `0xfffd40`: 200 bytes of unary FTS tables then 504 bytes of `sgVfData`. -/
def BootAt (s : MachineState) : Prop :=
  ∀ i < 704, s.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = sgBootData.getD i 0#8

theorem BootAt.of_getMem_eq {s t : MachineState} (h : BootAt s) (heq : ∀ a : Word, 0xfffd40 ≤ a.toNat → t.getMem a = s.getMem a) : BootAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffdc0 vfBootFile).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 0xfffdc0#64 := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) vfBootFile).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The initial state of the verifier: compressed boot stream at `0xfffdc0`, inputs in place, zeros below `0xfffdc0`. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffdc0#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      MtBootAt s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  rw [verify_fold]
  set d := RodInit.dataSt 0xfffdc0 vfBootFile with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 0xfffdc0#64).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2838 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2758 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), boot_data_at.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · unfold RO_R0 at h'
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffdc0 573 _ _ boot_file_len (by decide) (by omega)

end ShrincsGolfCandidate.S2769.Machine
