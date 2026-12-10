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

/-- The data section of the verifier: the table of the digest decoder (`RO_MT`, 256 bytes), then the rows (`RODATA_LO`). The stack starts below the table. -/
theorem mt_len : mtBytes.length = 256 := by decide +kernel
theorem vf_len : bootData.length = 496 := by decide +kernel
/-- [zV] The stream of the start-up decoder (`Rodec`), at `dataBase = 0xfffe10`. -/
def BootAt (s : MachineState) : Prop := ∀ i < 496, s.getByte (BitVec.ofNat 64 (0xfffe10 + i)) = bootData.getD i 0#8

theorem BootAt.of_getMem_eq {s t : MachineState} (h : BootAt s) (heq : ∀ a : Word, 0xfffe10 ≤ a.toNat → t.getMem a = s.getMem a) : BootAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem leb_data : BootAt (RodInit.dataSt 0xfffe10 bootData) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffe10) bootData (by decide) (by rw [vf_len]; decide) i (by rw [vf_len]; omega)
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [vf_len]; omega), Option.getD_some]

theorem vfQ_len : bootDataQ.length = 400 := by decide +kernel
/-- The packed tables and the two streams of the verifier, at `dataBase = 0xfffe70`. -/
def BootAtQ (s : MachineState) : Prop := ∀ i < 400, s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = bootDataQ.getD i 0#8

theorem BootAtQ.of_getMem_eq {s t : MachineState} (h : BootAtQ s) (heq : ∀ a : Word, 0xfffe70 ≤ a.toNat → t.getMem a = s.getMem a) : BootAtQ t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem leb_dataQ : BootAtQ (RodInit.dataSt 0xfffe70 bootDataQ) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffe70) bootDataQ (by decide) (by rw [vfQ_len]; decide) i (by rw [vfQ_len]; omega)
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [vfQ_len]; omega), Option.getD_some]

/-- The two streams of `vfDataQ`, behind the 24 bytes of `mtPacked`. -/
def LebAtQ (s : MachineState) : Prop := ∀ i < 376, s.getByte (BitVec.ofNat 64 (0xfffe88 + i)) = vfDataQ.getD i 0#8

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffe70 bootDataQ).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 0xfffe70) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) bootDataQ).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- [zV] The initial state: the decoder stream, the packed path widths, the inputs, zeros below the table. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffe70#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      BootAtQ s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_MT → s.getMem a = 0 := by
  rw [verify_fold]
  set d := RodInit.dataSt 0xfffe70 bootDataQ with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 0xfffe70)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2840 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2760 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), leb_dataQ.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffe70 400 _ _ vfQ_len (by decide) (by unfold RO_MT at h'; omega)

def LebAt (s : MachineState) : Prop := ∀ i < 472, s.getByte (BitVec.ofNat 64 (0xfffe28 + i)) = vfData.getD i 0#8

end ShrincsGolfCandidate.S2769.Machine
