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

/-- Fields of a metadata row. Field 7: offers of the few-time top for layer 0; in layers 1 to 3 the offers of the tree below. The last one is unused. -/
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

theorem vf_len : vfData.length = 576 := by decide +kernel
/-- The raw dwords at the end of `vfData` are those of the table. -/
theorem vf_tail : ∀ i, 54 ≤ i → i < 72 → bytesToWordLE ((vfData.drop (8 * i)).take 8) = roWords.getD (i + 106) 0 := by decide +kernel

/-- [zV] The stream of the start-up decoder (`Rodec`), at `dataBase = 0xfffdc0`. -/
def LebAt (s : MachineState) : Prop := ∀ i < 432, s.getByte (BitVec.ofNat 64 (0xfffdc0 + i)) = vfData.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s) (heq : ∀ a : Word, 0xfffdc0 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem leb_data : LebAt (RodInit.dataSt 0xfffdc0 vfData) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffdc0) vfData (by decide) (by rw [vf_len]; decide) i (by rw [vf_len]; omega)
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [vf_len]; omega), Option.getD_some]

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffdc0 vfData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 0xfffdc0) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) vfData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- [zV] The initial state: the decoder stream, the raw dwords of the table from 160 on, the inputs, zeros below the table. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffdc0#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      LebAt s ∧ (∀ k, 160 ≤ k → k < 178 → s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * k)) = roWords.getD k 0) ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0 := by
  rw [verify_fold]
  set d := RodInit.dataSt 0xfffdc0 vfData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 0xfffdc0)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2841 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2761 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), leb_data.of_getMem_eq fun a h => ?_, fun k hk hk' => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * k)).toNat = 0xfffa70 + 8 * k := bv_ofNat_toNat_of_lt (by unfold RODATA_LO; omega)
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega),
      show BitVec.ofNat 64 (RODATA_LO + 8 * k) = BitVec.ofNat 64 (0xfffdc0 + 8 * (k - 106)) from congrArg _ (by unfold RODATA_LO; omega)]
    refine (RodInit.load_word vfData (k - 106) 0xfffdc0 initialMachine (by rw [vf_len]; decide) (by rw [vf_len]; omega)).trans ?_
    rw [vf_tail _ (by omega) (by omega), show k - 106 + 106 = k by omega]
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffdc0 576 _ _ vf_len (by decide) (by unfold RODATA_LO at h'; omega)

/-! ### `k_top = 3` verification pieces and `ht_verify` interface -/

/-- Verify layers `l, ..., l + n` (`k_top = 3`: layer 3 returns `(nd3, 0)`). -/
def layers4M (p : HTPos) (sg : ParsedSig) : Nat → Nat → Node × Node → OracleComp HashSpec (Option (Node × Node))
  | 0, l, msg => verifyLayerM p sg l msg
  | n + 1, l, msg => do
    match ← verifyLayerM p sg l msg with
    | none => pure none
    | some m => layers4M p sg n (l + 1) m

/-- Verify all 4 layers and then `verifyTopM` (`b ∈ [0, 1, 2]`) against `pk`. -/
def layersTopM (pk : PublicKey) (p : HTPos) (sg : ParsedSig) (carry : Nat) (msg : Node × Node) : OracleComp HashSpec Bool := do
  match ← layers4M p sg 3 0 msg with
  | none => pure false
  | some (nd3, _) => verifyTopM pk p.lf3.val nd3 sg.authTopRem carry

/-- Verification after the signature is parsed (`k_top = 3`). -/
def verifyParsedTopM (pk : PublicKey) (msg : Message) (sg : ParsedSig) : OracleComp HashSpec Bool := do
  let a ← hQuery (wireHMsg sg.r msg)
  match decodeHMsg a with
  | none => pure false
  | some (gd, carry) => match authTopJoin sg.authTopRem carry 0 with
    | none => pure false
    | some _ =>
      if !padOK gd.pos sg then pure false
      else do
        let m0 ← ftsVerifyM gd sg
        layersTopM pk gd.pos sg carry m0

theorem verifyIdeal_eq_top (pk : PublicKey) (msg : Message) (sig : Sig) :
    verifyIdeal pk msg sig = match decodeSig sig with | none => pure false | some sg => verifyParsedTopM pk msg sg := by
  unfold verifyIdeal
  cases decodeSig sig with
  | none => rfl
  | some sg =>
    simp only [verifyParsedTopM]
    refine bind_congr fun a => ?_
    rcases decodeHMsg a with _ | ⟨gd, carry⟩
    · rfl
    simp only
    cases authTopJoin sg.authTopRem carry 0 with
    | none => rfl
    | some _ =>
      simp only
      split_ifs
      · rfl
      refine bind_congr fun m0 => ?_
      simp only [layersTopM, layers4M, bind_assoc]
      refine bind_congr fun x0 => ?_
      rcases x0 with _ | m1 <;> simp only [pure_bind, bind_assoc]
      refine bind_congr fun x1 => ?_
      rcases x1 with _ | m2 <;> simp only [pure_bind, bind_assoc]
      refine bind_congr fun x2 => ?_
      rcases x2 with _ | m3 <;> simp only [pure_bind, bind_assoc]
      refine bind_congr fun x3 => ?_
      rcases x3 with _ | ⟨nd3, r3⟩ <;> simp only [pure_bind]

/-- `ht_verify` (`midout_1blk` + `k_top = 3`): the four layers and the `b ∈ [0, 1, 2]` root check against `pk`. -/
def HtTopSpec : Prop :=
  ∀ (s : MachineState) (pk : PublicKey) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (msg : Node × Node),
    s.pc = VF_PC_ht_verify → Encodable p → carry < HMSG_T →
    (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX →
    PkInMem s pk → RodataAt s → SigInMem s p → DigestInMem s gd → SlotsInMem s gd.pos p →
    TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry) →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackOK s 208 → (s.getReg .x2).toNat ≤ RODATA_LO →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun verifyImage s (layersTopM pk gd.pos p carry msg) 118500 (fun t ok c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), (0x3900, 0x3bd0), stk s 208] ∧
      Cost c 117000 1740 ∧
      match ok with
      | false => t.getReg .x10 = 0#64
      | true => t.getReg .x10 = 1#64 ∧ t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64)

end ShrincsGolfCandidate.S2769.Machine
