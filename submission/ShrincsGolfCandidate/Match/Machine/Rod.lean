-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Direct verifier storage for the paired rank and HT0 tables.
-- Modified 2026-12-17. Enter the relocated table generator at 0x2fd4 after the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Load the 1296-byte verifier data at 0xfffaf0 and enter the fold generator setup at 0x30ec.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier disk is 1,776 bytes (at 0xfff910); the entry jump goes to the decoder, now at 0x33e4.
-- Modified 2026-12-17 by ty-perbole adapting Sikloon-btc PR 994 (9a7f6b94) to our compact fold, boot and VTape decoder.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.Rod
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def metaRow (l:Nat):List Nat :=
  ((roWords.drop (16 * l)).take 16).map BitVec.toNat
theorem roWords_meta : ∀ l < 4, ∀ i < 16, roWords.getD (16 * l + i) 0 = BitVec.ofNat 64 ((metaRow l).getD i 0):=by decide +kernel
theorem MetaAt.get {s:MachineState} {m:Word} {l i:Nat} (h:MetaAt s m l) (hl:l < 4) (hi:i < 16) :
    s.getMem (m + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0):=(h i hi).trans (roWords_meta l hl i hi)
theorem RodataAt.meta {s:MachineState} (h:RodataAt s) {l:Nat} (hl:l < 4):MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l:=fun i hi => by
  rw [← h (16 * l + i) (by omega), ← BitVec.ofNat_add]
  congr 2; omega
theorem roWords_hmsg:(roWords.drop 64).take 8 =
    [0x3fff066ed17a0, 0x3fffb3b071422385, 0x14538a9e6f, 0xfa0eec0efa01,
      0x830a, 0x19c913c4, 0x1a642, 0x7fff6760e284470a].map (BitVec.ofNat 64):=by decide +kernel
theorem roWords_head:(roWords.drop 72).take 17 =
    [1, 1, 1, 1, 8, 3, 8, 5, 5, 524, 89, 82, 89, 82, 32, 1, 143].map (BitVec.ofNat 64):=by decide +kernel
def routeRow (p:HTPos):Nat:=shallow 1 p.lf1.val + 2 * shallow 3 p.lf3.val
private def builtSlotRows:List (List Nat):=[
  [8, 8, 9, 6, 4, 4, 5, 5, 7, 8, 9, 6, 0, 4, 4, 5, 5, 7, 8, 9, 6, 4, 3, 5, 6, 7, 8, 9, 6, 0, 4, 4, 5, 5, 7, 8],
  [8, 4, 8, 9, 6, 4, 4, 5, 5, 7, 8, 9, 6, 0, 4, 5, 5, 7, 8, 9, 6, 4, 3, 5, 6, 7, 8, 9, 6, 0, 4, 4, 5, 5, 7, 8],
  [8, 4, 8, 9, 6, 4, 4, 5, 5, 7, 8, 9, 6, 0, 4, 4, 5, 5, 7, 8, 9, 6, 4, 3, 5, 6, 7, 8, 9, 6, 0, 4, 5, 5, 7, 8],
  [8, 4, 4, 8, 9, 6, 4, 4, 5, 5, 7, 8, 9, 6, 0, 4, 5, 5, 7, 8, 9, 6, 4, 3, 5, 6, 7, 8, 9, 6, 0, 4, 5, 5, 7, 8]]
theorem roBytes_slots : ∀ a < 2, ∀ b < 2,
    (roBytes.drop (RO_SB - RODATA_LO + 36 * (a + 2 * b))).take 36 =
      (builtSlotRows.getD (a + 2 * b) []).map (BitVec.ofNat 8):=by decide +kernel
theorem r0_len:r0Bytes.length = 256:=by decide +kernel
theorem r1_len:r1Bytes.length = 256:=by decide +kernel
theorem r14_len:r14Bytes.length = 256:=by decide +kernel
theorem mt_len:mtBytes.length = 256:=by decide +kernel
theorem ro_len:roBytes.length = 1424:=by decide +kernel
theorem ro_words : ∀ i < 178, bytesToWordLE ((roBytes.drop (8 * i)).take 8) = roWords.getD i 0:=by decide +kernel
theorem drop_take_left {a b:List Byte} {k:Nat} (h:k + 8 ≤ a.length) :
    ((a ++ b).drop k).take 8 = (a.drop k).take 8:=by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem drop_take_right {a b:List Byte} {k:Nat} (h:a.length ≤ k) :
    ((a ++ b).drop k).take 8 = (b.drop (k - a.length)).take 8:=by
  have hk:k = a.length + (k - a.length):=by omega
  conv_lhs => rw [hk]
  rw [List.drop_length_add_append]
theorem vfRaw_len:vfRawData.length = 6928:=by
  unfold vfRawData; simp only [List.length_append, List.length_replicate, r0_len, r1_len, r14_len, mt_len, ro_len]
def VfTabsAt (s:MachineState):Prop :=
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8)) ∧
  RodataAt s
theorem VfTabsAt.of_getMem_eq {s t:MachineState} (h:VfTabsAt s) (heq : ∀ a:Word, RO_R0 ≤ a.toNat → t.getMem a = s.getMem a):VfTabsAt t:=by
  have hR:RODATA_LO = 0xfffa70:=rfl
  have h0:RO_R0 = 0xffe4f0:=rfl
  refine ⟨fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.2 i hi)⟩
theorem vf_data_tabs:VfTabsAt (RodInit.dataSt RO_R0 vfRawData):=by
  have h0:RO_R0 = 0xffe4f0:=rfl
  have hR:RODATA_LO = 0xfffa70:=rfl
  have hlen:=vfRaw_len
  have hraw:vfRawData = r0Bytes ++ (r1Bytes ++ (r14Bytes ++ (List.replicate 4480 0#8 ++ (mtBytes ++ roBytes)))):=by
    unfold vfRawData; simp only [List.append_assoc]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hw:=RodInit.load_word vfRawData i RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [h0] at hw
    rw [hw, hraw, drop_take_left (by rw [r0_len]; omega)]
  · have hw:=RodInit.load_word vfRawData (32 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (32 + i) = 0xffe5f0 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      show 8 * (32 + i) - 256 = 8 * i by omega, drop_take_left (by rw [r1_len]; omega)]
  · have hw:=RodInit.load_word vfRawData (64 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (64 + i) = 0xffe6f0 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      show 8 * (64 + i) - 256 - 256 = 8 * i by omega, drop_take_left (by rw [r14_len]; omega)]
  · have hw:=RodInit.load_word vfRawData (656 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (656 + i) = 0xfff970 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by simp only [List.length_replicate]; omega), List.length_replicate,
      show 8 * (656 + i) - 256 - 256 - 256 - 4480 = 8 * i by omega, drop_take_left (by rw [mt_len]; omega)]
  · have hw:=RodInit.load_word vfRawData (688 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (688 + i) = RODATA_LO + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by simp only [List.length_replicate]; omega), List.length_replicate,
      drop_take_right (by rw [mt_len]; omega), mt_len,
      show 8 * (688 + i) - 256 - 256 - 256 - 4480 - 256 = 8 * i by omega]
    exact ro_words i hi
namespace Survive
private def loadedVerify (base:Nat) (data:List Byte) (msg:Message) (pk:PublicKey)
    (sig:Bytes 2753):MachineState :=
  let d:=RodInit.dataSt base data
  let m:=d.writeBytesAsWords 48#64 (bytes msg)
  let p:=m.writeBytesAsWords 32#64 (bytes pk)
  (p.writeBytesAsWords 80#64 (bytes sig)).setReg .x2 (BitVec.ofNat 64 base)
private theorem fold_image (image:Image) (msg:Message) (pk:PublicKey) (sig:Bytes 2753) :
    initialState ⟨⟨2753⟩, layout69, fun _ => image⟩ .verify (msg, pk, sig) =
      loadedVerify (dataBase image) image.data msg pk sig:=rfl
theorem verify_fold (msg:Message) (pk:PublicKey) (sig:Bytes 2753) :
    initialState vfSub .verify (msg, pk, sig) = loadedVerify vfDiskBase verifyDisk msg pk sig :=
  (fold_image verifyImage msg pk sig).trans
    (congrArg (fun base => loadedVerify base verifyDisk msg pk sig) dataBase_verify)
theorem sig_tail_zero (msg:Message) (pk:PublicKey) (sig:Bytes 2753) :
    let s:=initialState vfSub .verify (msg, pk, sig)
    (∀ i:Nat, 8 ≤ i → i < 64 → (s.getMem 2832#64).getLsbD i = false):=by
  rw [verify_fold]
  intro s i lo hi
  have hz (m:MachineState) :
      ((m.writeBytesAsWords 80#64 (bytes sig)).getMem 2832#64).getLsbD i = false:=by
    have hw:=RodInit.load_word (bytes sig) 344 80 m (by rw [RodInit.len_bytes]; decide)
      (by rw [RodInit.len_bytes]; decide)
    let bs:=((bytes sig).drop (8 * 344)).take 8
    have hl:bs.length = 1:=by unfold bs; rw [List.length_take, List.length_drop, RodInit.len_bytes]; decide
    have he:=congrArg (fun x:Byte => x.getLsbD (i % 8))
      (extractByte_bytesToWordLE bs (i / 8) (by omega))
    rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and,
      show i / 8 * 8 + i % 8 = i by omega, List.getElem?_eq_none (by omega)] at he
    change (m.writeBytesAsWords 80#64 (bytes sig)).getMem 2832#64 = bytesToWordLE bs at hw
    rw [hw]
    simpa using he
  unfold s loadedVerify
  exact hz _
private theorem loaded_spec (data:List Byte) (hlen:data.length = 945)
    (msg:Message) (pk:PublicKey) (sig:Bytes 2753) :
    let s:=loadedVerify vfDiskBase data msg pk sig
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 vfDiskBase ∧
      PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 2753 = sig ∧ DataAt data vfDiskBase s ∧
      ∀ a:Word, 2833 ≤ a.toNat → a.toNat < vfDiskBase → s.getMem a = 0:=by
  unfold loadedVerify
  set d:=RodInit.dataSt vfDiskBase data with hd
  set s1:=d.writeBytesAsWords 48#64 (bytes msg) with h1
  set s2:=s1.writeBytesAsWords 32#64 (bytes pk) with h2
  let s3:=s2.writeBytesAsWords 80#64 (bytes sig)
  let s:=s3.setReg .x2 (BitVec.ofNat 64 vfDiskBase)
  have mem : ∀ a, s.getMem a = s3.getMem a:=fun _ => rfl
  have memSig (a:Word) (h:a.toNat < 80 ∨ 2833 ≤ a.toNat):s3.getMem a = s2.getMem a :=
    RodInit.load_ne s2 80 2753 _ _ (RodInit.len_bytes sig) (by decide) h
  have memPk (a:Word) (h:48 ≤ a.toNat):s2.getMem a = s1.getMem a :=
    RodInit.load_ne s1 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have memMsg (a:Word) (h:80 ≤ a.toNat):s1.getMem a = d.getMem a :=
    RodInit.load_ne d 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  change s.pc = _ ∧ s.getReg .x2 = _ ∧ PkInMem s pk ∧ MsgInMem s msg ∧
    readBuffer s 80 2753 = sig ∧ DataAt data vfDiskBase s ∧ _
  refine ⟨?_, MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s, s3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]
    rfl
  · exact ⟨(mem _).trans ((memSig _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (mem _).trans ((memSig _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩
  · intro i hi
    have addr:(BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i:=bv_ofNat_toNat_of_lt (by omega)
    rw [mem, memSig _ (.inl (by omega)), memPk _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · exact RodInit.load_readBuffer s2 80 sig rfl (by decide)
  · intro i hi
    have hindex:8 * i < 945:=hlen ▸ hi
    have addr:(BitVec.ofNat 64 (vfDiskBase + 8 * i)).toNat = vfDiskBase + 8 * i :=
      bv_ofNat_toNat_of_lt (by unfold vfDiskBase; omega)
    have hb:2833 ≤ (BitVec.ofNat 64 (vfDiskBase + 8 * i)).toNat:=by rw [addr]; unfold vfDiskBase; omega
    rw [mem, memSig _ (.inr hb), memPk _ (by omega), memMsg _ (by omega)]
    exact RodInit.load_word data i vfDiskBase initialMachine (by rw [hlen]; decide) hi
  · intro a ha hb
    rw [mem, memSig _ (.inr ha), memPk _ (by omega), memMsg _ (by omega)]
    exact RodInit.data_zero vfDiskBase 945 _ _ hlen (by decide) hb
attribute [local irreducible] verifyDisk
theorem verify_init (msg:Message) (pk:PublicKey) (sig:Bytes 2753) :
    let s:=initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 vfDiskBase ∧
      PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 2753 = sig ∧ DataAt verifyDisk vfDiskBase s ∧
      ∀ a:Word, 2833 ≤ a.toNat → a.toNat < vfDiskBase → s.getMem a = 0 :=
  (verify_fold msg pk sig).symm ▸ loaded_spec verifyDisk verifyDisk_length msg pk sig
private def entryCode:List (BitVec 32):=[0x0d9010ef#32]
shrincs_block surviveEntry:=symRun {} entryCode VF_PC_vf_start 1
theorem sig_word_low {s:MachineState} {sig:Bytes 2753} (h:readBuffer s 80 2753 = sig)
    (i width:Nat) (hw:width ≤ 64) (hi:64 * i + width ≤ 8 * 2753) :
    (s.getMem (BitVec.ofNat 64 (80 + 8 * i))).extractLsb' 0 width =
      sig.extractLsb' (64 * i) width:=by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb:(k % 8) < 8:=Nat.mod_lt _ (by decide)
  have he:=getByte_aligned_eq s 80#64 (by decide) i (k / 8) (by omega) (by
    change 80 + 8 * i + k / 8 < 2 ^ 64
    omega)
  change s.getByte (BitVec.ofNat 64 (80 + (8 * i + k / 8))) =
    extractByte (s.getMem (80#64 + BitVec.ofNat 64 (8 * i))) (k / 8) at he
  rw [← BitVec.ofNat_add] at he
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and, Nat.zero_add]
  rw [← h, readBuffer_getLsbD _ _ _ _ (by omega),
    show (64 * i + k) / 8 = 8 * i + k / 8 by omega, he, extractByte_getLsbD,
    show (64 * i + k) % 8 = k % 8 by omega, decide_eq_true hb, Bool.true_and]
  congr 1
  omega
theorem sig_word {s:MachineState} {sig:Bytes 2753} (h:readBuffer s 80 2753 = sig)
    (i:Nat) (hi:8 * i + 8 ≤ 2753) :
    s.getMem (BitVec.ofNat 64 (80 + 8 * i)) = sig.extractLsb' (64 * i) 64:=by
  simpa only [BitVec.extractLsb'_eq_self] using sig_word_low h i 64 (by decide) (by omega)
theorem sig_window {s:MachineState} {sig:Bytes 2753} (h:readBuffer s 80 2753 = sig)
    (off width:Nat) (hw:off % 64 + width ≤ 192) (hi:off + width ≤ 8 * 2753) :
    let word (j:Nat):=s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + j)))
    ((word 2 ++ word 1) ++ word 0).extractLsb' (off % 64) width = sig.extractLsb' off width:=by
  intro word
  have bit (j k:Nat) (hk:k < 64) (hb:64 * (off / 64 + j) + k < 8 * 2753) :
      (word j).getLsbD k = sig.getLsbD (64 * (off / 64 + j) + k):=by
    have e:=congrArg (fun w:BitVec (k + 1) => w.getLsbD k)
      (sig_word_low h (off / 64 + j) (k + 1) (by omega) (by omega))
    simpa only [BitVec.getLsbD_extractLsb', Nat.zero_add, decide_eq_true (Nat.lt_succ_self k),
      Bool.true_and] using e
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and, BitVec.getLsbD_append]
  by_cases h0:off % 64 + k < 64
  · rw [if_pos h0, bit 0 _ (by omega) (by omega)]
    congr 1
    omega
  rw [if_neg h0]
  by_cases h1:off % 64 + k - 64 < 64
  · rw [if_pos h1, bit 1 _ (by omega) (by omega)]
    congr 1
    omega
  rw [if_neg h1, bit 2 _ (by omega) (by omega)]
  congr 1
  omega
private def sectionLayoutValid (layout:List (Nat × Nat)) (i:Nat):Prop :=
  let offset:=((layout.take i).map Prod.snd).sum
  (layout[i]?.getD (0, 0)).1 = RO_FOLD_ODD + offset ∧
    offset % 8 = 0 ∧ (layout[i]?.getD (0, 0)).2 % 8 = 0
private theorem sectionLayoutValid_data (i:Nat) (hi:i < dataSections.length) :
    sectionLayoutValid (dataSections.map (fun (addr, bytes) => (addr, bytes.length))) i:=by
  have n:dataSections.length = 19:=rfl
  rw [n] at hi
  have h : ∀ j < 19, sectionLayoutValid
      (dataSections.map (fun (addr, bytes) => (addr, bytes.length))) j:=by
    rw [dataSections_layout]
    unfold sectionLayoutValid
    decide +kernel
  exact h i hi
theorem verifyData_split {addr:Nat} {bs:List Byte} (h:(addr, bs) ∈ dataSections) :
    ∃ before after:List Byte, verifyData = before ++ bs ++ after ∧
      addr = RO_FOLD_ODD + before.length ∧ before.length % 8 = 0 ∧ bs.length % 8 = 0:=by
  obtain ⟨i, hi, he⟩:=List.getElem_of_mem h
  let before:=(dataSections.take i).flatMap Prod.snd
  let after:=(dataSections.drop (i + 1)).flatMap Prod.snd
  have hs:verifyData = before ++ bs ++ after:=by
    have split:dataSections = dataSections.take i ++ (addr, bs) :: dataSections.drop (i + 1):=by
      conv_lhs => rw [← List.take_append_drop i dataSections]
      rw [List.drop_eq_getElem_cons hi, he]
    conv_lhs => rw [verifyData, split]
    simp only [before, after, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have layout:=sectionLayoutValid_data i hi
  unfold sectionLayoutValid at layout
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, he] at layout
  have hlen:before.length = (((dataSections.map (fun (addr, bytes) => (addr, bytes.length))).take i).map Prod.snd).sum:=by
    simp [before, List.length_flatMap, List.map_take, List.map_map, Function.comp_def]
  rw [← hlen] at layout
  exact ⟨before, after, hs, layout⟩
theorem RodataAt.section {s:MachineState} {addr:Nat} {bs:List Byte}
    (hro:RodataAt s) (h:(addr, bs) ∈ dataSections):DataAt bs addr s:=by
  obtain ⟨before, after, hs, ha, hal, hbs⟩:=verifyData_split h
  intro i hi
  let j:=before.length / 8 + i
  have hj:8 * j = before.length + 8 * i:=by dsimp [j]; omega
  have hlen:8 * j < verifyData.length:=by
    rw [hj, hs, List.length_append, List.length_append]
    omega
  have he:=hro j hlen
  rw [hj, ← Nat.add_assoc, ← ha, hs, List.append_assoc, List.drop_length_add_append,
    Machine.drop_take_left (by omega)] at he
  exact he
private theorem divisorBytes_length:divisorBytes.length = 688:=by decide +kernel
private theorem divisorBytes_word : ∀ i < 43,
    bytesToWordLE ((divisorBytes.drop (16 * (42 - i))).take 8) =
      BitVec.ofNat 64 (suffixDivisors.getD i 0):=by
  decide +kernel
theorem RodataAt.suffixDivisor {s:MachineState} (h:RodataAt s) (i:Nat) (hi:i < 43) :
    s.getMem (BitVec.ofNat 64 (RODATA_LO - 16 * (i + 1))) =
      BitVec.ofNat 64 (suffixDivisors.getD i 0):=by
  have htable:=h.section (List.mem_of_getElem? (l:=dataSections) (i:=17) rfl)
  have he:=htable (2 * (42 - i)) (by rw [divisorBytes_length]; omega)
  rw [show 8 * (2 * (42 - i)) = 16 * (42 - i) by omega, divisorBytes_word i hi] at he
  rw [← he]
  congr 2
  unfold RO_SUFFIX_DIVS RODATA_LO
  omega
private theorem short54_prefix :
    ∃ tail, dpBytes 54 1 11 = dpBytes 54 0 10 ++ tail:=by
  let ws:=List.replicate 10 (54:Nat)
  change ∃ tail, dpPack 54 10 (53 :: ws) = dpPack 54 10 ws ++ tail
  rw [dpPack]
  exact ⟨_, rfl⟩
private theorem short54_length:(dpBytes 54 0 10).length = 13152:=by
  rw [dpBytes, dpPack_length, List.length_append, List.length_replicate,
    List.length_replicate]
  decide
private theorem short54_loaded {s:MachineState}
    (h:DataAt (dpBytes 54 1 11) RO_DP_54_CUT1 s) :
    DataAt (dpBytes 54 0 10) RO_DP_54 s:=by
  obtain ⟨tail, he⟩:=short54_prefix
  rw [he] at h
  intro i hi
  have len:=short54_length
  have v:=h i (by rw [List.length_append]; omega)
  rw [Machine.drop_take_left (by omega)] at v
  exact v
def dpPage (base off:Nat):Nat :=
  if off < 7640 ∧ base = RO_DP_43_CUT2 then RO_DP_43 else base
def dpSlide (base:Nat):Nat:=if base = RO_DP_43_CUT2 then 4880 else 0
def DpStored (data:List Byte) (base:Nat) (s:MachineState):Prop :=
  ∀ i, 8 * i < data.length →
    s.getMem (BitVec.ofNat 64 (dpPage base (8 * i) + 8 * i)) =
      bytesToWordLE ((data.drop (8 * i)).take 8)
private theorem plainStored {data:List Byte} {base:Nat} {s:MachineState}
    (ne:base ≠ RO_DP_43_CUT2) (h:DataAt data base s) :
    DpStored data base s:=by
  intro i hi
  rw [dpPage, if_neg (fun t => ne t.2)]
  exact h i hi
private theorem shared43_parts :
    ∃ prefixBytes a b:List Byte, prefixBytes.length = 7640 ∧
      dpBytes 43 0 11 = prefixBytes ++ a ∧ dpBytes 43 2 11 = prefixBytes ++ b:=by
  let ws:=List.replicate 9 (43:Nat)
  let pre:=dpPack 43 9 ws
  have same (u:List Nat) (h:u.length ≤ 9):dpPack 43 11 u = dpPack 43 9 u:=by
    induction u with
    | nil => rfl
    | cons a t ih =>
      rw [List.length_cons] at h
      have eq:dpSpan 43 11 (t.length+1) = dpSpan 43 9 (t.length+1):=by
        simp only [dpSpan, dpDegree, show t.length+1-11=0 by omega,
          show t.length+1-9=0 by omega]
      rw [dpPack, dpPack, ih (by omega), eq]
  have ha' : ∃ a, dpPack 43 11 (43 :: 43 :: ws) = pre ++ a:=by
    rw [dpPack, dpPack, same ws (by decide), List.append_assoc]
    exact ⟨_, rfl⟩
  have hb' : ∃ b, dpPack 43 9 (42 :: 42 :: ws) = pre ++ b:=by
    rw [dpPack, dpPack, List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩:=ha'
  obtain ⟨b, hb⟩:=hb'
  refine ⟨pre, a, b, ?_, ha, hb⟩
  rw [show pre = dpPack 43 9 ws from rfl, dpPack_length,
    show ws = List.replicate 9 (43:Nat) from rfl, List.length_replicate]
  decide
private theorem shared43_loaded {s:MachineState}
    (h:DataAt (dpBytes 43 0 11) RO_DP_43 s)
    (ht:DataAt ((dpBytes 43 2 11).drop 7640) RO_DP_43_TAIL s) :
    DpStored (dpBytes 43 2 11) RO_DP_43_CUT2 s:=by
  obtain ⟨pre, a, b, hp, ha, hb⟩:=shared43_parts
  rw [ha] at h
  rw [hb, ← hp, List.drop_left] at ht
  rw [hb]
  intro i hi
  rw [List.length_append] at hi
  by_cases hl:8 * i < 7640
  · have he:8 * i + 8 ≤ pre.length:=by omega
    have v:=h i (by rw [List.length_append]; omega)
    rw [Machine.drop_take_left he] at v
    rw [dpPage, if_pos ⟨hl, rfl⟩, Machine.drop_take_left he]
    exact v
  · have hi':pre.length ≤ 8 * i:=by omega
    have v:=ht (i - 955) (by omega)
    rw [dpPage, if_neg (fun t => hl t.1), Machine.drop_take_right hi',
      show 8 * i - pre.length = 8 * (i - 955) by omega,
      show RO_DP_43_CUT2 + 8 * i = RO_DP_43_TAIL + 8 * (i - 955) by
        unfold RO_DP_43_CUT2 RO_DP_43_TAIL; omega]
    exact v
theorem RodataAt.dpTables {s:MachineState} (h:RodataAt s) :
    DpStored (dpBytes 43 0 11) RO_DP_43 s ∧
    DpStored (dpBytes 43 2 11) RO_DP_43_CUT2 s ∧
    DpStored (dpBytes 54 0 10) RO_DP_54 s ∧
    DpStored (dpBytes 54 1 11) RO_DP_54_CUT1 s :=
  by
    have h43:DataAt (dpBytes 43 0 11) RO_DP_43 s :=
      h.section (List.mem_of_getElem? (l:=dataSections) (i:=2) rfl)
    have h54:DataAt (dpBytes 54 1 11) RO_DP_54_CUT1 s :=
      h.section (List.mem_of_getElem? (l:=dataSections) (i:=5) rfl)
    exact ⟨plainStored (by decide) h43,
      shared43_loaded h43 (h.section (List.mem_of_getElem? (l:=dataSections) (i:=3) rfl)),
      plainStored (by decide) (short54_loaded h54), plainStored (by decide) h54⟩
def wotsLeftBase (l:Fin 4):Nat :=
  match l.val with
  | 0 | 2 => RO_DP_54_CUT1
  | 1 => RO_DP_43_CUT2
  | _ => RO_DP_43
def wotsRightBase (l:Fin 4):Nat :=
  if l.val % 2 = 0 then RO_DP_54 else RO_DP_43
def wotsMetaAddress (l:Fin 4):Word:=BitVec.ofNat 64 (RO_META + 128 * l.val)
def packedLeft (l:Fin 4) :=
  wotsLeftBase l + 8 * dpStart (htW l.val) (11-htCut l.val) 11 + 2^32 * dpSlide (wotsLeftBase l)
def packedRight (l:Fin 4) :=
  let start:=wotsRightBase l + 8 * dpStart (htW l.val) (htRight l.val) (htRight l.val)
  start + 8 * htV l.val + 2^32 * start + 2^56 * (htW l.val-1)
structure WotsMetaAt (s:MachineState) (m:Word) (l:Fin 4):Prop where
  length:s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l.val)
  sum:s.getMem (m + 40#64) = BitVec.ofNat 64 (htV l.val)
  leftBase:s.getMem (m + 96#64) = BitVec.ofNat 64 (packedLeft l)
  rightLast:s.getMem (m + 120#64) = BitVec.ofNat 64 (packedRight l)
private def wotsMetaBytes:List Byte:=(dataSections.getD 18 (0, [])).2
private theorem wotsMetaBytes_link:(RO_META, wotsMetaBytes) ∈ dataSections:=by
  exact List.mem_of_getElem? (l:=dataSections) (i:=18) rfl
private theorem wotsMetaBytes_length:wotsMetaBytes.length = 1424:=by decide +kernel
private def wotsMetaWord (l:Fin 4) (j:Nat):Word :=
  bytesToWordLE ((wotsMetaBytes.drop (8 * (16 * l.val + j))).take 8)
private theorem wotsMetaWords (l:Fin 4) :
    wotsMetaWord l 3 = BitVec.ofNat 64 (htL l.val) ∧
      wotsMetaWord l 5 = BitVec.ofNat 64 (htV l.val) ∧
      wotsMetaWord l 12 = BitVec.ofNat 64 (packedLeft l) ∧
      wotsMetaWord l 15 = BitVec.ofNat 64 (packedRight l):=by
  fin_cases l <;> decide +kernel
theorem RodataAt.wotsMeta {s:MachineState} (h:RodataAt s) (l:Fin 4) :
    WotsMetaAt s (wotsMetaAddress l) l:=by
  have hw (j:Nat) (hj:j < 16) :
      s.getMem (wotsMetaAddress l + BitVec.ofNat 64 (8 * j)) = wotsMetaWord l j:=by
    have hl:=l.isLt
    have hr:=h.section wotsMetaBytes_link (16 * l.val + j) (by rw [wotsMetaBytes_length]; omega)
    rw [wotsMetaAddress, bv_ofNat_add,
      show RO_META + 128 * l.val + 8 * j = RO_META + 8 * (16 * l.val + j) by omega]
    exact hr
  obtain ⟨hl, hs, hleft, hright⟩:=wotsMetaWords l
  exact ⟨(hw 3 (by decide)).trans hl, (hw 5 (by decide)).trans hs,
    (hw 12 (by decide)).trans hleft, (hw 15 (by decide)).trans hright⟩
theorem RodataAt.wotsTables {s:MachineState} (h:RodataAt s) (l:Fin 4) :
    DpStored (dpBytes (htW l.val) (htCut l.val) 11) (wotsLeftBase l) s ∧
      DpStored (dpBytes (htW l.val) 0 (htRight l.val)) (wotsRightBase l) s:=by
  obtain ⟨h43, hcut43, h54, hcut54⟩:=h.dpTables
  fin_cases l
  · exact ⟨hcut54, h54⟩
  · exact ⟨hcut43, h43⟩
  · exact ⟨hcut54, h54⟩
  · exact ⟨h43, h43⟩
theorem DataAt.vfKeep {s t:MachineState} {bs:List Byte} {b lo:Nat}
    (h:DataAt bs b s) (hl:lo ≤ b) (hu:b + bs.length ≤ MEMORY_BYTES)
    (e : ∀ a:Word, lo ≤ a.toNat → a.toNat < MEMORY_BYTES → t.getMem a = s.getMem a) :
    DataAt bs b t:=by
  intro i hi
  unfold MEMORY_BYTES at hu e
  exact (e _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h i hi)
theorem VfRodataAt.keep {s t:MachineState} (h:VfRodataAt s)
    (e : ∀ a:Word, RO_FOLD_ODD ≤ a.toNat → a.toNat < MEMORY_BYTES → t.getMem a = s.getMem a) :
    VfRodataAt t :=
  ⟨by
     intro i hi hg
     have hi':=hi
     rw [List.length_take, verifyData_length] at hi'
     unfold RO_FOLD_ODD MEMORY_BYTES at e
     exact (e _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
       (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.low i hi hg),
   h.md.vfKeep (by decide) (by decide +kernel) e,
   h.rounds.vfKeep (by decide) (by decide +kernel) e,
   h.divs.vfKeep (by decide) (by decide +kernel) e,
   (e 0xffffe0#64 (by decide) (by decide)).trans h.mask0,
   (e 0xffffe8#64 (by decide) (by decide)).trans h.mask1,
   (e 0xfffff0#64 (by decide) (by decide)).trans h.mask2⟩
theorem VfRodataAt.frame {s t:MachineState} {rs:List (Nat × Nat)} (h:VfRodataAt s)
    (hm:MemEqOutside rs s t) (below : ∀ r ∈ rs, r.2 ≤ RO_FOLD_ODD) :
    VfRodataAt t :=
  h.keep fun a ha _ => hm a fun r hr => .inr ((below r hr).trans ha)
theorem VfRodataAt.section {s:MachineState} {addr:Nat} {bs:List Byte} (h:VfRodataAt s)
    (mem:(addr,bs) ∈ dataSections) (lt:addr < RO_TOP_LIMIT ∧ addr ≠ RO_F_MASKS_WIDE) :
    DataAt bs addr s:=by
  have bounds : ∀ x ∈ dataSections.map (fun (a,b) => (a,b.length)),
      x.1 < RO_TOP_LIMIT → x.1 + x.2 ≤ RO_TOP_LIMIT:=by
    rw [dataSections_layout]; decide
  have hb:addr + bs.length ≤ RO_TOP_LIMIT :=
    bounds _ (List.mem_map_of_mem (f:=fun (a,b) => (a,b.length)) mem) lt.1
  have sep : ∀ x ∈ dataSections.map (fun (a,b) => (a,b.length)),
      x.1 < RO_TOP_LIMIT → x.1 ≠ RO_F_MASKS_WIDE →
      x.1 + x.2 ≤ RO_F_MASKS_WIDE ∨ RO_F_MID ≤ x.1:=by
    rw [dataSections_layout]; decide
  have gap:addr + bs.length ≤ 0xffcf70 ∨ 0xffcf80 ≤ addr :=
    sep _ (List.mem_map_of_mem (f:=fun (a,b) => (a,b.length)) mem) lt.1 lt.2
  obtain ⟨pre, post, hs, ha, hal, hbs⟩:=verifyData_split mem
  intro i hi
  let j:=pre.length / 8 + i
  have hj:8*j = pre.length + 8*i:=by dsimp [j]; omega
  unfold RO_TOP_LIMIT at hb; unfold RO_FOLD_ODD at ha
  have he:=h.low j (by rw [List.length_take, verifyData_length]; omega) (by omega)
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
      hj, ← Nat.add_assoc, ← ha, hs, List.append_assoc, List.drop_length_add_append,
      Machine.drop_take_left (by omega)] at he
  exact he
theorem VfRodataAt.cell {s:MachineState} (h:VfRodataAt s) (k:Nat) (hk:k < 12) :
    s.getWord32 (BitVec.ofNat 64 (VF_RO_DIVS + 4*k)) = vfCells.getD k 0:=by
  have eq:alignToDword (BitVec.ofNat 64 (VF_RO_DIVS + 4*k)) =
      BitVec.ofNat 64 (VF_RO_DIVS + 8*(k/2)):=by
    apply BitVec.eq_of_toNat_eq
    unfold VF_RO_DIVS
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have len:vfDivBytes.length = 48:=by decide +kernel
  rw [MachineState.getWord32, eq, h.divs (k/2) (by rw [len]; omega)]
  revert k; decide +kernel
theorem VfRodataAt.suffixDivisor {s:MachineState} (h:VfRodataAt s) (i:Nat) (hi:i < 43) :
    (s.getWord32 (BitVec.ofNat 64 (vfAddr i))).zeroExtend 64 =
      BitVec.ofNat 64 (suffixDivisors.getD i 0):=by
  have link : ∀ j < 43, vfIx j ≤ 11 ∧
      (vfCells.getD (11-vfIx j) 0).zeroExtend 64 = BitVec.ofNat 64 (suffixDivisors.getD j 0):=by
    decide +kernel
  obtain ⟨le, eq⟩:=link i hi
  rw [show vfAddr i = VF_RO_DIVS + 4*(11-vfIx i) by unfold vfAddr VF_RO_DIVS; omega,
      h.cell _ (by omega), eq]
theorem VfRodataAt.dpTables {s:MachineState} (h:VfRodataAt s) :
    DpStored (dpBytes 43 0 11) RO_DP_43 s ∧
    DpStored (dpBytes 43 2 11) RO_DP_43_CUT2 s ∧
    DpStored (dpBytes 54 0 10) RO_DP_54 s ∧
    DpStored (dpBytes 54 1 11) RO_DP_54_CUT1 s:=by
  have h43:DataAt (dpBytes 43 0 11) RO_DP_43 s :=
    h.section (List.mem_of_getElem? (l:=dataSections) (i:=2) rfl) (by decide)
  have h54:DataAt (dpBytes 54 1 11) RO_DP_54_CUT1 s :=
    h.section (List.mem_of_getElem? (l:=dataSections) (i:=5) rfl) (by decide)
  exact ⟨plainStored (by decide) h43,
    shared43_loaded h43 (h.section (List.mem_of_getElem? (l:=dataSections) (i:=3) rfl) (by decide)),
    plainStored (by decide) (short54_loaded h54), plainStored (by decide) h54⟩
theorem VfRodataAt.metaWord {s:MachineState} (h:VfRodataAt s) (i:Nat) (hi:i < 64) :
    s.getMem (BitVec.ofNat 64 (RO_META + 8*i)) = bytesToWordLE ((vfDesc.drop (8*i)).take 8):=by
  have m:=h.md i (by rw [show vfMeta.length = 512 by decide +kernel]; omega)
  rw [vfMeta, List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at m
  exact m
theorem VfRodataAt.wotsMeta {s:MachineState} (h:VfRodataAt s) (l:Fin 4) :
    WotsMetaAt s (wotsMetaAddress l) l:=by
  have hw (j:Nat) (hj:j < 16) :
      s.getMem (wotsMetaAddress l + BitVec.ofNat 64 (8*j)) = wotsMetaWord l j:=by
    have hl:=l.isLt
    have hr:=h.metaWord (16*l.val+j) (by omega)
    rw [wotsMetaAddress, bv_ofNat_add,
        show RO_META + 128*l.val + 8*j = RO_META + 8*(16*l.val+j) by omega]
    exact hr
  obtain ⟨hl, hs, hleft, hright⟩:=wotsMetaWords l
  exact ⟨(hw 3 (by decide)).trans hl, (hw 5 (by decide)).trans hs,
    (hw 12 (by decide)).trans hleft, (hw 15 (by decide)).trans hright⟩
theorem VfRodataAt.wotsTables {s:MachineState} (h:VfRodataAt s) (l:Fin 4) :
    DpStored (dpBytes (htW l.val) (htCut l.val) 11) (wotsLeftBase l) s ∧
      DpStored (dpBytes (htW l.val) 0 (htRight l.val)) (wotsRightBase l) s:=by
  obtain ⟨h43, hcut43, h54, hcut54⟩:=h.dpTables
  fin_cases l
  · exact ⟨hcut54, h54⟩
  · exact ⟨hcut43, h43⟩
  · exact ⟨hcut54, h54⟩
  · exact ⟨h43, h43⟩
end Survive
export Survive (verify_fold verify_init)
end ShrincsGolfCandidate.S2769.Machine
