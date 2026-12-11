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

abbrev VF_DATA_BASE : Nat := 0xfff670

theorem vfRaw_len : vfRawData.length = 2448 := by
  unfold vfRawData; simp only [List.length_append, r0_len, r1_len, r14_len, mt_len, ro_len]

/-- All four weighted FTS lookup tables and `roWords` in memory at their runtime addresses. -/
def VfTabsAt (s : MachineState) : Prop :=
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8)) ∧
  RodataAt s

/-- Embedded tables in memory at `VF_DATA_BASE` before boot copy. -/
def VfInitTabsAt (s : MachineState) : Prop :=
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff670 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff770 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff870 + 8 * i)) = bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)) ∧
  (∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8)) ∧
  RodataAt s

theorem VfInitTabsAt.of_getMem_eq {s t : MachineState} (h : VfInitTabsAt s) (heq : ∀ a : Word, VF_DATA_BASE ≤ a.toNat → t.getMem a = s.getMem a) : VfInitTabsAt t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hB : VF_DATA_BASE = 0xfff670 := rfl
  refine ⟨fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.1 i hi),
    fun i hi => (heq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.2.2.2 i hi)⟩

theorem vf_data_tabs : VfInitTabsAt (RodInit.dataSt VF_DATA_BASE vfRawData) := by
  have hB : VF_DATA_BASE = 0xfff670 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hlen := vfRaw_len
  have hraw : vfRawData = r0Bytes ++ (r1Bytes ++ (r14Bytes ++ (mtBytes ++ roBytes))) := by
    unfold vfRawData; simp only [List.append_assoc]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hw := RodInit.load_word vfRawData i VF_DATA_BASE initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [hB] at hw
    rw [hw, hraw, drop_take_left (by rw [r0_len]; omega)]
  · have hw := RodInit.load_word vfRawData (32 + i) VF_DATA_BASE initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show VF_DATA_BASE + 8 * (32 + i) = 0xfff770 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      show 8 * (32 + i) - 256 = 8 * i by omega, drop_take_left (by rw [r1_len]; omega)]
  · have hw := RodInit.load_word vfRawData (64 + i) VF_DATA_BASE initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show VF_DATA_BASE + 8 * (64 + i) = 0xfff870 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      show 8 * (64 + i) - 256 - 256 = 8 * i by omega, drop_take_left (by rw [r14_len]; omega)]
  · have hw := RodInit.load_word vfRawData (96 + i) VF_DATA_BASE initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show VF_DATA_BASE + 8 * (96 + i) = 0xfff970 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      show 8 * (96 + i) - 256 - 256 - 256 = 8 * i by omega, drop_take_left (by rw [mt_len]; omega)]
  · have hw := RodInit.load_word vfRawData (128 + i) VF_DATA_BASE initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show VF_DATA_BASE + 8 * (128 + i) = RODATA_LO + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by rw [mt_len]; omega), mt_len,
      show 8 * (128 + i) - 256 - 256 - 256 - 256 = 8 * i by omega]
    exact ro_words i hi

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt VF_DATA_BASE vfRawData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 VF_DATA_BASE) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) vfRawData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The initial state of the verifier: compact tables at `VF_DATA_BASE = 0xfff670`, inputs in place, zeros below `VF_DATA_BASE`. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 VF_DATA_BASE ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      VfInitTabsAt s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < VF_DATA_BASE → s.getMem a = 0 := by
  rw [verify_fold]
  set d := RodInit.dataSt VF_DATA_BASE vfRawData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 (BitVec.ofNat 64 VF_DATA_BASE)).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2838 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2758 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), vf_data_tabs.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · unfold VF_DATA_BASE at h
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · unfold VF_DATA_BASE at h'
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero VF_DATA_BASE 2448 _ _ vfRaw_len (by decide) (by omega)

/-! ### Verify boot copy: copy 96 dwords from `0xfff670` to `0xffe4f0`, set `sp = RO_R0`, jump to `unpack_sig` -/

shrincs_block vbEntry := symRun {} (CODE_vf_start.take 1) 0x1000#64 10
shrincs_block vbInit := symRun {} (CODE_vf_boot.take 3) VF_PC_vf_boot 10
shrincs_block vbStep := symRun {} ((CODE_vf_boot.drop 3).take 5) (VF_PC_vf_boot + 12#64) 10
shrincs_block vbExit := symRun {} ((CODE_vf_boot.drop 8).take 2) (VF_PC_vf_boot + 32#64) 10

private theorem av8 {a : Nat} (h1 : a + 8 ≤ MEMORY_BYTES) (h2 : a % 8 = 0) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  simp only [accessValid, rangeValid, bv_ofNat_toNat_of_lt (show a < 2 ^ 64 by unfold MEMORY_BYTES at h1; omega),
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

theorem vf_boot_loop (m : Nat) : ∀ k, k + (m + 1) = 96 → ∀ (s : MachineState),
    s.pc = VF_PC_vf_boot + 12#64 →
    s.getReg .x2 = BitVec.ofNat 64 (0xfff670 + 8 * k) →
    s.getReg .x5 = BitVec.ofNat 64 (0xffe4f0 + 8 * k) →
    s.getReg .x6 = 0xfff970#64 →
    ∃ t, Steps verifyImage s (5 * (m + 1)) (5 * (m + 1)) t ∧
      t.pc = VF_PC_vf_boot + 32#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x5 = 0xffe7f0#64 ∧
      (∀ j, k ≤ j → j < 96 → t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0xfff670 + 8 * j))) ∧
      (∀ a : Word, a.toNat < 0xffe4f0 + 8 * k ∨ 0xffe7f0 ≤ a.toNat → t.getMem a = s.getMem a) := by
  induction m with
  | zero =>
    intro k hk s hpc hx2 hx5 hx6
    have hk95 : k = 95 := by omega
    have hob : vbStep.res.obligs s := by
      simp only [Result.obligs, vbStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, hx5, BitVec.add_zero]
      exact ⟨av8 (by unfold MEMORY_BYTES; omega) (by omega), av8 (by unfold MEMORY_BYTES; omega) (by omega)⟩
    have hst : Steps verifyImage s 5 5 (vbStep.res.toState s) :=
      symRun_sound vbStep (CodeAt.sub codeAt_VF_vf_boot 3 5 (by decide)) s hpc hob
    set u := vbStep.res.toState s
    have hu1 : u.getReg .x1 = s.getReg .x1 := rfl
    have hu2 : u.getReg .x2 = 0xfff970#64 := by
      change s.getReg .x2 + 8#64 = _; rw [hx2, hk95]; decide
    have hu5 : u.getReg .x5 = 0xffe7f0#64 := by
      change s.getReg .x5 + 8#64 = _; rw [hx5, hk95]; decide
    have hmem : ∀ a, u.getMem a = if a = BitVec.ofNat 64 (0xffe4f0 + 8 * k) then s.getMem (BitVec.ofNat 64 (0xfff670 + 8 * k)) else s.getMem a := by
      intro a
      simp only [u, Result.toState, SymState.toState_getMem, vbStep.res, memEval, Addr.eval, E.eval, hx2, hx5, BitVec.add_zero]
    have hpcu : u.pc = VF_PC_vf_boot + 32#64 := by
      change (if (s.getReg .x2 + 8#64).ult (s.getReg .x6) then _ else _) = _
      have e : s.getReg .x2 + 8#64 = 0xfff970#64 := hu2
      rw [e, hx6, show (0xfff970#64 : Word).ult 0xfff970#64 = false by decide]; rfl
    refine ⟨u, hst, hpcu, hu1, hu5, ?_, ?_⟩
    · intro j hj1 hj2
      have hj : j = k := by omega
      subst hj; rw [hmem, if_pos rfl]
    · intro a ha
      rw [hmem, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
  | succ m ih =>
    intro k hk s hpc hx2 hx5 hx6
    have hob : vbStep.res.obligs s := by
      simp only [Result.obligs, vbStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, hx5, BitVec.add_zero]
      exact ⟨av8 (by unfold MEMORY_BYTES; omega) (by omega), av8 (by unfold MEMORY_BYTES; omega) (by omega)⟩
    have hst : Steps verifyImage s 5 5 (vbStep.res.toState s) :=
      symRun_sound vbStep (CodeAt.sub codeAt_VF_vf_boot 3 5 (by decide)) s hpc hob
    set u := vbStep.res.toState s
    have hu1 : u.getReg .x1 = s.getReg .x1 := rfl
    have hu2 : u.getReg .x2 = BitVec.ofNat 64 (0xfff670 + 8 * (k + 1)) := by
      change s.getReg .x2 + 8#64 = _
      rw [hx2]; apply BitVec.eq_of_toNat_eq; simp; omega
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (0xffe4f0 + 8 * (k + 1)) := by
      change s.getReg .x5 + 8#64 = _
      rw [hx5]; apply BitVec.eq_of_toNat_eq; simp; omega
    have hu6 : u.getReg .x6 = 0xfff970#64 := hx6
    have hmem : ∀ a, u.getMem a = if a = BitVec.ofNat 64 (0xffe4f0 + 8 * k) then s.getMem (BitVec.ofNat 64 (0xfff670 + 8 * k)) else s.getMem a := by
      intro a
      simp only [u, Result.toState, SymState.toState_getMem, vbStep.res, memEval, Addr.eval, E.eval, hx2, hx5, BitVec.add_zero]
    have hpcu : u.pc = VF_PC_vf_boot + 12#64 := by
      change (if (s.getReg .x2 + 8#64).ult (s.getReg .x6) then _ else _) = _
      have e : s.getReg .x2 + 8#64 = BitVec.ofNat 64 (0xfff670 + 8 * (k + 1)) := hu2
      have hult : (BitVec.ofNat 64 (0xfff670 + 8 * (k + 1))).ult 0xfff970#64 = true := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0xfff970#64 : Word).toNat = 0xfff970 from rfl]
        simp; omega
      rw [e, hx6, hult]; rfl
    obtain ⟨t, hst', tpc, tx1, tx5, tcopy, tout⟩ := ih (k + 1) (by omega) u hpcu hu2 hu5 hu6
    have hsteps : Steps verifyImage s (5 * (m + 1 + 1)) (5 * (m + 1 + 1)) t := by
      have := hst.trans hst'
      rwa [show 5 + 5 * (m + 1) = 5 * (m + 1 + 1) by omega] at this
    refine ⟨t, hsteps, tpc, tx1.trans hu1, tx5, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk
        rw [tout _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hmem, if_pos rfl]
      · rw [tcopy j (by omega) hj2, hmem, if_neg]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega
    · intro a ha
      rw [tout a (by omega), hmem, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega

theorem verify_boot (msg : Message) (pk : PublicKey) (sig : Sig) :
    ∃ u, Steps verifyImage (initialState vfSub .verify (msg, pk, sig)) 486 486 u ∧
      u.pc = VF_PC_unpack_sig ∧ u.getReg .x1 = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      PkInMem u pk ∧ MsgInMem u msg ∧ readBuffer u 80 S_BYTES = sig ∧
      VfTabsAt u ∧ ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s0 := initialState vfSub .verify (msg, pk, sig)
  have st0 : Steps verifyImage s0 1 1 (vbEntry.res.toState s0) :=
    symRun_sound vbEntry (CodeAt.sub codeAt_VF_vf_start 0 1 (by decide)) s0 h1 trivial
  set s1 := vbEntry.res.toState s0
  have st1 : Steps verifyImage s1 3 3 (vbInit.res.toState s1) :=
    symRun_sound vbInit (CodeAt.sub codeAt_VF_vf_boot 0 3 (by decide)) s1 rfl trivial
  set s2 := vbInit.res.toState s1
  have s2_x1 : s2.getReg .x1 = 0x1004#64 := rfl
  have s2_x2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfff670 + 8 * 0) := h2
  have s2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (0xffe4f0 + 8 * 0) := rfl
  have s2_x6 : s2.getReg .x6 = 0xfff970#64 := by
    change s0.getReg .x2 + 768#64 = 0xfff970#64; rw [h2]; rfl
  have s2_mem : ∀ a, s2.getMem a = s0.getMem a := fun _ => rfl
  obtain ⟨s3, st2, s3_pc, s3_x1, s3_x5, s3_copy, s3_out⟩ := vf_boot_loop 95 0 rfl s2 rfl s2_x2 s2_x5 s2_x6
  have st3 : Steps verifyImage s3 2 2 (vbExit.res.toState s3) :=
    symRun_sound vbExit (CodeAt.sub codeAt_VF_vf_boot 8 2 (by decide)) s3 s3_pc trivial
  set u := vbExit.res.toState s3
  have hu_mem : ∀ a, u.getMem a = s3.getMem a := fun _ => rfl
  have hu_out : ∀ a : Word, a.toNat < 0xffe4f0 ∨ 0xffe7f0 ≤ a.toNat → u.getMem a = s0.getMem a := fun a ha =>
    (hu_mem a).trans ((s3_out a ha).trans (s2_mem a))
  have hu_x2 : u.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change s3.getReg .x5 + 0xfffffffffffffd00#64 = _; rw [s3_x5]; rfl
  refine ⟨u, ((st0.trans st1).trans st2).trans st3, rfl, s3_x1.trans s2_x1, hu_x2,
    ⟨(hu_out _ (.inl (by decide))).trans h3.1, (hu_out _ (.inl (by decide))).trans h3.2⟩,
    fun i hi => (hu_out _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (h4 i hi), ?_, ?_, ?_⟩
  · have hrb : readBuffer u 80 S_BYTES = readBuffer s0 80 S_BYTES := by
      unfold readBuffer
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      have hlt := Finset.mem_range.mp hi
      simp only [S_BYTES] at hlt
      obtain ⟨q, b, hb, hq⟩ : ∃ q b, b < 8 ∧ 80 + i = 8 * q + b := ⟨(80 + i) / 8, (80 + i) % 8, by omega, by omega⟩
      have hgb : ∀ st : MachineState, st.getByte (BitVec.ofNat 64 (80 + i)) = extractByte (st.getMem (BitVec.ofNat 64 (8 * q))) b := fun st => by
        have e := bv_ofNat_toNat_of_lt (n := 8 * q) (by omega)
        have h := getByte_aligned_eq st (BitVec.ofNat 64 (8 * q)) (by rw [e]; omega) 0 b hb (by rw [e]; omega)
        rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
        simpa [hq] using h
      rw [hgb u, hgb s0, hu_out _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
    exact hrb.trans h5
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hu_mem, s3_copy i (by omega) (by omega), s2_mem]; exact h6.1 i hi
    · rw [show 0xffe5f0 + 8 * i = 0xffe4f0 + 8 * (32 + i) by omega, hu_mem, s3_copy (32 + i) (by omega) (by omega), s2_mem,
        show 0xfff670 + 8 * (32 + i) = 0xfff770 + 8 * i by omega]; exact h6.2.1 i hi
    · rw [show 0xffe6f0 + 8 * i = 0xffe4f0 + 8 * (64 + i) by omega, hu_mem, s3_copy (64 + i) (by omega) (by omega), s2_mem,
        show 0xfff670 + 8 * (64 + i) = 0xfff870 + 8 * i by omega]; exact h6.2.2.1 i hi
    · rw [hu_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact h6.2.2.2.1 i hi
    · have hR : RODATA_LO = 0xfffa70 := rfl
      rw [hu_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact h6.2.2.2.2 i hi
  · intro a hlo hhi
    unfold RO_R0 at hhi
    rw [hu_out a (.inl hhi)]
    exact h7 a hlo (by unfold VF_DATA_BASE; omega)

end ShrincsGolfCandidate.S2769.Machine
