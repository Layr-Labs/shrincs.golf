import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.TopP

/-! # The whole run of sign, from the statements of its routines (`IfaceSign.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The first state (uncompressed `sgData` at `SG_DB = RO_R0 = 0xffe4f0`) -/

theorem ms_len : msBytes.length = 4480 := by decide +kernel
theorem sgData_len : sgData.length = 6928 := by decide +kernel

private theorem drop_take_left {a b : List Byte} {i : Nat} (hi : i + 8 ≤ a.length) :
    ((a ++ b).drop i).take 8 = (a.drop i).take 8 := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem drop_take_right {a b : List Byte} {i : Nat} (hi : a.length ≤ i) :
    ((a ++ b).drop i).take 8 = (b.drop (i - a.length)).take 8 := by
  rw [List.drop_append, List.drop_of_length_le hi, List.nil_append]

private theorem ms_word_eq : ∀ i < 560, bytesToWordLE ((msBytes.drop (8 * i)).take 8) = msWords.getD i 0 := by decide +kernel

theorem sg_data_tabs :
    RodataAt (RodInit.dataSt SG_DB sgData) ∧
    MsTabs (RodInit.dataSt SG_DB sgData) ∧
    CodeW.Dig.M.MidTabAt (RodInit.dataSt SG_DB sgData) := by
  have h0 : SG_DB = 0xffe4f0 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have hlen := sgData_len
  have hraw : sgData = r0Bytes ++ (r1Bytes ++ (r14Bytes ++ (msBytes ++ (mtBytes ++ roBytes)))) := by
    unfold sgData sroBytes; simp only [List.append_assoc]
  refine ⟨fun i hi => ?_, fun k hk i hi => ?_, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · have hw := RodInit.load_word sgData (688 + i) SG_DB initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show SG_DB + 8 * (688 + i) = RODATA_LO + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by rw [ms_len]; omega), ms_len,
      drop_take_right (by rw [mt_len]; omega), mt_len,
      show 8 * (688 + i) - 256 - 256 - 256 - 4480 - 256 = 8 * i by omega]
    exact ro_words i hi
  · have hwo : msWordOff k + i < 560 := by
      have h1 : msWordOff k + msWordsLen k ≤ 560 := by interval_cases k <;> decide
      omega
    have hbo : msByteOff k = 8 * msWordOff k := by interval_cases k <;> decide
    have hw := RodInit.load_word sgData (96 + (msWordOff k + i)) SG_DB initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [bv_ofNat_add, show RO_MS + msByteOff k + 8 * i = SG_DB + 8 * (96 + (msWordOff k + i)) by omega]
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      show 8 * (96 + (msWordOff k + i)) - 256 - 256 - 256 = 8 * (msWordOff k + i) by omega,
      drop_take_left (by rw [ms_len]; omega)]
    exact ms_word_eq _ hwo
  · have hw := RodInit.load_word sgData i SG_DB initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [h0] at hw
    rw [hw, hraw, drop_take_left (by rw [r0_len]; omega)]
    exact r0_words i hi
  · have hw := RodInit.load_word sgData (32 + i) SG_DB initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show SG_DB + 8 * (32 + i) = 0xffe5f0 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      show 8 * (32 + i) - 256 = 8 * i by omega, drop_take_left (by rw [r1_len]; omega)]
    exact r1_words i hi
  · have hw := RodInit.load_word sgData (64 + i) SG_DB initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show SG_DB + 8 * (64 + i) = 0xffe6f0 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      show 8 * (64 + i) - 256 - 256 = 8 * i by omega, drop_take_left (by rw [r14_len]; omega)]
    exact r14_words i hi
  · have hw := RodInit.load_word sgData (656 + i) SG_DB initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show SG_DB + 8 * (656 + i) = 0xfff970 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by rw [ms_len]; omega), ms_len,
      show 8 * (656 + i) - 256 - 256 - 256 - 4480 = 8 * i by omega, drop_take_left (by rw [mt_len]; omega)]
    exact mt_words i hi

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt SG_DB sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
      (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 (BitVec.ofNat 64 SG_DB) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ SkSeedInMem s (skSeedOf sk) ∧
    SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧ RodataAt s ∧ MsTabs s ∧ CodeW.Dig.M.MidTabAt s ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  rw [sign_fold]
  set d := RodInit.dataSt SG_DB sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  obtain ⟨hro, htb, hmt⟩ := sg_data_tabs
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi),
    fun j hj i hi => by
      have hbo : msByteOff j ≤ 4096 := by interval_cases j <;> decide
      have hwl : msWordsLen j ≤ 88 := by interval_cases j <;> decide
      have := htb j hj i hi
      rw [bv_ofNat_add] at this ⊢
      exact (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this,
    ⟨fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
     fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
     fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
     fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩,
    fun a h h' => (hi_eq a h).trans (RodInit.data_zero SG_DB 6928 _ _ sgData_len (by decide) h')⟩

/-! ### The end -/

shrincs_block t195 := symRun {} (mC 125 2) (mP 125) 60
shrincs_block t198 := symRun {} (mC 128 1) (mP 128) 60
shrincs_block t199 := symRun {} (mC 129 2) (mP 129) 60

/-- The program stands at its last `ecall`. -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (PK : PackSpec) (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 125
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ Steps signImage s k cyc t ∧ cyc ≤ 80003 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : Steps signImage s 2 2 (t195.res.toState s) := m_steps 125 2 t195 (by decide) s h trivial
    refine ⟨2, 2, _, by decide, s1, by decide, ?_, rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 127 0x00000073#32 rfl _ (by simp [Result.toState_pc, t195.res, E.eval]; decide), decode_ecall]
  | some sig =>
    obtain ⟨p, h2, h3, h4, hro, ps, nds, gd, he, hpad, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : Steps signImage s 1 1 (t198.res.toState s) := m_steps 128 1 t198 (by decide) s p trivial
    have q2 : ((t198.res.toState s).getReg .x2).toNat = 0xffe4f0 := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hM : RO_R0 = 0xffe4f0 := rfl
    have hMS : RO_MS = 0xffe7f0 := rfl
    have hB : MS_TAB_END = 0xe10000 := rfl
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := PK (t198.res.toState s) ps nds gd rfl h3 h4 he hpad hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl) (by unfold StackMS MEMORY_BYTES; omega) (by omega)
    have p2' : u.pc = mP 129 := p2.trans (by simp [Result.toState_getReg, t198.res, RegFile.get, E.eval]; decide)
    have s3 : Steps signImage u 2 2 (t199.res.toState u) := m_steps 129 2 t199 (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 131 0x00000073#32 rfl _ (by simp [Result.toState_pc, t199.res, E.eval]; decide), decode_ecall]
    · cases h; exact hb

/-! ### The whole run -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 12 + T + 47700 + 29 + L + 80003
abbrev MAIN_CYC (T L : Nat) : Nat := 12 + T + 47700 + 158 + L + 80003

/-- The run from the initial state, with the loop as a hypothesis. -/
theorem body_run (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (PK : PackSpec) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → RVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] [] [] → SimRun signImage x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1000#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    SimRun signImage s (htTreeS searchP seed 3 0 >>= fun t => match t.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨p⟩ (rOfAns a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have hB : MS_TAB_END = 0xe10000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : Steps signImage s 11 11 (t0.res.toState s) := m_steps 0 11 t0 (by decide) s hpc trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have q3 : (t0.res.toState s).getReg .x3 = 0x1000#64 := rfl
  have q4 : (t0.res.toState s).getReg .x4 = 0x1000000#64 := rfl
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := HT (t0.res.toState s) seed 3 0 ADDR_L3_HEAP_2757 (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + msByteOff 3))
    rfl q3 rfl (by decide) (Or.inl rfl)
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ (by unfold StackMS; rw [q2]; decide) rfl rfl rfl rfl rfl
    (by simp [Result.toState_getReg, t0.res, RegFile.get, E.eval, BinOp.eval])
    (by simp [Result.toState_getReg, t0.res, RegFile.get, E.eval, BinOp.eval]; decide)
  have q1 : (t0.res.toState s).getReg .x1 = mP 11 := rfl
  generalize t0.res.toState s = v at *
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine srun (m := C + B + (1 + 47700 + 29 + L + 80003)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine sbind hT (m₂ := 1 + 47700 + 29 + L + 80003) ?_ (by omega)
  rintro u ⟨tips, top⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, htop⟩
  dsimp only at htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    show ADDR_L3_HEAP_2757.toNat + 64 = 0x40040 from rfl,
    show ADDR_L3_HEAP_2757.toNat + 128 * tip0 3 = 0x4ce00 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨
      ADDR_C2_CNT ≤ a.toNat ∧ a.toNat < ADDR_C1 + 26 * C1_STRIDE ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by unfold ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; omega)).trans (m1 a)
  rw [q1] at p1
  replace p1 : u.pc = mP 11 := p1.trans (by decide)
  obtain ⟨h3', h4'⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3'
  have s0 : Steps signImage u 1 1 (t10.res.toState u) := m_steps 11 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 125 else mP 12 := rfl
  cases top with
  | none =>
    dsimp only at htop ⊢
    rw [htop] at p0
    obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK _ none p0
    refine sdone (s0.trans s3) ⟨hD, ?_⟩ (by omega)
    simp only [ExecCost.add, MAIN_CYC]; omega
  | some p =>
  dsimp only at htop ⊢
  obtain ⟨x10, hpair⟩ := htop
  rw [x10] at p0
  replace p0 : (t10.res.toState u).pc = mP 12 := p0
  have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
  have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
  have x3 : (t10.res.toState u).getReg .x3 = u.getReg .x3 := rfl
  have x4 : (t10.res.toState u).getReg .x4 = u.getReg .x4 := rfl
  generalize t10.res.toState u = u' at *
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨
      ADDR_C2_CNT ≤ a.toNat ∧ a.toNat < ADDR_C1 + 26 * C1_STRIDE ∨ RO_R0 ≤ a.toNat → u'.getMem a = s.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨p⟩ := TopTreeAt.frame (s := u) ⟨hpair⟩ fun a _ => m0 a
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, wx1, w2, w3, w4, hq, fx, mz⟩ := mid_run u' p0 (x3.trans ((r1 _ (by decide)).trans q3)) (x4.trans ((r1 _ (by decide)).trans q4)) (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => by
      have hbo : msByteOff j ≤ 4096 := by interval_cases j <;> decide
      have hwl : msWordsLen j ≤ 88 := by interval_cases j <;> decide
      have := htb j hj i hi
      rw [bv_ofNat_add] at this ⊢
      exact (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this)
    lv
    ⟨fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine srun (m := 29 + (L + 80003)) (s0.trans s2) ?_ (by omega)
  refine sbind (salt0_run w p2 wx1 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) w3 w4 hq fx
    (fun a ha => (mz a ha).trans ((k2 a (by unfold ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha ⊢; omega)).trans (hz a (by unfold ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; omega) (by unfold ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; omega)))))
    (m₂ := L + 80003) ?_ (by omega)
  rintro x ans c2 ⟨hc2, hH⟩
  refine (hloop _ _ x hH).then_steps_var (M := 80003) ?_
  rintro y o c3 ⟨hc3, ho⟩ _
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK y o ho
  refine ⟨k', cyc', t, hk', s3, hD, ?_⟩
  simp only [ExecCost.add, MAIN_CYC] at hc3 ⊢; omega

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem sg_steps_lt : SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0) < CYCLE_LIMIT := by decide +kernel
theorem sg_cyc_lt : SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 1 < CYCLE_LIMIT := by decide +kernel

/-- **The sign program**, for every hash. -/
theorem sign_sim (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (hTree : HtTreeUSpec) (hBgs : BgsSpec) (PK : PackSpec) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission69 .sign (sk, msg))) (signIdealS searchP (againU fullUP) sk msg) := by
  obtain ⟨hpc, h2, hsd, hpr, hms, hro, htb, hmt, hz⟩ := SgTop.sign_init sk msg
  have hbody := SgTop.body_run HT PK (skSeedOf sk) (skPrfOf sk) msg _ _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [] [] [])
    (fun t3 r0 x h => SgTop.loop_run hTree hBgs M_FTS 0 0 [] [] [] [] x (Nat.zero_add _) (by decide) h)
    hpc h2 hsd hpr hms hro htb hmt hz
  refine hbody.halt sg_steps_lt ?_
  rintro t o c ⟨⟨hf, h5, h10, ho⟩, hc'⟩ _
  refine ⟨hf, h5, ?_, ho, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hc' 1) sg_cyc_lt

/-- `Open.sign` (`SkelSolution.lean`), from the four routines. -/
theorem sign_ok (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (hTree : HtTreeUSpec) (hBgs : BgsSpec) (PK : PackSpec) : ProgOkP layout69 images69 .sign := by
  rintro h ⟨sk, msg⟩
  have S := sign_sim HT hTree hBgs PK sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output submission69 .sign (sk, msg) h
  have hb := eval_run_compressions submission69 .sign (sk, msg) h
  have hy := eval_run_cycles submission69 .sign (sk, msg) h
  have hc := hashCalls_run submission69 .sign (sk, msg) h
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
