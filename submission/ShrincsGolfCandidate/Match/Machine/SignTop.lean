import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.ProgramSearchDefs

/-! # The whole run of sign, from the statements of its routines (`IfaceSign.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### The first state -/

/-- The first `n` words of a byte list. One pass, for the kernel. -/
def wordsOf : Nat → List Byte → List Word
  | 0, _ => []
  | n + 1, l => bytesToWordLE (l.take 8) :: wordsOf n (l.drop 8)
theorem wordsOf_get : ∀ (n i : Nat) (l : List Byte), i < n → (wordsOf n l).getD i 0 = bytesToWordLE ((l.drop (8 * i)).take 8)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, l, _ => by simp [wordsOf]
  | n + 1, i + 1, l, h => by
    rw [wordsOf, List.getD_cons_succ, wordsOf_get n i _ (by omega), List.drop_drop, show 8 + 8 * i = 8 * (i + 1) by ring]

theorem ms_len : msBytes.length = 4480 := by decide +kernel
theorem ms_words : wordsOf 560 msBytes = msWords := by decide +kernel
theorem sgRaw_len : sgRawData.length = 6928 := by
  unfold sgRawData sroBytes
  simp only [List.length_append, r0_len, r1_len, r14_len, ms_len, mt_len, ro_len]

theorem sgRaw_tabs : let d := RodInit.dataSt RO_R0 sgRawData
    RodataAt d ∧ MsTabs d ∧ CodeW.Dig.M.MidTabAt d := by
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hlen := sgRaw_len
  have hraw : sgRawData = r0Bytes ++ (r1Bytes ++ (r14Bytes ++ (msBytes ++ (mtBytes ++ roBytes)))) := by
    unfold sgRawData sroBytes; simp only [List.append_assoc]
  refine ⟨fun i hi => ?_, fun k hk i hi => ?_, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · have hw := RodInit.load_word sgRawData (688 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (688 + i) = RODATA_LO + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by rw [ms_len]; omega), ms_len,
      drop_take_right (by rw [mt_len]; omega), mt_len,
      show 8 * (688 + i) - 256 - 256 - 256 - 4480 - 256 = 8 * i by omega]
    exact ro_words i hi
  · have upper := (ms_room.1 k hk).1
    have hw := RodInit.load_word sgRawData (96 + (msOffset k + i)) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [bv_ofNat_add, show RO_MS + 8 * msOffset k + 8 * i = RO_R0 + 8 * (96 + (msOffset k + i)) by omega, hw, hraw,
      drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      show 8 * (96 + (msOffset k + i)) - 256 - 256 - 256 = 8 * (msOffset k + i) by omega,
      drop_take_left (by rw [ms_len]; omega), ← wordsOf_get 560 (msOffset k + i) msBytes (by omega), ms_words]
  · have hw := RodInit.load_word sgRawData i RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [h0] at hw
    rw [hw, hraw, drop_take_left (by rw [r0_len]; omega)]; exact r0_words i hi
  · have hw := RodInit.load_word sgRawData (32 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (32 + i) = 0xffe5f0 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      show 8 * (32 + i) - 256 = 8 * i by omega, drop_take_left (by rw [r1_len]; omega)]; exact r1_words i hi
  · have hw := RodInit.load_word sgRawData (64 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (64 + i) = 0xffe6f0 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      show 8 * (64 + i) - 256 - 256 = 8 * i by omega, drop_take_left (by rw [r14_len]; omega)]; exact r14_words i hi
  · have hw := RodInit.load_word sgRawData (656 + i) RO_R0 initialMachine (by rw [hlen]; decide) (by rw [hlen]; omega)
    rw [show RO_R0 + 8 * (656 + i) = 0xfff970 + 8 * i by omega] at hw
    rw [hw, hraw, drop_take_right (by rw [r0_len]; omega), r0_len,
      drop_take_right (by rw [r1_len]; omega), r1_len,
      drop_take_right (by rw [r14_len]; omega), r14_len,
      drop_take_right (by rw [ms_len]; omega), ms_len,
      show 8 * (656 + i) - 256 - 256 - 256 - 4480 = 8 * i by omega, drop_take_left (by rw [mt_len]; omega)]; exact mt_words i hi

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt RO_R0 sgRawData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
      (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 (BitVec.ofNat 64 RO_R0) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgRawData).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ SkSeedInMem s (skSeedOf sk) ∧
    SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧ RodataAt s ∧ MsTabs s ∧ CodeW.Dig.M.MidTabAt s ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  rw [sign_fold]
  set d := RodInit.dataSt RO_R0 sgRawData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 RO_R0)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 (BitVec.ofNat 64 RO_R0)).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  obtain ⟨dro, dms, dmt⟩ := sgRaw_tabs
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (dro i hi),
    fun j hj i hi => have upper := (ms_room.1 j hj).1; (hi_eq _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (dms j hj i hi),
    ⟨fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (dmt.r0 i hi),
     fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (dmt.r1 i hi),
     fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (dmt.r14 i hi),
     fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (dmt.mid i hi)⟩,
    fun a h h' => (hi_eq a h).trans (RodInit.data_zero RO_R0 6928 _ _ sgRaw_len (by decide) h')⟩

shrincs_block tboot := symRun {} (mC 0 1) (mP 0) 60

theorem boot_run (s : MachineState) (hpc : s.pc = 0x1000#64) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = 0x1004#64 ∧ u.getReg .x2 = s.getReg .x2 ∧
      u.getReg .x15 = 0x1000000#64 ∧ ∀ a, u.getMem a = s.getMem a :=
  ⟨tboot.res.toState s, m_steps 0 1 tboot (by decide) s hpc trivial, rfl, rfl, rfl, fun _ => rfl⟩

/-! ### The end -/

shrincs_block t195 := symRun {} (mC 195 2) (mP 195) 60
shrincs_block t199 := symRun {} (mC 199 2) (mP 199) 60

/-- The program stands at its last `ecall`. -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 195
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 2 ∧ Steps signImage s k cyc t ∧ cyc ≤ 2 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : Steps signImage s 2 2 (t195.res.toState s) := m_steps 195 2 t195 (by decide) s h trivial
    refine ⟨2, 2, _, by decide, s1, by decide, ?_, rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 197 0x00000073#32 rfl _ rfl, decode_ecall]
  | some sig =>
    have s3 : Steps signImage s 2 2 (t199.res.toState s) := m_steps 199 2 t199 (by decide) s h.1 trivial
    refine ⟨2, 2, _, by decide, s3, by decide, ?_, rfl, rfl, fun sig hsig => ?_⟩
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 201 0x00000073#32 rfl _ rfl, decode_ecall]
    · cases hsig; exact h.2

/-! ### The whole run -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 11 + T + 43500 + 32 + L + 2
abbrev MAIN_CYC (T L : Nat) : Nat := 11 + T + 43500 + 161 + L + 2

/-- The run from a state like the first one, with the loop as a hypothesis. -/
theorem body_run (HT : SparseTreeSpec) (img : MainCode) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → MRVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 {} → SimRun signImage x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1004#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h15 : s.getReg .x15 = 0x1000000#64) (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    SimRun signImage s (Sparse.treeM searchP seed >>= fun t => match t.1.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨p, t.2⟩ (rOfAnsM a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : Steps signImage s 9 9 (t0.res.toState s) := m_steps 1 9 t0 (by decide) s hpc trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := HT (t0.res.toState s) seed (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide) (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ q2 rfl rfl rfl rfl rfl
      (by change s.getReg .x15 + 0xfffffffffffffbf0#64 = _; rw [h15]; decide) rfl
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  generalize t0.res.toState s = v at *
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine srun (m := C + B + (1 + 43500 + 32 + L + 2)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine sbind hT (m₂ := 1 + 43500 + 32 + L + 2) ?_ (by omega)
  rintro u ⟨⟨top⟩, cache⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, htop⟩
  dsimp only at htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by omega)).trans (m1 a)
  rw [q1] at p1
  replace p1 : u.pc = mP 10 := p1.trans (by decide)
  obtain ⟨h3, h4⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3
  have s0 : Steps signImage u 1 1 (t10.res.toState u) := m_steps 10 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 195 else mP 11 := rfl
  cases top with
  | none =>
    dsimp only at htop ⊢
    rw [htop] at p0
    obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run _ none p0
    refine sdone (s0.trans s3) ⟨hD, ?_⟩ (by omega)
    simp only [ExecCost.add, MAIN_CYC]; omega
  | some p =>
  dsimp only at htop ⊢
  obtain ⟨x10, hpair, hcache⟩ := htop
  rw [x10] at p0
  replace p0 : (t10.res.toState u).pc = mP 11 := p0
  have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
  have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
  generalize t10.res.toState u = u' at *
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u'.getMem a = s.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨p, cache⟩ := TopTreeAt.frame (s := u) ⟨hpair⟩ fun a _ => m0 a
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, w5, w10, w11, w12, w2, hq, fx, mz⟩ := mid_run u' p0 (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => have upper := (ms_room.1 j hj).1; (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv (hcache.frame fun a _ => m0 a)
    ⟨fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine srun (m := 32 + (L + 2)) (s0.trans s2) ?_ (by omega)
  refine sbind (salt0_run img w p2 w5 w10 w11 w12 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 2) ?_ (by omega)
  rintro x ans c2 ⟨hc2, hH⟩
  refine (hloop _ _ x hH).then_steps_var (M := 2) ?_
  rintro y o c3 ⟨hc3, ho⟩ _
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run y o ho
  refine ⟨k', cyc', t, hk', s3, hD, ?_⟩
  simp only [ExecCost.add, MAIN_CYC] at hc3 ⊢; omega

/-! ### Hybrid Cold + `TopRun` Main Body (`end_run_cold`, `SparseTreeSpecTopAt`, `body_run_top`) -/

section HybridBody

open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem end_run_cold (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 195
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 2 ∧ ColdSteps s k cyc t ∧ cyc ≤ 2 ∧ Done t o ∧ ColdPC t.pc := by
  cases o with
  | none =>
    have s1 : ColdSteps s 2 2 (t195.res.toState s) := m_steps_cold 195 2 t195 (by decide) s h
      (by simp [Result.obligsSafe, t195.res, Oblig.allSafe])
    refine ⟨2, 2, _, by decide, s1, by decide, ⟨?_, rfl, rfl, fun sig h => by cases h⟩, by change ColdPC (mP 197); unfold ColdPC; decide⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 197 0x00000073#32 rfl _ rfl, decode_ecall]
  | some sig =>
    have s3 : ColdSteps s 2 2 (t199.res.toState s) := m_steps_cold 199 2 t199 (by decide) s h.1
      (by simp [Result.obligsSafe, t199.res, Oblig.allSafe])
    refine ⟨2, 2, _, by decide, s3, by decide, ⟨?_, rfl, rfl, fun sig hsig => ?_⟩, by change ColdPC (mP 201); unfold ColdPC; decide⟩
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 201 0x00000073#32 rfl _ rfl, decode_ecall]
    · cases hsig; exact h.2

/-- Layer-3 sparse top tree contract lifted to `TopRun`. -/
def SparseTreeSpecTopAt (trOwn trSteps : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (m tab : Word),
    s.pc = SG_PC_ht_tree →
    MetaAt s m 3 → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed →
    s.getReg .x2 = BitVec.ofNat 64 RO_R0 →
    s.getReg .x10 = 3#64 → s.getReg .x11 = 0#64 → s.getReg .x12 = ADDR_L3_HEAP →
    s.getReg .x13 = (-1) → s.getReg .x14 = (-1) → s.getReg .x15 = m → s.getReg .x16 = tab →
    TopRun s (Sparse.treeM searchP seed) trSteps (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (0x70000, 0x87400), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk s 272] ∧
      Cost c trOwn (trBl 3) ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt t ⟨p, r.2⟩)

abbrev MAIN_STEPS_HYB (T L : Nat) : Nat := 21 * 9 + T + (21 * 43501 + 700 + L + 42)
abbrev MAIN_CYC_HYB (T L : Nat) : Nat := 21 * 9 + T + 21 * 43501 + 900 + L + 42

theorem body_run_top {trOwn trSteps : Nat} (HT : SparseTreeSpecTopAt trOwn trSteps) (img : MainCode)
    (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → MRVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 {} → TopRun x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1004#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h15 : s.getReg .x15 = 0x1000000#64)
    (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    TopRun s (Sparse.treeM searchP seed >>= fun t => match t.1.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨p, t.2⟩ (rOfAnsM a))
      (MAIN_STEPS_HYB trSteps L)
      (fun t o c => Done t o ∧ ColdPC t.pc ∧ c.cycles ≤ MAIN_CYC_HYB (ORACLE_QUERY_RISCV_CYCLES * trBl 3 + trOwn) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : ColdSteps s 9 9 (t0.res.toState s) := m_steps_cold 1 9 t0 (by decide) s hpc
    (by simp [Result.obligsSafe, t0.res, Oblig.allSafe])
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := HT (t0.res.toState s) seed (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ q2 rfl rfl rfl rfl rfl
    (by change s.getReg .x15 + 0xfffffffffffffbf0#64 = _; rw [h15]; decide) rfl
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  generalize t0.res.toState s = v at *
  have hbind := hT.bind_flat (m₂ := 21 * 43501 + 700 + L + 42)
    (ideal₂ := fun t => match t.1.top with
      | none => pure none
      | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨p, t.2⟩ (rOfAnsM a))
    (Q := fun t o c => Done t o ∧ ColdPC t.pc ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * trBl 3 + trOwn + 21 * 43501 + 900 + K + 42) ?_
  · refine (TopRun.steps_then s1 hbind).conseq (by unfold MAIN_STEPS_HYB; omega) ?_
    rintro t o c ⟨c0, c1, _, hc0c, _, _, ⟨hd, hcold, hc1c⟩, _, rfl⟩ _
    exact ⟨hd, hcold, by simp only [ExecCost.add, MAIN_CYC_HYB] at *; omega⟩
  · rintro u ⟨⟨top⟩, cache⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, htop⟩ _
    dsimp only at htop ⊢
    have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
    simp only [MemEqOutside, stk, sp, hA, hB, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M1
    have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
      fun a ha => (M1 a (by omega)).trans (m1 a)
    rw [q1] at p1
    replace p1 : u.pc = mP 10 := p1.trans (by decide)
    obtain ⟨h3, h4⟩ := hc1
    have hc1_cyc : c1.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * trBl 3 + trOwn := by
      have := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h4; omega
    have s0 : ColdSteps u 1 1 (t10.res.toState u) := m_steps_cold 10 1 t10 (by decide) u p1
      (by simp [Result.obligsSafe, t10.res, Oblig.allSafe])
    have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 195 else mP 11 := rfl
    cases top with
    | none =>
      dsimp only at htop ⊢
      rw [htop] at p0
      obtain ⟨k', cyc', t, hk', s3, hc', hD, hcold⟩ := end_run_cold _ none p0
      refine (TopRun.of_cold_steps_val (s0.trans s3) (none : Option Sig)).conseq (by omega) ?_
      rintro t' o' c' ⟨rfl, rfl, _, hc'c, _, _⟩ _
      exact ⟨hD, hcold, by simp only [ExecCost.add] at *; omega⟩
    | some p =>
      dsimp only at htop ⊢
      obtain ⟨x10, hpair, hcache⟩ := htop
      rw [x10] at p0
      replace p0 : (t10.res.toState u).pc = mP 11 := p0
      have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
      have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
      generalize t10.res.toState u = u' at *
      have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u'.getMem a = s.getMem a :=
        fun a ha => (m0 a).trans (k1 a ha)
      have lv : TopTreeAt u' ⟨p, cache⟩ := TopTreeAt.frame (s := u) ⟨hpair⟩ fun a _ => m0 a
      obtain ⟨w, k, cyc, hk, hcyc, s2, p2, w5, w10, w11, w12, w2, hq, fx, mz⟩ := mid_run_cold u' p0 (seed := seed) (prf := prf) (msg := msg)
        ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
        (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
        (fun j hj i hi => have upper := (ms_room.1 j hj).1; (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv (hcache.frame fun a _ => m0 a)
        ⟨fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
         fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
         fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
         fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩
        (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
      have hsalt := TopRun.of_hybRun (salt0_run_hyb img w p2 w5 w10 w11 w12 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) hq fx
        (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega)))))
      have htail := hsalt.bind_flat (m₂ := L + 42)
        (Q := fun t o c => Done t o ∧ ColdPC t.pc ∧ c.cycles ≤ 900 + K + 42) fun x ans c2 ⟨hc2, hH⟩ _ =>
        ((hloop _ _ x hH).then_steps_var (M := 2) (Q := fun t o c => Done t o ∧ ColdPC t.pc ∧ c.cycles ≤ K + 42)
          fun y o c3 ⟨hc3, ho⟩ _ => by
            obtain ⟨k', cyc', t, hk', s3, hc', hD, hcold⟩ := end_run_cold y o ho
            exact ⟨k', cyc', t, hk', s3, fun _ _ _ hhc' => ⟨hD, hcold, by simp only [ExecCost.add] at *; omega⟩⟩).conseq le_rfl
          fun _ _ _ ⟨hD, hcold, hc3'⟩ _ => ⟨hD, hcold, by simp only [ExecCost.add] at *; omega⟩
      refine (TopRun.steps_then (s0.trans s2) htail).conseq (by omega) ?_
      rintro t o c ⟨c0, c2, _, hc0c, _, _, ⟨hD, hcold, hc2c⟩, _, rfl⟩ _
      exact ⟨hD, hcold, by simp only [ExecCost.add] at *; omega⟩

end HybridBody

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- The caller includes the boot and halt instructions and charges the
80,000-cycle pack allowance once, even across all retries. -/
theorem signer_price :
    1 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 1 + 3324 =
      SG_ONCE + (REJ_CAP + 1) * SG_TRY + M_FTS * 260 := by
  rw [← attempt_price.2, sg_prices.2.2.2.1, sg_prices.2.2.2.2.1]
  unfold SgTop.MAIN_CYC SgTop.LOOP_CYC SgTop.ATT_C
  omega

/-- **The sign program**, for every hash. -/
theorem sign_sim (HT : SparseTreeSpec) (img : SgTop.MainCode) (HS : SparseHtSignSpec) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission69 .sign (sk, msg))) (signIdealS searchP (againU fullUP) sk msg) := by
  obtain ⟨hpc, h2, hsd, hpr, hms, hro, htb, hmt, hz⟩ := SgTop.sign_init sk msg
  obtain ⟨u, hboot, up, u2, u15, umem⟩ := SgTop.boot_run _ hpc
  have hbody := SgTop.body_run HT img (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 {})
    (fun t3 r0 x h => SgTop.loop_run img HS M_FTS 0 0 {} x (Nat.zero_add _) (by decide) h)
    up (u2.trans h2) u15
    ⟨(umem _).trans hsd.1, (umem _).trans hsd.2⟩
    ⟨(umem _).trans hpr.1, (umem _).trans hpr.2⟩
    (fun i hi => (umem _).trans (hms i hi))
    (fun i hi => (umem _).trans (hro i hi))
    (fun j hj i hi => (umem _).trans (htb j hj i hi))
    ⟨fun i hi => (umem _).trans (hmt.r0 i hi), fun i hi => (umem _).trans (hmt.r1 i hi),
     fun i hi => (umem _).trans (hmt.r14 i hi), fun i hi => (umem _).trans (hmt.mid i hi)⟩
    (fun a h1 h2 => (umem a).trans (hz a h1 h2))
  have hfull := SgTop.srun
    (m' := 1 + SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0))
    (Q := fun t o c => SgTop.Done t o ∧ c.cycles ≤ 1 +
      SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0))
    hboot (hbody.conseq le_rfl (by
      rintro t o c ⟨hd, hcost⟩ _
      exact ⟨hd, by simp only [ExecCost.add]; exact Nat.add_le_add le_rfl hcost⟩)) le_rfl
  refine hfull.halt (by decide +kernel) ?_
  rintro t o c ⟨⟨hf, h5, h10, ho⟩, hc'⟩ _
  refine ⟨hf, h5, ?_, ho, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · have h1 : 1 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 1 < CYCLE_LIMIT :=
      Nat.lt_of_le_of_lt (Nat.le.intro signer_price) sg_sum
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hc' 1) h1

/-- `Open.sign` (`SkelSolution.lean`), from the main loop and sparse routines. -/
theorem sign_ok (HT : SparseTreeSpec) (img : SgTop.MainCode) (HS : SparseHtSignSpec) : ProgOkP layout69 images69 .sign := by
  rintro h ⟨sk, msg⟩
  have S := sign_sim HT img HS sk msg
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
