import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.Machine.SgGen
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
theorem sro_len : sroBytes.length = 5904 := by unfold sroBytes; rw [List.length_append, ms_len, ro_len]
theorem sro_ms {i : Nat} (hi : i < 560) : bytesToWordLE ((sroBytes.drop (8 * i)).take 8) = msWords.getD i 0 := by
  rw [← ms_words, wordsOf_get 560 i _ hi, sroBytes, List.drop_append_of_le_length (by rw [ms_len]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, ms_len]; omega)]
theorem sro_ro {i : Nat} (hi : i < 178) : bytesToWordLE ((sroBytes.drop (8 * (560 + i))).take 8) = roWords.getD i 0 := by
  rw [← ro_words i hi, sroBytes, show 8 * (560 + i) = msBytes.length + 8 * i by rw [ms_len]; ring, List.drop_length_add_append]

theorem sg_len : sgData.length = 752 := by decide +kernel
/-- [zG] The last 19 dwords of the image data are those of `roWords`. -/
theorem sg_tail : ∀ i < 18, bytesToWordLE ((sgData.drop (8 * (76 + i))).take 8) = roWords.getD (160 + i) 0 := by decide +kernel

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt SG_DB sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 SG_DB) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

theorem sg_data : SgGen.LebAt (RodInit.dataSt SG_DB sgData) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 SG_DB) sgData (by decide) (by rw [sg_len]; decide) i (by rw [sg_len]; omega)
  rw [bv_ofNat_add] at h
  rw [show (0xfffd10 : Nat) = SG_DB from rfl, h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [sg_len]; omega), Option.getD_some]

/-- [zG] The first state: the stream at `SG_DB`, the last 19 dwords of `roWords` in place, zeros below. -/
theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 SG_DB ∧ s.getReg .x8 = 0#64 ∧ SkSeedInMem s (skSeedOf sk) ∧ SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧
      SgGen.LebAt s ∧ (∀ i < 18, s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * (160 + i))) = roWords.getD (160 + i) 0) ∧
      ∀ a : Word, 80 ≤ a.toNat → a.toNat < SG_DB → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have hB : SG_DB = 0xfffd10 := rfl
  rw [sign_fold]
  set d := RodInit.dataSt SG_DB sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 := RodInit.load_bytes _ 0 sk rfl (by decide)
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    by rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), h2, h1, hd, RodInit.dataSt,
      getReg_writeBytesAsWords, getReg_writeBytesAsWords, getReg_writeBytesAsWords]; rfl,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    sg_data.of_getMem_eq fun a ha => (m a).trans ((m2 a (.inr (by omega))).trans (m1 a (by omega))), fun i hi => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * (160 + i))).toNat = RODATA_LO + 8 * (160 + i) := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m2 _ (.inr (by omega)), m1 _ (by omega), show RODATA_LO + 8 * (160 + i) = SG_DB + 8 * (76 + i) by omega]
    exact (RodInit.load_word sgData (76 + i) SG_DB _ (by rw [sg_len]; decide) (by rw [sg_len]; omega)).trans (sg_tail i hi)
  · rw [m, m2 _ (.inr h), m1 _ (by omega)]
    exact RodInit.data_zero SG_DB 752 _ _ sg_len (by decide) (by omega)

/-! ### The end -/

shrincs_block t195 := symRun {} (mC 190 2) (mP 190) 60
shrincs_block t198 := symRun {} (mC 193 1) (mP 193) 60
shrincs_block t199 := symRun {} (mC 194 2) (mP 194) 60

/-- The program stands at its last `ecall`. -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (PK : PackSpec) (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 190
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ Steps signImage s k cyc t ∧ cyc ≤ 80003 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : Steps signImage s 2 2 (t195.res.toState s) := m_steps 190 2 t195 (by decide) s h trivial
    refine ⟨2, 2, _, by decide, s1, by decide, ?_, rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 192 0x00000073#32 rfl _ rfl, decode_ecall]
  | some sig =>
    obtain ⟨p, -, hro, ps, nds, gd, he, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : Steps signImage s 1 1 (t198.res.toState s) := m_steps 193 1 t198 (by decide) s p trivial
    -- `pack_sig` has no frame: it ends with a jump to the halt code (`mP 194`), not with a return to `ra`.
    obtain ⟨u, k, cyc, hk, hc, s2, p2, -, hb⟩ := PK (t198.res.toState s) ps nds gd rfl he hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl)
    have p2' : u.pc = mP 194 := p2
    have s3 : Steps signImage u 2 2 (t199.res.toState u) := m_steps 194 2 t199 (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 196 0x00000073#32 rfl _ rfl, decode_ecall]
    · cases h; exact hb

/-! ### The whole run -/

/-- The table of sign after the start: the seven search tables, then the table of the verifier. -/
theorem tabs_of_words {t : MachineState} (hm : ∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = msWords.getD k 0)
    (hr : ∀ k < 160, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0)
    (htl : ∀ i < 18, t.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * (160 + i))) = roWords.getD (160 + i) 0) :
    RodataAt t ∧ MsTabs t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  refine ⟨fun i hi => ?_, fun j hj i hi => ?_⟩
  · by_cases h : i < 160
    · rw [hR]; exact hr i h
    · have e := htl (i - 160) (by omega)
      rwa [show 160 + (i - 160) = i by omega] at e
  · rw [bv_ofNat_add, show RO_MS + 640 * j + 8 * i = 0xffe8f0 + 8 * (80 * j + i) by omega, hm _ (by omega)]

/-- Steps of the start: the jump to the table generator and its run (`SgGen.sg_run`, at most 10,000). -/
abbrev DEC_STEPS : Nat := 10001
abbrev MAIN_STEPS (T L : Nat) : Nat := 10 + DEC_STEPS + T + 49200 + 24 + L + 80003
abbrev MAIN_CYC (T L : Nat) : Nat := 10 + DEC_STEPS + T + 49200 + 153 + L + 80003

/-- The run from a state like the first one, with the loop as a hypothesis. -/
theorem body_run (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (PK : PackSpec) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → RVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] → SimRun signImage x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1000#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 SG_DB) (h8 : s.getReg .x8 = 0#64) (hsd0 : SkSeedInMem s seed) (hpr0 : SkPrfInMem s prf) (hms0 : MsgInMem s msg)
    (hleb : SgGen.LebAt s) (htl : ∀ i < 18, s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * (160 + i))) = roWords.getD (160 + i) 0)
    (hz0 : ∀ a : Word, 80 ≤ a.toNat → a.toNat < SG_DB → s.getMem a = 0) :
    SimRun signImage s (htTreeS searchP seed 3 0 none [] >>= fun t => match t.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨t.nds, p⟩ (rOfAns a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have hB : MS_TAB_END = 0xd96000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hD : SG_DB = 0xfffd10 := rfl
  -- word 0 jumps to the table generator, which comes back to word 1
  have sE : Steps signImage s 1 1 (tE.res.toState s) := m_steps 0 1 tE (by decide) s hpc trivial
  obtain ⟨d, kd, cd, hkd, hcd, sd, dpc, d2, d15, dms, dro, dm⟩ := SgGen.sg_run (tE.res.toState s) rfl h2 h8 (hleb.of_getMem_eq fun a _ => rfl)
    (fun a h h' => hz0 a (by omega) (by omega))
  have s1 : Steps signImage d 9 9 (t0.res.toState d) := m_steps 1 9 t0 (by decide) d dpc trivial
  have md : ∀ a : Word, a.toNat < RO_MS ∨ RODATA_LO + 8 * 160 ≤ a.toNat → d.getMem a = s.getMem a := fun a h => (dm a (by omega)).trans rfl
  obtain ⟨hro0, htb0⟩ := tabs_of_words dms dro (fun i hi => (md _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (htl i hi))
  have q15 : (t0.res.toState d).getReg .x15 = BitVec.ofNat 64 (RODATA_LO + 128 * 3) := by
    have e : (t0.res.toState d).getReg .x15 = d.getReg .x15 + 0xfffffffffffffbf0#64 := rfl
    rw [e, d15]; decide
  have q1 : (t0.res.toState d).getReg .x1 = mP 10 := rfl
  have q2 : (t0.res.toState d).getReg .x2 = BitVec.ofNat 64 RO_MS := d2
  have vpc : (t0.res.toState d).pc = SG_PC_ht_tree := rfl
  have m1 : ∀ a : Word, a.toNat < RO_MS ∨ RODATA_LO + 8 * 160 ≤ a.toNat → (t0.res.toState d).getMem a = s.getMem a := fun a h => md a h
  have hro : RodataAt (t0.res.toState d) := fun i hi => hro0 i hi
  have htb : MsTabs (t0.res.toState d) := fun j hj i hi => htb0 j hj i hi
  have hsd : SkSeedInMem (t0.res.toState d) seed := ⟨(m1 _ (.inl (by decide))).trans hsd0.1, (m1 _ (.inl (by decide))).trans hsd0.2⟩
  have hpr : SkPrfInMem (t0.res.toState d) prf := ⟨(m1 _ (.inl (by decide))).trans hpr0.1, (m1 _ (.inl (by decide))).trans hpr0.2⟩
  have hms : MsgInMem (t0.res.toState d) msg := fun i hi => (m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hms0 i hi)
  have hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_MS → (t0.res.toState d).getMem a = 0 := fun a h h' => (m1 a (.inl h')).trans (hz0 a h (by omega))
  have hT := HT (t0.res.toState d) seed 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) vpc rfl (by decide) (Or.inl rfl)
    (fun i hi => hro.meta (by decide) i hi) (by decide) (by rw [q2]; decide) (by decide) (fun i hi => htb 3 (by decide) i hi) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ (fun p h => by cases h) (fun p h => by cases h) (fun c => by rw [List.getD_nil]; decide) (by unfold StackMS; rw [q2]; decide)
    rfl rfl rfl rfl rfl q15 rfl
  generalize t0.res.toState d = v at *
  clear dm dms dro md m1 hsd0 hpr0 hms0 hz0 htl hleb hro0 htb0
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine srun (m := C + B + (1 + 49200 + 24 + L + 80003)) ((sE.trans sd).trans s1) ?_ (by unfold MAIN_STEPS DEC_STEPS; omega)
  refine sbind hT (m₂ := 1 + 49200 + 24 + L + 80003) ?_ (by omega)
  rintro u ⟨nds, mids, top⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, hlv, -, htop⟩
  dsimp only at hlv htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe8f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_MS ≤ a.toNat → u.getMem a = v.getMem a :=
    fun a ha => M1 a (by omega)
  rw [q1] at p1
  replace p1 : u.pc = mP 10 := p1.trans (by decide)
  obtain ⟨h3, h4⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3
  have s0 : Steps signImage u 1 1 (t10.res.toState u) := m_steps 10 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 190 else mP 11 := rfl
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
  replace p0 : (t10.res.toState u).pc = mP 11 := p0
  have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
  have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
  generalize t10.res.toState u = u' at *
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_MS ≤ a.toNat → u'.getMem a = v.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨nds, p⟩ := TopTreeAt.frame (s := u) ⟨hlv, hpair⟩ fun a _ => m0 a
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, w5, w10, w11, w12, w2, hq, fx, mz⟩ := mid_run u' p0 (x2.trans ((r1 _ (by decide)).trans q2)) (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine srun (m := 24 + (L + 80003)) (s0.trans s2) ?_ (by omega)
  refine sbind (salt0_run w p2 w5 w10 w11 w12 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 80003) ?_ (by omega)
  rintro x ans c2 ⟨hc2, hH⟩
  refine (hloop _ _ x hH).then_steps_var (M := 80003) ?_
  rintro y o c3 ⟨hc3, ho⟩ _
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK y o ho
  refine ⟨k', cyc', t, hk', s3, hD, ?_⟩
  simp only [ExecCost.add, MAIN_CYC, DEC_STEPS] at hc3 ⊢; omega

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- **The sign program**, for every hash (L0-unsent ideal `signIdealU`). -/
theorem sign_sim (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (BG : BgsSpec) (HS : HtSignSpec) (PK : PackSpec) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission69 .sign (sk, msg))) (signIdealU searchP fullUP (againU fullUP) sk msg) := by
  obtain ⟨hpc, h2, h8, hsd, hpr, hms, hleb, htl, hz⟩ := SgTop.sign_init sk msg
  refine (SgTop.body_run HT PK (skSeedOf sk) (skPrfOf sk) msg _ _ _ (fun t3 r0 => signLoopU fullUP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [])
    (fun t3 r0 x h => SgTop.loop_run BG HS M_FTS 0 0 [] [] x (Nat.zero_add _) (by decide) h) hpc h2 h8 hsd hpr hms hleb htl hz).halt (by decide +kernel) ?_
  rintro t o c ⟨⟨hf, h5, h10, ho⟩, hc⟩ _
  refine ⟨hf, h5, ?_, ho, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · have h1 : SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 1 ≤ 2 ^ 26 * 260 + 26 * SG_TRY + SG_ONCE := by decide +kernel
    exact lt_of_le_of_lt ((Nat.succ_le_succ hc).trans h1) sg_sum

/-- Output, compressions, calls, and cycle bound of `.sign` against `signIdealU searchP fullUP (againU fullUP)`. -/
theorem sign_ok_u (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (BG : BgsSpec) (HS : HtSignSpec) (PK : PackSpec) :
    ∀ (h : Hash) (input : Input S2769.Red.Sizes69 .sign),
      let r := evalWithAnswerFn h ((sub69 layout69 images69).run .sign input)
      r.output = evalWithAnswerFn h (signIdealU searchP fullUP (againU fullUP) input.1 input.2) ∧
      r.compressions = compBlocks h (signIdealU searchP fullUP (againU fullUP) input.1 input.2) ∧
      S2795.Transfer.calls h ((sub69 layout69 images69).run .sign input) = S2795.Transfer.calls h (signIdealU searchP fullUP (againU fullUP) input.1 input.2) ∧
      r.cycles < CYCLE_LIMIT := by
  rintro h ⟨sk, msg⟩
  have S := sign_sim HT BG HS PK sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output submission69 .sign (sk, msg) h
  have hb := eval_run_compressions submission69 .sign (sk, msg) h
  have hy := eval_run_cycles submission69 .sign (sk, msg) h
  have hc := hashCalls_run submission69 .sign (sk, msg) h
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealU searchP fullUP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealU searchP fullUP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
