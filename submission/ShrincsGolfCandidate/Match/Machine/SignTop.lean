import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.Machine.RodecS
import ShrincsGolfCandidate.Match.Machine.MtGen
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

/-- The last 18 words of the table of the verifier stand in the image as they are, after the stream. -/
theorem sg_tail : ∀ j < 18, bytesToWordLE ((sgData.drop (8 * (72 + j))).take 8) = roWords.getD (160 + j) 0 := by decide +kernel

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt SG_DB sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 SG_DB) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

/-- The initial state: the parameters of the search tables and the run lengths of the rank table at `SG_DB`, the table of the verifier
still packed (`RodecS.LebAt`) but for its last 18 words. -/
theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 SG_DB ∧ SkSeedInMem s (skSeedOf sk) ∧ SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧
      RodecS.LebAt s ∧ (∀ k < 23, s.getMem (BitVec.ofNat 64 (SG_DB + 8 * k)) = SgGen.pDw k) ∧
      (∀ i, 160 ≤ i → i < 178 → s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * i)) = roWords.getD i 0) ∧
      ∀ a : Word, 80 ≤ a.toNat → a.toNat < SG_DB → s.getMem a = 0 := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hD : SG_DB = 0xfffd30 := rfl
  rw [sign_fold]
  set d := RodInit.dataSt SG_DB sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 := RodInit.load_bytes _ 0 sk rfl (by decide)
  have l0 : RodecS.LebAt d := RodecS.LebAt.of_writeBytesAsWords initialMachine
  have l1 : RodecS.LebAt s1 := l0.writeBytesAsWords_below _ _ (by rw [RodInit.len_bytes]; decide)
  have l2 : RodecS.LebAt s2 := l1.writeBytesAsWords_below _ _ (by rw [RodInit.len_bytes]; decide)
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)), l2.setReg _ _, fun j hj => ?_, fun i hi hi' => ?_,
    fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (SG_DB + 8 * j)).toNat = SG_DB + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m2 _ (.inr (by omega)), m1 _ (by omega)]
    exact RodInit.load_word sgData j SG_DB _ (by rw [RodecS.data_length]; decide) (by rw [RodecS.data_length]; omega)
  · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * i)).toNat = RODATA_LO + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m2 _ (.inr (by omega)), m1 _ (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = 160 + j := ⟨i - 160, by omega⟩
    rw [show RODATA_LO + 8 * (160 + j) = SG_DB + 8 * (72 + j) by omega]
    exact (RodInit.load_word sgData (72 + j) SG_DB _ (by rw [RodecS.data_length]; decide) (by rw [RodecS.data_length]; omega)).trans (sg_tail j (by omega))
  · rw [m, m2 _ (.inr h), m1 _ (by omega)]
    exact RodInit.data_zero SG_DB 720 _ _ RodecS.data_length (by decide) h'

/-- The start: the first instruction jumps to the generator of the search tables, which jumps to the generator of the rank table, which
falls through into the decoder of the table of the verifier; that leaves the tables where `RO_MS`, `RO_MT` and `RODATA_LO` say, does the
first instruction of the old program (`lui a5, 0x1000`) and comes back to the second. -/
theorem boot_run (sk : SecretKey) (msg : Message) : ∃ d, Steps signImage (initialState submission69 .sign (sk, msg)) (1 + 2135 + 1 + 1212 + 3153) (1 + 2135 + 1 + 1212 + 3153) d ∧
    d.pc = mP 1 ∧ d.getReg .x2 = BitVec.ofNat 64 RO_MS ∧ d.getReg .x15 = 0x1000000#64 ∧ SkSeedInMem d (skSeedOf sk) ∧ SkPrfInMem d (skPrfOf sk) ∧
    MsgInMem d msg ∧ RodataAt d ∧ MsTabs d ∧ CodeW.Dig.M.MidTabAt d ∧ ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_MS → d.getMem a = 0 := by
  obtain ⟨hpc, h2, hsd, hpr, hms, hleb, hpar, htail, hz⟩ := sign_init sk msg
  set s := initialState submission69 .sign (sk, msg)
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have hT : RO_MT = 0xfff970 := rfl
  have hD : SG_DB = 0xfffd30 := rfl
  have hb : Steps signImage s 1 1 (tE.res.toState s) := m_steps 0 1 tE (by decide) s hpc trivial
  obtain ⟨g, hg, hgp, hg2, hg6, hgw, hgm⟩ := SgGen.gen_run (tE.res.toState s) rfl h2 (fun k hk => hpar k (by omega))
    (fun i hi => hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  obtain ⟨h1, hh, hhp, hhr, hhm⟩ := MtGen.hop_run g hgp
  obtain ⟨m, hmr, hmp, hm2, hm6, hmt, hmm⟩ := MtGen.mt_run h1 hhp ((hhr _).trans hg2) ((hhr _).trans hg6)
    (fun k hk => (hhm _).trans ((hgm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hpar (16 + k) (by omega))))
    (fun i hi => (hhm _).trans ((hgm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans
      (hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))))
  obtain ⟨d, hr, hp, hx2, hx15, hw, hm, -⟩ := RodecS.sg_run m hmp (hm2.trans rfl) (hm6.trans rfl)
    (hleb.of_getMem_eq fun a ha => (hmm a (.inr (by omega))).trans ((hhm a).trans (hgm a (.inr (by omega)))))
  have hlo : ∀ a : Word, a.toNat < RO_MS → d.getMem a = s.getMem a := fun a ha =>
    (hm a (.inl (by omega))).trans ((hmm a (.inl (by omega))).trans ((hhm a).trans (hgm a (.inl ha))))
  refine ⟨d, (((hb.trans hg).trans hh).trans hmr).trans hr, hp.trans (by decide), hx2, hx15, ⟨(hlo _ (by decide)).trans hsd.1, (hlo _ (by decide)).trans hsd.2⟩,
    ⟨(hlo _ (by decide)).trans hpr.1, (hlo _ (by decide)).trans hpr.2⟩,
    fun i hi => (hlo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi), fun i hi => ?_, fun j hj i hi => ?_,
    fun i hi => (hm _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hmt i hi), fun a h h' => (hlo a h').trans (hz a h (by omega))⟩
  · by_cases h : i < 160
    · exact hw i h
    · exact (hm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ((hmm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans
        ((hhm _).trans ((hgm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (htail i (by omega) hi))))
  · rw [bv_ofNat_add, show RO_MS + 640 * j + 8 * i = RO_MS + 8 * (80 * j + i) by omega]
    exact (hm _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ((hmm _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans
      ((hhm _).trans (hgw _ (by omega))))

/-! ### The end -/

shrincs_block t195 := symRun {} (mC 195 2) (mP 195) 60
shrincs_block t198 := symRun {} (mC 198 1) (mP 198) 60
shrincs_block t199 := symRun {} (mC 199 2) (mP 199) 60

/-- The program stands at its last `ecall`. -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (PK : PackSpec) (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 195
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ Steps signImage s k cyc t ∧ cyc ≤ 80003 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : Steps signImage s 2 2 (t195.res.toState s) := m_steps 195 2 t195 (by decide) s h trivial
    refine ⟨2, 2, _, by decide, s1, by decide, ?_, rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 197 0x00000073#32 rfl _ rfl, decode_ecall]
  | some sig =>
    obtain ⟨p, h2, hro, ps, nds, gd, he, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : Steps signImage s 1 1 (t198.res.toState s) := m_steps 198 1 t198 (by decide) s p trivial
    have q2 : ((t198.res.toState s).getReg .x2).toNat = 0xffe7f0 := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hM : RO_MS = 0xffe7f0 := rfl
    have hB : MS_TAB_END = 0xdd3000 := rfl
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := PK (t198.res.toState s) ps nds gd rfl he hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl) (by unfold StackMS MEMORY_BYTES; omega) (by omega)
    have p2' : u.pc = mP 199 := p2.trans (by change 4892#64 &&& ~~~1#64 = _; decide)
    have s3 : Steps signImage u 2 2 (t199.res.toState u) := m_steps 199 2 t199 (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 201 0x00000073#32 rfl _ rfl, decode_ecall]
    · cases h; exact hb

/-! ### The whole run -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 11 + T + 43500 + 24 + L + 80003
abbrev MAIN_CYC (T L : Nat) : Nat := 11 + T + 43500 + 153 + L + 80003

/-- The run from a state like the first one, with the loop as a hypothesis. -/
theorem body_run (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (PK : PackSpec) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → RVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] → SimRun signImage x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = mP 1) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_MS) (h15 : s.getReg .x15 = 0x1000000#64) (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_MS → s.getMem a = 0) :
    SimRun signImage s (htTreeS searchP seed 3 0 none [] >>= fun t => match t.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨t.nds, p⟩ (rOfAns a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : Steps signImage s 9 9 (t0.res.toState s) := m_steps 1 9 t0 (by decide) s hpc trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_MS := h2
  have q15 : (t0.res.toState s).getReg .x15 = BitVec.ofNat 64 (RODATA_LO + 128 * 3) := by
    have e : (t0.res.toState s).getReg .x15 = s.getReg .x15 + 0xfffffffffffffbf0#64 := rfl
    rw [e, h15]; decide
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := HT (t0.res.toState s) seed 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl rfl (by decide) (Or.inl rfl)
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide) (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ (fun p h => by cases h) (fun p h => by cases h) (fun c => by rw [List.getD_nil]; decide) (by unfold StackMS; rw [q2]; decide) rfl rfl rfl rfl rfl q15 rfl
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  generalize t0.res.toState s = v at *
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine srun (m := C + B + (1 + 43500 + 24 + L + 80003)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine sbind hT (m₂ := 1 + 43500 + 24 + L + 80003) ?_ (by omega)
  rintro u ⟨nds, mids, top⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, hlv, -, htop⟩
  dsimp only at hlv htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe7f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_MS ≤ a.toNat → u.getMem a = s.getMem a :=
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
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_MS ≤ a.toNat → u'.getMem a = s.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨nds, p⟩ := TopTreeAt.frame (s := u) ⟨hlv, hpair⟩ fun a _ => m0 a
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, w5, w10, w11, w12, w2, hq, fx, mz⟩ := mid_run u' p0 (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt i hi))
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine srun (m := 24 + (L + 80003)) (s0.trans s2) ?_ (by omega)
  refine sbind (salt0_run w p2 w5 w10 w11 w12 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 80003) ?_ (by omega)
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
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- **The sign program**, for every hash. -/
theorem sign_sim (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (P0 : Pre0Spec) (HS : HtSignSpec) (PK : PackSpec) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission69 .sign (sk, msg))) (signIdealS searchP (againU fullUP) sk msg) := by
  obtain ⟨d, hboot, hpc, h2, h15, hsd, hpr, hms, hro, htb, hmt, hz⟩ := SgTop.boot_run sk msg
  have hbody := SgTop.body_run HT PK (skSeedOf sk) (skPrfOf sk) msg d _ _ (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [])
    (fun t3 r0 x h => SgTop.loop_run P0 HS M_FTS 0 0 [] [] x (Nat.zero_add _) (by decide) h) hpc h2 h15 hsd hpr hms hro htb hmt hz
  refine (SgTop.srun (Q := fun t o c => SgTop.Done t o ∧ c.cycles ≤ 6502 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0)) hboot
    (hbody.conseq le_rfl fun t o c ⟨hd, hc⟩ _ => ⟨hd, by simp only [ExecCost.add]; omega⟩) le_rfl).halt (by decide +kernel) ?_
  rintro t o c ⟨⟨hf, h5, h10, ho⟩, hc⟩ _
  refine ⟨hf, h5, ?_, ho, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · have h1 : 6502 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 1 ≤ 2 ^ 26 * 260 + 26 * SG_TRY + SG_ONCE := by decide +kernel
    exact lt_of_le_of_lt ((Nat.succ_le_succ hc).trans h1) sg_sum

/-- `Open.sign` (`SkelSolution.lean`), from the four routines. -/
theorem sign_ok (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (P0 : Pre0Spec) (HS : HtSignSpec) (PK : PackSpec) : ProgOkP layout69 images69 .sign := by
  rintro h ⟨sk, msg⟩
  have S := sign_sim HT P0 HS PK sk msg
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
