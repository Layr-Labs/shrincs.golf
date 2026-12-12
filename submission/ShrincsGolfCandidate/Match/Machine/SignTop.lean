import ShrincsGolfCandidate.Match.Machine.VmSignBoot
import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.TopP

/-! # The whole run of sign (Design A6 pure cold-root hybrid VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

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

theorem hyb_sign_init_eq {img : Program → Image} (himg : img .sign = hybridSignImage) (sk : SecretKey) (msg : Message) :
    initialState (sub69 layout69 img) .sign (sk, msg) = VmSgBoot.hybSgInit sk msg := by
  have h : initialState (sub69 layout69 img) .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase (img .sign))) (img .sign).data).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase (img .sign))) := rfl
  rw [h, himg]; rfl

/-! ### The end (cold guest) -/

shrincs_block t195 := symRun {} (mC 157 1) (mP 157) 60
shrincs_block t198 := symRun {} (mC 160 1) (mP 160) 60
shrincs_block t199 := symRun {} (mC 161 2) (mP 161) 60

/-- The guest stands at its final `ecall` (success) or at fetch fault `0xffc` (failure). -/
def GuestDone (t : MachineState) (o : Option Sig) : Prop :=
  match o with
  | none => t.pc = 0xffc#64
  | some sig => fetch coldSignImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 80 S_BYTES = sig

/-- Cold output and exit. -/
theorem end_run (PK : PackSpecCold) (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 157
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ SafeSteps coldSignImage s k cyc t ∧ cyc ≤ 80003 ∧ GuestDone t o := by
  cases o with
  | none =>
    have s1 : SafeSteps coldSignImage s 1 1 (t195.res.toState s) := m_steps 157 1 t195 (by decide) s h trivial
    refine ⟨1, 1, _, by decide, s1, by decide, ?_⟩
    simp [GuestDone, Result.toState_pc, t195.res, E.eval]
  | some sig =>
    obtain ⟨p, h2, h3, h4, hro, ps, nds, gd, he, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : SafeSteps coldSignImage s 1 1 (t198.res.toState s) := m_steps 160 1 t198 (by decide) s p trivial
    have q2 : ((t198.res.toState s).getReg .x2).toNat = 0xffe4f0 := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hM : RO_R0 = 0xffe4f0 := rfl
    have hMS : RO_MS = 0xffe7f0 := rfl
    have hB : MS_TAB_END = 0xdd3000 := rfl
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := PK (t198.res.toState s) ps nds gd rfl h3 h4 he hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl) (by unfold StackMS MEMORY_BYTES; omega) (by omega)
    have p2' : u.pc = mP 161 := p2.trans (by simp [Result.toState_getReg, t198.res, RegFile.get, E.eval]; decide)
    have s3 : SafeSteps coldSignImage u 2 2 (t199.res.toState u) := m_steps 161 2 t199 (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, rfl, rfl, hb⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at (codeAt_cold codeAt_SG_sg_start_cold) 114 0x00000073#32 rfl _ (by simp [Result.toState_pc, t199.res, E.eval]; decide), decode_ecall]

/-! ### The whole cold body run -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 300 + T + 1730000 + 750 + L + 2400100
abbrev MAIN_CYC (T L : Nat) : Nat := 300 + T + 1730000 + 900 + L + 2400100

/-- The cold run from `SG_PC_sg_start_cold`, with the hybrid loop as a hypothesis. -/
theorem body_run (HT : HtTreeSpec3Cold SG_PC_ht_tree) (PK : PackSpecCold) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → MRVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] → HybridSimRun x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = SG_PC_sg_start_cold) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64)
    (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    HybridSimRun s (htTreeS searchP seed 3 0 none [] >>= fun t => match t.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨t.nds, p⟩ (rOfAnsM a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => GuestDone t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : SafeSteps coldSignImage s 9 9 (t0.res.toState s) := m_steps 1 9 t0 (by decide) s (hpc.trans (by decide)) trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have q3 : (t0.res.toState s).getReg .x3 = 0x1000#64 := h3
  have q4 : (t0.res.toState s).getReg .x4 = 0x1000000#64 := h4
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := HT (t0.res.toState s) seed 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl q3 rfl (by decide) (Or.inl rfl)
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide) (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ (fun p h => by cases h) (fun p h => by cases h) (fun c => by rw [List.getD_nil]; decide) (by unfold StackMS; rw [q2]; decide) rfl rfl rfl rfl rfl
      (by change s.getReg .x4 + 0xfffffffffffffbf0#64 = _; rw [h4]; decide) rfl
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  generalize t0.res.toState s = v at *
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine hsrun (m := (C + B - 100) + (30 + 1730000 + 750 + L + 2400100)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine hsbind hT (m₂ := 30 + 1730000 + 750 + L + 2400100) ?_ (by omega)
  rintro u ⟨nds, mids, top⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, hlv, -, htop⟩
  dsimp only at hlv htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by omega)).trans (m1 a)
  rw [q1] at p1
  replace p1 : u.pc = mP 10 := p1.trans (by decide)
  obtain ⟨h3', h4'⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3'
  have s0 : SafeSteps coldSignImage u 1 1 (t10.res.toState u) := m_steps 10 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 157 else mP 11 := rfl
  cases top with
  | none =>
    dsimp only at htop ⊢
    rw [htop] at p0
    obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK _ none p0
    refine hsdone (s0.trans s3) ⟨hD, ?_⟩ (by omega)
    simp only [ExecCost.add, MAIN_CYC]; omega
  | some p =>
  dsimp only at htop ⊢
  obtain ⟨x10, hpair⟩ := htop
  rw [x10] at p0
  replace p0 : (t10.res.toState u).pc = mP 11 := p0
  have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
  have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
  have x3 : (t10.res.toState u).getReg .x3 = u.getReg .x3 := rfl
  have x4 : (t10.res.toState u).getReg .x4 = u.getReg .x4 := rfl
  generalize t10.res.toState u = u' at *
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u'.getMem a = s.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨nds, p⟩ := TopTreeAt.frame (s := u) ⟨hlv, hpair⟩ fun a _ => m0 a
  have hmid := mid_run u' p0 (x3.trans ((r1 _ (by decide)).trans q3)) (x4.trans ((r1 _ (by decide)).trans q4)) (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv
    ⟨fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine hsrun (m := 1730000 + (720 + L + 2400100)) s0 ?_ (by omega)
  rw [← pure_bind () (fun _ => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨nds, p⟩ (rOfAnsM a))]
  refine hsbind hmid (m₂ := 720 + L + 2400100) ?_ (by omega)
  rintro w _ cm ⟨hcm, p2, wx1, w2, w3, w4, hq, fx, mz⟩
  refine hsbind (salt0_run w p2 wx1 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) w3 w4 hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 2400100) ?_ (by omega)
  rintro x ans c2 ⟨hc2, hH⟩
  refine ((hloop _ _ x hH).then_steps_var (M := 80003) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro y o c3 ⟨hc3, ho⟩ _
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK y o ho
  refine ⟨k', cyc', t, hk', s3, hD, ?_⟩
  simp only [ExecCost.add, MAIN_CYC] at hcm hc2 hc3 ⊢; omega

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid ShrincsGolfCandidate.S2769.Machine.VmSg

private theorem readBuffer_of_mem_eq_sg {s1 s2 : MachineState} (hm : ∀ a, s1.getMem a = s2.getMem a)
    (addr n : Nat) : readBuffer s1 addr n = readBuffer s2 addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i _; simp only [MachineState.getByte, hm]

private theorem readBuffer_sig_eq {h g : MachineState} (hm : HostMatchesSg h g) :
    readBuffer h 80 S_BYTES = readBuffer g 80 S_BYTES := by
  unfold readBuffer
  refine congrArg (BitVec.ofNat (8 * S_BYTES)) (Finset.sum_congr rfl fun i hi => ?_)
  have hlt : i < S_BYTES := Finset.mem_range.mp hi
  have hsafe : SafeWord (alignToDword (BitVec.ofNat 64 (80 + i))) := Or.inl <| by
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold S_BYTES at hlt; omega)]
    unfold S_BYTES at hlt; unfold VM_LO; omega
  simp only [MachineState.getByte, hm.memH _ hsafe]

/-- **The hybrid sign program** (Design A6 pure cold-root VM), for every hash. -/
theorem sign_sim (HT : HtTreeSpec3Cold SG_PC_ht_tree) (P0 : Pre0SpecCold) (HS : HtSignSpecCold) (PK : PackSpecCold)
    (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute hybridSignImage CYCLE_LIMIT (VmSgBoot.hybSgInit sk msg)) (signIdealS searchP (againU fullUP) sk msg) := by
  obtain ⟨h1, kboot, hkboot, stboot, hm1⟩ := VmSgBoot.boot_unpack sk msg
  obtain ⟨u, kb, cb, hkb, _, st_cb, up, u2, u3, u4, hseed, hprf, hmsg, ums, ur0, ur1, ur14, umt, uro, hzero⟩ :=
    VmSgBoot.cold_boot_run sk msg
  have utab : MsTabs u := by
    intro j hj i hi
    rw [bv_ofNat_add, show RO_MS + 640 * j + 8 * i = 0xffe7f0 + 8 * (80 * j + i) by
      change 0xffe7f0 + 640 * j + 8 * i = _; omega]
    exact ums _ (by omega)
  have umid : CodeW.Dig.M.MidTabAt u :=
    ⟨fun i hi => (ur0 i hi).trans (r0_words i hi),
     fun i hi => (ur1 i hi).trans (r1_words i hi),
     fun i hi => (ur14 i hi).trans (r14_words i hi),
     fun i hi => (umt i hi).trans (mt_words i hi)⟩
  have hbody := SgTop.body_run HT PK (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [])
    (fun t3 r0 x h => SgTop.loop_run P0 HS 26 0 M_FTS 0 [] [] x rfl (by decide) (Nat.zero_add _) h)
    up u2 u3 u4 hseed hprf hmsg uro utab umid hzero
  have hlim : 2000000 + 600300 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 100 < CYCLE_LIMIT :=
    by decide +kernel
  have hfuel : 2000000 + 600300 + SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0) + 100 ≤ CYCLE_LIMIT :=
    by decide +kernel
  generalize hST_eq : SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0) = ST at hbody hfuel
  generalize hCY_eq : SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) = CY at hbody hlim
  have hguest : HybridSimRun (VmSgBoot.natSgBootInit sk msg) (signIdealS searchP (againU fullUP) sk msg)
      (600300 + ST)
      (fun g o c => SgTop.GuestDone g o ∧ c.cycles ≤ 600300 + CY) :=
    SgTop.hsrun st_cb (hbody.conseq le_rfl (by
      rintro g o c ⟨hd, hcost⟩ _
      exact ⟨hd, by simp only [ExecCost.add]; omega⟩)) (by omega)
  have hhost := HybridSimRun.emulate hguest hm1
  have hfull := SgTop.srun
    (m' := 2000000 + 600300 + ST)
    (Q := fun h' o c => ∃ g', HostMatchesSg h' g' ∧ SgTop.GuestDone g' o ∧ c.cycles ≤ 2000000 + 600300 + CY)
    stboot (hhost.conseq le_rfl (by
      rintro h' o c ⟨g', c', hm', _, ⟨hd, hc'⟩, _, hcy, _, _⟩ _
      exact ⟨g', hm', hd, by simp only [ExecCost.add]; omega⟩)) (by omega)
  rw [← bind_pure (signIdealS searchP (againU fullUP) sk msg)]
  apply hfull CYCLE_LIMIT (by omega) pure
  intro h' o c ⟨⟨g', hm', hd, hc'⟩, _⟩ hst
  cases o with
  | none =>
    have hnat : g'.pc.toNat < SG_PC_COLD_BASE.toNat := by rw [hd]; decide
    obtain ⟨h_nat, st_nat, h_pc, _, _, _, _, _, _, _, _, _, _, _⟩ := step_enter_native_sg hm' hnat
    rw [hd] at h_pc
    have hf : fetch hybridSignImage h_nat = none := by
      unfold fetch; rw [h_pc]; exact if_neg (by decide)
    have h15 : (CYCLE_LIMIT - c.steps - 15) + 15 = CYCLE_LIMIT - c.steps := by omega
    rw [← h15, st_nat.execute (CYCLE_LIMIT - c.steps - 15)]
    apply ExecSim.map_left (fun r => r.charge 15 0)
    have h1 : (CYCLE_LIMIT - c.steps - 15 - 1) + 1 = CYCLE_LIMIT - c.steps - 15 := by omega
    rw [← h1]
    have hx : Riscv.execute hybridSignImage ((CYCLE_LIMIT - c.steps - 15 - 1) + 1) h_nat =
        pure { exit := .failure, state := h_nat, cycles := 0, compressions := 0 } := by
      simp [Riscv.execute, hf]
    rw [hx]
    apply ExecSim.pure
    refine ⟨rfl, (fun _ h => nomatch h), rfl, ?_⟩
    simp only [Execution.charge]; omega
  | some sig =>
    obtain ⟨hfe_g, h5_g, h10_g, hsig_g⟩ := hd
    obtain ⟨he, ke, hke, ste, hfe_he, _, _, _, _, _, _, h5_he, h10_he, _, _, _, hmem_he⟩ :=
      emu_ecall_pre_sg hm' hfe_g
    have hke_fuel : (CYCLE_LIMIT - c.steps - ke) + ke = CYCLE_LIMIT - c.steps := by omega
    rw [← hke_fuel, ste.execute (CYCLE_LIMIT - c.steps - ke)]
    apply ExecSim.map_left (fun r => r.charge ke 0)
    have h1_fuel : (CYCLE_LIMIT - c.steps - ke - 1) + 1 = CYCLE_LIMIT - c.steps - ke := by omega
    rw [← h1_fuel, execute_halt (CYCLE_LIMIT - c.steps - ke - 1) hfe_he (h5_he.trans h5_g)]
    apply ExecSim.pure
    have hrb : readBuffer he 80 S_BYTES = sig :=
      (readBuffer_of_mem_eq_sg hmem_he 80 S_BYTES).trans ((readBuffer_sig_eq hm').trans hsig_g)
    refine ⟨by simp [Execution.charge, h10_he, h10_g], (fun _ h => by cases h; exact hrb), rfl, ?_⟩
    simp only [Execution.charge]; omega

/-- `Open.sign` (`SkelSolution.lean`), from the four cold sign routines. -/
theorem sign_ok {img : Program → Image} (himg : img .sign = hybridSignImage)
    (HT : HtTreeSpec3Cold SG_PC_ht_tree) (P0 : Pre0SpecCold) (HS : HtSignSpecCold) (PK : PackSpecCold) :
    ProgOkP layout69 img .sign := by
  rintro h ⟨sk, msg⟩
  have S := sign_sim HT P0 HS PK sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output (sub69 layout69 img) .sign (sk, msg) h
  have hb := eval_run_compressions (sub69 layout69 img) .sign (sk, msg) h
  have hy := eval_run_cycles (sub69 layout69 img) .sign (sk, msg) h
  have hc := hashCalls_run (sub69 layout69 img) .sign (sk, msg) h
  rw [SgTop.hyb_sign_init_eq himg sk msg, show (sub69 layout69 img).image .sign = hybridSignImage from himg] at ho hb hy hc
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
