-- Connect the four-word row exit to the f1499fd2 signer and return to the main entry.
import ShrincsGolfCandidate.Match.Machine.SearchBoot
import ShrincsGolfCandidate.Match.Machine.DataBoot
import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.Machine.FaultExit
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


open BootTrace

theorem sgData_len : sgData.length = 693 := by decide +kernel
private theorem sg_inputs : ∀ i < 21, bytesToWordLE ((sgData.drop (8*(1+i))).take 8) = pars.getD i 0 := by
  decide +kernel

private theorem init_header : Header (RodInit.dataSt 0xfffd40 sgData) := by
  intro i hi
  have h := RodInit.load_word sgData (1+i) 0xfffd40 initialMachine (by rw [sgData_len]; decide) (by rw [sgData_len]; omega)
  rw [show 0xfffd40 + 8*(1+i) = 0xfffd48 + 8*i by omega] at h
  exact h.trans (sg_inputs i hi)

private theorem init_stream : BootAt (RodInit.dataSt 0xfffd40 sgData) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffd40) sgData (by decide)
    (by rw [sgData_len]; decide) (176+i) (by rw [sgData_len]; omega)
  rw [bv_ofNat_add, show 0xfffd40 + (176+i) = 0xfffdf0 + i by omega] at h
  have e : sgData[176+i]? = bootData[i]? := by
    unfold sgData
    rw [List.getElem?_append_right (by change 176 ≤ _; omega), show sgPrefix.length = 176 by decide, Nat.add_sub_cancel_left]
  rw [h, List.getD_eq_getElem?_getD, ← e, List.getElem?_eq_getElem (by rw [sgData_len]; omega), Option.getD_some]

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt 0xfffd40 sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
      (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 (BitVec.ofNat 64 0xfffd40) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 0xfffd40 ∧ SkSeedInMem s (skSeedOf sk) ∧
    SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧ Header s ∧ BootAt s ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  rw [sign_fold]
  set d := RodInit.dataSt 0xfffd40 sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 0xfffd40)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 (BitVec.ofNat 64 0xfffd40)).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    fun i hi => (hi_eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (init_header i hi),
    init_stream.of_getMem_eq fun a h => hi_eq a (by omega),
    fun a h h' => (hi_eq a h).trans (RodInit.data_zero 0xfffd40 693 _ _ sgData_len (by decide)
      (by unfold RO_R0 at h'; omega))⟩

def bootEntry : List (BitVec 32) := [
  0x00810113#32, 0x00ffe1b7#32, 0x7f018193#32, 0x1700006f#32
]
def bootExit : List (BitVec 32) := [
  0x4f018113#32, 0x010007b7#32, 0xfddfb06f#32
]

private theorem at0 : CodeAt signImage 0x112c#64 bootEntry :=
  CodeAt.sub codeAt_SG_sg_start 75 4 (by decide)

private theorem at3 : Installed signImage tableParts :=
  ⟨CodeAt.sub codeAt_SG_sg_start 170 14 (by decide),
    CodeAt.sub codeAt_SG_ht_tree 43 15 (by decide),
    CodeAt.sub codeAt_SG_sg_ro_pad 0 24 (by decide),
    CodeAt.sub codeAt_SG_ht_sign 62 13 (by decide),
    CodeAt.sub codeAt_SG_hs_pre0 0 31 (by decide),
    CodeAt.sub codeAt_SG_u_stop 0 7 (by decide),
    CodeAt.sub codeAt_SG_sm 226 6 (by decide),
    CodeAt.sub codeAt_SG_boot 0 4 (by decide), trivial⟩

private theorem at117 : CodeAt signImage 0x4f28#64 MtExpand.fullBootWords :=
  CodeAt.sub codeAt_SG_boot 4 62 (by decide)

private theorem at179 : CodeAt signImage 0x5020#64 bootExit :=
  CodeAt.sub codeAt_SG_boot 66 3 (by decide)

shrincs_block tboot := symRun {} (mC 0 1) (mP 0) 60
shrincs_block entryBlock := symRun {} bootEntry 0x112c#64 60
shrincs_block exitBlock := symRun {} bootExit 0x5020#64 60

theorem boot_run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd40#64)
    (hh : Header s) (hb : BootAt s) :
    ∃ u n c, Steps signImage s n c u ∧ n ≤ 18000 ∧ c ≤ 18000 ∧ u.pc = 0x1004#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ u.getReg .x15 = 0x1000000#64 ∧
      RodataAt u ∧ MsTabs u ∧ CodeW.Dig.M.MidTabAt u ∧
      ∀ a : Word, a.toNat < RO_R0 → u.getMem a = s.getMem a := by
  have st : Steps signImage s 1 1 (tboot.res.toState s) := m_steps 0 1 tboot (by decide) s hpc trivial
  have ent : Steps signImage (tboot.res.toState s) 4 4 _ := symRun_sound entryBlock at0 _ rfl trivial
  set v := entryBlock.res.toState (tboot.res.toState s)
  have v2 : v.getReg .x2 = 0xfffd48#64 := by
    change s.getReg .x2 + 8#64 = _
    rw [hsp]; decide
  obtain ⟨w, n, c, sw, nc, cc, wp, w2, wm, wt⟩ := search_tables at3 v rfl v2 rfl hh
  obtain ⟨x, sx, xp, x3, _, ht, xm, _⟩ := MtExpand.run_boot at117 w wp w2
    (hb.of_getMem_eq fun a h => wm a (.inr (by omega)))
  have ext : Steps signImage x 3 3 _ := symRun_sound exitBlock at179 x (xp.trans (by decide)) trivial
  set u := exitBlock.res.toState x
  have tm : ∀ a, u.getMem a = x.getMem a := fun _ => rfl
  have u2 : u.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change x.getReg .x3 + 0x4f0#64 = _
    rw [x3]; decide
  refine ⟨_, _, _, ((((st.trans ent).trans sw).trans sx).trans ext), by omega, by omega, rfl, u2, rfl,
    ht.2.2.2.2, ?_, ⟨fun i hi => (ht.1 i hi).trans (r0_words i hi),
     fun i hi => (ht.2.1 i hi).trans (r1_words i hi),
     fun i hi => (ht.2.2.1 i hi).trans (r14_words i hi),
     fun i hi => (ht.2.2.2.1 i hi).trans (mt_words i hi)⟩,
    fun a h => (tm _).trans ((xm _ (.inl h)).trans (wm _ (.inl (by unfold RO_R0 at h; omega))))⟩
  intro k hk i hi
  have upper := (ms_room.1 k hk).1
  rw [tm, bv_ofNat_add, show RO_MS + 8 * msOffset k + 8 * i = 0xffe7f0 + 8 * (msOffset k + i) by unfold RO_MS; omega,
    xm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
  exact wt (msOffset k + i) (by omega)

/-! ### The end -/

shrincs_block t199 := symRun {} (mC 193 2) (mP 193) 60

/-- The program stands at its last `ecall` with the signature in place, or, without a signature, at word 193, which is no instruction. -/
def Done (t : MachineState) : Option Sig → Prop
  | none => fetch signImage t = none
  | some sig => fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 192
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 2 ∧ Steps signImage s k cyc t ∧ cyc ≤ 2 ∧ Done t o := by
  cases o with
  | none =>
    refine ⟨0, 0, s, by decide, Steps.refl s, by decide, ?_⟩
    show fetch signImage s = none
    rw [CodeAt.fetch_at codeAt_SG_sg_start 192 0x00000000#32 rfl s h, decode_zero]
  | some sig =>
    have s3 : Steps signImage s 2 2 (t199.res.toState s) := m_steps 193 2 t199 (by decide) s h.1 trivial
    refine ⟨2, 2, _, by decide, s3, by decide, ?_, rfl, rfl, h.2⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 195 0x00000073#32 rfl _ rfl, decode_ecall]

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
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 192 else mP 11 := rfl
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
  obtain ⟨hpc, h2, hsd, hpr, hms, hh, hb, hz⟩ := SgTop.sign_init sk msg
  obtain ⟨u, n, bootC, hboot, hn, hc, up, u2, u15, hro, htb, hmt, umem⟩ := SgTop.boot_run _ hpc h2 hh hb
  have hbody := SgTop.body_run HT img (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 {})
    (fun t3 r0 x h => SgTop.loop_run img HS M_FTS 0 0 {} x (Nat.zero_add _) (by decide) h)
    up u2 u15
    ⟨(umem _ (by decide)).trans hsd.1, (umem _ (by decide)).trans hsd.2⟩
    ⟨(umem _ (by decide)).trans hpr.1, (umem _ (by decide)).trans hpr.2⟩
    (fun i hi => (umem _ (by unfold RO_R0; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi))
    hro htb hmt (fun a h1 h2 => (umem a h2).trans (hz a h1 h2))
  have hfull := SgTop.srun
    (m' := 18000 + SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0))
    (Q := fun t o c => SgTop.Done t o ∧ c.cycles ≤ bootC +
      SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0))
    hboot (hbody.conseq le_rfl (by
      rintro t o c ⟨hd, hcost⟩ _
      exact ⟨hd, by simp only [ExecCost.add]; exact Nat.add_le_add le_rfl hcost⟩)) (Nat.add_le_add hn le_rfl)
  refine hfull.haltOrFault (by decide +kernel) ?_
  rintro t o c ⟨hd, hc'⟩ _
  have h1 := signer_price
  have h2' := sg_room.2.1
  cases o with
  | none =>
    refine Or.inr ⟨hd, rfl, (fun sig h => by cases h), rfl, ?_⟩
    change c.cycles < CYCLE_LIMIT
    omega
  | some sig =>
    obtain ⟨hf, h5, h10, ho⟩ := hd
    refine Or.inl ⟨hf, h5, ?_, (fun sig' h => by cases h; exact ho), rfl, ?_⟩
    · rw [h10]; rfl
    · change c.cycles + 1 < CYCLE_LIMIT
      omega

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
