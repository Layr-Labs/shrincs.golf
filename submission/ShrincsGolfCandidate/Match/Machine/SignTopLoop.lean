import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv

/-! # Lane S0: one attempt and the whole loop, in lockstep with `signLoopU` -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Frames -/

theorem _root_.ShrincsGolfCandidate.S2769.Machine.DigestInMem.frame {s t : MachineState} {gd : GoodDigest} (h : DigestInMem s gd)
    (hm : ∀ a : Word, 0x10e0 ≤ a.toNat ∧ a.toNat < 0x1120 ∨ 0x1400 ≤ a.toNat ∧ a.toNat < 0x1578 → t.getMem a = s.getMem a) : DigestInMem t gd := by
  have e : ∀ n k : Nat, n + k < 2 ^ 32 → 0x10e0 ≤ n + k ∧ n + k < 0x1120 ∨ 0x1400 ≤ n + k ∧ n + k < 0x1578 →
      t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun n k h1 h2 => by
    rw [bv_ofNat_add]; exact hm _ (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  exact ⟨(hm _ (by decide)).trans h.pos, fun l hl => (e 0x10e0 _ (by omega) (by omega)).trans (h.leaf l hl), (hm _ (by decide)).trans h.own0, (hm _ (by decide)).trans h.uLog,
    fun r hr => (e 0x1400 _ (by omega) (by omega)).trans (h.leaves r hr),
    fun r hr => (e 0x1480 _ (by omega) (by omega)).trans (h.owners r hr), fun r => (e 0x1500 _ (by omega) (by omega)).trans (h.words r)⟩

/-! ### One attempt -/

theorem signAttemptU_eq (seed : BitVec 128) (t3 : Scheme.Top) (r : RVal) (gd : GoodDigest) : signAttemptU fullUP (againU fullUP) seed t3 r gd =
    ftsSignU fullUP seed gd >>= fun o => match o with
      | none => pure (.inl 0)
      | some (f, s0, d0) => signRestS (againU fullUP) seed t3 gd.pos 3 0 0 s0 d0 >>= fun x => match x with
        | .inl c => pure (.inl c)
        | .inr os => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)))) := by
  unfold signAttemptU
  refine bind_congr fun o => ?_
  cases o <;> rfl

/-- Ready for `pack_sig`. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 192 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_MS ∧ t.getReg .x3 = 0x1000#64 ∧ RodataAt t ∧ ∃ p nds gd, Encodable p ∧ (∀ x ∈ nds, InMerkle x) ∧
  (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) ∧ p.stream = streamOf gd.pos nds ∧ PackMem t p nds ∧ DigestInMem t gd ∧ sig = encodeSig p

def ATT_STEPS : Nat := BGS_CYC + BGS_BL + (HS_CYC + 6250000) + 1000
def ATT_CYC : Nat := 130 * BGS_BL + BGS_CYC + 130 * 6250000 + HS_CYC + 800

shrincs_block t151 := symRun {} (mC 151 1) (mP 151) 60

theorem att_run (BG : BgsSpec) (HS : HtSignSpec) (s : MachineState) (hpc : s.pc = mP 127) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr)) (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    SimRun signImage s (signAttemptU fullUP (againU fullUP) seed t3 (rAt r0 trial) gd) ATT_STEPS (fun t r c => c.cycles ≤ ATT_CYC ∧
      match r with
      | .inl l => if 3 < l then t.pc = mP 189 else Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2)
      | .inr sig => Won t sig) := by
  unfold BgsSpec at BG
  unfold HtSignSpec at HS
  unfold ATT_STEPS ATT_CYC
  generalize BGS_CYC = A at *
  generalize HS_CYC = B at *
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have hB : MS_TAB_END = 0xd96000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hu := uLog_le gd.pos
  have lt3 := (Dig.pos_lt gd.pos).2.2.2
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run s hpc h.rg (by omega) h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_spec codeAt_SG_decode_hmsg_fields u1 p1 ((r1 _ (by decide)).trans h.rg.x3) ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi)) hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  have s3 : Steps signImage u2 1 1 (t150.res.toState u2) := m_steps 150 1 t150 (by decide) u2 (p2.trans (by decide)) trivial
  have p3 : (t150.res.toState u2).pc = SG_PC_bgs_sign := rfl
  have q3 : (t150.res.toState u2).getReg .x1 = mP 151 := rfl
  have r3 : RegsPreserved [.x1] u2 (t150.res.toState u2) := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, (t150.res.toState u2).getMem a = u2.getMem a := fun a => rfl
  generalize t150.res.toState u2 = u3 at *
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej b3 b2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := dg2.frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe8f0 := by rw [e3.rg.x2]; rfl
  rw [signAttemptU_eq]
  refine srun (m := A + BGS_BL + (B + 6250000) + 100) ((s1.trans s2).trans s3) ?_ (by omega)
  refine sbind (SimRun.inv (BG u3 seed gd p3 e3.fx.ro e3.fx.tb d3 e3.fx.sd (e3.fx.dp 0 (by decide)) (by unfold StackMS MEMORY_BYTES; omega) (by omega) e3.rg.x3 e3.rg.x4)
    (ftsSignU_in fullUP_fit seed gd)) (m₂ := B + 6250000 + 100) ?_ (by omega)
  rintro u4 of c4 ⟨⟨⟨p4, r4, m4⟩, hc4, hof⟩, fine⟩
  simp only [MemEqOutside, bgsMem, stk, sp3, hB, hA, slotA, mnodeA, ADDR_UB, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m4
  rw [q3] at p4
  replace p4 : u4.pc = mP 151 := p4.trans (by decide)
  have s5 : Steps signImage u4 1 1 (t151.res.toState u4) := m_steps 151 1 t151 (by decide) u4 p4 trivial
  have p5 : (t151.res.toState u4).pc = if u4.getReg .x16 == 0#64 then mP 181 else mP 152 := rfl
  cases of with
  | none =>
    dsimp only at hof ⊢
    rw [hof] at p5
    have e4' : Env (t151.res.toState u4) seed msg t3 r0 trial rej b3 b2 :=
      e3.frame ((r4.trans (SymState.regsPreserved rfl u4 _ : RegsPreserved [] u4 (t151.res.toState u4)) (fun _ h => h) (by decide)).mono (by decide))
        fun a ha => by unfold Prot at ha; exact m4 a (by omega)
    obtain ⟨t, k, hk, s6, hC⟩ := inc_run (t151.res.toState u4) p5 e4' ht hj
    refine sdone (s5.trans s6) ⟨?_, hC⟩ (by omega)
    obtain ⟨h1, h2⟩ := hc4
    unfold ORACLE_QUERY_RISCV_CYCLES at h1
    simp only [ExecCost.add]; omega
  | some p =>
  rcases p with ⟨f, s0, d0⟩
  dsimp only at hof ⊢
  obtain ⟨x16, nL, nR, fm, hl0⟩ := hof
  obtain ⟨fine, hmer, hlf⟩ := fine f s0 d0 rfl
  rw [x16] at p5
  replace p5 : (t151.res.toState u4).pc = mP 152 := p5
  have s5' : Steps signImage u4 2 2 (t152.res.toState (t151.res.toState u4)) := s5.trans (m_steps 152 1 t152 (by decide) _ p5 trivial)
  clear s5
  have q5 : (t152.res.toState (t151.res.toState u4)).getReg .x1 = mP 153 := rfl
  have r5 : RegsPreserved [.x1] u4 (t152.res.toState (t151.res.toState u4)) :=
    (SymState.regsPreserved rfl u4 _ : RegsPreserved [.x1] u4 (t151.res.toState u4)).trans (SymState.regsPreserved rfl _ _ : RegsPreserved [.x1] _ (t152.res.toState (t151.res.toState u4))) (fun _ h => h) (fun _ h => h)
  have m5 : ∀ a, (t152.res.toState (t151.res.toState u4)).getMem a = u4.getMem a := fun a => rfl
  have hl05 : L0PrepOut (t152.res.toState (t151.res.toState u4)) gd.pos s0 d0 :=
    ⟨hl0.ctr, hl0.wd, hl0.ok, hl0.lf, hl0.mer, hl0.nd, ⟨hl0.co.pos, hl0.co.len, hl0.co.lt, hl0.co.mem, hl0.co.last⟩, hl0.rem⟩
  replace p5 : (t152.res.toState (t151.res.toState u4)).pc = SG_PC_ht_sign := rfl
  generalize t152.res.toState (t151.res.toState u4) = u5 at *
  have R5 : RegsPreserved callerClob u3 u5 := r4.trans r5 (fun _ h => h) (by decide)
  have e5 : Env u5 seed msg t3 r0 trial rej b3 b2 := e3.frame (R5.mono (by decide)) fun a ha => by
    unfold Prot at ha; rw [m5, m4 a (by omega)]
  have d5 : DigestInMem u5 gd := d3.frame fun a ha => by rw [m5, m4 a (by omega)]
  have M5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u5.getMem a = u1.getMem a := fun a ha => by rw [m5, m4 a (by omega), M3 a ha]
  have sp5 : (u5.getReg .x2).toNat = 0xffe8f0 := by rw [e5.rg.x2]; rfl
  refine srun (m := B + 6250000 + 50) s5' ?_ (by omega)
  refine sbind (SimRun.inv (HS u5 seed t3 gd s0 d0 p5 e5.fx.ro e5.fx.tb d5 e5.fx.sd e5.fx.lv e5.fx.dp (by unfold StackMS MEMORY_BYTES; omega) (by omega) e5.rg.x3 e5.rg.x4
      hl05.lf hl05.mer hl05.nd hl05.co hl05.rem hl05.ctr hl05.wd hl05.ok)
    (rest_in again_fit seed t3 e5.fx.lv.leaves.lt e5.fx.lv.pair.fit gd.pos 3 0 0 s0 d0 rfl (by decide) ⟨hmer, hlf⟩)) (m₂ := 50) ?_ (by omega)
  rintro u6 r c6 ⟨⟨⟨p6, r6, m6⟩, hc6, hr⟩, fineL⟩
  simp only [MemEqOutside, stk, sp5, hB, hA, slotA, mnodeA, ADDR_UB, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m6
  rw [q5] at p6
  have e6 : Env u6 seed msg t3 r0 trial rej b3 b2 := e5.frame (r6.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m6 a (by omega)]
  have R6 := R3.trans (R5.trans r6 (c := callerClob) (fun _ h => h) (fun _ h => h)) (c := callerClob) (fun _ h => h) (fun _ h => h)
  have cyc : ∀ k ≤ 42, ((ExecCost.mk (k1 + k2 + 1) (k1 + y2 + 1) 0 0).add (c4.add ((ExecCost.mk 2 2 0 0).add (c6.add ⟨k, k, 0, 0⟩)))).cycles ≤ 130 * BGS_BL + A + 130 * 6250000 + B + 800 := fun k hk => by
    obtain ⟨h1, h2⟩ := hc4; obtain ⟨h3, h4⟩ := hc6
    unfold ORACLE_QUERY_RISCV_CYCLES at h1 h3
    simp only [ExecCost.add]; omega
  cases r with
  | inl l =>
    obtain ⟨hl, h10⟩ := hr
    obtain ⟨t, k, hk, s7, hC⟩ := fail_run u6 (p6.trans (by decide)) e6 ht hj gd hl h10 ((R6 _ (by decide)).trans v24) ((R6 _ (by decide)).trans v25)
    exact sdone s7 ⟨cyc k hk, by dsimp only; rw [if_neg (by omega)]; exact hC⟩ (by omega)
  | inr os =>
    obtain ⟨h10, h4, hL⟩ := hr
    have s7 : Steps signImage u6 1 1 (t153.res.toState u6) := m_steps 153 1 t153 (by decide) u6 (p6.trans (by decide)) trivial
    have p7 : (t153.res.toState u6).pc = mP 192 := by
      change (if (u6.getReg .x10).slt 0#64 then mP 192 else mP 154) = _
      rw [h10]; rfl
    have os' : ∀ l < 4, os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩) = os.getD l ⟨0, 0, [], [], (0, 0)⟩ := fun l hl => by
      rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
    have fl : ∀ l < 4, Fine t3 gd.pos l (os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) := fun l hl => by
      rw [os' l hl]
      have := fineL os rfl l hl
      rwa [Nat.zero_add] at this
    have hL7 : ∀ l < 4, LayerInMem (t153.res.toState u6) gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩) := fun l hl =>
      ⟨(hL l hl).ctr, (hL l hl).nonce, (hL l hl).rem, (hL l hl).chains, (hL l hl).path⟩
    have m7 : ∀ a, (t153.res.toState u6).getMem a = u6.getMem a := fun a => rfl
    have x7 : (t153.res.toState u6).getReg .x2 = u6.getReg .x2 := rfl
    have x7_3 : (t153.res.toState u6).getReg .x3 = u6.getReg .x3 := rfl
    generalize t153.res.toState u6 = u7 at *
    have e7 := e6.fx.frame fun a _ => m7 a
    have k6 : ∀ a : Word, a.toNat < 0x25e0 ∧ 0x2000 ≤ a.toNat ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 ∨ 0x1a40 ≤ a.toNat ∧ a.toNat < 0x1a48 ∨
        0x30a0 ≤ a.toNat ∧ a.toNat < 0x30a0 + 32 * gd.pos.uLog → u7.getMem a = u4.getMem a := fun a ha => by rw [m7, m6 a (by omega), m5]
    have k5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u7.getMem a = u1.getMem a := fun a ha => by
      rw [m7, m6 a (by omega), M5 a ha]
    refine sdone s7 ⟨cyc 1 (by decide), p7, x7.trans e6.rg.x2, x7_3.trans e6.rg.x3, e7.ro, _, _, gd, sig_encodable _ fine fl, sent_in fine fl, fun j => congrFun (Corr.out_hi ..) j, Corr.out_stream .., ?_,
      d5.frame fun a ha => by rw [m7, m6 a (by omega)], rfl⟩ (by decide)
    refine sig_inMem fine fl ?_ ?_ ?_ ⟨node_keep (by decide) fm.guard fun a ha => ?_, fun i hi => node_keep (by unfold slotA; omega) (fm.edges i hi) fun a ha => ?_,
      fun k hk => node_keep (by unfold mnodeA; omega) (fm.path k hk) fun a ha => ?_, ?_⟩ fun l hl => ?_
    · rw [k5 _ (by decide), w0]; rfl
    · rw [k5 _ (by decide), w1]; rfl
    · have e : authTopStrip ((os.getD 3 (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)).path.getLastD 0) = authTopStrip (topSib t3 gd.pos.lf3.val) := by rw [(fl 3 (by decide)).top rfl]; rfl
      rw [e]; exact ⟨(k5 _ (by decide)).trans wc.1, (k5 _ (by decide)).trans wc.2⟩
    · exact k6 a (by unfold slotA at ha; omega)
    · exact k6 a (by unfold slotA at ha; omega)
    · exact k6 a (by unfold mnodeA at ha; omega)
    · exact (k6 _ (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))).trans fm.nonce
    · rw [os' l hl]; exact hL7 l hl

/-! ### The loop -/

abbrev ATT_S : Nat := 818787680
abbrev ATT_C : Nat := 1837887480
theorem att_num : ATT_STEPS = ATT_S ∧ ATT_CYC = ATT_C := by decide +kernel

abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * ATT_S
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 260 + (26 - rej) * ATT_C

/-- Where the loop stands with `fuel` digests left. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : RVal) (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if fuel = 0 then s.pc = mP 189 else s.pc = mP 90 ∧ Env s seed msg t3 r0 trial rej b3 b2 ∧ BufAt s msg

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 189
  | some sig => Won t sig

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts. -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} (BG : BgsSpec) (HS : HtSignSpec) : ∀ fuel trial rej b3 b2 s, trial + fuel = 2 ^ 26 → rej ≤ 25 →
    Head s seed msg t3 r0 fuel trial rej b3 b2 →
    SimRun signImage s (signLoopU fullUP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rej b3 b2 s _ _ hs
    exact sdone (Steps.refl s) ⟨Nat.zero_le _, hs⟩ (Nat.zero_le _)
  | succ fuel ih =>
    intro trial rej b3 b2 s hf hj hs
    obtain ⟨hpc, h, hb⟩ : s.pc = mP 90 ∧ _ := hs
    have ht : trial < 2 ^ 26 := by omega
    have skip : ∀ t c, t.pc = mP 187 → Env t seed msg t3 r0 trial rej b3 b2 → BufAt t msg → c.cycles ≤ 239 →
        SimRun signImage t (signLoopU fullUP (againU fullUP) seed msg t3 r0 fuel (trial + 1) rej b3 b2) (2 + LOOP_STEPS fuel rej) (fun u o c' => LoopPost (LOOP_CYC (fuel + 1) rej) u o (ExecCost.add c c')) := by
      intro t c p e b hc
      obtain ⟨u, s1, p1, v1, r1, m1⟩ := next_run t p ht e.rg.x18 e.rg.x19
      refine srun s1 ((ih (trial + 1) rej b3 b2 u (by omega) hj ?_).conseq le_rfl ?_) le_rfl
      · unfold Head
        by_cases h0 : fuel = 0
        · rw [if_pos h0]; rwa [if_neg (by omega)] at p1
        · rw [if_neg h0]; rw [if_pos (by omega)] at p1
          have q : ∀ r, r ≠ Reg.x18 → u.getReg r = t.getReg r := fun r hr => r1 r (by simpa using hr)
          exact ⟨p1, ⟨e.fx.frame fun a _ => m1 a, e.m3.frame (by decide) fun a _ _ => m1 a, e.m2.frame (by decide) fun a _ _ => m1 a,
            ⟨(q _ (by decide)).trans e.rg.x2, (q _ (by decide)).trans e.rg.x3, (q _ (by decide)).trans e.rg.x4, (q _ (by decide)).trans e.rg.x8, (q _ (by decide)).trans e.rg.x9, v1, (q _ (by decide)).trans e.rg.x19, (q _ (by decide)).trans e.rg.x20,
              (q _ (by decide)).trans e.rg.x21, (q _ (by decide)).trans e.rg.x22, (q _ (by decide)).trans e.rg.x23⟩⟩, b.frame fun a _ => m1 a⟩
      · rintro v o c' ⟨h1, h2⟩ _
        refine ⟨?_, h2⟩
        simp only [ExecCost.add, LOOP_CYC] at h1 ⊢; omega
    unfold signLoopU
    refine sbind (m₂ := 2 + LOOP_STEPS fuel rej) (try_run s hpc h hb ht) ?_ (by simp only [LOOP_STEPS]; omega)
    rintro t ans c ⟨hV, e, b, hc⟩
    unfold Verdict at hV
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => rw [hd] at hV; exact skip t c hV e b hc
    | some gd =>
      rw [hd] at hV
      dsimp only at hV ⊢
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hV ⊢; exact skip t c hV e b hc
      rw [if_neg hm] at hV ⊢
      obtain ⟨p, ho, ⟨cr, hD⟩, h12, h13⟩ := hV
      refine sbind (m₂ := LOOP_STEPS fuel (rej + 1)) (att_num.1 ▸ att_num.2 ▸ att_run BG HS t p e ht hj ans gd cr ho hD h12 h13) ?_ (by simp only [LOOP_STEPS, ATT_S]; omega)
      rintro u r c2 ⟨hc2, hr⟩
      cases r with
      | inr sig => exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
      | inl l =>
        dsimp only at hr ⊢
        by_cases hl : 3 < l
        · rw [if_pos hl] at hr ⊢
          exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
        rw [if_neg hl] at hr ⊢
        unfold Cont at hr
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
        rw [if_neg hR]
        refine (ih (trial + 1) (rej + 1) _ _ u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rwa [if_neg (by omega)] at hr
        · rintro v o c' ⟨h1, h2⟩ _
          refine ⟨?_, h2⟩
          simp only [ExecCost.add, LOOP_CYC, ATT_C] at h1 hc2 ⊢; omega

end ShrincsGolfCandidate.S2769.Machine.SgTop
