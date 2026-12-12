import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.BudCode

/-! # Lane S0: one cold attempt and the whole hybrid loop (`CODE_sg_start_cold` + native `CODE_sg_salt_loop`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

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

/-! ### One attempt (cold VM) -/

/-- `againU fullUP` is `fullUP` with the accepted pair hashed once more, as `againS0`. -/
theorem offer_again (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : ftsOfferU (againU fullUP) seed gd sib =
    ftsOfferU fullUP seed gd sib >>= fun o => match o with
      | none => pure none
      | some (f, d0) => againS0 gd.pos f.top >>= fun _ => pure (some (f, d0)) := by
  unfold ftsOfferU
  simp only [bind_assoc]
  refine bind_congr fun x => ?_
  rcases x with ⟨tops, g, eds⟩
  simp only [againU, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨q, a⟩
  · simp
  · simp [againS0, upCtx, nodesOf]

theorem signAttemptS_eq (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : GoodDigest) : signAttemptS searchP (againU fullUP) seed t3 r gd =
    (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f)) >>= fun x => match x.2 with
      | none => pure (.inl 0)
      | some (f, d0) => signLayers60S (againU fullUP) seed t3 gd.pos x.1 d0 f.top >>= fun y => match y with
        | .inl c => pure (.inl c)
        | .inr os => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)))) := by
  unfold signAttemptS
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun s0 => ?_
  rw [offer_again, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨f, d0⟩
  · simp
  · simp only [pure_bind]; rw [signLayers60S, bind_assoc]; rfl

theorem lv_and {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α} (h : Leaves P oa) (h' : Leaves Q oa) : Leaves (fun a => P a ∧ Q a) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨h, h'⟩
  | query_bind q k ih => exact fun v => ih v (h v) (h' v)

theorem digs0_lt {t : Nat} {u : BitVec 256} (c : Nat) : ((decodeHWotsTarget 0 t u).getD []).getD c 0 < htW 0 := by
  have hw : htW 0 = 54 := rfl
  cases h : decodeHWotsTarget 0 t u with
  | none => rw [hw]; simp
  | some ds =>
    have hd := target_ok (by decide) h
    rw [Option.getD_some]
    by_cases hc : c < ds.length
    · have := hd.2.1 _ (List.getElem_mem hc)
      rw [← List.getElem_eq_getD (h := hc)]; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rw [hw]; decide

theorem pre0_in (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) :
    Leaves (fun x : Pre × Option (FtsOut × List Nat) => ∀ f d, x.2 = some (f, d) → FtsFine gd.pos.uLog f ∧ ∀ c, d.getD c 0 < htW 0)
      (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f)) := by
  refine lv_bind (lv_true _) fun s0 _ => lv_bind (lv_and (Q := fun o => ∀ f d, o = some (f, d) → ∀ c, d.getD c 0 < htW 0) (ftsOffer_in seed gd s0.nd) ?_) fun o ho => lv_pure fun f d hf => ⟨ho.1 f d hf, ho.2 f d hf⟩
  unfold ftsOfferU
  refine lv_bind (lv_true _) fun _ _ => lv_bind (lv_true _) fun t _ => lv_pure fun f d hf => ?_
  obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.1 hf
  cases e
  exact digs0_lt

theorem coef_eq {s t : MachineState} {a : Word} {cs : List Nat} (hm : ∀ a, t.getMem a = s.getMem a) (h : ShrincsGolfCandidate.S2769.Machine.CoefAt s a cs) :
    ShrincsGolfCandidate.S2769.Machine.CoefAt t a cs :=
  ⟨h.pos, h.len, h.lt, fun i hi => by have := h.mem i hi; unfold NodeAt at this ⊢; simp only [hm]; exact this, (hm _).trans h.last⟩

theorem dim_of {s : MachineState} {gd : GoodDigest} (h : DigMem s gd) : DigestInMem s gd := ⟨h.pos, h.leaf, h.own0, h.uLog, h.leaves, h.owners, h.words⟩

/-- Ready for cold `pack_sig`. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 160 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ RodataAt t ∧ ∃ p nds gd, Encodable p ∧ (∀ x ∈ nds, InMerkle x) ∧
  (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) ∧ p.stream = streamOf gd.pos nds ∧ PackMem t p nds ∧ DigestInMem t gd ∧ sig = encodeSig p

def ATT_STEPS : Nat := (PRE_CYC + 274000000 + msCyc 4 + PC * mTop 4) + (PRE_BL + BG_BL) + (HS_CYC + HS_BL) + 18000
def ATT_CYC : Nat := 130 * (PRE_BL + BG_BL) + (PRE_CYC + 274000000 + msCyc 4 + PC * mTop 4) + 130 * HS_BL + HS_CYC + 18000

shrincs_block t157 := symRun {} (mC 119 1) (mP 119) 60

theorem att_run (P0 : Pre0SpecCold) (HS : HtSignSpecCold) (s : MachineState) (hpc : s.pc = mP 100) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr)) (h11 : s.getReg .x11 = BitVec.ofNat 64 gd.pos.lf3.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf2.val)
    (h1008 : s.getMem 0x1008#64 = saltLo r0 trial) (h1010 : s.getMem 0x1010#64 = saltHi r0 trial) :
    HybridSimRun s (signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial) gd) ATT_STEPS (fun t r c => c.cycles ≤ ATT_CYC ∧
      match r with
      | .inl l => if 3 < l then t.pc = mP 157 else Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2)
      | .inr sig => Won t sig) := by
  unfold Pre0SpecCold at P0
  unfold HtSignSpecCold at HS
  unfold ATT_STEPS ATT_CYC
  generalize msCyc 4 = X1 at *
  generalize mTop 4 = X2 at *
  generalize PC = X3 at *
  generalize X3 * X2 = X4 at *
  generalize PRE_CYC = X5 at *
  generalize PRE_BL = X6 at *
  generalize BG_BL = X7 at *
  generalize HS_CYC = B at *
  generalize HS_BL = B2 at *
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hU : ADDR_UB = 0x4900 := rfl
  have hu := uLog_le gd.pos
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run s hpc h.rg h1008 h1010 h.fx.top lt3 h11 h12
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ :=
    decodeHmsgFields_spec_safe (codeAt_cold codeAt_SG_decode_hmsg_fields) u1 p1 ((r1 _ (by decide)).trans h.rg.x3) ((r1 _ (by decide)).trans h.rg.x4)
      ans gd cr
      (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
      ⟨fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.r0 i hi),
       fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.r1 i hi),
       fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.r14 i hi),
       fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.mid i hi)⟩ hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  have s3 : SafeSteps coldSignImage u2 1 1 (t156.res.toState u2) := m_steps 118 1 t156 (by decide) u2 (p2.trans (by decide)) trivial
  have p3 : (t156.res.toState u2).pc = SG_PC_hs_pre0 := rfl
  have q3 : (t156.res.toState u2).getReg .x1 = mP 119 := rfl
  have r3 : RegsPreserved [.x1] u2 (t156.res.toState u2) := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, (t156.res.toState u2).getMem a = u2.getMem a := fun a => rfl
  generalize t156.res.toState u2 = u3 at *
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej b3 b2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  rw [signAttemptS_eq]
  refine hsrun (m := X5 + 274000000 + X1 + X4 + (X6 + X7) + (B + B2) + 2000) ((s1.trans s2).trans s3) ?_ (by omega)
  refine hsbind (HybridSimRun.inv (P0 u3 seed t3 gd p3 e3.rg.x3 e3.rg.x4 e3.fx.ro e3.fx.tb d3 e3.fx.sd e3.fx.dp (by unfold StackMS MEMORY_BYTES; omega) (by omega)) (pre0_in seed t3 gd))
    (m₂ := B + B2 + 2000) ?_ (by omega)
  rintro u4 ⟨s0, of⟩ c4 ⟨⟨⟨p4, r4, m4⟩, hc4, hlf, hin, hN, hC, hof⟩, fine⟩
  simp only [MemEqOutside, stk, sp3, hB, hA, hU, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m4
  rw [q3] at p4
  replace p4 : u4.pc = mP 119 := p4.trans (by decide)
  have s5 : SafeSteps coldSignImage u4 1 1 (t157.res.toState u4) := m_steps 119 1 t157 (by decide) u4 p4 trivial
  have p5 : (t157.res.toState u4).pc = if u4.getReg .x16 == 0#64 then mP 149 else mP 120 := rfl
  have e4 : Env u4 seed msg t3 r0 trial rej b3 b2 := e3.frame (r4.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m4 a (by omega)]
  cases of with
  | none =>
    dsimp only at hof ⊢
    rw [hof] at p5
    have r5 : RegsPreserved [.x1] u4 (t157.res.toState u4) := SymState.regsPreserved rfl u4 _
    have e5 : Env (t157.res.toState u4) seed msg t3 r0 trial rej b3 b2 := e4.frame (r5.mono (by decide)) fun a _ => rfl
    obtain ⟨t, k, hk, s6, hC6⟩ := inc_run _ p5 e5 ht hj
    refine hsdone (s5.trans s6) ⟨?_, ?_⟩ (by omega)
    · obtain ⟨h1, h2⟩ := hc4
      unfold ORACLE_QUERY_RISCV_CYCLES at h1
      simp only [ExecCost.add]; omega
    · dsimp only
      rw [if_neg (by omega)]
      have n3 : nb3 0 gd b3 = b3 := if_neg (by decide)
      have n2 : nb2 0 gd b2 = b2 := if_neg (by decide)
      rw [n3, n2]; exact hC6
  | some fd =>
  obtain ⟨f, d0⟩ := fd
  dsimp only at hof ⊢
  obtain ⟨x16, nL, nR, fm, wd, iL, iR⟩ := hof
  replace fine := fine f d0 rfl
  rw [x16] at p5
  replace p5 : (t157.res.toState u4).pc = mP 120 := p5
  have s5' : SafeSteps coldSignImage u4 2 2 (t158.res.toState (t157.res.toState u4)) := s5.trans (m_steps 120 1 t158 (by decide) _ p5 trivial)
  clear s5
  have q5 : (t158.res.toState (t157.res.toState u4)).getReg .x1 = mP 121 := rfl
  have r5 : RegsPreserved [.x1] u4 (t158.res.toState (t157.res.toState u4)) :=
    (SymState.regsPreserved rfl u4 _ : RegsPreserved [.x1] u4 (t157.res.toState u4)).trans (SymState.regsPreserved rfl _ _ : RegsPreserved [.x1] _ (t158.res.toState (t157.res.toState u4))) (fun _ h => h) (fun _ h => h)
  have m5 : ∀ a, (t158.res.toState (t157.res.toState u4)).getMem a = u4.getMem a := fun a => rfl
  have nL5 : NodeRegs (t158.res.toState (t157.res.toState u4)) .x10 .x11 .x12 f.top.1 := nL
  have nR5 : NodeRegs (t158.res.toState (t157.res.toState u4)) .x13 .x14 .x15 f.top.2 := nR
  have hN5 : NodeAt (t158.res.toState (t157.res.toState u4)) ADDR_AUTH0 s0.nd := hN
  have wd5 : WDigs (t158.res.toState (t157.res.toState u4)) d0 (htL 0) := wd
  replace p5 : (t158.res.toState (t157.res.toState u4)).pc = SG_PC_ht_sign := rfl
  generalize t158.res.toState (t157.res.toState u4) = u5 at *
  have R5 : RegsPreserved callerClob u3 u5 := r4.trans r5 (fun _ h => h) (by decide)
  have e5 : Env u5 seed msg t3 r0 trial rej b3 b2 := e3.frame (R5.mono (by decide)) fun a ha => by
    unfold Prot at ha; rw [m5, m4 a (by omega)]
  have d5 : DigestInMem u5 gd := d3.frame fun a ha => by rw [m5, m4 a (by omega)]
  have M5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u5.getMem a = u1.getMem a := fun a ha => by rw [m5, m4 a (by omega), M3 a ha]
  have sp5 : (u5.getReg .x2).toNat = 0xffe4f0 := by rw [e5.rg.x2]; rfl
  refine hsrun (m := B + B2 + 1400) s5' ?_ (by omega)
  refine hsbind (HybridSimRun.inv (HS u5 seed t3 gd s0 d0 f.top p5 e5.rg.x3 e5.rg.x4 e5.fx.ro e5.fx.tb d5 e5.fx.sd e5.fx.lv e5.fx.dp (by unfold StackMS MEMORY_BYTES; omega) (by omega)
      hlf hin hN5 (coef_eq m5 hC) wd5 fine.2 nL5 nR5 iL iR)
    (layers60_in again_fit seed t3 e5.fx.lv.leaves.lt e5.fx.lv.pair.fit gd.pos s0 d0 f.top ⟨hin, hlf⟩)) (m₂ := 1400) ?_ (by omega)
  rintro u6 r c6 ⟨⟨⟨p6, r6, m6⟩, hc6, hr⟩, fineL⟩
  simp only [MemEqOutside, stk, sp5, hB, hA, hU, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m6
  rw [q5] at p6
  have e6 : Env u6 seed msg t3 r0 trial rej b3 b2 := e5.frame (r6.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m6 a (by omega)]
  have R6 := R3.trans (R5.trans r6 (c := callerClob) (fun _ h => h) (fun _ h => h)) (c := callerClob) (fun _ h => h) (fun _ h => h)
  have cyc : ∀ k ≤ 43, ((ExecCost.mk (28 * (k1 + k2 + 1)) (28 * (k1 + k2 + 1)) 0 0).add (c4.add ((ExecCost.mk (28 * 2) (28 * 2) 0 0).add (c6.add ⟨28 * k, 28 * k, 0, 0⟩)))).cycles ≤ 130 * (X6 + X7) + (X5 + 274000000 + X1 + X4) + 130 * B2 + B + 18000 := fun k hk => by
    obtain ⟨h1, h2⟩ := hc4; obtain ⟨h3, h4⟩ := hc6
    unfold ORACLE_QUERY_RISCV_CYCLES at h1 h3
    simp only [ExecCost.add]; omega
  cases r with
  | inl l =>
    obtain ⟨hl, h10⟩ := hr
    obtain ⟨t, k, hk, s7, hC⟩ := fail_run u6 (p6.trans (by decide)) e6 ht hj gd hl h10 ((R6 _ (by decide)).trans v24) ((R6 _ (by decide)).trans v25)
    exact hsdone s7 ⟨cyc k hk, by dsimp only; rw [if_neg (by omega)]; exact hC⟩ (by omega)
  | inr os =>
    obtain ⟨h10, h4, hL⟩ := hr
    have s7 : SafeSteps coldSignImage u6 1 1 (t159.res.toState u6) := m_steps 121 1 t159 (by decide) u6 (p6.trans (by decide)) trivial
    have p7 : (t159.res.toState u6).pc = mP 160 := by
      change (if (u6.getReg .x10).slt 0#64 then mP 160 else mP 122) = _
      rw [h10]; rfl
    have os' : ∀ l < 4, os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩) = os.getD l ⟨0, 0, [], [], (0, 0)⟩ := fun l hl => by
      rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
    have fl : ∀ l < 4, Fine t3 gd.pos l (os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) := fun l hl => by
      rw [os' l hl]; exact fineL os rfl l hl
    have hL7 : ∀ l < 4, LayerInMem (t159.res.toState u6) gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩) := fun l hl =>
      ⟨(hL l hl).ctr, (hL l hl).nonce, (hL l hl).rem, (hL l hl).chains, (hL l hl).path⟩
    have m7 : ∀ a, (t159.res.toState u6).getMem a = u6.getMem a := fun a => rfl
    have x7 : (t159.res.toState u6).getReg .x2 = u6.getReg .x2 := rfl
    have x73 : (t159.res.toState u6).getReg .x3 = u6.getReg .x3 := rfl
    have x74 : (t159.res.toState u6).getReg .x4 = u6.getReg .x4 := rfl
    generalize t159.res.toState u6 = u7 at *
    have e7 := e6.fx.frame fun a _ => m7 a
    have k6 : ∀ a : Word, a.toNat < 0x25e0 ∧ 0x2000 ≤ a.toNat ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 ∨ 0x1a40 ≤ a.toNat ∧ a.toNat < 0x1a48 ∨
        0x30a0 ≤ a.toNat ∧ a.toNat < 0x30a0 + 32 * gd.pos.uLog → u7.getMem a = u4.getMem a := fun a ha => by rw [m7, m6 a (by omega), m5]
    have k5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u7.getMem a = u1.getMem a := fun a ha => by
      rw [m7, m6 a (by omega), M5 a (by omega)]
    refine hsdone s7 ⟨cyc 1 (by decide), p7, x7.trans e6.rg.x2, x73.trans e6.rg.x3, x74.trans e6.rg.x4, e7.ro, _, _, gd, sig_encodable _ fine.1 fl, sent_in fine.1 fl, fun j => congrFun (Corr.out_hi ..) j, Corr.out_stream .., ?_,
      d5.frame fun a ha => by rw [m7, m6 a (by omega)], rfl⟩ (by decide)
    refine sig_inMem fine.1 fl ?_ ?_ ?_ ⟨node_keep (by decide) fm.guard fun a ha => ?_, fun i hi => node_keep (by unfold slotA; omega) (fm.edges i hi) fun a ha => ?_,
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

/-! ### Monad equivalence between `signLoopS` and `findNextSaltM` -/

theorem signLoopS_eq_findNextSalt (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) :
    ∀ fuel trial rej b3 b2,
      signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2 =
      findNextSaltM msg t3 r0 b3 b2 fuel trial >>= fun
        | none => pure none
        | some (tr, _, gd) =>
          signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 tr) gd >>= fun
            | .inr sig => pure (some sig)
            | .inl l =>
              if 3 < l then pure none
              else if rej + 1 > REJ_CAP then pure none
              else signLoopS searchP (againU fullUP) seed msg t3 r0 (trial + fuel - (tr + 1)) (tr + 1) (rej + 1) (nb3 l gd b3) (nb2 l gd b2) := by
  intro fuel
  induction fuel with
  | zero => intro trial rej b3 b2; simp [signLoopS, findNextSaltM]
  | succ fuel ih =>
    intro trial rej b3 b2
    conv_lhs => unfold signLoopS
    conv_rhs => unfold findNextSaltM
    rw [bind_assoc]
    refine bind_congr fun ans => ?_
    cases decodeHMsgTarget (tgt t3) ans with
    | none =>
      dsimp only
      simpa [show trial + 1 + fuel = trial + (fuel + 1) by omega] using ih (trial + 1) rej b3 b2
    | some gd =>
      dsimp only
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm, if_pos hm]
        simpa [show trial + 1 + fuel = trial + (fuel + 1) by omega] using ih (trial + 1) rej b3 b2
      · rw [if_neg hm, if_neg hm, pure_bind]
        refine bind_congr fun r => ?_
        cases r with
        | inr sig => rfl
        | inl l =>
          dsimp only
          by_cases hl : 3 < l
          · simp [hl]
          · simp only [hl, ↓reduceIte]
            by_cases hR : rej + 1 > REJ_CAP
            · simp [hR]
            · simp only [hR, ↓reduceIte, show trial + (fuel + 1) - (trial + 1) = fuel by omega, nb3, nb2]

/-! ### The hybrid loop (`CODE_sg_start_cold[54..62]` + native `CODE_sg_salt_loop`) -/

shrincs_block tCallSalt := symRun {} ((CODE_sg_start_cold.drop 54).take 7) (mP 67) 20
shrincs_block tRetSalt  := symRun {} ((CODE_sg_start_cold.drop 61).take 2) (SG_PC_sg_start_cold + BitVec.ofNat 64 (4 * 61)) 10

abbrev ATT_S : Nat := 1073740190
abbrev ATT_C : Nat := 1989991070
theorem att_num : ATT_STEPS = ATT_S ∧ ATT_CYC = ATT_C := by decide +kernel

abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * (ATT_S + 400)
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 249 + (26 - rej) * (ATT_C + 400)

/-- Where the loop stands with `fuel` digests left. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if fuel = 0 then s.pc = mP 157 else s.pc = mP 67 ∧ Env s seed msg t3 r0 trial rej b3 b2 ∧ BufAt s msg

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 157
  | some sig => Won t sig

/-- **The whole search**: at most `fuel` digests (native) and `26 - rej` attempts (cold). -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} (P0 : Pre0SpecCold) (HS : HtSignSpecCold) :
    ∀ n rej fuel trial b3 b2 s, n = 26 - rej → rej ≤ 25 → trial + fuel = 2 ^ 26 →
      Head s seed msg t3 r0 fuel trial rej b3 b2 →
      HybridSimRun s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro n
  induction n with
  | zero => intro rej _ _ _ _ _ hn hj; omega
  | succ n ih =>
    intro rej fuel trial b3 b2 s hn hj hf hs
    by_cases hf0 : fuel = 0
    · subst hf0
      exact hsdone (SafeSteps.refl s) ⟨Nat.zero_le _, hs⟩ (Nat.zero_le _)
    have hpos : 0 < fuel := Nat.pos_of_ne_zero hf0
    rw [Head, if_neg hf0] at hs
    obtain ⟨hpc, hE, hBuf⟩ := hs
    rw [signLoopS_eq_findNextSalt]
    have sCall : SafeSteps coldSignImage s 7 7 (tCallSalt.res.toState s) :=
      symRun_safe_sound tCallSalt (CodeAt.sub (codeAt_cold codeAt_SG_sg_start_cold) 54 7 (by decide)) s hpc trivial
    set u0 := tCallSalt.res.toState s with hu0
    have u0_pc : u0.pc = SG_PC_sg_salt_loop := by simp [hu0, Result.toState_pc, tCallSalt.res, E.eval]
    have u0_x1 : u0.getReg .x1 = SG_PC_sg_start_cold + BitVec.ofNat 64 (4 * 61) := by
      simp [hu0, Result.toState_getReg, RegFile.get, tCallSalt.res, E.eval]; decide
    have r0c : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15] s u0 := SymState.regsPreserved rfl s _
    have m0c : ∀ a, u0.getMem a = s.getMem a := fun _ => rfl
    have hnat : u0.pc.toNat < SG_PC_COLD_BASE.toNat := by rw [u0_pc]; decide
    have hR : RODATA_LO = 0xfffa70 := rfl
    have hM : RO_R0 = 0xffe4f0 := rfl
    have hRunSalt : HybridSimRun u0 (findNextSaltM msg t3 r0 b3 b2 fuel trial) (fuel * 100 + 36 + 24)
        (fun g1 o c1 =>
          g1.pc = SG_PC_sg_start_cold + BitVec.ofNat 64 (4 * 61) ∧
          c1.steps ≤ saltUsed fuel trial o * 100 + 60 ∧
          c1.cycles ≤ saltUsed fuel trial o * 249 + 60 ∧
          (∀ r, r ∉ [.x10, .x11, .x12, .x17] → g1.getReg r = u0.getReg r) ∧
          MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060), stk s 80] s g1 ∧
          match o with
          | none => g1.getReg .x10 = BitVec.ofNat 64 (2 ^ 26)
          | some (tr, ans, gd) =>
            trial ≤ tr ∧ tr < 2 ^ 26 ∧ g1.getReg .x10 = BitVec.ofNat 64 tr ∧
            g1.getReg .x11 = BitVec.ofNat 64 gd.pos.lf3.val ∧ g1.getReg .x12 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            HoutAt g1 ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            g1.getMem 0x1008#64 = saltLo r0 tr ∧ g1.getMem 0x1010#64 = saltHi r0 tr) := by
      refine HybridSimRun.of_native hnat fun h_nat hnp hn1 hn2 hn3 hn4 hnin hnmem => ?_
      have hn_sp : h_nat.getReg .x2 = BitVec.ofNat 64 RO_R0 := hn2.trans ((r0c .x2 (by decide)).trans hE.rg.x2)
      have hn_ro : RodataAt h_nat := fun i hi =>
        (hnmem _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))).trans ((m0c _).trans (hE.fx.ro i hi))
      have hn_m3 : Bits h_nat 0x60000 512 (f3 b3) :=
        hE.m3.frame (by decide) fun a h1 h2 => (hnmem a (Or.inl (by unfold VM_LO; omega))).trans (m0c a)
      have hn_m2 : Bits h_nat 0x61000 (2 ^ 18) (f2 b2) :=
        hE.m2.frame (by decide) fun a h1 h2 => (hnmem a (Or.inl (by unfold VM_LO; omega))).trans (m0c a)
      have hn_buf : BufAt h_nat msg :=
        hBuf.frame fun a ha => (hnmem a (Or.inl (by unfold VM_LO; omega))).trans (m0c a)
      have hsp_nat : StackMS h_nat 80 := by unfold StackMS MEMORY_BYTES; rw [hn_sp]; decide
      have hhi_nat : (h_nat.getReg .x2).toNat ≤ RO_R0 := by rw [hn_sp]; decide
      refine (saltLoop_spec h_nat (hnp.trans u0_pc) hf hpos
        (hn3.trans ((r0c .x3 (by decide)).trans hE.rg.x3))
        (hn4.trans ((r0c .x4 (by decide)).trans hE.rg.x4))
        ((hnin .x10 (by decide)).trans hE.rg.x8)
        ((hnin .x11 (by decide)).trans hE.rg.x9)
        ((hnin .x12 (by decide)).trans hE.rg.x18)
        ((hnin .x13 (by decide)).trans hE.rg.x19)
        ((hnin .x14 (by decide)).trans hE.rg.x22)
        ((hnin .x15 (by decide)).trans hE.rg.x23)
        hn_ro hn_m3 hn_m2 hn_buf hsp_nat hhi_nat).conseq le_rfl ?_
      rintro t_nat o c ⟨tp, tr_reg, tm, ts, tc, ho_nat⟩ _
      have hpc_ret : t_nat.pc = PC_SG_VM_NATIVE_RET := tp.trans (by rw [hn1]; decide)
      have hnsafe : ∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a := fun a hna => by
        have hv : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI := by unfold SafeWord at hna; omega
        refine tm a ?_
        simp only [stk, show (h_nat.getReg .x2).toNat = RO_R0 by rw [hn_sp]; rfl,
          List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        unfold VM_LO VM_HI at hv; omega
      refine ⟨hpc_ret, tr_reg, hnsafe, ?_, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
      · change u0.getReg .x1 &&& ~~~1#64 = _; rw [u0_x1]; decide
      · intro r hr
        exact guestAfterNative_getReg_other u0 t_nat (by
          simp only [nativeOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr)
      · intro a ha
        by_cases hsa : SafeWord a
        · rw [guestAfterNative_getMem_safe u0 t_nat hsa]
          have ha' : ∀ r ∈ [(0x1008, 0x1018), (0x1040, 0x1060), stk h_nat 80], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
            simpa only [stk, show (h_nat.getReg .x2).toNat = (s.getReg .x2).toNat by rw [hn_sp, hE.rg.x2]] using ha
          rw [tm a ha', hnmem a hsa, m0c a]
        · rw [guestAfterNative_getMem_unsafe u0 t_nat hsa, m0c a]
      · cases o with
        | none =>
          exact (guestAfterNative_getReg_out u0 t_nat (by decide)).trans ho_nat
        | some x =>
          obtain ⟨tr, ans, gd⟩ := x
          obtain ⟨h1, h2, h10', h11', h12', ho', hdec', hw1', hw2'⟩ := ho_nat
          refine ⟨h1, h2,
            (guestAfterNative_getReg_out u0 t_nat (by decide)).trans h10',
            (guestAfterNative_getReg_out u0 t_nat (by decide)).trans h11',
            (guestAfterNative_getReg_out u0 t_nat (by decide)).trans h12',
            fun i hi => (guestAfterNative_getMem_safe u0 t_nat (Or.inl (by
              rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (ho' i hi),
            hdec',
            (guestAfterNative_getMem_safe u0 t_nat (Or.inl (by decide))).trans hw1',
            (guestAfterNative_getMem_safe u0 t_nat (Or.inl (by decide))).trans hw2'⟩
    have hmul_s : (26 - rej) * (ATT_S + 400) = (26 - (rej + 1)) * (ATT_S + 400) + (ATT_S + 400) := by
      rw [show 26 - rej = (26 - (rej + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hmul_c : (26 - rej) * (ATT_C + 400) = (26 - (rej + 1)) * (ATT_C + 400) + (ATT_C + 400) := by
      rw [show 26 - rej = (26 - (rej + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    refine hsrun (m := fuel * 100 + (26 - rej) * (ATT_S + 400) - 210) sCall ?_ (by simp only [LOOP_STEPS]; omega)
    refine HybridSimRun.bind_var hRunSalt (by omega)
      (m₂ := fun _ o _ => match o with
        | none => 60
        | some (tr, _, _) => 60 + ATT_S + LOOP_STEPS (trial + fuel - (tr + 1)) (rej + 1))
      (P₂ := fun _ _ c1 v o c2 => LoopPost (LOOP_CYC fuel rej) v o ((ExecCost.mk (28 * 7) (28 * 7) 0 0).add (c1.add c2)))
      (M := fuel * 100 + (26 - rej) * (ATT_S + 400) - 210) ?_ ?_ |>.conseq le_rfl ?_
    · rintro g1 o c1 ⟨_, hs1, _, _, _, ho1⟩ _
      cases o with
      | none =>
        simp only [saltUsed] at hs1; simp only [LOOP_STEPS] at *; omega
      | some x =>
        obtain ⟨tr, ans, gd⟩ := x
        obtain ⟨hle, hlt, _⟩ := ho1
        simp only [saltUsed] at hs1; simp only [LOOP_STEPS]
        have hrem : (tr - trial + 1) + (trial + fuel - (tr + 1)) = fuel := by omega
        omega
    · rintro g1 o c1 ⟨g1p, hs1, hc1, g1r, g1m, ho1⟩ _
      have sRet : SafeSteps coldSignImage g1 2 2 (tRetSalt.res.toState g1) :=
        symRun_safe_sound tRetSalt (CodeAt.sub (codeAt_cold codeAt_SG_sg_start_cold) 61 2 (by decide)) g1 g1p trivial
      set g2 := tRetSalt.res.toState g1 with hg2
      have r2s : RegsPreserved [.x18] g1 g2 := SymState.regsPreserved rfl g1 _
      have m2s : ∀ a, g2.getMem a = g1.getMem a := fun _ => rfl
      have g1_x19 : g1.getReg .x19 = BitVec.ofNat 64 (2 ^ 26) := (g1r .x19 (by decide)).trans ((r0c .x19 (by decide)).trans hE.rg.x19)
      cases o with
      | none =>
        have g2_pc : g2.pc = mP 157 := by
          change (if !(g1.getReg .x10).ult (g1.getReg .x19) then mP 157 else mP 100) = mP 157
          rw [ho1, g1_x19]; decide
        exact hsdone sRet ⟨by simp only [ExecCost.add, LOOP_CYC, saltUsed] at hc1 ⊢; omega, g2_pc⟩ (by simp)
      | some x =>
        obtain ⟨tr, ans, gd⟩ := x
        obtain ⟨hle, hlt, g1_10, g1_11, g1_12, g1_ho, g1_dec, g1_w1, g1_w2⟩ := ho1
        obtain ⟨cr, hcr⟩ := g1_dec
        have g2_pc : g2.pc = mP 100 := by
          change (if !(g1.getReg .x10).ult (g1.getReg .x19) then mP 157 else mP 100) = mP 100
          rw [g1_10, g1_x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide), decide_eq_true hlt]; rfl
        have g2_18 : g2.getReg .x18 = BitVec.ofNat 64 tr := g1_10
        have g2_11 : g2.getReg .x11 = BitVec.ofNat 64 gd.pos.lf3.val := (r2s .x11 (by decide)).trans g1_11
        have g2_12 : g2.getReg .x12 = BitVec.ofNat 64 gd.pos.lf2.val := (r2s .x12 (by decide)).trans g1_12
        have hsp_s : (s.getReg .x2).toNat = RO_R0 := by rw [hE.rg.x2]; rfl
        have hmem_prot : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → g2.getMem a = s.getMem a := fun a ha => by
          rw [m2s]
          refine g1m a ?_
          simp only [stk, hsp_s, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          unfold Prot at ha; omega
        have hreg_keep : ∀ r, r ∉ [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x18] → g2.getReg r = s.getReg r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [r2s r (by simp [hr]), g1r r (by simp [hr]), r0c r (by simp [hr])]
        have eG2 : Env g2 seed msg t3 r0 tr rej b3 b2 :=
          ⟨hE.fx.frame fun a ha => hmem_prot a (Or.inl ha),
           hE.m3.frame (by decide) fun a h1 h2 => hmem_prot a (Or.inr (by omega)),
           hE.m2.frame (by decide) fun a h1 h2 => hmem_prot a (Or.inr (by omega)),
           ⟨(hreg_keep .x2 (by decide)).trans hE.rg.x2, (hreg_keep .x3 (by decide)).trans hE.rg.x3,
            (hreg_keep .x4 (by decide)).trans hE.rg.x4, (hreg_keep .x8 (by decide)).trans hE.rg.x8,
            (hreg_keep .x9 (by decide)).trans hE.rg.x9, g2_18, (hreg_keep .x19 (by decide)).trans hE.rg.x19,
            (hreg_keep .x20 (by decide)).trans hE.rg.x20, (hreg_keep .x21 (by decide)).trans hE.rg.x21,
            (hreg_keep .x22 (by decide)).trans hE.rg.x22, (hreg_keep .x23 (by decide)).trans hE.rg.x23⟩⟩
        refine hsrun (m := ATT_S + LOOP_STEPS (trial + fuel - (tr + 1)) (rej + 1)) sRet ?_ (by dsimp only; omega)
        refine hsbind (m₂ := LOOP_STEPS (trial + fuel - (tr + 1)) (rej + 1))
          (att_num.1 ▸ att_num.2 ▸ att_run P0 HS g2 g2_pc eG2 hlt hj ans gd cr
            (fun i hi => (m2s _).trans (g1_ho i hi)) hcr g2_11 g2_12 ((m2s _).trans g1_w1) ((m2s _).trans g1_w2)) ?_ (by omega)
        rintro u r c2 ⟨hc2, hr⟩
        have hrem : (tr - trial + 1) + (trial + fuel - (tr + 1)) = fuel := by omega
        cases r with
        | inr sig =>
          exact hsdone (SafeSteps.refl u)
            ⟨by simp only [ExecCost.add, LOOP_CYC, saltUsed] at hc1 hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
        | inl l =>
          dsimp only at hr ⊢
          by_cases hl : 3 < l
          · rw [if_pos hl] at hr ⊢
            exact hsdone (SafeSteps.refl u)
              ⟨by simp only [ExecCost.add, LOOP_CYC, saltUsed] at hc1 hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
          rw [if_neg hl] at hr ⊢
          unfold Cont at hr
          by_cases hRcap : rej + 1 > REJ_CAP
          · rw [if_pos (Or.inl hRcap)] at hr; rw [if_pos hRcap]
            exact hsdone (SafeSteps.refl u)
              ⟨by simp only [ExecCost.add, LOOP_CYC, saltUsed] at hc1 hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
          rw [if_neg hRcap]
          have hn' : n = 26 - (rej + 1) := by omega
          have hj' : rej + 1 ≤ 25 := by unfold REJ_CAP at hRcap; omega
          refine (ih (rej + 1) (trial + fuel - (tr + 1)) (tr + 1) (nb3 l gd b3) (nb2 l gd b2) u hn' hj' (by omega) ?_).conseq le_rfl ?_
          · unfold Head
            by_cases hrem0 : trial + fuel - (tr + 1) = 0
            · rw [if_pos hrem0]; rwa [if_pos (Or.inr (by omega))] at hr
            · rw [if_neg hrem0]; rwa [if_neg (by omega)] at hr
          · rintro v o c' ⟨h1, h2⟩ _
            refine ⟨?_, h2⟩
            simp only [ExecCost.add, LOOP_CYC, saltUsed] at h1 hc1 hc2 ⊢; omega
    · rintro v o c ⟨_, _, c1, c2, _, _, hpost, _, rfl⟩ _
      exact hpost

end ShrincsGolfCandidate.S2769.Machine.SgTop
