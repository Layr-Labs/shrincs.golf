import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.Machine.HtSignTop3

/-! # Lane S0: one attempt and the whole loop, in lockstep with `signLoopS` -/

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

/-! ### Frames and cache-entry invariants -/

theorem _root_.ShrincsGolfCandidate.S2769.Machine.DigestInMem.frame {s t : MachineState} {gd : GoodDigest} (h : DigestInMem s gd)
    (hm : ∀ a : Word, 0x10e0 ≤ a.toNat ∧ a.toNat < 0x1120 ∨ 0x1400 ≤ a.toNat ∧ a.toNat < 0x1578 → t.getMem a = s.getMem a) : DigestInMem t gd := by
  have e : ∀ n k : Nat, n + k < 2 ^ 32 → 0x10e0 ≤ n + k ∧ n + k < 0x1120 ∨ 0x1400 ≤ n + k ∧ n + k < 0x1578 →
      t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun n k h1 h2 => by
    rw [bv_ofNat_add]; exact hm _ (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  exact ⟨(hm _ (by decide)).trans h.pos, fun l hl => (e 0x10e0 _ (by omega) (by omega)).trans (h.leaf l hl), (hm _ (by decide)).trans h.own0, (hm _ (by decide)).trans h.uLog,
    fun r hr => (e 0x1400 _ (by omega) (by omega)).trans (h.leaves r hr),
    fun r hr => (e 0x1480 _ (by omega) (by omega)).trans (h.owners r hr), fun r => (e 0x1500 _ (by omega) (by omega)).trans (h.words r)⟩

theorem dim_of {s : MachineState} {gd : GoodDigest} (h : DigMem s gd) : DigestInMem s gd := ⟨h.pos, h.leaf, h.own0, h.uLog, h.leaves, h.owners, h.words⟩

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
    simp only [List.lookup] at h
    by_cases he : k == a
    · rw [he] at h; cases h; rw [beq_iff_eq.1 he]; exact List.mem_cons_self
    · rw [Bool.eq_false_iff.2 he] at h; exact List.mem_cons_of_mem _ (lookup_mem xs k v h)

theorem rc2_lookup_fit {s : MachineState} {cap : Nat} {ram c2 : List (Nat × TreeCache)}
    (h : HtS.RamCache2 s cap ram c2) (k : Nat) (tc : TreeCache) (hl : c2.lookup k = some tc) :
    FitPair (htShape 2) tc.pair := by
  rw [← h.lk k] at hl
  obtain ⟨idx, hidx, he⟩ := mem_getD (d := (0, ⟨(.low 0 0, .low 0 0), []⟩)) (lookup_mem ram k tc hl)
  have hf := (h.ent idx hidx).2.2.2.2.fit
  rw [he] at hf; exact hf

theorem rc1_lookup_fit {s : MachineState} {cap : Nat} {ram c1 : List ((Nat × Nat) × TreeCache)}
    (h : HtS.RamCache1 s cap ram c1) (k : Nat × Nat) (tc : TreeCache) (hl : c1.lookup k = some tc) :
    FitPair (htShape 1) tc.pair := by
  rw [← h.lk k] at hl
  obtain ⟨idx, hidx, he⟩ := mem_getD (d := ((0, 0), ⟨(.low 0 0, .low 0 0), []⟩)) (lookup_mem ram k tc hl)
  have hf := (h.ent idx hidx).2.2.2.2.2.fit
  rw [he] at hf; exact hf

theorem htAttempt_in (seed : BitVec 128) (t3 : Scheme.Top) (h3 : FitPair (htShape 3) t3.pair)
    (c2 c1 : Option TreeCache) (hc2 : ∀ tc, c2 = some tc → FitPair (htShape 2) tc.pair)
    (hc1 : ∀ tc, c1 = some tc → FitPair (htShape 1) tc.pair) (gd : GoodDigest) :
    Leaves (fun r => match r with
      | .inl _ => True
      | .inr (f, os) => FtsFine gd.pos.uLog f ∧ ∀ l < 4, Fine t3 gd.pos l (os.getD l oZ))
      (HtS.htAttemptS (againU fullUP) seed t3 c2 c1 gd) := by
  unfold HtS.htAttemptS
  refine lv_bind (getTree_in again_fit seed gd.pos (l := 2) (by decide) _ c2 hc2) fun r2 hr2 => ?_
  cases r2 with
  | inl c => exact lv_pure trivial
  | inr t2 =>
    obtain ⟨hp2, hs2⟩ := hr2 t2 rfl
    refine lv_bind (getTree_in again_fit seed gd.pos (l := 1) (by decide) _ c1 hc1) fun r1 hr1 => ?_
    cases r1 with
    | inl c => exact lv_pure trivial
    | inr t1 =>
      obtain ⟨hp1, hs1⟩ := hr1 t1 rfl
      refine lv_bind (signTree_in again_fit seed gd.pos (l := 0) (by decide) _) fun r0 hr0 => ?_
      cases r0 with
      | inl c => exact lv_pure trivial
      | inr t0 =>
        obtain ⟨hp0, hs0⟩ := hr0 t0 rfl
        refine lv_bind (ftsOffer_in again_fit seed gd _) fun rf hrf => ?_
        cases rf with
        | none => exact lv_pure trivial
        | some fd =>
          rcases fd with ⟨f, d0⟩
          have hf := hrf f d0 rfl
          refine lv_bind (signTop_in seed t3 h3 gd.pos t2.dsUp) fun o3 ho3 =>
            lv_bind (openLayer_in seed t3 gd.pos (by decide) t2 t1.dsUp hp2 hs2) fun o2 ho2 =>
            lv_bind (openLayer_in seed t3 gd.pos (by decide) t1 t0.dsUp hp1 hs1) fun o1 ho1 =>
            lv_bind (openLayer_in seed t3 gd.pos (by decide) t0 d0 hp0 hs0) fun o0 ho0 =>
            lv_pure ⟨hf, fun l hl => by interval_cases l <;> assumption⟩

/-! ### One attempt -/

/-- Ready for `pack_sig`. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 128 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ RodataAt t ∧
  ∃ p nds gd, Encodable p ∧ padOK gd.pos p = true ∧ (∀ x ∈ nds, InMerkle x) ∧
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) ∧
    p.stream = streamOf gd.pos nds (nonFull gd.pos p 1) (nonFull gd.pos p 3) ∧
    PackMem t gd p nds ∧ DigestInMem t gd ∧ sig = encodeSig p

def ATT_STEPS : Nat := HtS.ATT_CYC_2757 + HtS.ATT_BL_2757 + 1000
def ATT_CYC : Nat := 130 * HtS.ATT_BL_2757 + HtS.ATT_CYC_2757 + 1000

theorem att_run (hTree : HtTreeUSpec) (hBgs : BgsSpec) (s : MachineState) (hpc : s.pc = mP 83)
    {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat}
    {b3 : List Nat} {b2 : List (Nat × Nat)} {c2 : List (Nat × TreeCache)} {c1 : List ((Nat × Nat) × TreeCache)}
    (h : Env s seed msg t3 r0 trial rej rej b3 b2 c2 c1) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr)) (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val)
    (h1008 : s.getMem 0x1008#64 = saltLo r0 trial) (h1010 : s.getMem 0x1010#64 = saltHi r0 trial) :
    SimRun signImage s (signAttemptS searchP (againU fullUP) seed t3 (c2.lookup gd.pos.lf3.val) (c1.lookup (gd.pos.lf3.val, gd.pos.lf2.val)) (rAt r0 trial) gd)
      ATT_STEPS (fun t r c => c.cycles ≤ ATT_CYC ∧
      match r with
      | .inl (l, tc2?, tc1?) =>
          l < 4 ∧ Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2)
            (match tc2? with | some tc => (gd.pos.lf3.val, tc) :: c2 | none => c2)
            (match tc1? with | some tc => ((gd.pos.lf3.val, gd.pos.lf2.val), tc) :: c1 | none => c1)
      | .inr sig => Won t sig) := by
  have hAttStep : ∀ k1 k2, k1 ≤ 18 → k2 ≤ 500 → (k1 + k2 + 1) + ((HtS.ATT_CYC_2757 + HtS.ATT_BL_2757) + 50) ≤ ATT_STEPS := by
    intro k1 k2 hk1 hk2; unfold ATT_STEPS; omega
  have hAttCyc : ∀ k1 y2 k cyc bl, k1 ≤ 18 → y2 ≤ 600 → k ≤ 41 → cyc ≤ 130 * bl + HtS.ATT_CYC_2757 → bl ≤ HtS.ATT_BL_2757 →
      (k1 + y2 + 1) + (cyc + k) ≤ ATT_CYC := by
    intro k1 y2 k cyc bl hk1 hy2 hk hc hb; unfold ATT_CYC; omega
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hMS : MS_TAB_END = 0xe10000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run s hpc h.rg h1008 h1010 h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_spec codeAt_SG_decode_hmsg_fields u1 p1 ((r1 _ (by decide)).trans h.rg.x3) ((r1 _ (by decide)).trans h.rg.x4) ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
    ⟨fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.r0 i hi),
     fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.r1 i hi),
     fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.r14 i hi),
     fun i hi => (m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.fx.mt.mid i hi)⟩ hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  have s3 : Steps signImage u2 1 1 (t158.res.toState u2) := m_steps 99 1 t158 (by decide) u2 (p2.trans (by decide)) trivial
  have p3 : (t158.res.toState u2).pc = SG_PC_ht_sign := rfl
  have q3 : (t158.res.toState u2).getReg .x1 = mP 100 := rfl
  have r3 : RegsPreserved [.x1] u2 (t158.res.toState u2) := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, (t158.res.toState u2).getMem a = u2.getMem a := fun a => rfl
  generalize t158.res.toState u2 = u3 at *
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej rej b3 b2 c2 c1 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  obtain ⟨ram2, hrc2⟩ := e3.rc2
  obtain ⟨ram1, hrc1⟩ := e3.rc1
  have henv3 : HtS.Env u3 seed t3 gd := ⟨e3.fx.ro, e3.fx.tb, d3, e3.fx.sd, e3.fx.lv, e3.fx.dp⟩
  have hHT := HtS.htSign_spec hTree hBgs p3 e3.rg.x3 e3.rg.x4 (by omega) (by omega) (by omega) (by unfold REJ_CAP; omega) henv3 hrc2 hrc1
  have hInv := htAttempt_in seed t3 e3.fx.lv.pair.fit (c2.lookup (gd.pos.leafAt 3)) (c1.lookup (gd.pos.leafAt 3, gd.pos.leafAt 2))
    (fun tc htc => rc2_lookup_fit hrc2 _ tc htc) (fun tc htc => rc1_lookup_fit hrc1 _ tc htc) gd
  have hlf3_eq : gd.pos.leafAt 3 = gd.pos.lf3.val := rfl
  have hlf2_eq : gd.pos.leafAt 2 = gd.pos.lf2.val := rfl
  rw [← hlf3_eq, ← hlf2_eq, HtS.signAttemptS_eq_htAttemptS]
  refine srun (m := (HtS.ATT_CYC_2757 + HtS.ATT_BL_2757) + 50) ((s1.trans s2).trans s3) ?_ (hAttStep k1 k2 hk1 hk2)
  refine sbind (SimRun.inv hHT hInv) (m₂ := 50) ?_ (Nat.le_refl _)
  rintro u4 res c4 ⟨⟨⟨p4, r4, m4⟩, hc4, hres⟩, fine⟩
  simp only [MemEqOutside, HtS.htSignMem, sp3, hMS, hA, ADDR_C2_CNT, ADDR_C1, C1_STRIDE,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m4
  rw [q3] at p4
  have R4 : RegsPreserved callerClob u1 u4 := R3.trans r4 (fun _ h => h) (fun _ h => h)
  cases res with
  | inl fail =>
    rcases fail with ⟨l, tc2?, tc1?⟩
    obtain ⟨hl, h10, hrc2', hrc1'⟩ := hres
    set c2' := match tc2? with | some tc => (gd.pos.leafAt 3, tc) :: c2 | none => c2
    set c1' := match tc1? with | some tc => ((gd.pos.leafAt 3, gd.pos.leafAt 2), tc) :: c1 | none => c1
    have e4 : Env u4 seed msg t3 r0 trial rej (rej + 1) b3 b2 c2' c1' :=
      ⟨e3.fx.frame fun a ha => m4 a (by unfold Prot at ha; omega),
       e3.m3.frame (by decide) fun a h1 h2 => m4 a (by omega),
       e3.m2.frame (by decide) fun a h1 h2 => m4 a (by omega),
       hrc2', hrc1',
       ⟨(r4 _ (by decide)).trans e3.rg.x2, (r4 _ (by decide)).trans e3.rg.x3, (r4 _ (by decide)).trans e3.rg.x4,
        (r4 _ (by decide)).trans e3.rg.x8, (r4 _ (by decide)).trans e3.rg.x9, (r4 _ (by decide)).trans e3.rg.x18,
        (r4 _ (by decide)).trans e3.rg.x19, (r4 _ (by decide)).trans e3.rg.x20, (r4 _ (by decide)).trans e3.rg.x21,
        (r4 _ (by decide)).trans e3.rg.x22, (r4 _ (by decide)).trans e3.rg.x23⟩⟩
    obtain ⟨t, k, hk, s5, hC⟩ := fail_run u4 (p4.trans (by decide)) e4 ht hj gd hl h10 ((R4 _ (by decide)).trans v24) ((R4 _ (by decide)).trans v25)
    refine sdone s5 ⟨?_, hl, hC⟩ (by omega)
    obtain ⟨h1, h2⟩ := hc4
    unfold ORACLE_QUERY_RISCV_CYCLES at h1
    exact hAttCyc k1 y2 k c4.cycles c4.blocks hk1 hy2 hk h1 h2
  | inr fos =>
    rcases fos with ⟨f, os⟩
    obtain ⟨h10, h4len, hfts, hL⟩ := hres
    obtain ⟨hf, fl0⟩ := fine
    have s5 : Steps signImage u4 1 1 (t159.res.toState u4) := m_steps 100 1 t159 (by decide) u4 (p4.trans (by decide)) trivial
    have p5 : (t159.res.toState u4).pc = mP 128 := by
      change (if (u4.getReg .x10).slt 0#64 then mP 128 else mP 101) = _
      rw [h10]; rfl
    have os' : ∀ l < 4, os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩) = os.getD l ⟨0, 0, [], [], (0, 0)⟩ := fun l hl => by
      rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
    have fl : ∀ l < 4, Fine t3 gd.pos l (os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) := fun l hl => by
      rw [os' l hl]; exact fl0 l hl
    have m5 : ∀ a, (t159.res.toState u4).getMem a = u4.getMem a := fun a => rfl
    have x52 : (t159.res.toState u4).getReg .x2 = u4.getReg .x2 := rfl
    have x53 : (t159.res.toState u4).getReg .x3 = u4.getReg .x3 := rfl
    have x54 : (t159.res.toState u4).getReg .x4 = u4.getReg .x4 := rfl
    have hL5 : ∀ l < 4, LayerInMem (t159.res.toState u4) gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩) := fun l hl =>
      ⟨(hL l hl).ctr, (hL l hl).nonce, (hL l hl).rem, (hL l hl).chains, (hL l hl).path⟩
    have hfts5 : FtsInMem (t159.res.toState u4) gd f := ⟨hfts.guard, hfts.edges, hfts.path, hfts.nonce⟩
    generalize t159.res.toState u4 = u5 at *
    have k5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u5.getMem a = u1.getMem a := fun a ha => by
      rw [m5, m4 a (by omega), M3 a (by omega)]
    have e5ro : RodataAt u5 := fun i hi => by
      rw [m5, m4 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact e3.fx.ro i hi
    refine sdone s5 ⟨?_, p5, x52.trans ((r4 _ (by decide)).trans e3.rg.x2), x53.trans ((r4 _ (by decide)).trans e3.rg.x3), x54.trans ((r4 _ (by decide)).trans e3.rg.x4),
      e5ro, _, _, gd, sig_encodable _ hf fl, sig_padOK _ fl, sent_in hf fl, fun j => congrFun (Corr.out_hi ..) j, sig_stream _ fl, ?_,
      d3.frame fun a ha => by rw [m5, m4 a (by omega)], rfl⟩ (by decide)
    · obtain ⟨h1, h2⟩ := hc4
      unfold ORACLE_QUERY_RISCV_CYCLES at h1
      exact hAttCyc k1 y2 1 c4.cycles c4.blocks hk1 hy2 (by decide) h1 h2
    · refine sig_inMem hf fl ?_ ?_ ?_ hfts5 fun l hl => ?_
      · rw [k5 _ (by decide), w0]; rfl
      · rw [k5 _ (by decide), w1]; rfl
      · have e : authTopStrip ((os.getD 3 (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)).path.getLastD 0) = authTopStrip (topSib t3 gd.pos.lf3.val) := by
          rw [(fl 3 (by decide)).top rfl]; rfl
        rw [e]; exact ⟨(k5 _ (by decide)).trans wc.1, (k5 _ (by decide)).trans wc.2⟩
      · rw [os' l hl]; exact hL5 l hl

/-! ### The loop -/

abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * ATT_STEPS
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 250 + (26 - rej) * ATT_CYC

/-- Where the loop stands with `fuel` digests left. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : RVal) (fuel trial rej : Nat)
    (b3 : List Nat) (b2 : List (Nat × Nat)) (c2 : List (Nat × TreeCache)) (c1 : List ((Nat × Nat) × TreeCache)) : Prop :=
  if fuel = 0 then s.pc = mP 125 else s.pc = mP 57 ∧ Env s seed msg t3 r0 trial rej rej b3 b2 c2 c1 ∧ BufAt s msg

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 125
  | some sig => Won t sig

private theorem nat_loop_step1 (A fuel rej : Nat) : 96 + (2 + (fuel * 100 + (26 - rej) * A)) ≤ (fuel + 1) * 100 + (26 - rej) * A := by omega
private theorem nat_loop_step2 (A fuel rej : Nat) (hj : rej ≤ 25) : A + (fuel * 100 + (26 - (rej + 1)) * A) ≤ 2 + (fuel * 100 + (26 - rej) * A) := by
  have : (26 - rej) * A = A + (26 - (rej + 1)) * A := by rw [show 26 - rej = 1 + (26 - (rej + 1)) by omega, Nat.add_mul, Nat.one_mul]
  omega
private theorem nat_loop_cyc1 (C fuel rej c1 c2 : Nat) (h1 : c1 ≤ 248) (h2 : c2 ≤ fuel * 250 + (26 - rej) * C) :
    c1 + (2 + c2) ≤ (fuel + 1) * 250 + (26 - rej) * C := by omega
private theorem nat_loop_cyc2 (C fuel rej c1 c2 : Nat) (hj : rej ≤ 25) (h1 : c1 ≤ 248) (h2 : c2 ≤ C) :
    c1 + c2 ≤ (fuel + 1) * 250 + (26 - rej) * C := by
  have : C ≤ (26 - rej) * C := Nat.le_mul_of_pos_left C (by omega)
  omega
private theorem nat_loop_cyc3 (C fuel rej c1 c2 c3 : Nat) (hj : rej ≤ 25) (h1 : c1 ≤ 248) (h2 : c2 ≤ C)
    (h3 : c3 ≤ fuel * 250 + (26 - (rej + 1)) * C) :
    c1 + (c2 + c3) ≤ (fuel + 1) * 250 + (26 - rej) * C := by
  have : (26 - rej) * C = C + (26 - (rej + 1)) * C := by rw [show 26 - rej = 1 + (26 - (rej + 1)) by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts. -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} (hTree : HtTreeUSpec) (hBgs : BgsSpec) :
    ∀ fuel trial rej b3 b2 c2 c1 s, trial + fuel = 2 ^ 26 → rej ≤ 25 →
    Head s seed msg t3 r0 fuel trial rej b3 b2 c2 c1 →
    SimRun signImage s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2 c2 c1) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rej b3 b2 c2 c1 s _ _ hs
    exact sdone (Steps.refl s) ⟨Nat.zero_le _, hs⟩ (Nat.zero_le _)
  | succ fuel ih =>
    intro trial rej b3 b2 c2 c1 s hf hj hs
    obtain ⟨hpc, h, hb⟩ : s.pc = mP 57 ∧ _ := hs
    have ht : trial < 2 ^ 26 := by omega
    have skip : ∀ t c, t.pc = mP 123 → Env t seed msg t3 r0 trial rej rej b3 b2 c2 c1 → BufAt t msg → c.cycles ≤ 248 →
        SimRun signImage t (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel (trial + 1) rej b3 b2 c2 c1) (2 + LOOP_STEPS fuel rej)
          (fun u o c' => LoopPost (LOOP_CYC (fuel + 1) rej) u o (ExecCost.add c c')) := by
      intro t c p e b hc
      obtain ⟨u, s1, p1, v1, r1, m1⟩ := next_run t p ht e.rg.x18 e.rg.x19
      refine srun s1 ((ih (trial + 1) rej b3 b2 c2 c1 u (by omega) hj ?_).conseq le_rfl ?_) le_rfl
      · unfold Head
        by_cases h0 : fuel = 0
        · rw [if_pos h0]; rwa [if_neg (by omega)] at p1
        · rw [if_neg h0]; rw [if_pos (by omega)] at p1
          have q : ∀ r, r ≠ Reg.x18 → u.getReg r = t.getReg r := fun r hr => r1 r (by simpa using hr)
          exact ⟨p1, ⟨e.fx.frame fun a _ => m1 a, e.m3.frame (by decide) fun a _ _ => m1 a, e.m2.frame (by decide) fun a _ _ => m1 a,
            rc2_frame e.rc2 fun a _ => m1 a, rc1_frame e.rc1 fun a _ => m1 a,
            ⟨(q _ (by decide)).trans e.rg.x2, (q _ (by decide)).trans e.rg.x3, (q _ (by decide)).trans e.rg.x4, (q _ (by decide)).trans e.rg.x8, (q _ (by decide)).trans e.rg.x9, v1, (q _ (by decide)).trans e.rg.x19, (q _ (by decide)).trans e.rg.x20,
              (q _ (by decide)).trans e.rg.x21, (q _ (by decide)).trans e.rg.x22, (q _ (by decide)).trans e.rg.x23⟩⟩, b.frame fun a _ => m1 a⟩
      · rintro v o c' ⟨h1, h2⟩ _
        exact ⟨nat_loop_cyc1 ATT_CYC fuel rej c.cycles c'.cycles hc h1, h2⟩
    unfold signLoopS
    refine sbind (m₂ := 2 + LOOP_STEPS fuel rej) (try_run s hpc h hb ht) ?_ (nat_loop_step1 ATT_STEPS fuel rej)
    rintro t ans c ⟨hV, e, b, h1008, h1010, hc⟩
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
      refine sbind (m₂ := LOOP_STEPS fuel (rej + 1)) (att_run hTree hBgs t p e ht hj ans gd cr ho hD h12 h13 h1008 h1010) ?_
        (nat_loop_step2 ATT_STEPS fuel rej hj)
      rintro u r c2' ⟨hc2, hr⟩
      cases r with
      | inr sig => exact sdone (Steps.refl u) ⟨nat_loop_cyc2 ATT_CYC fuel rej c.cycles c2'.cycles hj hc hc2, hr⟩ (Nat.zero_le _)
      | inl fail =>
        rcases fail with ⟨l, tc2?, tc1?⟩
        obtain ⟨hl4, hr⟩ := hr
        dsimp only at hr ⊢
        rw [if_neg (show ¬ 3 < l by omega)]
        unfold Cont at hr
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact sdone (Steps.refl u) ⟨nat_loop_cyc2 ATT_CYC fuel rej c.cycles c2'.cycles hj hc hc2, hr⟩ (Nat.zero_le _)
        rw [if_neg hR]
        refine (ih (trial + 1) (rej + 1) _ _ _ _ u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rwa [if_neg (by omega)] at hr
        · rintro v o c' ⟨h1, h2⟩ _
          exact ⟨nat_loop_cyc3 ATT_CYC fuel rej c.cycles c2'.cycles c'.cycles hj hc hc2 h1, h2⟩

end ShrincsGolfCandidate.S2769.Machine.SgTop
