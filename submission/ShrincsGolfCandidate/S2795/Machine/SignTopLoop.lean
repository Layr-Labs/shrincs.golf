import ShrincsGolfCandidate.S2795.Machine.SignTopAtt

/-! # Lane S0: one attempt and the whole loop, in lockstep with `signLoopM` -/

namespace ShrincsGolfCandidate.S2795.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- A run ends only in possible results of the ideal computation.
OPEN, AND FALSE FOR THE PRESENT `Base.SimRun`: its postcondition may name results that the ideal computation cannot give. With the changed definition
of `SimRun` in the report of lane S0 this is `Base.SimRun.inv`. -/
theorem run_inv {image : Image} {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (h : SimRun image s ideal m P) (hQ : Leaves Q ideal) : SimRun image s ideal m (fun t a c => P t a c ∧ Q a) := by
  exact SimRun.inv h hQ

/-! ### Frames -/

theorem DigestInMem.frame {s t : MachineState} {gd : GoodDigest} (h : DigestInMem s gd)
    (hm : ∀ a : Word, 0x10e0 ≤ a.toNat ∧ a.toNat < 0x1120 ∨ 0x13c8 ≤ a.toNat ∧ a.toNat < 0x13e0 ∨ 0x1400 ≤ a.toNat ∧ a.toNat < 0x1578 → t.getMem a = s.getMem a) : DigestInMem t gd := by
  have e : ∀ n k : Nat, n + k < 2 ^ 32 → 0x10e0 ≤ n + k ∧ n + k < 0x1120 ∨ 0x13c8 ≤ n + k ∧ n + k < 0x13e0 ∨ 0x1400 ≤ n + k ∧ n + k < 0x1578 →
      t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun n k h1 h2 => by
    rw [bv_ofNat_add]; exact hm _ (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  exact ⟨(hm _ (by decide)).trans h.pos, fun l hl => (e 0x10e0 _ (by omega) (by omega)).trans (h.leaf l hl), (hm _ (by decide)).trans h.own0, (hm _ (by decide)).trans h.uLog,
    (hm _ (by decide)).trans h.sing1, (hm _ (by decide)).trans h.sing3, fun r hr => (e 0x1400 _ (by omega) (by omega)).trans (h.leaves r hr),
    fun r hr => (e 0x1480 _ (by omega) (by omega)).trans (h.owners r hr), fun r => (e 0x1500 _ (by omega) (by omega)).trans (h.words r)⟩

theorem node_keep {s t : MachineState} {nd : Node} {n : Nat} (hn : n < 2 ^ 32) (h : NodeAt s (BitVec.ofNat 64 n) nd)
    (hm : ∀ a : Word, n ≤ a.toNat ∧ a.toNat ≤ n + 16 → t.getMem a = s.getMem a) : NodeAt t (BitVec.ofNat 64 n) nd := by
  have e : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun k hk => by
    rw [bv_ofNat_add]; exact hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  exact ⟨(hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans h.1, (e 8 (by omega)).trans h.2.1, (e 16 (by omega)).trans h.2.2⟩

theorem uLog_le (p : HTPos) : 4 ≤ p.uLog ∧ p.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega

/-! ### One attempt -/

/-- Ready for `pack_sig`. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 184 ∧ t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧ RodataAt t ∧ ∃ p, Encodable p ∧ SigInMem t p ∧ sig = encodeSig p

abbrev ATT_STEPS : Nat := 601001000
abbrev ATT_CYC : Nat := 130 * 1000000 + 90000000 + 130 * 7600000 + 500000000 + 700

theorem topSib_ok {lv3 : List (List Node)} (h : TreeOk 3 lv3) {lf : Nat} (hlf : lf < 423) : InMerkle 1 (topSib lv3 lf) := by
  have := h 8 (by decide)
  rw [topSib_val lv3 hlf]; split
  · exact (row_in this 1).2 (by decide)
  · exact (row_in this 0).2 (by decide)

theorem att_run (s : MachineState) (hpc : s.pc = mP 120) {seed : BitVec 128} {msg : Message} {lv3 : List (List Node)} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg lv3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (hT : TreeOk 3 lv3) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr)) (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    SimRun signImage s (signAttemptM seed lv3 (rAt r0 trial) gd) ATT_STEPS (fun t r c => c.cycles ≤ ATT_CYC ∧
      match r with
      | .inl l => Cont t seed msg lv3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2)
      | .inr sig => Won t sig) := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hu := uLog_le gd.pos
  have hsh : gd.pos.sh ≤ 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
  obtain ⟨t1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run s hpc h.rg (by omega) h.fx.top gd.pos.lt.2.2.2 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨t2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_spec codeAt_SG_decode_hmsg_fields t1 p1 ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi)) hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  have s3 : Steps signImage t2 1 1 (t145.res.toState t2) := m_steps 145 1 t145 (by decide) t2 (p2.trans (by decide)) trivial
  have p3 : (t145.res.toState t2).pc = SG_PC_bgs_sign := rfl
  have q3 : (t145.res.toState t2).getReg .x1 = mP 146 := rfl
  have r3 : RegsPreserved [.x1] t2 (t145.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, (t145.res.toState t2).getMem a = t2.getMem a := fun a => rfl
  generalize t145.res.toState t2 = t3 at *
  have R3 : RegsPreserved callerClob t1 t3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env t3 seed msg lv3 r0 trial rej b3 b2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem t3 gd := DigestInMem.frame dg2 fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → t3.getMem a = t1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (t3.getReg .x2).toNat = 0xfffb20 := by rw [e3.rg.x2]; rfl
  have hst : ∀ n ≤ 0x1000, StackOK t3 n := fun n hn => by unfold StackOK MEMORY_BYTES; omega
  rw [Specs.signAttemptM_eq]
  refine srun (m := 601000100) ((s1.trans s2).trans s3) ?_ (by unfold ATT_STEPS; omega)
  refine sbind (run_inv (bgsSign_spec t3 p3 seed gd e3.fx.ro d3 e3.fx.sd (hst _ (by decide)) (by omega)) (ftsSign_in seed gd)) (m₂ := 510000050) ?_ (by omega)
  rintro t4 ⟨⟨mL, mR⟩, g, eds, fp⟩ c4 ⟨⟨⟨p4, r4, m4⟩, nL, nR, ng, ne, np, hc4⟩, fine⟩
  dsimp only at nL nR ng ne np fine ⊢
  simp only [MemEqOutside, stk, sp3, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m4
  rw [q3] at p4
  have s5 : Steps signImage t4 1 1 (t146.res.toState t4) := m_steps 146 1 t146 (by decide) t4 (p4.trans (by decide)) trivial
  have p5 : (t146.res.toState t4).pc = SG_PC_ht_sign := rfl
  have q5 : (t146.res.toState t4).getReg .x1 = mP 147 := rfl
  have r5 : RegsPreserved [.x1] t4 (t146.res.toState t4) := SymState.regsPreserved rfl t4 _
  have m5 : ∀ a, (t146.res.toState t4).getMem a = t4.getMem a := fun a => rfl
  have nL5 : NodeRegs (t146.res.toState t4) .x10 .x11 .x12 mL := nL
  have nR5 : NodeRegs (t146.res.toState t4) .x13 .x14 .x15 mR := nR
  generalize t146.res.toState t4 = t5 at *
  have R5 : RegsPreserved callerClob t3 t5 := r4.trans r5 (fun _ h => h) (by decide)
  have e5 : Env t5 seed msg lv3 r0 trial rej b3 b2 := e3.frame (R5.mono (by decide)) fun a ha => by
    unfold Prot at ha; rw [m5, m4 a (by omega)]
  have d5 : DigestInMem t5 gd := DigestInMem.frame d3 fun a ha => by rw [m5, m4 a (by omega)]
  have M5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → t5.getMem a = t1.getMem a := fun a ha => by rw [m5, m4 a (by omega), M3 a ha]
  have sp5 : (t5.getReg .x2).toNat = 0xfffb20 := by rw [e5.rg.x2]; rfl
  refine srun (m := 510000049) s5 ?_ (by omega)
  refine sbind (run_inv (htSign_spec t5 p5 seed lv3 gd (mL, mR) e5.fx.ro d5 e5.fx.sd e5.fx.lv e5.fx.dp (by unfold StackOK MEMORY_BYTES; omega) (by omega) nL5 nR5)
    (layers_in seed lv3 hT gd.pos 4 0 (mL, mR) (by decide))) (m₂ := 49) ?_ (by omega)
  rintro t6 r c6 ⟨⟨⟨p6, r6, m6⟩, hc6, hr⟩, fineL⟩
  simp only [MemEqOutside, stk, sp5, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m6
  rw [q5] at p6
  have e6 : Env t6 seed msg lv3 r0 trial rej b3 b2 := e5.frame (r6.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m6 a (by omega)]
  have R6 := R3.trans (R5.trans r6 (c := callerClob) (fun _ h => h) (fun _ h => h)) (c := callerClob) (fun _ h => h) (fun _ h => h)
  have cyc : ∀ k ≤ 40, ((ExecCost.mk (k1 + k2 + 1) (k1 + y2 + 1) 0 0).add (c4.add ((ExecCost.mk 1 1 0 0).add (c6.add ⟨k, k, 0, 0⟩)))).cycles ≤ ATT_CYC := fun k hk => by
    obtain ⟨h1, h2⟩ := hc4; obtain ⟨h3, h4⟩ := hc6
    unfold ORACLE_QUERY_RISCV_CYCLES at h1 h3
    simp only [ExecCost.add, ATT_CYC]; omega
  cases r with
  | inl l =>
    obtain ⟨hl, h10⟩ := hr
    obtain ⟨t, k, hk, s7, hC⟩ := fail_run t6 (p6.trans (by decide)) e6 ht hj gd hl h10 ((R6 _ (by decide)).trans v24) ((R6 _ (by decide)).trans v25)
    exact sdone s7 ⟨cyc k hk, hC⟩ (by omega)
  | inr os =>
    obtain ⟨h10, h4, hL⟩ := hr
    have s7 : Steps signImage t6 1 1 (t147.res.toState t6) := m_steps 147 1 t147 (by decide) t6 (p6.trans (by decide)) trivial
    have p7 : (t147.res.toState t6).pc = mP 184 := by
      change (if (t6.getReg .x10).slt 0#64 then mP 184 else mP 148) = _
      rw [h10]; rfl
    have os' : ∀ l < 4, os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩) = os.getD l ⟨0, 0, [], [], (0, 0)⟩ := fun l hl => by
      rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
    have fl : ∀ l < 4, Fine gd.pos l (os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) := fun l hl => by
      rw [os' l hl]; have := fineL os rfl l hl; rwa [Nat.zero_add] at this
    refine sdone s7 ⟨cyc 1 (by decide), p7, e6.rg.x2, e6.fx.ro, _, sig_encodable fine fl (topSib_ok hT gd.pos.lt.2.2.2), ?_, rfl⟩ (by decide)
    have k6 : ∀ a : Word, a.toNat < 0x25e0 ∧ 0x2000 ≤ a.toNat ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 ∨
        0x30a0 ≤ a.toNat ∧ a.toNat < 0x30a0 + 32 * gd.pos.sh ∨ 0x30a0 + 64 ≤ a.toNat ∧ a.toNat < 0x30a0 + 192 →
        (t147.res.toState t6).getMem a = t5.getMem a := fun a ha => m6 a (by omega)
    refine sig_inMem fine fl ?_ ?_ ⟨?_, ?_⟩ (node_keep (by decide) ng fun a ha => ?_) (fun i hi => node_keep (by unfold slotA; omega) (ne i hi) fun a ha => ?_)
      (fun k hk => node_keep (by unfold mnodeA; split_ifs <;> omega) (np k hk) fun a ha => ?_) fun l hl => ?_
    · rw [k6 _ (Or.inr (Or.inl (by decide))), M5 _ (by decide), w0]; rfl
    · rw [k6 _ (Or.inr (Or.inl (by decide))), M5 _ (by decide), w1]; rfl
    · rw [k6 _ (Or.inr (Or.inr (Or.inl (by decide)))), M5 _ (by decide)]; exact wc.1
    · rw [k6 _ (Or.inr (Or.inr (Or.inl (by decide)))), M5 _ (by decide)]; exact wc.2
    · rw [k6 a (by unfold slotA at ha; omega), m5]
    · rw [k6 a (by unfold slotA at ha; omega), m5]
    · rw [k6 a (by unfold mnodeA at ha; unfold HTPos.uLog at hk; split_ifs at ha <;> omega), m5]
    · rw [os' l hl]; exact ⟨(hL l hl).ctr, (hL l hl).rem, (hL l hl).chains, (hL l hl).single, (hL l hl).double⟩

/-! ### The loop -/

abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * ATT_STEPS
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 260 + (26 - rej) * ATT_CYC

/-- Where the loop stands with `fuel` digests left. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (lv3 : List (List Node)) (r0 : RVal) (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if fuel = 0 then s.pc = mP 181 else s.pc = mP 82 ∧ Env s seed msg lv3 r0 trial rej b3 b2 ∧ BufAt s msg

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 181
  | some sig => Won t sig

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts. -/
theorem loop_run {seed : BitVec 128} {msg : Message} {lv3 : List (List Node)} {r0 : RVal} (hT : TreeOk 3 lv3) : ∀ fuel trial rej b3 b2 s, trial + fuel = 2 ^ 26 → rej ≤ 25 →
    Head s seed msg lv3 r0 fuel trial rej b3 b2 →
    SimRun signImage s (signLoopM seed msg lv3 r0 fuel trial rej b3 b2) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rej b3 b2 s _ _ hs
    exact sdone (Steps.refl s) ⟨Nat.zero_le _, hs⟩ (Nat.zero_le _)
  | succ fuel ih =>
    intro trial rej b3 b2 s hf hj hs
    obtain ⟨hpc, h, hb⟩ : s.pc = mP 82 ∧ _ := hs
    have ht : trial < 2 ^ 26 := by omega
    have skip : ∀ t c, t.pc = mP 179 → Env t seed msg lv3 r0 trial rej b3 b2 → BufAt t msg → c.cycles ≤ 238 →
        SimRun signImage t (signLoopM seed msg lv3 r0 fuel (trial + 1) rej b3 b2) (2 + LOOP_STEPS fuel rej) (fun u o c' => LoopPost (LOOP_CYC (fuel + 1) rej) u o (ExecCost.add c c')) := by
      intro t c p e b hc
      obtain ⟨u, s1, p1, v1, r1, m1⟩ := next_run t p ht e.rg.x18 e.rg.x19
      refine srun s1 ((ih (trial + 1) rej b3 b2 u (by omega) hj ?_).conseq le_rfl ?_) le_rfl
      · unfold Head
        by_cases h0 : fuel = 0
        · rw [if_pos h0]; rwa [if_neg (by omega)] at p1
        · rw [if_neg h0]; rw [if_pos (by omega)] at p1
          have q : ∀ r, r ≠ Reg.x18 → u.getReg r = t.getReg r := fun r hr => r1 r (by simpa using hr)
          exact ⟨p1, ⟨e.fx.frame fun a _ => m1 a, e.m3.frame (by decide) fun a _ _ => m1 a, e.m2.frame (by decide) fun a _ _ => m1 a,
            ⟨(q _ (by decide)).trans e.rg.x2, (q _ (by decide)).trans e.rg.x8, (q _ (by decide)).trans e.rg.x9, v1, (q _ (by decide)).trans e.rg.x19, (q _ (by decide)).trans e.rg.x20,
              (q _ (by decide)).trans e.rg.x21, (q _ (by decide)).trans e.rg.x22, (q _ (by decide)).trans e.rg.x23⟩⟩, b.frame fun a _ => m1 a⟩
      · rintro v o c' ⟨h1, h2⟩ _
        refine ⟨?_, h2⟩
        simp only [ExecCost.add, LOOP_CYC] at h1 ⊢; omega
    unfold signLoopM
    refine sbind (m₂ := 2 + LOOP_STEPS fuel rej) (try_run s hpc h hb ht) ?_ (by simp only [LOOP_STEPS]; omega)
    rintro t ans c ⟨hV, e, b, hc⟩
    unfold Verdict at hV
    cases hd : decodeHMsgTarget (tgt lv3) ans with
    | none => rw [hd] at hV; exact skip t c hV e b hc
    | some gd =>
      rw [hd] at hV
      dsimp only at hV ⊢
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hV ⊢; exact skip t c hV e b hc
      rw [if_neg hm] at hV ⊢
      obtain ⟨p, ho, ⟨cr, hD⟩, h12, h13⟩ := hV
      refine sbind (m₂ := LOOP_STEPS fuel (rej + 1)) (att_run t p e ht hj hT ans gd cr ho hD h12 h13) ?_ (by simp only [LOOP_STEPS, ATT_STEPS]; omega)
      rintro u r c2 ⟨hc2, hr⟩
      cases r with
      | inr sig => exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add, LOOP_CYC, ATT_CYC] at hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
      | inl l =>
        unfold Cont at hr
        dsimp only at hr ⊢
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add, LOOP_CYC, ATT_CYC] at hc2 ⊢; omega, hr⟩ (Nat.zero_le _)
        rw [if_neg hR]
        refine (ih (trial + 1) (rej + 1) _ _ u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rwa [if_neg (by omega)] at hr
        · rintro v o c' ⟨h1, h2⟩ _
          refine ⟨?_, h2⟩
          simp only [ExecCost.add, LOOP_CYC, ATT_CYC] at h1 hc2 ⊢; omega

end ShrincsGolfCandidate.S2795.Machine.SgTop
