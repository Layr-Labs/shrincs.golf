import ShrincsGolfCandidate.Match.Machine.SignTopTry

/-! # Lane S0: one attempt, and the memo of failed leaves -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block tPre1 := symRun {} (mC 78 9) (mP 78) 60
shrincs_block tPreAdj := symRun {} (mC 87 1) (mP 87) 60
shrincs_block tPre2 := symRun {} (mC 88 5) (mP 88) 60
shrincs_block t156 := symRun {} (mC 93 1) (mP 93) 60
shrincs_block t158 := symRun {} (mC 95 1) (mP 95) 60
shrincs_block t159 := symRun {} (mC 96 1) (mP 96) 60
shrincs_block t160 := symRun {} (mC 97 2) (mP 97) 60
shrincs_block t162 := symRun {} (mC 99 1) (mP 99) 60
shrincs_block tS3Call := symRun {} (mC 100 2) (mP 100) 60
shrincs_block tS3Jmp := symRun {} (mC 102 1) (mP 102) 60
shrincs_block t174 := symRun {} (mC 103 2) (mP 103) 60
shrincs_block tS2Call := symRun {} (mC 105 4) (mP 105) 60
shrincs_block tSetSt := symRun {} (mC 109 2) (mP 109) 60
shrincs_block t187 := symRun {} (mC 111 3) (mP 111) 60
shrincs_block t190 := symRun {} (mC 114 2) (mP 114) 60
shrincs_block t192 := symRun {} (mC 116 1) (mP 116) 60

/-! ### Before the attempt -/

/-- Salt, leaves and the quotient of the top sibling are stored; then `decode_hmsg_fields` is called. -/
theorem pre_run (s : MachineState) (hpc : s.pc = mP 78) {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej)
    (hT : TopAt s t3) {a b : Nat} (ha : a < 412) (h12 : s.getReg .x12 = BitVec.ofNat 64 a) (h13 : s.getReg .x13 = BitVec.ofNat 64 b)
    (h1008 : s.getMem 0x1008#64 = saltLo r0 trial) (h1010 : s.getMem 0x1010#64 = saltHi r0 trial) :
    ∃ t k, k ≤ 15 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_decode_hmsg_fields ∧ t.getReg .x1 = mP 93 ∧ t.getReg .x12 = BitVec.ofNat 64 a ∧
      t.getReg .x13 = BitVec.ofNat 64 b ∧ t.getReg .x24 = BitVec.ofNat 64 a ∧ t.getReg .x25 = BitVec.ofNat 64 b ∧ t.getMem ADDR_R97 = saltLo r0 trial ∧
      t.getMem (ADDR_R97 + 8#64) = saltHi r0 trial ∧ W2At t ADDR_CARRY (authTopStrip (topSib t3 a)).1 ∧ RegsPreserved bClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s t := by
  have hx21 := h.x21
  have s1 : Steps signImage s 9 9 (tPre1.res.toState s) := m_steps 78 9 tPre1 (by decide) s hpc (by
    simp only [Result.obligs, tPre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx21]; decide)
  have p1 : (tPre1.res.toState s).pc = if a / 256 = 0 then mP 88 else mP 87 := by
    change (if s.getReg .x12 >>> 8 == 0#64 then mP 88 else mP 87) = _
    rw [h12, bv_shr_ofNat_eq a 8 (by omega)]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0, if_pos (by rw [beq_iff_eq, show a / 2 ^ 8 = 0 from h0])]
    · rw [if_neg h0, if_neg (by rw [beq_iff_eq]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved bClob s (tPre1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1060, 0x1070)] s (tPre1.res.toState s) := SymState.memEqOutside s _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [tPre1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (rintro rfl; simp only [Addr.eval, E.eval, hx21] at h0; revert h0; decide)
  have w1 : (tPre1.res.toState s).getMem ADDR_R97 = saltLo r0 trial := by
    rw [Result.toState_getMem]
    simp only [tPre1.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, hx21]
    rw [if_neg (by decide), if_pos (by decide), show (0x13b0#64 + 0xfffffffffffffc58#64 : Word) = 0x1008#64 by decide]; exact h1008
  have w2 : (tPre1.res.toState s).getMem (ADDR_R97 + 8#64) = saltHi r0 trial := by
    rw [Result.toState_getMem]
    simp only [tPre1.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, hx21]
    rw [if_pos (by decide), show (0x13b0#64 + 0xfffffffffffffc60#64 : Word) = 0x1010#64 by decide]; exact h1010
  have q5 : (tPre1.res.toState s).getReg .x5 = 0x13b0#64 := hx21
  have q12 : (tPre1.res.toState s).getReg .x12 = BitVec.ofNat 64 a := h12
  have q13 : (tPre1.res.toState s).getReg .x13 = BitVec.ofNat 64 b := h13
  have q24 : (tPre1.res.toState s).getReg .x24 = BitVec.ofNat 64 a := h12
  have q25 : (tPre1.res.toState s).getReg .x25 = BitVec.ofNat 64 b := h13
  generalize tPre1.res.toState s = u at *
  have ux21 : u.getReg .x21 = 0x13b0#64 := (r1 _ (by decide)).trans hx21
  have hT' : TopAt u t3 := ⟨(m1 _ (by decide)).trans hT.1, (m1 _ (by decide)).trans hT.2.1, ⟨(m1 _ (by decide)).trans hT.2.2.1.1, (m1 _ (by decide)).trans hT.2.2.1.2⟩,
    ⟨(m1 _ (by decide)).trans hT.2.2.2.1, (m1 _ (by decide)).trans hT.2.2.2.2⟩⟩
  obtain ⟨v, k, hk, s2, p2, v5, r2, m2⟩ : ∃ v k, k ≤ 1 ∧ Steps signImage u k k v ∧ v.pc = mP 88 ∧
      v.getReg .x5 = (if a / 256 = 0 then 0x13b0#64 else 0x1398#64) ∧ RegsPreserved [.x5] u v ∧ ∀ x, v.getMem x = u.getMem x := by
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0] at p1 ⊢
      exact ⟨u, 0, by decide, Steps.refl u, p1, q5, RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg h0] at p1 ⊢
      refine ⟨_, 1, le_rfl, m_steps 87 1 tPreAdj (by decide) u p1 trivial, rfl, ?_, SymState.regsPreserved rfl u _, fun _ => rfl⟩
      change u.getReg .x21 + 0xffffffffffffffe8#64 = _; rw [ux21]; decide
  have vx21 : v.getReg .x21 = 0x13b0#64 := (r2 _ (by decide)).trans ux21
  have s3 : Steps signImage v 5 5 (tPre2.res.toState v) := m_steps 88 5 tPre2 (by decide) v p2 (by
    simp only [Result.obligs, tPre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, vx21, v5]
    split_ifs <;> decide)
  have m3 : MemEqOutside [(0x1090, 0x10a0)] v (tPre2.res.toState v) := SymState.memEqOutside v _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [tPre2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (rintro rfl; simp only [Addr.eval, E.eval, vx21] at h0; revert h0; decide)
  have r3 : RegsPreserved [.x1, .x6, .x7] v (tPre2.res.toState v) := SymState.regsPreserved rfl v _
  have wC : W2At (tPre2.res.toState v) ADDR_CARRY (authTopStrip (topSib t3 a)).1 := by
    rw [topStrip t3 ha]
    constructor
    · rw [Result.toState_getMem]
      simp only [tPre2.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, vx21]
      rw [if_neg (by decide), if_pos (by decide), v5, m2]
      by_cases h0 : a / 256 = 0
      · rw [if_pos h0, if_pos h0, show (0x13b0#64 + 0xfffffffffffffff0#64 : Word) = 0x13a0#64 by decide]; exact hT'.2.2.2.1
      · rw [if_neg h0, if_neg h0, show (0x1398#64 + 0xfffffffffffffff0#64 : Word) = 0x1388#64 by decide]; exact hT'.2.2.1.1
    · rw [Result.toState_getMem]
      simp only [tPre2.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, vx21]
      rw [if_pos (by decide), v5, m2]
      by_cases h0 : a / 256 = 0
      · rw [if_pos h0, if_pos h0, show (0x13b0#64 + 0xfffffffffffffff8#64 : Word) = 0x13a0#64 + 8#64 by decide]; exact hT'.2.2.2.2
      · rw [if_neg h0, if_neg h0, show (0x1398#64 + 0xfffffffffffffff8#64 : Word) = 0x1388#64 + 8#64 by decide]; exact hT'.2.2.1.2
  refine ⟨tPre2.res.toState v, _, by omega, (s1.trans s2).trans s3, rfl, rfl,
    (r3 .x12 (by decide)).trans ((r2 .x12 (by decide)).trans q12),
    (r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans q13),
    (r3 .x24 (by decide)).trans ((r2 .x24 (by decide)).trans q24),
    (r3 .x25 (by decide)).trans ((r2 .x25 (by decide)).trans q25),
    (m3 _ (by decide)).trans ((m2 _).trans w1), (m3 _ (by decide)).trans ((m2 _).trans w2), wC,
    (r1.trans r2 (c := bClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun x hx => ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
  rw [m3 x (by simpa using hx.2), m2, m1 x (by simpa using hx.1)]

/-! ### After a failed attempt -/

/-- The memo of a failed layer. -/
def nb3 (l : Nat) (gd : GoodDigest) (b3 : List Nat) : List Nat := if l = 3 then gd.pos.lf3.val :: b3 else b3
def nb2 (l : Nat) (gd : GoodDigest) (b2 : List (Nat × Nat)) : List (Nat × Nat) := if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: b2 else b2

theorem env_bits {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 c3 : List Nat} {b2 c2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (hr : RegsPreserved bClob s t) (hm : ∀ a : Word, Prot a.toNat → t.getMem a = s.getMem a)
    (m3 : Bits t 0x60000 512 (f3 c3)) (m2 : Bits t 0x61000 (2 ^ 18) (f2 c2)) : Env t seed msg t3 r0 trial rej c3 c2 where
  fx := h.fx.frame hm
  m3 := m3
  m2 := m2
  rg := ⟨(hr _ (by decide)).trans h.rg.x2, (hr _ (by decide)).trans h.rg.x8, (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18,
    (hr _ (by decide)).trans h.rg.x19, (hr _ (by decide)).trans h.rg.x20, (hr _ (by decide)).trans h.rg.x21, (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23,
    (hr _ (by decide)).trans h.rg.x3, (hr _ (by decide)).trans h.rg.x4⟩

/-- A word of a bitmap is not read by anything else. -/
theorem not_prot {n : Nat} (h1 : 0x60000 ≤ n) (h2 : n < 0x70000) {a : Word} (ha : Prot a.toNat) : a ≠ BitVec.ofNat 64 n := by
  rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  unfold Prot at ha; omega

/-- Shared tail `or t3, t3, t5; sd t3, 0(t1)` at idx 107. -/
theorem set_store_run (s : MachineState) (hpc : s.pc = mP 109) (idx base : Nat) (hi : idx < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (base + 8 * (idx / 64)))
    (h28 : s.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (idx / 64))))
    (h30 : s.getReg .x30 = 1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64)) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = mP 111 ∧ RegsPreserved [.x28] s t ∧
      ∀ x, t.getMem x = if x = BitVec.ofNat 64 (base + 8 * (idx / 64)) then
        s.getMem (BitVec.ofNat 64 (base + 8 * (idx / 64))) ||| 1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64) else s.getMem x := by
  refine ⟨_, m_steps 109 2 tSetSt (by decide) s hpc ?_, rfl, SymState.regsPreserved rfl s _, fun x => ?_⟩
  · simp only [Result.obligs, tSetSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, and_true, h6]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · rw [Result.toState_getMem]
    simp only [tSetSt.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, h6, h28, h30]

theorem set3_run (s : MachineState) (hpc : s.pc = mP 100) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) {a : Nat} (ha : a < 512) (h24 : s.getReg .x24 = BitVec.ofNat 64 a) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = mP 111 ∧ Env t seed msg t3 r0 trial rej (a :: b3) b2 := by
  have s1 := m_steps 100 2 tS3Call (by decide) s hpc trivial
  have p1 : (tS3Call.res.toState s).pc = mP 145 := rfl
  have g1 : (tS3Call.res.toState s).getReg .x1 = mP 102 := rfl
  have g29 : (tS3Call.res.toState s).getReg .x29 = BitVec.ofNat 64 a := h24
  have r1 : RegsPreserved [.x1, .x29] s (tS3Call.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (tS3Call.res.toState s).getMem x = s.getMem x := fun _ => rfl
  generalize tS3Call.res.toState s = s0 at *
  obtain ⟨u, s2, p2, u6, u28, u30, _, r2, m2⟩ := bit60_run s0 p1 a (by omega) g29
  rw [g1] at p2
  have s3 := m_steps 102 1 tS3Jmp (by decide) u (p2.trans (by decide)) trivial
  have p3 : (tS3Jmp.res.toState u).pc = mP 109 := rfl
  have r3 : RegsPreserved [] u (tS3Jmp.res.toState u) := SymState.regsPreserved rfl u _
  have m3 : ∀ x, (tS3Jmp.res.toState u).getMem x = u.getMem x := fun _ => rfl
  generalize tS3Jmp.res.toState u = u0 at *
  have mu0 : ∀ x, u0.getMem x = s.getMem x := fun x => (m3 x).trans ((m2 x).trans (m1 x))
  have u06 : u0.getReg .x6 = BitVec.ofNat 64 (0x60000 + 8 * (a / 64)) := (r3 .x6 (by simp)).trans u6
  have u028 : u0.getReg .x28 = u0.getMem (BitVec.ofNat 64 (0x60000 + 8 * (a / 64))) :=
    (r3 .x28 (by simp)).trans (u28.trans ((m3 _).trans (m2 _)).symm)
  have u030 : u0.getReg .x30 = 1#64 <<< ((BitVec.ofNat 64 a).toNat % 64) := (r3 .x30 (by simp)).trans u30
  obtain ⟨t, s4, p4, r4, hm⟩ := set_store_run u0 p3 a 0x60000 (by omega) (by decide) (by decide) u06 u028 u030
  have rAll : RegsPreserved bClob s t :=
    (((r1.trans r2 (c := bClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by simp)).trans r4 (fun _ h => h) (by decide))
  have hm' : ∀ x, t.getMem x = if x = BitVec.ofNat 64 (0x60000 + 8 * (a / 64)) then
      s.getMem (BitVec.ofNat 64 (0x60000 + 8 * (a / 64))) ||| 1#64 <<< ((BitVec.ofNat 64 a).toNat % 64) else s.getMem x := fun x => by
    rw [hm x, mu0, mu0]
  refine ⟨t, ((s1.trans s2).trans s3).trans s4, p4, env_bits h rAll (fun x hx => ?_) (h.m3.set ha (by decide) ?_ (fun x hx => ?_) fun j hj => ?_)
    (h.m2.frame (by decide) fun x h1 h2 => ?_)⟩
  · rw [hm', if_neg (not_prot (by omega) (by omega) hx)]
  · rw [hm', if_pos rfl]
  · rw [hm', if_neg hx]
  · rw [f3, f3, List.contains_cons, Bool.or_comm]; rfl
  · rw [hm', if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega

theorem set2_run (s : MachineState) (hpc : s.pc = mP 105) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) {a b : Nat} (ha : a < 512) (hb : b < 512) (h24 : s.getReg .x24 = BitVec.ofNat 64 a)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 b) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = mP 111 ∧ Env t seed msg t3 r0 trial rej b3 ((a, b) :: b2) := by
  have s1 := m_steps 105 4 tS2Call (by decide) s hpc trivial
  have p1 : (tS2Call.res.toState s).pc = mP 146 := rfl
  have g1 : (tS2Call.res.toState s).getReg .x1 = mP 109 := rfl
  have g7 : (tS2Call.res.toState s).getReg .x7 = BitVec.ofNat 64 0x61000 := rfl
  have r1 : RegsPreserved [.x1, .x7, .x29] s (tS2Call.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (tS2Call.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have g29 : (tS2Call.res.toState s).getReg .x29 = BitVec.ofNat 64 (a * 512 + b) := by
    change s.getReg .x24 <<< 9 ||| s.getReg .x25 = _
    rw [h24, h25, idx2 ha hb]
  generalize tS2Call.res.toState s = s0 at *
  obtain ⟨u, s2, p2, u6, u28, u30, _, r2, m2⟩ := bit_body_run s0 p1 (a * 512 + b) 0x61000 (by omega) (by decide) (by decide) g29 g7
  rw [g1] at p2
  obtain ⟨t, s4, p4, r4, hm⟩ := set_store_run u (p2.trans (by decide)) (a * 512 + b) 0x61000 (by omega) (by decide) (by decide) u6 (u28.trans (m2 _).symm) u30
  have rAll : RegsPreserved bClob s t := ((r1.trans r2 (c := bClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide))
  have hm' : ∀ x, t.getMem x = if x = BitVec.ofNat 64 (0x61000 + 8 * ((a * 512 + b) / 64)) then
      s.getMem (BitVec.ofNat 64 (0x61000 + 8 * ((a * 512 + b) / 64))) ||| 1#64 <<< ((BitVec.ofNat 64 (a * 512 + b)).toNat % 64) else s.getMem x := fun x => by
    rw [hm x, m2, m2, m1, m1]
  refine ⟨t, (s1.trans s2).trans s4, p4, env_bits h rAll (fun x hx => ?_) (h.m3.frame (by decide) fun x h1 h2 => ?_)
    (h.m2.set (i := a * 512 + b) (by omega) (by decide) ?_ (fun x hx => ?_) fun j hj => ?_)⟩
  · rw [hm', if_neg (not_prot (by omega) (by omega) hx)]
  · rw [hm', if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  · rw [hm', if_pos rfl]
  · rw [hm', if_neg hx]
  · rw [f2, f2, List.contains_cons, Bool.or_comm]; congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]; omega

/-- Where the loop stands after a failed attempt. -/
def Cont (t : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : RVal) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 then t.pc = mP 119 else t.pc = mP 57 ∧ Env t seed msg t3 r0 (trial + 1) (rej + 1) b3 b2 ∧ BufAt t msg

/-- `sg_rej_inc`. -/
theorem inc_run (s : MachineState) (hpc : s.pc = mP 111) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) :
    ∃ t k, k ≤ 19 ∧ Steps signImage s k k t ∧ Cont t seed msg t3 r0 trial rej b3 b2 := by
  have e1 : s.getReg .x20 + 1#64 = BitVec.ofNat 64 (rej + 1) := by rw [h.rg.x20]; exact bv_ofNat_add ..
  have s1 : Steps signImage s 3 3 (t187.res.toState s) := m_steps 111 3 t187 (by decide) s hpc trivial
  have p1 : (t187.res.toState s).pc = if rej + 1 > REJ_CAP then mP 119 else mP 114 := by
    change (if (25#64).ult (s.getReg .x20 + 1#64) then mP 119 else mP 114) = _
    rw [e1, bv_ult_eq, bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hc : rej + 1 > REJ_CAP
    · rw [if_pos hc, if_pos (decide_eq_true hc)]
    · rw [if_neg hc, if_neg (by rw [decide_eq_true_eq]; exact hc)]
  have q20 : (t187.res.toState s).getReg .x20 = BitVec.ofNat 64 (rej + 1) := e1
  have r1 : RegsPreserved [.x5, .x20] s (t187.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t187.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t187.res.toState s = u at *
  unfold Cont
  by_cases hc : rej + 1 > REJ_CAP
  · rw [if_pos hc] at p1
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 from Or.inl hc)]
    exact ⟨u, 3, by decide, s1, p1⟩
  rw [if_neg hc] at p1
  have e2 : u.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [r1 _ (by decide), h.rg.x18]; exact bv_ofNat_add ..
  have s2 : Steps signImage u 2 2 (t190.res.toState u) := m_steps 114 2 t190 (by decide) u p1 trivial
  have p2 : (t190.res.toState u).pc = if trial + 1 < 2 ^ 26 then mP 55 else mP 116 := by
    change (if (u.getReg .x18 + 1#64).ult (u.getReg .x19) then mP 55 else mP 116) = _
    rw [e2, r1 _ (by decide), h.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    by_cases h' : trial + 1 < 2 ^ 26
    · rw [if_pos h', if_pos (decide_eq_true h')]
    · rw [if_neg h', if_neg (by rw [decide_eq_true_eq]; exact h')]
  have q18 : (t190.res.toState u).getReg .x18 = BitVec.ofNat 64 (trial + 1) := e2
  have r2 : RegsPreserved [.x18] u (t190.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (t190.res.toState u).getMem a = u.getMem a := fun a => rfl
  generalize t190.res.toState u = v at *
  by_cases h' : trial + 1 < 2 ^ 26
  swap
  · rw [if_neg h'] at p2
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 from Or.inr h')]
    exact ⟨_, 6, by decide, (s1.trans s2).trans (m_steps 116 1 t192 (by decide) v p2 trivial), rfl⟩
  rw [if_pos h'] at p2
  simp only [if_neg (show ¬ (rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26) from fun h => h.elim hc fun h => h h')]
  have m12 : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have fv := h.fx.frame fun a _ => m12 a
  obtain ⟨w, s3, p3, b3', r3, m3⟩ := prep_run v p2 msg fv.ms
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have keep : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → w.getMem a = s.getMem a := fun a ha => by
    rw [m3 a (by unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m12]
  have reg : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x10, .x18, .x20] → w.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r3 r (by simp [hr]), r2 r (by simp [hr]), r1 r (by simp [hr])]
  refine ⟨w, 19, le_rfl, (s1.trans s2).trans s3, p3, ⟨h.fx.frame fun a ha => keep a (Or.inl ha), h.m3.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)),
    h.m2.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)), ?_⟩, b3'⟩
  exact ⟨(reg _ (by decide)).trans h.rg.x2, (reg _ (by decide)).trans h.rg.x8, (reg _ (by decide)).trans h.rg.x9, (r3 _ (by decide)).trans q18, (reg _ (by decide)).trans h.rg.x19,
    (r3 _ (by decide)).trans ((r2 _ (by decide)).trans q20), (reg _ (by decide)).trans h.rg.x21, (reg _ (by decide)).trans h.rg.x22, (reg _ (by decide)).trans h.rg.x23,
    (reg _ (by decide)).trans h.rg.x3, (reg _ (by decide)).trans h.rg.x4⟩

/-- From the return of `ht_sign` after a failed layer. -/
theorem fail_run (s : MachineState) (hpc : s.pc = mP 96) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (gd : GoodDigest) {l : Nat} (hl : l < 4)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h24 : s.getReg .x24 = BitVec.ofNat 64 gd.pos.lf3.val) (h25 : s.getReg .x25 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 42 ∧ Steps signImage s k k t ∧ Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2) := by
  have hp : gd.pos.lf0.val < 512 ∧ gd.pos.lf1.val < 992 ∧ gd.pos.lf2.val < 512 ∧ gd.pos.lf3.val < 412 := ⟨gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt⟩
  have tr : ∀ (r : Result) (v : MachineState), regFilePreserved [.x10] r.st.regs = true → RegsPreserved [.x10] v (r.toState v) := fun r v h => SymState.regsPreserved h v _
  have s1 : Steps signImage s 1 1 (t159.res.toState s) := m_steps 96 1 t159 (by decide) s hpc trivial
  have p1 : (t159.res.toState s).pc = mP 97 := by
    change (if (s.getReg .x10).slt 0#64 then mP 121 else mP 97) = _
    rw [h10]; interval_cases l <;> rfl
  have r1 : RegsPreserved [] s (t159.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t159.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize t159.res.toState s = u at *
  have u10' : u.getReg .x10 = BitVec.ofNat 64 l := (r1 .x10 (by simp)).trans h10
  have s1' : Steps signImage u 2 2 (t160.res.toState u) := m_steps 97 2 t160 (by decide) u p1 trivial
  have u10 : (t160.res.toState u).getReg .x10 = BitVec.ofNat 64 l + 0xfffffffffffffffd#64 := by
    simp only [Result.toState_getReg, t160.res, RegFile.get, E.eval, BinOp.eval, u10']
  replace p1 : (t160.res.toState u).pc = mP 99 := by
    simp only [Result.toState_pc, t160.res, E.eval, BinOp.eval, CmpOp.eval, u10']
    interval_cases l <;> decide
  replace r1 : RegsPreserved [.x10] s (t160.res.toState u) := r1.trans (tr t160.res u rfl) (by simp) (fun _ h => h)
  replace m1 : ∀ a, (t160.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  replace s1 := s1.trans s1'
  clear s1' u10'
  generalize t160.res.toState u = u at *
  have s2 : Steps signImage u 1 1 (t162.res.toState u) := m_steps 99 1 t162 (by decide) u p1 trivial
  have p2 : (t162.res.toState u).pc = if l = 3 then mP 100 else mP 103 := by
    simp only [Result.toState_pc, t162.res, E.eval, CmpOp.eval, u10]
    interval_cases l <;> decide
  have r2 := r1.trans (tr t162.res u rfl) (c := [.x10]) (fun _ h => h) (fun _ h => h)
  have m2 : ∀ a, (t162.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  have v10 : (t162.res.toState u).getReg .x10 = BitVec.ofNat 64 l + 0xfffffffffffffffd#64 :=
    (SymState.regsPreserved (clob := []) rfl u _ .x10 (by simp)).trans u10
  generalize t162.res.toState u = v at *
  have ev := h.frame (r2.mono (by decide)) fun a _ => m2 a
  by_cases h3 : l = 3
  · rw [if_pos h3] at p2
    obtain ⟨w, s3, p3, e3⟩ := set3_run v p2 ev (a := gd.pos.lf3.val) (by omega) ((r2 _ (by decide)).trans h24)
    obtain ⟨t, k, hk, s4, hC⟩ := inc_run w p3 e3 ht hj
    rw [nb3, nb2, if_pos h3, if_neg (by omega)]
    exact ⟨t, _, by omega, ((s1.trans s2).trans s3).trans s4, hC⟩
  rw [if_neg h3] at p2
  have s3 : Steps signImage v 2 2 (t174.res.toState v) := m_steps 103 2 t174 (by decide) v p2 trivial
  have p3 : (t174.res.toState v).pc = if l = 2 then mP 105 else mP 111 := by
    simp only [Result.toState_pc, t174.res, E.eval, BinOp.eval, CmpOp.eval, v10]
    interval_cases l <;> decide
  have r3 := r2.trans (tr t174.res v rfl) (c := [.x10]) (fun _ h => h) (fun _ h => h)
  have m3 : ∀ a, (t174.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (m2 a)
  generalize t174.res.toState v = w at *
  have ew := h.frame (r3.mono (by decide)) fun a _ => m3 a
  rw [nb3, if_neg h3, nb2]
  by_cases h2 : l = 2
  · rw [if_pos h2] at p3 ⊢
    obtain ⟨x, s4, p4, e4⟩ := set2_run w p3 ew (a := gd.pos.lf3.val) (b := gd.pos.lf2.val) (by omega) (by omega) ((r3 _ (by decide)).trans h24) ((r3 _ (by decide)).trans h25)
    obtain ⟨t, k, hk, s5, hC⟩ := inc_run x p4 e4 ht hj
    exact ⟨t, _, by omega, (((s1.trans s2).trans s3).trans s4).trans s5, hC⟩
  · rw [if_neg h2] at p3 ⊢
    obtain ⟨t, k, hk, s5, hC⟩ := inc_run w p3 ew ht hj
    exact ⟨t, _, by omega, ((s1.trans s2).trans s3).trans s5, hC⟩

/-- A failed tree search stops the signer. -/
theorem fail4_run (s : MachineState) (hpc : s.pc = mP 96) (h10 : s.getReg .x10 = 4#64) : ∃ t, Steps signImage s 3 3 t ∧ t.pc = mP 119 := by
  have p1 : (t159.res.toState s).pc = mP 97 := by
    change (if (s.getReg .x10).slt 0#64 then mP 121 else mP 97) = _
    rw [h10]; rfl
  have s1 : Steps signImage s 1 1 (t159.res.toState s) := m_steps 96 1 t159 (by decide) s hpc trivial
  have u10 : (t159.res.toState s).getReg .x10 = 4#64 := h10
  generalize t159.res.toState s = u at *
  refine ⟨_, s1.trans (m_steps 97 2 t160 (by decide) u p1 trivial), ?_⟩
  simp only [Result.toState_pc, t160.res, E.eval, BinOp.eval, CmpOp.eval, u10]; decide

end ShrincsGolfCandidate.S2769.Machine.SgTop
