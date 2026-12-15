import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.SgTryLoop
import ShrincsGolfCandidate.Match.Machine.SparseSpec
import ShrincsGolfCandidate.Match.Machine.UOne
import ShrincsGolfCandidate.Match.Machine.FtsSignBase

set_option Elab.async false

/-! # Signing attempts under the hybrid VM -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.FtsSignP (hsrun hsbind hsdone)
open ShrincsGolfCandidate.S2769.Machine.Retry
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### Cold step helpers for `CODE_sg_start` (`0..92` and `131..201`) -/

private theorem cold_at (base n : Nat) (h : coldRangeBool (mP base) n = true) : ∀ i < n, ColdPC (mP (base + i)) := fun i hi => by
  have := coldRangeBool_spec h i hi
  rwa [show mP base + BitVec.ofNat 64 (4 * i) = mP (base + i) by
    unfold mP; rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega] at this

/-- `sg_start` words 75..78 are dead in PR 898's flow (word 74 jumps to the counter reset), so they are not cold. -/
theorem m_cold_lo : ∀ i < 93, (i < 75 ∨ 79 ≤ i) → ColdPC (mP i) := fun i hi hg => by
  rcases hg with h | h
  · have := cold_at 0 75 (by decide +kernel) i h
    rwa [Nat.zero_add] at this
  · have := cold_at 79 14 (by decide +kernel) (i - 79) (by omega)
    rwa [show 79 + (i - 79) = i by omega] at this

theorem m_cold_end : ∀ i < 7, ColdPC (mP (195 + i)) := cold_at 195 7 (by decide +kernel)

/-- Words 173..186 are dead in PR 898's flow, and 193..194 are the try-loop stubs. -/
private theorem m_cold_hi (k : Nat) (hlo : 131 ≤ k) (hhi : k < 202) (h1 : k ≠ 193) (h2 : k ≠ 194)
    (hg : k < 173 ∨ 187 ≤ k) : ColdPC (mP k) := by
  by_cases ha : k < 173
  · have := cold_at 131 42 (by decide +kernel) (k - 131) (by omega)
    rwa [show 131 + (k - 131) = k by omega] at this
  by_cases hb : k < 193
  · have := cold_at 187 6 (by decide +kernel) (k - 187) (by omega)
    rwa [show 187 + (k - 187) = k by omega] at this
  · have := m_cold_end (k - 195) (by omega)
    rwa [show 195 + (k - 195) = k by omega] at this

theorem m_steps_cold_lo (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r)
    (hin : i + n ≤ 93) (s : MachineState) (hpc : s.pc = mP i) (ho : r.obligsSafe s)
    (hgap : i + n ≤ 75 ∨ 79 ≤ i := by decide)
    (hcs : symRunConstSafe {} (mC i n) (mP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_sg_start i n (by have : CODE_sg_start.length = 202 := rfl; omega))
    (by have hlen : (mC i n).length = n := by have : CODE_sg_start.length = 202 := rfl; simp only [mC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by
          rw [mP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
          exact m_cold_lo (i + j) (by omega) (by omega))
    s hpc ho hcs

theorem m_steps_cold_hi (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r)
    (hlo : 131 ≤ i) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState) (hpc : s.pc = mP i)
    (ho : r.obligsSafe s)
    (hskip : i + n ≤ 173 ∨ (187 ≤ i ∧ i + n ≤ 193) ∨ 195 ≤ i := by decide)
    (hcs : symRunConstSafe {} (mC i n) (mP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_sg_start i n hin)
    (by have hlen : (mC i n).length = n := by simp only [mC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by
          rw [mP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
          exact m_cold_hi (i + j) (by omega) (by have : CODE_sg_start.length = 202 := rfl; omega) (by omega) (by omega) (by omega))
    s hpc ho hcs

private theorem bitSafeOK (i base : Nat) (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) :
    safeAccessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]
  exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))

/-! ### Cold lifts of `SignTopAtt` blocks (`prep`, `pre`, `set3`, `set2`, `inc`, `fail`) -/

theorem prep_run_cold (s : MachineState) (hpc : s.pc = mP 81) (msg : Message) (h : MsgInMem s msg) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = mP 93 ∧ BufAt t msg ∧
      RegsPreserved [.x5, .x6, .x10] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  refine ⟨_, m_steps_cold_lo 81 12 t81 (by decide) s hpc
    (by simp only [Result.obligsSafe, t81.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]), rfl,
    ⟨rfl, fun i hi => ?_, rfl⟩, SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · rw [← h i hi]; interval_cases i <;> rfl
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [t81.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0

theorem pre_run_cold (s : MachineState) (hpc : s.pc = mP 131) {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat}
    (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64)
    (hT : TopAt s t3) {a b : Nat} (ha : a < 412) (h12 : s.getReg .x12 = BitVec.ofNat 64 a) (h13 : s.getReg .x13 = BitVec.ofNat 64 b) :
    ∃ t k, k ≤ 23 ∧ ColdSteps s k k t ∧ t.pc = SG_PC_decode_hmsg_fields ∧ t.getReg .x1 = mP 156 ∧ t.getReg .x12 = BitVec.ofNat 64 a ∧
      t.getReg .x13 = BitVec.ofNat 64 b ∧ t.getReg .x24 = BitVec.ofNat 64 a ∧ t.getReg .x25 = BitVec.ofNat 64 b ∧ t.getMem ADDR_R97 = saltLo r0 trial ∧
      t.getMem (ADDR_R97 + 8#64) = saltHi r0 trial ∧ W2At t ADDR_CARRY (authTopStrip (topSib t3 a)).1 ∧ RegsPreserved bClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 : ColdSteps s 13 13 (t131.res.toState s) := m_steps_cold_hi 131 13 t131 (by decide) (by decide) s hpc
    (by simp only [Result.obligsSafe, t131.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have p1 : (t131.res.toState s).pc = if a / 256 = 0 then mP 144 else mP 147 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 147 else mP 144) = _
    rw [h12, bv_shr_ofNat_eq a 8 (by omega)]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show a / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved bClob s (t131.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1060, 0x1070)] s (t131.res.toState s) := SymState.memEqOutside s _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t131.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have w1 : (t131.res.toState s).getMem ADDR_R97 = saltLo r0 trial := by
    change s.getReg .x8 + s.getReg .x18 = _
    rw [h.x8, h.x18]; exact e1
  have w2 : (t131.res.toState s).getMem (ADDR_R97 + 8#64) = saltHi r0 trial := by rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  have q1 : (t131.res.toState s).getReg .x24 = BitVec.ofNat 64 a := h12
  have q2 : (t131.res.toState s).getReg .x25 = BitVec.ofNat 64 b := h13
  generalize t131.res.toState s = u at *
  have hx21 : u.getReg .x21 = 0x1380#64 := (r1 _ (by decide)).trans h.x21
  have hT' : TopAt u t3 := ⟨(m1 _ (by decide)).trans hT.1, (m1 _ (by decide)).trans hT.2.1, ⟨(m1 _ (by decide)).trans hT.2.2.1.1, (m1 _ (by decide)).trans hT.2.2.1.2⟩,
    ⟨(m1 _ (by decide)).trans hT.2.2.2.1, (m1 _ (by decide)).trans hT.2.2.2.2⟩⟩
  obtain ⟨v, k, hk, s2, p2, g6, g7, r2, m2⟩ : ∃ v k, k ≤ 3 ∧ ColdSteps u k k v ∧ v.pc = mP 149 ∧
      v.getReg .x6 = BitVec.ofNat 64 (authTopStrip (topSib t3 a)).1 ∧ v.getReg .x7 = BitVec.ofNat 64 ((authTopStrip (topSib t3 a)).1 / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7] u v ∧ ∀ x, v.getMem x = u.getMem x := by
    rw [topStrip t3 ha]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0] at p1 ⊢
      refine ⟨_, 3, le_rfl, m_steps_cold_hi 144 3 t144 (by decide) (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligsSafe, t144.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 32#64) = _
        rw [hx21]; exact hT'.2.2.2.1
      · change u.getMem (u.getReg .x21 + 40#64) = _
        rw [hx21]; exact hT'.2.2.2.2
    · rw [if_neg h0] at p1 ⊢
      refine ⟨_, 2, by decide, m_steps_cold_hi 147 2 t147 (by decide) (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligsSafe, t147.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 16#64) = _
        rw [hx21]; exact hT'.2.2.1.1
      · change u.getMem (u.getReg .x21 + 24#64) = _
        rw [hx21]; exact hT'.2.2.1.2
  have s3 : ColdSteps v 7 7 (t149.res.toState v) := m_steps_cold_hi 149 7 t149 (by decide) (by decide) v p2
    (by simp only [Result.obligsSafe, t149.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have m3 : MemEqOutside [(0x1090, 0x10a0)] v (t149.res.toState v) := SymState.memEqOutside v _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t149.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have r3 : RegsPreserved bClob v (t149.res.toState v) := SymState.regsPreserved rfl v _
  have q3 : v.getReg .x24 = BitVec.ofNat 64 a := (r2 _ (by decide)).trans q1
  have q4 : v.getReg .x25 = BitVec.ofNat 64 b := (r2 _ (by decide)).trans q2
  refine ⟨t149.res.toState v, _, ?_, (s1.trans s2).trans s3, rfl, rfl, q3, q4, q3, q4, ?_, ?_, ⟨g6, g7⟩, ?_, fun x hx => ?_⟩
  · omega
  · rw [m3 _ (by decide), m2, w1]
  · rw [m3 _ (by decide), m2, w2]
  · exact (r1.trans r2 (c := bClob) (by decide) (by decide)).trans r3 (fun _ h => h) (fun _ h => h)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [m3 x (by simpa using hx.2), m2, m1 x (by simpa using hx.1)]

theorem inc_run_cold (s : MachineState) (hpc : s.pc = mP 187) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < M_FTS) (hj : rej ≤ 25) :
    ∃ t k, k ≤ 17 ∧ ColdSteps s k k t ∧ Preserves s t ∧ Cont t seed msg t3 r0 trial rej b3 b2 := by
  have limit : M_FTS = 66000000 := rfl
  have e1 : s.getReg .x20 + 1#64 = BitVec.ofNat 64 (rej + 1) := by rw [h.rg.x20]; exact bv_ofNat_add ..
  have s1 : ColdSteps s 3 3 (t187.res.toState s) := m_steps_cold_hi 187 3 t187 (by decide) (by decide) s hpc trivial
  have p1 : (t187.res.toState s).pc = if rej + 1 > REJ_CAP then mP 195 else mP 190 := by
    change (if (25#64).ult (s.getReg .x20 + 1#64) then mP 195 else mP 190) = _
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
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS from Or.inl hc)]
    exact ⟨u, 3, by decide, s1, fun a _ => m1 a, p1⟩
  rw [if_neg hc] at p1
  have e2 : u.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [r1 _ (by decide), h.rg.x18]; exact bv_ofNat_add ..
  have s2 : ColdSteps u 2 2 (t190.res.toState u) := m_steps_cold_hi 190 2 t190 (by decide) (by decide) u p1 trivial
  have p2 : (t190.res.toState u).pc = if trial + 1 < M_FTS then mP 81 else mP 192 := by
    change (if (u.getReg .x18 + 1#64).ult (u.getReg .x19) then mP 81 else mP 192) = _
    rw [e2, r1 _ (by decide), h.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    by_cases h' : trial + 1 < M_FTS
    · rw [if_pos h', if_pos (decide_eq_true h')]
    · rw [if_neg h', if_neg (by rw [decide_eq_true_eq]; exact h')]
  have q18 : (t190.res.toState u).getReg .x18 = BitVec.ofNat 64 (trial + 1) := e2
  have r2 : RegsPreserved [.x18] u (t190.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (t190.res.toState u).getMem a = u.getMem a := fun a => rfl
  generalize t190.res.toState u = v at *
  by_cases h' : trial + 1 < M_FTS
  swap
  · rw [if_neg h'] at p2
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS from Or.inr h')]
    exact ⟨_, 6, by decide, (s1.trans s2).trans (m_steps_cold_hi 192 1 t192 (by decide) (by decide) v p2 trivial),
      fun a _ => (m2 a).trans (m1 a), rfl⟩
  rw [if_pos h'] at p2
  simp only [if_neg (show ¬ (rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS) from fun h => h.elim hc fun h => h h')]
  have m12 : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have fv := h.fx.frame fun a _ => m12 a
  obtain ⟨w, s3, p3, b3', r3, m3⟩ := prep_run_cold v p2 msg fv.ms
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have keep : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → w.getMem a = s.getMem a := fun a ha => by
    rw [m3 a (by unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m12]
  have reg : ∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10, Reg.x18, Reg.x20] → w.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r3 r (by simp [hr]), r2 r (by simp [hr]), r1 r (by simp [hr])]
  refine ⟨w, 17, le_rfl, (s1.trans s2).trans s3, fun a ha => (m3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (m12 a),
    p3, ⟨h.fx.frame fun a ha => keep a (Or.inl ha), h.m3.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)),
    h.m2.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)), ?_⟩, b3'⟩
  exact ⟨(reg _ (by decide)).trans h.rg.x2, (reg _ (by decide)).trans h.rg.x8, (reg _ (by decide)).trans h.rg.x9, (r3 _ (by decide)).trans q18, (reg _ (by decide)).trans h.rg.x19,
    (r3 _ (by decide)).trans ((r2 _ (by decide)).trans q20), (reg _ (by decide)).trans h.rg.x21, (reg _ (by decide)).trans h.rg.x22, (reg _ (by decide)).trans h.rg.x23⟩

/-! ### `strip_run_cold` (cold VM steps) -/

abbrev PC_SG_strip : BitVec 64 := 0x4524#64
theorem codeAt_SG_strip : CodeAt signImage PC_SG_strip CODE_SG_strip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 3401).take 7 = CODE_SG_strip := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 3401)

shrincs_block stripIn := symRun {} ((CODE_SG_strip.drop 0).take 4) (PC_SG_strip + BitVec.ofNat 64 (4*0)) 60
shrincs_block stripOut := symRun {} ((CODE_SG_strip.drop 4).take 3) (PC_SG_strip + BitVec.ofNat 64 (4*4)) 60

/-- The wrapper keeps the caller's return address in x17 across cold divmod. -/
theorem strip_run_cold (s : MachineState) (hp : s.pc = PC_SG_strip) {x : Nat} (hx : x < 2 ^ 128)
    (h0 : s.getReg .x10 = BitVec.ofNat 64 x) (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64))
    (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 655 ∧ cyc ≤ 667 ∧ ColdSteps s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (x / PK_R / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / PK_R / HMSG_T / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (x / PK_R % HMSG_T) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : ColdSteps s 4 7 (stripIn.res.toState s) :=
    symRun_cold_sound stripIn (CodeAt.sub codeAt_SG_strip 0 4 (by decide)) s hp trivial (hcold := by decide +kernel)
  have r : RegsPreserved callerClob s (stripIn.res.toState s) := SymState.regsPreserved rfl _ _
  have ra : (stripIn.res.toState s).getReg .x17 = s.getReg .x1 := by
    simp only [Result.toState_getReg, stripIn.res, RegFile.get, E.eval]
  have d : (stripIn.res.toState s).getReg .x12 = BitVec.ofNat 64 (5 * HMSG_T) := by
    simp only [Result.toState_getReg, stripIn.res, RegFile.get, E.eval, BinOp.eval, h2]; decide
  obtain ⟨t, k, cy, hk, hc, b, p, q0, q1, q2, g, m⟩ :=
    Sr.UO.divmod128_64_cold (stripIn.res.toState s) rfl _ _ (5 * HMSG_T) (by decide) (by decide) h0 h1 d
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by
    simp only [BitVec.toNat_ofNat]; omega] at q0 q1 q2
  have p' : t.pc = PC_SG_strip + BitVec.ofNat 64 (4*4) := p.trans (by change 0x4534#64 &&& ~~~1#64 = _; decide)
  have c : ColdSteps t 3 6 (stripOut.res.toState t) :=
    symRun_cold_sound stripOut (CodeAt.sub codeAt_SG_strip 4 3 (by decide)) t p' trivial (hcold := by decide +kernel)
  have f : RegsPreserved [.x5, .x12] t (stripOut.res.toState t) := SymState.regsPreserved rfl _ _
  have u : x / (5 * HMSG_T) = x / PK_R / HMSG_T := (Nat.div_div_eq_div_mul ..).symm
  have v : x % (5 * HMSG_T) / 5 = x / PK_R % HMSG_T := by unfold HMSG_T PK_R; omega
  rw [u] at q0 q1
  refine ⟨_, _, _, ?_, ?_, (a.trans b).trans c, ?_, (f _ (by decide)).trans (q0.trans (BitVec.eq_of_toNat_eq (by simp))),
    (f _ (by decide)).trans q1, ?_, (r.trans g (fun _ h => h) (by decide)).trans f (fun _ h => h) (by decide), m⟩
  · omega
  · omega
  · have eq := (g .x17 (by decide)).trans ra
    simp only [Result.toState_pc, stripOut.res, E.eval, BinOp.eval, eq]; rfl
  · rw [← v]
    simp only [Result.toState_getReg, stripOut.res, RegFile.get, E.eval, BinOp.eval, q2]
    exact rv64_divu_ofNat _ 5 (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide) (by decide)

/-! ### Frames & Attempt (Hybrid VM) -/

theorem _root_.ShrincsGolfCandidate.S2769.Machine.DigestInMem.frame {s t : MachineState} {gd : GoodDigest} (h : DigestInMem s gd)
    (hm : ∀ a : Word, 0x10e0 ≤ a.toNat ∧ a.toNat < 0x1120 ∨ 0x1400 ≤ a.toNat ∧ a.toNat < 0x1578 → t.getMem a = s.getMem a) : DigestInMem t gd := by
  have e : ∀ n k : Nat, n + k < 2 ^ 32 → 0x10e0 ≤ n + k ∧ n + k < 0x1120 ∨ 0x1400 ≤ n + k ∧ n + k < 0x1578 →
      t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun n k h1 h2 => by
    rw [bv_ofNat_add]; exact hm _ (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  exact ⟨(hm _ (by decide)).trans h.pos, fun l hl => (e 0x10e0 _ (by omega) (by omega)).trans (h.leaf l hl), (hm _ (by decide)).trans h.own0, (hm _ (by decide)).trans h.uLog,
    fun r hr => (e 0x1400 _ (by omega) (by omega)).trans (h.leaves r hr),
    fun r hr => (e 0x1480 _ (by omega) (by omega)).trans (h.owners r hr), fun r => (e 0x1500 _ (by omega) (by omega)).trans (h.words r)⟩

theorem dim_of {s : MachineState} {gd : GoodDigest} (h : DigMem s gd) : DigestInMem s gd := ⟨h.pos, h.leaf, h.own0, h.uLog, h.leaves, h.owners, h.words⟩

private theorem decode_cold_all : ∀ i < 102, ColdPC (SG_PC_decode_hmsg_fields + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (by decide +kernel)

private abbrev decClob := callerClob ++ [Reg.x3,Reg.x4]

private theorem Env.frameDecoded {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (hr : RegsPreserved (bClob ++ [Reg.x3,Reg.x4]) s t)
    (hm : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → t.getMem a = s.getMem a) : Env t seed msg t3 r0 trial rej b3 b2 where
  fx := h.fx.frame fun a ha => hm a (Or.inl ha)
  m3 := h.m3.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  m2 := h.m2.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  rg := ⟨(hr _ (by decide)).trans h.rg.x2, (hr _ (by decide)).trans h.rg.x8, (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18,
    (hr _ (by decide)).trans h.rg.x19, (hr _ (by decide)).trans h.rg.x20, (hr _ (by decide)).trans h.rg.x21, (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23⟩

shrincs_block sgDecStart := symRun {} (CODE_SG_decoder.take 2) SG_PC_decode_hmsg_fields 10

private theorem decodeSign (s : MachineState) (hpc : s.pc = SG_PC_decode_hmsg_fields)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 502 ∧ cyc ≤ 602 ∧ ColdSteps s k cyc t ∧ Ret s t decClob digestRange ∧ CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) := by
  have s1 : ColdSteps s 2 2 (sgDecStart.res.toState s) :=
    symRun_cold_sound sgDecStart (CodeAt.sub codeAt_SG_decode_hmsg_fields 0 2 (by decide)) s hpc trivial (hcold := by decide +kernel)
  set u := sgDecStart.res.toState s
  have r1 : RegsPreserved decClob s u := SymState.regsPreserved rfl s _
  have hc : CodeAt signImage (SG_PC_decode_hmsg_fields + 8#64) CodeW.Dig.M.CODE_decode_hmsg_fieldsI :=
    CodeAt.sub codeAt_SG_decode_hmsg_fields 2 99 (by decide)
  have hp : ∀ i < 99, ColdPC (SG_PC_decode_hmsg_fields + 8#64 + BitVec.ofNat 64 (4 * i)) := by
    intro i hi
    have h := decode_cold_all (2 + i) (by omega)
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h
  obtain ⟨v, k, y, hk, hy, s2, ⟨pv, rv, mv⟩, dv⟩ :=
    CodeW.Dig.M.InlineV.decodeHmsgFields_runI_psteps hc hp u rfl rfl rfl ans (goodEquiv60 gd) carry hout (hmt.keep fun _ _ _ => rfl) (decodeHMsg_some.1 hgd) ha2 ha3
  have s3 := PSteps.of_ret (P := ColdPC) codeAt_SG_decode_hmsg_fields 101 rfl v pv (by rw [pv]; exact decode_cold_all 101 (by decide))
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, ?_, ?_⟩, ?_⟩
  · omega
  · omega
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [rv .x1 (by decide)]
    rfl
  · exact r1.trans rv (fun _ h => h) (by decide)
  · exact fun a ha => mv a ha
  · exact ⟨dv.pos, dv.leaf, dv.own0, dv.uLog, dv.leaves, dv.owners, dv.words⟩

/-! ### One attempt (PR 898: `ht_sign` runs the whole attempt, pack included) -/

shrincs_block tEnter := symRun {} (mC 156 3) (mP 156) 60
shrincs_block tCheck := symRun {} (mC 159 1) (mP 159) 60
shrincs_block tRetry := symRun {} (mC 160 1) (mP 160) 60

/-- `nop; nop; jal ht_sign` (cold). -/
theorem enter_cold (s : MachineState) (p : s.pc = mP 156) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_ht_sign ∧ t.getReg .x1 = mP 159 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, m_steps_cold_hi 156 3 tEnter (by decide) (by decide) s p trivial, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

/-- The signature is in the buffer; the program goes to its exit. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 199 ∧ readBuffer t 80 S_BYTES = sig

theorem win_cold {s : MachineState} {sig : Sig} (p : s.pc = mP 159)
    (x : s.getReg .x10 = 1#64) (b : readBuffer s 80 S_BYTES = sig) :
    ∃ t, ColdSteps s 1 1 t ∧ Won t sig := by
  refine ⟨_, m_steps_cold_hi 159 1 tCheck (by decide) (by decide) s p trivial, ?_, b⟩
  simp only [Result.toState_pc, tCheck.res, E.eval, x]; rfl

theorem lose_cold {s : MachineState} (p : s.pc = mP 159) (x : s.getReg .x10 = 0#64) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = mP 187 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := m_steps_cold_hi 159 1 tCheck (by decide) (by decide) s p trivial
  have q : (tCheck.res.toState s).pc = mP 160 := by
    simp only [Result.toState_pc, tCheck.res, E.eval, x]; rfl
  exact ⟨_, a.trans (m_steps_cold_hi 160 1 tRetry (by decide) (by decide) _ q trivial),
    rfl, fun r => by cases r <;> rfl, fun _ => rfl⟩

theorem restart_cold {s t : MachineState} {seed : BitVec 128} {msg : Message}
    {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < M_FTS) (hj : rej ≤ 25)
    {c : PrefixCache} (ch : PrefixAt t (rej+1) c) (pc : t.pc = mP 159) (x : t.getReg .x10 = 0#64)
    (r : RegsPreserved callerClob s t) (m : ∀ a, Prot a.toNat → t.getMem a = s.getMem a) :
    ∃ v k, k ≤ 19 ∧ ColdSteps t k k v ∧ PrefixAt v (rej+1) c ∧
      Cont v seed msg t3 r0 trial rej c.bad3 c.bad2 := by
  obtain ⟨u, st, pu, reg, mem⟩ := lose_cold pc x
  have f := h.fx.frame m
  have e : Env u seed msg t3 r0 trial rej c.bad3 c.bad2 := by
    refine ⟨f.frame fun a _ => mem a, ?_, ?_, ?_⟩
    · exact (cacheFrame ch (t := u) (fun a _ => mem a)).b3
    · exact (cacheFrame ch (t := u) (fun a _ => mem a)).b2
    · obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h.rg
      constructor <;> rw [reg, r _ (by decide)] <;> assumption
  obtain ⟨v, k, hk, step, keep, q⟩ := inc_run_cold u pu e ht hj
  exact ⟨v, 2 + k, by omega, st.trans step, cacheFrame ch (fun a ha => (keep a ha).trans (mem a)), q⟩

/-- Steps and cycles of one attempt, beyond those of `ht_sign` (`K` own cycles, `B` blocks, `P` for the pack). -/
def ATT_S (K P B : Nat) : Nat := K + B + P + 16000
def ATT_C (K B : Nat) : Nat := K + 130 * B + 16500

def AttemptPost (K P B : Nat) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (trial rej : Nat) (t : MachineState) (r : PrefixCache ⊕ Sig) (c : ExecCost) : Prop :=
  match r with
  | .inl cache => c.cycles ≤ ATT_C K B ∧ PrefixAt t (rej+1) cache ∧
      Cont t seed msg t3 r0 trial rej cache.bad3 cache.bad2
  | .inr sig => c.cycles ≤ ATT_C K B + P ∧ Won t sig

set_option maxHeartbeats 1600000 in
theorem att_run {K P B : Nat} (HS : SparseHtSignSpecHyb K P B) (s : MachineState) (hpc : s.pc = mP 131)
    {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {cache : PrefixCache}
    (h : Env s seed msg t3 r0 trial rej cache.bad3 cache.bad2) (ch : PrefixAt s rej cache)
    (ht : trial < M_FTS) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) (free : cache.banned gd.pos = false) :
    HybRun s (signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial) gd cache)
      (ATT_S K P B) (AttemptPost K P B seed msg t3 r0 trial rej) := by
  have limit : M_FTS = 66000000 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hU : ADDR_UB = 0x4900 := rfl
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run_cold s hpc h.rg (by omega) h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeSign u1 p1 ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
    (h.fx.mt.keep fun n _ hn => m1 _ (by rw [bv_ofNat_toNat_of_lt hn]; omega)) hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  obtain ⟨u3, s3, p3, q3, r3, m3⟩ := enter_cold u2 (p2.trans (by decide))
  have R3 : RegsPreserved decClob u1 u3 := (r2.mono (c₂ := decClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej cache.bad3 cache.bad2 := h.frameDecoded (r1.trans R3 (by decide) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  have ch3 := cacheFrame ch (t := u3) (by intro a ha; rw [m3, m2 a (by omega), m1 a (by omega)])
  have w3 : W2At u3 ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 :=
    ⟨(M3 _ (by decide)).trans wc.1, (M3 _ (by decide)).trans wc.2⟩
  have H := HS u3 seed t3 gd (rAtM r0 trial) rej cache p3 e3.fx.ro e3.fx.tb d3 e3.fx.sd
    e3.fx.lv e3.fx.cache e3.fx.dp (by unfold StackSign StackMS MEMORY_BYTES; omega) (by omega)
    ((M3 _ (by decide)).trans w0) ((M3 _ (by decide)).trans w1) w3 e3.rg.x20 hj ch3 free
  refine hsrun (m := K + B + P + 29 * 19) ((s1.trans s2).trans s3) ?_ (by unfold ATT_S; omega)
  refine H.then_steps_var (M := 19) ?_
  rintro t r c ⟨⟨pt, rt, mt⟩, res⟩ _
  rw [q3] at pt
  cases r with
  | inl ch' =>
    obtain ⟨x, ct, hc⟩ := res
    have mem : ∀ a, Prot a.toNat → t.getMem a = u3.getMem a := by
      intro a ha
      have := (record_room (i := rej) hj).2.2.2.2.2.2
      apply mt
      simp only [stk, sp3, hA, hU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      unfold Prot at ha; omega
    obtain ⟨v, k, hk, st, c', q⟩ := restart_cold e3 ht hj ct (pt.trans (by decide)) x rt mem
    refine ⟨k, k, v, hk, st, fun hk' hc' hkle hcle c0 g1 g2 g3 g4 => ⟨?_, c', q⟩⟩
    obtain ⟨a, b⟩ := hc
    unfold ORACLE_QUERY_RISCV_CYCLES at a
    simp only [ExecCost.add, ATT_C]; omega
  | inr sig =>
    obtain ⟨x, b, hc⟩ := res
    obtain ⟨v, st, q⟩ := win_cold (pt.trans (by decide)) x b
    refine ⟨1, 1, v, by decide, st, fun hk' hc' hkle hcle c0 g1 g2 g3 g4 => ⟨?_, q⟩⟩
    obtain ⟨a, b⟩ := hc
    unfold ORACLE_QUERY_RISCV_CYCLES at a
    simp only [ExecCost.add, ATT_C]; omega

/-! ### The loop (Hybrid VM via `SgNatWrap.hyb_try_loop`) -/

abbrev LOOP_STEPS (S fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * (S + 250) + 250
abbrev LOOP_CYC (A P fuel rej : Nat) : Nat := fuel * 238 + (26 - rej) * (A + 238) + 238 + P

/-- Dynamic-budget bind for `HybRun`: when `c₁.steps` depends on the return value `a`, the
    continuation receives the remaining budget `M - c₁.steps` instead of a static worst-case sum. -/
private theorem hyb_bind_dyn {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ M : Nat} {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybRun g ideal₁ m₁ P₁) (hm₁ : m₁ ≤ M)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ →
      HybRun g1 (ideal₂ a) (M - c₁.steps) (fun u b c₂ => Q u b (c₁.add c₂))) :
    HybRun g (ideal₁ >>= ideal₂) M Q := by
  intro h hm fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ h hm fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro h1 a c₁ ⟨⟨g1, hm1, hp1⟩, hoa⟩ hst1
  apply h₂ g1 a c₁ hp1 hst1 h1 hm1 (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro h2 b c₂ ⟨⟨g2, hm2, hq⟩, hob⟩ hst2
  have hstep : fuel - c₁.steps - c₂.steps = fuel - (c₁.add c₂).steps := by simp [ExecCost.add]; omega
  rw [hstep]
  have hres := hcont h2 b (c₁.add c₂) ⟨⟨g2, hm2, hq⟩, hoa.bind hob⟩ (by simp [ExecCost.add]; omega)
  refine hres.conseq fun e r blks calls hR => ?_
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hR

/-- Where the loop stands with `fuel` digests left. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (fuel trial rej : Nat) (cache : PrefixCache) : Prop :=
  if fuel = 0 then s.pc = mP 195 else s.pc = mP 93 ∧ Env s seed msg t3 r0 trial rej cache.bad3 cache.bad2 ∧ BufAt s msg ∧ PrefixAt s rej cache

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 195
  | some sig => Won t sig

/-- `scanLoopS` stops only at a position that is not banned. -/
theorem scan_free (t3 : Scheme.Top) (msg : Message) (r0 : MRVal) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    ∀ fuel trial, Leaves (fun o : Option (Nat × Nat × BitVec 256 × GoodDigest) => ∀ tr f a gd, o = some (tr, f, a, gd) →
      (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = false)
      (SgNatWrap.scanLoopS t3 msg r0 b3 b2 fuel trial)
  | 0, _ => lv_pure (by intro _ _ _ _ h; cases h)
  | fuel + 1, trial => by
    unfold SgNatWrap.scanLoopS
    refine lv_bind (lv_true _) fun ans _ => ?_
    cases decodeHMsgTarget (tgt t3) ans with
    | none => exact scan_free t3 msg r0 b3 b2 fuel (trial + 1)
    | some gd =>
      dsimp only
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm]; exact scan_free t3 msg r0 b3 b2 fuel (trial + 1)
      · rw [if_neg hm]
        refine lv_pure ?_
        intro tr f a g e
        cases e
        simpa using hm

theorem hyb_inv' {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {I : α → Prop}
    (hr : HybRun s ideal m P) (hi : PathInv I ideal) : HybRun s ideal m (fun t a c => P t a c ∧ I a) :=
  fun h hm => ((hr h hm).inv hi).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hia⟩ _ => ⟨g', hm', hp, hia⟩

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts (Hybrid VM). -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {K P B : Nat} (HS : SparseHtSignSpecHyb K P B) :
    ∀ fuel trial rej cache s, trial + fuel = M_FTS → rej ≤ 25 →
      Head s seed msg t3 r0 fuel trial rej cache →
      HybRun s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej cache)
        (LOOP_STEPS (ATT_S K P B) fuel rej) (LoopPost (LOOP_CYC (ATT_C K B) P fuel rej)) := by
  have limit : M_FTS = 66000000 := rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro trial rej cache s hf hj hs
    by_cases hf0 : fuel = 0
    · subst hf0
      simp only [signLoopS]
      exact (HybRun.ret none).conseq (Nat.zero_le _) (by rintro _ _ c ⟨rfl, rfl, hc⟩ _; exact ⟨by rw [hc]; simp, hs⟩)
    have hfuel : fuel > 0 := Nat.pos_of_ne_zero hf0
    simp only [Head, if_neg hf0] at hs
    obtain ⟨hpc, h, hb, ch⟩ := hs
    rw [SgNatWrap.signLoopS_eq_scanLoopS]
    refine hyb_bind_dyn (hyb_inv' (SgNatWrap.hyb_try_loop s hfuel (by rw [hf]) hpc h hb) (scan_free t3 msg r0 _ _ fuel trial))
      (by simp only [LOOP_STEPS]; omega) ?_
    rintro t res c1 ⟨hres, hfree⟩ _
    cases res with
    | none =>
      obtain ⟨hp195, hc1⟩ := hres
      exact (HybRun.ret none).conseq (Nat.zero_le _) (by
        rintro _ _ c2 ⟨rfl, rfl, hc2⟩ _
        exact ⟨by rw [hc2]; simp only [ExecCost.add, LOOP_CYC]; omega, hp195⟩)
    | some quad =>
      rcases quad with ⟨trial', fuel', ans, gd⟩
      obtain ⟨htf', hflt, hp131, he', hb', ho', ⟨cr, hD'⟩, h12', h13', _, _, hmo, hc1, hcs1⟩ := hres
      have free : cache.banned gd.pos = false := hfree _ _ _ _ rfl
      have ch' : PrefixAt t rej cache := cacheFrame ch fun a ha => hmo a (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      have ht' : trial' < M_FTS := by omega
      have hsub_r : 26 - rej = 1 + (26 - (rej + 1)) := by omega
      have hstep_ok : ATT_S K P B + LOOP_STEPS (ATT_S K P B) fuel' (rej + 1) ≤ LOOP_STEPS (ATT_S K P B) fuel rej - c1.steps := by
        simp only [LOOP_STEPS] at *
        rw [hsub_r, Nat.add_mul, Nat.one_mul]
        omega
      refine hsbind (m₂ := LOOP_STEPS (ATT_S K P B) fuel' (rej + 1))
        (att_run HS t hp131 he' ch' ht' hj ans gd cr ho' hD' h12' h13' free) ?_ hstep_ok
      rintro u r c2 hr
      cases r with
      | inr sig =>
        obtain ⟨hc2, q⟩ := hr
        exact (HybRun.ret (some sig)).conseq (Nat.zero_le _) (by
          rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
          exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC] at hc1 hc2 ⊢
                    rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, q⟩)
      | inl c' =>
        obtain ⟨hc2, chc, hr⟩ := hr
        dsimp only
        unfold Cont at hr
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact (HybRun.ret none).conseq (Nat.zero_le _) (by
            rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
            exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC] at hc1 hc2 ⊢
                      rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
        rw [if_neg hR]
        refine (ih fuel' hflt (trial' + 1) (rej + 1) c' u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel' = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rw [if_neg (by omega)] at hr
            exact ⟨hr.1, hr.2.1, hr.2.2, chc⟩
        · rintro v o c' ⟨h1, h2⟩ _
          refine ⟨?_, h2⟩
          simp only [ExecCost.add, LOOP_CYC] at h1 hc1 hc2 ⊢
          rw [hsub_r, Nat.add_mul, Nat.one_mul]
          omega

end ShrincsGolfCandidate.S2769.Machine.SgTop
