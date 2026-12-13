import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.UOne

/-! # The whole run of sign under the Hybrid VM v2.5d (`emuSignImage`, `13,549 B`) -/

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
open ShrincsGolfCandidate.S2769.Machine.Pre0P (PRE_CYC_HYB Pre0SpecHyb)
open ShrincsGolfCandidate.S2769.Machine.HtS (hsrun hsbind hsdone hyb_inv)
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### Cold step helpers for `CODE_sg_start` (`0..92` and `131..201`) -/

private theorem m_cold_lo : ∀ i < 93, ColdPC (mP i) :=
  coldRangeBool_spec (pc := 0x1000#64) (n := 93) (by decide +kernel)

private theorem m_cold_mid : ∀ i < 62, ColdPC (mP (131 + i)) := fun i hi => by
  have h : ColdPC ((0x120c#64 : Word) + BitVec.ofNat 64 (4 * i)) :=
    coldRangeBool_spec (pc := 0x120c#64) (n := 62) (by decide +kernel) i hi
  rwa [show (0x120c#64 : Word) + BitVec.ofNat 64 (4 * i) = mP (131 + i) by
    unfold mP
    rw [show (0x120c#64 : Word) = 0x1000#64 + BitVec.ofNat 64 (4 * 131) by decide,
      BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega] at h

private theorem m_cold_end : ∀ i < 7, ColdPC (mP (195 + i)) := fun i hi => by
  have h : ColdPC ((0x130c#64 : Word) + BitVec.ofNat 64 (4 * i)) :=
    coldRangeBool_spec (pc := 0x130c#64) (n := 7) (by decide +kernel) i hi
  rwa [show (0x130c#64 : Word) + BitVec.ofNat 64 (4 * i) = mP (195 + i) by
    unfold mP
    rw [show (0x130c#64 : Word) = 0x1000#64 + BitVec.ofNat 64 (4 * 195) by decide,
      BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega] at h

private theorem m_cold_hi (k : Nat) (hlo : 131 ≤ k) (hhi : k < 202) (h1 : k ≠ 193) (h2 : k ≠ 194) : ColdPC (mP k) := by
  by_cases hlt : k < 193
  · have := m_cold_mid (k - 131) (by omega)
    rwa [show 131 + (k - 131) = k by omega] at this
  · have := m_cold_end (k - 195) (by omega)
    rwa [show 195 + (k - 195) = k by omega] at this

theorem m_steps_cold_lo (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r)
    (hin : i + n ≤ 93) (s : MachineState) (hpc : s.pc = mP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (mC i n) (mP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_sg_start i n (by have : CODE_sg_start.length = 202 := rfl; omega))
    (by have hlen : (mC i n).length = n := by have : CODE_sg_start.length = 202 := rfl; simp only [mC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by
          rw [mP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
          exact m_cold_lo (i + j) (by omega))
    s hpc ho hcs

theorem m_steps_cold_hi (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r)
    (hlo : 131 ≤ i) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState) (hpc : s.pc = mP i)
    (ho : r.obligsSafe s)
    (hskip : i + n ≤ 193 ∨ 195 ≤ i := by decide)
    (hcs : symRunConstSafe {} (mC i n) (mP i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_sg_start i n hin)
    (by have hlen : (mC i n).length = n := by simp only [mC, List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by
          rw [mP, BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
          exact m_cold_hi (i + j) (by omega) (by have : CODE_sg_start.length = 202 := rfl; omega) (by omega) (by omega))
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

theorem set3_run_cold (s : MachineState) (hpc : s.pc = mP 164) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) {a : Nat} (ha : a < 512) (h24 : s.getReg .x24 = BitVec.ofNat 64 a) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = mP 187 ∧ Env t seed msg t3 r0 trial rej (a :: b3) b2 := by
  have hA : (s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000 = BitVec.ofNat 64 (0x60000 + 8 * (a / 64)) := by rw [h24, bitA a _ (by omega)]
  have hm : ∀ x, (t164.res.toState s).getMem x = if x = (s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000 then
      s.getMem ((s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000) ||| 1#64 <<< ((s.getReg .x24).toNat % 64) else s.getMem x := fun x => rfl
  rw [hA, h24] at hm
  refine ⟨_, m_steps_cold_hi 164 10 t164 (by decide) (by decide) s hpc ?_, rfl, env_bits h (SymState.regsPreserved rfl s _) (fun x hx => ?_) (h.m3.set ha (by decide) ?_ (fun x hx => ?_) fun j hj => ?_)
    (h.m2.frame (by decide) fun x h1 h2 => ?_)⟩
  · change safeAccessValid ((s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000) 8 = true
    rw [h24]; exact bitSafeOK a _ (by omega) (by decide) (by decide)
  · rw [hm, if_neg (not_prot (by omega) (by omega) hx)]
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg hx]
  · rw [f3, f3, List.contains_cons, Bool.or_comm]; rfl
  · rw [hm, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega

theorem set2_run_cold (s : MachineState) (hpc : s.pc = mP 176) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) {a b : Nat} (ha : a < 512) (hb : b < 512) (h24 : s.getReg .x24 = BitVec.ofNat 64 a)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 b) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = mP 187 ∧ Env t seed msg t3 r0 trial rej b3 ((a, b) :: b2) := by
  have hI : s.getReg .x24 <<< 9 ||| s.getReg .x25 = BitVec.ofNat 64 (a * 512 + b) := by rw [h24, h25, idx2 ha hb]
  have hA : ((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000 = BitVec.ofNat 64 (0x61000 + 8 * ((a * 512 + b) / 64)) := by rw [hI, bitA _ _ (by omega)]
  have hm : ∀ x, (t176.res.toState s).getMem x = if x = ((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000 then
      s.getMem (((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000) ||| 1#64 <<< ((s.getReg .x24 <<< 9 ||| s.getReg .x25).toNat % 64) else s.getMem x :=
    fun x => rfl
  rw [hA, hI] at hm
  refine ⟨_, m_steps_cold_hi 176 11 t176 (by decide) (by decide) s hpc ?_, rfl, env_bits h (SymState.regsPreserved rfl s _) (fun x hx => ?_) (h.m3.frame (by decide) fun x h1 h2 => ?_)
    (h.m2.set (i := a * 512 + b) (by omega) (by decide) ?_ (fun x hx => ?_) fun j hj => ?_)⟩
  · change safeAccessValid (((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000) 8 = true
    rw [hI]; exact bitSafeOK _ _ (by omega) (by decide) (by decide)
  · rw [hm, if_neg (not_prot (by omega) (by omega) hx)]
  · rw [hm, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg hx]
  · rw [f2, f2, List.contains_cons, Bool.or_comm]; congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]; omega

theorem inc_run_cold (s : MachineState) (hpc : s.pc = mP 187) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) :
    ∃ t k, k ≤ 17 ∧ ColdSteps s k k t ∧ Cont t seed msg t3 r0 trial rej b3 b2 := by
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
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 from Or.inl hc)]
    exact ⟨u, 3, by decide, s1, p1⟩
  rw [if_neg hc] at p1
  have e2 : u.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [r1 _ (by decide), h.rg.x18]; exact bv_ofNat_add ..
  have s2 : ColdSteps u 2 2 (t190.res.toState u) := m_steps_cold_hi 190 2 t190 (by decide) (by decide) u p1 trivial
  have p2 : (t190.res.toState u).pc = if trial + 1 < 2 ^ 26 then mP 81 else mP 192 := by
    change (if (u.getReg .x18 + 1#64).ult (u.getReg .x19) then mP 81 else mP 192) = _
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
    exact ⟨_, 6, by decide, (s1.trans s2).trans (m_steps_cold_hi 192 1 t192 (by decide) (by decide) v p2 trivial), rfl⟩
  rw [if_pos h'] at p2
  simp only [if_neg (show ¬ (rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26) from fun h => h.elim hc fun h => h h')]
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
  refine ⟨w, 17, le_rfl, (s1.trans s2).trans s3, p3, ⟨h.fx.frame fun a ha => keep a (Or.inl ha), h.m3.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)),
    h.m2.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)), ?_⟩, b3'⟩
  exact ⟨(reg _ (by decide)).trans h.rg.x2, (reg _ (by decide)).trans h.rg.x8, (reg _ (by decide)).trans h.rg.x9, (r3 _ (by decide)).trans q18, (reg _ (by decide)).trans h.rg.x19,
    (r3 _ (by decide)).trans ((r2 _ (by decide)).trans q20), (reg _ (by decide)).trans h.rg.x21, (reg _ (by decide)).trans h.rg.x22, (reg _ (by decide)).trans h.rg.x23⟩

theorem fail_run_cold (s : MachineState) (hpc : s.pc = mP 159) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (gd : GoodDigest) {l : Nat} (hl : l < 4)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h24 : s.getReg .x24 = BitVec.ofNat 64 gd.pos.lf3.val) (h25 : s.getReg .x25 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 42 ∧ ColdSteps s k k t ∧ Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2) := by
  have hp : gd.pos.lf0.val < 512 ∧ gd.pos.lf1.val < 992 ∧ gd.pos.lf2.val < 512 ∧ gd.pos.lf3.val < 412 := ⟨gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt⟩
  have tr : ∀ (r : Result) (v : MachineState), regFilePreserved [.x5] r.st.regs = true → RegsPreserved [.x5] v (r.toState v) := fun r v h => SymState.regsPreserved h v _
  have s1 : ColdSteps s 1 1 (t159.res.toState s) := m_steps_cold_hi 159 1 t159 (by decide) (by decide) s hpc trivial
  have p1 : (t159.res.toState s).pc = mP 160 := by
    change (if (s.getReg .x10).slt 0#64 then mP 198 else mP 160) = _
    rw [h10]; interval_cases l <;> rfl
  have r1 := tr t159.res s rfl
  have m1 : ∀ a, (t159.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t159.res.toState s = u at *
  have s1' : ColdSteps u 2 2 (t160.res.toState u) := m_steps_cold_hi 160 2 t160 (by decide) (by decide) u p1 trivial
  replace p1 : (t160.res.toState u).pc = mP 162 := by
    change (if u.getReg .x10 == 4#64 then mP 195 else mP 162) = _
    rw [r1 _ (by decide), h10]; interval_cases l <;> rfl
  replace r1 := r1.trans (tr t160.res u rfl) (c := [.x5]) (fun _ h => h) (fun _ h => h)
  replace m1 : ∀ a, (t160.res.toState u).getMem a = s.getMem a := fun a => m1 a
  replace s1 := s1.trans s1'
  clear s1'
  generalize t160.res.toState u = u at *
  have s2 : ColdSteps u 2 2 (t162.res.toState u) := m_steps_cold_hi 162 2 t162 (by decide) (by decide) u p1 trivial
  have p2 : (t162.res.toState u).pc = if l = 3 then mP 164 else mP 174 := by
    change (if u.getReg .x10 != 3#64 then mP 174 else mP 164) = _
    rw [r1 _ (by decide), h10]; interval_cases l <;> rfl
  have r2 := r1.trans (tr t162.res u rfl) (c := [.x5]) (fun _ h => h) (fun _ h => h)
  have m2 : ∀ a, (t162.res.toState u).getMem a = s.getMem a := fun a => m1 a
  generalize t162.res.toState u = v at *
  have ev := h.frame (r2.mono (by decide)) fun a _ => m2 a
  by_cases h3 : l = 3
  · rw [if_pos h3] at p2
    obtain ⟨w, s3, p3, e3⟩ := set3_run_cold v p2 ev (a := gd.pos.lf3.val) (by omega) ((r2 _ (by decide)).trans h24)
    obtain ⟨t, k, hk, s4, hC⟩ := inc_run_cold w p3 e3 ht hj
    rw [nb3, nb2, if_pos h3, if_neg (by omega)]
    exact ⟨t, _, by omega, ((s1.trans s2).trans s3).trans s4, hC⟩
  rw [if_neg h3] at p2
  have s3 : ColdSteps v 2 2 (t174.res.toState v) := m_steps_cold_hi 174 2 t174 (by decide) (by decide) v p2 trivial
  have p3 : (t174.res.toState v).pc = if l = 2 then mP 176 else mP 187 := by
    change (if v.getReg .x10 != 2#64 then mP 187 else mP 176) = _
    rw [r2 _ (by decide), h10]; interval_cases l <;> rfl
  have r3 := r2.trans (tr t174.res v rfl) (c := [.x5]) (fun _ h => h) (fun _ h => h)
  have m3 : ∀ a, (t174.res.toState v).getMem a = s.getMem a := fun a => m2 a
  generalize t174.res.toState v = w at *
  have ew := h.frame (r3.mono (by decide)) fun a _ => m3 a
  rw [nb3, if_neg h3, nb2]
  by_cases h2 : l = 2
  · rw [if_pos h2] at p3 ⊢
    obtain ⟨x, s4, p4, e4⟩ := set2_run_cold w p3 ew (a := gd.pos.lf3.val) (b := gd.pos.lf2.val) (by omega) (by omega) ((r3 _ (by decide)).trans h24) ((r3 _ (by decide)).trans h25)
    obtain ⟨t, k, hk, s5, hC⟩ := inc_run_cold x p4 e4 ht hj
    exact ⟨t, _, by omega, (((s1.trans s2).trans s3).trans s4).trans s5, hC⟩
  · rw [if_neg h2] at p3 ⊢
    obtain ⟨t, k, hk, s5, hC⟩ := inc_run_cold w p3 ew ht hj
    exact ⟨t, _, by omega, ((s1.trans s2).trans s3).trans s5, hC⟩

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

/-- Ready for `pack_sig`. -/
def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 198 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ RodataAt t ∧ ∃ p nds gd, Encodable p ∧ (∀ x ∈ nds, InMerkle x) ∧
  (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) ∧ p.stream = streamOf gd.pos nds ∧ PackMem t p nds ∧ DigestInMem t gd ∧ sig = encodeSig p

def ATT_STEPS : Nat := (PRE_CYC_HYB + 90000000 + msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4) + (PRE_BL + BG_BL) + (HS_CYC + HS_BL) + 20000
def ATT_CYC : Nat := 130 * (PRE_BL + BG_BL) + (PRE_CYC_HYB + 90000000 + msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4) + 130 * HS_BL + HS_CYC + 20000

shrincs_block t157 := symRun {} (mC 157 1) (mP 157) 60

private theorem decode_cold_all : ∀ i < 119, ColdPC (SG_PC_decode_hmsg_fields + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (by decide +kernel)

theorem att_run (P0 : Pre0SpecHyb) (HS : SparseHtSignSpecHyb) (s : MachineState) (hpc : s.pc = mP 131) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr)) (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    HybRun s (signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial) gd) ATT_STEPS (fun t r c => c.cycles ≤ ATT_CYC ∧
      match r with
      | .inl l => if 3 < l then t.pc = mP 195 else Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2)
      | .inr sig => Won t sig) := by
  unfold Pre0SpecHyb at P0
  unfold SparseHtSignSpecHyb at HS
  unfold ATT_STEPS ATT_CYC
  generalize msCyc 4 = X1 at *
  generalize MS_CB_EXTRA = X2 at *
  generalize PC_NAT * mTop 4 = X4 at *
  generalize PRE_CYC_HYB = X5 at *
  generalize PRE_BL = X6 at *
  generalize BG_BL = X7 at *
  generalize HS_CYC = B at *
  generalize HS_BL = B2 at *
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hU : ADDR_UB = 0x4900 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have hu := uLog_le gd.pos
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run_cold s hpc h.rg (by omega) h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_spec_psteps codeAt_SG_decode_hmsg_fields decode_cold_all u1 p1 ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
    (h.fx.mt.keep fun n _ hn => m1 _ (by rw [bv_ofNat_toNat_of_lt hn]; omega)) hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  have s3 : ColdSteps u2 1 1 (t156.res.toState u2) := m_steps_cold_hi 156 1 t156 (by decide) (by decide) u2 (p2.trans (by decide)) trivial
  have p3 : (t156.res.toState u2).pc = SG_PC_hs_pre0 := rfl
  have q3 : (t156.res.toState u2).getReg .x1 = mP 157 := rfl
  have r3 : RegsPreserved [.x1] u2 (t156.res.toState u2) := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, (t156.res.toState u2).getMem a = u2.getMem a := fun a => rfl
  generalize t156.res.toState u2 = u3 at *
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej b3 b2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  rw [signAttemptS_eq]
  refine hsrun ((s1.trans s2).trans s3) (m := (X5 + 90000000 + X1 + X2 + X4 + (X6 + X7)) + (B + B2 + 1500)) ?_ (by omega)
  refine hsbind (hyb_inv (P0 u3 seed t3 gd p3 e3.fx.ro e3.fx.tb d3 e3.fx.sd e3.fx.dp (by unfold StackMS MEMORY_BYTES; omega) (by omega) (by omega)) (pre0_in seed t3 gd))
    (m₂ := B + B2 + 1500) ?_ le_rfl
  rintro u4 ⟨s0, of⟩ c4 ⟨⟨⟨p4, r4, m4⟩, hc4, hlf, hin, hN, hC, hof⟩, fine⟩
  simp only [MemEqOutside, stk, sp3, hB, hA, hU, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m4
  rw [q3] at p4
  replace p4 : u4.pc = mP 157 := p4.trans (by decide)
  have s5 : ColdSteps u4 1 1 (t157.res.toState u4) := m_steps_cold_hi 157 1 t157 (by decide) (by decide) u4 p4 trivial
  have p5 : (t157.res.toState u4).pc = if u4.getReg .x16 == 0#64 then mP 187 else mP 158 := rfl
  have e4 : Env u4 seed msg t3 r0 trial rej b3 b2 := e3.frame (r4.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m4 a (by omega)]
  cases of with
  | none =>
    dsimp only at hof ⊢
    rw [hof] at p5
    have r5 : RegsPreserved [.x1] u4 (t157.res.toState u4) := SymState.regsPreserved rfl u4 _
    have e5 : Env (t157.res.toState u4) seed msg t3 r0 trial rej b3 b2 := e4.frame (r5.mono (by decide)) fun a _ => rfl
    obtain ⟨t, k, hk, s6, hC6⟩ := inc_run_cold _ p5 e5 ht hj
    refine hsdone (s5.trans s6) (fun c6 _ hc6c _ _ c0 _ hc0c _ _ => ⟨?_, ?_⟩) (by omega)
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
  replace p5 : (t157.res.toState u4).pc = mP 158 := p5
  have s5' : ColdSteps u4 2 2 (t158.res.toState (t157.res.toState u4)) := s5.trans (m_steps_cold_hi 158 1 t158 (by decide) (by decide) _ p5 trivial)
  clear s5
  have q5 : (t158.res.toState (t157.res.toState u4)).getReg .x1 = mP 159 := rfl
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
  refine hsrun s5' (m := B + B2 + 1300) ?_ (by omega)
  refine hsbind (hyb_inv (HS u5 seed t3 gd s0 d0 f.top p5 e5.fx.ro e5.fx.tb d5 e5.fx.sd e5.fx.lv e5.fx.cache e5.fx.dp (by unfold StackMS MEMORY_BYTES; omega) (by omega) (by omega)
      hlf hin hN5 (coef_eq m5 hC) wd5 fine.2 nL5 nR5 iL iR)
    (layers60_in again_fit seed t3 e5.fx.lv.leaves.lt e5.fx.lv.pair.fit e5.fx.cache.range gd.pos s0 d0 f.top ⟨hin, hlf⟩)) (m₂ := 1300) ?_ (by omega)
  rintro u6 r c6 ⟨⟨⟨p6, r6, m6⟩, hc6, hr⟩, fineL⟩
  simp only [MemEqOutside, stk, sp5, hB, hA, hU, slotA, mnodeA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m6
  rw [q5] at p6
  have e6 : Env u6 seed msg t3 r0 trial rej b3 b2 := e5.frame (r6.mono (by decide)) fun a ha => by unfold Prot at ha; rw [m6 a (by omega)]
  have R6 := R3.trans (R5.trans r6 (c := callerClob) (fun _ h => h) (fun _ h => h)) (c := callerClob) (fun _ h => h) (fun _ h => h)
  have cyc : ∀ c0 c5 c7 : ExecCost, c0.cycles ≤ 30 * (k1 + k2 + 1) → c5.cycles ≤ 60 → c7.cycles ≤ 30 * 42 →
      (c0.add (c4.add (c5.add (c6.add c7)))).cycles ≤ 130 * (X6 + X7) + (X5 + 90000000 + X1 + X2 + X4) + 130 * B2 + B + 20000 := fun c0 c5 c7 h0c h5c h7c => by
    obtain ⟨h1, h2⟩ := hc4; obtain ⟨h3, h4⟩ := hc6
    unfold ORACLE_QUERY_RISCV_CYCLES at h1 h3
    simp only [ExecCost.add]; omega
  cases r with
  | inl l =>
    obtain ⟨hl, h10⟩ := hr
    obtain ⟨t, k, hk, s7, hC⟩ := fail_run_cold u6 (p6.trans (by decide)) e6 ht hj gd hl h10 ((R6 _ (by decide)).trans v24) ((R6 _ (by decide)).trans v25)
    exact hsdone s7 (fun c7 _ hc7c _ _ c5 _ hc5c _ _ c0 _ hc0c _ _ =>
      ⟨cyc c0 c5 c7 hc0c hc5c (by omega), by dsimp only; rw [if_neg (by omega)]; exact hC⟩) (by omega)
  | inr os =>
    obtain ⟨h10, h4, hL⟩ := hr
    have s7 : ColdSteps u6 1 1 (t159.res.toState u6) := m_steps_cold_hi 159 1 t159 (by decide) (by decide) u6 (p6.trans (by decide)) trivial
    have p7 : (t159.res.toState u6).pc = mP 198 := by
      change (if (u6.getReg .x10).slt 0#64 then mP 198 else mP 160) = _
      rw [h10]; rfl
    have os' : ∀ l < 4, os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩) = os.getD l ⟨0, 0, [], [], (0, 0)⟩ := fun l hl => by
      rw [← List.getElem_eq_getD (h := by omega), ← List.getElem_eq_getD (h := by omega)]
    have fl : ∀ l < 4, Fine t3 gd.pos l (os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) := fun l hl => by
      rw [os' l hl]; exact fineL os rfl l hl
    have hL7 : ∀ l < 4, LayerInMem (t159.res.toState u6) gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩) := fun l hl =>
      ⟨(hL l hl).ctr, (hL l hl).nonce, (hL l hl).rem, (hL l hl).chains, (hL l hl).path⟩
    have m7 : ∀ a, (t159.res.toState u6).getMem a = u6.getMem a := fun a => rfl
    have x7 : (t159.res.toState u6).getReg .x2 = u6.getReg .x2 := rfl
    generalize t159.res.toState u6 = u7 at *
    have e7 := e6.fx.frame fun a _ => m7 a
    have k6 : ∀ a : Word, a.toNat < 0x25e0 ∧ 0x2000 ≤ a.toNat ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 ∨ 0x1a40 ≤ a.toNat ∧ a.toNat < 0x1a48 ∨
        0x30a0 ≤ a.toNat ∧ a.toNat < 0x30a0 + 32 * gd.pos.uLog → u7.getMem a = u4.getMem a := fun a ha => by rw [m7, m6 a (by omega), m5]
    have k5 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070 ∨ 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0 → u7.getMem a = u1.getMem a := fun a ha => by
      rw [m7, m6 a (by omega), M5 a (by omega)]
    refine hsdone s7 (fun c7 _ hc7c _ _ c5 _ hc5c _ _ c0 _ hc0c _ _ =>
      ⟨cyc c0 c5 c7 hc0c hc5c (by omega), p7, x7.trans e6.rg.x2, e7.ro, _, _, gd, sig_encodable _ fine.1 fl, sent_in fine.1 fl, fun j => congrFun (Corr.out_hi ..) j, Corr.out_stream .., ?_,
        d5.frame fun a ha => by rw [m7, m6 a (by omega)], rfl⟩) (by decide)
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

/-! ### The loop (Hybrid VM via `SgNatWrap.hyb_try_loop`) -/

abbrev ATT_S : Nat := 992505998
abbrev ATT_C : Nat := 1940930510
theorem att_num : ATT_STEPS = ATT_S ∧ ATT_CYC = ATT_C := by decide +kernel

abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * (ATT_S + 250) + 250
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 238 + (26 - rej) * (ATT_C + 238) + 238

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
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if fuel = 0 then s.pc = mP 195 else s.pc = mP 93 ∧ Env s seed msg t3 r0 trial rej b3 b2 ∧ BufAt s msg

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 195
  | some sig => Won t sig

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts (Hybrid VM). -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} (P0 : Pre0SpecHyb) (HS : SparseHtSignSpecHyb) :
    ∀ fuel trial rej b3 b2 s, trial + fuel = 2 ^ 26 → rej ≤ 25 →
      Head s seed msg t3 r0 fuel trial rej b3 b2 →
      HybRun s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro trial rej b3 b2 s hf hj hs
    by_cases hf0 : fuel = 0
    · subst hf0
      simp only [signLoopS]
      exact (HybRun.ret none).conseq (Nat.zero_le _) (by rintro _ _ c ⟨rfl, rfl, hc⟩ _; exact ⟨by rw [hc]; simp, hs⟩)
    have hfuel : fuel > 0 := Nat.pos_of_ne_zero hf0
    simp only [Head, if_neg hf0] at hs
    obtain ⟨hpc, h, hb⟩ := hs
    rw [signLoopS_eq_scanLoopS]
    refine hyb_bind_dyn (hyb_try_loop s hfuel hf hpc h hb) (by simp only [LOOP_STEPS]; omega) ?_
    rintro t res c1 hres _
    cases res with
    | none =>
      obtain ⟨hp195, hc1⟩ := hres
      exact (HybRun.ret none).conseq (Nat.zero_le _) (by
        rintro _ _ c2 ⟨rfl, rfl, hc2⟩ _
        exact ⟨by rw [hc2]; simp only [ExecCost.add, LOOP_CYC]; omega, hp195⟩)
    | some quad =>
      rcases quad with ⟨trial', fuel', ans, gd⟩
      obtain ⟨htf', hflt, hp131, he', hb', ho', ⟨cr, hD'⟩, h12', h13', _, _, hc1, hcs1⟩ := hres
      have ht' : trial' < 2 ^ 26 := by omega
      have hsub_r : 26 - rej = 1 + (26 - (rej + 1)) := by omega
      have hstep_ok : ATT_S + LOOP_STEPS fuel' (rej + 1) ≤ LOOP_STEPS fuel rej - c1.steps := by
        simp only [LOOP_STEPS] at *
        rw [hsub_r, Nat.add_mul, Nat.one_mul]
        omega
      refine hsbind (m₂ := LOOP_STEPS fuel' (rej + 1))
        (att_num.1 ▸ att_num.2 ▸ att_run P0 HS t hp131 he' ht' hj ans gd cr ho' hD' h12' h13') ?_ hstep_ok
      rintro u r c2 ⟨hc2, hr⟩
      cases r with
      | inr sig =>
        exact (HybRun.ret (some sig)).conseq (Nat.zero_le _) (by
          rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
          exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc1 hc2 ⊢
                    rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
      | inl l =>
        dsimp only at hr ⊢
        by_cases hl : 3 < l
        · rw [if_pos hl] at hr ⊢
          exact (HybRun.ret none).conseq (Nat.zero_le _) (by
            rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
            exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc1 hc2 ⊢
                      rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
        rw [if_neg hl] at hr ⊢
        unfold Cont at hr
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact (HybRun.ret none).conseq (Nat.zero_le _) (by
            rintro _ _ c3 ⟨rfl, rfl, hc3⟩ _
            exact ⟨by rw [hc3]; simp only [ExecCost.add, LOOP_CYC, ATT_C] at hc1 hc2 ⊢
                      rw [hsub_r, Nat.add_mul, Nat.one_mul]; omega, hr⟩)
        rw [if_neg hR]
        refine (ih fuel' hflt (trial' + 1) (rej + 1) _ _ u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel' = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rwa [if_neg (by omega)] at hr
        · rintro v o c' ⟨h1, h2⟩ _
          refine ⟨?_, h2⟩
          simp only [ExecCost.add, LOOP_CYC, ATT_C] at h1 hc1 hc2 ⊢
          rw [hsub_r, Nat.add_mul, Nat.one_mul]
          omega

/-! ### `mid_run_cold` and `salt0_run_hyb` -/

shrincs_block t0 := symRun {} (mC 1 9) (mP 1) 60
shrincs_block t10 := symRun {} (mC 10 1) (mP 10) 60
shrincs_block t11 := symRun {} (mC 11 14) (mP 11) 60
shrincs_block t25 := symRun {} (mC 25 3) (mP 25) 60
shrincs_block t28 := symRun {} (mC 28 8) (mP 28) 60
shrincs_block t36 := symRun {} (mC 36 8) (mP 36) 60
shrincs_block t44 := symRun {} (mC 44 5) (mP 44) 60
shrincs_block t49 := symRun {} (mC 49 20) (mP 49) 60
shrincs_block t70 := symRun {} (mC 70 11) (mP 70) 60

/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} (h : InMerkle nd) : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h : nd.toNat < 135 * 2 ^ 120 := h
  have e0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by simp [nodeLo0, BitVec.extractLsb'_toNat]
  have e1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e0, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show nd.toNat / 2 ^ 64 * 2 ^ 45 % 2 ^ 64 = 2 ^ 45 * (nd.toNat / 2 ^ 64 % 2 ^ 19) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

theorem VTAt.val {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1
theorem pair_val {t : Tr} {p : VT × VT} (h : FitPair t p) : InMerkle p.1.val ∧ InMerkle p.2.val := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨vl _ _ h.1, vl _ _ h.2⟩
def rawTop (t3 : Scheme.Top) (i : Nat) : Nat :=
  (if i = 0 then t3.pair.1 else t3.pair.2).val.toNat / 2 ^ mBit 3 1

theorem rawTop_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : rawTop t3 i < 2 ^ 128 := by
  have hb : ∀ x : Node, InMerkle x → x.toNat / 2 ^ mBit 3 1 < 2 ^ 128 := fun x hx => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx (by decide))
  unfold rawTop; split
  exacts [hb _ (pair_val h).1, hb _ (pair_val h).2]

theorem TA_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : TA t3 i < 2 ^ 128 :=
  lt_of_le_of_lt (Nat.div_le_self (rawTop t3 i) PK_R) (rawTop_lt h)

private theorem build_dp_cold_all : ∀ i < CODE_build_dp0_only.length, ColdPC (SG_PC_build_dp0_only + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (by decide +kernel)

/-- Everything between the top tree and the salt (cold VM steps). -/
theorem mid_run_cold (s : MachineState) (hpc : s.pc = mP 11) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s) (hlv : TopTreeAt s t3) (cache : SparseCacheAt s t3) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 43500 ∧ cyc ≤ 43500 ∧ ColdSteps s k cyc t ∧ t.pc = mP 69 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x1040#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ hashInput t = wirePrfMsg prf msg ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  -- first division
  have s1 : ColdSteps s 14 14 (t11.res.toState s) := m_steps_cold_lo 11 14 t11 (by decide) s hpc
    (by simp only [Result.obligsSafe, t11.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have hH : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hro 70 (by decide)).trans (by decide)
  have g0 : (t11.res.toState s).getReg .x10 = BitVec.ofNat 64 (rawTop t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (t11.res.toState s).getReg .x11 = BitVec.ofNat 64 (rawTop t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ := strip_run_cold (t11.res.toState s) rfl (x := rawTop t3 0) (rawTop_lt hlv.pair.fit) g0 g1' hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x19 : u1.getReg .x19 = 0x1380#64 := r1 _ (by decide)
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 25 := p1.trans (by change 4196#64 &&& ~~~1#64 = _; decide)
  generalize t11.res.toState s = v1 at *
  -- its results
  have s2 : ColdSteps u1 3 3 (t25.res.toState u1) := m_steps_cold_lo 25 3 t25 (by decide) u1 p1 (by
    simp only [Result.obligsSafe, t25.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x19]; decide)
  have m2 : ∀ a, (t25.res.toState u1).getMem a = if a = u1.getReg .x19 + 24#64 then u1.getReg .x11 else if a = u1.getReg .x19 + 16#64 then u1.getReg .x10 else
      if a = u1.getReg .x19 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t25.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t25.res.toState u1).pc = mP 28 := rfl
  rw [x19] at m2
  generalize t25.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  -- second division
  have s3 : ColdSteps u2 8 8 (t28.res.toState u2) := m_steps_cold_lo 28 8 t28 (by decide) u2 p2 (by
    simp only [Result.obligsSafe, t28.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r2 .x8 (by decide), x8]; decide)
  have c0 : (t28.res.toState u2).getReg .x10 = BitVec.ofNat 64 (rawTop t3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 104#64) <<< 45 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), o2 _ (by decide), show s.getMem (0x50000#64 + 96#64) = _ from n1.1, show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (t28.res.toState u2).getReg .x11 = BitVec.ofNat 64 (rawTop t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 104#64) >>> 19 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (t28.res.toState u2).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ := strip_run_cold (t28.res.toState u2) rfl (x := rawTop t3 1) (rawTop_lt hlv.pair.fit) c0 c1 c2
  have z19 : u3.getReg .x19 = 0x1380#64 := (r3 _ (by decide)).trans ((r2 .x19 (by decide)).trans x19)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 36 := p3.trans (by change 4240#64 &&& ~~~1#64 = _; decide)
  generalize t28.res.toState u2 = v3 at *
  -- its results, first table
  have s4 : ColdSteps u3 8 8 (t36.res.toState u3) := m_steps_cold_lo 36 8 t36 (by decide) u3 p3 (by
    simp only [Result.obligsSafe, t36.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, z19]; decide)
  have m4 : ∀ a, (t36.res.toState u3).getMem a = if a = u3.getReg .x19 + 40#64 then u3.getReg .x11 else if a = u3.getReg .x19 + 32#64 then u3.getReg .x10 else
      if a = u3.getReg .x19 + 8#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z19] at m4
  have e4 : (t36.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (t36.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (t36.res.toState u3) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1⟩ := buildDp_spec_psteps codeAt_SG_build_dp0_only build_dp_cold_all (t36.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p5 : u5.pc = mP 44 := p5.trans (by change 4272#64 &&& ~~~1#64 = _; decide)
  generalize t36.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table
  have s6 : ColdSteps u5 5 5 (t44.res.toState u5) := m_steps_cold_lo 44 5 t44 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t44.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t44.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_spec_psteps codeAt_SG_build_dp0_only build_dp_cold_all (t44.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p7 : u7.pc = mP 49 := p7.trans (by change 4292#64 &&& ~~~1#64 = _; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  generalize t44.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), cache.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_,
      ⟨fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩⟩
    · have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 397 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dp0, dpInMem_mono dp1' (by decide)]
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query
  have s8 : ColdSteps u7 20 20 (t49.res.toState u7) := m_steps_cold_lo 49 20 t49 (by decide) u7 p7
    (by simp only [Result.obligsSafe, t49.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 (t49.res.toState u7) := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t49.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  refine ⟨t49.res.toState u7, _, _, ?_, ?_, ((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8, rfl, rfl, rfl, rfl, rfl, e7, ?_,
    fx7.frame fun a ha => m8 a ?_, fun a h1 h2 => (m8 a ?_).trans (o7 a (by omega))⟩
  · omega
  · omega
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery _ 0x1000 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, pr7.1, pr7.2, fx7.ms 0 (by decide), fx7.ms 1 (by decide), fx7.ms 2 (by decide), fx7.ms 3 (by decide), rfl]
  · unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

/-- **Salt**: from the cold hash call to the first digest (Hybrid VM). -/
theorem salt0_run_hyb (s : MachineState) (hpc : s.pc = mP 69) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = 0x1040#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hq : hashInput s = wirePrfMsg prf msg)
    (hf : Fixed s seed msg t3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    HybRun s (hQuery (wirePrfMsg prf msg)) 1000 (fun t a c => c.cycles ≤ 1000 ∧ Head t seed msg t3 (rOfAnsM a) M_FTS 0 0 [] []) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have he : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 69 0x00000073#32 rfl s hpc, decode_ecall]
  have hsf : SafeHash s := ⟨Or.inl (by rw [h10, h11]; unfold VM_LO; decide), Or.inl (by rw [h12]; unfold VM_LO; decide)⟩
  have hcold : ColdPC s.pc := hpc ▸ m_cold_lo 69 (by decide)
  refine ((HybRun.of_hash he h5 (hashArgumentsValid_of s _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hsf hcold hq).then_steps_var (M := 23) ?_).conseq (by decide) fun _ _ _ h _ => h
  rintro _ ans ch ⟨rfl, _, hchc, _, _⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash s ans).pc = mP 70 := by rw [writeHash_pc, hpc]; decide
  have z12 : (writeHash s ans).getReg .x12 = 0x1040#64 := (writeHash_getReg s ans _).trans h12
  have z2 : (writeHash s ans).getReg .x2 = BitVec.ofNat 64 RO_R0 := (writeHash_getReg s ans _).trans h2
  generalize writeHash s ans = z at *
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : ColdSteps z 11 11 (t70.res.toState z) := m_steps_cold_lo 70 11 t70 (by decide) z hzp (by
    simp only [Result.obligsSafe, t70.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, z12]; decide)
  have e0 : (rOfAnsM ans).toNat = ans.toNat % 2 ^ SALT_BITS := by simp [rOfAnsM, SALT_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t70.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAnsM ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw.1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; simp only [SALT_BITS] at *; omega
  have g9 : (t70.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAnsM ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< SALT_SH) >>> SALT_SH = _
    rw [z12, hw.2.1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; simp only [SALT_BITS, SALT_SH] at *; omega
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10] → t.getReg r = (t70.res.toState z).getReg r) → Regs t t3 (rOfAnsM ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), ht _ (by decide),
      (ht _ (by decide)).trans fz.top.1, (ht _ (by decide)).trans fz.top.2.1⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run_cold (t70.res.toState z) rfl msg fz.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = z.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, by decide, s1.trans s2, fun hk hc _ hce => ⟨?_, ?_⟩⟩
  · rw [blocks_wirePrfMsg] at hchc
    unfold ORACLE_QUERY_RISCV_CYCLES at hchc
    simp only [ExecCost.add]; omega
  · rw [Head, if_neg (by decide)]
    refine ⟨p2, ⟨fz.frame fun a ha => m2' a (by unfold Prot at ha; omega), fun i hi => ?_, fun i hi => ?_, rg1 t r2⟩, b2⟩
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f3]
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f2]

/-! ### The first state & compressed table boot (cold VM steps) -/

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt 0xfffd60 sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
      (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 0xfffd60#64 := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

private theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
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
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffd60#64 ∧ s.getReg .x8 = 0#64 ∧
    SkSeedInMem s (skSeedOf sk) ∧ SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧
    SgGen.LebAt s ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < 0xfffd60 → s.getMem a = 0 := by
  rw [sign_fold]
  set d := RodInit.dataSt 0xfffd60 sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 0xfffd60#64).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 0xfffd60#64).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    by rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), h2, getReg_writeBytesAsWords, h1, getReg_writeBytesAsWords, hd, RodInit.dataSt, getReg_writeBytesAsWords]; rfl,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
     (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
     (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    ((SgGen.LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below _ _
      (by rw [RodInit.len_bytes]; decide)).writeBytesAsWords_below _ _
      (by rw [RodInit.len_bytes]; decide) |>.setReg _ _,
    fun a h h' => (hi_eq a h).trans (RodInit.data_zero 0xfffd60 657 _ _ SgGen.data_length (by decide) h')⟩

shrincs_block tbootJump := symRun {} (mC 0 1) (mP 0) 10
shrincs_block tbootExit := symRun {} ((CODE_SG_mt_boot.drop 156).take 3) (SG_PC_sg_mt_boot + 624#64) 10

theorem boot_run_cold (s : MachineState) (hpc : s.pc = 0x1000#64)
    (h2 : s.getReg .x2 = 0xfffd60#64) (h8 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 18510 ∧ cyc ≤ 19010 ∧ ColdSteps s k cyc u ∧
      u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ u.getReg .x15 = 0x1000000#64 ∧
      RodataAt u ∧ MsTabs u ∧ CodeW.Dig.M.MidTabAt u ∧
      ∀ a : Word, a.toNat < 0xffe4f0 → u.getMem a = s.getMem a := by
  have st0 : ColdSteps s 1 1 (tbootJump.res.toState s) := m_steps_cold_lo 0 1 tbootJump (by decide) s hpc trivial
  set s1 := tbootJump.res.toState s
  have hbodyC : CodeAt signImage SG_PC_sg_mt_boot SgGen.sgBootBody := by
    have h := CodeAt.sub codeAt_SG_sg_mt_boot 0 156 (by decide)
    have he : (CODE_SG_mt_boot.drop 0).take 156 = SgGen.sgBootBody := by decide +kernel
    rw [he] at h; simpa using h
  obtain ⟨u1, k1, c1, hk1, hc1, st1, p1, u1_4, u1_27, hro, hms, hmt, hm1⟩ :=
    SgGen.run_boot_body_psteps (P := ColdPC) hbodyC (coldRangeBool_spec (by decide +kernel))
      s1 rfl h2 h8 hleb hzero
  have stE : ColdSteps u1 3 3 (tbootExit.res.toState u1) :=
    symRun_cold_sound tbootExit (CodeAt.sub codeAt_SG_sg_mt_boot 156 3 (by decide)) u1 p1 trivial (hcold := by decide +kernel)
  set u := tbootExit.res.toState u1 with hu
  have um : ∀ a, u.getMem a = u1.getMem a := fun _ => rfl
  refine ⟨u, _, _, by omega, by omega, (st0.trans st1).trans stE, rfl, ?_, ?_, hro, ?_,
    ⟨fun i hi => (um _).trans (hmt.r0 i hi), fun i hi => (um _).trans (hmt.r1 i hi),
     fun i hi => (um _).trans (hmt.r14 i hi), fun i hi => (um _).trans (hmt.mid i hi)⟩, hm1⟩
  · rw [hu, Result.toState_getReg]; simp only [tbootExit.res, RegFile.get, E.eval, BinOp.eval, u1_27]; decide
  · rw [hu, Result.toState_getReg]; simp only [tbootExit.res, RegFile.get, E.eval, BinOp.eval, u1_4]
  · intro t ht i hi
    rw [um, bv_ofNat_add, show RO_MS + 640 * t + 8 * i = 0xffe7f0 + 8 * (80 * t + i) by unfold RO_MS; omega]
    exact hms (80 * t + i) (by omega)

/-! ### The end (cold VM steps) -/

shrincs_block t195 := symRun {} (mC 195 2) (mP 195) 60
shrincs_block t198 := symRun {} (mC 198 1) (mP 198) 60
shrincs_block t199 := symRun {} (mC 199 2) (mP 199) 60

/-- The program stands at its last cold `ecall`. -/
def DoneHyb (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ ColdPC t.pc ∧ t.getReg .x5 = 1#64 ∧
    t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit (cold VM steps). -/
theorem end_run_cold (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 195
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 65003 ∧ ColdSteps s k cyc t ∧ cyc ≤ 65003 ∧ DoneHyb t o := by
  cases o with
  | none =>
    have s1 : ColdSteps s 2 2 (t195.res.toState s) := m_steps_cold_hi 195 2 t195 (by decide) (by decide) s h trivial
    refine ⟨2, 2, _, by decide, s1, by decide, ?_, m_cold_end 2 (by decide), rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 197 0x00000073#32 rfl _ rfl, decode_ecall]
  | some sig =>
    obtain ⟨p, h2, hro, ps, nds, gd, he, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : ColdSteps s 1 1 (t198.res.toState s) := m_steps_cold_hi 198 1 t198 (by decide) (by decide) s p trivial
    have q2 : ((t198.res.toState s).getReg .x2).toNat = 0xffe4f0 := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hM : RO_MS = 0xffe7f0 := rfl
    have hB : MS_TAB_END = 0xdd3000 := rfl
    have hvh : VM_HI = 0xfe0000 := rfl
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := PackP.packSig_cold (t198.res.toState s) ps nds gd rfl he hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl) (by unfold StackMS MEMORY_BYTES; omega) (by omega) (by omega)
    have p2' : u.pc = mP 199 := p2.trans (by change 4892#64 &&& ~~~1#64 = _; decide)
    have s3 : ColdSteps u 2 2 (t199.res.toState u) := m_steps_cold_hi 199 2 t199 (by decide) (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, m_cold_end 6 (by decide), rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 201 0x00000073#32 rfl _ rfl, decode_ecall]
    · cases h; exact hb

/-! ### The whole run (Hybrid VM) -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 360 + T + 1350000 + 1000 + L + 2000000
abbrev MAIN_CYC (T L : Nat) : Nat := 360 + T + 1350000 + 1000 + L + 2000000

set_option maxHeartbeats 800000 in
/-- The run from post-boot state, with the loop as a hypothesis (Hybrid VM). -/
theorem body_run_hyb (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → MRVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] → HybRun x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1004#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h15 : s.getReg .x15 = 0x1000000#64) (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    HybRun s (Sparse.treeM searchP seed >>= fun t => match t.1.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨t.1.nds, p, t.2⟩ (rOfAnsM a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => DoneHyb t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : ColdSteps s 9 9 (t0.res.toState s) := m_steps_cold_lo 1 9 t0 (by decide) s hpc trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := hyb_ht_tree_3 (t0.res.toState s) seed (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide) (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ q2 rfl rfl rfl rfl rfl
      (by change s.getReg .x15 + 0xfffffffffffffbf0#64 = _; rw [h15]; decide) rfl
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  generalize t0.res.toState s = v at *
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine hsrun (m := (42 + (C + B) + 18) + (1350000 + 1000 + L + 2000000)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine hsbind hT (m₂ := 1350000 + 1000 + L + 2000000) ?_ le_rfl
  rintro u ⟨⟨nds, mids, top⟩, cache⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, hlv, htop⟩
  dsimp only at hlv htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by omega)).trans (m1 a)
  rw [q1] at p1
  replace p1 : u.pc = mP 10 := p1.trans (by decide)
  obtain ⟨h3, h4⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3
  have s0 : ColdSteps u 1 1 (t10.res.toState u) := m_steps_cold_lo 10 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 195 else mP 11 := rfl
  cases top with
  | none =>
    dsimp only at htop ⊢
    rw [htop] at p0
    obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run_cold _ none p0
    refine hsdone (s0.trans s3) (fun cend _ hcendc _ _ c0 _ hc0c _ _ => ⟨hD, ?_⟩) (by omega)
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
  have lv : TopTreeAt u' ⟨nds, p, cache⟩ := TopTreeAt.frame (s := u) ⟨hlv, hpair⟩ fun a _ => m0 a
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, w5, w10, w11, w12, w2, hq, fx, mz⟩ := mid_run_cold u' p0 (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv (hcache.frame fun a _ => m0 a)
    ⟨fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine hsrun (m := 1000 + (L + 2000000)) (s0.trans s2) ?_ (by omega)
  refine hsbind (salt0_run_hyb w p2 w5 w10 w11 w12 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 2000000) ?_ le_rfl
  rintro x ans c2 ⟨hc2, hH⟩
  rw [show f ⟨nds, p, cache⟩ (rOfAnsM ans) = (f ⟨nds, p, cache⟩ (rOfAnsM ans) >>= fun o => pure o) from by simp]
  refine hsbind (hloop _ _ x hH) (m₂ := 2000000) ?_ le_rfl
  rintro y o c3 ⟨hc3, ho⟩
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run_cold y o ho
  refine hsdone s3 (fun cend _ hcendc _ _ cm _ hcmc _ _ c0 _ hc0c _ _ => ⟨hD, ?_⟩) (by omega)
  simp only [ExecCost.add, MAIN_CYC] at hc3 ⊢; omega

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Pre0P ShrincsGolfCandidate.S2769.Machine.HtS
open ShrincsGolfCandidate.S2769.Machine.SgVm

private theorem readBuffer_of_safe_eq {g h : MachineState}
    (hm : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a)
    (addr n : Nat) (hhi : addr + n + 8 ≤ VM_LO) :
    readBuffer h addr n = readBuffer g addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  unfold MachineState.getByte
  have hsf : SafeWord (alignToDword (BitVec.ofNat 64 (addr + i))) := Or.inl (by
    unfold alignToDword
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]
    have hle : (addr + i) &&& (~~~7#64 : Word).toNat ≤ addr + i := Nat.and_le_left
    omega)
  rw [hm _ hsf]

set_option maxRecDepth 16000 in
private theorem emu_sign_step_lim :
    5_000_000 + (600000 + SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0)) + 25 ≤ CYCLE_LIMIT := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem emu_sign_cyc_lim :
    5_000_000 + (600000 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0)) + 24 + 1 < CYCLE_LIMIT := by
  decide +kernel

/-- Submission images with Hybrid VM v2.5d `emuSignImage` (`13,549 B`). -/
def emuImages69 : Program → Image
  | .keygen => images69 .keygen
  | .sign   => SgVm.emuSignImage
  | .verify => images69 .verify

/-- Submission bundle using Hybrid VM v2.5d `emuSignImage`. -/
def emuSubmission69 : Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := emuImages69 }

theorem emu_admission69 : emuSubmission69.Admission := by decide +kernel

/-- **The Hybrid-VM sign program (`emuSignImage`)**, for every hash. -/
theorem emu_sign_sim (P0 : Pre0SpecHyb) (HS : SparseHtSignSpecHyb) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute emuSignImage CYCLE_LIMIT (emuSgInit sk msg)) (signIdealS searchP (againU fullUP) sk msg) := by
  have hnat : natSgInit sk msg = initialState submission69 .sign (sk, msg) := by
    simp only [natSgInit, initialState, submission69, images69, inputBuffers, layout69, List.foldl]
  obtain ⟨hpc, h2, h8, hsd, hpr, hms, hleb, hz⟩ := SgTop.sign_init sk msg
  rw [← hnat] at hpc h2 h8 hsd hpr hms hleb hz
  obtain ⟨u, kb, cb, hkb, hcb, hboot, up, u2, u15, hro, htb, hmt, umem⟩ := SgTop.boot_run_cold _ hpc h2 h8 hleb
    (fun a h1 h2 => hz a (by omega) (by omega))
  have hbody := SgTop.body_run_hyb (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [])
    (fun t3 r0 x h => SgTop.loop_run P0 HS M_FTS 0 0 [] [] x (Nat.zero_add _) (by decide) h)
    up u2 u15
    ⟨(umem _ (by decide)).trans hsd.1, (umem _ (by decide)).trans hsd.2⟩
    ⟨(umem _ (by decide)).trans hpr.1, (umem _ (by decide)).trans hpr.2⟩
    (fun i hi => (umem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi))
    hro htb hmt
    (fun a h1 h2 => (umem a (by unfold RO_R0 at h2; omega)).trans (hz a h1 (by unfold RO_R0 at h2; omega)))
  have hfull : HybRun (natSgInit sk msg) (signIdealS searchP (againU fullUP) sk msg)
      (600000 + SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0))
      (fun t o c => SgTop.DoneHyb t o ∧ c.cycles ≤ 600000 +
        SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0)) :=
    HtS.hsrun hboot (hbody.conseq le_rfl (by
      rintro t o c ⟨hd, hcost⟩ _ c0 _ hc0c _ _
      exact ⟨hd, by clear * - hkb hc0c hcost; simp only [ExecCost.add]; omega⟩))
      (Nat.add_le_add_right (by omega) _)
  refine hfull.halt_from_init emu_sign_step_lim ?_
  rintro t o c ⟨⟨hf, hcold, h5, h10, ho⟩, hc'⟩ _
  refine ⟨hf, hcold, h5, fun h_ec k_boot ke hk_boot hke hmem_ec _ _ => ?_⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · intro sig hsig
    rw [readBuffer_of_safe_eq hmem_ec 80 S_BYTES (by unfold S_BYTES VM_LO; decide)]
    exact ho sig hsig
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hk_boot hc') hke) 1) emu_sign_cyc_lim

/-- `Open.sign` (`SkelSolution.lean`) for Hybrid VM `emuSignImage`. -/
theorem emu_sign_ok (P0 : Pre0SpecHyb) (HS : SparseHtSignSpecHyb) : ProgOkP layout69 emuImages69 .sign := by
  rintro h ⟨sk, msg⟩
  have hinit : initialState emuSubmission69 .sign (sk, msg) = SgVm.emuSgInit sk msg := by
    simp only [initialState, SgVm.emuSgInit, emuSubmission69, emuImages69, inputBuffers, layout69, List.foldl]
  have S := emu_sign_sim P0 HS sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output emuSubmission69 .sign (sk, msg) h
  have hb := eval_run_compressions emuSubmission69 .sign (sk, msg) h
  have hy := eval_run_cycles emuSubmission69 .sign (sk, msg) h
  have hc := hashCalls_run emuSubmission69 .sign (sk, msg) h
  rw [hinit] at ho hb hy hc
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
