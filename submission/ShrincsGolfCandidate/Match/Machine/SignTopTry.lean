import ShrincsGolfCandidate.Match.Machine.SignTopEnv
import ShrincsGolfCandidate.Match.Machine.Dig

/-! # Lane S0: one digest of the search -/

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

shrincs_block tPrepCall := symRun {} (mC 55 2) (mP 55) 60
shrincs_block tPrepMsg := symRun {} (mC 125 12) (mP 125) 60
shrincs_block tSaltCall := symRun {} (mC 57 6) (mP 57) 60
shrincs_block tHashR := symRun {} (mC 137 6) (mP 137) 60
shrincs_block tHashRet := symRun {} (mC 144 1) (mP 144) 60
shrincs_block tBit60 := symRun {} (mC 145 1) (mP 145) 60
shrincs_block tBitBody := symRun {} (mC 146 8) (mP 146) 60
shrincs_block t106 := symRun {} (mC 63 1) (mP 63) 60
shrincs_block t107 := symRun {} (mC 64 1) (mP 64) 60
shrincs_block t108 := symRun {} (mC 65 2) (mP 65) 60
shrincs_block t110 := symRun {} (mC 67 1) (mP 67) 60
shrincs_block t111 := symRun {} (mC 68 1) (mP 68) 60
shrincs_block t112 := symRun {} (mC 69 1) (mP 69) 60
shrincs_block tM3Call := symRun {} (mC 70 2) (mP 70) 60
shrincs_block tM3Br := symRun {} (mC 72 1) (mP 72) 60
shrincs_block tM2Call := symRun {} (mC 73 4) (mP 73) 60
shrincs_block tM2Br := symRun {} (mC 77 1) (mP 77) 60
shrincs_block t193 := symRun {} (mC 117 2) (mP 117) 60

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- The salt in two registers. -/
def saltLo (r0 : RVal) (i : Nat) : Word := (rAt r0 i).extractLsb' 0 64
def saltHi (r0 : RVal) (i : Nat) : Word := ((rAt r0 i).extractLsb' 64 33).setWidth 64

/-- `sg_prep_msg` helper (12 words at idx 123). -/
theorem prep_msg_run (s : MachineState) (hpc : s.pc = mP 125) (d : Word) (h5 : s.getReg .x5 = d) (msg : Message) (h : MsgInMem s msg) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0x1000#64 ∧
      t.getMem 0x1000#64 = d ∧ (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      t.getMem 0x1038#64 = 0#64 ∧ RegsPreserved [.x6, .x10] s t ∧ MemEqOutside [(0x1000, 0x1008), (0x1018, 0x1040)] s t := by
  refine ⟨_, m_steps 125 12 tPrepMsg (by decide) s hpc
    (by simp [Result.obligs, tPrepMsg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES]),
    rfl, rfl, h5, fun i hi => ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · rw [← h i hi]; interval_cases i <;> rfl
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    simp only [tPrepMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at ha

/-- `sg_hash_r` up to the `ecall` (6 words at idx 135). -/
theorem hash_r_run (s : MachineState) (hpc : s.pc = mP 137) (w1 w2 : Word) (h6 : s.getReg .x6 = w1) (h7 : s.getReg .x7 = w2) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = mP 143 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ t.getMem 0x1008#64 = w1 ∧ t.getMem 0x1010#64 = w2 ∧ MemEqOutside [(0x1008, 0x1018)] s t := by
  refine ⟨_, m_steps 137 6 tHashR (by decide) s hpc
    (by simp [Result.obligs, tHashR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES]),
    rfl, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, h6, h7, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  have h0 := ha _ (List.mem_singleton.2 rfl)
  simp only [tHashR.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0

/-- Return from `sg_hash_r` (1 word at idx 142). -/
theorem hash_r_ret (s : MachineState) (hpc : s.pc = mP 144) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, m_steps 144 1 tHashRet (by decide) s hpc trivial, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

/-- `sg_prep_hbuf` (idx 53..54 calling `sg_prep_msg`). -/
theorem prep_run (s : MachineState) (hpc : s.pc = mP 55) (msg : Message) (h : MsgInMem s msg) : ∃ t, Steps signImage s 14 14 t ∧ t.pc = mP 57 ∧ BufAt t msg ∧
    RegsPreserved [.x1, .x5, .x6, .x10] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have s1 := m_steps 55 2 tPrepCall (by decide) s hpc trivial
  have r1 : RegsPreserved [.x1, .x5] s (tPrepCall.res.toState s) := SymState.regsPreserved rfl s _
  obtain ⟨t, s2, p2, _, b0, bm, b7, r2, m2⟩ := prep_msg_run (tPrepCall.res.toState s) rfl 3#64 rfl msg h
  refine ⟨t, s1.trans s2, p2.trans (by change mP 57 &&& ~~~1#64 = _; decide), ⟨b0, bm, b7⟩, r1.trans r2 (by decide) (by decide), fun a ha => ?_⟩
  have h0 := ha _ (List.mem_singleton.2 rfl)
  exact m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)

/-- Up to the hash call (idx 55..60 calling `sg_hash_r`). -/
theorem salt_run (s : MachineState) (hpc : s.pc = mP 57) {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = mP 143 ∧ t.getReg .x1 = mP 63 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] s t ∧ t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ MemEqOutside [(0x1008, 0x1018)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 := m_steps 57 6 tSaltCall (by decide) s hpc trivial
  have r1 : RegsPreserved [.x1, .x6, .x7] s (tSaltCall.res.toState s) := SymState.regsPreserved rfl s _
  have g6 : (tSaltCall.res.toState s).getReg .x6 = saltLo r0 trial := by
    change s.getReg .x8 + s.getReg .x18 = _
    rw [h.x8, h.x18]; exact e1
  have g7 : (tSaltCall.res.toState s).getReg .x7 = saltHi r0 trial := by
    rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  obtain ⟨t, s2, p2, v5, v10, v11, v12, r2, w1, w2, m2⟩ := hash_r_run (tSaltCall.res.toState s) rfl (saltLo r0 trial) (saltHi r0 trial) g6 g7
  exact ⟨t, s1.trans s2, p2, (r2 .x1 (by decide)), v5, v10, v11, v12, r1.trans r2 (by decide) (by decide), w1, w2, m2⟩

/-- `sg_trial_next`. -/
theorem next_run (s : MachineState) (hpc : s.pc = mP 117) {trial : Nat} (ht : trial < 2 ^ 26) (h18 : s.getReg .x18 = BitVec.ofNat 64 trial)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if trial + 1 < 2 ^ 26 then mP 57 else mP 119) ∧
      t.getReg .x18 = BitVec.ofNat 64 (trial + 1) ∧ RegsPreserved [.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : s.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [h18]; exact bv_ofNat_add ..
  refine ⟨_, m_steps 117 2 t193 (by decide) s hpc trivial, ?_, e, SymState.regsPreserved rfl s _, fun a => rfl⟩
  change (if (s.getReg .x18 + 1#64).ult (s.getReg .x19) then _ else _) = _
  rw [e, h19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
  by_cases h : trial + 1 < 2 ^ 26
  · rw [if_pos h, if_pos (decide_eq_true h)]; rfl
  · rw [if_neg h, if_neg (by rw [decide_eq_true_eq]; exact h)]; rfl

/-- Word of bit `i` of a bitmap. -/
theorem bitA (i base : Nat) (hi : i < 2 ^ 30) : (BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
  rw [bv_shr_ofNat_eq i 6 (by omega), bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem bitOK (i base : Nat) (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) : accessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)

/-- Leaves of layers 3 and 2 as one number. -/
theorem idx2 {a b : Nat} (ha : a < 512) (hb : b < 512) : BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 512 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega

/-- `sg_bit_body` helper (8 words at idx 144). -/
theorem bit_body_run (s : MachineState) (hpc : s.pc = mP 146) (idx base : Nat) (hi : idx < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 idx) (h7 : s.getReg .x7 = BitVec.ofNat 64 base) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 8 * (idx / 64)) ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (idx / 64))) ∧
      t.getReg .x30 = 1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64) ∧
      t.getReg .x5 = (s.getMem (BitVec.ofNat 64 (base + 8 * (idx / 64))) &&& (1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64))) ∧
      RegsPreserved [.x5, .x6, .x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have haddr : s.getReg .x7 + (s.getReg .x29 >>> 6) <<< 3 = BitVec.ofNat 64 (base + 8 * (idx / 64)) := by
    rw [h7, h29, BitVec.add_comm]; exact bitA idx base (by omega)
  refine ⟨_, m_steps 146 8 tBitBody (by decide) s hpc ?_, rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [Result.obligs, tBitBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, and_true]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · simp only [Result.toState_getReg, tBitBody.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr]
  · simp only [Result.toState_getReg, tBitBody.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.add_zero]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr]
  · simp only [Result.toState_getReg, tBitBody.res, RegFile.get, E.eval, BinOp.eval]
    rw [h29]
  · simp only [Result.toState_getReg, tBitBody.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.add_zero]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr, h29]

/-- `sg_bit60` helper (9 words at idx 143, sets `t2 = 0x60000`). -/
theorem bit60_run (s : MachineState) (hpc : s.pc = mP 145) (idx : Nat) (hi : idx < 2 ^ 18) (h29 : s.getReg .x29 = BitVec.ofNat 64 idx) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (0x60000 + 8 * (idx / 64)) ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (0x60000 + 8 * (idx / 64))) ∧
      t.getReg .x30 = 1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64) ∧
      t.getReg .x5 = (s.getMem (BitVec.ofNat 64 (0x60000 + 8 * (idx / 64))) &&& (1#64 <<< ((BitVec.ofNat 64 idx).toNat % 64))) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := m_steps 145 1 tBit60 (by decide) s hpc trivial
  have r1 : RegsPreserved [.x7] s (tBit60.res.toState s) := SymState.regsPreserved rfl s _
  obtain ⟨t, s2, p2, g6, g28, g30, g5, r2, m2⟩ := bit_body_run (tBit60.res.toState s) rfl idx 0x60000 hi (by decide) (by decide) h29 rfl
  exact ⟨t, s1.trans s2, p2, g6, g28, g30, g5, r1.trans r2 (by decide) (by decide), m2⟩

/-- Tests of the two bitmaps. -/
theorem memo3_run (s : MachineState) (hpc : s.pc = mP 70) {i : Nat} (hi : i < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i) {f : Nat → Bool} (hb : Bits s 0x60000 512 f) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if f i then mP 117 else mP 73) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := m_steps 70 2 tM3Call (by decide) s hpc trivial
  have r1 : RegsPreserved [.x1, .x29] s (tM3Call.res.toState s) := SymState.regsPreserved rfl s _
  obtain ⟨u, s2, p2, _, _, _, g5, r2, m2⟩ := bit60_run (tM3Call.res.toState s) rfl i (by omega) h12
  have s3 := m_steps 72 1 tM3Br (by decide) u (p2.trans (by change mP 72 &&& ~~~1#64 = _; decide)) trivial
  have r3 : RegsPreserved [] u (tM3Br.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_, (r1.trans r2 (c := [.x1, .x5, .x6, .x7, .x28, .x29, .x30]) (by decide) (by decide)).trans r3 (by decide) (by decide), m2⟩
  change (if u.getReg .x5 != 0#64 then mP 117 else mP 73) = _
  rw [g5, bit_test_mask, show (tM3Call.res.toState s).getMem _ = s.getMem _ from rfl, hb i hi]

theorem memo2_run (s : MachineState) (hpc : s.pc = mP 73) {i j : Nat} (hi : i < 512) (hj : j < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 j) {f : Nat → Bool} (hb : Bits s 0x61000 (2 ^ 18) f) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if f (i * 512 + j) then mP 117 else mP 78) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := m_steps 73 4 tM2Call (by decide) s hpc trivial
  have r1 : RegsPreserved [.x1, .x7, .x29] s (tM2Call.res.toState s) := SymState.regsPreserved rfl s _
  have g29 : (tM2Call.res.toState s).getReg .x29 = BitVec.ofNat 64 (i * 512 + j) := by
    change s.getReg .x12 <<< 9 ||| s.getReg .x13 = _
    rw [h12, h13, idx2 hi hj]
  obtain ⟨u, s2, p2, _, _, _, g5, r2, m2⟩ := bit_body_run (tM2Call.res.toState s) rfl (i * 512 + j) 0x61000 (by omega) (by decide) (by decide) g29 rfl
  have s3 := m_steps 77 1 tM2Br (by decide) u (p2.trans (by change mP 77 &&& ~~~1#64 = _; decide)) trivial
  have r3 : RegsPreserved [] u (tM2Br.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_, (r1.trans r2 (c := [.x1, .x5, .x6, .x7, .x28, .x29, .x30]) (by decide) (by decide)).trans r3 (by decide) (by decide), m2⟩
  change (if u.getReg .x5 != 0#64 then mP 117 else mP 78) = _
  rw [g5, bit_test_mask, show (tM2Call.res.toState s).getMem _ = s.getMem _ from rfl, hb _ (by omega)]

/-- The carry test. -/
theorem gate_run (s : MachineState) (hpc : s.pc = mP 65) {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) {lf c : Nat} (hlf : lf < 412)
    (hc : c < 2 ^ 64) (h11 : s.getReg .x11 = BitVec.ofNat 64 c) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    ∃ t k, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = (if c = (authTopStrip (topSib t3 lf)).2 then mP 70 else mP 117) ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hT : ∀ x : Nat, x % HMSG_T < 2 ^ 64 := fun x => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have tr : ∀ (σ : SymState) (v : MachineState) (pc : Word), regFilePreserved [] σ.regs = true → RegsPreserved [.x5] s v → RegsPreserved [.x5] s (σ.toState v pc) :=
    fun σ v pc h hv => hv.trans (SymState.regsPreserved h v pc) (fun _ h => h) (by decide)
  have s1 := m_steps 65 2 t108 (by decide) s hpc trivial
  have p1 : (t108.res.toState s).pc = if lf / 256 = 0 then mP 67 else mP 69 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 69 else mP 67) = _
    rw [h12, bv_shr_ofNat_eq lf 8 (by omega)]
    by_cases h0 : lf / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show lf / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved [.x5] s (t108.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t108.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t108.res.toState s = u at *
  rw [topStrip t3 hlf]
  by_cases h0 : lf / 256 = 0
  · rw [if_pos h0] at p1 ⊢
    have s2 := m_steps 67 1 t110 (by decide) u p1 trivial
    have p2 : (t110.res.toState u).pc = if c = TA t3 1 % HMSG_T then mP 68 else mP 117 := by
      change (if u.getReg .x11 != u.getReg .x23 then mP 117 else mP 68) = _
      rw [r1 _ (by decide), r1 _ (by decide), h11, h.x23]
      by_cases h1 : c = TA t3 1 % HMSG_T
      · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
      · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]
    by_cases h1 : c = TA t3 1 % HMSG_T
    · rw [if_pos h1] at p2 ⊢
      exact ⟨_, 4, le_rfl, (s1.trans s2).trans (m_steps 68 1 t111 (by decide) _ p2 trivial), rfl, tr _ _ _ rfl (tr _ _ _ rfl r1), m1⟩
    · rw [if_neg h1] at p2 ⊢
      exact ⟨_, 3, by decide, s1.trans s2, p2, tr _ _ _ rfl r1, m1⟩
  · rw [if_neg h0] at p1 ⊢
    refine ⟨_, 3, by decide, s1.trans (m_steps 69 1 t112 (by decide) u p1 trivial), ?_, tr _ _ _ rfl r1, m1⟩
    change (if u.getReg .x11 != u.getReg .x22 then mP 117 else mP 70) = _
    rw [r1 _ (by decide), r1 _ (by decide), h11, h.x22]
    by_cases h1 : c = TA t3 0 % HMSG_T
    · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
    · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]

/-- The carry target of the search. -/
abbrev tgt (t3 : Scheme.Top) : Nat → Nat := fun lf3 => (authTopStrip (topSib t3 lf3)).2

/-- After a digest: the loop goes on, or an attempt starts. -/
def Verdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = mP 117
  | some gd => if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = mP 117 else
      t.pc = mP 78 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val

/-- From the answer of `check_hmsg` to the verdict. -/
theorem verdict_run (s : MachineState) (hpc : s.pc = mP 64) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ans : BitVec 256) (ho : HoutAt s ans)
    (hd : match decodeHMsg ans with
      | none => s.getReg .x10 = 0#64
      | some (gd, carry) => s.getReg .x10 = 1#64 ∧ s.getReg .x11 = BitVec.ofNat 64 carry ∧ s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 30 ∧ Steps signImage s k k t ∧ Verdict t t3 b3 b2 ans ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps signImage s 1 1 (t107.res.toState s) := m_steps 64 1 t107 (by decide) s hpc trivial
  have p1 : (t107.res.toState s).pc = if s.getReg .x10 == 0#64 then mP 117 else mP 65 := rfl
  have r1 : RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29, .x30] s (t107.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t107.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t107.res.toState s = t1 at *
  unfold Verdict decodeHMsgTarget
  rcases hD : decodeHMsg ans with _ | ⟨gd, carry⟩ <;> rw [hD] at hd
  · rw [hd] at p1
    exact ⟨t1, 1, by decide, s1, p1, r1, m1⟩
  obtain ⟨a10, a11, a12, a13⟩ := hd
  rw [a10] at p1
  have hl : gd.pos.lf0.val < 512 ∧ gd.pos.lf1.val < 992 ∧ gd.pos.lf2.val < 512 ∧ gd.pos.lf3.val < 412 := ⟨gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt⟩
  have hc : carry < 2 ^ 64 := by
    unfold decodeHMsg at hD; split at hD
    · cases hD; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · cases hD
  have rg1 : Regs t1 t3 r0 trial rej := (h.frame (r1.mono (by decide)) fun a _ => m1 a).rg
  obtain ⟨t2, k, hk, s2, p2, r2, m2⟩ := gate_run t1 p1 rg1 hl.2.2.2 hc ((r1 _ (by decide)).trans a11) ((r1 _ (by decide)).trans a12)
  have r12 := r1.trans r2 (c := [.x1, .x5, .x6, .x7, .x28, .x29, .x30]) (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  dsimp only
  by_cases h1 : carry = tgt t3 gd.pos.lf3.val
  swap
  · rw [if_neg h1] at p2
    simp only [if_neg h1]
    exact ⟨t2, _, by omega, s1.trans s2, p2, r12, m12⟩
  rw [if_pos h1] at p2
  simp only [if_pos h1]
  have e2 := h.frame (r12.mono (by decide)) fun a _ => m12 a
  obtain ⟨t3, s3, p3, r3, m3⟩ := memo3_run t2 p2 (i := gd.pos.lf3.val) (by omega) ((r12 _ (by decide)).trans a12) e2.m3
  have r13 := r12.trans r3 (c := [.x1, .x5, .x6, .x7, .x28, .x29, .x30]) (by decide) (by decide)
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans (m12 a)
  by_cases h3 : b3.contains gd.pos.lf3.val = true
  · rw [show f3 b3 gd.pos.lf3.val = true from h3, if_pos rfl] at p3
    simp only [h3, Bool.true_or, ↓reduceIte]
    exact ⟨t3, _, by omega, (s1.trans s2).trans s3, p3, r13, m13⟩
  rw [if_neg (show ¬ f3 b3 gd.pos.lf3.val = true from h3)] at p3
  rw [Bool.eq_false_iff.2 h3, Bool.false_or]
  have e3 := h.frame (r13.mono (by decide)) fun a _ => m13 a
  obtain ⟨t4, s4, p4, r4, m4⟩ := memo2_run t3 p3 (i := gd.pos.lf3.val) (j := gd.pos.lf2.val) (by omega) (by omega) ((r13 _ (by decide)).trans a12)
    ((r13 _ (by decide)).trans a13) e3.m2
  have r14 := r13.trans r4 (c := [.x1, .x5, .x6, .x7, .x28, .x29, .x30]) (by decide) (by decide)
  have m14 : ∀ a, t4.getMem a = s.getMem a := fun a => (m4 a).trans (m13 a)
  rw [f2, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) / 512 = gd.pos.lf3.val by omega, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) % 512 = gd.pos.lf2.val by omega] at p4
  refine ⟨t4, _, ?_, ((s1.trans s2).trans s3).trans s4, ?_, r14, m14⟩
  · omega
  by_cases h2 : b2.contains (gd.pos.lf3.val, gd.pos.lf2.val) = true
  · rw [if_pos h2] at p4 ⊢; exact p4
  · rw [if_neg h2] at p4 ⊢
    exact ⟨p4, fun i hi => (m14 _).trans (ho i hi), ⟨carry, rfl⟩, (r14 _ (by decide)).trans a12, (r14 _ (by decide)).trans a13⟩

/-- **One digest**: at most 97 steps and 249 cycles, hash call included. -/
theorem try_run (s : MachineState) (hpc : s.pc = mP 57) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (hb : BufAt s msg) (ht : trial < 2 ^ 26) :
    SimRun signImage s (hQuery (wireHMsg (rAt r0 trial) msg)) 97 (fun t ans c => Verdict t t3 b3 b2 ans ∧ Env t seed msg t3 r0 trial rej b3 b2 ∧ BufAt t msg ∧
      t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ c.cycles ≤ 249) := by
  obtain ⟨u, s1, p1, v1, v5, v10, v11, v12, r1, w1, w2, m1⟩ := salt_run s hpc h.rg (by omega)
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 143 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have b1 : BufAt u msg := hb.frame fun a ha => m1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hq : hashInput u = wireHMsg (rAt r0 trial) msg := by
    unfold wireHMsg
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide)
    obtain ⟨t1, t2, t3⟩ := b1
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [t1, w1, w2, t2 0 (by decide), t2 1 (by decide), t2 2 (by decide), t2 3 (by decide), t3]
  refine srun (m := 84) s1 ?_ (by decide)
  refine (SimRun.of_hash hf v5 hva hq).then_steps_var (M := 83) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [v12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = mP 144 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  obtain ⟨z', sRet, pRet, rRet, mRet⟩ := hash_r_ret z hzp
  have pRet' : z'.pc = mP 63 := pRet.trans (by rw [hzr, v1]; decide)
  have s2 := m_steps 63 1 t106 (by decide) z' pRet' trivial
  have p2 : (t106.res.toState z').pc = SG_PC_check_hmsg := rfl
  have q1 : (t106.res.toState z').getReg .x1 = mP 64 := rfl
  have r2 : RegsPreserved [.x1] z' (t106.res.toState z') := SymState.regsPreserved rfl z' _
  have m2 : ∀ a, (t106.res.toState z').getMem a = z'.getMem a := fun a => rfl
  generalize t106.res.toState z' = y at *
  have rY : RegsPreserved bClob s y := fun r hr => by
    rw [r2.mono (c₂ := bClob) (by decide) r hr, rRet r (by simp), hzr, r1.mono (c₂ := bClob) (by decide) r hr]
  have mY : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s y := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m2, mRet, hwo a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have eY : Env y seed msg t3 r0 trial rej b3 b2 := h.frame rY fun a ha => mY a (by
    have hR : RODATA_LO = 0xfffa70 := rfl
    have hM : RO_MS = 0xffe7f0 := rfl
    have h0 : RO_R0 = 0xffe4f0 := rfl
    unfold Prot at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have bY : BufAt y msg := hb.frame fun a ha => mY a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have w1Y : y.getMem 0x1008#64 = saltLo r0 trial := by rw [m2, mRet, hwo _ (by decide), w1]
  have w2Y : y.getMem 0x1010#64 = saltHi r0 trial := by rw [m2, mRet, hwo _ (by decide), w2]
  have oY : HoutAt y ans := fun i hi => by
    rw [m2, mRet]; interval_cases i
    exacts [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  obtain ⟨x, k, cyc, hk, hcyc, s3, ⟨p3, r3, m3⟩, hd⟩ := checkHmsg_spec codeAt_SG_check_hmsg y p2 (GpRun.GpOk.of_regsPreserved h.rg.gp rY (by decide) (by decide)) ans eY.fx.ro oY
  rw [q1] at p3
  have m3' : ∀ a, x.getMem a = y.getMem a := fun a => m3 a (by simp)
  obtain ⟨t, k', hk', s4, hV, r4, m4⟩ := verdict_run x (p3.trans (by decide)) (eY.frame (r3.mono (by decide)) fun a _ => m3' a) ans (fun i hi => (m3' _).trans (oY i hi)) hd
  have r34 := r3.trans r4 (c := bClob) (by decide) (by decide)
  have m34 : ∀ a, t.getMem a = y.getMem a := fun a => (m4 a).trans (m3' a)
  refine ⟨_, _, t, ?_, ((sRet.trans s2).trans s3).trans s4, hV, eY.frame r34 fun a _ => m34 a, bY.frame fun a _ => m34 a,
    (m34 _).trans w1Y, (m34 _).trans w2Y, ?_⟩
  · change 1 + 1 + k + k' ≤ 83; omega
  · change 12 + (ORACLE_QUERY_RISCV_CYCLES * (wireHMsg (rAt r0 trial) msg).blocks + (1 + 1 + cyc + k')) ≤ 249
    rw [blocks_wireHMsg]; unfold ORACLE_QUERY_RISCV_CYCLES; omega

end ShrincsGolfCandidate.S2769.Machine.SgTop
