import ShrincsGolfCandidate.Match.Machine.SignTopEnv
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # Lane S0: cold helpers (`copy_msg`, `prep`, `bm`) and native salt-search loop (`CODE_sg_salt_loop`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Cold helpers in `CODE_sg_start_cold` -/

shrincs_block tPrep := symRun { noAlias := true } (mC 63 4) (mP 63) 60
shrincs_block tCopy := symRun { noAlias := true } (mC 164 9) (mP 164) 60
shrincs_block tBm   := symRun {} (rawMC 152 7) (rawMP 152) 60

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- The salt in two registers. -/
def saltLo (r0 : MRVal) (i : Nat) : Word := (rAtM r0 i).extractLsb' 0 64
def saltHi (r0 : MRVal) (i : Nat) : Word := ((rAtM r0 i).extractLsb' 64 SALT_HI).setWidth 64

/-- `copy_msg` helper (cold `CODE_sg_start_cold`, words 115..123). -/
theorem copy_msg_run (s : MachineState) (hpc : s.pc = mP 164) (hgp : s.getReg .x3 = 0x1000#64) (msg : Message) (h : MsgInMem s msg) :
    ∃ t, SafeSteps coldSignImage s 9 9 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      RegsPreserved [.x6] s t ∧ MemEqOutside [(0x1018, 0x1038)] s t := by
  refine ⟨_, m_steps_na 164 9 tCopy (by decide) s hpc (by
      simp only [Result.obligsSafe, tCopy.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp,
        safeAccessValid, accessValid, rangeValid, MEMORY_BYTES, SafeWord, VM_LO, VM_HI]; decide), rfl,
    fun i hi => ?_, SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · rw [← h i hi]; interval_cases i <;> simp [Result.toState_getMem, memEval, tCopy.res, Addr.eval, E.eval, hgp]
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [tCopy.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, hgp] at h0

/-- `sg_prep_hbuf` (cold `mP 63..66` + `copy_msg`). -/
theorem prep_run (s : MachineState) (hpc : s.pc = mP 63) (hgp : s.getReg .x3 = 0x1000#64) (msg : Message) (h : MsgInMem s msg) :
    ∃ t, SafeSteps coldSignImage s 13 13 t ∧ t.pc = mP 67 ∧ BufAt t msg ∧
      RegsPreserved [.x1, .x5, .x6] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have s1 := m_steps_na 63 4 tPrep (by decide) s hpc (by
    simp only [Result.obligsSafe, tPrep.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp,
      safeAccessValid, accessValid, rangeValid, MEMORY_BYTES, SafeWord, VM_LO, VM_HI]; decide)
  set u := tPrep.res.toState s with hu
  have pu : u.pc = mP 164 := rfl
  have x1u : u.getReg .x1 = mP 67 := rfl
  have r1 : RegsPreserved [.x1, .x5] s u := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1000, 0x1040)] s u := SymState.memEqOutside s _ fun kv hkv a ha => by
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [tPrep.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, hgp] at h0
  have u0 : u.getMem 0x1000#64 = 3#64 := by simp [hu, Result.toState_getMem, memEval, tPrep.res, Addr.eval, E.eval, hgp]
  have u56 : u.getMem 0x1038#64 = 0#64 := by simp [hu, Result.toState_getMem, memEval, tPrep.res, Addr.eval, E.eval, hgp]
  have hmsu : MsgInMem u msg := fun i hi => (m1 _ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h i hi)
  obtain ⟨t, s2, p2, hm2, r2, m2⟩ := copy_msg_run u pu ((r1 .x3 (by decide)).trans hgp) msg hmsu
  have m2' : MemEqOutside [(0x1000, 0x1040)] u t := fun a ha => m2 a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)
  refine ⟨t, s1.trans s2, p2.trans (by rw [x1u]; decide),
    ⟨(m2 _ (by decide)).trans u0, hm2, (m2 _ (by decide)).trans u56⟩,
    r1.trans r2 (by decide) (by decide), m1.trans m2'⟩

/-- Word of bit `i` of a bitmap. -/
theorem bitA (i base : Nat) (hi : i < 2 ^ 30) : (BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
  rw [bv_shr_ofNat_eq i 6 (by omega), bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem bitOK (i base : Nat) (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) : accessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)

/-- Leaves of layers 3 and 2 as one number. -/
theorem idx2 {a b : Nat} (ha : a < 512) (hb : b < 512) : BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 512 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega

/-- Shared bitmap helper `bm` in `CODE_sg_start_cold` (`rawMP 152`, 7 words). -/
theorem bm_run (s : MachineState) (hpc : s.pc = rawMP 152) {i base : Nat} (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 i) (h7 : s.getReg .x7 = BitVec.ofNat 64 base) :
    ∃ t, SafeSteps coldSignImage s 7 7 t ∧ t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 8 * (i / 64)) ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ∧
      t.getReg .x31 = 1#64 <<< ((BitVec.ofNat 64 i).toNat % 64) ∧
      RegsPreserved [.x6, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hA : BitVec.ofNat 64 base + (BitVec.ofNat 64 i >>> 6) <<< 3 = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
    rw [BitVec.add_comm]; exact bitA i base (by omega)
  refine ⟨_, raw_m_steps 152 7 tBm (by decide) s hpc ?_, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩
  · simp only [Result.obligsSafe, tBm.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
    exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  · simp only [Result.toState_getReg, tBm.res, RegFile.get, E.eval, BinOp.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA]
  · simp only [Result.toState_getReg, tBm.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
  · simp only [Result.toState_getReg, tBm.res, RegFile.get, E.eval, BinOp.eval, h5]

/-! ### Native salt-search loop (`CODE_sg_salt_loop`, 49 words on `hybridSignImage`) -/

abbrev slP (k : Nat) : Word := SG_PC_sg_salt_loop + BitVec.ofNat 64 (4 * k)
abbrev slC (k n : Nat) : List (BitVec 32) := (CODE_sg_salt_loop.drop k).take n

theorem sl_steps (k n : Nat) {r : Result} (h : symRun {} (slC k n) (slP k) 60 = some r) (hin : k + n ≤ CODE_sg_salt_loop.length)
    (s : MachineState) (hpc : s.pc = slP k) (ho : r.obligs s) : Steps hybridSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_HYB_sg_salt_loop k n hin) s hpc ho

shrincs_block slPro2  := symRun {} (slC 2 6)  (slP 2)  20
shrincs_block slSalt  := symRun {} (slC 8 8)  (slP 8)  20
shrincs_block slChk   := symRun {} (slC 16 1) (slP 16) 10
shrincs_block slBr0   := symRun {} (slC 17 1) (slP 17) 10
shrincs_block slGate0 := symRun {} (slC 18 2) (slP 18) 10
shrincs_block slGate1 := symRun {} (slC 20 1) (slP 20) 10
shrincs_block slGateJ := symRun {} (slC 21 1) (slP 21) 10
shrincs_block slGate2 := symRun {} (slC 22 1) (slP 22) 10
shrincs_block slM3a   := symRun {} (slC 23 3) (slP 23) 10
shrincs_block slM3b   := symRun {} (slC 26 2) (slP 26) 10
shrincs_block slM2a   := symRun {} (slC 28 4) (slP 28) 10
shrincs_block slM2b   := symRun {} (slC 32 2) (slP 32) 10
shrincs_block slHit   := symRun {} (slC 34 3) (slP 34) 10
shrincs_block slNext  := symRun {} (slC 37 2) (slP 37) 10
shrincs_block slRet   := symRun {} (slC 39 3) (slP 39) 10
shrincs_block slBm    := symRun {} (slC 42 7) (slP 42) 20
shrincs_block slEpi   := symRun {} ((CODE_restore.drop 4).take 11) (SG_PC_restore + 16#64) 30

/-- The carry target of the search. -/
abbrev tgt (t3 : Scheme.Top) : Nat → Nat := fun lf3 => (authTopStrip (topSib t3 lf3)).2

/-- Pure salt-search prefix over `fuel` trials: returns the first un-memoized good digest, or `none`. -/
def findNextSaltM (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × BitVec 256 × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, trial => do
    let ans ← hQuery (wireHMsg (widen (rAtM r0 trial)) msg)
    match decodeHMsgTarget (tgt t3) ans with
    | none => findNextSaltM msg t3 r0 b3 b2 fuel (trial + 1)
    | some gd =>
      if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then
        findNextSaltM msg t3 r0 b3 b2 fuel (trial + 1)
      else
        pure (some (trial, ans, gd))

/-- Lightweight register invariant inside `CODE_sg_salt_loop`. -/
structure SlRegs (s : MachineState) (t3 : Scheme.Top) (r0 : MRVal) (trial : Nat) : Prop where
  x3  : s.getReg .x3  = 0x1000#64
  x4  : s.getReg .x4  = 0x1000000#64
  x8  : s.getReg .x8  = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x9  : s.getReg .x9  = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x18 : s.getReg .x18 = BitVec.ofNat 64 trial
  x19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)
  x22 : s.getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T)

/-- Lightweight state invariant inside `CODE_sg_salt_loop`. -/
structure SlEnv (s : MachineState) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (trial : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop where
  ro  : RodataAt s
  m3  : Bits s 0x60000 512 (f3 b3)
  m2  : Bits s 0x61000 (2 ^ 18) (f2 b2)
  buf : BufAt s msg
  rg  : SlRegs s t3 r0 trial

theorem SlEnv.frame {s t : MachineState} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : SlEnv s msg t3 r0 trial b3 b2) (hr : RegsPreserved callerClob s t)
    (hm : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t) : SlEnv t msg t3 r0 trial b3 b2 := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have e : ∀ a : Word, a.toNat < 0x1008 ∨ 0x1018 ≤ a.toNat ∧ a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨fun i hi => (e _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.ro i hi),
    h.m3.frame (by decide) fun a h1 h2 => e a (by omega),
    h.m2.frame (by decide) fun a h1 h2 => e a (by omega),
    h.buf.frame fun a ha => e a (by omega),
    ⟨(hr _ (by decide)).trans h.rg.x3, (hr _ (by decide)).trans h.rg.x4, (hr _ (by decide)).trans h.rg.x8,
     (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18, (hr _ (by decide)).trans h.rg.x19,
     (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23⟩⟩

theorem sl_bm_run (s : MachineState) (hpc : s.pc = slP 42) {i base : Nat} (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 i) (h7 : s.getReg .x7 = BitVec.ofNat 64 base) :
    ∃ t, Steps hybridSignImage s 7 7 t ∧ t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 8 * (i / 64)) ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ∧
      t.getReg .x31 = 1#64 <<< ((BitVec.ofNat 64 i).toNat % 64) ∧
      RegsPreserved [.x6, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hA : BitVec.ofNat 64 base + (BitVec.ofNat 64 i >>> 6) <<< 3 = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
    rw [BitVec.add_comm]; exact bitA i base (by omega)
  refine ⟨_, sl_steps 42 7 slBm (by decide) s hpc ?_, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩
  · simp only [Result.obligs, slBm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · simp only [Result.toState_getReg, slBm.res, RegFile.get, E.eval, BinOp.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA]
  · simp only [Result.toState_getReg, slBm.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
  · simp only [Result.toState_getReg, slBm.res, RegFile.get, E.eval, BinOp.eval, h5]

theorem sl_memo3_run (s : MachineState) (hpc : s.pc = slP 23) {i : Nat} (hi : i < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i) {f : Nat → Bool} (hb : Bits s 0x60000 512 f) :
    ∃ t, Steps hybridSignImage s 12 12 t ∧ t.pc = (if f i then slP 37 else slP 28) ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := sl_steps 23 3 slM3a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (slM3a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (slM3a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (slM3a.res.toState s).pc = slP 42 := by simp [Result.toState_pc, slM3a.res, E.eval]; decide
  obtain ⟨u, s2, p2, _, u28, u31, r2, m2⟩ := sl_bm_run (slM3a.res.toState s) p1 (i := i) (base := 0x60000) (by omega) (by decide) (by decide) h12 rfl
  have p2' : u.pc = slP 26 := p2.trans (by change (slM3a.res.toState s).getReg .x30 &&& ~~~1#64 = _; simp [Result.toState_getReg, slM3a.res, RegFile.get, E.eval]; decide)
  have s3 := sl_steps 26 2 slM3b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (slM3b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_, (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then slP 37 else slP 28) = _
  rw [u28, m1, u31, bit_test_mask, hb i hi]

theorem sl_memo2_run (s : MachineState) (hpc : s.pc = slP 28) {i j : Nat} (hi : i < 512) (hj : j < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 j) {f : Nat → Bool} (hb : Bits s 0x61000 (2 ^ 18) f) :
    ∃ t, Steps hybridSignImage s 13 13 t ∧ t.pc = (if f (i * 512 + j) then slP 37 else slP 34) ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := sl_steps 28 4 slM2a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (slM2a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (slM2a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (slM2a.res.toState s).pc = slP 42 := by simp [Result.toState_pc, slM2a.res, E.eval]; decide
  have h5 : (slM2a.res.toState s).getReg .x5 = BitVec.ofNat 64 (i * 512 + j) := by
    change s.getReg .x12 <<< 9 ||| s.getReg .x13 = _; rw [h12, h13, idx2 hi hj]
  obtain ⟨u, s2, p2, _, u28, u31, r2, m2⟩ := sl_bm_run (slM2a.res.toState s) p1 (i := i * 512 + j) (base := 0x61000) (by omega) (by decide) (by decide) h5 rfl
  have p2' : u.pc = slP 32 := p2.trans (by change (slM2a.res.toState s).getReg .x30 &&& ~~~1#64 = _; simp [Result.toState_getReg, slM2a.res, RegFile.get, E.eval]; decide)
  have s3 := sl_steps 32 2 slM2b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (slM2b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_, (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then slP 37 else slP 34) = _
  rw [u28, m1, u31, bit_test_mask, hb _ (by omega)]

theorem sl_gate_run (s : MachineState) (hpc : s.pc = slP 18) {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat} (h : SlRegs s t3 r0 trial) {lf c : Nat} (hlf : lf < 412)
    (hc : c < 2 ^ 64) (h11 : s.getReg .x11 = BitVec.ofNat 64 c) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    ∃ t k, k ≤ 4 ∧ Steps hybridSignImage s k k t ∧ t.pc = (if c = (authTopStrip (topSib t3 lf)).2 then slP 23 else slP 37) ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hT : ∀ x : Nat, x % HMSG_T < 2 ^ 64 := fun x => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have tr : ∀ (σ : SymState) (v : MachineState) (pc : Word), regFilePreserved [] σ.regs = true → RegsPreserved [.x5] s v → RegsPreserved [.x5] s (σ.toState v pc) :=
    fun σ v pc h hv => hv.trans (SymState.regsPreserved h v pc) (fun _ h => h) (by decide)
  have s1 := sl_steps 18 2 slGate0 (by decide) s hpc trivial
  have p1 : (slGate0.res.toState s).pc = if lf / 256 = 0 then slP 20 else slP 22 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then slP 22 else slP 20) = _
    rw [h12, bv_shr_ofNat_eq lf 8 (by omega)]
    by_cases h0 : lf / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show lf / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved [.x5] s (slGate0.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (slGate0.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize slGate0.res.toState s = u at *
  rw [topStrip t3 hlf]
  by_cases h0 : lf / 256 = 0
  · rw [if_pos h0] at p1 ⊢
    have s2 := sl_steps 20 1 slGate1 (by decide) u p1 trivial
    have p2 : (slGate1.res.toState u).pc = if c = TA t3 1 % HMSG_T then slP 21 else slP 37 := by
      change (if u.getReg .x11 != u.getReg .x23 then slP 37 else slP 21) = _
      rw [r1 _ (by decide), r1 _ (by decide), h11, h.x23]
      by_cases h1 : c = TA t3 1 % HMSG_T
      · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
      · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]
    by_cases h1 : c = TA t3 1 % HMSG_T
    · rw [if_pos h1] at p2 ⊢
      exact ⟨_, 4, le_rfl, (s1.trans s2).trans (sl_steps 21 1 slGateJ (by decide) _ p2 trivial), rfl, tr _ _ _ rfl (tr _ _ _ rfl r1), m1⟩
    · rw [if_neg h1] at p2 ⊢
      exact ⟨_, 3, by decide, s1.trans s2, p2, tr _ _ _ rfl r1, m1⟩
  · rw [if_neg h0] at p1 ⊢
    refine ⟨_, 3, by decide, s1.trans (sl_steps 22 1 slGate2 (by decide) u p1 trivial), ?_, tr _ _ _ rfl r1, m1⟩
    change (if u.getReg .x11 != u.getReg .x22 then slP 37 else slP 23) = _
    rw [r1 _ (by decide), r1 _ (by decide), h11, h.x22]
    by_cases h1 : c = TA t3 0 % HMSG_T
    · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
    · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]

def SlVerdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = slP 37
  | some gd => if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = slP 37 else
      t.pc = slP 34 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val

theorem sl_verdict_run (s : MachineState) (hpc : s.pc = slP 17) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : SlEnv s msg t3 r0 trial b3 b2) (ans : BitVec 256) (ho : HoutAt s ans)
    (hd : match decodeHMsg ans with
      | none => s.getReg .x10 = 0#64
      | some (gd, carry) => s.getReg .x10 = 1#64 ∧ s.getReg .x11 = BitVec.ofNat 64 carry ∧ s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 30 ∧ Steps hybridSignImage s k k t ∧ SlVerdict t t3 b3 b2 ans ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps hybridSignImage s 1 1 (slBr0.res.toState s) := sl_steps 17 1 slBr0 (by decide) s hpc trivial
  have p1 : (slBr0.res.toState s).pc = if s.getReg .x10 == 0#64 then slP 37 else slP 18 := rfl
  have r1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s (slBr0.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (slBr0.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize slBr0.res.toState s = t1 at *
  unfold SlVerdict decodeHMsgTarget
  rcases hD : decodeHMsg ans with _ | ⟨gd, carry⟩ <;> rw [hD] at hd
  · rw [hd] at p1; exact ⟨t1, 1, by decide, s1, p1, r1, m1⟩
  obtain ⟨a10, a11, a12, a13⟩ := hd
  rw [a10] at p1
  have hl : gd.pos.lf0.val < 512 ∧ gd.pos.lf1.val < 992 ∧ gd.pos.lf2.val < 512 ∧ gd.pos.lf3.val < 412 := ⟨gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt⟩
  have hc : carry < 2 ^ 64 := by
    unfold decodeHMsg at hD; split at hD
    · cases hD; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · cases hD
  have e1 := h.frame (r1.mono (by decide)) (fun _ _ => m1 _)
  obtain ⟨t2, k, hk, s2, p2, r2, m2⟩ := sl_gate_run t1 p1 e1.rg hl.2.2.2 hc ((r1 _ (by decide)).trans a11) ((r1 _ (by decide)).trans a12)
  have r12 := r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  dsimp only
  by_cases h1 : carry = tgt t3 gd.pos.lf3.val
  swap
  · rw [if_neg h1] at p2; simp only [if_neg h1]; exact ⟨t2, _, by omega, s1.trans s2, p2, r12, m12⟩
  rw [if_pos h1] at p2; simp only [if_pos h1]
  have e2 := h.frame (r12.mono (by decide)) (fun _ _ => m12 _)
  obtain ⟨t3', s3, p3, r3, m3⟩ := sl_memo3_run t2 p2 (i := gd.pos.lf3.val) (by omega) ((r12 _ (by decide)).trans a12) e2.m3
  have r13 := r12.trans r3 (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)
  have m13 : ∀ a, t3'.getMem a = s.getMem a := fun a => (m3 a).trans (m12 a)
  by_cases h3 : b3.contains gd.pos.lf3.val = true
  · rw [show f3 b3 gd.pos.lf3.val = true from h3, if_pos rfl] at p3
    simp only [h3, Bool.true_or, ↓reduceIte]
    exact ⟨t3', _, by omega, (s1.trans s2).trans s3, p3, r13, m13⟩
  rw [if_neg (show ¬ f3 b3 gd.pos.lf3.val = true from h3)] at p3
  rw [Bool.eq_false_iff.2 h3, Bool.false_or]
  have e3 := h.frame (r13.mono (by decide)) (fun _ _ => m13 _)
  obtain ⟨t4, s4, p4, r4, m4⟩ := sl_memo2_run t3' p3 (i := gd.pos.lf3.val) (j := gd.pos.lf2.val) (by omega) (by omega) ((r13 _ (by decide)).trans a12)
    ((r13 _ (by decide)).trans a13) e3.m2
  have r14 := r13.trans r4 (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)
  have m14 : ∀ a, t4.getMem a = s.getMem a := fun a => (m4 a).trans (m13 a)
  rw [f2, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) / 512 = gd.pos.lf3.val by omega, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) % 512 = gd.pos.lf2.val by omega] at p4
  refine ⟨t4, _, ?_, ((s1.trans s2).trans s3).trans s4, ?_, r14, m14⟩
  · omega
  by_cases h2 : b2.contains (gd.pos.lf3.val, gd.pos.lf2.val) = true
  · rw [if_pos h2] at p4 ⊢; exact p4
  · rw [if_neg h2] at p4 ⊢
    exact ⟨p4, fun i hi => (m14 _).trans (ho i hi), ⟨carry, rfl⟩, (r14 _ (by decide)).trans a12, (r14 _ (by decide)).trans a13⟩

theorem sl_salt_run (s : MachineState) (hpc : s.pc = slP 8) {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat} (h : SlRegs s t3 r0 trial) (ht : trial < 2 ^ 64) :
    ∃ t, Steps hybridSignImage s 8 8 t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x1 = slP 16 ∧
      RegsPreserved [.x1, .x6, .x7] s t ∧ t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ MemEqOutside [(0x1008, 0x1018)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  refine ⟨_, sl_steps 8 8 slSalt (by decide) s hpc (by simp [Result.obligs, slSalt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x3, accessValid, rangeValid, MEMORY_BYTES]), rfl, rfl,
    SymState.regsPreserved rfl s _, ?_, ?_, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · simp only [Result.toState_getMem, memEval, slSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, show (4096#64 : Word) + 8#64 = 4104#64 from rfl,
      show (4104#64 : Word) = 4112#64 ↔ False from by decide, ite_false, ite_true]
    rw [h.x8, h.x18]; exact e1
  · simp only [Result.toState_getMem, memEval, slSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, ite_true]
    rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [slSalt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, h.x3] at h0

theorem sl_next_run (s : MachineState) (hpc : s.pc = slP 37) {trial : Nat} (ht : trial < 2 ^ 26) (h18 : s.getReg .x18 = BitVec.ofNat 64 trial)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)) :
    ∃ t, Steps hybridSignImage s 2 2 t ∧ t.pc = (if trial + 1 < 2 ^ 26 then slP 8 else slP 39) ∧
      t.getReg .x18 = BitVec.ofNat 64 (trial + 1) ∧ RegsPreserved [.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : s.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [h18]; exact bv_ofNat_add ..
  refine ⟨_, sl_steps 37 2 slNext (by decide) s hpc trivial, ?_, e, SymState.regsPreserved rfl s _, fun a => rfl⟩
  change (if (s.getReg .x18 + 1#64).ult (s.getReg .x19) then slP 8 else slP 39) = _
  rw [e, h19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
  by_cases h : trial + 1 < 2 ^ 26
  · rw [if_pos h, if_pos (decide_eq_true h)]
  · rw [if_neg h, if_neg (by rw [decide_eq_true_eq]; exact h)]

/-- One digest inside `CODE_sg_salt_loop`: at most 96 steps and 247 cycles, hash call included. -/
theorem sl_try_run (s : MachineState) (hpc : s.pc = slP 8) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : SlEnv s msg t3 r0 trial b3 b2) (ht : trial < 2 ^ 26) :
    SimRun hybridSignImage s (hQuery (wireHMsg (widen (rAtM r0 trial)) msg)) 96 (fun t ans c =>
      SlVerdict t t3 b3 b2 ans ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
      t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ c.cycles ≤ 247) := by
  obtain ⟨u, s1, p1, ux1, r1, w1, w2, m1⟩ := sl_salt_run s hpc h.rg (by omega)
  have b1 : BufAt u msg := h.buf.frame fun a ha => m1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  let ws : Nat → Word := fun j =>
    match j with
    | 0 => 3#64 | 1 => saltLo r0 trial | 2 => saltHi r0 trial
    | 3 => msg.extractLsb' 0 64 | 4 => msg.extractLsb' 64 64 | 5 => msg.extractLsb' 128 64 | 6 => msg.extractLsb' 192 64 | _ => 0#64
  have hws : mkQuery 1 le_rfl ws = wireHMsg (widen (rAtM r0 trial)) msg := by
    unfold wireHMsg; congr 1; funext j
    match j with
    | 1 => exact (widen_lo _).symm
    | 2 => exact (widen_hi _).symm
    | 0 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  have hwu : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j := by
    obtain ⟨t1, t2, t3'⟩ := b1
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [t1, w1, w2, t2 0 (by decide), t2 1 (by decide), t2 2 (by decide), t2 3 (by decide), t3']
  have hgo := hash64Go_spec codeAt_HYB_hash_merge_m u p1 ((r1 .x3 (by decide)).trans h.rg.x3) ws hwu
  rw [hws] at hgo
  refine srun (m := 88) s1 ?_ (by decide)
  refine hgo.then_steps_var (M := 82) ?_
  rintro z ans c1 ⟨hzp, _, _, _, _, hw0, hw1, hw2, hw3, hzr, hwo, rfl⟩ _
  rw [ux1] at hzp
  replace hzp : z.pc = slP 16 := hzp.trans (by decide)
  have s2 := sl_steps 16 1 slChk (by decide) z hzp trivial
  have p2 : (slChk.res.toState z).pc = SG_PC_check_hmsg := rfl
  have q1 : (slChk.res.toState z).getReg .x1 = slP 17 := rfl
  have r2 : RegsPreserved [.x1] z (slChk.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ a, (slChk.res.toState z).getMem a = z.getMem a := fun a => rfl
  generalize slChk.res.toState z = y at *
  have rY : RegsPreserved callerClob s y := fun r hr => by
    rw [r2.mono (c₂ := callerClob) (by decide) r hr, hzr.mono (c₂ := callerClob) (by decide) r hr, r1.mono (c₂ := callerClob) (by decide) r hr]
  have mY : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s y := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m2, hwo a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have wy1 : y.getMem 0x1008#64 = saltLo r0 trial := by rw [m2, hwo _ (by decide), w1]
  have wy2 : y.getMem 0x1010#64 = saltHi r0 trial := by rw [m2, hwo _ (by decide), w2]
  have eY : SlEnv y msg t3 r0 trial b3 b2 := h.frame rY mY
  have oY : HoutAt y ans := fun i hi => by rw [m2]; interval_cases i; exacts [hw0, hw1, hw2, hw3]
  obtain ⟨x, k, cyc, hk, hcyc, s3, ⟨p3, r3, m3⟩, hd⟩ := checkHmsg_spec codeAt_HYB_check_hmsg y p2 eY.rg.x3 eY.rg.x4 ans eY.ro oY
  rw [q1] at p3
  have m3' : ∀ a, x.getMem a = y.getMem a := fun a => m3 a (by simp)
  obtain ⟨t, k', hk', s4, hV, r4, m4⟩ := sl_verdict_run x (p3.trans (by decide)) (eY.frame (r3.mono (by decide)) (fun _ _ => m3' _)) ans (fun i hi => (m3' _).trans (oY i hi)) hd
  have r34 := r3.trans r4 (c := callerClob) (by decide) (by decide)
  have m34 : ∀ a, t.getMem a = y.getMem a := fun a => (m4 a).trans (m3' a)
  refine ⟨_, _, t, ?_, (s2.trans s3).trans s4, hV, rY.trans r34 (fun _ h => h) (fun _ h => h),
    fun a ha => (m34 a).trans (mY a ha), (m34 _).trans wy1, (m34 _).trans wy2, ?_⟩
  · change 1 + k + k' ≤ 82; omega
  · change 8 + (5 + ORACLE_QUERY_RISCV_CYCLES + (1 + cyc + k')) ≤ 247
    unfold ORACLE_QUERY_RISCV_CYCLES; omega

/-- Number of salt trials actually executed by `findNextSaltM`. -/
def saltUsed (fuel trial : Nat) : Option (Nat × BitVec 256 × GoodDigest) → Nat
  | none => fuel
  | some (tr, _, _) => tr - trial + 1

/-- Inner loop of `CODE_sg_salt_loop` (`slP 8` -> `slP 39`), matching `findNextSaltM` over `fuel` trials. -/
theorem saltLoop_inner {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {b3 : List Nat} {b2 : List (Nat × Nat)} :
    ∀ fuel trial s, trial + fuel = 2 ^ 26 → 0 < fuel → s.pc = slP 8 → SlEnv s msg t3 r0 trial b3 b2 →
      SimRun hybridSignImage s (findNextSaltM msg t3 r0 b3 b2 fuel trial) (fuel * 100 + 3) (fun t o c =>
        t.pc = slP 39 ∧ RegsPreserved (.x18 :: callerClob) s t ∧ MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
        c.steps ≤ saltUsed fuel trial o * 100 + 3 ∧ c.cycles ≤ saltUsed fuel trial o * 249 + 3 ∧
        match o with
        | none => t.getReg .x18 = BitVec.ofNat 64 (2 ^ 26)
        | some (tr, ans, gd) =>
          trial ≤ tr ∧ tr < 2 ^ 26 ∧ t.getReg .x18 = BitVec.ofNat 64 tr ∧
          t.getReg .x11 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          HoutAt t ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          t.getMem 0x1008#64 = saltLo r0 tr ∧ t.getMem 0x1010#64 = saltHi r0 tr) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h0; omega
  | succ fuel ih =>
    intro trial s hf _ hpc hE
    have ht : trial < 2 ^ 26 := by omega
    have skip : ∀ t c, t.pc = slP 37 → RegsPreserved callerClob s t → MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t → c.steps ≤ 96 → c.cycles ≤ 247 →
        SimRun hybridSignImage t (findNextSaltM msg t3 r0 b3 b2 fuel (trial + 1)) (2 + (fuel * 100 + 3))
          (fun u o c' =>
            u.pc = slP 39 ∧ RegsPreserved (.x18 :: callerClob) s u ∧ MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u ∧
            (ExecCost.add c c').steps ≤ saltUsed (fuel + 1) trial o * 100 + 3 ∧
            (ExecCost.add c c').cycles ≤ saltUsed (fuel + 1) trial o * 249 + 3 ∧
            match o with
            | none => u.getReg .x18 = BitVec.ofNat 64 (2 ^ 26)
            | some (tr, ans, gd) =>
              trial ≤ tr ∧ tr < 2 ^ 26 ∧ u.getReg .x18 = BitVec.ofNat 64 tr ∧
              u.getReg .x11 = BitVec.ofNat 64 gd.pos.lf3.val ∧ u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf2.val ∧
              HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
              u.getMem 0x1008#64 = saltLo r0 tr ∧ u.getMem 0x1010#64 = saltHi r0 tr) := by
      intro t c pt rt mt hcs hc
      have eT := hE.frame rt mt
      obtain ⟨u, s1, p1, u18, r1, m1⟩ := sl_next_run t pt ht eT.rg.x18 eT.rg.x19
      have rsu : RegsPreserved (.x18 :: callerClob) s u :=
        (rt.mono (by decide)).trans (r1.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have msu : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u := fun a ha => (m1 a).trans (mt a ha)
      by_cases h0 : fuel = 0
      · subst h0
        rw [if_neg (by omega)] at p1
        rw [show trial + 1 = 2 ^ 26 by omega] at u18
        exact sdone s1 ⟨p1, rsu, msu, by simp only [ExecCost.add, saltUsed]; omega, by simp only [ExecCost.add, saltUsed]; omega, u18⟩ (by omega)
      · rw [if_pos (by omega)] at p1
        have q : ∀ r, r ≠ Reg.x18 → u.getReg r = t.getReg r := fun r hr => r1 r (by simpa using hr)
        have eU : SlEnv u msg t3 r0 (trial + 1) b3 b2 :=
          ⟨fun i hi => (m1 _).trans (eT.ro i hi), eT.m3.frame (by decide) fun a _ _ => m1 a, eT.m2.frame (by decide) fun a _ _ => m1 a,
           eT.buf.frame fun a _ => m1 a,
           ⟨(q _ (by decide)).trans eT.rg.x3, (q _ (by decide)).trans eT.rg.x4, (q _ (by decide)).trans eT.rg.x8,
            (q _ (by decide)).trans eT.rg.x9, u18, (q _ (by decide)).trans eT.rg.x19,
            (q _ (by decide)).trans eT.rg.x22, (q _ (by decide)).trans eT.rg.x23⟩⟩
        refine srun s1 ((ih (trial + 1) u (by omega) (by omega) p1 eU).conseq le_rfl ?_) le_rfl
        rintro v o c' ⟨vp, vr, vm, vs, vc, vo⟩ _
        have hsu : saltUsed (fuel + 1) trial o = saltUsed fuel (trial + 1) o + 1 := by
          cases o with
          | none => rfl
          | some x => obtain ⟨tr, _, _⟩ := x; have := vo.1; simp only [saltUsed]; omega
        refine ⟨vp, rsu.trans vr (fun _ h => h) (fun _ h => h), fun a ha => (vm a ha).trans (msu a ha),
          by rw [hsu]; simp only [ExecCost.add] at vs ⊢; omega,
          by rw [hsu]; simp only [ExecCost.add] at vc ⊢; omega, ?_⟩
        cases o with
        | none => exact vo
        | some x => obtain ⟨tr, ans, gd⟩ := x; exact ⟨by omega, vo.2⟩
    unfold findNextSaltM
    refine ((sl_try_run s hpc hE ht).bind (m₂ := 2 + (fuel * 100 + 3)) fun t ans c ⟨hV, rt, mt, w1, w2, hc⟩ hcs => ?_).conseq (by omega)
      (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    unfold SlVerdict at hV
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => rw [hd] at hV; exact skip t c hV rt mt hcs hc
    | some gd =>
      rw [hd] at hV; dsimp only at hV ⊢
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hV ⊢; exact skip t c hV rt mt hcs hc
      rw [if_neg hm] at hV ⊢
      obtain ⟨pt, ho, hdec, h12, h13⟩ := hV
      have sHit : Steps hybridSignImage t 3 3 (slHit.res.toState t) := sl_steps 34 3 slHit (by decide) t pt trivial
      have rHit : RegsPreserved [.x11, .x12] t (slHit.res.toState t) := SymState.regsPreserved rfl t _
      have mHit : ∀ a, (slHit.res.toState t).getMem a = t.getMem a := fun _ => rfl
      refine sdone sHit ⟨rfl, (rt.mono (by decide)).trans (rHit.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a ha => (mHit a).trans (mt a ha),
        by simp only [ExecCost.add, saltUsed]; omega, by simp only [ExecCost.add, saltUsed]; omega,
        le_rfl, ht, (rHit .x18 (by decide)).trans ((rt .x18 (by decide)).trans hE.rg.x18),
        h12, h13, fun i hi => (mHit _).trans (ho i hi), hdec, (mHit _).trans w1, (mHit _).trans w2⟩ (by omega)

/-- **Native `CODE_sg_salt_loop` specification** (`49w` on `hybridSignImage`):
    runs up to `fuel` salt trials at native 1x speed, returning `(s2_out, lf3, lf2)` in `(a0, a1, a2)`. -/
theorem saltLoop_spec (s : MachineState) (hpc : s.pc = SG_PC_sg_salt_loop)
    {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {b3 : List Nat} {b2 : List (Nat × Nat)}
    {fuel trial : Nat} (hf : trial + fuel = 2 ^ 26) (hf0 : 0 < fuel)
    (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 trial)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 26))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (TA t3 0 % HMSG_T))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (TA t3 1 % HMSG_T))
    (hro : RodataAt s) (hm3 : Bits s 0x60000 512 (f3 b3)) (hm2 : Bits s 0x61000 (2 ^ 18) (f2 b2))
    (hbuf : BufAt s msg) (hsp : StackMS s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    SimRun hybridSignImage s (findNextSaltM msg t3 r0 b3 b2 fuel trial) (fuel * 100 + 36) (fun t o c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060), stk s 80] s t ∧
      c.steps ≤ saltUsed fuel trial o * 100 + 36 ∧
      c.cycles ≤ saltUsed fuel trial o * 249 + 36 ∧
      match o with
      | none => t.getReg .x10 = BitVec.ofNat 64 (2 ^ 26)
      | some (tr, ans, gd) =>
        trial ≤ tr ∧ tr < 2 ^ 26 ∧ t.getReg .x10 = BitVec.ofNat 64 tr ∧
        t.getReg .x11 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        HoutAt t ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        t.getMem 0x1008#64 = saltLo r0 tr ∧ t.getMem 0x1010#64 = saltHi r0 tr) := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 80 := ⟨(s.getReg .x2).toNat - 80, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 80) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨u1, st1, p1, u1_sp, r1, sl1, ou1⟩ := SgSave.pro_spec (CodeAt.sub codeAt_HYB_sg_salt_loop 0 2 (by decide +kernel)) 4 (by decide)
    0xfb0#12 0x1ff028#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 80 _ hspF (by decide) (by decide) (by omega)) (by omega) (by omega)
  have m1 : MemEqOutside [stk s 80] s u1 := by
    have h := SgSave.save_out (F := F) (j := 4) (by omega) ou1 80 (by decide)
    simpa only [stk, hFn, show F + 80 - 80 = F by omega] using h
  have st2 : Steps hybridSignImage u1 6 6 (slPro2.res.toState u1) := sl_steps 2 6 slPro2 (by decide) u1 p1 trivial
  set u2 := slPro2.res.toState u1 with hu2
  have r2 : RegsPreserved [.x8, .x9, .x18, .x19, .x22, .x23] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := fun _ => rfl
  have m12 : MemEqOutside [stk s 80] s u2 := fun a ha => (m2 a).trans (m1 a ha)
  have hstk_out : ∀ a : Word, a.toNat < F ∨ F + 80 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha =>
    m12 a (by simp only [stk, hFn, show F + 80 - 80 = F by omega, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have e2 : SlEnv u2 msg t3 r0 trial b3 b2 :=
    ⟨fun i hi => (hstk_out _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi),
     hm3.frame (by decide) fun a h1 h2 => hstk_out a (by omega),
     hm2.frame (by decide) fun a h1 h2 => hstk_out a (by omega),
     hbuf.frame fun a ha => hstk_out a (by omega),
     ⟨(r2 .x3 (by decide)).trans ((r1 .x3 (by decide) (by decide)).trans h3),
      (r2 .x4 (by decide)).trans ((r1 .x4 (by decide) (by decide)).trans h4),
      (r1 .x10 (by decide) (by decide)).trans h10,
      (r1 .x11 (by decide) (by decide)).trans h11,
      (r1 .x12 (by decide) (by decide)).trans h12,
      (r1 .x13 (by decide) (by decide)).trans h13,
      (r1 .x14 (by decide) (by decide)).trans h14,
      (r1 .x15 (by decide) (by decide)).trans h15⟩⟩
  refine srun (m := (fuel * 100 + 3) + 15) (st1.trans st2) ?_ (by omega)
  refine (saltLoop_inner fuel trial u2 hf hf0 rfl e2).then_steps_var (M := 15) ?_
  rintro u3 o c ⟨p3, r3, m3, hs3, hc3, ho3⟩ _
  have st4 := sl_steps 39 3 slRet (by decide) u3 p3 trivial
  set u4 := slRet.res.toState u3 with hu4
  have u4_sp : u4.getReg .x2 = BitVec.ofNat 64 F := (r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans u1_sp)
  have u4_t0 : u4.getReg .x5 = BitVec.ofNat 64 (F + 80) := by
    change u3.getReg .x2 + 80#64 = _
    rw [(r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans u1_sp), bv_ofNat_add]
  have u4_pc : u4.pc = SG_PC_restore + 16#64 := by simp [hu4, Result.toState_pc, slRet.res, E.eval]; decide
  have u4_a0 : u4.getReg .x10 = u3.getReg .x18 := rfl
  have u4_a1 : u4.getReg .x11 = u3.getReg .x11 := rfl
  have u4_a2 : u4.getReg .x12 = u3.getReg .x12 := rfl
  have hobl_epi : slEpi.res.obligs u4 := by
    simp only [Result.obligs, slEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u4_sp]
    repeat' constructor
    all_goals first | exact True.intro | (rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)) | (rw [bv_ofNat_add]; exact accessValid_of_align8 (by omega) (by omega))
  have st5 := symRun_sound slEpi (CodeAt.sub codeAt_HYB_restore 4 11 (by decide)) u4 u4_pc hobl_epi
  set t := slEpi.res.toState u4 with ht_def
  have rRet : RegsPreserved [.x5, .x10] u3 u4 := SymState.regsPreserved rfl u3 _
  have rEpi : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u4 t := SymState.regsPreserved rfl u4 _
  have m45 : ∀ a, t.getMem a = u3.getMem a := fun _ => rfl
  have hslot : ∀ i, 4 ≤ i → i < 13 → u4.getMem (BitVec.ofNat 64 F + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (SgSave.saveReg i) := fun i hi1 hi2 => by
    rw [bv_ofNat_add]
    have hneq : ∀ r ∈ [(0x1008, 0x1018), (0x1040, 0x1060)], (BitVec.ofNat 64 (F + (96 - 8 * i))).toNat < r.1 ∨ r.2 ≤ (BitVec.ofNat 64 (F + (96 - 8 * i))).toNat := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [show u4.getMem _ = u3.getMem _ from rfl, m3 _ hneq, m2, sl1 i hi1 hi2]
  have hrest : ∀ r, r ∉ callerClob → t.getReg r = s.getReg r := by
    intro r hr
    cases r with
    | x2 => change u4.getReg .x5 = _; rw [u4_t0, hspF]
    | x8 =>
      have := hslot 11 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x9 =>
      have := hslot 10 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x18 =>
      have := hslot 9 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x19 =>
      have := hslot 8 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x20 =>
      have := hslot 7 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x21 =>
      have := hslot 6 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x22 =>
      have := hslot 5 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x23 =>
      have := hslot 4 (by decide) (by decide)
      simpa [ht_def, Result.toState_getReg, RegFile.get, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, SgSave.saveReg, SgSave.saveRegs] using this
    | x0 | x3 | x4 | x24 | x25 | x26 | x27 =>
      rw [rEpi _ (by decide), rRet _ (by decide), r3 _ (by decide), r2 _ (by decide), r1 _ (by decide) (by decide)]
    | x1 | x5 | x6 | x7 | x10 | x11 | x12 | x13 | x14 | x15 | x16 | x17 | x28 | x29 | x30 | x31 =>
      exact absurd (by decide) hr
  have ht_pc : t.pc = s.getReg .x1 &&& ~~~1#64 := by
    have := hslot 12 (by decide) (by decide)
    have h0 : u4.getMem (BitVec.ofNat 64 F + 0#64) = s.getReg .x1 := by
      simpa [SgSave.saveReg, SgSave.saveRegs] using this
    simpa [ht_def, Result.toState_pc, slEpi.res, Addr.eval, E.eval, BinOp.eval, u4_sp, BitVec.add_zero] using congrArg (· &&& ~~~1#64) h0
  refine ⟨14, 14, t, by decide, st4.trans st5, ht_pc, hrest, ?_,
    by simp only [ExecCost.add, slPro2.res, slRet.res, slEpi.res] at hs3 ⊢; omega,
    by simp only [ExecCost.add, slPro2.res, slRet.res, slEpi.res] at hc3 ⊢; omega, ?_⟩
  · intro a ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m45, m3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.1⟩),
        m12 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ha.2.2)]
  · cases o with
    | none =>
      exact (rEpi .x10 (by decide)).trans (u4_a0.trans ho3)
    | some x =>
      obtain ⟨tr, ans, gd⟩ := x
      obtain ⟨h1, h2, h18, h11', h12', ho', hdec', hw1', hw2'⟩ := ho3
      exact ⟨h1, h2, (rEpi .x10 (by decide)).trans (u4_a0.trans h18),
        (rEpi .x11 (by decide)).trans (u4_a1.trans h11'),
        (rEpi .x12 (by decide)).trans (u4_a2.trans h12'),
        fun i hi => (m45 _).trans (ho' i hi), hdec', (m45 _).trans hw1', (m45 _).trans hw2'⟩

end ShrincsGolfCandidate.S2769.Machine.SgTop
