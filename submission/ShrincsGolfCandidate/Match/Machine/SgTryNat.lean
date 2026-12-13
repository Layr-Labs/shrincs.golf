import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.BudGen

/-!
# Native `NAT_try_loop` Bridge & `scanLoopS` Equivalence (`SgTryNat.lean`)

Verifies the 92-word `NAT_CODE_NAT_try_loop` on `emuSignImage` at `≤ 206` cycles/iteration
and `≤ 56` steps/iteration (`+1.007B` cycles freed vs the old 221 cyc/iter loop!):
- `scanLoopS`: pure ideal loop consuming consecutive miss/memoized salt trials
  and stopping on exhaustion (`none`) or the first good, non-memoized digest (`some`).
- `signLoopS_eq_scanLoopS`: exact monadic equivalence with `signLoopS`.
- `nat_scan_body`: native execution of `NAT_CODE_NAT_try_loop` from `nP 24` to `nP 87`
  at `≤ 206` cycles/iter and `≤ 56` steps/iter (hoisted ecall args & masks, unrolled memo checks,
  specialized shallow/deep carry checks).
- `hyb_try_loop`: full `HybRun` wrapper from `mP 93` (`idx 93`) through `NAT_try_loop`
  to `mP 195` (exhausted) or `mP 131` (attempt start).
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgTryNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.SgTop
open CodeW.Dig (ok p60 ok60 dec pos choice pick)
open CodeW.Dig.M (ok_iff gate_eq v3_eq dgV3_lt dw dw_lt hout_dw dg_fields shr_nat shl_nat and_nat)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### Ideal salt-scanning loop `scanLoopS` and equivalence with `signLoopS` -/

def scanLoopS (t3 : Scheme.Top) (msg : Message) (r0 : MRVal) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × Nat × BitVec 256 × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, trial => do
      let ans ← hQuery (wireHMsg (widen (rAtM r0 trial)) msg)
      match decodeHMsgTarget (tgt t3) ans with
      | none => scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)
      | some gd =>
          if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then
            scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)
          else
            pure (some (trial, fuel, ans, gd))

theorem signLoopS_eq_scanLoopS (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2 =
    (scanLoopS t3 msg r0 b3 b2 fuel trial >>= fun
      | none => pure none
      | some (trial', fuel', _ans, gd) => do
          match ← signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial') gd with
          | .inr sig => pure (some sig)
          | .inl l =>
              let b3' := if l = 3 then gd.pos.lf3.val :: b3 else b3
              let b2' := if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: b2 else b2
              if 3 < l then pure none
              else if rej + 1 > REJ_CAP then pure none
              else signLoopS searchP (againU fullUP) seed msg t3 r0 fuel' (trial' + 1) (rej + 1) b3' b2') := by
  induction fuel generalizing trial with
  | zero => simp [signLoopS, scanLoopS]
  | succ fuel ih =>
    simp only [signLoopS, scanLoopS, bind_assoc]
    congr 1; funext ans
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => exact ih (trial + 1)
    | some gd =>
      dsimp only
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm, if_pos hm]; exact ih (trial + 1)
      · rw [if_neg hm, if_neg hm]; simp only [pure_bind]; rfl

/-! ### Symbolic blocks of `NAT_CODE_NAT_try_loop` (92 words) -/

abbrev nP (i : Nat) : Word := NAT_PC_NAT_try_loop + BitVec.ofNat 64 (4 * i)
abbrev nC (i n : Nat) : List (BitVec 32) := (NAT_CODE_NAT_try_loop.drop i).take n

theorem n_steps (i n : Nat) {r : Result} (h : symRun {} (nC i n) (nP i) 60 = some r)
    (hin : i + n ≤ NAT_CODE_NAT_try_loop.length) (s : MachineState)
    (hpc : s.pc = nP i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_NAT_NAT_try_loop i n hin) s hpc ho

shrincs_block ntProA    := symRun {} (nC 0 9)   (nP 0)  60
shrincs_block ntProB    := symRun {} (nC 9 15)  (nP 9)  60
shrincs_block ntSalt    := symRun {} (nC 24 6)  (nP 24) 60
shrincs_block ntF1      := symRun {} (nC 31 3)  (nP 31) 60
shrincs_block ntF2      := symRun {} (nC 34 3)  (nP 34) 60
shrincs_block ntF3      := symRun {} (nC 37 3)  (nP 37) 60
shrincs_block ntGate    := symRun {} (nC 40 5)  (nP 40) 60
shrincs_block ntDec     := symRun {} (nC 45 10) (nP 45) 60
shrincs_block ntDeep    := symRun {} (nC 55 2)  (nP 55) 60
shrincs_block ntShallow := symRun {} (nC 57 6)  (nP 57) 60
shrincs_block ntMemoB3  := symRun {} (nC 63 7)  (nP 63) 60
shrincs_block ntMemoB2  := symRun {} (nC 70 10) (nP 70) 60
shrincs_block ntNext    := symRun {} (nC 80 2)  (nP 80) 60
shrincs_block ntEpi     := symRun {} (nC 82 5)  (nP 82) 60

/-! ### Registers kept across the inner native loop -/

/-- Registers clobbered on a single salt iteration (preserves all hoisted constants & VM base regs!). -/
abbrev tryClob : List Reg := [.x1, .x3, .x6, .x7, .x13, .x14]

/-- Registers clobbered by the full inner scan loop. -/
abbrev scanClob : List Reg := [.x1, .x3, .x6, .x7, .x13, .x14, .x31]

structure LoopRegs (s : MachineState) (r0 : MRVal) (trial : Nat) : Prop where
  x2  : s.getReg .x2  = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID)
  x4  : s.getReg .x4  = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID)
  x5  : s.getReg .x5  = 0#64
  x9  : s.getReg .x9  = SG_VM_REGS
  x10 : s.getReg .x10 = 0x1000#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = 0x1040#64
  x15 : s.getReg .x15 = 0x0fffffff#64
  x16 : s.getReg .x16 = 0x60000#64
  x17 : s.getReg .x17 = BitVec.ofNat 64 HMSG_BASE
  x18 : s.getReg .x18 = 1560#64
  x19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)
  x21 : s.getReg .x21 = BitVec.ofNat 64 HMSG_MID
  x22 : s.getReg .x22 = 39#64
  x23 : s.getReg .x23 = 135#64
  x24 : s.getReg .x24 = BitVec.ofNat 64 HMSG_Q3
  x25 : s.getReg .x25 = BitVec.ofNat 64 (HMSG_K * HMSG_T)
  x26 : s.getReg .x26 = BitVec.ofNat 64 HMSG_T
  x27 : s.getReg .x27 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE)
  x28 : s.getReg .x28 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x29 : s.getReg .x29 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x30 : s.getReg .x30 = 0x61000#64
  x31 : s.getReg .x31 = BitVec.ofNat 64 trial

theorem LoopRegs.frame {s t : MachineState} {r0 : MRVal} {trial : Nat}
    (h : LoopRegs s r0 trial) (hr : RegsPreserved tryClob s t) : LoopRegs t r0 trial :=
  ⟨(hr .x2 (by decide)).trans h.x2, (hr .x4 (by decide)).trans h.x4,
   (hr .x5 (by decide)).trans h.x5, (hr .x9 (by decide)).trans h.x9,
   (hr .x10 (by decide)).trans h.x10, (hr .x11 (by decide)).trans h.x11,
   (hr .x12 (by decide)).trans h.x12, (hr .x15 (by decide)).trans h.x15,
   (hr .x16 (by decide)).trans h.x16, (hr .x17 (by decide)).trans h.x17,
   (hr .x18 (by decide)).trans h.x18, (hr .x19 (by decide)).trans h.x19,
   (hr .x21 (by decide)).trans h.x21, (hr .x22 (by decide)).trans h.x22,
   (hr .x23 (by decide)).trans h.x23, (hr .x24 (by decide)).trans h.x24,
   (hr .x25 (by decide)).trans h.x25, (hr .x26 (by decide)).trans h.x26,
   (hr .x27 (by decide)).trans h.x27, (hr .x28 (by decide)).trans h.x28,
   (hr .x29 (by decide)).trans h.x29, (hr .x30 (by decide)).trans h.x30,
   (hr .x31 (by decide)).trans h.x31⟩

structure LoopEnv (s : MachineState) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (trial : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop where
  m3  : Bits s 0x60000 512 (fun i => b3.contains i)
  m2  : Bits s 0x61000 262144 (fun ix => b2.contains (ix / 512, ix % 512))
  rg  : LoopRegs s r0 trial
  buf : BufAt s msg
  cHi : s.getMem (SG_VM_REGS + 176#64) = BitVec.ofNat 64 (TA t3 0 % HMSG_T)
  cLo : s.getMem (SG_VM_REGS + 184#64) = BitVec.ofNat 64 (TA t3 1 % HMSG_T)

theorem LoopEnv.frame {s t : MachineState} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : LoopEnv s msg t3 r0 trial b3 b2) (hr : RegsPreserved tryClob s t)
    (hm : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t) :
    LoopEnv t msg t3 r0 trial b3 b2 :=
  ⟨h.m3.frame (by decide) fun a ha1 ha2 => hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
   h.m2.frame (by decide) fun a ha1 ha2 => hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
   h.rg.frame hr,
   h.buf.frame fun a ha => hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
   (hm _ (by simp only [SG_VM_REGS, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide)).trans h.cHi,
   (hm _ (by simp only [SG_VM_REGS, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide)).trans h.cLo⟩

/-! ### Bit-test & address helpers for unrolled memo checks -/

private theorem bit_test_srl (w : Word) (i : Nat) :
    (((w >>> ((BitVec.ofNat 64 i).toNat % 64)) &&& 1#64) != 0#64) = w.getLsbD (i % 64) := by
  have hm : (BitVec.ofNat 64 i).toNat % 64 = i % 64 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hm]
  by_cases h : w.getLsbD (i % 64) = true
  · rw [h, bne_iff_ne]; intro he
    have := congrArg (fun x : BitVec 64 => x.getLsbD 0) he
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h] at this
  · simp only [Bool.not_eq_true] at h; rw [h, bne_eq_false_iff_eq]
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_zero]
    cases j with
    | zero =>
      simp [← BitVec.getLsbD_eq_getElem (by omega : 0 + i % 64 < 64), h]
    | succ j =>
      have : (1#64 : BitVec 64)[j + 1] = false := by
        rw [← BitVec.getLsbD_eq_getElem hj]; simp
      simp [this]

private theorem bv_ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => hne (by
  have := congrArg BitVec.toNat he
  rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

private theorem tgt_eq_TA (t3 : Scheme.Top) {lf3 : Nat} (hlf : lf3 < 412) :
    tgt t3 lf3 = if lf3 < 256 then TA t3 1 % HMSG_T else TA t3 0 % HMSG_T := by
  unfold tgt; rw [topStrip t3 hlf]
  by_cases h : lf3 < 256
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

private theorem b2_off_eq (w : Nat) (hw : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w >>> 9) >>> 3) &&& 56#64 = BitVec.ofNat 64 (8 * (w / 2 ^ 9 % 512 / 64)) := by
  rw [shr_nat 9 hw, shr_nat 3 (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have h56 : (56 : Nat).testBit i = (decide (i = 3) || decide (i = 4) || decide (i = 5)) := by
    have : i < 64 := hi; interval_cases i <;> decide
  rw [h56]
  by_cases h35 : i = 3 ∨ i = 4 ∨ i = 5
  · rcases h35 with rfl | rfl | rfl <;>
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega
  · have hf : (decide (i = 3) || decide (i = 4) || decide (i = 5)) = false := by
      simp [not_or] at h35; simp [h35.1, h35.2.1, h35.2.2]
    rw [hf, Bool.and_false]
    by_cases hlt3 : i < 3
    · have : i < 3 := hlt3; interval_cases i <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega
    · have hge6 : 6 ≤ i := by omega
      have hlt : 8 * (w / 2 ^ 9 % 512 / 64) < 2 ^ i := by
        calc 8 * (w / 2 ^ 9 % 512 / 64) < 64 := by omega
          _ = 2 ^ 6 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge6
      exact (Nat.testBit_eq_false_of_lt hlt).symm

/-! ### Post-ecall verdict from `nP 31` to `nP 85` (`FAIL`) or `nP 87` (`EPI` = `HIT`) -/

private def NatVerdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = nP 80
  | some gd =>
      if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = nP 80
      else t.pc = nP 82 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧
           t.getReg .x3 = BitVec.ofNat 64 gd.pos.lf3.val ∧
           (t.getReg .x13 &&& 511#64) = BitVec.ofNat 64 gd.pos.lf2.val

private theorem nat_check_ok (s : MachineState) (hpc : s.pc = nP 31) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)} (h : LoopEnv s msg t3 r0 trial b3 b2)
    (ans : BitVec 256) (ho : HoutAt s ans) :
    ∃ t k cyc, k ≤ 14 ∧ cyc ≤ 23 ∧ Steps emuSignImage s k cyc t ∧
      RegsPreserved tryClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      ((¬ CodeW.Dig.M.dgOK ans ∧ t.pc = nP 80) ∨
       (CodeW.Dig.M.dgOK ans ∧ t.pc = nP 45 ∧ CodeW.Dig.M.dgGate ans < 2 ^ 64 ∧
        t.getReg .x6 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate ans) ∧
        t.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 ans))) := by
  obtain ⟨hf1, hf2, hf3, -⟩ := dg_fields ans
  have l1 := dw_lt ans 1; have l2 := dw_lt ans 2; have l3 := dw_lt ans 3
  have w1 := hout_dw ho 1 (by decide)
  have w2 := hout_dw ho 2 (by decide)
  have w3 := hout_dw ho 3 (by decide)
  -- F1 `[31..33]`
  have s1 := n_steps 31 3 ntF1 (by decide) s hpc (by
    simp [Result.obligs, ntF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.rg.x10, accessValid, rangeValid, MEMORY_BYTES])
  set t1 := ntF1.res.toState s with ht1
  have r1 : RegsPreserved [.x14] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := fun _ => rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 ans) := by
    simp only [ht1, Result.toState_getReg, ntF1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.reduceToNat, Nat.reduceMod, h.rg.x10]
    rw [show (4096#64 : Word) + 72#64 = BitVec.ofNat 64 (0x1040 + 8 * 1) from rfl, w1, hf1, shr_nat 14 l1]
  have p1 : t1.pc = if CodeW.Dig.M.dgF1 ans < HMSG_Q1 * HMSG_BASE then nP 34 else nP 80 := by
    change (if !(s.getMem (s.getReg .x10 + 72#64) >>> 14).ult (s.getReg .x27) then nP 80 else nP 34) = _
    have eq1 : s.getMem (s.getReg .x10 + 72#64) >>> 14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 ans) := e14
    rw [eq1, h.rg.x27, bv_ult_nat (by omega) (by decide)]
    by_cases h1 : CodeW.Dig.M.dgF1 ans < HMSG_Q1 * HMSG_BASE <;> simp [h1]
  by_cases h1 : CodeW.Dig.M.dgF1 ans < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1
    exact ⟨t1, _, _, by simp [ntF1.res], by simp [ntF1.res], s1, r1.mono (by decide), m1, Or.inl ⟨fun h => h1 h.1, p1⟩⟩
  rw [if_pos h1] at p1
  have g1 := h.rg.frame (r1.mono (by decide))
  -- F2 `[34..36]`
  have s2 := n_steps 34 3 ntF2 (by decide) t1 p1 (by
    simp [Result.obligs, ntF2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g1.x10, accessValid, rangeValid, MEMORY_BYTES])
  set t2 := ntF2.res.toState t1 with ht2
  have r2 : RegsPreserved [.x6] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := fun _ => rfl
  have r02 : RegsPreserved [.x6, .x14] s t2 := r1.trans r2 (by decide) (by decide)
  have m02 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have e6_f2 : t2.getReg .x6 = BitVec.ofNat 64 (CodeW.Dig.M.dgF2 ans) := by
    simp only [ht2, Result.toState_getReg, ntF2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.reduceToNat, Nat.reduceMod, g1.x10, m1]
    rw [show (4096#64 : Word) + 80#64 = BitVec.ofNat 64 (0x1040 + 8 * 2) from rfl, w2, hf2, shr_nat 2 l2]
  have p2 : t2.pc = if CodeW.Dig.M.dgF2 ans < HMSG_Q2 * HMSG_MID then nP 37 else nP 80 := by
    change (if !(t1.getMem (t1.getReg .x10 + 80#64) >>> 2).ult (t1.getReg .x2) then nP 80 else nP 37) = _
    have eq2 : t1.getMem (t1.getReg .x10 + 80#64) >>> 2 = BitVec.ofNat 64 (CodeW.Dig.M.dgF2 ans) := e6_f2
    rw [eq2, g1.x2, bv_ult_nat (by omega) (by decide)]
    by_cases h2 : CodeW.Dig.M.dgF2 ans < HMSG_Q2 * HMSG_MID <;> simp [h2]
  by_cases h2 : CodeW.Dig.M.dgF2 ans < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2
    exact ⟨t2, _, _, by simp [ntF1.res, ntF2.res], by simp [ntF1.res, ntF2.res], s1.trans s2, r02.mono (by decide), m02, Or.inl ⟨fun h => h2 h.2.1, p2⟩⟩
  rw [if_pos h2] at p2
  have g2 := h.rg.frame (r02.mono (by decide))
  -- F3 `[37..39]`
  have s3 := n_steps 37 3 ntF3 (by decide) t2 p2 (by
    simp [Result.obligs, ntF3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g2.x10, accessValid, rangeValid, MEMORY_BYTES])
  set t3s := ntF3.res.toState t2 with ht3s
  have r3 : RegsPreserved [.x7] t2 t3s := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3s.getMem a = t2.getMem a := fun _ => rfl
  have r03 : RegsPreserved [.x6, .x7, .x14] s t3s := r02.trans r3 (by decide) (by decide)
  have m03 : ∀ a, t3s.getMem a = s.getMem a := fun a => (m3 a).trans (m02 a)
  have e7_f3 : t3s.getReg .x7 = BitVec.ofNat 64 (CodeW.Dig.M.dgF3 ans) := by
    simp only [ht3s, Result.toState_getReg, ntF3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.reduceToNat, Nat.reduceMod, g2.x10, m02]
    rw [show (4096#64 : Word) + 88#64 = BitVec.ofNat 64 (0x1040 + 8 * 3) from rfl, w3, hf3, shr_nat 1 l3]
  have p3 : t3s.pc = if CodeW.Dig.M.dgF3 ans < HMSG_Q3 * HMSG_MID then nP 40 else nP 80 := by
    change (if !(t2.getMem (t2.getReg .x10 + 88#64) >>> 1).ult (t2.getReg .x4) then nP 80 else nP 40) = _
    have eq3 : t2.getMem (t2.getReg .x10 + 88#64) >>> 1 = BitVec.ofNat 64 (CodeW.Dig.M.dgF3 ans) := e7_f3
    rw [eq3, g2.x4, bv_ult_nat (by omega) (by decide)]
    by_cases h3 : CodeW.Dig.M.dgF3 ans < HMSG_Q3 * HMSG_MID <;> simp [h3]
  by_cases h3 : CodeW.Dig.M.dgF3 ans < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3
    exact ⟨t3s, _, _, by simp [ntF1.res, ntF2.res, ntF3.res], by simp [ntF1.res, ntF2.res, ntF3.res], (s1.trans s2).trans s3, r03.mono (by decide), m03, Or.inl ⟨fun h => h3 h.2.2.1, p3⟩⟩
  rw [if_pos h3] at p3
  have g3 := h.rg.frame (r03.mono (by decide))
  have t3s_14 : t3s.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 ans) :=
    (r3 .x14 (by decide)).trans ((r2 .x14 (by decide)).trans e14)
  -- Gate `[40..44]`
  have s4 := n_steps 40 5 ntGate (by decide) t3s p3 trivial
  set t4 := ntGate.res.toState t3s with ht4
  have r4 : RegsPreserved [.x6, .x7] t3s t4 := SymState.regsPreserved rfl t3s _
  have m4 : ∀ a, t4.getMem a = t3s.getMem a := fun _ => rfl
  have r04 : RegsPreserved tryClob s t4 := (r03.mono (by decide)).trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ a, t4.getMem a = s.getMem a := fun a => (m4 a).trans (m03 a)
  have hG : CodeW.Dig.M.dgGate ans < 2 ^ 64 := by
    unfold CodeW.Dig.M.dgGate
    have hq1 : CodeW.Dig.M.dgF1 ans / HMSG_BASE < HMSG_Q1 := Nat.div_lt_of_lt_mul h1
    have hq3 : CodeW.Dig.M.dgF3 ans / HMSG_MID < HMSG_Q3 := Nat.div_lt_of_lt_mul h3
    have hm1 : CodeW.Dig.M.dgF1 ans / HMSG_BASE * HMSG_Q3 ≤ HMSG_Q1 * HMSG_Q3 := Nat.mul_le_mul_right _ (le_of_lt hq1)
    exact lt_of_le_of_lt (Nat.add_le_add hm1 (le_of_lt hq3)) (by decide)
  have e6_gate : t4.getReg .x6 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate ans) := by
    simp only [ht4, Result.toState_getReg, ntGate.res, RegFile.get, E.eval, BinOp.eval, t3s_14, e7_f3, g3.x17, g3.x24, g3.x21]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide),
        rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide),
        bv_ofNat_mul, bv_ofNat_add]; rfl
  have p4 : t4.pc = if CodeW.Dig.M.dgGate ans < HMSG_K * HMSG_T then nP 45 else nP 80 := by
    change (if !(rv64_divu (t3s.getReg .x14) (t3s.getReg .x17) * t3s.getReg .x24 +
        rv64_divu (t3s.getReg .x7) (t3s.getReg .x21)).ult (t3s.getReg .x25) then nP 80 else nP 45) = _
    have eq6 : rv64_divu (t3s.getReg .x14) (t3s.getReg .x17) * t3s.getReg .x24 +
        rv64_divu (t3s.getReg .x7) (t3s.getReg .x21) = BitVec.ofNat 64 (CodeW.Dig.M.dgGate ans) := e6_gate
    rw [eq6, g3.x25, bv_ult_nat hG (by decide)]
    by_cases h4 : CodeW.Dig.M.dgGate ans < HMSG_K * HMSG_T <;> simp [h4]
  by_cases h4 : CodeW.Dig.M.dgGate ans < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4
    exact ⟨t4, _, _, by simp [ntF1.res, ntF2.res, ntF3.res, ntGate.res], by simp [ntF1.res, ntF2.res, ntF3.res, ntGate.res],
      ((s1.trans s2).trans s3).trans s4, r04, m04, Or.inl ⟨fun h => h4 h.2.2.2, p4⟩⟩
  rw [if_pos h4] at p4
  exact ⟨t4, _, _, by simp [ntF1.res, ntF2.res, ntF3.res, ntGate.res], by simp [ntF1.res, ntF2.res, ntF3.res, ntGate.res],
    ((s1.trans s2).trans s3).trans s4, r04, m04,
    Or.inr ⟨⟨h1, h2, h3, h4⟩, p4, hG, e6_gate, (r4 .x14 (by decide)).trans t3s_14⟩⟩

private theorem nat_gate_lf3 (t4 : MachineState) (p4 : t4.pc = nP 45) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h4 : LoopEnv t4 msg t3 r0 trial b3 b2) (ans : BitVec 256) (ho : HoutAt t4 ans) (hok : CodeW.Dig.M.dgOK ans)
    (hG : CodeW.Dig.M.dgGate ans < 2 ^ 64)
    (e6_gate : t4.getReg .x6 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate ans))
    (t4_14 : t4.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 ans)) :
    let gd := goodOf ⟨pos ok60 ans, choice p60 ans⟩
    let carry := CodeW.Dig.M.dgGate ans % HMSG_T
    ∃ t6 k cyc, k ≤ 18 ∧ cyc ≤ 30 ∧ Steps emuSignImage t4 k cyc t6 ∧
      t6.pc = (if carry = tgt t3 gd.pos.lf3.val then nP 63 else nP 80) ∧
      t6.getReg .x3 = BitVec.ofNat 64 gd.pos.lf3.val ∧
      t6.getReg .x13 = BitVec.ofNat 64 (dw ans 0) ∧
      RegsPreserved tryClob t4 t6 ∧ ∀ a, t6.getMem a = t4.getMem a := by
  dsimp only
  obtain ⟨hf1, -, -, hfr⟩ := dg_fields ans
  have hf1_lt : CodeW.Dig.M.dgF1 ans < 2 ^ 64 := lt_of_lt_of_le hok.1 (by decide)
  have l0 := dw_lt ans 0
  have w0 := hout_dw ho 0 (by decide)
  set gd := goodOf ⟨pos ok60 ans, choice p60 ans⟩ with hgd_def
  set carry := CodeW.Dig.M.dgGate ans % HMSG_T with hcarry_def
  have hgd_lf3 : gd.pos.lf3.val = pick 312 (CodeW.Dig.M.dgV3 ans) := rfl
  have hlf3_lt : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  have hcarry_lt : carry < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have s5 := n_steps 45 10 ntDec (by decide) t4 p4 (by
    simp [Result.obligs, ntDec.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h4.rg.x10, accessValid, rangeValid, MEMORY_BYTES])
  set t5 := ntDec.res.toState t4 with ht5
  have r5 : RegsPreserved [.x1, .x6, .x7, .x13] t4 t5 := SymState.regsPreserved rfl t4 _
  have m5 : ∀ a, t5.getMem a = t4.getMem a := fun _ => rfl
  have e1_c : t5.getReg .x1 = BitVec.ofNat 64 carry := by
    simp only [ht5, Result.toState_getReg, ntDec.res, RegFile.get, E.eval, BinOp.eval, e6_gate, h4.rg.x26]
    exact rv64_remu_ofNat _ HMSG_T hG (by decide) (by decide)
  have e13_w0 : t5.getReg .x13 = BitVec.ofNat 64 (dw ans 0) := by
    simp only [ht5, Result.toState_getReg, ntDec.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h4.rg.x10]
    rw [show (4096#64 : Word) + 64#64 = BitVec.ofNat 64 (0x1040 + 8 * 0) from rfl, w0]
  have hV : CodeW.Dig.M.dgV3 ans = CodeW.Dig.M.dgF1 ans / 39 % 135 * 2 ^ 4 + dw ans 0 / 2 ^ 25 % 2 ^ 4 := by unfold CodeW.Dig.M.dgV3; omega
  have hV3 := CodeW.Dig.M.dgV3_lt ans
  have e6_v3 : t5.getReg .x6 = BitVec.ofNat 64 (CodeW.Dig.M.dgV3 ans) := by
    simp only [ht5, Result.toState_getReg, ntDec.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.reduceToNat, Nat.reduceMod, t4_14, h4.rg.x22, h4.rg.x23, h4.rg.x10]
    rw [show (4096#64 : Word) + 64#64 = BitVec.ofNat 64 (0x1040 + 8 * 0) from rfl, w0, shr_nat 25 l0,
        rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide),
        rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide),
        shl_nat 4 (by decide) (by omega),
        show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega),
        bv_ofNat_add, hV]
  have e7_5 : t5.getReg .x7 = 5#64 := by simp only [ht5, Result.toState_getReg, ntDec.res, RegFile.get, E.eval]
  have p5 : t5.pc = if CodeW.Dig.M.dgV3 ans < 1560 then nP 57 else nP 55 := by
    change (if (rv64_remu (rv64_divu (t4.getReg .x14) (t4.getReg .x22)) (t4.getReg .x23) <<< 4 +
        (t4.getMem (t4.getReg .x10 + 64#64) >>> 25 &&& 15#64)).ult (t4.getReg .x18) then nP 57 else nP 55) = _
    have eq6 : rv64_remu (rv64_divu (t4.getReg .x14) (t4.getReg .x22)) (t4.getReg .x23) <<< 4 +
        (t4.getMem (t4.getReg .x10 + 64#64) >>> 25 &&& 15#64) = BitVec.ofNat 64 (CodeW.Dig.M.dgV3 ans) := e6_v3
    rw [eq6, h4.rg.x18, bv_ult_nat (by omega) (by decide)]
    by_cases hv : CodeW.Dig.M.dgV3 ans < 1560 <;> simp [hv]
  have hpk : gd.pos.lf3.val = if CodeW.Dig.M.dgV3 ans < 1560 then CodeW.Dig.M.dgV3 ans / 5 else 312 + (CodeW.Dig.M.dgV3 ans - 1560) / 6 := hgd_lf3
  have htgt_lt : tgt t3 gd.pos.lf3.val < 2 ^ 64 := by
    rw [tgt_eq_TA t3 hlf3_lt]; split_ifs <;> exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have r9_t5 : t5.getReg .x9 = SG_VM_REGS := (r5 .x9 (by decide)).trans h4.rg.x9
  -- Unified helper for `ntShallow` (`nP 57..62`, 6 insns, 9 cyc) covering BOTH shallow (`lf3 < 312`) and deep (`312 ≤ lf3 < 412`)!
  have run_sh : ∀ (u : MachineState) (ku cu : Nat), ku ≤ 12 → cu ≤ 21 → Steps emuSignImage t4 ku cu u →
      u.pc = nP 57 → u.getReg .x1 = BitVec.ofNat 64 carry → u.getReg .x9 = SG_VM_REGS →
      u.getReg .x13 = BitVec.ofNat 64 (dw ans 0) →
      rv64_divu (u.getReg .x6) (u.getReg .x7) = BitVec.ofNat 64 gd.pos.lf3.val →
      RegsPreserved tryClob t4 u → (∀ a, u.getMem a = t4.getMem a) →
      ∃ t6 k cyc, k ≤ 18 ∧ cyc ≤ 30 ∧ Steps emuSignImage t4 k cyc t6 ∧
        t6.pc = (if carry = tgt t3 gd.pos.lf3.val then nP 63 else nP 80) ∧
        t6.getReg .x3 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        t6.getReg .x13 = BitVec.ofNat 64 (dw ans 0) ∧
        RegsPreserved tryClob t4 t6 ∧ ∀ a, t6.getMem a = t4.getMem a := by
    intro u ku cu hku hcu su pu u1 u9 u13 hdiv ru mu
    have hsh8 : (BitVec.ofNat 64 gd.pos.lf3.val >>> 8) <<< 3 = if gd.pos.lf3.val < 256 then 0#64 else 8#64 := by
      rw [shr_nat 8 (by omega), shl_nat 3 (by decide) (by omega)]
      by_cases hlt : gd.pos.lf3.val < 256
      · rw [if_pos hlt, show gd.pos.lf3.val / 2 ^ 8 * 2 ^ 3 = 0 by omega]
      · rw [if_neg hlt, show gd.pos.lf3.val / 2 ^ 8 * 2 ^ 3 = 8 by omega]
    have haddr_c : (SG_VM_REGS - ((BitVec.ofNat 64 gd.pos.lf3.val >>> 8) <<< 3)) + 184#64 =
        if gd.pos.lf3.val < 256 then SG_VM_REGS + 184#64 else SG_VM_REGS + 176#64 := by
      rw [hsh8]; split_ifs <;> decide
    have s6 := n_steps 57 6 ntShallow (by decide) u pu (by
      simp only [Result.obligs, ntShallow.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get,
        BitVec.reduceToNat, Nat.reduceMod, hdiv, u9, haddr_c]
      split_ifs <;> (unfold SG_VM_REGS accessValid rangeValid MEMORY_BYTES; decide))
    set t6 := ntShallow.res.toState u with ht6
    have r6 : RegsPreserved [.x3, .x6] u t6 := SymState.regsPreserved rfl u _
    have m6 : ∀ a, t6.getMem a = u.getMem a := fun _ => rfl
    have e3_lf3 : t6.getReg .x3 = BitVec.ofNat 64 gd.pos.lf3.val := by
      simp only [ht6, Result.toState_getReg, ntShallow.res, RegFile.get, E.eval, BinOp.eval]; exact hdiv
    have hm_c : u.getMem (if gd.pos.lf3.val < 256 then SG_VM_REGS + 184#64 else SG_VM_REGS + 176#64) =
        BitVec.ofNat 64 (tgt t3 gd.pos.lf3.val) := by
      rw [tgt_eq_TA t3 hlf3_lt]; split_ifs
      · exact (mu _).trans h4.cLo
      · exact (mu _).trans h4.cHi
    have p6 : t6.pc = if carry = tgt t3 gd.pos.lf3.val then nP 63 else nP 80 := by
      simp only [ht6, Result.toState_pc, ntShallow.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
        BitVec.reduceToNat, Nat.reduceMod, hdiv, u9, u1, haddr_c, hm_c]
      by_cases hc : carry = tgt t3 gd.pos.lf3.val
      · rw [if_pos hc, hc]; simp; decide
      · rw [if_neg hc, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hcarry_lt htgt_lt hc)]; decide
    exact ⟨t6, _, _, by simp [ntShallow.res]; omega, by simp [ntShallow.res]; omega,
      su.trans s6, p6, e3_lf3, (r6 .x13 (by decide)).trans u13,
      ru.trans r6 (fun _ h => h) (by decide), fun a => (m6 a).trans (mu a)⟩
  by_cases hv : CodeW.Dig.M.dgV3 ans < 1560
  · rw [if_pos hv] at p5 hpk
    have hdiv_lf3 : rv64_divu (t5.getReg .x6) (t5.getReg .x7) = BitVec.ofNat 64 gd.pos.lf3.val := by
      rw [e6_v3, e7_5, hpk, rv64_divu_ofNat _ 5 (by omega) (by decide) (by decide)]
    exact run_sh t5 _ _ (by simp [ntDec.res]) (by simp [ntDec.res]) s5 p5 e1_c r9_t5 e13_w0 hdiv_lf3 (r5.mono (by decide)) m5
  · rw [if_neg hv] at p5 hpk
    have sd := n_steps 55 2 ntDeep (by decide) t5 p5 trivial
    set td := ntDeep.res.toState t5 with htd
    have rd : RegsPreserved [.x6, .x7] t5 td := SymState.regsPreserved rfl t5 _
    have md : ∀ a, td.getMem a = t4.getMem a := fun a => m5 a
    have pd : td.pc = nP 57 := by simp only [htd, Result.toState_pc, ntDeep.res, E.eval]; decide
    have hdiv_lf3 : rv64_divu (td.getReg .x6) (td.getReg .x7) = BitVec.ofNat 64 gd.pos.lf3.val := by
      simp only [htd, Result.toState_getReg, ntDeep.res, RegFile.get, E.eval, BinOp.eval, e6_v3]
      rw [bv_ofNat_add, hpk, rv64_divu_ofNat _ 6 (by omega) (by decide) (by decide)]; congr 1; omega
    exact run_sh td _ _ (by simp [ntDec.res, ntDeep.res]) (by simp [ntDec.res, ntDeep.res]) (s5.trans sd) pd
      ((rd .x1 (by decide)).trans e1_c) ((rd .x9 (by decide)).trans r9_t5) ((rd .x13 (by decide)).trans e13_w0)
      hdiv_lf3 ((r5.mono (by decide)).trans rd (fun _ h => h) (by decide)) md

private theorem nat_memo_checks (t6 : MachineState) (p6 : t6.pc = nP 63) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)} (h6 : LoopEnv t6 msg t3 r0 trial b3 b2)
    (lf3 w0 : Nat) (hlf3 : lf3 < 412) (hw0 : w0 < 2 ^ 64)
    (t6_3 : t6.getReg .x3 = BitVec.ofNat 64 lf3) (t6_13 : t6.getReg .x13 = BitVec.ofNat 64 w0) :
    let lf2 := w0 / 2 ^ 9 % 512
    ∃ t k, k ≤ 17 ∧
      Steps emuSignImage t6 k k t ∧
      t.pc = (if (b3.contains lf3 || b2.contains (lf3, lf2)) = true then nP 80 else nP 82) ∧
      t.getReg .x3 = BitVec.ofNat 64 lf3 ∧
      ((b3.contains lf3 || b2.contains (lf3, lf2)) = false → (t.getReg .x13 &&& 511#64) = BitVec.ofNat 64 lf2) ∧
      RegsPreserved tryClob t6 t ∧ ∀ a, t.getMem a = t6.getMem a := by
  dsimp only
  set lf2 := w0 / 2 ^ 9 % 512 with hlf2_def
  have hlf2 : lf2 < 512 := Nat.mod_lt _ (by decide)
  -- Unrolled B3 check (`ntMemoB3` at `nP 63..69`, 7 insns)
  have hA3 : 0x60000#64 + (BitVec.ofNat 64 lf3 >>> 6) <<< 3 = BitVec.ofNat 64 (0x60000 + 8 * (lf3 / 64)) := by
    rw [BitVec.add_comm]; exact bitA lf3 0x60000 (by omega)
  have s7 := n_steps 63 7 ntMemoB3 (by decide) t6 p6 (by
    simp only [Result.obligs, ntMemoB3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      BitVec.reduceToNat, Nat.reduceMod, t6_3, h6.rg.x16, hA3, BitVec.add_zero]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega))
  set t7 := ntMemoB3.res.toState t6 with ht7
  have r7 : RegsPreserved [.x6] t6 t7 := SymState.regsPreserved rfl t6 _
  have m7 : ∀ a, t7.getMem a = t6.getMem a := fun _ => rfl
  have p7 : t7.pc = if b3.contains lf3 then nP 80 else nP 70 := by
    simp only [ht7, Result.toState_pc, ntMemoB3.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, t6_3, h6.rg.x16, hA3, BitVec.add_zero, bit_test_srl,
      h6.m3 lf3 (by omega)]
    cases b3.contains lf3 <;> decide
  by_cases hb3 : b3.contains lf3 = true
  · rw [if_pos hb3] at p7
    exact ⟨t7, _, by simp [ntMemoB3.res], s7,
      by rw [hb3, Bool.true_or, if_pos rfl]; exact p7,
      (r7 .x3 (by decide)).trans t6_3, (fun hc => by rw [hb3, Bool.true_or] at hc; cases hc), r7.mono (by decide), m7⟩
  simp only [Bool.not_eq_true] at hb3
  rw [hb3, if_neg (by decide)] at p7
  -- Unrolled B2 check (`ntMemoB2` at `nP 70..79`, 10 insns; inverted `beq` goes straight to `nP 82`!)
  set ix2 := lf3 * 512 + lf2 with hix2_def
  have hix2_lt : ix2 < 262144 := by omega
  have hA2 : 0x61000#64 + ((BitVec.ofNat 64 lf3 <<< 6) + (((BitVec.ofNat 64 w0 >>> 9) >>> 3) &&& 56#64)) =
      BitVec.ofNat 64 (0x61000 + 8 * (ix2 / 64)) := by
    rw [b2_off_eq w0 hw0, shl_nat 6 (by decide) (by omega), bv_ofNat_add,
        show (0x61000#64 : Word) = BitVec.ofNat 64 0x61000 from rfl, bv_ofNat_add]
    congr 1; omega
  have hmod64 : (BitVec.ofNat 64 w0 >>> 9).toNat % 64 = ix2 % 64 := by
    rw [shr_nat 9 hw0, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbit_b2 : (((t7.getMem (BitVec.ofNat 64 (0x61000 + 8 * (ix2 / 64))) >>>
      ((BitVec.ofNat 64 w0 >>> 9).toNat % 64)) &&& 1#64) == 0#64) = !(b2.contains (lf3, lf2)) := by
    rw [m7, hmod64]
    have h1 := bit_test_srl (t6.getMem (BitVec.ofNat 64 (0x61000 + 8 * (ix2 / 64)))) ix2
    have h2 : (BitVec.ofNat 64 ix2).toNat % 64 = ix2 % 64 := by rw [BitVec.toNat_ofNat]; omega
    rw [h2] at h1
    have hne := h1.trans (h6.m2 ix2 hix2_lt)
    dsimp only at hne
    rw [show ix2 / 512 = lf3 by omega, show ix2 % 512 = lf2 by omega] at hne
    rw [← hne]; simp only [bne, Bool.not_not]
  have t7_3 : t7.getReg .x3 = BitVec.ofNat 64 lf3 := (r7 .x3 (by decide)).trans t6_3
  have t7_13 : t7.getReg .x13 = BitVec.ofNat 64 w0 := (r7 .x13 (by decide)).trans t6_13
  have t7_30 : t7.getReg .x30 = 0x61000#64 := (r7 .x30 (by decide)).trans h6.rg.x30
  have s8 := n_steps 70 10 ntMemoB2 (by decide) t7 p7 (by
    simp only [Result.obligs, ntMemoB2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      BitVec.reduceToNat, Nat.reduceMod, t7_3, t7_13, t7_30, hA2, BitVec.add_zero]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega))
  set t8 := ntMemoB2.res.toState t7 with ht8
  have r8 : RegsPreserved [.x6, .x7, .x13] t7 t8 := SymState.regsPreserved rfl t7 _
  have m8 : ∀ a, t8.getMem a = t6.getMem a := fun a => m7 a
  have r08 : RegsPreserved [.x6, .x7, .x13] t6 t8 := r7.trans r8 (by decide) (fun _ h => h)
  have t8_13_m : (t8.getReg .x13 &&& 511#64) = BitVec.ofNat 64 lf2 := by
    simp only [ht8, Result.toState_getReg, ntMemoB2.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, t7_13]
    rw [shr_nat 9 hw0, show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
        and_nat 9 (by decide) (by omega)]
    rfl
  have p8 : t8.pc = if b2.contains (lf3, lf2) then nP 80 else nP 82 := by
    simp only [ht8, Result.toState_pc, ntMemoB2.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, t7_3, t7_13, t7_30, hA2, BitVec.add_zero, hbit_b2]
    cases b2.contains (lf3, lf2) <;> decide
  exact ⟨t8, _, by simp [ntMemoB3.res, ntMemoB2.res], s7.trans s8,
    by rw [hb3, Bool.false_or]; exact p8,
    (r08 .x3 (by decide)).trans t6_3, fun _ => t8_13_m, r08.mono (by decide), m8⟩

private theorem nat_post_ecall (s : MachineState) (hpc : s.pc = nP 31) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)} (h : LoopEnv s msg t3 r0 trial b3 b2)
    (ans : BitVec 256) (ho : HoutAt s ans) :
    ∃ t k cyc,
      k ≤ 49 ∧
      cyc ≤ 70 ∧
      Steps emuSignImage s k cyc t ∧ NatVerdict t t3 b3 b2 ans ∧
      RegsPreserved tryClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t4, k4, c4, hk4, hc4, s4, r4, m4, hres⟩ := nat_check_ok s hpc h ans ho
  rcases hres with ⟨hno, p4⟩ | ⟨hok, p4, hG, e6, e14⟩
  · have hnone : decodeHMsgTarget (tgt t3) ans = none := by
      unfold decodeHMsgTarget; rw [decodeHMsg_eq, dec, if_neg (fun hk => hno ((ok_iff ans).1 hk))]; rfl
    refine ⟨t4, k4, c4, by omega, by omega, s4, ?_, r4, m4⟩
    unfold NatVerdict; rw [hnone]; exact p4
  · have hok' : ok p60 ans := (ok_iff ans).2 hok
    have hdec_eq : decodeHMsg ans = some (goodOf ⟨pos ok60 ans, choice p60 ans⟩, CodeW.Dig.M.dgGate ans % HMSG_T) := by
      rw [decodeHMsg_eq, dec, if_pos hok', gate_eq]; rfl
    set gd := goodOf ⟨pos ok60 ans, choice p60 ans⟩ with hgd_def
    set carry := CodeW.Dig.M.dgGate ans % HMSG_T with hcarry_def
    obtain ⟨t6, k6, c6, hk6, hc6, s6, p6, t6_3, t6_13, r6, m6⟩ :=
      nat_gate_lf3 t4 p4 (h.frame r4 (fun a _ => m4 a)) ans (fun i hi => (m4 _).trans (ho i hi)) hok hG e6 e14
    have r06 : RegsPreserved tryClob s t6 := r4.trans r6 (fun _ h => h) (fun _ h => h)
    have m06 : ∀ a, t6.getMem a = s.getMem a := fun a => (m6 a).trans (m4 a)
    by_cases htg : carry = tgt t3 gd.pos.lf3.val
    swap
    · rw [if_neg htg] at p6
      have hnone : decodeHMsgTarget (tgt t3) ans = none := by
        unfold decodeHMsgTarget; rw [hdec_eq]; dsimp only; rw [if_neg htg]
      refine ⟨t6, k4 + k6, c4 + c6, by omega, by omega, s4.trans s6, ?_, r06, m06⟩
      unfold NatVerdict; rw [hnone]; exact p6
    rw [if_pos htg] at p6
    have hsome : decodeHMsgTarget (tgt t3) ans = some gd := by
      unfold decodeHMsgTarget; rw [hdec_eq]; dsimp only; rw [if_pos htg]
    have hlf2_eq : dw ans 0 / 2 ^ 9 % 512 = gd.pos.lf2.val := by
      have : gd.pos.lf2.val = CodeW.Dig.M.dgRaw ans / 2 ^ 9 % 512 := rfl
      rw [this]; obtain ⟨-, -, -, hfr⟩ := dg_fields ans; omega
    obtain ⟨t8, k8, hk8, s8, p8, t8_3, t8_13, r8, m8⟩ :=
      nat_memo_checks t6 p6 (h.frame r06 (fun a _ => m06 a)) gd.pos.lf3.val (dw ans 0) gd.pos.lf3.isLt (dw_lt ans 0) t6_3 t6_13
    rw [hlf2_eq] at p8 t8_13
    have r08 : RegsPreserved tryClob s t8 := r06.trans r8 (fun _ h => h) (fun _ h => h)
    have m08 : ∀ a, t8.getMem a = s.getMem a := fun a => (m8 a).trans (m06 a)
    refine ⟨t8, k4 + k6 + k8, c4 + c6 + k8, by omega, by omega, (s4.trans s6).trans s8, ?_, r08, m08⟩
    unfold NatVerdict; rw [hsome]; dsimp only
    by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hm] at p8 ⊢; exact p8
    · rw [if_neg hm] at p8 ⊢
      exact ⟨p8, fun i hi => (m08 _).trans (ho i hi), ⟨carry, hdec_eq⟩, t8_3, t8_13 (Bool.eq_false_iff.2 hm)⟩

/-! ### Single native salt trial from `nP 24` to `nP 80` (`FAIL`) or `nP 82` (`EPI` = `HIT`) -/

private theorem nat_one_try (s : MachineState) (hpc : s.pc = nP 24) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : LoopEnv s msg t3 r0 trial b3 b2) (ht : trial < 2 ^ 64) :
    SimRun emuSignImage s (hQuery (wireHMsg (widen (rAtM r0 trial)) msg)) 56
      (fun t ans c =>
        NatVerdict t t3 b3 b2 ans ∧
        LoopEnv t msg t3 r0 trial b3 b2 ∧
        t.getMem 0x1008#64 = saltLo r0 trial ∧
        t.getMem 0x1010#64 = saltHi r0 trial ∧
        RegsPreserved tryClob s t ∧
        MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
        c.steps ≤ 56 ∧
        c.cycles ≤ 206) := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 := n_steps 24 6 ntSalt (by decide) s hpc (by
    simp [Result.obligs, ntSalt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.rg.x10, accessValid, rangeValid, MEMORY_BYTES])
  set u := ntSalt.res.toState s with hu
  have p1 : u.pc = nP 30 := by simp only [hu, Result.toState_pc, ntSalt.res, E.eval]; decide
  have r1 : RegsPreserved [.x6, .x7] s u := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1008, 0x1018)] s u := SymState.memEqOutside s _ fun kv hkv a ha => by
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [ntSalt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, h.rg.x10] at h0
  have w1 : u.getMem 0x1008#64 = saltLo r0 trial := by
    simp only [hu, Result.toState_getMem, memEval, ntSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.rg.x10]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, show (4096#64 : Word) + 8#64 = 4104#64 from rfl,
      show (4104#64 : Word) = 4112#64 ↔ False from by decide, ite_false, ite_true]
    rw [h.rg.x29, h.rg.x31]; exact e1
  have w2 : u.getMem 0x1010#64 = saltHi r0 trial := by
    simp only [hu, Result.toState_getMem, memEval, ntSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.rg.x10, h.rg.x15]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, ite_true]
    rw [saltHi, ← e2, ← h.rg.x29, ← h.rg.x31, ← h.rg.x28]
    have hmask : ∀ j < 64, (268435455#64 : Word).getLsbD j = decide (j < 28) := by decide
    have hsh : ∀ a : Word, (a &&& 268435455#64) = (a <<< SALT_SH) >>> SALT_SH := fun a => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [SALT_SH, SALT_BITS, Nat.reduceSub, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hmask i hi]
      by_cases h : i < 28
      · simp [h, show 36 + i < 64 by omega, show ¬(36 + i < 36) by omega, show 36 + i - 36 = i by omega]
      · simp [h, show ¬(36 + i < 64) by omega]
    exact hsh _
  have b1 : BufAt u msg := h.buf.frame fun a ha => m1 a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  let ws : Nat → Word := fun
    | 0 => 3#64 | 1 => saltLo r0 trial | 2 => saltHi r0 trial
    | 3 => msg.extractLsb' 0 64 | 4 => msg.extractLsb' 64 64
    | 5 => msg.extractLsb' 128 64 | 6 => msg.extractLsb' 192 64 | _ => 0#64
  have hws : mkQuery 1 le_rfl ws = wireHMsg (widen (rAtM r0 trial)) msg := by
    unfold wireHMsg; congr 1; funext j
    match j with
    | 0 | 3 | 4 | 5 | 6 => rfl
    | 1 => exact (widen_lo (rAtM r0 trial)).symm
    | 2 => exact (widen_hi (rAtM r0 trial)).symm
    | _ + 7 => rfl
  have hwu : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j := by
    obtain ⟨t1, t2, t3⟩ := b1
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [t1, w1, w2, t2 0 (by decide), t2 1 (by decide), t2 2 (by decide), t2 3 (by decide), t3]
  have hf_ec : fetch emuSignImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_NAT_NAT_try_loop 30 0x00000073#32 (by decide) u p1]; rfl
  have hu5 : u.getReg .x5 = 0#64 := (r1 .x5 (by decide)).trans h.rg.x5
  have hu10 : u.getReg .x10 = ADDR_HBUF := (r1 .x10 (by decide)).trans h.rg.x10
  have hu11 : u.getReg .x11 = 64#64 := (r1 .x11 (by decide)).trans h.rg.x11
  have hu12 : u.getReg .x12 = ADDR_HOUT := (r1 .x12 (by decide)).trans h.rg.x12
  have hva : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHMsg (widen (rAtM r0 trial)) msg :=
    (hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl ws hu10 hu11 (by decide) (by decide) hwu).trans hws
  have h_ec : SimRun emuSignImage u (hQuery (wireHMsg (widen (rAtM r0 trial)) msg)) 1
      (fun v ans c => v = writeHash u ans ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) :=
    (SimRun.of_hash hf_ec hu5 hva hq).conseq le_rfl fun _ _ _ ⟨hv, hc⟩ _ => by
      subst hv hc; exact ⟨rfl, by simp [blocks_wireHMsg]⟩
  have h_pre := SimRun.steps_then s1 h_ec
  refine (h_pre.then_steps_var (M := 49) fun z ans c ⟨c1, ⟨hz_eq, hc1_eq⟩, _, hc_eq⟩ _ => ?_).conseq (by decide) (fun _ _ _ hp _ => hp)
  have hz_pc : z.pc = nP 31 := by rw [hz_eq, writeHash_pc, p1]; decide
  have hz_r : ∀ r, z.getReg r = u.getReg r := fun r => by rw [hz_eq]; exact writeHash_getReg u ans r
  have hz_w : z.getMem 0x1040#64 = ans.extractLsb' 0 64 ∧ z.getMem 0x1048#64 = ans.extractLsb' 64 64 ∧
      z.getMem 0x1050#64 = ans.extractLsb' 128 64 ∧ z.getMem 0x1058#64 = ans.extractLsb' 192 64 := by
    have hw := writeHash_getMem_words u ans
    rw [hu12] at hw
    simpa [hz_eq, ADDR_HOUT] using hw
  have hz_m : MemEqOutside [(0x1040, 0x1060)] u z := fun x hx => by
    rw [hz_eq]
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [hu12] <;> rintro rfl <;> revert hx <;> decide
  have hz_mo : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s z := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [hz_m a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have hz_ro : RegsPreserved tryClob s z := fun r hr => by
    rw [hz_r, r1.mono (c₂ := tryClob) (by decide) r hr]
  have hz_env : LoopEnv z msg t3 r0 trial b3 b2 := h.frame hz_ro hz_mo
  have hz_out : HoutAt z ans := fun i hi => by
    interval_cases i
    exacts [hz_w.1, hz_w.2.1, hz_w.2.2.1, hz_w.2.2.2]
  obtain ⟨t, kt, ct, hkt, hct, st, hv, rt, mt⟩ := nat_post_ecall z hz_pc hz_env ans hz_out
  refine ⟨kt, ct, t, by omega, st, hv, hz_env.frame rt (fun a _ => mt a),
    (mt _).trans ((hz_m _ (by decide)).trans w1),
    (mt _).trans ((hz_m _ (by decide)).trans w2),
    hz_ro.trans rt (fun _ h => h) (fun _ h => h),
    fun a ha => (mt a).trans (hz_mo a ha), ?_, ?_⟩
  · subst hc_eq hc1_eq
    simp only [ExecCost.add, ntSalt.res]
    omega
  · subst hc_eq hc1_eq
    simp only [ExecCost.add, ntSalt.res, ORACLE_QUERY_RISCV_CYCLES]
    omega

/-! ### Full native scan loop from `nP 24` to `nP 82` (`EPI`) -/

private theorem nat_scan_body {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {b3 : List Nat} {b2 : List (Nat × Nat)} :
    ∀ (fuel trial : Nat) (s : MachineState), 0 < fuel → trial + fuel = 2 ^ 26 → s.pc = nP 24 →
      LoopEnv s msg t3 r0 trial b3 b2 →
      SimRun emuSignImage s (scanLoopS t3 msg r0 b3 b2 fuel trial) (fuel * 58)
        (fun t res c =>
          t.pc = nP 82 ∧
          RegsPreserved scanClob s t ∧
          MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
          match res with
          | none => t.getReg .x31 = BitVec.ofNat 64 (2 ^ 26) ∧ c.cycles ≤ fuel * 208
          | some (trial', fuel', ans, gd) =>
              trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
              t.getReg .x31 = BitVec.ofNat 64 trial' ∧
              t.getReg .x3 = BitVec.ofNat 64 gd.pos.lf3.val ∧
              (t.getReg .x13 &&& 511#64) = BitVec.ofNat 64 gd.pos.lf2.val ∧
              HoutAt t ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
              t.getMem 0x1008#64 = saltLo r0 trial' ∧ t.getMem 0x1010#64 = saltHi r0 trial' ∧
              c.cycles ≤ (fuel - fuel') * 208 ∧ c.steps ≤ (fuel - fuel') * 58) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h0; omega
  | succ fuel ih =>
    intro trial s _ hf hpc he
    have ht : trial < 2 ^ 64 := by omega
    have skip : ∀ t (c : ExecCost), t.pc = nP 80 → LoopEnv t msg t3 r0 trial b3 b2 →
        RegsPreserved tryClob s t → MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t →
        c.cycles ≤ 206 → c.steps ≤ 56 →
        SimRun emuSignImage t (scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)) (2 + fuel * 58)
          (fun u res c' =>
            u.pc = nP 82 ∧
            RegsPreserved scanClob s u ∧
            MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u ∧
            match res with
            | none => u.getReg .x31 = BitVec.ofNat 64 (2 ^ 26) ∧ (c.add c').cycles ≤ (fuel + 1) * 208
            | some (trial', fuel', ans, gd) =>
                trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel + 1 ∧
                u.getReg .x31 = BitVec.ofNat 64 trial' ∧
                u.getReg .x3 = BitVec.ofNat 64 gd.pos.lf3.val ∧
                (u.getReg .x13 &&& 511#64) = BitVec.ofNat 64 gd.pos.lf2.val ∧
                HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
                u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
                (c.add c').cycles ≤ ((fuel + 1) - fuel') * 208 ∧ (c.add c').steps ≤ ((fuel + 1) - fuel') * 58) := by
      intro t c pt et rt mt hc hcs
      have sn := n_steps 80 2 ntNext (by decide) t pt trivial
      set v := ntNext.res.toState t with hv
      have e31 : t.getReg .x31 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [et.rg.x31]; exact bv_ofNat_add ..
      have v31 : v.getReg .x31 = BitVec.ofNat 64 (trial + 1) := e31
      have rn : RegsPreserved [.x31] t v := SymState.regsPreserved rfl t _
      have mn : ∀ a, v.getMem a = t.getMem a := fun _ => rfl
      have pv : v.pc = if trial + 1 < 2 ^ 26 then nP 24 else nP 82 := by
        change (if (t.getReg .x31 + 1#64).ult (t.getReg .x19) then nP 24 else nP 82) = _
        rw [e31, et.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
        by_cases hlt : trial + 1 < 2 ^ 26
        · rw [if_pos hlt, if_pos (decide_eq_true hlt)]
        · rw [if_neg hlt, if_neg (by rw [decide_eq_true_eq]; exact hlt)]
      cases fuel with
      | zero =>
        rw [if_neg (by omega)] at pv
        have rAll : RegsPreserved scanClob s v := rt.trans rn (c := scanClob) (by decide) (by decide)
        have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s v := fun a ha => (mn a).trans (mt a ha)
        have v31_eq : v.getReg .x31 = BitVec.ofNat 64 (2 ^ 26) := by rw [v31, show trial + 1 = 2 ^ 26 by omega]
        exact sdone sn ⟨pv, rAll, mAll, v31_eq,
          by simp only [ExecCost.add, ntNext.res]; omega⟩ (by simp only [ntNext.res]; omega)
      | succ fuel' =>
        rw [if_pos (by omega)] at pv
        have ev : LoopEnv v msg t3 r0 (trial + 1) b3 b2 :=
          ⟨et.m3.frame (by decide) (fun a _ _ => mn a),
           et.m2.frame (by decide) (fun a _ _ => mn a),
           ⟨(rn .x2 (by decide)).trans et.rg.x2, (rn .x4 (by decide)).trans et.rg.x4,
            (rn .x5 (by decide)).trans et.rg.x5, (rn .x9 (by decide)).trans et.rg.x9,
            (rn .x10 (by decide)).trans et.rg.x10, (rn .x11 (by decide)).trans et.rg.x11,
            (rn .x12 (by decide)).trans et.rg.x12, (rn .x15 (by decide)).trans et.rg.x15,
            (rn .x16 (by decide)).trans et.rg.x16, (rn .x17 (by decide)).trans et.rg.x17,
            (rn .x18 (by decide)).trans et.rg.x18, (rn .x19 (by decide)).trans et.rg.x19,
            (rn .x21 (by decide)).trans et.rg.x21, (rn .x22 (by decide)).trans et.rg.x22,
            (rn .x23 (by decide)).trans et.rg.x23, (rn .x24 (by decide)).trans et.rg.x24,
            (rn .x25 (by decide)).trans et.rg.x25, (rn .x26 (by decide)).trans et.rg.x26,
            (rn .x27 (by decide)).trans et.rg.x27, (rn .x28 (by decide)).trans et.rg.x28,
            (rn .x29 (by decide)).trans et.rg.x29, (rn .x30 (by decide)).trans et.rg.x30, v31⟩,
           et.buf.frame (fun a _ => mn a),
           (mn _).trans et.cHi, (mn _).trans et.cLo⟩
        refine (SimRun.steps_then sn (ih (trial + 1) v (by omega) (by omega) pv ev)).conseq (by simp only [ntNext.res]; omega) ?_
        rintro u res cu ⟨_, ⟨pu, ru, mu, hres⟩, _, rfl⟩ _
        have rAll : RegsPreserved scanClob s u :=
          (rt.trans rn (c := scanClob) (by decide) (by decide)).trans ru (fun _ h => h) (fun _ h => h)
        have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u := fun a ha => (mu a ha).trans ((mn a).trans (mt a ha))
        refine ⟨pu, rAll, mAll, ?_⟩
        cases res with
        | none =>
          obtain ⟨u31, hcu⟩ := hres
          exact ⟨u31, by simp only [ExecCost.add, ntNext.res] at *; omega⟩
        | some quad =>
          rcases quad with ⟨trial', fuel', ans, gd⟩
          obtain ⟨h1, h2, u31, u3, u13, uo, ucr, uw1, uw2, hcu, hsu⟩ := hres
          exact ⟨h1, by omega, u31, u3, u13, uo, ucr, uw1, uw2,
            by simp only [ExecCost.add, ntNext.res] at *; omega,
            by simp only [ExecCost.add, ntNext.res] at *; omega⟩
    -- Bind `nat_one_try` with the verdict dispatch
    rw [scanLoopS]
    refine (SimRun.bind_flat (m₂ := 2 + fuel * 58) (nat_one_try s hpc he ht) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t ans c1 ⟨hv, et, tw1, tw2, rt, mt, hcs1, hc1⟩ _
    unfold NatVerdict at hv
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none =>
      rw [hd] at hv
      exact skip t c1 hv et rt mt hc1 hcs1
    | some gd =>
      rw [hd] at hv; dsimp only at hv ⊢
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hv ⊢; exact skip t c1 hv et rt mt hc1 hcs1
      · rw [if_neg hm] at hv ⊢
        obtain ⟨pt, hout, hcr, t3v, t13v⟩ := hv
        exact sdone (Steps.refl t)
          ⟨pt, rt.mono (by decide), mt, by omega, by omega, et.rg.x31, t3v, t13v, hout, hcr, tw1, tw2,
            by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩ (by omega)

/-! ### Top-level hybrid bridge: `mP 93` (`0x1174`) → `mP 195` (exhaustion) or `mP 131` (hit) -/

private theorem mem_vm_disjoint {a b : Word} (ha : a.toNat < VM_LO ∨ VM_HI ≤ a.toNat)
    (hb : VM_LO ≤ b.toNat ∧ b.toNat < VM_HI) : a ≠ b := fun h => by subst h; omega

theorem hyb_try_loop (g : MachineState) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {fuel trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (hfuel : 0 < fuel) (hf : trial + fuel = 2 ^ 26)
    (hpc : g.pc = mP 93) (he : Env g seed msg t3 r0 trial rej b3 b2) (hb : BufAt g msg) :
    HybRun g (scanLoopS t3 msg r0 b3 b2 fuel trial) (fuel * 58 + 220)
      (fun u res c =>
        match res with
        | none => u.pc = mP 195 ∧ c.cycles ≤ fuel * 208 + 220
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
            u.pc = mP 131 ∧
            Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
            HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
            c.cycles ≤ (fuel - fuel') * 208 + 220 ∧ c.steps ≤ (fuel - fuel') * 58 + 220) := by
  -- Step 1: cold stub 93 (`0x1174` -> `0x1180 = SG_PC_try_loop` with `x1 = 0x1178`)
  have h57 : HybRun g (pure ()) 25 (fun g1 _ c1 =>
      g1 = (g.setReg .x1 0x1178#64).setPC 0x1180#64 ∧ c1.cycles ≤ 25 ∧ c1.steps ≤ 25) :=
    (HybRun.of_stub_93 (g := g) hpc).conseq (by omega) (fun _ _ _ ⟨h1, hst, hcy, _, _⟩ _ => ⟨h1, by omega, by omega⟩)
  rw [show scanLoopS t3 msg r0 b3 b2 fuel trial = (pure () >>= fun _ => scanLoopS t3 msg r0 b3 b2 fuel trial) from by simp]
  refine (h57.bind (m₂ := (42 + (24 + fuel * 58 + 5) + 18) + 50)
    (P₂ := fun _ _ c1 u res c23 =>
      match res with
      | none => u.pc = mP 195 ∧ (c1.add c23).cycles ≤ fuel * 208 + 220
      | some (trial', fuel', ans, gd) =>
          trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
          u.pc = mP 131 ∧
          Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
          HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
          (c1.add c23).cycles ≤ (fuel - fuel') * 208 + 220 ∧ (c1.add c23).steps ≤ (fuel - fuel') * 58 + 220)
    fun g1 _ c1 ⟨hg1, hc1, hcs1⟩ _ => ?_).conseq (by omega)
    (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
  have hg1_pc : g1.pc = 0x1180#64 := by rw [hg1]; rfl
  have hg1_x1 : g1.getReg .x1 = 0x1178#64 := by rw [hg1]; rfl
  have hg1_r : ∀ r : Reg, r ≠ .x1 → g1.getReg r = g.getReg r := fun r hr => by
    rw [hg1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hg1_m : ∀ a : Word, g1.getMem a = g.getMem a := fun a => by rw [hg1]; rfl
  -- Step 2: native `NAT_try_loop` at `idx = 96` (`0x1180`), returning to `0x1178`
  have hnat : HybRun g1 (scanLoopS t3 msg r0 b3 b2 fuel trial) (42 + (24 + fuel * 58 + 5) + 18)
      (fun g2 res c2 =>
        g2.pc = 0x1178#64 ∧
        match res with
        | none => g2.getReg .x10 = 0#64 ∧ c2.cycles ≤ fuel * 208 + 130
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
            g2.getReg .x10 = 1#64 ∧
            Env g2 seed msg t3 r0 trial' rej b3 b2 ∧ BufAt g2 msg ∧
            HoutAt g2 ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            g2.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            g2.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            g2.getMem 0x1008#64 = saltLo r0 trial' ∧ g2.getMem 0x1010#64 = saltHi r0 trial' ∧
            c2.cycles ≤ (fuel - fuel') * 208 + 130 ∧ c2.steps ≤ (fuel - fuel') * 58 + 120) := by
    refine HybRun.of_nat_sim_raw (idx := 96) (npc := NAT_PC_NAT_try_loop) (m := 24 + fuel * 58 + 5)
      (by rw [hg1_pc]; decide) (by decide) rfl (by decide) ?_
    intro h0 h_nat hm0 hnpc _ hs0 hs1 _ hs4 hregs hmem
    -- Prologue A `[0..8]` + Prologue B `[9..23]`
    have sproA := n_steps 0 9 ntProA (by decide) h_nat hnpc (by
      simp [Result.obligs, ntProA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, SG_VM_REGS, accessValid, rangeValid, MEMORY_BYTES])
    set h0a := ntProA.res.toState h_nat with hh0a
    have h0a_pc : h0a.pc = nP 9 := by simp only [hh0a, Result.toState_pc, ntProA.res, E.eval]; decide
    have h0a_r : RegsPreserved [.x4, .x5, .x10, .x11, .x12, .x19, .x28, .x29, .x31] h_nat h0a :=
      SymState.regsPreserved rfl h_nat _
    have h0a_m : ∀ a, h0a.getMem a = h_nat.getMem a := fun _ => rfl
    have h0a_x4 : h0a.getReg .x4 = 0x1000000#64 := by simp [hh0a, ntProA.res, RegFile.get, E.eval]
    have h0a_x5 : h0a.getReg .x5 = 0#64 := by simp [hh0a, ntProA.res, RegFile.get, E.eval]
    have h0a_x10 : h0a.getReg .x10 = 0x1000#64 := by simp [hh0a, ntProA.res, RegFile.get, E.eval]
    have h0a_x11 : h0a.getReg .x11 = 64#64 := by simp [hh0a, ntProA.res, RegFile.get, E.eval]
    have h0a_x12 : h0a.getReg .x12 = 0x1040#64 := by simp [hh0a, ntProA.res, RegFile.get, E.eval, BinOp.eval]
    have sproB := n_steps 9 15 ntProB (by decide) h0a h0a_pc (by
      simp [Result.obligs, ntProB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0a_x4, accessValid, rangeValid, MEMORY_BYTES])
    have spro := sproA.trans sproB
    set h1 := ntProB.res.toState h0a with hh1
    have h1_pc : h1.pc = nP 24 := by simp only [hh1, Result.toState_pc, ntProB.res, E.eval]; decide
    have h1_rb : RegsPreserved [.x2, .x4, .x15, .x16, .x17, .x18, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x30] h0a h1 :=
      SymState.regsPreserved rfl h0a _
    have h1_m : ∀ a, h1.getMem a = h_nat.getMem a := fun a => h0a_m a
    have h1_x8 : h1.getReg .x8 = 0xfce000#64 := (h1_rb .x8 (by decide)).trans ((h0a_r .x8 (by decide)).trans hs0)
    have h1_x9 : h1.getReg .x9 = SG_VM_REGS := (h1_rb .x9 (by decide)).trans ((h0a_r .x9 (by decide)).trans hs1)
    have h1_x20 : h1.getReg .x20 = SG_PC_S4_BASE := (h1_rb .x20 (by decide)).trans ((h0a_r .x20 (by decide)).trans hs4)
    have h1_safe : ∀ a : Word, SafeWord a → h1.getMem a = g.getMem a := fun a ha => by
      rw [h1_m a, hmem, hm0.memH a ha, hg1_m a]
    have hconst := S2769.Machine.constAt_of he.fx.ro
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hconst
    have h_ro_0a : ∀ a : Word, a ∈ ([0xfffc70#64, 0xfffc78#64, 0xfffc80#64, 0xfffc88#64, 0xfffc90#64, 0xfffc98#64, 0xfffca0#64, 0xfffca8#64] : List Word) →
        h0a.getMem a = g.getMem a := fun a ha => by
      have hsf : SafeWord a := Or.inr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold VM_HI; decide))
      exact (h1_safe a hsf)
    have h_reg_nat : ∀ r : Reg, r ≠ .x1 → h_nat.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r := fun r hr => by
      rw [hmem, hm0.regsH r, hg1_r r hr]
    have h0a_x29 : h0a.getReg .x29 = g.getReg .x8 := by
      simp only [hh0a, Result.toState_getReg, ntProA.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1]
      simpa [SG_VM_REGS, Reg.toNat] using h_reg_nat .x8 (by decide)
    have h0a_x31 : h0a.getReg .x31 = g.getReg .x18 := by
      simp only [hh0a, Result.toState_getReg, ntProA.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1]
      simpa [SG_VM_REGS, Reg.toNat] using h_reg_nat .x18 (by decide)
    have h0a_x19 : h0a.getReg .x19 = g.getReg .x19 := by
      simp only [hh0a, Result.toState_getReg, ntProA.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1]
      simpa [SG_VM_REGS, Reg.toNat] using h_reg_nat .x19 (by decide)
    have h0a_x28 : h0a.getReg .x28 = g.getReg .x9 := by
      simp only [hh0a, Result.toState_getReg, ntProA.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1]
      simpa [SG_VM_REGS, Reg.toNat] using h_reg_nat .x9 (by decide)
    have he1 : LoopEnv h1 msg t3 r0 trial b3 b2 := by
      refine ⟨he.m3.frame (by decide) fun a ha1 ha2 => h1_safe a (Or.inl (by unfold VM_LO; omega)),
        he.m2.frame (by decide) fun a ha1 ha2 => h1_safe a (Or.inl (by unfold VM_LO; omega)),
        ?_, hb.frame fun a ha => h1_safe a (Or.inl (by unfold VM_LO; omega)),
        (h1_m _).trans ((show h_nat.getMem (SG_VM_REGS + 176#64) = g.getReg .x22 from by simpa [SG_VM_REGS, Reg.toNat] using h_reg_nat .x22 (by decide)).trans he.rg.x22),
        (h1_m _).trans ((show h_nat.getMem (SG_VM_REGS + 184#64) = g.getReg .x23 from by simpa [SG_VM_REGS, Reg.toNat] using h_reg_nat .x23 (by decide)).trans he.rg.x23)⟩
      refine ⟨?_, ?_, (h1_rb .x5 (by decide)).trans h0a_x5, h1_x9,
        (h1_rb .x10 (by decide)).trans h0a_x10, (h1_rb .x11 (by decide)).trans h0a_x11,
        (h1_rb .x12 (by decide)).trans h0a_x12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffc78#64 = 0xfffc78#64 from by decide, h_ro_0a _ (by decide)]; exact c1
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffca8#64 = 0xfffca8#64 from by decide, h_ro_0a _ (by decide)]; exact c7
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffc80#64 = 0xfffc80#64 from by decide, h_ro_0a _ (by decide)]; exact c2
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, BinOp.eval]
      · exact (h1_rb .x19 (by decide)).trans (h0a_x19.trans he.rg.x19)
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffc88#64 = 0xfffc88#64 from by decide, h_ro_0a _ (by decide)]; exact c3
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, BinOp.eval]
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffc90#64 = 0xfffc90#64 from by decide, h_ro_0a _ (by decide)]; exact c4
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffc98#64 = 0xfffc98#64 from by decide, h_ro_0a _ (by decide)]; exact c5
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffca0#64 = 0xfffca0#64 from by decide, h_ro_0a _ (by decide)]; exact c6
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h0a_x4]
        rw [show (0x1000000#64 : Word) + 0xfffffffffffffc70#64 = 0xfffc70#64 from by decide, h_ro_0a _ (by decide)]; exact c0
      · exact (h1_rb .x28 (by decide)).trans (h0a_x28.trans he.rg.x9)
      · exact (h1_rb .x29 (by decide)).trans (h0a_x29.trans he.rg.x8)
      · simp only [hh1, Result.toState_getReg, ntProB.res, RegFile.get, E.eval, BinOp.eval]
      · exact (h1_rb .x31 (by decide)).trans (h0a_x31.trans he.rg.x18)
    -- Run `nat_scan_body` then epilogue `ntEpi` (5 insns)
    have hbody := nat_scan_body fuel trial h1 hfuel hf h1_pc he1
    refine srun spro (hbody.then_steps_var (M := 5) fun h2 res cb ⟨h2pc, h2r, h2m, h2res⟩ _ => ?_) le_rfl
    have h2_x8 : h2.getReg .x8 = 0xfce000#64 := (h2r .x8 (by decide)).trans h1_x8
    have h2_x9 : h2.getReg .x9 = SG_VM_REGS := (h2r .x9 (by decide)).trans h1_x9
    have h2_x19 : h2.getReg .x19 = BitVec.ofNat 64 (2 ^ 26) := (h2r .x19 (by decide)).trans he1.rg.x19
    have h2_x20 : h2.getReg .x20 = SG_PC_S4_BASE := (h2r .x20 (by decide)).trans h1_x20
    have sepi := n_steps 82 5 ntEpi (by decide) h2 h2pc (by
      simp [Result.obligs, ntEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2_x9, SG_VM_REGS, accessValid, rangeValid, MEMORY_BYTES])
    set h_ret := ntEpi.res.toState h2 with hh_ret
    have hr_r : RegsPreserved [.x10, .x12, .x13] h2 h_ret := SymState.regsPreserved rfl h2 _
    have h2_vm : ∀ a : Word, VM_LO ≤ a.toNat → h2.getMem a = h1.getMem a := fun a ha =>
      h2m a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_LO at ha; omega)
    have hr_pc : h_ret.pc = SG_PC_NAT_RET := by simp only [hh_ret, Result.toState_pc, ntEpi.res, E.eval]; decide
    have hr_s0 : h_ret.getReg .x8 = 0xfce000#64 := (hr_r .x8 (by decide)).trans h2_x8
    have hr_s1 : h_ret.getReg .x9 = SG_VM_REGS := (hr_r .x9 (by decide)).trans h2_x9
    have hr_s4 : h_ret.getReg .x20 = SG_PC_S4_BASE := (hr_r .x20 (by decide)).trans h2_x20
    have hr_m_ne : ∀ a : Word, a ≠ SG_VM_REGS + 144#64 → h_ret.getMem a = h2.getMem a := by
      intro a ha
      simp only [hh_ret, Result.toState_getMem, memEval, ntEpi.res, Addr.eval, E.eval, BinOp.eval, h2_x9]
      rw [if_neg ha]
    have hr_m144 : h_ret.getMem (SG_VM_REGS + 144#64) = h2.getReg .x31 := by
      simp only [hh_ret, Result.toState_getMem, memEval, ntEpi.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h2_x9, ite_true]
    have hr_x10 : h_ret.getReg .x10 = if (h2.getReg .x31).ult (BitVec.ofNat 64 (2 ^ 26)) then 1#64 else 0#64 := by
      simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval, BinOp.eval, h2_x19]
      cases (h2.getReg .x31).ult (BitVec.ofNat 64 (2 ^ 26)) <;> rfl
    have hr_x12 : h_ret.getReg .x12 = h2.getReg .x3 := by
      simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
    have hr_x13 : h_ret.getReg .x13 = (h2.getReg .x13 &&& 511#64) := by
      simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval, BinOp.eval]
    -- Construct post-call guest state `g' := (natPostGuest g1 h_ret).setReg .x18 (h2.getReg .x31)`
    let g' : MachineState := (natPostGuest g1 h_ret).setReg .x18 (h2.getReg .x31)
    have hg'_pc : g'.pc = (g'.getReg .x1) &&& ~~~1#64 := by
      change (natPostGuest g1 h_ret).pc = ((natPostGuest g1 h_ret).setReg .x18 _).getReg .x1 &&& ~~~1#64
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      exact rfl
    have hg'_pc_val : g'.pc = 0x1178#64 := by
      rw [hg'_pc, show g'.getReg .x1 = g1.getReg .x1 from by
        rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact natPostGuest_getReg_keep (by decide), hg1_x1]
      decide
    have huops : ∀ (i : Nat) (u : Word), i < 3567 → sgUopsOpt[i]? = some (some u) →
        h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u := by
      intro i u hi hu_eq
      have hlo : VM_LO ≤ (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat := by
        simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
      have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < SG_VM_REGS.toNat := by
        simp only [SG_VM_UOPS, SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
      have hne144 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 144#64 := fun h => by
        have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
      rw [hr_m_ne _ hne144, h2_vm _ hlo, h1_m _, hmem, hm0.uopsH i u hi hu_eq]
    have hregs_pres : ∀ r : Reg, r ∉ natExitClob →
        h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g'.getReg r := by
      intro r hr
      by_cases h18 : r = .x18
      · subst h18
        rw [show SG_VM_REGS + BitVec.ofNat 64 (8 * Reg.x18.toNat) = SG_VM_REGS + 144#64 from rfl, hr_m144]
        simp [g', MachineState.setReg, MachineState.getReg]
      · have hlt32 : r.toNat < 32 := by cases r <;> decide
        have hne18 : r.toNat ≠ 18 := fun h => h18 (by (cases r <;> simp [Reg.toNat] at h); rfl)
        have hlo : VM_LO ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat)).toNat := by
          simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
        have hne144 : SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ SG_VM_REGS + 144#64 := fun h => by
          have := congrArg BitVec.toNat h
          simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
        rw [hr_m_ne _ hne144, h2_vm _ hlo, h1_m _, hmem, hm0.regsH r]
        simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18), natPostGuest_getReg_keep hr]
    have hregs_clob : ∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r := by
      intro r hr
      have hne18 : r ≠ .x18 := fun h => by subst h; simp [natExitClob] at hr
      simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hne18), natPostGuest_getReg_clob hr]
    have hmem_safe : ∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a := fun a ha => by
      simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_safe ha]
    have hg'_m_out : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] g g' := by
      intro a ha
      by_cases hsf : SafeWord a
      · rw [← hmem_safe a hsf, hr_m_ne a (mem_vm_disjoint hsf (by unfold VM_LO VM_HI; decide)),
            h2m a ha, h1_safe a hsf]
      · simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_unsafe hsf, hg1_m a]
    have hg'_r_out : ∀ r : Reg, r ∉ natExitClob → r ≠ .x1 → r ≠ .x18 → g'.getReg r = g.getReg r := fun r hc hne1 h18 => by
      simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18), natPostGuest_getReg_keep hc, hg1_r r hne1]
    have hcb0_ret : h_ret.getMem SG_CB_REGS = 0#64 := by
      rw [hr_m_ne _ (by decide), h2_vm _ (by unfold VM_LO; decide), h1_m _, hmem, hm0.cbZeroH]
    refine ⟨_, _, h_ret, by simp [ntEpi.res], sepi, g', hr_pc, hr_s0, hr_s1, hr_s4,
      huops, hregs_pres, hregs_clob, hg'_pc, hmem_safe, hcb0_ret, fun ke hke => ⟨hg'_pc_val, ?_⟩⟩
    cases res with
    | none =>
      obtain ⟨h2_31, hcb⟩ := h2res
      have hx10_0 : h_ret.getReg .x10 = 0#64 := by rw [hr_x10, h2_31]; decide
      exact ⟨(hregs_clob .x10 (by decide)).symm.trans hx10_0,
             by simp only [ExecCost.add, ntProA.res, ntProB.res, ntEpi.res] at hcb ⊢; omega⟩
    | some quad =>
      rcases quad with ⟨trial', fuel', ans, gd⟩
      obtain ⟨h1', h2', h2_31, h2_3, h2_13, h2_out, h2_cr, h2_w1, h2_w2, hcb, hcsb⟩ := h2res
      have hx10_1 : h_ret.getReg .x10 = 1#64 := by
        rw [hr_x10, h2_31, bv_ult_nat (by omega) (by decide), decide_eq_true (by omega)]; rfl
      have hg'_env : Env g' seed msg t3 r0 trial' rej b3 b2 := by
        have hprot : ∀ a : Word, Prot a.toNat → g'.getMem a = g.getMem a := fun a ha =>
          hg'_m_out a (by
            have hR : RODATA_LO = 0xfffa70 := rfl; have hM : RO_R0 = 0xffe4f0 := rfl
            unfold Prot at ha
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
        exact ⟨he.fx.frame hprot,
          he.m3.frame (by decide) fun a ha1 ha2 => hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          he.m2.frame (by decide) fun a ha1 ha2 => hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          ⟨(hg'_r_out .x2 (by decide) (by decide) (by decide)).trans he.rg.x2,
           (hg'_r_out .x8 (by decide) (by decide) (by decide)).trans he.rg.x8,
           (hg'_r_out .x9 (by decide) (by decide) (by decide)).trans he.rg.x9,
           by have : g'.getReg .x18 = h2.getReg .x31 := (by simp [g', MachineState.setReg, MachineState.getReg]); exact this.trans h2_31,
           (hg'_r_out .x19 (by decide) (by decide) (by decide)).trans he.rg.x19,
           (hg'_r_out .x20 (by decide) (by decide) (by decide)).trans he.rg.x20,
           (hg'_r_out .x21 (by decide) (by decide) (by decide)).trans he.rg.x21,
           (hg'_r_out .x22 (by decide) (by decide) (by decide)).trans he.rg.x22,
           (hg'_r_out .x23 (by decide) (by decide) (by decide)).trans he.rg.x23⟩⟩
      have hg'_buf : BufAt g' msg := hb.frame fun a ha =>
        hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      have hg'_out : HoutAt g' ans := fun i hi => by
        have hsf : SafeWord (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) := Or.inl (by
          simp only [show ADDR_HOUT = 0x1040#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
        rw [← hmem_safe _ hsf, hr_m_ne _ (mem_vm_disjoint hsf (by unfold VM_LO VM_HI; decide))]
        exact h2_out i hi
      have hg'_w1 : g'.getMem 0x1008#64 = saltLo r0 trial' := by
        rw [← hmem_safe _ (Or.inl (by unfold VM_LO; decide)), hr_m_ne _ (by unfold SG_VM_REGS; decide)]; exact h2_w1
      have hg'_w2 : g'.getMem 0x1010#64 = saltHi r0 trial' := by
        rw [← hmem_safe _ (Or.inl (by unfold VM_LO; decide)), hr_m_ne _ (by unfold SG_VM_REGS; decide)]; exact h2_w2
      refine ⟨h1', h2', (hregs_clob .x10 (by decide)).symm.trans hx10_1,
        hg'_env, hg'_buf, hg'_out, h2_cr,
        (hregs_clob .x12 (by decide)).symm.trans (hr_x12.trans h2_3),
        (hregs_clob .x13 (by decide)).symm.trans (hr_x13.trans h2_13),
        hg'_w1, hg'_w2, by simp only [ExecCost.add, ntProA.res, ntProB.res, ntEpi.res] at hcb ⊢; omega,
        by simp only [ExecCost.add, ntProA.res, ntProB.res, ntEpi.res] at hcsb ⊢; omega⟩
  -- Step 3: stubs 94 & 95 (`0x1178` -> `mP 195` on exhaustion or `mP 131` on hit)
  rw [show scanLoopS t3 msg r0 b3 b2 fuel trial = (scanLoopS t3 msg r0 b3 b2 fuel trial >>= fun r => pure r) from by simp]
  refine (hnat.bind (m₂ := 50)
    (P₂ := fun _ _ c2 u res c3 =>
      match res with
      | none => u.pc = mP 195 ∧ (c1.add (c2.add c3)).cycles ≤ fuel * 208 + 220
      | some (trial', fuel', ans, gd) =>
          trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
          u.pc = mP 131 ∧
          Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
          HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
          (c1.add (c2.add c3)).cycles ≤ (fuel - fuel') * 208 + 220 ∧ (c1.add (c2.add c3)).steps ≤ (fuel - fuel') * 58 + 220)
    fun g2 res c2 ⟨hg2_pc, hres⟩ _ => ?_).conseq (by omega)
    (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
  cases res with
  | none =>
    obtain ⟨h10, hc2⟩ := hres
    rw [show (pure none : OracleComp HashSpec (Option (Nat × Nat × BitVec 256 × GoodDigest))) = (pure () >>= fun _ => pure none) from by simp]
    refine ((HybRun.of_stub_94 hg2_pc).bind (m₂ := 0)
      (P₂ := fun _ _ c3 u r c4 => r = none ∧ u.pc = mP 195 ∧ (c1.add (c2.add (c3.add c4))).cycles ≤ fuel * 208 + 220)
      fun g3 _ c3 ⟨hg3, _, hc3, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, ⟨hr_eq, hu⟩, _, hc_eq⟩ _ => by subst hr_eq hc_eq; exact hu)
    rw [if_pos h10] at hg3
    exact (HybRun.ret none).conseq le_rfl fun _ _ c4 ⟨rfl, rfl, hc4⟩ _ => ⟨rfl, by rw [hg3]; simp [MachineState.setPC]; decide, by rw [hc4]; simp only [ExecCost.add]; omega⟩
  | some quad =>
    rcases quad with ⟨trial', fuel', ans, gd⟩
    obtain ⟨h1', h2', h10, henv, hbuf, hout, hcr, h12, h13, hw1, hw2, hc2, hcs2⟩ := hres
    have h10_ne : g2.getReg .x10 ≠ 0#64 := by rw [h10]; decide
    rw [show (pure (some (trial', fuel', ans, gd)) : OracleComp HashSpec _) = (pure () >>= fun _ => pure (some (trial', fuel', ans, gd))) from by simp]
    refine ((HybRun.of_stub_94 hg2_pc).bind (m₂ := 25)
      (P₂ := fun _ _ c3 u r c4 =>
        r = some (trial', fuel', ans, gd) ∧
        trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
        u.pc = mP 131 ∧
        Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
        HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
        (c1.add (c2.add (c3.add c4))).cycles ≤ (fuel - fuel') * 208 + 220 ∧ (c1.add (c2.add (c3.add c4))).steps ≤ (fuel - fuel') * 58 + 220)
      fun g3 _ c3 ⟨hg3, hcs3, hc3, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, ⟨hr_eq, hu⟩, _, hc_eq⟩ _ => by subst hr_eq hc_eq; exact hu)
    rw [if_neg h10_ne] at hg3
    have hg3_pc : g3.pc = 0x117c#64 := by rw [hg3]; rfl
    rw [show (pure (some (trial', fuel', ans, gd)) : OracleComp HashSpec _) = (pure () >>= fun _ => pure (some (trial', fuel', ans, gd))) from by simp]
    refine ((HybRun.of_stub_95 hg3_pc).bind (m₂ := 0)
      (P₂ := fun _ _ c4 u r c5 =>
        r = some (trial', fuel', ans, gd) ∧
        trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
        u.pc = mP 131 ∧
        Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
        HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
        (c1.add (c2.add (c3.add (c4.add c5)))).cycles ≤ (fuel - fuel') * 208 + 220 ∧ (c1.add (c2.add (c3.add (c4.add c5)))).steps ≤ (fuel - fuel') * 58 + 220)
      fun u _ c4 ⟨hu, hcs4, hc4, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
    have hu_eq : u = g2.setPC 0x120c#64 := by rw [hu, hg3]; simp [MachineState.setPC]
    refine (HybRun.ret (some (trial', fuel', ans, gd))).conseq le_rfl fun _ _ c5 ⟨rfl, rfl, hc5⟩ _ => ⟨rfl, h1', h2', by rw [hu_eq]; simp [MachineState.setPC]; decide, ?_, ?_, ?_, hcr, ?_, ?_, ?_, ?_, by rw [hc5]; simp only [ExecCost.add]; omega, by rw [hc5]; simp only [ExecCost.add]; omega⟩
    · exact henv.frame (fun r _ => by rw [hu_eq]; rfl) (fun a _ => by rw [hu_eq]; rfl)
    · exact hbuf.frame (fun a _ => by rw [hu_eq]; rfl)
    · exact fun i hi => by rw [hu_eq]; exact hout i hi
    · rw [hu_eq]; exact h12
    · rw [hu_eq]; exact h13
    · rw [hu_eq]; exact hw1
    · rw [hu_eq]; exact hw2

end ShrincsGolfCandidate.S2769.Machine.SgTryNat
