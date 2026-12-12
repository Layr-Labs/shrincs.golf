import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.SignTopTry

/-!
# Native `NAT_try_loop` Bridge & `scanLoopS` Equivalence (`SgTryNat.lean`)

Verifies `NAT_CODE_NAT_try_loop` (54 instructions at `0x2620`) on `emuSignImage`:
- `scanLoopS`: pure ideal loop consuming consecutive miss/memoized salt trials
  and stopping on exhaustion (`none`) or the first good, non-memoized digest (`some`).
- `signLoopS_eq_scanLoopS`: exact monadic equivalence with `signLoopS`.
- `nat_try_loop_run`: native execution of `NAT_CODE_NAT_try_loop` on `emuSignImage`
  at `≤ 238` cycles/iteration (reusing `hash64Go_spec` and `checkHmsg_spec`).
- `hyb_try_loop`: full `HybRun` wrapper from `mP 67` (`idx 57`) through stub 57 ->
  `NAT_try_loop` -> stub 58 -> stub 59 -> `mP 157` (exhausted) or `mP 100` (attempt start).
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

/-! ### Symbolic blocks of `NAT_CODE_NAT_try_loop` (54 words at `0x2620`) -/

/-- Old word `i` of the loop: `check_hmsg`'s `addi x10,x0,0` (16) and the `beq x10` after it (58) are gone. -/
def nI (i : Nat) : Nat := i - (if 16 < i then 1 else 0) - (if 58 < i then 1 else 0)
abbrev nP (i : Nat) : Word := NAT_PC_NAT_try_loop + BitVec.ofNat 64 (4 * nI i)
abbrev nC (i n : Nat) : List (BitVec 32) := (NAT_CODE_NAT_try_loop.drop (nI i)).take n

theorem n_steps (i n : Nat) {r : Result} (h : symRun {} (nC i n) (nP i) 60 = some r)
    (hin : nI i + n ≤ NAT_CODE_NAT_try_loop.length) (s : MachineState)
    (hpc : s.pc = nP i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_NAT_NAT_try_loop (nI i) n hin) s hpc ho

shrincs_block ntPro  := symRun {} (nC 0 8)  (nP 0)  60
shrincs_block ntSalt := symRun {} (nC 8 8)  (nP 8)  60
shrincs_block ntBr0  := symRun {} (nC 58 1) (nP 58) 60
shrincs_block ntGate := symRun {} (nC 59 2) (nP 59) 60
shrincs_block ntG1   := symRun {} (nC 61 1) (nP 61) 60
shrincs_block ntG2   := symRun {} (nC 62 1) (nP 62) 60
shrincs_block ntG3   := symRun {} (nC 63 1) (nP 63) 60
shrincs_block ntM3a  := symRun {} (nC 64 3) (nP 64) 60
shrincs_block ntM3b  := symRun {} (nC 67 2) (nP 67) 60
shrincs_block ntM2a  := symRun {} (nC 69 4) (nP 69) 60
shrincs_block ntM2b  := symRun {} (nC 73 2) (nP 73) 60
shrincs_block ntHit  := symRun {} (nC 75 1) (nP 75) 60
shrincs_block ntNext := symRun {} (nC 76 2) (nP 76) 60
shrincs_block ntExh  := symRun {} (nC 78 1) (nP 78) 60
shrincs_block ntEpi  := symRun {} (nC 79 6) (nP 79) 60
shrincs_block ntBm   := symRun {} (nC 85 7) (nP 85) 60

/-! ### Registers kept across the inner native loop -/

structure LoopRegs (s : MachineState) (t3 : Scheme.Top) (r0 : MRVal) (trial : Nat) : Prop where
  x3  : s.getReg .x3 = 0x1000#64
  x4  : s.getReg .x4 = 0x1000000#64
  x8  : s.getReg .x8 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x9  : s.getReg .x9 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x18 : s.getReg .x18 = BitVec.ofNat 64 trial
  x19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)
  x22 : s.getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T)

theorem LoopRegs.frame {s t : MachineState} {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat}
    (h : LoopRegs s t3 r0 trial) (hr : RegsPreserved bClob s t) : LoopRegs t t3 r0 trial :=
  ⟨(hr .x3 (by decide)).trans h.x3, (hr .x4 (by decide)).trans h.x4,
   (hr .x8 (by decide)).trans h.x8, (hr .x9 (by decide)).trans h.x9,
   (hr .x18 (by decide)).trans h.x18, (hr .x19 (by decide)).trans h.x19,
   (hr .x22 (by decide)).trans h.x22, (hr .x23 (by decide)).trans h.x23⟩

structure LoopEnv (s : MachineState) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (trial : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop where
  ro  : RodataAt s
  m3  : Bits s 0x60000 512 (fun i => b3.contains i)
  m2  : Bits s 0x61000 262144 (fun i => b2.contains (i / 512, i % 512))
  rg  : LoopRegs s t3 r0 trial
  buf : BufAt s msg

theorem LoopEnv.frame {s t : MachineState} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : LoopEnv s msg t3 r0 trial b3 b2) (hr : RegsPreserved bClob s t)
    (hm : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t) : LoopEnv t msg t3 r0 trial b3 b2 := by
  have hro : RodataAt t := fun i hi => (hm _ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have : RODATA_LO = 0xfffa70 := rfl
    rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (h.ro i hi)
  have hm3 : Bits t 0x60000 512 (fun i => b3.contains i) := h.m3.frame (by decide) fun a ha1 ha2 =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hm2 : Bits t 0x61000 262144 (fun i => b2.contains (i / 512, i % 512)) := h.m2.frame (by decide) fun a ha1 ha2 =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hbuf : BufAt t msg := h.buf.frame fun a ha =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  exact ⟨hro, hm3, hm2, h.rg.frame hr, hbuf⟩

/-! ### Native helper lemmas (`bm`, `memo3`, `memo2`, `gate`, `verdict`, `one_try`) -/

private theorem nat_bm_run (s : MachineState) (hpc : s.pc = nP 85) {i base : Nat} (hi : i < 2 ^ 18)
    (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 i) (h7 : s.getReg .x7 = BitVec.ofNat 64 base) :
    ∃ t, Steps emuSignImage s 7 7 t ∧ t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ∧
      t.getReg .x31 = 1#64 <<< ((BitVec.ofNat 64 i).toNat % 64) ∧
      RegsPreserved [.x6, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hA : BitVec.ofNat 64 base + (BitVec.ofNat 64 i >>> 6) <<< 3 = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
    rw [BitVec.add_comm]; exact bitA i base (by omega)
  refine ⟨_, n_steps 85 7 ntBm (by decide) s hpc ?_, rfl, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [Result.obligs, ntBm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · simp only [Result.toState_getReg, ntBm.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
  · simp only [Result.toState_getReg, ntBm.res, RegFile.get, E.eval, BinOp.eval, h5]

private theorem nat_memo3_run (s : MachineState) (hpc : s.pc = nP 64) {i : Nat} (hi : i < 512)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 i) {f : Nat → Bool} (hb : Bits s 0x60000 512 f) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = (if f i then nP 76 else nP 69) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := n_steps 64 3 ntM3a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (ntM3a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (ntM3a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (ntM3a.res.toState s).pc = nP 85 := by simp [Result.toState_pc, ntM3a.res, E.eval]; decide
  obtain ⟨u, s2, p2, u28, u31, r2, m2⟩ := nat_bm_run (ntM3a.res.toState s) p1 (i := i) (base := 0x60000) (by omega) (by decide) (by decide) h12 rfl
  have p2' : u.pc = nP 67 := p2.trans (by
    simp [Result.toState_getReg, ntM3a.res, RegFile.get, E.eval]; decide)
  have s3 := n_steps 67 2 ntM3b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (ntM3b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_,
    (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then nP 76 else nP 69) = _
  rw [u28, m1, u31, bit_test_mask, hb i hi]

private theorem nat_memo2_run (s : MachineState) (hpc : s.pc = nP 69) {i j : Nat} (hi : i < 512) (hj : j < 512)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 i) (h13 : s.getReg .x13 = BitVec.ofNat 64 j)
    {f : Nat → Bool} (hb : Bits s 0x61000 262144 f) :
    ∃ t, Steps emuSignImage s 13 13 t ∧ t.pc = (if f (i * 512 + j) then nP 76 else nP 75) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := n_steps 69 4 ntM2a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (ntM2a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (ntM2a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (ntM2a.res.toState s).pc = nP 85 := by simp [Result.toState_pc, ntM2a.res, E.eval]; decide
  have h5 : (ntM2a.res.toState s).getReg .x5 = BitVec.ofNat 64 (i * 512 + j) := by
    change s.getReg .x12 <<< 9 ||| s.getReg .x13 = _; rw [h12, h13, idx2 hi hj]
  obtain ⟨u, s2, p2, u28, u31, r2, m2⟩ := nat_bm_run (ntM2a.res.toState s) p1 (i := i * 512 + j) (base := 0x61000) (by omega) (by decide) (by decide) h5 rfl
  have p2' : u.pc = nP 73 := p2.trans (by
    simp [Result.toState_getReg, ntM2a.res, RegFile.get, E.eval]; decide)
  have s3 := n_steps 73 2 ntM2b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (ntM2b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_,
    (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then nP 76 else nP 75) = _
  rw [u28, m1, u31, bit_test_mask, hb _ (by omega)]

private theorem nat_gate_run (s : MachineState) (hpc : s.pc = nP 59) {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat}
    (h : LoopRegs s t3 r0 trial) {lf c : Nat} (hlf : lf < 412)
    (hc : c < 2 ^ 64) (h11 : s.getReg .x11 = BitVec.ofNat 64 c) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    ∃ t k, k ≤ 4 ∧ Steps emuSignImage s k k t ∧
      t.pc = (if c = (authTopStrip (topSib t3 lf)).2 then nP 64 else nP 76) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hT : ∀ x : Nat, x % HMSG_T < 2 ^ 64 := fun x => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have tr : ∀ (σ : SymState) (v : MachineState) (pc : Word), regFilePreserved [] σ.regs = true →
      RegsPreserved [.x5] s v → RegsPreserved [.x5] s (σ.toState v pc) :=
    fun σ v pc h hv => hv.trans (SymState.regsPreserved h v pc) (fun _ h => h) (by decide)
  have s1 := n_steps 59 2 ntGate (by decide) s hpc trivial
  have p1 : (ntGate.res.toState s).pc = if lf / 256 = 0 then nP 61 else nP 63 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then nP 63 else nP 61) = _
    rw [h12, bv_shr_ofNat_eq lf 8 (by omega)]
    by_cases h0 : lf / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show lf / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved [.x5] s (ntGate.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (ntGate.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize ntGate.res.toState s = u at *
  rw [topStrip t3 hlf]
  by_cases h0 : lf / 256 = 0
  · rw [if_pos h0] at p1 ⊢
    have s2 := n_steps 61 1 ntG1 (by decide) u p1 trivial
    have p2 : (ntG1.res.toState u).pc = if c = TA t3 1 % HMSG_T then nP 62 else nP 76 := by
      change (if u.getReg .x11 != u.getReg .x23 then nP 76 else nP 62) = _
      rw [r1 _ (by decide), r1 _ (by decide), h11, h.x23]
      by_cases h1 : c = TA t3 1 % HMSG_T
      · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
      · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]
    by_cases h1 : c = TA t3 1 % HMSG_T
    · rw [if_pos h1] at p2 ⊢
      exact ⟨_, 4, le_rfl, (s1.trans s2).trans (n_steps 62 1 ntG2 (by decide) _ p2 trivial), rfl, tr _ _ _ rfl (tr _ _ _ rfl r1), m1⟩
    · rw [if_neg h1] at p2 ⊢
      exact ⟨_, 3, by decide, s1.trans s2, p2, tr _ _ _ rfl r1, m1⟩
  · rw [if_neg h0] at p1 ⊢
    refine ⟨_, 3, by decide, s1.trans (n_steps 63 1 ntG3 (by decide) u p1 trivial), ?_, tr _ _ _ rfl r1, m1⟩
    change (if u.getReg .x11 != u.getReg .x22 then nP 76 else nP 64) = _
    rw [r1 _ (by decide), r1 _ (by decide), h11, h.x22]
    by_cases h1 : c = TA t3 0 % HMSG_T
    · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
    · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]

private def NatVerdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = nP 76
  | some gd =>
      if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = nP 76
      else t.pc = nP 75 ∧ t.getReg .x10 = 1#64 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧
           t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val

private theorem nat_verdict_run (s : MachineState) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)} (h : LoopEnv s msg t3 r0 trial b3 b2)
    (ans : BitVec 256) (ho : HoutAt s ans)
    (hd : match decodeHMsg ans with
      | none => s.pc = nP 76
      | some (gd, c) => s.pc = nP 59 ∧ s.getReg .x10 = 1#64 ∧ s.getReg .x11 = BitVec.ofNat 64 c ∧
          s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 30 ∧ Steps emuSignImage s k k t ∧ NatVerdict t t3 b3 b2 ans ∧
      RegsPreserved bClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps emuSignImage s 0 0 s := Steps.refl s
  have r1 : RegsPreserved [] s s := fun _ _ => rfl
  have m1 : ∀ a, s.getMem a = s.getMem a := fun _ => rfl
  unfold NatVerdict decodeHMsgTarget
  cases hdec : decodeHMsg ans with
  | none =>
    rw [hdec] at hd
    exact ⟨_, 0, by decide, s1, hd, r1.mono (by decide), m1⟩
  | some p =>
    obtain ⟨gd, carry⟩ := p
    rw [hdec] at hd
    obtain ⟨p1, h10, h11, h12, h13⟩ := hd
    have hc : carry < 2 ^ 64 := by
      unfold decodeHMsg at hdec
      split at hdec
      · cases hdec; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
      · cases hdec
    have hlf3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    have hlf2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    obtain ⟨u, k2, hk2, s2, pu, r2, m2⟩ := nat_gate_run s p1 (h.rg.frame (r1.mono (by decide))) hlf3 hc
      ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h12)
    have r12 : RegsPreserved [.x5] s u := r1.trans r2 (by decide) (by decide)
    have m12 : ∀ a, u.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    dsimp only
    by_cases htg : carry = tgt t3 gd.pos.lf3.val
    · rw [if_pos htg]
      rw [if_pos htg] at pu
      obtain ⟨v, s3, pv, r3, m3⟩ := nat_memo3_run u pu (by omega) ((r12 .x12 (by decide)).trans h12)
        (h.m3.frame (by decide) fun a _ _ => m12 a)
      have r123 : RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s v := r12.trans r3 (by decide) (by decide)
      have m123 : ∀ a, v.getMem a = s.getMem a := fun a => (m3 a).trans (m12 a)
      by_cases hb3 : b3.contains gd.pos.lf3.val = true
      · simp only [hb3, Bool.true_or, ↓reduceIte]
        rw [if_pos hb3] at pv
        exact ⟨v, 0 + k2 + 12, by omega, (s1.trans s2).trans s3, pv, r123.mono (by decide), m123⟩
      · simp only [Bool.not_eq_true] at hb3
        simp only [hb3, Bool.false_or]
        rw [hb3, if_neg (by decide)] at pv
        obtain ⟨w, s4, pw, r4, m4⟩ := nat_memo2_run v pv (by omega) hlf2 ((r123 .x12 (by decide)).trans h12)
          ((r123 .x13 (by decide)).trans h13) (h.m2.frame (by decide) fun a _ _ => m123 a)
        have r1234' : RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s w := r123.trans r4 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)
        have r1234 : RegsPreserved bClob s w := r1234'.mono (by decide)
        have m1234 : ∀ a, w.getMem a = s.getMem a := fun a => (m4 a).trans (m123 a)
        have hidx : (gd.pos.lf3.val * 512 + gd.pos.lf2.val) / 512 = gd.pos.lf3.val ∧
            (gd.pos.lf3.val * 512 + gd.pos.lf2.val) % 512 = gd.pos.lf2.val := by omega
        rw [hidx.1, hidx.2] at pw
        by_cases hb2 : b2.contains (gd.pos.lf3.val, gd.pos.lf2.val) = true
        · simp only [hb2, ↓reduceIte]; rw [if_pos hb2] at pw
          exact ⟨w, 0 + k2 + 12 + 13, by omega, ((s1.trans s2).trans s3).trans s4, pw, r1234, m1234⟩
        · simp only [hb2, ↓reduceIte]; rw [if_neg hb2] at pw
          refine ⟨w, 0 + k2 + 12 + 13, by omega, ((s1.trans s2).trans s3).trans s4,
            ⟨pw, (r1234' .x10 (by decide)).trans h10, fun i hi => (m1234 _).trans (ho i hi), ⟨carry, rfl⟩,
              (r1234' .x12 (by decide)).trans h12, (r1234' .x13 (by decide)).trans h13⟩, r1234, m1234⟩
    · rw [if_neg htg]; rw [if_neg htg] at pu
      exact ⟨u, 0 + k2, by omega, s1.trans s2, pu, r12.mono (by decide), m12⟩

private theorem nat_one_try (s : MachineState) (hpc : s.pc = nP 8) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : LoopEnv s msg t3 r0 trial b3 b2) (ht : trial < 2 ^ 64) :
    SimRun emuSignImage s (hQuery (wireHMsg (widen (rAtM r0 trial)) msg)) 96
      (fun t ans c =>
        NatVerdict t t3 b3 b2 ans ∧
        LoopEnv t msg t3 r0 trial b3 b2 ∧
        t.getMem 0x1008#64 = saltLo r0 trial ∧
        t.getMem 0x1010#64 = saltHi r0 trial ∧
        RegsPreserved bClob s t ∧
        MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
        c.cycles ≤ 236) := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 := n_steps 8 8 ntSalt (by decide) s hpc (by
    simp [Result.obligs, ntSalt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.rg.x3, accessValid, rangeValid, MEMORY_BYTES])
  set u := ntSalt.res.toState s with hu
  have p1 : u.pc = NAT_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, Result.toState_pc, ntSalt.res, E.eval]; decide
  have ux1 : u.getReg .x1 = nP 16 := by
    simp only [hu, Result.toState_getReg, ntSalt.res, RegFile.get, E.eval]; decide
  have r1 : RegsPreserved [.x1, .x6, .x7] s u := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1008, 0x1018)] s u := SymState.memEqOutside s _ fun kv hkv a ha => by
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [ntSalt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, h.rg.x3] at h0
  have w1 : u.getMem 0x1008#64 = saltLo r0 trial := by
    simp only [hu, Result.toState_getMem, memEval, ntSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.rg.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, show (4096#64 : Word) + 8#64 = 4104#64 from rfl,
      show (4104#64 : Word) = 4112#64 ↔ False from by decide, ite_false, ite_true]
    rw [h.rg.x8, h.rg.x18]; exact e1
  have w2 : u.getMem 0x1010#64 = saltHi r0 trial := by
    simp only [hu, Result.toState_getMem, memEval, ntSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.rg.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, ite_true]
    rw [saltHi, ← e2, ← h.rg.x8, ← h.rg.x18, ← h.rg.x9]; rfl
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
  have hgo := hash64Go_spec codeAt_NAT_hash_merge_m u p1 ((r1 .x3 (by decide)).trans h.rg.x3) ws hwu
  rw [hws] at hgo
  refine srun (m := 88) s1 ?_ (by decide)
  refine hgo.then_steps_var (M := 82) ?_
  rintro z ans c1 ⟨hzp, _, _, _, _, hw0, hw1, hw2, hw3, hzr, hwo, rfl⟩ _
  rw [ux1] at hzp
  replace hzp : z.pc = nP 16 := hzp.trans (by decide)
  have hch_at : CodeAt emuSignImage (nP 16) CodeW.Dig.M.CODE_check_hmsgS := by
    have h1 := CodeAt.sub codeAt_NAT_NAT_try_loop 16 41 (by decide)
    rw [show (NAT_CODE_NAT_try_loop.drop 16).take 41 = CodeW.Dig.M.CODE_check_hmsgS by decide +kernel] at h1
    exact h1
  have rY : RegsPreserved bClob s z := fun r hr => by
    rw [hzr.mono (c₂ := bClob) (by decide) r hr, r1.mono (c₂ := bClob) (by decide) r hr]
  have mY : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s z := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [hwo a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have wy1 : z.getMem 0x1008#64 = saltLo r0 trial := by rw [hwo _ (by decide), w1]
  have wy2 : z.getMem 0x1010#64 = saltHi r0 trial := by rw [hwo _ (by decide), w2]
  have eY : LoopEnv z msg t3 r0 trial b3 b2 := h.frame rY mY
  have oY : HoutAt z ans := fun i hi => by interval_cases i; exacts [hw0, hw1, hw2, hw3]
  obtain ⟨x, k, cyc, hk, hcyc, s3, r3, m3, hd0⟩ := checkHmsgS_spec hch_at z hzp eY.rg.x3 eY.rg.x4 ans eY.ro oY
  have hd : match decodeHMsg ans with
      | none => x.pc = nP 76
      | some (gd, c) => x.pc = nP 59 ∧ x.getReg .x10 = 1#64 ∧ x.getReg .x11 = BitVec.ofNat 64 c ∧
          x.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ x.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    rcases hq : decodeHMsg ans with _ | ⟨gd, cr⟩ <;> rw [hq] at hd0
    · exact hd0.trans (by decide)
    · exact ⟨hd0.1.trans (by decide), hd0.2⟩
  have m3' : ∀ a, x.getMem a = z.getMem a := fun a => m3 a (by simp)
  have eX : LoopEnv x msg t3 r0 trial b3 b2 := eY.frame (r3.mono (by decide)) (fun a _ => m3' a)
  obtain ⟨t, k', hk', s4, hV, r4, m4⟩ := nat_verdict_run x eX ans (fun i hi => (m3' _).trans (oY i hi)) hd
  have r34 : RegsPreserved bClob z t := r3.trans r4 (c := bClob) (by decide) (by decide)
  have m34 : ∀ a, t.getMem a = z.getMem a := fun a => (m4 a).trans (m3' a)
  have rAll : RegsPreserved bClob s t := rY.trans r34 (fun _ h => h) (fun _ h => h)
  have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t := fun a ha => (m34 a).trans (mY a ha)
  refine ⟨_, _, t, ?_, s3.trans s4, hV, eY.frame r34 (fun a _ => m34 a),
    (m34 _).trans wy1, (m34 _).trans wy2, rAll, mAll, ?_⟩
  · change k + k' ≤ 82; omega
  · change 8 + (5 + ORACLE_QUERY_RISCV_CYCLES + (cyc + k')) ≤ 236
    unfold ORACLE_QUERY_RISCV_CYCLES; omega

/-! ### Inner native scan loop from `nP 8` to `nP 79` -/

private theorem nat_scan_body {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {b3 : List Nat} {b2 : List (Nat × Nat)} :
    ∀ fuel trial s, fuel > 0 → trial + fuel = 2 ^ 26 → s.pc = nP 8 →
      LoopEnv s msg t3 r0 trial b3 b2 →
      SimRun emuSignImage s (scanLoopS t3 msg r0 b3 b2 fuel trial) (fuel * 99 + 2)
        (fun t res c =>
          t.pc = nP 79 ∧
          t.getReg .x3 = 0x1000#64 ∧
          RegsPreserved (bClob ++ [.x18]) s t ∧
          MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
          match res with
          | none => t.getReg .x10 = 0#64 ∧ t.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) ∧ c.cycles ≤ fuel * 238 + 2
          | some (trial', fuel', ans, gd) =>
              trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
              t.getReg .x10 = 1#64 ∧ t.getReg .x18 = BitVec.ofNat 64 trial' ∧
              t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
              t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
              HoutAt t ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
              t.getMem 0x1008#64 = saltLo r0 trial' ∧ t.getMem 0x1010#64 = saltHi r0 trial' ∧
              c.cycles ≤ (fuel - fuel') * 238 + 2 ∧ c.steps ≤ (fuel - fuel') * 99 + 2) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h0; omega
  | succ fuel ih =>
    intro trial s _ hf hpc he
    have ht : trial < 2 ^ 64 := by omega
    have skip : ∀ t (c : ExecCost), t.pc = nP 76 → LoopEnv t msg t3 r0 trial b3 b2 →
        RegsPreserved bClob s t → MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t →
        c.cycles ≤ 236 → c.steps ≤ 96 →
        SimRun emuSignImage t (scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)) (3 + fuel * 99 + 2)
          (fun u res c' =>
            u.pc = nP 79 ∧ u.getReg .x3 = 0x1000#64 ∧
            RegsPreserved (bClob ++ [.x18]) s u ∧
            MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u ∧
            match res with
            | none => u.getReg .x10 = 0#64 ∧ u.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) ∧ (c.add c').cycles ≤ (fuel + 1) * 238 + 2
            | some (trial', fuel', ans, gd) =>
                trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel + 1 ∧
                u.getReg .x10 = 1#64 ∧ u.getReg .x18 = BitVec.ofNat 64 trial' ∧
                u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
                HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
                u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
                (c.add c').cycles ≤ ((fuel + 1) - fuel') * 238 + 2 ∧ (c.add c').steps ≤ ((fuel + 1) - fuel') * 99 + 2) := by
      intro t c pt et rt mt hc hcs
      have sn := n_steps 76 2 ntNext (by decide) t pt trivial
      set v := ntNext.res.toState t with hv
      have e18 : t.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [et.rg.x18]; exact bv_ofNat_add ..
      have v18 : v.getReg .x18 = BitVec.ofNat 64 (trial + 1) := e18
      have rn : RegsPreserved [.x18] t v := SymState.regsPreserved rfl t _
      have mn : ∀ a, v.getMem a = t.getMem a := fun _ => rfl
      have pv : v.pc = if trial + 1 < 2 ^ 26 then nP 8 else nP 78 := by
        change (if (t.getReg .x18 + 1#64).ult (t.getReg .x19) then nP 8 else nP 78) = _
        rw [e18, et.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
        by_cases hlt : trial + 1 < 2 ^ 26
        · rw [if_pos hlt, if_pos (decide_eq_true hlt)]
        · rw [if_neg hlt, if_neg (by rw [decide_eq_true_eq]; exact hlt)]
      cases fuel with
      | zero =>
        rw [if_neg (by omega)] at pv
        have sx := n_steps 78 1 ntExh (by decide) v pv trivial
        set w := ntExh.res.toState v with hw
        have rx : RegsPreserved [.x10] v w := SymState.regsPreserved rfl v _
        have rAll : RegsPreserved (bClob ++ [.x18]) s w :=
          (rt.trans rn (c := bClob ++ [.x18]) (by decide) (by decide)).trans rx (fun _ h => h) (by decide)
        have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s w := fun a ha => (mn a).trans (mt a ha)
        have w18 : w.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) := by
          rw [rx .x18 (by decide), v18]; exact congrArg (BitVec.ofNat 64) (by omega)
        exact sdone (sn.trans sx) ⟨rfl, (rAll .x3 (by decide)).trans he.rg.x3, rAll, mAll,
          rfl, w18, by simp only [ExecCost.add, ntNext.res, ntExh.res]; omega⟩ (by simp only [ntNext.res, ntExh.res]; omega)
      | succ fuel' =>
        rw [if_pos (by omega)] at pv
        have ev : LoopEnv v msg t3 r0 (trial + 1) b3 b2 :=
          ⟨fun i hi => (mn _).trans (et.ro i hi), et.m3.frame (by decide) fun a _ _ => mn a,
           et.m2.frame (by decide) fun a _ _ => mn a,
           ⟨(rn .x3 (by decide)).trans et.rg.x3, (rn .x4 (by decide)).trans et.rg.x4,
            (rn .x8 (by decide)).trans et.rg.x8, (rn .x9 (by decide)).trans et.rg.x9,
            v18, (rn .x19 (by decide)).trans et.rg.x19,
            (rn .x22 (by decide)).trans et.rg.x22, (rn .x23 (by decide)).trans et.rg.x23⟩,
           et.buf.frame fun a _ => mn a⟩
        refine srun sn ((ih (trial + 1) v (by omega) (by omega) pv ev).conseq le_rfl ?_) (by simp only [ntNext.res]; omega)
        rintro u res c' ⟨pu, u3, ru, mu, hres⟩ _
        have rAll : RegsPreserved (bClob ++ [.x18]) s u :=
          (rt.trans rn (c := bClob ++ [.x18]) (by decide) (by decide)).trans ru (fun _ h => h) (fun _ h => h)
        have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u := fun a ha => (mu a ha).trans ((mn a).trans (mt a ha))
        refine ⟨pu, u3, rAll, mAll, ?_⟩
        cases res with
        | none =>
          obtain ⟨u10, u18, hc'⟩ := hres
          exact ⟨u10, u18, by simp only [ExecCost.add, ntNext.res] at hc' ⊢; omega⟩
        | some quad =>
          rcases quad with ⟨trial', fuel'', ans, gd⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hc', hcs'⟩ := hres
          exact ⟨h1, by omega, h3, h4, h5, h6, h7, h8, h9, h10, by simp only [ExecCost.add, ntNext.res] at hc' ⊢; omega, by simp only [ExecCost.add, ntNext.res] at hcs' ⊢; omega⟩
    unfold scanLoopS
    refine ((nat_one_try s hpc he ht).bind (m₂ := 3 + fuel * 99 + 2)
      (P₂ := fun _ _ c u res c' =>
        u.pc = nP 79 ∧ u.getReg .x3 = 0x1000#64 ∧
        RegsPreserved (bClob ++ [.x18]) s u ∧
        MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u ∧
        match res with
        | none => u.getReg .x10 = 0#64 ∧ u.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) ∧ (c.add c').cycles ≤ (fuel + 1) * 238 + 2
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel + 1 ∧
            u.getReg .x10 = 1#64 ∧ u.getReg .x18 = BitVec.ofNat 64 trial' ∧
            u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
            (c.add c').cycles ≤ ((fuel + 1) - fuel') * 238 + 2 ∧ (c.add c').steps ≤ ((fuel + 1) - fuel') * 99 + 2)
      ?_).conseq (by omega) (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    rintro t ans c ⟨hV, et, w1, w2, rt, mt, hc⟩ hcs
    unfold NatVerdict at hV
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => rw [hd] at hV; exact skip t c hV et rt mt hc hcs
    | some gd =>
      rw [hd] at hV; dsimp only at hV ⊢
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hV ⊢; exact skip t c hV et rt mt hc hcs
      · rw [if_neg hm] at hV ⊢
        obtain ⟨pt, t10, ho, hcr, t12, t13⟩ := hV
        have sh := n_steps 75 1 ntHit (by decide) t pt trivial
        set w := ntHit.res.toState t with hw
        have rh : RegsPreserved [] t w := SymState.regsPreserved rfl t _
        have rAll : RegsPreserved (bClob ++ [.x18]) s w :=
          (rt.mono (by decide)).trans rh (fun _ h => h) (by decide)
        exact sdone sh ⟨by simp only [hw, Result.toState_pc, ntHit.res, E.eval]; decide,
          (rAll .x3 (by decide)).trans he.rg.x3, rAll, mt,
          by omega, by omega, (rh .x10 (by decide)).trans t10, (rh .x18 (by decide)).trans et.rg.x18,
          (rh .x12 (by decide)).trans t12, (rh .x13 (by decide)).trans t13,
          ho, hcr, w1, w2, by simp only [ExecCost.add, ntHit.res]; omega, by simp only [ExecCost.add, ntHit.res]; omega⟩ (by simp only [ntHit.res]; omega)

/-! ### Full `NAT_try_loop` wrapper from `0x2620` to `SG_PC_NAT_RET` and `HybRun` bridge -/

private theorem mem_vm_disjoint {a b : Word} (ha : a.toNat < VM_LO ∨ VM_HI ≤ a.toNat)
    (hb : VM_LO ≤ b.toNat ∧ b.toNat < VM_HI) : a ≠ b := fun h => by subst h; omega

private theorem natExitClob_not_pro : ∀ r : Reg, r ∈ natExitClob → r ∉ ([.x8, .x9, .x18, .x19, .x22, .x23] : List Reg) := by decide
private theorem natExitClob_sub_entry : ∀ r : Reg, r ∈ natExitClob → r ∈ natEntryRegs := by decide
private theorem x1_mem_bClob : Reg.x1 ∈ bClob := by decide

theorem hyb_try_loop (g : MachineState) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {fuel trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (hfuel : fuel > 0) (hf : trial + fuel = 2 ^ 26)
    (hpc : g.pc = mP 67) (he : Env g seed msg t3 r0 trial rej b3 b2) (hb : BufAt g msg) :
    HybRun g (scanLoopS t3 msg r0 b3 b2 fuel trial) (30 + (42 + (8 + (fuel * 99 + 2) + 8) + 18) + 60)
      (fun u res c =>
        match res with
        | none => u.pc = mP 157 ∧ c.cycles ≤ fuel * 238 + 180
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
            u.pc = mP 100 ∧
            Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
            HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
            c.cycles ≤ (fuel - fuel') * 238 + 210 ∧ c.steps ≤ (fuel - fuel') * 99 + 210) := by
  -- Step 1: cold stub 57 (`mP 67 = 0x10e4`: `jal x1, +12` -> `pc = 0x10f0`, `x1 = 0x10e8`)
  have h57 : HybRun g (pure ()) 30 (fun g1 _ c1 =>
      g1 = (g.setReg .x1 0x10e0#64).setPC 0x10e8#64 ∧ c1.cycles ≤ 30 ∧ c1.steps ≤ 30) :=
    (HybRun.of_stub_55 (g := g) hpc).conseq (by omega) (fun _ _ _ ⟨h1, hst, hcy, _, _⟩ _ => ⟨h1, by omega, by omega⟩)
  rw [show scanLoopS t3 msg r0 b3 b2 fuel trial = (pure () >>= fun _ => scanLoopS t3 msg r0 b3 b2 fuel trial) from by simp]
  refine (h57.bind (m₂ := (42 + (8 + (fuel * 99 + 2) + 8) + 18) + 60)
    (P₂ := fun _ _ c1 u res c23 =>
      match res with
      | none => u.pc = mP 157 ∧ (c1.add c23).cycles ≤ fuel * 238 + 180
      | some (trial', fuel', ans, gd) =>
          trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
          u.pc = mP 100 ∧
          Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
          HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
          (c1.add c23).cycles ≤ (fuel - fuel') * 238 + 210 ∧ (c1.add c23).steps ≤ (fuel - fuel') * 99 + 210)
    fun g1 _ c1 ⟨hg1, hc1, hcs1⟩ _ => ?_).conseq (by omega)
    (fun u res c ⟨_, _, c1, c2, _, _, hres, _, hc_eq⟩ _ => by subst hc_eq; exact hres)
  -- Step 2: native call `idx 60` (`0x10f0` -> `NAT_PC_NAT_try_loop = 0x2620`)
  have hg1_pc : g1.pc = 0x10e8#64 := by rw [hg1]; rfl
  have hg1_x1 : g1.getReg .x1 = 0x10e0#64 := by rw [hg1]; rfl
  have hg1_r : ∀ r : Reg, r ≠ .x1 → g1.getReg r = g.getReg r := fun r hr => by
    rw [hg1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hg1_m : ∀ a, g1.getMem a = g.getMem a := fun a => by rw [hg1]; rfl
  have hnat : HybRun g1 (scanLoopS t3 msg r0 b3 b2 fuel trial) (42 + (8 + (fuel * 99 + 2) + 8) + 18)
      (fun g2 res c2 =>
        g2.pc = 0x10e0#64 ∧
        match res with
        | none => g2.getReg .x10 = 0#64 ∧ c2.cycles ≤ fuel * 238 + 120
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
            g2.getReg .x10 = 1#64 ∧
            Env g2 seed msg t3 r0 trial' rej b3 b2 ∧ BufAt g2 msg ∧
            HoutAt g2 ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            g2.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            g2.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            g2.getMem 0x1008#64 = saltLo r0 trial' ∧ g2.getMem 0x1010#64 = saltHi r0 trial' ∧
            c2.cycles ≤ (fuel - fuel') * 238 + 120 ∧ c2.steps ≤ (fuel - fuel') * 99 + 120) :=
    HybRun.of_nat_sim_raw (idx := 58) (npc := NAT_PC_NAT_try_loop) (m := 8 + (fuel * 99 + 2) + 8)
      (by rw [hg1_pc]; decide) (by decide) rfl (by decide)
      fun h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem => by
        -- Run prologue `ntPro` (8 insns at `0x2620`)
        have spro := n_steps 0 8 ntPro (by decide) h_nat hnpc (by
          simp [Result.obligs, ntPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, accessValid, rangeValid, MEMORY_BYTES])
        set h1 := ntPro.res.toState h_nat with hh1
        have h1_pc : h1.pc = nP 8 := by simp only [hh1, Result.toState_pc, ntPro.res, E.eval]; decide
        have h1_r : RegsPreserved [.x8, .x9, .x18, .x19, .x22, .x23] h_nat h1 := SymState.regsPreserved rfl h_nat _
        have h1_m : ∀ a : Word, a ≠ SG_VM_REGS + 288#64 → a ≠ SG_VM_REGS + 296#64 → h1.getMem a = h_nat.getMem a := by
          intro a ha1 ha2
          simp only [hh1, Result.toState_getMem, memEval, ntPro.res, Addr.eval, E.eval, BinOp.eval, hs1]
          rw [if_neg ha2, if_neg ha1]
        have h1_s288 : h1.getMem (SG_VM_REGS + 288#64) = SG_PC_NAT_RET := by
          simp only [hh1, Result.toState_getMem, memEval, ntPro.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, hs1, hx1, SG_VM_REGS]
          rw [if_neg (by decide), if_pos trivial]
        -- Extract loaded guest registers
        have h1_load : ∀ r : Reg, r ∈ [.x8, .x9, .x18, .x19, .x22, .x23] → h1.getReg r = g.getReg r := by
          intro r hr
          have hgr : g1.getReg r = g.getReg r := hg1_r r (by intro h; subst h; simp at hr)
          have hmr : h_nat.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r := by
            rw [hmem, hm0.regsH r, hgr]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hh1, Result.toState_getReg, ntPro.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, memEval, hs1];
             simpa [SG_VM_REGS, Reg.toNat] using hmr)
        have h1_safe : ∀ a : Word, SafeWord a → h1.getMem a = g.getMem a := fun a ha => by
          rw [h1_m a (mem_vm_disjoint ha (by unfold VM_LO VM_HI; decide)) (mem_vm_disjoint ha (by unfold VM_LO VM_HI; decide)),
              hmem, hm0.memH a ha, hg1_m a]
        -- Build `LoopEnv h1 msg t3 r0 trial b3 b2`
        have he1 : LoopEnv h1 msg t3 r0 trial b3 b2 := by
          refine ⟨fun i hi => (h1_safe _ (Or.inr (by
              have : RODATA_LO = 0xfffa70 := rfl
              rw [BitVec.toNat_ofNat]; unfold VM_HI; simp only [Nat.reducePow]; omega))).trans (he.fx.ro i hi),
            he.m3.frame (by decide) fun a ha1 ha2 => h1_safe a (Or.inl (by unfold VM_LO; omega)),
            he.m2.frame (by decide) fun a ha1 ha2 => h1_safe a (Or.inl (by unfold VM_LO; omega)),
            ⟨(h1_r .x3 (by decide)).trans ((hregs .x3 (by decide)).trans ((hg1_r .x3 (by decide)).trans he.rg.x3)),
             (h1_r .x4 (by decide)).trans ((hregs .x4 (by decide)).trans ((hg1_r .x4 (by decide)).trans he.rg.x4)),
             (h1_load .x8 (by decide)).trans he.rg.x8,
             (h1_load .x9 (by decide)).trans he.rg.x9,
             (h1_load .x18 (by decide)).trans he.rg.x18,
             (h1_load .x19 (by decide)).trans he.rg.x19,
             (h1_load .x22 (by decide)).trans he.rg.x22,
             (h1_load .x23 (by decide)).trans he.rg.x23⟩,
            hb.frame fun a ha => h1_safe a (Or.inl (by unfold VM_LO; omega))⟩
        -- Run `nat_scan_body` then epilogue `ntEpi` (8 insns)
        have hbody := nat_scan_body fuel trial h1 hfuel hf h1_pc he1
        refine srun spro (hbody.then_steps_var (M := 8) fun h2 res cb ⟨h2pc, h2x3, h2r, h2m, h2res⟩ _ => ?_) le_rfl
        have sepi := n_steps 79 6 ntEpi (by decide) h2 h2pc (by
          simp [Result.obligs, ntEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES])
        set h_ret := ntEpi.res.toState h2 with hh_ret
        have h2_vm : ∀ a : Word, VM_LO ≤ a.toNat → h2.getMem a = h1.getMem a := fun a ha =>
          h2m a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_LO at ha; omega)
        have hr_pc : h_ret.pc = SG_PC_NAT_RET := by
          simp only [hh_ret, Result.toState_pc, ntEpi.res, E.eval, Addr.eval, BinOp.eval, memEval]
          rw [show (0xe08120#64 : Word) = SG_VM_REGS + 288#64 from rfl,
              h2_vm _ (by unfold VM_LO; decide), h1_s288]; decide
        have hr_s0 : h_ret.getReg .x8 = 0xdfe000#64 := by
          simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval]
        have hr_s1 : h_ret.getReg .x9 = SG_VM_REGS := by
          simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval]
        have hr_s4 : h_ret.getReg .x20 = SG_PC_HANDLERS_BASE := by
          change h2.getReg .x20 = SG_PC_HANDLERS_BASE
          rw [h2r .x20 (by decide), h1_r .x20 (by decide)]; exact hs4
        have hr_m_ne : ∀ a : Word, a ≠ SG_VM_REGS + 144#64 → h_ret.getMem a = h2.getMem a := by
          intro a ha
          simp only [hh_ret, Result.toState_getMem, memEval, ntEpi.res, Addr.eval, E.eval, BinOp.eval]
          exact if_neg ha
        have hr_m_144 : h_ret.getMem (SG_VM_REGS + 144#64) = h2.getReg .x18 := by
          simp only [hh_ret, Result.toState_getMem, memEval, ntEpi.res, Addr.eval, E.eval, BinOp.eval, RegFile.get]
          exact if_pos rfl
        have hr_r_clob : ∀ r ∈ natExitClob, h_ret.getReg r = h2.getReg r := by
          have hrp : RegsPreserved [.x1, .x8, .x9, .x18] h2 h_ret := SymState.regsPreserved rfl h2 _
          intro r hr
          exact hrp r (by revert r hr; decide)
        -- Construct post-call guest state `g' := (natPostGuest g1 h_ret).setReg .x18 (h2.getReg .x18)`
        let g' : MachineState := (natPostGuest g1 h_ret).setReg .x18 (h2.getReg .x18)
        have hg'_pc : g'.pc = (g'.getReg .x1) &&& ~~~1#64 := by
          change (natPostGuest g1 h_ret).pc = ((natPostGuest g1 h_ret).setReg .x18 _).getReg .x1 &&& ~~~1#64
          rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          exact rfl
        have hg'_pc_val : g'.pc = 0x10e0#64 := by
          rw [hg'_pc, show g'.getReg .x1 = g1.getReg .x1 from by
            rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact natPostGuest_getReg_keep (by decide), hg1_x1]
          decide
        have huops : ∀ (i : Nat) (u : Word), i < 2567 → sgUopsOpt[i]? = some (some u) →
            h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u := by
          intro i u hi hu_eq
          have hlo : VM_LO ≤ (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat := by
            simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
          have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < SG_VM_REGS.toNat := by
            simp only [SG_VM_UOPS, SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
          have hne144 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 144#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
          have hne288 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 288#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
          have hne296 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 296#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
          rw [hr_m_ne _ hne144, h2_vm _ hlo, h1_m _ hne288 hne296, hmem, hm0.uopsH i u hi hu_eq]
        have hregs_pres : ∀ r : Reg, r ∉ natExitClob →
            h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g'.getReg r := by
          intro r hr
          by_cases h18 : r = .x18
          · subst h18
            rw [show SG_VM_REGS + BitVec.ofNat 64 (8 * Reg.x18.toNat) = SG_VM_REGS + 144#64 from rfl, hr_m_144]
            simp [g', MachineState.setReg, MachineState.getReg]
          · have hlt32 : r.toNat < 32 := by cases r <;> decide
            have hne18 : r.toNat ≠ 18 := fun h => h18 (by (cases r <;> simp [Reg.toNat] at h); rfl)
            have hlo : VM_LO ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat)).toNat := by
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
            have hne144 : SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ SG_VM_REGS + 144#64 := fun h => by
              have := congrArg BitVec.toNat h
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
            have hne288 : SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ SG_VM_REGS + 288#64 := fun h => by
              have := congrArg BitVec.toNat h
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
            have hne296 : SG_VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ SG_VM_REGS + 296#64 := fun h => by
              have := congrArg BitVec.toNat h
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
            rw [hr_m_ne _ hne144, h2_vm _ hlo, h1_m _ hne288 hne296, hmem, hm0.regsH r]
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
        have hg'_r_out : ∀ r : Reg, r ∉ bClob → r ≠ .x18 → g'.getReg r = g.getReg r := by
          intro r hr h18
          have hne1 : r ≠ .x1 := fun h => hr (h ▸ x1_mem_bClob)
          simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18)]
          by_cases hc : r ∈ natExitClob
          · rw [natPostGuest_getReg_clob hc, hr_r_clob r hc,
                h2r r (by intro hm; simp at hm; rcases hm with hm | rfl; exact hr hm; exact h18 rfl),
                h1_r r (natExitClob_not_pro r hc),
                hregs r (natExitClob_sub_entry r hc), hg1_r r hne1]
          · rw [natPostGuest_getReg_keep hc, hg1_r r hne1]
        have hcb0_ret : h_ret.getMem SG_CB_REGS = 0#64 := by
          rw [hr_m_ne _ (by decide), h2_vm _ (by unfold VM_LO; decide), h1_m _ (by decide) (by decide), hmem, hm0.cbZeroH]
        refine ⟨6, 6, h_ret, by omega, sepi, g', hr_pc, hr_s0, hr_s1, hr_s4,
          huops, hregs_pres, hregs_clob, hg'_pc, hmem_safe, hcb0_ret, fun ke hke => ⟨hg'_pc_val, ?_⟩⟩
        cases res with
        | none =>
          obtain ⟨h2_10, _, hcb⟩ := h2res
          exact ⟨(hregs_clob .x10 (by decide)).symm.trans ((hr_r_clob .x10 (by decide)).trans h2_10),
                 by simp only [ExecCost.add, ntPro.res] at hcb ⊢; omega⟩
        | some quad =>
          rcases quad with ⟨trial', fuel', ans, gd⟩
          obtain ⟨h1', h2', h2_10, h2_18, h2_12, h2_13, h2_out, h2_cr, h2_w1, h2_w2, hcb, hcsb⟩ := h2res
          have hg'_env : Env g' seed msg t3 r0 trial' rej b3 b2 := by
            have hprot : ∀ a : Word, Prot a.toNat → g'.getMem a = g.getMem a := fun a ha =>
              hg'_m_out a (by
                have hR : RODATA_LO = 0xfffa70 := rfl; have hM : RO_R0 = 0xffe4f0 := rfl
                unfold Prot at ha
                simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
            exact ⟨he.fx.frame hprot,
              he.m3.frame (by decide) fun a ha1 ha2 => hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
              he.m2.frame (by decide) fun a ha1 ha2 => hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
              ⟨(hg'_r_out .x2 (by decide) (by decide)).trans he.rg.x2,
               (hg'_r_out .x3 (by decide) (by decide)).trans he.rg.x3,
               (hg'_r_out .x4 (by decide) (by decide)).trans he.rg.x4,
               (hg'_r_out .x8 (by decide) (by decide)).trans he.rg.x8,
               (hg'_r_out .x9 (by decide) (by decide)).trans he.rg.x9,
               by have : g'.getReg .x18 = h2.getReg .x18 := (by simp [g', MachineState.setReg, MachineState.getReg]); exact this.trans h2_18,
               (hg'_r_out .x19 (by decide) (by decide)).trans he.rg.x19,
               (hg'_r_out .x20 (by decide) (by decide)).trans he.rg.x20,
               (hg'_r_out .x21 (by decide) (by decide)).trans he.rg.x21,
               (hg'_r_out .x22 (by decide) (by decide)).trans he.rg.x22,
               (hg'_r_out .x23 (by decide) (by decide)).trans he.rg.x23⟩⟩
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
          refine ⟨h1', h2', (hregs_clob .x10 (by decide)).symm.trans ((hr_r_clob .x10 (by decide)).trans h2_10),
            hg'_env, hg'_buf, hg'_out, h2_cr,
            (hregs_clob .x12 (by decide)).symm.trans ((hr_r_clob .x12 (by decide)).trans h2_12),
            (hregs_clob .x13 (by decide)).symm.trans ((hr_r_clob .x13 (by decide)).trans h2_13),
            hg'_w1, hg'_w2, by simp only [ExecCost.add, ntPro.res] at hcb ⊢; omega, by simp only [ExecCost.add, ntPro.res] at hcsb ⊢; omega⟩
  -- Step 3: stub 58 (`0x10e8`: `beq x10, x0, +292` -> `0x120c = mP 157` if `x10 = 0`, else `0x10ec`)
  --         and on hit stub 59 (`0x10ec`: `jal x0, +96` -> `0x114c = mP 100`)
  rw [show scanLoopS t3 msg r0 b3 b2 fuel trial = (scanLoopS t3 msg r0 b3 b2 fuel trial >>= fun r => pure r) from by simp]
  refine (hnat.bind (m₂ := 60)
    (P₂ := fun _ _ c2 u res c3 =>
      match res with
      | none => u.pc = mP 157 ∧ (c1.add (c2.add c3)).cycles ≤ fuel * 238 + 180
      | some (trial', fuel', ans, gd) =>
          trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
          u.pc = mP 100 ∧
          Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
          HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
          (c1.add (c2.add c3)).cycles ≤ (fuel - fuel') * 238 + 210 ∧ (c1.add (c2.add c3)).steps ≤ (fuel - fuel') * 99 + 210)
    fun g2 res c2 ⟨hg2_pc, hres⟩ _ => ?_).conseq (by omega)
    (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
  cases res with
  | none =>
    obtain ⟨h10, hc2⟩ := hres
    rw [show (pure none : OracleComp HashSpec (Option (Nat × Nat × BitVec 256 × GoodDigest))) = (pure () >>= fun _ => pure none) from by simp]
    refine ((HybRun.of_stub_56 hg2_pc).bind (m₂ := 0)
      (P₂ := fun _ _ c3 u r c4 => r = none ∧ u.pc = mP 157 ∧ (c1.add (c2.add (c3.add c4))).cycles ≤ fuel * 238 + 180)
      fun g3 _ c3 ⟨hg3, _, hc3, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, ⟨hr_eq, hu⟩, _, hc_eq⟩ _ => by subst hr_eq hc_eq; exact hu)
    rw [if_pos h10] at hg3
    exact (HybRun.ret none).conseq le_rfl fun _ _ c4 ⟨rfl, rfl, hc4⟩ _ => ⟨rfl, by rw [hg3]; simp [MachineState.setPC]; decide, by rw [hc4]; simp only [ExecCost.add]; omega⟩
  | some quad =>
    rcases quad with ⟨trial', fuel', ans, gd⟩
    obtain ⟨h1', h2', h10, henv, hbuf, hout, hcr, h12, h13, hw1, hw2, hc2, hcs2⟩ := hres
    have h10_ne : g2.getReg .x10 ≠ 0#64 := by rw [h10]; decide
    rw [show (pure (some (trial', fuel', ans, gd)) : OracleComp HashSpec _) = (pure () >>= fun _ => pure (some (trial', fuel', ans, gd))) from by simp]
    refine ((HybRun.of_stub_56 hg2_pc).bind (m₂ := 30)
      (P₂ := fun _ _ c3 u r c4 =>
        r = some (trial', fuel', ans, gd) ∧
        trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
        u.pc = mP 100 ∧
        Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
        HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
        (c1.add (c2.add (c3.add c4))).cycles ≤ (fuel - fuel') * 238 + 210 ∧ (c1.add (c2.add (c3.add c4))).steps ≤ (fuel - fuel') * 99 + 210)
      fun g3 _ c3 ⟨hg3, hcs3, hc3, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, ⟨hr_eq, hu⟩, _, hc_eq⟩ _ => by subst hr_eq hc_eq; exact hu)
    rw [if_neg h10_ne] at hg3
    have hg3_pc : g3.pc = 0x10e4#64 := by rw [hg3]; rfl
    rw [show (pure (some (trial', fuel', ans, gd)) : OracleComp HashSpec _) = (pure () >>= fun _ => pure (some (trial', fuel', ans, gd))) from by simp]
    refine ((HybRun.of_stub_57 hg3_pc).bind (m₂ := 0)
      (P₂ := fun _ _ c4 u r c5 =>
        r = some (trial', fuel', ans, gd) ∧
        trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
        u.pc = mP 100 ∧
        Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
        HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
        (c1.add (c2.add (c3.add (c4.add c5)))).cycles ≤ (fuel - fuel') * 238 + 210 ∧ (c1.add (c2.add (c3.add (c4.add c5)))).steps ≤ (fuel - fuel') * 99 + 210)
      fun u _ c4 ⟨hu, hcs4, hc4, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
    have hu_eq : u = g2.setPC 0x1144#64 := by rw [hu, hg3]; simp [MachineState.setPC]
    refine (HybRun.ret (some (trial', fuel', ans, gd))).conseq le_rfl fun _ _ c5 ⟨rfl, rfl, hc5⟩ _ => ⟨rfl, h1', h2', by rw [hu_eq]; simp [MachineState.setPC]; decide, ?_, ?_, ?_, hcr, ?_, ?_, ?_, ?_, by rw [hc5]; simp only [ExecCost.add]; omega, by rw [hc5]; simp only [ExecCost.add]; omega⟩
    · exact henv.frame (fun r _ => by rw [hu_eq]; rfl) (fun a _ => by rw [hu_eq]; rfl)
    · exact hbuf.frame (fun a _ => by rw [hu_eq]; rfl)
    · exact fun i hi => by rw [hu_eq]; exact hout i hi
    · rw [hu_eq]; exact h12
    · rw [hu_eq]; exact h13
    · rw [hu_eq]; exact hw1
    · rw [hu_eq]; exact hw2

end ShrincsGolfCandidate.S2769.Machine.SgTryNat
