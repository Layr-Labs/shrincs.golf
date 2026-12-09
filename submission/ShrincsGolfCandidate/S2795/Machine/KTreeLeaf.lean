import ShrincsGolfCandidate.S2795.Machine.TreeLeaf

/-! # Lane K: keygen's own `ht_leaf` (layer 3, tree 0, no saved chain values, no stack frame) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Registers keygen's `ht_leaf` may change: the caller-saved ones and `s0..s4`. -/
def kgLeafClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20]

namespace KLeafP

open ShrincsGolfCandidate.S2795.Machine.TreeT ShrincsGolfCandidate.S2795.Machine.RepSpecs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

/-- Address of instruction `k` of keygen's `ht_leaf`. -/
abbrev PL (k : Nat) : Word := 0x1438#64 + BitVec.ofNat 64 (4 * k)
shrincs_block kP := symRun {} ((CODE_KG_ht_leaf.drop 0).take 7) (PL 0) 40
shrincs_block kZ := symRun {} ((CODE_KG_ht_leaf.drop 10).take 1) (PL 10) 40
shrincs_block kA := symRun {} ((CODE_KG_ht_leaf.drop 11).take 7) (PL 11) 40
shrincs_block kB := symRun {} ((CODE_KG_ht_leaf.drop 19).take 9) (PL 19) 40
shrincs_block kH := symRun {} ((CODE_KG_ht_leaf.drop 29).take 9) (PL 29) 40
shrincs_block kQ := symRun {} ((CODE_KG_ht_leaf.drop 38).take 12) (PL 38) 40
shrincs_block kR := symRun {} ((CODE_KG_ht_leaf.drop 51).take 2) (PL 51) 40

theorem blk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((CODE_KG_ht_leaf.drop k).take len) (PL k) fuel = some r) (h : k + len ≤ 53)
    (s : MachineState) (hpc : s.pc = PL k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_ht_leaf k len h) s hpc ho

theorem c18 : CallAt keygenImage (PL 18) (KG_PC_mulmod + FIELD_poly_at) :=
  ⟨0xf65ff0ef#32, _, CodeAt.sub codeAt_KG_ht_leaf 18 1 (by decide), rfl, by decide⟩

theorem c28 : CallAt keygenImage (PL 28) KG_PC_run_chain :=
  ⟨0xc2dff0ef#32, _, CodeAt.sub codeAt_KG_ht_leaf 28 1 (by decide), rfl, by decide⟩

/-- Entry, clearing the chain-end buffer, and `s2 := 0`. -/
theorem kEntry (s : MachineState) (hpc : s.pc = KG_PC_ht_leaf) :
    ∃ t, Steps keygenImage s 152 152 t ∧ t.pc = PL 11 ∧ RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20] s t ∧
      MemEqOutside [(0x1600, 0x1780)] s t ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x18 = 0#64 ∧
      t.getReg .x19 = s.getReg .x1 ∧ t.getReg .x20 = 0x1600#64 ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have a1 := blk kP (by decide) s (by rw [hpc]; rfl) (by simp [Result.obligs, kP.res, Oblig.all])
  have r1 : RegsPreserved [.x5, .x6, .x8, .x9, .x19, .x20] s (kP.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (kP.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have w : (kP.res.toState s).getReg .x8 = s.getReg .x12 ∧ (kP.res.toState s).getReg .x9 = 0#64 ∧
      (kP.res.toState s).getReg .x19 = s.getReg .x1 ∧ (kP.res.toState s).getReg .x20 = 0x1600#64 ∧
      (kP.res.toState s).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (kP.res.toState s).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pc1 : (kP.res.toState s).pc = PL 7 := rfl
  generalize kP.res.toState s = t1 at a1 r1 m1 w pc1
  obtain ⟨w8, w9, w19, w20, w5, w6⟩ := w
  have hz : CodeAt keygenImage (PL 7) CODE_zeroLoop := CodeAt.sub codeAt_KG_ht_leaf 7 3 (by decide)
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have a3 := blk kZ (by decide) t2 (by rw [pc2]; rfl) (by simp [Result.obligs, kZ.res, Oblig.all])
  have r3 : RegsPreserved [.x18] t2 (kZ.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, (kZ.res.toState t2).getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have k : ∀ r, r ≠ Reg.x18 → r ≠ Reg.x5 → (kZ.res.toState t2).getReg r = t1.getReg r := fun r h1 h2 =>
    (r3 r (by simpa using h1)).trans (r2 r (by simpa using h2))
  refine ⟨_, Steps.of_eq ((a1.trans st2).trans a3) rfl rfl, rfl,
    (r1.trans r2 (c := [.x5, .x6, .x8, .x9, .x18, .x19, .x20]) (by decide) (by decide)).trans r3 (by decide) (by decide),
    fun a ha => ?_, (k _ (by decide) (by decide)).trans w8, (k _ (by decide) (by decide)).trans w9, rfl,
    (k _ (by decide) (by decide)).trans w19, (k _ (by decide) (by decide)).trans w20, fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a ha, m1]

theorem kA_spec (t : MachineState) (hpc : t.pc = PL 11) (lf c : Nat) (h8 : t.getReg .x8 = BitVec.ofNat 64 lf)
    (h18 : t.getReg .x18 = BitVec.ofNat 64 c) (hc : c < 22) :
    ∃ u, Steps keygenImage t 7 10 u ∧ u.pc = PL 18 ∧ RegsPreserved [.x5, .x10, .x11] t u ∧ (∀ a, u.getMem a = t.getMem a) ∧
      u.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 4) + c + 1) ∧ u.getReg .x11 = ADDR_COEF_A := by
  refine ⟨_, blk kA (by decide) t hpc (by simp [Result.obligs, kA.res, Oblig.all]), rfl, SymState.regsPreserved rfl t _,
    SymState.memEq_of_nil rfl t _, ?_, rfl⟩
  simp only [Result.toState_getReg, kA.res, RegFile.get, E.eval, BinOp.eval, h8, h18]
  have e : (BitVec.ofNat 64 lf &&& 3#64 : Word) = BitVec.ofNat 64 (lf % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change lf % 2 ^ 64 &&& (2 ^ 2 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

theorem kB_spec (t : MachineState) (hpc : t.pc = PL 19) (lf c : Nat) (h8 : t.getReg .x8 = BitVec.ofNat 64 lf)
    (h18 : t.getReg .x18 = BitVec.ofNat 64 c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ u, Steps keygenImage t 9 9 u ∧ u.pc = PL 28 ∧ RegsPreserved [.x5, .x13, .x14, .x15, .x16, .x17] t u ∧
      (∀ a, u.getMem a = t.getMem a) ∧ u.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 ∧ u.getReg .x14 = BitVec.ofNat 64 0 ∧
      u.getReg .x15 = BitVec.ofNat 64 0 ∧ u.getReg .x16 = BitVec.ofNat 64 42 ∧ u.getReg .x17 = 0#64 := by
  refine ⟨_, blk kB (by decide) t hpc (by simp [Result.obligs, kB.res, Oblig.all]), rfl, SymState.regsPreserved rfl t _,
    SymState.memEq_of_nil rfl t _, ?_, rfl, rfl, rfl, rfl⟩
  simp only [Result.toState_getReg, kB.res, RegFile.get, E.eval, BinOp.eval, h8, h18]
  rw [show (12288#64 : Word) = BitVec.ofNat 64 3 <<< 12 by decide]
  exact packHdr0_fHt 3 lf c (by decide) hlf (by omega)

theorem kH_spec (t : MachineState) (hpc : t.pc = PL 29) (c : Nat) (h18 : t.getReg .x18 = BitVec.ofNat 64 c)
    (h20 : t.getReg .x20 = 0x1600#64) (hc : c < 22) :
    ∃ u, Steps keygenImage t 9 9 u ∧ u.pc = (if c + 1 < 22 then PL 11 else PL 38) ∧ RegsPreserved [.x5, .x6, .x9, .x18] t u ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] t u ∧ u.getReg .x18 = BitVec.ofNat 64 (c + 1) ∧
      u.getReg .x9 = t.getReg .x9 ||| (t.getReg .x12 <<< c) ∧
      u.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = t.getReg .x10 ∧ u.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = t.getReg .x11 := by
  have e1 : (0x1600#64 + BitVec.ofNat 64 c <<< 4 + 16#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  have e2 : (0x1600#64 + BitVec.ofNat 64 c <<< 4 + 24#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  refine ⟨_, blk kH (by decide) t hpc ?_, ?_, SymState.regsPreserved rfl t _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, kH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h18, h20, hs, e1, e2]
    oblw
  · simp only [Result.toState_pc, kH.res, E.eval, CmpOp.eval, BinOp.eval, h18, e4]
    have : (BitVec.ofNat 64 (c + 1)).ult 22#64 = decide (c + 1 < 22) := by
      rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h0 : c + 1 < 22 <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  · apply SymState.memEqOutside t _
    intro kv hkv a ha
    simp only [kH.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h18, h20, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [Result.toState_getReg, kH.res, RegFile.get, E.eval, BinOp.eval, h18, e4]
  · simp only [Result.toState_getReg, kH.res, RegFile.get, E.eval, BinOp.eval, h18, e3]
  all_goals
    simp only [Result.toState_getMem, kH.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h20, hs, e1, e2]
    memw

theorem kQ_spec (t : MachineState) (hpc : t.pc = PL 38) (lf hm : Nat) (h8 : t.getReg .x8 = BitVec.ofNat 64 lf)
    (h9 : t.getReg .x9 = BitVec.ofNat 64 hm) (h20 : t.getReg .x20 = 0x1600#64) (hlf : lf < 4096) (hhm : hm < 2 ^ 24) :
    ∃ u, Steps keygenImage t 12 12 u ∧ u.pc = PL 50 ∧ RegsPreserved callerClob t u ∧ MemEqOutside [(0x1600, 0x1610)] t u ∧
      u.getReg .x5 = 0#64 ∧ u.getReg .x10 = ADDR_WBUF ∧ u.getReg .x11 = BitVec.ofNat 64 (64 * 6) ∧ u.getReg .x12 = ADDR_HOUT ∧
      u.getMem (BitVec.ofNat 64 0x1600) = packHdr0 0 KIND_WOTS_LEAF 3 lf 0 0 hm ∧ u.getMem (BitVec.ofNat 64 0x1608) = BitVec.ofNat 64 0 := by
  refine ⟨_, blk kQ (by decide) t hpc ?_, rfl, SymState.regsPreserved rfl t _, ?_, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, kQ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h20]
    oblw
  · apply SymState.memEqOutside t _
    intro kv hkv a ha
    simp only [kQ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h20] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [Result.toState_getReg, kQ.res, RegFile.get, E.eval, h20]
  · simp only [Result.toState_getReg, kQ.res, RegFile.get, E.eval, BinOp.eval, h20]; rfl
  · rw [← packHdr0_wotsLeaf' 3 lf hm (by decide) hlf hhm,
      show ((BitVec.ofNat 64 3 <<< 12) ||| 256#64 : Word) = 12544#64 by decide, ← h8, ← h9]
    simp only [Result.toState_getMem, kQ.res, memEval, Addr.eval, E.eval, BinOp.eval, h20]
    memw
  · simp only [Result.toState_getMem, kQ.res, memEval, Addr.eval, E.eval, BinOp.eval, h20]
    memw

theorem kR_spec (t : MachineState) (hpc : t.pc = PL 51) :
    ∃ u, Steps keygenImage t 2 2 u ∧ u.pc = 0x1020#64 + CORE_rep_nodem ∧ u.getReg .x1 = t.getReg .x19 ∧
      RegsPreserved [.x1] t u ∧ ∀ a, u.getMem a = t.getMem a :=
  ⟨_, blk kR (by decide) t hpc (by simp [Result.obligs, kR.res, Oblig.all]), rfl, rfl, SymState.regsPreserved rfl t _,
    SymState.memEq_of_nil rfl t _⟩

/-- The loop state before chain `i`, with chain results `xs`. -/
structure KInv (lf : Nat) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if i < 22 then PL 11 else PL 38
  r2 : t.getReg .x2 = BitVec.ofNat 64 KG_SP
  r8 : t.getReg .x8 = BitVec.ofNat 64 lf
  r9 : t.getReg .x9 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  r18 : t.getReg .x18 = BitVec.ofNat 64 i
  r19 : t.getReg .x19 = s.getReg .x1
  r20 : t.getReg .x20 = 0x1600#64
  len : xs.length = i
  keep : RegsPreserved kgLeafClob s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0xffffe0, 0x1000000)] s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧
    t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64

/-- One chain of the loop. -/
theorem kStep (cs : List Nat) {lf : Nat} (hlf : lf < 4096) (s : MachineState) (hcs : CoefAt s ADDR_COEF_A cs)
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < 22) (I : KInv lf s i xs t) :
    SimRun keygenImage t (oneChainM 3 0 lf cs [] i) 1500
      (fun u a c => KInv lf s (i + 1) (xs ++ [a]) u ∧ Cost c 1800 42) := by
  obtain ⟨t1, a1, p1, r1, m1, v1, w1⟩ := kA_spec t (by rw [I.pc, if_pos hi]) lf i I.r8 I.r18 hi
  obtain ⟨t2, a2, p2, ra2, r2, m2⟩ := call_step c18 t1 p1
  have R2 : RegsPreserved callerClob t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : t2.getReg .x2 = BitVec.ofNat 64 KG_SP := (R2 _ (by decide)).trans I.r2
  have hstk2 : stk t2 32 = (0xffffe0, 0x1000000) := by rw [stk, sp2]; rfl
  obtain ⟨t3, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec fieldAt_KG t2 p2 (L_MAX * (lf % 4) + i + 1) ADDR_COEF_A cs
    (by simp only [L_MAX]; omega) (Or.inl rfl)
    (coef_keep (fun a ha => (M2 a).trans (I.mem a ha)) hcs (Or.inl rfl) (by decide))
    (by unfold StackOK; rw [sp2]; decide) ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  rw [hstk2] at m3
  have R3 : RegsPreserved callerClob t t3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : ∀ a : Word, (a.toNat < 0xffffe0 ∨ 0x1000000 ≤ a.toNat) → t3.getMem a = t.getMem a := fun a ha =>
    (m3 a (by simp only [List.forall_mem_singleton]; exact ha)).trans (M2 a)
  have pc3 : t3.pc = PL 19 := by rw [p3, ra2]; rfl
  obtain ⟨t4, a4, p4, r4, m4, x13, x14, x15, x16, x17⟩ :=
    kB_spec t3 pc3 lf i ((R3 _ (by decide)).trans I.r8) ((R3 _ (by decide)).trans I.r18) hlf hi
  obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step c28 t4 p4
  have k5 : ∀ r, r ∉ [Reg.x5, .x13, .x14, .x15, .x16, .x17] → r ≠ Reg.x1 → t5.getReg r = t4.getReg r := fun r _ h =>
    r5 r (by simpa using h)
  have k4 : ∀ r, r ∉ [Reg.x5, .x13, .x14, .x15, .x16, .x17] → t4.getReg r = t3.getReg r := fun r h => r4 r h
  have run := runChain_spec codeAt_KG_run_chain t5 p5 KIND_F_HT 3 lf i 0 0 42 false (startOf cs lf i) (by decide)
    ((k5 _ (by decide) (by decide)).trans ((k4 _ (by decide)).trans v3.1))
    ((k5 _ (by decide) (by decide)).trans ((k4 _ (by decide)).trans v3.2.1))
    ((k5 _ (by decide) (by decide)).trans ((k4 _ (by decide)).trans v3.2.2))
    ((r5 _ (by decide)).trans x13) ((r5 _ (by decide)).trans x14) ((r5 _ (by decide)).trans x15)
    ((r5 _ (by decide)).trans x16) ((r5 _ (by decide)).trans x17)
  rw [chainIdeal_eq_htChainM] at run
  have ef : Prod.fst <$> oneChainM 3 0 lf cs [] i = htChainM 3 0 lf i 0 42 (startOf cs lf i) :=
    oneChainM_fst 3 0 lf cs [] i (by simp)
  rw [← ef] at run
  have run' := SimRun.steps_then ((((a1.trans a2).trans a3).trans a4).trans a5) (simRun_ghost 0 run)
  refine (SimRun.then_steps_var (M := 9) run' ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u a c ⟨c', ⟨q1, q10, q11, q12, qr, qm, qs, qc, qb, _⟩, _, rfl⟩ _
  have RU : RegsPreserved callerClob t u :=
    ((R3.trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)).trans qr (fun _ h => h) (by decide)
  obtain ⟨v, st, pv, rv, mv, v18, v9, g0, g1⟩ :=
    kH_spec u (by rw [q1, ra5]; rfl) i ((RU _ (by decide)).trans I.r18) ((RU _ (by decide)).trans I.r20) hi
  have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) →
      (a.toNat < 0xffffe0 ∨ 0x1000000 ≤ a.toNat) → v.getMem a = t.getMem a := by
    intro a h1 h2 h3
    rw [mv a (by simp only [List.forall_mem_singleton]; exact h2), qm a (by simp only [hashBufRange, List.forall_mem_singleton]; exact h1),
      m5, m4, M3 a h3]
  have hlen := I.len
  refine ⟨9, 9, v, le_rfl, st, ⟨pv, (rv _ (by decide)).trans ((RU _ (by decide)).trans I.r2),
    (rv _ (by decide)).trans ((RU _ (by decide)).trans I.r8), ?_, v18,
    (rv _ (by decide)).trans ((RU _ (by decide)).trans I.r19), (rv _ (by decide)).trans ((RU _ (by decide)).trans I.r20),
    by simp [hlen], (I.keep.trans RU (fun _ h => h) (by decide)).trans rv (fun _ h => h) (by decide),
    fun a ha => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_⟩, ?_⟩
  · rw [v9, RU .x9 (by decide), I.r9, q12, List.map_append, List.map_singleton,
      ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hlen]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M a (by omega) (by omega) (by omega), I.mem a ha]
  · rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with hj'
    · have e := I.ends j hj'
      rw [M _ (by natw; omega) (by natw; omega) (by natw; omega), M _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact e
    · obtain rfl : j = i := by omega
      exact ⟨g0.trans q10, g1.trans q11⟩
  · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega)]
    exact I.zero n (by omega) h2 h3
  · unfold Cost ExecCost.add
    simp only [qb, ORACLE_QUERY_RISCV_CYCLES] at qc ⊢
    constructor <;> omega

/-- The leaf hash and its repeat, ending in `rep_nodem`'s return. -/
theorem kTail (s : MachineState) (lf : Nat) (hlf : lf < 4096) (xs : List (Node × Node)) (t : MachineState)
    (I : KInv lf s 22 xs t) :
    SimRun keygenImage t (repHashM (htLeafExtra 3) (wireWotsLeaf 3 0 lf (xs.map Prod.fst)) (wireWotsLeafRep 3 0 lf)) 60
      (fun u ans c => u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved kgLeafClob s u ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0xffffe0, 0x1000000)] s u ∧
        NodeRegs u .x10 .x11 .x12 (merkleNodeOf (htLeafExtra 3) ans) ∧ Cost c 100 7) := by
  have hlen := I.len
  have hhm : hiMaskOf (xs.map Prod.fst) < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by rw [List.length_map]; omega))
  obtain ⟨t1, a1, p1, r1, m1, x5, x10, x11, x12, g0, g8⟩ :=
    kQ_spec t (by rw [I.pc, if_neg (by decide)]) lf _ I.r8 I.r9 I.r20 hlf hhm
  have hf : fetch keygenImage t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_KG_ht_leaf 50 0x00000073#32 rfl t1 p1, decode_ecall]
  have hv : hashArgumentsValid t1 = true :=
    hashArgumentsValid_of t1 ADDR_WBUF ADDR_HOUT 6 x10 x11 x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t1 = wireWotsLeaf 3 0 lf (xs.map Prod.fst) := by
    unfold wireWotsLeaf wireCircuit
    apply hashInput_eq_mkQuery t1 ADDR_WBUF 6 (by decide) _ x10 x11 (by decide) (by decide)
    intro j hj
    rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) from (BitVec.ofNat_add _ _).symm]
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1; exact g8
    simp only [hj0, hj1, if_false]
    rw [m1 _ (by simp only [List.forall_mem_singleton]; natw; omega)]
    unfold nodesPayloadWord
    by_cases hlt : (j - 2) / 2 < 22
    · have hge : (xs.map Prod.fst)[(j - 2) / 2]? = some (xs.getD ((j - 2) / 2) 0).1 := by
        rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hge]
      dsimp only
      have e := I.ends _ hlt
      split_ifs with hp
      · rw [show 0x1600 + 8 * j = 0x1610 + 16 * ((j - 2) / 2) by omega]; exact e.1
      · rw [show 0x1600 + 8 * j = 0x1618 + 16 * ((j - 2) / 2) by omega]; exact e.2
    · rw [List.getElem?_eq_none (by rw [List.length_map]; omega)]
      exact I.zero _ (by omega) (by omega) (by omega)
  rw [repHashM_wotsLeaf_second]
  refine steps_run (m := 1 + (2 + 13 + 20 * htLeafExtra 3)) a1 ?_ (by decide)
  refine VfCommonHelpers.SimRun.bind_flat (SimRun.of_hash hf x5 hv hq) ?_
  rintro u x c1 ⟨rfl, rfl⟩ _
  have hwo := writeHash_getMem_words t1 x
  rw [x12] at hwo
  have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 x) := fun a ha => by
    simp only [List.forall_mem_singleton] at ha
    apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
  obtain ⟨t4, a4, p4, x1', r4, m4⟩ := kR_spec (writeHash t1 x) (by rw [writeHash_pc, p1]; rfl)
  have hb0 : (writeHash t1 x).getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf (xs.map Prod.fst)) :=
    (m2 ADDR_WBUF (by simp only [List.forall_mem_singleton]; decide)).trans g0
  have hb8 : (writeHash t1 x).getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 0 :=
    (m2 (ADDR_WBUF + 8#64) (by simp only [List.forall_mem_singleton]; decide)).trans
      (by rw [show ADDR_WBUF + 8#64 = BitVec.ofNat 64 0x1608 from rfl]; exact g8)
  have tail := bufTail_spec (repAt_of_core coreAt_KG) coreAt_KG.hout_nodem (htLeafExtra 3) (Or.inr rfl) (writeHash t1 x) t4 2 a4
    (by rw [if_pos (show htLeafExtra 3 = 1 from rfl)]; exact p4) ADDR_WBUF (Or.inr rfl) (r4.mono (by decide)) m4
    KIND_WOTS_LEAF 3 0 lf 0 (hiMaskOf (xs.map Prod.fst)) (by decide) x
    (by rw [writeHash_getReg]; exact x10) (by rw [writeHash_getReg]; exact x12) hb0 hb8 hwo.1 hwo.2.1 hwo.2.2.1 hwo.2.2.2
  refine tail.conseq le_rfl ?_
  rintro v ans c2 ⟨pv, v0, v1, v2, _, rv, mv, rfl⟩ _
  have RV : RegsPreserved kgLeafClob t v :=
    (r1.trans (writeHash_regsPreserved [] t1 x) (c := kgLeafClob) (by decide) (by decide)).trans rv (fun _ h => h) (by decide)
  have MV : MemEqOutside [(0x1040, 0x1060), (0x1600, 0x1640)] t v := fun a ha => by
    have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [mv a (by simp only [repRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
          show ADDR_WBUF.toNat = 0x1600 from rfl]; omega),
      m2 a (by simp only [List.forall_mem_singleton]; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
  refine ⟨?_, I.keep.trans RV (fun _ h => h) (fun _ h => h), fun a ha => ?_, ⟨v0, v1, v2⟩, ?_⟩
  · rw [pv, x1', writeHash_getReg, r1 .x19 (by decide), I.r19]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [MV a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
  · unfold Cost ExecCost.add
    simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS, ORACLE_QUERY_RISCV_CYCLES, show htLeafExtra 3 = 1 from rfl]
    omega

end KLeafP

open ShrincsGolfCandidate.S2795.Machine.TreeT KLeafP in
/-- Keygen's `ht_leaf` on leaf `lf` of the layer-3 tree: the 22 chains, the leaf hash and its repeat; returns the doubled leaf node. -/
theorem kgLeaf_spec (s : MachineState) (hpc : s.pc = KG_PC_ht_leaf) (lf : Nat) (cs : List Nat) (hlf : lf < htN 3)
    (hcs : CoefAt s ADDR_COEF_A cs) (hsp : s.getReg .x2 = BitVec.ofNat 64 KG_SP) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    SimRun keygenImage s (htLeafM 3 0 lf cs []) 46000 (fun t r c =>
      Ret s t kgLeafClob [(0x1000, 0x1060), (0x1600, 0x1780), stk s 32] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ r.1.toNat < CARRY_RADIX ∧ Cost c 44000 (htL 3 * (htW 3 - 1) + 7)) := by
  have hlf' : lf < 4096 := by have := htN_bd (l := 3) (by decide); omega
  have hstk : stk s 32 = (0xffffe0, 0x1000000) := by rw [stk, hsp]; rfl
  obtain ⟨t, a1, p1, r1, m1, x8, x9, x18, x19, x20, z1⟩ := kEntry s hpc
  have I0 : KInv lf s 0 [] t := ⟨by rw [p1]; rfl, (r1 _ (by decide)).trans hsp, x8.trans ha2, by rw [x9]; rfl, x18, x19, x20, rfl,
    r1.mono (by decide),
    m1.mono fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; exact ha.2.1,
    fun j hj => absurd hj (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3⟩
  have loop := seqM_run (I := fun i xs t => KInv lf s i xs t) (fun i xs t hi I => kStep cs hlf' s hcs i xs t hi I) 22 0 [] t rfl I0
  have e : htLeafM 3 0 lf cs [] = seqM (oneChainM 3 0 lf cs []) 22 0 >>= fun xs =>
      repHashM (htLeafExtra 3) (wireWotsLeaf 3 0 lf (xs.map Prod.fst)) (wireWotsLeafRep 3 0 lf) >>= fun ans =>
        pure (merkleNodeOf (htLeafExtra 3) ans, xs.map Prod.snd) := rfl
  rw [e]
  refine steps_run (m := 22 * 1500 + 60) a1 ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat loop ?_
  rintro u xs c ⟨I, hc⟩ _
  rw [List.nil_append] at I
  have tail := (kTail s lf hlf' xs u I).map (fun ans => (merkleNodeOf (htLeafExtra 3) ans, xs.map Prod.snd))
  rw [map_eq_bind_pure_comp] at tail
  refine tail.conseq le_rfl ?_
  rintro v r c2 ⟨ans, ⟨q1, q2, q3, q4, q6⟩, rfl⟩ _
  refine ⟨⟨q1, q2, by rw [hstk]; exact q3⟩, q4, merkle_lt _ ans, ?_⟩
  exact cost_mono (cost_add (cost_steps _ _) (cost_add hc q6)) (by omega) (by decide)

end ShrincsGolfCandidate.S2795.Machine.Specs
