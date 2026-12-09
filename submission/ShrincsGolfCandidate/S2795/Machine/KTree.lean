import ShrincsGolfCandidate.S2795.Machine.TreeAll
import ShrincsGolfCandidate.S2795.Machine.KTreeLeaf

/-! # Lane K: keygen's own `ht_tree` (layer 3 only, no stack frame) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

namespace KTreeP

abbrev PT (k : Nat) : Word := 0x150c#64 + BitVec.ofNat 64 (4 * k)

shrincs_block kE := symRun {} ((CODE_KG_ht_tree.drop 0).take 3) (PT 0) 40
shrincs_block kA := symRun {} ((CODE_KG_ht_tree.drop 3).take 2) (PT 3) 40
shrincs_block kB := symRun {} ((CODE_KG_ht_tree.drop 5).take 7) (PT 5) 40
shrincs_block kC := symRun {} ((CODE_KG_ht_tree.drop 12).take 2) (PT 12) 40
shrincs_block kD := symRun {} ((CODE_KG_ht_tree.drop 14).take 5) (PT 14) 40
shrincs_block kS := symRun {} ((CODE_KG_ht_tree.drop 19).take 13) (PT 19) 40
shrincs_block kL := symRun {} ((CODE_KG_ht_tree.drop 32).take 3) (PT 32) 40
shrincs_block kU := symRun {} ((CODE_KG_ht_tree.drop 35).take 1) (PT 35) 40
shrincs_block kV := symRun {} ((CODE_KG_ht_tree.drop 36).take 17) (PT 36) 40
shrincs_block kR := symRun {} ((CODE_KG_ht_tree.drop 53).take 1) (PT 53) 40
shrincs_block kY := symRun {} ((CODE_KG_ht_tree.drop 54).take 8) (PT 54) 40
shrincs_block kZ := symRun {} ((CODE_KG_ht_tree.drop 62).take 5) (PT 62) 40
shrincs_block kX := symRun {} ((CODE_KG_ht_tree.drop 67).take 1) (PT 67) 40

theorem blk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((CODE_KG_ht_tree.drop k).take len) (PT k) fuel = some r) (h : k + len ≤ 68)
    (s : MachineState) (hpc : s.pc = PT k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_ht_tree k len h) s hpc ho

theorem kE_spec (s : MachineState) (hpc : s.pc = PT 0) :
    ∃ t, Steps keygenImage s 3 3 t ∧ t.pc = PT 3 ∧ RegsPreserved [.x22, .x23, .x26] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x22 = BitVec.ofNat 64 0 ∧ t.getReg .x23 = BitVec.ofNat 64 0x50000 ∧ t.getReg .x26 = s.getReg .x1 :=
  ⟨_, blk kE (by decide) s hpc (by simp [Result.obligs, kE.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl, rfl, rfl⟩

theorem kA_spec (s : MachineState) (hpc : s.pc = PT 3) (i : Nat) (h22 : s.getReg .x22 = BitVec.ofNat 64 i) (hi : i < 1000) :
    ∃ t, Steps keygenImage s 2 2 t ∧ t.pc = (if i % 4 = 0 then PT 5 else PT 12) ∧ RegsPreserved [.x5] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  refine ⟨_, blk kA (by decide) s hpc (by simp [Result.obligs, kA.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, kA.res, E.eval, CmpOp.eval, BinOp.eval, h22, TreeT.and3_ofNat]
  by_cases h0 : i % 4 = 0
  · rw [h0]; decide
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr (TreeT.ofNat_ne (by omega) (by decide) h0))] <;> decide

theorem kB_spec (s : MachineState) (hpc : s.pc = PT 5) (i : Nat) (h22 : s.getReg .x22 = BitVec.ofNat 64 i) (hi : i < 1000) :
    ∃ t, Steps keygenImage s 7 7 t ∧ t.pc = KG_PC_mulmod + FIELD_coefs ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x1 = PT 12 ∧ t.getReg .x10 = BitVec.ofNat 64 3 ∧ t.getReg .x11 = BitVec.ofNat 64 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (i / 4) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN 3) ∧ t.getReg .x14 = ADDR_COEF_A := by
  have e : (BitVec.ofNat 64 i >>> ((2#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (i / 4) := TreeT.shr_ofNat i 2 (by omega)
  refine ⟨_, blk kB (by decide) s hpc (by simp [Result.obligs, kB.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp only [Result.toState_getReg, kB.res, RegFile.get, E.eval, BinOp.eval, h22, e]

theorem kC_spec (s : MachineState) (hpc : s.pc = PT 12) :
    ∃ t, Steps keygenImage s 2 2 t ∧ t.pc = KG_PC_ht_leaf ∧ RegsPreserved [.x1, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x1 = PT 14 ∧ t.getReg .x12 = s.getReg .x22 :=
  ⟨_, blk kC (by decide) s hpc (by simp [Result.obligs, kC.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl, rfl⟩

theorem kD_spec (s : MachineState) (hpc : s.pc = PT 14) :
    ∃ t, Steps keygenImage s 5 5 t ∧ t.pc = KG_PC_leaf_pos ∧ RegsPreserved [.x1, .x10, .x11, .x13, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x1 = PT 19 ∧ t.getReg .x10 = s.getReg .x22 ∧
      t.getReg .x11 = BitVec.ofNat 64 (htDeep 3) ∧ t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 :=
  ⟨_, blk kD (by decide) s hpc (by simp [Result.obligs, kD.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl, rfl, rfl, rfl, rfl⟩

theorem kS_spec (s : MachineState) (hpc : s.pc = PT 19) (i : Nat) (hi : i < 423) (h22 : s.getReg .x22 = BitVec.ofNat 64 i)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 0x50000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (leafIdx 3 i)) (h11 : s.getReg .x11 = BitVec.ofNat 64 (shallow 3 i)) :
    ∃ t, Steps keygenImage s 13 13 t ∧ t.pc = (if i + 1 < 423 then PT 3 else PT 32) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(0x50000 + 32 * TreeT.leafSlot 3 i, 0x50000 + 32 * TreeT.leafSlot 3 i + 32)] s t ∧
      t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      t.getMem (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i)) = s.getReg .x13 ∧
      t.getMem (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i) + 8#64) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i) + 16#64) = s.getReg .x12 := by
  obtain ⟨_, hq, _, hh⟩ := TreeT.leafSlot_bd (l := 3) (i := i) (by decide) hi
  have hh' : shallow 3 i ≤ 9 := hh
  have e1 : (1#64 <<< ((9#64 - BitVec.ofNat 64 (shallow 3 i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (9 - shallow 3 i)) := by
    rw [bv_ofNat_sub hh' (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 9 - shallow 3 i < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, TreeT.shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 0x50000 + (BitVec.ofNat 64 (2 ^ (9 - shallow 3 i)) + BitVec.ofNat 64 (leafIdx 3 i)) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, TreeT.shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize TreeT.leafSlot 3 i = q at *
  refine ⟨_, blk kS (by decide) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, kS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h23, h10, h11, e1, e2]
    oblw
  · simp only [Result.toState_pc, kS.res, E.eval, CmpOp.eval, BinOp.eval, h22, e4,
      TreeT.ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show 423 < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < 423 <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> decide
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [kS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h23, h10, h11, e1, e2] <;> rintro rfl <;>
      natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h22).trans e4
  all_goals
    simp only [Result.toState_getMem, kS.res, memEval, Addr.eval, E.eval, BinOp.eval, h23, h10, h11, e1, e2, BitVec.add_zero]
    memw

theorem kL_spec (s : MachineState) (hpc : s.pc = PT 32) :
    ∃ t, Steps keygenImage s 3 3 t ∧ t.pc = PT 35 ∧ RegsPreserved [.x22, .x24, .x25] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x22 = BitVec.ofNat 64 0 ∧ t.getReg .x24 = BitVec.ofNat 64 167 ∧ t.getReg .x25 = BitVec.ofNat 64 256 :=
  ⟨_, blk kL (by decide) s hpc (by simp [Result.obligs, kL.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl, rfl, rfl⟩

theorem kU_spec (s : MachineState) (hpc : s.pc = PT 35) :
    ∃ t, Steps keygenImage s 1 1 t ∧ t.pc = PT 36 ∧ RegsPreserved [.x27] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x27 = BitVec.ofNat 64 0 :=
  ⟨_, blk kU (by decide) s hpc (by simp [Result.obligs, kU.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl⟩

theorem kV_spec (s : MachineState) (hpc : s.pc = PT 36) {k j P : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 k)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 0x50000) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h25 : s.getReg .x25 = BitVec.ofNat 64 P)
    (hk : k < 32) (hj : j < 1024) (hP : P + j < 1024) {a b : Node}
    (ha : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * P + 2 * j))) a)
    (hb : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (2 * P + (2 * j + 1)))) b) :
    ∃ t, Steps keygenImage s 17 17 t ∧ t.pc = KG_PC_hash_merge_m ∧
      RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x1 = PT 53 ∧ t.getReg .x10 = packHdr0 0 KIND_H_HT 3 j k 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 0 ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b := by
  have e2 : (BitVec.ofNat 64 0x50000 + (BitVec.ofNat 64 P + BitVec.ofNat 64 j) <<< ((6#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (0x50000 + 32 * (2 * P + 2 * j)) := by
    rw [← BitVec.ofNat_add, show (6#64 : Word).toNat % 64 = 6 from rfl, TreeT.shl_ofNat, ← BitVec.ofNat_add]; congr 1; omega
  have e3 : BitVec.ofNat 64 (0x50000 + 32 * (2 * P + (2 * j + 1))) = BitVec.ofNat 64 (0x50000 + 32 * (2 * P + 2 * j)) + 32#64 := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; congr 1
  unfold NodeAt at hb
  rw [e3, BitVec.add_assoc, BitVec.add_assoc] at hb
  have e4' := packHdr0_or_fields 0 KIND_H_HT 3 j k 0 (by decide) (by decide) (by decide) (by omega) hk (by decide)
  refine ⟨_, blk kV (by decide) s hpc ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, ?_, rfl,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [Result.obligs, kV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h23, h27, h25, e2]
    oblw
  · rw [← e4']
    simp only [Result.toState_getReg, kV.res, RegFile.get, E.eval, BinOp.eval, h22, h27]
    simp [KIND_H_HT]
  all_goals simp only [Result.toState_getReg, kV.res, RegFile.get, E.eval, BinOp.eval, h23, h25, h27, e2]
  exacts [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

theorem kR_spec (s : MachineState) (hpc : s.pc = PT 53) :
    ∃ t, Steps keygenImage s 1 1 t ∧ t.pc = 0x1020#64 + CORE_rep_nodem ∧ RegsPreserved [.x1, .x5, .x6, .x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x1 = PT 54 :=
  ⟨_, blk kR (by decide) s hpc (by simp [Result.obligs, kR.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl⟩

theorem kY_spec (s : MachineState) (hpc : s.pc = PT 54) {j P n : Nat} (h23 : s.getReg .x23 = BitVec.ofNat 64 0x50000)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h24 : s.getReg .x24 = BitVec.ofNat 64 n) (h25 : s.getReg .x25 = BitVec.ofNat 64 P)
    (hP : P + j < 1024) (hn : n < 1024) :
    ∃ t, Steps keygenImage s 8 8 t ∧ t.pc = (if j + 1 < n then PT 36 else PT 62) ∧ RegsPreserved [.x5, .x27] s t ∧
      MemEqOutside [(0x50000 + 32 * (P + j), 0x50000 + 32 * (P + j) + 32)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      t.getMem (BitVec.ofNat 64 (0x50000 + 32 * (P + j))) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x50000 + 32 * (P + j)) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (0x50000 + 32 * (P + j)) + 16#64) = s.getReg .x12 := by
  have e2 : (BitVec.ofNat 64 0x50000 + (BitVec.ofNat 64 P + BitVec.ofNat 64 j) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (0x50000 + 32 * (P + j)) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, TreeT.shl_ofNat, ← BitVec.ofNat_add]; congr 1; omega
  have e4 : (BitVec.ofNat 64 j + 1#64 : Word) = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, blk kY (by decide) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, kY.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h23, h27, h25, e2]
    oblw
  · simp only [Result.toState_pc, kY.res, E.eval, CmpOp.eval, BinOp.eval, h27, h24, e4,
      TreeT.ult_ofNat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    by_cases h0 : j + 1 < n <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> decide
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [kY.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h23, h27, h25, e2] <;> rintro rfl <;>
      natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h27).trans e4
  all_goals
    simp only [Result.toState_getMem, kY.res, memEval, Addr.eval, E.eval, BinOp.eval, h23, h27, h25, e2, BitVec.add_zero]
    memw

theorem kZ_spec (s : MachineState) (hpc : s.pc = PT 62) {k P : Nat} (h22 : s.getReg .x22 = BitVec.ofNat 64 k)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 P) (hP : P < 1024) :
    ∃ t, Steps keygenImage s 5 5 t ∧ t.pc = (if P / 2 = 1 then PT 67 else PT 35) ∧ RegsPreserved [.x5, .x22, .x24, .x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x24 = BitVec.ofNat 64 (P / 2) ∧
      t.getReg .x25 = BitVec.ofNat 64 (P / 2) := by
  have e : (BitVec.ofNat 64 P >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (P / 2) := TreeT.shr_ofNat P 1 (by omega)
  refine ⟨_, blk kZ (by decide) s hpc (by simp [Result.obligs, kZ.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, kZ.res, E.eval, CmpOp.eval, BinOp.eval, h25, e]
    by_cases h0 : P / 2 = 1
    · rw [h0]; decide
    · rw [if_neg h0, if_pos (bne_iff_ne.mpr (TreeT.ofNat_ne (by omega) (by decide) h0))] <;> decide
  · exact (congrArg (· + 1#64) h22).trans (BitVec.ofNat_add _ _).symm
  all_goals simp only [Result.toState_getReg, kZ.res, RegFile.get, E.eval, BinOp.eval, h25, e]

theorem kX_spec (s : MachineState) (hpc : s.pc = PT 67) :
    ∃ t, Steps keygenImage s 1 1 t ∧ t.pc = s.getReg .x26 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) :=
  ⟨_, blk kX (by decide) s hpc (by simp [Result.obligs, kX.res, Oblig.all]), rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩


/-- The leaf loop: `i` leaves done, their nodes in their heap slots. -/
structure KL (seed : BitVec 128) (ra : Word) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 KG_SP
  r22 : t.getReg .x22 = BitVec.ofNat 64 i
  r23 : t.getReg .x23 = BitVec.ofNat 64 0x50000
  r26 : t.getReg .x26 = ra
  seed : SkSeedInMem t seed
  hi : i ≤ 423
  len : xs.length = i
  lt : ∀ x ∈ xs, x.1.toNat < CARRY_RADIX
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 j)) (xs.getD j (0, [])).1

theorem KL.keep {seed : BitVec 128} {ra : Word} {i : Nat} {xs : List (Node × List Node)} {t u : MachineState}
    (I : KL seed ra i xs t) {c : List Reg} (hr : RegsPreserved c t u) (hc : ∀ r ∈ [Reg.x2, .x22, .x23, .x26], r ∉ c)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (ho : ∀ rng ∈ rs, (0x20 ≤ rng.1 ∧ rng.2 ≤ 0x50000) ∨ 0x60000 ≤ rng.1) : KL seed ra i xs u where
  r2 := (hr _ (hc _ (by simp))).trans I.r2
  r22 := (hr _ (hc _ (by simp))).trans I.r22
  r23 := (hr _ (hc _ (by simp))).trans I.r23
  r26 := (hr _ (hc _ (by simp))).trans I.r26
  seed := SkSeedInMem.of_memEqOutside hm I.seed (fun r h => by have := ho r h; omega) (fun r h => by have := ho r h; omega)
  hi := I.hi
  len := I.len
  lt := I.lt
  nodes := fun j hj => by
    have hq := (TreeT.leafSlot_bd (l := 3) (i := j) (by decide) (show j < 423 by have := I.hi; omega)).2.2.1
    refine (I.nodes j hj).of_memEqOutside hm ?_ ?_ ?_ <;> intro rng hr' <;> have := ho rng hr' <;> natw <;> omega

theorem kleaf_step (seed : BitVec 128) (ra : Word) (cs : List Nat) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < 423) (I : KL seed ra i xs t) (hpc : t.pc = PT 12) (hcs : CoefAt t ADDR_COEF_A cs) :
    SimRun keygenImage t (htLeafM 3 0 i cs []) 46030 (fun u a c => u.pc = (if i + 1 < 423 then PT 3 else PT 32) ∧
      KL seed ra (i + 1) (xs ++ [a]) u ∧ CoefAt u ADDR_COEF_A cs ∧ Cost c 44030 (htL 3 * (htW 3 - 1) + 7)) := by
  have hA : ADDR_COEF_A.toNat = 0x4100 := rfl
  obtain ⟨t1, a1, p1, r1, m1, x1, x12⟩ := kC_spec t hpc
  have sp1 : t1.getReg .x2 = BitVec.ofNat 64 KG_SP := (r1 _ (by decide)).trans I.r2
  have hsp1 : (t1.getReg .x2).toNat = 16777216 := by rw [sp1]; rfl
  have leaf := kgLeaf_spec t1 p1 i cs (show i < 423 by omega) (TreeT.coef_keep (rs := []) (fun a _ => m1 a) hcs (Or.inl rfl) (by simp))
    sp1 (x12.trans I.r22)
  refine TreeT.steps_run (m := 46000 + 25) a1 ?_ (by omega)
  refine (SimRun.then_steps_var (M := 25) leaf ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t2 a c2 ⟨⟨p2, r2, m2⟩, n2, lt2, hc2⟩ _
  rw [x1] at p2
  have h22 : t2.getReg .x22 = BitVec.ofNat 64 i := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans I.r22)
  obtain ⟨t3, a3, p3, r3, m3, y1, y10, y11, y13, y14⟩ := kD_spec t2 (p2.trans (by decide))
  obtain ⟨t4, a4, z10, z11, p4, r4, m4⟩ := leafPos_spec codeAt_KG_leaf_pos t3 p3 3 i (by decide) (show i < 423 by omega)
    (y10.trans h22) y11
  rw [y1] at p4
  have K4 : ∀ r, r = Reg.x2 ∨ r = .x23 ∨ r = .x26 → t4.getReg r = t.getReg r := by
    rintro r (rfl | rfl | rfl) <;>
      exact (r4 _ (by decide)).trans ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans (r1 _ (by decide))))
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := kS_spec t4 (p4.trans (by decide)) i hi
    ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans h22)) ((K4 _ (Or.inr (Or.inl rfl))).trans I.r23) z10 z11
  have K5 : ∀ r, r = Reg.x2 ∨ r = .x23 ∨ r = .x26 → t5.getReg r = t.getReg r := fun r hr => by
    rw [← K4 r hr]
    rcases hr with rfl | rfl | rfl <;> exact r5 _ (by decide)
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (16777184, 16777216),
      (0x50000 + 32 * TreeT.leafSlot 3 i, 0x50000 + 32 * TreeT.leafSlot 3 i + 32)] t t5 := fun a ha => by
    rngs at ha
    rw [m5 a (by rngs; omega), m4 a (by simp), m3, m2 a (by simp only [stk, hsp1]; rngs; omega), m1]
  have hq := TreeT.leafSlot_bd (l := 3) (i := i) (by decide) (show i < 423 by omega)
  have hlen := I.len
  refine ⟨25, 25, t5, le_rfl, (a3.trans a4).trans a5, p5, ?_, TreeT.coef_keep M5 hcs (Or.inl rfl) (by rngs; rw [hA]; omega), ?_⟩
  · refine ⟨(K5 _ (Or.inl rfl)).trans I.r2, z22, (K5 _ (Or.inr (Or.inl rfl))).trans I.r23, (K5 _ (Or.inr (Or.inr rfl))).trans I.r26,
      SkSeedInMem.of_memEqOutside M5 I.seed (by rngs; omega) (by rngs; omega), by omega, by simp [hlen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact lt2
    · intro j hj
      rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have hqj := TreeT.leafSlot_bd (l := 3) (i := j) (by decide) (show j < 423 by omega)
        have hne := TreeT.leafSlot_inj (l := 3) (by decide) (show j < 423 by omega) (show i < 423 by omega) (by omega)
        refine (I.nodes j h).of_memEqOutside M5 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans ((r4 _ (by decide)).trans (y13.trans n2.1)), g8.trans ((r4 _ (by decide)).trans (y14.trans n2.2.1)),
          g16.trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans n2.2.2))⟩
  · exact TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) (TreeT.cost_add hc2 (TreeT.cost_steps _ _))) (by omega) (by omega)

theorem kgroup_head (seed : BitVec 128) (ra : Word) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < 423)
    (I : KL seed ra (4 * g) xs t) (hpc : t.pc = PT 3) :
    SimRun keygenImage t (coefsM seed 3 0 g) 32009 (fun u co c =>
      u.pc = PT 12 ∧ KL seed ra (4 * g) xs u ∧ CoefAt u ADDR_COEF_A co ∧ Cost c 32009 5) := by
  have hA : ADDR_COEF_A.toNat = 0x4100 := rfl
  obtain ⟨t1, a1, p1, r1, m1⟩ := kA_spec t hpc (4 * g) I.r22 (by omega)
  rw [if_pos (by omega)] at p1
  have I1 := I.keep r1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  obtain ⟨t2, a2, p2, r2, m2, x1, x10, x11, x12, x13, x14⟩ := kB_spec t1 p1 (4 * g) I1.r22 (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at x12
  have I2 := I1.keep r2 (by decide) (rs := []) (fun a _ => m2 a) (by simp)
  have sp2 : (t2.getReg .x2).toNat = 16777216 := by rw [I2.r2]; rfl
  have hso : StackOK t2 80 := by
    unfold StackOK; rw [sp2]; exact ⟨by decide, by decide, by decide⟩
  have co := coefs_spec fieldAt_KG t2 p2 seed 3 0 g ADDR_COEF_A (by decide) (show g < 106 by omega) (Or.inl rfl)
    hso I2.seed x10 x11 x12 x13 x14
  refine TreeT.steps_run (m := 32000) (a1.trans a2) ?_ (by omega)
  refine co.conseq le_rfl ?_
  rintro u cs c ⟨⟨p3, r3, m3⟩, hcs, _, hc⟩ _
  refine ⟨by rw [p3, x1] <;> decide, I2.keep r3 (by decide) m3 ?_, hcs,
    TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) hc) (by omega) (by omega)⟩
  simp only [stk, sp2]; rngs; rw [hA]; omega

theorem kgroup_step (seed : BitVec 128) (ra : Word) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < 423)
    (I : KL seed ra (4 * g) xs t) (hpc : t.pc = PT 3) :
    SimRun keygenImage t (coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (4 * g + j) co []) (grpLeaves 3 g) 0)
      (32009 + 4 * 46032)
      (fun u ys c => u.pc = (if 4 * (g + 1) < 423 then PT 3 else PT 32) ∧ KL seed ra (min (4 * (g + 1)) 423) (xs ++ ys) u ∧
        Cost c (32009 + 4 * 44032) (5 + 4 * (htL 3 * (htW 3 - 1) + 7))) := by
  have hgl : grpLeaves 3 g = min 4 (423 - 4 * g) := rfl
  have hB : htL 3 * (htW 3 - 1) + 7 = 931 := rfl
  refine VfCommonHelpers.SimRun.bind_flat (kgroup_head seed ra g xs t hg I hpc) ?_
  rintro u co c1 ⟨p1, I1, C1, hc1⟩ _
  have loop := TreeT.seqM_run (m := 46032) (K := 44032) (B := htL 3 * (htW 3 - 1) + 7) (n := grpLeaves 3 g)
    (I := fun j ys v => v.pc = (if j < grpLeaves 3 g then PT 12 else if 4 * g + j < 423 then PT 3 else PT 32) ∧
      KL seed ra (4 * g + j) (xs ++ ys) v ∧ CoefAt v ADDR_COEF_A co)
    (fun j ys v hj ⟨hp, J, hc⟩ => by
      rw [if_pos hj] at hp
      refine SimRun.then_steps_var (M := 2) (kleaf_step seed ra co (4 * g + j) (xs ++ ys) v (by omega) J hp hc) ?_
      rintro w a c ⟨q1, q2, q3, q4⟩ _
      rw [List.append_assoc] at q2
      by_cases hj1 : j + 1 < grpLeaves 3 g
      · rw [if_pos (by omega)] at q1
        obtain ⟨w', b1, b2, b3, b4⟩ := kA_spec w q1 (4 * g + j + 1) q2.r22 (by omega)
        rw [if_neg (by omega)] at b2
        exact ⟨2, 2, w', le_rfl, b1, ⟨by rw [b2, if_pos hj1], q2.keep b3 (by decide) (rs := []) (fun a _ => b4 a) (by simp),
          TreeT.coef_keep (rs := []) (fun a _ => b4 a) q3 (Or.inl rfl) (by simp)⟩,
          TreeT.cost_mono (TreeT.cost_add q4 (TreeT.cost_steps 2 2)) (by omega) (by omega)⟩
      · exact ⟨0, 0, w, by omega, Steps.refl w, ⟨by rw [if_neg hj1]; exact q1, q2, q3⟩,
          TreeT.cost_mono (TreeT.cost_add q4 (TreeT.cost_steps 0 0)) (by omega) (by omega)⟩)
    (grpLeaves 3 g) 0 [] u (by omega) ⟨by rw [p1, if_pos (by omega)], by simpa using I1, C1⟩
  refine loop.conseq (by omega) ?_
  rintro v ys c ⟨⟨q1, q2, q3⟩, q4⟩ _
  rw [List.nil_append] at q2
  rw [if_neg (lt_irrefl _)] at q1
  have e : 4 * g + grpLeaves 3 g = min (4 * (g + 1)) 423 := by omega
  rw [e] at q2
  refine ⟨?_, q2, TreeT.cost_mono (TreeT.cost_add hc1 q4) (by omega) (by rw [hB]; omega)⟩
  rw [q1]
  by_cases h : 4 * (g + 1) < 423
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem kleaves_run (seed : BitVec 128) (ra : Word) (t : MachineState) (I : KL seed ra 0 [] t) (hpc : t.pc = PT 3) :
    SimRun keygenImage t (htLeavesM seed 3 0 none []) (106 * (32009 + 4 * 46032)) (fun u xs c => u.pc = PT 32 ∧
      KL seed ra 423 xs u ∧ Cost c (106 * (32009 + 4 * 44032)) (106 * (5 + 4 * (htL 3 * (htW 3 - 1) + 7)))) := by
  have hn : nGrps 3 = 106 := rfl
  have e : htLeavesM seed 3 0 none [] = List.flatten <$> seqM (fun g => coefsM seed 3 0 g >>= fun co =>
      seqM (fun j => htLeafM 3 0 (4 * g + j) co []) (grpLeaves 3 g) 0) (nGrps 3) 0 := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have loop := TreeT.seqM_run (m := 32009 + 4 * 46032) (K := 32009 + 4 * 44032) (B := 5 + 4 * (htL 3 * (htW 3 - 1) + 7)) (n := nGrps 3)
    (I := fun g xss v => v.pc = (if 4 * g < 423 then PT 3 else PT 32) ∧ KL seed ra (min (4 * g) 423) xss.flatten v)
    (fun g xss v hg ⟨hp, J⟩ => by
      have hg' : 4 * g < 423 := by rw [hn] at hg; omega
      rw [if_pos hg'] at hp
      rw [show min (4 * g) 423 = 4 * g by omega] at J
      refine (kgroup_step seed ra g xss.flatten v hg' J hp).conseq le_rfl ?_
      rintro w ys c ⟨q1, q2, q3⟩ _
      exact ⟨⟨q1, by rw [List.flatten_append, List.flatten_singleton]; exact q2⟩, q3⟩)
    (nGrps 3) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by simpa using I⟩
  refine (loop.map List.flatten).conseq (le_of_eq (by rw [hn])) ?_
  rintro u xs c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
  rw [if_neg (by omega)] at q1
  rw [show min (4 * nGrps 3) 423 = 423 by rw [hn]; rfl, List.nil_append] at q2
  rw [hn] at q3
  exact ⟨q1, q2, q3⟩

/-- The parent loop of one level. -/
structure KN (ra : Word) (k P n : Nat) (t0 : MachineState) (j : Nat) (ps : List Node) (t : MachineState) : Prop where
  pc : t.pc = if j < n then PT 36 else PT 62
  r22 : t.getReg .x22 = BitVec.ofNat 64 k
  r23 : t.getReg .x23 = BitVec.ofNat 64 0x50000
  r26 : t.getReg .x26 = ra
  r27 : t.getReg .x27 = BitVec.ofNat 64 j
  r24 : t.getReg .x24 = BitVec.ofNat 64 n
  r25 : t.getReg .x25 = BitVec.ofNat 64 P
  len : ps.length = j
  lt : ∀ x ∈ ps, x.toNat < CARRY_RADIX
  mem : MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * P, 0x50000 + 32 * (P + n))] t0 t
  nodes : ∀ i < j, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (P + i))) (ps.getD i 0)

theorem knode_step (ra : Word) {k P n : Nat} (t0 : MachineState) (cur : List Node) (hk : k + 2 ≤ 9) (hn : 2 * n ≤ cur.length)
    (hP : n ≤ P) (hP' : P + n ≤ 1024) (hcur : TreeT.RowAt t0 0x50000 (2 * P) cur) (j : Nat) (ps : List Node) (t : MachineState)
    (hj : j < n) (I : KN ra k P n t0 j ps t) :
    SimRun keygenImage t (do
        let ans ← htNodeHashM 3 0 j k (cur.getD (2 * j) 0) (cur.getD (2 * j + 1) 0)
        pure (merkleNodeOf (htNodeExtra 3 k) ans)) 83 (fun u a c =>
      KN ra k P n t0 (j + 1) (ps ++ [a]) u ∧ Cost c 100 2) := by
  have hch : ∀ i < 2 * n, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * (2 * P + i))) (cur.getD i 0) := fun i hi => by
    refine (hcur i (by omega)).of_memEqOutside I.mem ?_ ?_ ?_ <;> rngs <;> natw <;> omega
  generalize hca : cur.getD (2 * j) 0 = ca
  generalize hcb : cur.getD (2 * j + 1) 0 = cb
  obtain ⟨t1, a1, p1, r1, m1, x1, x10, x11, na, nb⟩ := kV_spec t (by rw [I.pc, if_pos hj]) I.r22 I.r23 I.r27 I.r25
    (by omega) (by omega) (by omega) (hch (2 * j) (by omega)) (hch (2 * j + 1) (by omega))
  rw [hca] at na
  rw [hcb] at nb
  have merge := hashMergeM_spec_buf codeAt_KG_hash_merge_m t1 p1 KIND_H_HT 3 0 j k ca cb x10 x11
    na.1 na.2.1 na.2.2 nb.1 nb.2.1 nb.2.2
  rw [htNodeHashM_second, bind_assoc]
  refine TreeT.steps_run (m := 20 + (34 + 8)) a1 ?_ (by decide)
  refine VfCommonHelpers.SimRun.bind_flat merge ?_
  rintro t3 x c3 ⟨p3, h0, h8, h16, h24, r3, m3, y10, y12, b0, b8, rfl⟩ _
  have hex : htNodeExtra 3 k = 1 := TreeT.extra_eq (by decide) hk
  rw [x1] at p3
  obtain ⟨t4, a4, p4, r4, m4, z1⟩ := kR_spec t3 (p3.trans (by decide))
  have p4' : t4.pc = if htNodeExtra 3 k = 1 then 0x1020#64 + CORE_rep_nodem else 0x1020#64 + CORE_hout_nodem := by
    rw [hex, if_pos rfl]; exact p4
  have tail := bufTail_spec (repAt_of_core coreAt_KG) coreAt_KG.hout_nodem (htNodeExtra 3 k) (Or.inr hex) t3 t4 1 a4 p4'
    ADDR_HBUF (Or.inl rfl) r4 m4 KIND_H_HT 3 0 j k _ (by decide) x y10 y12 b0 b8 h0 h8 h16 h24
  have tail' := (tail.conseq (m₂ := 34) (by rw [hex]) (fun _ _ _ h _ => h)).map (fun ans => merkleNodeOf (htNodeExtra 3 k) ans)
  rw [map_eq_bind_pure_comp] at tail'
  refine (SimRun.then_steps_var (M := 8) tail' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 nd c5 ⟨ans, ⟨p5, v0, v1, v2, _, r5, m5, rfl⟩, rfl⟩ _
  rw [z1] at p5
  have R5 : RegsPreserved callerClob t t5 := (r1.trans r3 (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have M5 : MemEqOutside [(0x1000, 0x1060)] t t5 := fun a ha => by
    rw [m5 a (repRange_hbuf ha), m3 a ha, m1]
  obtain ⟨t7, a7, p7, r7, m7, z27, g0, g8, g16⟩ := kY_spec t5 (p5.trans (by decide)) ((R5 _ (by decide)).trans I.r23)
    ((R5 _ (by decide)).trans I.r27) ((R5 _ (by decide)).trans I.r24) ((R5 _ (by decide)).trans I.r25) (by omega) (by omega)
  have R7 : RegsPreserved (.x27 :: callerClob) t t7 := R5.trans r7 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M7 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * (P + j), 0x50000 + 32 * (P + j) + 32)] t t7 := fun a ha => by
    have ha' := ha
    rngs at ha'
    rw [m7 a (by rngs; exact ha'.2), M5 a (by rngs; exact ha'.1)]
  have hlen := I.len
  refine ⟨8, 8, t7, le_rfl, a7, ⟨p7, (R7 _ (by decide)).trans I.r22, (R7 _ (by decide)).trans I.r23, (R7 _ (by decide)).trans I.r26,
    z27, (R7 _ (by decide)).trans I.r24, (R7 _ (by decide)).trans I.r25, by simp [hlen], ?_, fun a ha => ?_, fun i hi => ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact I.lt x h
    · rw [List.mem_singleton.mp h]; exact TreeT.merkle_lt _ _
  · have ha' := ha
    rngs at ha'
    rw [M7 a (by rngs; omega), I.mem a ha]
  · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · refine (I.nodes i h).of_memEqOutside M7 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
    · obtain rfl : i = j := by omega
      exact ⟨g0.trans v0, g8.trans v1, g16.trans v2⟩
  · unfold Cost ExecCost.add
    simp only [ORACLE_QUERY_RISCV_CYCLES, hex]
    omega

/-- All levels from height `k`: `n` more, then the exit. -/
theorem klevels_run (ra : Word) (sh : List Node) (hsl : ∀ x ∈ sh, x.toNat < CARRY_RADIX) :
    ∀ n k cur t, k + n + 1 = 9 → t.pc = (if n = 0 then PT 67 else PT 35) → t.getReg .x22 = BitVec.ofNat 64 k →
      t.getReg .x23 = BitVec.ofNat 64 0x50000 → t.getReg .x26 = ra →
      t.getReg .x24 = BitVec.ofNat 64 (cur.length / 2) → t.getReg .x25 = BitVec.ofNat 64 (2 ^ n) →
      TreeT.RowAt t 0x50000 (2 * 2 ^ n) cur →
      2 ≤ cur.length → cur.length ≤ 2 * 2 ^ n → (cur.length / 2 + (if k = 0 then sh.length else 0) = 2 ^ n) →
      (k = 0 → TreeT.RowAt t 0x50000 (2 ^ n + cur.length / 2) sh) →
      SimRun keygenImage t (htLevelsM 3 0 sh n k cur) (n * 43000) (fun u up c =>
        u.pc = PT 67 ∧ u.getReg .x23 = BitVec.ofNat 64 0x50000 ∧ u.getReg .x26 = ra ∧
        MemEqOutside [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 32 * (2 ^ n + cur.length / 2))] t u ∧
        (∀ j < n, (up.getD j []).length = 2 ^ (n - j) ∧ TreeT.RowAt u 0x50000 (2 ^ (n - j)) (up.getD j []) ∧
          ∀ x ∈ up.getD j [], x.toNat < CARRY_RADIX) ∧
        Cost c (n * 52000) (n * 1024)) := by
  intro n
  induction n with
  | zero =>
    intro k cur t _ hpc _ h23 h26 _ _ _ _ _ _ _
    refine (SimRun.of_steps_val [] (Steps.refl t)).conseq (by omega) ?_
    rintro u up c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, h23, h26, MemEqOutside.refl _ _, fun j hj => absurd hj (by omega), by simp [Cost]⟩
  | succ n ih =>
    intro k cur t hk hpc h22 h23 h26 h24 h25 hcur hc2 hcl hcs hsh
    have hp1 : 2 ^ n ≤ 256 := (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 8)).trans (by decide)
    have hp0 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
    obtain ⟨cnt, hcnt⟩ : ∃ cnt, cur.length / 2 = cnt := ⟨_, rfl⟩
    rw [hcnt] at h24 hcs hsh ⊢
    have hcP : cnt ≤ 2 ^ (n + 1) := by omega
    obtain ⟨t0, a0, p0, r0, m0, x27⟩ := kU_spec t (by rw [hpc, if_neg (by omega)])
    have I0 : KN ra k (2 ^ (n + 1)) cnt t0 0 [] t0 :=
      ⟨by rw [p0, if_pos (by omega)], (r0 _ (by decide)).trans h22, (r0 _ (by decide)).trans h23, (r0 _ (by decide)).trans h26, x27,
        (r0 _ (by decide)).trans h24, (r0 _ (by decide)).trans h25, rfl, by simp, MemEqOutside.refl _ _, fun i hi => absurd hi (by omega)⟩
    have loop := TreeT.seqM_run (knode_step ra t0 cur (by omega) (by omega) hcP (by omega) (fun i hi => by
      obtain ⟨g1, g2, g3⟩ := hcur i hi; exact ⟨(m0 _).trans g1, (m0 _).trans g2, (m0 _).trans g3⟩)) cnt 0 [] t0 (by omega) I0
    rw [htLevelsM, hcnt]
    have hb1 : cnt * 83 ≤ 512 * 83 := Nat.mul_le_mul_right _ (by omega)
    refine TreeT.steps_run (m := cnt * 83 + (5 + n * 43000)) a0 ?_ (by rw [Nat.succ_mul]; omega)
    refine VfCommonHelpers.SimRun.bind_flat loop ?_
    rintro t1 ps c1 ⟨I, hc1⟩ _
    rw [List.nil_append] at I
    obtain ⟨t2, a2, p2, r2, m2, y22, y24, y25⟩ := kZ_spec t1 (by rw [I.pc, if_neg (by omega)]) I.r22 I.r25 (by omega)
    rw [hp2, Nat.mul_div_cancel_left _ (by decide)] at p2 y24 y25
    simp only [show (2 ^ n = 1) = (n = 0) by simp] at p2
    have M2 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 32 * 2 ^ (n + 1), 0x50000 + 32 * (2 ^ (n + 1) + cnt))] t t2 :=
      fun a ha => by rw [m2, I.mem a ha, m0]
    have hlen := I.len
    have row1 : TreeT.RowAt t2 0x50000 (2 ^ (n + 1)) ps := fun i hi => by
      obtain ⟨g1, g2, g3⟩ := I.nodes i (by omega); exact ⟨(m2 _).trans g1, (m2 _).trans g2, (m2 _).trans g3⟩
    obtain ⟨nxt, hnxt⟩ : ∃ nxt, (if k = 0 then ps ++ sh else ps) = nxt := ⟨_, rfl⟩
    have hnl : nxt.length = 2 ^ (n + 1) := by
      rw [← hnxt]; split_ifs at hcs ⊢
      · rw [List.length_append, hlen, hcs]
      · omega
    have hnr : TreeT.RowAt t2 0x50000 (2 ^ (n + 1)) nxt := by
      rw [← hnxt]; split_ifs with c
      · refine row1.append ?_
        rw [hlen]
        rw [if_pos c] at hcs
        refine (hsh c).keep M2 (by omega) ?_
        rngs
        omega
      · exact row1
    have hnt : ∀ x ∈ nxt, x.toNat < CARRY_RADIX := by
      rw [← hnxt]; split_ifs
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        exacts [I.lt x h, hsl x h]
      · exact I.lt
    have rec1 := ih (k + 1) nxt t2 (by omega) p2 y22 ((r2 _ (by decide)).trans I.r23) ((r2 _ (by decide)).trans I.r26)
      (by rw [hnl, hp2, Nat.mul_div_cancel_left _ (by decide)]; exact y24) y25 (by rw [← hp2]; exact hnr) (by omega) (by omega)
      (by rw [if_neg (by omega)]; omega) (fun h => absurd h (by omega))
    rw [hnl, hp2, Nat.mul_div_cancel_left _ (by decide)] at rec1
    simp only [hnxt]
    refine TreeT.steps_run (m := n * 43000) a2 ?_ le_rfl
    have rec2 := rec1.map (fun up => nxt :: up)
    rw [map_eq_bind_pure_comp] at rec2
    refine rec2.conseq le_rfl ?_
    rintro u up' c2 ⟨up, ⟨q1, q23, q26, q3, q4, q5⟩, rfl⟩ _
    refine ⟨q1, q23, q26, fun a ha => ?_, ?_, ?_⟩
    · rngs at ha
      rw [q3 a (by rngs; omega), M2 a (by rngs; omega)]
    · intro j hj
      cases j with
      | zero =>
        refine ⟨hnl, ?_, hnt⟩
        refine hnr.keep q3 (by omega) ?_
        rngs
        omega
      | succ j =>
        have := q4 j (by omega)
        rw [show n + 1 - (j + 1) = n - j by omega]
        exact this
    · have hb2 : cnt * 100 ≤ 512 * 100 := Nat.mul_le_mul_right _ (by omega)
      have hb3 : cnt * 2 ≤ 512 * 2 := Nat.mul_le_mul_right _ (by omega)
      refine TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) (TreeT.cost_add hc1 (TreeT.cost_add (TreeT.cost_steps _ _) q5))) ?_ ?_ <;> omega

end KTreeP

open KTreeP in
/-- Keygen's `ht_tree`: the whole layer-3 tree up to the two children of its root, in the heap at `0x50000`; returns with `s7 = 0x50000`. -/
theorem kgTree_spec (s : MachineState) (hpc : s.pc = KG_PC_ht_tree) (seed : BitVec 128) (hseed : SkSeedInMem s seed)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 KG_SP) :
    SimRun keygenImage s (htTreeM seed 3 0 none []) 62000000 (fun t r c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x23 = ADDR_L3_HEAP ∧ HeapAt t ADDR_L3_HEAP 3 r.1 ∧ Cost c 60000000 1000000) := by
  obtain ⟨t1, a1, p1, r1, m1, x22, x23, x26⟩ := kE_spec s (hpc.trans (by decide))
  have I1 : KL seed (s.getReg .x1) 0 [] t1 := ⟨(r1 _ (by decide)).trans hsp, x22, x23, x26,
    SkSeedInMem.of_memEqOutside (ranges := []) (fun a _ => m1 a) hseed (by simp) (by simp), by omega, rfl, by simp,
    fun j hj => absurd hj (by omega)⟩
  have hB : htL 3 * (htW 3 - 1) + 7 = 931 := rfl
  have hd : htDeep 3 = 334 := rfl
  have hh : htHeight 3 = 9 := rfl
  have hn8 : htHeight 3 - 1 = 8 := rfl
  have p8 : (2 : Nat) ^ 8 = 256 := rfl
  have p9 : (2 : Nat) ^ 9 = 512 := rfl
  unfold htTreeM
  refine TreeT.steps_run (m := 106 * (32009 + 4 * 46032) + (3 + (8 * 43000 + 1))) a1 ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat (kleaves_run seed _ t1 I1 p1) ?_
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  rw [hB] at hc2
  obtain ⟨t3, a3, p3, r3, m3, y22, y24, y25⟩ := kL_spec t2 p2
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hlen := I2.len
  have hnl : nds.length = 423 := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, x.toNat < CARRY_RADIX := by
    rw [← hnds]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I2.lt y hy
  have hnd : ∀ i < 423, NodeAt t3 (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi
    rw [← TreeT.fst_getD, hnds] at h
    exact ⟨(m3 _).trans h.1, (m3 _).trans h.2.1, (m3 _).trans h.2.2⟩
  have hcl : (nds.take 334).length = 334 := by rw [List.length_take]; omega
  have hsl : (nds.drop 334).length = 89 := by rw [List.length_drop, hnl]
  have row0 : TreeT.RowAt t3 0x50000 (2 * 2 ^ 8) (nds.take 334) := fun i hi => by
    rw [hcl] at hi
    have h := hnd i (by omega)
    rw [TreeT.leafSlot, shallow, leafIdx, hd, if_neg (by omega), if_neg (by omega), Nat.sub_zero, hh] at h
    rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
  have rowS : TreeT.RowAt t3 0x50000 (2 ^ 8 + 334 / 2) (nds.drop 334) := fun i hi => by
    rw [hsl] at hi
    have h := hnd (334 + i) (by omega)
    rw [TreeT.leafSlot, shallow, leafIdx, hd, if_pos (by omega), if_pos (by omega), hh, Nat.add_sub_cancel_left, ← Nat.add_assoc] at h
    rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have lev := klevels_run (s.getReg .x1) (nds.drop 334) (fun x hx => hnt x (List.mem_of_mem_drop hx)) 8 0 (nds.take 334) t3
    (by omega) (by rw [p3, if_neg (by decide)]) y22 ((r3 _ (by decide)).trans I2.r23) ((r3 _ (by decide)).trans I2.r26)
    (by rw [hcl]; exact y24) y25 row0 (by omega) (by rw [hcl]; decide) (by rw [if_pos rfl, hcl, hsl] <;> decide)
    (fun _ => by rw [hcl]; exact rowS)
  rw [hcl] at lev
  simp only [hnds, hd, hn8]
  refine TreeT.steps_run (m := 8 * 43000 + 1) a3 ?_ le_rfl
  have lev' := lev.map (fun up => (nds.take 334 :: up, xs.map Prod.snd))
  rw [map_eq_bind_pure_comp] at lev'
  refine (SimRun.then_steps_var (M := 1) lev' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t4 r c4 ⟨up, ⟨p4, q23, q26, m4, q4, hc4⟩, rfl⟩ _
  obtain ⟨t5, a5, p5, r5, m5⟩ := kX_spec t4 p4
  refine ⟨1, 1, t5, le_rfl, a5, ⟨by rw [p5, q26], (r5 _ (by simp)).trans q23,
    ⟨hcl, fun k hk1 hk2 => ?_, fun k hk => ?_, fun k hk i hi => ?_⟩, ?_⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hk2' : j + 1 < 9 := hk2
    rw [show htHeight 3 - (j + 1) = 8 - j by rw [hh]; omega]
    exact (q4 j (by omega)).1
  · have hk' : k < 9 := hk
    cases k with
    | zero => exact fun x hx => hnt x (List.mem_of_mem_take hx)
    | succ j => exact (q4 j (by omega)).2.2
  · have row5 : ∀ {P ys}, TreeT.RowAt t4 0x50000 P ys → TreeT.RowAt t5 0x50000 P ys := fun h i hi => by
      obtain ⟨g1, g2, g3⟩ := h i hi; exact ⟨(m5 _).trans g1, (m5 _).trans g2, (m5 _).trans g3⟩
    have hk' : k < 9 := hk
    rw [← BitVec.ofNat_add]
    cases k with
    | zero =>
      have h := row5 (row0.keep m4 (by omega) (by rngs; omega))
      exact h i hi
    | succ j =>
      rw [show htHeight 3 - (j + 1) = 8 - j by rw [hh]; omega]
      exact row5 (q4 j (by omega)).2.1 i hi
  · exact TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) (TreeT.cost_add hc2 (TreeT.cost_add (TreeT.cost_steps _ _)
      (TreeT.cost_add hc4 (TreeT.cost_steps _ _))))) (by omega) (by omega)

end ShrincsGolfCandidate.S2795.Machine.Specs
