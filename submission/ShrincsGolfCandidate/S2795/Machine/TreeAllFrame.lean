import ShrincsGolfCandidate.S2795.Machine.TreeAllBlocks

/-! # Lane T2: entry, exit, and the blocks of the level loops of `ht_tree` -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def trP : List (BitVec 32) := (CODE_ht_tree_s0.drop 0).take 19
def trT : List (BitVec 32) := (CODE_ht_tree_s3.drop 13).take 7
def trU : List (BitVec 32) := (CODE_ht_tree_s3.drop 20).take 1
def trV : List (BitVec 32) := (CODE_ht_tree_s3.drop 21).take 16
def trW : List (BitVec 32) := (CODE_ht_tree_s4.drop 0).take 2
def trJ : List (BitVec 32) := (CODE_ht_tree_s5.drop 0).take 1
def trY : List (BitVec 32) := (CODE_ht_tree_s6.drop 0).take 8
def trZ : List (BitVec 32) := (CODE_ht_tree_s6.drop 8).take 5
def trX : List (BitVec 32) := (CODE_ht_tree_s6.drop 13).take 12
shrincs_block trPSym := symRun {} trP 0x1000#64 40
shrincs_block trTSym := symRun {} trT 0x1000#64 40
shrincs_block trUSym := symRun {} trU 0x1000#64 40
shrincs_block trVSym := symRun {} trV 0x1000#64 40
shrincs_block trWSym := symRun {} trW 0x1000#64 40
shrincs_block trJSym := symRun {} trJ 0x1000#64 40
shrincs_block trYSym := symRun {} trY 0x1000#64 40
shrincs_block trZSym := symRun {} trZ 0x1000#64 40
shrincs_block trXSym := symRun {} trX 0x1000#64 40

def treeSave : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]
/-- Registers that `ht_tree` changes before it restores them. -/
def treeAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

theorem treeFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551552#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551568#64 : Word) = BitVec.ofNat 64 (F + 64) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551576#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) :=
  ⟨below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num)⟩

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trP_spec (s : MachineState) (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, Steps image s 19 19 t ∧ t.pc = T.ht_tree + 0x4c#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t := by
  unfold MEMORY_BYTES at hFhi
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := treeFrame F
  refine ⟨_, symRun_reloc trPSym rfl (piece (off' := 0#64) hT.ht_tree_s0 0 19 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) ?_,
    bv_reloc_off _ _ _ _ (by simp [trPSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ⟨?_, ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, ?_⟩
  · simp only [Result.obligs, trPSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]
    oblw
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] <;>
      rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, trPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] <;> memw

/-- Exit. -/
theorem trX_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x1c0#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc trXSym rfl (piece (off' := 0x1c0#64) hT.ht_tree_s6 13 12 (by decide) rfl) s hpc (by
    simp only [Result.obligs, trXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off T.ht_tree 0x1c0#64 (trXSym.res.pc.eval s) 0x1f0#64 (by simp [trXSym.res, E.eval])
  have st2 := Steps.of_ret hT.ht_tree_s6 25 rfl (trXSym.res.st.toState s (trXSym.res.pc.eval s + (T.ht_tree + 0x1c0#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- Set up the level loop. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x114#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = T.ht_tree + 0x130#64 ∧ RegsPreserved [.x5, .x22, .x24, .x25] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x22 = BitVec.ofNat 64 0 ∧ t.getReg .x24 = BitVec.ofNat 64 (htDeep l / 2) ∧ t.getReg .x25 = BitVec.ofNat 64 (2 ^ (htHeight l - 1)) := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trTSym rfl (piece (off' := 0x114#64) hT.ht_tree_s3 13 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, ?_, ?_⟩
  · simp only [Result.obligs, trTSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m104]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m0]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trU_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x130#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0x134#64 ∧ RegsPreserved [.x23] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x23 = BitVec.ofNat 64 0 :=
  ⟨_, symRun_reloc trUSym rfl (piece (off' := 0x130#64) hT.ht_tree_s3 20 1 (by decide) rfl) s hpc (by simp [Result.obligs, trUSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trUSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩

/-- Load two children. `k` is the height of the children, `j` the index of the parent, `P` its first slot. -/
theorem trV_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x134#64) {k j P : Nat} (h : TreeRegs s F l tree H M pr op k) (hl : l < 4) (hk : k < 16)
    (hj : j < 1024) (hP : P + j < 1024) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (h23 : s.getReg .x23 = BitVec.ofNat 64 j) (h25 : s.getReg .x25 = BitVec.ofNat 64 P)
    {a b : Node} (ha : NodeAt s (BitVec.ofNat 64 (H + 32 * (2 * P + 2 * j))) a) (hb : NodeAt s (BitVec.ofNat 64 (H + 32 * (2 * P + (2 * j + 1)))) b) :
    ∃ t, Steps image s 16 16 t ∧ t.pc = T.ht_tree + 0x174#64 ∧ RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = packHdr0 0 KIND_H_HT l j k 0 0 ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b := by
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 P + BitVec.ofNat 64 j) <<< ((6#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (H + 32 * (2 * P + 2 * j)) := by
    rw [← BitVec.ofNat_add, show (6#64 : Word).toNat % 64 = 6 from rfl, shl_ofNat, ← BitVec.ofNat_add]; congr 1; omega
  have e3 : BitVec.ofNat 64 (H + 32 * (2 * P + (2 * j + 1))) = BitVec.ofNat 64 (H + 32 * (2 * P + 2 * j)) + 32#64 := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; congr 1
  unfold NodeAt at hb
  rw [e3, BitVec.add_assoc, BitVec.add_assoc] at hb
  have e4' := packHdr0_or_fields 0 KIND_H_HT l j k 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  have e4 : ((BitVec.ofNat 64 l <<< 12 ||| 512#64) ||| BitVec.ofNat 64 j <<< 16) ||| BitVec.ofNat 64 k <<< 28 = packHdr0 0 KIND_H_HT l j k 0 0 := by
    rw [← e4', BitVec.or_comm (BitVec.ofNat 64 l <<< 12) 512#64]; simp [KIND_H_HT]
  refine ⟨_, symRun_reloc trVSym rfl (piece (off' := 0x134#64) hT.ht_tree_s3 21 16 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trVSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r9, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [Result.obligs, trVSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r18, h23, h25, e2]
    oblw
  · rw [← e4]
    simp only [SymState.toState_getReg, trVSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r22, h23]
    simp [KIND_H_HT]
  all_goals simp only [SymState.toState_getReg, trVSym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h23, h25, e2]
  exacts [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

/-- One hash call or two. -/
theorem trW_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x178#64) {k : Nat} (h : TreeRegs s F l tree H M pr op k) (hk : k < 16) (hl : l < 4) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = T.ht_tree + (if k < l % 2 then 0x188#64 else 0x180#64) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : (BitVec.ofNat 64 l &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  refine ⟨_, symRun_reloc trWSym rfl (piece (off' := 0x178#64) hT.ht_tree_s4 0 2 (by decide) rfl) s hpc (by simp [Result.obligs, trWSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trWSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r8, e, ult_ofNat (show k < 2 ^ 64 by omega) (show l % 2 < 2 ^ 64 by omega)]
  by_cases h0 : k < l % 2 <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl

theorem trJ_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x184#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0x18c#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_reloc trJSym rfl (piece (off' := 0x184#64) hT.ht_tree_s5 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, trJSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trJSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Store a parent, next one. -/
theorem trY_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x18c#64) {k j P n : Nat} (h : TreeRegs s F l tree H M pr op k)
    (hP : P + j < 1024) (hn : n < 1024) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (h23 : s.getReg .x23 = BitVec.ofNat 64 j)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 n) (h25 : s.getReg .x25 = BitVec.ofNat 64 P) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = T.ht_tree + (if j + 1 < n then 0x134#64 else 0x1ac#64) ∧ RegsPreserved [.x5, .x23] s t ∧
      MemEqOutside [(H + 32 * (P + j), H + 32 * (P + j) + 32)] s t ∧ t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * (P + j))) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (H + 32 * (P + j)) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * (P + j)) + 16#64) = s.getReg .x12 := by
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 P + BitVec.ofNat 64 j) <<< ((5#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (H + 32 * (P + j)) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, ← BitVec.ofNat_add]; congr 1; omega
  have e4 : (BitVec.ofNat 64 j + 1#64 : Word) = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, symRun_reloc trYSym rfl (piece (off' := 0x18c#64) hT.ht_tree_s6 0 8 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trYSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r18, h23, h25, e2]
    oblw
  · simp only [SymState.toState_pc, trYSym.res, E.eval, CmpOp.eval, BinOp.eval, h23, h24, e4, ult_ofNat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    by_cases h0 : j + 1 < n <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trYSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r18, h23, h25, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h23).trans e4
  all_goals
    simp only [SymState.toState_getMem, trYSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r18, h23, h25, e2, BitVec.add_zero]
    memw

/-- Next level. -/
theorem trZ_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x1ac#64) {k P : Nat} (h : TreeRegs s F l tree H M pr op k) (hP : P < 1024)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 P) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + (if P / 2 = 1 then 0x1c0#64 else 0x130#64) ∧ RegsPreserved [.x5, .x22, .x24, .x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x24 = BitVec.ofNat 64 (P / 2) ∧ t.getReg .x25 = BitVec.ofNat 64 (P / 2) := by
  have e : (BitVec.ofNat 64 P >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (P / 2) := shr_ofNat P 1 (by omega)
  refine ⟨_, symRun_reloc trZSym rfl (piece (off' := 0x1ac#64) hT.ht_tree_s6 8 5 (by decide) rfl) s hpc (by simp [Result.obligs, trZSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, trZSym.res, E.eval, CmpOp.eval, BinOp.eval, h25, e]
    by_cases h0 : P / 2 = 1
    · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by decide) h0))]; exact bv_reloc_off _ _ _ _ rfl
  · exact (congrArg (· + 1#64) h.r22).trans (BitVec.ofNat_add _ _).symm
  all_goals simp only [SymState.toState_getReg, trZSym.res, RegFile.get, E.eval, BinOp.eval, h25, e]

end

end ShrincsGolfCandidate.S2795.Machine.TreeT
