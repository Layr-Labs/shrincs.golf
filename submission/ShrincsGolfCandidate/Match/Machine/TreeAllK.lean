import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt

section E1TreeAllK

/-!
# The tree code of key generation

Key generation stages the leaves of the top tree and searches it, once. Its copy of the leaf loop is therefore not a routine:
`kg_rodec` jumps to it, it has no frame and saves no register, there is no opened leaf, and the table of the search lies
at `sp + 128`. `T.ht_tree` is the first word of this code; the loop starts four words later.
-/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- `li a3,0`: key generation opens no leaf. -/
def trFK : List (BitVec 32) := [0x00000693#32]
/-- Next leaf; the branch goes back to the loop head. -/
def trSK : List (BitVec 32) := [0x001b0b13#32, 0x008ab283#32, 0xfa5b64e3#32]
/-- Arguments of the search: the table at `sp + 128`, the heap, the tree. -/
def trTK : List (BitVec 32) := [0x08010513#32, 0x00090593#32, 0x00048613#32]
shrincs_block trFKSym := symRun {} trFK 0x1000#64 40
shrincs_block trSKSym := symRun { noAlias := true } trSK 0x1000#64 40
shrincs_block trTKSym := symRun {} trTK 0x1000#64 40

/-- The leaf loop of key generation and its three calls. -/
class TreeK (image : Image) (T : TreeEnt) : Prop where
  a : CodeAt image (T.ht_tree + 0x10#64) trA
  b : CodeAt image (T.ht_tree + 0x1c#64) trB
  c : CodeAt image (T.ht_tree + 0x24#64) trC
  c0 : CallAt image (T.ht_tree + 0x38#64) (T.field + FIELD_coefs)
  f : CodeAt image (T.ht_tree + 0x3c#64) trFK
  h : CodeAt image (T.ht_tree + 0x40#64) trH
  c1 : CallAt image (T.ht_tree + 0x5c#64) T.ht_leaf
  s : CodeAt image (T.ht_tree + 0x60#64) trSK
  t : CodeAt image (T.ht_tree + 0x6c#64) trTK
  c3 : CallAt image (T.ht_tree + 0x78#64) T.ms_search

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) [hK : TreeK image T] {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT hK

theorem trAK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x10#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, Steps image s 3 6 t ∧ t.pc = T.ht_tree + (if i % 12 = 0 then 0x1c#64 else 0x3c#64) ∧ RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trASym rfl hK.a s hpc (by simp [Result.obligs, trASym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, VfCommonHelpers.rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trBK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x1c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, Steps image s 2 5 t ∧ t.pc = T.ht_tree + 0x24#64 ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) :=
    VfCommonHelpers.rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_reloc trBSym rfl hK.b s hpc (by simp [Result.obligs, trBSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trBSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trCK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x24#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + 0x38#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trCSym rfl hK.c s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals
    simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]
    decide

theorem trFK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x3c#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0x40#64 ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_reloc trFKSym rfl hK.f s hpc (by simp [Result.obligs, trFKSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trFKSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩

theorem trHK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x40#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = T.ht_tree + 0x5c#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trHSym rfl hK.h s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligs, trHSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trSK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x60#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (hi : i < 1000) (hN : htN l ≤ 992) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + (if i + 1 < htN l then 0x10#64 else 0x6c#64) ∧ RegsPreserved [.x5, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) := by
  unfold MEMORY_BYTES at hMhi
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, symRun_reloc trSKSym rfl hK.s s hpc ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligs, trSKSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_pc, trSKSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · exact (congrArg (· + 1#64) h.r22).trans e4

/-- Arguments of the search. -/
theorem trTK_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + 0x78#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 F + 128#64 ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  refine ⟨_, symRun_reloc trTKSym rfl hK.t s hpc (by simp [Result.obligs, trTKSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [trTKSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_getReg, trTKSym.res, RegFile.get, E.eval, BinOp.eval, h.r2]
  · exact h.r18
  · exact h.r9

end

/-- What holds when the loop starts; `s` is the state there, `F` the stack pointer. -/
structure TreeCtxK (s : MachineState) (F l tree H M : Nat) (seed : BitVec 128) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : 0xdd30a0 ≤ F
  Fhi : F ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed

/-- Memory that the leaf loop writes: buffers, staging area and the frames of the routines it calls. -/
def treeWK (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x70000, 0x87400), (F - 160, F)]

/-- Before leaf `i`; `xs` are the leaves that are done. -/
structure LeavesInvK (F l tree H M : Nat) (pr op : Word) (s : MachineState) (i : Nat) (xs : List (List Node × Active)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  mem : MemEqOutside (treeWK F) s t
  len : xs.length = i
  nodes : ∀ j < i, staged t j (xs.getD j ([], [])).1 ∧ ∀ x ∈ (xs.getD j ([], [])).1, InChain x

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) [hK : TreeK image T] {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
  (C : TreeCtxK s F l tree H M seed)
include C

/-- What the context says stays true in the loop. -/
theorem TreeCtxK.still {t : MachineState} (hm : MemEqOutside (treeWK F) s t) : MetaR t M l ∧ SkSeedInMem t seed := by
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ F ≤ a.toNat) → t.getMem a = s.getMem a :=
    fun a ha => hm a (by simp only [treeWK]; rngs; omega)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2

include hT hK

theorem getLeafK (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInvK F l tree H M pr op s i xs t) (hpc : t.pc = T.ht_tree + 0x3c#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (htLeafM l tree i co false) 58012 (fun u a c => u.pc = T.ht_tree + 0x60#64 ∧ staged u i a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*i, 0x70000 + 96*i+96), (F - 160, F)] t u ∧
      (∀ x ∈ a.1, InChain x) ∧ Cost c 74012 (htL l * (htW l - 1))) := by
  have S1 := (C.still I.mem).1
  have hN := htN_bd C.hl
  obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trFK_spec hT t hpc
  have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
    ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
  have M3 : ∀ a, t2.getMem a = t.getMem a := m2
  have R3 : RegsPreserved [.x13] t t2 := r2
  obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trHK_spec hT t2 p2 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 C.Mhi
  obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step hK.c1 t4 p4
  have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
  have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
  have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
  have run := htLeaf_layout hT t5 p5 l tree i co cb C.hl route hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
    ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
    ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
    ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
  refine steps_run ((a2.trans a4).trans a5) (run.conseq (m₂ := 58000) le_rfl ?_) (by omega)
  rintro u a c ⟨⟨q1, q2, q3⟩, q4, q5, _, q7⟩ _
  refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5,
    cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
  rw [q3 b, M5]
  rwa [stk, sp5]

/-- Leaf `i`, from `li a3,0` to the next round. -/
theorem leaf_stepK (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (List Node × Active)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInvK F l tree H M pr op s i xs t) (hpc : t.pc = T.ht_tree + 0x3c#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (htLeafM l tree i co false) 58038 (fun u a c => u.pc = T.ht_tree + (if i + 1 < htN l then 0x10#64 else 0x6c#64) ∧
      LeavesInvK F l tree H M pr op s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 74038 (htL l * (htW l - 1) + 1)) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  refine (SimRun.then_steps_var (M := 26) (getLeafK hT C route co cb hcb i xs t hi I hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, c1⟩ _
  have mem1 : MemEqOutside (treeWK F) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeWK] at hb; rngs at hb ⊢
    omega
  obtain ⟨t5, a5, p5, r5, m5, z22⟩ := trSK_spec hT t1 p1 (I.regs.keep r1 (by decide))
    (C.still mem1).1 C.M8 C.Mhi (by omega) hN
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    r1.trans r5 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000+96*i, 0x70000+96*i+96), (F - 160, F)] t t5 :=
    fun b hb => (m5 b).trans (m1 b hb)
  have hlen := I.len
  refine ⟨3, 3, t5, by decide, a5, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      fun b hb => (m5 b).trans (mem1 b hb), by simp [hlen], fun j hj => ?_⟩
    rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j h
      refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
      have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
      have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
      have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
      refine (mem k hk).of_memEqOutside M5 ?_ ?_ ?_ <;> rngs <;> natw <;> simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16] <;> omega
    · obtain rfl : j = i := by omega
      refine ⟨⟨v1.1, fun k hk => ?_⟩, lt1⟩
      obtain ⟨e0, e8, e16⟩ := v1.2 k hk
      exact ⟨(m5 _).trans e0, (m5 _).trans e8, (m5 _).trans e16⟩
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs
    omega

theorem group_headK (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInvK F l tree H M pr op s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x10#64) :
    SimRun image t (coefsM seed l tree g) 210022 (fun u co c => u.pc = T.ht_tree + 0x3c#64 ∧ LeavesInvK F l tree H M pr op s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 210022 13) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- the invariant only needs registers and untouched memory
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u → LeavesInvK F l tree H M pr op s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), fun b hb => ?_, I.len, fun j hj => ?_⟩
    · have hb'' := hb
      simp only [treeWK] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j hj
      refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
      obtain ⟨e0, e8, e16⟩ := mem k hk
      have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
      have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
      have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega) (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trAK_spec hT t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trBK_spec hT t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trCK_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.M8 C.Mhi x23
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hK.c0 t3 p3
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
  have I4 := keepI t4 R4 (fun b _ => M4 b)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
  have run := coefs_spec hT.field t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
    ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (C.still I4.mem).2 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
    ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
  refine steps_run (((a1.trans a2).trans a3).trans a4) (run.conseq (m₂ := 210000) le_rfl ?_) (by decide)
  rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
  refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
    ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
  rw [q3 b, M4]
  rngs at hb ⊢
  rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]
  omega

/-- One group of up to twelve leaves. -/
theorem group_stepK (route : FullRoute image T l) (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInvK F l tree H M pr op s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x10#64) :
    SimRun image t (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co false) (grpLeaves l g) 0) 906514 (fun u ys c =>
      u.pc = T.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x10#64 else 0x6c#64) ∧ LeavesInvK F l tree H M pr op s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c 1098550 (12 * (htL l * (htW l - 1) + 1) + 13)) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 12 * 58041) (group_headK hT C g xs t hg I hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := seqM_run (image := image) (f := fun j => htLeafM l tree (12 * g + j) co false) (n := grpLeaves l g) (m := 58041) (K := 74044) (B := htL l * (htW l - 1) + 1)
    (I := fun j ys u => u.pc = T.ht_tree + (if j < grpLeaves l g then 0x3c#64 else if 12 * g + j < htN l then 0x10#64 else 0x6c#64) ∧
      LeavesInvK F l tree H M pr op s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves l g * 58041 ≤ 12 * 58041 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * 74044 ≤ 12 * 74044 := Nat.mul_le_mul_right _ (by omega)
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 1) ≤ 12 * (htL l * (htW l - 1) + 1) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (SimRun.then_steps_var (M := 3) (leaf_stepK hT C route co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trAK_spec hT v e1 e2.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      exact ⟨e2.regs.keep b3 (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
        e2.len, fun j hj => ⟨⟨(e2.nodes j hj).1.1, fun k hk => nk ((e2.nodes j hj).1.2 k hk)⟩, (e2.nodes j hj).2⟩⟩
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩

theorem leaves_runK (route : FullRoute image T l) (t : MachineState) (I : LeavesInvK F l tree H M pr op s 0 [] t) (hpc : t.pc = T.ht_tree + 0x10#64) :
    SimRun image t (htLeavesM seed l tree none) (nGrps l * 906514) (fun u xs c => u.pc = T.ht_tree + 0x6c#64 ∧
      (∃ ys, LeavesInvK F l tree H M pr op s (htN l) ys u ∧ xs.1 = ys.map Prod.fst) ∧ Cost c (nGrps l * 1098550) (nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13))) := by
  let collect := fun gs : List (List (List Node × Active)) => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)
  have e : htLeavesM seed l tree none = collect <$> seqM (fun g => coefsM seed l tree g >>= fun co =>
      seqM (fun j => htLeafM l tree (12 * g + j) co false) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have loop := seqM_run (image := image) (n := nGrps l) (m := 906514) (K := 1098550) (B := 12 * (htL l * (htW l - 1) + 1) + 13)
    (f := fun g => coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co false) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = T.ht_tree + (if 12 * g < htN l then 0x10#64 else 0x6c#64) ∧ LeavesInvK F l tree H M pr op s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map collect).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, ⟨_, q2, rfl⟩, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_stepK hT C route g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]
      by_cases h : 12 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]
      exact e2

end

/-- All of the tree code of key generation, from the loop head to the word behind the call of the search. -/
theorem tree_runK {image : Image} {T : TreeEnt} (hT : TreeAt image T) [hK : TreeK image T] (hMs : MsSpec3 image T.ms_search) {s : MachineState} {F l tree H M : Nat} {pr op tab : Word}
    {seed : BitVec 128} (C : TreeCtxK s F l tree H M seed) (hl3 : l = 3) (htr : tree < 2 ^ 64)
    (hpc : s.pc = T.ht_tree + 0x10#64) (hR : TreeRegs s F l tree H M pr op 0) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F ≤ tab.toNat)
    (hthi : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES) (htF : tab = BitVec.ofNat 64 F + 128#64) :
    SimRun image s (htTreeS searchP seed l tree) (trCyc l + msCyc l + trBl l) (fun t r c =>
      t.pc = T.ht_tree + 0x7c#64 ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 H) (htShape l) p) := by
  have tip : tip0 l = 412 := by rw [hl3]; rfl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have I1 : LeavesInvK F l tree H M pr op s 0 [] s := ⟨hR, fun _ _ => rfl, rfl, fun j hj => absurd hj (by omega)⟩
  unfold htTreeS
  refine steps_run (m := nGrps l * 906514 + (4 + (msCyc l + (htShape l).hard + 0))) (Steps.refl s) ?_ (by unfold trCyc trBl; rw [if_pos hl3]; omega)
  refine VfCommonHelpers.SimRun.bind_flat (leaves_runK hT C (fun u hp _ => directEntry hT.ht_leaf_c3 u hp 3) s I1 hpc) ?_
  rintro t2 lv c2 ⟨p2, ⟨xs, I2, hnds⟩, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trTK_spec hT t2 p2 I2.regs
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hK.c3 t3 p3
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
  have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  have ends : EndsAt t4 l lv.1 := by
    have HN : ∀ i < htN l, staged t2 i (lv.1.getD i []) ∧ ∀ x ∈ lv.1.getD i [], InChain x := by
      intro i hi
      rw [hnds, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
      have h := I2.nodes i hi
      rw [List.getD_eq_getElem _ _ (by omega)] at h
      exact h
    refine ⟨by rw [hnds, List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
    obtain ⟨a,b,c⟩ := (HN i hi).1.2 j hj
    exact ⟨(M4 _).trans a, (M4 _).trans b, (M4 _).trans c⟩
  have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
  have htab4 : MsTabAt t4 tab l := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4, I2.mem _ (by
      simp only [treeWK]; rngs; rw [hn]
      omega)]
    exact htab i hi
  have heap : BitVec.ofNat 64 H = ADDR_L3_HEAP ∨ BitVec.ofNat 64 H = ADDR_HT_HEAP := by
    rcases hH with h | h <;> rw [h] <;> decide
  have search : MsSpec3 image T.ms_search := hMs
  have run := show SimRun image t4 (searchP (htCtx l tree lv.1) (htShape l) (htHeight l)) (msCyc l + (htShape l).hard)
      (fun u top c => Ret t4 u callerClob [(0x1000, 0x1060), ((BitVec.ofNat 64 H).toNat + 64, (BitVec.ofNat 64 H).toNat + 64 * tip0 l),
        (MS_STATE, MS_TAB_END), stk t4 144] ∧ Cost c (msCyc l) (htShape l).hard ∧
        match top with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 H) (htShape l) p) from by
    subst l
    exact search t4 tree lv.1 tab (BitVec.ofNat 64 H) p4 htr htab4 ht8 (by rw [sp4n]; omega) hthi heap ends
      ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩
      ((k4 _ (by decide)).trans (x10.trans htF.symm)) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
  refine steps_run (m := msCyc l + (htShape l).hard + 0) (a3.trans a4) ?_ (by omega)
  have run' := run.map (fun t => (⟨t⟩ : TreeOut))
  rw [map_eq_bind_pure_comp] at run'
  refine (SimRun.then_steps_var (M := 0) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  refine ⟨0, 0, t5, le_rfl, Steps.refl t5, by rw [p5, ra4, BitVec.add_assoc]; rfl, ?_, ?_⟩
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_
    · unfold trCyc; omega
    · unfold trBl; rw [if_pos hl3]; omega
  · cases top with
    | none => exact q5
    | some p => exact q5

end ShrincsGolfCandidate.S2769.Machine.TreeT

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- The tree code of key generation at `pc`: entered at its loop head (`pc + 0x10`) with the layer, tree, heap and metadata row in
`s0`, `s1`, `s2`, `s5`, leaf number zero in `s6` and the search table at `sp + 128`; it stages all folded ends, runs the search once
and arrives behind the call of the search. -/
def HtTreeSpecK (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree : Nat) (heap m tab : Word), s.pc = pc + 0x10#64 → l = 3 → tree < 2 ^ 64 →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    StackMS s 272 →
    s.getReg .x8 = BitVec.ofNat 64 l → s.getReg .x9 = BitVec.ofNat 64 tree → s.getReg .x18 = heap → s.getReg .x21 = m →
    s.getReg .x22 = 0#64 → tab = s.getReg .x2 + 128#64 →
    SimRun image s (htTreeS searchP seed l tree) (trCyc l + msCyc l + trBl l) (fun t r c =>
      t.pc = pc + 0x7c#64 ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p)

/-- The tree code of key generation: all leaves of the top tree and its matched nodes. -/
theorem htTreeK_spec {image : Image} {E : TreeEnt} (hT : TreeAt image E) [hK : TreeT.TreeK image E] (hMs : MsSpec3 image E.ms_search) : HtTreeSpecK image E.ht_tree := by
  intro s seed l tree heap m tab hpc hl3 htr hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp h8 h9 h18 h21 h22 htsp
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  simp only [MS_TAB_END] at hslo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F := ⟨_, rfl⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 F := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have C : TreeT.TreeCtxK s F l tree heap.toNat m.toNat seed := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed⟩
    · rcases hheap with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
  have hR : TreeT.TreeRegs s F l tree heap.toNat m.toNat (s.getReg .x19) (s.getReg .x20) 0 :=
    ⟨hx2, h8, h9, h18.trans hHe.symm, rfl, rfl, h21.trans hMe.symm, h22⟩
  refine (TreeT.tree_runK hT hMs C hl3 htr hpc hR htab ht8 (by omega) hthi (by rw [htsp, hx2])).conseq le_rfl ?_
  rintro t r c ⟨h1, h2, h3⟩ _
  rw [hHe] at h3
  exact ⟨h1, h2, h3⟩

/-- The leaf loop in the keygen image. -/
instance treeK_KG : TreeT.TreeK keygenImage entKG := ⟨
  (by
    have h := codeAt_KG_ht_tree.piece 4 3 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_tree.piece 7 2 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_tree.piece 9 5 (by decide +kernel)
    exact h),
  ⟨0xc69ff0ef#32, _, codeAt_KG_ht_tree.piece 14 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_tree.piece 15 1 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_tree.piece 16 7 (by decide +kernel)
    exact h),
  ⟨0xdf1ff0ef#32, _, codeAt_KG_ht_tree.piece 23 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_KG_ht_tree.piece 24 3 (by decide +kernel)
    exact h),
  (by
    have h := codeAt_KG_ht_tree.piece 27 3 (by decide +kernel)
    exact h),
  ⟨0xff5fe0ef#32, _, codeAt_KG_ht_tree.piece 30 1 (by decide +kernel), rfl, by decide⟩⟩

end ShrincsGolfCandidate.S2769.Machine

end E1TreeAllK
