import ShrincsGolfCandidate.Cubic3S.Machine.LeafOps

/-!
# `Cubic3S` Shared `run_chain` Subroutine (`RunChain.lean`)

Exact `SimRun` specification for `run_chain` (`47` insns, word-for-word identical across
`keygenImage`, `verifyImage`, and `signImage`), covering WOTS chains (`thr = 1`),
`SdT2` leaf guards (`thr = 1`), and FTS edge guards (`thr = 0`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.RunChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps

/-- Generic ideal chain computation matching `run_chain` (`st < thr → step1NodeOf`, else `chainNodeOf`). -/
def chainComp (w0Base tree thr : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, x => pure x
  | st, k + 1, x => do
    let q := mkQuery 1 (by decide) fun j =>
      match j with
      | 0 => BitVec.ofNat 64 (w0Base + st * 2 ^ 32 + nodeHiBit x * 2 ^ 40)
      | 1 => BitVec.ofNat 64 tree
      | 2 => nodeLo0 x
      | 3 => nodeLo1 x
      | _ => 0
    let a ← HashSpec.query q
    let x' := if st < thr then step1NodeOf a else chainNodeOf a
    chainComp w0Base tree thr (st + 1) k x'

private def rcBlk0    : List (BitVec 32) := (runChainCode.drop 0).take 1
private def rcBlkPro  : List (BitVec 32) := (runChainCode.drop 1).take 10
private def rcBlkPre  : List (BitVec 32) := (runChainCode.drop 11).take 12
private def rcBlkPost : List (BitVec 32) := (runChainCode.drop 24).take 4
private def rcBlkCh   : List (BitVec 32) := (runChainCode.drop 28).take 8
private def rcBlkS1   : List (BitVec 32) := (runChainCode.drop 36).take 7
private def rcBlkNext : List (BitVec 32) := (runChainCode.drop 43).take 3

set_option maxRecDepth 100000 in shrincs_block rcSym0    := symRun {} rcBlk0    0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block rcSymPro  := symRun {} rcBlkPro  0x1000#64 14
set_option maxRecDepth 100000 in shrincs_block rcSymPre  := symRun {} rcBlkPre  0x1000#64 16
set_option maxRecDepth 100000 in shrincs_block rcSymPost := symRun {} rcBlkPost 0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block rcSymCh   := symRun {} rcBlkCh   0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block rcSymS1   := symRun {} rcBlkS1   0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block rcSymNext := symRun {} rcBlkNext 0x1000#64 6

private theorem rcIndep0    : allPcIndep rcBlk0    = true := rfl
private theorem rcIndepPro  : allPcIndep rcBlkPro  = true := rfl
private theorem rcIndepPre  : allPcIndep rcBlkPre  = true := rfl
private theorem rcIndepPost : allPcIndep rcBlkPost = true := rfl
private theorem rcIndepCh   : allPcIndep rcBlkCh   = true := rfl
private theorem rcIndepS1   : allPcIndep rcBlkS1   = true := rfl
private theorem rcIndepNext : allPcIndep rcBlkNext = true := rfl

def runChainClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

private theorem rcPres0    : regFilePreserved runChainClob rcSym0.res.st.regs    = true := rfl
private theorem rcPresPro  : regFilePreserved runChainClob rcSymPro.res.st.regs  = true := rfl
private theorem rcPresPre  : regFilePreserved runChainClob rcSymPre.res.st.regs  = true := rfl
private theorem rcPresPost : regFilePreserved runChainClob rcSymPost.res.st.regs = true := rfl
private theorem rcPresCh   : regFilePreserved runChainClob rcSymCh.res.st.regs   = true := rfl
private theorem rcPresS1   : regFilePreserved runChainClob rcSymS1.res.st.regs   = true := rfl
private theorem rcPresNext : regFilePreserved runChainClob rcSymNext.res.st.regs = true := rfl

private theorem rcMemNil0    : rcSym0.res.st.mem    = [] := rfl
private theorem rcMemNilPost : rcSymPost.res.st.mem = [] := rfl
private theorem rcMemNilCh   : rcSymCh.res.st.mem   = [] := rfl
private theorem rcMemNilS1   : rcSymS1.res.st.mem   = [] := rfl
private theorem rcMemNilNext : rcSymNext.res.st.mem = [] := rfl

private theorem runChain_loop {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (w0Base tree thr : Nat) (hw0 : w0Base < 2 ^ 32) (hthr : thr < 2 ^ 64)
    (k : Nat) (hk : 1 ≤ k) :
    ∀ (st : Nat) (hst : st + k < 256) (x : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x6 = ADDR_HBUF →
      s.getReg .x17 = BitVec.ofNat 64 thr →
      s.getReg .x28 = BitVec.ofNat 64 w0Base →
      s.getReg .x29 = BitVec.ofNat 64 st →
      s.getReg .x30 = BitVec.ofNat 64 k →
      s.getReg .x14 = nodeLo0 x →
      s.getReg .x15 = nodeLo1 x →
      s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit x) →
      s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree →
      s.getMem (ADDR_HBUF + 32#64) = 0#64 →
      s.getMem (ADDR_HBUF + 40#64) = 0#64 →
      s.getMem (ADDR_HBUF + 48#64) = 0#64 →
      s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SimRun image s (chainComp w0Base tree thr st k x) (28 * k)
        (fun t y c =>
          t.pc = base + BitVec.ofNat 64 (4 * 46) ∧
          t.getReg .x14 = nodeLo0 y ∧
          t.getReg .x15 = nodeLo1 y ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit y) ∧
          RegsPreserved runChainClob s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 28 * k ∧
          c.cycles ≤ (30 + ORACLE_QUERY_RISCV_CYCLES) * k ∧
          c.blocks = k ∧
          c.calls = k) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    intro st hst x s hpc hu6 hu17 hu28 hu29 hu30 hx0 hx1 hx2 hm8 hm32 hm40 hm48 hm56
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) rcBlkPre :=
      CodeAt.sub hcode 11 12 (by decide)
    have hoblPre : rcSymPre.res.obligs s := by
      simp only [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu6, ADDR_HBUF, accessValid, rangeValid, MEMORY_BYTES]
      decide
    have hstPre := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
    set s1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 23) := by
      simp only [hs1, SymState.toState_pc, rcSymPre.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) (BitVec.ofNat 64 (4 * 12))
    have hregsPre : RegsPreserved runChainClob s s1 := SymState.regsPreserved rcPresPre s _
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
    have hmemPre : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s1 := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      have hdisj := had (0x1000, 0x1040) (by simp)
      simp only [rcSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval, hu6, ADDR_HBUF]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    have hf_ec : fetch image s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hcode 23 0x00000073#32 (by decide) s1 hs1pc, decode_ecall]
    have hs1_5 : s1.getReg .x5 = 0#64 := by simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval]
    have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, hu6, ADDR_HBUF]
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval]
    have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hhb : nodeHiBit x < 2 := by unfold nodeHiBit; split_ifs <;> omega
    have hw0eq : (BitVec.ofNat 64 w0Base ||| (BitVec.ofNat 64 st <<< 32)) |||
        (BitVec.ofNat 64 (nodeHiBit x) <<< 40) =
        BitVec.ofNat 64 (w0Base + st * 2 ^ 32 + nodeHiBit x * 2 ^ 40) := by
      rw [bv_or_shift_eq_add hw0 (by decide) (by omega)]
      rw [bv_or_shift_eq_add (by omega : w0Base + st * 2 ^ 32 < 2 ^ 40) (by decide) (by omega)]
    set q := mkQuery 1 (by decide) fun j =>
      match j with
      | 0 => BitVec.ofNat 64 (w0Base + st * 2 ^ 32 + nodeHiBit x * 2 ^ 40)
      | 1 => BitVec.ofNat 64 tree
      | 2 => nodeLo0 x
      | 3 => nodeLo1 x
      | _ => 0
    have hs1_mem : ∀ off : Word, off ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
        s1.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := by
      intro off hoff
      simp only [hs1, rcSymPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, hu6, ADDR_HBUF]
      rcases List.mem_cons.mp hoff with rfl | h1
      · repeat rw [if_neg (by decide)]
      rcases List.mem_cons.mp h1 with rfl | h2
      · repeat rw [if_neg (by decide)]
      rcases List.mem_cons.mp h2 with rfl | h3
      · repeat rw [if_neg (by decide)]
      rcases List.mem_cons.mp h3 with rfl | h4
      · repeat rw [if_neg (by decide)]
      simp only [List.mem_singleton] at h4; subst h4
      repeat rw [if_neg (by decide)]
    have hq : hashInput s1 = q := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 (by decide) hs1_10 hs1_11 (by decide) (by decide)]
      apply mkQuery_congr; intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hs1, rcSymPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hu6, hu28, hu29, hx2, ADDR_HBUF,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 0) = 0x1000#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        simp only [show (32#64 : Word).toNat % 64 = 32 from rfl, show (40#64 : Word).toNat % 64 = 40 from rfl]
        exact hw0eq
      · exact (hs1_mem 8#64 (by simp)).trans hm8
      · simp only [hs1, rcSymPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval,
          hu6, hx0, ADDR_HBUF,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64) from rfl,
          show (0x1000#64 + 24#64 = 0x1018#64) from rfl, ite_true]
        repeat first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (by decide)]
      · simp only [hs1, rcSymPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval,
          hu6, hx1, ADDR_HBUF,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64) from rfl, ite_true]
      · exact (hs1_mem 32#64 (by simp)).trans hm32
      · exact (hs1_mem 40#64 (by simp)).trans hm40
      · exact (hs1_mem 48#64 (by simp)).trans hm48
      · exact (hs1_mem 56#64 (by simp)).trans hm56
    have hstep_head : SimRun image s (HashSpec.query q) 13
        (fun u a c => u = writeHash s1 a ∧ c = ⟨13, 12 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
      refine (SimRun.steps_then hstPre (SimRun.of_hash hf_ec hs1_5 hhv hq)).conseq (by decide) ?_
      rintro u a c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
      exact ⟨rfl, rfl⟩
    change SimRun image s (HashSpec.query q >>= fun a =>
      chainComp w0Base tree thr (st + 1) k' (if st < thr then step1NodeOf a else chainNodeOf a))
      (28 * (k' + 1)) _
    have hbind := hstep_head.bind
      (ideal₂ := fun a => chainComp w0Base tree thr (st + 1) k' (if st < thr then step1NodeOf a else chainNodeOf a))
      (m₂ := 15 + 28 * k')
      (P₂ := fun s2 a _ t y c =>
        t.pc = base + BitVec.ofNat 64 (4 * 46) ∧
        t.getReg .x14 = nodeLo0 y ∧
        t.getReg .x15 = nodeLo1 y ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit y) ∧
        RegsPreserved runChainClob s2 t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 t ∧
        c.steps ≤ 15 + 28 * k' ∧
        c.cycles ≤ 18 + (30 + ORACLE_QUERY_RISCV_CYCLES) * k' ∧
        c.blocks = k' ∧
        c.calls = k')
      fun s2 a _ ⟨hs2_eq, _⟩ _ => by
      subst hs2_eq
      have hs2pc : (writeHash s1 a).pc = base + BitVec.ofNat 64 (4 * 24) := by
        change s1.pc + 4#64 = _; rw [hs1pc, BitVec.add_assoc]; rfl
      have hwh := writeHash_getMem_eq s1 a
      rw [hs1_12] at hwh
      have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) rcBlkPost :=
        CodeAt.sub hcode 24 4 (by decide)
      have hoblPost : rcSymPost.res.obligs (writeHash s1 a) := by
        simp only [Result.obligs, rcSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          writeHash_getReg, hs1_12, ADDR_HOUT, accessValid, rangeValid, MEMORY_BYTES]
        decide
      have hstPost := symRun_reloc rcSymPost rcIndepPost hsubPost (writeHash s1 a) hs2pc hoblPost
      set s3 := rcSymPost.res.st.toState (writeHash s1 a)
        (rcSymPost.res.pc.eval (writeHash s1 a) + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64)) with hs3
      have hregsPost : RegsPreserved runChainClob (writeHash s1 a) s3 := SymState.regsPreserved rcPresPost _ _
      have hmemPost : ∀ addr, s3.getMem addr = (writeHash s1 a).getMem addr := SymState.memEq_of_nil rcMemNilPost _ _
      have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 st := by
        simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, hu29]
      have hs1_17 : s1.getReg .x17 = BitVec.ofNat 64 thr := by rw [hregsPre .x17 (by decide), hu17]
      have hs1_6 : s1.getReg .x6 = ADDR_HBUF := by
        simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, hu6]
      have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 w0Base := by
        simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, hu28]
      have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (k' + 1) := by
        simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, hu30]
      have hs3_14 : s3.getReg .x14 = a.extractLsb' 0 64 := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval,
          writeHash_getReg, hs1_12, hwh.1]
      have hs3_5 : s3.getReg .x5 = a.extractLsb' 64 64 := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval,
          writeHash_getReg, hs1_12, hwh.2.1]
      have hs3_7 : s3.getReg .x7 = a.extractLsb' 128 64 := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval,
          writeHash_getReg, hs1_12, hwh.2.2.1]
      have hs3_6 : s3.getReg .x6 = ADDR_HBUF := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, writeHash_getReg, hs1_6]
      have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 w0Base := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, writeHash_getReg, hs1_28]
      have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 st := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, writeHash_getReg, hs1_29]
      have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (k' + 1) := by
        simp only [hs3, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, writeHash_getReg, hs1_30]
      have hlt_iff : decide ((BitVec.ofNat 64 st).toNat < (BitVec.ofNat 64 thr).toNat) = decide (st < thr) := by
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hthr]
      have hred : ∃ s4 : MachineState, ∃ kRed cRed,
          kRed ≤ 8 ∧ cRed ≤ 11 ∧
          Steps image s3 kRed cRed s4 ∧
          s4.pc = base + BitVec.ofNat 64 (4 * 43) ∧
          s4.getReg .x14 = nodeLo0 (if st < thr then step1NodeOf a else chainNodeOf a) ∧
          s4.getReg .x15 = nodeLo1 (if st < thr then step1NodeOf a else chainNodeOf a) ∧
          s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (if st < thr then step1NodeOf a else chainNodeOf a)) ∧
          s4.getReg .x6 = ADDR_HBUF ∧
          s4.getReg .x28 = BitVec.ofNat 64 w0Base ∧
          s4.getReg .x29 = BitVec.ofNat 64 st ∧
          s4.getReg .x30 = BitVec.ofNat 64 (k' + 1) ∧
          RegsPreserved runChainClob s3 s4 ∧
          (∀ addr, s4.getMem addr = s3.getMem addr) := by
        by_cases hlt : st < thr
        · have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 36) := by
            simp only [hs3, SymState.toState_pc, rcSymPost.res, E.eval, CmpOp.eval, BitVec.ult,
              writeHash_getReg, hs1_29, hs1_17, hlt_iff, hlt, decide_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) (BitVec.ofNat 64 (4 * 12))
          have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) rcBlkS1 :=
            CodeAt.sub hcode 36 7 (by decide)
          have hstS1 := symRun_reloc rcSymS1 rcIndepS1 hsubS1 s3 hs3pc trivial
          set s4 := rcSymS1.res.st.toState s3
            (rcSymS1.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64)) with hs4
          obtain ⟨e0, e1, e2⟩ := step1NodeOf_regs a
          refine ⟨s4, 7, 10, by decide, by decide, hstS1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            SymState.regsPreserved rcPresS1 s3 _, SymState.memEq_of_nil rcMemNilS1 s3 _⟩
          · simp only [hs4, SymState.toState_pc, rcSymS1.res, E.eval]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) (BitVec.ofNat 64 (4 * 7))
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, hs3_14, hlt, ↓reduceIte, e0]
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, BinOp.eval,
              hs3_5, hs3_7, hlt, ↓reduceIte, e1]
            rw [BitVec.or_comm]; rfl
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, BinOp.eval,
              hs3_7, hlt, ↓reduceIte, e2]; rfl
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, hs3_6]
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, hs3_28]
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, hs3_29]
          · simp only [hs4, SymState.toState_getReg, rcSymS1.res, RegFile.get, E.eval, hs3_30]
        · have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 28) := by
            simp only [hs3, SymState.toState_pc, rcSymPost.res, E.eval, CmpOp.eval, BitVec.ult,
              writeHash_getReg, hs1_29, hs1_17, hlt_iff, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) (BitVec.ofNat 64 (4 * 4))
          have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkCh :=
            CodeAt.sub hcode 28 8 (by decide)
          have hstCh := symRun_reloc rcSymCh rcIndepCh hsubCh s3 hs3pc trivial
          set s4 := rcSymCh.res.st.toState s3
            (rcSymCh.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64)) with hs4
          obtain ⟨e0, e1, e2⟩ := chainNodeOf_regs a
          refine ⟨s4, 8, 11, by decide, by decide, hstCh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            SymState.regsPreserved rcPresCh s3 _, SymState.memEq_of_nil rcMemNilCh s3 _⟩
          · simp only [hs4, SymState.toState_pc, rcSymCh.res, E.eval]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) (BitVec.ofNat 64 (4 * 15))
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, hs3_14, hlt, ↓reduceIte, e0]
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, BinOp.eval,
              hs3_5, hs3_7, hlt, ↓reduceIte, e1]
            rw [BitVec.or_comm]; rfl
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, BinOp.eval,
              hs3_7, hlt, ↓reduceIte, e2]; rfl
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, hs3_6]
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, hs3_28]
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, hs3_29]
          · simp only [hs4, SymState.toState_getReg, rcSymCh.res, RegFile.get, E.eval, hs3_30]
      obtain ⟨s4, kRed, cRed, hkRed, hcRed, hstRed, hs4pc, hs4_14, hs4_15, hs4_16,
        hs4_6, hs4_28, hs4_29, hs4_30, hregsRed, hmemRed⟩ := hred
      have hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) rcBlkNext :=
        CodeAt.sub hcode 43 3 (by decide)
      have hstNext := symRun_reloc rcSymNext rcIndepNext hsubNext s4 hs4pc trivial
      set s5 := rcSymNext.res.st.toState s4
        (rcSymNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64)) with hs5
      have hregsNext : RegsPreserved runChainClob s4 s5 := SymState.regsPreserved rcPresNext s4 _
      have hmemNext : ∀ addr, s5.getMem addr = s4.getMem addr := SymState.memEq_of_nil rcMemNilNext s4 _
      have hstTail := (hstPost.trans hstRed).trans hstNext
      have hregsTail : RegsPreserved runChainClob (writeHash s1 a) s5 :=
        (hregsPost.trans hregsRed (fun _ h => h) (fun _ h => h)).trans hregsNext (fun _ h => h) (fun _ h => h)
      have hmemTail : ∀ addr, s5.getMem addr = (writeHash s1 a).getMem addr := fun addr =>
        (hmemNext addr).trans ((hmemRed addr).trans (hmemPost addr))
      have hdec : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' :=
        bv_ofNat_add_neg1 (by omega)
      have hinc : BitVec.ofNat 64 st + 1#64 = BitVec.ofNat 64 (st + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      cases k' with
      | zero =>
        have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 46) := by
          simp only [hs5, SymState.toState_pc, rcSymNext.res, E.eval, CmpOp.eval, BinOp.eval,
            hs4_30, hdec]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) (BitVec.ofNat 64 (4 * 3))
        refine (SimRun.of_steps_val (if st < thr then step1NodeOf a else chainNodeOf a) hstTail).conseq
          (by change 4 + kRed + 3 ≤ 15 + 28 * 0; omega) ?_
        rintro t y c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hs5pc,
          by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_14],
          by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_15],
          by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_16],
          hregsTail, fun addr _ => hmemTail addr,
          by change 4 + kRed + 3 ≤ _; omega, by change 4 + cRed + 3 ≤ _; omega, rfl, rfl⟩
      | succ k'' =>
        have hne0 : (BitVec.ofNat 64 (k'' + 1) != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
        have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 11) := by
          simp only [hs5, SymState.toState_pc, rcSymNext.res, E.eval, CmpOp.eval, BinOp.eval,
            hs4_30, hdec, hne0, ↓reduceIte]
          simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0xffffffffffffff80#64
        have hm_keep : ∀ off : Word, off ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
            s5.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := by
          intro off hoff
          rw [hmemTail]
          have hdisj : (ADDR_HBUF + off).toNat < 0x1200 := by
            rcases List.mem_cons.mp hoff with rfl | h1
            · decide
            rcases List.mem_cons.mp h1 with rfl | h2
            · decide
            rcases List.mem_cons.mp h2 with rfl | h3
            · decide
            rcases List.mem_cons.mp h3 with rfl | h4
            · decide
            simp only [List.mem_singleton] at h4; subst h4; decide
          rw [writeHash_getMem_ne s1 a (ADDR_HBUF + off)
            (by rw [hs1_12]; exact hne _ _ (by rw [show ADDR_HOUT.toNat = 0x1200 from rfl]; omega))
            (by rw [hs1_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 8#64).toNat = 0x1208 from rfl]; omega))
            (by rw [hs1_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 16#64).toNat = 0x1210 from rfl]; omega))
            (by rw [hs1_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 24#64).toNat = 0x1218 from rfl]; omega))]
          exact hs1_mem off hoff
        have hrec := ih (by omega) (st + 1) (by omega)
          (if st < thr then step1NodeOf a else chainNodeOf a) s5 hs5pc
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_6])
          (by rw [hregsTail .x17 (by decide), writeHash_getReg, hs1_17])
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_28])
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, BinOp.eval, hs4_29, hinc])
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, BinOp.eval, hs4_30, hdec])
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_14])
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_15])
          (by simp only [hs5, SymState.toState_getReg, rcSymNext.res, RegFile.get, E.eval, hs4_16])
          ((hm_keep 8#64 (by simp)).trans hm8)
          ((hm_keep 32#64 (by simp)).trans hm32)
          ((hm_keep 40#64 (by simp)).trans hm40)
          ((hm_keep 48#64 (by simp)).trans hm48)
          ((hm_keep 56#64 (by simp)).trans hm56)
        refine (SimRun.steps_then hstTail hrec).conseq
          (by change 4 + kRed + 3 + 28 * (k'' + 1) ≤ 15 + 28 * (k'' + 1); omega) ?_
        rintro t y c ⟨c', ⟨htpc, ht14, ht15, ht16, htregs, htmem, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
        refine ⟨htpc, ht14, ht15, ht16,
          hregsTail.trans htregs (fun _ h => h) (fun _ h => h),
          fun addr had => (htmem addr had).trans (hmemTail addr),
          by change 4 + kRed + 3 + c'.steps ≤ _; omega,
          by change 4 + cRed + 3 + c'.cycles ≤ _; omega,
          by simp only [ExecCost.add, hblk']; omega,
          by simp only [ExecCost.add, hcal']; omega⟩
    refine hbind.conseq (by omega) ?_
    rintro t y c ⟨s2, a, c1, c2, ⟨rfl, rfl⟩, _,
      ⟨htpc, ht14, ht15, ht16, htregs, htmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, ?_, ?_,
      by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, Nat.mul_succ]; omega,
      by simp only [ExecCost.add, hblk2]; omega,
      by simp only [ExecCost.add, hcal2]; omega⟩
    · exact hregsPre.trans ((writeHash_regsPreserved runChainClob s1 a).trans htregs
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    · intro addr had
      have hdisj := had (0x1200, 0x1220) (by simp)
      have hwne : (writeHash s1 a).getMem addr = s1.getMem addr :=
        writeHash_getMem_ne s1 a addr
          (by rw [hs1_12]; exact hne _ _ (by rw [show ADDR_HOUT.toNat = 0x1200 from rfl]; omega))
          (by rw [hs1_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 8#64).toNat = 0x1208 from rfl]; omega))
          (by rw [hs1_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 16#64).toNat = 0x1210 from rfl]; omega))
          (by rw [hs1_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 24#64).toNat = 0x1218 from rfl]; omega))
      exact (htmem addr had).trans (hwne.trans (hmemPre addr had))

theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode) (s : MachineState) (hpc : s.pc = base)
    (w0Base tree start steps thr : Nat)
    (hw0 : w0Base < 2 ^ 32) (hst : start + steps < 256) (hthr : thr < 2 ^ 64)
    (x : Node)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 steps)
    (ha4 : s.getReg .x14 = nodeLo0 x)
    (ha5 : s.getReg .x15 = nodeLo1 x)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit x))
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 thr) :
    SimRun image s (chainComp w0Base tree thr start steps x) (12 + 28 * steps)
      (fun t y c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 y ∧
        t.getReg .x15 = nodeLo1 y ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit y) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        c.steps ≤ 12 + 28 * steps ∧
        c.cycles ≤ 12 + (30 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  have hsub0 : CodeAt image base rcBlk0 := by
    have := CodeAt.sub hcode 0 1 (by decide); simpa [rcBlk0] using this
  have hst0 := symRun_reloc rcSym0 rcIndep0 hsub0 s hpc trivial
  set u0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hregs0 : RegsPreserved runChainClob s u0 := SymState.regsPreserved rcPres0 s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNil0 s _
  have hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 w0Base := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha0]
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 tree := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha1]
  have hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 start := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha2]
  have hu0_13 : u0.getReg .x13 = BitVec.ofNat 64 steps := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha3]
  have hu0_14 : u0.getReg .x14 = nodeLo0 x := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha4]
  have hu0_15 : u0.getReg .x15 = nodeLo1 x := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha5]
  have hu0_16 : u0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit x) := by simp only [hu0, SymState.toState_getReg, rcSym0.res, RegFile.get, E.eval, ha6]
  cases steps with
  | zero =>
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 46) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha3]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 46))
    have hret := Steps.of_ret hcode 46 rfl u0 hu0pc
    refine (SimRun.of_steps_val x (hst0.trans hret)).conseq (by decide) ?_
    rintro t y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by change u0.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by decide)],
      by rw [MachineState.getReg_setPC]; exact hu0_14,
      by rw [MachineState.getReg_setPC]; exact hu0_15,
      by rw [MachineState.getReg_setPC]; exact hu0_16,
      fun r hr => by rw [MachineState.getReg_setPC]; exact hregs0 r hr,
      fun a _ => by rw [MachineState.getMem_setPC]; exact hmem0 a,
      by decide, by decide, rfl, rfl⟩
  | succ k' =>
    have hne0 : (BitVec.ofNat 64 (k' + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha3, hne0,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 1))
    have hsubPro : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkPro :=
      CodeAt.sub hcode 1 10 (by decide)
    have hoblPro : rcSymPro.res.obligs u0 := trivial
    have hstPro := symRun_reloc rcSymPro rcIndepPro hsubPro u0 hu0pc hoblPro
    set u1 := rcSymPro.res.st.toState u0
      (rcSymPro.res.pc.eval u0 + (base + BitVec.ofNat 64 (4 * 1) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [hu1, SymState.toState_pc, rcSymPro.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 1)) (BitVec.ofNat 64 (4 * 10))
    have hregsPro : RegsPreserved runChainClob u0 u1 := SymState.regsPreserved rcPresPro u0 _
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
    have hmemPro : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u0 u1 := SymState.memEqOutside u0 _ (by
      intro kv hkv addr had
      have hdisj := had (0x1000, 0x1040) (by simp)
      simp only [rcSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
    have hloop := runChain_loop hcode w0Base tree thr hw0 hthr (k' + 1) (by omega) start hst x u1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, ADDR_HBUF])
      (by rw [hregsPro .x17 (by decide), hregs0 .x17 (by decide), ha7])
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, hu0_10])
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, hu0_12])
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, hu0_13])
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, hu0_14])
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, hu0_15])
      (by simp only [hu1, SymState.toState_getReg, rcSymPro.res, RegFile.get, E.eval, hu0_16])
      (by simp only [hu1, rcSymPro.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, ADDR_HBUF, hu0_11,
            show (0x1000#64 + 8#64 = 0x1008#64) from rfl, ite_true]
          repeat rw [if_neg (by decide)])
      (by simp only [hu1, rcSymPro.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (0x1000#64 + 32#64 = 0x1020#64) from rfl, ite_true]
          repeat rw [if_neg (by decide)])
      (by simp only [hu1, rcSymPro.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (0x1000#64 + 40#64 = 0x1028#64) from rfl, ite_true]
          repeat rw [if_neg (by decide)])
      (by simp only [hu1, rcSymPro.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (0x1000#64 + 48#64 = 0x1030#64) from rfl, ite_true]
          repeat rw [if_neg (by decide)])
      (by simp only [hu1, rcSymPro.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (0x1000#64 + 56#64 = 0x1038#64) from rfl, ite_true])
    have hfull := (SimRun.steps_then (hst0.trans hstPro) hloop).then_steps (fun v y c ⟨c', ⟨hvpc, _⟩, _, _⟩ _ =>
      Steps.of_ret hcode 46 rfl v hvpc)
    refine hfull.conseq (by change 1 + 10 + 28 * (k' + 1) + 1 ≤ 12 + 28 * (k' + 1); omega) ?_
    rintro t y c ⟨v, c1, ⟨c', ⟨hvpc, hv14, hv15, hv16, hvregs, hvmem, hst', hcyc', hblk', hcal'⟩, _, hc1_eq⟩, _, ht_eq, hc_eq⟩ _
    subst hc1_eq ht_eq hc_eq
    have hregsAll : RegsPreserved runChainClob s v :=
      (hregs0.trans hregsPro (fun _ h => h) (fun _ h => h)).trans hvregs (fun _ h => h) (fun _ h => h)
    refine ⟨by change v.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)],
      by rw [MachineState.getReg_setPC]; exact hv14,
      by rw [MachineState.getReg_setPC]; exact hv15,
      by rw [MachineState.getReg_setPC]; exact hv16,
      fun r hr => by rw [MachineState.getReg_setPC]; exact hregsAll r hr,
      fun a ha => by rw [MachineState.getMem_setPC]; exact (hvmem a ha).trans ((hmemPro a ha).trans (hmem0 a)),
      by change 1 + 10 + c'.steps + 1 ≤ _; omega,
      by change 1 + 10 + c'.cycles + 1 ≤ _; omega,
      by simp only [ExecCost.add, hblk']; omega,
      by simp only [ExecCost.add, hcal']; omega⟩

end ShrincsGolfCandidate.Cubic3S.Machine.RunChain
