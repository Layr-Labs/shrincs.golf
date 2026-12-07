import ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

/-!
# `M167_2832` BGS Owner Edge-Guard Loop (`SgBgsOwnerEdge.lean`)

Proves `bbo_j_loop_spec` (`169..226` of `bgs_build_owner`), matching
`Scheme.bgsEdgeGuardListM pos ri owner d cap sibPos ed ...`, populating
`NodeArrayAt t ADDR_BGS_EDGE curN edgeOut` and saving the sibling edge at
`ADDR_NARR + 32 * (5 + 4 * ri + d)` when `sibPos = some sp` (`sp < curN`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Helpers & Symbolic Blocks (`169..226`) -/

theorem bv_edge_add0  (x : Word) : x + 377856#64 = ADDR_BGS_EDGE + x := by rw [BitVec.add_comm]
theorem bv_edge_add8  (x : Word) : x + 377864#64 = ADDR_BGS_EDGE + x + 8#64 := by
  rw [show (377864#64 : Word) = ADDR_BGS_EDGE + 8#64 from rfl]; abel
theorem bv_edge_add16 (x : Word) : x + 377872#64 = ADDR_BGS_EDGE + x + 16#64 := by
  rw [show (377872#64 : Word) = ADDR_BGS_EDGE + 16#64 from rfl]; abel

theorem bv_narr_add0  (x : Word) : x + 8192#64 = ADDR_NARR + x := by rw [BitVec.add_comm]
theorem bv_narr_add8  (x : Word) : x + 8200#64 = ADDR_NARR + x + 8#64 := by
  rw [show (8200#64 : Word) = ADDR_NARR + 8#64 from rfl]; abel
theorem bv_narr_add16 (x : Word) : x + 8208#64 = ADDR_NARR + x + 16#64 := by
  rw [show (8208#64 : Word) = ADDR_NARR + 16#64 from rfl]; abel

theorem bv_digs_add0 (x : Word) : x + 4672#64 = ADDR_BGS_DIGS + x := by rw [BitVec.add_comm]

theorem packHdr0_bgsGuardClimb (ri j d : Nat) (hri : ri < 12) (hj : j < 16) (hd : d < 4) :
    (((0x300#64 : Word) ||| (BitVec.ofNat 64 ri <<< 12)) ||| (BitVec.ofNat 64 j <<< 16)) |||
      (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD ri j d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD ri j d 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  simpa [KIND_BGS_GUARD, show ((0#64 ||| (3#64 <<< 8)) : Word) = 0x300#64 from rfl] using h

/-- Memory ranges touched by `bbo_j_loop` starting at index `j`. -/
def bboJRange (sp' : Word) (ri d j curN : Nat) (hasSib : Bool) : List (Nat × Nat) :=
  if hasSib then
    [(0x1000, 0x1060),
     (0x2000 + 32 * (5 + 4 * ri + d), 0x2000 + 32 * (5 + 4 * ri + d) + 24),
     (0x5c400 + 32 * j, 0x5c400 + 32 * curN),
     (sp'.toNat + 120, sp'.toNat + 144)]
  else
    [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * curN)]

/-- Registers clobbered inside `bbo_j_loop` (preserves `sp, s0..s10`). -/
def bboJClob : List Reg := .x27 :: callerClob

private def bboJ0Blk     : List (BitVec 32) := (CODE_bgs_build_owner.drop 161).take 13
private def bboJAct0aBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 174).take 1
private def bboJAct0bBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 175).take 10
private def bboJAct1aBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 186).take 8
private def bboJAct1bBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 194).take 5
private def bboJActJBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 200).take 1
private def bboJFullBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 201).take 4
private def bboJStBlk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 206).take 8

shrincs_block bboJ0Sym     := symRun {} bboJ0Blk     0x1000#64 20
shrincs_block bboJAct0aSym := symRun {} bboJAct0aBlk 0x1000#64 4
shrincs_block bboJAct0bSym := symRun {} bboJAct0bBlk 0x1000#64 16
shrincs_block bboJAct1aSym := symRun {} bboJAct1aBlk 0x1000#64 14
shrincs_block bboJAct1bSym := symRun {} bboJAct1bBlk 0x1000#64 10
shrincs_block bboJActJSym  := symRun {} bboJActJBlk  0x1000#64 4
shrincs_block bboJFullSym  := symRun {} bboJFullBlk  0x1000#64 8
shrincs_block bboJStSym    := symRun {} bboJStBlk    0x1000#64 14

private theorem bboIndepJ0     : allPcIndep bboJ0Blk     = true := rfl
private theorem bboIndepJAct0a : allPcIndep bboJAct0aBlk = true := rfl
private theorem bboIndepJAct0b : allPcIndep bboJAct0bBlk = true := rfl
private theorem bboIndepJAct1a : allPcIndep bboJAct1aBlk = true := rfl
private theorem bboIndepJAct1b : allPcIndep bboJAct1bBlk = true := rfl
private theorem bboIndepJActJ  : allPcIndep bboJActJBlk  = true := rfl
private theorem bboIndepJFull  : allPcIndep bboJFullBlk  = true := rfl
private theorem bboIndepJSt    : allPcIndep bboJStBlk    = true := rfl

private theorem bboPresJ0     : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13] bboJ0Sym.res.st.regs = true := rfl
private theorem bboPresJAct0a : regFilePreserved [] bboJAct0aSym.res.st.regs = true := rfl
private theorem bboPresJAct0b : regFilePreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] bboJAct0bSym.res.st.regs = true := rfl
private theorem bboPresJAct1a : regFilePreserved [.x5, .x6] bboJAct1aSym.res.st.regs = true := rfl
private theorem bboPresJAct1b : regFilePreserved [.x13, .x14, .x15, .x16, .x17] bboJAct1bSym.res.st.regs = true := rfl
private theorem bboPresJActJ  : regFilePreserved [] bboJActJSym.res.st.regs = true := rfl
private theorem bboPresJFull  : regFilePreserved [.x14, .x15, .x16, .x17] bboJFullSym.res.st.regs = true := rfl
private theorem bboPresJSt    : regFilePreserved [.x5, .x6, .x27] bboJStSym.res.st.regs = true := rfl

private theorem bboMemJ0     : bboJ0Sym.res.st.mem     = [] := rfl
private theorem bboMemJAct1b : bboJAct1bSym.res.st.mem = [] := rfl
private theorem bboMemJActJ  : bboJActJSym.res.st.mem  = [] := rfl
private theorem bboMemJFull  : bboJFullSym.res.st.mem  = [] := rfl

/-! ### Section 2: Store Step (`218..226`) & Single Iteration (`169..226`) -/

private theorem bbo_j_store_step {image : Image} (hc : BgsOwnerCode image)
    (j curN : Nat) (hj : j < curN) (hcurN : curN ≤ 16) (nd : Node)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x338#64)
    (h10 : s.getReg .x10 = nodeLo0 nd)
    (h11 : s.getReg .x11 = nodeLo1 nd)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 curN)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) :
    ∃ t : MachineState,
      Steps image s 8 8 t ∧
      t.pc = SG_PC_bgs_build_owner + (if j + 1 < curN then 0x284#64 else 0x358#64) ∧
      t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      RegsPreserved [.x5, .x6, .x27] s t ∧
      MemEqOutside [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t ∧
      NodeAt t (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) nd := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  have hj32 : BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) := bv_shift5_eq j (by omega)
  have he0 : (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)).toNat = 0x5c400 + 32 * j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_EDGE]; omega
  have he8 : (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x5c400 + 32 * j + 8 := by
    rw [BitVec.toNat_add, he0]; simp; omega
  have he16 : (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x5c400 + 32 * j + 16 := by
    rw [BitVec.toNat_add, he0]; simp; omega
  have hblk := symRun_reloc bboJStSym bboIndepJSt (CodeAt.sub hc.bbo 206 8 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bboJStSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_5, h27, hj32, bv_edge_add0, bv_edge_add8, bv_edge_add16]
        exact ⟨bgsAccessValid8 (by rw [he16]; omega) (by rw [he16]; omega),
               bgsAccessValid8 (by rw [he8]; omega) (by rw [he8]; omega),
               bgsAccessValid8 (by rw [he0]; omega) (by rw [he0]; omega)⟩)
  set t := bboJStSym.res.st.toState s (bboJStSym.res.pc.eval s + ((base + 0x338#64) - 0x1000#64))
  have hj1 : s.getReg .x27 + 1#64 = BitVec.ofNat 64 (j + 1) := by
    rw [h27, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hult : BitVec.ult (s.getReg .x27 + 1#64) (s.getReg .x22) = true ↔ j + 1 < curN := by
    rw [bv_ult_iff, hj1, h22, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hpc_t : t.pc = base + (if j + 1 < curN then 0x284#64 else 0x358#64) := by
    rw [SymState.toState_pc]; dsimp only [bboJStSym.res]
    by_cases hlt : j + 1 < curN
    · rw [if_pos hlt, sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult.mpr hlt)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x338#64 0x0f4c#64 0x284#64 (by decide)
    · rw [if_neg hlt, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hlt))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x338#64 0x1020#64 0x358#64 (by decide)
  have hm_t : MemEqOutside [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboJStSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [sh_5, h27, hj32]
      first | rw [bv_edge_add16] | rw [bv_edge_add8] | rw [bv_edge_add0]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;>
        (dsimp only at h; (first | rw [he16] at h | rw [he8] at h | rw [he0] at h); omega))
  have hnd : NodeAt t (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) nd := by
    have hne1 : ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) ≠ ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) + 16#64 :=
      fun h => by have := congrArg BitVec.toNat h; rw [he0, he16] at this; omega
    have hne2 : ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) ≠ ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) + 8#64 :=
      fun h => by have := congrArg BitVec.toNat h; rw [he0, he8] at this; omega
    have hne3 : ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) + 8#64 ≠ ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j) + 16#64 :=
      fun h => by have := congrArg BitVec.toNat h; rw [he8, he16] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [bboJStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h27, hj32, bv_edge_add16]; exact hne1),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h27, hj32, bv_edge_add8]; exact hne2),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h27, hj32, bv_edge_add0])]
      exact h10
    · rw [SymState.toState_getMem]; dsimp only [bboJStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h27, hj32, bv_edge_add16]; exact hne3),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h27, hj32, bv_edge_add8])]
      exact h11
    · rw [SymState.toState_getMem]; dsimp only [bboJStSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h27, hj32, bv_edge_add16])]
      exact h12
  refine ⟨t, hblk, hpc_t, ?_, regsPreserved_of_sym bboPresJSt s _, hm_t, hnd⟩
  rw [SymState.toState_getReg]; dsimp only [bboJStSym.res, RegFile.get, E.eval, BinOp.eval]; exact hj1

private theorem bbo_j_one {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner d cap ed j curN : Nat) (sibPos : Option Nat) (nd : Node)
    (hpos : pos < 2 ^ 40) (hri : ri < 12) (how : owner < 256)
    (hd : d < bgsRoundL ri) (hcap : cap ≤ 16) (hed : ed ≤ cap) (hj : j < curN) (hcurN : curN ≤ 16)
    (hsib : ∀ sp, sibPos = some sp → sp < 16)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x284#64)
    (hnd : NodeAt s (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * j)) nd)
    (hsp : s.getReg .x2 = sp')
    (h8  : s.getReg .x8  = BitVec.ofNat 64 ri)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 curN)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 cap)
    (h26 : s.getReg .x26 = optActiveWord sibPos)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j)
    (hedmem : sibPos = some j → s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed) :
    let saveE := if sibPos = some j then some ed else none
    SimRun image s (bgsGuardWithSave pos ri owner d j cap saveE nd)
      (110 + 19 * cap)
      (fun t res c =>
        t.pc = SG_PC_bgs_build_owner + (if j + 1 < curN then 0x284#64 else 0x358#64) ∧
        t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
        RegsPreserved bboJClob s t ∧
        MemEqOutside (if sibPos = some j then
            [(0x1000, 0x1060),
             (0x2000 + 32 * (5 + 4 * ri + d), 0x2000 + 32 * (5 + 4 * ri + d) + 24),
             (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24),
             (sp'.toNat + 120, sp'.toNat + 144)]
          else [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)]) s t ∧
        NodeAt t (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) res.1 ∧
        (∀ g, res.2 = some g → NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + d))) g) ∧
        (sibPos ≠ some j → res.2 = none) ∧
        (sibPos = some j → res.2.isSome = true) ∧
        c.steps ≤ 110 + 19 * cap ∧
        c.cycles ≤ 110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  have hd4 : d < 4 := by
    have hL : bgsRoundL ri = if ri = 11 then 2 else 4 := rfl
    split_ifs at hL <;> omega
  have hnot_r11_d2 : ¬ (ri = 11 ∧ d = 2) := by
    intro ⟨hr, hd2⟩; subst hr; subst hd2; exact absurd hd (by decide)
  have hchain_eq : ∀ st steps x,
      chainIdeal KIND_BGS_GUARD ri j d (bgsWord1 pos 0 owner) false st steps x =
      bgsGuardChainM pos ri owner d j st steps x := fun st steps x => by
    have h := chainIdeal_eq_bgsGuardChainM pos ri owner d j steps st x
    simpa [hnot_r11_d2] using h
  -- 1. bboJ0 (`169..183`)
  have hj32 : BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) := bv_shift5_eq j (by omega)
  have hc0 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * j)).toNat = 0x5c200 + 32 * j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
  have hc8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x5c200 + 32 * j + 8 := by
    rw [BitVec.toNat_add, hc0]; simp; omega
  have hc16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x5c200 + 32 * j + 16 := by
    rw [BitVec.toNat_add, hc0]; simp; omega
  have hblk0 := symRun_reloc bboJ0Sym bboIndepJ0 (CodeAt.sub hc.bbo 161 13 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bboJ0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_5, h27, hj32, bv_cur_add0, bv_cur_add8, bv_cur_add16]
        exact ⟨bgsAccessValid8 (by rw [hc16]; omega) (by rw [hc16]; omega),
               bgsAccessValid8 (by rw [hc8]; omega) (by rw [hc8]; omega),
               bgsAccessValid8 (by rw [hc0]; omega) (by rw [hc0]; omega)⟩)
  set s1 := bboJ0Sym.res.st.toState s (bboJ0Sym.res.pc.eval s + ((base + 0x284#64) - 0x1000#64))
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemJ0 s _
  have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13] s s1 := regsPreserved_of_sym bboPresJ0 s _
  have hs1_10 : s1.getReg .x10 = nodeLo0 nd := by
    rw [SymState.toState_getReg]; dsimp only [bboJ0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_5, h27, hj32, bv_cur_add0]; exact hnd.1
  have hs1_11 : s1.getReg .x11 = nodeLo1 nd := by
    rw [SymState.toState_getReg]; dsimp only [bboJ0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_5, h27, hj32, bv_cur_add8]; exact hnd.2.1
  have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) := by
    rw [SymState.toState_getReg]; dsimp only [bboJ0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_5, h27, hj32, bv_cur_add16]; exact hnd.2.2
  have hs1_13 : s1.getReg .x13 = packHdr0 0 KIND_BGS_GUARD ri j d 0 0 := by
    rw [SymState.toState_getReg]; dsimp only [bboJ0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_12, sh_16, sh_28, h8, h27, h24, BitVec.or_comm (BitVec.ofNat 64 ri <<< 12) (768#64 : Word)]; exact packHdr0_bgsGuardClimb ri j d hri (by omega) hd4
  by_cases hhit : sibPos = some j
  · -- Branch A: sibPos = some j (split chain and save mid at NARR[5 + 4*ri + d])
    simp only [hhit, ↓reduceIte, bgsGuardWithSave]
    have hs1pc : s1.pc = base + 0x2b8#64 := by
      rw [SymState.toState_pc]; dsimp only [bboJ0Sym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h27, h26, hhit]; simp [optActiveWord])]
      dsimp only [E.eval]; exact bv_reloc_off base 0x284#64 0x1034#64 0x2b8#64 (by decide)
    have hsp120 : (sp' + 120#64).toNat = sp'.toNat + 120 := by
      rw [BitVec.toNat_add, show (120#64 : Word).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsp128 : (sp' + 128#64).toNat = sp'.toNat + 128 := by
      rw [BitVec.toNat_add, show (128#64 : Word).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsp136 : (sp' + 136#64).toNat = sp'.toNat + 136 := by
      rw [BitVec.toNat_add, show (136#64 : Word).toNat = 136 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hd8 : BitVec.ofNat 64 d <<< 3 = BitVec.ofNat 64 (8 * d) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hdigs_n : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)).toNat = 0x1240 + 8 * d := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_DIGS]; omega
    have hs1_sp : s1.getReg .x2 = sp' := (hs1pr .x2 (by simp)).trans hsp
    have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 d := (hs1pr .x24 (by simp)).trans h24
    have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 cap := (hs1pr .x25 (by simp)).trans h25
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := (hs1pr .x20 (by simp)).trans h20
    -- bboJAct0a (`184`) + bboJAct0b (`185..195`)
    have hblkA0a := symRun_reloc bboJAct0aSym bboIndepJAct0a (CodeAt.sub hc.bbo 174 1 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, bboJAct0aSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs1_sp]; exact bgsAccessValid8 (by rw [hsp120]; omega) (by rw [hsp120]; omega))
    set s1a := bboJAct0aSym.res.st.toState s1 (bboJAct0aSym.res.pc.eval s1 + ((base + 0x2b8#64) - 0x1000#64))
    have hs1apc : s1a.pc = base + 0x2bc#64 := by
      rw [SymState.toState_pc]; dsimp only [bboJAct0aSym.res, E.eval]
      exact bv_reloc_off base 0x2b8#64 0x1004#64 0x2bc#64 (by decide)
    have hs1apr : RegsPreserved [] s1 s1a := regsPreserved_of_sym bboPresJAct0a s1 _
    have hs1am : MemEqOutside [(sp'.toNat + 120, sp'.toNat + 144)] s1 s1a := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboJAct0aSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [hs1_sp]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hsp120] at h; omega)
    have hs1a_sp120 : s1a.getMem (sp' + 120#64) = packHdr0 0 KIND_BGS_GUARD ri j d 0 0 := by
      rw [SymState.toState_getMem]; dsimp only [bboJAct0aSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_sp])]; exact hs1_13
    have hs1a_sp : s1a.getReg .x2 = sp' := (hs1apr .x2 (by simp)).trans hs1_sp
    have hs1a_24 : s1a.getReg .x24 = BitVec.ofNat 64 d := (hs1apr .x24 (by simp)).trans hs1_24
    have hs1a_25 : s1a.getReg .x25 = BitVec.ofNat 64 cap := (hs1apr .x25 (by simp)).trans hs1_25
    have hs1a_20 : s1a.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := (hs1apr .x20 (by simp)).trans hs1_20
    have hblkA0b := symRun_reloc bboJAct0bSym bboIndepJAct0b (CodeAt.sub hc.bbo 175 10 (by decide)) s1a hs1apc
      (by dsimp only [Result.obligs, Oblig.all, bboJAct0bSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs1a_sp, hs1a_24, hd8, bv_digs_add0]
          exact ⟨bgsAccessValid8 (by rw [hsp136]; omega) (by rw [hsp136]; omega),
                 bgsAccessValid8 (by rw [hsp128]; omega) (by rw [hsp128]; omega),
                 bgsAccessValid8 (by rw [hdigs_n]; omega) (by rw [hdigs_n]; omega)⟩)
    set s2 := bboJAct0bSym.res.st.toState s1a (bboJAct0bSym.res.pc.eval s1a + ((base + 0x2bc#64) - 0x1000#64))
    have hs2pc : s2.pc = base + 0x2e4#64 := by
      rw [SymState.toState_pc]; dsimp only [bboJAct0bSym.res, E.eval]
      exact bv_reloc_off base 0x2bc#64 0x1028#64 0x2e4#64 (by decide)
    have hs2pr1a : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s1a s2 := regsPreserved_of_sym bboPresJAct0b s1a _
    have hs2pr1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s1 s2 :=
      (hs1apr.sgWeaken (by simp)).sgComp hs2pr1a
    have hs2m1a : MemEqOutside [(sp'.toNat + 120, sp'.toNat + 144)] s1a s2 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboJAct0bSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval]; rw [hs1a_sp]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; (first | rw [hsp136] at h | rw [hsp128] at h); omega))
    have hs2m1 : MemEqOutside [(sp'.toNat + 120, sp'.toNat + 144)] s1 s2 := hs1am.trans hs2m1a
    have hed_s1a : s1a.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed :=
      (hs1am _ (by intro r hr; simp at hr; subst hr; left; rw [hdigs_n]; omega)).trans ((hs1m _ (by simp)).trans (hedmem hhit))
    have hne_120_136 : sp' + 120#64 ≠ sp' + 136#64 := fun h => by have := congrArg BitVec.toNat h; rw [hsp120, hsp136] at this; omega
    have hne_120_128 : sp' + 120#64 ≠ sp' + 128#64 := fun h => by have := congrArg BitVec.toNat h; rw [hsp120, hsp128] at this; omega
    have hne_128_136 : sp' + 128#64 ≠ sp' + 136#64 := fun h => by have := congrArg BitVec.toNat h; rw [hsp128, hsp136] at this; omega
    have hs2_sp120 : s2.getMem (sp' + 120#64) = packHdr0 0 KIND_BGS_GUARD ri j d 0 0 := by
      rw [SymState.toState_getMem]; dsimp only [bboJAct0bSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1a_sp]; exact hne_120_136),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1a_sp]; exact hne_120_128)]
      exact hs1a_sp120
    have hs2_sp128 : s2.getMem (sp' + 128#64) = BitVec.ofNat 64 ed := by
      rw [SymState.toState_getMem]; dsimp only [bboJAct0bSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1a_sp]; exact hne_128_136),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1a_sp])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sh_3, hs1a_24, hd8, bv_digs_add0]; exact hed_s1a
    have hs2_sp136 : s2.getMem (sp' + 136#64) = BitVec.ofNat 64 (cap - ed) := by
      rw [SymState.toState_getMem]; dsimp only [bboJAct0bSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1a_sp])]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [sh_3, hs1a_24, hs1a_25, hd8, bv_digs_add0, hed_s1a, bv_ofNat_sub hed (by omega)]
    -- jal ra, run_chain (`196`)
    have hcall1 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 185 0xf85fe0ef#32 rfl s2 hs2pc]; rfl :
      fetch image s2 = some (.base (.JAL .x1 0x1fef84#21)))
    set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1fef84#21)
    have hs3pc : s3.pc = SG_PC_run_chain := by change s2.pc + signExtend21 0x1fef84#21 = _; rw [hs2pc]; decide
    have hs3_ra : s3.getReg .x1 = base + 0x2e8#64 := by change s2.pc + 4#64 = _; rw [hs2pc]; decide
    have hs3_r : ∀ r : Reg, r ≠ .x1 → s3.getReg r = s2.getReg r := fun r hr => by
      change ((s2.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hrc1 := runChain_spec hc.rc s3 hs3pc KIND_BGS_GUARD ri j d (bgsWord1 pos 0 owner) 0 (cap - ed) false nd (by omega)
      ((hs3_r .x10 (by decide)).trans ((hs2pr1 .x10 (by simp)).trans hs1_10))
      ((hs3_r .x11 (by decide)).trans ((hs2pr1 .x11 (by simp)).trans hs1_11))
      ((hs3_r .x12 (by decide)).trans ((hs2pr1 .x12 (by simp)).trans hs1_12))
      ((hs3_r .x13 (by decide)).trans ((hs2pr1 .x13 (by simp)).trans hs1_13))
      ((hs3_r .x14 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboJAct0bSym.res, RegFile.get, E.eval]; exact hs1a_20))
      ((hs3_r .x15 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
      ((hs3_r .x16 (by decide)).trans (by
        rw [SymState.toState_getReg]; dsimp only [bboJAct0bSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [sh_3, hs1a_24, hs1a_25, hd8, bv_digs_add0, hed_s1a, bv_ofNat_sub hed (by omega)]))
      ((hs3_r .x17 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
    rw [hchain_eq] at hrc1
    have hrun1 := SimRun.steps_then (((hblk0.trans hblkA0a).trans hblkA0b).trans hcall1) hrc1
    -- Bind mid -> bboJAct1 (`197..210`) + run_chain (`211`) + j (`212`) + bboJSt (`218..226`)
    set narrIdx := 5 + 4 * ri + d
    have hni_lt : narrIdx < 60 := by omega
    have hni0 : (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)).toNat = 0x2000 + 32 * narrIdx := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR]; omega
    have hni8 : (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 8#64).toNat = 0x2000 + 32 * narrIdx + 8 := by
      rw [BitVec.toNat_add, hni0]; simp; omega
    have hni16 : (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 16#64).toNat = 0x2000 + 32 * narrIdx + 16 := by
      rw [BitVec.toNat_add, hni0]; simp; omega
    have hni_e0 : ((BitVec.ofNat 64 ri <<< 2) + BitVec.ofNat 64 d) <<< 5 + 8352#64 = ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) := by
      have h1 : BitVec.ofNat 64 ri <<< 2 = BitVec.ofNat 64 (4 * ri) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
      rw [h1, bv_ofNat_add, bv_shift5_eq _ (by omega), bv_ofNat_add, show ADDR_NARR = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hni_e8 : ((BitVec.ofNat 64 ri <<< 2) + BitVec.ofNat 64 d) <<< 5 + 8360#64 = ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 8#64 := by
      rw [show (8360#64 : Word) = 8352#64 + 8#64 from rfl, ← BitVec.add_assoc, hni_e0]
    have hni_e16 : ((BitVec.ofNat 64 ri <<< 2) + BitVec.ofNat 64 d) <<< 5 + 8368#64 = ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 16#64 := by
      rw [show (8368#64 : Word) = 8352#64 + 16#64 from rfl, ← BitVec.add_assoc, hni_e0]
    have hrun2 := hrun1.bind
      (ideal₂ := fun mid => do
        let e ← bgsGuardChainM pos ri owner d j (cap - ed) ed mid
        pure (e, some mid))
      (m₂ := 14 + 1 + (26 + 19 * ed) + 1 + 9)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = base + (if j + 1 < curN then 0x284#64 else 0x358#64) ∧
        t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
        RegsPreserved bboJClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
                      (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)] s t ∧
        NodeAt t (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) res.1 ∧
        res.2 = some mid ∧
        NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) mid ∧
        c2.steps ≤ 51 + 19 * ed ∧
        c2.cycles ≤ 51 + (21 + ORACLE_QUERY_RISCV_CYCLES) * ed)
      (fun s4 mid _ hP1 _ => by
        obtain ⟨c1', ⟨hs4pc', hs4_10, hs4_11, hs4_12, hs4pr3, hs4m3, _, _, _, _⟩, _, rfl⟩ := hP1
        have hs4pc : s4.pc = base + 0x2e8#64 := by rw [hs4pc', hs3_ra]; decide
        have hs4pr : RegsPreserved callerClob s s4 :=
          ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (fun r hr =>
            (hs4pr3 r (by intro hm; exact hr (by simp [runChainClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
              (hs3_r r (fun h => hr (by subst h; decide))))
        have hs4_sp : s4.getReg .x2  = sp' := (hs4pr .x2 (by decide)).trans hsp
        have hs4_8  : s4.getReg .x8  = BitVec.ofNat 64 ri := (hs4pr .x8 (by decide)).trans h8
        have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := (hs4pr .x20 (by decide)).trans h20
        have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 curN := (hs4pr .x22 (by decide)).trans h22
        have hs4_24 : s4.getReg .x24 = BitVec.ofNat 64 d := (hs4pr .x24 (by decide)).trans h24
        have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 j := (hs4pr .x27 (by decide)).trans h27
        have hs4_sp120 : s4.getMem (sp' + 120#64) = packHdr0 0 KIND_BGS_GUARD ri j d 0 0 :=
          (hs4m3 _ (by intro r hr; simp [hashBufRange] at hr; subst hr; right; rw [hsp120]; omega)).trans hs2_sp120
        have hs4_sp128 : s4.getMem (sp' + 128#64) = BitVec.ofNat 64 ed :=
          (hs4m3 _ (by intro r hr; simp [hashBufRange] at hr; subst hr; right; rw [hsp128]; omega)).trans hs2_sp128
        have hs4_sp136 : s4.getMem (sp' + 136#64) = BitVec.ofNat 64 (cap - ed) :=
          (hs4m3 _ (by intro r hr; simp [hashBufRange] at hr; subst hr; right; rw [hsp136]; omega)).trans hs2_sp136
        -- bboJAct1a (`197..205`) + bboJAct1b (`206..210`)
        have hblkA1a := symRun_reloc bboJAct1aSym bboIndepJAct1a (CodeAt.sub hc.bbo 186 8 (by decide)) s4 hs4pc
          (by dsimp only [Result.obligs, Oblig.all, bboJAct1aSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [sh_2, sh_5, hs4_8, hs4_24, hni_e0, hni_e8, hni_e16]
              exact ⟨bgsAccessValid8 (by rw [hni16]; omega) (by rw [hni16]; omega),
                     bgsAccessValid8 (by rw [hni8]; omega) (by rw [hni8]; omega),
                     bgsAccessValid8 (by rw [hni0]; omega) (by rw [hni0]; omega)⟩)
        set s4a := bboJAct1aSym.res.st.toState s4 (bboJAct1aSym.res.pc.eval s4 + ((base + 0x2e8#64) - 0x1000#64))
        have hs4apc : s4a.pc = base + 0x308#64 := by
          rw [SymState.toState_pc]; dsimp only [bboJAct1aSym.res, E.eval]
          exact bv_reloc_off base 0x2e8#64 0x1020#64 0x308#64 (by decide)
        have hs4apr : RegsPreserved [.x5, .x6] s4 s4a := regsPreserved_of_sym bboPresJAct1a s4 _
        have hs4am : MemEqOutside [(0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24)] s4 s4a := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboJAct1aSym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24]
            first | rw [hni_e16] | rw [hni_e8] | rw [hni_e0]
            intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;>
              (dsimp only at h; (first | rw [hni16] at h | rw [hni8] at h | rw [hni0] at h); omega))
        have hs4a_sp : s4a.getReg .x2 = sp' := (hs4apr .x2 (by simp)).trans hs4_sp
        have hs4a_20 : s4a.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := (hs4apr .x20 (by simp)).trans hs4_20
        have hblkA1b := symRun_reloc bboJAct1bSym bboIndepJAct1b (CodeAt.sub hc.bbo 194 5 (by decide)) s4a hs4apc
          (by dsimp only [Result.obligs, Oblig.all, bboJAct1bSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs4a_sp]
              exact ⟨bgsAccessValid8 (by rw [hsp128]; omega) (by rw [hsp128]; omega),
                     bgsAccessValid8 (by rw [hsp136]; omega) (by rw [hsp136]; omega),
                     bgsAccessValid8 (by rw [hsp120]; omega) (by rw [hsp120]; omega)⟩)
        set s5 := bboJAct1bSym.res.st.toState s4a (bboJAct1bSym.res.pc.eval s4a + ((base + 0x308#64) - 0x1000#64))
        have hs5pc : s5.pc = base + 0x31c#64 := by
          rw [SymState.toState_pc]; dsimp only [bboJAct1bSym.res, E.eval]
          exact bv_reloc_off base 0x308#64 0x1014#64 0x31c#64 (by decide)
        have hs5pr4a : RegsPreserved [.x13, .x14, .x15, .x16, .x17] s4a s5 := regsPreserved_of_sym bboPresJAct1b s4a _
        have hs5pr4 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s4 s5 :=
          (hs4apr.sgWeaken (by decide)).sgComp (hs5pr4a.sgWeaken (by decide))
        have hs5m4a : MemEqOutside [] s4a s5 := memEqOutside_of_sym_empty bboMemJAct1b s4a _
        have hs5m4 : MemEqOutside [(0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24)] s4 s5 :=
          hs4am.trans (sgMemEq_nil_weaken hs5m4a)
        have hs4a_narr : NodeAt s4a (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) mid := by
          have hne1 : ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 16#64 :=
            fun h => by have := congrArg BitVec.toNat h; rw [hni0, hni16] at this; omega
          have hne2 : ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 8#64 :=
            fun h => by have := congrArg BitVec.toNat h; rw [hni0, hni8] at this; omega
          have hne3 : ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 8#64 ≠ ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 16#64 :=
            fun h => by have := congrArg BitVec.toNat h; rw [hni8, hni16] at this; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [bboJAct1aSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24, hni_e16]; exact hne1),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24, hni_e8]; exact hne2),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24, hni_e0])]
            exact hs4_10
          · rw [SymState.toState_getMem]; dsimp only [bboJAct1aSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24, hni_e16]; exact hne3),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24, hni_e8])]
            exact hs4_11
          · rw [SymState.toState_getMem]; dsimp only [bboJAct1aSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_2, sh_5, hs4_8, hs4_24, hni_e16])]
            exact hs4_12
        have hs5_narr : NodeAt s5 (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) mid :=
          hs4a_narr.of_memEqOutside hs5m4a (by simp) (by simp) (by simp)
        -- jal ra, run_chain (`211`)
        have hcall2 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 199 0xf4dfe0ef#32 rfl s5 hs5pc]; rfl :
          fetch image s5 = some (.base (.JAL .x1 0x1fef4c#21)))
        set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 0x1fef4c#21)
        have hs6pc : s6.pc = SG_PC_run_chain := by change s5.pc + signExtend21 0x1fef4c#21 = _; rw [hs5pc]; decide
        have hs6_ra : s6.getReg .x1 = base + 0x320#64 := by change s5.pc + 4#64 = _; rw [hs5pc]; decide
        have hs6_r : ∀ r : Reg, r ≠ .x1 → s6.getReg r = s5.getReg r := fun r hr => by
          change ((s5.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hs5_13 : s5.getReg .x13 = packHdr0 0 KIND_BGS_GUARD ri j d 0 0 := by
          rw [SymState.toState_getReg]; dsimp only [bboJAct1bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_sp]; exact (hs4am (sp' + 120#64) (by intro r hr; simp at hr; subst hr; right; rw [hsp120]; omega)).trans hs4_sp120
        have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (cap - ed) := by
          rw [SymState.toState_getReg]; dsimp only [bboJAct1bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_sp]; exact (hs4am (sp' + 136#64) (by intro r hr; simp at hr; subst hr; right; rw [hsp136]; omega)).trans hs4_sp136
        have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 ed := by
          rw [SymState.toState_getReg]; dsimp only [bboJAct1bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_sp]; exact (hs4am (sp' + 128#64) (by intro r hr; simp at hr; subst hr; right; rw [hsp128]; omega)).trans hs4_sp128
        have hrc2 := runChain_spec hc.rc s6 hs6pc KIND_BGS_GUARD ri j d (bgsWord1 pos 0 owner) (cap - ed) ed false mid (by omega)
          ((hs6_r .x10 (by decide)).trans ((hs5pr4 .x10 (by simp)).trans hs4_10))
          ((hs6_r .x11 (by decide)).trans ((hs5pr4 .x11 (by simp)).trans hs4_11))
          ((hs6_r .x12 (by decide)).trans ((hs5pr4 .x12 (by simp)).trans hs4_12))
          ((hs6_r .x13 (by decide)).trans hs5_13)
          ((hs6_r .x14 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboJAct1bSym.res, RegFile.get, E.eval]; exact hs4a_20))
          ((hs6_r .x15 (by decide)).trans hs5_15)
          ((hs6_r .x16 (by decide)).trans hs5_16)
          ((hs6_r .x17 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
        rw [hchain_eq] at hrc2
        have hrc2_p := (SimRun.steps_then ((hblkA1a.trans hblkA1b).trans hcall2) hrc2).map (fun e => (e, some mid))
        have hfin := hrc2_p.then_steps_var (M := 10)
          (Q := fun t res c2 =>
            t.pc = base + (if j + 1 < curN then 0x284#64 else 0x358#64) ∧
            t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
            RegsPreserved bboJClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
                          (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)] s t ∧
            NodeAt t (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) res.1 ∧
            res.2 = some mid ∧
            NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) mid ∧
            c2.steps ≤ 51 + 19 * ed ∧
            c2.cycles ≤ 51 + (21 + ORACLE_QUERY_RISCV_CYCLES) * ed)
          (fun s7 res c7 hP7 _ => by
            obtain ⟨e, ⟨c7', ⟨hs7pc', hs7_10, hs7_11, hs7_12, hs7pr6, hs7m6, hst7, hcyc7, _, _⟩, _, rfl⟩, rfl⟩ := hP7
            have hs7pc : s7.pc = base + 0x320#64 := by rw [hs7pc', hs6_ra]; decide
            have hblkJ := symRun_reloc bboJActJSym bboIndepJActJ (CodeAt.sub hc.bbo 200 1 (by decide)) s7 hs7pc (by trivial)
            set s8 := bboJActJSym.res.st.toState s7 (bboJActJSym.res.pc.eval s7 + ((base + 0x320#64) - 0x1000#64))
            have hs8pc : s8.pc = base + 0x338#64 := by
              rw [SymState.toState_pc]; dsimp only [bboJActJSym.res, E.eval]
              exact bv_reloc_off base 0x320#64 0x1018#64 0x338#64 (by decide)
            have hs8pr7 : RegsPreserved [] s7 s8 := regsPreserved_of_sym bboPresJActJ s7 _
            have hs8m7 : MemEqOutside [] s7 s8 := memEqOutside_of_sym_empty bboMemJActJ s7 _
            have hs7pr4 : RegsPreserved callerClob s4 s7 :=
              (hs5pr4.sgWeaken (by decide)).sgComp (fun r hr =>
                (hs7pr6 r (by intro hm; exact hr (by simp [runChainClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
                  (hs6_r r (fun h => hr (by subst h; decide))))
            obtain ⟨t, hstSt, htpc, ht27, htpr8, htm8, htnd⟩ :=
              bbo_j_store_step hc j curN hj hcurN e s8 hs8pc
                ((hs8pr7 .x10 (by simp)).trans hs7_10) ((hs8pr7 .x11 (by simp)).trans hs7_11)
                ((hs8pr7 .x12 (by simp)).trans hs7_12)
                ((hs8pr7 .x22 (by simp)).trans ((hs7pr4 .x22 (by decide)).trans hs4_22))
                ((hs8pr7 .x27 (by simp)).trans ((hs7pr4 .x27 (by decide)).trans hs4_27))
            have htpr : RegsPreserved bboJClob s t :=
              (((hs4pr.sgComp hs7pr4).sgComp (hs8pr7.sgWeaken (by simp))).sgWeaken (by decide)).sgComp (htpr8.sgWeaken (by decide))
            have hm_5_t : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s5 t := by
              have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s5 s7 :=
                hs7m6.sgWeaken (by intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
                                   exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
              have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s8 t :=
                htm8.sgWeaken (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                                  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
              exact (h1.trans (sgMemEq_nil_weaken hs8m7)).trans h2
            have hm_all : MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
                (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)] s t := by
              set R : List (Nat × Nat) := [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
                (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)]
              have ha : MemEqOutside R s s2 := (sgMemEq_nil_weaken hs1m).trans (hs2m1.sgWeaken (by
                intro r hr; simp only [List.mem_singleton] at hr; subst hr
                exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩))
              have hb : MemEqOutside R s2 s4 := hs4m3.sgWeaken (by
                intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
                exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
              have hc' : MemEqOutside R s4 s5 := hs5m4.sgWeaken (by
                intro r hr; simp only [List.mem_singleton] at hr; subst hr
                exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
              have hd' : MemEqOutside R s5 t := hm_5_t.sgWeaken (by
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)
              exact ((ha.trans hb).trans hc').trans hd'
            have ht_narr : NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) mid := hs5_narr.of_memEqOutside hm_5_t
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [hni0]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [hni8]; omega))
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [hni16]; omega))
            refine ⟨_, _, t, by dsimp only [bboJActJSym.res]; decide, hblkJ.trans hstSt,
              htpc, ht27, htpr, hm_all, htnd, rfl, ht_narr, ?_, ?_⟩
            · dsimp only [ExecCost.add, bboJAct1aSym.res, bboJAct1bSym.res, bboJActJSym.res] at *; omega
            · dsimp only [ExecCost.add, bboJAct1aSym.res, bboJAct1bSym.res, bboJActJSym.res] at *; omega)
        rw [bind_pure_eq_map]
        exact hfin.conseq (by dsimp only [bboJAct1aSym.res, bboJAct1bSym.res]; omega) (fun _ _ _ h _ => h))
    refine hrun2.conseq (by dsimp only [bboJ0Sym.res, bboJAct0aSym.res, bboJAct0bSym.res]; omega) ?_
    rintro t res c ⟨_, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
      ⟨htpc, ht27, htpr, htm, htnd, hres2, htnarr, hst2, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, ht27, htpr, htm, htnd, fun g hg => by rw [hres2] at hg; cases hg; exact htnarr,
      fun hne => absurd rfl hne, fun _ => by rw [hres2]; rfl, ?_, ?_⟩
    · dsimp only [ExecCost.add, bboJ0Sym.res, bboJAct0aSym.res, bboJAct0bSym.res] at *; omega
    · dsimp only [ExecCost.add, bboJ0Sym.res, bboJAct0aSym.res, bboJAct0bSym.res] at *
      have hmul : (21 + ORACLE_QUERY_RISCV_CYCLES) * (cap - ed) + (21 + ORACLE_QUERY_RISCV_CYCLES) * ed =
          (21 + ORACLE_QUERY_RISCV_CYCLES) * cap := by rw [← Nat.mul_add, Nat.sub_add_cancel hed]
      omega
  · -- Branch B: sibPos ≠ some j (full `cap`-step chain, no save)
    simp only [hhit, ↓reduceIte, bgsGuardWithSave]
    have hne_w : BitVec.ofNat 64 j ≠ optActiveWord sibPos :=
      mt (optActiveWord_eq_iff sibPos j (by omega) (fun sp h => lt_trans (hsib sp h) (by decide))).mp hhit
    have hs1pc : s1.pc = base + 0x324#64 := by
      rw [SymState.toState_pc]; dsimp only [bboJ0Sym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h27, h26]; simp [hne_w])]
      dsimp only [E.eval]; exact bv_reloc_off base 0x284#64 0x10a0#64 0x324#64 (by decide)
    have hblkFl := symRun_reloc bboJFullSym bboIndepJFull (CodeAt.sub hc.bbo 201 4 (by decide)) s1 hs1pc (by trivial)
    set s2 := bboJFullSym.res.st.toState s1 (bboJFullSym.res.pc.eval s1 + ((base + 0x324#64) - 0x1000#64))
    have hs2pc : s2.pc = base + 0x334#64 := by
      rw [SymState.toState_pc]; dsimp only [bboJFullSym.res, E.eval]
      exact bv_reloc_off base 0x324#64 0x1010#64 0x334#64 (by decide)
    have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty bboMemJFull s1 _)
    have hs2pr1 : RegsPreserved [.x14, .x15, .x16, .x17] s1 s2 := regsPreserved_of_sym bboPresJFull s1 _
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hcall := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 205 0xf35fe0ef#32 rfl s2 hs2pc]; rfl :
      fetch image s2 = some (.base (.JAL .x1 0x1fef34#21)))
    set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1fef34#21)
    have hs3pc : s3.pc = SG_PC_run_chain := by change s2.pc + signExtend21 0x1fef34#21 = _; rw [hs2pc]; decide
    have hs3_ra : s3.getReg .x1 = base + 0x338#64 := by change s2.pc + 4#64 = _; rw [hs2pc]; decide
    have hs3_r : ∀ r : Reg, r ≠ .x1 → s3.getReg r = s2.getReg r := fun r hr => by
      change ((s2.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hrc := runChain_spec hc.rc s3 hs3pc KIND_BGS_GUARD ri j d (bgsWord1 pos 0 owner) 0 cap false nd (by omega)
      ((hs3_r .x10 (by decide)).trans ((hs2pr1 .x10 (by simp)).trans hs1_10))
      ((hs3_r .x11 (by decide)).trans ((hs2pr1 .x11 (by simp)).trans hs1_11))
      ((hs3_r .x12 (by decide)).trans ((hs2pr1 .x12 (by simp)).trans hs1_12))
      ((hs3_r .x13 (by decide)).trans ((hs2pr1 .x13 (by simp)).trans hs1_13))
      ((hs3_r .x14 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboJFullSym.res, RegFile.get, E.eval]; exact (hs1pr .x20 (by simp)).trans h20))
      ((hs3_r .x15 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
      ((hs3_r .x16 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboJFullSym.res, RegFile.get, E.eval]; exact (hs1pr .x25 (by simp)).trans h25))
      ((hs3_r .x17 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
    rw [hchain_eq] at hrc
    have hrc_p := (SimRun.steps_then ((hblk0.trans hblkFl).trans hcall) hrc).map (fun e => (e, (none : Option Node)))
    have hfin := hrc_p.then_steps_var (M := 9)
      (Q := fun t res c =>
        t.pc = base + (if j + 1 < curN then 0x284#64 else 0x358#64) ∧
        t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
        RegsPreserved bboJClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t ∧
        NodeAt t (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) res.1 ∧
        (∀ g, res.2 = some g → NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + d))) g) ∧
        (sibPos ≠ some j → res.2 = none) ∧
        (sibPos = some j → res.2.isSome = true) ∧
        c.steps ≤ 110 + 19 * cap ∧
        c.cycles ≤ 110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap)
      (fun s4 res c4 hP4 _ => by
        obtain ⟨e, ⟨c4', ⟨hs4pc', hs4_10, hs4_11, hs4_12, hs4pr3, hs4m3, hst4, hcyc4, _, _⟩, _, rfl⟩, rfl⟩ := hP4
        have hs4pc : s4.pc = base + 0x338#64 := by rw [hs4pc', hs3_ra]; decide
        have hs4pr : RegsPreserved callerClob s s4 :=
          hs2pr.sgComp (fun r hr =>
            (hs4pr3 r (by intro hm; exact hr (by simp [runChainClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
              (hs3_r r (fun h => hr (by subst h; decide))))
        obtain ⟨t, hstSt, htpc, ht27, htpr4, htm4, htnd⟩ :=
          bbo_j_store_step hc j curN hj hcurN e s4 hs4pc hs4_10 hs4_11 hs4_12
            ((hs4pr .x22 (by decide)).trans h22) ((hs4pr .x27 (by decide)).trans h27)
        have htm : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t := by
          have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s s4 :=
            (sgMemEq_nil_weaken hs2m).trans (hs4m3.sgWeaken (by
              intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
              exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))
          have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s4 t :=
            htm4.sgWeaken (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                              exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
          exact h1.trans h2
        refine ⟨8, 8, t, (by omega), hstSt, htpc, ht27, (hs4pr.sgWeaken (by decide)).sgComp (htpr4.sgWeaken (by decide)),
          htm, htnd, (fun _ h => by cases h), fun _ => rfl, fun h => absurd h hhit, ?_, ?_⟩
        · dsimp only [ExecCost.add, bboJ0Sym.res, bboJFullSym.res] at *; omega
        · dsimp only [ExecCost.add, bboJ0Sym.res, bboJFullSym.res] at *; omega)
    rw [bind_pure_eq_map]
    exact hfin.conseq (by dsimp only [bboJ0Sym.res, bboJFullSym.res]; omega) (fun _ _ _ h _ => by simpa [hhit] using h)

/-! ### Section 3: Full Edge-Guard Loop (`bbo_j_loop`, insns `169..226`) -/

/-- Specification of `bbo_j_loop` (`base + 0x2a4` → `base + 0x38c`):
    matches `Scheme.bgsEdgeGuardListM pos ri owner d cap sibPos ed j remList acc sv`. -/
theorem bbo_j_loop_spec {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner d cap ed curN : Nat) (sibPos : Option Nat) (allCur : List Node)
    (hpos : pos < 2 ^ 40) (hri : ri < 12) (how : owner < 256)
    (hd : d < bgsRoundL ri) (hcap : cap ≤ 16) (hed : ed ≤ cap) (hcurN : curN ≤ 16)
    (hsib : ∀ sp, sibPos = some sp → sp < curN)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ 0x1000000) :
    ∀ (remList : List Node) (j : Nat) (acc : List Node) (sv : Option Node),
      j + remList.length = curN →
      acc.length = j →
      0 < remList.length →
      (∀ i < remList.length, remList.getD i 0 = allCur.getD (j + i) 0) →
      (∀ sp, sibPos = some sp → sp < j → sv.isSome = true) →
      (∀ sp, sibPos = some sp → j ≤ sp → sv = none) →
      (sibPos = none → sv = none) →
      ∀ (s : MachineState),
        s.pc = SG_PC_bgs_build_owner + 0x284#64 →
        NodeArrayAt s ADDR_BGS_CUR curN allCur →
        NodeArrayAt s ADDR_BGS_EDGE j acc.reverse →
        (∀ g, sv = some g → NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + d))) g) →
        s.getReg .x2  = sp' →
        s.getReg .x8  = BitVec.ofNat 64 ri →
        s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
        s.getReg .x22 = BitVec.ofNat 64 curN →
        s.getReg .x24 = BitVec.ofNat 64 d →
        s.getReg .x25 = BitVec.ofNat 64 cap →
        s.getReg .x26 = optActiveWord sibPos →
        s.getReg .x27 = BitVec.ofNat 64 j →
        (sibPos.isSome = true → s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed) →
        SimRun image s (bgsEdgeGuardListM pos ri owner d cap sibPos ed j remList acc sv)
          ((110 + 19 * cap) * remList.length)
          (fun t res c =>
            t.pc = SG_PC_bgs_build_owner + 0x358#64 ∧
            RegsPreserved bboJClob s t ∧
            MemEqOutside (bboJRange sp' ri d j curN sibPos.isSome) s t ∧
            NodeArrayAt t ADDR_BGS_EDGE curN res.1 ∧
            (∀ g, res.2 = some g → NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + d))) g) ∧
            (∀ sp, sibPos = some sp → res.2.isSome = true) ∧
            c.steps ≤ (110 + 19 * cap) * remList.length ∧
            c.cycles ≤ (110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) * remList.length) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  have hd4 : d < 4 := by
    have hL : bgsRoundL ri = if ri = 11 then 2 else 4 := rfl
    split_ifs at hL <;> omega
  set narrIdx := 5 + 4 * ri + d
  have hni_lt : narrIdx < 60 := by omega
  intro remList; induction remList with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons nd rest ih =>
    intro j acc sv hjlen hacclen _ hmatch hsv_lt hsv_ge hsv_none s hpc hcur hedge hnarr hsp h8 h20 h22 h24 h25 h26 h27 hedmem
    simp only [List.length_cons] at hjlen
    have hj_lt : j < curN := by omega
    have hnd_eq : nd = allCur.getD j 0 := by
      have h0 := hmatch 0 (by simp)
      simpa using h0
    have hnd_at : NodeAt s (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * j)) nd := by
      rw [hnd_eq]; exact hcur.2 j hj_lt
    unfold bgsEdgeGuardListM
    have hone := bbo_j_one hc pos ri owner d cap ed j curN sibPos nd hpos hri how hd hcap hed hj_lt hcurN
      (fun sp h => lt_of_lt_of_le (hsib sp h) hcurN) sp' hsp8 hspLo hspHi s hpc hnd_at hsp h8 h20 h22 h24 h25 h26 h27
      (fun h => hedmem (by rw [h]; rfl))
    have hweak_one : ∀ rng ∈ (if sibPos = some j then
          [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
           (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)]
        else [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)]),
        ∃ rng2 ∈ bboJRange sp' ri d j curN sibPos.isSome, rng2.1 ≤ rng.1 ∧ rng.2 ≤ rng2.2 := by
      intro rng hrng; unfold bboJRange
      by_cases ha : sibPos = some j
      · rw [if_pos ha] at hrng; rw [ha, Option.isSome_some, if_pos rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
      · rw [if_neg ha] at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · split_ifs <;> exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · split_ifs
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩
    have hedge_ext : ∀ (s1 : MachineState) (e : Node),
        MemEqOutside (if sibPos = some j then
            [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
             (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)]
          else [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)]) s s1 →
        NodeAt s1 (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * j)) e →
        NodeArrayAt s1 ADDR_BGS_EDGE (j + 1) (e :: acc).reverse := by
      intro s1 e hm1 hnd1
      refine ⟨by simp [hacclen], fun i hi => ?_⟩
      rw [List.reverse_cons]
      by_cases hilt : i < j
      · have hget : (acc.reverse ++ [e]).getD i 0 = acc.reverse.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hacclen]; exact hilt)]
        rw [hget]
        have ha : (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * i)).toNat = 0x5c400 + 32 * i := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_EDGE]; omega
        have ha8 : (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * i) + 8#64).toNat = 0x5c400 + 32 * i + 8 := by
          rw [BitVec.toNat_add, ha]; simp; omega
        have ha16 : (ADDR_BGS_EDGE + BitVec.ofNat 64 (32 * i) + 16#64).toNat = 0x5c400 + 32 * i + 16 := by
          rw [BitVec.toNat_add, ha]; simp; omega
        exact (hedge.2 i hilt).of_memEqOutside hm1
          (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          · rcases hr with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;> (rw [ha]; omega)
                          · rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha]; omega))
          (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          · rcases hr with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;> (rw [ha8]; omega)
                          · rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha8]; omega))
          (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          · rcases hr with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;> (rw [ha16]; omega)
                          · rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha16]; omega))
      · have hieq : i = j := by omega
        rw [hieq]
        have hget : (acc.reverse ++ [e]).getD j 0 = e := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hacclen])]; simp [hacclen]
        rw [hget]; exact hnd1
    have hnarr_ext : ∀ (s1 : MachineState) (mid : Option Node),
        MemEqOutside (if sibPos = some j then
            [(0x1000, 0x1060), (0x2000 + 32 * narrIdx, 0x2000 + 32 * narrIdx + 24),
             (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24), (sp'.toNat + 120, sp'.toNat + 144)]
          else [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)]) s s1 →
        (∀ g, mid = some g → NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) g) →
        (sibPos = some j → mid.isSome = true) →
        ∀ g, mid.orElse (fun _ => sv) = some g → NodeAt s1 (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) g := by
      intro s1 mid hm1 hmg hmsome g hg
      cases hmid : mid with
      | some g1 =>
        rw [hmid] at hg; simp only [Option.orElse_some, Option.some.injEq] at hg; subst hg; exact hmg g1 hmid
      | none =>
        rw [hmid] at hg; simp only [Option.orElse_none] at hg
        have hnej : sibPos ≠ some j := fun h => by have := hmsome h; rw [hmid] at this; simp at this
        have hni0 : (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)).toNat = 0x2000 + 32 * narrIdx := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR]; omega
        have hni8 : (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 8#64).toNat = 0x2000 + 32 * narrIdx + 8 := by
          rw [BitVec.toNat_add, hni0]; simp; omega
        have hni16 : (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx) + 16#64).toNat = 0x2000 + 32 * narrIdx + 16 := by
          rw [BitVec.toNat_add, hni0]; simp; omega
        exact (hnarr g hg).of_memEqOutside hm1
          (fun r hr => by rw [if_neg hnej] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl <;> [right; left] <;> (rw [hni0]; omega))
          (fun r hr => by rw [if_neg hnej] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl <;> [right; left] <;> (rw [hni8]; omega))
          (fun r hr => by rw [if_neg hnej] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl <;> [right; left] <;> (rw [hni16]; omega))
    cases rest with
    | nil =>
      simp only [List.length_nil] at hjlen ⊢
      have hj1_eq : j + 1 = curN := by omega
      have hbind := hone.bind
        (ideal₂ := fun p1 => pure ((p1.1 :: acc).reverse, p1.2.orElse (fun _ => sv)))
        (m₂ := 0)
        (P₂ := fun _ p1 _ t res c2 =>
          t.pc = base + 0x358#64 ∧
          RegsPreserved bboJClob s t ∧
          MemEqOutside (bboJRange sp' ri d j curN sibPos.isSome) s t ∧
          NodeArrayAt t ADDR_BGS_EDGE curN res.1 ∧
          (∀ g, res.2 = some g → NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) g) ∧
          (∀ sp, sibPos = some sp → res.2.isSome = true) ∧
          c2 = .zero)
        (fun s1 p1 _ hP1 _ => by
          obtain ⟨hs1pc, _, hs1pr, hs1m, hs1nd, hs1g, hs1none, hs1some, _, _⟩ := hP1
          rw [if_neg (by omega : ¬ j + 1 < curN)] at hs1pc
          have hs1edge := hedge_ext s1 p1.1 hs1m hs1nd
          rw [hj1_eq] at hs1edge
          have hs1narr := hnarr_ext s1 p1.2 hs1m hs1g hs1some
          refine (SimRun.of_steps_val ((p1.1 :: acc).reverse, p1.2.orElse (fun _ => sv)) (Steps.refl s1)).conseq le_rfl ?_
          rintro t res c2 ⟨rfl, rfl, rfl⟩ _
          refine ⟨hs1pc, hs1pr, hs1m.sgWeaken hweak_one, hs1edge, hs1narr, ?_, rfl⟩
          intro sp hsp_eq
          have hsp_lt : sp < j + 1 := by have := hsib sp hsp_eq; omega
          by_cases hspj : sp = j
          · subst hspj; have := hs1some hsp_eq
            cases hm : p1.2 with | some _ => rfl | none => rw [hm] at this; simp at this
          · cases hm : p1.2 with | some _ => rfl | none => exact hsv_lt sp hsp_eq (by omega))
      refine hbind.conseq (by simp only [List.length_singleton, Nat.mul_one]; omega) ?_
      rintro t res c ⟨_, p1, c1, c2, ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _,
        ⟨htpc, htpr, htm, htedge, htnarr, htsome, rfl⟩, _, rfl⟩ _
      exact ⟨htpc, htpr, htm, htedge, htnarr, htsome,
        by simp only [List.length_singleton, Nat.mul_one, ExecCost.add, ExecCost.zero] at *; omega,
        by simp only [List.length_singleton, Nat.mul_one, ExecCost.add, ExecCost.zero] at *; omega⟩
    | cons nd2 rest2 =>
      simp only [List.length_cons] at hjlen ⊢
      have hbind := hone.bind
        (ideal₂ := fun p1 => bgsEdgeGuardListM pos ri owner d cap sibPos ed (j + 1) (nd2 :: rest2) (p1.1 :: acc) (p1.2.orElse (fun _ => sv)))
        (m₂ := (110 + 19 * cap) * (rest2.length + 1))
        (P₂ := fun _ p1 _ t res c2 =>
          t.pc = base + 0x358#64 ∧
          RegsPreserved bboJClob s t ∧
          MemEqOutside (bboJRange sp' ri d j curN sibPos.isSome) s t ∧
          NodeArrayAt t ADDR_BGS_EDGE curN res.1 ∧
          (∀ g, res.2 = some g → NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * narrIdx)) g) ∧
          (∀ sp, sibPos = some sp → res.2.isSome = true) ∧
          c2.steps ≤ (110 + 19 * cap) * (rest2.length + 1) ∧
          c2.cycles ≤ (110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) * (rest2.length + 1))
        (fun s1 p1 _ hP1 _ => by
          obtain ⟨hs1pc, hs1_27, hs1pr, hs1m, hs1nd, hs1g, hs1none, hs1some, _, _⟩ := hP1
          rw [if_pos (by omega : j + 1 < curN)] at hs1pc
          have hs1cur : NodeArrayAt s1 ADDR_BGS_CUR curN allCur := hcur.of_memEqOutside hs1m (by simp [ADDR_BGS_CUR]; omega)
            (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            · rcases hr with rfl | rfl | rfl | rfl <;> [left; left; right; right] <;> (simp [ADDR_BGS_CUR]; try omega)
                            · rcases hr with rfl | rfl <;> [left; right] <;> (simp [ADDR_BGS_CUR]; try omega))
          have hs1edge := hedge_ext s1 p1.1 hs1m hs1nd
          have hs1narr := hnarr_ext s1 p1.2 hs1m hs1g hs1some
          have hs1ed : sibPos.isSome = true → s1.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed := fun ha =>
            (hs1m _ (fun r hr => by
              have hdn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)).toNat = 0x1240 + 8 * d := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_DIGS]; omega
              split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              · rcases hr with rfl | rfl | rfl | rfl <;> [right; left; left; left] <;> (rw [hdn]; omega)
              · rcases hr with rfl | rfl <;> [right; left] <;> (rw [hdn]; omega))).trans (hedmem ha)
          have hrec := ih (j + 1) (p1.1 :: acc) (p1.2.orElse (fun _ => sv))
            (by simp; omega) (by simp [hacclen]) (by simp)
            (fun i hi => by have := hmatch (i + 1) (by simp at hi ⊢; omega); simpa [show j + (i + 1) = j + 1 + i by omega] using this)
            (fun sp hsp_eq hsp_lt => by
              by_cases hspj : sp = j
              · subst hspj; have := hs1some hsp_eq
                cases hm : p1.2 with | some _ => rfl | none => rw [hm] at this; simp at this
              · cases hm : p1.2 with | some _ => rfl | none => exact hsv_lt sp hsp_eq (by omega))
            (fun sp hsp_eq hsp_ge => by
              have hnej : sibPos ≠ some j := by rw [hsp_eq]; simp; omega
              rw [hs1none hnej, Option.orElse_none]; exact hsv_ge sp hsp_eq (by omega))
            (fun hnone => by
              have hnej : sibPos ≠ some j := by rw [hnone]; simp
              rw [hs1none hnej, Option.orElse_none]; exact hsv_none hnone)
            s1 hs1pc hs1cur hs1edge hs1narr
            ((hs1pr .x2 (by decide)).trans hsp) ((hs1pr .x8 (by decide)).trans h8)
            ((hs1pr .x20 (by decide)).trans h20) ((hs1pr .x22 (by decide)).trans h22)
            ((hs1pr .x24 (by decide)).trans h24) ((hs1pr .x25 (by decide)).trans h25)
            ((hs1pr .x26 (by decide)).trans h26) hs1_27 hs1ed
          refine hrec.conseq (by simp) ?_
          rintro t res c2 ⟨htpc, htpr1, htm1, htedge, htnarr, htsome, hst2, hcyc2⟩ _
          have htm_all : MemEqOutside (bboJRange sp' ri d j curN sibPos.isSome) s t := by
            have h2 : MemEqOutside (bboJRange sp' ri d j curN sibPos.isSome) s1 t := htm1.sgWeaken (by
              intro r hr; unfold bboJRange at hr ⊢
              split_ifs at hr ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              · rcases hr with rfl | rfl | rfl | rfl
                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
              · rcases hr with rfl | rfl
                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩)
            exact (hs1m.sgWeaken hweak_one).trans h2
          exact ⟨htpc, hs1pr.sgComp htpr1, htm_all, htedge, htnarr, htsome, by simpa using hst2, by simpa using hcyc2⟩)
      have hmul_st : (110 + 19 * cap) * (rest2.length + 1 + 1) = (110 + 19 * cap) + (110 + 19 * cap) * (rest2.length + 1) := by ring
      have hmul_cy : (110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) * (rest2.length + 1 + 1) =
          (110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) + (110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) * (rest2.length + 1) := by ring
      refine hbind.conseq (by omega) ?_
      rintro t res c ⟨_, p1, c1, c2, ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _,
        ⟨htpc, htpr, htm, htedge, htnarr, htsome, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpc, htpr, htm, htedge, htnarr, htsome, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge
