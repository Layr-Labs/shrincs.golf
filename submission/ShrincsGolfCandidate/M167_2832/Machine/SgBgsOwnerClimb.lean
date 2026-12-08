import ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerMerge

/-!
# `M167_2832` BGS Owner Climb Loop (`SgBgsOwnerClimb.lean`)

Proves the outer climb loop `bbo_k_loop` (`154..264`, matching `Scheme.bgsClimbOwnerM`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerClimb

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
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerMerge

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Steps of the merges of depth `d` (none at depth 0 of rounds `1..11`). -/
def bboLvlSteps (ri d : Nat) : Nat := if ri ≠ 0 ∧ d = 0 then 0 else bboNodeSteps ri d * 2 ^ d
/-- Cycles of the merges of depth `d` (none at depth 0 of rounds `1..11`). -/
def bboLvlCycles (ri d : Nat) : Nat := if ri ≠ 0 ∧ d = 0 then 0 else bboNodeCycles ri d * 2 ^ d

/-- Exit of the climb: the epilogue in round 0, the copy of both chain ends in `bbo_top2` in rounds `1..11`. -/
def bboTopPc (ri : Nat) : Word := if ri = 0 then SG_PC_bgs_build_owner + 0x3f4#64 else SG_PC_bbo_top2 + 12#64

/-- Result of the climb in memory: the root in round 0, the two depth-0 chain ends in rounds `1..11`. -/
def bboTopAt (ri : Nat) (t : MachineState) (top : List Node) : Prop :=
  (ri = 0 → NodeAt t ADDR_BGS_CUR (top.getD 0 0)) ∧
  (ri ≠ 0 → NodeAt t ADDR_BGS_EDGE (top.getD 0 0) ∧ NodeAt t (ADDR_BGS_EDGE + 32#64) (top.getD 1 0))

/-- Exact recursive step budget for `rem` climb levels of round `ri`. -/
def bboClimbSteps (ri : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let cap := bgsRoundCap ri rem
      24 + (110 + 19 * cap) * 2 ^ (rem + 1) + bboLvlSteps ri rem + bboClimbSteps ri rem

/-- Exact recursive cycle budget for `rem` climb levels of round `ri`. -/
def bboClimbCycles (ri : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let cap := bgsRoundCap ri rem
      24 + (110 + (21 + ORACLE_QUERY_RISCV_CYCLES) * cap) * 2 ^ (rem + 1) +
        bboLvlCycles ri rem + bboClimbCycles ri rem

theorem bboClimbSteps_r11 : bboClimbSteps 11 2 ≤ 2550 := by decide
theorem bboClimbCycles_r11 : bboClimbCycles 11 2 ≤ 13802 := by decide
theorem bboClimbSteps_gl : ∀ ri : Fin 11, bboClimbSteps ri.val 4 ≤ (if ri.val = 0 then 10100 else 8500) := by decide
theorem bboClimbCycles_gl : ∀ ri : Fin 11, bboClimbCycles ri.val 4 ≤ (if ri.val = 0 then 50500 else 32540) := by decide

/-- Memory ranges touched by `bbo_k_loop` for round `ri` (`L = bgsRoundL ri`). -/
def bboClimbRange (sp' : Word) (ri L : Nat) (hasAct : Bool) : List (Nat × Nat) :=
  if hasAct then
    [(0x1000, 0x1060),
     (0x2000 + 32 * (5 + 4 * ri), 0x2000 + 32 * (5 + 4 * ri + L)),
     (0x5c200, 0x5c600),
     (sp'.toNat + 120, sp'.toNat + 144)]
  else
    [(0x1000, 0x1060), (0x5c200, 0x5c600)]

/-- Registers clobbered by `bbo_k_loop` (preserves `sp, s0..s5`). -/
def bboClimbClob : List Reg := bboLeafClob

private def bboCInitBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 142).take 1
private def bboKHeadBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 143).take 8
private def bboKSib0Blk : List (BitVec 32) := (CODE_bgs_build_owner.drop 152).take 2
private def bboKSib1Blk : List (BitVec 32) := (CODE_bgs_build_owner.drop 154).take 2
private def bboKSib2Blk : List (BitVec 32) := (CODE_bgs_build_owner.drop 156).take 1
private def bboPInitBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 215).take 2
private def bboTop2aBlk : List (BitVec 32) := (CODE_bbo_top2.drop 0).take 2
private def bboTop2bBlk : List (BitVec 32) := (CODE_bbo_top2.drop 2).take 1
private def bboKNextBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 251).take 2

shrincs_block bboCInitSym := symRun {} bboCInitBlk 0x1000#64 4
shrincs_block bboKHeadSym := symRun {} bboKHeadBlk 0x1000#64 12
shrincs_block bboKSib0Sym := symRun {} bboKSib0Blk 0x1000#64 6
shrincs_block bboKSib1Sym := symRun {} bboKSib1Blk 0x1000#64 6
shrincs_block bboKSib2Sym := symRun {} bboKSib2Blk 0x1000#64 4
shrincs_block bboPInitSym := symRun {} bboPInitBlk 0x1000#64 6
shrincs_block bboTop2aSym := symRun {} bboTop2aBlk 0x1000#64 6
shrincs_block bboTop2bSym := symRun {} bboTop2bBlk 0x1000#64 4
shrincs_block bboKNextSym := symRun {} bboKNextBlk 0x1000#64 6

private theorem bboIndepCInit : allPcIndep bboCInitBlk = true := rfl
private theorem bboIndepKHead : allPcIndep bboKHeadBlk = true := rfl
private theorem bboIndepKSib0 : allPcIndep bboKSib0Blk = true := rfl
private theorem bboIndepKSib1 : allPcIndep bboKSib1Blk = true := rfl
private theorem bboIndepKSib2 : allPcIndep bboKSib2Blk = true := rfl
private theorem bboIndepPInit : allPcIndep bboPInitBlk = true := rfl
private theorem bboIndepTop2a : allPcIndep bboTop2aBlk = true := rfl
private theorem bboIndepTop2b : allPcIndep bboTop2bBlk = true := rfl
private theorem bboIndepKNext : allPcIndep bboKNextBlk = true := rfl

private theorem bboPresCInit : regFilePreserved [.x23] bboCInitSym.res.st.regs = true := rfl
private theorem bboPresKHead : regFilePreserved [.x5, .x6, .x24] bboKHeadSym.res.st.regs = true := rfl
private theorem bboPresKSib0 : regFilePreserved [.x26] bboKSib0Sym.res.st.regs = true := rfl
private theorem bboPresKSib1 : regFilePreserved [.x26] bboKSib1Sym.res.st.regs = true := rfl
private theorem bboPresKSib2 : regFilePreserved [.x27] bboKSib2Sym.res.st.regs = true := rfl
private theorem bboPresPInit : regFilePreserved [.x22] bboPInitSym.res.st.regs = true := rfl
private theorem bboPresTop2a : regFilePreserved [.x27] bboTop2aSym.res.st.regs = true := rfl
private theorem bboPresTop2b : regFilePreserved [] bboTop2bSym.res.st.regs = true := rfl
private theorem bboPresKNext : regFilePreserved [.x23] bboKNextSym.res.st.regs = true := rfl

private theorem bboMemCInit : bboCInitSym.res.st.mem = [] := rfl
private theorem bboMemKHead : bboKHeadSym.res.st.mem = [] := rfl
private theorem bboMemKSib0 : bboKSib0Sym.res.st.mem = [] := rfl
private theorem bboMemKSib1 : bboKSib1Sym.res.st.mem = [] := rfl
private theorem bboMemKSib2 : bboKSib2Sym.res.st.mem = [] := rfl
private theorem bboMemPInit : bboPInitSym.res.st.mem = [] := rfl
private theorem bboMemTop2a : bboTop2aSym.res.st.mem = [] := rfl
private theorem bboMemTop2b : bboTop2bSym.res.st.mem = [] := rfl
private theorem bboMemKNext : bboKNextSym.res.st.mem = [] := rfl

private theorem bv_k_sib (al k : Nat) (hal : al < 16) (hk : k < 4) :
    (BitVec.ofNat 64 al >>> ((BitVec.ofNat 64 k).toNat % 64)) ^^^ 1#64 =
      BitVec.ofNat 64 ((al / 2 ^ k) ^^^ 1) := by
  have hk64 : (BitVec.ofNat 64 k).toNat % 64 = k := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [hk64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
    show (1#64 : Word).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by have hdiv : al / 2 ^ k < 16 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hal
                             have hxor : (al / 2 ^ k) ^^^ 1 < 2 ^ 5 := Nat.xor_lt_two_pow (n := 5) (by omega) (by decide)
                             omega)]

/-- `227..228` and the two branches of `bbo_top2`: go to the pair loop, or on into `bbo_top2` at depth 0 of rounds `1..11`. -/
private theorem bbo_top2_dispatch {image : Image} (hc : BgsOwnerCode image) (ri d : Nat) (hri : ri < 12) (hd : d < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x35c#64)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri) (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 5 ∧ cyc ≤ 5 ∧
      t.pc = (if ri ≠ 0 ∧ d = 0 then SG_PC_bbo_top2 + 12#64 else SG_PC_bgs_build_owner + 0x364#64) ∧
      RegsPreserved [.x22, .x27] s t ∧ MemEqOutside [] s t ∧
      t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧ t.getReg .x27 = 0#64 := by
  have hp : 2 ^ d ≤ 8 := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 3)
  have hne : ∀ n : Nat, n < 12 → n ≠ 0 → BitVec.ofNat 64 n ≠ 0#64 := fun n hn h0 h => h0 (by
    have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this)
  have hblkP := symRun_reloc bboPInitSym bboIndepPInit (CodeAt.sub hc.bbo 215 2 (by decide)) s hpc (by trivial)
  set s1 := bboPInitSym.res.st.toState s (bboPInitSym.res.pc.eval s + ((SG_PC_bgs_build_owner + 0x35c#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_bbo_top2 + 0#64 := by
    rw [SymState.toState_pc]; dsimp only [bboPInitSym.res, E.eval]; decide
  have hs1pr : RegsPreserved [.x22] s s1 := regsPreserved_of_sym bboPresPInit s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemPInit s _
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (2 ^ d) := by
    rw [SymState.toState_getReg]; dsimp only [bboPInitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_1, h22]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by rw [Nat.pow_succ]; omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hblkA := symRun_reloc bboTop2aSym bboIndepTop2a (CodeAt.sub hc.top2 0 2 (by decide)) s1 hs1pc (by trivial)
  set s2 := bboTop2aSym.res.st.toState s1 (bboTop2aSym.res.pc.eval s1 + ((SG_PC_bbo_top2 + 0#64) - 0x1000#64))
  have hs2pr1 : RegsPreserved [.x27] s1 s2 := regsPreserved_of_sym bboPresTop2a s1 _
  have hs2pr : RegsPreserved [.x22, .x27] s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty bboMemTop2a s1 _)
  have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 (2 ^ d) := (hs2pr1 .x22 (by simp)).trans hs1_22
  have hs2_27 : s2.getReg .x27 = 0#64 := by rw [SymState.toState_getReg]; rfl
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 d := (hs1pr .x24 (by simp)).trans h24
  by_cases hd0 : d = 0
  · have hs2pc : s2.pc = SG_PC_bbo_top2 + 8#64 := by
      rw [SymState.toState_pc]; dsimp only [bboTop2aSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_24, hd0]; rfl)]
      dsimp only [E.eval]; decide
    have hblkB := symRun_reloc bboTop2bSym bboIndepTop2b (CodeAt.sub hc.top2 2 1 (by decide)) s2 hs2pc (by trivial)
    set s3 := bboTop2bSym.res.st.toState s2 (bboTop2bSym.res.pc.eval s2 + ((SG_PC_bbo_top2 + 8#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [] s2 s3 := regsPreserved_of_sym bboPresTop2b s2 _
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 ri := (hs2pr .x8 (by simp)).trans h8
    refine ⟨_, _, s3, (hblkP.trans hblkA).trans hblkB,
      by dsimp only [bboPInitSym.res, bboTop2aSym.res, bboTop2bSym.res]; decide,
      by dsimp only [bboPInitSym.res, bboTop2aSym.res, bboTop2bSym.res]; decide, ?_,
      hs2pr.sgComp (hs3pr2.sgWeaken (by simp)), hs2m.trans (memEqOutside_of_sym_empty bboMemTop2b s2 _),
      (hs3pr2 .x22 (by simp)).trans hs2_22, (hs3pr2 .x27 (by simp)).trans hs2_27⟩
    rw [SymState.toState_pc]; dsimp only [bboTop2bSym.res]
    by_cases h0 : ri = 0
    · rw [if_neg (by simp [h0]), sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_8, h0]; rfl)]
      dsimp only [E.eval]; decide
    · rw [if_pos ⟨h0, hd0⟩, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_8]; simp [hne ri hri h0])]
      dsimp only [E.eval]; decide
  · refine ⟨_, _, s2, hblkP.trans hblkA, by dsimp only [bboPInitSym.res, bboTop2aSym.res]; decide,
      by dsimp only [bboPInitSym.res, bboTop2aSym.res]; decide, ?_, hs2pr, hs2m, hs2_22, hs2_27⟩
    rw [if_neg (fun h => hd0 h.2), SymState.toState_pc]; dsimp only [bboTop2aSym.res]
    rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_24]; simp [hne d (by omega) hd0])]
    dsimp only [E.eval]; decide

private theorem bbo_k_loop {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner : Nat) (activeLeaf : Option Nat) (digs : List Nat)
    (hpos : pos < 2 ^ 40) (hri : ri < 12) (how : owner < 256)
    (hact : ∀ al, activeLeaf = some al → al < 2 ^ bgsRoundL ri)
    (hdigs_le : ∀ d < bgsRoundL ri, digs.getD d 0 ≤ bgsRoundCap ri d)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ RODATA_LO) :
    let L := bgsRoundL ri
    ∀ (rem k : Nat) (cur edges : List Node),
      k + rem = L →
      0 < rem →
      edges.length = k →
      ∀ (s : MachineState),
        s.pc = SG_PC_bgs_build_owner + 0x23c#64 →
        RodataAt s →
        NodeArrayAt s ADDR_BGS_CUR (2 ^ rem) cur →
        (activeLeaf.isSome = true → BgsDigsInMem s digs (bgsShapeOf (bgsShapeIdx ri)).m) →
        (activeLeaf.isSome = true → NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + rem))) k edges) →
        s.getReg .x2 = sp' →
        s.getReg .x8 = BitVec.ofNat 64 ri →
        s.getReg .x19 = optActiveWord activeLeaf →
        s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
        s.getReg .x21 = BitVec.ofNat 64 L →
        s.getReg .x22 = BitVec.ofNat 64 (2 ^ rem) →
        s.getReg .x23 = BitVec.ofNat 64 k →
        s.getMem (sp' + 112#64) = BitVec.ofNat 64 (bgsShapeIdx ri) →
        SimRun image s (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges)
          (bboClimbSteps ri rem)
          (fun t res c =>
            t.pc = bboTopPc ri ∧
            RegsPreserved bboClimbClob s t ∧
            MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s t ∧
            bboTopAt ri t res.1 ∧
            (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) L res.2) ∧
            c.steps ≤ bboClimbSteps ri rem ∧
            c.cycles ≤ bboClimbCycles ri rem) := by
  intro L rem
  induction rem with
  | zero => intro _ _ _ _ hpos'; omega
  | succ r' ih =>
    intro k cur edges hkrem _ hedlen s hpc hro hcur hdigs hnarr hsp h8 h19 h20 h21 h22 h23 hsp112
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    have hroLo : RODATA_LO = 0xfff700 := rfl
    set base := SG_PC_bgs_build_owner
    have hL4 : L = 2 ∨ L = 4 := by
      show bgsRoundL ri = 2 ∨ bgsRoundL ri = 4; unfold bgsRoundL; split_ifs <;> simp
    have hd_eq : L - 1 - k = r' := by omega
    have hd_lt : r' < L := by omega
    have hd4 : r' < 4 := by omega
    have hcurN_le : 2 ^ (r' + 1) ≤ 16 := by
      have : r' + 1 ≤ 4 := by omega
      calc 2 ^ (r' + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) this
        _ = 16 := rfl
    have hnextN_le : 2 ^ r' ≤ 8 := by
      have : r' ≤ 3 := by omega
      calc 2 ^ r' ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) this
        _ = 8 := rfl
    have hsh : bgsShapeIdx ri < 3 := bgsShapeIdx_lt3 ri
    obtain ⟨hd_m, hcap_eq⟩ := bgsShapeOf_cap_eq ri r' hri hd_lt
    have hcap12 : bgsRoundCap ri r' ≤ 16 := by
      have hchk : ∀ (ri' : Fin 12) (d' : Fin 4), d'.val < bgsRoundL ri'.val → bgsRoundCap ri'.val d'.val ≤ 16 := by decide
      exact hchk ⟨ri, hri⟩ ⟨r', hd4⟩ hd_lt
    -- 1. bboKHead (`155..162`) + lbu (`163`) + sibPos (`164..168`) -> reach `169` (`+0x2a4`)
    have hsp112_n : (sp' + 112#64).toNat = sp'.toNat + 112 := by
      rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hblkH := symRun_reloc bboKHeadSym bboIndepKHead (CodeAt.sub hc.bbo 143 8 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, bboKHeadSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hsp]; exact bgsAccessValid8 (by rw [hsp112_n]; omega) (by rw [hsp112_n]; omega))
    set s1 := bboKHeadSym.res.st.toState s (bboKHeadSym.res.pc.eval s + ((base + 0x23c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x25c#64 := by
      rw [SymState.toState_pc]; dsimp only [bboKHeadSym.res, E.eval]
      exact bv_reloc_off base 0x23c#64 0x1020#64 0x25c#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x24] s s1 := regsPreserved_of_sym bboPresKHead s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemKHead s _
    have hsub_d : BitVec.ofNat 64 L - BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 r' := by
      rw [bv_ofNat_sub (by omega) (by omega), show (0xffffffffffffffff#64 : Word) = -(1#64) from rfl,
        ← BitVec.sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
    have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 r' := by
      rw [SymState.toState_getReg]; dsimp only [bboKHeadSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h21, h23]; exact hsub_d
    have hs1_5 : s1.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsShapeIdx ri + r') := by
      rw [SymState.toState_getReg]; dsimp only [bboKHeadSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [sh_3, hsp, hsp112, h21, h23]
      have hsh8 : BitVec.ofNat 64 (bgsShapeIdx ri) <<< 3 = BitVec.ofNat 64 (8 * bgsShapeIdx ri) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
      have hre : BitVec.ofNat 64 (bgsShapeIdx ri) <<< 3 + 16775488#64 + (BitVec.ofNat 64 L - BitVec.ofNat 64 k) + 0xffffffffffffffff#64 =
          16775488#64 + (BitVec.ofNat 64 (bgsShapeIdx ri) <<< 3 + (BitVec.ofNat 64 L - BitVec.ofNat 64 k + 0xffffffffffffffff#64)) := by abel
      rw [hre, hsh8, hsub_d, show (16775488#64 : Word) = DATA_BASE + RO_BGS_META from rfl]
      exact congrArg (DATA_BASE + RO_BGS_META + ·) (bv_ofNat_add _ _)
    -- insn 163: lbu s9, 0(t0)
    have hf163 : fetch image s1 = some (.base (.LBU .x25 .x5 0#12)) := by
      rw [CodeAt.fetch_at hc.bbo 151 0x0002cc83#32 rfl s1 hs1pc]; rfl
    have hv163 : accessValid (s1.getReg .x5 + signExtend12 0#12) 1 = true := by
      have ha : (s1.getReg .x5 + signExtend12 0#12).toNat = 0xfff940 + 8 * bgsShapeIdx ri + r' := by
        rw [hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
          show DATA_BASE + RO_BGS_META = (0xfff940#64 : Word) from rfl, BitVec.toNat_add,
          bv_ofNat_toNat_of_lt (by omega)]; simp; omega
      exact accessValid_of_nat _ 1 (by rw [ha]; omega) (Nat.mod_one _)
    have hstep163 := Steps.of_lbu hf163 hv163
    set s2 := (s1.setReg .x25 ((s1.getByte (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hs2pc : s2.pc = base + 0x260#64 := by change s1.pc + 4#64 = _; rw [hs1pc]; decide
    have hs2m : MemEqOutside [] s s2 := hs1m.trans (fun a _ => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
    have hs2pr1 : RegsPreserved [.x25] s1 s2 := fun r hr => by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hr (by simp))]
    have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (bgsRoundCap ri r') := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (by simp)
      rw [hs1ro.bgsMeta_cap (bgsShapeIdx ri) hsh r' hd_m, hcap_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    -- sibPos (`164..168`)
    set sibPos := activeLeaf.map (fun al => (al / 2 ^ k) ^^^ 1)
    have hs2_19 : s2.getReg .x19 = optActiveWord activeLeaf := (hs2pr1 .x19 (by simp)).trans ((hs1pr .x19 (by simp)).trans h19)
    have hs2_23 : s2.getReg .x23 = BitVec.ofNat 64 k := (hs2pr1 .x23 (by simp)).trans ((hs1pr .x23 (by simp)).trans h23)
    have hblkS0 := symRun_reloc bboKSib0Sym bboIndepKSib0 (CodeAt.sub hc.bbo 152 2 (by decide)) s2 hs2pc (by trivial)
    set s2a := bboKSib0Sym.res.st.toState s2 (bboKSib0Sym.res.pc.eval s2 + ((base + 0x260#64) - 0x1000#64))
    have hs2apr : RegsPreserved [.x26] s2 s2a := regsPreserved_of_sym bboPresKSib0 s2 _
    have hs2am : MemEqOutside [] s2 s2a := memEqOutside_of_sym_empty bboMemKSib0 s2 _
    obtain ⟨stSib, cycSib, s3, hstSib, hstSib_le, hcycSib_le, hs3pc, hs3pr2, hs3m2, hs3_26, hs3_27⟩ :
        ∃ stSib cycSib s3, Steps image s2 stSib cycSib s3 ∧ stSib ≤ 5 ∧ cycSib ≤ 5 ∧
          s3.pc = base + 0x274#64 ∧ RegsPreserved [.x26, .x27] s2 s3 ∧ MemEqOutside [] s2 s3 ∧
          s3.getReg .x26 = optActiveWord sibPos ∧ s3.getReg .x27 = 0#64 := by
      cases hact_eq : activeLeaf with
      | none =>
        have hs2apc : s2a.pc = base + 0x270#64 := by
          rw [SymState.toState_pc]; dsimp only [bboKSib0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_19, hact_eq]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x260#64 0x1010#64 0x270#64 (by decide)
        have hblkS2 := symRun_reloc bboKSib2Sym bboIndepKSib2 (CodeAt.sub hc.bbo 156 1 (by decide)) s2a hs2apc (by trivial)
        set s3 := bboKSib2Sym.res.st.toState s2a (bboKSib2Sym.res.pc.eval s2a + ((base + 0x270#64) - 0x1000#64))
        have hs3pr2a : RegsPreserved [.x27] s2a s3 := regsPreserved_of_sym bboPresKSib2 s2a _
        refine ⟨_, _, s3, hblkS0.trans hblkS2, by dsimp only [bboKSib0Sym.res, bboKSib2Sym.res]; decide,
          by dsimp only [bboKSib0Sym.res, bboKSib2Sym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bboKSib2Sym.res, E.eval]; exact bv_reloc_off base 0x270#64 0x1004#64 0x274#64 (by decide),
          (hs2apr.sgWeaken (by decide)).sgComp (hs3pr2a.sgWeaken (by decide)),
          hs2am.trans (memEqOutside_of_sym_empty bboMemKSib2 s2a _),
          (hs3pr2a .x26 (by simp)).trans (by rw [SymState.toState_getReg]; simp [sibPos, hact_eq, optActiveWord]; rfl),
          by rw [SymState.toState_getReg]; rfl⟩
      | some al =>
        have hal : al < 2 ^ L := hact al hact_eq
        have hal16 : al < 16 := by rcases hL4 with hL | hL <;> rw [hL] at hal <;> omega
        have hs2apc : s2a.pc = base + 0x268#64 := by
          rw [SymState.toState_pc]; dsimp only [bboKSib0Sym.res]
          have hge : BitVec.slt (BitVec.ofNat 64 al) 0#64 = false :=
            Bool.eq_false_iff.mpr (fun h => by
              rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega)] at h
              split_ifs at h <;> omega)
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_19, hact_eq]; exact hge)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x260#64 0x1008#64 0x268#64 (by decide)
        have hblkS1 := symRun_reloc bboKSib1Sym bboIndepKSib1 (CodeAt.sub hc.bbo 154 2 (by decide)) s2a hs2apc (by trivial)
        set s2b := bboKSib1Sym.res.st.toState s2a (bboKSib1Sym.res.pc.eval s2a + ((base + 0x268#64) - 0x1000#64))
        have hs2bpc : s2b.pc = base + 0x270#64 := by
          rw [SymState.toState_pc]; dsimp only [bboKSib1Sym.res, E.eval]
          exact bv_reloc_off base 0x268#64 0x1008#64 0x270#64 (by decide)
        have hs2bpr : RegsPreserved [.x26] s2a s2b := regsPreserved_of_sym bboPresKSib1 s2a _
        have hs2bm : MemEqOutside [] s2a s2b := memEqOutside_of_sym_empty bboMemKSib1 s2a _
        have hblkS2 := symRun_reloc bboKSib2Sym bboIndepKSib2 (CodeAt.sub hc.bbo 156 1 (by decide)) s2b hs2bpc (by trivial)
        set s3 := bboKSib2Sym.res.st.toState s2b (bboKSib2Sym.res.pc.eval s2b + ((base + 0x270#64) - 0x1000#64))
        have hs3pr2b : RegsPreserved [.x27] s2b s3 := regsPreserved_of_sym bboPresKSib2 s2b _
        refine ⟨_, _, s3, (hblkS0.trans hblkS1).trans hblkS2,
          by dsimp only [bboKSib0Sym.res, bboKSib1Sym.res, bboKSib2Sym.res]; decide,
          by dsimp only [bboKSib0Sym.res, bboKSib1Sym.res, bboKSib2Sym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bboKSib2Sym.res, E.eval]; exact bv_reloc_off base 0x270#64 0x1004#64 0x274#64 (by decide),
          ((hs2apr.sgComp hs2bpr).sgWeaken (by decide)).sgComp (hs3pr2b.sgWeaken (by decide)),
          (hs2am.trans hs2bm).trans (memEqOutside_of_sym_empty bboMemKSib2 s2b _),
          (hs3pr2b .x26 (by simp)).trans (by
            rw [SymState.toState_getReg]; dsimp only [bboKSib1Sym.res, RegFile.get, E.eval, BinOp.eval]
            rw [(hs2apr .x19 (by simp)).trans hs2_19, (hs2apr .x23 (by simp)).trans hs2_23, hact_eq]
            simp only [sibPos, hact_eq, Option.map_some, optActiveWord]
            exact bv_k_sib al k hal16 (by omega)),
          by rw [SymState.toState_getReg]; rfl⟩
    have hs3m : MemEqOutside [] s s3 := hs2m.trans hs3m2
    have hs3pr : RegsPreserved [.x5, .x6, .x24, .x25, .x26, .x27] s s3 :=
      ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
    -- 2. bbo_j_loop (`169..226`)
    have hsib_lt : ∀ sp, sibPos = some sp → sp < 2 ^ (r' + 1) := by
      intro sp hsp_eq
      cases hact_eq : activeLeaf with
      | none => simp [sibPos, hact_eq] at hsp_eq
      | some al =>
        simp only [sibPos, hact_eq, Option.map_some, Option.some.injEq] at hsp_eq
        subst hsp_eq
        have hal : al < 2 ^ L := hact al hact_eq
        have hdiv : al / 2 ^ k < 2 ^ (r' + 1) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, show r' + 1 + k = L by omega]; exact hal
        have h1lt : 1 < 2 ^ (r' + 1) := by
          have h2p : 2 ^ 1 ≤ 2 ^ (r' + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        exact Nat.xor_lt_two_pow hdiv h1lt
    have hjloop := bbo_j_loop_spec hc pos ri owner r' (bgsRoundCap ri r') (digs.getD r' 0) (2 ^ (r' + 1)) sibPos cur
      hpos hri how hd_lt hcap12 (hdigs_le r' hd_lt) hcurN_le hsib_lt sp' hsp8 hspLo (by omega)
      cur 0 [] none (by rw [hcur.1]; omega) rfl (by rw [hcur.1]; exact Nat.two_pow_pos _)
      (fun i _ => by simp) (fun _ _ h => by omega) (fun _ _ _ => rfl) (fun _ => rfl) s3 hs3pc
      (hcur.of_memEqOutside hs3m (by simp [ADDR_BGS_CUR, MEMORY_BYTES]; omega) (by simp))
      ⟨rfl, fun _ h => by simp at h⟩ (fun _ h => by cases h)
      ((hs3pr .x2 (by decide)).trans hsp) ((hs3pr .x8 (by decide)).trans h8)
      ((hs3pr .x20 (by decide)).trans h20) ((hs3pr .x22 (by decide)).trans h22)
      ((hs3pr2 .x24 (by simp)).trans ((hs2pr1 .x24 (by simp)).trans hs1_24))
      ((hs3pr2 .x25 (by simp)).trans hs2_25) hs3_26 hs3_27
      (fun ha => (hs3m _ (by simp)).trans ((hdigs (by cases h : activeLeaf <;> simp [sibPos, h] at ha ⊢)).2 r' hd_m))
    have hj_run := SimRun.steps_then ((hblkH.trans hstep163).trans hstSib) hjloop
    -- 3. Bind (edgeOut, saved) -> bboPInit (`227..228`) + bbo_p_loop (`229..262`) + bboKNext (`263..264`) + IH
    set cap := bgsRoundCap ri r'
    set ed := digs.getD r' 0
    have hclimb_eq : bgsClimbOwnerM pos ri owner L activeLeaf digs (r' + 1) k cur edges =
        (do let (edgeOut, saved) ← bgsEdgeGuardListM pos ri owner r' cap sibPos ed 0 cur [] none
            let nxt ← bgsLevelMergeM pos ri owner r' edgeOut
            bgsClimbOwnerM pos ri owner L activeLeaf digs r' (k + 1) nxt (saved.getD 0 :: edges)) := by
      simp [bgsClimbOwnerM, hd_eq, cap, sibPos, ed]
    rw [hclimb_eq]
    have hbind1 := hj_run.bind
      (ideal₂ := fun p1 => do
        let nxt ← bgsLevelMergeM pos ri owner r' p1.1
        bgsClimbOwnerM pos ri owner L activeLeaf digs r' (k + 1) nxt (p1.2.getD 0 :: edges))
      (m₂ := 7 + bboLvlSteps ri r' + bboClimbSteps ri r')
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = bboTopPc ri ∧
        RegsPreserved bboClimbClob s t ∧
        MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s t ∧
        bboTopAt ri t res.1 ∧
        (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) L res.2) ∧
        c2.steps ≤ 7 + bboLvlSteps ri r' + bboClimbSteps ri r' ∧
        c2.cycles ≤ 7 + bboLvlCycles ri r' + bboClimbCycles ri r')
      (fun s4 p1 _ hP4 _ => by
        obtain ⟨c4', ⟨hs4pc, hs4pr3, hs4m3, hs4edge, hs4narr, hs4some, _, _⟩, _, rfl⟩ := hP4
        have hs4pr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
            .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31] s s4 :=
          (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
        have hsib_isSome : sibPos.isSome = activeLeaf.isSome := by cases activeLeaf <;> rfl
        have hweak_j : ∀ rng ∈ bboJRange sp' ri r' 0 (2 ^ (r' + 1)) sibPos.isSome,
            ∃ rng2 ∈ bboClimbRange sp' ri L activeLeaf.isSome, rng2.1 ≤ rng.1 ∧ rng.2 ≤ rng2.2 := by
          intro rng hrng; rw [hsib_isSome] at hrng; unfold bboJRange at hrng; unfold bboClimbRange
          split_ifs at hrng ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          · rcases hrng with rfl | rfl | rfl | rfl
            · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
          · rcases hrng with rfl | rfl
            · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
        have hs4m_cl : MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s s4 :=
          (sgMemEq_nil_weaken hs3m).trans (hs4m3.sgWeaken hweak_j)
        obtain ⟨stPI, cycPI, s5, hblkPI, hstPI, hcycPI, hs5pc', hs5pr4, hs5m4, hs5_22, hs5_27⟩ :=
          bbo_top2_dispatch hc ri r' hri hd4 s4 hs4pc ((hs4pr .x8 (by decide)).trans h8) ((hs4pr .x22 (by decide)).trans h22)
            ((hs4pr3 .x24 (by decide)).trans ((hs3pr2 .x24 (by simp)).trans ((hs2pr1 .x24 (by simp)).trans hs1_24)))
        have h2pow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [Nat.pow_succ, Nat.mul_comm]
        have hs5edge : NodeArrayAt s5 ADDR_BGS_EDGE (2 * 2 ^ r') p1.1 := by
          rw [← h2pow]; exact hs4edge.of_memEqOutside hs5m4 (by simp [ADDR_BGS_EDGE, MEMORY_BYTES]; omega) (by simp)
        have hs4_edges : activeLeaf.isSome = true →
            NodeArrayAt s4 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + r'))) (k + 1) (p1.2.getD 0 :: edges) := by
          intro hact_s
          refine ⟨by simp [hedlen], fun i hi => ?_⟩
          cases i with
          | zero =>
            simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getD_cons_zero]
            cases hact_eq : activeLeaf with
            | none => rw [hact_eq] at hact_s; simp at hact_s
            | some al =>
              have hsp_some : sibPos = some ((al / 2 ^ k) ^^^ 1) := by simp [sibPos, hact_eq]
              have hp1s := hs4some _ hsp_some
              cases hp12 : p1.2 with
              | none => rw [hp12] at hp1s; simp at hp1s
              | some g => exact hs4narr g hp12
          | succ i' =>
            simp only [List.getD_cons_succ]
            have haddr_eq : ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + r')) + BitVec.ofNat 64 (32 * (i' + 1)) =
                ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + (r' + 1))) + BitVec.ofNat 64 (32 * i') := by
              rw [BitVec.add_assoc, BitVec.add_assoc]
              apply congrArg (ADDR_NARR + ·); rw [bv_ofNat_add, bv_ofNat_add]
              apply congrArg (BitVec.ofNat 64); omega
            rw [haddr_eq]
            have hna_n : (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + (r' + 1))) + BitVec.ofNat 64 (32 * i')).toNat =
                0x2000 + 32 * (5 + 4 * ri + (r' + 1)) + 32 * i' := by
              rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
              simp [ADDR_NARR]; omega
            have hna_n8 : (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + (r' + 1))) + BitVec.ofNat 64 (32 * i') + 8#64).toNat =
                0x2000 + 32 * (5 + 4 * ri + (r' + 1)) + 32 * i' + 8 := by rw [BitVec.toNat_add, hna_n]; simp; omega
            have hna_n16 : (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + (r' + 1))) + BitVec.ofNat 64 (32 * i') + 16#64).toNat =
                0x2000 + 32 * (5 + 4 * ri + (r' + 1)) + 32 * i' + 16 := by rw [BitVec.toNat_add, hna_n]; simp; omega
            exact (((hnarr hact_s).2 i' (by omega)).of_memEqOutside hs3m (by simp) (by simp) (by simp)).of_memEqOutside hs4m3
              (fun r hr => by rw [hsib_isSome, hact_s] at hr; simp [bboJRange] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;> (rw [hna_n]; omega))
              (fun r hr => by rw [hsib_isSome, hact_s] at hr; simp [bboJRange] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;> (rw [hna_n8]; omega))
              (fun r hr => by rw [hsib_isSome, hact_s] at hr; simp [bboJRange] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;> (rw [hna_n16]; omega))
        by_cases hskip : ri ≠ 0 ∧ r' = 0
        · -- Depth 0 of rounds `1..11`: no call, both chain ends stay in `ADDR_BGS_EDGE`
          obtain ⟨hri0, rfl⟩ := hskip
          rw [if_pos ⟨hri0, rfl⟩] at hs5pc'
          have hval : (do let nxt ← bgsLevelMergeM pos ri owner 0 p1.1
                          bgsClimbOwnerM pos ri owner L activeLeaf digs 0 (k + 1) nxt (p1.2.getD 0 :: edges)) =
              pure (p1.1, p1.2.getD 0 :: edges) := by
            simp [bgsLevelMergeM, hri0, bgsClimbOwnerM]
          rw [hval]
          refine (SimRun.of_steps_val (p1.1, p1.2.getD 0 :: edges) hblkPI).conseq (by omega) ?_
          rintro t res c2 ⟨rfl, rfl, rfl⟩ _
          refine ⟨by rw [hs5pc', bboTopPc, if_neg hri0],
            (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide)), hs4m_cl.trans (sgMemEq_nil_weaken hs5m4),
            ⟨fun h => absurd h hri0, fun _ => ⟨by simpa using hs5edge.2 0 (by decide), hs5edge.2 1 (by decide)⟩⟩,
            fun ha => ?_, by dsimp only; omega, by dsimp only; omega⟩
          have h4 := hs4_edges ha; rw [show k + 1 = L by omega] at h4
          exact h4.of_memEqOutside hs5m4 (by simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)
        have hs5pc : s5.pc = base + 0x364#64 := by rw [hs5pc', if_neg hskip]
        have hlvl : bgsLevelMergeM pos ri owner r' p1.1 = bgsNodeMergeListM pos ri owner r' 0 p1.1 [] := if_neg hskip
        rw [hlvl, show bboLvlSteps ri r' = bboNodeSteps ri r' * 2 ^ r' from if_neg hskip,
          show bboLvlCycles ri r' = bboNodeCycles ri r' * 2 ^ r' from if_neg hskip]
        have hploop := bbo_p_loop_spec hc pos ri owner r' (2 ^ r') p1.1 hri hd4 hnextN_le
          (2 ^ r') p1.1 [] 0 (by rw [hs4edge.1, h2pow]) (by omega) rfl (Nat.two_pow_pos r')
          (fun i _ => by simp) s5 hs5pc hs5edge ⟨rfl, fun _ h => by simp at h⟩
          ((hs5pr4 .x8 (by simp)).trans ((hs4pr .x8 (by decide)).trans h8))
          ((hs5pr4 .x20 (by simp)).trans ((hs4pr .x20 (by decide)).trans h20))
          hs5_22 ((hs5pr4 .x24 (by simp)).trans ((hs4pr3 .x24 (by decide)).trans ((hs3pr2 .x24 (by simp)).trans ((hs2pr1 .x24 (by simp)).trans hs1_24))))
          hs5_27
        have hp_run := SimRun.steps_then hblkPI hploop
        have hweak_p : ∀ rng ∈ [(0x1000, 0x1060), (0x5c200 + 32 * 0, 0x5c200 + 32 * 2 ^ r')],
            ∃ rng2 ∈ bboClimbRange sp' ri L activeLeaf.isSome, rng2.1 ≤ rng.1 ∧ rng.2 ≤ rng2.2 := by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; unfold bboClimbRange
          rcases hrng with rfl | rfl
          · split_ifs <;> exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · split_ifs
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
        cases r' with
        | zero =>
          have hri0 : ri = 0 := by by_contra h; exact hskip ⟨h, rfl⟩
          simp only [Nat.pow_zero, bgsClimbOwnerM, bboClimbSteps, bboClimbCycles, Nat.add_zero] at *
          have hp_m := hp_run.map (fun nxt => (nxt, p1.2.getD 0 :: edges))
          have hfin := hp_m.then_steps_var (M := 2)
            (Q := fun t res c2 =>
              t.pc = bboTopPc ri ∧
              RegsPreserved bboClimbClob s t ∧
              MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s t ∧
              bboTopAt ri t res.1 ∧
              (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) L res.2) ∧
              c2.steps ≤ 7 + bboNodeSteps ri 0 * 1 ∧
              c2.cycles ≤ 7 + bboNodeCycles ri 0 * 1)
            (fun s6 res c6 hP6 _ => by
              obtain ⟨nxt, ⟨c6', ⟨hs6pc, hs6pr5, hs6m5, hs6cur, hst6, hcyc6⟩, _, rfl⟩, rfl⟩ := hP6
              have hs6pr : RegsPreserved bboClimbClob s s6 :=
                ((hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))).sgComp (hs6pr5.sgWeaken (by decide))
              have hs6_21 : s6.getReg .x21 = BitVec.ofNat 64 L := (hs6pr .x21 (by decide)).trans h21
              have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 k :=
                (hs6pr5 .x23 (by decide)).trans ((hs5pr4 .x23 (by simp)).trans ((hs4pr .x23 (by decide)).trans h23))
              have hblkKN := symRun_reloc bboKNextSym bboIndepKNext (CodeAt.sub hc.bbo 251 2 (by decide)) s6 hs6pc (by trivial)
              set t := bboKNextSym.res.st.toState s6 (bboKNextSym.res.pc.eval s6 + ((base + 0x3ec#64) - 0x1000#64))
              have hk1 : s6.getReg .x23 + 1#64 = BitVec.ofNat 64 L := by
                rw [hs6_23, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show k + 1 = L by omega]
              have htpc : t.pc = base + 0x3f4#64 := by
                rw [SymState.toState_pc]; dsimp only [bboKNextSym.res]
                rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hk1, hs6_21]
                                         exact Bool.eq_false_iff.mpr (fun h => by rw [BitVec.ult_iff_toNat_lt] at h; omega))]
                dsimp only [E.eval]; exact bv_reloc_off base 0x3ec#64 0x1008#64 0x3f4#64 (by decide)
              have htm6 : MemEqOutside [] s6 t := memEqOutside_of_sym_empty bboMemKNext s6 _
              have htm_all : MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s t :=
                ((hs4m_cl.trans (sgMemEq_nil_weaken hs5m4)).trans (hs6m5.sgWeaken hweak_p)).trans (sgMemEq_nil_weaken htm6)
              have ht_edges : activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) L (p1.2.getD 0 :: edges) := by
                intro ha
                have h4 := hs4_edges ha; rw [show k + 1 = L by omega] at h4
                exact ((h4.of_memEqOutside hs5m4 (by simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)).of_memEqOutside hs6m5
                  (by simp [ADDR_NARR, MEMORY_BYTES]; omega)
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  rcases hr with rfl | rfl <;> [left; right] <;> (simp [ADDR_NARR]; try omega))).of_memEqOutside htm6
                  (by simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)
              refine ⟨2, 2, t, le_rfl, hblkKN, by rw [htpc, bboTopPc, if_pos hri0],
                hs6pr.sgComp ((regsPreserved_of_sym bboPresKNext s6 _).sgWeaken (by decide)),
                htm_all,
                ⟨fun _ => by simpa using (hs6cur.of_memEqOutside htm6 (by simp [ADDR_BGS_CUR, MEMORY_BYTES]) (by simp)).2 0 (by decide),
                 fun h => absurd hri0 h⟩, ht_edges, ?_, ?_⟩
              · dsimp only [ExecCost.add] at *; omega
              · dsimp only [ExecCost.add] at *; omega)
          rw [bind_pure_eq_map]; exact hfin.conseq (by omega) (fun _ _ _ h _ => h)
        | succ r'' =>
          have hbind2 := hp_run.bind
            (ideal₂ := fun nxt => bgsClimbOwnerM pos ri owner L activeLeaf digs (r'' + 1) (k + 1) nxt (p1.2.getD 0 :: edges))
            (m₂ := 2 + bboClimbSteps ri (r'' + 1))
            (P₂ := fun _ _ _ t res c2 =>
              t.pc = bboTopPc ri ∧
              RegsPreserved bboClimbClob s t ∧
              MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s t ∧
              bboTopAt ri t res.1 ∧
              (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) L res.2) ∧
              c2.steps ≤ 2 + bboClimbSteps ri (r'' + 1) ∧
              c2.cycles ≤ 2 + bboClimbCycles ri (r'' + 1))
            (fun s6 nxt _ hP6 _ => by
              obtain ⟨c6', ⟨hs6pc, hs6pr5, hs6m5, hs6cur, _, _⟩, _, rfl⟩ := hP6
              have hs6pr : RegsPreserved bboClimbClob s s6 :=
                ((hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))).sgComp (hs6pr5.sgWeaken (by decide))
              have hs6_21 : s6.getReg .x21 = BitVec.ofNat 64 L := (hs6pr .x21 (by decide)).trans h21
              have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 (2 ^ (r'' + 1)) := (hs6pr5 .x22 (by decide)).trans hs5_22
              have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 k :=
                (hs6pr5 .x23 (by decide)).trans ((hs5pr4 .x23 (by simp)).trans ((hs4pr .x23 (by decide)).trans h23))
              have hblkKN := symRun_reloc bboKNextSym bboIndepKNext (CodeAt.sub hc.bbo 251 2 (by decide)) s6 hs6pc (by trivial)
              set s7 := bboKNextSym.res.st.toState s6 (bboKNextSym.res.pc.eval s6 + ((base + 0x3ec#64) - 0x1000#64))
              have hk1 : s6.getReg .x23 + 1#64 = BitVec.ofNat 64 (k + 1) := by
                rw [hs6_23, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have hs7pc : s7.pc = base + 0x23c#64 := by
                rw [SymState.toState_pc]; dsimp only [bboKNextSym.res]
                have hult : BitVec.ult (s6.getReg .x23 + 1#64) (s6.getReg .x21) = true := by
                  rw [hk1, hs6_21, BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
                rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult)]
                dsimp only [E.eval]; exact bv_reloc_off base 0x3ec#64 0xe50#64 0x23c#64 (by decide)
              have hs7pr6 : RegsPreserved [.x23] s6 s7 := regsPreserved_of_sym bboPresKNext s6 _
              have hs7m6 : MemEqOutside [] s6 s7 := memEqOutside_of_sym_empty bboMemKNext s6 _
              have hs7pr : RegsPreserved bboClimbClob s s7 := hs6pr.sgComp (hs7pr6.sgWeaken (by decide))
              have hs7m : MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s s7 :=
                ((hs4m_cl.trans (sgMemEq_nil_weaken hs5m4)).trans (hs6m5.sgWeaken hweak_p)).trans (sgMemEq_nil_weaken hs7m6)
              have hdisj_cl : ∀ a : Nat, (0x1060 ≤ a ∧ a < 0x2000) ∨ (sp'.toNat ≤ a ∧ a < sp'.toNat + 120) ∨ RODATA_LO ≤ a →
                  ∀ rng ∈ bboClimbRange sp' ri L activeLeaf.isSome, a < rng.1 ∨ rng.2 ≤ a := by
                intro a ha rng hrng; unfold bboClimbRange at hrng; have : RODATA_LO = 0xfff700 := rfl
                split_ifs at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                · rcases hrng with rfl | rfl | rfl | rfl <;> omega
                · rcases hrng with rfl | rfl <;> omega
              have hs7_edges : activeLeaf.isSome = true →
                  NodeArrayAt s7 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri + (r'' + 1)))) (k + 1) (p1.2.getD 0 :: edges) := fun ha =>
                (((hs4_edges ha).of_memEqOutside hs5m4 (by simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)).of_memEqOutside hs6m5
                  (by simp [ADDR_NARR, MEMORY_BYTES]; omega)
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  rcases hr with rfl | rfl <;> [left; right] <;> (simp [ADDR_NARR]; try omega))).of_memEqOutside hs7m6
                  (by simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)
              have hrec := ih (k + 1) nxt (p1.2.getD 0 :: edges) (by omega) (by omega) (by simp [hedlen])
                s7 hs7pc
                (hro.of_memEqOutside hs7m (fun rng hrng => by
                  have : RODATA_LO = 0xfff700 := rfl; unfold bboClimbRange at hrng
                  split_ifs at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  · rcases hrng with rfl | rfl | rfl | rfl <;> omega
                  · rcases hrng with rfl | rfl <;> omega))
                (hs6cur.of_memEqOutside hs7m6 (by simp [ADDR_BGS_CUR, MEMORY_BYTES]; omega) (by simp))
                (fun ha => (hdigs ha).of_memEqOutside (by
                  rcases (show bgsShapeIdx ri = 0 ∨ bgsShapeIdx ri = 1 ∨ bgsShapeIdx ri = 2 by omega) with hs | hs | hs <;>
                    simp [hs, bgsShapeOf, shape0, shapeM, shapeL])
                  hs7m (fun rng hrng => by unfold bboClimbRange at hrng; rw [ha] at hrng; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrng
                                           rcases hrng with rfl | rfl | rfl | rfl <;> omega))
                hs7_edges ((hs7pr .x2 (by decide)).trans hsp) ((hs7pr .x8 (by decide)).trans h8)
                ((hs7pr .x19 (by decide)).trans h19) ((hs7pr .x20 (by decide)).trans h20)
                ((hs7pr .x21 (by decide)).trans h21) ((hs7pr6 .x22 (by simp)).trans hs6_22)
                (by rw [SymState.toState_getReg]; dsimp only [bboKNextSym.res, RegFile.get, E.eval, BinOp.eval]; exact hk1)
                ((hs7m (sp' + 112#64) (hdisj_cl (sp' + 112#64).toNat (Or.inr (Or.inl (by rw [hsp112_n]; omega))))).trans hsp112)
              refine (SimRun.steps_then hblkKN hrec).conseq (by dsimp only [bboKNextSym.res]; omega) ?_
              rintro t res c2 ⟨c2', ⟨htpc, htpr7, htm7, htcur, htnarr, hstR, hcycR⟩, _, rfl⟩ _
              exact ⟨htpc, hs7pr.sgComp htpr7, hs7m.trans htm7, htcur, htnarr,
                by dsimp only [ExecCost.add, bboKNextSym.res] at *; omega,
                by dsimp only [ExecCost.add, bboKNextSym.res] at *; omega⟩)
          refine hbind2.conseq (by omega) ?_
          rintro t res c2 ⟨_, nxt, ca, cb, ⟨ca', ⟨_, _, _, _, hsta, hcyca⟩, _, rfl⟩, _,
            ⟨htpc, htpr, htm, htcur, htnarr, hstb, hcycb⟩, _, rfl⟩ _
          exact ⟨htpc, htpr, htm, htcur, htnarr,
            by dsimp only [ExecCost.add] at *; omega,
            by dsimp only [ExecCost.add] at *; omega⟩)
    refine hbind1.conseq (by rw [hcur.1]; dsimp only [bboKHeadSym.res, bboClimbSteps, cap]; omega) ?_
    rintro t res c ⟨_, p1, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
      ⟨htpc, htpr, htm, htcur, htnarr, hst2, hcyc2⟩, _, rfl⟩ _
    rw [hcur.1] at hst1 hcyc1
    exact ⟨htpc, htpr, htm, htcur, htnarr,
      by dsimp only [ExecCost.add, bboKHeadSym.res, bboClimbSteps, cap] at *; omega,
      by dsimp only [ExecCost.add, bboKHeadSym.res, bboClimbCycles, cap] at *; omega⟩

/-- Full BGS owner climb (`bbo_climb_init` .. `bbo_k_loop` end, `154..264`, `base + 0x268` → `base + 0x424`). -/
theorem bbo_climb_spec {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner : Nat) (activeLeaf : Option Nat) (digs : List Nat) (cur : List Node)
    (hpos : pos < 2 ^ 40) (hri : ri < 12) (how : owner < 256)
    (hact : ∀ al, activeLeaf = some al → al < 2 ^ bgsRoundL ri)
    (hdigs_le : ∀ d < bgsRoundL ri, digs.getD d 0 ≤ bgsRoundCap ri d)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x238#64)
    (hro : RodataAt s)
    (hcur : NodeArrayAt s ADDR_BGS_CUR (2 ^ bgsRoundL ri) cur)
    (hdigs : activeLeaf.isSome = true → BgsDigsInMem s digs (bgsShapeOf (bgsShapeIdx ri)).m)
    (hsp : s.getReg .x2 = sp')
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (h19 : s.getReg .x19 = optActiveWord activeLeaf)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ bgsRoundL ri))
    (hsp112 : s.getMem (sp' + 112#64) = BitVec.ofNat 64 (bgsShapeIdx ri)) :
    let L := bgsRoundL ri
    SimRun image s (bgsClimbOwnerM pos ri owner L activeLeaf digs L 0 cur [])
      (1 + bboClimbSteps ri L)
      (fun t res c =>
        t.pc = bboTopPc ri ∧
        RegsPreserved bboClimbClob s t ∧
        MemEqOutside (bboClimbRange sp' ri L activeLeaf.isSome) s t ∧
        bboTopAt ri t res.1 ∧
        (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) L res.2) ∧
        c.steps ≤ 1 + bboClimbSteps ri L ∧
        c.cycles ≤ 1 + bboClimbCycles ri L) := by
  set base := SG_PC_bgs_build_owner
  have hLpos : 0 < bgsRoundL ri := by unfold bgsRoundL; split_ifs <;> decide
  have h2L : 2 ^ bgsRoundL ri ≤ 16 := by unfold bgsRoundL; split_ifs <;> decide
  have hblk0 := symRun_reloc bboCInitSym bboIndepCInit (CodeAt.sub hc.bbo 142 1 (by decide)) s hpc (by trivial)
  set s0 := bboCInitSym.res.st.toState s (bboCInitSym.res.pc.eval s + ((base + 0x238#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x23c#64 := by
    rw [SymState.toState_pc]; dsimp only [bboCInitSym.res, E.eval]
    exact bv_reloc_off base 0x238#64 0x1004#64 0x23c#64 (by decide)
  have hs0pr : RegsPreserved [.x23] s s0 := regsPreserved_of_sym bboPresCInit s _
  have hs0m : MemEqOutside [] s s0 := memEqOutside_of_sym_empty bboMemCInit s _
  have hk := bbo_k_loop hc pos ri owner activeLeaf digs hpos hri how hact hdigs_le sp' hsp8 hspLo hspHi
    (bgsRoundL ri) 0 cur [] (by omega) hLpos rfl s0 hs0pc (hro.of_memEqOutside hs0m (by simp))
    (hcur.of_memEqOutside hs0m (by simp [ADDR_BGS_CUR, MEMORY_BYTES]; omega) (by simp))
    (fun ha => (hdigs ha).of_memEqOutside (by rcases (show bgsShapeIdx ri = 0 ∨ bgsShapeIdx ri = 1 ∨ bgsShapeIdx ri = 2 by have := bgsShapeIdx_lt3 ri; omega) with hs | hs | hs <;> simp [hs, bgsShapeOf, shape0, shapeM, shapeL]) hs0m (by simp))
    (fun _ => ⟨rfl, fun _ h => by simp at h⟩)
    ((hs0pr .x2 (by simp)).trans hsp) ((hs0pr .x8 (by simp)).trans h8)
    ((hs0pr .x19 (by simp)).trans h19) ((hs0pr .x20 (by simp)).trans h20)
    ((hs0pr .x21 (by simp)).trans h21) ((hs0pr .x22 (by simp)).trans h22)
    (by rw [SymState.toState_getReg]; rfl) ((hs0m _ (by simp)).trans hsp112)
  refine (SimRun.steps_then hblk0 hk).conseq (by dsimp only [bboCInitSym.res]; omega) ?_
  rintro t res c ⟨c', ⟨htpc, htpr, htm, htcur, htnarr, hst, hcyc⟩, _, rfl⟩ _
  exact ⟨htpc, (hs0pr.sgWeaken (by decide)).sgComp htpr, (sgMemEq_nil_weaken hs0m).trans htm, htcur, htnarr,
    by dsimp only [ExecCost.add, bboCInitSym.res] at *; omega,
    by dsimp only [ExecCost.add, bboCInitSym.res] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerClimb
