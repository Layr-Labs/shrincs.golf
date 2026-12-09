import ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerR11
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerGL
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerClimb

/-!
# `M167_2832` BGS Owner Build Proof (`BgsBuildOwnerProof.lean`)

Proves `bgsBuildOwner_spec` (`0..288` of `CODE_bgs_build_owner`), matching
`Scheme.bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.BgsBuildOwnerProof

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
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerR11
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerGL
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerEdge
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerClimb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Step budget for `bgs_build_owner` in round `ri`. -/
def bboMaxSteps (ri : Nat) : Nat := if ri = 11 then 4900 else if ri = 0 then 11200 else 9600

/-- Cycle budget for `bgs_build_owner` in round `ri`. -/
def bboMaxCycles (ri : Nat) : Nat := if ri = 11 then 26800 else if ri = 0 then 54000 else 35700

/-- Bytes written at `outPtr`: one node in round 0, a 64-byte slot (nodes at 0 and 32) in rounds `1..11`. -/
def bboOutLen (ri : Nat) : Nat := if ri = 0 then 24 else 56

/-- Memory ranges modified by `bgs_build_owner` for round `ri`. -/
def bboRange (sp outPtr : Word) (ri : Nat) (hasAct : Bool) : List (Nat × Nat) :=
  if hasAct then
    if ri = 11 then
      [(0x1000, 0x1060), (0x2000, 0x2018), (0x2000 + 32 * 52, 0x2000 + 32 * 54),
       (outPtr.toNat, outPtr.toNat + bboOutLen ri), (0x5c200, 0x5c600), (sp.toNat - 144, sp.toNat)]
    else
      [(0x1000, 0x1060), (0x2000 + 32 * (8 + 4 * ri), 0x2000 + 32 * (8 + 4 * ri + 4)),
       (outPtr.toNat, outPtr.toNat + bboOutLen ri), (0x5c200, 0x5c600), (sp.toNat - 144, sp.toNat)]
  else
    [(0x1000, 0x1060), (outPtr.toNat, outPtr.toNat + bboOutLen ri), (0x5c200, 0x5c600), (sp.toNat - 144, sp.toNat)]

private theorem bv_add_ne_of_ne (x a b : Word) (h : a ≠ b) : x + a ≠ x + b :=
  fun heq => h (by have := congrArg (fun w => w - x) heq; simpa [BitVec.add_comm] using this)

private theorem sp_neg_off_toNat (sp c : Word) (k : Nat) (hspLo : 0xf0100 ≤ sp.toNat)
    (hc : c + 144#64 = BitVec.ofNat 64 k) (hk : k ≤ 144) :
    (sp + c).toNat = sp.toNat - 144 + k := by
  have heq : sp + c = (sp - 144#64) + BitVec.ofNat 64 k := by
    rw [← hc, BitVec.sub_eq_add_neg]; abel
  rw [heq, BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega),
    show (144#64 : Word).toNat = 144 from rfl, bv_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by have := sp.isLt; omega)]

private def bboProl0aBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 0).take 8
private def bboProl0bBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 8).take 11
private def bboProl1Blk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 19).take 8
private def bboSh0Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 27).take 2
private def bboChk11Blk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 29).take 2
private def bboSh2Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 31).take 2
private def bboShOkBlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 33).take 3
private def bboOutCurBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 265).take 2
private def bboOutTopBlk : List (BitVec 32) := (CODE_bbo_top2.drop 3).take 10
private def bboOutStBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 267).take 7
private def bboEpilBlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 274).take 14

shrincs_block bboProl0aSym := symRun {} bboProl0aBlk 0x1000#64 12
shrincs_block bboProl0bSym := symRun {} bboProl0bBlk 0x1000#64 16
shrincs_block bboProl1Sym  := symRun {} bboProl1Blk  0x1000#64 12
shrincs_block bboSh0Sym    := symRun {} bboSh0Blk    0x1000#64 6
shrincs_block bboChk11Sym  := symRun {} bboChk11Blk  0x1000#64 6
shrincs_block bboSh2Sym    := symRun {} bboSh2Blk    0x1000#64 6
shrincs_block bboShOkSym   := symRun {} bboShOkBlk   0x1000#64 6
shrincs_block bboOutCurSym := symRun {} bboOutCurBlk 0x1000#64 6
shrincs_block bboOutTopSym := symRun {} bboOutTopBlk 0x1000#64 14
shrincs_block bboOutStSym  := symRun {} bboOutStBlk  0x1000#64 14
shrincs_block bboEpilSym   := symRun {} bboEpilBlk   0x1000#64 18

private theorem bboIndepProl0a : allPcIndep bboProl0aBlk = true := rfl
private theorem bboIndepProl0b : allPcIndep bboProl0bBlk = true := rfl
private theorem bboIndepProl1  : allPcIndep bboProl1Blk  = true := rfl
private theorem bboIndepSh0    : allPcIndep bboSh0Blk    = true := rfl
private theorem bboIndepChk11  : allPcIndep bboChk11Blk  = true := rfl
private theorem bboIndepSh2    : allPcIndep bboSh2Blk    = true := rfl
private theorem bboIndepShOk   : allPcIndep bboShOkBlk   = true := rfl
private theorem bboIndepOutCur : allPcIndep bboOutCurBlk = true := rfl
private theorem bboIndepOutTop : allPcIndep bboOutTopBlk = true := rfl
private theorem bboIndepOutSt  : allPcIndep bboOutStBlk  = true := rfl
private theorem bboIndepEpil   : allPcIndep bboEpilBlk   = true := rfl

private theorem bboPresProl0a : regFilePreserved [.x2] bboProl0aSym.res.st.regs = true := rfl
private theorem bboPresProl0b : regFilePreserved [.x8, .x9, .x18, .x19] bboProl0bSym.res.st.regs = true := rfl
private theorem bboPresProl1  : regFilePreserved [.x5, .x6, .x7, .x20, .x21] bboProl1Sym.res.st.regs = true := rfl
private theorem bboPresSh0   : regFilePreserved [.x5] bboSh0Sym.res.st.regs = true := rfl
private theorem bboPresChk11 : regFilePreserved [.x6] bboChk11Sym.res.st.regs = true := rfl
private theorem bboPresSh2   : regFilePreserved [.x5, .x21] bboSh2Sym.res.st.regs = true := rfl
private theorem bboPresShOk  : regFilePreserved [.x6] bboShOkSym.res.st.regs = true := rfl
private theorem bboPresOutCur : regFilePreserved [.x5] bboOutCurSym.res.st.regs = true := rfl
private theorem bboPresOutTop : regFilePreserved [.x5, .x6, .x7, .x28, .x29] bboOutTopSym.res.st.regs = true := rfl
private theorem bboPresOutSt : regFilePreserved [.x6, .x7, .x28, .x29] bboOutStSym.res.st.regs = true := rfl
private theorem bboPresEpil  : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] bboEpilSym.res.st.regs = true := rfl

private theorem bboMemProl1 : bboProl1Sym.res.st.mem = [] := rfl
private theorem bboMemSh0   : bboSh0Sym.res.st.mem   = [] := rfl
private theorem bboMemChk11 : bboChk11Sym.res.st.mem = [] := rfl
private theorem bboMemSh2   : bboSh2Sym.res.st.mem   = [] := rfl
private theorem bboMemOutCur : bboOutCurSym.res.st.mem = [] := rfl
private theorem bboMemEpil  : bboEpilSym.res.st.mem  = [] := rfl

/-- Saved register frame for `bgs_build_owner` (`sp' + 0..104`). -/
private def bboFrameSaved (s s_cur : MachineState) (sp' outPtr : Word) : Prop :=
  s_cur.getMem sp'            = s.getReg .x1  ∧
  s_cur.getMem (sp' + 8#64)   = s.getReg .x8  ∧
  s_cur.getMem (sp' + 16#64)  = s.getReg .x9  ∧
  s_cur.getMem (sp' + 24#64)  = s.getReg .x18 ∧
  s_cur.getMem (sp' + 32#64)  = s.getReg .x19 ∧
  s_cur.getMem (sp' + 40#64)  = s.getReg .x20 ∧
  s_cur.getMem (sp' + 48#64)  = s.getReg .x21 ∧
  s_cur.getMem (sp' + 56#64)  = s.getReg .x22 ∧
  s_cur.getMem (sp' + 64#64)  = s.getReg .x23 ∧
  s_cur.getMem (sp' + 72#64)  = s.getReg .x24 ∧
  s_cur.getMem (sp' + 80#64)  = s.getReg .x25 ∧
  s_cur.getMem (sp' + 88#64)  = s.getReg .x26 ∧
  s_cur.getMem (sp' + 96#64)  = s.getReg .x27 ∧
  s_cur.getMem (sp' + 104#64) = outPtr

private theorem bboFrameSaved_of_memEq {ranges : List (Nat × Nat)} {s s1 s2 : MachineState}
    {sp' outPtr : Word} (hspHi : sp'.toNat + 144 ≤ 0x1000000)
    (hf : bboFrameSaved s s1 sp' outPtr) (hm : MemEqOutside ranges s1 s2)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ sp'.toNat ∨ sp'.toNat + 112 ≤ rng.1) :
    bboFrameSaved s s2 sp' outPtr := by
  have hget : ∀ off : Nat, off ≤ 104 → s2.getMem (sp' + BitVec.ofNat 64 off) = s1.getMem (sp' + BitVec.ofNat 64 off) := fun off hoff =>
    hm _ (fun rng hrng => by
      have ha : (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hdisj rng hrng with h1 | h2 <;> [right; left] <;> (rw [ha]; omega))
  have h0 : s2.getMem sp' = s1.getMem sp' := by simpa using hget 0 (by omega)
  exact ⟨h0.trans hf.1, (hget 8 (by omega)).trans hf.2.1, (hget 16 (by omega)).trans hf.2.2.1,
    (hget 24 (by omega)).trans hf.2.2.2.1, (hget 32 (by omega)).trans hf.2.2.2.2.1,
    (hget 40 (by omega)).trans hf.2.2.2.2.2.1, (hget 48 (by omega)).trans hf.2.2.2.2.2.2.1,
    (hget 56 (by omega)).trans hf.2.2.2.2.2.2.2.1, (hget 64 (by omega)).trans hf.2.2.2.2.2.2.2.2.1,
    (hget 72 (by omega)).trans hf.2.2.2.2.2.2.2.2.2.1, (hget 80 (by omega)).trans hf.2.2.2.2.2.2.2.2.2.2.1,
    (hget 88 (by omega)).trans hf.2.2.2.2.2.2.2.2.2.2.2.1, (hget 96 (by omega)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hget 104 (by omega)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem bbo_prologue {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner : Nat) (nrBase outPtr sp : Word) (activeLeaf : Option Nat)
    (hpos : pos < 2 ^ 40) (hri : ri < 12) (how : owner < 256)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner)
    (hpos_m : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ri)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 owner)
    (ha2 : s.getReg .x12 = nrBase)
    (ha3 : s.getReg .x13 = optActiveWord activeLeaf)
    (ha4 : s.getReg .x14 = outPtr) :
    let sp' := sp + 0xffffffffffffff70#64
    ∃ st cyc s_end,
      Steps image s st cyc s_end ∧ st ≤ 35 ∧ cyc ≤ 35 ∧
      s_end.pc = SG_PC_bgs_build_owner + (if ri = 11 then 0x90#64 else 0x1e8#64) ∧
      s_end.getReg .x2  = sp' ∧
      s_end.getReg .x3  = s.getReg .x3 ∧
      s_end.getReg .x4  = s.getReg .x4 ∧
      s_end.getReg .x8  = BitVec.ofNat 64 ri ∧
      s_end.getReg .x9  = BitVec.ofNat 64 owner ∧
      s_end.getReg .x18 = nrBase ∧
      s_end.getReg .x19 = optActiveWord activeLeaf ∧
      s_end.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s_end.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri) ∧
      s_end.getMem (sp' + 112#64) = BitVec.ofNat 64 (bgsShapeIdx ri) ∧
      bboFrameSaved s s_end sp' outPtr ∧
      MemEqOutside [(sp.toNat - 144, sp.toNat)] s s_end := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_bgs_build_owner
  set sp' := sp + 0xffffffffffffff70#64
  have hsp'_n : sp'.toNat = sp.toNat - 144 := by
    have h := sp_neg_off_toNat sp 0xffffffffffffff70#64 0 hspLo rfl (by decide)
    dsimp only [sp']; omega
  have hsp_off_eq : ∀ off : Word, sp' + off = sp + (0xffffffffffffff70#64 + off) := fun off => by
    dsimp only [sp']; rw [BitVec.add_assoc]
  have hsp'_off : ∀ off : Nat, off ≤ 104 → (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hval_sp : ∀ (c : Word) (k : Nat), c + 144#64 = BitVec.ofNat 64 k → k ≤ 48 → k % 8 = 0 →
      accessValid (sp + c) 8 = true := fun c k hc hk hk8 =>
    bgsAccessValid8 (by rw [sp_neg_off_toNat sp c k hspLo hc (by omega)]; omega)
      (by rw [sp_neg_off_toNat sp c k hspLo hc (by omega)]; omega)
  have hval_sp' : ∀ k : Nat, k ≤ 104 → k % 8 = 0 → accessValid (sp' + BitVec.ofNat 64 k) 8 = true := fun k hk hk8 =>
    bgsAccessValid8 (by rw [hsp'_off k hk]; omega) (by rw [hsp'_off k hk]; omega)
  -- 1a. bboProl0a (`0..7`: `addi sp` + `sd` at `0..48`)
  have hblk0a := symRun_reloc bboProl0aSym bboIndepProl0a (CodeAt.sub hc.bbo 0 8 (by decide)) s (by simpa using hpc)
    (by dsimp only [Result.obligs, Oblig.all, bboProl0aSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp]
        exact ⟨hval_sp _ 48 rfl (by decide) rfl, hval_sp _ 40 rfl (by decide) rfl,
               hval_sp _ 32 rfl (by decide) rfl, hval_sp _ 24 rfl (by decide) rfl,
               hval_sp _ 16 rfl (by decide) rfl, hval_sp _ 8 rfl (by decide) rfl,
               hval_sp _ 0 rfl (by decide) rfl⟩)
  set s0a := bboProl0aSym.res.st.toState s (bboProl0aSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs0apc : s0a.pc = base + 0x20#64 := by
    rw [SymState.toState_pc]; dsimp only [bboProl0aSym.res, E.eval]
    exact bv_reloc_off base 0#64 0x1020#64 0x20#64 (by decide)
  have hs0apr : RegsPreserved [.x2] s s0a := regsPreserved_of_sym bboPresProl0a s _
  have hs0a_sp : s0a.getReg .x2 = sp' := by
    rw [SymState.toState_getReg]; dsimp only [bboProl0aSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs0am : MemEqOutside [(sp.toNat - 144, sp.toNat)] s s0a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboProl0aSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hkill : ∀ (c : Word) (k : Nat), c + 144#64 = BitVec.ofNat 64 k → k ≤ 48 → a = sp + c → False := fun c k hc hk heq => by
      subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [sp_neg_off_toNat sp c k hspLo hc (by omega)] at h; omega)
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hsp]; intro heq
       first | exact hkill _ 48 rfl (by decide) heq | exact hkill _ 40 rfl (by decide) heq
             | exact hkill _ 32 rfl (by decide) heq | exact hkill _ 24 rfl (by decide) heq
             | exact hkill _ 16 rfl (by decide) heq | exact hkill _ 8 rfl (by decide) heq
             | exact hkill _ 0 rfl (by decide) heq)
  have hne_sp : ∀ (c1 c2 : Word), c1 ≠ c2 → sp + c1 ≠ sp + c2 := bv_add_ne_of_ne sp
  have hne_sp' : ∀ (c1 c2 : Word), c1 ≠ c2 → sp' + c1 ≠ sp' + c2 := bv_add_ne_of_ne sp'
  have hs0a_48 : s0a.getMem (sp' + 48#64) = s.getReg .x21 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bboProl0aSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0a_40 : s0a.getMem (sp' + 40#64) = s.getReg .x20 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bboProl0aSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0a_32 : s0a.getMem (sp' + 32#64) = s.getReg .x19 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bboProl0aSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0a_24 : s0a.getMem (sp' + 24#64) = s.getReg .x18 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bboProl0aSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0a_16 : s0a.getMem (sp' + 16#64) = s.getReg .x9 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bboProl0aSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0a_8 : s0a.getMem (sp' + 8#64) = s.getReg .x8 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bboProl0aSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0a_0 : s0a.getMem sp' = s.getReg .x1 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0aSym.res, sp']
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; rfl
  -- 1b. bboProl0b (`8..18`: `sd` at `56..104` + 4 `mv`)
  have hblk0b := symRun_reloc bboProl0bSym bboIndepProl0b (CodeAt.sub hc.bbo 8 11 (by decide)) s0a hs0apc
    (by dsimp only [Result.obligs, Oblig.all, bboProl0bSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs0a_sp]
        exact ⟨hval_sp' 104 (by decide) rfl, hval_sp' 96 (by decide) rfl,
               hval_sp' 88 (by decide) rfl, hval_sp' 80 (by decide) rfl,
               hval_sp' 72 (by decide) rfl, hval_sp' 64 (by decide) rfl,
               hval_sp' 56 (by decide) rfl⟩)
  set s1 := bboProl0bSym.res.st.toState s0a (bboProl0bSym.res.pc.eval s0a + ((base + 0x20#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x4c#64 := by
    rw [SymState.toState_pc]; dsimp only [bboProl0bSym.res, E.eval]
    exact bv_reloc_off base 0x20#64 0x102c#64 0x4c#64 (by decide)
  have hs1pr0b : RegsPreserved [.x8, .x9, .x18, .x19] s0a s1 := regsPreserved_of_sym bboPresProl0b s0a _
  have hs1pr : RegsPreserved [.x2, .x8, .x9, .x18, .x19] s s1 :=
    (hs0apr.sgWeaken (by decide)).sgComp (hs1pr0b.sgWeaken (by decide))
  have hs1m0b_lo : MemEqOutside [(sp'.toNat + 56, sp'.toNat + 112)] s0a s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboProl0bSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hkill : ∀ k : Nat, 56 ≤ k → k ≤ 104 → a = sp' + BitVec.ofNat 64 k → False := fun k hk1 hk2 heq => by
      subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hsp'_off k (by omega)] at h; omega)
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 104 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 96 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 88 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 80 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 72 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 64 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hkill 56 (by decide) (by decide)
  have hs1m : MemEqOutside [(sp.toNat - 144, sp.toNat)] s s1 :=
    hs0am.trans (hs1m0b_lo.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩))
  have hs1_lo : ∀ k : Nat, k ≤ 48 → s1.getMem (sp' + BitVec.ofNat 64 k) = s0a.getMem (sp' + BitVec.ofNat 64 k) := fun k hk =>
    hs1m0b_lo _ (fun r hr => by simp at hr; subst hr; left; rw [hsp'_off k (by omega)]; omega)
  have hs1_104 : s1.getMem (sp' + 104#64) = outPtr := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact (hs0apr .x14 (by simp)).trans ha4
  have hs1_96 : s1.getMem (sp' + 96#64) = s.getReg .x27 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact hs0apr .x27 (by simp)
  have hs1_88 : s1.getMem (sp' + 88#64) = s.getReg .x26 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact hs0apr .x26 (by simp)
  have hs1_80 : s1.getMem (sp' + 80#64) = s.getReg .x25 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact hs0apr .x25 (by simp)
  have hs1_72 : s1.getMem (sp' + 72#64) = s.getReg .x24 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact hs0apr .x24 (by simp)
  have hs1_64 : s1.getMem (sp' + 64#64) = s.getReg .x23 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact hs0apr .x23 (by simp)
  have hs1_56 : s1.getMem (sp' + 56#64) = s.getReg .x22 := by
    rw [SymState.toState_getMem]; dsimp only [bboProl0bSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0a_sp])]
    exact hs0apr .x22 (by simp)
  have hs1_frame : bboFrameSaved s s1 sp' outPtr :=
    ⟨(show s1.getMem sp' = s0a.getMem sp' by simpa using hs1_lo 0 (by omega)).trans hs0a_0,
     (hs1_lo 8 (by omega)).trans hs0a_8, (hs1_lo 16 (by omega)).trans hs0a_16,
     (hs1_lo 24 (by omega)).trans hs0a_24, (hs1_lo 32 (by omega)).trans hs0a_32,
     (hs1_lo 40 (by omega)).trans hs0a_40, (hs1_lo 48 (by omega)).trans hs0a_48,
     hs1_56, hs1_64, hs1_72, hs1_80, hs1_88, hs1_96, hs1_104⟩
  have hs1_sp : s1.getReg .x2 = sp' := (hs1pr0b .x2 (by simp)).trans hs0a_sp
  have hs1_8  : s1.getReg .x8  = BitVec.ofNat 64 ri := by rw [SymState.toState_getReg]; dsimp only [bboProl0bSym.res, RegFile.get, E.eval]; exact (hs0apr .x10 (by simp)).trans ha0
  have hs1_9  : s1.getReg .x9  = BitVec.ofNat 64 owner := by rw [SymState.toState_getReg]; dsimp only [bboProl0bSym.res, RegFile.get, E.eval]; exact (hs0apr .x11 (by simp)).trans ha1
  have hs1_18 : s1.getReg .x18 = nrBase := by rw [SymState.toState_getReg]; dsimp only [bboProl0bSym.res, RegFile.get, E.eval]; exact (hs0apr .x12 (by simp)).trans ha2
  have hs1_19 : s1.getReg .x19 = optActiveWord activeLeaf := by rw [SymState.toState_getReg]; dsimp only [bboProl0bSym.res, RegFile.get, E.eval]; exact (hs0apr .x13 (by simp)).trans ha3
  have hblk0 := hblk0a.trans hblk0b
  -- 2. bboProl1 (`19..26`)
  have hblk1 := symRun_reloc bboProl1Sym bboIndepProl1 (CodeAt.sub hc.bbo 19 8 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, bboProl1Sym.res, Oblig.holds, Addr.eval, E.eval])
  set s2 := bboProl1Sym.res.st.toState s1 (bboProl1Sym.res.pc.eval s1 + ((base + 0x4c#64) - 0x1000#64))
  have hs2pr1 : RegsPreserved [.x5, .x6, .x7, .x20, .x21] s1 s2 := regsPreserved_of_sym bboPresProl1 s1 _
  have hs2m1 : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty bboMemProl1 s1 _
  have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    rw [SymState.toState_getReg]; dsimp only [bboProl1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_48, hs1_9, hs1m ADDR_POS (by intro r hr; simp at hr; subst hr; left; simp [ADDR_POS]; omega), hpos_m]
    exact bgsWord1_or_eq pos owner hpos (by omega)
  have hs2_8  : s2.getReg .x8 = BitVec.ofNat 64 ri := (hs2pr1 .x8 (by simp)).trans hs1_8
  have hs2_21 : s2.getReg .x21 = 4#64 := by rw [SymState.toState_getReg]; rfl
  have hs2_5  : s2.getReg .x5  = 1#64 := by rw [SymState.toState_getReg]; rfl
  -- 3. Shape & L dispatch (`27..32`) -> reach `33` (`+0x84`)
  obtain ⟨stSh, cycSh, s3, hstSh, hstSh_le, hcycSh_le, hs3pc, hs3pr2, hs3m2, hs3_5, hs3_21⟩ :
      ∃ stSh cycSh s3, Steps image s2 stSh cycSh s3 ∧ stSh ≤ 4 ∧ cycSh ≤ 4 ∧
        s3.pc = base + 0x84#64 ∧ RegsPreserved [.x5, .x6, .x21] s2 s3 ∧ MemEqOutside [] s2 s3 ∧
        s3.getReg .x5 = BitVec.ofNat 64 (bgsShapeIdx ri) ∧ s3.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri) := by
    by_cases hri0 : ri = 0
    · subst hri0
      have hs2pc : s2.pc = base + 0x6c#64 := by
        rw [SymState.toState_pc]; dsimp only [bboProl1Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_8]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x4c#64 0x1020#64 0x6c#64 (by decide)
      have hblkS0 := symRun_reloc bboSh0Sym bboIndepSh0 (CodeAt.sub hc.bbo 27 2 (by decide)) s2 hs2pc (by trivial)
      set s3 := bboSh0Sym.res.st.toState s2 (bboSh0Sym.res.pc.eval s2 + ((base + 0x6c#64) - 0x1000#64))
      have hs3pr : RegsPreserved [.x5] s2 s3 := regsPreserved_of_sym bboPresSh0 s2 _
      refine ⟨_, _, s3, hblkS0, by dsimp only [bboSh0Sym.res]; decide, by dsimp only [bboSh0Sym.res]; decide,
        by rw [SymState.toState_pc]; dsimp only [bboSh0Sym.res, E.eval]; exact bv_reloc_off base 0x6c#64 0x1018#64 0x84#64 (by decide),
        hs3pr.sgWeaken (by decide), memEqOutside_of_sym_empty bboMemSh0 s2 _,
        by rw [SymState.toState_getReg]; rfl, (hs3pr .x21 (by simp)).trans hs2_21⟩
    · have hne0 : BitVec.ofNat 64 ri ≠ 0#64 := fun h => hri0 (by have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this)
      have hs2pc : s2.pc = base + 0x74#64 := by
        rw [SymState.toState_pc]; dsimp only [bboProl1Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_8]; simp [hne0])]
        dsimp only [E.eval]; exact bv_reloc_off base 0x4c#64 0x1028#64 0x74#64 (by decide)
      have hblkC11 := symRun_reloc bboChk11Sym bboIndepChk11 (CodeAt.sub hc.bbo 29 2 (by decide)) s2 hs2pc (by trivial)
      set s2a := bboChk11Sym.res.st.toState s2 (bboChk11Sym.res.pc.eval s2 + ((base + 0x74#64) - 0x1000#64))
      have hs2apr : RegsPreserved [.x6] s2 s2a := regsPreserved_of_sym bboPresChk11 s2 _
      have hs2am : MemEqOutside [] s2 s2a := memEqOutside_of_sym_empty bboMemChk11 s2 _
      by_cases hri11 : ri = 11
      · subst hri11
        have hs2apc : s2a.pc = base + 0x7c#64 := by
          rw [SymState.toState_pc]; dsimp only [bboChk11Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_8]; rfl)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x74#64 0x1008#64 0x7c#64 (by decide)
        have hblkS2 := symRun_reloc bboSh2Sym bboIndepSh2 (CodeAt.sub hc.bbo 31 2 (by decide)) s2a hs2apc (by trivial)
        set s3 := bboSh2Sym.res.st.toState s2a (bboSh2Sym.res.pc.eval s2a + ((base + 0x7c#64) - 0x1000#64))
        have hs3pr : RegsPreserved [.x5, .x21] s2a s3 := regsPreserved_of_sym bboPresSh2 s2a _
        refine ⟨_, _, s3, hblkC11.trans hblkS2, by dsimp only [bboChk11Sym.res, bboSh2Sym.res]; decide,
          by dsimp only [bboChk11Sym.res, bboSh2Sym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bboSh2Sym.res, E.eval]; exact bv_reloc_off base 0x7c#64 0x1008#64 0x84#64 (by decide),
          (hs2apr.sgWeaken (by decide)).sgComp (hs3pr.sgWeaken (by decide)),
          hs2am.trans (memEqOutside_of_sym_empty bboMemSh2 s2a _),
          by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl⟩
      · have hne11 : BitVec.ofNat 64 ri ≠ 11#64 := fun h => hri11 (by have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this)
        refine ⟨_, _, s2a, hblkC11, by dsimp only [bboChk11Sym.res]; decide, by dsimp only [bboChk11Sym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bboChk11Sym.res]
             rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_8]; simp [hne11])]
             dsimp only [E.eval]; exact bv_reloc_off base 0x74#64 0x1010#64 0x84#64 (by decide),
          hs2apr.sgWeaken (by decide), hs2am,
          (hs2apr .x5 (by simp)).trans (by rw [hs2_5]; simp [bgsShapeIdx, hri0, hri11]),
          (hs2apr .x21 (by simp)).trans (by rw [hs2_21]; simp [bgsRoundL, hri11])⟩
  -- 4. bboShOk (`33..35`) -> reach `+0x90` (`ri = 11`) or `+0x1e8` (`ri < 11`)
  have hs3_sp : s3.getReg .x2 = sp' := (hs3pr2 .x2 (by simp)).trans ((hs2pr1 .x2 (by simp)).trans hs1_sp)
  have hs3_8  : s3.getReg .x8 = BitVec.ofNat 64 ri := (hs3pr2 .x8 (by simp)).trans hs2_8
  have hsp112_n : (sp' + 112#64).toNat = sp'.toNat + 112 := by
    rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hblkOk := symRun_reloc bboShOkSym bboIndepShOk (CodeAt.sub hc.bbo 33 3 (by decide)) s3 hs3pc
    (by dsimp only [Result.obligs, Oblig.all, bboShOkSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_sp]; exact bgsAccessValid8 (by rw [hsp112_n]; omega) (by rw [hsp112_n]; omega))
  set s4 := bboShOkSym.res.st.toState s3 (bboShOkSym.res.pc.eval s3 + ((base + 0x84#64) - 0x1000#64))
  have hs4pr3 : RegsPreserved [.x6] s3 s4 := regsPreserved_of_sym bboPresShOk s3 _
  have hs4m3 : MemEqOutside [(sp.toNat - 144, sp.toNat)] s3 s4 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboShOkSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs3_sp]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hsp112_n] at h; omega)
  have hs4pc : s4.pc = base + (if ri = 11 then 0x90#64 else 0x1e8#64) := by
    rw [SymState.toState_pc]; dsimp only [bboShOkSym.res]
    by_cases h11 : ri = 11
    · rw [if_pos h11, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_8, h11]; rfl)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x84#64 0x100c#64 0x90#64 (by decide)
    · have hne11 : BitVec.ofNat 64 ri ≠ 11#64 := fun h => h11 (by have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this)
      rw [if_neg h11, sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_8]; simp [hne11])]
      dsimp only [E.eval]; exact bv_reloc_off base 0x84#64 0x1164#64 0x1e8#64 (by decide)
  have hs4_112 : s4.getMem (sp' + 112#64) = BitVec.ofNat 64 (bgsShapeIdx ri) := by
    rw [SymState.toState_getMem]; dsimp only [bboShOkSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs3_sp])]; exact hs3_5
  have hs4_frame : bboFrameSaved s s4 sp' outPtr := by
    have hf3 : bboFrameSaved s s3 sp' outPtr := bboFrameSaved_of_memEq (by omega) hs1_frame (hs2m1.trans hs3m2) (by simp)
    have hne112 : ∀ off : Nat, off ≤ 104 → sp' + BitVec.ofNat 64 off ≠ sp' + 112#64 := fun off hoff =>
      bv_add_ne_of_ne sp' _ _ (fun h => by have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega)
    have hm4_le : MemEqOutside [(sp'.toNat + 112, sp'.toNat + 120)] s3 s4 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboShOkSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [hs3_sp]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hsp112_n] at h; omega)
    exact bboFrameSaved_of_memEq (by omega) hf3 hm4_le (fun r hr => by simp at hr; subst hr; right; omega)
  refine ⟨_, _, s4, ((hblk0.trans hblk1).trans hstSh).trans hblkOk,
    by dsimp only [bboProl0aSym.res, bboProl0bSym.res, bboProl1Sym.res, bboShOkSym.res]; omega,
    by dsimp only [bboProl0aSym.res, bboProl0bSym.res, bboProl1Sym.res, bboShOkSym.res]; omega,
    hs4pc, (hs4pr3 .x2 (by simp)).trans hs3_sp,
    (hs4pr3 .x3 (by simp)).trans ((hs3pr2 .x3 (by simp)).trans ((hs2pr1 .x3 (by simp)).trans (hs1pr .x3 (by simp)))),
    (hs4pr3 .x4 (by simp)).trans ((hs3pr2 .x4 (by simp)).trans ((hs2pr1 .x4 (by simp)).trans (hs1pr .x4 (by simp)))),
    (hs4pr3 .x8 (by simp)).trans hs3_8,
    (hs4pr3 .x9 (by simp)).trans ((hs3pr2 .x9 (by simp)).trans ((hs2pr1 .x9 (by simp)).trans hs1_9)),
    (hs4pr3 .x18 (by simp)).trans ((hs3pr2 .x18 (by simp)).trans ((hs2pr1 .x18 (by simp)).trans hs1_18)),
    (hs4pr3 .x19 (by simp)).trans ((hs3pr2 .x19 (by simp)).trans ((hs2pr1 .x19 (by simp)).trans hs1_19)),
    (hs4pr3 .x20 (by simp)).trans ((hs3pr2 .x20 (by simp)).trans hs2_20),
    (hs4pr3 .x21 (by simp)).trans hs3_21, hs4_112, hs4_frame,
    ((hs1m.trans (sgMemEq_nil_weaken hs2m1)).trans (sgMemEq_nil_weaken hs3m2)).trans hs4m3⟩

/-- From `+0x42c` (`267..288`): copy the node at `src` (in `x5`) to `outPtr`, then return. -/
private theorem bbo_epilogue {image : Image} (hc : BgsOwnerCode image)
    (sp sp' outPtr src : Word) (rt : Node) (s0 s : MachineState)
    (hsp' : sp' = sp + 0xffffffffffffff70#64)
    (hsp0 : s0.getReg .x2 = sp)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hout8 : outPtr.toNat % 8 = 0) (houtHi : outPtr.toNat + 24 ≤ 0xf0000)
    (hsrc8 : src.toNat % 8 = 0) (hsrcHi : src.toNat + 24 ≤ 0xf0000)
    (hpc : s.pc = SG_PC_bgs_build_owner + 0x42c#64)
    (h5 : s.getReg .x5 = src)
    (hsp_s : s.getReg .x2 = sp')
    (h3 : s.getReg .x3 = s0.getReg .x3) (h4 : s.getReg .x4 = s0.getReg .x4)
    (hcur0 : NodeAt s src rt)
    (hframe : bboFrameSaved s0 s sp' outPtr) :
    ∃ t : MachineState,
      Steps image s 22 22 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 t ∧
      t.getReg .x2 = sp ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 24)] s t ∧
      NodeAt t outPtr rt := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_bgs_build_owner
  have hsp'_n : sp'.toNat = sp.toNat - 144 := by
    rw [hsp', show (0xffffffffffffff70#64 : Word) = -(144#64) from rfl, ← BitVec.sub_eq_add_neg,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  have hsp'_off : ∀ off : Nat, off ≤ 104 → (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hout_off : ∀ off : Nat, off ≤ 16 → (outPtr + BitVec.ofNat 64 off).toNat = outPtr.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsrc_off : ∀ off : Nat, off ≤ 16 → (src + BitVec.ofNat 64 off).toNat = src.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hblkO := symRun_reloc bboOutStSym bboIndepOutSt (CodeAt.sub hc.bbo 267 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bboOutStSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2, h5, BitVec.add_zero, BitVec.add_zero]
        exact ⟨bgsAccessValid8 (by rw [hout_off 16 (by omega)]; omega) (by rw [hout_off 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [hout_off 8 (by omega)]; omega) (by rw [hout_off 8 (by omega)]; omega),
               bgsAccessValid8 (by omega) (by omega),
               bgsAccessValid8 (by rw [hsp'_off 104 (by omega)]; omega) (by rw [hsp'_off 104 (by omega)]; omega),
               bgsAccessValid8 (by rw [hsrc_off 16 (by omega)]; omega) (by rw [hsrc_off 16 (by omega)]; omega),
               bgsAccessValid8 (by rw [hsrc_off 8 (by omega)]; omega) (by rw [hsrc_off 8 (by omega)]; omega),
               bgsAccessValid8 (by omega) (by omega)⟩)
  set s1 := bboOutStSym.res.st.toState s (bboOutStSym.res.pc.eval s + ((base + 0x42c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x448#64 := by
    rw [SymState.toState_pc]; dsimp only [bboOutStSym.res, E.eval]
    exact bv_reloc_off base 0x42c#64 0x101c#64 0x448#64 (by decide)
  have hs1pr : RegsPreserved [.x6, .x7, .x28, .x29] s s1 := regsPreserved_of_sym bboPresOutSt s _
  have hs1m : MemEqOutside [(outPtr.toNat, outPtr.toNat + 24)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboOutStSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;>
        (dsimp only at h; (first | rw [hout_off 16 (by omega)] at h | rw [hout_off 8 (by omega)] at h | rw [BitVec.add_zero] at h); omega))
  have hs1_out : NodeAt s1 outPtr rt := by
    have hne1 : outPtr ≠ outPtr + 16#64 := fun h => by have := congrArg BitVec.toNat h; rw [hout_off 16 (by omega)] at this; omega
    have hne2 : outPtr ≠ outPtr + 8#64 := fun h => by have := congrArg BitVec.toNat h; rw [hout_off 8 (by omega)] at this; omega
    have hne3 : outPtr + 8#64 ≠ outPtr + 16#64 := fun h => by have := congrArg BitVec.toNat h; rw [hout_off 8 (by omega), hout_off 16 (by omega)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [bboOutStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hne1),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hne2),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2, BitVec.add_zero])]
      dsimp only [E.eval, Addr.eval]; rw [h5]; exact hcur0.1
    · rw [SymState.toState_getMem]; dsimp only [bboOutStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hne3),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2])]
      dsimp only [E.eval, Addr.eval]; rw [h5]; exact hcur0.2.1
    · rw [SymState.toState_getMem]; dsimp only [bboOutStSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hframe.2.2.2.2.2.2.2.2.2.2.2.2.2])]
      dsimp only [E.eval, Addr.eval]; rw [h5]; exact hcur0.2.2
  have hs1_sp : s1.getReg .x2 = sp' := (hs1pr .x2 (by simp)).trans hsp_s
  have hs1_frame : bboFrameSaved s0 s1 sp' outPtr := bboFrameSaved_of_memEq (by omega) hframe hs1m
    (fun r hr => by simp at hr; subst hr; left; omega)
  have hval_e : ∀ c : Nat, c ≤ 96 → c % 8 = 0 → accessValid (sp' + BitVec.ofNat 64 c) 8 = true := fun c hc hc8 =>
    bgsAccessValid8 (by rw [hsp'_off c (by omega)]; omega) (by rw [hsp'_off c (by omega)]; omega)
  have hblkE := symRun_reloc bboEpilSym bboIndepEpil (CodeAt.sub hc.bbo 274 14 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, bboEpilSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_sp, BitVec.add_zero]
        exact ⟨hval_e 96 (by decide) rfl, hval_e 88 (by decide) rfl, hval_e 80 (by decide) rfl,
               hval_e 72 (by decide) rfl, hval_e 64 (by decide) rfl, hval_e 56 (by decide) rfl,
               hval_e 48 (by decide) rfl, hval_e 40 (by decide) rfl, hval_e 32 (by decide) rfl,
               hval_e 24 (by decide) rfl, hval_e 16 (by decide) rfl, hval_e 8 (by decide) rfl,
               bgsAccessValid8 (by omega) (by omega)⟩)
  set s2 := bboEpilSym.res.st.toState s1 (bboEpilSym.res.pc.eval s1 + ((base + 0x448#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0x480#64 := by
    rw [SymState.toState_pc]; dsimp only [bboEpilSym.res, E.eval]
    exact bv_reloc_off base 0x448#64 0x1038#64 0x480#64 (by decide)
  have hs2m : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty bboMemEpil s1 _
  have hs2pr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s1 s2 :=
    regsPreserved_of_sym bboPresEpil s1 _
  have hret := Steps.of_ret hc.bbo 288 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hs2_1 : s2.getReg .x1 = s0.getReg .x1 := by
    rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]
    rw [hs1_sp]; exact hs1_frame.1
  have ht_sp : t.getReg .x2 = sp := by
    dsimp only [t]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
    dsimp only [bboEpilSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1_sp, hsp']
    rw [BitVec.add_assoc, show (0xffffffffffffff70#64 + 144#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have ht_pr : RegsPreserved callerClob s0 t := by
    intro r hr
    have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨
        r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
      revert hr; cases r <;> decide
    dsimp only [t]; rw [MachineState.getReg_setPC]
    rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [MachineState.getReg]
    · rw [← MachineState.getReg_setPC (s := s2) (r := .x2)]; exact ht_sp.trans hsp0.symm
    · exact (hs2pr .x3 (by simp)).trans ((hs1pr .x3 (by simp)).trans h3)
    · exact (hs2pr .x4 (by simp)).trans ((hs1pr .x4 (by simp)).trans h4)
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bboEpilSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_sp]; exact hs1_frame.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htm_ret : MemEqOutside [] s2 t := fun a _ => by dsimp only [t]; rw [MachineState.getMem_setPC]
  have htm : MemEqOutside [(outPtr.toNat, outPtr.toNat + 24)] s t :=
    (hs1m.trans (sgMemEq_nil_weaken hs2m)).trans (sgMemEq_nil_weaken htm_ret)
  have htout : NodeAt t outPtr rt :=
    (hs1_out.of_memEqOutside hs2m (by simp) (by simp) (by simp)).of_memEqOutside
      htm_ret (by simp) (by simp) (by simp)
  have htpc : t.pc = s0.getReg .x1 &&& ~~~1#64 := by
    dsimp only [t, MachineState.setPC]; rw [hs2_1]
  refine ⟨t, (hblkO.trans hblkE).trans hret, htpc, ht_pr, ht_sp, htm, htout⟩

/-- Both exits of the climb up to the return: the root from `ADDR_BGS_CUR` (round 0), or both chain ends from
    `ADDR_BGS_EDGE` through `bbo_top2` (rounds `1..11`). -/
private theorem bbo_top_epilogue {image : Image} (hc : BgsOwnerCode image)
    (ri : Nat) (sp sp' outPtr : Word) (top : List Node) (s0 s : MachineState)
    (hsp' : sp' = sp + 0xffffffffffffff70#64)
    (hsp0 : s0.getReg .x2 = sp)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hout8 : outPtr.toNat % 8 = 0)
    (hout_bd : if ri = 0 then 0x5c000 ≤ outPtr.toNat ∧ outPtr.toNat + 24 ≤ 0x5c200
      else 0xa0000 ≤ outPtr.toNat ∧ outPtr.toNat + 56 ≤ 0xa8000)
    (hpc : s.pc = bboTopPc ri)
    (hsp_s : s.getReg .x2 = sp')
    (h3 : s.getReg .x3 = s0.getReg .x3) (h4 : s.getReg .x4 = s0.getReg .x4)
    (htop : bboTopAt ri s top)
    (hframe : bboFrameSaved s0 s sp' outPtr) :
    ∃ (n : Nat) (t : MachineState),
      n ≤ 32 ∧ Steps image s n n t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 t ∧
      t.getReg .x2 = sp ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + bboOutLen ri)] s t ∧
      NodeAt t outPtr (top.getD 0 0) ∧
      (ri ≠ 0 → NodeAt t (outPtr + 32#64) (top.getD 1 0)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hsp'_n : sp'.toNat = sp.toNat - 144 := by
    rw [hsp', show (0xffffffffffffff70#64 : Word) = -(144#64) from rfl, ← BitVec.sub_eq_add_neg,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  by_cases h0 : ri = 0
  · rw [if_pos h0] at hout_bd; rw [bboTopPc, if_pos h0] at hpc
    have hblk := symRun_reloc bboOutCurSym bboIndepOutCur (CodeAt.sub hc.bbo 265 2 (by decide)) s hpc (by trivial)
    set s1 := bboOutCurSym.res.st.toState s (bboOutCurSym.res.pc.eval s + ((SG_PC_bgs_build_owner + 0x424#64) - 0x1000#64))
    have hs1pc : s1.pc = SG_PC_bgs_build_owner + 0x42c#64 := by
      rw [SymState.toState_pc]; dsimp only [bboOutCurSym.res, E.eval]; decide
    have hpr : RegsPreserved [.x5] s s1 := regsPreserved_of_sym bboPresOutCur s _
    have hm : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemOutCur s _
    obtain ⟨t, hst, htpc, htpr, htsp, htm, htn⟩ := bbo_epilogue hc sp sp' outPtr ADDR_BGS_CUR (top.getD 0 0) s0 s1 hsp' hsp0 hsp8 hspLo hspHi
      hout8 (by omega) (by decide) (by decide) hs1pc (by rw [SymState.toState_getReg]; rfl) ((hpr .x2 (by simp)).trans hsp_s)
      ((hpr .x3 (by simp)).trans h3) ((hpr .x4 (by simp)).trans h4)
      ((htop.1 h0).of_memEqOutside hm (by simp) (by simp) (by simp)) (bboFrameSaved_of_memEq (by omega) hframe hm (by simp))
    refine ⟨_, t, ?_, hblk.trans hst, htpc, htpr, htsp, ?_, htn, fun h => absurd h0 h⟩
    · dsimp only [bboOutCurSym.res]; decide
    · rw [bboOutLen, if_pos h0]; exact (sgMemEq_nil_weaken hm).trans htm
  · rw [if_neg h0] at hout_bd; rw [bboTopPc, if_neg h0] at hpc
    obtain ⟨hl, hr⟩ := htop.2 h0
    have hr := nodeAt_32 hr
    have hout : s.getMem (sp' + 104#64) = outPtr := hframe.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hsp104 : (sp' + 104#64).toNat = sp'.toNat + 104 := by
      rw [BitVec.toNat_add, show (104#64 : Word).toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]
    have ho : ∀ off : Nat, off ≤ 48 → (outPtr + BitVec.ofNat 64 off).toNat = outPtr.toNat + off := fun off hoff => by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv : ∀ off : Nat, off ≤ 48 → off % 8 = 0 → accessValid (outPtr + BitVec.ofNat 64 off) 8 = true := fun off hoff h8 =>
      bgsAccessValid8 (by rw [ho off hoff]; omega) (by rw [ho off hoff]; omega)
    have hblk := symRun_reloc bboOutTopSym bboIndepOutTop (CodeAt.sub hc.top2 3 10 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, bboOutTopSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hsp_s, hout]
          exact ⟨hv 48 (by decide) rfl, hv 40 (by decide) rfl, hv 32 (by decide) rfl,
            bgsAccessValid8 (by rw [hsp104]; omega) (by rw [hsp104]; omega)⟩)
    set s1 := bboOutTopSym.res.st.toState s (bboOutTopSym.res.pc.eval s + ((SG_PC_bbo_top2 + 12#64) - 0x1000#64))
    have hs1pc : s1.pc = SG_PC_bgs_build_owner + 0x42c#64 := by
      rw [SymState.toState_pc]; dsimp only [bboOutTopSym.res, E.eval]; decide
    have hpr : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := regsPreserved_of_sym bboPresOutTop s _
    have hm : MemEqOutside [(outPtr.toNat + 32, outPtr.toNat + 56)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboOutTopSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;>
          (dsimp only at h; (first | rw [ho 48 (by omega)] at h | rw [ho 40 (by omega)] at h | rw [ho 32 (by omega)] at h); omega))
    have hne : ∀ a b : Word, a ≠ b → outPtr + a ≠ outPtr + b := bv_add_ne_of_ne outPtr
    have hs1r : NodeAt s1 (outPtr + 32#64) (top.getD 1 0) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [SymState.toState_getMem]; dsimp only [bboOutTopSym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout]; exact hne _ _ (by decide)),
            sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout]; exact hne _ _ (by decide)),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout])]
        exact hr.1
      · rw [show outPtr + 32#64 + 8#64 = outPtr + 40#64 by rw [BitVec.add_assoc]; rfl, SymState.toState_getMem]; dsimp only [bboOutTopSym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout]; exact hne _ _ (by decide)),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout])]
        exact hr.2.1
      · rw [show outPtr + 32#64 + 16#64 = outPtr + 48#64 by rw [BitVec.add_assoc]; rfl, SymState.toState_getMem]; dsimp only [bboOutTopSym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_s, hout])]
        exact hr.2.2
    obtain ⟨t, hst, htpc, htpr, htsp, htm, htn⟩ := bbo_epilogue hc sp sp' outPtr ADDR_BGS_EDGE (top.getD 0 0) s0 s1 hsp' hsp0 hsp8 hspLo hspHi
      hout8 (by omega) (by decide) (by decide) hs1pc (by rw [SymState.toState_getReg]; rfl) ((hpr .x2 (by simp)).trans hsp_s)
      ((hpr .x3 (by simp)).trans h3) ((hpr .x4 (by simp)).trans h4)
      (hl.of_memEqOutside hm (fun r hr => by simp at hr; subst hr; left; simp [ADDR_BGS_EDGE]; omega)
        (fun r hr => by simp at hr; subst hr; left; simp [ADDR_BGS_EDGE]; omega)
        (fun r hr => by simp at hr; subst hr; left; simp [ADDR_BGS_EDGE]; omega))
      (bboFrameSaved_of_memEq (by omega) hframe hm (fun r hr => by simp at hr; subst hr; left; omega))
    refine ⟨_, t, ?_, hblk.trans hst, htpc, htpr, htsp, ?_, htn, fun _ => ?_⟩
    · dsimp only [bboOutTopSym.res]; decide
    · rw [bboOutLen, if_neg h0]
      exact (hm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by simp, le_rfl⟩)).trans
        (htm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by simp⟩))
    · exact hs1r.of_memEqOutside htm (fun r hr => by simp at hr; subst hr; right; rw [ho 32 (by omega)]; omega)
        (fun r hr => by simp at hr; subst hr; right; rw [BitVec.add_assoc, show (32#64 + 8#64 : Word) = BitVec.ofNat 64 40 from rfl, ho 40 (by omega)]; omega)
        (fun r hr => by simp at hr; subst hr; right; rw [BitVec.add_assoc, show (32#64 + 16#64 : Word) = BitVec.ofNat 64 48 from rfl, ho 48 (by omega)]; omega)

/-- Full specification of `bgs_build_owner` (`SG_PC_bgs_build_owner`):
    matches `Scheme.bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs`. -/
theorem bgsBuildOwner_spec {image : Image} (hc : BgsOwnerCode image)
    (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List (Node × Node))
    (activeLeaf : Option Nat) (digs : List Nat) (nrBase outPtr sp : Word)
    (hpos : pos < 2 ^ 40) (hri : ri < 12) (how : owner < 256)
    (hact : ∀ al, activeLeaf = some al → al < 2 ^ bgsRoundL ri)
    (hdigs_le : ∀ d (hd : d < (bgsShapeOf (bgsShapeIdx ri)).m),
      digs.getD d 0 ≤ (bgsShapeOf (bgsShapeIdx ri)).caps ⟨d, hd⟩)
    (hnr_valid : ri < 11 → nrBase.toNat % 8 = 0 ∧ 0xa0000 ≤ nrBase.toNat ∧ nrBase.toNat + 64 * 256 ≤ 0xa8000)
    (hout8 : outPtr.toNat % 8 = 0)
    (hout_bd : if ri = 0 then 0x5c000 ≤ outPtr.toNat ∧ outPtr.toNat + 24 ≤ 0x5c200
      else 0xa0000 ≤ outPtr.toNat ∧ outPtr.toNat + 56 ≤ 0xa8000)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner)
    (hro : RodataAt s)
    (hsk : SkSeedInMem s skSeed)
    (hpos_m : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hnr : ri < 11 → PairArrayAt s nrBase 256 nextRoots)
    (hdigs : activeLeaf.isSome = true → BgsDigsInMem s digs (bgsShapeOf (bgsShapeIdx ri)).m)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ri)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 owner)
    (ha2 : s.getReg .x12 = nrBase)
    (ha3 : s.getReg .x13 = optActiveWord activeLeaf)
    (ha4 : s.getReg .x14 = outPtr) :
    SimRun image s (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs)
      (bboMaxSteps ri)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        t.getReg .x2 = sp ∧
        MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s t ∧
        (NodeAt t outPtr res.1.1 ∧ (ri ≠ 0 → NodeAt t (outPtr + 32#64) res.1.2)) ∧
        (ri = 11 → activeLeaf.isSome = true → ∃ g, res.2.1 = some g ∧ NodeAt t ADDR_NARR g) ∧
        (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (8 + 4 * ri))) (bgsRoundL ri) res.2.2) ∧
        c.steps ≤ bboMaxSteps ri ∧
        c.cycles ≤ bboMaxCycles ri) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have houtLo : 0x5c000 ≤ outPtr.toNat := by split_ifs at hout_bd <;> omega
  set sp' := sp + 0xffffffffffffff70#64
  have hsp'_n : sp'.toNat = sp.toNat - 144 := by
    rw [show sp' = sp - 144#64 from by dsimp only [sp']; rw [show (0xffffffffffffff70#64 : Word) = -(144#64) from rfl, ← BitVec.sub_eq_add_neg],
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  have hsp'8 : sp'.toNat % 8 = 0 := by rw [hsp'_n]; omega
  have hsp'Lo : 0xf0000 ≤ sp'.toNat := by rw [hsp'_n]; omega
  have hsp'Hi : sp'.toNat + 144 ≤ RODATA_LO := by rw [hsp'_n]; omega
  have hdigs_cap : ∀ d < bgsRoundL ri, digs.getD d 0 ≤ bgsRoundCap ri d := fun d hd => by
    obtain ⟨hd', hceq⟩ := bgsShapeOf_cap_eq ri d hri hd
    rw [← hceq]; exact hdigs_le d hd'
  obtain ⟨stP, cycP, s1, hstP, hstP_le, hcycP_le, hs1pc, hs1_sp, hs1_3, hs1_4, hs1_8, hs1_9, hs1_18, hs1_19,
    hs1_20, hs1_21, hs1_112, hs1_frame, hs1m⟩ :=
    bbo_prologue hc pos ri owner nrBase outPtr sp activeLeaf hpos hri how hsp8 hspLo hspHi s hpc hpos_m hsp ha0 ha1 ha2 ha3 ha4
  -- 1. Build leaves (ri = 11 vs ri < 11)
  have hleaf :
      SimRun image s1
        (if ri = 11 then bgsRound11LeavesM skSeed pos owner activeLeaf (digs.getD 2 0) 2 [] none
         else do let leaves ← bgsRoundGLLeavesM pos ri owner nextRoots 16 []; pure (leaves, none))
        (if ri = 11 then 2270 else 965)
        (fun s2 rL c1 =>
          s2.pc = SG_PC_bgs_build_owner + 0x268#64 ∧
          s2.getReg .x22 = BitVec.ofNat 64 (2 ^ bgsRoundL ri) ∧
          RegsPreserved bboLeafClob s1 s2 ∧
          MemEqOutside (if ri = 11 then bboR11Range sp' activeLeaf.isSome else [(0x1000, 0x1060), (0x5c200, 0x5c400)]) s1 s2 ∧
          NodeArrayAt s2 ADDR_BGS_CUR (2 ^ bgsRoundL ri) rL.1 ∧
          (ri = 11 → activeLeaf.isSome = true → ∃ g, rL.2 = some g ∧ NodeAt s2 ADDR_NARR g) ∧
          c1.steps ≤ (if ri = 11 then 2270 else 965) ∧
          c1.cycles ≤ (if ri = 11 then 2270 + 82 * ORACLE_QUERY_RISCV_CYCLES else 1000 + 16 * ORACLE_QUERY_RISCV_CYCLES)) := by
    by_cases h11 : ri = 11
    · subst h11
      simp only [↓reduceIte, bgsRoundL] at hs1pc hact ⊢
      have hd2 : digs.getD 2 0 ≤ 19 := by
        change digs.getD 2 0 ≤ (bgsShapeOf (bgsShapeIdx 11)).caps ⟨2, by decide⟩
        exact hdigs_le 2 (by decide)
      have hr11 := bbo_r11_leaves_spec hc skSeed pos owner (digs.getD 2 0) activeLeaf hpos how hd2 hact
        sp' hsp'8 hsp'Lo (by omega) s1 hs1pc
        (hsk.of_memEqOutside hs1m (by intro r hr; simp at hr; subst hr; left; omega) (by intro r hr; simp at hr; subst hr; left; omega))
        hs1_sp hs1_19 hs1_20
        (fun ha => (hs1m (ADDR_BGS_DIGS + 16#64) (by intro r hr; simp at hr; subst hr; left; simp [ADDR_BGS_DIGS]; omega)).trans
          ((hdigs ha).2 2 (by decide)))
      exact hr11.conseq le_rfl (fun _ r _ ⟨h1, h2, h3, h4, h5, h6, hsm, h7, h8⟩ _ =>
        ⟨h1, h2, h3, h4, h5, fun _ ha => by
          have := hsm ha; cases hr : r.2 with
          | none => rw [hr] at this; simp at this
          | some g => exact ⟨g, rfl, h6 g hr⟩, h7, h8⟩)
    · have hlt11 : ri < 11 := by omega
      simp only [h11, ↓reduceIte, bgsRoundL] at hs1pc ⊢
      obtain ⟨hnr8, hnrLo, hnrHi⟩ := hnr_valid hlt11
      have hgl := bbo_gl_leaves_spec hc pos ri owner nextRoots nrBase hpos hlt11 how hnr8 (by omega) (by omega) s1 hs1pc
        ((hnr hlt11).of_memEqOutside hs1m (by omega) (fun r hr => by simp at hr; subst hr; right; omega))
        hs1_8 hs1_9 hs1_18 hs1_20
      rw [bind_pure_eq_map]
      exact (hgl.map (fun l => (l, (none : Option Node)))).conseq le_rfl (by
        rintro _ _ _ ⟨l, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩ _; exact ⟨h1, h2, h3, h4, h5, fun h => False.elim h, h6, h7⟩)
  -- 2. Bind leaf output -> bbo_climb_spec -> bbo_epilogue
  have hbbo_eq : bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs =
      ((if ri = 11 then bgsRound11LeavesM skSeed pos owner activeLeaf (digs.getD 2 0) 2 [] none
        else do let leaves ← bgsRoundGLLeavesM pos ri owner nextRoots 16 []; pure (leaves, none)) >>=
       fun rL =>
         bgsClimbOwnerM pos ri owner (bgsRoundL ri) activeLeaf digs (bgsRoundL ri) 0 rL.1 [] >>=
         fun x => pure ((x.1.getD 0 0, x.1.getD 1 0), rL.2, x.2)) := by
    unfold bgsBuildOwnerM; split_ifs <;> simp [bind_assoc]
  rw [hbbo_eq]
  have hrun1 := SimRun.steps_then hstP hleaf
  have hbind := hrun1.bind
    (ideal₂ := fun rL =>
      bgsClimbOwnerM pos ri owner (bgsRoundL ri) activeLeaf digs (bgsRoundL ri) 0 rL.1 [] >>=
      fun x => pure ((x.1.getD 0 0, x.1.getD 1 0), rL.2, x.2))
    (m₂ := 1 + bboClimbSteps ri (bgsRoundL ri) + 32)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      t.getReg .x2 = sp ∧
      MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s t ∧
      (NodeAt t outPtr res.1.1 ∧ (ri ≠ 0 → NodeAt t (outPtr + 32#64) res.1.2)) ∧
      (ri = 11 → activeLeaf.isSome = true → ∃ g, res.2.1 = some g ∧ NodeAt t ADDR_NARR g) ∧
      (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (8 + 4 * ri))) (bgsRoundL ri) res.2.2) ∧
      c2.steps ≤ 33 + bboClimbSteps ri (bgsRoundL ri) ∧
      c2.cycles ≤ 33 + bboClimbCycles ri (bgsRoundL ri))
    (fun s2 rL _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hs2_22, hs2pr1, hs2m1, hs2cur, hs2g, _, _⟩, _, rfl⟩ := hP2
      have hdisj_l : ∀ a : Nat, (0x1060 ≤ a ∧ a < 0x2000) ∨ (sp'.toNat ≤ a ∧ a < sp'.toNat + 120) ∨ RODATA_LO ≤ a →
          ∀ rng ∈ (if ri = 11 then bboR11Range sp' activeLeaf.isSome else [(0x1000, 0x1060), (0x5c200, 0x5c400)]),
            a < rng.1 ∨ rng.2 ≤ a := by
        intro a ha rng hrng; have : RODATA_LO = 0xfff700 := rfl
        split_ifs at hrng
        · unfold bboR11Range at hrng; split_ifs at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          · rcases hrng with rfl | rfl | rfl | rfl <;> omega
          · rcases hrng with rfl | rfl | rfl <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> omega
      have hs2ro : RodataAt s2 :=
        (hro.of_memEqOutside hs1m (fun r hr => by simp at hr; subst hr; have : RODATA_LO = 0xfff700 := rfl; omega)).of_memEqOutside hs2m1
          (fun r hr => by have : RODATA_LO = 0xfff700 := rfl; split_ifs at hr
                          · unfold bboR11Range at hr; split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            · rcases hr with rfl | rfl | rfl | rfl <;> omega
                            · rcases hr with rfl | rfl | rfl <;> omega
                          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
      have hs2digs : activeLeaf.isSome = true → BgsDigsInMem s2 digs (bgsShapeOf (bgsShapeIdx ri)).m := fun ha =>
        ((hdigs ha).of_memEqOutside (by rcases (show bgsShapeIdx ri = 0 ∨ bgsShapeIdx ri = 1 ∨ bgsShapeIdx ri = 2 by have := bgsShapeIdx_lt3 ri; omega) with h | h | h <;> simp [h, bgsShapeOf, shape0, shapeM, shapeL])
          hs1m (fun r hr => by simp at hr; subst hr; right; omega)).of_memEqOutside
          (by rcases (show bgsShapeIdx ri = 0 ∨ bgsShapeIdx ri = 1 ∨ bgsShapeIdx ri = 2 by have := bgsShapeIdx_lt3 ri; omega) with h | h | h <;> simp [h, bgsShapeOf, shape0, shapeM, shapeL])
          hs2m1 (fun r hr => by split_ifs at hr
                                · unfold bboR11Range at hr; rw [ha] at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                                  rcases hr with rfl | rfl | rfl | rfl <;> omega
                                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
      have hsp112_n : (sp' + 112#64).toNat = sp'.toNat + 112 := by
        rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hcl := bbo_climb_spec hc pos ri owner activeLeaf digs rL.1 hpos hri how hact hdigs_cap
        sp' hsp'8 hsp'Lo hsp'Hi s2 hs2pc hs2ro hs2cur hs2digs
        ((hs2pr1 .x2 (by decide)).trans hs1_sp) ((hs2pr1 .x8 (by decide)).trans hs1_8)
        ((hs2pr1 .x19 (by decide)).trans hs1_19) ((hs2pr1 .x20 (by decide)).trans hs1_20)
        ((hs2pr1 .x21 (by decide)).trans hs1_21) hs2_22
        ((hs2m1 (sp' + 112#64) (hdisj_l (sp' + 112#64).toNat (Or.inr (Or.inl (by rw [hsp112_n]; omega))))).trans hs1_112)
      have hcl_m := hcl.map (fun rC => ((rC.1.getD 0 0, rC.1.getD 1 0), rL.2, rC.2))
      have hfin := hcl_m.then_steps_var (M := 32)
        (Q := fun t res c2 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          RegsPreserved callerClob s t ∧
          t.getReg .x2 = sp ∧
          MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s t ∧
          (NodeAt t outPtr res.1.1 ∧ (ri ≠ 0 → NodeAt t (outPtr + 32#64) res.1.2)) ∧
          (ri = 11 → activeLeaf.isSome = true → ∃ g, res.2.1 = some g ∧ NodeAt t ADDR_NARR g) ∧
          (activeLeaf.isSome = true → NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (8 + 4 * ri))) (bgsRoundL ri) res.2.2) ∧
          c2.steps ≤ 33 + bboClimbSteps ri (bgsRoundL ri) ∧
          c2.cycles ≤ 33 + bboClimbCycles ri (bgsRoundL ri))
        (fun s3 res c3 hP3 _ => by
          obtain ⟨rC, ⟨hs3pc, hs3pr2, hs3m2, hs3cur, hs3edges, hst3, hcyc3⟩, rfl⟩ := hP3
          have hL4 : bgsRoundL ri ≤ 4 := by unfold bgsRoundL; split_ifs <;> decide
          have hs3_frame : bboFrameSaved s s3 sp' outPtr := by
            have hf2 : bboFrameSaved s s2 sp' outPtr := bboFrameSaved_of_memEq (by omega) hs1_frame hs2m1
              (fun r hr => by split_ifs at hr
                              · unfold bboR11Range at hr; split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                · rcases hr with rfl | rfl | rfl | rfl <;> omega
                                · rcases hr with rfl | rfl | rfl <;> omega
                              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
            exact bboFrameSaved_of_memEq (by omega) hf2 hs3m2 (fun r hr => by
              unfold bboClimbRange at hr; split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              · rcases hr with rfl | rfl | rfl | rfl <;> omega
              · rcases hr with rfl | rfl <;> omega)
          obtain ⟨nE, t, hnE, hstE, htpc, htpr, htsp, htm3, htout⟩ :=
            bbo_top_epilogue hc ri sp sp' outPtr rC.1 s s3 rfl hsp hsp8 hspLo hspHi hout8 hout_bd hs3pc
              ((hs3pr2 .x2 (by decide)).trans ((hs2pr1 .x2 (by decide)).trans hs1_sp))
              ((hs3pr2 .x3 (by decide)).trans ((hs2pr1 .x3 (by decide)).trans hs1_3))
              ((hs3pr2 .x4 (by decide)).trans ((hs2pr1 .x4 (by decide)).trans hs1_4))
              hs3cur hs3_frame
          have htm_all : MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s t := by
            have h1 : MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s s1 := hs1m.sgWeaken (by
              intro r hr; simp at hr; subst hr; unfold bboRange; split_ifs
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩)
            have h2 : MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s1 s2 := hs2m1.sgWeaken (by
              intro r hr; unfold bboRange
              by_cases h11 : ri = 11
              · rw [if_pos h11] at hr; unfold bboR11Range at hr
                by_cases ha : activeLeaf.isSome = true
                · rw [if_pos ha] at hr ⊢; rw [if_pos h11]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, by omega⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by omega, by omega⟩
                · rw [if_neg ha] at hr ⊢
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), by omega, by omega⟩
              · rw [if_neg h11] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · split_ifs <;> exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · split_ifs
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, by omega⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩)
            have h3 : MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s2 s3 := hs3m2.sgWeaken (by
              intro r hr; unfold bboClimbRange at hr; unfold bboRange
              by_cases ha : activeLeaf.isSome = true
              · rw [if_pos ha] at hr ⊢
                by_cases h11 : ri = 11
                · rw [if_pos h11]; simp only [h11, bgsRoundL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by omega, by omega⟩
                · rw [if_neg h11]; simp only [bgsRoundL, h11, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), by omega, by omega⟩
              · rw [if_neg ha] at hr ⊢
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)
            have h4 : MemEqOutside (bboRange sp outPtr ri activeLeaf.isSome) s3 t := htm3.sgWeaken (by
              intro r hr; simp at hr; subst hr; unfold bboRange; split_ifs
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
            exact ((h1.trans h2).trans h3).trans h4
          have ht_g : ri = 11 → activeLeaf.isSome = true → ∃ g, rL.2 = some g ∧ NodeAt t ADDR_NARR g := fun h11 ha => by
            obtain ⟨g, hg, h2⟩ := hs2g h11 ha
            have h3 := h2.of_memEqOutside hs3m2
              (fun r hr => by unfold bboClimbRange at hr; rw [ha] at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> [right; left; left; left] <;> (simp [ADDR_NARR]; try omega))
              (fun r hr => by unfold bboClimbRange at hr; rw [ha] at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> [right; left; left; left] <;> (simp [ADDR_NARR]; try omega))
              (fun r hr => by unfold bboClimbRange at hr; rw [ha] at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> [right; left; left; left] <;> (simp [ADDR_NARR]; try omega))
            exact ⟨g, hg, h3.of_memEqOutside htm3
              (fun r hr => by simp at hr; subst hr; left; simp [ADDR_NARR]; omega)
              (fun r hr => by simp at hr; subst hr; left; simp [ADDR_NARR]; omega)
              (fun r hr => by simp at hr; subst hr; left; simp [ADDR_NARR]; omega)⟩
          have ht_edges : activeLeaf.isSome = true →
              NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (8 + 4 * ri))) (bgsRoundL ri) rC.2 := fun ha =>
            (hs3edges ha).of_memEqOutside htm3
              (by have hL4 : bgsRoundL ri ≤ 4 := by unfold bgsRoundL; split_ifs <;> decide
                  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR, MEMORY_BYTES]; omega)
              (fun r hr => by
                simp at hr; subst hr; right
                have hL4 : bgsRoundL ri ≤ 4 := by unfold bgsRoundL; split_ifs <;> decide
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR]; omega)
          refine ⟨nE, nE, t, hnE, hstE, htpc, htpr, htsp, htm_all, htout, ht_g, ht_edges, ?_, ?_⟩
          · dsimp only [ExecCost.add] at *; omega
          · dsimp only [ExecCost.add] at *; omega)
      rw [bind_pure_eq_map]; exact hfin)
  have hst_bd : 35 + (if ri = 11 then 2270 else 965) + (33 + bboClimbSteps ri (bgsRoundL ri)) ≤ bboMaxSteps ri := by
    by_cases h11 : ri = 11
    · subst h11; have := bboClimbSteps_r11; simp [bboMaxSteps, bgsRoundL] at *; omega
    · have hlt : ri < 11 := by omega
      have := bboClimbSteps_gl ⟨ri, hlt⟩
      by_cases h0 : ri = 0
      · subst h0; simp [bboMaxSteps, bgsRoundL] at *; omega
      · simp [bboMaxSteps, bgsRoundL, h11, h0] at *; omega
  have hcyc_bd : 35 + (if ri = 11 then 2270 + 82 * ORACLE_QUERY_RISCV_CYCLES else 1000 + 16 * ORACLE_QUERY_RISCV_CYCLES) +
      (33 + bboClimbCycles ri (bgsRoundL ri)) ≤ bboMaxCycles ri := by
    by_cases h11 : ri = 11
    · subst h11; have := bboClimbCycles_r11; simp [bboMaxCycles, bgsRoundL, ORACLE_QUERY_RISCV_CYCLES] at *; omega
    · have hlt : ri < 11 := by omega
      have := bboClimbCycles_gl ⟨ri, hlt⟩
      by_cases h0 : ri = 0
      · subst h0; simp [bboMaxCycles, bgsRoundL, ORACLE_QUERY_RISCV_CYCLES] at *; omega
      · simp [bboMaxCycles, bgsRoundL, ORACLE_QUERY_RISCV_CYCLES, h11, h0] at *; omega
  refine hbind.conseq (m₂ := bboMaxSteps ri) (by omega) ?_
  rintro t res c ⟨_, rL, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, htpr, htsp, htm, htout, htg, hted, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpc, htpr, htsp, htm, htout, htg, hted,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.BgsBuildOwnerProof
