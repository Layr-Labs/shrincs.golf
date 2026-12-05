import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,899 B` BGS helpers: chain bridges, `NARR` index maps, `bgs_edge_guard` (`BgsTree.lean`)

EXT-7 port of the Wave D `BgsTree.lean` onto the `2,899 B` images.
1. Bridges from `Base.chainWireM` (`thr`-split `run_chain` ideal) to the scheme chains:
   `chainWireM_eq_bgsGuardChainM` (BGS guards, `thr = [depth = BGS_L]`: leaf guards reduce step `0` with
   `step1NodeOf`, every other step with `chainNodeOf`, `Scheme.guardRed`) and `chainWireM_eq_chainM`
   (HT `F` chains, `thr = 1`, `Scheme.chainRed`).
2. `NARR` wire-order index maps (`CONTRACT_2899.md` §8: `narrLeafGuard s = s`, `narrStep1Ht l = 8 + l`,
   `NARR_R = 12`, `narrEdge s j = 13 + 6 s + j`, `narrHtOther l i = 13 + htOthBase l + i` (`OB = 61, 80, 99,
   120`), `narrForestAuth h = 141 + h`, `narrHtAuth l h = 141 + htAuthBase l + h` (`AB = 144, 153, 162, 172`)),
   `narrNodeOf : ParsedSig → Nat → Node` (`R` as `p.r.setWidth 129`) and `NarrSigAt`, with the agreement
   lemmas against `SchemeCodec.bgsNodesOf` / `htStep1Of` / `htOthersOf` / `htAuthOf`.
3. `bgsEdgeGuard_spec`: exact lockstep `SimRun` of `bgs_edge_guard` (`SG_PC_bgs_edge_guard = 0x1cb8`,
   `33` insns) against `Scheme.bgsGuardWithSave`, deriving `thr = [depth = 6]` from the header and,
   for `saveE = some v`, storing the mid node at `NARR[sigIdx]`.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

open ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt

set_option linter.unusedSimpArgs false

/-! ### 1. Chain bridges -/

theorem rcRed_guard (depth thr st : Nat) (a : BitVec 256)
    (h : (depth = BGS_L ∧ thr = 1) ∨ (depth ≠ BGS_L ∧ thr = 0)) :
    rcRed thr st a = guardRed depth st a := by
  unfold rcRed guardRed
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2
    by_cases h3 : st = 0
    · rw [if_pos (by omega), if_pos ⟨h1, h3⟩]
    · rw [if_neg (by omega), if_neg (fun h => h3 h.2)]
  · subst h2; rw [if_neg (Nat.not_lt_zero _), if_neg (fun h => h1 h.1)]

theorem chainWireM_eq_bgsGuardChainM (pos layer owner depth nodeIdx thr : Nat)
    (hthr : (depth = BGS_L ∧ thr = 1) ∨ (depth ≠ BGS_L ∧ thr = 0)) :
    ∀ (n start : Nat) (nd : Node), start + n ≤ 64 →
      chainWireM KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) nodeIdx depth thr start n nd =
        bgsGuardChainM pos layer owner depth nodeIdx start n nd := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro start nd hle
    simp only [chainWireM, bgsGuardChainM, qQuery, hQuery, wireBgsGuard]
    congr 1; funext a
    rw [rcRed_guard depth thr start a hthr]
    exact ih (start + 1) _ (by omega)

theorem chainWireM_eq_chainM (layer tree leaf chain : Nat) :
    ∀ (n start : Nat) (nd : Node),
      chainWireM KIND_F_HT layer tree leaf chain 1 start n nd = chainM layer tree leaf chain start n nd := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro start nd
    simp only [chainWireM, chainM, qQuery, hQuery, wireF]
    congr 1; funext a
    have : rcRed 1 start a = chainRed start a := by
      unfold rcRed chainRed
      by_cases h : start = 0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this]; exact ih (start + 1) _

/-! ### 2. `NARR` wire-order index maps -/

def NARR_R : Nat := 12
def narrLeafGuard (s : Nat) : Nat := s
def narrStep1Ht (l : Nat) : Nat := 8 + l
def narrEdge (s j : Nat) : Nat := 13 + 6 * s + j
def narrForestAuth (h : Nat) : Nat := 141 + h
def narrHtOther (l i : Nat) : Nat := 13 + htOthBase l + i
def narrHtAuth (l h : Nat) : Nat := 141 + htAuthBase l + h

/-- The node held at `NARR[i]` for a parsed signature (wire order). -/
def narrNodeOf (p : ParsedSig) (i : Nat) : Node :=
  if h1 : i < 12 then p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩
  else if i = 12 then p.r.setWidth 129
  else if h2 : i < 141 then p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩
  else if h3 : i < 181 then p.merkle ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩
  else 0

/-- All `181` wire nodes of `p` are in `NARR`. -/
def NarrSigAt (s : MachineState) (p : ParsedSig) : Prop := ∀ i < N_NARR, NarrAt s i (narrNodeOf p i)

theorem narrNodeOf_R (p : ParsedSig) : narrNodeOf p NARR_R = p.r.setWidth 129 := by
  simp [narrNodeOf, NARR_R]

theorem narrNodeOf_leafGuard (p : ParsedSig) {s : Nat} (hs : s < 8) :
    narrNodeOf p (narrLeafGuard s) = p.step1 ⟨s, by unfold STEP1_SLOTS; omega⟩ := by
  simp [narrNodeOf, narrLeafGuard, show s < 12 by omega]

theorem narrNodeOf_step1Ht (p : ParsedSig) {l : Nat} (hl : l < 4) :
    narrNodeOf p (narrStep1Ht l) = htStep1Of p l := by
  simp [narrNodeOf, narrStep1Ht, htStep1Of, show 8 + l < 12 by omega, STEP1_SLOTS]

theorem narrNodeOf_edge (p : ParsedSig) {s j : Nat} (hs : s < 8) (hj : j < 6) :
    narrNodeOf p (narrEdge s j) = p.chains ⟨6 * s + j, by unfold CHAIN_SLOTS; omega⟩ := by
  unfold narrNodeOf narrEdge
  rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
  congr 2; omega

theorem narrNodeOf_forestAuth (p : ParsedSig) {h : Nat} (hh : h < 3) :
    narrNodeOf p (narrForestAuth h) = p.merkle ⟨h, by unfold MERKLE_SLOTS; omega⟩ := by
  unfold narrNodeOf narrForestAuth
  rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  exact congrArg p.merkle (Fin.ext (show 141 + h - 141 = h by omega))

theorem narrNodeOf_htOther (p : ParsedSig) {l i : Nat} (hl : l < 4) (hi : i < htL l - 1) :
    narrNodeOf p (narrHtOther l i) = (htOthersOf p l).getD i 0 := by
  have hb : htOthBase l + (htL l - 1) ≤ CHAIN_SLOTS ∧ 48 ≤ htOthBase l := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [htOthBase, htL, CHAIN_SLOTS]
  unfold narrNodeOf narrHtOther htOthersOf
  rw [dif_neg (by omega), if_neg (by omega), dif_pos (by unfold CHAIN_SLOTS at hb; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [dif_pos (by omega)]
  congr 2; omega

theorem narrNodeOf_htAuth (p : ParsedSig) {l h : Nat} (hl : l < 4) (hh : h < htHeight l) :
    narrNodeOf p (narrHtAuth l h) = (htAuthOf p l).getD h 0 := by
  have hb : htAuthBase l + htHeight l ≤ MERKLE_SLOTS ∧ 3 ≤ htAuthBase l := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [htAuthBase, htHeight, MERKLE_SLOTS]
  unfold narrNodeOf narrHtAuth htAuthOf
  rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by unfold MERKLE_SLOTS at hb; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  simp only [Option.map_some, Option.getD_some]
  rw [dif_pos (by omega)]
  exact congrArg p.merkle (Fin.ext (show 141 + htAuthBase l + h - 141 = htAuthBase l + h by omega))

/-- The logical BGS array (`bgsNodesOf`, `59` nodes) read from `NARR`: logical node `k < 56` of layer
    `s = 7 - k / 7` is the edge guard `narrEdge s (k % 7)` (`k % 7 < 6`) or the leaf guard `narrLeafGuard s`;
    `k = 56, 57, 58` are the forest auth nodes. -/
def narrOfBgs (k : Nat) : Nat :=
  if k < 56 then (if k % 7 < 6 then narrEdge (7 - k / 7) (k % 7) else narrLeafGuard (7 - k / 7))
  else narrForestAuth (k - 56)

theorem narrNodeOf_bgs (p : ParsedSig) (k : Fin TOTAL_NODES) (hk : k.val < 59) :
    narrNodeOf p (narrOfBgs k.val) = bgsNodesOf p k := by
  unfold narrOfBgs bgsNodesOf
  by_cases h1 : k.val < 56
  · rw [if_pos h1, dif_pos h1]
    by_cases h2 : k.val % 7 < 6
    · rw [if_pos h2, dif_pos h2, narrNodeOf_edge p (by omega) h2]
    · rw [if_neg h2, dif_neg h2, narrNodeOf_leafGuard p (by omega)]
  · rw [if_neg h1, dif_neg h1, dif_pos hk, narrNodeOf_forestAuth p (by omega)]

theorem narrOfBgs_lt (k : Nat) (hk : k < 59) : narrOfBgs k < N_NARR := by
  unfold narrOfBgs narrEdge narrLeafGuard narrForestAuth N_NARR
  split_ifs <;> omega

/-! ### 3. `bgs_edge_guard` (`0x1b1c`, `34` insns) ↔ `Scheme.bgsGuardWithSave` -/

/-- Registers clobbered by `bgs_edge_guard`: `run_chain`'s set plus `a7` (left holding `thr`). -/
def bgsEdgeGuardClob : List Reg := .x17 :: runChainClob

/-- Scratch + stack memory ranges touched by `bgs_edge_guard` (besides `NARR[sigIdx]`). -/
def bgsEdgeGuardMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 48, sp.toNat)]

/-- `NARR[sigIdx]` dword range. -/
def narrRange (idx : Nat) : Nat × Nat := (0x3000 + 32 * idx, 0x3000 + 32 * idx + 24)

private def begCodeLit : List (BitVec 32) := [
  0xfd010113#32, 0x00113023#32, 0x01c55293#32, 0xffa28293#32, 0x0012b293#32, 0x0406ca63#32,
  0x00a13423#32, 0x00b13823#32, 0x00c13c23#32, 0x02d13023#32, 0x03113423#32, 0x00028893#32, 0x40d606b3#32,
  0x00000613#32, 0xeb5ff0ef#32, 0x02813503#32, 0xf89ff0ef#32, 0x00813503#32, 0x01013583#32, 0x01813603#32,
  0x02013683#32, 0x40d60633#32, 0xe95ff0ef#32, 0x00013083#32, 0x03010113#32, 0x00008067#32, 0x00028893#32,
  0x00060693#32, 0x00000613#32, 0xe79ff0ef#32, 0x00013083#32, 0x03010113#32, 0x00008067#32]

set_option maxRecDepth 100000 in
private theorem begCode_eq : bgsEdgeGuardCode = begCodeLit := rfl

private theorem codeAt_begLit : CodeAt signImage Machine.AutoLayout.SG_PC_bgs_edge_guard begCodeLit :=
  begCode_eq ▸ CarryMachine.CodeAt.codeAt_bgsEdgeGuard_sign

private def begBlkPrologue : List (BitVec 32) := (begCodeLit.drop 0).take 6
private def begBlkSavePre1 : List (BitVec 32) := (begCodeLit.drop 6).take 8
private def begBlkSaveMid  : List (BitVec 32) := (begCodeLit.drop 15).take 1
private def begBlkSavePre2 : List (BitVec 32) := (begCodeLit.drop 17).take 5
private def begBlkSaveEpi  : List (BitVec 32) := (begCodeLit.drop 23).take 2
private def begBlkFullPre  : List (BitVec 32) := (begCodeLit.drop 26).take 3
private def begBlkFullEpi  : List (BitVec 32) := (begCodeLit.drop 30).take 2

shrincs_block begSymPrologue := symRun {} begBlkPrologue 0x1000#64 10
shrincs_block begSymSavePre1 := symRun {} begBlkSavePre1 0x1000#64 12
shrincs_block begSymSaveMid  := symRun {} begBlkSaveMid  0x1000#64 4
shrincs_block begSymSavePre2 := symRun {} begBlkSavePre2 0x1000#64 8
shrincs_block begSymSaveEpi  := symRun {} begBlkSaveEpi  0x1000#64 4
shrincs_block begSymFullPre  := symRun {} begBlkFullPre  0x1000#64 6
shrincs_block begSymFullEpi  := symRun {} begBlkFullEpi  0x1000#64 4

private theorem begIndepPrologue : allPcIndep begBlkPrologue = true := rfl
private theorem begIndepSavePre1 : allPcIndep begBlkSavePre1 = true := rfl
private theorem begIndepSaveMid  : allPcIndep begBlkSaveMid  = true := rfl
private theorem begIndepSavePre2 : allPcIndep begBlkSavePre2 = true := rfl
private theorem begIndepSaveEpi  : allPcIndep begBlkSaveEpi  = true := rfl
private theorem begIndepFullPre  : allPcIndep begBlkFullPre  = true := rfl
private theorem begIndepFullEpi  : allPcIndep begBlkFullEpi  = true := rfl

private theorem begPresPrologue : regFilePreserved [.x2, .x5] begSymPrologue.res.st.regs = true := rfl
private theorem begPresSavePre1 : regFilePreserved [.x12, .x13, .x17] begSymSavePre1.res.st.regs = true := rfl
private theorem begPresSaveMid  : regFilePreserved [.x10] begSymSaveMid.res.st.regs = true := rfl
private theorem begPresSavePre2 : regFilePreserved [.x10, .x11, .x12, .x13] begSymSavePre2.res.st.regs = true := rfl
private theorem begPresSaveEpi  : regFilePreserved [.x1, .x2] begSymSaveEpi.res.st.regs = true := rfl
private theorem begPresFullPre  : regFilePreserved [.x12, .x13, .x17] begSymFullPre.res.st.regs = true := rfl
private theorem begPresFullEpi  : regFilePreserved [.x1, .x2] begSymFullEpi.res.st.regs = true := rfl

private theorem begMemNilSaveMid  : begSymSaveMid.res.st.mem = [] := rfl
private theorem begMemNilSavePre2 : begSymSavePre2.res.st.mem = [] := rfl
private theorem begMemNilSaveEpi  : begSymSaveEpi.res.st.mem = [] := rfl
private theorem begMemNilFullPre  : begSymFullPre.res.st.mem = [] := rfl
private theorem begMemNilFullEpi  : begSymFullEpi.res.st.mem = [] := rfl

private theorem bv_and_not1_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have hw0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    rw [hw0]; simp
  · simp [hi0]

private theorem bv_add_neg48_toNat {sp : Word} (h : 48 ≤ sp.toNat) :
    (sp + 0xffffffffffffffd0#64).toNat = sp.toNat - 48 := by
  have hsp := sp.isLt
  have hc : (0xffffffffffffffd0#64 : Word).toNat = 18446744073709551568 := rfl
  rw [BitVec.toNat_add, hc]
  omega

private theorem bv_neg48_add48 (sp : Word) :
    (sp + 0xffffffffffffffd0#64) + 48#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffffd0#64 : Word) + 48#64 = 0#64 by decide, BitVec.add_zero]

private theorem bv_add_small_toNat {w : Word} {k : Nat} (hk : w.toNat + k < 2 ^ 64) :
    (w + BitVec.ofNat 64 k).toNat = w.toNat + k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt hk

theorem Steps.of_jal_ra_code {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (next target : Word)
    (hnext : base + BitVec.ofNat 64 (4 * idx) + 4#64 = next)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 next).setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hst := Steps.of_jal_ra hf
  rwa [hpc, hnext, htgt] at hst

private abbrev EG : Word := Machine.AutoLayout.SG_PC_bgs_edge_guard

private theorem begCallRC1 : ∀ s, s.pc = EG + BitVec.ofNat 64 (4 * 14) →
    Steps signImage s 1 1 ((s.setReg .x1 (EG + BitVec.ofNat 64 (4 * 15))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_begLit 14 0xeb5ff0ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem begCallWSN : ∀ s, s.pc = EG + BitVec.ofNat 64 (4 * 16) →
    Steps signImage s 1 1 ((s.setReg .x1 (EG + BitVec.ofNat 64 (4 * 17))).setPC Machine.AutoLayout.SG_PC_write_sig_node) :=
  Steps.of_jal_ra_code codeAt_begLit 16 0xf89ff0ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem begCallRC2 : ∀ s, s.pc = EG + BitVec.ofNat 64 (4 * 22) →
    Steps signImage s 1 1 ((s.setReg .x1 (EG + BitVec.ofNat 64 (4 * 23))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_begLit 22 0xe95ff0ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem begCallRCFull : ∀ s, s.pc = EG + BitVec.ofNat 64 (4 * 29) →
    Steps signImage s 1 1 ((s.setReg .x1 (EG + BitVec.ofNat 64 (4 * 30))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_begLit 29 0xe79ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCode_len : begCodeLit.length = 33 := rfl
private theorem begRetSave : begCodeLit[25]? = some 0x00008067#32 := rfl
private theorem begRetFull : begCodeLit[32]? = some 0x00008067#32 := rfl

private theorem begSubPrologue : CodeAt signImage EG begBlkPrologue := by
  simpa [begBlkPrologue] using CodeAt.sub codeAt_begLit 0 6 (by rw [begCode_len]; omega)
private theorem begSubSavePre1 : CodeAt signImage (EG + BitVec.ofNat 64 (4 * 6)) begBlkSavePre1 :=
  CodeAt.sub codeAt_begLit 6 8 (by rw [begCode_len]; omega)
private theorem begSubSaveMid : CodeAt signImage (EG + BitVec.ofNat 64 (4 * 15)) begBlkSaveMid :=
  CodeAt.sub codeAt_begLit 15 1 (by rw [begCode_len]; omega)
private theorem begSubSavePre2 : CodeAt signImage (EG + BitVec.ofNat 64 (4 * 17)) begBlkSavePre2 :=
  CodeAt.sub codeAt_begLit 17 5 (by rw [begCode_len]; omega)
private theorem begSubSaveEpi : CodeAt signImage (EG + BitVec.ofNat 64 (4 * 23)) begBlkSaveEpi :=
  CodeAt.sub codeAt_begLit 23 2 (by rw [begCode_len]; omega)
private theorem begSubFullPre : CodeAt signImage (EG + BitVec.ofNat 64 (4 * 26)) begBlkFullPre :=
  CodeAt.sub codeAt_begLit 26 3 (by rw [begCode_len]; omega)
private theorem begSubFullEpi : CodeAt signImage (EG + BitVec.ofNat 64 (4 * 30)) begBlkFullEpi :=
  CodeAt.sub codeAt_begLit 30 2 (by rw [begCode_len]; omega)

private theorem stack48_accessValid {sp : Word} (hal : sp.toNat % 8 = 0)
    (hlo : 0x6000 ≤ sp.toNat) (hhi : sp.toNat ≤ MEMORY_BYTES)
    {off : Nat} (hoff_al : off % 8 = 0) (hoff_le : off ≤ 40) :
    accessValid ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off) 8 = true := by
  have h1 := bv_add_neg48_toNat (sp := sp) (by omega)
  have h2 := bv_add_small_toNat (w := sp + 0xffffffffffffffd0#64) (k := off) (by
    rw [h1]; have := sp.isLt; simp [MEMORY_BYTES] at hhi; omega)
  exact accessValid_of_nat _ 8 (by rw [h2, h1]; omega) (by rw [h2, h1]; omega)

theorem SimRun.then_exists {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {Q : MachineState → α → ExecCost → MachineState → Prop}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → ∃ u, Steps image t k cyc u ∧ Q t a c u) :
    SimRun image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ Q t a c' u ∧ c = c'.add ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  obtain ⟨u, hst, hq⟩ := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont u a (c₁.add ⟨k, cyc, 0, 0⟩) ⟨t, c₁, hp₁, hst₁, hq, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

/-- Guard threshold derived by the prologue from the header's depth field. -/
def guardThr (depth : Nat) : Nat := if depth = BGS_L then 1 else 0

private theorem thr_of_hdr (kind layer idx1 depth : Nat) (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096)
    (hd : depth < 32) :
    BinOp.eval .sltu (BinOp.eval .add (BinOp.eval .srl
        (packHdr0 TAG_CIRCUIT kind layer idx1 depth 0 0) 28#64) 18446744073709551610#64) 1#64 =
      BitVec.ofNat 64 (guardThr depth) := by
  have h1 : BinOp.eval .srl (packHdr0 TAG_CIRCUIT kind layer idx1 depth 0 0) 28#64 = BitVec.ofNat 64 depth := by
    simp only [BinOp.eval, packHdr0, TAG_CIRCUIT]
    rw [show (28#64 : Word).toNat % 64 = 28 from rfl, bv_ofNat_shr (by omega)]
    congr 1; omega
  rw [h1]; unfold guardThr BGS_L
  interval_cases depth <;> decide

private theorem begPrologue_spec (s : MachineState) (hpc : s.pc = EG)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (kind layer idx1 depth : Nat) (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hd : depth < 32)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx1 depth 0 0) :
    ∃ t : MachineState,
      Steps signImage s 6 6 t ∧
      t.pc = (if BitVec.slt (s.getReg .x13) 0#64
              then EG + BitVec.ofNat 64 (4 * 26) else EG + BitVec.ofNat 64 (4 * 6)) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffd0#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 (guardThr depth) ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64) = s.getReg .x1 ∧
      RegsPreserved [.x2, .x5] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s t := by
  have hsp1_nat : (s.getReg .x2 + 0xffffffffffffffd0#64).toNat = (s.getReg .x2).toNat - 48 :=
    bv_add_neg48_toNat (by omega)
  have hobl : begSymPrologue.res.obligs s := by
    simp only [Result.obligs, begSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact accessValid_of_nat _ 8 (by rw [hsp1_nat]; omega) (by rw [hsp1_nat]; omega)
  have hst := symRun_reloc begSymPrologue begIndepPrologue begSubPrologue s hpc hobl
  refine ⟨_, hst, ?_,
    by simp only [SymState.toState_getReg, begSymPrologue.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [SymState.toState_getReg, begSymPrologue.res, RegFile.get, E.eval, ha0]
       exact thr_of_hdr kind layer idx1 depth hk hl hi1 hd,
    by rw [SymState.toState_getMem]; dsimp only [begSymPrologue.res, memEval, Addr.eval, E.eval]; exact if_pos rfl,
    SymState.regsPreserved begPresPrologue s _, ?_⟩
  · simp only [SymState.toState_pc, begSymPrologue.res, E.eval, CmpOp.eval]
    by_cases h : (s.getReg .x13).slt 0#64 = true
    · simp only [h, ↓reduceIte]; decide
    · simp only [h]; decide
  · intro a ha
    have h1 := ha ((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat) (by simp)
    rw [SymState.toState_getMem]
    exact memEval_eq_of_ne s _ a (by
      intro kv hkv
      simp only [begSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; dsimp only [Addr.eval, E.eval]
      intro heq; rw [heq, hsp1_nat] at h1; omega)
private theorem begFullPre_spec (s : MachineState)
    (hpc : s.pc = EG + BitVec.ofNat 64 (4 * 26)) :
    ∃ t : MachineState,
      Steps signImage s 4 4 t ∧
      t.pc = Machine.AutoLayout.SG_PC_run_chain ∧
      t.getReg .x1 = EG + BitVec.ofNat 64 (4 * 30) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 ∧
      t.getReg .x17 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x12, .x13, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc begSymFullPre begIndepFullPre begSubFullPre s hpc trivial
  set s1 := begSymFullPre.res.st.toState s
    (begSymFullPre.res.pc.eval s + (EG + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 29) := by
    simp only [s1, SymState.toState_pc, begSymFullPre.res, E.eval]; decide
  have hst1 := begCallRCFull s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13, .x17] s s1 := SymState.regsPreserved begPresFullPre s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (EG + BitVec.ofNat 64 (4 * 30))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilFullPre s _ a]⟩

private theorem begFullEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = EG + BitVec.ofNat 64 (4 * 30))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffd0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getReg .x2 = sp0 ∧
      RegsPreserved [.x1, .x2] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymFullEpi.res.obligs s := by
    simp only [Result.obligs, begSymFullEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 0) rfl (by omega)
  have hst0 := symRun_reloc begSymFullEpi begIndepFullEpi begSubFullEpi s hpc hobl
  set s1 := begSymFullEpi.res.st.toState s
    (begSymFullEpi.res.pc.eval s + (EG + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 32) := by
    simp only [s1, SymState.toState_pc, begSymFullEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_begLit 32 begRetFull s1 hpc1
  have hs1_ra : s1.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) := by
    simp only [s1, SymState.toState_getReg, begSymFullEpi.res, RegFile.get, E.eval, hsp]
  have hs1_sp : s1.getReg .x2 = sp0 := by
    simp only [s1, SymState.toState_getReg, begSymFullEpi.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact bv_neg48_add48 sp0
  have hr0 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved begPresFullEpi s _
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_sp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, SymState.memEq_of_nil begMemNilFullEpi s _ a]⟩

private theorem begSavePre1_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = EG + BitVec.ofNat 64 (4 * 6))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 9 9 t ∧
      t.pc = Machine.AutoLayout.SG_PC_run_chain ∧
      t.getReg .x1 = EG + BitVec.ofNat 64 (4 * 15) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 - s.getReg .x13 ∧
      t.getReg .x17 = s.getReg .x5 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64) = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 8#64) = s.getReg .x10 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 16#64) = s.getReg .x11 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 24#64) = s.getReg .x12 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) = s.getReg .x13 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 40#64) = s.getReg .x17 ∧
      RegsPreserved [.x1, .x12, .x13, .x17] s t ∧
      MemEqOutside [(sp0.toNat - 48, sp0.toNat)] s t := by
  set sp1 := sp0 + 0xffffffffffffffd0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := bv_add_neg48_toNat (by omega)
  have hobl : begSymSavePre1.res.obligs s := by
    simp only [Result.obligs, begSymSavePre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact ⟨stack48_accessValid hsp_al hsp_lo hsp_hi (off := 40) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 32) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 24) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 16) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 8)  rfl (by omega)⟩
  have hst0 := symRun_reloc begSymSavePre1 begIndepSavePre1 begSubSavePre1 s hpc hobl
  set s1 := begSymSavePre1.res.st.toState s
    (begSymSavePre1.res.pc.eval s + (EG + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 14) := by
    simp only [s1, SymState.toState_pc, begSymSavePre1.res, E.eval]; decide
  have hst1 := begCallRC1 s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13, .x17] s s1 := SymState.regsPreserved begPresSavePre1 s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (EG + BitVec.ofNat 64 (4 * 15))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hstk_ne : ∀ (a b : Nat), a ≤ 40 → b ≤ 40 → a ≠ b →
      sp1 + BitVec.ofNat 64 a ≠ sp1 + BitVec.ofNat 64 b := by
    intro a b ha hb hne heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (w := sp1) (k := a) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega),
        bv_add_small_toNat (w := sp1) (k := b) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega)] at h1
    omega
  have hstk_ne0 : ∀ (b : Nat), 0 < b → b ≤ 40 → sp1 ≠ sp1 + BitVec.ofNat 64 b := by
    intro b hb1 hb2 heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (w := sp1) (k := b) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega)] at h1
    omega
  have hstk_ne0' : ∀ (b : Nat), 0 < b → b ≤ 40 →
      sp1 ≠ Addr.eval s ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ :=
    fun b hb1 hb2 => by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hstk_ne0 b hb1 hb2
  have hstk_ne' : ∀ (a b : Nat), a ≤ 40 → b ≤ 40 → a ≠ b →
      sp1 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ :=
    fun a b ha hb hne => by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hstk_ne a b ha hb hne
  have hstk_eq' : ∀ (a : Nat),
      sp1 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), BitVec.ofNat 64 a⟩ :=
    fun a => by dsimp only [Addr.eval, E.eval]; rw [hsp]
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre1.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre1.res, RegFile.get, E.eval, BinOp.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre1.res, RegFile.get, E.eval],
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne0' 40 (by omega) (by omega)), if_neg (hstk_ne0' 32 (by omega) (by omega)),
           if_neg (hstk_ne0' 24 (by omega) (by omega)), if_neg (hstk_ne0' 16 (by omega) (by omega)),
           if_neg (hstk_ne0' 8 (by omega) (by omega))],
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 8 40 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 8 32 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 8 24 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 8 16 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 8)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 16 40 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 16 32 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 16 24 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 16)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 24 40 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 24 32 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 24)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 32 40 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 32)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_pos (hstk_eq' 40)]; rfl,
    hr0.trans hr1 (by decide) (by decide), ?_⟩
  intro a ha
  have h1 := ha (sp0.toNat - 48, sp0.toNat) (by simp)
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
  exact memEval_eq_of_ne s _ a (by
    intro kv hkv
    simp only [begSymSavePre1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hsp]; intro heq; rw [heq] at h1
       rw [bv_add_small_toNat (w := sp1) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega),
           hsp1_nat] at h1; omega))

private theorem begSaveMid_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = EG + BitVec.ofNat 64 (4 * 15))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 2 2 t ∧
      t.pc = Machine.AutoLayout.SG_PC_write_sig_node ∧
      t.getReg .x1 = EG + BitVec.ofNat 64 (4 * 17) ∧
      t.getReg .x10 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 40#64) ∧
      RegsPreserved [.x1, .x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSaveMid.res.obligs s := by
    simp only [Result.obligs, begSymSaveMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 40) rfl (by omega)
  have hst0 := symRun_reloc begSymSaveMid begIndepSaveMid begSubSaveMid s hpc hobl
  set s1 := begSymSaveMid.res.st.toState s
    (begSymSaveMid.res.pc.eval s + (EG + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
  have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 16) := by
    simp only [s1, SymState.toState_pc, begSymSaveMid.res, E.eval]; decide
  have hst1 := begCallWSN s1 hpc1
  have hr0 : RegsPreserved [.x10] s s1 := SymState.regsPreserved begPresSaveMid s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (EG + BitVec.ofNat 64 (4 * 17))).setPC Machine.AutoLayout.SG_PC_write_sig_node) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSaveMid.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilSaveMid s _ a]⟩

private theorem begSavePre2_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = EG + BitVec.ofNat 64 (4 * 17))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 6 6 t ∧
      t.pc = Machine.AutoLayout.SG_PC_run_chain ∧
      t.getReg .x1 = EG + BitVec.ofNat 64 (4 * 23) ∧
      t.getReg .x10 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 8#64) ∧
      t.getReg .x11 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 16#64) ∧
      t.getReg .x12 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 24#64) - s.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) ∧
      t.getReg .x13 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSavePre2.res.obligs s := by
    simp only [Result.obligs, begSymSavePre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact ⟨stack48_accessValid hsp_al hsp_lo hsp_hi (off := 32) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 24) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 16) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 8)  rfl (by omega)⟩
  have hst0 := symRun_reloc begSymSavePre2 begIndepSavePre2 begSubSavePre2 s hpc hobl
  set s1 := begSymSavePre2.res.st.toState s
    (begSymSavePre2.res.pc.eval s + (EG + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 22) := by
    simp only [s1, SymState.toState_pc, begSymSavePre2.res, E.eval]; decide
  have hst1 := begCallRC2 s1 hpc1
  have hr0 : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved begPresSavePre2 s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (EG + BitVec.ofNat 64 (4 * 23))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilSavePre2 s _ a]⟩

private theorem begSaveEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = EG + BitVec.ofNat 64 (4 * 23))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffd0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getReg .x2 = sp0 ∧
      RegsPreserved [.x1, .x2] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSaveEpi.res.obligs s := by
    simp only [Result.obligs, begSymSaveEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 0) rfl (by omega)
  have hst0 := symRun_reloc begSymSaveEpi begIndepSaveEpi begSubSaveEpi s hpc hobl
  set s1 := begSymSaveEpi.res.st.toState s
    (begSymSaveEpi.res.pc.eval s + (EG + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 25) := by
    simp only [s1, SymState.toState_pc, begSymSaveEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_begLit 25 begRetSave s1 hpc1
  have hs1_ra : s1.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) := by
    simp only [s1, SymState.toState_getReg, begSymSaveEpi.res, RegFile.get, E.eval, hsp]
  have hs1_sp : s1.getReg .x2 = sp0 := by
    simp only [s1, SymState.toState_getReg, begSymSaveEpi.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact bv_neg48_add48 sp0
  have hr0 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved begPresSaveEpi s _
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_sp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, SymState.memEq_of_nil begMemNilSaveEpi s _ a]⟩


private theorem rc_cost_bounds {thr start n : Nat} {c : ExecCost}
    (h : c = if n = 0 then ⟨2, 2, 0, 0⟩ else ((ExecCost.mk 13 13 0 0).add (rcLoopCost thr start n)).add ⟨1, 1, 0, 0⟩) :
    c.steps ≤ 14 + 26 * n ∧ c.cycles ≤ 14 + 158 * n ∧ c.blocks = n ∧ c.calls = n := by
  subst h; exact runChain_cost_le thr start n

/-- `NarrAt` survives any run whose memory frame avoids `NARR = [0x3000, 0x46a0)`. -/
theorem NarrAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {j : Nat} {nd : Node}
    (hj : j < N_NARR) (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x3000 ∨ 0x46a0 ≤ r.1)
    (h : NarrAt s j nd) : NarrAt t j nd := by
  have key : ∀ k, k < 32 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk =>
    hm _ (fun r hrr => by
      have := hr r hrr; rw [narrW_toNat hj hk]; unfold N_NARR at hj; omega)
  exact ⟨by rw [key 0 (by decide)]; exact h.1, by rw [key 8 (by decide)]; exact h.2.1,
    by rw [key 16 (by decide)]; exact h.2.2⟩

private theorem guardThr_cases (depth : Nat) :
    (depth = BGS_L ∧ guardThr depth = 1) ∨ (depth ≠ BGS_L ∧ guardThr depth = 0) := by
  unfold guardThr; by_cases h : depth = BGS_L
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

set_option maxHeartbeats 2000000 in
/-- **`bgs_edge_guard` spec**: exact lockstep simulation of `bgs_edge_guard` (`0x1cb8`, `33` insns) against
    `Scheme.bgsGuardWithSave`. `thr = [depth = 6]` is derived from the header; with `saveE = some v` the mid
    node is stored at `NARR[sigIdx]` and every other `NARR` slot is kept. -/
theorem bgsEdgeGuard_spec
    (pos layer owner depth nodeIdx cap sigIdx : Nat)
    (saveE : Option Nat) (nd : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) (hcap : cap ≤ 64)
    (s : MachineState) (hpc : s.pc = Machine.AutoLayout.SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : match saveE with
      | none => s.getReg .x13 = 0xffffffffffffffff#64
      | some v => v ≤ cap ∧ s.getReg .x13 = BitVec.ofNat 64 v ∧
          s.getReg .x17 = BitVec.ofNat 64 sigIdx ∧ sigIdx < N_NARR) :
    SimRun signImage s (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) (62 + 26 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        (match saveE with
          | none => res.2 = none ∧ MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t
          | some _ => ∃ mid, res.2 = some mid ∧ NarrAt t sigIdx mid ∧
              (∀ j nd', j < N_NARR → j ≠ sigIdx → NarrAt s j nd' → NarrAt t j nd') ∧
              MemEqOutside (narrRange sigIdx :: bgsEdgeGuardMem (s.getReg .x2)) s t) ∧
        cost.steps ≤ 62 + 26 * cap ∧ cost.cycles ≤ 62 + 158 * cap ∧
        cost.blocks = cap ∧ cost.calls = cap) := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffd0#64
  set thr := guardThr depth with hthrdef
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := bv_add_neg48_toNat (by omega)
  have hthr_lt : thr < 2 ^ 64 := by rw [hthrdef]; unfold guardThr; split <;> omega
  have hthrc := guardThr_cases depth
  obtain ⟨s1, hstP, hs1_pc, hs1_sp, hs1_t0, hs1_m0, hregsP, hmemP⟩ :=
    begPrologue_spec s hpc hsp_al hsp_lo hsp_hi KIND_BGS_GUARD layer nodeIdx depth (by decide) hl hni hd ha0
  have hpcRet : ∀ k, (EG + BitVec.ofNat 64 (4 * k)).toNat % 2 = 0 := by
    intro k
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show EG.toNat = 0x1d8c from rfl]; omega
  cases saveE with
  | none =>
    have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 26) := by simpa [hsave] using hs1_pc
    obtain ⟨s2, hstFP, hs2_pc, hs2_ra, hs2_a2, hs2_a3, hs2_a7, hregsFP, hmemFP⟩ := begFullPre_spec s1 hpc1
    have hregs_s2 : RegsPreserved [.x1, .x2, .x5, .x12, .x13, .x17] s s2 :=
      hregsP.trans hregsFP (by decide) (by decide)
    have hPreSteps : Steps signImage s 10 10 s2 := Steps.of_eq (hstP.trans hstFP) rfl rfl
    have hRC := runChain_spec CarryMachine.CodeAt.codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
      nodeIdx depth thr 0 cap nd (by decide) hl hni hd hthr_lt (by omega) s2 hs2_pc
      (by rw [hregs_s2 .x10 (by decide), ha0])
      (by rw [hregs_s2 .x11 (by decide), ha1])
      hs2_a2
      (by rw [hs2_a3, hregsP .x12 (by decide), ha2])
      (by rw [hregs_s2 .x14 (by decide), ha4])
      (by rw [hregs_s2 .x15 (by decide), ha5])
      (by rw [hregs_s2 .x16 (by decide), ha6])
      (by rw [hs2_a7, hs1_t0])
    rw [chainWireM_eq_bgsGuardChainM pos layer owner depth nodeIdx thr hthrc cap 0 nd (by omega)] at hRC
    have hRun1 := SimRun.steps_then hPreSteps hRC
    have hFinal := SimRun.then_exists
      (Q := fun u _ _ t =>
        t.pc = u.getMem sp1 &&& ~~~1#64 ∧
        t.getReg .x1 = u.getMem sp1 ∧
        t.getReg .x2 = sp0 ∧
        RegsPreserved [.x1, .x2] u t ∧
        (∀ a, t.getMem a = u.getMem a))
      (k := 3) (cyc := 3) hRun1
      (fun u _ _ ⟨_, ⟨hupc, _, _, _, hregsRC, _, _⟩, _, _⟩ _ => by
        have hupc' : u.pc = EG + BitVec.ofNat 64 (4 * 30) := by
          rw [hupc, hs2_ra]; exact bv_and_not1_of_even (hpcRet 31)
        have hu_sp : u.getReg .x2 = sp1 := by
          rw [hregsRC .x2 (by decide), hregsFP .x2 (by decide), hs1_sp]
        exact begFullEpi_spec sp0 hsp_al hsp_lo hsp_hi u hupc' hu_sp)
    unfold bgsGuardWithSave
    rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd; pure (e, (none : Option Node))) =
        (fun e => (e, (none : Option Node))) <$> bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd by
      rw [map_eq_pure_bind]]
    refine (SimRun.map (fun e => (e, (none : Option Node))) hFinal).conseq (m₂ := 62 + 26 * cap) (by omega) ?_
    rintro t res cost ⟨e, ⟨u, c1, ⟨cRC, ⟨_, hu14, hu15, hu16, hregsRC, hmemRC, hcRC⟩, _, rfl⟩, _,
      ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
    obtain ⟨b1, b2, b3, b4⟩ := rc_cost_bounds hcRC
    have hu_m0 : u.getMem sp1 = s.getReg .x1 := by
      rw [hmemRC sp1 (by intro r hr; simp [runChainMem] at hr; rw [hsp1_nat]; rcases hr with rfl | rfl <;> omega),
        hmemFP sp1, hs1_m0]
    have hmem_all : MemEqOutside (bgsEdgeGuardMem sp0) s t := fun a ha => by
      rw [hmemE a,
        hmemRC a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                     · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                     · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
        hmemFP a, hmemP a (by intro r hr; simp at hr; subst hr; exact ha (sp0.toNat - 48, sp0.toNat) (by simp [bgsEdgeGuardMem]))]
    refine ⟨by rw [htpc, hu_m0],
      by rw [hregsE .x14 (by decide), hu14],
      by rw [hregsE .x15 (by decide), hu15],
      by rw [hregsE .x16 (by decide), hu16],
      ?_, ⟨rfl, hmem_all⟩, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [htra, hu_m0]
      · by_cases hr2 : r = .x2
        · subst hr2; exact htsp
        · rw [hregsE r (by simp [hr1, hr2]), hregsRC r (fun h => hr (List.mem_cons_of_mem _ h)),
            hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                           rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                           · exact hr1 rfl
                           · exact hr2 rfl
                           all_goals exact hr (by decide))]
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
  | some v =>
    rcases hsave with ⟨hv_le, ha3, ha7, hsig_lt⟩
    have hslt0 : BitVec.slt (BitVec.ofNat 64 v) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]; rfl
    have hpc1 : s1.pc = EG + BitVec.ofNat 64 (4 * 6) := by simpa [ha3, hslt0] using hs1_pc
    obtain ⟨s2, hstSP1, hs2_pc, hs2_ra, hs2_a2, hs2_a3, hs2_a7,
      hs2_m0, hs2_m8, hs2_m16, hs2_m24, hs2_m32, hs2_m40, hregsSP1, hmemSP1⟩ :=
      begSavePre1_spec sp0 hsp_al hsp_lo hsp_hi s1 hpc1 hs1_sp
    have hregs_s2 : RegsPreserved [.x1, .x2, .x5, .x12, .x13, .x17] s s2 :=
      hregsP.trans hregsSP1 (by decide) (by decide)
    have hmem_s_s2 : MemEqOutside [(sp0.toNat - 48, sp0.toNat)] s s2 := hmemP.trans hmemSP1
    have hPre1Steps : Steps signImage s 15 15 s2 := Steps.of_eq (hstP.trans hstSP1) rfl rfl
    have hRC1 := runChain_spec CarryMachine.CodeAt.codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
      nodeIdx depth thr 0 (cap - v) nd (by decide) hl hni hd hthr_lt (by omega) s2 hs2_pc
      (by rw [hregs_s2 .x10 (by decide), ha0])
      (by rw [hregs_s2 .x11 (by decide), ha1])
      hs2_a2
      (by rw [hs2_a3, hregsP .x12 (by decide), hregsP .x13 (by decide), ha2, ha3]
          exact bv_ofNat_sub hv_le (by omega))
      (by rw [hregs_s2 .x14 (by decide), ha4])
      (by rw [hregs_s2 .x15 (by decide), ha5])
      (by rw [hregs_s2 .x16 (by decide), ha6])
      (by rw [hs2_a7, hs1_t0])
    rw [chainWireM_eq_bgsGuardChainM pos layer owner depth nodeIdx thr hthrc (cap - v) 0 nd (by omega)] at hRC1
    have hRun1 := SimRun.steps_then hPre1Steps hRC1
    unfold bgsGuardWithSave
    dsimp only
    refine (SimRun.bind
      (ideal₂ := fun mid => do
        let e ← bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid
        pure (e, some mid))
      (m₂ := 32 + 26 * v)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        res.2 = some mid ∧ NarrAt t sigIdx mid ∧
        (∀ j nd', j < N_NARR → j ≠ sigIdx → NarrAt s j nd' → NarrAt t j nd') ∧
        MemEqOutside (narrRange sigIdx :: bgsEdgeGuardMem sp0) s t ∧
        c2.steps ≤ 32 + 26 * v ∧ c2.cycles ≤ 32 + 158 * v ∧ c2.blocks = v ∧ c2.calls = v)
      hRun1 (fun u1 mid _ ⟨_, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, _⟩, _, _⟩ _ => by
        have hu1_pc' : u1.pc = EG + BitVec.ofNat 64 (4 * 15) := by
          rw [hu1_pc, hs2_ra]; exact bv_and_not1_of_even (hpcRet 16)
        have hu1_sp : u1.getReg .x2 = sp1 := by
          rw [hregsRC1 .x2 (by decide), hregsSP1 .x2 (by decide), hs1_sp]
        have hstk_nat : ∀ off ≤ 40, (sp1 + BitVec.ofNat 64 off).toNat = sp0.toNat - 48 + off := fun off hoff => by
          rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]
        have hu1_stk : ∀ off ≤ 40, u1.getMem (sp1 + BitVec.ofNat 64 off) = s2.getMem (sp1 + BitVec.ofNat 64 off) := by
          intro off hoff
          exact hmemRC1 _ (by
            intro r hr; simp [runChainMem] at hr
            rw [hstk_nat off hoff]
            rcases hr with rfl | rfl <;> omega)
        have hmem_s_u1 : MemEqOutside (bgsEdgeGuardMem sp0) s u1 := fun a ha => by
          rw [hmemRC1 a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                            · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                            · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
            hmem_s_s2 a (by intro r hr; simp at hr; subst hr; exact ha (sp0.toNat - 48, sp0.toNat) (by simp [bgsEdgeGuardMem]))]
        -- SaveMid + write_sig_node
        obtain ⟨u2, hstMid, hu2_pc, hu2_ra, hu2_a0, hregsMid, hmemMid⟩ :=
          begSaveMid_spec sp0 hsp_al hsp_lo hsp_hi u1 hu1_pc' hu1_sp
        have hu2_a0' : u2.getReg .x10 = BitVec.ofNat 64 sigIdx := by
          rw [hu2_a0, show u1.getMem (sp1 + 40#64) = s2.getMem (sp1 + 40#64) from hu1_stk 40 (by omega),
            hs2_m40, hregsP .x17 (by decide), ha7]
        obtain ⟨u3, hstW, hu3_pc, hnarr, hnarr_other, hfarW, hregsW⟩ :=
          writeSigNode_narr CarryMachine.CodeAt.codeAt_writeSigNode_sign u2 hu2_pc sigIdx hsig_lt hu2_a0' mid
            (by rw [hregsMid .x14 (by decide), hu1_14])
            (by rw [hregsMid .x15 (by decide), hu1_15])
            (by rw [hregsMid .x16 (by decide), hu1_16])
        have hu3_pc' : u3.pc = EG + BitVec.ofNat 64 (4 * 17) := by
          rw [hu3_pc, hu2_ra]; exact bv_and_not1_of_even (hpcRet 18)
        have hregs_u13 : RegsPreserved [.x1, .x5, .x6, .x10] u1 u3 :=
          hregsMid.trans hregsW (by decide) (by decide)
        have hmem_u13 : MemEqOutside [narrRange sigIdx] u1 u3 := fun a ha => by
          rw [hfarW a (by have := ha (narrRange sigIdx) (by simp); simpa [narrRange] using this), hmemMid]
        have hu3_sp : u3.getReg .x2 = sp1 := by rw [hregs_u13 .x2 (by decide), hu1_sp]
        have hu3_stk : ∀ off ≤ 40, u3.getMem (sp1 + BitVec.ofNat 64 off) = s2.getMem (sp1 + BitVec.ofNat 64 off) := by
          intro off hoff
          rw [hmem_u13 _ (by intro r hr; simp at hr; subst hr; rw [hstk_nat off hoff]; unfold narrRange
                             unfold N_NARR at hsig_lt; dsimp only; omega), hu1_stk off hoff]
        -- SavePre2 + run_chain(cap - v, v)
        obtain ⟨u4, hstSP2, hu4_pc, hu4_ra, hu4_a0, hu4_a1, hu4_a2, hu4_a3, hregsSP2, hmemSP2⟩ :=
          begSavePre2_spec sp0 hsp_al hsp_lo hsp_hi u3 hu3_pc' hu3_sp
        have hregs_u14 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13] u1 u4 :=
          hregs_u13.trans hregsSP2 (by decide) (by decide)
        have hMidSteps : Steps signImage u1 15 15 u4 :=
          Steps.of_eq ((hstMid.trans hstW).trans hstSP2) rfl rfl
        have hRC2 := runChain_spec CarryMachine.CodeAt.codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
          nodeIdx depth thr (cap - v) v mid (by decide) hl hni hd hthr_lt (by omega) u4 hu4_pc
          (by rw [hu4_a0, show u3.getMem (sp1 + 8#64) = s2.getMem (sp1 + 8#64) from hu3_stk 8 (by omega),
                  hs2_m8, hregsP .x10 (by decide), ha0])
          (by rw [hu4_a1, show u3.getMem (sp1 + 16#64) = s2.getMem (sp1 + 16#64) from hu3_stk 16 (by omega),
                  hs2_m16, hregsP .x11 (by decide), ha1])
          (by rw [hu4_a2,
                  show u3.getMem (sp1 + 24#64) = BitVec.ofNat 64 cap from
                    (hu3_stk 24 (by omega)).trans (hs2_m24.trans ((hregsP .x12 (by decide)).trans ha2)),
                  show u3.getMem (sp1 + 32#64) = BitVec.ofNat 64 v from
                    (hu3_stk 32 (by omega)).trans (hs2_m32.trans ((hregsP .x13 (by decide)).trans ha3))]
              exact bv_ofNat_sub hv_le (by omega))
          (by rw [hu4_a3, show u3.getMem (sp1 + 32#64) = s2.getMem (sp1 + 32#64) from hu3_stk 32 (by omega),
                  hs2_m32, hregsP .x13 (by decide), ha3])
          (by rw [hregsSP2 .x14 (by decide), hregsW .x14 (by decide), hregsMid .x14 (by decide), hu1_14])
          (by rw [hregsSP2 .x15 (by decide), hregsW .x15 (by decide), hregsMid .x15 (by decide), hu1_15])
          (by rw [hregsSP2 .x16 (by decide), hregsW .x16 (by decide), hregsMid .x16 (by decide), hu1_16])
          (by rw [hregs_u14 .x17 (by decide), hregsRC1 .x17 (by decide), hs2_a7, hs1_t0])
        rw [chainWireM_eq_bgsGuardChainM pos layer owner depth nodeIdx thr hthrc v (cap - v) mid (by omega)] at hRC2
        have hRun2 := SimRun.steps_then hMidSteps hRC2
        have hFinal2 := SimRun.then_exists
          (Q := fun w _ _ t =>
            t.pc = w.getMem sp1 &&& ~~~1#64 ∧
            t.getReg .x1 = w.getMem sp1 ∧
            t.getReg .x2 = sp0 ∧
            RegsPreserved [.x1, .x2] w t ∧
            (∀ a, t.getMem a = w.getMem a))
          (k := 3) (cyc := 3) hRun2
          (fun w _ _ ⟨_, ⟨hwpc, _, _, _, hregsRC2, _, _⟩, _, _⟩ _ => by
            have hwpc' : w.pc = EG + BitVec.ofNat 64 (4 * 23) := by
              rw [hwpc, hu4_ra]; exact bv_and_not1_of_even (hpcRet 24)
            have hw_sp : w.getReg .x2 = sp1 := by
              rw [hregsRC2 .x2 (by decide), hregs_u14 .x2 (by decide), hu1_sp]
            exact begSaveEpi_spec sp0 hsp_al hsp_lo hsp_hi w hwpc' hw_sp)
        rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid; pure (e, some mid)) =
            (fun e => (e, some mid)) <$> bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid by
          rw [map_eq_pure_bind]]
        refine (SimRun.map (fun e => (e, some mid)) hFinal2).conseq (m₂ := 32 + 26 * v) (by omega) ?_
        rintro t res c2 ⟨e, ⟨w, c2a, ⟨cRC2, ⟨_, hw14, hw15, hw16, hregsRC2, hmemRC2, hcRC2⟩, _, rfl⟩, _,
          ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
        obtain ⟨b1, b2, b3, b4⟩ := rc_cost_bounds hcRC2
        have hw_m0 : w.getMem sp1 = s.getReg .x1 := by
          rw [hmemRC2 sp1 (by intro r hr; simp [runChainMem] at hr; rw [hsp1_nat]; rcases hr with rfl | rfl <;> omega),
            hmemSP2 sp1, show u3.getMem sp1 = s2.getMem sp1 from by simpa using hu3_stk 0 (by omega),
            hs2_m0, hs1_m0]
        have hmem_u3_t : MemEqOutside runChainMem u3 t := fun a ha => by
          rw [hmemE a, hmemRC2 a ha, hmemSP2 a]
        have hnarr_t : NarrAt t sigIdx mid :=
          NarrAt.of_memEqOutside hsig_lt hmem_u3_t (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> simp) hnarr
        have hframe_u1 : ∀ r ∈ bgsEdgeGuardMem sp0, r.2 ≤ 0x3000 ∨ 0x46a0 ≤ r.1 := by
          intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> simp <;> omega
        refine ⟨by rw [htpc, hw_m0],
          by rw [hregsE .x14 (by decide), hw14],
          by rw [hregsE .x15 (by decide), hw15],
          by rw [hregsE .x16 (by decide), hw16],
          ?_, rfl, hnarr_t, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          by_cases hr1 : r = .x1
          · subst hr1; rw [htra, hw_m0]
          · by_cases hr2 : r = .x2
            · subst hr2; exact htsp
            · have hrc : r ∉ runChainClob := fun h => hr (List.mem_cons_of_mem _ h)
              rw [hregsE r (by simp [hr1, hr2]), hregsRC2 r hrc,
                hregs_u14 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                · exact hr1 rfl
                                all_goals exact hr (by decide)),
                hregsRC1 r hrc,
                hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                               rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                               · exact hr1 rfl
                               · exact hr2 rfl
                               all_goals exact hr (by decide))]
        · intro j nd' hj hne hjs
          have h1 : NarrAt u1 j nd' := NarrAt.of_memEqOutside hj hmem_s_u1 hframe_u1 hjs
          have h2 : NarrAt u2 j nd' := NarrAt.of_memEqOutside hj (ranges := []) (fun a _ => hmemMid a) (by simp) h1
          exact NarrAt.of_memEqOutside hj hmem_u3_t (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> simp)
            (hnarr_other j nd' hj hne h2)
        · intro a ha
          rw [hmem_u3_t a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                              · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                              · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
            hmem_u13 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
            hmem_s_u1 a (fun r hr => ha r (List.mem_cons_of_mem _ hr))]
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega)).conseq (m₂ := 62 + 26 * cap) (by omega) ?_
    rintro t res cost ⟨u1, mid, c1, c2, ⟨cRC1, ⟨_, _, _, _, _, _, hcRC1⟩, _, rfl⟩, _,
      ⟨htpc, ht14, ht15, ht16, hregs, hres2, hnarr, hoth, hmem, hc2_st, hc2_cy, hc2_bl, hc2_ca⟩, _, rfl⟩ _
    obtain ⟨b1, b2, b3, b4⟩ := rc_cost_bounds hcRC1
    refine ⟨htpc, ht14, ht15, ht16, hregs, ⟨mid, hres2, hnarr, hoth, hmem⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ExecCost.add] <;> omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree
