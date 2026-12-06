import ShrincsGolfCandidate.Cubic3S.Machine.SignLeaf

/-!
# `Cubic3S` Sign `ht_sub` Machine Refinement (`SignTree.lean`)

Exact `SimRun` refinement for `SG_CODE_ht_sub` (`132` insns at `0x2808#64`):
- Handles all 4 HT layers `l < 4`, arbitrary `tree < 2^37`, `targetLeaf < htN l`, `h ≤ htHeight l`.
- Leaf (`h = 0`): `EXT-PAD` (`base ≥ htN l`, layer 3 pad leaves `480..511`) or tail-call `ht_build_leaf`.
- Recursive (`h + 1`):
  - Recurses Left `(h, 2*base)` and Right `(h, 2*base+1)`.
  - Captures auth sibling into `NARR[NARR_HT_AUTH_BASE l + h]` when `targetLeaf / 2^h ∈ {2*base, 2*base+1}`.
  - On `h + 1 = htHeight l ∧ l < 3`: stores merged root children `(resL, resR)` via `store_child` (`ChildAt`).
  - On `l = 3 ∧ targetLeaf / 2^(h+1) = base` (`skip_top_sign`): skips merge hash and returns `0`.
  - Otherwise: merges `(resL, resR)` via `hash_pair` + `hout_red(120, 134)`.
- Exact non-interference: any subtree with `targetLeaf / 2^h ≠ base` leaves ALL of `NARR` untouched!
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SignTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf
open ShrincsGolfCandidate.Cubic3S.Machine.SignLeaf

/-! ## 0. Pure Sign Subtree Oracle Spec -/

def sgPadLeafQuery (l tree leaf : Nat) (s0 s1 : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (8 + l * 2 ^ 8 + leaf * 2 ^ 12)
    | 1 => BitVec.ofNat 64 tree
    | 2 => s0.extractLsb' 0 64
    | 3 => s0.extractLsb' 64 64
    | 4 => s1.extractLsb' 0 64
    | 5 => s1.extractLsb' 64 64
    | _ => 0

def sgHtNodeQuery (l tree h base : Nat) (left right : Node) : Query :=
  pairQuery (9 + l * 2 ^ 8 + h * 2 ^ 12 + base * 2 ^ 16) tree left right

structure SgSubRes where
  node  : Node
  mids  : Option (List Node)
  auth  : List Node
  child : Option (Node × Node)

def sgSubtree (skSeed : BitVec 128) (l tree targetLeaf : Nat) (digits : Nat → Nat) :
    Nat → Nat → OracleComp HashSpec SgSubRes
  | 0, base =>
    if base ≥ htN l then do
      let pAns ← HashSpec.query (sgWotsPrfQuery l tree base 0 skSeed)
      let pkAns ← HashSpec.query (sgPadLeafQuery l tree base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128))
      pure ⟨merkleNodeOf pkAns, none, [], none⟩
    else do
      let isTgt := decide (base = targetLeaf)
      let (nd, mids) ← sgBuildLeaf skSeed l tree base isTgt digits
      pure ⟨nd, if isTgt then some mids else none, [], none⟩
  | h + 1, base => do
    let rL ← sgSubtree skSeed l tree targetLeaf digits h (2 * base)
    let rR ← sgSubtree skSeed l tree targetLeaf digits h (2 * base + 1)
    let mids :=
      if targetLeaf / 2 ^ h = 2 * base then rL.mids
      else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.mids
      else none
    let auth :=
      if targetLeaf / 2 ^ h = 2 * base then rL.auth ++ [rR.node]
      else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.auth ++ [rL.node]
      else []
    if h + 1 = htHeight l ∧ l < 3 then
      pure ⟨0, mids, auth, some (rL.node, rR.node)⟩
    else if l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base then
      pure ⟨0, mids, auth, none⟩
    else do
      let ans ← HashSpec.query (sgHtNodeQuery l tree h base rL.node rR.node)
      pure ⟨merkleNodeOf ans, mids, auth, none⟩

def sgSubFuel : Nat → Nat
  | 0     => 50200
  | h + 1 => 2 * sgSubFuel h + 200

def sgSubCycles (l : Nat) : Nat → Nat
  | 0     => sgLeafMaxCycles l + 500
  | h + 1 => 2 * sgSubCycles l h + 300

def SgAuthNarrAt (s : MachineState) (l : Nat) (auth : List Node) : Prop :=
  ∀ j < auth.length, NarrSlotAt s (NARR_HT_AUTH_BASE l + j) (auth.getD j 0)

def SgAuthDom (auth : List Node) : Prop :=
  ∀ j < auth.length, InMerkle (auth.getD j 0)

def sgSubMemRanges (l : Nat) (sp : Word) (h : Nat) (inSub : Bool) : List (Nat × Nat) :=
  if inSub then
    [(0x1000, 0x1180), (0x1200, 0x1220), (0x1380, 0x13C0), (0x1400, 0x1580),
     (0x1800, 0x1810), sgLayerS1Range l, sgLayerOthRange l, sgLayerAuthRange l, (sp.toNat - 48 * (h + 1), sp.toNat)]
  else
    [(0x1000, 0x1180), (0x1200, 0x1220), (0x1380, 0x13C0), (0x1400, 0x1580),
     (0x1800, 0x1810), (sp.toNat - 48 * (h + 1), sp.toNat)]

private theorem nodeHi_zero_st : nodeHi (0 : Node) = false := by
  unfold nodeHi; exact BitVec.getLsbD_zero

/-! ## 1. `SG_CODE_ht_sub` Subslice, Code Bridges, and Stack Helpers -/

set_option maxRecDepth 200000 in
private theorem shts_len : SG_CODE_ht_sub.length = 132 := by decide

private theorem shts_code_sub {lo len : Nat} (hle : lo + len ≤ 132) :
    CodeAt signImage (BitVec.ofNat 64 (0x2808 + 4 * lo)) ((SG_CODE_ht_sub.drop lo).take len) := by
  have h := CodeAt.sub codeAt_SG_ht_sub lo len (by rw [shts_len]; omega)
  have hpc : SG_PC_ht_sub + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x2808 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show SG_PC_ht_sub.toNat = 0x2808 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simpa [hpc] using h

private theorem shts_ecall_at {lo : Nat} (hle : lo + 1 ≤ 132)
    (hw : (SG_CODE_ht_sub.drop lo).take 1 = [0x00000073#32])
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x2808 + 4 * lo)) :
    fetch signImage s = some (.base .ECALL) := by
  have hsub := shts_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  have hf := CodeAt.fetch_at hsub 0 0x00000073#32 rfl s (by simpa [BitVec.add_zero] using hpc)
  rw [hf, decode_ecall]

private theorem shts_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 132)
    (hw : (SG_CODE_ht_sub.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x2808 + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := shts_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

private theorem codeAt_hashPair_sg : CodeAt signImage SG_PC_hash_pair hashPairCode := Base.codeAt_hashPair_sign
private theorem codeAt_storeChild_sg : CodeAt signImage SG_PC_store_child storeChildCode := Base.codeAt_storeChild_sign

set_option maxRecDepth 200000 in private theorem shts_w24  : (SG_CODE_ht_sub.drop 24).take 1  = [0x00000073#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w48  : (SG_CODE_ht_sub.drop 48).take 1  = [0x00000073#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w62  : (SG_CODE_ht_sub.drop 62).take 1  = [0xf09ff0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w71  : (SG_CODE_ht_sub.drop 71).take 1  = [0xee5ff0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w96  : (SG_CODE_ht_sub.drop 96).take 1  = [0xb5dfe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w103 : (SG_CODE_ht_sub.drop 103).take 1 = [0xb61fe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w125 : (SG_CODE_ht_sub.drop 125).take 1 = [0xa7dfe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w128 : (SG_CODE_ht_sub.drop 128).take 1 = [0x979fe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem shts_w131 : (SG_CODE_ht_sub.drop 131).take 1 = [0x00008067#32] := by decide

private theorem shts_ret_131 (s : MachineState) (hpc : s.pc = 0x2a14#64) :
    Steps signImage s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hsub := shts_code_sub (lo := 131) (len := 1) (by decide)
  rw [shts_w131] at hsub
  exact Steps.of_ret hsub 0 rfl s hpc

private theorem st_sp_add_neg (sp v : Word) (k : Nat)
    (hv : v.toNat = 2 ^ 64 - k) (_hk1 : 1 ≤ k) (_hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  have := sp.isLt; omega

private theorem st_sp_sub48_add_off (sp : Word) (off k : Nat)
    (_hoff : off ≤ 48) (hk : k + off = 48) :
    (sp - 48#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    show (48#64 : Word).toNat = 48 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := sp.isLt; omega

private theorem st_sp_sub_add48 (sp : Word) : (sp - 48#64) + 48#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

private theorem st_hneSub {sp : Word} (hspLo : 64 ≤ sp.toNat) (a b : Nat)
    (ha : a ≤ 48) (hb : b ≤ 48) (hab : a ≠ b) :
    sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun heq => by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega

private theorem st_hvalSub {sp : Word} (_hspLo : 64 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hspAl : sp.toNat % 8 = 0) (k : Nat) (hk1 : 8 ≤ k) (hk2 : k ≤ 48) (hal : k % 8 = 0) :
    accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
  refine accessValid_of_nat _ 8 ?_ ?_
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem st_hvalSub0 {sp : Word} (hspLo : 64 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hspAl : sp.toNat % 8 = 0) (off : Nat) (hoff : off ≤ 40) (hal : off % 8 = 0) :
    accessValid ((sp - 48#64) + BitVec.ofNat 64 off) 8 = true := by
  rw [st_sp_sub48_add_off sp off (48 - off) (by omega) (by omega)]
  exact st_hvalSub hspLo hspHi hspAl (48 - off) (by omega) (by omega) (by omega)

/-! ## 2. Symbolic Blocks for `SG_CODE_ht_sub` (`132` insns) -/

private def stHeadBlk   : List (BitVec 32) := (SG_CODE_ht_sub.drop 0).take 1
private def stLeafChk   : List (BitVec 32) := (SG_CODE_ht_sub.drop 1).take 1
private def stPadPrfPre : List (BitVec 32) := (SG_CODE_ht_sub.drop 2).take 22
private def stPadPk0    : List (BitVec 32) := (SG_CODE_ht_sub.drop 25).take 8
private def stPadPk1    : List (BitVec 32) := (SG_CODE_ht_sub.drop 33).take 2
private def stPadPk2    : List (BitVec 32) := (SG_CODE_ht_sub.drop 35).take 2
private def stPadPk3    : List (BitVec 32) := (SG_CODE_ht_sub.drop 37).take 2
private def stPadPk4    : List (BitVec 32) := (SG_CODE_ht_sub.drop 39).take 9
private def stPadTail   : List (BitVec 32) := (SG_CODE_ht_sub.drop 49).take 3
private def stRealLeaf  : List (BitVec 32) := (SG_CODE_ht_sub.drop 52).take 4
private def stRecPreL   : List (BitVec 32) := (SG_CODE_ht_sub.drop 56).take 6
private def stRecMid    : List (BitVec 32) := (SG_CODE_ht_sub.drop 63).take 8
private def stAuthPre   : List (BitVec 32) := (SG_CODE_ht_sub.drop 72).take 12
private def stAuthR     : List (BitVec 32) := (SG_CODE_ht_sub.drop 84).take 9
private def stAuthLChk  : List (BitVec 32) := (SG_CODE_ht_sub.drop 93).take 2
private def stAuthLPre  : List (BitVec 32) := (SG_CODE_ht_sub.drop 95).take 1
private def stMrgChk0   : List (BitVec 32) := (SG_CODE_ht_sub.drop 97).take 3
private def stMrgChk1   : List (BitVec 32) := (SG_CODE_ht_sub.drop 100).take 2
private def stMrgSet0   : List (BitVec 32) := (SG_CODE_ht_sub.drop 102).take 1
private def stMrgZero   : List (BitVec 32) := (SG_CODE_ht_sub.drop 104).take 4
private def stSkipChk0  : List (BitVec 32) := (SG_CODE_ht_sub.drop 108).take 2
private def stSkipChk1  : List (BitVec 32) := (SG_CODE_ht_sub.drop 110).take 2
private def stSkipZero  : List (BitVec 32) := (SG_CODE_ht_sub.drop 112).take 4
private def stHashPre   : List (BitVec 32) := (SG_CODE_ht_sub.drop 116).take 9
private def stRedPre    : List (BitVec 32) := (SG_CODE_ht_sub.drop 126).take 2
private def stEpi       : List (BitVec 32) := (SG_CODE_ht_sub.drop 129).take 2

set_option maxRecDepth 100000 in shrincs_block stHeadSym   := symRun {} stHeadBlk   0x2808#64 3
set_option maxRecDepth 100000 in shrincs_block stLeafChkS  := symRun {} stLeafChk   0x280c#64 3
set_option maxRecDepth 100000 in shrincs_block stPadPrfS   := symRun {} stPadPrfPre 0x2810#64 26
set_option maxRecDepth 100000 in shrincs_block stPadPk0S   := symRun {} stPadPk0    0x286c#64 12
set_option maxRecDepth 100000 in shrincs_block stPadPk1S   := symRun {} stPadPk1    0x288c#64 4
set_option maxRecDepth 100000 in shrincs_block stPadPk2S   := symRun {} stPadPk2    0x2894#64 4
set_option maxRecDepth 100000 in shrincs_block stPadPk3S   := symRun {} stPadPk3    0x289c#64 4
set_option maxRecDepth 100000 in shrincs_block stPadPk4S   := symRun {} stPadPk4    0x28a4#64 12
set_option maxRecDepth 100000 in shrincs_block stPadTailS  := symRun {} stPadTail   0x28cc#64 6
set_option maxRecDepth 100000 in shrincs_block stRealLeafS := symRun {} stRealLeaf  0x28d8#64 8
set_option maxRecDepth 100000 in shrincs_block stRecPreLS  := symRun {} stRecPreL   0x28e8#64 10
set_option maxRecDepth 100000 in shrincs_block stRecMidS   := symRun {} stRecMid    0x2904#64 12
set_option maxRecDepth 100000 in shrincs_block stAuthPreS  := symRun {} stAuthPre   0x2928#64 16
set_option maxRecDepth 100000 in shrincs_block stAuthRS    := symRun {} stAuthR     0x2958#64 12
set_option maxRecDepth 100000 in shrincs_block stAuthLChkS := symRun {} stAuthLChk  0x297c#64 4
set_option maxRecDepth 100000 in shrincs_block stAuthLPreS := symRun {} stAuthLPre  0x2984#64 3
set_option maxRecDepth 100000 in shrincs_block stMrgChk0S  := symRun {} stMrgChk0   0x298c#64 5
set_option maxRecDepth 100000 in shrincs_block stMrgChk1S  := symRun {} stMrgChk1   0x2998#64 4
set_option maxRecDepth 100000 in shrincs_block stMrgSet0S  := symRun {} stMrgSet0   0x29a0#64 3
set_option maxRecDepth 100000 in shrincs_block stMrgZeroS  := symRun {} stMrgZero   0x29a8#64 6
set_option maxRecDepth 100000 in shrincs_block stSkipChk0S := symRun {} stSkipChk0  0x29b8#64 4
set_option maxRecDepth 100000 in shrincs_block stSkipChk1S := symRun {} stSkipChk1  0x29c0#64 4
set_option maxRecDepth 100000 in shrincs_block stSkipZeroS := symRun {} stSkipZero  0x29c8#64 6
set_option maxRecDepth 100000 in shrincs_block stHashPreS  := symRun {} stHashPre   0x29d8#64 12
set_option maxRecDepth 100000 in shrincs_block stRedPreS   := symRun {} stRedPre    0x2a00#64 4
set_option maxRecDepth 100000 in shrincs_block stEpiS      := symRun {} stEpi       0x2a0c#64 4

private theorem stHeadP     : regFilePreserved sgClob stHeadSym.res.st.regs   = true := rfl
private theorem stLeafChkP  : regFilePreserved sgClob stLeafChkS.res.st.regs  = true := rfl
private theorem stPadPrfP   : regFilePreserved sgClob stPadPrfS.res.st.regs   = true := rfl
private theorem stPadPk0P   : regFilePreserved sgClob stPadPk0S.res.st.regs   = true := rfl
private theorem stPadPk1P   : regFilePreserved sgClob stPadPk1S.res.st.regs   = true := rfl
private theorem stPadPk2P   : regFilePreserved sgClob stPadPk2S.res.st.regs   = true := rfl
private theorem stPadPk3P   : regFilePreserved sgClob stPadPk3S.res.st.regs   = true := rfl
private theorem stPadPk4P   : regFilePreserved sgClob stPadPk4S.res.st.regs   = true := rfl
private theorem stPadTailP  : regFilePreserved sgClob stPadTailS.res.st.regs  = true := rfl
private theorem stRealLeafP : regFilePreserved sgClob stRealLeafS.res.st.regs = true := rfl
private theorem stRecPreLP  : regFilePreserved (.x2 :: sgClob) stRecPreLS.res.st.regs = true := rfl
private theorem stRecMidP   : regFilePreserved sgClob stRecMidS.res.st.regs   = true := rfl
private theorem stAuthPreP  : regFilePreserved sgClob stAuthPreS.res.st.regs  = true := rfl
private theorem stAuthRP    : regFilePreserved sgClob stAuthRS.res.st.regs    = true := rfl
private theorem stAuthLChkP : regFilePreserved sgClob stAuthLChkS.res.st.regs = true := rfl
private theorem stAuthLPreP : regFilePreserved sgClob stAuthLPreS.res.st.regs = true := rfl
private theorem stMrgChk0P  : regFilePreserved sgClob stMrgChk0S.res.st.regs  = true := rfl
private theorem stMrgChk1P  : regFilePreserved sgClob stMrgChk1S.res.st.regs  = true := rfl
private theorem stMrgSet0P  : regFilePreserved sgClob stMrgSet0S.res.st.regs  = true := rfl
private theorem stMrgZeroP  : regFilePreserved sgClob stMrgZeroS.res.st.regs  = true := rfl
private theorem stSkipChk0P : regFilePreserved sgClob stSkipChk0S.res.st.regs = true := rfl
private theorem stSkipChk1P : regFilePreserved sgClob stSkipChk1S.res.st.regs = true := rfl
private theorem stSkipZeroP : regFilePreserved sgClob stSkipZeroS.res.st.regs = true := rfl
private theorem stHashPreP  : regFilePreserved sgClob stHashPreS.res.st.regs  = true := rfl
private theorem stRedPreP   : regFilePreserved sgClob stRedPreS.res.st.regs   = true := rfl
private theorem stEpiP      : regFilePreserved [.x1, .x2] stEpiS.res.st.regs  = true := rfl

private theorem stHeadNil     : stHeadSym.res.st.mem   = [] := rfl
private theorem stLeafChkNil  : stLeafChkS.res.st.mem  = [] := rfl
private theorem stPadTailNil  : stPadTailS.res.st.mem  = [] := rfl
private theorem stRealLeafNil : stRealLeafS.res.st.mem = [] := rfl
private theorem stAuthPreNil  : stAuthPreS.res.st.mem  = [] := rfl
private theorem stAuthLChkNil : stAuthLChkS.res.st.mem = [] := rfl
private theorem stAuthLPreNil : stAuthLPreS.res.st.mem = [] := rfl
private theorem stMrgChk0Nil  : stMrgChk0S.res.st.mem  = [] := rfl
private theorem stMrgChk1Nil  : stMrgChk1S.res.st.mem  = [] := rfl
private theorem stMrgSet0Nil  : stMrgSet0S.res.st.mem  = [] := rfl
private theorem stMrgZeroNil  : stMrgZeroS.res.st.mem  = [] := rfl
private theorem stSkipChk0Nil : stSkipChk0S.res.st.mem = [] := rfl
private theorem stSkipChk1Nil : stSkipChk1S.res.st.mem = [] := rfl
private theorem stSkipZeroNil : stSkipZeroS.res.st.mem = [] := rfl
private theorem stHashPreNil  : stHashPreS.res.st.mem  = [] := rfl
private theorem stRedPreNil   : stRedPreS.res.st.mem   = [] := rfl
private theorem stEpiNil      : stEpiS.res.st.mem      = [] := rfl

/-! ## 3. Leaf Helpers (`EXT-PAD` & Real Leaf) -/

private theorem st_pad_pk_prep (l tree base : Nat) (hl : l < 4) (hbase : base < 1024) (pAns : BitVec 256)
    (v1 : MachineState) (hv1pc : v1.pc = 0x286c#64)
    (hv1_8 : v1.getReg .x8 = BitVec.ofNat 64 l) (hv1_9 : v1.getReg .x9 = BitVec.ofNat 64 tree)
    (hv1_12 : v1.getReg .x12 = ADDR_HOUT) (hv1_31 : v1.getReg .x31 = BitVec.ofNat 64 base)
    (hwh : v1.getMem ADDR_HOUT = pAns.extractLsb' 0 64 ∧
           v1.getMem (ADDR_HOUT + 8#64) = pAns.extractLsb' 64 64 ∧
           v1.getMem (ADDR_HOUT + 16#64) = pAns.extractLsb' 128 64 ∧
           v1.getMem (ADDR_HOUT + 24#64) = pAns.extractLsb' 192 64) :
    ∃ v2 : MachineState,
      Steps signImage v1 23 23 v2 ∧
      v2.pc = 0x28c8#64 ∧
      v2.getReg .x5 = 0#64 ∧
      v2.getReg .x10 = ADDR_HBUF ∧
      v2.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧
      v2.getReg .x12 = ADDR_HOUT ∧
      hashInput v2 = sgPadLeafQuery l tree base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128) ∧
      RegsPreserved sgClob v1 v2 ∧
      MemEqOutside [(0x1000, 0x1040)] v1 v2 := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hdisjH : ∀ a : Word, a.toNat = 0x1200 ∨ a.toNat = 0x1208 ∨ a.toNat = 0x1210 ∨ a.toNat = 0x1218 →
      ∀ r ∈ [(0x1000, 0x1040)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
    intro a ha r hr; simp at hr; subst hr; rcases ha with h | h | h | h <;> omega
  have hsub0 : CodeAt signImage 0x286c#64 stPadPk0 := shts_code_sub (lo := 25) (len := 8) (by decide)
  have hst0 : Steps signImage v1 8 8 (stPadPk0S.res.st.toState v1 (stPadPk0S.res.pc.eval v1)) :=
    Steps.of_eq (symRun_sound stPadPk0S hsub0 v1 hv1pc trivial) rfl rfl
  set a0 := stPadPk0S.res.st.toState v1 (stPadPk0S.res.pc.eval v1) with ha0
  have ha0pc : a0.pc = 0x288c#64 := by simp only [ha0, SymState.toState_pc, stPadPk0S.res, E.eval]
  have ha0_7 : a0.getReg .x7 = 0x1000#64 := by simp only [ha0, SymState.toState_getReg, stPadPk0S.res, RegFile.get, E.eval]
  have ha0_12 : a0.getReg .x12 = ADDR_HOUT := by simp only [ha0, SymState.toState_getReg, stPadPk0S.res, RegFile.get, E.eval, hv1_12]
  have hmem0 : MemEqOutside [(0x1000, 0x1040)] v1 a0 := SymState.memEqOutside v1 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [stPadPk0S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
  have hregs0 : RegsPreserved sgClob v1 a0 := SymState.regsPreserved stPadPk0P v1 _
  have hsub1 : CodeAt signImage 0x288c#64 stPadPk1 := shts_code_sub (lo := 33) (len := 2) (by decide)
  have hobl1 : stPadPk1S.res.obligs a0 := by
    simp only [Result.obligs, stPadPk1S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha0_7, ha0_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst1 : Steps signImage a0 2 2 (stPadPk1S.res.st.toState a0 (stPadPk1S.res.pc.eval a0)) :=
    Steps.of_eq (symRun_sound stPadPk1S hsub1 a0 ha0pc hobl1) rfl rfl
  set a1 := stPadPk1S.res.st.toState a0 (stPadPk1S.res.pc.eval a0) with ha1
  have ha1pc : a1.pc = 0x2894#64 := by simp only [ha1, SymState.toState_pc, stPadPk1S.res, E.eval]
  have ha1_7 : a1.getReg .x7 = 0x1000#64 := by simp only [ha1, SymState.toState_getReg, stPadPk1S.res, RegFile.get, E.eval, ha0_7]
  have ha1_12 : a1.getReg .x12 = ADDR_HOUT := by simp only [ha1, SymState.toState_getReg, stPadPk1S.res, RegFile.get, E.eval, ha0_12]
  have hmem1 : MemEqOutside [(0x1000, 0x1040)] a0 a1 := SymState.memEqOutside a0 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [stPadPk1S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ha0_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hregs1 : RegsPreserved sgClob a0 a1 := SymState.regsPreserved stPadPk1P a0 _
  have hsub2 : CodeAt signImage 0x2894#64 stPadPk2 := shts_code_sub (lo := 35) (len := 2) (by decide)
  have hobl2 : stPadPk2S.res.obligs a1 := by
    simp only [Result.obligs, stPadPk2S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1_7, ha1_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst2 : Steps signImage a1 2 2 (stPadPk2S.res.st.toState a1 (stPadPk2S.res.pc.eval a1)) :=
    Steps.of_eq (symRun_sound stPadPk2S hsub2 a1 ha1pc hobl2) rfl rfl
  set a2 := stPadPk2S.res.st.toState a1 (stPadPk2S.res.pc.eval a1) with ha2
  have ha2pc : a2.pc = 0x289c#64 := by simp only [ha2, SymState.toState_pc, stPadPk2S.res, E.eval]
  have ha2_7 : a2.getReg .x7 = 0x1000#64 := by simp only [ha2, SymState.toState_getReg, stPadPk2S.res, RegFile.get, E.eval, ha1_7]
  have ha2_12 : a2.getReg .x12 = ADDR_HOUT := by simp only [ha2, SymState.toState_getReg, stPadPk2S.res, RegFile.get, E.eval, ha1_12]
  have hmem2 : MemEqOutside [(0x1000, 0x1040)] a1 a2 := SymState.memEqOutside a1 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [stPadPk2S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ha1_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hregs2 : RegsPreserved sgClob a1 a2 := SymState.regsPreserved stPadPk2P a1 _
  have hsub3 : CodeAt signImage 0x289c#64 stPadPk3 := shts_code_sub (lo := 37) (len := 2) (by decide)
  have hobl3 : stPadPk3S.res.obligs a2 := by
    simp only [Result.obligs, stPadPk3S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha2_7, ha2_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst3 : Steps signImage a2 2 2 (stPadPk3S.res.st.toState a2 (stPadPk3S.res.pc.eval a2)) :=
    Steps.of_eq (symRun_sound stPadPk3S hsub3 a2 ha2pc hobl3) rfl rfl
  set a3 := stPadPk3S.res.st.toState a2 (stPadPk3S.res.pc.eval a2) with ha3
  have ha3pc : a3.pc = 0x28a4#64 := by simp only [ha3, SymState.toState_pc, stPadPk3S.res, E.eval]
  have ha3_7 : a3.getReg .x7 = 0x1000#64 := by simp only [ha3, SymState.toState_getReg, stPadPk3S.res, RegFile.get, E.eval, ha2_7]
  have ha3_12 : a3.getReg .x12 = ADDR_HOUT := by simp only [ha3, SymState.toState_getReg, stPadPk3S.res, RegFile.get, E.eval, ha2_12]
  have hmem3 : MemEqOutside [(0x1000, 0x1040)] a2 a3 := SymState.memEqOutside a2 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [stPadPk3S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ha2_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hregs3 : RegsPreserved sgClob a2 a3 := SymState.regsPreserved stPadPk3P a2 _
  have hsub4 : CodeAt signImage 0x28a4#64 stPadPk4 := shts_code_sub (lo := 39) (len := 9) (by decide)
  have hobl4 : stPadPk4S.res.obligs a3 := by
    simp only [Result.obligs, stPadPk4S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha3_7, ha3_12, ADDR_HOUT]
    exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
           accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
  have hst4 : Steps signImage a3 9 9 (stPadPk4S.res.st.toState a3 (stPadPk4S.res.pc.eval a3)) :=
    Steps.of_eq (symRun_sound stPadPk4S hsub4 a3 ha3pc hobl4) rfl rfl
  set v2 := stPadPk4S.res.st.toState a3 (stPadPk4S.res.pc.eval a3) with hv2
  have hv2pc : v2.pc = 0x28c8#64 := by simp only [hv2, SymState.toState_pc, stPadPk4S.res, E.eval]
  have hv2_5 : v2.getReg .x5 = 0#64 := by simp only [hv2, SymState.toState_getReg, stPadPk4S.res, RegFile.get, E.eval]
  have hv2_10 : v2.getReg .x10 = ADDR_HBUF := by simp only [hv2, SymState.toState_getReg, stPadPk4S.res, RegFile.get, E.eval, ha3_7, ADDR_HBUF]
  have hv2_11 : v2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hv2, SymState.toState_getReg, stPadPk4S.res, RegFile.get, E.eval]
  have hv2_12 : v2.getReg .x12 = ADDR_HOUT := by simp only [hv2, SymState.toState_getReg, stPadPk4S.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem4 : MemEqOutside [(0x1000, 0x1040)] a3 v2 := SymState.memEqOutside a3 _ (by
    intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
    simp only [stPadPk4S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (simp only [Addr.eval, E.eval, ha3_7]; exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  have hregs4 : RegsPreserved sgClob a3 v2 := SymState.regsPreserved stPadPk4P a3 _
  have h4k : ∀ a : Word, a ≠ 0x1028#64 → a ≠ 0x1030#64 → a ≠ 0x1038#64 → v2.getMem a = a3.getMem a := by
    intro a h1 h2 h3
    simp only [hv2, SymState.toState_getMem, stPadPk4S.res, memEval, Addr.eval, E.eval, ha3_7,
      show (0x1000#64 + 0x28#64 = 0x1028#64) from rfl, show (0x1000#64 + 0x30#64 = 0x1030#64) from rfl,
      show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl, if_neg h3, if_neg h2, if_neg h1]
  have h3k : ∀ a : Word, a ≠ 0x1020#64 → a3.getMem a = a2.getMem a := by
    intro a h1; simp only [ha3, SymState.toState_getMem, stPadPk3S.res, memEval, Addr.eval, E.eval, ha2_7,
      show (0x1000#64 + 0x20#64 = 0x1020#64) from rfl, if_neg h1]
  have h2k : ∀ a : Word, a ≠ 0x1018#64 → a2.getMem a = a1.getMem a := by
    intro a h1; simp only [ha2, SymState.toState_getMem, stPadPk2S.res, memEval, Addr.eval, E.eval, ha1_7,
      show (0x1000#64 + 0x18#64 = 0x1018#64) from rfl, if_neg h1]
  have h1k : ∀ a : Word, a ≠ 0x1010#64 → a1.getMem a = a0.getMem a := by
    intro a h1; simp only [ha1, SymState.toState_getMem, stPadPk1S.res, memEval, Addr.eval, E.eval, ha0_7,
      show (0x1000#64 + 0x10#64 = 0x1010#64) from rfl, if_neg h1]
  have hex := extract256_lo_words pAns
  have hq2 : hashInput v2 = sgPadLeafQuery l tree base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128) := by
    rw [hashInput_eq_mkQuery v2 ADDR_HBUF 1 (by decide) hv2_10 hv2_11 (by decide) (by decide)]
    apply mkQuery_congr; intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide), h2k _ (by decide), h1k _ (by decide)]
      simp only [ha0, SymState.toState_getMem, stPadPk0S.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hv1_8, hv1_31, show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
        if_neg (by decide : (0x1000#64 : Word) ≠ 0x1008#64), ite_true]
      rw [kg_or_shift (by decide) (by decide) (by omega), kg_or_shift (by omega) (by decide) (by omega)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide), h2k _ (by decide), h1k _ (by decide)]
      simp only [ha0, SymState.toState_getMem, stPadPk0S.res, memEval, Addr.eval, E.eval, hv1_9, ite_true]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide), h2k _ (by decide)]
      simp only [ha1, SymState.toState_getMem, stPadPk1S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0_7, ha0_12,
        show (0x1000#64 + 0x10#64 = 0x1010#64) from rfl, ite_true]
      rw [hmem0 _ (hdisjH _ (Or.inl rfl)), hwh.1, hex.1]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from rfl,
          h4k _ (by decide) (by decide) (by decide), h3k _ (by decide)]
      simp only [ha2, SymState.toState_getMem, stPadPk2S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha1_7, ha1_12,
        show (0x1000#64 + 0x18#64 = 0x1018#64) from rfl, ite_true]
      rw [hmem1 _ (hdisjH _ (Or.inr (Or.inl rfl))), hmem0 _ (hdisjH _ (Or.inr (Or.inl rfl))), hwh.2.1, hex.2.1]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from rfl,
          h4k _ (by decide) (by decide) (by decide)]
      simp only [ha3, SymState.toState_getMem, stPadPk3S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha2_7, ha2_12,
        show (0x1000#64 + 0x20#64 = 0x1020#64) from rfl, ite_true]
      rw [hmem2 _ (hdisjH _ (Or.inr (Or.inr (Or.inl rfl)))), hmem1 _ (hdisjH _ (Or.inr (Or.inr (Or.inl rfl)))),
          hmem0 _ (hdisjH _ (Or.inr (Or.inr (Or.inl rfl)))), hwh.2.2.1, hex.2.2.1]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from rfl]
      simp only [hv2, SymState.toState_getMem, stPadPk4S.res, memEval, Addr.eval, E.eval, BinOp.eval, ha3_7, ha3_12,
        show (0x1000#64 + 0x28#64 = 0x1028#64) from rfl, show (0x1000#64 + 0x30#64 = 0x1030#64) from rfl,
        show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl,
        if_neg (by decide : (0x1028#64 : Word) ≠ 0x1038#64),
        if_neg (by decide : (0x1028#64 : Word) ≠ 0x1030#64), ite_true]
      rw [hmem3 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))), hmem2 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))),
          hmem1 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))), hmem0 _ (hdisjH _ (Or.inr (Or.inr (Or.inr rfl)))),
          hwh.2.2.2, hex.2.2.2]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from rfl]
      simp only [hv2, SymState.toState_getMem, stPadPk4S.res, memEval, Addr.eval, E.eval, ha3_7,
        show (0x1000#64 + 0x30#64 = 0x1030#64) from rfl, show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl,
        if_neg (by decide : (0x1030#64 : Word) ≠ 0x1038#64), ite_true]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl]
      simp only [hv2, SymState.toState_getMem, stPadPk4S.res, memEval, Addr.eval, E.eval, ha3_7,
        show (0x1000#64 + 0x38#64 = 0x1038#64) from rfl, ite_true]; rfl
  exact ⟨v2, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl,
    hv2pc, hv2_5, hv2_10, hv2_11, hv2_12, hq2,
    (((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
      hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h),
    fun a ha => by rw [hmem4 a ha, hmem3 a ha, hmem2 a ha, hmem1 a ha, hmem0 a ha]⟩

private theorem st_leaf (skSeed : BitVec 128) (l tree targetLeaf s1Idx base : Nat)
    (hl : l < 4) (htgtLt : targetLeaf < htN l) (hs1Lt : s1Idx < htL l) (hbase : base < 2 ^ htHeight l)
    (digits : Nat → Nat)
    (sp : Word) (hspLo : 0x10000 + 48 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sub) (hsp : s.getReg .x2 = sp)
    (htr : SgTreeRegs s l tree targetLeaf) (hsk : SkSeedAt s skSeed)
    (hs1 : s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 s1Idx)
    (hdig : SgDigitsAt s l digits)
    (ha0 : s.getReg .x10 = 0#64) (ha1 : s.getReg .x11 = BitVec.ofNat 64 base) :
    SimRun signImage s (sgSubtree skSeed l tree targetLeaf digits 0 base) (sgSubFuel 0)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.node ∧
        t.getReg .x15 = nodeLo1 res.node ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
        (¬ (l = 3 ∧ base = targetLeaf) → InMerkle res.node) ∧
        (base = targetLeaf → ∃ mids, res.mids = some mids ∧ mids.length = htL l ∧ SgMidsNarrAt t l s1Idx mids ∧ SgMidsDom l digits mids) ∧
        (base = targetLeaf → res.auth.length = 0 ∧ SgAuthNarrAt t l res.auth ∧ SgAuthDom res.auth) ∧
        (res.child = none) ∧
        c.cycles ≤ sgSubCycles l 0 ∧
        RegsPreserved sgClob s t ∧
        MemEqOutside (sgSubMemRanges l sp 0 (decide (targetLeaf / 2 ^ 0 = base))) s t) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hb := sgLayer_bounds l hl
  have hbase1024 : base < 1024 := by
    have : 2 ^ htHeight l ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hb.2.2.2.2.2.2.2.2
    omega
  have hsubHead : CodeAt signImage 0x2808#64 stHeadBlk := shts_code_sub (lo := 0) (len := 1) (by decide)
  have hstHead : Steps signImage s 1 1 (stHeadSym.res.st.toState s (stHeadSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound stHeadSym hsubHead s hpc trivial) rfl rfl
  set u0 := stHeadSym.res.st.toState s (stHeadSym.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x280c#64 := by simp only [hu0, SymState.toState_pc, stHeadSym.res, E.eval, CmpOp.eval, ha0]; decide
  have hregs0 : RegsPreserved sgClob s u0 := SymState.regsPreserved stHeadP s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil stHeadNil s _
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 base := by simp only [hu0, SymState.toState_getReg, stHeadSym.res, RegFile.get, E.eval, ha1]
  have hu0_18 : u0.getReg .x18 = BitVec.ofNat 64 (htN l) := (hregs0 .x18 (by decide)).trans htr.2.2.1
  have hsubChk : CodeAt signImage 0x280c#64 stLeafChk := shts_code_sub (lo := 1) (len := 1) (by decide)
  have hstChk : Steps signImage u0 1 1 (stLeafChkS.res.st.toState u0 (stLeafChkS.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound stLeafChkS hsubChk u0 hu0pc trivial) rfl rfl
  set u1 := stLeafChkS.res.st.toState u0 (stLeafChkS.res.pc.eval u0) with hu1
  have hregs1 : RegsPreserved sgClob s u1 := hregs0.trans (SymState.regsPreserved stLeafChkP u0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil stLeafChkNil u0 _ a).trans (hmem0 a)
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 base := by simp only [hu1, SymState.toState_getReg, stLeafChkS.res, RegFile.get, E.eval, hu0_11]
  have hu1tr : SgTreeRegs u1 l tree targetLeaf :=
    sgTreeRegs_of_pres htr hregs1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hu1sk : SkSeedAt u1 skSeed := ⟨(hmem1 _).trans hsk.1, (hmem1 _).trans hsk.2⟩
  have hst01 : Steps signImage s 2 2 u1 := Steps.of_eq (hstHead.trans hstChk) rfl rfl
  by_cases hpad : base ≥ htN l
  · -- EXT-PAD leaf
    simp only [sgSubtree, hpad, ↓reduceIte]
    have hneTgt : base ≠ targetLeaf := by omega
    have hu1pc : u1.pc = 0x2810#64 := by
      simp only [hu1, SymState.toState_pc, stLeafChkS.res, E.eval, CmpOp.eval, hu0_11, hu0_18]
      have hcmp : BitVec.ult (BitVec.ofNat 64 base) (BitVec.ofNat 64 (htN l)) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      simp [hcmp]
    have hsubP1 : CodeAt signImage 0x2810#64 stPadPrfPre := shts_code_sub (lo := 2) (len := 22) (by decide)
    have hstP1 : Steps signImage u1 22 22 (stPadPrfS.res.st.toState u1 (stPadPrfS.res.pc.eval u1)) :=
      Steps.of_eq (symRun_sound stPadPrfS hsubP1 u1 hu1pc trivial) rfl rfl
    set v0 := stPadPrfS.res.st.toState u1 (stPadPrfS.res.pc.eval u1) with hv0
    have hv0pc : v0.pc = 0x2868#64 := by simp only [hv0, SymState.toState_pc, stPadPrfS.res, E.eval]
    have hregsP1 : RegsPreserved sgClob u1 v0 := SymState.regsPreserved stPadPrfP u1 _
    have hmemP1 : MemEqOutside [(0x1000, 0x1040)] u1 v0 := SymState.memEqOutside u1 _ (by
      intro kv hkv addr had; have hdisj := had (0x1000, 0x1040) List.mem_cons_self
      simp only [stPadPrfS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
    have hf_ec1 : fetch signImage v0 = some (.base .ECALL) := shts_ecall_at (lo := 24) (by decide) shts_w24 v0 hv0pc
    have hv0_5 : v0.getReg .x5 = 0#64 := by simp only [hv0, SymState.toState_getReg, stPadPrfS.res, RegFile.get, E.eval]
    have hv0_10 : v0.getReg .x10 = ADDR_HBUF := by simp only [hv0, SymState.toState_getReg, stPadPrfS.res, RegFile.get, E.eval, ADDR_HBUF]
    have hv0_11 : v0.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hv0, SymState.toState_getReg, stPadPrfS.res, RegFile.get, E.eval]
    have hv0_12 : v0.getReg .x12 = ADDR_HOUT := by simp only [hv0, SymState.toState_getReg, stPadPrfS.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv0_31 : v0.getReg .x31 = BitVec.ofNat 64 base := by simp only [hv0, SymState.toState_getReg, stPadPrfS.res, RegFile.get, E.eval, hu1_11]
    have hhv1 : hashArgumentsValid v0 = true :=
      hashArgumentsValid_of v0 ADDR_HBUF ADDR_HOUT 1 hv0_10 hv0_11 hv0_12 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hq1 : hashInput v0 = sgWotsPrfQuery l tree base 0 skSeed := by
      rw [hashInput_eq_mkQuery v0 ADDR_HBUF 1 (by decide) hv0_10 hv0_11 (by decide) (by decide)]
      apply mkQuery_congr; intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hv0, stPadPrfS.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 0) = 0x1000#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 1) = 0x1008#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 4) = 0x1020#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 5) = 0x1028#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 6) = 0x1030#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 7) = 0x1038#64) from rfl]
         repeat first | rw [if_pos rfl] | rw [if_neg (by decide)])
      · simp only [hu1tr.1, hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl]
        rw [kg_or_shift (by decide) (by decide) (by omega), kg_or_shift (by omega) (by decide) (by omega)]; simp
      · exact hu1tr.2.1
      · exact hu1sk.1
      · exact hu1sk.2
      · rfl
      · rfl
      · rfl
      · rfl
    have hhash1 := SimRun.of_hash hf_ec1 hv0_5 hhv1 hq1
    have hrunPad := (SimRun.steps_then (hst01.trans hstP1) hhash1).bind
      (ideal₂ := fun pAns => do
        let pkAns ← HashSpec.query (sgPadLeafQuery l tree base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128))
        pure (⟨merkleNodeOf pkAns, none, [], none⟩ : SgSubRes))
      (m₂ := 60)
      (P₂ := fun v1 _ _ t res c2 =>
        t.pc = v1.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
        InMerkle res.node ∧
        res.child = none ∧ c2.cycles ≤ 250 ∧ RegsPreserved sgClob v1 t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] v1 t)
      (by
        intro v1 pAns c1 ⟨_, ⟨hv1eq, _⟩, _, _⟩ _
        subst hv1eq
        have hv1pc : (writeHash v0 pAns).pc = 0x286c#64 := by change v0.pc + 4#64 = _; rw [hv0pc]; decide
        have hwh1 := writeHash_getMem_eq v0 pAns; rw [hv0_12] at hwh1
        obtain ⟨v2, hstP2, hv2pc, hv2_5, hv2_10, hv2_11, hv2_12, hq2, hregsP2, hmemP2⟩ :=
          st_pad_pk_prep l tree base hl hbase1024 pAns (writeHash v0 pAns) hv1pc
            (by rw [writeHash_getReg, hregsP1 .x8 (by decide), hu1tr.1])
            (by rw [writeHash_getReg, hregsP1 .x9 (by decide), hu1tr.2.1])
            (by rw [writeHash_getReg, hv0_12]) (by rw [writeHash_getReg, hv0_31]) hwh1
        have hf_ec2 : fetch signImage v2 = some (.base .ECALL) := shts_ecall_at (lo := 48) (by decide) shts_w48 v2 hv2pc
        have hhv2 : hashArgumentsValid v2 = true :=
          hashArgumentsValid_of v2 ADDR_HBUF ADDR_HOUT 1 hv2_10 hv2_11 hv2_12 (by decide)
            (by decide) (by decide) (by decide) (by decide)
        have hrun2 := (SimRun.steps_then hstP2 (SimRun.of_hash hf_ec2 hv2_5 hhv2 hq2)).bind
          (ideal₂ := fun pkAns => pure (⟨merkleNodeOf pkAns, none, [], none⟩ : SgSubRes)) (m₂ := 25)
          (P₂ := fun v3 _ _ t res c3 =>
            t.pc = v2.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
            InMerkle res.node ∧
            res.child = none ∧ c3.cycles = 21 ∧ RegsPreserved sgClob v3 t ∧ (∀ a, t.getMem a = v3.getMem a))
          (by
            intro v3 pkAns c2 ⟨_, ⟨hv3eq, _⟩, _, _⟩ _
            subst hv3eq
            have hv3pc : (writeHash v2 pkAns).pc = 0x28cc#64 := by change v2.pc + 4#64 = _; rw [hv2pc]; decide
            have hsubTail : CodeAt signImage 0x28cc#64 stPadTail := shts_code_sub (lo := 49) (len := 3) (by decide)
            have hstTail : Steps signImage (writeHash v2 pkAns) 3 3
                (stPadTailS.res.st.toState (writeHash v2 pkAns) (stPadTailS.res.pc.eval (writeHash v2 pkAns))) :=
              Steps.of_eq (symRun_sound stPadTailS hsubTail (writeHash v2 pkAns) hv3pc trivial) rfl rfl
            set v4 := stPadTailS.res.st.toState (writeHash v2 pkAns) (stPadTailS.res.pc.eval (writeHash v2 pkAns)) with hv4
            have hv4pc : v4.pc = SG_PC_hout_red := by simp only [hv4, SymState.toState_pc, stPadTailS.res, E.eval, SG_PC_hout_red]
            have hmem4 : ∀ a, v4.getMem a = (writeHash v2 pkAns).getMem a := SymState.memEq_of_nil stPadTailNil _ _
            have hwh2 := writeHash_getMem_eq v2 pkAns; rw [hv2_12] at hwh2
            obtain ⟨t, hstHR, htpc, ht14, ht15, ht16, hregsHR, hmemHR⟩ :=
              houtRed_merkle_spec Base.codeAt_houtRed_sign v4 hv4pc pkAns
                (by rw [hmem4]; exact hwh2.1) (by rw [hmem4]; exact hwh2.2.1) (by rw [hmem4]; exact hwh2.2.2.1)
                (by simp only [hv4, SymState.toState_getReg, stPadTailS.res, RegFile.get, E.eval])
                (by simp only [hv4, SymState.toState_getReg, stPadTailS.res, RegFile.get, E.eval])
            have h34 : RegsPreserved sgClob (writeHash v2 pkAns) v4 := SymState.regsPreserved stPadTailP (writeHash v2 pkAns) _
            have hsubHR : ∀ r, r ∈ houtRedClob → r ∈ sgClob := by decide
            refine (SimRun.of_steps_val (⟨merkleNodeOf pkAns, none, [], none⟩ : SgSubRes) (Steps.of_eq (hstTail.trans hstHR) rfl rfl)).conseq (by decide) ?_
            rintro t' res c3 ⟨rfl, rfl, rfl⟩ _
            exact ⟨by rw [htpc, h34 .x1 (by decide), writeHash_getReg], ht14, ht15, ht16,
              inMerkle_merkleNodeOf pkAns, rfl, rfl,
              fun r hr => by rw [hregsHR r (fun hm => hr (hsubHR r hm)), h34 r hr],
              fun a => (hmemHR a).trans (hmem4 a)⟩)
        refine hrun2.conseq (by decide) ?_
        rintro t res c ⟨v3, pkAns, c2, c3, ⟨c0, ⟨hv3eq, hc0eq⟩, _, hc2eq⟩, _, ⟨htpc, ht14, ht15, ht16, hmk, hch, hc3eq, hregsTail, hmemTail⟩, _, rfl⟩ _
        subst hv3eq hc0eq hc2eq
        refine ⟨by rw [htpc, hregsP2 .x1 (by decide)], ht14, ht15, ht16, hmk, hch,
          by have hbq : (sgPadLeafQuery l tree base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128)).blocks = 1 := rfl
             simp only [ExecCost.add, hc3eq, hbq, ORACLE_QUERY_RISCV_CYCLES]; omega,
          hregsP2.trans ((writeHash_regsPreserved sgClob v2 pkAns).trans hregsTail (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
          fun a ha => ?_⟩
        have haH := ha (0x1200, 0x1220) (by simp)
        have ha1 : ∀ r ∈ [(0x1000, 0x1040)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by intro r hr; simp at hr; subst hr; exact ha _ List.mem_cons_self
        have hwne2 : (writeHash v2 pkAns).getMem a = v2.getMem a := writeHash_getMem_ne v2 pkAns a
          (by rw [hv2_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
          (by rw [hv2_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
          (by rw [hv2_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
          (by rw [hv2_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
        rw [hmemTail a, hwne2, hmemP2 a ha1])
    refine hrunPad.conseq (by unfold sgSubFuel; decide) ?_
    rintro t res c ⟨v1, pAns, c1, c2, ⟨c0, ⟨hv1eq, hc0eq⟩, _, hc1eq⟩, _, ⟨htpc, ht14, ht15, ht16, hmk, hch, hc2le, hregs2t, hmem2t⟩, _, rfl⟩ _
    subst hv1eq hc0eq hc1eq
    refine ⟨by rw [htpc, writeHash_getReg, hregsP1 .x1 (by decide), hregs1 .x1 (by decide)],
      ht14, ht15, ht16, fun _ => hmk, fun h => by omega, fun h => by omega, hch,
      by have hbq : (sgWotsPrfQuery l tree base 0 skSeed).blocks = 1 := rfl
         simp only [ExecCost.add, hbq, ORACLE_QUERY_RISCV_CYCLES, sgSubCycles]
         have : 1000 ≤ sgLeafMaxCycles l := by
           have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
           rcases this with rfl | rfl | rfl | rfl <;> decide
         omega,
      ((hregs1.trans hregsP1 (fun _ h => h) (fun _ h => h)).trans (writeHash_regsPreserved sgClob v0 pAns) (fun _ h => h) (fun _ h => h)).trans hregs2t (fun _ h => h) (fun _ h => h),
      fun a ha => ?_⟩
    have hnotSub : decide (targetLeaf / 2 ^ 0 = base) = false := by simp [hneTgt.symm]
    rw [hnotSub] at ha
    have haB : ∀ r ∈ [(0x1000, 0x1040)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; have := ha (0x1000, 0x1180) (by simp [sgSubMemRanges]); omega
    have haH := ha (0x1200, 0x1220) (by simp [sgSubMemRanges])
    have ha2 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | h1
      · exact haB _ List.mem_cons_self
      · simp at h1; subst h1; exact haH
    have hwne1 : (writeHash v0 pAns).getMem a = v0.getMem a := writeHash_getMem_ne v0 pAns a
      (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
      (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
      (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
      (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
    rw [hmem2t a ha2, hwne1, hmemP1 a haB, hmem1 a]
  · -- Real leaf (`base < htN l`) -> tail-call `ht_build_leaf`
    simp only [sgSubtree, hpad, ↓reduceIte]
    have hbaseLt : base < htN l := by omega
    have hu1pc : u1.pc = 0x28d8#64 := by
      simp only [hu1, SymState.toState_pc, stLeafChkS.res, E.eval, CmpOp.eval, hu0_11, hu0_18]
      have hcmp : BitVec.ult (BitVec.ofNat 64 base) (BitVec.ofNat 64 (htN l)) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      simp [hcmp]
    have hsubRL : CodeAt signImage 0x28d8#64 stRealLeaf := shts_code_sub (lo := 52) (len := 4) (by decide)
    have hstRL : Steps signImage u1 4 4 (stRealLeafS.res.st.toState u1 (stRealLeafS.res.pc.eval u1)) :=
      Steps.of_eq (symRun_sound stRealLeafS hsubRL u1 hu1pc trivial) rfl rfl
    set u2 := stRealLeafS.res.st.toState u1 (stRealLeafS.res.pc.eval u1) with hu2
    have hu2pc : u2.pc = SG_PC_ht_build_leaf := by simp only [hu2, SymState.toState_pc, stRealLeafS.res, E.eval, SG_PC_ht_build_leaf]
    have hregs2 : RegsPreserved sgClob s u2 := hregs1.trans (SymState.regsPreserved stRealLeafP u1 _) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil stRealLeafNil u1 _ a).trans (hmem1 a)
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (if decide (base = targetLeaf) then 1 else 0) := by
      simp only [hu2, SymState.toState_getReg, stRealLeafS.res, RegFile.get, E.eval, BinOp.eval, hu1_11, hu1tr.2.2.2.2.2.2.2.2.1]
      by_cases heq : base = targetLeaf
      · subst heq; simp [BitVec.xor_self, BitVec.ult]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hxor : (BitVec.ofNat 64 base ^^^ BitVec.ofNat 64 targetLeaf).toNat ≠ 0 := by
          intro hz; apply heq
          have h0 : BitVec.ofNat 64 base ^^^ BitVec.ofNat 64 targetLeaf = 0#64 := BitVec.eq_of_toNat_eq hz
          have hEq : BitVec.ofNat 64 base = BitVec.ofNat 64 targetLeaf := by
            have := congrArg (· ^^^ BitVec.ofNat 64 targetLeaf) h0
            simpa [BitVec.xor_assoc, BitVec.xor_self] using this
          have := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_ofNat] at this; omega
        have hlt : BitVec.ult (BitVec.ofNat 64 base ^^^ BitVec.ofNat 64 targetLeaf) 1#64 = false := by
          simp only [BitVec.ult, show (1#64 : Word).toNat = 1 from rfl, decide_eq_false_iff_not]; omega
        simp [hlt]
    have hbl := sgHtBuildLeaf_spec skSeed l tree targetLeaf base s1Idx hl hbaseLt hs1Lt (decide (base = targetLeaf)) digits
      sp (by omega) hspHi hspAl u2 hu2pc ((hregs2 .x2 (by decide)).trans hsp)
      (sgTreeRegs_of_pres htr hregs2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨(hmem2 _).trans hsk.1, (hmem2 _).trans hsk.2⟩
      (by simp only [hu2, SymState.toState_getReg, stRealLeafS.res, RegFile.get, E.eval, hu1_11])
      hu2_11 (fun _ => (hmem2 _).trans hs1)
      (fun _ => sgDigitsAt_of_frame hdig hl (fun a _ => hmem2 a) (fun _ _ _ _ h => False.elim (List.not_mem_nil h)))
    have hmap := (SimRun.steps_then (hst01.trans hstRL) hbl).bind
      (ideal₂ := fun nm => pure (⟨nm.1, if decide (base = targetLeaf) then some nm.2 else none, [], none⟩ : SgSubRes)) (m₂ := 0)
      (P₂ := fun t1 nm _ t res c2 => t = t1 ∧ res = ⟨nm.1, if decide (base = targetLeaf) then some nm.2 else none, [], none⟩ ∧ c2.cycles = 0)
      (fun t nm _ _ _ => (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl (by rintro u r c ⟨rfl, rfl, rfl⟩ _; exact ⟨rfl, rfl, rfl⟩))
    refine hmap.conseq (by unfold sgSubFuel; decide) ?_
    rintro t res c ⟨t1, nm, c1, c2, ⟨cL, ⟨htpc, ht14, ht15, ht16, htMerk, htMids, htCycL, htRegs, htMem⟩, _, hc1eq⟩, _, ⟨rfl, rfl, hc2eq⟩, _, rfl⟩ _
    refine ⟨by rw [htpc, hregs2 .x1 (by decide)], ht14, ht15, ht16,
      fun hnot => htMerk (by intro h; apply hnot; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.2, h.1⟩),
      fun heq => by
        obtain ⟨hml, hmn, hmd⟩ := htMids (by simp [heq])
        exact ⟨nm.2, by simp [heq], hml, hmn, hmd⟩,
      fun _ => ⟨rfl, fun _ hj => by simp at hj, fun _ hj => by simp at hj⟩, rfl,
      by subst hc1eq; simp only [ExecCost.add, hc2eq, sgSubCycles]; omega,
      hregs2.trans htRegs (fun _ h => h) (fun _ h => h),
      fun a ha => ?_⟩
    rw [show decide (targetLeaf / 2 ^ 0 = base) = decide (base = targetLeaf) by simp [eq_comm]] at ha
    cases hdec : decide (base = targetLeaf) <;> simp only [hdec, sgLeafFullMemRanges, Bool.false_eq_true, ↓reduceIte] at htMem ha
    · have haB : ∀ r ∈ ([(0x1000, 0x1180), (0x1200, 0x1220), (0x1400, 0x1580), (0x1800, 0x1810), (sp.toNat - 48, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp [sgSubMemRanges])
        simp at h4; subst h4; exact ha _ (by simp [sgSubMemRanges])
      exact (htMem a haB).trans (hmem2 a)
    · have haB : ∀ r ∈ ([(0x1000, 0x1180), (0x1200, 0x1220), (0x1400, 0x1580), (0x1800, 0x1810), sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 48, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h4 with rfl | h5; · exact ha _ (by simp [sgSubMemRanges])
        rcases List.mem_cons.mp h5 with rfl | h6; · exact ha _ (by simp [sgSubMemRanges])
        simp at h6; subst h6; exact ha _ (by simp [sgSubMemRanges])
      exact (htMem a haB).trans (hmem2 a)

/-! ## 4. Recursive Helpers (`pro`, `mid`, `auth`, `merge`) -/

private theorem st_rec_pro (l h base : Nat) (hl : l < 4) (hh : h < htHeight l) (hbase : base < 2 ^ (htHeight l - (h + 1)))
    (sp : Word) (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sub) (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (h + 1)) (ha1 : s.getReg .x11 = BitVec.ofNat 64 base) :
    ∃ u2 : MachineState,
      Steps signImage s 8 8 u2 ∧
      u2.pc = SG_PC_ht_sub ∧ u2.getReg .x1 = 0x2904#64 ∧ u2.getReg .x2 = sp - 48#64 ∧
      u2.getReg .x10 = BitVec.ofNat 64 h ∧ u2.getReg .x11 = BitVec.ofNat 64 (2 * base) ∧
      u2.getMem (sp - 48#64) = s.getReg .x1 ∧
      u2.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1) ∧
      u2.getMem (sp - 32#64) = BitVec.ofNat 64 base ∧
      RegsPreserved (.x1 :: .x2 :: sgClob) s u2 ∧
      MemEqOutside [(sp.toNat - 48, sp.toNat)] s u2 := by
  have hb := sgLayer_bounds l hl
  have hbase1024 : base < 1024 := by
    have : 2 ^ (htHeight l - (h + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := st_sp_add_neg sp _ 32 rfl (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := st_sp_add_neg sp _ 40 rfl (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := st_sp_add_neg sp _ 48 rfl (by decide) (by decide)
  have hsubHead : CodeAt signImage 0x2808#64 stHeadBlk := shts_code_sub (lo := 0) (len := 1) (by decide)
  have hstHead : Steps signImage s 1 1 (stHeadSym.res.st.toState s (stHeadSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound stHeadSym hsubHead s hpc trivial) rfl rfl
  set u0 := stHeadSym.res.st.toState s (stHeadSym.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x28e8#64 := by
    simp only [hu0, SymState.toState_pc, stHeadSym.res, E.eval, CmpOp.eval, ha0]
    have hne0 : (BitVec.ofNat 64 (h + 1) != 0#64) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
    simp [hne0]
  have hregs0 : RegsPreserved sgClob s u0 := SymState.regsPreserved stHeadP s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil stHeadNil s _
  have hu0sp : u0.getReg .x2 = sp := (hregs0 .x2 (by decide)).trans hsp
  have hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 (h + 1) := by simp only [hu0, SymState.toState_getReg, stHeadSym.res, RegFile.get, E.eval, ha0]
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 base := by simp only [hu0, SymState.toState_getReg, stHeadSym.res, RegFile.get, E.eval, ha1]
  have hsubPre : CodeAt signImage 0x28e8#64 stRecPreL := shts_code_sub (lo := 56) (len := 6) (by decide)
  have hoblPre : stRecPreLS.res.obligs u0 := by
    simp only [Result.obligs, stRecPreLS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu0sp, h32, h40, h48]
    exact ⟨st_hvalSub (by omega) hspHi hspAl 32 (by decide) (by decide) (by decide),
           st_hvalSub (by omega) hspHi hspAl 40 (by decide) (by decide) (by decide),
           st_hvalSub (by omega) hspHi hspAl 48 (by decide) (by decide) (by decide)⟩
  have hstPre : Steps signImage u0 6 6 (stRecPreLS.res.st.toState u0 (stRecPreLS.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound stRecPreLS hsubPre u0 hu0pc hoblPre) rfl rfl
  set u1 := stRecPreLS.res.st.toState u0 (stRecPreLS.res.pc.eval u0) with hu1
  have hu1pc : u1.pc = 0x2900#64 := by simp only [hu1, SymState.toState_pc, stRecPreLS.res, E.eval]
  have hregs1 : RegsPreserved (.x2 :: sgClob) s u1 :=
    (hregs0.mono (fun _ h => List.mem_cons_of_mem _ h)).trans (SymState.regsPreserved stRecPreLP u0 _) (fun _ h => h) (fun _ h => h)
  have hmem01 : MemEqOutside [(sp.toNat - 48, sp.toNat)] u0 u1 := SymState.memEqOutside u0 _ (by
    intro kv hkv addr had; have hdisj := had (sp.toNat - 48, sp.toNat) List.mem_cons_self
    simp only [stRecPreLS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, hu0sp, h32, h40, h48]
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h; omega))
  have hmem1 : MemEqOutside [(sp.toNat - 48, sp.toNat)] s u1 := fun a ha => (hmem01 a ha).trans (hmem0 a)
  have hjalL := shts_jal_ra_at (lo := 62) (w := 0xf09ff0ef#32) (off := 0x1fff08#21) (by decide) shts_w62 rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff08#21) with hu2
  have hu2_reg : ∀ r : Reg, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨u2, Steps.of_eq ((hstHead.trans hstPre).trans hjalL) rfl rfl,
    by change u1.pc + signExtend21 0x1fff08#21 = SG_PC_ht_sub; rw [hu1pc, SG_PC_ht_sub]; decide,
    by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide,
    by rw [hu2_reg .x2 (by decide)]; simp only [hu1, SymState.toState_getReg, stRecPreLS.res, RegFile.get, E.eval, BinOp.eval, hu0sp, h48],
    by rw [hu2_reg .x10 (by decide)]; simp only [hu1, SymState.toState_getReg, stRecPreLS.res, RegFile.get, E.eval, BinOp.eval, hu0_10]; exact bv_ofNat_add_neg1 (by omega),
    ?_, ?_, ?_, ?_, ?_, fun a ha => (hu2_mem a).trans (hmem1 a ha)⟩
  · rw [hu2_reg .x11 (by decide)]
    simp only [hu1, SymState.toState_getReg, stRecPreLS.res, RegFile.get, E.eval, BinOp.eval, hu0_11, show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · rw [hu2_mem]
    simp only [hu1, SymState.toState_getMem, stRecPreLS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, h32, h40, h48]
    rw [if_neg (st_hneSub (by omega) 48 32 (by decide) (by decide) (by decide)),
        if_neg (st_hneSub (by omega) 48 40 (by decide) (by decide) (by decide)), ite_true, hregs0 .x1 (by decide)]
  · rw [hu2_mem]
    simp only [hu1, SymState.toState_getMem, stRecPreLS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, hu0_10, h32, h40, h48]
    rw [if_neg (st_hneSub (by omega) 40 32 (by decide) (by decide) (by decide)), ite_true]
  · rw [hu2_mem]
    simp only [hu1, SymState.toState_getMem, stRecPreLS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu0sp, hu0_11, h32, h40, h48, ite_true]
  · intro r hr; have hr1 : r ≠ .x1 := fun e => hr (by simp [e]); rw [hu2_reg r hr1, hregs1 r (fun m => hr (List.mem_cons_of_mem _ m))]

private theorem st_rec_mid (l h base : Nat) (hl : l < 4) (hh : h < htHeight l) (hbase : base < 2 ^ (htHeight l - (h + 1)))
    (resL : Node) (sp : Word) (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (u3 : MachineState) (hu3pc : u3.pc = 0x2904#64) (hu3sp : u3.getReg .x2 = sp - 48#64)
    (hu3_14 : u3.getReg .x14 = nodeLo0 resL) (hu3_15 : u3.getReg .x15 = nodeLo1 resL)
    (hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL))
    (hu3H : u3.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1)) (hu3B : u3.getMem (sp - 32#64) = BitVec.ofNat 64 base) :
    ∃ u5 : MachineState,
      Steps signImage u3 9 9 u5 ∧
      u5.pc = SG_PC_ht_sub ∧ u5.getReg .x1 = 0x2928#64 ∧ u5.getReg .x2 = sp - 48#64 ∧
      u5.getReg .x10 = BitVec.ofNat 64 h ∧ u5.getReg .x11 = BitVec.ofNat 64 (2 * base + 1) ∧
      u5.getMem (sp - 24#64) = nodeLo0 resL ∧ u5.getMem (sp - 16#64) = nodeLo1 resL ∧
      u5.getMem (sp - 8#64) = BitVec.ofNat 64 (nodeHiBit resL) ∧
      RegsPreserved (.x1 :: sgClob) u3 u5 ∧
      MemEqOutside [(sp.toNat - 24, sp.toNat)] u3 u5 := by
  have hb := sgLayer_bounds l hl
  have hbase1024 : base < 1024 := by
    have : 2 ^ (htHeight l - (h + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsubMid : CodeAt signImage 0x2904#64 stRecMid := shts_code_sub (lo := 63) (len := 8) (by decide)
  have hoblMid : stRecMidS.res.obligs u3 := by
    simp only [Result.obligs, stRecMidS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3sp]
    exact ⟨st_hvalSub0 (by omega) hspHi hspAl 16 (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 8  (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 40 (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 32 (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 24 (by decide) (by decide)⟩
  have hstMid : Steps signImage u3 8 8 (stRecMidS.res.st.toState u3 (stRecMidS.res.pc.eval u3)) :=
    Steps.of_eq (symRun_sound stRecMidS hsubMid u3 hu3pc hoblMid) rfl rfl
  set u4 := stRecMidS.res.st.toState u3 (stRecMidS.res.pc.eval u3) with hu4
  have hu4pc : u4.pc = 0x2924#64 := by simp only [hu4, SymState.toState_pc, stRecMidS.res, E.eval]
  have hregs4 : RegsPreserved sgClob u3 u4 := SymState.regsPreserved stRecMidP u3 _
  have hmem4 : MemEqOutside [(sp.toNat - 24, sp.toNat)] u3 u4 := SymState.memEqOutside u3 _ (by
    intro kv hkv addr had; have hdisj := had (sp.toNat - 24, sp.toNat) List.mem_cons_self
    simp only [stRecMidS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hu3sp,
        st_sp_sub48_add_off sp 24 24 (by decide) (by decide),
        st_sp_sub48_add_off sp 32 16 (by decide) (by decide),
        st_sp_sub48_add_off sp 40 8  (by decide) (by decide)]
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h; omega))
  have hjalR := shts_jal_ra_at (lo := 71) (w := 0xee5ff0ef#32) (off := 0x1ffee4#21) (by decide) shts_w71 rfl u4 hu4pc
  set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffee4#21) with hu5
  have hu5_reg : ∀ r : Reg, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := fun a => by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨u5, Steps.of_eq (hstMid.trans hjalR) rfl rfl,
    by change u4.pc + signExtend21 0x1ffee4#21 = SG_PC_ht_sub; rw [hu4pc, SG_PC_ht_sub]; decide,
    by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide,
    by rw [hu5_reg .x2 (by decide), hregs4 .x2 (by decide), hu3sp],
    ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => (hu5_mem a).trans (hmem4 a ha)⟩
  · rw [hu5_reg .x10 (by decide)]
    simp only [hu4, SymState.toState_getReg, stRecMidS.res, RegFile.get, E.eval, BinOp.eval, hu3sp,
      st_sp_sub48_add_off sp 8 40 (by decide) (by decide), hu3H]; exact bv_ofNat_add_neg1 (by omega)
  · rw [hu5_reg .x11 (by decide)]
    simp only [hu4, SymState.toState_getReg, stRecMidS.res, RegFile.get, E.eval, BinOp.eval, hu3sp,
      st_sp_sub48_add_off sp 16 32 (by decide) (by decide), hu3B, show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
  · rw [hu5_mem]
    simp only [hu4, SymState.toState_getMem, stRecMidS.res, memEval, Addr.eval, E.eval, hu3sp, hu3_14,
      st_sp_sub48_add_off sp 24 24 (by decide) (by decide), st_sp_sub48_add_off sp 32 16 (by decide) (by decide),
      st_sp_sub48_add_off sp 40 8 (by decide) (by decide)]
    rw [if_neg (st_hneSub (by omega) 24 8 (by decide) (by decide) (by decide)),
        if_neg (st_hneSub (by omega) 24 16 (by decide) (by decide) (by decide)), ite_true]
  · rw [hu5_mem]
    simp only [hu4, SymState.toState_getMem, stRecMidS.res, memEval, Addr.eval, E.eval, hu3sp, hu3_15,
      st_sp_sub48_add_off sp 24 24 (by decide) (by decide), st_sp_sub48_add_off sp 32 16 (by decide) (by decide),
      st_sp_sub48_add_off sp 40 8 (by decide) (by decide)]
    rw [if_neg (st_hneSub (by omega) 16 8 (by decide) (by decide) (by decide)), ite_true]
  · rw [hu5_mem]
    simp only [hu4, SymState.toState_getMem, stRecMidS.res, memEval, Addr.eval, E.eval, hu3sp, hu3_16,
      st_sp_sub48_add_off sp 40 8 (by decide) (by decide), ite_true]
  · intro r hr; have hr1 : r ≠ .x1 := fun e => hr (by simp [e]); rw [hu5_reg r hr1, hregs4 r (fun m => hr (List.mem_cons_of_mem _ m))]

private theorem st_rec_auth (l tree targetLeaf h base : Nat)
    (hl : l < 4) (htgtLt : targetLeaf < htN l) (hh : h < htHeight l) (hbase : base < 2 ^ (htHeight l - (h + 1)))
    (resL resR : Node) (sp : Word) (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (u6 : MachineState) (hu6pc : u6.pc = 0x2928#64) (hu6sp : u6.getReg .x2 = sp - 48#64)
    (hu6tr : SgTreeRegs u6 l tree targetLeaf)
    (hu6_14 : u6.getReg .x14 = nodeLo0 resR) (hu6_15 : u6.getReg .x15 = nodeLo1 resR)
    (hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resR))
    (hu6H : u6.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1)) (hu6B : u6.getMem (sp - 32#64) = BitVec.ofNat 64 base)
    (hu6L0 : u6.getMem (sp - 24#64) = nodeLo0 resL) (hu6L1 : u6.getMem (sp - 16#64) = nodeLo1 resL)
    (hu6L2 : u6.getMem (sp - 8#64) = BitVec.ofNat 64 (nodeHiBit resL)) :
    ∃ u9 : MachineState, ∃ k ≤ 26,
      Steps signImage u6 k k u9 ∧
      u9.pc = 0x298c#64 ∧ u9.getReg .x2 = sp - 48#64 ∧
      SgTreeRegs u9 l tree targetLeaf ∧
      u9.getReg .x14 = nodeLo0 resL ∧ u9.getReg .x15 = nodeLo1 resL ∧ u9.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL) ∧
      u9.getReg .x28 = nodeLo0 resR ∧ u9.getReg .x29 = nodeLo1 resR ∧ u9.getReg .x30 = BitVec.ofNat 64 (nodeHiBit resR) ∧
      (targetLeaf / 2 ^ h = 2 * base → NarrSlotAt u9 (NARR_HT_AUTH_BASE l + h) resR) ∧
      (targetLeaf / 2 ^ h = 2 * base + 1 → NarrSlotAt u9 (NARR_HT_AUTH_BASE l + h) resL) ∧
      RegsPreserved (.x1 :: sgClob) u6 u9 ∧
      (if targetLeaf / 2 ^ (h + 1) = base then
        MemEqOutside [(0x2000 + 32 * (NARR_HT_AUTH_BASE l + h), 0x2000 + 32 * (NARR_HT_AUTH_BASE l + h) + 32)] u6 u9
       else ∀ a, u9.getMem a = u6.getMem a) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hb := sgLayer_bounds l hl
  have hbase1024 : base < 1024 := by
    have : 2 ^ (htHeight l - (h + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hslotLt : NARR_HT_AUTH_BASE l + h < 178 := by omega
  have hsubP : CodeAt signImage 0x2928#64 stAuthPre := shts_code_sub (lo := 72) (len := 12) (by decide)
  have hoblP : stAuthPreS.res.obligs u6 := by
    simp only [Result.obligs, stAuthPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6sp]
    exact ⟨st_hvalSub0 (by omega) hspHi hspAl 16 (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 8  (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 40 (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 32 (by decide) (by decide),
           st_hvalSub0 (by omega) hspHi hspAl 24 (by decide) (by decide)⟩
  have hstP : Steps signImage u6 12 12 (stAuthPreS.res.st.toState u6 (stAuthPreS.res.pc.eval u6)) :=
    Steps.of_eq (symRun_sound stAuthPreS hsubP u6 hu6pc hoblP) rfl rfl
  set v0 := stAuthPreS.res.st.toState u6 (stAuthPreS.res.pc.eval u6) with hv0
  have hregs0 : RegsPreserved sgClob u6 v0 := SymState.regsPreserved stAuthPreP u6 _
  have hmem0 : ∀ a, v0.getMem a = u6.getMem a := SymState.memEq_of_nil stAuthPreNil u6 _
  have hdiv : BitVec.ofNat 64 targetLeaf >>> ((BitVec.ofNat 64 h).toNat % 64) = BitVec.ofNat 64 (targetLeaf / 2 ^ h) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show h % 2 ^ 64 % 64 = h by omega, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : targetLeaf < 2 ^ 64)]
    have hle : targetLeaf / 2 ^ h ≤ targetLeaf := Nat.div_le_self _ _
    rw [Nat.mod_eq_of_lt (by omega : targetLeaf / 2 ^ h < 2 ^ 64)]
  have h2b : BitVec.ofNat 64 base <<< ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (2 * base) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hv0_7 : v0.getReg .x7 = BitVec.ofNat 64 h := by
    simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
      st_sp_sub48_add_off sp 8 40 (by decide) (by decide), hu6H]; exact bv_ofNat_add_neg1 (by omega)
  have hv0_12 : v0.getReg .x12 = BitVec.ofNat 64 (2 * base) := by
    simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
      st_sp_sub48_add_off sp 16 32 (by decide) (by decide), hu6B]; exact h2b
  have hv0_31 : v0.getReg .x31 = BitVec.ofNat 64 (targetLeaf / 2 ^ h) := by
    simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, BinOp.eval, hu6sp,
      st_sp_sub48_add_off sp 8 40 (by decide) (by decide), hu6H, hu6tr.2.2.2.2.2.2.2.2.1,
      bv_ofNat_add_neg1 (by omega : h < 2 ^ 64)]; exact hdiv
  have hv0_14 : v0.getReg .x14 = nodeLo0 resL := by
    simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, BinOp.eval, hu6sp, st_sp_sub48_add_off sp 24 24 (by decide) (by decide), hu6L0]
  have hv0_15 : v0.getReg .x15 = nodeLo1 resL := by
    simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, BinOp.eval, hu6sp, st_sp_sub48_add_off sp 32 16 (by decide) (by decide), hu6L1]
  have hv0_16 : v0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL) := by
    simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, BinOp.eval, hu6sp, st_sp_sub48_add_off sp 40 8 (by decide) (by decide), hu6L2]
  have hv0_28 : v0.getReg .x28 = nodeLo0 resR := by simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, hu6_14]
  have hv0_29 : v0.getReg .x29 = nodeLo1 resR := by simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, hu6_15]
  have hv0_30 : v0.getReg .x30 = BitVec.ofNat 64 (nodeHiBit resR) := by simp only [hv0, SymState.toState_getReg, stAuthPreS.res, RegFile.get, E.eval, hu6_16]
  have hv0tr : SgTreeRegs v0 l tree targetLeaf :=
    sgTreeRegs_of_pres hu6tr hregs0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases hL : targetLeaf / 2 ^ h = 2 * base
  · -- Target in LEFT -> write `resR` to `NARR[authBase + h]`
    have hin : targetLeaf / 2 ^ (h + 1) = base := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hL]; omega
    have hv0pc : v0.pc = 0x2958#64 := by
      simp only [hv0, SymState.toState_pc, stAuthPreS.res, E.eval, CmpOp.eval, BinOp.eval, hu6sp,
        st_sp_sub48_add_off sp 8 40 (by decide) (by decide), st_sp_sub48_add_off sp 16 32 (by decide) (by decide),
        hu6H, hu6B, hu6tr.2.2.2.2.2.2.2.2.1, bv_ofNat_add_neg1 (by omega : h < 2 ^ 64), hdiv, h2b, hL,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hna : ((BitVec.ofNat 64 (NARR_HT_AUTH_BASE l) + BitVec.ofNat 64 h) <<< 5) + 0x2000#64 =
        narrAddr (NARR_HT_AUTH_BASE l + h) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (0x2000#64 : Word).toNat = 0x2000 from rfl, narrAddr, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hna8 : ((BitVec.ofNat 64 (NARR_HT_AUTH_BASE l) + BitVec.ofNat 64 h) <<< 5) + 0x2008#64 =
        narrAddr (NARR_HT_AUTH_BASE l + h) + 8#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (0x2008#64 : Word).toNat = 0x2008 from rfl, show (8#64 : Word).toNat = 8 from rfl, narrAddr, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hna16 : ((BitVec.ofNat 64 (NARR_HT_AUTH_BASE l) + BitVec.ofNat 64 h) <<< 5) + 0x2010#64 =
        narrAddr (NARR_HT_AUTH_BASE l + h) + 16#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (0x2010#64 : Word).toNat = 0x2010 from rfl, show (16#64 : Word).toNat = 16 from rfl, narrAddr, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hna24 : ((BitVec.ofNat 64 (NARR_HT_AUTH_BASE l) + BitVec.ofNat 64 h) <<< 5) + 0x2018#64 =
        narrAddr (NARR_HT_AUTH_BASE l + h) + 24#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (0x2018#64 : Word).toNat = 0x2018 from rfl, show (24#64 : Word).toNat = 24 from rfl, narrAddr, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hsubR : CodeAt signImage 0x2958#64 stAuthR := shts_code_sub (lo := 84) (len := 9) (by decide)
    have hoblR : stAuthRS.res.obligs v0 := by
      simp only [Result.obligs, stAuthRS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hv0tr.2.2.2.2.2.2.2.1, hv0_7, show (5#64 : Word).toNat % 64 = 5 from rfl, hna, hna8, hna16, hna24]
      exact ⟨accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [MEMORY_BYTES]; omega)
              (by rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega),
             accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [MEMORY_BYTES]; omega)
              (by rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega),
             accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [MEMORY_BYTES]; omega)
              (by rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega),
             accessValid_of_nat _ 8 (by rw [narrAddr, BitVec.toNat_ofNat]; simp [MEMORY_BYTES]; omega)
              (by rw [narrAddr, BitVec.toNat_ofNat]; omega)⟩
    have hstR : Steps signImage v0 9 9 (stAuthRS.res.st.toState v0 (stAuthRS.res.pc.eval v0)) :=
      Steps.of_eq (symRun_sound stAuthRS hsubR v0 hv0pc hoblR) rfl rfl
    set u9 := stAuthRS.res.st.toState v0 (stAuthRS.res.pc.eval v0) with hu9
    have hregsR : RegsPreserved sgClob u6 u9 := hregs0.trans (SymState.regsPreserved stAuthRP v0 _) (fun _ h => h) (fun _ h => h)
    have hmemR : MemEqOutside [(0x2000 + 32 * (NARR_HT_AUTH_BASE l + h), 0x2000 + 32 * (NARR_HT_AUTH_BASE l + h) + 32)] u6 u9 := fun a ha => by
      have hm : MemEqOutside [(0x2000 + 32 * (NARR_HT_AUTH_BASE l + h), 0x2000 + 32 * (NARR_HT_AUTH_BASE l + h) + 32)] v0 u9 :=
        SymState.memEqOutside v0 (stAuthRS.res.pc.eval v0) (by
          intro kv hkv addr had; have hdisj := had _ List.mem_cons_self
          simp only [stAuthRS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl <;>
            (simp only [Addr.eval, E.eval, BinOp.eval, hv0tr.2.2.2.2.2.2.2.1, hv0_7,
               show (5#64 : Word).toNat % 64 = 5 from rfl, hna, hna8, hna16, hna24]
             exact hne _ _ (by simp only [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat]; omega)))
      exact (hm a ha).trans (hmem0 a)
    have hneN : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
        narrAddr (NARR_HT_AUTH_BASE l + h) + BitVec.ofNat 64 a ≠ narrAddr (NARR_HT_AUTH_BASE l + h) + BitVec.ofNat 64 b := fun a b ha hb hab =>
      hne _ _ (by rw [BitVec.toNat_add, BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    refine ⟨u9, 21, by decide, Steps.of_eq (hstP.trans hstR) rfl rfl,
      by simp only [hu9, SymState.toState_pc, stAuthRS.res, E.eval],
      (hregsR .x2 (by decide)).trans hu6sp,
      sgTreeRegs_of_pres hu6tr hregsR (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by simp only [hu9, SymState.toState_getReg, stAuthRS.res, RegFile.get, E.eval, hv0_14],
      by simp only [hu9, SymState.toState_getReg, stAuthRS.res, RegFile.get, E.eval, hv0_15],
      by simp only [hu9, SymState.toState_getReg, stAuthRS.res, RegFile.get, E.eval, hv0_16],
      by simp only [hu9, SymState.toState_getReg, stAuthRS.res, RegFile.get, E.eval, hv0_28],
      by simp only [hu9, SymState.toState_getReg, stAuthRS.res, RegFile.get, E.eval, hv0_29],
      by simp only [hu9, SymState.toState_getReg, stAuthRS.res, RegFile.get, E.eval, hv0_30],
      fun _ => ⟨?_, ?_, ?_, ?_⟩, fun hR => by omega, hregsR.mono (fun _ h => List.mem_cons_of_mem _ h), by simp [hin]; exact hmemR⟩
    · simp only [hu9, SymState.toState_getMem, stAuthRS.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hv0tr.2.2.2.2.2.2.2.1, hv0_7, hv0_28, show (5#64 : Word).toNat % 64 = 5 from rfl, hna, hna8, hna16, hna24]
      rw [if_neg (by simpa [BitVec.add_zero] using hneN 0 24 (by decide) (by decide) (by decide)),
          if_neg (by simpa [BitVec.add_zero] using hneN 0 16 (by decide) (by decide) (by decide)),
          if_neg (by simpa [BitVec.add_zero] using hneN 0 8  (by decide) (by decide) (by decide)), ite_true]
    · simp only [hu9, SymState.toState_getMem, stAuthRS.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hv0tr.2.2.2.2.2.2.2.1, hv0_7, hv0_29, show (5#64 : Word).toNat % 64 = 5 from rfl, hna, hna8, hna16, hna24]
      rw [if_neg (hneN 8 24 (by decide) (by decide) (by decide)),
          if_neg (hneN 8 16 (by decide) (by decide) (by decide)), ite_true]
    · simp only [hu9, SymState.toState_getMem, stAuthRS.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hv0tr.2.2.2.2.2.2.2.1, hv0_7, hv0_30, show (5#64 : Word).toNat % 64 = 5 from rfl, hna, hna8, hna16, hna24]
      rw [if_neg (hneN 16 24 (by decide) (by decide) (by decide)), ite_true]
    · simp only [hu9, SymState.toState_getMem, stAuthRS.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hv0tr.2.2.2.2.2.2.2.1, hv0_7, show (5#64 : Word).toNat % 64 = 5 from rfl, hna, hna8, hna16, hna24, ite_true]
  · -- Branch to `0x297c` (`stAuthLChk`)
    have hv0pc : v0.pc = 0x297c#64 := by
      simp only [hv0, SymState.toState_pc, stAuthPreS.res, E.eval, CmpOp.eval, BinOp.eval, hu6sp,
        st_sp_sub48_add_off sp 8 40 (by decide) (by decide), st_sp_sub48_add_off sp 16 32 (by decide) (by decide),
        hu6H, hu6B, hu6tr.2.2.2.2.2.2.2.2.1, bv_ofNat_add_neg1 (by omega : h < 2 ^ 64), hdiv, h2b]
      have hneB : (BitVec.ofNat 64 (targetLeaf / 2 ^ h) != BitVec.ofNat 64 (2 * base)) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq; apply hL
        have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this
        have hle : targetLeaf / 2 ^ h ≤ targetLeaf := Nat.div_le_self _ _
        rw [Nat.mod_eq_of_lt (by omega : targetLeaf / 2 ^ h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * base < 2 ^ 64)] at this
        exact this
      simp [hneB]
    have hsubLC : CodeAt signImage 0x297c#64 stAuthLChk := shts_code_sub (lo := 93) (len := 2) (by decide)
    have hstLC : Steps signImage v0 2 2 (stAuthLChkS.res.st.toState v0 (stAuthLChkS.res.pc.eval v0)) :=
      Steps.of_eq (symRun_sound stAuthLChkS hsubLC v0 hv0pc trivial) rfl rfl
    set v1 := stAuthLChkS.res.st.toState v0 (stAuthLChkS.res.pc.eval v0) with hv1
    have hregs01 : RegsPreserved sgClob u6 v1 := hregs0.trans (SymState.regsPreserved stAuthLChkP v0 _) (fun _ h => h) (fun _ h => h)
    have hmem01 : ∀ a, v1.getMem a = u6.getMem a := fun a => (SymState.memEq_of_nil stAuthLChkNil v0 _ a).trans (hmem0 a)
    by_cases hR : targetLeaf / 2 ^ h = 2 * base + 1
    · -- Target in RIGHT -> call `write_narr(authBase + h)` to write `resL`
      have hin : targetLeaf / 2 ^ (h + 1) = base := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hR]; omega
      have hv1pc : v1.pc = 0x2984#64 := by
        simp only [hv1, SymState.toState_pc, stAuthLChkS.res, E.eval, CmpOp.eval, BinOp.eval, hv0_12, hv0_31,
          bv_ofNat_add (2 * base) 1, hR, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hsubLP : CodeAt signImage 0x2984#64 stAuthLPre := shts_code_sub (lo := 95) (len := 1) (by decide)
      have hstLP : Steps signImage v1 1 1 (stAuthLPreS.res.st.toState v1 (stAuthLPreS.res.pc.eval v1)) :=
        Steps.of_eq (symRun_sound stAuthLPreS hsubLP v1 hv1pc trivial) rfl rfl
      set v2 := stAuthLPreS.res.st.toState v1 (stAuthLPreS.res.pc.eval v1) with hv2
      have hv2pc : v2.pc = 0x2988#64 := by simp only [hv2, SymState.toState_pc, stAuthLPreS.res, E.eval]
      have hregs02 : RegsPreserved sgClob u6 v2 := hregs01.trans (SymState.regsPreserved stAuthLPreP v1 _) (fun _ h => h) (fun _ h => h)
      have hmem02 : ∀ a, v2.getMem a = u6.getMem a := fun a => (SymState.memEq_of_nil stAuthLPreNil v1 _ a).trans (hmem01 a)
      have hjalWN := shts_jal_ra_at (lo := 96) (w := 0xb5dfe0ef#32) (off := 0x1feb5c#21) (by decide) shts_w96 rfl v2 hv2pc
      set v3 := (v2.setReg .x1 (v2.pc + 4#64)).setPC (v2.pc + signExtend21 0x1feb5c#21) with hv3
      have hv3_reg : ∀ r : Reg, r ≠ .x1 → v3.getReg r = v2.getReg r := fun r hr => by
        rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hv3_mem : ∀ a, v3.getMem a = u6.getMem a := fun a => by rw [hv3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem02 a]
      have hv3pc : v3.pc = SG_PC_write_narr := by change v2.pc + signExtend21 0x1feb5c#21 = SG_PC_write_narr; rw [hv2pc, SG_PC_write_narr]; decide
      have hv3_1 : v3.getReg .x1 = 0x298c#64 := by rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hv2pc]; decide
      have hv3_10 : v3.getReg .x10 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l + h) := by
        rw [hv3_reg .x10 (by decide)]
        simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, BinOp.eval,
          hv1, stAuthLChkS.res, hv0tr.2.2.2.2.2.2.2.1, hv0_7]
        exact bv_ofNat_add _ _
      obtain ⟨u9, hstWN, hu9pc, hu9n0, hu9n8, hu9n16, hu9n24, hregsWN, hmemWN⟩ :=
        writeNarr_spec Base.codeAt_writeNarr_sign v3 hv3pc (NARR_HT_AUTH_BASE l + h) (by omega) hv3_10
      have hwnSub : ∀ r, r ∈ writeNarrClob → r ∈ sgClob := by decide
      have hregsAll : RegsPreserved (.x1 :: sgClob) u6 u9 := fun r hr => by
        have hr1 : r ≠ .x1 := fun e => hr (by simp [e])
        have hrK : r ∉ sgClob := fun m => hr (List.mem_cons_of_mem _ m)
        rw [hregsWN r (fun hm => hrK (hwnSub r hm)), hv3_reg r hr1, hregs02 r hrK]
      have hv3_14 : v3.getReg .x14 = nodeLo0 resL := by
        rw [hv3_reg .x14 (by decide)]; simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, hv1, stAuthLChkS.res, hv0_14]
      have hv3_15 : v3.getReg .x15 = nodeLo1 resL := by
        rw [hv3_reg .x15 (by decide)]; simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, hv1, stAuthLChkS.res, hv0_15]
      have hv3_16 : v3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL) := by
        rw [hv3_reg .x16 (by decide)]; simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, hv1, stAuthLChkS.res, hv0_16]
      refine ⟨u9, 24, by decide, Steps.of_eq ((((hstP.trans hstLC).trans hstLP).trans hjalWN).trans hstWN) rfl rfl,
        by rw [hu9pc, hv3_1]; decide, (hregsAll .x2 (by decide)).trans hu6sp,
        sgTreeRegs_of_pres hu6tr hregsAll (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        (hregsWN .x14 (by decide)).trans hv3_14, (hregsWN .x15 (by decide)).trans hv3_15, (hregsWN .x16 (by decide)).trans hv3_16,
        by rw [hregsWN .x28 (by decide), hv3_reg .x28 (by decide)]; simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, hv1, stAuthLChkS.res, hv0_28],
        by rw [hregsWN .x29 (by decide), hv3_reg .x29 (by decide)]; simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, hv1, stAuthLChkS.res, hv0_29],
        by rw [hregsWN .x30 (by decide), hv3_reg .x30 (by decide)]; simp only [hv2, SymState.toState_getReg, stAuthLPreS.res, RegFile.get, E.eval, hv1, stAuthLChkS.res, hv0_30],
        fun h => by omega, fun _ => ⟨hu9n0.trans hv3_14, hu9n8.trans hv3_15, hu9n16.trans hv3_16, hu9n24⟩,
        hregsAll, by simp [hin]; exact fun a ha => (hmemWN a ha).trans (hv3_mem a)⟩
    · -- Neither child contains `targetLeaf` -> jump directly to `0x298c` with ZERO memory writes!
      have hnotin : targetLeaf / 2 ^ (h + 1) ≠ base := by
        intro heq
        have : targetLeaf / 2 ^ h = 2 * base ∨ targetLeaf / 2 ^ h = 2 * base + 1 := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at heq; omega
        rcases this with h1 | h2 <;> omega
      have hv1pc : v1.pc = 0x298c#64 := by
        simp only [hv1, SymState.toState_pc, stAuthLChkS.res, E.eval, CmpOp.eval, BinOp.eval, hv0_12, hv0_31, bv_ofNat_add (2 * base) 1]
        have hneB : (BitVec.ofNat 64 (targetLeaf / 2 ^ h) != BitVec.ofNat 64 (2 * base + 1)) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq; apply hR
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this
          have hle : targetLeaf / 2 ^ h ≤ targetLeaf := Nat.div_le_self _ _
          rw [Nat.mod_eq_of_lt (by omega : targetLeaf / 2 ^ h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * base + 1 < 2 ^ 64)] at this
          exact this
        simp [hneB]
      refine ⟨v1, 14, by decide, Steps.of_eq (hstP.trans hstLC) rfl rfl,
        hv1pc, (hregs01 .x2 (by decide)).trans hu6sp,
        sgTreeRegs_of_pres hu6tr hregs01 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        by simp only [hv1, SymState.toState_getReg, stAuthLChkS.res, RegFile.get, E.eval, hv0_14],
        by simp only [hv1, SymState.toState_getReg, stAuthLChkS.res, RegFile.get, E.eval, hv0_15],
        by simp only [hv1, SymState.toState_getReg, stAuthLChkS.res, RegFile.get, E.eval, hv0_16],
        by simp only [hv1, SymState.toState_getReg, stAuthLChkS.res, RegFile.get, E.eval, hv0_28],
        by simp only [hv1, SymState.toState_getReg, stAuthLChkS.res, RegFile.get, E.eval, hv0_29],
        by simp only [hv1, SymState.toState_getReg, stAuthLChkS.res, RegFile.get, E.eval, hv0_30],
        fun h => by omega, fun h => by omega, hregs01.mono (fun _ h => List.mem_cons_of_mem _ h),
        by simp [hnotin]; exact hmem01⟩

private theorem st_rec_epilogue (raVal sp : Word)
    (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x2a0c#64) (hsp : s.getReg .x2 = sp - 48#64)
    (hmRa : s.getMem (sp - 48#64) = raVal) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧
      t.getReg .x14 = s.getReg .x14 ∧ t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x16 = s.getReg .x16 ∧
      RegsPreserved [.x1, .x2] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt signImage 0x2a0c#64 stEpi := shts_code_sub (lo := 129) (len := 2) (by decide)
  have hobl : stEpiS.res.obligs s := by
    simp only [Result.obligs, stEpiS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero]
    exact st_hvalSub (by omega) hspHi hspAl 48 (by decide) (by decide) (by decide)
  have hst : Steps signImage s 2 2 (stEpiS.res.st.toState s (stEpiS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound stEpiS hsub s hpc hobl) rfl rfl
  set u := stEpiS.res.st.toState s (stEpiS.res.pc.eval s) with hu
  have hupc : u.pc = 0x2a14#64 := by simp only [hu, SymState.toState_pc, stEpiS.res, E.eval]
  have hret := shts_ret_131 u hupc
  have hregs : RegsPreserved [.x1, .x2] s u := SymState.regsPreserved stEpiP s _
  have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil stEpiNil s _
  have hu1 : u.getReg .x1 = raVal := by simp only [hu, SymState.toState_getReg, stEpiS.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero, hmRa]
  have hu2 : u.getReg .x2 = sp := by simp only [hu, SymState.toState_getReg, stEpiS.res, RegFile.get, E.eval, BinOp.eval, hsp, st_sp_sub_add48]
  exact ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [hu1],
    by rw [MachineState.getReg_setPC, hu1], by rw [MachineState.getReg_setPC, hu2],
    by rw [MachineState.getReg_setPC, hregs .x14 (by decide)],
    by rw [MachineState.getReg_setPC, hregs .x15 (by decide)],
    by rw [MachineState.getReg_setPC, hregs .x16 (by decide)],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregs r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmem a⟩

private theorem st_rec_merge (l tree targetLeaf h base : Nat)
    (hl : l < 4) (htgtLt : targetLeaf < htN l) (hh : h < htHeight l) (hbase : base < 2 ^ (htHeight l - (h + 1)))
    (resL resR : Node) (mids : Option (List Node)) (auth : List Node)
    (raVal sp : Word) (hspLo : 0x10000 + 48 * (h + 2) ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (u9 : MachineState) (hu9pc : u9.pc = 0x298c#64) (hu9sp : u9.getReg .x2 = sp - 48#64)
    (hu9tr : SgTreeRegs u9 l tree targetLeaf)
    (hu9_14 : u9.getReg .x14 = nodeLo0 resL) (hu9_15 : u9.getReg .x15 = nodeLo1 resL) (hu9_16 : u9.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL))
    (hu9_28 : u9.getReg .x28 = nodeLo0 resR) (hu9_29 : u9.getReg .x29 = nodeLo1 resR) (hu9_30 : u9.getReg .x30 = BitVec.ofNat 64 (nodeHiBit resR))
    (hu9Ra : u9.getMem (sp - 48#64) = raVal) (hu9H : u9.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1))
    (hu9B : u9.getMem (sp - 32#64) = BitVec.ofNat 64 base) :
    SimRun signImage u9
      (if h + 1 = htHeight l ∧ l < 3 then pure (⟨0, mids, auth, some (resL, resR)⟩ : SgSubRes)
       else if l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base then pure (⟨0, mids, auth, none⟩ : SgSubRes)
       else do let ans ← HashSpec.query (sgHtNodeQuery l tree h base resL resR); pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes)) 80
      (fun t res c =>
        t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧
        t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
        (¬ (h + 1 = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) → InMerkle res.node) ∧
        res.mids = mids ∧ res.auth = auth ∧
        (if h + 1 = htHeight l ∧ l < 3 then res.child = some (resL, resR) ∧ ChildAt t resL resR else res.child = none) ∧
        c.cycles ≤ 210 ∧
        RegsPreserved (.x1 :: .x2 :: sgClob) u9 t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)] u9 t) := by
  have hb := sgLayer_bounds l hl
  have hbase1024 : base < 1024 := by
    have : 2 ^ (htHeight l - (h + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsubC0 : CodeAt signImage 0x298c#64 stMrgChk0 := shts_code_sub (lo := 97) (len := 3) (by decide)
  have hoblC0 : stMrgChk0S.res.obligs u9 := by
    simp only [Result.obligs, stMrgChk0S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9sp]
    exact ⟨st_hvalSub0 (by omega) hspHi hspAl 16 (by decide) (by decide), st_hvalSub0 (by omega) hspHi hspAl 8 (by decide) (by decide)⟩
  have hstC0 : Steps signImage u9 3 3 (stMrgChk0S.res.st.toState u9 (stMrgChk0S.res.pc.eval u9)) :=
    Steps.of_eq (symRun_sound stMrgChk0S hsubC0 u9 hu9pc hoblC0) rfl rfl
  set v0 := stMrgChk0S.res.st.toState u9 (stMrgChk0S.res.pc.eval u9) with hv0
  have hregs0 : RegsPreserved sgClob u9 v0 := SymState.regsPreserved stMrgChk0P u9 _
  have hmem0 : ∀ a, v0.getMem a = u9.getMem a := SymState.memEq_of_nil stMrgChk0Nil u9 _
  have hv0_5 : v0.getReg .x5 = BitVec.ofNat 64 (h + 1) := by
    simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, BinOp.eval, hu9sp, st_sp_sub48_add_off sp 8 40 (by decide) (by decide), hu9H]
  have hv0_6 : v0.getReg .x6 = BitVec.ofNat 64 base := by
    simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, BinOp.eval, hu9sp, st_sp_sub48_add_off sp 16 32 (by decide) (by decide), hu9B]
  have hv0tr : SgTreeRegs v0 l tree targetLeaf :=
    sgTreeRegs_of_pres hu9tr hregs0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv0_14 : v0.getReg .x14 = nodeLo0 resL := by simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, hu9_14]
  have hv0_15 : v0.getReg .x15 = nodeLo1 resL := by simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, hu9_15]
  have hv0_16 : v0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL) := by simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, hu9_16]
  have hv0_28 : v0.getReg .x28 = nodeLo0 resR := by simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, hu9_28]
  have hv0_29 : v0.getReg .x29 = nodeLo1 resR := by simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, hu9_29]
  have hv0_30 : v0.getReg .x30 = BitVec.ofNat 64 (nodeHiBit resR) := by simp only [hv0, SymState.toState_getReg, stMrgChk0S.res, RegFile.get, E.eval, hu9_30]
  -- Helper: from `0x29b8`, handle `skip_top_sign` vs normal `hash_pair` + `hout_red` + epilogue
  have hFromSkip : ∀ (w0 : MachineState) (k0 : Nat), k0 ≤ 5 → Steps signImage u9 k0 k0 w0 →
      w0.pc = 0x29b8#64 → w0.getReg .x5 = BitVec.ofNat 64 (h + 1) → w0.getReg .x6 = BitVec.ofNat 64 base →
      w0.getReg .x14 = nodeLo0 resL → w0.getReg .x15 = nodeLo1 resL → w0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL) →
      w0.getReg .x28 = nodeLo0 resR → w0.getReg .x29 = nodeLo1 resR → w0.getReg .x30 = BitVec.ofNat 64 (nodeHiBit resR) →
      RegsPreserved sgClob u9 w0 → (∀ a, w0.getMem a = u9.getMem a) →
      ¬ (h + 1 = htHeight l ∧ l < 3) →
      SimRun signImage u9
        (if l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base then pure (⟨0, mids, auth, none⟩ : SgSubRes)
         else do let ans ← HashSpec.query (sgHtNodeQuery l tree h base resL resR); pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes)) 80
        (fun t res c =>
          t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧
          t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
          (¬ (h + 1 = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) → InMerkle res.node) ∧
          res.mids = mids ∧ res.auth = auth ∧ res.child = none ∧
          c.cycles ≤ 210 ∧
          RegsPreserved (.x1 :: .x2 :: sgClob) u9 t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)] u9 t) := by
    intro w0 k0 hk0 hst0 hw0pc hw0_5 hw0_6 hw0_14 hw0_15 hw0_16 hw0_28 hw0_29 hw0_30 hregsW0 hmemW0 _
    have hw0tr : SgTreeRegs w0 l tree targetLeaf :=
      sgTreeRegs_of_pres hu9tr hregsW0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Helper: from `0x29d8`, run `hash_pair` + `hout_red` + epilogue
    have hNormal : ∀ (z0 : MachineState) (kz : Nat), kz ≤ 9 → Steps signImage u9 kz kz z0 →
        z0.pc = 0x29d8#64 → z0.getReg .x5 = BitVec.ofNat 64 (h + 1) → z0.getReg .x6 = BitVec.ofNat 64 base →
        z0.getReg .x14 = nodeLo0 resL → z0.getReg .x15 = nodeLo1 resL → z0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resL) →
        z0.getReg .x28 = nodeLo0 resR → z0.getReg .x29 = nodeLo1 resR → z0.getReg .x30 = BitVec.ofNat 64 (nodeHiBit resR) →
        RegsPreserved sgClob u9 z0 → (∀ a, z0.getMem a = u9.getMem a) →
        SimRun signImage u9
          (do let ans ← HashSpec.query (sgHtNodeQuery l tree h base resL resR); pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes)) 80
          (fun t res c =>
            t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧
            t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
            (¬ (h + 1 = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) → InMerkle res.node) ∧
            res.mids = mids ∧ res.auth = auth ∧ res.child = none ∧
            c.cycles ≤ 210 ∧
            RegsPreserved (.x1 :: .x2 :: sgClob) u9 t ∧
            MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)] u9 t) := by
      intro z0 kz hkz hstZ0 hz0pc hz0_5 hz0_6 hz0_14 hz0_15 hz0_16 hz0_28 hz0_29 hz0_30 hregsZ0 hmemZ0
      have hz0tr : SgTreeRegs z0 l tree targetLeaf :=
        sgTreeRegs_of_pres hu9tr hregsZ0 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hsubHP : CodeAt signImage 0x29d8#64 stHashPre := shts_code_sub (lo := 116) (len := 9) (by decide)
      have hstHP : Steps signImage z0 9 9 (stHashPreS.res.st.toState z0 (stHashPreS.res.pc.eval z0)) :=
        Steps.of_eq (symRun_sound stHashPreS hsubHP z0 hz0pc trivial) rfl rfl
      set z1 := stHashPreS.res.st.toState z0 (stHashPreS.res.pc.eval z0) with hz1
      have hz1pc : z1.pc = 0x29fc#64 := by simp only [hz1, SymState.toState_pc, stHashPreS.res, E.eval]
      have hregsZ1 : RegsPreserved sgClob u9 z1 := hregsZ0.trans (SymState.regsPreserved stHashPreP z0 _) (fun _ h => h) (fun _ h => h)
      have hmemZ1 : ∀ a, z1.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil stHashPreNil z0 _ a).trans (hmemZ0 a)
      have hjalHP := shts_jal_ra_at (lo := 125) (w := 0xa7dfe0ef#32) (off := 0x1fea7c#21) (by decide) shts_w125 rfl z1 hz1pc
      set z2 := (z1.setReg .x1 (z1.pc + 4#64)).setPC (z1.pc + signExtend21 0x1fea7c#21) with hz2
      have hz2_reg : ∀ r : Reg, r ≠ .x1 → z2.getReg r = z1.getReg r := fun r hr => by
        rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hz2_mem : ∀ a, z2.getMem a = u9.getMem a := fun a => by rw [hz2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemZ1 a]
      have hz2pc : z2.pc = SG_PC_hash_pair := by change z1.pc + signExtend21 0x1fea7c#21 = SG_PC_hash_pair; rw [hz1pc, SG_PC_hash_pair]; decide
      have hz2_1 : z2.getReg .x1 = 0x2a00#64 := by rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hz1pc]; decide
      have hz2_10 : z2.getReg .x10 = BitVec.ofNat 64 (9 + l * 2 ^ 8 + h * 2 ^ 12 + base * 2 ^ 16) := by
        rw [hz2_reg .x10 (by decide)]
        simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, BinOp.eval,
          hz0tr.1, hz0_5, hz0_6, bv_ofNat_add_neg1 (by omega : h < 2 ^ 64),
          show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (16#64 : Word).toNat % 64 = 16 from rfl]
        rw [kg_or_shift (by decide) (by decide) (by omega), kg_or_shift (by omega) (by decide) (by omega),
            kg_or_shift (by omega) (by decide) (by omega)]
      have hhp := hashPair_spec codeAt_hashPair_sg z2 hz2pc (9 + l * 2 ^ 8 + h * 2 ^ 12 + base * 2 ^ 16) tree (by omega)
        resL resR hz2_10
        (by rw [hz2_reg .x11 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0tr.2.1])
        (by rw [hz2_reg .x14 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0_14])
        (by rw [hz2_reg .x15 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0_15])
        (by rw [hz2_reg .x16 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0_16])
        (by rw [hz2_reg .x28 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0_28])
        (by rw [hz2_reg .x29 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0_29])
        (by rw [hz2_reg .x30 (by decide)]; simp only [hz1, SymState.toState_getReg, stHashPreS.res, RegFile.get, E.eval, hz0_30])
      have hrun := (SimRun.steps_then ((hstZ0.trans hstHP).trans hjalHP) hhp).bind
        (ideal₂ := fun ans => pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes)) (m₂ := 25)
        (P₂ := fun _ _ c1 t res c2 =>
          t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧
          t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
          (¬ (h + 1 = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) → InMerkle res.node) ∧
          res.mids = mids ∧ res.auth = auth ∧ res.child = none ∧
          c1.cycles + c2.cycles ≤ 210 ∧
          RegsPreserved (.x1 :: .x2 :: sgClob) u9 t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)] u9 t)
        (by
          intro z3 ans c1 ⟨cHP, ⟨hz3pc, hz3h0, hz3h8, hz3h16, _, hregsHP, hmemHP, hcycHP⟩, _, hc1eq⟩ _
          have hz3pc' : z3.pc = 0x2a00#64 := by rw [hz3pc, hz2_1]; decide
          have hsubRed : CodeAt signImage 0x2a00#64 stRedPre := shts_code_sub (lo := 126) (len := 2) (by decide)
          have hstRed : Steps signImage z3 2 2 (stRedPreS.res.st.toState z3 (stRedPreS.res.pc.eval z3)) :=
            Steps.of_eq (symRun_sound stRedPreS hsubRed z3 hz3pc' trivial) rfl rfl
          set z4 := stRedPreS.res.st.toState z3 (stRedPreS.res.pc.eval z3) with hz4
          have hz4pc : z4.pc = 0x2a08#64 := by simp only [hz4, SymState.toState_pc, stRedPreS.res, E.eval]
          have hmem4 : ∀ a, z4.getMem a = z3.getMem a := SymState.memEq_of_nil stRedPreNil z3 _
          have hjalHR := shts_jal_ra_at (lo := 128) (w := 0x979fe0ef#32) (off := 0x1fe978#21) (by decide) shts_w128 rfl z4 hz4pc
          set z5 := (z4.setReg .x1 (z4.pc + 4#64)).setPC (z4.pc + signExtend21 0x1fe978#21) with hz5
          have hz5_reg : ∀ r : Reg, r ≠ .x1 → z5.getReg r = z4.getReg r := fun r hr => by
            rw [hz5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
          have hz5_mem : ∀ a, z5.getMem a = z3.getMem a := fun a => by rw [hz5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4 a]
          have hz5pc : z5.pc = SG_PC_hout_red := by change z4.pc + signExtend21 0x1fe978#21 = SG_PC_hout_red; rw [hz4pc, SG_PC_hout_red]; decide
          have hz5_1 : z5.getReg .x1 = 0x2a0c#64 := by rw [hz5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hz4pc]; decide
          obtain ⟨z6, hstHR, hz6pc, hz6_14, hz6_15, hz6_16, hregsHR, hmemHR⟩ :=
            houtRed_merkle_spec Base.codeAt_houtRed_sign z5 hz5pc ans
              (by rw [hz5_mem]; exact hz3h0) (by rw [hz5_mem]; exact hz3h8) (by rw [hz5_mem]; exact hz3h16)
              (by rw [hz5_reg .x10 (by decide)]; simp only [hz4, SymState.toState_getReg, stRedPreS.res, RegFile.get, E.eval])
              (by rw [hz5_reg .x11 (by decide)]; simp only [hz4, SymState.toState_getReg, stRedPreS.res, RegFile.get, E.eval])
          have hsubHP : ∀ r, r ∈ hashPairClob → r ∈ sgClob := by decide
          have hsubHR : ∀ r, r ∈ houtRedClob → r ∈ sgClob := by decide
          have hregsAll : RegsPreserved (.x1 :: sgClob) u9 z6 := fun r hr => by
            have hr1 : r ≠ .x1 := fun e => hr (by simp [e])
            have hrK : r ∉ sgClob := fun m => hr (List.mem_cons_of_mem _ m)
            rw [hregsHR r (fun hm => hrK (hsubHR r hm)), hz5_reg r hr1, SymState.regsPreserved stRedPreP z3 _ r hrK,
                hregsHP r (fun hm => hrK (hsubHP r hm)), hz2_reg r hr1, hregsZ1 r hrK]
          have hmemAll : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u9 z6 := fun a ha => by
            rw [hmemHR a, hz5_mem a, hmemHP a ha, hz2_mem a]
          have hdisjRa : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
              (sp - 48#64).toNat < r.1 ∨ r.2 ≤ (sp - 48#64).toNat := by
            intro r hr; right; rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
            rcases List.mem_cons.mp hr with rfl | h1
            · omega
            · simp at h1; subst h1; omega
          obtain ⟨t, hstEpi, htpc, ht1, ht2, ht14, ht15, ht16, hregsEpi, hmemEpi⟩ :=
            st_rec_epilogue raVal sp (by omega) hspHi hspAl z6 (by rw [hz6pc, hz5_1]; decide)
              ((hregsAll .x2 (by decide)).trans hu9sp) ((hmemAll _ hdisjRa).trans hu9Ra)
          refine (SimRun.of_steps_val (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes)
            (Steps.of_eq (((hstRed.trans hjalHR).trans hstHR).trans hstEpi) rfl rfl)).conseq (by decide) ?_
          rintro t' res c2 ⟨rfl, rfl, rfl⟩ _
          exact ⟨htpc, ht1, ht2, ht14.trans hz6_14, ht15.trans hz6_15, ht16.trans hz6_16,
            fun _ _ => inMerkle_merkleNodeOf ans, rfl, rfl, rfl,
            by subst hc1eq; simp only [ExecCost.add, hcycHP, ORACLE_QUERY_RISCV_CYCLES]; omega,
            fun r hr => by
              rw [hregsEpi r (by intro hm; simp at hm; rcases hm with rfl | rfl <;> exact hr (by simp)),
                  hregsAll r (by intro hm; rcases List.mem_cons.mp hm with rfl | hm' <;> [exact hr (by simp); exact hr (by simp [hm'])])],
            fun a ha => by
              have ha2 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr
                rcases List.mem_cons.mp hr with rfl | h1
                · exact ha _ (by simp)
                · simp at h1; subst h1; exact ha _ (by simp)
              rw [hmemEpi a, hmemAll a ha2]⟩)
      change SimRun signImage u9
        (do let ans ← HashSpec.query (sgHtNodeQuery l tree h base resL resR); pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes))
        _ _ at hrun
      refine hrun.conseq (by omega) ?_
      rintro t res c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hcyc, h11, h12⟩, _, rfl⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by simpa [ExecCost.add] using hcyc, h11, h12⟩
    -- Check `stSkipChk0` (`l = 3?`)
    have hsubS0 : CodeAt signImage 0x29b8#64 stSkipChk0 := shts_code_sub (lo := 108) (len := 2) (by decide)
    have hstS0 : Steps signImage w0 2 2 (stSkipChk0S.res.st.toState w0 (stSkipChk0S.res.pc.eval w0)) :=
      Steps.of_eq (symRun_sound stSkipChk0S hsubS0 w0 hw0pc trivial) rfl rfl
    set w1 := stSkipChk0S.res.st.toState w0 (stSkipChk0S.res.pc.eval w0) with hw1
    have hregsW1 : RegsPreserved sgClob u9 w1 := hregsW0.trans (SymState.regsPreserved stSkipChk0P w0 _) (fun _ h => h) (fun _ h => h)
    have hmemW1 : ∀ a, w1.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil stSkipChk0Nil w0 _ a).trans (hmemW0 a)
    by_cases hl3 : l = 3
    · have hw1pc : w1.pc = 0x29c0#64 := by
        simp only [hw1, SymState.toState_pc, stSkipChk0S.res, E.eval, CmpOp.eval, hw0tr.1, hl3]; decide
      have hsubS1 : CodeAt signImage 0x29c0#64 stSkipChk1 := shts_code_sub (lo := 110) (len := 2) (by decide)
      have hstS1 : Steps signImage w1 2 2 (stSkipChk1S.res.st.toState w1 (stSkipChk1S.res.pc.eval w1)) :=
        Steps.of_eq (symRun_sound stSkipChk1S hsubS1 w1 hw1pc trivial) rfl rfl
      set w2 := stSkipChk1S.res.st.toState w1 (stSkipChk1S.res.pc.eval w1) with hw2
      have hregsW2 : RegsPreserved sgClob u9 w2 := hregsW1.trans (SymState.regsPreserved stSkipChk1P w1 _) (fun _ h => h) (fun _ h => h)
      have hmemW2 : ∀ a, w2.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil stSkipChk1Nil w1 _ a).trans (hmemW1 a)
      have hdiv1 : BitVec.ofNat 64 targetLeaf >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64) = BitVec.ofNat 64 (targetLeaf / 2 ^ (h + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (h + 1) % 2 ^ 64 % 64 = h + 1 by omega, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : targetLeaf < 2 ^ 64)]
        have hle : targetLeaf / 2 ^ (h + 1) ≤ targetLeaf := Nat.div_le_self _ _
        rw [Nat.mod_eq_of_lt (by omega : targetLeaf / 2 ^ (h + 1) < 2 ^ 64)]
      by_cases hin : targetLeaf / 2 ^ (h + 1) = base
      · simp only [hl3, hin, and_self, ↓reduceIte]
        have hw2pc : w2.pc = 0x29c8#64 := by
          simp only [hw2, SymState.toState_pc, stSkipChk1S.res, E.eval, CmpOp.eval, BinOp.eval,
            (hregsW1 .x24 (by decide)).trans hu9tr.2.2.2.2.2.2.2.2.1,
            show w1.getReg .x5 = BitVec.ofNat 64 (h + 1) from by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_5],
            show w1.getReg .x6 = BitVec.ofNat 64 base from by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_6],
            hdiv1, hin, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hsubSZ : CodeAt signImage 0x29c8#64 stSkipZero := shts_code_sub (lo := 112) (len := 4) (by decide)
        have hstSZ : Steps signImage w2 4 4 (stSkipZeroS.res.st.toState w2 (stSkipZeroS.res.pc.eval w2)) :=
          Steps.of_eq (symRun_sound stSkipZeroS hsubSZ w2 hw2pc trivial) rfl rfl
        set w3 := stSkipZeroS.res.st.toState w2 (stSkipZeroS.res.pc.eval w2) with hw3
        have hregsW3 : RegsPreserved sgClob u9 w3 := hregsW2.trans (SymState.regsPreserved stSkipZeroP w2 _) (fun _ h => h) (fun _ h => h)
        have hmemW3 : ∀ a, w3.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil stSkipZeroNil w2 _ a).trans (hmemW2 a)
        obtain ⟨t, hstEpi, htpc, ht1, ht2, ht14, ht15, ht16, hregsEpi, hmemEpi⟩ :=
          st_rec_epilogue raVal sp (by omega) hspHi hspAl w3
            (by simp only [hw3, SymState.toState_pc, stSkipZeroS.res, E.eval])
            ((hregsW3 .x2 (by decide)).trans hu9sp) ((hmemW3 _).trans hu9Ra)
        refine (SimRun.of_steps_val (⟨0, mids, auth, none⟩ : SgSubRes)
          ((((hst0.trans hstS0).trans hstS1).trans hstSZ).trans hstEpi)).conseq (by omega) ?_
        rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
        exact ⟨htpc, ht1, ht2,
          by rw [ht14]; simp only [hw3, SymState.toState_getReg, stSkipZeroS.res, RegFile.get, E.eval]; rfl,
          by rw [ht15]; simp only [hw3, SymState.toState_getReg, stSkipZeroS.res, RegFile.get, E.eval]; rfl,
          by rw [ht16]; simp only [hw3, SymState.toState_getReg, stSkipZeroS.res, RegFile.get, E.eval, nodeHiBit, nodeHi_zero_st]; rfl,
          fun _ hno => absurd trivial hno, rfl, rfl, rfl, by dsimp; omega,
          fun r hr => by rw [hregsEpi r (by intro hm; simp at hm; rcases hm with rfl | rfl <;> exact hr (by simp)), hregsW3 r (by intro hm; exact hr (by simp [hm]))],
          fun a _ => (hmemEpi a).trans (hmemW3 a)⟩
      · simp only [hl3, hin, and_false, ↓reduceIte]
        have hw2pc : w2.pc = 0x29d8#64 := by
          simp only [hw2, SymState.toState_pc, stSkipChk1S.res, E.eval, CmpOp.eval, BinOp.eval,
            (hregsW1 .x24 (by decide)).trans hu9tr.2.2.2.2.2.2.2.2.1,
            show w1.getReg .x5 = BitVec.ofNat 64 (h + 1) from by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_5],
            show w1.getReg .x6 = BitVec.ofNat 64 base from by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_6],
            hdiv1]
          have hneB : (BitVec.ofNat 64 (targetLeaf / 2 ^ (h + 1)) != BitVec.ofNat 64 base) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; apply hin
            have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this
            have hle : targetLeaf / 2 ^ (h + 1) ≤ targetLeaf := Nat.div_le_self _ _
            rw [Nat.mod_eq_of_lt (by omega : targetLeaf / 2 ^ (h + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)] at this
            exact this
          simp [hneB]
        simpa [hl3, hin] using hNormal w2 (k0 + 4) (by omega) (Steps.of_eq ((hst0.trans hstS0).trans hstS1) (by omega) (by omega)) hw2pc
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_5])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_6])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_14])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_15])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_16])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_28])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_29])
          (by simp only [hw2, SymState.toState_getReg, stSkipChk1S.res, RegFile.get, E.eval, hw1, stSkipChk0S.res, hw0_30])
          hregsW2 hmemW2
    · simp only [hl3, false_and, ↓reduceIte]
      have hw1pc : w1.pc = 0x29d8#64 := by
        simp only [hw1, SymState.toState_pc, stSkipChk0S.res, E.eval, CmpOp.eval, hw0tr.1]
        have hne3 : (BitVec.ofNat 64 l != 3#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq; apply hl3
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        simp [hne3]
      simpa [hl3] using hNormal w1 (k0 + 2) (by omega) (Steps.of_eq (hst0.trans hstS0) (by omega) (by omega)) hw1pc
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_5])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_6])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_14])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_15])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_16])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_28])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_29])
        (by simp only [hw1, SymState.toState_getReg, stSkipChk0S.res, RegFile.get, E.eval, hw0_30])
        hregsW1 hmemW1
  -- Check `stMrgChk0` (`h + 1 = htHeight l?`)
  by_cases htop : h + 1 = htHeight l
  · have hv0pc : v0.pc = 0x2998#64 := by
      simp only [hv0, SymState.toState_pc, stMrgChk0S.res, E.eval, CmpOp.eval, BinOp.eval, hu9sp,
        st_sp_sub48_add_off sp 8 40 (by decide) (by decide), hu9H, hu9tr.2.2.2.2.2.2.2.2.2.2, htop,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsubC1 : CodeAt signImage 0x2998#64 stMrgChk1 := shts_code_sub (lo := 100) (len := 2) (by decide)
    have hstC1 : Steps signImage v0 2 2 (stMrgChk1S.res.st.toState v0 (stMrgChk1S.res.pc.eval v0)) :=
      Steps.of_eq (symRun_sound stMrgChk1S hsubC1 v0 hv0pc trivial) rfl rfl
    set v1 := stMrgChk1S.res.st.toState v0 (stMrgChk1S.res.pc.eval v0) with hv1
    have hregs01 : RegsPreserved sgClob u9 v1 := hregs0.trans (SymState.regsPreserved stMrgChk1P v0 _) (fun _ h => h) (fun _ h => h)
    have hmem01 : ∀ a, v1.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil stMrgChk1Nil v0 _ a).trans (hmem0 a)
    by_cases hlLt3 : l < 3
    · -- Merged HT root (`h + 1 = htHeight l ∧ l < 3`): call `store_child(0)` -> zero -> epilogue
      simp only [htop, hlLt3, and_self, ↓reduceIte]
      have hv1pc : v1.pc = 0x29a0#64 := by
        simp only [hv1, SymState.toState_pc, stMrgChk1S.res, E.eval, CmpOp.eval, hv0tr.1]
        have hne3 : (BitVec.ofNat 64 l == 3#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        simp [hne3]
      have hsubS0 : CodeAt signImage 0x29a0#64 stMrgSet0 := shts_code_sub (lo := 102) (len := 1) (by decide)
      have hstS0 : Steps signImage v1 1 1 (stMrgSet0S.res.st.toState v1 (stMrgSet0S.res.pc.eval v1)) :=
        Steps.of_eq (symRun_sound stMrgSet0S hsubS0 v1 hv1pc trivial) rfl rfl
      set v2 := stMrgSet0S.res.st.toState v1 (stMrgSet0S.res.pc.eval v1) with hv2
      have hv2pc : v2.pc = 0x29a4#64 := by simp only [hv2, SymState.toState_pc, stMrgSet0S.res, E.eval]
      have hregs02 : RegsPreserved sgClob u9 v2 := hregs01.trans (SymState.regsPreserved stMrgSet0P v1 _) (fun _ h => h) (fun _ h => h)
      have hmem02 : ∀ a, v2.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil stMrgSet0Nil v1 _ a).trans (hmem01 a)
      have hjalSC := shts_jal_ra_at (lo := 103) (w := 0xb61fe0ef#32) (off := 0x1feb60#21) (by decide) shts_w103 rfl v2 hv2pc
      set v3 := (v2.setReg .x1 (v2.pc + 4#64)).setPC (v2.pc + signExtend21 0x1feb60#21) with hv3
      have hv3_reg : ∀ r : Reg, r ≠ .x1 → v3.getReg r = v2.getReg r := fun r hr => by
        rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hv3_mem : ∀ a, v3.getMem a = u9.getMem a := fun a => by rw [hv3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem02 a]
      have hv3pc : v3.pc = SG_PC_store_child := by change v2.pc + signExtend21 0x1feb60#21 = SG_PC_store_child; rw [hv2pc, SG_PC_store_child]; decide
      have hv3_1 : v3.getReg .x1 = 0x29a8#64 := by rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hv2pc]; decide
      obtain ⟨v4, hstSC, hv4pc, hv4Ch, hregsSC, hmemSC⟩ :=
        storeChild_spec codeAt_storeChild_sg v3 hv3pc resL resR false
          (by rw [hv3_reg .x10 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval]; rfl)
          (by rw [hv3_reg .x14 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval, hv1, stMrgChk1S.res, hv0_14])
          (by rw [hv3_reg .x15 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval, hv1, stMrgChk1S.res, hv0_15])
          (by rw [hv3_reg .x16 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval, hv1, stMrgChk1S.res, hv0_16])
          (by rw [hv3_reg .x28 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval, hv1, stMrgChk1S.res, hv0_28])
          (by rw [hv3_reg .x29 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval, hv1, stMrgChk1S.res, hv0_29])
          (by rw [hv3_reg .x30 (by decide)]; simp only [hv2, SymState.toState_getReg, stMrgSet0S.res, RegFile.get, E.eval, hv1, stMrgChk1S.res, hv0_30])
      have hsubMZ : CodeAt signImage 0x29a8#64 stMrgZero := shts_code_sub (lo := 104) (len := 4) (by decide)
      have hstMZ : Steps signImage v4 4 4 (stMrgZeroS.res.st.toState v4 (stMrgZeroS.res.pc.eval v4)) :=
        Steps.of_eq (symRun_sound stMrgZeroS hsubMZ v4 (by rw [hv4pc, hv3_1]; decide) trivial) rfl rfl
      set v5 := stMrgZeroS.res.st.toState v4 (stMrgZeroS.res.pc.eval v4) with hv5
      have hsubSC : ∀ r, r ∈ storeChildClob → r ∈ sgClob := by decide
      have hregs05 : RegsPreserved (.x1 :: sgClob) u9 v5 := fun r hr => by
        have hr1 : r ≠ .x1 := fun e => hr (by simp [e])
        have hrK : r ∉ sgClob := fun m => hr (List.mem_cons_of_mem _ m)
        rw [SymState.regsPreserved stMrgZeroP v4 _ r hrK, hregsSC r (fun hm => hrK (hsubSC r hm)), hv3_reg r hr1, hregs02 r hrK]
      have hmem45 : ∀ a, v5.getMem a = v4.getMem a := SymState.memEq_of_nil stMrgZeroNil v4 _
      have hmem05 : MemEqOutside [(0x1380, 0x13C0)] u9 v5 := fun a ha => by rw [hmem45 a, hmemSC a ha, hv3_mem a]
      have hdisjRa : ∀ r ∈ [(0x1380, 0x13C0)], (sp - 48#64).toNat < r.1 ∨ r.2 ≤ (sp - 48#64).toNat := by
        intro r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; omega
      obtain ⟨t, hstEpi, htpc, ht1, ht2, ht14, ht15, ht16, hregsEpi, hmemEpi⟩ :=
        st_rec_epilogue raVal sp (by omega) hspHi hspAl v5
          (by simp only [hv5, SymState.toState_pc, stMrgZeroS.res, E.eval])
          ((hregs05 .x2 (by decide)).trans hu9sp) ((hmem05 _ hdisjRa).trans hu9Ra)
      have htCh : ChildAt t resL resR := by
        simp only [Bool.false_eq_true, ↓reduceIte] at hv4Ch
        exact ⟨⟨by rw [hmemEpi, hmem45]; exact hv4Ch.1.1, by rw [hmemEpi, hmem45]; exact hv4Ch.1.2.1, by rw [hmemEpi, hmem45]; exact hv4Ch.1.2.2⟩,
               ⟨by rw [hmemEpi, hmem45]; exact hv4Ch.2.1, by rw [hmemEpi, hmem45]; exact hv4Ch.2.2.1, by rw [hmemEpi, hmem45]; exact hv4Ch.2.2.2⟩⟩
      refine (SimRun.of_steps_val (⟨0, mids, auth, some (resL, resR)⟩ : SgSubRes)
        (Steps.of_eq ((((((hstC0.trans hstC1).trans hstS0).trans hjalSC).trans hstSC).trans hstMZ).trans hstEpi) rfl rfl)).conseq (by decide) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨htpc, ht1, ht2,
        by rw [ht14]; simp only [hv5, SymState.toState_getReg, stMrgZeroS.res, RegFile.get, E.eval]; rfl,
        by rw [ht15]; simp only [hv5, SymState.toState_getReg, stMrgZeroS.res, RegFile.get, E.eval]; rfl,
        by rw [ht16]; simp only [hv5, SymState.toState_getReg, stMrgZeroS.res, RegFile.get, E.eval, nodeHiBit, nodeHi_zero_st]; rfl,
        fun hno _ => absurd trivial hno, rfl, rfl, ⟨rfl, htCh⟩, by decide,
        fun r hr => by
          rw [hregsEpi r (by intro hm; simp at hm; rcases hm with rfl | rfl <;> exact hr (by simp)),
              hregs05 r (by intro hm; rcases List.mem_cons.mp hm with rfl | hm' <;> [exact hr (by simp); exact hr (by simp [hm'])])],
        fun a ha => by rw [hmemEpi a, hmem05 a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))]⟩
    · -- `l = 3` at top height -> branches to `0x29b8` (`hFromSkip`)
      simp only [htop, hlLt3, and_false, ↓reduceIte]
      have hl3 : l = 3 := by omega
      have hv1pc : v1.pc = 0x29b8#64 := by simp only [hv1, SymState.toState_pc, stMrgChk1S.res, E.eval, CmpOp.eval, hv0tr.1, hl3]; decide
      simpa [htop, hlLt3] using hFromSkip v1 5 (by decide) (Steps.of_eq (hstC0.trans hstC1) rfl rfl) hv1pc
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_5])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_6])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_14])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_15])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_16])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_28])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_29])
        (by simp only [hv1, SymState.toState_getReg, stMrgChk1S.res, RegFile.get, E.eval, hv0_30])
        hregs01 hmem01 (by omega)
  · -- `h + 1 ≠ htHeight l` -> branches directly from `stMrgChk0` to `0x29b8`
    simp only [htop, false_and, ↓reduceIte]
    have hv0pc : v0.pc = 0x29b8#64 := by
      simp only [hv0, SymState.toState_pc, stMrgChk0S.res, E.eval, CmpOp.eval, BinOp.eval, hu9sp,
        st_sp_sub48_add_off sp 8 40 (by decide) (by decide), hu9H, hu9tr.2.2.2.2.2.2.2.2.2.2]
      have hneH : (BitVec.ofNat 64 (h + 1) != BitVec.ofNat 64 (htHeight l)) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq; apply htop
        have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [hneH]
    simpa [htop] using hFromSkip v0 3 (by decide) hstC0 hv0pc hv0_5 hv0_6 hv0_14 hv0_15 hv0_16 hv0_28 hv0_29 hv0_30 hregs0 hmem0 (by omega)

/-! ## 5. Main Recursive Theorem `sgHtSub_spec` -/

theorem sgHtSub_spec (skSeed : BitVec 128) (l tree targetLeaf s1Idx : Nat)
    (hl : l < 4) (htgtLt : targetLeaf < htN l) (hs1Lt : s1Idx < htL l) (digits : Nat → Nat)
    (h : Nat) (hh : h ≤ htHeight l) :
    ∀ (base : Nat) (hbase : base < 2 ^ (htHeight l - h))
      (sp : Word) (hspLo : 0x10000 + 48 * (h + 1) ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
      (s : MachineState),
      s.pc = SG_PC_ht_sub →
      s.getReg .x2 = sp →
      SgTreeRegs s l tree targetLeaf →
      SkSeedAt s skSeed →
      s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 s1Idx →
      SgDigitsAt s l digits →
      s.getReg .x10 = BitVec.ofNat 64 h →
      s.getReg .x11 = BitVec.ofNat 64 base →
      SimRun signImage s (sgSubtree skSeed l tree targetLeaf digits h base) (sgSubFuel h)
        (fun t res c =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.node ∧
          t.getReg .x15 = nodeLo1 res.node ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
          (¬ (h = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ h = base) → InMerkle res.node) ∧
          (targetLeaf / 2 ^ h = base → ∃ mids, res.mids = some mids ∧ mids.length = htL l ∧ SgMidsNarrAt t l s1Idx mids ∧ SgMidsDom l digits mids) ∧
          (targetLeaf / 2 ^ h = base → res.auth.length = h ∧ SgAuthNarrAt t l res.auth ∧ SgAuthDom res.auth) ∧
          (if h = htHeight l ∧ l < 3 then ∃ cL cR, res.child = some (cL, cR) ∧ ChildAt t cL cR ∧ InMerkle cL ∧ InMerkle cR else res.child = none) ∧
          c.cycles ≤ sgSubCycles l h ∧
          RegsPreserved sgClob s t ∧
          MemEqOutside (sgSubMemRanges l sp h (decide (targetLeaf / 2 ^ h = base))) s t) := by
  have hb := sgLayer_bounds l hl
  have hhtPos : 0 < htHeight l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  induction h with
  | zero =>
    intro base hbase sp hspLo hspHi hspAl s hpc hsp htr hsk hs1 hdig ha0 ha1
    refine (st_leaf skSeed l tree targetLeaf s1Idx base hl htgtLt hs1Lt (by simpa using hbase) digits
      sp (by simpa using hspLo) hspHi hspAl s hpc hsp htr hsk hs1 hdig ha0 ha1).conseq (le_refl _) ?_
    rintro t res c ⟨htpc, ht14, ht15, ht16, htmerk, hmids, hauth, hch, htcyc, htregs, htmem⟩ _
    refine ⟨htpc, ht14, ht15, ht16, fun _ hnot => htmerk (by intro ⟨hl3, heq⟩; apply hnot; exact ⟨hl3, by simpa using heq.symm⟩),
      fun heq => hmids (by simpa using heq.symm),
      fun heq => hauth (by simpa using heq.symm), by simp [show (0 : Nat) ≠ htHeight l by omega]; exact hch, htcyc, htregs, htmem⟩
  | succ h ih =>
    intro base hbase sp hspLo hspHi hspAl s hpc hsp htr hsk hs1 hdig ha0 ha1
    have hpow : 2 ^ (htHeight l - h) = 2 * 2 ^ (htHeight l - (h + 1)) := by
      rw [show htHeight l - h = (htHeight l - (h + 1)) + 1 by omega, Nat.pow_succ]; ring
    have hbaseL : 2 * base < 2 ^ (htHeight l - h) := by omega
    have hbaseR : 2 * base + 1 < 2 ^ (htHeight l - h) := by omega
    have hsp'Nat : (sp - 48#64).toNat = sp.toNat - 48 := by rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; omega
    have hsp'Lo : 0x10000 + 48 * (h + 1) ≤ (sp - 48#64).toNat := by omega
    have hsp'Hi : (sp - 48#64).toNat ≤ RODATA_LO := by omega
    have hsp'Al : (sp - 48#64).toNat % 8 = 0 := by omega
    obtain ⟨u2, hstLpre, hu2pc, hu2_1, hu2sp, hu2_10, hu2_11, hu2Ra, hu2H, hu2B, hregs02, hmem02⟩ :=
      st_rec_pro l h base hl (by omega) hbase sp (by omega) hspHi hspAl s hpc hsp ha0 ha1
    have hu2tr : SgTreeRegs u2 l tree targetLeaf :=
      sgTreeRegs_of_pres htr hregs02 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu2sk : SkSeedAt u2 skSeed := skSeedAt_of_frame hsk hmem02
      (by intro r hr; simp at hr; subst hr; simp; omega) (by intro r hr; simp at hr; subst hr; simp; omega)
    have hu2s1 : u2.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 s1Idx :=
      (hmem02 _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_CTRS]; omega)).trans hs1
    have hu2dig : SgDigitsAt u2 l digits := sgDigitsAt_of_frame hdig hl hmem02
      (by intro a ha1 ha2 r hr; simp at hr; subst hr; omega)
    have hLeft := ih (by omega) (2 * base) hbaseL (sp - 48#64) hsp'Lo hsp'Hi hsp'Al u2
      hu2pc hu2sp hu2tr hu2sk hu2s1 hu2dig hu2_10 hu2_11
    have hrb := sgLayerRanges_bounds l hl sp (by omega)
    -- Disjointness of caller frame slots `sp - k` (8 ≤ k ≤ 48) from child `sgSubMemRanges l (sp - 48) h _`
    have hFrameDisj : ∀ (b : Bool) (k : Nat), 8 ≤ k → k ≤ 48 →
        ∀ r ∈ sgSubMemRanges l (sp - 48#64) h b,
          (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
      intro b k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      cases b <;> simp only [sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at hr
      · rcases List.mem_cons.mp hr with rfl | h1; · omega
        rcases List.mem_cons.mp h1 with rfl | h2; · omega
        rcases List.mem_cons.mp h2 with rfl | h3; · omega
        rcases List.mem_cons.mp h3 with rfl | h4; · omega
        rcases List.mem_cons.mp h4 with rfl | h5; · omega
        simp at h5; subst h5; omega
      · rcases List.mem_cons.mp hr with rfl | h1; · omega
        rcases List.mem_cons.mp h1 with rfl | h2; · omega
        rcases List.mem_cons.mp h2 with rfl | h3; · omega
        rcases List.mem_cons.mp h3 with rfl | h4; · omega
        rcases List.mem_cons.mp h4 with rfl | h5; · omega
        rcases List.mem_cons.mp h5 with rfl | h6; · omega
        rcases List.mem_cons.mp h6 with rfl | h7; · omega
        rcases List.mem_cons.mp h7 with rfl | h8; · omega
        simp at h8; subst h8; omega
    have hSkDisj : ∀ (b : Bool) (a : Nat), a = 0x10 ∨ a = 0x18 ∨ a = 0x1360 ∨ (0x1300 ≤ a ∧ a < 0x1320) →
        ∀ r ∈ sgSubMemRanges l (sp - 48#64) h b, a < r.1 ∨ r.2 ≤ a := by
      intro b a ha r hr
      cases b <;> simp only [sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at hr
      · rcases List.mem_cons.mp hr with rfl | h1; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h1 with rfl | h2; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h2 with rfl | h3; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h3 with rfl | h4; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h4 with rfl | h5; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        simp at h5; subst h5; rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
      · rcases List.mem_cons.mp hr with rfl | h1; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h1 with rfl | h2; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h2 with rfl | h3; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h3 with rfl | h4; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h4 with rfl | h5; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h5 with rfl | h6; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h6 with rfl | h7; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        rcases List.mem_cons.mp h7 with rfl | h8; · rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
        simp at h8; subst h8; rcases ha with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
    -- Bind LEFT -> MID -> RIGHT -> AUTH -> MERGE
    have hAll := (SimRun.steps_then hstLpre hLeft).bind
      (ideal₂ := fun rL => do
        let rR ← sgSubtree skSeed l tree targetLeaf digits h (2 * base + 1)
        let mids := if targetLeaf / 2 ^ h = 2 * base then rL.mids else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.mids else none
        let auth := if targetLeaf / 2 ^ h = 2 * base then rL.auth ++ [rR.node] else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.auth ++ [rL.node] else []
        if h + 1 = htHeight l ∧ l < 3 then pure (⟨0, mids, auth, some (rL.node, rR.node)⟩ : SgSubRes)
        else if l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base then pure (⟨0, mids, auth, none⟩ : SgSubRes)
        else do let ans ← HashSpec.query (sgHtNodeQuery l tree h base rL.node rR.node); pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes))
      (m₂ := sgSubFuel h + 150)
      (P₂ := fun _ _ cL t res cRM =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
        (¬ (h + 1 = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) → InMerkle res.node) ∧
        (targetLeaf / 2 ^ (h + 1) = base → ∃ mids, res.mids = some mids ∧ mids.length = htL l ∧ SgMidsNarrAt t l s1Idx mids ∧ SgMidsDom l digits mids) ∧
        (targetLeaf / 2 ^ (h + 1) = base → res.auth.length = h + 1 ∧ SgAuthNarrAt t l res.auth ∧ SgAuthDom res.auth) ∧
        (if h + 1 = htHeight l ∧ l < 3 then ∃ cL cR, res.child = some (cL, cR) ∧ ChildAt t cL cR ∧ InMerkle cL ∧ InMerkle cR else res.child = none) ∧
        cL.cycles + cRM.cycles ≤ sgSubCycles l (h + 1) ∧
        RegsPreserved sgClob s t ∧
        MemEqOutside (sgSubMemRanges l sp (h + 1) (decide (targetLeaf / 2 ^ (h + 1) = base))) s t)
      (by
        intro u3 rL cL ⟨cL', ⟨hu3pc, hu3_14, hu3_15, hu3_16, hu3Merk, hu3Mids, hu3Auth, _, hcycL, hregsL, hmemL⟩, _, hcLeq⟩ _
        have hu3pc' : u3.pc = 0x2904#64 := by rw [hu3pc, hu2_1]; decide
        have hu3sp : u3.getReg .x2 = sp - 48#64 := (hregsL .x2 (by decide)).trans hu2sp
        have hu3Ra : u3.getMem (sp - 48#64) = s.getReg .x1 := (hmemL _ (hFrameDisj _ 48 (by decide) (by decide))).trans hu2Ra
        have hu3H : u3.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1) := (hmemL _ (hFrameDisj _ 40 (by decide) (by decide))).trans hu2H
        have hu3B : u3.getMem (sp - 32#64) = BitVec.ofNat 64 base := (hmemL _ (hFrameDisj _ 32 (by decide) (by decide))).trans hu2B
        obtain ⟨u5, hstMid, hu5pc, hu5_1, hu5sp, hu5_10, hu5_11, hu5L0, hu5L1, hu5L2, hregs35, hmem35⟩ :=
          st_rec_mid l h base hl (by omega) hbase rL.node sp (by omega) hspHi hspAl u3 hu3pc' hu3sp hu3_14 hu3_15 hu3_16 hu3H hu3B
        have hu5tr : SgTreeRegs u5 l tree targetLeaf :=
          sgTreeRegs_of_pres hu2tr ((hregsL.mono (fun _ m => List.mem_cons_of_mem _ m)).trans hregs35 (fun _ h => h) (fun _ h => h))
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hu3sk : SkSeedAt u3 skSeed := skSeedAt_of_frame hu2sk hmemL
          (by intro r hr; simpa using hSkDisj _ 0x10 (Or.inl rfl) r hr)
          (by intro r hr; simpa using hSkDisj _ 0x18 (Or.inr (Or.inl rfl)) r hr)
        have hu5sk : SkSeedAt u5 skSeed := skSeedAt_of_frame hu3sk hmem35
          (by intro r hr; simp at hr; subst hr; simp; omega) (by intro r hr; simp at hr; subst hr; simp; omega)
        have hu5s1 : u5.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 s1Idx := by
          rw [hmem35 _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_CTRS]; omega),
              hmemL _ (by intro r hr; simpa [ADDR_CTRS] using hSkDisj _ 0x1360 (Or.inr (Or.inr (Or.inl rfl))) r hr), hu2s1]
        have hu5dig : SgDigitsAt u5 l digits :=
          sgDigitsAt_of_frame (sgDigitsAt_of_frame hu2dig hl hmemL (fun a ha1 ha2 => hSkDisj _ a (Or.inr (Or.inr (Or.inr ⟨ha1, ha2⟩)))))
            hl hmem35 (by intro a ha1 ha2 r hr; simp at hr; subst hr; omega)
        have hRight := ih (by omega) (2 * base + 1) hbaseR (sp - 48#64) hsp'Lo hsp'Hi hsp'Al u5
          hu5pc hu5sp hu5tr hu5sk hu5s1 hu5dig hu5_10 hu5_11
        have hRM := (SimRun.steps_then hstMid hRight).bind
          (ideal₂ := fun rR =>
            let mids := if targetLeaf / 2 ^ h = 2 * base then rL.mids else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.mids else none
            let auth := if targetLeaf / 2 ^ h = 2 * base then rL.auth ++ [rR.node] else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.auth ++ [rL.node] else []
            if h + 1 = htHeight l ∧ l < 3 then pure (⟨0, mids, auth, some (rL.node, rR.node)⟩ : SgSubRes)
            else if l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base then pure (⟨0, mids, auth, none⟩ : SgSubRes)
            else do let ans ← HashSpec.query (sgHtNodeQuery l tree h base rL.node rR.node); pure (⟨merkleNodeOf ans, mids, auth, none⟩ : SgSubRes))
          (m₂ := 110)
          (P₂ := fun _ _ cR t res cAM =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x14 = nodeLo0 res.node ∧ t.getReg .x15 = nodeLo1 res.node ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.node) ∧
            (¬ (h + 1 = htHeight l ∧ l < 3) → ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) → InMerkle res.node) ∧
            (targetLeaf / 2 ^ (h + 1) = base → ∃ mids, res.mids = some mids ∧ mids.length = htL l ∧ SgMidsNarrAt t l s1Idx mids ∧ SgMidsDom l digits mids) ∧
            (targetLeaf / 2 ^ (h + 1) = base → res.auth.length = h + 1 ∧ SgAuthNarrAt t l res.auth ∧ SgAuthDom res.auth) ∧
            (if h + 1 = htHeight l ∧ l < 3 then ∃ cL cR, res.child = some (cL, cR) ∧ ChildAt t cL cR ∧ InMerkle cL ∧ InMerkle cR else res.child = none) ∧
            cL.cycles + (cR.cycles + cAM.cycles) ≤ sgSubCycles l (h + 1) ∧
            RegsPreserved sgClob s t ∧
            MemEqOutside (sgSubMemRanges l sp (h + 1) (decide (targetLeaf / 2 ^ (h + 1) = base))) s t)
          (by
            intro u6 rR cR ⟨cR', ⟨hu6pc, hu6_14, hu6_15, hu6_16, hu6Merk, hu6Mids, hu6Auth, _, hcycR, hregsR, hmemR⟩, _, hcReq⟩ _
            have hu6pc' : u6.pc = 0x2928#64 := by rw [hu6pc, hu5_1]; decide
            have hu6sp : u6.getReg .x2 = sp - 48#64 := (hregsR .x2 (by decide)).trans hu5sp
            have hu6tr : SgTreeRegs u6 l tree targetLeaf :=
              sgTreeRegs_of_pres hu5tr hregsR (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hDisjMid : ∀ k, 32 ≤ k → k ≤ 48 → ∀ r ∈ [(sp.toNat - 24, sp.toNat)],
                (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
              intro k hk1 hk2 r hr; simp at hr; subst hr; left; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            have hu6Ra : u6.getMem (sp - 48#64) = s.getReg .x1 := (hmemR _ (hFrameDisj _ 48 (by decide) (by decide))).trans ((hmem35 _ (hDisjMid 48 (by decide) (by decide))).trans hu3Ra)
            have hu6H : u6.getMem (sp - 40#64) = BitVec.ofNat 64 (h + 1) := (hmemR _ (hFrameDisj _ 40 (by decide) (by decide))).trans ((hmem35 _ (hDisjMid 40 (by decide) (by decide))).trans hu3H)
            have hu6B : u6.getMem (sp - 32#64) = BitVec.ofNat 64 base := (hmemR _ (hFrameDisj _ 32 (by decide) (by decide))).trans ((hmem35 _ (hDisjMid 32 (by decide) (by decide))).trans hu3B)
            have hu6L0 : u6.getMem (sp - 24#64) = nodeLo0 rL.node := (hmemR _ (hFrameDisj _ 24 (by decide) (by decide))).trans hu5L0
            have hu6L1 : u6.getMem (sp - 16#64) = nodeLo1 rL.node := (hmemR _ (hFrameDisj _ 16 (by decide) (by decide))).trans hu5L1
            have hu6L2 : u6.getMem (sp - 8#64) = BitVec.ofNat 64 (nodeHiBit rL.node) := (hmemR _ (hFrameDisj _ 8 (by decide) (by decide))).trans hu5L2
            obtain ⟨u9, kA, hkA, hstA, hu9pc, hu9sp, hu9tr, hu9_14, hu9_15, hu9_16, hu9_28, hu9_29, hu9_30,
                hu9AuthR, hu9AuthL, hregs69, hmem69⟩ :=
              st_rec_auth l tree targetLeaf h base hl htgtLt (by omega) hbase rL.node rR.node sp (by omega) hspHi hspAl
                u6 hu6pc' hu6sp hu6tr hu6_14 hu6_15 hu6_16 hu6H hu6B hu6L0 hu6L1 hu6L2
            have hkeep69sp : ∀ k, 8 ≤ k → k ≤ 48 → u9.getMem (sp - BitVec.ofNat 64 k) = u6.getMem (sp - BitVec.ofNat 64 k) := by
              intro k hk1 hk2
              by_cases hin : targetLeaf / 2 ^ (h + 1) = base
              · simp only [hin, ↓reduceIte] at hmem69
                exact hmem69 _ (by intro r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
              · simp only [hin, ↓reduceIte] at hmem69; exact hmem69 _
            set mids := if targetLeaf / 2 ^ h = 2 * base then rL.mids else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.mids else none
            set auth := if targetLeaf / 2 ^ h = 2 * base then rL.auth ++ [rR.node] else if targetLeaf / 2 ^ h = 2 * base + 1 then rR.auth ++ [rL.node] else []
            have hmrg := st_rec_merge l tree targetLeaf h base hl htgtLt (by omega) hbase rL.node rR.node mids auth (s.getReg .x1) sp
              (by omega) hspHi hspAl u9 hu9pc hu9sp hu9tr hu9_14 hu9_15 hu9_16 hu9_28 hu9_29 hu9_30
              ((hkeep69sp 48 (by decide) (by decide)).trans hu6Ra)
              ((hkeep69sp 40 (by decide) (by decide)).trans hu6H)
              ((hkeep69sp 32 (by decide) (by decide)).trans hu6B)
            refine (SimRun.steps_then hstA hmrg).conseq (by omega) ?_
            rintro t res cAM ⟨cM, ⟨htpc, ht1, ht2, ht14, ht15, ht16, htMerk, htMidsEq, htAuthEq, htChild, hcycM, htRegs, htMem⟩, _, hcAMeq⟩ _
            -- Helper: NARR slot `slot < 178` preserved across `htMem` (`[(0x1000,0x1040),(0x1200,0x1220),(0x1380,0x13C0)]`)
            have hnarrPresM : ∀ slot nd, slot < 178 → NarrSlotAt u9 slot nd → NarrSlotAt t slot nd := by
              intro slot nd hslot hn
              have hd : ∀ off ≤ 24, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)] : List (Nat × Nat)),
                  (narrAddr slot + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr slot + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                rcases List.mem_cons.mp hr with rfl | h1
                · omega
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · omega
                  · simp at h2; subst h2; omega
              exact ⟨by simpa [BitVec.add_zero] using (htMem _ (hd 0 (by decide))).trans (by simpa [BitVec.add_zero] using hn.1),
                     (htMem _ (hd 8 (by decide))).trans hn.2.1,
                     (htMem _ (hd 16 (by decide))).trans hn.2.2.1,
                     (htMem _ (hd 24 (by decide))).trans hn.2.2.2⟩
            have hnarrPresA : ∀ slot nd, slot < 178 → slot ≠ NARR_HT_AUTH_BASE l + h → NarrSlotAt u6 slot nd → NarrSlotAt u9 slot nd := by
              intro slot nd hslot hneSlot hn
              by_cases hin : targetLeaf / 2 ^ (h + 1) = base
              · simp only [hin, ↓reduceIte] at hmem69
                have hd : ∀ off ≤ 24, ∀ r ∈ [(0x2000 + 32 * (NARR_HT_AUTH_BASE l + h), 0x2000 + 32 * (NARR_HT_AUTH_BASE l + h) + 32)],
                    (narrAddr slot + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr slot + BitVec.ofNat 64 off).toNat := by
                  intro off hoff r hr; simp at hr; subst hr; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
                exact ⟨by simpa [BitVec.add_zero] using (hmem69 _ (hd 0 (by decide))).trans (by simpa [BitVec.add_zero] using hn.1),
                       (hmem69 _ (hd 8 (by decide))).trans hn.2.1,
                       (hmem69 _ (hd 16 (by decide))).trans hn.2.2.1,
                       (hmem69 _ (hd 24 (by decide))).trans hn.2.2.2⟩
              · simp only [hin, ↓reduceIte] at hmem69
                exact ⟨(hmem69 _).trans hn.1, (hmem69 _).trans hn.2.1, (hmem69 _).trans hn.2.2.1, (hmem69 _).trans hn.2.2.2⟩
            have hnarrPresNoR : targetLeaf / 2 ^ h ≠ 2 * base + 1 → ∀ slot nd, slot < 178 → NarrSlotAt u3 slot nd → NarrSlotAt u6 slot nd := by
              intro hneR slot nd hslot hn
              have hdecF : decide (targetLeaf / 2 ^ h = 2 * base + 1) = false := by simp [hneR]
              rw [hdecF] at hmemR
              have hdR : ∀ off ≤ 24, ∀ r ∈ sgSubMemRanges l (sp - 48#64) h false,
                  (narrAddr slot + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr slot + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                simp only [sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at hr
                rcases List.mem_cons.mp hr with rfl | h1; · right; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · right; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · right; omega
                rcases List.mem_cons.mp h3 with rfl | h4; · right; omega
                rcases List.mem_cons.mp h4 with rfl | h5; · right; omega
                simp at h5; subst h5; left; omega
              have hdM : ∀ off ≤ 24, ∀ r ∈ [(sp.toNat - 24, sp.toNat)],
                  (narrAddr slot + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr slot + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
              exact ⟨by simpa [BitVec.add_zero] using (hmemR _ (hdR 0 (by decide))).trans ((hmem35 _ (hdM 0 (by decide))).trans (by simpa [BitVec.add_zero] using hn.1)),
                     (hmemR _ (hdR 8 (by decide))).trans ((hmem35 _ (hdM 8 (by decide))).trans hn.2.1),
                     (hmemR _ (hdR 16 (by decide))).trans ((hmem35 _ (hdM 16 (by decide))).trans hn.2.2.1),
                     (hmemR _ (hdR 24 (by decide))).trans ((hmem35 _ (hdM 24 (by decide))).trans hn.2.2.2)⟩
            have hAuthGe140 : 140 ≤ NARR_HT_AUTH_BASE l := by
              have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> decide
            refine ⟨htpc, ht14, ht15, ht16, htMerk, ?_, ?_, ?_,
              by subst hcLeq hcReq hcAMeq; simp only [ExecCost.add, sgSubCycles]; omega, ?_, ?_⟩
            · -- `mids` preservation
              intro hin
              have hLR : targetLeaf / 2 ^ h = 2 * base ∨ targetLeaf / 2 ^ h = 2 * base + 1 := by
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hin; omega
              rcases hLR with hL | hR
              · obtain ⟨ms, hmsEq, hmsLen, hmsNarr, hmsDom⟩ := hu3Mids hL
                refine ⟨ms, by rw [htMidsEq]; simp [mids, hL, hmsEq], hmsLen, fun j hj => ?_, hmsDom⟩
                have hslot := sgChainSlot_lt l s1Idx j hl (by omega)
                exact hnarrPresM _ _ (by omega) (hnarrPresA _ _ (by omega) (by omega) (hnarrPresNoR (by omega) _ _ (by omega) (hmsNarr j hj)))
              · obtain ⟨ms, hmsEq, hmsLen, hmsNarr, hmsDom⟩ := hu6Mids hR
                refine ⟨ms, by rw [htMidsEq]; simp [mids, show targetLeaf / 2 ^ h ≠ 2 * base by omega, hR, hmsEq], hmsLen, fun j hj => ?_, hmsDom⟩
                have hslot := sgChainSlot_lt l s1Idx j hl (by omega)
                exact hnarrPresM _ _ (by omega) (hnarrPresA _ _ (by omega) (by omega) (hmsNarr j hj))
            · -- `auth` preservation + new sibling at height `h`
              intro hin
              have hLR : targetLeaf / 2 ^ h = 2 * base ∨ targetLeaf / 2 ^ h = 2 * base + 1 := by
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hin; omega
              rcases hLR with hL | hR
              · obtain ⟨haLen, haNarr, haDom⟩ := hu3Auth hL
                have hEq : res.auth = rL.auth ++ [rR.node] := by rw [htAuthEq]; simp [auth, hL]
                rw [hEq]; refine ⟨by simp [haLen], fun j hj => ?_, fun j hj => ?_⟩
                · rw [List.length_append, List.length_singleton, haLen] at hj
                  by_cases hjh : j = h
                  · subst hjh
                    have hgd : (rL.auth ++ [rR.node]).getD j 0 = rR.node := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), haLen, Nat.sub_self]; rfl
                    rw [hgd]; exact hnarrPresM _ _ (by omega) (hu9AuthR hL)
                  · have hjlt : j < rL.auth.length := by omega
                    have hgd : (rL.auth ++ [rR.node]).getD j 0 = rL.auth.getD j 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                    rw [hgd]
                    exact hnarrPresM _ _ (by omega) (hnarrPresA _ _ (by omega) (by omega) (hnarrPresNoR (by omega) _ _ (by omega) (haNarr j hjlt)))
                · rw [List.length_append, List.length_singleton, haLen] at hj
                  by_cases hjh : j = h
                  · subst hjh
                    have hgd : (rL.auth ++ [rR.node]).getD j 0 = rR.node := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), haLen, Nat.sub_self]; rfl
                    rw [hgd]; exact hu6Merk (by omega) (by omega)
                  · have hjlt : j < rL.auth.length := by omega
                    have hgd : (rL.auth ++ [rR.node]).getD j 0 = rL.auth.getD j 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                    rw [hgd]; exact haDom j hjlt
              · obtain ⟨haLen, haNarr, haDom⟩ := hu6Auth hR
                have hEq : res.auth = rR.auth ++ [rL.node] := by rw [htAuthEq]; simp [auth, show targetLeaf / 2 ^ h ≠ 2 * base by omega, hR]
                rw [hEq]; refine ⟨by simp [haLen], fun j hj => ?_, fun j hj => ?_⟩
                · rw [List.length_append, List.length_singleton, haLen] at hj
                  by_cases hjh : j = h
                  · subst hjh
                    have hgd : (rR.auth ++ [rL.node]).getD j 0 = rL.node := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), haLen, Nat.sub_self]; rfl
                    rw [hgd]; exact hnarrPresM _ _ (by omega) (hu9AuthL hR)
                  · have hjlt : j < rR.auth.length := by omega
                    have hgd : (rR.auth ++ [rL.node]).getD j 0 = rR.auth.getD j 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                    rw [hgd]
                    exact hnarrPresM _ _ (by omega) (hnarrPresA _ _ (by omega) (by omega) (haNarr j hjlt))
                · rw [List.length_append, List.length_singleton, haLen] at hj
                  by_cases hjh : j = h
                  · subst hjh
                    have hgd : (rR.auth ++ [rL.node]).getD j 0 = rL.node := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), haLen, Nat.sub_self]; rfl
                    rw [hgd]; exact hu3Merk (by omega) (by omega)
                  · have hjlt : j < rR.auth.length := by omega
                    have hgd : (rR.auth ++ [rL.node]).getD j 0 = rR.auth.getD j 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                    rw [hgd]; exact haDom j hjlt
            · -- `child`
              by_cases htop3 : h + 1 = htHeight l ∧ l < 3
              · simp only [htop3, ↓reduceIte] at htChild ⊢
                exact ⟨rL.node, rR.node, htChild.1, htChild.2, hu3Merk (by omega) (by omega), hu6Merk (by omega) (by omega)⟩
              · simp only [htop3, ↓reduceIte] at htChild ⊢; exact htChild
            · -- `RegsPreserved sgClob s t`
              intro r hr
              by_cases hr1 : r = .x1
              · subst hr1; exact ht1
              · by_cases hr2 : r = .x2
                · subst hr2; exact ht2.trans hsp.symm
                · have h12 : r ∉ (.x1 :: .x2 :: sgClob) := by simp [hr1, hr2, hr]
                  have h1 : r ∉ (.x1 :: sgClob) := by simp [hr1, hr]
                  rw [htRegs r h12, hregs69 r h1, hregsR r hr, hregs35 r h1, hregsL r hr, hregs02 r h12]
            · -- `MemEqOutside (sgSubMemRanges sp (h + 1) (decide (targetLeaf / 2^(h+1) = base))) s t`
              intro a ha
              have haCore : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; cases hdec : decide (targetLeaf / 2 ^ (h + 1) = base) <;> simp only [hdec, sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at ha
                · rcases List.mem_cons.mp hr with rfl | h1; · have := ha (0x1000, 0x1180) (by simp); omega
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
                  simp at h2; subst h2; exact ha _ (by simp)
                · rcases List.mem_cons.mp hr with rfl | h1; · have := ha (0x1000, 0x1180) (by simp); omega
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
                  simp at h2; subst h2; exact ha _ (by simp)
              have haSub : ∀ b : Bool, (b = true → targetLeaf / 2 ^ (h + 1) = base) →
                  ∀ r ∈ sgSubMemRanges l (sp - 48#64) h b, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro b hbImp r hr
                cases b
                · simp only [sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at hr
                  cases hdec : decide (targetLeaf / 2 ^ (h + 1) = base) <;> simp only [hdec, sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at ha
                  · rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h4 with rfl | h5; · exact ha _ (by simp)
                    simp at h5; subst h5; have := ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp); omega
                  · rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp)
                    rcases List.mem_cons.mp h4 with rfl | h5; · exact ha _ (by simp)
                    simp at h5; subst h5; have := ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp); omega
                · have hin := hbImp rfl
                  simp only [hin, decide_true, sgSubMemRanges, ↓reduceIte] at hr ha
                  rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h4 with rfl | h5; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h5 with rfl | h6; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h6 with rfl | h7; · exact ha _ (by simp)
                  rcases List.mem_cons.mp h7 with rfl | h8; · exact ha _ (by simp)
                  simp at h8; subst h8; have := ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp); omega
              have haStk : a.toNat < sp.toNat - 48 * (h + 1 + 1) ∨ sp.toNat ≤ a.toNat := by
                cases hdec : decide (targetLeaf / 2 ^ (h + 1) = base) <;> simp only [hdec, sgSubMemRanges, Bool.false_eq_true, ↓reduceIte] at ha
                · exact ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp)
                · exact ha (sp.toNat - 48 * (h + 1 + 1), sp.toNat) (by simp)
              have hle24 : sp.toNat - 48 * (h + 1 + 1) ≤ sp.toNat - 24 := Nat.sub_le_sub_left (by omega) _
              have hle48 : sp.toNat - 48 * (h + 1 + 1) ≤ sp.toNat - 48 := Nat.sub_le_sub_left (by omega) _
              have haMid : ∀ r ∈ [(sp.toNat - 24, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; exact haStk.imp (fun h1 => lt_of_lt_of_le h1 hle24) id
              have haPro : ∀ r ∈ [(sp.toNat - 48, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr; exact haStk.imp (fun h1 => lt_of_lt_of_le h1 hle48) id
              have h69a : u9.getMem a = u6.getMem a := by
                by_cases hin : targetLeaf / 2 ^ (h + 1) = base
                · simp only [hin, ↓reduceIte] at hmem69
                  simp only [hin, decide_true, sgSubMemRanges, ↓reduceIte] at ha
                  exact hmem69 a (by intro r hr; simp at hr; subst hr; have := ha (sgLayerAuthRange l) (by simp); unfold sgLayerAuthRange at this; omega)
                · simp only [hin, ↓reduceIte] at hmem69; exact hmem69 a
              have hLimp : decide (targetLeaf / 2 ^ h = 2 * base) = true → targetLeaf / 2 ^ (h + 1) = base := by
                intro h1; simp only [decide_eq_true_eq] at h1; rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, h1]; omega
              have hRimp : decide (targetLeaf / 2 ^ h = 2 * base + 1) = true → targetLeaf / 2 ^ (h + 1) = base := by
                intro h1; simp only [decide_eq_true_eq] at h1; rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, h1]; omega
              rw [htMem a haCore, h69a, hmemR a (haSub _ hRimp), hmem35 a haMid, hmemL a (haSub _ hLimp), hmem02 a haPro])
        refine hRM.conseq (by omega) ?_
        rintro t res cRM ⟨_, _, cR, cAM, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcyc, h9, h10⟩, _, rfl⟩ _
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simpa [ExecCost.add] using hcyc, h9, h10⟩)
    refine hAll.conseq (by simp only [sgSubFuel]; omega) ?_
    rintro t res c ⟨_, _, cL, cRM, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcyc, h9, h10⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simpa [ExecCost.add] using hcyc, h9, h10⟩

end ShrincsGolfCandidate.Cubic3S.Machine.SignTree
