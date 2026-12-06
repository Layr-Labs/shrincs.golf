import ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
import ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf
import ShrincsGolfCandidate.Cubic3S.Machine.RunChainInv

/-!
# `Cubic3S` Sign `ht_build_leaf` Machine Refinement (`SignLeaf.lean`)

Exact `SimRun` refinement for `SG_CODE_ht_build_leaf` (`179` insns at `0x253c#64`):
- Supports all 4 HT layers `l < 4`, arbitrary `tree < 2^37`, `leaf < htN l`, `isTarget : Bool`.
- When `isTarget = false`: computes full `htL l` WOTS+C chains + 6-block `H_wots_pk` -> `merkleNodeOf`.
- When `isTarget = true ∧ l < 3`: splits each chain at `pre = (base - 1) - d[ci]`, saves midpoint
  to `NARR[sgChainSlot l s1Idx ci]`, finishes remaining `d[ci]` steps, computes `H_wots_pk`.
- When `isTarget = true ∧ l = 3` (`skip_top_sign`): runs only `0..pre-1`, saves midpoint to
  `NARR[sgChainSlot 3 s1Idx ci]`, skips tail steps and `H_wots_pk`, returns `0`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SignLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.RunChainInv
open ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf

/-! ## 0. Pure Sign WOTS+C Leaf Oracle Specs -/

def sgWotsPrfQuery (l tree leaf pair : Nat) (skSeed : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (6 + l * 2 ^ 8 + leaf * 2 ^ 12 + pair * 2 ^ 24)
    | 1 => BitVec.ofNat 64 tree
    | 2 => skSeed.extractLsb' 0 64
    | 3 => skSeed.extractLsb' 64 64
    | _ => 0

def sgWotsPkQuery (l tree leaf : Nat) (eps : List Node) : Query :=
  mkQuery 6 (by decide) fun k =>
    if k = 0 then
      BitVec.ofNat 64 (8 + l * 2 ^ 8 + leaf * 2 ^ 12 + kgNodesHiMask eps * 2 ^ 24)
    else if k = 1 then
      BitVec.ofNat 64 tree
    else
      let ci := (k - 2) / 2
      if ci < eps.length then
        let nd := eps.getD ci 0
        if (k - 2) % 2 = 0 then nodeLo0 nd else nodeLo1 nd
      else 0

def sgChainSlot (l s1Idx ci : Nat) : Nat :=
  if ci = s1Idx then l
  else if ci < s1Idx then NARR_HT_OTH_BASE l + ci
  else NARR_HT_OTH_BASE l + ci - 1

def sgChainSteps (l ci : Nat) : Nat :=
  htWLo l + (if ci < htLHi l then 1 else 0) - 1

def sgWotsChains (skSeed : BitVec 128) (l tree leaf : Nat) (isTarget : Bool) (digits : Nat → Nat) :
    Nat → Nat → BitVec 128 → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, _, _, epsRev, midsRev => pure (epsRev.reverse, midsRev.reverse)
  | rem + 1, ci, cached, epsRev, midsRev =>
      (if ci % 2 = 0 then do
        let ans ← HashSpec.query (sgWotsPrfQuery l tree leaf (ci / 2) skSeed)
        pure ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128)
      else
        pure (cached.zeroExtend 129, cached)) >>= fun p =>
      let w0 := 7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
      let mx := sgChainSteps l ci
      if isTarget then
        let v := digits ci
        let pre := mx - v
        if l = 3 then do
          let mid ← chainComp w0 tree 1 0 pre p.1
          sgWotsChains skSeed l tree leaf true digits rem (ci + 1) p.2 epsRev (mid :: midsRev)
        else do
          let mid ← chainComp w0 tree 1 0 pre p.1
          let top ← chainComp w0 tree 1 pre v mid
          sgWotsChains skSeed l tree leaf true digits rem (ci + 1) p.2 (top :: epsRev) (mid :: midsRev)
      else do
        let top ← chainComp w0 tree 1 0 mx p.1
        sgWotsChains skSeed l tree leaf false digits rem (ci + 1) p.2 (top :: epsRev) midsRev

def sgBuildLeaf (skSeed : BitVec 128) (l tree leaf : Nat) (isTarget : Bool) (digits : Nat → Nat) :
    OracleComp HashSpec (Node × List Node) := do
  let (eps, mids) ← sgWotsChains skSeed l tree leaf isTarget digits (htL l) 0 0 [] []
  if isTarget && l = 3 then
    pure (0, mids)
  else do
    let ans ← HashSpec.query (sgWotsPkQuery l tree leaf eps)
    pure (merkleNodeOf ans, mids)

/-! ## 1. Parameter Bounds, Register & Memory Predicates -/

theorem sgLayer_bounds (l : Nat) (hl : l < 4) :
    htN l ≤ 1024 ∧ htL l ≤ 23 ∧ 20 ≤ htL l ∧ htWLo l ≤ 65 ∧ 35 ≤ htWLo l ∧
    htLHi l ≤ htL l ∧ NARR_HT_OTH_BASE l + htL l ≤ 140 ∧ NARR_HT_AUTH_BASE l + htHeight l ≤ 178 ∧
    htHeight l ≤ 10 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem sgChainSlot_lt (l s1Idx ci : Nat) (hl : l < 4) (hci : ci < htL l) :
    sgChainSlot l s1Idx ci < 140 := by
  have hb := sgLayer_bounds l hl
  unfold sgChainSlot; split_ifs <;> omega

theorem sgChainSlot_inj (l s1Idx ci₁ ci₂ : Nat) (hl : l < 4)
    (h1 : ci₁ < htL l) (h2 : ci₂ < htL l) (hne : ci₁ ≠ ci₂) :
    sgChainSlot l s1Idx ci₁ ≠ sgChainSlot l s1Idx ci₂ := by
  have hge : 52 ≤ NARR_HT_OTH_BASE l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  unfold sgChainSlot
  split_ifs <;> omega

theorem sgChainSlot_disj_sp (l s1Idx ci : Nat) (hl : l < 4) (hci : ci < htL l)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) :
    0x2000 + 32 * sgChainSlot l s1Idx ci + 32 ≤ sp.toNat - 48 := by
  have := sgChainSlot_lt l s1Idx ci hl hci; omega

def sgClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def sgLoopClob : List Reg := .x1 :: sgClob

def SgTreeRegs (s : MachineState) (l tree targetLeaf : Nat) : Prop :=
  s.getReg .x8  = BitVec.ofNat 64 l ∧
  s.getReg .x9  = BitVec.ofNat 64 tree ∧
  s.getReg .x18 = BitVec.ofNat 64 (htN l) ∧
  s.getReg .x19 = BitVec.ofNat 64 (htL l) ∧
  s.getReg .x20 = BitVec.ofNat 64 (htWLo l) ∧
  s.getReg .x21 = BitVec.ofNat 64 (htLHi l) ∧
  s.getReg .x22 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l) ∧
  s.getReg .x23 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l) ∧
  s.getReg .x24 = BitVec.ofNat 64 targetLeaf ∧
  s.getReg .x25 = 1#64 ∧
  s.getReg .x26 = BitVec.ofNat 64 (htHeight l)

theorem sgTreeRegs_of_pres {s t : MachineState} {clob : List Reg} {l tree targetLeaf : Nat}
    (htr : SgTreeRegs s l tree targetLeaf) (hpres : RegsPreserved clob s t)
    (h8 : .x8 ∉ clob) (h9 : .x9 ∉ clob) (h18 : .x18 ∉ clob) (h19 : .x19 ∉ clob)
    (h20 : .x20 ∉ clob) (h21 : .x21 ∉ clob) (h22 : .x22 ∉ clob) (h23 : .x23 ∉ clob)
    (h24 : .x24 ∉ clob) (h25 : .x25 ∉ clob) (h26 : .x26 ∉ clob) :
    SgTreeRegs t l tree targetLeaf :=
  ⟨(hpres .x8 h8).trans htr.1, (hpres .x9 h9).trans htr.2.1,
   (hpres .x18 h18).trans htr.2.2.1, (hpres .x19 h19).trans htr.2.2.2.1,
   (hpres .x20 h20).trans htr.2.2.2.2.1, (hpres .x21 h21).trans htr.2.2.2.2.2.1,
   (hpres .x22 h22).trans htr.2.2.2.2.2.2.1, (hpres .x23 h23).trans htr.2.2.2.2.2.2.2.1,
   (hpres .x24 h24).trans htr.2.2.2.2.2.2.2.2.1, (hpres .x25 h25).trans htr.2.2.2.2.2.2.2.2.2.1,
   (hpres .x26 h26).trans htr.2.2.2.2.2.2.2.2.2.2⟩

def SgDigitsAt (s : MachineState) (l : Nat) (digits : Nat → Nat) : Prop :=
  ∀ ci < htL l,
    digits ci ≤ sgChainSteps l ci ∧
    s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = BitVec.ofNat 8 (digits ci)

def SgMidsNarrAt (s : MachineState) (l s1Idx : Nat) (mids : List Node) : Prop :=
  ∀ j < mids.length, NarrSlotAt s (sgChainSlot l s1Idx j) (mids.getD j 0)

def sgLayerS1Range (l : Nat) : Nat × Nat :=
  (0x2000 + 32 * l, 0x2000 + 32 * (l + 1))

def sgLayerOthRange (l : Nat) : Nat × Nat :=
  (0x2000 + 32 * NARR_HT_OTH_BASE l, 0x2000 + 32 * (NARR_HT_OTH_BASE l + htL l - 1))

def sgLayerAuthRange (l : Nat) : Nat × Nat :=
  (0x2000 + 32 * NARR_HT_AUTH_BASE l, 0x2000 + 32 * (NARR_HT_AUTH_BASE l + htHeight l))

theorem sgChainSlot_in_layer (l s1Idx ci : Nat) (hl : l < 4) (hs1 : s1Idx < htL l) (hci : ci < htL l) :
    sgChainSlot l s1Idx ci = l ∨
    (NARR_HT_OTH_BASE l ≤ sgChainSlot l s1Idx ci ∧ sgChainSlot l s1Idx ci < NARR_HT_OTH_BASE l + htL l - 1) := by
  unfold sgChainSlot
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem sgLayerRanges_bounds (l : Nat) (hl : l < 4) (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) :
    (sgLayerS1Range l).2 ≤ sp.toNat - 48 ∧ (sgLayerOthRange l).2 ≤ sp.toNat - 48 ∧
    (sgLayerAuthRange l).2 ≤ sp.toNat - 48 ∧
    0x2000 ≤ (sgLayerS1Range l).1 ∧ 0x2000 ≤ (sgLayerOthRange l).1 ∧ 0x2000 ≤ (sgLayerAuthRange l).1 := by
  have hb := sgLayer_bounds l hl
  unfold sgLayerS1Range sgLayerOthRange sgLayerAuthRange; omega

def SgMidsDom (l : Nat) (digits : Nat → Nat) (mids : List Node) : Prop :=
  ∀ j < mids.length,
    if digits j = sgChainSteps l j - 1 then InStep1 (mids.getD j 0) else InChain (mids.getD j 0)

def sgLeafMaxCycles : Nat → Nat
  | 0 => 186000
  | 1 => 156000
  | 2 => 216000
  | _ => 138000

def sgLeafMemRanges (l : Nat) (sp : Word) (isTarget : Bool) : List (Nat × Nat) :=
  if isTarget then
    [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (0x1800, 0x1810),
     sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)]
  else
    [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (0x1800, 0x1810),
     (sp.toNat - 16, sp.toNat)]

def sgLeafFullMemRanges (l : Nat) (sp : Word) (isTarget : Bool) : List (Nat × Nat) :=
  if isTarget then
    [(0x1000, 0x1180), (0x1200, 0x1220), (0x1400, 0x1580), (0x1800, 0x1810),
     sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 48, sp.toNat)]
  else
    [(0x1000, 0x1180), (0x1200, 0x1220), (0x1400, 0x1580), (0x1800, 0x1810),
     (sp.toNat - 48, sp.toNat)]

private theorem nodeHi_zero : nodeHi (0 : Node) = false := by
  unfold nodeHi; exact BitVec.getLsbD_zero

private theorem inChain_zeroExtend128 (x : BitVec 128) : InChain (x.zeroExtend 129) := by
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS
  rw [BitVec.toNat_setWidth]
  have := x.isLt; omega

theorem sgDigitsAt_of_frame {s t : MachineState} {l : Nat} {digits : Nat → Nat}
    {rs : List (Nat × Nat)} (hd : SgDigitsAt s l digits) (hl : l < 4)
    (hm : MemEqOutside rs s t)
    (hdisj : ∀ a : Nat, 0x1300 ≤ a → a < 0x1320 → ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    SgDigitsAt t l digits := by
  intro ci hci
  have hb := sgLayer_bounds l hl
  refine ⟨(hd ci hci).1, ?_⟩
  have ha : (ADDR_DIGITS + BitVec.ofNat 64 ci).toNat = 0x1300 + ci := by
    rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 from rfl, BitVec.toNat_ofNat]; omega
  have hal : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = 0x1300 + (ci / 8) * 8 := by
    rw [alignToDword_toNat, ha]; omega
  have hmem := hm (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)) (hdisj _ (by omega) (by omega))
  unfold MachineState.getByte
  rw [hmem]
  exact (hd ci hci).2

/-! ## 2. `SG_CODE_ht_build_leaf` Subslice & Stack Helpers -/

set_option maxRecDepth 200000 in
private theorem hbl_len : SG_CODE_ht_build_leaf.length = 179 := by decide

private theorem hbl_code_sub {lo len : Nat} (hle : lo + len ≤ 179) :
    CodeAt signImage (BitVec.ofNat 64 (0x253c + 4 * lo)) ((SG_CODE_ht_build_leaf.drop lo).take len) := by
  have h := CodeAt.sub codeAt_SG_ht_build_leaf lo len (by rw [hbl_len]; omega)
  have hpc : SG_PC_ht_build_leaf + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x253c + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show SG_PC_ht_build_leaf.toNat = 0x253c from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simpa [hpc] using h

private theorem hbl_ecall_at {lo : Nat} (hle : lo + 1 ≤ 179)
    (hw : (SG_CODE_ht_build_leaf.drop lo).take 1 = [0x00000073#32])
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x253c + 4 * lo)) :
    fetch signImage s = some (.base .ECALL) := by
  have hsub := hbl_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  have hf := CodeAt.fetch_at hsub 0 0x00000073#32 rfl s (by simpa [BitVec.add_zero] using hpc)
  rw [hf, decode_ecall]

private theorem hbl_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 179)
    (hw : (SG_CODE_ht_build_leaf.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x253c + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := hbl_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

theorem codeAt_houtRed_sign : CodeAt signImage SG_PC_hout_red houtRedCode := by
  have h := codeAt_SG_hout_red
  rwa [SG_CODE_hout_red_eq_KG] at h

private theorem sg_sp_add_neg (sp v : Word) (k : Nat)
    (hv : v.toNat = 2 ^ 64 - k) (hsp_lo : 64 ≤ sp.toNat) (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]; omega

private theorem sg_sp_sub48_add_off (sp : Word) (off k : Nat)
    (hsp_lo : 64 ≤ sp.toNat) (hoff : off ≤ 48) (hk : k + off = 48) :
    (sp - 48#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    show (48#64 : Word).toNat = 48 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem sg_sp_sub_add48 (sp : Word) (hsp_lo : 64 ≤ sp.toNat) :
    (sp - 48#64) + 48#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

set_option maxRecDepth 200000 in private theorem hbl_w41  : (SG_CODE_ht_build_leaf.drop 41).take 1  = [0x00000073#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w76  : (SG_CODE_ht_build_leaf.drop 76).take 1  = [0x000ece83#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w79  : (SG_CODE_ht_build_leaf.drop 79).take 1  = [0xd45fe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w89  : (SG_CODE_ht_build_leaf.drop 89).take 1  = [0xe45fe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w108 : (SG_CODE_ht_build_leaf.drop 108).take 1 = [0x000ec683#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w111 : (SG_CODE_ht_build_leaf.drop 111).take 1 = [0xcc5fe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w115 : (SG_CODE_ht_build_leaf.drop 115).take 1 = [0xcb5fe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w171 : (SG_CODE_ht_build_leaf.drop 171).take 1 = [0x00000073#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w174 : (SG_CODE_ht_build_leaf.drop 174).take 1 = [0xb8dfe0ef#32] := by decide
set_option maxRecDepth 200000 in private theorem hbl_w178 : (SG_CODE_ht_build_leaf.drop 178).take 1 = [0x00008067#32] := by decide

private theorem hbl_ret_178 (s : MachineState) (hpc : s.pc = 0x2804#64) :
    Steps signImage s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hsub := hbl_code_sub (lo := 178) (len := 1) (by decide)
  rw [hbl_w178] at hsub
  exact Steps.of_ret hsub 0 rfl s hpc

/-! ## 3. Symbolic Blocks for `SG_CODE_ht_build_leaf` (`179` insns) -/

private def sbPro0    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 0).take 9
private def sbProS1   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 9).take 3
private def sbChk     : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 12).take 2
private def sbPar     : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 14).take 2
private def sbPrfPre  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 16).take 25
private def sbPrfPost : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 42).take 10
private def sbCached  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 52).take 5
private def sbChHdr   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 57).take 16
private def sbTgtA    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 73).take 3
private def sbTgtB    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 77).take 2
private def sbCs0     : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 80).take 2
private def sbCs1     : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 82).take 1
private def sbCsGt    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 83).take 3
private def sbCsLt    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 86).take 2
private def sbCsEq    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 88).take 1
private def sbSkipChk : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 90).take 2
private def sbTailA   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 92).take 16
private def sbTailB   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 109).take 2
private def sbTailJ   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 112).take 1
private def sbNonTgt  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 113).take 2
private def sbEpSt    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 116).take 8
private def sbEpHi    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 124).take 3
private def sbNext    : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 127).take 4
private def sbPkChk0  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 131).take 2
private def sbPkChk1  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 133).take 2
private def sbPkSkip  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 135).take 4
private def sbPkPre   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 139).take 17
private def sbCpStep  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 156).take 5
private def sbZpChk   : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 161).take 2
private def sbZpStep  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 163).take 3
private def sbPkHash  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 166).take 5
private def sbRedPre  : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 172).take 2
private def sbEpi     : List (BitVec 32) := (SG_CODE_ht_build_leaf.drop 175).take 3

set_option maxRecDepth 100000 in shrincs_block sbPro0S    := symRun {} sbPro0    0x253c#64 12
set_option maxRecDepth 100000 in shrincs_block sbProS1S   := symRun {} sbProS1   0x2560#64 5
set_option maxRecDepth 100000 in shrincs_block sbChkS     := symRun {} sbChk     0x256c#64 4
set_option maxRecDepth 100000 in shrincs_block sbParS     := symRun {} sbPar     0x2574#64 4
set_option maxRecDepth 100000 in shrincs_block sbPrfPreS  := symRun {} sbPrfPre  0x257c#64 30
set_option maxRecDepth 100000 in shrincs_block sbPrfPostS := symRun {} sbPrfPost 0x25e4#64 14
set_option maxRecDepth 100000 in shrincs_block sbCachedS  := symRun {} sbCached  0x260c#64 8
set_option maxRecDepth 100000 in shrincs_block sbChHdrS   := symRun {} sbChHdr   0x2620#64 20
set_option maxRecDepth 100000 in shrincs_block sbTgtAS    := symRun {} sbTgtA    0x2660#64 5
set_option maxRecDepth 100000 in shrincs_block sbTgtBS    := symRun {} sbTgtB    0x2670#64 4
set_option maxRecDepth 100000 in shrincs_block sbCs0S     := symRun {} sbCs0     0x267c#64 4
set_option maxRecDepth 100000 in shrincs_block sbCs1S     := symRun {} sbCs1     0x2684#64 3
set_option maxRecDepth 100000 in shrincs_block sbCsGtS    := symRun {} sbCsGt    0x2688#64 5
set_option maxRecDepth 100000 in shrincs_block sbCsLtS    := symRun {} sbCsLt    0x2694#64 4
set_option maxRecDepth 100000 in shrincs_block sbCsEqS    := symRun {} sbCsEq    0x269c#64 3
set_option maxRecDepth 100000 in shrincs_block sbSkipChkS := symRun {} sbSkipChk 0x26a4#64 4
set_option maxRecDepth 100000 in shrincs_block sbTailAS   := symRun {} sbTailA   0x26ac#64 20
set_option maxRecDepth 100000 in shrincs_block sbTailBS   := symRun {} sbTailB   0x26f0#64 4
set_option maxRecDepth 100000 in shrincs_block sbTailJS   := symRun {} sbTailJ   0x26fc#64 3
set_option maxRecDepth 100000 in shrincs_block sbNonTgtS  := symRun {} sbNonTgt  0x2700#64 4
set_option maxRecDepth 100000 in shrincs_block sbEpStS    := symRun {} sbEpSt    0x270c#64 12
set_option maxRecDepth 100000 in shrincs_block sbEpHiS    := symRun {} sbEpHi    0x272c#64 6
set_option maxRecDepth 100000 in shrincs_block sbNextS    := symRun {} sbNext    0x2738#64 6
set_option maxRecDepth 100000 in shrincs_block sbPkChk0S  := symRun {} sbPkChk0  0x2748#64 4
set_option maxRecDepth 100000 in shrincs_block sbPkChk1S  := symRun {} sbPkChk1  0x2750#64 4
set_option maxRecDepth 100000 in shrincs_block sbPkSkipS  := symRun {} sbPkSkip  0x2758#64 6
set_option maxRecDepth 100000 in shrincs_block sbPkPreS   := symRun {} sbPkPre   0x2768#64 22
set_option maxRecDepth 100000 in shrincs_block sbCpStepS  := symRun {} sbCpStep  0x27ac#64 8
set_option maxRecDepth 100000 in shrincs_block sbZpChkS   := symRun {} sbZpChk   0x27c0#64 4
set_option maxRecDepth 100000 in shrincs_block sbZpStepS  := symRun {} sbZpStep  0x27c8#64 5
set_option maxRecDepth 100000 in shrincs_block sbPkHashS  := symRun {} sbPkHash  0x27d4#64 8
set_option maxRecDepth 100000 in shrincs_block sbRedPreS  := symRun {} sbRedPre  0x27ec#64 4
set_option maxRecDepth 100000 in shrincs_block sbEpiS     := symRun {} sbEpi     0x27f8#64 6

private theorem sbPro0P    : regFilePreserved (.x2 :: .x27 :: sgClob) sbPro0S.res.st.regs  = true := rfl
private theorem sbProS1P   : regFilePreserved (.x27 :: sgClob) sbProS1S.res.st.regs        = true := rfl
private theorem sbChkP     : regFilePreserved sgLoopClob sbChkS.res.st.regs                = true := rfl
private theorem sbParP     : regFilePreserved sgLoopClob sbParS.res.st.regs                = true := rfl
private theorem sbPrfPreP  : regFilePreserved sgLoopClob sbPrfPreS.res.st.regs             = true := rfl
private theorem sbPrfPostP : regFilePreserved sgLoopClob sbPrfPostS.res.st.regs            = true := rfl
private theorem sbCachedP  : regFilePreserved sgLoopClob sbCachedS.res.st.regs             = true := rfl
private theorem sbChHdrP   : regFilePreserved sgLoopClob sbChHdrS.res.st.regs              = true := rfl
private theorem sbTgtAP    : regFilePreserved sgLoopClob sbTgtAS.res.st.regs               = true := rfl
private theorem sbTgtBP    : regFilePreserved sgLoopClob sbTgtBS.res.st.regs               = true := rfl
private theorem sbCs0P     : regFilePreserved sgLoopClob sbCs0S.res.st.regs                = true := rfl
private theorem sbCs1P     : regFilePreserved sgLoopClob sbCs1S.res.st.regs                = true := rfl
private theorem sbCsGtP    : regFilePreserved sgLoopClob sbCsGtS.res.st.regs               = true := rfl
private theorem sbCsLtP    : regFilePreserved sgLoopClob sbCsLtS.res.st.regs               = true := rfl
private theorem sbCsEqP    : regFilePreserved sgLoopClob sbCsEqS.res.st.regs               = true := rfl
private theorem sbSkipChkP : regFilePreserved sgLoopClob sbSkipChkS.res.st.regs            = true := rfl
private theorem sbTailAP   : regFilePreserved sgLoopClob sbTailAS.res.st.regs              = true := rfl
private theorem sbTailBP   : regFilePreserved sgLoopClob sbTailBS.res.st.regs              = true := rfl
private theorem sbTailJP   : regFilePreserved sgLoopClob sbTailJS.res.st.regs              = true := rfl
private theorem sbNonTgtP  : regFilePreserved sgLoopClob sbNonTgtS.res.st.regs             = true := rfl
private theorem sbEpStP    : regFilePreserved sgLoopClob sbEpStS.res.st.regs               = true := rfl
private theorem sbEpHiP    : regFilePreserved sgLoopClob sbEpHiS.res.st.regs               = true := rfl
private theorem sbNextP    : regFilePreserved sgLoopClob sbNextS.res.st.regs               = true := rfl
private theorem sbPkChk0P  : regFilePreserved sgLoopClob sbPkChk0S.res.st.regs             = true := rfl
private theorem sbPkChk1P  : regFilePreserved sgLoopClob sbPkChk1S.res.st.regs             = true := rfl
private theorem sbPkSkipP  : regFilePreserved sgLoopClob sbPkSkipS.res.st.regs             = true := rfl
private theorem sbPkPreP   : regFilePreserved sgLoopClob sbPkPreS.res.st.regs              = true := rfl
private theorem sbCpStepP  : regFilePreserved sgLoopClob sbCpStepS.res.st.regs             = true := rfl
private theorem sbZpChkP   : regFilePreserved sgLoopClob sbZpChkS.res.st.regs              = true := rfl
private theorem sbZpStepP  : regFilePreserved sgLoopClob sbZpStepS.res.st.regs             = true := rfl
private theorem sbPkHashP  : regFilePreserved sgLoopClob sbPkHashS.res.st.regs             = true := rfl
private theorem sbRedPreP  : regFilePreserved sgLoopClob sbRedPreS.res.st.regs             = true := rfl
private theorem sbEpiP     : regFilePreserved [.x1, .x2, .x27] sbEpiS.res.st.regs          = true := rfl

private theorem sbProS1Nil   : sbProS1S.res.st.mem   = [] := rfl
private theorem sbChkNil     : sbChkS.res.st.mem     = [] := rfl
private theorem sbParNil     : sbParS.res.st.mem     = [] := rfl
private theorem sbCachedNil  : sbCachedS.res.st.mem  = [] := rfl
private theorem sbChHdrNil   : sbChHdrS.res.st.mem   = [] := rfl
private theorem sbTgtANil    : sbTgtAS.res.st.mem    = [] := rfl
private theorem sbTgtBNil    : sbTgtBS.res.st.mem    = [] := rfl
private theorem sbCs0Nil     : sbCs0S.res.st.mem     = [] := rfl
private theorem sbCs1Nil     : sbCs1S.res.st.mem     = [] := rfl
private theorem sbCsGtNil    : sbCsGtS.res.st.mem    = [] := rfl
private theorem sbCsLtNil    : sbCsLtS.res.st.mem    = [] := rfl
private theorem sbCsEqNil    : sbCsEqS.res.st.mem    = [] := rfl
private theorem sbSkipChkNil : sbSkipChkS.res.st.mem = [] := rfl
private theorem sbTailANil   : sbTailAS.res.st.mem   = [] := rfl
private theorem sbTailBNil   : sbTailBS.res.st.mem   = [] := rfl
private theorem sbTailJNil   : sbTailJS.res.st.mem   = [] := rfl
private theorem sbNonTgtNil  : sbNonTgtS.res.st.mem  = [] := rfl
private theorem sbPkChk0Nil  : sbPkChk0S.res.st.mem  = [] := rfl
private theorem sbPkChk1Nil  : sbPkChk1S.res.st.mem  = [] := rfl
private theorem sbPkSkipNil  : sbPkSkipS.res.st.mem  = [] := rfl
private theorem sbZpChkNil   : sbZpChkS.res.st.mem   = [] := rfl
private theorem sbPkHashNil  : sbPkHashS.res.st.mem  = [] := rfl
private theorem sbRedPreNil  : sbRedPreS.res.st.mem  = [] := rfl
private theorem sbEpiNil     : sbEpiS.res.st.mem     = [] := rfl

/-! ## 4. Prologue (`0x253c -> 0x256c`) & Helper Loops -/

private theorem kgNodesHiMask_append (eps : List Node) (x : Node) :
    kgNodesHiMask (eps ++ [x]) = kgNodesHiMask eps + nodeHiBit x * 2 ^ eps.length := by
  unfold kgNodesHiMask
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hget : (eps ++ [x]).getD eps.length 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]; rfl
  rw [hget]
  have hfold : ∀ (l : List Nat) (acc : Nat), (∀ i ∈ l, i < eps.length) →
      l.foldl (fun a i => a + nodeHiBit ((eps ++ [x]).getD i 0) * 2 ^ i) acc =
      l.foldl (fun a i => a + nodeHiBit (eps.getD i 0) * 2 ^ i) acc := by
    intro l
    induction l with
    | nil => intro _ _; simp [List.foldl]
    | cons i tl ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hi : i < eps.length := hlt i List.mem_cons_self
      have hgi : (eps ++ [x]).getD i 0 = eps.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rw [hgi]
      exact ih _ (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
  have hEq := hfold (List.range eps.length) 0 (fun i hi => List.mem_range.mp hi)
  exact congrArg (· + nodeHiBit x * 2 ^ eps.length) hEq

private theorem kgNodesHiMask_lt (eps : List Node) : kgNodesHiMask eps < 2 ^ eps.length := by
  induction eps using List.reverseRecOn with
  | nil => simp [kgNodesHiMask]
  | append_singleton xs x ih =>
    rw [kgNodesHiMask_append, List.length_append, List.length_singleton, Nat.pow_succ]
    have hb : nodeHiBit x ≤ 1 := by unfold nodeHiBit; split_ifs <;> omega
    have hmul : nodeHiBit x * 2 ^ xs.length ≤ 2 ^ xs.length := by
      calc nodeHiBit x * 2 ^ xs.length ≤ 1 * 2 ^ xs.length := Nat.mul_le_mul_right _ hb
        _ = 2 ^ xs.length := Nat.one_mul _
    omega

private theorem sg_hbl_prologue (skSeed : BitVec 128) (l tree targetLeaf leaf s1Idx : Nat)
    (hl : l < 4) (isTarget : Bool) (digits : Nat → Nat)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_build_leaf)
    (hsp : s.getReg .x2 = sp) (htr : SgTreeRegs s l tree targetLeaf) (hsk : SkSeedAt s skSeed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 leaf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (if isTarget then 1 else 0))
    (hs1 : isTarget = true → s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 s1Idx)
    (hdig : isTarget = true → SgDigitsAt s l digits) :
    ∃ u0 : MachineState, ∃ k ≤ 12,
      Steps signImage s k k u0 ∧
      u0.pc = 0x256c#64 ∧
      u0.getReg .x2 = sp - 48#64 ∧
      u0.getReg .x27 = (if isTarget then BitVec.ofNat 64 s1Idx else 0#64) ∧
      SgTreeRegs u0 l tree targetLeaf ∧
      SkSeedAt u0 skSeed ∧
      (isTarget = true → SgDigitsAt u0 l digits) ∧
      u0.getMem (sp - 48#64) = s.getReg .x1 ∧
      u0.getMem (sp - 40#64) = s.getReg .x27 ∧
      u0.getMem (sp - 32#64) = BitVec.ofNat 64 leaf ∧
      u0.getMem (sp - 24#64) = BitVec.ofNat 64 (if isTarget then 1 else 0) ∧
      u0.getMem (sp - 16#64) = BitVec.ofNat 64 0 ∧
      u0.getMem (sp - 8#64)  = BitVec.ofNat 64 (kgNodesHiMask [].reverse) ∧
      RegsPreserved (.x2 :: .x27 :: sgClob) s u0 ∧
      MemEqOutside [(sp.toNat - 48, sp.toNat)] s u0 := by
  have h8  : sp + 0xfffffffffffffff8#64 = sp - 8#64  := sg_sp_add_neg sp _ 8  rfl (by omega) (by decide) (by decide)
  have h16 : sp + 0xfffffffffffffff0#64 = sp - 16#64 := sg_sp_add_neg sp _ 16 rfl (by omega) (by decide) (by decide)
  have h24 : sp + 0xffffffffffffffe8#64 = sp - 24#64 := sg_sp_add_neg sp _ 24 rfl (by omega) (by decide) (by decide)
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := sg_sp_add_neg sp _ 32 rfl (by omega) (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := sg_sp_add_neg sp _ 40 rfl (by omega) (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := sg_sp_add_neg sp _ 48 rfl (by omega) (by decide) (by decide)
  have hval : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hneSub : ∀ a b : Nat, 8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab heq => by
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
  have hsub0 : CodeAt signImage 0x253c#64 sbPro0 := hbl_code_sub (lo := 0) (len := 9) (by decide)
  have hobl0 : sbPro0S.res.obligs s := by
    simp only [Result.obligs, sbPro0S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp,
      h8, h16, h24, h32, h40, h48]
    exact ⟨hval 8 (by decide) (by decide) (by decide), hval 16 (by decide) (by decide) (by decide),
      hval 24 (by decide) (by decide) (by decide), hval 32 (by decide) (by decide) (by decide),
      hval 40 (by decide) (by decide) (by decide), hval 48 (by decide) (by decide) (by decide)⟩
  have hst0 : Steps signImage s 9 9 (sbPro0S.res.st.toState s (sbPro0S.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbPro0S hsub0 s hpc hobl0) rfl rfl
  set v0 := sbPro0S.res.st.toState s (sbPro0S.res.pc.eval s) with hv0
  have hregs0 : RegsPreserved (.x2 :: .x27 :: sgClob) s v0 := SymState.regsPreserved sbPro0P s _
  have hmem0 : MemEqOutside [(sp.toNat - 48, sp.toNat)] s v0 := SymState.memEqOutside s _ (by
    intro kv hkv addr had
    have hdisj := had (sp.toNat - 48, sp.toNat) List.mem_cons_self
    simp only [sbPro0S.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48];
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub] at h
       simp only [BitVec.toNat_ofNat] at h; omega))
  have hv0sp : v0.getReg .x2 = sp - 48#64 := by
    simp only [hv0, SymState.toState_getReg, sbPro0S.res, RegFile.get, E.eval, BinOp.eval, hsp, h48]
  have hv0tr : SgTreeRegs v0 l tree targetLeaf :=
    sgTreeRegs_of_pres htr hregs0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv0sk : SkSeedAt v0 skSeed := skSeedAt_of_frame hsk hmem0
    (by intro r hr; simp at hr; subst hr; omega) (by intro r hr; simp at hr; subst hr; omega)
  have hv0dig : isTarget = true → SgDigitsAt v0 l digits := fun ht =>
    sgDigitsAt_of_frame (hdig ht) hl hmem0 (by intro a ha1 ha2 r hr; simp at hr; subst hr; omega)
  have hv0Ra : v0.getMem (sp - 48#64) = s.getReg .x1 := by
    simp only [hv0, SymState.toState_getMem, sbPro0S.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  have hv0S11 : v0.getMem (sp - 40#64) = s.getReg .x27 := by
    simp only [hv0, SymState.toState_getMem, sbPro0S.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  have hv0Leaf : v0.getMem (sp - 32#64) = BitVec.ofNat 64 leaf := by
    simp only [hv0, SymState.toState_getMem, sbPro0S.res, memEval, Addr.eval, E.eval, hsp, ha0, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  have hv0Tgt : v0.getMem (sp - 24#64) = BitVec.ofNat 64 (if isTarget then 1 else 0) := by
    simp only [hv0, SymState.toState_getMem, sbPro0S.res, memEval, Addr.eval, E.eval, hsp, ha1, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  have hv0Ci : v0.getMem (sp - 16#64) = BitVec.ofNat 64 0 := by
    simp only [hv0, SymState.toState_getMem, sbPro0S.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  have hv0Hi : v0.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask [].reverse) := by
    simp only [hv0, SymState.toState_getMem, sbPro0S.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48, ite_true]
    rfl
  cases isTarget
  · refine ⟨v0, 9, by decide, hst0, ?_, hv0sp, ?_, hv0tr, hv0sk, hv0dig, hv0Ra, hv0S11, hv0Leaf, hv0Tgt, hv0Ci, hv0Hi, hregs0, hmem0⟩
    · simp only [hv0, SymState.toState_pc, sbPro0S.res, E.eval, CmpOp.eval, ha1]; decide
    · simp only [hv0, SymState.toState_getReg, sbPro0S.res, RegFile.get, E.eval]; rfl
  · have hv0pc : v0.pc = 0x2560#64 := by
      simp only [hv0, SymState.toState_pc, sbPro0S.res, E.eval, CmpOp.eval, ha1]; decide
    have hsub1 : CodeAt signImage 0x2560#64 sbProS1 := hbl_code_sub (lo := 9) (len := 3) (by decide)
    have hobl1 : sbProS1S.res.obligs v0 := by
      simp only [Result.obligs, sbProS1S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have hst1 : Steps signImage v0 3 3 (sbProS1S.res.st.toState v0 (sbProS1S.res.pc.eval v0)) :=
      Steps.of_eq (symRun_sound sbProS1S hsub1 v0 hv0pc hobl1) rfl rfl
    set v1 := sbProS1S.res.st.toState v0 (sbProS1S.res.pc.eval v0) with hv1
    have hregs1 : RegsPreserved (.x27 :: sgClob) v0 v1 := SymState.regsPreserved sbProS1P v0 _
    have hmem1 : ∀ a, v1.getMem a = v0.getMem a := SymState.memEq_of_nil sbProS1Nil v0 _
    have hv0S1 : v0.getMem 0x1360#64 = BitVec.ofNat 64 s1Idx := by
      rw [hmem0 0x1360#64 (by intro r hr; simp at hr; subst hr; left; rw [show (0x1360#64 : Word).toNat = 0x1360 from rfl]; omega)]
      simpa [ADDR_CTRS] using hs1 rfl
    refine ⟨v1, 12, le_rfl, Steps.of_eq (hst0.trans hst1) rfl rfl,
      by simp only [hv1, SymState.toState_pc, sbProS1S.res, E.eval],
      (hregs1 .x2 (by decide)).trans hv0sp,
      by simp only [hv1, SymState.toState_getReg, sbProS1S.res, RegFile.get, E.eval, hv0S1]; rfl,
      sgTreeRegs_of_pres hv0tr hregs1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨(hmem1 _).trans hv0sk.1, (hmem1 _).trans hv0sk.2⟩,
      fun ht ci hci => ⟨(hv0dig ht ci hci).1, by simp only [MachineState.getByte, hmem1]; exact (hv0dig ht ci hci).2⟩,
      (hmem1 _).trans hv0Ra, (hmem1 _).trans hv0S11, (hmem1 _).trans hv0Leaf,
      (hmem1 _).trans hv0Tgt, (hmem1 _).trans hv0Ci, (hmem1 _).trans hv0Hi,
      hregs0.trans (hregs1.mono (fun _ h => List.mem_cons_of_mem _ h)) (fun _ h => h) (fun _ h => h),
      fun a ha => (hmem1 a).trans (hmem0 a ha)⟩

private theorem sg_hbl_copy_loop (total : Nat) (htot : total ≤ 46) (htotPos : 1 ≤ total) :
    ∀ (k : Nat) (hk : 1 ≤ k) (hkle : k ≤ total) (s : MachineState),
      s.pc = 0x27ac#64 →
      s.getReg .x5  = ADDR_HBUF →
      s.getReg .x6  = ADDR_EBUF + BitVec.ofNat 64 (8 * (total - k)) →
      s.getReg .x7  = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (total - k)) →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * total) →
      ∃ t : MachineState,
        Steps signImage s (5 * k) (5 * k) t ∧
        t.pc = 0x27c0#64 ∧
        t.getReg .x5 = ADDR_HBUF ∧
        t.getReg .x7 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * total) ∧
        (∀ j < total, total - k ≤ j →
          t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * j)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * j))) ∧
        RegsPreserved sgLoopClob s t ∧
        MemEqOutside [(0x1010 + 8 * (total - k), 0x1010 + 8 * total)] s t := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkle s hpc hx5 hx6 hx7 hx29
    set off := total - (k + 1)
    have hsub : CodeAt signImage 0x27ac#64 sbCpStep := hbl_code_sub (lo := 156) (len := 5) (by decide)
    have hobl : sbCpStepS.res.obligs s := by
      simp only [Result.obligs, sbCpStepS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx6, hx7]
      exact ⟨accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF, MEMORY_BYTES]; omega)
              (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega),
        accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF, MEMORY_BYTES]; omega)
              (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF])⟩
    have hst : Steps signImage s 5 5 (sbCpStepS.res.st.toState s (sbCpStepS.res.pc.eval s)) :=
      Steps.of_eq (symRun_sound sbCpStepS hsub s hpc hobl) rfl rfl
    set u := sbCpStepS.res.st.toState s (sbCpStepS.res.pc.eval s) with hu
    have hregs1 : RegsPreserved sgLoopClob s u := SymState.regsPreserved sbCpStepP s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * off, 0x1010 + 8 * (off + 1))] s u := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      have hdisj := had (0x1010 + 8 * off, 0x1010 + 8 * (off + 1)) List.mem_cons_self
      simp only [sbCpStepS.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, hx7]
      exact hne _ _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega))
    have hu_w : u.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * off)) := by
      simp only [hu, SymState.toState_getMem, sbCpStepS.res, memEval, Addr.eval, E.eval, hx6, hx7, BitVec.add_zero, ite_true]
    have hadd6 : ADDR_EBUF + BitVec.ofNat 64 (8 * off) + 8#64 = ADDR_EBUF + BitVec.ofNat 64 (8 * (off + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_EBUF]; omega
    have hadd7 : ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off) + 8#64 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF]; omega
    cases k with
    | zero =>
      have hoff1 : off + 1 = total := by omega
      have hupc : u.pc = 0x27c0#64 := by
        simp only [hu, SymState.toState_pc, sbCpStepS.res, E.eval, CmpOp.eval, BinOp.eval, hx7, hx29, hadd7, hoff1]
        have hlt : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * total)) (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * total)) = false := by
          simp [BitVec.ult]
        simp [hlt]
      refine ⟨u, hst, hupc,
        by simp only [hu, SymState.toState_getReg, sbCpStepS.res, RegFile.get, E.eval, hx5],
        by simp only [hu, SymState.toState_getReg, sbCpStepS.res, RegFile.get, E.eval, BinOp.eval, hx7, hadd7, hoff1],
        fun j hj hjlo => by
          have : j = off := by omega
          subst this; exact hu_w,
        hregs1, by simpa [hoff1] using hmem1⟩
    | succ k' =>
      have hoff1 : off + 1 = total - (k' + 1) := by omega
      have hupc : u.pc = 0x27ac#64 := by
        simp only [hu, SymState.toState_pc, sbCpStepS.res, E.eval, CmpOp.eval, BinOp.eval, hx7, hx29, hadd7]
        have hlt : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + 1))) (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * total)) = true := by
          simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF, decide_eq_true_eq]; omega
        simp [hlt]
      obtain ⟨t, hstR, htpc, ht5, ht7, htCp, hregsR, hmemR⟩ := ih (by omega) (by omega) u hupc
        (by simp only [hu, SymState.toState_getReg, sbCpStepS.res, RegFile.get, E.eval, hx5])
        (by simp only [hu, SymState.toState_getReg, sbCpStepS.res, RegFile.get, E.eval, BinOp.eval, hx6, hadd6, hoff1])
        (by simp only [hu, SymState.toState_getReg, sbCpStepS.res, RegFile.get, E.eval, BinOp.eval, hx7, hadd7, hoff1])
        (by simp only [hu, SymState.toState_getReg, sbCpStepS.res, RegFile.get, E.eval, hx29])
      refine ⟨t, Steps.of_eq (hst.trans hstR) (by omega) (by omega), htpc, ht5, ht7, ?_,
        hregs1.trans hregsR (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj hjlo
        by_cases hjeq : j = off
        · subst hjeq
          have hdisj : ∀ r ∈ [(0x1010 + 8 * (total - (k' + 1)), 0x1010 + 8 * total)],
              (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off)).toNat < r.1 ∨
              r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off)).toNat := by
            intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega
          exact (hmemR _ hdisj).trans hu_w
        · have hdisjE : ∀ r ∈ [(0x1010 + 8 * off, 0x1010 + 8 * (off + 1))],
              (ADDR_EBUF + BitVec.ofNat 64 (8 * j)).toNat < r.1 ∨
              r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (8 * j)).toNat := by
            intro r hr; simp at hr; subst hr; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega
          exact (htCp j hj (by omega)).trans (hmem1 _ hdisjE)
      · intro a ha
        have hdisj := ha (0x1010 + 8 * off, 0x1010 + 8 * total) List.mem_cons_self
        have hR : ∀ r ∈ [(0x1010 + 8 * (total - (k' + 1)), 0x1010 + 8 * total)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; omega
        have h1 : ∀ r ∈ [(0x1010 + 8 * off, 0x1010 + 8 * (off + 1))], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; omega
        exact (hmemR a hR).trans (hmem1 a h1)

private theorem sg_hbl_zpad_loop :
    ∀ (k : Nat) (hk : 1 ≤ k) (hkle : k ≤ 46) (s : MachineState),
      s.pc = 0x27c8#64 →
      s.getReg .x5  = ADDR_HBUF →
      s.getReg .x7  = ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * k) →
      s.getReg .x29 = ADDR_HBUF + 384#64 →
      ∃ t : MachineState,
        Steps signImage s (3 * k) (3 * k) t ∧
        t.pc = 0x27d4#64 ∧
        t.getReg .x5 = ADDR_HBUF ∧
        (∀ j, 46 - k ≤ j → j < 46 → t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * j)) = 0#64) ∧
        RegsPreserved sgLoopClob s t ∧
        MemEqOutside [(0x1000 + (384 - 8 * k), 0x1180)] s t := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkle s hpc hx5 hx7 hx29
    have hsub : CodeAt signImage 0x27c8#64 sbZpStep := hbl_code_sub (lo := 163) (len := 3) (by decide)
    have hobl : sbZpStepS.res.obligs s := by
      simp only [Result.obligs, sbZpStepS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7]
      exact accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF, MEMORY_BYTES]; omega)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega)
    have hst : Steps signImage s 3 3 (sbZpStepS.res.st.toState s (sbZpStepS.res.pc.eval s)) :=
      Steps.of_eq (symRun_sound sbZpStepS hsub s hpc hobl) rfl rfl
    set u := sbZpStepS.res.st.toState s (sbZpStepS.res.pc.eval s) with hu
    have hregs1 : RegsPreserved sgLoopClob s u := SymState.regsPreserved sbZpStepP s _
    have hmem1 : MemEqOutside [(0x1000 + (384 - 8 * (k + 1)), 0x1000 + (384 - 8 * k))] s u := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      have hdisj := had (0x1000 + (384 - 8 * (k + 1)), 0x1000 + (384 - 8 * k)) List.mem_cons_self
      simp only [sbZpStepS.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, hx7]
      exact hne _ _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega))
    have hu_w : u.getMem (ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * (k + 1))) = 0#64 := by
      simp only [hu, SymState.toState_getMem, sbZpStepS.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero, ite_true]
    have hadd7 : ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * (k + 1)) + 8#64 = ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF]; omega
    cases k with
    | zero =>
      have hupc : u.pc = 0x27d4#64 := by
        simp only [hu, SymState.toState_pc, sbZpStepS.res, E.eval, CmpOp.eval, BinOp.eval, hx7, hx29, hadd7]
        have hlt : BitVec.ult (ADDR_HBUF + 384#64) (ADDR_HBUF + 384#64) = false := by simp [BitVec.ult]
        simpa using hlt
      refine ⟨u, hst, hupc,
        by simp only [hu, SymState.toState_getReg, sbZpStepS.res, RegFile.get, E.eval, hx5],
        fun j hj1 hj2 => by
          have : j = 45 := by omega
          subst this; simpa using hu_w,
        hregs1, by simpa using hmem1⟩
    | succ k' =>
      have hupc : u.pc = 0x27c8#64 := by
        simp only [hu, SymState.toState_pc, sbZpStepS.res, E.eval, CmpOp.eval, BinOp.eval, hx7, hx29, hadd7]
        have hlt : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * (k' + 1))) (ADDR_HBUF + 384#64) = true := by
          simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF, decide_eq_true_eq]; omega
        simp [hlt]
      obtain ⟨t, hstR, htpc, ht5, htZp, hregsR, hmemR⟩ := ih (by omega) (by omega) u hupc
        (by simp only [hu, SymState.toState_getReg, sbZpStepS.res, RegFile.get, E.eval, hx5])
        (by simp only [hu, SymState.toState_getReg, sbZpStepS.res, RegFile.get, E.eval, BinOp.eval, hx7, hadd7])
        (by simp only [hu, SymState.toState_getReg, sbZpStepS.res, RegFile.get, E.eval, hx29])
      refine ⟨t, Steps.of_eq (hst.trans hstR) (by omega) (by omega), htpc, ht5, ?_,
        hregs1.trans hregsR (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = 46 - (k' + 2)
        · subst hjeq
          have haddr : 16 + 8 * (46 - (k' + 2)) = 384 - 8 * (k' + 2) := by omega
          rw [haddr]
          have hdisj : ∀ r ∈ [(0x1000 + (384 - 8 * (k' + 1)), 0x1180)],
              (ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * (k' + 2))).toNat < r.1 ∨
              r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 (384 - 8 * (k' + 2))).toNat := by
            intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega
          exact (hmemR _ hdisj).trans hu_w
        · exact htZp j (by omega) hj2
      · intro a ha
        have hdisj := ha (0x1000 + (384 - 8 * (k' + 2)), 0x1180) List.mem_cons_self
        have hR : ∀ r ∈ [(0x1000 + (384 - 8 * (k' + 1)), 0x1180)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; omega
        have h1 : ∀ r ∈ [(0x1000 + (384 - 8 * (k' + 2)), 0x1000 + (384 - 8 * (k' + 1)))], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; omega
        exact (hmemR a hR).trans (hmem1 a h1)

/-! ## 5. Seed Step (`0x256c -> 0x2620`) -/

private theorem sg_hbl_seed_step (skSeed : BitVec 128) (l tree targetLeaf leaf ci : Nat)
    (hl : l < 4) (hleaf : leaf < htN l) (hciLt : ci < htL l)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (cached : BitVec 128) (s : MachineState)
    (hpc : s.pc = 0x256c#64) (hsp : s.getReg .x2 = sp - 48#64)
    (htr : SgTreeRegs s l tree targetLeaf) (hsk : SkSeedAt s skSeed)
    (hmLeaf : s.getMem (sp - 32#64) = BitVec.ofNat 64 leaf)
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 ci)
    (hcache : ci % 2 = 1 → s.getMem ADDR_PRF_CACHE = cached.extractLsb' 0 64 ∧
                           s.getMem (ADDR_PRF_CACHE + 8#64) = cached.extractLsb' 64 64) :
    SimRun signImage s
      (if ci % 2 = 0 then do
        let ans ← HashSpec.query (sgWotsPrfQuery l tree leaf (ci / 2) skSeed)
        pure ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128)
       else pure (cached.zeroExtend 129, cached)) 44
      (fun u2 res c =>
        u2.pc = 0x2620#64 ∧
        u2.getReg .x14 = nodeLo0 res.1 ∧
        u2.getReg .x15 = nodeLo1 res.1 ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        u2.getMem ADDR_PRF_CACHE = res.2.extractLsb' 0 64 ∧
        u2.getMem (ADDR_PRF_CACHE + 8#64) = res.2.extractLsb' 64 64 ∧
        InChain res.1 ∧
        c.cycles ≤ 170 ∧
        RegsPreserved sgLoopClob s u2 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] s u2) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hb := sgLayer_bounds l hl
  have hsp16 : (sp - 48#64) + 16#64 = sp - 32#64 := sg_sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsubChk : CodeAt signImage 0x256c#64 sbChk := hbl_code_sub (lo := 12) (len := 2) (by decide)
  have hoblChk : sbChkS.res.obligs s := by
    simp only [Result.obligs, sbChkS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hsp32]
    exact hvalSub 16 (by decide) (by decide) (by decide)
  have hstChk : Steps signImage s 2 2 (sbChkS.res.st.toState s (sbChkS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbChkS hsubChk s hpc hoblChk) rfl rfl
  set u0 := sbChkS.res.st.toState s (sbChkS.res.pc.eval s) with hu0
  have hregs0 : RegsPreserved sgLoopClob s u0 := SymState.regsPreserved sbChkP s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sbChkNil s _
  have hu0pc : u0.pc = 0x2574#64 := by
    simp only [hu0, SymState.toState_pc, sbChkS.res, E.eval, CmpOp.eval, BinOp.eval, hsp, hsp32, hmCi, htr.2.2.2.1]
    have hcmp : (!BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htL l))) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq]; omega
    simp [hcmp]
  have hu0_5 : u0.getReg .x5 = BitVec.ofNat 64 ci := by
    simp only [hu0, SymState.toState_getReg, sbChkS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsp32, hmCi]
  have hsubPar : CodeAt signImage 0x2574#64 sbPar := hbl_code_sub (lo := 14) (len := 2) (by decide)
  have hstPar : Steps signImage u0 2 2 (sbParS.res.st.toState u0 (sbParS.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound sbParS hsubPar u0 hu0pc trivial) rfl rfl
  set u1 := sbParS.res.st.toState u0 (sbParS.res.pc.eval u0) with hu1
  have hregs1 : RegsPreserved sgLoopClob s u1 :=
    hregs0.trans (SymState.regsPreserved sbParP u0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sbParNil u0 _ a).trans (hmem0 a)
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 ci := by
    simp only [hu1, SymState.toState_getReg, sbParS.res, RegFile.get, E.eval, hu0_5]
  have hu1sp : u1.getReg .x2 = sp - 48#64 := (hregs1 .x2 (by decide)).trans hsp
  have hu1tr : SgTreeRegs u1 l tree targetLeaf :=
    sgTreeRegs_of_pres htr hregs1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hst01 : Steps signImage s 4 4 u1 := Steps.of_eq (hstChk.trans hstPar) rfl rfl
  by_cases hpar : ci % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hu1pc : u1.pc = 0x257c#64 := by
      simp only [hu1, SymState.toState_pc, sbParS.res, E.eval, CmpOp.eval, BinOp.eval, hu0_5]
      have hand : ((BitVec.ofNat 64 ci &&& 1#64) != 0#64) = false := by
        simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : Word).toNat = 1 from rfl,
          show (0#64 : Word).toNat = 0 from rfl, Nat.and_one_is_mod]; omega
      simp [hand]
    have hsubPre : CodeAt signImage 0x257c#64 sbPrfPre := hbl_code_sub (lo := 16) (len := 25) (by decide)
    have hoblPre : sbPrfPreS.res.obligs u1 := by
      simp only [Result.obligs, sbPrfPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1sp, hsp16]
      exact hvalSub 32 (by decide) (by decide) (by decide)
    have hstPre : Steps signImage u1 25 25 (sbPrfPreS.res.st.toState u1 (sbPrfPreS.res.pc.eval u1)) :=
      Steps.of_eq (symRun_sound sbPrfPreS hsubPre u1 hu1pc hoblPre) rfl rfl
    set v0 := sbPrfPreS.res.st.toState u1 (sbPrfPreS.res.pc.eval u1) with hv0
    have hv0pc : v0.pc = 0x25e0#64 := by simp only [hv0, SymState.toState_pc, sbPrfPreS.res, E.eval]
    have hf_ec : fetch signImage v0 = some (.base .ECALL) := hbl_ecall_at (lo := 41) (by decide) hbl_w41 v0 hv0pc
    have hv0_5 : v0.getReg .x5 = 0#64 := by simp only [hv0, SymState.toState_getReg, sbPrfPreS.res, RegFile.get, E.eval]
    have hv0_10 : v0.getReg .x10 = ADDR_HBUF := by simp only [hv0, SymState.toState_getReg, sbPrfPreS.res, RegFile.get, E.eval, ADDR_HBUF]
    have hv0_11 : v0.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hv0, SymState.toState_getReg, sbPrfPreS.res, RegFile.get, E.eval]
    have hv0_12 : v0.getReg .x12 = ADDR_HOUT := by simp only [hv0, SymState.toState_getReg, sbPrfPreS.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid v0 = true :=
      hashArgumentsValid_of v0 ADDR_HBUF ADDR_HOUT 1 hv0_10 hv0_11 hv0_12 (by decide)
        (by decide) (by simp [ADDR_HBUF, MEMORY_BYTES]) (by decide) (by simp [ADDR_HOUT, MEMORY_BYTES])
    have hw0 : ((6#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) ||| ((BitVec.ofNat 64 ci >>> 1) <<< 24) =
        BitVec.ofNat 64 (6 + l * 2 ^ 8 + leaf * 2 ^ 12 + (ci / 2) * 2 ^ 24) := by
      have hsr : BitVec.ofNat 64 ci >>> 1 = BitVec.ofNat 64 (ci / 2) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.shiftRight_eq_div_pow]; omega
      rw [hsr]
      rw [kg_or_shift (by decide) (by decide) (by omega)]
      rw [kg_or_shift (by omega) (by decide) (by omega)]
      rw [kg_or_shift (by omega) (by decide) (by omega)]
    have hq : hashInput v0 = sgWotsPrfQuery l tree leaf (ci / 2) skSeed := by
      rw [hashInput_eq_mkQuery v0 ADDR_HBUF 1 (by decide) hv0_10 hv0_11 (by decide) (by simp [ADDR_HBUF])]
      apply mkQuery_congr; intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hv0, sbPrfPreS.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            ADDR_HBUF, hu1sp, hsp16, hu1tr.1, hu1tr.2.1, hu1_5, hmem1, hmLeaf,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 0) = 0x1000#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 1) = 0x1008#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 4) = 0x1020#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 5) = 0x1028#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 6) = 0x1030#64) from rfl,
            show (0x1000#64 + BitVec.ofNat 64 (8 * 7) = 0x1038#64) from rfl]
         repeat first | rw [if_pos rfl] | rw [if_neg (by decide)])
      · simp only [show (8#64 : Word).toNat % 64 = 8 from rfl,
          show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (24#64 : Word).toNat % 64 = 24 from rfl]
        exact hw0
      · rfl
      · exact hsk.1
      · exact hsk.2
      · rfl
      · rfl
      · rfl
      · rfl
    have hregsPre : RegsPreserved sgLoopClob u1 v0 := SymState.regsPreserved sbPrfPreP u1 _
    have hmemPre : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] u1 v0 :=
      SymState.memEqOutside u1 _ (by
        intro kv hkv addr had
        have hdisj := had (0x1000, 0x1040) List.mem_cons_self
        simp only [sbPrfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
    have hhash := SimRun.of_hash hf_ec hv0_5 hhv hq
    have hrun := (SimRun.steps_then (Steps.of_eq (hst01.trans hstPre) rfl rfl) hhash).bind
      (ideal₂ := fun ans => pure ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128))
      (m₂ := 10)
      (P₂ := fun v1 _ _ u2 res c2 =>
        u2.pc = 0x2620#64 ∧
        u2.getReg .x14 = nodeLo0 res.1 ∧
        u2.getReg .x15 = nodeLo1 res.1 ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        u2.getMem ADDR_PRF_CACHE = res.2.extractLsb' 0 64 ∧
        u2.getMem (ADDR_PRF_CACHE + 8#64) = res.2.extractLsb' 64 64 ∧
        InChain res.1 ∧
        c2.cycles = 10 ∧
        RegsPreserved sgLoopClob v1 u2 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] v1 u2)
      (by
        intro v1 ans c1 ⟨_, ⟨hv1eq, _⟩, _, _⟩ _
        subst hv1eq
        have hv1pc : (writeHash v0 ans).pc = 0x25e4#64 := by change v0.pc + 4#64 = _; rw [hv0pc]; rfl
        have hv1_12 : (writeHash v0 ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg, hv0_12]
        have hsubPost : CodeAt signImage 0x25e4#64 sbPrfPost := hbl_code_sub (lo := 42) (len := 10) (by decide)
        have hoblPost : sbPrfPostS.res.obligs (writeHash v0 ans) := by
          simp only [Result.obligs, sbPrfPostS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv1_12, ADDR_HOUT]
          exact ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
            accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
            accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
            accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
        have hstPost : Steps signImage (writeHash v0 ans) 10 10 (sbPrfPostS.res.toState (writeHash v0 ans)) :=
          Steps.of_eq (symRun_sound sbPrfPostS hsubPost (writeHash v0 ans) hv1pc hoblPost) rfl rfl
        refine (SimRun.of_steps_val ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128) hstPost).conseq (by decide) ?_
        rintro u2 y c2 ⟨rfl, rfl, rfl⟩ _
        have hwh := writeHash_getMem_eq v0 ans; rw [hv0_12] at hwh
        have hsr := seedNode_regs (ans.extractLsb' 0 128)
        have hex := extract256_lo_words ans
        refine ⟨by simp only [Result.toState, SymState.toState_pc, sbPrfPostS.res, E.eval],
          by simp only [Result.toState, SymState.toState_getReg, sbPrfPostS.res, RegFile.get, E.eval, hv1_12, hwh.1, hsr.1, hex.1],
          by simp only [Result.toState, SymState.toState_getReg, sbPrfPostS.res, RegFile.get, E.eval, BinOp.eval, hv1_12, hwh.2.1, hsr.2.1, hex.2.1],
          by simp only [Result.toState, SymState.toState_getReg, sbPrfPostS.res, RegFile.get, E.eval, hsr.2.2],
          ?_, ?_, inChain_zeroExtend128 _, rfl, SymState.regsPreserved sbPrfPostP _ _,
          SymState.memEqOutside _ _ (by
            intro kv hkv addr had
            have hdisj := had (0x1800, 0x1810) (by simp)
            simp only [sbPrfPostS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl <;>
              (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))⟩
        · simp only [Result.toState, SymState.toState_getMem, sbPrfPostS.res, memEval, Addr.eval, E.eval, BinOp.eval, hv1_12, ADDR_PRF_CACHE]
          rw [if_neg (by decide), ite_true, hwh.2.2.1, hex.2.2.1]
        · simp only [Result.toState, SymState.toState_getMem, sbPrfPostS.res, memEval, Addr.eval, E.eval, BinOp.eval, hv1_12, ADDR_PRF_CACHE,
            show (0x1800#64 + 8#64 = 0x1808#64) from rfl, ite_true, hwh.2.2.2, hex.2.2.2])
    refine hrun.conseq (by decide) ?_
    rintro u2 res c ⟨v1, ans, c1, c2, ⟨c0, ⟨hv1eq, hc0eq⟩, _, hc1eq⟩, _, ⟨hpc2, h14, h15, h16, hc0m, hc8m, hdom, hc2eq, hregsPost, hmemPost⟩, _, hceq⟩ _
    subst hv1eq hc0eq hc1eq hceq
    refine ⟨hpc2, h14, h15, h16, hc0m, hc8m, hdom,
      by have hbq : (sgWotsPrfQuery l tree leaf (ci / 2) skSeed).blocks = 1 := rfl
         simp only [ExecCost.add, hc2eq, hbq, ORACLE_QUERY_RISCV_CYCLES]; omega,
      (hregs1.trans hregsPre (fun _ h => h) (fun _ h => h)).trans
        ((writeHash_regsPreserved sgLoopClob v0 ans).trans hregsPost (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h),
      fun a ha => ?_⟩
    have hdisj := ha (0x1200, 0x1220) (by simp)
    have hwne : (writeHash v0 ans).getMem a = v0.getMem a :=
      writeHash_getMem_ne v0 ans a
        (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
        (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
        (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
        (by rw [hv0_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
    exact (hmemPost a ha).trans (hwne.trans ((hmemPre a ha).trans (hmem1 a)))
  · simp only [hpar, ↓reduceIte]
    have hodd : ci % 2 = 1 := by omega
    have hu1pc : u1.pc = 0x260c#64 := by
      simp only [hu1, SymState.toState_pc, sbParS.res, E.eval, CmpOp.eval, BinOp.eval, hu0_5]
      have hand : ((BitVec.ofNat 64 ci &&& 1#64) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq
        have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : Word).toNat = 1 from rfl,
          show (0#64 : Word).toNat = 0 from rfl, Nat.and_one_is_mod] at h; omega
      simp [hand]
    have hsubC : CodeAt signImage 0x260c#64 sbCached := hbl_code_sub (lo := 52) (len := 5) (by decide)
    have hstC : Steps signImage u1 5 5 (sbCachedS.res.toState u1) :=
      Steps.of_eq (symRun_sound sbCachedS hsubC u1 hu1pc trivial) rfl rfl
    refine (SimRun.of_steps_val (cached.zeroExtend 129, cached) (Steps.of_eq (hst01.trans hstC) rfl rfl)).conseq (by decide) ?_
    rintro u2 res c ⟨rfl, rfl, rfl⟩ _
    have hsr := seedNode_regs cached
    have hca := hcache hodd
    have hmemC : ∀ a, (sbCachedS.res.toState u1).getMem a = u1.getMem a :=
      SymState.memEq_of_nil sbCachedNil u1 (sbCachedS.res.pc.eval u1)
    refine ⟨by simp only [Result.toState, SymState.toState_pc, sbCachedS.res, E.eval],
      by simp only [Result.toState, SymState.toState_getReg, sbCachedS.res, RegFile.get, E.eval,
           show (0x1800#64 : Word) = ADDR_PRF_CACHE from rfl]; rw [hmem1, hca.1, hsr.1],
      by simp only [Result.toState, SymState.toState_getReg, sbCachedS.res, RegFile.get, E.eval,
           show (0x1808#64 : Word) = ADDR_PRF_CACHE + 8#64 from rfl]; rw [hmem1, hca.2, hsr.2.1],
      by simp only [Result.toState, SymState.toState_getReg, sbCachedS.res, RegFile.get, E.eval, hsr.2.2],
      (hmemC _).trans ((hmem1 _).trans hca.1),
      (hmemC _).trans ((hmem1 _).trans hca.2),
      inChain_zeroExtend128 cached,
      by decide,
      hregs1.trans (SymState.regsPreserved sbCachedP u1 _) (fun _ h => h) (fun _ h => h),
      fun a _ => (hmemC a).trans (hmem1 a)⟩

/-! ## 6. Chain-Slot, Endpoint-Store, and Next-Index Helpers -/

private theorem sg_hbl_chain_slot (l tree targetLeaf s1Idx ci : Nat) (hl : l < 4)
    (hs1Lt : s1Idx < htL l) (hciLt : ci < htL l)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x267c#64)
    (hsp : s.getReg .x2 = sp - 48#64) (htr : SgTreeRegs s l tree targetLeaf)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 s1Idx)
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 ci) :
    ∃ t : MachineState, ∃ k ≤ 6,
      Steps signImage s k k t ∧
      t.pc = 0x26a0#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (sgChainSlot l s1Idx ci) ∧
      t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x15 = s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x16 ∧
      RegsPreserved sgLoopClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hb := sgLayer_bounds l hl
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hval16 : accessValid (sp - 16#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hsub0 : CodeAt signImage 0x267c#64 sbCs0 := hbl_code_sub (lo := 80) (len := 2) (by decide)
  have hobl0 : sbCs0S.res.obligs s := by
    simp only [Result.obligs, sbCs0S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hsp32]; exact hval16
  have hst0 : Steps signImage s 2 2 (sbCs0S.res.st.toState s (sbCs0S.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbCs0S hsub0 s hpc hobl0) rfl rfl
  set u0 := sbCs0S.res.st.toState s (sbCs0S.res.pc.eval s) with hu0
  have hregs0 : RegsPreserved sgLoopClob s u0 := SymState.regsPreserved sbCs0P s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sbCs0Nil s _
  have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 ci := by
    simp only [hu0, SymState.toState_getReg, sbCs0S.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsp32, hmCi]
  have hu0_14 : u0.getReg .x14 = s.getReg .x14 := by simp only [hu0, SymState.toState_getReg, sbCs0S.res, RegFile.get, E.eval]
  have hu0_15 : u0.getReg .x15 = s.getReg .x15 := by simp only [hu0, SymState.toState_getReg, sbCs0S.res, RegFile.get, E.eval]
  have hu0_16 : u0.getReg .x16 = s.getReg .x16 := by simp only [hu0, SymState.toState_getReg, sbCs0S.res, RegFile.get, E.eval]
  by_cases heq : ci = s1Idx
  · have hu0pc : u0.pc = 0x269c#64 := by
      simp only [hu0, SymState.toState_pc, sbCs0S.res, E.eval, CmpOp.eval, Addr.eval, BinOp.eval, hsp, hsp32, hmCi, hs11, heq, beq_self_eq_true, ↓reduceIte]
    have hsubE : CodeAt signImage 0x269c#64 sbCsEq := hbl_code_sub (lo := 88) (len := 1) (by decide)
    have hstE : Steps signImage u0 1 1 (sbCsEqS.res.st.toState u0 (sbCsEqS.res.pc.eval u0)) :=
      Steps.of_eq (symRun_sound sbCsEqS hsubE u0 hu0pc trivial) rfl rfl
    set u1 := sbCsEqS.res.st.toState u0 (sbCsEqS.res.pc.eval u0) with hu1
    refine ⟨u1, 3, by decide, Steps.of_eq (hst0.trans hstE) rfl rfl,
      by simp only [hu1, SymState.toState_pc, sbCsEqS.res, E.eval],
      by simp only [hu1, SymState.toState_getReg, sbCsEqS.res, RegFile.get, E.eval,
           (hregs0 .x8 (by decide)).trans htr.1, sgChainSlot, heq, ↓reduceIte],
      by simp only [hu1, SymState.toState_getReg, sbCsEqS.res, RegFile.get, E.eval, hu0_14],
      by simp only [hu1, SymState.toState_getReg, sbCsEqS.res, RegFile.get, E.eval, hu0_15],
      by simp only [hu1, SymState.toState_getReg, sbCsEqS.res, RegFile.get, E.eval, hu0_16],
      hregs0.trans (SymState.regsPreserved sbCsEqP u0 _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil sbCsEqNil u0 _ a).trans (hmem0 a)⟩
  · have hneB : (BitVec.ofNat 64 ci == BitVec.ofNat 64 s1Idx) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hu0pc : u0.pc = 0x2684#64 := by
      simp only [hu0, SymState.toState_pc, sbCs0S.res, E.eval, CmpOp.eval, Addr.eval, BinOp.eval, hsp, hsp32, hmCi, hs11, hneB, Bool.false_eq_true, ↓reduceIte]
    have hsub1 : CodeAt signImage 0x2684#64 sbCs1 := hbl_code_sub (lo := 82) (len := 1) (by decide)
    have hst1 : Steps signImage u0 1 1 (sbCs1S.res.st.toState u0 (sbCs1S.res.pc.eval u0)) :=
      Steps.of_eq (symRun_sound sbCs1S hsub1 u0 hu0pc trivial) rfl rfl
    set u1 := sbCs1S.res.st.toState u0 (sbCs1S.res.pc.eval u0) with hu1
    have hregs1 : RegsPreserved sgLoopClob s u1 := hregs0.trans (SymState.regsPreserved sbCs1P u0 _) (fun _ h => h) (fun _ h => h)
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sbCs1Nil u0 _ a).trans (hmem0 a)
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 ci := by simp only [hu1, SymState.toState_getReg, sbCs1S.res, RegFile.get, E.eval, hu0_7]
    have hu1_22 : u1.getReg .x22 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l) := (hregs1 .x22 (by decide)).trans htr.2.2.2.2.2.2.1
    have hu1_14 : u1.getReg .x14 = s.getReg .x14 := by simp only [hu1, SymState.toState_getReg, sbCs1S.res, RegFile.get, E.eval, hu0_14]
    have hu1_15 : u1.getReg .x15 = s.getReg .x15 := by simp only [hu1, SymState.toState_getReg, sbCs1S.res, RegFile.get, E.eval, hu0_15]
    have hu1_16 : u1.getReg .x16 = s.getReg .x16 := by simp only [hu1, SymState.toState_getReg, sbCs1S.res, RegFile.get, E.eval, hu0_16]
    by_cases hlt : ci < s1Idx
    · have hu1pc : u1.pc = 0x2694#64 := by
        simp only [hu1, SymState.toState_pc, sbCs1S.res, E.eval, CmpOp.eval, hu0_7, (hregs0 .x27 (by decide)).trans hs11]
        have hltB : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 s1Idx) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
        simp [hltB]
      have hsubL : CodeAt signImage 0x2694#64 sbCsLt := hbl_code_sub (lo := 86) (len := 2) (by decide)
      have hstL : Steps signImage u1 2 2 (sbCsLtS.res.st.toState u1 (sbCsLtS.res.pc.eval u1)) :=
        Steps.of_eq (symRun_sound sbCsLtS hsubL u1 hu1pc trivial) rfl rfl
      set u2 := sbCsLtS.res.st.toState u1 (sbCsLtS.res.pc.eval u1) with hu2
      refine ⟨u2, 5, by decide, Steps.of_eq ((hst0.trans hst1).trans hstL) rfl rfl,
        by simp only [hu2, SymState.toState_pc, sbCsLtS.res, E.eval],
        by simp only [hu2, SymState.toState_getReg, sbCsLtS.res, RegFile.get, E.eval, BinOp.eval, hu1_22, hu1_7,
             sgChainSlot, heq, hlt, ↓reduceIte]; exact bv_ofNat_add _ _,
        by simp only [hu2, SymState.toState_getReg, sbCsLtS.res, RegFile.get, E.eval, hu1_14],
        by simp only [hu2, SymState.toState_getReg, sbCsLtS.res, RegFile.get, E.eval, hu1_15],
        by simp only [hu2, SymState.toState_getReg, sbCsLtS.res, RegFile.get, E.eval, hu1_16],
        hregs1.trans (SymState.regsPreserved sbCsLtP u1 _) (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil sbCsLtNil u1 _ a).trans (hmem1 a)⟩
    · have hu1pc : u1.pc = 0x2688#64 := by
        simp only [hu1, SymState.toState_pc, sbCs1S.res, E.eval, CmpOp.eval, hu0_7, (hregs0 .x27 (by decide)).trans hs11]
        have hltB : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 s1Idx) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
        simp [hltB]
      have hsubG : CodeAt signImage 0x2688#64 sbCsGt := hbl_code_sub (lo := 83) (len := 3) (by decide)
      have hstG : Steps signImage u1 3 3 (sbCsGtS.res.st.toState u1 (sbCsGtS.res.pc.eval u1)) :=
        Steps.of_eq (symRun_sound sbCsGtS hsubG u1 hu1pc trivial) rfl rfl
      set u2 := sbCsGtS.res.st.toState u1 (sbCsGtS.res.pc.eval u1) with hu2
      have hgtEq : BitVec.ofNat 64 (NARR_HT_OTH_BASE l) + BitVec.ofNat 64 ci + 0xffffffffffffffff#64 =
          BitVec.ofNat 64 (NARR_HT_OTH_BASE l + ci - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      refine ⟨u2, 6, le_rfl, Steps.of_eq ((hst0.trans hst1).trans hstG) rfl rfl,
        by simp only [hu2, SymState.toState_pc, sbCsGtS.res, E.eval],
        by simp only [hu2, SymState.toState_getReg, sbCsGtS.res, RegFile.get, E.eval, BinOp.eval, hu1_22, hu1_7,
             sgChainSlot, heq, hlt, ↓reduceIte]; exact hgtEq,
        by simp only [hu2, SymState.toState_getReg, sbCsGtS.res, RegFile.get, E.eval, hu1_14],
        by simp only [hu2, SymState.toState_getReg, sbCsGtS.res, RegFile.get, E.eval, hu1_15],
        by simp only [hu2, SymState.toState_getReg, sbCsGtS.res, RegFile.get, E.eval, hu1_16],
        hregs1.trans (SymState.regsPreserved sbCsGtP u1 _) (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil sbCsGtNil u1 _ a).trans (hmem1 a)⟩

private theorem sg_hbl_next_only (ci : Nat) (hciLt : ci < 23)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x2738#64) (hsp : s.getReg .x2 = sp - 48#64)
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 ci) :
    ∃ t : MachineState,
      Steps signImage s 4 4 t ∧
      t.pc = 0x256c#64 ∧
      t.getReg .x2 = sp - 48#64 ∧
      t.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
      RegsPreserved sgLoopClob s t ∧
      MemEqOutside [(sp.toNat - 16, sp.toNat - 8)] s t := by
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hval16 : accessValid (sp - 16#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hsub : CodeAt signImage 0x2738#64 sbNext := hbl_code_sub (lo := 127) (len := 4) (by decide)
  have hobl : sbNextS.res.obligs s := by
    simp only [Result.obligs, sbNextS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hsp32]; exact hval16
  have hst : Steps signImage s 4 4 (sbNextS.res.st.toState s (sbNextS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbNextS hsub s hpc hobl) rfl rfl
  set t := sbNextS.res.st.toState s (sbNextS.res.pc.eval s) with ht
  have hregs : RegsPreserved sgLoopClob s t := SymState.regsPreserved sbNextP s _
  have hmem : MemEqOutside [(sp.toNat - 16, sp.toNat - 8)] s t := SymState.memEqOutside s _ (by
    intro kv hkv addr had
    have hd := had (sp.toNat - 16, sp.toNat - 8) List.mem_cons_self
    simp only [sbNextS.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval, E.eval, hsp, hsp32]
    intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h; omega)
  refine ⟨t, hst, by simp only [ht, SymState.toState_pc, sbNextS.res, E.eval],
    (hregs .x2 (by decide)).trans hsp, ?_, hregs, hmem⟩
  simp only [ht, SymState.toState_getMem, sbNextS.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, hsp32, hmCi, ite_true]
  exact bv_ofNat_add ci 1

private theorem sg_hbl_ep_store (ci : Nat) (hciLt : ci < 23)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (top : Node) (epsRev : List Node) (hlen : epsRev.length = ci) (u5 : MachineState)
    (hu5pc : u5.pc = 0x270c#64) (hu5sp : u5.getReg .x2 = sp - 48#64)
    (hu5_14 : u5.getReg .x14 = nodeLo0 top) (hu5_15 : u5.getReg .x15 = nodeLo1 top)
    (hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit top))
    (hu5Ci : u5.getMem (sp - 16#64) = BitVec.ofNat 64 ci)
    (hu5Hi : u5.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse))
    (hu5Ebuf : EbufAt u5 epsRev.reverse) :
    ∃ u6 : MachineState,
      Steps signImage u5 15 15 u6 ∧
      u6.pc = 0x256c#64 ∧
      u6.getReg .x2 = sp - 48#64 ∧
      u6.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
      u6.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) ∧
      EbufAt u6 (top :: epsRev).reverse ∧
      RegsPreserved sgLoopClob u5 u6 ∧
      MemEqOutside [(0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] u5 u6 := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hsp40 : (sp - 48#64) + 40#64 = sp - 8#64 := sg_sp_sub48_add_off sp 40 8 (by omega) (by decide) (by decide)
  have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have heb0 : (BitVec.ofNat 64 ci <<< 4) + 0x1400#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ADDR_EBUF]; omega
  have heb8 : (BitVec.ofNat 64 ci <<< 4) + 0x1408#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ADDR_EBUF]; omega
  have hebNe : ∀ a b : Nat, a < 400 → b < 400 → a ≠ b →
      ADDR_EBUF + BitVec.ofNat 64 a ≠ ADDR_EBUF + BitVec.ofNat 64 b := fun a b ha hb hab =>
    hne _ _ (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega)
  -- Block 1: sbEpSt (8 insns, 0x270c -> 0x272c)
  have hsub1 : CodeAt signImage 0x270c#64 sbEpSt := hbl_code_sub (lo := 116) (len := 8) (by decide)
  have hobl1 : sbEpStS.res.obligs u5 := by
    simp only [Result.obligs, sbEpStS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu5sp, hsp32, hu5Ci, show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8]
    exact ⟨accessValid_of_nat _ 8 (by simp [ADDR_EBUF, MEMORY_BYTES]; omega) (by simp [ADDR_EBUF]; omega),
      accessValid_of_nat _ 8 (by simp [ADDR_EBUF, MEMORY_BYTES]; omega) (by simp [ADDR_EBUF]; omega),
      hvalSub 16 (by decide) (by decide) (by decide)⟩
  have hst1 : Steps signImage u5 8 8 (sbEpStS.res.st.toState u5 (sbEpStS.res.pc.eval u5)) :=
    Steps.of_eq (symRun_sound sbEpStS hsub1 u5 hu5pc hobl1) rfl rfl
  set u5b := sbEpStS.res.st.toState u5 (sbEpStS.res.pc.eval u5) with hu5b
  have hu5bpc : u5b.pc = 0x272c#64 := by simp only [hu5b, SymState.toState_pc, sbEpStS.res, E.eval]
  have hregs1 : RegsPreserved sgLoopClob u5 u5b := SymState.regsPreserved sbEpStP u5 _
  have hu5bsp : u5b.getReg .x2 = sp - 48#64 := (hregs1 .x2 (by decide)).trans hu5sp
  have hu5b_7 : u5b.getReg .x7 = BitVec.ofNat 64 (nodeHiBit top) <<< ci := by
    simp only [hu5b, SymState.toState_getReg, sbEpStS.res, RegFile.get, E.eval, BinOp.eval, hu5sp, hsp32, hu5Ci, hu5_16]
    rw [show (BitVec.ofNat 64 ci).toNat % 64 = ci by rw [bv_ofNat_toNat_of_lt (by omega)]; omega]
  have hmem1 : MemEqOutside [(0x1400, 0x1580)] u5 u5b := SymState.memEqOutside u5 _ (by
    intro kv hkv addr had
    have hdE := had (0x1400, 0x1580) List.mem_cons_self
    simp only [sbEpStS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, hu5sp, hsp32, hu5Ci,
         show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8];
       exact hne _ _ (by simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat,
         show (0x1400#64 : Word).toNat = 0x1400 from rfl]; omega)))
  have hdisj_eb : ∀ k, 8 ≤ k → k ≤ 48 → ∀ r ∈ [(0x1400, 0x1580)],
      (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
    intro k hk1 hk2 r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hu5bCi : u5b.getMem (sp - 16#64) = BitVec.ofNat 64 ci := (hmem1 _ (hdisj_eb 16 (by decide) (by decide))).trans hu5Ci
  have hu5bHi : u5b.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) :=
    (hmem1 _ (hdisj_eb 8 (by decide) (by decide))).trans hu5Hi
  -- Block 2: sbEpHi (3 insns, 0x272c -> 0x2738)
  have hsub2 : CodeAt signImage 0x272c#64 sbEpHi := hbl_code_sub (lo := 124) (len := 3) (by decide)
  have hobl2 : sbEpHiS.res.obligs u5b := by
    simp only [Result.obligs, sbEpHiS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5bsp, hsp40]
    exact hvalSub 8 (by decide) (by decide) (by decide)
  have hst2 : Steps signImage u5b 3 3 (sbEpHiS.res.st.toState u5b (sbEpHiS.res.pc.eval u5b)) :=
    Steps.of_eq (symRun_sound sbEpHiS hsub2 u5b hu5bpc hobl2) rfl rfl
  set u5c := sbEpHiS.res.st.toState u5b (sbEpHiS.res.pc.eval u5b) with hu5c
  have hu5cpc : u5c.pc = 0x2738#64 := by simp only [hu5c, SymState.toState_pc, sbEpHiS.res, E.eval]
  have hregs2 : RegsPreserved sgLoopClob u5b u5c := SymState.regsPreserved sbEpHiP u5b _
  have hu5csp : u5c.getReg .x2 = sp - 48#64 := (hregs2 .x2 (by decide)).trans hu5bsp
  have hmem2 : MemEqOutside [(sp.toNat - 8, sp.toNat)] u5b u5c := SymState.memEqOutside u5b _ (by
    intro kv hkv addr had
    have hd := had (sp.toNat - 8, sp.toNat) List.mem_cons_self
    simp only [sbEpHiS.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval, E.eval, hu5bsp, hsp40]
    exact hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega))
  have hu5cCi : u5c.getMem (sp - 16#64) = BitVec.ofNat 64 ci :=
    (hmem2 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)).trans hu5bCi
  have hu5cHi : u5c.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) := by
    rw [List.reverse_cons, kgNodesHiMask_append, List.length_reverse, hlen]
    simp only [hu5c, SymState.toState_getMem, sbEpHiS.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu5bsp, hsp40, hu5b_7, hu5bHi, ite_true]
    have hltM : kgNodesHiMask epsRev.reverse < 2 ^ ci := by
      have := kgNodesHiMask_lt epsRev.reverse; rw [List.length_reverse, hlen] at this; exact this
    have hhb : nodeHiBit top < 2 := by unfold nodeHiBit; split_ifs <;> omega
    exact kg_or_shift hltM (by omega) (by have : 2 ^ (64 - ci) ≥ 2 := Nat.le_self_pow (by omega) 2; omega)
  -- Block 3: sbNext (4 insns, 0x2738 -> 0x256c)
  obtain ⟨u6, hst3, hu6pc, hu6sp, hu6Ci, hregs3, hmem3⟩ :=
    sg_hbl_next_only ci hciLt sp hspLo hspHi hspAl u5c hu5cpc hu5csp hu5cCi
  refine ⟨u6, Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, hu6pc, hu6sp, hu6Ci, ?_, ?_,
    (hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)).trans hregs3 (fun _ h => h) (fun _ h => h), ?_⟩
  · rw [hmem3 _ (by intro r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), hu5cHi]
  · intro j hj
    rw [List.reverse_cons, List.length_append, List.length_singleton, List.length_reverse, hlen] at hj
    have hkeep23 : ∀ off : Nat, off = 0 ∨ off = 8 →
        u6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) =
        u5b.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) := fun off hoff => by
      rw [hmem3 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega),
        hmem2 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega)]
    by_cases hjc : j = ci
    · subst hjc
      have hgd : (top :: epsRev).reverse.getD j 0 = top := by
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]),
          List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero]; rfl
      rw [hgd]; refine ⟨?_, ?_⟩
      · rw [show (16 * j) = 16 * j + 0 by omega, hkeep23 0 (Or.inl rfl)]
        simp only [hu5b, SymState.toState_getMem, sbEpStS.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5sp, hsp32, hu5Ci, hu5_14, show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8, Nat.add_zero]
        rw [if_neg (hebNe (16 * j) (16 * j + 8) (by omega) (by omega) (by omega)), ite_true]
      · rw [hkeep23 8 (Or.inr rfl)]
        simp only [hu5b, SymState.toState_getMem, sbEpStS.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5sp, hsp32, hu5Ci, hu5_15, show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8, ite_true]
    · have hjlt : j < epsRev.reverse.length := by rw [List.length_reverse, hlen]; omega
      have hgd : (top :: epsRev).reverse.getD j 0 = epsRev.reverse.getD j 0 := by
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
      rw [hgd]
      have hkeepE : ∀ off : Nat, off = 0 ∨ off = 8 →
          u6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) =
          u5.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) := fun off hoff => by
        rw [hkeep23 off hoff]
        simp only [hu5b, SymState.toState_getMem, sbEpStS.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5sp, hsp32, hu5Ci, show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8]
        rw [if_neg (hebNe (16 * j + off) (16 * ci + 8) (by omega) (by omega) (by omega)),
          if_neg (hebNe (16 * j + off) (16 * ci) (by omega) (by omega) (by omega))]
      exact ⟨(hkeepE 0 (Or.inl rfl)).trans (hu5Ebuf j hjlt).1, (hkeepE 8 (Or.inr rfl)).trans (hu5Ebuf j hjlt).2⟩
  · intro a ha
    have hE : ∀ r ∈ [(0x1400, 0x1580)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; exact ha _ (by simp)
    have hS := ha (sp.toNat - 16, sp.toNat) (by simp)
    have h2 : ∀ r ∈ [(sp.toNat - 8, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; omega
    have h3 : ∀ r ∈ [(sp.toNat - 16, sp.toNat - 8)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; omega
    exact (hmem3 a h3).trans ((hmem2 a h2).trans (hmem1 a hE))

/-! ## 7. Chain Step (`0x2620 -> 0x256c`) & Full WOTS+C Chain Loop -/

private theorem sg_w0_eq (l leaf ci : Nat) (hl : l < 4) (hleaf : leaf < htN l) (hciLt : ci < htL l) :
    ((7#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) ||| (BitVec.ofNat 64 ci <<< 24) =
    BitVec.ofNat 64 (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) := by
  have hb := sgLayer_bounds l hl
  rw [kg_or_shift (by decide) (by decide) (by omega)]
  rw [kg_or_shift (by omega) (by decide) (by omega)]
  rw [kg_or_shift (by omega) (by decide) (by omega)]

private theorem sg_mx_eq (l ci : Nat) (hl : l < 4) (hciLt : ci < htL l) :
    BitVec.ofNat 64 (htWLo l) + (if BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l)) then 1#64 else 0#64) +
      0xffffffffffffffff#64 = BitVec.ofNat 64 (sgChainSteps l ci) := by
  have hb := sgLayer_bounds l hl
  have hcmp : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l)) = decide (ci < htLHi l) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ci < 2 ^ 64), Nat.mod_eq_of_lt (by omega : htLHi l < 2 ^ 64)]
  rw [hcmp]; unfold sgChainSteps
  by_cases hlt : ci < htLHi l
  · simp only [hlt, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

private theorem sg_hbl_chain_hdr (l tree targetLeaf leaf ci : Nat)
    (hl : l < 4) (hleaf : leaf < htN l) (hciLt : ci < htL l) (isTarget : Bool)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x2620#64) (hsp : s.getReg .x2 = sp - 48#64)
    (htr : SgTreeRegs s l tree targetLeaf)
    (hmLeaf : s.getMem (sp - 32#64) = BitVec.ofNat 64 leaf)
    (hmTgt : s.getMem (sp - 24#64) = BitVec.ofNat 64 (if isTarget then 1 else 0))
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 ci) :
    ∃ u : MachineState,
      Steps signImage s 16 16 u ∧
      u.pc = (if isTarget then 0x2660#64 else 0x2700#64) ∧
      u.getReg .x5 = BitVec.ofNat 64 ci ∧
      u.getReg .x7 = BitVec.ofNat 64 (sgChainSteps l ci) ∧
      u.getReg .x10 = BitVec.ofNat 64 (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) ∧
      u.getReg .x11 = BitVec.ofNat 64 tree ∧
      u.getReg .x14 = s.getReg .x14 ∧
      u.getReg .x15 = s.getReg .x15 ∧
      u.getReg .x16 = s.getReg .x16 ∧
      u.getReg .x17 = 1#64 ∧
      RegsPreserved sgLoopClob s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have hsp16 : (sp - 48#64) + 16#64 = sp - 32#64 := sg_sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)
  have hsp24 : (sp - 48#64) + 24#64 = sp - 24#64 := sg_sp_sub48_add_off sp 24 24 (by omega) (by decide) (by decide)
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsub : CodeAt signImage 0x2620#64 sbChHdr := hbl_code_sub (lo := 57) (len := 16) (by decide)
  have hobl : sbChHdrS.res.obligs s := by
    simp only [Result.obligs, sbChHdrS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hsp16, hsp24, hsp32]
    exact ⟨hvalSub 24 (by decide) (by decide) (by decide), hvalSub 32 (by decide) (by decide) (by decide),
      hvalSub 16 (by decide) (by decide) (by decide)⟩
  have hst : Steps signImage s 16 16 (sbChHdrS.res.st.toState s (sbChHdrS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbChHdrS hsub s hpc hobl) rfl rfl
  set u := sbChHdrS.res.st.toState s (sbChHdrS.res.pc.eval s) with hu
  refine ⟨u, hst, ?_,
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval, BinOp.eval, hsp, hsp32, hmCi],
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval, BinOp.eval, hsp, hsp32, hmCi,
         htr.2.2.2.2.1, htr.2.2.2.2.2.1]; exact sg_mx_eq l ci hl hciLt,
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval, BinOp.eval, hsp, hsp16, hsp32,
         hmLeaf, hmCi, htr.1, show (8#64 : Word).toNat % 64 = 8 from rfl,
         show (12#64 : Word).toNat % 64 = 12 from rfl, show (24#64 : Word).toNat % 64 = 24 from rfl]
       exact sg_w0_eq l leaf ci hl hleaf hciLt,
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval, htr.2.1],
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval],
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval],
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval],
    by simp only [hu, SymState.toState_getReg, sbChHdrS.res, RegFile.get, E.eval],
    SymState.regsPreserved sbChHdrP s _, SymState.memEq_of_nil sbChHdrNil s _⟩
  cases isTarget
  · simp only [hu, SymState.toState_pc, sbChHdrS.res, E.eval, CmpOp.eval, BinOp.eval, hsp, hsp24, hmTgt]; decide
  · simp only [hu, SymState.toState_pc, sbChHdrS.res, E.eval, CmpOp.eval, BinOp.eval, hsp, hsp24, hmTgt]; decide

private theorem sg_hbl_chain_nontgt (l tree targetLeaf leaf ci : Nat)
    (hl : l < 4) (hleaf : leaf < htN l) (hciLt : ci < htL l) (nd : Node) (epsRev : List Node)
    (hlen : epsRev.length = ci)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x2700#64) (hsp : s.getReg .x2 = sp - 48#64)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (sgChainSteps l ci))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (h14 : s.getReg .x14 = nodeLo0 nd) (h15 : s.getReg .x15 = nodeLo1 nd)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) (h17 : s.getReg .x17 = 1#64)
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 ci)
    (hmHi : s.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse))
    (hEbuf : EbufAt s epsRev.reverse) :
    SimRun signImage s
      (chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 0 (sgChainSteps l ci) nd)
      (40 + 28 * sgChainSteps l ci)
      (fun u6 top c =>
        u6.pc = 0x256c#64 ∧
        u6.getReg .x2 = sp - 48#64 ∧
        u6.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
        u6.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) ∧
        EbufAt u6 (top :: epsRev).reverse ∧
        c.cycles ≤ 40 + (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci ∧
        RegsPreserved sgLoopClob s u6 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] s u6) := by
  have hb := sgLayer_bounds l hl
  have hmxLt : sgChainSteps l ci < 256 := by unfold sgChainSteps; split_ifs <;> omega
  have hsubNT : CodeAt signImage 0x2700#64 sbNonTgt := hbl_code_sub (lo := 113) (len := 2) (by decide)
  have hstNT : Steps signImage s 2 2 (sbNonTgtS.res.st.toState s (sbNonTgtS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbNonTgtS hsubNT s hpc trivial) rfl rfl
  set u0 := sbNonTgtS.res.st.toState s (sbNonTgtS.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x2708#64 := by simp only [hu0, SymState.toState_pc, sbNonTgtS.res, E.eval]
  have hregs0 : RegsPreserved sgLoopClob s u0 := SymState.regsPreserved sbNonTgtP s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sbNonTgtNil s _
  have hjal := hbl_jal_ra_at (lo := 115) (w := 0xcb5fe0ef#32) (off := 0x1fecb4#21) (by decide) hbl_w115 rfl u0 hu0pc
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x1fecb4#21) with hu1
  have hu1_reg : ∀ r : Reg, r ≠ .x1 → u1.getReg r = u0.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0 a]
  have hu1pc : u1.pc = SG_PC_run_chain := by
    change u0.pc + signExtend21 0x1fecb4#21 = SG_PC_run_chain; rw [hu0pc, SG_PC_run_chain]; decide
  have hu1_1 : u1.getReg .x1 = 0x270c#64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
  have hrc := runChain_spec Base.codeAt_runChain_sign u1 hu1pc
    (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 0 (sgChainSteps l ci) 1
    (by omega) (by omega) (by decide) nd
    (by rw [hu1_reg .x10 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h10])
    (by rw [hu1_reg .x11 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h11])
    (by rw [hu1_reg .x12 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval])
    (by rw [hu1_reg .x13 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h7])
    (by rw [hu1_reg .x14 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h14])
    (by rw [hu1_reg .x15 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h15])
    (by rw [hu1_reg .x16 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h16])
    (by rw [hu1_reg .x17 (by decide)]; simp only [hu0, SymState.toState_getReg, sbNonTgtS.res, RegFile.get, E.eval, h17])
  have hrcSub : ∀ r, r ∈ runChainClob → r ∈ sgLoopClob := by decide
  have hspDisjRC : ∀ k, 8 ≤ k → k ≤ 48 →
      ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
        (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
    intro k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rcases List.mem_cons.mp hr with rfl | h1
    · omega
    · simp at h1; subst h1; omega
  have hAll := (SimRun.steps_then (Steps.of_eq (hstNT.trans hjal) rfl rfl) hrc).bind
    (ideal₂ := fun top => pure top) (m₂ := 15)
    (P₂ := fun _ _ c1 u6 top c2 =>
      u6.pc = 0x256c#64 ∧
      u6.getReg .x2 = sp - 48#64 ∧
      u6.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
      u6.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) ∧
      EbufAt u6 (top :: epsRev).reverse ∧
      c1.cycles + c2.cycles ≤ 40 + (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci ∧
      RegsPreserved sgLoopClob s u6 ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] s u6)
    (by
      intro u2 top c1 ⟨cRC, ⟨hu2pc, hu2_14, hu2_15, hu2_16, hregsRC, hmemRC, _, hcycRC, _, _⟩, _, hc1eq⟩ _
      have hu2pc' : u2.pc = 0x270c#64 := by rw [hu2pc, hu1_1]; decide
      have hu2sp : u2.getReg .x2 = sp - 48#64 := by rw [hregsRC .x2 (by decide), hu1_reg .x2 (by decide), hregs0 .x2 (by decide), hsp]
      have hu2Ci : u2.getMem (sp - 16#64) = BitVec.ofNat 64 ci := (hmemRC _ (hspDisjRC 16 (by decide) (by decide))).trans ((hu1_mem _).trans hmCi)
      have hu2Hi : u2.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) :=
        (hmemRC _ (hspDisjRC 8 (by decide) (by decide))).trans ((hu1_mem _).trans hmHi)
      have hu2Ebuf : EbufAt u2 epsRev.reverse := by
        intro j hj
        have hjLt : j < 23 := by rw [List.length_reverse, hlen] at hj; omega
        have hdisj : ∀ off : Nat, off = 0 ∨ off = 8 →
            ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
              (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < r.1 ∨
              r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
          intro off hoff r hr; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          rcases List.mem_cons.mp hr with rfl | h1
          · simp [ADDR_EBUF]; omega
          · simp at h1; subst h1; simp [ADDR_EBUF]; omega
        exact ⟨by rw [show 16 * j = 16 * j + 0 from rfl, hmemRC _ (hdisj 0 (Or.inl rfl)), hu1_mem]; exact (hEbuf j hj).1,
               by rw [hmemRC _ (hdisj 8 (Or.inr rfl)), hu1_mem]; exact (hEbuf j hj).2⟩
      obtain ⟨u6, hstEp, hu6pc, hu6sp, hu6Ci, hu6Hi, hu6Ebuf, hregsEp, hmemEp⟩ :=
        sg_hbl_ep_store ci (by omega) sp hspLo hspHi hspAl top epsRev hlen u2 hu2pc' hu2sp hu2_14 hu2_15 hu2_16 hu2Ci hu2Hi hu2Ebuf
      refine (SimRun.of_steps_val top hstEp).conseq (le_refl _) ?_
      rintro u6' top' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hu6pc, hu6sp, hu6Ci, hu6Hi, hu6Ebuf, by subst hc1eq; simp only [ExecCost.add]; omega, ?_, ?_⟩
      · intro r hr
        have hr1 : r ≠ .x1 := fun h => hr (by simp [sgLoopClob, h])
        rw [hregsEp r hr, hregsRC r (fun hm => hr (hrcSub r hm)), hu1_reg r hr1, hregs0 r hr]
      · intro a ha
        have haEp : ∀ r ∈ ([(0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; rcases List.mem_cons.mp hr with rfl | h1
          · exact ha _ (by simp)
          · simp at h1; subst h1; exact ha _ (by simp)
        have haRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; rcases List.mem_cons.mp hr with rfl | h1
          · exact ha _ (by simp)
          · simp at h1; subst h1; exact ha _ (by simp)
        rw [hmemEp a haEp, hmemRC a haRC, hu1_mem a])
  change SimRun signImage s (chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 0 (sgChainSteps l ci) nd >>= fun top => pure top) _ _ at hAll
  rw [bind_pure] at hAll
  refine hAll.conseq (by omega) ?_
  rintro u6 top c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5, hcyc, h6, h7⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, h5, by simpa [ExecCost.add] using hcyc, h6, h7⟩

private theorem sg_hbl_chain_tgt (l tree targetLeaf leaf s1Idx ci : Nat)
    (hl : l < 4) (hleaf : leaf < htN l) (hs1Lt : s1Idx < htL l) (hciLt : ci < htL l)
    (digits : Nat → Nat) (nd : Node) (hndIn : InChain nd) (epsRev midsRev : List Node)
    (hlenE : l < 3 → epsRev.length = ci) (hlenM : midsRev.length = ci)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x2660#64) (hsp : s.getReg .x2 = sp - 48#64)
    (htr : SgTreeRegs s l tree targetLeaf) (hs11 : s.getReg .x27 = BitVec.ofNat 64 s1Idx)
    (hdig : SgDigitsAt s l digits)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 ci)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (sgChainSteps l ci))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (h14 : s.getReg .x14 = nodeLo0 nd) (h15 : s.getReg .x15 = nodeLo1 nd)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) (h17 : s.getReg .x17 = 1#64)
    (hmLeaf : s.getMem (sp - 32#64) = BitVec.ofNat 64 leaf)
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 ci)
    (hmHi : l < 3 → s.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse))
    (hEbuf : l < 3 → EbufAt s epsRev.reverse)
    (hMids : SgMidsNarrAt s l s1Idx midsRev.reverse) :
    SimRun signImage s
      (let w0 := 7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
       let mx := sgChainSteps l ci
       let v := digits ci
       let pre := mx - v
       if l = 3 then do
         let mid ← chainComp w0 tree 1 0 pre nd
         pure (0, mid)
       else do
         let mid ← chainComp w0 tree 1 0 pre nd
         let top ← chainComp w0 tree 1 pre v mid
         pure (top, mid))
      (120 + 28 * sgChainSteps l ci)
      (fun u6 res c =>
        u6.pc = 0x256c#64 ∧
        u6.getReg .x2 = sp - 48#64 ∧
        u6.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
        (l < 3 → u6.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (res.1 :: epsRev).reverse) ∧
                 EbufAt u6 (res.1 :: epsRev).reverse) ∧
        SgMidsNarrAt u6 l s1Idx (res.2 :: midsRev).reverse ∧
        (if digits ci = sgChainSteps l ci - 1 then InStep1 res.2 else InChain res.2) ∧
        c.cycles ≤ 120 + (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci ∧
        RegsPreserved sgLoopClob s u6 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580),
          sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] s u6) := by
  have hb := sgLayer_bounds l hl
  have hmxLt : sgChainSteps l ci < 256 := by unfold sgChainSteps; split_ifs <;> omega
  have hvLe : digits ci ≤ sgChainSteps l ci := (hdig ci hciLt).1
  have hvByte : s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = BitVec.ofNat 8 (digits ci) := (hdig ci hciLt).2
  set w0 := 7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
  set mx := sgChainSteps l ci
  set v := digits ci
  set pre := mx - v
  have hrcSub : ∀ r, r ∈ runChainClob → r ∈ sgLoopClob := by decide
  have hwnSub : ∀ r, r ∈ writeNarrClob → r ∈ sgLoopClob := by decide
  have hspDisjRC : ∀ k, 8 ≤ k → k ≤ 48 →
      ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
        (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
    intro k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rcases List.mem_cons.mp hr with rfl | h1
    · omega
    · simp at h1; subst h1; omega
  have hspDisjWN : ∀ k, 8 ≤ k → k ≤ 48 →
      ∀ r ∈ [(0x2000 + 32 * sgChainSlot l s1Idx ci, 0x2000 + 32 * sgChainSlot l s1Idx ci + 32)],
        (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
    intro k hk1 hk2 r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sgChainSlot_lt l s1Idx ci hl hciLt; omega
  -- 1. `sbTgtA` (3) + `lbu t4, 0(t4)` (1) + `sbTgtB` (2) + `jal run_chain` (1) -> `run_chain(0, pre)`
  have hsubA : CodeAt signImage 0x2660#64 sbTgtA := hbl_code_sub (lo := 73) (len := 3) (by decide)
  have hstA : Steps signImage s 3 3 (sbTgtAS.res.st.toState s (sbTgtAS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbTgtAS hsubA s hpc trivial) rfl rfl
  set u0 := sbTgtAS.res.st.toState s (sbTgtAS.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x266c#64 := by simp only [hu0, SymState.toState_pc, sbTgtAS.res, E.eval]
  have hregs0 : RegsPreserved sgLoopClob s u0 := SymState.regsPreserved sbTgtAP s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sbTgtANil s _
  have hu0_29 : u0.getReg .x29 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [hu0, SymState.toState_getReg, sbTgtAS.res, RegFile.get, E.eval, BinOp.eval, h5, ADDR_DIGITS]
    exact BitVec.add_comm _ _
  have hlbu1 : Steps signImage u0 1 1
      ((u0.setReg .x29 ((u0.getByte (u0.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (u0.pc + 4#64)) := by
    have hsubL := hbl_code_sub (lo := 76) (len := 1) (by decide); rw [hbl_w76] at hsubL
    refine Steps.of_lbu (by rw [CodeAt.fetch_at hsubL 0 0x000ece83#32 rfl u0 (by simpa [BitVec.add_zero] using hu0pc)]; rfl) ?_
    rw [hu0_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact accessValid_of_nat _ 1 (by simp [ADDR_DIGITS, MEMORY_BYTES]; omega) (Nat.mod_one _)
  set u1 := (u0.setReg .x29 ((u0.getByte (u0.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (u0.pc + 4#64) with hu1
  have hu1pc : u1.pc = 0x2670#64 := by change u0.pc + 4#64 = _; rw [hu0pc]; decide
  have hu1_reg : ∀ r : Reg, r ≠ .x29 → u1.getReg r = u0.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0 a]
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 v := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0_29,
      show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hbu0 : u0.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = BitVec.ofNat 8 v := by
      simp only [MachineState.getByte, hmem0]; exact hvByte
    rw [hbu0]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hsubB : CodeAt signImage 0x2670#64 sbTgtB := hbl_code_sub (lo := 77) (len := 2) (by decide)
  have hstB : Steps signImage u1 2 2 (sbTgtBS.res.st.toState u1 (sbTgtBS.res.pc.eval u1)) :=
    Steps.of_eq (symRun_sound sbTgtBS hsubB u1 hu1pc trivial) rfl rfl
  set u2 := sbTgtBS.res.st.toState u1 (sbTgtBS.res.pc.eval u1) with hu2
  have hu2pc : u2.pc = 0x2678#64 := by simp only [hu2, SymState.toState_pc, sbTgtBS.res, E.eval]
  have hregs02 : RegsPreserved sgLoopClob s u2 := by
    intro r hr
    have hr29 : r ≠ .x29 := by rintro rfl; exact hr (by decide)
    rw [SymState.regsPreserved sbTgtBP u1 _ r hr, hu1_reg r hr29, hregs0 r hr]
  have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sbTgtBNil u1 _ a).trans (hu1_mem a)
  have hjal1 := hbl_jal_ra_at (lo := 79) (w := 0xd45fe0ef#32) (off := 0x1fed44#21) (by decide) hbl_w79 rfl u2 hu2pc
  set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 0x1fed44#21) with hu3
  have hu3_reg : ∀ r : Reg, r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hr => by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => by
    rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem02 a]
  have hu3pc : u3.pc = SG_PC_run_chain := by
    change u2.pc + signExtend21 0x1fed44#21 = SG_PC_run_chain; rw [hu2pc, SG_PC_run_chain]; decide
  have hu3_1 : u3.getReg .x1 = 0x267c#64 := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc]; decide
  have hsubPre : BitVec.ofNat 64 mx - BitVec.ofNat 64 v = BitVec.ofNat 64 pre := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hrc1 := runChain_spec_inv Base.codeAt_runChain_sign u3 hu3pc w0 tree 0 pre 1 (by omega) (by omega) (by decide) nd
    (by rw [hu3_reg .x10 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, hu1_reg .x10 (by decide), hu0, sbTgtAS.res, h10])
    (by rw [hu3_reg .x11 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, hu1_reg .x11 (by decide), hu0, sbTgtAS.res, h11])
    (by rw [hu3_reg .x12 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval])
    (by rw [hu3_reg .x13 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, BinOp.eval, hu1_reg .x7 (by decide), hu0, sbTgtAS.res, h7, hu1_29, hsubPre])
    (by rw [hu3_reg .x14 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, hu1_reg .x14 (by decide), hu0, sbTgtAS.res, h14])
    (by rw [hu3_reg .x15 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, hu1_reg .x15 (by decide), hu0, sbTgtAS.res, h15])
    (by rw [hu3_reg .x16 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, hu1_reg .x16 (by decide), hu0, sbTgtAS.res, h16])
    (by rw [hu3_reg .x17 (by decide)]; simp only [hu2, SymState.toState_getReg, sbTgtBS.res, RegFile.get, E.eval, hu1_reg .x17 (by decide), hu0, sbTgtAS.res, h17])
  have hstPre : Steps signImage s 7 7 u3 := Steps.of_eq (((hstA.trans hlbu1).trans hstB).trans hjal1) rfl rfl
  -- Helper: given u4 after first run_chain -> save midpoint to NARR -> reach 0x26a4
  have hsaveMid : ∀ (u4 : MachineState) (mid : Node),
      u4.pc = 0x267c#64 → u4.getReg .x2 = sp - 48#64 →
      SgTreeRegs u4 l tree targetLeaf → u4.getReg .x27 = BitVec.ofNat 64 s1Idx →
      u4.getReg .x14 = nodeLo0 mid → u4.getReg .x15 = nodeLo1 mid →
      u4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) →
      u4.getMem (sp - 16#64) = BitVec.ofNat 64 ci →
      SgMidsNarrAt u4 l s1Idx midsRev.reverse →
      ∃ u6 : MachineState, ∃ k ≤ 15,
        Steps signImage u4 k k u6 ∧
        u6.pc = 0x26a4#64 ∧
        u6.getReg .x2 = sp - 48#64 ∧
        SgTreeRegs u6 l tree targetLeaf ∧
        u6.getReg .x14 = nodeLo0 mid ∧
        u6.getReg .x15 = nodeLo1 mid ∧
        u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) ∧
        SgMidsNarrAt u6 l s1Idx (mid :: midsRev).reverse ∧
        RegsPreserved sgLoopClob u4 u6 ∧
        MemEqOutside [(0x2000 + 32 * sgChainSlot l s1Idx ci, 0x2000 + 32 * sgChainSlot l s1Idx ci + 32)] u4 u6 := by
    intro u4 mid hu4pc hu4sp hu4tr hu4_27 hu4_14 hu4_15 hu4_16 hu4Ci hu4Mids
    obtain ⟨u4b, kSlot, hkSlot, hstSlot, hu4bpc, hu4b_10, hu4b_14, hu4b_15, hu4b_16, hregsSlot, hmemSlot⟩ :=
      sg_hbl_chain_slot l tree targetLeaf s1Idx ci hl hs1Lt hciLt sp hspLo hspHi hspAl u4 hu4pc hu4sp hu4tr hu4_27 hu4Ci
    have hjalWN := hbl_jal_ra_at (lo := 89) (w := 0xe45fe0ef#32) (off := 0x1fee44#21) (by decide) hbl_w89 rfl u4b hu4bpc
    set u5 := (u4b.setReg .x1 (u4b.pc + 4#64)).setPC (u4b.pc + signExtend21 0x1fee44#21) with hu5
    have hu5_reg : ∀ r : Reg, r ≠ .x1 → u5.getReg r = u4b.getReg r := fun r hr => by
      rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := fun a => by
      rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSlot a]
    have hu5pc : u5.pc = SG_PC_write_narr := by
      change u4b.pc + signExtend21 0x1fee44#21 = SG_PC_write_narr; rw [hu4bpc, SG_PC_write_narr]; decide
    have hu5_1 : u5.getReg .x1 = 0x26a4#64 := by
      rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4bpc]; decide
    obtain ⟨u6, hstWN, hu6pc, hu6n0, hu6n8, hu6n16, hu6n24, hregsWN, hmemWN⟩ :=
      writeNarr_spec Base.codeAt_writeNarr_sign u5 hu5pc (sgChainSlot l s1Idx ci) (by have := sgChainSlot_lt l s1Idx ci hl hciLt; omega)
        ((hu5_reg .x10 (by decide)).trans hu4b_10)
    have hregs46 : RegsPreserved sgLoopClob u4 u6 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by simp [sgLoopClob, h])
      rw [hregsWN r (fun hm => hr (hwnSub r hm)), hu5_reg r hr1, hregsSlot r hr]
    refine ⟨u6, kSlot + 9, by omega, Steps.of_eq ((hstSlot.trans hjalWN).trans hstWN) (by omega) (by omega),
      by rw [hu6pc, hu5_1]; decide, (hregs46 .x2 (by decide)).trans hu4sp,
      sgTreeRegs_of_pres hu4tr hregs46 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [hregsWN .x14 (by decide), hu5_reg .x14 (by decide), hu4b_14, hu4_14],
      by rw [hregsWN .x15 (by decide), hu5_reg .x15 (by decide), hu4b_15, hu4_15],
      by rw [hregsWN .x16 (by decide), hu5_reg .x16 (by decide), hu4b_16, hu4_16],
      ?_, hregs46, fun a ha => (hmemWN a ha).trans (hu5_mem a)⟩
    intro j hj
    rw [List.reverse_cons, List.length_append, List.length_singleton, List.length_reverse, hlenM] at hj
    by_cases hjc : j = ci
    · subst hjc
      have hgd : (mid :: midsRev).reverse.getD j 0 = mid := by
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlenM]),
          List.length_reverse, hlenM, Nat.sub_self, List.getElem?_cons_zero]; rfl
      rw [hgd]
      exact ⟨by rw [hu6n0, hu5_reg .x14 (by decide), hu4b_14, hu4_14],
             by rw [hu6n8, hu5_reg .x15 (by decide), hu4b_15, hu4_15],
             by rw [hu6n16, hu5_reg .x16 (by decide), hu4b_16, hu4_16], hu6n24⟩
    · have hjlt : j < midsRev.reverse.length := by rw [List.length_reverse, hlenM]; omega
      have hgd : (mid :: midsRev).reverse.getD j 0 = midsRev.reverse.getD j 0 := by
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
      rw [hgd]
      have hslotNe : sgChainSlot l s1Idx j ≠ sgChainSlot l s1Idx ci := sgChainSlot_inj l s1Idx j ci hl (by omega) hciLt hjc
      have hslotDisj : ∀ off ≤ 24,
          ∀ r ∈ [(0x2000 + 32 * sgChainSlot l s1Idx ci, 0x2000 + 32 * sgChainSlot l s1Idx ci + 32)],
            (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
            r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
        intro off hoff r hr; simp at hr; subst hr
        rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have := sgChainSlot_lt l s1Idx j hl (by omega)
        have := sgChainSlot_lt l s1Idx ci hl hciLt
        omega
      have hm := hu4Mids j hjlt
      exact ⟨by simpa [BitVec.add_zero] using (hmemWN _ (hslotDisj 0 (by decide))).trans ((hu5_mem _).trans (by simpa [BitVec.add_zero] using hm.1)),
             (hmemWN _ (hslotDisj 8 (by decide))).trans ((hu5_mem _).trans hm.2.1),
             (hmemWN _ (hslotDisj 16 (by decide))).trans ((hu5_mem _).trans hm.2.2.1),
             (hmemWN _ (hslotDisj 24 (by decide))).trans ((hu5_mem _).trans hm.2.2.2)⟩
  -- Now split on `l = 3` vs `l < 3`
  by_cases hl3 : l = 3
  · simp only [hl3, ↓reduceIte]
    have hAll := (SimRun.steps_then hstPre hrc1).bind
      (ideal₂ := fun mid => pure ((0 : Node), mid)) (m₂ := 25)
      (P₂ := fun _ _ c1 u6 res c2 =>
        u6.pc = 0x256c#64 ∧
        u6.getReg .x2 = sp - 48#64 ∧
        u6.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
        (l < 3 → u6.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (res.1 :: epsRev).reverse) ∧
                 EbufAt u6 (res.1 :: epsRev).reverse) ∧
        SgMidsNarrAt u6 l s1Idx (res.2 :: midsRev).reverse ∧
        (if digits ci = sgChainSteps l ci - 1 then InStep1 res.2 else InChain res.2) ∧
        c1.cycles + c2.cycles ≤ 120 + (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci ∧
        RegsPreserved sgLoopClob s u6 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580),
          sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] s u6)
      (by
        intro u4 mid c1 ⟨cRC1, ⟨hu4pc, hu4_14, hu4_15, hu4_16, hregsRC1, hmemRC1, _, hcycRC1, _, _, hdom0, hdom1⟩, _, hc1eq⟩ _
        have hmidDom : if digits ci = sgChainSteps l ci - 1 then InStep1 mid else InChain mid := by
          have hmxGe : 34 ≤ sgChainSteps l ci := by unfold sgChainSteps; split_ifs <;> omega
          split_ifs with hvEq
          · have hpre1 : pre = 1 := by omega
            have h1 := hdom1 (by omega)
            simpa [hpre1] using h1
          · by_cases hpre0 : pre = 0
            · rw [hdom0 hpre0]; exact hndIn
            · have h1 := hdom1 (by omega)
              have hge1 : ¬ (0 + pre - 1 < 1) := by omega
              rw [if_neg hge1] at h1; exact h1
        have hregs04 : RegsPreserved sgLoopClob s u4 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by simp [sgLoopClob, h])
          rw [hregsRC1 r (fun hm => hr (hrcSub r hm)), hu3_reg r hr1, hregs02 r hr]
        have hu4pc' : u4.pc = 0x267c#64 := by rw [hu4pc, hu3_1]; decide
        have hu4sp : u4.getReg .x2 = sp - 48#64 := (hregs04 .x2 (by decide)).trans hsp
        have hu4tr : SgTreeRegs u4 l tree targetLeaf :=
          sgTreeRegs_of_pres htr hregs04 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hu4Mids : SgMidsNarrAt u4 l s1Idx midsRev.reverse := by
          intro j hj
          have hdisj : ∀ off ≤ 24, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
              (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
              r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
            intro off hoff r hr; right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            have := sgChainSlot_lt l s1Idx j hl (by rw [List.length_reverse, hlenM] at hj; omega)
            rcases List.mem_cons.mp hr with rfl | h1
            · omega
            · simp at h1; subst h1; omega
          have hm := hMids j hj
          exact ⟨by simpa [BitVec.add_zero] using (hmemRC1 _ (hdisj 0 (by decide))).trans ((hu3_mem _).trans (by simpa [BitVec.add_zero] using hm.1)),
                 (hmemRC1 _ (hdisj 8 (by decide))).trans ((hu3_mem _).trans hm.2.1),
                 (hmemRC1 _ (hdisj 16 (by decide))).trans ((hu3_mem _).trans hm.2.2.1),
                 (hmemRC1 _ (hdisj 24 (by decide))).trans ((hu3_mem _).trans hm.2.2.2)⟩
        obtain ⟨u6, kS, hkS, hstS, hu6pc, hu6sp, hu6tr, _, _, _, hu6Mids, hregs46, hmem46⟩ :=
          hsaveMid u4 mid hu4pc' hu4sp hu4tr ((hregs04 .x27 (by decide)).trans hs11) hu4_14 hu4_15 hu4_16
            ((hmemRC1 _ (hspDisjRC 16 (by decide) (by decide))).trans ((hu3_mem _).trans hmCi)) hu4Mids
        have hsubSk : CodeAt signImage 0x26a4#64 sbSkipChk := hbl_code_sub (lo := 90) (len := 2) (by decide)
        have hstSk : Steps signImage u6 2 2 (sbSkipChkS.res.st.toState u6 (sbSkipChkS.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound sbSkipChkS hsubSk u6 hu6pc trivial) rfl rfl
        set u7 := sbSkipChkS.res.st.toState u6 (sbSkipChkS.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x2738#64 := by
          simp only [hu7, SymState.toState_pc, sbSkipChkS.res, E.eval, CmpOp.eval, hu6tr.1, hl3]; decide
        have hregs67 : RegsPreserved sgLoopClob u6 u7 := SymState.regsPreserved sbSkipChkP u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil sbSkipChkNil u6 _
        have hu7Ci : u7.getMem (sp - 16#64) = BitVec.ofNat 64 ci := by
          rw [hmem67, hmem46 _ (hspDisjWN 16 (by decide) (by decide)), hmemRC1 _ (hspDisjRC 16 (by decide) (by decide)), hu3_mem, hmCi]
        obtain ⟨u8, hstNx, hu8pc, hu8sp, hu8Ci, hregs78, hmem78⟩ :=
          sg_hbl_next_only ci (by omega) sp hspLo hspHi hspAl u7 hu7pc ((hregs67 .x2 (by decide)).trans hu6sp) hu7Ci
        refine (SimRun.of_steps_val (0, mid) ((hstS.trans hstSk).trans hstNx)).conseq (by omega) ?_
        rintro u8' res c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨hu8pc, hu8sp, hu8Ci, fun hlt => by omega, ?_, hmidDom,
          by subst hc1eq; simp only [ExecCost.add]; have : pre ≤ sgChainSteps l ci := by omega
             have := Nat.mul_le_mul_left (30 + ORACLE_QUERY_RISCV_CYCLES) this; omega,
          ((hregs04.trans hregs46 (fun _ h => h) (fun _ h => h)).trans hregs67 (fun _ h => h) (fun _ h => h)).trans hregs78 (fun _ h => h) (fun _ h => h),
          ?_⟩
        · intro j hj
          have hdisj : ∀ off ≤ 24, ∀ r ∈ [(sp.toNat - 16, sp.toNat - 8)],
              (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
              r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
            intro off hoff r hr; simp at hr; subst hr; left
            rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            have := sgChainSlot_lt l s1Idx j hl (by rw [List.length_reverse, List.length_cons, hlenM] at hj; omega); omega
          have hm := hu6Mids j hj
          exact ⟨by simpa [BitVec.add_zero] using (hmem78 _ (hdisj 0 (by decide))).trans ((hmem67 _).trans (by simpa [BitVec.add_zero] using hm.1)),
                 (hmem78 _ (hdisj 8 (by decide))).trans ((hmem67 _).trans hm.2.1),
                 (hmem78 _ (hdisj 16 (by decide))).trans ((hmem67 _).trans hm.2.2.1),
                 (hmem78 _ (hdisj 24 (by decide))).trans ((hmem67 _).trans hm.2.2.2)⟩
        · intro a ha
          have haN : ∀ r ∈ [(sp.toNat - 16, sp.toNat - 8)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
            intro r hr; simp at hr; subst hr; have := ha (sp.toNat - 16, sp.toNat) (by simp); omega
          have haWN : ∀ r ∈ [(0x2000 + 32 * sgChainSlot l s1Idx ci, 0x2000 + 32 * sgChainSlot l s1Idx ci + 32)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
            intro r hr; simp at hr; subst hr
            rcases sgChainSlot_in_layer l s1Idx ci hl hs1Lt hciLt with hEq | ⟨hLo, hHi⟩
            · have := ha (sgLayerS1Range l) (by simp); unfold sgLayerS1Range at this; omega
            · have := ha (sgLayerOthRange l) (by simp); unfold sgLayerOthRange at this; omega
          have haRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
            intro r hr; rcases List.mem_cons.mp hr with rfl | h1
            · exact ha _ (by simp)
            · simp at h1; subst h1; exact ha _ (by simp)
          rw [hmem78 a haN, hmem67 a, hmem46 a haWN, hmemRC1 a haRC, hu3_mem a])
    refine hAll.conseq (by omega) ?_
    rintro u6 res c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, _, h5, h6, hcyc, hrg, hmm⟩, _, rfl⟩ _
    subst hl3
    exact ⟨h1, h2, h3, fun hlt => by omega, h5, h6, by simpa [ExecCost.add] using hcyc, hrg, hmm⟩
  · -- `l < 3`: save midpoint -> tail `run_chain(pre, v)` -> `sg_hbl_ep_store`
    simp only [hl3, ↓reduceIte]
    have hlLt3 : l < 3 := by omega
    have hsp16 : (sp - 48#64) + 16#64 = sp - 32#64 := sg_sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)
    have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
    have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
      intro k hk1 hk2 hal
      refine accessValid_of_nat _ 8 ?_ ?_
      · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
      · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hAll := (SimRun.steps_then hstPre hrc1).bind
      (ideal₂ := fun mid => do
        let top ← chainComp w0 tree 1 pre v mid
        pure (top, mid))
      (m₂ := 80 + 28 * v)
      (P₂ := fun _ _ c1 u14 res c2 =>
        u14.pc = 0x256c#64 ∧
        u14.getReg .x2 = sp - 48#64 ∧
        u14.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
        (l < 3 → u14.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (res.1 :: epsRev).reverse) ∧
                 EbufAt u14 (res.1 :: epsRev).reverse) ∧
        SgMidsNarrAt u14 l s1Idx (res.2 :: midsRev).reverse ∧
        (if digits ci = sgChainSteps l ci - 1 then InStep1 res.2 else InChain res.2) ∧
        c1.cycles + c2.cycles ≤ 120 + (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci ∧
        RegsPreserved sgLoopClob s u14 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580),
          sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] s u14)
      (by
        intro u4 mid c1 ⟨cRC1, ⟨hu4pc, hu4_14, hu4_15, hu4_16, hregsRC1, hmemRC1, _, hcycRC1, _, _, hdom0, hdom1⟩, _, hc1eq⟩ _
        have hmidDom : if digits ci = sgChainSteps l ci - 1 then InStep1 mid else InChain mid := by
          have hmxGe : 34 ≤ sgChainSteps l ci := by unfold sgChainSteps; split_ifs <;> omega
          split_ifs with hvEq
          · have hpre1 : pre = 1 := by omega
            have h1 := hdom1 (by omega)
            simpa [hpre1] using h1
          · by_cases hpre0 : pre = 0
            · rw [hdom0 hpre0]; exact hndIn
            · have h1 := hdom1 (by omega)
              have hge1 : ¬ (0 + pre - 1 < 1) := by omega
              rw [if_neg hge1] at h1; exact h1
        have hregs04 : RegsPreserved sgLoopClob s u4 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by simp [sgLoopClob, h])
          rw [hregsRC1 r (fun hm => hr (hrcSub r hm)), hu3_reg r hr1, hregs02 r hr]
        have hu4pc' : u4.pc = 0x267c#64 := by rw [hu4pc, hu3_1]; decide
        have hu4sp : u4.getReg .x2 = sp - 48#64 := (hregs04 .x2 (by decide)).trans hsp
        have hu4tr : SgTreeRegs u4 l tree targetLeaf :=
          sgTreeRegs_of_pres htr hregs04 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hu4Mids : SgMidsNarrAt u4 l s1Idx midsRev.reverse := by
          intro j hj
          have hdisj : ∀ off ≤ 24, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
              (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
              r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
            intro off hoff r hr; right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            have := sgChainSlot_lt l s1Idx j hl (by rw [List.length_reverse, hlenM] at hj; omega)
            rcases List.mem_cons.mp hr with rfl | h1
            · omega
            · simp at h1; subst h1; omega
          have hm := hMids j hj
          exact ⟨by simpa [BitVec.add_zero] using (hmemRC1 _ (hdisj 0 (by decide))).trans ((hu3_mem _).trans (by simpa [BitVec.add_zero] using hm.1)),
                 (hmemRC1 _ (hdisj 8 (by decide))).trans ((hu3_mem _).trans hm.2.1),
                 (hmemRC1 _ (hdisj 16 (by decide))).trans ((hu3_mem _).trans hm.2.2.1),
                 (hmemRC1 _ (hdisj 24 (by decide))).trans ((hu3_mem _).trans hm.2.2.2)⟩
        obtain ⟨u6, kS, hkS, hstS, hu6pc, hu6sp, hu6tr, hu6_14, hu6_15, hu6_16, hu6Mids, hregs46, hmem46⟩ :=
          hsaveMid u4 mid hu4pc' hu4sp hu4tr ((hregs04 .x27 (by decide)).trans hs11) hu4_14 hu4_15 hu4_16
            ((hmemRC1 _ (hspDisjRC 16 (by decide) (by decide))).trans ((hu3_mem _).trans hmCi)) hu4Mids
        -- `sbSkipChk` falls through to `0x26ac` since `l < 3`
        have hsubSk : CodeAt signImage 0x26a4#64 sbSkipChk := hbl_code_sub (lo := 90) (len := 2) (by decide)
        have hstSk : Steps signImage u6 2 2 (sbSkipChkS.res.st.toState u6 (sbSkipChkS.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound sbSkipChkS hsubSk u6 hu6pc trivial) rfl rfl
        set u7 := sbSkipChkS.res.st.toState u6 (sbSkipChkS.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x26ac#64 := by
          simp only [hu7, SymState.toState_pc, sbSkipChkS.res, E.eval, CmpOp.eval, hu6tr.1]
          have hne3 : (BitVec.ofNat 64 l == 3#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro h
            have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [hne3]
        have hregs67 : RegsPreserved sgLoopClob u6 u7 := SymState.regsPreserved sbSkipChkP u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil sbSkipChkNil u6 _
        have hu7sp : u7.getReg .x2 = sp - 48#64 := (hregs67 .x2 (by decide)).trans hu6sp
        have hu7tr : SgTreeRegs u7 l tree targetLeaf :=
          sgTreeRegs_of_pres hu6tr hregs67 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hkeep07sp : ∀ k, 8 ≤ k → k ≤ 48 → u7.getMem (sp - BitVec.ofNat 64 k) = s.getMem (sp - BitVec.ofNat 64 k) :=
          fun k hk1 hk2 => by rw [hmem67, hmem46 _ (hspDisjWN k hk1 hk2), hmemRC1 _ (hspDisjRC k hk1 hk2), hu3_mem]
        -- `sbTailA` (16) + `lbu a3, 0(t4)` (1) + `sbTailB` (2) + `jal run_chain` (1)
        have hsubTA : CodeAt signImage 0x26ac#64 sbTailA := hbl_code_sub (lo := 92) (len := 16) (by decide)
        have hoblTA : sbTailAS.res.obligs u7 := by
          simp only [Result.obligs, sbTailAS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu7sp, hsp16, hsp32]
          exact ⟨hvalSub 32 (by decide) (by decide) (by decide), hvalSub 16 (by decide) (by decide) (by decide)⟩
        have hstTA : Steps signImage u7 16 16 (sbTailAS.res.st.toState u7 (sbTailAS.res.pc.eval u7)) :=
          Steps.of_eq (symRun_sound sbTailAS hsubTA u7 hu7pc hoblTA) rfl rfl
        set u8 := sbTailAS.res.st.toState u7 (sbTailAS.res.pc.eval u7) with hu8
        have hu8pc : u8.pc = 0x26ec#64 := by simp only [hu8, SymState.toState_pc, sbTailAS.res, E.eval]
        have hregs78 : RegsPreserved sgLoopClob u7 u8 := SymState.regsPreserved sbTailAP u7 _
        have hmem78 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil sbTailANil u7 _
        have hu8_29 : u8.getReg .x29 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
          simp only [hu8, SymState.toState_getReg, sbTailAS.res, RegFile.get, E.eval, BinOp.eval, hu7sp, hsp32,
            hkeep07sp 16 (by decide) (by decide), hmCi, ADDR_DIGITS]
          exact BitVec.add_comm _ _
        have hlbu2 : Steps signImage u8 1 1
            ((u8.setReg .x13 ((u8.getByte (u8.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (u8.pc + 4#64)) := by
          have hsubL := hbl_code_sub (lo := 108) (len := 1) (by decide); rw [hbl_w108] at hsubL
          refine Steps.of_lbu (by rw [CodeAt.fetch_at hsubL 0 0x000ec683#32 rfl u8 (by simpa [BitVec.add_zero] using hu8pc)]; rfl) ?_
          rw [hu8_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
          exact accessValid_of_nat _ 1 (by simp [ADDR_DIGITS, MEMORY_BYTES]; omega) (Nat.mod_one _)
        set u9 := (u8.setReg .x13 ((u8.getByte (u8.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (u8.pc + 4#64) with hu9
        have hu9pc : u9.pc = 0x26f0#64 := by change u8.pc + 4#64 = _; rw [hu8pc]; decide
        have hu9_reg : ∀ r : Reg, r ≠ .x13 → u9.getReg r = u8.getReg r := fun r hr => by
          rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hu9_mem : ∀ a, u9.getMem a = u6.getMem a := fun a => by
          rw [hu9, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem78 a, hmem67 a]
        have hu9_13 : u9.getReg .x13 = BitVec.ofNat 64 v := by
          rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu8_29,
            show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
          have hdig6 : SgDigitsAt u6 l digits := by
            have hdig4 : SgDigitsAt u4 l digits := sgDigitsAt_of_frame hdig hl
              (fun a ha => (hmemRC1 a ha).trans (hu3_mem a))
              (by
                intro a ha1 ha2 r hr
                rcases List.mem_cons.mp hr with rfl | h1
                · omega
                · simp at h1; subst h1; omega)
            exact sgDigitsAt_of_frame hdig4 hl hmem46
              (by intro a ha1 ha2 r hr; simp at hr; subst hr; omega)
          have hbu8 : u8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = BitVec.ofNat 8 v := by
            simp only [MachineState.getByte, hmem78, hmem67]; exact (hdig6 ci hciLt).2
          rw [hbu8]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hsubTB : CodeAt signImage 0x26f0#64 sbTailB := hbl_code_sub (lo := 109) (len := 2) (by decide)
        have hstTB : Steps signImage u9 2 2 (sbTailBS.res.st.toState u9 (sbTailBS.res.pc.eval u9)) :=
          Steps.of_eq (symRun_sound sbTailBS hsubTB u9 hu9pc trivial) rfl rfl
        set u10 := sbTailBS.res.st.toState u9 (sbTailBS.res.pc.eval u9) with hu10
        have hu10pc : u10.pc = 0x26f8#64 := by simp only [hu10, SymState.toState_pc, sbTailBS.res, E.eval]
        have hregs610 : RegsPreserved sgLoopClob u6 u10 := fun r hr => by
          have hr13 : r ≠ .x13 := by rintro rfl; exact hr (by decide)
          rw [SymState.regsPreserved sbTailBP u9 _ r hr, hu9_reg r hr13, hregs78 r hr, hregs67 r hr]
        have hmem610 : ∀ a, u10.getMem a = u6.getMem a := fun a => (SymState.memEq_of_nil sbTailBNil u9 _ a).trans (hu9_mem a)
        have hjal2 := hbl_jal_ra_at (lo := 111) (w := 0xcc5fe0ef#32) (off := 0x1fecc4#21) (by decide) hbl_w111 rfl u10 hu10pc
        set u11 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 0x1fecc4#21) with hu11
        have hu11_reg : ∀ r : Reg, r ≠ .x1 → u11.getReg r = u10.getReg r := fun r hr => by
          rw [hu11, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hu11_mem : ∀ a, u11.getMem a = u6.getMem a := fun a => by
          rw [hu11, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem610 a]
        have hu11pc : u11.pc = SG_PC_run_chain := by
          change u10.pc + signExtend21 0x1fecc4#21 = SG_PC_run_chain; rw [hu10pc, SG_PC_run_chain]; decide
        have hu11_1 : u11.getReg .x1 = 0x26fc#64 := by
          rw [hu11, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu10pc]; decide
        have hu8_7 : u8.getReg .x7 = BitVec.ofNat 64 mx := by
          simp only [hu8, SymState.toState_getReg, sbTailAS.res, RegFile.get, E.eval, BinOp.eval, hu7sp, hsp32,
            hkeep07sp 16 (by decide) (by decide), hmCi, hu7tr.2.2.2.2.1, hu7tr.2.2.2.2.2.1]
          exact sg_mx_eq l ci hl hciLt
        have hu8_10 : u8.getReg .x10 = BitVec.ofNat 64 w0 := by
          simp only [hu8, SymState.toState_getReg, sbTailAS.res, RegFile.get, E.eval, BinOp.eval, hu7sp, hsp16, hsp32,
            hkeep07sp 32 (by decide) (by decide), hkeep07sp 16 (by decide) (by decide), hmLeaf, hmCi, hu7tr.1,
            show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (24#64 : Word).toNat % 64 = 24 from rfl]
          exact sg_w0_eq l leaf ci hl hleaf hciLt
        have hrc2 := runChain_spec Base.codeAt_runChain_sign u11 hu11pc w0 tree pre v 1 (by omega) (by omega) (by decide) mid
          (by rw [hu11_reg .x10 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, hu9_reg .x10 (by decide), hu8_10])
          (by rw [hu11_reg .x11 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, hu9_reg .x11 (by decide), hu8, sbTailAS.res, hu7tr.2.1])
          (by rw [hu11_reg .x12 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, BinOp.eval, hu9_reg .x7 (by decide), hu8_7, hu9_13, hsubPre])
          (by rw [hu11_reg .x13 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, hu9_13])
          (by rw [hu11_reg .x14 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, hu9_reg .x14 (by decide), hu8, sbTailAS.res, hu7, sbSkipChkS.res, hu6_14])
          (by rw [hu11_reg .x15 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, hu9_reg .x15 (by decide), hu8, sbTailAS.res, hu7, sbSkipChkS.res, hu6_15])
          (by rw [hu11_reg .x16 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval, hu9_reg .x16 (by decide), hu8, sbTailAS.res, hu7, sbSkipChkS.res, hu6_16])
          (by rw [hu11_reg .x17 (by decide)]; simp only [hu10, SymState.toState_getReg, sbTailBS.res, RegFile.get, E.eval])
        have hst411 : Steps signImage u4 (kS + 22) (kS + 22) u11 :=
          Steps.of_eq (((((hstS.trans hstSk).trans hstTA).trans hlbu2).trans hstTB).trans hjal2) (by omega) (by omega)
        have hTail := (SimRun.steps_then hst411 hrc2).bind
          (ideal₂ := fun top => pure (top, mid)) (m₂ := 20)
          (P₂ := fun _ _ c2a u14 res c2b =>
            u14.pc = 0x256c#64 ∧
            u14.getReg .x2 = sp - 48#64 ∧
            u14.getMem (sp - 16#64) = BitVec.ofNat 64 (ci + 1) ∧
            (l < 3 → u14.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask (res.1 :: epsRev).reverse) ∧
                     EbufAt u14 (res.1 :: epsRev).reverse) ∧
            SgMidsNarrAt u14 l s1Idx (res.2 :: midsRev).reverse ∧
            (if digits ci = sgChainSteps l ci - 1 then InStep1 res.2 else InChain res.2) ∧
            c1.cycles + (c2a.cycles + c2b.cycles) ≤ 120 + (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci ∧
            RegsPreserved sgLoopClob s u14 ∧
            MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580),
              sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] s u14)
          (by
            intro u12 top c2a ⟨cRC2, ⟨hu12pc, hu12_14, hu12_15, hu12_16, hregsRC2, hmemRC2, _, hcycRC2, _, _⟩, _, hc2aeq⟩ _
            have hu12pc' : u12.pc = 0x26fc#64 := by rw [hu12pc, hu11_1]; decide
            have hsubJ : CodeAt signImage 0x26fc#64 sbTailJ := hbl_code_sub (lo := 112) (len := 1) (by decide)
            have hstJ : Steps signImage u12 1 1 (sbTailJS.res.st.toState u12 (sbTailJS.res.pc.eval u12)) :=
              Steps.of_eq (symRun_sound sbTailJS hsubJ u12 hu12pc' trivial) rfl rfl
            set u13 := sbTailJS.res.st.toState u12 (sbTailJS.res.pc.eval u12) with hu13
            have hu13pc : u13.pc = 0x270c#64 := by simp only [hu13, SymState.toState_pc, sbTailJS.res, E.eval]
            have hregs1213 : RegsPreserved sgLoopClob u12 u13 := SymState.regsPreserved sbTailJP u12 _
            have hmem1213 : ∀ a, u13.getMem a = u12.getMem a := SymState.memEq_of_nil sbTailJNil u12 _
            have hregs013 : RegsPreserved sgLoopClob s u13 := fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by simp [sgLoopClob, h])
              rw [hregs1213 r hr, hregsRC2 r (fun hm => hr (hrcSub r hm)), hu11_reg r hr1, hregs610 r hr, hregs46 r hr, hregs04 r hr]
            have hu13sp : u13.getReg .x2 = sp - 48#64 := (hregs013 .x2 (by decide)).trans hsp
            have hu13Ci : u13.getMem (sp - 16#64) = BitVec.ofNat 64 ci := by
              rw [hmem1213, hmemRC2 _ (hspDisjRC 16 (by decide) (by decide)), hu11_mem,
                hmem46 _ (hspDisjWN 16 (by decide) (by decide)), hmemRC1 _ (hspDisjRC 16 (by decide) (by decide)), hu3_mem, hmCi]
            have hu13Hi : u13.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) := by
              rw [hmem1213, hmemRC2 _ (hspDisjRC 8 (by decide) (by decide)), hu11_mem,
                hmem46 _ (hspDisjWN 8 (by decide) (by decide)), hmemRC1 _ (hspDisjRC 8 (by decide) (by decide)), hu3_mem, hmHi hlLt3]
            have hu13Ebuf : EbufAt u13 epsRev.reverse := by
              intro j hj
              have hjLt : j < 23 := by have := hlenE hlLt3; rw [List.length_reverse] at hj; omega
              have hdisjRC : ∀ off : Nat, off = 0 ∨ off = 8 →
                  ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
                    (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < r.1 ∨
                    r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
                intro off hoff r hr; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                rcases List.mem_cons.mp hr with rfl | h1
                · simp [ADDR_EBUF]; omega
                · simp at h1; subst h1; simp [ADDR_EBUF]; omega
              have hdisjWN : ∀ off : Nat, off = 0 ∨ off = 8 →
                  ∀ r ∈ [(0x2000 + 32 * sgChainSlot l s1Idx ci, 0x2000 + 32 * sgChainSlot l s1Idx ci + 32)],
                    (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < r.1 ∨
                    r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
                intro off hoff r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                simp [ADDR_EBUF]; omega
              have he := hEbuf hlLt3 j hj
              exact ⟨by rw [show 16 * j = 16 * j + 0 from rfl, hmem1213, hmemRC2 _ (hdisjRC 0 (Or.inl rfl)), hu11_mem, hmem46 _ (hdisjWN 0 (Or.inl rfl)), hmemRC1 _ (hdisjRC 0 (Or.inl rfl)), hu3_mem]; exact he.1,
                     by rw [hmem1213, hmemRC2 _ (hdisjRC 8 (Or.inr rfl)), hu11_mem, hmem46 _ (hdisjWN 8 (Or.inr rfl)), hmemRC1 _ (hdisjRC 8 (Or.inr rfl)), hu3_mem]; exact he.2⟩
            obtain ⟨u14, hstEp, hu14pc, hu14sp, hu14Ci, hu14Hi, hu14Ebuf, hregsEp, hmemEp⟩ :=
              sg_hbl_ep_store ci (by omega) sp hspLo hspHi hspAl top epsRev (hlenE hlLt3) u13 hu13pc hu13sp
                (by simp only [hu13, SymState.toState_getReg, sbTailJS.res, RegFile.get, E.eval, hu12_14])
                (by simp only [hu13, SymState.toState_getReg, sbTailJS.res, RegFile.get, E.eval, hu12_15])
                (by simp only [hu13, SymState.toState_getReg, sbTailJS.res, RegFile.get, E.eval, hu12_16])
                hu13Ci hu13Hi hu13Ebuf
            refine (SimRun.of_steps_val (top, mid) (Steps.of_eq (hstJ.trans hstEp) rfl rfl)).conseq (by decide) ?_
            rintro u14' res c3 ⟨rfl, rfl, rfl⟩ _
            refine ⟨hu14pc, hu14sp, hu14Ci, fun _ => ⟨hu14Hi, hu14Ebuf⟩, ?_, hmidDom,
              by subst hc1eq hc2aeq; simp only [ExecCost.add]
                 have hsum : pre + v = sgChainSteps l ci := by omega
                 have : (30 + ORACLE_QUERY_RISCV_CYCLES) * pre + (30 + ORACLE_QUERY_RISCV_CYCLES) * v =
                     (30 + ORACLE_QUERY_RISCV_CYCLES) * sgChainSteps l ci := by rw [← Nat.mul_add, hsum]
                 omega,
              hregs013.trans hregsEp (fun _ h => h) (fun _ h => h), ?_⟩
            · intro j hj
              have hdisjEp : ∀ off ≤ 24, ∀ r ∈ ([(0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
                  (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
                  r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                have := sgChainSlot_lt l s1Idx j hl (by rw [List.length_reverse, List.length_cons, hlenM] at hj; omega)
                rcases List.mem_cons.mp hr with rfl | h1
                · right; omega
                · simp at h1; subst h1; left; omega
              have hdisjRC : ∀ off ≤ 24, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
                  (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
                  r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                have := sgChainSlot_lt l s1Idx j hl (by rw [List.length_reverse, List.length_cons, hlenM] at hj; omega)
                rcases List.mem_cons.mp hr with rfl | h1
                · omega
                · simp at h1; subst h1; omega
              have hm := hu6Mids j hj
              exact ⟨by simpa [BitVec.add_zero] using (hmemEp _ (hdisjEp 0 (by decide))).trans ((hmem1213 _).trans ((hmemRC2 _ (hdisjRC 0 (by decide))).trans ((hu11_mem _).trans (by simpa [BitVec.add_zero] using hm.1)))),
                     (hmemEp _ (hdisjEp 8 (by decide))).trans ((hmem1213 _).trans ((hmemRC2 _ (hdisjRC 8 (by decide))).trans ((hu11_mem _).trans hm.2.1))),
                     (hmemEp _ (hdisjEp 16 (by decide))).trans ((hmem1213 _).trans ((hmemRC2 _ (hdisjRC 16 (by decide))).trans ((hu11_mem _).trans hm.2.2.1))),
                     (hmemEp _ (hdisjEp 24 (by decide))).trans ((hmem1213 _).trans ((hmemRC2 _ (hdisjRC 24 (by decide))).trans ((hu11_mem _).trans hm.2.2.2)))⟩
            · intro a ha
              have haEp : ∀ r ∈ ([(0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · exact ha _ (by simp)
                · simp at h1; subst h1; exact ha _ (by simp)
              have haRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · exact ha _ (by simp)
                · simp at h1; subst h1; exact ha _ (by simp)
              have haWN : ∀ r ∈ [(0x2000 + 32 * sgChainSlot l s1Idx ci, 0x2000 + 32 * sgChainSlot l s1Idx ci + 32)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; simp at hr; subst hr
                rcases sgChainSlot_in_layer l s1Idx ci hl hs1Lt hciLt with hEq | ⟨hLo, hHi⟩
                · have := ha (sgLayerS1Range l) (by simp); unfold sgLayerS1Range at this; omega
                · have := ha (sgLayerOthRange l) (by simp); unfold sgLayerOthRange at this; omega
              rw [hmemEp a haEp, hmem1213 a, hmemRC2 a haRC, hu11_mem a, hmem46 a haWN, hmemRC1 a haRC, hu3_mem a])
        refine hTail.conseq (by omega) ?_
        rintro u14 res c2 ⟨_, _, c2a, c2b, _, _, ⟨h1, h2, h3, h4, h5, h6, hcyc, h7, h8⟩, _, rfl⟩ _
        exact ⟨h1, h2, h3, h4, h5, h6, by simpa [ExecCost.add] using hcyc, h7, h8⟩)
    refine hAll.conseq (by omega) ?_
    rintro u14 res c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5, h6, hcyc, h7, h8⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6, by simpa [ExecCost.add] using hcyc, h7, h8⟩

private theorem sg_hbl_loop (skSeed : BitVec 128) (l tree targetLeaf leaf s1Idx : Nat)
    (hl : l < 4) (hleaf : leaf < htN l) (hs1Lt : s1Idx < htL l) (isTarget : Bool) (digits : Nat → Nat)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (rem : Nat) :
    ∀ (ci : Nat) (hrem : ci + rem = htL l) (cached : BitVec 128) (epsRev midsRev : List Node)
      (hlenE : (isTarget = false ∨ l < 3) → epsRev.length = ci)
      (hlenM : isTarget = true → midsRev.length = ci) (s : MachineState),
      s.pc = 0x256c#64 →
      s.getReg .x2 = sp - 48#64 →
      SgTreeRegs s l tree targetLeaf →
      (isTarget = true → s.getReg .x27 = BitVec.ofNat 64 s1Idx) →
      SkSeedAt s skSeed →
      (isTarget = true → SgDigitsAt s l digits) →
      s.getMem (sp - 32#64) = BitVec.ofNat 64 leaf →
      s.getMem (sp - 24#64) = BitVec.ofNat 64 (if isTarget then 1 else 0) →
      s.getMem (sp - 16#64) = BitVec.ofNat 64 ci →
      ((isTarget = false ∨ l < 3) → s.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse)) →
      ((isTarget = false ∨ l < 3) → EbufAt s epsRev.reverse) →
      (isTarget = true → SgMidsNarrAt s l s1Idx midsRev.reverse) →
      (isTarget = true → SgMidsDom l digits midsRev.reverse) →
      (ci % 2 = 1 → s.getMem ADDR_PRF_CACHE = cached.extractLsb' 0 64 ∧
                     s.getMem (ADDR_PRF_CACHE + 8#64) = cached.extractLsb' 64 64) →
      SimRun signImage s (sgWotsChains skSeed l tree leaf isTarget digits rem ci cached epsRev midsRev) (2100 * rem + 10)
        (fun t res c =>
          t.pc = 0x256c#64 ∧
          t.getReg .x2 = sp - 48#64 ∧
          t.getMem (sp - 16#64) = BitVec.ofNat 64 (htL l) ∧
          ((isTarget = false ∨ l < 3) →
            res.1.length = htL l ∧
            t.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask res.1) ∧
            EbufAt t res.1) ∧
          (isTarget = true → res.2.length = htL l ∧ SgMidsNarrAt t l s1Idx res.2 ∧ SgMidsDom l digits res.2) ∧
          c.cycles ≤ (310 + 160 * htWLo l) * rem + 10 ∧
          RegsPreserved sgLoopClob s t ∧
          MemEqOutside (sgLeafMemRanges l sp isTarget) s t) := by
  have hb := sgLayer_bounds l hl
  have hrb := sgLayerRanges_bounds l hl sp hspLo
  induction rem with
  | zero =>
    intro ci hrem cached epsRev midsRev hlenE hlenM s hpc hsp _ _ _ _ _ _ hmCi hmHi hEbuf hMids hMidsDom _
    have hciEq : ci = htL l := by omega
    subst hciEq
    refine (SimRun.of_steps_val (epsRev.reverse, midsRev.reverse) (Steps.refl s)).conseq (by decide) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hsp, hmCi, fun h => ⟨by rw [List.length_reverse]; exact hlenE h, hmHi h, hEbuf h⟩,
      fun h => ⟨by rw [List.length_reverse]; exact hlenM h, hMids h, hMidsDom h⟩,
      by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ rem' ih =>
    intro ci hrem cached epsRev midsRev hlenE hlenM s hpc hsp htr hs11 hsk hdig hmLeaf hmTgt hmCi hmHi hEbuf hMids hMidsDom hcache
    have hciLt : ci < htL l := by omega
    have hmxLt : sgChainSteps l ci ≤ htWLo l := by unfold sgChainSteps; split_ifs <;> omega
    have hseed := sg_hbl_seed_step skSeed l tree targetLeaf leaf ci hl hleaf hciLt sp hspLo hspHi hspAl
      cached s hpc hsp htr hsk hmLeaf hmCi hcache
    have hspDisjSeed : ∀ k, 8 ≤ k → k ≤ 48 →
        ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)),
          (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
      intro k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rcases List.mem_cons.mp hr with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · simp at h2; subst h2; omega
    have hstep := hseed.bind
      (ideal₂ := fun p =>
        let w0 := 7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
        let mx := sgChainSteps l ci
        if isTarget then
          let v := digits ci
          let pre := mx - v
          if l = 3 then do
            let mid ← chainComp w0 tree 1 0 pre p.1
            sgWotsChains skSeed l tree leaf true digits rem' (ci + 1) p.2 epsRev (mid :: midsRev)
          else do
            let mid ← chainComp w0 tree 1 0 pre p.1
            let top ← chainComp w0 tree 1 pre v mid
            sgWotsChains skSeed l tree leaf true digits rem' (ci + 1) p.2 (top :: epsRev) (mid :: midsRev)
        else do
          let top ← chainComp w0 tree 1 0 mx p.1
          sgWotsChains skSeed l tree leaf false digits rem' (ci + 1) p.2 (top :: epsRev) midsRev)
      (m₂ := 2040 + 2100 * rem' + 10)
      (P₂ := fun _ _ c1 t res c2 =>
        t.pc = 0x256c#64 ∧
        t.getReg .x2 = sp - 48#64 ∧
        t.getMem (sp - 16#64) = BitVec.ofNat 64 (htL l) ∧
        ((isTarget = false ∨ l < 3) →
          res.1.length = htL l ∧
          t.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask res.1) ∧
          EbufAt t res.1) ∧
        (isTarget = true → res.2.length = htL l ∧ SgMidsNarrAt t l s1Idx res.2 ∧ SgMidsDom l digits res.2) ∧
        c1.cycles + c2.cycles ≤ (310 + 160 * htWLo l) * (rem' + 1) + 10 ∧
        RegsPreserved sgLoopClob s t ∧
        MemEqOutside (sgLeafMemRanges l sp isTarget) s t)
      (by
        intro u2 p c1 ⟨hu2pc, hu2_14, hu2_15, hu2_16, hu2C0, hu2C8, hp1In, hcyc1, hregs02, hmem02⟩ _
        have hu2sp : u2.getReg .x2 = sp - 48#64 := (hregs02 .x2 (by decide)).trans hsp
        have hu2tr : SgTreeRegs u2 l tree targetLeaf :=
          sgTreeRegs_of_pres htr hregs02 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hu2Leaf : u2.getMem (sp - 32#64) = BitVec.ofNat 64 leaf := (hmem02 _ (hspDisjSeed 32 (by decide) (by decide))).trans hmLeaf
        have hu2Tgt : u2.getMem (sp - 24#64) = BitVec.ofNat 64 (if isTarget then 1 else 0) :=
          (hmem02 _ (hspDisjSeed 24 (by decide) (by decide))).trans hmTgt
        have hu2Ci : u2.getMem (sp - 16#64) = BitVec.ofNat 64 ci := (hmem02 _ (hspDisjSeed 16 (by decide) (by decide))).trans hmCi
        obtain ⟨u3, hstHdr, hu3pc, hu3_5, hu3_7, hu3_10, hu3_11, hu3_14, hu3_15, hu3_16, hu3_17, hregs23, hmem23⟩ :=
          sg_hbl_chain_hdr l tree targetLeaf leaf ci hl hleaf hciLt isTarget sp hspLo hspHi hspAl
            u2 hu2pc hu2sp hu2tr hu2Leaf hu2Tgt hu2Ci
        have hregs03 : RegsPreserved sgLoopClob s u3 := hregs02.trans hregs23 (fun _ h => h) (fun _ h => h)
        have hmem03 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] s u3 :=
          fun a ha => (hmem23 a).trans (hmem02 a ha)
        have hu3sp : u3.getReg .x2 = sp - 48#64 := (hregs03 .x2 (by decide)).trans hsp
        have hu3tr : SgTreeRegs u3 l tree targetLeaf :=
          sgTreeRegs_of_pres htr hregs03 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hu3sk : SkSeedAt u3 skSeed := skSeedAt_of_frame hsk hmem03
          (by
            intro r hr; rcases List.mem_cons.mp hr with rfl | h1
            · simp
            · rcases List.mem_cons.mp h1 with rfl | h2
              · simp
              · simp at h2; subst h2; simp)
          (by
            intro r hr; rcases List.mem_cons.mp hr with rfl | h1
            · simp
            · rcases List.mem_cons.mp h1 with rfl | h2
              · simp
              · simp at h2; subst h2; simp)
        have hu3C0 : u3.getMem ADDR_PRF_CACHE = p.2.extractLsb' 0 64 := (hmem23 _).trans hu2C0
        have hu3C8 : u3.getMem (ADDR_PRF_CACHE + 8#64) = p.2.extractLsb' 64 64 := (hmem23 _).trans hu2C8
        have hu3Ebuf : (isTarget = false ∨ l < 3) → EbufAt u3 epsRev.reverse := fun hor j hj => by
          have hdisj : ∀ off : Nat, off = 0 ∨ off = 8 →
              ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)),
                (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < r.1 ∨
                r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
            intro off hoff r hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hlenE hor; rw [List.length_reverse] at hj
            rcases List.mem_cons.mp hr with rfl | h1
            · right; simp [ADDR_EBUF]; omega
            · rcases List.mem_cons.mp h1 with rfl | h2
              · right; simp [ADDR_EBUF]; omega
              · simp at h2; subst h2; left; simp [ADDR_EBUF]; omega
          exact ⟨(hmem03 _ (hdisj 0 (Or.inl rfl))).trans (hEbuf hor j hj).1,
                 (hmem03 _ (hdisj 8 (Or.inr rfl))).trans (hEbuf hor j hj).2⟩
        cases isTarget
        · -- `isTarget = false`
          simp only [Bool.false_eq_true, ↓reduceIte] at hu3pc ⊢
          have hnt := sg_hbl_chain_nontgt l tree targetLeaf leaf ci hl hleaf hciLt p.1 epsRev
            (hlenE (Or.inl rfl)) sp hspLo hspHi hspAl u3 hu3pc hu3sp hu3_7 hu3_10 hu3_11
            (hu3_14.trans hu2_14) (hu3_15.trans hu2_15) (hu3_16.trans hu2_16) hu3_17
            ((hmem23 _).trans hu2Ci)
            ((hmem03 _ (hspDisjSeed 8 (by decide) (by decide))).trans (hmHi (Or.inl rfl)))
            (hu3Ebuf (Or.inl rfl))
          have hrec := (SimRun.steps_then hstHdr hnt).bind
            (ideal₂ := fun top => sgWotsChains skSeed l tree leaf false digits rem' (ci + 1) p.2 (top :: epsRev) midsRev)
            (m₂ := 2100 * rem' + 10)
            (P₂ := fun _ _ c2a t res c2b =>
              t.pc = 0x256c#64 ∧ t.getReg .x2 = sp - 48#64 ∧
              t.getMem (sp - 16#64) = BitVec.ofNat 64 (htL l) ∧
              ((false = false ∨ l < 3) → res.1.length = htL l ∧ t.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask res.1) ∧ EbufAt t res.1) ∧
              (false = true → res.2.length = htL l ∧ SgMidsNarrAt t l s1Idx res.2 ∧ SgMidsDom l digits res.2) ∧
              c1.cycles + (c2a.cycles + c2b.cycles) ≤ (310 + 160 * htWLo l) * (rem' + 1) + 10 ∧
              RegsPreserved sgLoopClob s t ∧ MemEqOutside (sgLeafMemRanges l sp false) s t)
            (by
              intro u4 top c2a ⟨cNT, ⟨hu4pc, hu4sp, hu4Ci, hu4Hi, hu4Ebuf, hcycNT, hregs34, hmem34⟩, _, hc2aeq⟩ _
              have hregs04 : RegsPreserved sgLoopClob s u4 := hregs03.trans hregs34 (fun _ h => h) (fun _ h => h)
              have hmem04 : MemEqOutside (sgLeafMemRanges l sp false) s u4 := fun a ha => by
                have ha34 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                  intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                  · exact ha _ (by simp [sgLeafMemRanges])
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ha _ (by simp [sgLeafMemRanges])
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ha _ (by simp [sgLeafMemRanges])
                      · simp at h3; subst h3; exact ha (sp.toNat - 16, sp.toNat) (by simp [sgLeafMemRanges])
                have ha03 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                  intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                  · exact ha _ (by simp [sgLeafMemRanges])
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ha _ (by simp [sgLeafMemRanges])
                    · simp at h2; subst h2; exact ha _ (by simp [sgLeafMemRanges])
                rw [hmem34 a ha34, hmem03 a ha03]
              have hdisj34sp : ∀ k, 24 ≤ k → k ≤ 48 →
                  ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
                    (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
                intro k hk1 hk2 r hr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
                rcases List.mem_cons.mp hr with rfl | h1; · right; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · right; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · right; omega
                simp at h3; subst h3; left; omega
              have hdisj34c : ∀ off : Nat, off = 0 ∨ off = 8 →
                  ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
                    (ADDR_PRF_CACHE + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (ADDR_PRF_CACHE + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                rcases List.mem_cons.mp hr with rfl | h1; · right; simp [ADDR_PRF_CACHE]; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · right; simp [ADDR_PRF_CACHE]; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · right; simp [ADDR_PRF_CACHE]; omega
                simp at h3; subst h3; left; simp [ADDR_PRF_CACHE]; omega
              have hih := ih (ci + 1) (by omega) p.2 (top :: epsRev) midsRev
                (fun _ => by simp [hlenE (Or.inl rfl)]) (fun h => by cases h) u4 hu4pc hu4sp
                (sgTreeRegs_of_pres hu3tr hregs34 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (fun h => by cases h)
                (skSeedAt_of_frame hu3sk hmem34
                  (by
                    intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                    · simp
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp
                        · simp at h3; subst h3; simp; omega)
                  (by
                    intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                    · simp
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp
                        · simp at h3; subst h3; simp; omega))
                (fun h => by cases h)
                ((hmem34 _ (hdisj34sp 32 (by decide) (by decide))).trans ((hmem23 _).trans hu2Leaf))
                ((hmem34 _ (hdisj34sp 24 (by decide) (by decide))).trans ((hmem23 _).trans hu2Tgt))
                hu4Ci (fun _ => hu4Hi) (fun _ => hu4Ebuf) (fun h => by cases h) (fun h => by cases h)
                (fun _ => ⟨by simpa [BitVec.add_zero] using (hmem34 _ (hdisj34c 0 (Or.inl rfl))).trans (by simpa [BitVec.add_zero] using hu3C0),
                           (hmem34 _ (hdisj34c 8 (Or.inr rfl))).trans hu3C8⟩)
              refine hih.conseq (le_refl _) ?_
              rintro t res c2b ⟨htpc, htsp, htCi, htE, htM, hcycRem, htRegs, htMem⟩ _
              exact ⟨htpc, htsp, htCi, htE, htM,
                by subst hc2aeq; simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *
                   have := Nat.mul_le_mul_left 160 hmxLt; rw [Nat.mul_succ]; omega,
                hregs04.trans htRegs (fun _ h => h) (fun _ h => h),
                fun a ha => (htMem a ha).trans (hmem04 a ha)⟩)
          refine hrec.conseq (by omega) ?_
          rintro t res c2 ⟨_, _, c2a, c2b, _, _, ⟨h1, h2, h3, h4, h5, hcyc, h6, h7⟩, _, rfl⟩ _
          exact ⟨h1, h2, h3, fun _ => h4 (Or.inl rfl), (fun h => False.elim h), by simpa [ExecCost.add] using hcyc, h6, h7⟩
        · -- `isTarget = true`
          simp only [↓reduceIte] at hu3pc ⊢
          have hu3dig : SgDigitsAt u3 l digits := sgDigitsAt_of_frame (hdig rfl) hl hmem03
            (by
              intro a ha1 ha2 r hr; rcases List.mem_cons.mp hr with rfl | h1
              · omega
              · rcases List.mem_cons.mp h1 with rfl | h2
                · omega
                · simp at h2; subst h2; omega)
          have hu3Mids : SgMidsNarrAt u3 l s1Idx midsRev.reverse := by
            intro j hj
            have hdisj : ∀ off ≤ 24, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)),
                (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
                r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
              intro off hoff r hr; right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              have := sgChainSlot_lt l s1Idx j hl (by rw [List.length_reverse, hlenM rfl] at hj; omega)
              rcases List.mem_cons.mp hr with rfl | h1; · omega
              rcases List.mem_cons.mp h1 with rfl | h2; · omega
              simp at h2; subst h2; omega
            have hm := hMids rfl j hj
            exact ⟨by simpa [BitVec.add_zero] using (hmem03 _ (hdisj 0 (by decide))).trans (by simpa [BitVec.add_zero] using hm.1),
                   (hmem03 _ (hdisj 8 (by decide))).trans hm.2.1,
                   (hmem03 _ (hdisj 16 (by decide))).trans hm.2.2.1,
                   (hmem03 _ (hdisj 24 (by decide))).trans hm.2.2.2⟩
          have htgt := sg_hbl_chain_tgt l tree targetLeaf leaf s1Idx ci hl hleaf hs1Lt hciLt digits p.1 hp1In epsRev midsRev
            (fun hlt => hlenE (Or.inr hlt)) (hlenM rfl) sp hspLo hspHi hspAl u3 hu3pc hu3sp hu3tr
            ((hregs03 .x27 (by decide)).trans (hs11 rfl)) hu3dig hu3_5 hu3_7 hu3_10 hu3_11
            (hu3_14.trans hu2_14) (hu3_15.trans hu2_15) (hu3_16.trans hu2_16) hu3_17
            ((hmem23 _).trans hu2Leaf) ((hmem23 _).trans hu2Ci)
            (fun hlt => (hmem03 _ (hspDisjSeed 8 (by decide) (by decide))).trans (hmHi (Or.inr hlt)))
            (fun hlt => hu3Ebuf (Or.inr hlt)) hu3Mids
          have hrec := (SimRun.steps_then hstHdr htgt).bind
            (ideal₂ := fun r => sgWotsChains skSeed l tree leaf true digits rem' (ci + 1) p.2
              (if l = 3 then epsRev else r.1 :: epsRev) (r.2 :: midsRev))
            (m₂ := 2100 * rem' + 10)
            (P₂ := fun _ _ c2a t res c2b =>
              t.pc = 0x256c#64 ∧ t.getReg .x2 = sp - 48#64 ∧
              t.getMem (sp - 16#64) = BitVec.ofNat 64 (htL l) ∧
              ((true = false ∨ l < 3) → res.1.length = htL l ∧ t.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask res.1) ∧ EbufAt t res.1) ∧
              (true = true → res.2.length = htL l ∧ SgMidsNarrAt t l s1Idx res.2 ∧ SgMidsDom l digits res.2) ∧
              c1.cycles + (c2a.cycles + c2b.cycles) ≤ (310 + 160 * htWLo l) * (rem' + 1) + 10 ∧
              RegsPreserved sgLoopClob s t ∧ MemEqOutside (sgLeafMemRanges l sp true) s t)
            (by
              intro u4 r c2a ⟨cT, ⟨hu4pc, hu4sp, hu4Ci, hu4E, hu4Mids, hr2Dom, hcycT, hregs34, hmem34⟩, _, hc2aeq⟩ _
              have hregs04 : RegsPreserved sgLoopClob s u4 := hregs03.trans hregs34 (fun _ h => h) (fun _ h => h)
              have hmem04 : MemEqOutside (sgLeafMemRanges l sp true) s u4 := fun a ha => by
                have ha34 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                  intro r hr; rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp [sgLeafMemRanges])
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp [sgLeafMemRanges])
                  rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp [sgLeafMemRanges])
                  rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp [sgLeafMemRanges])
                  rcases List.mem_cons.mp h4 with rfl | h5; · exact ha _ (by simp [sgLeafMemRanges])
                  simp at h5; subst h5; exact ha (sp.toNat - 16, sp.toNat) (by simp [sgLeafMemRanges])
                have ha03 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                  intro r hr; rcases List.mem_cons.mp hr with rfl | h1; · exact ha _ (by simp [sgLeafMemRanges])
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp [sgLeafMemRanges])
                  simp at h2; subst h2; exact ha _ (by simp [sgLeafMemRanges])
                rw [hmem34 a ha34, hmem03 a ha03]
              have hdisj34sp : ∀ k, 24 ≤ k → k ≤ 48 →
                  ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
                    (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
                intro k hk1 hk2 r hr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
                rcases List.mem_cons.mp hr with rfl | h1; · right; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · right; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · right; omega
                rcases List.mem_cons.mp h3 with rfl | h4; · right; omega
                rcases List.mem_cons.mp h4 with rfl | h5; · right; omega
                simp at h5; subst h5; left; omega
              have hdisj34c : ∀ off : Nat, off = 0 ∨ off = 8 →
                  ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), sgLayerS1Range l, sgLayerOthRange l, (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
                    (ADDR_PRF_CACHE + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (ADDR_PRF_CACHE + BitVec.ofNat 64 off).toNat := by
                intro off hoff r hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                rcases List.mem_cons.mp hr with rfl | h1; · right; simp [ADDR_PRF_CACHE]; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · right; simp [ADDR_PRF_CACHE]; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · right; simp [ADDR_PRF_CACHE]; omega
                rcases List.mem_cons.mp h3 with rfl | h4; · left; simp [ADDR_PRF_CACHE]; omega
                rcases List.mem_cons.mp h4 with rfl | h5; · left; simp [ADDR_PRF_CACHE]; omega
                simp at h5; subst h5; left; simp [ADDR_PRF_CACHE]; omega
              have hu4MidsDom : SgMidsDom l digits (r.2 :: midsRev).reverse := by
                intro j hj
                rw [List.reverse_cons, List.length_append, List.length_singleton, List.length_reverse, hlenM rfl] at hj
                by_cases hjc : j = ci
                · subst hjc
                  have hgd : (r.2 :: midsRev).reverse.getD j 0 = r.2 := by
                    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlenM rfl]),
                      List.length_reverse, hlenM rfl, Nat.sub_self, List.getElem?_cons_zero]; rfl
                  rw [hgd]; exact hr2Dom
                · have hjlt : j < midsRev.reverse.length := by rw [List.length_reverse, hlenM rfl]; omega
                  have hgd : (r.2 :: midsRev).reverse.getD j 0 = midsRev.reverse.getD j 0 := by
                    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
                  rw [hgd]; exact hMidsDom rfl j hjlt
              have hih := ih (ci + 1) (by omega) p.2 (if l = 3 then epsRev else r.1 :: epsRev) (r.2 :: midsRev)
                (fun hor => by
                  rcases hor with h | hlt
                  · cases h
                  · simp [show l ≠ 3 by omega, hlenE (Or.inr hlt)])
                (fun _ => by simp [hlenM rfl]) u4 hu4pc hu4sp
                (sgTreeRegs_of_pres hu3tr hregs34 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (fun _ => (hregs04 .x27 (by decide)).trans (hs11 rfl))
                (skSeedAt_of_frame hu3sk hmem34
                  (by
                    intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                    · simp
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · left; omega
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · left; omega
                            · simp at h5; subst h5; simp; omega)
                  (by
                    intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                    · simp
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · left; omega
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · left; omega
                            · simp at h5; subst h5; simp; omega))
                (fun _ => sgDigitsAt_of_frame hu3dig hl hmem34
                  (by
                    intro a ha1 ha2 r hr; rcases List.mem_cons.mp hr with rfl | h1
                    · omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · omega
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · omega
                            · simp at h5; subst h5; omega))
                ((hmem34 _ (hdisj34sp 32 (by decide) (by decide))).trans ((hmem23 _).trans hu2Leaf))
                ((hmem34 _ (hdisj34sp 24 (by decide) (by decide))).trans ((hmem23 _).trans hu2Tgt))
                hu4Ci
                (fun hor => by
                  rcases hor with h | hlt
                  · cases h
                  · simp only [show l ≠ 3 by omega, ↓reduceIte]; exact (hu4E hlt).1)
                (fun hor => by
                  rcases hor with h | hlt
                  · cases h
                  · simp only [show l ≠ 3 by omega, ↓reduceIte]; exact (hu4E hlt).2)
                (fun _ => hu4Mids)
                (fun _ => hu4MidsDom)
                (fun _ => ⟨by simpa [BitVec.add_zero] using (hmem34 _ (hdisj34c 0 (Or.inl rfl))).trans (by simpa [BitVec.add_zero] using hu3C0),
                           (hmem34 _ (hdisj34c 8 (Or.inr rfl))).trans hu3C8⟩)
              refine hih.conseq (le_refl _) ?_
              rintro t res c2b ⟨htpc, htsp, htCi, htE, htM, hcycRem, htRegs, htMem⟩ _
              exact ⟨htpc, htsp, htCi, htE, htM,
                by subst hc2aeq; simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *
                   have := Nat.mul_le_mul_left 160 hmxLt; rw [Nat.mul_succ]; omega,
                hregs04.trans htRegs (fun _ h => h) (fun _ h => h),
                fun a ha => (htMem a ha).trans (hmem04 a ha)⟩)
          have hbindT :
              (let w0 := 7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
               let mx := sgChainSteps l ci
               let v := digits ci
               let pre := mx - v
               (if l = 3 then do let mid ← chainComp w0 tree 1 0 pre p.1; pure ((0 : Node), mid)
                else do let mid ← chainComp w0 tree 1 0 pre p.1; let top ← chainComp w0 tree 1 pre v mid; pure (top, mid)) >>= fun r =>
                 sgWotsChains skSeed l tree leaf true digits rem' (ci + 1) p.2 (if l = 3 then epsRev else r.1 :: epsRev) (r.2 :: midsRev)) =
              (let w0 := 7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
               let mx := sgChainSteps l ci
               let v := digits ci
               let pre := mx - v
               if l = 3 then do
                 let mid ← chainComp w0 tree 1 0 pre p.1
                 sgWotsChains skSeed l tree leaf true digits rem' (ci + 1) p.2 epsRev (mid :: midsRev)
               else do
                 let mid ← chainComp w0 tree 1 0 pre p.1
                 let top ← chainComp w0 tree 1 pre v mid
                 sgWotsChains skSeed l tree leaf true digits rem' (ci + 1) p.2 (top :: epsRev) (mid :: midsRev)) := by
            by_cases hl3' : l = 3 <;> simp [hl3', bind_assoc]
          rw [hbindT] at hrec
          refine hrec.conseq (by omega) ?_
          rintro t res c2 ⟨_, _, c2a, c2b, _, _, ⟨h1, h2, h3, h4, h5, hcyc, h6, h7⟩, _, rfl⟩ _
          exact ⟨h1, h2, h3, h4, fun _ => h5 rfl, by simpa [ExecCost.add] using hcyc, h6, h7⟩)
    refine hstep.conseq (by omega) ?_
    rintro t res c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5, hcyc, h6, h7⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, by simpa [ExecCost.add] using hcyc, h6, h7⟩

/-! ## 8. PK Hash Epilogue (`0x256c -> ret`) & Main `sgHtBuildLeaf_spec` -/

private theorem sg_hbl_epilogue (raVal s11Val sp : Word)
    (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x27f8#64) (hsp : s.getReg .x2 = sp - 48#64)
    (hmRa : s.getMem (sp - 48#64) = raVal) (hmS11 : s.getMem (sp - 40#64) = s11Val) :
    ∃ t : MachineState,
      Steps signImage s 4 4 t ∧
      t.pc = raVal &&& ~~~1#64 ∧
      t.getReg .x1 = raVal ∧
      t.getReg .x2 = sp ∧
      t.getReg .x27 = s11Val ∧
      t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x15 = s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x16 ∧
      RegsPreserved [.x1, .x2, .x27] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsp8 : (sp - 48#64) + 8#64 = sp - 40#64 := sg_sp_sub48_add_off sp 8 40 (by omega) (by decide) (by decide)
  have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsub : CodeAt signImage 0x27f8#64 sbEpi := hbl_code_sub (lo := 175) (len := 3) (by decide)
  have hobl : sbEpiS.res.obligs s := by
    simp only [Result.obligs, sbEpiS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero, hsp8]
    exact ⟨hvalSub 40 (by decide) (by decide) (by decide), hvalSub 48 (by decide) (by decide) (by decide)⟩
  have hst : Steps signImage s 3 3 (sbEpiS.res.st.toState s (sbEpiS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbEpiS hsub s hpc hobl) rfl rfl
  set u := sbEpiS.res.st.toState s (sbEpiS.res.pc.eval s) with hu
  have hupc : u.pc = 0x2804#64 := by simp only [hu, SymState.toState_pc, sbEpiS.res, E.eval]
  have hret := hbl_ret_178 u hupc
  have hregs : RegsPreserved [.x1, .x2, .x27] s u := SymState.regsPreserved sbEpiP s _
  have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil sbEpiNil s _
  have hu1 : u.getReg .x1 = raVal := by
    simp only [hu, SymState.toState_getReg, sbEpiS.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero, hmRa]
  have hu2 : u.getReg .x2 = sp := by
    simp only [hu, SymState.toState_getReg, sbEpiS.res, RegFile.get, E.eval, BinOp.eval, hsp, sg_sp_sub_add48 sp (by omega)]
  have hu27 : u.getReg .x27 = s11Val := by
    simp only [hu, SymState.toState_getReg, sbEpiS.res, RegFile.get, E.eval, BinOp.eval, hsp, hsp8, hmS11]
  exact ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [hu1],
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC, hu2],
    by rw [MachineState.getReg_setPC, hu27],
    by rw [MachineState.getReg_setPC, hregs .x14 (by decide)],
    by rw [MachineState.getReg_setPC, hregs .x15 (by decide)],
    by rw [MachineState.getReg_setPC, hregs .x16 (by decide)],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregs r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmem a⟩

private theorem sg_hbl_pk (l tree targetLeaf leaf : Nat) (hl : l < 4) (hleaf : leaf < htN l)
    (isTarget : Bool) (eps mids : List Node)
    (raVal s11Val sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x256c#64) (hsp : s.getReg .x2 = sp - 48#64)
    (htr : SgTreeRegs s l tree targetLeaf)
    (hmRa : s.getMem (sp - 48#64) = raVal) (hmS11 : s.getMem (sp - 40#64) = s11Val)
    (hmLeaf : s.getMem (sp - 32#64) = BitVec.ofNat 64 leaf)
    (hmTgt : s.getMem (sp - 24#64) = BitVec.ofNat 64 (if isTarget then 1 else 0))
    (hmCi : s.getMem (sp - 16#64) = BitVec.ofNat 64 (htL l))
    (hE : (isTarget = false ∨ l < 3) →
      eps.length = htL l ∧ s.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask eps) ∧ EbufAt s eps) :
    SimRun signImage s
      (if isTarget && l = 3 then pure ((0 : Node), mids)
       else do let ans ← HashSpec.query (sgWotsPkQuery l tree leaf eps); pure (merkleNodeOf ans, mids)) 350
      (fun t res c =>
        res.2 = mids ∧
        t.pc = raVal &&& ~~~1#64 ∧
        t.getReg .x1 = raVal ∧
        t.getReg .x2 = sp ∧
        t.getReg .x27 = s11Val ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (¬ (isTarget && l = 3) → InMerkle res.1) ∧
        c.cycles ≤ 1150 ∧
        RegsPreserved (.x1 :: .x2 :: .x27 :: sgClob) s t ∧
        MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hb := sgLayer_bounds l hl
  have hsp16 : (sp - 48#64) + 16#64 = sp - 32#64 := sg_sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)
  have hsp24 : (sp - 48#64) + 24#64 = sp - 24#64 := sg_sp_sub48_add_off sp 24 24 (by omega) (by decide) (by decide)
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := sg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hsp40 : (sp - 48#64) + 40#64 = sp - 8#64  := sg_sp_sub48_add_off sp 40 8  (by omega) (by decide) (by decide)
  have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  -- Exit loop at `0x256c -> 0x2748`
  have hsubChk : CodeAt signImage 0x256c#64 sbChk := hbl_code_sub (lo := 12) (len := 2) (by decide)
  have hoblChk : sbChkS.res.obligs s := by
    simp only [Result.obligs, sbChkS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hsp32]
    exact hvalSub 16 (by decide) (by decide) (by decide)
  have hstChk : Steps signImage s 2 2 (sbChkS.res.st.toState s (sbChkS.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound sbChkS hsubChk s hpc hoblChk) rfl rfl
  set u0 := sbChkS.res.st.toState s (sbChkS.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x2748#64 := by
    simp only [hu0, SymState.toState_pc, sbChkS.res, E.eval, CmpOp.eval, BinOp.eval, hsp, hsp32, hmCi, htr.2.2.2.1]
    have hlt : BitVec.ult (BitVec.ofNat 64 (htL l)) (BitVec.ofNat 64 (htL l)) = false := by simp [BitVec.ult]
    simp [hlt]
  have hregs0 : RegsPreserved sgLoopClob s u0 := SymState.regsPreserved sbChkP s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sbChkNil s _
  have hu0sp : u0.getReg .x2 = sp - 48#64 := (hregs0 .x2 (by decide)).trans hsp
  have hsubC0 : CodeAt signImage 0x2748#64 sbPkChk0 := hbl_code_sub (lo := 131) (len := 2) (by decide)
  have hoblC0 : sbPkChk0S.res.obligs u0 := by
    simp only [Result.obligs, sbPkChk0S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0sp, hsp24]
    exact hvalSub 24 (by decide) (by decide) (by decide)
  have hstC0 : Steps signImage u0 2 2 (sbPkChk0S.res.st.toState u0 (sbPkChk0S.res.pc.eval u0)) :=
    Steps.of_eq (symRun_sound sbPkChk0S hsubC0 u0 hu0pc hoblC0) rfl rfl
  set u1 := sbPkChk0S.res.st.toState u0 (sbPkChk0S.res.pc.eval u0) with hu1
  have hregs01 : RegsPreserved sgLoopClob s u1 := hregs0.trans (SymState.regsPreserved sbPkChk0P u0 _) (fun _ h => h) (fun _ h => h)
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sbPkChk0Nil u0 _ a).trans (hmem0 a)
  -- Helper: from `0x2768`, run 6-block `H_wots_pk` + `hout_red` + `sg_hbl_epilogue`
  have hrunPk : ∀ (v0 : MachineState) (k0 : Nat), k0 ≤ 6 → Steps signImage s k0 k0 v0 →
      v0.pc = 0x2768#64 → RegsPreserved sgLoopClob s v0 → (∀ a, v0.getMem a = s.getMem a) →
      (isTarget = false ∨ l < 3) →
      SimRun signImage s
        (do let ans ← HashSpec.query (sgWotsPkQuery l tree leaf eps); pure (merkleNodeOf ans, mids)) 350
        (fun t res c =>
          res.2 = mids ∧
          t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧ t.getReg .x27 = s11Val ∧
          t.getReg .x14 = nodeLo0 res.1 ∧ t.getReg .x15 = nodeLo1 res.1 ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          (¬ (isTarget && l = 3) → InMerkle res.1) ∧
          c.cycles ≤ 1150 ∧
          RegsPreserved (.x1 :: .x2 :: .x27 :: sgClob) s t ∧ MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t) := by
    intro v0 k0 hk0 hst0 hv0pc hregsV0 hmemV0 hor
    obtain ⟨heLen, hmHi, hEbuf⟩ := hE hor
    have hv0sp : v0.getReg .x2 = sp - 48#64 := (hregsV0 .x2 (by decide)).trans hsp
    have hv0tr : SgTreeRegs v0 l tree targetLeaf :=
      sgTreeRegs_of_pres htr hregsV0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsubPre : CodeAt signImage 0x2768#64 sbPkPre := hbl_code_sub (lo := 139) (len := 17) (by decide)
    have hoblPre : sbPkPreS.res.obligs v0 := by
      simp only [Result.obligs, sbPkPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv0sp, hsp16, hsp40]
      exact ⟨hvalSub 8 (by decide) (by decide) (by decide), hvalSub 32 (by decide) (by decide) (by decide)⟩
    have hstPre : Steps signImage v0 17 17 (sbPkPreS.res.st.toState v0 (sbPkPreS.res.pc.eval v0)) :=
      Steps.of_eq (symRun_sound sbPkPreS hsubPre v0 hv0pc hoblPre) rfl rfl
    set v1 := sbPkPreS.res.st.toState v0 (sbPkPreS.res.pc.eval v0) with hv1
    have hv1pc : v1.pc = 0x27ac#64 := by simp only [hv1, SymState.toState_pc, sbPkPreS.res, E.eval]
    have hregsPre : RegsPreserved sgLoopClob v0 v1 := SymState.regsPreserved sbPkPreP v0 _
    have hmemPre : MemEqOutside [(0x1000, 0x1010)] v0 v1 := SymState.memEqOutside v0 _ (by
      intro kv hkv addr had; have hdisj := had (0x1000, 0x1010) List.mem_cons_self
      simp only [sbPkPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
    have hmaskLt : kgNodesHiMask eps < 2 ^ 23 := by
      have := kgNodesHiMask_lt eps; rw [heLen] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hb.2.1)
    have hv1H0 : v1.getMem ADDR_HBUF = BitVec.ofNat 64 (8 + l * 2 ^ 8 + leaf * 2 ^ 12 + kgNodesHiMask eps * 2 ^ 24) := by
      simp only [hv1, SymState.toState_getMem, sbPkPreS.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hv0sp, hsp16, hsp40, hmemV0, hmLeaf, hmHi, hv0tr.1,
        if_neg (by decide : (0x1000#64 : Word) ≠ 0x1008#64), ite_true,
        show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
        show (24#64 : Word).toNat % 64 = 24 from rfl]
      rw [kg_or_shift (by decide) (by decide) (by omega),
          kg_or_shift (by omega) (by decide) (by omega),
          kg_or_shift (by omega) (by decide) (by omega)]
    have hv1H8 : v1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
      simp only [hv1, SymState.toState_getMem, sbPkPreS.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + 8#64 = 0x1008#64) from rfl, ite_true, hv0tr.2.1]
    have hsh4 : 0x1010#64 + (BitVec.ofNat 64 (htL l) <<< 4) = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * htL l)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ADDR_HBUF]; omega
    obtain ⟨v2, hstCp, hv2pc, hv2_5, hv2_7, hv2Cp, hregsCp, hmemCp⟩ :=
      sg_hbl_copy_loop (2 * htL l) (by omega) (by omega) (2 * htL l) (by omega) (le_refl _) v1 hv1pc
        (by simp only [hv1, SymState.toState_getReg, sbPkPreS.res, RegFile.get, E.eval, ADDR_HBUF])
        (by simp only [hv1, SymState.toState_getReg, sbPkPreS.res, RegFile.get, E.eval, ADDR_EBUF]; simp)
        (by simp only [hv1, SymState.toState_getReg, sbPkPreS.res, RegFile.get, E.eval, ADDR_HBUF]; simp)
        (by simp only [hv1, SymState.toState_getReg, sbPkPreS.res, RegFile.get, E.eval, BinOp.eval, hv0tr.2.2.2.1,
              show (4#64 : Word).toNat % 64 = 4 from rfl]; rw [BitVec.add_comm]; exact hsh4)
    -- `sbZpChk` + optional `sg_hbl_zpad_loop` -> `v3` at `0x27d4`
    have hsubZC : CodeAt signImage 0x27c0#64 sbZpChk := hbl_code_sub (lo := 161) (len := 2) (by decide)
    have hstZC : Steps signImage v2 2 2 (sbZpChkS.res.st.toState v2 (sbZpChkS.res.pc.eval v2)) :=
      Steps.of_eq (symRun_sound sbZpChkS hsubZC v2 hv2pc trivial) rfl rfl
    set v2b := sbZpChkS.res.st.toState v2 (sbZpChkS.res.pc.eval v2) with hv2b
    have hregsZC : RegsPreserved sgLoopClob v2 v2b := SymState.regsPreserved sbZpChkP v2 _
    have hmemZC : ∀ a, v2b.getMem a = v2.getMem a := SymState.memEq_of_nil sbZpChkNil v2 _
    have hzp : ∃ v3 : MachineState, ∃ kZ ≤ 18,
        Steps signImage v2b kZ kZ v3 ∧ v3.pc = 0x27d4#64 ∧ v3.getReg .x5 = ADDR_HBUF ∧
        (∀ j, 2 * htL l ≤ j → j < 46 → v3.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * j)) = 0#64) ∧
        RegsPreserved sgLoopClob v2b v3 ∧ MemEqOutside [(0x1010 + 16 * htL l, 0x1180)] v2b v3 := by
      by_cases hfull : 2 * htL l = 46
      · have hv2bpc : v2b.pc = 0x27d4#64 := by
          simp only [hv2b, SymState.toState_pc, sbZpChkS.res, E.eval, CmpOp.eval, BinOp.eval, hv2_5, hv2_7, hfull]
          have hge : (!BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 46)) (ADDR_HBUF + 384#64)) = true := by decide
          simp [hge]
        exact ⟨v2b, 0, by decide, Steps.refl v2b, hv2bpc,
          by simp only [hv2b, SymState.toState_getReg, sbZpChkS.res, RegFile.get, E.eval, hv2_5],
          fun j hj1 hj2 => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
      · have hlt46 : 2 * htL l < 46 := by omega
        have hv2bpc : v2b.pc = 0x27c8#64 := by
          simp only [hv2b, SymState.toState_pc, sbZpChkS.res, E.eval, CmpOp.eval, BinOp.eval, hv2_5, hv2_7]
          have hge : (!BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * htL l))) (ADDR_HBUF + 384#64)) = false := by
            simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF, Bool.not_eq_false', decide_eq_true_eq]; omega
          simp [hge]
        obtain ⟨v3, hstZ, hv3pc, hv3_5, hv3Zp, hregsZ, hmemZ⟩ := sg_hbl_zpad_loop (46 - 2 * htL l) (by omega) (by omega) v2b hv2bpc
          (by simp only [hv2b, SymState.toState_getReg, sbZpChkS.res, RegFile.get, E.eval, hv2_5])
          (by simp only [hv2b, SymState.toState_getReg, sbZpChkS.res, RegFile.get, E.eval, hv2_7,
                show 384 - 8 * (46 - 2 * htL l) = 16 + 8 * (2 * htL l) by omega])
          (by simp only [hv2b, SymState.toState_getReg, sbZpChkS.res, RegFile.get, E.eval, BinOp.eval, hv2_5])
        exact ⟨v3, 3 * (46 - 2 * htL l), by omega, hstZ, hv3pc, hv3_5,
          fun j hj1 hj2 => hv3Zp j (by omega) hj2, hregsZ,
          by simpa [show 0x1000 + (384 - 8 * (46 - 2 * htL l)) = 0x1010 + 16 * htL l by omega] using hmemZ⟩
    obtain ⟨v3, kZ, hkZ, hstZ, hv3pc, hv3_5, hv3Zp, hregsZ, hmemZ⟩ := hzp
    -- `sbPkHash` (5 insns) + `ecall` (`off=171`)
    have hsubPH : CodeAt signImage 0x27d4#64 sbPkHash := hbl_code_sub (lo := 166) (len := 5) (by decide)
    have hstPH : Steps signImage v3 5 5 (sbPkHashS.res.st.toState v3 (sbPkHashS.res.pc.eval v3)) :=
      Steps.of_eq (symRun_sound sbPkHashS hsubPH v3 hv3pc trivial) rfl rfl
    set v4 := sbPkHashS.res.st.toState v3 (sbPkHashS.res.pc.eval v3) with hv4
    have hv4pc : v4.pc = 0x27e8#64 := by simp only [hv4, SymState.toState_pc, sbPkHashS.res, E.eval]
    have hregsPH : RegsPreserved sgLoopClob v3 v4 := SymState.regsPreserved sbPkHashP v3 _
    have hmemPH : ∀ a, v4.getMem a = v3.getMem a := SymState.memEq_of_nil sbPkHashNil v3 _
    have hf_ec : fetch signImage v4 = some (.base .ECALL) := hbl_ecall_at (lo := 171) (by decide) hbl_w171 v4 hv4pc
    have hv4_5 : v4.getReg .x5 = 0#64 := by simp only [hv4, SymState.toState_getReg, sbPkHashS.res, RegFile.get, E.eval]
    have hv4_10 : v4.getReg .x10 = ADDR_HBUF := by simp only [hv4, SymState.toState_getReg, sbPkHashS.res, RegFile.get, E.eval, hv3_5]
    have hv4_11 : v4.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by simp only [hv4, SymState.toState_getReg, sbPkHashS.res, RegFile.get, E.eval]
    have hv4_12 : v4.getReg .x12 = ADDR_HOUT := by simp only [hv4, SymState.toState_getReg, sbPkHashS.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid v4 = true :=
      hashArgumentsValid_of v4 ADDR_HBUF ADDR_HOUT 6 hv4_10 hv4_11 hv4_12 (by decide)
        (by decide) (by simp [ADDR_HBUF, MEMORY_BYTES]) (by decide) (by simp [ADDR_HOUT, MEMORY_BYTES])
    have hq : hashInput v4 = sgWotsPkQuery l tree leaf eps := by
      rw [hashInput_eq_mkQuery v4 ADDR_HBUF 6 (by decide) hv4_10 hv4_11 (by decide) (by simp [ADDR_HBUF])]
      apply mkQuery_congr; intro k hk
      rw [hmemPH]
      by_cases hk0 : k = 0
      · subst hk0
        have hdisjZ : ∀ r ∈ [(0x1010 + 16 * htL l, 0x1180)], (ADDR_HBUF + BitVec.ofNat 64 0).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 0).toNat := by
          intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF]; omega
        have hdisjC : ∀ r ∈ [(0x1010 + 8 * (2 * htL l - 2 * htL l), 0x1010 + 8 * (2 * htL l))], (ADDR_HBUF + BitVec.ofNat 64 0).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 0).toNat := by
          intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF]
        rw [hmemZ _ hdisjZ, hmemZC, hmemCp _ hdisjC]; simpa [BitVec.add_zero] using hv1H0
      · by_cases hk1 : k = 1
        · subst hk1
          have hdisjZ : ∀ r ∈ [(0x1010 + 16 * htL l, 0x1180)], (ADDR_HBUF + BitVec.ofNat 64 8).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 8).toNat := by
            intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF]; omega
          have hdisjC : ∀ r ∈ [(0x1010 + 8 * (2 * htL l - 2 * htL l), 0x1010 + 8 * (2 * htL l))], (ADDR_HBUF + BitVec.ofNat 64 8).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 8).toNat := by
            intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF]
          rw [hmemZ _ hdisjZ, hmemZC, hmemCp _ hdisjC]; simpa [hk0] using hv1H8
        · simp only [hk0, hk1, ↓reduceIte]
          set j := k - 2
          have hj46 : j < 46 := by omega
          have hkEq : 8 * k = 16 + 8 * j := by omega
          rw [hkEq]
          by_cases hjLim : j < 2 * htL l
          · have hciLt : j / 2 < eps.length := by omega
            have hdisjZ : ∀ r ∈ [(0x1010 + 16 * htL l, 0x1180)],
                (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * j)).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * j)).toNat := by
              intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega
            have hdisjPre : ∀ r ∈ [(0x1000, 0x1010)],
                (ADDR_EBUF + BitVec.ofNat 64 (8 * j)).toNat < r.1 ∨ r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (8 * j)).toNat := by
              intro r hr; simp at hr; subst hr; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega
            rw [hmemZ _ hdisjZ, hmemZC, hv2Cp j hjLim (by omega), hmemPre _ hdisjPre, hmemV0]
            simp only [hciLt, ↓reduceIte]
            by_cases hev : j % 2 = 0
            · simp only [hev, ↓reduceIte, show 8 * j = 16 * (j / 2) by omega]; exact (hEbuf (j / 2) hciLt).1
            · simp only [hev, ↓reduceIte, show 8 * j = 16 * (j / 2) + 8 by omega]; exact (hEbuf (j / 2) hciLt).2
          · have hciGe : ¬ (j / 2 < eps.length) := by omega
            simp only [hciGe, ↓reduceIte]; exact hv3Zp j (by omega) hj46
    have hregs04 : RegsPreserved sgLoopClob s v4 :=
      (((hregsV0.trans hregsPre (fun _ h => h) (fun _ h => h)).trans hregsCp (fun _ h => h) (fun _ h => h)).trans
        hregsZC (fun _ h => h) (fun _ h => h)).trans (hregsZ.trans hregsPH (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hmem04 : MemEqOutside [(0x1000, 0x1180)] s v4 := fun a ha => by
      have haAll := ha (0x1000, 0x1180) List.mem_cons_self
      have hZ : ∀ r ∈ [(0x1010 + 16 * htL l, 0x1180)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by intro r hr; simp at hr; subst hr; omega
      have hC : ∀ r ∈ [(0x1010 + 8 * (2 * htL l - 2 * htL l), 0x1010 + 8 * (2 * htL l))], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
        intro r hr; simp at hr; subst hr; omega
      have hP : ∀ r ∈ [(0x1000, 0x1010)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by intro r hr; simp at hr; subst hr; omega
      rw [hmemPH a, hmemZ a hZ, hmemZC a, hmemCp a hC, hmemPre a hP, hmemV0 a]
    have hst04 : Steps signImage s (k0 + 17 + 5 * (2 * htL l) + 2 + kZ + 5) (k0 + 17 + 5 * (2 * htL l) + 2 + kZ + 5) v4 :=
      Steps.of_eq (((((hst0.trans hstPre).trans hstCp).trans hstZC).trans hstZ).trans hstPH) (by omega) (by omega)
    have hhash := SimRun.of_hash hf_ec hv4_5 hhv hq
    have hrun := (SimRun.steps_then hst04 hhash).bind
      (ideal₂ := fun ans => pure (merkleNodeOf ans, mids)) (m₂ := 30)
      (P₂ := fun _ _ c1 t res c2 =>
        res.2 = mids ∧
        t.pc = raVal &&& ~~~1#64 ∧ t.getReg .x1 = raVal ∧ t.getReg .x2 = sp ∧ t.getReg .x27 = s11Val ∧
        t.getReg .x14 = nodeLo0 res.1 ∧ t.getReg .x15 = nodeLo1 res.1 ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (¬ (isTarget && l = 3) → InMerkle res.1) ∧
        c1.cycles + c2.cycles ≤ 1150 ∧
        RegsPreserved (.x1 :: .x2 :: .x27 :: sgClob) s t ∧ MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t)
      (by
        intro v5 ans c1 ⟨cH, ⟨hv5eq, hcHeq⟩, _, hc1eq⟩ _
        subst hv5eq
        have hv5pc : (writeHash v4 ans).pc = 0x27ec#64 := by change v4.pc + 4#64 = _; rw [hv4pc]; decide
        have hsubR : CodeAt signImage 0x27ec#64 sbRedPre := hbl_code_sub (lo := 172) (len := 2) (by decide)
        have hstR : Steps signImage (writeHash v4 ans) 2 2
            (sbRedPreS.res.st.toState (writeHash v4 ans) (sbRedPreS.res.pc.eval (writeHash v4 ans))) :=
          Steps.of_eq (symRun_sound sbRedPreS hsubR (writeHash v4 ans) hv5pc trivial) rfl rfl
        set v6 := sbRedPreS.res.st.toState (writeHash v4 ans) (sbRedPreS.res.pc.eval (writeHash v4 ans)) with hv6
        have hv6pc : v6.pc = 0x27f4#64 := by simp only [hv6, SymState.toState_pc, sbRedPreS.res, E.eval]
        have hregsR : RegsPreserved sgLoopClob (writeHash v4 ans) v6 := SymState.regsPreserved sbRedPreP _ _
        have hmemR : ∀ a, v6.getMem a = (writeHash v4 ans).getMem a := SymState.memEq_of_nil sbRedPreNil _ _
        have hjalHR := hbl_jal_ra_at (lo := 174) (w := 0xb8dfe0ef#32) (off := 0x1feb8c#21) (by decide) hbl_w174 rfl v6 hv6pc
        set v7 := (v6.setReg .x1 (v6.pc + 4#64)).setPC (v6.pc + signExtend21 0x1feb8c#21) with hv7
        have hv7_reg : ∀ r : Reg, r ≠ .x1 → v7.getReg r = v6.getReg r := fun r hr => by
          rw [hv7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hv7_mem : ∀ a, v7.getMem a = (writeHash v4 ans).getMem a := fun a => by
          rw [hv7, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemR a]
        have hv7pc : v7.pc = SG_PC_hout_red := by
          change v6.pc + signExtend21 0x1feb8c#21 = SG_PC_hout_red; rw [hv6pc, SG_PC_hout_red]; decide
        have hv7_1 : v7.getReg .x1 = 0x27f8#64 := by
          rw [hv7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hv6pc]; decide
        have hwh := writeHash_getMem_eq v4 ans; rw [hv4_12] at hwh
        obtain ⟨v8, hstHR, hv8pc, hv8_14, hv8_15, hv8_16, hregsHR, hmemHR⟩ :=
          houtRed_merkle_spec codeAt_houtRed_sign v7 hv7pc ans
            (by rw [hv7_mem]; exact hwh.1) (by rw [hv7_mem]; exact hwh.2.1) (by rw [hv7_mem]; exact hwh.2.2.1)
            (by rw [hv7_reg .x10 (by decide)]; simp only [hv6, SymState.toState_getReg, sbRedPreS.res, RegFile.get, E.eval])
            (by rw [hv7_reg .x11 (by decide)]; simp only [hv6, SymState.toState_getReg, sbRedPreS.res, RegFile.get, E.eval])
        have hsubHR : ∀ r, r ∈ houtRedClob → r ∈ sgLoopClob := by decide
        have hregs08 : RegsPreserved sgLoopClob s v8 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by simp [sgLoopClob, h])
          rw [hregsHR r (fun hm => hr (hsubHR r hm)), hv7_reg r hr1, hregsR r hr, writeHash_getReg, hregs04 r hr]
        have hmem08 : MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s v8 := fun a ha => by
          have haH := ha (0x1200, 0x1220) (by simp)
          have haB : ∀ r ∈ [(0x1000, 0x1180)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by intro r hr; simp at hr; subst hr; exact ha _ List.mem_cons_self
          have hwne : (writeHash v4 ans).getMem a = v4.getMem a := writeHash_getMem_ne v4 ans a
            (by rw [hv4_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
            (by rw [hv4_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
            (by rw [hv4_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
            (by rw [hv4_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
          rw [hmemHR a, hv7_mem a, hwne, hmem04 a haB]
        have hdisjSp : ∀ k, 8 ≤ k → k ≤ 48 →
            ∀ r ∈ ([(0x1000, 0x1180), (0x1200, 0x1220)] : List (Nat × Nat)),
              (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
          intro k hk1 hk2 r hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases List.mem_cons.mp hr with rfl | h1
          · omega
          · simp at h1; subst h1; omega
        obtain ⟨t, hstEpi, htpc, ht1, ht2, ht27, ht14, ht15, ht16, hregsEpi, hmemEpi⟩ :=
          sg_hbl_epilogue raVal s11Val sp hspLo hspHi hspAl v8 (by rw [hv8pc, hv7_1]; decide)
            ((hregs08 .x2 (by decide)).trans hsp)
            ((hmem08 _ (hdisjSp 48 (by decide) (by decide))).trans hmRa)
            ((hmem08 _ (hdisjSp 40 (by decide) (by decide))).trans hmS11)
        refine (SimRun.of_steps_val (merkleNodeOf ans, mids)
          (Steps.of_eq (((hstR.trans hjalHR).trans hstHR).trans hstEpi) rfl rfl)).conseq (by decide) ?_
        rintro t' res c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨rfl, htpc, ht1, ht2, ht27, ht14.trans hv8_14, ht15.trans hv8_15, ht16.trans hv8_16,
          fun _ => inMerkle_merkleNodeOf ans,
          by subst hcHeq hc1eq; have hbq : (sgWotsPkQuery l tree leaf eps).blocks = 6 := rfl
             simp only [ExecCost.add, hbq, ORACLE_QUERY_RISCV_CYCLES]; omega,
          fun r hr => by
            rw [hregsEpi r (by intro hm; simp at hm; rcases hm with rfl | rfl | rfl <;> exact hr (by simp)),
              hregs08 r (by
                intro hm; rcases List.mem_cons.mp hm with rfl | hm'
                · exact hr (by simp)
                · exact hr (by simp [hm']))],
          fun a ha => (hmemEpi a).trans (hmem08 a ha)⟩)
    refine hrun.conseq (by omega) ?_
    rintro t res c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcyc, h10, h11⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by simpa [ExecCost.add] using hcyc, h10, h11⟩
  -- Now dispatch on `isTarget` and `l = 3`
  cases isTarget
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hu1pc : u1.pc = 0x2768#64 := by
      simp only [hu1, SymState.toState_pc, sbPkChk0S.res, E.eval, CmpOp.eval, BinOp.eval, hu0sp, hsp24, hmem0, hmTgt]; decide
    simpa using hrunPk u1 4 (by decide) (Steps.of_eq (hstChk.trans hstC0) rfl rfl) hu1pc hregs01 hmem01 (Or.inl rfl)
  · have hu1pc : u1.pc = 0x2750#64 := by
      simp only [hu1, SymState.toState_pc, sbPkChk0S.res, E.eval, CmpOp.eval, BinOp.eval, hu0sp, hsp24, hmem0, hmTgt]; decide
    have hsubC1 : CodeAt signImage 0x2750#64 sbPkChk1 := hbl_code_sub (lo := 133) (len := 2) (by decide)
    have hstC1 : Steps signImage u1 2 2 (sbPkChk1S.res.st.toState u1 (sbPkChk1S.res.pc.eval u1)) :=
      Steps.of_eq (symRun_sound sbPkChk1S hsubC1 u1 hu1pc trivial) rfl rfl
    set u2 := sbPkChk1S.res.st.toState u1 (sbPkChk1S.res.pc.eval u1) with hu2
    have hregs02 : RegsPreserved sgLoopClob s u2 := hregs01.trans (SymState.regsPreserved sbPkChk1P u1 _) (fun _ h => h) (fun _ h => h)
    have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sbPkChk1Nil u1 _ a).trans (hmem01 a)
    by_cases hl3 : l = 3
    · simp only [hl3, Bool.true_and, ↓reduceIte]
      have hu2pc : u2.pc = 0x2758#64 := by
        simp only [hu2, SymState.toState_pc, sbPkChk1S.res, E.eval, CmpOp.eval, (hregs01 .x8 (by decide)).trans htr.1, hl3]; decide
      have hsubSk : CodeAt signImage 0x2758#64 sbPkSkip := hbl_code_sub (lo := 135) (len := 4) (by decide)
      have hstSk : Steps signImage u2 4 4 (sbPkSkipS.res.st.toState u2 (sbPkSkipS.res.pc.eval u2)) :=
        Steps.of_eq (symRun_sound sbPkSkipS hsubSk u2 hu2pc trivial) rfl rfl
      set u3 := sbPkSkipS.res.st.toState u2 (sbPkSkipS.res.pc.eval u2) with hu3
      have hu3pc : u3.pc = 0x27f8#64 := by simp only [hu3, SymState.toState_pc, sbPkSkipS.res, E.eval]
      have hregs03 : RegsPreserved sgLoopClob s u3 := hregs02.trans (SymState.regsPreserved sbPkSkipP u2 _) (fun _ h => h) (fun _ h => h)
      have hmem03 : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sbPkSkipNil u2 _ a).trans (hmem02 a)
      obtain ⟨t, hstEpi, htpc, ht1, ht2, ht27, ht14, ht15, ht16, hregsEpi, hmemEpi⟩ :=
        sg_hbl_epilogue raVal s11Val sp hspLo hspHi hspAl u3 hu3pc ((hregs03 .x2 (by decide)).trans hsp)
          ((hmem03 _).trans hmRa) ((hmem03 _).trans hmS11)
      refine (SimRun.of_steps_val ((0 : Node), mids)
        (Steps.of_eq ((((hstChk.trans hstC0).trans hstC1).trans hstSk).trans hstEpi) rfl rfl)).conseq (by decide) ?_
      rintro t' res c ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, htpc, ht1, ht2, ht27,
        by rw [ht14]; simp only [hu3, SymState.toState_getReg, sbPkSkipS.res, RegFile.get, E.eval]; rfl,
        by rw [ht15]; simp only [hu3, SymState.toState_getReg, sbPkSkipS.res, RegFile.get, E.eval]; rfl,
        by rw [ht16]; simp only [hu3, SymState.toState_getReg, sbPkSkipS.res, RegFile.get, E.eval, nodeHiBit, nodeHi_zero]; rfl,
        fun h => by simp [hl3] at h,
        by decide,
        fun r hr => by
          rw [hregsEpi r (by intro hm; simp at hm; rcases hm with rfl | rfl | rfl <;> exact hr (by simp)),
            hregs03 r (by
              intro hm; rcases List.mem_cons.mp hm with rfl | hm'
              · exact hr (by simp)
              · exact hr (by simp [hm']))],
        fun a _ => (hmemEpi a).trans (hmem03 a)⟩
    · simp only [hl3, Bool.true_and, ↓reduceIte]
      have hu2pc : u2.pc = 0x2768#64 := by
        simp only [hu2, SymState.toState_pc, sbPkChk1S.res, E.eval, CmpOp.eval, (hregs01 .x8 (by decide)).trans htr.1]
        have hne3 : (BitVec.ofNat 64 l != 3#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp [hne3]
      simpa [hl3] using hrunPk u2 6 (by decide) (Steps.of_eq ((hstChk.trans hstC0).trans hstC1) rfl rfl) hu2pc hregs02 hmem02 (Or.inr (by omega))

theorem sgHtBuildLeaf_spec (skSeed : BitVec 128) (l tree targetLeaf leaf s1Idx : Nat)
    (hl : l < 4) (hleaf : leaf < htN l) (hs1Lt : s1Idx < htL l) (isTarget : Bool) (digits : Nat → Nat)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_build_leaf)
    (hsp : s.getReg .x2 = sp) (htr : SgTreeRegs s l tree targetLeaf) (hsk : SkSeedAt s skSeed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 leaf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (if isTarget then 1 else 0))
    (hs1 : isTarget = true → s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 s1Idx)
    (hdig : isTarget = true → SgDigitsAt s l digits) :
    SimRun signImage s (sgBuildLeaf skSeed l tree leaf isTarget digits) 50000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (¬ (isTarget && l = 3) → InMerkle res.1) ∧
        (isTarget = true → res.2.length = htL l ∧ SgMidsNarrAt t l s1Idx res.2 ∧ SgMidsDom l digits res.2) ∧
        c.cycles ≤ sgLeafMaxCycles l ∧
        RegsPreserved sgClob s t ∧
        MemEqOutside (sgLeafFullMemRanges l sp isTarget) s t) := by
  have hb := sgLayer_bounds l hl
  have hrb := sgLayerRanges_bounds l hl sp hspLo
  obtain ⟨u0, kPro, hkPro, hstPro, hu0pc, hu0sp, hu0_27, hu0tr, hu0sk, hu0dig,
      hu0Ra, hu0S11, hu0Leaf, hu0Tgt, hu0Ci, hu0Hi, hregsPro, hmemPro⟩ :=
    sg_hbl_prologue skSeed l tree targetLeaf leaf s1Idx hl isTarget digits sp hspLo hspHi hspAl
      s hpc hsp htr hsk ha0 ha1 hs1 hdig
  have hloop := sg_hbl_loop skSeed l tree targetLeaf leaf s1Idx hl hleaf hs1Lt isTarget digits
    sp hspLo hspHi hspAl (htL l) 0 (by omega) 0 [] [] (fun _ => rfl) (fun _ => rfl) u0 hu0pc hu0sp hu0tr
    (fun ht => by simp [ht] at hu0_27; exact hu0_27) hu0sk hu0dig hu0Leaf hu0Tgt hu0Ci
    (fun _ => hu0Hi) (fun _ _ hj => by simp at hj) (fun _ _ hj => by simp at hj) (fun _ _ hj => by simp at hj) (fun h => by omega)
  have hAll := (SimRun.steps_then hstPro hloop).bind
    (ideal₂ := fun em =>
      if isTarget && l = 3 then pure ((0 : Node), em.2)
      else do let ans ← HashSpec.query (sgWotsPkQuery l tree leaf em.1); pure (merkleNodeOf ans, em.2))
    (m₂ := 350)
    (P₂ := fun _ _ c1 t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      (¬ (isTarget && l = 3) → InMerkle res.1) ∧
      (isTarget = true → res.2.length = htL l ∧ SgMidsNarrAt t l s1Idx res.2 ∧ SgMidsDom l digits res.2) ∧
      c1.cycles + c2.cycles ≤ sgLeafMaxCycles l ∧
      RegsPreserved sgClob s t ∧
      MemEqOutside (sgLeafFullMemRanges l sp isTarget) s t)
    (by
      intro u1 em c1 ⟨cL, ⟨hu1pc, hu1sp, hu1Ci, hu1E, hu1M, hcycL, hregsLoop, hmemLoop⟩, _, hc1eq⟩ _
      have hdisjSp : ∀ k, 24 ≤ k → k ≤ 48 → ∀ r ∈ sgLeafMemRanges l sp isTarget,
          (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
        intro k hk1 hk2 r hr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        cases isTarget <;> simp only [sgLeafMemRanges, Bool.false_eq_true, ↓reduceIte] at hr
        · rcases List.mem_cons.mp hr with rfl | h1; · right; omega
          rcases List.mem_cons.mp h1 with rfl | h2; · right; omega
          rcases List.mem_cons.mp h2 with rfl | h3; · right; omega
          rcases List.mem_cons.mp h3 with rfl | h4; · right; omega
          simp at h4; subst h4; left; omega
        · rcases List.mem_cons.mp hr with rfl | h1; · right; omega
          rcases List.mem_cons.mp h1 with rfl | h2; · right; omega
          rcases List.mem_cons.mp h2 with rfl | h3; · right; omega
          rcases List.mem_cons.mp h3 with rfl | h4; · right; omega
          rcases List.mem_cons.mp h4 with rfl | h5; · right; omega
          rcases List.mem_cons.mp h5 with rfl | h6; · right; omega
          simp at h6; subst h6; left; omega
      have hpk := sg_hbl_pk l tree targetLeaf leaf hl hleaf isTarget em.1 em.2 (s.getReg .x1) (s.getReg .x27)
        sp hspLo hspHi hspAl u1 hu1pc hu1sp
        (sgTreeRegs_of_pres hu0tr hregsLoop (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        ((hmemLoop _ (hdisjSp 48 (by decide) (by decide))).trans hu0Ra)
        ((hmemLoop _ (hdisjSp 40 (by decide) (by decide))).trans hu0S11)
        ((hmemLoop _ (hdisjSp 32 (by decide) (by decide))).trans hu0Leaf)
        ((hmemLoop _ (hdisjSp 24 (by decide) (by decide))).trans hu0Tgt)
        hu1Ci hu1E
      refine hpk.conseq (le_refl _) ?_
      rintro t res c2 ⟨hmEq, htpc, ht1, ht2, ht27, ht14, ht15, ht16, htMerk, hcycPk, hregsPk, hmemPk⟩ _
      refine ⟨htpc, ht14, ht15, ht16, htMerk, ?_,
        by subst hc1eq; simp only [ExecCost.add]
           have hbound : (310 + 160 * htWLo l) * htL l + 10 + 1150 + 20 ≤ sgLeafMaxCycles l := by
             have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
             rcases this with rfl | rfl | rfl | rfl <;> decide
           omega, ?_, ?_⟩
      · intro ht
        obtain ⟨hmlen, hmNarr, hmDom⟩ := hu1M ht
        rw [hmEq]
        refine ⟨hmlen, fun j hj => ?_, hmDom⟩
        have hdisj : ∀ off ≤ 24, ∀ r ∈ ([(0x1000, 0x1180), (0x1200, 0x1220)] : List (Nat × Nat)),
            (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat < r.1 ∨
            r.2 ≤ (narrAddr (sgChainSlot l s1Idx j) + BitVec.ofNat 64 off).toNat := by
          intro off hoff r hr; right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have := sgChainSlot_lt l s1Idx j hl (by omega)
          rcases List.mem_cons.mp hr with rfl | h1
          · omega
          · simp at h1; subst h1; omega
        have hm := hmNarr j hj
        exact ⟨by simpa [BitVec.add_zero] using (hmemPk _ (hdisj 0 (by decide))).trans (by simpa [BitVec.add_zero] using hm.1),
               (hmemPk _ (hdisj 8 (by decide))).trans hm.2.1,
               (hmemPk _ (hdisj 16 (by decide))).trans hm.2.2.1,
               (hmemPk _ (hdisj 24 (by decide))).trans hm.2.2.2⟩
      · intro r hr
        by_cases hr1 : r = .x1
        · subst hr1; exact ht1
        · by_cases hr2 : r = .x2
          · subst hr2; exact ht2.trans hsp.symm
          · by_cases hr27 : r = .x27
            · subst hr27; exact ht27
            · rw [hregsPk r (by simp [hr1, hr2, hr27, hr]), hregsLoop r (by simp [sgLoopClob, hr1, hr]),
                  hregsPro r (by simp [hr2, hr27, hr])]
      · intro a ha
        have haPk : ∀ r ∈ ([(0x1000, 0x1180), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; cases isTarget <;> simp only [sgLeafFullMemRanges, Bool.false_eq_true, ↓reduceIte] at ha
          · rcases List.mem_cons.mp hr with rfl | h1
            · exact ha _ (by simp)
            · simp at h1; subst h1; exact ha _ (by simp)
          · rcases List.mem_cons.mp hr with rfl | h1
            · exact ha _ (by simp)
            · simp at h1; subst h1; exact ha _ (by simp)
        have haLoop : ∀ r ∈ sgLeafMemRanges l sp isTarget, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; cases isTarget <;> simp only [sgLeafMemRanges, sgLeafFullMemRanges, Bool.false_eq_true, ↓reduceIte] at hr ha
          · rcases List.mem_cons.mp hr with rfl | h1; · have := ha (0x1000, 0x1180) (by simp); omega
            rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
            rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp)
            rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp)
            simp at h4; subst h4; have := ha (sp.toNat - 48, sp.toNat) (by simp); omega
          · rcases List.mem_cons.mp hr with rfl | h1; · have := ha (0x1000, 0x1180) (by simp); omega
            rcases List.mem_cons.mp h1 with rfl | h2; · exact ha _ (by simp)
            rcases List.mem_cons.mp h2 with rfl | h3; · exact ha _ (by simp)
            rcases List.mem_cons.mp h3 with rfl | h4; · exact ha _ (by simp)
            rcases List.mem_cons.mp h4 with rfl | h5; · exact ha _ (by simp)
            rcases List.mem_cons.mp h5 with rfl | h6; · exact ha _ (by simp)
            simp at h6; subst h6; have := ha (sp.toNat - 48, sp.toNat) (by simp); omega
        have haPro : ∀ r ∈ [(sp.toNat - 48, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr
          cases isTarget <;> simp only [sgLeafFullMemRanges, Bool.false_eq_true, ↓reduceIte] at ha <;> exact ha _ (by simp)
        rw [hmemPk a haPk, hmemLoop a haLoop, hmemPro a haPro])
  refine hAll.conseq (by omega) ?_
  rintro t res c ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5, h6, hcyc, h7, h8⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, h5, h6, by simpa [ExecCost.add] using hcyc, h7, h8⟩

end ShrincsGolfCandidate.Cubic3S.Machine.SignLeaf
