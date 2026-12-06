import ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-!
# `Cubic3S` Keygen Machine Refinement (`KeygenTree.lean`)

Exact `SimRun` refinement for `keygenImage` (`325` insns total):
- `kgHtBuildLeaf_spec`: `ht_build_leaf` (`125` insns) builds one real `L3` WOTS leaf (`822` blocks).
- `kgPadLeaf_spec`: `EXT-PAD` branch in `ht_sub` (`52` insns) builds one pad leaf (`2` blocks).
- `kgHtSub_spec`: recursive `ht_sub(h, base)` (`95` insns) builds any `L3` subtree of height `h ≤ 9`.
- `kgStart_spec`: full `keygenImage` entry-to-halt refinement (`395,135` blocks, exact `PK[0..16)`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-! ============================================================================
    0. Pure `L3` Keygen Oracle Specs (definitionally aligned with `Wire` & `Scheme`)
    ============================================================================ -/

def kgNodesHiMask (eps : List Node) : Nat :=
  (List.range eps.length).foldl (fun acc i => acc + nodeHiBit (eps.getD i 0) * 2 ^ i) 0

def kgWotsPrfQuery (leaf pair : Nat) (skSeed : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (6 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + pair * 2 ^ 24)
    | 1 => 0
    | 2 => skSeed.extractLsb' 0 64
    | 3 => skSeed.extractLsb' 64 64
    | _ => 0

def kgWotsPkQuery (leaf : Nat) (eps : List Node) : Query :=
  mkQuery 6 (by decide) fun k =>
    if k = 0 then
      BitVec.ofNat 64 (8 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + kgNodesHiMask eps * 2 ^ 24)
    else if k = 1 then
      0
    else
      let ci := (k - 2) / 2
      if ci < eps.length then
        let nd := eps.getD ci 0
        if (k - 2) % 2 = 0 then nodeLo0 nd else nodeLo1 nd
      else 0

def kgPadLeafQuery (leaf : Nat) (s0 s1 : BitVec 128) : Query :=
  mkQuery 1 (by decide) fun k =>
    match k with
    | 0 => BitVec.ofNat 64 (8 + 3 * 2 ^ 8 + leaf * 2 ^ 12)
    | 1 => 0
    | 2 => s0.extractLsb' 0 64
    | 3 => s0.extractLsb' 64 64
    | 4 => s1.extractLsb' 0 64
    | 5 => s1.extractLsb' 64 64
    | _ => 0

def kgHtNodeQuery (h node : Nat) (left right : Node) : Query :=
  pairQuery (9 + 3 * 2 ^ 8 + h * 2 ^ 12 + node * 2 ^ 16) 0 left right

def kgChainSteps (ci : Nat) : Nat :=
  if ci < 22 then 35 else 34

def kgWotsChains (skSeed : BitVec 128) (leaf : Nat) :
    Nat → Nat → BitVec 128 → List Node → OracleComp HashSpec (List Node)
  | 0, _, _, eps => pure eps.reverse
  | rem + 1, ci, cached, eps =>
      (if ci % 2 = 0 then do
        let ans ← HashSpec.query (kgWotsPrfQuery leaf (ci / 2) skSeed)
        pure ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128)
      else
        pure (cached.zeroExtend 129, cached)) >>= fun p => do
      let top ← chainComp (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) 0 1 0 (kgChainSteps ci) p.1
      kgWotsChains skSeed leaf rem (ci + 1) p.2 (top :: eps)

def kgBuildLeaf (skSeed : BitVec 128) (leaf : Nat) : OracleComp HashSpec Node := do
  let eps ← kgWotsChains skSeed leaf 23 0 0 []
  let ans ← HashSpec.query (kgWotsPkQuery leaf eps)
  pure (merkleNodeOf ans)

def kgPadLeaf (skSeed : BitVec 128) (leaf : Nat) : OracleComp HashSpec Node := do
  let pAns ← HashSpec.query (kgWotsPrfQuery leaf 0 skSeed)
  let pkAns ← HashSpec.query (kgPadLeafQuery leaf (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128))
  pure (merkleNodeOf pkAns)

def kgSubtree (skSeed : BitVec 128) :
    Nat → Nat → OracleComp HashSpec (Node × BitVec 256)
  | 0, base =>
      if base ≥ 480 then do
        let nd ← kgPadLeaf skSeed base
        pure (nd, 0)
      else do
        let nd ← kgBuildLeaf skSeed base
        pure (nd, 0)
  | h + 1, base => do
      let (lt, _) ← kgSubtree skSeed h (2 * base)
      let (rt, _) ← kgSubtree skSeed h (2 * base + 1)
      let ans ← HashSpec.query (kgHtNodeQuery h base lt rt)
      pure (merkleNodeOf ans, ans)

def kgSubBlocks : Nat → Nat → Nat
  | 0, base => if base ≥ 480 then 2 else 822
  | h + 1, base => kgSubBlocks h (2 * base) + kgSubBlocks h (2 * base + 1) + 1

def kgSubFuel : Nat → Nat
  | 0 => 30000
  | h + 1 => 2 * kgSubFuel h + 200

theorem kgSubBlocks_top : kgSubBlocks 9 0 = 395135 := by decide

/-! ============================================================================
    1. Common Register / Memory / BitVec Helpers
    ============================================================================ -/

def kgClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def KgTreeRegs (s : MachineState) : Prop :=
  s.getReg .x8 = 3#64 ∧
  s.getReg .x9 = 0#64 ∧
  s.getReg .x18 = 480#64 ∧
  s.getReg .x19 = 23#64 ∧
  s.getReg .x20 = 35#64 ∧
  s.getReg .x21 = 22#64

def SkSeedAt (s : MachineState) (skSeed : BitVec 128) : Prop :=
  s.getMem ADDR_SK_SEED = skSeed.extractLsb' 0 64 ∧
  s.getMem (ADDR_SK_SEED + 8#64) = skSeed.extractLsb' 64 64

def EbufAt (s : MachineState) (eps : List Node) : Prop :=
  ∀ j < eps.length,
    s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 (eps.getD j 0) ∧
    s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 (eps.getD j 0)

theorem skSeedAt_of_frame {s t : MachineState} {skSeed : BitVec 128}
    {rs : List (Nat × Nat)} (hsk : SkSeedAt s skSeed) (hm : MemEqOutside rs s t)
    (h0 : ∀ r ∈ rs, 0x10 < r.1 ∨ r.2 ≤ 0x10)
    (h8 : ∀ r ∈ rs, 0x18 < r.1 ∨ r.2 ≤ 0x18) :
    SkSeedAt t skSeed := by
  refine ⟨?_, ?_⟩
  · rw [hm ADDR_SK_SEED (by intro r hr; simpa [ADDR_SK_SEED] using h0 r hr)]; exact hsk.1
  · rw [hm (ADDR_SK_SEED + 8#64) (by intro r hr; simpa [ADDR_SK_SEED] using h8 r hr)]; exact hsk.2

theorem kgTreeRegs_of_pres {s t : MachineState} {clob : List Reg}
    (htr : KgTreeRegs s) (hpres : RegsPreserved clob s t)
    (h8 : .x8 ∉ clob) (h9 : .x9 ∉ clob) (h18 : .x18 ∉ clob)
    (h19 : .x19 ∉ clob) (h20 : .x20 ∉ clob) (h21 : .x21 ∉ clob) :
    KgTreeRegs t :=
  ⟨(hpres .x8 h8).trans htr.1, (hpres .x9 h9).trans htr.2.1,
   (hpres .x18 h18).trans htr.2.2.1, (hpres .x19 h19).trans htr.2.2.2.1,
   (hpres .x20 h20).trans htr.2.2.2.2.1, (hpres .x21 h21).trans htr.2.2.2.2.2⟩

private theorem kgNodesHiMask_nil : kgNodesHiMask [] = 0 := rfl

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

theorem seedNode_regs (sd : BitVec 128) :
    nodeLo0 (sd.zeroExtend 129) = sd.extractLsb' 0 64 ∧
    nodeLo1 (sd.zeroExtend 129) = sd.extractLsb' 64 64 ∧
    BitVec.ofNat 64 (nodeHiBit (sd.zeroExtend 129)) = 0#64 := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [nodeLo0, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, show i < 129 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [nodeLo1, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, show 64 + i < 129 by omega]
  · unfold nodeHiBit nodeHi
    simp [BitVec.zeroExtend]

theorem extract256_lo_words (a : BitVec 256) :
    (a.extractLsb' 0 128).extractLsb' 0 64 = a.extractLsb' 0 64 ∧
    (a.extractLsb' 0 128).extractLsb' 64 64 = a.extractLsb' 64 64 ∧
    (a.extractLsb' 128 128).extractLsb' 0 64 = a.extractLsb' 128 64 ∧
    (a.extractLsb' 128 128).extractLsb' 64 64 = a.extractLsb' 192 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp [BitVec.getLsbD_extractLsb', show i < 128 by omega,
       show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega])

theorem kg_or_shift {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 64) (hb : b < 2 ^ (64 - k)) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  have hmul : b * 2 ^ k < 2 ^ 64 := by
    have h1 : b * 2 ^ k < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
    rwa [← Nat.pow_add, show 64 - k + k = 64 by omega] at h1
  exact bv_or_shift_eq_add ha hk hmul

theorem sp_sub_toNat {sp : Word} (hlo : 0x10000 ≤ sp.toNat) (hhi : sp.toNat ≤ MEMORY_BYTES) :
    (sp + 0xffffffffffffffd0#64).toNat = sp.toNat - 48 ∧
    (sp + 0xffffffffffffffd8#64).toNat = sp.toNat - 40 ∧
    (sp + 0xffffffffffffffe0#64).toNat = sp.toNat - 32 ∧
    (sp + 0xffffffffffffffe8#64).toNat = sp.toNat - 24 ∧
    (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 ∧
    (sp + 0xfffffffffffffff8#64).toNat = sp.toNat - 8 := by
  simp only [MEMORY_BYTES] at hhi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [BitVec.toNat_add]; first
      | rw [show (0xffffffffffffffd0#64 : Word).toNat = 18446744073709551568 from rfl]
      | rw [show (0xffffffffffffffd8#64 : Word).toNat = 18446744073709551576 from rfl]
      | rw [show (0xffffffffffffffe0#64 : Word).toNat = 18446744073709551584 from rfl]
      | rw [show (0xffffffffffffffe8#64 : Word).toNat = 18446744073709551592 from rfl]
      | rw [show (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 from rfl]
      | rw [show (0xfffffffffffffff8#64 : Word).toNat = 18446744073709551608 from rfl];
     omega)

theorem sp_sub48_add {sp : Word} (hlo : 0x10000 ≤ sp.toNat) (hhi : sp.toNat ≤ MEMORY_BYTES)
    (off : Nat) (hoff : off ≤ 48) :
    ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off := by
  rw [BitVec.toNat_add, (sp_sub_toNat hlo hhi).1, BitVec.toNat_ofNat]
  simp only [MEMORY_BYTES] at hhi; omega

theorem sp_sub48_add48 {sp : Word} :
    (sp + 0xffffffffffffffd0#64) + 48#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add]
  rw [show (0xffffffffffffffd0#64 : Word).toNat = 18446744073709551568 from rfl,
      show (48#64 : Word).toNat = 48 from rfl]
  have := sp.isLt; omega

theorem kg_top_codeAt : CodeAt keygenImage 0x1000#64 keygenCode :=
  ⟨by decide, by decide, by rw [keygenCode_length]; decide, List.prefix_rfl⟩

theorem kg_code_sub {lo len : Nat} (hle : lo + len ≤ keygenCode.length) :
    CodeAt keygenImage (BitVec.ofNat 64 (0x1000 + 4 * lo)) ((keygenCode.drop lo).take len) := by
  have h := CodeAt.sub kg_top_codeAt lo len hle
  have hlen : lo + len ≤ 325 := by rwa [keygenCode_length] at hle
  have hpc : (0x1000#64 : Word) + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1000 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (0x1000#64 : Word).toNat = 0x1000 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simpa [hpc] using h

theorem kg_ecall_at {idx : Nat} (hle : idx + 1 ≤ keygenCode.length)
    (hw : (keygenCode.drop idx).take 1 = [0x00000073#32])
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    fetch keygenImage s = some (.base .ECALL) := by
  have hsub := kg_code_sub (lo := idx) (len := 1) hle
  rw [hw] at hsub
  have hf := CodeAt.fetch_at hsub 0 0x00000073#32 rfl s (by simpa [BitVec.add_zero] using hpc)
  rw [hf, decode_ecall]

theorem kg_jal_at {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ keygenCode.length)
    (hw : (keygenCode.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    Steps keygenImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := kg_code_sub (lo := idx) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

set_option maxRecDepth 200000 in private theorem kg_w142 : (keygenCode.drop 142).take 1 = [0x00000073#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w174 : (keygenCode.drop 174).take 1 = [0xde1ff0ef#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w222 : (keygenCode.drop 222).take 1 = [0x00000073#32] := rfl
set_option maxRecDepth 200000 in private theorem kg_w225 : (keygenCode.drop 225).take 1 = [0xcd9ff0ef#32] := rfl

/-! ============================================================================
    2. `ht_build_leaf` (`KG_PC_ht_build_leaf = 0x11a4#64`, `125` insns)
    ============================================================================ -/

private def hblProBlk   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 0).take 8
private def hblChkBlk   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 8).take 2
private def hblParBlk   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 10).take 2
private def hblPrfPre   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 12).take 25
private def hblPrfPost  : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 38).take 10
private def hblCached   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 48).take 5
private def hblChPre    : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 53).take 16
private def hblEpSt     : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 70).take 8
private def hblEpHi     : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 78).take 7
private def hblPkPre    : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 85).take 17
private def hblCpStep   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 102).take 5
private def hblZpadChk  : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 107).take 2
private def hblPkHash   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 112).take 5
private def hblRedPre   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 118).take 2
private def hblEpiBlk   : List (BitVec 32) := (KG_CODE_ht_build_leaf.drop 121).take 3

set_option maxRecDepth 100000 in shrincs_block hblProSym   := symRun {} hblProBlk  0x11a4#64 12
set_option maxRecDepth 100000 in shrincs_block hblChkSym   := symRun {} hblChkBlk  0x11c4#64 4
set_option maxRecDepth 100000 in shrincs_block hblParSym   := symRun {} hblParBlk  0x11cc#64 4
set_option maxRecDepth 100000 in shrincs_block hblPrfPreS  := symRun {} hblPrfPre  0x11d4#64 30
set_option maxRecDepth 100000 in shrincs_block hblPrfPostS := symRun {} hblPrfPost 0x123c#64 14
set_option maxRecDepth 100000 in shrincs_block hblCachedS  := symRun {} hblCached  0x1264#64 8
set_option maxRecDepth 100000 in shrincs_block hblChPreS   := symRun {} hblChPre   0x1278#64 20
set_option maxRecDepth 100000 in shrincs_block hblEpStS    := symRun {} hblEpSt    0x12bc#64 12
set_option maxRecDepth 100000 in shrincs_block hblEpHiS    := symRun {} hblEpHi    0x12dc#64 12
set_option maxRecDepth 100000 in shrincs_block hblPkPreS   := symRun {} hblPkPre   0x12f8#64 22
set_option maxRecDepth 100000 in shrincs_block hblCpStepS  := symRun {} hblCpStep  0x133c#64 8
set_option maxRecDepth 100000 in shrincs_block hblZpadChkS := symRun {} hblZpadChk 0x1350#64 4
set_option maxRecDepth 100000 in shrincs_block hblPkHashS  := symRun {} hblPkHash  0x1364#64 8
set_option maxRecDepth 100000 in shrincs_block hblRedPreS  := symRun {} hblRedPre  0x137c#64 4
set_option maxRecDepth 100000 in shrincs_block hblEpiSym   := symRun {} hblEpiBlk  0x1388#64 6

private def hblLoopClob : List Reg := .x1 :: kgClob
private theorem hblChkPres   : regFilePreserved hblLoopClob hblChkSym.res.st.regs   = true := rfl
private theorem hblParPres   : regFilePreserved hblLoopClob hblParSym.res.st.regs   = true := rfl
private theorem hblPrfPreP   : regFilePreserved hblLoopClob hblPrfPreS.res.st.regs  = true := rfl
private theorem hblPrfPostP  : regFilePreserved hblLoopClob hblPrfPostS.res.st.regs = true := rfl
private theorem hblCachedP   : regFilePreserved hblLoopClob hblCachedS.res.st.regs  = true := rfl
private theorem hblChPreP    : regFilePreserved hblLoopClob hblChPreS.res.st.regs   = true := rfl
private theorem hblEpStP     : regFilePreserved hblLoopClob hblEpStS.res.st.regs    = true := rfl
private theorem hblEpHiP     : regFilePreserved hblLoopClob hblEpHiS.res.st.regs    = true := rfl
private theorem hblPkPreP    : regFilePreserved hblLoopClob hblPkPreS.res.st.regs   = true := rfl
private theorem hblCpStepP   : regFilePreserved hblLoopClob hblCpStepS.res.st.regs  = true := rfl
private theorem hblZpadChkP  : regFilePreserved hblLoopClob hblZpadChkS.res.st.regs = true := rfl
private theorem hblPkHashP   : regFilePreserved hblLoopClob hblPkHashS.res.st.regs  = true := rfl
private theorem hblRedPreP   : regFilePreserved hblLoopClob hblRedPreS.res.st.regs  = true := rfl

private theorem hblProPres : regFilePreserved (.x2 :: .x27 :: kgClob) hblProSym.res.st.regs = true := rfl
private theorem hblEpiPres : regFilePreserved [.x1, .x2, .x27] hblEpiSym.res.st.regs = true := rfl

private theorem hblChkMemNil  : hblChkSym.res.st.mem  = [] := rfl
private theorem hblParMemNil  : hblParSym.res.st.mem  = [] := rfl
private theorem hblCachedNil  : hblCachedS.res.st.mem = [] := rfl
private theorem hblChPreNil   : hblChPreS.res.st.mem  = [] := rfl
private theorem hblZpadChkNil : hblZpadChkS.res.st.mem = [] := rfl
private theorem hblPkHashNil  : hblPkHashS.res.st.mem = [] := rfl
private theorem hblRedPreNil  : hblRedPreS.res.st.mem = [] := rfl
private theorem hblEpiNil     : hblEpiSym.res.st.mem  = [] := rfl

private theorem kg_hbl_copy_loop (k : Nat) (hk : k ≤ 46) :
    ∀ (s : MachineState),
      s.pc = 0x133c#64 →
      s.getReg .x5 = ADDR_HBUF →
      s.getReg .x6 = ADDR_EBUF + BitVec.ofNat 64 (8 * (46 - k)) →
      s.getReg .x7 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (46 - k)) →
      s.getReg .x29 = ADDR_HBUF + 384#64 →
      ∃ t : MachineState,
        Steps keygenImage s (5 * k) (5 * k) t ∧
        t.pc = (if k = 0 then 0x133c#64 else 0x1350#64) ∧
        t.getReg .x5 = ADDR_HBUF ∧
        t.getReg .x7 = ADDR_HBUF + 384#64 ∧
        (∀ j < 46, j ≥ 46 - k → t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * j)) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * j))) ∧
        RegsPreserved hblLoopClob s t ∧
        MemEqOutside [(0x1010 + 8 * (46 - k), 0x1180)] s t := by
  induction k with
  | zero =>
    intro s hpc h5 _ h7 _
    refine ⟨s, by simpa using Steps.refl s, hpc, h5,
      by simpa [show BitVec.ofNat 64 (16 + 8 * 46) = 384#64 from rfl] using h7,
      fun j hj1 hj2 => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro s hpc h5 h6 h7 h29
    have hk' : k ≤ 45 := by omega
    have hsub : CodeAt keygenImage 0x133c#64 hblCpStep := kg_code_sub (lo := 207) (len := 5) (by rw [keygenCode_length]; decide)
    have h6v : s.getReg .x6 = BitVec.ofNat 64 (0x1400 + 8 * (45 - k)) := by
      rw [h6]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [ADDR_EBUF]
    have h7v : s.getReg .x7 = BitVec.ofNat 64 (0x1010 + 8 * (45 - k)) := by
      rw [h7]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega
    have hobl : hblCpStepS.res.obligs s := by
      simp only [Result.obligs, hblCpStepS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6v, h7v]
      refine ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]; omega) (by simp),
              accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]; omega) (by simp)⟩
    have hst := symRun_sound hblCpStepS hsub s hpc hobl
    set u := hblCpStepS.res.st.toState s (hblCpStepS.res.pc.eval s) with hu
    have hregs : RegsPreserved hblLoopClob s u := SymState.regsPreserved hblCpStepP s _
    have hu5 : u.getReg .x5 = ADDR_HBUF := by
      simp only [hu, SymState.toState_getReg, hblCpStepS.res, RegFile.get, E.eval, h5]
    have hu6 : u.getReg .x6 = ADDR_EBUF + BitVec.ofNat 64 (8 * (46 - k)) := by
      simp only [hu, SymState.toState_getReg, hblCpStepS.res, RegFile.get, E.eval, BinOp.eval, h6v]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [ADDR_EBUF]; omega
    have hu7 : u.getReg .x7 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (46 - k)) := by
      simp only [hu, SymState.toState_getReg, hblCpStepS.res, RegFile.get, E.eval, BinOp.eval, h7v]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [ADDR_HBUF]; omega
    have hu29 : u.getReg .x29 = ADDR_HBUF + 384#64 := by
      simp only [hu, SymState.toState_getReg, hblCpStepS.res, RegFile.get, E.eval, h29]
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
    have hmemU : MemEqOutside [(0x1010 + 8 * (45 - k), 0x1180)] s u := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      have hdisj := had (0x1010 + 8 * (45 - k), 0x1180) List.mem_cons_self
      simp only [hblCpStepS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      simp only [Addr.eval, E.eval, h7v, BitVec.add_zero]
      exact hne _ _ (by rw [BitVec.toNat_ofNat]; omega))
    have hwr : u.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (45 - k))) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (45 - k))) := by
      simp only [hu, SymState.toState_getMem, hblCpStepS.res, memEval, Addr.eval, E.eval, h6v, h7v, BitVec.add_zero]
      have h1 : ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (45 - k)) = BitVec.ofNat 64 (0x1010 + 8 * (45 - k)) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp [ADDR_HBUF]; omega
      have h2 : ADDR_EBUF + BitVec.ofNat 64 (8 * (45 - k)) = BitVec.ofNat 64 (0x1400 + 8 * (45 - k)) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp [ADDR_EBUF]
      rw [h1, h2, if_pos rfl]
    cases k with
    | zero =>
      have hupc : u.pc = 0x1350#64 := by
        simp only [hu, SymState.toState_pc, hblCpStepS.res, E.eval, CmpOp.eval, BinOp.eval, h7v, h29]
        decide
      refine ⟨u, Steps.of_eq hst (by rfl) (by rfl), hupc, hu5, by simpa using hu7, ?_, hregs, hmemU⟩
      intro j hj1 hj2
      have : j = 45 := by omega
      subst this; exact hwr
    | succ k' =>
      have hupc : u.pc = 0x133c#64 := by
        simp only [hu, SymState.toState_pc, hblCpStepS.res, E.eval, CmpOp.eval, BinOp.eval, h7v, h29]
        have hcmp : BitVec.ult (BitVec.ofNat 64 (0x1010 + 8 * (45 - (k' + 1))) + 8#64) (ADDR_HBUF + 384#64) = true := by
          simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF, decide_eq_true_eq]; omega
        rw [hcmp]; rfl
      obtain ⟨t, hst2, htpc, ht5, ht7, htmem, htregs, htfrm⟩ := ih (by omega) u hupc hu5 hu6 hu7 hu29
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by change 5 + 5 * (k' + 1) = _; omega) (by change 5 + 5 * (k' + 1) = _; omega),
        by simpa using htpc, ht5, ht7, ?_,
        hregs.trans htregs (fun _ h => h) (fun _ h => h),
        fun a ha => ?_⟩
      · intro j hj1 hj2
        by_cases hj : j = 45 - (k' + 1)
        · subst hj
          have hdisj : ∀ r ∈ [(0x1010 + 8 * (46 - (k' + 1)), 0x1180)],
              (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (45 - (k' + 1)))).toNat < r.1 ∨
              r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (45 - (k' + 1)))).toNat := by
            intro r hr; simp only [List.mem_singleton] at hr; subst hr
            left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega
          rw [htfrm _ hdisj, hwr]
        · have hge : j ≥ 46 - (k' + 1) := by omega
          have heq := htmem j hj1 hge
          have hneE : ∀ r ∈ [(0x1010 + 8 * (45 - (k' + 1)), 0x1180)],
              (ADDR_EBUF + BitVec.ofNat 64 (8 * j)).toNat < r.1 ∨ r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (8 * j)).toNat := by
            intro r hr; simp only [List.mem_singleton] at hr; subst hr
            right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega
          rw [heq, hmemU _ hneE]
      · have heq45 : 46 - (k' + 1 + 1) = 45 - (k' + 1) := by omega
        have haU : ∀ r ∈ [(0x1010 + 8 * (45 - (k' + 1)), 0x1180)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          simpa [heq45] using ha
        have ha' : ∀ r ∈ [(0x1010 + 8 * (46 - (k' + 1)), 0x1180)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp only [List.mem_singleton] at hr; subst hr
          have h0 := haU (0x1010 + 8 * (45 - (k' + 1)), 0x1180) List.mem_cons_self
          omega
        exact (htfrm a ha').trans (hmemU a haU)

private def kgWotsChainBlocks : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, ci => (if ci % 2 = 0 then 1 else 0) + kgChainSteps ci + kgWotsChainBlocks rem (ci + 1)

private theorem kgWotsChainBlocks_23 : kgWotsChainBlocks 23 0 = 816 := by decide

private theorem kg_hbl_seed_step (skSeed : BitVec 128) (leaf ci : Nat) (hleaf : leaf < 480) (hciLt : ci < 23)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (cached : BitVec 128) (s : MachineState)
    (hpc : s.pc = 0x11c4#64) (hsp : s.getReg .x2 = sp + 0xffffffffffffffd0#64)
    (htr : KgTreeRegs s) (hsk : SkSeedAt s skSeed)
    (hmLeaf : s.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf)
    (hmCi : s.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 ci)
    (hcache : ci % 2 = 1 → s.getMem ADDR_PRF_CACHE = cached.extractLsb' 0 64 ∧
                           s.getMem (ADDR_PRF_CACHE + 8#64) = cached.extractLsb' 64 64) :
    SimRun keygenImage s
      (if ci % 2 = 0 then do
        let ans ← HashSpec.query (kgWotsPrfQuery leaf (ci / 2) skSeed)
        pure ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128)
       else pure (cached.zeroExtend 129, cached)) 44
      (fun u2 res cS =>
        u2.pc = 0x1278#64 ∧
        u2.getReg .x14 = nodeLo0 res.1 ∧
        u2.getReg .x15 = nodeLo1 res.1 ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        u2.getMem ADDR_PRF_CACHE = res.2.extractLsb' 0 64 ∧
        u2.getMem (ADDR_PRF_CACHE + 8#64) = res.2.extractLsb' 64 64 ∧
        RegsPreserved hblLoopClob s u2 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] s u2 ∧
        cS.blocks = (if ci % 2 = 0 then 1 else 0)) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hsp_off : ∀ off ≤ 48, ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off :=
    fun off hoff => sp_sub48_add hspLo hspHi off hoff
  have hsp_valid : ∀ off ≤ 40, off % 8 = 0 → accessValid ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    exact accessValid_of_nat _ 8 (by rw [hsp_off off (by omega)]; simp only [MEMORY_BYTES] at hspHi ⊢; omega)
      (by rw [hsp_off off (by omega)]; omega)
  have hsubChk : CodeAt keygenImage 0x11c4#64 hblChkBlk := kg_code_sub (lo := 113) (len := 2) (by rw [keygenCode_length]; decide)
  have hoblChk : hblChkSym.res.obligs s := by
    simp only [Result.obligs, hblChkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact hsp_valid 32 (by decide) (by decide)
  have hstChk := symRun_sound hblChkSym hsubChk s hpc hoblChk
  set u0 := hblChkSym.res.st.toState s (hblChkSym.res.pc.eval s) with hu0
  have hregs0 : RegsPreserved hblLoopClob s u0 := SymState.regsPreserved hblChkPres s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil hblChkMemNil s _
  have hu0pc : u0.pc = 0x11cc#64 := by
    simp only [hu0, SymState.toState_pc, hblChkSym.res, E.eval, CmpOp.eval, BinOp.eval, hsp, hmCi, htr.2.2.2.1]
    have hcmp : (!BitVec.ult (BitVec.ofNat 64 ci) 23#64) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq]; omega
    simp [hcmp]
  have hu0_5 : u0.getReg .x5 = BitVec.ofNat 64 ci := by
    simp only [hu0, SymState.toState_getReg, hblChkSym.res, RegFile.get, E.eval, BinOp.eval, hsp, hmCi]
  have hsubPar : CodeAt keygenImage 0x11cc#64 hblParBlk := kg_code_sub (lo := 115) (len := 2) (by rw [keygenCode_length]; decide)
  have hstPar := symRun_sound hblParSym hsubPar u0 hu0pc trivial
  set u1 := hblParSym.res.st.toState u0 (hblParSym.res.pc.eval u0) with hu1
  have hregs1 : RegsPreserved hblLoopClob s u1 :=
    hregs0.trans (SymState.regsPreserved hblParPres u0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hblParMemNil u0 _ a).trans (hmem0 a)
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 ci := by
    simp only [hu1, SymState.toState_getReg, hblParSym.res, RegFile.get, E.eval, hu0_5]
  have hu1sp : u1.getReg .x2 = sp + 0xffffffffffffffd0#64 := (hregs1 .x2 (by decide)).trans hsp
  have hu1tr : KgTreeRegs u1 :=
    kgTreeRegs_of_pres htr hregs1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hst01 : Steps keygenImage s 4 4 u1 := Steps.of_eq (hstChk.trans hstPar) (by rfl) (by rfl)
  by_cases hpar : ci % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hu1pc : u1.pc = 0x11d4#64 := by
      simp only [hu1, SymState.toState_pc, hblParSym.res, E.eval, CmpOp.eval, BinOp.eval, hu0_5]
      have hand : (BitVec.ofNat 64 ci &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat]; simp; omega
      simp [hand]
    have hsubPre : CodeAt keygenImage 0x11d4#64 hblPrfPre := kg_code_sub (lo := 117) (len := 25) (by rw [keygenCode_length]; decide)
    have hoblPre : hblPrfPreS.res.obligs u1 := by
      simp only [Result.obligs, hblPrfPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1sp]
      exact hsp_valid 16 (by decide) (by decide)
    have hstPre := symRun_sound hblPrfPreS hsubPre u1 hu1pc hoblPre
    set v0 := hblPrfPreS.res.st.toState u1 (hblPrfPreS.res.pc.eval u1) with hv0
    have hv0pc : v0.pc = 0x1238#64 := by simp only [hv0, SymState.toState_pc, hblPrfPreS.res, E.eval]
    have hf_ec : fetch keygenImage v0 = some (.base .ECALL) :=
      kg_ecall_at (idx := 142) (by rw [keygenCode_length]; decide) kg_w142 v0 hv0pc
    have hv0_5 : v0.getReg .x5 = 0#64 := by simp only [hv0, SymState.toState_getReg, hblPrfPreS.res, RegFile.get, E.eval]
    have hv0_10 : v0.getReg .x10 = ADDR_HBUF := by simp only [hv0, SymState.toState_getReg, hblPrfPreS.res, RegFile.get, E.eval, ADDR_HBUF]
    have hv0_11 : v0.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hv0, SymState.toState_getReg, hblPrfPreS.res, RegFile.get, E.eval]
    have hv0_12 : v0.getReg .x12 = ADDR_HOUT := by simp only [hv0, SymState.toState_getReg, hblPrfPreS.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid v0 = true :=
      hashArgumentsValid_of v0 ADDR_HBUF ADDR_HOUT 1 hv0_10 hv0_11 hv0_12 (by decide)
        (by decide) (by simp [ADDR_HBUF, MEMORY_BYTES]) (by decide) (by simp [ADDR_HOUT, MEMORY_BYTES])
    have hw0 : (((6#64 ||| (u1.getReg .x8 <<< 8)) ||| (u1.getMem (u1.getReg .x2 + 16#64) <<< 12)) |||
        ((u1.getReg .x5 >>> 1) <<< 24)) =
        BitVec.ofNat 64 (6 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + (ci / 2) * 2 ^ 24) := by
      rw [hu1tr.1, hu1sp, hmem1, hmLeaf, hu1_5]
      have hshr : (BitVec.ofNat 64 ci >>> 1) = BitVec.ofNat 64 (ci / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp; omega
      rw [hshr]
      rw [kg_or_shift (by decide) (by decide) (by decide)]
      rw [kg_or_shift (by decide) (by decide) (by omega)]
      rw [kg_or_shift (by omega) (by decide) (by omega)]
    have hq : hashInput v0 = kgWotsPrfQuery leaf (ci / 2) skSeed := by
      rw [hashInput_eq_mkQuery v0 ADDR_HBUF 1 (by decide) hv0_10 hv0_11 (by decide) (by simp [ADDR_HBUF])]
      apply mkQuery_congr; intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hv0, hblPrfPreS.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            ADDR_HBUF,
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
      · exact hu1tr.2.1
      · rw [hmem1]; exact hsk.1
      · rw [hmem1]; exact hsk.2
      · rfl
      · rfl
      · rfl
      · rfl
    have hregsPre : RegsPreserved hblLoopClob u1 v0 := SymState.regsPreserved hblPrfPreP u1 _
    have hmemPre : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] u1 v0 :=
      SymState.memEqOutside u1 _ (by
        intro kv hkv addr had
        have hdisj := had (0x1000, 0x1040) List.mem_cons_self
        simp only [hblPrfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
    have hhash := SimRun.of_hash hf_ec hv0_5 hhv hq
    have hrun := (SimRun.steps_then (hst01.trans hstPre) hhash).bind
      (ideal₂ := fun ans => pure ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128))
      (m₂ := 10)
      (P₂ := fun v1 ans _ u2 res c2 =>
        u2.pc = 0x1278#64 ∧
        u2.getReg .x14 = nodeLo0 res.1 ∧
        u2.getReg .x15 = nodeLo1 res.1 ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        u2.getMem ADDR_PRF_CACHE = res.2.extractLsb' 0 64 ∧
        u2.getMem (ADDR_PRF_CACHE + 8#64) = res.2.extractLsb' 64 64 ∧
        RegsPreserved hblLoopClob v1 u2 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] v1 u2 ∧
        c2.blocks = 0)
      (by
        intro v1 ans c1 ⟨_, ⟨hv1eq, _⟩, _, _⟩ _
        subst hv1eq
        have hv1pc : (writeHash v0 ans).pc = 0x123c#64 := by
          change v0.pc + 4#64 = _; rw [hv0pc]; rfl
        have hv1_12 : (writeHash v0 ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg, hv0_12]
        have hsubPost : CodeAt keygenImage 0x123c#64 hblPrfPost := kg_code_sub (lo := 143) (len := 10) (by rw [keygenCode_length]; decide)
        have hoblPost : hblPrfPostS.res.obligs (writeHash v0 ans) := by
          simp only [Result.obligs, hblPrfPostS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv1_12, ADDR_HOUT]
          refine ⟨accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
            accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
            accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide),
            accessValid_of_nat _ 8 (by simp [MEMORY_BYTES]) (by decide)⟩
        have hstPost := symRun_sound hblPrfPostS hsubPost (writeHash v0 ans) hv1pc hoblPost
        refine (SimRun.of_steps_val ((ans.extractLsb' 0 128).zeroExtend 129, ans.extractLsb' 128 128)
          (Steps.of_eq hstPost (by rfl) (by rfl))).conseq (by decide) ?_
        rintro u2 y c2 ⟨rfl, rfl, rfl⟩ _
        have hwh := writeHash_getMem_eq v0 ans; rw [hv0_12] at hwh
        have hsr := seedNode_regs (ans.extractLsb' 0 128)
        have hex := extract256_lo_words ans
        refine ⟨by simp only [Result.toState, SymState.toState_pc, hblPrfPostS.res, E.eval],
          by simp only [Result.toState, SymState.toState_getReg, hblPrfPostS.res, RegFile.get, E.eval, hv1_12, hwh.1, hsr.1, hex.1],
          by simp only [Result.toState, SymState.toState_getReg, hblPrfPostS.res, RegFile.get, E.eval, BinOp.eval, hv1_12, hwh.2.1, hsr.2.1, hex.2.1],
          by simp only [Result.toState, SymState.toState_getReg, hblPrfPostS.res, RegFile.get, E.eval, hsr.2.2],
          ?_, ?_,
          SymState.regsPreserved hblPrfPostP _ _,
          SymState.memEqOutside _ _ (by
            intro kv hkv addr had
            have hdisj := had (0x1800, 0x1810) (by simp)
            simp only [hblPrfPostS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl <;>
              (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega))),
          rfl⟩
        · simp only [Result.toState, SymState.toState_getMem, hblPrfPostS.res, memEval, Addr.eval, E.eval, BinOp.eval, hv1_12, ADDR_PRF_CACHE]
          rw [if_neg (by decide), ite_true, hwh.2.2.1, hex.2.2.1]
        · simp only [Result.toState, SymState.toState_getMem, hblPrfPostS.res, memEval, Addr.eval, E.eval, BinOp.eval, hv1_12, ADDR_PRF_CACHE,
            show (0x1800#64 + 8#64 = 0x1808#64) from rfl, ite_true, hwh.2.2.2, hex.2.2.2])
    refine hrun.conseq (by decide) ?_
    rintro u2 res c ⟨v1, ans, c1, c2, ⟨c0, ⟨hv1eq, hc0eq⟩, _, hc1eq⟩, _,
      ⟨hpc2, h14, h15, h16, hc0m, hc8m, hregsPost, hmemPost, hblk2⟩, _, hcEq⟩ _
    subst hv1eq hc0eq hc1eq hcEq
    refine ⟨hpc2, h14, h15, h16, hc0m, hc8m,
      (hregs1.trans hregsPre (fun _ h => h) (fun _ h => h)).trans
        ((writeHash_regsPreserved hblLoopClob v0 ans).trans hregsPost (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h),
      fun a ha => ?_, by simp only [ExecCost.add, hblk2]; rfl⟩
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
    have hu1pc : u1.pc = 0x1264#64 := by
      simp only [hu1, SymState.toState_pc, hblParSym.res, E.eval, CmpOp.eval, BinOp.eval, hu0_5]
      have hand : ((BitVec.ofNat 64 ci &&& 1#64) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_and, BitVec.toNat_ofNat] at this; simp at this; omega
      simp [hand]
    have hsubC : CodeAt keygenImage 0x1264#64 hblCached := kg_code_sub (lo := 153) (len := 5) (by rw [keygenCode_length]; decide)
    have hstC := symRun_sound hblCachedS hsubC u1 hu1pc trivial
    refine (SimRun.of_steps_val (cached.zeroExtend 129, cached)
      (Steps.of_eq (hst01.trans hstC) (by rfl) (by rfl))).conseq (by decide) ?_
    rintro u2 res c ⟨rfl, rfl, rfl⟩ _
    have hsr := seedNode_regs cached
    have hca := hcache hodd
    have hmemC : ∀ a, (hblCachedS.res.toState u1).getMem a = u1.getMem a :=
      SymState.memEq_of_nil hblCachedNil u1 (hblCachedS.res.pc.eval u1)
    refine ⟨by simp only [Result.toState, SymState.toState_pc, hblCachedS.res, E.eval],
      by simp only [Result.toState, SymState.toState_getReg, hblCachedS.res, RegFile.get, E.eval,
           show (6144#64 : Word) = ADDR_PRF_CACHE from rfl]; rw [hmem1, hca.1, hsr.1],
      by simp only [Result.toState, SymState.toState_getReg, hblCachedS.res, RegFile.get, E.eval,
           show (6152#64 : Word) = ADDR_PRF_CACHE + 8#64 from rfl]; rw [hmem1, hca.2, hsr.2.1],
      by simp only [Result.toState, SymState.toState_getReg, hblCachedS.res, RegFile.get, E.eval, hsr.2.2],
      (hmemC _).trans ((hmem1 _).trans hca.1),
      (hmemC _).trans ((hmem1 _).trans hca.2),
      hregs1.trans (SymState.regsPreserved hblCachedP u1 _) (fun _ h => h) (fun _ h => h),
      fun a _ => (hmemC a).trans (hmem1 a), rfl⟩

private theorem kg_sp_add_neg (sp v : Word) (k : Nat)
    (hv : v.toNat = 2 ^ 64 - k) (hsp_lo : 64 ≤ sp.toNat) (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  omega

private theorem kg_sp_sub48_add_off (sp : Word) (off k : Nat)
    (hsp_lo : 64 ≤ sp.toNat) (hoff : off ≤ 48) (hk : k + off = 48) :
    (sp - 48#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    show (48#64 : Word).toNat = 48 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem kg_hbl_ep_store (leaf ci : Nat) (hciLt : ci < 23)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (top : Node) (epsRev : List Node) (hlen : epsRev.length = ci) (u5 : MachineState)
    (hu5pc : u5.pc = 0x12bc#64) (hu5sp : u5.getReg .x2 = sp + 0xffffffffffffffd0#64)
    (hu5tr : KgTreeRegs u5)
    (hu5_14 : u5.getReg .x14 = nodeLo0 top) (hu5_15 : u5.getReg .x15 = nodeLo1 top)
    (hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit top))
    (hu5Leaf : u5.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf)
    (hu5Ci : u5.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 ci)
    (hu5Hi : u5.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse))
    (hu5Ebuf : EbufAt u5 epsRev.reverse) :
    ∃ u6 : MachineState,
      Steps keygenImage u5 15 15 u6 ∧
      u6.pc = 0x11c4#64 ∧
      u6.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
      KgTreeRegs u6 ∧
      u6.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
      u6.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 (ci + 1) ∧
      u6.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) ∧
      EbufAt u6 (top :: epsRev).reverse ∧
      RegsPreserved hblLoopClob u5 u6 ∧
      MemEqOutside [(0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] u5 u6 := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := kg_sp_add_neg sp _ 48 rfl (by omega) (by decide) (by decide)
  have hsp32 : (sp - 48#64) + 32#64 = sp - 16#64 := kg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)
  have hsp40 : (sp - 48#64) + 40#64 = sp - 8#64 := kg_sp_sub48_add_off sp 40 8 (by omega) (by decide) (by decide)
  have hsp16 : (sp - 48#64) + 16#64 = sp - 32#64 := kg_sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)
  have hvalSub : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    exact accessValid_of_nat _ 8 (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [MEMORY_BYTES] at hspHi ⊢; omega)
      (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hneSub : ∀ a b : Nat, 8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab =>
    hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  have hu5sp' : u5.getReg .x2 = sp - 48#64 := hu5sp.trans h48
  have hu5Ci' : u5.getMem (sp - 16#64) = BitVec.ofNat 64 ci := by rw [← hsp32, ← h48]; exact hu5Ci
  have hu5Hi' : u5.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) := by rw [← hsp40, ← h48]; exact hu5Hi
  have hu5Leaf' : u5.getMem (sp - 32#64) = BitVec.ofNat 64 leaf := by rw [← hsp16, ← h48]; exact hu5Leaf
  have hsubEp1 : CodeAt keygenImage 0x12bc#64 hblEpSt := kg_code_sub (lo := 175) (len := 8) (by rw [keygenCode_length]; decide)
  have heb0 : (BitVec.ofNat 64 ci <<< 4) + 0x1400#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ADDR_EBUF]; omega
  have heb8 : (BitVec.ofNat 64 ci <<< 4) + 0x1408#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ADDR_EBUF]; omega
  have hebNe : ∀ a b : Nat, a < 400 → b < 400 → a ≠ b →
      ADDR_EBUF + BitVec.ofNat 64 a ≠ ADDR_EBUF + BitVec.ofNat 64 b := fun a b ha hb hab =>
    hne _ _ (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega)
  have hoblEp1 : hblEpStS.res.obligs u5 := by
    simp only [Result.obligs, hblEpStS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu5sp', hsp32, hu5Ci', show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8]
    exact ⟨accessValid_of_nat _ 8 (by simp [ADDR_EBUF, MEMORY_BYTES]; omega) (by simp [ADDR_EBUF]; omega),
      accessValid_of_nat _ 8 (by simp [ADDR_EBUF, MEMORY_BYTES]; omega) (by simp [ADDR_EBUF]; omega),
      hvalSub 16 (by decide) (by decide) (by decide)⟩
  have hstEp1 : Steps keygenImage u5 8 8 (hblEpStS.res.st.toState u5 (hblEpStS.res.pc.eval u5)) :=
    Steps.of_eq (symRun_sound hblEpStS hsubEp1 u5 hu5pc hoblEp1) rfl rfl
  set u5b := hblEpStS.res.st.toState u5 (hblEpStS.res.pc.eval u5) with hu5b
  have hu5bpc : u5b.pc = 0x12dc#64 := by simp only [hu5b, SymState.toState_pc, hblEpStS.res, E.eval]
  have hregs5b : RegsPreserved hblLoopClob u5 u5b := SymState.regsPreserved hblEpStP u5 _
  have hu5bsp' : u5b.getReg .x2 = sp - 48#64 := (hregs5b .x2 (by decide)).trans hu5sp'
  have hu5b_7 : u5b.getReg .x7 = BitVec.ofNat 64 (nodeHiBit top) <<< ci := by
    simp only [hu5b, SymState.toState_getReg, hblEpStS.res, RegFile.get, E.eval, BinOp.eval,
      hu5sp', hsp32, hu5Ci', hu5_16]
    rw [show (BitVec.ofNat 64 ci).toNat % 64 = ci by rw [bv_ofNat_toNat_of_lt (by omega)]; omega]
  have hmemEp1 : MemEqOutside [(0x1400, 0x1580)] u5 u5b := SymState.memEqOutside u5 _ (by
    intro kv hkv addr had
    have hdE := had (0x1400, 0x1580) List.mem_cons_self
    simp only [hblEpStS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, hu5sp', hsp32, hu5Ci',
         show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8];
       exact hne _ _ (by simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat,
         show (0x1400#64 : Word).toNat = 0x1400 from rfl]; omega)))
  have hdisj_eb : ∀ k, 8 ≤ k → k ≤ 48 → ∀ r ∈ [(0x1400, 0x1580)],
      (sp - BitVec.ofNat 64 k).toNat < r.1 ∨ r.2 ≤ (sp - BitVec.ofNat 64 k).toNat := by
    intro k hk1 hk2 r hr; simp at hr; subst hr; right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hu5bCi : u5b.getMem (sp - 16#64) = BitVec.ofNat 64 ci := (hmemEp1 _ (hdisj_eb 16 (by decide) (by decide))).trans hu5Ci'
  have hu5bHi : u5b.getMem (sp - 8#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) :=
    (hmemEp1 _ (hdisj_eb 8 (by decide) (by decide))).trans hu5Hi'
  have hsubEp2 : CodeAt keygenImage 0x12dc#64 hblEpHi := kg_code_sub (lo := 183) (len := 7) (by rw [keygenCode_length]; decide)
  have hoblEp2 : hblEpHiS.res.obligs u5b := by
    simp only [Result.obligs, hblEpHiS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5bsp', hsp32, hsp40]
    exact ⟨hvalSub 16 (by decide) (by decide) (by decide), hvalSub 8 (by decide) (by decide) (by decide)⟩
  have hstEp2 : Steps keygenImage u5b 7 7 (hblEpHiS.res.st.toState u5b (hblEpHiS.res.pc.eval u5b)) :=
    Steps.of_eq (symRun_sound hblEpHiS hsubEp2 u5b hu5bpc hoblEp2) rfl rfl
  set u6 := hblEpHiS.res.st.toState u5b (hblEpHiS.res.pc.eval u5b) with hu6
  have hregs56 : RegsPreserved hblLoopClob u5 u6 :=
    hregs5b.trans (SymState.regsPreserved hblEpHiP u5b _) (fun _ h => h) (fun _ h => h)
  have hmemEp2 : MemEqOutside [(sp.toNat - 16, sp.toNat)] u5b u6 := SymState.memEqOutside u5b _ (by
    intro kv hkv addr had
    have hdS := had (sp.toNat - 16, sp.toNat) List.mem_cons_self
    simp only [hblEpHiS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hu5bsp', hsp32, hsp40];
       exact hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)))
  refine ⟨u6, Steps.of_eq (hstEp1.trans hstEp2) rfl rfl,
    by simp only [hu6, SymState.toState_pc, hblEpHiS.res, E.eval],
    (hregs56 .x2 (by decide)).trans hu5sp,
    kgTreeRegs_of_pres hu5tr hregs56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_, ?_, ?_, ?_, hregs56, ?_⟩
  · rw [h48, hsp16, hmemEp2 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      hmemEp1 _ (hdisj_eb 32 (by decide) (by decide)), hu5Leaf']
  · rw [h48, hsp32]
    simp only [hu6, SymState.toState_getMem, hblEpHiS.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu5bsp', hsp32, hsp40, hu5bCi, ite_true]
    exact bv_ofNat_add ci 1
  · rw [h48, hsp40, List.reverse_cons, kgNodesHiMask_append, List.length_reverse, hlen]
    simp only [hu6, SymState.toState_getMem, hblEpHiS.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu5bsp', hsp32, hsp40, hu5b_7, hu5bHi]
    rw [if_neg (hneSub 8 16 (by decide) (by decide) (by decide) (by decide) (by decide)), ite_true]
    have hltM : kgNodesHiMask epsRev.reverse < 2 ^ ci := by
      have := kgNodesHiMask_lt epsRev.reverse; rw [List.length_reverse, hlen] at this; exact this
    have hhb : nodeHiBit top < 2 := by unfold nodeHiBit; split_ifs <;> omega
    exact kg_or_shift hltM (by omega) (by have : 2 ^ (64 - ci) ≥ 2 := Nat.le_self_pow (by omega) 2; omega)
  · intro j hj
    rw [List.reverse_cons, List.length_append, List.length_singleton, List.length_reverse, hlen] at hj
    have hkeepEp2 : ∀ off : Nat, off = 0 ∨ off = 8 →
        u6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) =
        u5b.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) := fun off hoff =>
      hmemEp2 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega)
    by_cases hjc : j = ci
    · subst hjc
      have hgd : (top :: epsRev).reverse.getD j 0 = top := by
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]),
          List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero]; rfl
      rw [hgd]; refine ⟨?_, ?_⟩
      · rw [show (16 * j) = 16 * j + 0 by omega, hkeepEp2 0 (Or.inl rfl)]
        simp only [hu5b, SymState.toState_getMem, hblEpStS.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5sp', hsp32, hu5Ci', hu5_14, show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8, Nat.add_zero]
        rw [if_neg (hebNe (16 * j) (16 * j + 8) (by omega) (by omega) (by omega)), ite_true]
      · rw [hkeepEp2 8 (Or.inr rfl)]
        simp only [hu5b, SymState.toState_getMem, hblEpStS.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5sp', hsp32, hu5Ci', hu5_15, show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8, ite_true]
    · have hjlt : j < epsRev.reverse.length := by rw [List.length_reverse, hlen]; omega
      have hgd : (top :: epsRev).reverse.getD j 0 = epsRev.reverse.getD j 0 := by
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
      rw [hgd]
      have hkeepE : ∀ off : Nat, off = 0 ∨ off = 8 →
          u6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) =
          u5.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)) := by
        intro off hoff
        rw [hkeepEp2 off hoff]
        simp only [hu5b, SymState.toState_getMem, hblEpStS.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu5sp', hsp32, hu5Ci', show (4#64 : Word).toNat % 64 = 4 from rfl, heb0, heb8]
        rw [if_neg (hebNe (16 * j + off) (16 * ci + 8) (by omega) (by omega) (by omega)),
          if_neg (hebNe (16 * j + off) (16 * ci) (by omega) (by omega) (by omega))]
      exact ⟨(hkeepE 0 (Or.inl rfl)).trans (hu5Ebuf j hjlt).1, (hkeepE 8 (Or.inr rfl)).trans (hu5Ebuf j hjlt).2⟩
  · intro a ha
    have hS : ∀ r ∈ [(sp.toNat - 16, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; exact ha _ (by simp)
    have hE : ∀ r ∈ [(0x1400, 0x1580)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; simp at hr; subst hr; exact ha _ (by simp)
    exact (hmemEp2 a hS).trans (hmemEp1 a hE)

private theorem kg_hbl_chain_step (leaf ci : Nat) (hleaf : leaf < 480) (hciLt : ci < 23)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (sd : Node) (epsRev : List Node) (hlen : epsRev.length = ci) (u2 : MachineState)
    (hu2pc : u2.pc = 0x1278#64) (hu2sp : u2.getReg .x2 = sp + 0xffffffffffffffd0#64)
    (hu2tr : KgTreeRegs u2)
    (hu2_14 : u2.getReg .x14 = nodeLo0 sd) (hu2_15 : u2.getReg .x15 = nodeLo1 sd)
    (hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd))
    (hu2Leaf : u2.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf)
    (hu2Ci : u2.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 ci)
    (hu2Hi : u2.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse))
    (hebuf : EbufAt u2 epsRev.reverse) :
    SimRun keygenImage u2
      (chainComp (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) 0 1 0 (kgChainSteps ci) sd) 1050
      (fun u6 top c =>
        u6.pc = 0x11c4#64 ∧
        u6.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
        KgTreeRegs u6 ∧
        u6.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
        u6.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 (ci + 1) ∧
        u6.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) ∧
        EbufAt u6 (top :: epsRev).reverse ∧
        RegsPreserved hblLoopClob u2 u6 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] u2 u6 ∧
        c.blocks = kgChainSteps ci) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hsp_off : ∀ off ≤ 48, ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off :=
    fun off hoff => sp_sub48_add hspLo hspHi off hoff
  have hsp_valid : ∀ off ≤ 40, off % 8 = 0 → accessValid ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    exact accessValid_of_nat _ 8 (by rw [hsp_off off (by omega)]; simp only [MEMORY_BYTES] at hspHi ⊢; omega)
      (by rw [hsp_off off (by omega)]; omega)
  have hsubChP : CodeAt keygenImage 0x1278#64 hblChPre := kg_code_sub (lo := 158) (len := 16) (by rw [keygenCode_length]; decide)
  have hoblChP : hblChPreS.res.obligs u2 := by
    simp only [Result.obligs, hblChPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2sp]
    exact ⟨hsp_valid 16 (by decide) (by decide), hsp_valid 32 (by decide) (by decide)⟩
  have hstChP := symRun_sound hblChPreS hsubChP u2 hu2pc hoblChP
  set u3 := hblChPreS.res.st.toState u2 (hblChPreS.res.pc.eval u2) with hu3
  have hu3pc : u3.pc = 0x12b8#64 := by simp only [hu3, SymState.toState_pc, hblChPreS.res, E.eval]
  have hregs3 : RegsPreserved hblLoopClob u2 u3 := SymState.regsPreserved hblChPreP u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil hblChPreNil u2 _
  have hjal := kg_jal_at (idx := 174) (w := 0xde1ff0ef#32) (off := 0x1ffde0#21)
    (by rw [keygenCode_length]; decide) kg_w174 rfl u3 hu3pc
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ffde0#21) with hu4
  have hu4pc : u4.pc = KG_PC_run_chain := by
    change u3.pc + signExtend21 0x1ffde0#21 = KG_PC_run_chain
    rw [hu3pc, KG_PC_run_chain]; decide
  have hst24 : Steps keygenImage u2 17 17 u4 := Steps.of_eq (hstChP.trans hjal) (by rfl) (by rfl)
  have hu4_reg : ∀ r : Reg, r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hr => by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) := by
    rw [hu4_reg .x10 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval, BinOp.eval,
      hu2sp, hu2tr.1, hu2Leaf, hu2Ci,
      show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (24#64 : Word).toNat % 64 = 24 from rfl]
    rw [kg_or_shift (by decide) (by decide) (by decide)]
    rw [kg_or_shift (by decide) (by decide) (by omega)]
    rw [kg_or_shift (by omega) (by decide) (by omega)]
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 0 := by
    rw [hu4_reg .x11 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval, hu2tr.2.1]
  have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 0 := by
    rw [hu4_reg .x12 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval]
  have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (kgChainSteps ci) := by
    rw [hu4_reg .x13 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval, BinOp.eval,
      hu2sp, hu2Ci, hu2tr.2.2.2.2.1, hu2tr.2.2.2.2.2, kgChainSteps]
    by_cases h22 : ci < 22
    · have hlt : BitVec.ult (BitVec.ofNat 64 ci) 22#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      simp only [h22, ↓reduceIte, hlt]; decide
    · have hlt : BitVec.ult (BitVec.ofNat 64 ci) 22#64 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      simp only [h22, ↓reduceIte, hlt]; decide
  have hu4_14 : u4.getReg .x14 = nodeLo0 sd := by
    rw [hu4_reg .x14 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval, hu2_14]
  have hu4_15 : u4.getReg .x15 = nodeLo1 sd := by
    rw [hu4_reg .x15 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval, hu2_15]
  have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    rw [hu4_reg .x16 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval, hu2_16]
  have hu4_17 : u4.getReg .x17 = BitVec.ofNat 64 1 := by
    rw [hu4_reg .x17 (by decide)]
    simp only [hu3, SymState.toState_getReg, hblChPreS.res, RegFile.get, E.eval]
  have hu4_1 : u4.getReg .x1 = 0x12bc#64 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]; decide
  have hrc := runChain_spec codeAt_runChain_keygen u4 hu4pc
    (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) 0 0 (kgChainSteps ci) 1
    (by omega) (by unfold kgChainSteps; split_ifs <;> omega) (by decide) sd
    hu4_10 hu4_11 hu4_12 hu4_13 hu4_14 hu4_15 hu4_16 hu4_17
  have hrun := (SimRun.steps_then hst24 hrc).bind
    (ideal₂ := fun top => pure top)
    (m₂ := 15)
    (P₂ := fun _ top _ u6 top' c2 =>
      top' = top ∧
      u6.pc = 0x11c4#64 ∧
      u6.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
      KgTreeRegs u6 ∧
      u6.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
      u6.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 (ci + 1) ∧
      u6.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask (top :: epsRev).reverse) ∧
      EbufAt u6 (top :: epsRev).reverse ∧
      RegsPreserved hblLoopClob u2 u6 ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] u2 u6 ∧
      c2.blocks = 0)
    (by
      intro u5 top cR ⟨_, ⟨hu5pc, hu5_14, hu5_15, hu5_16, hregsRC, hmemRC, _, _, _⟩, _, _⟩ _
      have hu5pc' : u5.pc = 0x12bc#64 := by rw [hu5pc, hu4_1]; decide
      have hregs25 : RegsPreserved hblLoopClob u2 u5 := by
        have hRCsub : ∀ r, r ∈ runChainClob → r ∈ hblLoopClob := by decide
        intro r hr
        have hr1 : r ≠ .x1 := fun h => hr (by simp [hblLoopClob, h])
        rw [hregsRC r (fun hm => hr (hRCsub r hm)), hu4_reg r hr1, hregs3 r hr]
      have hu5sp : u5.getReg .x2 = sp + 0xffffffffffffffd0#64 := (hregs25 .x2 (by decide)).trans hu2sp
      have hmem25 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u2 u5 := by
        intro a ha; rw [hmemRC a ha, hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
      have hdisj_rc : ∀ off ≤ 40, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
          ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat < r.1 ∨
          r.2 ≤ ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat := by
        intro off hoff r hr; right; rw [hsp_off off (by omega)]
        rcases List.mem_cons.mp hr with rfl | h1
        · omega
        simp only [List.mem_singleton] at h1; subst h1; omega
      have hu5Ci : u5.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 ci :=
        (hmem25 _ (hdisj_rc 32 (by decide))).trans hu2Ci
      have hu5Hi : u5.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) :=
        (hmem25 _ (hdisj_rc 40 (by decide))).trans hu2Hi
      have hu5tr : KgTreeRegs u5 :=
        kgTreeRegs_of_pres hu2tr hregs25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hu5Leaf : u5.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf :=
        (hmem25 _ (hdisj_rc 16 (by decide))).trans hu2Leaf
      have hu5Ebuf : EbufAt u5 epsRev.reverse := by
        intro j hj
        have hjlt : j < 23 := by rw [List.length_reverse, hlen] at hj; omega
        have haRC : ∀ off : Nat, off = 0 ∨ off = 8 →
            ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
              (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < r.1 ∨
              r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
          intro off hoff r hr; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]
          rcases List.mem_cons.mp hr with rfl | h1
          · omega
          · simp only [List.mem_singleton] at h1; subst h1; omega
        exact ⟨(hmem25 _ (by simpa using haRC 0 (Or.inl rfl))).trans (hebuf j hj).1,
               (hmem25 _ (haRC 8 (Or.inr rfl))).trans (hebuf j hj).2⟩
      obtain ⟨u6, hstEp, hu6pc, hu6sp, hu6tr, hu6Leaf, hu6Ci, hu6Hi, hu6Ebuf, hregs56, hmem56⟩ :=
        kg_hbl_ep_store leaf ci hciLt sp hspLo hspHi hspAl top epsRev hlen u5
          hu5pc' hu5sp hu5tr hu5_14 hu5_15 hu5_16 hu5Leaf hu5Ci hu5Hi hu5Ebuf
      refine (SimRun.of_steps_val top hstEp).conseq (by decide) ?_
      rintro u6' top' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, hu6pc, hu6sp, hu6tr, hu6Leaf, hu6Ci, hu6Hi, hu6Ebuf,
        hregs25.trans hregs56 (fun _ h => h) (fun _ h => h), ?_, rfl⟩
      intro a ha
      have h56 : ∀ r ∈ ([(0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | h1
        · exact ha _ (by simp)
        · simp at h1; subst h1; exact ha _ (by simp)
      have hRC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | h1
        · exact ha _ (by simp)
        · simp at h1; subst h1; exact ha _ (by simp)
      exact (hmem56 a h56).trans (hmem25 a hRC))
  rw [← bind_pure (chainComp (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) 0 1 0 (kgChainSteps ci) sd)]
  refine hrun.conseq (by change 17 + (12 + 28 * kgChainSteps ci) + 15 ≤ 1050; unfold kgChainSteps; split_ifs <;> omega) ?_
  rintro u6 top c ⟨u5, top0, c1, c2, ⟨cRC, ⟨_, _, _, _, _, _, _, _, hblkRC, _⟩, _, hc1⟩, _,
    ⟨htopeq, hpc6, hsp6, htr6, hlf6, hci6, hhi6, heb6, hregs6, hmem6, hblk2⟩, _, hc⟩ _
  subst htopeq hc1 hc
  exact ⟨hpc6, hsp6, htr6, hlf6, hci6, hhi6, heb6, hregs6, hmem6,
    by simp only [ExecCost.add, hblkRC, hblk2, Nat.zero_add, Nat.add_zero]⟩

private theorem kg_loop_step_le (rem : Nat) : 44 + (1200 * rem + 1060) ≤ 1200 * (rem + 1) + 10 := by omega
private theorem kg_ch_step_le (rem : Nat) : 1050 + (1200 * rem + 10) ≤ 1200 * rem + 1060 := by omega
private theorem kg_leaf_step_le : 8 + (1200 * 23 + 10) + 280 ≤ 29000 := by omega

private theorem kg_hbl_loop (skSeed : BitVec 128) (leaf : Nat) (hleaf : leaf < 480)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0) :
    ∀ (rem ci : Nat) (_hsum : ci + rem = 23) (cached : BitVec 128) (epsRev : List Node)
      (_hlen : epsRev.length = ci) (s : MachineState),
      s.pc = 0x11c4#64 →
      s.getReg .x2 = sp + 0xffffffffffffffd0#64 →
      KgTreeRegs s →
      SkSeedAt s skSeed →
      s.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf →
      s.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 ci →
      s.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask epsRev.reverse) →
      (ci % 2 = 1 → s.getMem ADDR_PRF_CACHE = cached.extractLsb' 0 64 ∧
                     s.getMem (ADDR_PRF_CACHE + 8#64) = cached.extractLsb' 64 64) →
      EbufAt s epsRev.reverse →
      SimRun keygenImage s (kgWotsChains skSeed leaf rem ci cached epsRev) (1200 * rem + 10)
        (fun t eps c =>
          t.pc = 0x12f8#64 ∧
          t.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
          KgTreeRegs t ∧
          SkSeedAt t skSeed ∧
          t.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
          t.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask eps) ∧
          eps.length = 23 ∧
          EbufAt t eps ∧
          RegsPreserved hblLoopClob s t ∧
          MemEqOutside [(0x1000, 0x1900), (sp.toNat - 16, sp.toNat)] s t ∧
          c.blocks = kgWotsChainBlocks rem ci) := by
  have hsp_off : ∀ off ≤ 48, ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off :=
    fun off hoff => sp_sub48_add hspLo hspHi off hoff
  have hsp_valid : ∀ off ≤ 40, off % 8 = 0 → accessValid ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    exact accessValid_of_nat _ 8 (by rw [hsp_off off (by omega)]; simp only [MEMORY_BYTES] at hspHi ⊢; omega)
      (by rw [hsp_off off (by omega)]; omega)
  intro rem
  induction rem with
  | zero =>
    intro ci hsum cached epsRev hlen s hpc hsp htr hsk hmLeaf hmCi hmHi _ hebuf
    have hci23 : ci = 23 := by omega
    subst hci23
    have hsubChk : CodeAt keygenImage 0x11c4#64 hblChkBlk := kg_code_sub (lo := 113) (len := 2) (by rw [keygenCode_length]; decide)
    have hoblChk : hblChkSym.res.obligs s := by
      simp only [Result.obligs, hblChkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
      exact hsp_valid 32 (by decide) (by decide)
    have hstChk := symRun_sound hblChkSym hsubChk s hpc hoblChk
    set u := hblChkSym.res.st.toState s (hblChkSym.res.pc.eval s) with hu
    have hregs : RegsPreserved hblLoopClob s u := SymState.regsPreserved hblChkPres s _
    have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hblChkMemNil s _
    have hupc : u.pc = 0x12f8#64 := by
      simp only [hu, SymState.toState_pc, hblChkSym.res, E.eval, CmpOp.eval, BinOp.eval, hsp, hmCi, htr.2.2.2.1]
      decide
    refine (SimRun.of_steps_val epsRev.reverse (Steps.of_eq hstChk (by rfl) (by rfl))).conseq (by change 2 ≤ _; omega) ?_
    rintro t y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨hupc, (hregs .x2 (by decide)).trans hsp,
      kgTreeRegs_of_pres htr hregs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨(hmem _).trans hsk.1, (hmem _).trans hsk.2⟩,
      (hmem _).trans hmLeaf, (hmem _).trans hmHi, by simp [hlen],
      fun j hj => ⟨(hmem _).trans (hebuf j hj).1, (hmem _).trans (hebuf j hj).2⟩,
      hregs, fun a _ => hmem a, rfl⟩
  | succ rem ih =>
    intro ci hsum cached epsRev hlen s hpc hsp htr hsk hmLeaf hmCi hmHi hcache hebuf
    have hciLt : ci < 23 := by omega
    have hSeed := kg_hbl_seed_step skSeed leaf ci hleaf hciLt sp hspLo hspHi hspAl cached s
      hpc hsp htr hsk hmLeaf hmCi hcache
    have hFull := hSeed.bind
      (ideal₂ := fun p => do
        let top ← chainComp (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) 0 1 0 (kgChainSteps ci) p.1
        kgWotsChains skSeed leaf rem (ci + 1) p.2 (top :: epsRev))
      (m₂ := 1200 * rem + 1060)
      (P₂ := fun u2 _ _ t eps c =>
        t.pc = 0x12f8#64 ∧
        t.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
        KgTreeRegs t ∧
        SkSeedAt t skSeed ∧
        t.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
        t.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask eps) ∧
        eps.length = 23 ∧
        EbufAt t eps ∧
        RegsPreserved hblLoopClob u2 t ∧
        MemEqOutside [(0x1000, 0x1900), (sp.toNat - 16, sp.toNat)] s t ∧
        c.blocks = kgChainSteps ci + kgWotsChainBlocks rem (ci + 1))
      (by
        intro u2 p cS ⟨hu2pc, hu2_14, hu2_15, hu2_16, hu2_c0, hu2_c8, hregsS, hmemS, _⟩ _
        have hu2sp : u2.getReg .x2 = sp + 0xffffffffffffffd0#64 := (hregsS .x2 (by decide)).trans hsp
        have hu2tr : KgTreeRegs u2 :=
          kgTreeRegs_of_pres htr hregsS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hdisj_sp : ∀ off ≤ 40, ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)),
            ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat < r.1 ∨
            r.2 ≤ ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat := by
          intro off hoff r hr; right; rw [hsp_off off (by omega)]
          rcases List.mem_cons.mp hr with rfl | h1
          · omega
          rcases List.mem_cons.mp h1 with rfl | h2
          · omega
          simp only [List.mem_singleton] at h2; subst h2; omega
        have hu2Ebuf : EbufAt u2 epsRev.reverse := by
          intro j hj
          have hdisj : ∀ off : Nat, off = 0 ∨ off = 8 →
              ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)),
                (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat < r.1 ∨
                r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + off)).toNat := by
            intro off hoff r hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]
            have : j < 23 := by rw [List.length_reverse, hlen] at hj; omega
            rcases List.mem_cons.mp hr with rfl | h1
            · omega
            rcases List.mem_cons.mp h1 with rfl | h2
            · omega
            simp only [List.mem_singleton] at h2; subst h2; omega
          exact ⟨(hmemS _ (by simpa using hdisj 0 (Or.inl rfl))).trans (hebuf j hj).1,
                 (hmemS _ (hdisj 8 (Or.inr rfl))).trans (hebuf j hj).2⟩
        have hCh := kg_hbl_chain_step leaf ci hleaf hciLt sp hspLo hspHi hspAl p.1 epsRev hlen u2
          hu2pc hu2sp hu2tr hu2_14 hu2_15 hu2_16
          ((hmemS _ (hdisj_sp 16 (by decide))).trans hmLeaf)
          ((hmemS _ (hdisj_sp 32 (by decide))).trans hmCi)
          ((hmemS _ (hdisj_sp 40 (by decide))).trans hmHi) hu2Ebuf
        have hChRec := hCh.bind
          (ideal₂ := fun top => kgWotsChains skSeed leaf rem (ci + 1) p.2 (top :: epsRev))
          (m₂ := 1200 * rem + 10)
          (P₂ := fun u6 _ _ t eps c =>
            t.pc = 0x12f8#64 ∧
            t.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
            KgTreeRegs t ∧
            SkSeedAt t skSeed ∧
            t.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
            t.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask eps) ∧
            eps.length = 23 ∧
            EbufAt t eps ∧
            RegsPreserved hblLoopClob u2 t ∧
            MemEqOutside [(0x1000, 0x1900), (sp.toNat - 16, sp.toNat)] s t ∧
            c.blocks = kgWotsChainBlocks rem (ci + 1))
          (by
            intro u6 top cC ⟨hu6pc, hu6sp, hu6tr, hu6Leaf, hu6Ci, hu6Hi, hu6Ebuf, hregsC, hmemC, _⟩ _
            have hmem06 : MemEqOutside [(0x1000, 0x1900), (sp.toNat - 16, sp.toNat)] s u6 := fun a ha => by
              have h0 := ha (0x1000, 0x1900) List.mem_cons_self
              have h1 := ha (sp.toNat - 16, sp.toNat) (by simp)
              have haC : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1580), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
                  a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h2
                · omega
                rcases List.mem_cons.mp h2 with rfl | h3
                · omega
                rcases List.mem_cons.mp h3 with rfl | h4
                · omega
                simp at h4; subst h4; exact h1
              have haS : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x1810)] : List (Nat × Nat)),
                  a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h2
                · omega
                rcases List.mem_cons.mp h2 with rfl | h3
                · omega
                simp at h3; subst h3; omega
              exact (hmemC a haC).trans (hmemS a haS)
            have hu6sk : SkSeedAt u6 skSeed := skSeedAt_of_frame hsk hmem06
              (by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · left; omega
                · simp only [List.mem_singleton] at h1; subst h1; left; omega)
              (by
                intro r hr; rcases List.mem_cons.mp hr with rfl | h1
                · left; omega
                · simp only [List.mem_singleton] at h1; subst h1; left; omega)
            have hu6Cache : (ci + 1) % 2 = 1 →
                u6.getMem ADDR_PRF_CACHE = p.2.extractLsb' 0 64 ∧
                u6.getMem (ADDR_PRF_CACHE + 8#64) = p.2.extractLsb' 64 64 := by
              intro _
              have hdisjC : ∀ a : Word, a.toNat = 0x1800 ∨ a.toNat = 0x1808 → u6.getMem a = u2.getMem a := by
                intro a ha; apply hmemC; intro r hr
                rcases List.mem_cons.mp hr with rfl | h1
                · omega
                rcases List.mem_cons.mp h1 with rfl | h2
                · omega
                rcases List.mem_cons.mp h2 with rfl | h3
                · omega
                simp at h3; subst h3; omega
              exact ⟨(hdisjC _ (Or.inl rfl)).trans hu2_c0, (hdisjC _ (Or.inr (by decide))).trans hu2_c8⟩
            have hrec := ih (ci + 1) (by omega) p.2 (top :: epsRev) (by simp [hlen]) u6
              hu6pc hu6sp hu6tr hu6sk hu6Leaf hu6Ci hu6Hi hu6Cache hu6Ebuf
            refine hrec.conseq le_rfl ?_
            rintro t eps cR ⟨htpc, htsp, httr, htsk, htlf, hthi, htlen, hteb, htregs, htfrm, htblk⟩ _
            exact ⟨htpc, htsp, httr, htsk, htlf, hthi, htlen, hteb,
              hregsC.trans htregs (fun _ h => h) (fun _ h => h),
              fun a ha => (htfrm a ha).trans (hmem06 a ha), htblk⟩)
        refine hChRec.conseq (kg_ch_step_le rem) ?_
        rintro t eps c ⟨u6, top, c1, c2, ⟨_, _, _, _, _, _, _, _, _, hblkC⟩, _,
          ⟨htpc, htsp, httr, htsk, htlf, hthi, htlen, hteb, htregs, htfrm, htblk⟩, _, hc⟩ _
        subst hc
        exact ⟨htpc, htsp, httr, htsk, htlf, hthi, htlen, hteb, htregs, htfrm,
          by simp only [ExecCost.add, hblkC, htblk]⟩)
    unfold kgWotsChains
    refine hFull.conseq (kg_loop_step_le rem) ?_
    rintro t eps c ⟨u2, p, c1, c2, ⟨_, _, _, _, _, _, hregsS, _, hblkS⟩, _,
      ⟨htpc, htsp, httr, htsk, htlf, hthi, htlen, hteb, htregs, htfrm, htblk⟩, _, hc⟩ _
    subst hc
    exact ⟨htpc, htsp, httr, htsk, htlf, hthi, htlen, hteb,
      hregsS.trans htregs (fun _ h => h) (fun _ h => h), htfrm,
      by simp only [ExecCost.add, kgWotsChainBlocks, hblkS, htblk, Nat.add_assoc]⟩

private theorem kg_hbl_pk_epilogue (leaf : Nat) (hleaf : leaf < 480)
    (sp ra0 s11_0 : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (eps : List Node) (hepsLen : eps.length = 23) (u1 : MachineState)
    (hu1pc : u1.pc = 0x12f8#64) (hu1sp : u1.getReg .x2 = sp + 0xffffffffffffffd0#64)
    (hu1tr : KgTreeRegs u1)
    (hu1Ra : u1.getMem (sp + 0xffffffffffffffd0#64) = ra0)
    (hu1S11 : u1.getMem ((sp + 0xffffffffffffffd0#64) + 8#64) = s11_0)
    (hu1Leaf : u1.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf)
    (hu1Hi : u1.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask eps))
    (hu1Ebuf : EbufAt u1 eps) :
    SimRun keygenImage u1
      (do let ans ← HashSpec.query (kgWotsPkQuery leaf eps); pure (merkleNodeOf ans)) 280
      (fun t nd c =>
        t.pc = ra0 &&& ~~~1#64 ∧
        t.getReg .x1 = ra0 ∧
        t.getReg .x2 = sp ∧
        t.getReg .x27 = s11_0 ∧
        t.getReg .x14 = nodeLo0 nd ∧
        t.getReg .x15 = nodeLo1 nd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
        RegsPreserved (.x2 :: .x27 :: hblLoopClob) u1 t ∧
        MemEqOutside [(0x1000, 0x1900)] u1 t ∧
        c.blocks = 6) := by
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hsp_off : ∀ off ≤ 48, ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off :=
    fun off hoff => sp_sub48_add hspLo hspHi off hoff
  have hsp_valid : ∀ off ≤ 40, off % 8 = 0 → accessValid ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    exact accessValid_of_nat _ 8 (by rw [hsp_off off (by omega)]; simp only [MEMORY_BYTES] at hspHi ⊢; omega)
      (by rw [hsp_off off (by omega)]; omega)
  have hsubPkP : CodeAt keygenImage 0x12f8#64 hblPkPre := kg_code_sub (lo := 190) (len := 17) (by rw [keygenCode_length]; decide)
  have hoblPkP : hblPkPreS.res.obligs u1 := by
    simp only [Result.obligs, hblPkPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1sp]
    exact ⟨hsp_valid 40 (by decide) (by decide), hsp_valid 16 (by decide) (by decide)⟩
  have hstPkP := symRun_sound hblPkPreS hsubPkP u1 hu1pc hoblPkP
  set u2 := hblPkPreS.res.st.toState u1 (hblPkPreS.res.pc.eval u1) with hu2
  have hu2pc : u2.pc = 0x133c#64 := by simp only [hu2, SymState.toState_pc, hblPkPreS.res, E.eval]
  have hregs2 : RegsPreserved hblLoopClob u1 u2 := SymState.regsPreserved hblPkPreP u1 _
  have hu2_5 : u2.getReg .x5 = ADDR_HBUF := by simp only [hu2, SymState.toState_getReg, hblPkPreS.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu2_6 : u2.getReg .x6 = ADDR_EBUF + BitVec.ofNat 64 (8 * (46 - 46)) := by
    simp only [hu2, SymState.toState_getReg, hblPkPreS.res, RegFile.get, E.eval, ADDR_EBUF]; rfl
  have hu2_7 : u2.getReg .x7 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (46 - 46)) := by
    simp only [hu2, SymState.toState_getReg, hblPkPreS.res, RegFile.get, E.eval, ADDR_HBUF]; rfl
  have hu2_29 : u2.getReg .x29 = ADDR_HBUF + 384#64 := by
    simp only [hu2, SymState.toState_getReg, hblPkPreS.res, RegFile.get, E.eval, BinOp.eval, ADDR_HBUF, hu1tr.2.2.2.1]; decide
  have hmem2 : MemEqOutside [(0x1000, 0x1010)] u1 u2 := SymState.memEqOutside u1 _ (by
    intro kv hkv addr had
    have hdisj := had (0x1000, 0x1010) List.mem_cons_self
    simp only [hblPkPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
  have hu2_h0 : u2.getMem ADDR_HBUF = BitVec.ofNat 64 (8 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + kgNodesHiMask eps * 2 ^ 24) := by
    simp only [hu2, SymState.toState_getMem, hblPkPreS.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_HBUF, hu1sp, hu1tr.1, hu1Leaf, hu1Hi,
      show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (24#64 : Word).toNat % 64 = 24 from rfl]
    rw [if_neg (by decide), ite_true]
    have hmlt : kgNodesHiMask eps < 2 ^ 23 := by rw [← hepsLen]; exact kgNodesHiMask_lt eps
    rw [kg_or_shift (by decide) (by decide) (by decide)]
    rw [kg_or_shift (by decide) (by decide) (by omega)]
    rw [kg_or_shift (by omega) (by decide) (by omega)]
  have hu2_h8 : u2.getMem (ADDR_HBUF + 8#64) = 0#64 := by
    simp only [hu2, SymState.toState_getMem, hblPkPreS.res, memEval, Addr.eval, E.eval,
      ADDR_HBUF, show (0x1000#64 + 8#64 = 0x1008#64) from rfl, ite_true, hu1tr.2.1]
  obtain ⟨u3, hstCp, hu3pc, hu3_5, hu3_7, hu3Cp, hregs3, hmem3⟩ :=
    kg_hbl_copy_loop 46 (le_refl _) u2 hu2pc hu2_5 hu2_6 hu2_7 hu2_29
  have hu3pc' : u3.pc = 0x1350#64 := by simpa using hu3pc
  have hsubZp : CodeAt keygenImage 0x1350#64 hblZpadChk := kg_code_sub (lo := 212) (len := 2) (by rw [keygenCode_length]; decide)
  have hstZp := symRun_sound hblZpadChkS hsubZp u3 hu3pc' trivial
  set u4 := hblZpadChkS.res.st.toState u3 (hblZpadChkS.res.pc.eval u3) with hu4
  have hu4pc : u4.pc = 0x1364#64 := by
    simp only [hu4, SymState.toState_pc, hblZpadChkS.res, E.eval, CmpOp.eval, BinOp.eval, hu3_5, hu3_7, ADDR_HBUF]; decide
  have hregs4 : RegsPreserved hblLoopClob u3 u4 := SymState.regsPreserved hblZpadChkP u3 _
  have hmem4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil hblZpadChkNil u3 _
  have hu4_5 : u4.getReg .x5 = ADDR_HBUF := by
    simp only [hu4, SymState.toState_getReg, hblZpadChkS.res, RegFile.get, E.eval, hu3_5]
  have hsubPkH : CodeAt keygenImage 0x1364#64 hblPkHash := kg_code_sub (lo := 217) (len := 5) (by rw [keygenCode_length]; decide)
  have hstPkH := symRun_sound hblPkHashS hsubPkH u4 hu4pc trivial
  set u5 := hblPkHashS.res.st.toState u4 (hblPkHashS.res.pc.eval u4) with hu5
  have hu5pc : u5.pc = 0x1378#64 := by simp only [hu5, SymState.toState_pc, hblPkHashS.res, E.eval]
  have hregs5 : RegsPreserved hblLoopClob u4 u5 := SymState.regsPreserved hblPkHashP u4 _
  have hmem5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil hblPkHashNil u4 _
  have hst15 : Steps keygenImage u1 254 254 u5 :=
    Steps.of_eq (((hstPkP.trans hstCp).trans hstZp).trans hstPkH) (by rfl) (by rfl)
  have hf_ec : fetch keygenImage u5 = some (.base .ECALL) :=
    kg_ecall_at (idx := 222) (by rw [keygenCode_length]; decide) kg_w222 u5 hu5pc
  have hu5_5 : u5.getReg .x5 = 0#64 := by simp only [hu5, SymState.toState_getReg, hblPkHashS.res, RegFile.get, E.eval]
  have hu5_10 : u5.getReg .x10 = ADDR_HBUF := by simp only [hu5, SymState.toState_getReg, hblPkHashS.res, RegFile.get, E.eval, hu4_5]
  have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by simp only [hu5, SymState.toState_getReg, hblPkHashS.res, RegFile.get, E.eval]
  have hu5_12 : u5.getReg .x12 = ADDR_HOUT := by simp only [hu5, SymState.toState_getReg, hblPkHashS.res, RegFile.get, E.eval, ADDR_HOUT]
  have hhv : hashArgumentsValid u5 = true :=
    hashArgumentsValid_of u5 ADDR_HBUF ADDR_HOUT 6 hu5_10 hu5_11 hu5_12 (by decide)
      (by decide) (by simp [ADDR_HBUF, MEMORY_BYTES]) (by decide) (by simp [ADDR_HOUT, MEMORY_BYTES])
  have hq : hashInput u5 = kgWotsPkQuery leaf eps := by
    rw [hashInput_eq_mkQuery u5 ADDR_HBUF 6 (by decide) hu5_10 hu5_11 (by decide) (by simp [ADDR_HBUF])]
    apply mkQuery_congr; intro k hk
    rw [hmem5, hmem4]
    by_cases hk0 : k = 0
    · subst hk0
      have hdisj : ∀ r ∈ [(0x1010 + 8 * (46 - 46), 0x1180)],
          (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)).toNat < r.1 ∨
          r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)).toNat := by
        intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF]
      rw [hmem3 _ hdisj]; simpa using hu2_h0
    · by_cases hk1 : k = 1
      · subst hk1
        have hdisj : ∀ r ∈ [(0x1010 + 8 * (46 - 46), 0x1180)],
            (ADDR_HBUF + BitVec.ofNat 64 (8 * 1)).toNat < r.1 ∨
            r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 (8 * 1)).toNat := by
          intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF]
        rw [hmem3 _ hdisj]; simpa using hu2_h8
      · have hkge : 2 ≤ k := by omega
        have hjlt : k - 2 < 46 := by omega
        have haddr : ADDR_HBUF + BitVec.ofNat 64 (8 * k) = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (k - 2)) :=
          congrArg (ADDR_HBUF + ·) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
        rw [haddr, hu3Cp (k - 2) hjlt (by omega)]
        have hdisjE : ∀ r ∈ [(0x1000, 0x1010)],
            (ADDR_EBUF + BitVec.ofNat 64 (8 * (k - 2))).toNat < r.1 ∨
            r.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (8 * (k - 2))).toNat := by
          intro r hr; simp at hr; subst hr; right
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_EBUF]; omega
        rw [hmem2 _ hdisjE]
        have hci : (k - 2) / 2 < eps.length := by omega
        simp only [hk0, hk1, ↓reduceIte, hci]
        have heb := hu1Ebuf ((k - 2) / 2) hci
        by_cases hmod : (k - 2) % 2 = 0
        · simp only [hmod, ↓reduceIte]
          have heq : 8 * (k - 2) = 16 * ((k - 2) / 2) := by omega
          rw [heq]; exact heb.1
        · simp only [hmod, ↓reduceIte]
          have heq : 8 * (k - 2) = 16 * ((k - 2) / 2) + 8 := by omega
          rw [heq]; exact heb.2
  have hhash := SimRun.of_hash hf_ec hu5_5 hhv hq
  have hrun := (SimRun.steps_then hst15 hhash).bind
    (ideal₂ := fun ans => pure (merkleNodeOf ans))
    (m₂ := 25)
    (P₂ := fun _ ans _ t nd c2 =>
      t.pc = ra0 &&& ~~~1#64 ∧
      t.getReg .x1 = ra0 ∧
      t.getReg .x2 = sp ∧
      t.getReg .x27 = s11_0 ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x2 :: .x27 :: hblLoopClob) u1 t ∧
      MemEqOutside [(0x1000, 0x1900)] u1 t ∧
      c2.blocks = 0)
    (by
      intro u6 ans c1 ⟨_, ⟨hu6eq, _⟩, _, _⟩ _
      subst hu6eq
      have hu6pc : (writeHash u5 ans).pc = 0x137c#64 := by change u5.pc + 4#64 = _; rw [hu5pc]; rfl
      have hsubRed : CodeAt keygenImage 0x137c#64 hblRedPre := kg_code_sub (lo := 223) (len := 2) (by rw [keygenCode_length]; decide)
      have hstRedP := symRun_sound hblRedPreS hsubRed (writeHash u5 ans) hu6pc trivial
      set u7 := hblRedPreS.res.st.toState (writeHash u5 ans) (hblRedPreS.res.pc.eval (writeHash u5 ans)) with hu7
      have hu7pc : u7.pc = 0x1384#64 := by simp only [hu7, SymState.toState_pc, hblRedPreS.res, E.eval]
      have hjal := kg_jal_at (idx := 225) (w := 0xcd9ff0ef#32) (off := 0x1ffcd8#21)
        (by rw [keygenCode_length]; decide) kg_w225 rfl u7 hu7pc
      set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 0x1ffcd8#21) with hu8
      have hu8pc : u8.pc = KG_PC_hout_red := by
        change u7.pc + signExtend21 0x1ffcd8#21 = KG_PC_hout_red
        rw [hu7pc, KG_PC_hout_red]; decide
      have hmem7 : ∀ a, u7.getMem a = (writeHash u5 ans).getMem a := SymState.memEq_of_nil hblRedPreNil _ _
      have hwh := writeHash_getMem_eq u5 ans; rw [hu5_12] at hwh
      have hu8_reg : ∀ r : Reg, r ≠ .x1 → u8.getReg r = u7.getReg r := fun r hr => by
        rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hu8_10 : u8.getReg .x10 = 120#64 := by
        rw [hu8_reg .x10 (by decide)]; simp only [hu7, SymState.toState_getReg, hblRedPreS.res, RegFile.get, E.eval]
      have hu8_11 : u8.getReg .x11 = 134#64 := by
        rw [hu8_reg .x11 (by decide)]; simp only [hu7, SymState.toState_getReg, hblRedPreS.res, RegFile.get, E.eval]
      have hu8_1 : u8.getReg .x1 = 0x1388#64 := by
        rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu7pc]; decide
      obtain ⟨u9, hstHR, hu9pc, hu9_14, hu9_15, hu9_16, hregsHR, hmemHR⟩ :=
        houtRed_merkle_spec codeAt_houtRed_keygen u8 hu8pc ans
          (by simp only [hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7]; exact hwh.1)
          (by simp only [hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7]; exact hwh.2.1)
          (by simp only [hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7]; exact hwh.2.2.1)
          hu8_10 hu8_11
      have hu9pc' : u9.pc = 0x1388#64 := by rw [hu9pc, hu8_1]; decide
      have hregs19 : RegsPreserved hblLoopClob u1 u9 := by
        have h15 : RegsPreserved hblLoopClob u1 u5 :=
          ((hregs2.trans hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h)).trans
            hregs5 (fun _ h => h) (fun _ h => h)
        have h57 : RegsPreserved hblLoopClob u5 u7 :=
          (writeHash_regsPreserved hblLoopClob u5 ans).trans (SymState.regsPreserved hblRedPreP _ _)
            (fun _ h => h) (fun _ h => h)
        have hHRsub : ∀ r, r ∈ houtRedClob → r ∈ hblLoopClob := by decide
        intro r hr
        have hr1 : r ≠ .x1 := fun h => hr (by simp [hblLoopClob, h])
        rw [hregsHR r (fun hm => hr (hHRsub r hm)), hu8_reg r hr1, h57 r hr, h15 r hr]
      have hmem19 : MemEqOutside [(0x1000, 0x1900)] u1 u9 := by
        intro a ha
        have ha0 := ha (0x1000, 0x1900) List.mem_cons_self
        have h2 : ∀ r ∈ [(0x1000, 0x1010)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; omega
        have h3 : ∀ r ∈ [(0x1010 + 8 * (46 - 46), 0x1180)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; omega
        have hwne : (writeHash u5 ans).getMem a = u5.getMem a :=
          writeHash_getMem_ne u5 ans a
            (by rw [hu5_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
            (by rw [hu5_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
            (by rw [hu5_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
            (by rw [hu5_12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
        rw [hmemHR a, hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7 a,
          hwne, hmem5 a, hmem4 a, hmem3 a h3, hmem2 a h2]
      have hu9sp : u9.getReg .x2 = sp + 0xffffffffffffffd0#64 := (hregs19 .x2 (by decide)).trans hu1sp
      have hsubEpi : CodeAt keygenImage 0x1388#64 hblEpiBlk := kg_code_sub (lo := 226) (len := 3) (by rw [keygenCode_length]; decide)
      have hoblEpi : hblEpiSym.res.obligs u9 := by
        simp only [Result.obligs, hblEpiSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9sp]
        exact ⟨hsp_valid 8 (by decide) (by decide), by simpa [BitVec.add_zero] using hsp_valid 0 (by decide) (by decide)⟩
      have hstEpi := symRun_sound hblEpiSym hsubEpi u9 hu9pc' hoblEpi
      set u10 := hblEpiSym.res.st.toState u9 (hblEpiSym.res.pc.eval u9) with hu10
      have hu10pc : u10.pc = 0x1394#64 := by simp only [hu10, SymState.toState_pc, hblEpiSym.res, E.eval]
      have hret := Steps.of_ret (kg_code_sub (lo := 229) (len := 1) (by rw [keygenCode_length]; decide)) 0 rfl u10 hu10pc
      have hstTail : Steps keygenImage (writeHash u5 ans) 22 25 (u10.setPC (u10.getReg .x1 &&& ~~~1#64)) :=
        Steps.of_eq ((((hstRedP.trans hjal).trans hstHR).trans hstEpi).trans hret) (by rfl) (by rfl)
      have hu9Ra : u9.getMem (sp + 0xffffffffffffffd0#64) = ra0 := by
        rw [hmem19 _ (fun r hr => by simp at hr; subst hr; right; have := hsp_off 0 (by decide); rw [BitVec.add_zero] at this; omega), hu1Ra]
      have hu9S11 : u9.getMem ((sp + 0xffffffffffffffd0#64) + 8#64) = s11_0 := by
        rw [hmem19 _ (fun r hr => by simp at hr; subst hr; right; rw [hsp_off 8 (by decide)]; omega), hu1S11]
      have hregsEpi : RegsPreserved [.x1, .x2, .x27] u9 u10 := SymState.regsPreserved hblEpiPres u9 _
      have hmemEpi : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil hblEpiNil u9 _
      refine (SimRun.of_steps_val (merkleNodeOf ans) hstTail).conseq (by decide) ?_
      rintro t nd c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · change u10.getReg .x1 &&& ~~~1#64 = _
        simp only [hu10, SymState.toState_getReg, hblEpiSym.res, RegFile.get, E.eval, hu9sp, hu9Ra]
      · rw [MachineState.getReg_setPC]
        simp only [hu10, SymState.toState_getReg, hblEpiSym.res, RegFile.get, E.eval, hu9sp, hu9Ra]
      · rw [MachineState.getReg_setPC]
        simp only [hu10, SymState.toState_getReg, hblEpiSym.res, RegFile.get, E.eval, BinOp.eval, hu9sp, sp_sub48_add48]
      · rw [MachineState.getReg_setPC]
        simp only [hu10, SymState.toState_getReg, hblEpiSym.res, RegFile.get, E.eval, BinOp.eval, hu9sp, hu9S11]
      · rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hu9_14]
      · rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hu9_15]
      · rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hu9_16]
      · intro r hr; rw [MachineState.getReg_setPC]
        have hr1 : r ≠ .x1 := fun h => hr (by simp [hblLoopClob, h])
        have hr2 : r ≠ .x2 := fun h => hr (by simp [h])
        have hr27 : r ≠ .x27 := fun h => hr (by simp [h])
        rw [hregsEpi r (by simp [hr1, hr2, hr27]), hregs19 r (fun m => hr (by simp [m]))]
      · intro a ha; rw [MachineState.getMem_setPC, hmemEpi a, hmem19 a ha])
  refine hrun.conseq (by decide) ?_
  rintro t nd c ⟨u6, ans, c1, c2, ⟨c0, ⟨_, hc0eq⟩, _, hc1eq⟩, _,
    ⟨hpcT, h1, h2, h27, h14, h15, h16, hregsT, hmemT, hblk2⟩, _, hcEq⟩ _
  subst hc0eq hc1eq hcEq
  exact ⟨hpcT, h1, h2, h27, h14, h15, h16, hregsT, hmemT, by simp only [ExecCost.add, hblk2]; rfl⟩

private theorem kg_hbl_prologue (skSeed : BitVec 128) (leaf : Nat)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = KG_PC_ht_build_leaf)
    (hsp : s.getReg .x2 = sp) (htr : KgTreeRegs s) (hsk : SkSeedAt s skSeed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 leaf) :
    ∃ u0 : MachineState,
      Steps keygenImage s 8 8 u0 ∧
      u0.pc = 0x11c4#64 ∧
      u0.getReg .x2 = sp + 0xffffffffffffffd0#64 ∧
      KgTreeRegs u0 ∧
      SkSeedAt u0 skSeed ∧
      u0.getMem (sp + 0xffffffffffffffd0#64) = s.getReg .x1 ∧
      u0.getMem ((sp + 0xffffffffffffffd0#64) + 8#64) = s.getReg .x27 ∧
      u0.getMem ((sp + 0xffffffffffffffd0#64) + 16#64) = BitVec.ofNat 64 leaf ∧
      u0.getMem ((sp + 0xffffffffffffffd0#64) + 32#64) = BitVec.ofNat 64 0 ∧
      u0.getMem ((sp + 0xffffffffffffffd0#64) + 40#64) = BitVec.ofNat 64 (kgNodesHiMask [].reverse) ∧
      RegsPreserved (.x2 :: .x27 :: kgClob) s u0 ∧
      MemEqOutside [(sp.toNat - 48, sp.toNat)] s u0 := by
  have h8  : sp + 0xfffffffffffffff8#64 = sp - 8#64  := kg_sp_add_neg sp _ 8  rfl (by omega) (by decide) (by decide)
  have h16 : sp + 0xfffffffffffffff0#64 = sp - 16#64 := kg_sp_add_neg sp _ 16 rfl (by omega) (by decide) (by decide)
  have h24 : sp + 0xffffffffffffffe8#64 = sp - 24#64 := kg_sp_add_neg sp _ 24 rfl (by omega) (by decide) (by decide)
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := kg_sp_add_neg sp _ 32 rfl (by omega) (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := kg_sp_add_neg sp _ 40 rfl (by omega) (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := kg_sp_add_neg sp _ 48 rfl (by omega) (by decide) (by decide)
  have hval : ∀ k, 8 ≤ k → k ≤ 48 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2 hal
    exact accessValid_of_nat _ 8 (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [MEMORY_BYTES] at hspHi ⊢; omega)
      (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hneSub : ∀ a b : Nat, 8 ≤ a → a ≤ 48 → 8 ≤ b → b ≤ 48 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab heq => by
    have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
  have hsubPro : CodeAt keygenImage 0x11a4#64 hblProBlk := kg_code_sub (lo := 105) (len := 8) (by rw [keygenCode_length]; decide)
  have hoblPro : hblProSym.res.obligs s := by
    simp only [Result.obligs, hblProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp,
      h8, h16, h24, h32, h40, h48]
    exact ⟨hval 8 (by decide) (by decide) (by decide), hval 16 (by decide) (by decide) (by decide),
      hval 24 (by decide) (by decide) (by decide), hval 32 (by decide) (by decide) (by decide),
      hval 40 (by decide) (by decide) (by decide), hval 48 (by decide) (by decide) (by decide)⟩
  have hstPro : Steps keygenImage s 8 8 (hblProSym.res.st.toState s (hblProSym.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound hblProSym hsubPro s hpc hoblPro) rfl rfl
  set u0 := hblProSym.res.st.toState s (hblProSym.res.pc.eval s) with hu0
  have hregsPro : RegsPreserved (.x2 :: .x27 :: kgClob) s u0 := SymState.regsPreserved hblProPres s _
  have hmemPro : MemEqOutside [(sp.toNat - 48, sp.toNat)] s u0 := SymState.memEqOutside s _ (by
    intro kv hkv addr had
    have hdisj := had (sp.toNat - 48, sp.toNat) List.mem_cons_self
    simp only [hblProSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48];
       intro heq; have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_sub] at h
       simp only [BitVec.toNat_ofNat] at h; omega))
  refine ⟨u0, hstPro,
    by simp only [hu0, SymState.toState_pc, hblProSym.res, E.eval],
    by simp only [hu0, SymState.toState_getReg, hblProSym.res, RegFile.get, E.eval, BinOp.eval, hsp],
    kgTreeRegs_of_pres htr hregsPro (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    skSeedAt_of_frame hsk hmemPro (by intro r hr; simp at hr; subst hr; omega) (by intro r hr; simp at hr; subst hr; omega),
    ?_, ?_, ?_, ?_, ?_, hregsPro, hmemPro⟩
  · rw [h48]; simp only [hu0, SymState.toState_getMem, hblProSym.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · rw [h48, kg_sp_sub48_add_off sp 8 40 (by omega) (by decide) (by decide)]
    simp only [hu0, SymState.toState_getMem, hblProSym.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · rw [h48, kg_sp_sub48_add_off sp 16 32 (by omega) (by decide) (by decide)]
    simp only [hu0, SymState.toState_getMem, hblProSym.res, memEval, Addr.eval, E.eval, hsp, ha0, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · rw [h48, kg_sp_sub48_add_off sp 32 16 (by omega) (by decide) (by decide)]
    simp only [hu0, SymState.toState_getMem, hblProSym.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48]
    repeat' first | rw [ite_true] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
  · rw [h48, kg_sp_sub48_add_off sp 40 8 (by omega) (by decide) (by decide)]
    simp only [hu0, SymState.toState_getMem, hblProSym.res, memEval, Addr.eval, E.eval, hsp, h8, h16, h24, h32, h40, h48, ite_true]
    rfl

theorem kgHtBuildLeaf_spec (skSeed : BitVec 128) (leaf : Nat) (hleaf : leaf < 480)
    (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES) (hspAl : sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = KG_PC_ht_build_leaf)
    (hsp : s.getReg .x2 = sp) (htr : KgTreeRegs s) (hsk : SkSeedAt s skSeed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 leaf) :
    SimRun keygenImage s (kgBuildLeaf skSeed leaf) 29000
      (fun t nd c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 nd ∧
        t.getReg .x15 = nodeLo1 nd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
        RegsPreserved kgClob s t ∧
        MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48, sp.toNat)] s t ∧
        c.blocks = 822) := by
  have hsp_off : ∀ off ≤ 48, ((sp + 0xffffffffffffffd0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off :=
    fun off hoff => sp_sub48_add hspLo hspHi off hoff
  obtain ⟨u0, hstPro, hu0pc, hu0sp, hu0tr, hu0sk, hu0Ra, hu0S11, hu0Leaf, hu0Ci, hu0Hi, hregsPro, hmemPro⟩ :=
    kg_hbl_prologue skSeed leaf sp hspLo hspHi hspAl s hpc hsp htr hsk ha0
  have hLoop := kg_hbl_loop skSeed leaf hleaf sp hspLo hspHi hspAl 23 0 rfl 0 [] rfl u0
    hu0pc hu0sp hu0tr hu0sk hu0Leaf hu0Ci hu0Hi (by omega) (fun j hj => by simp at hj)
  have hAll := (SimRun.steps_then hstPro hLoop).bind
    (ideal₂ := fun eps => do let ans ← HashSpec.query (kgWotsPkQuery leaf eps); pure (merkleNodeOf ans))
    (m₂ := 280)
    (P₂ := fun _ _ _ t nd c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved kgClob s t ∧
      MemEqOutside [(0x1000, 0x1900), (sp.toNat - 48, sp.toNat)] s t ∧
      c.blocks = 6)
    (by
      intro u1 eps cL ⟨_, ⟨hu1pc, hu1sp, hu1tr, _, hu1Leaf, hu1Hi, hepsLen, hu1Ebuf, hregsL, hmemL, _⟩, _, _⟩ _
      have hu1Ra : u1.getMem (sp + 0xffffffffffffffd0#64) = s.getReg .x1 := by
        rw [hmemL _ (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | h1
          · right; have := hsp_off 0 (by decide); rw [BitVec.add_zero] at this; omega
          · simp at h1; subst h1; left; have := hsp_off 0 (by decide); rw [BitVec.add_zero] at this; omega), hu0Ra]
      have hu1S11 : u1.getMem ((sp + 0xffffffffffffffd0#64) + 8#64) = s.getReg .x27 := by
        rw [hmemL _ (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | h1
          · right; rw [hsp_off 8 (by decide)]; omega
          · simp at h1; subst h1; left; rw [hsp_off 8 (by decide)]; omega), hu0S11]
      have hpk := kg_hbl_pk_epilogue leaf hleaf sp (s.getReg .x1) (s.getReg .x27) hspLo hspHi hspAl
        eps hepsLen u1 hu1pc hu1sp hu1tr hu1Ra hu1S11 hu1Leaf hu1Hi hu1Ebuf
      refine hpk.conseq le_rfl ?_
      rintro t nd c2 ⟨htpc, ht1, ht2, ht27, ht14, ht15, ht16, htregs, htmem, htblk⟩ _
      refine ⟨htpc, ht14, ht15, ht16, ?_, ?_, htblk⟩
      · intro r hr
        by_cases hr1 : r = .x1
        · subst hr1; exact ht1
        · by_cases hr2 : r = .x2
          · subst hr2; exact ht2.trans hsp.symm
          · by_cases hr27 : r = .x27
            · subst hr27; exact ht27
            · rw [htregs r (by simp [hblLoopClob, hr1, hr2, hr27, hr]),
                  hregsL r (by simp [hblLoopClob, hr1, hr]),
                  hregsPro r (by simp [hr2, hr27, hr])]
      · intro a ha
        have ha1 : ∀ r ∈ [(0x1000, 0x1900)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; exact ha (0x1000, 0x1900) List.mem_cons_self
        have ha2 : ∀ r ∈ ([(0x1000, 0x1900), (sp.toNat - 16, sp.toNat)] : List (Nat × Nat)),
            a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; rcases List.mem_cons.mp hr with rfl | h1
          · exact ha (0x1000, 0x1900) List.mem_cons_self
          · simp at h1; subst h1; have := ha (sp.toNat - 48, sp.toNat) (by simp); omega
        have ha3 : ∀ r ∈ [(sp.toNat - 48, sp.toNat)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; exact ha (sp.toNat - 48, sp.toNat) (by simp)
        rw [htmem a ha1, hmemL a ha2, hmemPro a ha3])
  unfold kgBuildLeaf
  refine hAll.conseq kg_leaf_step_le ?_
  rintro t nd c ⟨u1, eps, c1, c2, ⟨cL, ⟨_, _, _, _, _, _, _, _, _, _, hblkL⟩, _, hc1eq⟩, _,
    ⟨hpcT, h14, h15, h16, hregsT, hmemT, hblk2⟩, _, hcEq⟩ _
  subst hc1eq hcEq
  refine ⟨hpcT, h14, h15, h16, hregsT, hmemT, ?_⟩
  simp only [ExecCost.add, hblkL, kgWotsChainBlocks_23, hblk2]


end ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf
