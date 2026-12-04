import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-!
# WCT5-H42 `build_tree` Shared Subroutine and Complete `keygen` Verification

Proves:
1. `buildTree_spec`: the shared `build_tree` RV64IM subroutine (identical in `keygenImage` at
   `KG_PC_build_tree = 0x10a4#64` and `signImage` at `SG_PC_build_tree = 0x1600#64`, modulo the
   3 PC-relative `jal ra, run_chain` calls) simulates `Scheme.treehashM` in exact `SimRun` lockstep
   for BOTH `targetLeaf = none` (`keygen`) and `targetLeaf = some tl` (`sign`, writing `L` chain
   nodes + `height` auth-path sibling nodes into signature memory via `write_sig_node`).
2. Complete `keygen` theorems required by `Certificate`:
   - `keygen_output`
   - `keygen_compressions`
   - `keygen_calls`
   - `keygen_termination`
-/

namespace ShrincsGolfCandidate.Wct5.Machine.BuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Security.FiniteTable (calls)

/-! ============================================================================
    SECTION 1: `BuildTreeLayout`, Bit/Wire Helpers, Frame Predicates, and Blocks
    ============================================================================ -/

/-! ### 1.1 Code Segments and `BuildTreeLayout` -/

def btSeg0 : List (BitVec 32) := (keygenCode.drop 31).take 82
def btSeg1 : List (BitVec 32) := (keygenCode.drop 114).take 12
def btSeg2 : List (BitVec 32) := (keygenCode.drop 127).take 4
def btSeg3 : List (BitVec 32) := (keygenCode.drop 132).take 115

set_option maxRecDepth 8000 in
private theorem btSeg0_len : btSeg0.length = 82 := rfl
set_option maxRecDepth 8000 in
private theorem btSeg1_len : btSeg1.length = 12 := rfl
set_option maxRecDepth 8000 in
private theorem btSeg2_len : btSeg2.length = 4 := rfl
set_option maxRecDepth 8000 in
private theorem btSeg3_len : btSeg3.length = 115 := rfl

/-- `L = 21` variant of the body (sign `build_tree21`): only the three HT immediates differ,
    body idx 13 `addi s10, zero, 21`, idx 70 `addi a3, zero, 55` (seg0) and idx 89 `addi t1, zero, 55`
    (seg1 idx 6). -/
def btSeg0_21 : List (BitVec 32) := (btSeg0.set 13 0x01500d13#32).set 70 0x03700693#32
def btSeg1_21 : List (BitVec 32) := btSeg1.set 6 0x03700313#32

def btSeg0v (v21 : Bool) : List (BitVec 32) := if v21 then btSeg0_21 else btSeg0
def btSeg1v (v21 : Bool) : List (BitVec 32) := if v21 then btSeg1_21 else btSeg1

set_option maxRecDepth 8000 in
private theorem btSeg0v_len (v21 : Bool) : (btSeg0v v21).length = 82 := by cases v21 <;> rfl
set_option maxRecDepth 8000 in
private theorem btSeg1v_len (v21 : Bool) : (btSeg1v v21).length = 12 := by cases v21 <;> rfl

/-- HT chain count of the tree variant: `21` for `build_tree21`, `20` for the shared tree. -/
def btHtL (v21 : Bool) : Nat := if v21 then 21 else 20
/-- HT max chain step of the tree variant: `55` for `build_tree21`, `71` for the shared tree. -/
def btHtMax (v21 : Bool) : Nat := if v21 then 55 else 71

/-- The variant/layer agreement: on HT trees the copy matches the layer's `htL`. -/
def VariantOk (v21 isWct : Bool) (layer : Nat) : Prop := isWct = false → (v21 = true ↔ layer < 2)

theorem leafL_variant {v21 isWct : Bool} {layer : Nat} (hv : VariantOk v21 isWct layer) :
    leafL isWct layer = if isWct then 4 else btHtL v21 := by
  cases isWct
  · have h := hv rfl
    unfold leafL htL btHtL
    cases v21 <;> by_cases hl : layer < 2 <;> simp_all
  · rfl

theorem leafMaxStep_variant {v21 isWct : Bool} {layer : Nat} (hv : VariantOk v21 isWct layer) :
    leafMaxStep isWct layer = if isWct then 42 else btHtMax v21 := by
  cases isWct
  · have h := hv rfl
    unfold leafMaxStep htW btHtMax
    cases v21 <;> by_cases hl : layer < 2 <;> simp_all
  · rfl

theorem leafL_le21 (isWct : Bool) (layer : Nat) : leafL isWct layer ≤ 21 := by
  unfold leafL htL WCT_LC
  cases isWct
  · simp; split_ifs <;> omega
  · simp

theorem leafL_pos (isWct : Bool) (layer : Nat) : 1 ≤ leafL isWct layer := by
  unfold leafL htL WCT_LC
  cases isWct
  · simp; split_ifs <;> omega
  · simp

theorem leafMaxStep_le71 (isWct : Bool) (layer : Nat) : leafMaxStep isWct layer ≤ 71 := by
  unfold leafMaxStep htW WCT_WC
  cases isWct
  · simp; split_ifs <;> omega
  · simp

theorem leafL_cases (isWct : Bool) (layer : Nat) :
    (leafL isWct layer = 4 ∧ leafMaxStep isWct layer = 42) ∨
    (leafL isWct layer = 20 ∧ leafMaxStep isWct layer = 71) ∨
    (leafL isWct layer = 21 ∧ leafMaxStep isWct layer = 55) := by
  unfold leafL leafMaxStep htL htW WCT_LC WCT_WC
  cases isWct
  · by_cases hl : layer < 2 <;> simp [hl]
  · simp

/-- The seven words before the shared tree entry belong to the preceding image-specific routine. -/
def btCodeHead (image : Image) (base : Word) : List (BitVec 32) :=
  (image.code.drop ((base.toNat-0x1000)/4)).take 7

/-- Relocatable shared tree body with separate call targets for each image. -/
structure BuildTreeLayout (image : Image) (base rcBase wsnBase : Word) (v21 : Bool) : Prop where
  hHeadLen : (btCodeHead image base).length = 7
  hSeg0 : CodeAt image base (btCodeHead image base ++ (btSeg0v v21).drop 7)
  hSeg1 : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) (btSeg1v v21)
  hSeg2 : CodeAt image (base + BitVec.ofNat 64 (4 * 96)) btSeg2
  hSeg3 : CodeAt image (base + BitVec.ofNat 64 (4 * 101)) btSeg3
  hRunChain : CodeAt image rcBase runChainCode
  hCallRC1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 82) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 83))).setPC rcBase)
  hCallRC2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 95) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 96))).setPC rcBase)
  hCallRC3 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 100) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 101))).setPC rcBase)
  hCallWSN1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 84) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 85))).setPC wsnBase)
  hCallWSN2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 158) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 159))).setPC wsnBase)

/-- Signature writes are reachable only when the caller requests a saved leaf or path. -/
def WriterFor {α : Type} (image : Image) (base : Word) (request : Option α) : Prop :=
  match request with
  | none => True
  | some _ => CodeAt image base writeSigNodeCode

private theorem BuildTreeLayout.seg0_subv {image : Image} {base rc ws : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rc ws v21) (i l : Nat) (hi : 7 ≤ i) (hl : i+l ≤ 82) :
    CodeAt image (base + BitVec.ofNat 64 (4*i)) (((btSeg0v v21).drop i).take l) := by
  have hv := CodeAt.sub lay.hSeg0 i l (by
    simp only [List.length_append, List.length_drop, lay.hHeadLen, btSeg0v_len]
    omega)
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [lay.hHeadLen]; exact hi), List.nil_append,
    lay.hHeadLen, List.drop_drop, show 7+(i-7) = i by omega] at hv
  exact hv

/-- Variant-independent slice of seg0 (every block except `LeafInit0` and `HdrF0`). -/
private theorem BuildTreeLayout.seg0_sub {image : Image} {base rc ws : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rc ws v21) (i l : Nat) (hi : 7 ≤ i) (hl : i+l ≤ btSeg0.length)
    (hsame : (btSeg0_21.drop i).take l = (btSeg0.drop i).take l := by rfl) :
    CodeAt image (base + BitVec.ofNat 64 (4*i)) ((btSeg0.drop i).take l) := by
  have hv := lay.seg0_subv i l hi (by rw [btSeg0_len] at hl; exact hl)
  cases v21
  · exact hv
  · rw [← hsame]; exact hv

private theorem BuildTreeLayout.seg1_subv {image : Image} {base rc ws : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rc ws v21) (i l : Nat) (hl : i+l ≤ 12) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (83 + i))) (((btSeg1v v21).drop i).take l) := by
  have hv := CodeAt.sub lay.hSeg1 i l (by rw [btSeg1v_len]; exact hl)
  have heq : (base + BitVec.ofNat 64 (4 * 83)) + BitVec.ofNat 64 (4 * i) =
      base + BitVec.ofNat 64 (4 * (83 + i)) := by
    rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
  rwa [heq] at hv

/-- Variant-independent slice of seg1 (every block except `SplitPost2a`). -/
private theorem BuildTreeLayout.seg1_sub {image : Image} {base rc ws : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rc ws v21) (i l : Nat) (hl : i+l ≤ 12)
    (hsame : (btSeg1_21.drop i).take l = (btSeg1.drop i).take l := by rfl) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (83 + i))) ((btSeg1.drop i).take l) := by
  have hv := lay.seg1_subv i l hl
  cases v21
  · exact hv
  · rw [← hsame]; exact hv

private theorem BuildTreeLayout.seg0_fetch {image : Image} {base rc ws : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rc ws v21) (i : Nat) (hi : 7 ≤ i) (w : BitVec 32)
    (hw : btSeg0[i]? = some w) (s : MachineState) (hp : s.pc = base + BitVec.ofNat 64 (4*i))
    (hsame : btSeg0_21[i]? = btSeg0[i]? := by rfl) :
    fetch image s = decodeInstruction w := by
  apply CodeAt.fetch_at lay.hSeg0 i w _ s hp
  rw [List.getElem?_append_right (by rw [lay.hHeadLen]; exact hi), lay.hHeadLen, List.getElem?_drop]
  have hwv : (btSeg0v v21)[i]? = some w := by
    cases v21
    · exact hw
    · simpa [btSeg0v, hsame] using hw
  simpa only [show 7+(i-7) = i by omega] using hwv

private theorem BuildTreeLayout.seg1_fetch {image : Image} {base rc ws : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rc ws v21) (i : Nat) (w : BitVec 32)
    (hw : btSeg1[i]? = some w) (s : MachineState) (hp : s.pc = base + BitVec.ofNat 64 (4 * (83 + i)))
    (hsame : btSeg1_21[i]? = btSeg1[i]? := by rfl) :
    fetch image s = decodeInstruction w := by
  have hpc_off : s.pc = (base + BitVec.ofNat 64 (4 * 83)) + BitVec.ofNat 64 (4 * i) := by
    rw [hp, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
  have hwv : (btSeg1v v21)[i]? = some w := by
    cases v21
    · exact hw
    · simpa [btSeg1v, hsame] using hw
  exact CodeAt.fetch_at lay.hSeg1 i w hwv s hpc_off

theorem Steps.of_jal_ra_at {image : Image} {pc next target : Word} {w : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image pc [w])
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hnext : pc + 4#64 = next)
    (htgt : pc + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 1 1 ((s.setReg .x1 next).setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch hcode s hpc, hdec]
  have hst := Steps.of_jal_ra hf
  rwa [hpc, hnext, htgt] at hst

set_option maxRecDepth 8000 in
theorem buildTreeLayout_keygen :
    BuildTreeLayout keygenImage KG_PC_bt_vbase KG_PC_run_chain KG_PC_unused_write_target false where
  hHeadLen := by decide
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hRunChain := codeAt_runChain_keygen
  hCallRC1 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallRC2 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallRC3 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallWSN1 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallWSN2 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)

set_option maxRecDepth 8000 in
theorem buildTreeLayout_sign :
    BuildTreeLayout signImage SG_PC_bt_vbase SG_PC_run_chain SG_PC_write_sig_node false where
  hHeadLen := by decide
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hRunChain := codeAt_runChain_sign
  hCallRC1 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallRC2 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallRC3 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallWSN1 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallWSN2 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)

set_option maxRecDepth 16000 in
/-- The `L = 21` tree copy `build_tree21` (sign only), preceded by its own `write_sig_node21`. -/
theorem buildTreeLayout_sign21 :
    BuildTreeLayout signImage SG_PC_bt21_vbase SG_PC_run_chain SG_PC_write_sig_node21 true where
  hHeadLen := by decide
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hRunChain := codeAt_runChain_sign
  hCallRC1 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallRC2 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallRC3 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallWSN1 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)
  hCallWSN2 := Steps.of_jal_ra_at
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide)

/-- `write_sig_node21` is a verbatim copy of `write_sig_node` (used by `build_tree21`). -/
theorem codeAt_writeSigNode_sign21 : CodeAt signImage SG_PC_write_sig_node21 writeSigNodeCode :=
  codeAt_writeSigNode21_sign

/-! ### 1.2 Bit-Vector, Wire, and Relocation Helpers -/

theorem bv_and_not1_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have hw0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    rw [hw0]; simp
  · simp [hi0]

theorem base_add_4k_and_not1 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply bv_and_not1_of_even
  have hb := hcode.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hmod : (base.toNat + 4 * k) % 2 ^ 64 % 2 = (base.toNat + 4 * k) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  omega

private theorem CodeAt.sub_off {image : Image} {base : Word} {code : List (BitVec 32)}
    {off : Nat} (h : CodeAt image (base + BitVec.ofNat 64 (4 * off)) code)
    (idx len : Nat) (hlen : idx + len ≤ code.length) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (off + idx))) ((code.drop idx).take len) := by
  have hsub := CodeAt.sub h idx len hlen
  have heq : (base + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * idx) =
      base + BitVec.ofNat 64 (4 * (off + idx)) := by
    rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
  rwa [heq] at hsub

private theorem bv_reloc_idx (base : Word) (i k : Nat) :
    (0x1000#64 + BitVec.ofNat 64 (4 * k)) + ((base + BitVec.ofNat 64 (4 * i)) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i + k)) := by
  rw [bv_reloc_pc, bv_ofNat_add]; congr 2; omega

private theorem hiMaskOf_lt (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num)

private theorem hiMaskOf_append_singleton (xs : List Node) (x : Node) :
    hiMaskOf (xs ++ [x]) = hiMaskOf xs + nodeHiBit x * 2 ^ xs.length := by
  unfold hiMaskOf
  rw [List.zipIdx_append, List.foldl_append]
  simp

private theorem hiMaskOf_pair (l r : Node) :
    hiMaskOf [l, r] = nodeHiBit l + nodeHiBit r * 2 := by
  simp [hiMaskOf]

private theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by
  unfold nodeHiBit; split <;> decide

private theorem nodeHiBit_ansNode_and1 (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode a)) := by
  rw [nodeHiBit, nodeHi_ansNode]
  cases hb : a.getLsbD 128
  · have h0 : (a.extractLsb' 128 64 &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    rw [show (1 : Word) = 1#64 from rfl, h0]; rfl
  · have h1 : (a.extractLsb' 128 64 &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    rw [show (1 : Word) = 1#64 from rfl, h1]; rfl

private theorem nodeLo0_seedNode (lo : BitVec 128) :
    nodeLo0 (seedNode lo) = lo.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi, show i < 128 by omega]

private theorem nodeLo1_seedNode (lo : BitVec 128) :
    nodeLo1 (seedNode lo) = lo.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show 64 + i < 128 by omega]

private theorem nodeHiBit_seedNode (lo : BitVec 128) :
    nodeHiBit (seedNode lo) = 0 := by
  simp [nodeHiBit, seedNode, nodeHi_mkNode]

private theorem bv_xor_one_ofNat (n : Nat) :
    (BitVec.ofNat 64 n ^^^ 1#64) = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem nat_two_mul_xor_one (b : Nat) : (2 * b) ^^^ 1 = 2 * b + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i' =>
    have h10 : Nat.testBit 1 (i' + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ i' + 1); omega)]
      rfl
    rw [h10, Bool.xor_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (2 * b) / 2 = b by omega, show (2 * b + 1) / 2 = b by omega]

private theorem nat_xor1_eq_even (x b : Nat) : (x ^^^ 1 = 2 * b) ↔ x = 2 * b + 1 := by
  constructor
  · intro h
    have h1 : x = (x ^^^ 1) ^^^ 1 := by simp [Nat.xor_assoc]
    rw [h, nat_two_mul_xor_one] at h1
    exact h1
  · intro h; subst h
    rw [← nat_two_mul_xor_one]; simp [Nat.xor_assoc]

private theorem nat_xor1_eq_odd (x b : Nat) : (x ^^^ 1 = 2 * b + 1) ↔ x = 2 * b := by
  constructor
  · intro h
    have h1 : x = (x ^^^ 1) ^^^ 1 := by simp [Nat.xor_assoc]
    rw [h, ← nat_two_mul_xor_one] at h1
    simpa [Nat.xor_assoc] using h1
  · intro h; subst h; exact nat_two_mul_xor_one b

/-! ### 1.3 Header Word Packing Helpers for `build_tree` -/

private theorem packHdr0_prf_or (isWct : Bool) (layer leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 128) :
    ((((1#64 ||| (BitVec.ofNat 64 (if isWct then 1 else 0) <<< 8)) |||
      (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 pair <<< 28)) =
    packHdr0 TAG_PRF (if isWct then 1 else 0) layer leaf pair 0 0 := by
  set k := if isWct then 1 else 0
  have hk : k < 16 := by cases isWct <;> decide
  have h1 : (1#64 : Word) = BitVec.ofNat 64 1 := rfl
  rw [h1,
    bv_or_shift_eq_add (by decide : 1 < 2 ^ 8) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 1 + k * 2 ^ 8 < 2 ^ 12) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 1 + k * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 1 + k * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28) (by decide) (by omega)]
  unfold packHdr0 TAG_PRF
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hp]

private theorem packHdr0_F_base_or (isWct : Bool) (layer leaf ci : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hc : ci < 128) :
    ((((BitVec.ofNat 64 (if isWct then KIND_F_WCT else KIND_F_HT) <<< 8) |||
      (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 ci <<< 28)) =
    packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0 := by
  set k := if isWct then KIND_F_WCT else KIND_F_HT
  have hk : k < 16 := by cases isWct <;> decide
  rw [bv_ofNat_shl,
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 < 2 ^ 12) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28) (by decide) (by omega)]
  unfold packHdr0 TAG_CIRCUIT
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

private theorem packHdr0_leaf_or (isWct : Bool) (layer leaf hm : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hhm : hm < 2 ^ 22) :
    ((((BitVec.ofNat 64 (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) <<< 8) |||
      (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 hm <<< 42)) =
    packHdr0 TAG_CIRCUIT (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) layer leaf 0 0 hm := by
  set k := if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF
  have hk : k < 16 := by cases isWct <;> decide
  rw [bv_ofNat_shl,
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 < 2 ^ 12) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 42) (by decide) (by omega)]
  unfold packHdr0 TAG_CIRCUIT
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hhm]
  simp

private theorem packHdr0_H_or (isWct : Bool) (layer nodeIdx lvl : Nat) (left right : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hlvl : lvl < 128) :
    ((((((BitVec.ofNat 64 (if isWct then KIND_H_WCT else KIND_H_HT) <<< 8) |||
      (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 nodeIdx <<< 16)) |||
      (BitVec.ofNat 64 lvl <<< 28)) |||
      (BitVec.ofNat 64 (nodeHiBit left) <<< 42)) |||
      (BitVec.ofNat 64 (nodeHiBit right) <<< 43)) =
    packHdr0 TAG_CIRCUIT (if isWct then KIND_H_WCT else KIND_H_HT) layer nodeIdx lvl 0 (hiMaskOf [left, right]) := by
  set k := if isWct then KIND_H_WCT else KIND_H_HT
  have hk : k < 16 := by cases isWct <;> decide
  have hhl := nodeHiBit_lt2 left
  have hhr := nodeHiBit_lt2 right
  rw [bv_ofNat_shl,
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 < 2 ^ 12) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16 < 2 ^ 28) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16 + lvl * 2 ^ 28 < 2 ^ 42)
      (by decide) (by omega),
    bv_or_shift_eq_add (by omega : k * 2 ^ 8 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16 + lvl * 2 ^ 28 + nodeHiBit left * 2 ^ 42 < 2 ^ 43)
      (by decide) (by omega)]
  unfold packHdr0 TAG_CIRCUIT
  rw [hiMaskOf_pair, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hni,
    Nat.mod_eq_of_lt hlvl, Nat.mod_eq_of_lt (by omega : nodeHiBit left + nodeHiBit right * 2 < 2 ^ 22)]
  congr 1; ring

/-! ### 1.4 Frame Predicates (`btScratchMem`, `btInnerMem`, `SigRegionPreserved`, `SigHiZero`) -/

/-- Scratch memory ranges touched by `build_tree` (excluding stack and signature). -/
def btScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1800, 0x1C10)]

/-- Scratch memory ranges touched inside a height-`h` subtree (`TSTACK[lvl]` for `lvl ≥ h` untouched!). -/
def btInnerMem (h : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1800, 0x1800 + 32 * h), (0x1A00, 0x1C10)]

/-- Registers clobbered by `build_tree` (`ra`, `sp`, `s0..s11` are ALL preserved). -/
def buildTreeClob : List Reg := runChainClob ++ [.x22, .x23, .x24, .x25, .x26, .x27]

/-- Byte- and bit-level preservation of low memory (`< 0x1000`) outside signature node indices `[lo, hi)`. -/
def SigRegionPreserved (lo hi : Nat) (s t : MachineState) : Prop :=
  (∀ a : Word, a.toNat < 0x1000 →
    (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * lo ∨ LAYOUT_SIG + OFF_NODES + 16 * hi ≤ a.toNat) →
    (a.toNat < LAYOUT_SIG + OFF_HI ∨ LAYOUT_SIG + OFF_HI + HI_BYTES ≤ a.toNat) →
    t.getByte a = s.getByte a) ∧
  (∀ b < HI_BYTES, ∀ k < 8, (8 * b + k < lo ∨ hi ≤ 8 * b + k) →
    (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b))).getLsbD k =
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b))).getLsbD k)

/-- All signature high-bits for node indices in `[lo, hi)` are zero. -/
def SigHiZero (s : MachineState) (lo hi : Nat) : Prop :=
  ∀ idx, lo ≤ idx → idx < hi →
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) = false

theorem SigRegionPreserved.refl (lo hi : Nat) (s : MachineState) :
    SigRegionPreserved lo hi s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem SigRegionPreserved.trans {lo hi : Nat} {s t u : MachineState}
    (h₁ : SigRegionPreserved lo hi s t) (h₂ : SigRegionPreserved lo hi t u) :
    SigRegionPreserved lo hi s u :=
  ⟨fun a ha h1 h2 => (h₂.1 a ha h1 h2).trans (h₁.1 a ha h1 h2),
   fun b hb k hk hbk => (h₂.2 b hb k hk hbk).trans (h₁.2 b hb k hk hbk)⟩

theorem SigRegionPreserved.mono {lo₁ hi₁ lo₂ hi₂ : Nat} {s t : MachineState}
    (h : SigRegionPreserved lo₁ hi₁ s t)
    (hsub : ∀ x, lo₁ ≤ x → x < hi₁ → lo₂ ≤ x ∧ x < hi₂) :
    SigRegionPreserved lo₂ hi₂ s t := by
  refine ⟨fun a ha h1 h2 => h.1 a ha ?_ h2, fun b hb k hk hbk => h.2 b hb k hk ?_⟩
  · by_cases hlt : lo₁ < hi₁
    · have hlo := (hsub lo₁ le_rfl hlt).1
      have hhi := (hsub (hi₁ - 1) (by omega) (by omega)).2
      omega
    · omega
  · by_contra hnot
    have ⟨hlo, hhi⟩ := hsub (8 * b + k) (by omega) (by omega)
    omega

theorem SigRegionPreserved.of_memEqOutside {ranges : List (Nat × Nat)} {lo hi : Nat}
    {s t : MachineState} (hm : MemEqOutside ranges s t)
    (hge : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) :
    SigRegionPreserved lo hi s t := by
  have hbyte : ∀ a : Word, a.toNat < 0x1000 → t.getByte a = s.getByte a := by
    intro a ha
    unfold MachineState.getByte
    rw [hm (alignToDword a)]
    intro rng hrng
    left
    have := hge rng hrng
    rw [alignToDword_toNat]
    omega
  refine ⟨fun a ha _ _ => hbyte a ha, fun b hb k _ _ => ?_⟩
  rw [hbyte _ (by
    rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BYTES] at *; omega)]
    simp [LAYOUT_SIG, OFF_HI, HI_BYTES] at *; omega)]

theorem SigRegionPreserved.of_writeSigNode {lo hi idx : Nat} (hlo : lo ≤ idx) (hhi : idx < hi)
    (hidx : idx < TOTAL_NODES) {s t : MachineState} {nd : Node}
    (hbit : ∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD k =
      if k = idx % 8 then (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD k || nodeHi nd
      else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD k)
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) →
      t.getByte a = s.getByte a) :
    SigRegionPreserved lo hi s t := by
  refine ⟨fun a ha h1 h2 => hout a (by omega) (by
    intro heq; rw [heq, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)] at h2
    simp [LAYOUT_SIG, OFF_HI, HI_BYTES, TOTAL_NODES] at h2 hidx; omega), ?_⟩
  intro b hb k hk hbk
  by_cases hbeq : b = idx / 8
  · subst hbeq
    rw [hbit k hk, if_neg (by omega)]
  · have hne : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b) ≠
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) := by
      intro heq; have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BYTES] at *; omega),
          bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)] at this
      omega
    have hlo_out : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b)).toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨
        LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b)).toNat := by
      right
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BYTES] at *; omega)]
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
    rw [hout _ hlo_out hne]

theorem getMem_eq_of_getByte_8 {s t : MachineState} (a : Word)
    (hal : a.toNat % 8 = 0)
    (hb : ∀ j < 8, t.getByte (a + BitVec.ofNat 64 j) = s.getByte (a + BitVec.ofNat 64 j)) :
    t.getMem a = s.getMem a := by
  have ha_lt : a.toNat < 2 ^ 64 := a.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t a hal 0 (i / 8) hj (by omega)
  have h2 := getByte_aligned_eq s a hal 0 (i / 8) hj (by omega)
  have haddr : BitVec.ofNat 64 (a.toNat + (8 * 0 + i / 8)) = a + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have h0 : a + BitVec.ofNat 64 (8 * 0) = a := by simp
  rw [haddr, h0] at h1 h2
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h1.symm.trans ((hb (i / 8) hj).trans h2))
  simp only [extractByte_getLsbD, hr, decide_true, Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at hbit
  exact hbit

/-- All 8-byte aligned 64-bit memory words outside `ranges` are unchanged. -/
def MemAlignedEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat % 8 = 0 →
    (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

theorem MemAlignedEqOutside.refl (ranges : List (Nat × Nat)) (s : MachineState) :
    MemAlignedEqOutside ranges s s := fun _ _ _ => rfl

theorem MemAlignedEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h₁ : MemAlignedEqOutside ranges s t) (h₂ : MemAlignedEqOutside ranges t u) :
    MemAlignedEqOutside ranges s u := fun a hal ha => (h₂ a hal ha).trans (h₁ a hal ha)

theorem MemAlignedEqOutside.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) : MemAlignedEqOutside ranges s t := fun a _ ha => h a ha

theorem MemAlignedEqOutside.of_all {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : MemAlignedEqOutside ranges s t := fun a _ _ => h a

theorem MemAlignedEqOutside.mono_ranges {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemAlignedEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∀ a : Word, (∀ rng₂ ∈ r₂, a.toNat < rng₂.1 ∨ rng₂.2 ≤ a.toNat) →
      a.toNat < rng₁.1 ∨ rng₁.2 ≤ a.toNat) :
    MemAlignedEqOutside r₂ s t := fun a hal ha => h a hal (fun rng₁ hr₁ => hsub rng₁ hr₁ a ha)

theorem MemAlignedEqOutside.getByte {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemAlignedEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem MemAlignedEqOutside.getHalfword {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemAlignedEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem MemAlignedEqOutside.of_writeSigNode {idx : Nat} (hidx : idx < TOTAL_NODES)
    {s t : MachineState}
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) →
      t.getByte a = s.getByte a) :
    MemAlignedEqOutside [(0x0060, 0x0E50)] s t := by
  intro a hal ha
  have h1 := ha (0x0060, 0x0E50) (by simp)
  have ha_lt := a.isLt
  apply getMem_eq_of_getByte_8 a hal
  intro j hj
  have htoNat : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  apply hout
  · rw [htoNat]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at h1 hidx ⊢; omega
  · intro heq; have := congrArg BitVec.toNat heq
    rw [htoNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)] at this
    simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at h1 hidx this; omega

theorem SigRegionPreserved.preserves_sigNodeAt {lo hi idx : Nat} {s t : MachineState} {nd : Node}
    (hp : SigRegionPreserved lo hi s t) (hidx : idx < TOTAL_NODES)
    (hout : idx < lo ∨ hi ≤ idx) (hnd : SigNodeAt s idx nd) :
    SigNodeAt t idx nd := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hnd.1]
    apply getMem_eq_of_getByte_8 _
      (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          simp [LAYOUT_SIG, OFF_NODES]; omega)
    intro j hj
    rw [bv_ofNat_add]
    exact hp.1 _
      (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)
      (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          omega)
      (by left; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega)
  · rw [← hnd.2.1]
    apply getMem_eq_of_getByte_8 _
      (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          simp [LAYOUT_SIG, OFF_NODES]; omega)
    intro j hj
    rw [bv_ofNat_add]
    exact hp.1 _
      (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)
      (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          omega)
      (by left; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
          simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega)
  · rw [← hnd.2.2]
    exact hp.2 (idx / 8) (by simp [HI_BYTES, TOTAL_NODES] at *; omega) (idx % 8) (Nat.mod_lt _ (by decide))
      (by omega)

theorem SigRegionPreserved.preserves_sigHiZero {lo hi a b : Nat} {s t : MachineState}
    (hp : SigRegionPreserved lo hi s t) (hb : b ≤ TOTAL_NODES)
    (hdisj : ∀ idx, a ≤ idx → idx < b → idx < lo ∨ hi ≤ idx)
    (hz : SigHiZero s a b) : SigHiZero t a b := by
  intro idx ha hlt
  rw [hp.2 (idx / 8) (by simp [HI_BYTES, TOTAL_NODES] at *; omega) (idx % 8) (Nat.mod_lt _ (by decide))
    (by have := hdisj idx ha hlt; omega)]
  exact hz idx ha hlt

theorem SigRegionPreserved.preserves_getByte_all {lo : Nat} {s t : MachineState}
    (hp : SigRegionPreserved lo lo s t) (a : Word) (ha : a.toNat < 0x1000) :
    t.getByte a = s.getByte a := by
  by_cases hhi : LAYOUT_SIG + OFF_HI ≤ a.toNat ∧ a.toNat < LAYOUT_SIG + OFF_HI + HI_BYTES
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have ha_eq : a = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (a.toNat - (LAYOUT_SIG + OFF_HI))) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [ha_eq]
    exact hp.2 (a.toNat - (LAYOUT_SIG + OFF_HI)) (by omega) k hk (by omega)
  · exact hp.1 a ha (by omega) (by omega)

theorem SigRegionPreserved.preserves_getMem_below60 {lo hi : Nat} {s t : MachineState}
    (hp : SigRegionPreserved lo hi s t) (a : Word) (hal : a.toNat % 8 = 0) (ha : a.toNat + 8 ≤ 0x60) :
    t.getMem a = s.getMem a := by
  apply getMem_eq_of_getByte_8 a hal
  intro j hj
  have hlt : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  exact hp.1 _ (by omega) (by left; simp [LAYOUT_SIG, OFF_NODES]; omega)
    (by left; simp [LAYOUT_SIG, OFF_HI]; omega)

theorem SigRegionPreserved.preserves_ctrFts {lo hi : Nat} {s t : MachineState}
    (hp : SigRegionPreserved lo hi s t) (hhi : hi ≤ TOTAL_NODES) :
    (∀ k < 5, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26))).getLsbD (3 + k) =
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26))).getLsbD (3 + k)) ∧
    (∀ b < 3, t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b)) =
      s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b))) := by
  refine ⟨fun k hk => hp.2 26 (by decide) (3 + k) (by omega) (by right; simp [TOTAL_NODES] at hhi; omega), ?_⟩
  intro b hb
  exact hp.1 _
    (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI]; omega)]; simp [LAYOUT_SIG, OFF_HI]; omega)
    (by right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI]; omega)]
        simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at hhi ⊢; omega)
    (by right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI]; omega)]
        simp [LAYOUT_SIG, OFF_HI, HI_BYTES])

theorem MemEqOutside.mono_ranges {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∀ a : Word, (∀ rng₂ ∈ r₂, a.toNat < rng₂.1 ∨ rng₂.2 ≤ a.toNat) →
      a.toNat < rng₁.1 ∨ rng₁.2 ≤ a.toNat) :
    MemEqOutside r₂ s t := fun a ha => h a (fun rng₁ hr₁ => hsub rng₁ hr₁ a ha)

/-! ### 1.5 Symbolic Basic Blocks of `build_tree` -/

private def btBlkPrologue      : List (BitVec 32) := (btSeg0.drop 7).take 4
private def btBlkLeafInit0     : List (BitVec 32) := (btSeg0.drop 11).take 4
private def btBlkLeafInit0_21  : List (BitVec 32) := (btSeg0_21.drop 11).take 4
private def btBlkLeafInit1     : List (BitVec 32) := (btSeg0.drop 15).take 1
private def btBlkParity        : List (BitVec 32) := (btSeg0.drop 16).take 2
private def btBlkPrfPre        : List (BitVec 32) := (btSeg0.drop 18).take 25
private def btBlkPrfPost       : List (BitVec 32) := (btSeg0.drop 44).take 11
private def btBlkSeedOdd       : List (BitVec 32) := (btSeg0.drop 55).take 4
private def btBlkSeedReady0    : List (BitVec 32) := (btSeg0.drop 59).take 3
private def btBlkSeedReady1    : List (BitVec 32) := (btSeg0.drop 62).take 1
private def btBlkHdrF0         : List (BitVec 32) := (btSeg0.drop 63).take 9
private def btBlkHdrF0_21      : List (BitVec 32) := (btSeg0_21.drop 63).take 9
private def btBlkHdrF1         : List (BitVec 32) := (btSeg0.drop 72).take 1
private def btBlkTgtBranch     : List (BitVec 32) := (btSeg0.drop 73).take 1
private def btBlkSplitPre1     : List (BitVec 32) := (btSeg0.drop 74).take 3
private def btBlkSplitPre2     : List (BitVec 32) := (btSeg0.drop 78).take 4
private def btBlkSplitMid      : List (BitVec 32) := (btSeg1.drop 0).take 1
private def btBlkSplitPost1    : List (BitVec 32) := (btSeg1.drop 2).take 3
private def btBlkSplitPost2a   : List (BitVec 32) := (btSeg1.drop 6).take 2
private def btBlkSplitPost2a_21 : List (BitVec 32) := (btSeg1_21.drop 6).take 2
private def btBlkSplitPost2b   : List (BitVec 32) := (btSeg1.drop 8).take 1
private def btBlkSplitPost3    : List (BitVec 32) := (btSeg1.drop 9).take 3
private def btBlkSplitDone     : List (BitVec 32) := (btSeg2.drop 0).take 1
private def btBlkFullPre       : List (BitVec 32) := (btSeg2.drop 1).take 3
private def btBlkChainDone     : List (BitVec 32) := (btSeg3.drop 0).take 10
private def btBlkLeafHdr0      : List (BitVec 32) := (btSeg3.drop 10).take 3
private def btBlkLeafHdr1      : List (BitVec 32) := (btSeg3.drop 13).take 1
private def btBlkLeafHdr2      : List (BitVec 32) := (btSeg3.drop 14).take 13
private def btBlkCopy          : List (BitVec 32) := (btSeg3.drop 27).take 6
private def btBlkLen0          : List (BitVec 32) := (btSeg3.drop 33).take 2
private def btBlkLen1          : List (BitVec 32) := (btSeg3.drop 35).take 1
private def btBlkLen2          : List (BitVec 32) := (btSeg3.drop 36).take 1
private def btBlkZeroPad       : List (BitVec 32) := (btSeg3.drop 37).take 3
private def btBlkLeafCallPre   : List (BitVec 32) := (btSeg3.drop 40).take 3
private def btBlkLeafPost      : List (BitVec 32) := (btSeg3.drop 44).take 6
private def btBlkClimbAuth0    : List (BitVec 32) := (btSeg3.drop 50).take 1
private def btBlkClimbAuth1    : List (BitVec 32) := (btSeg3.drop 51).take 1
private def btBlkClimbAuth2    : List (BitVec 32) := (btSeg3.drop 52).take 3
private def btBlkClimbAuthSave : List (BitVec 32) := (btSeg3.drop 55).take 2
private def btBlkNoAuth0       : List (BitVec 32) := (btSeg3.drop 58).take 1
private def btBlkNoAuth1       : List (BitVec 32) := (btSeg3.drop 59).take 2
private def btBlkPush          : List (BitVec 32) := (btSeg3.drop 61).take 8
private def btBlkMergePre0     : List (BitVec 32) := (btSeg3.drop 69).take 11
private def btBlkMergePre1     : List (BitVec 32) := (btSeg3.drop 80).take 1
private def btBlkMergePre2     : List (BitVec 32) := (btSeg3.drop 81).take 24
private def btBlkMergePost     : List (BitVec 32) := (btSeg3.drop 106).take 5
private def btBlkNextLeaf      : List (BitVec 32) := (btSeg3.drop 111).take 2
private def btBlkEpilogue      : List (BitVec 32) := (btSeg3.drop 113).take 1

shrincs_block btSymPrologue      := symRun {} btBlkPrologue 0x1000#64 16
shrincs_block btSymLeafInit0     := symRun {} btBlkLeafInit0 0x1000#64 8
shrincs_block btSymLeafInit0_21  := symRun {} btBlkLeafInit0_21 0x1000#64 8
shrincs_block btSymLeafInit1     := symRun {} btBlkLeafInit1 0x1000#64 8
shrincs_block btSymParity        := symRun {} btBlkParity 0x1000#64 8
shrincs_block btSymPrfPre        := symRun {} btBlkPrfPre 0x1000#64 32
shrincs_block btSymPrfPost       := symRun {} btBlkPrfPost 0x1000#64 16
shrincs_block btSymSeedOdd       := symRun {} btBlkSeedOdd 0x1000#64 8
shrincs_block btSymSeedReady0    := symRun {} btBlkSeedReady0 0x1000#64 8
shrincs_block btSymSeedReady1    := symRun {} btBlkSeedReady1 0x1000#64 8
shrincs_block btSymHdrF0         := symRun {} btBlkHdrF0 0x1000#64 16
shrincs_block btSymHdrF0_21      := symRun {} btBlkHdrF0_21 0x1000#64 16
shrincs_block btSymHdrF1         := symRun {} btBlkHdrF1 0x1000#64 8
shrincs_block btSymTgtBranch     := symRun {} btBlkTgtBranch 0x1000#64 8
shrincs_block btSymSplitPre1     := symRun {} btBlkSplitPre1 0x1000#64 8
shrincs_block btSymSplitPre2     := symRun {} btBlkSplitPre2 0x1000#64 8
shrincs_block btSymSplitMid      := symRun {} btBlkSplitMid 0x1000#64 8
shrincs_block btSymSplitPost1    := symRun {} btBlkSplitPost1 0x1000#64 8
shrincs_block btSymSplitPost2a   := symRun {} btBlkSplitPost2a 0x1000#64 8
shrincs_block btSymSplitPost2a_21 := symRun {} btBlkSplitPost2a_21 0x1000#64 8
shrincs_block btSymSplitPost2b   := symRun {} btBlkSplitPost2b 0x1000#64 8
shrincs_block btSymSplitPost3    := symRun {} btBlkSplitPost3 0x1000#64 8
shrincs_block btSymSplitDone     := symRun {} btBlkSplitDone 0x1000#64 8
shrincs_block btSymFullPre       := symRun {} btBlkFullPre 0x1000#64 8
shrincs_block btSymChainDone     := symRun {} btBlkChainDone 0x1000#64 16
shrincs_block btSymLeafHdr0      := symRun {} btBlkLeafHdr0 0x1000#64 8
shrincs_block btSymLeafHdr1      := symRun {} btBlkLeafHdr1 0x1000#64 8
shrincs_block btSymLeafHdr2      := symRun {} btBlkLeafHdr2 0x1000#64 16
shrincs_block btSymCopy          := symRun {} btBlkCopy 0x1000#64 8
shrincs_block btSymLen0          := symRun {} btBlkLen0 0x1000#64 8
shrincs_block btSymLen1          := symRun {} btBlkLen1 0x1000#64 8
shrincs_block btSymLen2          := symRun {} btBlkLen2 0x1000#64 8
shrincs_block btSymZeroPad       := symRun {} btBlkZeroPad 0x1000#64 8
shrincs_block btSymLeafCallPre   := symRun {} btBlkLeafCallPre 0x1000#64 8
shrincs_block btSymLeafPost      := symRun {} btBlkLeafPost 0x1000#64 16
shrincs_block btSymClimbAuth0    := symRun {} btBlkClimbAuth0 0x1000#64 8
shrincs_block btSymClimbAuth1    := symRun {} btBlkClimbAuth1 0x1000#64 8
shrincs_block btSymClimbAuth2    := symRun {} btBlkClimbAuth2 0x1000#64 8
shrincs_block btSymClimbAuthSave := symRun {} btBlkClimbAuthSave 0x1000#64 8
shrincs_block btSymNoAuth0       := symRun {} btBlkNoAuth0 0x1000#64 8
shrincs_block btSymNoAuth1       := symRun {} btBlkNoAuth1 0x1000#64 8
shrincs_block btSymPush          := symRun {} btBlkPush 0x1000#64 16
shrincs_block btSymMergePre0     := symRun {} btBlkMergePre0 0x1000#64 16
shrincs_block btSymMergePre1     := symRun {} btBlkMergePre1 0x1000#64 8
shrincs_block btSymMergePre2     := symRun {} btBlkMergePre2 0x1000#64 32
shrincs_block btSymMergePost     := symRun {} btBlkMergePost 0x1000#64 16
shrincs_block btSymNextLeaf      := symRun {} btBlkNextLeaf 0x1000#64 8
shrincs_block btSymEpilogue      := symRun {} btBlkEpilogue 0x1000#64 16

private theorem btIndepPrologue      : allPcIndep btBlkPrologue = true := rfl
private theorem btIndepLeafInit0     : allPcIndep btBlkLeafInit0 = true := rfl
private theorem btIndepLeafInit0_21  : allPcIndep btBlkLeafInit0_21 = true := rfl
private theorem btIndepLeafInit1     : allPcIndep btBlkLeafInit1 = true := rfl
private theorem btIndepParity        : allPcIndep btBlkParity = true := rfl
private theorem btIndepPrfPre        : allPcIndep btBlkPrfPre = true := rfl
private theorem btIndepPrfPost       : allPcIndep btBlkPrfPost = true := rfl
private theorem btIndepSeedOdd       : allPcIndep btBlkSeedOdd = true := rfl
private theorem btIndepSeedReady0    : allPcIndep btBlkSeedReady0 = true := rfl
private theorem btIndepSeedReady1    : allPcIndep btBlkSeedReady1 = true := rfl
private theorem btIndepHdrF0         : allPcIndep btBlkHdrF0 = true := rfl
private theorem btIndepHdrF0_21      : allPcIndep btBlkHdrF0_21 = true := rfl
private theorem btIndepHdrF1         : allPcIndep btBlkHdrF1 = true := rfl
private theorem btIndepTgtBranch     : allPcIndep btBlkTgtBranch = true := rfl
private theorem btIndepSplitPre1     : allPcIndep btBlkSplitPre1 = true := rfl
private theorem btIndepSplitPre2     : allPcIndep btBlkSplitPre2 = true := rfl
private theorem btIndepSplitMid      : allPcIndep btBlkSplitMid = true := rfl
private theorem btIndepSplitPost1    : allPcIndep btBlkSplitPost1 = true := rfl
private theorem btIndepSplitPost2a   : allPcIndep btBlkSplitPost2a = true := rfl
private theorem btIndepSplitPost2a_21 : allPcIndep btBlkSplitPost2a_21 = true := rfl
private theorem btIndepSplitPost2b   : allPcIndep btBlkSplitPost2b = true := rfl
private theorem btIndepSplitPost3    : allPcIndep btBlkSplitPost3 = true := rfl
private theorem btIndepSplitDone     : allPcIndep btBlkSplitDone = true := rfl
private theorem btIndepFullPre       : allPcIndep btBlkFullPre = true := rfl
private theorem btIndepChainDone     : allPcIndep btBlkChainDone = true := rfl
private theorem btIndepLeafHdr0      : allPcIndep btBlkLeafHdr0 = true := rfl
private theorem btIndepLeafHdr1      : allPcIndep btBlkLeafHdr1 = true := rfl
private theorem btIndepLeafHdr2      : allPcIndep btBlkLeafHdr2 = true := rfl
private theorem btIndepCopy          : allPcIndep btBlkCopy = true := rfl
private theorem btIndepLen0          : allPcIndep btBlkLen0 = true := rfl
private theorem btIndepLen1          : allPcIndep btBlkLen1 = true := rfl
private theorem btIndepLen2          : allPcIndep btBlkLen2 = true := rfl
private theorem btIndepZeroPad       : allPcIndep btBlkZeroPad = true := rfl
private theorem btIndepLeafCallPre   : allPcIndep btBlkLeafCallPre = true := rfl
private theorem btIndepLeafPost      : allPcIndep btBlkLeafPost = true := rfl
private theorem btIndepClimbAuth0    : allPcIndep btBlkClimbAuth0 = true := rfl
private theorem btIndepClimbAuth1    : allPcIndep btBlkClimbAuth1 = true := rfl
private theorem btIndepClimbAuth2    : allPcIndep btBlkClimbAuth2 = true := rfl
private theorem btIndepClimbAuthSave : allPcIndep btBlkClimbAuthSave = true := rfl
private theorem btIndepNoAuth0       : allPcIndep btBlkNoAuth0 = true := rfl
private theorem btIndepNoAuth1       : allPcIndep btBlkNoAuth1 = true := rfl
private theorem btIndepPush          : allPcIndep btBlkPush = true := rfl
private theorem btIndepMergePre0     : allPcIndep btBlkMergePre0 = true := rfl
private theorem btIndepMergePre1     : allPcIndep btBlkMergePre1 = true := rfl
private theorem btIndepMergePre2     : allPcIndep btBlkMergePre2 = true := rfl
private theorem btIndepMergePost     : allPcIndep btBlkMergePost = true := rfl
private theorem btIndepNextLeaf      : allPcIndep btBlkNextLeaf = true := rfl
private theorem btIndepEpilogue      : allPcIndep btBlkEpilogue = true := rfl

private theorem decode_lbu_x6_x5_0 :
    decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl

private theorem decode_lbu_x13_x5_0 :
    decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl

/-! ### 1.6 Register-Preservation and Pure-Block (`mem = []`) Witnesses -/

private theorem btPresPrologue      : regFilePreserved [.x22, .x23] btSymPrologue.res.st.regs = true := rfl
private theorem btPresLeafInit0     : regFilePreserved [.x24, .x25, .x26] btSymLeafInit0.res.st.regs = true := rfl
private theorem btPresLeafInit0_21  : regFilePreserved [.x24, .x25, .x26] btSymLeafInit0_21.res.st.regs = true := rfl
private theorem btPresLeafInit1     : regFilePreserved [.x26] btSymLeafInit1.res.st.regs = true := rfl
private theorem btPresParity        : regFilePreserved [.x5] btSymParity.res.st.regs = true := rfl
private theorem btPresPrfPre        : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] btSymPrfPre.res.st.regs = true := rfl
private theorem btPresPrfPost       : regFilePreserved [.x6, .x7, .x14, .x15, .x28, .x29] btSymPrfPost.res.st.regs = true := rfl
private theorem btPresSeedOdd       : regFilePreserved [.x7, .x14, .x15] btSymSeedOdd.res.st.regs = true := rfl
private theorem btPresSeedReady0    : regFilePreserved [.x16, .x27] btSymSeedReady0.res.st.regs = true := rfl
private theorem btPresSeedReady1    : regFilePreserved [.x27] btSymSeedReady1.res.st.regs = true := rfl
private theorem btPresHdrF0         : regFilePreserved [.x5, .x13, .x27] btSymHdrF0.res.st.regs = true := rfl
private theorem btPresHdrF0_21      : regFilePreserved [.x5, .x13, .x27] btSymHdrF0_21.res.st.regs = true := rfl
private theorem btPresHdrF1         : regFilePreserved [.x13] btSymHdrF1.res.st.regs = true := rfl
private theorem btPresTgtBranch     : regFilePreserved [] btSymTgtBranch.res.st.regs = true := rfl
private theorem btPresSplitPre1     : regFilePreserved [.x5] btSymSplitPre1.res.st.regs = true := rfl
private theorem btPresSplitPre2     : regFilePreserved [.x10, .x11, .x12, .x13] btSymSplitPre2.res.st.regs = true := rfl
private theorem btPresSplitMid      : regFilePreserved [.x10] btSymSplitMid.res.st.regs = true := rfl
private theorem btPresSplitPost1    : regFilePreserved [.x5] btSymSplitPost1.res.st.regs = true := rfl
private theorem btPresSplitPost2a   : regFilePreserved [.x6] btSymSplitPost2a.res.st.regs = true := rfl
private theorem btPresSplitPost2a_21 : regFilePreserved [.x6] btSymSplitPost2a_21.res.st.regs = true := rfl
private theorem btPresSplitPost2b   : regFilePreserved [.x6] btSymSplitPost2b.res.st.regs = true := rfl
private theorem btPresSplitPost3    : regFilePreserved [.x10, .x11, .x12] btSymSplitPost3.res.st.regs = true := rfl
private theorem btPresSplitDone     : regFilePreserved [] btSymSplitDone.res.st.regs = true := rfl
private theorem btPresFullPre       : regFilePreserved [.x10, .x11, .x12] btSymFullPre.res.st.regs = true := rfl
private theorem btPresChainDone     : regFilePreserved [.x5, .x6, .x24, .x25] btSymChainDone.res.st.regs = true := rfl
private theorem btPresLeafHdr0      : regFilePreserved [.x5, .x10] btSymLeafHdr0.res.st.regs = true := rfl
private theorem btPresLeafHdr1      : regFilePreserved [.x5] btSymLeafHdr1.res.st.regs = true := rfl
private theorem btPresLeafHdr2      : regFilePreserved [.x5, .x7, .x28, .x29] btSymLeafHdr2.res.st.regs = true := rfl
private theorem btPresCopy          : regFilePreserved [.x7, .x28, .x29, .x30] btSymCopy.res.st.regs = true := rfl
private theorem btPresLen0          : regFilePreserved [.x11] btSymLen0.res.st.regs = true := rfl
private theorem btPresLen1          : regFilePreserved [.x11] btSymLen1.res.st.regs = true := rfl
private theorem btPresLen2          : regFilePreserved [.x29] btSymLen2.res.st.regs = true := rfl
private theorem btPresZeroPad       : regFilePreserved [.x28] btSymZeroPad.res.st.regs = true := rfl
private theorem btPresLeafCallPre   : regFilePreserved [.x5, .x10, .x12] btSymLeafCallPre.res.st.regs = true := rfl
private theorem btPresLeafPost      : regFilePreserved [.x7, .x14, .x15, .x16, .x24, .x25] btSymLeafPost.res.st.regs = true := rfl
private theorem btPresClimbAuth0    : regFilePreserved [] btSymClimbAuth0.res.st.regs = true := rfl
private theorem btPresClimbAuth1    : regFilePreserved [] btSymClimbAuth1.res.st.regs = true := rfl
private theorem btPresClimbAuth2    : regFilePreserved [.x5] btSymClimbAuth2.res.st.regs = true := rfl
private theorem btPresClimbAuthSave : regFilePreserved [.x10] btSymClimbAuthSave.res.st.regs = true := rfl
private theorem btPresNoAuth0       : regFilePreserved [] btSymNoAuth0.res.st.regs = true := rfl
private theorem btPresNoAuth1       : regFilePreserved [.x5] btSymNoAuth1.res.st.regs = true := rfl
private theorem btPresPush          : regFilePreserved [.x6, .x7] btSymPush.res.st.regs = true := rfl
private theorem btPresMergePre0     : regFilePreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30] btSymMergePre0.res.st.regs = true := rfl
private theorem btPresMergePre1     : regFilePreserved [.x5] btSymMergePre1.res.st.regs = true := rfl
private theorem btPresMergePre2     : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] btSymMergePre2.res.st.regs = true := rfl
private theorem btPresMergePost     : regFilePreserved [.x7, .x14, .x15, .x16] btSymMergePost.res.st.regs = true := rfl
private theorem btPresNextLeaf      : regFilePreserved [.x22] btSymNextLeaf.res.st.regs = true := rfl
private theorem btPresEpilogue      : regFilePreserved [.x1] btSymEpilogue.res.st.regs = true := rfl

private theorem btMemNilLeafInit0     : btSymLeafInit0.res.st.mem = [] := rfl
private theorem btMemNilLeafInit0_21  : btSymLeafInit0_21.res.st.mem = [] := rfl
private theorem btMemNilLeafInit1     : btSymLeafInit1.res.st.mem = [] := rfl
private theorem btMemNilParity        : btSymParity.res.st.mem = [] := rfl
private theorem btMemNilSeedOdd       : btSymSeedOdd.res.st.mem = [] := rfl
private theorem btMemNilSeedReady0    : btSymSeedReady0.res.st.mem = [] := rfl
private theorem btMemNilSeedReady1    : btSymSeedReady1.res.st.mem = [] := rfl
private theorem btMemNilHdrF0         : btSymHdrF0.res.st.mem = [] := rfl
private theorem btMemNilHdrF0_21      : btSymHdrF0_21.res.st.mem = [] := rfl
private theorem btMemNilHdrF1         : btSymHdrF1.res.st.mem = [] := rfl
private theorem btMemNilTgtBranch     : btSymTgtBranch.res.st.mem = [] := rfl
private theorem btMemNilSplitPre1     : btSymSplitPre1.res.st.mem = [] := rfl
private theorem btMemNilSplitPre2     : btSymSplitPre2.res.st.mem = [] := rfl
private theorem btMemNilSplitMid      : btSymSplitMid.res.st.mem = [] := rfl
private theorem btMemNilSplitPost1    : btSymSplitPost1.res.st.mem = [] := rfl
private theorem btMemNilSplitPost2a   : btSymSplitPost2a.res.st.mem = [] := rfl
private theorem btMemNilSplitPost2a_21 : btSymSplitPost2a_21.res.st.mem = [] := rfl
private theorem btMemNilSplitPost2b   : btSymSplitPost2b.res.st.mem = [] := rfl
private theorem btMemNilSplitPost3    : btSymSplitPost3.res.st.mem = [] := rfl
private theorem btMemNilSplitDone     : btSymSplitDone.res.st.mem = [] := rfl
private theorem btMemNilFullPre       : btSymFullPre.res.st.mem = [] := rfl
private theorem btMemNilLeafHdr0      : btSymLeafHdr0.res.st.mem = [] := rfl
private theorem btMemNilLeafHdr1      : btSymLeafHdr1.res.st.mem = [] := rfl
private theorem btMemNilLen0          : btSymLen0.res.st.mem = [] := rfl
private theorem btMemNilLen1          : btSymLen1.res.st.mem = [] := rfl
private theorem btMemNilLen2          : btSymLen2.res.st.mem = [] := rfl
private theorem btMemNilLeafCallPre   : btSymLeafCallPre.res.st.mem = [] := rfl
private theorem btMemNilLeafPost      : btSymLeafPost.res.st.mem = [] := rfl
private theorem btMemNilClimbAuth0    : btSymClimbAuth0.res.st.mem = [] := rfl
private theorem btMemNilClimbAuth1    : btSymClimbAuth1.res.st.mem = [] := rfl
private theorem btMemNilClimbAuth2    : btSymClimbAuth2.res.st.mem = [] := rfl
private theorem btMemNilClimbAuthSave : btSymClimbAuthSave.res.st.mem = [] := rfl
private theorem btMemNilNoAuth0       : btSymNoAuth0.res.st.mem = [] := rfl
private theorem btMemNilNoAuth1       : btSymNoAuth1.res.st.mem = [] := rfl
private theorem btMemNilMergePre0     : btSymMergePre0.res.st.mem = [] := rfl
private theorem btMemNilMergePre1     : btSymMergePre1.res.st.mem = [] := rfl
private theorem btMemNilMergePost     : btSymMergePost.res.st.mem = [] := rfl
private theorem btMemNilNextLeaf      : btSymNextLeaf.res.st.mem = [] := rfl
private theorem btMemNilEpilogue      : btSymEpilogue.res.st.mem = [] := rfl

/-- Registers clobbered inside `bt_chain_loop` and leaf hash (`s0..s7, s10, sp` preserved). -/
private def btLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x27, .x28, .x29, .x30, .x31]

/-- Registers clobbered inside the body of `build_tree` during a single leaf (`s0..s7, sp` preserved). -/
private def btLeafClob : List Reg := .x26 :: btLoopClob

/-- Registers clobbered inside a subtree run (`s0..s5, s7, sp` preserved; `s6` updated to last leaf). -/
private def btSubtreeClob : List Reg := .x22 :: btLeafClob

/-! ============================================================================
    SECTION 2: Chain Loop (`bt_chain_loop` ↔ `leafM.goPairs`)
    ============================================================================ -/

/-! ### 2.1 Seed Generation (Even: PRF `ecall` + store `ODD_SEED`; Odd: load `ODD_SEED`) -/

private theorem btChainSeedEven_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 16))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun image s (hQuery (wirePrf isWct layer tree leaf pair skSeed)) 39
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 59) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x29] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1C00, 0x1C10)] s t ∧
        cost = ⟨39, 168, 1, 1⟩) := by
  have hsubPar : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) btBlkParity :=
    lay.seg0_sub 16 2 (by decide) (by decide)
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) btBlkPrfPre :=
    lay.seg0_sub 18 25 (by decide) (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) btBlkPrfPost :=
    lay.seg0_sub 44 11 (by decide) (by decide)
  have hecall_code : btSeg0[43]? = some 0x00000073#32 := rfl
  -- Step 1: parity check (2*pair is even -> falls through to idx 18)
  have hstPar := symRun_reloc btSymParity btIndepParity hsubPar s hpc trivial
  set s1 := btSymParity.res.st.toState s
    (btSymParity.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved btPresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilParity s _
  have heven : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 by rfl,
      show (0#64 : Word).toNat = 0 by rfl, Nat.and_one_is_mod]
    omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [s1, SymState.toState_pc, btSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs8, heven]
    exact bv_reloc_idx base 16 2
  -- Step 2: build PRF query in HBUF (idx 18..43)
  have hstPre := symRun_reloc btSymPrfPre btIndepPrfPre hsubPre s1 hpc1 trivial
  set s2 := btSymPrfPre.res.st.toState s1
    (btSymPrfPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 :=
    SymState.regsPreserved btPresPrfPre s1 _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 43) := by
    simp only [s2, SymState.toState_pc, btSymPrfPre.res, E.eval]
    exact bv_reloc_idx base 18 25
  have hs2_x5 : s2.getReg .x5 = 0#64 := by simp [s2, btSymPrfPre.res, RegFile.get, E.eval]
  have hs2_x10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, btSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, btSymPrfPre.res, RegFile.get, E.eval]
  have hs2_x12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, btSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmemPre_out : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [btSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; rw [heq] at h1; simp [Addr.eval] at h1)
  -- Verify hashInput s2 = wirePrf
  have hfEcall : fetch image s2 = some (.base .ECALL) := by
    rw [lay.seg0_fetch 43 (by decide) _ hecall_code s2 hpc2, decode_ecall]
  have hvalid : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_x10 hs2_x11 hs2_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s2 = wirePrf isWct layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_x10 hs2_x11 (by decide) (by decide)]
    unfold wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide,
        s2, SymState.toState_getMem, btSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hregs1 .x8 (by decide), hregs1 .x9 (by decide), hregs1 .x22 (by decide), hregs1 .x24 (by decide),
        hs0, hs1, hs6, hs8, ↓reduceIte]
      have hne : (0x1000#64 : Word) ≠ 0x1038#64 ∧ (0x1000#64 : Word) ≠ 0x1030#64 ∧
          (0x1000#64 : Word) ≠ 0x1028#64 ∧ (0x1000#64 : Word) ≠ 0x1020#64 ∧
          (0x1000#64 : Word) ≠ 0x1018#64 ∧ (0x1000#64 : Word) ≠ 0x1010#64 ∧
          (0x1000#64 : Word) ≠ 0x1008#64 := by decide
      simp only [hne, ↓reduceIte]
      have hsh1 : (BitVec.ofNat 64 (2 * pair) >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 pair := by
        rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_ofNat_shr (by omega)]
        congr 1; omega
      have hsh8  : ((8#64 : Word).toNat % 64) = 8 := rfl
      have hsh12 : ((12#64 : Word).toNat % 64) = 12 := rfl
      have hsh16 : ((16#64 : Word).toNat % 64) = 16 := rfl
      have hsh28 : ((28#64 : Word).toNat % 64) = 28 := rfl
      rw [hsh1, hsh8, hsh12, hsh16, hsh28]
      exact packHdr0_prf_or isWct layer leaf pair hl hlf (by omega)
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hregs1 .x18 (by decide), hs2]
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem1, hsk0]
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem1, hsk1]
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, btSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  -- Step 3: combine steps 0..43 + ecall + post (45..55)
  have hstPre28 : Steps image s 27 27 s2 := Steps.of_eq (hstPar.trans hstPre) rfl rfl
  have hPreHash := SimRun.steps_then hstPre28 (SimRun.of_hash hfEcall hs2_x5 hvalid hquery)
  rw [← bind_pure (hQuery (wirePrf isWct layer tree leaf pair skSeed))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 11)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 59) ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x29] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1C00, 0x1C10)] s t ∧
      c₂ = ⟨11, 11, 0, 0⟩)
    hPreHash (fun s3 ans c₁ ⟨_, ⟨hs3_eq, _⟩, _, _⟩ _ => by
      subst hs3_eq
      have hpc3 : (writeHash s2 ans).pc = base + BitVec.ofNat 64 (4 * 44) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc]; rfl
      have hstPost : Steps image (writeHash s2 ans) 11 11 _ :=
        symRun_reloc btSymPrfPost btIndepPrfPost hsubPost (writeHash s2 ans) hpc3 trivial
      set s4 := btSymPrfPost.res.st.toState (writeHash s2 ans)
        (btSymPrfPost.res.pc.eval (writeHash s2 ans) + (base + BitVec.ofNat 64 (4 * 44) - 0x1000#64))
      have hwWords := writeHash_getMem_words s2 ans
      rw [hs2_x12] at hwWords
      have hregs4 : RegsPreserved [.x6, .x7, .x14, .x15, .x28, .x29] (writeHash s2 ans) s4 :=
        SymState.regsPreserved btPresPrfPost _ _
      have hmem4_out : MemEqOutside [(0x1C00, 0x1C10)] (writeHash s2 ans) s4 := by
        apply SymState.memEqOutside
        intro kv hkv a ha
        have h3 := ha (0x1C00, 0x1C10) (by simp)
        simp only [btSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (intro heq; rw [heq] at h3; simp [Addr.eval] at h3)
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [s4, SymState.toState_pc, btSymPrfPost.res, E.eval]
        exact bv_reloc_idx base 44 15
      · simp only [s4, SymState.toState_getReg, btSymPrfPost.res, RegFile.get, E.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwWords.1, nodeLo0_seedNode]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      · simp only [s4, SymState.toState_getReg, btSymPrfPost.res, RegFile.get, E.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hwWords.2.1, nodeLo1_seedNode]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      · simp only [s4, SymState.toState_getMem, btSymPrfPost.res, memEval, Addr.eval, E.eval, ADDR_ODD_SEED]
        have hne : (0x1c00#64 : Word) ≠ 0x1c08#64 := by decide
        simp only [hne, ↓reduceIte]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 from rfl, hwWords.2.2.1, nodeLo0_seedNode]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega]
      · simp only [s4, SymState.toState_getMem, btSymPrfPost.res, memEval, Addr.eval, E.eval, ADDR_ODD_SEED]
        rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 from rfl, hwWords.2.2.2, nodeLo1_seedNode]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
      · exact ((hregs1.trans hregs2 (by decide) (fun _ h => h)).trans
          (writeHash_regsPreserved [] s2 ans) (fun _ h => h) (by simp)).trans
          hregs4 (by decide) (by decide)
      · intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        have h3 := ha (0x1C00, 0x1C10) (by simp)
        rw [hmem4_out a (by intro rng hrng; simp at hrng; subst hrng; exact h3),
          writeHash_getMem_ne s2 ans a
            (by rw [hs2_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs2_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs2_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs2_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmemPre_out a (by intro rng hrng; simp at hrng; subst hrng; exact h1), hmem1 a])).conseq
    (m₂ := 39) (by omega) ?_
  rintro t ans cost ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨rfl, hpc', h14, h15, ho0, ho1, hregs, hmem, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, ho0, ho1, hregs, hmem,
    by simp [ExecCost.add, blocks_wirePrf, ORACLE_QUERY_RISCV_CYCLES]⟩

private theorem btChainSeedOdd_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (pair : Nat) (hp : pair < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 16))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair + 1)) :
    ∃ t : MachineState,
      Steps image s 6 6 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 59) ∧
      t.getReg .x14 = s.getMem ADDR_ODD_SEED ∧
      t.getReg .x15 = s.getMem (ADDR_ODD_SEED + 8#64) ∧
      RegsPreserved [.x5, .x7, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) btBlkParity :=
    lay.seg0_sub 16 2 (by decide) (by decide)
  have hsubOdd : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) btBlkSeedOdd :=
    lay.seg0_sub 55 4 (by decide) (by decide)
  have hstPar := symRun_reloc btSymParity btIndepParity hsubPar s hpc trivial
  set s1 := btSymParity.res.st.toState s
    (btSymParity.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved btPresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilParity s _
  have hodd : (BitVec.ofNat 64 (2 * pair + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 by rfl,
      Nat.and_one_is_mod]
    omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 55) := by
    simp only [s1, SymState.toState_pc, btSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs8, hodd]
    exact bv_reloc_idx base 16 39
  have hstOdd := symRun_reloc btSymSeedOdd btIndepSeedOdd hsubOdd s1 hpc1 trivial
  set s2 := btSymSeedOdd.res.st.toState s1
    (btSymSeedOdd.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 55) - 0x1000#64))
  refine ⟨s2, Steps.of_eq (hstPar.trans hstOdd) rfl rfl, ?_, ?_, ?_,
    hregs1.trans (SymState.regsPreserved btPresSeedOdd s1 _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil btMemNilSeedOdd s1 _ a).trans (hmem1 a)⟩
  · simp only [s2, SymState.toState_pc, btSymSeedOdd.res, E.eval]
    exact bv_reloc_idx base 55 4
  · simp [s2, btSymSeedOdd.res, RegFile.get, E.eval, hmem1, ADDR_ODD_SEED]
  · simp [s2, btSymSeedOdd.res, RegFile.get, E.eval, hmem1, ADDR_ODD_SEED]

/-! ### 2.2 Chain Prep (`idx 60..73`) -/

private theorem btHdrF0_step {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer leaf ci : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hc : ci < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 63))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hx27 : s.getReg .x27 = if isWct then 3#64 else 0#64) :
    ∃ t : MachineState,
      Steps image s 9 9 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if isWct then 72 else 73)) ∧
      t.getReg .x27 = packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0 ∧
      t.getReg .x13 = BitVec.ofNat 64 (btHtMax v21) ∧
      RegsPreserved [.x5, .x13, .x27] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsh8  : ((8#64 : Word).toNat % 64) = 8 := rfl
  have hsh12 : ((12#64 : Word).toNat % 64) = 12 := rfl
  have hsh16 : ((16#64 : Word).toNat % 64) = 16 := rfl
  have hsh28 : ((28#64 : Word).toNat % 64) = 28 := rfl
  cases v21 with
  | false =>
    have hsubF0 : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) btBlkHdrF0 :=
      lay.seg0_subv 63 9 (by decide) (by decide)
    have hstF0 : Steps image s 9 9 _ := symRun_reloc btSymHdrF0 btIndepHdrF0 hsubF0 s hpc trivial
    set t := btSymHdrF0.res.st.toState s
      (btSymHdrF0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
    refine ⟨t, hstF0, ?_, ?_, by simp [t, btSymHdrF0.res, RegFile.get, E.eval, btHtMax],
      SymState.regsPreserved btPresHdrF0 s _, SymState.memEq_of_nil btMemNilHdrF0 s _⟩
    · cases isWct
      · simp only [t, SymState.toState_pc, btSymHdrF0.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 63 10
      · simp only [t, SymState.toState_pc, btSymHdrF0.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 63 9
    · cases isWct
      · simp only [t, SymState.toState_getReg, btSymHdrF0.res, RegFile.get, E.eval, BinOp.eval,
          hx27, hs1, hs6, hs8, hsh8, hsh12, hsh16, hsh28]
        exact packHdr0_F_base_or false layer leaf ci hl hlf hc
      · simp only [t, SymState.toState_getReg, btSymHdrF0.res, RegFile.get, E.eval, BinOp.eval,
          hx27, hs1, hs6, hs8, hsh8, hsh12, hsh16, hsh28]
        exact packHdr0_F_base_or true layer leaf ci hl hlf hc
  | true =>
    have hsubF0 : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) btBlkHdrF0_21 :=
      lay.seg0_subv 63 9 (by decide) (by decide)
    have hstF0 : Steps image s 9 9 _ := symRun_reloc btSymHdrF0_21 btIndepHdrF0_21 hsubF0 s hpc trivial
    set t := btSymHdrF0_21.res.st.toState s
      (btSymHdrF0_21.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
    refine ⟨t, hstF0, ?_, ?_, by simp [t, btSymHdrF0_21.res, RegFile.get, E.eval, btHtMax],
      SymState.regsPreserved btPresHdrF0_21 s _, SymState.memEq_of_nil btMemNilHdrF0_21 s _⟩
    · cases isWct
      · simp only [t, SymState.toState_pc, btSymHdrF0_21.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 63 10
      · simp only [t, SymState.toState_pc, btSymHdrF0_21.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 63 9
    · cases isWct
      · simp only [t, SymState.toState_getReg, btSymHdrF0_21.res, RegFile.get, E.eval, BinOp.eval,
          hx27, hs1, hs6, hs8, hsh8, hsh12, hsh16, hsh28]
        exact packHdr0_F_base_or false layer leaf ci hl hlf hc
      · simp only [t, SymState.toState_getReg, btSymHdrF0_21.res, RegFile.get, E.eval, BinOp.eval,
          hx27, hs1, hs6, hs8, hsh8, hsh12, hsh16, hsh28]
        exact packHdr0_F_base_or true layer leaf ci hl hlf hc

private theorem btChainPrep_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer leaf ci : Nat)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hlf : leaf < 4096) (hc : ci < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 59))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 14 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 73) ∧
      t.getReg .x16 = 0#64 ∧
      t.getReg .x27 = packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0 ∧
      t.getReg .x13 = BitVec.ofNat 64 (leafMaxStep isWct layer) ∧
      RegsPreserved [.x5, .x13, .x16, .x27] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubR0 : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) btBlkSeedReady0 := lay.seg0_sub 59 3 (by decide) (by decide)
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) btBlkSeedReady1 := lay.seg0_sub 62 1 (by decide) (by decide)
  have hsubF1 : CodeAt image (base + BitVec.ofNat 64 (4 * 72)) btBlkHdrF1 := lay.seg0_sub 72 1 (by decide) (by decide)
  have hstR0 := symRun_reloc btSymSeedReady0 btIndepSeedReady0 hsubR0 s hpc trivial
  set s1 := btSymSeedReady0.res.st.toState s
    (btSymSeedReady0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64))
  have hregs1 : RegsPreserved [.x16, .x27] s s1 := SymState.regsPreserved btPresSeedReady0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilSeedReady0 s _
  have hs1_x16 : s1.getReg .x16 = 0#64 := by simp [s1, btSymSeedReady0.res, RegFile.get, E.eval]
  have hs1_x27 : s1.getReg .x27 = 0#64 := by simp [s1, btSymSeedReady0.res, RegFile.get, E.eval]
  cases isWct with
  | false =>
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [s1, SymState.toState_pc, btSymSeedReady0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 59 4
    obtain ⟨s2, hstF0, hpc2, hs2_x27, hs2_x13, hregs2, hmem2⟩ :=
      btHdrF0_step lay false layer leaf ci hl hlf hc s1 hpc1
        (by rw [hregs1 .x8 (by decide), hs0]) (by rw [hregs1 .x9 (by decide), hs1])
        (by rw [hregs1 .x22 (by decide), hs6]) (by rw [hregs1 .x24 (by decide), hs8]) hs1_x27
    refine ⟨12, s2, by omega, Steps.of_eq (hstR0.trans hstF0) rfl rfl, hpc2,
      by rw [hregs2 .x16 (by decide), hs1_x16], hs2_x27,
      by rw [leafMaxStep_variant hv]; exact hs2_x13,
      hregs1.trans hregs2 (by decide) (by decide),
      fun a => (hmem2 a).trans (hmem1 a)⟩
  | true =>
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 62) := by
      simp only [s1, SymState.toState_pc, btSymSeedReady0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 59 3
    have hstR1 := symRun_reloc btSymSeedReady1 btIndepSeedReady1 hsubR1 s1 hpc1 trivial
    set s2 := btSymSeedReady1.res.st.toState s1
      (btSymSeedReady1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
    have hregs2 : RegsPreserved [.x27] s1 s2 := SymState.regsPreserved btPresSeedReady1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilSeedReady1 s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [s2, SymState.toState_pc, btSymSeedReady1.res, E.eval]
      exact bv_reloc_idx base 62 1
    have hs2_x27 : s2.getReg .x27 = 3#64 := by simp [s2, btSymSeedReady1.res, RegFile.get, E.eval]
    obtain ⟨s3, hstF0, hpc3, hs3_x27, _, hregs3, hmem3⟩ :=
      btHdrF0_step lay true layer leaf ci hl hlf hc s2 hpc2
        (by rw [hregs2 .x8 (by decide), hregs1 .x8 (by decide), hs0])
        (by rw [hregs2 .x9 (by decide), hregs1 .x9 (by decide), hs1])
        (by rw [hregs2 .x22 (by decide), hregs1 .x22 (by decide), hs6])
        (by rw [hregs2 .x24 (by decide), hregs1 .x24 (by decide), hs8]) hs2_x27
    have hstF1 := symRun_reloc btSymHdrF1 btIndepHdrF1 hsubF1 s3 hpc3 trivial
    set s4 := btSymHdrF1.res.st.toState s3
      (btSymHdrF1.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 72) - 0x1000#64))
    have hregs4 : RegsPreserved [.x13] s3 s4 := SymState.regsPreserved btPresHdrF1 s3 _
    have hregs12 : RegsPreserved [.x16, .x27] s s2 := hregs1.trans hregs2 (by decide) (by decide)
    have hregs13 : RegsPreserved [.x5, .x13, .x16, .x27] s s3 := hregs12.trans hregs3 (by decide) (by decide)
    refine ⟨14, s4, le_rfl, Steps.of_eq (((hstR0.trans hstR1).trans hstF0).trans hstF1) rfl rfl, ?_,
      by rw [hregs4 .x16 (by decide), hregs3 .x16 (by decide), hregs2 .x16 (by decide), hs1_x16],
      by rw [hregs4 .x27 (by decide), hs3_x27],
      by simp [s4, btSymHdrF1.res, RegFile.get, E.eval, leafMaxStep, WCT_WC],
      hregs13.trans hregs4 (fun _ h => h) (by decide),
      fun a => (SymState.memEq_of_nil btMemNilHdrF1 s3 _ a).trans ((hmem3 a).trans (hmem2 a))⟩
    simp only [s4, SymState.toState_pc, btSymHdrF1.res, E.eval]
    exact bv_reloc_idx base 72 1

/-! ### 2.3 Chain Body (`idx 74..101` ↔ `chainWithSave`) -/

private theorem btSplitMax_step {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer : Nat) (hv : VariantOk v21 isWct layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 89))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0)) :
    ∃ (km : Nat) (t : MachineState), km ≤ 3 ∧ Steps image s km km t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 92) ∧
      t.getReg .x6 = BitVec.ofNat 64 (leafMaxStep isWct layer) ∧
      RegsPreserved [.x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubP2b : CodeAt image (base + BitVec.ofNat 64 (4 * 91)) btBlkSplitPost2b :=
    lay.seg1_sub 8 1 (by decide)
  have h2a : ∃ u : MachineState, Steps image s 2 2 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * (if isWct then 91 else 92)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (btHtMax v21) ∧
      RegsPreserved [.x6] s u ∧ (∀ a, u.getMem a = s.getMem a) := by
    cases v21 with
    | false =>
      have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 89)) btBlkSplitPost2a :=
        lay.seg1_subv 6 2 (by decide)
      have hst : Steps image s 2 2 _ := symRun_reloc btSymSplitPost2a btIndepSplitPost2a hsub s hpc trivial
      set u := btSymSplitPost2a.res.st.toState s
        (btSymSplitPost2a.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
      refine ⟨u, hst, ?_, by simp [u, btSymSplitPost2a.res, RegFile.get, E.eval, btHtMax],
        SymState.regsPreserved btPresSplitPost2a s _, SymState.memEq_of_nil btMemNilSplitPost2a s _⟩
      cases isWct
      · simp only [u, SymState.toState_pc, btSymSplitPost2a.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 89 3
      · simp only [u, SymState.toState_pc, btSymSplitPost2a.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 89 2
    | true =>
      have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 89)) btBlkSplitPost2a_21 :=
        lay.seg1_subv 6 2 (by decide)
      have hst : Steps image s 2 2 _ := symRun_reloc btSymSplitPost2a_21 btIndepSplitPost2a_21 hsub s hpc trivial
      set u := btSymSplitPost2a_21.res.st.toState s
        (btSymSplitPost2a_21.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
      refine ⟨u, hst, ?_, by simp [u, btSymSplitPost2a_21.res, RegFile.get, E.eval, btHtMax],
        SymState.regsPreserved btPresSplitPost2a_21 s _, SymState.memEq_of_nil btMemNilSplitPost2a_21 s _⟩
      cases isWct
      · simp only [u, SymState.toState_pc, btSymSplitPost2a_21.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 89 3
      · simp only [u, SymState.toState_pc, btSymSplitPost2a_21.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 89 2
  obtain ⟨u, hst2a, hpcu, hux6, hregsu, hmemu⟩ := h2a
  cases isWct with
  | false =>
    exact ⟨2, u, by omega, hst2a, hpcu, by rw [leafMaxStep_variant hv]; exact hux6, hregsu, hmemu⟩
  | true =>
    have hst2b : Steps image u 1 1 _ := symRun_reloc btSymSplitPost2b btIndepSplitPost2b hsubP2b u hpcu trivial
    set u' := btSymSplitPost2b.res.st.toState u
      (btSymSplitPost2b.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 91) - 0x1000#64))
    refine ⟨3, u', le_rfl, Steps.of_eq (hst2a.trans hst2b) rfl rfl, ?_,
      by simp [u', btSymSplitPost2b.res, RegFile.get, E.eval, leafMaxStep, WCT_WC],
      hregsu.trans (SymState.regsPreserved btPresSplitPost2b u _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil btMemNilSplitPost2b u _ a).trans (hmemu a)⟩
    simp only [u', SymState.toState_pc, btSymSplitPost2b.res, E.eval]
    exact bv_reloc_idx base 91 1

private theorem btChainBody_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer tree leaf ci sigBase : Nat)
    (sv : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase sv) (seed : Node)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hlf : leaf < 4096) (hc : ci < leafL isWct layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 73))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs11 : s.getReg .x27 = packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (leafMaxStep isWct layer))
    (ha4 : s.getReg .x14 = nodeLo0 seed)
    (ha5 : s.getReg .x15 = nodeLo1 seed)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit seed))
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          vf ci ≤ leafMaxStep isWct layer ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci ∧
          sigBase + ci < TOTAL_NODES ∧
          SigHiZero s (sigBase + ci) (sigBase + ci + 1)) :
    SimRun image s (chainWithSave isWct layer tree leaf ci (leafMaxStep isWct layer) sv seed)
      (70 + 18 * leafMaxStep isWct layer)
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 101) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (match sv with
          | none =>
              res.2 = none ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside runChainMem s t
          | some _ =>
              ∃ mid, res.2 = some mid ∧
              SigNodeAt t (sigBase + ci) mid ∧
              SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s t) ∧
        RegsPreserved (.x1 :: runChainClob) s t ∧
        cost.cycles ≤ 70 + 147 * leafMaxStep isWct layer) := by
  set maxStep := leafMaxStep isWct layer
  have hmax_le : maxStep ≤ 71 := leafMaxStep_le71 isWct layer
  have hc_lt256 : ci < 128 := by have := leafL_le21 isWct layer; omega
  have hsubTgt : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) btBlkTgtBranch :=
    lay.seg0_sub 73 1 (by decide) (by decide)
  have hstTgt : Steps image s 1 1 _ :=
    symRun_reloc btSymTgtBranch btIndepTgtBranch hsubTgt s hpc trivial
  set s1 := btSymTgtBranch.res.st.toState s
    (btSymTgtBranch.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 73) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresTgtBranch s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilTgtBranch s _
  cases sv with
  | none =>
    simp only [chainWithSave]
    have hne : (BitVec.ofNat 64 leaf != s.getReg .x20) = true := bne_iff_ne.mpr (Ne.symm hsv)
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 97) := by
      simp only [s1, SymState.toState_pc, btSymTgtBranch.res, E.eval, CmpOp.eval, hs6, hne, ↓reduceIte]
      exact bv_reloc_idx base 73 24
    have hsubFull : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) btBlkFullPre :=
      CodeAt.sub_off lay.hSeg2 1 3 (by decide)
    have hstFull : Steps image s1 3 3 _ :=
      symRun_reloc btSymFullPre btIndepFullPre hsubFull s1 hpc1 trivial
    set s2 := btSymFullPre.res.st.toState s1
      (btSymFullPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64))
    have hregs2 : RegsPreserved [.x10, .x11, .x12] s1 s2 := SymState.regsPreserved btPresFullPre s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilFullPre s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 100) := by
      simp only [s2, SymState.toState_pc, btSymFullPre.res, E.eval]
      exact bv_reloc_idx base 97 3
    have hstCall := lay.hCallRC3 s2 hpc2
    set s3 := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 101))).setPC rcBase
    have hregs12 : RegsPreserved [.x10, .x11, .x12] s s2 :=
      hregs1.trans hregs2 (by simp) (fun _ h => h)
    have hregs3 : RegsPreserved [.x1] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hregs_pre : RegsPreserved (.x1 :: runChainClob) s s3 :=
      hregs12.trans hregs3 (by decide) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2 a]
    have hrc := runChain_spec lay.hRunChain isWct layer tree leaf ci 0 maxStep seed
      hl hlf hc_lt256 (by omega) s3 rfl
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s2, btSymFullPre.res, RegFile.get, E.eval, hregs1 .x27 (by simp), hs11])
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s2, btSymFullPre.res, RegFile.get, E.eval, hregs1 .x18 (by simp), hs2])
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s2, btSymFullPre.res, RegFile.get, E.eval])
      (by rw [hregs3 .x13 (by decide), hregs12 .x13 (by decide), ha3])
      (by rw [hregs3 .x14 (by decide), hregs12 .x14 (by decide), ha4])
      (by rw [hregs3 .x15 (by decide), hregs12 .x15 (by decide), ha5])
      (by rw [hregs3 .x16 (by decide), hregs12 .x16 (by decide), ha6])
    have hPre5 : Steps image s 5 5 s3 :=
      Steps.of_eq ((hstTgt.trans hstFull).trans hstCall) rfl rfl
    have hSim := SimRun.steps_then hPre5 hrc
    have hMap := SimRun.map (fun e => (e, (none : Option Node))) hSim
    rw [show (do let e ← chainM isWct layer tree leaf ci 0 maxStep seed; pure (e, (none : Option Node))) =
      (fun e => (e, (none : Option Node))) <$> chainM isWct layer tree leaf ci 0 maxStep seed by
      rw [map_eq_pure_bind]]
    refine hMap.conseq (m₂ := 70 + 18 * maxStep) (by omega) ?_
    rintro t res cost ⟨e, ⟨c', ⟨htpc, h14, h15, h16, hregsRC, hmemRC, rfl⟩, _, rfl⟩, rfl⟩ _
    have hra3 : s3.getReg .x1 = base + BitVec.ofNat 64 (4 * 101) := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    have hretPC : s3.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 101) := by
      rw [hra3]; exact base_add_4k_and_not1 lay.hSeg0 101 (by decide)
    have hmem_all : MemEqOutside runChainMem s t := fun a ha => (hmemRC a ha).trans (hmem3 a)
    refine ⟨htpc.trans hretPC, h14, h15, h16,
      ⟨rfl, SigRegionPreserved.of_memEqOutside hmem_all (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega),
        MemAlignedEqOutside.of_memEqOutside hmem_all⟩,
      hregs_pre.trans hregsRC (fun _ h => h) (by decide), ?_⟩
    change ((ExecCost.mk 5 5 0 0).add _).cycles ≤ 70 + 147 * maxStep
    simp only [ExecCost.add]; split_ifs <;> dsimp only <;> omega
  | some vf =>
    rcases hsv with ⟨hs4, hvf_le, hdig, hsig_lt, hhi_zero⟩
    simp only [chainWithSave]
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 74) := by
      simp only [s1, SymState.toState_pc, btSymTgtBranch.res, E.eval, CmpOp.eval, hs6, hs4, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 73 1
    -- Split Pre1 (75..77) + lbu (78) + Split Pre2 (79..82) + jal run_chain (83)
    have hsubSP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) btBlkSplitPre1 := lay.seg0_sub 74 3 (by decide) (by decide)
    have hsubSP2 : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) btBlkSplitPre2 := lay.seg0_sub 78 4 (by decide) (by decide)
    have hlbu1_code : btSeg0[77]? = some 0x0002c303#32 := rfl
    have hstSP1 : Steps image s1 3 3 _ := symRun_reloc btSymSplitPre1 btIndepSplitPre1 hsubSP1 s1 hpc1 trivial
    set s2 := btSymSplitPre1.res.st.toState s1
      (btSymSplitPre1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved btPresSplitPre1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilSplitPre1 s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 77) := by
      simp only [s2, SymState.toState_pc, btSymSplitPre1.res, E.eval]
      exact bv_reloc_idx base 74 3
    have hs2_x5 : s2.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      simp only [s2, SymState.toState_getReg, btSymSplitPre1.res, RegFile.get, E.eval, BinOp.eval,
        hregs1 .x24 (by simp), hs8, ADDR_DIGITS]
      rw [BitVec.add_comm]
    have hflbu1 : fetch image s2 = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [lay.seg0_fetch 77 (by decide) _ hlbu1_code s2 hpc2, decode_lbu_x6_x5_0]
    have haddr_dig : s2.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      rw [hs2_x5]; simp [signExtend12]
    have hv_dig : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr_dig, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 1
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
    have hstLbu1 := Steps.of_lbu hflbu1 hv_dig
    set s3 := (s2.setReg .x6 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 78) := by
      change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc]; rfl
    have hregs3 : RegsPreserved [.x6] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2 a]
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (vf ci) := by
      dsimp only [s3]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_dig]
      have hget2 : s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte; rw [hmem2]
      rw [hget2]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_of_lt (by omega)]
    have hstSP2 : Steps image s3 4 4 _ := symRun_reloc btSymSplitPre2 btIndepSplitPre2 hsubSP2 s3 hpc3 trivial
    set s4 := btSymSplitPre2.res.st.toState s3
      (btSymSplitPre2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 78) - 0x1000#64))
    have hregs4 : RegsPreserved [.x10, .x11, .x12, .x13] s3 s4 := SymState.regsPreserved btPresSplitPre2 s3 _
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilSplitPre2 s3 _ a).trans (hmem3 a)
    have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 82) := by
      simp only [s4, SymState.toState_pc, btSymSplitPre2.res, E.eval]
      exact bv_reloc_idx base 78 4
    have hstCall1 := lay.hCallRC1 s4 hpc4
    set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 83))).setPC rcBase
    have hregs5 : RegsPreserved [.x1] s4 s5 :=
      (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
      dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4 a]
    have hregs_s3 : RegsPreserved [.x5, .x6] s s3 :=
      (hregs1.trans hregs2 (by simp) (fun _ h => h)).trans hregs3 (by decide) (by decide)
    have hregs_s5 : RegsPreserved (.x1 :: runChainClob) s s5 :=
      (hregs_s3.trans hregs4 (by decide) (by decide)).trans hregs5 (fun _ h => h) (by decide)
    have hPre1 : Steps image s 10 10 s5 :=
      Steps.of_eq ((((hstTgt.trans hstSP1).trans hstLbu1).trans hstSP2).trans hstCall1) rfl rfl
    have hrc1 := runChain_spec lay.hRunChain isWct layer tree leaf ci 0 (maxStep - vf ci) seed
      hl hlf hc_lt256 (by omega) s5 rfl
      (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s4, btSymSplitPre2.res, RegFile.get, E.eval, hregs_s3 .x27 (by decide), hs11])
      (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s4, btSymSplitPre2.res, RegFile.get, E.eval, hregs_s3 .x18 (by decide), hs2])
      (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s4, btSymSplitPre2.res, RegFile.get, E.eval])
      (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s4, SymState.toState_getReg, btSymSplitPre2.res, RegFile.get, E.eval, BinOp.eval,
            hregs_s3 .x13 (by decide), ha3, hs3_x6]
          exact bv_ofNat_sub hvf_le (by omega))
      (by rw [hregs5 .x14 (by decide), hregs4 .x14 (by decide), hregs_s3 .x14 (by decide), ha4])
      (by rw [hregs5 .x15 (by decide), hregs4 .x15 (by decide), hregs_s3 .x15 (by decide), ha5])
      (by rw [hregs5 .x16 (by decide), hregs4 .x16 (by decide), hregs_s3 .x16 (by decide), ha6])
    have hPart1 := SimRun.steps_then hPre1 hrc1
    -- Bind part 1 (chainM 0 (maxStep - vf ci)) with part 2 (write_sig_node + chainM (maxStep - vf ci) (vf ci) + pure)
    have hPart12 := SimRun.bind
      (ideal₂ := fun mid => do
        let e ← chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid
        pure (e, some mid))
      (m₂ := 46 + 18 * vf ci)
      (P₂ := fun _ mid _ t res c₂ =>
        res.2 = some mid ∧
        t.pc = base + BitVec.ofNat 64 (4 * 101) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        SigNodeAt t (sigBase + ci) mid ∧
        SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s t ∧
        MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s t ∧
        RegsPreserved (.x1 :: runChainClob) s t ∧
        c₂.cycles ≤ 46 + 147 * vf ci)
      hPart1 (fun u1 mid c₁ ⟨c1', ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, _⟩, _, _⟩ _ => by
        have hu1_pc' : u1.pc = base + BitVec.ofNat 64 (4 * 83) := by
          rw [hu1_pc]; dsimp only [s5]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact base_add_4k_and_not1 lay.hSeg0 83 (by decide)
        have hregs_u1 : RegsPreserved (.x1 :: runChainClob) s u1 :=
          hregs_s5.trans hregsRC1 (fun _ h => h) (by decide)
        have hmem_u1 : MemEqOutside runChainMem s u1 := fun a ha => (hmemRC1 a ha).trans (hmem5 a)
        -- idx 84 (a0 := s5 + s8) + idx 85 (call write_sig_node)
        have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) btBlkSplitMid :=
          lay.seg1_sub 0 1 (by decide)
        have hstMid : Steps image u1 1 1 _ := symRun_reloc btSymSplitMid btIndepSplitMid hsubMid u1 hu1_pc' trivial
        set u2 := btSymSplitMid.res.st.toState u1
          (btSymSplitMid.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 83) - 0x1000#64))
        have hregs_u2 : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved btPresSplitMid u1 _
        have hmem_u2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil btMemNilSplitMid u1 _
        have hpc_u2 : u2.pc = base + BitVec.ofNat 64 (4 * 84) := by
          simp only [u2, SymState.toState_pc, btSymSplitMid.res, E.eval]
          exact bv_reloc_idx base 83 1
        have hstCallW := lay.hCallWSN1 u2 hpc_u2
        set u3 := (u2.setReg .x1 (base + BitVec.ofNat 64 (4 * 85))).setPC wsnBase
        have hregs_u3 : RegsPreserved [.x1] u2 u3 :=
          (setReg_regsPreserved (by decide) u2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_u3 : ∀ a, u3.getMem a = u1.getMem a := fun a => by
          dsimp only [u3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem_u2 a]
        have hu3_a0 : u3.getReg .x10 = BitVec.ofNat 64 (sigBase + ci) := by
          dsimp only [u3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [u2, SymState.toState_getReg, btSymSplitMid.res, RegFile.get, E.eval, BinOp.eval,
            hregs_u1 .x21 (by decide), hregs_u1 .x24 (by decide), hs5, hs8, bv_ofNat_add]
        have hu3_14 : u3.getReg .x14 = nodeLo0 mid := by
          rw [hregs_u3 .x14 (by decide), hregs_u2 .x14 (by decide), hu1_14]
        have hu3_15 : u3.getReg .x15 = nodeLo1 mid := by
          rw [hregs_u3 .x15 (by decide), hregs_u2 .x15 (by decide), hu1_15]
        have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by
          rw [hregs_u3 .x16 (by decide), hregs_u2 .x16 (by decide), hu1_16]
        obtain ⟨u4, hstW, hu4_pc, hregsW, hu4_lo0, hu4_lo1, hu4_bit, hu4_out⟩ :=
          writeSigNode_spec hWriter (sigBase + ci) hsig_lt mid u3 rfl hu3_a0 hu3_14 hu3_15 hu3_16
        have hu4_pc' : u4.pc = base + BitVec.ofNat 64 (4 * 85) := by
          rw [hu4_pc]; dsimp only [u3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact base_add_4k_and_not1 lay.hSeg0 85 (by decide)
        have hregs_u4 : RegsPreserved (.x1 :: runChainClob) s u4 :=
          ((hregs_u1.trans hregs_u2 (fun _ h => h) (by decide)).trans hregs_u3 (fun _ h => h) (by decide)).trans
            hregsW (fun _ h => h) (by decide)
        have hsig_u1 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s u1 :=
          SigRegionPreserved.of_memEqOutside hmem_u1 (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
        have hsig_u3 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s u3 :=
          hsig_u1.trans ⟨fun a _ _ _ => by unfold MachineState.getByte; rw [hmem_u3],
            fun b _ k _ _ => by unfold MachineState.getByte; rw [hmem_u3]⟩
        have hsig_w : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) u3 u4 :=
          SigRegionPreserved.of_writeSigNode le_rfl (by omega) hsig_lt hu4_bit hu4_out
        have hsig_u4 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s u4 := hsig_u3.trans hsig_w
        have hnode_u4 : SigNodeAt u4 (sigBase + ci) mid := by
          refine ⟨hu4_lo0, hu4_lo1, ?_⟩
          rw [hu4_bit ((sigBase + ci) % 8) (Nat.mod_lt _ (by decide)), if_pos rfl]
          have hz_u3 : (u3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8))).getLsbD ((sigBase + ci) % 8) = false := by
            unfold MachineState.getByte
            rw [hmem_u3, hmem_u1 _ (by
              intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;>
              (left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
               simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega))]
            exact hhi_zero (sigBase + ci) le_rfl (by omega)
          rw [hz_u3, Bool.false_or]
        have hmem_u4 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s u4 := by
          have hm1 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s u3 :=
            (MemAlignedEqOutside.of_memEqOutside hmem_u1).mono_ranges
              (fun r hr a ha => ha r (by simp [hr])) |>.trans (MemAlignedEqOutside.of_all hmem_u3)
          have hm2 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) u3 u4 :=
            (MemAlignedEqOutside.of_writeSigNode hsig_lt hu4_out).mono_ranges
              (fun r hr a ha => by simp at hr; subst hr; exact ha (0x0060, 0x0E50) (by simp))
          exact hm1.trans hm2
        -- idx 86..88 (SplitPost1) + idx 89 (lbu a3) + idx 90..92 (maxStep) + idx 93..95 (SplitPost3) + idx 96 (call run_chain)
        have hsubP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 85)) btBlkSplitPost1 := lay.seg1_sub 2 3 (by decide)
        have hsubP3 : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) btBlkSplitPost3 := lay.seg1_sub 9 3 (by decide)
        have hlbu2_code : btSeg1[5]? = some 0x0002c683#32 := rfl
        have hstP1 : Steps image u4 3 3 _ := symRun_reloc btSymSplitPost1 btIndepSplitPost1 hsubP1 u4 hu4_pc' trivial
        set u5 := btSymSplitPost1.res.st.toState u4
          (btSymSplitPost1.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 85) - 0x1000#64))
        have hregs_u5 : RegsPreserved [.x5] u4 u5 := SymState.regsPreserved btPresSplitPost1 u4 _
        have hmem_u5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil btMemNilSplitPost1 u4 _
        have hpc_u5 : u5.pc = base + BitVec.ofNat 64 (4 * 88) := by
          simp only [u5, SymState.toState_pc, btSymSplitPost1.res, E.eval]
          exact bv_reloc_idx base 85 3
        have hu5_x5 : u5.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
          simp only [u5, SymState.toState_getReg, btSymSplitPost1.res, RegFile.get, E.eval, BinOp.eval,
            hregs_u4 .x24 (by decide), hs8, ADDR_DIGITS]
          rw [BitVec.add_comm]
        have hflbu2 : fetch image u5 = some (.base (.LBU .x13 .x5 0#12)) := by
          rw [lay.seg1_fetch 5 _ hlbu2_code u5 hpc_u5, decode_lbu_x13_x5_0]
        have haddr_dig2 : u5.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
          rw [hu5_x5]; simp [signExtend12]
        have hv_dig2 : accessValid (u5.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [haddr_dig2]; simpa [haddr_dig] using hv_dig
        have hstLbu2 := Steps.of_lbu hflbu2 hv_dig2
        set u6 := (u5.setReg .x13 ((u5.getByte (u5.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u5.pc + 4#64)
        have hpc_u6 : u6.pc = base + BitVec.ofNat 64 (4 * 89) := by
          change u5.pc + 4#64 = _; rw [hpc_u5, BitVec.add_assoc]; rfl
        have hregs_u6 : RegsPreserved [.x13] u5 u6 :=
          (setReg_regsPreserved (by decide) u5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_u6 : ∀ a, u6.getMem a = u4.getMem a := fun a => by
          dsimp only [u6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem_u5 a]
        have hu6_x13 : u6.getReg .x13 = BitVec.ofNat 64 (vf ci) := by
          dsimp only [u6]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_dig2]
          have hget5 : u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
            have h1 : u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = u4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
              unfold MachineState.getByte; rw [hmem_u5]
            rw [h1]
            exact hmem_u4.getByte
              (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl | rfl <;> decide)
              _ (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl | rfl <;>
                (rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by omega)]; omega))
          rw [hget5]
          apply BitVec.eq_of_toNat_eq
          rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_of_lt (by omega)]
        -- idx 90..92 -> sets t1 = maxStep, pc = 93
        obtain ⟨km, u7, hkm, hstM, hpc_u7, hu7_x6, hregs_u7, hmem_u7'⟩ :=
          btSplitMax_step lay isWct layer hv u6 hpc_u6
            (by rw [hregs_u6 .x8 (by decide), hregs_u5 .x8 (by decide), hregs_u4 .x8 (by decide), hs0])
        have hmem_u7 : ∀ a, u7.getMem a = u4.getMem a := fun a => (hmem_u7' a).trans (hmem_u6 a)
        have hstP3 : Steps image u7 3 3 _ := symRun_reloc btSymSplitPost3 btIndepSplitPost3 hsubP3 u7 hpc_u7 trivial
        set u8 := btSymSplitPost3.res.st.toState u7
          (btSymSplitPost3.res.pc.eval u7 + (base + BitVec.ofNat 64 (4 * 92) - 0x1000#64))
        have hregs_u8 : RegsPreserved [.x10, .x11, .x12] u7 u8 := SymState.regsPreserved btPresSplitPost3 u7 _
        have hmem_u8 : ∀ a, u8.getMem a = u4.getMem a := fun a =>
          (SymState.memEq_of_nil btMemNilSplitPost3 u7 _ a).trans (hmem_u7 a)
        have hpc_u8 : u8.pc = base + BitVec.ofNat 64 (4 * 95) := by
          simp only [u8, SymState.toState_pc, btSymSplitPost3.res, E.eval]
          exact bv_reloc_idx base 92 3
        have hstCall2 := lay.hCallRC2 u8 hpc_u8
        set u9 := (u8.setReg .x1 (base + BitVec.ofNat 64 (4 * 96))).setPC rcBase
        have hregs_u9 : RegsPreserved [.x1] u8 u9 :=
          (setReg_regsPreserved (by decide) u8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_u9 : ∀ a, u9.getMem a = u4.getMem a := fun a => by
          dsimp only [u9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem_u8 a]
        have hregs_u4_u6 : RegsPreserved [.x5, .x13] u4 u6 :=
          hregs_u5.trans hregs_u6 (by decide) (by decide)
        have hregs_u4_u7 : RegsPreserved [.x5, .x6, .x13] u4 u7 :=
          hregs_u4_u6.trans hregs_u7 (by decide) (by decide)
        have hregs_u4_u9 : RegsPreserved (.x1 :: runChainClob) u4 u9 :=
          (hregs_u4_u7.trans hregs_u8 (by decide) (by decide)).trans hregs_u9 (fun _ h => h) (by decide)
        have hregs_s_u9 : RegsPreserved (.x1 :: runChainClob) s u9 :=
          hregs_u4.trans hregs_u4_u9 (fun _ h => h) (fun _ h => h)
        have hrc2 := runChain_spec lay.hRunChain isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid
          hl hlf hc_lt256 (by omega) u9 rfl
          (by dsimp only [u9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [u8, btSymSplitPost3.res, RegFile.get, E.eval, hregs_u4_u7 .x27 (by decide), hregs_u4 .x27 (by decide), hs11])
          (by dsimp only [u9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [u8, btSymSplitPost3.res, RegFile.get, E.eval, hregs_u4_u7 .x18 (by decide), hregs_u4 .x18 (by decide), hs2])
          (by dsimp only [u9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp only [u8, SymState.toState_getReg, btSymSplitPost3.res, RegFile.get, E.eval, BinOp.eval,
                hu7_x6, hregs_u7 .x13 (by decide), hu6_x13]
              exact bv_ofNat_sub hvf_le (by omega))
          (by rw [hregs_u9 .x13 (by decide), hregs_u8 .x13 (by decide), hregs_u7 .x13 (by decide), hu6_x13])
          (by rw [hregs_u9 .x14 (by decide), hregs_u8 .x14 (by decide), hregs_u4_u7 .x14 (by decide),
                  hregsW .x14 (by decide), hu3_14])
          (by rw [hregs_u9 .x15 (by decide), hregs_u8 .x15 (by decide), hregs_u4_u7 .x15 (by decide),
                  hregsW .x15 (by decide), hu3_15])
          (by rw [hregs_u9 .x16 (by decide), hregs_u8 .x16 (by decide), hregs_u4_u7 .x16 (by decide),
                  hregsW .x16 (by decide), hu3_16])
        have hMidSteps : Steps image u1 ((if nodeHi mid then 17 else 7) + km + 10)
            ((if nodeHi mid then 17 else 7) + km + 10) u9 :=
          Steps.of_eq (((((((hstMid.trans hstCallW).trans hstW).trans hstP1).trans hstLbu2).trans hstM).trans hstP3).trans hstCall2)
            (by omega) (by omega)
        have hsubDone : CodeAt image (base + BitVec.ofNat 64 (4 * 96)) btBlkSplitDone :=
          CodeAt.sub_off lay.hSeg2 0 1 (by decide)
        have hRun2 := SimRun.steps_then hMidSteps hrc2
        have hRun2Done := SimRun.then_steps hRun2
          (f := fun v => btSymSplitDone.res.st.toState v
            (btSymSplitDone.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 96) - 0x1000#64)))
          (fun v e _ ⟨_, ⟨hv_pc, _⟩, _, _⟩ _ => by
            have hv_pc' : v.pc = base + BitVec.ofNat 64 (4 * 96) := by
              rw [hv_pc]; dsimp only [u9]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
              exact base_add_4k_and_not1 lay.hSeg0 96 (by decide)
            exact symRun_reloc btSymSplitDone btIndepSplitDone hsubDone v hv_pc' trivial)
        have hRun2Map := SimRun.map (fun e => (e, some mid)) hRun2Done
        rw [show (do let e ← chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid; pure (e, some mid)) =
          (fun e => (e, some mid)) <$> chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid by
          rw [map_eq_pure_bind]]
        refine hRun2Map.conseq (m₂ := 46 + 18 * vf ci)
          (by change ((if nodeHi mid = true then 17 else 7) + km + 10 + (13 + 16 * vf ci)) + 1 ≤ 46 + 18 * vf ci
              split_ifs <;> omega) ?_
        rintro t res c₂ ⟨e, ⟨v, _, ⟨c2', ⟨_, hv14, hv15, hv16, hregsRC2, hmemRC2, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
        set pcD := btSymSplitDone.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 96) - 0x1000#64)
        have hregsD : RegsPreserved [] v (btSymSplitDone.res.st.toState v pcD) :=
          SymState.regsPreserved btPresSplitDone v pcD
        have hmemD : ∀ a, (btSymSplitDone.res.st.toState v pcD).getMem a = v.getMem a :=
          SymState.memEq_of_nil btMemNilSplitDone v pcD
        have hsig_rc2_empty : SigRegionPreserved 0 0 u4 (btSymSplitDone.res.st.toState v pcD) :=
          SigRegionPreserved.of_memEqOutside
            (fun a ha => (hmemD a).trans ((hmemRC2 a ha).trans (hmem_u9 a)))
            (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
        have hsig_rc2 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) u4 (btSymSplitDone.res.st.toState v pcD) :=
          hsig_rc2_empty.mono (fun _ h1 h2 => by omega)
        have hmem_rc2 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) u4 (btSymSplitDone.res.st.toState v pcD) :=
          (MemAlignedEqOutside.of_all hmem_u9).trans
            ((MemAlignedEqOutside.of_memEqOutside hmemRC2).mono_ranges (fun r hr a ha => ha r (by simp [hr])))
            |>.trans (MemAlignedEqOutside.of_all hmemD)
        refine ⟨rfl, ?_, by rw [hregsD .x14 (by simp), hv14], by rw [hregsD .x15 (by simp), hv15],
          by rw [hregsD .x16 (by simp), hv16],
          hsig_rc2_empty.preserves_sigNodeAt hsig_lt (by omega) hnode_u4,
          hsig_u4.trans hsig_rc2,
          hmem_u4.trans hmem_rc2,
          (hregs_s_u9.trans hregsRC2 (fun _ h => h) (by decide)).trans hregsD (fun _ h => h) (by simp), ?_⟩
        · simp only [SymState.toState_pc, pcD, btSymSplitDone.res, E.eval]
          exact bv_reloc_idx base 96 5
        · have hcycD : btSymSplitDone.res.cycles = 1 := rfl
          simp only [ExecCost.add, hcycD]; split_ifs <;> dsimp only <;> omega)
    refine hPart12.conseq (m₂ := 70 + 18 * maxStep) (by omega) ?_
    rintro t res cost ⟨u1, mid, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
      ⟨hres2, htpc, ht14, ht15, ht16, hsn, hsr, hma, hregs, hc2⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, ⟨mid, hres2, hsn, hsr, hma⟩, hregs, ?_⟩
    change (((ExecCost.mk 10 10 0 0).add _).add c₂).cycles ≤ 70 + 147 * maxStep
    simp only [ExecCost.add]; split_ifs <;> dsimp only at hc2 ⊢ <;> omega

/-! ### 2.4 Chain Store (`idx 102..111`) -/

private theorem btChainStore_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (L ci : Nat) (ends : List Node) (e : Node)
    (hL : L ≤ 21) (hci : ci < L) (hlen : ends.length = ci)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 101))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = nodeLo0 e)
    (ha5 : s.getReg .x15 = nodeLo1 e)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e)) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 16) else base + BitVec.ofNat 64 (4 * 111)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
      (∀ a : Word, a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) →
        a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x24, .x25] s t ∧
      MemEqOutside [(0x1A00, 0x1B50)] s t := by
  have hsubCD : CodeAt image (base + BitVec.ofNat 64 (4 * 101)) btBlkChainDone :=
    CodeAt.sub_off lay.hSeg3 0 10 (by rw [btSeg3_len]; omega)
  have hsh4 : ((4#64 : Word).toNat % 64) = 4 := rfl
  have haddr0 : (BitVec.ofNat 64 ci <<< 4) + 0x1a00#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show ADDR_EBUF = 0x1a00#64 from rfl]; congr 2; omega
  have haddr8 : 0x1a08#64 + (BitVec.ofNat 64 ci <<< 4) = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [bv_ofNat_shl, show (0x1a08#64 : Word) = ADDR_EBUF + 8#64 by decide, BitVec.add_assoc,
      show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    congr 2; omega
  have haddr8' : (BitVec.ofNat 64 ci <<< 4) + 0x1a08#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [BitVec.add_comm, haddr8]
  have hobl : btSymChainDone.res.obligs s := by
    simp only [Result.obligs, btSymChainDone.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh4]
    rw [haddr0, haddr8',
      show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_add]
    refine ⟨accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst : Steps image s 10 10 _ := symRun_reloc btSymChainDone btIndepChainDone hsubCD s hpc hobl
  set t := btSymChainDone.res.st.toState s
    (btSymChainDone.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 101) - 0x1000#64))
  have hne08 : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  have hne_mem : ∀ a : Word, a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) →
      a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) → t.getMem a = s.getMem a := by
    intro a h0 h8
    apply memEval_eq_of_ne
    intro kv hkv
    simp only [btSymChainDone.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs8, hsh4]
      rw [haddr8']; exact h8
    · simp only [Addr.eval, E.eval, BinOp.eval, hs8, hsh4]
      rw [haddr0]; exact h0
  refine ⟨t, hst, ?_, ?_, ?_, ?_, ?_, hne_mem, SymState.regsPreserved btPresChainDone s _, ?_⟩
  · have hslt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 L) = decide (ci + 1 < L) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by omega)]
    simp only [t, SymState.toState_pc, btSymChainDone.res, E.eval, CmpOp.eval, BinOp.eval, hs8, hs10, hslt]
    by_cases hlt : ci + 1 < L
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 101)) 0xfffffffffffffeac#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 101 10
  · simp only [t, SymState.toState_getReg, btSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs8, bv_ofNat_add]
  · simp only [t, SymState.toState_getReg, btSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs9, ha6, hs8]
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : ci < 64)]
    have hlt_hm : hiMaskOf ends.reverse < 2 ^ ci := by
      have := hiMaskOf_lt ends.reverse; rwa [List.length_reverse, hlen] at this
    have hbit2 := nodeHiBit_lt2 e
    have hpow21 : 2 ^ ci ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      have := Nat.mul_le_mul (by omega : nodeHiBit e ≤ 1) hpow21; omega
    rw [bv_or_shift_eq_add hlt_hm (by omega) hmul_lt, List.reverse_cons, hiMaskOf_append_singleton,
      List.length_reverse, hlen]
  · simp only [t, SymState.toState_getMem, btSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval, hs8, hsh4, ha4]
    have hc1 : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ (BitVec.ofNat 64 ci <<< 4) + 0x1a08#64 := by
      rw [haddr8']; exact hne08
    rw [if_neg hc1, if_pos haddr0.symm]
  · simp only [t, SymState.toState_getMem, btSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval, hs8, hsh4, ha5]
    rw [if_pos haddr8'.symm]
  · intro a ha
    have h1 := ha (0x1A00, 0x1B50) (by simp)
    apply hne_mem a
    · intro heq; rw [heq, show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    · intro heq; rw [heq, show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)] at h1; omega

/-! ### 2.5 Combined Chain Step and `goPairs` Induction -/

private def EbufHolds (s : MachineState) (xs : List Node) : Prop :=
  ∀ i (hi : i < xs.length),
    s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 xs[i] ∧
    s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 xs[i]

def SavedHolds (s : MachineState) (sigBase : Nat) (xs : List Node) : Prop :=
  ∀ i (hi : i < xs.length), SigNodeAt s (sigBase + i) xs[i]

def AuthHolds (s : MachineState) (sigBase L : Nat) (xs : List Node) : Prop :=
  ∀ i (hi : i < xs.length), SigNodeAt s (sigBase + L + i) xs[i]

/-- Memory ranges touched by one chain step (excludes `ODD_SEED`, `TSTACK`, `DIGITS`, stack). -/
private def btChainStepMem : List (Nat × Nat) :=
  [(0x0060, 0x0E50), (0x1000, 0x1040), (0x1200, 0x1220), (0x1A00, 0x1B50)]

private def btChainStepMemNoSig : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1A00, 0x1B50)]

private theorem btChainStep_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer tree leaf ci sigBase : Nat)
    (sv : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase sv) (seed : Node) (ends saved : List Node)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hci : ci < leafL isWct layer)
    (hends_len : ends.length = ci)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 59))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (leafL isWct layer))
    (ha4 : s.getReg .x14 = nodeLo0 seed)
    (ha5 : s.getReg .x15 = nodeLo1 seed)
    (hseed_hi : nodeHiBit seed = 0)
    (hebuf : EbufHolds s ends.reverse)
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          vf ci ≤ leafMaxStep isWct layer ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci ∧
          sigBase + leafL isWct layer ≤ TOTAL_NODES ∧
          saved.length = ci ∧
          SavedHolds s sigBase saved.reverse ∧
          SigHiZero s (sigBase + ci) (sigBase + leafL isWct layer)) :
    SimRun image s (chainWithSave isWct layer tree leaf ci (leafMaxStep isWct layer) sv seed)
      (94 + 18 * leafMaxStep isWct layer)
      (fun t res cost =>
        t.pc = (if ci + 1 < leafL isWct layer
          then base + BitVec.ofNat 64 (4 * 16) else base + BitVec.ofNat 64 (4 * 111)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (res.1 :: ends).reverse) ∧
        EbufHolds t (res.1 :: ends).reverse ∧
        (match sv with
          | none =>
              res.2 = none ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside btChainStepMemNoSig s t
          | some _ =>
              ∃ mid, res.2 = some mid ∧
              SavedHolds t sigBase (mid :: saved).reverse ∧
              SigHiZero t (sigBase + ci + 1) (sigBase + leafL isWct layer) ∧
              SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s t ∧
              MemAlignedEqOutside btChainStepMem s t) ∧
        RegsPreserved btLoopClob s t ∧
        cost.cycles ≤ 94 + 147 * leafMaxStep isWct layer) := by
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  have hL_le21 : L ≤ 21 := leafL_le21 isWct layer
  have hci_256 : ci < 128 := by omega
  obtain ⟨kp, s1, hkp, hstP, hpc1, hs1_16, hs1_27, hs1_13, hregs1, hmem1⟩ :=
    btChainPrep_spec lay isWct layer leaf ci hv hl hlf hci_256 s hpc hs0 hs1 hs6 hs8
  have hbody := btChainBody_spec lay isWct layer tree leaf ci sigBase sv hWriter seed hv hl hlf hci s1 hpc1
    (by rw [hregs1 .x8 (by decide), hs0])
    (by rw [hregs1 .x18 (by decide), hs2])
    (by rw [hregs1 .x21 (by decide), hs5])
    (by rw [hregs1 .x22 (by decide), hs6])
    (by rw [hregs1 .x24 (by decide), hs8])
    hs1_27 hs1_13
    (by rw [hregs1 .x14 (by decide), ha4])
    (by rw [hregs1 .x15 (by decide), ha5])
    (by rw [hs1_16, hseed_hi])
    (by cases sv with
        | none => rw [hregs1 .x20 (by decide)]; exact hsv
        | some vf =>
          rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, _, _, hhz⟩
          refine ⟨by rw [hregs1 .x20 (by decide), hs4], hvf_le,
            by unfold MachineState.getByte; rw [hmem1]; exact hdig, by omega,
            fun idx ha hb => by unfold MachineState.getByte; rw [hmem1]; exact hhz idx ha (by omega)⟩)
  have hPart1 := SimRun.steps_then hstP hbody
  rw [← bind_pure (chainWithSave isWct layer tree leaf ci maxStep sv seed)]
  refine (SimRun.bind (ideal₂ := fun r => pure r) (m₂ := 10)
    (P₂ := fun _ res _ t r' c₂ =>
      r' = res ∧
      t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 16) else base + BitVec.ofNat 64 (4 * 111)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (res.1 :: ends).reverse) ∧
      EbufHolds t (res.1 :: ends).reverse ∧
      (match sv with
        | none =>
            res.2 = none ∧
            SigRegionPreserved sigBase sigBase s t ∧
            MemAlignedEqOutside btChainStepMemNoSig s t
        | some _ =>
            ∃ mid, res.2 = some mid ∧
            SavedHolds t sigBase (mid :: saved).reverse ∧
            SigHiZero t (sigBase + ci + 1) (sigBase + L) ∧
            SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s t ∧
            MemAlignedEqOutside btChainStepMem s t) ∧
      RegsPreserved btLoopClob s t ∧
      c₂ = ⟨10, 10, 0, 0⟩)
    hPart1 (fun u res c₁ ⟨c1', ⟨hupc, hu14, hu15, hu16, husv, hregsB, _⟩, _, _⟩ _ => by
      have hregs_su : RegsPreserved (.x1 :: .x27 :: runChainClob) s u :=
        hregs1.trans hregsB (by decide) (by decide)
      obtain ⟨t, hstSt, htpc, ht24, ht25, hte0, hte1, htne, hregsSt, hmemSt⟩ :=
        btChainStore_spec lay L ci ends res.1 hL_le21 hci hends_len u hupc
          (by rw [hregs_su .x24 (by decide), hs8])
          (by rw [hregs_su .x25 (by decide), hs9])
          (by rw [hregs_su .x26 (by decide), hs10])
          hu14 hu15 hu16
      have hebuf_u : EbufHolds u ends.reverse := by
        intro i hi
        have hi_lt : i < ci := by rw [List.length_reverse, hends_len] at hi; exact hi
        have hmem_ebuf : ∀ a : Word, a.toNat % 8 = 0 → 0x1a00 ≤ a.toNat → a.toNat < 0x1b50 →
            u.getMem a = s.getMem a := by
          intro a hal hlo hhi
          cases sv with
          | none =>
            exact (husv.2.2 a hal (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)).trans (hmem1 a)
          | some _ =>
            rcases husv with ⟨_, _, _, _, hma⟩
            exact (hma a hal (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl | rfl <;> omega)).trans (hmem1 a)
        have ha0_eq : (ADDR_EBUF + BitVec.ofNat 64 (16 * i)).toNat = 0x1a00 + 16 * i := by
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
        have ha8_eq : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)).toNat = 0x1a00 + 16 * i + 8 := by
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hmem_ebuf _ (by omega) (by omega) (by omega), hmem_ebuf _ (by omega) (by omega) (by omega)]
        exact hebuf i hi
      have hebuf_t : EbufHolds t (res.1 :: ends).reverse := by
        intro i hi
        simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_singleton, hends_len] at hi
        by_cases hilt : i < ci
        · have hi_rev : i < ends.reverse.length := by simp [hends_len, hilt]
          have hget : (res.1 :: ends).reverse[i] = ends.reverse[i] := by
            simp only [List.reverse_cons, List.getElem_append_left hi_rev]
          rw [hget]
          have hne0 : ADDR_EBUF + BitVec.ofNat 64 (16 * i) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
            intro h; have h2 := congrArg BitVec.toNat h
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
          have hne1 : ADDR_EBUF + BitVec.ofNat 64 (16 * i) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
            intro h; have h2 := congrArg BitVec.toNat h
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
          have hne2 : ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
            intro h; have h2 := congrArg BitVec.toNat h
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
          have hne3 : ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
            intro h; have h2 := congrArg BitVec.toNat h
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
          rw [htne _ hne0 hne1, htne _ hne2 hne3]
          exact hebuf_u i hi_rev
        · have heq : i = ci := by omega
          have hget : (res.1 :: ends).reverse[i]'(by simp [hends_len, heq]) = res.1 := by
            subst heq; simp [List.reverse_cons, hends_len]
          rw [hget, heq]
          exact ⟨hte0, hte1⟩
      have hsig_st_empty : SigRegionPreserved 0 0 u t :=
        SigRegionPreserved.of_memEqOutside hmemSt (by intro r hr; simp at hr; subst hr; omega)
      refine (SimRun.of_steps_val res hstSt).conseq le_rfl ?_
      rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, htpc, ht24, ht25, hebuf_t, ?_, hregs_su.trans hregsSt (by decide) (by decide), rfl⟩
      cases sv with
      | none =>
        rcases husv with ⟨hres2, hsr, hma⟩
        have hsr_su : SigRegionPreserved sigBase sigBase s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr
        have hsr_ut : SigRegionPreserved sigBase sigBase u t' :=
          hsig_st_empty.mono (fun _ h1 h2 => by omega)
        have hma_su : MemAlignedEqOutside btChainStepMemNoSig s u :=
          (MemAlignedEqOutside.of_all hmem1).trans
            (hma.mono_ranges (fun r hr a ha => by
              simp [runChainMem] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [btChainStepMemNoSig])))
        have hma_ut : MemAlignedEqOutside btChainStepMemNoSig u t' :=
          (MemAlignedEqOutside.of_memEqOutside hmemSt).mono_ranges
            (fun r hr a ha => by simp at hr; subst hr; exact ha (0x1A00, 0x1B50) (by simp [btChainStepMemNoSig]))
        exact ⟨hres2, hsr_su.trans hsr_ut, hma_su.trans hma_ut⟩
      | some vf =>
        rcases hsv with ⟨_, _, _, hsig_le, hsaved_len, hsaved_holds, hhz⟩
        rcases husv with ⟨mid, hres2, hsn_u, hsr_u, hma_u⟩
        have hsr_su : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr_u
        have hsr_ut : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) u t' :=
          hsig_st_empty.mono (fun _ h1 h2 => by omega)
        have hsr_st : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1) s t' := hsr_su.trans hsr_ut
        have hma_su : MemAlignedEqOutside btChainStepMem s u :=
          (MemAlignedEqOutside.of_all hmem1).trans
            (hma_u.mono_ranges (fun r hr a ha => by
              simp [runChainMem] at hr; rcases hr with rfl | rfl | rfl <;> exact ha _ (by simp [btChainStepMem])))
        have hma_ut : MemAlignedEqOutside btChainStepMem u t' :=
          (MemAlignedEqOutside.of_memEqOutside hmemSt).mono_ranges
            (fun r hr a ha => by simp at hr; subst hr; exact ha (0x1A00, 0x1B50) (by simp [btChainStepMem]))
        refine ⟨mid, hres2, ?_, ?_, hsr_st, hma_su.trans hma_ut⟩
        · intro i hi
          simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_singleton, hsaved_len] at hi
          by_cases hilt : i < ci
          · have hi_rev : i < saved.reverse.length := by simp [hsaved_len, hilt]
            have hget : (mid :: saved).reverse[i] = saved.reverse[i] := by
              simp only [List.reverse_cons, List.getElem_append_left hi_rev]
            rw [hget]
            exact hsr_st.preserves_sigNodeAt (by omega) (by omega) (hsaved_holds i hi_rev)
          · have heq : i = ci := by omega
            have hget : (mid :: saved).reverse[i]'(by simp [hsaved_len, heq]) = mid := by
              subst heq; simp [List.reverse_cons, hsaved_len]
            rw [hget, heq]
            exact hsig_st_empty.preserves_sigNodeAt (by omega) (by omega) hsn_u
        · exact hsr_st.preserves_sigHiZero hsig_le (fun idx h1 _ => by right; omega)
            (fun idx h1 h2 => hhz idx (by omega) h2))).conseq
    (m₂ := 94 + 18 * maxStep) (by omega) ?_
  rintro t res cost ⟨u, r0, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, hcyc1⟩, _, rfl⟩, _,
    ⟨rfl, htpc, ht24, ht25, hebuf_t, htsig, hregs, rfl⟩, _, rfl⟩ _
  refine ⟨htpc, ht24, ht25, hebuf_t, by cases sv <;> exact htsig, hregs, ?_⟩
  change ((ExecCost.mk kp kp 0 0 |>.add c1').add (ExecCost.mk 10 10 0 0)).cycles ≤ 94 + 147 * maxStep
  simp only [ExecCost.add]; omega

/-- Memory ranges touched by `goPairs` when saving signature nodes (`TSTACK`, `DIGITS`, stack untouched!). -/
private def btGoPairsMem : List (Nat × Nat) :=
  [(0x0060, 0x0E50), (0x1000, 0x1040), (0x1200, 0x1220), (0x1A00, 0x1C10)]

private def btGoPairsMemNoSig : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1A00, 0x1C10)]

/-- Single-pair helper for `leafM.goPairs`: PRF + even chain + optional odd chain. -/
private def goPairOneM (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (sv : Option (Nat → Nat)) (L maxStep pair : Nat) (ends saved : List Node) :
    OracleComp HashSpec (List Node × List Node) := do
  let ans ← hQuery (wirePrf isWct layer tree leaf pair skSeed)
  let s0 := seedNode (ans.extractLsb' 0 128)
  let s1 := seedNode (ans.extractLsb' 128 128)
  let (e0, sv0) ← chainWithSave isWct layer tree leaf (2 * pair) maxStep sv s0
  let ends1 := e0 :: ends
  let saved1 := match sv0 with | some nd => nd :: saved | none => saved
  if 2 * pair + 1 < L then do
    let (e1, sv1) ← chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep sv s1
    pure (e1 :: ends1, match sv1 with | some nd => nd :: saved1 | none => saved1)
  else
    pure (ends1, saved1)

private theorem goPairs_succ_eq (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (sv : Option (Nat → Nat)) (L maxStep pair rem' : Nat) (ends saved : List Node) :
    leafM.goPairs isWct skSeed layer tree leaf sv L maxStep pair (rem' + 1) ends saved =
    (do let p ← goPairOneM isWct skSeed layer tree leaf sv L maxStep pair ends saved
        leafM.goPairs isWct skSeed layer tree leaf sv L maxStep (pair + 1) rem' p.1 p.2) := by
  conv_lhs => unfold leafM.goPairs
  unfold goPairOneM
  simp only [bind_assoc]
  congr 1; funext ans
  congr 1; funext r0
  split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl

private theorem btGoPairOne_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf pair sigBase : Nat)
    (sv : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase sv) (ends saved : List Node)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hlf : leaf < 4096)
    (h2p : 2 * pair < leafL isWct layer)
    (hends_len : ends.length = 2 * pair)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 16))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (leafL isWct layer))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hebuf : EbufHolds s ends.reverse)
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf ∧ saved = []
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          (∀ ci < leafL isWct layer, vf ci ≤ leafMaxStep isWct layer) ∧
          (∀ ci < leafL isWct layer,
            (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
          sigBase + leafL isWct layer ≤ TOTAL_NODES ∧
          saved.length = 2 * pair ∧
          SavedHolds s sigBase saved.reverse ∧
          SigHiZero s (sigBase + 2 * pair) (sigBase + leafL isWct layer)) :
    SimRun image s
      (goPairOneM isWct skSeed layer tree leaf sv
        (leafL isWct layer) (leafMaxStep isWct layer) pair ends saved)
      (240 + 36 * leafMaxStep isWct layer)
      (fun t res cost =>
        let nextCnt := if 2 * pair + 1 < leafL isWct layer then 2 * pair + 2 else 2 * pair + 1
        t.pc = (if nextCnt < leafL isWct layer
          then base + BitVec.ofNat 64 (4 * 16) else base + BitVec.ofNat 64 (4 * 111)) ∧
        t.getReg .x24 = BitVec.ofNat 64 nextCnt ∧
        res.1.length = nextCnt ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
        EbufHolds t res.1.reverse ∧
        (match sv with
          | none =>
              res.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside btGoPairsMemNoSig s t
          | some _ =>
              res.2.length = nextCnt ∧
              SavedHolds t sigBase res.2.reverse ∧
              SigHiZero t (sigBase + nextCnt) (sigBase + leafL isWct layer) ∧
              SigRegionPreserved sigBase (sigBase + leafL isWct layer) s t ∧
              MemAlignedEqOutside btGoPairsMem s t) ∧
        RegsPreserved btLoopClob s t ∧
        cost.cycles ≤ 370 + 294 * leafMaxStep isWct layer) := by
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  have hL_le21 : L ≤ 21 := leafL_le21 isWct layer
  unfold goPairOneM
  have hSeed0 := btChainSeedEven_spec lay isWct skSeed layer tree leaf pair hl hlf (by omega)
    s hpc hs0 hs1 hs2 hs6 hs8 hsk0 hsk1
  refine (SimRun.bind
    (ideal₂ := fun ans => do
      let (e0, sv0) ← chainWithSave isWct layer tree leaf (2 * pair) maxStep sv (seedNode (ans.extractLsb' 0 128))
      let ends1 := e0 :: ends
      let saved1 := match sv0 with | some nd => nd :: saved | none => saved
      if 2 * pair + 1 < L then do
        let (e1, sv1) ← chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep sv (seedNode (ans.extractLsb' 128 128))
        pure (e1 :: ends1, match sv1 with | some nd => nd :: saved1 | none => saved1)
      else
        pure (ends1, saved1))
    (m₂ := 196 + 36 * maxStep)
    (P₂ := fun _ _ _ t res c₂ =>
      let nextCnt := if 2 * pair + 1 < L then 2 * pair + 2 else 2 * pair + 1
      t.pc = (if nextCnt < L then base + BitVec.ofNat 64 (4 * 16) else base + BitVec.ofNat 64 (4 * 111)) ∧
      t.getReg .x24 = BitVec.ofNat 64 nextCnt ∧
      res.1.length = nextCnt ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
      EbufHolds t res.1.reverse ∧
      (match sv with
        | none =>
            res.2 = [] ∧
            SigRegionPreserved sigBase sigBase s t ∧
            MemAlignedEqOutside btGoPairsMemNoSig s t
        | some _ =>
            res.2.length = nextCnt ∧
            SavedHolds t sigBase res.2.reverse ∧
            SigHiZero t (sigBase + nextCnt) (sigBase + L) ∧
            SigRegionPreserved sigBase (sigBase + L) s t ∧
            MemAlignedEqOutside btGoPairsMem s t) ∧
      RegsPreserved btLoopClob s t ∧
      c₂.cycles ≤ 196 + 294 * maxStep)
    hSeed0 (fun u0 ans _ ⟨hu0_pc, hu0_14, hu0_15, hu0_odd0, hu0_odd1, hregs0, hmem0, _⟩ _ => by
      have hma0_ns : MemAlignedEqOutside btGoPairsMemNoSig s u0 :=
        (MemAlignedEqOutside.of_memEqOutside hmem0).mono_ranges (fun r hr a ha => by
          simp at hr; rcases hr with rfl | rfl | rfl
          · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
          · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
          · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
      have hma0 : MemAlignedEqOutside btGoPairsMem s u0 :=
        hma0_ns.mono_ranges (fun r hr a ha => ha r (by simp [btGoPairsMem, btGoPairsMemNoSig] at hr ⊢; exact Or.inr hr))
      have hsr0_empty : SigRegionPreserved 0 0 s u0 :=
        SigRegionPreserved.of_memEqOutside hmem0 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hebuf_u0 : EbufHolds u0 ends.reverse := by
        intro i hi
        have hi_lt : i < 2 * pair := by rw [List.length_reverse, hends_len] at hi; exact hi
        have ha0 : (ADDR_EBUF + BitVec.ofNat 64 (16 * i)).toNat = 0x1a00 + 16 * i := by
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
        have ha8 : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)).toNat = 0x1a00 + 16 * i + 8 := by
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hmem0 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega),
            hmem0 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)]
        exact hebuf i hi
      have hEven := btChainStep_spec lay isWct layer tree leaf (2 * pair) sigBase sv hWriter
        (seedNode (ans.extractLsb' 0 128)) ends saved hv hl hlf h2p hends_len u0 hu0_pc
        (by rw [hregs0 .x8 (by decide), hs0]) (by rw [hregs0 .x9 (by decide), hs1])
        (by rw [hregs0 .x18 (by decide), hs2]) (by rw [hregs0 .x21 (by decide), hs5])
        (by rw [hregs0 .x22 (by decide), hs6]) (by rw [hregs0 .x24 (by decide), hs8])
        (by rw [hregs0 .x25 (by decide), hs9]) (by rw [hregs0 .x26 (by decide), hs10])
        hu0_14 hu0_15 (nodeHiBit_seedNode _) hebuf_u0
        (by cases sv with
            | none => rw [hregs0 .x20 (by decide)]; exact hsv.1
            | some vf =>
              rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, hsaved_len, hsh, hhz⟩
              refine ⟨by rw [hregs0 .x20 (by decide), hs4], hvf_le (2 * pair) h2p, ?_, hsig_le, hsaved_len,
                fun i hi => hsr0_empty.preserves_sigNodeAt (by rw [List.length_reverse, hsaved_len] at hi; omega)
                  (by omega) (hsh i hi),
                hsr0_empty.preserves_sigHiZero hsig_le (fun _ _ _ => by omega) hhz⟩
              rw [hma0_ns.getByte (by intro r hr; simp [btGoPairsMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)
                _ (by intro r hr; simp [btGoPairsMemNoSig] at hr
                      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                        bv_ofNat_toNat_of_lt (by omega)]
                      rcases hr with rfl | rfl | rfl <;> omega)]
              exact hdig (2 * pair) h2p)
      refine (SimRun.bind
        (ideal₂ := fun r0 =>
          let ends1 := r0.1 :: ends
          let saved1 := match r0.2 with | some nd => nd :: saved | none => saved
          if 2 * pair + 1 < L then do
            let (e1, sv1) ← chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep sv
              (seedNode (ans.extractLsb' 128 128))
            pure (e1 :: ends1, match sv1 with | some nd => nd :: saved1 | none => saved1)
          else
            pure (ends1, saved1))
        (m₂ := 100 + 18 * maxStep)
        (P₂ := fun _ _ _ t res c2' =>
          let nextCnt := if 2 * pair + 1 < L then 2 * pair + 2 else 2 * pair + 1
          t.pc = (if nextCnt < L then base + BitVec.ofNat 64 (4 * 16) else base + BitVec.ofNat 64 (4 * 111)) ∧
          t.getReg .x24 = BitVec.ofNat 64 nextCnt ∧
          res.1.length = nextCnt ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
          EbufHolds t res.1.reverse ∧
          (match sv with
            | none =>
                res.2 = [] ∧
                SigRegionPreserved sigBase sigBase s t ∧
                MemAlignedEqOutside btGoPairsMemNoSig s t
            | some _ =>
                res.2.length = nextCnt ∧
                SavedHolds t sigBase res.2.reverse ∧
                SigHiZero t (sigBase + nextCnt) (sigBase + L) ∧
                SigRegionPreserved sigBase (sigBase + L) s t ∧
                MemAlignedEqOutside btGoPairsMem s t) ∧
          RegsPreserved btLoopClob s t ∧
          c2'.cycles ≤ 100 + 147 * maxStep)
        hEven (fun u1 r0 ce ⟨hu1_pc, hu1_24, hu1_25, hebuf_u1, husv1, hregs1, _⟩ _ => by
          have hL_eq : leafL isWct layer = L := rfl
          rw [hL_eq] at hu1_pc
          have hregs_su1 : RegsPreserved btLoopClob s u1 :=
            hregs0.trans hregs1 (by decide) (fun _ h => h)
          by_cases hodd_lt : 2 * pair + 1 < L
          · simp only [hodd_lt, ↓reduceIte] at hu1_pc ⊢
            have hodd_u1 : u1.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
                u1.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
              cases sv with
              | none =>
                exact ⟨(husv1.2.2 ADDR_ODD_SEED (by decide) (by intro r hr; simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hu0_odd0,
                       (husv1.2.2 (ADDR_ODD_SEED + 8#64) (by decide) (by intro r hr; simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hu0_odd1⟩
              | some _ =>
                rcases husv1 with ⟨_, _, _, _, _, hma1⟩
                exact ⟨(hma1 ADDR_ODD_SEED (by decide) (by intro r hr; simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hu0_odd0,
                       (hma1 (ADDR_ODD_SEED + 8#64) (by decide) (by intro r hr; simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hu0_odd1⟩
            obtain ⟨u2, hstOdd, hu2_pc, hu2_14, hu2_15, hregs2, hmem2⟩ :=
              btChainSeedOdd_spec lay pair (by omega) u1 hu1_pc hu1_24
            have hregs_su2 : RegsPreserved btLoopClob s u2 :=
              hregs_su1.trans hregs2 (fun _ h => h) (by decide)
            have hOdd := btChainStep_spec lay isWct layer tree leaf (2 * pair + 1) sigBase sv hWriter
              (seedNode (ans.extractLsb' 128 128)) (r0.1 :: ends)
              (match r0.2 with | some nd => nd :: saved | none => saved)
              hv hl hlf hodd_lt (by simp [hends_len]) u2 hu2_pc
              (by rw [hregs_su2 .x8 (by decide), hs0]) (by rw [hregs_su2 .x9 (by decide), hs1])
              (by rw [hregs_su2 .x18 (by decide), hs2]) (by rw [hregs_su2 .x21 (by decide), hs5])
              (by rw [hregs_su2 .x22 (by decide), hs6])
              (by rw [hregs2 .x24 (by decide), hu1_24])
              (by rw [hregs2 .x25 (by decide), hu1_25])
              (by rw [hregs_su2 .x26 (by decide), hs10])
              (by rw [hu2_14, hodd_u1.1]) (by rw [hu2_15, hodd_u1.2]) (nodeHiBit_seedNode _)
              (fun i hi => by rw [hmem2, hmem2]; exact hebuf_u1 i hi)
              (by cases sv with
                  | none => rw [hregs_su2 .x20 (by decide)]; exact hsv.1
                  | some vf =>
                    rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, hsaved_len, _, _⟩
                    rcases husv1 with ⟨mid0, hres2_0, hsh1, hhz1, _, hma1⟩
                    rw [hres2_0]
                    refine ⟨by rw [hregs_su2 .x20 (by decide), hs4], hvf_le (2 * pair + 1) hodd_lt, ?_, hsig_le,
                      by simp [hsaved_len], fun i hi => by
                        refine ⟨by rw [hmem2]; exact (hsh1 i hi).1, by rw [hmem2]; exact (hsh1 i hi).2.1,
                          by unfold MachineState.getByte; rw [hmem2]; exact (hsh1 i hi).2.2⟩,
                      fun idx h1 h2 => by unfold MachineState.getByte; rw [hmem2]; exact hhz1 idx (by omega) h2⟩
                    have hma_su1 : MemAlignedEqOutside btGoPairsMem s u1 :=
                      hma0.trans (hma1.mono_ranges (fun r hr a ha => by
                        simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl
                        · exact ha (0x0060, 0x0E50) (by simp [btGoPairsMem])
                        · exact ha (0x1000, 0x1040) (by simp [btGoPairsMem])
                        · exact ha (0x1200, 0x1220) (by simp [btGoPairsMem])
                        · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMem]); omega))
                    have hdig_u1 := hma_su1.getByte
                      (by intro r hr; simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
                      (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1))
                      (by intro r hr; simp [btGoPairsMem] at hr
                          rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)]
                          rcases hr with rfl | rfl | rfl | rfl <;> omega)
                    have hdig_u2 : u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) =
                        u1.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) := by
                      unfold MachineState.getByte; rw [hmem2]
                    rw [hdig_u2, hdig_u1]; exact hdig (2 * pair + 1) hodd_lt)
            have hOddRun := SimRun.steps_then hstOdd hOdd
            let mkRes := fun r1 : Node × Option Node =>
              (r1.1 :: r0.1 :: ends,
               match r1.2 with
               | some nd => nd :: (match r0.2 with | some nd0 => nd0 :: saved | none => saved)
               | none => (match r0.2 with | some nd0 => nd0 :: saved | none => saved))
            have hOddMap := SimRun.map mkRes hOddRun
            rw [show (do let r1 ← chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep sv
                           (seedNode (ans.extractLsb' 128 128))
                         pure (mkRes r1)) =
                mkRes <$> chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep sv
                  (seedNode (ans.extractLsb' 128 128)) by rw [map_eq_pure_bind]]
            refine hOddMap.conseq (m₂ := 100 + 18 * maxStep) (by omega) ?_
            rintro t res c2' ⟨r1, ⟨co', ⟨htpc, ht24, ht25, hebuf_t, htsig, hregs3, hcyco⟩, _, rfl⟩, rfl⟩ _
            refine ⟨htpc, ht24, by simp [mkRes, hends_len], ht25, hebuf_t, ?_,
              hregs_su2.trans hregs3 (fun _ h => h) (fun _ h => h), ?_⟩
            · cases sv with
              | none =>
                have hsr1 : SigRegionPreserved sigBase sigBase s u1 :=
                  (hsr0_empty.mono (fun _ h1 h2 => by omega)).trans husv1.2.1
                have hsr2 : SigRegionPreserved sigBase sigBase u1 u2 :=
                  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem2 a) (by intro r hr; cases hr)
                have hma1' : MemAlignedEqOutside btGoPairsMemNoSig u0 u1 :=
                  husv1.2.2.mono_ranges (fun r hr a ha => by
                    simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl
                    · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
                    · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
                    · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
                have hma3' : MemAlignedEqOutside btGoPairsMemNoSig u2 t :=
                  htsig.2.2.mono_ranges (fun r hr a ha => by
                    simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl
                    · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
                    · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
                    · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
                refine ⟨by simp [mkRes, husv1.1, htsig.1, hsv.2], (hsr1.trans hsr2).trans htsig.2.1,
                  ((hma0_ns.trans hma1').trans (MemAlignedEqOutside.of_all hmem2)).trans hma3'⟩
              | some vf =>
                rcases hsv with ⟨_, _, _, _, hsaved_len, _, _⟩
                rcases husv1 with ⟨mid0, hres2_0, _, _, hsr1, hma1⟩
                rcases htsig with ⟨mid1, hres2_1, hsh3, hhz3, hsr3, hma3⟩
                have hsr0' : SigRegionPreserved sigBase (sigBase + L) s u0 := hsr0_empty.mono (fun _ h1 h2 => by omega)
                have hsr1' : SigRegionPreserved sigBase (sigBase + L) u0 u1 := hsr1.mono (fun _ h1 h2 => by omega)
                have hsr2' : SigRegionPreserved sigBase (sigBase + L) u1 u2 :=
                  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem2 a) (by intro r hr; cases hr)
                have hsr3' : SigRegionPreserved sigBase (sigBase + L) u2 t := hsr3.mono (fun _ h1 h2 => by omega)
                have hma1' : MemAlignedEqOutside btGoPairsMem u0 u1 :=
                  hma1.mono_ranges (fun r hr a ha => by
                    simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl
                    · exact ha (0x0060, 0x0E50) (by simp [btGoPairsMem])
                    · exact ha (0x1000, 0x1040) (by simp [btGoPairsMem])
                    · exact ha (0x1200, 0x1220) (by simp [btGoPairsMem])
                    · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMem]); omega)
                have hma3' : MemAlignedEqOutside btGoPairsMem u2 t :=
                  hma3.mono_ranges (fun r hr a ha => by
                    simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl
                    · exact ha (0x0060, 0x0E50) (by simp [btGoPairsMem])
                    · exact ha (0x1000, 0x1040) (by simp [btGoPairsMem])
                    · exact ha (0x1200, 0x1220) (by simp [btGoPairsMem])
                    · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMem]); omega)
                refine ⟨by simp [mkRes, hres2_0, hres2_1, hsaved_len],
                  by simpa [mkRes, hres2_0, hres2_1] using hsh3,
                  fun idx h1 h2 => hhz3 idx (by omega) h2,
                  ((hsr0'.trans hsr1').trans hsr2').trans hsr3',
                  ((hma0.trans hma1').trans (MemAlignedEqOutside.of_all hmem2)).trans hma3'⟩
            · simp only [ExecCost.add]; omega
          · simp only [hodd_lt, ↓reduceIte] at hu1_pc ⊢
            refine (SimRun.of_steps_val (r0.1 :: ends, match r0.2 with | some nd => nd :: saved | none => saved)
              (Steps.refl u1)).conseq (by omega) ?_
            rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
            refine ⟨hu1_pc, hu1_24, by simp [hends_len], hu1_25, hebuf_u1, ?_, hregs_su1, by simp⟩
            cases sv with
            | none =>
              have hsr1 : SigRegionPreserved sigBase sigBase s t' :=
                (hsr0_empty.mono (fun _ h1 h2 => by omega)).trans husv1.2.1
              have hma1' : MemAlignedEqOutside btGoPairsMemNoSig u0 t' :=
                husv1.2.2.mono_ranges (fun r hr a ha => by
                  simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
                  · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
                  · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
              exact ⟨by rw [husv1.1, hsv.2], hsr1, hma0_ns.trans hma1'⟩
            | some vf =>
              rcases hsv with ⟨_, _, _, _, hsaved_len, _, _⟩
              rcases husv1 with ⟨mid0, hres2_0, hsh1, hhz1, hsr1, hma1⟩
              rw [hres2_0]
              have hsr0' : SigRegionPreserved sigBase (sigBase + L) s u0 := hsr0_empty.mono (fun _ h1 h2 => by omega)
              have hsr1' : SigRegionPreserved sigBase (sigBase + L) u0 t' := hsr1.mono (fun _ h1 h2 => by omega)
              have hma1' : MemAlignedEqOutside btGoPairsMem u0 t' :=
                hma1.mono_ranges (fun r hr a ha => by
                  simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl
                  · exact ha (0x0060, 0x0E50) (by simp [btGoPairsMem])
                  · exact ha (0x1000, 0x1040) (by simp [btGoPairsMem])
                  · exact ha (0x1200, 0x1220) (by simp [btGoPairsMem])
                  · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMem]); omega)
              exact ⟨by simp [hsaved_len], hsh1,
                fun idx h1 h2 => hhz1 idx (by omega) h2,
                hsr0'.trans hsr1', hma0.trans hma1'⟩)).conseq
        (m₂ := 196 + 36 * maxStep) (by omega) ?_
      rintro t res c₂ ⟨u1, r0, ce, c2', ⟨_, _, _, _, _, _, hcyce⟩, _,
        ⟨htpc, ht24, hlen1, ht25, hebuf_t, htsig, hregs_all, hcyc2'⟩, _, rfl⟩ _
      refine ⟨htpc, ht24, hlen1, ht25, hebuf_t, by cases sv <;> exact htsig, hregs_all, ?_⟩
      simp only [ExecCost.add]; omega)).conseq
    (m₂ := 240 + 36 * maxStep) (by omega) ?_
  rintro t res cost ⟨u0, ans, c0, c₂, ⟨_, _, _, _, _, _, _, rfl⟩, _,
    ⟨htpc, ht24, hlen1, ht25, hebuf_t, htsig, hregs_all, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, ht24, hlen1, ht25, hebuf_t, by cases sv <;> exact htsig, hregs_all, ?_⟩
  change (ExecCost.mk 39 168 1 1 |>.add c₂).cycles ≤ 370 + 294 * maxStep
  simp only [ExecCost.add]; omega

private theorem btGoPairs_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf sigBase : Nat)
    (sv : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase sv)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hlf : leaf < 4096) :
    ∀ (rem pair : Nat) (ends saved : List Node) (s : MachineState),
      leafL isWct layer ≤ 2 * (pair + rem) →
      2 * (pair + rem) ≤ leafL isWct layer + 1 →
      (rem ≠ 0 → 2 * pair < leafL isWct layer) →
      ends.length = (if rem = 0 then leafL isWct layer else 2 * pair) →
      s.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 111) else base + BitVec.ofNat 64 (4 * 16)) →
      s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      (rem ≠ 0 → s.getReg .x24 = BitVec.ofNat 64 (2 * pair)) →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 (leafL isWct layer) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      EbufHolds s ends.reverse →
      (match sv with
        | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf ∧ saved = []
        | some vf =>
            s.getReg .x20 = BitVec.ofNat 64 leaf ∧
            (∀ ci < leafL isWct layer, vf ci ≤ leafMaxStep isWct layer) ∧
            (∀ ci < leafL isWct layer,
              (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
            sigBase + leafL isWct layer ≤ TOTAL_NODES ∧
            saved.length = (if rem = 0 then leafL isWct layer else 2 * pair) ∧
            SavedHolds s sigBase saved.reverse ∧
            SigHiZero s (sigBase + (if rem = 0 then leafL isWct layer else 2 * pair))
              (sigBase + leafL isWct layer)) →
      SimRun image s
        (leafM.goPairs isWct skSeed layer tree leaf sv
          (leafL isWct layer) (leafMaxStep isWct layer) pair rem ends saved)
        (rem * (240 + 36 * leafMaxStep isWct layer))
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 111) ∧
          res.1.length = leafL isWct layer ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          EbufHolds t res.1 ∧
          (match sv with
            | none =>
                res.2 = [] ∧
                SigRegionPreserved sigBase sigBase s t ∧
                MemAlignedEqOutside btGoPairsMemNoSig s t
            | some _ =>
                res.2.length = leafL isWct layer ∧
                SavedHolds t sigBase res.2 ∧
                SigRegionPreserved sigBase (sigBase + leafL isWct layer) s t ∧
                MemAlignedEqOutside btGoPairsMem s t) ∧
          RegsPreserved btLoopClob s t ∧
          cost.cycles ≤ rem * (370 + 294 * leafMaxStep isWct layer)) := by
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  have hL_le21 : L ≤ 21 := leafL_le21 isWct layer
  intro rem
  induction rem with
  | zero =>
    intro pair ends saved s _ _ _ hends_len hpc _ _ _ _ _ _ hs9 _ _ _ hebuf hsv
    simp only [↓reduceIte] at hends_len hpc
    unfold leafM.goPairs
    refine (SimRun.of_steps_val (ends.reverse, saved.reverse) (Steps.refl s)).conseq (by omega) ?_
    rintro t _ cost ⟨rfl, rfl, rfl⟩ _
    refine ⟨hpc, by simp [hends_len], hs9, hebuf, ?_, RegsPreserved.refl _ _, by simp⟩
    cases sv with
    | none =>
      exact ⟨by simp [hsv.2], SigRegionPreserved.refl _ _ t, MemAlignedEqOutside.refl _ _⟩
    | some vf =>
      rcases hsv with ⟨_, _, _, _, hsaved_len, hsh, _⟩
      simp only [↓reduceIte] at hsaved_len
      exact ⟨by simp [hsaved_len], hsh, SigRegionPreserved.refl _ _ t, MemAlignedEqOutside.refl _ _⟩
  | succ rem' ih =>
    intro pair ends saved s hge hle h2p hends_len hpc hs0 hs1 hs2 hs5 hs6 hs8 hs9 hs10 hsk0 hsk1 hebuf hsv
    have h2p' : 2 * pair < L := h2p (Nat.succ_ne_zero _)
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hends_len hpc
    have hs8' : s.getReg .x24 = BitVec.ofNat 64 (2 * pair) := hs8 (Nat.succ_ne_zero _)
    rw [goPairs_succ_eq]
    have hOne := btGoPairOne_spec lay isWct skSeed layer tree leaf pair sigBase sv hWriter ends saved hv hl hlf h2p'
      hends_len s hpc hs0 hs1 hs2 hs5 hs6 hs8' hs9 hs10 hsk0 hsk1 hebuf
      (by cases sv with
          | none => exact hsv
          | some vf =>
            rcases hsv with ⟨hs4, hvf, hdig, hsig, hlen, hsh, hhz⟩
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hlen hhz
            exact ⟨hs4, hvf, hdig, hsig, hlen, hsh, hhz⟩)
    refine (SimRun.bind
      (ideal₂ := fun p => leafM.goPairs isWct skSeed layer tree leaf sv L maxStep (pair + 1) rem' p.1 p.2)
      (m₂ := rem' * (240 + 36 * maxStep))
      (P₂ := fun _ _ _ t res c₂ =>
        t.pc = base + BitVec.ofNat 64 (4 * 111) ∧
        res.1.length = L ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        EbufHolds t res.1 ∧
        (match sv with
          | none =>
              res.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside btGoPairsMemNoSig s t
          | some _ =>
              res.2.length = L ∧
              SavedHolds t sigBase res.2 ∧
              SigRegionPreserved sigBase (sigBase + L) s t ∧
              MemAlignedEqOutside btGoPairsMem s t) ∧
        RegsPreserved btLoopClob s t ∧
        c₂.cycles ≤ rem' * (370 + 294 * maxStep))
      hOne (fun u p _ ⟨hupc, hu24, hplen1, hu25, hebuf_u, husv, hregs1, _⟩ _ => by
        dsimp only at hupc hu24 hplen1 hu25 hebuf_u husv
        have hL_eq : leafL isWct layer = L := rfl
        rw [hL_eq] at hupc hu24 hplen1
        have hnext_eq : (if 2 * pair + 1 < L then 2 * pair + 2 else 2 * pair + 1) =
            (if rem' = 0 then L else 2 * (pair + 1)) := by
          cases rem' with
          | zero => rw [if_pos rfl]; split_ifs <;> omega
          | succ _ => rw [if_neg (Nat.succ_ne_zero _), if_pos (by omega)]; omega
        have hpc_u : u.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 111) else base + BitVec.ofNat 64 (4 * 16)) := by
          rw [hupc, hnext_eq]
          cases rem' with
          | zero => rw [if_pos rfl, if_neg (by omega), if_pos rfl]
          | succ _ => rw [if_neg (Nat.succ_ne_zero _), if_pos (by omega), if_neg (Nat.succ_ne_zero _)]
        have hih := ih (pair + 1) p.1 p.2 u (by omega) (by omega) (fun hr0 => by omega)
          (by rw [hplen1, hnext_eq]) hpc_u
          (by rw [hregs1 .x8 (by decide), hs0]) (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2]) (by rw [hregs1 .x21 (by decide), hs5])
          (by rw [hregs1 .x22 (by decide), hs6])
          (fun hr0 => by rw [hu24, hnext_eq, if_neg hr0])
          hu25 (by rw [hregs1 .x26 (by decide), hs10])
          (by cases sv with
              | none => exact (husv.2.2 16#64 (by decide) (by intro r hr; simp [btGoPairsMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hsk0
              | some _ => exact (husv.2.2.2.2 16#64 (by decide) (by intro r hr; simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hsk0)
          (by cases sv with
              | none => exact (husv.2.2 24#64 (by decide) (by intro r hr; simp [btGoPairsMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hsk1
              | some _ => exact (husv.2.2.2.2 24#64 (by decide) (by intro r hr; simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hsk1)
          hebuf_u
          (by cases sv with
              | none => exact ⟨by rw [hregs1 .x20 (by decide)]; exact hsv.1, husv.1⟩
              | some vf =>
                rcases hsv with ⟨hs4, hvf, hdig, hsig, _, _, _⟩
                rcases husv with ⟨hplen2, hsh_u, hhz_u, _, hma_u⟩
                rw [hL_eq] at hplen2 hhz_u
                refine ⟨by rw [hregs1 .x20 (by decide), hs4], hvf, ?_, hsig,
                  by rw [hplen2, hnext_eq], hsh_u, by rwa [← hnext_eq]⟩
                intro ci hci
                rw [hma_u.getByte (by intro r hr; simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
                  _ (by intro r hr; simp [btGoPairsMem] at hr
                        rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                          bv_ofNat_toNat_of_lt (by omega)]
                        rcases hr with rfl | rfl | rfl | rfl <;> omega)]
                exact hdig ci hci)
        refine hih.conseq le_rfl ?_
        rintro t res c₂ ⟨htpc, hlen1, ht25, hebuf_t, htsig, hregs_ih, hcyc2⟩ _
        refine ⟨htpc, hlen1, ht25, hebuf_t, ?_, hregs1.trans hregs_ih (fun _ h => h) (fun _ h => h), hcyc2⟩
        cases sv with
        | none => exact ⟨htsig.1, husv.2.1.trans htsig.2.1, husv.2.2.trans htsig.2.2⟩
        | some _ => exact ⟨htsig.1, htsig.2.1, husv.2.2.2.1.trans htsig.2.2.1, husv.2.2.2.2.trans htsig.2.2.2⟩)).conseq
      (m₂ := (rem' + 1) * (240 + 36 * maxStep))
      (by dsimp only [maxStep]; rw [Nat.succ_mul rem']; omega) ?_
    rintro t res cost ⟨u, p, c₁, c₂, ⟨_, _, _, _, _, _, _, hcyc1⟩, _,
      ⟨htpc, hlen1, ht25, hebuf_t, htsig, hregs_all, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen1, ht25, hebuf_t, by cases sv <;> exact htsig, hregs_all, ?_⟩
    have hms : leafMaxStep isWct layer = maxStep := rfl
    rw [hms] at hcyc1
    simp only [ExecCost.add]; rw [Nat.succ_mul rem']; omega

/-! ============================================================================
    SECTION 3: Leaf Hashing (`idx 11..15`, `112..154`) and Full `leafM` Spec
    ============================================================================ -/

/-! ### 3.1 `bt_cp` Copy Loop (`idx 129..134`) and `bt_zp` Zero-Pad Loop (`idx 139..141`) -/

private theorem btCopyLoop_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21) :
    ∀ (k off : Nat) (s : MachineState),
      1 ≤ k → off + k ≤ 42 →
      s.pc = base + BitVec.ofNat 64 (4 * 128) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * off) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * k) →
      ∃ t : MachineState,
        Steps image s (6 * k) (6 * k) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 134) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + k)) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        (∀ j < k, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (off + j)))) ∧
        (∀ a : Word,
          (a.toNat < 0x1010 + 8 * off ∨ 0x1010 + 8 * (off + k) ≤ a.toNat) →
          t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 128)) btBlkCopy :=
    CodeAt.sub_off lay.hSeg3 27 6 (by rw [btSeg3_len]; omega)
  intro k
  induction k with
  | zero => intro _ _ h1; omega
  | succ k' ih =>
    intro off s _ hle hpc hx7 hx28 hx29
    have hsrc_toNat : (ADDR_EBUF + BitVec.ofNat 64 (8 * off)).toNat = 0x1a00 + 8 * off := by
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    have hdst_toNat : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off)).toNat = 0x1010 + 8 * off := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hobl : btSymCopy.res.obligs s := by
      simp only [Result.obligs, btSymCopy.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7, hx28, BitVec.add_zero]
      refine ⟨accessValid_of_nat _ 8 (by rw [hdst_toNat]; simp [MEMORY_BYTES]; omega) (by rw [hdst_toNat]; omega),
              accessValid_of_nat _ 8 (by rw [hsrc_toNat]; simp [MEMORY_BYTES]; omega) (by rw [hsrc_toNat]; omega)⟩
    have hst : Steps image s 6 6 _ := symRun_reloc btSymCopy btIndepCopy hsub s hpc hobl
    set s1 := btSymCopy.res.st.toState s
      (btSymCopy.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 128) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved btPresCopy s _
    have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (off + 1)) := by
      simp only [s1, SymState.toState_getReg, btSymCopy.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      congr 2
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + 1)) := by
      simp only [s1, SymState.toState_getReg, btSymCopy.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      congr 2
    have hrem_eq : BitVec.ofNat 64 (8 * (k' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * k') := by
      rw [bv_ofNat_add_neg8 (by omega) (by omega), show 8 * (k' + 1) - 8 = 8 * k' by omega]
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * k') := by
      simp only [s1, SymState.toState_getReg, btSymCopy.res, RegFile.get, E.eval, BinOp.eval, hx29, hrem_eq]
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * off)) := by
      simp [s1, btSymCopy.res, memEval, Addr.eval, E.eval, hx7, hx28]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off) → s1.getMem a = s.getMem a := by
      intro a hne
      apply memEval_eq_of_ne; intro kv hkv
      simp only [btSymCopy.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; exact hne
    cases k' with
    | zero =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 134) := by
        simp only [s1, SymState.toState_pc, btSymCopy.res, E.eval, CmpOp.eval, BinOp.eval, hx29, hrem_eq]
        exact bv_reloc_idx base 128 6
      refine ⟨s1, hst, hpc1, hs1_x28, hregs1, ?_, ?_⟩
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_eq
      · intro a ha; apply hs1_ne; intro heq; rw [heq, hdst_toNat] at ha; omega
    | succ k'' =>
      have hne0 : (BitVec.ofNat 64 (8 * (k'' + 1)) != 0#64) = true := bne_iff_ne.mpr (by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this)
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 128) := by
        simp only [s1, SymState.toState_pc, btSymCopy.res, E.eval, CmpOp.eval, BinOp.eval, hx29, hrem_eq, hne0, ↓reduceIte]
        simp
      obtain ⟨t, hstRest, htpc, ht28, hregsRest, hcopyRest, houtRest⟩ :=
        ih (off + 1) s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
      refine ⟨t, Steps.of_eq (hst.trans hstRest) (by omega) (by omega), htpc,
        by rw [ht28]; congr 2; omega,
        hregs1.trans hregsRest (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          rw [houtRest _ (by left; rw [Nat.add_zero, hdst_toNat]; omega), Nat.add_zero, hs1_eq]
        | succ j' =>
          have h1 := hcopyRest j' (by omega)
          rw [show off + 1 + j' = off + (j' + 1) by omega] at h1
          rw [h1, hs1_ne _ (by
            intro heq; have := congrArg BitVec.toNat heq
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by omega), hdst_toNat] at this; omega)]
      · intro a ha
        rw [houtRest a (by omega)]
        exact hs1_ne a (by intro heq; rw [heq, hdst_toNat] at ha; omega)

private theorem btZeroPadLoop_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21) :
    ∀ (k start : Nat) (s : MachineState),
      1 ≤ k → start + k ≤ 48 →
      s.pc = base + BitVec.ofNat 64 (4 * 138) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * start) →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * (start + k)) →
      ∃ t : MachineState,
        Steps image s (3 * k) (3 * k) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
        RegsPreserved [.x28] s t ∧
        (∀ j < k, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * (start + j))) = 0#64) ∧
        (∀ a : Word,
          (a.toNat < 0x1000 + 8 * start ∨ 0x1000 + 8 * (start + k) ≤ a.toNat) →
          t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 138)) btBlkZeroPad :=
    CodeAt.sub_off lay.hSeg3 37 3 (by rw [btSeg3_len]; omega)
  intro k
  induction k with
  | zero => intro _ _ h1; omega
  | succ k' ih =>
    intro start s _ hle hpc hx28 hx29
    have hcur_toNat : (ADDR_HBUF + BitVec.ofNat 64 (8 * start)).toNat = 0x1000 + 8 * start := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    have hobl : btSymZeroPad.res.obligs s := by
      simp only [Result.obligs, btSymZeroPad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [hcur_toNat]; simp [MEMORY_BYTES]; omega) (by rw [hcur_toNat]; omega)
    have hst : Steps image s 3 3 _ := symRun_reloc btSymZeroPad btIndepZeroPad hsub s hpc hobl
    set s1 := btSymZeroPad.res.st.toState s
      (btSymZeroPad.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 138) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved btPresZeroPad s _
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (start + 1)) := by
      simp only [s1, SymState.toState_getReg, btSymZeroPad.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      congr 2
    have hs1_zero : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * start)) = 0#64 := by
      simp [s1, btSymZeroPad.res, memEval, Addr.eval, E.eval, hx28]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (8 * start) → s1.getMem a = s.getMem a := by
      intro a hne
      apply memEval_eq_of_ne; intro kv hkv
      simp only [btSymZeroPad.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; exact hne
    have hslt : BitVec.slt (ADDR_HBUF + BitVec.ofNat 64 (8 * start) + 8#64)
        (ADDR_HBUF + BitVec.ofNat 64 (8 * (start + (k' + 1)))) = decide (k' ≠ 0) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
          show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_slt (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    cases k' with
    | zero =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 141) := by
        simp only [s1, SymState.toState_pc, btSymZeroPad.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29, hslt,
          ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 138 3
      refine ⟨s1, hst, hpc1, hregs1, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_zero
      · intro a ha; apply hs1_ne; intro heq; rw [heq, hcur_toNat] at ha; omega
    | succ k'' =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 138) := by
        simp only [s1, SymState.toState_pc, btSymZeroPad.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29, hslt]
        simp
      obtain ⟨t, hstRest, htpc, hregsRest, hzeroRest, houtRest⟩ :=
        ih (start + 1) s1 (by omega) (by omega) hpc1 hs1_x28
          (by rw [hregs1 .x29 (by decide), hx29]; congr 2; omega)
      refine ⟨t, Steps.of_eq (hst.trans hstRest) (by omega) (by omega), htpc,
        hregs1.trans hregsRest (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rw [houtRest _ (by left; rw [Nat.add_zero, hcur_toNat]; omega), Nat.add_zero, hs1_zero]
        | succ j' =>
          have h1 := hzeroRest j' (by omega)
          rwa [show start + 1 + j' = start + (j' + 1) by omega] at h1
      · intro a ha
        rw [houtRest a (by omega)]
        exact hs1_ne a (by intro heq; rw [heq, hcur_toNat] at ha; omega)

/-! ### 3.2 Leaf Hash (`idx 112..154`) and Full Leaf Spec (`idx 11..154` ↔ `leafM`) -/

private theorem btLeafHash_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer tree leaf : Nat) (endpoints : List Node)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hlen : endpoints.length = leafL isWct layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 111))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (leafL isWct layer))
    (hebuf : EbufHolds s endpoints) :
    SimRun image s
      (hQuery (if isWct then wireWctLeaf layer tree leaf endpoints
               else wireWotsLeaf layer tree leaf endpoints))
      (if isWct then 110 else 300)
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved btLoopClob s t ∧
        MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
        cost.cycles ≤ (if isWct then 370 else 1100)) := by
  set L := leafL isWct layer
  set nBlocks := if isWct then 2 else 6
  have hsubH0 : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) btBlkLeafHdr0 := CodeAt.sub_off lay.hSeg3 10 3 (by rw [btSeg3_len]; omega)
  have hsubH1 : CodeAt image (base + BitVec.ofNat 64 (4 * 114)) btBlkLeafHdr1 := CodeAt.sub_off lay.hSeg3 13 1 (by rw [btSeg3_len]; omega)
  have hsubH2 : CodeAt image (base + BitVec.ofNat 64 (4 * 115)) btBlkLeafHdr2 := CodeAt.sub_off lay.hSeg3 14 13 (by rw [btSeg3_len]; omega)
  have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 134)) btBlkLen0 := CodeAt.sub_off lay.hSeg3 33 2 (by rw [btSeg3_len]; omega)
  have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 136)) btBlkLen1 := CodeAt.sub_off lay.hSeg3 35 1 (by rw [btSeg3_len]; omega)
  have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 137)) btBlkLen2 := CodeAt.sub_off lay.hSeg3 36 1 (by rw [btSeg3_len]; omega)
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 141)) btBlkLeafCallPre := CodeAt.sub_off lay.hSeg3 40 3 (by rw [btSeg3_len]; omega)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) btBlkLeafPost := CodeAt.sub_off lay.hSeg3 44 6 (by rw [btSeg3_len]; omega)
  have hecall_code : btSeg3[43]? = some 0x00000073#32 := rfl
  -- 1. Set t1 = HBUF, t0 = kind_leaf (112..115)
  have hstep1 : ∃ (k1 : Nat) (s1 : MachineState), k1 ≤ 4 ∧ Steps image s k1 k1 s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 115) ∧
      s1.getReg .x10 = ADDR_HBUF ∧
      s1.getReg .x5 = BitVec.ofNat 64 (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) ∧
      RegsPreserved [.x5, .x10] s s1 ∧ (∀ a, s1.getMem a = s.getMem a) := by
    have hstH0 : Steps image s 3 3 _ := symRun_reloc btSymLeafHdr0 btIndepLeafHdr0 hsubH0 s hpc trivial
    set s0a := btSymLeafHdr0.res.st.toState s
      (btSymLeafHdr0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64))
    have hregs0a : RegsPreserved [.x5, .x10] s s0a := SymState.regsPreserved btPresLeafHdr0 s _
    have hmem0a : ∀ a, s0a.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilLeafHdr0 s _
    cases isWct with
    | false =>
      refine ⟨3, s0a, by omega, hstH0, ?_, by simp [s0a, btSymLeafHdr0.res, RegFile.get, E.eval, ADDR_HBUF],
        by simp [s0a, btSymLeafHdr0.res, RegFile.get, E.eval, KIND_WOTS_LEAF], hregs0a, hmem0a⟩
      simp only [s0a, SymState.toState_pc, btSymLeafHdr0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 111 4
    | true =>
      have hpc0a : s0a.pc = base + BitVec.ofNat 64 (4 * 114) := by
        simp only [s0a, SymState.toState_pc, btSymLeafHdr0.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 111 3
      have hstH1 : Steps image s0a 1 1 _ := symRun_reloc btSymLeafHdr1 btIndepLeafHdr1 hsubH1 s0a hpc0a trivial
      set s0b := btSymLeafHdr1.res.st.toState s0a
        (btSymLeafHdr1.res.pc.eval s0a + (base + BitVec.ofNat 64 (4 * 114) - 0x1000#64))
      have hregs0b : RegsPreserved [.x5] s0a s0b := SymState.regsPreserved btPresLeafHdr1 s0a _
      refine ⟨4, s0b, le_rfl, Steps.of_eq (hstH0.trans hstH1) rfl rfl, ?_,
        by rw [hregs0b .x10 (by decide)]; simp [s0a, btSymLeafHdr0.res, RegFile.get, E.eval, ADDR_HBUF],
        by simp [s0b, btSymLeafHdr1.res, RegFile.get, E.eval, KIND_WCT_LEAF],
        hregs0a.trans hregs0b (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLeafHdr1 s0a _ a).trans (hmem0a a)⟩
      simp only [s0b, SymState.toState_pc, btSymLeafHdr1.res, E.eval]
      exact bv_reloc_idx base 114 1
  obtain ⟨k1, s1, hk1, hst1, hpc1, hs1_x6, hs1_x5, hregs1, hmem1⟩ := hstep1
  -- 2. Pack header + store HBUF[0], HBUF[8] + init copy pointers (116..128)
  have hoblH2 : btSymLeafHdr2.res.obligs s1 := by
    simp [Result.obligs, btSymLeafHdr2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_x6, ADDR_HBUF]
    decide
  have hst2 : Steps image s1 13 13 _ := symRun_reloc btSymLeafHdr2 btIndepLeafHdr2 hsubH2 s1 hpc1 hoblH2
  set s2 := btSymLeafHdr2.res.st.toState s1
    (btSymLeafHdr2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 115) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5, .x7, .x28, .x29] s1 s2 := SymState.regsPreserved btPresLeafHdr2 s1 _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 128) := by
    simp only [s2, SymState.toState_pc, btSymLeafHdr2.res, E.eval]
    exact bv_reloc_idx base 115 13
  have hs2_w0 : s2.getMem ADDR_HBUF =
      packHdr0 TAG_CIRCUIT (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) layer leaf 0 0 (hiMaskOf endpoints) := by
    have hsh8  : ((8#64 : Word).toNat % 64) = 8 := rfl
    have hsh12 : ((12#64 : Word).toNat % 64) = 12 := rfl
    have hsh16 : ((16#64 : Word).toNat % 64) = 16 := rfl
    have hsh42 : ((42#64 : Word).toNat % 64) = 42 := rfl
    have hne : (ADDR_HBUF : Word) ≠ ADDR_HBUF + 8#64 := by decide
    simp only [s2, SymState.toState_getMem, btSymLeafHdr2.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1_x6, hs1_x5, hregs1 .x9 (by decide), hregs1 .x22 (by decide), hregs1 .x25 (by decide),
      hs1, hs6, hs9, hsh8, hsh12, hsh16, hsh42, hne, ↓reduceIte]
    have hhm_lt : hiMaskOf endpoints < 2 ^ 22 := by
      have h1 := hiMaskOf_lt endpoints
      have h2 : 2 ^ endpoints.length ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide)
        (by rw [hlen]; have := leafL_le21 isWct layer; omega)
      omega
    exact packHdr0_leaf_or isWct layer leaf (hiMaskOf endpoints) hl hlf hhm_lt
  have hs2_w1 : s2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp [s2, btSymLeafHdr2.res, memEval, Addr.eval, E.eval, hs1_x6, hregs1 .x18 (by decide), hs2]
  have hmem2_out : MemEqOutside [(0x1000, 0x1010)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h1 := ha (0x1000, 0x1010) (by simp)
    simp only [btSymLeafHdr2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, hs1_x6, ADDR_HBUF]; intro heq; rw [heq] at h1; simp at h1)
  -- 3. Copy loop (2*L doublewords from EBUF to HBUF+16)
  have hsh4 : ((4#64 : Word).toNat % 64) = 4 := rfl
  obtain ⟨s3, hst3, hpc3, hs3_x28, hregs3, hcopy3, hout3⟩ :=
    btCopyLoop_spec lay (2 * L) 0 s2
      (by have := leafL_pos isWct layer; omega) (by have := leafL_le21 isWct layer; omega) hpc2
      (by simp [s2, btSymLeafHdr2.res, RegFile.get, E.eval, ADDR_EBUF])
      (by simp only [s2, SymState.toState_getReg, btSymLeafHdr2.res, RegFile.get, E.eval, BinOp.eval, hs1_x6])
      (by simp only [s2, SymState.toState_getReg, btSymLeafHdr2.res, RegFile.get, E.eval, BinOp.eval,
            hregs1 .x26 (by decide), hs10, hsh4, bv_ofNat_shl]
          congr 1; omega)
  -- 4. Set a1 = 64 * nBlocks, t4 = HBUF + a1 (135..138)
  have hregs12 : RegsPreserved [.x5, .x10, .x7, .x28, .x29] s s2 :=
    hregs1.trans hregs2 (by decide) (by decide)
  have hregs13 : RegsPreserved [.x5, .x10, .x7, .x28, .x29, .x30] s s3 :=
    hregs12.trans hregs3 (by decide) (by decide)
  have hstep4 : ∃ (k4 : Nat) (s4 : MachineState), k4 ≤ 4 ∧ Steps image s3 k4 k4 s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 138) ∧
      s4.getReg .x11 = BitVec.ofNat 64 (64 * nBlocks) ∧
      s4.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * (8 * nBlocks)) ∧
      RegsPreserved [.x11, .x29] s3 s4 ∧ (∀ a, s4.getMem a = s3.getMem a) := by
    have hstL0 : Steps image s3 2 2 _ := symRun_reloc btSymLen0 btIndepLen0 hsubL0 s3 hpc3 trivial
    set s3a := btSymLen0.res.st.toState s3
      (btSymLen0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 134) - 0x1000#64))
    have hregs3a : RegsPreserved [.x11] s3 s3a := SymState.regsPreserved btPresLen0 s3 _
    have hmem3a : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil btMemNilLen0 s3 _
    have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0) := by
      rw [hregs13 .x8 (by decide), hs0]
    have hs3_x6 : s3.getReg .x10 = ADDR_HBUF := by
      rw [hregs3 .x10 (by decide), hregs2 .x10 (by decide), hs1_x6]
    cases isWct with
    | false =>
      have hpc3a : s3a.pc = base + BitVec.ofNat 64 (4 * 137) := by
        simp only [s3a, SymState.toState_pc, btSymLen0.res, E.eval, CmpOp.eval, hs3_s0]
        exact bv_reloc_idx base 134 3
      have hstL2 : Steps image s3a 1 1 _ := symRun_reloc btSymLen2 btIndepLen2 hsubL2 s3a hpc3a trivial
      set s3b := btSymLen2.res.st.toState s3a
        (btSymLen2.res.pc.eval s3a + (base + BitVec.ofNat 64 (4 * 137) - 0x1000#64))
      have hregs3b : RegsPreserved [.x29] s3a s3b := SymState.regsPreserved btPresLen2 s3a _
      refine ⟨3, s3b, by omega, Steps.of_eq (hstL0.trans hstL2) rfl rfl, ?_,
        by rw [hregs3b .x11 (by decide)]; simp [s3a, btSymLen0.res, RegFile.get, E.eval, nBlocks],
        by simp [s3b, btSymLen2.res, RegFile.get, E.eval, BinOp.eval, hs3_x6,
                 s3a, btSymLen0.res, nBlocks],
        hregs3a.trans hregs3b (by decide) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLen2 s3a _ a).trans (hmem3a a)⟩
      simp only [s3b, SymState.toState_pc, btSymLen2.res, E.eval]
      exact bv_reloc_idx base 137 1
    | true =>
      have hpc3a : s3a.pc = base + BitVec.ofNat 64 (4 * 136) := by
        simp only [s3a, SymState.toState_pc, btSymLen0.res, E.eval, CmpOp.eval, hs3_s0]
        exact bv_reloc_idx base 134 2
      have hstL1 : Steps image s3a 1 1 _ := symRun_reloc btSymLen1 btIndepLen1 hsubL1 s3a hpc3a trivial
      set s3b := btSymLen1.res.st.toState s3a
        (btSymLen1.res.pc.eval s3a + (base + BitVec.ofNat 64 (4 * 136) - 0x1000#64))
      have hregs3b : RegsPreserved [.x11] s3a s3b := SymState.regsPreserved btPresLen1 s3a _
      have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilLen1 s3a _ a).trans (hmem3a a)
      have hpc3b : s3b.pc = base + BitVec.ofNat 64 (4 * 137) := by
        simp only [s3b, SymState.toState_pc, btSymLen1.res, E.eval]
        exact bv_reloc_idx base 136 1
      have hstL2 : Steps image s3b 1 1 _ := symRun_reloc btSymLen2 btIndepLen2 hsubL2 s3b hpc3b trivial
      set s3c := btSymLen2.res.st.toState s3b
        (btSymLen2.res.pc.eval s3b + (base + BitVec.ofNat 64 (4 * 137) - 0x1000#64))
      have hregs3c : RegsPreserved [.x29] s3b s3c := SymState.regsPreserved btPresLen2 s3b _
      have hregs3ab : RegsPreserved [.x11] s3 s3b := hregs3a.trans hregs3b (fun _ h => h) (fun _ h => h)
      have hs3b_x11 : s3b.getReg .x11 = BitVec.ofNat 64 (64 * nBlocks) := by
        simp [s3b, btSymLen1.res, RegFile.get, E.eval, nBlocks]
      refine ⟨4, s3c, le_rfl, Steps.of_eq ((hstL0.trans hstL1).trans hstL2) rfl rfl, ?_,
        by rw [hregs3c .x11 (by decide), hs3b_x11],
        by simp only [s3c, SymState.toState_getReg, btSymLen2.res, RegFile.get, E.eval, BinOp.eval,
             hregs3ab .x10 (by decide), hs3_x6, hs3b_x11]
           rfl,
        hregs3ab.trans hregs3c (by decide) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLen2 s3b _ a).trans (hmem3b a)⟩
      simp only [s3c, SymState.toState_pc, btSymLen2.res, E.eval]
      exact bv_reloc_idx base 137 1
  obtain ⟨k4, s4, hk4, hst4, hpc4, hs4_x11, hs4_x29, hregs4, hmem4⟩ := hstep4
  -- 5. Zero-pad loop (from word 2 + 2*L to word 8*nBlocks)
  set zpStart := 2 + 2 * L
  set zpCount := 8 * nBlocks - zpStart
  have hzp_eq : zpStart + zpCount = 8 * nBlocks := by
    cases isWct <;> simp only [zpStart, zpCount, nBlocks, L, leafL, htL, WCT_LC] <;> (try split_ifs) <;> omega
  obtain ⟨s5, hst5, hpc5, hregs5, hzero5, hout5⟩ :=
    btZeroPadLoop_spec lay zpCount zpStart s4
      (by cases isWct <;> simp only [zpStart, zpCount, nBlocks, L, leafL, htL, WCT_LC] <;> (try split_ifs) <;> omega)
      (by cases isWct <;> simp only [zpStart, zpCount, nBlocks, L, leafL, htL, WCT_LC] <;> (try split_ifs) <;> omega) hpc4
      (by rw [hregs4 .x28 (by decide), hs3_x28]; congr 2; omega)
      (by rw [hs4_x29]; congr 2; omega)
  -- 6. Pre-ecall setup (142..145)
  have hst6 : Steps image s5 3 3 _ := symRun_reloc btSymLeafCallPre btIndepLeafCallPre hsubPre s5 hpc5 trivial
  set s6 := btSymLeafCallPre.res.st.toState s5
    (btSymLeafCallPre.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
  have hregs6 : RegsPreserved [.x5, .x10, .x12] s5 s6 := SymState.regsPreserved btPresLeafCallPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil btMemNilLeafCallPre s5 _
  have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 144) := by
    simp only [s6, SymState.toState_pc, btSymLeafCallPre.res, E.eval]
    exact bv_reloc_idx base 141 3
  have hs5_x6 : s5.getReg .x10 = ADDR_HBUF := by
    rw [hregs5 .x10 (by decide), hregs4 .x10 (by decide), hregs3 .x10 (by decide), hregs2 .x10 (by decide), hs1_x6]
  have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, btSymLeafCallPre.res, RegFile.get, E.eval]
  have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, btSymLeafCallPre.res, RegFile.get, E.eval, hs5_x6]
  have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * nBlocks) := by
    rw [hregs6 .x11 (by decide), hregs5 .x11 (by decide), hs4_x11]
  have hs6_x12 : s6.getReg .x12 = ADDR_HOUT := by simp [s6, btSymLeafCallPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem_s6_out : MemEqOutside [(0x1000, 0x1180)] s s6 := by
    intro a ha
    have h1 := ha (0x1000, 0x1180) (by simp)
    have hnb_le : nBlocks ≤ 6 := by cases isWct <;> decide
    have hL_le : L ≤ 21 := leafL_le21 isWct layer
    rw [hmem6 a, hout5 a (by omega), hmem4 a, hout3 a (by omega),
      hmem2_out a (by intro r hr; simp at hr; subst hr; omega), hmem1 a]
  -- 7. Verify hashInput s6 = wireWctLeaf / wireWotsLeaf
  have hfEcall : fetch image s6 = some (.base .ECALL) := by
    have hpc_off : s6.pc = (base + BitVec.ofNat 64 (4 * 101)) + BitVec.ofNat 64 (4 * 43) := by
      rw [hpc6, BitVec.add_assoc, bv_ofNat_add]
    rw [CodeAt.fetch_at lay.hSeg3 43 _ hecall_code s6 hpc_off, decode_ecall]
  have hvalid : hashArgumentsValid s6 = true :=
    hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT nBlocks hs6_x10 hs6_x11 hs6_x12
      (by cases isWct <;> decide) (by decide) (by cases isWct <;> decide) (by decide) (by decide)
  have hquery : hashInput s6 =
      (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints) := by
    have hnb_le : nBlocks ≤ 6 := by cases isWct <;> decide
    have hL_le : L ≤ 21 := leafL_le21 isWct layer
    rw [hashInput_eq_mkQuery s6 ADDR_HBUF nBlocks (by cases isWct <;> decide) hs6_x10 hs6_x11
      (by decide) (by cases isWct <;> decide)]
    have hEqQ : (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints) =
        wireCircuit nBlocks (by cases isWct <;> decide)
          (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) layer tree leaf 0 0 endpoints := by
      cases isWct <;> rfl
    rw [hEqQ]; unfold wireCircuit
    apply mkQuery_congr; intro j hj
    have ha_toNat : (ADDR_HBUF + BitVec.ofNat 64 (8 * j)).toNat = 0x1000 + 8 * j := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    rw [hmem6]
    by_cases hj0 : j = 0
    · subst hj0
      rw [hout5 _ (by left; rw [ha_toNat]; simp [zpStart]), hmem4,
        hout3 _ (by left; rw [ha_toNat]; omega)]
      simpa using hs2_w0
    · by_cases hj1 : j = 1
      · subst hj1
        rw [hout5 _ (by left; rw [ha_toNat]; simp [zpStart]; omega), hmem4,
          hout3 _ (by left; rw [ha_toNat]; omega)]
        simpa [hj0] using hs2_w1
      · simp only [hj0, hj1, ↓reduceIte]
        by_cases hjlt : j < zpStart
        · rw [hout5 _ (by left; rw [ha_toNat]; omega), hmem4]
          have hcp := hcopy3 (j - 2) (by omega)
          rw [show 16 + 8 * (0 + (j - 2)) = 8 * j by omega, Nat.zero_add] at hcp
          rw [hcp]
          have hmem2_ebuf : s2.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (j - 2))) =
              s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (j - 2))) := by
            rw [hmem2_out _ (by intro r hr; simp at hr; subst hr; right
                                rw [show ADDR_EBUF = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
                                    bv_ofNat_toNat_of_lt (by omega)]; omega), hmem1]
          rw [hmem2_ebuf]
          set pIdx := (j - 2) / 2
          have hp_lt : pIdx < endpoints.length := by rw [hlen]; omega
          unfold nodesPayloadWord
          rw [List.getElem?_eq_getElem hp_lt]
          obtain ⟨he0, he1⟩ := hebuf pIdx hp_lt
          by_cases hpar : (j - 2) % 2 = 0
          · simp only [hpar, ↓reduceIte]
            rwa [show 8 * (j - 2) = 16 * pIdx by omega]
          · simp only [hpar, ↓reduceIte]
            rwa [show 8 * (j - 2) = 16 * pIdx + 8 by omega]
        · have hzp := hzero5 (j - zpStart) (by omega)
          rw [show zpStart + (j - zpStart) = j by omega] at hzp
          rw [hzp]
          unfold nodesPayloadWord
          rw [List.getElem?_eq_none (by rw [hlen]; omega)]
          rfl
  -- 8. Combine pre-steps + ecall + post-load (147..154)
  have hPreSteps : Steps image s (k1 + 13 + 6 * (2 * L) + k4 + 3 * zpCount + 3)
      (k1 + 13 + 6 * (2 * L) + k4 + 3 * zpCount + 3) s6 :=
    Steps.of_eq (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6) (by omega) (by omega)
  have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs6_x5 hvalid hquery)
  have hregs_s6 : RegsPreserved btLoopClob s s6 :=
    ((hregs13.trans hregs4 (by decide) (by decide)).trans hregs5 (fun _ h => h) (by decide)).trans
      hregs6 (fun _ h => h) (by decide)
  rw [← bind_pure (hQuery (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 6)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved btLoopClob s t ∧
      MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨6, 6, 0, 0⟩)
    hPreHash (fun s7 ans _ ⟨_, ⟨hs7_eq, _⟩, _, _⟩ _ => by
      subst hs7_eq
      have hpc7 : (writeHash s6 ans).pc = base + BitVec.ofNat 64 (4 * 145) := by
        rw [writeHash_pc, hpc6, BitVec.add_assoc]; rfl
      have hF12 : (writeHash s6 ans).getReg .x12 = 0x1200#64 := by rw [writeHash_getReg, hs6_x12]; rfl
      have hstPost : Steps image (writeHash s6 ans) 6 6 _ :=
        symRun_reloc btSymLeafPost btIndepLeafPost hsubPost (writeHash s6 ans) hpc7 (by simp [Result.obligs, btSymLeafPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hF12]; decide)
      set s8 := btSymLeafPost.res.st.toState (writeHash s6 ans)
        (btSymLeafPost.res.pc.eval (writeHash s6 ans) + (base + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
      have hwWords := writeHash_getMem_words s6 ans
      rw [hs6_x12] at hwWords
      have hregs8 : RegsPreserved [.x7, .x14, .x15, .x16, .x24, .x25] (writeHash s6 ans) s8 :=
        SymState.regsPreserved btPresLeafPost _ _
      have hmem8 : ∀ a, s8.getMem a = (writeHash s6 ans).getMem a :=
        SymState.memEq_of_nil btMemNilLeafPost _ _
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_,
        (hregs_s6.trans (writeHash_regsPreserved [] s6 ans) (fun _ h => h) (by simp)).trans
          hregs8 (fun _ h => h) (by decide),
        ?_, rfl⟩
      · simp only [s8, SymState.toState_pc, btSymLeafPost.res, E.eval]
        exact bv_reloc_idx base 145 6
      · simp only [s8, SymState.toState_getReg, btSymLeafPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwWords.1, nodeLo0_ansNode]
      · simp only [s8, SymState.toState_getReg, btSymLeafPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hwWords.2.1, nodeLo1_ansNode]
      · simp only [s8, SymState.toState_getReg, btSymLeafPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 from rfl, hwWords.2.2.1, nodeHiBit_ansNode_and1]
      · simp [s8, btSymLeafPost.res, RegFile.get, E.eval]
      · simp [s8, btSymLeafPost.res, RegFile.get, E.eval, hregs_s6 .x22 (by decide), hs6]
      · intro a ha
        have h1 := ha (0x1000, 0x1180) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem8 a, writeHash_getMem_ne s6 ans a
          (by rw [hs6_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs6_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs6_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs6_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmem_s6_out a (by intro r hr; simp at hr; subst hr; exact h1)])).conseq
    (m₂ := if isWct then 110 else 300)
    (by cases isWct <;> simp only [L, leafL, htL, WCT_LC, zpCount, zpStart, nBlocks] at * <;> (try split_ifs at *) <;> omega) ?_
  rintro t ans cost ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, htpc, ht14, ht15, ht16, ht24, ht25, hregs, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hmem, ?_⟩
  simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]
  cases isWct <;> simp [L, leafL, htL, WCT_LC, zpCount, zpStart, nBlocks] at * <;> (try split_ifs at *) <;> omega

/-- Per-leaf step and cycle bounds exported to subtree induction. -/
def leafMaxSteps (isWct : Bool) : Nat := if isWct then 4200 else 28300
def leafMaxCycles (isWct : Bool) : Nat := if isWct then 29000 else 214000

private theorem btLeafInit0_step {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0)) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if isWct then 15 else 16)) ∧
      t.getReg .x24 = 0#64 ∧ t.getReg .x25 = 0#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 (btHtL v21) ∧
      RegsPreserved [.x24, .x25, .x26] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  cases v21 with
  | false =>
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) btBlkLeafInit0 :=
      lay.seg0_subv 11 4 (by decide) (by decide)
    have hst : Steps image s 4 4 _ := symRun_reloc btSymLeafInit0 btIndepLeafInit0 hsub s hpc trivial
    set t := btSymLeafInit0.res.st.toState s
      (btSymLeafInit0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    refine ⟨t, hst, ?_, by simp [t, btSymLeafInit0.res, RegFile.get, E.eval],
      by simp [t, btSymLeafInit0.res, RegFile.get, E.eval],
      by simp [t, btSymLeafInit0.res, RegFile.get, E.eval, btHtL],
      SymState.regsPreserved btPresLeafInit0 s _, SymState.memEq_of_nil btMemNilLeafInit0 s _⟩
    cases isWct
    · simp only [t, SymState.toState_pc, btSymLeafInit0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 11 5
    · simp only [t, SymState.toState_pc, btSymLeafInit0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 11 4
  | true =>
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) btBlkLeafInit0_21 :=
      lay.seg0_subv 11 4 (by decide) (by decide)
    have hst : Steps image s 4 4 _ := symRun_reloc btSymLeafInit0_21 btIndepLeafInit0_21 hsub s hpc trivial
    set t := btSymLeafInit0_21.res.st.toState s
      (btSymLeafInit0_21.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    refine ⟨t, hst, ?_, by simp [t, btSymLeafInit0_21.res, RegFile.get, E.eval],
      by simp [t, btSymLeafInit0_21.res, RegFile.get, E.eval],
      by simp [t, btSymLeafInit0_21.res, RegFile.get, E.eval, btHtL],
      SymState.regsPreserved btPresLeafInit0_21 s _, SymState.memEq_of_nil btMemNilLeafInit0_21 s _⟩
    cases isWct
    · simp only [t, SymState.toState_pc, btSymLeafInit0_21.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 11 5
    · simp only [t, SymState.toState_pc, btSymLeafInit0_21.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 11 4

private theorem btLeaf_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf sigBase : Nat)
    (sv : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase sv)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hlf : leaf < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          (∀ ci < leafL isWct layer, vf ci ≤ leafMaxStep isWct layer) ∧
          (∀ ci < leafL isWct layer,
            (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
          sigBase + leafL isWct layer ≤ TOTAL_NODES ∧
          SigHiZero s sigBase (sigBase + leafL isWct layer)) :
    SimRun image s (leafM isWct skSeed layer tree leaf sv) (leafMaxSteps isWct)
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        t.getReg .x26 = BitVec.ofNat 64 (leafL isWct layer) ∧
        (match sv with
          | none =>
              res.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside (btInnerMem 0) s t
          | some _ =>
              res.2.length = leafL isWct layer ∧
              SavedHolds t sigBase res.2 ∧
              SigRegionPreserved sigBase (sigBase + leafL isWct layer) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem 0) s t) ∧
        RegsPreserved btLeafClob s t ∧
        cost.cycles ≤ leafMaxCycles isWct) := by
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  set numPairs := (L + 1) / 2
  have hsubI1 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) btBlkLeafInit1 := lay.seg0_sub 15 1 (by decide) (by decide)
  -- 1. Init s8 = 0, s9 = 0, s10 = L (idx 11..15)
  have hInit : ∃ (ki : Nat) (s1 : MachineState), ki ≤ 5 ∧ Steps image s ki ki s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 16) ∧
      s1.getReg .x24 = 0#64 ∧ s1.getReg .x25 = 0#64 ∧ s1.getReg .x26 = BitVec.ofNat 64 L ∧
      RegsPreserved [.x24, .x25, .x26] s s1 ∧ (∀ a, s1.getMem a = s.getMem a) := by
    obtain ⟨s0a, hst0, hpc0a, hs0a_24, hs0a_25, hs0a_26, hregs0a, hmem0a⟩ :=
      btLeafInit0_step lay isWct s hpc hs0
    cases isWct with
    | false =>
      refine ⟨4, s0a, by omega, hst0, hpc0a, hs0a_24, hs0a_25,
        by rw [show L = btHtL v21 from leafL_variant hv]; exact hs0a_26, hregs0a, hmem0a⟩
    | true =>
      have hst1 : Steps image s0a 1 1 _ := symRun_reloc btSymLeafInit1 btIndepLeafInit1 hsubI1 s0a hpc0a trivial
      set s0b := btSymLeafInit1.res.st.toState s0a
        (btSymLeafInit1.res.pc.eval s0a + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
      have hregs0b : RegsPreserved [.x26] s0a s0b := SymState.regsPreserved btPresLeafInit1 s0a _
      refine ⟨5, s0b, le_rfl, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_,
        by rw [hregs0b .x24 (by decide), hs0a_24],
        by rw [hregs0b .x25 (by decide), hs0a_25],
        by simp [s0b, btSymLeafInit1.res, RegFile.get, E.eval, L, leafL, WCT_LC],
        hregs0a.trans hregs0b (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLeafInit1 s0a _ a).trans (hmem0a a)⟩
      simp only [s0b, SymState.toState_pc, btSymLeafInit1.res, E.eval]
      exact bv_reloc_idx base 15 1
  obtain ⟨ki, s1, hki, hstI, hpc1, hs1_24, hs1_25, hs1_26, hregs1, hmem1⟩ := hInit
  -- 2. Run goPairs 0 numPairs [] []
  unfold leafM
  dsimp only
  have hL_pos : 1 ≤ L := leafL_pos isWct layer
  have hgp := btGoPairs_spec lay isWct skSeed layer tree leaf sigBase sv hWriter hv hl hlf numPairs 0 [] [] s1
    (by omega) (by omega) (by intro _; omega)
    (by have hne : numPairs ≠ 0 := by omega
        simp [hne])
    (by have hne : numPairs ≠ 0 := by omega
        rw [if_neg hne]; exact hpc1)
    (by rw [hregs1 .x8 (by decide), hs0]) (by rw [hregs1 .x9 (by decide), hs1])
    (by rw [hregs1 .x18 (by decide), hs2]) (by rw [hregs1 .x21 (by decide), hs5])
    (by rw [hregs1 .x22 (by decide), hs6])
    (fun _ => hs1_24)
    (by simpa [hiMaskOf] using hs1_25) hs1_26
    (by rw [hmem1]; exact hsk0) (by rw [hmem1]; exact hsk1)
    (fun i hi => by simp at hi)
    (by cases sv with
        | none => exact ⟨by rw [hregs1 .x20 (by decide)]; exact hsv, rfl⟩
        | some vf =>
          rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, hhz⟩
          have hne : numPairs ≠ 0 := by omega
          refine ⟨by rw [hregs1 .x20 (by decide), hs4], hvf_le,
            fun ci hci => by unfold MachineState.getByte; rw [hmem1]; exact hdig ci hci,
            hsig_le, by simp [hne], fun i hi => by simp at hi,
            fun idx h1 h2 => by
              simp only [hne, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h1
              unfold MachineState.getByte; rw [hmem1]; exact hhz idx h1 h2⟩)
  have hStep12 := SimRun.steps_then hstI hgp
  -- 3. Bind goPairs -> leaf hash -> pure (ansNode leafAns, saved)
  have hFull := SimRun.bind
    (ideal₂ := fun p => do
      let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf p.1
                            else wireWotsLeaf layer tree leaf p.1)
      pure (ansNode leafAns, p.2))
    (m₂ := if isWct then 110 else 300)
    (P₂ := fun _ _ _ t res c₂ =>
      t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      t.getReg .x26 = BitVec.ofNat 64 L ∧
      (match sv with
        | none =>
            res.2 = [] ∧
            SigRegionPreserved sigBase sigBase s t ∧
            MemAlignedEqOutside (btInnerMem 0) s t
        | some _ =>
            res.2.length = L ∧
            SavedHolds t sigBase res.2 ∧
            SigRegionPreserved sigBase (sigBase + L) s t ∧
            MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem 0) s t) ∧
      RegsPreserved btLeafClob s t ∧
      c₂.cycles ≤ (if isWct then 370 else 1100))
    hStep12 (fun u p _ ⟨_, ⟨hupc, hplen1, hu25, hebuf_u, husv, hregs_gp, _⟩, _, _⟩ _ => by
      have hregs_su : RegsPreserved btLeafClob s u :=
        hregs1.trans hregs_gp (by decide) (by decide)
      have hLH := btLeafHash_spec lay isWct layer tree leaf p.1 hl hlf hplen1 u hupc
        (by rw [hregs_su .x8 (by decide), hs0]) (by rw [hregs_su .x9 (by decide), hs1])
        (by rw [hregs_su .x18 (by decide), hs2]) (by rw [hregs_su .x22 (by decide), hs6])
        hu25 (by rw [hregs_gp .x26 (by decide), hs1_26]) hebuf_u
      have hLHMap := SimRun.map (fun a => (ansNode a, p.2)) hLH
      rw [show (do let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf p.1 else wireWotsLeaf layer tree leaf p.1)
                   pure (ansNode leafAns, p.2)) =
          (fun a => (ansNode a, p.2)) <$> hQuery (if isWct then wireWctLeaf layer tree leaf p.1 else wireWotsLeaf layer tree leaf p.1) by
        rw [map_eq_pure_bind]]
      refine hLHMap.conseq le_rfl ?_
      rintro t res c₂ ⟨ans, ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs_lh, hmem_lh, hcyc_lh⟩, rfl⟩ _
      have hsig_lh_empty : SigRegionPreserved 0 0 u t :=
        SigRegionPreserved.of_memEqOutside hmem_lh (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
      refine ⟨htpc, ht14, ht15, ht16, ht24, ht25,
        by rw [hregs_lh .x26 (by decide), hregs_gp .x26 (by decide), hs1_26],
        ?_, hregs_su.trans hregs_lh (fun _ h => h) (by decide), hcyc_lh⟩
      cases sv with
      | none =>
        rcases husv with ⟨hp2, hsr_gp, hma_gp⟩
        have hsr_su : SigRegionPreserved sigBase sigBase s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr_gp
        have hsr_ut : SigRegionPreserved sigBase sigBase u t :=
          hsig_lh_empty.mono (fun _ h1 h2 => by omega)
        have hma_su : MemAlignedEqOutside (btInnerMem 0) s u :=
          (MemAlignedEqOutside.of_all hmem1).trans
            (hma_gp.mono_ranges (fun r hr a ha => by
              simp [btGoPairsMemNoSig] at hr; rcases hr with rfl | rfl | rfl
              · have := ha (0x1000, 0x1180) (by simp [btInnerMem]); omega
              · exact ha (0x1200, 0x1220) (by simp [btInnerMem])
              · exact ha (0x1A00, 0x1C10) (by simp [btInnerMem])))
        have hma_ut : MemAlignedEqOutside (btInnerMem 0) u t :=
          (MemAlignedEqOutside.of_memEqOutside hmem_lh).mono_ranges (fun r hr a ha => by
            simp at hr; rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1180) (by simp [btInnerMem])
            · exact ha (0x1200, 0x1220) (by simp [btInnerMem]))
        exact ⟨hp2, hsr_su.trans hsr_ut, hma_su.trans hma_ut⟩
      | some vf =>
        rcases hsv with ⟨_, _, _, hsig_le, _⟩
        rcases husv with ⟨hp2_len, hsh_u, hsr_gp, hma_gp⟩
        have hsr_su : SigRegionPreserved sigBase (sigBase + L) s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr_gp
        have hsr_ut : SigRegionPreserved sigBase (sigBase + L) u t :=
          hsig_lh_empty.mono (fun _ h1 h2 => by omega)
        have hma_su : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem 0) s u :=
          (MemAlignedEqOutside.of_all hmem1).trans
            (hma_gp.mono_ranges (fun r hr a ha => by
              simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl
              · exact ha (0x0060, 0x0E50) (by simp [btInnerMem])
              · have := ha (0x1000, 0x1180) (by simp [btInnerMem]); omega
              · exact ha (0x1200, 0x1220) (by simp [btInnerMem])
              · exact ha (0x1A00, 0x1C10) (by simp [btInnerMem])))
        have hma_ut : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem 0) u t :=
          (MemAlignedEqOutside.of_memEqOutside hmem_lh).mono_ranges (fun r hr a ha => by
            simp at hr; rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1180) (by simp [btInnerMem])
            · exact ha (0x1200, 0x1220) (by simp [btInnerMem]))
        exact ⟨hp2_len, fun i hi => hsig_lh_empty.preserves_sigNodeAt
          (by dsimp only at hi; have hiL : i < L := by change p.2.length = L at hp2_len; omega
              omega) (by omega) (hsh_u i hi),
          hsr_su.trans hsr_ut, hma_su.trans hma_ut⟩)
  refine hFull.conseq (m₂ := leafMaxSteps isWct)
    (by cases isWct <;>
        simp [leafMaxSteps, numPairs, L, leafL, leafMaxStep, htL, htW, WCT_LC, WCT_WC] at * <;>
        (try split_ifs at *) <;> omega) ?_
  rintro t res cost ⟨u, p, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, ht26, by cases sv <;> exact htsig, hregs, ?_⟩
  simp only [ExecCost.add]
  cases isWct <;>
    simp [leafMaxCycles, numPairs, L, leafL, leafMaxStep, htL, htW, WCT_LC, WCT_WC] at hcyc1 hcyc2 ⊢ <;>
    (try split_ifs at hcyc1 ⊢) <;> omega

/-! ============================================================================
    SECTION 4: Climb Loop (`idx 155..229`), Subtree Induction (`treehashM`), and `buildTree_spec`
    ============================================================================ -/

/-! ### 4.1 Extra Bit-Vector Helpers for Climb & Stack Frame -/

private theorem bv_ofNat_ushiftRight {n k : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn,
    Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n _) hn)]

private theorem bv_ofNat_one_shl {h : Nat} :
    (1#64 <<< h) = BitVec.ofNat 64 (2 ^ h) := by
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_shl, Nat.one_mul]

private theorem nat_testBit_one_of_pos {i : Nat} (hi : 1 ≤ i) : Nat.testBit 1 i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi; omega)]
  rfl

private theorem bv_ofNat_and_one_even (b : Nat) :
    (BitVec.ofNat 64 (2 * b) &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0; simp [Nat.testBit_zero]
  · simp [nat_testBit_one_of_pos (by omega : 1 ≤ i)]

private theorem bv_ofNat_and_one_odd (b : Nat) :
    (BitVec.ofNat 64 (2 * b + 1) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0; simp [Nat.testBit_zero]
  · simp [nat_testBit_one_of_pos (by omega : 1 ≤ i)]

private theorem bv_add_neg64 {w : Word} (h : 64 ≤ w.toNat) :
    w + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (w.toNat - 64) := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  have hc : (0xffffffffffffffc0#64 : Word).toNat = 18446744073709551552 := rfl
  rw [BitVec.toNat_add, hc, bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem bv_neg64_add64 (w : Word) :
    (w + 0xffffffffffffffc0#64) + 64#64 = w := by
  rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 64#64 = 0#64 by decide, BitVec.add_zero]

/-! ### 4.2 Auth-Path Sibling Check (`idx 155..162` → `163`) -/

private theorem btClimbAuth_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (height lvl nodeIdx sigBase L : Nat) (cur : Node) (targetLeaf : Option Nat) (hWriter : WriterFor image wsnBase targetLeaf)
    (hh : height ≤ 12) (hlvl : lvl ≤ height) (hni : nodeIdx < 4096) (_hL : L ≤ 21)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 151))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 lvl)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nodeIdx)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = nodeLo0 cur)
    (ha5 : s.getReg .x15 = nodeLo1 cur)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (htgt : match targetLeaf with
      | none => s.getReg .x20 = 0xffffffffffffffff#64
      | some tl =>
          tl < 2 ^ height ∧
          s.getReg .x20 = BitVec.ofNat 64 tl ∧
          sigBase + L + height ≤ TOTAL_NODES ∧
          (lvl < height → nodeIdx = (tl / 2 ^ lvl) ^^^ 1 →
            SigHiZero s (sigBase + L + lvl) (sigBase + L + lvl + 1))) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 25 ∧
      Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28] s t ∧
      (match targetLeaf with
        | none => ∀ a, t.getMem a = s.getMem a
        | some tl =>
            if lvl < height ∧ nodeIdx = (tl / 2 ^ lvl) ^^^ 1 then
              SigNodeAt t (sigBase + L + lvl) cur ∧
              SigRegionPreserved (sigBase + L + lvl) (sigBase + L + lvl + 1) s t ∧
              MemAlignedEqOutside [(0x0060, 0x0E50)] s t
            else
              ∀ a, t.getMem a = s.getMem a) := by
  have hsubA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) btBlkClimbAuth0 :=
    CodeAt.sub_off lay.hSeg3 50 1 (by rw [btSeg3_len]; omega)
  have hsubA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 152)) btBlkClimbAuth1 :=
    CodeAt.sub_off lay.hSeg3 51 1 (by rw [btSeg3_len]; omega)
  have hsubA2 : CodeAt image (base + BitVec.ofNat 64 (4 * 153)) btBlkClimbAuth2 :=
    CodeAt.sub_off lay.hSeg3 52 3 (by rw [btSeg3_len]; omega)
  have hsubAS : CodeAt image (base + BitVec.ofNat 64 (4 * 156)) btBlkClimbAuthSave :=
    CodeAt.sub_off lay.hSeg3 55 2 (by rw [btSeg3_len]; omega)
  have hst0 : Steps image s 1 1 _ := symRun_reloc btSymClimbAuth0 btIndepClimbAuth0 hsubA0 s hpc trivial
  set s1 := btSymClimbAuth0.res.st.toState s
    (btSymClimbAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 151) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresClimbAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilClimbAuth0 s _
  cases targetLeaf with
  | none =>
    refine ⟨1, s1, by omega, hst0, ?_, hregs1.mono (by decide), hmem1⟩
    simp only [s1, SymState.toState_pc, btSymClimbAuth0.res, E.eval, CmpOp.eval, htgt]
    exact bv_reloc_idx base 151 8
  | some tl =>
    rcases htgt with ⟨htl_lt, hs4, hsig_le, hhz⟩
    have hpow12 : 2 ^ height ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hh
    have hslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]
      rfl
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 152) := by
      simp only [s1, SymState.toState_pc, btSymClimbAuth0.res, E.eval, CmpOp.eval, hs4, hslt0,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 151 1
    have hst1 : Steps image s1 1 1 _ := symRun_reloc btSymClimbAuth1 btIndepClimbAuth1 hsubA1 s1 hpc1 trivial
    set s2 := btSymClimbAuth1.res.st.toState s1
      (btSymClimbAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 152) - 0x1000#64))
    have hregs2 : RegsPreserved [] s1 s2 := SymState.regsPreserved btPresClimbAuth1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilClimbAuth1 s1 _ a).trans (hmem1 a)
    have hregs12 : RegsPreserved [] s s2 := hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)
    have hslt1 : BitVec.slt (BitVec.ofNat 64 lvl) (BitVec.ofNat 64 height) = decide (lvl < height) :=
      bv_ofNat_slt (by omega) (by omega)
    by_cases hlt : lvl < height
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 153) := by
        simp only [s2, SymState.toState_pc, btSymClimbAuth1.res, E.eval, CmpOp.eval,
          hregs1 .x24 (by simp), hregs1 .x19 (by simp), hs8, hs3, hslt1, hlt, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 152 1
      have hst2 : Steps image s2 3 3 _ := symRun_reloc btSymClimbAuth2 btIndepClimbAuth2 hsubA2 s2 hpc2 trivial
      set s3 := btSymClimbAuth2.res.st.toState s2
        (btSymClimbAuth2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 153) - 0x1000#64))
      have hregs3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved btPresClimbAuth2 s2 _
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilClimbAuth2 s2 _ a).trans (hmem2 a)
      have hregs13 : RegsPreserved [.x5] s s3 := hregs12.trans hregs3 (by simp) (fun _ h => h)
      have hsh_eq : (BitVec.ofNat 64 tl >>> ((BitVec.ofNat 64 lvl).toNat % 64)) ^^^ 1#64 =
          BitVec.ofNat 64 ((tl / 2 ^ lvl) ^^^ 1) := by
        rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : lvl < 64),
          bv_ofNat_ushiftRight (by omega), bv_xor_one_ofNat]
      have hxor_lt : (tl / 2 ^ lvl) ^^^ 1 < 2 ^ 13 := by
        have hd : tl / 2 ^ lvl < 2 ^ 12 := Nat.lt_of_le_of_lt (Nat.div_le_self tl _) (by omega)
        have h1 : (1 : Nat) < 2 ^ 12 := by decide
        have := Nat.xor_lt_two_pow hd h1
        omega
      by_cases hmatch : nodeIdx = (tl / 2 ^ lvl) ^^^ 1
      · simp only [hlt, hmatch, and_self, ↓reduceIte]
        have hbne : (BitVec.ofNat 64 nodeIdx != BitVec.ofNat 64 ((tl / 2 ^ lvl) ^^^ 1)) = false := by
          rw [hmatch]; simp
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 156) := by
          simp only [s3, SymState.toState_pc, btSymClimbAuth2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregs12 .x20 (by simp), hregs12 .x24 (by simp), hregs12 .x25 (by simp),
            hs4, hs8, hs9, hsh_eq, hbne, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx base 153 3
        have hst3 : Steps image s3 2 2 _ := symRun_reloc btSymClimbAuthSave btIndepClimbAuthSave hsubAS s3 hpc3 trivial
        set s4 := btSymClimbAuthSave.res.st.toState s3
          (btSymClimbAuthSave.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
        have hregs4 : RegsPreserved [.x10] s3 s4 := SymState.regsPreserved btPresClimbAuthSave s3 _
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil btMemNilClimbAuthSave s3 _ a).trans (hmem3 a)
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 158) := by
          simp only [s4, SymState.toState_pc, btSymClimbAuthSave.res, E.eval]
          exact bv_reloc_idx base 156 2
        have hstCall := lay.hCallWSN2 s4 hpc4
        set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 159))).setPC wsnBase
        have hregs5 : RegsPreserved [.x1] s4 s5 :=
          (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
          dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4 a]
        have hregs_s5 : RegsPreserved [.x1, .x5, .x10] s s5 :=
          (hregs13.trans hregs4 (by decide) (by decide)).trans hregs5 (fun _ h => h) (by decide)
        have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 (sigBase + L + lvl) := by
          dsimp only [s5]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s4, SymState.toState_getReg, btSymClimbAuthSave.res, RegFile.get, E.eval, BinOp.eval,
            hregs13 .x21 (by decide), hregs13 .x26 (by decide), hregs13 .x24 (by decide),
            hs5, hs10, hs8, bv_ofNat_add]
        obtain ⟨t, hstW, htpc, hregsW, htm0, htm8, htbit, htout⟩ :=
          writeSigNode_spec hWriter (sigBase + L + lvl) (by omega) cur s5 rfl hs5_a0
            (by rw [hregs_s5 .x14 (by decide), ha4])
            (by rw [hregs_s5 .x15 (by decide), ha5])
            (by rw [hregs_s5 .x16 (by decide), ha6])
        have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 159) := by
          rw [htpc]; dsimp only [s5]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact base_add_4k_and_not1 lay.hSeg0 159 (by decide)
        have hhz0 := hhz hlt hmatch (sigBase + L + lvl) le_rfl (by omega)
        have htbit_s : ∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + L + lvl) / 8))).getLsbD k =
            if k = (sigBase + L + lvl) % 8 then
              (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + L + lvl) / 8))).getLsbD k || nodeHi cur
            else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + L + lvl) / 8))).getLsbD k := by
          intro k hk
          have h1 := htbit k hk
          have hs5b : s5.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + L + lvl) / 8)) =
              s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + L + lvl) / 8)) := by
            unfold MachineState.getByte; rw [hmem5]
          rwa [hs5b] at h1
        have htout_s : ∀ a : Word,
            (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * (sigBase + L + lvl) ∨
              LAYOUT_SIG + OFF_NODES + 16 * (sigBase + L + lvl) + 16 ≤ a.toNat) →
            a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + L + lvl) / 8) →
            t.getByte a = s.getByte a := fun a h1 h2 =>
          (htout a h1 h2).trans (by unfold MachineState.getByte; rw [hmem5])
        refine ⟨8 + (if nodeHi cur then 17 else 7), t, by split_ifs <;> omega,
          Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hstCall).trans hstW)
            (by omega) (by omega),
          htpc',
          hregs_s5.trans hregsW (by decide) (by decide),
          ⟨htm0, htm8, by
            have h1 := htbit_s ((sigBase + L + lvl) % 8) (Nat.mod_lt _ (by decide))
            simpa [hhz0] using h1⟩,
          SigRegionPreserved.of_writeSigNode le_rfl (by omega) (by omega) htbit_s htout_s,
          MemAlignedEqOutside.of_writeSigNode (by omega) htout_s⟩
      · simp only [hlt, hmatch, and_false, ↓reduceIte]
        have hbne : (BitVec.ofNat 64 nodeIdx != BitVec.ofNat 64 ((tl / 2 ^ lvl) ^^^ 1)) = true :=
          bne_iff_ne.mpr (by
            intro h; have h2 := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2
            exact hmatch h2)
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 159) := by
          simp only [s3, SymState.toState_pc, btSymClimbAuth2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregs12 .x20 (by simp), hregs12 .x24 (by simp), hregs12 .x25 (by simp),
            hs4, hs8, hs9, hsh_eq, hbne, ↓reduceIte]
          exact bv_reloc_idx base 153 6
        refine ⟨5, s3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl,
          hpc3, hregs13.mono (by decide), hmem3⟩
    · simp only [hlt, false_and, ↓reduceIte]
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 159) := by
        simp only [s2, SymState.toState_pc, btSymClimbAuth1.res, E.eval, CmpOp.eval,
          hregs1 .x24 (by simp), hregs1 .x19 (by simp), hs8, hs3, hslt1, hlt, decide_false,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base 152 7
      refine ⟨2, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl,
        hpc2, hregs12.mono (by decide), hmem2⟩

/-! ### 4.3 Push Left Child to `TSTACK[lvl]` and Advance Leaf (`idx 163..173`, `219..220` → `11`) -/

private theorem btClimbPush_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (height lvl b leaf : Nat) (cur : Node)
    (hh : height ≤ 12) (hlvl : lvl < height) (hleaf : leaf + 1 < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (2 ^ height))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 lvl)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * b))
    (ha4 : s.getReg .x14 = nodeLo0 cur)
    (ha5 : s.getReg .x15 = nodeLo1 cur)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur)) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x22 = BitVec.ofNat 64 (leaf + 1) ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl)) = nodeLo0 cur ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8)) = nodeLo1 cur ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 16)) = BitVec.ofNat 64 (nodeHiBit cur) ∧
      RegsPreserved [.x5, .x6, .x7, .x22] s t ∧
      MemEqOutside [(0x1800 + 32 * lvl, 0x1800 + 32 * (lvl + 1))] s t := by
  have hsubNA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) btBlkNoAuth0 :=
    CodeAt.sub_off lay.hSeg3 58 1 (by rw [btSeg3_len]; omega)
  have hsubNA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 160)) btBlkNoAuth1 :=
    CodeAt.sub_off lay.hSeg3 59 2 (by rw [btSeg3_len]; omega)
  have hsubPush : CodeAt image (base + BitVec.ofNat 64 (4 * 162)) btBlkPush :=
    CodeAt.sub_off lay.hSeg3 61 8 (by rw [btSeg3_len]; omega)
  have hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 212)) btBlkNextLeaf :=
    CodeAt.sub_off lay.hSeg3 111 2 (by rw [btSeg3_len]; omega)
  have hpow12 : 2 ^ height ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hh
  -- 1. beq s8, s3 (not taken -> 164)
  have hst0 : Steps image s 1 1 _ := symRun_reloc btSymNoAuth0 btIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := btSymNoAuth0.res.st.toState s
    (btSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresNoAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilNoAuth0 s _
  have hneq_lh : (BitVec.ofNat 64 lvl == BitVec.ofNat 64 height) = false := beq_false_of_ne (by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 160) := by
    simp only [s1, SymState.toState_pc, btSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3, hneq_lh,
      Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 159 1
  -- 2. andi t0, s9, 1; bne t0, zero (even -> 166)
  have hst1 : Steps image s1 2 2 _ := symRun_reloc btSymNoAuth1 btIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := btSymNoAuth1.res.st.toState s1
    (btSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 160) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved btPresNoAuth1 s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil btMemNilNoAuth1 s1 _ a).trans (hmem1 a)
  have hregs12 : RegsPreserved [.x5] s s2 := hregs1.trans hregs2 (by simp) (fun _ h => h)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 162) := by
    simp only [s2, SymState.toState_pc, btSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregs1 .x25 (by simp), hs9, bv_ofNat_and_one_even]
    exact bv_reloc_idx base 160 2
  -- 3. Store (a4, a5, a6) at ADDR_TSTACK + 32*lvl + {0, 8, 16}, jump to 219
  have hsh5 : ((5#64 : Word).toNat % 64) = 5 := rfl
  have haddr0 : (BitVec.ofNat 64 lvl <<< 5) + 0x1800#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show ADDR_TSTACK = 0x1800#64 from rfl]; congr 2; omega
  have haddr8 : (BitVec.ofNat 64 lvl <<< 5) + 0x1808#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show (0x1808#64 : Word) = ADDR_TSTACK + 8#64 by decide,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 2; omega
  have haddr16 : (BitVec.ofNat 64 lvl <<< 5) + 0x1810#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 16) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show (0x1810#64 : Word) = ADDR_TSTACK + 16#64 by decide,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 2; omega
  have hoblPush : btSymPush.res.obligs s2 := by
    simp only [Result.obligs, btSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregs12 .x24 (by decide), hs8, hsh5, haddr0, haddr8, haddr16]
    rw [show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst2 : Steps image s2 8 8 _ := symRun_reloc btSymPush btIndepPush hsubPush s2 hpc2 hoblPush
  set s3 := btSymPush.res.st.toState s2
    (btSymPush.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 162) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x7] s2 s3 := SymState.regsPreserved btPresPush s2 _
  have hregs13 : RegsPreserved [.x5, .x6, .x7] s s3 := hregs12.trans hregs3 (by decide) (by decide)
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 212) := by
    simp only [s3, SymState.toState_pc, btSymPush.res, E.eval]
    exact bv_reloc_idx base 162 50
  have hne0_8 : ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8) := by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  have hne0_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 16) := by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  have hne8_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 16) := by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  -- 4. Next leaf: s6 += 1; blt s6, s7, bt_leaf_loop (taken -> 11)
  have hst3 : Steps image s3 2 2 _ := symRun_reloc btSymNextLeaf btIndepNextLeaf hsubNext s3 hpc3 trivial
  set t := btSymNextLeaf.res.st.toState s3
    (btSymNextLeaf.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 212) - 0x1000#64))
  have hregs4 : RegsPreserved [.x22] s3 t := SymState.regsPreserved btPresNextLeaf s3 _
  have hmem4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil btMemNilNextLeaf s3 _
  refine ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hregs13.trans hregs4 (by decide) (by decide), ?_⟩
  · have hslt : BitVec.slt (BitVec.ofNat 64 leaf + 1#64) (BitVec.ofNat 64 (2 ^ height)) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        bv_ofNat_slt (by omega) (by omega)]
      exact decide_eq_true hleaf
    simp only [t, SymState.toState_pc, btSymNextLeaf.res, E.eval, CmpOp.eval, BinOp.eval,
      hregs13 .x22 (by decide), hregs13 .x23 (by decide), hs6, hs7, hslt, ↓reduceIte]
    simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 212)) 0xfffffffffffffcdc#64
  · simp only [t, SymState.toState_getReg, btSymNextLeaf.res, RegFile.get, E.eval, BinOp.eval,
      hregs13 .x22 (by decide), hs6, bv_ofNat_add]
  · rw [hmem4]
    simp only [s3, SymState.toState_getMem, btSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hregs12 .x24 (by decide), hregs12 .x14 (by decide), hs8, ha4, hsh5]
    have hc16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl) ≠ (BitVec.ofNat 64 lvl <<< 5) + 0x1810#64 := by
      rw [haddr16]; exact hne0_16
    have hc8 : ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl) ≠ (BitVec.ofNat 64 lvl <<< 5) + 0x1808#64 := by
      rw [haddr8]; exact hne0_8
    rw [if_neg hc16, if_neg hc8, if_pos haddr0.symm]
  · rw [hmem4]
    simp only [s3, SymState.toState_getMem, btSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hregs12 .x24 (by decide), hregs12 .x15 (by decide), hs8, ha5, hsh5]
    have hc16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8) ≠ (BitVec.ofNat 64 lvl <<< 5) + 0x1810#64 := by
      rw [haddr16]; exact hne8_16
    rw [if_neg hc16, if_pos haddr8.symm]
  · rw [hmem4]
    simp only [s3, SymState.toState_getMem, btSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hregs12 .x24 (by decide), hregs12 .x16 (by decide), hs8, ha6, hsh5]
    rw [if_pos haddr16.symm]
  · intro a ha
    have h1 := ha (0x1800 + 32 * lvl, 0x1800 + 32 * (lvl + 1)) (by simp)
    rw [hmem4 a]
    refine (memEval_eq_of_ne s2 _ a ?_).trans (hmem2 a)
    intro kv hkv
    simp only [btSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
    · simp only [Addr.eval, E.eval, BinOp.eval, hregs12 .x24 (by decide), hs8, hsh5]
      first | rw [haddr16] | rw [haddr8] | rw [haddr0]
      intro heq; rw [heq, show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)] at h1; omega

/-! ### 4.4 Pop Left Child and Merge (`idx 163..165`, `174..218` → `155`) -/

private theorem btClimbMerge_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (layer tree height lvl b : Nat) (left right : Node)
    (hl : layer < 16) (hh : height ≤ 12) (hlvl : lvl < height) (hb : b < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 lvl)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * b + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (hstk0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl)) = nodeLo0 left)
    (hstk8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8)) = nodeLo1 left)
    (hstk16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    SimRun image s (hQuery (wireH isWct layer tree b (lvl + 1) left right)) 48
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
        t.getReg .x24 = BitVec.ofNat 64 (lvl + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 b ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
        RegsPreserved btLoopClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.cycles ≤ 180) := by
  have hsubNA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) btBlkNoAuth0 :=
    CodeAt.sub_off lay.hSeg3 58 1 (by rw [btSeg3_len]; omega)
  have hsubNA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 160)) btBlkNoAuth1 :=
    CodeAt.sub_off lay.hSeg3 59 2 (by rw [btSeg3_len]; omega)
  have hsubM0 : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) btBlkMergePre0 :=
    CodeAt.sub_off lay.hSeg3 69 11 (by rw [btSeg3_len]; omega)
  have hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 181)) btBlkMergePre1 :=
    CodeAt.sub_off lay.hSeg3 80 1 (by rw [btSeg3_len]; omega)
  have hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 182)) btBlkMergePre2 :=
    CodeAt.sub_off lay.hSeg3 81 24 (by rw [btSeg3_len]; omega)
  have hsubMP : CodeAt image (base + BitVec.ofNat 64 (4 * 207)) btBlkMergePost :=
    CodeAt.sub_off lay.hSeg3 106 5 (by rw [btSeg3_len]; omega)
  have hecall_code : btSeg3[105]? = some 0x00000073#32 := rfl
  -- 1. beq s8, s3 (not taken -> 164), odd s9 -> 174
  have hst0 : Steps image s 1 1 _ := symRun_reloc btSymNoAuth0 btIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := btSymNoAuth0.res.st.toState s
    (btSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresNoAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilNoAuth0 s _
  have hneq_lh : (BitVec.ofNat 64 lvl == BitVec.ofNat 64 height) = false := beq_false_of_ne (by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 160) := by
    simp only [s1, SymState.toState_pc, btSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3, hneq_lh,
      Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 159 1
  have hst1 : Steps image s1 2 2 _ := symRun_reloc btSymNoAuth1 btIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := btSymNoAuth1.res.st.toState s1
    (btSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 160) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved btPresNoAuth1 s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil btMemNilNoAuth1 s1 _ a).trans (hmem1 a)
  have hregs12 : RegsPreserved [.x5] s s2 := hregs1.trans hregs2 (by simp) (fun _ h => h)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
    simp only [s2, SymState.toState_pc, btSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregs1 .x25 (by simp), hs9, bv_ofNat_and_one_odd]
    exact bv_reloc_idx base 160 10
  -- 2. Pop left from TSTACK[lvl], update s9 := b, s8 := lvl + 1, set t0 := kind_H (174..185 -> 186)
  have hsh5 : ((5#64 : Word).toNat % 64) = 5 := rfl
  have hsh1 : ((1#64 : Word).toNat % 64) = 1 := rfl
  have haddr0 : (BitVec.ofNat 64 lvl <<< 5) + 0x1800#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show ADDR_TSTACK = 0x1800#64 from rfl]; congr 2; omega
  have haddr8 : (BitVec.ofNat 64 lvl <<< 5) + 0x1808#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 8) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show (0x1808#64 : Word) = ADDR_TSTACK + 8#64 by decide,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 2; omega
  have haddr16 : (BitVec.ofNat 64 lvl <<< 5) + 0x1810#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * lvl + 16) := by
    rw [BitVec.add_comm, bv_ofNat_shl, show (0x1810#64 : Word) = ADDR_TSTACK + 16#64 by decide,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 2; omega
  have hoblM0 : btSymMergePre0.res.obligs s2 := by
    simp only [Result.obligs, btSymMergePre0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregs12 .x24 (by decide), hs8, hsh5, haddr0, haddr8, haddr16]
    rw [show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hstepM01 : ∃ (km : Nat) (s3 : MachineState), km ≤ 12 ∧ Steps image s2 km km s3 ∧
      s3.pc = base + BitVec.ofNat 64 (4 * 182) ∧
      s3.getReg .x5 = BitVec.ofNat 64 (if isWct then KIND_H_WCT else KIND_H_HT) ∧
      s3.getReg .x24 = BitVec.ofNat 64 (lvl + 1) ∧
      s3.getReg .x25 = BitVec.ofNat 64 b ∧
      s3.getReg .x28 = nodeLo0 left ∧
      s3.getReg .x29 = nodeLo1 left ∧
      s3.getReg .x30 = BitVec.ofNat 64 (nodeHiBit left) ∧
      RegsPreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30] s2 s3 ∧
      (∀ a, s3.getMem a = s.getMem a) := by
    have hstM0 : Steps image s2 11 11 _ := symRun_reloc btSymMergePre0 btIndepMergePre0 hsubM0 s2 hpc2 hoblM0
    set s2a := btSymMergePre0.res.st.toState s2
      (btSymMergePre0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64))
    have hregs2a : RegsPreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30] s2 s2a :=
      SymState.regsPreserved btPresMergePre0 s2 _
    have hmem2a : ∀ a, s2a.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilMergePre0 s2 _ a).trans (hmem2 a)
    have hs2a_24 : s2a.getReg .x24 = BitVec.ofNat 64 (lvl + 1) := by
      simp only [s2a, SymState.toState_getReg, btSymMergePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregs12 .x24 (by decide), hs8, bv_ofNat_add]
    have hs2a_25 : s2a.getReg .x25 = BitVec.ofNat 64 b := by
      simp only [s2a, SymState.toState_getReg, btSymMergePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregs12 .x25 (by decide), hs9, hsh1]
      rw [bv_ofNat_ushiftRight (by omega)]
      congr 1; omega
    have hs2a_28 : s2a.getReg .x28 = nodeLo0 left := by
      simp only [s2a, SymState.toState_getReg, btSymMergePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregs12 .x24 (by decide), hs8, hsh5, haddr0, hmem2, hstk0]
    have hs2a_29 : s2a.getReg .x29 = nodeLo1 left := by
      simp only [s2a, SymState.toState_getReg, btSymMergePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregs12 .x24 (by decide), hs8, hsh5, haddr8, hmem2, hstk8]
    have hs2a_30 : s2a.getReg .x30 = BitVec.ofNat 64 (nodeHiBit left) := by
      simp only [s2a, SymState.toState_getReg, btSymMergePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregs12 .x24 (by decide), hs8, hsh5, haddr16, hmem2, hstk16]
    cases isWct with
    | false =>
      refine ⟨11, s2a, by omega, hstM0, ?_,
        by simp [s2a, btSymMergePre0.res, RegFile.get, E.eval, KIND_H_HT],
        hs2a_24, hs2a_25, hs2a_28, hs2a_29, hs2a_30, hregs2a, hmem2a⟩
      simp only [s2a, SymState.toState_pc, btSymMergePre0.res, E.eval, CmpOp.eval,
        hregs12 .x8 (by decide), hs0]
      exact bv_reloc_idx base 170 12
    | true =>
      have hpc2a : s2a.pc = base + BitVec.ofNat 64 (4 * 181) := by
        simp only [s2a, SymState.toState_pc, btSymMergePre0.res, E.eval, CmpOp.eval,
          hregs12 .x8 (by decide), hs0]
        exact bv_reloc_idx base 170 11
      have hstM1 : Steps image s2a 1 1 _ := symRun_reloc btSymMergePre1 btIndepMergePre1 hsubM1 s2a hpc2a trivial
      set s2b := btSymMergePre1.res.st.toState s2a
        (btSymMergePre1.res.pc.eval s2a + (base + BitVec.ofNat 64 (4 * 181) - 0x1000#64))
      have hregs2b : RegsPreserved [.x5] s2a s2b := SymState.regsPreserved btPresMergePre1 s2a _
      refine ⟨12, s2b, le_rfl, Steps.of_eq (hstM0.trans hstM1) rfl rfl, ?_,
        by simp [s2b, btSymMergePre1.res, RegFile.get, E.eval, KIND_H_WCT],
        by rw [hregs2b .x24 (by decide), hs2a_24],
        by rw [hregs2b .x25 (by decide), hs2a_25],
        by rw [hregs2b .x28 (by decide), hs2a_28],
        by rw [hregs2b .x29 (by decide), hs2a_29],
        by rw [hregs2b .x30 (by decide), hs2a_30],
        hregs2a.trans hregs2b (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilMergePre1 s2a _ a).trans (hmem2a a)⟩
      simp only [s2b, SymState.toState_pc, btSymMergePre1.res, E.eval]
      exact bv_reloc_idx base 181 1
  obtain ⟨km, s3, hkm, hstM01, hpc3, hs3_5, hs3_24, hs3_25, hs3_28, hs3_29, hs3_30, hregs3, hmem3⟩ := hstepM01
  have hregs13 : RegsPreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30] s s3 :=
    hregs12.trans hregs3 (by decide) (fun _ h => h)
  -- 3. Pack header + store HBUF[0..64) + setup ecall args (186..210 -> 211)
  have hoblM2 : btSymMergePre2.res.obligs s3 := by
    simp [Result.obligs, btSymMergePre2.res, Oblig.all]
  have hstM2 : Steps image s3 24 24 _ := symRun_reloc btSymMergePre2 btIndepMergePre2 hsubM2 s3 hpc3 hoblM2
  set s4 := btSymMergePre2.res.st.toState s3
    (btSymMergePre2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 182) - 0x1000#64))
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s3 s4 :=
    SymState.regsPreserved btPresMergePre2 s3 _
  have hregs14 : RegsPreserved btLoopClob s s4 :=
    hregs13.trans hregs4 (by decide) (by decide)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 206) := by
    simp only [s4, SymState.toState_pc, btSymMergePre2.res, E.eval]
    exact bv_reloc_idx base 182 24
  have hs4_x5 : s4.getReg .x5 = 0#64 := by simp [s4, btSymMergePre2.res, RegFile.get, E.eval]
  have hs4_x10 : s4.getReg .x10 = ADDR_HBUF := by simp [s4, btSymMergePre2.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s4, btSymMergePre2.res, RegFile.get, E.eval]
  have hs4_x12 : s4.getReg .x12 = ADDR_HOUT := by simp [s4, btSymMergePre2.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem4_out : MemEqOutside [(0x1000, 0x1040)] s s4 := by
    intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    refine (memEval_eq_of_ne s3 _ a ?_).trans (hmem3 a)
    intro kv hkv
    simp only [btSymMergePre2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEcall : fetch image s4 = some (.base .ECALL) := by
    have hpc_off : s4.pc = (base + BitVec.ofNat 64 (4 * 101)) + BitVec.ofNat 64 (4 * 105) := by
      rw [hpc4, BitVec.add_assoc, bv_ofNat_add]
    rw [CodeAt.fetch_at lay.hSeg3 105 _ hecall_code s4 hpc_off, decode_ecall]
  have hvalid : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_HOUT 1 hs4_x10 hs4_x11 hs4_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s4 = wireH isWct layer tree b (lvl + 1) left right := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 (by decide) hs4_x10 hs4_x11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro j hj
    have hsh8  : ((8#64 : Word).toNat % 64) = 8 := rfl
    have hsh12 : ((12#64 : Word).toNat % 64) = 12 := rfl
    have hsh16 : ((16#64 : Word).toNat % 64) = 16 := rfl
    have hsh28 : ((28#64 : Word).toNat % 64) = 28 := rfl
    have hsh42 : ((42#64 : Word).toNat % 64) = 42 := rfl
    have hsh43 : ((43#64 : Word).toNat % 64) = 43 := rfl
    interval_cases j
    · simp only [s4, SymState.toState_getMem, btSymMergePre2.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hs3_5, hregs13 .x9 (by decide), hs1, hs3_25, hs3_24, hs3_30,
        hregs13 .x16 (by decide), ha6, hsh8, hsh12, hsh16, hsh28, hsh42, hsh43]
      simp only [Nat.mul_zero, BitVec.add_zero, show (0x1000#64 : Word) ≠ 0x1038#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1030#64 by decide, show (0x1000#64 : Word) ≠ 0x1028#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1020#64 by decide, show (0x1000#64 : Word) ≠ 0x1018#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1010#64 by decide, show (0x1000#64 : Word) ≠ 0x1008#64 by decide,
        ↓reduceIte]
      exact packHdr0_H_or isWct layer b (lvl + 1) left right hl hb (by omega)
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hregs13 .x18 (by decide), hs2]
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs3_28, nodesPayloadWord]
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs3_29, nodesPayloadWord]
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hregs13 .x14 (by decide), ha4, nodesPayloadWord]
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hregs13 .x15 (by decide), ha5, nodesPayloadWord]
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [s4, btSymMergePre2.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  -- 4. Combine pre-steps + ecall + post-load (212..218 -> 155)
  have hPreSteps : Steps image s (3 + km + 24) (3 + km + 24) s4 :=
    Steps.of_eq (((hst0.trans hst1).trans hstM01).trans hstM2) (by omega) (by omega)
  have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs4_x5 hvalid hquery)
  rw [← bind_pure (hQuery (wireH isWct layer tree b (lvl + 1) left right))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 5)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      t.getReg .x24 = BitVec.ofNat 64 (lvl + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 b ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
      RegsPreserved btLoopClob s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨5, 5, 0, 0⟩)
    hPreHash (fun s5 ans _ ⟨_, ⟨hs5_eq, _⟩, _, _⟩ _ => by
      subst hs5_eq
      have hpc5 : (writeHash s4 ans).pc = base + BitVec.ofNat 64 (4 * 207) := by
        rw [writeHash_pc, hpc4, BitVec.add_assoc]; rfl
      have hF12 : (writeHash s4 ans).getReg .x12 = 0x1200#64 := by rw [writeHash_getReg, hs4_x12]; rfl
      have hstPost : Steps image (writeHash s4 ans) 5 5 _ :=
        symRun_reloc btSymMergePost btIndepMergePost hsubMP (writeHash s4 ans) hpc5 (by simp [Result.obligs, btSymMergePost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hF12]; decide)
      set s6 := btSymMergePost.res.st.toState (writeHash s4 ans)
        (btSymMergePost.res.pc.eval (writeHash s4 ans) + (base + BitVec.ofNat 64 (4 * 207) - 0x1000#64))
      have hwWords := writeHash_getMem_words s4 ans
      rw [hs4_x12] at hwWords
      have hregs6 : RegsPreserved [.x7, .x14, .x15, .x16] (writeHash s4 ans) s6 :=
        SymState.regsPreserved btPresMergePost _ _
      have hmem6 : ∀ a, s6.getMem a = (writeHash s4 ans).getMem a :=
        SymState.memEq_of_nil btMemNilMergePost _ _
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_,
        by rw [hregs6 .x24 (by decide), writeHash_getReg, hregs4 .x24 (by decide), hs3_24],
        by rw [hregs6 .x25 (by decide), writeHash_getReg, hregs4 .x25 (by decide), hs3_25],
        ?_, ?_, ?_,
        (hregs14.trans (writeHash_regsPreserved [] s4 ans) (fun _ h => h) (by simp)).trans
          hregs6 (fun _ h => h) (by decide),
        ?_, rfl⟩
      · simp only [s6, SymState.toState_pc, btSymMergePost.res, E.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 207)) 0xffffffffffffff20#64
      · simp only [s6, SymState.toState_getReg, btSymMergePost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwWords.1, nodeLo0_ansNode]
      · simp only [s6, SymState.toState_getReg, btSymMergePost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hwWords.2.1, nodeLo1_ansNode]
      · simp only [s6, SymState.toState_getReg, btSymMergePost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 from rfl, hwWords.2.2.1, nodeHiBit_ansNode_and1]
      · intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem6 a, writeHash_getMem_ne s4 ans a
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmem4_out a (by intro r hr; simp at hr; subst hr; exact h1)])).conseq
    (m₂ := 48) (by omega) ?_
  rintro t ans cost ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, htpc, ht24, ht25, ht14, ht15, ht16, hregs, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨htpc, ht24, ht25, ht14, ht15, ht16, hregs, hmem, ?_⟩
  simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, wireH, wireCircuit, Query.blocks, mkQuery]
  omega

/-! ### 4.5 Subtree Induction (`btSubtree_spec` ↔ `Scheme.treehashM`) -/

def subtreeMaxSteps (isWct : Bool) (h : Nat) : Nat :=
  2 ^ h * (leafMaxSteps isWct + 120) - 120

def subtreeMaxCycles (isWct : Bool) (h : Nat) : Nat :=
  2 ^ h * (leafMaxCycles isWct + 250) - 250

private theorem subtreeMaxSteps_zero (isWct : Bool) :
    subtreeMaxSteps isWct 0 = leafMaxSteps isWct := by
  unfold subtreeMaxSteps; simp

private theorem subtreeMaxCycles_zero (isWct : Bool) :
    subtreeMaxCycles isWct 0 = leafMaxCycles isWct := by
  unfold subtreeMaxCycles; simp

private theorem subtreeMaxSteps_succ (isWct : Bool) (h : Nat) :
    2 * subtreeMaxSteps isWct h + 111 ≤ subtreeMaxSteps isWct (h + 1) := by
  unfold subtreeMaxSteps
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have h2 : 120 ≤ 2 ^ h * (leafMaxSteps isWct + 120) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (leafMaxSteps isWct + 120) (by omega))
  rw [pow_succ', Nat.mul_assoc]
  omega

private theorem subtreeMaxCycles_succ (isWct : Bool) (h : Nat) :
    2 * subtreeMaxCycles isWct h + 243 ≤ subtreeMaxCycles isWct (h + 1) := by
  unfold subtreeMaxCycles
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have h2 : 250 ≤ 2 ^ h * (leafMaxCycles isWct + 250) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (leafMaxCycles isWct + 250) (by omega))
  rw [pow_succ', Nat.mul_assoc]
  omega

private theorem btInnerMem_mono {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) {s t : MachineState}
    (hm : MemAlignedEqOutside (btInnerMem h₁) s t) :
    MemAlignedEqOutside (btInnerMem h₂) s t :=
  hm.mono_ranges (fun r hr a ha => by
    simp [btInnerMem] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha (0x1000, 0x1180) (by simp [btInnerMem])
    · exact ha (0x1200, 0x1220) (by simp [btInnerMem])
    · have := ha (0x1800, 0x1800 + 32 * h₂) (by simp [btInnerMem]); omega
    · exact ha (0x1A00, 0x1C10) (by simp [btInnerMem]))

private theorem btInnerMemSig_mono {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) {s t : MachineState}
    (hm : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h₁) s t) :
    MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h₂) s t :=
  hm.mono_ranges (fun r hr a ha => by
    simp [btInnerMem] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ha (0x0060, 0x0E50) (by simp [btInnerMem])
    · exact ha (0x1000, 0x1180) (by simp [btInnerMem])
    · exact ha (0x1200, 0x1220) (by simp [btInnerMem])
    · have := ha (0x1800, 0x1800 + 32 * h₂) (by simp [btInnerMem]); omega
    · exact ha (0x1A00, 0x1C10) (by simp [btInnerMem]))

private theorem btInnerMem_to_sig {h : Nat} {s t : MachineState}
    (hm : MemAlignedEqOutside (btInnerMem h) s t) :
    MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h) s t :=
  hm.mono_ranges (fun r hr a ha => ha r (by simp [hr]))

private theorem btSubtree_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree height sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase targetLeaf)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hh : height ≤ 12) :
    ∀ (h b : Nat) (s : MachineState),
      h ≤ height → (b + 1) * 2 ^ h ≤ 2 ^ height →
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 (b * 2 ^ h) →
      s.getReg .x23 = BitVec.ofNat 64 (2 ^ height) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (match targetLeaf, saveV with
        | none, none => s.getReg .x20 = 0xffffffffffffffff#64
        | some tl, some vf =>
            tl < 2 ^ height ∧
            s.getReg .x20 = BitVec.ofNat 64 tl ∧
            (∀ ci < leafL isWct layer, vf ci ≤ leafMaxStep isWct layer) ∧
            (∀ ci < leafL isWct layer,
              (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
            sigBase + leafL isWct layer + height ≤ TOTAL_NODES ∧
            (tl / 2 ^ h = b → SigHiZero s sigBase (sigBase + leafL isWct layer + h))
        | _, _ => False) →
      SimRun image s (treehashM isWct skSeed layer tree targetLeaf saveV h b)
        (subtreeMaxSteps isWct h)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ h - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 h ∧
          t.getReg .x25 = BitVec.ofNat 64 b ∧
          t.getReg .x26 = BitVec.ofNat 64 (leafL isWct layer) ∧
          (match targetLeaf with
            | none =>
                res.2.1 = [] ∧ res.2.2 = [] ∧
                SigRegionPreserved sigBase sigBase s t ∧
                MemAlignedEqOutside (btInnerMem h) s t
            | some tl =>
                if tl / 2 ^ h = b then
                  res.2.1.length = h ∧
                  AuthHolds t sigBase (leafL isWct layer) res.2.1 ∧
                  res.2.2.length = leafL isWct layer ∧
                  SavedHolds t sigBase res.2.2 ∧
                  SigRegionPreserved sigBase (sigBase + leafL isWct layer + h) s t ∧
                  MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h) s t
                else
                  res.2.1 = [] ∧ res.2.2 = [] ∧
                  SigRegionPreserved sigBase sigBase s t ∧
                  MemAlignedEqOutside (btInnerMem h) s t) ∧
          RegsPreserved btSubtreeClob s t ∧
          cost.cycles ≤ subtreeMaxCycles isWct h) := by
  let L := leafL isWct layer
  have hL_le21 : L ≤ 21 := leafL_le21 isWct layer
  have hpow12 : 2 ^ height ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hh
  intro h
  induction h with
  | zero =>
    intro b s _ hble hpc hs0 hs1 hs2 hs3 hs5 hs6 hs7 hsk0 hsk1 htgt
    have hb_lt : b < 4096 := by simp at hble; omega
    have hs6' : s.getReg .x22 = BitVec.ofNat 64 b := by simpa using hs6
    unfold treehashM
    cases targetLeaf with
    | none =>
      cases saveV with
      | some _ => cases htgt
      | none =>
        have hne : s.getReg .x20 ≠ BitVec.ofNat 64 b := by
          rw [htgt]; intro h; have h2 := congrArg BitVec.toNat h
          have h1 : (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 := rfl
          rw [h1, bv_ofNat_toNat_of_lt (by omega)] at h2
          omega
        have hLf := btLeaf_spec lay isWct skSeed layer tree b sigBase none trivial hv hl hb_lt s hpc
          hs0 hs1 hs2 hs5 hs6' hsk0 hsk1 hne
        have hMap := SimRun.map (fun p : Node × List Node => (p.1, ([] : List Node), p.2)) hLf
        rw [show (do let p ← leafM isWct skSeed layer tree b none; pure (p.1, [], p.2)) =
            (fun p : Node × List Node => (p.1, ([] : List Node), p.2)) <$> leafM isWct skSeed layer tree b none by
          rw [map_eq_pure_bind]]
        refine hMap.conseq (by rw [subtreeMaxSteps_zero]) ?_
        rintro t res cost ⟨p, ⟨htpc, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc⟩, rfl⟩ _
        refine ⟨htpc, ht14, ht15, ht16,
          by rw [hregs .x22 (by decide), hs6']; congr 1; omega,
          ht24, ht25, ht26, ⟨rfl, htsig.1, htsig.2.1, htsig.2.2⟩,
          hregs.mono (by decide), by rw [subtreeMaxCycles_zero]; exact hcyc⟩
    | some tl =>
      cases saveV with
      | none => cases htgt
      | some vf =>
        rcases htgt with ⟨htl_lt, hs4, hvf, hdig, hsig_le, hhz⟩
        by_cases heq : tl = b
        · simp only [heq, ↓reduceIte, pow_zero, Nat.div_one]
          have hLf := btLeaf_spec lay isWct skSeed layer tree b sigBase (some vf) hWriter hv hl hb_lt s hpc
            hs0 hs1 hs2 hs5 hs6' hsk0 hsk1 ⟨by rw [hs4, heq], hvf, hdig, by omega, by
              have h1 := hhz (by simp [heq]); simpa using h1⟩
          have hMap := SimRun.map (fun p : Node × List Node => (p.1, ([] : List Node), p.2)) hLf
          rw [show (do let p ← leafM isWct skSeed layer tree b (some vf); pure (p.1, [], p.2)) =
              (fun p : Node × List Node => (p.1, ([] : List Node), p.2)) <$> leafM isWct skSeed layer tree b (some vf) by
            rw [map_eq_pure_bind]]
          refine hMap.conseq (by rw [subtreeMaxSteps_zero]) ?_
          rintro t res cost ⟨p, ⟨htpc, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc⟩, rfl⟩ _
          refine ⟨htpc, ht14, ht15, ht16,
            by rw [hregs .x22 (by decide), hs6']; congr 1; omega,
            ht24, ht25, ht26,
            ⟨rfl, fun i hi => by simp at hi, htsig.1, htsig.2.1, by simpa using htsig.2.2.1, htsig.2.2.2⟩,
            hregs.mono (by decide), by rw [subtreeMaxCycles_zero]; exact hcyc⟩
        · simp only [heq, ↓reduceIte, pow_zero, Nat.div_one]
          have hne : s.getReg .x20 ≠ BitVec.ofNat 64 b := by
            rw [hs4]; intro h; have h2 := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2
            exact heq h2
          have hLf := btLeaf_spec lay isWct skSeed layer tree b sigBase none trivial hv hl hb_lt s hpc
            hs0 hs1 hs2 hs5 hs6' hsk0 hsk1 hne
          have hMap := SimRun.map (fun p : Node × List Node => (p.1, ([] : List Node), p.2)) hLf
          rw [show (do let p ← leafM isWct skSeed layer tree b none; pure (p.1, [], p.2)) =
              (fun p : Node × List Node => (p.1, ([] : List Node), p.2)) <$> leafM isWct skSeed layer tree b none by
            rw [map_eq_pure_bind]]
          refine hMap.conseq (by rw [subtreeMaxSteps_zero]) ?_
          rintro t res cost ⟨p, ⟨htpc, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc⟩, rfl⟩ _
          refine ⟨htpc, ht14, ht15, ht16,
            by rw [hregs .x22 (by decide), hs6']; congr 1; omega,
            ht24, ht25, ht26, ⟨rfl, htsig.1, htsig.2.1, htsig.2.2⟩,
            hregs.mono (by decide), by rw [subtreeMaxCycles_zero]; exact hcyc⟩
  | succ h' ih =>
    intro b s hle hble hpc hs0 hs1 hs2 hs3 hs5 hs6 hs7 hsk0 hsk1 htgt
    have hpow_h' : 1 ≤ 2 ^ h' := Nat.one_le_pow h' 2 (by decide)
    have h2b_le : (2 * b + 1) * 2 ^ h' ≤ 2 ^ height := by
      have : (b + 1) * 2 ^ (h' + 1) = (2 * b + 2) * 2 ^ h' := by rw [pow_succ']; ring
      have : (2 * b + 1) * 2 ^ h' + 2 ^ h' = (2 * b + 2) * 2 ^ h' := by ring
      omega
    have h2b1_le : (2 * b + 1 + 1) * 2 ^ h' ≤ 2 ^ height := by
      have : (b + 1) * 2 ^ (h' + 1) = (2 * b + 1 + 1) * 2 ^ h' := by rw [pow_succ']; ring
      omega
    have h2b1_lt : 2 * b + 1 < 4096 := by
      have : 2 * b + 1 ≤ (2 * b + 1) * 2 ^ h' := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2b_lt : 2 * b < 4096 := by omega
    have hb_lt : b < 4096 := by omega
    have hdiv_step : ∀ tl, tl / 2 ^ (h' + 1) = (tl / 2 ^ h') / 2 := fun tl => by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    -- 1. Left subtree (h', 2*b)
    have hLeft := ih (2 * b) s (by omega) h2b_le hpc hs0 hs1 hs2 hs3 hs5
      (by rw [hs6]; congr 1; rw [pow_succ']; ring) hs7 hsk0 hsk1
      (by cases targetLeaf with
          | none => cases saveV with | none => exact htgt | some _ => cases htgt
          | some tl =>
            cases saveV with
            | none => cases htgt
            | some vf =>
              rcases htgt with ⟨htl, hs4, hvf, hdig, hsig, hhz⟩
              refine ⟨htl, hs4, hvf, hdig, hsig, fun hdivL => ?_⟩
              have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivL]; omega
              exact fun idx h1 h2 => hhz hdivP idx h1 (by omega))
    unfold treehashM
    -- Bind Left -> (AuthL + Push + Right + AuthR + Merge)
    refine (SimRun.bind
      (ideal₂ := fun resL => do
        let resR ← treehashM isWct skSeed layer tree targetLeaf saveV h' (2 * b + 1)
        let ans ← hQuery (wireH isWct layer tree b (h' + 1) resL.1 resR.1)
        let root := ansNode ans
        match targetLeaf with
        | none => pure (root, [], [])
        | some tl =>
            if tl / 2 ^ h' = 2 * b then pure (root, resL.2.1 ++ [resR.1], resL.2.2)
            else if tl / 2 ^ h' = 2 * b + 1 then pure (root, resR.2.1 ++ [resL.1], resR.2.2)
            else pure (root, [], []))
      (m₂ := 25 + 13 + subtreeMaxSteps isWct h' + 25 + 48)
      (P₂ := fun _ _ _ t res c₂ =>
        t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ (h' + 1) - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h' + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 b ∧
        t.getReg .x26 = BitVec.ofNat 64 L ∧
        (match targetLeaf with
          | none =>
              res.2.1 = [] ∧ res.2.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside (btInnerMem (h' + 1)) s t
          | some tl =>
              if tl / 2 ^ (h' + 1) = b then
                res.2.1.length = h' + 1 ∧
                AuthHolds t sigBase L res.2.1 ∧
                res.2.2.length = L ∧
                SavedHolds t sigBase res.2.2 ∧
                SigRegionPreserved sigBase (sigBase + L + (h' + 1)) s t ∧
                MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t
              else
                res.2.1 = [] ∧ res.2.2 = [] ∧
                SigRegionPreserved sigBase sigBase s t ∧
                MemAlignedEqOutside (btInnerMem (h' + 1)) s t) ∧
        RegsPreserved btSubtreeClob s t ∧
        c₂.cycles ≤ 25 + 13 + subtreeMaxCycles isWct h' + 25 + 180)
      hLeft (fun u1 resL _ ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hu1_22, hu1_24, hu1_25, hu1_26, hu1_sig, hregsL, _⟩ _ => by
        -- 2. Auth check on left child (lvl = h', nodeIdx = 2*b)
        obtain ⟨ka1, u2, hka1, hstA1, hu2_pc, hregsA1, hu2_mem⟩ :=
          btClimbAuth_spec lay height h' (2 * b) sigBase L resL.1 targetLeaf hWriter hh (by omega) h2b_lt hL_le21
            u1 hu1_pc
            (by rw [hregsL .x19 (by decide), hs3])
            (by rw [hregsL .x21 (by decide), hs5])
            hu1_24 hu1_25 hu1_26 hu1_14 hu1_15 hu1_16
            (by cases targetLeaf with
                | none => cases saveV with | none => rw [hregsL .x20 (by decide)]; exact htgt | some _ => cases htgt
                | some tl =>
                  cases saveV with
                  | none => cases htgt
                  | some vf =>
                    rcases htgt with ⟨htl, hs4, _, _, hsig, hhz⟩
                    refine ⟨htl, by rw [hregsL .x20 (by decide), hs4], hsig, fun _ hxor => ?_⟩
                    have hdivR : tl / 2 ^ h' = 2 * b + 1 := (nat_xor1_eq_even _ _).mp hxor.symm
                    have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivR]; omega
                    have hneL : ¬ (tl / 2 ^ h' = 2 * b) := by omega
                    simp only [hneL, ↓reduceIte] at hu1_sig
                    exact hu1_sig.2.2.1.preserves_sigHiZero (by omega) (fun _ _ _ => by omega)
                      (fun idx h1 h2 => hhz hdivP idx (by omega) (by omega)))
        -- 3. Push left child to TSTACK[h'] and advance leaf to (2*b + 1) * 2^h'
        have hregs_u12 : RegsPreserved btSubtreeClob s u2 :=
          hregsL.trans hregsA1 (fun _ h => h) (by decide)
        have hpos_mid : 1 ≤ (2 * b + 1) * 2 ^ h' := by
          have := Nat.le_mul_of_pos_right (2 * b + 1) (by omega : 0 < 2 ^ h'); omega
        have hlt_mid : (2 * b + 1) * 2 ^ h' < 2 ^ height := by
          have : (2 * b + 1) * 2 ^ h' + 2 ^ h' = (2 * b + 1 + 1) * 2 ^ h' := by ring
          omega
        have hleaf_adv : (2 * b + 1) * 2 ^ h' - 1 + 1 = (2 * b + 1) * 2 ^ h' := by omega
        obtain ⟨u3, hstPush, hu3_pc, hu3_22, hu3_stk0, hu3_stk8, hu3_stk16, hregsP, hmemP⟩ :=
          btClimbPush_spec lay height h' b ((2 * b + 1) * 2 ^ h' - 1) resL.1 hh (by omega) (by omega)
            u2 hu2_pc
            (by rw [hregs_u12 .x19 (by decide), hs3])
            (by rw [hregsA1 .x22 (by decide), hu1_22])
            (by rw [hregs_u12 .x23 (by decide), hs7])
            (by rw [hregsA1 .x24 (by decide), hu1_24])
            (by rw [hregsA1 .x25 (by decide), hu1_25])
            (by rw [hregsA1 .x14 (by decide), hu1_14])
            (by rw [hregsA1 .x15 (by decide), hu1_15])
            (by rw [hregsA1 .x16 (by decide), hu1_16])
        have hregs_u13 : RegsPreserved btSubtreeClob s u3 :=
          hregs_u12.trans hregsP (fun _ h => h) (by decide)
        -- Frame u1 -> u3 (mem + sig)
        have hsr_u23_empty : SigRegionPreserved 0 0 u2 u3 :=
          SigRegionPreserved.of_memEqOutside hmemP (by intro r hr; simp at hr; subst hr; omega)
        have hma_u23 : MemAlignedEqOutside (btInnerMem (h' + 1)) u2 u3 :=
          (MemAlignedEqOutside.of_memEqOutside hmemP).mono_ranges (fun r hr a ha => by
            simp at hr; subst hr
            have := ha (0x1800, 0x1800 + 32 * (h' + 1)) (by simp [btInnerMem]); omega)
        -- Helper: s -> u3 memory preservation outside ((0x0060, 0x0E50) :: btInnerMem (h' + 1))
        have hma_su3_sig : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s u3 := by
          cases targetLeaf with
          | none =>
            have hma1 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s u1 :=
              btInnerMem_to_sig (btInnerMem_mono (by omega) hu1_sig.2.2.2)
            exact (hma1.trans (MemAlignedEqOutside.of_all hu2_mem)).trans (btInnerMem_to_sig hma_u23)
          | some tl =>
            have hma1 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s u1 := by
              by_cases hL : tl / 2 ^ h' = 2 * b
              · simp only [hL, ↓reduceIte] at hu1_sig
                exact btInnerMemSig_mono (by omega) hu1_sig.2.2.2.2.2
              · simp only [hL, ↓reduceIte] at hu1_sig
                exact btInnerMem_to_sig (btInnerMem_mono (by omega) hu1_sig.2.2.2)
            have hma2 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) u1 u2 := by
              by_cases hA : h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1
              · simp only [hA] at hu2_mem
                exact hu2_mem.2.2.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
              · simp only [hA, ↓reduceIte] at hu2_mem
                exact MemAlignedEqOutside.of_all hu2_mem
            exact (hma1.trans hma2).trans (btInnerMem_to_sig hma_u23)
        -- 4. Right subtree (h', 2*b + 1)
        have hRight := ih (2 * b + 1) u3 (by omega) h2b1_le hu3_pc
          (by rw [hregs_u13 .x8 (by decide), hs0]) (by rw [hregs_u13 .x9 (by decide), hs1])
          (by rw [hregs_u13 .x18 (by decide), hs2]) (by rw [hregs_u13 .x19 (by decide), hs3])
          (by rw [hregs_u13 .x21 (by decide), hs5])
          (by rw [hu3_22, hleaf_adv])
          (by rw [hregs_u13 .x23 (by decide), hs7])
          (by exact (hma_su3_sig 16#64 (by decide) (by intro r hr; simp [btInnerMem] at hr; rw [show (16#64 : Word).toNat = 16 from rfl]; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)).trans hsk0)
          (by exact (hma_su3_sig 24#64 (by decide) (by intro r hr; simp [btInnerMem] at hr; rw [show (24#64 : Word).toNat = 24 from rfl]; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)).trans hsk1)
          (by cases targetLeaf with
              | none => cases saveV with | none => rw [hregs_u13 .x20 (by decide)]; exact htgt | some _ => cases htgt
              | some tl =>
                cases saveV with
                | none => cases htgt
                | some vf =>
                  rcases htgt with ⟨htl, hs4, hvf, hdig, hsig, hhz⟩
                  refine ⟨htl, by rw [hregs_u13 .x20 (by decide), hs4], hvf, ?_, hsig, fun hdivR => ?_⟩
                  · intro ci hci
                    rw [hma_su3_sig.getByte
                      (by intro r hr; simp [btInnerMem] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
                      _ (by intro r hr; simp [btInnerMem] at hr
                            rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                              bv_ofNat_toNat_of_lt (by omega)]
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
                    exact hdig ci hci
                  · have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivR]; omega
                    have hneL : ¬ (tl / 2 ^ h' = 2 * b) := by omega
                    simp only [hneL, ↓reduceIte] at hu1_sig
                    have hA : h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1 :=
                      ⟨by omega, ((nat_xor1_eq_even _ _).mpr hdivR).symm⟩
                    simp only [hA] at hu2_mem
                    have hhz1 : SigHiZero u1 sigBase (sigBase + L + h') :=
                      hu1_sig.2.2.1.preserves_sigHiZero (by omega) (fun _ _ _ => by omega)
                        (fun idx h1 h2 => hhz hdivP idx h1 (by omega))
                    have hhz2 : SigHiZero u2 sigBase (sigBase + L + h') :=
                      hu2_mem.2.1.preserves_sigHiZero (by omega) (fun idx _ h2 => by left; omega) hhz1
                    exact hsr_u23_empty.preserves_sigHiZero (by omega) (fun _ _ _ => by omega) hhz2)
        have hPreRight := SimRun.steps_then (Steps.of_eq (hstA1.trans hstPush) rfl rfl) hRight
        -- 5. Bind Right -> (AuthR + Merge)
        refine (SimRun.bind
          (ideal₂ := fun resR => do
            let ans ← hQuery (wireH isWct layer tree b (h' + 1) resL.1 resR.1)
            let root := ansNode ans
            match targetLeaf with
            | none => pure (root, [], [])
            | some tl =>
                if tl / 2 ^ h' = 2 * b then pure (root, resL.2.1 ++ [resR.1], resL.2.2)
                else if tl / 2 ^ h' = 2 * b + 1 then pure (root, resR.2.1 ++ [resL.1], resR.2.2)
                else pure (root, [], []))
          (m₂ := 25 + 48)
          (P₂ := fun _ resR _ t res c3 =>
            t.pc = base + BitVec.ofNat 64 (4 * 151) ∧
            t.getReg .x14 = nodeLo0 res.1 ∧
            t.getReg .x15 = nodeLo1 res.1 ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ (h' + 1) - 1) ∧
            t.getReg .x24 = BitVec.ofNat 64 (h' + 1) ∧
            t.getReg .x25 = BitVec.ofNat 64 b ∧
            t.getReg .x26 = BitVec.ofNat 64 L ∧
            (match targetLeaf with
              | none =>
                  res.2.1 = [] ∧ res.2.2 = [] ∧
                  SigRegionPreserved sigBase sigBase s t ∧
                  MemAlignedEqOutside (btInnerMem (h' + 1)) s t
              | some tl =>
                  if tl / 2 ^ (h' + 1) = b then
                    res.2.1.length = h' + 1 ∧
                    AuthHolds t sigBase L res.2.1 ∧
                    res.2.2.length = L ∧
                    SavedHolds t sigBase res.2.2 ∧
                    SigRegionPreserved sigBase (sigBase + L + (h' + 1)) s t ∧
                    MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t
                  else
                    res.2.1 = [] ∧ res.2.2 = [] ∧
                    SigRegionPreserved sigBase sigBase s t ∧
                    MemAlignedEqOutside (btInnerMem (h' + 1)) s t) ∧
            RegsPreserved btSubtreeClob s t ∧
            c3.cycles ≤ 25 + 180)
          hPreRight (fun u4 resR _ ⟨_, ⟨hu4_pc, hu4_14, hu4_15, hu4_16, hu4_22, hu4_24, hu4_25, hu4_26, hu4_sig, hregsR, _⟩, _, _⟩ _ => by
            have hregs_su4 : RegsPreserved btSubtreeClob s u4 :=
              hregs_u13.trans hregsR (fun _ h => h) (fun _ h => h)
            -- 6. Auth check on right child (lvl = h', nodeIdx = 2*b + 1)
            obtain ⟨ka2, u5, hka2, hstA2, hu5_pc, hregsA2, hu5_mem⟩ :=
              btClimbAuth_spec lay height h' (2 * b + 1) sigBase L resR.1 targetLeaf hWriter hh (by omega) h2b1_lt hL_le21
                u4 hu4_pc
                (by rw [hregs_su4 .x19 (by decide), hs3])
                (by rw [hregs_su4 .x21 (by decide), hs5])
                hu4_24 hu4_25 hu4_26 hu4_14 hu4_15 hu4_16
                (by cases targetLeaf with
                    | none => cases saveV with | none => rw [hregs_su4 .x20 (by decide)]; exact htgt | some _ => cases htgt
                    | some tl =>
                      cases saveV with
                      | none => cases htgt
                      | some vf =>
                        rcases htgt with ⟨htl, hs4, _, _, hsig, hhz⟩
                        refine ⟨htl, by rw [hregs_su4 .x20 (by decide), hs4], hsig, fun _ hxor => ?_⟩
                        have hdivL : tl / 2 ^ h' = 2 * b := (nat_xor1_eq_odd _ _).mp hxor.symm
                        have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivL]; omega
                        have hneR : ¬ (tl / 2 ^ h' = 2 * b + 1) := by omega
                        have hnotA1 : ¬ (h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1) := by
                          intro ⟨_, hx⟩; have := (nat_xor1_eq_even _ _).mp hx.symm; omega
                        simp only [hdivL, ↓reduceIte] at hu1_sig
                        simp only [hnotA1, ↓reduceIte] at hu2_mem
                        simp only [hneR, ↓reduceIte] at hu4_sig
                        have hhz1 : SigHiZero u1 (sigBase + L + h') (sigBase + L + h' + 1) :=
                          hu1_sig.2.2.2.2.1.preserves_sigHiZero (by omega) (fun _ h1 _ => by right; omega)
                            (fun idx h1 h2 => hhz hdivP idx (by omega) (by omega))
                        have hhz2 : SigHiZero u2 (sigBase + L + h') (sigBase + L + h' + 1) := fun idx h1 h2 => by
                          unfold MachineState.getByte; rw [hu2_mem]; exact hhz1 idx h1 h2
                        have hhz3 : SigHiZero u3 (sigBase + L + h') (sigBase + L + h' + 1) :=
                          hsr_u23_empty.preserves_sigHiZero (by omega) (fun _ _ _ => by omega) hhz2
                        exact hu4_sig.2.2.1.preserves_sigHiZero (by omega) (fun _ _ _ => by omega) hhz3)
            -- 7. TSTACK[h'] still holds resL.1 at u5!
            have hstk_u5 : u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h')) = nodeLo0 resL.1 ∧
                u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + 8)) = nodeLo1 resL.1 ∧
                u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + 16)) = BitVec.ofNat 64 (nodeHiBit resL.1) := by
              have hma_u35 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h') u3 u5 := by
                have hma_u34 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h') u3 u4 := by
                  cases targetLeaf with
                  | none => exact btInnerMem_to_sig hu4_sig.2.2.2
                  | some tl =>
                    by_cases hR : tl / 2 ^ h' = 2 * b + 1
                    · simp only [hR, ↓reduceIte] at hu4_sig; exact hu4_sig.2.2.2.2.2
                    · simp only [hR, ↓reduceIte] at hu4_sig; exact btInnerMem_to_sig hu4_sig.2.2.2
                have hma_u45 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h') u4 u5 := by
                  cases targetLeaf with
                  | none => exact MemAlignedEqOutside.of_all hu5_mem
                  | some tl =>
                    by_cases hA : h' < height ∧ 2 * b + 1 = (tl / 2 ^ h') ^^^ 1
                    · simp only [hA] at hu5_mem
                      exact hu5_mem.2.2.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
                    · simp only [hA, ↓reduceIte] at hu5_mem
                      exact MemAlignedEqOutside.of_all hu5_mem
                exact hma_u34.trans hma_u45
              have hpres : ∀ off : Nat, off ∈ [0, 8, 16] →
                  u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + off)) =
                    u3.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + off)) := by
                intro off hoff
                have hoff_le : off ≤ 16 ∧ off % 8 = 0 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
                have htn : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + off)).toNat = 0x1800 + 32 * h' + off := by
                  rw [show ADDR_TSTACK = BitVec.ofNat 64 0x1800 from rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega)]; omega
                exact hma_u35 _ (by omega) (by
                  intro r hr; simp [btInnerMem] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
              exact ⟨by simpa using (hpres 0 (by simp)).trans hu3_stk0,
                     (hpres 8 (by simp)).trans hu3_stk8,
                     (hpres 16 (by simp)).trans hu3_stk16⟩
            -- 8. Merge left and right (idx 163..165, 174..218 -> 155)
            have hregs_su5 : RegsPreserved btSubtreeClob s u5 :=
              hregs_su4.trans hregsA2 (fun _ h => h) (by decide)
            have hMerge := btClimbMerge_spec lay isWct layer tree height h' b resL.1 resR.1 hl hh (by omega) hb_lt
              u5 hu5_pc
              (by rw [hregs_su5 .x8 (by decide), hs0]) (by rw [hregs_su5 .x9 (by decide), hs1])
              (by rw [hregs_su5 .x18 (by decide), hs2]) (by rw [hregs_su5 .x19 (by decide), hs3])
              (by rw [hregsA2 .x24 (by decide), hu4_24])
              (by rw [hregsA2 .x25 (by decide), hu4_25])
              (by rw [hregsA2 .x14 (by decide), hu4_14])
              (by rw [hregsA2 .x15 (by decide), hu4_15])
              (by rw [hregsA2 .x16 (by decide), hu4_16])
              hstk_u5.1 hstk_u5.2.1 hstk_u5.2.2
            have hMergeRun := SimRun.steps_then hstA2 hMerge
            let mkOut : BitVec 256 → Node × List Node × List Node := fun ans =>
              let root := ansNode ans
              match targetLeaf with
              | none => (root, [], [])
              | some tl =>
                  if tl / 2 ^ h' = 2 * b then (root, resL.2.1 ++ [resR.1], resL.2.2)
                  else if tl / 2 ^ h' = 2 * b + 1 then (root, resR.2.1 ++ [resL.1], resR.2.2)
                  else (root, [], [])
            have hMergeMap := SimRun.map mkOut hMergeRun
            rw [show (do let ans ← hQuery (wireH isWct layer tree b (h' + 1) resL.1 resR.1)
                         match targetLeaf with
                         | none => pure (ansNode ans, [], [])
                         | some tl =>
                             if tl / 2 ^ h' = 2 * b then pure (ansNode ans, resL.2.1 ++ [resR.1], resL.2.2)
                             else if tl / 2 ^ h' = 2 * b + 1 then pure (ansNode ans, resR.2.1 ++ [resL.1], resR.2.2)
                             else pure (ansNode ans, [], [])) =
                mkOut <$> hQuery (wireH isWct layer tree b (h' + 1) resL.1 resR.1) by
              rw [map_eq_pure_bind]
              congr 1; funext ans
              cases targetLeaf with
              | none => rfl
              | some tl => dsimp only [mkOut]; split_ifs <;> rfl]
            refine hMergeMap.conseq (m₂ := 25 + 48) (by omega) ?_
            rintro t res c3 ⟨ans, ⟨cm, ⟨htpc, ht24, ht25, ht14, ht15, ht16, hregsM, hmemM, hcycm⟩, _, rfl⟩, rfl⟩ _
            have hsr_u5t_empty : SigRegionPreserved 0 0 u5 t :=
              SigRegionPreserved.of_memEqOutside hmemM (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
            have hma_u5t : MemAlignedEqOutside (btInnerMem (h' + 1)) u5 t :=
              (MemAlignedEqOutside.of_memEqOutside hmemM).mono_ranges (fun r hr a ha => by
                simp at hr; rcases hr with rfl | rfl
                · have := ha (0x1000, 0x1180) (by simp [btInnerMem]); omega
                · exact ha (0x1200, 0x1220) (by simp [btInnerMem]))
            have ht22 : t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ (h' + 1) - 1) := by
              rw [hregsM .x22 (by decide), hregsA2 .x22 (by decide), hu4_22]
              congr 1; rw [pow_succ']; ring_nf
            have ht26 : t.getReg .x26 = BitVec.ofNat 64 L := by
              rw [hregsM .x26 (by decide), hregsA2 .x26 (by decide), hu4_26]
            have hregs_all : RegsPreserved btSubtreeClob s t :=
              hregs_su5.trans hregsM (fun _ h => h) (by decide)
            have hcyc3 : (ExecCost.mk ka2 ka2 0 0 |>.add cm).cycles ≤ 25 + 180 := by
              simp only [ExecCost.add]; omega
            have hmk1 : (mkOut ans).1 = ansNode ans := by
              dsimp only [mkOut]; cases targetLeaf <;> (dsimp only; try split_ifs) <;> rfl
            refine ⟨htpc, by rw [hmk1]; exact ht14, by rw [hmk1]; exact ht15, by rw [hmk1]; exact ht16,
              ht22, ht24, ht25, ht26, ?_, hregs_all, hcyc3⟩
            -- Case split on targetLeaf and (tl / 2^h')!
            cases targetLeaf with
            | none =>
              have hsr12 : SigRegionPreserved sigBase sigBase u1 u2 :=
                SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu2_mem a) (by intro r hr; cases hr)
              have hsr23 : SigRegionPreserved sigBase sigBase u2 u3 :=
                hsr_u23_empty.mono (fun _ h1 h2 => by omega)
              have hsr45 : SigRegionPreserved sigBase sigBase u4 u5 :=
                SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu5_mem a) (by intro r hr; cases hr)
              have hsr5t : SigRegionPreserved sigBase sigBase u5 t :=
                hsr_u5t_empty.mono (fun _ h1 h2 => by omega)
              have hma1 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu1_sig.2.2.2
              have hma4 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu4_sig.2.2.2
              exact ⟨rfl, rfl,
                ((((hu1_sig.2.2.1.trans hsr12).trans hsr23).trans hu4_sig.2.2.1).trans hsr45).trans hsr5t,
                ((((hma1.trans (MemAlignedEqOutside.of_all hu2_mem)).trans hma_u23).trans hma4).trans
                  (MemAlignedEqOutside.of_all hu5_mem)).trans hma_u5t⟩
            | some tl =>
              dsimp only [mkOut]
              by_cases hdivL : tl / 2 ^ h' = 2 * b
              · -- Case 2: target in LEFT subtree; right child saved at slot sigBase + L + h'
                have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivL]; omega
                have hneR : ¬ (tl / 2 ^ h' = 2 * b + 1) := by omega
                have hnotA1 : ¬ (h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1) := by
                  intro ⟨_, hx⟩; have := (nat_xor1_eq_even _ _).mp hx.symm; omega
                have hA2 : h' < height ∧ 2 * b + 1 = (tl / 2 ^ h') ^^^ 1 :=
                  ⟨by omega, ((nat_xor1_eq_odd _ _).mpr hdivL).symm⟩
                simp only [hdivL, hdivP, ↓reduceIte] at hu1_sig ⊢
                simp only [hnotA1, ↓reduceIte] at hu2_mem
                simp only [hneR, ↓reduceIte] at hu4_sig
                simp only [hA2] at hu5_mem
                rcases hu1_sig with ⟨hlenAL, hauthL, hlenSL, hsavedL, hsr1, hma1⟩
                rcases hu4_sig with ⟨_, _, hsr4, hma4⟩
                rcases hu5_mem with ⟨hsn5, hsr5, hma5⟩
                have hsr_u14 : SigRegionPreserved sigBase sigBase u1 u4 :=
                  ((SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu2_mem a) (by intro r hr; cases hr)).trans
                    (hsr_u23_empty.mono (fun _ h1 h2 => by omega))).trans hsr4
                have hsr_u1t_hi : SigRegionPreserved (sigBase + L + h') (sigBase + L + h' + 1) u1 t :=
                  ((hsr_u14.mono (fun _ h1 h2 => by omega)).trans hsr5).trans
                    (hsr_u5t_empty.mono (fun _ h1 h2 => by omega))
                have hsr_st : SigRegionPreserved sigBase (sigBase + L + (h' + 1)) s t :=
                  (hsr1.mono (fun _ h1 h2 => by omega)).trans (hsr_u1t_hi.mono (fun _ h1 h2 => by omega))
                have hma_st : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t :=
                  ((hma_su3_sig.trans (btInnerMem_to_sig (btInnerMem_mono (by omega) hma4))).trans
                    (hma5.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp)))).trans
                    (btInnerMem_to_sig hma_u5t)
                have hsig_le : sigBase + L + height ≤ TOTAL_NODES := by
                  cases saveV with | none => cases htgt | some _ => exact htgt.2.2.2.2.1
                refine ⟨by simp [hlenAL], ?_, hlenSL, ?_, hsr_st, hma_st⟩
                · intro i hi
                  simp only [List.length_append, List.length_singleton, hlenAL] at hi
                  by_cases hilt : i < h'
                  · have hi' : i < resL.2.1.length := by omega
                    rw [List.getElem_append_left hi']
                    exact hsr_u1t_hi.preserves_sigNodeAt (by omega) (by left; omega) (hauthL i hi')
                  · have heq : i = h' := by omega
                    have hget : (resL.2.1 ++ [resR.1])[i]'(by simp [hlenAL, heq]) = resR.1 := by
                      subst heq; simp [hlenAL]
                    rw [hget, heq]
                    exact hsr_u5t_empty.preserves_sigNodeAt (by omega) (by omega) hsn5
                · intro i hi
                  have hiL : i < L := by change resL.2.2.length = L at hlenSL; omega
                  exact hsr_u1t_hi.preserves_sigNodeAt (by omega) (by left; omega) (hsavedL i hi)
              · by_cases hdivR : tl / 2 ^ h' = 2 * b + 1
                · -- Case 3: target in RIGHT subtree; left child saved at slot sigBase + L + h'
                  have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivR]; omega
                  have hA1 : h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1 :=
                    ⟨by omega, ((nat_xor1_eq_even _ _).mpr hdivR).symm⟩
                  have hnotA2 : ¬ (h' < height ∧ 2 * b + 1 = (tl / 2 ^ h') ^^^ 1) := by
                    intro ⟨_, hx⟩; have := (nat_xor1_eq_odd _ _).mp hx.symm; omega
                  simp only [hdivL, ↓reduceIte] at hu1_sig ⊢
                  simp only [hdivR, ↓reduceIte] at hu4_sig ⊢
                  simp only [hdivP, ↓reduceIte]
                  simp only [hA1] at hu2_mem
                  simp only [hnotA2, ↓reduceIte] at hu5_mem
                  rcases hu1_sig with ⟨_, _, hsr1, _⟩
                  rcases hu2_mem with ⟨hsn2, hsr2, _⟩
                  rcases hu4_sig with ⟨hlenAR, hauthR, hlenSR, hsavedR, hsr4, hma4⟩
                  have hsr_u23 : SigRegionPreserved sigBase (sigBase + L + h') u2 u3 :=
                    hsr_u23_empty.mono (fun _ h1 h2 => by omega)
                  have hsr_u4t : SigRegionPreserved 0 0 u4 t :=
                    (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu5_mem a) (by intro r hr; cases hr)).trans
                      hsr_u5t_empty
                  have hsr_u2t : SigRegionPreserved sigBase (sigBase + L + h') u2 t :=
                    (hsr_u23.trans hsr4).trans (hsr_u4t.mono (fun _ h1 h2 => by omega))
                  have hsr_st : SigRegionPreserved sigBase (sigBase + L + (h' + 1)) s t :=
                    ((hsr1.mono (fun _ h1 h2 => by omega)).trans (hsr2.mono (fun _ h1 h2 => by omega))).trans
                      (hsr_u2t.mono (fun _ h1 h2 => by omega))
                  have hma_st : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t :=
                    ((hma_su3_sig.trans (btInnerMemSig_mono (by omega) hma4)).trans
                      (MemAlignedEqOutside.of_all hu5_mem)).trans (btInnerMem_to_sig hma_u5t)
                  have hsig_le : sigBase + L + height ≤ TOTAL_NODES := by
                    cases saveV with | none => cases htgt | some _ => exact htgt.2.2.2.2.1
                  refine ⟨by simp [hlenAR], ?_, hlenSR, ?_, hsr_st, hma_st⟩
                  · intro i hi
                    simp only [List.length_append, List.length_singleton, hlenAR] at hi
                    by_cases hilt : i < h'
                    · have hi' : i < resR.2.1.length := by omega
                      rw [List.getElem_append_left hi']
                      exact hsr_u4t.preserves_sigNodeAt (by omega) (by omega) (hauthR i hi')
                    · have heq : i = h' := by omega
                      have hget : (resR.2.1 ++ [resL.1])[i]'(by simp [hlenAR, heq]) = resL.1 := by
                        subst heq; simp [hlenAR]
                      rw [hget, heq]
                      exact hsr_u2t.preserves_sigNodeAt (by omega) (by right; omega) hsn2
                  · intro i hi
                    have hiL : i < L := by change resR.2.2.length = L at hlenSR; omega
                    exact hsr_u4t.preserves_sigNodeAt (by omega) (by omega) (hsavedR i hi)
                · -- Case 1: target OUTSIDE both subtrees
                  have hneP : ¬ (tl / 2 ^ (h' + 1) = b) := by rw [hdiv_step]; omega
                  have hnotA1 : ¬ (h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1) := by
                    intro ⟨_, hx⟩; exact hdivR ((nat_xor1_eq_even _ _).mp hx.symm)
                  have hnotA2 : ¬ (h' < height ∧ 2 * b + 1 = (tl / 2 ^ h') ^^^ 1) := by
                    intro ⟨_, hx⟩; exact hdivL ((nat_xor1_eq_odd _ _).mp hx.symm)
                  simp only [hdivL, hdivR, hneP, ↓reduceIte] at hu1_sig hu4_sig ⊢
                  simp only [hnotA1, ↓reduceIte] at hu2_mem
                  simp only [hnotA2, ↓reduceIte] at hu5_mem
                  have hsr12 : SigRegionPreserved sigBase sigBase u1 u2 :=
                    SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu2_mem a) (by intro r hr; cases hr)
                  have hsr23 : SigRegionPreserved sigBase sigBase u2 u3 :=
                    hsr_u23_empty.mono (fun _ h1 h2 => by omega)
                  have hsr45 : SigRegionPreserved sigBase sigBase u4 u5 :=
                    SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu5_mem a) (by intro r hr; cases hr)
                  have hsr5t : SigRegionPreserved sigBase sigBase u5 t :=
                    hsr_u5t_empty.mono (fun _ h1 h2 => by omega)
                  have hma1 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu1_sig.2.2.2
                  have hma4 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu4_sig.2.2.2
                  exact ⟨trivial, trivial,
                    ((((hu1_sig.2.2.1.trans hsr12).trans hsr23).trans hu4_sig.2.2.1).trans hsr45).trans hsr5t,
                    ((((hma1.trans (MemAlignedEqOutside.of_all hu2_mem)).trans hma_u23).trans hma4).trans
                      (MemAlignedEqOutside.of_all hu5_mem)).trans hma_u5t⟩)).conseq
          (m₂ := 25 + 13 + subtreeMaxSteps isWct h' + 25 + 48) (by omega) ?_
        rintro t res c₂ ⟨u4, resR, cR, c3, ⟨cR', ⟨_, _, _, _, _, _, _, _, _, _, hcycR⟩, _, rfl⟩, _,
          ⟨htpc, ht14, ht15, ht16, ht22, ht24, ht25, ht26, htsig, hregs_all, hcyc3⟩, _, rfl⟩ _
        refine ⟨htpc, ht14, ht15, ht16, ht22, ht24, ht25, ht26, by cases targetLeaf <;> exact htsig, hregs_all, ?_⟩
        simp only [ExecCost.add]; omega)).conseq
      (m₂ := subtreeMaxSteps isWct (h' + 1)) (by have := subtreeMaxSteps_succ isWct h'; omega) ?_
    rintro t res cost ⟨u1, resL, cL, c₂, ⟨_, _, _, _, _, _, _, _, _, _, hcycL⟩, _,
      ⟨htpc, ht14, ht15, ht16, ht22, ht24, ht25, ht26, htsig, hregs_all, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, ht22, ht24, ht25, ht26, by cases targetLeaf <;> exact htsig, hregs_all, ?_⟩
    have := subtreeMaxCycles_succ isWct h'
    simp only [ExecCost.add]; omega

/-! ### 4.6 Exported `buildTree_spec` (Full Subroutine Prologue + Treehash + Epilogue + Ret) -/

private theorem memEval_cons_ne (s : MachineState) (a : Addr) (v : E) (rest : List (Addr × E)) (x : Word)
    (hne : x ≠ a.eval s) : memEval s ((a, v) :: rest) x = memEval s rest x := by
  simp [memEval, hne]

private theorem memEval_cons_eq (s : MachineState) (a : Addr) (v : E) (rest : List (Addr × E)) (x : Word)
    (heq : x = a.eval s) : memEval s ((a, v) :: rest) x = v.eval s := by
  simp [memEval, heq]

/-- Complete verified specification of the shared `build_tree` RV64IM subroutine (for both
    `keygenImage` via `buildTreeLayout_keygen` and `signImage` via `buildTreeLayout_sign`). -/
theorem buildTree_spec {image : Image} {base rcBase wsnBase : Word} {v21 : Bool}
    (lay : BuildTreeLayout image base rcBase wsnBase v21)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree height sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hWriter : WriterFor image wsnBase targetLeaf)
    (hv : VariantOk v21 isWct layer)
    (hl : layer < 16) (hh : height ≤ 12)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 7))
    (hsp_lo : 0x2000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (htgt : match targetLeaf, saveV with
      | none, none => s.getReg .x20 = 0xffffffffffffffff#64
      | some tl, some vf =>
          tl < 2 ^ height ∧
          s.getReg .x20 = BitVec.ofNat 64 tl ∧
          (∀ ci < leafL isWct layer, vf ci ≤ leafMaxStep isWct layer) ∧
          (∀ ci < leafL isWct layer,
            (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
          sigBase + leafL isWct layer + height ≤ TOTAL_NODES ∧
          SigHiZero s sigBase (sigBase + leafL isWct layer + height)
      | _, _ => False) :
    SimRun image s (treehashM isWct skSeed layer tree targetLeaf saveV height 0)
      (46 + subtreeMaxSteps isWct height)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved buildTreeClob s t ∧
        (match targetLeaf with
          | none =>
              res.2.1 = [] ∧ res.2.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemAlignedEqOutside (((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat) :: btScratchMem) s t
          | some _ =>
              res.2.1.length = height ∧
              AuthHolds t sigBase (leafL isWct layer) res.2.1 ∧
              res.2.2.length = leafL isWct layer ∧
              SavedHolds t sigBase res.2.2 ∧
              SigRegionPreserved sigBase (sigBase + leafL isWct layer + height) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0E50) ::
                ((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat) :: btScratchMem) s t) ∧
        cost.cycles ≤ 46 + subtreeMaxCycles isWct height) := by
  let L := leafL isWct layer
  have hL_le21 : L ≤ 21 := leafL_le21 isWct layer
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffc0#64
  have hsp1_eq : sp1 = BitVec.ofNat 64 (sp0.toNat - 64) := bv_add_neg64 (by omega)
  have hsp1_tn : sp1.toNat = sp0.toNat - 64 := by
    rw [hsp1_eq, bv_ofNat_toNat_of_lt (by have := sp0.isLt; omega)]
  have hsubPro : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) btBlkPrologue :=
    lay.seg0_sub 7 4 (by decide) (by rw [btSeg0_len]; omega)
  have hsubNA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) btBlkNoAuth0 :=
    CodeAt.sub_off lay.hSeg3 58 1 (by rw [btSeg3_len]; omega)
  have hsubEpi : CodeAt image (base + BitVec.ofNat 64 (4 * 214)) btBlkEpilogue :=
    CodeAt.sub_off lay.hSeg3 113 1 (by rw [btSeg3_len]; omega)
  have hret_code : btSeg3[114]? = some 0x00008067#32 := rfl
  -- 1. Prologue (idx 0..10 -> 11)
  have hsp_off_tn : ∀ off : Nat, off ≤ 56 → off % 8 = 0 →
      (sp1 + BitVec.ofNat 64 off).toNat = sp0.toNat - 64 + off := by
    intro off hoff hmod
    rw [hsp1_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by have := sp0.isLt; omega)]
  have hsp_sub : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → k ≤ 64 →
      (sp0 + c).toNat = sp0.toNat - k := by
    intro c k hc hk
    have hw := sp0.isLt
    rw [BitVec.toNat_add]
    omega
  have hsp_ne : ∀ (c₁ c₂ : Word), c₁ ≠ c₂ → s.getReg .x2 + c₁ ≠ s.getReg .x2 + c₂ :=
    fun c₁ c₂ hne heq => hne ((BitVec.add_right_inj (s.getReg .x2)).mp heq)
  have hoblPro : btSymPrologue.res.obligs s := by
    rw [Result.obligs, Oblig.all_iff]
    intro o ho
    simp only [btSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    have hav : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → k ≤ 64 → k % 8 = 0 →
        accessValid (sp0 + c) 8 = true := fun c k hc hk hmk =>
      accessValid_of_nat _ 8 (by rw [hsp_sub c k hc hk]; omega) (by rw [hsp_sub c k hc hk]; omega)
    rcases ho with rfl
    simp only [Oblig.holds, Addr.eval, E.eval]
    exact hav 0xfffffffffffffff8#64 8 rfl (by decide) (by decide)
  have hstPro : Steps image s 4 4 _ := symRun_reloc btSymPrologue btIndepPrologue hsubPro s hpc hoblPro
  set s1 := btSymPrologue.res.st.toState s (btSymPrologue.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have hregsPro : RegsPreserved [.x2, .x22, .x23] s s1 :=
    (SymState.regsPreserved btPresPrologue s _).mono (by decide)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [s1, SymState.toState_pc, btSymPrologue.res, E.eval]
    exact bv_reloc_idx base 7 4
  have hs1_sp : s1.getReg .x2 = sp0 := by
    simp [s1, btSymPrologue.res, RegFile.get, E.eval, sp0]
  have hs1_s6 : s1.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ height) := by
    simp [s1, btSymPrologue.res, RegFile.get, E.eval]
  have hs1_s7 : s1.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    simp only [s1, SymState.toState_getReg, btSymPrologue.res, RegFile.get, E.eval, BinOp.eval, hs3]
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : height < 64), bv_ofNat_one_shl]
  have hmemPro_out : MemEqOutside [(sp0.toNat - 64, sp0.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h1 := ha (sp0.toNat - 64, sp0.toNat) (by simp)
    simp only [btSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    simp only [Addr.eval, E.eval]; intro heq; rw [show s.getReg .x2 = sp0 from rfl] at heq; rw [heq] at h1
    have := hsp_sub 0xfffffffffffffff8#64 8 rfl (by decide); omega
  have he56 : sp1 + BitVec.ofNat 64 56 = s.getReg .x2 + 0xfffffffffffffff8#64 := by
    dsimp only [sp1, sp0]; rw [BitVec.add_assoc]; rfl
  have hs1_stk : s1.getMem (sp1 + BitVec.ofNat 64 56) = s.getReg .x1 := by
    rw [he56]; dsimp only [s1]; rw [SymState.toState_getMem]
    dsimp only [btSymPrologue.res]
    exact memEval_cons_eq _ _ _ _ _ rfl
  have hsr_pro_empty : SigRegionPreserved 0 0 s s1 :=
    SigRegionPreserved.of_memEqOutside hmemPro_out (by intro r hr; simp at hr; subst hr; omega)
  -- 2. Full subtree treehashM height 0
  have hSub := btSubtree_spec lay isWct skSeed layer tree height sigBase targetLeaf saveV hWriter hv hl hh
    height 0 s1 le_rfl (by simp) hpc1
    (by rw [hregsPro .x8 (by decide), hs0]) (by rw [hregsPro .x9 (by decide), hs1])
    (by rw [hregsPro .x18 (by decide), hs2]) (by rw [hregsPro .x19 (by decide), hs3])
    (by rw [hregsPro .x21 (by decide), hs5]) hs1_s6 hs1_s7
    (by rw [hmemPro_out 16#64 (by intro r hr; simp at hr; subst hr; left; simp; omega), hsk0])
    (by rw [hmemPro_out 24#64 (by intro r hr; simp at hr; subst hr; left; simp; omega), hsk1])
    (by cases targetLeaf with
        | none => cases saveV with | none => rw [hregsPro .x20 (by decide)]; exact htgt | some _ => cases htgt
        | some tl =>
          cases saveV with
          | none => cases htgt
          | some vf =>
            rcases htgt with ⟨htl, hs4, hvf, hdig, hsig, hhz⟩
            refine ⟨htl, by rw [hregsPro .x20 (by decide), hs4], hvf, ?_, hsig,
              fun _ => hsr_pro_empty.preserves_sigHiZero hsig (fun _ _ _ => by omega) hhz⟩
            intro ci hci
            have hmaPro := MemAlignedEqOutside.of_memEqOutside hmemPro_out
            rw [hmaPro.getByte (by intro r hr; simp at hr; subst hr; omega)
              _ (by intro r hr; simp at hr; subst hr; left
                    rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hdig ci hci)
  have hPart1 := SimRun.steps_then hstPro hSub
  -- 3. Bind subtree -> root exit (idx 155..163 -> 221) + epilogue (221..228) + ret (229)
  rw [← bind_pure (treehashM isWct skSeed layer tree targetLeaf saveV height 0)]
  refine (SimRun.bind (ideal₂ := fun r => pure r) (m₂ := 35)
    (P₂ := fun _ res _ t r' c₂ =>
      r' = res ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      RegsPreserved buildTreeClob s t ∧
      (match targetLeaf with
        | none =>
            res.2.1 = [] ∧ res.2.2 = [] ∧
            SigRegionPreserved sigBase sigBase s t ∧
            MemAlignedEqOutside ((sp0.toNat - 64, sp0.toNat) :: btScratchMem) s t
        | some _ =>
            res.2.1.length = height ∧
            AuthHolds t sigBase L res.2.1 ∧
            res.2.2.length = L ∧
            SavedHolds t sigBase res.2.2 ∧
            SigRegionPreserved sigBase (sigBase + L + height) s t ∧
            MemAlignedEqOutside ((0x0060, 0x0E50) :: (sp0.toNat - 64, sp0.toNat) :: btScratchMem) s t) ∧
      c₂.cycles ≤ 35)
    hPart1 (fun u res _ ⟨_, ⟨hupc, hu14, hu15, hu16, _, hu24, hu25, hu26, husig, hregsS, _⟩, _, _⟩ _ => by
      have hregs_su : RegsPreserved (.x2 :: .x23 :: btSubtreeClob) s u :=
        hregsPro.trans hregsS (by decide) (by decide)
      -- 3a. Auth check at root (lvl = height -> no write, ≤ 25 steps, jumps to 163)
      obtain ⟨ka, u1, hka, hstA, hu1_pc, hregsA, hu1_mem⟩ :=
        btClimbAuth_spec lay height height 0 sigBase L res.1 targetLeaf hWriter hh le_rfl (by decide) hL_le21
          u hupc
          (by rw [hregs_su .x19 (by decide), hs3])
          (by rw [hregs_su .x21 (by decide), hs5])
          hu24 hu25 hu26 hu14 hu15 hu16
          (by cases targetLeaf with
              | none => cases saveV with | none => rw [hregs_su .x20 (by decide)]; exact htgt | some _ => cases htgt
              | some tl =>
                cases saveV with
                | none => cases htgt
                | some vf =>
                  rcases htgt with ⟨htl, hs4, _, _, hsig, _⟩
                  exact ⟨htl, by rw [hregs_su .x20 (by decide), hs4], hsig, fun hlt _ => by omega⟩)
      have hu1_mem_all : ∀ a, u1.getMem a = u.getMem a := by
        cases targetLeaf with
        | none => exact hu1_mem
        | some tl => simpa using hu1_mem
      -- 3b. beq s8, s3, bt_tree_done (idx 163 -> 221)
      have hstDone : Steps image u1 1 1 _ := symRun_reloc btSymNoAuth0 btIndepNoAuth0 hsubNA0 u1 hu1_pc trivial
      set u2 := btSymNoAuth0.res.st.toState u1
        (btSymNoAuth0.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
      have hregsDone : RegsPreserved [] u1 u2 := SymState.regsPreserved btPresNoAuth0 u1 _
      have hmemDone : ∀ a, u2.getMem a = u.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilNoAuth0 u1 _ a).trans (hu1_mem_all a)
      have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 214) := by
        simp only [u2, SymState.toState_pc, btSymNoAuth0.res, E.eval, CmpOp.eval,
          hregsA .x24 (by decide), hregsA .x19 (by decide), hregs_su .x19 (by decide), hu24, hs3,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 159 55
      have hu2_sp : u2.getReg .x2 = sp0 := by
        rw [hregsDone .x2 (by simp), hregsA .x2 (by decide), hregsS .x2 (by decide), hs1_sp]
      -- 3c. Stack frame [sp0 - 64, sp0) preserved across s1 -> u -> u2!
      have hstk_u2 : ∀ off : Nat, off ≤ 56 → off % 8 = 0 →
          u2.getMem (sp1 + BitVec.ofNat 64 off) = s1.getMem (sp1 + BitVec.ofNat 64 off) := by
        intro off hoff hmod
        rw [hmemDone]
        have htn := hsp_off_tn off hoff hmod
        have hma_u : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem height) s1 u := by
          cases targetLeaf with
          | none => exact btInnerMem_to_sig husig.2.2.2
          | some tl =>
            have hdiv0 : tl / 2 ^ height = 0 := by
              cases saveV with
              | none => cases htgt
              | some _ => exact Nat.div_eq_of_lt htgt.1
            simp only [hdiv0, ↓reduceIte] at husig
            exact husig.2.2.2.2.2
        exact hma_u _ (by omega) (by
          intro r hr; simp [btInnerMem] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
      -- 3d. Epilogue (idx 221..228 -> 229)
      have hoblEpi : btSymEpilogue.res.obligs u2 := by
        rw [Result.obligs, Oblig.all_iff]
        intro o ho
        simp only [btSymEpilogue.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl
        simp only [Oblig.holds, Addr.eval, E.eval, hu2_sp]
        exact accessValid_of_nat _ 8 (by rw [hsp_sub 0xfffffffffffffff8#64 8 rfl (by decide)]; omega)
          (by rw [hsp_sub 0xfffffffffffffff8#64 8 rfl (by decide)]; omega)
      have hstEpi : Steps image u2 1 1 _ := symRun_reloc btSymEpilogue btIndepEpilogue hsubEpi u2 hu2_pc hoblEpi
      set u3 := btSymEpilogue.res.st.toState u2
        (btSymEpilogue.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 214) - 0x1000#64))
      have hregsEpi : RegsPreserved [.x1] u2 u3 :=
        SymState.regsPreserved btPresEpilogue u2 _
      have hmemEpi : ∀ a, u3.getMem a = u.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilEpilogue u2 _ a).trans (hmemDone a)
      have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 215) := by
        simp only [u3, SymState.toState_pc, btSymEpilogue.res, E.eval]
        exact bv_reloc_idx base 214 1
      -- 3e. Return
      have hstRet : Steps image u3 1 1 (u3.setPC (u3.getReg .x1 &&& ~~~1#64)) := by
        have hpc_off : u3.pc = (base + BitVec.ofNat 64 (4 * 101)) + BitVec.ofNat 64 (4 * 114) := by
          rw [hu3_pc, BitVec.add_assoc, bv_ofNat_add]
        exact Steps.of_ret lay.hSeg3 114 hret_code u3 hpc_off
      set t := u3.setPC (u3.getReg .x1 &&& ~~~1#64)
      have hmem_tu : ∀ a, t.getMem a = u.getMem a := fun a => by
        dsimp only [t]; rw [MachineState.getMem_setPC, hmemEpi a]
      have hu3_restored : u3.getReg .x1 = s.getReg .x1 ∧ u3.getReg .x2 = s.getReg .x2 := by
        refine ⟨?_, ?_⟩
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hu2_sp]
          have h0 := hstk_u2 56 (by decide) (by decide)
          have h1 := hs1_stk
          rw [he56] at h0 h1
          exact h0.trans h1
        · rw [hregsEpi .x2 (by decide), hu2_sp]
      have hregs_final : RegsPreserved buildTreeClob s t := by
        intro r hr
        dsimp only [t]; rw [MachineState.getReg_setPC]
        cases r with
        | x1 => exact hu3_restored.1
        | x2 => exact hu3_restored.2
        | x0 | x3 | x4 | x8 | x9 | x17 | x18 | x19 | x20 | x21 =>
          rw [hregsEpi _ (by decide), hregsDone _ (by simp), hregsA _ (by decide), hregs_su _ (by decide)]
        | x5 | x6 | x7 | x10 | x11 | x12 | x13 | x14 | x15 | x16 | x28 | x29 | x30 | x31
        | x22 | x23 | x24 | x25 | x26 | x27 =>
          exfalso; exact hr (by decide)
      have hTailSteps : Steps image u (ka + 3) (ka + 3) t :=
        Steps.of_eq (((hstA.trans hstDone).trans hstEpi).trans hstRet) (by omega) (by omega)
      refine (SimRun.of_steps_val res hTailSteps).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      have hsr_ut_empty : SigRegionPreserved 0 0 u t :=
        SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem_tu a) (by intro r hr; cases hr)
      refine ⟨rfl,
        by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hu3_restored.1],
        by dsimp only [t]; rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide),
             hregsDone .x14 (by simp), hregsA .x14 (by decide), hu14],
        by dsimp only [t]; rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide),
             hregsDone .x15 (by simp), hregsA .x15 (by decide), hu15],
        by dsimp only [t]; rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide),
             hregsDone .x16 (by simp), hregsA .x16 (by decide), hu16],
        hregs_final, ?_, by simp; omega⟩
      cases targetLeaf with
      | none =>
        rcases husig with ⟨h1, h2, hsr_u, hma_u⟩
        have hma_pro : MemAlignedEqOutside ((sp0.toNat - 64, sp0.toNat) :: btScratchMem) s s1 :=
          (MemAlignedEqOutside.of_memEqOutside hmemPro_out).mono_ranges
            (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
        have hma_sub : MemAlignedEqOutside ((sp0.toNat - 64, sp0.toNat) :: btScratchMem) s1 u :=
          hma_u.mono_ranges (fun r hr a ha => by
            simp [btInnerMem] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact ha (0x1000, 0x1180) (by simp [btScratchMem])
            · exact ha (0x1200, 0x1220) (by simp [btScratchMem])
            · have := ha (0x1800, 0x1C10) (by simp [btScratchMem]); omega
            · have := ha (0x1800, 0x1C10) (by simp [btScratchMem]); omega)
        exact ⟨h1, h2,
          ((hsr_pro_empty.mono (fun _ h1 h2 => by omega)).trans hsr_u).trans (hsr_ut_empty.mono (fun _ h1 h2 => by omega)),
          (hma_pro.trans hma_sub).trans (MemAlignedEqOutside.of_all hmem_tu)⟩
      | some tl =>
        have hdiv0 : tl / 2 ^ height = 0 := by
          cases saveV with | none => cases htgt | some _ => exact Nat.div_eq_of_lt htgt.1
        simp only [hdiv0, ↓reduceIte] at husig
        rcases husig with ⟨hlenA, hauth_u, hlenS, hsaved_u, hsr_u, hma_u⟩
        have hma_pro : MemAlignedEqOutside ((0x0060, 0x0E50) :: (sp0.toNat - 64, sp0.toNat) :: btScratchMem) s s1 :=
          (MemAlignedEqOutside.of_memEqOutside hmemPro_out).mono_ranges
            (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
        have hma_sub : MemAlignedEqOutside ((0x0060, 0x0E50) :: (sp0.toNat - 64, sp0.toNat) :: btScratchMem) s1 u :=
          hma_u.mono_ranges (fun r hr a ha => by
            simp [btInnerMem] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact ha (0x0060, 0x0E50) (by simp [btScratchMem])
            · exact ha (0x1000, 0x1180) (by simp [btScratchMem])
            · exact ha (0x1200, 0x1220) (by simp [btScratchMem])
            · have := ha (0x1800, 0x1C10) (by simp [btScratchMem]); omega
            · have := ha (0x1800, 0x1C10) (by simp [btScratchMem]); omega)
        refine ⟨hlenA, ?_, hlenS, ?_,
          ((hsr_pro_empty.mono (fun _ h1 h2 => by omega)).trans hsr_u).trans (hsr_ut_empty.mono (fun _ h1 h2 => by omega)),
          (hma_pro.trans hma_sub).trans (MemAlignedEqOutside.of_all hmem_tu)⟩
        · intro i hi
          have h := hauth_u i hi
          exact ⟨by rw [hmem_tu]; exact h.1, by rw [hmem_tu]; exact h.2.1,
                 by unfold MachineState.getByte; rw [hmem_tu]; exact h.2.2⟩
        · intro i hi
          have h := hsaved_u i hi
          exact ⟨by rw [hmem_tu]; exact h.1, by rw [hmem_tu]; exact h.2.1,
                 by unfold MachineState.getByte; rw [hmem_tu]; exact h.2.2⟩)).conseq
    (m₂ := 46 + subtreeMaxSteps isWct height) (by omega) ?_
  rintro t res cost ⟨u, r0, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, hcyc1⟩, _, rfl⟩, _,
    ⟨rfl, htpc, ht14, ht15, ht16, hregs, htsig, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, hregs, by cases targetLeaf <;> exact htsig, ?_⟩
  simp only [ExecCost.add]; omega

/-! ============================================================================
    SECTION 5: Complete `keygen` Verification (`keygen_output/compressions/calls/termination`)
    ============================================================================ -/

private def kgBlkPre  : List (BitVec 32) := (keygenCode.drop 0).take 3
private def kgBlkPost : List (BitVec 32) := (keygenCode.drop 4).take 4

shrincs_block kgSymPre  := symRun {} kgBlkPre 0x1000#64 8
shrincs_block kgSymPost := symRun {} kgBlkPost 0x1000#64 8

private theorem kgIndepPre  : allPcIndep kgBlkPre = true := rfl
private theorem kgIndepPost : allPcIndep kgBlkPost = true := rfl
private theorem kgPresPre   : regFilePreserved [.x9, .x19, .x20] kgSymPre.res.st.regs = true := rfl
private theorem kgMemNilPre : kgSymPre.res.st.mem = [] := rfl

private theorem kgCodeAt_pre : CodeAt keygenImage 0x1000#64 kgBlkPre :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem kgCodeAt_post : CodeAt keygenImage 0x1010#64 kgBlkPost :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem kgCallBT (s : MachineState) (hpc : s.pc = 0x100c#64) :
    Steps keygenImage s 1 1 ((s.setReg .x1 0x1010#64).setPC KG_PC_build_tree) :=
  Steps.of_jal_ra_at (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide) s hpc

private theorem kgFetchHalt (s : MachineState) (hpc : s.pc = 0x1020#64) :
    fetch keygenImage s = some (.base .ECALL) := by
  have hcode : CodeAt keygenImage 0x1020#64 [0x00000073#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  rw [CodeAt.fetch hcode s hpc, decode_ecall]

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => rw [MachineState.writeBytesAsWords]
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords,
          ih _ (by change (List.drop 7 bs').length < (b :: bs').length; simp)]
      rfl

private theorem reg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => rw [MachineState.writeBytesAsWords]
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords,
          ih _ (by change (List.drop 7 bs').length < (b :: bs').length; simp)]
      rfl

private theorem keygen_reset_reg (sk : SecretKey) (r : Reg) (hr : Reg.x2 ≠ r) :
    (initialState submission .keygen sk).getReg r = 0#64 := by
  dsimp only [initialState, submission, wct5Layout, inputBuffers, keygenImage, List.foldl]
  rw [MachineState.getReg_setReg_ne _ _ _ _ hr, reg_writeBytesAsWords, reg_writeBytesAsWords]
  cases r <;> rfl

private theorem initialState_keygen_props (sk : SecretKey) :
    let s0 := initialState submission .keygen sk
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES ∧
    s0.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    s0.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  dsimp only [initialState, submission, wct5Layout, inputBuffers, keygenImage, List.foldl]
  have hdb : Riscv.dataBase ⟨keygenCode, []⟩ = MEMORY_BYTES := by
    simp [Riscv.dataBase, MEMORY_BYTES]
  rw [hdb]
  set baseState := Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 MEMORY_BYTES) []
  have hsk_off : BitVec.ofNat 64 LAYOUT_SK = 0#64 := rfl
  have hbytes : ∀ i < 32,
      (baseState.writeBytesAsWords 0#64 (bytes sk)).getByte (0#64 + BitVec.ofNat 64 i) =
        sk.extractLsb' (8 * i) 8 := fun i hi =>
    getByte_writeBytesAsWords_bytes baseState 0#64 sk (by decide) (by decide) i hi
  have hm16 : (baseState.writeBytesAsWords 0#64 (bytes sk)).getMem 16#64 = sk.extractLsb' 128 64 := by
    simpa using getMem_of_getByte (baseState.writeBytesAsWords 0#64 (bytes sk)) 0#64 sk
      (by decide) (by decide) hbytes 2 (by decide)
  have hm24 : (baseState.writeBytesAsWords 0#64 (bytes sk)).getMem 24#64 = sk.extractLsb' 192 64 := by
    simpa using getMem_of_getByte (baseState.writeBytesAsWords 0#64 (bytes sk)) 0#64 sk
      (by decide) (by decide) hbytes 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ∀ (st : MachineState) r v, (st.setReg r v).pc = st.pc from fun _ r _ => by cases r <;> rfl,
      pc_writeBytesAsWords, pc_writeBytesAsWords]
    rfl
  · exact MachineState.getReg_setReg_eq (by decide)
  · rw [MachineState.getMem_setReg, hsk_off, hm16]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show i < 128 by omega]
  · rw [MachineState.getMem_setReg, hsk_off, hm24]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

private theorem readBuffer_pk_eq_nodeLo (s : MachineState) (nd : Node)
    (hm32 : s.getMem 32#64 = nodeLo0 nd) (hm40 : s.getMem 40#64 = nodeLo1 nd) :
    readBuffer s 32 16 = nodeLo nd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s 32 16 i hi]
  set b := i / 8
  set r := i % 8
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h32 : (32#64 : Word).toNat = 32 := rfl
  by_cases hb8 : b < 8
  · have hbyte := getByte_aligned_eq s 32#64 (by decide) 0 b hb8 (by rw [h32]; omega)
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) hbyte
    simp only [extractByte_getLsbD, hr, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
      BitVec.add_zero, h32, hm32] at hbit
    rw [hbit]
    simp only [nodeLo0, nodeLo, BitVec.getLsbD_extractLsb', show b * 8 + r = i by omega,
      show i < 64 by omega, hi, decide_true, Bool.true_and, Nat.zero_add]
  · have hbyte := getByte_aligned_eq s 32#64 (by decide) 1 (b - 8) (by omega) (by rw [h32]; omega)
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) hbyte
    have ha_eq : (32#64 : Word).toNat + (8 * 1 + (b - 8)) = 32 + b := by rw [h32]; omega
    simp only [extractByte_getLsbD, hr, decide_true, Bool.true_and, ha_eq,
      show (32#64 : Word) + BitVec.ofNat 64 (8 * 1) = 40#64 by decide, hm40] at hbit
    rw [hbit]
    simp only [nodeLo1, nodeLo, BitVec.getLsbD_extractLsb', show (b - 8) * 8 + r < 64 by omega,
      hi, decide_true, Bool.true_and, show 64 + ((b - 8) * 8 + r) = i by omega, Nat.zero_add]

private theorem keygen_cycle_bound (n : Nat) (h : n ≤ 46 + subtreeMaxCycles false (htHeight 4)) :
    3 + 1 + n + 4 + 1 < CYCLE_LIMIT := by
  have h1 : 46 + subtreeMaxCycles false (htHeight 4) = 54847796 := rfl
  have h2 : CYCLE_LIMIT = 68719476736 := rfl
  rw [h1] at h
  rw [h2]
  omega

private theorem keygen_execSim_aux (s0 : MachineState) (sk : SecretKey) (fuel : Nat)
    (hfuel : 3 + 1 + (46 + subtreeMaxSteps false 8) + 4 + 1 ≤ fuel)
    (hpc0 : s0.pc = 0x1000#64)
    (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES)
    (hx8 : s0.getReg .x8 = 0#64) (hx18 : s0.getReg .x18 = 0#64)
    (hx21 : s0.getReg .x21 = 0#64)
    (hsk0 : s0.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64)
    (hsk1 : s0.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64) :
    ExecSim
      (fun e out blks _ =>
        e.exit = .success ∧
        some (readBuffer e.state 32 16) = out ∧
        e.compressions = blks ∧
        e.cycles < CYCLE_LIMIT)
      (Riscv.execute keygenImage fuel s0)
      (keygenIdeal sk) := by
  -- 1. Pre-call setup (idx 0..2 -> 0x100c)
  have hstPre : Steps keygenImage s0 3 3 _ :=
    symRun_reloc kgSymPre kgIndepPre kgCodeAt_pre s0 hpc0 trivial
  set s1 := kgSymPre.res.st.toState s0 (kgSymPre.res.pc.eval s0 + (0x1000#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x9, .x19, .x20] s0 s1 :=
    SymState.regsPreserved kgPresPre s0 _
  have hmem1 : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemNilPre s0 _
  have hpc1 : s1.pc = 0x100c#64 := by simp [s1, kgSymPre.res, E.eval]
  -- 2. Call build_tree (idx 3 -> KG_PC_build_tree)
  have hstCall := kgCallBT s1 hpc1
  set s2 := (s1.setReg .x1 0x1010#64).setPC KG_PC_build_tree
  have hregs2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem2 : ∀ a, s2.getMem a = s0.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
  -- 3. Simulate build_tree against treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0
  have hmb : (BitVec.ofNat 64 MEMORY_BYTES).toNat = MEMORY_BYTES := rfl
  have hsp2 : (s2.getReg .x2).toNat = MEMORY_BYTES := by
    rw [hregs2 .x2 (by decide), hregs1 .x2 (by decide), hsp0, hmb]
  have hBT := buildTree_spec buildTreeLayout_keygen false (skSeedOf sk) 4 0 (htHeight 4) 0 none none trivial
    (by intro _; decide) (by decide) (by decide) s2
    (by show KG_PC_build_tree = KG_PC_bt_vbase + BitVec.ofNat 64 (4 * 7); decide)
    (by rw [hsp2]; simp only [MEMORY_BYTES]; omega)
    (by rw [hsp2])
    (by rw [hsp2]; simp only [MEMORY_BYTES]; omega)
    (by rw [hregs2 .x8 (by decide), hregs1 .x8 (by decide)]; exact hx8)
    (by rw [hregs2 .x9 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs2 .x18 (by decide), hregs1 .x18 (by decide)]; exact hx18)
    (by rw [hregs2 .x19 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htHeight])
    (by rw [hregs2 .x21 (by decide), hregs1 .x21 (by decide)]; exact hx21)
    (by rw [hmem2, hsk0])
    (by rw [hmem2, hsk1])
    (by rw [hregs2 .x20 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
  have hStep13 := SimRun.steps_then (hstPre.trans hstCall) hBT
  -- 4. Post-call store pk + halt setup (idx 4..7 -> 0x1020)
  have hPost := SimRun.then_steps hStep13
    (f := fun u => kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1010#64 - 0x1000#64)))
    (fun u _ _ ⟨_, ⟨hupc, _⟩, _, _⟩ _ => by
      have hupc' : u.pc = 0x1010#64 := by
        rw [hupc]; dsimp only [s2]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
      have hoblPost : kgSymPost.res.obligs u := by
        simp [Result.obligs, kgSymPost.res, Oblig.all]
      exact symRun_reloc kgSymPost kgIndepPost kgCodeAt_post u hupc' hoblPost)
  have hMap := SimRun.map (fun r : Node × List Node × List Node => some (nodeLo r.1)) hPost
  have hIdealEq : keygenIdeal sk =
      (fun r : Node × List Node × List Node => some (nodeLo r.1)) <$>
        treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0 := by
    unfold keygenIdeal; rw [map_eq_pure_bind]
  rw [hIdealEq]
  have hstepsP : kgSymPost.res.steps = 4 := rfl
  have hcycP : kgSymPost.res.cycles = 4 := rfl
  have hht4 : htHeight 4 = 8 := rfl
  refine SimRun.halt hMap (hfuel := by rw [hht4, hstepsP]; exact hfuel) ?_
  rintro t out c ⟨res, ⟨u, c1, ⟨c1', ⟨_, hu14, hu15, _, _, _, hcyc1⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
  have ht_pc : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1010#64 - 0x1000#64))).pc = 0x1020#64 := by
    simp [kgSymPost.res, E.eval]
  have ht_x5 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1010#64 - 0x1000#64))).getReg .x5 = 1#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_x10 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1010#64 - 0x1000#64))).getReg .x10 = 0#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_m32 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1010#64 - 0x1000#64))).getMem 32#64 = nodeLo0 res.1 := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hu14]
  have ht_m40 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1010#64 - 0x1000#64))).getMem 40#64 = nodeLo1 res.1 := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hu15]
  refine ⟨kgFetchHalt _ ht_pc, ht_x5, by rw [ht_x10]; rfl,
    congrArg some (readBuffer_pk_eq_nodeLo _ res.1 ht_m32 ht_m40), rfl, ?_⟩
  simp only [ExecCost.add, hcycP]
  exact keygen_cycle_bound c1'.cycles hcyc1

/-- Complete lockstep bisimulation of `keygenImage` against `Scheme.keygenIdeal`. -/
theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun e out blks _ =>
        e.exit = .success ∧
        some (readBuffer e.state 32 16) = out ∧
        e.compressions = blks ∧
        e.cycles < CYCLE_LIMIT)
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  obtain ⟨hpc0, hsp0, hsk0, hsk1⟩ := initialState_keygen_props sk
  exact keygen_execSim_aux (initialState submission .keygen sk) sk CYCLE_LIMIT
    (by
      have h1 : 3 + 1 + (46 + subtreeMaxSteps false 8) + 4 + 1 = 7275455 := rfl
      have h2 : CYCLE_LIMIT = 68719476736 := rfl
      rw [h1, h2]; omega)
    hpc0 hsp0 (keygen_reset_reg sk .x8 (by decide))
    (keygen_reset_reg sk .x18 (by decide)) (keygen_reset_reg sk .x21 (by decide)) hsk0 hsk1

private theorem evalWithAnswerFn_run_keygen_output (h : Hash) (sub : Submission) (sk : SecretKey) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))
    (evalWithAnswerFn h (sub.run .keygen sk)).output =
      if e.exit = .success then some (readOutput sub.sizes sub.layout .keygen e.state) else none := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_keygen_compressions (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_keygen_cycles (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- Exact functional output equivalence of `submission.run .keygen` and `keygenIdeal`. -/
theorem keygen_output :
    ∀ (h : Hash) (sk : SecretKey),
      (evalWithAnswerFn h (submission.run .keygen sk)).output = evalWithAnswerFn h (keygenIdeal sk) := by
  intro h sk
  obtain ⟨hexit, hout, _, _⟩ := (keygen_execSim sk).eval h
  have himg : submission.image .keygen = keygenImage := rfl
  have hpk : submission.layout.publicKey = 32 := rfl
  rw [evalWithAnswerFn_run_keygen_output h submission sk, himg]
  dsimp only [readOutput]
  rw [hexit, if_pos rfl, hpk]
  exact hout

/-- Exact 64-byte compression-block accounting for `submission.run .keygen`. -/
theorem keygen_compressions :
    ∀ (h : Hash) (sk : SecretKey),
      (evalWithAnswerFn h (submission.run .keygen sk)).compressions = compBlocks h (keygenIdeal sk) := by
  intro h sk
  obtain ⟨_, _, hcomp, _⟩ := (keygen_execSim sk).eval h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [evalWithAnswerFn_run_keygen_compressions h submission sk, himg]
  exact hcomp

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = hashCalls h p := rfl

private theorem idealProgram_keygen (sk : SecretKey) :
    idealProgram .keygen sk = keygenIdeal sk := rfl

private theorem calls_run_keygen (h : Hash) (sub : Submission) (sk : SecretKey) :
    calls h (sub.run .keygen sk) =
      hashCalls h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp [calls_eq_hashCalls]

/-- Exact hash-call domination (`calls`) for `submission.run .keygen` vs `idealProgram .keygen`. -/
theorem keygen_calls :
    ∀ (h : Hash) (sk : SecretKey),
      calls h (idealProgram .keygen sk) ≤ calls h (submission.run .keygen sk) := by
  intro h sk
  have heq : hashCalls h (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk)) =
      hashCalls h (keygenIdeal sk) := (keygen_execSim sk).hashCalls_eq h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [calls_eq_hashCalls, idealProgram_keygen, calls_run_keygen h submission sk, himg]
  exact le_of_eq heq.symm

/-- Guaranteed termination within `CYCLE_LIMIT` for `submission.run .keygen`. -/
theorem keygen_termination :
    ∀ (h : Hash) (sk : SecretKey),
      (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  intro h sk
  obtain ⟨_, _, _, hcyc⟩ := (keygen_execSim sk).eval h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [evalWithAnswerFn_run_keygen_cycles h submission sk, himg]
  exact hcyc

end ShrincsGolfCandidate.Wct5.Machine.BuildTree
