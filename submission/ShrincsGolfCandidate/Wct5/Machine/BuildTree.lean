import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-!
# WCT5-H43 `build_tree` Shared Subroutine and Complete `keygen` Verification

Proves:
1. `buildTree_spec`: the shared `build_tree` RV64IM subroutine (identical in `keygenImage` at
   `KG_PC_build_tree = 0x10fc#64` and `signImage` at `SG_PC_build_tree = 0x1700#64`, modulo the
   5 PC-relative `jal ra, run_chain` / `write_sig_node` calls) simulates `Scheme.treehashM` in exact `SimRun` lockstep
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

def btSeg0 : List (BitVec 32) := (keygenCode.drop 63).take 89
def btSeg1 : List (BitVec 32) := (keygenCode.drop 153).take 18
def btSeg2 : List (BitVec 32) := (keygenCode.drop 172).take 4
def btSeg3 : List (BitVec 32) := (keygenCode.drop 177).take 133

set_option maxRecDepth 8000 in
private theorem btSeg0_len : btSeg0.length = 89 := rfl
set_option maxRecDepth 8000 in
private theorem btSeg1_len : btSeg1.length = 18 := rfl
set_option maxRecDepth 8000 in
private theorem btSeg2_len : btSeg2.length = 4 := rfl
set_option maxRecDepth 8000 in
private theorem btSeg3_len : btSeg3.length = 133 := rfl

/-- PC-independent layout witness for `build_tree`, instantiated once for `keygenImage`
    and once for `signImage`. -/
structure BuildTreeLayout (image : Image) (base rcBase wsnBase : Word) : Prop where
  hSeg0 : CodeAt image base btSeg0
  hSeg1 : CodeAt image (base + BitVec.ofNat 64 (4 * 90)) btSeg1
  hSeg2 : CodeAt image (base + BitVec.ofNat 64 (4 * 109)) btSeg2
  hSeg3 : CodeAt image (base + BitVec.ofNat 64 (4 * 114)) btSeg3
  hRunChain : CodeAt image rcBase runChainCode
  hWriteSig : CodeAt image wsnBase writeSigNodeCode
  hCallRC1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 89) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 90))).setPC rcBase)
  hCallRC2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 108) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 109))).setPC rcBase)
  hCallRC3 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 113) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 114))).setPC rcBase)
  hCallWSN1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 92) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 93))).setPC wsnBase)
  hCallWSN2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 178) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 179))).setPC wsnBase)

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
    BuildTreeLayout keygenImage KG_PC_build_tree KG_PC_run_chain KG_PC_write_sig_node where
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hRunChain := codeAt_runChain_keygen
  hWriteSig := codeAt_writeSigNode_keygen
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
    BuildTreeLayout signImage SG_PC_build_tree SG_PC_run_chain SG_PC_write_sig_node where
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hRunChain := codeAt_runChain_sign
  hWriteSig := codeAt_writeSigNode_sign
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

private theorem nodeHiBit_ansNodeParity_and (lvl : Nat) (hlvl : lvl < 2 ^ 64) (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& (BitVec.ofNat 64 lvl &&& 1#64)) =
      BitVec.ofNat 64 (nodeHiBit (ansNodeParity (lvl % 2 == 1) a)) := by
  have hand : (BitVec.ofNat 64 lvl &&& 1#64) = if lvl % 2 = 1 then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hlvl, show (1#64 : Word).toNat = 1 by rfl, Nat.and_one_is_mod]
    split_ifs <;> simp_all
  rw [hand]
  by_cases hodd : lvl % 2 = 1
  · simp only [hodd, ↓reduceIte, beq_self_eq_true, ansNodeParity]
    exact nodeHiBit_ansNode_and1 a
  · have hne : (lvl % 2 == 1) = false := by simp [hodd]
    simp [hodd, hne, ansNodeParity, nodeHiBit, nodeHi_ansNode128]

private theorem bv_ofNat_and_one_mod (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 by rfl,
    Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by omega)]

/-- Full raw 256-bit hash output stored in `ADDR_HOUT` (`0x1200..0x1220`). -/
def HoutEq (s : MachineState) (raw : BitVec 256) : Prop :=
  s.getMem ADDR_HOUT = raw.extractLsb' 0 64 ∧
  s.getMem (ADDR_HOUT + 8#64) = raw.extractLsb' 64 64 ∧
  s.getMem (ADDR_HOUT + 16#64) = raw.extractLsb' 128 64 ∧
  s.getMem (ADDR_HOUT + 24#64) = raw.extractLsb' 192 64

private theorem nodeLo0_ansNode128 (a : BitVec 256) :
    nodeLo0 (ansNode128 a) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, ansNode128, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi, show i < 128 by omega]

private theorem nodeLo1_ansNode128 (a : BitVec 256) :
    nodeLo1 (ansNode128 a) = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, ansNode128, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show 64 + i < 128 by omega]

private theorem nodeHiBit_ansNode128 (a : BitVec 256) :
    nodeHiBit (ansNode128 a) = 0 := by
  simp [nodeHiBit, nodeHi_ansNode128]

private theorem nodeLo0_ansNodeParity (b : Bool) (a : BitVec 256) :
    nodeLo0 (ansNodeParity b a) = a.extractLsb' 0 64 := by
  cases b <;> simp [ansNodeParity, nodeLo0_ansNode, nodeLo0_ansNode128]

private theorem nodeLo1_ansNodeParity (b : Bool) (a : BitVec 256) :
    nodeLo1 (ansNodeParity b a) = a.extractLsb' 64 64 := by
  cases b <;> simp [ansNodeParity, nodeLo1_ansNode, nodeLo1_ansNode128]

private theorem nodeLo_ansNodeParity (b : Bool) (a : BitVec 256) :
    nodeLo (ansNodeParity b a) = a.extractLsb' 0 128 := by
  cases b
  · simp [ansNodeParity, ansNode128, seedNode, nodeLo_mkNode]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [nodeLo, ansNodeParity, ansNode, hi]

private theorem oddPrefix_mono (vf : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    oddPrefix vf a ≤ oddPrefix vf b := by
  unfold oddPrefix
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩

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
    (hl : layer < 16) (hlf : leaf < 4096) (hhm : hm < 2 ^ 20) :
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
    Nat.mod_eq_of_lt hlvl, Nat.mod_eq_of_lt (by omega : nodeHiBit left + nodeHiBit right * 2 < 2 ^ 20)]
  congr 1; ring

/-! ### 1.4 Frame Predicates (`btScratchMem`, `btInnerMem`, `SigRegionPreserved`, `SigHiZero`) -/

/-- Scratch memory ranges touched by `build_tree` (excluding stack and signature). -/
def btScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1800, 0x1C10)]

/-- Scratch memory ranges touched inside a height-`h` subtree (`TSTACK[lvl]` for `lvl ≥ h` untouched!). -/
def btInnerMem (h : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1800, 0x1800 + 32 * h), (0x1A00, 0x1C10)]

/-- Registers clobbered by `build_tree` (`ra`, `sp`, `s0..s11` are ALL preserved). -/
def buildTreeClob : List Reg := .x17 :: runChainClob

/-- Auth hi-bit base inside `hiBits[0..39]` for tree `(isWct, layer)`. -/
def treeAuthHiBase (isWct : Bool) (layer : Nat) : Nat :=
  if isWct then wctAuthHiBase layer else htAuthHiBase layer

/-- Auth hi-bit predicate for odd levels `lvl < h` of a tree. -/
def authHiPred (authHiBase h : Nat) (bit : Nat) : Prop :=
  ∃ lvl < h, lvl % 2 = 1 ∧ bit = authHiBase + lvl / 2

/-- Chain hi-bit predicate for odd-start chains `ci ∈ [ciLo, ciHi)` of a tree. -/
def chainHiPred (chainHiBase : Nat) (vf : Nat → Nat) (ciLo ciHi : Nat) (bit : Nat) : Prop :=
  chainHiBase + oddPrefix vf ciLo ≤ bit ∧ bit < chainHiBase + oddPrefix vf ciHi

/-- Combined hi-bit predicate owned by a height-`h` subtree containing the target leaf. -/
def subtreeHiPred (authHiBase h chainHiBase : Nat) (vf : Nat → Nat) (L : Nat) (bit : Nat) : Prop :=
  authHiPred authHiBase h bit ∨ chainHiPred chainHiBase vf 0 L bit

/-- Combined hi-bit predicate owned by an entire tree `(isWct, layer)` (auth + chain cap). -/
def treeHiPred (isWct : Bool) (layer chainHiBase hiCap : Nat) (bit : Nat) : Prop :=
  (treeAuthHiBase isWct layer ≤ bit ∧ bit < treeAuthHiBase isWct layer + 4) ∨
  (chainHiBase ≤ bit ∧ bit < chainHiBase + hiCap)

/-- Byte- and bit-level preservation of low memory (`< 0x1000`) outside node low-halves `[nLo, nHi)`
    and hi-bits `< HI_BITS` satisfying `hiP`. Automatically preserves ALL tail bits `≥ HI_BITS`
    (`ctrsHt` `[116..230]` and `ctrFts` `[231..255]`)! -/
def SigRegionPreserved (nLo nHi : Nat) (hiP : Nat → Prop) (s t : MachineState) : Prop :=
  (∀ a : Word, a.toNat < 0x1000 →
    (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * nLo ∨ LAYOUT_SIG + OFF_NODES + 16 * nHi ≤ a.toNat) →
    (a.toNat < LAYOUT_SIG + OFF_HI ∨ LAYOUT_SIG + OFF_HI + 15 ≤ a.toNat) →
    t.getByte a = s.getByte a) ∧
  (∀ b < 15, ∀ k < 8, ¬ (8 * b + k < HI_BITS ∧ hiP (8 * b + k)) →
    (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b))).getLsbD k =
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b))).getLsbD k)

/-- All signature high-bits `< HI_BITS` satisfying `hiP` are zero. -/
def SigHiZero (s : MachineState) (hiP : Nat → Prop) : Prop :=
  ∀ idx < HI_BITS, hiP idx → SigHiBitAt s idx false

theorem SigRegionPreserved.refl (nLo nHi : Nat) (hiP : Nat → Prop) (s : MachineState) :
    SigRegionPreserved nLo nHi hiP s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem SigRegionPreserved.trans {nLo nHi : Nat} {hiP : Nat → Prop} {s t u : MachineState}
    (h₁ : SigRegionPreserved nLo nHi hiP s t) (h₂ : SigRegionPreserved nLo nHi hiP t u) :
    SigRegionPreserved nLo nHi hiP s u :=
  ⟨fun a ha h1 h2 => (h₂.1 a ha h1 h2).trans (h₁.1 a ha h1 h2),
   fun b hb k hk hbk => (h₂.2 b hb k hk hbk).trans (h₁.2 b hb k hk hbk)⟩

theorem SigRegionPreserved.mono {nLo₁ nHi₁ nLo₂ nHi₂ : Nat} {hiP₁ hiP₂ : Nat → Prop}
    {s t : MachineState}
    (h : SigRegionPreserved nLo₁ nHi₁ hiP₁ s t)
    (hsubN : ∀ x, nLo₁ ≤ x → x < nHi₁ → nLo₂ ≤ x ∧ x < nHi₂)
    (hsubH : ∀ bit < HI_BITS, hiP₁ bit → hiP₂ bit) :
    SigRegionPreserved nLo₂ nHi₂ hiP₂ s t := by
  refine ⟨fun a ha h1 h2 => h.1 a ha ?_ h2, fun b hb k hk hbk => h.2 b hb k hk ?_⟩
  · by_cases hlt : nLo₁ < nHi₁
    · have hlo := (hsubN nLo₁ le_rfl hlt).1
      have hhi := (hsubN (nHi₁ - 1) (by omega) (by omega)).2
      omega
    · omega
  · intro ⟨hlt, hp1⟩
    exact hbk ⟨hlt, hsubH _ hlt hp1⟩

theorem SigRegionPreserved.of_memEqOutside {ranges : List (Nat × Nat)} {nLo nHi : Nat}
    {hiP : Nat → Prop} {s t : MachineState} (hm : MemEqOutside ranges s t)
    (hge : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) :
    SigRegionPreserved nLo nHi hiP s t := by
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
    rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega)]
    simp [LAYOUT_SIG, OFF_HI] at *; omega)]

theorem SigRegionPreserved.of_writeSigNode {nLo nHi idx hiIdx : Nat} {hiP : Nat → Prop}
    (hlo : nLo ≤ idx) (hhi : idx < nHi) (hidx : idx < TOTAL_NODES)
    {s t : MachineState} {nd : Node}
    (hhiP : nodeHi nd = true → hiIdx < HI_BITS ∧ hiP hiIdx)
    (hbit : nodeHi nd = true → ∀ k < 8,
      (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiIdx / 8))).getLsbD k =
        if k = hiIdx % 8 then true
        else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiIdx / 8))).getLsbD k)
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      (nodeHi nd = true → a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiIdx / 8)) →
      t.getByte a = s.getByte a) :
    SigRegionPreserved nLo nHi hiP s t := by
  refine ⟨fun a ha h1 h2 => hout a (by omega) (fun hnd heq => by
    have ⟨hhi_lt, _⟩ := hhiP hnd
    rw [heq, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)] at h2
    simp [LAYOUT_SIG, OFF_HI, HI_BITS] at h2 hhi_lt; omega), ?_⟩
  intro b hb k hk hbk
  cases hnd : nodeHi nd with
  | false =>
    have hlo_out : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b)).toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨
        LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b)).toNat := by
      right
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega)]
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
    rw [hout _ hlo_out (by simp [hnd])]
  | true =>
    have ⟨hhi_lt, hhi_in⟩ := hhiP hnd
    by_cases hbeq : b = hiIdx / 8
    · subst hbeq
      have hne_k : k ≠ hiIdx % 8 := by
        intro heq; apply hbk
        have hbit_eq : 8 * (hiIdx / 8) + k = hiIdx := by omega
        rw [hbit_eq]; exact ⟨hhi_lt, hhi_in⟩
      rw [hbit hnd k hk, if_neg hne_k]
    · have hne : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b) ≠
          BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiIdx / 8) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega),
            bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)] at this
        omega
      have hlo_out : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b)).toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨
          LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + b)).toNat := by
        right
        rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega)]
        simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
      rw [hout _ hlo_out (fun _ => hne)]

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

theorem MemAlignedEqOutside.of_writeSigNode {idx hiIdx : Nat} (hidx : idx < TOTAL_NODES)
    {nd : Node} (hhiIdx : nodeHi nd = true → hiIdx < HI_BITS)
    {s t : MachineState}
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      (nodeHi nd = true → a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiIdx / 8)) →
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
  · intro hnd heq; have hlt := hhiIdx hnd; have := congrArg BitVec.toNat heq
    rw [htoNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)] at this
    simp [LAYOUT_SIG, OFF_HI, HI_BITS] at h1 hlt this; omega

theorem SigRegionPreserved.preserves_sigNodeLoAt {nLo nHi idx : Nat} {hiP : Nat → Prop}
    {s t : MachineState} {lo : BitVec 128}
    (hp : SigRegionPreserved nLo nHi hiP s t) (hidx : idx < TOTAL_NODES)
    (hout : idx < nLo ∨ nHi ≤ idx) (hnd : SigNodeLoAt s idx lo) :
    SigNodeLoAt t idx lo := by
  refine ⟨?_, ?_⟩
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
  · rw [← hnd.2]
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

theorem SigRegionPreserved.preserves_sigHiBitAt {nLo nHi bitIdx : Nat} {hiP : Nat → Prop}
    {s t : MachineState} {b : Bool}
    (hp : SigRegionPreserved nLo nHi hiP s t) (hlt : bitIdx < 120)
    (hout : bitIdx < HI_BITS → ¬ hiP bitIdx)
    (hb : SigHiBitAt s bitIdx b) :
    SigHiBitAt t bitIdx b := by
  unfold SigHiBitAt at hb ⊢
  rw [hp.2 (bitIdx / 8) (by omega) (bitIdx % 8) (Nat.mod_lt _ (by decide))
    (fun ⟨h1, h2⟩ => hout (by omega) (by rwa [show 8 * (bitIdx / 8) + bitIdx % 8 = bitIdx by omega] at h2))]
  exact hb

theorem SigRegionPreserved.preserves_sigTailBitAt {nLo nHi bitIdx : Nat} {hiP : Nat → Prop}
    {s t : MachineState} {b : Bool}
    (hp : SigRegionPreserved nLo nHi hiP s t) (hnHi : nHi ≤ TOTAL_NODES) (hlt : bitIdx < 256)
    (hout : bitIdx < HI_BITS → ¬ hiP bitIdx)
    (hb : SigHiBitAt s bitIdx b) :
    SigHiBitAt t bitIdx b := by
  unfold SigHiBitAt at hb ⊢
  by_cases h15 : bitIdx / 8 < 15
  · rw [hp.2 (bitIdx / 8) h15 (bitIdx % 8) (Nat.mod_lt _ (by decide))
      (fun ⟨h1, h2⟩ => hout (by omega) (by rwa [show 8 * (bitIdx / 8) + bitIdx % 8 = bitIdx by omega] at h2))]
    exact hb
  · have hbyte : t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + bitIdx / 8)) =
        s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + bitIdx / 8)) :=
      hp.1 _
        (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega)]
            simp [LAYOUT_SIG, OFF_HI] at *; omega)
        (by right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega)]
            simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega)
        (by right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI] at *; omega)]; omega)
    rw [hbyte]; exact hb

theorem SigRegionPreserved.preserves_sigHiZero {nLo nHi : Nat} {hiP hiQ : Nat → Prop}
    {s t : MachineState}
    (hp : SigRegionPreserved nLo nHi hiP s t)
    (hdisj : ∀ idx < HI_BITS, hiQ idx → ¬ hiP idx)
    (hz : SigHiZero s hiQ) : SigHiZero t hiQ := by
  intro idx hlt hq
  exact hp.preserves_sigHiBitAt (by simp [HI_BITS] at hlt; omega) (fun _ => hdisj idx hlt hq) (hz idx hlt hq)

theorem SigRegionPreserved.preserves_getByte_all {nLo : Nat} {s t : MachineState}
    (hp : SigRegionPreserved nLo nLo (fun _ => False) s t) (a : Word) (ha : a.toNat < 0x1000) :
    t.getByte a = s.getByte a := by
  by_cases hhi : LAYOUT_SIG + OFF_HI ≤ a.toNat ∧ a.toNat < LAYOUT_SIG + OFF_HI + 15
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have ha_eq : a = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (a.toNat - (LAYOUT_SIG + OFF_HI))) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [ha_eq]
    exact hp.2 (a.toNat - (LAYOUT_SIG + OFF_HI)) (by omega) k hk (by simp)
  · exact hp.1 a ha (by omega) (by omega)

theorem SigRegionPreserved.preserves_getMem_below60 {nLo nHi : Nat} {hiP : Nat → Prop}
    {s t : MachineState}
    (hp : SigRegionPreserved nLo nHi hiP s t) (a : Word) (hal : a.toNat % 8 = 0) (ha : a.toNat + 8 ≤ 0x60) :
    t.getMem a = s.getMem a := by
  apply getMem_eq_of_getByte_8 a hal
  intro j hj
  have hlt : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  exact hp.1 _ (by omega) (by left; simp [LAYOUT_SIG, OFF_NODES]; omega)
    (by left; simp [LAYOUT_SIG, OFF_HI]; omega)

theorem SigRegionPreserved.preserves_ctrFts {nLo nHi : Nat} {hiP : Nat → Prop}
    {s t : MachineState} (hp : SigRegionPreserved nLo nHi hiP s t) (hnHi : nHi ≤ TOTAL_NODES) :
    t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN)) =
      s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN)) := by
  apply getMem_eq_of_getByte_8 _ (by decide)
  intro j hj
  rw [bv_ofNat_add]
  exact hp.1 _
    (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_CTR_FTS_ALIGN]; omega)]
        simp [LAYOUT_SIG, OFF_CTR_FTS_ALIGN]; omega)
    (by right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_CTR_FTS_ALIGN]; omega)]
        simp [LAYOUT_SIG, OFF_NODES, OFF_CTR_FTS_ALIGN, TOTAL_NODES] at hnHi ⊢; omega)
    (by right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_CTR_FTS_ALIGN]; omega)]
        simp [LAYOUT_SIG, OFF_HI, OFF_CTR_FTS_ALIGN]; omega)

theorem MemEqOutside.mono_ranges {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∀ a : Word, (∀ rng₂ ∈ r₂, a.toNat < rng₂.1 ∨ rng₂.2 ≤ a.toNat) →
      a.toNat < rng₁.1 ∨ rng₁.2 ≤ a.toNat) :
    MemEqOutside r₂ s t := fun a ha => h a (fun rng₁ hr₁ => hsub rng₁ hr₁ a ha)

/-! ### 1.5 Symbolic Basic Blocks of `build_tree` -/

private def btBlkPrologue       : List (BitVec 32) := (btSeg0.drop 0).take 11
private def btBlkLeafInit0      : List (BitVec 32) := (btSeg0.drop 11).take 4
private def btBlkLeafInit1a     : List (BitVec 32) := (btSeg0.drop 15).take 3
private def btBlkLeafInit1b     : List (BitVec 32) := (btSeg0.drop 18).take 1
private def btBlkParity         : List (BitVec 32) := (btSeg0.drop 19).take 2
private def btBlkPrfPre         : List (BitVec 32) := (btSeg0.drop 21).take 26
private def btBlkPrfPost        : List (BitVec 32) := (btSeg0.drop 48).take 11
private def btBlkSeedOdd        : List (BitVec 32) := (btSeg0.drop 59).take 4
private def btBlkSeedReady0     : List (BitVec 32) := (btSeg0.drop 63).take 3
private def btBlkSeedReady1     : List (BitVec 32) := (btSeg0.drop 66).take 1
private def btBlkHdrF0          : List (BitVec 32) := (btSeg0.drop 67).take 9
private def btBlkHdrF1a         : List (BitVec 32) := (btSeg0.drop 76).take 3
private def btBlkHdrF1b         : List (BitVec 32) := (btSeg0.drop 79).take 1
private def btBlkTgtBranch      : List (BitVec 32) := (btSeg0.drop 80).take 1
private def btBlkSplitPre1      : List (BitVec 32) := (btSeg0.drop 81).take 3
private def btBlkSplitPre2      : List (BitVec 32) := (btSeg0.drop 85).take 4
private def btBlkSplitMid       : List (BitVec 32) := (btSeg1.drop 0).take 2
private def btBlkSplitPost1     : List (BitVec 32) := (btSeg1.drop 3).take 3
private def btBlkSplitPost2a    : List (BitVec 32) := (btSeg1.drop 7).take 2
private def btBlkSplitPost2b    : List (BitVec 32) := (btSeg1.drop 9).take 3
private def btBlkSplitPost2c    : List (BitVec 32) := (btSeg1.drop 12).take 1
private def btBlkSplitPost3     : List (BitVec 32) := (btSeg1.drop 13).take 5
private def btBlkSplitDone      : List (BitVec 32) := (btSeg2.drop 0).take 1
private def btBlkFullPre        : List (BitVec 32) := (btSeg2.drop 1).take 3
private def btBlkChainDone      : List (BitVec 32) := (btSeg3.drop 0).take 10
private def btBlkLeafHdr0       : List (BitVec 32) := (btSeg3.drop 10).take 3
private def btBlkLeafHdr1       : List (BitVec 32) := (btSeg3.drop 13).take 1
private def btBlkLeafHdr2       : List (BitVec 32) := (btSeg3.drop 14).take 13
private def btBlkCopy           : List (BitVec 32) := (btSeg3.drop 27).take 6
private def btBlkLen0           : List (BitVec 32) := (btSeg3.drop 33).take 2
private def btBlkLen1           : List (BitVec 32) := (btSeg3.drop 35).take 1
private def btBlkLen2           : List (BitVec 32) := (btSeg3.drop 36).take 1
private def btBlkZeroPad        : List (BitVec 32) := (btSeg3.drop 37).take 3
private def btBlkLeafCallPre    : List (BitVec 32) := (btSeg3.drop 40).take 4
private def btBlkLeafPost       : List (BitVec 32) := (btSeg3.drop 45).take 7
private def btBlkClimbAuth0     : List (BitVec 32) := (btSeg3.drop 52).take 1
private def btBlkClimbAuth1     : List (BitVec 32) := (btSeg3.drop 53).take 1
private def btBlkClimbAuth2     : List (BitVec 32) := (btSeg3.drop 54).take 3
private def btBlkClimbAuthSave0 : List (BitVec 32) := (btSeg3.drop 57).take 4
private def btBlkClimbAuthSave1 : List (BitVec 32) := (btSeg3.drop 61).take 1
private def btBlkClimbAuthSave2 : List (BitVec 32) := (btSeg3.drop 62).take 2
private def btBlkNoAuth0        : List (BitVec 32) := (btSeg3.drop 65).take 1
private def btBlkNoAuth1        : List (BitVec 32) := (btSeg3.drop 66).take 2
private def btBlkPush           : List (BitVec 32) := (btSeg3.drop 68).take 8
private def btBlkMergePre0      : List (BitVec 32) := (btSeg3.drop 76).take 11
private def btBlkMergePre1      : List (BitVec 32) := (btSeg3.drop 87).take 1
private def btBlkMergePre2      : List (BitVec 32) := (btSeg3.drop 88).take 25
private def btBlkMergePost      : List (BitVec 32) := (btSeg3.drop 114).take 8
private def btBlkNextLeaf       : List (BitVec 32) := (btSeg3.drop 122).take 2
private def btBlkEpilogue       : List (BitVec 32) := (btSeg3.drop 124).take 8

shrincs_block btSymPrologue       := symRun {} btBlkPrologue 0x1000#64 16
shrincs_block btSymLeafInit0      := symRun {} btBlkLeafInit0 0x1000#64 8
shrincs_block btSymLeafInit1a     := symRun {} btBlkLeafInit1a 0x1000#64 8
shrincs_block btSymLeafInit1b     := symRun {} btBlkLeafInit1b 0x1000#64 8
shrincs_block btSymParity         := symRun {} btBlkParity 0x1000#64 8
shrincs_block btSymPrfPre         := symRun {} btBlkPrfPre 0x1000#64 32
shrincs_block btSymPrfPost        := symRun {} btBlkPrfPost 0x1000#64 16
shrincs_block btSymSeedOdd        := symRun {} btBlkSeedOdd 0x1000#64 8
shrincs_block btSymSeedReady0     := symRun {} btBlkSeedReady0 0x1000#64 8
shrincs_block btSymSeedReady1     := symRun {} btBlkSeedReady1 0x1000#64 8
shrincs_block btSymHdrF0          := symRun {} btBlkHdrF0 0x1000#64 16
shrincs_block btSymHdrF1a         := symRun {} btBlkHdrF1a 0x1000#64 8
shrincs_block btSymHdrF1b         := symRun {} btBlkHdrF1b 0x1000#64 8
shrincs_block btSymTgtBranch      := symRun {} btBlkTgtBranch 0x1000#64 8
shrincs_block btSymSplitPre1      := symRun {} btBlkSplitPre1 0x1000#64 8
shrincs_block btSymSplitPre2      := symRun {} btBlkSplitPre2 0x1000#64 8
shrincs_block btSymSplitMid       := symRun {} btBlkSplitMid 0x1000#64 8
shrincs_block btSymSplitPost1     := symRun {} btBlkSplitPost1 0x1000#64 8
shrincs_block btSymSplitPost2a    := symRun {} btBlkSplitPost2a 0x1000#64 8
shrincs_block btSymSplitPost2b    := symRun {} btBlkSplitPost2b 0x1000#64 8
shrincs_block btSymSplitPost2c    := symRun {} btBlkSplitPost2c 0x1000#64 8
shrincs_block btSymSplitPost3     := symRun {} btBlkSplitPost3 0x1000#64 8
shrincs_block btSymSplitDone      := symRun {} btBlkSplitDone 0x1000#64 8
shrincs_block btSymFullPre        := symRun {} btBlkFullPre 0x1000#64 8
shrincs_block btSymChainDone      := symRun {} btBlkChainDone 0x1000#64 16
shrincs_block btSymLeafHdr0       := symRun {} btBlkLeafHdr0 0x1000#64 8
shrincs_block btSymLeafHdr1       := symRun {} btBlkLeafHdr1 0x1000#64 8
shrincs_block btSymLeafHdr2       := symRun {} btBlkLeafHdr2 0x1000#64 16
shrincs_block btSymCopy           := symRun {} btBlkCopy 0x1000#64 8
shrincs_block btSymLen0           := symRun {} btBlkLen0 0x1000#64 8
shrincs_block btSymLen1           := symRun {} btBlkLen1 0x1000#64 8
shrincs_block btSymLen2           := symRun {} btBlkLen2 0x1000#64 8
shrincs_block btSymZeroPad        := symRun {} btBlkZeroPad 0x1000#64 8
shrincs_block btSymLeafCallPre    := symRun {} btBlkLeafCallPre 0x1000#64 8
shrincs_block btSymLeafPost       := symRun {} btBlkLeafPost 0x1000#64 16
shrincs_block btSymClimbAuth0     := symRun {} btBlkClimbAuth0 0x1000#64 8
shrincs_block btSymClimbAuth1     := symRun {} btBlkClimbAuth1 0x1000#64 8
shrincs_block btSymClimbAuth2     := symRun {} btBlkClimbAuth2 0x1000#64 8
shrincs_block btSymClimbAuthSave0 := symRun {} btBlkClimbAuthSave0 0x1000#64 8
shrincs_block btSymClimbAuthSave1 := symRun {} btBlkClimbAuthSave1 0x1000#64 8
shrincs_block btSymClimbAuthSave2 := symRun {} btBlkClimbAuthSave2 0x1000#64 8
shrincs_block btSymNoAuth0        := symRun {} btBlkNoAuth0 0x1000#64 8
shrincs_block btSymNoAuth1        := symRun {} btBlkNoAuth1 0x1000#64 8
shrincs_block btSymPush           := symRun {} btBlkPush 0x1000#64 16
shrincs_block btSymMergePre0      := symRun {} btBlkMergePre0 0x1000#64 16
shrincs_block btSymMergePre1      := symRun {} btBlkMergePre1 0x1000#64 8
shrincs_block btSymMergePre2      := symRun {} btBlkMergePre2 0x1000#64 32
shrincs_block btSymMergePost      := symRun {} btBlkMergePost 0x1000#64 16
shrincs_block btSymNextLeaf       := symRun {} btBlkNextLeaf 0x1000#64 8
shrincs_block btSymEpilogue       := symRun {} btBlkEpilogue 0x1000#64 16

private theorem btIndepPrologue       : allPcIndep btBlkPrologue = true := rfl
private theorem btIndepLeafInit0      : allPcIndep btBlkLeafInit0 = true := rfl
private theorem btIndepLeafInit1a     : allPcIndep btBlkLeafInit1a = true := rfl
private theorem btIndepLeafInit1b     : allPcIndep btBlkLeafInit1b = true := rfl
private theorem btIndepParity         : allPcIndep btBlkParity = true := rfl
private theorem btIndepPrfPre         : allPcIndep btBlkPrfPre = true := rfl
private theorem btIndepPrfPost        : allPcIndep btBlkPrfPost = true := rfl
private theorem btIndepSeedOdd        : allPcIndep btBlkSeedOdd = true := rfl
private theorem btIndepSeedReady0     : allPcIndep btBlkSeedReady0 = true := rfl
private theorem btIndepSeedReady1     : allPcIndep btBlkSeedReady1 = true := rfl
private theorem btIndepHdrF0          : allPcIndep btBlkHdrF0 = true := rfl
private theorem btIndepHdrF1a         : allPcIndep btBlkHdrF1a = true := rfl
private theorem btIndepHdrF1b         : allPcIndep btBlkHdrF1b = true := rfl
private theorem btIndepTgtBranch      : allPcIndep btBlkTgtBranch = true := rfl
private theorem btIndepSplitPre1      : allPcIndep btBlkSplitPre1 = true := rfl
private theorem btIndepSplitPre2      : allPcIndep btBlkSplitPre2 = true := rfl
private theorem btIndepSplitMid       : allPcIndep btBlkSplitMid = true := rfl
private theorem btIndepSplitPost1     : allPcIndep btBlkSplitPost1 = true := rfl
private theorem btIndepSplitPost2a    : allPcIndep btBlkSplitPost2a = true := rfl
private theorem btIndepSplitPost2b    : allPcIndep btBlkSplitPost2b = true := rfl
private theorem btIndepSplitPost2c    : allPcIndep btBlkSplitPost2c = true := rfl
private theorem btIndepSplitPost3     : allPcIndep btBlkSplitPost3 = true := rfl
private theorem btIndepSplitDone      : allPcIndep btBlkSplitDone = true := rfl
private theorem btIndepFullPre        : allPcIndep btBlkFullPre = true := rfl
private theorem btIndepChainDone      : allPcIndep btBlkChainDone = true := rfl
private theorem btIndepLeafHdr0       : allPcIndep btBlkLeafHdr0 = true := rfl
private theorem btIndepLeafHdr1       : allPcIndep btBlkLeafHdr1 = true := rfl
private theorem btIndepLeafHdr2       : allPcIndep btBlkLeafHdr2 = true := rfl
private theorem btIndepCopy           : allPcIndep btBlkCopy = true := rfl
private theorem btIndepLen0           : allPcIndep btBlkLen0 = true := rfl
private theorem btIndepLen1           : allPcIndep btBlkLen1 = true := rfl
private theorem btIndepLen2           : allPcIndep btBlkLen2 = true := rfl
private theorem btIndepZeroPad        : allPcIndep btBlkZeroPad = true := rfl
private theorem btIndepLeafCallPre    : allPcIndep btBlkLeafCallPre = true := rfl
private theorem btIndepLeafPost       : allPcIndep btBlkLeafPost = true := rfl
private theorem btIndepClimbAuth0     : allPcIndep btBlkClimbAuth0 = true := rfl
private theorem btIndepClimbAuth1     : allPcIndep btBlkClimbAuth1 = true := rfl
private theorem btIndepClimbAuth2     : allPcIndep btBlkClimbAuth2 = true := rfl
private theorem btIndepClimbAuthSave0 : allPcIndep btBlkClimbAuthSave0 = true := rfl
private theorem btIndepClimbAuthSave1 : allPcIndep btBlkClimbAuthSave1 = true := rfl
private theorem btIndepClimbAuthSave2 : allPcIndep btBlkClimbAuthSave2 = true := rfl
private theorem btIndepNoAuth0        : allPcIndep btBlkNoAuth0 = true := rfl
private theorem btIndepNoAuth1        : allPcIndep btBlkNoAuth1 = true := rfl
private theorem btIndepPush           : allPcIndep btBlkPush = true := rfl
private theorem btIndepMergePre0      : allPcIndep btBlkMergePre0 = true := rfl
private theorem btIndepMergePre1      : allPcIndep btBlkMergePre1 = true := rfl
private theorem btIndepMergePre2      : allPcIndep btBlkMergePre2 = true := rfl
private theorem btIndepMergePost      : allPcIndep btBlkMergePost = true := rfl
private theorem btIndepNextLeaf       : allPcIndep btBlkNextLeaf = true := rfl
private theorem btIndepEpilogue       : allPcIndep btBlkEpilogue = true := rfl

private theorem decode_lbu_x6_x5_0 :
    decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl

private theorem decode_lbu_x13_x5_0 :
    decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl

/-! ### 1.6 Register-Preservation and Pure-Block (`mem = []`) Witnesses -/

private theorem btPresPrologue       : regFilePreserved [.x2, .x22, .x23] btSymPrologue.res.st.regs = true := rfl
private theorem btPresLeafInit0      : regFilePreserved [.x24, .x25, .x26] btSymLeafInit0.res.st.regs = true := rfl
private theorem btPresLeafInit1a     : regFilePreserved [.x5, .x26] btSymLeafInit1a.res.st.regs = true := rfl
private theorem btPresLeafInit1b     : regFilePreserved [.x26] btSymLeafInit1b.res.st.regs = true := rfl
private theorem btPresParity         : regFilePreserved [.x5] btSymParity.res.st.regs = true := rfl
private theorem btPresPrfPre         : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] btSymPrfPre.res.st.regs = true := rfl
private theorem btPresPrfPost        : regFilePreserved [.x6, .x7, .x14, .x15, .x28, .x29] btSymPrfPost.res.st.regs = true := rfl
private theorem btPresSeedOdd        : regFilePreserved [.x7, .x14, .x15] btSymSeedOdd.res.st.regs = true := rfl
private theorem btPresSeedReady0     : regFilePreserved [.x16, .x27] btSymSeedReady0.res.st.regs = true := rfl
private theorem btPresSeedReady1     : regFilePreserved [.x27] btSymSeedReady1.res.st.regs = true := rfl
private theorem btPresHdrF0          : regFilePreserved [.x5, .x13, .x27] btSymHdrF0.res.st.regs = true := rfl
private theorem btPresHdrF1a         : regFilePreserved [.x5, .x13] btSymHdrF1a.res.st.regs = true := rfl
private theorem btPresHdrF1b         : regFilePreserved [.x13] btSymHdrF1b.res.st.regs = true := rfl
private theorem btPresTgtBranch      : regFilePreserved [] btSymTgtBranch.res.st.regs = true := rfl
private theorem btPresSplitPre1      : regFilePreserved [.x5] btSymSplitPre1.res.st.regs = true := rfl
private theorem btPresSplitPre2      : regFilePreserved [.x10, .x11, .x12, .x13] btSymSplitPre2.res.st.regs = true := rfl
private theorem btPresSplitMid       : regFilePreserved [.x10, .x11] btSymSplitMid.res.st.regs = true := rfl
private theorem btPresSplitPost1     : regFilePreserved [.x5] btSymSplitPost1.res.st.regs = true := rfl
private theorem btPresSplitPost2a    : regFilePreserved [.x6] btSymSplitPost2a.res.st.regs = true := rfl
private theorem btPresSplitPost2b    : regFilePreserved [.x5, .x6] btSymSplitPost2b.res.st.regs = true := rfl
private theorem btPresSplitPost2c    : regFilePreserved [.x6] btSymSplitPost2c.res.st.regs = true := rfl
private theorem btPresSplitPost3     : regFilePreserved [.x5, .x10, .x11, .x12, .x17] btSymSplitPost3.res.st.regs = true := rfl
private theorem btPresSplitDone      : regFilePreserved [] btSymSplitDone.res.st.regs = true := rfl
private theorem btPresFullPre        : regFilePreserved [.x10, .x11, .x12] btSymFullPre.res.st.regs = true := rfl
private theorem btPresChainDone      : regFilePreserved [.x5, .x6, .x24, .x25] btSymChainDone.res.st.regs = true := rfl
private theorem btPresLeafHdr0       : regFilePreserved [.x5, .x6] btSymLeafHdr0.res.st.regs = true := rfl
private theorem btPresLeafHdr1       : regFilePreserved [.x5] btSymLeafHdr1.res.st.regs = true := rfl
private theorem btPresLeafHdr2       : regFilePreserved [.x5, .x7, .x28, .x29] btSymLeafHdr2.res.st.regs = true := rfl
private theorem btPresCopy           : regFilePreserved [.x7, .x28, .x29, .x30] btSymCopy.res.st.regs = true := rfl
private theorem btPresLen0           : regFilePreserved [.x11] btSymLen0.res.st.regs = true := rfl
private theorem btPresLen1           : regFilePreserved [.x11] btSymLen1.res.st.regs = true := rfl
private theorem btPresLen2           : regFilePreserved [.x29] btSymLen2.res.st.regs = true := rfl
private theorem btPresZeroPad        : regFilePreserved [.x28] btSymZeroPad.res.st.regs = true := rfl
private theorem btPresLeafCallPre    : regFilePreserved [.x5, .x10, .x12] btSymLeafCallPre.res.st.regs = true := rfl
private theorem btPresLeafPost       : regFilePreserved [.x7, .x14, .x15, .x16, .x24, .x25] btSymLeafPost.res.st.regs = true := rfl
private theorem btPresClimbAuth0     : regFilePreserved [] btSymClimbAuth0.res.st.regs = true := rfl
private theorem btPresClimbAuth1     : regFilePreserved [] btSymClimbAuth1.res.st.regs = true := rfl
private theorem btPresClimbAuth2     : regFilePreserved [.x5] btSymClimbAuth2.res.st.regs = true := rfl
private theorem btPresClimbAuthSave0 : regFilePreserved [.x10, .x11] btSymClimbAuthSave0.res.st.regs = true := rfl
private theorem btPresClimbAuthSave1 : regFilePreserved [.x11] btSymClimbAuthSave1.res.st.regs = true := rfl
private theorem btPresClimbAuthSave2 : regFilePreserved [.x5, .x11] btSymClimbAuthSave2.res.st.regs = true := rfl
private theorem btPresNoAuth0        : regFilePreserved [] btSymNoAuth0.res.st.regs = true := rfl
private theorem btPresNoAuth1        : regFilePreserved [.x5] btSymNoAuth1.res.st.regs = true := rfl
private theorem btPresPush           : regFilePreserved [.x6, .x7] btSymPush.res.st.regs = true := rfl
private theorem btPresMergePre0      : regFilePreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30] btSymMergePre0.res.st.regs = true := rfl
private theorem btPresMergePre1      : regFilePreserved [.x5] btSymMergePre1.res.st.regs = true := rfl
private theorem btPresMergePre2      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] btSymMergePre2.res.st.regs = true := rfl
private theorem btPresMergePost      : regFilePreserved [.x5, .x7, .x14, .x15, .x16] btSymMergePost.res.st.regs = true := rfl
private theorem btPresNextLeaf       : regFilePreserved [.x22] btSymNextLeaf.res.st.regs = true := rfl
private theorem btPresEpilogue       : regFilePreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] btSymEpilogue.res.st.regs = true := rfl

private theorem btMemNilLeafInit0      : btSymLeafInit0.res.st.mem = [] := rfl
private theorem btMemNilLeafInit1a     : btSymLeafInit1a.res.st.mem = [] := rfl
private theorem btMemNilLeafInit1b     : btSymLeafInit1b.res.st.mem = [] := rfl
private theorem btMemNilParity         : btSymParity.res.st.mem = [] := rfl
private theorem btMemNilSeedOdd        : btSymSeedOdd.res.st.mem = [] := rfl
private theorem btMemNilSeedReady0     : btSymSeedReady0.res.st.mem = [] := rfl
private theorem btMemNilSeedReady1     : btSymSeedReady1.res.st.mem = [] := rfl
private theorem btMemNilHdrF0          : btSymHdrF0.res.st.mem = [] := rfl
private theorem btMemNilHdrF1a         : btSymHdrF1a.res.st.mem = [] := rfl
private theorem btMemNilHdrF1b         : btSymHdrF1b.res.st.mem = [] := rfl
private theorem btMemNilTgtBranch      : btSymTgtBranch.res.st.mem = [] := rfl
private theorem btMemNilSplitPre1      : btSymSplitPre1.res.st.mem = [] := rfl
private theorem btMemNilSplitPre2      : btSymSplitPre2.res.st.mem = [] := rfl
private theorem btMemNilSplitMid       : btSymSplitMid.res.st.mem = [] := rfl
private theorem btMemNilSplitPost1     : btSymSplitPost1.res.st.mem = [] := rfl
private theorem btMemNilSplitPost2a    : btSymSplitPost2a.res.st.mem = [] := rfl
private theorem btMemNilSplitPost2b    : btSymSplitPost2b.res.st.mem = [] := rfl
private theorem btMemNilSplitPost2c    : btSymSplitPost2c.res.st.mem = [] := rfl
private theorem btMemNilSplitPost3     : btSymSplitPost3.res.st.mem = [] := rfl
private theorem btMemNilSplitDone      : btSymSplitDone.res.st.mem = [] := rfl
private theorem btMemNilFullPre        : btSymFullPre.res.st.mem = [] := rfl
private theorem btMemNilLeafHdr0       : btSymLeafHdr0.res.st.mem = [] := rfl
private theorem btMemNilLeafHdr1       : btSymLeafHdr1.res.st.mem = [] := rfl
private theorem btMemNilLen0           : btSymLen0.res.st.mem = [] := rfl
private theorem btMemNilLen1           : btSymLen1.res.st.mem = [] := rfl
private theorem btMemNilLen2           : btSymLen2.res.st.mem = [] := rfl
private theorem btMemNilLeafCallPre    : btSymLeafCallPre.res.st.mem = [] := rfl
private theorem btMemNilLeafPost       : btSymLeafPost.res.st.mem = [] := rfl
private theorem btMemNilClimbAuth0     : btSymClimbAuth0.res.st.mem = [] := rfl
private theorem btMemNilClimbAuth1     : btSymClimbAuth1.res.st.mem = [] := rfl
private theorem btMemNilClimbAuth2     : btSymClimbAuth2.res.st.mem = [] := rfl
private theorem btMemNilClimbAuthSave0 : btSymClimbAuthSave0.res.st.mem = [] := rfl
private theorem btMemNilClimbAuthSave1 : btSymClimbAuthSave1.res.st.mem = [] := rfl
private theorem btMemNilClimbAuthSave2 : btSymClimbAuthSave2.res.st.mem = [] := rfl
private theorem btMemNilNoAuth0        : btSymNoAuth0.res.st.mem = [] := rfl
private theorem btMemNilNoAuth1        : btSymNoAuth1.res.st.mem = [] := rfl
private theorem btMemNilMergePre0      : btSymMergePre0.res.st.mem = [] := rfl
private theorem btMemNilMergePre1      : btSymMergePre1.res.st.mem = [] := rfl
private theorem btMemNilMergePost      : btSymMergePost.res.st.mem = [] := rfl
private theorem btMemNilNextLeaf       : btSymNextLeaf.res.st.mem = [] := rfl
private theorem btMemNilEpilogue       : btSymEpilogue.res.st.mem = [] := rfl

/-- Registers clobbered inside `bt_chain_loop` and leaf hash (`s0..s7, s10, sp` preserved). -/
private def btLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x27, .x28, .x29, .x30, .x31]

/-- Registers clobbered inside the body of `build_tree` during a single leaf (`s0..s7, sp` preserved). -/
private def btLeafClob : List Reg := .x26 :: btLoopClob

/-- Registers clobbered inside a subtree run (`s0..s5, s7, sp` preserved; `s6` updated to last leaf). -/
private def btSubtreeClob : List Reg := .x22 :: btLeafClob

/-! ============================================================================
    SECTION 2: Chain Loop (`bt_chain_loop` ↔ `leafM.goPairs`)
    ============================================================================ -/

/-! ### 2.1 Seed Generation (Even: PRF `ecall` + store `ODD_SEED`; Odd: load `ODD_SEED`) -/

private theorem btChainSeedEven_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun image s (hQuery (wirePrf isWct layer tree leaf pair skSeed)) 40
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 63) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x29] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1C00, 0x1C10)] s t ∧
        cost = ⟨40, 169, 1, 1⟩) := by
  have hsubPar : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) btBlkParity :=
    CodeAt.sub lay.hSeg0 19 2 (by decide)
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) btBlkPrfPre :=
    CodeAt.sub lay.hSeg0 21 26 (by decide)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 48)) btBlkPrfPost :=
    CodeAt.sub lay.hSeg0 48 11 (by decide)
  have hecall_code : btSeg0[47]? = some 0x00000073#32 := rfl
  -- Step 1: parity check (2*pair is even -> falls through to idx 21)
  have hstPar := symRun_reloc btSymParity btIndepParity hsubPar s hpc trivial
  set s1 := btSymParity.res.st.toState s
    (btSymParity.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved btPresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilParity s _
  have heven : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 by rfl,
      show (0#64 : Word).toNat = 0 by rfl, Nat.and_one_is_mod]
    omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 21) := by
    simp only [s1, SymState.toState_pc, btSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs8, heven]
    exact bv_reloc_idx base 19 2
  -- Step 2: build PRF query in HBUF (idx 21..46)
  have hstPre := symRun_reloc btSymPrfPre btIndepPrfPre hsubPre s1 hpc1 trivial
  set s2 := btSymPrfPre.res.st.toState s1
    (btSymPrfPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 :=
    SymState.regsPreserved btPresPrfPre s1 _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 47) := by
    simp only [s2, SymState.toState_pc, btSymPrfPre.res, E.eval]
    exact bv_reloc_idx base 21 26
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
    rw [CodeAt.fetch_at lay.hSeg0 47 _ hecall_code s2 hpc2, decode_ecall]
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
  -- Step 3: combine steps 0..46 + ecall + post (48..58)
  have hstPre28 : Steps image s 28 28 s2 := Steps.of_eq (hstPar.trans hstPre) rfl rfl
  have hPreHash := SimRun.steps_then hstPre28 (SimRun.of_hash hfEcall hs2_x5 hvalid hquery)
  rw [← bind_pure (hQuery (wirePrf isWct layer tree leaf pair skSeed))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 11)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 63) ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x29] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1C00, 0x1C10)] s t ∧
      c₂ = ⟨11, 11, 0, 0⟩)
    hPreHash (fun s3 ans c₁ ⟨_, ⟨hs3_eq, _⟩, _, _⟩ _ => by
      subst hs3_eq
      have hpc3 : (writeHash s2 ans).pc = base + BitVec.ofNat 64 (4 * 48) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc]; rfl
      have hstPost : Steps image (writeHash s2 ans) 11 11 _ :=
        symRun_reloc btSymPrfPost btIndepPrfPost hsubPost (writeHash s2 ans) hpc3 trivial
      set s4 := btSymPrfPost.res.st.toState (writeHash s2 ans)
        (btSymPrfPost.res.pc.eval (writeHash s2 ans) + (base + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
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
        exact bv_reloc_idx base 48 15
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
    (m₂ := 40) (by omega) ?_
  rintro t ans cost ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨rfl, hpc', h14, h15, ho0, ho1, hregs, hmem, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, ho0, ho1, hregs, hmem,
    by simp [ExecCost.add, blocks_wirePrf, ORACLE_QUERY_RISCV_CYCLES]⟩

private theorem btChainSeedOdd_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (pair : Nat) (hp : pair < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair + 1)) :
    ∃ t : MachineState,
      Steps image s 6 6 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 63) ∧
      t.getReg .x14 = s.getMem ADDR_ODD_SEED ∧
      t.getReg .x15 = s.getMem (ADDR_ODD_SEED + 8#64) ∧
      RegsPreserved [.x5, .x7, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) btBlkParity :=
    CodeAt.sub lay.hSeg0 19 2 (by decide)
  have hsubOdd : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) btBlkSeedOdd :=
    CodeAt.sub lay.hSeg0 59 4 (by decide)
  have hstPar := symRun_reloc btSymParity btIndepParity hsubPar s hpc trivial
  set s1 := btSymParity.res.st.toState s
    (btSymParity.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved btPresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilParity s _
  have hodd : (BitVec.ofNat 64 (2 * pair + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 by rfl,
      Nat.and_one_is_mod]
    omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 59) := by
    simp only [s1, SymState.toState_pc, btSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs8, hodd]
    exact bv_reloc_idx base 19 40
  have hstOdd := symRun_reloc btSymSeedOdd btIndepSeedOdd hsubOdd s1 hpc1 trivial
  set s2 := btSymSeedOdd.res.st.toState s1
    (btSymSeedOdd.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64))
  refine ⟨s2, Steps.of_eq (hstPar.trans hstOdd) rfl rfl, ?_, ?_, ?_,
    hregs1.trans (SymState.regsPreserved btPresSeedOdd s1 _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil btMemNilSeedOdd s1 _ a).trans (hmem1 a)⟩
  · simp only [s2, SymState.toState_pc, btSymSeedOdd.res, E.eval]
    exact bv_reloc_idx base 59 4
  · simp [s2, btSymSeedOdd.res, RegFile.get, E.eval, hmem1, ADDR_ODD_SEED]
  · simp [s2, btSymSeedOdd.res, RegFile.get, E.eval, hmem1, ADDR_ODD_SEED]

/-! ### 2.2 Chain Prep (`idx 63..79`) -/

private theorem btChainPrep_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (layer leaf ci : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hc : ci < 128)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 63))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 17 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 80) ∧
      t.getReg .x16 = 0#64 ∧
      t.getReg .x27 = packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0 ∧
      t.getReg .x13 = BitVec.ofNat 64 (treeMaxStep isWct layer) ∧
      RegsPreserved [.x5, .x13, .x16, .x27] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubR0 : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) btBlkSeedReady0 := CodeAt.sub lay.hSeg0 63 3 (by decide)
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) btBlkSeedReady1 := CodeAt.sub lay.hSeg0 66 1 (by decide)
  have hsubF0 : CodeAt image (base + BitVec.ofNat 64 (4 * 67)) btBlkHdrF0 := CodeAt.sub lay.hSeg0 67 9 (by decide)
  have hsubF1a : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) btBlkHdrF1a := CodeAt.sub lay.hSeg0 76 3 (by decide)
  have hsubF1b : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) btBlkHdrF1b := CodeAt.sub lay.hSeg0 79 1 (by decide)
  have hstR0 := symRun_reloc btSymSeedReady0 btIndepSeedReady0 hsubR0 s hpc trivial
  set s1 := btSymSeedReady0.res.st.toState s
    (btSymSeedReady0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
  have hregs1 : RegsPreserved [.x16, .x27] s s1 := SymState.regsPreserved btPresSeedReady0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilSeedReady0 s _
  have hs1_x16 : s1.getReg .x16 = 0#64 := by simp [s1, btSymSeedReady0.res, RegFile.get, E.eval]
  have hs1_x27 : s1.getReg .x27 = 0#64 := by simp [s1, btSymSeedReady0.res, RegFile.get, E.eval]
  have hsh8  : ((8#64 : Word).toNat % 64) = 8 := rfl
  have hsh12 : ((12#64 : Word).toNat % 64) = 12 := rfl
  have hsh16 : ((16#64 : Word).toNat % 64) = 16 := rfl
  have hsh28 : ((28#64 : Word).toNat % 64) = 28 := rfl
  cases isWct with
  | false =>
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 67) := by
      simp only [s1, SymState.toState_pc, btSymSeedReady0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 63 4
    have hstF0 := symRun_reloc btSymHdrF0 btIndepHdrF0 hsubF0 s1 hpc1 trivial
    set s2 := btSymHdrF0.res.st.toState s1
      (btSymHdrF0.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 67) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x13, .x27] s1 s2 := SymState.regsPreserved btPresHdrF0 s1 _
    refine ⟨12, s2, by omega, Steps.of_eq (hstR0.trans hstF0) rfl rfl, ?_,
      by rw [hregs2 .x16 (by decide), hs1_x16], ?_, ?_,
      hregs1.trans hregs2 (by decide) (by decide),
      fun a => (SymState.memEq_of_nil btMemNilHdrF0 s1 _ a).trans (hmem1 a)⟩
    · simp only [s2, SymState.toState_pc, btSymHdrF0.res, E.eval, CmpOp.eval,
        hregs1 .x8 (by decide), hs0]
      exact bv_reloc_idx base 67 13
    · simp only [s2, SymState.toState_getReg, btSymHdrF0.res, RegFile.get, E.eval, BinOp.eval,
        hs1_x27, hregs1 .x9 (by decide), hregs1 .x22 (by decide), hregs1 .x24 (by decide),
        hs1, hs6, hs8, hsh8, hsh12, hsh16, hsh28]
      exact packHdr0_F_base_or false layer leaf ci hl hlf hc
    · simp [s2, btSymHdrF0.res, RegFile.get, E.eval, treeMaxStep, HT_W]
  | true =>
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 66) := by
      simp only [s1, SymState.toState_pc, btSymSeedReady0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 63 3
    have hstR1 := symRun_reloc btSymSeedReady1 btIndepSeedReady1 hsubR1 s1 hpc1 trivial
    set s2 := btSymSeedReady1.res.st.toState s1
      (btSymSeedReady1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
    have hregs2 : RegsPreserved [.x27] s1 s2 := SymState.regsPreserved btPresSeedReady1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilSeedReady1 s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 67) := by
      simp only [s2, SymState.toState_pc, btSymSeedReady1.res, E.eval]
      exact bv_reloc_idx base 66 1
    have hs2_x27 : s2.getReg .x27 = 3#64 := by simp [s2, btSymSeedReady1.res, RegFile.get, E.eval]
    have hstF0 := symRun_reloc btSymHdrF0 btIndepHdrF0 hsubF0 s2 hpc2 trivial
    set s3 := btSymHdrF0.res.st.toState s2
      (btSymHdrF0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 67) - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x13, .x27] s2 s3 := SymState.regsPreserved btPresHdrF0 s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilHdrF0 s2 _ a).trans (hmem2 a)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 76) := by
      simp only [s3, SymState.toState_pc, btSymHdrF0.res, E.eval, CmpOp.eval,
        hregs2 .x8 (by decide), hregs1 .x8 (by decide), hs0]
      exact bv_reloc_idx base 67 9
    have hs3_x27 : s3.getReg .x27 = packHdr0 TAG_CIRCUIT KIND_F_WCT layer leaf ci 0 0 := by
      simp only [s3, SymState.toState_getReg, btSymHdrF0.res, RegFile.get, E.eval, BinOp.eval,
        hs2_x27, hregs2 .x9 (by decide), hregs2 .x22 (by decide), hregs2 .x24 (by decide),
        hregs1 .x9 (by decide), hregs1 .x22 (by decide), hregs1 .x24 (by decide),
        hs1, hs6, hs8, hsh8, hsh12, hsh16, hsh28]
      exact packHdr0_F_base_or true layer leaf ci hl hlf hc
    have hstF1a := symRun_reloc btSymHdrF1a btIndepHdrF1a hsubF1a s3 hpc3 trivial
    set s4 := btSymHdrF1a.res.st.toState s3
      (btSymHdrF1a.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 76) - 0x1000#64))
    have hregs4 : RegsPreserved [.x5, .x13] s3 s4 := SymState.regsPreserved btPresHdrF1a s3 _
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilHdrF1a s3 _ a).trans (hmem3 a)
    have hregs12 : RegsPreserved [.x16, .x27] s s2 := hregs1.trans hregs2 (by decide) (by decide)
    have hregs13 : RegsPreserved [.x5, .x13, .x16, .x27] s s3 := hregs12.trans hregs3 (by decide) (by decide)
    have hregs14 : RegsPreserved [.x5, .x13, .x16, .x27] s s4 := hregs13.trans hregs4 (fun _ h => h) (by decide)
    have hslt2 : BitVec.slt (BitVec.ofNat 64 layer) 2#64 = decide (layer < 2) := by
      rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl]; exact bv_ofNat_slt (by omega) (by decide)
    by_cases hl2 : layer < 2
    · refine ⟨16, s4, by omega, Steps.of_eq (((hstR0.trans hstR1).trans hstF0).trans hstF1a) rfl rfl, ?_,
        by rw [hregs4 .x16 (by decide), hregs3 .x16 (by decide), hregs2 .x16 (by decide), hs1_x16],
        by rw [hregs4 .x27 (by decide), hs3_x27]; rfl,
        by simp [s4, btSymHdrF1a.res, RegFile.get, E.eval, treeMaxStep, wctWc, WCT_WC_A, hl2],
        hregs14, hmem4⟩
      simp only [s4, SymState.toState_pc, btSymHdrF1a.res, E.eval, CmpOp.eval,
        hregs13 .x9 (by decide), hs1, hslt2, hl2, decide_true, ↓reduceIte]
      exact bv_reloc_idx base 76 4
    · have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 79) := by
        simp only [s4, SymState.toState_pc, btSymHdrF1a.res, E.eval, CmpOp.eval,
          hregs13 .x9 (by decide), hs1, hslt2, hl2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 76 3
      have hstF1b := symRun_reloc btSymHdrF1b btIndepHdrF1b hsubF1b s4 hpc4 trivial
      set s5 := btSymHdrF1b.res.st.toState s4
        (btSymHdrF1b.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
      have hregs5 : RegsPreserved [.x13] s4 s5 := SymState.regsPreserved btPresHdrF1b s4 _
      refine ⟨17, s5, le_rfl, Steps.of_eq ((((hstR0.trans hstR1).trans hstF0).trans hstF1a).trans hstF1b) rfl rfl, ?_,
        by rw [hregs5 .x16 (by decide), hregs4 .x16 (by decide), hregs3 .x16 (by decide), hregs2 .x16 (by decide), hs1_x16],
        by rw [hregs5 .x27 (by decide), hregs4 .x27 (by decide), hs3_x27]; rfl,
        by simp [s5, btSymHdrF1b.res, RegFile.get, E.eval, treeMaxStep, wctWc, WCT_WC_B, hl2],
        hregs14.trans hregs5 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilHdrF1b s4 _ a).trans (hmem4 a)⟩
      simp only [s5, SymState.toState_pc, btSymHdrF1b.res, E.eval]
      exact bv_reloc_idx base 79 1

/-! ### 2.3 Chain Body (`idx 80..113` ↔ `chainWithSave`) -/

private theorem treeL_le_20 (isWct : Bool) (layer : Nat) : treeL isWct layer ≤ 20 := by
  cases isWct
  · simp [treeL, HT_L]
  · simp [treeL, wctLc, WCT_LC_A, WCT_LC_B]; split <;> omega

private theorem treeL_pos (isWct : Bool) (layer : Nat) : 1 ≤ treeL isWct layer := by
  cases isWct
  · simp [treeL, HT_L]
  · simp [treeL, wctLc, WCT_LC_A, WCT_LC_B]; split <;> omega

private theorem treeMaxStep_le_71 (isWct : Bool) (layer : Nat) : treeMaxStep isWct layer ≤ 71 := by
  cases isWct
  · simp [treeMaxStep, HT_W]
  · simp [treeMaxStep, wctWc, WCT_WC_A, WCT_WC_B]; split <;> omega

private theorem btChainBody_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (layer tree leaf ci sigBase chainHiBase : Nat)
    (sv : Option (Nat → Nat)) (seed : Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hc : ci < treeL isWct layer)
    (hseed_hi : nodeHi seed = false)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 80))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs11 : s.getReg .x27 = packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (treeMaxStep isWct layer))
    (ha4 : s.getReg .x14 = nodeLo0 seed)
    (ha5 : s.getReg .x15 = nodeLo1 seed)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit seed))
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          vf ci ≤ treeMaxStep isWct layer ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci ∧
          sigBase + ci < TOTAL_NODES ∧
          s.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf ci) ∧
          chainHiBase + oddPrefix vf (ci + 1) ≤ HI_BITS ∧
          SigHiZero s (chainHiPred chainHiBase vf ci (ci + 1))) :
    SimRun image s (chainWithSave isWct layer tree leaf ci (treeMaxStep isWct layer) sv seed)
      (85 + 19 * treeMaxStep isWct layer)
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 114) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (match sv with
          | none =>
              res.2 = none ∧
              t.getReg .x17 = s.getReg .x17 ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside runChainMem s t
          | some vf =>
              ∃ mid, res.2 = some mid ∧
              t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (ci + 1)) ∧
              SigNodeLoAt t (sigBase + ci) (nodeLo mid) ∧
              (vf ci % 2 = 0 → SigHiBitAt t (chainHiBase + oddPrefix vf ci) (nodeHi mid)) ∧
              SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
                (chainHiPred chainHiBase vf ci (ci + 1)) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s t) ∧
        RegsPreserved (.x1 :: .x17 :: runChainClob) s t ∧
        cost.cycles ≤ 85 + 148 * treeMaxStep isWct layer) := by
  set maxStep := treeMaxStep isWct layer
  have hmax_le : maxStep ≤ 71 := treeMaxStep_le_71 isWct layer
  have hmax_odd : maxStep % 2 = 1 := treeMaxStep_odd isWct layer
  have hL_le20 : treeL isWct layer ≤ 20 := treeL_le_20 isWct layer
  have hc_lt256 : ci < 128 := by omega
  have hsubTgt : CodeAt image (base + BitVec.ofNat 64 (4 * 80)) btBlkTgtBranch :=
    CodeAt.sub lay.hSeg0 80 1 (by decide)
  have hstTgt : Steps image s 1 1 _ :=
    symRun_reloc btSymTgtBranch btIndepTgtBranch hsubTgt s hpc trivial
  set s1 := btSymTgtBranch.res.st.toState s
    (btSymTgtBranch.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 80) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresTgtBranch s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilTgtBranch s _
  cases sv with
  | none =>
    simp only [chainWithSave]
    have hne : (BitVec.ofNat 64 leaf != s.getReg .x20) = true := bne_iff_ne.mpr (Ne.symm hsv)
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [s1, SymState.toState_pc, btSymTgtBranch.res, E.eval, CmpOp.eval, hs6, hne, ↓reduceIte]
      exact bv_reloc_idx base 80 30
    have hsubFull : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) btBlkFullPre :=
      CodeAt.sub_off lay.hSeg2 1 3 (by decide)
    have hstFull : Steps image s1 3 3 _ :=
      symRun_reloc btSymFullPre btIndepFullPre hsubFull s1 hpc1 trivial
    set s2 := btSymFullPre.res.st.toState s1
      (btSymFullPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64))
    have hregs2 : RegsPreserved [.x10, .x11, .x12] s1 s2 := SymState.regsPreserved btPresFullPre s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilFullPre s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 113) := by
      simp only [s2, SymState.toState_pc, btSymFullPre.res, E.eval]
      exact bv_reloc_idx base 110 3
    have hstCall := lay.hCallRC3 s2 hpc2
    set s3 := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 114))).setPC rcBase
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
    refine hMap.conseq (m₂ := 85 + 19 * maxStep) (by omega) ?_
    rintro t res cost ⟨e, ⟨c', ⟨htpc, h14, h15, h16, hregsRC, hmemRC, rfl⟩, _, rfl⟩, rfl⟩ _
    have hra3 : s3.getReg .x1 = base + BitVec.ofNat 64 (4 * 114) := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    have hretPC : s3.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 114) := by
      rw [hra3]; exact base_add_4k_and_not1 lay.hSeg0 114 (by decide)
    have hmem_all : MemEqOutside runChainMem s t := fun a ha => (hmemRC a ha).trans (hmem3 a)
    have hregs_no17 : RegsPreserved (.x1 :: runChainClob) s t :=
      hregs_pre.trans hregsRC (fun _ h => h) (by decide)
    refine ⟨htpc.trans hretPC, h14, h15, h16,
      ⟨rfl, hregs_no17 .x17 (by decide),
        SigRegionPreserved.of_memEqOutside hmem_all (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega),
        MemAlignedEqOutside.of_memEqOutside hmem_all⟩,
      hregs_no17.mono (by decide), ?_⟩
    change ((ExecCost.mk 5 5 0 0).add _).cycles ≤ 85 + 148 * maxStep
    simp only [ExecCost.add]; split_ifs <;> dsimp only <;> omega
  | some vf =>
    rcases hsv with ⟨hs4, hvf_le, hdig, hsig_lt, ha7, hhi_le, hhi_zero⟩
    simp only [chainWithSave]
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 81) := by
      simp only [s1, SymState.toState_pc, btSymTgtBranch.res, E.eval, CmpOp.eval, hs6, hs4, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 80 1
    -- Split Pre1 (81..83) + lbu (84) + Split Pre2 (85..88) + jal run_chain (89)
    have hsubSP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 81)) btBlkSplitPre1 := CodeAt.sub lay.hSeg0 81 3 (by decide)
    have hsubSP2 : CodeAt image (base + BitVec.ofNat 64 (4 * 85)) btBlkSplitPre2 := CodeAt.sub lay.hSeg0 85 4 (by decide)
    have hlbu1_code : btSeg0[84]? = some 0x0002c303#32 := rfl
    have hstSP1 : Steps image s1 3 3 _ := symRun_reloc btSymSplitPre1 btIndepSplitPre1 hsubSP1 s1 hpc1 trivial
    set s2 := btSymSplitPre1.res.st.toState s1
      (btSymSplitPre1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved btPresSplitPre1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilSplitPre1 s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 84) := by
      simp only [s2, SymState.toState_pc, btSymSplitPre1.res, E.eval]
      exact bv_reloc_idx base 81 3
    have hs2_x5 : s2.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      simp only [s2, SymState.toState_getReg, btSymSplitPre1.res, RegFile.get, E.eval, BinOp.eval,
        hregs1 .x24 (by simp), hs8, ADDR_DIGITS]
      rw [BitVec.add_comm]
    have hflbu1 : fetch image s2 = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [CodeAt.fetch_at lay.hSeg0 84 _ hlbu1_code s2 hpc2, decode_lbu_x6_x5_0]
    have haddr_dig : s2.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      rw [hs2_x5]; simp [signExtend12]
    have hv_dig : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr_dig, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 1
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
    have hstLbu1 := Steps.of_lbu hflbu1 hv_dig
    set s3 := (s2.setReg .x6 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 85) := by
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
      (btSymSplitPre2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 85) - 0x1000#64))
    have hregs4 : RegsPreserved [.x10, .x11, .x12, .x13] s3 s4 := SymState.regsPreserved btPresSplitPre2 s3 _
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilSplitPre2 s3 _ a).trans (hmem3 a)
    have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 89) := by
      simp only [s4, SymState.toState_pc, btSymSplitPre2.res, E.eval]
      exact bv_reloc_idx base 85 4
    have hstCall1 := lay.hCallRC1 s4 hpc4
    set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 90))).setPC rcBase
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
    have hrc1 := runChain_spec_parity lay.hRunChain isWct layer tree leaf ci 0 (maxStep - vf ci) seed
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
      (m₂ := 61 + 19 * vf ci)
      (P₂ := fun _ mid _ t res c₂ =>
        res.2 = some mid ∧
        t.pc = base + BitVec.ofNat 64 (4 * 114) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (ci + 1)) ∧
        SigNodeLoAt t (sigBase + ci) (nodeLo mid) ∧
        (vf ci % 2 = 0 → SigHiBitAt t (chainHiBase + oddPrefix vf ci) (nodeHi mid)) ∧
        SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
          (chainHiPred chainHiBase vf ci (ci + 1)) s t ∧
        MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s t ∧
        RegsPreserved (.x1 :: .x17 :: runChainClob) s t ∧
        c₂.cycles ≤ 61 + 148 * vf ci)
      hPart1 (fun u1 mid c₁ ⟨c1', ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, _, hmid_par⟩, _, _⟩ _ => by
        have hu1_pc' : u1.pc = base + BitVec.ofNat 64 (4 * 90) := by
          rw [hu1_pc]; dsimp only [s5]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact base_add_4k_and_not1 lay.hSeg0 90 (by decide)
        have hregs_u1 : RegsPreserved (.x1 :: runChainClob) s u1 :=
          hregs_s5.trans hregsRC1 (fun _ h => h) (by decide)
        have hmem_u1 : MemEqOutside runChainMem s u1 := fun a ha => (hmemRC1 a ha).trans (hmem5 a)
        have hmid_hi_imp_even : nodeHi mid = true → vf ci % 2 = 0 := by
          intro hhi_t
          by_contra hodd
          have hst_even : (0 + (maxStep - vf ci)) % 2 = 0 := by omega
          have hfalse := hmid_par hst_even (fun _ => hseed_hi)
          rw [hfalse] at hhi_t; cases hhi_t
        have hhi_ok : nodeHi mid = true →
            chainHiBase + oddPrefix vf ci < HI_BITS ∧
            chainHiPred chainHiBase vf ci (ci + 1) (chainHiBase + oddPrefix vf ci) := by
          intro hhi_t
          have hev := hmid_hi_imp_even hhi_t
          have hstep : oddPrefix vf (ci + 1) = oddPrefix vf ci + 1 := by
            rw [oddPrefix_succ]; simp [hev]
          exact ⟨by omega, ⟨le_rfl, by omega⟩⟩
        -- idx 90..91 (a0 := s5 + s8; a1 := a7) + idx 92 (call write_sig_node)
        have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 90)) btBlkSplitMid :=
          CodeAt.sub_off lay.hSeg1 0 2 (by decide)
        have hstMid : Steps image u1 2 2 _ := symRun_reloc btSymSplitMid btIndepSplitMid hsubMid u1 hu1_pc' trivial
        set u2 := btSymSplitMid.res.st.toState u1
          (btSymSplitMid.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 90) - 0x1000#64))
        have hregs_u2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved btPresSplitMid u1 _
        have hmem_u2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil btMemNilSplitMid u1 _
        have hpc_u2 : u2.pc = base + BitVec.ofNat 64 (4 * 92) := by
          simp only [u2, SymState.toState_pc, btSymSplitMid.res, E.eval]
          exact bv_reloc_idx base 90 2
        have hstCallW := lay.hCallWSN1 u2 hpc_u2
        set u3 := (u2.setReg .x1 (base + BitVec.ofNat 64 (4 * 93))).setPC wsnBase
        have hregs_u3 : RegsPreserved [.x1] u2 u3 :=
          (setReg_regsPreserved (by decide) u2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_u3 : ∀ a, u3.getMem a = u1.getMem a := fun a => by
          dsimp only [u3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem_u2 a]
        have hu3_a0 : u3.getReg .x10 = BitVec.ofNat 64 (sigBase + ci) := by
          dsimp only [u3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [u2, SymState.toState_getReg, btSymSplitMid.res, RegFile.get, E.eval, BinOp.eval,
            hregs_u1 .x21 (by decide), hregs_u1 .x24 (by decide), hs5, hs8, bv_ofNat_add]
        have hu3_a1 : u3.getReg .x11 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf ci) := by
          dsimp only [u3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [u2, SymState.toState_getReg, btSymSplitMid.res, RegFile.get, E.eval,
            hregs_u1 .x17 (by decide), ha7]
        have hu3_14 : u3.getReg .x14 = nodeLo0 mid := by
          rw [hregs_u3 .x14 (by decide), hregs_u2 .x14 (by decide), hu1_14]
        have hu3_15 : u3.getReg .x15 = nodeLo1 mid := by
          rw [hregs_u3 .x15 (by decide), hregs_u2 .x15 (by decide), hu1_15]
        have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by
          rw [hregs_u3 .x16 (by decide), hregs_u2 .x16 (by decide), hu1_16]
        obtain ⟨u4, hstW, hu4_pc, hregsW, hu4_lo0, hu4_lo1, hu4_bit, hu4_out⟩ :=
          writeSigNode_spec lay.hWriteSig (sigBase + ci) hsig_lt (chainHiBase + oddPrefix vf ci) mid
            (fun h => (hhi_ok h).1) u3 rfl hu3_a0 (fun _ => hu3_a1) hu3_14 hu3_15 hu3_16
        have hu4_pc' : u4.pc = base + BitVec.ofNat 64 (4 * 93) := by
          rw [hu4_pc]; dsimp only [u3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact base_add_4k_and_not1 lay.hSeg0 93 (by decide)
        have hregs_u4 : RegsPreserved (.x1 :: runChainClob) s u4 :=
          ((hregs_u1.trans hregs_u2 (fun _ h => h) (by decide)).trans hregs_u3 (fun _ h => h) (by decide)).trans
            hregsW (fun _ h => h) (by decide)
        have hsig_u1 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) s u1 :=
          SigRegionPreserved.of_memEqOutside hmem_u1 (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
        have hsig_u3 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) s u3 :=
          hsig_u1.trans ⟨fun a _ _ _ => by unfold MachineState.getByte; rw [hmem_u3],
            fun b _ k _ _ => by unfold MachineState.getByte; rw [hmem_u3]⟩
        have hsig_w : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) u3 u4 :=
          SigRegionPreserved.of_writeSigNode le_rfl (by omega) hsig_lt hhi_ok hu4_bit hu4_out
        have hsig_u4 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) s u4 := hsig_u3.trans hsig_w
        have hnodeLo_u4 : SigNodeLoAt u4 (sigBase + ci) (nodeLo mid) := by
          refine ⟨?_, ?_⟩
          · rw [hu4_lo0]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo0, nodeLo, hi]
          · rw [hu4_lo1]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo1, nodeLo, hi]
        have hhiBit_u4 : vf ci % 2 = 0 → SigHiBitAt u4 (chainHiBase + oddPrefix vf ci) (nodeHi mid) := by
          intro hev
          have hstep : oddPrefix vf (ci + 1) = oddPrefix vf ci + 1 := by rw [oddPrefix_succ]; simp [hev]
          have hlt_bit : chainHiBase + oddPrefix vf ci < HI_BITS := by omega
          cases hnd : nodeHi mid with
          | true =>
            unfold SigHiBitAt
            rw [hu4_bit hnd ((chainHiBase + oddPrefix vf ci) % 8) (Nat.mod_lt _ (by decide)), if_pos rfl]
          | false =>
            have hhz_bit : SigHiBitAt s (chainHiBase + oddPrefix vf ci) false :=
              hhi_zero (chainHiBase + oddPrefix vf ci) hlt_bit ⟨le_rfl, by omega⟩
            unfold SigHiBitAt at hhz_bit ⊢
            rw [hu4_out _ (by
                right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)]
                simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega) (by simp [hnd])]
            unfold MachineState.getByte at hhz_bit ⊢
            rw [hmem_u3, hmem_u1 _ (by
              intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;>
              (left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)]
               simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega))]
            exact hhz_bit
        have hmem_u4 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s u4 := by
          have hm1 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) s u3 :=
            (MemAlignedEqOutside.of_memEqOutside hmem_u1).mono_ranges
              (fun r hr a ha => ha r (by simp [hr])) |>.trans (MemAlignedEqOutside.of_all hmem_u3)
          have hm2 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) u3 u4 :=
            (MemAlignedEqOutside.of_writeSigNode hsig_lt (fun h => (hhi_ok h).1) hu4_out).mono_ranges
              (fun r hr a ha => by simp at hr; subst hr; exact ha (0x0060, 0x0E50) (by simp))
          exact hm1.trans hm2
        -- idx 93..95 (SplitPost1) + idx 96 (lbu a3) + idx 97..102 (maxStep) + idx 103..107 (SplitPost3) + idx 108 (call run_chain)
        have hsubP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 93)) btBlkSplitPost1 := CodeAt.sub_off lay.hSeg1 3 3 (by decide)
        have hsubP2a : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) btBlkSplitPost2a := CodeAt.sub_off lay.hSeg1 7 2 (by decide)
        have hsubP2b : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) btBlkSplitPost2b := CodeAt.sub_off lay.hSeg1 9 3 (by decide)
        have hsubP2c : CodeAt image (base + BitVec.ofNat 64 (4 * 102)) btBlkSplitPost2c := CodeAt.sub_off lay.hSeg1 12 1 (by decide)
        have hsubP3 : CodeAt image (base + BitVec.ofNat 64 (4 * 103)) btBlkSplitPost3 := CodeAt.sub_off lay.hSeg1 13 5 (by decide)
        have hlbu2_code : btSeg1[6]? = some 0x0002c683#32 := rfl
        have hstP1 : Steps image u4 3 3 _ := symRun_reloc btSymSplitPost1 btIndepSplitPost1 hsubP1 u4 hu4_pc' trivial
        set u5 := btSymSplitPost1.res.st.toState u4
          (btSymSplitPost1.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
        have hregs_u5 : RegsPreserved [.x5] u4 u5 := SymState.regsPreserved btPresSplitPost1 u4 _
        have hmem_u5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil btMemNilSplitPost1 u4 _
        have hpc_u5 : u5.pc = base + BitVec.ofNat 64 (4 * 96) := by
          simp only [u5, SymState.toState_pc, btSymSplitPost1.res, E.eval]
          exact bv_reloc_idx base 93 3
        have hu5_x5 : u5.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
          simp only [u5, SymState.toState_getReg, btSymSplitPost1.res, RegFile.get, E.eval, BinOp.eval,
            hregs_u4 .x24 (by decide), hs8, ADDR_DIGITS]
          rw [BitVec.add_comm]
        have hflbu2 : fetch image u5 = some (.base (.LBU .x13 .x5 0#12)) := by
          have hpc_off : u5.pc = (base + BitVec.ofNat 64 (4 * 90)) + BitVec.ofNat 64 (4 * 6) := by
            rw [hpc_u5, BitVec.add_assoc, bv_ofNat_add]
          rw [CodeAt.fetch_at lay.hSeg1 6 _ hlbu2_code u5 hpc_off, decode_lbu_x13_x5_0]
        have haddr_dig2 : u5.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
          rw [hu5_x5]; simp [signExtend12]
        have hv_dig2 : accessValid (u5.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [haddr_dig2]; simpa [haddr_dig] using hv_dig
        have hstLbu2 := Steps.of_lbu hflbu2 hv_dig2
        set u6 := (u5.setReg .x13 ((u5.getByte (u5.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u5.pc + 4#64)
        have hpc_u6 : u6.pc = base + BitVec.ofNat 64 (4 * 97) := by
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
        -- idx 97..102 -> sets t1 = maxStep, pc = 103
        have hstMax : ∃ (km : Nat) (u7 : MachineState), km ≤ 6 ∧ Steps image u6 km km u7 ∧
            u7.pc = base + BitVec.ofNat 64 (4 * 103) ∧
            u7.getReg .x6 = BitVec.ofNat 64 maxStep ∧
            RegsPreserved [.x5, .x6] u6 u7 ∧
            (∀ a, u7.getMem a = u4.getMem a) := by
          have hst2a : Steps image u6 2 2 _ := symRun_reloc btSymSplitPost2a btIndepSplitPost2a hsubP2a u6 hpc_u6 trivial
          set u6a := btSymSplitPost2a.res.st.toState u6
            (btSymSplitPost2a.res.pc.eval u6 + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64))
          have hregs6a : RegsPreserved [.x6] u6 u6a := SymState.regsPreserved btPresSplitPost2a u6 _
          have hmem6a : ∀ a, u6a.getMem a = u4.getMem a := fun a =>
            (SymState.memEq_of_nil btMemNilSplitPost2a u6 _ a).trans (hmem_u6 a)
          have hu6_s0 : u6.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0) := by
            rw [hregs_u6 .x8 (by decide), hregs_u5 .x8 (by decide), hregs_u4 .x8 (by decide), hs0]
          have hu6_s1 : u6.getReg .x9 = BitVec.ofNat 64 layer := by
            rw [hregs_u6 .x9 (by decide), hregs_u5 .x9 (by decide), hregs_u4 .x9 (by decide), hs1]
          cases isWct with
          | false =>
            refine ⟨2, u6a, by omega, hst2a, ?_, ?_, hregs6a.mono (by decide), hmem6a⟩
            · simp only [u6a, SymState.toState_pc, btSymSplitPost2a.res, E.eval, CmpOp.eval, hu6_s0]
              exact bv_reloc_idx base 97 6
            · simp [u6a, btSymSplitPost2a.res, RegFile.get, E.eval, maxStep, treeMaxStep, HT_W]
          | true =>
            have hpc6a : u6a.pc = base + BitVec.ofNat 64 (4 * 99) := by
              simp only [u6a, SymState.toState_pc, btSymSplitPost2a.res, E.eval, CmpOp.eval, hu6_s0]
              exact bv_reloc_idx base 97 2
            have hst2b : Steps image u6a 3 3 _ := symRun_reloc btSymSplitPost2b btIndepSplitPost2b hsubP2b u6a hpc6a trivial
            set u6b := btSymSplitPost2b.res.st.toState u6a
              (btSymSplitPost2b.res.pc.eval u6a + (base + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
            have hregs6b : RegsPreserved [.x5, .x6] u6a u6b := SymState.regsPreserved btPresSplitPost2b u6a _
            have hmem6b : ∀ a, u6b.getMem a = u4.getMem a := fun a =>
              (SymState.memEq_of_nil btMemNilSplitPost2b u6a _ a).trans (hmem6a a)
            have hregs6ab : RegsPreserved [.x5, .x6] u6 u6b := hregs6a.trans hregs6b (by decide) (fun _ h => h)
            have hslt2 : BitVec.slt (BitVec.ofNat 64 layer) 2#64 = decide (layer < 2) := by
              rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl]; exact bv_ofNat_slt (by omega) (by decide)
            by_cases hl2 : layer < 2
            · refine ⟨5, u6b, by omega, Steps.of_eq (hst2a.trans hst2b) rfl rfl, ?_, ?_, hregs6ab, hmem6b⟩
              · simp only [u6b, SymState.toState_pc, btSymSplitPost2b.res, E.eval, CmpOp.eval,
                  hregs6a .x9 (by decide), hu6_s1, hslt2, hl2, decide_true, ↓reduceIte]
                exact bv_reloc_idx base 99 4
              · simp [u6b, btSymSplitPost2b.res, RegFile.get, E.eval, maxStep, treeMaxStep, wctWc, WCT_WC_A, hl2]
            · have hpc6b : u6b.pc = base + BitVec.ofNat 64 (4 * 102) := by
                simp only [u6b, SymState.toState_pc, btSymSplitPost2b.res, E.eval, CmpOp.eval,
                  hregs6a .x9 (by decide), hu6_s1, hslt2, hl2, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_idx base 99 3
              have hst2c : Steps image u6b 1 1 _ := symRun_reloc btSymSplitPost2c btIndepSplitPost2c hsubP2c u6b hpc6b trivial
              set u6c := btSymSplitPost2c.res.st.toState u6b
                (btSymSplitPost2c.res.pc.eval u6b + (base + BitVec.ofNat 64 (4 * 102) - 0x1000#64))
              refine ⟨6, u6c, le_rfl, Steps.of_eq ((hst2a.trans hst2b).trans hst2c) rfl rfl, ?_, ?_,
                hregs6ab.trans (SymState.regsPreserved btPresSplitPost2c u6b _) (fun _ h => h) (by decide),
                fun a => (SymState.memEq_of_nil btMemNilSplitPost2c u6b _ a).trans (hmem6b a)⟩
              · simp only [u6c, SymState.toState_pc, btSymSplitPost2c.res, E.eval]
                exact bv_reloc_idx base 102 1
              · simp [u6c, btSymSplitPost2c.res, RegFile.get, E.eval, maxStep, treeMaxStep, wctWc, WCT_WC_B, hl2]
        obtain ⟨km, u7, hkm, hstM, hpc_u7, hu7_x6, hregs_u7, hmem_u7⟩ := hstMax
        have hstP3 : Steps image u7 5 5 _ := symRun_reloc btSymSplitPost3 btIndepSplitPost3 hsubP3 u7 hpc_u7 trivial
        set u8 := btSymSplitPost3.res.st.toState u7
          (btSymSplitPost3.res.pc.eval u7 + (base + BitVec.ofNat 64 (4 * 103) - 0x1000#64))
        have hregs_u8 : RegsPreserved [.x5, .x10, .x11, .x12, .x17] u7 u8 := SymState.regsPreserved btPresSplitPost3 u7 _
        have hmem_u8 : ∀ a, u8.getMem a = u4.getMem a := fun a =>
          (SymState.memEq_of_nil btMemNilSplitPost3 u7 _ a).trans (hmem_u7 a)
        have hpc_u8 : u8.pc = base + BitVec.ofNat 64 (4 * 108) := by
          simp only [u8, SymState.toState_pc, btSymSplitPost3.res, E.eval]
          exact bv_reloc_idx base 103 5
        have hu8_a7 : u8.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (ci + 1)) := by
          have hu7_a7 : u7.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf ci) := by
            rw [hregs_u7 .x17 (by decide), hregs_u6 .x17 (by decide), hregs_u5 .x17 (by decide),
              hregs_u4 .x17 (by decide), ha7]
          have hmax_odd : maxStep % 2 = 1 := by
            cases isWct
            · simp [maxStep, treeMaxStep, HT_W]
            · simp [maxStep, treeMaxStep, wctWc, WCT_WC_A, WCT_WC_B]; split <;> omega
          have hsub_eq : BitVec.ofNat 64 maxStep - BitVec.ofNat 64 (vf ci) =
              BitVec.ofNat 64 (maxStep - vf ci) := bv_ofNat_sub hvf_le (by omega)
          have hmod_eq : (maxStep - vf ci) % 2 = if vf ci % 2 = 0 then 1 else 0 := by
            split_ifs <;> omega
          simp only [u8, SymState.toState_getReg, btSymSplitPost3.res, RegFile.get, E.eval, BinOp.eval,
            hu7_a7, hu7_x6, hregs_u7 .x13 (by decide), hu6_x13, hsub_eq,
            bv_ofNat_and_one_mod (maxStep - vf ci) (by omega), bv_ofNat_add]
          rw [hmod_eq, oddPrefix_succ, Nat.add_assoc]
        have hstCall2 := lay.hCallRC2 u8 hpc_u8
        set u9 := (u8.setReg .x1 (base + BitVec.ofNat 64 (4 * 109))).setPC rcBase
        have hregs_u9 : RegsPreserved [.x1] u8 u9 :=
          (setReg_regsPreserved (by decide) u8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_u9 : ∀ a, u9.getMem a = u4.getMem a := fun a => by
          dsimp only [u9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem_u8 a]
        have hregs_u4_u6 : RegsPreserved [.x5, .x13] u4 u6 :=
          hregs_u5.trans hregs_u6 (by decide) (by decide)
        have hregs_u4_u7 : RegsPreserved [.x5, .x6, .x13] u4 u7 :=
          hregs_u4_u6.trans hregs_u7 (by decide) (by decide)
        have hregs_u4_u9 : RegsPreserved (.x1 :: .x17 :: runChainClob) u4 u9 :=
          (hregs_u4_u7.trans hregs_u8 (by decide) (by decide)).trans hregs_u9 (fun _ h => h) (by decide)
        have hregs_s_u9 : RegsPreserved (.x1 :: .x17 :: runChainClob) s u9 :=
          hregs_u4.trans hregs_u4_u9 (by decide) (fun _ h => h)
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
        have hMidSteps : Steps image u1 ((if nodeHi mid then 17 else 7) + km + 13)
            ((if nodeHi mid then 17 else 7) + km + 13) u9 :=
          Steps.of_eq (((((((hstMid.trans hstCallW).trans hstW).trans hstP1).trans hstLbu2).trans hstM).trans hstP3).trans hstCall2)
            (by omega) (by omega)
        have hsubDone : CodeAt image (base + BitVec.ofNat 64 (4 * 109)) btBlkSplitDone :=
          CodeAt.sub_off lay.hSeg2 0 1 (by decide)
        have hRun2 := SimRun.steps_then hMidSteps hrc2
        have hRun2Done := SimRun.then_steps hRun2
          (f := fun v => btSymSplitDone.res.st.toState v
            (btSymSplitDone.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64)))
          (fun v e _ ⟨_, ⟨hv_pc, _⟩, _, _⟩ _ => by
            have hv_pc' : v.pc = base + BitVec.ofNat 64 (4 * 109) := by
              rw [hv_pc]; dsimp only [u9]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
              exact base_add_4k_and_not1 lay.hSeg0 109 (by decide)
            exact symRun_reloc btSymSplitDone btIndepSplitDone hsubDone v hv_pc' trivial)
        have hRun2Map := SimRun.map (fun e => (e, some mid)) hRun2Done
        rw [show (do let e ← chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid; pure (e, some mid)) =
          (fun e => (e, some mid)) <$> chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid by
          rw [map_eq_pure_bind]]
        refine hRun2Map.conseq (m₂ := 61 + 19 * vf ci)
          (by change ((if nodeHi mid = true then 17 else 7) + km + 13 + (14 + 19 * vf ci)) + 1 ≤ 61 + 19 * vf ci
              split_ifs <;> omega) ?_
        rintro t res c₂ ⟨e, ⟨v, _, ⟨c2', ⟨_, hv14, hv15, hv16, hregsRC2, hmemRC2, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
        set pcD := btSymSplitDone.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64)
        have hregsD : RegsPreserved [] v (btSymSplitDone.res.st.toState v pcD) :=
          SymState.regsPreserved btPresSplitDone v pcD
        have hmemD : ∀ a, (btSymSplitDone.res.st.toState v pcD).getMem a = v.getMem a :=
          SymState.memEq_of_nil btMemNilSplitDone v pcD
        have hsig_rc2_empty : SigRegionPreserved 0 0 (fun _ => False) u4 (btSymSplitDone.res.st.toState v pcD) :=
          SigRegionPreserved.of_memEqOutside
            (fun a ha => (hmemD a).trans ((hmemRC2 a ha).trans (hmem_u9 a)))
            (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
        have hsig_rc2 : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) u4 (btSymSplitDone.res.st.toState v pcD) :=
          hsig_rc2_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
        have hmem_rc2 : MemAlignedEqOutside ((0x0060, 0x0E50) :: runChainMem) u4 (btSymSplitDone.res.st.toState v pcD) :=
          (MemAlignedEqOutside.of_all hmem_u9).trans
            ((MemAlignedEqOutside.of_memEqOutside hmemRC2).mono_ranges (fun r hr a ha => ha r (by simp [hr])))
            |>.trans (MemAlignedEqOutside.of_all hmemD)
        refine ⟨rfl, ?_, by rw [hregsD .x14 (by simp), hv14], by rw [hregsD .x15 (by simp), hv15],
          by rw [hregsD .x16 (by simp), hv16],
          by rw [hregsD .x17 (by simp), hregsRC2 .x17 (by decide), hregs_u9 .x17 (by decide), hu8_a7],
          hsig_rc2_empty.preserves_sigNodeLoAt hsig_lt (by omega) hnodeLo_u4,
          fun hev => hsig_rc2_empty.preserves_sigHiBitAt (by
            have : oddPrefix vf (ci + 1) = oddPrefix vf ci + 1 := by rw [oddPrefix_succ]; simp [hev]
            simp [HI_BITS] at hhi_le; omega) (fun _ h => h) (hhiBit_u4 hev),
          hsig_u4.trans hsig_rc2,
          hmem_u4.trans hmem_rc2,
          (hregs_s_u9.trans hregsRC2 (fun _ h => h) (by decide)).trans hregsD (fun _ h => h) (by simp), ?_⟩
        · simp only [SymState.toState_pc, pcD, btSymSplitDone.res, E.eval]
          exact bv_reloc_idx base 109 5
        · have hcycD : btSymSplitDone.res.cycles = 1 := rfl
          simp only [ExecCost.add, hcycD]; split_ifs <;> dsimp only <;> omega)
    refine hPart12.conseq (m₂ := 85 + 19 * maxStep) (by omega) ?_
    rintro t res cost ⟨u1, mid, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, rfl, _⟩, _, rfl⟩, _,
      ⟨hres2, htpc, ht14, ht15, ht16, ht17, hsn, hsh, hsr, hma, hregs, hc2⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, ⟨mid, hres2, ht17, hsn, hsh, hsr, hma⟩, hregs, ?_⟩
    change (((ExecCost.mk 10 10 0 0).add _).add c₂).cycles ≤ 85 + 148 * maxStep
    simp only [ExecCost.add]; split_ifs <;> dsimp only at hc2 ⊢ <;> omega

/-! ### 2.4 Chain Store (`idx 114..123`) -/

private theorem btChainStore_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (L ci : Nat) (ends : List Node) (e : Node)
    (hL : L ≤ 20) (hci : ci < L) (hlen : ends.length = ci)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 114))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = nodeLo0 e)
    (ha5 : s.getReg .x15 = nodeLo1 e)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e)) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 124)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
      (∀ a : Word, a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) →
        a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x24, .x25] s t ∧
      MemEqOutside [(0x1A00, 0x1B40)] s t := by
  have hsubCD : CodeAt image (base + BitVec.ofNat 64 (4 * 114)) btBlkChainDone :=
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
    (btSymChainDone.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 114) - 0x1000#64))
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
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 114)) 0xfffffffffffffe84#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 114 10
  · simp only [t, SymState.toState_getReg, btSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs8, bv_ofNat_add]
  · simp only [t, SymState.toState_getReg, btSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs9, ha6, hs8]
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : ci < 64)]
    have hlt_hm : hiMaskOf ends.reverse < 2 ^ ci := by
      have := hiMaskOf_lt ends.reverse; rwa [List.length_reverse, hlen] at this
    have hbit2 := nodeHiBit_lt2 e
    have hpow20 : 2 ^ ci ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      have := Nat.mul_le_mul (by omega : nodeHiBit e ≤ 1) hpow20; omega
    rw [bv_or_shift_eq_add hlt_hm (by omega) hmul_lt, List.reverse_cons, hiMaskOf_append_singleton,
      List.length_reverse, hlen]
  · simp only [t, SymState.toState_getMem, btSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval, hs8, hsh4, ha4]
    have hc1 : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ (BitVec.ofNat 64 ci <<< 4) + 0x1a08#64 := by
      rw [haddr8']; exact hne08
    rw [if_neg hc1, if_pos haddr0.symm]
  · simp only [t, SymState.toState_getMem, btSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval, hs8, hsh4, ha5]
    rw [if_pos haddr8'.symm]
  · intro a ha
    have h1 := ha (0x1A00, 0x1B40) (by simp)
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

def SavedHolds (s : MachineState) (sigBase chainHiBase : Nat) (vf : Nat → Nat) (xs : List Node) : Prop :=
  ∀ i (hi : i < xs.length),
    SigNodeLoAt s (sigBase + i) (nodeLo xs[i]) ∧
    (vf i % 2 = 0 → SigHiBitAt s (chainHiBase + oddPrefix vf i) (nodeHi xs[i]))

def AuthHolds (s : MachineState) (sigBase L authHiBase : Nat) (xs : List Node) : Prop :=
  ∀ i (hi : i < xs.length),
    SigNodeLoAt s (sigBase + L + i) (nodeLo xs[i]) ∧
    (i % 2 = 1 → SigHiBitAt s (authHiBase + i / 2) (nodeHi xs[i]))

/-- Memory ranges touched by one chain step (excludes `ODD_SEED`, `TSTACK`, `DIGITS`, stack). -/
private def btChainStepMem : List (Nat × Nat) :=
  [(0x0060, 0x0E50), (0x1000, 0x1040), (0x1200, 0x1220), (0x1A00, 0x1B40)]

private def btChainStepMemNoSig : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1A00, 0x1B40)]

private theorem btChainStep_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (layer tree leaf ci sigBase chainHiBase : Nat)
    (sv : Option (Nat → Nat)) (seed : Node) (ends saved : List Node)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hci : ci < treeL isWct layer)
    (hends_len : ends.length = ci)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 63))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (treeL isWct layer))
    (ha4 : s.getReg .x14 = nodeLo0 seed)
    (ha5 : s.getReg .x15 = nodeLo1 seed)
    (hseed_hi : nodeHi seed = false)
    (hebuf : EbufHolds s ends.reverse)
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          vf ci ≤ treeMaxStep isWct layer ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci ∧
          sigBase + treeL isWct layer ≤ TOTAL_NODES ∧
          s.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf ci) ∧
          chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS ∧
          saved.length = ci ∧
          SavedHolds s sigBase chainHiBase vf saved.reverse ∧
          SigHiZero s (chainHiPred chainHiBase vf ci (treeL isWct layer))) :
    SimRun image s (chainWithSave isWct layer tree leaf ci (treeMaxStep isWct layer) sv seed)
      (115 + 19 * treeMaxStep isWct layer)
      (fun t res cost =>
        t.pc = (if ci + 1 < treeL isWct layer
          then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 124)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (res.1 :: ends).reverse) ∧
        EbufHolds t (res.1 :: ends).reverse ∧
        (match sv with
          | none =>
              res.2 = none ∧
              t.getReg .x17 = s.getReg .x17 ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside btChainStepMemNoSig s t
          | some vf =>
              ∃ mid, res.2 = some mid ∧
              t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (ci + 1)) ∧
              SavedHolds t sigBase chainHiBase vf (mid :: saved).reverse ∧
              SigHiZero t (chainHiPred chainHiBase vf (ci + 1) (treeL isWct layer)) ∧
              SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
                (chainHiPred chainHiBase vf ci (ci + 1)) s t ∧
              MemAlignedEqOutside btChainStepMem s t) ∧
        RegsPreserved btLoopClob s t ∧
        cost.cycles ≤ 115 + 148 * treeMaxStep isWct layer) := by
  set L := treeL isWct layer
  set maxStep := treeMaxStep isWct layer
  have hL_le20 : L ≤ 20 := treeL_le_20 isWct layer
  have hci_256 : ci < 128 := by omega
  have hseed_hiBit : nodeHiBit seed = 0 := by simp [nodeHiBit, hseed_hi]
  obtain ⟨kp, s1, hkp, hstP, hpc1, hs1_16, hs1_27, hs1_13, hregs1, hmem1⟩ :=
    btChainPrep_spec lay isWct layer leaf ci hl hlf hci_256 s hpc hs0 hs1 hs6 hs8
  have hbody := btChainBody_spec lay isWct layer tree leaf ci sigBase chainHiBase sv seed
    hl hlf hci hseed_hi s1 hpc1
    (by rw [hregs1 .x8 (by decide), hs0])
    (by rw [hregs1 .x9 (by decide), hs1])
    (by rw [hregs1 .x18 (by decide), hs2])
    (by rw [hregs1 .x21 (by decide), hs5])
    (by rw [hregs1 .x22 (by decide), hs6])
    (by rw [hregs1 .x24 (by decide), hs8])
    hs1_27 hs1_13
    (by rw [hregs1 .x14 (by decide), ha4])
    (by rw [hregs1 .x15 (by decide), ha5])
    (by rw [hs1_16, hseed_hiBit])
    (by cases sv with
        | none => rw [hregs1 .x20 (by decide)]; exact hsv
        | some vf =>
          rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, ha7, hhi_le, _, _, hhz⟩
          have hmono := oddPrefix_mono vf (show ci + 1 ≤ L by omega)
          refine ⟨by rw [hregs1 .x20 (by decide), hs4], hvf_le,
            by unfold MachineState.getByte; rw [hmem1]; exact hdig, by omega,
            by rw [hregs1 .x17 (by decide), ha7], by omega,
            fun idx hlt hpred => by
              unfold SigHiBitAt MachineState.getByte; rw [hmem1]
              dsimp only [chainHiPred] at hpred
              have hmono' : oddPrefix vf (ci + 1) ≤ oddPrefix vf (treeL isWct layer) := oddPrefix_mono vf (by omega)
              exact hhz idx hlt ⟨hpred.1, by omega⟩⟩)
  have hPart1 := SimRun.steps_then hstP hbody
  rw [← bind_pure (chainWithSave isWct layer tree leaf ci maxStep sv seed)]
  refine (SimRun.bind (ideal₂ := fun r => pure r) (m₂ := 10)
    (P₂ := fun _ res _ t r' c₂ =>
      r' = res ∧
      t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 124)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (res.1 :: ends).reverse) ∧
      EbufHolds t (res.1 :: ends).reverse ∧
      (match sv with
        | none =>
            res.2 = none ∧
            t.getReg .x17 = s.getReg .x17 ∧
            SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
            MemAlignedEqOutside btChainStepMemNoSig s t
        | some vf =>
            ∃ mid, res.2 = some mid ∧
            t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (ci + 1)) ∧
            SavedHolds t sigBase chainHiBase vf (mid :: saved).reverse ∧
            SigHiZero t (chainHiPred chainHiBase vf (ci + 1) L) ∧
            SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
              (chainHiPred chainHiBase vf ci (ci + 1)) s t ∧
            MemAlignedEqOutside btChainStepMem s t) ∧
      RegsPreserved btLoopClob s t ∧
      c₂ = ⟨10, 10, 0, 0⟩)
    hPart1 (fun u res c₁ ⟨c1', ⟨hupc, hu14, hu15, hu16, husv, hregsB, _⟩, _, _⟩ _ => by
      have hregs_su : RegsPreserved (.x1 :: .x17 :: .x27 :: runChainClob) s u :=
        hregs1.trans hregsB (by decide) (by decide)
      obtain ⟨t, hstSt, htpc, ht24, ht25, hte0, hte1, htne, hregsSt, hmemSt⟩ :=
        btChainStore_spec lay L ci ends res.1 hL_le20 hci hends_len u hupc
          (by rw [hregs_su .x24 (by decide), hs8])
          (by rw [hregs_su .x25 (by decide), hs9])
          (by rw [hregs_su .x26 (by decide), hs10])
          hu14 hu15 hu16
      have hebuf_u : EbufHolds u ends.reverse := by
        intro i hi
        have hi_lt : i < ci := by rw [List.length_reverse, hends_len] at hi; exact hi
        have hmem_ebuf : ∀ a : Word, a.toNat % 8 = 0 → 0x1a00 ≤ a.toNat → a.toNat < 0x1b40 →
            u.getMem a = s.getMem a := by
          intro a hal hlo hhi
          cases sv with
          | none =>
            exact (husv.2.2.2 a hal (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)).trans (hmem1 a)
          | some _ =>
            rcases husv with ⟨_, _, _, _, _, _, hma⟩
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
      have hsig_st_empty : SigRegionPreserved 0 0 (fun _ => False) u t :=
        SigRegionPreserved.of_memEqOutside hmemSt (by intro r hr; simp at hr; subst hr; omega)
      refine (SimRun.of_steps_val res hstSt).conseq le_rfl ?_
      rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, htpc, ht24, ht25, hebuf_t, ?_, hregs_su.trans hregsSt (by decide) (by decide), rfl⟩
      cases sv with
      | none =>
        rcases husv with ⟨hres2, hu17, hsr, hma⟩
        have hsr_su : SigRegionPreserved sigBase sigBase (fun _ => False) s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr
        have hsr_ut : SigRegionPreserved sigBase sigBase (fun _ => False) u t' :=
          hsig_st_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
        have hma_su : MemAlignedEqOutside btChainStepMemNoSig s u :=
          (MemAlignedEqOutside.of_all hmem1).trans
            (hma.mono_ranges (fun r hr a ha => by
              simp [runChainMem] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [btChainStepMemNoSig])))
        have hma_ut : MemAlignedEqOutside btChainStepMemNoSig u t' :=
          (MemAlignedEqOutside.of_memEqOutside hmemSt).mono_ranges
            (fun r hr a ha => by simp at hr; subst hr; exact ha (0x1A00, 0x1B40) (by simp [btChainStepMemNoSig]))
        exact ⟨hres2, by rw [hregsSt .x17 (by decide), hu17, hregs1 .x17 (by decide)],
          hsr_su.trans hsr_ut, hma_su.trans hma_ut⟩
      | some vf =>
        rcases hsv with ⟨_, _, _, hsig_le, _, hhi_le, hsaved_len, hsaved_holds, hhz⟩
        rcases husv with ⟨mid, hres2, hu17, hlo_u, hhi_u, hsr_u, hma_u⟩
        have hsr_su : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr_u
        have hsr_ut : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) u t' :=
          hsig_st_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
        have hsr_st : SigRegionPreserved (sigBase + ci) (sigBase + ci + 1)
            (chainHiPred chainHiBase vf ci (ci + 1)) s t' := hsr_su.trans hsr_ut
        have hma_su : MemAlignedEqOutside btChainStepMem s u :=
          (MemAlignedEqOutside.of_all hmem1).trans
            (hma_u.mono_ranges (fun r hr a ha => by
              simp [runChainMem] at hr; rcases hr with rfl | rfl | rfl <;> exact ha _ (by simp [btChainStepMem])))
        have hma_ut : MemAlignedEqOutside btChainStepMem u t' :=
          (MemAlignedEqOutside.of_memEqOutside hmemSt).mono_ranges
            (fun r hr a ha => by simp at hr; subst hr; exact ha (0x1A00, 0x1B40) (by simp [btChainStepMem]))
        refine ⟨mid, hres2, by rw [hregsSt .x17 (by decide), hu17], ?_, ?_, hsr_st, hma_su.trans hma_ut⟩
        · intro i hi
          simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_singleton, hsaved_len] at hi
          by_cases hilt : i < ci
          · have hi_rev : i < saved.reverse.length := by simp [hsaved_len, hilt]
            have hget : (mid :: saved).reverse[i] = saved.reverse[i] := by
              simp only [List.reverse_cons, List.getElem_append_left hi_rev]
            rw [hget]
            refine ⟨hsr_st.preserves_sigNodeLoAt (by omega) (by omega) (hsaved_holds i hi_rev).1, fun hev => ?_⟩
            have hlt_op := oddPrefix_lt_of_even vf hilt hev
            have hmono := oddPrefix_mono vf (show ci ≤ L by omega)
            exact hsr_st.preserves_sigHiBitAt (by simp [HI_BITS] at hhi_le; omega)
              (fun _ hp => by unfold chainHiPred at hp; omega) ((hsaved_holds i hi_rev).2 hev)
          · have heq : i = ci := by omega
            have hget : (mid :: saved).reverse[i]'(by simp [hsaved_len, heq]) = mid := by
              subst heq; simp [List.reverse_cons, hsaved_len]
            rw [hget, heq]
            refine ⟨hsig_st_empty.preserves_sigNodeLoAt (by omega) (by omega) hlo_u, fun hev => ?_⟩
            have hmono := oddPrefix_mono vf (show ci + 1 ≤ L by omega)
            have hstep : oddPrefix vf (ci + 1) = oddPrefix vf ci + 1 := by rw [oddPrefix_succ]; simp [hev]
            exact hsig_st_empty.preserves_sigHiBitAt (by simp [HI_BITS] at hhi_le; omega)
              (fun _ h => h) (hhi_u hev)
        · exact hsr_st.preserves_sigHiZero (fun idx _ hq hp => by unfold chainHiPred at hq hp; omega)
            (fun idx hlt hq => hhz idx hlt ⟨by
              have := oddPrefix_mono vf (show ci ≤ ci + 1 by omega); unfold chainHiPred at hq; omega, hq.2⟩))).conseq
    (m₂ := 115 + 19 * maxStep) (by omega) ?_
  rintro t res cost ⟨u, r0, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, hcyc1⟩, _, rfl⟩, _,
    ⟨rfl, htpc, ht24, ht25, hebuf_t, htsig, hregs, rfl⟩, _, rfl⟩ _
  refine ⟨htpc, ht24, ht25, hebuf_t, by cases sv <;> exact htsig, hregs, ?_⟩
  change ((ExecCost.mk kp kp 0 0 |>.add c1').add (ExecCost.mk 10 10 0 0)).cycles ≤ 115 + 148 * maxStep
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

private theorem btGoPairOne_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf pair sigBase chainHiBase : Nat)
    (sv : Option (Nat → Nat)) (ends saved : List Node)
    (hl : layer < 16) (hlf : leaf < 4096)
    (h2p : 2 * pair < treeL isWct layer)
    (hends_len : ends.length = 2 * pair)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (treeL isWct layer))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hebuf : EbufHolds s ends.reverse)
    (hsv : match sv with
      | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf ∧ saved = []
      | some vf =>
          s.getReg .x20 = BitVec.ofNat 64 leaf ∧
          (∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer) ∧
          (∀ ci < treeL isWct layer,
            (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
          sigBase + treeL isWct layer ≤ TOTAL_NODES ∧
          s.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (2 * pair)) ∧
          chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS ∧
          saved.length = 2 * pair ∧
          SavedHolds s sigBase chainHiBase vf saved.reverse ∧
          SigHiZero s (chainHiPred chainHiBase vf (2 * pair) (treeL isWct layer))) :
    SimRun image s
      (goPairOneM isWct skSeed layer tree leaf sv
        (treeL isWct layer) (treeMaxStep isWct layer) pair ends saved)
      (280 + 38 * treeMaxStep isWct layer)
      (fun t res cost =>
        let nextCnt := if 2 * pair + 1 < treeL isWct layer then 2 * pair + 2 else 2 * pair + 1
        t.pc = (if nextCnt < treeL isWct layer
          then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 124)) ∧
        t.getReg .x24 = BitVec.ofNat 64 nextCnt ∧
        res.1.length = nextCnt ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
        EbufHolds t res.1.reverse ∧
        (match sv with
          | none =>
              res.2 = [] ∧
              t.getReg .x17 = s.getReg .x17 ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside btGoPairsMemNoSig s t
          | some vf =>
              res.2.length = nextCnt ∧
              t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf nextCnt) ∧
              SavedHolds t sigBase chainHiBase vf res.2.reverse ∧
              SigHiZero t (chainHiPred chainHiBase vf nextCnt (treeL isWct layer)) ∧
              SigRegionPreserved sigBase (sigBase + treeL isWct layer)
                (chainHiPred chainHiBase vf 0 (treeL isWct layer)) s t ∧
              MemAlignedEqOutside btGoPairsMem s t) ∧
        RegsPreserved btLoopClob s t ∧
        cost.cycles ≤ 410 + 296 * treeMaxStep isWct layer) := by
  set L := treeL isWct layer
  set maxStep := treeMaxStep isWct layer
  have hL_le20 : L ≤ 20 := treeL_le_20 isWct layer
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
    (m₂ := 238 + 38 * maxStep)
    (P₂ := fun _ _ _ t res c₂ =>
      let nextCnt := if 2 * pair + 1 < L then 2 * pair + 2 else 2 * pair + 1
      t.pc = (if nextCnt < L then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 124)) ∧
      t.getReg .x24 = BitVec.ofNat 64 nextCnt ∧
      res.1.length = nextCnt ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
      EbufHolds t res.1.reverse ∧
      (match sv with
        | none =>
            res.2 = [] ∧
            t.getReg .x17 = s.getReg .x17 ∧
            SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
            MemAlignedEqOutside btGoPairsMemNoSig s t
        | some vf =>
            res.2.length = nextCnt ∧
            t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf nextCnt) ∧
            SavedHolds t sigBase chainHiBase vf res.2.reverse ∧
            SigHiZero t (chainHiPred chainHiBase vf nextCnt L) ∧
            SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s t ∧
            MemAlignedEqOutside btGoPairsMem s t) ∧
      RegsPreserved btLoopClob s t ∧
      c₂.cycles ≤ 238 + 296 * maxStep)
    hSeed0 (fun u0 ans _ ⟨hu0_pc, hu0_14, hu0_15, hu0_odd0, hu0_odd1, hregs0, hmem0, _⟩ _ => by
      have hma0_ns : MemAlignedEqOutside btGoPairsMemNoSig s u0 :=
        (MemAlignedEqOutside.of_memEqOutside hmem0).mono_ranges (fun r hr a ha => by
          simp at hr; rcases hr with rfl | rfl | rfl
          · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
          · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
          · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
      have hma0 : MemAlignedEqOutside btGoPairsMem s u0 :=
        hma0_ns.mono_ranges (fun r hr a ha => ha r (by simp [btGoPairsMem, btGoPairsMemNoSig] at hr ⊢; exact Or.inr hr))
      have hsr0_empty : SigRegionPreserved 0 0 (fun _ => False) s u0 :=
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
      have hEven := btChainStep_spec lay isWct layer tree leaf (2 * pair) sigBase chainHiBase sv
        (seedNode (ans.extractLsb' 0 128)) ends saved hl hlf h2p hends_len u0 hu0_pc
        (by rw [hregs0 .x8 (by decide), hs0]) (by rw [hregs0 .x9 (by decide), hs1])
        (by rw [hregs0 .x18 (by decide), hs2]) (by rw [hregs0 .x21 (by decide), hs5])
        (by rw [hregs0 .x22 (by decide), hs6]) (by rw [hregs0 .x24 (by decide), hs8])
        (by rw [hregs0 .x25 (by decide), hs9]) (by rw [hregs0 .x26 (by decide), hs10])
        hu0_14 hu0_15 (by simp [seedNode, nodeHi_mkNode]) hebuf_u0
        (by cases sv with
            | none => rw [hregs0 .x20 (by decide)]; exact hsv.1
            | some vf =>
              rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, ha7, hhi_le, hsaved_len, hsh, hhz⟩
              refine ⟨by rw [hregs0 .x20 (by decide), hs4], hvf_le (2 * pair) h2p, ?_, hsig_le,
                by rw [hregs0 .x17 (by decide), ha7], hhi_le, hsaved_len,
                fun i hi =>
                  ⟨hsr0_empty.preserves_sigNodeLoAt (by rw [List.length_reverse, hsaved_len] at hi; omega)
                    (by omega) (hsh i hi).1,
                   fun hev =>
                    have hlt_i : i < 2 * pair := by rw [List.length_reverse, hsaved_len] at hi; omega
                    have hlt_op := oddPrefix_lt_of_even vf (show i < L by omega) hev
                    hsr0_empty.preserves_sigHiBitAt (by simp [HI_BITS] at hhi_le; omega)
                      (fun _ h => h) ((hsh i hi).2 hev)⟩,
                hsr0_empty.preserves_sigHiZero (fun _ _ _ h => h) hhz⟩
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
        (m₂ := 122 + 19 * maxStep)
        (P₂ := fun _ _ _ t res c2' =>
          let nextCnt := if 2 * pair + 1 < L then 2 * pair + 2 else 2 * pair + 1
          t.pc = (if nextCnt < L then base + BitVec.ofNat 64 (4 * 19) else base + BitVec.ofNat 64 (4 * 124)) ∧
          t.getReg .x24 = BitVec.ofNat 64 nextCnt ∧
          res.1.length = nextCnt ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
          EbufHolds t res.1.reverse ∧
          (match sv with
            | none =>
                res.2 = [] ∧
                t.getReg .x17 = s.getReg .x17 ∧
                SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                MemAlignedEqOutside btGoPairsMemNoSig s t
            | some vf =>
                res.2.length = nextCnt ∧
                t.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf nextCnt) ∧
                SavedHolds t sigBase chainHiBase vf res.2.reverse ∧
                SigHiZero t (chainHiPred chainHiBase vf nextCnt L) ∧
                SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s t ∧
                MemAlignedEqOutside btGoPairsMem s t) ∧
          RegsPreserved btLoopClob s t ∧
          c2'.cycles ≤ 122 + 148 * maxStep)
        hEven (fun u1 r0 ce ⟨hu1_pc, hu1_24, hu1_25, hebuf_u1, husv1, hregs1, _⟩ _ => by
          have hL_eq : treeL isWct layer = L := rfl
          rw [hL_eq] at hu1_pc
          have hregs_su1 : RegsPreserved btLoopClob s u1 :=
            hregs0.trans hregs1 (by decide) (fun _ h => h)
          by_cases hodd_lt : 2 * pair + 1 < L
          · simp only [hodd_lt, ↓reduceIte] at hu1_pc ⊢
            have hodd_u1 : u1.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
                u1.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
              cases sv with
              | none =>
                exact ⟨(husv1.2.2.2 ADDR_ODD_SEED (by decide) (by intro r hr; simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hu0_odd0,
                       (husv1.2.2.2 (ADDR_ODD_SEED + 8#64) (by decide) (by intro r hr; simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hu0_odd1⟩
              | some _ =>
                rcases husv1 with ⟨_, _, _, _, _, _, hma1⟩
                exact ⟨(hma1 ADDR_ODD_SEED (by decide) (by intro r hr; simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hu0_odd0,
                       (hma1 (ADDR_ODD_SEED + 8#64) (by decide) (by intro r hr; simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hu0_odd1⟩
            obtain ⟨u2, hstOdd, hu2_pc, hu2_14, hu2_15, hregs2, hmem2⟩ :=
              btChainSeedOdd_spec lay pair (by omega) u1 hu1_pc hu1_24
            have hregs_su2 : RegsPreserved btLoopClob s u2 :=
              hregs_su1.trans hregs2 (fun _ h => h) (by decide)
            have hOdd := btChainStep_spec lay isWct layer tree leaf (2 * pair + 1) sigBase chainHiBase sv
              (seedNode (ans.extractLsb' 128 128)) (r0.1 :: ends)
              (match r0.2 with | some nd => nd :: saved | none => saved)
              hl hlf hodd_lt (by simp [hends_len]) u2 hu2_pc
              (by rw [hregs_su2 .x8 (by decide), hs0]) (by rw [hregs_su2 .x9 (by decide), hs1])
              (by rw [hregs_su2 .x18 (by decide), hs2]) (by rw [hregs_su2 .x21 (by decide), hs5])
              (by rw [hregs_su2 .x22 (by decide), hs6])
              (by rw [hregs2 .x24 (by decide), hu1_24])
              (by rw [hregs2 .x25 (by decide), hu1_25])
              (by rw [hregs_su2 .x26 (by decide), hs10])
              (by rw [hu2_14, hodd_u1.1]) (by rw [hu2_15, hodd_u1.2])
              (by simp [seedNode, nodeHi_mkNode])
              (fun i hi => by rw [hmem2, hmem2]; exact hebuf_u1 i hi)
              (by cases sv with
                  | none => rw [hregs_su2 .x20 (by decide)]; exact hsv.1
                  | some vf =>
                    rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, _, hhi_le, hsaved_len, _, _⟩
                    rcases husv1 with ⟨mid0, hres2_0, hu1_17, hsh1, hhz1, _, hma1⟩
                    rw [hres2_0]
                    refine ⟨by rw [hregs_su2 .x20 (by decide), hs4], hvf_le (2 * pair + 1) hodd_lt, ?_, hsig_le,
                      by rw [hregs2 .x17 (by decide), hu1_17], hhi_le,
                      by simp [hsaved_len],
                      fun i hi => ⟨⟨by rw [hmem2]; exact (hsh1 i hi).1.1, by rw [hmem2]; exact (hsh1 i hi).1.2⟩,
                        fun hev => by unfold SigHiBitAt MachineState.getByte; rw [hmem2]; exact (hsh1 i hi).2 hev⟩,
                      fun idx h1 h2 => by unfold SigHiBitAt MachineState.getByte; rw [hmem2]; exact hhz1 idx h1 h2⟩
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
            refine hOddMap.conseq (m₂ := 122 + 19 * maxStep) (by omega) ?_
            rintro t res c2' ⟨r1, ⟨co', ⟨htpc, ht24, ht25, hebuf_t, htsig, hregs3, hcyco⟩, _, rfl⟩, rfl⟩ _
            refine ⟨htpc, ht24, by simp [mkRes, hends_len], ht25, hebuf_t, ?_,
              hregs_su2.trans hregs3 (fun _ h => h) (fun _ h => h), ?_⟩
            · cases sv with
              | none =>
                have hsr1 : SigRegionPreserved sigBase sigBase (fun _ => False) s u1 :=
                  (hsr0_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)).trans husv1.2.2.1
                have hsr2 : SigRegionPreserved sigBase sigBase (fun _ => False) u1 u2 :=
                  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem2 a) (by intro r hr; cases hr)
                have hma1' : MemAlignedEqOutside btGoPairsMemNoSig u0 u1 :=
                  husv1.2.2.2.mono_ranges (fun r hr a ha => by
                    simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl
                    · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
                    · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
                    · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
                have hma3' : MemAlignedEqOutside btGoPairsMemNoSig u2 t :=
                  htsig.2.2.2.mono_ranges (fun r hr a ha => by
                    simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl
                    · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
                    · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
                    · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
                refine ⟨by simp [mkRes, husv1.1, htsig.1, hsv.2],
                  by rw [htsig.2.1, hregs2 .x17 (by decide), husv1.2.1, hregs0 .x17 (by decide)],
                  (hsr1.trans hsr2).trans htsig.2.2.1,
                  ((hma0_ns.trans hma1').trans (MemAlignedEqOutside.of_all hmem2)).trans hma3'⟩
              | some vf =>
                rcases hsv with ⟨_, _, _, _, _, _, hsaved_len, _, _⟩
                rcases husv1 with ⟨mid0, hres2_0, _, _, _, hsr1, hma1⟩
                rcases htsig with ⟨mid1, hres2_1, ht17, hsh3, hhz3, hsr3, hma3⟩
                have hmono0 : oddPrefix vf 0 ≤ oddPrefix vf (2 * pair) := oddPrefix_mono vf (by omega)
                have hmono1 : oddPrefix vf (2 * pair + 1) ≤ oddPrefix vf L := oddPrefix_mono vf (by omega)
                have hmono2 : oddPrefix vf 0 ≤ oddPrefix vf (2 * pair + 1) := oddPrefix_mono vf (by omega)
                have hmono3 : oddPrefix vf (2 * pair + 2) ≤ oddPrefix vf L := oddPrefix_mono vf (by omega)
                have hsr0' : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s u0 :=
                  hsr0_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
                have hsr1' : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) u0 u1 :=
                  hsr1.mono (fun _ h1 h2 => by omega) (fun _ _ hp => ⟨by unfold chainHiPred at hp; omega, by unfold chainHiPred at hp; omega⟩)
                have hsr2' : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) u1 u2 :=
                  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem2 a) (by intro r hr; cases hr)
                have hsr3' : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) u2 t :=
                  hsr3.mono (fun _ h1 h2 => by omega) (fun _ _ hp => by
                    unfold chainHiPred at hp ⊢
                    rw [show 2 * pair + 1 + 1 = 2 * pair + 2 by omega] at hp
                    exact ⟨by omega, by omega⟩)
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
                  ht17,
                  by simpa [mkRes, hres2_0, hres2_1] using hsh3,
                  hhz3,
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
              have hsr1 : SigRegionPreserved sigBase sigBase (fun _ => False) s t' :=
                (hsr0_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)).trans husv1.2.2.1
              have hma1' : MemAlignedEqOutside btGoPairsMemNoSig u0 t' :=
                husv1.2.2.2.mono_ranges (fun r hr a ha => by
                  simp [btChainStepMemNoSig] at hr; rcases hr with rfl | rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp [btGoPairsMemNoSig])
                  · exact ha (0x1200, 0x1220) (by simp [btGoPairsMemNoSig])
                  · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMemNoSig]); omega)
              exact ⟨by rw [husv1.1, hsv.2], by rw [husv1.2.1, hregs0 .x17 (by decide)],
                hsr1, hma0_ns.trans hma1'⟩
            | some vf =>
              rcases hsv with ⟨_, _, _, _, _, _, hsaved_len, _, _⟩
              rcases husv1 with ⟨mid0, hres2_0, hu1_17, hsh1, hhz1, hsr1, hma1⟩
              rw [hres2_0]
              have hmono0 : oddPrefix vf 0 ≤ oddPrefix vf (2 * pair) := oddPrefix_mono vf (by omega)
              have hmono1 : oddPrefix vf (2 * pair + 1) ≤ oddPrefix vf L := oddPrefix_mono vf (by omega)
              have hsr0' : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s u0 :=
                hsr0_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
              have hsr1' : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) u0 t' :=
                hsr1.mono (fun _ h1 h2 => by omega) (fun _ _ hp => ⟨by unfold chainHiPred at hp; omega, by unfold chainHiPred at hp; omega⟩)
              have hma1' : MemAlignedEqOutside btGoPairsMem u0 t' :=
                hma1.mono_ranges (fun r hr a ha => by
                  simp [btChainStepMem] at hr; rcases hr with rfl | rfl | rfl | rfl
                  · exact ha (0x0060, 0x0E50) (by simp [btGoPairsMem])
                  · exact ha (0x1000, 0x1040) (by simp [btGoPairsMem])
                  · exact ha (0x1200, 0x1220) (by simp [btGoPairsMem])
                  · have := ha (0x1A00, 0x1C10) (by simp [btGoPairsMem]); omega)
              exact ⟨by simp [hsaved_len], hu1_17, hsh1, hhz1, hsr0'.trans hsr1', hma0.trans hma1'⟩)).conseq
        (m₂ := 238 + 38 * maxStep) (by omega) ?_
      rintro t res c₂ ⟨u1, r0, ce, c2', ⟨_, _, _, _, _, _, hcyce⟩, _,
        ⟨htpc, ht24, hlen1, ht25, hebuf_t, htsig, hregs_all, hcyc2'⟩, _, rfl⟩ _
      refine ⟨htpc, ht24, hlen1, ht25, hebuf_t, htsig, hregs_all, ?_⟩
      simp only [ExecCost.add]; omega)).conseq
    (m₂ := 280 + 38 * maxStep) (by omega) ?_
  rintro t res cost ⟨u0, ans, c0, c₂, ⟨_, _, _, _, _, _, _, rfl⟩, _,
    ⟨htpc, ht24, hlen1, ht25, hebuf_t, htsig, hregs_all, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, ht24, hlen1, ht25, hebuf_t, by cases sv <;> exact htsig, hregs_all, ?_⟩
  change (ExecCost.mk 40 169 1 1 |>.add c₂).cycles ≤ 410 + 296 * maxStep
  simp only [ExecCost.add]; omega

private theorem btGoPairs_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf sigBase chainHiBase : Nat)
    (sv : Option (Nat → Nat))
    (hl : layer < 16) (hlf : leaf < 4096) :
    ∀ (rem pair : Nat) (ends saved : List Node) (s : MachineState),
      treeL isWct layer ≤ 2 * (pair + rem) →
      2 * (pair + rem) ≤ treeL isWct layer + 1 →
      (rem ≠ 0 → 2 * pair < treeL isWct layer) →
      ends.length = (if rem = 0 then treeL isWct layer else 2 * pair) →
      s.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 124) else base + BitVec.ofNat 64 (4 * 19)) →
      s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      (rem ≠ 0 → s.getReg .x24 = BitVec.ofNat 64 (2 * pair)) →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 (treeL isWct layer) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      EbufHolds s ends.reverse →
      (match sv with
        | none => s.getReg .x20 ≠ BitVec.ofNat 64 leaf ∧ saved = []
        | some vf =>
            s.getReg .x20 = BitVec.ofNat 64 leaf ∧
            (∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer) ∧
            (∀ ci < treeL isWct layer,
              (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
            sigBase + treeL isWct layer ≤ TOTAL_NODES ∧
            s.getReg .x17 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf (if rem = 0 then treeL isWct layer else 2 * pair)) ∧
            chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS ∧
            saved.length = (if rem = 0 then treeL isWct layer else 2 * pair) ∧
            SavedHolds s sigBase chainHiBase vf saved.reverse ∧
            SigHiZero s (chainHiPred chainHiBase vf (if rem = 0 then treeL isWct layer else 2 * pair) (treeL isWct layer))) →
      SimRun image s
        (leafM.goPairs isWct skSeed layer tree leaf sv
          (treeL isWct layer) (treeMaxStep isWct layer) pair rem ends saved)
        (rem * (280 + 38 * treeMaxStep isWct layer))
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 124) ∧
          res.1.length = treeL isWct layer ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          EbufHolds t res.1 ∧
          (match sv with
            | none =>
                res.2 = [] ∧
                t.getReg .x17 = s.getReg .x17 ∧
                SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                MemAlignedEqOutside btGoPairsMemNoSig s t
            | some vf =>
                res.2.length = treeL isWct layer ∧
                SavedHolds t sigBase chainHiBase vf res.2 ∧
                SigRegionPreserved sigBase (sigBase + treeL isWct layer)
                  (chainHiPred chainHiBase vf 0 (treeL isWct layer)) s t ∧
                MemAlignedEqOutside btGoPairsMem s t) ∧
          RegsPreserved btLoopClob s t ∧
          cost.cycles ≤ rem * (410 + 296 * treeMaxStep isWct layer)) := by
  set L := treeL isWct layer
  set maxStep := treeMaxStep isWct layer
  have hL_le20 : L ≤ 20 := treeL_le_20 isWct layer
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
      exact ⟨by simp [hsv.2], rfl, SigRegionPreserved.refl _ _ _ t, MemAlignedEqOutside.refl _ _⟩
    | some vf =>
      rcases hsv with ⟨_, _, _, _, _, _, hsaved_len, hsh, _⟩
      simp only [↓reduceIte] at hsaved_len
      exact ⟨by simp [hsaved_len], hsh, SigRegionPreserved.refl _ _ _ t, MemAlignedEqOutside.refl _ _⟩
  | succ rem' ih =>
    intro pair ends saved s hge hle h2p hends_len hpc hs0 hs1 hs2 hs5 hs6 hs8 hs9 hs10 hsk0 hsk1 hebuf hsv
    have h2p' : 2 * pair < L := h2p (Nat.succ_ne_zero _)
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hends_len hpc
    have hs8' : s.getReg .x24 = BitVec.ofNat 64 (2 * pair) := hs8 (Nat.succ_ne_zero _)
    rw [goPairs_succ_eq]
    have hOne := btGoPairOne_spec lay isWct skSeed layer tree leaf pair sigBase chainHiBase sv ends saved hl hlf h2p'
      hends_len s hpc hs0 hs1 hs2 hs5 hs6 hs8' hs9 hs10 hsk0 hsk1 hebuf
      (by cases sv with
          | none => exact hsv
          | some vf =>
            rcases hsv with ⟨hs4, hvf, hdig, hsig, ha7, hhi, hlen, hsh, hhz⟩
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at ha7 hlen hhz
            exact ⟨hs4, hvf, hdig, hsig, ha7, hhi, hlen, hsh, hhz⟩)
    refine (SimRun.bind
      (ideal₂ := fun p => leafM.goPairs isWct skSeed layer tree leaf sv L maxStep (pair + 1) rem' p.1 p.2)
      (m₂ := rem' * (280 + 38 * maxStep))
      (P₂ := fun _ _ _ t res c₂ =>
        t.pc = base + BitVec.ofNat 64 (4 * 124) ∧
        res.1.length = L ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        EbufHolds t res.1 ∧
        (match sv with
          | none =>
              res.2 = [] ∧
              t.getReg .x17 = s.getReg .x17 ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside btGoPairsMemNoSig s t
          | some vf =>
              res.2.length = L ∧
              SavedHolds t sigBase chainHiBase vf res.2 ∧
              SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s t ∧
              MemAlignedEqOutside btGoPairsMem s t) ∧
        RegsPreserved btLoopClob s t ∧
        c₂.cycles ≤ rem' * (410 + 296 * maxStep))
      hOne (fun u p _ ⟨hupc, hu24, hplen1, hu25, hebuf_u, husv, hregs1, _⟩ _ => by
        dsimp only at hupc hu24 hplen1 hu25 hebuf_u husv
        have hL_eq : treeL isWct layer = L := rfl
        rw [hL_eq] at hupc hu24 hplen1
        have hnext_eq : (if 2 * pair + 1 < L then 2 * pair + 2 else 2 * pair + 1) =
            (if rem' = 0 then L else 2 * (pair + 1)) := by
          cases rem' with
          | zero => rw [if_pos rfl]; split_ifs <;> omega
          | succ _ => rw [if_neg (Nat.succ_ne_zero _), if_pos (by omega)]; omega
        have hpc_u : u.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 124) else base + BitVec.ofNat 64 (4 * 19)) := by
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
              | none => exact (husv.2.2.2 16#64 (by decide) (by intro r hr; simp [btGoPairsMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hsk0
              | some _ => exact (husv.2.2.2.2.2 16#64 (by decide) (by intro r hr; simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hsk0)
          (by cases sv with
              | none => exact (husv.2.2.2 24#64 (by decide) (by intro r hr; simp [btGoPairsMemNoSig] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans hsk1
              | some _ => exact (husv.2.2.2.2.2 24#64 (by decide) (by intro r hr; simp [btGoPairsMem] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans hsk1)
          hebuf_u
          (by cases sv with
              | none => exact ⟨by rw [hregs1 .x20 (by decide)]; exact hsv.1, husv.1⟩
              | some vf =>
                rcases hsv with ⟨hs4, hvf, hdig, hsig, _, hhi, _, _, _⟩
                rcases husv with ⟨hplen2, hu17, hsh_u, hhz_u, _, hma_u⟩
                rw [hL_eq] at hplen2 hu17 hhz_u
                refine ⟨by rw [hregs1 .x20 (by decide), hs4], hvf, ?_, hsig,
                  by rw [hu17, hnext_eq], hhi,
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
        | none => exact ⟨htsig.1, htsig.2.1.trans husv.2.1, husv.2.2.1.trans htsig.2.2.1, husv.2.2.2.trans htsig.2.2.2⟩
        | some _ => exact ⟨htsig.1, htsig.2.1, husv.2.2.2.2.1.trans htsig.2.2.1, husv.2.2.2.2.2.trans htsig.2.2.2⟩)).conseq
      (m₂ := (rem' + 1) * (280 + 38 * maxStep))
      (by dsimp only [maxStep]; rw [Nat.succ_mul rem']; omega) ?_
    rintro t res cost ⟨u, p, c₁, c₂, ⟨_, _, _, _, _, _, _, hcyc1⟩, _,
      ⟨htpc, hlen1, ht25, hebuf_t, htsig, hregs_all, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen1, ht25, hebuf_t, htsig, hregs_all, ?_⟩
    have hms : treeMaxStep isWct layer = maxStep := rfl
    rw [hms] at hcyc1
    simp only [ExecCost.add]; rw [Nat.succ_mul rem']; omega

/-! ============================================================================
    SECTION 3: Leaf Hashing (`idx 11..18`, `124..165`) and Full `leafM` Spec
    ============================================================================ -/

/-! ### 3.1 `bt_cp` Copy Loop (`idx 141..146`) and `bt_zp` Zero-Pad Loop (`idx 151..153`) -/

private theorem btCopyLoop_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase) :
    ∀ (k off : Nat) (s : MachineState),
      1 ≤ k → off + k ≤ 40 →
      s.pc = base + BitVec.ofNat 64 (4 * 141) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * off) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * off) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * k) →
      ∃ t : MachineState,
        Steps image s (6 * k) (6 * k) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 147) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + k)) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        (∀ j < k, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (off + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (off + j)))) ∧
        (∀ a : Word,
          (a.toNat < 0x1010 + 8 * off ∨ 0x1010 + 8 * (off + k) ≤ a.toNat) →
          t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 141)) btBlkCopy :=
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
      (btSymCopy.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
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
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 147) := by
        simp only [s1, SymState.toState_pc, btSymCopy.res, E.eval, CmpOp.eval, BinOp.eval, hx29, hrem_eq]
        exact bv_reloc_idx base 141 6
      refine ⟨s1, hst, hpc1, hs1_x28, hregs1, ?_, ?_⟩
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_eq
      · intro a ha; apply hs1_ne; intro heq; rw [heq, hdst_toNat] at ha; omega
    | succ k'' =>
      have hne0 : (BitVec.ofNat 64 (8 * (k'' + 1)) != 0#64) = true := bne_iff_ne.mpr (by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this)
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 141) := by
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

private theorem btZeroPadLoop_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase) :
    ∀ (k start : Nat) (s : MachineState),
      1 ≤ k → start + k ≤ 48 →
      s.pc = base + BitVec.ofNat 64 (4 * 151) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * start) →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * (start + k)) →
      ∃ t : MachineState,
        Steps image s (3 * k) (3 * k) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 154) ∧
        RegsPreserved [.x28] s t ∧
        (∀ j < k, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * (start + j))) = 0#64) ∧
        (∀ a : Word,
          (a.toNat < 0x1000 + 8 * start ∨ 0x1000 + 8 * (start + k) ≤ a.toNat) →
          t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) btBlkZeroPad :=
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
      (btSymZeroPad.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 151) - 0x1000#64))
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
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 154) := by
        simp only [s1, SymState.toState_pc, btSymZeroPad.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29, hslt,
          ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 151 3
      refine ⟨s1, hst, hpc1, hregs1, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_zero
      · intro a ha; apply hs1_ne; intro heq; rw [heq, hcur_toNat] at ha; omega
    | succ k'' =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 151) := by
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

/-! ### 3.2 Leaf Hash (`idx 124..165`) and Full Leaf Spec (`idx 11..165` ↔ `leafM`) -/

private theorem btLeafHash_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (layer tree leaf : Nat) (endpoints : List Node)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hlen : endpoints.length = treeL isWct layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 124))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (treeL isWct layer))
    (hebuf : EbufHolds s endpoints) :
    SimRun image s
      (hQuery (if isWct then wireWctLeaf layer tree leaf endpoints
               else wireWotsLeaf layer tree leaf endpoints))
      (if isWct then 110 else 300)
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
        HoutEq t ans ∧
        t.getReg .x14 = nodeLo0 (ansNode128 ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode128 ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode128 ans)) ∧
        t.getReg .x17 = s.getReg .x17 ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved btLoopClob s t ∧
        MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
        cost.cycles ≤ (if isWct then 370 else 1100)) := by
  set L := treeL isWct layer
  set nBlocks := if isWct then 2 else 6
  have hL_le : L ≤ 20 := treeL_le_20 isWct layer
  have hsubH0 : CodeAt image (base + BitVec.ofNat 64 (4 * 124)) btBlkLeafHdr0 := CodeAt.sub_off lay.hSeg3 10 3 (by rw [btSeg3_len]; omega)
  have hsubH1 : CodeAt image (base + BitVec.ofNat 64 (4 * 127)) btBlkLeafHdr1 := CodeAt.sub_off lay.hSeg3 13 1 (by rw [btSeg3_len]; omega)
  have hsubH2 : CodeAt image (base + BitVec.ofNat 64 (4 * 128)) btBlkLeafHdr2 := CodeAt.sub_off lay.hSeg3 14 13 (by rw [btSeg3_len]; omega)
  have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 147)) btBlkLen0 := CodeAt.sub_off lay.hSeg3 33 2 (by rw [btSeg3_len]; omega)
  have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 149)) btBlkLen1 := CodeAt.sub_off lay.hSeg3 35 1 (by rw [btSeg3_len]; omega)
  have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 150)) btBlkLen2 := CodeAt.sub_off lay.hSeg3 36 1 (by rw [btSeg3_len]; omega)
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 154)) btBlkLeafCallPre := CodeAt.sub_off lay.hSeg3 40 4 (by rw [btSeg3_len]; omega)
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) btBlkLeafPost := CodeAt.sub_off lay.hSeg3 45 7 (by rw [btSeg3_len]; omega)
  have hecall_code : btSeg3[44]? = some 0x00000073#32 := rfl
  -- 1. Set t1 = HBUF, t0 = kind_leaf (124..127 -> 128)
  have hstep1 : ∃ (k1 : Nat) (s1 : MachineState), k1 ≤ 4 ∧ Steps image s k1 k1 s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 128) ∧
      s1.getReg .x6 = ADDR_HBUF ∧
      s1.getReg .x5 = BitVec.ofNat 64 (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) ∧
      RegsPreserved [.x5, .x6] s s1 ∧ (∀ a, s1.getMem a = s.getMem a) := by
    have hstH0 : Steps image s 3 3 _ := symRun_reloc btSymLeafHdr0 btIndepLeafHdr0 hsubH0 s hpc trivial
    set s0a := btSymLeafHdr0.res.st.toState s
      (btSymLeafHdr0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 124) - 0x1000#64))
    have hregs0a : RegsPreserved [.x5, .x6] s s0a := SymState.regsPreserved btPresLeafHdr0 s _
    have hmem0a : ∀ a, s0a.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilLeafHdr0 s _
    cases isWct with
    | false =>
      refine ⟨3, s0a, by omega, hstH0, ?_, by simp [s0a, btSymLeafHdr0.res, RegFile.get, E.eval, ADDR_HBUF],
        by simp [s0a, btSymLeafHdr0.res, RegFile.get, E.eval, KIND_WOTS_LEAF], hregs0a, hmem0a⟩
      simp only [s0a, SymState.toState_pc, btSymLeafHdr0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 124 4
    | true =>
      have hpc0a : s0a.pc = base + BitVec.ofNat 64 (4 * 127) := by
        simp only [s0a, SymState.toState_pc, btSymLeafHdr0.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 124 3
      have hstH1 : Steps image s0a 1 1 _ := symRun_reloc btSymLeafHdr1 btIndepLeafHdr1 hsubH1 s0a hpc0a trivial
      set s0b := btSymLeafHdr1.res.st.toState s0a
        (btSymLeafHdr1.res.pc.eval s0a + (base + BitVec.ofNat 64 (4 * 127) - 0x1000#64))
      have hregs0b : RegsPreserved [.x5] s0a s0b := SymState.regsPreserved btPresLeafHdr1 s0a _
      refine ⟨4, s0b, le_rfl, Steps.of_eq (hstH0.trans hstH1) rfl rfl, ?_,
        by rw [hregs0b .x6 (by decide)]; simp [s0a, btSymLeafHdr0.res, RegFile.get, E.eval, ADDR_HBUF],
        by simp [s0b, btSymLeafHdr1.res, RegFile.get, E.eval, KIND_WCT_LEAF],
        hregs0a.trans hregs0b (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLeafHdr1 s0a _ a).trans (hmem0a a)⟩
      simp only [s0b, SymState.toState_pc, btSymLeafHdr1.res, E.eval]
      exact bv_reloc_idx base 127 1
  obtain ⟨k1, s1, hk1, hst1, hpc1, hs1_x6, hs1_x5, hregs1, hmem1⟩ := hstep1
  -- 2. Pack header + store HBUF[0], HBUF[8] + init copy pointers (128..140 -> 141)
  have hoblH2 : btSymLeafHdr2.res.obligs s1 := by
    simp [Result.obligs, btSymLeafHdr2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_x6, ADDR_HBUF]
    decide
  have hst2 : Steps image s1 13 13 _ := symRun_reloc btSymLeafHdr2 btIndepLeafHdr2 hsubH2 s1 hpc1 hoblH2
  set s2 := btSymLeafHdr2.res.st.toState s1
    (btSymLeafHdr2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 128) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5, .x7, .x28, .x29] s1 s2 := SymState.regsPreserved btPresLeafHdr2 s1 _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 141) := by
    simp only [s2, SymState.toState_pc, btSymLeafHdr2.res, E.eval]
    exact bv_reloc_idx base 128 13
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
    have hhm_lt : hiMaskOf endpoints < 2 ^ 20 := by
      have h1 := hiMaskOf_lt endpoints
      have h2 : 2 ^ endpoints.length ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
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
  have hL_pos : 1 ≤ L := treeL_pos isWct layer
  obtain ⟨s3, hst3, hpc3, hs3_x28, hregs3, hcopy3, hout3⟩ :=
    btCopyLoop_spec lay (2 * L) 0 s2 (by omega) (by omega) hpc2
      (by simp [s2, btSymLeafHdr2.res, RegFile.get, E.eval, ADDR_EBUF])
      (by simp only [s2, SymState.toState_getReg, btSymLeafHdr2.res, RegFile.get, E.eval, BinOp.eval, hs1_x6])
      (by simp only [s2, SymState.toState_getReg, btSymLeafHdr2.res, RegFile.get, E.eval, BinOp.eval,
            hregs1 .x26 (by decide), hs10, hsh4, bv_ofNat_shl]
          congr 1; omega)
  -- 4. Set a1 = 64 * nBlocks, t4 = HBUF + a1 (147..150 -> 151)
  have hregs12 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s2 :=
    hregs1.trans hregs2 (by decide) (by decide)
  have hregs13 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s3 :=
    hregs12.trans hregs3 (by decide) (by decide)
  have hstep4 : ∃ (k4 : Nat) (s4 : MachineState), k4 ≤ 4 ∧ Steps image s3 k4 k4 s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      s4.getReg .x11 = BitVec.ofNat 64 (64 * nBlocks) ∧
      s4.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * (8 * nBlocks)) ∧
      RegsPreserved [.x11, .x29] s3 s4 ∧ (∀ a, s4.getMem a = s3.getMem a) := by
    have hstL0 : Steps image s3 2 2 _ := symRun_reloc btSymLen0 btIndepLen0 hsubL0 s3 hpc3 trivial
    set s3a := btSymLen0.res.st.toState s3
      (btSymLen0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 147) - 0x1000#64))
    have hregs3a : RegsPreserved [.x11] s3 s3a := SymState.regsPreserved btPresLen0 s3 _
    have hmem3a : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil btMemNilLen0 s3 _
    have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0) := by
      rw [hregs13 .x8 (by decide), hs0]
    have hs3_x6 : s3.getReg .x6 = ADDR_HBUF := by
      rw [hregs3 .x6 (by decide), hregs2 .x6 (by decide), hs1_x6]
    cases isWct with
    | false =>
      have hpc3a : s3a.pc = base + BitVec.ofNat 64 (4 * 150) := by
        simp only [s3a, SymState.toState_pc, btSymLen0.res, E.eval, CmpOp.eval, hs3_s0]
        exact bv_reloc_idx base 147 3
      have hstL2 : Steps image s3a 1 1 _ := symRun_reloc btSymLen2 btIndepLen2 hsubL2 s3a hpc3a trivial
      set s3b := btSymLen2.res.st.toState s3a
        (btSymLen2.res.pc.eval s3a + (base + BitVec.ofNat 64 (4 * 150) - 0x1000#64))
      have hregs3b : RegsPreserved [.x29] s3a s3b := SymState.regsPreserved btPresLen2 s3a _
      refine ⟨3, s3b, by omega, Steps.of_eq (hstL0.trans hstL2) rfl rfl, ?_,
        by rw [hregs3b .x11 (by decide)]; simp [s3a, btSymLen0.res, RegFile.get, E.eval, nBlocks],
        by simp [s3b, btSymLen2.res, RegFile.get, E.eval, BinOp.eval, hs3_x6,
                 s3a, btSymLen0.res, nBlocks],
        hregs3a.trans hregs3b (by decide) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLen2 s3a _ a).trans (hmem3a a)⟩
      simp only [s3b, SymState.toState_pc, btSymLen2.res, E.eval]
      exact bv_reloc_idx base 150 1
    | true =>
      have hpc3a : s3a.pc = base + BitVec.ofNat 64 (4 * 149) := by
        simp only [s3a, SymState.toState_pc, btSymLen0.res, E.eval, CmpOp.eval, hs3_s0]
        exact bv_reloc_idx base 147 2
      have hstL1 : Steps image s3a 1 1 _ := symRun_reloc btSymLen1 btIndepLen1 hsubL1 s3a hpc3a trivial
      set s3b := btSymLen1.res.st.toState s3a
        (btSymLen1.res.pc.eval s3a + (base + BitVec.ofNat 64 (4 * 149) - 0x1000#64))
      have hregs3b : RegsPreserved [.x11] s3a s3b := SymState.regsPreserved btPresLen1 s3a _
      have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilLen1 s3a _ a).trans (hmem3a a)
      have hpc3b : s3b.pc = base + BitVec.ofNat 64 (4 * 150) := by
        simp only [s3b, SymState.toState_pc, btSymLen1.res, E.eval]
        exact bv_reloc_idx base 149 1
      have hstL2 : Steps image s3b 1 1 _ := symRun_reloc btSymLen2 btIndepLen2 hsubL2 s3b hpc3b trivial
      set s3c := btSymLen2.res.st.toState s3b
        (btSymLen2.res.pc.eval s3b + (base + BitVec.ofNat 64 (4 * 150) - 0x1000#64))
      have hregs3c : RegsPreserved [.x29] s3b s3c := SymState.regsPreserved btPresLen2 s3b _
      have hregs3ab : RegsPreserved [.x11] s3 s3b := hregs3a.trans hregs3b (fun _ h => h) (fun _ h => h)
      have hs3b_x11 : s3b.getReg .x11 = BitVec.ofNat 64 (64 * nBlocks) := by
        simp [s3b, btSymLen1.res, RegFile.get, E.eval, nBlocks]
      refine ⟨4, s3c, le_rfl, Steps.of_eq ((hstL0.trans hstL1).trans hstL2) rfl rfl, ?_,
        by rw [hregs3c .x11 (by decide), hs3b_x11],
        by simp only [s3c, SymState.toState_getReg, btSymLen2.res, RegFile.get, E.eval, BinOp.eval,
             hregs3ab .x6 (by decide), hs3_x6, hs3b_x11]
           rfl,
        hregs3ab.trans hregs3c (by decide) (by decide),
        fun a => (SymState.memEq_of_nil btMemNilLen2 s3b _ a).trans (hmem3b a)⟩
      simp only [s3c, SymState.toState_pc, btSymLen2.res, E.eval]
      exact bv_reloc_idx base 150 1
  obtain ⟨k4, s4, hk4, hst4, hpc4, hs4_x11, hs4_x29, hregs4, hmem4⟩ := hstep4
  -- 5. Zero-pad loop (from word 2 + 2*L to word 8*nBlocks)
  set zpStart := 2 + 2 * L
  set zpCount := 8 * nBlocks - zpStart
  have hzp_pos : 1 ≤ zpCount := by
    cases isWct
    · simp [zpCount, zpStart, nBlocks, L, treeL, HT_L]
    · simp [zpCount, zpStart, nBlocks, L, treeL, wctLc, WCT_LC_A, WCT_LC_B]; split_ifs <;> omega
  have hzp_eq : zpStart + zpCount = 8 * nBlocks := by
    cases isWct
    · simp [zpCount, zpStart, nBlocks, L, treeL, HT_L]
    · simp [zpCount, zpStart, nBlocks, L, treeL, wctLc, WCT_LC_A, WCT_LC_B]; split_ifs <;> omega
  obtain ⟨s5, hst5, hpc5, hregs5, hzero5, hout5⟩ :=
    btZeroPadLoop_spec lay zpCount zpStart s4 hzp_pos (by cases isWct <;> simp [nBlocks] at hzp_eq ⊢ <;> omega) hpc4
      (by rw [hregs4 .x28 (by decide), hs3_x28]; congr 2; omega)
      (by rw [hs4_x29]; congr 2; omega)
  -- 6. Pre-ecall setup (154..157 -> 158)
  have hst6 : Steps image s5 4 4 _ := symRun_reloc btSymLeafCallPre btIndepLeafCallPre hsubPre s5 hpc5 trivial
  set s6 := btSymLeafCallPre.res.st.toState s5
    (btSymLeafCallPre.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 154) - 0x1000#64))
  have hregs6 : RegsPreserved [.x5, .x10, .x12] s5 s6 := SymState.regsPreserved btPresLeafCallPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil btMemNilLeafCallPre s5 _
  have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 158) := by
    simp only [s6, SymState.toState_pc, btSymLeafCallPre.res, E.eval]
    exact bv_reloc_idx base 154 4
  have hs5_x6 : s5.getReg .x6 = ADDR_HBUF := by
    rw [hregs5 .x6 (by decide), hregs4 .x6 (by decide), hregs3 .x6 (by decide), hregs2 .x6 (by decide), hs1_x6]
  have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, btSymLeafCallPre.res, RegFile.get, E.eval]
  have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, btSymLeafCallPre.res, RegFile.get, E.eval, hs5_x6]
  have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * nBlocks) := by
    rw [hregs6 .x11 (by decide), hregs5 .x11 (by decide), hs4_x11]
  have hs6_x12 : s6.getReg .x12 = ADDR_HOUT := by simp [s6, btSymLeafCallPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem_s6_out : MemEqOutside [(0x1000, 0x1180)] s s6 := by
    intro a ha
    have h1 := ha (0x1000, 0x1180) (by simp)
    have hnb_le : nBlocks ≤ 6 := by cases isWct <;> decide
    rw [hmem6 a, hout5 a (by omega), hmem4 a, hout3 a (by omega),
      hmem2_out a (by intro r hr; simp at hr; subst hr; omega), hmem1 a]
  -- 7. Verify hashInput s6 = wireWctLeaf / wireWotsLeaf
  have hfEcall : fetch image s6 = some (.base .ECALL) := by
    have hpc_off : s6.pc = (base + BitVec.ofNat 64 (4 * 114)) + BitVec.ofNat 64 (4 * 44) := by
      rw [hpc6, BitVec.add_assoc, bv_ofNat_add]
    rw [CodeAt.fetch_at lay.hSeg3 44 _ hecall_code s6 hpc_off, decode_ecall]
  have hvalid : hashArgumentsValid s6 = true :=
    hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT nBlocks hs6_x10 hs6_x11 hs6_x12
      (by cases isWct <;> decide) (by decide) (by cases isWct <;> decide) (by decide) (by decide)
  have hquery : hashInput s6 =
      (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints) := by
    have hnb_le : nBlocks ≤ 6 := by cases isWct <;> decide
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
  -- 8. Combine pre-steps + ecall + post-load (159..165 -> 166)
  have hPreSteps : Steps image s (k1 + 13 + 6 * (2 * L) + k4 + 3 * zpCount + 4)
      (k1 + 13 + 6 * (2 * L) + k4 + 3 * zpCount + 4) s6 :=
    Steps.of_eq (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6) (by omega) (by omega)
  have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs6_x5 hvalid hquery)
  have hregs_s6_x17 : s6.getReg .x17 = s.getReg .x17 := by
    rw [hregs6 .x17 (by decide), hregs5 .x17 (by decide), hregs4 .x17 (by decide), hregs13 .x17 (by decide)]
  have hregs_s6 : RegsPreserved btLoopClob s s6 :=
    ((hregs13.trans hregs4 (by decide) (by decide)).trans hregs5 (fun _ h => h) (by decide)).trans
      hregs6 (fun _ h => h) (by decide)
  rw [← bind_pure (hQuery (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 7)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
      HoutEq t ans ∧
      t.getReg .x14 = nodeLo0 (ansNode128 ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode128 ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode128 ans)) ∧
      t.getReg .x17 = s.getReg .x17 ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved btLoopClob s t ∧
      MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨7, 7, 0, 0⟩)
    hPreHash (fun s7 ans _ ⟨_, ⟨hs7_eq, _⟩, _, _⟩ _ => by
      subst hs7_eq
      have hpc7 : (writeHash s6 ans).pc = base + BitVec.ofNat 64 (4 * 159) := by
        rw [writeHash_pc, hpc6, BitVec.add_assoc]; rfl
      have hstPost : Steps image (writeHash s6 ans) 7 7 _ :=
        symRun_reloc btSymLeafPost btIndepLeafPost hsubPost (writeHash s6 ans) hpc7 trivial
      set s8 := btSymLeafPost.res.st.toState (writeHash s6 ans)
        (btSymLeafPost.res.pc.eval (writeHash s6 ans) + (base + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
      have hwWords := writeHash_getMem_words s6 ans
      rw [hs6_x12] at hwWords
      have hregs8 : RegsPreserved [.x7, .x14, .x15, .x16, .x24, .x25] (writeHash s6 ans) s8 :=
        SymState.regsPreserved btPresLeafPost _ _
      have hmem8 : ∀ a, s8.getMem a = (writeHash s6 ans).getMem a :=
        SymState.memEq_of_nil btMemNilLeafPost _ _
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_, ⟨by rw [hmem8, hwWords.1], by rw [hmem8, hwWords.2.1],
        by rw [hmem8, hwWords.2.2.1], by rw [hmem8, hwWords.2.2.2]⟩,
        ?_, ?_, ?_,
        by rw [hregs8 .x17 (by decide), writeHash_getReg, hregs_s6_x17],
        ?_, ?_,
        (hregs_s6.trans (writeHash_regsPreserved [] s6 ans) (fun _ h => h) (by simp)).trans
          hregs8 (fun _ h => h) (by decide),
        ?_, rfl⟩
      · simp only [s8, SymState.toState_pc, btSymLeafPost.res, E.eval]
        exact bv_reloc_idx base 159 7
      · simp only [s8, SymState.toState_getReg, btSymLeafPost.res, RegFile.get, E.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwWords.1, nodeLo0_ansNode128]
      · simp only [s8, SymState.toState_getReg, btSymLeafPost.res, RegFile.get, E.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hwWords.2.1, nodeLo1_ansNode128]
      · simp only [s8, SymState.toState_getReg, btSymLeafPost.res, RegFile.get, E.eval, nodeHiBit_ansNode128]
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
    (by cases isWct <;> simp [L, treeL, wctLc, WCT_LC_A, WCT_LC_B, HT_L, zpCount, zpStart, nBlocks] at * <;>
        (try split_ifs at *) <;> omega) ?_
  rintro t ans cost ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, htpc, hthout, ht14, ht15, ht16, ht17, ht24, ht25, hregs, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨htpc, hthout, ht14, ht15, ht16, ht17, ht24, ht25, hregs, hmem, ?_⟩
  simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]
  cases isWct <;> simp [L, treeL, wctLc, WCT_LC_A, WCT_LC_B, HT_L, zpCount, zpStart, nBlocks] at * <;>
    (try split_ifs at *) <;> omega

/-- Per-leaf step and cycle bounds exported to subtree induction. -/
def leafMaxSteps (isWct : Bool) : Nat := if isWct then 4600 else 30200
def leafMaxCycles (isWct : Bool) : Nat := if isWct then 30000 else 216000

private theorem btLeaf_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf sigBase chainHiBase : Nat)
    (sv : Option (Nat → Nat))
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
          (∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer) ∧
          (∀ ci < treeL isWct layer,
            (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
          sigBase + treeL isWct layer ≤ TOTAL_NODES ∧
          s.getReg .x17 = BitVec.ofNat 64 chainHiBase ∧
          chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS ∧
          SigHiZero s (chainHiPred chainHiBase vf 0 (treeL isWct layer))) :
    SimRun image s (leafM isWct skSeed layer tree leaf sv) (leafMaxSteps isWct)
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
        HoutEq t res.1 ∧
        t.getReg .x14 = nodeLo0 (ansNode128 res.1) ∧
        t.getReg .x15 = nodeLo1 (ansNode128 res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode128 res.1)) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        t.getReg .x26 = BitVec.ofNat 64 (treeL isWct layer) ∧
        (match sv with
          | none =>
              res.2 = [] ∧
              t.getReg .x17 = s.getReg .x17 ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside (btInnerMem 0) s t
          | some vf =>
              res.2.length = treeL isWct layer ∧
              SavedHolds t sigBase chainHiBase vf res.2 ∧
              SigRegionPreserved sigBase (sigBase + treeL isWct layer)
                (chainHiPred chainHiBase vf 0 (treeL isWct layer)) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem 0) s t) ∧
        RegsPreserved btLeafClob s t ∧
        cost.cycles ≤ leafMaxCycles isWct) := by
  set L := treeL isWct layer
  set maxStep := treeMaxStep isWct layer
  set numPairs := (L + 1) / 2
  have hsubI0 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) btBlkLeafInit0 := CodeAt.sub lay.hSeg0 11 4 (by decide)
  have hsubI1a : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) btBlkLeafInit1a := CodeAt.sub lay.hSeg0 15 3 (by decide)
  have hsubI1b : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) btBlkLeafInit1b := CodeAt.sub lay.hSeg0 18 1 (by decide)
  -- 1. Init s8 = 0, s9 = 0, s10 = L (idx 11..18 -> 19)
  have hInit : ∃ (ki : Nat) (s1 : MachineState), ki ≤ 8 ∧ Steps image s ki ki s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 19) ∧
      s1.getReg .x24 = 0#64 ∧ s1.getReg .x25 = 0#64 ∧ s1.getReg .x26 = BitVec.ofNat 64 L ∧
      RegsPreserved [.x5, .x24, .x25, .x26] s s1 ∧ (∀ a, s1.getMem a = s.getMem a) := by
    have hst0 : Steps image s 4 4 _ := symRun_reloc btSymLeafInit0 btIndepLeafInit0 hsubI0 s hpc trivial
    set s0a := btSymLeafInit0.res.st.toState s
      (btSymLeafInit0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs0a : RegsPreserved [.x24, .x25, .x26] s s0a := SymState.regsPreserved btPresLeafInit0 s _
    have hmem0a : ∀ a, s0a.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilLeafInit0 s _
    cases isWct with
    | false =>
      refine ⟨4, s0a, by omega, hst0, ?_,
        by simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval],
        by simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval],
        by simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval, L, treeL, HT_L],
        hregs0a.mono (by decide), hmem0a⟩
      simp only [s0a, SymState.toState_pc, btSymLeafInit0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_idx base 11 8
    | true =>
      have hpc0a : s0a.pc = base + BitVec.ofNat 64 (4 * 15) := by
        simp only [s0a, SymState.toState_pc, btSymLeafInit0.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_idx base 11 4
      have hst1a : Steps image s0a 3 3 _ := symRun_reloc btSymLeafInit1a btIndepLeafInit1a hsubI1a s0a hpc0a trivial
      set s0b := btSymLeafInit1a.res.st.toState s0a
        (btSymLeafInit1a.res.pc.eval s0a + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
      have hregs0b : RegsPreserved [.x5, .x26] s0a s0b := SymState.regsPreserved btPresLeafInit1a s0a _
      have hmem0b : ∀ a, s0b.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilLeafInit1a s0a _ a).trans (hmem0a a)
      have hslt2 : BitVec.slt (BitVec.ofNat 64 layer) 2#64 = decide (layer < 2) := by
        rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_slt (by omega) (by decide)]
      by_cases hlt2 : layer < 2
      · refine ⟨7, s0b, by omega, Steps.of_eq (hst0.trans hst1a) rfl rfl, ?_,
          by rw [hregs0b .x24 (by decide)]; simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval],
          by rw [hregs0b .x25 (by decide)]; simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval],
          by simp [s0b, btSymLeafInit1a.res, RegFile.get, E.eval, L, treeL, wctLc, WCT_LC_A, hlt2],
          hregs0a.trans hregs0b (by decide) (by decide), hmem0b⟩
        simp only [s0b, SymState.toState_pc, btSymLeafInit1a.res, E.eval, CmpOp.eval,
          hregs0a .x9 (by decide), hs1, hslt2, hlt2, decide_true, ↓reduceIte]
        exact bv_reloc_idx base 15 4
      · have hpc0b : s0b.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [s0b, SymState.toState_pc, btSymLeafInit1a.res, E.eval, CmpOp.eval,
            hregs0a .x9 (by decide), hs1, hslt2, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx base 15 3
        have hst1b : Steps image s0b 1 1 _ := symRun_reloc btSymLeafInit1b btIndepLeafInit1b hsubI1b s0b hpc0b trivial
        set s0c := btSymLeafInit1b.res.st.toState s0b
          (btSymLeafInit1b.res.pc.eval s0b + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
        have hregs0c : RegsPreserved [.x26] s0b s0c := SymState.regsPreserved btPresLeafInit1b s0b _
        refine ⟨8, s0c, le_rfl, Steps.of_eq ((hst0.trans hst1a).trans hst1b) rfl rfl, ?_,
          by rw [hregs0c .x24 (by decide), hregs0b .x24 (by decide)]; simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval],
          by rw [hregs0c .x25 (by decide), hregs0b .x25 (by decide)]; simp [s0a, btSymLeafInit0.res, RegFile.get, E.eval],
          by simp [s0c, btSymLeafInit1b.res, RegFile.get, E.eval, L, treeL, wctLc, WCT_LC_B, hlt2],
          (hregs0a.trans hregs0b (by decide) (by decide)).trans hregs0c (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil btMemNilLeafInit1b s0b _ a).trans (hmem0b a)⟩
        simp only [s0c, SymState.toState_pc, btSymLeafInit1b.res, E.eval]
        exact bv_reloc_idx base 18 1
  obtain ⟨ki, s1, hki, hstI, hpc1, hs1_24, hs1_25, hs1_26, hregs1, hmem1⟩ := hInit
  have hnp_ne : numPairs ≠ 0 := by
    cases isWct
    · simp [numPairs, L, treeL, HT_L]
    · simp [numPairs, L, treeL, wctLc, WCT_LC_A, WCT_LC_B]; split <;> omega
  -- 2. Run goPairs 0 numPairs [] []
  unfold leafM
  dsimp only
  have hgp := btGoPairs_spec lay isWct skSeed layer tree leaf sigBase chainHiBase sv hl hlf numPairs 0 [] [] s1
    (by cases isWct
        · simp [numPairs, L, treeL, HT_L]
        · simp [numPairs, L, treeL, wctLc, WCT_LC_A, WCT_LC_B]; split_ifs <;> omega)
    (by cases isWct
        · simp [numPairs, L, treeL, HT_L]
        · simp [numPairs, L, treeL, wctLc, WCT_LC_A, WCT_LC_B]; split_ifs <;> omega)
    (by intro _; have := treeL_pos isWct layer; omega)
    (by simp [hnp_ne])
    (by rw [if_neg hnp_ne]; exact hpc1)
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
          rcases hsv with ⟨hs4, hvf_le, hdig, hsig_le, ha7, hhi_le, hhz⟩
          refine ⟨by rw [hregs1 .x20 (by decide), hs4], hvf_le,
            fun ci hci => by unfold MachineState.getByte; rw [hmem1]; exact hdig ci hci,
            hsig_le,
            by simp only [hnp_ne, ↓reduceIte, Nat.mul_zero, oddPrefix, Finset.range_zero,
                Finset.filter_empty, Finset.card_empty, Nat.add_zero]
               rw [hregs1 .x17 (by decide), ha7],
            hhi_le, by simp [hnp_ne], fun i hi => by simp at hi,
            fun idx h1 h2 => by
              simp only [hnp_ne, ↓reduceIte, Nat.mul_zero] at h2
              unfold SigHiBitAt MachineState.getByte; rw [hmem1]; exact hhz idx h1 h2⟩)
  have hStep12 := SimRun.steps_then hstI hgp
  -- 3. Bind goPairs -> leaf hash -> pure (leafAns, saved)
  have hFull := SimRun.bind
    (ideal₂ := fun p => do
      let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf p.1
                            else wireWotsLeaf layer tree leaf p.1)
      pure (leafAns, p.2))
    (m₂ := if isWct then 110 else 300)
    (P₂ := fun _ _ _ t res c₂ =>
      t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
      HoutEq t res.1 ∧
      t.getReg .x14 = nodeLo0 (ansNode128 res.1) ∧
      t.getReg .x15 = nodeLo1 (ansNode128 res.1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode128 res.1)) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      t.getReg .x26 = BitVec.ofNat 64 L ∧
      (match sv with
        | none =>
            res.2 = [] ∧
            t.getReg .x17 = s.getReg .x17 ∧
            SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
            MemAlignedEqOutside (btInnerMem 0) s t
        | some vf =>
            res.2.length = L ∧
            SavedHolds t sigBase chainHiBase vf res.2 ∧
            SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s t ∧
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
      have hLHMap := SimRun.map (fun a => (a, p.2)) hLH
      rw [show (do let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf p.1 else wireWotsLeaf layer tree leaf p.1)
                   pure (leafAns, p.2)) =
          (fun a => (a, p.2)) <$> hQuery (if isWct then wireWctLeaf layer tree leaf p.1 else wireWotsLeaf layer tree leaf p.1) by
        rw [map_eq_pure_bind]]
      refine hLHMap.conseq le_rfl ?_
      rintro t res c₂ ⟨ans, ⟨htpc, hthout, ht14, ht15, ht16, ht17, ht24, ht25, hregs_lh, hmem_lh, hcyc_lh⟩, rfl⟩ _
      have hsig_lh_empty : SigRegionPreserved 0 0 (fun _ => False) u t :=
        SigRegionPreserved.of_memEqOutside hmem_lh (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
      refine ⟨htpc, hthout, ht14, ht15, ht16, ht24, ht25,
        by rw [hregs_lh .x26 (by decide), hregs_gp .x26 (by decide), hs1_26],
        ?_, hregs_su.trans hregs_lh (fun _ h => h) (by decide), hcyc_lh⟩
      cases sv with
      | none =>
        rcases husv with ⟨hp2, hu17, hsr_gp, hma_gp⟩
        have hsr_su : SigRegionPreserved sigBase sigBase (fun _ => False) s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr_gp
        have hsr_ut : SigRegionPreserved sigBase sigBase (fun _ => False) u t :=
          hsig_lh_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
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
        exact ⟨hp2, by rw [ht17, hu17, hregs1 .x17 (by decide)], hsr_su.trans hsr_ut, hma_su.trans hma_ut⟩
      | some vf =>
        rcases hsv with ⟨_, _, _, hsig_le, _, hhi_le, _⟩
        rcases husv with ⟨hp2_len, hsh_u, hsr_gp, hma_gp⟩
        have hsr_su : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) s u :=
          (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (by intro r hr; cases hr)).trans hsr_gp
        have hsr_ut : SigRegionPreserved sigBase (sigBase + L) (chainHiPred chainHiBase vf 0 L) u t :=
          hsig_lh_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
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
        refine ⟨hp2_len, fun i hi => ?_, hsr_su.trans hsr_ut, hma_su.trans hma_ut⟩
        have hiL : i < L := by dsimp only at hi; change p.2.length = L at hp2_len; omega
        refine ⟨hsig_lh_empty.preserves_sigNodeLoAt (by omega) (by omega) (hsh_u i hi).1, fun hev => ?_⟩
        have hlt_op := oddPrefix_lt_of_even vf hiL hev
        exact hsig_lh_empty.preserves_sigHiBitAt (by simp [HI_BITS] at hhi_le; omega)
          (fun _ h => h) ((hsh_u i hi).2 hev))
  refine hFull.conseq (m₂ := leafMaxSteps isWct)
    (by cases isWct <;> simp [leafMaxSteps, numPairs, L, treeL, treeMaxStep, wctLc, wctWc,
        WCT_LC_A, WCT_LC_B, WCT_WC_A, WCT_WC_B, HT_L, HT_W] at * <;> (try split_ifs at *) <;> omega) ?_
  rintro t res cost ⟨u, p, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, hthout, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, hthout, ht14, ht15, ht16, ht24, ht25, ht26, by cases sv <;> exact htsig, hregs, ?_⟩
  simp only [ExecCost.add]
  cases isWct <;> simp [leafMaxCycles, numPairs, L, treeL, treeMaxStep, wctLc, wctWc,
      WCT_LC_A, WCT_LC_B, WCT_WC_A, WCT_WC_B, HT_L, HT_W] at hcyc1 hcyc2 ⊢ <;> (try split_ifs at *) <;> omega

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

/-! ### 4.2 Auth-Path Sibling Check (`idx 166..178` → `179`) -/

private theorem btClimbAuth_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (layer height lvl nodeIdx sigBase L : Nat) (cur : Node) (targetLeaf : Option Nat)
    (hl : layer < 5) (hh : height ≤ 9) (hlvl : lvl ≤ height) (hni : nodeIdx < 4096) (_hL : L ≤ 20)
    (hcur_par : lvl % 2 = 0 → nodeHi cur = false)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 166))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 (if isWct then 1 else 0))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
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
          (lvl < height → nodeIdx = (tl / 2 ^ lvl) ^^^ 1 → lvl % 2 = 1 →
            SigHiZero s (fun b => b = treeAuthHiBase isWct layer + lvl / 2))) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 30 ∧
      Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 179) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t ∧
      (match targetLeaf with
        | none => ∀ a, t.getMem a = s.getMem a
        | some tl =>
            if lvl < height ∧ nodeIdx = (tl / 2 ^ lvl) ^^^ 1 then
              SigNodeLoAt t (sigBase + L + lvl) (nodeLo cur) ∧
              (lvl % 2 = 1 → SigHiBitAt t (treeAuthHiBase isWct layer + lvl / 2) (nodeHi cur)) ∧
              SigRegionPreserved (sigBase + L + lvl) (sigBase + L + lvl + 1)
                (fun b => lvl % 2 = 1 ∧ b = treeAuthHiBase isWct layer + lvl / 2) s t ∧
              MemAlignedEqOutside [(0x0060, 0x0E50)] s t
            else
              ∀ a, t.getMem a = s.getMem a) := by
  have hsubA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 166)) btBlkClimbAuth0 :=
    CodeAt.sub_off lay.hSeg3 52 1 (by rw [btSeg3_len]; omega)
  have hsubA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 167)) btBlkClimbAuth1 :=
    CodeAt.sub_off lay.hSeg3 53 1 (by rw [btSeg3_len]; omega)
  have hsubA2 : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) btBlkClimbAuth2 :=
    CodeAt.sub_off lay.hSeg3 54 3 (by rw [btSeg3_len]; omega)
  have hsubAS0 : CodeAt image (base + BitVec.ofNat 64 (4 * 171)) btBlkClimbAuthSave0 :=
    CodeAt.sub_off lay.hSeg3 57 4 (by rw [btSeg3_len]; omega)
  have hsubAS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 175)) btBlkClimbAuthSave1 :=
    CodeAt.sub_off lay.hSeg3 61 1 (by rw [btSeg3_len]; omega)
  have hsubAS2 : CodeAt image (base + BitVec.ofNat 64 (4 * 176)) btBlkClimbAuthSave2 :=
    CodeAt.sub_off lay.hSeg3 62 2 (by rw [btSeg3_len]; omega)
  have hst0 : Steps image s 1 1 _ := symRun_reloc btSymClimbAuth0 btIndepClimbAuth0 hsubA0 s hpc trivial
  set s1 := btSymClimbAuth0.res.st.toState s
    (btSymClimbAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 166) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresClimbAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilClimbAuth0 s _
  cases targetLeaf with
  | none =>
    refine ⟨1, s1, by omega, hst0, ?_, hregs1.mono (by decide), hmem1⟩
    simp only [s1, SymState.toState_pc, btSymClimbAuth0.res, E.eval, CmpOp.eval, htgt]
    exact bv_reloc_idx base 166 13
  | some tl =>
    rcases htgt with ⟨htl_lt, hs4, hsig_le, hhz⟩
    have hpow9 : 2 ^ height ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hh
    have hslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]
      rfl
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 167) := by
      simp only [s1, SymState.toState_pc, btSymClimbAuth0.res, E.eval, CmpOp.eval, hs4, hslt0,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 166 1
    have hst1 : Steps image s1 1 1 _ := symRun_reloc btSymClimbAuth1 btIndepClimbAuth1 hsubA1 s1 hpc1 trivial
    set s2 := btSymClimbAuth1.res.st.toState s1
      (btSymClimbAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 167) - 0x1000#64))
    have hregs2 : RegsPreserved [] s1 s2 := SymState.regsPreserved btPresClimbAuth1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil btMemNilClimbAuth1 s1 _ a).trans (hmem1 a)
    have hregs12 : RegsPreserved [] s s2 := hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)
    have hslt1 : BitVec.slt (BitVec.ofNat 64 lvl) (BitVec.ofNat 64 height) = decide (lvl < height) :=
      bv_ofNat_slt (by omega) (by omega)
    by_cases hlt : lvl < height
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 168) := by
        simp only [s2, SymState.toState_pc, btSymClimbAuth1.res, E.eval, CmpOp.eval,
          hregs1 .x24 (by simp), hregs1 .x19 (by simp), hs8, hs3, hslt1, hlt, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 167 1
      have hst2 : Steps image s2 3 3 _ := symRun_reloc btSymClimbAuth2 btIndepClimbAuth2 hsubA2 s2 hpc2 trivial
      set s3 := btSymClimbAuth2.res.st.toState s2
        (btSymClimbAuth2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 168) - 0x1000#64))
      have hregs3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved btPresClimbAuth2 s2 _
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilClimbAuth2 s2 _ a).trans (hmem2 a)
      have hregs13 : RegsPreserved [.x5] s s3 := hregs12.trans hregs3 (by simp) (fun _ h => h)
      have hsh_eq : (BitVec.ofNat 64 tl >>> ((BitVec.ofNat 64 lvl).toNat % 64)) ^^^ 1#64 =
          BitVec.ofNat 64 ((tl / 2 ^ lvl) ^^^ 1) := by
        rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : lvl < 64),
          bv_ofNat_ushiftRight (by omega), bv_xor_one_ofNat]
      have hxor_lt : (tl / 2 ^ lvl) ^^^ 1 < 2 ^ 13 := by
        have hd : tl / 2 ^ lvl < 2 ^ 9 := Nat.lt_of_le_of_lt (Nat.div_le_self tl _) (by omega)
        have h1 : (1 : Nat) < 2 ^ 9 := by decide
        have := Nat.xor_lt_two_pow hd h1
        omega
      by_cases hmatch : nodeIdx = (tl / 2 ^ lvl) ^^^ 1
      · simp only [hlt, hmatch, and_self, ↓reduceIte]
        have hbne : (BitVec.ofNat 64 nodeIdx != BitVec.ofNat 64 ((tl / 2 ^ lvl) ^^^ 1)) = false := by
          rw [hmatch]; simp
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 171) := by
          simp only [s3, SymState.toState_pc, btSymClimbAuth2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregs12 .x20 (by simp), hregs12 .x24 (by simp), hregs12 .x25 (by simp),
            hs4, hs8, hs9, hsh_eq, hbne, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx base 168 3
        -- idx 171..177: a0 := sigBase + L + lvl; a1 := treeAuthHiBase isWct layer + lvl / 2
        have hsh2 : ((2#64 : Word).toNat % 64) = 2 := rfl
        have hsh1 : ((1#64 : Word).toNat % 64) = 1 := rfl
        have hstepAS : ∃ (kas : Nat) (s4 : MachineState), kas ≤ 7 ∧ Steps image s3 kas kas s4 ∧
            s4.pc = base + BitVec.ofNat 64 (4 * 178) ∧
            s4.getReg .x10 = BitVec.ofNat 64 (sigBase + L + lvl) ∧
            s4.getReg .x11 = BitVec.ofNat 64 (treeAuthHiBase isWct layer + lvl / 2) ∧
            RegsPreserved [.x5, .x10, .x11] s3 s4 ∧ (∀ a, s4.getMem a = s.getMem a) := by
          have hstAS0 : Steps image s3 4 4 _ :=
            symRun_reloc btSymClimbAuthSave0 btIndepClimbAuthSave0 hsubAS0 s3 hpc3 trivial
          set s3a := btSymClimbAuthSave0.res.st.toState s3
            (btSymClimbAuthSave0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 171) - 0x1000#64))
          have hregs3a : RegsPreserved [.x10, .x11] s3 s3a := SymState.regsPreserved btPresClimbAuthSave0 s3 _
          have hmem3a : ∀ a, s3a.getMem a = s.getMem a := fun a =>
            (SymState.memEq_of_nil btMemNilClimbAuthSave0 s3 _ a).trans (hmem3 a)
          have hs3a_a0 : s3a.getReg .x10 = BitVec.ofNat 64 (sigBase + L + lvl) := by
            simp only [s3a, SymState.toState_getReg, btSymClimbAuthSave0.res, RegFile.get, E.eval, BinOp.eval,
              hregs13 .x21 (by decide), hregs13 .x26 (by decide), hregs13 .x24 (by decide),
              hs5, hs10, hs8, bv_ofNat_add]
          have hs3a_a1 : s3a.getReg .x11 = BitVec.ofNat 64 (4 * layer) := by
            simp only [s3a, SymState.toState_getReg, btSymClimbAuthSave0.res, RegFile.get, E.eval, BinOp.eval,
              hregs13 .x9 (by decide), hs1, hsh2, bv_ofNat_shl]
            congr 1; omega
          have hmid : ∃ (km : Nat) (s3b : MachineState), km ≤ 5 ∧ Steps image s3 km km s3b ∧
              s3b.pc = base + BitVec.ofNat 64 (4 * 176) ∧
              s3b.getReg .x10 = BitVec.ofNat 64 (sigBase + L + lvl) ∧
              s3b.getReg .x11 = BitVec.ofNat 64 (treeAuthHiBase isWct layer) ∧
              RegsPreserved [.x10, .x11] s3 s3b ∧ (∀ a, s3b.getMem a = s.getMem a) := by
            cases isWct with
            | true =>
              refine ⟨4, s3a, by omega, hstAS0, ?_, hs3a_a0,
                by simpa [treeAuthHiBase, wctAuthHiBase] using hs3a_a1, hregs3a, hmem3a⟩
              simp only [s3a, SymState.toState_pc, btSymClimbAuthSave0.res, E.eval, CmpOp.eval,
                hregs13 .x8 (by decide), hs0]
              exact bv_reloc_idx base 171 5
            | false =>
              have hpc3a : s3a.pc = base + BitVec.ofNat 64 (4 * 175) := by
                simp only [s3a, SymState.toState_pc, btSymClimbAuthSave0.res, E.eval, CmpOp.eval,
                  hregs13 .x8 (by decide), hs0]
                exact bv_reloc_idx base 171 4
              have hstAS1 : Steps image s3a 1 1 _ :=
                symRun_reloc btSymClimbAuthSave1 btIndepClimbAuthSave1 hsubAS1 s3a hpc3a trivial
              set s3b := btSymClimbAuthSave1.res.st.toState s3a
                (btSymClimbAuthSave1.res.pc.eval s3a + (base + BitVec.ofNat 64 (4 * 175) - 0x1000#64))
              have hregs3b : RegsPreserved [.x11] s3a s3b := SymState.regsPreserved btPresClimbAuthSave1 s3a _
              refine ⟨5, s3b, le_rfl, Steps.of_eq (hstAS0.trans hstAS1) rfl rfl, ?_,
                by rw [hregs3b .x10 (by decide), hs3a_a0],
                by simp only [s3b, SymState.toState_getReg, btSymClimbAuthSave1.res, RegFile.get, E.eval, BinOp.eval,
                     hs3a_a1, bv_ofNat_add, treeAuthHiBase, htAuthHiBase, Bool.false_eq_true, ↓reduceIte]
                   congr 1; omega,
                hregs3a.trans hregs3b (fun _ h => h) (by decide),
                fun a => (SymState.memEq_of_nil btMemNilClimbAuthSave1 s3a _ a).trans (hmem3a a)⟩
              simp only [s3b, SymState.toState_pc, btSymClimbAuthSave1.res, E.eval]
              exact bv_reloc_idx base 175 1
          obtain ⟨km, s3b, hkm, hstM, hpc3b, hs3b_a0, hs3b_a1, hregs3b, hmem3b⟩ := hmid
          have hstAS2 : Steps image s3b 2 2 _ :=
            symRun_reloc btSymClimbAuthSave2 btIndepClimbAuthSave2 hsubAS2 s3b hpc3b trivial
          set s4 := btSymClimbAuthSave2.res.st.toState s3b
            (btSymClimbAuthSave2.res.pc.eval s3b + (base + BitVec.ofNat 64 (4 * 176) - 0x1000#64))
          have hregs4 : RegsPreserved [.x5, .x11] s3b s4 := SymState.regsPreserved btPresClimbAuthSave2 s3b _
          refine ⟨km + 2, s4, by omega, Steps.of_eq (hstM.trans hstAS2) rfl rfl, ?_,
            by rw [hregs4 .x10 (by decide), hs3b_a0], ?_,
            hregs3b.trans hregs4 (by decide) (by decide),
            fun a => (SymState.memEq_of_nil btMemNilClimbAuthSave2 s3b _ a).trans (hmem3b a)⟩
          · simp only [s4, SymState.toState_pc, btSymClimbAuthSave2.res, E.eval]
            exact bv_reloc_idx base 176 2
          · simp only [s4, SymState.toState_getReg, btSymClimbAuthSave2.res, RegFile.get, E.eval, BinOp.eval,
              hs3b_a1, hregs3b .x24 (by decide), hregs13 .x24 (by decide), hs8, hsh1]
            rw [bv_ofNat_ushiftRight (by omega), show (2 ^ 1 : Nat) = 2 by rfl, bv_ofNat_add]
        obtain ⟨kas, s4, hkas, hstAS, hpc4, hs4_a0, hs4_a1, hregs4, hmem4⟩ := hstepAS
        have hstCall := lay.hCallWSN2 s4 hpc4
        set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 179))).setPC wsnBase
        have hregs5 : RegsPreserved [.x1] s4 s5 :=
          (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
          dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4 a]
        have hregs_s5 : RegsPreserved [.x1, .x5, .x10, .x11] s s5 :=
          (hregs13.trans hregs4 (by decide) (by decide)).trans hregs5 (fun _ h => h) (by decide)
        have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 (sigBase + L + lvl) := by
          dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_a0]
        have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 (treeAuthHiBase isWct layer + lvl / 2) := by
          dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_a1]
        have hhi_odd : nodeHi cur = true → lvl % 2 = 1 := by
          intro hhi_t; by_contra hne
          have h0 : lvl % 2 = 0 := by omega
          have := hcur_par h0; rw [this] at hhi_t; cases hhi_t
        have hbit_lt_40 : lvl % 2 = 1 → treeAuthHiBase isWct layer + lvl / 2 < 40 := by
          intro hodd; cases isWct <;> simp [treeAuthHiBase, wctAuthHiBase, htAuthHiBase] <;> omega
        have hhi_ok : nodeHi cur = true →
            treeAuthHiBase isWct layer + lvl / 2 < HI_BITS ∧
            (lvl % 2 = 1 ∧ treeAuthHiBase isWct layer + lvl / 2 = treeAuthHiBase isWct layer + lvl / 2) := by
          intro hhi_t
          have hodd := hhi_odd hhi_t
          have h40 := hbit_lt_40 hodd
          exact ⟨by simp [HI_BITS]; omega, hodd, rfl⟩
        obtain ⟨t, hstW, htpc, hregsW, htm0, htm8, htbit, htout⟩ :=
          writeSigNode_spec lay.hWriteSig (sigBase + L + lvl) (by omega)
            (treeAuthHiBase isWct layer + lvl / 2) cur (fun h => (hhi_ok h).1) s5 rfl hs5_a0
            (fun _ => hs5_a1)
            (by rw [hregs_s5 .x14 (by decide), ha4])
            (by rw [hregs_s5 .x15 (by decide), ha5])
            (by rw [hregs_s5 .x16 (by decide), ha6])
        have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 179) := by
          rw [htpc]; dsimp only [s5]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact base_add_4k_and_not1 lay.hSeg0 179 (by decide)
        have htbit_s : nodeHi cur = true → ∀ k < 8,
            (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (treeAuthHiBase isWct layer + lvl / 2) / 8))).getLsbD k =
              if k = (treeAuthHiBase isWct layer + lvl / 2) % 8 then true
              else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (treeAuthHiBase isWct layer + lvl / 2) / 8))).getLsbD k := by
          intro hnd k hk
          have h1 := htbit hnd k hk
          have hs5b : s5.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (treeAuthHiBase isWct layer + lvl / 2) / 8)) =
              s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (treeAuthHiBase isWct layer + lvl / 2) / 8)) := by
            unfold MachineState.getByte; rw [hmem5]
          rwa [hs5b] at h1
        have htout_s : ∀ a : Word,
            (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * (sigBase + L + lvl) ∨
              LAYOUT_SIG + OFF_NODES + 16 * (sigBase + L + lvl) + 16 ≤ a.toNat) →
            (nodeHi cur = true → a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (treeAuthHiBase isWct layer + lvl / 2) / 8)) →
            t.getByte a = s.getByte a := fun a h1 h2 =>
          (htout a h1 h2).trans (by unfold MachineState.getByte; rw [hmem5])
        refine ⟨5 + kas + 1 + (if nodeHi cur then 17 else 7), t, by split_ifs <;> omega,
          Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hstAS).trans hstCall).trans hstW)
            (by omega) (by omega),
          htpc',
          hregs_s5.trans hregsW (by decide) (by decide),
          ⟨by rw [htm0]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo0, nodeLo, hi],
           by rw [htm8]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo1, nodeLo, hi]⟩,
          ?_,
          SigRegionPreserved.of_writeSigNode le_rfl (by omega) (by omega) hhi_ok htbit_s htout_s,
          MemAlignedEqOutside.of_writeSigNode (by omega) (fun h => (hhi_ok h).1) htout_s⟩
        · intro hodd
          have h40 := hbit_lt_40 hodd
          cases hnd : nodeHi cur with
          | true =>
            unfold SigHiBitAt
            rw [htbit_s hnd ((treeAuthHiBase isWct layer + lvl / 2) % 8) (Nat.mod_lt _ (by decide)), if_pos rfl]
          | false =>
            have hhz0 := hhz hlt hmatch hodd (treeAuthHiBase isWct layer + lvl / 2) (by simp [HI_BITS]; omega) rfl
            unfold SigHiBitAt at hhz0 ⊢
            rw [htout_s _ (by
                right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI]; omega)]
                simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at hsig_le ⊢; omega) (by simp [hnd])]
            exact hhz0
      · simp only [hlt, hmatch, and_false, ↓reduceIte]
        have hbne : (BitVec.ofNat 64 nodeIdx != BitVec.ofNat 64 ((tl / 2 ^ lvl) ^^^ 1)) = true :=
          bne_iff_ne.mpr (by
            intro h; have h2 := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2
            exact hmatch h2)
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 179) := by
          simp only [s3, SymState.toState_pc, btSymClimbAuth2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregs12 .x20 (by simp), hregs12 .x24 (by simp), hregs12 .x25 (by simp),
            hs4, hs8, hs9, hsh_eq, hbne, ↓reduceIte]
          exact bv_reloc_idx base 168 11
        refine ⟨5, s3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl,
          hpc3, hregs13.mono (by decide), hmem3⟩
    · simp only [hlt, false_and, ↓reduceIte]
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 179) := by
        simp only [s2, SymState.toState_pc, btSymClimbAuth1.res, E.eval, CmpOp.eval,
          hregs1 .x24 (by simp), hregs1 .x19 (by simp), hs8, hs3, hslt1, hlt, decide_false,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base 167 12
      refine ⟨2, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl,
        hpc2, hregs12.mono (by decide), hmem2⟩

/-! ### 4.3 Push Left Child to `TSTACK[lvl]` and Advance Leaf (`idx 179..189`, `236..237` → `11`) -/

private theorem btClimbPush_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (height lvl b leaf : Nat) (cur : Node)
    (hh : height ≤ 9) (hlvl : lvl < height) (hleaf : leaf + 1 < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 179))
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
  have hsubNA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 179)) btBlkNoAuth0 :=
    CodeAt.sub_off lay.hSeg3 65 1 (by rw [btSeg3_len]; omega)
  have hsubNA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 180)) btBlkNoAuth1 :=
    CodeAt.sub_off lay.hSeg3 66 2 (by rw [btSeg3_len]; omega)
  have hsubPush : CodeAt image (base + BitVec.ofNat 64 (4 * 182)) btBlkPush :=
    CodeAt.sub_off lay.hSeg3 68 8 (by rw [btSeg3_len]; omega)
  have hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 236)) btBlkNextLeaf :=
    CodeAt.sub_off lay.hSeg3 122 2 (by rw [btSeg3_len]; omega)
  have hpow9 : 2 ^ height ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hh
  -- 1. beq s8, s3 (not taken -> 180)
  have hst0 : Steps image s 1 1 _ := symRun_reloc btSymNoAuth0 btIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := btSymNoAuth0.res.st.toState s
    (btSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 179) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresNoAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilNoAuth0 s _
  have hneq_lh : (BitVec.ofNat 64 lvl == BitVec.ofNat 64 height) = false := beq_false_of_ne (by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 180) := by
    simp only [s1, SymState.toState_pc, btSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3, hneq_lh,
      Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 179 1
  -- 2. andi t0, s9, 1; bne t0, zero (even -> 182)
  have hst1 : Steps image s1 2 2 _ := symRun_reloc btSymNoAuth1 btIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := btSymNoAuth1.res.st.toState s1
    (btSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 180) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved btPresNoAuth1 s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil btMemNilNoAuth1 s1 _ a).trans (hmem1 a)
  have hregs12 : RegsPreserved [.x5] s s2 := hregs1.trans hregs2 (by simp) (fun _ h => h)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 182) := by
    simp only [s2, SymState.toState_pc, btSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregs1 .x25 (by simp), hs9, bv_ofNat_and_one_even]
    exact bv_reloc_idx base 180 2
  -- 3. Store (a4, a5, a6) at ADDR_TSTACK + 32*lvl + {0, 8, 16}, jump to 236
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
    (btSymPush.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 182) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x7] s2 s3 := SymState.regsPreserved btPresPush s2 _
  have hregs13 : RegsPreserved [.x5, .x6, .x7] s s3 := hregs12.trans hregs3 (by decide) (by decide)
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 236) := by
    simp only [s3, SymState.toState_pc, btSymPush.res, E.eval]
    exact bv_reloc_idx base 182 54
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
    (btSymNextLeaf.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 236) - 0x1000#64))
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
    simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 236)) 0xfffffffffffffc7c#64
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

/-! ### 4.4 Pop Left Child and Merge (`idx 179..181`, `190..235` → `166`) -/

private theorem btClimbMerge_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (layer tree height lvl b : Nat) (left right : Node)
    (hl : layer < 16) (hh : height ≤ 9) (hlvl : lvl < height) (hb : b < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 179))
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
    SimRun image s (hQuery (wireH isWct layer tree b (lvl + 1) left right)) 50
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
        HoutEq t ans ∧
        t.getReg .x24 = BitVec.ofNat 64 (lvl + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 b ∧
        t.getReg .x14 = nodeLo0 (ansNodeParity ((lvl + 1) % 2 == 1) ans) ∧
        t.getReg .x15 = nodeLo1 (ansNodeParity ((lvl + 1) % 2 == 1) ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity ((lvl + 1) % 2 == 1) ans)) ∧
        t.getReg .x17 = s.getReg .x17 ∧
        RegsPreserved btLoopClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.cycles ≤ 185) := by
  have hsubNA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 179)) btBlkNoAuth0 :=
    CodeAt.sub_off lay.hSeg3 65 1 (by rw [btSeg3_len]; omega)
  have hsubNA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 180)) btBlkNoAuth1 :=
    CodeAt.sub_off lay.hSeg3 66 2 (by rw [btSeg3_len]; omega)
  have hsubM0 : CodeAt image (base + BitVec.ofNat 64 (4 * 190)) btBlkMergePre0 :=
    CodeAt.sub_off lay.hSeg3 76 11 (by rw [btSeg3_len]; omega)
  have hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 201)) btBlkMergePre1 :=
    CodeAt.sub_off lay.hSeg3 87 1 (by rw [btSeg3_len]; omega)
  have hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 202)) btBlkMergePre2 :=
    CodeAt.sub_off lay.hSeg3 88 25 (by rw [btSeg3_len]; omega)
  have hsubMP : CodeAt image (base + BitVec.ofNat 64 (4 * 228)) btBlkMergePost :=
    CodeAt.sub_off lay.hSeg3 114 8 (by rw [btSeg3_len]; omega)
  have hecall_code : btSeg3[113]? = some 0x00000073#32 := rfl
  -- 1. beq s8, s3 (not taken -> 180), odd s9 -> 190
  have hst0 : Steps image s 1 1 _ := symRun_reloc btSymNoAuth0 btIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := btSymNoAuth0.res.st.toState s
    (btSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 179) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved btPresNoAuth0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil btMemNilNoAuth0 s _
  have hneq_lh : (BitVec.ofNat 64 lvl == BitVec.ofNat 64 height) = false := beq_false_of_ne (by
    intro h; have h2 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 180) := by
    simp only [s1, SymState.toState_pc, btSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3, hneq_lh,
      Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 179 1
  have hst1 : Steps image s1 2 2 _ := symRun_reloc btSymNoAuth1 btIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := btSymNoAuth1.res.st.toState s1
    (btSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 180) - 0x1000#64))
  have hregs2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved btPresNoAuth1 s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil btMemNilNoAuth1 s1 _ a).trans (hmem1 a)
  have hregs12 : RegsPreserved [.x5] s s2 := hregs1.trans hregs2 (by simp) (fun _ h => h)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 190) := by
    simp only [s2, SymState.toState_pc, btSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregs1 .x25 (by simp), hs9, bv_ofNat_and_one_odd]
    exact bv_reloc_idx base 180 10
  -- 2. Pop left from TSTACK[lvl], update s9 := b, s8 := lvl + 1, set t0 := kind_H (190..201 -> 202)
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
      s3.pc = base + BitVec.ofNat 64 (4 * 202) ∧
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
      (btSymMergePre0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 190) - 0x1000#64))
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
      exact bv_reloc_idx base 190 12
    | true =>
      have hpc2a : s2a.pc = base + BitVec.ofNat 64 (4 * 201) := by
        simp only [s2a, SymState.toState_pc, btSymMergePre0.res, E.eval, CmpOp.eval,
          hregs12 .x8 (by decide), hs0]
        exact bv_reloc_idx base 190 11
      have hstM1 : Steps image s2a 1 1 _ := symRun_reloc btSymMergePre1 btIndepMergePre1 hsubM1 s2a hpc2a trivial
      set s2b := btSymMergePre1.res.st.toState s2a
        (btSymMergePre1.res.pc.eval s2a + (base + BitVec.ofNat 64 (4 * 201) - 0x1000#64))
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
      exact bv_reloc_idx base 201 1
  obtain ⟨km, s3, hkm, hstM01, hpc3, hs3_5, hs3_24, hs3_25, hs3_28, hs3_29, hs3_30, hregs3, hmem3⟩ := hstepM01
  have hregs13 : RegsPreserved [.x5, .x6, .x7, .x24, .x25, .x28, .x29, .x30] s s3 :=
    hregs12.trans hregs3 (by decide) (fun _ h => h)
  -- 3. Pack header + store HBUF[0..64) + setup ecall args (202..226 -> 227)
  have hoblM2 : btSymMergePre2.res.obligs s3 := by
    simp [Result.obligs, btSymMergePre2.res, Oblig.all]
  have hstM2 : Steps image s3 25 25 _ := symRun_reloc btSymMergePre2 btIndepMergePre2 hsubM2 s3 hpc3 hoblM2
  set s4 := btSymMergePre2.res.st.toState s3
    (btSymMergePre2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 202) - 0x1000#64))
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s3 s4 :=
    SymState.regsPreserved btPresMergePre2 s3 _
  have hregs14_x17 : s4.getReg .x17 = s.getReg .x17 := by
    rw [hregs4 .x17 (by decide), hregs13 .x17 (by decide)]
  have hregs14 : RegsPreserved btLoopClob s s4 :=
    hregs13.trans hregs4 (by decide) (by decide)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 227) := by
    simp only [s4, SymState.toState_pc, btSymMergePre2.res, E.eval]
    exact bv_reloc_idx base 202 25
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
    have hpc_off : s4.pc = (base + BitVec.ofNat 64 (4 * 114)) + BitVec.ofNat 64 (4 * 113) := by
      rw [hpc4, BitVec.add_assoc, bv_ofNat_add]
    rw [CodeAt.fetch_at lay.hSeg3 113 _ hecall_code s4 hpc_off, decode_ecall]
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
  -- 4. Combine pre-steps + ecall + post-load (228..235 -> 166)
  have hPreSteps : Steps image s (3 + km + 25) (3 + km + 25) s4 :=
    Steps.of_eq (((hst0.trans hst1).trans hstM01).trans hstM2) (by omega) (by omega)
  have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs4_x5 hvalid hquery)
  rw [← bind_pure (hQuery (wireH isWct layer tree b (lvl + 1) left right))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 8)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
      HoutEq t ans ∧
      t.getReg .x24 = BitVec.ofNat 64 (lvl + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 b ∧
      t.getReg .x14 = nodeLo0 (ansNodeParity ((lvl + 1) % 2 == 1) ans) ∧
      t.getReg .x15 = nodeLo1 (ansNodeParity ((lvl + 1) % 2 == 1) ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity ((lvl + 1) % 2 == 1) ans)) ∧
      t.getReg .x17 = s.getReg .x17 ∧
      RegsPreserved btLoopClob s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨8, 8, 0, 0⟩)
    hPreHash (fun s5 ans _ ⟨_, ⟨hs5_eq, _⟩, _, _⟩ _ => by
      subst hs5_eq
      have hpc5 : (writeHash s4 ans).pc = base + BitVec.ofNat 64 (4 * 228) := by
        rw [writeHash_pc, hpc4, BitVec.add_assoc]; rfl
      have hstPost : Steps image (writeHash s4 ans) 8 8 _ :=
        symRun_reloc btSymMergePost btIndepMergePost hsubMP (writeHash s4 ans) hpc5 trivial
      set s6 := btSymMergePost.res.st.toState (writeHash s4 ans)
        (btSymMergePost.res.pc.eval (writeHash s4 ans) + (base + BitVec.ofNat 64 (4 * 228) - 0x1000#64))
      have hwWords := writeHash_getMem_words s4 ans
      rw [hs4_x12] at hwWords
      have hregs6 : RegsPreserved [.x5, .x7, .x14, .x15, .x16] (writeHash s4 ans) s6 :=
        SymState.regsPreserved btPresMergePost _ _
      have hmem6 : ∀ a, s6.getMem a = (writeHash s4 ans).getMem a :=
        SymState.memEq_of_nil btMemNilMergePost _ _
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_,
        ⟨by rw [hmem6, hwWords.1], by rw [hmem6, hwWords.2.1],
         by rw [hmem6, hwWords.2.2.1], by rw [hmem6, hwWords.2.2.2]⟩,
        by rw [hregs6 .x24 (by decide), writeHash_getReg, hregs4 .x24 (by decide), hs3_24],
        by rw [hregs6 .x25 (by decide), writeHash_getReg, hregs4 .x25 (by decide), hs3_25],
        ?_, ?_, ?_,
        by rw [hregs6 .x17 (by decide), writeHash_getReg, hregs14_x17],
        (hregs14.trans (writeHash_regsPreserved [] s4 ans) (fun _ h => h) (by simp)).trans
          hregs6 (fun _ h => h) (by decide),
        ?_, rfl⟩
      · simp only [s6, SymState.toState_pc, btSymMergePost.res, E.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 228)) 0xffffffffffffff08#64
      · simp only [s6, SymState.toState_getReg, btSymMergePost.res, RegFile.get, E.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwWords.1, nodeLo0_ansNodeParity]
      · simp only [s6, SymState.toState_getReg, btSymMergePost.res, RegFile.get, E.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hwWords.2.1, nodeLo1_ansNodeParity]
      · simp only [s6, SymState.toState_getReg, btSymMergePost.res, RegFile.get, E.eval, BinOp.eval,
          writeHash_getReg, hregs4 .x24 (by decide), hs3_24]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 from rfl, hwWords.2.2.1]
        exact nodeHiBit_ansNodeParity_and (lvl + 1) (by omega) ans
      · intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem6 a, writeHash_getMem_ne s4 ans a
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs4_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmem4_out a (by intro r hr; simp at hr; subst hr; exact h1)])).conseq
    (m₂ := 50) (by omega) ?_
  rintro t ans cost ⟨_, _, _, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, htpc, hthout, ht24, ht25, ht14, ht15, ht16, ht17, hregs, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨htpc, hthout, ht24, ht25, ht14, ht15, ht16, ht17, hregs, hmem, ?_⟩
  simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, wireH, wireCircuit, Query.blocks, mkQuery]
  omega

/-! ### 4.5 Subtree Induction (`btSubtree_spec` ↔ `Scheme.treehashM`) -/

def subtreeMaxSteps (isWct : Bool) (h : Nat) : Nat :=
  2 ^ h * (leafMaxSteps isWct + 140) - 140

def subtreeMaxCycles (isWct : Bool) (h : Nat) : Nat :=
  2 ^ h * (leafMaxCycles isWct + 280) - 280

private theorem subtreeMaxSteps_zero (isWct : Bool) :
    subtreeMaxSteps isWct 0 = leafMaxSteps isWct := by
  unfold subtreeMaxSteps; simp

private theorem subtreeMaxCycles_zero (isWct : Bool) :
    subtreeMaxCycles isWct 0 = leafMaxCycles isWct := by
  unfold subtreeMaxCycles; simp

private theorem subtreeMaxSteps_succ (isWct : Bool) (h : Nat) :
    2 * subtreeMaxSteps isWct h + 123 ≤ subtreeMaxSteps isWct (h + 1) := by
  unfold subtreeMaxSteps
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have h2 : 140 ≤ 2 ^ h * (leafMaxSteps isWct + 140) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (leafMaxSteps isWct + 140) (by omega))
  rw [pow_succ', Nat.mul_assoc]
  omega

private theorem subtreeMaxCycles_succ (isWct : Bool) (h : Nat) :
    2 * subtreeMaxCycles isWct h + 258 ≤ subtreeMaxCycles isWct (h + 1) := by
  unfold subtreeMaxCycles
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have h2 : 280 ≤ 2 ^ h * (leafMaxCycles isWct + 280) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (leafMaxCycles isWct + 280) (by omega))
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

private theorem treeAuthHiBase_add_lt_40 (isWct : Bool) {layer lvl : Nat}
    (hl : layer < 5) (hlvl : lvl < 9) (hodd : lvl % 2 = 1) :
    treeAuthHiBase isWct layer + lvl / 2 < 40 := by
  cases isWct <;> simp [treeAuthHiBase, wctAuthHiBase, htAuthHiBase] <;> omega

private theorem btSubtree_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree height sigBase chainHiBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hl : layer < 5) (hh : height ≤ 9) :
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
            (∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer) ∧
            (∀ ci < treeL isWct layer,
              (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
            sigBase + treeL isWct layer + height ≤ TOTAL_NODES ∧
            40 ≤ chainHiBase ∧
            chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS ∧
            (tl / 2 ^ h = b →
              s.getReg .x17 = BitVec.ofNat 64 chainHiBase ∧
              SigHiZero s (subtreeHiPred (treeAuthHiBase isWct layer) h chainHiBase vf (treeL isWct layer)))
        | _, _ => False) →
      SimRun image s (treehashM isWct skSeed layer tree targetLeaf saveV h b)
        (subtreeMaxSteps isWct h)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
          HoutEq t res.1 ∧
          t.getReg .x14 = nodeLo0 (ansNodeParity (h % 2 == 1) res.1) ∧
          t.getReg .x15 = nodeLo1 (ansNodeParity (h % 2 == 1) res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity (h % 2 == 1) res.1)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ h - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 h ∧
          t.getReg .x25 = BitVec.ofNat 64 b ∧
          t.getReg .x26 = BitVec.ofNat 64 (treeL isWct layer) ∧
          (match targetLeaf, saveV with
            | none, none =>
                res.2.1 = [] ∧ res.2.2 = [] ∧
                t.getReg .x17 = s.getReg .x17 ∧
                SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                MemAlignedEqOutside (btInnerMem h) s t
            | some tl, some vf =>
                if tl / 2 ^ h = b then
                  res.2.1.length = h ∧
                  AuthHolds t sigBase (treeL isWct layer) (treeAuthHiBase isWct layer) res.2.1 ∧
                  res.2.2.length = treeL isWct layer ∧
                  SavedHolds t sigBase chainHiBase vf res.2.2 ∧
                  SigRegionPreserved sigBase (sigBase + treeL isWct layer + h)
                    (subtreeHiPred (treeAuthHiBase isWct layer) h chainHiBase vf (treeL isWct layer)) s t ∧
                  MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h) s t
                else
                  res.2.1 = [] ∧ res.2.2 = [] ∧
                  t.getReg .x17 = s.getReg .x17 ∧
                  SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                  MemAlignedEqOutside (btInnerMem h) s t
            | _, _ => False) ∧
          RegsPreserved btSubtreeClob s t ∧
          cost.cycles ≤ subtreeMaxCycles isWct h) := by
  let L := treeL isWct layer
  let authBase := treeAuthHiBase isWct layer
  have hL_le20 : L ≤ 20 := treeL_le_20 isWct layer
  have hl16 : layer < 16 := by omega
  have hpow9 : 2 ^ height ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hh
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
        have hLf := btLeaf_spec lay isWct skSeed layer tree b sigBase chainHiBase none hl16 hb_lt s hpc
          hs0 hs1 hs2 hs5 hs6' hsk0 hsk1 hne
        have hMap := SimRun.map (fun p : BitVec 256 × List Node => (p.1, ([] : List Node), p.2)) hLf
        rw [show (do let p ← leafM isWct skSeed layer tree b none; pure (p.1, [], p.2)) =
            (fun p : BitVec 256 × List Node => (p.1, ([] : List Node), p.2)) <$> leafM isWct skSeed layer tree b none by
          rw [map_eq_pure_bind]]
        refine hMap.conseq (by rw [subtreeMaxSteps_zero]) ?_
        rintro t res cost ⟨p, ⟨htpc, hthout, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc⟩, rfl⟩ _
        refine ⟨htpc, hthout, ht14, ht15, ht16,
          by rw [hregs .x22 (by decide), hs6']; congr 1; omega,
          ht24, ht25, ht26, ⟨rfl, htsig.1, htsig.2.1, htsig.2.2.1, htsig.2.2.2⟩,
          hregs.mono (by decide), by rw [subtreeMaxCycles_zero]; exact hcyc⟩
    | some tl =>
      cases saveV with
      | none => cases htgt
      | some vf =>
        rcases htgt with ⟨htl_lt, hs4, hvf, hdig, hsig_le, h40, hhi_le, hhz⟩
        by_cases heq : tl = b
        · simp only [heq, ↓reduceIte, pow_zero, Nat.div_one]
          obtain ⟨ha7, hhz0⟩ := hhz (by simp [heq])
          have hLf := btLeaf_spec lay isWct skSeed layer tree b sigBase chainHiBase (some vf) hl16 hb_lt s hpc
            hs0 hs1 hs2 hs5 hs6' hsk0 hsk1 ⟨by rw [hs4, heq], hvf, hdig, by omega, ha7, hhi_le,
              fun idx hlt hpred => hhz0 idx hlt (Or.inr hpred)⟩
          have hMap := SimRun.map (fun p : BitVec 256 × List Node => (p.1, ([] : List Node), p.2)) hLf
          rw [show (do let p ← leafM isWct skSeed layer tree b (some vf); pure (p.1, [], p.2)) =
              (fun p : BitVec 256 × List Node => (p.1, ([] : List Node), p.2)) <$> leafM isWct skSeed layer tree b (some vf) by
            rw [map_eq_pure_bind]]
          refine hMap.conseq (by rw [subtreeMaxSteps_zero]) ?_
          rintro t res cost ⟨p, ⟨htpc, hthout, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc⟩, rfl⟩ _
          refine ⟨htpc, hthout, ht14, ht15, ht16,
            by rw [hregs .x22 (by decide), hs6']; congr 1; omega,
            ht24, ht25, ht26,
            ⟨rfl, fun i hi => by simp at hi, htsig.1, htsig.2.1,
              by unfold subtreeHiPred; exact htsig.2.2.1.mono (fun _ h1 h2 => by omega) (fun _ _ hp => Or.inr hp),
              htsig.2.2.2⟩,
            hregs.mono (by decide), by rw [subtreeMaxCycles_zero]; exact hcyc⟩
        · simp only [heq, ↓reduceIte, pow_zero, Nat.div_one]
          have hne : s.getReg .x20 ≠ BitVec.ofNat 64 b := by
            rw [hs4]; intro h; have h2 := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2
            exact heq h2
          have hLf := btLeaf_spec lay isWct skSeed layer tree b sigBase chainHiBase none hl16 hb_lt s hpc
            hs0 hs1 hs2 hs5 hs6' hsk0 hsk1 hne
          have hMap := SimRun.map (fun p : BitVec 256 × List Node => (p.1, ([] : List Node), p.2)) hLf
          rw [show (do let p ← leafM isWct skSeed layer tree b none; pure (p.1, [], p.2)) =
              (fun p : BitVec 256 × List Node => (p.1, ([] : List Node), p.2)) <$> leafM isWct skSeed layer tree b none by
            rw [map_eq_pure_bind]]
          refine hMap.conseq (by rw [subtreeMaxSteps_zero]) ?_
          rintro t res cost ⟨p, ⟨htpc, hthout, ht14, ht15, ht16, ht24, ht25, ht26, htsig, hregs, hcyc⟩, rfl⟩ _
          refine ⟨htpc, hthout, ht14, ht15, ht16,
            by rw [hregs .x22 (by decide), hs6']; congr 1; omega,
            ht24, ht25, ht26, ⟨rfl, htsig.1, htsig.2.1, htsig.2.2.1, htsig.2.2.2⟩,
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
              rcases htgt with ⟨htl, hs4, hvf, hdig, hsig, h40, hhi_le, hhz⟩
              refine ⟨htl, hs4, hvf, hdig, hsig, h40, hhi_le, fun hdivL => ?_⟩
              have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivL]; omega
              obtain ⟨ha7, hhzP⟩ := hhz hdivP
              refine ⟨ha7, fun idx hlt hp => hhzP idx hlt ?_⟩
              rcases hp with ⟨lvl, hlvl, hodd, heq⟩ | hch
              · exact Or.inl ⟨lvl, by omega, hodd, heq⟩
              · exact Or.inr hch)
    unfold treehashM
    -- Bind Left -> (AuthL + Push + Right + AuthR + Merge)
    refine (SimRun.bind
      (ideal₂ := fun resL => do
        let resR ← treehashM isWct skSeed layer tree targetLeaf saveV h' (2 * b + 1)
        let left := ansNodeParity (h' % 2 == 1) resL.1
        let right := ansNodeParity (h' % 2 == 1) resR.1
        let ans ← hQuery (wireH isWct layer tree b (h' + 1) left right)
        match targetLeaf with
        | none => pure (ans, [], [])
        | some tl =>
            if tl / 2 ^ h' = 2 * b then pure (ans, resL.2.1 ++ [right], resL.2.2)
            else if tl / 2 ^ h' = 2 * b + 1 then pure (ans, resR.2.1 ++ [left], resR.2.2)
            else pure (ans, [], []))
      (m₂ := 30 + 13 + subtreeMaxSteps isWct h' + 30 + 50)
      (P₂ := fun _ _ _ t res c₂ =>
        t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
        HoutEq t res.1 ∧
        t.getReg .x14 = nodeLo0 (ansNodeParity ((h' + 1) % 2 == 1) res.1) ∧
        t.getReg .x15 = nodeLo1 (ansNodeParity ((h' + 1) % 2 == 1) res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity ((h' + 1) % 2 == 1) res.1)) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ (h' + 1) - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h' + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 b ∧
        t.getReg .x26 = BitVec.ofNat 64 L ∧
        (match targetLeaf, saveV with
          | none, none =>
              res.2.1 = [] ∧ res.2.2 = [] ∧
              t.getReg .x17 = s.getReg .x17 ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside (btInnerMem (h' + 1)) s t
          | some tl, some vf =>
              if tl / 2 ^ (h' + 1) = b then
                res.2.1.length = h' + 1 ∧
                AuthHolds t sigBase L authBase res.2.1 ∧
                res.2.2.length = L ∧
                SavedHolds t sigBase chainHiBase vf res.2.2 ∧
                SigRegionPreserved sigBase (sigBase + L + (h' + 1))
                  (subtreeHiPred authBase (h' + 1) chainHiBase vf L) s t ∧
                MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t
              else
                res.2.1 = [] ∧ res.2.2 = [] ∧
                t.getReg .x17 = s.getReg .x17 ∧
                SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                MemAlignedEqOutside (btInnerMem (h' + 1)) s t
          | _, _ => False) ∧
        RegsPreserved btSubtreeClob s t ∧
        c₂.cycles ≤ 30 + 13 + subtreeMaxCycles isWct h' + 30 + 185)
      hLeft (fun u1 resL _ ⟨hu1_pc, _, hu1_14, hu1_15, hu1_16, hu1_22, hu1_24, hu1_25, hu1_26, hu1_sig, hregsL, _⟩ _ => by
        let left := ansNodeParity (h' % 2 == 1) resL.1
        have hleft_par : h' % 2 = 0 → nodeHi left = false := fun hpar => by
          simp [left, hpar, ansNodeParity, nodeHi_ansNode128]
        -- 2. Auth check on left child (lvl = h', nodeIdx = 2*b)
        obtain ⟨ka1, u2, hka1, hstA1, hu2_pc, hregsA1, hu2_mem⟩ :=
          btClimbAuth_spec lay isWct layer height h' (2 * b) sigBase L left targetLeaf
            hl hh (by omega) h2b_lt hL_le20 hleft_par
            u1 hu1_pc
            (by rw [hregsL .x8 (by decide), hs0])
            (by rw [hregsL .x9 (by decide), hs1])
            (by rw [hregsL .x19 (by decide), hs3])
            (by rw [hregsL .x21 (by decide), hs5])
            hu1_24 hu1_25 hu1_26 hu1_14 hu1_15 hu1_16
            (by cases targetLeaf with
                | none => cases saveV with | none => rw [hregsL .x20 (by decide)]; exact htgt | some _ => cases htgt
                | some tl =>
                  cases saveV with
                  | none => cases htgt
                  | some vf =>
                    rcases htgt with ⟨htl, hs4, _, _, hsig, _, _, hhz⟩
                    refine ⟨htl, by rw [hregsL .x20 (by decide), hs4], hsig, fun _ hxor hodd => ?_⟩
                    have hdivR : tl / 2 ^ h' = 2 * b + 1 := (nat_xor1_eq_even _ _).mp hxor.symm
                    have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivR]; omega
                    have hneL : ¬ (tl / 2 ^ h' = 2 * b) := by omega
                    simp only [hneL, ↓reduceIte] at hu1_sig
                    exact hu1_sig.2.2.2.1.preserves_sigHiZero (fun _ _ _ h => h)
                      (fun idx hlt heq => (hhz hdivP).2 idx hlt (Or.inl ⟨h', by omega, hodd, heq⟩)))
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
          btClimbPush_spec lay height h' b ((2 * b + 1) * 2 ^ h' - 1) left hh (by omega) (by omega)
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
        have hsr_u23_empty : SigRegionPreserved 0 0 (fun _ => False) u2 u3 :=
          SigRegionPreserved.of_memEqOutside hmemP (by intro r hr; simp at hr; subst hr; omega)
        have hma_u23 : MemAlignedEqOutside (btInnerMem (h' + 1)) u2 u3 :=
          (MemAlignedEqOutside.of_memEqOutside hmemP).mono_ranges (fun r hr a ha => by
            simp at hr; subst hr
            have := ha (0x1800, 0x1800 + 32 * (h' + 1)) (by simp [btInnerMem]); omega)
        -- Helper: s -> u3 memory preservation outside ((0x0060, 0x0E50) :: btInnerMem (h' + 1))
        have hma_su3_sig : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s u3 := by
          cases targetLeaf with
          | none =>
            cases saveV with
            | some _ => cases htgt
            | none =>
              have hma1 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s u1 :=
                btInnerMem_to_sig (btInnerMem_mono (by omega) hu1_sig.2.2.2.2)
              exact (hma1.trans (MemAlignedEqOutside.of_all hu2_mem)).trans (btInnerMem_to_sig hma_u23)
          | some tl =>
            cases saveV with
            | none => cases htgt
            | some vf =>
              have hma1 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s u1 := by
                by_cases hL : tl / 2 ^ h' = 2 * b
                · simp only [hL, ↓reduceIte] at hu1_sig
                  exact btInnerMemSig_mono (by omega) hu1_sig.2.2.2.2.2
                · simp only [hL, ↓reduceIte] at hu1_sig
                  exact btInnerMem_to_sig (btInnerMem_mono (by omega) hu1_sig.2.2.2.2)
              have hma2 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) u1 u2 := by
                by_cases hA : h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1
                · simp only [hA] at hu2_mem
                  exact hu2_mem.2.2.2.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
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
                  rcases htgt with ⟨htl, hs4, hvf, hdig, hsig, h40, hhi_le, hhz⟩
                  refine ⟨htl, by rw [hregs_u13 .x20 (by decide), hs4], hvf, ?_, hsig, h40, hhi_le, fun hdivR => ?_⟩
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
                    obtain ⟨ha7_s, hhzP⟩ := hhz hdivP
                    have hhz1 : SigHiZero u1 (subtreeHiPred authBase h' chainHiBase vf L) :=
                      hu1_sig.2.2.2.1.preserves_sigHiZero (fun _ _ _ h => h)
                        (fun idx hlt hp => hhzP idx hlt (by
                          rcases hp with ⟨lvl, hlvl, hodd, heq⟩ | hch
                          · exact Or.inl ⟨lvl, by omega, hodd, heq⟩
                          · exact Or.inr hch))
                    have hhz2 : SigHiZero u2 (subtreeHiPred authBase h' chainHiBase vf L) :=
                      hu2_mem.2.2.1.preserves_sigHiZero (fun idx _ hp ⟨hodd', heq'⟩ => by
                        rcases hp with ⟨lvl, hlvl, hodd, heq⟩ | hch
                        · omega
                        · have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : h' < 9) hodd'
                          unfold chainHiPred at hch; omega) hhz1
                    refine ⟨by rw [hregsP .x17 (by decide), hregsA1 .x17 (by decide), hu1_sig.2.2.1, ha7_s],
                      hsr_u23_empty.preserves_sigHiZero (fun _ _ _ h => h) hhz2⟩)
        have hPreRight := SimRun.steps_then (Steps.of_eq (hstA1.trans hstPush) rfl rfl) hRight
        -- 5. Bind Right -> (AuthR + Merge)
        refine (SimRun.bind
          (ideal₂ := fun resR => do
            let right := ansNodeParity (h' % 2 == 1) resR.1
            let ans ← hQuery (wireH isWct layer tree b (h' + 1) left right)
            match targetLeaf with
            | none => pure (ans, [], [])
            | some tl =>
                if tl / 2 ^ h' = 2 * b then pure (ans, resL.2.1 ++ [right], resL.2.2)
                else if tl / 2 ^ h' = 2 * b + 1 then pure (ans, resR.2.1 ++ [left], resR.2.2)
                else pure (ans, [], []))
          (m₂ := 30 + 50)
          (P₂ := fun _ resR _ t res c3 =>
            t.pc = base + BitVec.ofNat 64 (4 * 166) ∧
            HoutEq t res.1 ∧
            t.getReg .x14 = nodeLo0 (ansNodeParity ((h' + 1) % 2 == 1) res.1) ∧
            t.getReg .x15 = nodeLo1 (ansNodeParity ((h' + 1) % 2 == 1) res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity ((h' + 1) % 2 == 1) res.1)) ∧
            t.getReg .x22 = BitVec.ofNat 64 ((b + 1) * 2 ^ (h' + 1) - 1) ∧
            t.getReg .x24 = BitVec.ofNat 64 (h' + 1) ∧
            t.getReg .x25 = BitVec.ofNat 64 b ∧
            t.getReg .x26 = BitVec.ofNat 64 L ∧
            (match targetLeaf, saveV with
              | none, none =>
                  res.2.1 = [] ∧ res.2.2 = [] ∧
                  t.getReg .x17 = s.getReg .x17 ∧
                  SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                  MemAlignedEqOutside (btInnerMem (h' + 1)) s t
              | some tl, some vf =>
                  if tl / 2 ^ (h' + 1) = b then
                    res.2.1.length = h' + 1 ∧
                    AuthHolds t sigBase L authBase res.2.1 ∧
                    res.2.2.length = L ∧
                    SavedHolds t sigBase chainHiBase vf res.2.2 ∧
                    SigRegionPreserved sigBase (sigBase + L + (h' + 1))
                      (subtreeHiPred authBase (h' + 1) chainHiBase vf L) s t ∧
                    MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t
                  else
                    res.2.1 = [] ∧ res.2.2 = [] ∧
                    t.getReg .x17 = s.getReg .x17 ∧
                    SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
                    MemAlignedEqOutside (btInnerMem (h' + 1)) s t
              | _, _ => False) ∧
            RegsPreserved btSubtreeClob s t ∧
            c3.cycles ≤ 30 + 185)
          hPreRight (fun u4 resR _ ⟨_, ⟨hu4_pc, _, hu4_14, hu4_15, hu4_16, hu4_22, hu4_24, hu4_25, hu4_26, hu4_sig, hregsR, _⟩, _, _⟩ _ => by
            let right := ansNodeParity (h' % 2 == 1) resR.1
            have hright_par : h' % 2 = 0 → nodeHi right = false := fun hpar => by
              simp [right, hpar, ansNodeParity, nodeHi_ansNode128]
            have hregs_su4 : RegsPreserved btSubtreeClob s u4 :=
              hregs_u13.trans hregsR (fun _ h => h) (fun _ h => h)
            -- 6. Auth check on right child (lvl = h', nodeIdx = 2*b + 1)
            obtain ⟨ka2, u5, hka2, hstA2, hu5_pc, hregsA2, hu5_mem⟩ :=
              btClimbAuth_spec lay isWct layer height h' (2 * b + 1) sigBase L right targetLeaf
                hl hh (by omega) h2b1_lt hL_le20 hright_par
                u4 hu4_pc
                (by rw [hregs_su4 .x8 (by decide), hs0])
                (by rw [hregs_su4 .x9 (by decide), hs1])
                (by rw [hregs_su4 .x19 (by decide), hs3])
                (by rw [hregs_su4 .x21 (by decide), hs5])
                hu4_24 hu4_25 hu4_26 hu4_14 hu4_15 hu4_16
                (by cases targetLeaf with
                    | none => cases saveV with | none => rw [hregs_su4 .x20 (by decide)]; exact htgt | some _ => cases htgt
                    | some tl =>
                      cases saveV with
                      | none => cases htgt
                      | some vf =>
                        rcases htgt with ⟨htl, hs4, _, _, hsig, h40, _, hhz⟩
                        refine ⟨htl, by rw [hregs_su4 .x20 (by decide), hs4], hsig, fun _ hxor hodd => ?_⟩
                        have hdivL : tl / 2 ^ h' = 2 * b := (nat_xor1_eq_odd _ _).mp hxor.symm
                        have hdivP : tl / 2 ^ (h' + 1) = b := by rw [hdiv_step, hdivL]; omega
                        have hneR : ¬ (tl / 2 ^ h' = 2 * b + 1) := by omega
                        have hnotA1 : ¬ (h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1) := by
                          intro ⟨_, hx⟩; have := (nat_xor1_eq_even _ _).mp hx.symm; omega
                        simp only [hdivL, ↓reduceIte] at hu1_sig
                        simp only [hnotA1, ↓reduceIte] at hu2_mem
                        simp only [hneR, ↓reduceIte] at hu4_sig
                        have hhz1 : SigHiZero u1 (fun b => b = authBase + h' / 2) :=
                          hu1_sig.2.2.2.2.1.preserves_sigHiZero (fun idx _ heq hp => by
                            subst heq
                            rcases hp with ⟨lvl, hlvl, hodd', heq'⟩ | hch
                            · omega
                            · have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : h' < 9) hodd
                              unfold chainHiPred at hch; omega)
                            (fun idx hlt heq => (hhz hdivP).2 idx hlt (Or.inl ⟨h', by omega, hodd, heq⟩))
                        have hhz2 : SigHiZero u2 (fun b => b = authBase + h' / 2) := fun idx hlt heq => by
                          unfold SigHiBitAt MachineState.getByte; rw [hu2_mem]; exact hhz1 idx hlt heq
                        have hhz3 : SigHiZero u3 (fun b => b = authBase + h' / 2) :=
                          hsr_u23_empty.preserves_sigHiZero (fun _ _ _ h => h) hhz2
                        exact hu4_sig.2.2.2.1.preserves_sigHiZero (fun _ _ _ h => h) hhz3)
            -- 7. TSTACK[h'] still holds left at u5!
            have hstk_u5 : u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h')) = nodeLo0 left ∧
                u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + 8)) = nodeLo1 left ∧
                u5.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h' + 16)) = BitVec.ofNat 64 (nodeHiBit left) := by
              have hma_u35 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h') u3 u5 := by
                have hma_u34 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h') u3 u4 := by
                  cases targetLeaf with
                  | none =>
                    cases saveV with | some _ => cases htgt | none => exact btInnerMem_to_sig hu4_sig.2.2.2.2
                  | some tl =>
                    cases saveV with
                    | none => cases htgt
                    | some vf =>
                      by_cases hR : tl / 2 ^ h' = 2 * b + 1
                      · simp only [hR, ↓reduceIte] at hu4_sig; exact hu4_sig.2.2.2.2.2
                      · simp only [hR, ↓reduceIte] at hu4_sig; exact btInnerMem_to_sig hu4_sig.2.2.2.2
                have hma_u45 : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem h') u4 u5 := by
                  cases targetLeaf with
                  | none => exact MemAlignedEqOutside.of_all hu5_mem
                  | some tl =>
                    by_cases hA : h' < height ∧ 2 * b + 1 = (tl / 2 ^ h') ^^^ 1
                    · simp only [hA] at hu5_mem
                      exact hu5_mem.2.2.2.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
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
            -- 8. Merge left and right (idx 179..181, 190..235 -> 166)
            have hregs_su5 : RegsPreserved btSubtreeClob s u5 :=
              hregs_su4.trans hregsA2 (fun _ h => h) (by decide)
            have hMerge := btClimbMerge_spec lay isWct layer tree height h' b left right hl16 hh (by omega) hb_lt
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
            let mkOut : BitVec 256 → BitVec 256 × List Node × List Node := fun ans =>
              match targetLeaf with
              | none => (ans, [], [])
              | some tl =>
                  if tl / 2 ^ h' = 2 * b then (ans, resL.2.1 ++ [right], resL.2.2)
                  else if tl / 2 ^ h' = 2 * b + 1 then (ans, resR.2.1 ++ [left], resR.2.2)
                  else (ans, [], [])
            have hMergeMap := SimRun.map mkOut hMergeRun
            rw [show (do let ans ← hQuery (wireH isWct layer tree b (h' + 1) left right)
                         match targetLeaf with
                         | none => pure (ans, [], [])
                         | some tl =>
                             if tl / 2 ^ h' = 2 * b then pure (ans, resL.2.1 ++ [right], resL.2.2)
                             else if tl / 2 ^ h' = 2 * b + 1 then pure (ans, resR.2.1 ++ [left], resR.2.2)
                             else pure (ans, [], [])) =
                mkOut <$> hQuery (wireH isWct layer tree b (h' + 1) left right) by
              rw [map_eq_pure_bind]
              congr 1; funext ans
              cases targetLeaf with
              | none => rfl
              | some tl => dsimp only [mkOut]; split_ifs <;> rfl]
            refine hMergeMap.conseq (m₂ := 30 + 50) (by omega) ?_
            rintro t res c3 ⟨ans, ⟨cm, ⟨htpc, hthout, ht24, ht25, ht14, ht15, ht16, ht17, hregsM, hmemM, hcycm⟩, _, rfl⟩, rfl⟩ _
            have hsr_u5t_empty : SigRegionPreserved 0 0 (fun _ => False) u5 t :=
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
            have hcyc3 : (ExecCost.mk ka2 ka2 0 0 |>.add cm).cycles ≤ 30 + 185 := by
              simp only [ExecCost.add]; omega
            have hmk1 : (mkOut ans).1 = ans := by
              dsimp only [mkOut]; cases targetLeaf <;> (dsimp only; try split_ifs) <;> rfl
            refine ⟨htpc, by rw [hmk1]; exact hthout,
              by rw [hmk1]; exact ht14, by rw [hmk1]; exact ht15, by rw [hmk1]; exact ht16,
              ht22, ht24, ht25, ht26, ?_, hregs_all, hcyc3⟩
            -- Case split on targetLeaf and (tl / 2^h')!
            cases targetLeaf with
            | none =>
              cases saveV with
              | some _ => cases htgt
              | none =>
                have hsr12 : SigRegionPreserved sigBase sigBase (fun _ => False) u1 u2 :=
                  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu2_mem a) (by intro r hr; cases hr)
                have hsr23 : SigRegionPreserved sigBase sigBase (fun _ => False) u2 u3 :=
                  hsr_u23_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
                have hsr45 : SigRegionPreserved sigBase sigBase (fun _ => False) u4 u5 :=
                  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu5_mem a) (by intro r hr; cases hr)
                have hsr5t : SigRegionPreserved sigBase sigBase (fun _ => False) u5 t :=
                  hsr_u5t_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
                have hma1 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu1_sig.2.2.2.2
                have hma4 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu4_sig.2.2.2.2
                exact ⟨rfl, rfl,
                  by rw [ht17, hregsA2 .x17 (by decide), hu4_sig.2.2.1, hregsP .x17 (by decide),
                         hregsA1 .x17 (by decide), hu1_sig.2.2.1],
                  ((((hu1_sig.2.2.2.1.trans hsr12).trans hsr23).trans hu4_sig.2.2.2.1).trans hsr45).trans hsr5t,
                  ((((hma1.trans (MemAlignedEqOutside.of_all hu2_mem)).trans hma_u23).trans hma4).trans
                    (MemAlignedEqOutside.of_all hu5_mem)).trans hma_u5t⟩
            | some tl =>
              cases saveV with
              | none => cases htgt
              | some vf =>
                rcases htgt with ⟨_, _, _, _, hsig_le, h40, hhi_le, _⟩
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
                  rcases hu4_sig with ⟨_, _, _, hsr4, hma4⟩
                  rcases hu5_mem with ⟨hlo5, hhi5, hsr5, hma5⟩
                  have hsr_u14 : SigRegionPreserved sigBase sigBase (fun _ => False) u1 u4 :=
                    ((SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu2_mem a) (by intro r hr; cases hr)).trans
                      (hsr_u23_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim))).trans hsr4
                  have hsr_u1t_hi : SigRegionPreserved (sigBase + L + h') (sigBase + L + h' + 1)
                      (fun b => h' % 2 = 1 ∧ b = authBase + h' / 2) u1 t :=
                    ((hsr_u14.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)).trans hsr5).trans
                      (hsr_u5t_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim))
                  have hsr_st : SigRegionPreserved sigBase (sigBase + L + (h' + 1))
                      (subtreeHiPred authBase (h' + 1) chainHiBase vf L) s t :=
                    (hsr1.mono (fun _ h1 h2 => by omega) (fun _ _ hp => by
                      rcases hp with ⟨lvl, hlvl, hodd, heq⟩ | hch
                      · exact Or.inl ⟨lvl, by omega, hodd, heq⟩
                      · exact Or.inr hch)).trans
                    (hsr_u1t_hi.mono (fun _ h1 h2 => by omega) (fun _ _ ⟨hodd, heq⟩ =>
                      Or.inl ⟨h', by omega, hodd, heq⟩))
                  have hma_st : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t :=
                    ((hma_su3_sig.trans (btInnerMem_to_sig (btInnerMem_mono (by omega) hma4))).trans
                      (hma5.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp)))).trans
                      (btInnerMem_to_sig hma_u5t)
                  refine ⟨by simp [hlenAL], ?_, hlenSL, ?_, hsr_st, hma_st⟩
                  · intro i hi
                    simp only [List.length_append, List.length_singleton, hlenAL] at hi
                    by_cases hilt : i < h'
                    · have hi' : i < resL.2.1.length := by omega
                      rw [List.getElem_append_left hi']
                      refine ⟨hsr_u1t_hi.preserves_sigNodeLoAt (by omega) (by left; omega) (hauthL i hi').1, fun hodd => ?_⟩
                      have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : i < 9) hodd
                      exact hsr_u1t_hi.preserves_sigHiBitAt (by omega)
                        (fun _ ⟨hodd', heq'⟩ => by omega) ((hauthL i hi').2 hodd)
                    · have heq : i = h' := by omega
                      have hget : (resL.2.1 ++ [right])[i]'(by simp [hlenAL, heq]) = right := by
                        subst heq; simp [hlenAL]
                      rw [hget, heq]
                      refine ⟨hsr_u5t_empty.preserves_sigNodeLoAt (by omega) (by omega) hlo5, fun hodd => ?_⟩
                      have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : h' < 9) hodd
                      exact hsr_u5t_empty.preserves_sigHiBitAt (by omega) (fun _ h => h) (hhi5 hodd)
                  · intro i hi
                    have hiL : i < L := by change resL.2.2.length = L at hlenSL; omega
                    refine ⟨hsr_u1t_hi.preserves_sigNodeLoAt (by omega) (by left; omega) (hsavedL i hi).1, fun hev => ?_⟩
                    have hlt_op := oddPrefix_lt_of_even vf hiL hev
                    exact hsr_u1t_hi.preserves_sigHiBitAt (by dsimp only [L] at hlt_op; simp only [HI_BITS] at hhi_le; omega)
                      (fun _ ⟨hodd', heq'⟩ => by
                        have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : h' < 9) hodd'
                        omega) ((hsavedL i hi).2 hev)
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
                    rcases hu1_sig with ⟨_, _, _, hsr1, _⟩
                    rcases hu2_mem with ⟨hlo2, hhi2, hsr2, _⟩
                    rcases hu4_sig with ⟨hlenAR, hauthR, hlenSR, hsavedR, hsr4, hma4⟩
                    have hsr_u23 : SigRegionPreserved sigBase (sigBase + L + h')
                        (subtreeHiPred authBase h' chainHiBase vf L) u2 u3 :=
                      hsr_u23_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
                    have hsr_u4t : SigRegionPreserved 0 0 (fun _ => False) u4 t :=
                      (SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu5_mem a) (by intro r hr; cases hr)).trans
                        hsr_u5t_empty
                    have hsr_u2t : SigRegionPreserved sigBase (sigBase + L + h')
                        (subtreeHiPred authBase h' chainHiBase vf L) u2 t :=
                      (hsr_u23.trans hsr4).trans (hsr_u4t.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim))
                    have hsr_st : SigRegionPreserved sigBase (sigBase + L + (h' + 1))
                        (subtreeHiPred authBase (h' + 1) chainHiBase vf L) s t :=
                      ((hsr1.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)).trans
                        (hsr2.mono (fun _ h1 h2 => by omega) (fun _ _ ⟨hodd, heq⟩ =>
                          Or.inl ⟨h', by omega, hodd, heq⟩))).trans
                      (hsr_u2t.mono (fun _ h1 h2 => by omega) (fun _ _ hp => by
                        rcases hp with ⟨lvl, hlvl, hodd, heq⟩ | hch
                        · exact Or.inl ⟨lvl, by omega, hodd, heq⟩
                        · exact Or.inr hch))
                    have hma_st : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem (h' + 1)) s t :=
                      ((hma_su3_sig.trans (btInnerMemSig_mono (by omega) hma4)).trans
                        (MemAlignedEqOutside.of_all hu5_mem)).trans (btInnerMem_to_sig hma_u5t)
                    refine ⟨by simp [hlenAR], ?_, hlenSR, ?_, hsr_st, hma_st⟩
                    · intro i hi
                      simp only [List.length_append, List.length_singleton, hlenAR] at hi
                      by_cases hilt : i < h'
                      · have hi' : i < resR.2.1.length := by omega
                        rw [List.getElem_append_left hi']
                        refine ⟨hsr_u4t.preserves_sigNodeLoAt (by omega) (by omega) (hauthR i hi').1, fun hodd => ?_⟩
                        have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : i < 9) hodd
                        exact hsr_u4t.preserves_sigHiBitAt (by omega) (fun _ h => h) ((hauthR i hi').2 hodd)
                      · have heq : i = h' := by omega
                        have hget : (resR.2.1 ++ [left])[i]'(by simp [hlenAR, heq]) = left := by
                          subst heq; simp [hlenAR]
                        rw [hget, heq]
                        refine ⟨hsr_u2t.preserves_sigNodeLoAt (by omega) (by right; omega) hlo2, fun hodd => ?_⟩
                        have h40' := treeAuthHiBase_add_lt_40 isWct hl (by omega : h' < 9) hodd
                        exact hsr_u2t.preserves_sigHiBitAt (by omega) (fun _ hp => by
                          rcases hp with ⟨lvl, hlvl, hodd', heq'⟩ | hch
                          · omega
                          · unfold chainHiPred at hch; omega) (hhi2 hodd)
                    · intro i hi
                      have hiL : i < L := by change resR.2.2.length = L at hlenSR; omega
                      refine ⟨hsr_u4t.preserves_sigNodeLoAt (by omega) (by omega) (hsavedR i hi).1, fun hev => ?_⟩
                      have hlt_op := oddPrefix_lt_of_even vf hiL hev
                      exact hsr_u4t.preserves_sigHiBitAt (by dsimp only [L] at hlt_op; simp only [HI_BITS] at hhi_le; omega)
                        (fun _ h => h) ((hsavedR i hi).2 hev)
                  · -- Case 1: target OUTSIDE both subtrees
                    have hneP : ¬ (tl / 2 ^ (h' + 1) = b) := by rw [hdiv_step]; omega
                    have hnotA1 : ¬ (h' < height ∧ 2 * b = (tl / 2 ^ h') ^^^ 1) := by
                      intro ⟨_, hx⟩; exact hdivR ((nat_xor1_eq_even _ _).mp hx.symm)
                    have hnotA2 : ¬ (h' < height ∧ 2 * b + 1 = (tl / 2 ^ h') ^^^ 1) := by
                      intro ⟨_, hx⟩; exact hdivL ((nat_xor1_eq_odd _ _).mp hx.symm)
                    simp only [hdivL, hdivR, hneP, ↓reduceIte] at hu1_sig hu4_sig ⊢
                    simp only [hnotA1, ↓reduceIte] at hu2_mem
                    simp only [hnotA2, ↓reduceIte] at hu5_mem
                    have hsr12 : SigRegionPreserved sigBase sigBase (fun _ => False) u1 u2 :=
                      SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu2_mem a) (by intro r hr; cases hr)
                    have hsr23 : SigRegionPreserved sigBase sigBase (fun _ => False) u2 u3 :=
                      hsr_u23_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
                    have hsr45 : SigRegionPreserved sigBase sigBase (fun _ => False) u4 u5 :=
                      SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hu5_mem a) (by intro r hr; cases hr)
                    have hsr5t : SigRegionPreserved sigBase sigBase (fun _ => False) u5 t :=
                      hsr_u5t_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)
                    have hma1 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu1_sig.2.2.2.2
                    have hma4 := btInnerMem_mono (by omega : h' ≤ h' + 1) hu4_sig.2.2.2.2
                    exact ⟨trivial, trivial,
                      by rw [ht17, hregsA2 .x17 (by decide), hu4_sig.2.2.1, hregsP .x17 (by decide),
                             hregsA1 .x17 (by decide), hu1_sig.2.2.1],
                      ((((hu1_sig.2.2.2.1.trans hsr12).trans hsr23).trans hu4_sig.2.2.2.1).trans hsr45).trans hsr5t,
                      ((((hma1.trans (MemAlignedEqOutside.of_all hu2_mem)).trans hma_u23).trans hma4).trans
                        (MemAlignedEqOutside.of_all hu5_mem)).trans hma_u5t⟩)).conseq
          (m₂ := 30 + 13 + subtreeMaxSteps isWct h' + 30 + 50) (by omega) ?_
        rintro t res c₂ ⟨u4, resR, cR, c3, ⟨cR', ⟨_, _, _, _, _, _, _, _, _, _, _, hcycR⟩, _, rfl⟩, _,
          ⟨htpc, hthout, ht14, ht15, ht16, ht22, ht24, ht25, ht26, htsig, hregs_all, hcyc3⟩, _, rfl⟩ _
        refine ⟨htpc, hthout, ht14, ht15, ht16, ht22, ht24, ht25, ht26, htsig, hregs_all, ?_⟩
        simp only [ExecCost.add]; omega)).conseq
      (m₂ := subtreeMaxSteps isWct (h' + 1)) (by have := subtreeMaxSteps_succ isWct h'; omega) ?_
    rintro t res cost ⟨u1, resL, cL, c₂, ⟨_, _, _, _, _, _, _, _, _, _, _, hcycL⟩, _,
      ⟨htpc, hthout, ht14, ht15, ht16, ht22, ht24, ht25, ht26, htsig, hregs_all, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, hthout, ht14, ht15, ht16, ht22, ht24, ht25, ht26, htsig, hregs_all, ?_⟩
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
theorem buildTree_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : BuildTreeLayout image base rcBase wsnBase)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree height sigBase chainHiBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hl : layer < 5) (hh : height ≤ 9)
    (s : MachineState) (hpc : s.pc = base)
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
          (∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer) ∧
          (∀ ci < treeL isWct layer,
            (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) ∧
          sigBase + treeL isWct layer + height ≤ TOTAL_NODES ∧
          40 ≤ chainHiBase ∧
          chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS ∧
          s.getReg .x17 = BitVec.ofNat 64 chainHiBase ∧
          SigHiZero s (subtreeHiPred (treeAuthHiBase isWct layer) height chainHiBase vf (treeL isWct layer))
      | _, _ => False) :
    SimRun image s (treehashM isWct skSeed layer tree targetLeaf saveV height 0)
      (52 + subtreeMaxSteps isWct height)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        HoutEq t res.1 ∧
        t.getReg .x14 = nodeLo0 (ansNodeParity (height % 2 == 1) res.1) ∧
        t.getReg .x15 = nodeLo1 (ansNodeParity (height % 2 == 1) res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity (height % 2 == 1) res.1)) ∧
        RegsPreserved buildTreeClob s t ∧
        (match targetLeaf, saveV with
          | none, none =>
              res.2.1 = [] ∧ res.2.2 = [] ∧
              SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
              MemAlignedEqOutside (((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat) :: btScratchMem) s t
          | some _, some vf =>
              res.2.1.length = height ∧
              AuthHolds t sigBase (treeL isWct layer) (treeAuthHiBase isWct layer) res.2.1 ∧
              res.2.2.length = treeL isWct layer ∧
              SavedHolds t sigBase chainHiBase vf res.2.2 ∧
              SigRegionPreserved sigBase (sigBase + treeL isWct layer + height)
                (subtreeHiPred (treeAuthHiBase isWct layer) height chainHiBase vf (treeL isWct layer)) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0E50) ::
                ((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat) :: btScratchMem) s t
          | _, _ => False) ∧
        cost.cycles ≤ 52 + subtreeMaxCycles isWct height) := by
  let L := treeL isWct layer
  let authBase := treeAuthHiBase isWct layer
  have hL_le20 : L ≤ 20 := treeL_le_20 isWct layer
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffc0#64
  have hsp1_eq : sp1 = BitVec.ofNat 64 (sp0.toNat - 64) := bv_add_neg64 (by omega)
  have hsp1_tn : sp1.toNat = sp0.toNat - 64 := by
    rw [hsp1_eq, bv_ofNat_toNat_of_lt (by have := sp0.isLt; omega)]
  have hsubPro : CodeAt image base btBlkPrologue := by
    simpa [btBlkPrologue] using CodeAt.sub lay.hSeg0 0 11 (by rw [btSeg0_len]; omega)
  have hsubNA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 179)) btBlkNoAuth0 :=
    CodeAt.sub_off lay.hSeg3 65 1 (by rw [btSeg3_len]; omega)
  have hsubEpi : CodeAt image (base + BitVec.ofNat 64 (4 * 238)) btBlkEpilogue :=
    CodeAt.sub_off lay.hSeg3 124 8 (by rw [btSeg3_len]; omega)
  have hret_code : btSeg3[132]? = some 0x00008067#32 := rfl
  -- 1. Prologue (idx 0..10 -> 11)
  have hsp_off_tn : ∀ off : Nat, off ≤ 48 → off % 8 = 0 →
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
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval]
    · exact hav 0xfffffffffffffff0#64 16 rfl (by decide) (by decide)
    · exact hav 0xffffffffffffffe8#64 24 rfl (by decide) (by decide)
    · exact hav 0xffffffffffffffe0#64 32 rfl (by decide) (by decide)
    · exact hav 0xffffffffffffffd8#64 40 rfl (by decide) (by decide)
    · exact hav 0xffffffffffffffd0#64 48 rfl (by decide) (by decide)
    · exact hav 0xffffffffffffffc8#64 56 rfl (by decide) (by decide)
    · exact hav 0xffffffffffffffc0#64 64 rfl (by decide) (by decide)
  have hstPro : Steps image s 11 11 _ := symRun_reloc btSymPrologue btIndepPrologue hsubPro s hpc hoblPro
  set s1 := btSymPrologue.res.st.toState s (btSymPrologue.res.pc.eval s + (base - 0x1000#64))
  have hregsPro : RegsPreserved [.x2, .x22, .x23] s s1 := SymState.regsPreserved btPresPrologue s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [s1, SymState.toState_pc, btSymPrologue.res, E.eval]
    exact bv_reloc_pc0 base 0x2c#64
  have hs1_sp : s1.getReg .x2 = sp1 := by
    simp [s1, btSymPrologue.res, RegFile.get, E.eval, BinOp.eval, sp1, sp0]
  have hs1_s6 : s1.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ height) := by
    simp [s1, btSymPrologue.res, RegFile.get, E.eval]
  have hs1_s7 : s1.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    simp only [s1, SymState.toState_getReg, btSymPrologue.res, RegFile.get, E.eval, BinOp.eval, hs3]
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : height < 64), bv_ofNat_one_shl]
  have hmemPro_out : MemEqOutside [(sp0.toNat - 64, sp0.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h1 := ha (sp0.toNat - 64, sp0.toNat) (by simp)
    simp only [btSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [show s.getReg .x2 = sp0 from rfl] at heq; rw [heq] at h1)
    · have := hsp_sub 0xfffffffffffffff0#64 16 rfl (by decide); omega
    · have := hsp_sub 0xffffffffffffffe8#64 24 rfl (by decide); omega
    · have := hsp_sub 0xffffffffffffffe0#64 32 rfl (by decide); omega
    · have := hsp_sub 0xffffffffffffffd8#64 40 rfl (by decide); omega
    · have := hsp_sub 0xffffffffffffffd0#64 48 rfl (by decide); omega
    · have := hsp_sub 0xffffffffffffffc8#64 56 rfl (by decide); omega
    · have := hsp_sub 0xffffffffffffffc0#64 64 rfl (by decide); omega
  have hs1_stk : s1.getMem sp1 = s.getReg .x1 ∧
      s1.getMem (sp1 + 8#64) = s.getReg .x22 ∧
      s1.getMem (sp1 + 16#64) = s.getReg .x23 ∧
      s1.getMem (sp1 + 24#64) = s.getReg .x24 ∧
      s1.getMem (sp1 + 32#64) = s.getReg .x25 ∧
      s1.getMem (sp1 + 40#64) = s.getReg .x26 ∧
      s1.getMem (sp1 + 48#64) = s.getReg .x27 := by
    have he8  : sp1 + 8#64  = s.getReg .x2 + 0xffffffffffffffc8#64 := by
      dsimp only [sp1, sp0]; rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 8#64 = 0xffffffffffffffc8#64 by decide]
    have he16 : sp1 + 16#64 = s.getReg .x2 + 0xffffffffffffffd0#64 := by
      dsimp only [sp1, sp0]; rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 16#64 = 0xffffffffffffffd0#64 by decide]
    have he24 : sp1 + 24#64 = s.getReg .x2 + 0xffffffffffffffd8#64 := by
      dsimp only [sp1, sp0]; rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 24#64 = 0xffffffffffffffd8#64 by decide]
    have he32 : sp1 + 32#64 = s.getReg .x2 + 0xffffffffffffffe0#64 := by
      dsimp only [sp1, sp0]; rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 32#64 = 0xffffffffffffffe0#64 by decide]
    have he40 : sp1 + 40#64 = s.getReg .x2 + 0xffffffffffffffe8#64 := by
      dsimp only [sp1, sp0]; rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 40#64 = 0xffffffffffffffe8#64 by decide]
    have he48 : sp1 + 48#64 = s.getReg .x2 + 0xfffffffffffffff0#64 := by
      dsimp only [sp1, sp0]; rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 : Word) + 48#64 = 0xfffffffffffffff0#64 by decide]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sp1, sp0, s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      rw [memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide))]
      exact memEval_cons_eq _ _ _ _ _ rfl
    · rw [he8]; dsimp only [s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      rw [memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide))]
      exact memEval_cons_eq _ _ _ _ _ rfl
    · rw [he16]; dsimp only [s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      rw [memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide))]
      exact memEval_cons_eq _ _ _ _ _ rfl
    · rw [he24]; dsimp only [s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      rw [memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide))]
      exact memEval_cons_eq _ _ _ _ _ rfl
    · rw [he32]; dsimp only [s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      rw [memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide)),
          memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide))]
      exact memEval_cons_eq _ _ _ _ _ rfl
    · rw [he40]; dsimp only [s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      rw [memEval_cons_ne _ _ _ _ _ (hsp_ne _ _ (by decide))]
      exact memEval_cons_eq _ _ _ _ _ rfl
    · rw [he48]; dsimp only [s1]; rw [SymState.toState_getMem]
      dsimp only [btSymPrologue.res]
      exact memEval_cons_eq _ _ _ _ _ rfl
  have hsr_pro_empty : SigRegionPreserved 0 0 (fun _ => False) s s1 :=
    SigRegionPreserved.of_memEqOutside hmemPro_out (by intro r hr; simp at hr; subst hr; omega)
  -- 2. Full subtree treehashM height 0
  have hSub := btSubtree_spec lay isWct skSeed layer tree height sigBase chainHiBase targetLeaf saveV hl hh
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
            rcases htgt with ⟨htl, hs4, hvf, hdig, hsig, h40, hhi_le, ha7, hhz⟩
            refine ⟨htl, by rw [hregsPro .x20 (by decide), hs4], hvf, ?_, hsig, h40, hhi_le,
              fun _ => ⟨by rw [hregsPro .x17 (by decide), ha7],
                hsr_pro_empty.preserves_sigHiZero (fun _ _ _ h => h) hhz⟩⟩
            intro ci hci
            have hmaPro := MemAlignedEqOutside.of_memEqOutside hmemPro_out
            rw [hmaPro.getByte (by intro r hr; simp at hr; subst hr; omega)
              _ (by intro r hr; simp at hr; subst hr; left
                    rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hdig ci hci)
  have hPart1 := SimRun.steps_then hstPro hSub
  -- 3. Bind subtree -> root exit (idx 166..179 -> 238) + epilogue (238..245) + ret (246)
  rw [← bind_pure (treehashM isWct skSeed layer tree targetLeaf saveV height 0)]
  refine (SimRun.bind (ideal₂ := fun r => pure r) (m₂ := 41)
    (P₂ := fun _ res _ t r' c₂ =>
      r' = res ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      HoutEq t res.1 ∧
      t.getReg .x14 = nodeLo0 (ansNodeParity (height % 2 == 1) res.1) ∧
      t.getReg .x15 = nodeLo1 (ansNodeParity (height % 2 == 1) res.1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity (height % 2 == 1) res.1)) ∧
      RegsPreserved buildTreeClob s t ∧
      (match targetLeaf, saveV with
        | none, none =>
            res.2.1 = [] ∧ res.2.2 = [] ∧
            SigRegionPreserved sigBase sigBase (fun _ => False) s t ∧
            MemAlignedEqOutside ((sp0.toNat - 64, sp0.toNat) :: btScratchMem) s t
        | some _, some vf =>
            res.2.1.length = height ∧
            AuthHolds t sigBase L authBase res.2.1 ∧
            res.2.2.length = L ∧
            SavedHolds t sigBase chainHiBase vf res.2.2 ∧
            SigRegionPreserved sigBase (sigBase + L + height)
              (subtreeHiPred authBase height chainHiBase vf L) s t ∧
            MemAlignedEqOutside ((0x0060, 0x0E50) :: (sp0.toNat - 64, sp0.toNat) :: btScratchMem) s t
        | _, _ => False) ∧
      c₂.cycles ≤ 41)
    hPart1 (fun u res _ ⟨_, ⟨hupc, huhout, hu14, hu15, hu16, _, hu24, hu25, hu26, husig, hregsS, _⟩, _, _⟩ _ => by
      have hregs_su : RegsPreserved (.x2 :: .x23 :: btSubtreeClob) s u :=
        hregsPro.trans hregsS (by decide) (by decide)
      let topNd := ansNodeParity (height % 2 == 1) res.1
      have htop_par : height % 2 = 0 → nodeHi topNd = false := fun hpar => by
        simp [topNd, hpar, ansNodeParity, nodeHi_ansNode128]
      -- 3a. Auth check at root (lvl = height -> no write, ≤ 30 steps, jumps to 179)
      obtain ⟨ka, u1, hka, hstA, hu1_pc, hregsA, hu1_mem⟩ :=
        btClimbAuth_spec lay isWct layer height height 0 sigBase L topNd targetLeaf
          hl hh le_rfl (by decide) hL_le20 htop_par
          u hupc
          (by rw [hregs_su .x8 (by decide), hs0])
          (by rw [hregs_su .x9 (by decide), hs1])
          (by rw [hregs_su .x19 (by decide), hs3])
          (by rw [hregs_su .x21 (by decide), hs5])
          hu24 hu25 hu26 hu14 hu15 hu16
          (by cases targetLeaf with
              | none => cases saveV with | none => rw [hregs_su .x20 (by decide)]; exact htgt | some _ => cases htgt
              | some tl =>
                cases saveV with
                | none => cases htgt
                | some vf =>
                  rcases htgt with ⟨htl, hs4, _, _, hsig, _, _, _, _⟩
                  exact ⟨htl, by rw [hregs_su .x20 (by decide), hs4], hsig, fun hlt _ _ => by omega⟩)
      have hu1_mem_all : ∀ a, u1.getMem a = u.getMem a := by
        cases targetLeaf with
        | none => exact hu1_mem
        | some tl => simpa using hu1_mem
      -- 3b. beq s8, s3, bt_tree_done (idx 179 -> 238)
      have hstDone : Steps image u1 1 1 _ := symRun_reloc btSymNoAuth0 btIndepNoAuth0 hsubNA0 u1 hu1_pc trivial
      set u2 := btSymNoAuth0.res.st.toState u1
        (btSymNoAuth0.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 179) - 0x1000#64))
      have hregsDone : RegsPreserved [] u1 u2 := SymState.regsPreserved btPresNoAuth0 u1 _
      have hmemDone : ∀ a, u2.getMem a = u.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilNoAuth0 u1 _ a).trans (hu1_mem_all a)
      have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 238) := by
        simp only [u2, SymState.toState_pc, btSymNoAuth0.res, E.eval, CmpOp.eval,
          hregsA .x24 (by decide), hregsA .x19 (by decide), hregs_su .x19 (by decide), hu24, hs3,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 179 59
      have hu2_sp : u2.getReg .x2 = sp1 := by
        rw [hregsDone .x2 (by simp), hregsA .x2 (by decide), hregsS .x2 (by decide), hs1_sp]
      -- 3c. Stack frame [sp0 - 64, sp0) preserved across s1 -> u -> u2!
      have hstk_u2 : ∀ off : Nat, off ≤ 48 → off % 8 = 0 →
          u2.getMem (sp1 + BitVec.ofNat 64 off) = s1.getMem (sp1 + BitVec.ofNat 64 off) := by
        intro off hoff hmod
        rw [hmemDone]
        have htn := hsp_off_tn off hoff hmod
        have hma_u : MemAlignedEqOutside ((0x0060, 0x0E50) :: btInnerMem height) s1 u := by
          cases targetLeaf with
          | none =>
            cases saveV with | some _ => cases htgt | none => exact btInnerMem_to_sig husig.2.2.2.2
          | some tl =>
            cases saveV with
            | none => cases htgt
            | some vf =>
              have hdiv0 : tl / 2 ^ height = 0 := Nat.div_eq_of_lt htgt.1
              simp only [hdiv0, ↓reduceIte] at husig
              exact husig.2.2.2.2.2
        exact hma_u _ (by omega) (by
          intro r hr; simp [btInnerMem] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
      -- 3d. Epilogue (idx 238..245 -> 246)
      have hoblEpi : btSymEpilogue.res.obligs u2 := by
        rw [Result.obligs, Oblig.all_iff]
        intro o ho
        simp only [btSymEpilogue.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        have hav : ∀ off : Nat, off ≤ 48 → off % 8 = 0 → accessValid (sp1 + BitVec.ofNat 64 off) 8 = true := by
          intro off hoff hmod
          exact accessValid_of_nat _ 8 (by rw [hsp_off_tn off hoff hmod]; omega)
            (by rw [hsp_off_tn off hoff hmod]; omega)
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Oblig.holds, Addr.eval, E.eval, hu2_sp]
        · exact hav 48 (by decide) (by decide)
        · exact hav 40 (by decide) (by decide)
        · exact hav 32 (by decide) (by decide)
        · exact hav 24 (by decide) (by decide)
        · exact hav 16 (by decide) (by decide)
        · exact hav 8 (by decide) (by decide)
        · exact accessValid_of_nat _ 8 (by rw [BitVec.add_zero]; omega) (by rw [BitVec.add_zero]; omega)
      have hstEpi : Steps image u2 8 8 _ := symRun_reloc btSymEpilogue btIndepEpilogue hsubEpi u2 hu2_pc hoblEpi
      set u3 := btSymEpilogue.res.st.toState u2
        (btSymEpilogue.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 238) - 0x1000#64))
      have hregsEpi : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] u2 u3 :=
        SymState.regsPreserved btPresEpilogue u2 _
      have hmemEpi : ∀ a, u3.getMem a = u.getMem a := fun a =>
        (SymState.memEq_of_nil btMemNilEpilogue u2 _ a).trans (hmemDone a)
      have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 246) := by
        simp only [u3, SymState.toState_pc, btSymEpilogue.res, E.eval]
        exact bv_reloc_idx base 238 8
      -- 3e. Return (idx 246)
      have hstRet : Steps image u3 1 1 (u3.setPC (u3.getReg .x1 &&& ~~~1#64)) := by
        have hpc_off : u3.pc = (base + BitVec.ofNat 64 (4 * 114)) + BitVec.ofNat 64 (4 * 132) := by
          rw [hu3_pc, BitVec.add_assoc, bv_ofNat_add]
        exact Steps.of_ret lay.hSeg3 132 hret_code u3 hpc_off
      set t := u3.setPC (u3.getReg .x1 &&& ~~~1#64)
      have hmem_tu : ∀ a, t.getMem a = u.getMem a := fun a => by
        dsimp only [t]; rw [MachineState.getMem_setPC, hmemEpi a]
      have hu3_restored : u3.getReg .x1 = s.getReg .x1 ∧ u3.getReg .x2 = s.getReg .x2 ∧
          u3.getReg .x22 = s.getReg .x22 ∧ u3.getReg .x23 = s.getReg .x23 ∧
          u3.getReg .x24 = s.getReg .x24 ∧ u3.getReg .x25 = s.getReg .x25 ∧
          u3.getReg .x26 = s.getReg .x26 ∧ u3.getReg .x27 = s.getReg .x27 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          have h0 := hstk_u2 0 (by decide) (by decide)
          rw [show sp1 + BitVec.ofNat 64 0 = sp1 from BitVec.add_zero sp1] at h0
          exact h0.trans hs1_stk.1
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hu2_sp]
          exact bv_neg64_add64 sp0
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          exact (hstk_u2 8 (by decide) (by decide)).trans hs1_stk.2.1
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          exact (hstk_u2 16 (by decide) (by decide)).trans hs1_stk.2.2.1
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          exact (hstk_u2 24 (by decide) (by decide)).trans hs1_stk.2.2.2.1
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          exact (hstk_u2 32 (by decide) (by decide)).trans hs1_stk.2.2.2.2.1
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          exact (hstk_u2 40 (by decide) (by decide)).trans hs1_stk.2.2.2.2.2.1
        · simp only [u3, SymState.toState_getReg, btSymEpilogue.res, RegFile.get, E.eval, hu2_sp]
          exact (hstk_u2 48 (by decide) (by decide)).trans hs1_stk.2.2.2.2.2.2
      have hregs_final : RegsPreserved buildTreeClob s t := by
        intro r hr
        dsimp only [t]; rw [MachineState.getReg_setPC]
        cases r with
        | x1 => exact hu3_restored.1
        | x2 => exact hu3_restored.2.1
        | x22 => exact hu3_restored.2.2.1
        | x23 => exact hu3_restored.2.2.2.1
        | x24 => exact hu3_restored.2.2.2.2.1
        | x25 => exact hu3_restored.2.2.2.2.2.1
        | x26 => exact hu3_restored.2.2.2.2.2.2.1
        | x27 => exact hu3_restored.2.2.2.2.2.2.2
        | x0 | x3 | x4 | x8 | x9 | x18 | x19 | x20 | x21 =>
          rw [hregsEpi _ (by decide), hregsDone _ (by simp), hregsA _ (by decide), hregs_su _ (by decide)]
        | x5 | x6 | x7 | x10 | x11 | x12 | x13 | x14 | x15 | x16 | x17 | x28 | x29 | x30 | x31 =>
          exfalso; exact hr (by decide)
      have hTailSteps : Steps image u (ka + 10) (ka + 10) t :=
        Steps.of_eq (((hstA.trans hstDone).trans hstEpi).trans hstRet) (by omega) (by omega)
      refine (SimRun.of_steps_val res hTailSteps).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      have hsr_ut_empty : SigRegionPreserved 0 0 (fun _ => False) u t :=
        SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem_tu a) (by intro r hr; cases hr)
      refine ⟨rfl,
        by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hu3_restored.1],
        ⟨by rw [hmem_tu]; exact huhout.1, by rw [hmem_tu]; exact huhout.2.1,
         by rw [hmem_tu]; exact huhout.2.2.1, by rw [hmem_tu]; exact huhout.2.2.2⟩,
        by dsimp only [t]; rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide),
             hregsDone .x14 (by simp), hregsA .x14 (by decide), hu14],
        by dsimp only [t]; rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide),
             hregsDone .x15 (by simp), hregsA .x15 (by decide), hu15],
        by dsimp only [t]; rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide),
             hregsDone .x16 (by simp), hregsA .x16 (by decide), hu16],
        hregs_final, ?_, by simp; omega⟩
      cases targetLeaf with
      | none =>
        cases saveV with
        | some _ => cases htgt
        | none =>
          rcases husig with ⟨h1, h2, _, hsr_u, hma_u⟩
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
            ((hsr_pro_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)).trans hsr_u).trans
              (hsr_ut_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)),
            (hma_pro.trans hma_sub).trans (MemAlignedEqOutside.of_all hmem_tu)⟩
      | some tl =>
        cases saveV with
        | none => cases htgt
        | some vf =>
          have hdiv0 : tl / 2 ^ height = 0 := Nat.div_eq_of_lt htgt.1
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
            ((hsr_pro_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)).trans hsr_u).trans
              (hsr_ut_empty.mono (fun _ h1 h2 => by omega) (fun _ _ h => h.elim)),
            (hma_pro.trans hma_sub).trans (MemAlignedEqOutside.of_all hmem_tu)⟩
          · intro i hi
            have h := hauth_u i hi
            exact ⟨⟨by rw [hmem_tu]; exact h.1.1, by rw [hmem_tu]; exact h.1.2⟩,
              fun hodd => by unfold SigHiBitAt MachineState.getByte; rw [hmem_tu]; exact h.2 hodd⟩
          · intro i hi
            have h := hsaved_u i hi
            exact ⟨⟨by rw [hmem_tu]; exact h.1.1, by rw [hmem_tu]; exact h.1.2⟩,
              fun hev => by unfold SigHiBitAt MachineState.getByte; rw [hmem_tu]; exact h.2 hev⟩)).conseq
    (m₂ := 52 + subtreeMaxSteps isWct height) (by omega) ?_
  rintro t res cost ⟨u, r0, c₁, c₂, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, hcyc1⟩, _, rfl⟩, _,
    ⟨rfl, htpc, hthout, ht14, ht15, ht16, hregs, htsig, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, hthout, ht14, ht15, ht16, hregs, by cases targetLeaf <;> cases saveV <;> exact htsig, ?_⟩
  simp only [ExecCost.add]; omega

/-! ============================================================================
    SECTION 5: Complete `keygen` Verification (`keygen_output/compressions/calls/termination`)
    ============================================================================ -/

private def kgBlkPre  : List (BitVec 32) := (keygenCode.drop 0).take 7
private def kgBlkPost : List (BitVec 32) := (keygenCode.drop 8).take 4

shrincs_block kgSymPre  := symRun {} kgBlkPre 0x1000#64 8
shrincs_block kgSymPost := symRun {} kgBlkPost 0x1000#64 8

private theorem kgIndepPre  : allPcIndep kgBlkPre = true := rfl
private theorem kgIndepPost : allPcIndep kgBlkPost = true := rfl
private theorem kgPresPre   : regFilePreserved [.x8, .x9, .x17, .x18, .x19, .x20, .x21] kgSymPre.res.st.regs = true := rfl
private theorem kgMemNilPre : kgSymPre.res.st.mem = [] := rfl

private theorem kgCodeAt_pre : CodeAt keygenImage 0x1000#64 kgBlkPre :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem kgCodeAt_post : CodeAt keygenImage 0x1020#64 kgBlkPost :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem kgCallBT (s : MachineState) (hpc : s.pc = 0x101c#64) :
    Steps keygenImage s 1 1 ((s.setReg .x1 0x1020#64).setPC KG_PC_build_tree) :=
  Steps.of_jal_ra_at (CodeAt.of_take (by decide) (by decide) (by decide) rfl) rfl rfl (by decide) s hpc

private theorem kgFetchHalt (s : MachineState) (hpc : s.pc = 0x1030#64) :
    fetch keygenImage s = some (.base .ECALL) := by
  have hcode : CodeAt keygenImage 0x1030#64 [0x00000073#32] :=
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

private theorem keygen_cycle_bound (n : Nat) (h : n ≤ 52 + subtreeMaxCycles false (htHeight 4)) :
    7 + 1 + n + 4 + 1 < CYCLE_LIMIT := by
  have h1 : 52 + subtreeMaxCycles false (htHeight 4) = 55367452 := rfl
  have h2 : CYCLE_LIMIT = 68719476736 := rfl
  rw [h1] at h
  rw [h2]
  omega

private theorem keygen_execSim_aux (s0 : MachineState) (sk : SecretKey) (fuel : Nat)
    (hfuel : 7 + 1 + (52 + subtreeMaxSteps false 8) + 4 + 1 ≤ fuel)
    (hpc0 : s0.pc = 0x1000#64)
    (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES)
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
  -- 1. Pre-call setup (idx 0..6 -> 0x101c)
  have hstPre : Steps keygenImage s0 7 7 _ :=
    symRun_reloc kgSymPre kgIndepPre kgCodeAt_pre s0 hpc0 trivial
  set s1 := kgSymPre.res.st.toState s0 (kgSymPre.res.pc.eval s0 + (0x1000#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x8, .x9, .x17, .x18, .x19, .x20, .x21] s0 s1 :=
    SymState.regsPreserved kgPresPre s0 _
  have hmem1 : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemNilPre s0 _
  have hpc1 : s1.pc = 0x101c#64 := by simp [s1, kgSymPre.res, E.eval]
  -- 2. Call build_tree (idx 7 -> KG_PC_build_tree)
  have hstCall := kgCallBT s1 hpc1
  set s2 := (s1.setReg .x1 0x1020#64).setPC KG_PC_build_tree
  have hregs2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem2 : ∀ a, s2.getMem a = s0.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
  -- 3. Simulate build_tree against treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0
  have hmb : (BitVec.ofNat 64 MEMORY_BYTES).toNat = MEMORY_BYTES := rfl
  have hsp2 : (s2.getReg .x2).toNat = MEMORY_BYTES := by
    rw [hregs2 .x2 (by decide), hregs1 .x2 (by decide), hsp0, hmb]
  have hBT := buildTree_spec buildTreeLayout_keygen false (skSeedOf sk) 4 0 (htHeight 4) 0 0 none none
    (by decide) (by decide) s2 rfl
    (by rw [hsp2]; simp only [MEMORY_BYTES]; omega)
    (by rw [hsp2])
    (by rw [hsp2]; simp only [MEMORY_BYTES]; omega)
    (by rw [hregs2 .x8 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs2 .x9 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs2 .x18 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs2 .x19 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htHeight])
    (by rw [hregs2 .x21 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hmem2, hsk0])
    (by rw [hmem2, hsk1])
    (by rw [hregs2 .x20 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
  have hStep13 := SimRun.steps_then (hstPre.trans hstCall) hBT
  -- 4. Post-call store pk + halt setup (idx 8..11 -> 0x1030)
  have hPost := SimRun.then_steps hStep13
    (f := fun u => kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1020#64 - 0x1000#64)))
    (fun u _ _ ⟨_, ⟨hupc, _⟩, _, _⟩ _ => by
      have hupc' : u.pc = 0x1020#64 := by
        rw [hupc]; dsimp only [s2]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
      have hoblPost : kgSymPost.res.obligs u := by
        simp [Result.obligs, kgSymPost.res, Oblig.all]
      exact symRun_reloc kgSymPost kgIndepPost kgCodeAt_post u hupc' hoblPost)
  have hMap := SimRun.map (fun r : BitVec 256 × List Node × List Node => some (r.1.extractLsb' 0 128)) hPost
  have hIdealEq : keygenIdeal sk =
      (fun r : BitVec 256 × List Node × List Node => some (r.1.extractLsb' 0 128)) <$>
        treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0 := by
    unfold keygenIdeal; rw [map_eq_pure_bind]
  rw [hIdealEq]
  have hstepsP : kgSymPost.res.steps = 4 := rfl
  have hcycP : kgSymPost.res.cycles = 4 := rfl
  have hht4 : htHeight 4 = 8 := rfl
  refine SimRun.halt hMap (hfuel := by rw [hht4, hstepsP]; exact hfuel) ?_
  rintro t out c ⟨res, ⟨u, c1, ⟨c1', ⟨_, _, hu14, hu15, _, _, _, hcyc1⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
  have ht_pc : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1020#64 - 0x1000#64))).pc = 0x1030#64 := by
    simp [kgSymPost.res, E.eval]
  have ht_x5 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1020#64 - 0x1000#64))).getReg .x5 = 1#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_x10 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1020#64 - 0x1000#64))).getReg .x10 = 0#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_m32 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1020#64 - 0x1000#64))).getMem 32#64 =
      nodeLo0 (ansNodeParity (htHeight 4 % 2 == 1) res.1) := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hu14]
  have ht_m40 : (kgSymPost.res.st.toState u (kgSymPost.res.pc.eval u + (0x1020#64 - 0x1000#64))).getMem 40#64 =
      nodeLo1 (ansNodeParity (htHeight 4 % 2 == 1) res.1) := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hu15]
  refine ⟨kgFetchHalt _ ht_pc, ht_x5, by rw [ht_x10]; rfl,
    congrArg some ((readBuffer_pk_eq_nodeLo _ _ ht_m32 ht_m40).trans (nodeLo_ansNodeParity _ _)), rfl, ?_⟩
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
      have h1 : 7 + 1 + (52 + subtreeMaxSteps false 8) + 4 + 1 = 7766965 := rfl
      have h2 : CYCLE_LIMIT = 68719476736 := rfl
      rw [h1, h2]; omega)
    hpc0 hsp0 hsk0 hsk1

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
