import ShrincsGolfCandidate.Wct5.Machine.Helpers

/-!
# RV64IM Verification of `ver_tree` (`verifyImage`, Wave 4B `M2-3424`)

Proves `verTree_spec`: starting at `VR_PC_ver_tree = 0x138c#64` in `verifyImage`,
`ver_tree` lockstep-simulates `Scheme.verifyTreeM` for both 2-shape WCT (`j < 2`:
`L = 4, W = 32`; `j ≥ 2`: `L = 5, W = 24`) and HT (`L = 20, W = 72`), using bipartite
128/129-bit nodes (`ansNodeParity`), returning `(a4, a5, a6) = ansNodeParity (h % 2 == 1) rootRaw`
AND leaving the full raw 256-bit `rootRaw` untouched at `ADDR_HOUT` (`0x1200..0x121F`),
advancing `s5` by `L + height`, preserving all callee-saved registers and `sp`/`ra`,
and touching only `verTreeMem`.
-/

namespace ShrincsGolfCandidate.Wct5.Machine.VerTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers

set_option maxRecDepth 6000

/-! ============================================================================
    SECTION 1: Code Slice, Clobber/Memory Footprint, Cycle Bounds, and Helpers
    ============================================================================ -/

/-- The 166 RV64IM instructions of `ver_tree` in `verifyImage` (`0x138c..0x1624`). -/
def verTreeCode : List (BitVec 32) := [
  0xfd010113#32, 0x00113023#32, 0x01613423#32, 0x01713823#32, 0x01813c23#32, 0x03913023#32,
  0x03a13423#32, 0x00050d13#32, 0x00000b13#32, 0x00000b93#32, 0x01400c13#32, 0x04700c93#32,
  0x00040e63#32, 0x00400c13#32, 0x01f00c93#32, 0x00200293#32, 0x0054c663#32, 0x00500c13#32,
  0x01700c93#32, 0x000012b7#32, 0x30028293#32, 0x016282b3#32, 0x0002c683#32, 0x40dc8633#32,
  0x00167293#32, 0xfff00593#32, 0x00028663#32, 0x000d0593#32, 0x001d0d13#32, 0x000a8513#32,
  0x54c000ef#32, 0x001a8a93#32, 0x00000513#32, 0x00040463#32, 0x00300513#32, 0x00851513#32,
  0x00c49293#32, 0x00556533#32, 0x010a1293#32, 0x00556533#32, 0x01cb1293#32, 0x00556533#32,
  0x00090593#32, 0x1ec000ef#32, 0x000022b7#32, 0xa0028293#32, 0x004b1313#32, 0x006282b3#32,
  0x00e2b023#32, 0x00f2b423#32, 0x01681333#32, 0x006bebb3#32, 0x001b0b13#32, 0xf78b4ce3#32,
  0x00001337#32, 0x00100293#32, 0x00040463#32, 0x00400293#32, 0x00829293#32, 0x00c49393#32,
  0x0072e2b3#32, 0x010a1393#32, 0x0072e2b3#32, 0x02ab9393#32, 0x0072e2b3#32, 0x00533023#32,
  0x01233423#32, 0x000023b7#32, 0xa0038393#32, 0x01030e13#32, 0x004c1e93#32, 0x0003bf03#32,
  0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xff8e8e93#32, 0xfe0e96e3#32, 0x18000593#32,
  0x00040463#32, 0x08000593#32, 0x00b30eb3#32, 0x000e3023#32, 0x008e0e13#32, 0xffde4ce3#32,
  0x00000293#32, 0x00030513#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x000013b7#32,
  0x20038393#32, 0x0003bb83#32, 0x0083bc03#32, 0x00000c93#32, 0x000a0d13#32, 0x00000b13#32,
  0x001b7293#32, 0xfff00593#32, 0x00028c63#32, 0x00249593#32, 0x00041463#32, 0x01458593#32,
  0x001b5293#32, 0x005585b3#32, 0x000a8513#32, 0x420000ef#32, 0x001a8a93#32, 0x00001337#32,
  0x001d7e13#32, 0x001d5d13#32, 0x001b0b13#32, 0x020e1063#32, 0x01733823#32, 0x01833c23#32,
  0x02e33023#32, 0x02f33423#32, 0x02ac9e93#32, 0x02b81f13#32, 0x01c0006f#32, 0x00e33823#32,
  0x00f33c23#32, 0x03733023#32, 0x03833423#32, 0x02a81e93#32, 0x02bc9f13#32, 0x00200293#32,
  0x00040463#32, 0x00500293#32, 0x00829293#32, 0x00c49393#32, 0x0072e2b3#32, 0x010d1393#32,
  0x0072e2b3#32, 0x01cb1393#32, 0x0072e2b3#32, 0x01d2e2b3#32, 0x01e2e2b3#32, 0x00533023#32,
  0x01233423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x000013b7#32, 0x20038393#32, 0x0003bb83#32,
  0x0083bc03#32, 0x0103bc83#32, 0x001b7293#32, 0x005cfcb3#32, 0xf13b4ce3#32, 0x000b8713#32,
  0x000c0793#32, 0x000c8813#32, 0x00013083#32, 0x00813b03#32, 0x01013b83#32, 0x01813c03#32,
  0x02013c83#32, 0x02813d03#32, 0x03010113#32, 0x00008067#32
]

private theorem verTreeCode_len : verTreeCode.length = 166 := rfl

set_option maxRecDepth 8000 in
private theorem verTreeCode_take_eq :
    (verifyImage.code.drop ((VR_PC_ver_tree.toNat - 0x1000) / 4)).take verTreeCode.length = verTreeCode := by
  change (verifyCode.drop 227).take 166 = verTreeCode
  rfl

theorem codeAt_verTree_verify : CodeAt verifyImage VR_PC_ver_tree verTreeCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verTreeCode_len]; decide) verTreeCode_take_eq

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_ofNat_shr_small {a k : Nat} (ha : a < 0x10000000) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) :=
  bv_ofNat_shr (lt_trans ha (by decide))

private theorem bv_ofNat_sub_small {a b : Nat} (hba : b ≤ a) (ha : a < 0x10000000) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  bv_ofNat_sub hba (lt_trans ha (by decide))

private theorem bv_ofNat_add_neg8_small {n : Nat} (hn : 8 ≤ n) (hhi : n < 0x10000000) :
    BitVec.ofNat 64 n + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (n - 8) :=
  bv_ofNat_add_neg8 hn (lt_trans hhi (by decide))

/-- Registers clobbered by `ver_tree` (caller-saved temps/args plus updated `s5 = x21`).
    All other registers (`ra`, `sp`, `gp`, `tp`, `s0..s4`, `a7`, `s6..s11`) are preserved. -/
def verTreeClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x28, .x29, .x30, .x31]

/-- Scratch memory touched by the body of `ver_tree` (excluding the stack frame):
    `HBUF [0x1000, 0x1180)`, `HOUT [0x1200, 0x1220)`, and `EBUF [0x1A00, 0x1B40)`. -/
def verTreeScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1A00, 0x1B40)]

/-- Full memory footprint of `ver_tree` including its 48-byte stack frame `[sp - 48, sp)`. -/
def verTreeMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1A00, 0x1B40), (sp.toNat - 48, sp.toNat)]


/-- Tight step upper bound for `ver_tree` (Wave 4B bipartite + 2-shape WCT). -/
def verTreeMaxSteps (isWct : Bool) (layer height sumV : Nat) : Nat :=
  19 + 65 * treeL isWct layer + 19 * sumV +
    (if isWct then 105 else 289) + 69 * height + 11

/-- Tight cycle upper bound for `ver_tree` (Wave 4B: ~8.8k WCT-A, ~7.7k WCT-B, ~77.6k HT). -/
def verTreeMaxCycles (isWct : Bool) (layer height sumV : Nat) : Nat :=
  19 + 65 * treeL isWct layer + 148 * sumV +
    (if isWct then 364 else 1068) + 198 * height + 11

theorem verTreeMem_aligned {sp : Word} (hal : sp.toNat % 8 = 0) (hlo : 48 ≤ sp.toNat) :
    ∀ rng ∈ verTreeMem sp, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl <;> omega

theorem verTreeScratchMem_aligned :
    ∀ rng ∈ verTreeScratchMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [verTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> decide

private theorem RegsPreserved.trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) :
    RegsPreserved c s u := fun r hr => (h₂ r hr).trans (h₁ r hr)

private theorem regsPreserved_mono {c₁ c₂ : List Reg} {s t : MachineState}
    (h : RegsPreserved c₁ s t) (hsub : ∀ r, r ∈ c₁ → r ∈ c₂) :
    RegsPreserved c₂ s t := fun r hr => h r (fun h1 => hr (hsub r h1))

private theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∃ rng₂ ∈ r₂, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro rng₁ hrng₁
  obtain ⟨rng₂, hrng₂, hlo, hhi⟩ := hsub rng₁ hrng₁
  have := ha rng₂ hrng₂
  omega

private theorem runChainMem_sub_scratch :
    ∀ rng₁ ∈ runChainMem, ∃ rng₂ ∈ verTreeScratchMem, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng₁ hrng₁
  simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng₁
  rcases hrng₁ with rfl | rfl
  · exact ⟨(0x1000, 0x1180), by simp [verTreeScratchMem], by omega, by omega⟩
  · exact ⟨(0x1200, 0x1220), by simp [verTreeScratchMem], by omega, by omega⟩

private theorem scratchMem_sub_verTreeMem (sp : Word) :
    ∀ rng₁ ∈ verTreeScratchMem, ∃ rng₂ ∈ verTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng₁ hrng₁
  simp only [verTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng₁
  rcases hrng₁ with rfl | rfl | rfl
  · exact ⟨(0x1000, 0x1180), by simp [verTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [verTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1A00, 0x1B40), by simp [verTreeMem], le_rfl, le_rfl⟩


private theorem sigNodeLoAt_of_scratch {s t : MachineState}
    (hmem : MemEqOutside verTreeScratchMem s t) {idx : Nat} (hidx : idx < TOTAL_NODES)
    {lo : BitVec 128} (h : SigNodeLoAt s idx lo) : SigNodeLoAt t idx lo := by
  have hlt8 : LAYOUT_SIG + OFF_NODES + 16 * idx + 8 < 0x1000 := by
    dsimp only [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at hidx ⊢; omega
  have hlt0 : LAYOUT_SIG + OFF_NODES + 16 * idx < 0x1000 := by omega
  have hbelow : ∀ n < 0x1000, ∀ rng ∈ verTreeScratchMem,
      (BitVec.ofNat 64 n).toNat < rng.1 ∨ rng.2 ≤ (BitVec.ofNat 64 n).toNat := by
    intro n hn rng hrng
    rw [bv_ofNat_toNat_small (by omega)]
    simp only [verTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> omega
  exact ⟨by rw [hmem _ (hbelow _ hlt0)]; exact h.1,
         by rw [hmem _ (hbelow _ hlt8)]; exact h.2⟩

private theorem sigHiBitAt_of_scratch {s t : MachineState}
    (hmem : MemEqOutside verTreeScratchMem s t) {bitIdx : Nat} (hbit : bitIdx < HI_BITS)
    {b : Bool} (h : SigHiBitAt s bitIdx b) : SigHiBitAt t bitIdx b := by
  have hlthi : LAYOUT_SIG + OFF_HI + bitIdx / 8 < 0x1000 := by
    dsimp only [LAYOUT_SIG, OFF_HI, HI_BITS] at hbit ⊢; omega
  unfold SigHiBitAt at h ⊢
  rw [hmem.getByte verTreeScratchMem_aligned _ (by
    intro rng hrng
    rw [bv_ofNat_toNat_small (by omega)]
    simp only [verTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> omega)]
  exact h

private theorem digits_of_scratch {s t : MachineState}
    (hmem : MemEqOutside verTreeScratchMem s t) {ci : Nat} (hci : ci < 20) :
    t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
  apply hmem.getByte verTreeScratchMem_aligned
  intro rng hrng
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (by omega)]
  simp only [verTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> omega

private theorem nodeHiBit_eq_and1 (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode a)) := by
  rw [nodeHiBit, nodeHi_ansNode]
  have h1 : (a.extractLsb' 128 64 &&& 1#64) = 0#64 ∨ (a.extractLsb' 128 64 &&& 1#64) = 1#64 := by
    cases hb : a.getLsbD 128
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
  have h1eq : (1 : Word) = 1#64 := rfl
  rcases h1 with h0 | h1
  · rw [h1eq, h0]; rfl
  · rw [h1eq, h1]; rfl

private theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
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

private theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]
  rfl

private theorem hiMaskOf_pair (l r : Node) :
    hiMaskOf [l, r] = nodeHiBit l + nodeHiBit r * 2 := by
  simp [hiMaskOf]

private theorem packHdr0_F_base (isWct : Bool) (layer leaf ci : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < 128) :
    ((((BitVec.ofNat 64 (if isWct then KIND_F_WCT else KIND_F_HT) <<< 8) |||
       (BitVec.ofNat 64 layer <<< 12)) |||
       (BitVec.ofNat 64 leaf <<< 16)) |||
       (BitVec.ofNat 64 ci <<< 28)) =
    packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0 := by
  set kf := if isWct then KIND_F_WCT else KIND_F_HT
  have hkf : kf < 16 := by cases isWct <;> decide
  rw [bv_ofNat_shl]
  have ha1 : kf * 2 ^ 8 < 2 ^ 12 := by
    calc kf * 2 ^ 8 ≤ 15 * 2 ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 12 := by norm_num
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : kf * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc kf * 2 ^ 8 + layer * 2 ^ 12 ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : kf * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28 := by
    calc kf * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16
        ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : ci * 2 ^ 28 < 2 ^ 64 := by
    calc ci * 2 ^ 28 ≤ 255 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, Nat.zero_add,
      Nat.mod_eq_of_lt hkf, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hci,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_leaf_or (isWct : Bool) (layer leaf : Nat) (es : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hes : es.length ≤ 20) :
    ((((BitVec.ofNat 64 (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) <<< 8) |||
       (BitVec.ofNat 64 layer <<< 12)) |||
       (BitVec.ofNat 64 leaf <<< 16)) |||
       (BitVec.ofNat 64 (hiMaskOf es) <<< 42)) =
    packHdr0 TAG_CIRCUIT (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) layer leaf 0 0 (hiMaskOf es) := by
  set kl := if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF
  have hkl : kl < 16 := by cases isWct <;> decide
  have hhm : hiMaskOf es < 2 ^ 20 :=
    (hiMaskOf_lt_pow es).trans_le (Nat.pow_le_pow_right (by decide) hes)
  rw [bv_ofNat_shl]
  have ha1 : kl * 2 ^ 8 < 2 ^ 12 := by
    calc kl * 2 ^ 8 ≤ 15 * 2 ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 12 := by norm_num
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : kl * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc kl * 2 ^ 8 + layer * 2 ^ 12 ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 := by gcongr <;> omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : kl * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 42 := by
    calc kl * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16
        ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 42 := by norm_num
  have hb3 : hiMaskOf es * 2 ^ 42 < 2 ^ 64 := by
    calc hiMaskOf es * 2 ^ 42 ≤ (2 ^ 20 - 1) * 2 ^ 42 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, Nat.zero_add,
      Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hhm,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_H_or (isWct : Bool) (layer nidx lvl : Nat) (left right : Node)
    (hl : layer < 16) (hn : nidx < 4096) (hlv : lvl < 128) :
    ((((((BitVec.ofNat 64 (if isWct then KIND_H_WCT else KIND_H_HT) <<< 8) |||
       (BitVec.ofNat 64 layer <<< 12)) |||
       (BitVec.ofNat 64 nidx <<< 16)) |||
       (BitVec.ofNat 64 lvl <<< 28)) |||
       (BitVec.ofNat 64 (nodeHiBit left) <<< 42)) |||
       (BitVec.ofNat 64 (nodeHiBit right) <<< 43)) =
    packHdr0 TAG_CIRCUIT (if isWct then KIND_H_WCT else KIND_H_HT) layer nidx lvl 0 (hiMaskOf [left, right]) := by
  set kh := if isWct then KIND_H_WCT else KIND_H_HT
  have hkh : kh < 16 := by cases isWct <;> decide
  have hbl : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hbr : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  rw [bv_ofNat_shl]
  have ha1 : kh * 2 ^ 8 < 2 ^ 12 := by
    calc kh * 2 ^ 8 ≤ 15 * 2 ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 12 := by norm_num
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : kh * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc kh * 2 ^ 8 + layer * 2 ^ 12 ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 := by gcongr <;> omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : nidx * 2 ^ 16 < 2 ^ 64 := by
    calc nidx * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : kh * 2 ^ 8 + layer * 2 ^ 12 + nidx * 2 ^ 16 < 2 ^ 28 := by
    calc kh * 2 ^ 8 + layer * 2 ^ 12 + nidx * 2 ^ 16
        ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : lvl * 2 ^ 28 < 2 ^ 64 := by
    calc lvl * 2 ^ 28 ≤ 255 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have ha4 : kh * 2 ^ 8 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28 < 2 ^ 42 := by
    calc kh * 2 ^ 8 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28
        ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 255 * 2 ^ 28 := by gcongr <;> omega
      _ < 2 ^ 42 := by norm_num
  have hb4 : nodeHiBit left * 2 ^ 42 < 2 ^ 64 := by
    calc nodeHiBit left * 2 ^ 42 ≤ 1 * 2 ^ 42 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  have ha5 : kh * 2 ^ 8 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28 + nodeHiBit left * 2 ^ 42 < 2 ^ 43 := by
    calc kh * 2 ^ 8 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28 + nodeHiBit left * 2 ^ 42
        ≤ 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 255 * 2 ^ 28 + 1 * 2 ^ 42 := by gcongr <;> omega
      _ < 2 ^ 43 := by norm_num
  have hb5 : nodeHiBit right * 2 ^ 43 < 2 ^ 64 := by
    calc nodeHiBit right * 2 ^ 43 ≤ 1 * 2 ^ 43 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha5 (by decide) hb5]
  rw [hiMaskOf_pair]
  unfold packHdr0
  have hhm : nodeHiBit left + nodeHiBit right * 2 < 2 ^ 20 := by
    calc nodeHiBit left + nodeHiBit right * 2 ≤ 1 + 1 * 2 := by omega
      _ < 2 ^ 20 := by norm_num
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, Nat.zero_add,
      Nat.mod_eq_of_lt hkh, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlv,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hhm]
  apply congrArg (BitVec.ofNat 64)
  have h43 : (2 : Nat) ^ 43 = 2 * 2 ^ 42 := by
    rw [show (43 : Nat) = 42 + 1 from rfl, pow_succ, Nat.mul_comm]
  rw [h43, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (nodeHiBit right) 2]


private theorem ansNodeParity_hi_and (lvl : Nat) (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& (BitVec.ofNat 64 lvl &&& 1#64)) =
      BitVec.ofNat 64 (nodeHiBit (ansNodeParity (lvl % 2 == 1) a)) := by
  have hand1 : (BitVec.ofNat 64 lvl &&& 1#64) = if lvl % 2 = 1 then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd lvl (Nat.pow_dvd_pow 2 (by decide))]
    by_cases h : lvl % 2 = 1
    · simp [h]
    · have h0 : lvl % 2 = 0 := by omega
      simp [h0]
  rw [hand1]
  by_cases h : lvl % 2 = 1
  · simp only [h, ↓reduceIte, beq_self_eq_true, ansNodeParity]
    exact nodeHiBit_eq_and1 a
  · have hb : (lvl % 2 == 1) = false := by simp [h]
    simp only [h, ↓reduceIte, hb, ansNodeParity, Bool.false_eq_true, nodeHiBit]
    rw [nodeHi_ansNode128]
    apply BitVec.eq_of_toNat_eq; simp

private theorem treeL_bounds (isWct : Bool) (layer : Nat) :
    1 ≤ treeL isWct layer ∧ treeL isWct layer ≤ 20 := by
  cases isWct <;> (try by_cases h2 : layer < 2) <;>
    simp [treeL, wctLc, WCT_LC_A, WCT_LC_B, HT_L, *]

private theorem treeMaxStep_props (isWct : Bool) (layer : Nat) :
    treeMaxStep isWct layer ≤ 71 ∧ treeMaxStep isWct layer % 2 = 1 := by
  cases isWct <;> (try by_cases h2 : layer < 2) <;>
    simp [treeMaxStep, wctWc, WCT_WC_A, WCT_WC_B, HT_W, *]

/-! ============================================================================
    SECTION 2: Symbolic Basic Blocks of `ver_tree` (166 words)
    ============================================================================ -/

private def vtBlkPrologue0   : List (BitVec 32) := (verTreeCode.drop 0).take 13
private def vtBlkPrologue1   : List (BitVec 32) := (verTreeCode.drop 13).take 4
private def vtBlkPrologue2   : List (BitVec 32) := (verTreeCode.drop 17).take 2
private def vtBlkCh0         : List (BitVec 32) := (verTreeCode.drop 19).take 3
private def vtBlkCh1         : List (BitVec 32) := (verTreeCode.drop 23).take 4
private def vtBlkCh1Odd      : List (BitVec 32) := (verTreeCode.drop 27).take 2
private def vtBlkCh2         : List (BitVec 32) := (verTreeCode.drop 29).take 1
private def vtBlkCh3         : List (BitVec 32) := (verTreeCode.drop 31).take 3
private def vtBlkCh3Wct      : List (BitVec 32) := (verTreeCode.drop 34).take 1
private def vtBlkCh4         : List (BitVec 32) := (verTreeCode.drop 35).take 8
private def vtBlkCh5         : List (BitVec 32) := (verTreeCode.drop 44).take 10
private def vtBlkLeaf0       : List (BitVec 32) := (verTreeCode.drop 54).take 3
private def vtBlkLeaf0Wct    : List (BitVec 32) := (verTreeCode.drop 57).take 1
private def vtBlkLeaf1       : List (BitVec 32) := (verTreeCode.drop 58).take 13
private def vtBlkLeafCp      : List (BitVec 32) := (verTreeCode.drop 71).take 6
private def vtBlkLeafLen0    : List (BitVec 32) := (verTreeCode.drop 77).take 2
private def vtBlkLeafLen0Wct : List (BitVec 32) := (verTreeCode.drop 79).take 1
private def vtBlkLeafLen1    : List (BitVec 32) := (verTreeCode.drop 80).take 1
private def vtBlkLeafZp      : List (BitVec 32) := (verTreeCode.drop 81).take 3
private def vtBlkLeafPre     : List (BitVec 32) := (verTreeCode.drop 84).take 4
private def vtBlkLeafPost    : List (BitVec 32) := (verTreeCode.drop 89).take 7
private def vtBlkAuth0       : List (BitVec 32) := (verTreeCode.drop 96).take 3
private def vtBlkAuth0Odd0   : List (BitVec 32) := (verTreeCode.drop 99).take 2
private def vtBlkAuth0OddHt  : List (BitVec 32) := (verTreeCode.drop 101).take 1
private def vtBlkAuth0Odd1   : List (BitVec 32) := (verTreeCode.drop 102).take 2
private def vtBlkAuth0Call   : List (BitVec 32) := (verTreeCode.drop 104).take 1
private def vtBlkAuth1       : List (BitVec 32) := (verTreeCode.drop 106).take 6
private def vtBlkAuthLeft    : List (BitVec 32) := (verTreeCode.drop 112).take 7
private def vtBlkAuthRight   : List (BitVec 32) := (verTreeCode.drop 119).take 6
private def vtBlkAuthHdr0    : List (BitVec 32) := (verTreeCode.drop 125).take 2
private def vtBlkAuthHdr0Wct : List (BitVec 32) := (verTreeCode.drop 127).take 1
private def vtBlkAuthPre     : List (BitVec 32) := (verTreeCode.drop 128).take 18
private def vtBlkAuthPost    : List (BitVec 32) := (verTreeCode.drop 147).take 8
private def vtBlkEpilogue    : List (BitVec 32) := (verTreeCode.drop 155).take 10

shrincs_block vtSymPrologue0   := symRun {} vtBlkPrologue0   0x1000#64 16
shrincs_block vtSymPrologue1   := symRun {} vtBlkPrologue1   0x1000#64 8
shrincs_block vtSymPrologue2   := symRun {} vtBlkPrologue2   0x1000#64 8
shrincs_block vtSymCh0         := symRun {} vtBlkCh0         0x1000#64 8
shrincs_block vtSymCh1         := symRun {} vtBlkCh1         0x1000#64 8
shrincs_block vtSymCh1Odd      := symRun {} vtBlkCh1Odd      0x1000#64 8
shrincs_block vtSymCh2         := symRun {} vtBlkCh2         0x1000#64 8
shrincs_block vtSymCh3         := symRun {} vtBlkCh3         0x1000#64 8
shrincs_block vtSymCh3Wct      := symRun {} vtBlkCh3Wct      0x1000#64 8
shrincs_block vtSymCh4         := symRun {} vtBlkCh4         0x1000#64 16
shrincs_block vtSymCh5         := symRun {} vtBlkCh5         0x1000#64 16
shrincs_block vtSymLeaf0       := symRun {} vtBlkLeaf0       0x1000#64 8
shrincs_block vtSymLeaf0Wct    := symRun {} vtBlkLeaf0Wct    0x1000#64 8
shrincs_block vtSymLeaf1       := symRun {} vtBlkLeaf1       0x1000#64 16
shrincs_block vtSymLeafCp      := symRun {} vtBlkLeafCp      0x1000#64 16
shrincs_block vtSymLeafLen0    := symRun {} vtBlkLeafLen0    0x1000#64 8
shrincs_block vtSymLeafLen0Wct := symRun {} vtBlkLeafLen0Wct 0x1000#64 8
shrincs_block vtSymLeafLen1    := symRun {} vtBlkLeafLen1    0x1000#64 8
shrincs_block vtSymLeafZp      := symRun {} vtBlkLeafZp      0x1000#64 8
shrincs_block vtSymLeafPre     := symRun {} vtBlkLeafPre     0x1000#64 8
shrincs_block vtSymLeafPost    := symRun {} vtBlkLeafPost    0x1000#64 16
shrincs_block vtSymAuth0       := symRun {} vtBlkAuth0       0x1000#64 8
shrincs_block vtSymAuth0Odd0   := symRun {} vtBlkAuth0Odd0   0x1000#64 8
shrincs_block vtSymAuth0OddHt  := symRun {} vtBlkAuth0OddHt  0x1000#64 8
shrincs_block vtSymAuth0Odd1   := symRun {} vtBlkAuth0Odd1   0x1000#64 8
shrincs_block vtSymAuth0Call   := symRun {} vtBlkAuth0Call   0x1000#64 8
shrincs_block vtSymAuth1       := symRun {} vtBlkAuth1       0x1000#64 16
shrincs_block vtSymAuthLeft    := symRun {} vtBlkAuthLeft    0x1000#64 16
shrincs_block vtSymAuthRight   := symRun {} vtBlkAuthRight   0x1000#64 16
shrincs_block vtSymAuthHdr0    := symRun {} vtBlkAuthHdr0    0x1000#64 8
shrincs_block vtSymAuthHdr0Wct := symRun {} vtBlkAuthHdr0Wct 0x1000#64 8
shrincs_block vtSymAuthPre     := symRun {} vtBlkAuthPre     0x1000#64 24
shrincs_block vtSymAuthPost    := symRun {} vtBlkAuthPost    0x1000#64 16
shrincs_block vtSymEpilogue    := symRun {} vtBlkEpilogue    0x1000#64 16

private theorem vtIndepPrologue0   : allPcIndep vtBlkPrologue0   = true := rfl
private theorem vtIndepPrologue1   : allPcIndep vtBlkPrologue1   = true := rfl
private theorem vtIndepPrologue2   : allPcIndep vtBlkPrologue2   = true := rfl
private theorem vtIndepCh0         : allPcIndep vtBlkCh0         = true := rfl
private theorem vtIndepCh1         : allPcIndep vtBlkCh1         = true := rfl
private theorem vtIndepCh1Odd      : allPcIndep vtBlkCh1Odd      = true := rfl
private theorem vtIndepCh2         : allPcIndep vtBlkCh2         = true := rfl
private theorem vtIndepCh3         : allPcIndep vtBlkCh3         = true := rfl
private theorem vtIndepCh3Wct      : allPcIndep vtBlkCh3Wct      = true := rfl
private theorem vtIndepCh4         : allPcIndep vtBlkCh4         = true := rfl
private theorem vtIndepCh5         : allPcIndep vtBlkCh5         = true := rfl
private theorem vtIndepLeaf0       : allPcIndep vtBlkLeaf0       = true := rfl
private theorem vtIndepLeaf0Wct    : allPcIndep vtBlkLeaf0Wct    = true := rfl
private theorem vtIndepLeaf1       : allPcIndep vtBlkLeaf1       = true := rfl
private theorem vtIndepLeafCp      : allPcIndep vtBlkLeafCp      = true := rfl
private theorem vtIndepLeafLen0    : allPcIndep vtBlkLeafLen0    = true := rfl
private theorem vtIndepLeafLen0Wct : allPcIndep vtBlkLeafLen0Wct = true := rfl
private theorem vtIndepLeafLen1    : allPcIndep vtBlkLeafLen1    = true := rfl
private theorem vtIndepLeafZp      : allPcIndep vtBlkLeafZp      = true := rfl
private theorem vtIndepLeafPre     : allPcIndep vtBlkLeafPre     = true := rfl
private theorem vtIndepLeafPost    : allPcIndep vtBlkLeafPost    = true := rfl
private theorem vtIndepAuth0       : allPcIndep vtBlkAuth0       = true := rfl
private theorem vtIndepAuth0Odd0   : allPcIndep vtBlkAuth0Odd0   = true := rfl
private theorem vtIndepAuth0OddHt  : allPcIndep vtBlkAuth0OddHt  = true := rfl
private theorem vtIndepAuth0Odd1   : allPcIndep vtBlkAuth0Odd1   = true := rfl
private theorem vtIndepAuth0Call   : allPcIndep vtBlkAuth0Call   = true := rfl
private theorem vtIndepAuth1       : allPcIndep vtBlkAuth1       = true := rfl
private theorem vtIndepAuthLeft    : allPcIndep vtBlkAuthLeft    = true := rfl
private theorem vtIndepAuthRight   : allPcIndep vtBlkAuthRight   = true := rfl
private theorem vtIndepAuthHdr0    : allPcIndep vtBlkAuthHdr0    = true := rfl
private theorem vtIndepAuthHdr0Wct : allPcIndep vtBlkAuthHdr0Wct = true := rfl
private theorem vtIndepAuthPre     : allPcIndep vtBlkAuthPre     = true := rfl
private theorem vtIndepAuthPost    : allPcIndep vtBlkAuthPost    = true := rfl
private theorem vtIndepEpilogue    : allPcIndep vtBlkEpilogue    = true := rfl

private theorem vtPresPrologue0   : regFilePreserved [.x2, .x22, .x23, .x24, .x25, .x26] vtSymPrologue0.res.st.regs = true := rfl
private theorem vtPresPrologue1   : regFilePreserved [.x5, .x24, .x25] vtSymPrologue1.res.st.regs = true := rfl
private theorem vtPresPrologue2   : regFilePreserved [.x24, .x25] vtSymPrologue2.res.st.regs = true := rfl
private theorem vtPresCh0         : regFilePreserved [.x5] vtSymCh0.res.st.regs = true := rfl
private theorem vtPresCh1         : regFilePreserved [.x5, .x11, .x12] vtSymCh1.res.st.regs = true := rfl
private theorem vtPresCh1Odd      : regFilePreserved [.x11, .x26] vtSymCh1Odd.res.st.regs = true := rfl
private theorem vtPresCh2         : regFilePreserved [.x10] vtSymCh2.res.st.regs = true := rfl
private theorem vtPresCh3         : regFilePreserved [.x10, .x21] vtSymCh3.res.st.regs = true := rfl
private theorem vtPresCh3Wct      : regFilePreserved [.x10] vtSymCh3Wct.res.st.regs = true := rfl
private theorem vtPresCh4         : regFilePreserved [.x5, .x10, .x11] vtSymCh4.res.st.regs = true := rfl
private theorem vtPresCh5         : regFilePreserved [.x5, .x6, .x22, .x23] vtSymCh5.res.st.regs = true := rfl
private theorem vtPresLeaf0       : regFilePreserved [.x5, .x6] vtSymLeaf0.res.st.regs = true := rfl
private theorem vtPresLeaf0Wct    : regFilePreserved [.x5] vtSymLeaf0Wct.res.st.regs = true := rfl
private theorem vtPresLeaf1       : regFilePreserved [.x5, .x7, .x28, .x29] vtSymLeaf1.res.st.regs = true := rfl
private theorem vtPresLeafCp      : regFilePreserved [.x7, .x28, .x29, .x30] vtSymLeafCp.res.st.regs = true := rfl
private theorem vtPresLeafLen0    : regFilePreserved [.x11] vtSymLeafLen0.res.st.regs = true := rfl
private theorem vtPresLeafLen0Wct : regFilePreserved [.x11] vtSymLeafLen0Wct.res.st.regs = true := rfl
private theorem vtPresLeafLen1    : regFilePreserved [.x29] vtSymLeafLen1.res.st.regs = true := rfl
private theorem vtPresLeafZp      : regFilePreserved [.x28] vtSymLeafZp.res.st.regs = true := rfl
private theorem vtPresLeafPre     : regFilePreserved [.x5, .x10, .x12] vtSymLeafPre.res.st.regs = true := rfl
private theorem vtPresLeafPost    : regFilePreserved [.x7, .x22, .x23, .x24, .x25, .x26] vtSymLeafPost.res.st.regs = true := rfl
private theorem vtPresAuth0       : regFilePreserved [.x5, .x11] vtSymAuth0.res.st.regs = true := rfl
private theorem vtPresAuth0Odd0   : regFilePreserved [.x11] vtSymAuth0Odd0.res.st.regs = true := rfl
private theorem vtPresAuth0OddHt  : regFilePreserved [.x11] vtSymAuth0OddHt.res.st.regs = true := rfl
private theorem vtPresAuth0Odd1   : regFilePreserved [.x5, .x11] vtSymAuth0Odd1.res.st.regs = true := rfl
private theorem vtPresAuth0Call   : regFilePreserved [.x10] vtSymAuth0Call.res.st.regs = true := rfl
private theorem vtPresAuth1       : regFilePreserved [.x6, .x21, .x22, .x26, .x28] vtSymAuth1.res.st.regs = true := rfl
private theorem vtPresAuthLeft    : regFilePreserved [.x29, .x30] vtSymAuthLeft.res.st.regs = true := rfl
private theorem vtPresAuthRight   : regFilePreserved [.x29, .x30] vtSymAuthRight.res.st.regs = true := rfl
private theorem vtPresAuthHdr0    : regFilePreserved [.x5] vtSymAuthHdr0.res.st.regs = true := rfl
private theorem vtPresAuthHdr0Wct : regFilePreserved [.x5] vtSymAuthHdr0Wct.res.st.regs = true := rfl
private theorem vtPresAuthPre     : regFilePreserved [.x5, .x7, .x10, .x11, .x12] vtSymAuthPre.res.st.regs = true := rfl
private theorem vtPresAuthPost    : regFilePreserved [.x5, .x7, .x23, .x24, .x25] vtSymAuthPost.res.st.regs = true := rfl
private theorem vtPresEpilogue    : regFilePreserved [.x1, .x2, .x14, .x15, .x16, .x22, .x23, .x24, .x25, .x26] vtSymEpilogue.res.st.regs = true := rfl

private theorem vtMemNilPrologue1   : vtSymPrologue1.res.st.mem = [] := rfl
private theorem vtMemNilPrologue2   : vtSymPrologue2.res.st.mem = [] := rfl
private theorem vtMemNilCh0         : vtSymCh0.res.st.mem = [] := rfl
private theorem vtMemNilCh1         : vtSymCh1.res.st.mem = [] := rfl
private theorem vtMemNilCh1Odd      : vtSymCh1Odd.res.st.mem = [] := rfl
private theorem vtMemNilCh2         : vtSymCh2.res.st.mem = [] := rfl
private theorem vtMemNilCh3         : vtSymCh3.res.st.mem = [] := rfl
private theorem vtMemNilCh3Wct      : vtSymCh3Wct.res.st.mem = [] := rfl
private theorem vtMemNilCh4         : vtSymCh4.res.st.mem = [] := rfl
private theorem vtMemNilLeaf0       : vtSymLeaf0.res.st.mem = [] := rfl
private theorem vtMemNilLeaf0Wct    : vtSymLeaf0Wct.res.st.mem = [] := rfl
private theorem vtMemNilLeafLen0    : vtSymLeafLen0.res.st.mem = [] := rfl
private theorem vtMemNilLeafLen0Wct : vtSymLeafLen0Wct.res.st.mem = [] := rfl
private theorem vtMemNilLeafLen1    : vtSymLeafLen1.res.st.mem = [] := rfl
private theorem vtMemNilLeafPre     : vtSymLeafPre.res.st.mem = [] := rfl
private theorem vtMemNilLeafPost    : vtSymLeafPost.res.st.mem = [] := rfl
private theorem vtMemNilAuth0       : vtSymAuth0.res.st.mem = [] := rfl
private theorem vtMemNilAuth0Odd0   : vtSymAuth0Odd0.res.st.mem = [] := rfl
private theorem vtMemNilAuth0OddHt  : vtSymAuth0OddHt.res.st.mem = [] := rfl
private theorem vtMemNilAuth0Odd1   : vtSymAuth0Odd1.res.st.mem = [] := rfl
private theorem vtMemNilAuth0Call   : vtSymAuth0Call.res.st.mem = [] := rfl
private theorem vtMemNilAuth1       : vtSymAuth1.res.st.mem = [] := rfl
private theorem vtMemNilAuthHdr0    : vtSymAuthHdr0.res.st.mem = [] := rfl
private theorem vtMemNilAuthHdr0Wct : vtSymAuthHdr0Wct.res.st.mem = [] := rfl
private theorem vtMemNilAuthPost    : vtSymAuthPost.res.st.mem = [] := rfl
private theorem vtMemNilEpilogue    : vtSymEpilogue.res.st.mem = [] := rfl

private theorem decode_jal_ch_rsn :
    decodeInstruction 0x54c000ef#32 = some (.base (.JAL .x1 0x54c#21)) := rfl
private theorem decode_jal_ch_rc :
    decodeInstruction 0x1ec000ef#32 = some (.base (.JAL .x1 0x1ec#21)) := rfl
private theorem decode_jal_auth_rsn :
    decodeInstruction 0x420000ef#32 = some (.base (.JAL .x1 0x420#21)) := rfl
private theorem decode_lbu_x13_x5_0 :
    decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl

/-! ============================================================================
    SECTION 3: Phase A (Prologue) and Phase E (Epilogue)
    ============================================================================ -/

private theorem stackSlot_toNat_aux {spn c m k : Nat} (hlo : 48 ≤ spn) (hlt : spn < m)
    (hc : c + 48 = m) (hk : k ≤ 40) :
    ((spn + c) % m + k) % m = spn - 48 + k := by
  have h1 : spn + c = (spn - 48) + m := by omega
  have hlt1 : spn - 48 < m := by omega
  have hlt2 : spn - 48 + k < m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

private theorem stackSlot_toNat {sp : Word} (hlo : 48 ≤ sp.toNat) (k : Nat) (hk : k ≤ 40) :
    (sp + 0xffffffffffffffd0#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := by
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_small (by omega : k < 0x10000000)]
  exact stackSlot_toNat_aux hlo sp.isLt (c := (0xffffffffffffffd0#64 : Word).toNat) (by decide) hk

private theorem add_const_ne (x c₁ c₂ : Word) (h : c₁ ≠ c₂) : x + c₁ ≠ x + c₂ := by
  intro heq; apply h
  have := congrArg (fun w => w - x) heq
  simpa [BitVec.add_comm] using this

private theorem sp_off8 (sp : Word)  : sp + 0xffffffffffffffd0#64 + 8#64  = sp + 0xffffffffffffffd8#64 := by rw [BitVec.add_assoc]; rfl
private theorem sp_off16 (sp : Word) : sp + 0xffffffffffffffd0#64 + 16#64 = sp + 0xffffffffffffffe0#64 := by rw [BitVec.add_assoc]; rfl
private theorem sp_off24 (sp : Word) : sp + 0xffffffffffffffd0#64 + 24#64 = sp + 0xffffffffffffffe8#64 := by rw [BitVec.add_assoc]; rfl
private theorem sp_off32 (sp : Word) : sp + 0xffffffffffffffd0#64 + 32#64 = sp + 0xfffffffffffffff0#64 := by rw [BitVec.add_assoc]; rfl
private theorem sp_off40 (sp : Word) : sp + 0xffffffffffffffd0#64 + 40#64 = sp + 0xfffffffffffffff8#64 := by rw [BitVec.add_assoc]; rfl


private theorem vtPrologue_spec (isWct : Bool) (layer chainHiBase : Nat) (hl : layer < 16)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_tree)
    (hs0 : s.getReg .x8 = if isWct then 1#64 else 0#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 chainHiBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 48 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ (kP : Nat) (t : MachineState),
      kP ≤ 19 ∧
      Steps verifyImage s kP kP t ∧
      t.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffd0#64 ∧
      t.getReg .x22 = 0#64 ∧
      t.getReg .x23 = 0#64 ∧
      t.getReg .x24 = BitVec.ofNat 64 (treeL isWct layer) ∧
      t.getReg .x25 = BitVec.ofNat 64 (treeMaxStep isWct layer) ∧
      t.getReg .x26 = BitVec.ofNat 64 chainHiBase ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64) = s.getReg .x1 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 16#64) = s.getReg .x23 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 24#64) = s.getReg .x24 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 32#64) = s.getReg .x25 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 40#64) = s.getReg .x26 ∧
      RegsPreserved [.x2, .x5, .x22, .x23, .x24, .x25, .x26] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s t := by
  have hsub0 : CodeAt verifyImage VR_PC_ver_tree vtBlkPrologue0 := by
    simpa [vtBlkPrologue0] using CodeAt.sub codeAt_verTree_verify 0 13 (by rw [verTreeCode_len]; decide)
  have hsub1 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 13)) vtBlkPrologue1 :=
    CodeAt.sub codeAt_verTree_verify 13 4 (by rw [verTreeCode_len]; decide)
  have hsub2 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 17)) vtBlkPrologue2 :=
    CodeAt.sub codeAt_verTree_verify 17 2 (by rw [verTreeCode_len]; decide)
  have hsp_valid : ∀ k ∈ ([0, 8, 16, 24, 32, 40] : List Nat),
      accessValid (s.getReg .x2 + 0xffffffffffffffd0#64 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkle : k ≤ 40 ∧ k % 8 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact accessValid_of_nat _ 8
      (by rw [stackSlot_toNat hsp_lo k hkle.1]; omega)
      (by rw [stackSlot_toNat hsp_lo k hkle.1]; omega)
  have hobl0 : vtSymPrologue0.res.obligs s := by
    simp only [Result.obligs, vtSymPrologue0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← sp_off40]; exact hsp_valid 40 (by simp)
    · rw [← sp_off32]; exact hsp_valid 32 (by simp)
    · rw [← sp_off24]; exact hsp_valid 24 (by simp)
    · rw [← sp_off16]; exact hsp_valid 16 (by simp)
    · rw [← sp_off8];  exact hsp_valid 8 (by simp)
    · simpa using hsp_valid 0 (by simp)
  have hst0 : Steps verifyImage s 13 13 _ := symRun_reloc vtSymPrologue0 vtIndepPrologue0 hsub0 s hpc hobl0
  set s1 := vtSymPrologue0.res.st.toState s (vtSymPrologue0.res.pc.eval s + (VR_PC_ver_tree - 0x1000#64))
  have hregs0 : RegsPreserved [.x2, .x22, .x23, .x24, .x25, .x26] s s1 := SymState.regsPreserved vtPresPrologue0 s _
  have hs1_sp : s1.getReg .x2 = s.getReg .x2 + 0xffffffffffffffd0#64 := by
    simp [s1, vtSymPrologue0.res, RegFile.get, E.eval, BinOp.eval]
  have hs1_22 : s1.getReg .x22 = 0#64 := by simp [s1, vtSymPrologue0.res, RegFile.get, E.eval]
  have hs1_23 : s1.getReg .x23 = 0#64 := by simp [s1, vtSymPrologue0.res, RegFile.get, E.eval]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 HT_L := by simp [s1, vtSymPrologue0.res, RegFile.get, E.eval, HT_L]
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 (HT_W - 1) := by simp [s1, vtSymPrologue0.res, RegFile.get, E.eval, HT_W]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 chainHiBase := by
    simp [s1, vtSymPrologue0.res, RegFile.get, E.eval, ha0]
  have hs1_mem : ∀ a, s1.getMem a = memEval s vtSymPrologue0.res.st.mem a :=
    fun a => SymState.toState_getMem _ _ _ a
  have hm0 : s1.getMem (s.getReg .x2 + 0xffffffffffffffd0#64) = s.getReg .x1 := by
    have h40 := add_const_ne (s.getReg .x2) 0xffffffffffffffd0#64 0xfffffffffffffff8#64 (by decide)
    have h32 := add_const_ne (s.getReg .x2) 0xffffffffffffffd0#64 0xfffffffffffffff0#64 (by decide)
    have h24 := add_const_ne (s.getReg .x2) 0xffffffffffffffd0#64 0xffffffffffffffe8#64 (by decide)
    have h16 := add_const_ne (s.getReg .x2) 0xffffffffffffffd0#64 0xffffffffffffffe0#64 (by decide)
    have h8  := add_const_ne (s.getReg .x2) 0xffffffffffffffd0#64 0xffffffffffffffd8#64 (by decide)
    rw [hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, h40, h32, h24, h16, h8, ↓reduceIte]
  have hm8 : s1.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 8#64) = s.getReg .x22 := by
    have h40 := add_const_ne (s.getReg .x2) 0xffffffffffffffd8#64 0xfffffffffffffff8#64 (by decide)
    have h32 := add_const_ne (s.getReg .x2) 0xffffffffffffffd8#64 0xfffffffffffffff0#64 (by decide)
    have h24 := add_const_ne (s.getReg .x2) 0xffffffffffffffd8#64 0xffffffffffffffe8#64 (by decide)
    have h16 := add_const_ne (s.getReg .x2) 0xffffffffffffffd8#64 0xffffffffffffffe0#64 (by decide)
    rw [sp_off8, hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, h40, h32, h24, h16, ↓reduceIte]
  have hm16 : s1.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 16#64) = s.getReg .x23 := by
    have h40 := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xfffffffffffffff8#64 (by decide)
    have h32 := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xfffffffffffffff0#64 (by decide)
    have h24 := add_const_ne (s.getReg .x2) 0xffffffffffffffe0#64 0xffffffffffffffe8#64 (by decide)
    rw [sp_off16, hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, h40, h32, h24, ↓reduceIte]
  have hm24 : s1.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 24#64) = s.getReg .x24 := by
    have h40 := add_const_ne (s.getReg .x2) 0xffffffffffffffe8#64 0xfffffffffffffff8#64 (by decide)
    have h32 := add_const_ne (s.getReg .x2) 0xffffffffffffffe8#64 0xfffffffffffffff0#64 (by decide)
    rw [sp_off24, hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, h40, h32, ↓reduceIte]
  have hm32 : s1.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 32#64) = s.getReg .x25 := by
    have h40 := add_const_ne (s.getReg .x2) 0xfffffffffffffff0#64 0xfffffffffffffff8#64 (by decide)
    rw [sp_off32, hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, h40, ↓reduceIte]
  have hm40 : s1.getMem (s.getReg .x2 + 0xffffffffffffffd0#64 + 40#64) = s.getReg .x26 := by
    rw [sp_off40, hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, ↓reduceIte]
  have hmem0 : MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s s1 := by
    intro a ha
    have hout := ha ((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat) (by simp)
    have hne : ∀ k ∈ ([0, 8, 16, 24, 32, 40] : List Nat),
        a ≠ s.getReg .x2 + 0xffffffffffffffd0#64 + BitVec.ofNat 64 k := by
      intro k hk heq
      have hkle : k ≤ 40 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rw [heq, stackSlot_toNat hsp_lo k hkle] at hout; omega
    have h0  : a ≠ s.getReg .x2 + 0xffffffffffffffd0#64 := by simpa using hne 0 (by simp)
    have h8  : a ≠ s.getReg .x2 + 0xffffffffffffffd8#64 := by rw [← sp_off8];  exact hne 8 (by simp)
    have h16 : a ≠ s.getReg .x2 + 0xffffffffffffffe0#64 := by rw [← sp_off16]; exact hne 16 (by simp)
    have h24 : a ≠ s.getReg .x2 + 0xffffffffffffffe8#64 := by rw [← sp_off24]; exact hne 24 (by simp)
    have h32 : a ≠ s.getReg .x2 + 0xfffffffffffffff0#64 := by rw [← sp_off32]; exact hne 32 (by simp)
    have h40 : a ≠ s.getReg .x2 + 0xfffffffffffffff8#64 := by rw [← sp_off40]; exact hne 40 (by simp)
    rw [hs1_mem]
    simp only [vtSymPrologue0.res, memEval, Addr.eval, E.eval, h0, h8, h16, h24, h32, h40, ↓reduceIte]
  cases isWct with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, treeL, treeMaxStep] at hs0 ⊢
    have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, vtSymPrologue0.res, E.eval, CmpOp.eval, hs0,
        beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 VR_PC_ver_tree 0x4c#64
    exact ⟨13, s1, by omega, hst0, hpc1, hs1_sp, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26,
      hm0, hm8, hm16, hm24, hm32, hm40, regsPreserved_mono hregs0 (by decide), hmem0⟩
  | true =>
    simp only [↓reduceIte, treeL, treeMaxStep] at hs0 ⊢
    have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 13) := by
      simp only [s1, SymState.toState_pc, vtSymPrologue0.res, E.eval, CmpOp.eval, hs0]
      exact bv_reloc_pc0 VR_PC_ver_tree 0x34#64
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregs0 .x9 (by decide), hs1]
    have hst1 : Steps verifyImage s1 4 4 _ := symRun_reloc vtSymPrologue1 vtIndepPrologue1 hsub1 s1 hpc1 trivial
    set s2 := vtSymPrologue1.res.st.toState s1
      (vtSymPrologue1.res.pc.eval s1 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x24, .x25] s1 s2 := SymState.regsPreserved vtPresPrologue1 s1 _
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vtMemNilPrologue1 s1 _
    have hslt2 : BitVec.slt (BitVec.ofNat 64 layer) 2#64 = decide (layer < 2) := by
      rw [show (2#64 : Word) = BitVec.ofNat 64 2 by rfl]
      exact bv_ofNat_slt_small (by omega) (by decide)
    by_cases hlt2 : layer < 2
    · have hpc2 : s2.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19) := by
        simp only [s2, SymState.toState_pc, vtSymPrologue1.res, E.eval, CmpOp.eval, hs1_9,
          hslt2, hlt2, decide_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 13)) 0x18#64
      refine ⟨17, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl, hpc2,
        by rw [hregs1 .x2 (by decide), hs1_sp],
        by rw [hregs1 .x22 (by decide), hs1_22],
        by rw [hregs1 .x23 (by decide), hs1_23],
        by simp [s2, vtSymPrologue1.res, RegFile.get, E.eval, wctLc, hlt2, WCT_LC_A],
        by simp [s2, vtSymPrologue1.res, RegFile.get, E.eval, wctWc, hlt2, WCT_WC_A],
        by rw [hregs1 .x26 (by decide), hs1_26],
        by rw [hmem1, hm0], by rw [hmem1, hm8], by rw [hmem1, hm16],
        by rw [hmem1, hm24], by rw [hmem1, hm32], by rw [hmem1, hm40],
        hregs0.trans hregs1 (by decide) (by decide),
        fun a ha => (hmem1 a).trans (hmem0 a ha)⟩
    · have hpc2 : s2.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 17) := by
        simp only [s2, SymState.toState_pc, vtSymPrologue1.res, E.eval, CmpOp.eval, hs1_9,
          hslt2, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 13)) 0x10#64
      have hst2 : Steps verifyImage s2 2 2 _ := symRun_reloc vtSymPrologue2 vtIndepPrologue2 hsub2 s2 hpc2 trivial
      set s3 := vtSymPrologue2.res.st.toState s2
        (vtSymPrologue2.res.pc.eval s2 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
      have hregs2 : RegsPreserved [.x24, .x25] s2 s3 := SymState.regsPreserved vtPresPrologue2 s2 _
      have hmem2 : ∀ a, s3.getMem a = s1.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilPrologue2 s2 _ a).trans (hmem1 a)
      have hpc3 : s3.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19) := by
        simp only [s3, SymState.toState_pc, vtSymPrologue2.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 17)) 8#64
      have hregs02 : RegsPreserved [.x2, .x5, .x22, .x23, .x24, .x25, .x26] s s3 :=
        (hregs0.trans hregs1 (by decide) (by decide)).trans hregs2 (fun _ h => h) (by decide)
      refine ⟨19, s3, le_rfl, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, hpc3,
        by rw [hregs2 .x2 (by decide), hregs1 .x2 (by decide), hs1_sp],
        by rw [hregs2 .x22 (by decide), hregs1 .x22 (by decide), hs1_22],
        by rw [hregs2 .x23 (by decide), hregs1 .x23 (by decide), hs1_23],
        by simp [s3, vtSymPrologue2.res, RegFile.get, E.eval, wctLc, hlt2, WCT_LC_B],
        by simp [s3, vtSymPrologue2.res, RegFile.get, E.eval, wctWc, hlt2, WCT_WC_B],
        by rw [hregs2 .x26 (by decide), hregs1 .x26 (by decide), hs1_26],
        by rw [hmem2, hm0], by rw [hmem2, hm8], by rw [hmem2, hm16],
        by rw [hmem2, hm24], by rw [hmem2, hm32], by rw [hmem2, hm40],
        hregs02, fun a ha => (hmem2 a).trans (hmem0 a ha)⟩

private def vtEpilogueOut (s : MachineState) : MachineState :=
  let s1 := vtSymEpilogue.res.st.toState s
    (vtSymEpilogue.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 155) - 0x1000#64))
  s1.setPC (s1.getReg .x1 &&& ~~~1#64)

private theorem vtEpilogue_spec (sp₀ : Word) (hsp_al : sp₀.toNat % 8 = 0)
    (hsp_lo : 48 ≤ sp₀.toNat) (hsp_hi : sp₀.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 155))
    (hsp : s.getReg .x2 = sp₀ + 0xffffffffffffffd0#64) :
    Steps verifyImage s 11 11 (vtEpilogueOut s) ∧
    (vtEpilogueOut s).pc = s.getMem (sp₀ + 0xffffffffffffffd0#64) &&& ~~~1#64 ∧
    (vtEpilogueOut s).getReg .x1 = s.getMem (sp₀ + 0xffffffffffffffd0#64) ∧
    (vtEpilogueOut s).getReg .x2 = sp₀ ∧
    (vtEpilogueOut s).getReg .x14 = s.getReg .x23 ∧
    (vtEpilogueOut s).getReg .x15 = s.getReg .x24 ∧
    (vtEpilogueOut s).getReg .x16 = s.getReg .x25 ∧
    (vtEpilogueOut s).getReg .x22 = s.getMem (sp₀ + 0xffffffffffffffd0#64 + 8#64) ∧
    (vtEpilogueOut s).getReg .x23 = s.getMem (sp₀ + 0xffffffffffffffd0#64 + 16#64) ∧
    (vtEpilogueOut s).getReg .x24 = s.getMem (sp₀ + 0xffffffffffffffd0#64 + 24#64) ∧
    (vtEpilogueOut s).getReg .x25 = s.getMem (sp₀ + 0xffffffffffffffd0#64 + 32#64) ∧
    (vtEpilogueOut s).getReg .x26 = s.getMem (sp₀ + 0xffffffffffffffd0#64 + 40#64) ∧
    RegsPreserved [.x1, .x2, .x14, .x15, .x16, .x22, .x23, .x24, .x25, .x26] s (vtEpilogueOut s) ∧
    (∀ a, (vtEpilogueOut s).getMem a = s.getMem a) := by
  have hsubEpi : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 155)) vtBlkEpilogue :=
    CodeAt.sub codeAt_verTree_verify 155 10 (by rw [verTreeCode_len]; decide)
  have hret_code : verTreeCode[165]? = some 0x00008067#32 := rfl
  have hsp_valid : ∀ k ∈ ([0, 8, 16, 24, 32, 40] : List Nat),
      accessValid (sp₀ + 0xffffffffffffffd0#64 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkle : k ≤ 40 ∧ k % 8 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact accessValid_of_nat _ 8
      (by rw [stackSlot_toNat hsp_lo k hkle.1]; omega)
      (by rw [stackSlot_toNat hsp_lo k hkle.1]; omega)
  have hobl : vtSymEpilogue.res.obligs s := by
    simp only [Result.obligs, vtSymEpilogue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    refine ⟨hsp_valid 40 (by simp), hsp_valid 32 (by simp), hsp_valid 24 (by simp),
            hsp_valid 16 (by simp), hsp_valid 8 (by simp), by simpa using hsp_valid 0 (by simp)⟩
  have hst0 : Steps verifyImage s 10 10 _ := symRun_reloc vtSymEpilogue vtIndepEpilogue hsubEpi s hpc hobl
  set s1 := vtSymEpilogue.res.st.toState s
    (vtSymEpilogue.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 155) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 165) := by
    simp only [s1, SymState.toState_pc, vtSymEpilogue.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 155)) 0x28#64
  have hstRet := Steps.of_ret codeAt_verTree_verify 165 hret_code s1 hpc1
  have hregs0 : RegsPreserved [.x1, .x2, .x14, .x15, .x16, .x22, .x23, .x24, .x25, .x26] s s1 :=
    SymState.regsPreserved vtPresEpilogue s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilEpilogue s _
  have hs1_x1 : s1.getReg .x1 = s.getMem (sp₀ + 0xffffffffffffffd0#64) := by
    simp [s1, vtSymEpilogue.res, RegFile.get, E.eval, hsp]
  have hs1_x2 : s1.getReg .x2 = sp₀ := by
    simp only [s1, SymState.toState_getReg, vtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.add_assoc]
    simp
  change Steps verifyImage s 11 11 (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) ∧ _
  refine ⟨Steps.of_eq (hst0.trans hstRet) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_x1],
    by change (s1.setPC _).getReg .x1 = _; rw [MachineState.getReg_setPC, hs1_x1],
    by change (s1.setPC _).getReg .x2 = _; rw [MachineState.getReg_setPC, hs1_x2],
    by change (s1.setPC _).getReg .x14 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval],
    by change (s1.setPC _).getReg .x15 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval],
    by change (s1.setPC _).getReg .x16 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval],
    by change (s1.setPC _).getReg .x22 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by change (s1.setPC _).getReg .x23 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by change (s1.setPC _).getReg .x24 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by change (s1.setPC _).getReg .x25 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by change (s1.setPC _).getReg .x26 = _; simp [s1, vtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hregs0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by change (s1.setPC _).getMem a = _; rw [MachineState.getMem_setPC, hmem0 a]⟩


/-! ============================================================================
    SECTION 4: Phase B — Chain Loop (`verifyTreeM.goChains`, bipartite + 2-shape)
    ============================================================================ -/

private def vtChainClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x26, .x28, .x29, .x30, .x31]

private theorem vtChain_iter (isWct : Bool) (layer tree leaf sigNodeIdx ci hiMask chainHiCursor : Nat)
    (lo : BitVec 128) (hiBits : BitVec HI_BITS) (v : Nat)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hci : ci < treeL isWct layer)
    (hidx : sigNodeIdx + ci < TOTAL_NODES)
    (hv : v ≤ treeMaxStep isWct layer)
    (hhiMask : hiMask < 2 ^ ci)
    (hchHi_lt : v % 2 = 0 → chainHiCursor < HI_BITS)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19))
    (hs0 : s.getReg .x8 = if isWct then 1#64 else 0#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 ci)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 hiMask)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (treeL isWct layer))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (treeMaxStep isWct layer))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 chainHiCursor)
    (hlo : SigNodeLoAt s (sigNodeIdx + ci) lo)
    (hhi : v % 2 = 0 → SigHiBitAt s chainHiCursor (hiBits.getLsbD chainHiCursor))
    (hdig : (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = v) :
    let maxStep := treeMaxStep isWct layer
    let L := treeL isWct layer
    let nd := mkNode lo (if v % 2 = 0 then hiBits.getLsbD chainHiCursor else false)
    SimRun verifyImage s (chainM isWct layer tree leaf ci (maxStep - v) v nd) (65 + 19 * v)
      (fun t e cost =>
        t.pc = (if ci + 1 < L then VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19)
                else VR_PC_ver_tree + BitVec.ofNat 64 (4 * 54)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (hiMask + nodeHiBit e * 2 ^ ci) ∧
        t.getReg .x26 = BitVec.ofNat 64 (chainHiCursor + if v % 2 = 0 then 1 else 0) ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
        (∀ j < ci,
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) ∧
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8))) ∧
        RegsPreserved vtChainClob s t ∧
        MemEqOutside verTreeScratchMem s t ∧
        cost.steps ≤ 65 + 19 * v ∧
        cost.cycles ≤ 65 + 148 * v ∧
        cost.blocks = v ∧
        cost.calls = v) := by
  intro maxStep L nd
  have hL_le : L ≤ 20 := (treeL_bounds isWct layer).2
  have hci_lt20 : ci < 20 := lt_of_lt_of_le hci hL_le
  have ⟨hms_le, hms_odd⟩ := treeMaxStep_props isWct layer
  have hsubCh0 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19)) vtBlkCh0 :=
    CodeAt.sub codeAt_verTree_verify 19 3 (by rw [verTreeCode_len]; decide)
  have hsubCh1 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 23)) vtBlkCh1 :=
    CodeAt.sub codeAt_verTree_verify 23 4 (by rw [verTreeCode_len]; decide)
  have hsubCh1O : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 27)) vtBlkCh1Odd :=
    CodeAt.sub codeAt_verTree_verify 27 2 (by rw [verTreeCode_len]; decide)
  have hsubCh2 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 29)) vtBlkCh2 :=
    CodeAt.sub codeAt_verTree_verify 29 1 (by rw [verTreeCode_len]; decide)
  have hsubCh3 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 31)) vtBlkCh3 :=
    CodeAt.sub codeAt_verTree_verify 31 3 (by rw [verTreeCode_len]; decide)
  have hsubCh3W : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 34)) vtBlkCh3Wct :=
    CodeAt.sub codeAt_verTree_verify 34 1 (by rw [verTreeCode_len]; decide)
  have hsubCh4 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 35)) vtBlkCh4 :=
    CodeAt.sub codeAt_verTree_verify 35 8 (by rw [verTreeCode_len]; decide)
  have hsubCh5 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 44)) vtBlkCh5 :=
    CodeAt.sub codeAt_verTree_verify 44 10 (by rw [verTreeCode_len]; decide)
  have hlbu_dig : verTreeCode[22]? = some 0x0002c683#32 := rfl
  have hjal_rsn : verTreeCode[30]? = some 0x54c000ef#32 := rfl
  have hjal_rc  : verTreeCode[43]? = some 0x1ec000ef#32 := rfl
  -- Step 1: [19..21] t0 = ADDR_DIGITS + ci; [22] lbu a3, 0(t0)
  have hstCh0 : Steps verifyImage s 3 3 _ := symRun_reloc vtSymCh0 vtIndepCh0 hsubCh0 s hpc trivial
  set s1 := vtSymCh0.res.st.toState s
    (vtSymCh0.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 22) := by
    simp only [s1, SymState.toState_pc, vtSymCh0.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 19)) 0xc#64
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved vtPresCh0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilCh0 s _
  have hs1_x5 : s1.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp [s1, vtSymCh0.res, RegFile.get, E.eval, BinOp.eval, hs6, ADDR_DIGITS, BitVec.add_comm]
  have hfLbu : fetch verifyImage s1 = some (.base (.LBU .x13 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_verTree_verify 22 _ hlbu_dig s1 hpc1, decode_lbu_x13_x5_0]
  have haddr_dig : s1.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    rw [hs1_x5]; simp [signExtend12]
  have hval_dig : accessValid (s1.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr_dig]
    exact accessValid_of_nat _ 1
      (by rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
      (by omega)
  have hstLbu := Steps.of_lbu hfLbu hval_dig
  set s2 := (s1.setReg .x13 ((s1.getByte (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 23) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hregs2 : RegsPreserved [.x13] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 v := by
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_dig]
    have hgb : s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      unfold MachineState.getByte; rw [hmem1]
    rw [hgb]; apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 maxStep := by
    rw [hregs2 .x25 (by decide), hregs1 .x25 (by decide), hs9]
  -- Step 2: [23..28] compute u = maxStep - v, choose hiBit? = if v % 2 = 0 then some chainHiCursor else none
  have hstCh1 : Steps verifyImage s2 4 4 _ := symRun_reloc vtSymCh1 vtIndepCh1 hsubCh1 s2 hpc2 trivial
  set s3a := vtSymCh1.res.st.toState s2
    (vtSymCh1.res.pc.eval s2 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hregs3a : RegsPreserved [.x5, .x11, .x12] s2 s3a := SymState.regsPreserved vtPresCh1 s2 _
  have hmem3a : ∀ a, s3a.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilCh1 s2 _ a).trans (hmem2 a)
  have hsub_u : BitVec.ofNat 64 maxStep - BitVec.ofNat 64 v = BitVec.ofNat 64 (maxStep - v) :=
    bv_ofNat_sub_small hv (by omega)
  have hs3a_12 : s3a.getReg .x12 = BitVec.ofNat 64 (maxStep - v) := by
    simp only [s3a, SymState.toState_getReg, vtSymCh1.res, RegFile.get, E.eval, BinOp.eval,
      hs2_25, hs2_13, hsub_u]
  have hu_and1 : (BitVec.ofNat 64 (maxStep - v) &&& 1#64) = if v % 2 = 0 then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd (maxStep - v) (Nat.pow_dvd_pow 2 (by decide))]
    by_cases hev : v % 2 = 0
    · have hodd : (maxStep - v) % 2 = 1 := by omega
      simp [hev, hodd]
    · have hzero : (maxStep - v) % 2 = 0 := by omega
      simp [hev, hzero]
  set hiBit? : Option Nat := if v % 2 = 0 then some chainHiCursor else none
  have hpar_step : ∃ (kP : Nat) (s3 : MachineState),
      kP ≤ 6 ∧ Steps verifyImage s2 kP kP s3 ∧
      s3.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 29) ∧
      s3.getReg .x11 = (if v % 2 = 0 then BitVec.ofNat 64 chainHiCursor else 0xffffffffffffffff#64) ∧
      s3.getReg .x12 = BitVec.ofNat 64 (maxStep - v) ∧
      s3.getReg .x26 = BitVec.ofNat 64 (chainHiCursor + if v % 2 = 0 then 1 else 0) ∧
      RegsPreserved [.x5, .x11, .x12, .x26] s2 s3 ∧
      (∀ a, s3.getMem a = s.getMem a) := by
    by_cases hev : v % 2 = 0
    · have hpc3a : s3a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 27) := by
        simp only [s3a, SymState.toState_pc, vtSymCh1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_25, hs2_13, hsub_u, hu_and1, hev, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 23)) 0x10#64
      have hs3a_26 : s3a.getReg .x26 = BitVec.ofNat 64 chainHiCursor := by
        rw [hregs3a .x26 (by decide), hregs2 .x26 (by decide), hregs1 .x26 (by decide), hs10]
      have hstOdd : Steps verifyImage s3a 2 2 _ := symRun_reloc vtSymCh1Odd vtIndepCh1Odd hsubCh1O s3a hpc3a trivial
      set s3b := vtSymCh1Odd.res.st.toState s3a
        (vtSymCh1Odd.res.pc.eval s3a + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
      have hregs3b : RegsPreserved [.x11, .x26] s3a s3b := SymState.regsPreserved vtPresCh1Odd s3a _
      have hmem3b : ∀ a, s3b.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilCh1Odd s3a _ a).trans (hmem3a a)
      refine ⟨6, s3b, le_rfl, Steps.of_eq (hstCh1.trans hstOdd) rfl rfl, ?_, ?_, ?_, ?_,
        hregs3a.trans hregs3b (by decide) (by decide), hmem3b⟩
      · simp only [s3b, SymState.toState_pc, vtSymCh1Odd.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 27)) 8#64
      · simp only [hev, ↓reduceIte]
        simp [s3b, vtSymCh1Odd.res, RegFile.get, E.eval, hs3a_26]
      · rw [hregs3b .x12 (by decide), hs3a_12]
      · simp only [hev, ↓reduceIte]
        simp only [s3b, SymState.toState_getReg, vtSymCh1Odd.res, RegFile.get, E.eval, BinOp.eval,
          hs3a_26, bv_ofNat_add]
    · have hpc3a : s3a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 29) := by
        simp only [s3a, SymState.toState_pc, vtSymCh1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_25, hs2_13, hsub_u, hu_and1, hev, ↓reduceIte, beq_self_eq_true]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 23)) 0x18#64
      refine ⟨4, s3a, by omega, hstCh1, hpc3a, ?_, hs3a_12, ?_,
        regsPreserved_mono hregs3a (by decide), hmem3a⟩
      · simp only [hev, ↓reduceIte]
        simp [s3a, vtSymCh1.res, RegFile.get, E.eval]
      · simp only [hev, ↓reduceIte, Nat.add_zero]
        rw [hregs3a .x26 (by decide), hregs2 .x26 (by decide), hregs1 .x26 (by decide), hs10]
  obtain ⟨kP, s3, hkP, hstP, hpc3, hs3_11, hs3_12, hs3_26, hregs3, hmem3⟩ := hpar_step
  have hregs_s3 : RegsPreserved [.x5, .x11, .x12, .x13, .x26] s s3 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs3 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs2 (by decide))
    exact regsPreserved_mono hregs1 (by decide)
  -- Step 3: [29] a0 = s5; [30] jal ra, read_sig_node; read_sig_node
  have hstCh2 : Steps verifyImage s3 1 1 _ := symRun_reloc vtSymCh2 vtIndepCh2 hsubCh2 s3 hpc3 trivial
  set s4 := vtSymCh2.res.st.toState s3
    (vtSymCh2.res.pc.eval s3 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
  have hpc4 : s4.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 30) := by
    simp only [s4, SymState.toState_pc, vtSymCh2.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 29)) 4#64
  have hregs4 : RegsPreserved [.x10] s3 s4 := SymState.regsPreserved vtPresCh2 s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilCh2 s3 _ a).trans (hmem3 a)
  have hfJalRsn : fetch verifyImage s4 = some (.base (.JAL .x1 0x54c#21)) := by
    rw [CodeAt.fetch_at codeAt_verTree_verify 30 _ hjal_rsn s4 hpc4, decode_jal_ch_rsn]
  have hstJalRsn := Steps.of_jal_ra hfJalRsn
  set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x54c#21)
  have hpc5 : s5.pc = VR_PC_read_sig_node := by
    change s4.pc + signExtend21 0x54c#21 = _; rw [hpc4]; decide
  have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 (sigNodeIdx + ci) := by
    dsimp only [s5]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 .x10 _ (by decide)]
    simp [s4, vtSymCh2.res, RegFile.get, E.eval, hregs_s3 .x21 (by decide), hs5]
  have hm5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4]
  have hlo5 : SigNodeLoAt s5 (sigNodeIdx + ci) lo :=
    ⟨by rw [hm5]; exact hlo.1, by rw [hm5]; exact hlo.2⟩
  obtain ⟨s6, hstRsn, hpc6', hs6_14, hs6_15, hs6_16, hregs6, hmem6⟩ :
      ∃ s6, Steps verifyImage s5 (if hiBit?.isSome then 16 else 8) (if hiBit?.isSome then 16 else 8) s6 ∧
        s6.pc = s5.getReg .x1 &&& ~~~1#64 ∧
        s6.getReg .x14 = nodeLo0 nd ∧
        s6.getReg .x15 = nodeLo1 nd ∧
        s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
        RegsPreserved readSigNodeClob s5 s6 ∧
        ∀ a, s6.getMem a = s5.getMem a := by
    have hs5_11 : s5.getReg .x11 = if v % 2 = 0 then BitVec.ofNat 64 chainHiCursor else 0xFFFFFFFFFFFFFFFF#64 := by
      dsimp only [s5]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 .x11 _ (by decide),
          hregs4 .x11 (by decide), hs3_11]
    by_cases hev : v % 2 = 0
    · simpa only [hiBit?, hev, ↓reduceIte, Option.isSome_some, nd] using
        readSigNode_spec_at codeAt_readSigNode_verify (sigNodeIdx + ci) hidx lo hiBits (some chainHiCursor)
          (fun b hb => by cases hb; exact hchHi_lt hev) s5 hpc5 hs5_a0
          (by rw [hs5_11, if_pos hev]) hlo5
          (fun b hb => by cases hb; unfold SigHiBitAt MachineState.getByte; rw [hm5]; exact hhi hev)
    · simpa only [hiBit?, hev, ↓reduceIte, Option.isSome_none, nd] using
        readSigNode_spec_at codeAt_readSigNode_verify (sigNodeIdx + ci) hidx lo hiBits none
          (fun _ hb => by cases hb) s5 hpc5 hs5_a0
          (by rw [hs5_11, if_neg hev]) hlo5 (fun _ hb => by cases hb)
  have hpc6 : s6.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 31) := by
    rw [hpc6']; dsimp only [s5]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc4]; decide
  have hregs_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x26] s s6 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs6 (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s4 _)
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs4 (by decide))
    exact regsPreserved_mono hregs_s3 (by decide)
  have hmem_s6 : ∀ a, s6.getMem a = s.getMem a := fun a => (hmem6 a).trans (hm5 a)
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (maxStep - v) := by
    rw [hregs6 .x12 (by decide)]
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 .x12 _ (by decide),
      hregs4 .x12 (by decide), hs3_12]
  have hs6_13 : s6.getReg .x13 = BitVec.ofNat 64 v := by
    rw [hregs6 .x13 (by decide)]
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 .x13 _ (by decide),
      hregs4 .x13 (by decide), hregs3 .x13 (by decide), hs2_13]
  have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 (chainHiCursor + if v % 2 = 0 then 1 else 0) := by
    rw [hregs6 .x26 (by decide)]
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 .x26 _ (by decide),
      hregs4 .x26 (by decide), hs3_26]
  -- Step 4: [31..34] s5++, kind_f -> a0
  have hstCh3 : Steps verifyImage s6 3 3 _ := symRun_reloc vtSymCh3 vtIndepCh3 hsubCh3 s6 hpc6 trivial
  set s7a := vtSymCh3.res.st.toState s6
    (vtSymCh3.res.pc.eval s6 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
  have hregs7a : RegsPreserved [.x10, .x21] s6 s7a := SymState.regsPreserved vtPresCh3 s6 _
  have hmem7a : ∀ a, s7a.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilCh3 s6 _ a).trans (hmem_s6 a)
  have hs7a_21 : s7a.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci + 1) := by
    simp only [s7a, SymState.toState_getReg, vtSymCh3.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s6 .x21 (by decide), hs5, bv_ofNat_add]
  have hs6_s0 : s6.getReg .x8 = if isWct then 1#64 else 0#64 := by
    rw [hregs_s6 .x8 (by decide), hs0]
  have hkf_step : ∃ (kKf : Nat) (s7 : MachineState),
      kKf ≤ 4 ∧ Steps verifyImage s6 kKf kKf s7 ∧
      s7.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 35) ∧
      s7.getReg .x10 = BitVec.ofNat 64 (if isWct then KIND_F_WCT else KIND_F_HT) ∧
      s7.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci + 1) ∧
      RegsPreserved [.x10, .x21] s6 s7 ∧
      (∀ a, s7.getMem a = s.getMem a) := by
    cases isWct with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs6_s0 ⊢
      refine ⟨3, s7a, by omega, hstCh3, ?_, ?_, hs7a_21, hregs7a, hmem7a⟩
      · simp only [s7a, SymState.toState_pc, vtSymCh3.res, E.eval, CmpOp.eval, hs6_s0,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 31)) 0x10#64
      · simp [s7a, vtSymCh3.res, RegFile.get, E.eval, KIND_F_HT]
    | true =>
      simp only [↓reduceIte] at hs6_s0 ⊢
      have hpc7a : s7a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 34) := by
        simp only [s7a, SymState.toState_pc, vtSymCh3.res, E.eval, CmpOp.eval, hs6_s0]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 31)) 0xc#64
      have hstW : Steps verifyImage s7a 1 1 _ := symRun_reloc vtSymCh3Wct vtIndepCh3Wct hsubCh3W s7a hpc7a trivial
      set s7b := vtSymCh3Wct.res.st.toState s7a
        (vtSymCh3Wct.res.pc.eval s7a + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 34) - 0x1000#64))
      have hregs7b : RegsPreserved [.x10] s7a s7b := SymState.regsPreserved vtPresCh3Wct s7a _
      have hmem7b : ∀ a, s7b.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilCh3Wct s7a _ a).trans (hmem7a a)
      refine ⟨4, s7b, le_rfl, Steps.of_eq (hstCh3.trans hstW) rfl rfl, ?_, ?_,
        by rw [hregs7b .x21 (by decide), hs7a_21],
        hregs7a.trans hregs7b (fun _ h => h) (by decide), hmem7b⟩
      · simp only [s7b, SymState.toState_pc, vtSymCh3Wct.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 34)) 4#64
      · simp [s7b, vtSymCh3Wct.res, RegFile.get, E.eval, KIND_F_WCT]
  obtain ⟨kKf, s7, hkKf, hstKf, hpc7, hs7_10, hs7_21, hregs7, hmem7⟩ := hkf_step
  have hregs_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x26] s s7 :=
    hregs_s6.trans hregs7 (by decide) (by decide)
  -- Step 5: [35..42] pack hdr0_F -> a0, tree -> a1; [43] jal ra, run_chain
  have hstCh4 : Steps verifyImage s7 8 8 _ := symRun_reloc vtSymCh4 vtIndepCh4 hsubCh4 s7 hpc7 trivial
  set s8 := vtSymCh4.res.st.toState s7
    (vtSymCh4.res.pc.eval s7 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
  have hpc8 : s8.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 43) := by
    simp only [s8, SymState.toState_pc, vtSymCh4.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 35)) 0x20#64
  have hregs8 : RegsPreserved [.x5, .x10, .x11] s7 s8 := SymState.regsPreserved vtPresCh4 s7 _
  have hmem8 : ∀ a, s8.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilCh4 s7 _ a).trans (hmem7 a)
  have hs8_10 : s8.getReg .x10 =
      packHdr0 TAG_CIRCUIT (if isWct then KIND_F_WCT else KIND_F_HT) layer leaf ci 0 0 := by
    have h8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
    simp only [s8, SymState.toState_getReg, vtSymCh4.res, RegFile.get, E.eval, BinOp.eval,
      hs7_10, hregs_s7 .x9 (by decide), hs1, hregs_s7 .x20 (by decide), hs4,
      hregs_s7 .x22 (by decide), hs6, h8, h12, h16, h28]
    exact packHdr0_F_base isWct layer leaf ci hl hlf (by omega)
  have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 tree := by
    simp only [s8, SymState.toState_getReg, vtSymCh4.res, RegFile.get, E.eval,
      hregs_s7 .x18 (by decide), hs2]
  have hfJalRc : fetch verifyImage s8 = some (.base (.JAL .x1 0x1ec#21)) := by
    rw [CodeAt.fetch_at codeAt_verTree_verify 43 _ hjal_rc s8 hpc8, decode_jal_ch_rc]
  have hstJalRc := Steps.of_jal_ra hfJalRc
  set s9 := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 0x1ec#21)
  have hpc9 : s9.pc = VR_PC_run_chain := by
    change s8.pc + signExtend21 0x1ec#21 = _; rw [hpc8]; decide
  have hregs9 : RegsPreserved [.x1] s8 s9 :=
    (setReg_regsPreserved (by decide) s8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregs_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x26] s s9 :=
    (hregs_s7.trans hregs8 (fun _ h => h) (by decide)).trans hregs9 (fun _ h => h) (by decide)
  have hmem_s9 : ∀ a, s9.getMem a = s.getMem a := fun a => by
    dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem8]
  have hs9_ra : s9.getReg .x1 = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 44) := by
    dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc8]
    rw [BitVec.add_assoc]; rfl
  set kRsn := if hiBit?.isSome then 16 else 8
  have hkRsn_le : kRsn ≤ 16 := by dsimp only [kRsn]; split_ifs <;> omega
  have hstPre : Steps verifyImage s (3 + 1 + kP + 1 + 1 + kRsn + kKf + 8 + 1)
      (3 + 1 + kP + 1 + 1 + kRsn + kKf + 8 + 1) s9 :=
    Steps.of_eq ((((((((hstCh0.trans hstLbu).trans hstP).trans hstCh2).trans hstJalRsn).trans hstRsn).trans hstKf).trans hstCh4).trans hstJalRc)
      (by omega) (by omega)
  -- Step 6: run_chain
  have hrc := runChain_spec codeAt_runChain_verify isWct layer tree leaf ci (maxStep - v) v nd
    hl hlf (by omega) (by omega) s9 hpc9
    (by rw [hregs9 .x10 (by decide), hs8_10])
    (by rw [hregs9 .x11 (by decide), hs8_11])
    (by rw [hregs9 .x12 (by decide), hregs8 .x12 (by decide), hregs7 .x12 (by decide), hs6_12])
    (by rw [hregs9 .x13 (by decide), hregs8 .x13 (by decide), hregs7 .x13 (by decide), hs6_13])
    (by rw [hregs9 .x14 (by decide), hregs8 .x14 (by decide), hregs7 .x14 (by decide), hs6_14])
    (by rw [hregs9 .x15 (by decide), hregs8 .x15 (by decide), hregs7 .x15 (by decide), hs6_15])
    (by rw [hregs9 .x16 (by decide), hregs8 .x16 (by decide), hregs7 .x16 (by decide), hs6_16])
  have hPreRc := SimRun.steps_then hstPre hrc
  -- Step 7: [44..53] store endpoint to EBUF + 16*ci, update s7, s6++, branch
  have hPost : ∀ (u : MachineState) (e : Node) (c₁ : ExecCost),
      (∃ c', (u.pc = s9.getReg .x1 &&& ~~~1#64 ∧
              u.getReg .x14 = nodeLo0 e ∧
              u.getReg .x15 = nodeLo1 e ∧
              u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧
              RegsPreserved runChainClob s9 u ∧
              MemEqOutside runChainMem s9 u ∧
              c' = if v = 0 then ⟨2, 2, 0, 0⟩ else ⟨14 + 19 * v, 14 + 148 * v, v, v⟩) ∧
            c'.steps ≤ 14 + 19 * v ∧
            c₁ = (ExecCost.mk (3 + 1 + kP + 1 + 1 + kRsn + kKf + 8 + 1)
                              (3 + 1 + kP + 1 + 1 + kRsn + kKf + 8 + 1) 0 0).add c') →
      c₁.steps ≤ (3 + 1 + kP + 1 + 1 + kRsn + kKf + 8 + 1) + (14 + 19 * v) →
      Steps verifyImage u 10 10
        (vtSymCh5.res.st.toState u (vtSymCh5.res.pc.eval u + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 44) - 0x1000#64))) := by
    intro u e c₁ ⟨c', ⟨hupc, _, _, _, hregU, _, _⟩, _, _⟩ _
    have hupc' : u.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 44) := by
      rw [hupc, hs9_ra]; decide
    have hu6 : u.getReg .x22 = BitVec.ofNat 64 ci := by
      rw [hregU .x22 (by decide), hregs_s9 .x22 (by decide), hs6]
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have hebuf0 : (BitVec.ofNat 64 ci <<< 4) + 0x1a00#64 = BitVec.ofNat 64 (0x1A00 + 16 * ci) := by
      rw [bv_ofNat_shl, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hebuf8 : (BitVec.ofNat 64 ci <<< 4) + 0x1a08#64 = BitVec.ofNat 64 (0x1A00 + 16 * ci + 8) := by
      rw [bv_ofNat_shl, show (0x1a08#64 : Word) = BitVec.ofNat 64 0x1A08 by rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hobl5 : vtSymCh5.res.obligs u := by
      simp only [Result.obligs, vtSymCh5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu6, hsh4, hebuf0, hebuf8]
      refine ⟨accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega),
              accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
    exact symRun_reloc vtSymCh5 vtIndepCh5 hsubCh5 u hupc' hobl5
  have hAll := SimRun.then_steps hPreRc hPost
  refine hAll.conseq (m₂ := 65 + 19 * v) (by omega) ?_
  rintro t e cost ⟨u, c₁, ⟨c', ⟨_, hu14, hu15, hu16, hregU, hmemU, hc'⟩, _, rfl⟩, _, rfl, rfl⟩ _
  let pcT := vtSymCh5.res.pc.eval u + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 44) - 0x1000#64)
  have hregsT : RegsPreserved [.x5, .x6, .x22, .x23] u (vtSymCh5.res.st.toState u pcT) :=
    SymState.regsPreserved vtPresCh5 u pcT
  have hu21 : u.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci + 1) := by
    rw [hregU .x21 (by decide), hregs9 .x21 (by decide), hregs8 .x21 (by decide), hs7_21]
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 ci := by
    rw [hregU .x22 (by decide), hregs_s9 .x22 (by decide), hs6]
  have hu23 : u.getReg .x23 = BitVec.ofNat 64 hiMask := by
    rw [hregU .x23 (by decide), hregs_s9 .x23 (by decide), hs7]
  have hu24 : u.getReg .x24 = BitVec.ofNat 64 L := by
    rw [hregU .x24 (by decide), hregs_s9 .x24 (by decide), hs8]
  have hu26 : u.getReg .x26 = BitVec.ofNat 64 (chainHiCursor + if v % 2 = 0 then 1 else 0) := by
    rw [hregU .x26 (by decide), hregs9 .x26 (by decide), hregs8 .x26 (by decide), hregs7 .x26 (by decide), hs6_26]
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have hebuf0 : (BitVec.ofNat 64 ci <<< 4) + 0x1a00#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [bv_ofNat_shl, show (0x1a00#64 : Word) = ADDR_EBUF by rfl, BitVec.add_comm]
    exact congrArg (ADDR_EBUF + ·) (congrArg (BitVec.ofNat 64) (by omega))
  have hebuf8 : (BitVec.ofNat 64 ci <<< 4) + 0x1a08#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [bv_ofNat_shl, show (0x1a08#64 : Word) = BitVec.ofNat 64 0x1A08 by rfl,
        show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add, bv_ofNat_add]
    apply congrArg (BitVec.ofNat 64); omega
  have hne08 : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    intro h; have := congrArg BitVec.toNat h
    rw [show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add, bv_ofNat_add,
        bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
    omega
  have hmemT_eq : ∀ a, (vtSymCh5.res.st.toState u pcT).getMem a = memEval u vtSymCh5.res.st.mem a :=
    fun a => SymState.toState_getMem _ _ _ a
  have hslt : BitVec.slt (BitVec.ofNat 64 (ci + 1)) (BitVec.ofNat 64 L) = decide (ci + 1 < L) :=
    bv_ofNat_slt_small (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, vtSymCh5.res, E.eval, CmpOp.eval, BinOp.eval, hu22, hu24,
      bv_ofNat_add, hslt]
    by_cases hlt : ci + 1 < L
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 44)) 0xffffffffffffff9c#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 44)) 0x28#64
  · rw [hregsT .x21 (by decide), hu21]
  · simp only [SymState.toState_getReg, vtSymCh5.res, RegFile.get, E.eval, BinOp.eval, hu22, bv_ofNat_add]
  · have hsh_ci : (BitVec.ofNat 64 ci).toNat % 64 = ci := by rw [bv_ofNat_toNat_small (by omega)]; omega
    simp only [SymState.toState_getReg, vtSymCh5.res, RegFile.get, E.eval, BinOp.eval, hu23, hu16, hu22, hsh_ci]
    have hbit_lt : nodeHiBit e < 2 := by unfold nodeHiBit; split <;> decide
    have hmul_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      have h2ci : 2 ^ ci < 2 ^ 20 := Nat.pow_lt_pow_right (by decide) hci_lt20
      calc nodeHiBit e * 2 ^ ci ≤ 1 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 64 := by norm_num
    exact bv_or_shift_eq_add hhiMask (by omega) hmul_lt
  · rw [hregsT .x26 (by decide), hu26]
  · rw [hmemT_eq]
    simp only [vtSymCh5.res, memEval, Addr.eval, E.eval, BinOp.eval, hu22, hsh4, hebuf0, hebuf8,
      hne08, ↓reduceIte, hu14]
  · rw [hmemT_eq]
    simp only [vtSymCh5.res, memEval, Addr.eval, E.eval, BinOp.eval, hu22, hsh4, hebuf8,
      ↓reduceIte, hu15]
  · intro j hj
    have hne_ebuf : ∀ d ∈ ([0, 8] : List Nat), ∀ d' ∈ ([0, 8] : List Nat),
        ADDR_EBUF + BitVec.ofNat 64 (16 * j + d) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + d') := by
      intro d hd d' hd' heq
      have h1 := congrArg BitVec.toNat heq
      have hd8 : d ≤ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> omega
      have hd'8 : d' ≤ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'; rcases hd' with rfl | rfl <;> omega
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at h1
      omega
    have hne_rc : ∀ d ∈ ([0, 8] : List Nat), ∀ rng ∈ runChainMem,
        (ADDR_EBUF + BitVec.ofNat 64 (16 * j + d)).toNat < rng.1 ∨
        rng.2 ≤ (ADDR_EBUF + BitVec.ofNat 64 (16 * j + d)).toNat := by
      intro d hd rng hrng
      have hd8 : d ≤ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> omega
      rw [show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
      simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega
    constructor
    · rw [hmemT_eq]
      have ha0 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
        simpa using hne_ebuf 0 (by simp) 0 (by simp)
      have ha8 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
        simpa using hne_ebuf 0 (by simp) 8 (by simp)
      simp only [vtSymCh5.res, memEval, Addr.eval, E.eval, BinOp.eval, hu22, hsh4, hebuf0, hebuf8,
        ha0, ha8, ↓reduceIte]
      rw [hmemU _ (by simpa using hne_rc 0 (by simp)), hmem_s9]
    · rw [hmemT_eq]
      have ha0 : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
        simpa using hne_ebuf 8 (by simp) 0 (by simp)
      have ha8 : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
        simpa using hne_ebuf 8 (by simp) 8 (by simp)
      simp only [vtSymCh5.res, memEval, Addr.eval, E.eval, BinOp.eval, hu22, hsh4, hebuf0, hebuf8,
        ha0, ha8, ↓reduceIte]
      rw [hmemU _ (hne_rc 8 (by simp)), hmem_s9]
  · exact (hregs_s9.trans hregU (by decide) (by decide)).trans hregsT (fun _ h => h) (by decide)
  · intro a ha
    have hout := ha (0x1A00, 0x1B40) (by simp [verTreeScratchMem])
    have ha0 : a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
      intro h; rw [h, show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by omega)] at hout; omega
    have ha8 : a ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
      intro h; rw [h, show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by omega)] at hout; omega
    rw [hmemT_eq]
    simp only [vtSymCh5.res, memEval, Addr.eval, E.eval, BinOp.eval, hu22, hsh4, hebuf0, hebuf8,
      ha0, ha8, ↓reduceIte]
    rw [MemEqOutside.mono hmemU runChainMem_sub_scratch a ha, hmem_s9 a]
  · rw [hc']; split_ifs with hv0 <;> simp only [ExecCost.add] <;> omega
  · rw [hc']; split_ifs with hv0 <;> simp only [ExecCost.add] <;> omega
  · rw [hc']; split_ifs with hv0 <;> simp only [ExecCost.add] <;> omega
  · rw [hc']; split_ifs with hv0 <;> simp only [ExecCost.add] <;> omega

private theorem vtChain_loop (isWct : Bool) (layer tree leaf sigNodeIdx chainHiBase : Nat)
    (vf : Nat → Nat) (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hvf : ∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer)
    (hchBound : chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS) :
    let maxStep := treeMaxStep isWct layer
    let L := treeL isWct layer
    ∀ (cs : List Node) (ci : Nat) (acc : List Node) (s : MachineState),
      1 ≤ cs.length → (hlen : ci + cs.length = L) → (hacc : acc.length = ci) →
      (htot : sigNodeIdx + L ≤ TOTAL_NODES) →
      s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 19) →
      s.getReg .x8 = (if isWct then 1#64 else 0#64) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = BitVec.ofNat 64 leaf →
      s.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + ci) →
      s.getReg .x22 = BitVec.ofNat 64 ci →
      s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf acc.reverse) →
      s.getReg .x24 = BitVec.ofNat 64 L →
      s.getReg .x25 = BitVec.ofNat 64 maxStep →
      s.getReg .x26 = BitVec.ofNat 64 (chainHiBase + oddPrefix vf ci) →
      (∀ j (hj : j < ci),
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 (acc.reverse[j]'(by simp [hacc, hj])) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 (acc.reverse[j]'(by simp [hacc, hj]))) →
      (∀ j (hj : j < cs.length),
        cs[j] = mkNode (nodeLo ⟨sigNodeIdx + ci + j, by omega⟩)
          (if vf (ci + j) % 2 = 0 then hiBits.getLsbD (chainHiBase + oddPrefix vf (ci + j)) else false)) →
      (∀ k : Fin TOTAL_NODES, SigNodeLoAt s k.val (nodeLo k)) →
      (∀ b < HI_BITS, SigHiBitAt s b (hiBits.getLsbD b)) →
      (∀ k < L, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 k)).toNat = vf k) →
      SimRun verifyImage s (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci cs acc)
        (65 * cs.length + 19 * ∑ i ∈ Finset.range cs.length, vf (ci + i))
        (fun t endpoints cost =>
          t.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 54) ∧
          endpoints.length = L ∧
          t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + L) ∧
          t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf endpoints) ∧
          (∀ j (hj : j < endpoints.length),
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 endpoints[j] ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 endpoints[j]) ∧
          RegsPreserved vtChainClob s t ∧
          MemEqOutside verTreeScratchMem s t ∧
          cost.steps ≤ 65 * cs.length + 19 * ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.cycles ≤ 65 * cs.length + 148 * ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.blocks = ∑ i ∈ Finset.range cs.length, vf (ci + i) ∧
          cost.calls = ∑ i ∈ Finset.range cs.length, vf (ci + i)) := by
  intro maxStep L cs
  induction cs with
  | nil => intro _ _ _ h1; simp at h1
  | cons nd rest ih =>
    intro ci acc s _ hlen hacc htot hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hebuf hcs hloAll hhiAll hdig
    have hci : ci < L := by simp at hlen; omega
    have hL_le : L ≤ 20 := (treeL_bounds isWct layer).2
    have hhiLt : hiMaskOf acc.reverse < 2 ^ ci := by
      have := hiMaskOf_lt_pow acc.reverse
      simpa [hacc] using this
    have hnd_eq : nd = mkNode (nodeLo ⟨sigNodeIdx + ci, by omega⟩)
        (if vf ci % 2 = 0 then hiBits.getLsbD (chainHiBase + oddPrefix vf ci) else false) := by
      have h := hcs 0 (by simp)
      simpa [Nat.add_zero] using h
    have hchHi_lt : vf ci % 2 = 0 → chainHiBase + oddPrefix vf ci < HI_BITS := by
      intro hev
      have := oddPrefix_lt_of_even vf hci hev
      dsimp only [L] at this
      omega
    have hiter := vtChain_iter isWct layer tree leaf sigNodeIdx ci (hiMaskOf acc.reverse)
      (chainHiBase + oddPrefix vf ci) (nodeLo ⟨sigNodeIdx + ci, by omega⟩) hiBits (vf ci)
      hl hlf hci (by omega) (hvf ci hci) hhiLt hchHi_lt s hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10
      (hloAll ⟨sigNodeIdx + ci, by omega⟩) (fun hev => hhiAll _ (hchHi_lt hev)) (hdig ci hci)
    rw [← hnd_eq] at hiter
    have hsum_split : (∑ i ∈ Finset.range (nd :: rest).length, vf (ci + i)) =
        vf ci + ∑ i ∈ Finset.range rest.length, vf (ci + 1 + i) := by
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro k _
      congr 1; omega
    cases rest with
    | nil =>
      have hci1 : ci + 1 = L := by simp at hlen; omega
      have hnotlt : ¬ (ci + 1 < L) := by omega
      simp only [verifyTreeM.goChains]
      have heq_bind : (chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) nd >>=
          fun e => pure (e :: acc).reverse) =
          (fun e => (e :: acc).reverse) <$> chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) nd := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [heq_bind]
      refine (SimRun.map (fun e => (e :: acc).reverse) hiter).conseq
        (m₂ := 65 * (nd :: []).length + 19 * ∑ i ∈ Finset.range (nd :: []).length, vf (ci + i))
        (by rw [hsum_split]; simp) ?_
      rintro t endpoints cost ⟨e, ⟨htpc, ht21, _, ht23, _, hte0, hte1, hteprev, hregs, hmem, hst, hcy, hbl, hca⟩, rfl⟩ _
      have hrev : (e :: acc).reverse = acc.reverse ++ [e] := List.reverse_cons
      have hlen_rev : acc.reverse.length = ci := by simp [hacc]
      have hrev_len : (e :: acc).reverse.length = L := by simp [hacc, hci1]
      have hhm : hiMaskOf (e :: acc).reverse = hiMaskOf acc.reverse + nodeHiBit e * 2 ^ ci := by
        rw [hrev, hiMaskOf_append_singleton]; simp [hacc]
      refine ⟨by simpa [L, hnotlt] using htpc, hrev_len, by simpa [hci1, Nat.add_assoc] using ht21,
        by rw [hhm]; exact ht23, ?_, hregs, hmem,
        by rw [hsum_split]; simp; omega,
        by rw [hsum_split]; simp; omega,
        by rw [hsum_split]; simp [hbl],
        by rw [hsum_split]; simp [hca]⟩
      intro j hj
      by_cases hjlt : j < ci
      · obtain ⟨hp0, hp1⟩ := hteprev j hjlt
        obtain ⟨he0, he1⟩ := hebuf j hjlt
        have hget : (e :: acc).reverse[j]'hj = acc.reverse[j]'(by rw [hlen_rev]; exact hjlt) := by
          simp only [hrev, List.getElem_append_left (by rw [hlen_rev]; exact hjlt)]
        rw [hget]; exact ⟨hp0.trans he0, hp1.trans he1⟩
      · have hjeq : j = ci := by omega
        subst j
        have hget : (e :: acc).reverse[ci]'hj = e := by
          simp only [hrev, List.getElem_append_right (by rw [hlen_rev])]
          simp [hlen_rev]
        rw [hget]; exact ⟨hte0, hte1⟩
    | cons nd' rest' =>
      have hci_lt : ci + 1 < L := by simp at hlen; omega
      simp only [verifyTreeM.goChains]
      refine (SimRun.bind hiter (fun s1 e c₁ ⟨hs1_pc, hs1_21, hs1_22, hs1_23, hs1_26, hs1_e0, hs1_e1,
          hs1_prev, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩ _ => by
        have hrev : (e :: acc).reverse = acc.reverse ++ [e] := List.reverse_cons
        have hlen_rev : acc.reverse.length = ci := by simp [hacc]
        have hhm : hiMaskOf (e :: acc).reverse = hiMaskOf acc.reverse + nodeHiBit e * 2 ^ ci := by
          rw [hrev, hiMaskOf_append_singleton]; simp [hacc]
        have hacc' : (e :: acc).length = ci + 1 := by simp [hacc]
        have hs1_ebuf : ∀ j (hj : j < ci + 1),
            s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) =
              nodeLo0 ((e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj)) ∧
            s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) =
              nodeLo1 ((e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj)) := by
          intro j hj
          by_cases hjlt : j < ci
          · obtain ⟨hp0, hp1⟩ := hs1_prev j hjlt
            obtain ⟨he0, he1⟩ := hebuf j hjlt
            have hget : (e :: acc).reverse[j]'(by rw [List.length_reverse, hacc']; exact hj) =
                acc.reverse[j]'(by rw [hlen_rev]; exact hjlt) := by
              simp only [hrev, List.getElem_append_left (by rw [hlen_rev]; exact hjlt)]
            rw [hget]; exact ⟨hp0.trans he0, hp1.trans he1⟩
          · have hjeq : j = ci := by omega
            subst j
            have hget : (e :: acc).reverse[ci]'(by rw [List.length_reverse, hacc']; exact hj) = e := by
              simp only [hrev, List.getElem_append_right (by rw [hlen_rev])]
              simp [hlen_rev]
            rw [hget]; exact ⟨hs1_e0, hs1_e1⟩
        exact ih (ci + 1) (e :: acc) s1 (by simp) (by simp at hlen ⊢; omega) hacc' htot
          (by simpa [L, hci_lt] using hs1_pc)
          (by rw [hregs1 .x8 (by decide), hs0])
          (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2])
          (by rw [hregs1 .x20 (by decide), hs4])
          (by simpa [Nat.add_assoc] using hs1_21)
          hs1_22 (by rw [hhm]; exact hs1_23)
          (by rw [hregs1 .x24 (by decide), hs8])
          (by rw [hregs1 .x25 (by decide), hs9])
          (by rw [oddPrefix_succ, ← Nat.add_assoc]; exact hs1_26)
          hs1_ebuf
          (fun j hj => by
            have hprev := hcs (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
            have h1 : sigNodeIdx + (ci + 1) + j = sigNodeIdx + ci + (j + 1) := by omega
            have h2 : ci + 1 + j = ci + (j + 1) := by omega
            simpa [h1, h2] using hprev)
          (fun k => sigNodeLoAt_of_scratch hmem1 k.isLt (hloAll k))
          (fun b hb => sigHiBitAt_of_scratch hmem1 hb (hhiAll b hb))
          (fun k hk => by rw [digits_of_scratch hmem1 (lt_of_lt_of_le hk hL_le), hdig k hk])
      )).conseq (m₂ := 65 * (nd :: nd' :: rest').length + 19 * ∑ i ∈ Finset.range (nd :: nd' :: rest').length, vf (ci + i))
        (by rw [hsum_split]; simp only [List.length_cons]; omega) ?_
      rintro t endpoints cost ⟨s1, e, c₁, c₂,
        ⟨_, _, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩, _,
        ⟨htpc, hlen', ht21, ht23, htebuf, hregs2, hmem2, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
      refine ⟨htpc, hlen', ht21, ht23, htebuf,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add]; rw [hsum_split]; simp only [List.length_cons] at hst2 ⊢; omega
      · simp only [ExecCost.add]; rw [hsum_split]; simp only [List.length_cons] at hcy2 ⊢; omega
      · simp only [ExecCost.add]; rw [hsum_split, hbl1, hbl2]
      · simp only [ExecCost.add]; rw [hsum_split, hca1, hca2]

/-! ============================================================================
    SECTION 5: Phase C — Leaf Hash (`wireWctLeaf` / `wireWotsLeaf`)
    ============================================================================ -/

private theorem vtCp_loop (L : Nat) (hL : L ≤ 20) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem = 2 * L →
      s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 71) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 77) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L) ∧
        (∀ j < rem,
          t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L)] s t := by
  have hsubCp : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 71)) vtBlkLeafCp :=
    CodeAt.sub codeAt_verTree_verify 71 6 (by rw [verTreeCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hdr hpc hx7 hx28 hx29
    have hsrc : s.getReg .x7 = BitVec.ofNat 64 (0x1A00 + 8 * done) := by
      rw [hx7, show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add]
    have hdst : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 + 8 * done) := by
      rw [hx28, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add]
      congr 1; omega
    have hobl : vtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, vtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsrc, hdst,
        BitVec.add_zero]
      refine ⟨accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega),
              accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
    have hst1 : Steps verifyImage s 6 6 _ := symRun_reloc vtSymLeafCp vtIndepLeafCp hsubCp s hpc hobl
    set s1 := vtSymLeafCp.res.st.toState s
      (vtSymLeafCp.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved vtPresLeafCp s _
    have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval,
        hx7, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_EBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval,
        hx28, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_HBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem') := by
      simp only [s1, SymState.toState_getReg, vtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29]
      have := bv_ofNat_add_neg8_small (n := 8 * (rem' + 1)) (by omega) (by omega)
      rw [show 8 * (rem' + 1) - 8 = 8 * rem' by omega] at this
      exact this
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp only [s1, SymState.toState_getMem, vtSymLeafCp.res, memEval, Addr.eval, E.eval, hx7, hx28,
        BitVec.add_zero, ↓reduceIte]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, vtSymLeafCp.res, memEval, Addr.eval, E.eval, hx28]
      simp [hne]
    cases rem' with
    | zero =>
      have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 77) := by
        simp only [s1, SymState.toState_pc, vtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29]
        have h0 : BitVec.ofNat 64 (8 * (0 + 1)) + 0xfffffffffffffff8#64 = 0#64 := rfl
        rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 71)) 0x18#64
      refine ⟨s1, hst1, hpc1, by rw [hs1_x28]; congr 2; omega, ?_, hregs1, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_eq
      · intro a ha
        have hout := ha (0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L) (by simp)
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by omega)] at this; simp at this
      have hsub_eq : BitVec.ofNat 64 (8 * (rem'' + 1 + 1)) + 0xfffffffffffffff8#64 =
          BitVec.ofNat 64 (8 * (rem'' + 1)) := by
        have := bv_ofNat_add_neg8_small (n := 8 * (rem'' + 1 + 1)) (by omega) (by omega)
        rwa [show 8 * (rem'' + 1 + 1) - 8 = 8 * (rem'' + 1) by omega] at this
      have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 71) := by
        simp only [s1, SymState.toState_pc, vtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hsub_eq, bne_iff_ne.mpr hne0, ↓reduceIte]
        have h := bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 71)) 0#64
        simp only [BitVec.add_zero] at h; exact h
      obtain ⟨t, hst2, hpc2, ht28, htcopy, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ht28, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          have hkeep := hmem2 (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep, hs1_eq]
        | succ j' =>
          have hc := htcopy j' (by omega)
          rw [show done + 1 + j' = done + (j' + 1) by omega] at hc
          rw [hc]
          apply hs1_ne
          intro heq; have := congrArg BitVec.toNat heq
          rw [show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl,
              show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl,
              bv_ofNat_add, bv_ofNat_add,
              bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
          omega
      · intro a ha
        have hout := ha (0x1000 + 16 + 8 * done, 0x1000 + 16 + 16 * L) (by simp)
        rw [hmem2 a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega

private theorem vtZp_loop (endWord : Nat) (hend : endWord ≤ 48) :
    ∀ (rem curWord : Nat) (s : MachineState),
      1 ≤ rem → curWord + rem = endWord →
      s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 81) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * endWord) →
      ∃ t : MachineState,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 84) ∧
        (∀ w, curWord ≤ w → w < endWord → t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1000 + 8 * curWord, 0x1000 + 8 * endWord)] s t := by
  have hsubZp : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 81)) vtBlkLeafZp :=
    CodeAt.sub codeAt_verTree_verify 81 3 (by rw [verTreeCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro curWord s _ hce hpc hx28 hx29
    have hdst : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 8 * curWord) := by
      rw [hx28, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add]
    have hobl : vtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, vtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hdst,
        BitVec.add_zero]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_small (by omega)]; omega)
    have hst1 : Steps verifyImage s 3 3 _ := symRun_reloc vtSymLeafZp vtIndepLeafZp hsubZp s hpc hobl
    set s1 := vtSymLeafZp.res.st.toState s
      (vtSymLeafZp.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved vtPresLeafZp s _
    have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (curWord + 1)) := by
      simp only [s1, SymState.toState_getReg, vtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval,
        hx28, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (ADDR_HBUF + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_eq : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord)) = 0#64 := by
      simp only [s1, SymState.toState_getMem, vtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28,
        BitVec.add_zero, ↓reduceIte]
    have hs1_ne : ∀ a : Word, a ≠ ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, vtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28]
      simp [hne]
    have hslt : BitVec.slt (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord) + 8#64)
        (ADDR_HBUF + BitVec.ofNat 64 (8 * endWord)) = decide (curWord + 1 < endWord) := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, BitVec.add_assoc,
          show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_slt_small (by omega) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    cases rem' with
    | zero =>
      have hnotlt : ¬ (curWord + 1 < endWord) := by omega
      have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 84) := by
        simp only [s1, SymState.toState_pc, vtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx28, hx29, hslt, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 81)) 0xc#64
      refine ⟨s1, hst1, hpc1, ?_, hregs1, ?_⟩
      · intro w hlo hhi
        have hweq : w = curWord := by omega
        subst hweq; exact hs1_eq
      · intro a ha
        have hout := ha (0x1000 + 8 * curWord, 0x1000 + 8 * endWord) (by simp)
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega
    | succ rem'' =>
      have hlt : curWord + 1 < endWord := by omega
      have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 81) := by
        simp only [s1, SymState.toState_pc, vtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval,
          hx28, hx29, hslt, hlt, decide_true, ↓reduceIte]
        have h := bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 81)) 0#64
        simp only [BitVec.add_zero] at h; exact h
      obtain ⟨t, hst2, hpc2, htzero, hregs2, hmem2⟩ :=
        ih (curWord + 1) s1 (by omega) (by omega) hpc1 hs1_x28 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro w hlo hhi
        by_cases hweq : w = curWord
        · subst w
          have hkeep := hmem2 (ADDR_HBUF + BitVec.ofNat 64 (8 * curWord)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep, hs1_eq]
        · exact htzero w (by omega) hhi
      · intro a ha
        have hout := ha (0x1000 + 8 * curWord, 0x1000 + 8 * endWord) (by simp)
        rw [hmem2 a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)]
        apply hs1_ne a
        intro heq; rw [heq, show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)] at hout
        omega


private def vtLeafClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30]

private def vtLeafPreSteps (isWct : Bool) (layer : Nat) : Nat :=
  if isWct then (if layer < 2 then 91 else 97) else 281

private theorem vtLeafHash_spec (isWct : Bool) (layer tree leaf : Nat) (endpoints : List Node)
    (hl : layer < 16) (hlf : leaf < 4096)
    (hlen : endpoints.length = treeL isWct layer)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 54))
    (hs0 : s.getReg .x8 = if isWct then 1#64 else 0#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (treeL isWct layer))
    (hebuf : ∀ j (hj : j < endpoints.length),
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 endpoints[j] ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 endpoints[j]) :
    SimRun verifyImage s
      (hQuery (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints))
      (if isWct then 105 else 289)
      (fun t ans cost =>
        t.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 96) ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = nodeLo0 (ansNodeParity (0 % 2 == 1) ans) ∧
        t.getReg .x24 = nodeLo1 (ansNodeParity (0 % 2 == 1) ans) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity (0 % 2 == 1) ans)) ∧
        t.getReg .x26 = BitVec.ofNat 64 leaf ∧
        RegsPreserved vtLeafClob s t ∧
        MemEqOutside verTreeScratchMem s t ∧
        cost.steps ≤ (if isWct then 105 else 289) ∧
        cost.cycles ≤ (if isWct then 364 else 1068) ∧
        cost.blocks = (if isWct then 2 else 6) ∧
        cost.calls = 1) := by
  set L := treeL isWct layer
  set b := if isWct then 2 else 6
  have hL_le : L ≤ 20 := (treeL_bounds isWct layer).2
  have hb_ge1 : 1 ≤ b := by cases isWct <;> decide
  have hsubL0 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 54)) vtBlkLeaf0 :=
    CodeAt.sub codeAt_verTree_verify 54 3 (by rw [verTreeCode_len]; decide)
  have hsubL0W : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 57)) vtBlkLeaf0Wct :=
    CodeAt.sub codeAt_verTree_verify 57 1 (by rw [verTreeCode_len]; decide)
  have hsubL1 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 58)) vtBlkLeaf1 :=
    CodeAt.sub codeAt_verTree_verify 58 13 (by rw [verTreeCode_len]; decide)
  have hsubLen0 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 77)) vtBlkLeafLen0 :=
    CodeAt.sub codeAt_verTree_verify 77 2 (by rw [verTreeCode_len]; decide)
  have hsubLen0W : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 79)) vtBlkLeafLen0Wct :=
    CodeAt.sub codeAt_verTree_verify 79 1 (by rw [verTreeCode_len]; decide)
  have hsubLen1 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 80)) vtBlkLeafLen1 :=
    CodeAt.sub codeAt_verTree_verify 80 1 (by rw [verTreeCode_len]; decide)
  have hsubPre : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 84)) vtBlkLeafPre :=
    CodeAt.sub codeAt_verTree_verify 84 4 (by rw [verTreeCode_len]; decide)
  have hsubPost : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 89)) vtBlkLeafPost :=
    CodeAt.sub codeAt_verTree_verify 89 7 (by rw [verTreeCode_len]; decide)
  have hecall_code : verTreeCode[88]? = some 0x00000073#32 := rfl
  -- 1. [44..47] t1 = HBUF, t0 = kind_leaf
  have hst0 : Steps verifyImage s 3 3 _ := symRun_reloc vtSymLeaf0 vtIndepLeaf0 hsubL0 s hpc trivial
  set s1a := vtSymLeaf0.res.st.toState s
    (vtSymLeaf0.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 54) - 0x1000#64))
  have hregs1a : RegsPreserved [.x5, .x6] s s1a := SymState.regsPreserved vtPresLeaf0 s _
  have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilLeaf0 s _
  have hs1a_x6 : s1a.getReg .x6 = ADDR_HBUF := by simp [s1a, vtSymLeaf0.res, RegFile.get, E.eval, ADDR_HBUF]
  have hkl_step : ∃ s1 : MachineState,
      Steps verifyImage s (if isWct then 4 else 3) (if isWct then 4 else 3) s1 ∧
      s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 58) ∧
      s1.getReg .x5 = BitVec.ofNat 64 (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) ∧
      s1.getReg .x6 = ADDR_HBUF ∧
      RegsPreserved [.x5, .x6] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
    cases isWct with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0 ⊢
      refine ⟨s1a, hst0, ?_, ?_, hs1a_x6, hregs1a, hmem1a⟩
      · simp only [s1a, SymState.toState_pc, vtSymLeaf0.res, E.eval, CmpOp.eval, hs0,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 54)) 0x10#64
      · simp [s1a, vtSymLeaf0.res, RegFile.get, E.eval, KIND_WOTS_LEAF]
    | true =>
      simp only [↓reduceIte] at hs0 ⊢
      have hpc1a : s1a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 57) := by
        simp only [s1a, SymState.toState_pc, vtSymLeaf0.res, E.eval, CmpOp.eval, hs0]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 54)) 0xc#64
      have hstW : Steps verifyImage s1a 1 1 _ := symRun_reloc vtSymLeaf0Wct vtIndepLeaf0Wct hsubL0W s1a hpc1a trivial
      set s1b := vtSymLeaf0Wct.res.st.toState s1a
        (vtSymLeaf0Wct.res.pc.eval s1a + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
      have hregs1b : RegsPreserved [.x5] s1a s1b := SymState.regsPreserved vtPresLeaf0Wct s1a _
      have hmem1b : ∀ a, s1b.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilLeaf0Wct s1a _ a).trans (hmem1a a)
      refine ⟨s1b, Steps.of_eq (hst0.trans hstW) rfl rfl, ?_, ?_,
        by rw [hregs1b .x6 (by decide), hs1a_x6],
        hregs1a.trans hregs1b (fun _ h => h) (by decide), hmem1b⟩
      · simp only [s1b, SymState.toState_pc, vtSymLeaf0Wct.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 57)) 4#64
      · simp [s1b, vtSymLeaf0Wct.res, RegFile.get, E.eval, KIND_WCT_LEAF]
  obtain ⟨s1, hstKL, hpc1, hs1_x5, hs1_x6, hregs1, hmem1⟩ := hkl_step
  -- 2. [48..60] write HBUF[0], HBUF[8]; init copy ptrs
  have hobl1 : vtSymLeaf1.res.obligs s1 := by
    simp only [Result.obligs, vtSymLeaf1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_x6, ADDR_HBUF]
    decide
  have hst1 : Steps verifyImage s1 13 13 _ := symRun_reloc vtSymLeaf1 vtIndepLeaf1 hsubL1 s1 hpc1 hobl1
  set s2 := vtSymLeaf1.res.st.toState s1
    (vtSymLeaf1.res.pc.eval s1 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 58) - 0x1000#64))
  have hpc2 : s2.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 71) := by
    simp only [s2, SymState.toState_pc, vtSymLeaf1.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 58)) 0x34#64
  have hregs2 : RegsPreserved [.x5, .x7, .x28, .x29] s1 s2 := SymState.regsPreserved vtPresLeaf1 s1 _
  have hs2_m0 : s2.getMem ADDR_HBUF =
      packHdr0 TAG_CIRCUIT (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) layer leaf 0 0 (hiMaskOf endpoints) := by
    have h8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h42 : (42#64 : Word).toNat % 64 = 42 := rfl
    have hne : ADDR_HBUF ≠ ADDR_HBUF + 8#64 := by decide
    simp only [s2, SymState.toState_getMem, vtSymLeaf1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1_x6, hs1_x5, hregs1 .x9 (by decide), hs1, hregs1 .x20 (by decide), hs4,
      hregs1 .x23 (by decide), hs7, h8, h12, h16, h42, hne, ↓reduceIte]
    exact packHdr0_leaf_or isWct layer leaf endpoints hl hlf (by omega)
  have hs2_m8 : s2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp only [s2, SymState.toState_getMem, vtSymLeaf1.res, memEval, Addr.eval, E.eval,
      hs1_x6, hregs1 .x18 (by decide), hs2, ↓reduceIte]
  have hs2_mne : ∀ a : Word, a ≠ ADDR_HBUF → a ≠ ADDR_HBUF + 8#64 → s2.getMem a = s.getMem a := by
    intro a h0 h8
    simp only [s2, SymState.toState_getMem, vtSymLeaf1.res, memEval, Addr.eval, E.eval, hs1_x6]
    simp [h0, h8, hmem1]
  have hs2_x7 : s2.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s2, vtSymLeaf1.res, RegFile.get, E.eval, ADDR_EBUF]
  have hs2_x28 : s2.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s2, vtSymLeaf1.res, RegFile.get, E.eval, BinOp.eval, hs1_x6]
  have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    simp only [s2, SymState.toState_getReg, vtSymLeaf1.res, RegFile.get, E.eval, BinOp.eval,
      hregs1 .x24 (by decide), hs8, hsh4, bv_ofNat_shl]
    congr 1; omega
  -- 3. [61..66] copy 2*L doublewords from EBUF to HBUF+16
  obtain ⟨s3, hstCp, hpc3, hs3_x28, hs3_copy, hregs3, hmem3⟩ :=
    vtCp_loop L hL_le (2 * L) 0 s2 (by have := (treeL_bounds isWct layer).1; omega) (by omega) hpc2 hs2_x7 hs2_x28 hs2_x29
  -- 4. [67..70] set a1 = 128 or 384, t4 = HBUF + a1
  have hstLen0 : Steps verifyImage s3 2 2 _ := symRun_reloc vtSymLeafLen0 vtIndepLeafLen0 hsubLen0 s3 hpc3 trivial
  set s4a := vtSymLeafLen0.res.st.toState s3
    (vtSymLeafLen0.res.pc.eval s3 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 77) - 0x1000#64))
  have hregs4a : RegsPreserved [.x11] s3 s4a := SymState.regsPreserved vtPresLeafLen0 s3 _
  have hmem4a : ∀ a, s4a.getMem a = s3.getMem a := SymState.memEq_of_nil vtMemNilLeafLen0 s3 _
  have hs3_s0 : s3.getReg .x8 = if isWct then 1#64 else 0#64 := by
    rw [hregs3 .x8 (by decide), hregs2 .x8 (by decide), hregs1 .x8 (by decide), hs0]
  have hlen_step : ∃ s4 : MachineState,
      Steps verifyImage s3 (if isWct then 3 else 2) (if isWct then 3 else 2) s4 ∧
      s4.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 80) ∧
      s4.getReg .x11 = BitVec.ofNat 64 (64 * b) ∧
      RegsPreserved [.x11] s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
    cases isWct with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs3_s0 ⊢
      refine ⟨s4a, hstLen0, ?_, ?_, hregs4a, hmem4a⟩
      · simp only [s4a, SymState.toState_pc, vtSymLeafLen0.res, E.eval, CmpOp.eval, hs3_s0,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 77)) 0xc#64
      · simp [s4a, vtSymLeafLen0.res, RegFile.get, E.eval, b]
    | true =>
      simp only [↓reduceIte] at hs3_s0 ⊢
      have hpc4a : s4a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 79) := by
        simp only [s4a, SymState.toState_pc, vtSymLeafLen0.res, E.eval, CmpOp.eval, hs3_s0]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 77)) 8#64
      have hstW : Steps verifyImage s4a 1 1 _ := symRun_reloc vtSymLeafLen0Wct vtIndepLeafLen0Wct hsubLen0W s4a hpc4a trivial
      set s4b := vtSymLeafLen0Wct.res.st.toState s4a
        (vtSymLeafLen0Wct.res.pc.eval s4a + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
      have hregs4b : RegsPreserved [.x11] s4a s4b := SymState.regsPreserved vtPresLeafLen0Wct s4a _
      have hmem4b : ∀ a, s4b.getMem a = s3.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilLeafLen0Wct s4a _ a).trans (hmem4a a)
      refine ⟨s4b, Steps.of_eq (hstLen0.trans hstW) rfl rfl, ?_, ?_,
        hregs4a.trans hregs4b (fun _ h => h) (fun _ h => h), hmem4b⟩
      · simp only [s4b, SymState.toState_pc, vtSymLeafLen0Wct.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 79)) 4#64
      · simp [s4b, vtSymLeafLen0Wct.res, RegFile.get, E.eval, b]
  obtain ⟨s4, hstLen, hpc4, hs4_11, hregs4, hmem4⟩ := hlen_step
  have hstLen1 : Steps verifyImage s4 1 1 _ := symRun_reloc vtSymLeafLen1 vtIndepLeafLen1 hsubLen1 s4 hpc4 trivial
  set s5 := vtSymLeafLen1.res.st.toState s4
    (vtSymLeafLen1.res.pc.eval s4 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 80) - 0x1000#64))
  have hpc5 : s5.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 81) := by
    simp only [s5, SymState.toState_pc, vtSymLeafLen1.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 80)) 4#64
  have hregs5 : RegsPreserved [.x29] s4 s5 := SymState.regsPreserved vtPresLeafLen1 s4 _
  have hmem5 : ∀ a, s5.getMem a = s3.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilLeafLen1 s4 _ a).trans (hmem4 a)
  have hs4_x6 : s4.getReg .x6 = ADDR_HBUF := by
    rw [hregs4 .x6 (by decide), hregs3 .x6 (by decide), hregs2 .x6 (by decide), hs1_x6]
  have hs5_x28 : s5.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (8 * (2 + 2 * L)) := by
    rw [hregs5 .x28 (by decide), hregs4 .x28 (by decide), hs3_x28]
    congr 2; omega
  have hs5_x29 : s5.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (8 * (8 * b)) := by
    simp only [s5, SymState.toState_getReg, vtSymLeafLen1.res, RegFile.get, E.eval, BinOp.eval,
      hs4_x6, hs4_11]
    congr 2; omega
  -- 5. [71..73] zero-pad HBUF[16+16*L .. 64*b)
  set zpRem := 8 * b - (2 + 2 * L)
  have hzp_ge1 : 1 ≤ zpRem := by cases isWct <;> (try by_cases h2 : layer < 2) <;> simp [zpRem, b, L, treeL, wctLc, WCT_LC_A, WCT_LC_B, HT_L, *]
  have hzp_sum : 2 + 2 * L + zpRem = 8 * b := by cases isWct <;> (try by_cases h2 : layer < 2) <;> simp [zpRem, b, L, treeL, wctLc, WCT_LC_A, WCT_LC_B, HT_L, *]
  obtain ⟨s6, hstZp, hpc6, hs6_zero, hregs6, hmem6⟩ :=
    vtZp_loop (8 * b) (by cases isWct <;> decide) zpRem (2 + 2 * L) s5
      hzp_ge1 hzp_sum hpc5 hs5_x28 hs5_x29
  -- 6. [74..77] pre-ecall setup
  have hstPre : Steps verifyImage s6 4 4 _ := symRun_reloc vtSymLeafPre vtIndepLeafPre hsubPre s6 hpc6 trivial
  set s7 := vtSymLeafPre.res.st.toState s6
    (vtSymLeafPre.res.pc.eval s6 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
  have hpc7 : s7.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 88) := by
    simp only [s7, SymState.toState_pc, vtSymLeafPre.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 84)) 0x10#64
  have hregs7 : RegsPreserved [.x5, .x10, .x12] s6 s7 := SymState.regsPreserved vtPresLeafPre s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil vtMemNilLeafPre s6 _
  have hs7_x5 : s7.getReg .x5 = 0#64 := by simp [s7, vtSymLeafPre.res, RegFile.get, E.eval]
  have hs7_x10 : s7.getReg .x10 = ADDR_HBUF := by
    have hs6_x6 : s6.getReg .x6 = ADDR_HBUF := by
      rw [hregs6 .x6 (by decide), hregs5 .x6 (by decide), hs4_x6]
    simp [s7, vtSymLeafPre.res, RegFile.get, E.eval, hs6_x6]
  have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 (64 * b) := by
    rw [hregs7 .x11 (by decide), hregs6 .x11 (by decide), hregs5 .x11 (by decide), hs4_11]
  have hs7_x12 : s7.getReg .x12 = ADDR_HOUT := by
    simp [s7, vtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hregs_s7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s7 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs7 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs6 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs5 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs4 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs3 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs2 (by decide))
    exact regsPreserved_mono hregs1 (by decide)
  have hmem_s7_scratch : MemEqOutside verTreeScratchMem s s7 := by
    intro a ha
    have hout := ha (0x1000, 0x1180) (by simp [verTreeScratchMem])
    rw [hmem7 a, hmem6 a (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
      have : 8 * (8 * b) ≤ 0x180 := by cases isWct <;> decide
      omega),
      hmem5 a, hmem3 a (by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
      omega)]
    exact hs2_mne a
      (by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout)
      (by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout)
  -- 7. [78] ecall hash
  have hfEcall : fetch verifyImage s7 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_verTree_verify 88 _ hecall_code s7 hpc7, decode_ecall]
  have hvalid : hashArgumentsValid s7 = true :=
    hashArgumentsValid_of s7 ADDR_HBUF ADDR_HOUT b hs7_x10 hs7_x11 hs7_x12 hb_ge1
      (by decide) (by cases isWct <;> decide) (by decide) (by decide)
  have hquery : hashInput s7 =
      (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints) := by
    rw [hashInput_eq_mkQuery s7 ADDR_HBUF b hb_ge1 hs7_x10 hs7_x11 (by decide) (by cases isWct <;> decide)]
    have hq_def : (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints) =
        wireCircuit b hb_ge1 (if isWct then KIND_WCT_LEAF else KIND_WOTS_LEAF) layer tree leaf 0 0 endpoints := by
      cases isWct <;> rfl
    rw [hq_def]; unfold wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmem7]
    by_cases hw0 : w = 0
    · subst hw0
      simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      rw [hmem6 ADDR_HBUF (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            simp [ADDR_HBUF]),
          hmem5 ADDR_HBUF, hmem3 ADDR_HBUF (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            simp [ADDR_HBUF]),
          hs2_m0]
    · by_cases hw1 : w = 1
      · subst hw1
        simp only [Nat.mul_one, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        rw [hmem6 (ADDR_HBUF + 8#64) (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              simp [ADDR_HBUF]; omega),
            hmem5 (ADDR_HBUF + 8#64), hmem3 (ADDR_HBUF + 8#64) (by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              simp [ADDR_HBUF]),
            hs2_m8]
      · simp only [hw0, hw1, ↓reduceIte]
        by_cases hwin : w < 2 + 2 * L
        · have hkeep6 := hmem6 (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) (by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
            rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega)
          rw [hkeep6, hmem5]
          have hcp := hs3_copy (w - 2) (by omega)
          simp only [Nat.zero_add, show 16 + 8 * (w - 2) = 8 * w by omega] at hcp
          rw [hcp, hs2_mne _
            (by intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at this
                simp [ADDR_HBUF] at this; omega)
            (by intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_EBUF = BitVec.ofNat 64 0x1A00 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at this
                simp [ADDR_HBUF] at this; omega)]
          have hidx_lt : (w - 2) / 2 < endpoints.length := by rw [hlen]; omega
          obtain ⟨he0, he1⟩ := hebuf ((w - 2) / 2) hidx_lt
          unfold nodesPayloadWord
          rw [List.getElem?_eq_getElem hidx_lt]
          by_cases heven : (w - 2) % 2 = 0
          · simp only [heven, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega]; exact he0
          · simp only [heven, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega]; exact he1
        · rw [hs6_zero w (by omega) hw]
          unfold nodesPayloadWord
          rw [List.getElem?_eq_none (by rw [hlen]; omega)]
          rfl

  have hpre_steps_eq : (if isWct then 4 else 3) + 13 + 6 * (2 * L) + (if isWct then 3 else 2) + 1 +
      3 * zpRem + 4 = vtLeafPreSteps isWct layer := by
    cases isWct <;> (try by_cases h2 : layer < 2) <;>
      simp [vtLeafPreSteps, zpRem, b, L, treeL, wctLc, WCT_LC_A, WCT_LC_B, HT_L, *]
  have hpre_le : vtLeafPreSteps isWct layer ≤ if isWct then 97 else 281 := by
    cases isWct <;> (try by_cases h2 : layer < 2) <;> simp [vtLeafPreSteps, *]
  have hstAllPre : Steps verifyImage s (vtLeafPreSteps isWct layer) (vtLeafPreSteps isWct layer) s7 :=
    Steps.of_eq ((((((hstKL.trans hst1).trans hstCp).trans hstLen).trans hstLen1).trans hstZp).trans hstPre)
      hpre_steps_eq hpre_steps_eq
  have hPreHash := SimRun.steps_then hstAllPre (SimRun.of_hash hfEcall hs7_x5 hvalid hquery)
  -- 8. [89..95] load s7, s8 from HOUT, set s9 = 0 (level 0 = 128b!), s10 = s4, s6 = 0
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c₁ : ExecCost),
      (∃ c', (u = writeHash s7 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints).blocks,
                     (if isWct then wireWctLeaf layer tree leaf endpoints else wireWotsLeaf layer tree leaf endpoints).blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧
            c₁ = (ExecCost.mk (vtLeafPreSteps isWct layer) (vtLeafPreSteps isWct layer) 0 0).add c') →
      c₁.steps ≤ vtLeafPreSteps isWct layer + 1 →
      Steps verifyImage u 7 7
        (vtSymLeafPost.res.st.toState u (vtSymLeafPost.res.pc.eval u + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 89) - 0x1000#64))) := by
    rintro u ans c₁ ⟨c', ⟨rfl, _⟩, _, _⟩ _
    have hupc : (writeHash s7 ans).pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 89) := by
      rw [writeHash_pc, hpc7, BitVec.add_assoc]; rfl
    have hoblPost : vtSymLeafPost.res.obligs (writeHash s7 ans) := by
      simp only [Result.obligs, vtSymLeafPost.res, Oblig.all]
    exact symRun_reloc vtSymLeafPost vtIndepLeafPost hsubPost (writeHash s7 ans) hupc hoblPost
  have hFull := SimRun.then_steps hPreHash hPost
  refine hFull.conseq (m₂ := if isWct then 105 else 289)
    (by cases isWct <;> simp only [↓reduceIte, Bool.false_eq_true] at hpre_le ⊢ <;> omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hwWords := writeHash_getMem_words s7 ans
  rw [hs7_x12] at hwWords
  let pcT := vtSymLeafPost.res.pc.eval (writeHash s7 ans) + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 89) - 0x1000#64)
  have hregsPost : RegsPreserved [.x7, .x22, .x23, .x24, .x25, .x26] (writeHash s7 ans)
      (vtSymLeafPost.res.st.toState (writeHash s7 ans) pcT) :=
    SymState.regsPreserved vtPresLeafPost (writeHash s7 ans) pcT
  have hmemPost : ∀ a, (vtSymLeafPost.res.st.toState (writeHash s7 ans) pcT).getMem a = (writeHash s7 ans).getMem a :=
    SymState.memEq_of_nil vtMemNilLeafPost (writeHash s7 ans) pcT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, vtSymLeafPost.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 89)) 0x1c#64
  · simp [vtSymLeafPost.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval,
      show (0x1200#64 : Word) = ADDR_HOUT by rfl, hwWords.1, nodeLo0_ansNodeParity]
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval,
      show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hwWords.2.1, nodeLo1_ansNodeParity]
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval,
      show ((0 : Nat) % 2 == 1) = false by decide, nodeHiBit, nodeHi_ansNodeParity_false]
    rfl
  · simp only [SymState.toState_getReg, vtSymLeafPost.res, RegFile.get, E.eval,
      writeHash_getReg, hregs_s7 .x20 (by decide), hs4]
  · exact (hregs_s7.trans (writeHash_regsPreserved [] s7 ans) (fun _ h => h) (by simp)).trans
      hregsPost (by decide) (by decide)
  · intro a ha
    have hout := ha (0x1200, 0x1220) (by simp [verTreeScratchMem])
    rw [hmemPost a, writeHash_getMem_ne s7 ans a
      (by rw [hs7_x12]; intro h; rw [h] at hout; simp [ADDR_HOUT] at hout)
      (by rw [hs7_x12]; intro h; rw [h] at hout; simp [ADDR_HOUT] at hout)
      (by rw [hs7_x12]; intro h; rw [h] at hout; simp [ADDR_HOUT] at hout)
      (by rw [hs7_x12]; intro h; rw [h] at hout; simp [ADDR_HOUT] at hout)]
    exact hmem_s7_scratch a ha
  · simp only [ExecCost.add]; cases isWct <;> simp only [↓reduceIte, Bool.false_eq_true] at hpre_le ⊢ <;> omega
  · cases isWct <;> simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, ↓reduceIte, Bool.false_eq_true] at hpre_le ⊢
    · rw [blocks_wireWotsLeaf]; omega
    · rw [blocks_wireWctLeaf]; omega
  · cases isWct <;> simp [ExecCost.add, b]
  · simp [ExecCost.add]

/-! ============================================================================
    SECTION 6: Phase D — Authentication Path Climb (`authClimbM`, bipartite)
    ============================================================================ -/

private def vtAuthClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30]

set_option maxHeartbeats 400000 in
private theorem vtAuth_iter (isWct : Bool) (layer tree height authBase lvl nidx : Nat)
    (lo : BitVec 128) (hiBits : BitVec HI_BITS) (curRaw : BitVec 256)
    (hl : layer < 5) (hn : nidx < 4096) (hlv : lvl < height) (hh : height ≤ 9)
    (hidx : authBase + lvl < TOTAL_NODES)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 96))
    (hs0 : s.getReg .x8 = if isWct then 1#64 else 0#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (authBase + lvl))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 lvl)
    (hs7 : s.getReg .x23 = nodeLo0 (ansNodeParity (lvl % 2 == 1) curRaw))
    (hs8 : s.getReg .x24 = nodeLo1 (ansNodeParity (lvl % 2 == 1) curRaw))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity (lvl % 2 == 1) curRaw)))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 nidx)
    (hlo : SigNodeLoAt s (authBase + lvl) lo)
    (hhi : lvl % 2 = 1 → SigHiBitAt s ((if isWct then wctAuthHiBase layer else htAuthHiBase layer) + lvl / 2)
        (hiBits.getLsbD ((if isWct then wctAuthHiBase layer else htAuthHiBase layer) + lvl / 2))) :
    let authHiBase := if isWct then wctAuthHiBase layer else htAuthHiBase layer
    let cur := ansNodeParity (lvl % 2 == 1) curRaw
    let sib := mkNode lo (if lvl % 2 = 1 then hiBits.getLsbD (authHiBase + lvl / 2) else false)
    let left := if nidx % 2 = 0 then cur else sib
    let right := if nidx % 2 = 0 then sib else cur
    SimRun verifyImage s (hQuery (wireH isWct layer tree (nidx / 2) (lvl + 1) left right)) 69
      (fun t ans cost =>
        t.pc = (if lvl + 1 < height then VR_PC_ver_tree + BitVec.ofNat 64 (4 * 96)
                else VR_PC_ver_tree + BitVec.ofNat 64 (4 * 155)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (authBase + lvl + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (lvl + 1) ∧
        t.getReg .x23 = nodeLo0 (ansNodeParity ((lvl + 1) % 2 == 1) ans) ∧
        t.getReg .x24 = nodeLo1 (ansNodeParity ((lvl + 1) % 2 == 1) ans) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity ((lvl + 1) % 2 == 1) ans)) ∧
        t.getReg .x26 = BitVec.ofNat 64 (nidx / 2) ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved vtAuthClob s t ∧
        MemEqOutside verTreeScratchMem s t ∧
        cost.steps ≤ 69 ∧
        cost.cycles ≤ 198 ∧
        cost.blocks = 1 ∧
        cost.calls = 1) := by
  intro authHiBase cur sib left right
  have hl16 : layer < 16 := by omega
  have hsubA0 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 96)) vtBlkAuth0 :=
    CodeAt.sub codeAt_verTree_verify 96 3 (by rw [verTreeCode_len]; decide)
  have hsubA0O0 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 99)) vtBlkAuth0Odd0 :=
    CodeAt.sub codeAt_verTree_verify 99 2 (by rw [verTreeCode_len]; decide)
  have hsubA0OH : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 101)) vtBlkAuth0OddHt :=
    CodeAt.sub codeAt_verTree_verify 101 1 (by rw [verTreeCode_len]; decide)
  have hsubA0O1 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 102)) vtBlkAuth0Odd1 :=
    CodeAt.sub codeAt_verTree_verify 102 2 (by rw [verTreeCode_len]; decide)
  have hsubA0C : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 104)) vtBlkAuth0Call :=
    CodeAt.sub codeAt_verTree_verify 104 1 (by rw [verTreeCode_len]; decide)
  have hsubA1 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 106)) vtBlkAuth1 :=
    CodeAt.sub codeAt_verTree_verify 106 6 (by rw [verTreeCode_len]; decide)
  have hsubAL : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 112)) vtBlkAuthLeft :=
    CodeAt.sub codeAt_verTree_verify 112 7 (by rw [verTreeCode_len]; decide)
  have hsubAR : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 119)) vtBlkAuthRight :=
    CodeAt.sub codeAt_verTree_verify 119 6 (by rw [verTreeCode_len]; decide)
  have hsubH0 : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 125)) vtBlkAuthHdr0 :=
    CodeAt.sub codeAt_verTree_verify 125 2 (by rw [verTreeCode_len]; decide)
  have hsubH0W : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 127)) vtBlkAuthHdr0Wct :=
    CodeAt.sub codeAt_verTree_verify 127 1 (by rw [verTreeCode_len]; decide)
  have hsubPre : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 128)) vtBlkAuthPre :=
    CodeAt.sub codeAt_verTree_verify 128 18 (by rw [verTreeCode_len]; decide)
  have hsubPost : CodeAt verifyImage (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 147)) vtBlkAuthPost :=
    CodeAt.sub codeAt_verTree_verify 147 8 (by rw [verTreeCode_len]; decide)
  have hjal_rsn : verTreeCode[105]? = some 0x420000ef#32 := rfl
  have hecall_code : verTreeCode[146]? = some 0x00000073#32 := rfl
  -- 1. [96..104] compute a1 = if lvl % 2 = 1 then authHiBase + lvl/2 else -1, a0 = s5; [105] jal read_sig_node
  set hiBit? : Option Nat := if lvl % 2 = 1 then some (authHiBase + lvl / 2) else none
  have hlvl_and1 : (BitVec.ofNat 64 lvl &&& 1#64) = if lvl % 2 = 1 then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd lvl (Nat.pow_dvd_pow 2 (by decide))]
    by_cases h : lvl % 2 = 1
    · simp [h]
    · have h0 : lvl % 2 = 0 := by omega
      simp [h0]
  have hstA0 : Steps verifyImage s 3 3 _ := symRun_reloc vtSymAuth0 vtIndepAuth0 hsubA0 s hpc trivial
  set s0a := vtSymAuth0.res.st.toState s
    (vtSymAuth0.res.pc.eval s + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 96) - 0x1000#64))
  have hregs0a : RegsPreserved [.x5, .x11] s s0a := SymState.regsPreserved vtPresAuth0 s _
  have hmem0a : ∀ a, s0a.getMem a = s.getMem a := SymState.memEq_of_nil vtMemNilAuth0 s _
  have hauth_hi_step : ∃ (kH : Nat) (s0 : MachineState),
      kH ≤ 8 ∧ Steps verifyImage s kH kH s0 ∧
      s0.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 104) ∧
      s0.getReg .x11 = (if lvl % 2 = 1 then BitVec.ofNat 64 (authHiBase + lvl / 2) else 0xffffffffffffffff#64) ∧
      RegsPreserved [.x5, .x11] s s0 ∧
      (∀ a, s0.getMem a = s.getMem a) := by
    by_cases hodd : lvl % 2 = 1
    · have hpc0a : s0a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 99) := by
        simp only [s0a, SymState.toState_pc, vtSymAuth0.res, E.eval, CmpOp.eval, BinOp.eval,
          hs6, hlvl_and1, hodd, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 96)) 0xc#64
      have hs0a_8 : s0a.getReg .x8 = if isWct then 1#64 else 0#64 := by rw [hregs0a .x8 (by decide), hs0]
      have hs0a_9 : s0a.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregs0a .x9 (by decide), hs1]
      have hstO0 : Steps verifyImage s0a 2 2 _ := symRun_reloc vtSymAuth0Odd0 vtIndepAuth0Odd0 hsubA0O0 s0a hpc0a trivial
      set s0b := vtSymAuth0Odd0.res.st.toState s0a
        (vtSymAuth0Odd0.res.pc.eval s0a + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
      have hregs0b : RegsPreserved [.x11] s0a s0b := SymState.regsPreserved vtPresAuth0Odd0 s0a _
      have hmem0b : ∀ a, s0b.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilAuth0Odd0 s0a _ a).trans (hmem0a a)
      have hsh2 : (2#64 : Word).toNat % 64 = 2 := rfl
      have hs0b_11 : s0b.getReg .x11 = BitVec.ofNat 64 (4 * layer) := by
        simp only [s0b, SymState.toState_getReg, vtSymAuth0Odd0.res, RegFile.get, E.eval, BinOp.eval,
          hs0a_9, hsh2, bv_ofNat_shl]
        apply congrArg (BitVec.ofNat 64); omega
      have hbase_step : ∃ (kB : Nat) (s0c : MachineState),
          kB ≤ 3 ∧ Steps verifyImage s0a kB kB s0c ∧
          s0c.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 102) ∧
          s0c.getReg .x11 = BitVec.ofNat 64 authHiBase ∧
          RegsPreserved [.x11] s0a s0c ∧
          (∀ a, s0c.getMem a = s.getMem a) := by
        cases isWct with
        | true =>
          simp only [↓reduceIte, authHiBase, wctAuthHiBase] at hs0a_8 ⊢
          refine ⟨2, s0b, by omega, hstO0, ?_, hs0b_11, hregs0b, hmem0b⟩
          simp only [s0b, SymState.toState_pc, vtSymAuth0Odd0.res, E.eval, CmpOp.eval, hs0a_8]
          exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 99)) 0xc#64
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, authHiBase, htAuthHiBase] at hs0a_8 ⊢
          have hpc0b : s0b.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 101) := by
            simp only [s0b, SymState.toState_pc, vtSymAuth0Odd0.res, E.eval, CmpOp.eval, hs0a_8,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 99)) 8#64
          have hstOH : Steps verifyImage s0b 1 1 _ := symRun_reloc vtSymAuth0OddHt vtIndepAuth0OddHt hsubA0OH s0b hpc0b trivial
          set s0c := vtSymAuth0OddHt.res.st.toState s0b
            (vtSymAuth0OddHt.res.pc.eval s0b + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 101) - 0x1000#64))
          have hregs0c : RegsPreserved [.x11] s0b s0c := SymState.regsPreserved vtPresAuth0OddHt s0b _
          have hmem0c : ∀ a, s0c.getMem a = s.getMem a := fun a =>
            (SymState.memEq_of_nil vtMemNilAuth0OddHt s0b _ a).trans (hmem0b a)
          refine ⟨3, s0c, le_rfl, Steps.of_eq (hstO0.trans hstOH) rfl rfl, ?_, ?_,
            hregs0b.trans hregs0c (fun _ h => h) (fun _ h => h), hmem0c⟩
          · simp only [s0c, SymState.toState_pc, vtSymAuth0OddHt.res, E.eval]
            exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 101)) 4#64
          · simp only [s0c, SymState.toState_getReg, vtSymAuth0OddHt.res, RegFile.get, E.eval, BinOp.eval,
              hs0b_11, bv_ofNat_add]
            apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨kB, s0c, hkB, hstB, hpc0c, hs0c_11, hregs0c, hmem0c⟩ := hbase_step
      have hs0c_22 : s0c.getReg .x22 = BitVec.ofNat 64 lvl := by
        rw [hregs0c .x22 (by decide), hregs0a .x22 (by decide), hs6]
      have hstO1 : Steps verifyImage s0c 2 2 _ := symRun_reloc vtSymAuth0Odd1 vtIndepAuth0Odd1 hsubA0O1 s0c hpc0c trivial
      set s0d := vtSymAuth0Odd1.res.st.toState s0c
        (vtSymAuth0Odd1.res.pc.eval s0c + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 102) - 0x1000#64))
      have hregs0d : RegsPreserved [.x5, .x11] s0c s0d := SymState.regsPreserved vtPresAuth0Odd1 s0c _
      have hmem0d : ∀ a, s0d.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilAuth0Odd1 s0c _ a).trans (hmem0c a)
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      refine ⟨3 + kB + 2, s0d, by omega, Steps.of_eq ((hstA0.trans hstB).trans hstO1) rfl rfl, ?_, ?_,
        (hregs0a.trans hregs0c (fun _ h => h) (by decide)).trans hregs0d (fun _ h => h) (fun _ h => h), hmem0d⟩
      · simp only [s0d, SymState.toState_pc, vtSymAuth0Odd1.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 102)) 8#64
      · simp only [hodd, ↓reduceIte]
        simp only [s0d, SymState.toState_getReg, vtSymAuth0Odd1.res, RegFile.get, E.eval, BinOp.eval,
          hs0c_11, hs0c_22, hsh1, show (BitVec.ofNat 64 lvl >>> 1) = BitVec.ofNat 64 (lvl / 2) from
            by simpa using bv_ofNat_shr_small (a := lvl) (k := 1) (by omega), bv_ofNat_add]
    · have hpc0a : s0a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 104) := by
        simp only [s0a, SymState.toState_pc, vtSymAuth0.res, E.eval, CmpOp.eval, BinOp.eval,
          hs6, hlvl_and1, hodd, ↓reduceIte, beq_self_eq_true]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 96)) 0x20#64
      refine ⟨3, s0a, by omega, hstA0, hpc0a, ?_, hregs0a, hmem0a⟩
      simp only [hodd, ↓reduceIte]
      simp [s0a, vtSymAuth0.res, RegFile.get, E.eval]
  obtain ⟨kH, s0, hkH, hstH, hpc0, hs0_11, hregs0, hmem0⟩ := hauth_hi_step
  have hstA0C : Steps verifyImage s0 1 1 _ := symRun_reloc vtSymAuth0Call vtIndepAuth0Call hsubA0C s0 hpc0 trivial
  set s1 := vtSymAuth0Call.res.st.toState s0
    (vtSymAuth0Call.res.pc.eval s0 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 104) - 0x1000#64))
  have hpc1 : s1.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 105) := by
    simp only [s1, SymState.toState_pc, vtSymAuth0Call.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 104)) 4#64
  have hregs1 : RegsPreserved [.x10] s0 s1 := SymState.regsPreserved vtPresAuth0Call s0 _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilAuth0Call s0 _ a).trans (hmem0 a)
  have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 0x420#21)) := by
    rw [CodeAt.fetch_at codeAt_verTree_verify 105 _ hjal_rsn s1 hpc1, decode_jal_auth_rsn]
  have hstJal := Steps.of_jal_ra hfJal
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x420#21)
  have hpc2 : s2.pc = VR_PC_read_sig_node := by
    change s1.pc + signExtend21 0x420#21 = _; rw [hpc1]; decide
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (authBase + lvl) := by
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide)]
    simp [s1, vtSymAuth0Call.res, RegFile.get, E.eval, hregs0 .x21 (by decide), hs5]
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hlo2 : SigNodeLoAt s2 (authBase + lvl) lo :=
    ⟨by rw [hm2]; exact hlo.1, by rw [hm2]; exact hlo.2⟩
  obtain ⟨s3, hstRsn, hpc3', hs3_14, hs3_15, hs3_16, hregs3, hmem3⟩ :
      ∃ s3, Steps verifyImage s2 (if hiBit?.isSome then 16 else 8) (if hiBit?.isSome then 16 else 8) s3 ∧
        s3.pc = s2.getReg .x1 &&& ~~~1#64 ∧
        s3.getReg .x14 = nodeLo0 sib ∧
        s3.getReg .x15 = nodeLo1 sib ∧
        s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) ∧
        RegsPreserved readSigNodeClob s2 s3 ∧
        ∀ a, s3.getMem a = s2.getMem a := by
    have hs2_11 : s2.getReg .x11 = if lvl % 2 = 1 then BitVec.ofNat 64 (authHiBase + lvl / 2) else 0xFFFFFFFFFFFFFFFF#64 := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x11 _ (by decide),
          hregs1 .x11 (by decide), hs0_11]
    by_cases hodd : lvl % 2 = 1
    · have hbound : authHiBase + lvl / 2 < HI_BITS := by
        cases isWct <;> simp [authHiBase, wctAuthHiBase, htAuthHiBase, HI_BITS] <;> omega
      simpa only [hiBit?, hodd, ↓reduceIte, Option.isSome_some, sib] using
        readSigNode_spec_at codeAt_readSigNode_verify (authBase + lvl) hidx lo hiBits (some (authHiBase + lvl / 2))
          (fun b hb => by cases hb; exact hbound)
          s2 hpc2 hs2_a0 (by rw [hs2_11, if_pos hodd]) hlo2
          (fun b hb => by cases hb; unfold SigHiBitAt MachineState.getByte; rw [hm2]; exact hhi hodd)
    · simpa only [hiBit?, hodd, ↓reduceIte, Option.isSome_none, sib] using
        readSigNode_spec_at codeAt_readSigNode_verify (authBase + lvl) hidx lo hiBits none
          (fun _ hb => by cases hb) s2 hpc2 hs2_a0
          (by rw [hs2_11, if_neg hodd]) hlo2 (fun _ hb => by cases hb)
  have hpc3 : s3.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 106) := by
    rw [hpc3']; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16] s s3 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs3 (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs1 (by decide))
    exact regsPreserved_mono hregs0 (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => (hmem3 a).trans (hm2 a)
  set kRsn := if hiBit?.isSome then 16 else 8
  have hkRsn_le : kRsn ≤ 16 := by dsimp only [kRsn]; split_ifs <;> omega
  have hstA1 : Steps verifyImage s3 6 6 _ := symRun_reloc vtSymAuth1 vtIndepAuth1 hsubA1 s3 hpc3 trivial
  set s4 := vtSymAuth1.res.st.toState s3
    (vtSymAuth1.res.pc.eval s3 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 106) - 0x1000#64))
  have hregs4 : RegsPreserved [.x6, .x21, .x22, .x26, .x28] s3 s4 := SymState.regsPreserved vtPresAuth1 s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vtMemNilAuth1 s3 _ a).trans (hmem_s3 a)
  have hs4_x6 : s4.getReg .x6 = ADDR_HBUF := by simp [s4, vtSymAuth1.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 (authBase + lvl + 1) := by
    simp only [s4, SymState.toState_getReg, vtSymAuth1.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x21 (by decide), hs5, bv_ofNat_add]
  have hs4_x22 : s4.getReg .x22 = BitVec.ofNat 64 (lvl + 1) := by
    simp only [s4, SymState.toState_getReg, vtSymAuth1.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x22 (by decide), hs6, bv_ofNat_add]
  have hs4_x26 : s4.getReg .x26 = BitVec.ofNat 64 (nidx / 2) := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    simp only [s4, SymState.toState_getReg, vtSymAuth1.res, RegFile.get, E.eval, BinOp.eval,
      hregs_s3 .x26 (by decide), hs10, hsh1]
    simpa using bv_ofNat_shr_small (a := nidx) (k := 1) (by omega)
  have hand1 : (BitVec.ofNat 64 nidx &&& 1#64) = BitVec.ofNat 64 (nidx % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd nidx (Nat.pow_dvd_pow 2 (by decide)),
        Nat.mod_eq_of_lt (lt_trans (by omega : nidx % 2 < 2) (by decide))]
  -- 3. [95..107] branch on nidx % 2: store left/right to HBUF[16..48), set t4, t5
  have hlr_step : ∃ (kLR : Nat) (s5 : MachineState),
      kLR ≤ 7 ∧ Steps verifyImage s4 kLR kLR s5 ∧
      s5.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 125) ∧
      s5.getReg .x29 = (BitVec.ofNat 64 (nodeHiBit left) <<< 42) ∧
      s5.getReg .x30 = (BitVec.ofNat 64 (nodeHiBit right) <<< 43) ∧
      s5.getMem (ADDR_HBUF + 16#64) = nodeLo0 left ∧
      s5.getMem (ADDR_HBUF + 24#64) = nodeLo1 left ∧
      s5.getMem (ADDR_HBUF + 32#64) = nodeLo0 right ∧
      s5.getMem (ADDR_HBUF + 40#64) = nodeLo1 right ∧
      RegsPreserved [.x29, .x30] s4 s5 ∧
      (∀ a : Word, a ≠ ADDR_HBUF + 16#64 → a ≠ ADDR_HBUF + 24#64 →
        a ≠ ADDR_HBUF + 32#64 → a ≠ ADDR_HBUF + 40#64 → s5.getMem a = s.getMem a) := by
    have h42 : (42#64 : Word).toNat % 64 = 42 := rfl
    have h43 : (43#64 : Word).toNat % 64 = 43 := rfl
    have hs4_14 : s4.getReg .x14 = nodeLo0 sib := by rw [hregs4 .x14 (by decide), hs3_14]
    have hs4_15 : s4.getReg .x15 = nodeLo1 sib := by rw [hregs4 .x15 (by decide), hs3_15]
    have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregs4 .x16 (by decide), hs3_16]
    have hs4_23 : s4.getReg .x23 = nodeLo0 cur := by rw [hregs4 .x23 (by decide), hregs_s3 .x23 (by decide), hs7]
    have hs4_24 : s4.getReg .x24 = nodeLo1 cur := by rw [hregs4 .x24 (by decide), hregs_s3 .x24 (by decide), hs8]
    have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cur) := by rw [hregs4 .x25 (by decide), hregs_s3 .x25 (by decide), hs9]
    by_cases heven : nidx % 2 = 0
    · have hleft : left = cur := if_pos heven
      have hright : right = sib := if_pos heven
      have hpc4 : s4.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 112) := by
        simp only [s4, SymState.toState_pc, vtSymAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
          hregs_s3 .x26 (by decide), hs10, hand1, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 106)) 0x18#64
      have hoblL : vtSymAuthLeft.res.obligs s4 := by
        simp only [Result.obligs, vtSymAuthLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        decide
      have hstL : Steps verifyImage s4 7 7 _ := symRun_reloc vtSymAuthLeft vtIndepAuthLeft hsubAL s4 hpc4 hoblL
      set s5 := vtSymAuthLeft.res.st.toState s4
        (vtSymAuthLeft.res.pc.eval s4 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 112) - 0x1000#64))
      refine ⟨7, s5, le_rfl, hstL, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        SymState.regsPreserved vtPresAuthLeft s4 _, ?_⟩
      · simp only [s5, SymState.toState_pc, vtSymAuthLeft.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 112)) 0x34#64
      · simp [s5, vtSymAuthLeft.res, RegFile.get, E.eval, BinOp.eval, hs4_25, hleft]
      · simp [s5, vtSymAuthLeft.res, RegFile.get, E.eval, BinOp.eval, hs4_16, hright]
      · have hne1 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 40#64 := by decide
        have hne2 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 32#64 := by decide
        have hne3 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 24#64 := by decide
        simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_23, hne1, hne2, hne3, hleft]
      · have hne1 : ADDR_HBUF + 24#64 ≠ ADDR_HBUF + 40#64 := by decide
        have hne2 : ADDR_HBUF + 24#64 ≠ ADDR_HBUF + 32#64 := by decide
        simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_24, hne1, hne2, hleft]
      · have hne1 : ADDR_HBUF + 32#64 ≠ ADDR_HBUF + 40#64 := by decide
        simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_14, hne1, hright]
      · simp [s5, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_15, hright]
      · intro a h16 h24 h32 h40
        simp only [s5, SymState.toState_getMem, vtSymAuthLeft.res, memEval, Addr.eval, E.eval, hs4_x6]
        simp [h16, h24, h32, h40, hmem4]
    · have hmod1 : nidx % 2 = 1 := by omega
      have hleft : left = sib := if_neg heven
      have hright : right = cur := if_neg heven
      have hpc4 : s4.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 119) := by
        simp only [s4, SymState.toState_pc, vtSymAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
          hregs_s3 .x26 (by decide), hs10, hand1, hmod1]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 106)) 0x34#64
      have hoblR : vtSymAuthRight.res.obligs s4 := by
        simp only [Result.obligs, vtSymAuthRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_x6, ADDR_HBUF]
        decide
      have hstR : Steps verifyImage s4 6 6 _ := symRun_reloc vtSymAuthRight vtIndepAuthRight hsubAR s4 hpc4 hoblR
      set s5 := vtSymAuthRight.res.st.toState s4
        (vtSymAuthRight.res.pc.eval s4 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 119) - 0x1000#64))
      refine ⟨6, s5, by omega, hstR, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        SymState.regsPreserved vtPresAuthRight s4 _, ?_⟩
      · simp only [s5, SymState.toState_pc, vtSymAuthRight.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 119)) 0x18#64
      · simp [s5, vtSymAuthRight.res, RegFile.get, E.eval, BinOp.eval, hs4_16, hleft]
      · simp [s5, vtSymAuthRight.res, RegFile.get, E.eval, BinOp.eval, hs4_25, hright]
      · have hne1 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 40#64 := by decide
        have hne2 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 32#64 := by decide
        have hne3 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 24#64 := by decide
        simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_14, hne1, hne2, hne3, hleft]
      · have hne1 : ADDR_HBUF + 24#64 ≠ ADDR_HBUF + 40#64 := by decide
        have hne2 : ADDR_HBUF + 24#64 ≠ ADDR_HBUF + 32#64 := by decide
        simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_15, hne1, hne2, hleft]
      · have hne1 : ADDR_HBUF + 32#64 ≠ ADDR_HBUF + 40#64 := by decide
        simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_23, hne1, hright]
      · simp [s5, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_24, hright]
      · intro a h16 h24 h32 h40
        simp only [s5, SymState.toState_getMem, vtSymAuthRight.res, memEval, Addr.eval, E.eval, hs4_x6]
        simp [h16, h24, h32, h40, hmem4]
  obtain ⟨kLR, s5, hkLR, hstLR, hpc5, hs5_29, hs5_30, hs5_16, hs5_24, hs5_32, hs5_40, hregs5, hmem5_ne⟩ := hlr_step
  have hregs_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16, .x21, .x22, .x26, .x28, .x29, .x30] s s5 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs5 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs4 (by decide))
    exact regsPreserved_mono hregs_s3 (by decide)
  -- 4. [108..110] t0 = KIND_H_WCT or KIND_H_HT
  have hstH0 : Steps verifyImage s5 2 2 _ := symRun_reloc vtSymAuthHdr0 vtIndepAuthHdr0 hsubH0 s5 hpc5 trivial
  set s6a := vtSymAuthHdr0.res.st.toState s5
    (vtSymAuthHdr0.res.pc.eval s5 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 125) - 0x1000#64))
  have hregs6a : RegsPreserved [.x5] s5 s6a := SymState.regsPreserved vtPresAuthHdr0 s5 _
  have hmem6a : ∀ a, s6a.getMem a = s5.getMem a := SymState.memEq_of_nil vtMemNilAuthHdr0 s5 _
  have hs5_s0 : s5.getReg .x8 = if isWct then 1#64 else 0#64 := by rw [hregs_s5 .x8 (by decide), hs0]
  have hkh_step : ∃ (kKH : Nat) (s6 : MachineState),
      kKH ≤ 3 ∧ Steps verifyImage s5 kKH kKH s6 ∧
      s6.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 128) ∧
      s6.getReg .x5 = BitVec.ofNat 64 (if isWct then KIND_H_WCT else KIND_H_HT) ∧
      RegsPreserved [.x5] s5 s6 ∧
      (∀ a, s6.getMem a = s5.getMem a) := by
    cases isWct with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs5_s0 ⊢
      refine ⟨2, s6a, by omega, hstH0, ?_, ?_, hregs6a, hmem6a⟩
      · simp only [s6a, SymState.toState_pc, vtSymAuthHdr0.res, E.eval, CmpOp.eval, hs5_s0,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 125)) 0xc#64
      · simp [s6a, vtSymAuthHdr0.res, RegFile.get, E.eval, KIND_H_HT]
    | true =>
      simp only [↓reduceIte] at hs5_s0 ⊢
      have hpc6a : s6a.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 127) := by
        simp only [s6a, SymState.toState_pc, vtSymAuthHdr0.res, E.eval, CmpOp.eval, hs5_s0]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 125)) 8#64
      have hstW : Steps verifyImage s6a 1 1 _ := symRun_reloc vtSymAuthHdr0Wct vtIndepAuthHdr0Wct hsubH0W s6a hpc6a trivial
      set s6b := vtSymAuthHdr0Wct.res.st.toState s6a
        (vtSymAuthHdr0Wct.res.pc.eval s6a + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 127) - 0x1000#64))
      have hregs6b : RegsPreserved [.x5] s6a s6b := SymState.regsPreserved vtPresAuthHdr0Wct s6a _
      have hmem6b : ∀ a, s6b.getMem a = s5.getMem a := fun a =>
        (SymState.memEq_of_nil vtMemNilAuthHdr0Wct s6a _ a).trans (hmem6a a)
      refine ⟨3, s6b, le_rfl, Steps.of_eq (hstH0.trans hstW) rfl rfl, ?_, ?_,
        hregs6a.trans hregs6b (fun _ h => h) (fun _ h => h), hmem6b⟩
      · simp only [s6b, SymState.toState_pc, vtSymAuthHdr0Wct.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 127)) 4#64
      · simp [s6b, vtSymAuthHdr0Wct.res, RegFile.get, E.eval, KIND_H_WCT]
  obtain ⟨kKH, s6, hkKH, hstKH, hpc6, hs6_x5, hregs6, hmem6⟩ := hkh_step
  have hs6_x6 : s6.getReg .x6 = ADDR_HBUF := by
    rw [hregs6 .x6 (by decide), hregs5 .x6 (by decide), hs4_x6]
  -- 5. [111..128] build H header, write HBUF[0,8,48,56], set ecall args
  have hoblPre : vtSymAuthPre.res.obligs s6 := by
    simp only [Result.obligs, vtSymAuthPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs6_x6, ADDR_HBUF]
    decide
  have hstPre : Steps verifyImage s6 18 18 _ := symRun_reloc vtSymAuthPre vtIndepAuthPre hsubPre s6 hpc6 hoblPre
  set s7 := vtSymAuthPre.res.st.toState s6
    (vtSymAuthPre.res.pc.eval s6 + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 128) - 0x1000#64))
  have hpc7 : s7.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 146) := by
    simp only [s7, SymState.toState_pc, vtSymAuthPre.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 128)) 0x48#64
  have hregs7 : RegsPreserved [.x5, .x7, .x10, .x11, .x12] s6 s7 := SymState.regsPreserved vtPresAuthPre s6 _
  have hs7_x5 : s7.getReg .x5 = 0#64 := by simp [s7, vtSymAuthPre.res, RegFile.get, E.eval]
  have hs7_x10 : s7.getReg .x10 = ADDR_HBUF := by simp [s7, vtSymAuthPre.res, RegFile.get, E.eval, hs6_x6]
  have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s7, vtSymAuthPre.res, RegFile.get, E.eval]
  have hs7_x12 : s7.getReg .x12 = ADDR_HOUT := by simp [s7, vtSymAuthPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hregs_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16,
      .x21, .x22, .x26, .x28, .x29, .x30] s s7 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs7 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs6 (by decide))
    exact regsPreserved_mono hregs_s5 (by decide)
  have hs7_mne : ∀ a : Word, a ≠ ADDR_HBUF → a ≠ ADDR_HBUF + 8#64 →
      a ≠ ADDR_HBUF + 48#64 → a ≠ ADDR_HBUF + 56#64 → s7.getMem a = s5.getMem a := by
    intro a h0 h8 h48 h56
    simp only [s7, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs6_x6]
    simp [h0, h8, h48, h56, hmem6]
  have hs7_m0 : s7.getMem ADDR_HBUF =
      packHdr0 TAG_CIRCUIT (if isWct then KIND_H_WCT else KIND_H_HT) layer (nidx / 2) (lvl + 1) 0
        (hiMaskOf [left, right]) := by
    have h8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have h28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have hne1 : ADDR_HBUF ≠ ADDR_HBUF + 56#64 := by decide
    have hne2 : ADDR_HBUF ≠ ADDR_HBUF + 48#64 := by decide
    have hne3 : ADDR_HBUF ≠ ADDR_HBUF + 8#64 := by decide
    simp only [s7, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs6_x6, hs6_x5, hregs6 .x9 (by decide), hregs_s5 .x9 (by decide), hs1,
      hregs6 .x26 (by decide), hregs5 .x26 (by decide), hs4_x26,
      hregs6 .x22 (by decide), hregs5 .x22 (by decide), hs4_x22,
      hregs6 .x29 (by decide), hs5_29, hregs6 .x30 (by decide), hs5_30,
      h8, h12, h16, h28, hne1, hne2, hne3, ↓reduceIte]
    exact packHdr0_H_or isWct layer (nidx / 2) (lvl + 1) left right hl16 (by omega) (by omega)
  have hs7_m8 : s7.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    have hne1 : ADDR_HBUF + 8#64 ≠ ADDR_HBUF + 56#64 := by decide
    have hne2 : ADDR_HBUF + 8#64 ≠ ADDR_HBUF + 48#64 := by decide
    simp only [s7, SymState.toState_getMem, vtSymAuthPre.res, memEval, Addr.eval, E.eval,
      hs6_x6, hregs6 .x18 (by decide), hregs_s5 .x18 (by decide), hs2, hne1, hne2, ↓reduceIte]
  have hs7_m48 : s7.getMem (ADDR_HBUF + 48#64) = 0#64 := by
    have hne1 : ADDR_HBUF + 48#64 ≠ ADDR_HBUF + 56#64 := by decide
    simp [s7, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs6_x6, hne1]
  have hs7_m56 : s7.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    simp [s7, vtSymAuthPre.res, memEval, Addr.eval, E.eval, hs6_x6]
  -- 6. [129] ecall
  have hfEcall : fetch verifyImage s7 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_verTree_verify 146 _ hecall_code s7 hpc7, decode_ecall]
  have hvalid : hashArgumentsValid s7 = true :=
    hashArgumentsValid_of s7 ADDR_HBUF ADDR_HOUT 1 hs7_x10 hs7_x11 hs7_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s7 = wireH isWct layer tree (nidx / 2) (lvl + 1) left right := by
    rw [hashInput_eq_mkQuery s7 ADDR_HBUF 1 le_rfl hs7_x10 hs7_x11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro w hw
    have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hs7_m0
    · simpa using hs7_m8
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = ADDR_HBUF + 16#64 by decide,
          hs7_mne _ (by decide) (by decide) (by decide) (by decide), hs5_16]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = ADDR_HBUF + 24#64 by decide,
          hs7_mne _ (by decide) (by decide) (by decide) (by decide), hs5_24]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = ADDR_HBUF + 32#64 by decide,
          hs7_mne _ (by decide) (by decide) (by decide) (by decide), hs5_32]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = ADDR_HBUF + 40#64 by decide,
          hs7_mne _ (by decide) (by decide) (by decide) (by decide), hs5_40]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = ADDR_HBUF + 48#64 by decide, hs7_m48]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = ADDR_HBUF + 56#64 by decide, hs7_m56]; rfl

  have hstAllPre : Steps verifyImage s (kH + 1 + 1 + kRsn + 6 + kLR + kKH + 18)
      (kH + 1 + 1 + kRsn + 6 + kLR + kKH + 18) s7 :=
    Steps.of_eq (((((((hstH.trans hstA0C).trans hstJal).trans hstRsn).trans hstA1).trans hstLR).trans hstKH).trans hstPre)
      (by omega) (by omega)
  have hPreHash := SimRun.steps_then hstAllPre (SimRun.of_hash hfEcall hs7_x5 hvalid hquery)
  -- 7. [147..154] load s7, s8, s9 from HOUT, mask s9 &= (s6 & 1), blt s6, s3, vt_auth_loop
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c₁ : ExecCost),
      (∃ c', (u = writeHash s7 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wireH isWct layer tree (nidx / 2) (lvl + 1) left right).blocks,
                     (wireH isWct layer tree (nidx / 2) (lvl + 1) left right).blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧
            c₁ = (ExecCost.mk (kH + 1 + 1 + kRsn + 6 + kLR + kKH + 18)
                              (kH + 1 + 1 + kRsn + 6 + kLR + kKH + 18) 0 0).add c') →
      c₁.steps ≤ (kH + 1 + 1 + kRsn + 6 + kLR + kKH + 18) + 1 →
      Steps verifyImage u 8 8
        (vtSymAuthPost.res.st.toState u (vtSymAuthPost.res.pc.eval u + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 147) - 0x1000#64))) := by
    rintro u ans c₁ ⟨c', ⟨rfl, _⟩, _, _⟩ _
    have hupc : (writeHash s7 ans).pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 147) := by
      rw [writeHash_pc, hpc7, BitVec.add_assoc]; rfl
    have hoblPost : vtSymAuthPost.res.obligs (writeHash s7 ans) := by
      simp only [Result.obligs, vtSymAuthPost.res, Oblig.all]
    exact symRun_reloc vtSymAuthPost vtIndepAuthPost hsubPost (writeHash s7 ans) hupc hoblPost
  have hFull := SimRun.then_steps hPreHash hPost
  refine hFull.conseq (m₂ := 69) (by omega) ?_
  rintro t ans cost ⟨u, c₁, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hwWords := writeHash_getMem_words s7 ans
  rw [hs7_x12] at hwWords
  let pcT := vtSymAuthPost.res.pc.eval (writeHash s7 ans) + (VR_PC_ver_tree + BitVec.ofNat 64 (4 * 147) - 0x1000#64)
  have hregsPost : RegsPreserved [.x5, .x7, .x23, .x24, .x25] (writeHash s7 ans)
      (vtSymAuthPost.res.st.toState (writeHash s7 ans) pcT) :=
    SymState.regsPreserved vtPresAuthPost (writeHash s7 ans) pcT
  have hmemPost : ∀ a, (vtSymAuthPost.res.st.toState (writeHash s7 ans) pcT).getMem a = (writeHash s7 ans).getMem a :=
    SymState.memEq_of_nil vtMemNilAuthPost (writeHash s7 ans) pcT
  have hs7_22 : s7.getReg .x22 = BitVec.ofNat 64 (lvl + 1) := by
    rw [hregs7 .x22 (by decide), hregs6 .x22 (by decide), hregs5 .x22 (by decide), hs4_x22]
  have hs7_19 : s7.getReg .x19 = BitVec.ofNat 64 height := by
    rw [hregs_s7 .x19 (by decide), hs3]
  have hslt : BitVec.slt (BitVec.ofNat 64 (lvl + 1)) (BitVec.ofNat 64 height) = decide (lvl + 1 < height) :=
    bv_ofNat_slt_small (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, vtSymAuthPost.res, E.eval, CmpOp.eval, writeHash_getReg,
      hs7_22, hs7_19, hslt]
    by_cases hlt : lvl + 1 < height
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 147)) 0xffffffffffffff34#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc VR_PC_ver_tree (BitVec.ofNat 64 (4 * 147)) 0x20#64
  · rw [hregsPost .x21 (by decide), writeHash_getReg, hregs7 .x21 (by decide),
        hregs6 .x21 (by decide), hregs5 .x21 (by decide), hs4_x21]
  · rw [hregsPost .x22 (by decide), writeHash_getReg, hs7_22]
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval,
      show (0x1200#64 : Word) = ADDR_HOUT by rfl, hwWords.1, nodeLo0_ansNodeParity]
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval,
      show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hwWords.2.1, nodeLo1_ansNodeParity]
  · simp only [SymState.toState_getReg, vtSymAuthPost.res, RegFile.get, E.eval, BinOp.eval,
      writeHash_getReg, hs7_22,
      show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hwWords.2.2.1, ansNodeParity_hi_and]
  · rw [hregsPost .x26 (by decide), writeHash_getReg, hregs7 .x26 (by decide),
        hregs6 .x26 (by decide), hregs5 .x26 (by decide), hs4_x26]
  · rw [hmemPost, hwWords.1]
  · rw [hmemPost, hwWords.2.1]
  · rw [hmemPost, hwWords.2.2.1]
  · rw [hmemPost, hwWords.2.2.2]
  · exact (hregs_s7.trans (writeHash_regsPreserved [] s7 ans) (fun _ h => h) (by simp)).trans
      hregsPost (by decide) (by decide)
  · intro a ha
    have houtH := ha (0x1000, 0x1180) (by simp [verTreeScratchMem])
    have houtO := ha (0x1200, 0x1220) (by simp [verTreeScratchMem])
    rw [hmemPost a, writeHash_getMem_ne s7 ans a
      (by rw [hs7_x12]; intro h; rw [h] at houtO; simp [ADDR_HOUT] at houtO)
      (by rw [hs7_x12]; intro h; rw [h] at houtO; simp [ADDR_HOUT] at houtO)
      (by rw [hs7_x12]; intro h; rw [h] at houtO; simp [ADDR_HOUT] at houtO)
      (by rw [hs7_x12]; intro h; rw [h] at houtO; simp [ADDR_HOUT] at houtO),
      hs7_mne a
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH),
      hmem5_ne a
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)
      (by intro h; rw [h] at houtH; simp [ADDR_HBUF] at houtH)]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]; omega
  · simp only [ExecCost.add, blocks_wireH]
  · simp only [ExecCost.add]

private theorem vtAuth_loop (isWct : Bool) (layer tree height authBase : Nat)
    (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (hl : layer < 5) (hh : height ≤ 9) (htot : authBase + height ≤ TOTAL_NODES) :
    let authHiBase := if isWct then wctAuthHiBase layer else htAuthHiBase layer
    ∀ (auth : List Node) (lvl nidx : Nat) (curRaw : BitVec 256) (s : MachineState),
      1 ≤ auth.length → (hlen : lvl + auth.length = height) → nidx < 4096 →
      s.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 96) →
      s.getReg .x8 = (if isWct then 1#64 else 0#64) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x21 = BitVec.ofNat 64 (authBase + lvl) →
      s.getReg .x22 = BitVec.ofNat 64 lvl →
      s.getReg .x23 = nodeLo0 (ansNodeParity (lvl % 2 == 1) curRaw) →
      s.getReg .x24 = nodeLo1 (ansNodeParity (lvl % 2 == 1) curRaw) →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNodeParity (lvl % 2 == 1) curRaw)) →
      s.getReg .x26 = BitVec.ofNat 64 nidx →
      (∀ i (hi : i < auth.length),
        auth[i] = mkNode (nodeLo ⟨authBase + lvl + i, by omega⟩)
          (if (lvl + i) % 2 = 1 then hiBits.getLsbD (authHiBase + (lvl + i) / 2) else false)) →
      (∀ k : Fin TOTAL_NODES, SigNodeLoAt s k.val (nodeLo k)) →
      (∀ b < HI_BITS, SigHiBitAt s b (hiBits.getLsbD b)) →
      SimRun verifyImage s (authClimbM isWct layer tree lvl nidx curRaw auth) (69 * auth.length)
        (fun t rootRaw cost =>
          let rootNode := ansNodeParity (height % 2 == 1) rootRaw
          t.pc = VR_PC_ver_tree + BitVec.ofNat 64 (4 * 155) ∧
          t.getReg .x21 = BitVec.ofNat 64 (authBase + height) ∧
          t.getReg .x23 = nodeLo0 rootNode ∧
          t.getReg .x24 = nodeLo1 rootNode ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit rootNode) ∧
          t.getMem ADDR_HOUT = rootRaw.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = rootRaw.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = rootRaw.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = rootRaw.extractLsb' 192 64 ∧
          RegsPreserved vtAuthClob s t ∧
          MemEqOutside verTreeScratchMem s t ∧
          cost.steps ≤ 69 * auth.length ∧
          cost.cycles ≤ 198 * auth.length ∧
          cost.blocks = auth.length ∧
          cost.calls = auth.length) := by
  intro authHiBase auth
  induction auth with
  | nil => intro _ _ _ _ h1; simp at h1
  | cons sib rest ih =>
    intro lvl nidx curRaw s _ hlen hn hpc hs0 hs1 hs2 hs3 hs5 hs6 hs7 hs8 hs9 hs10 hauth hloAll hhiAll
    have hlv : lvl < height := by simp at hlen; omega
    have hsib_eq : sib = mkNode (nodeLo ⟨authBase + lvl, by omega⟩)
        (if lvl % 2 = 1 then hiBits.getLsbD (authHiBase + lvl / 2) else false) := by
      have h := hauth 0 (by simp)
      simpa [Nat.add_zero] using h
    have hhi_lvl : lvl % 2 = 1 →
        SigHiBitAt s (authHiBase + lvl / 2) (hiBits.getLsbD (authHiBase + lvl / 2)) := by
      intro hodd
      apply hhiAll
      cases isWct <;> simp [authHiBase, wctAuthHiBase, htAuthHiBase, HI_BITS] <;> omega
    have hiter := vtAuth_iter isWct layer tree height authBase lvl nidx
      (nodeLo ⟨authBase + lvl, by omega⟩) hiBits curRaw hl hn hlv hh (by omega) s
      hpc hs0 hs1 hs2 hs3 hs5 hs6 hs7 hs8 hs9 hs10
      (hloAll ⟨authBase + lvl, by omega⟩) hhi_lvl
    dsimp only at hiter
    rw [← hsib_eq] at hiter
    cases rest with
    | nil =>
      have hlv1 : lvl + 1 = height := by simp at hlen; omega
      have hnotlt : ¬ (lvl + 1 < height) := by omega
      have hmap : authClimbM isWct layer tree lvl nidx curRaw [sib] =
          hQuery (wireH isWct layer tree (nidx / 2) (lvl + 1)
            (if nidx % 2 = 0 then ansNodeParity (lvl % 2 == 1) curRaw else sib)
            (if nidx % 2 = 0 then sib else ansNodeParity (lvl % 2 == 1) curRaw)) := by
        conv_lhs => unfold authClimbM
        by_cases h : nidx % 2 = 0 <;> simp [h, authClimbM]
      rw [hmap]
      refine hiter.conseq (m₂ := 69 * [sib].length) (by simp) ?_
      rintro t rootRaw cost ⟨htpc, ht21, _, ht23, ht24, ht25, _, hm0, hm1, hm2, hm3, hregs, hmem, hst, hcy, hbl, hca⟩ _
      exact ⟨by simpa [hnotlt] using htpc, by simpa [hlv1, Nat.add_assoc] using ht21,
        by simpa [hlv1] using ht23, by simpa [hlv1] using ht24, by simpa [hlv1] using ht25,
        hm0, hm1, hm2, hm3, hregs, hmem, by simpa using hst, by simpa using hcy,
        by simpa using hbl, by simpa using hca⟩
    | cons sib' rest' =>
      have hlv_lt : lvl + 1 < height := by simp at hlen; omega
      have hlr_eq : authClimbM isWct layer tree lvl nidx curRaw (sib :: sib' :: rest') =
          (hQuery (wireH isWct layer tree (nidx / 2) (lvl + 1)
            (if nidx % 2 = 0 then ansNodeParity (lvl % 2 == 1) curRaw else sib)
            (if nidx % 2 = 0 then sib else ansNodeParity (lvl % 2 == 1) curRaw)) >>= fun ans =>
            authClimbM isWct layer tree (lvl + 1) (nidx / 2) ans (sib' :: rest')) := by
        conv_lhs => unfold authClimbM
        by_cases h : nidx % 2 = 0 <;> simp [h]
      rw [hlr_eq]
      refine (SimRun.bind hiter (fun s1 ans c₁ ⟨hs1_pc, hs1_21, hs1_22, hs1_23, hs1_24, hs1_25,
          hs1_26, _, _, _, _, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩ _ =>
        ih (lvl + 1) (nidx / 2) ans s1 (by simp) (by simp at hlen ⊢; omega) (by omega)
          (by simpa [hlv_lt] using hs1_pc)
          (by rw [hregs1 .x8 (by decide), hs0])
          (by rw [hregs1 .x9 (by decide), hs1])
          (by rw [hregs1 .x18 (by decide), hs2])
          (by rw [hregs1 .x19 (by decide), hs3])
          (by simpa [Nat.add_assoc] using hs1_21)
          hs1_22 hs1_23 hs1_24 hs1_25 hs1_26
          (fun i hi => by
            have hprev := hauth (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            have h1 : authBase + (lvl + 1) + i = authBase + lvl + (i + 1) := by omega
            have h2 : lvl + 1 + i = lvl + (i + 1) := by omega
            simpa [h1, h2] using hprev)
          (fun k => sigNodeLoAt_of_scratch hmem1 k.isLt (hloAll k))
          (fun b hb => sigHiBitAt_of_scratch hmem1 hb (hhiAll b hb))
      )).conseq (m₂ := 69 * (sib :: sib' :: rest').length) (by simp; omega) ?_
      rintro t rootRaw cost ⟨s1, ans, c₁, c₂,
        ⟨_, _, _, _, _, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1, hbl1, hca1⟩, _,
        ⟨htpc, ht21, ht23, ht24, ht25, hm0, hm1, hm2, hm3, hregs2, hmem2, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
      refine ⟨htpc, ht21, ht23, ht24, ht25, hm0, hm1, hm2, hm3,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add, List.length_cons] at hst2 ⊢; omega
      · simp only [ExecCost.add, List.length_cons] at hcy2 ⊢; omega
      · simp only [ExecCost.add, List.length_cons, hbl1, hbl2]; omega
      · simp only [ExecCost.add, List.length_cons, hca1, hca2]; omega

/-! ============================================================================
    SECTION 7: Main Exported Specification (`verTree_spec`)
    ============================================================================ -/

/-- Exact RV64IM lockstep simulation specification for Wave 4B `ver_tree` in `verifyImage`. -/
theorem verTree_spec
    (isWct : Bool) (layer tree height leaf sigNodeIdx chainHiBase : Nat)
    (vf : Nat → Nat)
    (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (hl : layer < 5) (hh1 : 1 ≤ height) (hh2 : height ≤ 9) (hlf : leaf < 4096)
    (hsigBound : sigNodeIdx + treeL isWct layer + height ≤ TOTAL_NODES)
    (hchBound : chainHiBase + oddPrefix vf (treeL isWct layer) ≤ HI_BITS)
    (hvf : ∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_tree)
    (hs0 : s.getReg .x8 = if isWct then 1#64 else 0#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigNodeIdx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 chainHiBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x2000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hdigits : ∀ ci < treeL isWct layer,
      (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hnodeLo : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s k.val (nodeLo k))
    (hhiBits : ∀ b < HI_BITS, SigHiBitAt s b (hiBits.getLsbD b)) :
    let L := treeL isWct layer
    let authHiBase := if isWct then wctAuthHiBase layer else htAuthHiBase layer
    let chains := unpackChains nodeLo hiBits sigNodeIdx chainHiBase L vf
    let auth := unpackAuth nodeLo hiBits (sigNodeIdx + L) authHiBase height
    let sumV := ∑ i ∈ Finset.range L, vf i
    SimRun verifyImage s (verifyTreeM isWct layer tree leaf height vf chains auth)
      (verTreeMaxSteps isWct layer height sumV)
      (fun t rootRaw cost =>
        let rootNode := ansNodeParity (height % 2 == 1) rootRaw
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 rootNode ∧
        t.getReg .x15 = nodeLo1 rootNode ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit rootNode) ∧
        t.getReg .x21 = BitVec.ofNat 64 (sigNodeIdx + L + height) ∧
        t.getMem ADDR_HOUT = rootRaw.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = rootRaw.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = rootRaw.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = rootRaw.extractLsb' 192 64 ∧
        RegsPreserved verTreeClob s t ∧
        MemEqOutside (verTreeMem (s.getReg .x2)) s t ∧
        cost.steps ≤ verTreeMaxSteps isWct layer height sumV ∧
        cost.cycles ≤ verTreeMaxCycles isWct layer height sumV ∧
        cost.blocks = sumV + (if isWct then 2 else 6) + height ∧
        cost.calls = sumV + 1 + height) := by
  intro L authHiBase chains auth sumV
  set sp₀ := s.getReg .x2
  have ⟨hL_ge1, hL_le20⟩ := treeL_bounds isWct layer
  have hsp_lo48 : 48 ≤ sp₀.toNat := by omega
  have hchainsLen : chains.length = L := unpackChains_length nodeLo hiBits sigNodeIdx chainHiBase L vf
  have hauthLen : auth.length = height := unpackAuth_length nodeLo hiBits (sigNodeIdx + L) authHiBase height
  -- Phase A: Prologue
  obtain ⟨kP, s1, hkP, hstA, hpc1, hs1_sp, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26,
    hm_ra, hm_s6, hm_s7, hm_s8, hm_s9, hm_s10, hregsA, hmemA⟩ :=
    vtPrologue_spec isWct layer chainHiBase (by omega) s hpc hs0 hs1 ha0 hsp_al hsp_lo48 hsp_hi
  have hmemA_lt : ∀ n < 0x2000 - 48,
      ∀ rng ∈ [(sp₀.toNat - 48, sp₀.toNat)],
        (BitVec.ofNat 64 n).toNat < rng.1 ∨ rng.2 ≤ (BitVec.ofNat 64 n).toNat := by
    intro n hn rng hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
    rw [bv_ofNat_toNat_small (by omega)]; left; omega
  have hmemA_al : ∀ rng ∈ [(sp₀.toNat - 48, sp₀.toNat)], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega
  have hlo1 : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s1 k.val (nodeLo k) := by
    intro k
    have hk := k.isLt
    have hlt8 : LAYOUT_SIG + OFF_NODES + 16 * k.val + 8 < 0x2000 - 48 := by
      dsimp only [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at hk ⊢; omega
    have hlt0 : LAYOUT_SIG + OFF_NODES + 16 * k.val < 0x2000 - 48 := by omega
    exact ⟨by rw [hmemA _ (hmemA_lt _ hlt0)]; exact (hnodeLo k).1,
           by rw [hmemA _ (hmemA_lt _ hlt8)]; exact (hnodeLo k).2⟩
  have hhi1 : ∀ b < HI_BITS, SigHiBitAt s1 b (hiBits.getLsbD b) := by
    intro b hb
    have hlthi : LAYOUT_SIG + OFF_HI + b / 8 < 0x2000 - 48 := by
      dsimp only [LAYOUT_SIG, OFF_HI, HI_BITS] at hb ⊢; omega
    unfold SigHiBitAt
    rw [hmemA.getByte hmemA_al _ (hmemA_lt _ hlthi)]
    exact hhiBits b hb
  have hdig1 : ∀ k < L, (s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 k)).toNat = vf k := by
    intro k hk
    have hgb : s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 k) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 k) := by
      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
      exact hmemA.getByte hmemA_al _ (hmemA_lt _ (by omega))
    rw [hgb, hdigits k hk]
  -- Unfold verifyTreeM
  unfold verifyTreeM
  dsimp only
  -- Phase B: Chain loop
  have hB := vtChain_loop isWct layer tree leaf sigNodeIdx chainHiBase vf nodeLo hiBits
    (by omega) hlf hvf hchBound chains 0 [] s1
    (by omega) (by omega) rfl (by omega) hpc1
    (by rw [hregsA .x8 (by decide), hs0])
    (by rw [hregsA .x9 (by decide), hs1])
    (by rw [hregsA .x18 (by decide), hs2])
    (by rw [hregsA .x20 (by decide), hs4])
    (by rw [hregsA .x21 (by decide), hs5]; simp)
    hs1_22 (by simpa [hiMaskOf] using hs1_23) hs1_24 hs1_25
    (by simpa [oddPrefix] using hs1_26)
    (fun j hj => by omega)
    (fun j hj => by
      have hjL : j < L := by rw [← hchainsLen]; exact hj
      have hget := unpackChains_getElem nodeLo hiBits sigNodeIdx chainHiBase L vf hjL (by omega)
      simpa [chains, Nat.add_zero] using hget)
    hlo1 hhi1 hdig1
  -- Compose Phase B >>= (Phase C >>= (Phase D + Phase E))
  have hBCD := SimRun.bind hB (fun s2 endpoints cB
      ⟨hs2_pc, hendLen, hs2_21, hs2_23, hs2_ebuf, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩ _ =>
    let hC := vtLeafHash_spec isWct layer tree leaf endpoints (by omega) hlf hendLen s2 hs2_pc
      (by rw [hregsB .x8 (by decide), hregsA .x8 (by decide), hs0])
      (by rw [hregsB .x9 (by decide), hregsA .x9 (by decide), hs1])
      (by rw [hregsB .x18 (by decide), hregsA .x18 (by decide), hs2])
      (by rw [hregsB .x20 (by decide), hregsA .x20 (by decide), hs4])
      hs2_23
      (by rw [hregsB .x24 (by decide), hs1_24])
      hs2_ebuf
    SimRun.bind hC (fun s3 leafAns cC
        ⟨hs3_pc, hs3_22, hs3_23, hs3_24, hs3_25, hs3_26, hregsC, hmemC, hstC, hcyC, hblC, hcaC⟩ _ =>
      let hD := vtAuth_loop isWct layer tree height (sigNodeIdx + L) nodeLo hiBits hl hh2 hsigBound
        auth 0 leaf leafAns s3 (by omega) (by omega) hlf hs3_pc
        (by rw [hregsC .x8 (by decide), hregsB .x8 (by decide), hregsA .x8 (by decide), hs0])
        (by rw [hregsC .x9 (by decide), hregsB .x9 (by decide), hregsA .x9 (by decide), hs1])
        (by rw [hregsC .x18 (by decide), hregsB .x18 (by decide), hregsA .x18 (by decide), hs2])
        (by rw [hregsC .x19 (by decide), hregsB .x19 (by decide), hregsA .x19 (by decide), hs3])
        (by rw [hregsC .x21 (by decide), hs2_21]; rfl)
        hs3_22 hs3_23 hs3_24 hs3_25 hs3_26
        (fun i hi => by
          have hih : i < height := by rw [← hauthLen]; exact hi
          have hget := unpackAuth_getElem nodeLo hiBits (sigNodeIdx + L) authHiBase height hih (by omega)
          simpa [auth, Nat.add_zero] using hget)
        (fun k => sigNodeLoAt_of_scratch (hmemB.trans hmemC) k.isLt (hlo1 k))
        (fun b hb => sigHiBitAt_of_scratch (hmemB.trans hmemC) hb (hhi1 b hb))
      SimRun.then_steps hD (fun u _ _ hpre _ => by
        obtain ⟨hupc, _, _, _, _, _, _, _, _, hregsD, _, _, _, _, _⟩ := hpre
        have husp : u.getReg .x2 = sp₀ + 0xffffffffffffffd0#64 := by
          rw [hregsD .x2 (by decide), hregsC .x2 (by decide), hregsB .x2 (by decide), hs1_sp]
        exact (vtEpilogue_spec sp₀ hsp_al hsp_lo48 hsp_hi u hupc husp).1)))
  have hAll := SimRun.steps_then hstA hBCD
  have hsum_eq : (∑ i ∈ Finset.range chains.length, vf (0 + i)) = sumV := by
    simp only [Nat.zero_add, hchainsLen]; rfl
  refine hAll.conseq (m₂ := verTreeMaxSteps isWct layer height sumV)
    (by rw [hsum_eq, hchainsLen, hauthLen]; unfold verTreeMaxSteps; omega) ?_
  rintro t rootRaw cost ⟨cBCD,
    ⟨s2, endpoints, cB, cCD,
      ⟨hs2_pc, hendLen, hs2_21, hs2_23, hs2_ebuf, hregsB, hmemB, hstB, hcyB, hblB, hcaB⟩, _,
      ⟨s3, leafAns, cC, cDE,
        ⟨hs3_pc, hs3_22, hs3_23, hs3_24, hs3_25, hs3_26, hregsC, hmemC, hstC, hcyC, hblC, hcaC⟩, _,
        ⟨u, cD,
          ⟨hupc, hu21, hu23, hu24, hu25, hum0, hum1, hum2, hum3, hregsD, hmemD, hstD, hcyD, hblD, hcaD⟩, _,
          rfl, rfl⟩,
        _, rfl⟩,
      _, rfl⟩,
    _, rfl⟩ _
  have husp : u.getReg .x2 = sp₀ + 0xffffffffffffffd0#64 := by
    rw [hregsD .x2 (by decide), hregsC .x2 (by decide), hregsB .x2 (by decide), hs1_sp]
  have hE := vtEpilogue_spec sp₀ hsp_al hsp_lo48 hsp_hi u hupc husp
  obtain ⟨_, hE_pc, hE_1, hE_2, hE_14, hE_15, hE_16, hE_22, hE_23, hE_24, hE_25, hE_26, hE_regs, hE_mem⟩ := hE
  have hmemBCD : MemEqOutside verTreeScratchMem s1 u := (hmemB.trans hmemC).trans hmemD
  have hstack_keep : ∀ k ≤ 40, u.getMem (sp₀ + 0xffffffffffffffd0#64 + BitVec.ofNat 64 k) =
      s1.getMem (sp₀ + 0xffffffffffffffd0#64 + BitVec.ofNat 64 k) := by
    intro k hk
    apply hmemBCD
    intro rng hrng
    rw [stackSlot_toNat hsp_lo48 k hk]
    simp only [verTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> omega
  have hu_ra  : u.getMem (sp₀ + 0xffffffffffffffd0#64) = s.getReg .x1 := by
    simpa using (hstack_keep 0 (by omega)).trans (by simpa using hm_ra)
  have hu_s6  : u.getMem (sp₀ + 0xffffffffffffffd0#64 + 8#64)  = s.getReg .x22 := (hstack_keep 8 (by omega)).trans hm_s6
  have hu_s7  : u.getMem (sp₀ + 0xffffffffffffffd0#64 + 16#64) = s.getReg .x23 := (hstack_keep 16 (by omega)).trans hm_s7
  have hu_s8  : u.getMem (sp₀ + 0xffffffffffffffd0#64 + 24#64) = s.getReg .x24 := (hstack_keep 24 (by omega)).trans hm_s8
  have hu_s9  : u.getMem (sp₀ + 0xffffffffffffffd0#64 + 32#64) = s.getReg .x25 := (hstack_keep 32 (by omega)).trans hm_s9
  have hu_s10 : u.getMem (sp₀ + 0xffffffffffffffd0#64 + 40#64) = s.getReg .x26 := (hstack_keep 40 (by omega)).trans hm_s10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE_pc, hu_ra]
  · rw [hE_14, hu23]
  · rw [hE_15, hu24]
  · rw [hE_16, hu25]
  · rw [hE_regs .x21 (by decide), hu21]
  · rw [hE_mem, hum0]
  · rw [hE_mem, hum1]
  · rw [hE_mem, hum2]
  · rw [hE_mem, hum3]
  · -- RegsPreserved verTreeClob s (vtEpilogueOut u)
    intro r hr
    cases r with
    | x0 => simp [MachineState.getReg]
    | x1 => rw [hE_1, hu_ra]
    | x2 => rw [hE_2]
    | x22 => rw [hE_22, hu_s6]
    | x23 => rw [hE_23, hu_s7]
    | x24 => rw [hE_24, hu_s8]
    | x25 => rw [hE_25, hu_s9]
    | x26 => rw [hE_26, hu_s10]
    | _ =>
      first
        | exact absurd (by decide : _ ∈ verTreeClob) hr
        | (rw [hE_regs _ (by decide), hregsD _ (by decide), hregsC _ (by decide),
               hregsB _ (by decide), hregsA _ (by decide)])
  · -- MemEqOutside (verTreeMem sp₀) s (vtEpilogueOut u)
    have hmemA' : MemEqOutside (verTreeMem sp₀) s s1 :=
      MemEqOutside.mono hmemA (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
        exact ⟨(sp₀.toNat - 48, sp₀.toNat), by simp [verTreeMem], le_rfl, le_rfl⟩)
    have hmemBCD' : MemEqOutside (verTreeMem sp₀) s1 u :=
      MemEqOutside.mono hmemBCD (scratchMem_sub_verTreeMem sp₀)
    intro a ha
    rw [hE_mem a, hmemBCD' a ha, hmemA' a ha]
  · -- steps
    rw [hsum_eq, hchainsLen, hauthLen] at *
    simp only [ExecCost.add, verTreeMaxSteps]
    omega
  · -- cycles
    rw [hsum_eq, hchainsLen, hauthLen] at *
    simp only [ExecCost.add, verTreeMaxCycles]
    omega
  · -- blocks
    rw [hsum_eq, hchainsLen, hauthLen] at *
    simp only [ExecCost.add, hblB, hblC, hblD]
    omega
  · -- calls
    rw [hsum_eq, hchainsLen, hauthLen] at *
    simp only [ExecCost.add, hcaB, hcaC, hcaD]
    omega

end ShrincsGolfCandidate.Wct5.Machine.VerTree
