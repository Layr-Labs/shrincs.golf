import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Bgs4-S1 RV64IM BGS-CC Edge Guard Verification & Shared Frame Predicates (`BgsTree.lean`)

Exports shared BGS-CC frame predicates (`CCapAt`, `NodeArrayAt`, `SavedNodesAt`,
`SigRegionPreserved`, `SigHiZero`, `MemAlignedEqOutside`) and proves exact lockstep `SimRun`
simulation for `bgs_edge_guard` (`SG_PC_bgs_edge_guard = 0x1a70#64`, `28` insns) against
`Scheme.bgsGuardWithSave` (`bgsEdgeGuard_spec`) for both `saveE = none` (`a3 = -1`) and
`saveE = some v` (`0 ≤ v ≤ cap`, writing `SigNodeAt t sigIdx mid` while preserving all other
signature bytes/hi-bits).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ============================================================================
    SECTION 1: Frame Predicates, Signature Memory Invariants, and Bit/Wire Helpers
    ============================================================================ -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[2, 4, 4, 4, 4, 4, 5]`).
    Definitionally equal to `TablesAndCtrs.CCapTableAt`. -/
def CCapAt (s : MachineState) : Prop :=
  (∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)) ∧ TabsAt s

/-- Bytes `OFF_HI .. OFF_HI + 20` hold the `162` transmitted high bits (byte `20` shares its top six bits
    with the counter field). -/
def HI_BYTES : Nat := 21

/-- A 32-byte-strided node array (`+0 lo0, +8 lo1, +16 hi`) at `ptr` holds `ns`. -/
def NodeArrayAt (s : MachineState) (ptr : Word) (ns : List Node) : Prop :=
  ∀ i < ns.length,
    s.getMem (ptr + BitVec.ofNat 64 (32 * i)) = nodeLo0 (ns.getD i 0) ∧
    s.getMem (ptr + BitVec.ofNat 64 (32 * i + 8)) = nodeLo1 (ns.getD i 0) ∧
    s.getMem (ptr + BitVec.ofNat 64 (32 * i + 16)) = BitVec.ofNat 64 (nodeHiBit (ns.getD i 0))

/-- Saved list `saved` sits in signature memory at `sigBase .. sigBase + saved.length - 1`. -/
def SavedNodesAt (s : MachineState) (sigBase : Nat) (saved : List Node) : Prop :=
  ∀ j < saved.length, SigNodeAt s (sigBase + j) (saved.getD j 0)

/-- Byte- and bit-level preservation of low memory (`< 0x1000`) outside signature node indices `[lo, hi)`. -/
def SigRegionPreserved (lo hi : Nat) (s t : MachineState) : Prop :=
  (∀ a : Word, a.toNat < 0x1000 →
    (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * lo ∨ LAYOUT_SIG + OFF_NODES + 16 * hi ≤ a.toNat) →
    (a.toNat < LAYOUT_SIG + OFF_HI ∨ LAYOUT_SIG + OFF_HI + HI_BYTES ≤ a.toNat) →
    t.getByte a = s.getByte a) ∧
  (∀ j < HI_BITS, (hiNode j < lo ∨ hi ≤ hiNode j) →
    (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + j / 8))).getLsbD (j % 8) =
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + j / 8))).getLsbD (j % 8))

/-- Every node index in `[lo, hi)` is wide and its transmitted high bit is zero. -/
def SigHiZero (s : MachineState) (lo hi : Nat) : Prop :=
  ∀ idx, lo ≤ idx → idx < hi → sigNarrow idx = false ∧
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false

/-- All 8-byte aligned 64-bit memory words outside `ranges` are unchanged. -/
def MemAlignedEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat % 8 = 0 →
    (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

theorem SigRegionPreserved.refl (lo hi : Nat) (s : MachineState) :
    SigRegionPreserved lo hi s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem SigRegionPreserved.trans {lo hi : Nat} {s t u : MachineState}
    (h₁ : SigRegionPreserved lo hi s t) (h₂ : SigRegionPreserved lo hi t u) :
    SigRegionPreserved lo hi s u :=
  ⟨fun a ha h1 h2 => (h₂.1 a ha h1 h2).trans (h₁.1 a ha h1 h2),
   fun j hj hjo => (h₂.2 j hj hjo).trans (h₁.2 j hj hjo)⟩

theorem SigRegionPreserved.mono {lo₁ hi₁ lo₂ hi₂ : Nat} {s t : MachineState}
    (h : SigRegionPreserved lo₁ hi₁ s t)
    (hsub : ∀ x, lo₁ ≤ x → x < hi₁ → lo₂ ≤ x ∧ x < hi₂) :
    SigRegionPreserved lo₂ hi₂ s t := by
  refine ⟨fun a ha h1 h2 => h.1 a ha ?_ h2, fun j hj hjo => h.2 j hj ?_⟩
  · by_cases hlt : lo₁ < hi₁
    · have hlo := (hsub lo₁ le_rfl hlt).1
      have hhi := (hsub (hi₁ - 1) (by omega) (by omega)).2
      omega
    · omega
  · by_contra hnot
    have ⟨hlo, hhi⟩ := hsub (hiNode j) (by omega) (by omega)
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
  refine ⟨fun a ha _ _ => hbyte a ha, fun j hj _ => ?_⟩
  rw [hbyte _ (by
    rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)]
    simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)]

theorem SigRegionPreserved.of_writeSigNode {lo hi idx : Nat} (hlo : lo ≤ idx) (hhi : idx < hi)
    (hidx : idx < TOTAL_NODES) {s t : MachineState} {nd : Node}
    (hnar : sigNarrow idx = true → nodeHi nd = false)
    (hbit : ∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k =
      if k = hiPos idx % 8 then (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k || nodeHi nd
      else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k)
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) →
      t.getByte a = s.getByte a) :
    SigRegionPreserved lo hi s t := by
  have hp := hiPos_le idx hidx
  refine ⟨fun a ha h1 h2 => hout a (by omega) (by
    intro heq; rw [heq, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)] at h2
    simp [LAYOUT_SIG, OFF_HI, HI_BYTES, HI_BITS, TOTAL_NODES] at h2 hidx hp; omega), ?_⟩
  intro j hj hjo
  by_cases hbeq : j / 8 = hiPos idx / 8
  · rw [hbeq, hbit (j % 8) (Nat.mod_lt _ (by decide))]
    split_ifs with hm
    · have hjeq : j = hiPos idx := by omega
      cases hn : sigNarrow idx
      · have := (hiPos_wide idx hidx hn).2
        rw [← hjeq] at this; rw [this] at hjo; omega
      · rw [hnar hn, Bool.or_false]
    · rfl
  · have hne : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + j / 8) ≠
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) := by
      intro heq; have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega),
          bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)] at this
      omega
    have hlo_out : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + j / 8)).toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨
        LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + j / 8)).toNat := by
      right
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)]
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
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

theorem MemAlignedEqOutside.of_writeSigNode {idx : Nat} (hidx : idx < TOTAL_NODES)
    {s t : MachineState}
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) →
      t.getByte a = s.getByte a) :
    MemAlignedEqOutside [(0x0060, 0x0bf8)] s t := by
  have hp := hiPos_le idx hidx
  intro a hal ha
  have h1 := ha (0x0060, 0x0bf8) (by simp)
  have ha_lt := a.isLt
  apply getMem_eq_of_getByte_8 a hal
  intro j hj
  have htoNat : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  apply hout
  · rw [htoNat]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at h1 hidx ⊢; omega
  · intro heq; have := congrArg BitVec.toNat heq
    rw [htoNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)] at this
    simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at h1 hidx this hp; omega

theorem SigRegionPreserved.preserves_sigNodeAt {lo hi idx : Nat} {s t : MachineState} {nd : Node}
    (hp : SigRegionPreserved lo hi s t) (hidx : idx < TOTAL_NODES)
    (hout : idx < lo ∨ hi ≤ idx) (hnd : SigNodeAt s idx nd) :
    SigNodeAt t idx nd := by
  refine ⟨?_, ?_, ?_, hnd.2.2.2⟩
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
  · intro hw
    rw [← hnd.2.2.1 hw]
    have hw' := hiPos_wide idx hidx hw
    exact hp.2 (hiPos idx) hw'.1 (by rw [hw'.2]; exact hout)

theorem SigRegionPreserved.preserves_sigHiZero {lo hi a b : Nat} {s t : MachineState}
    (hp : SigRegionPreserved lo hi s t) (hb : b ≤ TOTAL_NODES)
    (hdisj : ∀ idx, a ≤ idx → idx < b → idx < lo ∨ hi ≤ idx)
    (hz : SigHiZero s a b) : SigHiZero t a b := by
  intro idx ha hlt
  obtain ⟨hw, hz0⟩ := hz idx ha hlt
  have hw' := hiPos_wide idx (by omega) hw
  refine ⟨hw, ?_⟩
  rw [hp.2 (hiPos idx) hw'.1 (by rw [hw'.2]; exact hdisj idx ha hlt)]
  exact hz0

theorem MemEqOutside.mono_ranges {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∀ a : Word, (∀ rng₂ ∈ r₂, a.toNat < rng₂.1 ∨ rng₂.2 ≤ a.toNat) →
      a.toNat < rng₁.1 ∨ rng₁.2 ≤ a.toNat) :
    MemEqOutside r₂ s t := fun a ha => h a (fun rng₁ hr₁ => hsub rng₁ hr₁ a ha)

/-! ### Bit-vector, JAL, and Wire Helpers -/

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

private theorem bv_reloc_idx (base : Word) (i k : Nat) :
    (0x1000#64 + BitVec.ofNat 64 (4 * k)) + ((base + BitVec.ofNat 64 (4 * i)) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i + k)) := by
  rw [bv_reloc_pc, bv_ofNat_add]; congr 2; omega

private theorem bv_add_neg48_toNat {sp : Word} (h : 48 ≤ sp.toNat) :
    (sp + 0xffffffffffffffd0#64).toNat = sp.toNat - 48 := by
  have hsp := sp.isLt
  have hc : (0xffffffffffffffd0#64 : Word).toNat = 18446744073709551568 := rfl
  rw [BitVec.toNat_add, hc]
  omega

private theorem bv_neg48_add48 (sp : Word) :
    (sp + 0xffffffffffffffd0#64) + 48#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffffd0#64 : Word) + 48#64 = 0#64 by decide, BitVec.add_zero]

private theorem bv_add_neg80_toNat {sp : Word} (h : 80 ≤ sp.toNat) :
    (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
  have hsp := sp.isLt
  have hc : (0xffffffffffffffb0#64 : Word).toNat = 18446744073709551536 := rfl
  rw [BitVec.toNat_add, hc]
  omega

private theorem bv_neg80_add80 (sp : Word) :
    (sp + 0xffffffffffffffb0#64) + 80#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffffb0#64 : Word) + 80#64 = 0#64 by decide, BitVec.add_zero]

private theorem bv_add_small_toNat {w : Word} {k : Nat} (hk : w.toNat + k < 2 ^ 64) :
    (w + BitVec.ofNat 64 k).toNat = w.toNat + k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt hk

theorem chainWireM_eq_bgsGuardChainM (pos layer owner depth nodeIdx start steps : Nat) (nd : Node) :
    chainWireM KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) nodeIdx depth start steps nd =
      bgsGuardChainM pos layer owner depth nodeIdx start steps nd := by
  induction steps generalizing start nd with
  | zero => rfl
  | succ n ih =>
    simp only [chainWireM, bgsGuardChainM, qQuery, hQuery, wireBgsGuard]
    congr 1; funext a; exact ih (start + 1) (ansNode a)

/-! ============================================================================
    SECTION 2: `bgs_edge_guard` (`0x1a70#64`, 28 insns) ↔ `Scheme.bgsGuardWithSave`
    ============================================================================ -/

/-- Registers clobbered by `bgs_edge_guard` (preserves `ra`, `sp`, `gp`, `tp`, `s0..s11`, `a7`). -/
def bgsEdgeGuardClob : List Reg := runChainClob

/-- Scratch + stack memory ranges touched by `bgs_edge_guard` (excluding signature). -/
def bgsEdgeGuardMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 48, sp.toNat)]

private def begCodeLit : List (BitVec 32) := [
  0xfd010113#32, 0x00113023#32, 0x0406c863#32, 0x00a13423#32, 0x00b13823#32, 0x00c13c23#32, 0x02d13023#32, 0x03113423#32,
  0x40d606b3#32, 0x00000613#32, 0xf19ff0ef#32, 0x02813503#32, 0xf91ff0ef#32, 0x00813503#32, 0x01013583#32, 0x01813603#32,
  0x02013683#32, 0x40d60633#32, 0xef9ff0ef#32, 0x00013083#32, 0x03010113#32, 0x00008067#32, 0x00060693#32, 0x00000613#32,
  0xee1ff0ef#32, 0x00013083#32, 0x03010113#32, 0x00008067#32
]

set_option maxRecDepth 8000 in
private theorem begCode_eq : bgsEdgeGuardCode = begCodeLit := rfl

private theorem codeAt_begLit : CodeAt signImage SG_PC_bgs_edge_guard begCodeLit :=
  begCode_eq ▸ codeAt_bgsEdgeGuard_sign

private def begBlkPrologue : List (BitVec 32) := (begCodeLit.drop 0).take 3
private def begBlkSavePre1 : List (BitVec 32) := (begCodeLit.drop 3).take 7
private def begBlkSaveMid  : List (BitVec 32) := (begCodeLit.drop 11).take 1
private def begBlkSavePre2 : List (BitVec 32) := (begCodeLit.drop 13).take 5
private def begBlkSaveEpi  : List (BitVec 32) := (begCodeLit.drop 19).take 2
private def begBlkFullPre  : List (BitVec 32) := (begCodeLit.drop 22).take 2
private def begBlkFullEpi  : List (BitVec 32) := (begCodeLit.drop 25).take 2

shrincs_block begSymPrologue := symRun {} begBlkPrologue 0x1000#64 8
shrincs_block begSymSavePre1 := symRun {} begBlkSavePre1 0x1000#64 16
shrincs_block begSymSaveMid  := symRun {} begBlkSaveMid  0x1000#64 8
shrincs_block begSymSavePre2 := symRun {} begBlkSavePre2 0x1000#64 16
shrincs_block begSymSaveEpi  := symRun {} begBlkSaveEpi  0x1000#64 8
shrincs_block begSymFullPre  := symRun {} begBlkFullPre  0x1000#64 8
shrincs_block begSymFullEpi  := symRun {} begBlkFullEpi  0x1000#64 8

private theorem begIndepPrologue : allPcIndep begBlkPrologue = true := rfl
private theorem begIndepSavePre1 : allPcIndep begBlkSavePre1 = true := rfl
private theorem begIndepSaveMid  : allPcIndep begBlkSaveMid  = true := rfl
private theorem begIndepSavePre2 : allPcIndep begBlkSavePre2 = true := rfl
private theorem begIndepSaveEpi  : allPcIndep begBlkSaveEpi  = true := rfl
private theorem begIndepFullPre  : allPcIndep begBlkFullPre  = true := rfl
private theorem begIndepFullEpi  : allPcIndep begBlkFullEpi  = true := rfl

private theorem begPresPrologue : regFilePreserved [.x2] begSymPrologue.res.st.regs = true := rfl
private theorem begPresSavePre1 : regFilePreserved [.x12, .x13] begSymSavePre1.res.st.regs = true := rfl
private theorem begPresSaveMid  : regFilePreserved [.x10] begSymSaveMid.res.st.regs = true := rfl
private theorem begPresSavePre2 : regFilePreserved [.x10, .x11, .x12, .x13] begSymSavePre2.res.st.regs = true := rfl
private theorem begPresSaveEpi  : regFilePreserved [.x1, .x2] begSymSaveEpi.res.st.regs = true := rfl
private theorem begPresFullPre  : regFilePreserved [.x12, .x13] begSymFullPre.res.st.regs = true := rfl
private theorem begPresFullEpi  : regFilePreserved [.x1, .x2] begSymFullEpi.res.st.regs = true := rfl

private theorem begMemNilSaveMid  : begSymSaveMid.res.st.mem = [] := rfl
private theorem begMemNilSavePre2 : begSymSavePre2.res.st.mem = [] := rfl
private theorem begMemNilSaveEpi  : begSymSaveEpi.res.st.mem = [] := rfl
private theorem begMemNilFullPre  : begSymFullPre.res.st.mem = [] := rfl
private theorem begMemNilFullEpi  : begSymFullEpi.res.st.mem = [] := rfl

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

private theorem begCallRC1 : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 10) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_begLit 10 0xf19ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCallWSN : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 12) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13))).setPC SG_PC_write_sig_node) :=
  Steps.of_jal_ra_code codeAt_begLit 12 0xf91ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCallRC2 : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 18) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_begLit 18 0xef9ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCallRCFull : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 24) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_begLit 24 0xee1ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCode_len : begCodeLit.length = 28 := rfl
private theorem begRetSave : begCodeLit[21]? = some 0x00008067#32 := rfl
private theorem begRetFull : begCodeLit[27]? = some 0x00008067#32 := rfl

private theorem begSubPrologue : CodeAt signImage SG_PC_bgs_edge_guard begBlkPrologue := by
  simpa [begBlkPrologue] using CodeAt.sub codeAt_begLit 0 3 (by rw [begCode_len]; omega)
private theorem begSubSavePre1 : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3)) begBlkSavePre1 :=
  CodeAt.sub codeAt_begLit 3 7 (by rw [begCode_len]; omega)
private theorem begSubSaveMid : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11)) begBlkSaveMid :=
  CodeAt.sub codeAt_begLit 11 1 (by rw [begCode_len]; omega)
private theorem begSubSavePre2 : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13)) begBlkSavePre2 :=
  CodeAt.sub codeAt_begLit 13 5 (by rw [begCode_len]; omega)
private theorem begSubSaveEpi : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19)) begBlkSaveEpi :=
  CodeAt.sub codeAt_begLit 19 2 (by rw [begCode_len]; omega)
private theorem begSubFullPre : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)) begBlkFullPre :=
  CodeAt.sub codeAt_begLit 22 2 (by rw [begCode_len]; omega)
private theorem begSubFullEpi : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25)) begBlkFullEpi :=
  CodeAt.sub codeAt_begLit 25 2 (by rw [begCode_len]; omega)

/-- Helper: `sp + (-48) + off` is valid 8-byte memory access for `off ∈ {0, 8, 16, 24, 32, 40}`. -/
private theorem stack48_accessValid {sp : Word} (hal : sp.toNat % 8 = 0)
    (hlo : 0x3030 ≤ sp.toNat) (hhi : sp.toNat ≤ MEMORY_BYTES)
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

private theorem begPrologue_spec (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3030 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = (if BitVec.slt (s.getReg .x13) 0#64
              then SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)
              else SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3)) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffd0#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64) = s.getReg .x1 ∧
      RegsPreserved [.x2] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s t := by
  have hsp1_nat : (s.getReg .x2 + 0xffffffffffffffd0#64).toNat = (s.getReg .x2).toNat - 48 :=
    bv_add_neg48_toNat (by omega)
  have hobl : begSymPrologue.res.obligs s := by
    simp only [Result.obligs, begSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact accessValid_of_nat _ 8 (by rw [hsp1_nat]; omega) (by rw [hsp1_nat]; omega)
  have hst := symRun_reloc begSymPrologue begIndepPrologue begSubPrologue s hpc hobl
  refine ⟨_, hst, ?_,
    by simp only [SymState.toState_getReg, begSymPrologue.res, RegFile.get, E.eval, BinOp.eval],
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
    (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 ∧
      RegsPreserved [.x1, .x12, .x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc begSymFullPre begIndepFullPre begSubFullPre s hpc trivial
  set s1 := begSymFullPre.res.st.toState s
    (begSymFullPre.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 24) := by
    simp only [s1, SymState.toState_pc, begSymFullPre.res, E.eval]; decide
  have hst1 := begCallRCFull s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13] s s1 := SymState.regsPreserved begPresFullPre s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))).setPC SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilFullPre s _ a]⟩

private theorem begFullEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))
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
    (begSymFullEpi.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 27) := by
    simp only [s1, SymState.toState_pc, begSymFullEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_begLit 27 begRetFull s1 hpc1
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
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 8 8 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 - s.getReg .x13 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64) = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 8#64) = s.getReg .x10 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 16#64) = s.getReg .x11 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 24#64) = s.getReg .x12 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) = s.getReg .x13 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 40#64) = s.getReg .x17 ∧
      RegsPreserved [.x1, .x12, .x13] s t ∧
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
    (begSymSavePre1.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, begSymSavePre1.res, E.eval]; decide
  have hst1 := begCallRC1 s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13] s s1 := SymState.regsPreserved begPresSavePre1 s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11))).setPC SG_PC_run_chain) :=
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
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 2 2 t ∧
      t.pc = SG_PC_write_sig_node ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x10 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 40#64) ∧
      RegsPreserved [.x1, .x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSaveMid.res.obligs s := by
    simp only [Result.obligs, begSymSaveMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 40) rfl (by omega)
  have hst0 := symRun_reloc begSymSaveMid begIndepSaveMid begSubSaveMid s hpc hobl
  set s1 := begSymSaveMid.res.st.toState s
    (begSymSaveMid.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 12) := by
    simp only [s1, SymState.toState_pc, begSymSaveMid.res, E.eval]; decide
  have hst1 := begCallWSN s1 hpc1
  have hr0 : RegsPreserved [.x10] s s1 := SymState.regsPreserved begPresSaveMid s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13))).setPC SG_PC_write_sig_node) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSaveMid.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilSaveMid s _ a]⟩

private theorem begSavePre2_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 6 6 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19) ∧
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
    (begSymSavePre2.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 18) := by
    simp only [s1, SymState.toState_pc, begSymSavePre2.res, E.eval]; decide
  have hst1 := begCallRC2 s1 hpc1
  have hr0 : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved begPresSavePre2 s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19))).setPC SG_PC_run_chain) :=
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
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19))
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
    (begSymSaveEpi.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 21) := by
    simp only [s1, SymState.toState_pc, begSymSaveEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_begLit 21 begRetSave s1 hpc1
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

/-- Exact lockstep simulation of `bgs_edge_guard` (`0x1a70#64`, `28` insns) against `Scheme.bgsGuardWithSave`. -/
theorem bgsEdgeGuard_spec
    (pos layer owner depth nodeIdx cap sigIdx : Nat)
    (saveE : Option Nat) (nd : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) (hcap : cap ≤ 128)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3030 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : match saveE with
      | none => s.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ cap ∧
          s.getReg .x13 = BitVec.ofNat 64 v ∧
          s.getReg .x17 = BitVec.ofNat 64 sigIdx ∧
          sigIdx < TOTAL_NODES ∧
          SigHiZero s sigIdx (sigIdx + 1) ∧ TabsAt s) :
    SimRun signImage s (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)
      (66 + 18 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        (match saveE with
          | none =>
              res.2 = none ∧
              MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t ∧
              SigRegionPreserved sigIdx sigIdx s t
          | some _ =>
              ∃ mid, res.2 = some mid ∧
              SigNodeAt t sigIdx mid ∧
              SigRegionPreserved sigIdx (sigIdx + 1) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem (s.getReg .x2)) s t) ∧
        cost.steps ≤ (if saveE.isNone then 23 + 18 * cap else 66 + 18 * cap) ∧
        cost.cycles ≤ (if saveE.isNone then 23 + 147 * cap else 66 + 147 * cap) ∧
        cost.blocks = cap ∧
        cost.calls = cap) := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffd0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := bv_add_neg48_toNat (by omega)
  obtain ⟨s1, hstP, hs1_pc, hs1_sp, hs1_m0, hregsP, hmemP⟩ := begPrologue_spec s hpc hsp_al hsp_lo hsp_hi
  cases saveE with
  | none =>
    have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22) := by
      simpa [hsave] using hs1_pc
    obtain ⟨s2, hstFP, hs2_pc, hs2_ra, hs2_a2, hs2_a3, hregsFP, hmemFP⟩ := begFullPre_spec s1 hpc1
    have hregs_s2 : RegsPreserved [.x1, .x2, .x12, .x13] s s2 :=
      hregsP.trans hregsFP (by decide) (by decide)
    have hPreSteps : Steps signImage s 6 6 s2 := Steps.of_eq (hstP.trans hstFP) rfl rfl
    have hRC := runChain_spec codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
      nodeIdx depth 0 cap nd (by decide) hl hni hd (by omega) s2 hs2_pc
      (by rw [hregs_s2 .x10 (by decide), ha0])
      (by rw [hregs_s2 .x11 (by decide), ha1])
      hs2_a2
      (by rw [hs2_a3, hregsP .x12 (by decide), ha2])
      (by rw [hregs_s2 .x14 (by decide), ha4])
      (by rw [hregs_s2 .x15 (by decide), ha5])
      (by rw [hregs_s2 .x16 (by decide), ha6])
    rw [chainWireM_eq_bgsGuardChainM] at hRC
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
        have hupc' : u.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) := by
          rw [hupc, hs2_ra]; exact bv_and_not1_of_even (by decide)
        have hu_sp : u.getReg .x2 = sp1 := by
          rw [hregsRC .x2 (by decide), hregsFP .x2 (by decide), hs1_sp]
        exact begFullEpi_spec sp0 hsp_al hsp_lo hsp_hi u hupc' hu_sp)
    unfold bgsGuardWithSave
    rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd; pure (e, (none : Option Node))) =
        (fun e => (e, (none : Option Node))) <$> bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd by
      rw [map_eq_pure_bind]]
    refine (SimRun.map (fun e => (e, (none : Option Node))) hFinal).conseq (m₂ := 66 + 18 * cap) (by omega) ?_
    rintro t res cost ⟨e, ⟨u, c1, ⟨cRC, ⟨_, hu14, hu15, hu16, hregsRC, hmemRC, hcRC⟩, _, rfl⟩, _,
      ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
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
      ?_, ⟨rfl, hmem_all, SigRegionPreserved.of_memEqOutside hmem_all (by
        intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> omega)⟩,
      ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [htra, hu_m0]
      · by_cases hr2 : r = .x2
        · subst hr2; exact htsp
        · rw [hregsE r (by simp [hr1, hr2]), hregsRC r hr,
            hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                           rcases hm with rfl | rfl | rfl | rfl
                           · exact hr1 rfl
                           · exact hr2 rfl
                           · exact hr (by decide)
                           · exact hr (by decide))]
    · simp only [Option.isNone_none, ↓reduceIte, ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
    · simp only [Option.isNone_none, ↓reduceIte, ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
  | some v =>
    rcases hsave with ⟨hv_le, ha3, ha7, hsig_lt, hhz, htabS⟩
    have hsig_w : sigNarrow sigIdx = false := (hhz sigIdx le_rfl (by omega)).1
    have hnarM : ∀ nd : Node, sigNarrow sigIdx = true → nodeHi nd = false := fun _ h => by rw [hsig_w] at h; cases h
    have hslt0 : BitVec.slt (BitVec.ofNat 64 v) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]; rfl
    have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3) := by
      simpa [ha3, hslt0] using hs1_pc
    obtain ⟨s2, hstSP1, hs2_pc, hs2_ra, hs2_a2, hs2_a3,
      hs2_m0, hs2_m8, hs2_m16, hs2_m24, hs2_m32, hs2_m40, hregsSP1, hmemSP1⟩ :=
      begSavePre1_spec sp0 hsp_al hsp_lo hsp_hi s1 hpc1 hs1_sp
    have hregs_s2 : RegsPreserved [.x1, .x2, .x12, .x13] s s2 :=
      hregsP.trans hregsSP1 (by decide) (by decide)
    have hmem_s_s2 : MemEqOutside [(sp0.toNat - 48, sp0.toNat)] s s2 := hmemP.trans hmemSP1
    have hPre1Steps : Steps signImage s 11 11 s2 := Steps.of_eq (hstP.trans hstSP1) rfl rfl
    have hRC1 := runChain_spec codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
      nodeIdx depth 0 (cap - v) nd (by decide) hl hni hd (by omega) s2 hs2_pc
      (by rw [hregs_s2 .x10 (by decide), ha0])
      (by rw [hregs_s2 .x11 (by decide), ha1])
      hs2_a2
      (by rw [hs2_a3, hregsP .x12 (by decide), hregsP .x13 (by decide), ha2, ha3]
          exact bv_ofNat_sub hv_le (by omega))
      (by rw [hregs_s2 .x14 (by decide), ha4])
      (by rw [hregs_s2 .x15 (by decide), ha5])
      (by rw [hregs_s2 .x16 (by decide), ha6])
    rw [chainWireM_eq_bgsGuardChainM] at hRC1
    have hRun1 := SimRun.steps_then hPre1Steps hRC1
    unfold bgsGuardWithSave
    dsimp only
    refine (SimRun.bind
      (ideal₂ := fun mid => do
        let e ← bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid
        pure (e, some mid))
      (m₂ := 41 + 18 * v)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        res.2 = some mid ∧
        SigNodeAt t sigIdx mid ∧
        SigRegionPreserved sigIdx (sigIdx + 1) s t ∧
        MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) s t ∧
        c2.steps ≤ 41 + 18 * v ∧
        c2.cycles ≤ 41 + 147 * v ∧
        c2.blocks = v ∧
        c2.calls = v)
      hRun1 (fun u1 mid _ ⟨_, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, _⟩, _, _⟩ _ => by
        have hu1_pc' : u1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11) := by
          rw [hu1_pc, hs2_ra]; exact bv_and_not1_of_even (by decide)
        have hu1_sp : u1.getReg .x2 = sp1 := by
          rw [hregsRC1 .x2 (by decide), hregsSP1 .x2 (by decide), hs1_sp]
        have hu1_stk : ∀ off ≤ 40, u1.getMem (sp1 + BitVec.ofNat 64 off) = s2.getMem (sp1 + BitVec.ofNat 64 off) := by
          intro off hoff
          exact hmemRC1 _ (by
            intro r hr; simp [runChainMem] at hr
            rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]
            rcases hr with rfl | rfl <;> omega)
        have hmem_s_u1 : MemEqOutside (bgsEdgeGuardMem sp0) s u1 := fun a ha => by
          rw [hmemRC1 a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                            · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                            · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
            hmem_s_s2 a (by intro r hr; simp at hr; subst hr; exact ha (sp0.toNat - 48, sp0.toNat) (by simp [bgsEdgeGuardMem]))]
        have hsr_s_u1 : SigRegionPreserved sigIdx sigIdx s u1 :=
          SigRegionPreserved.of_memEqOutside hmem_s_u1 (by
            intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> omega)
        -- 4a. SaveMid + write_sig_node
        obtain ⟨u2, hstMid, hu2_pc, hu2_ra, hu2_a0, hregsMid, hmemMid⟩ :=
          begSaveMid_spec sp0 hsp_al hsp_lo hsp_hi u1 hu1_pc' hu1_sp
        have hu2_a0' : u2.getReg .x10 = BitVec.ofNat 64 sigIdx := by
          rw [hu2_a0, show u1.getMem (sp1 + 40#64) = s2.getMem (sp1 + 40#64) from hu1_stk 40 (by omega),
            hs2_m40, hregsP .x17 (by decide), ha7]
        obtain ⟨u3, hstW, hu3_pc, hregsW, hu3_m0, hu3_m8, hu3_bit, hu3_out⟩ :=
          writeSigNode_spec codeAt_writeSigNode_sign sigIdx hsig_lt mid u2 hu2_pc hu2_a0'
            (by rw [hregsMid .x14 (by decide), hu1_14])
            (by rw [hregsMid .x15 (by decide), hu1_15])
            (by rw [hregsMid .x16 (by decide), hu1_16])
            (TabsAt.of_eq hmemMid (TabsAt.of_memEqOutside hmem_s_u1 (by
              intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> omega) htabS))
            (hnarM mid)
        have hu3_pc' : u3.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13) := by
          rw [hu3_pc, hu2_ra]; exact bv_and_not1_of_even (by decide)
        have hregs_u13 : RegsPreserved (.x1 :: bgsEdgeGuardClob) u1 u3 :=
          hregsMid.trans hregsW (by decide) (by decide)
        have hma_u13 : MemAlignedEqOutside [(0x0060, 0x0bf8)] u1 u3 :=
          (MemAlignedEqOutside.of_all hmemMid).trans (MemAlignedEqOutside.of_writeSigNode hsig_lt hu3_out)
        have hsr_u13 : SigRegionPreserved sigIdx (sigIdx + 1) u1 u3 := by
          refine SigRegionPreserved.of_writeSigNode (nd := mid) le_rfl (by omega) hsig_lt (hnarM mid) ?_ ?_
          · intro k hk
            have hb := hu3_bit k hk
            have hu2b : u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos sigIdx / 8)) =
                u1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos sigIdx / 8)) := by
              unfold MachineState.getByte; rw [hmemMid]
            rwa [hu2b] at hb
          · intro a h1 h2
            exact (hu3_out a h1 h2).trans (by unfold MachineState.getByte; rw [hmemMid])
        have hsig_u3 : SigNodeAt u3 sigIdx mid := by
          refine ⟨hu3_m0, hu3_m8, fun _ => ?_, hnarM mid⟩
          have hb := hu3_bit (hiPos sigIdx % 8) (Nat.mod_lt _ (by decide))
          have hu2b : (u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos sigIdx / 8))).getLsbD (hiPos sigIdx % 8) = false := by
            have h1 : u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos sigIdx / 8)) =
                u1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos sigIdx / 8)) := by
              unfold MachineState.getByte; rw [hmemMid]
            rw [h1]
            exact (hsr_s_u1.preserves_sigHiZero (by omega) (fun _ _ _ => by omega) hhz sigIdx le_rfl (by omega)).2
          simpa [hu2b] using hb
        have hu3_sp : u3.getReg .x2 = sp1 := by rw [hregs_u13 .x2 (by decide), hu1_sp]
        have hu3_stk : ∀ off ≤ 40, off % 8 = 0 →
            u3.getMem (sp1 + BitVec.ofNat 64 off) = s2.getMem (sp1 + BitVec.ofNat 64 off) := by
          intro off hoff hoff_al
          rw [hma_u13 _
            (by rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]; omega)
            (by intro r hr; simp at hr; subst hr
                rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]; omega),
            hu1_stk off hoff]
        -- 4b. SavePre2 + run_chain(cap - v, v)
        obtain ⟨u4, hstSP2, hu4_pc, hu4_ra, hu4_a0, hu4_a1, hu4_a2, hu4_a3, hregsSP2, hmemSP2⟩ :=
          begSavePre2_spec sp0 hsp_al hsp_lo hsp_hi u3 hu3_pc' hu3_sp
        have hregs_u14 : RegsPreserved (.x1 :: bgsEdgeGuardClob) u1 u4 :=
          hregs_u13.trans hregsSP2 (fun _ h => h) (by decide)
        set kw := if nodeHi mid then 14 else 6
        have hMidSteps : Steps signImage u1 (8 + kw) (8 + kw) u4 :=
          Steps.of_eq ((hstMid.trans hstW).trans hstSP2) (by omega) (by omega)
        have hRC2 := runChain_spec codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
          nodeIdx depth (cap - v) v mid (by decide) hl hni hd (by omega) u4 hu4_pc
          (by rw [hu4_a0, show u3.getMem (sp1 + 8#64) = s2.getMem (sp1 + 8#64) from hu3_stk 8 (by omega) rfl,
                  hs2_m8, hregsP .x10 (by decide), ha0])
          (by rw [hu4_a1, show u3.getMem (sp1 + 16#64) = s2.getMem (sp1 + 16#64) from hu3_stk 16 (by omega) rfl,
                  hs2_m16, hregsP .x11 (by decide), ha1])
          (by rw [hu4_a2,
                  show u3.getMem (sp1 + 24#64) = BitVec.ofNat 64 cap from
                    (hu3_stk 24 (by omega) rfl).trans (hs2_m24.trans ((hregsP .x12 (by decide)).trans ha2)),
                  show u3.getMem (sp1 + 32#64) = BitVec.ofNat 64 v from
                    (hu3_stk 32 (by omega) rfl).trans (hs2_m32.trans ((hregsP .x13 (by decide)).trans ha3))]
              exact bv_ofNat_sub hv_le (by omega))
          (by rw [hu4_a3, show u3.getMem (sp1 + 32#64) = s2.getMem (sp1 + 32#64) from hu3_stk 32 (by omega) rfl,
                  hs2_m32, hregsP .x13 (by decide), ha3])
          (by rw [hregsSP2 .x14 (by decide), hregsW .x14 (by decide), hregsMid .x14 (by decide), hu1_14])
          (by rw [hregsSP2 .x15 (by decide), hregsW .x15 (by decide), hregsMid .x15 (by decide), hu1_15])
          (by rw [hregsSP2 .x16 (by decide), hregsW .x16 (by decide), hregsMid .x16 (by decide), hu1_16])
        rw [chainWireM_eq_bgsGuardChainM] at hRC2
        have hRun2 := SimRun.steps_then hMidSteps hRC2
        -- 4c. SaveEpi + ret
        have hFinal2 := SimRun.then_exists
          (Q := fun w _ _ t =>
            t.pc = w.getMem sp1 &&& ~~~1#64 ∧
            t.getReg .x1 = w.getMem sp1 ∧
            t.getReg .x2 = sp0 ∧
            RegsPreserved [.x1, .x2] w t ∧
            (∀ a, t.getMem a = w.getMem a))
          (k := 3) (cyc := 3) hRun2
          (fun w _ _ ⟨_, ⟨hwpc, _, _, _, hregsRC2, _, _⟩, _, _⟩ _ => by
            have hwpc' : w.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19) := by
              rw [hwpc, hu4_ra]; exact bv_and_not1_of_even (by decide)
            have hw_sp : w.getReg .x2 = sp1 := by
              rw [hregsRC2 .x2 (by decide), hregs_u14 .x2 (by decide), hu1_sp]
            exact begSaveEpi_spec sp0 hsp_al hsp_lo hsp_hi w hwpc' hw_sp)
        rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid; pure (e, some mid)) =
            (fun e => (e, some mid)) <$> bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid by
          rw [map_eq_pure_bind]]
        refine (SimRun.map (fun e => (e, some mid)) hFinal2).conseq
          (m₂ := 41 + 18 * v) (by simp [kw]; split_ifs <;> omega) ?_
        rintro t res c2 ⟨e, ⟨w, c2a, ⟨cRC2, ⟨_, hw14, hw15, hw16, hregsRC2, hmemRC2, hcRC2⟩, _, rfl⟩, _,
          ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
        have hw_m0 : w.getMem sp1 = s.getReg .x1 := by
          rw [hmemRC2 sp1 (by intro r hr; simp [runChainMem] at hr; rw [hsp1_nat]; rcases hr with rfl | rfl <;> omega),
            hmemSP2 sp1, show u3.getMem sp1 = s2.getMem sp1 from by simpa using hu3_stk 0 (by omega) rfl,
            hs2_m0, hs1_m0]
        have hmem_u3_t : MemEqOutside runChainMem u3 t := fun a ha => by
          rw [hmemE a, hmemRC2 a ha, hmemSP2 a]
        have hsr_u3_t : SigRegionPreserved sigIdx (sigIdx + 1) u3 t :=
          SigRegionPreserved.of_memEqOutside hmem_u3_t (by
            intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
        have hsr_s_t : SigRegionPreserved sigIdx (sigIdx + 1) s t :=
          ((hsr_s_u1.mono (fun _ h1 h2 => by omega)).trans hsr_u13).trans hsr_u3_t
        have hma_s_t : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) s t := by
          have hm1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) s u1 :=
            (MemAlignedEqOutside.of_memEqOutside hmem_s_u1).mono_ranges (fun r hr a ha => ha r (by simp [hr]))
          have hm2 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) u1 u3 :=
            hma_u13.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
          have hm3 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) u3 t :=
            (MemAlignedEqOutside.of_memEqOutside hmem_u3_t).mono_ranges (fun r hr a ha => by
              simp [runChainMem] at hr; rcases hr with rfl | rfl
              · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
              · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem]))
          exact (hm1.trans hm2).trans hm3
        have hsig_t : SigNodeAt t sigIdx mid := by
          have hsr_e : SigRegionPreserved 0 0 u3 t :=
            SigRegionPreserved.of_memEqOutside hmem_u3_t (by
              intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
          exact hsr_e.preserves_sigNodeAt hsig_lt (by omega) hsig_u3
        refine ⟨by rw [htpc, hw_m0],
          by rw [hregsE .x14 (by decide), hw14],
          by rw [hregsE .x15 (by decide), hw15],
          by rw [hregsE .x16 (by decide), hw16],
          ?_, rfl, hsig_t, hsr_s_t, hma_s_t, ?_, ?_, ?_, ?_⟩
        · intro r hr
          by_cases hr1 : r = .x1
          · subst hr1; rw [htra, hw_m0]
          · by_cases hr2 : r = .x2
            · subst hr2; exact htsp
            · rw [hregsE r (by simp [hr1, hr2]), hregsRC2 r hr,
                hregs_u14 r (by simp [hr1, hr]), hregsRC1 r hr,
                hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                               rcases hm with rfl | rfl | rfl | rfl
                               · exact hr1 rfl
                               · exact hr2 rfl
                               · exact hr (by decide)
                               · exact hr (by decide))]
        · simp only [ExecCost.add, hcRC2, kw]; split_ifs <;> dsimp only <;> omega
        · simp only [ExecCost.add, hcRC2, kw]; split_ifs <;> dsimp only <;> omega
        · simp only [ExecCost.add, hcRC2]; split_ifs <;> dsimp only <;> omega
        · simp only [ExecCost.add, hcRC2]; split_ifs <;> dsimp only <;> omega)).conseq (m₂ := 66 + 18 * cap) (by omega) ?_
    rintro t res cost ⟨u1, mid, c1, c2, ⟨cRC1, ⟨_, _, _, _, _, _, hcRC1⟩, _, rfl⟩, _,
      ⟨htpc, ht14, ht15, ht16, hregs, hres2, hsig, hsr, hma, hc2_st, hc2_cy, hc2_bl, hc2_ca⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, hregs, ⟨mid, hres2, hsig, hsr, hma⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ExecCost.add, hcRC1]
      split_ifs <;> dsimp only <;> omega
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ExecCost.add, hcRC1]
      split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC1, hc2_bl]; split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC1, hc2_ca]; split_ifs <;> dsimp only <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsTree
