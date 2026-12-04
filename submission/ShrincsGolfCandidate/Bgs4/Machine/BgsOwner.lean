import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge

/-!
# Bgs4-S1 RV64IM Verification of `bgs_build_owner` (`signImage`)

Exports `bgsBuildOwner_spec`: starting at `SG_PC_bgs_build_owner = 0x1ae0#64` in `signImage`,
the 241-instruction `bgs_build_owner` subroutine lockstep-simulates `Scheme.bgsOwnerTreeM`.

Proof structure: the machine's iterative post-order loop (`bbo_leaf_loop` / `bbo_climb` /
`bbo_push` with the explicit `ADDR_TSTACK` stack) is matched against the recursive
`Scheme.bgsOwnerSubtreeM` by height induction (`bboPair_spec` for `k = 0`, `bboSucc_spec`
for `k + 1`).  Each subtree run starts at `bbo_leaf_loop` with `s6 = base * 2^(k+1)` and ends
inside `bbo_climb` (`idx 111`) with `s8 = k + 1`, `s9 = base`, and the subtree root in
`(a4, a5, a6)`.  Leaves come from `BgsOwnerHelpers.bboLeafOne_spec`, merges from
`BgsOwnerMerge.bboMergeEdge_spec`, and the PRF / odd-seed / push / prologue / epilogue
blocks from `BgsOwnerBase`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsOwner

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

set_option maxRecDepth 4000

/-! ============================================================================
    SECTION 0: Cost-Accumulating `SimRun` Combinators
    ============================================================================ -/

theorem simRun_bind' {image : Image} {s : MachineState} {α β : Type}
    {m : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {k₁ k₂ : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s m k₁ P)
    (h₂ : ∀ t a c₁, P t a c₁ → c₁.steps ≤ k₁ →
      SimRun image t (f a) k₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (m >>= f) (k₁ + k₂) Q :=
  (SimRun.bind (P₂ := fun _ _ c₁ u b c₂ => Q u b (c₁.add c₂)) h₁ h₂).conseq le_rfl
    (fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => by rw [hc]; exact hq)

theorem simRun_steps_then' {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    {m : OracleComp HashSpec α} {k₂ : Nat} {Q : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t)
    (hr : SimRun image t m k₂ (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) :
    SimRun image s m (k + k₂) Q :=
  (SimRun.steps_then hs hr).conseq le_rfl (fun _ _ _ ⟨_, hq, _, hc⟩ _ => by rw [hc]; exact hq)

theorem simRun_then_exists' {image : Image} {s : MachineState} {α : Type}
    {m : OracleComp HashSpec α} {k₁ k cyc : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SimRun image s m k₁ P)
    (hs : ∀ t a c, P t a c → c.steps ≤ k₁ →
      ∃ u, Steps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SimRun image s m (k₁ + k) Q :=
  (SimRun.then_exists (Q := fun _ a c u => Q u a (c.add ⟨k, cyc, 0, 0⟩)) hr hs).conseq le_rfl
    (fun _ _ _ ⟨_, _, _, _, hq, hc⟩ _ => by rw [hc]; exact hq)

/-! ============================================================================
    SECTION 1: Frame Predicates and Transport Lemmas
    ============================================================================ -/

/-- Registers clobbered inside one subtree run (preserves `sp, gp, tp, s0..s5, s7`). -/
def bboSubtreeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x22, .x24, .x25, .x26,
   .x27, .x28, .x29, .x30, .x31]

/-- `s2` / `rNext` frame: `s2 = 0` for the top layer, else a 64-node array at `ptr`. -/
def RnAt (rNext : Option (List Node)) (ptr : Word) (s : MachineState) : Prop :=
  match rNext with
  | none => s.getReg .x18 = 0#64
  | some rs =>
      rs.length = 64 ∧ s.getReg .x18 = ptr ∧ ptr ≠ 0#64 ∧
      ptr.toNat % 8 = 0 ∧ 0x1800 ≤ ptr.toNat ∧ ptr.toNat + 2048 ≤ 0x2800 ∧ NodeArrayAt s ptr rs

/-- `s3 / s4` + digits frame for the (optional) target leaf. -/
def TgtAt (targetLeaf : Option Nat) (cw : Option BgsDigits) (sigBase : Nat) (s : MachineState) : Prop :=
  match targetLeaf with
  | none => s.getReg .x19 = 0xffffffffffffffff#64
  | some tl =>
      tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
      sigBase + 7 ≤ TOTAL_NODES ∧
      ∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d

/-- Loop-invariant frame of `bgs_build_owner` (everything a subtree run never changes). -/
structure Frame (skSeed : BitVec 128) (layer w1 : Nat) (rNext : Option (List Node)) (ptr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sigBase : Nat) (sp1 : Word)
    (s : MachineState) : Prop where
  sp : s.getReg .x2 = sp1
  r8 : s.getReg .x8 = BitVec.ofNat 64 layer
  r9 : s.getReg .x9 = BitVec.ofNat 64 w1
  r23 : s.getReg .x23 = 64#64
  sk : SkSeedAt s skSeed
  cc : CCapAt s
  rn : RnAt rNext ptr s
  tg : TgtAt targetLeaf cw sigBase s

/-- Subtree memory footprint including the signature node/hi area. -/
def FP (sp1 : Word) (k : Nat) : List (Nat × Nat) := (0x0060, 0x0bf8) :: bboSubtreeMem sp1 k

theorem memA_sub {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemAlignedEqOutside r1 s t)
    (hsub : ∀ x ∈ r1, ∃ y ∈ r2, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemAlignedEqOutside r2 s t :=
  h.mono_ranges (fun x hx a ha => by
    obtain ⟨y, hy, h1, h2⟩ := hsub x hx
    have := ha y hy
    omega)

theorem memA_of_eq {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r1 s t)
    (hsub : ∀ x ∈ r1, ∃ y ∈ r2, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemAlignedEqOutside r2 s t :=
  memA_sub (MemAlignedEqOutside.of_memEqOutside h) hsub

theorem fp_mono {sp1 : Word} {k1 k2 : Nat} (hk : k1 ≤ k2) :
    ∀ x ∈ FP sp1 k1, ∃ y ∈ FP sp1 k2, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [FP, bboSubtreeMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x0060, 0x0bf8), by simp [FP], le_rfl, le_rfl⟩
  · exact ⟨(0x1000, 0x1040), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1600, 0x1600 + 32 * (k2 + 1)), by simp [FP, bboSubtreeMem], le_rfl, by dsimp only; omega⟩
  · exact ⟨(0x2a00, 0x2a10), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(sp1.toNat - 48, sp1.toNat), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(sp1.toNat + 56, sp1.toNat + 80), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩

theorem fp_facts {sp1 : Word} (hal : sp1.toNat % 8 = 0) (hlo : 0x3030 ≤ sp1.toNat) (k : Nat)
    (hk : k ≤ 5) :
    ∀ r ∈ FP sp1 k, (r.1 % 8 = 0 ∧ r.2 % 8 = 0) ∧ 0x0060 ≤ r.1 ∧
      (0x1327 ≤ r.1 ∨ r.2 ≤ 0x1300) ∧ (0x2800 ≤ r.1 ∨ r.2 ≤ 0x1800) := by
  intro r hr
  simp only [FP, bboSubtreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

theorem fp_tabs {sp1 : Word} (hlo : 0x3030 ≤ sp1.toNat) (k : Nat) (hk : k ≤ 5) :
    ∀ r ∈ FP sp1 k, 0x2bb8 ≤ r.1 ∨ r.2 ≤ 0x2a40 := by
  intro r hr
  simp only [FP, bboSubtreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

theorem fp_tstack_disj {sp1 : Word} (hlo : 0x3030 ≤ sp1.toNat) {k slot : Nat} (hs : k + 1 ≤ slot)
    (hslot : slot < 8) :
    ∀ r ∈ FP sp1 k, 0x1600 + 32 * slot + 24 ≤ r.1 ∨ r.2 ≤ 0x1600 + 32 * slot := by
  intro r hr
  simp only [FP, bboSubtreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

private theorem skSeedAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState} {sk : BitVec 128}
    (hm : MemAlignedEqOutside ranges s t)
    (hge : ∀ rng ∈ ranges, 0x0060 ≤ rng.1) (h : SkSeedAt s sk) : SkSeedAt t sk := by
  refine ⟨?_, ?_⟩
  · rw [hm 16#64 (by decide) (fun r hr => Or.inl (by have := hge r hr; simp; omega))]; exact h.1
  · rw [hm 24#64 (by decide) (fun r hr => Or.inl (by have := hge r hr; simp; omega))]; exact h.2

private theorem ccapAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState}
    (hm : MemAlignedEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1327 ≤ rng.1 ∨ rng.2 ≤ 0x1320)
    (hdisjT : ∀ rng ∈ ranges, 0x2bb8 ≤ rng.1 ∨ rng.2 ≤ 0x2a40)
    (h : CCapAt s) : CCapAt t := by
  refine ⟨fun j hj => ?_, TabsAt.of_getMem (fun a hal' h1 h2 => hm a hal' (fun r hr => by
    have := hdisjT r hr; omega)) h.2⟩
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun r hr => by
    have hto : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      have : ADDR_CCAP.toNat = 0x1320 := rfl
      rw [bv_add_small_toNat (by omega), this]
    rw [hto]; have := hdisj r hr; omega)]
  exact h.1 j hj

private theorem digitsAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState} {d : BgsDigits}
    (hm : MemAlignedEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1307 ≤ rng.1 ∨ rng.2 ≤ 0x1300)
    (h : BgsDigitsAt s d) : BgsDigitsAt t d := by
  intro j hj
  rw [hm.getByte hal (ADDR_DIGITS + BitVec.ofNat 64 j) (fun r hr => by
    have hto : (ADDR_DIGITS + BitVec.ofNat 64 j).toNat = 0x1300 + j := by
      have : ADDR_DIGITS.toNat = 0x1300 := rfl
      rw [bv_add_small_toNat (by omega), this]
    rw [hto]; have := hdisj r hr; omega)]
  exact h j hj

private theorem nodeArrayAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState}
    {ptr : Word} {rs : List Node}
    (hm : MemAlignedEqOutside ranges s t)
    (hptr_al : ptr.toNat % 8 = 0) (hptr_lo : 0x1800 ≤ ptr.toNat) (hptr_hi : ptr.toNat + 2048 ≤ 0x2800)
    (hlen : rs.length = 64)
    (hdisj : ∀ rng ∈ ranges, 0x2800 ≤ rng.1 ∨ rng.2 ≤ 0x1800)
    (h : NodeArrayAt s ptr rs) : NodeArrayAt t ptr rs := by
  intro i hi
  have hget : ∀ off : Nat, off % 8 = 0 → off ≤ 16 →
      t.getMem (ptr + BitVec.ofNat 64 (32 * i + off)) = s.getMem (ptr + BitVec.ofNat 64 (32 * i + off)) := by
    intro off hoff8 hoff
    apply hm _ (by rw [bv_add_small_toNat (by omega)]; omega)
    intro r hr
    rw [bv_add_small_toNat (by omega)]
    have := hdisj r hr; omega
  exact ⟨by rw [show 32 * i = 32 * i + 0 by omega, hget 0 rfl (by omega)]; exact (h i hi).1,
         by rw [hget 8 rfl (by omega)]; exact (h i hi).2.1,
         by rw [hget 16 rfl (by omega)]; exact (h i hi).2.2⟩

private theorem tstackSlot_of_mem {ranges : List (Nat × Nat)} {s t : MachineState}
    {slot : Nat} {nd : Node}
    (hm : MemAlignedEqOutside ranges s t) (hslot : slot < 8)
    (hdisj : ∀ rng ∈ ranges, 0x1600 + 32 * slot + 24 ≤ rng.1 ∨ rng.2 ≤ 0x1600 + 32 * slot)
    (h : TStackSlot s slot nd) : TStackSlot t slot nd := by
  have hts : ADDR_TSTACK.toNat = 0x1600 := rfl
  have hget : ∀ off : Nat, off % 8 = 0 → off ≤ 16 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)) =
      s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)) := by
    intro off hoff8 hoff
    apply hm _ (by rw [bv_add_small_toNat (by omega)]; omega)
    intro r hr
    rw [bv_add_small_toNat (by omega)]
    have := hdisj r hr; omega
  exact ⟨by rw [show 32 * slot = 32 * slot + 0 by omega, hget 0 rfl (by omega)]; exact h.1,
         by rw [hget 8 rfl (by omega)]; exact h.2.1,
         by rw [hget 16 rfl (by omega)]; exact h.2.2⟩

private theorem tstackSlot_of_all {s t : MachineState} {slot : Nat} {nd : Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : TStackSlot s slot nd) : TStackSlot t slot nd :=
  ⟨by rw [hm]; exact h.1, by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2⟩

theorem Frame.transport {sk : BitVec 128} {layer w1 : Nat} {rNext : Option (List Node)} {ptr : Word}
    {T : Option Nat} {cw : Option BgsDigits} {sb : Nat} {sp1 : Word} {s t : MachineState}
    (hF : Frame sk layer w1 rNext ptr T cw sb sp1 s)
    (hal : sp1.toNat % 8 = 0) (hlo : 0x3030 ≤ sp1.toNat)
    (hr : RegsPreserved bboSubtreeClob s t) (hm : MemAlignedEqOutside (FP sp1 5) s t) :
    Frame sk layer w1 rNext ptr T cw sb sp1 t := by
  have hf := fp_facts hal hlo 5 le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr .x2 (by decide)]; exact hF.sp
  · rw [hr .x8 (by decide)]; exact hF.r8
  · rw [hr .x9 (by decide)]; exact hF.r9
  · rw [hr .x23 (by decide)]; exact hF.r23
  · exact skSeedAt_of_mem hm (fun r h => (hf r h).2.1) hF.sk
  · exact ccapAt_of_mem hm (fun r h => (hf r h).1) (fun r h => by have := (hf r h).2.2.1; omega)
      (fp_tabs hlo 5 le_rfl) hF.cc
  · have h := hF.rn
    unfold RnAt at h ⊢
    cases rNext with
    | none => rw [hr .x18 (by decide)]; exact h
    | some rs =>
      obtain ⟨hlen, h18, hne, hpal, hplo, hphi, hna⟩ := h
      exact ⟨hlen, by rw [hr .x18 (by decide)]; exact h18, hne, hpal, hplo, hphi,
        nodeArrayAt_of_mem hm hpal hplo hphi hlen (fun r h => (hf r h).2.2.2) hna⟩
  · have h := hF.tg
    unfold TgtAt at h ⊢
    cases T with
    | none => rw [hr .x19 (by decide)]; exact h
    | some tl =>
      obtain ⟨htl, h19, h20, hsb, d, hcw, hcap, hdig⟩ := h
      exact ⟨htl, by rw [hr .x19 (by decide)]; exact h19, by rw [hr .x20 (by decide)]; exact h20, hsb,
        d, hcw, hcap,
        digitsAt_of_mem hm (fun r h => (hf r h).1) (fun r h => by have := (hf r h).2.2.1; omega) hdig⟩

theorem Frame.tsb {sk : BitVec 128} {layer w1 : Nat} {rNext : Option (List Node)} {ptr : Word}
    {T : Option Nat} {cw : Option BgsDigits} {sb : Nat} {sp1 : Word} {s : MachineState}
    (hF : Frame sk layer w1 rNext ptr T cw sb sp1 s) {tl : Nat} (hT : T = some tl) :
    tl < 64 ∧ sb + 7 ≤ TOTAL_NODES := by
  have h := hF.tg
  subst hT
  obtain ⟨htl, _, _, hsb, _⟩ := h
  exact ⟨htl, hsb⟩

/-! ### Signature-region helpers -/

theorem srp_of_memEq {ranges : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside ranges s t) (hge : ∀ r ∈ ranges, 0x1000 ≤ r.1) (lo hi : Nat) :
    SigRegionPreserved lo hi s t :=
  SigRegionPreserved.of_memEqOutside hm hge

theorem srp_of_all {s t : MachineState} (hm : ∀ a, t.getMem a = s.getMem a) (lo hi : Nat) :
    SigRegionPreserved lo hi s t :=
  SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hm a) (by simp)

theorem srp_widen {lo₁ hi₁ lo₂ hi₂ : Nat} {s t : MachineState}
    (h : SigRegionPreserved lo₁ hi₁ s t) (h1 : lo₂ ≤ lo₁ ∨ hi₁ ≤ lo₁) (h2 : hi₁ ≤ hi₂ ∨ hi₁ ≤ lo₁) :
    SigRegionPreserved lo₂ hi₂ s t :=
  h.mono (fun x a b => ⟨by omega, by omega⟩)

theorem shz_sub {s : MachineState} {a b a' b' : Nat} (h : SigHiZero s a b) (h1 : a ≤ a') (h2 : b' ≤ b) :
    SigHiZero s a' b' := fun idx x y => h idx (by omega) (by omega)

theorem shz_move {lo hi a b : Nat} {s t : MachineState} (hp : SigRegionPreserved lo hi s t)
    (hb : b ≤ TOTAL_NODES) (hd : b ≤ lo ∨ hi ≤ a ∨ hi ≤ lo) (hz : SigHiZero s a b) : SigHiZero t a b :=
  hp.preserves_sigHiZero hb (fun idx h1 h2 => by omega) hz

theorem node_move {lo hi idx : Nat} {s t : MachineState} {nd : Node}
    (hp : SigRegionPreserved lo hi s t) (hidx : idx < TOTAL_NODES) (hout : idx < lo ∨ hi ≤ idx)
    (hnd : SigNodeAt s idx nd) : SigNodeAt t idx nd :=
  hp.preserves_sigNodeAt hidx hout hnd

/-! ============================================================================
    SECTION 2: Normalized Leaf and Merge Wrappers
    ============================================================================ -/

private theorem leafW (pos layer owner leaf sigBase : Nat)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) (sp1 : Word)
    (hl : layer < 16) (hlf : leaf < 64) (hsd : nodeHi sd = false)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hcc : CCapAt s) (hrn : RnAt rNext rNextPtr s) (htg : TgtAt targetLeaf cw sigBase s)
    (hz : ∀ tl, targetLeaf = some tl → tl = leaf → SigHiZero s (sigBase + 6) (sigBase + 7)) :
    SimRun signImage s (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) 215
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved BgsOwnerHelpers.bboLeafClob s t ∧
        MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1) s t ∧
        SigRegionPreserved (sigBase + 6) (sigBase + 7) s t ∧
        (targetLeaf ≠ some leaf → res.2 = none ∧ SigRegionPreserved sigBase sigBase s t) ∧
        (targetLeaf = some leaf → ∃ m, res.2 = some m ∧ SigNodeAt t (sigBase + 6) m) ∧
        cost.steps ≤ 215 ∧ cost.cycles ≤ 989 ∧ cost.blocks = 6 ∧ cost.calls = 6) := by
  have hL := BgsOwnerHelpers.bboLeafOne_spec pos layer owner leaf sigBase rNext rNextPtr targetLeaf cw
    sd sp1 hl hlf hsd hsp_al hsp_lo (by omega) s hpc hsp hs0 hs1 hs6 ha4 ha5 hcc
    (by unfold RnAt at hrn; cases rNext <;> exact hrn)
    (by
      unfold TgtAt at htg
      cases targetLeaf with
      | none => exact htg
      | some tl =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := htg
        exact ⟨h1, h2, h3, h4, hz tl rfl, h5⟩)
  refine hL.conseq le_rfl ?_
  rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, hsig, h9, h10, h11, h12⟩ _
  by_cases hT : targetLeaf = some leaf
  · rw [if_pos hT] at hsig
    obtain ⟨m, hm, hnode, hsr, hma⟩ := hsig
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hma, hsr, fun h => absurd hT h, fun _ => ⟨m, hm, hnode⟩,
      h9, h10, h11, h12⟩
  · rw [if_neg hT] at hsig
    obtain ⟨hn, hsr, hme⟩ := hsig
    exact ⟨h1, h2, h3, h4, h5, h6, h7,
      (MemAlignedEqOutside.of_memEqOutside hme).mono_ranges (fun r hr a ha => ha r (List.mem_cons_of_mem _ hr)),
      srp_widen hsr (Or.inr le_rfl) (Or.inr le_rfl), fun _ => ⟨hn, hsr⟩, fun h => absurd h hT,
      h9, h10, h11, h12⟩

private theorem mergeW (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (hcc : CCapAt s) (htg : TgtAt targetLeaf cw sigBase s)
    (hz : ∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) = base →
      SigHiZero s (sigBase + (5 - h)) (sigBase + (5 - h) + 1)) :
    SimRun signImage s (bgsMergeEdgeM pos layer owner h base targetLeaf cw left right svL svR)
      (BgsOwnerMerge.bboMergeMaxSteps h)
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 base ∧
        RegsPreserved BgsOwnerMerge.bboMergeClob s t ∧
        MemAlignedEqOutside ((0x0060, 0x0bf8) :: BgsOwnerMerge.bboMergeMem sp1 h) s t ∧
        SigRegionPreserved (sigBase + (5 - h)) (sigBase + (5 - h) + 1) s t ∧
        ((∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) ≠ base) →
          res.2 = [] ∧ SigRegionPreserved sigBase sigBase s t) ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) = base →
          ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
            SigNodeAt t (sigBase + (5 - h)) m) ∧
        cost.steps ≤ BgsOwnerMerge.bboMergeMaxSteps h ∧
        cost.cycles ≤ BgsOwnerMerge.bboMergeMaxCycles h ∧
        cost.blocks = BgsOwnerMerge.bboMergeQueries h ∧
        cost.calls = BgsOwnerMerge.bboMergeQueries h) := by
  have hmemA : ∀ {t : MachineState}, MemEqOutside (BgsOwnerMerge.bboMergeMem sp1 h) s t →
      MemAlignedEqOutside ((0x0060, 0x0bf8) :: BgsOwnerMerge.bboMergeMem sp1 h) s t := fun hme =>
    (MemAlignedEqOutside.of_memEqOutside hme).mono_ranges (fun r hr a ha => ha r (List.mem_cons_of_mem _ hr))
  unfold TgtAt at htg
  cases targetLeaf with
  | none =>
    refine (BgsOwnerMerge.bboMergeEdge_spec pos layer owner h base sigBase none cw left right svL svR sp1
      hl hh hbn hsp_al hsp_lo hsp_hi s hpc hsp hs0 hs1 hs8 hs9 ha4 ha5 ha6 htsk hcc htg).conseq le_rfl ?_
    rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, hsig, h9, h10, h11, h12⟩ _
    obtain ⟨hr0, hsr, hme⟩ := hsig
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hmemA hme, srp_widen hsr (Or.inr le_rfl) (Or.inr le_rfl),
      fun _ => ⟨hr0, hsr⟩, fun tl htl => absurd htl (by simp), h9, h10, h11, h12⟩
  | some tl =>
    obtain ⟨h1t, h2t, h3t, h4t, h5t⟩ := htg
    refine (BgsOwnerMerge.bboMergeEdge_spec pos layer owner h base sigBase (some tl) cw left right svL svR
      sp1 hl hh hbn hsp_al hsp_lo hsp_hi s hpc hsp hs0 hs1 hs8 hs9 ha4 ha5 ha6 htsk hcc
      ⟨h1t, h2t, h3t, h4t, hz tl rfl, h5t⟩).conseq le_rfl ?_
    rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, hsig, h9, h10, h11, h12⟩ _
    change (if tl / 2 ^ (h + 1) = base then _ else _) at hsig
    by_cases hin : tl / 2 ^ (h + 1) = base
    · rw [if_pos hin] at hsig
      obtain ⟨m, hm, hnode, hsr, hma⟩ := hsig
      refine ⟨h1, h2, h3, h4, h5, h6, h7, hma, hsr, fun hne => absurd hin (hne tl rfl), ?_,
        h9, h10, h11, h12⟩
      intro tl' htl' _
      cases htl'
      exact ⟨m, hm, hnode⟩
    · rw [if_neg hin] at hsig
      obtain ⟨hr0, hsr, hme⟩ := hsig
      refine ⟨h1, h2, h3, h4, h5, h6, h7, hmemA hme, srp_widen hsr (Or.inr le_rfl) (Or.inr le_rfl),
        fun _ => ⟨hr0, hsr⟩, ?_, h9, h10, h11, h12⟩
      intro tl' htl' hin'
      cases htl'
      exact absurd hin' hin

/-! ============================================================================
    SECTION 3: Subtree Specification and Height Induction
    ============================================================================ -/

/-- Signature effect of one subtree run. -/
def SubSig (targetLeaf : Option Nat) (sigBase k base : Nat) (s t : MachineState) (sv : List Node) : Prop :=
  SigRegionPreserved (sigBase + (5 - k)) (sigBase + 7) s t ∧
  ((∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ base) →
    sv = [] ∧ SigRegionPreserved sigBase sigBase s t) ∧
  (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = base →
    sv.length = k + 2 ∧ ∀ j, j < k + 2 → SigNodeAt t (sigBase + (5 - k) + j) (sv.getD j 0))

/-- Post-condition of one subtree run (`idx 10 → idx 111`). -/
def SubPost (targetLeaf : Option Nat) (sigBase : Nat) (sp1 : Word) (k base : Nat)
    (s t : MachineState) (res : Node × List Node) (cost : ExecCost) : Prop :=
  t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
  t.getReg .x14 = nodeLo0 res.1 ∧
  t.getReg .x15 = nodeLo1 res.1 ∧
  t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
  t.getReg .x22 = BitVec.ofNat 64 ((base + 1) * 2 ^ (k + 1) - 1) ∧
  t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
  t.getReg .x25 = BitVec.ofNat 64 base ∧
  RegsPreserved bboSubtreeClob s t ∧
  MemAlignedEqOutside (FP sp1 k) s t ∧
  SubSig targetLeaf sigBase k base s t res.2 ∧
  cost.steps ≤ bboSubtreeSteps k ∧
  cost.cycles ≤ bboSubtreeCycles k ∧
  cost.blocks = bboSubtreeQueries k ∧
  cost.calls = bboSubtreeQueries k

/-- Height-`k` subtree specification (all bases at once). -/
def SubSpecAt (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word) (k : Nat) : Prop :=
  ∀ base, base < 2 ^ (5 - k) → ∀ s : MachineState,
    s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) →
    Frame skSeed layer (bgsWord1 pos 0 owner) rNext rNextPtr targetLeaf cw sigBase sp1 s →
    s.getReg .x22 = BitVec.ofNat 64 (base * 2 ^ (k + 1)) →
    (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = base → SigHiZero s sigBase (sigBase + 7)) →
    SimRun signImage s (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)
      (bboSubtreeSteps k) (SubPost targetLeaf sigBase sp1 k base s)

private theorem rp_sub {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t)
    (hc : ∀ r ∈ c, r ∈ bboSubtreeClob) : RegsPreserved bboSubtreeClob s t := h.mono hc

private theorem rp_tr {s t u : MachineState} (h₁ : RegsPreserved bboSubtreeClob s t)
    (h₂ : RegsPreserved bboSubtreeClob t u) : RegsPreserved bboSubtreeClob s u :=
  h₁.trans h₂ (fun _ h => h) (fun _ h => h)

/-- Height `0` (one leaf pair `2*pair, 2*pair+1` and their merge). -/
private theorem bboPair_spec (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word)
    (hl : layer < 16) (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat)
    (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES) :
    SubSpecAt skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 0 := by
  intro pair hpair s hpc hF hs6 hhz
  have hp : pair < 32 := by simpa using hpair
  have hs6' : s.getReg .x22 = BitVec.ofNat 64 (2 * pair) := by rw [hs6]; congr 1; ring
  have hd2 : ∀ tl : Nat, tl / 2 ^ (0 + 1) = tl / 2 := fun _ => rfl
  have hmem := mem_bytes_val
  rw [bgsOwnerSubtreeM]
  refine SimRun.conseq (m₁ := 36 + (215 + ((11 + 6) + (215 + BgsOwnerMerge.bboMergeMaxSteps 0)))) ?_
    (by simp only [bboSubtreeSteps, bboMergeMaxSteps, BgsOwnerMerge.bboMergeMaxSteps]; omega)
    (fun _ _ _ h _ => h)
  refine simRun_bind' (bboEvenPrf_spec skSeed pos layer owner pair hl hp s hpc hF.r8 hF.r9 hs6' hF.sk) ?_
  intro s1 ans c1 hP1 _
  obtain ⟨h1pc, h1a4, h1a5, h1o0, h1o1, h1r, h1m, h1c⟩ := hP1
  have hr1 : RegsPreserved bboSubtreeClob s s1 := rp_sub h1r (by decide)
  have hm1 : MemAlignedEqOutside (FP sp1 0) s s1 :=
    memA_of_eq h1m (by simp [FP, bboSubtreeMem])
  have hsr1 : ∀ lo hi, SigRegionPreserved lo hi s s1 := srp_of_memEq h1m (by decide)
  have hF1 := hF.transport hsp_al hsp_lo hr1 (memA_sub hm1 (fp_mono (by omega)))
  -- even leaf `2 * pair`
  refine simRun_bind' (leafW pos layer owner (2 * pair) sigBase rNext rNextPtr targetLeaf cw
      (seedNode (ans.extractLsb' 0 128)) sp1 hl (by omega) (by simp [seedNode, nodeHi_mkNode])
      hsp_al hsp_lo hsp_hi s1 h1pc hF1.sp hF1.r8 hF1.r9 (by rw [h1r .x22 (by decide), hs6'])
      h1a4 h1a5 hF1.cc hF1.rn hF1.tg (fun tl hT heq => by
        have hsb := (hF.tsb hT).2
        exact shz_sub (shz_move (hsr1 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl))
          (hhz tl hT (by rw [hd2]; omega))) (by omega) le_rfl)) ?_
  intro s2 rL c2 hP2 _
  obtain ⟨lNd, lSv⟩ := rL
  obtain ⟨h2pc, h2a4, h2a5, h2a6, h2x24, h2x25, h2r, h2m, h2sr, h2nt, h2t, h2st, h2cy, h2bl, h2ca⟩ := hP2
  have h2x22 : s2.getReg .x22 = BitVec.ofNat 64 (2 * pair) := by
    rw [h2r .x22 (by decide), h1r .x22 (by decide), hs6']
  have h2x23 : s2.getReg .x23 = 64#64 := by rw [h2r .x23 (by decide)]; exact hF1.r23
  -- push `left` to `TSTACK[0]`, then odd seed
  obtain ⟨s3, hst3, h3pc, h3x22, h3tsk, h3r, h3m⟩ := bboPush_spec 0 (2 * pair) (2 * pair) lNd
    (by omega) (by omega) (by omega) (by omega) s2 h2pc h2x22 h2x23 h2x24 h2x25 h2a4 h2a5 h2a6
  rw [if_pos (by omega)] at h3pc
  have hodd_eg : ∀ off : Nat, off ≤ 8 →
      ∀ r ∈ (0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1, 0x2a00 + off < r.1 ∨ r.2 ≤ 0x2a00 + off := by
    intro off hoff r hr
    simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega
  have h3o0 : s3.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
    rw [h3m ADDR_ODD_SEED (by decide), h2m ADDR_ODD_SEED (by decide) (by
      have h := hodd_eg 0 (by omega)
      have ht : ADDR_ODD_SEED.toNat = 0x2a00 + 0 := rfl
      rw [ht]; exact h)]
    exact h1o0
  have h3o1 : s3.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
    rw [h3m (ADDR_ODD_SEED + 8#64) (by decide), h2m (ADDR_ODD_SEED + 8#64) (by decide) (by
      have h := hodd_eg 8 le_rfl
      have ht : (ADDR_ODD_SEED + 8#64).toNat = 0x2a00 + 8 := rfl
      rw [ht]; exact h)]
    exact h1o1
  obtain ⟨s4, hst4, h4pc, h4a4, h4a5, h4r, h4m⟩ :=
    bboOddSeed_spec pair (seedNode (ans.extractLsb' 128 128)) hp s3 h3pc h3x22 h3o0 h3o1
  refine simRun_steps_then' (hst3.trans hst4) ?_
  have hr4 : RegsPreserved bboSubtreeClob s s4 :=
    rp_tr (rp_tr (rp_tr hr1 (rp_sub h2r (by decide))) (rp_sub h3r (by decide))) (rp_sub h4r (by decide))
  have hm2 : MemAlignedEqOutside (FP sp1 0) s1 s2 := memA_sub h2m (by simp [FP, bboSubtreeMem, bgsEdgeGuardMem]; omega)
  have hm3 : MemAlignedEqOutside (FP sp1 0) s2 s3 := memA_of_eq h3m (by simp [FP, bboSubtreeMem])
  have hm4 : MemAlignedEqOutside (FP sp1 0) s3 s4 := MemAlignedEqOutside.of_all h4m
  have hm04 : MemAlignedEqOutside (FP sp1 0) s s4 := ((hm1.trans hm2).trans hm3).trans hm4
  have hF4 := hF.transport hsp_al hsp_lo hr4 (memA_sub hm04 (fp_mono (by omega)))
  have hsr23 : ∀ lo hi, SigRegionPreserved lo hi s2 s3 := srp_of_memEq h3m (by simp)
  have hsr34 : ∀ lo hi, SigRegionPreserved lo hi s3 s4 := srp_of_all h4m
  -- odd leaf `2 * pair + 1`
  refine simRun_bind' (leafW pos layer owner (2 * pair + 1) sigBase rNext rNextPtr targetLeaf cw
      (seedNode (ans.extractLsb' 128 128)) sp1 hl (by omega) (by simp [seedNode, nodeHi_mkNode])
      hsp_al hsp_lo hsp_hi s4 h4pc hF4.sp hF4.r8 hF4.r9 (by rw [h4r .x22 (by decide)]; exact h3x22)
      h4a4 h4a5 hF4.cc hF4.rn hF4.tg (fun tl hT heq => by
        have hsb := (hF.tsb hT).2
        have hne : targetLeaf ≠ some (2 * pair) := by rw [hT]; intro h; have := Option.some.inj h; omega
        have hz := hhz tl hT (by rw [hd2]; omega)
        have hz1 := shz_move (hsr1 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl)) hz
        have hz2 := shz_move (h2nt hne).2 (by omega) (Or.inr (Or.inr le_rfl)) hz1
        have hz3 := shz_move (hsr23 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl)) hz2
        have hz4 := shz_move (hsr34 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl)) hz3
        exact shz_sub hz4 (by omega) le_rfl)) ?_
  intro s5 rR c5 hP5 _
  obtain ⟨rNd, rSv⟩ := rR
  obtain ⟨h5pc, h5a4, h5a5, h5a6, h5x24, h5x25, h5r, h5m, h5sr, h5nt, h5t, h5st, h5cy, h5bl, h5ca⟩ := hP5
  have hr5 : RegsPreserved bboSubtreeClob s s5 := rp_tr hr4 (rp_sub h5r (by decide))
  have hm5 : MemAlignedEqOutside (FP sp1 0) s4 s5 := memA_sub h5m (by simp [FP, bboSubtreeMem, bgsEdgeGuardMem]; omega)
  have hm05 : MemAlignedEqOutside (FP sp1 0) s s5 := hm04.trans hm5
  have hF5 := hF.transport hsp_al hsp_lo hr5 (memA_sub hm05 (fp_mono (by omega)))
  have htsk5 : TStackSlot s5 0 lNd :=
    tstackSlot_of_mem h5m (by omega) (by
      intro r hr
      simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega)
      (tstackSlot_of_all h4m h3tsk)
  -- merge at height 0
  refine (mergeW pos layer owner 0 pair sigBase targetLeaf cw lNd rNd _ _ sp1 hl (by omega) (by omega)
    hsp_al hsp_lo hsp_hi s5 h5pc hF5.sp hF5.r8 hF5.r9 h5x24 h5x25 h5a4 h5a5 h5a6 htsk5 hF5.cc hF5.tg
    (fun tl hT hin => by
      have hsb := (hF.tsb hT).2
      have hz := hhz tl hT hin
      have hz1 := shz_move (hsr1 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl)) hz
      have hz2 := shz_move h2sr (by omega) (by omega)
        (shz_sub hz1 (a' := sigBase + (5 - 0)) (b' := sigBase + (5 - 0) + 1) (by omega) (by omega))
      have hz3 := shz_move (hsr23 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl)) hz2
      have hz4 := shz_move (hsr34 sigBase sigBase) (by omega) (Or.inr (Or.inr le_rfl)) hz3
      exact shz_move h5sr (by omega) (by omega) hz4)).conseq le_rfl ?_
  intro t res c6 hP6 _
  obtain ⟨h6pc, h6a4, h6a5, h6a6, h6x24, h6x25, h6r, h6m, h6sr, h6nt, h6t, h6st, h6cy, h6bl, h6ca⟩ := hP6
  have hsr56 := h6sr
  unfold SubPost SubSig
  refine ⟨h6pc, h6a4, h6a5, h6a6, ?_, h6x24, h6x25, rp_tr hr5 (rp_sub h6r (by decide)),
    hm05.trans (memA_sub h6m (by simp [FP, bboSubtreeMem, BgsOwnerMerge.bboMergeMem]; omega)), ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [h6r .x22 (by decide), h5r .x22 (by decide), h4r .x22 (by decide), h3x22]
    congr 1; simp; omega
  · -- uniform signature window `[sigBase + 5, sigBase + 7)`
    have e1 := srp_widen (hsr1 (sigBase + (5 - 0)) (sigBase + 7)) (Or.inl le_rfl) (Or.inl le_rfl)
    have e2 := srp_widen h2sr (lo₂ := sigBase + (5 - 0)) (hi₂ := sigBase + 7) (Or.inl (by omega)) (Or.inl le_rfl)
    have e3 := hsr23 (sigBase + (5 - 0)) (sigBase + 7)
    have e4 := hsr34 (sigBase + (5 - 0)) (sigBase + 7)
    have e5 := srp_widen h5sr (lo₂ := sigBase + (5 - 0)) (hi₂ := sigBase + 7) (Or.inl (by omega)) (Or.inl le_rfl)
    have e6 := srp_widen h6sr (lo₂ := sigBase + (5 - 0)) (hi₂ := sigBase + 7) (Or.inl le_rfl) (Or.inl (by omega))
    exact ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6
  · intro hnot
    have hn0 : targetLeaf ≠ some (2 * pair) := fun h => hnot _ h (by rw [hd2]; omega)
    have hn1 : targetLeaf ≠ some (2 * pair + 1) := fun h => hnot _ h (by rw [hd2]; omega)
    obtain ⟨hres, hs6t⟩ := h6nt hnot
    refine ⟨hres, ?_⟩
    exact ((((hsr1 sigBase sigBase).trans (h2nt hn0).2).trans (hsr23 sigBase sigBase)).trans
      (hsr34 sigBase sigBase) |>.trans (h5nt hn1).2).trans hs6t
  · intro tl hT hin
    have hsb := (hF.tsb hT).2
    obtain ⟨m, hm, hnode⟩ := h6t tl hT hin
    rw [hm]
    have hcase : tl = 2 * pair ∨ tl = 2 * pair + 1 := by rw [hd2] at hin; omega
    rcases hcase with htl | htl
    · obtain ⟨m0, hm0, hnode0⟩ := h2t (by rw [hT, htl])
      have hn1 : targetLeaf ≠ some (2 * pair + 1) := by rw [hT, htl]; intro h; have := Option.some.inj h; omega
      subst hm0
      rw [if_pos (by simp [htl])]
      refine ⟨rfl, ?_⟩
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using hnode
      · have n3 := node_move (hsr23 0 0) (by omega) (Or.inr (Nat.zero_le _)) hnode0
        have n4 := node_move (hsr34 0 0) (by omega) (Or.inr (Nat.zero_le _)) n3
        have n5 := node_move (h5nt hn1).2 (by omega) (by omega) n4
        have n6 := node_move h6sr (by omega) (Or.inr (by omega)) n5
        simpa [show sigBase + (5 - 0) + 1 = sigBase + 6 by omega] using n6
    · have hn0 : targetLeaf ≠ some (2 * pair) := by rw [hT, htl]; intro h; have := Option.some.inj h; omega
      obtain ⟨m0, hm0, hnode0⟩ := h5t (by rw [hT, htl])
      have hl0 := (h2nt hn0).1
      subst hm0 hl0
      rw [if_neg (by simp [htl])]
      refine ⟨rfl, ?_⟩
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using hnode
      · have n6 := node_move h6sr (by omega) (Or.inr (by omega)) hnode0
        simpa [show sigBase + (5 - 0) + 1 = sigBase + 6 by omega] using n6
  · subst h1c
    simp only [ExecCost.add, bboSubtreeSteps, bboMergeMaxSteps, BgsOwnerMerge.bboMergeMaxSteps] at h6st ⊢
    omega
  · subst h1c
    simp only [ExecCost.add, bboSubtreeCycles, bboMergeMaxCycles, BgsOwnerMerge.bboMergeMaxCycles] at h6cy ⊢
    omega
  · subst h1c
    simp only [ExecCost.add, bboSubtreeQueries, bboMergeQueries, BgsOwnerMerge.bboMergeQueries] at h6bl ⊢
    omega
  · subst h1c
    simp only [ExecCost.add, bboSubtreeQueries, bboMergeQueries, BgsOwnerMerge.bboMergeQueries] at h6ca ⊢
    omega


private theorem mergeMem_sub_fp {sp1 : Word} {h : Nat} :
    ∀ x ∈ (0x0060, 0x0bf8) :: BgsOwnerMerge.bboMergeMem sp1 h, ∃ y ∈ FP sp1 h, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [BgsOwnerMerge.bboMergeMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x0060, 0x0bf8), by simp [FP], le_rfl, le_rfl⟩
  · exact ⟨(0x1000, 0x1040), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1600, 0x1600 + 32 * (h + 1)), by simp [FP, bboSubtreeMem], by dsimp only; omega,
      by dsimp only; omega⟩
  · exact ⟨(sp1.toNat - 48, sp1.toNat), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩
  · exact ⟨(sp1.toNat + 56, sp1.toNat + 80), by simp [FP, bboSubtreeMem], le_rfl, le_rfl⟩

private theorem reg_frame (r : Reg) (hr : r ∉ bgsBuildOwnerClob)
    (hx : r ∉ [Reg.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27]) :
    r ∉ [Reg.x5, .x6, .x22] ∧ r ∉ bboSubtreeClob ∧ r ∉ [Reg.x2, .x22, .x23] := by
  revert hr hx
  cases r <;> decide

/-- Height `k + 1`: left subtree, push to `TSTACK[k+1]`, right subtree, merge. -/
private theorem bboSucc_spec (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word)
    (hl : layer < 16) (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat)
    (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES) (k : Nat) (hk : k + 1 ≤ 5)
    (ih : SubSpecAt skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 k) :
    SubSpecAt skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 (k + 1) := by
  intro b hb s hpc hF hs6 hhz
  have hmem := mem_bytes_val
  have hPpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
  have hB2 : 2 ^ (5 - k) = 2 * 2 ^ (5 - (k + 1)) := by
    rw [show 5 - k = 5 - (k + 1) + 1 by omega, pow_succ]; ring
  have hB16 : 2 ^ (5 - (k + 1)) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h16 : (2 : Nat) ^ 4 = 16 := rfl
  have hBP : (b + 1) * 2 ^ (k + 1 + 1) ≤ 64 := by
    calc (b + 1) * 2 ^ (k + 1 + 1) ≤ 2 ^ (5 - (k + 1)) * 2 ^ (k + 1 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 64 := by rw [← pow_add, show 5 - (k + 1) + (k + 1 + 1) = 6 by omega]; rfl
  have hsplit : (b + 1) * 2 ^ (k + 1 + 1) = (2 * b + 1) * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
  have hC : 2 ^ (k + 1) ≤ (2 * b + 1) * 2 ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hxL : b * 2 ^ (k + 1 + 1) = 2 * b * 2 ^ (k + 1) := by ring
  have hxF : (2 * b + 1 + 1) * 2 ^ (k + 1) = (b + 1) * 2 ^ (k + 1 + 1) := by ring
  have hdiv : ∀ tl : Nat, tl / 2 ^ (k + 1 + 1) = tl / 2 ^ (k + 1) / 2 := fun tl => by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have htot : ∀ tl, targetLeaf = some tl → sigBase + 7 ≤ TOTAL_NODES := fun tl hT => (hF.tsb hT).2
  rw [bgsOwnerSubtreeM]
  refine SimRun.conseq
    (m₁ := bboSubtreeSteps k + (11 + (bboSubtreeSteps k + BgsOwnerMerge.bboMergeMaxSteps (k + 1)))) ?_
    (by simp only [bboSubtreeSteps, bboMergeMaxSteps, BgsOwnerMerge.bboMergeMaxSteps]; omega)
    (fun _ _ _ h _ => h)
  -- left subtree `2 * b`
  refine simRun_bind' (ih (2 * b) (by omega) s hpc hF (by rw [hs6, hxL])
    (fun tl hT hin => hhz tl hT (by rw [hdiv]; omega))) ?_
  intro s1 rL c1 hP1 _
  obtain ⟨lNd, svL⟩ := rL
  obtain ⟨h1pc, h1a4, h1a5, h1a6, h1x22, h1x24, h1x25, h1r, h1m, h1sig, h1st, h1cy, h1bl, h1ca⟩ := hP1
  obtain ⟨h1sr, h1nt, h1t⟩ := h1sig
  have hF1 := hF.transport hsp_al hsp_lo h1r (memA_sub h1m (fp_mono (by omega)))
  have hlf : (2 * b + 1) * 2 ^ (k + 1) - 1 < 64 := by omega
  have hlf1 : (2 * b + 1) * 2 ^ (k + 1) - 1 + 1 = (2 * b + 1) * 2 ^ (k + 1) := by omega
  -- push the left root to `TSTACK[k+1]`
  obtain ⟨s2, hst2, h2pc, h2x22, h2tsk, h2r, h2m⟩ :=
    bboPush_spec (k + 1) ((2 * b + 1) * 2 ^ (k + 1) - 1) (2 * b) lNd
      (by omega) hlf (by omega) (by omega) s1 h1pc h1x22 hF1.r23 h1x24 h1x25 h1a4 h1a5 h1a6
  rw [if_pos (by omega)] at h2pc
  rw [hlf1] at h2x22
  refine simRun_steps_then' hst2 ?_
  have hr2 : RegsPreserved bboSubtreeClob s s2 := rp_tr h1r (rp_sub h2r (by decide))
  have hm12 : MemAlignedEqOutside (FP sp1 (k + 1)) s1 s2 :=
    memA_of_eq h2m (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨(0x1600, 0x1600 + 32 * (k + 1 + 1)), by simp [FP, bboSubtreeMem], by dsimp only; omega,
        by dsimp only; omega⟩)
  have hm02 : MemAlignedEqOutside (FP sp1 (k + 1)) s s2 := (memA_sub h1m (fp_mono (by omega))).trans hm12
  have hF2 := hF.transport hsp_al hsp_lo hr2 (memA_sub hm02 (fp_mono hk))
  have hsr12 : ∀ lo hi, SigRegionPreserved lo hi s1 s2 :=
    srp_of_memEq h2m (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; dsimp only; omega)
  -- right subtree `2 * b + 1`
  refine simRun_bind' (ih (2 * b + 1) (by omega) s2 h2pc hF2 h2x22 (fun tl hT hin => by
      have hsb := htot tl hT
      have hz := hhz tl hT (by rw [hdiv]; omega)
      have hz1 := shz_move (h1nt (fun tl' hT' h' => by
        rw [hT] at hT'; have := Option.some.inj hT'; subst this; omega)).2 (by omega) (by omega) hz
      exact shz_move (hsr12 sigBase sigBase) (by omega) (by omega) hz1)) ?_
  intro s3 rR c3 hP3 _
  obtain ⟨rNd, svR⟩ := rR
  obtain ⟨h3pc, h3a4, h3a5, h3a6, h3x22, h3x24, h3x25, h3r, h3m, h3sig, h3st, h3cy, h3bl, h3ca⟩ := hP3
  obtain ⟨h3sr, h3nt, h3t⟩ := h3sig
  have hr3 : RegsPreserved bboSubtreeClob s s3 := rp_tr hr2 h3r
  have hm03 : MemAlignedEqOutside (FP sp1 (k + 1)) s s3 := hm02.trans (memA_sub h3m (fp_mono (by omega)))
  have hF3 := hF.transport hsp_al hsp_lo hr3 (memA_sub hm03 (fp_mono hk))
  have htsk3 : TStackSlot s3 (k + 1) lNd :=
    tstackSlot_of_mem h3m (by omega) (fp_tstack_disj hsp_lo le_rfl (by omega)) h2tsk
  -- merge at height `k + 1`
  refine (mergeW pos layer owner (k + 1) b sigBase targetLeaf cw lNd rNd svL svR sp1 hl hk (by omega)
    hsp_al hsp_lo hsp_hi s3 h3pc hF3.sp hF3.r8 hF3.r9 h3x24 h3x25 h3a4 h3a5 h3a6 htsk3 hF3.cc hF3.tg
    (fun tl hT hin => by
      have hsb := htot tl hT
      have hz := shz_sub (hhz tl hT hin) (a' := sigBase + (5 - (k + 1)))
        (b' := sigBase + (5 - (k + 1)) + 1) (by omega) (by omega)
      have hz1 := shz_move h1sr (by omega) (by omega) hz
      have hz2 := shz_move (hsr12 sigBase sigBase) (by omega) (by omega) hz1
      exact shz_move h3sr (by omega) (by omega) hz2)).conseq le_rfl ?_
  intro t res c4 hP4 _
  obtain ⟨h4pc, h4a4, h4a5, h4a6, h4x24, h4x25, h4r, h4m, h4sr, h4nt, h4t, h4st, h4cy, h4bl, h4ca⟩ := hP4
  unfold SubPost SubSig
  refine ⟨h4pc, h4a4, h4a5, h4a6, ?_, h4x24, h4x25, rp_tr hr3 (rp_sub h4r (by decide)),
    hm03.trans (memA_sub h4m mergeMem_sub_fp), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [h4r .x22 (by decide), h3x22, hxF]
  · have e1 := srp_widen h1sr (lo₂ := sigBase + (5 - (k + 1))) (hi₂ := sigBase + 7)
      (Or.inl (by omega)) (Or.inl le_rfl)
    have e2 := hsr12 (sigBase + (5 - (k + 1))) (sigBase + 7)
    have e3 := srp_widen h3sr (lo₂ := sigBase + (5 - (k + 1))) (hi₂ := sigBase + 7)
      (Or.inl (by omega)) (Or.inl le_rfl)
    have e4 := srp_widen h4sr (lo₂ := sigBase + (5 - (k + 1))) (hi₂ := sigBase + 7)
      (Or.inl le_rfl) (Or.inl (by omega))
    exact ((e1.trans e2).trans e3).trans e4
  · intro hnot
    have hL : ∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ 2 * b :=
      fun tl hT h => hnot tl hT (by rw [hdiv]; omega)
    have hR : ∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ 2 * b + 1 :=
      fun tl hT h => hnot tl hT (by rw [hdiv]; omega)
    obtain ⟨hres, hs4⟩ := h4nt hnot
    exact ⟨hres, ((((h1nt hL).2.trans (hsr12 sigBase sigBase)).trans (h3nt hR).2).trans hs4)⟩
  · intro tl hT hin
    have hsb := htot tl hT
    obtain ⟨m, hm, hnode⟩ := h4t tl hT hin
    rw [hm]
    by_cases hlft : tl / 2 ^ (k + 1) = 2 * b
    · rw [if_pos hlft]
      obtain ⟨hlen, hnodes⟩ := h1t tl hT hlft
      have hR : ∀ tl', targetLeaf = some tl' → tl' / 2 ^ (k + 1) ≠ 2 * b + 1 := by
        intro tl' hT' h
        rw [hT] at hT'; have := Option.some.inj hT'; subst this; omega
      have hsR := (h3nt hR).2
      refine ⟨by simp only [List.length_cons, hlen], ?_⟩
      intro j hj
      rcases j with _ | j
      · simpa using hnode
      · rw [List.getD_cons_succ, show sigBase + (5 - (k + 1)) + (j + 1) = sigBase + (5 - k) + j by omega]
        have n1 := hnodes j (by omega)
        have n2 := node_move (hsr12 0 0) (by omega) (Or.inr (Nat.zero_le _)) n1
        have n3 := node_move hsR (by omega) (by omega) n2
        exact node_move h4sr (by omega) (Or.inr (by omega)) n3
    · rw [if_neg hlft]
      have hrt : tl / 2 ^ (k + 1) = 2 * b + 1 := by rw [hdiv] at hin; omega
      obtain ⟨hlen, hnodes⟩ := h3t tl hT hrt
      refine ⟨by simp only [List.length_cons, hlen], ?_⟩
      intro j hj
      rcases j with _ | j
      · simpa using hnode
      · rw [List.getD_cons_succ, show sigBase + (5 - (k + 1)) + (j + 1) = sigBase + (5 - k) + j by omega]
        exact node_move h4sr (by omega) (Or.inr (by omega)) (hnodes j (by omega))
  · simp only [ExecCost.add, bboSubtreeSteps, bboMergeMaxSteps, BgsOwnerMerge.bboMergeMaxSteps] at h4st ⊢
    omega
  · simp only [ExecCost.add, bboSubtreeCycles, bboMergeMaxCycles, BgsOwnerMerge.bboMergeMaxCycles] at h4cy ⊢
    omega
  · simp only [ExecCost.add, bboSubtreeQueries, bboMergeQueries, BgsOwnerMerge.bboMergeQueries] at h4bl ⊢
    omega
  · simp only [ExecCost.add, bboSubtreeQueries, bboMergeQueries, BgsOwnerMerge.bboMergeQueries] at h4ca ⊢
    omega

private theorem bboSubtree_spec (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word)
    (hl : layer < 16) (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat)
    (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES) :
    ∀ k, k ≤ 5 → SubSpecAt skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact bboPair_spec skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 hl hsp_al hsp_lo hsp_hi
  | succ k ih =>
    intro hk
    exact bboSucc_spec skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 hl hsp_al hsp_lo
      hsp_hi k hk (ih (by omega))

/-! ============================================================================
    SECTION 4: Top-Level `bgsBuildOwner_spec`
    ============================================================================ -/

/-- `bgs_build_owner` (`SG_PC_bgs_build_owner`, 241 insns of `signImage`) lockstep-simulates
    `Scheme.bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw`: returns the owner root in
    `(a4, a5, a6)`, preserves all non-clobbered registers and all aligned memory outside the
    signature area / scratch / its stack frame, and (when `targetLeaf = some tl`) writes the 7 saved
    signature nodes at `sigBase .. sigBase + 6` while preserving every other signature node/hi-bit. -/
theorem bgsBuildOwner_spec
    (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
    (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (rNextPtr : Word) (s : MachineState)
    (hl : layer < 16)
    (hrn : ∀ rs, rNext = some rs → rs.length = 64 ∧ NodeArrayAt s rNextPtr rs ∧
      (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR))
    (hrn0 : rNext = none → rNextPtr = 0#64)
    (htgt : ∀ tl, targetLeaf = some tl → tl < 64 ∧ sigBase + 7 ≤ TOTAL_NODES ∧
      (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
        ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
      SigHiZero s sigBase (sigBase + 7))
    (hpc : s.pc = SG_PC_bgs_build_owner)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3080 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs2 : s.getReg .x18 = rNextPtr)
    (hs3 : s.getReg .x19 = (match (generalizing := false) targetLeaf with
      | none => 0xffffffffffffffff#64
      | some tl => BitVec.ofNat 64 tl))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 sigBase)
    (hsk : SkSeedAt s skSeed)
    (hccap : CCapAt s) :
    SimRun signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)
      bgsBuildOwnerMaxSteps
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsBuildOwnerClob s t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem (s.getReg .x2)) s t ∧
        (targetLeaf = none → SigRegionPreserved 0 0 s t) ∧
        (∀ tl, targetLeaf = some tl →
          res.2.length = 7 ∧
          SigRegionPreserved sigBase (sigBase + 7) s t ∧
          SavedNodesAt t sigBase res.2) ∧
        cost.steps ≤ bgsBuildOwnerMaxSteps ∧
        cost.cycles ≤ bgsBuildOwnerMaxCycles) := by
  have hmem := mem_bytes_val
  have hsp1n : (s.getReg .x2 + 0xffffffffffffffb0#64).toNat = (s.getReg .x2).toNat - 80 :=
    bv_add_neg80_toNat (by omega)
  obtain ⟨s0, hst0, h0pc, h0sp, h0x22, h0x23, hv0, hv1, hv2, hv3, hv4, hv5, hv6, h0r, h0m⟩ :=
    bboPrologue_spec s hpc hsp_al hsp_lo hsp_hi
  generalize hsp1 : s.getReg .x2 + 0xffffffffffffffb0#64 = sp1 at h0sp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hsp1n
  have hsp1_al : sp1.toNat % 8 = 0 := by omega
  have hsp1_lo : 0x3030 ≤ sp1.toNat := by omega
  have hsp1_hi : sp1.toNat + 80 ≤ MEMORY_BYTES := by omega
  have h0mA := MemAlignedEqOutside.of_memEqOutside h0m
  have hal0 : ∀ r ∈ [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)], r.1 % 8 = 0 ∧ r.2 % 8 = 0 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; dsimp only; omega
  have hd0 : ∀ r ∈ [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)], 0x3000 ≤ r.1 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; dsimp only; omega
  have hsr0 : ∀ lo hi, SigRegionPreserved lo hi s s0 :=
    srp_of_memEq h0m (fun r h => by have := hd0 r h; omega)
  have hF0 : Frame skSeed layer (bgsWord1 pos 0 owner) rNext rNextPtr targetLeaf cw sigBase sp1 s0 := by
    refine ⟨h0sp, by rw [h0r .x8 (by decide), hs0], by rw [h0r .x9 (by decide), hs1], h0x23,
      skSeedAt_of_mem h0mA (fun r h => by have := hd0 r h; omega) hsk,
      ccapAt_of_mem h0mA hal0 (fun r h => by have := hd0 r h; omega) (fun r h => by have := hd0 r h; omega) hccap, ?_, ?_⟩
    · unfold RnAt
      cases rNext with
      | none => rw [h0r .x18 (by decide), hs2, hrn0 rfl]
      | some rs =>
        obtain ⟨hlen, hna, hptr⟩ := hrn rs rfl
        have hp : rNextPtr.toNat % 8 = 0 ∧ 0x1800 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 2048 ≤ 0x2800 ∧
            rNextPtr ≠ 0#64 := by
          rcases hptr with rfl | rfl <;> decide
        exact ⟨hlen, by rw [h0r .x18 (by decide), hs2], hp.2.2.2, hp.1, hp.2.1, hp.2.2.1,
          nodeArrayAt_of_mem h0mA hp.1 hp.2.1 hp.2.2.1 hlen (fun r h => by have := hd0 r h; omega) hna⟩
    · unfold TgtAt
      cases targetLeaf with
      | none => rw [h0r .x19 (by decide)]; exact hs3
      | some tl =>
        obtain ⟨htl, hsb, ⟨d, hcw, hcap, hdig⟩, _⟩ := htgt tl rfl
        refine ⟨htl, by rw [h0r .x19 (by decide)]; exact hs3, by rw [h0r .x20 (by decide)]; exact hs4,
          hsb, d, hcw, hcap, digitsAt_of_mem h0mA hal0 (fun r h => by have := hd0 r h; omega) ?_⟩
        intro j hj
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (d ⟨j, hj⟩).isLt; omega)]
        exact hdig ⟨j, hj⟩
  have hx22 : s0.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ (5 + 1)) := by rw [h0x22]; rfl
  have hhz0 : ∀ tl, targetLeaf = some tl → tl / 2 ^ (5 + 1) = 0 → SigHiZero s0 sigBase (sigBase + 7) :=
    fun tl hT _ => shz_move (hsr0 sigBase sigBase) (htgt tl hT).2.1 (by omega) (htgt tl hT).2.2.2
  have hSub := bboSubtree_spec skSeed pos layer owner sigBase rNext rNextPtr targetLeaf cw sp1 hl
    hsp1_al hsp1_lo hsp1_hi 5 le_rfl 0 (by decide) s0 h0pc hF0 hx22 hhz0
  unfold bgsOwnerTreeM
  refine SimRun.conseq (m₁ := 10 + (bboSubtreeSteps 5 + (11 + 9))) ?_
    (by unfold bgsBuildOwnerMaxSteps; omega) (fun _ _ _ h _ => h)
  refine simRun_steps_then' hst0 (simRun_then_exists' (cyc := 11 + 9) hSub ?_)
  intro u res c hP _
  obtain ⟨hupc, hu14, hu15, hu16, hux22, hux24, hux25, hur, hum, husig, hust, hucy, hubl, huca⟩ := hP
  obtain ⟨husr, hunt, hut⟩ := husig
  have hFu := hF0.transport hsp1_al hsp1_lo hur hum
  obtain ⟨w, hstw, hwpc, hwx22, hwtsk, hwr, hwm⟩ := bboPush_spec 6 63 0 res.1
    (by omega) (by omega) (by omega) (by omega) u hupc (by rw [hux22]; rfl) hFu.r23
    (by rw [hux24]) hux25 hu14 hu15 hu16
  rw [if_neg (by omega)] at hwpc
  obtain ⟨t, hstt, htpc, htx1, htx2, htx22, htx23, htx24, htx25, htx26, htx27, htr, htm⟩ :=
    bboEpi_spec (s.getReg .x2) hsp_al hsp_lo hsp_hi w hwpc
      (by rw [hsp1, hwr .x2 (by decide)]; exact hFu.sp)
  rw [hsp1] at htpc htx1 htx22 htx23 htx24 htx25 htx26 htx27
  have hsave : ∀ a : Word, a.toNat % 8 = 0 → sp1.toNat ≤ a.toNat → a.toNat < sp1.toNat + 56 →
      w.getMem a = s0.getMem a := by
    intro a hal hlo hhi
    rw [hwm a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; dsimp only; omega), hum a hal (fun r hr => by
      simp only [FP, bboSubtreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega)]
  have hslot : ∀ off : Nat, off ≤ 48 → off % 8 = 0 →
      w.getMem (sp1 + BitVec.ofNat 64 off) = s0.getMem (sp1 + BitVec.ofNat 64 off) := by
    intro off h1 h2
    have e : (sp1 + BitVec.ofNat 64 off).toNat = sp1.toNat + off := bv_add_small_toNat (by omega)
    exact hsave _ (by omega) (by omega) (by omega)
  have hs0w : w.getMem sp1 = s0.getMem sp1 := hsave sp1 hsp1_al le_rfl (by omega)
  have hsrw : ∀ lo hi, SigRegionPreserved lo hi u w :=
    srp_of_memEq hwm (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; dsimp only; omega)
  have hsrt : ∀ lo hi, SigRegionPreserved lo hi w t := srp_of_all htm
  refine ⟨t, Steps.of_eq (hstw.trans hstt) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htpc, hs0w, hv0]
  · rw [htr .x14 (by decide), hwr .x14 (by decide)]; exact hu14
  · rw [htr .x15 (by decide), hwr .x15 (by decide)]; exact hu15
  · rw [htr .x16 (by decide), hwr .x16 (by decide)]; exact hu16
  · intro r hr
    by_cases hx : r ∈ [Reg.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [htx1, hs0w, hv0]
      · exact htx2
      · rw [htx22, hslot 8 (by omega) rfl, hv1]
      · rw [htx23, hslot 16 (by omega) rfl, hv2]
      · rw [htx24, hslot 24 (by omega) rfl, hv3]
      · rw [htx25, hslot 32 (by omega) rfl, hv4]
      · rw [htx26, hslot 40 (by omega) rfl, hv5]
      · rw [htx27, hslot 48 (by omega) rfl, hv6]
    · obtain ⟨n1, n2, n3⟩ := reg_frame r hr hx
      rw [htr r hx, hwr r n1, hur r n2, h0r r n3]
  · have m0 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem (s.getReg .x2)) s s0 :=
      memA_sub h0mA (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem]; omega)
    have m1 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem (s.getReg .x2)) s0 u :=
      memA_sub hum (by simp [FP, bboSubtreeMem, bgsBuildOwnerMem, bgsBuildOwnerScratchMem]; omega)
    have m2 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem (s.getReg .x2)) u w :=
      memA_of_eq hwm (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem])
    exact ((m0.trans m1).trans m2).trans (MemAlignedEqOutside.of_all htm)
  · intro hT
    have hb := (hunt (fun tl h => by rw [hT] at h; cases h)).2
    exact (((hsr0 0 0).trans (srp_widen hb (Or.inr le_rfl) (Or.inr le_rfl))).trans (hsrw 0 0)).trans
      (hsrt 0 0)
  · intro tl hT
    have htl := (htgt tl hT).1
    have hsb := (htgt tl hT).2.1
    obtain ⟨hlen, hnodes⟩ := hut tl hT (Nat.div_eq_of_lt (lt_of_lt_of_le htl (by norm_num)))
    refine ⟨hlen, ?_, ?_⟩
    · exact (((hsr0 _ _).trans (srp_widen husr (Or.inl (by omega)) (Or.inl le_rfl))).trans
        (hsrw _ _)).trans (hsrt _ _)
    · unfold SavedNodesAt
      intro j hj
      have n := hnodes j (by omega)
      rw [show sigBase + (5 - 5) + j = sigBase + j by omega] at n
      exact node_move (hsrt 0 0) (by omega) (Or.inr (Nat.zero_le _))
        (node_move (hsrw 0 0) (by omega) (Or.inr (Nat.zero_le _)) n)
  · simp only [ExecCost.add]; unfold bgsBuildOwnerMaxSteps; omega
  · simp only [ExecCost.add]; unfold bgsBuildOwnerMaxCycles; omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwner
