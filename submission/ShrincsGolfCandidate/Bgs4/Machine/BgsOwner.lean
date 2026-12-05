import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge

/-!
# `S = 2,899 B` verification of `bgs_build_owner` (`signImage`)

Exports `bgsBuildOwner_spec`: from `SG_PC_bgs_build_owner = 0x1d3c` the 231-instruction `bgs_build_owner`
lockstep-simulates `Scheme.bgsOwnerTreeM` (D180 caps `[3,4,5,6,7,7,8]`, bottom-leaf = guard-top on layer 7) and
returns `merkleNodeOf root` (the raw `res.1` is the owner-tree answer) in `a4..a6`. With `targetLeaf = some tl`
the 7 saved guard nodes land in `NARR` in wire order: depth `d < 6` at `narrEdge layer d = 13 + 6·layer + d`, the
leaf guard (`d = 6`) at `NARR[layer]` (`ownerSlot layer d`). Every other `NARR` slot and every dword outside
`ownerNarr layer ++ bgsBuildOwnerMem sp` is kept.

Proof: the iterative post-order loop is matched against the recursive `Scheme.bgsOwnerSubtreeM` by height
induction (`bboPair_spec` for `k = 0`, `bboSucc_spec` for `k + 1`). Leaves come from
`BgsOwnerHelpers.bboLeafOne_spec` (a `Node`: `chainNodeOf` of the leaf combine, or the guard top on the bottom
layer), merges from `BgsOwnerMerge.bboMergeEdge_spec`. The exact query count of a height-`k` subtree is
`bboSubtreeQueries (leafHashBlocks rNext) k` (`1501` / bottom layer `1437` for the full owner).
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
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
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

/-- `s2` / `rNext` frame: `s2 = 0` for the top layer, else the 64 next-layer roots (as `merkleNodeOf`). -/
def RnAt (rNext : Option (List (BitVec 256))) (ptr : Word) (s : MachineState) : Prop :=
  match rNext with
  | none => s.getReg .x18 = 0#64
  | some rs =>
      rs.length = 64 ∧ s.getReg .x18 = ptr ∧ ptr ≠ 0#64 ∧
      ptr.toNat % 8 = 0 ∧ 0x1800 ≤ ptr.toNat ∧ ptr.toNat + 2048 ≤ 0x2800 ∧ RootArrayAt s ptr rs

/-- `s3` + digits frame for the (optional) target leaf. -/
def TgtAt (targetLeaf : Option Nat) (cw : Option BgsDigits) (s : MachineState) : Prop :=
  match targetLeaf with
  | none => s.getReg .x19 = 0xffffffffffffffff#64
  | some tl =>
      tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧
      ∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d

/-- Loop-invariant frame of `bgs_build_owner` (everything a subtree run never changes). -/
structure Frame (skSeed : BitVec 128) (layer w1 : Nat) (rNext : Option (List (BitVec 256))) (ptr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word) (s : MachineState) : Prop where
  sp : s.getReg .x2 = sp1
  r8 : s.getReg .x8 = BitVec.ofNat 64 layer
  r9 : s.getReg .x9 = BitVec.ofNat 64 w1
  r20 : s.getReg .x20 = BitVec.ofNat 64 (narrEdge layer 0)
  r23 : s.getReg .x23 = 64#64
  sk : SkSeedAt s skSeed
  cc : CCapAt s
  rn : RnAt rNext ptr s
  tg : TgtAt targetLeaf cw s

/-- Subtree memory footprint including the open owner's `NARR` slots. -/
def FPN (layer : Nat) (sp1 : Word) (k : Nat) : List (Nat × Nat) := ownerNarr layer ++ bboSubtreeMem sp1 k

/-- `∀ r ∈ L, …` range bookkeeping: unfold footprints into a conjunction of linear facts, close with `omega`. -/
macro "rng_tac" : tactic => `(tactic| (
  simp only [FPN, ownerNarr, narrRange, narrLeafGuard, narrEdge, bboSubtreeMem, BgsOwnerMerge.bboMergeMem,
    bgsEdgeGuardMem, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  omega))

/-- Range containment `r1 ⊆ r2` (each range of `r1` inside some range of `r2`). -/
abbrev RSub (r1 r2 : List (Nat × Nat)) : Prop := ∀ x ∈ r1, ∃ y ∈ r2, y.1 ≤ x.1 ∧ x.2 ≤ y.2

theorem rsub_nil (r2 : List (Nat × Nat)) : RSub [] r2 := by intro x hx; simp at hx

theorem rsub_cons {x : Nat × Nat} {r1 r2 : List (Nat × Nat)} (y : Nat × Nat) (hy : y ∈ r2)
    (h1 : y.1 ≤ x.1) (h2 : x.2 ≤ y.2) (hr : RSub r1 r2) : RSub (x :: r1) r2 := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨y, hy, h1, h2⟩
  · exact hr z hz

theorem rsub_append {a b r2 : List (Nat × Nat)} (ha : RSub a r2) (hb : RSub b r2) : RSub (a ++ b) r2 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact ha z hz
  · exact hb z hz

theorem rsub_trans {a b c : List (Nat × Nat)} (h1 : RSub a b) (h2 : RSub b c) : RSub a c := by
  intro x hx
  obtain ⟨y, hy, h1', h2'⟩ := h1 x hx
  obtain ⟨z, hz, h3, h4⟩ := h2 y hy
  exact ⟨z, hz, by omega, by omega⟩

theorem rsub_app_r {a b : List (Nat × Nat)} : RSub b (a ++ b) :=
  fun x hx => ⟨x, List.mem_append_right _ hx, le_rfl, le_rfl⟩

theorem rsub_app_l {a b : List (Nat × Nat)} : RSub a (a ++ b) :=
  fun x hx => ⟨x, List.mem_append_left _ hx, le_rfl, le_rfl⟩

theorem rs_sub_mono {sp1 : Word} {k k' : Nat} (h : k ≤ k') :
    RSub (bboSubtreeMem sp1 k) (bboSubtreeMem sp1 k') := by
  unfold bboSubtreeMem
  refine rsub_cons (0x1000, 0x1040) (by simp) le_rfl le_rfl ?_
  refine rsub_cons (0x1200, 0x1220) (by simp) le_rfl le_rfl ?_
  refine rsub_cons (0x1600, 0x1600 + 32 * (k' + 1)) (by simp) le_rfl (by dsimp only; omega) ?_
  refine rsub_cons (0x2a00, 0x2a10) (by simp) le_rfl le_rfl ?_
  refine rsub_cons (sp1.toNat - 48, sp1.toNat) (by simp) le_rfl le_rfl ?_
  refine rsub_cons (sp1.toNat + 56, sp1.toNat + 80) (by simp) le_rfl le_rfl ?_
  exact rsub_nil _

theorem rs_sub_fpn {layer : Nat} {sp1 : Word} {k k' : Nat} (h : k ≤ k') :
    RSub (bboSubtreeMem sp1 k) (FPN layer sp1 k') := by
  unfold FPN; exact rsub_trans (rs_sub_mono h) rsub_app_r

theorem rs_fpn_mono {layer : Nat} {sp1 : Word} {k k' : Nat} (h : k ≤ k') :
    RSub (FPN layer sp1 k) (FPN layer sp1 k') := by
  unfold FPN; exact rsub_append rsub_app_l (rsub_trans (rs_sub_mono h) rsub_app_r)

theorem rs_prf {sp1 : Word} {k : Nat} :
    RSub [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] (bboSubtreeMem sp1 k) := by
  refine rsub_cons (0x1000, 0x1040) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x1200, 0x1220) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x2a00, 0x2a10) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  exact rsub_nil _

theorem rs_eg_sub {sp1 : Word} {k : Nat} : RSub (bgsEdgeGuardMem sp1) (bboSubtreeMem sp1 k) := by
  unfold bgsEdgeGuardMem
  refine rsub_cons (0x1000, 0x1040) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x1200, 0x1220) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (sp1.toNat - 48, sp1.toNat) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  exact rsub_nil _

theorem rs_eg_fpn {layer : Nat} {sp1 : Word} {k : Nat} :
    RSub (narrRange layer :: bgsEdgeGuardMem sp1) (FPN layer sp1 k) := by
  refine rsub_cons (narrRange layer) (by simp [FPN, ownerNarr, narrLeafGuard]) le_rfl le_rfl ?_
  unfold FPN; exact rsub_trans rs_eg_sub rsub_app_r

theorem rs_slot_sub {sp1 : Word} {slot k : Nat} (h : slot ≤ k) :
    RSub [(0x1600 + 32 * slot, 0x1600 + 32 * slot + 24)] (bboSubtreeMem sp1 k) := by
  refine rsub_cons (0x1600, 0x1600 + 32 * (k + 1)) (by simp [bboSubtreeMem]) (by dsimp only; omega)
    (by dsimp only; omega) ?_
  exact rsub_nil _

theorem rs_slot_fpn {layer : Nat} {sp1 : Word} {slot k : Nat} (h : slot ≤ k) :
    RSub [(0x1600 + 32 * slot, 0x1600 + 32 * slot + 24)] (FPN layer sp1 k) := by
  unfold FPN; exact rsub_trans (rs_slot_sub h) rsub_app_r

theorem rs_mm_sub {sp1 : Word} {h k : Nat} (hh : h ≤ k) :
    RSub (BgsOwnerMerge.bboMergeMem sp1 h) (bboSubtreeMem sp1 k) := by
  unfold BgsOwnerMerge.bboMergeMem
  refine rsub_cons (0x1000, 0x1040) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x1200, 0x1220) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x1600, 0x1600 + 32 * (k + 1)) (by simp [bboSubtreeMem]) (by dsimp only; omega)
    (by dsimp only; omega) ?_
  refine rsub_cons (sp1.toNat - 48, sp1.toNat) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  refine rsub_cons (sp1.toNat + 56, sp1.toNat + 80) (by simp [bboSubtreeMem]) le_rfl le_rfl ?_
  exact rsub_nil _

theorem rs_mm_fpn {layer : Nat} {sp1 : Word} {h k : Nat} (hh : h ≤ k) :
    RSub (narrRange (narrEdge layer 0 + (5 - h)) :: BgsOwnerMerge.bboMergeMem sp1 h) (FPN layer sp1 k) := by
  refine rsub_cons (0x3000 + 32 * narrEdge layer 0, 0x3000 + 32 * narrEdge layer 5 + 24)
    (by simp [FPN, ownerNarr]) (by simp only [narrRange, narrEdge]; omega)
    (by simp only [narrRange, narrEdge]; omega) ?_
  unfold FPN; exact rsub_trans (rs_mm_sub hh) rsub_app_r

theorem rs_top1 {sp : Word} : RSub [(sp.toNat - 80, sp.toNat)] (bgsBuildOwnerMem sp) := by
  refine rsub_cons (sp.toNat - 128, sp.toNat) (by simp [bgsBuildOwnerMem]) (by dsimp only; omega) le_rfl ?_
  exact rsub_nil _

theorem rs_top2 {sp sp1 : Word} (hsp1 : sp1.toNat = sp.toNat - 80) (hlo : 0x6050 ≤ sp.toNat) :
    RSub (bboSubtreeMem sp1 5) (bgsBuildOwnerMem sp) := by
  unfold bboSubtreeMem
  refine rsub_cons (0x1000, 0x1040) (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x1200, 0x1220) (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem]) le_rfl le_rfl ?_
  refine rsub_cons (0x1600, 0x1700) (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem]) le_rfl
    (by dsimp only; omega) ?_
  refine rsub_cons (0x2a00, 0x2a10) (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem]) le_rfl le_rfl ?_
  refine rsub_cons (sp.toNat - 128, sp.toNat) (by simp [bgsBuildOwnerMem]) (by dsimp only; omega)
    (by dsimp only; omega) ?_
  refine rsub_cons (sp.toNat - 128, sp.toNat) (by simp [bgsBuildOwnerMem]) (by dsimp only; omega)
    (by dsimp only; omega) ?_
  exact rsub_nil _

theorem rs_top3 {sp : Word} : RSub [(0x1600 + 32 * 6, 0x1600 + 32 * 6 + 24)] (bgsBuildOwnerMem sp) := by
  refine rsub_cons (0x1600, 0x1700) (by simp [bgsBuildOwnerMem, bgsBuildOwnerScratchMem])
    (by dsimp only; omega) (by dsimp only; omega) ?_
  exact rsub_nil _

theorem fpn_facts {layer : Nat} {sp1 : Word} (hl : layer < 8) (hal : sp1.toNat % 8 = 0)
    (hlo : 0x6000 ≤ sp1.toNat) (k : Nat) (hk : k ≤ 5) :
    ∀ r ∈ FPN layer sp1 k, (r.1 % 8 = 0 ∧ r.2 % 8 = 0) ∧ 0x0060 ≤ r.1 ∧
      (0x1327 ≤ r.1 ∨ r.2 ≤ 0x1300) ∧ (0x2800 ≤ r.1 ∨ r.2 ≤ 0x1800) := by
  intro r hr
  simp only [FPN, ownerNarr, narrRange, narrLeafGuard, narrEdge, bboSubtreeMem, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

theorem narr_keep_one {rs : List (Nat × Nat)} {s t : MachineState} {i j : Nat} {nd : Node}
    (hm : MemEqOutside (narrRange i :: rs) s t) (hj : j < N_NARR) (hij : i ≠ j)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x3000 ∨ 0x46a0 ≤ r.1) (h : NarrAt s j nd) : NarrAt t j nd :=
  narrAt_keep hj hm (fun r hr => by
    unfold N_NARR at hj
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp only [narrRange]; omega
    · have := hrs r hr'; omega) h

theorem narr_keep_plain {rs : List (Nat × Nat)} {s t : MachineState} {j : Nat} {nd : Node}
    (hm : MemEqOutside rs s t) (hj : j < N_NARR)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x3000 ∨ 0x46a0 ≤ r.1) (h : NarrAt s j nd) : NarrAt t j nd :=
  NarrAt.of_memEqOutside hj hm hrs h

theorem ownerSlot_lt {layer d : Nat} (hl : layer < 8) : ownerSlot layer d < N_NARR := by
  unfold ownerSlot narrEdge narrLeafGuard N_NARR; split <;> omega

theorem ownerSlot_ne {layer d d' : Nat} (hl : layer < 8) (hd' : d' < 6) (hne : d ≠ d') :
    ownerSlot layer d ≠ narrEdge layer 0 + d' := by
  unfold ownerSlot narrEdge narrLeafGuard; split <;> omega

theorem ownerSlot_edge {layer d : Nat} (hd : d < 6) : narrEdge layer 0 + d = ownerSlot layer d := by
  unfold ownerSlot narrEdge; rw [if_pos hd]; omega

theorem ownerSlot_leaf (layer : Nat) : layer = ownerSlot layer 6 := by
  unfold ownerSlot narrLeafGuard; simp

private theorem skSeedAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState} {sk : BitVec 128}
    (hm : MemEqOutside ranges s t)
    (hge : ∀ rng ∈ ranges, 0x0060 ≤ rng.1) (h : SkSeedAt s sk) : SkSeedAt t sk := by
  refine ⟨?_, ?_⟩
  · rw [hm 16#64 (fun r hr => Or.inl (by have := hge r hr; simp; omega))]; exact h.1
  · rw [hm 24#64 (fun r hr => Or.inl (by have := hge r hr; simp; omega))]; exact h.2

private theorem ccapAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1327 ≤ rng.1 ∨ rng.2 ≤ 0x1320)
    (h : CCapAt s) : CCapAt t := by
  intro j hj
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun r hr => by
    have hto : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      have : ADDR_CCAP.toNat = 0x1320 := rfl
      rw [bv_add_small_toNat (by omega), this]
    rw [hto]; have := hdisj r hr; omega)]
  exact h j hj

private theorem digitsAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState} {d : BgsDigits}
    (hm : MemEqOutside ranges s t)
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

private theorem rootArrayAt_of_mem {ranges : List (Nat × Nat)} {s t : MachineState}
    {ptr : Word} {rs : List (BitVec 256)}
    (hm : MemEqOutside ranges s t)
    (hptr_lo : 0x1800 ≤ ptr.toNat) (hptr_hi : ptr.toNat + 2048 ≤ 0x2800)
    (hlen : rs.length = 64)
    (hdisj : ∀ rng ∈ ranges, 0x2800 ≤ rng.1 ∨ rng.2 ≤ 0x1800)
    (h : RootArrayAt s ptr rs) : RootArrayAt t ptr rs := by
  intro i hi
  have hget : ∀ off : Nat, off ≤ 16 →
      t.getMem (ptr + BitVec.ofNat 64 (32 * i + off)) = s.getMem (ptr + BitVec.ofNat 64 (32 * i + off)) := by
    intro off hoff
    apply hm _
    intro r hr
    rw [bv_add_small_toNat (by omega)]
    have := hdisj r hr; omega
  exact ⟨by rw [show 32 * i = 32 * i + 0 by omega, hget 0 (by omega)]; exact (h i hi).1,
         by rw [hget 8 (by omega)]; exact (h i hi).2.1,
         by rw [hget 16 (by omega)]; exact (h i hi).2.2⟩

private theorem tstackSlot_of_mem {ranges : List (Nat × Nat)} {s t : MachineState}
    {slot : Nat} {nd : Node}
    (hm : MemEqOutside ranges s t) (hslot : slot < 8)
    (hdisj : ∀ rng ∈ ranges, 0x1600 + 32 * slot + 24 ≤ rng.1 ∨ rng.2 ≤ 0x1600 + 32 * slot)
    (h : TStackSlot s slot nd) : TStackSlot t slot nd := by
  have hts : ADDR_TSTACK.toNat = 0x1600 := rfl
  have hget : ∀ off : Nat, off ≤ 16 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)) =
      s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)) := by
    intro off hoff
    apply hm _
    intro r hr
    rw [bv_add_small_toNat (by omega)]
    have := hdisj r hr; omega
  exact ⟨by rw [show 32 * slot = 32 * slot + 0 by omega, hget 0 (by omega)]; exact h.1,
         by rw [hget 8 (by omega)]; exact h.2.1,
         by rw [hget 16 (by omega)]; exact h.2.2⟩

private theorem tstackSlot_of_all {s t : MachineState} {slot : Nat} {nd : Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : TStackSlot s slot nd) : TStackSlot t slot nd :=
  ⟨by rw [hm]; exact h.1, by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2⟩

theorem Frame.transport {sk : BitVec 128} {layer w1 : Nat} {rNext : Option (List (BitVec 256))} {ptr : Word}
    {T : Option Nat} {cw : Option BgsDigits} {sp1 : Word} {s t : MachineState}
    (hF : Frame sk layer w1 rNext ptr T cw sp1 s) (hl : layer < 8)
    (hal : sp1.toNat % 8 = 0) (hlo : 0x6000 ≤ sp1.toNat)
    (hr : RegsPreserved bboSubtreeClob s t) (hm : MemEqOutside (FPN layer sp1 5) s t) :
    Frame sk layer w1 rNext ptr T cw sp1 t := by
  have hf := fpn_facts hl hal hlo 5 le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr .x2 (by decide)]; exact hF.sp
  · rw [hr .x8 (by decide)]; exact hF.r8
  · rw [hr .x9 (by decide)]; exact hF.r9
  · rw [hr .x20 (by decide)]; exact hF.r20
  · rw [hr .x23 (by decide)]; exact hF.r23
  · exact skSeedAt_of_mem hm (fun r h => (hf r h).2.1) hF.sk
  · exact ccapAt_of_mem hm (fun r h => (hf r h).1) (fun r h => by have := (hf r h).2.2.1; omega) hF.cc
  · have h := hF.rn
    unfold RnAt at h ⊢
    cases rNext with
    | none => rw [hr .x18 (by decide)]; exact h
    | some rs =>
      obtain ⟨hlen, h18, hne, hpal, hplo, hphi, hna⟩ := h
      exact ⟨hlen, by rw [hr .x18 (by decide)]; exact h18, hne, hpal, hplo, hphi,
        rootArrayAt_of_mem hm hplo hphi hlen (fun r h => (hf r h).2.2.2) hna⟩
  · have h := hF.tg
    unfold TgtAt at h ⊢
    cases T with
    | none => rw [hr .x19 (by decide)]; exact h
    | some tl =>
      obtain ⟨htl, h19, d, hcw, hcap, hdig⟩ := h
      exact ⟨htl, by rw [hr .x19 (by decide)]; exact h19, d, hcw, hcap,
        digitsAt_of_mem hm (fun r h => (hf r h).1) (fun r h => by have := (hf r h).2.2.1; omega) hdig⟩

theorem Frame.tl {sk : BitVec 128} {layer w1 : Nat} {rNext : Option (List (BitVec 256))} {ptr : Word}
    {T : Option Nat} {cw : Option BgsDigits} {sp1 : Word} {s : MachineState}
    (hF : Frame sk layer w1 rNext ptr T cw sp1 s) {tl : Nat} (hT : T = some tl) : tl < 64 := by
  have h := hF.tg
  subst hT
  exact h.1

/-! ============================================================================
    SECTION 2: Normalized Leaf and Merge Wrappers
    ============================================================================ -/

private theorem leafW (pos layer owner leaf : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) (sp1 : Word)
    (hl : layer < 8) (hlf : leaf < 64) (hsd : nodeHi sd = false)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hcc : CCapAt s) (hrn : RnAt rNext rNextPtr s) (htg : TgtAt targetLeaf cw s) :
    SimRun signImage s (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) 340
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved BgsOwnerHelpers.bboLeafClob s t ∧
        MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) s t ∧
        (targetLeaf ≠ some leaf → res.2 = none ∧ MemEqOutside (bgsEdgeGuardMem sp1) s t) ∧
        (targetLeaf = some leaf → ∃ m, res.2 = some m ∧ NarrAt t layer m) ∧
        cost.steps ≤ 340 ∧ cost.cycles ≤ 1528 ∧ cost.blocks = 8 + leafHashBlocks rNext ∧
        cost.calls = 8 + leafHashBlocks rNext) := by
  have hL := BgsOwnerHelpers.bboLeafOne_spec pos layer owner leaf rNext rNextPtr targetLeaf cw
    sd sp1 hl hlf hsd hsp_al hsp_lo (by omega) s hpc hsp hs0 hs1 hs6 ha4 ha5 hcc
    (by unfold RnAt at hrn; cases rNext <;> exact hrn)
    (by unfold TgtAt at htg; cases targetLeaf <;> exact htg)
  refine hL.conseq le_rfl ?_
  rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, hsig, h9, h10, h11, h12⟩ _
  by_cases hT : targetLeaf = some leaf
  · rw [if_pos hT] at hsig
    obtain ⟨m, hm, hnode, hme⟩ := hsig
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hme, fun h => absurd hT h, fun _ => ⟨m, hm, hnode⟩,
      h9, h10, h11, h12⟩
  · rw [if_neg hT] at hsig
    obtain ⟨hn, hme⟩ := hsig
    exact ⟨h1, h2, h3, h4, h5, h6, h7, memEq_cons hme, fun _ => ⟨hn, hme⟩, fun h => absurd h hT,
      h9, h10, h11, h12⟩

private theorem mergeW (pos layer owner h base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) (sp1 : Word)
    (hl : layer < 8) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs20 : s.getReg .x20 = BitVec.ofNat 64 (narrEdge layer 0))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (hcc : CCapAt s) (htg : TgtAt targetLeaf cw s) :
    SimRun signImage s (bgsMergeEdgeM pos layer owner h base targetLeaf cw left right svL svR)
      (bboMergeMaxSteps h)
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) ∧
        t.getReg .x14 = nodeLo0 (ownerRed h res.1) ∧
        t.getReg .x15 = nodeLo1 (ownerRed h res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h res.1)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 base ∧
        RegsPreserved BgsOwnerMerge.bboMergeClob s t ∧
        MemEqOutside (narrRange (narrEdge layer 0 + (5 - h)) :: BgsOwnerMerge.bboMergeMem sp1 h) s t ∧
        ((∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) ≠ base) →
          res.2 = [] ∧ MemEqOutside (BgsOwnerMerge.bboMergeMem sp1 h) s t) ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) = base →
          ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
            NarrAt t (narrEdge layer 0 + (5 - h)) m) ∧
        cost.steps ≤ bboMergeMaxSteps h ∧
        cost.cycles ≤ bboMergeMaxCycles h ∧
        cost.blocks = bboMergeQueries h ∧
        cost.calls = bboMergeQueries h) := by
  have hsb : narrEdge layer 0 + 6 ≤ N_NARR := by unfold narrEdge N_NARR; omega
  unfold TgtAt at htg
  cases targetLeaf with
  | none =>
    refine (BgsOwnerMerge.bboMergeEdge_spec pos layer owner h base (narrEdge layer 0) none cw left right svL svR
      sp1 (by omega) hh hbn hsp_al hsp_lo hsp_hi hsb s hpc hsp hs0 hs1 hs8 hs9 ha4 ha5 ha6 htsk hcc
      htg).conseq le_rfl ?_
    rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, hsig, h9, h10, h11, h12⟩ _
    obtain ⟨hr0, hme⟩ := hsig
    exact ⟨h1, h2, h3, h4, h5, h6, h7, memEq_cons hme, fun _ => ⟨hr0, hme⟩,
      fun tl htl => absurd htl (by simp), h9, h10, h11, h12⟩
  | some tl =>
    obtain ⟨h1t, h2t, d, hcw, hcap, hdig⟩ := htg
    refine (BgsOwnerMerge.bboMergeEdge_spec pos layer owner h base (narrEdge layer 0) (some tl) cw left right
      svL svR sp1 (by omega) hh hbn hsp_al hsp_lo hsp_hi hsb s hpc hsp hs0 hs1 hs8 hs9 ha4 ha5 ha6 htsk hcc
      ⟨h1t, h2t, hs20, hsb, d, hcw, hcap, hdig⟩).conseq le_rfl ?_
    rintro t res c ⟨h1, h2, h3, h4, h5, h6, h7, hsig, h9, h10, h11, h12⟩ _
    change (if tl / 2 ^ (h + 1) = base then _ else _) at hsig
    by_cases hin : tl / 2 ^ (h + 1) = base
    · rw [if_pos hin] at hsig
      obtain ⟨m, hm, hnode, hme⟩ := hsig
      refine ⟨h1, h2, h3, h4, h5, h6, h7, hme, fun hne => absurd hin (hne tl rfl), ?_,
        h9, h10, h11, h12⟩
      intro tl' htl' _
      cases htl'
      exact ⟨m, hm, hnode⟩
    · rw [if_neg hin] at hsig
      obtain ⟨hr0, hme⟩ := hsig
      refine ⟨h1, h2, h3, h4, h5, h6, h7, memEq_cons hme, fun _ => ⟨hr0, hme⟩, ?_, h9, h10, h11, h12⟩
      intro tl' htl' hin'
      cases htl'
      exact absurd hin' hin

/-! ============================================================================
    SECTION 3: Subtree Specification and Height Induction
    ============================================================================ -/

/-- Post-condition of one height-`k` subtree run (`idx 10 → idx 107`). -/
def SubPost (targetLeaf : Option Nat) (layer : Nat) (sp1 : Word) (lb k base : Nat)
    (s t : MachineState) (res : BitVec 256 × List Node) (cost : ExecCost) : Prop :=
  t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) ∧
  t.getReg .x14 = nodeLo0 (ownerRed k res.1) ∧
  t.getReg .x15 = nodeLo1 (ownerRed k res.1) ∧
  t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed k res.1)) ∧
  t.getReg .x22 = BitVec.ofNat 64 ((base + 1) * 2 ^ (k + 1) - 1) ∧
  t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
  t.getReg .x25 = BitVec.ofNat 64 base ∧
  RegsPreserved bboSubtreeClob s t ∧
  MemEqOutside (FPN layer sp1 k) s t ∧
  ((∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ base) →
    res.2 = [] ∧ MemEqOutside (bboSubtreeMem sp1 k) s t) ∧
  (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = base →
    res.2.length = k + 2 ∧ ∀ j, j < k + 2 → NarrAt t (ownerSlot layer (5 - k + j)) (res.2.getD j 0)) ∧
  cost.steps ≤ bboSubtreeSteps k ∧
  cost.cycles ≤ bboSubtreeCycles k ∧
  cost.blocks = bboSubtreeQueries lb k ∧
  cost.calls = bboSubtreeQueries lb k

/-- Height-`k` subtree specification (all bases at once). -/
def SubSpecAt (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word) (k : Nat) : Prop :=
  ∀ base, base < 2 ^ (5 - k) → ∀ s : MachineState,
    s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) →
    Frame skSeed layer (bgsWord1 pos 0 owner) rNext rNextPtr targetLeaf cw sp1 s →
    s.getReg .x22 = BitVec.ofNat 64 (base * 2 ^ (k + 1)) →
    SimRun signImage s (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)
      (bboSubtreeSteps k) (SubPost targetLeaf layer sp1 (leafHashBlocks rNext) k base s)

private theorem rp_sub {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t)
    (hc : ∀ r ∈ c, r ∈ bboSubtreeClob) : RegsPreserved bboSubtreeClob s t := h.mono hc

private theorem rp_tr {s t u : MachineState} (h₁ : RegsPreserved bboSubtreeClob s t)
    (h₂ : RegsPreserved bboSubtreeClob t u) : RegsPreserved bboSubtreeClob s u :=
  h₁.trans h₂ (fun _ h => h) (fun _ h => h)

private theorem narr_keep_all {s t : MachineState} {j : Nat} {nd : Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : NarrAt s j nd) : NarrAt t j nd :=
  ⟨by rw [hm]; exact h.1, by rw [hm]; exact h.2.1, by rw [hm]; exact h.2.2⟩

/-- Height `0` (one leaf pair `2*pair, 2*pair+1` and their merge). -/
private theorem bboPair_spec (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word)
    (hl : layer < 8) (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat)
    (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES) :
    SubSpecAt skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 0 := by
  intro pair hpair s hpc hF hs6
  have hp : pair < 32 := by simpa using hpair
  have hs6' : s.getReg .x22 = BitVec.ofNat 64 (2 * pair) := by rw [hs6]; congr 1; ring
  have hd2 : ∀ tl : Nat, tl / 2 ^ (0 + 1) = tl / 2 := fun _ => rfl
  have hmem := mem_bytes_val
  have hodd0 : ADDR_ODD_SEED.toNat = 0x2a00 := rfl
  have hodd8 : (ADDR_ODD_SEED + 8#64).toNat = 0x2a08 := rfl
  have hslot5 : ownerSlot layer 5 = narrEdge layer 0 + (5 - 0) := by
    rw [← ownerSlot_edge (by omega : 5 < 6)]
  rw [bgsOwnerSubtreeM]
  refine SimRun.conseq (m₁ := 36 + (340 + ((11 + 6) + (340 + bboMergeMaxSteps 0)))) ?_
    (by simp only [bboSubtreeSteps]; omega) (fun _ _ _ h _ => h)
  refine simRun_bind' (bboEvenPrf_spec skSeed pos layer owner pair (by omega) hp s hpc hF.r8 hF.r9 hs6' hF.sk) ?_
  intro s1 ans c1 hP1 _
  obtain ⟨h1pc, h1a4, h1a5, h1o0, h1o1, h1r, h1m, h1c⟩ := hP1
  have hr1 : RegsPreserved bboSubtreeClob s s1 := rp_sub h1r (by decide)
  have hm1 : MemEqOutside (bboSubtreeMem sp1 0) s s1 := memEq_sub h1m rs_prf
  have hF1 := hF.transport hl hsp_al hsp_lo hr1 (memEq_sub hm1 (rs_sub_fpn (by omega)))
  -- even leaf `2 * pair`
  refine simRun_bind' (leafW pos layer owner (2 * pair) rNext rNextPtr targetLeaf cw
      (seedNode (ans.extractLsb' 0 128)) sp1 hl (by omega) (by simp [seedNode, nodeHi_mkNode])
      hsp_al hsp_lo hsp_hi s1 h1pc hF1.sp hF1.r8 hF1.r9 (by rw [h1r .x22 (by decide), hs6'])
      h1a4 h1a5 hF1.cc hF1.rn hF1.tg) ?_
  intro s2 rL c2 hP2 _
  obtain ⟨lAns, lSv⟩ := rL
  obtain ⟨h2pc, h2a4, h2a5, h2a6, h2x24, h2x25, h2r, h2m, h2nt, h2t, h2st, h2cy, h2bl, h2ca⟩ := hP2
  have h2x22 : s2.getReg .x22 = BitVec.ofNat 64 (2 * pair) := by
    rw [h2r .x22 (by decide), h1r .x22 (by decide), hs6']
  have h2x23 : s2.getReg .x23 = 64#64 := by rw [h2r .x23 (by decide)]; exact hF1.r23
  -- push the left leaf node to `TSTACK[0]`, then odd seed
  obtain ⟨s3, hst3, h3pc, h3x22, h3tsk, h3r, h3m⟩ := bboPush_spec 0 (2 * pair) (2 * pair) lAns
    (by omega) (by omega) (by omega) (by omega) s2 h2pc h2x22 h2x23 h2x24 h2x25 h2a4 h2a5 h2a6
  rw [if_pos (by omega)] at h3pc
  have h3o0 : s3.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
    rw [h3m ADDR_ODD_SEED (by rw [hodd0]; rng_tac), h2m ADDR_ODD_SEED (by rw [hodd0]; rng_tac)]
    exact h1o0
  have h3o1 : s3.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
    rw [h3m (ADDR_ODD_SEED + 8#64) (by rw [hodd8]; rng_tac), h2m (ADDR_ODD_SEED + 8#64) (by rw [hodd8]; rng_tac)]
    exact h1o1
  obtain ⟨s4, hst4, h4pc, h4a4, h4a5, h4r, h4m⟩ :=
    bboOddSeed_spec pair (seedNode (ans.extractLsb' 128 128)) hp s3 h3pc h3x22 h3o0 h3o1
  refine simRun_steps_then' (hst3.trans hst4) ?_
  have hr4 : RegsPreserved bboSubtreeClob s s4 :=
    rp_tr (rp_tr (rp_tr hr1 (rp_sub h2r (by decide))) (rp_sub h3r (by decide))) (rp_sub h4r (by decide))
  have hm12 : MemEqOutside (FPN layer sp1 0) s1 s2 := memEq_sub h2m rs_eg_fpn
  have hm23 : MemEqOutside (FPN layer sp1 0) s2 s3 := memEq_sub h3m (rs_slot_fpn le_rfl)
  have hm34 : MemEqOutside (FPN layer sp1 0) s3 s4 := memEq_all h4m
  have hm04 : MemEqOutside (FPN layer sp1 0) s s4 :=
    (((memEq_sub hm1 (rs_sub_fpn le_rfl)).trans hm12).trans hm23).trans hm34
  have hF4 := hF.transport hl hsp_al hsp_lo hr4 (memEq_sub hm04 (rs_fpn_mono (by omega)))
  -- odd leaf `2 * pair + 1`
  refine simRun_bind' (leafW pos layer owner (2 * pair + 1) rNext rNextPtr targetLeaf cw
      (seedNode (ans.extractLsb' 128 128)) sp1 hl (by omega) (by simp [seedNode, nodeHi_mkNode])
      hsp_al hsp_lo hsp_hi s4 h4pc hF4.sp hF4.r8 hF4.r9 (by rw [h4r .x22 (by decide)]; exact h3x22)
      h4a4 h4a5 hF4.cc hF4.rn hF4.tg) ?_
  intro s5 rR c5 hP5 _
  obtain ⟨rAns, rSv⟩ := rR
  obtain ⟨h5pc, h5a4, h5a5, h5a6, h5x24, h5x25, h5r, h5m, h5nt, h5t, h5st, h5cy, h5bl, h5ca⟩ := hP5
  have hr5 : RegsPreserved bboSubtreeClob s s5 := rp_tr hr4 (rp_sub h5r (by decide))
  have hm45 : MemEqOutside (FPN layer sp1 0) s4 s5 := memEq_sub h5m rs_eg_fpn
  have hm05 : MemEqOutside (FPN layer sp1 0) s s5 := hm04.trans hm45
  have hF5 := hF.transport hl hsp_al hsp_lo hr5 (memEq_sub hm05 (rs_fpn_mono (by omega)))
  have htsk5 : TStackSlot s5 0 lAns :=
    tstackSlot_of_mem h5m (by omega) (by rng_tac) (tstackSlot_of_all h4m h3tsk)
  -- merge at height 0
  refine (mergeW pos layer owner 0 pair targetLeaf cw lAns rAns _ _ sp1 hl (by omega) (by omega)
    hsp_al hsp_lo hsp_hi s5 h5pc hF5.sp hF5.r8 hF5.r9 hF5.r20 h5x24 h5x25 h5a4 h5a5 h5a6 htsk5 hF5.cc
    hF5.tg).conseq le_rfl ?_
  intro t res c6 hP6 _
  obtain ⟨h6pc, h6a4, h6a5, h6a6, h6x24, h6x25, h6r, h6m, h6nt, h6t, h6st, h6cy, h6bl, h6ca⟩ := hP6
  unfold SubPost
  refine ⟨h6pc, h6a4, h6a5, h6a6, ?_, h6x24, h6x25, rp_tr hr5 (rp_sub h6r (by decide)),
    hm05.trans (memEq_sub h6m (rs_mm_fpn le_rfl)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h6r .x22 (by decide), h5r .x22 (by decide), h4r .x22 (by decide), h3x22]
    congr 1; simp; omega
  · intro hnot
    have hn0 : targetLeaf ≠ some (2 * pair) := fun h => hnot _ h (by rw [hd2]; omega)
    have hn1 : targetLeaf ≠ some (2 * pair + 1) := fun h => hnot _ h (by rw [hd2]; omega)
    obtain ⟨hres, hme6⟩ := h6nt hnot
    refine ⟨hres, ?_⟩
    exact ((((hm1.trans (memEq_sub (h2nt hn0).2 rs_eg_sub)).trans (memEq_sub h3m (rs_slot_sub le_rfl))).trans
      (memEq_all h4m)).trans (memEq_sub (h5nt hn1).2 rs_eg_sub)).trans (memEq_sub hme6 (rs_mm_sub le_rfl))
  · intro tl hT hin
    obtain ⟨m, hm, hnode⟩ := h6t tl hT hin
    rw [hm]
    have hcase : tl = 2 * pair ∨ tl = 2 * pair + 1 := by rw [hd2] at hin; omega
    have hlt6 : layer < N_NARR := by unfold N_NARR; omega
    rcases hcase with htl | htl
    · obtain ⟨m0, hm0, hnode0⟩ := h2t (by rw [hT, htl])
      have hn1 : targetLeaf ≠ some (2 * pair + 1) := by
        rw [hT, htl]; intro h; have := Option.some.inj h; omega
      subst hm0
      rw [if_pos (by simp [htl])]
      refine ⟨rfl, ?_⟩
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · show NarrAt t (ownerSlot layer 5) m
        rw [hslot5]; exact hnode
      · show NarrAt t (ownerSlot layer 6) m0
        rw [← ownerSlot_leaf]
        have n3 := narr_keep_plain h3m hlt6 (by rng_tac) hnode0
        have n4 := narr_keep_all h4m n3
        have n5 := narr_keep_plain (h5nt hn1).2 hlt6 (by rng_tac) n4
        exact narr_keep_one h6m hlt6 (by unfold narrEdge; omega) (by rng_tac) n5
    · have hn0 : targetLeaf ≠ some (2 * pair) := by
        rw [hT, htl]; intro h; have := Option.some.inj h; omega
      obtain ⟨m0, hm0, hnode0⟩ := h5t (by rw [hT, htl])
      have hl0 := (h2nt hn0).1
      subst hm0 hl0
      rw [if_neg (by simp [htl])]
      refine ⟨rfl, ?_⟩
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · show NarrAt t (ownerSlot layer 5) m
        rw [hslot5]; exact hnode
      · show NarrAt t (ownerSlot layer 6) m0
        rw [← ownerSlot_leaf]
        exact narr_keep_one h6m hlt6 (by unfold narrEdge; omega) (by rng_tac) hnode0
  · subst h1c
    simp only [ExecCost.add, bboSubtreeSteps] at h6st ⊢
    omega
  · subst h1c
    simp only [ExecCost.add, bboSubtreeCycles] at h6cy ⊢
    omega
  · subst h1c
    simp only [ExecCost.add, bboSubtreeQueries] at h6bl ⊢
    omega
  · subst h1c
    simp only [ExecCost.add, bboSubtreeQueries] at h6ca ⊢
    omega

private theorem reg_frame (r : Reg) (hr : r ∉ bgsBuildOwnerClob)
    (hx : r ∉ [Reg.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27]) :
    r ∉ [Reg.x5, .x6, .x22] ∧ r ∉ bboSubtreeClob ∧ r ∉ [Reg.x2, .x22, .x23] := by
  revert hr hx
  cases r <;> decide

/-- Height `k + 1`: left subtree, push to `TSTACK[k+1]`, right subtree, merge. -/
private theorem bboSucc_spec (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word)
    (hl : layer < 8) (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat)
    (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES) (k : Nat) (hk : k + 1 ≤ 5)
    (ih : SubSpecAt skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 k) :
    SubSpecAt skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 (k + 1) := by
  intro b hb s hpc hF hs6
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
  have hredk : ∀ a, ownerRed k a = chainNodeOf a := fun a => by
    simp only [ownerRed, show k ≠ 5 by omega, if_false]
  rw [bgsOwnerSubtreeM]
  refine SimRun.conseq
    (m₁ := bboSubtreeSteps k + (11 + (bboSubtreeSteps k + bboMergeMaxSteps (k + 1)))) ?_
    (by simp only [bboSubtreeSteps]; omega)
    (fun _ _ _ h _ => h)
  -- left subtree `2 * b`
  refine simRun_bind' (ih (2 * b) (by omega) s hpc hF (by rw [hs6, hxL])) ?_
  intro s1 rL c1 hP1 _
  obtain ⟨lAns, svL⟩ := rL
  obtain ⟨h1pc, h1a4, h1a5, h1a6, h1x22, h1x24, h1x25, h1r, h1m, h1nt, h1t, h1st, h1cy, h1bl, h1ca⟩ := hP1
  rw [hredk] at h1a4 h1a5 h1a6
  have hF1 := hF.transport hl hsp_al hsp_lo h1r (memEq_sub h1m (rs_fpn_mono (by omega)))
  have hlf : (2 * b + 1) * 2 ^ (k + 1) - 1 < 64 := by omega
  have hlf1 : (2 * b + 1) * 2 ^ (k + 1) - 1 + 1 = (2 * b + 1) * 2 ^ (k + 1) := by omega
  -- push the left root to `TSTACK[k+1]`
  obtain ⟨s2, hst2, h2pc, h2x22, h2tsk, h2r, h2m⟩ :=
    bboPush_spec (k + 1) ((2 * b + 1) * 2 ^ (k + 1) - 1) (2 * b) (chainNodeOf lAns)
      (by omega) hlf (by omega) (by omega) s1 h1pc h1x22 hF1.r23 h1x24 h1x25 h1a4 h1a5 h1a6
  rw [if_pos (by omega)] at h2pc
  rw [hlf1] at h2x22
  refine simRun_steps_then' hst2 ?_
  have hr2 : RegsPreserved bboSubtreeClob s s2 := rp_tr h1r (rp_sub h2r (by decide))
  have hm02 : MemEqOutside (FPN layer sp1 (k + 1)) s s2 :=
    (memEq_sub h1m (rs_fpn_mono (by omega))).trans (memEq_sub h2m (rs_slot_fpn le_rfl))
  have hF2 := hF.transport hl hsp_al hsp_lo hr2 (memEq_sub hm02 (rs_fpn_mono hk))
  -- right subtree `2 * b + 1`
  refine simRun_bind' (ih (2 * b + 1) (by omega) s2 h2pc hF2 h2x22) ?_
  intro s3 rR c3 hP3 _
  obtain ⟨rAns, svR⟩ := rR
  obtain ⟨h3pc, h3a4, h3a5, h3a6, h3x22, h3x24, h3x25, h3r, h3m, h3nt, h3t, h3st, h3cy, h3bl, h3ca⟩ := hP3
  rw [hredk] at h3a4 h3a5 h3a6
  have hr3 : RegsPreserved bboSubtreeClob s s3 := rp_tr hr2 h3r
  have hm03 : MemEqOutside (FPN layer sp1 (k + 1)) s s3 := hm02.trans (memEq_sub h3m (rs_fpn_mono (by omega)))
  have hF3 := hF.transport hl hsp_al hsp_lo hr3 (memEq_sub hm03 (rs_fpn_mono hk))
  have htsk3 : TStackSlot s3 (k + 1) (chainNodeOf lAns) :=
    tstackSlot_of_mem h3m (by omega) (by rng_tac) h2tsk
  -- merge at height `k + 1`
  refine (mergeW pos layer owner (k + 1) b targetLeaf cw (chainNodeOf lAns) (chainNodeOf rAns) svL svR sp1 hl hk (by omega)
    hsp_al hsp_lo hsp_hi s3 h3pc hF3.sp hF3.r8 hF3.r9 hF3.r20 h3x24 h3x25 h3a4 h3a5 h3a6 htsk3 hF3.cc
    hF3.tg).conseq le_rfl ?_
  intro t res c4 hP4 _
  obtain ⟨h4pc, h4a4, h4a5, h4a6, h4x24, h4x25, h4r, h4m, h4nt, h4t, h4st, h4cy, h4bl, h4ca⟩ := hP4
  unfold SubPost
  refine ⟨h4pc, h4a4, h4a5, h4a6, ?_, h4x24, h4x25, rp_tr hr3 (rp_sub h4r (by decide)),
    hm03.trans (memEq_sub h4m (rs_mm_fpn le_rfl)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h4r .x22 (by decide), h3x22, hxF]
  · intro hnot
    have hL : ∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ 2 * b :=
      fun tl hT h => hnot tl hT (by rw [hdiv]; omega)
    have hR : ∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ 2 * b + 1 :=
      fun tl hT h => hnot tl hT (by rw [hdiv]; omega)
    obtain ⟨hres, hs4⟩ := h4nt hnot
    exact ⟨hres, (((memEq_sub (h1nt hL).2 (rs_sub_mono (by omega))).trans (memEq_sub h2m (rs_slot_sub le_rfl))).trans
      (memEq_sub (h3nt hR).2 (rs_sub_mono (by omega)))).trans (memEq_sub hs4 (rs_mm_sub le_rfl))⟩
  · intro tl hT hin
    obtain ⟨m, hm, hnode⟩ := h4t tl hT hin
    rw [hm]
    have hslot : ownerSlot layer (5 - (k + 1)) = narrEdge layer 0 + (5 - (k + 1)) := by
      rw [← ownerSlot_edge (by omega)]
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
      · show NarrAt t (ownerSlot layer (5 - (k + 1))) m
        rw [hslot]; exact hnode
      · rw [List.getD_cons_succ, show 5 - (k + 1) + (j + 1) = 5 - k + j by omega]
        have n1 := hnodes j (by omega)
        have n2 := narr_keep_plain h2m (ownerSlot_lt hl) (by rng_tac) n1
        have n3 := narr_keep_plain hsR (ownerSlot_lt hl) (by rng_tac) n2
        exact narr_keep_one h4m (ownerSlot_lt hl) (Ne.symm (ownerSlot_ne hl (by omega) (by omega)))
          (by rng_tac) n3
    · rw [if_neg hlft]
      have hrt : tl / 2 ^ (k + 1) = 2 * b + 1 := by rw [hdiv] at hin; omega
      obtain ⟨hlen, hnodes⟩ := h3t tl hT hrt
      refine ⟨by simp only [List.length_cons, hlen], ?_⟩
      intro j hj
      rcases j with _ | j
      · show NarrAt t (ownerSlot layer (5 - (k + 1))) m
        rw [hslot]; exact hnode
      · rw [List.getD_cons_succ, show 5 - (k + 1) + (j + 1) = 5 - k + j by omega]
        exact narr_keep_one h4m (ownerSlot_lt hl) (Ne.symm (ownerSlot_ne hl (by omega) (by omega)))
          (by rng_tac) (hnodes j (by omega))
  · simp only [ExecCost.add, bboSubtreeSteps] at h4st ⊢
    omega
  · simp only [ExecCost.add, bboSubtreeCycles] at h4cy ⊢
    omega
  · simp only [ExecCost.add, bboSubtreeQueries] at h4bl ⊢
    omega
  · simp only [ExecCost.add, bboSubtreeQueries] at h4ca ⊢
    omega

private theorem bboSubtree_spec (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sp1 : Word)
    (hl : layer < 8) (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat)
    (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES) :
    ∀ k, k ≤ 5 → SubSpecAt skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact bboPair_spec skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 hl hsp_al hsp_lo hsp_hi
  | succ k ih =>
    intro hk
    exact bboSucc_spec skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 hl hsp_al hsp_lo
      hsp_hi k hk (ih (by omega))

/-! ============================================================================
    SECTION 4: Top-Level `bgsBuildOwner_spec`
    ============================================================================ -/

/-- **`bgs_build_owner`** (`SG_PC_bgs_build_owner = 0x1d3c`, 231 insns of `signImage`) lockstep-simulates
    `Scheme.bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw`. It returns `merkleNodeOf res.1` (the
    reduction the owner root is consumed with) in `(a4, a5, a6)`, preserves every non-clobbered register and
    every dword outside `ownerNarr layer ++ bgsBuildOwnerMem sp` (no `NARR` write at all when `targetLeaf = none`),
    and with `targetLeaf = some tl` writes the 7 saved guard nodes at `NARR[ownerSlot layer j]`
    (`j < 6`: `narrEdge layer j`; `j = 6`: `NARR[layer]`). Inputs: `s0 = layer < 8`, `s1 = bgsWord1 pos 0 owner`,
    `s2 = R_next` (`merkleNodeOf` of the next layer's raw roots, or `0`), `s3 = targetLeaf` (or `-1`),
    `s4 = narrEdge layer 0 = 13 + 6·layer`, `sp ≥ 0x6050` (so `bgs_edge_guard`'s frame stays `≥ 0x6000`). -/
theorem bgsBuildOwner_spec
    (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (rNextPtr : Word) (s : MachineState)
    (hl : layer < 8)
    (hrn : ∀ rs, rNext = some rs → rs.length = 64 ∧ RootArrayAt s rNextPtr rs ∧
      (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR))
    (hrn0 : rNext = none → rNextPtr = 0#64)
    (htgt : ∀ tl, targetLeaf = some tl → tl < 64 ∧
      (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
        ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val))
    (hpc : s.pc = SG_PC_bgs_build_owner)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6050 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs2 : s.getReg .x18 = rNextPtr)
    (hs3 : s.getReg .x19 = (match (generalizing := false) targetLeaf with
      | none => 0xffffffffffffffff#64
      | some tl => BitVec.ofNat 64 tl))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (narrEdge layer 0))
    (hsk : SkSeedAt s skSeed)
    (hccap : CCapAt s) :
    SimRun signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)
      bgsBuildOwnerMaxSteps
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        RegsPreserved bgsBuildOwnerClob s t ∧
        MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem (s.getReg .x2)) s t ∧
        (targetLeaf = none → res.2 = [] ∧ MemEqOutside (bgsBuildOwnerMem (s.getReg .x2)) s t) ∧
        (∀ tl, targetLeaf = some tl →
          res.2.length = 7 ∧ ∀ j, j < 7 → NarrAt t (ownerSlot layer j) (res.2.getD j 0)) ∧
        cost.steps ≤ bgsBuildOwnerMaxSteps ∧
        cost.cycles ≤ bgsBuildOwnerMaxCycles) := by
  have hmem := mem_bytes_val
  have hsp1n : (s.getReg .x2 + 0xffffffffffffffb0#64).toNat = (s.getReg .x2).toNat - 80 :=
    bv_add_neg80_toNat (by omega)
  obtain ⟨s0, hst0, h0pc, h0sp, h0x22, h0x23, hv0, hv1, hv2, hv3, hv4, hv5, hv6, h0r, h0m⟩ :=
    bboPrologue_spec s hpc hsp_al hsp_lo hsp_hi
  generalize hsp1 : s.getReg .x2 + 0xffffffffffffffb0#64 = sp1 at h0sp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hsp1n
  have hsp1_al : sp1.toNat % 8 = 0 := by omega
  have hsp1_lo : 0x6000 ≤ sp1.toNat := by omega
  have hsp1_hi : sp1.toNat + 80 ≤ MEMORY_BYTES := by omega
  have hF0 : Frame skSeed layer (bgsWord1 pos 0 owner) rNext rNextPtr targetLeaf cw sp1 s0 := by
    refine ⟨h0sp, by rw [h0r .x8 (by decide), hs0], by rw [h0r .x9 (by decide), hs1],
      by rw [h0r .x20 (by decide), hs4], h0x23,
      skSeedAt_of_mem h0m (by rng_tac) hsk,
      ccapAt_of_mem h0m (by rng_tac) (by rng_tac) hccap, ?_, ?_⟩
    · unfold RnAt
      cases rNext with
      | none => rw [h0r .x18 (by decide), hs2, hrn0 rfl]
      | some rs =>
        obtain ⟨hlen, hna, hptr⟩ := hrn rs rfl
        have hp : rNextPtr.toNat % 8 = 0 ∧ 0x1800 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 2048 ≤ 0x2800 ∧
            rNextPtr ≠ 0#64 := by
          rcases hptr with rfl | rfl <;> decide
        exact ⟨hlen, by rw [h0r .x18 (by decide), hs2], hp.2.2.2, hp.1, hp.2.1, hp.2.2.1,
          rootArrayAt_of_mem h0m hp.2.1 hp.2.2.1 hlen (by rng_tac) hna⟩
    · unfold TgtAt
      cases targetLeaf with
      | none => rw [h0r .x19 (by decide)]; exact hs3
      | some tl =>
        obtain ⟨htl, d, hcw, hcap, hdig⟩ := htgt tl rfl
        refine ⟨htl, by rw [h0r .x19 (by decide)]; exact hs3, d, hcw, hcap,
          digitsAt_of_mem h0m (by rng_tac) (by rng_tac) ?_⟩
        intro j hj
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (d ⟨j, hj⟩).isLt; omega)]
        exact hdig ⟨j, hj⟩
  have hx22 : s0.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ (5 + 1)) := by rw [h0x22]; rfl
  have hSub := bboSubtree_spec skSeed pos layer owner rNext rNextPtr targetLeaf cw sp1 hl
    hsp1_al hsp1_lo hsp1_hi 5 le_rfl 0 (by decide) s0 h0pc hF0 hx22
  unfold bgsOwnerTreeM
  refine SimRun.conseq (m₁ := 10 + (bboSubtreeSteps 5 + (11 + 9))) ?_
    (by unfold bgsBuildOwnerMaxSteps; omega) (fun _ _ _ h _ => h)
  refine simRun_steps_then' hst0 (simRun_then_exists' (cyc := 11 + 9) hSub ?_)
  intro u res c hP _
  obtain ⟨hupc, hu14, hu15, hu16, hux22, hux24, hux25, hur, hum, hunt, hut, hust, hucy, hubl, huca⟩ := hP
  have hred5 : ownerRed 5 res.1 = merkleNodeOf res.1 := by simp [ownerRed]
  rw [hred5] at hu14 hu15 hu16
  have hFu := hF0.transport hl hsp1_al hsp1_lo hur hum
  obtain ⟨w, hstw, hwpc, hwx22, hwtsk, hwr, hwm⟩ := bboPush_spec 6 63 0 (merkleNodeOf res.1)
    (by omega) (by omega) (by omega) (by omega) u hupc (by rw [hux22]; rfl) hFu.r23
    (by rw [hux24]) hux25 hu14 hu15 hu16
  rw [if_neg (by omega)] at hwpc
  obtain ⟨t, hstt, htpc, htx1, htx2, htx22, htx23, htx24, htx25, htx26, htx27, htr, htm⟩ :=
    bboEpi_spec (s.getReg .x2) hsp_al hsp_lo hsp_hi w hwpc
      (by rw [hsp1, hwr .x2 (by decide)]; exact hFu.sp)
  rw [hsp1] at htpc htx1 htx22 htx23 htx24 htx25 htx26 htx27
  have hsave : ∀ a : Word, sp1.toNat ≤ a.toNat → a.toNat < sp1.toNat + 56 →
      w.getMem a = s0.getMem a := by
    intro a hlo hhi
    rw [hwm a (by rng_tac), hum a (by rng_tac)]
  have hslot : ∀ off : Nat, off ≤ 48 →
      w.getMem (sp1 + BitVec.ofNat 64 off) = s0.getMem (sp1 + BitVec.ofNat 64 off) := by
    intro off h1
    have e : (sp1 + BitVec.ofNat 64 off).toNat = sp1.toNat + off := bv_add_small_toNat (by omega)
    exact hsave _ (by omega) (by omega)
  have hs0w : w.getMem sp1 = s0.getMem sp1 := hsave sp1 le_rfl (by omega)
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
      · rw [htx22, hslot 8 (by omega), hv1]
      · rw [htx23, hslot 16 (by omega), hv2]
      · rw [htx24, hslot 24 (by omega), hv3]
      · rw [htx25, hslot 32 (by omega), hv4]
      · rw [htx26, hslot 40 (by omega), hv5]
      · rw [htx27, hslot 48 (by omega), hv6]
    · obtain ⟨n1, n2, n3⟩ := reg_frame r hr hx
      rw [htr r hx, hwr r n1, hur r n2, h0r r n3]
  · have m0 : MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem (s.getReg .x2)) s s0 :=
      memEq_sub h0m (rsub_trans rs_top1 rsub_app_r)
    have m1 : MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem (s.getReg .x2)) s0 u :=
      memEq_sub hum (by unfold FPN; exact rsub_append rsub_app_l (rsub_trans (rs_top2 hsp1n hsp_lo) rsub_app_r))
    have m2 : MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem (s.getReg .x2)) u w :=
      memEq_sub hwm (rsub_trans rs_top3 rsub_app_r)
    exact ((m0.trans m1).trans m2).trans (memEq_all htm)
  · intro hT
    obtain ⟨hres, hb⟩ := hunt (fun tl h => by rw [hT] at h; cases h)
    have m0 : MemEqOutside (bgsBuildOwnerMem (s.getReg .x2)) s s0 := memEq_sub h0m rs_top1
    have m1 : MemEqOutside (bgsBuildOwnerMem (s.getReg .x2)) s0 u := memEq_sub hb (rs_top2 hsp1n hsp_lo)
    have m2 : MemEqOutside (bgsBuildOwnerMem (s.getReg .x2)) u w := memEq_sub hwm rs_top3
    exact ⟨hres, ((m0.trans m1).trans m2).trans (memEq_all htm)⟩
  · intro tl hT
    have htl := (htgt tl hT).1
    obtain ⟨hlen, hnodes⟩ := hut tl hT (Nat.div_eq_of_lt (lt_of_lt_of_le htl (by norm_num)))
    refine ⟨hlen, ?_⟩
    intro j hj
    have n := hnodes j (by omega)
    rw [show 5 - 5 + j = j by omega] at n
    exact narr_keep_all htm (narr_keep_plain hwm (ownerSlot_lt hl) (by rng_tac) n)
  · simp only [ExecCost.add]; unfold bgsBuildOwnerMaxSteps; omega
  · simp only [ExecCost.add]; unfold bgsBuildOwnerMaxCycles; omega

/-- The `10,704`-B D180 select table at `SEL_BASE = 0xffd630` survives any `bgs_build_owner` call whose frame
    satisfies the memory postcondition of `bgsBuildOwner_spec` with `sp ≤ SEL_LO`. -/
theorem bgsBuildOwner_selTableAt {layer : Nat} {sp : Word} {s t : MachineState} (hl : layer < 8)
    (hsp : sp.toNat ≤ SEL_LO)
    (h : MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem sp) s t) (hm : SelTableAt s) :
    SelTableAt t := by
  refine hm.of_memEqOutside h ?_
  intro rng hrng
  simp only [ownerNarr, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, narrRange, narrLeafGuard, narrEdge,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
  unfold SEL_LO at hsp ⊢
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

/-- The signer's gamma stream at `SEQ_BASE = 0xfff9d0` survives any `bgs_build_owner` call whose frame
    satisfies the memory postcondition of `bgsBuildOwner_spec` with `sp ≤ SEQ_LO`. -/
theorem bgsBuildOwner_seqTableAt {layer : Nat} {sp : Word} {s t : MachineState} (hl : layer < 8)
    (hsp : sp.toNat ≤ SEQ_LO)
    (h : MemEqOutside (ownerNarr layer ++ bgsBuildOwnerMem sp) s t) (hm : SeqTableAt s) :
    SeqTableAt t := by
  refine hm.of_memEqOutside h ?_
  intro rng hrng
  simp only [ownerNarr, bgsBuildOwnerMem, bgsBuildOwnerScratchMem, narrRange, narrLeafGuard, narrEdge,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
  unfold SEQ_LO at hsp ⊢
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwner
