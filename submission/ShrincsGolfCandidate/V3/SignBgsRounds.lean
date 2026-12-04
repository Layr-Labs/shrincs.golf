import ShrincsGolfCandidate.V3.SignBgsSignature
import ShrincsGolfCandidate.V3.SignBgsUnrank

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsRounds
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode SignBgsRefinement SignBgsSignature SignBgsUnrank

private abbrev unrankWrites (a : Nat) : Prop := 0x22e0 ≤ a ∧ a < 0x2318
private abbrev metadataWrites (a : Nat) : Prop :=
  (0x2450 ≤ a ∧ a ≤ 0x2470) ∨ (0x24b0 ≤ a ∧ a ≤ 0x24c0)

private theorem unrankFrame {s t : MachineState} {lo hi : Nat}
    (hf : Frame s t (fun a => lo ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < hi))
    (hlo : 0x22e0 ≤ lo) (hhi : hi ≤ 0x2318) : Frame s t unrankWrites := by
  intro a ha hw
  apply hf a ha
  change ¬ (lo ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < hi)
  rw [word_toNat_of_lt _ ha]
  intro hh
  exact hw ⟨hlo.trans hh.1, hh.2.trans_le hhi⟩

private theorem roundUnrank (h : Hash) (s : MachineState) (d : HMsgDecoded) (ri : Fin 8)
    (hp : s.pc = roundRankPc ri)
    (ha : s.getReg .x6 = BitVec.ofNat 64 (roundCodeword d ri / roundRankBase ri))
    (hb : s.getReg .x7 = BitVec.ofNat 64 (roundCodeword d ri % roundRankBase ri))
    (hx31 : s.getReg .x31 = 0x2000) :
    ∃ t c, Segment h s t c ∧ c.Fits 1040 1040 0 0 ∧ t.pc = 0x1474 ∧
      (∀ j ≤ Spec.bgsDepth ri.val, MemWord t (bgsExponentAddr ri.val j) (BitVec.ofNat 64 (roundExponent d ri j))) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧ Frame s t unrankWrites := by
  have bound := ri.isLt
  by_cases hr : ri.val = 7
  · have hn : ¬ ri.val < 7 := by omega
    let a : Fin 35 := ⟨d.cw7.val / 90, by have := d.cw7.isLt; omega⟩
    let b : Fin 90 := ⟨d.cw7.val % 90, Nat.mod_lt _ (by decide)⟩
    have h6 : s.getReg .x6 = BitVec.ofNat 64 a.val := by simpa only [roundCodeword, dif_neg hn, roundRankBase, if_pos hr, a] using ha
    have h7 : s.getReg .x7 = BitVec.ofNat 64 b.val := by simpa only [roundCodeword, dif_neg hn, roundRankBase, if_pos hr, b] using hb
    obtain ⟨u, n, hu, hn', hpu, hptr, hreg, hau, hru, hfu⟩ :=
      unrankA5_steps s a (by simpa only [roundRankPc, if_pos hr] using hp) h6 hx31
    obtain ⟨t, k, ht, hk, hpt, hbt, hrt, hft⟩ := unrankB5_steps u b hpu (hreg.trans h7) hptr
      ((hru .x31 (by decide)).trans hx31)
    refine ⟨t, _, (Segment.ordinary h hu).trans (Segment.ordinary h ht), ?_, hpt, ?_,
      fun r hh => (hrt r hh).trans (hru r hh), (unrankFrame hfu (by decide) (by decide)).trans (unrankFrame hft (by decide) (by decide))⟩
    · exact ⟨by change n+k ≤ _; omega, by change n+k ≤ _; omega, rfl, rfl⟩
    · intro j hj
      have hD : Spec.bgsDepth ri.val = 5 := by simp only [Spec.bgsDepth, if_pos hr]
      have hjs : j < 6 := by omega
      simp only [roundExponent, dif_neg hn, dif_pos hjs, unrankCw5]
      by_cases hj' : j < 3
      · have ham : MemWord u (0x22e0 + 8 * j) (BitVec.ofNat 64 (unrankA5 a ⟨j, hj'⟩)) := hau ⟨j, hj'⟩
        have hspan : 0x22e0 + 8 * j < 0x22f8 := by omega
        have hsmall := hspan.trans (by decide : 0x22f8 < 2 ^ 64)
        have hskip : ¬ (0x22f8 ≤ (BitVec.ofNat 64 (0x22e0 + 8 * j)).toNat ∧
            (BitVec.ofNat 64 (0x22e0 + 8 * j)).toNat < 0x2318) := by
          rw [word_toNat_of_lt _ hsmall]
          omega
        rw [dif_pos hj', bgsExponentAddr, if_neg (by omega : j ≠ Spec.bgsDepth ri.val)]
        exact (hft _ hsmall hskip).trans ham
      · have bm := hbt ⟨j - 3, by omega⟩
        rw [dif_neg hj', bgsExponentAddr, hD]
        have he : (if j - 3 = 2 then 0x2310 else 0x22f8 + 8 * (j - 3)) =
            (if j = 5 then 0x2310 else 0x22e0 + 8 * j) := by
          by_cases hj5 : j = 5
          · have hh : j - 3 = 2 := by omega
            simp only [if_pos hj5, if_pos hh]
          · have hh : j - 3 ≠ 2 := by omega
            simp only [if_neg hj5, if_neg hh]
            omega
        simpa only [Fin.val_mk, he] using bm
  · have hn : ri.val < 7 := by omega
    let cw := d.cws6 ⟨ri.val, hn⟩
    let a : Fin 20 := ⟨cw.val / 382, by have := cw.isLt; omega⟩
    let b : Fin 382 := ⟨cw.val % 382, Nat.mod_lt _ (by decide)⟩
    have h6 : s.getReg .x6 = BitVec.ofNat 64 a.val := by simpa only [roundCodeword, dif_pos hn, roundRankBase, if_neg hr, cw, a] using ha
    have h7 : s.getReg .x7 = BitVec.ofNat 64 b.val := by simpa only [roundCodeword, dif_pos hn, roundRankBase, if_neg hr, cw, b] using hb
    obtain ⟨u, n, hu, hn', hpu, hptr, hreg, hau, hru, hfu⟩ :=
      unrankA6_steps s a (by simpa only [roundRankPc, if_neg hr] using hp) h6 hx31
    obtain ⟨t, k, ht, hk, hpt, hbt, hrt, hft⟩ := unrankB6_steps u b hpu (hreg.trans h7) hptr
      ((hru .x31 (by decide)).trans hx31)
    refine ⟨t, _, (Segment.ordinary h hu).trans (Segment.ordinary h ht), ?_, hpt, ?_,
      fun r hh => (hrt r hh).trans (hru r hh), (unrankFrame hfu (by decide) (by decide)).trans (unrankFrame hft (by decide) (by decide))⟩
    · exact ⟨by change n+k ≤ _; omega, by change n+k ≤ _; omega, rfl, rfl⟩
    · intro j hj
      have hD : Spec.bgsDepth ri.val = 6 := by simp only [Spec.bgsDepth, if_neg hr]
      have hjs : j < 7 := by omega
      simp only [roundExponent, dif_pos hn, dif_pos hjs, unrankCw6]
      by_cases hj' : j < 3
      · have ham : MemWord u (0x22e0 + 8 * j) (BitVec.ofNat 64 (unrankA6 a ⟨j, hj'⟩)) := hau ⟨j, hj'⟩
        have hspan : 0x22e0 + 8 * j < 0x22f8 := by omega
        have hsmall := hspan.trans (by decide : 0x22f8 < 2 ^ 64)
        have hskip : ¬ (0x22f8 ≤ (BitVec.ofNat 64 (0x22e0 + 8 * j)).toNat ∧
            (BitVec.ofNat 64 (0x22e0 + 8 * j)).toNat < 0x2318) := by
          rw [word_toNat_of_lt _ hsmall]
          omega
        rw [dif_pos hj', bgsExponentAddr, if_neg (by omega : j ≠ Spec.bgsDepth ri.val)]
        exact (hft _ hsmall hskip).trans ham
      · have bm := hbt ⟨j - 3, by omega⟩
        rw [dif_neg hj', bgsExponentAddr, hD]
        have he : 0x22f8 + 8 * (j - 3) = (if j = 6 then 0x2310 else 0x22e0 + 8 * j) := by
          split <;> omega
        simpa only [Fin.val_mk, he] using bm

private theorem targetOwner_lt (d : HMsgDecoded) (ri : Fin 8) : targetOwner d ri < roundOwnerCount ri := by
  unfold targetOwner roundOwnerCount
  split
  · exact d.uIdx.isLt
  · have hb : ri.val - 1 < 7 := by have := ri.isLt; omega
    simpa only [HMsgDecoded.leafAt, Fin.val_mk, dif_pos hb] using (d.leaves6 ⟨ri.val - 1, hb⟩).isLt

private theorem targetLeaf_lt (d : HMsgDecoded) (ri : Fin 8) : d.leafAt ri < 2 ^ Spec.bgsDepth ri.val := by
  unfold HMsgDecoded.leafAt Spec.bgsDepth
  by_cases hr : ri.val = 7
  · have hn : ¬ ri.val < 7 := by omega
    rw [if_pos hr, dif_neg hn]
    exact d.leaf7.isLt
  · have hn : ri.val < 7 := by have := ri.isLt; omega
    rw [if_neg hr, dif_pos hn]
    exact (d.leaves6 _).isLt

private abbrev roundTritWrites (ri : Nat) (a : Nat) : Prop :=
  0x2500 + 56 * ri ≤ a ∧ a < 0x2500 + 56 * ri + 8 * (Spec.bgsDepth ri + 1)

def roundWrites (ri : Fin 8) (a : Nat) : Prop :=
  guardScratch a ∨ (0x3800 ≤ a ∧ a < 0x4800) ∨
    (roundSigBase ri ≤ a ∧ a < roundSigBase ri + 16 * (Spec.bgsDepth ri.val + 1)) ∨
    roundTritWrites ri.val a ∨ metadataWrites a ∨ unrankWrites a

private theorem roundSlot_bounds (ri : Fin 8) :
    roundSigBase ri % 8 = 0 ∧ 208 ≤ roundSigBase ri ∧ roundSigBase ri + 112 ≤ 0x1000 := by
  fin_cases ri <;> decide

def bgsRoundCost (ri : Fin 8) : Cost :=
  let c := bgsOwnerCost ri.val
  let n := roundOwnerCount ri
  ⟨c.steps * n + 1090, c.cycles * n + 1110, c.blocks * n, c.calls * n⟩

/-- Build all owner roots for one BGS round and save its selected signature nodes and trits. -/
theorem bgsRoundBuild (h : Hash) (s : MachineState) (d : HMsgDecoded) (ri : Fin 8) (seed : Node)
    (hs : BgsRoundInput d ri s) (hseed : MemNode s 0 seed)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hnr : NodeRow129 s 0x3000 (2 ^ Spec.bgsDepth ri.val) (Spec.bgsNextRootsF h seed (BitVec.ofNat 64 d.treeIdx.val) ri.val)) :
    let cost := bgsRoundCost ri
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧
      t.pc = 0x1960 ∧ t.getReg .x8 = BitVec.ofNat 64 d.treeIdx.val ∧ t.getReg .x9 = BitVec.ofNat 64 ri.val ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      NodeRow129 t 0x3800 (roundOwnerCount ri) (Spec.bgsRoundRootF h seed (BitVec.ofNat 64 d.treeIdx.val) ri.val) ∧
      BgsRoundStored h seed d ri t ∧ Frame s t (roundWrites ri) := by
  let tree := BitVec.ofNat 64 d.treeIdx.val
  let sig := roundSigBase ri
  let target := targetOwner d ri
  let count := roundOwnerCount ri
  let c0 := bgsOwnerCost ri.val
  let child := Spec.bgsNextRootsF h seed tree ri.val
  let roots := Spec.bgsRoundRootF h seed tree ri.val
  let u := (bgsMetaResult ri).toState s
  obtain ⟨hsu, hc0, hc1, hpu, hm, ha, hb, hfu⟩ := roundMeta_steps s d ri hs hi ho
  obtain ⟨v, cv, huv, hcv, hpv, he, hregs, hfv⟩ := roundUnrank h u d ri hpu ha hb
    (by fin_cases ri <;> first | rfl | exact hi)
  let w := bgsOwnersInit.res.toState v
  have hvw : Segment h v w ⟨1, 1, 0, 0⟩ := Segment.ordinary h (blockSteps bgsOwnersInit hpv trivial)
  have f₁ : Frame s u (roundWrites ri) := hfu.weaken (fun _ hw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
  have f₂ : Frame u v (roundWrites ri) := hfv.weaken (fun _ hw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw)))))
  have hf : Frame s w (roundWrites ri) := f₁.trans f₂
  have hD := bgsDepth_le ri.val
  have hcount : count ≤ 64 := by unfold count roundOwnerCount; split <;> decide
  have htarget := targetOwner_lt d ri
  have hleaf := targetLeaf_lt d ri
  have hB := roundSlot_bounds ri
  have hsig : sig + 16 * (Spec.bgsDepth ri.val + 1) ≤ 0x1000 := by omega
  have hmd : BgsOwnerMeta ri.val target (d.leafAt ri) sig (roundExponent d ri) w :=
    ⟨(hfv 0x2458 (by decide) (by decide)).trans hm.owner,
      (hfv 0x2460 (by decide) (by decide)).trans hm.leaf,
      (hfv 0x2468 (by decide) (by decide)).trans hm.sigPtr,
      (hfv 0x24b8 (by decide) (by decide)).trans hm.edgeDepth, fun j hj => he j hj⟩
  have hc : MemWord w 0x2470 (BitVec.ofNat 64 count) := (hfv 0x2470 (by decide) (by decide)).trans
    (hm.ownerCount.trans (by unfold count roundOwnerCount; split <;> rfl))
  have hi' : w.getReg .x31 = 0x2000 := (hregs .x31 (by decide)).trans (by fin_cases ri <;> first | rfl | exact hi)
  have ho' : w.getReg .x3 = 0x2200 := (hregs .x3 (by decide)).trans (by fin_cases ri <;> first | rfl | exact ho)
  have hn : 2 ^ Spec.bgsDepth ri.val ≤ 64 := Nat.pow_le_pow_right (by decide) hD
  have init : BgsOwnerInput h tree ri.val 0 count target (d.leafAt ri) sig (roundExponent d ri) seed w :=
    ⟨rfl, (hregs .x8 (by decide)).trans hm.treeReg, (hregs .x9 (by decide)).trans hm.roundReg, rfl,
      hi', ho', hc, (hfv 0x24b0 (by decide) (by decide)).trans hm.leafCount,
      (hfv 0x24c0 (by decide) (by decide)).trans hm.guardLimit, hmd,
      hf.node (by decide) (by unfold roundWrites roundTritWrites guardScratch; omega)
        (by unfold roundWrites roundTritWrites guardScratch; omega) hseed,
      fun i hii => by
        have hh : 0x3000 + 32 * i + 16 < 0x3800 := by omega
        exact hf.node129 (hh.trans (by decide)) (by unfold roundWrites roundTritWrites guardScratch; omega)
          (by unfold roundWrites roundTritWrites guardScratch; omega)
          (by unfold roundWrites roundTritWrites guardScratch; omega) (hnr i hii)⟩
  let inv := fun i t =>
    BgsOwnerInput h tree ri.val i count target (d.leafAt ri) sig (roundExponent d ri) seed t ∧
    NodeRow129 t 0x3800 i roots ∧
    (target < i → BgsRoundStored h seed d ri t) ∧
    Frame s t (roundWrites ri)
  have advance (i : Nat) (t : MachineState) (hit : i < count) (ht : inv i t) :
      ∃ q c, Segment h t q c ∧ c.Fits c0.steps c0.cycles c0.blocks c0.calls ∧ inv (i + 1) q := by
    obtain ⟨q, c, hq, hcost, hready, hroot, hsave, hframe⟩ := bgsOwner_steps h t tree ri.val i count target
      (d.leafAt ri) sig (roundExponent d ri) seed ht.1 ri.isLt hit hcount (htarget.trans_le hcount) hleaf
      (roundExponent_le d ri) hB.1 (by omega) hB.2.2
    have hi64 := hit.trans_le hcount
    refine ⟨q, c, hq, hcost, hready, ?_, ?_, ht.2.2.2.trans (hframe.weaken ?_)⟩
    · intro j hj
      by_cases he : j = i
      · simpa only [he, roots] using hroot
      · have hh : 0x3800 + 32 * j + 16 < 0x4000 := by omega
        exact hframe.node129 (hh.trans (by decide)) (by unfold bgsOwnerWrites guardScratch; omega)
          (by unfold bgsOwnerWrites guardScratch; omega) (by unfold bgsOwnerWrites guardScratch; omega) (ht.2.1 j (by omega))
    · intro hsel
      by_cases he' : i = target
      · have hs' := hsave he'
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [he', roundGuard] using hs'.guard
        · simpa only [he', roundGuard] using hs'.guardTrit
        · intro j hj
          simpa only [he', roundEdge] using hs'.edge j hj
        · intro j hj
          simpa only [he', roundEdge] using hs'.edgeTrit j hj
      · have old := ht.2.2.1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hframe.node ((show sig + 8 < 0x1000 by omega).trans (by decide))
            (by unfold bgsOwnerWrites guardScratch; omega) (by unfold bgsOwnerWrites guardScratch; omega) old.guard
        · exact hframe.trit (by unfold tritArrayAddr; have := ri.isLt; omega)
            (by unfold bgsOwnerWrites guardScratch tritArrayAddr; omega) old.guardTrit
        · intro j hj
          have hd : bgsEdgeDst (roundSigBase ri) ri.val j + 8 < 0x1000 := by unfold bgsEdgeDst; omega
          exact hframe.node (hd.trans (by decide)) (by unfold bgsOwnerWrites guardScratch; omega)
            (by unfold bgsOwnerWrites guardScratch; omega) (old.edges j hj)
        · intro j hj
          exact hframe.trit (by unfold tritArrayAddr; have := ri.isLt; omega)
            (by unfold bgsOwnerWrites guardScratch tritArrayAddr; omega) (old.edgeTrits j hj)
    · intro a ha
      unfold bgsOwnerWrites at ha
      unfold roundWrites roundTritWrites
      rcases ha with hw | hw | ⟨_, hw⟩ | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl (by omega))
      · rcases hw with hw | hw <;>
          first
          | exact Or.inr (Or.inr (Or.inl (by omega)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      all_goals exact Or.inr (Or.inl (by omega))
  have hinit : inv 0 w :=
    ⟨init, fun _ hj => (Nat.not_lt_zero _ hj).elim, fun hj => (Nat.not_lt_zero _ hj).elim, hf⟩
  obtain ⟨t, ct, ht, hct, hdone⟩ := countedLoop h inv c0.steps c0.cycles c0.blocks c0.calls advance w hinit
  let q := bgsOwnerBranch.res.toState t
  have hpq := (bgsOwnerBranch_pc t count count hdone.1.ownerReg hdone.1.ownerCount le_rfl hcount).trans
    (if_neg (Nat.lt_irrefl _))
  have hq : Segment h t q ⟨2, 2, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsOwnerBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hashBases_self t hdone.1.pc hdone.1.inputBase hdone.1.outputBase) trivial)
  have hs' := hdone.2.2.1 htarget
  refine ⟨q, _, (((Segment.ordinary h hsu).trans huv).trans hvw).trans (ht.trans hq), ?_, hpq,
    hdone.1.treeReg, hdone.1.roundReg, (by first | rfl | exact hdone.1.inputBase), (by first | rfl | exact hdone.1.outputBase),
    fun j hj => ⟨(hdone.2.1 j hj).1, (hdone.2.1 j hj).2⟩,
    ⟨⟨hs'.guard.1, hs'.guard.2⟩, hs'.guardTrit,
      fun j hj => ⟨(hs'.edges j hj).1, (hs'.edges j hj).2⟩,
      fun j hj => hs'.edgeTrits j hj⟩,
    hdone.2.2.2⟩
  have hh := ((show (⟨(bgsMetaResult ri).steps, (bgsMetaResult ri).cycles, 0, 0⟩ : Cost).Fits 40 60 0 0
    from ⟨hc0, hc1, rfl, rfl⟩).add hcv).add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide)
  obtain ⟨h0, h1, h2, h3⟩ := hh.add (hct.add (show (⟨2, 2, 0, 0⟩ : Cost).Fits 4 4 0 0 by decide))
  exact ⟨by dsimp only [bgsRoundCost, Cost.add, c0, count] at *; omega,
    by dsimp only [bgsRoundCost, Cost.add, c0, count] at *; omega,
    by dsimp only [bgsRoundCost, Cost.add, c0, count] at *; omega,
    by dsimp only [bgsRoundCost, Cost.add, c0, count] at *; omega⟩

shrincs_block bgsRoundEndBranch := symRunAux {} (signSlice 0x1960 1) 0x1960 1 SymState.init
shrincs_block bgsCopyStart := pathRun {} Images.signImage 0x1974 5 0x1964 SymState.init
shrincs_block bgsCopyBranch := symRunAux {} (signSlice 0x1974 1) 0x1974 1 SymState.init
shrincs_block bgsCopyWord := pathRun {noAlias := true} Images.signImage 0x1974 7 0x1978 SymState.init
shrincs_block bgsRoundDec := pathRun {} Images.signImage 0x1270 6 0x1990 hashBases

private structure CopyReady (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1974
  src : s.getReg .x5 = BitVec.ofNat 64 (0x3800 + 8 * i)
  dst : s.getReg .x6 = BitVec.ofNat 64 (0x3000 + 8 * i)
  left : s.getReg .x7 = BitVec.ofNat 64 (256 - i)

private theorem copyBranch_pc (s : MachineState) (i : Nat) (h : CopyReady i s) (hi : i ≤ 256) :
    (bgsCopyBranch.res.toState s).pc = if i < 256 then 0x1978 else 0x1990 := by
  change (if s.getReg .x7 == 0 then (0x1990 : Word) else 0x1978) = _
  rw [h.left]
  by_cases hh : i < 256
  · have hn := word_neNat (a := 256 - i) (b := 0)
      ((show 256 - i ≤ 256 by omega).trans_lt (by decide)) (by decide) (by omega)
    simp [hh, hn]
  · have hh' : i = 256 := by omega
    subst i
    rfl

private theorem bgsCopyStep (h : Hash) (s : MachineState) (i : Nat) (hi : i < 256) (hs : CopyReady i s) :
    ∃ t c, Segment h s t c ∧ c.Fits 7 7 0 0 ∧ CopyReady (i + 1) t ∧
      MemWord t (0x3000 + 8 * i) (s.getMem (BitVec.ofNat 64 (0x3800 + 8 * i))) ∧
      Frame s t (fun a => a = 0x3000 + 8 * i) ∧ t.getReg .x8 = s.getReg .x8 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 := by
  let u := bgsCopyBranch.res.toState s
  let t := bgsCopyWord.res.toState u
  let a := 0x3000 + 8 * i
  let b := 0x3800 + 8 * i
  have hpu := (copyBranch_pc s i hs hi.le).trans (if_pos hi)
  have hsu := Segment.ordinary h (signBlockSteps bgsCopyBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have ha : a < 0x3800 := by dsimp [a]; omega
  have hb : b < 0x4000 := by dsimp [b]; omega
  have hd : u.getReg .x6 + 0#64 = BitVec.ofNat 64 a := (add_zero _).trans hs.dst
  have hsrc : u.getReg .x5 + 0#64 = BitVec.ofNat 64 b := (add_zero _).trans hs.src
  have hobl : bgsCopyWord.res.obligs u := by
    change accessValid (u.getReg .x6 + 0#64) 8 = true ∧ accessValid (u.getReg .x5 + 0#64) 8 = true
    rw [hd, hsrc]
    exact ⟨word_access ((show a + 8 ≤ 0x3800 by dsimp [a]; omega).trans (by decide)) (by dsimp [a]; omega),
      word_access ((show b + 8 ≤ 0x4000 by dsimp [b]; omega).trans (by decide)) (by dsimp [b]; omega)⟩
  have hword (j : Word) : t.getMem j =
      if j = BitVec.ofNat 64 a then s.getMem (BitVec.ofNat 64 b) else s.getMem j := by
    change (if j = u.getReg .x6 + 0#64 then u.getMem (u.getReg .x5) else u.getMem j) = _
    rw [hd, (show u.getReg .x5 = BitVec.ofNat 64 b from hs.src)]
    rfl
  refine ⟨t, _, hsu.trans (Segment.ordinary h (blockSteps bgsCopyWord hpu hobl)), by decide,
    ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · change s.getReg .x5 + BitVec.ofNat 64 8 = _
    rw [hs.src, word_addNat]
    congr 1
  · change s.getReg .x6 + BitVec.ofNat 64 8 = _
    rw [hs.dst, word_addNat]
    congr 1
  · change s.getReg .x7 + (-1 : Word) = _
    rw [hs.left, ← sub_eq_add_neg]
    apply sub_eq_iff_eq_add.mpr
    exact (congrArg (BitVec.ofNat 64) (by omega : 256 - i = 256 - (i + 1) + 1)).trans (word_addNat _ _).symm
  · change t.getMem (BitVec.ofNat 64 a) = _
    rw [hword, if_pos rfl]
  · intro j hj hn
    rw [hword, if_neg (word_neNat hj (ha.trans (by decide)) hn)]

private theorem bgsRoundEnd_pc (s : MachineState) (ri : Fin 8) (hr : s.getReg .x9 = BitVec.ofNat 64 ri.val) :
    (bgsRoundEndBranch.res.toState s).pc = if ri.val = 0 then 0x199c else 0x1964 := by
  change (if s.getReg .x9 == 0 then (0x199c : Word) else 0x1964) = _
  rw [hr]
  fin_cases ri <;> rfl

/-- Copy the owner records into the next round's child row and decrement the round index. -/
theorem bgsRoundCopy (h : Hash) (s : MachineState) (ri : Fin 8) (tree : Word) (roots : Nat → Node129)
    (hs : s.pc = 0x1960) (hr : s.getReg .x9 = BitVec.ofNat 64 ri.val)
    (htree : s.getReg .x8 = tree) (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hri : ri.val ≠ 0) (hrow : NodeRow129 s 0x3800 64 roots) :
    ∃ t c, Segment h s t c ∧ c.Fits 1804 1804 0 0 ∧ t.pc = 0x1270 ∧
      t.getReg .x8 = tree ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      MemWord t 0x2450 (BitVec.ofNat 64 (ri.val - 1)) ∧ NodeRow129 t 0x3000 64 roots ∧
      Frame s t (fun a => zeroWrites a ∨ a = 0x2450) := by
  let b := bgsRoundEndBranch.res.toState s
  let u := bgsCopyStart.res.toState b
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsRoundEndBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs ▸ SymState.init_toState s) trivial)
  have hu : Segment h b u ⟨4, 4, 0, 0⟩ := Segment.ordinary h
    (blockSteps bgsCopyStart ((bgsRoundEnd_pc s ri hr).trans (if_neg hri)) trivial)
  let inv := fun i v => CopyReady i v ∧ Frame s v zeroWrites ∧
    (∀ j < i, MemWord v (0x3000 + 8 * j) (s.getMem (BitVec.ofNat 64 (0x3800 + 8 * j)))) ∧
    v.getReg .x8 = tree ∧ v.getReg .x9 = BitVec.ofNat 64 ri.val ∧
    v.getReg .x31 = 0x2000 ∧ v.getReg .x3 = 0x2200
  have advance (i : Nat) (v : MachineState) (hl : i < 256) (hv : inv i v) :
      ∃ w c, Segment h v w c ∧ c.Fits 7 7 0 0 ∧ inv (i + 1) w := by
    obtain ⟨w, c, hw, hc, hready, hmem, hf, htree', hround, hi', ho'⟩ := bgsCopyStep h v i hl hv.1
    have hh : 0x3800 + 8 * i < 0x4000 := by omega
    have hstore : MemWord w (0x3000 + 8 * i) (s.getMem (BitVec.ofNat 64 (0x3800 + 8 * i))) :=
      hmem.trans (hv.2.1 _ (hh.trans (by decide)) (by unfold zeroWrites; omega))
    refine ⟨w, c, hw, hc, hready, hv.2.1.trans (hf.weaken (fun j hj => by unfold zeroWrites; omega)), ?_,
      htree'.trans hv.2.2.2.1, hround.trans hv.2.2.2.2.1, hi'.trans hv.2.2.2.2.2.1, ho'.trans hv.2.2.2.2.2.2⟩
    intro j hj
    by_cases hj' : j = i
    · simpa only [hj'] using hstore
    · have hsmall : 0x3000 + 8 * j < 0x3800 := by omega
      exact (hf _ (hsmall.trans (by decide)) (by omega)).trans (hv.2.2.1 j (by omega))
  have hinit : inv 0 u := ⟨⟨rfl, rfl, rfl, rfl⟩, Frame.refl _ _, fun _ hj => (Nat.not_lt_zero _ hj).elim, htree, hr, hi, ho⟩
  obtain ⟨v, c, huv, hc, hv⟩ := countedLoop h inv 7 7 0 0 advance u hinit
  let w := bgsCopyBranch.res.toState v
  let t := bgsRoundDec.res.toState w
  have hwp := (copyBranch_pc v 256 hv.1 le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have hw : Segment h v w ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsCopyBranch (s := v)
    (signSlice_code (by decide) (by decide) (by decide)) (hv.1.pc ▸ SymState.init_toState v) trivial)
  have ht : Segment h w t ⟨3, 3, 0, 0⟩ := Segment.ordinary h (hashBasesSteps bgsRoundDec hwp hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 trivial)
  have hf : Frame v t (fun a => a = 0x2450) := Frame.of_constant_writes w _ _ (by decide +kernel)
  have hrr : MemWord t 0x2450 (BitVec.ofNat 64 (ri.val - 1)) := by
    change v.getReg .x9 + (-1 : Word) = _
    rw [hv.2.2.2.2.1, ← sub_eq_add_neg]
    apply sub_eq_iff_eq_add.mpr
    exact (congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (by omega : 1 ≤ ri.val)).symm).trans (word_addNat _ _).symm
  refine ⟨t, _, (((hb.trans hu).trans huv).trans hw).trans ht, ?_, rfl, hv.2.2.2.1,
    (by first | rfl | exact hv.2.2.2.2.2.1), (by first | rfl | exact hv.2.2.2.2.2.2), hrr, ?_,
    (hv.2.1.weaken (fun _ hw => Or.inl hw)).trans (hf.weaken (fun _ hw => Or.inr hw))⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hc
    exact ⟨by change 1 + 4 + c.steps + 1 + 3 ≤ _; omega,
      by change 1 + 4 + c.cycles + 1 + 3 ≤ _; omega,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero] using h2,
      by simpa only [Cost.add, Nat.zero_add, Nat.add_zero] using h3⟩
  · intro j hj
    have nh := hrow j hj
    have copied (k : Nat) (hk : k < 3) : MemWord t (0x3000 + 32 * j + 8 * k)
        (s.getMem (BitVec.ofNat 64 (0x3800 + 32 * j + 8 * k))) := by
      have hh : 4 * j + k < 256 := by omega
      have hsmall : 0x3000 + 32 * j + 8 * k < 0x3800 := by omega
      have hmem := hv.2.2.1 (4 * j + k) hh
      rw [show 0x3000 + 8 * (4 * j + k) = 0x3000 + 32 * j + 8 * k by omega,
        show 0x3800 + 8 * (4 * j + k) = 0x3800 + 32 * j + 8 * k by omega] at hmem
      exact (hf _ (hsmall.trans (by decide)) (by omega)).trans hmem
    exact ⟨(copied 0 (by decide)).trans nh.1, (copied 1 (by decide)).trans nh.2.1,
      (copied 2 (by decide)).trans nh.2.2⟩

def roundsCost (n : Nat) (hn : n < 8) : Cost :=
  match n with
  | 0 => (bgsRoundCost ⟨0, hn⟩).add ⟨1, 1, 0, 0⟩
  | i + 1 => ((bgsRoundCost ⟨i + 1, hn⟩).add ⟨1804, 1804, 0, 0⟩).add (roundsCost i (by omega))

abbrev bgsRoundsWrites (n a : Nat) : Prop :=
  guardScratch a ∨ (0x3000 ≤ a ∧ a < 0x4800) ∨
    (208 ≤ a ∧ a < min 1088 (208 + 112 * (n + 1))) ∨
    (0x2500 ≤ a ∧ a < min 0x26b8 (0x2500 + 56 * (n + 1))) ∨
    (0x2450 ≤ a ∧ a ≤ 0x2470) ∨ (0x24b0 ≤ a ∧ a ≤ 0x24c0) ∨ unrankWrites a

private theorem roundSig_end (ri : Fin 8) : roundSigBase ri + 16 * (Spec.bgsDepth ri.val + 1) ≤ 1088 := by
  fin_cases ri <;> decide

private theorem roundTrit_end (ri : Fin 8) :
    56 * ri.val + 8 * (Spec.bgsDepth ri.val + 1) ≤ min 440 (56 * (ri.val + 1)) := by
  fin_cases ri <;> decide

private theorem roundFrame {s t : MachineState} {ri : Fin 8} (h : Frame s t (roundWrites ri)) :
    Frame s t (bgsRoundsWrites ri.val) := by
  apply h.weaken
  intro a ha
  have hr : 208 ≤ roundSigBase ri ∧ roundSigBase ri + 16 * (Spec.bgsDepth ri.val + 1) ≤ 1088 := by
    fin_cases ri <;> decide
  have ht := roundTrit_end ri
  have hD := bgsDepth_le ri.val
  unfold roundWrites roundTritWrites bgsRoundsWrites metadataWrites at *
  dsimp only [roundSigBase] at *
  omega

private theorem BgsRoundStored.keep {h : Hash} {seed : Node} {d : HMsgDecoded} {ri : Fin 8} {s t : MachineState}
    {writes : Nat → Prop} (hs : BgsRoundStored h seed d ri s) (hf : Frame s t writes)
    (hout : ∀ a, roundSigBase ri ≤ a → a < roundSigBase ri + 16 * (Spec.bgsDepth ri.val + 1) → ¬ writes a)
    (houtTrit : ∀ a, 0x2500 + 56 * ri.val ≤ a →
      a < 0x2500 + 56 * ri.val + 8 * (Spec.bgsDepth ri.val + 1) → ¬ writes a) :
    BgsRoundStored h seed d ri t := by
  have hb := (roundSlot_bounds ri).2.2
  have hD := bgsDepth_le ri.val
  refine ⟨hf.node ((show roundSigBase ri + 8 < 0x1000 by omega).trans (by decide)) (hout _ le_rfl (by omega))
    (hout _ (by omega) (by omega)) hs.guard,
    hf.trit (by unfold tritArrayAddr; have := ri.isLt; omega)
      (houtTrit _ (by unfold tritArrayAddr; omega) (by unfold tritArrayAddr; omega)) hs.guardTrit,
    ?_, ?_⟩
  · intro j hj
    have hdst : bgsEdgeDst (roundSigBase ri) ri.val j + 8 < roundSigBase ri + 16 * (Spec.bgsDepth ri.val + 1) := by
      unfold bgsEdgeDst
      omega
    have hsmall : bgsEdgeDst (roundSigBase ri) ri.val j + 8 < 0x1000 := by omega
    exact hf.node (hsmall.trans (by decide))
      (hout _ (by unfold bgsEdgeDst; omega) (by omega))
      (hout _ (by unfold bgsEdgeDst; omega) hdst) (hs.edges j hj)
  · intro j hj
    have htr : tritArrayAddr (7 * ri.val + (Spec.bgsDepth ri.val - j)) < 2 ^ 64 := by
      unfold tritArrayAddr; have := ri.isLt; omega
    exact hf.trit htr
      (houtTrit _ (by unfold tritArrayAddr; omega) (by unfold tritArrayAddr; omega))
      (hs.edgeTrits j hj)

set_option maxHeartbeats 800000 in
/-- Process the BGS rounds in descending order, retaining every completed signature row and trit slice. -/
theorem bgsAllRounds (h : Hash) (seed : Node) (d : HMsgDecoded) :
    ∀ (n : Nat) (hn : n < 8) (s : MachineState),
    BgsRoundInput d ⟨n, hn⟩ s → MemNode s 0 seed → s.getReg .x31 = 0x2000 → s.getReg .x3 = 0x2200 →
    NodeRow129 s 0x3000 (2 ^ Spec.bgsDepth n) (Spec.bgsNextRootsF h seed (BitVec.ofNat 64 d.treeIdx.val) n) →
    ∃ t c, Segment h s t c ∧ c.Fits (roundsCost n hn).steps (roundsCost n hn).cycles
        (roundsCost n hn).blocks (roundsCost n hn).calls ∧
      t.pc = 0x199c ∧ t.getReg .x8 = BitVec.ofNat 64 d.treeIdx.val ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      NodeRow129 t 0x3800 16 (Spec.bgsRoundRootF h seed (BitVec.ofNat 64 d.treeIdx.val) 0) ∧
      (∀ j : Fin 8, j.val ≤ n → BgsRoundStored h seed d j t) ∧ Frame s t (bgsRoundsWrites n) := by
  intro n
  induction n with
  | zero =>
    intro hn s hs hk hi ho hnr
    obtain ⟨v, c, hv, hc, hp, htree, hr, hvi, hvo, hrow, hstored, hf⟩ :=
      bgsRoundBuild h s d ⟨0, hn⟩ seed hs hk hi ho hnr
    let u := bgsRoundEndBranch.res.toState v
    have hu : Segment h v u ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsRoundEndBranch (s := v)
      (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState v) trivial)
    have hpu : u.pc = 0x199c := bgsRoundEnd_pc v ⟨0, hn⟩ hr
    refine ⟨u, _, hv.trans hu, ?_, hpu, htree, hvi, hvo, ?_, ?_, roundFrame hf⟩
    · simpa only [roundsCost, Cost.add, Nat.add_zero] using hc.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 from by decide)
    · intro j hj
      exact ⟨(hrow j hj).1, (hrow j hj).2⟩
    · intro j hj
      have hh : j = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst j
      exact ⟨⟨hstored.guard.1, hstored.guard.2⟩, hstored.guardTrit,
        fun j hj => ⟨(hstored.edges j hj).1, (hstored.edges j hj).2⟩,
        fun j hj => hstored.edgeTrits j hj⟩
  | succ n ih =>
    intro hn s hs hk hi ho hnr
    let ri : Fin 8 := ⟨n + 1, hn⟩
    have hri : ri.val ≠ 0 := Nat.succ_ne_zero _
    have hj : n < 8 := by omega
    have hpw : Spec.bgsDepth n = 6 := by
      have hh : n ≠ 7 := by omega
      simp only [Spec.bgsDepth, if_neg hh]
    obtain ⟨v, cv, hv, hcv, hp, htree, hr, hvi, hvo, hrow, hstored, hf⟩ :=
      bgsRoundBuild h s d ri seed hs hk hi ho hnr
    have hhrow : NodeRow129 v 0x3800 64 (Spec.bgsRoundRootF h seed (BitVec.ofNat 64 d.treeIdx.val) ri.val) := by
      simpa only [roundOwnerCount, if_neg hri] using hrow
    obtain ⟨u, cu, hu, hcu, hpu, _, hui, huo, hru, hcopy, hfu⟩ :=
      bgsRoundCopy h v ri _ _ hp hr htree hvi hvo hri hhrow
    have hframeU : Frame s u (bgsRoundsWrites ri.val) :=
      (roundFrame hf).trans (hfu.weaken (fun a ha => by unfold bgsRoundsWrites zeroWrites at *; omega))
    have htinput : BgsRoundInput d ⟨n, hj⟩ u := by
      have hkeep (a : Nat) (ha : 0x2440 ≤ a) (hb : a < 0x2450) : ¬ bgsRoundsWrites ri.val a := by
        unfold bgsRoundsWrites unrankWrites
        omega
      refine ⟨hpu, hru, (hframeU 0x2440 (by decide) (hkeep _ (by decide) (by decide))).trans hs.tree,
        (hframeU 0x2448 (by decide) (hkeep _ (by decide) (by decide))).trans hs.owner, ?_, ?_⟩
      · intro j
        have hsmall : 0x2260 + 8 * j.val < 0x22a0 := by have := j.isLt; omega
        exact (hframeU _ (hsmall.trans (by decide)) (by
          unfold bgsRoundsWrites guardScratch unrankWrites; omega)).trans (hs.leaves j)
      · intro j
        have hsmall : 0x22a0 + 8 * j.val < 0x22e0 := by have := j.isLt; omega
        exact (hframeU _ (hsmall.trans (by decide)) (by
          unfold bgsRoundsWrites guardScratch unrankWrites; omega)).trans (hs.codewords j)
    have hk' := hframeU.node (a := 0) (by decide)
      (by unfold bgsRoundsWrites unrankWrites; omega) (by unfold bgsRoundsWrites unrankWrites; omega) hk
    have hrow' : NodeRow129 u 0x3000 (2 ^ Spec.bgsDepth n)
        (Spec.bgsNextRootsF h seed (BitVec.ofNat 64 d.treeIdx.val) n) := by
      rw [hpw, Spec.bgsNextRootsF, if_pos (by omega : n < 7)]
      exact hcopy
    obtain ⟨t, ct, ht, hct, hpt, httree, hti, hto, hrows, hsig, hf'⟩ :=
      ih hj u htinput hk' hui huo hrow'
    have hs' := BgsRoundStored.keep hstored hfu
      (fun a ha hb => by
        have hB := roundSlot_bounds ri
        have hD := bgsDepth_le ri.val
        unfold zeroWrites
        omega)
      (fun a ha hb => by
        have ht' := roundTrit_end ri
        unfold zeroWrites
        omega)
    have hs'' := BgsRoundStored.keep hs' hf'
      (fun a ha hb => by
        have hb' : a < 1088 := hb.trans_le (roundSig_end ri)
        have ha' : 208 + 112 * (n + 1) ≤ a := ha
        unfold bgsRoundsWrites guardScratch unrankWrites
        omega)
      (fun a ha hb => by
        have ht' := roundTrit_end ri
        have ha' : 0x2500 + 56 * (n + 1) ≤ a := ha
        have hb' : a < 0x26b8 := by dsimp [ri] at *; omega
        unfold bgsRoundsWrites guardScratch unrankWrites
        omega)
    refine ⟨t, _, (hv.trans hu).trans ht, (hcv.add hcu).add hct, hpt, httree, hti, hto, hrows, ?_,
      hframeU.trans (hf'.weaken (fun a ha => by unfold bgsRoundsWrites at *; dsimp [ri]; omega))⟩
    · intro j hle
      by_cases hh : j.val = n + 1
      · have heq : j = ri := Fin.ext hh
        exact heq.symm ▸ hs''
      · exact hsig j (by omega)

end ShrincsGolfCandidate.V3.SignBgsRounds
