import ShrincsGolfCandidate.V3.SignBgsRounds
import ShrincsGolfCandidate.V3.SignBgsTop

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsStage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests SignFtsRefinement SignBgsRefinement SignBgsSignature SignBgsRounds SignBgsTop R2aSigner
open R2a.BgsCode

structure BgsStageResult (h : Hash) (seed rand : Node) (d : HMsgDecoded) (ctr : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1a5c
  layer : MemWord s 0x2480 0
  address : MemWord s 0x2478 (BitVec.ofNat 64 d.treeIdx.val)
  root : MemRoot s 0x2240 (R2a.Spec.bgsRootF h seed (BitVec.ofNat 64 d.treeIdx.val))
  seedMem : MemNode s 0 seed
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  randMem : MemNode s 128 rand
  top : ∀ i : Fin 4, MemNode s (144 + 16 * i.val) (R2a.Spec.bgsSignUPathF h seed (BitVec.ofNat 64 d.treeIdx.val) d.uIdx.val i)
  guard6 : ∀ i : Fin 7, MemNode s (208 + 112 * i.val) (node129To128 (signedRound6 h seed d i).guard)
  edges6 : ∀ (i : Fin 7) (j : Fin 6), MemNode s (224 + 112 * i.val + 16 * j.val)
    (node129To128 ((signedRound6 h seed d i).edges j))
  guard5 : MemNode s 992 (node129To128 (signedRound5 h seed d).guard)
  edges5 : ∀ j : Fin 5, MemNode s (1008 + 16 * j.val) (node129To128 ((signedRound5 h seed d).edges j))
  counter : MemWord s 0x2400 (BitVec.ofNat 64 ctr)
  mask : MemWord s 0x2408 (bgsRoundsMask h seed d 7 (by decide) 0)
  wotsTop : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) 0

private theorem roundsCost_full :
    let c := roundsCost 7 (by decide)
    c.steps ≤ 50000000 ∧ c.cycles ≤ 153000000 ∧ c.blocks = 759536 ∧ c.calls = 759536 := by decide

/-- Sign all BGS rounds and pass the root and tree index to the hypertree. -/
theorem bgsStage (h : Hash) (s : MachineState) (r seed : Node) (f : Nat) (msg : Message) (ctr : Nat)
    (hs : FtsAccepted h r f msg ctr s) (hsmall : f < 2 ^ 17) (hseed : MemNode s 0 seed) (hrand : MemNode s 128 r)
    (hmask : MemWord s 0x2408 0) (hmasks : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) 0) :
    ∃ t c, Segment h s t c ∧ c.Fits 51000000 154000000 759551 759551 ∧
      BgsStageResult h seed (foldSalt r ctr) (decodeHMsg (h (reqHMsg f (foldSalt r ctr) msg))) f t := by
  let d := decodeHMsg (h (reqHMsg f (foldSalt r ctr) msg))
  let tree := BitVec.ofNat 64 d.treeIdx.val
  let u := unpackFts.res.toState s
  obtain ⟨hu, hinput, hsalt, hfu⟩ := unpackFts_steps hs hsmall
  have hrandU : MemNode u 128 (foldSalt r ctr) :=
    ⟨hsalt, (hfu 136 (by decide) (by decide)).trans hrand.2⟩
  obtain ⟨v, cv, huv, hcv, hpv, hri, hvi, hvo, hzeros, hfv⟩ := zeroNextRoots_steps h hinput
  let writes := fun a => ((0x2260 ≤ a ∧ a < 0x22e0) ∨ a = 0x80 ∨ a = 0x2400 ∨ a = 0x2440 ∨ a = 0x2448) ∨
    zeroWrites a ∨ a = 0x2450
  have hf : Frame s v writes := (hfu.weaken (fun _ hw => Or.inl hw)).trans (hfv.weaken (fun _ hw => Or.inr hw))
  have hk : MemNode v 0 seed := hf.node (by decide) (by decide) (by decide) hseed
  have hnr : NodeRow129 v 0x3000 (2 ^ R2a.Spec.bgsDepth 7) (R2a.Spec.bgsNextRootsF h seed tree 7) := by
    intro i hi
    exact hzeros i (hi.trans (by decide))
  have bgsInput : BgsRoundInput d ⟨7, by decide⟩ v := by
    refine ⟨hpv, hri, (hfv 0x2440 (by decide) (by decide)).trans hinput.tree,
      (hfv 0x2448 (by decide) (by decide)).trans hinput.owner, ?_, ?_⟩
    · intro i
      have hh := i.isLt
      have hsmall : 0x2260 + 8 * i.val < 0x22a0 := by omega
      exact (hfv _ (hsmall.trans (by decide)) (by unfold zeroWrites; omega)).trans (hinput.leaves i)
    · intro i
      have hh := i.isLt
      have hsmall : 0x22a0 + 8 * i.val < 0x22e0 := by omega
      apply (hfv _ (hsmall.trans (by decide)) (by unfold zeroWrites; omega)).trans
      change MemWord u (0x22a0 + 8 * i.val) (BitVec.ofNat 64 (roundCodeword d i))
      by_cases hi : i.val < 7
      · simpa only [roundCodeword, dif_pos hi] using hinput.codewords6 ⟨i.val, hi⟩
      · have he : i.val = 7 := by omega
        rw [roundCodeword, dif_neg hi, he]
        exact hinput.codeword5
  obtain ⟨w, cw, hvw, hcw, hpw, htree, hwi, hwo, hroots, hstored, hmasked, hfw⟩ :=
    bgsAllRounds h seed d 7 (by decide) v bgsInput hk hvi hvo hnr
  have htree' := (hfw 0x2440 (by decide) (by decide)).trans bgsInput.tree
  have hidx' := (hfw 0x2448 (by decide) (by decide)).trans bgsInput.owner
  obtain ⟨t, ct, hwt, hct, hpt, htl, hta, htr, hti, hto, htpath, hft⟩ :=
    bgsTopStage h w seed d hpw htree hwi hwo htree' hidx' hroots
  have hseed' : MemNode t 0 seed :=
    hft.node (by decide) (by decide) (by decide) (hfw.node (by decide) (by decide) (by decide) hk)
  have hrand' : MemNode t 128 (foldSalt r ctr) :=
    hft.node (by decide) (by decide) (by decide)
      (hfw.node (by decide) (by decide) (by decide) (hfv.node (by decide) (by decide) (by decide) hrandU))
  have hctr' : MemWord t 0x2400 (BitVec.ofNat 64 f) :=
    (hft 0x2400 (by decide) (by decide)).trans ((hfw 0x2400 (by decide) (by decide)).trans
      ((hfv 0x2400 (by decide) (by decide)).trans hinput.counter))
  have hmaskv : v.getMem 0x2408 = 0 := (hf 0x2408 (by decide) (by decide)).trans hmask
  have hwMask : MemWord w 0x2408 (bgsRoundsMask h seed d 7 (by decide) 0) := by
    simpa only [hmaskv] using hmasked
  have hmask' : MemWord t 0x2408 (bgsRoundsMask h seed d 7 (by decide) 0) :=
    (hft 0x2408 (by decide) (by decide)).trans hwMask
  have hsav (i : Fin 8) := hstored i (by have := i.isLt; omega)
  have hkeep (a : Nat) (ha : 208 ≤ a) (hb : a < 1088) : ¬ bgsTopStageWrites a := by
    unfold bgsTopStageWrites topScratch
    omega
  refine ⟨t, _, (((Segment.ordinary h hu).trans huv).trans hvw).trans hwt, ?_,
    ⟨hpt, htl, hta, htr, hseed', hti, hto, hrand', htpath, ?_, ?_, ?_, ?_, hctr', hmask', ?_⟩⟩
  · obtain ⟨h0, h1, h2, h3⟩ := roundsCost_full
    obtain ⟨hv0, hv1, hv2, hv3⟩ := hcv
    obtain ⟨hw0, hw1, hw2, hw3⟩ := hcw
    obtain ⟨ht0, ht1, ht2, ht3⟩ := hct
    exact ⟨by change 118 + cv.steps + cw.steps + ct.steps ≤ _; omega,
      by change 160 + cv.cycles + cw.cycles + ct.cycles ≤ _; omega,
      by change 0 + cv.blocks + cw.blocks + ct.blocks = _; omega,
      by change 0 + cv.calls + cw.calls + ct.calls = _; omega⟩
  · intro j
    have hh := j.isLt
    have hsmall : 208 + 112 * j.val + 8 < 1088 := by omega
    exact hft.node (hsmall.trans (by decide)) (hkeep _ (by omega) (by omega)) (hkeep _ (by omega) hsmall)
      (by
        have hg := (hsav (widenRound j)).guard
        rw [round6Guard] at hg
        exact hg)
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    have hr : i.val ≠ 7 := by omega
    have hD : R2a.Spec.bgsDepth i.val = 6 := by simp only [R2a.Spec.bgsDepth, if_neg hr]
    have hd : 5 - j.val < R2a.Spec.bgsDepth (widenRound i).val := by
      change 5 - j.val < R2a.Spec.bgsDepth i.val
      rw [hD]
      omega
    have haddr : bgsEdgeDst (roundSigBase (widenRound i)) (widenRound i).val (5 - j.val) =
        224 + 112 * i.val + 16 * j.val := by
      change 208 + 112 * i.val + 16 * (R2a.Spec.bgsDepth i.val - (5 - j.val)) = _
      rw [hD]
      omega
    have hsmall : 224 + 112 * i.val + 16 * j.val + 8 < 1088 := by omega
    exact hft.node (hsmall.trans (by decide)) (hkeep _ (by omega) (by omega)) (hkeep _ (by omega) hsmall)
      (by simpa only [haddr, round6Edge] using (hsav (widenRound i)).edges (5 - j.val) hd)
  · have hg := (hsav 7).guard
    rw [round5Guard] at hg
    exact hft.node (a := 992) (by decide) (by decide) (by decide) hg
  · intro j
    have hj := j.isLt
    have hd : 4 - j.val < R2a.Spec.bgsDepth (7 : Fin 8).val := by change 4 - j.val < 5; omega
    have haddr : bgsEdgeDst (roundSigBase 7) (7 : Fin 8).val (4 - j.val) = 1008 + 16 * j.val := by
      change 992 + 16 * (5 - (4 - j.val)) = _
      omega
    have hsmall : 1008 + 16 * j.val + 8 < 1088 := by omega
    exact hft.node (hsmall.trans (by decide)) (hkeep _ (by omega) (by omega)) (hkeep _ (by omega) hsmall)
      (by simpa only [haddr, round5Edge] using (hsav 7).edges (4 - j.val) hd)
  · intro l
    have hl := l.isLt
    have hsmall : 0x2410 + 8 * l.val < 0x2430 := by omega
    have hnat := hsmall.trans (by decide : 0x2430 < 2 ^ 64)
    exact (hft _ hnat (by unfold bgsTopStageWrites topScratch; omega)).trans
      ((hfw _ hnat (by unfold bgsRoundsWrites guardScratch; omega)).trans
        ((hf _ hnat (by dsimp [writes, zeroWrites]; omega)).trans (hmasks l)))

end ShrincsGolfCandidate.V3.SignBgsStage
