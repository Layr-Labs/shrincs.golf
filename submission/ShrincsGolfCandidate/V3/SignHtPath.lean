import ShrincsGolfCandidate.V3.SignHtRefinement

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon SignHtRefinement
open R2a.Requests R2a.Digits R2a.BgsCode R2aSigner R2aHtLayout

attribute [local irreducible] R2a.Spec.findCtrAux R2a.Spec.findCtrSteps R2a.Spec.findWotsCtrF
  R2a.Spec.xmssNodeF R2a.Spec.xmssRootF R2a.Spec.xmssAuthF R2a.Spec.wotsChainF R2a.Spec.v3SignHtLayerF

def htRootAt (h : Hash) (seed : Node) (idx : Nat) (l : Fin 4) : BitVec 256 :=
  R2a.Spec.xmssRootF h seed l (R2a.Spec.htTreeAddr idx l)

def htChild (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) : Fin 4 → BitVec 256
  | ⟨0, _⟩ => bgs
  | ⟨1, _⟩ => htRootAt h seed idx 0
  | ⟨2, _⟩ => htRootAt h seed idx 1
  | ⟨3, _⟩ => htRootAt h seed idx 2

def htChoice (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) (l : Fin 4) : Option (R2a.Spec.HtLayerSig l) :=
  (R2a.Spec.v3SignHtLayerF h seed idx l (htChild h seed bgs idx l)).map Prod.fst

/-- The selected counter determines the layer result. -/
theorem htChoice_none (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) (l : Fin 4) :
    htChoice h seed bgs idx l = none ↔ R2a.Spec.findWotsCtrF h l (R2a.Spec.htLeafIdx idx l) (R2a.Spec.htTreeAddr idx l) (htChild h seed bgs idx l) (R2a.Spec.htTargetF h seed l (R2a.Spec.htTreeAddr idx l) (R2a.Spec.htLeafIdx idx l)) = none := by
  unfold htChoice R2a.Spec.v3SignHtLayerF
  dsimp only
  cases searchEq : R2a.Spec.findWotsCtrF h l (R2a.Spec.htLeafIdx idx l) (R2a.Spec.htTreeAddr idx l) (htChild h seed bgs idx l) (R2a.Spec.htTargetF h seed l (R2a.Spec.htTreeAddr idx l) (R2a.Spec.htLeafIdx idx l)) <;>
    dsimp only [R2a.Spec.htTargetF] at searchEq <;> simp [searchEq,Bind.bind,Option.bind,Pure.pure]

theorem htChoice_pair (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) (l : Fin 4) :
    R2a.Spec.v3SignHtLayerF h seed idx l (htChild h seed bgs idx l) =
      (htChoice h seed bgs idx l).map (fun ls => (ls, htRootAt h seed idx l)) := by
  unfold htChoice R2a.Spec.v3SignHtLayerF
  dsimp only
  cases searchEq : R2a.Spec.findWotsCtrF h l (R2a.Spec.htLeafIdx idx l) (R2a.Spec.htTreeAddr idx l) (htChild h seed bgs idx l) (R2a.Spec.htTargetF h seed l (R2a.Spec.htTreeAddr idx l) (R2a.Spec.htLeafIdx idx l)) <;> dsimp only [R2a.Spec.htTargetF] at searchEq <;> simp only [searchEq] <;> rfl

private theorem htTrials_le (h : Hash) (seed : Node) (idx : Nat) (l : Fin 4) (n : BitVec 256) : htTrials h seed idx l n ≤ 8388608 := by
  unfold htTrials
  have bound (p : Nat → Bool) (fuel i : Nat) : R2a.Spec.findCtrSteps p fuel i ≤ fuel := by
    induction fuel generalizing i with
    | zero => rw [R2a.Spec.findCtrSteps]
    | succ k ih =>
      rw [R2a.Spec.findCtrSteps]
      split
      · omega
      · have hb := ih (i + 1)
        omega
  exact (bound _ _ _).trans (by fin_cases l <;> decide)


/-- Spec-side call count of a completed hypertree tree (the prepass sibling leaf included):
`N (L w + 2) - 1` for `N, L, w` of each layer. -/
def specLayerCalls : Fin 4 → Nat := ![666623, 970751, 666623, 392447]

theorem layer_calls (l : Fin 4) : extraCalls l + htDetCalls l = specLayerCalls l := by
  fin_cases l <;> decide

private theorem htLayerChoice_steps (h : Hash) (s : MachineState) (idx : Fin (HT_TOTAL_TREES)) (l : Fin 4)
    (seed : Node) (bgs : BitVec 256) (hs : HtLayerInput l.val (BitVec.ofNat 64 (idx.val / 2 ^ R2a.Spec.layerShift l))
      seed (htChild h seed bgs idx.val l) s) (htop : wotsTopWord s l = 0) :
    let tries := htTrials h seed idx.val l (htChild h seed bgs idx.val l)
    ∃ t c, Segment h s t c ∧ Frame s t (layerWrites l) ∧ c.steps ≤ 3000000000 ∧ c.cycles ≤ 6000000000 ∧
      match htChoice h seed bgs idx.val l with
      | none => t.pc = 0x1c90 ∧ c.blocks = extraBlocks l + tries ∧ c.calls = extraCalls l + tries
      | some ls => HtLayerInput (l.val + 1) (R2a.Spec.htTreeAddr idx.val l) seed (htRootAt h seed idx.val l) t ∧
        HtLayerStored l ls t ∧ c.blocks = extraBlocks l + tries + htDetBlocks l ∧
          c.calls = extraCalls l + tries + htDetCalls l := by
  obtain ⟨t, c, ht, hf, he⟩ := htLayer_steps h s idx l seed (htChild h seed bgs idx.val l) hs htop
  have hmax := htTrials_le h seed idx.val l (htChild h seed bgs idx.val l)
  rw [htChoice_pair] at he
  refine ⟨t, c, ht, hf, ?_⟩
  cases hc : htChoice h seed bgs idx.val l with
  | none =>
    rw [hc] at he
    obtain ⟨hp, hs, hy, hb, hq⟩ := he
    exact ⟨by omega, by omega, hp, hb, hq⟩
  | some ls =>
    rw [hc] at he
    obtain ⟨hn, hw, hs, hy, hb, hq⟩ := he
    exact ⟨by omega, by omega, hn, hw, hb, hq⟩

private theorem htSigRange (l : Fin 4) : 0x440 ≤ htSignatureBase l ∧
    htSignatureBase l + 16 * (htL l + htH l) ≤ 0xbe0 := by fin_cases l <;> decide

private theorem htSigDisjoint (j i : Fin 4) (hne : j ≠ i) :
    htSignatureBase j + 16 * (htL j + htH j) ≤ htSignatureBase i ∨
    htSignatureBase i + 16 * (htL i + htH i) ≤ htSignatureBase j := by
  fin_cases j <;> fin_cases i <;> first | decide | exact False.elim (hne rfl)

private theorem HtLayerStored.preserved {s t : MachineState} {j : Fin 4} {ls : R2a.Spec.HtLayerSig j}
    {writes : Nat → Prop} (ht : HtLayerStored j ls s) (hf : Frame s t writes)
    (ho : ∀ a, htSignatureBase j ≤ a → a < htSignatureBase j + 16 * (htL j + htH j) → ¬ writes a)
    (hc : ¬ writes (0x23e0 + 8 * j.val)) (hm : ¬ writes (0x2410 + 8 * j.val)) : HtLayerStored j ls t := by
  have hj := j.isLt
  have hb := (htSigRange j).2
  refine ⟨?_, ?_,
    (hf _ ((show 0x2410 + 8 * j.val < 0x2430 by omega).trans (by decide)) hm).trans ht.top,
    (hf _ ((show 0x23e0 + 8 * j.val < 0x2400 by omega).trans (by decide)) hc).trans ht.counter⟩
  · intro i
    have hi := i.isLt
    exact hf.node ((show htSignatureBase j + 16 * i.val + 8 < 0xbe0 by omega).trans (by decide))
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega)) (ht.wots i)
  · intro i
    have hi := i.isLt
    exact hf.node ((show htSignatureBase j + 16 * htL j + 16 * i.val + 8 < 0xbe0 by omega).trans (by decide))
      (ho _ (by omega) (by omega)) (ho _ (by omega) (by omega)) (ht.auth i)

private theorem HtLayerStored.afterLayer {s t : MachineState} {j i : Fin 4} {ls : R2a.Spec.HtLayerSig j}
    (hs : HtLayerStored j ls s) (hf : Frame s t (layerWrites i)) (hne : j ≠ i) : HtLayerStored j ls t := by
  have hdisj := htSigDisjoint j i hne
  have hri := htSigRange i
  have hrj := htSigRange j
  have hi := i.isLt
  have hj := j.isLt
  have hneq : j.val ≠ i.val := fun h => hne (Fin.ext h)
  apply HtLayerStored.preserved hs hf
  · intro a ha hb
    unfold layerWrites layerBodyWrites
    omega
  · unfold layerWrites layerBodyWrites
    omega
  · unfold layerWrites layerBodyWrites
    omega

abbrev htPathWrites (a : Nat) : Prop := 0x440 ≤ a ∧ a < 0xbe0 ∨ 0x2000 ≤ a ∧ a < 0x23d8 ∨
    0x23e0 ≤ a ∧ a < 0x2400 ∨ 0x2410 ≤ a ∧ a < 0x2430 ∨
    0x2478 ≤ a ∧ a < 0x24e8 ∨ 0x3800 ≤ a ∧ a < 0x9000 ∨ 0x10000 ≤ a ∧ a < 0x10068

private theorem layerPathFrame {s t : MachineState} {i : Fin 4} (hf : Frame s t (layerWrites i)) : Frame s t htPathWrites := by
  apply hf.weaken
  intro a ha
  have hi := i.isLt
  have hb := htSigRange i
  unfold layerWrites layerBodyWrites at ha
  unfold htPathWrites
  omega

private def combineLayers (a : R2a.Spec.HtLayerSig 0) (b : R2a.Spec.HtLayerSig 1)
    (c : R2a.Spec.HtLayerSig 2) (d : R2a.Spec.HtLayerSig 3) : (l : Fin 4) → R2a.Spec.HtLayerSig l
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private theorem combineLayers_stored {t : MachineState}
    {a : R2a.Spec.HtLayerSig 0} {b : R2a.Spec.HtLayerSig 1} {c : R2a.Spec.HtLayerSig 2} {d : R2a.Spec.HtLayerSig 3}
    (h0 : HtLayerStored 0 a t) (h1 : HtLayerStored 1 b t) (h2 : HtLayerStored 2 c t) (h3 : HtLayerStored 3 d t) :
    ∀ l, HtLayerStored l (combineLayers a b c d l) t := by
  intro l
  fin_cases l
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private def pathResult (chosen : (l : Fin 4) → Option (R2a.Spec.HtLayerSig l)) : Option ((l : Fin 4) → R2a.Spec.HtLayerSig l) := do
  let a ← chosen 0
  let b ← chosen 1
  let c ← chosen 2
  let d ← chosen 3
  pure (combineLayers a b c d)

def pathCalls (chosen : (l : Fin 4) → Option (R2a.Spec.HtLayerSig l)) (tries detCalls : Fin 4 → Nat) : Nat :=
  tries 0 + match chosen 0 with
  | none => 0
  | some _ => detCalls 0 + tries 1 + match chosen 1 with
    | none => 0
    | some _ => detCalls 1 + tries 2 + match chosen 2 with
      | none => 0
      | some _ => detCalls 2 + tries 3 + match chosen 3 with
        | none => 0
        | some _ => detCalls 3

def pathBlocks (c detBlocks : Fin 4 → Nat) : Nat :=
  detBlocks 0 + detBlocks 1 + detBlocks 2 + detBlocks 3 + c 0 + c 1 + c 2 + c 3

def htPathCallsWith (chosen : (l : Fin 4) → Option (R2a.Spec.HtLayerSig l)) (tries : Fin 4 → Nat) : Nat :=
  pathCalls chosen tries specLayerCalls

def htPathBlocksWith (tries : Fin 4 → Nat) : Nat :=
  pathBlocks (fun l => extraBlocks l + tries l) htDetBlocks

def htPathResult (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) : Option ((l : Fin 4) → R2a.Spec.HtLayerSig l) :=
  pathResult (htChoice h seed bgs idx)

def htPathCalls (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) : Nat :=
  htPathCallsWith (htChoice h seed bgs idx) (fun l => htTrials h seed idx l (htChild h seed bgs idx l))

def htPathBlocks (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) : Nat :=
  htPathBlocksWith (fun l => htTrials h seed idx l (htChild h seed bgs idx l))

set_option maxHeartbeats 1500000 in
private theorem htPathCore (h : Hash) (s : MachineState) (ready : Fin 5 → MachineState → Prop)
    (hstart : ready 0 s) (htop : ∀ l, wotsTopWord s l = 0) (tcount bcount : Fin 4 → Nat)
    (chosen : (l : Fin 4) → Option (R2a.Spec.HtLayerSig l))
    (stepMax cycleMax : Nat) (detBlocks detCalls : Fin 4 → Nat)
    (layer : ∀ (u : MachineState) (l : Fin 4), ready l.castSucc u → wotsTopWord u l = 0 →
      ∃ v c, Segment h u v c ∧ Frame u v (layerWrites l) ∧ c.steps ≤ stepMax ∧ c.cycles ≤ cycleMax ∧
        match chosen l with
        | none => v.pc = 0x1c90 ∧ c.blocks = bcount l ∧ c.calls = tcount l
        | some ls => ready l.succ v ∧ HtLayerStored l ls v ∧
            c.blocks = bcount l + detBlocks l ∧ c.calls = tcount l + detCalls l)
    (done : ∀ u, ready 4 u → ∃ t, Segment h u t ⟨3, 3, 0, 0⟩ ∧ t.pc = 0x1b94 ∧ Frame u t (fun _ => False)) :
    ∃ t c, Segment h s t c ∧ c.steps ≤ 4 * stepMax + 3 ∧ c.cycles ≤ 4 * cycleMax + 3 ∧
      c.blocks ≤ pathBlocks bcount detBlocks ∧ c.calls = pathCalls chosen tcount detCalls ∧
      Frame s t htPathWrites ∧
      match pathResult chosen with
      | none => t.pc = 0x1c90
      | some layers => t.pc = 0x1b94 ∧ ∀ l, HtLayerStored l (layers l) t := by
  have keepMask {u v : MachineState} {i j : Fin 4} (hf : Frame u v (layerWrites i)) (hne : j ≠ i)
      (hm : wotsTopWord u j = 0) : wotsTopWord v j = 0 := by
    have hi := i.isLt
    have hj := j.isLt
    have hneq : j.val ≠ i.val := fun h => hne (Fin.ext h)
    exact (hf _ ((show 0x2410 + 8 * j.val < 0x2430 by omega).trans (by decide)) (by
      have := htSigRange i
      unfold layerWrites layerBodyWrites
      omega)).trans hm
  obtain ⟨s0, c0, h0, hf0, hsa0, hcb0, he0⟩ := layer s 0 hstart (htop 0)
  have hframe0 := layerPathFrame hf0
  cases e0 : chosen 0 with
  | none =>
    rw [e0] at he0
    obtain ⟨hp0, hblocks0, hcalls0⟩ := he0
    refine ⟨s0, _, h0, ?_, ?_, ?_, ?_, hframe0, ?_⟩
    · omega
    · omega
    · dsimp only [Cost.add, pathBlocks]
      rw [hblocks0]
      omega
    · simp only [hcalls0, pathCalls, e0, Nat.add_zero]
      try ac_rfl
    · simpa only [pathResult, Bind.bind, Option.bind, e0] using hp0
  | some ls0 =>
    rw [e0] at he0
    obtain ⟨hs0, hsig0, hblocks0, hcalls0⟩ := he0
    obtain ⟨s1, c1, h1, hf1, hsa1, hcb1, he1⟩ := layer s0 1 hs0 (keepMask hf0 (by decide) (htop 1))
    have hframe1 := hframe0.trans (layerPathFrame hf1)
    cases e1 : chosen 1 with
    | none =>
      rw [e1] at he1
      obtain ⟨hp1, hblocks1, hcalls1⟩ := he1
      refine ⟨s1, _, (h0.trans h1), ?_, ?_, ?_, ?_, hframe1, ?_⟩
      · dsimp only [Cost.add]; omega
      · dsimp only [Cost.add]; omega
      · dsimp only [Cost.add, pathBlocks]
        rw [hblocks0, hblocks1]
        omega
      · simp only [Cost.add, hcalls0, hcalls1, pathCalls, e0, e1, Nat.add_zero, Nat.add_assoc]
        try ac_rfl
      · simpa only [pathResult, Bind.bind, Option.bind, e0, e1] using hp1
    | some ls1 =>
      rw [e1] at he1
      obtain ⟨hs1, hsig1, hblocks1, hcalls1⟩ := he1
      have hsig0 := HtLayerStored.afterLayer hsig0 hf1 (by decide)
      obtain ⟨s2, c2, h2, hf2, hsa2, hcb2, he2⟩ := layer s1 2 hs1 (keepMask hf1 (by decide) (keepMask hf0 (by decide) (htop 2)))
      have hframe2 := hframe1.trans (layerPathFrame hf2)
      cases e2 : chosen 2 with
      | none =>
        rw [e2] at he2
        obtain ⟨hp2, hblocks2, hcalls2⟩ := he2
        refine ⟨s2, _, ((h0.trans h1).trans h2), ?_, ?_, ?_, ?_, hframe2, ?_⟩
        · dsimp only [Cost.add]; omega
        · dsimp only [Cost.add]; omega
        · dsimp only [Cost.add, pathBlocks]
          rw [hblocks0, hblocks1, hblocks2]
          omega
        · simp only [Cost.add, hcalls0, hcalls1, hcalls2, pathCalls, e0, e1, e2, Nat.add_zero, Nat.add_assoc]
          try ac_rfl
        · simpa only [pathResult, Bind.bind, Option.bind, e0, e1, e2] using hp2
      | some ls2 =>
        rw [e2] at he2
        obtain ⟨hs2, hsig2, hblocks2, hcalls2⟩ := he2
        have hsig0 := HtLayerStored.afterLayer hsig0 hf2 (by decide)
        have hsig1 := HtLayerStored.afterLayer hsig1 hf2 (by decide)
        obtain ⟨s3, c3, h3, hf3, hsa3, hcb3, he3⟩ := layer s2 3 hs2
          (keepMask hf2 (by decide) (keepMask hf1 (by decide) (keepMask hf0 (by decide) (htop 3))))
        have hframe3 := hframe2.trans (layerPathFrame hf3)
        cases e3 : chosen 3 with
        | none =>
          rw [e3] at he3
          obtain ⟨hp3, hblocks3, hcalls3⟩ := he3
          refine ⟨s3, _, (((h0.trans h1).trans h2).trans h3), ?_, ?_, ?_, ?_, hframe3, ?_⟩
          · dsimp only [Cost.add]; omega
          · dsimp only [Cost.add]; omega
          · dsimp only [Cost.add, pathBlocks]
            rw [hblocks0, hblocks1, hblocks2, hblocks3]
            omega
          · simp only [Cost.add, hcalls0, hcalls1, hcalls2, hcalls3, pathCalls, e0, e1, e2, e3, Nat.add_zero, Nat.add_assoc]
            try ac_rfl
          · simpa only [pathResult, Bind.bind, Option.bind, e0, e1, e2, e3] using hp3
        | some ls3 =>
          rw [e3] at he3
          obtain ⟨hs3, hsig3, hblocks3, hcalls3⟩ := he3
          have hsig0 := HtLayerStored.afterLayer hsig0 hf3 (by decide)
          have hsig1 := HtLayerStored.afterLayer hsig1 hf3 (by decide)
          have hsig2 := HtLayerStored.afterLayer hsig2 hf3 (by decide)
          obtain ⟨t, ht, hp, hf⟩ := done s3 hs3
          refine ⟨_, _, (((h0.trans h1).trans h2).trans h3).trans ht, ?_, ?_, ?_, ?_,
            hframe3.trans (hf.weaken (fun _ hw => False.elim hw)), ?_⟩
          · dsimp only [Cost.add]; omega
          · dsimp only [Cost.add]; omega
          · dsimp only [Cost.add, pathBlocks]
            rw [hblocks0, hblocks1, hblocks2, hblocks3]
            omega
          · simp only [Cost.add, Nat.add_zero, hcalls0, hcalls1, hcalls2, hcalls3, pathCalls, e0, e1, e2, e3, Nat.add_assoc]
            try ac_rfl
          · simp only [pathResult, Bind.bind, Option.bind, e0, e1, e2, e3, Pure.pure]
            refine ⟨hp, ?_⟩
            have finish {j : Fin 4} {ls : R2a.Spec.HtLayerSig j} (h : HtLayerStored j ls s3) :
                HtLayerStored j ls t := HtLayerStored.preserved h hf (fun _ _ _ => by simp) (by simp) (by simp)
            exact combineLayers_stored (finish hsig0) (finish hsig1) (finish hsig2) (finish hsig3)


private def layerEntry (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) : Fin 5 → MachineState → Prop
  | ⟨0, _⟩ => HtLayerInput 0 (BitVec.ofNat 64 idx) seed bgs
  | ⟨1, _⟩ => HtLayerInput 1 (R2a.Spec.htTreeAddr idx 0) seed (htRootAt h seed idx 0)
  | ⟨2, _⟩ => HtLayerInput 2 (R2a.Spec.htTreeAddr idx 1) seed (htRootAt h seed idx 1)
  | ⟨3, _⟩ => HtLayerInput 3 (R2a.Spec.htTreeAddr idx 2) seed (htRootAt h seed idx 2)
  | ⟨4, _⟩ => HtLayerInput 4 (R2a.Spec.htTreeAddr idx 3) seed (htRootAt h seed idx 3)

/-- Run all four hypertree layers, stopping at the first exhausted grind. -/
theorem htPath (h : Hash) (s : MachineState) (idx : Fin HT_TOTAL_TREES) (seed : Node) (bgs : BitVec 256)
    (hs : HtLayerInput 0 (BitVec.ofNat 64 idx.val) seed bgs s)
    (htop : ∀ l, wotsTopWord s l = 0) :
    ∃ t c, Segment h s t c ∧ c.steps ≤ 12100000000 ∧ c.cycles ≤ 24100000000 ∧
      c.blocks ≤ htPathBlocks h seed bgs idx.val ∧ htPathCalls h seed bgs idx.val ≤ c.calls ∧
      Frame s t htPathWrites ∧
      match htPathResult h seed bgs idx.val with
      | none => t.pc = 0x1c90
      | some layers => t.pc = 0x1b94 ∧ ∀ l, HtLayerStored l (layers l) t := by
  let ready := layerEntry h seed bgs idx.val
  let tries := fun l => htTrials h seed idx.val l (htChild h seed bgs idx.val l)
  have runLayer (u : MachineState) (l : Fin 4) (hin : ready l.castSucc u) (hmask : wotsTopWord u l = 0) :
      ∃ v c, Segment h u v c ∧ Frame u v (layerWrites l) ∧ c.steps ≤ 3000000000 ∧ c.cycles ≤ 6000000000 ∧
        match htChoice h seed bgs idx.val l with
        | none => v.pc = 0x1c90 ∧ c.blocks = extraBlocks l + tries l ∧ c.calls = extraCalls l + tries l
        | some ls => ready l.succ v ∧ HtLayerStored l ls v ∧
          c.blocks = extraBlocks l + tries l + htDetBlocks l ∧ c.calls = extraCalls l + tries l + htDetCalls l := by
    have hl : HtLayerInput l.val (BitVec.ofNat 64 (idx.val / 2 ^ R2a.Spec.layerShift l))
        seed (htChild h seed bgs idx.val l) u := by
      fin_cases l
      · change HtLayerInput 0 (BitVec.ofNat 64 (idx.val / 1)) seed bgs u
        rw [Nat.div_one]
        exact hin
      · exact hin
      · exact hin
      · exact hin
    obtain ⟨v, c, hv, hf, hs, hy, he⟩ := htLayerChoice_steps h u idx l seed bgs hl hmask
    cases heq : htChoice h seed bgs idx.val l with
    | none =>
      rw [heq] at he
      exact ⟨v, c, hv, hf, hs, hy, he⟩
    | some ls =>
      rw [heq] at he
      obtain ⟨hn, hw, hb, hq⟩ := he
      exact ⟨v, c, hv, hf, hs, hy, by fin_cases l <;> exact hn, hw, hb, hq⟩
  have finish (u : MachineState) (hu : ready 4 u) :
      ∃ t, Segment h u t ⟨3, 3, 0, 0⟩ ∧ t.pc = 0x1b94 ∧ Frame u t (fun _ => False) := by
    have hready : HtLayerInput 4 (R2a.Spec.htTreeAddr idx.val 3) seed (htRootAt h seed idx.val 3) u := hu
    obtain ⟨hq, hp, hf⟩ := htDone_steps h u hready.pc hready.layerMem hready.outputBase
    exact ⟨_, hq, hp, hf⟩
  obtain ⟨t, c, hseg, hs', hy, hb, hq, hf, he⟩ :=
    htPathCore h s ready hs htop (fun l => extraCalls l + tries l) (fun l => extraBlocks l + tries l) (htChoice h seed bgs idx.val) 3000000000 6000000000 htDetBlocks htDetCalls runLayer finish
  have mono {chosen : (l : Fin 4) → Option (R2a.Spec.HtLayerSig l)} :
      pathCalls chosen tries specLayerCalls ≤ pathCalls chosen (fun l => extraCalls l + tries l) htDetCalls := by
    have e0 := layer_calls 0
    have e1 := layer_calls 1
    have e2 := layer_calls 2
    have e3 := layer_calls 3
    cases h0 : chosen 0 with
    | none =>
      simp only [pathCalls, h0]
      change tries 0 + 0 ≤ extraCalls 0 + tries 0 + 0
      omega
    | some _ =>
      cases h1 : chosen 1 with
      | none =>
        simp only [pathCalls, h0, h1]
        change tries 0 + (specLayerCalls 0 + tries 1 + 0) ≤
          extraCalls 0 + tries 0 + (htDetCalls 0 + (extraCalls 1 + tries 1) + 0)
        omega
      | some _ =>
        cases h2 : chosen 2 with
        | none =>
          simp only [pathCalls, h0, h1, h2]
          change tries 0 + (specLayerCalls 0 + tries 1 + (specLayerCalls 1 + tries 2 + 0)) ≤
            extraCalls 0 + tries 0 + (htDetCalls 0 + (extraCalls 1 + tries 1) +
              (htDetCalls 1 + (extraCalls 2 + tries 2) + 0))
          omega
        | some _ =>
          cases h3 : chosen 3 with
          | none =>
            simp only [pathCalls, h0, h1, h2, h3]
            change tries 0 + (specLayerCalls 0 + tries 1 +
              (specLayerCalls 1 + tries 2 + (specLayerCalls 2 + tries 3 + 0))) ≤
              extraCalls 0 + tries 0 + (htDetCalls 0 + (extraCalls 1 + tries 1) +
                (htDetCalls 1 + (extraCalls 2 + tries 2) + (htDetCalls 2 + (extraCalls 3 + tries 3) + 0)))
            omega
          | some _ =>
            simp only [pathCalls, h0, h1, h2, h3]
            change tries 0 + (specLayerCalls 0 + tries 1 +
              (specLayerCalls 1 + tries 2 + (specLayerCalls 2 + tries 3 + specLayerCalls 3))) ≤
              extraCalls 0 + tries 0 + (htDetCalls 0 + (extraCalls 1 + tries 1) +
                (htDetCalls 1 + (extraCalls 2 + tries 2) + (htDetCalls 2 + (extraCalls 3 + tries 3) + htDetCalls 3)))
            omega
  exact ⟨t,c,hseg,by omega,by omega,hb,mono.trans_eq hq.symm,hf,he⟩


theorem htPath_bind {α : Type} (h : Hash) (seed : Node) (root : BitVec 256) (n : Nat)
    (build : ((l : Fin 4) → R2a.Spec.HtLayerSig l) → α) :
    (do
      let (ls0, r0) ← R2a.Spec.v3SignHtLayerF h seed n ⟨0, by decide⟩ root
      let (ls1, r1) ← R2a.Spec.v3SignHtLayerF h seed n ⟨1, by decide⟩ r0
      let (ls2, r2) ← R2a.Spec.v3SignHtLayerF h seed n ⟨2, by decide⟩ r1
      let (ls3, _) ← R2a.Spec.v3SignHtLayerF h seed n ⟨3, by decide⟩ r2
      return build (fun l => match l with
        | ⟨0, _⟩ => ls0
        | ⟨1, _⟩ => ls1
        | ⟨2, _⟩ => ls2
        | ⟨3, _⟩ => ls3)) = (htPathResult h seed root n).map build := by
  have move (l : Fin 4) := htChoice_pair h seed root n l
  change (R2a.Spec.v3SignHtLayerF h seed n ⟨0, by decide⟩ (htChild h seed root n ⟨0, by decide⟩) >>= _) = _
  rw [move ⟨0, by decide⟩]
  cases h0 : htChoice h seed root n 0 with
  | none =>
    have h0e : htChoice h seed root n ⟨0, by decide⟩ = none := h0
    simp only [h0, htPathResult, pathResult, h0e,
      Option.map_none, Bind.bind, Option.bind]
  | some ls0 =>
    try rw [show htChoice h seed root n ⟨0, by decide⟩ = _ from h0]
    change (R2a.Spec.v3SignHtLayerF h seed n ⟨1, by decide⟩ (htChild h seed root n ⟨1, by decide⟩) >>= _) = _
    rw [move ⟨1, by decide⟩]
    cases h1 : htChoice h seed root n 1 with
    | none =>
      have h1e : htChoice h seed root n ⟨1, by decide⟩ = none := h1
      simp only [h1, htPathResult, pathResult, h0, h1e, Option.map_none, Bind.bind, Option.bind]
    | some ls1 =>
      try rw [show htChoice h seed root n ⟨1, by decide⟩ = _ from h1]
      change (R2a.Spec.v3SignHtLayerF h seed n ⟨2, by decide⟩ (htChild h seed root n ⟨2, by decide⟩) >>= _) = _
      rw [move ⟨2, by decide⟩]
      cases h2 : htChoice h seed root n 2 with
      | none =>
        have h2e : htChoice h seed root n ⟨2, by decide⟩ = none := h2
        simp only [h2, htPathResult, pathResult, h0, h1, h2e, Option.map_none, Bind.bind, Option.bind]
      | some ls2 =>
        try rw [show htChoice h seed root n ⟨2, by decide⟩ = _ from h2]
        change (R2a.Spec.v3SignHtLayerF h seed n ⟨3, by decide⟩ (htChild h seed root n ⟨3, by decide⟩) >>= _) = _
        rw [move ⟨3, by decide⟩]
        cases h3 : htChoice h seed root n 3
        all_goals
          have hh : htChoice h seed root n ⟨3, by decide⟩ = _ := h3
          simp only [htPathResult, pathResult, h0, h1, h2, h3, hh, Bind.bind, Option.bind, Pure.pure, Option.map_none, Option.map_some]
          all_goals rfl

def htGrindCallTail (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) : Nat :=
  let tries := fun l => htTrials h seed idx l (htChild h seed bgs idx l)
  let find := fun l => R2a.Spec.findCtrAux (R2a.Spec.wotsGrindF h seed idx l (htChild h seed bgs idx l)) (htGm l + 1) 0
  match find 0 with
  | none => 0
  | some _ => specLayerCalls 0 + tries 1 + match find 1 with
    | none => 0
    | some _ => specLayerCalls 1 + tries 2 + match find 2 with
      | none => 0
      | some _ => specLayerCalls 2 + tries 3 + match find 3 with
        | none => 0
        | some _ => specLayerCalls 3

theorem htPathCalls_eq_grind (h : Hash) (seed : Node) (bgs : BitVec 256) (idx : Nat) :
    htPathCalls h seed bgs idx =
      htTrials h seed idx 0 bgs + htGrindCallTail h seed bgs idx := by
  let find := fun l => R2a.Spec.findCtrAux (R2a.Spec.wotsGrindF h seed idx l (htChild h seed bgs idx l)) (htGm l + 1) 0
  let chosen := htChoice h seed bgs idx
  let tries := fun l => htTrials h seed idx l (htChild h seed bgs idx l)
  have stopped (l : Fin 4) : chosen l = none ↔ find l = none := by
    simpa only [find,R2a.Spec.findWotsCtrF_grind] using htChoice_none h seed bgs idx l
  have branch :
      (match chosen 0 with
      | none => 0
      | some _ => specLayerCalls 0 + tries 1 + match chosen 1 with
        | none => 0
        | some _ => specLayerCalls 1 + tries 2 + match chosen 2 with
          | none => 0
          | some _ => specLayerCalls 2 + tries 3 + match chosen 3 with
            | none => 0
            | some _ => specLayerCalls 3) = htGrindCallTail h seed bgs idx := by
    change _ = (match find 0 with
      | none => 0
      | some _ => specLayerCalls 0 + tries 1 + match find 1 with
        | none => 0
        | some _ => specLayerCalls 1 + tries 2 + match find 2 with
          | none => 0
          | some _ => specLayerCalls 2 + tries 3 + match find 3 with
            | none => 0
            | some _ => specLayerCalls 3)
    cases hc0 : chosen 0 with
    | none =>
      have hf0 := (stopped 0).mp hc0
      simp only [hf0]
    | some ls0 =>
      cases hf0 : find 0 with
      | none =>
        have bad := (stopped 0).mpr hf0
        rw [hc0] at bad
        contradiction
      | some ctr0 =>
        cases hc1 : chosen 1 with
        | none =>
          have hf1 := (stopped 1).mp hc1
          simp only [hf1]
        | some ls1 =>
          cases hf1 : find 1 with
          | none =>
            have bad := (stopped 1).mpr hf1
            rw [hc1] at bad
            contradiction
          | some ctr1 =>
            cases hc2 : chosen 2 with
            | none =>
              have hf2 := (stopped 2).mp hc2
              simp only [hf2]
            | some ls2 =>
              cases hf2 : find 2 with
              | none =>
                have bad := (stopped 2).mpr hf2
                rw [hc2] at bad
                contradiction
              | some ctr2 =>
                cases hc3 : chosen 3 with
                | none =>
                  have hf3 := (stopped 3).mp hc3
                  simp only [hf3]
                | some ls3 =>
                  cases hf3 : find 3 with
                  | none =>
                    have bad := (stopped 3).mpr hf3
                    rw [hc3] at bad
                    contradiction
                  | some ctr3 =>
                    rfl
  exact congrArg (tries 0 + ·) branch

/-- Express the post-FTS portion of the specification's call count using the hypertree path. -/
theorem signCallsF_of_fts (h : Hash) (sk : SecretKey) (msg : Message) (ctr : Nat)
    (hfound : R2a.Spec.findFtsCtrF h (saltNode (h (reqPrfMsg (R2a.Spec.skPrfOf sk) msg)))
      (saltCtr (h (reqPrfMsg (R2a.Spec.skPrfOf sk) msg))) msg = some ctr) :
    let r := saltNode (h (reqPrfMsg (R2a.Spec.skPrfOf sk) msg))
    let f := saltCtr (h (reqPrfMsg (R2a.Spec.skPrfOf sk) msg))
    let tries := R2a.Spec.findCtrSteps (fun k => hmsgAccept (h (reqHMsg f (foldSalt r k) msg))) (BGS_GM + 1) 0
    let d := decodeHMsg (h (reqHMsg f (foldSalt r ctr) msg))
    let root := R2a.Spec.bgsRootF h (R2a.Spec.skSeedOf sk) (BitVec.ofNat 64 d.treeIdx.val)
    R2a.Spec.signCallsF h sk msg = 1 + tries + 759551 + htPathCalls h (R2a.Spec.skSeedOf sk) root d.treeIdx.val := by
  let r := saltNode (h (reqPrfMsg (R2a.Spec.skPrfOf sk) msg))
  let f := saltCtr (h (reqPrfMsg (R2a.Spec.skPrfOf sk) msg))
  let tries := R2a.Spec.findCtrSteps (fun k => hmsgAccept (h (reqHMsg f (foldSalt r k) msg))) (BGS_GM + 1) 0
  let d := decodeHMsg (h (reqHMsg f (foldSalt r ctr) msg))
  let seed := R2a.Spec.skSeedOf sk
  let n := d.treeIdx.val
  let root := R2a.Spec.bgsRootF h seed (BitVec.ofNat 64 n)
  let first := htTrials h seed n 0 root
  let rest := htGrindCallTail h seed root n
  change R2a.Spec.signCallsF h sk msg = 1 + tries + 759551 + htPathCalls h seed root n
  rw [R2a.Spec.signCallsF, hfound, htPathCalls_eq_grind]
  change 1 + (tries + 759551 + first + rest) = 1 + tries + 759551 + (first + rest)
  omega

end ShrincsGolfCandidate.V3.SignHtPath
