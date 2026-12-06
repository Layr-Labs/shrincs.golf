import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevelSetup
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeRow

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevels

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner (levels levelsCost)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevelSetup (guard baseHeader)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (capBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame no_stores slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgDigit (digitAddr)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
set_option maxErrors 8

theorem depth_le (r : Fin 12) : rowDepth r.val ≤ 4 := by fin_cases r <;> decide

theorem cap_le (r : Fin 12) (d : Nat) (hd : d ≤ 4) : rowCap r.val d ≤ 12 := by
  fin_cases r <;> interval_cases d <;> decide

theorem prefix_nat (r : Fin 12) (j : Nat) (hj : j ≤ 5) :
    (prefixSlot r j).toNat = 0x2000 + 24 * (prefixOffset r + j) := by
  have h : prefixOffset r ≤ 45 := by fin_cases r <;> decide
  exact bv_ofNat_toNat_of_lt (by omega)

theorem prefix_bounds (r : Fin 12) (j : Nat)
    (hj : j < rowDepth r.val + guard r) :
    SlotValid (prefixSlot r j) ∧ 0x2000 ≤ (prefixSlot r j).toNat ∧
      (prefixSlot r j).toNat + 24 ≤ 0x2498 := by
  have h := prefix_before_top r j hj
  have hwidth : rowDepth r.val + guard r ≤ 5 := by fin_cases r <;> decide
  rw [prefix_nat r j (by omega)]
  constructor
  · unfold SlotValid
    rw [prefix_nat r j (by omega)]
    unfold MEMORY_BYTES
    omega
  · omega

theorem sibling_bound (r : Fin 12) (d leaf : Nat) (hd : d < rowDepth r.val)
    (hl : leaf < 2 ^ rowDepth r.val) : sibling r.val d leaf < 2 ^ (d + 1) := by
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [← pow_add, show d + 1 + (rowDepth r.val - 1 - d) = rowDepth r.val by omega]
  · exact Nat.one_lt_two_pow (by omega)

structure Data (s : MachineState) (r : Fin 12) (o ow leaf : Nat) (digit : Nat → Nat)
    (ta : Word) : Prop where
  pos : s.getMem digest = ta
  multiplier : s.getMem 0xfff178#64 = 0x1800000000#64
  mergeBase : s.getMem 0xfff180#64 = baseHeader 16 r.val o
  edgeBase : s.getMem 0xfff188#64 = baseHeader 12 r.val o
  digits : s.getMem 0xfff190#64 = digitAddr r.val 0
  caps : s.getMem 0xfff198#64 = capBase r
  guarded : s.getMem 0xfff1a0#64 = BitVec.ofNat 64 (guard r)
  savedDepth : s.getMem 0xfff1a8#64 = BitVec.ofNat 64 (rowDepth r.val)
  saved : s.getMem 0xfff1b0#64 = prefixSlot r 0
  leafBase : s.getMem 0xfff1b8#64 = digest + BitVec.ofNat 64 r.val
  mask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64
  selected : s.getMem 0xfff1e0#64 = BitVec.ofNat 64 ow
  digestMem : s.getMem 0xfff1e8#64 = digest
  owner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o
  leafByte : s.getByte (leafAddr r.val) = BitVec.ofNat 8 leaf
  capByte : ∀ j < rowDepth r.val, s.getByte (capBase r + BitVec.ofNat 64 j) = BitVec.ofNat 8 (rowCap r.val j)
  digitByte : ∀ j < rowDepth r.val, s.getByte (digitAddr r.val j) = BitVec.ofNat 8 (digit j)

structure Ready (s : MachineState) (r : Fin 12) (o ow d leaf : Nat) (digit : Nat → Nat)
    (ta : Word) : Prop where
  pc : s.pc = 0x2ee0#64
  stack : s.getReg .x2 = treeStack
  remaining : s.getReg .x10 = BitVec.ofNat 64 d
  depth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val)
  answer : s.getReg .x20 = 0x1180#64
  digestReg : s.getReg .x24 = digest
  data : Data s r o ow leaf digit ta

abbrev scratch : List (Nat × Nat) := hashFrame ++ [(0xfff168, 0xfff170), (0xfff178, 0xfff3d8)]

abbrev frame (r : Fin 12) (d : Nat) (track : Prop) [Decidable track] : List (Nat × Nat) :=
  scratch ++ if track then
    [((prefixSlot r (guard r)).toNat, (prefixSlot r (guard r + d)).toNat)] else []

private theorem outside_start {a : Word} (h : a.toNat < 0xfff1c0 ∨
    0xfff1d0 ≤ a.toNat ∧ a.toNat < 0xfff1d8 ∨ 0xfff1e0 ≤ a.toNat) :
    ∀ rg ∈ SignBgsRunLevelSetup.setupFrame, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat := by
  simp only [SignBgsRunLevelSetup.setupFrame, List.mem_cons, List.not_mem_nil, or_false]
  rintro rg (rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;> omega

private theorem outside_edge {p a : Word} {track : Prop} [Decidable track]
    (hlo : 0x2000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x2498)
    (h : 0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff1f8 ∨ 0xfff3d8 ≤ a.toNat) :
    ∀ rg ∈ SignBgsRunEdgeRow.frame p track, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat := by
  by_cases ht : track <;>
    simp only [SignBgsRunEdgeRow.frame, SignBgsRunEdgeWalk.scratch, hashFrame, ht, if_true,
      if_false, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] <;>
    (rintro rg (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;> omega)

private theorem outside_merge {a : Word}
    (h : a.toNat < 0x1000 ∨ 0x11a0 ≤ a.toNat ∧ a.toNat < 0xfff258 ∨ 0xfff3d8 ≤ a.toNat) :
    ∀ rg ∈ SignBgsRunMergeRow.frame, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat := by
  simp only [SignBgsRunMergeRow.frame, hashFrame, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro rg (rfl | rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;> omega

private theorem keep_start_node {s t : MachineState} {j : Nat} {x : NodeC} (hj : j < 16)
    (hx : SlotAt s (nodeSlot j) x) (hm : MemEqOutside SignBgsRunLevelSetup.setupFrame s t) :
    SlotAt t (nodeSlot j) x := by
  have hn : (nodeSlot j).toNat = 0xfff258 + 24 * j := bv_ofNat_toNat_of_lt (by omega)
  apply slot_frame (SignBgsRunLeafStore.nodeSlot_valid j hj) hx hm
  simp [SignBgsRunLevelSetup.setupFrame, hn]
  omega

private def LevelPost (s : MachineState) (r : Fin 12) (o ow d leaf : Nat)
    (digit : Nat → Nat) (ta : Word) (t : MachineState)
    (x : (Fin (2 ^ d) → NodeC) × NodeC) (c : ExecCost) : Prop :=
  Ready t r o ow d leaf digit ta ∧
        (∀ j, SlotAt t (nodeSlot j.val) (x.1 j)) ∧
        (o = ow → SlotAt t (prefixSlot r (d + guard r)) x.2) ∧
        MemEqOutside ((SignBgsRunLevelSetup.setupFrame ++
          SignBgsRunEdgeRow.frame (prefixSlot r (d + guard r)) (o = ow)) ++
          SignBgsRunMergeRow.frame) s t ∧
        c.cycles ≤ 38000 ∧ c.blocks = levelCost r.val d ∧ c.calls = levelCost r.val d

private theorem run_one (s : MachineState) (r : Fin 12) (o ow d leaf : Nat)
    (digit : Nat → Nat) (ta : Word) (xs : Fin (2 ^ (d + 1)) → NodeC)
    (ho : o < 256) (how : ow < 256) (hd : d < rowDepth r.val) (hl : leaf < 2 ^ rowDepth r.val)
    (hdig : digit d ≤ rowCap r.val d)
    (hs : Ready s r o ow (d + 1) leaf digit ta)
    (hx : ∀ j, SlotAt s (nodeSlot j.val) (xs j)) :
    SimRun signImage s (level ta r.val o d leaf (digit d) (o == ow) xs) 9400
      (LevelPost s r o ow d leaf digit ta) := by
  have hd' : d < 4 := by have := depth_le r; omega
  have hwidth : 2 ^ (d + 1) ≤ 16 := pow_le_pow_right₀ (by decide) (by omega : d + 1 ≤ 4)
  have hwidth' : 2 ^ d ≤ 8 := pow_le_pow_right₀ (by decide) (by omega : d ≤ 3)
  let p := prefixSlot r (d + guard r)
  obtain ⟨hp, hlo, hhi⟩ := prefix_bounds r (d + guard r) (by omega)
  obtain ⟨hb, hbpc, hbreg, hbmem⟩ := SignBgsRunLevelSetup.branch s (d + 1) (by omega) hs.pc hs.remaining
  let v := SignBgsRunLevelSetup.branchBlock.res.toState s
  have hinputs : SignBgsRunLevelSetup.Inputs v r o d leaf := by
    refine ⟨hbpc.trans (if_neg (by omega)), (hbreg _ (by decide)).trans hs.stack,
      (hbreg _ (by decide)).trans hs.remaining, (hbreg _ (by decide)).trans hs.depth,
      (hbreg _ (by decide)).trans hs.answer, (hbreg _ (by decide)).trans hs.digestReg,
      (hbmem _).trans hs.data.multiplier, (hbmem _).trans hs.data.edgeBase,
      (hbmem _).trans hs.data.digits, (hbmem _).trans hs.data.caps, (hbmem _).trans hs.data.guarded,
      (hbmem _).trans hs.data.saved, (hbmem _).trans hs.data.leafBase, ?_⟩
    unfold MachineState.getByte
    rw [hbmem]
    exact hs.data.leafByte
  have hcap : v.getByte (capBase r + BitVec.ofNat 64 d) = BitVec.ofNat 8 (rowCap r.val d) := by
    unfold MachineState.getByte
    rw [hbmem]
    exact hs.data.capByte d hd
  obtain ⟨u, hstart, hcur, hptr, hshift, hlevel, hstartMem⟩ :=
    SignBgsRunLevelSetup.start v r o d leaf ta ho hd hl hcap (cap_le r d (by omega))
      ((hbmem _).trans hs.data.pos) hinputs
  have hm0 := (no_stores hbmem _).trans hstartMem
  have hm0' (a : Word) (ha : a.toNat < 0xfff1c0 ∨
      0xfff1d0 ≤ a.toNat ∧ a.toNat < 0xfff1d8 ∨ 0xfff1e0 ≤ a.toNat) :
      u.getMem a = s.getMem a := hm0 _ (outside_start ha)
  have hAddr : 0xfff3d8 ≤ (alignToDword (digitAddr r.val d)).toNat := by
    fin_cases r <;> interval_cases d <;> decide
  have hAccess : accessValid (digitAddr r.val d) 1 = true := by
    fin_cases r <;> interval_cases d <;> decide
  have hDigit : SignBgsRunEdgeFirst.Digit u o ow (digit d) (digitAddr r.val d) := by
    refine ⟨(hm0' _ (by decide)).trans hs.data.owner, (hm0' _ (by decide)).trans hs.data.selected,
      hptr, ?_⟩
    unfold MachineState.getByte
    rw [hm0' _ (by right; right; omega)]
    exact hs.data.digitByte d hd
  have hnodes (j : Fin (2 ^ (d + 1))) : SlotAt u (nodeSlot j.val) (xs j) :=
    keep_start_node (by have := j.isLt; omega) (hx j) hm0
  let k := 2 ^ (d + 1) * 540
  let m := 2 ^ d * 68
  have hEdge := SignBgsRunEdgeRow.run u r.val o ow d leaf (digit d) p ta (digitAddr r.val d) xs
    r.isLt ho how hd' (sibling_bound r d leaf hd hl) (cap_le r d (by omega)) hdig hAccess hAddr
    hp hlo (by dsimp [p]; omega) hcur hDigit ((hm0' _ (by decide)).trans hs.data.digestMem) hnodes
  have hrun : SimRun signImage s (level ta r.val o d leaf (digit d) (o == ow) xs)
      ((2 + 33 + k) + (10 + m + 5)) (LevelPost s r o ow d leaf digit ta) := by
    unfold level
    refine (SimRun.steps_then (hb.trans hstart) hEdge).bind_accumulate (m₂ := 10 + m + 5) ?_
    rintro w ends c ⟨c', ⟨hw, hwNodes, hwSaved, hwm, hwcy, hwb, hwa⟩, _, rfl⟩ _
    have hwm' (a : Word) (ha : 0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff1f8 ∨ 0xfff3d8 ≤ a.toNat) :
        w.getMem a = u.getMem a := hwm _ (outside_edge hlo hhi ha)
    obtain ⟨hmerge, hmergeCur, _, hmergeMem⟩ :=
      SignBgsRunLevelSetup.start_merge w r o d ta ho hd' (hw.pc.trans (if_neg (Nat.lt_irrefl _)))
        hw.stack hw.answer hw.posReg hw.pos
        ((hwm' _ (by decide)).trans ((hm0' _ (by decide)).trans hs.data.mergeBase))
        ((hwm' _ (by decide)).trans hshift) ((hwm' _ (by decide)).trans hlevel)
        ((hwm' _ (by decide)).trans ((hm0' _ (by decide)).trans hs.data.mask))
    let z := SignBgsRunLevelSetup.mergeBlock.res.toState w
    have hz (j : Fin (2 ^ (d + 1))) : SlotAt z (nodeSlot j.val) (ends j).2 := by
      obtain ⟨ha, hb, hc⟩ := hwNodes j
      exact ⟨(hmergeMem _).trans ha, (hmergeMem _).trans hb, (hmergeMem _).trans hc⟩
    change SimRun signImage w (mergeRow ta r.val o d ends >>=
      pure ∘ (fun parents => (parents, (cell ends (sibling r.val d leaf)).1))) _ _
    try rw [← map_eq_bind_pure_comp]
    refine ((SimRun.steps_then hmerge (SignBgsRunMergeRow.run_row z r.val o d ta ends r.isLt ho hd'
      hmergeCur hz)).map (fun parents => (parents, (cell ends (sibling r.val d leaf)).1))).then_steps_var
      (M := 5) ?_
    rintro q x c₁ ⟨ys, ⟨c₂, ⟨hq, hqNodes, hqm, hqcy, hqb, hqa⟩, _, rfl⟩, rfl⟩ _
    have hqMem (a : Word) (ha : a.toNat < 0x1000 ∨
        0x11a0 ≤ a.toNat ∧ a.toNat < 0xfff258 ∨ 0xfff3d8 ≤ a.toNat) :
        q.getMem a = w.getMem a := (hqm _ (outside_merge ha)).trans (hmergeMem _)
    obtain ⟨hadv, hpc, hsp, hdepth, hrem, hans, hreg, hmem⟩ :=
      SignBgsRunLevelSetup.advance q r o d ta hd' hq hq.stack
        ((hqMem _ (by decide)).trans ((hwm' _ (by decide)).trans ((hm0' _ (by decide)).trans hs.data.savedDepth)))
    let t := SignBgsRunLevelSetup.advanceBlock.res.toState (SignBgsRunMergeRow.test.res.toState q)
    have hkeep (a : Word) (ha : 0xfff178 ≤ a.toNat ∧ a.toNat < 0xfff1c0 ∨
        a.toNat = 0xfff1d0 ∨ 0xfff1e0 ≤ a.toNat ∧ a.toNat < 0xfff1f8 ∨ 0xfff3d8 ≤ a.toNat) :
        t.getMem a = s.getMem a :=
      (hmem _).trans ((hqMem _ (by omega)).trans ((hwm' _ (by omega)).trans (hm0' _ (by omega))))
    have hkByte (a : Word) (ha : 0xfff3d8 ≤ (alignToDword a).toNat) :
        t.getByte a = s.getByte a := by
      unfold MachineState.getByte
      rw [hkeep _ (.inr (.inr (.inr ha)))]
    have hdata : Data t r o ow leaf digit ta := by
      refine ⟨(hkeep _ (by decide)).trans hs.data.pos,
        (hkeep _ (by decide)).trans hs.data.multiplier, (hkeep _ (by decide)).trans hs.data.mergeBase,
        (hkeep _ (by decide)).trans hs.data.edgeBase, (hkeep _ (by decide)).trans hs.data.digits,
        (hkeep _ (by decide)).trans hs.data.caps, (hkeep _ (by decide)).trans hs.data.guarded,
        (hkeep _ (by decide)).trans hs.data.savedDepth, (hkeep _ (by decide)).trans hs.data.saved,
        (hkeep _ (by decide)).trans hs.data.leafBase, (hkeep _ (by decide)).trans hs.data.mask,
        (hkeep _ (by decide)).trans hs.data.selected, (hkeep _ (by decide)).trans hs.data.digestMem,
        (hkeep _ (by decide)).trans hs.data.owner, (hkByte _ (by fin_cases r <;> decide)).trans hs.data.leafByte,
        ?_, ?_⟩
      · intro j hj
        have hj' : j < 4 := by have := depth_le r; omega
        exact (hkByte _ (by fin_cases r <;> interval_cases j <;> decide)).trans (hs.data.capByte j hj)
      · intro j hj
        have hj' : j < 4 := by have := depth_le r; omega
        exact (hkByte _ (by fin_cases r <;> interval_cases j <;> decide)).trans (hs.data.digitByte j hj)
    refine ⟨5, 5, t, le_rfl, hadv, ⟨hpc, hsp, hrem, hdepth, hans, hreg, hdata⟩, ?_, ?_,
      ((hm0.append hwm).append ((no_stores hmergeMem _).trans hqm)).trans (no_stores hmem _), ?_, ?_, ?_⟩
    · intro j
      obtain ⟨ha, hb, hc⟩ := hqNodes j
      exact ⟨(hmem _).trans ha, (hmem _).trans hb, (hmem _).trans hc⟩
    · intro he
      have hh := slot_frame hp (hwSaved he) ((no_stores hmergeMem _).trans hqm)
        (by simp [SignBgsRunMergeRow.frame, hashFrame]; omega)
      exact ⟨(hmem _).trans hh.1, (hmem _).trans hh.2.1, (hmem _).trans hh.2.2⟩
    · simp only [ExecCost.add]; omega
    · simp [ExecCost.add, hwb, hqb, levelCost]
    · simp [ExecCost.add, hwa, hqa, levelCost]
  exact hrun.conseq (by dsimp [k, m]; omega) (fun _ _ _ h _ => h)

private theorem keep_top_prefix {s t : MachineState} {r : Fin 12} {d : Nat} {x : NodeC}
    {track : Prop} [Decidable track] (hd : d < rowDepth r.val)
    (hx : SlotAt s (prefixSlot r (d + guard r)) x) (hm : MemEqOutside (frame r d track) s t) :
    SlotAt t (prefixSlot r (d + guard r)) x := by
  obtain ⟨hp, hlo, hhi⟩ := prefix_bounds r (d + guard r) (by omega)
  apply slot_frame hp hx hm
  by_cases ht : track <;>
    simp only [frame, scratch, hashFrame, ht, if_true, if_false, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] <;>
    (rintro rg (rfl | rfl | rfl | rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;>
      first | omega | exact Or.inr (by rw [Nat.add_comm]))

private theorem widen_one {s t : MachineState} {r : Fin 12} {d : Nat}
    {track : Prop} [Decidable track] (hd : d < rowDepth r.val)
    (hm : MemEqOutside ((SignBgsRunLevelSetup.setupFrame ++
      SignBgsRunEdgeRow.frame (prefixSlot r (d + guard r)) track) ++ SignBgsRunMergeRow.frame) s t) :
    MemEqOutside (frame r (d + 1) track) s t := by
  have hd' := depth_le r
  have hg : guard r ≤ 1 := by unfold SignBgsRunLevelSetup.guard; split <;> decide
  have hprefix (he : track) :
      ∃ b ∈ frame r (d + 1) track,
        b.1 ≤ (prefixSlot r (d + guard r)).toNat ∧
        (prefixSlot r (d + guard r)).toNat + 24 ≤ b.2 := by
    refine ⟨((prefixSlot r (guard r)).toNat, (prefixSlot r (guard r + (d + 1))).toNat),
      by simp [frame, he], ?_, ?_⟩
    · simp only [Prod.fst]
      rw [prefix_nat r (guard r) (by omega), prefix_nat r (d + guard r) (by omega)]
      omega
    · simp only [Prod.snd]
      rw [prefix_nat r (guard r + (d + 1)) (by omega), prefix_nat r (d + guard r) (by omega)]
      omega
  apply widen_frame hm
  intro rg hrg
  by_cases he : track <;>
    simp only [SignBgsRunLevelSetup.setupFrame, SignBgsRunEdgeRow.frame, SignBgsRunEdgeWalk.scratch,
      SignBgsRunMergeRow.frame, hashFrame, he, if_true, if_false, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hrg
  · rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hprefix he
      | exact ⟨(0xfff178, 0xfff3d8), by simp [frame, scratch, hashFrame], by decide, by decide⟩
      | exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨(0xfff178, 0xfff3d8), by simp [frame, scratch, hashFrame], by decide, by decide⟩
      | exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩

private theorem widen_lower {s t : MachineState} {r : Fin 12} {d : Nat}
    {track : Prop} [Decidable track] (hd : d < rowDepth r.val)
    (hm : MemEqOutside (frame r d track) s t) : MemEqOutside (frame r (d + 1) track) s t := by
  have hd' := depth_le r
  have hg : guard r ≤ 1 := by unfold SignBgsRunLevelSetup.guard; split <;> decide
  apply widen_frame hm
  intro rg hrg
  rw [List.mem_append] at hrg
  rcases hrg with hrg | hrg
  · exact ⟨_, List.mem_append_left _ hrg, le_rfl, le_rfl⟩
  · by_cases ht : track
    · simp only [if_pos ht, List.mem_singleton] at hrg
      subst rg
      refine ⟨((prefixSlot r (guard r)).toNat, (prefixSlot r (guard r + (d + 1))).toNat),
        by simp [frame, ht], le_rfl, ?_⟩
      simp only [Prod.snd]
      rw [prefix_nat r (guard r + d) (by omega), prefix_nat r (guard r + (d + 1)) (by omega)]
      omega
    · simp [ht] at hrg

/-- Descend through the in-place levels and exit with the root at slot zero. -/
theorem run (s : MachineState) (r : Fin 12) (o ow d leaf : Nat)
    (digit : Nat → Nat) (ta : Word) (xs : Fin (2 ^ d) → NodeC)
    (ho : o < 256) (how : ow < 256) (hd : d ≤ rowDepth r.val) (hl : leaf < 2 ^ rowDepth r.val)
    (hdig : ∀ j < rowDepth r.val, digit j ≤ rowCap r.val j)
    (hs : Ready s r o ow d leaf digit ta)
    (hx : ∀ j, SlotAt s (nodeSlot j.val) (xs j)) :
    SimRun signImage s (levels ta r.val o leaf digit (o == ow) d xs) (d * 9400 + 2)
      (fun t x c => t.pc = 0x3144#64 ∧ t.getReg .x2 = treeStack ∧ SlotAt t (nodeSlot 0) x.1 ∧
        (o = ow → ∀ j : Fin d, SlotAt t (prefixSlot r (j.val + guard r)) (x.2 j)) ∧
        MemEqOutside (frame r d (o = ow)) s t ∧ c.cycles ≤ d * 38000 + 2 ∧
        c.blocks = levelsCost r.val d ∧ c.calls = levelsCost r.val d) := by
  induction d generalizing s with
  | zero =>
    obtain ⟨hstep, hpc, hreg, hm⟩ := SignBgsRunLevelSetup.branch s 0 (by decide) hs.pc hs.remaining
    refine (SimRun.of_steps_val (xs 0, Fin.elim0) hstep).conseq le_rfl ?_
    rintro t x c ⟨rfl, rfl, rfl⟩ _
    obtain ⟨h0, h1, h2⟩ := hx 0
    exact ⟨hpc, (hreg .x2 (by decide)).trans hs.stack,
      ⟨(hm _).trans h0, (hm _).trans h1, (hm _).trans h2⟩, fun _ j => Fin.elim0 j,
      no_stores hm _, le_rfl, rfl, rfl⟩
  | succ d ih =>
    simp only [levels]
    rw [show (d + 1) * 9400 + 2 = 9400 + (d * 9400 + 2) by omega]
    refine (run_one s r o ow d leaf digit ta xs ho how (by omega) hl (hdig d (by omega)) hs hx).bind_accumulate (m₂ := d * 9400 + 2) ?_
    rintro u ⟨parents, savedNode⟩ c₁ ⟨hu, hnodes, hprefix, hm₁, hcy₁, hb₁, ha₁⟩ _
    have hrun := ih u parents (by omega) hu hnodes
    change SimRun signImage u (levels ta r.val o leaf digit (o == ow) d parents >>=
      pure ∘ (fun (x : NodeC × (Fin d → NodeC)) => (x.1, (Fin.snoc x.2 savedNode : Fin (d + 1) → NodeC)))) _ _
    try rw [← map_eq_bind_pure_comp]
    refine (hrun.map (fun (x : NodeC × (Fin d → NodeC)) => (x.1, (Fin.snoc x.2 savedNode : Fin (d + 1) → NodeC)))).conseq le_rfl ?_
    rintro t x c₂ ⟨⟨root, prefixes⟩, ⟨hpc, hsp, hroot, hsave, hm₂, hcy₂, hb₂, ha₂⟩, rfl⟩ _
    refine ⟨hpc, hsp, hroot, ?_, (widen_one (by omega) hm₁).trans (widen_lower (by omega) hm₂),
      ?_, ?_, ?_⟩
    · intro he j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last, Fin.val_last] using keep_top_prefix (by omega) (hprefix he) hm₂
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hsave he i
    · simp only [ExecCost.add]; omega
    · simp [ExecCost.add, levelsCost, hb₁, hb₂]
    · simp [ExecCost.add, levelsCost, ha₁, ha₂]

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevels
