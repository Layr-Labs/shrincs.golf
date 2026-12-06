import ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase
import ShrincsGolfCandidate.F139_2846.Machine.SignTopMerge
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeaf

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec (AllQueriesBounded)
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)
open ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignTopHeap
open ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase
open ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren (ChildArgs)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase (callClobbers bigStack_lt parentStack)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem seed_keep {s t : MachineState} {sp k i : Nat} (h : Frame sp k i s t)
    (hsp : 0x6000 + 64 * k + 1024 ≤ sp) (a : Word) (ha : a.toNat < 0x1000) :
    t.getMem a = s.getMem a := by
  refine h a (.inl ha) (.inl (by omega)) ?_
  rintro ⟨d, _, hl, _⟩
  omega

private theorem saved_keep {s t caller : MachineState} {sp k i : Nat} (h : Frame sp k i s t)
    (p : Word) (hp : StackValid p) (hsp : p.toNat = sp) (hb : (i + 1) * 2 ^ k ≤ 512)
    (hs : SavedAt s p caller) : SavedAt t p caller := by
  intro j
  rw [h _ ?_ ?_ ?_, hs j]
  · have := hp.1
    right
    rw [stackAddress hp (by have := j.isLt; omega)]
    omega
  · right
    rw [stackAddress hp (by have := j.isLt; omega)]
    omega
  · rintro ⟨d, hd, hc⟩
    have := (row_in_cache hc (bound_row hd hb)).2
    rw [stackAddress hp (by have := j.isLt; omega)] at this
    have := hp.1
    omega

private theorem move_left_cache {u v w : MachineState} {k i sp : Nat}
    (l : SignTreeCache.Tree) (hl : CacheAt u k (2 * i) l)
    (hm : v.mem = u.mem) (hw : Frame sp k (2 * i + 1) v w) (hi : 0 < i)
    (hb : (2 * i + 1) * 2 ^ k ≤ 512) (hsp : 0x6000 + 64 * k + 1024 ≤ sp) :
    CacheAt w k (2 * i) l := by
  intro d hd j hj
  apply node_at_of_frame (hl d hd j hj)
  intro n hn
  have hn' : n < 16 := by omega
  have hrow := cache_contains (i := 2 * i) hj n hn'
  have hbound := bound_row (show k - d ≤ k by omega) hb
  have hidx : 2 * i * 2 ^ (k - d) + j < 512 := by
    rw [Nat.add_mul, Nat.one_mul] at hbound
    omega
  have haddr := cacheAddress_toNat hidx n hn'
  have ⟨ha, ha'⟩ := row_in_cache hrow hbound
  have hw' := hw _ (.inr (by rw [haddr]; omega)) (.inl (by rw [haddr]; omega))
    (by rw [haddr]; exact left_outside_right hi hrow)
  exact hw'.trans (by simp only [MachineState.getMem, hm])

private theorem keep_child_cache {s t : MachineState} {k i : Nat} (right : Bool)
    (x : SignTreeCache.Tree) (hc : CacheAt s k (2 * i + right.toNat) x)
    (hm : MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0), cacheRange i] s t)
    (hi : 0 < i) (hb : (2 * i + right.toNat + 1) * 2 ^ k ≤ 512) :
    CacheAt t k (2 * i + right.toNat) x := by
  intro d hd j hj
  apply node_at_of_frame (hc d hd j hj)
  intro n hn
  have hn' : n < 16 := by omega
  have hrow := cache_contains (i := 2 * i + right.toNat) hj n hn'
  have hbound := bound_row (show k - d ≤ k by omega) hb
  have hidx : (2 * i + right.toNat) * 2 ^ (k - d) + j < 512 := by
    rw [Nat.add_mul, Nat.one_mul] at hbound
    omega
  have haddr := cacheAddress_toNat hidx n hn'
  have ⟨ha, _⟩ := row_in_cache hrow hbound
  apply hm
  intro r hr
  rw [haddr]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr (by simp; omega)
  · exact .inr (by simp; omega)
  · by_cases h : 0x4000 + 16 * i ≤ 0x4000 + 16 * ((2 * i + right.toNat) * 2 ^ (k - d) + j) + n
    · right
      by_contra! h'
      apply outside_parent hi right hrow
      exact ⟨by simpa only [pow_zero, Nat.mul_one] using h, by
        simp only [pow_zero, Nat.mul_one] at h' ⊢
        change _ < 0x4010 + 16 * i at h'
        omega⟩
    · exact .inl (Nat.lt_of_not_ge h)

private theorem budget (k bound slack extra : Nat) (hs : slack ≤ bound) (he : extra ≤ slack) :
    (bound * 2 ^ k - slack) + (bound * 2 ^ k - slack) + extra ≤ bound * 2 ^ (k + 1) - slack := by
  have hp : 1 ≤ (2 : Nat) ^ k := Nat.succ_le_of_lt (by positivity)
  have hb : slack ≤ bound * 2 ^ k := by
    exact hs.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left bound hp)
  rw [pow_succ, ← Nat.mul_assoc]
  generalize bound * 2 ^ k = m at hb ⊢
  omega

private theorem childBudget (k : Nat) :
    20 + steps k + (9 + steps k + 65) ≤ steps (k + 1) := by
  have h := budget k 60_000 1000 94 (by decide) (by decide)
  change steps k + steps k + 94 ≤ steps (k + 1) at h
  omega

private theorem cycleBudget (k c₀ c₁ : Nat) (h₀ : c₀ ≤ cycles k) (h₁ : c₁ ≤ cycles k) :
    (20 + c₀) + ((9 + c₁) + 203) ≤ cycles (k + 1) := by
  have h := budget k 501_000 1000 232 (by decide) (by decide)
  change cycles k + cycles k + 232 ≤ cycles (k + 1) at h
  omega

private abbrev otherClobbers := callClobbers ++ restored

private theorem regOutside (r : Reg) (hr : r ∉ callClobbers) (hr' : r ∉ restored) :
    r ∉ otherClobbers := by
  simpa only [otherClobbers, List.mem_append, not_or] using And.intro hr hr'

attribute [local irreducible] SignTreeCache.build WotsSignIdeal.leaf steps cycles

/-- Refine the layer-3 postorder routine using a WOTS leaf call, preserving the
    stack and all cache entries outside the subtree it builds. -/
theorem subtree (hLeaf : LeafRun) (seed : Node) (k idx i sp : Nat) (s : MachineState)
    (hk : k ≤ 8) (hl : (idx + 1) * 2 ^ k ≤ 256) (hi : 0 < i) (hb : (i + 1) * 2 ^ k ≤ 512)
    (hlo : 0x6000 + 64 * k + 1024 ≤ sp) (hhi : sp ≤ MEMORY_BYTES) (ha : sp % 8 = 0)
    (harg : ChildArgs s (BitVec.ofNat 64 sp) k i (idx * 2 ^ k) (s.getReg .x1))
    (h0 : s.getMem 0#64 = seed.1) (h1 : s.getMem 8#64 = seed.2) :
    SimRun signImage s (SignTreeCache.build seed 3 0#64 k idx) (steps k) (Post s sp k i) := by
  induction k generalizing idx i sp s with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hl hb harg
    exact leafCase hLeaf s seed idx i sp (by omega) (by omega) (by omega) hhi ha harg h0 h1
  | succ k ih =>
    let m := sp - 64
    let p := BitVec.ofNat 64 m
    let first := idx * 2 ^ (k + 1)
    have hpow : 0 < (2 : Nat) ^ k := by positivity
    have hfirstL : 2 * idx * 2 ^ k = first := by simp only [first, pow_succ]; ring
    have hfirstR : (2 * idx + 1) * 2 ^ k = first + 2 ^ k := by simp only [first, pow_succ]; ring
    have hidxR : (2 * idx + 1 + 1) * 2 ^ k ≤ 256 := by
      convert hl using 1
      rw [pow_succ]
      ring
    have hidxL : (2 * idx + 1) * 2 ^ k ≤ 256 :=
      (Nat.mul_le_mul_right _ (by omega)).trans hidxR
    have hright : first + 2 ^ k < 256 := by
      rw [← hfirstR]
      rw [Nat.add_mul, Nat.one_mul] at hidxR
      omega
    have hfirst : first < 256 := by omega
    have hiR : (2 * i + 1 + 1) * 2 ^ k ≤ 512 := by
      convert hb using 1
      rw [pow_succ]
      ring
    have hiL : (2 * i + 1) * 2 ^ k ≤ 512 :=
      (Nat.mul_le_mul_right _ (by omega)).trans hiR
    have hi' : i < 256 := by
      have h := Nat.mul_le_mul_left (i + 1) (show 2 ≤ 2 ^ (k + 1) from
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k + 1))
      omega
    have hchildLo : 0x6000 + 64 * k + 1024 ≤ m := by dsimp [m]; omega
    have hchildHi : m ≤ MEMORY_BYTES := by dsimp [m]; omega
    have hchildA : m % 8 = 0 := by dsimp [m]; omega
    have hp := subStackValid sp (by omega) hhi ha
    have hpNat : p.toNat = m := bv_ofNat_toNat_of_lt
      (by have := bigStack_lt sp hhi; dsimp [m]; omega)
    have hpSp : s.getReg .x2 = p + 64#64 := harg.sp.trans (parentStack sp (by omega))
    obtain ⟨u, hsu, huPc, huSp, huI, huF, huSaved, huReg, huMem⟩ :=
      enter s p (BitVec.ofNat 64 (k + 1)) hp hpSp harg.pc harg.height
    have hnonzero : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro he
      have hn := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega)] at hn
      exact Nat.succ_ne_zero k hn
    have huPc' : u.pc = 0x15d8#64 := by
      change u.pc = (if BitVec.ofNat 64 (k + 1) = 0#64 then 0x1684#64 else 0x15d8#64) at huPc
      rwa [if_neg hnonzero] at huPc
    obtain ⟨v, huv, hvArg, hvH, hvI, hvK, hvReg, hvMem⟩ :=
      SignTopChildren.left u p k i first (by omega) hi' huPc' 
        huSp ((huReg .x10 (by decide)).trans harg.height) (huI.trans harg.index) (huF.trans harg.leaf)
    have hvSeed (a : Word) (hn : a.toNat < 0x1000) : v.getMem a = s.getMem a := by
      rw [MachineState.getMem, hvMem, ← MachineState.getMem, huMem a]
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      exact .inl (by simp only [Prod.fst, hpNat]; dsimp [m]; omega)
    have hvArg' : ChildArgs v p k (2 * i) (2 * idx * 2 ^ k) (v.getReg .x1) := by
      rw [hfirstL, hvArg.returnAddr]
      exact hvArg
    have hLeft := ih (2 * idx) (2 * i) m v (by omega) hidxL (by omega) hiL hchildLo hchildHi
      hchildA hvArg' ((hvSeed _ (by decide)).trans h0) ((hvSeed _ (by decide)).trans h1)
    have hLeftRun := SimRun.steps_then (hsu.trans huv) hLeft
    rw [SignTreeCache.build]
    refine (hLeftRun.bind_accumulate (P := Post s sp (k + 1) i)
      (m₂ := 9 + steps k + 65) ?_).conseq (childBudget k) (fun _ _ _ hp _ => hp)
    rintro t left cL ⟨c₀, ht, _, rfl⟩ _
    have htPc : t.pc = 0x15f8#64 := by rw [ht.pc, hvArg.returnAddr]; rfl
    have htFirst := (ht.regs .x9 (by decide)).trans ((hvReg .x9 (by decide)).trans (huF.trans harg.leaf))
    have htI := (ht.regs .x8 (by decide)).trans ((hvReg .x8 (by decide)).trans (huI.trans harg.index))
    obtain ⟨w, htw, hwArg, hwLo, hwHi, hwReg, hwMem⟩ :=
      SignTopChildren.right t p k i first left.root (by omega) hi' hright htPc
        ((ht.regs .x2 (by decide)).trans hvArg.sp) ((ht.regs .x20 (by decide)).trans hvK)
        ((ht.regs .x19 (by decide)).trans hvI) htFirst ht.low ht.high
    have hwArg' : ChildArgs w p k (2 * i + 1) ((2 * idx + 1) * 2 ^ k) (w.getReg .x1) := by
      rw [hfirstR, hwArg.returnAddr]
      exact hwArg
    have hwSeed (a : Word) (hn : a.toNat < 0x1000) : w.getMem a = s.getMem a :=
      (show w.getMem a = t.getMem a by simp only [MachineState.getMem, hwMem]).trans
        ((seed_keep ht.mem hchildLo a hn).trans (hvSeed a hn))
    have hRight := ih (2 * idx + 1) (2 * i + 1) m w (by omega) hidxR (by omega) hiR hchildLo hchildHi
      hchildA hwArg' ((hwSeed _ (by decide)).trans h0) ((hwSeed _ (by decide)).trans h1)
    refine (SimRun.steps_then htw hRight).bind_accumulate (m₂ := 65) ?_
    rintro z right cR ⟨c₁, hz, _, rfl⟩ _
    have hzPc : z.pc = 0x161c#64 := by rw [hz.pc, hwArg.returnAddr]; rfl
    have hvSaved : SavedAt v p s := fun j => by simpa only [SavedAt, MachineState.getMem, hvMem] using huSaved j
    have htSaved := saved_keep ht.mem p hp hpNat hiL hvSaved
    have hwSaved : SavedAt w p s := fun j => by simpa only [SavedAt, MachineState.getMem, hwMem] using htSaved j
    have hzSaved := saved_keep hz.mem p hp hpNat hiR hwSaved
    have hzI := (hz.regs .x8 (by decide)).trans ((hwReg .x8 (by decide)).trans htI)
    have hzF := (hz.regs .x9 (by decide)).trans ((hwReg .x9 (by decide)).trans htFirst)
    have hzH := (hz.regs .x18 (by decide)).trans ((hwReg .x18 (by decide)).trans
      ((ht.regs .x18 (by decide)).trans hvH))
    have hMerge := SignTopMerge.merge_return z s p (k + 1) first i left.root right.root
      hk hfirst (by omega) hp hzPc ((hz.regs .x2 (by decide)).trans hwArg.sp) hzSaved hzI hzH hzF
      ((hz.regs .x21 (by decide)).trans hwLo) ((hz.regs .x22 (by decide)).trans hwHi) hz.low hz.high
    rw [show first / 2 ^ (k + 1) = idx from Nat.mul_div_cancel _ (by positivity)] at hMerge
    refine (hMerge.map (fun a => join k left right (loNodeM a))).conseq le_rfl ?_
    rintro y cache cM ⟨a, ⟨hyPc, hySp, hyRoot, hyLo, hyHi, hySaved, hyReg, hyMem, rfl⟩, rfl⟩ _
    have hLeftAt := move_left_cache left ht.cache hwMem hz.mem hi hiL hchildLo
    have hLeftKeep := keep_child_cache false left hLeftAt hyMem hi hiL
    have hRightKeep := keep_child_cache true right hz.cache hyMem hi hiR
    refine ⟨hyPc, hyLo, hyHi, ?_, ?_, cache_join y k i left right _ hLeftKeep hRightKeep hyRoot, ?_⟩
    · apply restoredCallee s y (hySp.trans hpSp.symm) hySaved
      intro r hr hr'
      have hkeep := regOutside r hr hr'
      have hmy : r ∉ SignTopMerge.returnClobbers := fun hm => hkeep (reg_mem_of_subset (by decide) hm)
      have hmw : r ∉ [.x1, .x10, .x11, .x12, .x21, .x22] := fun hm =>
        hkeep (reg_mem_of_subset (by decide) hm)
      have hmv : r ∉ [.x1, .x10, .x11, .x12, .x18, .x19, .x20] := fun hm =>
        hkeep (reg_mem_of_subset (by decide) hm)
      have hmu : r ∉ [.x2, .x8, .x9] := fun hm => hr' (reg_mem_of_subset (by decide) hm)
      exact (hyReg r hmy).trans ((hz.regs r hr).trans ((hwReg r hmw).trans
        ((ht.regs r hr).trans ((hvReg r hmv).trans (huReg r hmu)))))
    · intro a hq hs hc
      have hstack : a.toNat < m - (64 * k + 1024) ∨ m ≤ a.toNat := by dsimp [m]; omega
      have hm₀ := huMem a (by
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        simp only [Prod.fst, Prod.snd, hpNat, m]
        omega)
      have hm₁ := ht.mem a hq hstack (fun h => hc (child k i a.toNat false h))
      have hm₂ := hz.mem a hq hstack (fun h => hc (child k i a.toNat true h))
      have hm₃ := hyMem a (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rcases hq with h | h <;> [left; right] <;> simp only [Prod.fst, Prod.snd] <;> omega
        · rcases hq with h | h <;> [left; right] <;> simp only [Prod.fst, Prod.snd] <;> omega
        · by_cases hn : a.toNat < (cacheRange i).1
          · exact .inl hn
          · right
            by_contra! hh
            exact hc (own _ _ _ (Nat.le_of_not_gt hn) hh))
      have hmV : v.getMem a = u.getMem a := by simp only [MachineState.getMem, hvMem]
      have hmW : w.getMem a = t.getMem a := by simp only [MachineState.getMem, hwMem]
      exact hm₃.trans (hm₂.trans (hmW.trans (hm₁.trans (hmV.trans hm₀))))
    · exact cycleBudget k c₀.cycles c₁.cycles ht.time hz.time

/-- The up-front XMSS call builds the height-eight cache, including both half
    roots. Its height-zero calls are supplied by the WOTS leaf refinement. -/
theorem xmss_tree_spec_of_leaf (hLeaf : LeafRun) (seed : Node) (sp : Nat) (s : MachineState)
    (hlo : 0x6000 + 64 * 8 + 1024 ≤ sp) (hhi : sp ≤ MEMORY_BYTES) (ha : sp % 8 = 0)
    (harg : ChildArgs s (BitVec.ofNat 64 sp) 8 1 0 (s.getReg .x1))
    (h₀ : s.getMem 0#64 = seed.1) (h₁ : s.getMem 8#64 = seed.2) :
    SimRun signImage s (SignTreeCache.build seed 3 0#64 8 0) (steps 8)
      (fun t cache c => Post s sp 8 1 t cache c ∧ c.cycles < 2_000_000_000) ∧
    AllQueriesBounded (SignTreeCache.build seed 3 0#64 8 0) ∧
    (∀ h : Hash, qBlocks h (SignTreeCache.build seed 3 0#64 8 0) = 357_887 ∧
      Spec.hashCalls h (SignTreeCache.build seed 3 0#64 8 0) = 356_607 ∧
      ∀ i < 2, (evalWithAnswerFn h (SignTreeCache.build seed 3 0#64 8 0)).node 7 i =
        Spec.topHalfF h seed i) := by
  refine ⟨?_, SignTreeCache.build_bounded seed 3 0#64 8 0, ?_⟩
  · refine (subtree hLeaf seed 8 0 1 sp s (by decide) (by decide) (by decide)
      (by decide) hlo hhi ha harg h₀ h₁).conseq le_rfl ?_
    intro t cache c ht _
    exact ⟨ht, ht.time.trans_lt (by unfold cycles; decide)⟩
  · intro h
    obtain ⟨hb, hc⟩ := SignTreeCache.top_cost h seed
    refine ⟨hb, hc, ?_⟩
    intro i hi
    simpa only [Nat.zero_mul, Nat.zero_add, Spec.topHalfF] using
      SignTreeCache.eval_node h seed 3 0#64 8 0 7 i (by decide) hi

/-- The signer constructs both cached half roots using its RV64 WOTS leaf routine. -/
theorem xmss_tree_spec (seed : Node) (sp : Nat) (s : MachineState)
    (hlo : 0x6000 + 64 * 8 + 1024 ≤ sp) (hhi : sp ≤ MEMORY_BYTES) (ha : sp % 8 = 0)
    (harg : ChildArgs s (BitVec.ofNat 64 sp) 8 1 0 (s.getReg .x1))
    (h₀ : s.getMem 0#64 = seed.1) (h₁ : s.getMem 8#64 = seed.2) :
    SimRun signImage s (SignTreeCache.build seed 3 0#64 8 0) (steps 8)
      (fun t cache c => Post s sp 8 1 t cache c ∧ c.cycles < 2_000_000_000) ∧
    AllQueriesBounded (SignTreeCache.build seed 3 0#64 8 0) ∧
    (∀ h : Hash, qBlocks h (SignTreeCache.build seed 3 0#64 8 0) = 357_887 ∧
      Spec.hashCalls h (SignTreeCache.build seed 3 0#64 8 0) = 356_607 ∧
      ∀ i < 2, (evalWithAnswerFn h (SignTreeCache.build seed 3 0#64 8 0)).node 7 i =
        Spec.topHalfF h seed i) :=
  xmss_tree_spec_of_leaf SignWotsLeaf.run seed sp s hlo hhi ha harg h₀ h₁

end ShrincsGolfCandidate.F139_2846.Machine.SignTopTree
