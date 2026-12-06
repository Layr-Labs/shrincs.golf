import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStep

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStart (At)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStep (word stack)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStore (slot)
open private endpointsFrom from ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

set_option maxRecDepth 16000
set_option maxHeartbeats 600000

abbrev digits : Word := VerifyAccRankCall.digitsPtr
abbrev nodes (l : Fin 4) : Word := word (0x2000 + 24 * VerifyAccHtWotsCall.chainOffset l)
abbrev ranges : List (Nat × Nat) :=
  [(0x1000, 0x1320), ((stack - 8#64).toNat, (stack + 56#64).toNat)]

private theorem node_address (l : Fin 4) (c : Nat) :
    nodes l + word (24 * c) = word (0x2000 + 24 * (VerifyAccHtWotsCall.chainOffset l + c)) := by
  rw [nodes, bv_ofNat_add, Nat.mul_add, Nat.add_assoc]

structure Inputs (s : MachineState) (l : Fin 4) (digs : Fin (htL l) → Nat)
    (sigNodes : Fin (htL l) → NodeC) : Prop where
  digit : ∀ i, (s.getByte (digits + word i.val)).zeroExtend 64 = word (digs i)
  node : ∀ i, SlotAt s (nodes l + word (24 * i.val)) (sigNodes i)

private theorem digit_valid (c : Nat) (hc : c < 23) : accessValid (digits + word c) 1 = true := by
  rw [show digits = word 0xfdeeb1 from rfl, bv_ofNat_add]
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]
    change _ ≤ 2 ^ 24
    omega
  · exact Nat.mod_one _

private theorem nodes_valid (l : Fin 4) (c : Nat) (hc : c < 23) :
    SlotValid (nodes l + word (24 * c)) := by
  rw [node_address]
  have hl : VerifyAccHtWotsCall.chainOffset l ≤ 116 := by fin_cases l <;> decide
  unfold SlotValid
  rw [bv_ofNat_toNat_of_lt (by omega)]
  change 0x1320 ≤ _ ∧ _ % 8 = 0 ∧ _ + 24 ≤ 2 ^ 24
  omega

private abbrev inputFrameRanges : List (Nat × Nat) :=
  [(0x1000, 0x1320), ((stack - 8#64).toNat, VerifyStart.stack.toNat)]

private theorem Inputs.frame {s t : MachineState} {l digs sigNodes}
    (h : Inputs s l digs sigNodes) (hf : MemEqOutside inputFrameRanges s t) : Inputs t l digs sigNodes := by
  constructor
  · intro i
    have hi := i.isLt.trans_le (htL_le_23 l)
    rw [hf.getByte (by intro r hr; simp only [inputFrameRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) _
      (by
        intro r hr
        simp only [inputFrameRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [show digits = word 0xfdeeb1 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl
        · right; omega
        · right; change 0xfdee80 ≤ 0xfdeeb1 + i.val; omega)]
    exact h.digit i
  · intro i
    have hi := i.isLt.trans_le (htL_le_23 l)
    have hl : VerifyAccHtWotsCall.chainOffset l ≤ 116 := by fin_cases l <;> decide
    have he (off : Nat) (ho : off ≤ 16) :
        t.getMem (nodes l + word (24 * i.val) + word off) =
          s.getMem (nodes l + word (24 * i.val) + word off) := by
      apply hf
      intro r hr
      simp only [inputFrameRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [node_address, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | rfl
      · right; omega
      · left; change _ < 0xfdedd8; omega
    obtain ⟨h0, h1, h2⟩ := h.node i
    have hfirst : t.getMem (nodes l + word (24 * i.val)) = s.getMem (nodes l + word (24 * i.val)) := by
      simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using he 0 (by decide)
    exact ⟨hfirst.trans h0,
      (he 8 (by decide)).trans h1, (he 16 (by decide)).trans h2⟩

private abbrev newMask (mask : Word) (c : Nat) (a : NodeC) : Word :=
  (word (nodeCBit120 a) <<< c) ||| mask

private theorem slot_nat (i : Nat) (hi : i < 47) : (slot i).toNat = 0x11a0 + 8 * i :=
  bv_ofNat_toNat_of_lt (by omega)

private def StepPost (s : MachineState) (l : Fin 4) (lf c d : Nat) (tree mask : Word)
    (t : MachineState) (a : NodeC) (cost : ExecCost) : Prop :=
  At t l lf tree digits (nodes l) (c + 1) (newMask mask c a) ∧
  MemEqOutside ranges s t ∧
  t.getMem (slot (2 * c + 1)) = (wotsSlotWords a).1 ∧
  t.getMem (slot (2 * c + 2)) = (wotsSlotWords a).2 ∧
  (∀ i < 47, i ≠ 2 * c + 1 → i ≠ 2 * c + 2 → t.getMem (slot i) = s.getMem (slot i)) ∧
  cost.cycles ≤ 72 + 173 * d

private theorem step (s : MachineState) (l : Fin 4) (lf c d : Nat) (tree mask : Word) (node : NodeC)
    (hlf : lf < 4096) (hc : c < htL l) (hd : d < htW l)
    (h : At s l lf tree digits (nodes l) c mask)
    (hDigit : (s.getByte (digits + word c)).zeroExtend 64 = word d)
    (hNode : SlotAt s (nodes l + word (24 * c)) node) :
    SimRun verifyImage s (VerifyHtIdeal.chain l lf c tree (htW l - 1 - d) node d) (72 + 173 * d)
      (StepPost s l lf c d tree mask) := by
  have hc' := hc.trans_le (htL_le_23 l)
  have he : htW l - 1 - d + d = htW l - 1 := by omega
  have hw : htW l - 1 ≤ 70 := by fin_cases l <;> decide
  obtain ⟨u, hsu, hup, hu10, hu11, hum, hur⟩ := VerifyAccHtWotsStep.read s c digits (nodes l)
    (h.pc.trans (if_neg (Nat.ne_of_lt hc))) h.nodeBase h.digitBase h.index h.nodeSize (digit_valid c hc')
  have hunode : SlotAt u (nodes l + word (24 * c)) node := by
    simpa only [SlotAt, MachineState.getMem, hum] using hNode
  obtain ⟨v, huv, hvp, hvra, hvsp, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hvnode, hvr, hvf⟩ :=
    VerifyAccHtWotsStep.call u l lf c d tree _ node hlf hc hd hup
      ((hur .x2 (by decide)).trans h.sp) hu10 (hu11.trans hDigit)
      ((hur .x8 (by decide)).trans h.treeReg) ((hur .x22 (by decide)).trans h.width)
      ((hur .x23 (by decide)).trans h.stride) ((hur .x24 (by decide)).trans h.index)
      ((hur .x26 (by decide)).trans h.header) (nodes_valid l c hc') hunode
  have hr := VerifyAccHtChain.run v l lf c (htW l - 1 - d) d node tree hvp hvsp hv11 hv10
    hv12 hv13 hv14 hv15 (by rwa [he]) (by rwa [he]) hvnode
  refine ((SimRun.steps_then (hsu.trans huv) hr).then_steps_var (M := 18) ?_).conseq
    (by omega) (fun _ _ _ hp _ => hp)
  rintro w a cost ⟨_, ⟨hwp, hwn, hwr, hwf, rfl⟩, _, rfl⟩ _
  have wr (r : Reg) (h₁ : r ∉ VerifyAccHtChain.clobbers)
      (h₂ : r ∉ VerifyAccHtWotsStep.clobbers) (h₃ : r ∉ ([.x10, .x11] : List Reg)) :
      w.getReg r = s.getReg r := (hwr r h₁).trans ((hvr r h₂).trans (hur r h₃))
  obtain ⟨t, hwt, htp, hti, htm, hslot₁, hslot₂, htf, htr, htother⟩ :=
    VerifyAccHtWotsStore.run w l c a mask hc (by rw [hwp, hvra]; decide)
      ((hwr .x2 (by decide)).trans hvsp) ((wr .x9 (by decide) (by decide) (by decide)).trans h.hashAddr)
      ((wr .x18 (by decide) (by decide) (by decide)).trans h.overflow)
      ((wr .x24 (by decide) (by decide) (by decide)).trans h.index)
      ((wr .x25 (by decide) (by decide) (by decide)).trans h.length) hwn
  have tr (r : Reg) (h₀ : r ∉ VerifyAccHtWotsStore.clobbers)
      (h₁ : r ∉ VerifyAccHtChain.clobbers) (h₂ : r ∉ VerifyAccHtWotsStep.clobbers)
      (h₃ : r ∉ ([.x10, .x11] : List Reg)) :
      t.getReg r = s.getReg r := (htr r h₀).trans (wr r h₁ h₂ h₃)
  have hm (x : Word)
      (h₁ : ∀ r ∈ VerifyAccHtWotsStep.ranges, x.toNat < r.1 ∨ r.2 ≤ x.toNat)
      (h₂ : ∀ r ∈ VerifyAccHtChain.ranges, x.toNat < r.1 ∨ r.2 ≤ x.toNat) :
      w.getMem x = s.getMem x :=
    (hwf x h₂).trans ((hvf x h₁).trans (by simp only [MachineState.getMem, hum]))
  have hf : MemEqOutside ranges s t := by
    intro x hx
    have h₀ := hx (0x1000, 0x1320) (by simp [ranges])
    have h₁ := hx ((stack - 8#64).toNat, (stack + 56#64).toNat) (by simp [ranges])
    apply (htf x ?_).trans (hm x ?_ ?_)
    · intro r hr
      simp only [VerifyAccHtWotsStore.ranges, List.mem_singleton] at hr
      subst r
      omega
    · intro r hr
      simp only [VerifyAccHtWotsStep.ranges, List.mem_singleton] at hr
      subst r
      change x.toNat < 0xfdede8 ∨ 0xfdee00 ≤ x.toNat
      change x.toNat < 0xfdedd8 ∨ 0xfdee18 ≤ x.toNat at h₁
      omega
    · intro r hr
      simp only [VerifyAccHtChain.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
      change x.toNat < 0xfdedd8 ∨ 0xfdee18 ≤ x.toNat at h₁
      rcases hr with rfl | rfl | rfl | rfl
      · omega
      · omega
      · change x.toNat < 0xfdedd8 ∨ 0xfdede0 ≤ x.toNat; omega
      · change x.toNat < 0xfdede8 ∨ 0xfdee18 ≤ x.toNat; omega
  refine ⟨18, 18, t, le_rfl, hwt, ⟨htp, (tr .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,
    (tr .x8 (by decide) (by decide) (by decide) (by decide)).trans h.treeReg,
    (tr .x9 (by decide) (by decide) (by decide) (by decide)).trans h.hashAddr, htm,
    (tr .x19 (by decide) (by decide) (by decide) (by decide)).trans h.layer,
    (tr .x20 (by decide) (by decide) (by decide) (by decide)).trans h.nodeBase,
    (tr .x21 (by decide) (by decide) (by decide) (by decide)).trans h.digitBase,
    (tr .x22 (by decide) (by decide) (by decide) (by decide)).trans h.width,
    (tr .x23 (by decide) (by decide) (by decide) (by decide)).trans h.stride, hti,
    (tr .x25 (by decide) (by decide) (by decide) (by decide)).trans h.length,
    (tr .x26 (by decide) (by decide) (by decide) (by decide)).trans h.header,
    (tr .x27 (by decide) (by decide) (by decide) (by decide)).trans h.nodeSize, ?_⟩,
    hf, hslot₁, hslot₂, ?_, ?_⟩
  · apply (htf stack (by decide)).trans
    exact (hm stack (by decide) (by decide)).trans h.leaf
  · intro i hi h₁ h₂
    have hne (j : Nat) (hj : j < 47) (hne : i ≠ j) : slot i ≠ slot j := by
      intro heq
      have hh := congrArg BitVec.toNat heq
      rw [slot_nat _ hi, slot_nat _ hj] at hh
      omega
    apply (htother _ (hne _ (by omega) h₁) (hne _ (by omega) h₂)).trans
    apply hm
    · intro r hr
      simp only [VerifyAccHtWotsStep.ranges, List.mem_singleton] at hr
      subst r
      rw [slot_nat _ hi]
      left
      change _ < 0xfdede8
      omega
    · intro r hr
      simp only [VerifyAccHtChain.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [slot_nat _ hi]
      rcases hr with rfl | rfl | rfl | rfl
      · right; omega
      · right; omega
      · left; change _ < 0xfdedd8; omega
      · left; change _ < 0xfdede8; omega
  · simp only [ExecCost.add]
    split <;> omega

private theorem mask_bit (mask : Word) (c i : Nat) (a : NodeC) (hi : i < 64) :
    (newMask mask c a).getLsbD i =
      ((if i = c then (word (nodeCBit120 a)).getLsbD 0 else false) || mask.getLsbD i) := by
  simp only [newMask, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases he : i = c
  · subst i
    simp
  by_cases h : c ≤ i
  · have hb := nodeCBit120_lt a
    have hpow : 2 ≤ 2 ^ (i - c) := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 1 ≤ i - c)
    simp only [if_neg he, h, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
      show i - c < 64 by omega, Nat.testBit_lt_two_pow (hb.trans_le hpow), Bool.and_false]
  · simp [he, h]

private def count (l : Fin 4) (digs : Fin (htL l) → Nat) (c n : Nat)
    (hcn : c + n ≤ htL l) : Nat :=
  ∑ i : Fin n, digs ⟨c + i.val, by have := i.isLt; omega⟩

private structure Post (s t : MachineState) (l : Fin 4) (lf c n : Nat) (tree mask : Word)
    (ends : Fin n → NodeC) : Prop where
  atEnd : At t l lf tree digits (nodes l) (c + n) (t.getReg .x18)
  frame : MemEqOutside ranges s t
  slots : ∀ i : Fin n,
    t.getMem (slot (2 * (c + i.val) + 1)) = (wotsSlotWords (ends i)).1 ∧
    t.getMem (slot (2 * (c + i.val) + 2)) = (wotsSlotWords (ends i)).2
  before : ∀ i, i < 2 * c + 1 → t.getMem (slot i) = s.getMem (slot i)
  bits : ∀ i, i < 64 →
    (t.getReg .x18).getLsbD i =
      ((if h : c ≤ i ∧ i < c + n then (word (nodeCBit120 (ends ⟨i - c, by omega⟩))).getLsbD 0
       else false) || mask.getLsbD i)

private theorem loop (s : MachineState) (l : Fin 4) (lf c n : Nat) (tree mask : Word)
    (digs : Fin (htL l) → Nat) (sigNodes : Fin (htL l) → NodeC)
    (hlf : lf < 4096) (hd : ∀ i, digs i < htW l) (hcn : c + n ≤ htL l)
    (h : At s l lf tree digits (nodes l) c mask) (hin : Inputs s l digs sigNodes) :
    SimRun verifyImage s (endpointsFrom l lf tree (htL l) n c hcn digs sigNodes)
      (72 * n + 173 * count l digs c n hcn)
      (fun t ends co => Post s t l lf c n tree mask ends ∧
        co.cycles ≤ 72 * n + 173 * count l digs c n hcn) := by
  induction n generalizing s c mask with
  | zero =>
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro t a co ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨by simpa only [Nat.add_zero, h.overflow] using h, .refl _ _, fun i => i.elim0, fun _ _ => rfl, ?_⟩, Nat.zero_le _⟩
    intro i hi
    rw [h.overflow, dif_neg (by omega)]
    rfl
  | succ n ih =>
    let j : Fin (htL l) := ⟨c, by omega⟩
    let d := digs j
    let b := 72 * n + 173 * count l digs (c + 1) n (by omega)
    have hcost : 72 + 173 * d + b = 72 * (n + 1) + 173 * count l digs c (n + 1) hcn := by
      unfold b count
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, j, d]
      have he (i : Fin n) : c + (i.val + 1) = c + 1 + i.val := by omega
      simp only [he]
      omega
    let ideal (a : NodeC) := (fun xs : Fin n → NodeC => (Fin.cons a xs : Fin (n + 1) → NodeC)) <$>
      endpointsFrom l lf tree (htL l) n (c + 1) (by omega) digs sigNodes
    let contPost (t : MachineState) (a : NodeC) (u : MachineState) (ends : Fin (n + 1) → NodeC)
        (co : ExecCost) :=
      ∃ rest, ends = Fin.cons a rest ∧ Post t u l lf (c + 1) n tree (newMask mask c a) rest ∧ co.cycles ≤ b
    have hcont (t : MachineState) (a : NodeC) (co : ExecCost)
        (hp : StepPost s l lf c d tree mask t a co) (_ : co.steps ≤ 72 + 173 * d) :
        SimRun verifyImage t (ideal a) b (contPost t a) := by
      obtain ⟨ht, hf, _, _, _, _⟩ := hp
      have hfi : MemEqOutside inputFrameRanges s t := hf.mono (by
        intro a ha range hr
        simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp [inputFrameRanges])
        · have hb := ha ((stack - 8#64).toNat, VerifyStart.stack.toNat) (by simp [inputFrameRanges])
          change a.toNat < 0xfdedd8 ∨ 0xfdee80 ≤ a.toNat at hb
          change a.toNat < 0xfdedd8 ∨ 0xfdee18 ≤ a.toNat
          omega)
      exact ((ih t (c + 1) (newMask mask c a) (by omega) ht (hin.frame hfi)).map (fun xs : Fin n → NodeC => (Fin.cons a xs : Fin (n + 1) → NodeC))).conseq le_rfl (by
        rintro u ends co ⟨rest, ⟨hrest, hcycle⟩, rfl⟩ _
        exact ⟨rest, rfl, hrest, hcycle⟩)
    have hs := step s l lf c d tree mask (sigNodes j) hlf j.isLt (hd j) h (hin.digit j) (hin.node j)
    have hr := SimRun.bind hs hcont
    dsimp only [ideal] at hr
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hr
    refine hr.conseq (by omega) ?_
    rintro u ends co ⟨t, a, c₁, c₂, ⟨_, hf, h0, h1, hbefore, hc₁⟩, _,
      ⟨rest, rfl, hrest, hc₂⟩, _, rfl⟩ _
    refine ⟨⟨by simpa only [show c + 1 + n = c + (n + 1) by omega] using hrest.atEnd,
      hf.trans hrest.frame, ?_, ?_, ?_⟩, by simp only [ExecCost.add]; omega⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using
          And.intro ((hrest.before _ (by omega)).trans h0) ((hrest.before _ (by omega)).trans h1)
      · have he : c + j.succ.val = c + 1 + j.val := by simp only [Fin.val_succ]; omega
        simpa only [he, Fin.cons_succ] using hrest.slots j
    · intro i hi
      have hlen := htL_le_23 l
      exact (hrest.before i (by omega)).trans (hbefore i (by omega) (by omega) (by omega))
    · intro i hi
      rw [hrest.bits i hi, mask_bit _ _ _ _ hi]
      by_cases he : i = c
      · subst i
        simp only [if_true, dif_neg (show ¬(c + 1 ≤ c ∧ c < c + 1 + n) by omega),
          Bool.false_or, dif_pos (show c ≤ c ∧ c < c + (n + 1) by omega)]
        have hz : (⟨c - c, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp only [Fin.val_zero, Nat.sub_self])
        rw [hz, Fin.cons_zero]
      rw [if_neg he, Bool.false_or]
      by_cases hr : c + 1 ≤ i ∧ i < c + 1 + n
      · rw [dif_pos hr, dif_pos (show c ≤ i ∧ i < c + (n + 1) by omega)]
        have hj : (⟨i - c, by omega⟩ : Fin (n + 1)) = (⟨i - (c + 1), by omega⟩ : Fin n).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hj, Fin.cons_succ]
      · rw [dif_neg hr, dif_neg (show ¬(c ≤ i ∧ i < c + (n + 1)) by omega)]

open private sum_bits_lt from ShrincsGolfCandidate.F139_2846.Requests

private theorem compression_mask (s t : MachineState) (l : Fin 4) (lf : Nat)
    (tree : Word) (ends : Fin (htL l) → NodeC) (h : Post s t l lf 0 (htL l) tree 0#64 ends) :
    t.getReg .x18 = wotsOverflowMask ends := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h.bits i hi]
  simp only [BitVec.getLsbD_zero, Bool.or_false, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  have hL := htL_le_23 l
  by_cases hlt : i < htL l
  · have hb := wotsOverflowMask_bit hL ends ⟨i, hlt⟩
    change (wotsOverflowMask ends).toNat / 2 ^ i % 2 = nodeCBit120 (ends ⟨i, hlt⟩) at hb
    rw [dif_pos hlt]
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hb,
      bv_ofNat_toNat_of_lt ((nodeCBit120_lt _).trans (by decide : 2 < 2 ^ 64))]
    simp only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (nodeCBit120_lt _)]
  · rw [dif_neg hlt]
    have hb := sum_bits_lt (htL l) (fun j => nodeCBit120 (ends j)) (fun _ => nodeCBit120_lt _)
    have hpow : 2 ^ htL l ≤ (2 : Nat) ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [BitVec.getLsbD, wotsOverflowMask, bv_ofNat_toNat_of_lt
      (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega : htL l ≤ 64)))]
    exact (Nat.testBit_lt_two_pow (hb.trans_le hpow)).symm

shrincs_block compressionCall := symRun {} verify_block_2614 0x2614#64 8

private theorem compress_call (t : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (ht : At t l lf tree digits (nodes l) (htL l) (t.getReg .x18)) :
    ∃ u, Steps verifyImage t 7 7 u ∧ u.pc = verify_pc_compress ∧
      u.getReg .x1 = 0x2630#64 ∧ u.getReg .x10 = word (htL l) ∧
      u.getReg .x11 = word l.val ∧ u.getReg .x12 = word lf ∧ u.getReg .x13 = tree ∧
      u.getReg .x14 = t.getReg .x18 ∧ u.getReg .x2 = stack ∧ u.mem = t.mem := by
  have hp := ht.pc.trans (if_pos rfl)
  let u := compressionCall.res.toState t
  have hu := symRun_sound compressionCall codeAt_verify_block_2614 t hp (by
    simp [compressionCall.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht.sp] <;> decide)
  refine ⟨u, hu, rfl, rfl, ?_, ht.layer, ?_, ht.treeReg, rfl, ht.sp, rfl⟩
  · change BinOp.eval (.w .add) (t.getReg .x25) 0#64 = _
    rw [ht.length]
    fin_cases l <;> decide
  · change t.getMem (t.getReg .x2) = _
    rw [ht.sp]
    exact ht.leaf

abbrev fullRanges :=
  VerifyAccHtWotsStart.ranges ++ (ranges ++ VerifyAccHtCompress.ranges)

/-- Verify all WOTS signature chains and return the compressed Merkle leaf. -/
theorem run (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (r : Fin (layerCount l)) (sigNodes : Fin (htL l) → NodeC)
    (hlf : lf < 4096) (hpc : s.pc = verify_pc_wots_verify)
    (hsp : s.getReg .x2 = VerifyStart.stack)
    (h10 : s.getReg .x10 = word l.val) (h11 : s.getReg .x11 = word lf)
    (h12 : s.getReg .x12 = tree) (h13 : s.getReg .x13 = digits) (h14 : s.getReg .x14 = nodes l)
    (hro : RodataAt verifyImage s) (hin : Inputs s l (unrankWots l r) sigNodes) :
    SimRun verifyImage s (do
      let ends ← VerifyHtIdeal.endpoints l lf tree (htL l) (unrankWots l r) sigNodes
      loNodeM <$> qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends))
      (173 * htVerifyChains l + 2600)
      (fun t leaf c => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = VerifyStart.stack ∧
        t.getReg .x10 = (packNodeM leaf).1 ∧ t.getReg .x11 = (packNodeM leaf).2 ∧
        MemEqOutside fullRanges s t ∧
        (∀ r off, (r, off) ∈ VerifyAccHtWotsFinish.saved → t.getReg r = s.getReg r) ∧
        c.cycles ≤ 173 * htVerifyChains l + 2600) := by
  obtain ⟨u, hsu, hu, huf, hus⟩ :=
    VerifyAccHtWotsStart.run s l lf tree digits (nodes l) hpc hsp h10 h11 hlf h12 h13 h14 hro
  have hf : MemEqOutside inputFrameRanges s u := huf.mono (by
    intro a ha r hr
    simp only [VerifyAccHtWotsStart.ranges, List.mem_singleton] at hr
    subst r
    have hu := ha ((stack - 8#64).toNat, VerifyStart.stack.toNat) (by simp [inputFrameRanges])
    change a.toNat < 0xfdedd8 ∨ 0xfdee80 ≤ a.toNat at hu
    change a.toNat < 0xfdede0 ∨ 0xfdee80 ≤ a.toNat
    omega)
  have hloop := loop u l lf 0 (htL l) tree 0#64 (unrankWots l r) sigNodes hlf
    (unrankWots_lt l r) (by simp) hu (hin.frame hf)
  have hcount : count l (unrankWots l r) 0 (htL l) (by simp) = htVerifyChains l := by
    simpa only [count, Nat.zero_add, Fin.eta, htVerifyChains] using unrankWots_sum l r
  simp only [hcount] at hloop
  have hRun := hloop.bind (m₂ := 100)
    (P₂ := fun _ _ _ t leaf c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = VerifyStart.stack ∧
      t.getReg .x10 = (packNodeM leaf).1 ∧ t.getReg .x11 = (packNodeM leaf).2 ∧
      MemEqOutside fullRanges s t ∧
      (∀ r off, (r, off) ∈ VerifyAccHtWotsFinish.saved → t.getReg r = s.getReg r) ∧ c.cycles ≤ 886)
    (ideal₂ := fun ends => loNodeM <$> qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)) (by
    rintro v ends c ⟨hv, _⟩ _
    obtain ⟨w, hvw, hwp, hwra, hw10, hw11, hw12, hw13, hw14, hwsp, hwm⟩ :=
      compress_call v l lf tree (by simpa only [Nat.zero_add] using hv.atEnd)
    have hmem (a : Word) : w.getMem a = v.getMem a := by simp only [MachineState.getMem, hwm]
    have hslots (i : Fin 48) (hi : 0 < i.val) (hb : i.val < 1 + 2 * htL l) :
        w.getMem (VerifyAccHtCompress.address + word (8 * i.val)) =
          let c : Fin (htL l) := ⟨(i.val - 1) / 2, by omega⟩
          let sw := wotsSlotWords (ends c)
          if (i.val - 1) % 2 = 0 then sw.1 else sw.2 := by
      let j : Fin (htL l) := ⟨(i.val - 1) / 2, by omega⟩
      have hs := hv.slots j
      simp only [Nat.zero_add] at hs
      rw [hmem, ← show word 0x11a0 = VerifyAccHtCompress.address from rfl, bv_ofNat_add]
      change v.getMem (slot i.val) = if (i.val - 1) % 2 = 0 then (wotsSlotWords (ends j)).1 else _
      split
      · have he : i.val = 2 * j.val + 1 := by dsimp [j]; omega
        exact (congrArg (fun k => v.getMem (slot k)) he).trans hs.1
      · have he : i.val = 2 * j.val + 2 := by dsimp [j]; omega
        exact (congrArg (fun k => v.getMem (slot k)) he).trans hs.2
    have hcomp := VerifyAccHtCompress.run w l lf tree ends hwp hlf hw10 hw11 hw12 hw13
      (hw14.trans (compression_mask u v l lf tree ends hv)) hslots
    have hfinish := hcomp.then_steps_var (M := 33)
      (Q := fun t a cost =>
        t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = VerifyStart.stack ∧
        t.getReg .x10 = (merkleWords a).1 ∧ t.getReg .x11 = (merkleWords a).2 ∧
        MemEqOutside fullRanges s t ∧
        (∀ r off, (r, off) ∈ VerifyAccHtWotsFinish.saved → t.getReg r = s.getReg r) ∧ cost.cycles ≤ 879)
      (by
        rintro z a co ⟨hzp, hza, hzr, hzf, rfl⟩ _
        have hsave : VerifyAccHtWotsFinish.SavedAt z s := by
          intro r off hoff
          have hoff' : 56 ≤ off ∧ off ≤ 152 := by
            simp only [VerifyAccHtWotsFinish.saved, List.mem_cons, List.not_mem_nil, or_false] at hoff
            rcases hoff with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              injection h with _ he <;> omega
          have he : (stack + word off).toNat = 0xfdede0 + off := by
            rw [show stack = word 0xfdede0 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
          rw [hzf _ (by
            intro rng hr
            simp only [VerifyAccHtCompress.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> rw [he] <;> right <;> omega),
            hmem, hv.frame _ (by
              intro rng hr
              simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> rw [he] <;> right
              · omega
              · change 0xfdee18 ≤ 0xfdede0 + off; omega)]
          exact hus r off hoff
        obtain ⟨t, hzt, htp, htsp, ht10, ht11, htm, htr⟩ := VerifyAccHtWotsFinish.run z s a
          (by rw [hzp, hwra]; decide) ((hzr .x2 (by decide)).trans hwsp) hza hsave
        refine ⟨33, 42, t, le_rfl, hzt, htp, htsp, ht10, ht11, ?_, htr, ?_⟩
        · intro a ha
          rw [show t.getMem a = z.getMem a by simp only [MachineState.getMem, htm],
            hzf a (fun r hr => ha r (by simp only [fullRanges, List.mem_append]; exact .inr (.inr hr))),
            hmem, hv.frame a (fun r hr => ha r (by simp only [fullRanges, List.mem_append]; exact .inr (.inl hr)))]
          exact huf a (fun r hr => ha r (by simp only [fullRanges, List.mem_append]; exact .inl hr))
        · simp only [ExecCost.add]; omega)
    exact (SimRun.steps_then hvw (hfinish.map loNodeM)).conseq (by decide) (by
      rintro t leaf co ⟨_, ⟨ans, ⟨hp, hs, h0, h1, hf, hr, hc⟩, rfl⟩, _, rfl⟩ _
      exact ⟨hp, hs, h0, h1, hf, hr, by simp only [ExecCost.add]; omega⟩))
  refine (SimRun.steps_then hsu hRun).conseq (by have := htL_le_23 l; omega) ?_
  rintro t leaf co ⟨_, ⟨_, _, c₁, c₂, ⟨_, h₁⟩, _, ⟨hp, hs, h0, h1, hf, hr, h₂⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨hp, hs, h0, h1, hf, hr, by simp only [ExecCost.add]; have := htL_le_23 l; omega⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsLoop
