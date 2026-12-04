import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyUnrank

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon BgsCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

/-- Cache the decoded instructions so the finite unranking checks do not decode
and traverse the entire instruction list on every loop iteration. -/
private def decoded : Array (Option Instruction) :=
  ((Images.verifyCode.drop 221).take 93).toArray.map decodeInstruction

private def cachedFetch (pc : Word) : Option Instruction :=
  if pc.toNat % 4 = 0 ∧ 0x1374 ≤ pc.toNat ∧ pc.toNat < 0x14e0 then
    (decoded[(pc.toNat - 0x1374) / 4]?).join
  else fetch image (initialMachine.setPC pc)

private theorem cachedFetch_eq (pc : Word) :
    cachedFetch pc = fetch image (initialMachine.setPC pc) := by
  unfold cachedFetch
  split <;> rename_i h
  · unfold fetch
    have eq : (initialMachine.setPC pc).pc = pc := rfl
    have codeOk : 0x1000 ≤ pc.toNat ∧ pc.toNat % 4 = 0 := ⟨by omega, h.1⟩
    simp only [eq, if_pos codeOk, decoded, Array.getElem?_map, List.getElem?_toArray]
    rw [List.getElem?_take, if_pos (by omega : (pc.toNat - 0x1374) / 4 < 93), List.getElem?_drop]
    rw [show 221 + (pc.toNat - 0x1374) / 4 = (pc.toNat - 0x1000) / 4 by omega]
    change (Images.verifyCode[(pc.toNat - 0x1000) / 4]?.map decodeInstruction).join =
      (match Images.verifyCode[(pc.toNat - 0x1000) / 4]? with
        | some word => decodeInstruction word
        | none => none)
    cases Images.verifyCode[(pc.toNat - 0x1000) / 4]? <;> rfl
  · rfl

private def cachedRun (stop : Word) :
    Nat → Word → SymState → Option Result
  | 0, pc, state => some ⟨state, .c pc, .fuel, 0, 0⟩
  | fuel + 1, pc, state =>
    if pc = stop then some ⟨state, .c pc, .endOfCode, 0, 0⟩ else
    match cachedFetch pc with
    | none => none
    | some instruction =>
      if isEcall instruction then some ⟨state, .c pc, .ecall, 0, 0⟩ else
      match classify instruction with
      | none => none
      | some micro =>
        match symMicro {} pc state micro with
        | none => none
        | some (state', control) =>
          match literalNext pc control with
          | none => none
          | some next =>
            match cachedRun stop fuel next state' with
            | none => none
            | some result => some { result with
                steps := result.steps + 1
                cycles := instructionCycles instruction + result.cycles }

private theorem cachedRun_eq (stop : Word) (fuel : Nat) (pc : Word) (state : SymState) :
    cachedRun stop fuel pc state = pathRun {} image stop fuel pc state := by
  induction fuel generalizing pc state with
  | zero => rfl
  | succ fuel ih =>
    simp only [cachedRun, pathRun, cachedFetch_eq, ih]
    rfl

private def groupAEntry (a : Fin 20) : SymState := pin (pin SymState.init .x6 (BitVec.ofNat 64 a.val)) .x3 0x2200

def preserveRegs : List Reg := [.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x31]

private def hasWord (r : Result) (address val : Word) : Bool :=
  match readMem {} ⟨none, address⟩ r.st.mem with
  | some (e, []) => e.beq (.c val)
  | _ => false

private theorem hasWord_sound {r : Result} {address val : Word}
    (h : hasWord r address val = true) (s : MachineState) :
    (r.toState s).getMem address = val := by
  unfold hasWord at h
  cases eq : readMem {} ⟨none, address⟩ r.st.mem with
  | none => rw [eq] at h; cases h
  | some p =>
    obtain ⟨e, obls⟩ := p
    cases obls with
    | nil =>
      rw [eq] at h
      have evalue := E.beq_eq h
      have read := Result.toState_getMem_of_read r s eq trivial
      exact read.trans (by rw [evalue]; rfl)
    | cons o os => rw [eq] at h; cases h

private def certResult (r : Result) (stop : Word) (budget low high : Nat) : Bool :=
  r.pc.beq (.c stop) && decide (r.cycles ≤ budget) && r.st.obl.isEmpty &&
    preserveRegs.all (fun reg => (r.st.regs.get reg).beq (RegFile.init.get reg)) &&
    r.st.mem.all (fun p => p.1.base.isNone && decide (low ≤ p.1.off.toNat ∧ p.1.off.toNat < high))

private theorem certResult_sound {r : Result} {stop : Word} {budget low high : Nat}
    (h : certResult r stop budget low high = true) (s : MachineState) :
    (r.toState s).pc = stop ∧ r.cycles ≤ budget ∧ r.obligs s ∧
      (∀ reg ∈ preserveRegs, (r.toState s).getReg reg = s.getReg reg) ∧
      ∀ a : Word, a.toNat < low ∨ high ≤ a.toNat → (r.toState s).getMem a = s.getMem a := by
  simp only [certResult, Bool.and_eq_true_iff, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨pc, budget⟩, obl⟩, regs⟩, mem⟩ := h
  refine ⟨?_, budget, ?_, ?_, ?_⟩
  · rw [Result.toState_pc, E.beq_eq pc]
    rfl
  · simp [Result.obligs, obl, Oblig.all]
  · intro reg hr
    rw [Result.toState_getReg, E.beq_eq (List.all_eq_true.mp regs reg hr)]
    exact (SymState.toState_getReg SymState.init s s.pc reg).symm.trans
      (congrArg (fun t => t.getReg reg) (SymState.init_toState s))
  · intro a ha
    apply result_frame_outside_constants r s low high a ha
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨base, bounds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem p hp)
    exact Bool.and_eq_true_iff.mpr ⟨base, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (of_decide_eq_true bounds).1, decide_eq_true (of_decide_eq_true bounds).2⟩⟩

private def certResultA (r : Result) (stop : Word) (budget low high : Nat) : Bool :=
  r.pc.beq (.c stop) && decide (r.cycles ≤ budget) && r.st.obl.isEmpty &&
    preserveRegs.all (fun reg => (r.st.regs.get reg).beq (RegFile.init.get reg) ||
      (reg == .x3 && (r.st.regs.get reg).beq (.c 0x2200))) &&
    r.st.mem.all (fun p => p.1.base.isNone && decide (low ≤ p.1.off.toNat ∧ p.1.off.toNat < high))

private theorem certResultA_sound {r : Result} {stop : Word} {budget low high : Nat}
    (h : certResultA r stop budget low high = true) (s : MachineState) (dst : s.getReg .x3 = 0x2200) :
    (r.toState s).pc = stop ∧ r.cycles ≤ budget ∧ r.obligs s ∧
      (∀ reg ∈ preserveRegs, (r.toState s).getReg reg = s.getReg reg) ∧
      ∀ a : Word, a.toNat < low ∨ high ≤ a.toNat → (r.toState s).getMem a = s.getMem a := by
  simp only [certResultA, Bool.and_eq_true_iff, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨pc, budget⟩, obl⟩, regs⟩, mem⟩ := h
  refine ⟨?_, budget, ?_, ?_, ?_⟩
  · rw [Result.toState_pc, E.beq_eq pc]
    rfl
  · simp [Result.obligs, obl, Oblig.all]
  · intro reg hr
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp regs reg hr) with he | hc
    · rw [Result.toState_getReg, E.beq_eq he]
      exact (SymState.toState_getReg SymState.init s s.pc reg).symm.trans
        (congrArg (fun t => t.getReg reg) (SymState.init_toState s))
    · obtain ⟨hx, he⟩ := Bool.and_eq_true_iff.mp hc
      have hx' : reg = .x3 := by revert hx; cases reg <;> decide
      subst hx'
      rw [Result.toState_getReg, E.beq_eq he]
      exact dst.symm
  · intro a ha
    apply result_frame_outside_constants r s low high a ha
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨base, bounds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem p hp)
    exact Bool.and_eq_true_iff.mpr ⟨base, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (of_decide_eq_true bounds).1, decide_eq_true (of_decide_eq_true bounds).2⟩⟩

private def groupACheck (a : Fin 20) : Bool :=
  match cachedRun 0x13a8 40 0x1374 (groupAEntry a) with
  | none => false
  | some r =>
    certResultA r 0x13a8 39 0x22e0 0x22f8 &&
    (r.st.regs.get .x30).beq (.c 0x22e0) &&
    (r.st.regs.get .x7).beq (RegFile.init.get .x7) &&
    hasWord r 0x22e0 (BitVec.ofNat 64 (unrankA6 a 0)) &&
    hasWord r 0x22e8 (BitVec.ofNat 64 (unrankA6 a 1)) &&
    hasWord r 0x22f0 (BitVec.ofNat 64 (unrankA6 a 2))

private theorem groupA_verified : ∀ a : Fin 20, groupACheck a = true := by decide +kernel


theorem groupA_path (s : MachineState) (a : Fin 20)
    (pc : s.pc = 0x1374) (rankReg : s.getReg .x6 = BitVec.ofNat 64 a.val) (dst : s.getReg .x3 = 0x2200) :
    ∃ k c t, c ≤ 39 ∧ Steps image s k c t ∧ t.pc = 0x13a8 ∧
      t.getReg .x30 = 0x22e0 ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ j : Fin 3, t.getMem (BitVec.ofNat 64 (0x22e0 + 8 * j.val)) =
        BitVec.ofNat 64 (unrankA6 a j)) ∧
      (∀ r ∈ preserveRegs, t.getReg r = s.getReg r) ∧
      ∀ addr : Word, addr.toNat < 0x22e0 ∨ 0x22f8 ≤ addr.toNat → t.getMem addr = s.getMem addr := by
  have check := groupA_verified a
  unfold groupACheck at check
  cases run : cachedRun 0x13a8 40 0x1374 (groupAEntry a) with
  | none => rw [run] at check; cases check
  | some r =>
    rw [run] at check
    simp only [Bool.and_eq_true_iff] at check
    obtain ⟨⟨⟨⟨⟨cert, outReg⟩, resultReg⟩, low⟩, mid⟩, high⟩ := check
    obtain ⟨pcT, cost, obl, regFrame, memFrame⟩ := certResultA_sound cert s dst
    have sound := path_steps ((cachedRun_eq _ _ _ _).symm.trans run) obl
      (pin_entry (pin_entry (init_entry s pc) rankReg) dst)
    refine ⟨_, _, r.toState s, cost, sound, pcT, ?_, ?_, ?_, regFrame, memFrame⟩
    · rw [Result.toState_getReg, E.beq_eq outReg]
      rfl
    · rw [Result.toState_getReg, E.beq_eq resultReg]
      rfl
    · intro j
      fin_cases j
      · exact hasWord_sound low s
      · exact hasWord_sound mid s
      · exact hasWord_sound high s

private def groupBEntry (e3 : Fin 7) (e4 : Fin 8) : SymState :=
  pin (pin SymState.init .x10 (BitVec.ofNat 64 e3.val)) .x11 (BitVec.ofNat 64 e4.val)

private def remB (e3 e4 : Nat) : Nat := 14 - e3 - e4
private def loB (e3 e4 : Nat) : Nat :=
  if remB e3 e4 < 12 then 0 else remB e3 e4 - 11
private def hiB (e3 e4 : Nat) : Nat :=
  if remB e3 e4 < 7 then remB e3 e4 else 7

private def preludeCheck (e3 : Fin 7) (e4 : Fin 8) : Bool :=
  match cachedRun 0x13e0 13 0x13b0 (groupBEntry e3 e4) with
  | none => false
  | some r =>
    certResult r 0x13e0 12 0 0 &&
    (r.st.regs.get .x7).beq (RegFile.init.get .x7) &&
    (r.st.regs.get .x10).beq (.c (BitVec.ofNat 64 e3.val)) &&
    (r.st.regs.get .x11).beq (.c (BitVec.ofNat 64 e4.val)) &&
    (r.st.regs.get .x12).beq (.c (BitVec.ofNat 64 (remB e3 e4))) &&
    (r.st.regs.get .x13).beq (.c (BitVec.ofNat 64 (loB e3 e4))) &&
    (r.st.regs.get .x15).beq (.c (BitVec.ofNat 64 (blockCntB6 e3 e4))) &&
    (r.st.regs.get .x30).beq (RegFile.init.get .x30)

private theorem prelude_verified : ∀ (e3 : Fin 7) (e4 : Fin 8),
    preludeCheck e3 e4 = true := by decide +kernel

structure BHead (s : MachineState) (e3 e4 rank : Nat) : Prop where
  pc : s.pc = 0x13b0
  row : s.getReg .x10 = BitVec.ofNat 64 e3
  col : s.getReg .x11 = BitVec.ofNat 64 e4
  idx : s.getReg .x7 = BitVec.ofNat 64 rank
  base : s.getReg .x30 = 0x22e0

structure BBranch (s : MachineState) (e3 e4 rank : Nat) : Prop where
  pc : s.pc = 0x13e0
  row : s.getReg .x10 = BitVec.ofNat 64 e3
  col : s.getReg .x11 = BitVec.ofNat 64 e4
  idx : s.getReg .x7 = BitVec.ofNat 64 rank
  base : s.getReg .x30 = 0x22e0
  rem : s.getReg .x12 = BitVec.ofNat 64 (remB e3 e4)
  low : s.getReg .x13 = BitVec.ofNat 64 (loB e3 e4)
  count : s.getReg .x15 = BitVec.ofNat 64 (blockCntB6 e3 e4)

theorem b_prelude {s : MachineState} {e3 e4 rank : Nat}
    (head : BHead s e3 e4 rank) (hr : e3 < 7) (hc : e4 < 8) :
    ∃ k c t, c ≤ 12 ∧ Steps image s k c t ∧ BBranch t e3 e4 rank ∧
      (∀ reg ∈ preserveRegs, t.getReg reg = s.getReg reg) ∧
      ∀ a : Word, t.getMem a = s.getMem a := by
  let row : Fin 7 := ⟨e3, hr⟩
  let col : Fin 8 := ⟨e4, hc⟩
  have check := prelude_verified row col
  unfold preludeCheck at check
  cases run : cachedRun 0x13e0 13 0x13b0 (groupBEntry row col) with
  | none => rw [run] at check; cases check
  | some r =>
    rw [run] at check
    simp only [Bool.and_eq_true_iff] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨cert, idx⟩, rowReg⟩, colReg⟩, rem⟩, low⟩, cnt⟩, base⟩ := check
    obtain ⟨pcT, cost, obl, regFrame, memFrame⟩ := certResult_sound cert s
    have sound := path_steps ((cachedRun_eq _ _ _ _).symm.trans run) obl
      (pin_entry (pin_entry (init_entry s head.pc) head.row) head.col)
    refine ⟨_, _, r.toState s, cost, sound, ⟨pcT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      regFrame, fun a => memFrame a (Or.inr (Nat.zero_le _))⟩
    · rw [Result.toState_getReg, E.beq_eq rowReg]; rfl
    · rw [Result.toState_getReg, E.beq_eq colReg]; rfl
    · rw [Result.toState_getReg, E.beq_eq idx]; exact head.idx
    · rw [Result.toState_getReg, E.beq_eq base]; exact head.base
    · rw [Result.toState_getReg, E.beq_eq rem]; rfl
    · rw [Result.toState_getReg, E.beq_eq low]; rfl
    · rw [Result.toState_getReg, E.beq_eq cnt]; rfl

shrincs_block bBegin := pathRun {} image 0x13b0 3 0x13a8 SymState.init
shrincs_block bBranch := symRunAux {} (Images.verifyCode.drop 248) 0x13e0 1 SymState.init
shrincs_block bAdvance := symRunAux {} (Images.verifyCode.drop 249) 0x13e4 4 SymState.init
shrincs_block bNextRow := pathRun {} image 0x13b0 4 0x13f4 SymState.init
shrincs_block bFound := pathRun {} image 0x1414 7 0x13fc (pin SymState.init .x30 0x22e0)

private theorem ofNat_sub {x y : Nat} (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  have eq : BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y := by
    rw [ofNat64_add, Nat.sub_add_cancel h]
  conv_lhs => rw [eq]
  simp

private theorem b_values (e3 e4 : Nat) (hr : e3 < 7) (hc : e4 < 8) :
    loB e3 e4 ≤ hiB e3 e4 ∧ hiB e3 e4 ≤ remB e3 e4 ∧ blockCntB6 e3 e4 ≤ 8 := by
  change _ ∧ _ ∧ hiB e3 e4 - loB e3 e4 + 1 ≤ 8
  unfold loB hiB remB
  split_ifs <;> omega

private theorem b_branch_pc {s : MachineState} {row col rank : Nat}
    (st : BBranch s row col rank) (hl : rank < 382) (hr : row < 7) (hc : col < 8) :
    (bBranch.res.toState s).pc = if rank < blockCntB6 row col then 0x13fc else 0x13e4 := by
  have lim := (b_values row col hr hc).2.2
  change (if BitVec.ult (s.getReg .x7) (s.getReg .x15) then (0x13fc : Word) else 0x13e4) = _
  rw [st.idx, st.count, wordUlt (by omega) (by omega)]
  by_cases h : rank < blockCntB6 row col <;> simp [h]

private structure BDone (s : MachineState) (quad : Nat × Nat × Nat × Nat) : Prop where
  pc : s.pc = 0x1414
  e3 : s.getMem 0x22f8 = BitVec.ofNat 64 quad.1
  e4 : s.getMem 0x2300 = BitVec.ofNat 64 quad.2.1
  e5 : s.getMem 0x2308 = BitVec.ofNat 64 quad.2.2.1
  e6 : s.getMem 0x2310 = BitVec.ofNat 64 quad.2.2.2

private def BFrame (s t : MachineState) : Prop :=
  (∀ r ∈ preserveRegs, t.getReg r = s.getReg r) ∧
    ∀ a : Word, a.toNat < 0x22f8 ∨ 0x2318 ≤ a.toNat → t.getMem a = s.getMem a

private theorem BFrame.trans {s t u : MachineState} (first : BFrame s t) (last : BFrame t u) :
    BFrame s u :=
  ⟨fun r hr => (last.1 r hr).trans (first.1 r hr), fun a h => (last.2 a h).trans (first.2 a h)⟩

private theorem b_found_path {s : MachineState} {row col rank : Nat}
    (st : BBranch s row col rank) (hr : row < 7) (hc : col < 8)
    (hlt : rank < blockCntB6 row col) :
    ∃ t, Steps image s 7 7 t ∧
      BDone t (row, col, loB row col + rank, remB row col - (loB row col + rank)) ∧ BFrame s t := by
  let b := bBranch.res.toState s
  let t := bFound.res.toState b
  have small := b_values row col hr hc
  have go : b.pc = 0x13fc := (b_branch_pc st (by omega) hr hc).trans (if_pos hlt)
  have cond : Steps image s 1 1 b := block_steps bBranch
    (codeAt_drop image 0x13e0 248 rfl (by decide)) trivial (init_entry s st.pc)
  have forward : Steps image b 6 6 t := path_steps bFound trivial
    (pin_entry (init_entry b go) st.base)
  have e5 : s.getReg .x13 + s.getReg .x7 = BitVec.ofNat 64 (loB row col + rank) := by
    rw [st.low, st.idx, ofNat64_add]
  have e6 : s.getReg .x12 - (s.getReg .x13 + s.getReg .x7) =
      BitVec.ofNat 64 (remB row col - (loB row col + rank)) := by
    have le : loB row col + rank ≤ remB row col := by
      change rank < hiB row col - loB row col + 1 at hlt
      omega
    rw [st.rem, e5, ofNat_sub le]
  refine ⟨t, cond.trans forward, ⟨rfl, st.row, st.col, e5, e6⟩, ?_⟩
  refine ⟨?_, fun a ha =>
    result_frame_outside_constants bFound.res b 0x22f8 0x2318 a ha (by decide)⟩
  intro r hr
  simp only [preserveRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl

private theorem b_next_path {s : MachineState} {row col rank : Nat}
    (st : BBranch s row col rank) (hr : row < 7) (hc : col < 8) (hb : rank < 382)
    (hge : blockCntB6 row col ≤ rank) :
    ∃ t, Steps image s (if col + 1 < 8 then 5 else 8) (if col + 1 < 8 then 5 else 8) t ∧
      (if col + 1 < 8 then BHead t row (col + 1) (rank - blockCntB6 row col)
       else BHead t (row + 1) 0 (rank - blockCntB6 row col)) ∧ BFrame s t := by
  let b := bBranch.res.toState s
  let m := bAdvance.res.toState b
  have go : b.pc = 0x13e4 := (b_branch_pc st hb hr hc).trans (if_neg (by omega))
  have cond : Steps image s 1 1 b := block_steps bBranch
    (codeAt_drop image 0x13e0 248 rfl (by decide)) trivial (init_entry s st.pc)
  have next : Steps image b 4 4 m := block_steps bAdvance
    (codeAt_drop image 0x13e4 249 rfl (by decide)) trivial (init_entry b go)
  have colReg : m.getReg .x11 = BitVec.ofNat 64 (col + 1) := by
    change s.getReg .x11 + BitVec.ofNat 64 1 = _
    rw [st.col, ofNat64_add]
  have rankReg : m.getReg .x7 = BitVec.ofNat 64 (rank - blockCntB6 row col) := by
    change s.getReg .x7 - s.getReg .x15 = _
    rw [st.idx, st.count, ofNat_sub hge]
  have pcM : m.pc = if col + 1 < 8 then 0x13b0 else 0x13f4 := by
    change (if BitVec.ult (m.getReg .x11) (BitVec.ofNat 64 8) then (0x13b0 : Word) else 0x13f4) = _
    rw [colReg, wordUlt (by omega) (by decide)]
    by_cases h : col + 1 < 8 <;> simp [h]
  have frameM : BFrame s m := by
    refine ⟨?_, fun _ _ => rfl⟩
    intro r hr
    simp only [preserveRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl
  by_cases h : col + 1 < 8
  · simp only [if_pos h]
    exact ⟨m, cond.trans next, ⟨pcM.trans (if_pos h), st.row, colReg, rankReg, st.base⟩, frameM⟩
  · simp only [if_neg h]
    let t := bNextRow.res.toState m
    have row : Steps image m 3 3 t := path_steps bNextRow trivial (init_entry m (pcM.trans (if_neg h)))
    refine ⟨t, (cond.trans next).trans row, ⟨rfl, ?_, rfl, rankReg, st.base⟩,
      frameM.trans ⟨?_, fun _ _ => rfl⟩⟩
    · change s.getReg .x10 + BitVec.ofNat 64 1 = _
      rw [st.row, ofNat64_add]
    · intro r hr
      simp only [preserveRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl

private theorem b_row (row col rank fuel : Nat) (hr : row < 7) (hb : rank < 382)
    (hf : col + fuel = 8) (pos : 0 < fuel) {s : MachineState} (head : BHead s row col rank) :
    ∃ k c t, c ≤ 20 * fuel ∧ Steps image s k c t ∧ BFrame s t ∧
      match unrankB6LoopE4 fuel row col rank with
      | (some out, _) => BDone t out
      | (none, rank') => BHead t (row + 1) 0 rank' := by
  induction fuel generalizing col rank s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨k, c, b, cb, before, branch, regs, mem⟩ := b_prelude head hr (by omega)
    have frame : BFrame s b := ⟨regs, fun a _ => mem a⟩
    by_cases fit : rank < blockCntB6 row col
    · obtain ⟨t, after, out, keep⟩ := b_found_path branch hr (by omega) fit
      refine ⟨_, _, t, by omega, before.trans after, frame.trans keep, ?_⟩
      change (match (if rank < blockCntB6 row col then
        (some (row, col, loB row col + rank, remB row col - (loB row col + rank)), 0)
        else unrankB6LoopE4 fuel row (col + 1) (rank - blockCntB6 row col)) with
        | (some out, _) => BDone t out
        | (none, rank') => BHead t (row + 1) 0 rank')
      rw [if_pos fit]
      exact out
    · obtain ⟨m, after, go, keep⟩ := b_next_path branch hr (by omega) hb (by omega)
      have model : unrankB6LoopE4 (fuel + 1) row col rank =
          unrankB6LoopE4 fuel row (col + 1) (rank - blockCntB6 row col) := by
        change (if rank < blockCntB6 row col then _ else _) = _
        rw [if_neg fit]
        rfl
      rw [model]
      by_cases last : col + 1 < 8
      · rw [if_pos last] at after go
        obtain ⟨k', c', t, hc', rest, nextFrame, out⟩ := ih (col + 1)
          (rank - blockCntB6 row col) (by omega) (by omega) (by omega) go
        exact ⟨_, _, t, by omega, (before.trans after).trans rest, (frame.trans keep).trans nextFrame, out⟩
      · rw [if_neg last] at after go
        have hzero : fuel = 0 := by omega
        subst fuel
        exact ⟨_, _, m, by omega, before.trans after, frame.trans keep, go⟩

private theorem row_remainder (row col rank fuel left : Nat) (size : col + fuel = 8)
    (none : unrankB6LoopE4 fuel row col rank = (Option.none, left)) :
    rank = left + ∑ j ∈ Finset.Ico col 8, blockCntB6 row j := by
  induction fuel generalizing col rank with
  | zero =>
    have h : col = 8 := by omega
    subst col
    simpa [unrankB6LoopE4] using none
  | succ fuel ih =>
    by_cases fit : rank < blockCntB6 row col
    · change (if rank < blockCntB6 row col then _ else _) = _ at none
      rw [if_pos fit] at none
      cases none
    · change (if rank < blockCntB6 row col then _ else _) = _ at none
      rw [if_neg fit] at none
      have remainder := ih (col + 1) (rank - blockCntB6 row col) (by omega) none
      have splitCol : (∑ j ∈ Finset.Ico col 8, blockCntB6 row j) =
          blockCntB6 row col + ∑ j ∈ Finset.Ico (col + 1) 8, blockCntB6 row j := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : col < 8)]
      rw [splitCol]
      omega

private theorem b_rows (row rank fuel : Nat) {s : MachineState}
    (head : BHead s row 0 rank) (size : row + fuel = 7) (hrank : rank < 382)
    (fits : rank < ∑ j ∈ Finset.Ico row 7, rowCntB6 j) :
    ∃ k c t, c ≤ 160 * fuel ∧ Steps image s k c t ∧ BFrame s t ∧
      BDone t (unrankB6LoopE3 fuel row rank) := by
  induction fuel generalizing row rank s with
  | zero =>
    have hr : row = 7 := by omega
    subst row
    simp at fits
  | succ fuel ih =>
    obtain ⟨k, c, m, bc, part, frame, result⟩ := b_row row 0 rank 8 (by omega) hrank rfl (by decide) head
    cases hm : unrankB6LoopE4 8 row 0 rank with
    | mk opt rem =>
      rw [hm] at result
      cases opt with
      | some out =>
        refine ⟨k, c, m, by omega, part, frame, ?_⟩
        rwa [unrankB6LoopE3, hm]
      | none =>
        have remainder : rank = rem + rowCntB6 row := row_remainder row 0 rank 8 rem rfl hm
        have rowSplit : (∑ j ∈ Finset.Ico row 7, rowCntB6 j) =
            rowCntB6 row + ∑ j ∈ Finset.Ico (row + 1) 7, rowCntB6 j := by
          rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : row < 7)]
        obtain ⟨k', c', t, bc', rest, keep, out⟩ :=
          ih (row + 1) rem result (by omega) (by omega) (by omega)
        refine ⟨_, _, t, by omega, part.trans rest, frame.trans keep, ?_⟩
        rwa [unrankB6LoopE3, hm]

theorem groupB_path (s : MachineState) (b : Fin 382)
    (pc : s.pc = 0x13a8) (rank : s.getReg .x7 = BitVec.ofNat 64 b.val)
    (base : s.getReg .x30 = 0x22e0) :
    ∃ k c t, c ≤ 1122 ∧ Steps image s k c t ∧ t.pc = 0x1414 ∧
      (∀ j : Fin 4, t.getMem (BitVec.ofNat 64 (0x22f8 + 8 * j.val)) =
        BitVec.ofNat 64 (unrankB6 b j)) ∧ BFrame s t := by
  let start := bBegin.res.toState s
  have prep : Steps image s 2 2 start := path_steps bBegin trivial (init_entry s pc)
  have head : BHead start 0 0 b.val := ⟨rfl, rfl, rfl, rank, base⟩
  have room : b.val < ∑ j ∈ Finset.Ico 0 7, rowCntB6 j := by
    have eq : (∑ j ∈ Finset.Ico 0 7, rowCntB6 j) = 382 := by decide
    rw [eq]
    exact b.isLt
  obtain ⟨k, c, t, hc, path, frame, out⟩ := b_rows 0 b.val 7 head rfl b.isLt room
  have startFrame : BFrame s start := by
    refine ⟨?_, fun _ _ => rfl⟩
    intro r hr
    simp only [preserveRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl
  refine ⟨2 + k, 2 + c, t, by omega, prep.trans path, out.pc, ?_, startFrame.trans frame⟩
  intro j
  unfold unrankB6
  cases h : unrankB6LoopE3 7 0 b.val with
  | mk e3 tail =>
    rcases tail with ⟨e4, e5, e6⟩
    rw [h] at out
    fin_cases j
    · exact out.e3
    · exact out.e4
    · exact out.e5
    · exact out.e6


/-- Address of a round-7 exponent. Its guard exponent still occupies slot 6. -/
def exponentAddr5 (j : Fin 6) : Word :=
  BitVec.ofNat 64 (0x22e0 + 8 * (if j.val = 5 then 6 else j.val))

private def groupA5Entry (a : Fin 35) : SymState := pin (pin SymState.init .x6 (BitVec.ofNat 64 a.val)) .x3 0x2200

private def groupA5Check (a : Fin 35) : Bool :=
  match cachedRun 0x148c 100 0x1434 (groupA5Entry a) with
  | none => false
  | some r =>
    certResultA r 0x148c 99 0x22e0 0x22f8 &&
    (r.st.regs.get .x30).beq (.c 0x22e0) &&
    (r.st.regs.get .x7).beq (RegFile.init.get .x7) &&
    hasWord r 0x22e0 (BitVec.ofNat 64 (unrankA5 a 0)) &&
    hasWord r 0x22e8 (BitVec.ofNat 64 (unrankA5 a 1)) &&
    hasWord r 0x22f0 (BitVec.ofNat 64 (unrankA5 a 2))

private theorem groupA5_check0 : ∀ i : Fin 10,
    groupA5Check ⟨0 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupA5_check10 : ∀ i : Fin 10,
    groupA5Check ⟨10 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupA5_check20 : ∀ i : Fin 10,
    groupA5Check ⟨20 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupA5_check30 : ∀ i : Fin 5,
    groupA5Check ⟨30 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupA5_verified (c : Fin 35) : groupA5Check c = true := by
  by_cases h : c.val < 10
  · have hc := groupA5_check0 ⟨c.val - 0, by have := c.isLt; omega⟩
    exact (congrArg groupA5Check (Fin.ext (show 0 + (c.val - 0) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 20
  · have hc := groupA5_check10 ⟨c.val - 10, by have := c.isLt; omega⟩
    exact (congrArg groupA5Check (Fin.ext (show 10 + (c.val - 10) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 30
  · have hc := groupA5_check20 ⟨c.val - 20, by have := c.isLt; omega⟩
    exact (congrArg groupA5Check (Fin.ext (show 20 + (c.val - 20) = c.val by omega))).symm.trans hc
  have hc := groupA5_check30 ⟨c.val - 30, by have := c.isLt; omega⟩
  exact (congrArg groupA5Check (Fin.ext (show 30 + (c.val - 30) = c.val by omega))).symm.trans hc


theorem groupA5_path (s : MachineState) (a : Fin 35)
    (pc : s.pc = 0x1434) (rankReg : s.getReg .x6 = BitVec.ofNat 64 a.val) (dst : s.getReg .x3 = 0x2200) :
    ∃ k c t, c ≤ 99 ∧ Steps image s k c t ∧ t.pc = 0x148c ∧
      t.getReg .x30 = 0x22e0 ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ j : Fin 3, t.getMem (BitVec.ofNat 64 (0x22e0 + 8 * j.val)) =
        BitVec.ofNat 64 (unrankA5 a j)) ∧
      (∀ r ∈ preserveRegs, t.getReg r = s.getReg r) ∧
      ∀ addr : Word, addr.toNat < 0x22e0 ∨ 0x22f8 ≤ addr.toNat → t.getMem addr = s.getMem addr := by
  have check := groupA5_verified a
  unfold groupA5Check at check
  cases run : cachedRun 0x148c 100 0x1434 (groupA5Entry a) with
  | none => rw [run] at check; cases check
  | some r =>
    rw [run] at check
    simp only [Bool.and_eq_true_iff] at check
    obtain ⟨⟨⟨⟨⟨cert, outReg⟩, resultReg⟩, low⟩, mid⟩, high⟩ := check
    obtain ⟨pcT, cost, obl, regFrame, memFrame⟩ := certResultA_sound cert s dst
    have sound := path_steps ((cachedRun_eq _ _ _ _).symm.trans run) obl
      (pin_entry (pin_entry (init_entry s pc) rankReg) dst)
    refine ⟨_, _, r.toState s, cost, sound, pcT, ?_, ?_, ?_, regFrame, memFrame⟩
    · rw [Result.toState_getReg, E.beq_eq outReg]
      rfl
    · rw [Result.toState_getReg, E.beq_eq resultReg]
      rfl
    · intro j
      fin_cases j
      · exact hasWord_sound low s
      · exact hasWord_sound mid s
      · exact hasWord_sound high s

private def groupB5Entry (b : Fin 90) : SymState :=
  pin (pin SymState.init .x7 (BitVec.ofNat 64 b.val)) .x30 0x22e0

private def groupB5Check (b : Fin 90) : Bool :=
  match cachedRun 0x14e0 150 0x148c (groupB5Entry b) with
  | none => false
  | some r =>
    certResult r 0x14e0 149 0x22f8 0x2318 &&
    hasWord r 0x22f8 (BitVec.ofNat 64 (unrankB5 b 0)) &&
    hasWord r 0x2300 (BitVec.ofNat 64 (unrankB5 b 1)) &&
    hasWord r 0x2310 (BitVec.ofNat 64 (unrankB5 b 2))

private theorem groupB5_check0 : ∀ i : Fin 10,
    groupB5Check ⟨0 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check10 : ∀ i : Fin 10,
    groupB5Check ⟨10 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check20 : ∀ i : Fin 10,
    groupB5Check ⟨20 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check30 : ∀ i : Fin 10,
    groupB5Check ⟨30 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check40 : ∀ i : Fin 10,
    groupB5Check ⟨40 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check50 : ∀ i : Fin 10,
    groupB5Check ⟨50 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check60 : ∀ i : Fin 10,
    groupB5Check ⟨60 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check70 : ∀ i : Fin 10,
    groupB5Check ⟨70 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_check80 : ∀ i : Fin 10,
    groupB5Check ⟨80 + i.val, by have := i.isLt; omega⟩ = true := by decide +kernel

private theorem groupB5_verified (c : Fin 90) : groupB5Check c = true := by
  by_cases h : c.val < 10
  · have hc := groupB5_check0 ⟨c.val - 0, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 0 + (c.val - 0) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 20
  · have hc := groupB5_check10 ⟨c.val - 10, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 10 + (c.val - 10) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 30
  · have hc := groupB5_check20 ⟨c.val - 20, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 20 + (c.val - 20) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 40
  · have hc := groupB5_check30 ⟨c.val - 30, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 30 + (c.val - 30) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 50
  · have hc := groupB5_check40 ⟨c.val - 40, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 40 + (c.val - 40) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 60
  · have hc := groupB5_check50 ⟨c.val - 50, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 50 + (c.val - 50) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 70
  · have hc := groupB5_check60 ⟨c.val - 60, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 60 + (c.val - 60) = c.val by omega))).symm.trans hc
  by_cases h : c.val < 80
  · have hc := groupB5_check70 ⟨c.val - 70, by have := c.isLt; omega⟩
    exact (congrArg groupB5Check (Fin.ext (show 70 + (c.val - 70) = c.val by omega))).symm.trans hc
  have hc := groupB5_check80 ⟨c.val - 80, by have := c.isLt; omega⟩
  exact (congrArg groupB5Check (Fin.ext (show 80 + (c.val - 80) = c.val by omega))).symm.trans hc


theorem groupB5_path (s : MachineState) (b : Fin 90)
    (pc : s.pc = 0x148c) (rank : s.getReg .x7 = BitVec.ofNat 64 b.val)
    (base : s.getReg .x30 = 0x22e0) :
    ∃ k c t, c ≤ 149 ∧ Steps image s k c t ∧ t.pc = 0x14e0 ∧
      (∀ j : Fin 3, t.getMem (exponentAddr5 ⟨j.val + 3, by omega⟩) =
        BitVec.ofNat 64 (unrankB5 b j)) ∧ BFrame s t := by
  have check := groupB5_verified b
  unfold groupB5Check at check
  cases run : cachedRun 0x14e0 150 0x148c (groupB5Entry b) with
  | none => rw [run] at check; cases check
  | some r =>
    rw [run] at check
    simp only [Bool.and_eq_true_iff] at check
    obtain ⟨⟨⟨cert, low⟩, mid⟩, high⟩ := check
    obtain ⟨pcT, cost, obl, regFrame, memFrame⟩ := certResult_sound cert s
    have sound := path_steps ((cachedRun_eq _ _ _ _).symm.trans run) obl
      (pin_entry (pin_entry (init_entry s pc) rank) base)
    refine ⟨_, _, r.toState s, cost, sound, pcT, ?_, ⟨regFrame, memFrame⟩⟩
    intro j
    fin_cases j
    · exact hasWord_sound low s
    · exact hasWord_sound mid s
    · exact hasWord_sound high s

def codewordAt (dec : HMsgDecoded) (ri : Fin 8) : Nat :=
  if h : ri.val < 7 then (dec.cws6 ⟨ri.val, h⟩).val else dec.cw7.val

end ShrincsGolfCandidate.V3.VerifyUnrank
