import ShrincsGolfCandidate.V3.SignCommon

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsUnrank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv SignCommon BgsCode

private def decoded : Array (Option Instruction) :=
  ((Images.signCode.drop 194).take 91).toArray.map decodeInstruction

private def cachedFetch (pc : Word) : Option Instruction :=
  if pc.toNat % 4 = 0 ∧ 0x1308 ≤ pc.toNat ∧ pc.toNat < 0x1474 then
    (decoded[(pc.toNat - 0x1308) / 4]?).join
  else fetch Images.signImage (initialMachine.setPC pc)

private theorem cachedFetch_eq (pc : Word) :
    cachedFetch pc = fetch Images.signImage (initialMachine.setPC pc) := by
  unfold cachedFetch
  split <;> rename_i h
  · unfold fetch
    have eq : (initialMachine.setPC pc).pc = pc := rfl
    have codeOk : 0x1000 ≤ pc.toNat ∧ pc.toNat % 4 = 0 := ⟨by omega, h.1⟩
    simp only [eq, if_pos codeOk, decoded, Array.getElem?_map, List.getElem?_toArray]
    rw [List.getElem?_take, if_pos (by omega : (pc.toNat - 0x1308) / 4 < 91), List.getElem?_drop]
    rw [show 194 + (pc.toNat - 0x1308) / 4 = (pc.toNat - 0x1000) / 4 by omega]
    change (Images.signCode[(pc.toNat - 0x1000) / 4]?.map decodeInstruction).join =
      (match Images.signCode[(pc.toNat - 0x1000) / 4]? with
        | some word => decodeInstruction word
        | none => none)
    cases Images.signCode[(pc.toNat - 0x1000) / 4]? <;> rfl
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
    cachedRun stop fuel pc state = pathRun {} Images.signImage stop fuel pc state := by
  induction fuel generalizing pc state with
  | zero => rfl
  | succ fuel ih =>
    simp only [cachedRun, pathRun, cachedFetch_eq, ih]
    rfl

private def groupAEntry (i : Nat) : SymState :=
  { SymState.init with regs := RegFile.init.set .x6 (.c (BitVec.ofNat 64 i)) }

private def groupBEntry (i : Nat) : SymState :=
  { SymState.init with regs :=
      (RegFile.init.set .x7 (.c (BitVec.ofNat 64 i))).set .x30 (.c 0x22e0) }

private theorem groupAEntry_toState (s : MachineState) (i : Nat) (pc : Word)
    (hp : s.pc = pc) (hi : s.getReg .x6 = BitVec.ofNat 64 i) : (groupAEntry i).toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hi.symm

private theorem groupBEntry_toState (s : MachineState) (i : Nat) (pc : Word)
    (hp : s.pc = pc) (hi : s.getReg .x7 = BitVec.ofNat 64 i) (hptr : s.getReg .x30 = 0x22e0) :
    (groupBEntry i).toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hi.symm | exact hptr.symm

private def readConst (r : Result) (a : Word) : Option Word :=
  match readMem {} ⟨none, a⟩ r.st.mem with
  | some (.c w, []) => some w
  | _ => none

private theorem readConst_sound {r : Result} {a v : Word} {s : MachineState}
    (h : readConst r a = some v) : (r.toState s).getMem a = v := by
  unfold readConst at h
  split at h
  · rename_i w hm
    have he : w = v := Option.some.inj h
    subst w
    exact Result.toState_getMem_of_read r s hm trivial
  · contradiction

private def preservesUnrankReg (r : Result) (reg : Reg) : Bool :=
  E.beq (r.st.regs.get reg) (.reg reg)

def savedDuringUnrank : List Reg :=
  [.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x31]

private def checkUnrank (r : Result) (pc : Word) (fuel : Nat)
    (mem : List (Word × Word)) : Bool :=
  E.beq r.pc (.c pc) && decide (r.steps < fuel) && decide (r.cycles = r.steps) &&
  r.st.obl.isEmpty && savedDuringUnrank.all (preservesUnrankReg r) &&
  mem.all (fun p => decide (readConst r p.1 = some p.2)) &&
  r.st.mem.all (fun p => p.1.base.isNone && mem.any (fun q => p.1.off == q.1))

private def groupAPc (short : Bool) : Word := if short then 0x13dc else 0x1308
private def groupBPc (short : Bool) : Word := if short then 0x1438 else 0x1340

private def groupABudget (short : Bool) : Nat := if short then 150 else 60
private def groupBBudget (short : Bool) : Nat := if short then 160 else 1100

private def groupARun (short : Bool) (i : Nat) : Option Result :=
  cachedRun (groupBPc short) (groupABudget short) (groupAPc short) (groupAEntry i)

private def groupBRun (short : Bool) (i : Nat) : Option Result :=
  cachedRun 0x1474 (groupBBudget short) (groupBPc short) (groupBEntry i)

private def groupAMem (a : Fin 3 → Nat) : List (Word × Word) :=
  [(0x22e0, BitVec.ofNat 64 (a 0)), (0x22e8, BitVec.ofNat 64 (a 1)),
    (0x22f0, BitVec.ofNat 64 (a 2))]

private def groupB6Mem (b : Fin 4 → Nat) : List (Word × Word) :=
  [(0x22f8, BitVec.ofNat 64 (b 0)), (0x2300, BitVec.ofNat 64 (b 1)),
    (0x2308, BitVec.ofNat 64 (b 2)), (0x2310, BitVec.ofNat 64 (b 3))]

private def groupB5Mem (b : Fin 3 → Nat) : List (Word × Word) :=
  [(0x22f8, BitVec.ofNat 64 (b 0)), (0x2300, BitVec.ofNat 64 (b 1)), (0x2310, BitVec.ofNat 64 (b 2))]

private def groupAWitness (short : Bool) (a : Fin 3 → Nat) (r : Result) : Bool :=
  checkUnrank r (groupBPc short) (groupABudget short) (groupAMem a) &&
    E.beq (r.st.regs.get .x30) (.c 0x22e0) && preservesUnrankReg r .x7

private def groupBWitness (short : Bool) (mem : List (Word × Word)) (r : Result) : Bool :=
  checkUnrank r 0x1474 (groupBBudget short) mem

set_option maxHeartbeats 0 in
private theorem groupA6_checked (i : Fin 21) :
    (groupARun false i.val).any (groupAWitness false (unrankA6 i)) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem groupA5_checked (i : Fin 46) :
    (groupARun true i.val).any (groupAWitness true (unrankA5 i)) = true := by
  fin_cases i <;> decide +kernel

private def checkB6Input (i : Nat) : Bool :=
  if hi : i < 324 then (groupBRun false i).any (groupBWitness false (groupB6Mem (unrankB6 ⟨i, hi⟩)))
  else false

set_option maxHeartbeats 0 in
private theorem groupB6_checkedBlock (b : Fin 27) :
    (List.range' (12 * b.val) 12).all checkB6Input = true := by
  fin_cases b <;> decide +kernel

private theorem groupB6_checked (i : Fin 324) :
    (groupBRun false i.val).any (groupBWitness false (groupB6Mem (unrankB6 i))) = true := by
  let b : Fin 27 := ⟨i.val / 12, by have := i.isLt; omega⟩
  have hm : i.val ∈ List.range' (12 * b.val) 12 := by
    simp only [List.mem_range'_1, b]
    omega
  have hv := List.all_eq_true.mp (groupB6_checkedBlock b) i.val hm
  simpa only [checkB6Input, dif_pos i.isLt] using hv

private def checkB5Input (i : Nat) : Bool :=
  if hi : i < 74 then (groupBRun true i).any (groupBWitness true (groupB5Mem (unrankB5 ⟨i, hi⟩)))
  else false

set_option maxHeartbeats 0 in
private theorem groupB5_checkedBlock (b : Fin 8) :
    (List.range' (10 * b.val) (min 10 (74 - 10 * b.val))).all checkB5Input = true := by
  fin_cases b <;> decide +kernel

private theorem groupB5_checked (i : Fin 74) :
    (groupBRun true i.val).any (groupBWitness true (groupB5Mem (unrankB5 i))) = true := by
  let b : Fin 8 := ⟨i.val / 10, by have := i.isLt; omega⟩
  have hm : i.val ∈ List.range' (10 * b.val) (min 10 (74 - 10 * b.val)) := by
    simp only [List.mem_range'_1, b]
    have := i.isLt
    omega
  have hv := List.all_eq_true.mp (groupB5_checkedBlock b) i.val hm
  simpa only [checkB5Input, dif_pos i.isLt] using hv

private theorem checkUnrank_sound {r : Result} {pc : Word} {fuel : Nat}
    {mem : List (Word × Word)} (h : checkUnrank r pc fuel mem = true)
    (s : MachineState) :
    r.obligs s ∧ r.steps < fuel ∧ r.cycles = r.steps ∧ (r.toState s).pc = pc ∧
      (∀ a v, (a, v) ∈ mem → (r.toState s).getMem a = v) ∧
      (∀ reg ∈ savedDuringUnrank, (r.toState s).getReg reg = s.getReg reg) ∧
      Frame s (r.toState s) (fun a => ∃ v, (BitVec.ofNat 64 a, v) ∈ mem) := by
  simp only [checkUnrank, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hpc, hsteps⟩, hcy⟩, ho⟩, hr⟩, hmem⟩, hwrites⟩ := h
  refine ⟨?_, hsteps, hcy, ?_, ?_, ?_, ?_⟩
  · cases hh : r.st.obl <;> simp_all [Result.obligs, Oblig.all]
  · have hEq := E.beq_eq hpc
    rw [Result.toState_pc, hEq]
    rfl
  · intro a v hv
    exact readConst_sound (of_decide_eq_true (List.all_eq_true.mp hmem _ hv))
  · intro reg hreg
    have he := E.beq_eq (List.all_eq_true.mp hr _ hreg)
    rw [Result.toState_getReg, he]
    rfl
  · intro a _ hnot
    apply Result.toState_getMem_frame
    intro p hp haddr
    have hw := List.all_eq_true.mp hwrites p hp
    simp only [Bool.and_eq_true] at hw
    have he : p.1.base = none := by cases hbase : p.1.base <;> simp_all
    have ha : p.1.eval s = p.1.off := by simp [Addr.eval, he]
    have hany := hw.2
    rw [List.any_eq_true] at hany
    obtain ⟨⟨dst, val⟩, hp', he'⟩ := hany
    have heq : p.1.off = dst := by simpa only [beq_iff_eq] using he'
    apply hnot
    exact ⟨val, (haddr.trans (ha.trans heq)) ▸ hp'⟩

private theorem groupA_steps (short : Bool) (s : MachineState) (i : Nat) (a : Fin 3 → Nat)
    (hp : s.pc = groupAPc short) (hi : s.getReg .x6 = BitVec.ofNat 64 i)
    (hcheck : (groupARun short i).any (groupAWitness short a) = true) :
    ∃ (t : MachineState) (k : Nat), Steps Images.signImage s k k t ∧ k < groupABudget short ∧
      t.pc = groupBPc short ∧ t.getReg .x30 = 0x22e0 ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ j : Fin 3, MemWord t (0x22e0 + 8 * j.val) (BitVec.ofNat 64 (a j))) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧
      Frame s t (fun p => ∃ v, (BitVec.ofNat 64 p, v) ∈ groupAMem a) := by
  simp only [Option.any_eq_true, groupARun, cachedRun_eq] at hcheck
  obtain ⟨r, hr, hc⟩ := hcheck
  simp only [groupAWitness, Bool.and_eq_true] at hc
  obtain ⟨⟨hc, hp'⟩, hindex⟩ := hc
  obtain ⟨hob, hk, hcy, htpc, hw, hregs, hframe⟩ := checkUnrank_sound hc s
  have hs := (pathRun_sound {} Images.signImage (groupBPc short) s _ _ _ _ hr
    ((Oblig.all_iff s _).mp hob)).1
  rw [groupAEntry_toState s i _ hp hi, hcy] at hs
  have hptr : (r.toState s).getReg .x30 = 0x22e0 := by
    rw [Result.toState_getReg, E.beq_eq hp']; rfl
  have h7 : (r.toState s).getReg .x7 = s.getReg .x7 := by
    rw [Result.toState_getReg, E.beq_eq hindex]; rfl
  refine ⟨_, r.steps, hs, hk, htpc, hptr, h7, ?_, hregs, hframe⟩
  intro j
  fin_cases j <;> apply hw <;> simp [groupAMem]

private theorem groupB_steps (short : Bool) (s : MachineState) (i : Nat) (mem : List (Word × Word))
    (hp : s.pc = groupBPc short) (hi : s.getReg .x7 = BitVec.ofNat 64 i)
    (hptr : s.getReg .x30 = 0x22e0)
    (hcheck : (groupBRun short i).any (groupBWitness short mem) = true) :
    ∃ (t : MachineState) (k : Nat), Steps Images.signImage s k k t ∧ k < groupBBudget short ∧
      t.pc = 0x1474 ∧ (∀ a v, (a, v) ∈ mem → t.getMem a = v) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧
      Frame s t (fun p => ∃ v, (BitVec.ofNat 64 p, v) ∈ mem) := by
  simp only [Option.any_eq_true, groupBRun, cachedRun_eq] at hcheck
  obtain ⟨r, hr, hc⟩ := hcheck
  obtain ⟨hob, hk, hcy, htpc, hw, hregs, hframe⟩ := checkUnrank_sound hc s
  have hs := (pathRun_sound {} Images.signImage 0x1474 s _ _ _ _ hr
    ((Oblig.all_iff s _).mp hob)).1
  rw [groupBEntry_toState s i _ hp hi hptr, hcy] at hs
  exact ⟨_, _, hs, hk, htpc, hw, hregs, hframe⟩

theorem unrankA5_steps (s : MachineState) (i : Fin 46) (hp : s.pc = 0x13dc)
    (hi : s.getReg .x6 = BitVec.ofNat 64 i.val) :
    ∃ (t : MachineState) (k : Nat), Steps Images.signImage s k k t ∧ k < 150 ∧
      t.pc = 0x1438 ∧ t.getReg .x30 = 0x22e0 ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ j : Fin 3, MemWord t (0x22e0 + 8 * j.val) (BitVec.ofNat 64 (unrankA5 i j))) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧
      Frame s t (fun a => 0x22e0 ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < 0x22f8) := by
  obtain ⟨t, k, hk, hb, ht, hptr, hr, hm, hs, hf⟩ := groupA_steps true s i.val _ hp hi (groupA5_checked i)
  refine ⟨t, k, hk, hb, ht, hptr, hr, hm, hs, hf.weaken ?_⟩
  rintro a ⟨v, h⟩
  simp only [groupAMem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> decide

theorem unrankB5_steps (s : MachineState) (i : Fin 74) (hp : s.pc = 0x1438)
    (hi : s.getReg .x7 = BitVec.ofNat 64 i.val) (hptr : s.getReg .x30 = 0x22e0) :
    ∃ (t : MachineState) (k : Nat), Steps Images.signImage s k k t ∧ k < 160 ∧
      t.pc = 0x1474 ∧
      (∀ j : Fin 3, MemWord t (if j.val = 2 then 0x2310 else 0x22f8 + 8 * j.val) (BitVec.ofNat 64 (unrankB5 i j))) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧
      Frame s t (fun a => 0x22f8 ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < 0x2318) := by
  obtain ⟨t, k, hk, hb, ht, hm, hs, hf⟩ := groupB_steps true s i.val _ hp hi hptr (groupB5_checked i)
  refine ⟨t, k, hk, hb, ht, ?_, hs, hf.weaken ?_⟩
  · intro j
    fin_cases j <;> apply hm <;> simp [groupB5Mem]
  · rintro a ⟨v, h⟩
    simp only [groupB5Mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> decide

theorem unrankA6_steps (s : MachineState) (i : Fin 21) (hp : s.pc = 0x1308)
    (hi : s.getReg .x6 = BitVec.ofNat 64 i.val) :
    ∃ (t : MachineState) (k : Nat), Steps Images.signImage s k k t ∧ k < 60 ∧
      t.pc = 0x1340 ∧ t.getReg .x30 = 0x22e0 ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ j : Fin 3, MemWord t (0x22e0 + 8 * j.val) (BitVec.ofNat 64 (unrankA6 i j))) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧
      Frame s t (fun a => 0x22e0 ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < 0x22f8) := by
  obtain ⟨t, k, hk, hb, ht, hptr, hr, hm, hs, hf⟩ := groupA_steps false s i.val _ hp hi (groupA6_checked i)
  refine ⟨t, k, hk, hb, ht, hptr, hr, hm, hs, hf.weaken ?_⟩
  rintro a ⟨v, h⟩
  simp only [groupAMem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> decide

theorem unrankB6_steps (s : MachineState) (i : Fin 324) (hp : s.pc = 0x1340)
    (hi : s.getReg .x7 = BitVec.ofNat 64 i.val) (hptr : s.getReg .x30 = 0x22e0) :
    ∃ (t : MachineState) (k : Nat), Steps Images.signImage s k k t ∧ k < 1100 ∧
      t.pc = 0x1474 ∧
      (∀ j : Fin 4, MemWord t (0x22f8 + 8 * j.val) (BitVec.ofNat 64 (unrankB6 i j))) ∧
      (∀ r ∈ savedDuringUnrank, t.getReg r = s.getReg r) ∧
      Frame s t (fun a => 0x22f8 ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < 0x2318) := by
  obtain ⟨t, k, hk, hb, ht, hm, hs, hf⟩ := groupB_steps false s i.val _ hp hi hptr (groupB6_checked i)
  refine ⟨t, k, hk, hb, ht, ?_, hs, hf.weaken ?_⟩
  · intro j
    fin_cases j <;> apply hm <;> simp [groupB6Mem]
  · rintro a ⟨v, h⟩
    simp only [groupB6Mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> decide

end ShrincsGolfCandidate.V3.SignBgsUnrank
