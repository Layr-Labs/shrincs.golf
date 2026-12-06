import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid nodeSlot_succ)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst (Cursor)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame slot_frame slot_access)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 8

abbrev input : Word := treeStack + 0x88#64
abbrev output : Word := SignBgsRunEdgeFirst.input
abbrev digestPtr : Word := treeStack + 0x78#64

abbrev incoming : Word := SignBgsRunEdgeFirst.output

private def init : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c treeStack) }

private theorem init_eq (s : MachineState) (pc : Word) (hp : s.pc = pc)
    (hsp : s.getReg .x2 = treeStack) : init.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext g
  cases g <;> first | rfl | exact hsp.symm

shrincs_block saveBranch := symRun {} sign_block_2fdc 0x2fdc#64 2
shrincs_block save := symRunAux {} sign_block_2fe0 0x2fe0#64 7 init
shrincs_block call := pathRun { noAlias := true } signImage sign_pc_chain 17 0x2ff8#64 init
shrincs_block store := symRunAux {} sign_block_3038 0x3038#64 12 init

abbrev saveClobbers : List Reg := [.x10, .x11, .x12]

theorem save_prefix (s : MachineState) (p : Word) (x : NodeC) (hit : Prop) [Decidable hit]
    (hp : SlotValid p) (hpc : s.pc = 0x2fdc#64) (hsp : s.getReg .x2 = treeStack)
    (h24 : s.getReg .x24 = (if hit then 1#64 else 0#64)) (h19 : s.getReg .x19 = p)
    (hx : SlotAt s incoming x) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 7 ∧ t.pc = 0x2ff8#64 ∧
      (hit → SlotAt t p x) ∧ RegsPreserved saveClobbers s t ∧
      MemEqOutside (if hit then [(p.toNat, p.toNat + 24)] else []) s t := by
  let u := saveBranch.res.toState s
  have hs := symRun_sound saveBranch codeAt_sign_block_2fdc s hpc (by simp [Result.obligs, saveBranch.res, Oblig.all])
  by_cases hh : hit
  · have huPc : u.pc = 0x2fe0#64 := by
      simp only [u, Result.toState_pc, saveBranch.res, E.eval, CmpOp.eval, h24, if_pos hh]
      decide
    have hu19 : u.getReg .x19 = p := h19
    have hobl : ∀ a ∈ save.res.st.obl, a.holds u := by
      apply (Oblig.all_iff _ _).mp
      have ha := slot_access p hp 0
      have hb := slot_access p hp 1
      have hc := slot_access p hp 2
      simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at ha
      change accessValid (p + 8#64) 8 = true at hb
      change accessValid (p + 16#64) 8 = true at hc
      simpa [save.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hu19, ha, hb, hc]
    let t := save.res.toState u
    have ht := (symRunAux_sound {} signImage u sign_block_2fe0 0x2fe0#64 7 init
      save.res save codeAt_sign_block_2fe0 hobl).1
    rw [init_eq _ _ huPc hsp] at ht
    have hne (a b : Nat) (hab : a ≠ b) (ha : a < 3) (hb : b < 3) :
        p + BitVec.ofNat 64 (8 * a) ≠ p + BitVec.ofNat 64 (8 * b) := by
      intro he
      have h := CommonSub.word_add_cancel_left he
      interval_cases a <;> interval_cases b <;> first | contradiction | exact (by decide : _ ≠ _) h
    obtain ⟨h0, h1, h2⟩ := hx
    have htSlot : SlotAt t p x := by
      have h01 : p ≠ p + 8#64 := by simpa using hne 0 1 (by decide) (by decide) (by decide)
      have h02 : p ≠ p + 16#64 := by simpa using hne 0 2 (by decide) (by decide) (by decide)
      have h12 : p + 8#64 ≠ p + 16#64 := hne 1 2 (by decide) (by decide) (by decide)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [t, save.res, memEval, E.eval, Addr.eval, hu19, h01, h02, h12, Ne.symm h01,
          Ne.symm h02, Ne.symm h12] <;> first | exact h0 | exact h1 | exact h2
    have hm : MemEqOutside [(p.toNat, p.toNat + 24)] u t := by
      apply SymState.memEqOutside u
      intro kv hk b hb e
      have hh := hb (p.toNat, p.toNat + 24) (by simp)
      rw [e] at hh
      simp only [save.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      all_goals
        simp only [Addr.eval, E.eval, hu19, BitVec.add_zero, Prod.fst, Prod.snd] at hh
        first
        | omega
        | have he := SignBgsRunMem.slot_addr_nat p hp 1
          change (p + 8#64).toNat = p.toNat + 8 at he
          omega
        | have he := SignBgsRunMem.slot_addr_nat p hp 2
          change (p + 16#64).toNat = p.toNat + 16 at he
          omega
    use t, 7, hs.trans ht, le_rfl, rfl, fun _ => htSlot
    have hregs : RegsPreserved (saveClobbers ++ [.x2]) u t :=
      Base.SymState.regsPreserved rfl u _
    refine ⟨?_, by simpa only [if_pos hh] using
      (show MemEqOutside [(p.toNat, p.toNat + 24)] s t from fun a ha => hm a ha)⟩
    intro g hg
    by_cases h : g = .x2
    · subst g
      exact hsp.symm
    · have hbranch : RegsPreserved [] s u := Base.SymState.regsPreserved rfl s _
      exact (hregs g (by simpa [h] using hg)).trans (hbranch g (by simp))
  · have huPc : u.pc = 0x2ff8#64 := by
      simp only [u, Result.toState_pc, saveBranch.res, E.eval, CmpOp.eval, h24, if_neg hh]
      decide
    exact ⟨u, 1, hs, by decide, huPc, fun h => (hh h).elim, Base.SymState.regsPreserved rfl s _,
      fun _ _ => rfl⟩

abbrev callFrame : List (Nat × Nat) := [(0xfff1f8, 0xfff210)]
abbrev callClobbers : List Reg := [.x1, .x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24]

theorem second_call (s : MachineState) (r o d i start cap : Nat) (ta : Word) (x : NodeC)
    (hpc : s.pc = 0x2ff8#64) (hsp : s.getReg .x2 = treeStack)
    (h23 : s.getReg .x23 = w0BgsEdge r o d i 0) (h22 : s.getReg .x22 = BitVec.ofNat 64 start)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 cap) (hptr : s.getMem digestPtr = digest)
    (hpos : s.getMem digest = ta) (hx : SlotAt s incoming x) :
    let t := call.res.toState s
    Steps signImage s 16 16 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x3038#64 ∧
      t.getReg .x24 = digest ∧
      SignChainEnter.Args t input output treeStack (w0BgsEdge r o d i 0)
        SignBgsRunChain.edgeStride ta start cap x ∧
      RegsPreserved callClobbers s t ∧ MemEqOutside callFrame s t := by
  have hobl : ∀ a ∈ call.res.st.obl, a.holds s := by
    apply (Oblig.all_iff _ _).mp
    have he : s.getMem 0xfff1e8#64 = digest := hptr
    simp (config := {decide := true}) [call.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, he]
  have hs := (pathRun_sound { noAlias := true } signImage sign_pc_chain s 17 0x2ff8#64 init
    call.res call hobl).1
  rw [init_eq _ _ hpc hsp] at hs
  obtain ⟨h0, h1, h2⟩ := hx
  have hp : (call.res.toState s).getReg .x24 = digest := hptr
  have ht : (call.res.toState s).getReg .x13 = ta := by
    change s.getMem (s.getMem digestPtr) = ta
    rw [hptr, hpos]
  exact ⟨hs, rfl, rfl, hp, ⟨rfl, rfl, rfl, h23, ht, rfl, h22, h21, h0, h1, h2⟩,
    Base.SymState.regsPreserved rfl s _, fixed_frame s call.res _ rfl⟩

abbrev storeFrame (i : Nat) : List (Nat × Nat) := [((nodeSlot i).toNat, (nodeSlot i).toNat + 24)]
abbrev storeClobbers : List Reg := [.x2, .x10, .x11, .x12, .x13, .x25, .x26, .x27]

theorem finish (s : MachineState) (i count : Nat) (x : NodeC) (hi : i < count) (hn : count ≤ 16)
    (hpc : s.pc = 0x3038#64) (hsp : s.getReg .x2 = treeStack)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (8388608 * count))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 i) (h26 : s.getReg .x26 = nodeSlot i)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (8388608 * i)) (hx : SlotAt s output x) :
    let t := store.res.toState s
    Steps signImage s 11 11 t ∧ t.pc = (if i + 1 < count then 0x2f6c#64 else 0x3064#64) ∧
      t.getReg .x2 = treeStack ∧ t.getReg .x25 = BitVec.ofNat 64 (i + 1) ∧
      t.getReg .x26 = nodeSlot (i + 1) ∧ t.getReg .x27 = BitVec.ofNat 64 (8388608 * (i + 1)) ∧
      SlotAt t (nodeSlot i) x ∧ RegsPreserved storeClobbers s t ∧ MemEqOutside (storeFrame i) s t := by
  have hi' : i < 16 := by omega
  have hobl : ∀ a ∈ store.res.st.obl, a.holds s := by
    apply (Oblig.all_iff _ _).mp
    interval_cases i <;>
      simp (config := {decide := true}) [store.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, h26, nodeSlot]
  have hs := (symRunAux_sound {} signImage s sign_block_3038 0x3038#64 12 init
    store.res store codeAt_sign_block_3038 hobl).1
  rw [init_eq _ _ hpc hsp] at hs
  obtain ⟨h0, h1, h2⟩ := hx
  have hslot : SlotAt (store.res.toState s) (nodeSlot i) x := by
    refine ⟨?_, ?_, ?_⟩ <;> interval_cases i <;>
      simp (config := {decide := true}) [store.res, memEval, E.eval, Addr.eval, h26, nodeSlot] <;>
      first | exact h0 | exact h1 | exact h2
  have hm : MemEqOutside (storeFrame i) s (store.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk b hb e
    have hh := hb ((nodeSlot i).toNat, (nodeSlot i).toNat + 24) (by simp [storeFrame])
    rw [e] at hh
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> interval_cases i <;>
      simp (config := {decide := true}) [Addr.eval, E.eval, h26, nodeSlot] at hh
  refine ⟨hs, ?_, rfl, ?_, ?_, ?_, hslot, Base.SymState.regsPreserved rfl s _, hm⟩
  · simp only [Result.toState_pc, store.res, E.eval, CmpOp.eval, BinOp.eval, h18, h27]
    have he : BitVec.ofNat 64 (8388608 * i) + 8388608#64 = BitVec.ofNat 64 (8388608 * (i + 1)) := by
      rw [bv_ofNat_add, Nat.mul_add]
    rw [he]
    have heq : BitVec.ofNat 64 (8388608 * count) = BitVec.ofNat 64 (8388608 * (i + 1)) ↔ i + 1 = count := by
      constructor
      · intro hh
        have h := congrArg BitVec.toNat hh
        simp only [bv_ofNat_toNat_of_lt (by omega : 8388608 * count < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : 8388608 * (i + 1) < 2 ^ 64)] at h
        omega
      · intro hh
        rw [hh]
    by_cases hlt : i + 1 < count
    · have hne := mt heq.mp (show i + 1 ≠ count by omega)
      simp [hlt, hne, Ne.symm hne]
    · have hEq := heq.mpr (show i + 1 = count by omega)
      simp [hlt, hEq]
  · change (wordResult .add ((s.getReg .x25).truncate 32) 1#32).signExtend 64 = _
    rw [h25]
    interval_cases i <;> rfl
  · change s.getReg .x26 + 24#64 = _
    rw [h26, nodeSlot_succ]
  · change s.getReg .x27 + 8388608#64 = _
    rw [h27, bv_ofNat_add, Nat.mul_add]

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeTail
