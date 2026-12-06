import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_and_mask_toNat word_add_cancel_left)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def nodeSlot (i : Nat) : Word := BitVec.ofNat 64 (0xfff258 + 24 * i)

theorem nodeSlot_valid (i : Nat) (hi : i < 16) : SlotValid (nodeSlot i) := by
  unfold SlotValid nodeSlot MEMORY_BYTES
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem nodeSlot_succ (i : Nat) : nodeSlot (i + 1) = nodeSlot i + 24#64 := by
  unfold nodeSlot
  calc
    BitVec.ofNat 64 (0xfff258 + 24 * (i + 1)) =
        BitVec.ofNat 64 (0xfff258 + 24 * i + 24) := congrArg (BitVec.ofNat 64) (by omega)
    _ = _ := (bv_ofNat_add (0xfff258 + 24 * i) 24).symm

theorem slotAccess {p : Word} (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  obtain ⟨_, ha, hr⟩ := hp
  have hj := j.isLt
  unfold MEMORY_BYTES at hr
  apply accessValid_of_nat <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega

theorem low56 (a : Word) : a &&& 0x00ffffffffffffff#64 = a <<< 8 >>> 8 := by
  apply BitVec.eq_of_toNat_eq
  exact (bv_and_mask_toNat a 56 (by decide)).trans
    (bv_shl_shr_toNat a 8 (by decide)).symm

private def init : SymState :=
  { SymState.init with regs :=
    ((RegFile.init.set .x2 (.c treeStack)).set .x20 (.c 0x1180#64)).set .x9 (.c 139#64) }

shrincs_block store := symRunAux {} sign_block_2e48 0x2e48#64 29 init

abbrev storeClobbers : List Reg :=
  [.x2, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x20, .x21, .x22, .x26, .x27]

private theorem accessArgs (s : MachineState) (p : Word)
    (hp : SlotValid p) (hn : s.getReg .x26 = p + 16#64) :
    ∀ o ∈ store.res.st.obl, o.holds s := by
  have h0 : accessValid p 8 = true := by simpa using slotAccess hp 0
  have h1 : accessValid (p + 8#64) 8 = true := slotAccess hp 1
  have h2 : accessValid (p + 16#64) 8 = true := slotAccess hp 2
  have he0 : p + 16#64 + 0xfffffffffffffff0#64 = p := by
    rw [BitVec.add_assoc]; simp
  have he1 : p + 16#64 + 0xfffffffffffffff8#64 = p + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  apply (Oblig.all_iff _ _).mp
  simp (config := {decide := true}) [store.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    hn, he0, he1, h0, h1, h2]

/-- Store the folded leaf reply in the current tree slot and advance the
leaf iteration registers. -/
theorem store_leaf (s : MachineState) (i : Nat) (a : BitVec 256)
    (hi : i < 16) (hpc : s.pc = 0x2e48#64) (hsp : s.getReg .x2 = treeStack)
    (ha : s.getReg .x20 = 0x1180#64) (hradix : s.getReg .x9 = 139#64)
    (hmask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64)
    (hn : s.getReg .x26 = nodeSlot i + 16#64) (hAnswer : AnswerAt s a) :
    let t := store.res.toState s
    Steps signImage s 28 37 t ∧ t.pc = 0x2c50#64 ∧
      SlotAt t (nodeSlot i) (loNodeC a) ∧
      t.getReg .x19 = s.getReg .x19 + 1#64 ∧ t.getReg .x22 = s.getReg .x22 + 24#64 ∧
      t.getReg .x26 = nodeSlot (i + 1) + 16#64 ∧ t.getReg .x27 = s.getReg .x27 + 1#64 ∧
      t.getReg .x21 = s.getReg .x21 + 0x100000#64 ∧
      RegsPreserved storeClobbers s t ∧
      MemEqOutside [((nodeSlot i).toNat, (nodeSlot i).toNat + 24)] s t := by
  let p := nodeSlot i
  have hinit : init.toState s 0x2e48#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact ha.symm | exact hradix.symm
  have hs := (symRunAux_sound {} signImage s sign_block_2e48 0x2e48#64 29 init
    store.res store codeAt_sign_block_2e48 (accessArgs s p (nodeSlot_valid i hi) hn)).1
  rw [hinit] at hs
  have he0 : p + 16#64 + 0xfffffffffffffff0#64 = p := by
    rw [BitVec.add_assoc]; simp
  have he1 : p + 16#64 + 0xfffffffffffffff8#64 = p + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  have hd (off off' : Word) : p + off = p + off' ↔ off = off' :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hz (off : Word) : p + off = p ↔ off = 0#64 := by
    simpa only [BitVec.add_zero] using hd off 0#64
  have hslot : SlotAt (store.res.toState s) p (loNodeC a) := by
    obtain ⟨h0, h1, h2, h3⟩ := hAnswer
    unfold SlotAt
    rw [chainSlot_answer]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [store.res, memEval, Addr.eval, E.eval, BinOp.eval,
        show s.getReg .x26 = p + 16#64 from hn, he0, he1, hd, hz, eq_comm (a := p),
        h0, h1, h2, h3, hmask, low56, digitWord, BitVec.or_comm,
        show ∀ w : Word, rv64_remu w 139#64 = w % 139#64 from fun _ => rfl]
  have hnext : (store.res.toState s).getReg .x26 = nodeSlot (i + 1) + 16#64 := by
    change s.getReg .x26 + 24#64 = _
    rw [hn, nodeSlot_succ, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have hframe : MemEqOutside [(p.toNat, p.toNat + 24)] s (store.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk b hb he
    have hout := hb (p.toNat, p.toNat + 24) (by simp)
    rw [he] at hout
    have hlim := (nodeSlot_valid i hi).2.2
    change p.toNat + 24 ≤ 2 ^ 24 at hlim
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, show s.getReg .x26 = p + 16#64 from hn, he0, he1,
        BitVec.add_zero, BitVec.toNat_add, show (8#64 : Word).toNat = 8 by rfl,
        show (16#64 : Word).toNat = 16 by rfl] at hout <;> omega
  exact ⟨hs, rfl, hslot, rfl, rfl, hnext, rfl, rfl,
    Base.SymState.regsPreserved (st := store.res.st) rfl s _, hframe⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore
