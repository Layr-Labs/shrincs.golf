import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeCall
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeStore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid low56)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (slot_access slot_addr_nat)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (word_add_cancel_left)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option maxErrors 5

private def init : SymState :=
  { SymState.init with regs := { RegFile.init with
    r20 := .c 0x1180#64, r21 := .c 0x00ffffffffffffff#64, r22 := .c 24#64,
    r23 := .c (nodeSlot 0), r25 := .c 139#64 } }

shrincs_block store := symRunAux {} sign_block_30d4 0x30d4#64 26 init

abbrev clobbers : List Reg := [.x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
  .x17, .x20, .x21, .x22, .x23, .x25]

theorem store_merge (s : MachineState) (i : Nat) (a : BitVec 256)
    (hi : i < 8) (hpc : s.pc = 0x30d4#64)
    (hAns : AnswerAt s a) (h19 : s.getReg .x19 = BitVec.ofNat 64 i)
    (h20 : s.getReg .x20 = 0x1180#64) (h21 : s.getReg .x21 = 0x00ffffffffffffff#64)
    (h22 : s.getReg .x22 = 24#64) (h23 : s.getReg .x23 = nodeSlot 0)
    (h25 : s.getReg .x25 = 139#64) :
    let t := store.res.toState s
    Steps signImage s 25 37 t ∧ t.pc = 0x308c#64 ∧ SlotAt t (nodeSlot i) (loNodeC a) ∧
      t.getReg .x8 = s.getReg .x8 + 2#64 ∧ t.getReg .x9 = s.getReg .x9 + 1#64 ∧
      RegsPreserved clobbers s t ∧
      MemEqOutside [((nodeSlot i).toNat, (nodeSlot i).toNat + 24)] s t := by
  have hp := nodeSlot_valid i (by omega)
  have he : init.toState s 0x30d4#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h20.symm | exact h21.symm | exact h22.symm | exact h23.symm | exact h25.symm
  let p := nodeSlot i
  have hbase : nodeSlot 0 + BitVec.ofNat 64 i * 24#64 = p := by
    change BitVec.ofNat 64 0xfff258 + BitVec.ofNat 64 i * BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_mul, bv_ofNat_add, Nat.mul_comm i 24]
    rfl
  have haddr (off : Word) : BitVec.ofNat 64 i * 24#64 + (nodeSlot 0 + off) = p + off := by
    rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i * 24#64) (nodeSlot 0), hbase]
  have h0 := haddr 0
  have h8 := haddr 8
  have h16 := haddr 16
  change BitVec.ofNat 64 i * 24#64 + 0xfff258#64 = p + 0#64 at h0
  change BitVec.ofNat 64 i * 24#64 + 0xfff260#64 = p + 8#64 at h8
  change BitVec.ofNat 64 i * 24#64 + 0xfff268#64 = p + 16#64 at h16
  rw [BitVec.add_zero] at h0
  have ha0 : accessValid p 8 = true := by simpa using slot_access p hp 0
  have ha1 : accessValid (p + 8#64) 8 = true := slot_access p hp 1
  have ha2 : accessValid (p + 16#64) 8 = true := slot_access p hp 2
  have hobl : ∀ o ∈ store.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    simp (config := {decide := true}) [store.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      BinOp.eval, h19, h0, h8, h16, ha0, ha1, ha2]
  have hs := (symRunAux_sound {} signImage s sign_block_30d4 0x30d4#64 26 init
    store.res store codeAt_sign_block_30d4 hobl).1
  rw [he] at hs
  obtain ⟨ha, hb, hc, hd⟩ := hAns
  have heq (k j : Word) : p + k = p + j ↔ k = j :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hz (k : Word) : p + k = p ↔ k = 0#64 := by
    simpa only [BitVec.add_zero] using heq k 0#64
  have hslot : SlotAt (store.res.toState s) p (loNodeC a) := by
    unfold SlotAt
    rw [chainSlot_answer]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [store.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h19, h0, h8, h16, heq, hz, eq_comm (a := p),
        ha, hb, hc, hd, low56, digitWord, BitVec.or_comm,
        show ∀ w : Word, rv64_remu w 139#64 = w % 139#64 from fun _ => rfl]
  have hm : MemEqOutside [(p.toNat, p.toNat + 24)] s (store.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk b hb e
    have hout := hb (p.toNat, p.toNat + 24) (by simp)
    rw [e] at hout
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have h8' : (p + 8#64).toNat = p.toNat + 8 := slot_addr_nat p hp 1
    have h16' : (p + 16#64).toNat = p.toNat + 16 := slot_addr_nat p hp 2
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, h19, h0, h8, h16, h8', h16'] at hout <;> omega
  exact ⟨hs, rfl, hslot, rfl, rfl, Base.SymState.regsPreserved rfl s _, hm⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeStore
