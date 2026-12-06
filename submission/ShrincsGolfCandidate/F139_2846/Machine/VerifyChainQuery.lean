import ShrincsGolfCandidate.F139_2846.Machine.VerifyChainAdvance
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyChainQuery

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000

def Padded (s : MachineState) (tree : Word) : Prop :=
  s.getMem 0x1008#64 = tree ∧ s.getMem 0x1020#64 = 0 ∧
  s.getMem 0x1028#64 = 0 ∧ s.getMem 0x1030#64 = 0 ∧ s.getMem 0x1038#64 = 0

def request (header tree : Word) (node : NodeC) : ShrincsGolf.Query :=
  qBlock1 (chainHeader header (nodeCBit120 node) 0) tree
    (nodeCWords node).1 (nodeCWords node).2 0 0 0 0

private theorem slot_nat (p : Word) (hp : SlotValid p) (j : Fin 3) :
    (p + BitVec.ofNat 64 (8 * j.val)).toNat = p.toNat + 8 * j.val := by
  have hb := hp.2.2
  have hj := j.isLt
  have hm : MEMORY_BYTES < 2 ^ 64 := by decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem slot_valid (p : Word) (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have hj := j.isLt
  have ⟨_, hal, hb⟩ := hp
  apply accessValid_of_nat <;> rw [slot_nat p hp j] <;> omega

private theorem slot_ne (p : Word) (hp : SlotValid p) (j : Fin 3) (a : Word) (ha : a.toNat < 0x1320) :
    p + BitVec.ofNat 64 (8 * j.val) ≠ a := by
  intro he
  have hn := congrArg BitVec.toNat he
  rw [slot_nat p hp j] at hn
  have hl := hp.1
  omega

private theorem header_eq (header : Word) (node : NodeC) (h : header.toNat < 2 ^ 60) :
    ((chainSlot node).2.2 <<< 60) ||| header = chainHeader header (nodeCBit120 node) 0 := by
  have hb := nodeCBit120_lt node
  have he : header = BitVec.ofNat 64 header.toNat := by simp
  unfold chainHeader chainSlot
  dsimp only
  rw [BitVec.or_comm]
  conv_lhs => rw [he]
  rw [bv_or_shift_eq_add h (by decide : 60 ≤ 64) (by omega)]
  congr 1
  omega

shrincs_block queryBlock := symRun { noAlias := true } verify_block_2958 0x2958#64 12

/-- Issue one verifier chain query with the header and tree supplied by the
    WOTS or BGS caller. -/
theorem hash_step (s : MachineState) (p header tree : Word) (node : NodeC)
    (hpc : s.pc = 0x2958#64) (hp : SlotValid p) (hn : SlotAt s p node)
    (hPad : Padded s tree)
    (hPtr : s.getReg .x17 = p) (hReq : s.getReg .x7 = 0x1000#64)
    (hDst : s.getReg .x12 = 0x1180#64) (hHdr : s.getReg .x15 = header)
    (hlim : header.toNat < 2 ^ 60) (hBit : s.getReg .x10 = (chainSlot node).2.2) :
    SimRun verifyImage s (qQuery (request header tree node)) 11 (fun t a c =>
      t.pc = 0x2984#64 ∧ AnswerAt t a ∧ Padded t tree ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨11, 140, 1, 1⟩) := by
  let u := queryBlock.res.toState s
  have hv0 : accessValid p 8 = true := by simpa using slot_valid p hp 0
  have hv1 : accessValid (p + 8#64) 8 = true := slot_valid p hp 1
  have hne0 : p ≠ 0x1000#64 := by simpa using slot_ne p hp 0 _ (by decide : (0x1000#64 : Word).toNat < 0x1320)
  have hne1 : p + 8#64 ≠ 0x1000#64 := slot_ne p hp 1 _ (by decide)
  have hne2 : p + 8#64 ≠ 0x1010#64 := slot_ne p hp 1 _ (by decide)
  have ho : queryBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, queryBlock.res, Oblig.all, Oblig.holds, Addr.eval,
      E.eval, hPtr, hReq, hv0, hv1, hne0, hne1, hne2]
  have hs := symRun_sound queryBlock codeAt_verify_block_2958 s hpc ho
  have hf := symRun_ecall queryBlock codeAt_verify_block_2958 s ho rfl
  have hu0 : u.getReg .x10 = 0x1000#64 := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = 0x1180#64 := hDst
  have ht0 : u.getReg .x5 = 0#64 := rfl
  have hv := hashArgumentsValid_of u 0x1000#64 0x1180#64 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = request header tree node := by
    obtain ⟨h0, h1, _⟩ := hn
    obtain ⟨h8, h20, h28, h30, h38⟩ := hPad
    unfold request
    apply hashInput_eq_qBlock1 u 0x1000#64 hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hPtr, hReq, hHdr, hBit, h0, h1, h8, h20, h28, h30, h38, header_eq header node hlim] <;> rfl
  have hframe : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [queryBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk address hAddress
    have hout := hAddress (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hReq]; intro he; rw [he] at hout; exact hout.elim (by decide) (by decide))
  refine (SimRun.steps_then hs (SimRun.of_hash hf ht0 hv hq)).conseq le_rfl ?_
  rintro t a c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  have haAt : AnswerAt (writeHash u a) a := by
    have h := writeHash_getMem_words u a
    rw [hu2] at h
    exact h
  refine ⟨rfl, haAt, ?_, ?_,
    hframe.append (writeHash_memEqOutside u a 0x1180#64 hu2 (by decide)), rfl⟩
  · have hwrite := writeHash_memEqOutside u a 0x1180#64 hu2 (by decide)
    obtain ⟨h8, h20, h28, h30, h38⟩ := hPad
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hwrite _ (by decide)] <;>
      simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval,
        hReq, h8, h20, h28, h30, h38]
  · intro r hr
    rw [writeHash_getReg]
    exact SymState.regsPreserved (st := queryBlock.res.st) rfl s _ r hr

end ShrincsGolfCandidate.F139_2846.Machine.VerifyChainQuery
