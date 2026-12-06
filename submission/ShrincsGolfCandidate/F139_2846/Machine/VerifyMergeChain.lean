import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeChain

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

def code := verify_block_2a3c

private def prepare := code.take 23

shrincs_block queryBlock := symRun {} prepare 0x1000#64 24

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def request (header tree : Word) (left right : NodeC) : Query :=
  qBlock1 (chainHeader header (nodeCBit120 left) (nodeCBit120 right)) tree
    (nodeCWords left).1 (nodeCWords left).2 (nodeCWords right).1 (nodeCWords right).2 0 0

private theorem slotAccess (p : Word) (h : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  obtain ⟨_, hal, hb⟩ := h
  have hj := j.isLt
  have hm : MEMORY_BYTES < 2 ^ 64 := by decide
  apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

private theorem header_eq (header : Word) (left right : NodeC) (hh : header.toNat < 2 ^ 60) :
    (((chainSlot left).2.2 <<< 60) ||| header) ||| ((chainSlot right).2.2 <<< 61) =
      chainHeader header (nodeCBit120 left) (nodeCBit120 right) := by
  have hl := nodeCBit120_lt left
  have hr := nodeCBit120_lt right
  have he : header = BitVec.ofNat 64 header.toNat := by simp
  unfold chainHeader chainSlot
  dsimp only
  rw [BitVec.or_comm (BitVec.ofNat 64 (nodeCBit120 left) <<< 60) header]
  conv_lhs => rw [he]
  rw [bv_or_shift_eq_add hh (by decide : 60 ≤ 64) (by omega),
    bv_or_shift_eq_add (by omega : header.toNat + nodeCBit120 left * 2 ^ 60 < 2 ^ 61)
      (by decide : 61 ≤ 64) (by omega)]
  congr 1
  omega

/-- Issue one chain-node merge after the caller has put the two slot
    addresses in the required order. -/
theorem merge {image : Image} {entry : Word} {ret : List (BitVec 32)}
    (hc : CodeAt image entry code) (hRet : CodeAt image (entry + 96#64) ret)
    (hInstr : ret[0]? = some 0x00008067#32)
    (s : MachineState) (p q header tree : Word) (left right : NodeC)
    (hpc : s.pc = entry) (hp : SlotValid p) (hq : SlotValid q)
    (hpa : s.getReg .x12 = p) (hqa : s.getReg .x13 = q)
    (hls : SlotAt s p left) (hrs : SlotAt s q right)
    (hh : s.getReg .x10 = header) (hlim : header.toNat < 2 ^ 60) (ht : s.getReg .x11 = tree) :
    SimRun image s (qQuery (request header tree left right)) 25 (fun t ans c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ AnswerAt t ans ∧ RegsPreserved clobbers s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨25, 154, 1, 1⟩) := by
  have hprepare : CodeAt image entry prepare := by
    simpa only [prepare, List.drop_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using CodeAt.sub hc 0 23 (by decide)
  have hlo : accessValid p 8 = true := by simpa using slotAccess p hp 0
  have hl1 : accessValid (p + 8#64) 8 = true := slotAccess p hp 1
  have hl2 : accessValid (p + 16#64) 8 = true := slotAccess p hp 2
  have hro : accessValid q 8 = true := by simpa using slotAccess q hq 0
  have hr1 : accessValid (q + 8#64) 8 = true := slotAccess q hq 1
  have hr2 : accessValid (q + 16#64) 8 = true := slotAccess q hq 2
  have ho : queryBlock.res.obligs s := by
    simp [Result.obligs, queryBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hpa, hqa,
      hlo, hl1, hl2, hro, hr1, hr2]
  let u := queryBlock.res.st.toState s (entry + 92#64)
  have hs := symRun_reloc queryBlock (by decide) hprepare s hpc ho
  have hReloc : queryBlock.res.pc.eval s + (entry - 0x1000#64) = entry + 92#64 := by
    change (0x1000#64 + 92#64) + (entry - 0x1000#64) = _
    exact bv_reloc_pc0 _ _
  rw [hReloc] at hs
  have hf : fetch image u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 23 _ rfl u rfl).trans decode_ecall
  have ht0 : u.getReg .x5 = 0#64 := rfl
  have hu0 : u.getReg .x10 = 0x1000#64 := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = 0x1180#64 := rfl
  have hv := hashArgumentsValid_of u 0x1000#64 0x1180#64 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hinput : hashInput u = request header tree left right := by
    obtain ⟨hl0, hl1, hl2⟩ := hls
    obtain ⟨hr0, hr1, hr2⟩ := hrs
    unfold request
    apply hashInput_eq_qBlock1 u 0x1000#64 hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hpa, hqa, hh, ht, hl0, hl1, hl2, hr0, hr1, hr2, header_eq header left right hlim] <;> rfl
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [queryBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk address hAddress
    have hout := hAddress (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro he; rw [he] at hout; exact hout.elim (by decide) (by decide))
  have hPrefix := SimRun.steps_then hs (SimRun.of_hash hf ht0 hv hinput)
  have hRun := hPrefix.then_steps (k := 1) (cyc := 1)
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (by
      rintro t a c ⟨_, ⟨rfl, _⟩, _, _⟩ _
      apply Steps.of_ret hRet 0 hInstr
      change (entry + 92#64) + 4#64 = (entry + 96#64) + 0#64
      rw [BitVec.add_zero, BitVec.add_assoc]
      rfl)
  refine hRun.conseq le_rfl ?_
  rintro t a c ⟨_, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  refine ⟨rfl, writeHash_getMem_words u a, ?_,
    hFrame.append (writeHash_memEqOutside u a 0x1180#64 hu2 (by decide)), rfl⟩
  intro r hr
  rw [MachineState.getReg_setPC, writeHash_getReg]
  exact SymState.regsPreserved (st := queryBlock.res.st) rfl s _ r hr

theorem verifyCode : CodeAt verifyImage 0x2a3c#64 code := codeAt_verify_block_2a3c

theorem signCode : CodeAt signImage 0x319c#64 code := codeAt_sign_block_319c

end ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeChain
