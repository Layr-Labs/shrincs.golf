import ShrincsGolfCandidate.F139_2846.Machine.Base
import ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.FoldedHash

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def code : List (BitVec 32) := sign_block_1770

theorem sign_code : CodeAt signImage sign_pc_hash_message code :=
  codeAt_sign_block_1770

theorem verify_code : CodeAt verifyImage verify_pc_hash_message code :=
  codeAt_verify_block_1a60

private def prepare := code.take 22

shrincs_block prepareBlock := symRun {} prepare 0x1000#64 23

private theorem header (salt : Salt) :
    (BitVec.ofNat 64 (saltTop1 salt) <<< 8) + 3#64 = w0HMsgFolded (saltTop1 salt) := by
  have hh := saltTop1_lt salt
  have he : saltTop1 salt = 0 ∨ saltTop1 salt = 1 := by omega
  rcases he with he | he <;> rw [he] <;> rfl

/-- The signer and verifier issue the identical folded-salt query from a
    three-word salt slot and the four ordinary message words. -/
theorem hash_message {image : Image} {entry : Word} (hcode : CodeAt image entry code)
    (s : MachineState) (saltAddr : Word) (salt : Salt) (msg : Message) (hpc : s.pc = entry)
    (hs : s.getReg .x10 = saltAddr)
    (hv0 : accessValid saltAddr 8 = true)
    (hv1 : accessValid (saltAddr + 8#64) 8 = true)
    (hv2 : accessValid (saltAddr + 16#64) 8 = true)
    (hs0 : s.getMem saltAddr = saltLo salt)
    (hs1 : s.getMem (saltAddr + 8#64) = saltHi salt)
    (hs2 : s.getMem (saltAddr + 16#64) = BitVec.ofNat 64 (saltTop1 salt))
    (hm0 : s.getMem 48#64 = msg.extractLsb' 0 64)
    (hm1 : s.getMem 56#64 = msg.extractLsb' 64 64)
    (hm2 : s.getMem 64#64 = msg.extractLsb' 128 64)
    (hm3 : s.getMem 72#64 = msg.extractLsb' 192 64) :
    SimRun image s (qQuery (reqHMsgFolded salt msg)) 23 (fun t ans cost =>
      t.pc = entry + 92#64 ∧
      t.getMem answerAddress = ans.extractLsb' 0 64 ∧
      t.getMem (answerAddress + 8#64) = ans.extractLsb' 64 64 ∧
      t.getMem (answerAddress + 16#64) = ans.extractLsb' 128 64 ∧
      t.getMem (answerAddress + 24#64) = ans.extractLsb' 192 64 ∧
      RegsPreserved clobbers s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ cost = ⟨23, 152, 1, 1⟩) := by
  have hprepare : CodeAt image entry prepare := by
    simpa only [prepare, List.drop_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using Base.CodeAt.sub hcode 0 22 (by decide)
  have ho : prepareBlock.res.obligs s := by
    simp [Result.obligs, prepareBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs, hv0, hv1, hv2]
  let u := prepareBlock.res.st.toState s (entry + 88#64)
  have hsteps := symRun_reloc prepareBlock (by decide) hprepare s hpc ho
  have hReloc : (prepareBlock.res.pc.eval s + (entry - 0x1000#64)) = entry + 88#64 := by
    have hp : prepareBlock.res.pc.eval s = 0x1000#64 + 88#64 := rfl
    rw [hp]
    exact bv_reloc_pc0 _ _
  rw [hReloc] at hsteps
  change Steps image s 22 22 u at hsteps
  have hf : fetch image u = some (.base .ECALL) :=
    (Base.CodeAt.fetch_at hcode 22 _ rfl u rfl).trans decode_ecall
  have ht0 : u.getReg .x5 = 0#64 := rfl
  have ha0 : u.getReg .x10 = requestAddress := rfl
  have ha1 : u.getReg .x11 = 64#64 := rfl
  have ha2 : u.getReg .x12 = answerAddress := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 ha0 ha1 ha2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqHMsgFolded salt msg := by
    unfold reqHMsgFolded
    apply hashInput_eq_qBlock1 u requestAddress ha0 ha1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, prepareBlock.res, SymState.toState_getMem, memEval, Addr.eval,
        E.eval, BinOp.eval, requestAddress, hs, hs0, hs1, hs2, hm0, hm1, hm2, hm3, header]
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [prepareBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk address hAddress
    have hout := hAddress (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro he; rw [he] at hout; exact hout.elim (by decide) (by decide))
  have hrun := SimRun.steps_then hsteps (SimRun.of_hash hf ht0 hv hq)
  refine hrun.conseq le_rfl ?_
  rintro t ans cost ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  have ⟨h0, h1, h2, h3⟩ := writeHash_getMem_words u ans
  refine ⟨?_, h0, h1, h2, h3, ?_,
    hFrame.append (writeHash_memEqOutside u ans answerAddress ha2 (by decide)), rfl⟩
  · change (entry + 88#64) + 4#64 = entry + 92#64
    rw [BitVec.add_assoc]
    rfl
  · intro r hr
    rw [writeHash_getReg]
    exact SymState.regsPreserved (st := prepareBlock.res.st) rfl s _ r hr

end ShrincsGolfCandidate.F139_2846.Machine.FoldedHash
