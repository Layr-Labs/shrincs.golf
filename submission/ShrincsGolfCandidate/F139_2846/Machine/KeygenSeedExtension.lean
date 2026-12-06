import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedExtension

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

shrincs_block extensionQuery := symRun {} keygen_block_1354 0x1354#64 21

private theorem header (lf : Nat) (hl : lf < 256) :
    ((BitVec.ofNat 64 lf <<< 32) >>> 20) + 777#64 = w0PrfWotsExt 3 lf := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, w0PrfWotsExt]
  omega

/-- Request all of a keygen leaf's extension bits in one HASH call. -/
theorem hash_extension (s : MachineState) (seed : Node) (lf : Nat)
    (hl : lf < 256) (hpc : s.pc = 0x1354#64)
    (hLeaf : s.getReg .x9 = BitVec.ofNat 64 lf)
    (hSeed0 : s.getMem 0#64 = seed.1) (hSeed1 : s.getMem 8#64 = seed.2) :
    SimRun keygenImage s (qQuery (reqPrfWotsExt 3 lf 0 seed)) 20 (fun t ans c =>
      t.pc = 0x13a4#64 ∧ AnswerAt t ans ∧
      t.getReg .x13 = 0#64 ∧ t.getReg .x14 = requestAddress ∧
      RegsPreserved [.x5, .x9, .x10, .x11, .x12, .x13, .x14] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧
      c = ⟨20, 149, 1, 1⟩) := by
  let u := extensionQuery.res.toState s
  have ho : extensionQuery.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, extensionQuery.res, Oblig.all,
      Oblig.holds, Addr.eval, E.eval]
  have hs := symRun_sound extensionQuery codeAt_keygen_block_1354 s hpc ho
  change Steps keygenImage s 19 19 u at hs
  have hf := symRun_ecall extensionQuery codeAt_keygen_block_1354 s ho rfl
  have hu0 : u.getReg .x10 = requestAddress := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerAddress := rfl
  have huSys : u.getReg .x5 = 0 := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqPrfWotsExt 3 lf 0 seed := by
    unfold reqPrfWotsExt
    apply hashInput_eq_qBlock1 u requestAddress hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, extensionQuery.res, memEval, Addr.eval, E.eval,
        BinOp.eval, requestAddress, hLeaf, hSeed0, hSeed1] <;> exact header lf hl
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [extensionQuery.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk w hw
    have h := hw (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval] <;> intro he <;> simpa [he] using h
  refine (SimRun.steps_then hs (SimRun.of_hash hf huSys hv hq)).conseq le_rfl ?_
  rintro t ans c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  obtain ⟨h0, h1, h2, h3⟩ := writeHash_getMem_words u ans
  refine ⟨rfl, ⟨h0, h1, h2, h3⟩, rfl, rfl, ?_,
    hFrame.append (writeHash_memEqOutside u ans answerAddress hu2 (by decide)), rfl⟩
  intro r hr
  rw [writeHash_getReg]
  exact Base.SymState.regsPreserved (st := extensionQuery.res.st) rfl s _ r hr

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedExtension
