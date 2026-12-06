import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeeds

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

shrincs_block seedQuery := symRun {} keygen_block_15a0 0x15a0#64 16

private theorem seedHeader (lf j : Nat) (hj : j < 10) :
    BitVec.ofNat 64 (j * 2 ^ 24) ||| w0PrfWotsPair 3 lf 0 = w0PrfWotsPair 3 lf j := by
  have hl := Nat.mod_lt lf (by decide : 0 < 4096)
  have hShift : BitVec.ofNat 64 (j * 2 ^ 24) = BitVec.ofNat 64 j <<< 24 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  rw [hShift, BitVec.or_comm]
  unfold w0PrfWotsPair
  rw [bv_or_shift_eq_add (k := 24) (by omega) (by decide) (by omega),
    Nat.mod_eq_of_lt (by omega : j < 256)]
  congr 1
  omega

/-- Generate a pair of seed nodes by hashing the secret seed at the current
    leaf and pair index. -/
theorem hash_pair (s : MachineState) (seed : Node) (lf j : Nat)
    (hj : j < 10) (hpc : s.pc = 0x15a0#64)
    (hReq : s.getReg .x17 = requestAddress) (hDst : s.getReg .x12 = answerAddress)
    (hBase : s.getReg .x6 = w0PrfWotsPair 3 lf 0)
    (hPair : s.getReg .x13 = BitVec.ofNat 64 (j * 2 ^ 24))
    (hSeed0 : s.getMem 0#64 = seed.1) (hSeed1 : s.getMem 8#64 = seed.2) :
    SimRun keygenImage s (qQuery (reqPrfWotsPair 3 lf j 0 seed)) 15 (fun t ans c =>
      t.pc = 0x15dc#64 ∧
      t.getMem answerAddress = ans.extractLsb' 0 64 ∧
      t.getMem (answerAddress + 8#64) = ans.extractLsb' 64 64 ∧
      t.getMem (answerAddress + 16#64) = ans.extractLsb' 128 64 ∧
      t.getMem (answerAddress + 24#64) = ans.extractLsb' 192 64 ∧
      RegsPreserved [.x5, .x10, .x11, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧
      c = ⟨15, 144, 1, 1⟩) := by
  let u := seedQuery.res.toState s
  have ho : seedQuery.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, seedQuery.res, Oblig.all,
      Oblig.holds, Addr.eval, E.eval, hReq, requestAddress]
  have hs := symRun_sound seedQuery codeAt_keygen_block_15a0 s hpc ho
  change Steps keygenImage s 14 14 u at hs
  have hf := symRun_ecall seedQuery codeAt_keygen_block_15a0 s ho rfl
  have hu0 : u.getReg .x10 = requestAddress := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerAddress := hDst
  have huSys : u.getReg .x5 = 0 := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqPrfWotsPair 3 lf j 0 seed := by
    unfold reqPrfWotsPair
    apply hashInput_eq_qBlock1 u requestAddress hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, seedQuery.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hReq, requestAddress, hBase, hPair, hSeed0, hSeed1] <;> exact seedHeader lf j hj
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [seedQuery.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk w hw
    have h := hw (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hReq, requestAddress] <;> intro he <;> simpa [he] using h
  refine (SimRun.steps_then hs (SimRun.of_hash hf huSys hv hq)).conseq le_rfl ?_
  rintro t ans c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  obtain ⟨ha0, ha1, ha2, ha3⟩ := writeHash_getMem_words u ans
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa only [hu2] using ha0
  · simpa only [hu2] using ha1
  · simpa only [hu2] using ha2
  · simpa only [hu2] using ha3
  · intro r hr
    rw [writeHash_getReg]
    exact Base.SymState.regsPreserved (st := seedQuery.res.st) rfl s _ r hr
  · exact hFrame.append (writeHash_memEqOutside u ans answerAddress hu2 (by decide))

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeeds
