import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedQuery

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedExtension

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

private abbrev requestPtr : Word := 0x1000#64
private abbrev answerPtr : Word := 0x1180#64

shrincs_block queryBlock := symRun {} sign_block_3334 0x3334#64 23

private theorem layerWord (l : Fin 4) :
    BinOp.eval (.w .sll) (BitVec.ofNat 64 l.val) 8#64 = BitVec.ofNat 64 (l.val * 256) := by
  fin_cases l <;> decide

private theorem leafWord (lf : Nat) (hlf : lf < 4096) :
    ((BitVec.ofNat 64 lf <<< 32) >>> 20) = BitVec.ofNat 64 (lf * 4096) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

private theorem header (l : Fin 4) (lf : Nat) (hlf : lf < 4096) :
    (BinOp.eval (.w .sll) (BitVec.ofNat 64 l.val) 8#64 |||
      ((BitVec.ofNat 64 lf <<< 32) >>> 20)) + 9#64 = w0PrfWotsExt l.val lf := by
  rw [layerWord, leafWord lf hlf]
  have hl := l.isLt
  have he : BitVec.ofNat 64 (lf * 4096) = BitVec.ofNat 64 lf <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [he, bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega)]
  unfold w0PrfWotsExt
  rw [show (9#64 : Word) = BitVec.ofNat 64 9 from rfl, bv_ofNat_add,
    Nat.mod_eq_of_lt hlf]
  congr 1
  omega

abbrev clobbers : List Reg := [.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x19]

theorem query_input (s : MachineState) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) (hlf : lf < 4096)
    (hLayer : s.getReg .x20 = BitVec.ofNat 64 l.val)
    (hLeaf : s.getReg .x19 = BitVec.ofNat 64 lf) (hTree : s.getReg .x18 = tree)
    (hSeed0 : s.getMem 0#64 = seed.1) (hSeed1 : s.getMem 8#64 = seed.2) :
    hashInput (queryBlock.res.toState s) = reqPrfWotsExt l.val lf tree seed := by
  let u := queryBlock.res.toState s
  have hu0 : u.getReg .x10 = requestPtr := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  unfold reqPrfWotsExt
  apply hashInput_eq_qBlock1 u requestPtr hu0 hu1 (by decide) (by decide) <;>
    simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval,
      requestPtr, hLayer, hLeaf, hTree, hSeed0, hSeed1] <;> exact header l lf hlf

theorem query_frame (s : MachineState) :
    MemEqOutside [(0x1000, 0x1040)] s (queryBlock.res.toState s) := by
  apply SymState.memEqOutside
  simp only [queryBlock.res, List.mem_cons, List.not_mem_nil, or_false]
  intro kv hk w hw
  have h := hw (0x1000, 0x1040) (by simp)
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Addr.eval, E.eval] <;> intro he <;> simpa [he] using h

theorem receive (u : MachineState) (q : Query)
    (hf : fetch signImage u = some (.base .ECALL))
    (hs : u.getReg .x5 = 0#64) (hv : hashArgumentsValid u = true)
    (hq : hashInput u = q) (ha : u.getReg .x12 = answerPtr) (hb : q.blocks = 1) :
    SimRun signImage u (qQuery q) 1 (fun t ans c =>
      t.pc = u.pc + 4#64 ∧ AnswerAt t ans ∧ RegsPreserved [] u t ∧
      MemEqOutside [(0x1180, 0x11a0)] u t ∧ c = ⟨1, 130, 1, 1⟩) := by
  refine (SimRun.of_hash hf hs hv hq).conseq le_rfl ?_
  rintro t ans c ⟨rfl, rfl⟩ _
  obtain ⟨h0, h1, h2, h3⟩ := writeHash_getMem_words u ans
  rw [ha] at h0 h1 h2 h3
  exact ⟨rfl, ⟨h0, h1, h2, h3⟩, writeHash_regsPreserved [] u ans,
    writeHash_memEqOutside u ans answerPtr ha (by decide), by rw [hb]; rfl⟩

/-- Execute the ordinary instructions that fill the extension request buffer. -/
theorem prepare_query (s : MachineState) (hpc : s.pc = 0x3334#64) :
    Steps signImage s 22 22 (queryBlock.res.toState s) ∧
      fetch signImage (queryBlock.res.toState s) = some (.base .ECALL) := by
  have ho : queryBlock.res.obligs s := by simp [Result.obligs, queryBlock.res, Oblig.all]
  exact ⟨symRun_sound queryBlock codeAt_sign_block_3334 s hpc ho,
    symRun_ecall queryBlock codeAt_sign_block_3334 s ho rfl⟩

private theorem query_valid (s : MachineState) :
    hashArgumentsValid (queryBlock.res.toState s) = true :=
  hashArgumentsValid_of _ requestPtr answerPtr 1 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prepared_regs (s : MachineState) :
    RegsPreserved clobbers s (queryBlock.res.toState s) :=
  SymState.regsPreserved (st := queryBlock.res.st) rfl s _

/-- After the paired PRFs, obtain the ten-bit extensions with one HASH call. -/
theorem hash_extension (s : MachineState) (seed : Node) (l : Fin 4) (lf : Nat) (tree : Word)
    (len : Word) (hlf : lf < 4096) (hpc : s.pc = 0x3334#64)
    (hLayer : s.getReg .x20 = BitVec.ofNat 64 l.val)
    (hLeaf : s.getReg .x19 = BitVec.ofNat 64 lf) (hTree : s.getReg .x18 = tree)
    (hLen : s.getReg .x9 = len)
    (hSeed0 : s.getMem 0#64 = seed.1) (hSeed1 : s.getMem 8#64 = seed.2) :
    SimRun signImage s (qQuery (reqPrfWotsExt l.val lf tree seed)) 23 (fun t ans c =>
      t.pc = 0x3390#64 ∧ AnswerAt t ans ∧ t.getReg .x9 = len <<< 32 ∧
      t.getReg .x13 = 0#64 ∧ t.getReg .x14 = requestPtr ∧
      RegsPreserved clobbers s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨23, 152, 1, 1⟩) := by
  obtain ⟨hs, hf⟩ := prepare_query s hpc
  let u := queryBlock.res.toState s
  have hc : u.getReg .x9 = len <<< 32 := by
    change s.getReg .x9 <<< (32 : Nat) = _
    rw [hLen]
  have hq := query_input s seed l lf tree hlf hLayer hLeaf hTree hSeed0 hSeed1
  have hh := receive u (reqPrfWotsExt l.val lf tree seed) hf rfl (query_valid s) hq rfl rfl
  refine (SimRun.steps_then hs hh).conseq le_rfl ?_
  rintro t ans d ⟨k, ⟨htPc, htAns, htReg, htMem, rfl⟩, _, rfl⟩ _
  refine ⟨htPc.trans (show u.pc + 4#64 = 0x3390#64 from rfl), htAns, ?_, ?_, ?_, ?_,
    (query_frame s).append htMem, rfl⟩
  · exact (htReg .x9 (by simp)).trans hc
  · exact htReg .x13 (by simp)
  · exact htReg .x14 (by simp)
  · exact (prepared_regs s).trans htReg (fun _ h => h) (fun _ h => False.elim (List.not_mem_nil h))

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedExtension
