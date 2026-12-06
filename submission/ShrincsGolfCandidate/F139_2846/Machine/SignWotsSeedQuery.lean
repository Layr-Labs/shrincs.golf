import ShrincsGolfCandidate.F139_2846.Machine.SignStart

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedQuery

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000

private abbrev requestPtr : Word := 0x1000#64
private abbrev answerPtr : Word := 0x1180#64

shrincs_block queryBlock := symRun {} sign_block_34cc 0x34cc#64 19

structure Args (s : MachineState) (seed : Node) (l : Fin 4) (lf j : Nat) (tree : Word) : Prop where
  queryPtr : s.getReg .x6 = requestPtr
  answerPtr : s.getReg .x12 = answerPtr
  base : s.getReg .x7 = w0PrfWotsPair l.val lf 0
  index : s.getReg .x29 = BitVec.ofNat 64 (2 * j)
  factor : s.getReg .x28 = (3#64 <<< 35)
  treeWord : s.getReg .x15 = tree
  seedLow : s.getMem 0#64 = seed.1
  seedHigh : s.getMem 8#64 = seed.2

private theorem indexWord (j : Nat) (hj : j < 12) :
    BinOp.eval (.w .srl) (BitVec.ofNat 64 (2 * j)) 1#64 = BitVec.ofNat 64 j := by
  interval_cases j <;> decide

private theorem seedHeader (l : Fin 4) (lf j : Nat) (hj : j < 12) :
    BitVec.ofNat 64 j <<< 24 ||| w0PrfWotsPair l.val lf 0 = w0PrfWotsPair l.val lf j := by
  have hl := Nat.mod_lt lf (by decide : 0 < 4096)
  have hL := l.isLt
  rw [BitVec.or_comm]
  unfold w0PrfWotsPair
  rw [bv_or_shift_eq_add (k := 24) (by omega) (by decide) (by omega),
    Nat.mod_eq_of_lt (by omega : j < 256)]
  congr 1
  omega

private theorem slotOffset (j : Nat) (hj : j < 12) :
    BinOp.eval .mulhu (BitVec.ofNat 64 (2 * j) <<< 32) (3#64 <<< 35) =
      BitVec.ofNat 64 (48 * j) := by
  interval_cases j <;> decide

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x30]

/-- Issue one signing WOTS seed-pair query and calculate its destination offset. -/
theorem hash_pair (s : MachineState) (seed : Node) (l : Fin 4) (lf j : Nat) (tree : Word)
    (hj : j < 12) (hp : s.pc = 0x34cc#64) (h : Args s seed l lf j tree) :
    SimRun signImage s (qQuery (reqPrfWotsPair l.val lf j tree seed)) 19
      (fun t ans c => t.pc = 0x3518#64 ∧ AnswerAt t ans ∧
        t.getReg .x30 = BitVec.ofNat 64 (48 * j) ∧ RegsPreserved clobbers s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨19, 151, 1, 1⟩) := by
  let u := queryBlock.res.toState s
  have ho : queryBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, queryBlock.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, h.queryPtr, requestPtr]
  have hs : Steps signImage s 18 21 u := symRun_sound queryBlock codeAt_sign_block_34cc s hp ho
  have hf := symRun_ecall queryBlock codeAt_sign_block_34cc s ho rfl
  have hu0 : u.getReg .x10 = requestPtr := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerPtr := h.answerPtr
  have huSys : u.getReg .x5 = 0 := rfl
  have hv := hashArgumentsValid_of u requestPtr answerPtr 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hh : (BinOp.eval (.w .srl) (s.getReg .x29) 1#64 <<< 24) ||| s.getReg .x7 =
      w0PrfWotsPair l.val lf j := by
    rw [h.index, indexWord j hj, h.base]
    exact seedHeader l lf j hj
  have hq : hashInput u = reqPrfWotsPair l.val lf j tree seed := by
    unfold reqPrfWotsPair
    apply hashInput_eq_qBlock1 u requestPtr hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval,
        h.queryPtr, requestPtr, h.treeWord, h.seedLow, h.seedHigh] <;> exact hh
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [queryBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk a ha
    have hab := ha (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, h.queryPtr, requestPtr] <;> intro he <;>
      (rw [he] at hab; exact hab.elim (by decide) (by decide))
  refine (SimRun.steps_then hs (SimRun.of_hash hf huSys hv hq)).conseq le_rfl ?_
  rintro t ans c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  have hoff : u.getReg .x30 = BitVec.ofNat 64 (48 * j) := by
    change BinOp.eval .mulhu (s.getReg .x29 <<< 32) (s.getReg .x28) = _
    rw [h.index, h.factor]
    exact slotOffset j hj
  refine ⟨rfl, ?_, ?_, ?_, hFrame.append (writeHash_memEqOutside u ans answerPtr hu2 (by decide)), rfl⟩
  · obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := writeHash_getMem_words u ans
    rw [hu2] at ha₀ ha₁ ha₂ ha₃
    exact ⟨ha₀, ha₁, ha₂, ha₃⟩
  · rw [writeHash_getReg]
    exact hoff
  · intro r hr
    rw [writeHash_getReg]
    exact SymState.regsPreserved (st := queryBlock.res.st) rfl s _ r hr

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedQuery
