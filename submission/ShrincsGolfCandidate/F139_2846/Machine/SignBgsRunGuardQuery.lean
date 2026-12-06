import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardQuery

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def init : SymState :=
  { SymState.init with regs := { RegFile.init with r20 := .c 0x1180#64, r24 := .c digest } }

shrincs_block query := symRunAux {} sign_block_2c9c 0x2c9c#64 19 init

private abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15]

private theorem prefixFrame (s : MachineState) :
    MemEqOutside [(0x1000, 0x1040)] s (query.res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha he
  have hc : query.res.st.mem.all (fun kv => kv.1.base.isNone &&
      decide (0x1000 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0x1040)) = true := rfl
  have hh := List.all_eq_true.mp hc kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hn := Option.isNone_iff_eq_none.mp hh.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hn] using he
  have h := ha (0x1000, 0x1040) (by simp)
  rw [he'] at h
  omega

/-- The guarded branch inside bgs_tree issues the leaf seed PRF using the
two secret-key seed words and the decoded position. -/
theorem guard_query (s : MachineState) (seed : Node) (ta : Word) (r o l : Nat)
    (hpc : s.pc = 0x2c9c#64) (ha : s.getReg .x20 = 0x1180#64)
    (hd : s.getReg .x24 = digest) (hh : s.getReg .x25 + 1#64 = w0PrfBgs r o l)
    (hta : s.getMem digest = ta) (hlo : s.getMem 0#64 = seed.1)
    (hhi : s.getMem 8#64 = seed.2) :
    SimRun signImage s (qQuery (reqPrfBgs r o l ta seed)) 18
      (fun t ans c => t.pc = 0x2ce4#64 ∧ AnswerAt t ans ∧
        RegsPreserved clobbers s t ∧ MemEqOutside hashFrame s t ∧ c = ⟨18, 147, 1, 1⟩) := by
  let u := query.res.toState s
  have hInit : init.toState s 0x2c9c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext reg
    cases reg <;> first | rfl | exact ha.symm | exact hd.symm
  obtain ⟨hstep, _, hfetch⟩ := symRunAux_sound {} signImage s sign_block_2c9c
    0x2c9c#64 19 init query.res query codeAt_sign_block_2c9c (by simp [query.res])
  rw [hInit] at hstep
  have hp : Steps signImage s 17 17 u := hstep
  have hf : fetch signImage u = some (.base .ECALL) := hfetch rfl
  have hx : u.getReg .x12 = 0x1180#64 := rfl
  have hv := hashArgumentsValid_of u 0x1000#64 0x1180#64 1 rfl rfl hx
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have he : hashInput u = reqPrfBgs r o l ta seed := by
    unfold reqPrfBgs
    apply hashInput_eq_qBlock1 u 0x1000#64 rfl rfl (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, query.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hh, hta, hlo, hhi]
  refine (SimRun.steps_then hp (SimRun.of_hash hf rfl hv he)).conseq le_rfl ?_
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  refine ⟨rfl, writeHash_getMem_words u ans, ?_, ?_, rfl⟩
  · intro reg hreg
    rw [writeHash_getReg]
    cases reg <;> first | rfl | exact ha.symm | exact hd.symm | exact False.elim (hreg (by decide))
  · exact (prefixFrame s).append (writeHash_memEqOutside u ans 0x1180#64 hx (by decide))

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardQuery
