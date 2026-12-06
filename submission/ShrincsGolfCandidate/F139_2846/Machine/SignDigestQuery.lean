import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDigestQuery

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

private def init : SymState :=
  { SymState.init with regs := (RegFile.init.set .x8 (.c 0x1180#64)).set .x20 (.c 0x1000#64) }

shrincs_block queryBlock := symRunAux {} sign_block_13e0 0x13e0#64 15 init

private theorem init_eq (s : MachineState) (hp : s.pc = 0x13e0#64)
    (hin : s.getReg .x20 = 0x1000#64) (hout : s.getReg .x8 = 0x1180#64) :
    init.toState s 0x13e0#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hin.symm | exact hout.symm

private theorem header (l : Fin 4) (lf ctr : Nat) (hl : lf < 4096) (hc : ctr < 2 ^ 24) :
    (BitVec.ofNat 64 ctr <<< 24 ||| w0WotsDigest l.val lf 0) = w0WotsDigest l.val lf ctr := by
  have hh := l.isLt
  have hlayer : l.val % 16 = l.val := Nat.mod_eq_of_lt (by omega)
  have he : w0WotsDigest l.val lf 0 = BitVec.ofNat 64 (36 + 2 ^ 8 * l.val + 2 ^ 12 * lf) := by
    simp [w0WotsDigest, hlayer, Nat.mod_eq_of_lt hl]
  rw [he, BitVec.or_comm,
    bv_or_shift_eq_add (by omega : 36 + 2 ^ 8 * l.val + 2 ^ 12 * lf < 2 ^ 24)
      (by decide : 24 ≤ 64) (by omega)]
  simp only [w0WotsDigest, hlayer, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc]
  rw [Nat.mul_comm ctr]

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12]

structure Args (s : MachineState) (l : Fin 4) (lf ctr : Nat) (tree : Word) (child : BitVec 256) : Prop where
  queryPointer : s.getReg .x20 = 0x1000#64
  answerPointer : s.getReg .x8 = 0x1180#64
  counter : s.getReg .x21 = BitVec.ofNat 64 ctr
  base : s.getReg .x16 = w0WotsDigest l.val lf 0
  tree : s.getReg .x19 = tree
  child₀ : s.getReg .x25 = child.extractLsb' 0 64
  child₁ : s.getReg .x26 = child.extractLsb' 64 64
  child₂ : s.getReg .x27 = child.extractLsb' 128 64
  child₃ : s.getReg .x18 = child.extractLsb' 192 64

/-- Issue one WOTS digest trial from the caller's counter and child answer. -/
theorem query (s : MachineState) (l : Fin 4) (lf ctr : Nat) (tree : Word) (child : BitVec 256)
    (hpc : s.pc = 0x13e0#64) (hl : lf < 4096) (hc : ctr < 2 ^ 24)
    (ha : Args s l lf ctr tree child) :
    SimRun signImage s (qQuery (reqWotsDigest l.val lf ctr tree child)) 15 (fun t ans c =>
      t.pc = 0x141c#64 ∧ AnswerAt t ans ∧ RegsPreserved clobbers s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨15, 144, 1, 1⟩) := by
  let t := queryBlock.res.toState s
  have ho : ∀ o ∈ queryBlock.res.st.obl, o.holds s := by simp [queryBlock.res]
  have hs := (symRunAux_sound {} signImage s sign_block_13e0 0x13e0#64 15 init
    queryBlock.res queryBlock codeAt_sign_block_13e0 ho).1
  rw [init_eq s hpc ha.queryPointer ha.answerPointer] at hs
  have hf : fetch signImage t = some (.base .ECALL) :=
    (Base.CodeAt.fetch_at codeAt_sign_block_13e0 14 _ rfl t rfl).trans decode_ecall
  have hv := hashArgumentsValid_of t 0x1000#64 0x1180#64 1 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput t = reqWotsDigest l.val lf ctr tree child := by
    unfold reqWotsDigest
    apply hashInput_eq_qBlock1 t 0x1000#64 rfl rfl (by decide) (by decide) <;>
      simp (config := {decide := true}) [t, queryBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ha.counter, ha.base, ha.tree, ha.child₀, ha.child₁, ha.child₂, ha.child₃, header l lf ctr hl hc]
  have hm : MemEqOutside [(0x1000, 0x1040)] s t := by
    apply SymState.memEqOutside
    simp only [queryBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk p hp
    have hh := hp (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro he; rw [he] at hh; exact hh.elim (by decide) (by decide))
  refine (SimRun.steps_then hs (SimRun.of_hash hf rfl hv hquery)).conseq (by decide) ?_
  rintro u a c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  refine ⟨rfl, writeHash_getMem_words t a, ?_,
    hm.append (writeHash_memEqOutside t a 0x1180#64 rfl (by decide)), rfl⟩
  intro r hr
  rw [writeHash_getReg]
  have hx : RegsPreserved [.x5, .x8, .x10, .x11, .x12, .x20] s (queryBlock.res.toState s) :=
    SymState.regsPreserved (st := queryBlock.res.st) rfl s (queryBlock.res.pc.eval s)
  by_cases h8 : r = .x8
  · subst r
    exact ha.answerPointer.symm
  by_cases h20 : r = .x20
  · subst r
    exact ha.queryPointer.symm
  apply hx r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

end ShrincsGolfCandidate.F139_2846.Machine.SignDigestQuery
