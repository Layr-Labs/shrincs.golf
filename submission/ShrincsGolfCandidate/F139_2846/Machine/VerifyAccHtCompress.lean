import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
import ShrincsGolfCandidate.F139_2846.Digits

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCompress

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev address : Word := 0x11a0#64
abbrev answer : Word := 0x1180#64
abbrev regs : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15]
abbrev ranges : List (Nat × Nat) := [(0x11a0, 0x1320), (0x1180, 0x11a0)]

private def start (l : Fin 4) : SymState :=
  let regs := RegFile.init.set .x10 (.c (BitVec.ofNat 64 (htL l)))
  { SymState.init with regs := regs.set .x11 (.c (BitVec.ofNat 64 l.val)) }

shrincs_block prep0 := pathRun {} verifyImage 0x2c70#64 52 verify_pc_compress (start 0)
shrincs_block prep1 := pathRun {} verifyImage 0x2c70#64 52 verify_pc_compress (start 1)
shrincs_block prep2 := pathRun {} verifyImage 0x2c70#64 52 verify_pc_compress (start 2)
shrincs_block prep3 := pathRun {} verifyImage 0x2c70#64 52 verify_pc_compress (start 3)

private def result (l : Fin 4) : Result := [prep0.res, prep1.res, prep2.res, prep3.res][l.val]

private theorem path (l : Fin 4) :
    pathRun {} verifyImage 0x2c70#64 52 verify_pc_compress (start l) = some (result l) := by
  fin_cases l
  exacts [prep0, prep1, prep2, prep3]

private theorem entry (s : MachineState) (l : Fin 4) (hpc : s.pc = verify_pc_compress)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (htL l)) (h11 : s.getReg .x11 = BitVec.ofNat 64 l.val) :
    (start l).toState s verify_pc_compress = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact h10.symm | exact h11.symm

private theorem slot (l : Fin 4) (s : MachineState) (i : Fin 48)
    (h0 : 0 < i.val) (h47 : i.val < 47) :
    ((result l).toState s).getMem (address + BitVec.ofNat 64 (8 * i.val)) =
      if i.val ≤ 2 * htL l then s.getMem (address + BitVec.ofNat 64 (8 * i.val)) else 0#64 := by
  fin_cases l <;> fin_cases i <;> first | rfl | contradiction

private theorem prep_frame (l : Fin 4) (s : MachineState) :
    MemEqOutside [(0x11a0, 0x1320)] s ((result l).toState s) := by
  apply SymState.memEqOutside s
  intro kv hk w hw
  have ha := hw (0x11a0, 0x1320) (by simp)
  have hc : 0x11a0 ≤ (kv.1.eval s).toNat ∧ (kv.1.eval s).toNat < 0x1320 := by
    fin_cases l
    · change kv ∈ prep0.res.st.mem at hk
      simp only [prep0.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> (simp only [Addr.eval]; decide)
    · change kv ∈ prep1.res.st.mem at hk
      simp only [prep1.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> (simp only [Addr.eval]; decide)
    · change kv ∈ prep2.res.st.mem at hk
      simp only [prep2.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Addr.eval]; decide)
    · change kv ∈ prep3.res.st.mem at hk
      simp only [prep3.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Addr.eval]; decide)
  intro he
  rw [he] at ha
  omega

private theorem header (l : Fin 4) (s : MachineState) (lf : Nat) (tree : Word)
    (hl : lf < 4096) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) (h13 : s.getReg .x13 = tree) :
    ((result l).toState s).getMem address = w0WotsCompress l.val lf tree := by
  have hl4 : l.val < 4 := l.isLt
  have hword :
      ((BitVec.ofNat 64 lf <<< 32) >>> 20) = BitVec.ofNat 64 (lf * 2 ^ 12) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have hLeaf :
      BitVec.ofNat 64 lf <<< 12 = BitVec.ofNat 64 (lf * 2 ^ 12) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  have hTree :
      tree <<< 24 = BitVec.ofNat 64 (tree.toNat % 2 ^ 40) <<< 24 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  have hExpr :
      ((BitVec.ofNat 64 (l.val * 2 ^ 8) ||| (tree <<< 24)) |||
          ((BitVec.ofNat 64 lf <<< 32) >>> 20)) + 28#64 =
        w0WotsCompress l.val lf tree := by
    rw [hword, ← hLeaf, BitVec.or_assoc, BitVec.or_comm (tree <<< 24), ← BitVec.or_assoc,
      bv_or_shift_eq_add (by omega : l.val * 2 ^ 8 < 2 ^ 12) (by decide)
        (by omega : lf * 2 ^ 12 < 2 ^ 64), hTree,
      bv_or_shift_eq_add (by omega : l.val * 2 ^ 8 + lf * 2 ^ 12 < 2 ^ 24) (by decide) (by omega),
      ← show BitVec.ofNat 64 28 = 28#64 from rfl, bv_ofNat_add]
    unfold w0WotsCompress
    rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hl]
    congr 1
    omega
  rw [← hExpr, ← h12, ← h13]
  fin_cases l <;> rfl

/-- Fill the header, padding and endpoint mask, then hash the six-block request. -/
theorem run (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word) (ends : Fin (htL l) → NodeC)
    (hpc : s.pc = verify_pc_compress) (hl : lf < 4096)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (htL l)) (h11 : s.getReg .x11 = BitVec.ofNat 64 l.val)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) (h13 : s.getReg .x13 = tree)
    (h14 : s.getReg .x14 = wotsOverflowMask ends)
    (hSlots : ∀ (i : Fin 48) (_ : 0 < i.val) (h : i.val < 1 + 2 * htL l),
      s.getMem (address + BitVec.ofNat 64 (8 * i.val)) =
        let c : Fin (htL l) := ⟨(i.val - 1) / 2, by omega⟩
        let w := wotsSlotWords (ends c)
        if (i.val - 1) % 2 = 0 then w.1 else w.2) :
    SimRun verifyImage s (qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)) 51
      (fun t ans cost => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ AnswerAt t ans ∧
        RegsPreserved regs s t ∧ MemEqOutside ranges s t ∧
        cost = ⟨51 - 8 * (htL l - 20), 830 - 8 * (htL l - 20), 6, 1⟩) := by
  let r := result l
  let u := r.toState s
  have ho : ∀ o ∈ r.st.obl, o.holds s := by
    fin_cases l <;> simp [r, result, prep0.res, prep1.res, prep2.res, prep3.res]
  obtain ⟨hsu, _, hecall⟩ := pathRun_sound {} verifyImage 0x2c70#64 s 52 verify_pc_compress (start l)
    r (path l) ho
  rw [entry s l hpc h10 h11] at hsu
  have ht0 : u.getReg .x5 = 0#64 := by fin_cases l <;> rfl
  have ha0 : u.getReg .x10 = address := by fin_cases l <;> rfl
  have ha1 : u.getReg .x11 = 384#64 := by fin_cases l <;> rfl
  have ha2 : u.getReg .x12 = answer := by fin_cases l <;> rfl
  have hp : u.pc = 0x2c6c#64 := by fin_cases l <;> rfl
  have hv := hashArgumentsValid_of u address answer 6 ha0 ha1 ha2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends := by
    unfold reqWotsCompress
    apply hashInput_eq_qBlock6 u address (htL l) (htL_le_23 l) _ ends ha0 ha1 (by decide) (by decide)
    intro i
    by_cases hz : i.val = 0
    · have he : i = 0 := Fin.ext hz
      subst i
      exact header l s lf tree hl h12 h13
    by_cases hlast : i.val = 47
    · have he : i = ⟨47, by decide⟩ := Fin.ext hlast
      subst i
      have hn : ¬47 < 1 + 2 * htL l := by have := htL_le_23 l; omega
      simp only [show (47 : Nat) ≠ 0 by decide, ↓reduceDIte, hn, if_true]
      rw [← h14]
      fin_cases l <;> rfl
    have hi : i.val < 47 := by have := i.isLt; omega
    rw [slot l s i (by omega) hi]
    by_cases hs : i.val < 1 + 2 * htL l
    · simpa only [hz, ↓reduceDIte, hs, if_pos (show i.val ≤ 2 * htL l by omega)] using hSlots i (by omega) hs
    · simp only [hz, ↓reduceDIte, hs, hlast, if_false, if_neg (show ¬i.val ≤ 2 * htL l by omega)]
  have he : r.stop = .ecall := by fin_cases l <;> rfl
  have hPrefix := SimRun.steps_then hsu (SimRun.of_hash (hecall he) ht0 hv hq)
  have hRun := hPrefix.then_steps (k := 1) (cyc := 1)
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (by
      rintro t a c ⟨_, ⟨rfl, _⟩, _, _⟩ _
      exact Steps.of_ret codeAt_verify_block_2c70 0 rfl _ (by rw [writeHash_pc, hp]; decide))
  have hr : RegsPreserved regs s u := by
    apply SymState.regsPreserved (st := r.st)
    fin_cases l <;> rfl
  refine hRun.conseq (by fin_cases l <;> decide) ?_
  rintro t ans cost ⟨_, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  refine ⟨?_, ?_, ?_,
    (prep_frame l s).append (writeHash_memEqOutside u ans answer ha2 (by decide)), ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hr .x1 (by decide)]
  · have hw := writeHash_getMem_words u ans
    rw [ha2, show answer + 8#64 = 0x1188#64 by rfl,
      show answer + 16#64 = 0x1190#64 by rfl,
      show answer + 24#64 = 0x1198#64 by rfl] at hw
    simpa only [AnswerAt, MachineState.getMem_setPC] using hw
  · intro j hj
    rw [MachineState.getReg_setPC, writeHash_getReg]
    exact hr j hj
  · fin_cases l <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCompress
