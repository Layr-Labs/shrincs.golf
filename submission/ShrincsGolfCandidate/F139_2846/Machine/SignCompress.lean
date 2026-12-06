import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.SignCompress

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 10000
set_option maxHeartbeats 500000

abbrev source : Word := 0x11a0#64
abbrev answer : Word := 0x1180#64

private def prepareState (l : Fin 4) : SymState :=
  { SymState.init with regs := RegFile.init.set .x10 (.c (BitVec.ofNat 64 (htL l))) }

shrincs_block compress0 := pathRun {} signImage 0x3488#64 44 sign_pc_compress (prepareState 0)
shrincs_block compress1 := pathRun {} signImage 0x3488#64 44 sign_pc_compress (prepareState 1)
shrincs_block compress2 := pathRun {} signImage 0x3488#64 44 sign_pc_compress (prepareState 2)
shrincs_block compress3 := pathRun {} signImage 0x3488#64 52 sign_pc_compress (prepareState 3)

private def preparation (l : Fin 4) : Result :=
  match l with
  | 0 => compress0.res
  | 1 => compress1.res
  | 2 => compress2.res
  | 3 => compress3.res

private def fuel (l : Fin 4) : Nat := if l = 3 then 52 else 44

private theorem certificate (l : Fin 4) :
    pathRun {} signImage 0x3488#64 (fuel l) sign_pc_compress (prepareState l) = some (preparation l) := by
  fin_cases l
  · exact compress0
  · exact compress1
  · exact compress2
  · exact compress3

private theorem prepareState_eq (s : MachineState) (l : Fin 4) (hp : s.pc = sign_pc_compress)
    (hlen : s.getReg .x10 = BitVec.ofNat 64 (htL l)) :
    (prepareState l).toState s sign_pc_compress = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hlen.symm

private theorem header (l : Fin 4) (lf : Nat) (tree : Word)
    (hl : lf < 4096) (ht : tree.toNat < 2 ^ 40) :
    ((BinOp.eval (.w .sll) (BitVec.ofNat 64 l.val) 8#64 ||| (tree <<< 24)) |||
      (((BitVec.ofNat 64 lf) <<< 32) >>> 20)) + 28#64 = w0WotsCompress l.val lf tree := by
  have hh : l.val < 4 := l.isLt
  have hLayer : BinOp.eval (.w .sll) (BitVec.ofNat 64 l.val) 8#64 =
      BitVec.ofNat 64 (l.val * 2 ^ 8) := by fin_cases l <;> decide
  have hLeaf : ((BitVec.ofNat 64 lf <<< 32) >>> 20) = BitVec.ofNat 64 lf <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have low : (BitVec.ofNat 64 (l.val * 2 ^ 8) ||| (BitVec.ofNat 64 lf <<< 12)) =
      BitVec.ofNat 64 (l.val * 2 ^ 8 + lf * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  rw [hLayer, hLeaf, BitVec.or_assoc, BitVec.or_comm (tree <<< 24), ← BitVec.or_assoc, low]
  conv_lhs => rw [show tree = BitVec.ofNat 64 tree.toNat by simp]
  rw [bv_or_shift_eq_add (by omega : l.val * 2 ^ 8 + lf * 2 ^ 12 < 2 ^ 24) (by decide) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ht]
  let n := l.val * 2 ^ 8 + lf * 2 ^ 12 + tree.toNat * 2 ^ 24
  change BitVec.ofNat 64 n + BitVec.ofNat 64 28 = _
  calc
    _ = BitVec.ofNat 64 (n + 28) := bv_ofNat_add n 28
    _ = _ := congrArg (BitVec.ofNat 64) (by dsimp only [n]; omega)

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x15]

structure Prepared (s t : MachineState) (l : Fin 4) (head mask : Word) : Prop where
  header : t.getMem source = head
  mask : t.getMem (source + 376#64) = mask
  slots : ∀ i : Fin 48, 0 < i.val → i.val < 1 + 2 * htL l →
    t.getMem (source + BitVec.ofNat 64 (8 * i.val)) = s.getMem (source + BitVec.ofNat 64 (8 * i.val))
  padding : ∀ i : Fin 48, 1 + 2 * htL l ≤ i.val → i.val < 47 →
    t.getMem (source + BitVec.ofNat 64 (8 * i.val)) = 0#64
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside [(0x11a0, 0x1320)] s t

private theorem setup (s : MachineState) (l : Fin 4) (lf : Nat) (tree mask : Word)
    (hpc : s.pc = sign_pc_compress) (hl : lf < 4096) (ht : tree.toNat < 2 ^ 40)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (htL l))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 l.val)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (hx13 : s.getReg .x13 = tree) (hx14 : s.getReg .x14 = mask) :
    let r := preparation l
    let t := r.toState s
    Steps signImage s r.steps r.cycles t ∧ r.steps ≤ 49 ∧ r.cycles ≤ 49 ∧
      t.pc = 0x3484#64 ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = source ∧ t.getReg .x11 = 384#64 ∧ t.getReg .x12 = answer ∧
      Prepared s t l (w0WotsCompress l.val lf tree) mask := by
  dsimp only
  let r := preparation l
  have hcert := certificate l
  have ho : ∀ o ∈ r.st.obl, o.holds s := by
    fin_cases l <;> simp [r, preparation, compress0.res, compress1.res, compress2.res, compress3.res]
  obtain ⟨hstep, _, hecall⟩ :=
    pathRun_sound {} signImage 0x3488#64 s (fuel l) sign_pc_compress (prepareState l) r hcert ho
  rw [prepareState_eq s l hpc hx10] at hstep
  have hhead := header l lf tree hl ht
  have hRest : r.steps ≤ 49 ∧ r.cycles ≤ 49 ∧
      (r.toState s).pc = 0x3484#64 ∧ r.stop = .ecall ∧
      (r.toState s).getReg .x5 = 0#64 ∧ (r.toState s).getReg .x10 = source ∧
      (r.toState s).getReg .x11 = 384#64 ∧ (r.toState s).getReg .x12 = answer := by
    fin_cases l <;> exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hn, hc, hp, hf, ha, hb, hd, he⟩ := hRest
  refine ⟨hstep, hn, hc, hp, hecall hf, ha, hb, hd, he, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · fin_cases l <;> simpa (config := {decide := true})
      [r, preparation, compress0.res, compress1.res, compress2.res, compress3.res, memEval, Addr.eval,
        E.eval, BinOp.eval, hx11, hx12, hx13, source] using hhead
  · fin_cases l <;> exact hx14
  · intro i hi hj
    fin_cases l <;> fin_cases i <;> first | rfl | simp [htL] at hi hj
  · intro i hi hj
    fin_cases l <;> fin_cases i <;> first | rfl | simp [htL] at hi hj
  · apply SymState.regsPreserved
    fin_cases l <;> rfl
  · have hm : r.st.mem.all (fun kv =>
        kv.1.base.isNone && decide (0x11a0 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0x1320)) = true := by
      fin_cases l <;> rfl
    apply SymState.memEqOutside
    intro kv hk p hout heq
    have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hm kv hk)
    have hb : kv.1.base = none := by simpa using hh.1
    have hv := of_decide_eq_true hh.2
    rw [show kv.1.eval s = kv.1.off by simp [Addr.eval, hb]] at heq
    have hx := hout (0x11a0, 0x1320) (by simp)
    rw [heq] at hx
    exact hx.elim (Nat.not_lt_of_ge hv.1) (Nat.not_le_of_lt hv.2)

/-- The signer compresses the prepared WOTS endpoints in one six-block request. -/
theorem hash_endpoints (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (ends : Fin (htL l) → NodeC) (hpc : s.pc = sign_pc_compress)
    (hl : lf < 4096) (ht : tree.toNat < 2 ^ 40)
    (hlen : s.getReg .x10 = BitVec.ofNat 64 (htL l))
    (hlayer : s.getReg .x11 = BitVec.ofNat 64 l.val)
    (hleaf : s.getReg .x12 = BitVec.ofNat 64 lf) (htree : s.getReg .x13 = tree)
    (hmask : s.getReg .x14 = wotsOverflowMask ends)
    (hslots : ∀ i : Fin 48, ∀ _hpos : 0 < i.val, ∀ hi : i.val < 1 + 2 * htL l,
      s.getMem (source + BitVec.ofNat 64 (8 * i.val)) =
        let j : Fin (htL l) := ⟨(i.val - 1) / 2, by omega⟩
        let w := wotsSlotWords (ends j)
        if (i.val - 1) % 2 = 0 then w.1 else w.2) :
    SimRun signImage s (qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)) 51
      (fun t a c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ AnswerAt t a ∧
        RegsPreserved clobbers s t ∧ MemEqOutside [(0x11a0, 0x1320), (0x1180, 0x11a0)] s t ∧
        c.cycles ≤ 830 ∧ c.blocks = 6 ∧ c.calls = 1) := by
  obtain ⟨hstep, hcount, hcycles, hp, hf, ht0, ha0, ha1, ha2, hmem⟩ :=
    setup s l lf tree (wotsOverflowMask ends) hpc hl ht hlen hlayer hleaf htree hmask
  let u := (preparation l).toState s
  have hv := hashArgumentsValid_of u source answer 6 ha0 ha1 ha2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends := by
    unfold reqWotsCompress
    apply hashInput_eq_qBlock6 u source (htL l) (htL_le_23 l) _ ends ha0 ha1 (by decide) (by decide)
    intro i
    by_cases hz : i.val = 0
    · have hzero : i = 0 := Fin.ext hz
      subst i
      exact hmem.header
    · by_cases hi : i.val < 1 + 2 * htL l
      · simp only [hz, ↓reduceDIte, hi]
        rw [hmem.slots i (by omega) hi]
        exact hslots i (by omega) hi
      · by_cases ht : i.val = 47
        · have hlast : i = ⟨47, by decide⟩ := Fin.ext ht
          have hlt : 1 + 2 * htL l ≤ 47 := by have := htL_le_23 l; omega
          subst i
          change u.getMem (source + 376#64) = _
          rw [hmem.mask]
          simp only [hz, ↓reduceDIte, hi, if_true]
        · simp only [hz, ↓reduceDIte, hi, ht, if_false]
          exact hmem.padding i (by omega) (by have := i.isLt; omega)
  have hpre := SimRun.steps_then hstep (SimRun.of_hash hf ht0 hv hq)
  have hrun := hpre.then_steps (k := 1) (cyc := 1)
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (by
      rintro t a c ⟨_, ⟨rfl, _⟩, _, _⟩ _
      apply Steps.of_ret codeAt_sign_block_3488 0 rfl
      change u.pc + 4#64 = _
      rw [hp]; rfl)
  refine hrun.conseq (by omega) ?_
  rintro t a c ⟨_, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  refine ⟨?_, ?_, ?_,
    hmem.mem.append (writeHash_memEqOutside u a answer ha2 (by decide)), ?_, rfl, rfl⟩
  · rw [writeHash_getReg, hmem.regs _ (by decide)]
    rfl
  · have hh := writeHash_getMem_words u a
    change u.getReg .x12 = answer at ha2
    rw [ha2] at hh
    change AnswerAt (writeHash u a) a
    exact hh
  · intro r hr
    rw [MachineState.getReg_setPC, writeHash_getReg]
    exact hmem.regs r hr
  · change (preparation l).cycles + 780 + 1 ≤ 830
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignCompress
