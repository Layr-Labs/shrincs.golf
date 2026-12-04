import ShrincsGolfCandidate.W2.Ref.Common

/-!
# Verified Spec of `procPorsCheck` (Shared by `Verify` and `Sign`)

Proves exact deterministic execution (`Steps`) of `W2.Prog.procPorsCheck` (`54` insns)
starting from `gp = 0x2000`, `Words32At s 0x2180#64 d`:
* Returns `a0 = 1` if `powGood d = true` (and stores `porsSorted (hmsgForsIdx d)` as 9 × 64-bit
  words at `ADDR_PORS_IDXS = 0x2420..0x2467`), else `a0 = 0`.
* Executes in `k ≤ 780` steps/cycles (`6` steps on `powVal d ≥ 78`).
* Clobbers only `{a0, t0..t6}` and `[ADDR_PORS_IDXS .. ADDR_PORS_IDXS + 72)`.
-/

namespace ShrincsGolfCandidate.W2.Ref
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm ShrincsGolfCandidate.W2.Prog ShrincsGolfCandidate.W2.Spec
open MachineState

/-! ### 1. Extra single-step lemmas (`xor`, `bgeu`, `bltu`) and bit-extraction helpers -/

theorem step_xor {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.XOR rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_bgeu_taken_nat {image : Image} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BGEU rs1 rs2 imm)))
    (hcond : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend13 imm)) :=
  Asm.step_bgeu_taken hf (by rw [BitVec.ult_eq_decide]; exact decide_eq_false (by omega))

theorem step_bgeu_not_taken_nat {image : Image} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BGEU rs1 rs2 imm)))
    (hcond : (s.getReg rs1).toNat < (s.getReg rs2).toNat) :
    Steps image s 1 1 (s.setPC (s.pc + 4#64)) :=
  Asm.step_bgeu_not_taken hf (by rw [BitVec.ult_eq_decide]; exact decide_eq_true hcond)

theorem step_bltu_taken_nat {image : Image} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BLTU rs1 rs2 imm)))
    (hcond : (s.getReg rs1).toNat < (s.getReg rs2).toNat) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend13 imm)) :=
  Asm.step_bltu_taken hf (by rw [BitVec.ult_eq_decide]; exact decide_eq_true hcond)

theorem step_bltu_not_taken_nat {image : Image} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hf : fetch image s = some (.base (.BLTU rs1 rs2 imm)))
    (hcond : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat) :
    Steps image s 1 1 (s.setPC (s.pc + 4#64)) :=
  Asm.step_bltu_not_taken hf (by rw [BitVec.ult_eq_decide]; exact decide_eq_false (by omega))

private theorem accessValid8_of_aligned {a : Word}
    (h1 : a.toNat % 8 = 0) (h2 : a.toNat + 8 ≤ MEMORY_BYTES) :
    accessValid a 8 = true := by
  simp only [accessValid, rangeValid, h1, decide_true, Bool.and_true, decide_eq_true_eq]
  exact h2

private theorem signExtend12_neg8 : signExtend12 0xFF8#12 = (-8#64) := by decide
private theorem signExtend13_neg56 : signExtend13 (rel13 21 7) = (-56#64) := by decide
private theorem signExtend13_neg40 : signExtend13 (rel13 35 25) = (-40#64) := by decide
private theorem signExtend13_neg8 : signExtend13 (rel13 45 43) = (-8#64) := by decide
private theorem signExtend13_neg32 : signExtend13 (rel13 47 39) = (-32#64) := by decide
private theorem signExtend21_neg20 : signExtend21 (rel21 32 27) = (-20#64) := by decide

private theorem powVal_eq_ushiftRight56 (d : BitVec 256) :
    (d.extractLsb' 0 64 >>> 56).toNat = (powVal d).toNat := by
  have heq : d.extractLsb' 0 64 >>> 56 = BitVec.ofNat 64 (powVal d).toNat := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
    change (decide (56 + i < 64) && d.getLsbD (56 + i)) = (powVal d).getLsbD i
    simp only [powVal, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8
    · simp [h8, show 56 + i < 64 by omega]
    · simp [h8, show ¬ 56 + i < 64 by omega]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (powVal d).isLt; omega)]

private theorem slice17_eq (w : Word) (k : Nat) (hk : 17 * k + 17 ≤ 64) :
    (((w >>> (17 * k)) <<< 47) >>> 47) =
      BitVec.ofNat 64 (w.extractLsb' (17 * k) 17).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  change (decide (47 + i < 64) && !decide (47 + i < 47) && w.getLsbD (17 * k + (47 + i - 47))) =
    (w.extractLsb' (17 * k) 17).getLsbD i
  simp only [BitVec.getLsbD_extractLsb']
  by_cases h17 : i < 17
  · simp [h17, show 47 + i < 64 by omega, show ¬ 47 + i < 47 by omega,
      show 47 + i - 47 = i by omega, show 17 * k + i < 64 by omega]
  · simp [h17, show ¬ 47 + i < 64 by omega]

private theorem extract17_of_word (d : BitVec 256) (wIdx : Nat) (hw : wIdx < 3) (j : Nat) (hj : j < 3) :
    ((d.extractLsb' (64 * (wIdx + 1)) 64).extractLsb' (17 * j) 17) =
      hmsgForsIdx d ⟨3 * wIdx + j, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold hmsgForsIdx
  rcases (show wIdx = 0 ∨ wIdx = 1 ∨ wIdx = 2 by omega) with rfl | rfl | rfl
  · simp only [show 3 * 0 + j < 3 by omega, ↓reduceIte, BitVec.getLsbD_extractLsb', hi,
      decide_true, Bool.true_and, show 17 * j + i < 64 by omega]
    congr 1; omega
  · simp only [show ¬ 3 * 1 + j < 3 by omega, show 3 * 1 + j < 6 by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 17 * j + i < 64 by omega]
    congr 1; omega
  · simp only [show ¬ 3 * 2 + j < 3 by omega, show ¬ 3 * 2 + j < 6 by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 17 * j + i < 64 by omega]
    congr 1; omega

/-! ### 2. Pure list model of in-place insertion sort (`insertStep`) & equivalence with `porsSorted` -/

private def insertStep (xs : List Nat) : Nat → Nat → List Nat
  | 0, key => xs.set 0 key
  | j + 1, key =>
      if xs.getD j 0 ≤ key then xs.set (j + 1) key
      else insertStep (xs.set (j + 1) (xs.getD j 0)) j key

private theorem list_set_eq_take_drop {α : Type} (xs : List α) (j : Nat) (v : α) (hj : j < xs.length) :
    xs.set j v = xs.take j ++ v :: xs.drop (j + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hmin : (xs.take j).length = j := List.length_take_of_le (by omega)
    by_cases hlt : i < j
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
    · by_cases heq : i = j
      · subst heq
        rw [List.getElem_set_self, List.getElem_append_right (by omega)]
        simp [hmin]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega)]
        have hpos : i - (xs.take j).length = (i - j - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega

private theorem insertStep_spec :
    ∀ (j : Nat) (xs : List Nat) (key : Nat),
      j < xs.length →
      (xs.take j).Pairwise (· ≤ ·) →
      (insertStep xs j key).length = xs.length ∧
      (insertStep xs j key).drop (j + 1) = xs.drop (j + 1) ∧
      ((insertStep xs j key).take (j + 1)).Pairwise (· ≤ ·) ∧
      ((insertStep xs j key).take (j + 1)).Perm (key :: xs.take j)
  | 0, xs, key, hlt, _ => by
      have heq := list_set_eq_take_drop xs 0 key hlt
      simp only [insertStep, heq, List.take_zero, List.nil_append]
      refine ⟨by simp; omega, by simp, by simp, List.Perm.refl _⟩
  | j + 1, xs, key, hlt, hpw => by
      have hj_lt : j < xs.length := by omega
      have hget : xs.getD j 0 = xs[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; rfl
      have htake_succ : xs.take (j + 1) = xs.take j ++ [xs[j]] := List.take_succ_eq_append_getElem hj_lt
      have hpw_split : (xs.take j).Pairwise (· ≤ ·) ∧ ∀ y ∈ xs.take j, y ≤ xs[j] := by
        rw [htake_succ, List.pairwise_append] at hpw
        exact ⟨hpw.1, fun y hy => hpw.2.2 y hy xs[j] List.mem_cons_self⟩
      unfold insertStep
      rw [hget]
      by_cases hle : xs[j] ≤ key
      · rw [if_pos hle]
        have heq := list_set_eq_take_drop xs (j + 1) key hlt
        have hlen_t : (xs.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
        have hlen_t2 : (xs.take (j + 1) ++ [key]).length = j + 2 := by simp [hlen_t]
        have htake_res : (xs.set (j + 1) key).take (j + 2) = xs.take (j + 1) ++ [key] := by
          rw [heq, show xs.take (j + 1) ++ key :: xs.drop (j + 2) =
            (xs.take (j + 1) ++ [key]) ++ xs.drop (j + 2) by simp]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hdrop_res : (xs.set (j + 1) key).drop (j + 2) = xs.drop (j + 2) := by
          rw [heq, show xs.take (j + 1) ++ key :: xs.drop (j + 2) =
            (xs.take (j + 1) ++ [key]) ++ xs.drop (j + 2) by simp]
          rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen_t2,
            Nat.sub_self, List.drop_zero]
        refine ⟨by simp, hdrop_res, ?_, ?_⟩
        · rw [htake_res, List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton .., fun y hy z hz => ?_⟩
          simp only [List.mem_singleton] at hz; subst hz
          rw [htake_succ, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy' | rfl
          · exact Nat.le_trans (hpw_split.2 y hy') hle
          · exact hle
        · rw [htake_res]
          exact List.perm_append_singleton key (xs.take (j + 1))
      · rw [if_neg hle]
        set xs' := xs.set (j + 1) xs[j]
        have hlen' : xs'.length = xs.length := List.length_set
        have hxs'_eq := list_set_eq_take_drop xs (j + 1) xs[j] hlt
        have htake' : xs'.take j = xs.take j := by
          dsimp only [xs']
          rw [hxs'_eq, htake_succ, List.append_assoc,
            List.take_append_of_le_length (by rw [List.length_take_of_le (by omega)]),
            List.take_of_length_le (by rw [List.length_take_of_le (by omega)])]
        have hdrop' : xs'.drop (j + 1) = xs[j] :: xs.drop (j + 2) := by
          dsimp only [xs']
          have hlt1 : (xs.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
          rw [hxs'_eq, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
            hlt1, Nat.sub_self, List.drop_zero]
        have ih := insertStep_spec j xs' key (by omega) (by rw [htake']; exact hpw_split.1)
        set res := insertStep xs' j key
        have hres_len : res.length = xs.length := ih.1.trans hlen'
        have hres_drop1 : res.drop (j + 1) = xs[j] :: xs.drop (j + 2) := ih.2.1.trans hdrop'
        have hres_take2 : res.take (j + 2) = res.take (j + 1) ++ [xs[j]] := by
          have h1 : res = res.take (j + 1) ++ res.drop (j + 1) := (List.take_append_drop (j + 1) res).symm
          rw [hres_drop1] at h1
          have hlt1 : (res.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
          have h2 : res = (res.take (j + 1) ++ [xs[j]]) ++ xs.drop (j + 2) := by simpa [List.append_assoc] using h1
          conv_lhs => rw [h2]
          rw [List.take_append_of_le_length (by simp [hlt1]), List.take_of_length_le (by simp [hlt1])]
        have hres_drop2 : res.drop (j + 2) = xs.drop (j + 2) := by
          rw [show j + 2 = (j + 1) + 1 by omega, ← List.drop_drop, hres_drop1, List.drop_succ_cons, List.drop_zero]
        refine ⟨hres_len, hres_drop2, ?_, ?_⟩
        · rw [hres_take2, List.pairwise_append]
          refine ⟨ih.2.2.1, List.pairwise_singleton .., fun y hy z hz => ?_⟩
          simp only [List.mem_singleton] at hz; subst hz
          have hmem := ih.2.2.2.mem_iff.mp hy
          rw [htake', List.mem_cons] at hmem
          rcases hmem with rfl | hy'
          · omega
          · exact hpw_split.2 y hy'
        · rw [hres_take2, htake_succ]
          have h1 : (res.take (j + 1) ++ [xs[j]]).Perm ((key :: xs.take j) ++ [xs[j]]) := by
            rw [← htake']; exact ih.2.2.2.append_right [xs[j]]
          simpa only [List.cons_append] using h1

private theorem list_perm_eq_of_pairwise_le {l1 l2 : List Nat}
    (hp : l1.Perm l2) (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·)) : l1 = l2 :=
  hp.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba) h1 h2

/-! ### 3. `PorsIdxsAt` predicate and `procPorsCheck` sub-loop `Steps` proofs -/

/-- The 9 × 64-bit words at `ADDR_PORS_IDXS` (`0x2420..0x2467`) store `xs : List Nat` (`len = 9`). -/
def PorsIdxsAt (s : MachineState) (xs : List Nat) : Prop :=
  xs.length = 9 ∧ ∀ i : Fin 9,
    s.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i.val)) = BitVec.ofNat 64 (xs.getD i.val 0)

private theorem porsIdxs_addr (k : Nat) (hk : k < 9) :
    accessValid (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * k)) 8 = true := by
  have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlt : 0x2420 + 8 * k < 2 ^ 64 := by omega
  apply accessValid8_of_aligned
  · rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  · rw [h0, hM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

private theorem ofNat64_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

private theorem porsIdxs_mem_frame_outside {wa : Word} {k : Nat} (hk : k < 9)
    (hout : wa.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ wa.toNat) :
    wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * k) := by
  intro h; subst h
  have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ADDR_PORS_IDXS + 8 * k < 2 ^ 64)] at hout
  omega

private theorem fetch_porsCheck_at {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) {off : Nat} {w : BitVec 32}
    {ins : Instruction} {s : MachineState}
    (hget : procPorsCheck[off]? = some w)
    (hdec : decodeInstruction w = some ins)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * off)) :
    fetch image s = some ins :=
  codeAt_fetch_at hcode hget hdec hpc

private theorem and_not_one_of_even {a : Word} (h : a.toNat % 2 = 0) : a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    have hlsb : a.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]; omega
    rw [hlsb]; simp
  · have h1 : (1#64 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ i)))
    rw [h1]; simp

/-- Helper: `fail` (`50..51`) returns `a0 = 0` in 2 steps. -/
private theorem steps_porsCheck_fail {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) (s : MachineState)
    (hpc : s.pc = base + 200#64) (hra : (s.getReg ra).toNat % 2 = 0) :
    Steps image s 2 2 ((s.setReg a0 0#64).setPC (s.getReg ra)) := by
  let s1 := (s.setReg a0 0#64).setPC (base + 204#64)
  have st0 : Steps image s 1 1 s1 :=
    (step_addi (fetch_porsCheck_at hcode (off := 50) rfl (decode_addi ..) hpc)).of_state_eq
      (by simp [s1, getReg_zero, show signExtend12 0#12 = 0#64 by decide, hpc, add_word_const])
  have st1 := step_jalr (fetch_porsCheck_at hcode (off := 51) rfl (decode_jalr ..) (s := s1) rfl)
  exact (Steps.trans st0 st1).of_state_eq (by
    have hpc_ret : s1.getReg ra + signExtend12 0#12 &&& ~~~1#64 = s.getReg ra := by
      simp only [s1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : a0 ≠ ra),
        show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
      exact and_not_one_of_even hra
    rw [hpc_ret, setReg_zero, setPC_setPC])

/-- Helper: `ok` (`52..53`) returns `a0 = 1` in 2 steps. -/
private theorem steps_porsCheck_ok {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) (s : MachineState)
    (hpc : s.pc = base + 208#64) (hra : (s.getReg ra).toNat % 2 = 0) :
    Steps image s 2 2 ((s.setReg a0 1#64).setPC (s.getReg ra)) := by
  let s1 := (s.setReg a0 1#64).setPC (base + 212#64)
  have st0 : Steps image s 1 1 s1 :=
    (step_addi (fetch_porsCheck_at hcode (off := 52) rfl (decode_addi ..) hpc)).of_state_eq
      (by simp [s1, getReg_zero, show signExtend12 1#12 = 1#64 by decide, hpc, add_word_const])
  have st1 := step_jalr (fetch_porsCheck_at hcode (off := 53) rfl (decode_jalr ..) (s := s1) rfl)
  exact (Steps.trans st0 st1).of_state_eq (by
    have hpc_ret : s1.getReg ra + signExtend12 0#12 &&& ~~~1#64 = s.getReg ra := by
      simp only [s1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : a0 ≠ ra),
        show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
      exact and_not_one_of_even hra
    rw [hpc_ret, setReg_zero, setPC_setPC])

/-- Inner insertion-sort loop (`27..33`) matches `insertStep xs j key` in `≤ 6 * j + 4` steps! -/
private theorem steps_porsCheck_sortInner {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) :
    ∀ (j : Nat) (xs : List Nat) (key : Nat) (s : MachineState),
      j < 9 →
      key < 2 ^ 17 →
      (∀ x ∈ xs, x < 2 ^ 17) →
      PorsIdxsAt s xs →
      s.pc = base + 108#64 →
      s.getReg t2 = BitVec.ofNat 64 key →
      s.getReg t3 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * j) →
      s.getReg t6 = BitVec.ofNat 64 ADDR_PORS_IDXS →
      ∃ k s', k ≤ 6 * j + 4 ∧ Steps image s k k s' ∧
        s'.pc = base + 136#64 ∧
        PorsIdxsAt s' (insertStep xs j key) ∧
        (∀ r, r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, wa.toNat % 8 = 0 →
          (wa.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ wa.toNat) →
          s'.getMem wa = s.getMem wa) := by
  intro j
  induction j with
  | zero =>
      intro xs key s _ _ _ hxs hpc ht2 ht3 ht6
      have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
      let s1 := s.setPC (base + 132#64)
      have st27 : Steps image s 1 1 s1 :=
        (step_beq_taken (fetch_porsCheck_at hcode (off := 27) rfl (decode_beq _ _ _ (by decide)) hpc)
          (by rw [ht3, ht6]; simp [h0])).of_state_eq
          (by rw [hpc, show signExtend13 (rel13 27 33) = 24#64 by decide, add_word_const])
      let d0 := BitVec.ofNat 64 ADDR_PORS_IDXS
      let s2 := (s.setMem d0 (BitVec.ofNat 64 key)).setPC (base + 136#64)
      have st33 : Steps image s1 1 1 s2 :=
        (Asm.step_sd (fetch_porsCheck_at hcode (off := 33) rfl (decode_sd ..) (s := s1) rfl)
          (by simp only [s1, getReg_setPC, ht3, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
              exact porsIdxs_addr 0 (by omega))).of_state_eq
          (by simp only [s1, s2, d0, getReg_setPC, ht3, ht2, Nat.mul_zero, Nat.add_zero,
                show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, setMem_setPC, setPC_setPC,
                pc_setPC', add_word_const])
      refine ⟨2, s2, by omega, Steps.trans st27 st33, rfl, ?_, ?_, ?_⟩
      · refine ⟨by simp [insertStep, hxs.1], fun i => ?_⟩
        simp only [s2, getMem_setPC]
        by_cases hi0 : i.val = 0
        · rw [hi0, Nat.mul_zero, Nat.add_zero, getMem_setMem_eq]
          simp [insertStep, List.getD_eq_getElem?_getD, hxs.1]
        · have hne : BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i.val) ≠ d0 :=
            ofNat64_ne_of_ne (by have := i.isLt; omega) (by omega) (by omega)
          rw [getMem_setMem_ne hne, hxs.2 i]
          have hlt : i.val < xs.length := by rw [hxs.1]; exact i.isLt
          simp [insertStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : i.val < (xs.set 0 key).length),
            List.getElem_set_ne (by omega : 0 ≠ i.val), List.getElem?_eq_getElem hlt]
      · intro r _ _; simp [s2]
      · intro wa _ hout
        simp only [s2, getMem_setPC]
        rw [getMem_setMem_ne (by simpa [d0] using porsIdxs_mem_frame_outside (by omega : 0 < 9) hout)]
  | succ j ih =>
      intro xs key s hj hkey hxs_lt hxs hpc ht2 ht3 ht6
      have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
      have hne_base : s.getReg t3 ≠ s.getReg t6 := by
        rw [ht3, ht6]
        exact ofNat64_ne_of_ne (by omega) (by omega) (by omega)
      let s1 := s.setPC (base + 112#64)
      have st27 : Steps image s 1 1 s1 :=
        (step_beq_not_taken (fetch_porsCheck_at hcode (off := 27) rfl (decode_beq _ _ _ (by decide)) hpc) hne_base).of_state_eq
          (by rw [hpc, add_word_const])
      have haddr_prev : s1.getReg t3 + signExtend12 0xFF8#12 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * j) := by
        simp only [s1, getReg_setPC, ht3, signExtend12_neg8]
        rw [show ADDR_PORS_IDXS + 8 * (j + 1) = (ADDR_PORS_IDXS + 8 * j) + 8 by omega,
          BitVec.ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 8 : Word) + (-8#64) = 0#64 by decide,
          BitVec.add_zero]
      let prevVal := BitVec.ofNat 64 (xs.getD j 0)
      have hmem_prev : s1.getMem (s1.getReg t3 + signExtend12 0xFF8#12) = prevVal := by
        rw [haddr_prev]; exact hxs.2 ⟨j, by omega⟩
      let s2 := (s.setReg t4 prevVal).setPC (base + 116#64)
      have st28 : Steps image s1 1 1 s2 :=
        (Asm.step_ld (fetch_porsCheck_at hcode (off := 28) rfl (decode_ld ..) (s := s1) rfl)
          (by rw [haddr_prev]; exact porsIdxs_addr j (by omega))).of_state_eq
          (by rw [hmem_prev]; simp only [s1, s2, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hprev_lt : xs.getD j 0 < 2 ^ 17 := by
        have hlen := hxs.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hxs_lt _ (List.getElem_mem _)
      have ht4_2 : s2.getReg t4 = prevVal := by
        simp only [s2, getReg_setPC, getReg_setReg_eq (by decide : t4 ≠ .x0)]
      have ht2_2 : s2.getReg t2 = BitVec.ofNat 64 key := by
        simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t2), ht2]
      have ht3_2 : s2.getReg t3 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (j + 1)) := by
        simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3), ht3]
      let dCur := BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (j + 1))
      by_cases hle : xs.getD j 0 ≤ key
      · let s3 := (s.setReg t4 prevVal).setPC (base + 132#64)
        have st29 : Steps image s2 1 1 s3 :=
          (step_bgeu_taken_nat (fetch_porsCheck_at hcode (off := 29) rfl (decode_bgeu _ _ _ (by decide)) (s := s2) rfl)
            (by rw [ht2_2, ht4_2]; simp only [prevVal, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : key < 2 ^ 64), Nat.mod_eq_of_lt (by omega : xs.getD j 0 < 2 ^ 64)]; omega)).of_state_eq
            (by simp only [s2, s3, pc_setPC', setPC_setPC, show signExtend13 (rel13 29 33) = 16#64 by decide, add_word_const])
        let s4 := ((s.setReg t4 prevVal).setMem dCur (BitVec.ofNat 64 key)).setPC (base + 136#64)
        have st33 : Steps image s3 1 1 s4 :=
          (Asm.step_sd (fetch_porsCheck_at hcode (off := 33) rfl (decode_sd ..) (s := s3) rfl)
            (by simp only [s3, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3), ht3,
                  show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact porsIdxs_addr (j + 1) hj)).of_state_eq
            (by simp only [s3, s4, dCur, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3),
                  getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t2), ht3, ht2,
                  show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
        refine ⟨4, s4, by omega, Steps.trans st27 (Steps.trans st28 (Steps.trans st29 st33)), rfl, ?_, ?_, ?_⟩
        · refine ⟨by rw [insertStep, if_pos hle, List.length_set, hxs.1], fun i => ?_⟩
          simp only [insertStep, if_pos hle, s4, getMem_setPC]
          by_cases hieq : i.val = j + 1
          · rw [hieq, getMem_setMem_eq]
            have hlt : j + 1 < (xs.set (j + 1) key).length := by simp [hxs.1]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_set_self]
          · have hne : BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i.val) ≠ dCur :=
              ofNat64_ne_of_ne (by have := i.isLt; omega) (by omega) (by omega)
            rw [getMem_setMem_ne hne, getMem_setReg, hxs.2 i]
            have hlt : i.val < xs.length := by rw [hxs.1]; exact i.isLt
            have hlt' : i.val < (xs.set (j + 1) key).length := by rw [List.length_set, hxs.1]; exact i.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
              List.getElem_set_ne (by omega : j + 1 ≠ i.val)]
        · intro r _ hr4
          simp only [s4, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
        · intro wa _ hout
          simp only [s4, getMem_setPC]
          rw [getMem_setMem_ne (porsIdxs_mem_frame_outside hj hout), getMem_setReg]
      · let s3 := (s.setReg t4 prevVal).setPC (base + 120#64)
        have st29 : Steps image s2 1 1 s3 :=
          (step_bgeu_not_taken_nat (fetch_porsCheck_at hcode (off := 29) rfl (decode_bgeu _ _ _ (by decide)) (s := s2) rfl)
            (by rw [ht2_2, ht4_2]; simp only [prevVal, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : key < 2 ^ 64), Nat.mod_eq_of_lt (by omega : xs.getD j 0 < 2 ^ 64)]; omega)).of_state_eq
            (by simp only [s2, s3, pc_setPC', setPC_setPC, add_word_const])
        let s4 := ((s.setReg t4 prevVal).setMem dCur prevVal).setPC (base + 124#64)
        have st30 : Steps image s3 1 1 s4 :=
          (Asm.step_sd (fetch_porsCheck_at hcode (off := 30) rfl (decode_sd ..) (s := s3) rfl)
            (by simp only [s3, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3), ht3,
                  show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact porsIdxs_addr (j + 1) hj)).of_state_eq
            (by simp only [s3, s4, dCur, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3),
                  getReg_setReg_eq (by decide : t4 ≠ .x0), ht3,
                  show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
        let s5 := (((s.setReg t4 prevVal).setMem dCur prevVal).setReg t3 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * j))).setPC (base + 128#64)
        have ht3_sub : BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (j + 1)) + signExtend12 0xFF8#12 =
            BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * j) := by
          simpa only [s1, getReg_setPC, ht3] using haddr_prev
        have st31 : Steps image s4 1 1 s5 :=
          (step_addi (fetch_porsCheck_at hcode (off := 31) rfl (decode_addi ..) (s := s4) rfl)).of_state_eq
            (by simp only [s4, s5, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3),
                  ht3, ht3_sub, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
        let s6 := (((s.setReg t4 prevVal).setMem dCur prevVal).setReg t3 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * j))).setPC (base + 108#64)
        have st32 : Steps image s5 1 1 s6 :=
          (step_jal (fetch_porsCheck_at hcode (off := 32) rfl (decode_jal _ _ (by decide)) (s := s5) rfl)).of_state_eq
            (by simp only [s5, s6, setReg_zero, pc_setPC', setPC_setPC, signExtend21_neg20, add_word_sub base 128 20 (by omega)])
        have hstep6 : Steps image s 6 6 s6 :=
          Steps.trans st27 (Steps.trans st28 (Steps.trans st29 (Steps.trans st30 (Steps.trans st31 st32))))
        set xs' := xs.set (j + 1) (xs.getD j 0)
        have hxs'_lt : ∀ x ∈ xs', x < 2 ^ 17 := fun x hx => by
          rcases List.mem_or_eq_of_mem_set hx with hm | rfl
          · exact hxs_lt x hm
          · exact hprev_lt
        have hxs'_at : PorsIdxsAt s6 xs' := by
          refine ⟨by simp [xs', hxs.1], fun i => ?_⟩
          simp only [s6, getMem_setPC, getMem_setReg]
          by_cases hieq : i.val = j + 1
          · rw [hieq, getMem_setMem_eq]
            have hlt : j + 1 < xs'.length := by simp [xs', hxs.1]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [xs', prevVal]; rw [List.getElem_set_self]
          · have hne : BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i.val) ≠ dCur :=
              ofNat64_ne_of_ne (by have := i.isLt; omega) (by omega) (by omega)
            rw [getMem_setMem_ne hne, getMem_setReg, hxs.2 i]
            have hlt : i.val < xs.length := by rw [hxs.1]; exact i.isLt
            have hlt' : i.val < xs'.length := by simp only [xs', List.length_set, hxs.1]; exact i.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
            dsimp only [xs']; rw [List.getElem_set_ne (by omega : j + 1 ≠ i.val)]
        obtain ⟨k', s', hk', hrest, hpc', hxs', hreg', hmem'⟩ :=
          ih xs' key s6 (by omega) hkey hxs'_lt hxs'_at rfl
            (by simp only [s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t2),
                  getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t2), ht2])
            (by simp only [s6, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0)])
            (by simp only [s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t6),
                  getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t6), ht6])
        refine ⟨6 + k', s', by omega, Steps.trans hstep6 hrest, hpc', ?_, ?_, ?_⟩
        · change PorsIdxsAt s' (if xs.getD j 0 ≤ key then _ else insertStep xs' j key)
          rw [if_neg hle]; exact hxs'
        · intro r hr3 hr4
          rw [hreg' r hr3 hr4]
          simp only [s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setMem,
            getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
        · intro wa hal hout
          rw [hmem' wa hal hout]
          simp only [s6, getMem_setPC, getMem_setReg]
          rw [getMem_setMem_ne (porsIdxs_mem_frame_outside hj hout), getMem_setReg]

/-- Outer insertion-sort loop (`25..35`): runs `rem + 1` iterations from index `i` (`i + (rem + 1) = 9`). -/
private theorem steps_porsCheck_sortOuter {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) :
    ∀ (rem : Nat) (i : Nat) (xs : List Nat) (s : MachineState),
      1 ≤ i → i + (rem + 1) = 9 →
      (∀ x ∈ xs, x < 2 ^ 17) →
      (xs.take i).Pairwise (· ≤ ·) →
      PorsIdxsAt s xs →
      s.pc = base + 100#64 →
      s.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) →
      s.getReg t1 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 72) →
      s.getReg t6 = BitVec.ofNat 64 ADDR_PORS_IDXS →
      ∃ k s' xs', k ≤ 56 * (rem + 1) ∧ Steps image s k k s' ∧
        s'.pc = base + 144#64 ∧
        PorsIdxsAt s' xs' ∧ xs'.Perm xs ∧ xs'.Pairwise (· ≤ ·) ∧
        (∀ x ∈ xs', x < 2 ^ 17) ∧
        (∀ r, r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, wa.toNat % 8 = 0 →
          (wa.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ wa.toNat) →
          s'.getMem wa = s.getMem wa) := by
  intro rem
  have hstep1 : ∀ (i : Nat) (xs : List Nat) (s : MachineState),
      1 ≤ i → i < 9 → (∀ x ∈ xs, x < 2 ^ 17) → (xs.take i).Pairwise (· ≤ ·) →
      PorsIdxsAt s xs → s.pc = base + 100#64 →
      s.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) →
      s.getReg t1 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 72) →
      s.getReg t6 = BitVec.ofNat 64 ADDR_PORS_IDXS →
      ∃ k s4 xs1, k ≤ 55 ∧ Steps image s k k s4 ∧
        s4.pc = base + 140#64 ∧
        s4.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)) ∧
        s4.getReg t1 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 72) ∧
        s4.getReg t6 = BitVec.ofNat 64 ADDR_PORS_IDXS ∧
        PorsIdxsAt s4 xs1 ∧ xs1.Perm xs ∧ (xs1.take (i + 1)).Pairwise (· ≤ ·) ∧
        (∀ x ∈ xs1, x < 2 ^ 17) ∧
        (∀ r, r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s4.getReg r = s.getReg r) ∧
        (∀ wa : Word, wa.toNat % 8 = 0 →
          (wa.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ wa.toNat) →
          s4.getMem wa = s.getMem wa) := by
    intro i xs s hi1 hi9 hxs_lt hpw hxs hpc ht0 ht1 ht6
    have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
    have hal_i := porsIdxs_addr i hi9
    set key := xs.getD i 0
    have hkey_lt : key < 2 ^ 17 := by
      have hlen := hxs.1
      rw [show key = xs.getD i 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hxs_lt _ (List.getElem_mem _)
    have hmem_i : s.getMem (s.getReg t0 + signExtend12 0#12) = BitVec.ofNat 64 key := by
      rw [ht0, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact hxs.2 ⟨i, hi9⟩
    let s1 := (s.setReg t2 (BitVec.ofNat 64 key)).setPC (base + 104#64)
    have st25 : Steps image s 1 1 s1 :=
      (Asm.step_ld (fetch_porsCheck_at hcode (off := 25) rfl (decode_ld ..) hpc)
        (by simp only [ht0, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact hal_i)).of_state_eq
        (by rw [hmem_i, hpc, add_word_const])
    let s2 := ((s.setReg t2 (BitVec.ofNat 64 key)).setReg t3 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i))).setPC (base + 108#64)
    have st26 : Steps image s1 1 1 s2 :=
      (step_addi (fetch_porsCheck_at hcode (off := 26) rfl (decode_addi ..) (s := s1) rfl)).of_state_eq
        (by simp only [s1, s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t0), ht0,
              show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    obtain ⟨kIn, s3, hkIn, hIn, hpc3, hxs3, hreg3, hmem3⟩ :=
      steps_porsCheck_sortInner hcode i xs key s2 hi9 hkey_lt hxs_lt
        ⟨hxs.1, fun m => by simp only [s2, getMem_setPC, getMem_setReg]; exact hxs.2 m⟩ rfl
        (by simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t2),
              getReg_setReg_eq (by decide : t2 ≠ .x0)])
        (by simp only [s2, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0)])
        (by simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t6),
              getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t6), ht6])
    set xs1 := insertStep xs i key
    have hspec := insertStep_spec i xs key (by rw [hxs.1]; exact hi9) hpw
    have hperm1 : xs1.Perm xs := by
      have h1 : xs1 = xs1.take (i + 1) ++ xs1.drop (i + 1) := (List.take_append_drop (i + 1) xs1).symm
      have h2 : xs = xs.take i ++ key :: xs.drop (i + 1) := by
        have hlen := hxs.1
        have hget : key = xs[i]'(by omega) := by
          simp [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < xs.length)]
        rw [hget, ← List.drop_eq_getElem_cons (by omega : i < xs.length), List.take_append_drop]
      rw [h1, h2, hspec.2.1]
      have hp' : (xs1.take (i + 1) ++ xs.drop (i + 1)).Perm ((key :: xs.take i) ++ xs.drop (i + 1)) :=
        hspec.2.2.2.append_right _
      refine hp'.trans ?_
      have hswap : (key :: xs.take i).Perm (xs.take i ++ [key]) :=
        (List.perm_append_singleton key (xs.take i)).symm
      simpa [List.append_assoc] using hswap.append_right (xs.drop (i + 1))
    have hxs1_lt : ∀ x ∈ xs1, x < 2 ^ 17 := fun x hx => hxs_lt x (hperm1.mem_iff.mp hx)
    have ht0_3 : s3.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) := by
      rw [hreg3 t0 (by decide) (by decide)]
      simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t0),
        getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t0), ht0]
    have ht0_add : s3.getReg t0 + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)) := by
      rw [ht0_3, show signExtend12 8#12 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    let s4 := (s3.setReg t0 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)))).setPC (base + 140#64)
    have st34 : Steps image s3 1 1 s4 :=
      (step_addi (fetch_porsCheck_at hcode (off := 34) rfl (decode_addi ..) hpc3)).of_state_eq
        (by rw [ht0_add, hpc3, add_word_const])
    refine ⟨2 + kIn + 1, s4, xs1, by omega,
      Steps.of_eq (Steps.trans (Steps.trans st25 st26) (Steps.trans hIn st34)) (by omega) (by omega),
      rfl, by simp only [s4, getReg_setPC, getReg_setReg_eq (by decide : t0 ≠ .x0)], ?_, ?_,
      ⟨hxs3.1, fun m => by simp only [s4, getMem_setPC, getMem_setReg]; exact hxs3.2 m⟩,
      hperm1, hspec.2.2.1, hxs1_lt, ?_, ?_⟩
    · simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t1)]
      rw [hreg3 t1 (by decide) (by decide)]
      simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t1),
        getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t1), ht1]
    · simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t6)]
      rw [hreg3 t6 (by decide) (by decide)]
      simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t6),
        getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t6), ht6]
    · intro r hr0 hr2 hr3 hr4
      simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
      rw [hreg3 r hr3 hr4]
      simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr3),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr2)]
    · intro wa hal hout
      simp only [s4, getMem_setPC, getMem_setReg]
      rw [hmem3 wa hal hout]
      simp only [s2, getMem_setPC, getMem_setReg]
  induction rem with
  | zero =>
      intro i xs s hi1 hsum hxs_lt hpw hxs hpc ht0 ht1 ht6
      have hi8 : i = 8 := by omega
      obtain ⟨k1, s4, xs1, hk1, h1, hpc4, ht0_4, ht1_4, _, hxs4, hperm1, hpw1, hlt1, hreg4, hmem4⟩ :=
        hstep1 i xs s hi1 (by omega) hxs_lt hpw hxs hpc ht0 ht1 ht6
      let s5 := s4.setPC (base + 144#64)
      have st35 : Steps image s4 1 1 s5 :=
        (step_bne_not_taken (fetch_porsCheck_at hcode (off := 35) rfl (decode_bne _ _ _ (by decide)) hpc4)
          (by rw [ht0_4, ht1_4, hi8])).of_state_eq (by rw [hpc4, add_word_const])
      refine ⟨k1 + 1, s5, xs1, by omega, Steps.trans h1 st35, rfl,
        ⟨hxs4.1, fun m => by simp only [s5, getMem_setPC]; exact hxs4.2 m⟩, hperm1, ?_, hlt1,
        fun r hr0 hr2 hr3 hr4 => by simp only [s5, getReg_setPC]; exact hreg4 r hr0 hr2 hr3 hr4,
        fun wa hal hout => by simp only [s5, getMem_setPC]; exact hmem4 wa hal hout⟩
      have htake9 : xs1.take 9 = xs1 := List.take_of_length_le (by rw [hxs4.1])
      rw [← htake9]; simpa [hi8] using hpw1
  | succ rem' ih =>
      intro i xs s hi1 hsum hxs_lt hpw hxs hpc ht0 ht1 ht6
      have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
      obtain ⟨k1, s4, xs1, hk1, h1, hpc4, ht0_4, ht1_4, ht6_4, hxs4, hperm1, hpw1, hlt1, hreg4, hmem4⟩ :=
        hstep1 i xs s hi1 (by omega) hxs_lt hpw hxs hpc ht0 ht1 ht6
      have hne_end : s4.getReg t0 ≠ s4.getReg t1 := by
        rw [ht0_4, ht1_4]
        exact ofNat64_ne_of_ne (by omega) (by omega) (by omega)
      let s5 := s4.setPC (base + 100#64)
      have st35 : Steps image s4 1 1 s5 :=
        (step_bne_taken (fetch_porsCheck_at hcode (off := 35) rfl (decode_bne _ _ _ (by decide)) hpc4) hne_end).of_state_eq
          (by rw [hpc4, signExtend13_neg40, add_word_sub base 140 40 (by omega)])
      obtain ⟨kRest, sFinal, xsFinal, hkRest, hRest, hpcF, hxsF, hpermF, hpwF, hltF, hregF, hmemF⟩ :=
        ih (i + 1) xs1 s5 (by omega) (by omega) hlt1 hpw1
          ⟨hxs4.1, fun m => by simp only [s5, getMem_setPC]; exact hxs4.2 m⟩ rfl
          (by simpa only [s5, getReg_setPC] using ht0_4)
          (by simpa only [s5, getReg_setPC] using ht1_4)
          (by simpa only [s5, getReg_setPC] using ht6_4)
      refine ⟨(k1 + 1) + kRest, sFinal, xsFinal, by omega,
        Steps.trans (Steps.trans h1 st35) hRest, hpcF, hxsF, hpermF.trans hperm1, hpwF, hltF,
        fun r hr0 hr2 hr3 hr4 => by
          rw [hregF r hr0 hr2 hr3 hr4]; simp only [s5, getReg_setPC]; exact hreg4 r hr0 hr2 hr3 hr4,
        fun wa hal hout => by
          rw [hmemF wa hal hout]; simp only [s5, getMem_setPC]; exact hmem4 wa hal hout⟩

/-- `msbLoop` (`43..45`): adds `Nat.log2 x + 1` to `t2` in `3 * (Nat.log2 x + 1)` steps for `1 ≤ x < 2^17`. -/
private theorem steps_porsCheck_msbLoop {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) :
    ∀ (x sum : Nat) (s : MachineState),
      1 ≤ x → x < 2 ^ 17 → sum + Nat.log2 x < 2 ^ 16 →
      s.pc = base + 172#64 →
      s.getReg t2 = BitVec.ofNat 64 sum →
      s.getReg t3 = BitVec.ofNat 64 x →
      ∃ s', Steps image s (3 * (Nat.log2 x + 1)) (3 * (Nat.log2 x + 1)) s' ∧
        s'.pc = base + 184#64 ∧
        s'.getReg t2 = BitVec.ofNat 64 (sum + Nat.log2 x + 1) ∧
        (∀ r, r ≠ t2 → r ≠ t3 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, s'.getMem wa = s.getMem wa) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      intro sum s hx1 hxlt hsum hpc ht2 ht3
      have st43 := step_addi (fetch_porsCheck_at hcode (off := 43) rfl (decode_addi ..) hpc)
      set s1 := (s.setReg t2 (s.getReg t2 + signExtend12 1#12)).setPC (s.pc + 4#64)
      have hpc44 : s1.pc = base + 176#64 := by simp [s1, hpc, add_word_const]
      have st44 := step_srli (fetch_porsCheck_at hcode (off := 44) rfl (decode_srli ..) hpc44)
      set s2 := (s1.setReg t3 (s1.getReg t3 >>> (1#6).toNat)).setPC (s1.pc + 4#64)
      have hpc45 : s2.pc = base + 180#64 := by simp [s2, hpc44, add_word_const]
      have ht2_2 : s2.getReg t2 = BitVec.ofNat 64 (sum + 1) := by
        simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t2),
          getReg_setReg_eq (by decide : t2 ≠ .x0), ht2, show signExtend12 1#12 = 1#64 by decide]
        rw [← BitVec.ofNat_add]
      have ht3_2 : s2.getReg t3 = BitVec.ofNat 64 (x / 2) := by
        simp only [s2, s1, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0),
          getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t3), ht3]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show (1#6).toNat = 1 by decide,
          Nat.shiftRight_eq_div_pow, Nat.pow_one]
        rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x / 2 < 2 ^ 64)]
      by_cases hx2 : x < 2
      · have hx_eq : x = 1 := by omega
        have hdiv0 : x / 2 = 0 := by omega
        have hlog0 : Nat.log2 x = 0 := by rw [hx_eq]; decide
        have st45 := step_bne_not_taken (fetch_porsCheck_at hcode (off := 45) rfl (decode_bne _ _ _ (by decide)) hpc45)
          (by rw [ht3_2, hdiv0, getReg_zero])
        refine ⟨_, Steps.of_eq (Steps.trans st43 (Steps.trans st44 st45)) (by rw [hlog0]) (by rw [hlog0]),
          ?_, ?_, ?_, ?_⟩
        · simp [hpc45, add_word_const]
        · simpa [hlog0] using ht2_2
        · intro r hr2 hr3
          simp [s2, s1, getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr3)]
        · intro wa; simp [s2, s1]
      · have hdiv_pos : 1 ≤ x / 2 := by omega
        have hdiv_lt : x / 2 < x := by omega
        have hlog : Nat.log2 x = Nat.log2 (x / 2) + 1 := by
          rw [Nat.log2_def]; simp [show 2 ≤ x by omega]
        have hne0 : s2.getReg t3 ≠ s2.getReg zero := by
          rw [ht3_2, getReg_zero]
          exact ofNat64_ne_of_ne (by omega) (by omega) (by omega)
        have st45 := step_bne_taken (fetch_porsCheck_at hcode (off := 45) rfl (decode_bne _ _ _ (by decide)) hpc45) hne0
        set s3 := s2.setPC (s2.pc + signExtend13 (rel13 45 43))
        have hpc3 : s3.pc = base + 172#64 := by
          simp only [s3, pc_setPC', hpc45, signExtend13_neg8]
          rw [BitVec.add_assoc, show (180#64 : Word) + (-8#64) = 172#64 by decide]
        obtain ⟨s', hrest, hpc', ht2', hreg', hmem'⟩ :=
          ih (x / 2) hdiv_lt (sum + 1) s3 hdiv_pos (by omega) (by omega) hpc3
            (by simpa [s3] using ht2_2) (by simpa [s3] using ht3_2)
        refine ⟨s', Steps.of_eq (Steps.trans (Steps.trans st43 (Steps.trans st44 st45)) hrest)
            (by rw [hlog]; omega) (by rw [hlog]; omega), hpc', ?_, ?_, ?_⟩
        · rw [ht2', hlog]; congr 1; omega
        · intro r hr2 hr3
          rw [hreg' r hr2 hr3]
          simp [s3, s2, s1, getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr3)]
        · intro wa; rw [hmem' wa]; simp [s3, s2, s1]

private theorem nat_log2_lt_17 {x : Nat} (hx : x < 2 ^ 17) : Nat.log2 x < 17 := by
  by_cases h0 : x = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mpr hx

private theorem adjMsbSum_drop_step (xs : List Nat) (i : Nat) (hi : i + 1 < xs.length) :
    adjMsbSum (xs.drop i) = msbNat (xs.getD i 0 ^^^ xs.getD (i + 1) 0) + adjMsbSum (xs.drop (i + 1)) := by
  have hd1 : xs.drop i = xs[i]'(by omega) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have hd2 : xs.drop (i + 1) = xs[i + 1]'hi :: xs.drop (i + 2) := List.drop_eq_getElem_cons hi
  rw [hd1, hd2]
  simp only [adjMsbSum]
  have h1 : xs.getD i 0 = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (i + 1) 0 = xs[i + 1]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [h1, h2]

private theorem strictSorted_drop_step (xs : List Nat) (i : Nat) (hi : i + 1 < xs.length) :
    strictSorted (xs.drop i) =
      (decide (xs.getD i 0 < xs.getD (i + 1) 0) && strictSorted (xs.drop (i + 1))) := by
  have hd1 : xs.drop i = xs[i]'(by omega) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have hd2 : xs.drop (i + 1) = xs[i + 1]'hi :: xs.drop (i + 2) := List.drop_eq_getElem_cons hi
  rw [hd1, hd2]
  simp only [strictSorted]
  have h1 : xs.getD i 0 = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (i + 1) 0 = xs[i + 1]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [h1, h2]

/-- Check loop (`39..47`): verifies `strictSorted (xs.drop i)` and adds `(rem + 1) + adjMsbSum (xs.drop i)` to `t2`. -/
private theorem steps_porsCheck_chkLoop {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck) :
    ∀ (rem i sum : Nat) (xs : List Nat) (s : MachineState),
      i + (rem + 1) = 8 →
      sum ≤ 1 + 17 * i →
      (∀ x ∈ xs, x < 2 ^ 17) →
      PorsIdxsAt s xs →
      s.pc = base + 156#64 →
      (s.getReg ra).toNat % 2 = 0 →
      s.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) →
      s.getReg t1 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 64) →
      s.getReg t2 = BitVec.ofNat 64 sum →
      (strictSorted (xs.drop i) = false →
        ∃ k s', k ≤ 57 * (rem + 1) + 5 ∧ Steps image s k k s' ∧
          s'.pc = s.getReg ra ∧ s'.getReg a0 = 0#64 ∧
          (∀ r, r ≠ a0 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
          (∀ wa : Word, s'.getMem wa = s.getMem wa)) ∧
      (strictSorted (xs.drop i) = true →
        ∃ k s', k ≤ 57 * (rem + 1) ∧ Steps image s k k s' ∧
          s'.pc = base + 192#64 ∧
          s'.getReg t2 = BitVec.ofNat 64 (sum + (rem + 1) + adjMsbSum (xs.drop i)) ∧
          (∀ r, r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
          (∀ wa : Word, s'.getMem wa = s.getMem wa)) := by
  intro rem
  have h0 : ADDR_PORS_IDXS = 0x2420 := rfl
  have hstep1 : ∀ (i sum : Nat) (xs : List Nat) (s : MachineState),
      i < 8 → sum ≤ 1 + 17 * i → (∀ x ∈ xs, x < 2 ^ 17) → PorsIdxsAt s xs →
      s.pc = base + 156#64 → (s.getReg ra).toNat % 2 = 0 →
      s.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) →
      s.getReg t1 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 64) →
      s.getReg t2 = BitVec.ofNat 64 sum →
      (¬ xs.getD i 0 < xs.getD (i + 1) 0 →
        ∃ k s', k ≤ 5 ∧ Steps image s k k s' ∧
          s'.pc = s.getReg ra ∧ s'.getReg a0 = 0#64 ∧
          (∀ r, r ≠ a0 → r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
          (∀ wa : Word, s'.getMem wa = s.getMem wa)) ∧
      (xs.getD i 0 < xs.getD (i + 1) 0 →
        ∃ k s6, k ≤ 56 ∧ Steps image s k k s6 ∧
          s6.pc = base + 188#64 ∧
          s6.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)) ∧
          s6.getReg t1 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 64) ∧
          s6.getReg t2 = BitVec.ofNat 64 (sum + Nat.log2 (xs.getD i 0 ^^^ xs.getD (i + 1) 0) + 1) ∧
          (∀ r, r ≠ t0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s6.getReg r = s.getReg r) ∧
          (∀ wa : Word, s6.getMem wa = s.getMem wa)) := by
    intro i sum xs s hi8 hsum_le hxs_lt hxs hpc hra ht0 ht1 ht2
    have hlen := hxs.1
    set a := xs.getD i 0
    set b := xs.getD (i + 1) 0
    have ha_lt : a < 2 ^ 17 := by
      rw [show a = xs.getD i 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hxs_lt _ (List.getElem_mem _)
    have hb_lt : b < 2 ^ 17 := by
      rw [show b = xs.getD (i + 1) 0 from rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hxs_lt _ (List.getElem_mem _)
    have hm0 : s.getMem (s.getReg t0 + signExtend12 0#12) = BitVec.ofNat 64 a := by
      rw [ht0, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact hxs.2 ⟨i, by omega⟩
    let s1 := (s.setReg t3 (BitVec.ofNat 64 a)).setPC (base + 160#64)
    have st39 : Steps image s 1 1 s1 :=
      (Asm.step_ld (fetch_porsCheck_at hcode (off := 39) rfl (decode_ld ..) hpc)
        (by simp only [ht0, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
            exact porsIdxs_addr i (by omega))).of_state_eq
        (by rw [hm0, hpc, add_word_const])
    have haddr1 : s1.getReg t0 + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)) := by
      simp only [s1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t0), ht0,
        show signExtend12 8#12 = BitVec.ofNat 64 8 by decide]
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hm1 : s1.getMem (s1.getReg t0 + signExtend12 8#12) = BitVec.ofNat 64 b := by
      rw [haddr1]; simp only [s1, getMem_setPC, getMem_setReg]; exact hxs.2 ⟨i + 1, by omega⟩
    let s2 := ((s.setReg t3 (BitVec.ofNat 64 a)).setReg t4 (BitVec.ofNat 64 b)).setPC (base + 164#64)
    have st40 : Steps image s1 1 1 s2 :=
      (Asm.step_ld (fetch_porsCheck_at hcode (off := 40) rfl (decode_ld ..) (s := s1) rfl)
        (by rw [haddr1]; exact porsIdxs_addr (i + 1) (by omega))).of_state_eq
        (by rw [hm1]; simp only [s1, s2, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have ht3_2 : s2.getReg t3 = BitVec.ofNat 64 a := by
      simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3),
        getReg_setReg_eq (by decide : t3 ≠ .x0)]
    have ht4_2 : s2.getReg t4 = BitVec.ofNat 64 b := by
      simp only [s2, getReg_setPC, getReg_setReg_eq (by decide : t4 ≠ .x0)]
    constructor
    · intro hnab
      let s3 := ((s.setReg t3 (BitVec.ofNat 64 a)).setReg t4 (BitVec.ofNat 64 b)).setPC (base + 200#64)
      have st41 : Steps image s2 1 1 s3 :=
        (step_bgeu_taken_nat (fetch_porsCheck_at hcode (off := 41) rfl (decode_bgeu _ _ _ (by decide)) (s := s2) rfl)
          (by rw [ht3_2, ht4_2]; simp only [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; omega)).of_state_eq
          (by simp only [s2, s3, pc_setPC', setPC_setPC, show signExtend13 (rel13 41 50) = 36#64 by decide, add_word_const])
      have hra3 : s3.getReg ra = s.getReg ra := by
        simp only [s3, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ ra),
          getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ ra)]
      have stFail := steps_porsCheck_fail hcode s3 rfl (by rw [hra3]; exact hra)
      refine ⟨5, _, by omega, Steps.trans (Steps.trans st39 (Steps.trans st40 st41)) stFail,
        by simp only [pc_setPC', hra3],
        by simp only [getReg_setPC, getReg_setReg_eq (by decide : a0 ≠ .x0)], ?_, ?_⟩
      · intro r hra0 _ _ hr3 hr4
        simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hra0), s3,
          getReg_setReg_ne _ _ _ _ (Ne.symm hr4), getReg_setReg_ne _ _ _ _ (Ne.symm hr3)]
      · intro wa; simp only [getMem_setPC, getMem_setReg, s3]
    · intro hab
      let s3 := ((s.setReg t3 (BitVec.ofNat 64 a)).setReg t4 (BitVec.ofNat 64 b)).setPC (base + 168#64)
      have st41 : Steps image s2 1 1 s3 :=
        (step_bgeu_not_taken_nat (fetch_porsCheck_at hcode (off := 41) rfl (decode_bgeu _ _ _ (by decide)) (s := s2) rfl)
          (by rw [ht3_2, ht4_2]; simp only [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; omega)).of_state_eq
          (by simp only [s2, s3, pc_setPC', setPC_setPC, add_word_const])
      have hxor_pos : 1 ≤ a ^^^ b := by
        by_contra h0'; have hx0 : a ^^^ b = 0 := by omega
        have heq : a = b := by
          have h1 : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) hx0
          simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
          exact h1
        omega
      have hxor_lt : a ^^^ b < 2 ^ 17 := Nat.xor_lt_two_pow ha_lt hb_lt
      have hlog_le : Nat.log2 (a ^^^ b) < 17 := nat_log2_lt_17 hxor_lt
      have hxor_bv : BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_xor, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a ^^^ b < 2 ^ 64)]
      let s4 := (((s.setReg t3 (BitVec.ofNat 64 a)).setReg t4 (BitVec.ofNat 64 b)).setReg t3 (BitVec.ofNat 64 (a ^^^ b))).setPC (base + 172#64)
      have st42 : Steps image s3 1 1 s4 :=
        (step_xor (fetch_porsCheck_at hcode (off := 42) rfl (decode_xor ..) (s := s3) rfl)).of_state_eq
          (by simp only [s3, s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3),
                getReg_setReg_eq (by decide : t3 ≠ .x0), getReg_setReg_eq (by decide : t4 ≠ .x0),
                hxor_bv, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      obtain ⟨s5, hMsb, hpc5, ht2_5, hreg5, hmem5⟩ :=
        steps_porsCheck_msbLoop hcode (a ^^^ b) sum s4 hxor_pos hxor_lt (by omega) rfl
          (by simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t2),
                getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t2), ht2])
          (by simp only [s4, getReg_setPC, getReg_setReg_eq (by decide : t3 ≠ .x0)])
      have ht0_5 : s5.getReg t0 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * i) := by
        rw [hreg5 t0 (by decide) (by decide)]
        simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t0),
          getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t0), ht0]
      have ht0_add : s5.getReg t0 + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)) := by
        rw [ht0_5, show signExtend12 8#12 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      let s6 := (s5.setReg t0 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (i + 1)))).setPC (base + 188#64)
      have st46 : Steps image s5 1 1 s6 :=
        (step_addi (fetch_porsCheck_at hcode (off := 46) rfl (decode_addi ..) hpc5)).of_state_eq
          (by rw [ht0_add, hpc5, add_word_const])
      refine ⟨4 + 3 * (Nat.log2 (a ^^^ b) + 1) + 1, s6, by omega,
        Steps.of_eq (Steps.trans (Steps.trans st39 (Steps.trans st40 (Steps.trans st41 st42))) (Steps.trans hMsb st46))
          (by omega) (by omega),
        rfl,
        by simp only [s6, getReg_setPC, getReg_setReg_eq (by decide : t0 ≠ .x0)],
        ?_,
        by simp only [s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t2), ht2_5],
        ?_, ?_⟩
      · simp only [s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t1)]
        rw [hreg5 t1 (by decide) (by decide)]
        simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t1),
          getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t1), ht1]
      · intro r hr0 hr2 hr3 hr4
        simp only [s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
        rw [hreg5 r hr2 hr3]
        simp only [s4, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr3),
          getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
      · intro wa; simp only [s6, getMem_setPC, getMem_setReg]; rw [hmem5 wa]
        simp only [s4, getMem_setPC, getMem_setReg]
  induction rem with
  | zero =>
      intro i sum xs s hsum hsum_le hxs_lt hxs hpc hra ht0 ht1 ht2
      have hi7 : i = 7 := by omega
      have hlen := hxs.1
      have hss_step := strictSorted_drop_step xs i (by omega)
      have h1 := hstep1 i sum xs s (by omega) hsum_le hxs_lt hxs hpc hra ht0 ht1 ht2
      by_cases hab : xs.getD i 0 < xs.getD (i + 1) 0
      · have hd8 : xs.drop 8 = [xs[8]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        have hss_true : strictSorted (xs.drop i) = true := by
          rw [hss_step, decide_eq_true hab, Bool.true_and, hi7, hd8]; rfl
        have hadj_eq : adjMsbSum (xs.drop i) = msbNat (xs.getD i 0 ^^^ xs.getD (i + 1) 0) := by
          rw [adjMsbSum_drop_step xs i (by omega), hi7, hd8]; simp [adjMsbSum]
        obtain ⟨k1, s6, hk1, hst1, hpc6, ht0_6, ht1_6, ht2_6, hreg6, hmem6⟩ := h1.2 hab
        let s7 := s6.setPC (base + 192#64)
        have st47 : Steps image s6 1 1 s7 :=
          (step_bne_not_taken (fetch_porsCheck_at hcode (off := 47) rfl (decode_bne _ _ _ (by decide)) hpc6)
            (by rw [ht0_6, ht1_6, hi7])).of_state_eq (by rw [hpc6, add_word_const])
        refine ⟨(fun h => by rw [hss_true] at h; cases h), fun _ => ?_⟩
        refine ⟨k1 + 1, s7, by omega, Steps.trans hst1 st47, rfl, ?_,
          fun r hr0 hr2 hr3 hr4 => by simp only [s7, getReg_setPC]; exact hreg6 r hr0 hr2 hr3 hr4,
          fun wa => by simp only [s7, getMem_setPC]; exact hmem6 wa⟩
        simp only [s7, getReg_setPC, ht2_6, hadj_eq, msbNat]; congr 1; omega
      · have hss_false : strictSorted (xs.drop i) = false := by
          rw [hss_step, decide_eq_false hab, Bool.false_and]
        obtain ⟨k1, s', hk1, hst1, hpc', ha0', hreg', hmem'⟩ := h1.1 hab
        exact ⟨fun _ => ⟨k1, s', by omega, hst1, hpc', ha0', hreg', hmem'⟩,
          fun h => by rw [hss_false] at h; cases h⟩
  | succ rem' ih =>
      intro i sum xs s hsum hsum_le hxs_lt hxs hpc hra ht0 ht1 ht2
      have hlen := hxs.1
      have hss_step := strictSorted_drop_step xs i (by omega)
      have h1 := hstep1 i sum xs s (by omega) hsum_le hxs_lt hxs hpc hra ht0 ht1 ht2
      by_cases hab : xs.getD i 0 < xs.getD (i + 1) 0
      · have hss_eq : strictSorted (xs.drop i) = strictSorted (xs.drop (i + 1)) := by
          rw [hss_step, decide_eq_true hab, Bool.true_and]
        obtain ⟨k1, s6, hk1, hst1, hpc6, ht0_6, ht1_6, ht2_6, hreg6, hmem6⟩ := h1.2 hab
        have hne_end : s6.getReg t0 ≠ s6.getReg t1 := by
          rw [ht0_6, ht1_6]
          exact ofNat64_ne_of_ne (by omega) (by omega) (by omega)
        let s7 := s6.setPC (base + 156#64)
        have st47 : Steps image s6 1 1 s7 :=
          (step_bne_taken (fetch_porsCheck_at hcode (off := 47) rfl (decode_bne _ _ _ (by decide)) hpc6) hne_end).of_state_eq
            (by rw [hpc6, signExtend13_neg32, add_word_sub base 188 32 (by omega)])
        have hra7 : s7.getReg ra = s.getReg ra := by
          simp only [s7, getReg_setPC]; exact hreg6 ra (by decide) (by decide) (by decide) (by decide)
        have ha_lt : xs.getD i 0 < 2 ^ 17 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hxs_lt _ (List.getElem_mem _)
        have hb_lt : xs.getD (i + 1) 0 < 2 ^ 17 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hxs_lt _ (List.getElem_mem _)
        have hlog_le : Nat.log2 (xs.getD i 0 ^^^ xs.getD (i + 1) 0) < 17 :=
          nat_log2_lt_17 (Nat.xor_lt_two_pow ha_lt hb_lt)
        have hih := ih (i + 1) (sum + Nat.log2 (xs.getD i 0 ^^^ xs.getD (i + 1) 0) + 1) xs s7
          (by omega) (by omega) hxs_lt
          ⟨hxs.1, fun m => by simp only [s7, getMem_setPC]; rw [hmem6]; exact hxs.2 m⟩ rfl
          (by rw [hra7]; exact hra)
          (by simpa only [s7, getReg_setPC] using ht0_6)
          (by simpa only [s7, getReg_setPC] using ht1_6)
          (by simpa only [s7, getReg_setPC] using ht2_6)
        constructor
        · intro hf
          rw [hss_eq] at hf
          obtain ⟨k', s', hk', hRest, hpc', ha0', hreg', hmem'⟩ := hih.1 hf
          refine ⟨(k1 + 1) + k', s', by omega, Steps.trans (Steps.trans hst1 st47) hRest,
            hpc'.trans hra7, ha0',
            fun r hra0 hr0 hr2 hr3 hr4 => by
              rw [hreg' r hra0 hr0 hr2 hr3 hr4]; simp only [s7, getReg_setPC]; exact hreg6 r hr0 hr2 hr3 hr4,
            fun wa => by rw [hmem' wa]; simp only [s7, getMem_setPC]; exact hmem6 wa⟩
        · intro ht
          rw [hss_eq] at ht
          obtain ⟨k', s', hk', hRest, hpc', ht2', hreg', hmem'⟩ := hih.2 ht
          refine ⟨(k1 + 1) + k', s', by omega, Steps.trans (Steps.trans hst1 st47) hRest, hpc', ?_,
            fun r hr0 hr2 hr3 hr4 => by
              rw [hreg' r hr0 hr2 hr3 hr4]; simp only [s7, getReg_setPC]; exact hreg6 r hr0 hr2 hr3 hr4,
            fun wa => by rw [hmem' wa]; simp only [s7, getMem_setPC]; exact hmem6 wa⟩
          rw [ht2', adjMsbSum_drop_step xs i (by omega)]; simp only [msbNat]; congr 1; omega
      · have hss_false : strictSorted (xs.drop i) = false := by
          rw [hss_step, decide_eq_false hab, Bool.false_and]
        obtain ⟨k1, s', hk1, hst1, hpc', ha0', hreg', hmem'⟩ := h1.1 hab
        exact ⟨fun _ => ⟨k1, s', by omega, hst1, hpc', ha0', hreg', hmem'⟩,
          fun h => by rw [hss_false] at h; cases h⟩

/-! ### 4. Top-level `procPorsCheck_spec` -/

/-- Exact specification of `procPorsCheck` (`54` insns, `≤ 980` cycles):
checks `powGood d` on `HASH_OUT` (`0x2180..0x219F`), returning `a0 = 1` (with `porsSorted (hmsgForsIdx d)`
in `PORS_IDXS` at `0x2420..0x2467`) if `powGood d = true`, else `a0 = 0`. -/
theorem procPorsCheck_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procPorsCheck)
    (s : MachineState) (d : BitVec 256)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hd : Words32At s (BitVec.ofNat 64 ADDR_HASH_OUT) d) :
    ∃ k s', k ≤ 980 ∧ Steps image s k k s' ∧
      s'.pc = s.getReg ra ∧
      s'.getReg a0 = (if powGood d then 1#64 else 0#64) ∧
      (powGood d = true → PorsIdxsAt s' (porsSorted (hmsgForsIdx d))) ∧
      (∀ r, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
        s'.getReg r = s.getReg r) ∧
      (∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ wa.toNat) →
        s'.getMem wa = s.getMem wa) := by
  have hS : SCRATCH_BASE = 0x2000 := rfl
  have hHO : ADDR_HASH_OUT = 0x2180 := rfl
  have hPI : ADDR_PORS_IDXS = 0x2420 := rfl
  -- Part 1 (`0..3`): PoW check `powVal d < 78`
  have st0 := Asm.step_ld (fetch_porsCheck_at hcode (off := 0) rfl (decode_ld ..) (by simpa using hpc))
    (by rw [hgp, hS, show signExtend12 0x180#12 = 0x180#64 by decide]; decide)
  set s1 := (s.setReg t0 (s.getMem (s.getReg gp + signExtend12 0x180#12))).setPC (s.pc + 4#64)
  have hpc1 : s1.pc = base + 4#64 := by simp [s1, hpc]
  have st1 := step_srli (fetch_porsCheck_at hcode (off := 1) rfl (decode_srli ..) hpc1)
  set s2 := (s1.setReg t0 (s1.getReg t0 >>> (56#6).toNat)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = base + 8#64 := by simp [s2, hpc1, add_word_const]
  have st2 := step_addi (fetch_porsCheck_at hcode (off := 2) rfl (decode_addi ..) hpc2)
  set s3 := (s2.setReg t1 (s2.getReg zero + signExtend12 78#12)).setPC (s2.pc + 4#64)
  have hpc3 : s3.pc = base + 12#64 := by simp [s3, hpc2, add_word_const]
  have ht0_3 : (s3.getReg t0).toNat = (powVal d).toNat := by
    have hm0 : s.getMem (s.getReg gp + signExtend12 0x180#12) = d.extractLsb' 0 64 := by
      have ha : s.getReg gp + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by
        rw [hgp, hS, hHO, show signExtend12 0x180#12 = 0x180#64 by decide]; rfl
      rw [ha]; exact hd.1
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t0),
      getReg_setReg_eq (by decide : t0 ≠ .x0), hm0, show (56#6).toNat = 56 by decide]
    exact powVal_eq_ushiftRight56 d
  have ht1_3 : (s3.getReg t1).toNat = 78 := by
    simp only [s3, getReg_setPC, getReg_setReg_eq (by decide : t1 ≠ .x0), getReg_zero,
      show signExtend12 78#12 = 78#64 by decide, BitVec.zero_add]; decide
  have hpre3 : Steps image s 3 3 s3 := Steps.trans st0 (Steps.trans st1 st2)
  by_cases hpow : (powVal d).toNat < 78
  · -- PoW passed: continue to Part 2 (`4..21`)
    have st3 := step_bgeu_not_taken_nat (fetch_porsCheck_at hcode (off := 3) rfl (decode_bgeu _ _ _ (by decide)) hpc3)
      (by omega)
    set s4 := s3.setPC (s3.pc + 4#64)
    have hpc4 : s4.pc = base + 16#64 := by simp [s4, hpc3, add_word_const]
    have hgp4 : s4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      simp only [s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ gp),
        getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ gp), hgp]
    -- Setup extract loop (`4..6`)
    let s5 := (s4.setReg t3 (BitVec.ofNat 64 (ADDR_HASH_OUT + 8))).setPC (base + 20#64)
    have st4 : Steps image s4 1 1 s5 :=
      (step_addi (fetch_porsCheck_at hcode (off := 4) rfl (decode_addi ..) hpc4)).of_state_eq
        (by rw [hgp4, hpc4, add_word_const]; simp only [s5, hS, hHO, show signExtend12 0x188#12 = 0x188#64 by decide]; rfl)
    let s6 := (s5.setReg t4 (BitVec.ofNat 64 (ADDR_HASH_OUT + 32))).setPC (base + 24#64)
    have st5 : Steps image s5 1 1 s6 :=
      (step_addi (fetch_porsCheck_at hcode (off := 5) rfl (decode_addi ..) (s := s5) rfl)).of_state_eq
        (by simp only [s5, s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp), hgp4,
              hS, hHO, show signExtend12 0x1A0#12 = 0x1A0#64 by decide, pc_setPC', add_word_const]; rfl)
    let s7 := (s6.setReg t5 (BitVec.ofNat 64 ADDR_PORS_IDXS)).setPC (base + 28#64)
    have st6 : Steps image s6 1 1 s7 :=
      (step_addi (fetch_porsCheck_at hcode (off := 6) rfl (decode_addi ..) (s := s6) rfl)).of_state_eq
        (by simp only [s6, s5, s7, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ gp),
              getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp), hgp4,
              hS, hPI, show signExtend12 0x420#12 = 0x420#64 by decide, pc_setPC', add_word_const]; rfl)
    -- One extract iteration helper (`7..21` for word `wIdx ∈ {0, 1, 2}`)
    have hextract_step : ∀ (wIdx : Nat) (hw : wIdx < 3) (st : MachineState),
        st.pc = base + 28#64 →
        st.getReg t3 = BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 1)) →
        st.getReg t4 = BitVec.ofNat 64 (ADDR_HASH_OUT + 32) →
        st.getReg t5 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * wIdx) →
        st.getMem (BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 1))) = d.extractLsb' (64 * (wIdx + 1)) 64 →
        ∃ st', Steps image st 15 15 st' ∧
          st'.pc = (if wIdx = 2 then base + 88#64 else base + 28#64) ∧
          st'.getReg t3 = BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 2)) ∧
          st'.getReg t4 = BitVec.ofNat 64 (ADDR_HASH_OUT + 32) ∧
          st'.getReg t5 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * (wIdx + 1)) ∧
          (∀ j (hj : j < 3), st'.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + j))) =
            BitVec.ofNat 64 (hmsgForsIdx d ⟨3 * wIdx + j, by omega⟩).toNat) ∧
          (∀ r, r ≠ t0 → r ≠ t1 → r ≠ t3 → r ≠ t5 → st'.getReg r = st.getReg r) ∧
          (∀ wa : Word,
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx)) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + 1)) →
            wa ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + 2)) →
            st'.getMem wa = st.getMem wa) := by
      intro wIdx hw st hpct ht3t ht4t ht5t hmemw
      have hal_src : accessValid (st.getReg t3 + signExtend12 0#12) 8 = true := by
        rw [ht3t, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
        have hM : MEMORY_BYTES = 2 ^ 24 := rfl
        have hlt_s : 0x2180 + 8 * (wIdx + 1) < 2 ^ 64 := by omega
        apply accessValid8_of_aligned
        · rw [hHO, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_s]; omega
        · rw [hHO, hM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_s]; omega
      have hal_d0 := porsIdxs_addr (3 * wIdx) (by omega)
      have hal_d1 := porsIdxs_addr (3 * wIdx + 1) (by omega)
      have hal_d2 := porsIdxs_addr (3 * wIdx + 2) (by omega)
      have hd0_eq : BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * wIdx) + signExtend12 0#12 =
          BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx)) := by
        rw [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact congrArg (BitVec.ofNat 64) (by omega)
      have hd1_eq : BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * wIdx) + signExtend12 8#12 =
          BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + 1)) := by
        rw [show signExtend12 8#12 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have hd2_eq : BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * wIdx) + signExtend12 16#12 =
          BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + 2)) := by
        rw [show signExtend12 16#12 = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      set w := d.extractLsb' (64 * (wIdx + 1)) 64
      have hw_read : st.getMem (st.getReg t3 + signExtend12 0#12) = w := by
        rw [ht3t, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]; exact hmemw
      set d0 := BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx))
      set d1 := BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + 1))
      set d2 := BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + 2))
      set v0 := BitVec.ofNat 64 (hmsgForsIdx d ⟨3 * wIdx, by omega⟩).toNat
      set v1 := BitVec.ofNat 64 (hmsgForsIdx d ⟨3 * wIdx + 1, by omega⟩).toNat
      set v2 := BitVec.ofNat 64 (hmsgForsIdx d ⟨3 * wIdx + 2, by omega⟩).toNat
      have hv0 : ((w <<< 47) >>> 47) = v0 := by
        have hs := slice17_eq w 0 (by omega)
        simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at hs
        rw [hs, extract17_of_word d wIdx hw 0 (by omega)]
        rfl
      have hv1 : (((w >>> 17) <<< 47) >>> 47) = v1 := by
        have hs := slice17_eq w 1 (by omega)
        simp only [Nat.mul_one] at hs
        rw [hs, extract17_of_word d wIdx hw 1 (by omega)]
      have hshift34 : (w >>> 17) >>> 17 = w >>> 34 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and]; congr 1; omega
      have hv2 : ((((w >>> 17) >>> 17) <<< 47) >>> 47) = v2 := by
        rw [hshift34]
        have hs := slice17_eq w 2 (by omega)
        rw [show 17 * 2 = 34 by decide] at hs
        rw [hs, extract17_of_word d wIdx hw 2 (by omega)]
      -- Chunk 1 (`7..10`): load `w` into `t0`, extract `v0` into `t1`, store `v0` at `d0`
      let c7 := (st.setReg t0 w).setPC (base + 32#64)
      have e7 : Steps image st 1 1 c7 :=
        (Asm.step_ld (fetch_porsCheck_at hcode (off := 7) rfl (decode_ld ..) hpct) hal_src).of_state_eq
          (by rw [hw_read, hpct, add_word_const])
      let c8 := ((st.setReg t0 w).setReg t1 (w <<< 47)).setPC (base + 36#64)
      have e8 : Steps image c7 1 1 c8 :=
        (step_slli (fetch_porsCheck_at hcode (off := 8) rfl (decode_slli ..) (s := c7) rfl)).of_state_eq
          (by simp only [c7, c8, getReg_setPC, getReg_setReg_eq (by decide : t0 ≠ .x0), show (47#6).toNat = 47 by decide,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let c9 := (((st.setReg t0 w).setReg t1 (w <<< 47)).setReg t1 v0).setPC (base + 40#64)
      have e9 : Steps image c8 1 1 c9 :=
        (step_srli (fetch_porsCheck_at hcode (off := 9) rfl (decode_srli ..) (s := c8) rfl)).of_state_eq
          (by simp only [c8, c9, getReg_setPC, getReg_setReg_eq (by decide : t1 ≠ .x0), show (47#6).toNat = 47 by decide,
                hv0, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let st10 := ((((st.setReg t0 w).setReg t1 (w <<< 47)).setReg t1 v0).setMem d0 v0).setPC (base + 44#64)
      have e10 : Steps image c9 1 1 st10 :=
        (Asm.step_sd (fetch_porsCheck_at hcode (off := 10) rfl (decode_sd ..) (s := c9) rfl)
          (by simp only [c9, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), ht5t, hd0_eq]; exact hal_d0)).of_state_eq
          (by simp only [c9, st10, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), getReg_setReg_eq (by decide : t1 ≠ .x0),
                ht5t, hd0_eq, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      -- Chunk 2 (`11..14`): shift `t0` by 17, extract `v1` into `t1`, store `v1` at `d1`
      let c11 := (st10.setReg t0 (w >>> 17)).setPC (base + 48#64)
      have e11 : Steps image st10 1 1 c11 :=
        (step_srli (fetch_porsCheck_at hcode (off := 11) rfl (decode_srli ..) (s := st10) rfl)).of_state_eq
          (by simp only [c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t0), getReg_setReg_eq (by decide : t0 ≠ .x0),
                show (17#6).toNat = 17 by decide, pc_setPC', setPC_setPC, add_word_const])
      let c12 := (c11.setReg t1 ((w >>> 17) <<< 47)).setPC (base + 52#64)
      have e12 : Steps image c11 1 1 c12 :=
        (step_slli (fetch_porsCheck_at hcode (off := 12) rfl (decode_slli ..) (s := c11) rfl)).of_state_eq
          (by simp only [c12, c11, getReg_setPC, getReg_setReg_eq (by decide : t0 ≠ .x0),
                show (47#6).toNat = 47 by decide, pc_setPC', setPC_setPC, add_word_const])
      let c13 := (c12.setReg t1 v1).setPC (base + 56#64)
      have e13 : Steps image c12 1 1 c13 :=
        (step_srli (fetch_porsCheck_at hcode (off := 13) rfl (decode_srli ..) (s := c12) rfl)).of_state_eq
          (by simp only [c13, c12, getReg_setPC, getReg_setReg_eq (by decide : t1 ≠ .x0),
                show (47#6).toNat = 47 by decide, hv1, pc_setPC', setPC_setPC, add_word_const])
      let st14a := (c13.setMem d1 v1).setPC (base + 60#64)
      have e14 : Steps image c13 1 1 st14a :=
        (Asm.step_sd (fetch_porsCheck_at hcode (off := 14) rfl (decode_sd ..) (s := c13) rfl)
          (by simp only [c13, c12, c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), ht5t, hd1_eq]; exact hal_d1)).of_state_eq
          (by simp only [st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), getReg_setReg_eq (by decide : t1 ≠ .x0),
                ht5t, hd1_eq, pc_setPC', setPC_setPC, add_word_const])
      -- Chunk 3 (`15..18`): shift `t0` by 17, extract `v2` into `t1`, store `v2` at `d2`
      let c15 := (st14a.setReg t0 ((w >>> 17) >>> 17)).setPC (base + 64#64)
      have e15 : Steps image st14a 1 1 c15 :=
        (step_srli (fetch_porsCheck_at hcode (off := 15) rfl (decode_srli ..) (s := st14a) rfl)).of_state_eq
          (by simp only [c15, st14a, c13, c12, c11, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t0), getReg_setReg_eq (by decide : t0 ≠ .x0),
                show (17#6).toNat = 17 by decide, pc_setPC', setPC_setPC, add_word_const])
      let c16 := (c15.setReg t1 (((w >>> 17) >>> 17) <<< 47)).setPC (base + 68#64)
      have e16 : Steps image c15 1 1 c16 :=
        (step_slli (fetch_porsCheck_at hcode (off := 16) rfl (decode_slli ..) (s := c15) rfl)).of_state_eq
          (by simp only [c16, c15, getReg_setPC, getReg_setReg_eq (by decide : t0 ≠ .x0),
                show (47#6).toNat = 47 by decide, pc_setPC', setPC_setPC, add_word_const])
      let c17 := (c16.setReg t1 v2).setPC (base + 72#64)
      have e17 : Steps image c16 1 1 c17 :=
        (step_srli (fetch_porsCheck_at hcode (off := 17) rfl (decode_srli ..) (s := c16) rfl)).of_state_eq
          (by simp only [c17, c16, getReg_setPC, getReg_setReg_eq (by decide : t1 ≠ .x0),
                show (47#6).toNat = 47 by decide, hv2, pc_setPC', setPC_setPC, add_word_const])
      let st18 := (c17.setMem d2 v2).setPC (base + 76#64)
      have e18 : Steps image c17 1 1 st18 :=
        (Asm.step_sd (fetch_porsCheck_at hcode (off := 18) rfl (decode_sd ..) (s := c17) rfl)
          (by simp only [c17, c16, c15, st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), ht5t, hd2_eq]; exact hal_d2)).of_state_eq
          (by simp only [st18, c17, c16, c15, st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), getReg_setReg_eq (by decide : t1 ≠ .x0),
                ht5t, hd2_eq, pc_setPC', setPC_setPC, add_word_const])
      -- Chunk 4 (`19..20`): advance `t3 += 8`, `t5 += 24`
      let c19 := (st18.setReg t3 (BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 2)))).setPC (base + 80#64)
      have ht3_add : BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 1)) + signExtend12 8#12 =
          BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 2)) := by
        rw [show signExtend12 8#12 = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have e19 : Steps image st18 1 1 c19 :=
        (step_addi (fetch_porsCheck_at hcode (off := 19) rfl (decode_addi ..) (s := st18) rfl)).of_state_eq
          (by simp only [c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t3),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t3), ht3t, ht3_add,
                pc_setPC', add_word_const])
      let st14 := (c19.setReg t5 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * (wIdx + 1)))).setPC (base + 84#64)
      have ht5_add : BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * wIdx) + signExtend12 24#12 =
          BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * (wIdx + 1)) := by
        rw [show signExtend12 24#12 = BitVec.ofNat 64 24 by decide, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have e20 : Steps image c19 1 1 st14 :=
        (step_addi (fetch_porsCheck_at hcode (off := 20) rfl (decode_addi ..) (s := c19) rfl)).of_state_eq
          (by simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t5),
                getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t5), ht5t, ht5_add,
                pc_setPC', setPC_setPC, add_word_const])
      have h14 : Steps image st 14 14 st14 :=
        Steps.trans e7 (Steps.trans e8 (Steps.trans e9 (Steps.trans e10
          (Steps.trans e11 (Steps.trans e12 (Steps.trans e13 (Steps.trans e14
            (Steps.trans e15 (Steps.trans e16 (Steps.trans e17 (Steps.trans e18
              (Steps.trans e19 e20))))))))))))
      have hpc21 : st14.pc = base + 84#64 := rfl
      have ht3_14 : st14.getReg t3 = BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * (wIdx + 2)) := by
        simp only [st14, c19, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t3),
          getReg_setReg_eq (by decide : t3 ≠ .x0)]
      have ht4_14 : st14.getReg t4 = BitVec.ofNat 64 (ADDR_HASH_OUT + 32) := by
        simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
          getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t4), getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ t4),
          getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t4), getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ t4), ht4t]
      have ht5_14 : st14.getReg t5 = BitVec.ofNat 64 (ADDR_PORS_IDXS + 24 * (wIdx + 1)) := by
        simp only [st14, getReg_setPC, getReg_setReg_eq (by decide : t5 ≠ .x0)]
      have hne01 : d0 ≠ d1 := ofNat64_ne_of_ne (by omega) (by omega) (by omega)
      have hne02 : d0 ≠ d2 := ofNat64_ne_of_ne (by omega) (by omega) (by omega)
      have hne12 : d1 ≠ d2 := ofNat64_ne_of_ne (by omega) (by omega) (by omega)
      have hmem14_vals : ∀ j (hj : j < 3), st14.getMem (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * (3 * wIdx + j))) =
          BitVec.ofNat 64 (hmsgForsIdx d ⟨3 * wIdx + j, by omega⟩).toNat := by
        intro j hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getMem_setPC, getMem_setReg,
            Nat.add_zero]
          change (((st.setReg t0 w).setReg t1 (w <<< 47)).setReg t1 v0 |>.setMem d0 v0 |>.setMem d1 v1 |>.setMem d2 v2).getMem d0 = v0
          rw [getMem_setMem_ne hne02, getMem_setMem_ne hne01, getMem_setMem_eq]
        · simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getMem_setPC, getMem_setReg]
          change (((st.setReg t0 w).setReg t1 (w <<< 47)).setReg t1 v0 |>.setMem d0 v0 |>.setMem d1 v1 |>.setMem d2 v2).getMem d1 = v1
          rw [getMem_setMem_ne hne12, getMem_setMem_eq]
        · simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getMem_setPC, getMem_setReg]
          change (((st.setReg t0 w).setReg t1 (w <<< 47)).setReg t1 v0 |>.setMem d0 v0 |>.setMem d1 v1 |>.setMem d2 v2).getMem d2 = v2
          rw [getMem_setMem_eq]
      have hmem14_frame : ∀ wa : Word, wa ≠ d0 → wa ≠ d1 → wa ≠ d2 → st14.getMem wa = st.getMem wa := by
        intro wa h0' h1' h2'
        simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getMem_setPC, getMem_setReg,
          getMem_setMem_ne h2', getMem_setMem_ne h1', getMem_setMem_ne h0']
      have hreg14_frame : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t3 → r ≠ t5 → st14.getReg r = st.getReg r := by
        intro r hr0 hr1 hr3 hr5
        simp only [st14, c19, st18, c17, c16, c15, st14a, c13, c12, c11, st10, getReg_setPC, getReg_setMem,
          getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
          getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setReg_ne _ _ _ _ (Ne.symm hr5)]
      by_cases hw2 : wIdx = 2
      · have e21 := step_bne_not_taken (fetch_porsCheck_at hcode (off := 21) rfl (decode_bne _ _ _ (by decide)) hpc21)
          (by rw [ht3_14, ht4_14, hw2])
        exact ⟨_, Steps.trans h14 e21, by simp [hw2, hpc21, add_word_const],
          by simpa using ht3_14, by simpa using ht4_14, by simpa using ht5_14,
          fun j hj => by simpa using hmem14_vals j hj,
          fun r hr0 hr1 hr3 hr5 => by simpa using hreg14_frame r hr0 hr1 hr3 hr5,
          fun wa h0' h1' h2' => by simpa using hmem14_frame wa h0' h1' h2'⟩
      · have hne21 : st14.getReg t3 ≠ st14.getReg t4 := by
          rw [ht3_14, ht4_14]; exact ofNat64_ne_of_ne (by omega) (by omega) (by omega)
        have e21 := step_bne_taken (fetch_porsCheck_at hcode (off := 21) rfl (decode_bne _ _ _ (by decide)) hpc21) hne21
        exact ⟨_, Steps.trans h14 e21,
          by rw [if_neg hw2, pc_setPC', hpc21, signExtend13_neg56, BitVec.add_assoc,
              show (84#64 : Word) + (-56#64) = 28#64 by decide],
          by simpa using ht3_14, by simpa using ht4_14, by simpa using ht5_14,
          fun j hj => by simpa using hmem14_vals j hj,
          fun r hr0 hr1 hr3 hr5 => by simpa using hreg14_frame r hr0 hr1 hr3 hr5,
          fun wa h0' h1' h2' => by simpa using hmem14_frame wa h0' h1' h2'⟩
    -- Run 3 iterations of extractLoop (`wIdx = 0, 1, 2`)
    have hmem_ho : ∀ m (hm : 1 ≤ m ∧ m ≤ 3),
        s7.getMem (BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * m)) = d.extractLsb' (64 * m) 64 := by
      intro m ⟨hm1, hm3⟩
      simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · simpa [hHO] using hd.2.1
      · simpa [hHO] using hd.2.2.1
      · simpa [hHO] using hd.2.2.2
    have hho_ne_pi : ∀ m k, m ≤ 3 → k < 9 →
        BitVec.ofNat 64 (ADDR_HASH_OUT + 8 * m) ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * k) :=
      fun m k _ _ => ofNat64_ne_of_ne (by omega) (by omega) (by omega)
    obtain ⟨sE1, hE1, hpcE1, ht3E1, ht4E1, ht5E1, hvalE1, hregE1, hmemE1⟩ :=
      hextract_step 0 (by omega) s7 rfl
        (by simp only [s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t3),
              getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ t3), getReg_setReg_eq (by decide : t3 ≠ .x0)])
        (by simp only [s7, s6, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ t4),
              getReg_setReg_eq (by decide : t4 ≠ .x0)])
        (by simp only [s7, getReg_setPC, getReg_setReg_eq (by decide : t5 ≠ .x0), Nat.mul_zero, Nat.add_zero])
        (hmem_ho 1 ⟨by omega, by omega⟩)
    obtain ⟨sE2, hE2, hpcE2, ht3E2, ht4E2, ht5E2, hvalE2, hregE2, hmemE2⟩ :=
      hextract_step 1 (by omega) sE1 (by simpa using hpcE1) ht3E1 ht4E1 ht5E1
        (by rw [hmemE1 _ (hho_ne_pi 2 0 (by omega) (by omega)) (hho_ne_pi 2 1 (by omega) (by omega))
              (hho_ne_pi 2 2 (by omega) (by omega))]; exact hmem_ho 2 ⟨by omega, by omega⟩)
    obtain ⟨sE3, hE3, hpcE3, _, _, _, hvalE3, hregE3, hmemE3⟩ :=
      hextract_step 2 (by omega) sE2 (by simpa using hpcE2) ht3E2 ht4E2 ht5E2
        (by rw [hmemE2 _ (hho_ne_pi 3 3 (by omega) (by omega)) (hho_ne_pi 3 4 (by omega) (by omega))
              (hho_ne_pi 3 5 (by omega) (by omega)),
            hmemE1 _ (hho_ne_pi 3 0 (by omega) (by omega)) (hho_ne_pi 3 1 (by omega) (by omega))
              (hho_ne_pi 3 2 (by omega) (by omega))]; exact hmem_ho 3 ⟨by omega, by omega⟩)
    have hpc22 : sE3.pc = base + 88#64 := by simpa using hpcE3
    set arr0 : List Nat := List.ofFn fun t : Fin 9 => (hmsgForsIdx d t).toNat
    have harr0_at : PorsIdxsAt sE3 arr0 := by
      refine ⟨by simp [arr0], fun i => ?_⟩
      have hget : arr0.getD i.val 0 = (hmsgForsIdx d i).toNat := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [arr0]), Option.getD_some]
        simp only [arr0, List.getElem_ofFn]
      rw [hget]
      have hne_pi : ∀ a b, a < 9 → b < 9 → a ≠ b →
          BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * a) ≠ BitVec.ofNat 64 (ADDR_PORS_IDXS + 8 * b) :=
        fun a b _ _ hab => ofNat64_ne_of_ne (by omega) (by omega) (by omega)
      by_cases h3 : i.val < 3
      · rw [hmemE3 _ (hne_pi _ _ i.isLt (by omega) (by omega)) (hne_pi _ _ i.isLt (by omega) (by omega))
            (hne_pi _ _ i.isLt (by omega) (by omega)),
          hmemE2 _ (hne_pi _ _ i.isLt (by omega) (by omega)) (hne_pi _ _ i.isLt (by omega) (by omega))
            (hne_pi _ _ i.isLt (by omega) (by omega))]
        simpa using hvalE1 i.val h3
      · by_cases h6 : i.val < 6
        · rw [hmemE3 _ (hne_pi _ _ i.isLt (by omega) (by omega)) (hne_pi _ _ i.isLt (by omega) (by omega))
              (hne_pi _ _ i.isLt (by omega) (by omega))]
          have h1 := hvalE2 (i.val - 3) (by omega)
          have heq : 3 * 1 + (i.val - 3) = i.val := by omega
          simpa [heq] using h1
        · have h1 := hvalE3 (i.val - 6) (by omega)
          have heq : 3 * 2 + (i.val - 6) = i.val := by omega
          simpa [heq] using h1
    have harr0_lt : ∀ x ∈ arr0, x < 2 ^ 17 := by
      intro x hx; simp only [arr0, List.mem_ofFn] at hx; obtain ⟨t, rfl⟩ := hx; exact (hmsgForsIdx d t).isLt
    have hgpE3 : sE3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      rw [hregE3 gp (by decide) (by decide) (by decide) (by decide),
          hregE2 gp (by decide) (by decide) (by decide) (by decide),
          hregE1 gp (by decide) (by decide) (by decide) (by decide)]
      simp only [s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ gp),
        getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ gp),
        getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ gp), hgp4]
    -- Part 3 (`22..35`): Sort setup + insertion sort
    let sS1 := (sE3.setReg t0 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 8))).setPC (base + 92#64)
    have st22 : Steps image sE3 1 1 sS1 :=
      (step_addi (fetch_porsCheck_at hcode (off := 22) rfl (decode_addi ..) hpc22)).of_state_eq
        (by rw [hgpE3, hpc22, add_word_const]; simp only [sS1, hS, hPI, show signExtend12 0x428#12 = 0x428#64 by decide]; rfl)
    let sS2 := (sS1.setReg t1 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 72))).setPC (base + 96#64)
    have st23 : Steps image sS1 1 1 sS2 :=
      (step_addi (fetch_porsCheck_at hcode (off := 23) rfl (decode_addi ..) (s := sS1) rfl)).of_state_eq
        (by simp only [sS1, sS2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ gp), hgpE3,
              hS, hPI, show signExtend12 0x468#12 = 0x468#64 by decide, pc_setPC', add_word_const]; rfl)
    let sS3 := (sS2.setReg t6 (BitVec.ofNat 64 ADDR_PORS_IDXS)).setPC (base + 100#64)
    have st24 : Steps image sS2 1 1 sS3 :=
      (step_addi (fetch_porsCheck_at hcode (off := 24) rfl (decode_addi ..) (s := sS2) rfl)).of_state_eq
        (by simp only [sS2, sS1, sS3, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ gp),
              getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ gp), hgpE3,
              hS, hPI, show signExtend12 0x420#12 = 0x420#64 by decide, pc_setPC', add_word_const]; rfl)
    have hpw1 : (arr0.take 1).Pairwise (· ≤ ·) := by
      have hlen : (arr0.take 1).length = 1 := by simp [arr0]
      cases ht : arr0.take 1 with
      | nil => simp [ht] at hlen
      | cons a tl =>
          cases tl with
          | nil => exact List.pairwise_singleton ..
          | cons _ _ => simp [ht] at hlen
    obtain ⟨kSort, sSorted, xsSorted, hkSort, hSort, hpc36, hxsSorted, hpermS, hpwS, hltS, hregS, hmemS⟩ :=
      steps_porsCheck_sortOuter hcode 7 1 arr0 sS3 (le_refl _) rfl harr0_lt hpw1
        ⟨harr0_at.1, fun m => by simp only [sS3, sS2, sS1, getMem_setPC, getMem_setReg]; exact harr0_at.2 m⟩
        rfl
        (by simp only [sS3, sS2, sS1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t6 ≠ t0),
              getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t0), getReg_setReg_eq (by decide : t0 ≠ .x0), Nat.mul_one])
        (by simp only [sS3, sS2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t6 ≠ t1),
              getReg_setReg_eq (by decide : t1 ≠ .x0)])
        (by simp only [sS3, getReg_setPC, getReg_setReg_eq (by decide : t6 ≠ .x0)])
    have hxs_eq_porsSorted : xsSorted = porsSorted (hmsgForsIdx d) := by
      rw [porsSorted]
      exact list_perm_eq_of_pairwise_le (hpermS.trans (sortList_perm arr0).symm) hpwS (sortList_pairwise_le arr0)
    -- Part 4 (`36..53`): Check setup + `chkLoop` + `< 95` test (keep `xsSorted` opaque!)
    have hgpSorted : sSorted.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      rw [hregS gp (by decide) (by decide) (by decide) (by decide)]
      simp only [sS3, sS2, sS1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : t6 ≠ gp),
        getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ gp),
        getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ gp), hgpE3]
    have hraSorted : sSorted.getReg ra = s.getReg ra := by
      rw [hregS ra (by decide) (by decide) (by decide) (by decide)]
      simp only [sS3, sS2, sS1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : t6 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ ra)]
      rw [hregE3 ra (by decide) (by decide) (by decide) (by decide),
          hregE2 ra (by decide) (by decide) (by decide) (by decide),
          hregE1 ra (by decide) (by decide) (by decide) (by decide)]
      simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : t5 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t4 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t3 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ ra)]
    have hmem_to_sorted : ∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat < ADDR_PORS_IDXS ∨ ADDR_PORS_IDXS + 72 ≤ wa.toNat) →
        sSorted.getMem wa = s.getMem wa := by
      intro wa hal hout
      rw [hmemS wa hal hout]
      simp only [sS3, sS2, sS1, getMem_setPC, getMem_setReg]
      rw [hmemE3 wa (porsIdxs_mem_frame_outside (by omega) hout) (porsIdxs_mem_frame_outside (by omega) hout)
            (porsIdxs_mem_frame_outside (by omega) hout),
          hmemE2 wa (porsIdxs_mem_frame_outside (by omega) hout) (porsIdxs_mem_frame_outside (by omega) hout)
            (porsIdxs_mem_frame_outside (by omega) hout),
          hmemE1 wa (porsIdxs_mem_frame_outside (by omega) hout) (porsIdxs_mem_frame_outside (by omega) hout)
            (porsIdxs_mem_frame_outside (by omega) hout)]
      simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    have hreg_to_sorted : ∀ r, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
        sSorted.getReg r = s.getReg r := by
      intro r _ hr0 hr1 hr2 hr3 hr4 hr5 hr6
      rw [hregS r hr0 hr2 hr3 hr4]
      simp only [sS3, sS2, sS1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (Ne.symm hr6), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
      rw [hregE3 r hr0 hr1 hr3 hr5, hregE2 r hr0 hr1 hr3 hr5, hregE1 r hr0 hr1 hr3 hr5]
      simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (Ne.symm hr5), getReg_setReg_ne _ _ _ _ (Ne.symm hr4),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
    let sC1 := (sSorted.setReg t0 (BitVec.ofNat 64 ADDR_PORS_IDXS)).setPC (base + 148#64)
    have st36 : Steps image sSorted 1 1 sC1 :=
      (step_addi (fetch_porsCheck_at hcode (off := 36) rfl (decode_addi ..) hpc36)).of_state_eq
        (by rw [hgpSorted, hpc36, add_word_const]; simp only [sC1, hS, hPI, show signExtend12 0x420#12 = 0x420#64 by decide]; rfl)
    let sC2 := (sC1.setReg t1 (BitVec.ofNat 64 (ADDR_PORS_IDXS + 64))).setPC (base + 152#64)
    have st37 : Steps image sC1 1 1 sC2 :=
      (step_addi (fetch_porsCheck_at hcode (off := 37) rfl (decode_addi ..) (s := sC1) rfl)).of_state_eq
        (by simp only [sC1, sC2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ gp), hgpSorted,
              hS, hPI, show signExtend12 0x460#12 = 0x460#64 by decide, pc_setPC', add_word_const]; rfl)
    let sC3 := (sC2.setReg t2 1#64).setPC (base + 156#64)
    have st38 : Steps image sC2 1 1 sC3 :=
      (step_addi (fetch_porsCheck_at hcode (off := 38) rfl (decode_addi ..) (s := sC2) rfl)).of_state_eq
        (by simp only [sC2, sC3, getReg_zero, show signExtend12 1#12 = 1#64 by decide, BitVec.zero_add,
              pc_setPC', add_word_const])
    have hsteps_to_chk : Steps image s (3 + 1 + 3 + 15 + 15 + 15 + 3 + kSort + 3)
        (3 + 1 + 3 + 15 + 15 + 15 + 3 + kSort + 3) sC3 :=
      Steps.of_eq (Steps.trans hpre3 (Steps.trans st3 (Steps.trans (Steps.trans st4 (Steps.trans st5 st6))
        (Steps.trans hE1 (Steps.trans hE2 (Steps.trans hE3
          (Steps.trans (Steps.trans st22 (Steps.trans st23 st24))
            (Steps.trans hSort (Steps.trans st36 (Steps.trans st37 st38)))))))))) (by omega) (by omega)
    have hraC3 : sC3.getReg ra = s.getReg ra := by
      simp only [sC3, sC2, sC1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ ra), hraSorted]
    have hchk := steps_porsCheck_chkLoop hcode 7 0 1 xsSorted sC3 rfl (by omega)
      hltS ⟨hxsSorted.1, fun m => by simp only [sC3, sC2, sC1, getMem_setPC, getMem_setReg]; exact hxsSorted.2 m⟩
      rfl (by rw [hraC3]; exact hra)
      (by simp only [sC3, sC2, sC1, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t0),
            getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t0), getReg_setReg_eq (by decide : t0 ≠ .x0),
            Nat.mul_zero, Nat.add_zero])
      (by simp only [sC3, sC2, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t2 ≠ t1),
            getReg_setReg_eq (by decide : t1 ≠ .x0)])
      (by simp only [sC3, getReg_setPC, getReg_setReg_eq (by decide : t2 ≠ .x0)])
    have hpow_dec : decide ((powVal d).toNat < POW_THRESH) = true := decide_eq_true hpow
    have hpg_def : powGood d = (decide ((powVal d).toNat < POW_THRESH) &&
        (strictSorted xsSorted && decide (octClosedForm PORS_A xsSorted ≤ PORS_MAX_AUTH))) := by
      unfold powGood porsIdxGood; rw [← hxs_eq_porsSorted]
    cases hss : strictSorted xsSorted with
    | false =>
        have hpg_false : powGood d = false := by
          rw [hpg_def, hss]; simp
        obtain ⟨kC, sEnd, hkC, hC, hpcEnd, ha0End, hregEnd, hmemEnd⟩ := hchk.1 (by simpa using hss)
        refine ⟨(3 + 1 + 3 + 15 + 15 + 15 + 3 + kSort + 3) + kC, sEnd, by omega,
          Steps.trans hsteps_to_chk hC, hpcEnd.trans hraC3, by rw [ha0End, hpg_false]; rfl,
          (fun h => by rw [hpg_false] at h; cases h), ?_, ?_⟩
        · intro r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6
          rw [hregEnd r hra0 hr0 hr2 hr3 hr4]
          simp only [sC3, sC2, sC1, getReg_setPC,
            getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
            getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
          exact hreg_to_sorted r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6
        · intro wa hal hout
          rw [hmemEnd wa]; simp only [sC3, sC2, sC1, getMem_setPC, getMem_setReg]
          exact hmem_to_sorted wa hal hout
    | true =>
        obtain ⟨kC, s48, hkC, hC, hpc48, ht2_48, hreg48, hmem48⟩ := hchk.2 (by simpa using hss)
        have hoct_eq : 1 + 8 + adjMsbSum xsSorted = octClosedForm PORS_A xsSorted := by
          unfold octClosedForm; rw [hxsSorted.1]; rfl
        have ht2_oct : s48.getReg t2 = BitVec.ofNat 64 (octClosedForm PORS_A xsSorted) := by
          simpa [List.drop_zero, hoct_eq] using ht2_48
        have hoct_lt_small : octClosedForm PORS_A xsSorted < 2 ^ 16 := by
          have h1 : adjMsbSum xsSorted ≤ 9 * 17 := by
            have hb : ∀ l : List Nat, (∀ x ∈ l, x < 2 ^ 17) → adjMsbSum l ≤ 17 * l.length := by
              intro l; induction l with
              | nil => intro _; simp [adjMsbSum]
              | cons a rest ih =>
                  cases rest with
                  | nil => intro _; simp [adjMsbSum]
                  | cons b tl =>
                      intro hl
                      simp only [adjMsbSum, List.length_cons]
                      have ha' := hl a List.mem_cons_self
                      have hb' := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
                      have hml : msbNat (a ^^^ b) < 17 := nat_log2_lt_17 (Nat.xor_lt_two_pow ha' hb')
                      have hr' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                      simp only [List.length_cons] at hr'; omega
            have := hb xsSorted hltS; rw [hxsSorted.1] at this; omega
          rw [← hoct_eq]; omega
        have st48 := step_addi (fetch_porsCheck_at hcode (off := 48) rfl (decode_addi ..) hpc48)
        set s49 := (s48.setReg t1 (s48.getReg zero + signExtend12 95#12)).setPC (s48.pc + 4#64)
        have hpc49 : s49.pc = base + 196#64 := by simp [s49, hpc48, add_word_const]
        have ht1_49 : (s49.getReg t1).toNat = 95 := by
          simp only [s49, getReg_setPC, getReg_setReg_eq (by decide : t1 ≠ .x0), getReg_zero,
            show signExtend12 95#12 = 95#64 by decide, BitVec.zero_add]; decide
        have ht2_49 : (s49.getReg t2).toNat = octClosedForm PORS_A xsSorted := by
          simp only [s49, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ t2), ht2_oct,
            BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        have hra49 : s49.getReg ra = s.getReg ra := by
          simp only [s49, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ ra)]
          rw [hreg48 ra (by decide) (by decide) (by decide) (by decide), hraC3]
        have hpre49 := Steps.trans hsteps_to_chk (Steps.trans hC st48)
        by_cases hoct : octClosedForm PORS_A xsSorted ≤ PORS_MAX_AUTH
        · have hpg_true : powGood d = true := by
            rw [hpg_def, hpow_dec, hss, decide_eq_true hoct]; rfl
          have st49 := step_bltu_taken_nat (fetch_porsCheck_at hcode (off := 49) rfl (decode_bltu _ _ _ (by decide)) hpc49)
            (by rw [ht2_49, ht1_49]; unfold PORS_MAX_AUTH at hoct; omega)
          set s52 := s49.setPC (s49.pc + signExtend13 (rel13 49 52))
          have hpc52 : s52.pc = base + 208#64 := by
            simp [s52, hpc49, show signExtend13 (rel13 49 52) = 12#64 by decide, add_word_const]
          have stOk := steps_porsCheck_ok hcode s52 hpc52 (by simp [s52, hra49, hra])
          refine ⟨(3 + 1 + 3 + 15 + 15 + 15 + 3 + kSort + 3) + kC + 4, _, by omega,
            Steps.of_eq (Steps.trans (Steps.trans hpre49 st49) stOk) (by omega) (by omega),
            by simp only [pc_setPC', s52, getReg_setPC, hra49],
            by simp only [getReg_setPC, getReg_setReg_eq (by decide : a0 ≠ .x0), hpg_true]; rfl,
            (fun _ => by
              rw [← hxs_eq_porsSorted]
              exact ⟨hxsSorted.1, fun m => by
                simp only [getMem_setPC, getMem_setReg, s52, s49]; rw [hmem48]
                simp only [sC3, sC2, sC1, getMem_setPC, getMem_setReg]; exact hxsSorted.2 m⟩),
            ?_, ?_⟩
          · intro r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6
            simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hra0), s52, s49,
              getReg_setReg_ne _ _ _ _ (Ne.symm hr1)]
            rw [hreg48 r hr0 hr2 hr3 hr4]
            simp only [sC3, sC2, sC1, getReg_setPC,
              getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
              getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
            exact hreg_to_sorted r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6
          · intro wa hal hout
            simp only [getMem_setPC, getMem_setReg, s52, s49]
            rw [hmem48 wa]; simp only [sC3, sC2, sC1, getMem_setPC, getMem_setReg]
            exact hmem_to_sorted wa hal hout
        · have hpg_false : powGood d = false := by
            rw [hpg_def, hpow_dec, hss, decide_eq_false hoct]; rfl
          have st49 := step_bltu_not_taken_nat (fetch_porsCheck_at hcode (off := 49) rfl (decode_bltu _ _ _ (by decide)) hpc49)
            (by rw [ht2_49, ht1_49]; unfold PORS_MAX_AUTH at hoct; omega)
          set s50 := s49.setPC (s49.pc + 4#64)
          have hpc50 : s50.pc = base + 200#64 := by simp [s50, hpc49, add_word_const]
          have stFail := steps_porsCheck_fail hcode s50 hpc50 (by simp [s50, hra49, hra])
          refine ⟨(3 + 1 + 3 + 15 + 15 + 15 + 3 + kSort + 3) + kC + 4, _, by omega,
            Steps.of_eq (Steps.trans (Steps.trans hpre49 st49) stFail) (by omega) (by omega),
            by simp only [pc_setPC', s50, getReg_setPC, hra49],
            by simp only [getReg_setPC, getReg_setReg_eq (by decide : a0 ≠ .x0), hpg_false]; rfl,
            (fun h => by rw [hpg_false] at h; cases h), ?_, ?_⟩
          · intro r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6
            simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hra0), s50, s49,
              getReg_setReg_ne _ _ _ _ (Ne.symm hr1)]
            rw [hreg48 r hr0 hr2 hr3 hr4]
            simp only [sC3, sC2, sC1, getReg_setPC,
              getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
              getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
            exact hreg_to_sorted r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6
          · intro wa hal hout
            simp only [getMem_setPC, getMem_setReg, s50, s49]
            rw [hmem48 wa]; simp only [sC3, sC2, sC1, getMem_setPC, getMem_setReg]
            exact hmem_to_sorted wa hal hout
  · -- PoW failed (`powVal d ≥ 78`): jump directly to `fail` (`50..51`, 6 steps total!)
    have hpg_false : powGood d = false := by
      simp [powGood, POW_THRESH, hpow]
    have st3 := step_bgeu_taken_nat (fetch_porsCheck_at hcode (off := 3) rfl (decode_bgeu _ _ _ (by decide)) hpc3)
      (by omega)
    set s50 := s3.setPC (s3.pc + signExtend13 (rel13 3 50))
    have hpc50 : s50.pc = base + 200#64 := by
      simp [s50, hpc3, show signExtend13 (rel13 3 50) = 188#64 by decide, add_word_const]
    have hra50 : s50.getReg ra = s.getReg ra := by
      simp only [s50, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ _ _ (by decide : t1 ≠ ra),
        getReg_setReg_ne _ _ _ _ (by decide : t0 ≠ ra)]
    have stFail := steps_porsCheck_fail hcode s50 hpc50 (by rw [hra50]; exact hra)
    refine ⟨6, _, by omega, Steps.trans (Steps.trans hpre3 st3) stFail,
      by simp only [pc_setPC', hra50],
      by simp only [getReg_setPC, getReg_setReg_eq (by decide : a0 ≠ .x0), hpg_false]; rfl,
      (fun h => by rw [hpg_false] at h; cases h), ?_, ?_⟩
    · intro r hra0 hr0 hr1 _ _ _ _ _
      simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hra0), s50, s3, s2, s1,
        getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
    · intro wa _ _; simp only [getMem_setPC, getMem_setReg, s50, s3, s2, s1]

end ShrincsGolfCandidate.W2.Ref

#print axioms ShrincsGolfCandidate.W2.Ref.procPorsCheck_spec
