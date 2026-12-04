/-
M.Ver.Walk (VERIFY-M). The chain buffer in step format and SPEC-B's chain walk: `n` STEPS iterations from
`stepWords w0 c p v` ask exactly the inputs of `Spec.walk w0 c p v n` and leave `stepWords w0 c (p + n)` of
its value (no carry out of the position byte: `p + n < 256`). Also: the buffer as LOADV leaves it is in
step format, and the value can be read back after STEPS.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Frames
import ShrincsGolfCandidate.BigRung.M.Lib.LOADV
import ShrincsGolfCandidate.BigRung.Spec.OneTime

namespace ShrincsGolfCandidate.BigRung.M.Ver

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (read128 read129 lo64 hi64)
open ShrincsGolfCandidate.BigRung.Spec (CW lo xbit T129)
open ShrincsGolfCandidate.BigRung.M.Lib (stepWords W cbWords)

/-- One chain-step input read from a step-format buffer is SPEC-B's `stepQuery`. -/
theorem step_words (w0 : Word) (c p : BitVec 8) (v : BitVec 129) :
    queryOfWords 0 (stepWords w0 c p v) = Spec.stepQuery w0.toNat c.toNat p.toNat v := by
  simp only [stepWords, queryOfWords, Spec.stepQuery, Spec.leQuery, Spec.wordCW]
  congr 2
  simp only [wordsToNat, CW, W, lo, xbit, Lib.toNat_append_add, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofBool, Nat.shiftRight_eq_div_pow, Lib.toNat_zero']
  rw [Lib.bit_toNat]
  have := v.isLt; have := c.isLt; have := p.isLt; have := w0.isLt
  simp only [show (0#48).toNat = 0 from rfl, pow_zero, Nat.div_one]
  omega

theorem stepInputs_succ (H : Hash) (ws : List Word) (n : ℕ) :
    Lib.STEPS.stepInputs H ws (n + 1) = queryOfWords 0 ws :: Lib.STEPS.stepInputs H (Lib.STEPS.stepCB H ws) n := by
  simp only [Lib.STEPS.stepInputs, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.iterate_zero, id, Function.comp_def, Function.iterate_succ_apply]

/-- **STEPS = `Spec.walk`** on a step-format buffer. -/
theorem steps_walk (H : Hash) (w0 : Word) (c : BitVec 8) :
    ∀ (n : ℕ) (p : BitVec 8) (v : BitVec 129), p.toNat + n < 256 →
      Lib.STEPS.stepInputs H (stepWords w0 c p v) n = Spec.qtrace H (Spec.walk w0.toNat c.toNat p.toNat v n) ∧
      (Lib.STEPS.stepCB H)^[n] (stepWords w0 c p v) =
        stepWords w0 c (p + BitVec.ofNat 8 n) (Spec.eval H (Spec.walk w0.toNat c.toNat p.toNat v n))
  | 0, p, v, _ => by
    refine ⟨rfl, ?_⟩
    simp only [Function.iterate_zero, id, Spec.walk, Spec.eval_pure]
    rw [show BitVec.ofNat 8 0 = 0 from rfl]; simp
  | n + 1, p, v, h => by
    have hp : p.toNat < 255 := by omega
    have hp1 : (p + 1).toNat = p.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 8).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨ih1, ih2⟩ := steps_walk H w0 c n (p + 1) (T129 (H (queryOfWords 0 (stepWords w0 c p v))))
      (by omega)
    have hw : Spec.walk w0.toNat c.toNat p.toNat v (n + 1) =
        Spec.ask (Spec.stepQuery w0.toNat c.toNat p.toNat v) >>= fun a =>
          Spec.walk w0.toNat c.toNat (p.toNat + 1) (T129 a) n := rfl
    constructor
    · rw [stepInputs_succ, Lib.stepCB_stepWords H w0 c p v hp, ih1, hw, Spec.qtrace_ask_bind, step_words, hp1]
    · rw [Function.iterate_succ_apply, Lib.stepCB_stepWords H w0 c p v hp, ih2, hw, Spec.eval_ask_bind,
        step_words, hp1, BitVec.add_assoc]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 8).toNat = 1 from rfl]
      omega

/-- A buffer whose words are `w0, CW(c,p)`, a value in normal form (two doublewords, a bit doubleword) and
zeros is in step format with the value read back by `read129`. -/
theorem cb_stepWords (t : MachineState) (w0 : Word) (c p : BitVec 8)
    (h0 : t.getMem 0x80 = w0) (h1 : t.getMem 0x88 = CW c p) (hn : t.getMem 0xa0 &&& 1#64 = t.getMem 0xa0)
    (h5 : t.getMem 0xa8 = 0) (h6 : t.getMem 0xb0 = 0) (h7 : t.getMem 0xb8 = 0) :
    cbWords t = stepWords w0 c p (read129 t 0x90) := by
  rw [Lib.cbWords_eq, stepWords, h0, h1, h5, h6, h7]
  have e1 : lo (read129 t 0x90) = t.getMem 0x98 ++ t.getMem 0x90 := by
    apply BitVec.eq_of_toNat_eq
    simp only [lo, read129, BitVec.extractLsb'_toNat, Lib.toNat_append_add, Nat.shiftRight_zero, pow_zero]
    have := (read128 t 0x90).isLt
    have e : (read128 t 0x90).toNat = 2 ^ 64 * (t.getMem 0x98).toNat + (t.getMem 0x90).toNat := by
      rw [← Lib.toNat_append_add]; rfl
    omega
  have hx : xbit (read129 t 0x90) = (t.getMem 0xa0).getLsbD 0 := by
    simp only [xbit, read129, BitVec.getLsbD_append, show (0x90 : Word) + 16 = 0xa0 from rfl]
    simp
  have e2 : W (xbit (read129 t 0x90)) = t.getMem 0xa0 := by
    rw [hx]
    conv_rhs => rw [← hn]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [W, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, BitVec.getLsbD_and]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · have : (1#64).getLsbD i = false := by simp [BitVec.getLsbD_one]; omega
      simp [this]; omega
  rw [e1, e2]
  have a1 : (t.getMem 0x98 ++ t.getMem 0x90).extractLsb' 0 64 = t.getMem 0x90 :=
    ShrincsGolfCandidate.BigRung.Rv.lo64_append _ _
  have a2 : (t.getMem 0x98 ++ t.getMem 0x90).extractLsb' 64 64 = t.getMem 0x98 :=
    ShrincsGolfCandidate.BigRung.Rv.hi64_append _ _
  rw [a1, a2]

/-- The value of a step-format buffer, read back. -/
theorem read129_of_cb (t : MachineState) (w0 : Word) (c p : BitVec 8) (v : BitVec 129)
    (h : cbWords t = stepWords w0 c p v) : read129 t 0x90 = v := by
  rw [Lib.cbWords_eq, stepWords] at h
  simp only [List.cons.injEq] at h
  obtain ⟨_, _, h2, h3, h4, _⟩ := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [read129, read128, show (0x90 : Word) + 16 = 0xa0 from rfl,
    show (0x90 : Word) + 8 = 0x98 from rfl, h2, h3, h4, BitVec.getLsbD_append]
  by_cases h128 : i < 128
  · by_cases h64 : i < 64
    · simp [h128, h64, lo]
    · have e : 64 + (i - 64) = i := by omega
      simp [h128, h64, lo, e, show i - 64 < 64 by omega]
  · have : i = 128 := by omega
    subst this
    simp [W, xbit]

end ShrincsGolfCandidate.BigRung.M.Ver

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.steps_walk
