import ShrincsGolfCandidate.BigRung.M.Lib.Frames
import ShrincsGolfCandidate.BigRung.Spec.OneTime

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

def buffer (word chain pos : ℕ) (value : BitVec 129) : List Word :=
  stepWords (BitVec.ofNat 64 word) (BitVec.ofNat 8 chain) (BitVec.ofNat 8 pos) value

theorem buffer_query {word chain pos : ℕ} (value : BitVec 129)
    (hw : word < 2 ^ 64) (hc : chain < 256) (hp : pos < 256) :
    queryOfWords 0 (buffer word chain pos value) = stepQuery word chain pos value := by
  apply congrArg (leQuery 0)
  simp only [buffer, stepWords, wordsToNat, CW, toNat_append_add, toNat_zero', W,
    BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.toNat_ofNat, lo, xbit, bit_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, wordCW]
  have := value.isLt
  omega

theorem inputs_succ (H : Hash) (ws : List Word) (n : ℕ) :
    STEPS.stepInputs H ws (n + 1) = queryOfWords 0 ws :: STEPS.stepInputs H (STEPS.stepCB H ws) n := by
  simp only [STEPS.stepInputs, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]

theorem buffer_next (H : Hash) {word chain pos : ℕ} (v : BitVec 129)
    (hw : word < 2 ^ 64) (hc : chain < 256) (hp : pos < 255) :
    STEPS.stepCB H (buffer word chain pos v) =
      buffer word chain (pos + 1) (T129 (H (stepQuery word chain pos v))) := by
  have h := stepCB_stepWords H (BitVec.ofNat 64 word) (BitVec.ofNat 8 chain) (BitVec.ofNat 8 pos) v
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp)
  rw [← buffer, buffer_query v hw hc (by omega)] at h
  rw [h, buffer]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem walk_eq (H : Hash) {word chain : ℕ} (hw : word < 2 ^ 64) (hc : chain < 256)
    (pos n : ℕ) (v : BitVec 129) (hp : pos + n < 256) :
    (STEPS.stepCB H)^[n] (buffer word chain pos v) =
        buffer word chain (pos + n) (eval H (walk word chain pos v n)) ∧
      STEPS.stepInputs H (buffer word chain pos v) n = qtrace H (walk word chain pos v n) := by
  induction n generalizing pos v with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hn := ih (pos + 1) (T129 (H (stepQuery word chain pos v))) (by omega)
    rw [Function.iterate_succ_apply, inputs_succ, buffer_next H v hw hc (by omega),
      buffer_query v hw hc (by omega), walk, eval_ask_bind, qtrace_ask_bind]
    simpa only [show pos + (n + 1) = pos + 1 + n by omega, List.cons_inj_right] using hn

theorem runWalk {image : Image} (B : STEPS.Blocks image) (H : Hash) (s : MachineState)
    {word chain pos n : ℕ} {v : BitVec 129} (hpc : s.pc = B.entry) (link : STEPS.Pre s)
    (hw : word < 2 ^ 64) (hc : chain < 256) (hp : pos + n < 256)
    (hcount : STEPS.count s = n) (hbuf : cbWords s = buffer word chain pos v) :
    ∃ t, Reaches H image s t (4 + 15 * n) (4 + 144 * n) (qtrace H (walk word chain pos v n)) ∧
      t.pc = s.getReg .x30 ∧ STEPS.Post H s t ∧
      cbWords t = buffer word chain (pos + n) (eval H (walk word chain pos v n)) := by
  obtain ⟨t, hr, hret, post⟩ := STEPS.contract B H s hpc link
  obtain ⟨buf, trace⟩ := walk_eq H hw hc pos n v hp
  exact ⟨t, hr.of_eq (by simp only [hcount]) (by simp only [hcount]) (by simp only [hcount, hbuf, trace]), hret,
    post, by rw [post.cb, hcount, hbuf, buf]⟩

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.runWalk
