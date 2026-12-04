import ShrincsGolfCandidate.BigRung.M.Tree.ReducePath

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved read128)

theorem outerHead {image : Image} (B : Blocks image) {H : Hash} {w : ℕ → ℕ → ℕ} {s t : MachineState}
    (p : Pre w s) {k : ℕ} (hk : k ≤ hh s) (pc : t.pc = B.entry+4) (inv : Outer H w s k k t) :
    Steps image t 1 1 (t.setPC (if hh s < k+1 then B.entry+0xc8 else B.entry+8)) := by
  have br := Rv.Steps.branch (B.head t pc) (show classify _ = some (.branch .ltu .x24 .x25 0xc4) from rfl) rfl
  simp only [CmpOp.eval, BitVec.ult_eq_decide, decide_eq_true_eq, inv.regs .x24 (by decide), inv.x25,
    toNat_ofNat_lt (by have := p.h; omega : k+1 < 2^64), pc, B.pc4, B.pc4'] at br
  by_cases lt : hh s < k+1
  · rw [if_pos lt]; rw [if_pos (show (s.getReg .x24).toNat < k+1 from lt)] at br; exact br
  · rw [if_neg lt]; rw [if_neg (show ¬ (s.getReg .x24).toNat < k+1 from lt)] at br; exact br

theorem runLevel {image : Image} (B : Blocks image) (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState)
    (p : Pre w s) {k : ℕ} (hk : k < hh s) (t : MachineState) (pc : t.pc = B.entry+4)
    (inv : Outer H w s k k t) : ∃ u, Reaches H image t u (10+pp s+38*count s (k+1))
      (10+pp s+167*count s (k+1)) (upQs w (k+1) (level H w s k)) ∧ u.pc = B.entry+4 ∧ Outer H w s (k+1) (k+1) u := by
  have br := outerHead B p hk.le pc inv
  rw [if_neg (by omega)] at br
  obtain ⟨v, rv, pv, iv⟩ := enterInner B H w s p hk _ rfl (inv.atPC (B.entry+8))
  obtain ⟨u, ru, pu, iu⟩ := innerLoop B H w s p hk v pv iv
  obtain ⟨z, st, pz, zx, rg, mm⟩ := B.next u pu
  refine ⟨z, ((((Reaches.of_steps br).trans rv).trans ru).trans (Reaches.of_steps st)).of_eq (by omega) (by omega)
    (by simp), pz, zx.trans ?_, (rg _ (by decide)).trans iu.x27, (rg _ (by decide)).trans iu.x13,
    fun r hr => (rg r (fun eq => hr (eq ▸ (by decide : Reg.x25 ∈ clob)))).trans (iu.regs r hr),
    ?_, fun a ha => (mm a).trans (iu.frame a ha), fun nz e he => (agrees128 mm _).trans (iu.path nz e he)⟩
  · rw [iu.x25]; exact wadd (k+1) 1
  · intro j hj; have next := count_succ hk
    rw [agrees128 mm, iu.lv j (show j < count s k by omega), if_pos hj]

abbrev costTo (s : MachineState) (rate k : ℕ) := 1 + k*(10+pp s) + rate*(2^hh s-count s k)
abbrev traceTo (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState) (k : ℕ) :=
  (List.range k).flatMap (fun j => upQs w (j+1) (level H w s j))

theorem contract {image : Image} (B : Blocks image) (H : Hash) (word : ℕ → ℕ → ℕ) :
    Routine H image B.entry .x4 (Pre word) steps cycles (fun s => qtrace H (prog word s)) (Post H word) := by
  intro s pc p
  obtain ⟨t, st, pt, tx, rg, mm⟩ := B.init s pc
  have initial : Outer H word s 0 0 t := by
    refine ⟨tx, ?_, ?_, fun r hr => rg r (fun eq => hr (eq ▸ (by decide : Reg.x25 ∈ clob))), ?_,
      fun a _ => mm a, fun _ e he => (Nat.not_lt_zero e he).elim⟩
    · rw [rg _ (by decide)]; simp [posn, sel, WN]
    · rw [rg _ (by decide)]; by_cases zero : s.getReg .x13 = 0 <;> simp only [ptr, zero, if_true, if_false,
        pa, Nat.mul_zero, show WN 0 = (0 : Word) from rfl, add_zero]
    · intro j hj; rw [agrees128 mm]; exact (rangeAt (fun n => read128 s (lvAddr n)) 0 (show j < 2^hh s from hj)).symm
  have loop (k : ℕ) (hk : k ≤ hh s) : ∃ u, Reaches H image s u (costTo s 38 k) (costTo s 167 k)
      (traceTo H word s k) ∧ u.pc = B.entry+4 ∧ Outer H word s k k u := by
    induction k with
    | zero => exact ⟨t, (Reaches.of_steps st).of_eq (by simp [costTo,count]) (by simp [costTo,count]) rfl, pt, initial⟩
    | succ k ih =>
      obtain ⟨u, ru, pu, iu⟩ := ih (by omega)
      obtain ⟨v, rv, pv, iv⟩ := runLevel B H word s p (show k < hh s by omega) u pu iu
      have half := count_succ (show k < hh s by omega); have le := count_le s k
      refine ⟨v, (ru.trans rv).of_eq ?_ ?_ ?_, pv, iv⟩
      · simp only [costTo, Nat.succ_mul k]; omega
      · simp only [costTo, Nat.succ_mul k]; omega
      · simp [traceTo, List.range_succ]
  obtain ⟨u, ru, pu, iu⟩ := loop _ (Nat.le_refl _)
  have br := outerHead B p (Nat.le_refl _) pu iu
  rw [if_pos (Nat.lt_succ_self _)] at br
  let v := u.setPC (B.entry+0xc8)
  have ret := Rv.Steps.ret (B.ret v rfl)
  have pc4 : v.getReg .x4 = s.getReg .x4 := iu.regs .x4 (by decide)
  refine ⟨_, ((ru.trans (Reaches.of_steps br)).trans (Reaches.of_steps ret)).of_eq ?_ ?_ ?_, ?_,
    iu.lv 0 (by simp [count]), iu.path, iu.frame, iu.regs⟩
  · simp [costTo, count, steps]; omega
  · simp [costTo, count, cycles]; omega
  · simpa only [prog, traceTo, level, lev, Nat.zero_add, List.append_nil] using (climbAll_spec H word (leavesOf s) (hh s) 0).1.symm
  · change v.getReg .x4 &&& ~~~1#64 = _; rw [pc4, Rv.and_not_one_of_even p.link]

#print axioms contract

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE
