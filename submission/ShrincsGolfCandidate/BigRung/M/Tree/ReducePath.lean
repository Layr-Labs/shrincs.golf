import ShrincsGolfCandidate.BigRung.M.Tree.ReduceInner

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved NB read128)

set_option maxRecDepth 8192

abbrev ptr (s : MachineState) (p : ℕ) := if s.getReg .x13 = 0 then (0 : Word) else pa s p
abbrev posn (s : MachineState) (k : ℕ) := sel s / 2^k

structure Outer (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState) (k r : ℕ) (t : MachineState) : Prop where
  x25 : t.getReg .x25 = WN (k+1)
  x27 : t.getReg .x27 = WN (posn s k)
  x13 : t.getReg .x13 = ptr s r
  regs : RegsPreserved s t clob
  lv : ∀ j < count s k, read128 t (lvAddr j) = (level H w s k).getD j 0
  frame : ∀ a, ¬ Wr s a → t.getMem a = s.getMem a
  path : s.getReg .x13 ≠ 0 → ∀ e < r, read128 t (pa s e) = (level H w s e).getD (posn s e ^^^ 1) 0

theorem Outer.atPC {H : Hash} {w : ℕ → ℕ → ℕ} {s t : MachineState} {k r : ℕ} (inv : Outer H w s k r t) (pc : Word) :
    Outer H w s k r (t.setPC pc) := ⟨inv.x25, inv.x27, inv.x13, inv.regs, inv.lv, inv.frame, inv.path⟩

theorem pa_succ (s : MachineState) (k : ℕ) : pa s (k+1) = pa s k + 16 := by
  change _ = (s.getReg .x13 + WN (16*k)) + WN 16
  rw [BitVec.add_assoc, wadd]; unfold pa; rw [Nat.mul_add, Nat.mul_one]

theorem pos_lt {s : MachineState} {w : ℕ → ℕ → ℕ} (p : Pre w s) (nz : s.getReg .x13 ≠ 0)
    {k : ℕ} (hk : k ≤ hh s) : posn s k < count s k := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]; exact (p.path nz).2.2.2

theorem recordPath {image : Image} (B : Blocks image) (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState)
    (p : Pre w s) {k : ℕ} (hk : k < hh s) (nz : s.getReg .x13 ≠ 0) (t : MachineState)
    (pc : t.pc = B.entry + 0xc) (inv : Outer H w s k k t) :
    ∃ u, Steps image t 9 9 u ∧ u.pc = B.entry + 0x30 ∧ Outer H w s k (k+1) u := by
  let j := posn s k ^^^ 1
  have sz := count_succ hk; have sz1 : 0 < count s (k+1) := Nat.two_pow_pos _
  have hj : j < count s k := Nat.xor_lt_two_pow (pos_lt p nz hk.le) (show 1 < count s k by omega)
  have lim := (count_le s k).trans (max_count p)
  have xx : t.getReg .x27 ^^^ 1 = WN j := by
    rw [inv.x27]; exact BitVec.ofNat_xor.symm
  have x13 : t.getReg .x13 = pa s k := inv.x13.trans (if_neg nz)
  obtain ⟨base, top, align, _⟩ := p.path nz
  have low := pa_nat p nz hk.le
  have high := hi_nat (a := pa s k) (by omega)
  have lv0 := lv_low j (by omega); have lv1 := lv_high j (by omega)
  have plus0 : pa s k + (0 : Word) = pa s k := add_zero _
  have obl : Oblig.all t oblP := by
    simp only [oblP, Oblig.all, Oblig.holds, Addr.eval, X4, E.eval, BinOp.eval, BitVec.reduceToNat,
      Nat.reduceMod, xx, dst_low, dst_high, x13, plus0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [accessValid, rangeValid, MEMORY_BYTES, low, high, lv0, lv1, decide_eq_true_eq, Bool.and_eq_true] <;> omega
  obtain ⟨u, st, pu, ux, rg, mm⟩ := B.path t pc obl
  simp only [x13, xx, dst_high, dst_low, plus0] at ux mm
  have unchanged (a : Word) (h0 : a.toNat ≠ (pa s k).toNat) (h1 : a.toNat ≠ (pa s k+8).toNat) :
      u.getMem a = t.getMem a := by
    rw [mm, if_neg (fun eq => h1 (congrArg BitVec.toNat eq)), if_neg (fun eq => h0 (congrArg BitVec.toNat eq))]
  refine ⟨u, st, pu, (rg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x25,
    (rg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27,
    ux.trans ((pa_succ s k).symm.trans (if_neg nz).symm), ?_, ?_, ?_, ?_⟩
  · intro r hr
    have rs : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
      simp [clob] at hr; tauto
    exact (rg r rs.1 rs.2.1 rs.2.2.1 rs.2.2.2.1 rs.2.2.2.2).trans (inv.regs r hr)
  · intro i hi; rw [← inv.lv i hi]; unfold read128
    have a0 := lv_low i (by omega); have a1 := lv_high i (by omega)
    rw [unchanged (lvAddr i+8) (by omega) (by omega), unchanged (lvAddr i) (by omega) (by omega)]
  · intro a ha
    have free : ¬ ((s.getReg .x13).toNat ≤ a.toNat ∧ a.toNat < (s.getReg .x13).toNat + 16 * hh s) :=
      fun inside => ha (Or.inr (Or.inr ⟨nz, inside⟩))
    exact (unchanged a (by omega) (by omega)).trans (inv.frame a ha)
  · intro _ e he
    by_cases eq : e = k
    · subst e; rw [← inv.lv j hj]; unfold read128
      have ne : pa s k ≠ pa s k+8 := fun eq => by have := congrArg BitVec.toNat eq; omega
      rw [mm, mm, if_pos rfl, if_neg ne, if_pos rfl]
    · have a0 := pa_nat p nz (show e ≤ hh s by omega); have a1 := hi_nat (a := pa s e) (by omega)
      rw [← inv.path nz e (by omega)]; unfold read128
      rw [unchanged (pa s e+8) (by omega) (by omega), unchanged (pa s e) (by omega) (by omega)]

theorem enterInner {image : Image} (B : Blocks image) (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState)
    (p : Pre w s) {k : ℕ} (hk : k < hh s) (t : MachineState) (pc : t.pc = B.entry + 8)
    (inv : Outer H w s k k t) :
    ∃ u, Reaches H image t u (3+pp s) (3+pp s) [] ∧ u.pc = B.entry + 0x38 ∧ Inner H w s k 0 u := by
  have branch := Rv.Steps.branch (B.pbr t pc) (show classify _ = some (.branch .eq .x13 .x0 0x28) from rfl) rfl
  simp only [CmpOp.eval, beq_iff_eq, show t.getReg .x0 = 0 from rfl, pc, B.pc8, B.pc8'] at branch
  have prep : ∃ v, Reaches H image t v (1+pp s) (1+pp s) [] ∧ v.pc = B.entry + 0x30 ∧ Outer H w s k (k+1) v := by
    by_cases nz : s.getReg .x13 = 0
    · have tz : t.getReg .x13 = 0 := inv.x13.trans (if_pos nz)
      rw [if_pos tz] at branch
      have iv := inv.atPC (B.entry + 0x30)
      refine ⟨_, (Reaches.of_steps branch).of_eq (by simp [pp,nz]) (by simp [pp,nz]) rfl, rfl,
        iv.x25, iv.x27, tz.trans (if_pos nz).symm, iv.regs, iv.lv, iv.frame, fun ne => (ne nz).elim⟩
    · have low := pa_nat p nz hk.le; have := (p.path nz).1
      have ne : t.getReg .x13 ≠ 0 := by
        rw [inv.x13, ptr, if_neg nz]; intro eq; rw [eq] at low; change 0 = _ at low; omega
      rw [if_neg ne] at branch
      obtain ⟨v, st, pv, iv⟩ := recordPath B H w s p hk nz _ rfl (inv.atPC (B.entry+0xc))
      exact ⟨v, ((Reaches.of_steps branch).trans (Reaches.of_steps st)).of_eq (by rw [pp, if_neg nz]) (by rw [pp, if_neg nz]) rfl, pv, iv⟩
  obtain ⟨v, rv, pv, iv⟩ := prep
  obtain ⟨u, st, pu, ux, uy, rg, mm⟩ := B.shift v pv
  have sh : (WN (posn s k) >>> 1) = WN (posn s (k+1)) := by
    have h0 : posn s k < 2^64 := (Nat.div_le_self ..).trans_lt (s.getReg .x27).isLt
    have h1 : posn s (k+1) < 2^64 := (Nat.div_le_self ..).trans_lt (s.getReg .x27).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt h0, toNat_ofNat_lt h1, Nat.shiftRight_eq_div_pow]
    simp only [posn, Nat.div_div_eq_div_mul, pow_succ, pow_one, pow_zero, one_mul]
  refine ⟨u, (rv.trans (Reaches.of_steps st)).of_eq (by omega) (by omega) rfl, pu,
    (rg _ (by decide) (by decide)).trans iv.x25, uy, ux.trans (?_ : v.getReg .x27 >>> 1 = _),
    (rg _ (by decide) (by decide)).trans iv.x13, ?_, ?_, fun a ha => (mm a).trans (iv.frame a ha),
    fun nz e he => (agrees128 mm _).trans (iv.path nz e he)⟩
  · rw [iv.x27, sh]
  · intro r hr
    exact (rg r (fun eq => hr (eq ▸ (by decide : Reg.x26 ∈ clob)))
      (fun eq => hr (eq ▸ (by decide : Reg.x27 ∈ clob)))).trans (iv.regs r hr)
  · intro j hj; simpa using (agrees128 mm _).trans (iv.lv j hj)

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE
