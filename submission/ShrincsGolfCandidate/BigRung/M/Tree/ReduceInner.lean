import ShrincsGolfCandidate.BigRung.M.Tree.ReduceNode

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved NB read128)

set_option maxRecDepth 8192

abbrev count (s : MachineState) (k : ℕ) := 2 ^ (hh s - k)
abbrev level (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState) (k : ℕ) := lev H w (leavesOf s) k
abbrev pa (s : MachineState) (e : ℕ) := s.getReg .x13 + WN (16*e)

theorem count_le (s : MachineState) (k : ℕ) : count s k ≤ 2 ^ hh s :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

theorem max_count {s : MachineState} {w : ℕ → ℕ → ℕ} (p : Pre w s) : 2 ^ hh s ≤ 1024 :=
  Nat.pow_le_pow_right (by decide) p.h

theorem count_succ {s : MachineState} {k : ℕ} (hk : k < hh s) : count s k = 2 * count s (k+1) := by
  unfold count; rw [show hh s - k = (hh s - (k+1))+1 by omega, pow_succ, Nat.mul_comm]

theorem level_len (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState) {k : ℕ} (hk : k ≤ hh s) :
    (level H w s k).length = count s k := lev_length H w _ _ (by simp [leavesOf]) _ hk

theorem pa_nat {s : MachineState} {w : ℕ → ℕ → ℕ} (p : Pre w s) (h : s.getReg .x13 ≠ 0)
    {e : ℕ} (he : e ≤ hh s) : (pa s e).toNat = (s.getReg .x13).toNat + 16*e := by
  obtain ⟨_, up, _⟩ := p.path h
  rw [pa, BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem hi_nat {a : Word} (h : a.toNat + 8 < 2 ^ 64) : (a+8).toNat = a.toNat + 8 := by
  rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt h]

theorem agrees128 {s t : MachineState} (m : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    read128 t a = read128 s a := by simp only [read128, m]

theorem rangeAt {α : Type} (f : ℕ → α) (d : α) {j n : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem_range]

theorem reg_chain {s t u : MachineState} {rs : List Reg} (h1 : RegsPreserved s t rs)
    (h2 : RegsPreserved t u rs) : RegsPreserved s u rs := fun r hr => (h2 r hr).trans (h1 r hr)

theorem innerHead {image : Image} (B : Blocks image) (s : MachineState) (height k y : ℕ)
    (pc : s.pc = B.entry + 0x38) (hh10 : height ≤ 10) (hk : k < height) (byMax : y ≤ 1024)
    (x24 : (s.getReg .x24).toNat = height) (x25 : s.getReg .x25 = WN (k+1)) (x26 : s.getReg .x26 = WN y) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if y = 2^(height-(k+1)) then B.entry + 0xc0 else B.entry + 0x48) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨v, st, pv, v7, rg, mm⟩ := B.ihead s pc
  have sub : (s.getReg .x24 - s.getReg .x25).toNat % 64 = height-(k+1) := by
    rw [BitVec.toNat_sub, x24, x25, toNat_ofNat_lt (by omega)]; omega
  have bound : 2^(height-(k+1)) ≤ 1024 := Nat.pow_le_pow_right (by decide) (by omega : height-(k+1) ≤ 10)
  have cmp : (v.getReg .x26 == v.getReg .x7) = decide (y = 2^(height-(k+1))) := by
    rw [rg .x26 (by decide) (by decide), x26, v7, sub, Bool.beq_eq_decide_eq]
    congr 1; apply propext
    constructor
    · intro eq; have e := congrArg BitVec.toNat eq
      change (WN y).toNat = (WN (1 <<< (height-(k+1)))).toNat at e
      simpa only [Nat.shiftLeft_eq, Nat.one_mul, toNat_ofNat_lt (by omega : y < 2^64),
        toNat_ofNat_lt (by omega : 2^(height-(k+1)) < 2^64)] using e
    · intro eq; change WN y = WN (1 <<< (height-(k+1))); simp [Nat.shiftLeft_eq, eq]
  have br := Rv.Steps.branch (B.ibr v pv) (show classify _ = some (.branch .eq .x26 .x7 0x7c) from rfl) rfl
  simp only [CmpOp.eval, cmp, decide_eq_true_eq, pv, B.pc44, B.pc44'] at br
  exact ⟨_, st.trans br, rfl, rg, mm⟩

theorem Inner.copy {H : Hash} {w : ℕ → ℕ → ℕ} {s t u : MachineState} {k y : ℕ} (inv : Inner H w s k y t)
    (rg : ∀ r, r ≠ .x6 → r ≠ .x7 → u.getReg r = t.getReg r) (mm : ∀ a, u.getMem a = t.getMem a) :
    Inner H w s k y u where
  x25 := (rg _ (by decide) (by decide)).trans inv.x25
  x26 := (rg _ (by decide) (by decide)).trans inv.x26
  x27 := (rg _ (by decide) (by decide)).trans inv.x27
  x13 := (rg _ (by decide) (by decide)).trans inv.x13
  regs := fun r hr => (rg r (fun eq => hr (eq ▸ (by decide : Reg.x6 ∈ clob)))
    (fun eq => hr (eq ▸ (by decide : Reg.x7 ∈ clob)))).trans (inv.regs r hr)
  lv j hj := (agrees128 mm _).trans (inv.lv j hj)
  frame a ha := (mm a).trans (inv.frame a ha)
  path h e he := (agrees128 mm _).trans (inv.path h e he)

theorem stepInner {image : Image} (B : Blocks image) (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState)
    (p : Pre w s) {k y : ℕ} (hk : k < hh s) (hy : y < count s (k+1)) (t : MachineState)
    (pc : t.pc = B.entry + 0x38) (inv : Inner H w s k y t) :
    ∃ u, Reaches H image t u 38 167 [nodeQ w (k+1) (level H w s k) y] ∧
      u.pc = B.entry + 0x38 ∧ Inner H w s k (y+1) u := by
  have bound := max_count p; have len := count_le s k; have next := count_succ hk
  obtain ⟨v, st, pv, rg, mm⟩ := innerHead B t _ k y pc p.h hk (by omega)
    (congrArg BitVec.toNat (inv.regs .x24 (by decide))) inv.x25 inv.x26
  rw [if_neg (Nat.ne_of_lt hy)] at pv
  have iv := inv.copy rg mm
  have z (n : ℕ) (h : 232 ≤ n) (h' : n < 256) : v.getMem (WN n) = s.getMem (WN n) := by
    apply iv.frame
    change ¬ ((192 ≤ (WN n).toNat ∧ (WN n).toNat < 232) ∨ (8192 ≤ (WN n).toNat ∧ _) ∨ (_ ∧ _ ∧ _))
    rw [show (WN n).toNat = n from toNat_ofNat_lt (by omega)]; intro bad
    rcases bad with bad | bad | ⟨nz,lo,_⟩ <;> first | omega | (have := (p.path nz).1; omega)
  obtain ⟨u, run, pu, ux, ur, un, um⟩ := runNode B H v y pv (by omega) iv.x26
    ((z 232 (by decide) (by decide)).trans p.nb5) ((z 240 (by decide) (by decide)).trans p.nb6)
    ((z 248 (by decide) (by decide)).trans p.nb7)
  have nw : nodeWord v = mword s (k+1) y := by
    simp only [nodeWord, mword, iv.x25, iv.x26, iv.regs .x14 (by decide), iv.regs .x15 (by decide),
      iv.regs .x16 (by decide), iv.regs .x17 (by decide), toNat_ofNat_lt (by have := p.h; omega : k+1 < 2^64),
      Nat.mod_eq_of_lt (by have := p.h; omega : k+1 < 64)]
  have nq : nodeQuery (nodeWord v).toNat (read128 v (lvAddr (2*y))) (read128 v (lvAddr (2*y+1))) =
      nodeQ w (k+1) (level H w s k) y := by
    rw [nw, p.word _ _ (by omega) (by omega) hy, iv.lv (2*y) (show 2*y < count s k by omega),
      if_neg (by omega), iv.lv (2*y+1) (show 2*y+1 < count s k by omega), if_neg (by omega)]; rfl
  rw [nq] at run un
  have mem (a : Word) (ha : ¬ (192 ≤ a.toNat ∧ a.toNat < 232))
      (lo : a.toNat ≠ 8192 + 16*y) (hi : a.toNat ≠ 8200 + 16*y) : u.getMem a = v.getMem a :=
    um a ha (fun e => lo (e ▸ lv_low _ (by omega))) (fun e => hi (e ▸ lv_high _ (by omega)))
  refine ⟨u, (Reaches.of_steps st).trans run, pu, (ur _ (by decide)).trans iv.x25, ux,
    (ur _ (by decide)).trans iv.x27, (ur _ (by decide)).trans iv.x13, ?_, ?_, ?_, ?_⟩
  · exact reg_chain iv.regs (OTSKEY.regs_mono ur (by decide))
  · intro j hj
    by_cases eq : j = y
    · subst j; rw [if_pos (by omega), un, lev, up]
      have hlen := level_len H w s (Nat.le_of_lt hk)
      have idx : y < (level H w s k).length / 2 := by omega
      rw [rangeAt _ _ idx]
    · change j < count s k at hj
      have h0 := lv_low j (by omega); have h1 := lv_high j (by omega)
      have cp : read128 u (lvAddr j) = read128 v (lvAddr j) := by
        unfold read128; rw [mem (lvAddr j+8) (by omega) (by omega) (by omega), mem (lvAddr j) (by omega) (by omega) (by omega)]
      rw [cp, iv.lv j hj]; by_cases lt : j < y <;> simp [lt, show (j < y+1) ↔ j < y by omega]
  · intro a ha
    have nb : ¬ (NB.sub 0 40).contains a := fun e => ha (Or.inl e)
    have outside : ¬ (8192 ≤ a.toNat ∧ a.toNat < 8192 + 16 * 2 ^ hh s) := fun e => ha (Or.inr (Or.inl e))
    exact (mem a nb (by omega) (by omega)).trans (iv.frame a ha)
  · intro nz e he
    have hlo := (p.path nz).1; have hhi := (p.path nz).2.1
    have a0 := pa_nat p nz (show e ≤ hh s by omega); have a1 := hi_nat (a := pa s e) (by omega)
    change read128 u (pa s e) = _
    rw [← iv.path nz e he]; unfold read128
    rw [mem (pa s e+8) (by omega) (by omega) (by omega), mem (pa s e) (by omega) (by omega) (by omega)]

theorem innerLoop {image : Image} (B : Blocks image) (H : Hash) (w : ℕ → ℕ → ℕ) (s : MachineState)
    (p : Pre w s) {k : ℕ} (hk : k < hh s) (t : MachineState) (pc : t.pc = B.entry + 0x38)
    (inv : Inner H w s k 0 t) :
    ∃ u, Reaches H image t u (38*count s (k+1)+4) (167*count s (k+1)+4) (upQs w (k+1) (level H w s k)) ∧
      u.pc = B.entry + 0xc0 ∧ Inner H w s k (count s (k+1)) u := by
  have loop (n : ℕ) (hn : n ≤ count s (k+1)) : ∃ v, Reaches H image t v (38*n) (167*n)
      ((List.range n).map (nodeQ w (k+1) (level H w s k))) ∧ v.pc = B.entry + 0x38 ∧ Inner H w s k n v := by
    induction n with
    | zero => exact ⟨t, Reaches.refl t, pc, inv⟩
    | succ y ih =>
      obtain ⟨v, rv, pv, iv⟩ := ih (by omega)
      obtain ⟨u, ru, pu, iu⟩ := stepInner B H w s p hk (show y < _ by omega) v pv iv
      exact ⟨u, (rv.trans ru).of_eq (by omega) (by omega) (by simp [List.range_succ]), pu, iu⟩
  obtain ⟨v, rv, pv, iv⟩ := loop _ (Nat.le_refl _)
  obtain ⟨u, st, pu, rg, mm⟩ := innerHead B v _ k _ pv p.h hk ((count_le s _).trans (max_count p))
    (congrArg BitVec.toNat (iv.regs .x24 (by decide))) iv.x25 iv.x26
  rw [if_pos rfl] at pu
  have nlen : (level H w s k).length / 2 = count s (k+1) := by rw [level_len H w s (Nat.le_of_lt hk), count_succ hk]; omega
  exact ⟨u, (rv.trans (Reaches.of_steps st)).of_eq rfl rfl (by rw [upQs, nlen, List.append_nil]), pu, iv.copy rg mm⟩

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE
