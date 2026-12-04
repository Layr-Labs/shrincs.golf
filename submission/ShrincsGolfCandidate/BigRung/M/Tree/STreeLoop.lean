import ShrincsGolfCandidate.BigRung.M.Tree.STreeOts

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved read128 tailBit)
open OTSKEY (nl nw slot0 bit0 entryAddr xd nb)
open REDUCE (WN lvAddr)

theorem stepLeaf {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) (hRecord : machineSel ch < size i → OTSKEY.HasRecorder B.ots)
    (p : Pre i ch s) {y : ℕ} (hy : y < size i) (t : MachineState) (pc : t.pc = B.entry+0x14) (inv : Inv H i s ch y t) :
    ∃ z, Reaches H image t z (17+otsK i+bonus i ch y) (17+otsC i+bonus i ch y) (qtrace H (leaf i s ch y)) ∧
      z.pc = B.entry+0x14 ∧ Inv H i s ch (y+1) z := by
  obtain ⟨v, st, pv, iv⟩ := testLeaf B H i s ch p hy.le t pc inv
  rw [if_neg hy.ne] at pv
  obtain ⟨u, ru, pu, out⟩ := callKey B H i s ch hRecord p hy v pv iv
  have yb : y < 1024 := lt_of_lt_of_le hy (bounds i).2.1
  obtain ⟨z, stz, pz, zx, rg, written, mem⟩ := saveLeaf B u yb pu ((out.regs _ (by decide)).trans iv.x22)
  have lb := (bounds i).2.2.1; have ub := (bounds i).2.2.2.1; have nl24 := (bounds i).2.2.2.2.2
  have lvsafe (a : Word) (ha : 8192 ≤ a.toNat) : ¬ scratch i a ∧ ¬ sigPart i a := by
    simp only [scratch, sigPart]; omega
  have sigsafe (a : Word) (ha : sigPart i a) : 2048 ≤ a.toNat ∧ a.toNat < 5360 ∧ ¬ scratch i a := by
    simp only [sigPart, scratch] at ha ⊢; omega
  have zeq : SigEq i u z := sigEqOf (fun a ha => mem a (by have := sigsafe a ha; omega) (by have := sigsafe a ha; omega))
  refine ⟨z, (((Reaches.of_steps st).trans ru).trans (Reaches.of_steps stz)).of_eq (by omega) (by omega) (by simp),
    pz, (rg _ (by decide)).trans ((out.regs _ (by decide)).trans iv.x18),
    (rg _ (by decide)).trans ((out.regs _ (by decide)).trans iv.x19), zx,
    (rg _ (by decide)).trans ((out.regs _ (by decide)).trans iv.x23),
    REDUCE.reg_chain (REDUCE.reg_chain iv.regs (OTSKEY.regs_mono out.regs (by decide))) (OTSKEY.regs_mono rg (by decide)),
    ?_, ?_, (mem 176 (by change 176 ≠ _; omega) (by change 176 ≠ _; omega)).trans out.cb48,
    (mem 184 (by change 184 ≠ _; omega) (by change 184 ≠ _; omega)).trans out.cb56, ?_⟩
  · intro j hj; by_cases eq : j=y
    · subst j; exact written.trans out.opk
    · have h0 := REDUCE.lv_low j (by omega); have h1 := REDUCE.lv_high j (by omega)
      have prior (a : Word) (ha : 8192 ≤ a.toNat) (hn : a.toNat ≠ 8192+16*y) (hn' : a.toNat ≠ 8200+16*y) :=
        (mem a hn hn').trans (out.frame a (lvsafe a ha).1 (fun _ => (lvsafe a ha).2))
      rw [← iv.lv j (by omega)]; unfold read128
      rw [prior (lvAddr j+8) (by omega) (by omega) (by omega), prior (lvAddr j) (by omega) (by omega) (by omega)]
  · intro a ha
    simp only [LeafWr, lvPrefix, not_or] at ha
    rw [mem a (by omega) (by omega), out.frame a ha.1 (fun eq hs => ha.2.2 ⟨by omega,hs⟩)]
    apply iv.frame
    rintro (hs | ⟨lo,hi⟩ | ⟨lt,hs⟩)
    · exact ha.1 hs
    · exact ha.2.1 ⟨lo, by omega⟩
    · exact ha.2.2 ⟨by omega, hs⟩
  · intro seen; by_cases eq : y=machineSel ch
    · rw [← eq]; exact (out.record eq).move zeq
    · have veq : SigEq i v u := sigEqOf (fun a ha => out.frame a (sigsafe a ha).2.2 (fun hh => (eq hh).elim))
      exact ((iv.recorded (by omega)).move veq).move zeq

theorem leafCost_succ (i : Fin LAYERS) (ch : Choice) (cost y : ℕ) :
    leafCost i ch cost y + (17+cost+bonus i ch y) = leafCost i ch cost (y+1) := by
  simp only [leafCost, bonus, Nat.mul_succ]
  by_cases eq : y = machineSel ch <;> by_cases lt : machineSel ch < y <;>
    simp [eq,lt,show (machineSel ch < y+1) ↔ machineSel ch < y ∨ y = machineSel ch by omega] <;> omega

theorem runLeaves {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) (hRecord : machineSel ch < size i → OTSKEY.HasRecorder B.ots)
    (p : Pre i ch s) (pc : s.pc = B.entry) : ∃ t,
      Reaches H image s t (5+leafCost i ch (otsK i) (size i)+4) (5+leafCost i ch (otsC i) (size i)+4)
        ((List.range (size i)).flatMap (fun y => qtrace H (leaf i s ch y))) ∧ t.pc = B.entry+0x58 ∧ Inv H i s ch (size i) t := by
  obtain ⟨t, st, pt, tx18, tx19, tx23, tx22, rg, mm⟩ := B.init s pc (by rw [p.s5]; exact OTSKEY.entry_valid i 8 (by decide) (by decide))
  have tau := p.tau; rw [Nat.add_mul, Nat.one_mul] at tau
  have g : t.getReg .x23 = WN (base i s) := by
    rw [tx23, entry_height i s p.s5 p.loaded, toNat_ofNat_lt (by have := (bounds i).1; omega),
      Nat.mod_eq_of_lt (by have := (bounds i).1; omega)]
    apply eq_ofNat_of_toNat; rw [shl_toNat]; exact Nat.lt_of_le_of_lt (Nat.le_of_add_right_le tau) (by decide)
  have init : Inv H i s ch 0 t := ⟨tx18.trans p.selected, tx19.trans p.path, tx22, g, OTSKEY.regs_mono rg (by decide),
    fun _ hj => (Nat.not_lt_zero _ hj).elim, fun a _ => mm a, (mm _).trans p.cb48, (mm _).trans p.cb56,
    fun h => (Nat.not_lt_zero _ h).elim⟩
  have loop (n : ℕ) (hn : n ≤ size i) : ∃ u, Reaches H image s u (5+leafCost i ch (otsK i) n) (5+leafCost i ch (otsC i) n)
      ((List.range n).flatMap (fun y => qtrace H (leaf i s ch y))) ∧ u.pc = B.entry+0x14 ∧ Inv H i s ch n u := by
    induction n with
    | zero => exact ⟨t, (Reaches.of_steps st).of_eq (by simp [leafCost]) (by simp [leafCost]) rfl, pt, init⟩
    | succ y ih =>
      obtain ⟨v, rv, pv, iv⟩ := ih (by omega)
      obtain ⟨u, ru, pu, iu⟩ := stepLeaf B H i s ch hRecord p (show y < size i by omega) v pv iv
      exact ⟨u, (rv.trans ru).of_eq (by rw [Nat.add_assoc, leafCost_succ]) (by rw [Nat.add_assoc, leafCost_succ])
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]), pu, iu⟩
  obtain ⟨v, rv, pv, iv⟩ := loop _ (Nat.le_refl _)
  obtain ⟨u, st, pu, iu⟩ := testLeaf B H i s ch p (Nat.le_refl _) v pv iv
  rw [if_pos rfl] at pu
  exact ⟨u, (rv.trans (Reaches.of_steps st)).of_eq rfl rfl (List.append_nil _), pu, iu⟩

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
