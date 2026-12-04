import ShrincsGolfCandidate.BigRung.M.Tree.STreeMemory

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved read128 tailBit)
open OTSKEY (nl nw slot0 bit0 entryAddr xd nb)
open REDUCE (WN lvAddr)

def bonus (i : Fin LAYERS) (ch : Choice) (y : ℕ) := if y = machineSel ch then nl i*17 else 0

private theorem flagEq (x y : Word) : (if (x-y).ult 1 then (1:Word) else 0) = if x=y then 1 else 0 := by
  have flag : (x-y).ult 1 = true ↔ x = y :=
    BitVec.ult_iff_lt.trans ((BitVec.lt_one_iff (x := x-y) (by decide)).trans
      (BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])))
  simp only [flag]

structure LeafOut (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) (y : ℕ) (t u : MachineState) : Prop where
  opk : read128 u 200 = key H i s ch y
  regs : RegsPreserved t u temps
  cb48 : u.getMem 176 = 0
  cb56 : u.getMem 184 = 0
  frame : ∀ a, ¬ scratch i a → (y = machineSel ch → ¬ sigPart i a) → u.getMem a = t.getMem a
  record : y = machineSel ch → Recorded i s u (eval H (leaf i s ch y)).2

theorem callKey {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice)
    (p : Pre i ch s) (hrec : ch.isSome = true → B.ots.recOk) {y : ℕ} (hy : y < size i) (t : MachineState) (pc : t.pc = B.entry+0x24) (inv : Inv H i s ch y t) :
    ∃ u, Reaches H image t u (4+otsK i+bonus i ch y) (4+otsC i+bonus i ch y) (qtrace H (leaf i s ch y)) ∧
      u.pc = B.entry+0x34 ∧ LeafOut H i s ch y t u := by
  obtain ⟨v, st, pv, v4, v10, v16, rg, mm⟩ := B.callOts t pc
  have rg' : RegsPreserved t v temps := OTSKEY.regs_mono rg (by decide)
  have iv := inv.copy rg' mm
  have yb : y < 1024 := lt_of_lt_of_le hy (bounds i).2.1
  have fl : v.getReg .x16 = if y = machineSel ch then 1 else 0 := by
    rw [v16, flagEq, inv.x22, inv.x18]
    by_cases eq : y=machineSel ch
    · rw [eq, if_pos rfl, if_pos rfl]
    · rw [if_neg eq, if_neg (OTSKEY.ofNat_ne (by omega) (machineSel_lt p) eq)]
  have nf : v.getReg .x16 ≠ 0 ↔ y = machineSel ch := by
    rw [fl]; by_cases eq : y = machineSel ch <;> simp only [eq, if_true, if_false] <;> decide
  have tau := p.tau; rw [Nat.add_mul, Nat.one_mul] at tau
  have qlt : base i s+y < 2^40 := by unfold base; omega
  have qv : OTSKEY.q v = base i s+y := by
    rw [OTSKEY.q, v10, inv.x23, inv.x22, REDUCE.wadd, toNat_ofNat_lt (by omega)]
  have ds_eq : OTSKEY.digitsOf i v = if y=specSel ch then ch.map Prod.snd else none := by
    unfold OTSKEY.digitsOf
    cases ch with
    | none =>
      have ne : y ≠ machineSel none := by change y ≠ 18446744073709551615; omega
      rw [if_pos (not_not.mp (fun h => ne (nf.mp h)))]; simp
    | some pair =>
      obtain ⟨n,ds⟩ := pair
      by_cases eq : y=n
      · rw [if_neg (nf.mpr eq), show specSel (some (n,ds)) = n from rfl, if_pos eq]
        change some _ = some ds
        rw [(p.record n ds rfl).2.1]; congr 1; apply List.map_congr_left
        intro c hc; exact iv.xd hy.le (List.mem_range.mp hc)
      · have zero : v.getReg .x16 = 0 := not_not.mp (fun ne => eq (nf.mp ne))
        rw [if_pos zero, show specSel (some (n,ds)) = n from rfl, if_neg eq]
  have pre : OTSKEY.Pre i v := by
    refine ⟨by rw [iv.regs .x21 (by decide)]; exact iv.loaded p hy.le, qv ▸ qlt, iv.cb48, iv.cb56,
      fun j hj => (iv.unchangedNat hy.le _ (show 1232+8*j < 128 ∨ _ by right; right; omega)).trans (p.pbz j hj),
      by rw [v4]; exact B.even34, ?_⟩
    intro ne c hc; have eq := nf.mp ne
    cases ch with
    | none => change y = 2^64-1 at eq; omega
    | some pair => obtain ⟨n,ds⟩ := pair; rw [iv.xd hy.le hc]; exact (p.record n ds rfl).2.2 c hc
  have prog_eq : OTSKEY.prog i v = leaf i s ch y := by rw [OTSKEY.prog, leaf, iv.sk hy.le, qv, ds_eq]
  have hokv : v.getReg .x16 ≠ 0 → B.ots.recOk := by
    intro ne; have eq := nf.mp ne
    cases ch with
    | none => change y = 2^64-1 at eq; omega
    | some _ => exact hrec rfl
  obtain ⟨u, ru, pu, post⟩ := OTSKEY.contract B.ots H i v pv ⟨pre, hokv⟩
  have costFx : OTSKEY.fx v = if y=machineSel ch then 17 else 0 := by
    unfold OTSKEY.fx; by_cases eq : y = machineSel ch
    · rw [if_neg (nf.mpr eq), if_pos eq]
    · rw [if_pos (not_not.mp (fun ne => eq (nf.mp ne))), if_neg eq]
  have ck : OTSKEY.steps i v = otsK i+bonus i ch y := by
    simp only [OTSKEY.steps, OTSKEY.chainK, costFx, otsK, bonus]; split <;> ring
  have cc : OTSKEY.cycles i v = otsC i+bonus i ch y := by
    simp only [OTSKEY.cycles, OTSKEY.chainC, costFx, otsC, bonus]; split <;> ring
  simp only [ck,cc,prog_eq] at ru
  rw [v4] at pu
  have opk := post.opk; rw [prog_eq] at opk
  refine ⟨u, ((Reaches.of_steps st).trans ru).of_eq (by omega) (by omega) rfl, pu, opk,
    REDUCE.reg_chain rg' (OTSKEY.regs_mono post.regs (by decide)), post.cb48, post.cb56, ?_, ?_⟩
  · intro a ha sel
    have out : ¬ OTSKEY.Wr i v a := by
      change ¬ ((128 ≤ a.toNat ∧ a.toNat < 128+64) ∨ (832+0 ≤ a.toNat ∧ a.toNat < (832+0)+(16*nl i+16)) ∨
        (v.getReg .x16 ≠ 0 ∧ sigPart i a))
      unfold scratch at ha; intro bad; rcases bad with bad | bad | ⟨ne,bad⟩
      · omega
      · omega
      · exact sel (nf.mp ne) bad
    exact (post.frame a out (fun bad => ha (Or.inr (Or.inr bad)))).trans (mm a)
  · intro eq
    have before := iv.sigBefore hy.le eq.le
    have vs := post.slots (nf.mpr eq); have bits := post.bits (nf.mpr eq)
    rw [prog_eq] at vs bits
    exact ⟨vs, fun b hb => (bits b hb).trans (by rw [before.bits b hb])⟩

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
