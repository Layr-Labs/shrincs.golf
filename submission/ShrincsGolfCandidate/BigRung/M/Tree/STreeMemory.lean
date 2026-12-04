import ShrincsGolfCandidate.BigRung.M.Tree.STree

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved read128 tailBit tailDw)
open OTSKEY (nl nw slot0 bit0 entryAddr xd nb)
open REDUCE (WN lvAddr)

def temps : List Reg := [.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x24,.x25,.x28,.x29,.x30,.x31]

structure SigEq (i : Fin LAYERS) (s t : MachineState) : Prop where
  slots : ∀ c < nl i, read128 t (WN (slot0 i+16*c)) = read128 s (WN (slot0 i+16*c))
  bits : ∀ b < 256, tailBit t b = tailBit s b

theorem sigEqOf {i : Fin LAYERS} {s t : MachineState} (mem : ∀ a, sigPart i a → t.getMem a = s.getMem a) : SigEq i s t := by
  obtain ⟨_,_,lb,ub,_,nl24⟩ := bounds i
  refine ⟨?_, ?_⟩
  · intro c hc
    have a0 : (WN (slot0 i+16*c)).toNat = slot0 i+16*c := toNat_ofNat_lt (by unfold pathStart at ub; omega)
    have a1 := REDUCE.hi_nat (a := WN (slot0 i+16*c)) (by unfold pathStart at ub; omega)
    unfold read128; rw [mem _ (Or.inl (show slot0 i ≤ (WN (slot0 i+16*c)+8).toNat ∧ _ by unfold pathStart; omega)),
      mem _ (Or.inl (show slot0 i ≤ (WN (slot0 i+16*c)).toNat ∧ _ by unfold pathStart; omega))]
  · intro b hb
    unfold tailBit tailDw
    have nat : (WN (Rv.TAIL.base+8*(b/64))).toNat = 5328+8*(b/64) := toNat_ofNat_lt (by change 5328+8*(b/64) < _; omega)
    rw [mem _ (Or.inr (show 5328 ≤ (WN (Rv.TAIL.base+8*(b/64))).toNat ∧ _ by omega))]

theorem Recorded.move {i : Fin LAYERS} {s t u : MachineState} {vs : List (BitVec 129)} (p : Recorded i s t vs)
    (same : SigEq i t u) : Recorded i s u vs :=
  ⟨fun c hc => (same.slots c hc).trans (p.slots c hc), fun b hb => (same.bits b hb).trans (p.bits b hb)⟩

theorem Inv.copy {H : Hash} {i : Fin LAYERS} {s t u : MachineState} {ch : Choice} {y : ℕ} (p : Inv H i s ch y t)
    (rg : RegsPreserved t u temps) (mm : ∀ a, u.getMem a = t.getMem a) : Inv H i s ch y u where
  x18 := (rg _ (by decide)).trans p.x18
  x19 := (rg _ (by decide)).trans p.x19
  x22 := (rg _ (by decide)).trans p.x22
  x23 := (rg _ (by decide)).trans p.x23
  regs := REDUCE.reg_chain p.regs (OTSKEY.regs_mono rg (by decide))
  lv j hj := (REDUCE.agrees128 mm _).trans (p.lv j hj)
  frame a ha := (mm a).trans (p.frame a ha)
  cb48 := (mm _).trans p.cb48
  cb56 := (mm _).trans p.cb56
  recorded seen := (p.recorded seen).move (sigEqOf (fun a _ => mm a))

theorem Inv.loaded {H : Hash} {i : Fin LAYERS} {s t : MachineState} {ch : Choice} {y : ℕ} (inv : Inv H i s ch y t)
    (p : Pre i ch s) (hy : y ≤ size i) : Image.ELoaded i t := by
  intro k hk h4 h5; rw [inv.frame _ (outside_leaf i ch y hy _ (Or.inr (Or.inr (Or.inr (by
    rw [toNat_ofNat_lt (show Rv.DATA.base+8*(12*i.val+k) < 2^64 by
      have := i.isLt; simp only [LAYERS] at this; simp [Rv.DATA]; omega)]
    change 24576 ≤ 16776288+8*(12*i.val+k); omega)))))]
  exact p.loaded k hk h4 h5

theorem Inv.unchangedNat {H : Hash} {i : Fin LAYERS} {s t : MachineState} {ch : Choice} {y : ℕ} (inv : Inv H i s ch y t)
    (hy : y ≤ size i) (a : ℕ) (ha : a < 128 ∨ (232 ≤ a ∧ a < 832) ∨ (1232 ≤ a ∧ a < 2048)) :
    t.getMem (WN a) = s.getMem (WN a) := by
  apply inv.frame; apply outside_leaf i ch y hy
  rw [show (WN a).toNat = a from toNat_ofNat_lt (by omega)]; tauto

theorem Inv.xd {H : Hash} {i : Fin LAYERS} {s t : MachineState} {ch : Choice} {y : ℕ} (inv : Inv H i s ch y t)
    (hy : y ≤ size i) {c : ℕ} (hc : c < nl i) : xd t c = xd s c := by
  have nl24 := (bounds i).2.2.2.2.2
  unfold OTSKEY.xd MachineState.getByte
  rw [M.Lib.align_eq, toNat_ofNat_lt (by omega : 1352+c < 2^64), inv.unchangedNat hy ((1352+c)/8*8) (by omega)]

theorem Inv.sk {H : Hash} {i : Fin LAYERS} {s t : MachineState} {ch : Choice} {y : ℕ} (inv : Inv H i s ch y t)
    (hy : y ≤ size i) : skOf t = skOf s := by
  unfold skOf; congr 2
  exact congrArg₂ List.cons (inv.unchangedNat hy 32 (by decide)) (congrArg₂ List.cons (inv.unchangedNat hy 40 (by decide))
    (congrArg₂ List.cons (inv.unchangedNat hy 48 (by decide)) (congrArg (fun v => [v]) (inv.unchangedNat hy 56 (by decide)))))

theorem Inv.sigBefore {H : Hash} {i : Fin LAYERS} {s t : MachineState} {ch : Choice} {y : ℕ} (inv : Inv H i s ch y t)
    (hy : y ≤ size i) (early : y ≤ machineSel ch) : SigEq i s t := by
  apply sigEqOf; intro a ha; apply inv.frame
  obtain ⟨_,_,lb,ub,_,nl24⟩ := bounds i
  simp only [LeafWr, sigPart, lvPrefix, scratch] at ha ⊢; omega

theorem testLeaf {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice)
    (p : Pre i ch s) {y : ℕ} (hy : y ≤ size i) (t : MachineState) (pc : t.pc = B.entry+0x14) (inv : Inv H i s ch y t) :
    ∃ v, Steps image t 4 4 v ∧ v.pc = (if y = size i then B.entry+0x58 else B.entry+0x24) ∧ Inv H i s ch y v := by
  have x21 := (inv.regs .x21 (by decide)).trans p.s5
  have em := entry_height i t x21 (inv.loaded p hy)
  have h := (bounds i).1; have n := (bounds i).2.1
  obtain ⟨v, st, pv, vx, rg, mm⟩ := B.head t pc (by rw [x21]; exact OTSKEY.entry_valid i 8 (by decide) (by decide))
  have vn : (v.getReg .x7).toNat = size i := by
    rw [vx, em, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega), shl_toNat]
    · simp [size]
    · simp only [BitVec.reduceToNat, one_mul]; exact Nat.lt_of_le_of_lt n (by decide)
  have cmp : (v.getReg .x22 = v.getReg .x7) ↔ y = size i := by
    rw [rg _ (by decide), inv.x22]; constructor
    · intro eq; have e := congrArg BitVec.toNat eq; rwa [toNat_ofNat_lt (by omega), vn] at e
    · intro eq; apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega), vn, eq]
  have br := Rv.Steps.branch (B.br v pv) (show classify _ = some (.branch .eq .x22 .x7 0x38) from rfl) rfl
  simp only [CmpOp.eval, beq_iff_eq, cmp, pv, B.outPC, B.bodyPC] at br
  exact ⟨_, st.trans br, rfl, inv.copy (OTSKEY.regs_mono rg (by decide)) mm⟩

theorem saveLeaf {image : Image} (B : Blocks image) (t : MachineState) {y : ℕ} (hy : y < 1024)
    (pc : t.pc = B.entry+0x34) (x22 : t.getReg .x22 = WN y) :
    ∃ u, Steps image t 9 9 u ∧ u.pc = B.entry+0x14 ∧ u.getReg .x22 = WN (y+1) ∧ RegsPreserved t u [.x6,.x7,.x22] ∧
      read128 u (lvAddr y) = read128 t 200 ∧ ∀ a, a.toNat ≠ 8192+16*y → a.toNat ≠ 8200+16*y → u.getMem a = t.getMem a := by
  have low := REDUCE.lv_low y hy.le; have high := REDUCE.lv_high y hy.le
  have obl : Oblig.all t storeObls := by
    simp only [storeObls, storeY, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.reduceToNat,
      Nat.reduceMod, x22, REDUCE.dst_low, REDUCE.dst_high]
    refine ⟨?_, M.Lib.ne_of_toNat_ne (by change 208 ≠ _; omega), ?_⟩ <;>
      simp only [accessValid, rangeValid, MEMORY_BYTES, low, high, Bool.and_eq_true, decide_eq_true_eq] <;> omega
  obtain ⟨u, st, pu, ux, rg, mm⟩ := B.store t pc obl
  simp only [x22, REDUCE.dst_low, REDUCE.dst_high] at ux mm
  refine ⟨u, st, pu, ux.trans (REDUCE.wadd y 1), rg, ?_, ?_⟩
  · have ne : lvAddr y ≠ lvAddr y+8 := fun e => by have := congrArg BitVec.toNat e; omega
    unfold read128; rw [mm, mm, if_pos rfl, if_neg ne, if_pos rfl]; rfl
  · intro a h0 h1
    have n0 : a ≠ lvAddr y := fun e => h0 ((congrArg BitVec.toNat e).trans low)
    have n1 : a ≠ lvAddr y+8 := fun e => h1 ((congrArg BitVec.toNat e).trans high)
    rw [mm, if_neg n1, if_neg n0]

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
