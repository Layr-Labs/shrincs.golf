import ShrincsGolfCandidate.BigRung.M.Tree.STreeFState
import ShrincsGolfCandidate.BigRung.M.Tree.SChildChains

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved read128)

def childCost (p : Params) (base n : ℕ) := base + if n = p.sel.val then 226 else 0
def loopCost (p : Params) (base n : ℕ) := (base + 16) * n + if p.sel.val < n then 226 else 0

theorem cost_succ (p : Params) (base n : ℕ) : loopCost p base n + (childCost p base n + 16) =
    loopCost p base (n+1) := by
  simp only [loopCost, childCost, Nat.mul_succ]; split_ifs <;> omega

theorem word_eq_iff {n m : ℕ} (hn : n < 2^64) (hm : m < 2^64) : word64 n = word64 m ↔ n=m := by
  refine ⟨fun h => ?_, congrArg word64⟩
  simpa only [toNat_ofNat_lt hn,toNat_ofNat_lt hm] using congrArg BitVec.toNat h

theorem select_flag {n m : ℕ} (hn : n < 2^64) (hm : m < 2^64) :
    ((word64 n - word64 m).ult 1 = true) ↔ n = m := by
  rw [← word_eq_iff hn hm]; generalize word64 n = x; generalize word64 m = y
  exact BitVec.ult_iff_lt.trans ((BitVec.lt_one_iff (x := x-y) (by decide)).trans
    (BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])))

theorem iteration {image : Image} (B : Blocks image) (H : Hash) (p : Params) (origin s : MachineState)
    (child : ChildCall B H p origin (childCost p 12918) (childCost p 114313)) {n : ℕ} (hn : n < 128)
    (head : Head B H p origin s n) : ∃ t,
      Reaches H image s t (childCost p 12918 n + 16) (childCost p 114313 n + 16) (qtrace H (p.leaf n)) ∧
      Head B H p origin t (n+1) := by
  have hs := p.sel.isLt
  obtain ⟨v, ac, vpc, vlink, vgc, vsel, vslot, vbit, vr, vm⟩ := B.call s (by simpa [hn.ne] using head.pc)
  obtain ⟨u, rc, upc, key, ur, um⟩ := child n hn v vpc (by rw [vlink]; exact B.evenChild)
    (by rw [vgc,head.base,head.count]; exact (BitVec.ofNat_add ..).symm)
    (by simp only [vsel,head.count,head.sel,select_flag (n := n) (m := p.sel.val) (by omega) (by omega)]) (vslot.trans head.slot) (vbit.trans head.bit)
    ((vr _ (by decide)).trans (head.regs _ (by decide)))
    (fun a h l d => (vm a).trans (input_of_frame hn.le head.frame a h l d))
  have preserved {r : Reg} (hu : r ∉ childClobbers) (hv : r ∉ [.x4,.x6,.x10,.x11,.x14,.x15]) :=
    (ur r hu).trans (vr r hv)
  have count := (preserved (r := .x21) (by decide) (by decide)).trans head.count
  obtain ⟨w, st, wpc, wc, w6, wr, wm⟩ := B.store u (upc.trans vlink) (store_ok hn count)
  obtain ⟨al,ah⟩ := store_addrs hn count
  obtain ⟨nl,nh⟩ := leaf_bounds hn
  have wc' : w.getReg .x21 = word64 (n+1) := by rw [wc,count]; exact (BitVec.ofNat_add ..).symm
  have br : (w.getReg .x21 = w.getReg .x6) ↔ n+1 = 128 := by rw [wc',w6]; exact word_eq_iff (by omega) (by decide)
  have carried {r : Reg} (hw : r ∉ [.x6,.x7,.x21]) (hu : r ∉ childClobbers) (hv : r ∉ [.x4,.x6,.x10,.x11,.x14,.x15]) :=
    (wr r hw).trans (preserved hu hv)
  have other (a : Word) (hl : a.toNat ≠ 8192+16*n) (hh : a.toNat ≠ 8200+16*n) : w.getMem a = u.getMem a := by
    rw [wm,al,ah,if_neg (fun eq => hh ((congrArg BitVec.toNat eq).trans nh)),
      if_neg (fun eq => hl ((congrArg BitVec.toNat eq).trans nl))]
  refine ⟨_, (((Reaches.of_steps ac).trans rc).trans (Reaches.of_steps st) |>.trans (Reaches.of_steps (branch B w wpc))).of_eq
    (by omega) (by omega) (by simp), ?_⟩
  refine ⟨?_,(carried (by decide) (by decide) (by decide)).trans head.sel,
    (carried (by decide) (by decide) (by decide)).trans head.base,wc',
    (carried (by decide) (by decide) (by decide)).trans head.slot,(carried (by decide) (by decide) (by decide)).trans head.bit,
    joinRegs (joinRegs (joinRegs head.regs (growRegs vr (by decide))) (growRegs ur (by decide))) (growRegs wr (by decide)),?_,?_⟩
  · change (if _ then _ else _) = _; simp only [br]; split <;> rfl
  · intro a hsc hp
    change w.getMem a = _; unfold Prefix at hp
    have prior : ¬ Prefix n a := by unfold Prefix; omega
    rw [other a (by omega) (by omega),um a hsc,vm,head.frame a hsc prior,expected_succ]
  · intro j hj; change read128 w (leafAddr j) = _
    by_cases eq : j=n
    · subst j; rw [← key]; unfold read128; rw [wm,wm,al,ah,if_pos rfl,if_neg (by
        intro eq; have h := congrArg BitVec.toNat eq; omega : leafAddr n ≠ leafAddr n + 8),if_pos rfl]; rfl
    · obtain ⟨jl,jh⟩ := leaf_bounds (n := j) (by omega)
      have prior (a : Word) (h : 8192 ≤ a.toNat) (l : a.toNat ≠ 8192+16*n) (r : a.toNat ≠ 8200+16*n) : w.getMem a = s.getMem a := by
        simp only [other _ l r,um a (no_scratch h),record_outside h,ite_self,vm]
      exact (read_congr _ (prior _ (by omega) (by omega) (by omega)) (prior _ (by omega) (by omega) (by omega))).trans (head.keys j (by omega))

theorem runChildren {image : Image} (B : Blocks image) (H : Hash) (p : Params) (origin : MachineState)
    (pc : origin.pc = B.entry) (tree : origin.getReg .x10 = word64 p.tree.val)
    (sel : origin.getMem (word64 (1288+8*p.tree.val)) = word64 p.sel.val)
    (child : ChildCall B H p origin (childCost p 12918) (childCost p 114313)) (n : ℕ) (hn : n ≤ 128) :
    ∃ t, Reaches H image origin t (13 + loopCost p 12918 n) (19 + loopCost p 114313 n) (qtrace H (p.leaves n)) ∧
      Head B H p origin t n := by
  have bound := p.tree.isLt
  have shift (k : ℕ) : word64 p.tree.val <<< k = word64 (p.tree.val * 2^k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,toNat_ofNat_lt (by omega),Nat.shiftLeft_eq]; rfl
  have addr : (origin.getReg .x10 <<< 3)+1288 = word64 (1288+8*p.tree.val) := by
    rw [tree,shift]; change word64 _ + word64 1288 = _; rw [← BitVec.ofNat_add]; congr 1; omega
  induction n with
  | zero =>
    obtain ⟨t, st, tp, _, ts, tb, tc, tl, ti, tr, tm⟩ := B.init origin pc (by rw [addr]; simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega)
    refine ⟨t,(Reaches.of_steps st).of_eq (by simp [loopCost]) (by simp [loopCost]) rfl,
      tp,by rw [ts,addr,sel],by rw [tb,tree,shift]; rfl,tc,?_,?_,growRegs tr (by decide),?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · rw [tl,tree]; change word64 _ * word64 288 + word64 2064 = _; rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; unfold Params.slots; omega
    · rw [ti,tree]; change word64 _ * word64 11 + word64 117 = _; rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; unfold Params.bits; omega
    · intro a _ _; simpa [expected] using tm a
  | succ n ih =>
    obtain ⟨s,run,head⟩ := ih (by omega)
    obtain ⟨t,step,out⟩ := iteration B H p origin s child (by omega) head
    refine ⟨t,(run.trans step).of_eq ?_ ?_ (SCHILD.batch_succ H p.leaf n).symm,out⟩ <;> rw [Nat.add_assoc,cost_succ]

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.runChildren
