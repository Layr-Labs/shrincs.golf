import ShrincsGolfCandidate.BigRung.M.Tree.SChildSplitBlocks

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved CB)

theorem widen {s t : MachineState} {small big : List Reg} (h : RegsPreserved s t small)
    (sub : small ⊆ big) : RegsPreserved s t big := fun r hr => h r (fun hm => hr (sub hm))

def optSave (yes : Bool) (slot bit : ℕ) (v : BitVec 129) (a old : Word) : Word :=
  if yes then savedWord slot bit v a old else old

def recClobbers : List Reg := [.x6,.x7,.x14,.x15,.x28,.x29,.x31]
def splitClobbers : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x28,.x29,.x30,.x31]

theorem recordChoice {image : Image} {last : ℕ} (B : SplitBlocks image last) (H : Hash) (s : MachineState)
    (yes : Bool) {slot bit w c p : ℕ} {v : BitVec 129} (pc : s.pc = B.entry + 12)
    (flag : s.getReg .x16 = word yes.toNat) (slotReg : s.getReg .x14 = word slot)
    (bitReg : s.getReg .x15 = word bit) (slotOk : SlotAddr (word slot)) (bitOk : bit < 256)
    (buf : cbWords s = buffer w c p v) :
    ∃ t, Reaches H image s t (1 + 18 * yes.toNat) (1 + 18 * yes.toNat) [] ∧ t.pc = B.entry + 28 ∧
      t.getReg .x14 = word (slot + 16 * yes.toNat) ∧ t.getReg .x15 = word (bit + yes.toNat) ∧
      cbWords t = cbWords s ∧ RegsPreserved s t recClobbers ∧
      ∀ a, t.getMem a = optSave yes slot bit v a (s.getMem a) := by
  have branch := B.choose s pc
  cases yes with
  | false =>
    rw [flag] at branch
    refine ⟨_, Reaches.of_steps branch, rfl, ?_, ?_, rfl, fun _ _ => rfl, fun _ => rfl⟩
    · simpa only [MachineState.getReg_setPC, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using slotReg
    · simpa only [MachineState.getReg_setPC, Bool.toNat_false, Nat.add_zero] using bitReg
  | true =>
    rw [flag] at branch
    let b := s.setPC (B.entry + 16)
    have rb : Reaches H image s b 1 1 [] := Reaches.of_steps branch
    obtain ⟨u, call, up, link, ur, um⟩ := B.callRec b rfl
    have us : u.getReg .x14 = word slot := (ur _ (by decide)).trans slotReg
    have ub : u.getReg .x15 = word bit := (ur _ (by decide)).trans bitReg
    have bval : REC.bit u = bit := by simp only [REC.bit, ub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64)]
    obtain ⟨r, recRun, rpc, rp⟩ := REC.contract B.recorder H u up ⟨us ▸ slotOk, bval ▸ bitOk, link ▸ B.evenRec⟩
    obtain ⟨t, adv, tpc, ts, tb, tr, tm⟩ := B.advance r (rpc.trans link)
    have rm := rec_words rp us ub bitOk ((cb_congr um).trans buf)
    have full : ∀ a, t.getMem a = savedWord slot bit v a (s.getMem a) := fun a => by rw [tm,rm,um]; rfl
    refine ⟨t, (((rb.trans (Reaches.of_steps call)).trans recRun).trans (Reaches.of_steps adv)).of_eq rfl rfl rfl,
      tpc, ?_, ?_, ?_, ?_, full⟩
    · rw [ts, rp.regs _ (by decide), us]; exact BitVec.ofNat_add_ofNat _ _
    · rw [tb, rp.regs _ (by decide), ub]; exact BitVec.ofNat_add_ofNat _ _
    · have eq : ∀ a : Word, a.toNat < 2048 → t.getMem a = s.getMem a := fun a ha => (full a).trans (saved_below slotOk bitOk ha ..)
      simp only [cbWords_eq, eq _ (by decide : (128 : Word).toNat < 2048), eq _ (by decide : (136 : Word).toNat < 2048),
        eq _ (by decide : (144 : Word).toNat < 2048), eq _ (by decide : (152 : Word).toNat < 2048),
        eq _ (by decide : (160 : Word).toNat < 2048), eq _ (by decide : (168 : Word).toNat < 2048),
        eq _ (by decide : (176 : Word).toNat < 2048), eq _ (by decide : (184 : Word).toNat < 2048)]
    · exact widen ((ur.trans rp.regs).trans tr) (by decide)

def splitProg (w c : ℕ) (v : BitVec 129) (last x : ℕ) (yes : Bool) : Prog (BitVec 129 × Option (BitVec 129)) := do
  let mid ← walk w c 0 v (last-x)
  let result ← walk w c (last-x) mid x
  pure (result, if yes then some mid else none)

theorem runSplit {image : Image} {last : ℕ} (B : SplitBlocks image last) (H : Hash) (s : MachineState)
    (yes : Bool) {slot bit w c x : ℕ} {v : BitVec 129} (pc : s.pc = B.entry) (lastOk : last < 256)
    (hw : w < 2^64) (hc : c < 256) (hx : x ≤ last) (dist : s.getReg .x17 = word x)
    (flag : s.getReg .x16 = word yes.toNat) (slotReg : s.getReg .x14 = word slot)
    (bitReg : s.getReg .x15 = word bit) (slotOk : SlotAddr (word slot)) (bitOk : bit < 256)
    (buf : cbWords s = buffer w c 0 v) :
    ∃ t, Reaches H image s t (14 + 15*last + 18*yes.toNat) (14 + 144*last + 18*yes.toNat)
      (qtrace H (splitProg w c v last x yes)) ∧ t.pc = B.entry + 36 ∧
      cbWords t = buffer w c last (eval H (splitProg w c v last x yes)).1 ∧
      t.getReg .x14 = word (slot + 16 * yes.toNat) ∧ t.getReg .x15 = word (bit + yes.toNat) ∧
      RegsPreserved s t splitClobbers ∧ ∀ a, ¬ CB.contains a →
        t.getMem a = optSave yes slot bit (eval H (walk w c 0 v (last-x))) a (s.getMem a) := by
  obtain ⟨f, init, fp, fc, fl, fr, fm⟩ := B.first s pc
  have count : STEPS.count f = last-x := by
    rw [STEPS.count, fc, dist, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨mid, run1, mp, post1, buf1⟩ := runWalk B.steps H f fp (by unfold STEPS.Pre; rw [fl]; exact B.evenFirst) hw hc (by omega) count ((cb_congr fm).trans buf)
  have before := fr.trans post1.regs
  obtain ⟨r, rr, rp, rs, rb, rc, regs, mem⟩ := recordChoice B H mid yes (mp.trans fl)
    ((before _ (by decide)).trans flag) ((before _ (by decide)).trans slotReg) ((before _ (by decide)).trans bitReg)
    slotOk bitOk buf1
  obtain ⟨g, setup, gp, gc, gl, gr, gm⟩ := B.second r rp
  have chain := ((before.trans regs).trans gr)
  have count2 : STEPS.count g = x := by
    rw [STEPS.count, gc, regs _ (by decide), before _ (by decide), dist, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t, run2, tp, post2, buf2⟩ := runWalk B.steps H g gp (by unfold STEPS.Pre; rw [gl]; exact B.evenSecond) hw hc (by omega)
    count2 ((cb_congr gm).trans (rc.trans buf1))
  have reach := (((((Reaches.of_steps init).trans run1).trans rr).trans (Reaches.of_steps setup)).trans run2)
  simp only [Nat.zero_add] at reach buf2
  refine ⟨t, reach.of_eq (by omega) (by omega) (by simp [splitProg]), tp.trans gl, ?_,
    (post2.regs _ (by decide)).trans ((gr _ (by decide)).trans rs),
    (post2.regs _ (by decide)).trans ((gr _ (by decide)).trans rb), widen (chain.trans post2.regs) (by decide), ?_⟩
  · simpa only [splitProg, eval_bind, eval_pure, Nat.sub_add_cancel hx] using buf2
  · intro a ha; rw [post2.frame a ha, gm, mem, post1.frame a ha, fm]

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.runSplit
