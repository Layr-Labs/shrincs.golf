import ShrincsGolfCandidate.V3.Compact2941.VerifyBlocks
import ShrincsGolfCandidate.V3.Compact2941.Colex

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyBars
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
inductive Degree | two | three | four deriving DecidableEq
def degree : Degree → Nat | .two => 2 | .three => 3 | .four => 4
def dst : Degree → Reg | .two => .x24 | .three => .x25 | .four => .x26
abbrev W := BitVec.ofNat 64
def start : Degree → Word | .two => 0x2138 | .three => 0x2108 | .four => 0x20d8
def Keep (d : Degree) (s t : MachineState) : Prop :=
  (∀ a, t.getMem a = s.getMem a) ∧
    ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x27 → r ≠ dst d → t.getReg r = s.getReg r

theorem keep_trans {d s t u} (h : Keep d s t) (g : Keep d t u) : Keep d s u :=
  ⟨fun a => (g.1 a).trans (h.1 a), fun r a b c e f => (g.2 r a b c e f).trans (h.2 r a b c e f)⟩
def initR : Degree → Result
  | .two => VerifyBlocks.init2.res
  | .three => VerifyBlocks.init3.res
  | .four => VerifyBlocks.init4.res
def cmpR : Degree → Result
  | .two => VerifyBlocks.cmp2.res
  | .three => VerifyBlocks.cmp3.res
  | .four => VerifyBlocks.cmp4.res
def iterR : Degree → Result
  | .two => VerifyBlocks.iter2.res
  | .three => VerifyBlocks.iter3.res
  | .four => VerifyBlocks.iter4.res
def exitR : Degree → Result
  | .two => VerifyBlocks.exit2.res
  | .three => VerifyBlocks.exit3.res
  | .four => VerifyBlocks.exit4.res
private theorem init_two_keep (s : MachineState) : Keep .two s ((initR .two).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem cmp_two_keep (s : MachineState) : Keep .two s ((cmpR .two).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem iter_two_keep (s : MachineState) : Keep .two s ((iterR .two).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem exit_two_keep (s : MachineState) : Keep .two s ((exitR .two).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem init_three_keep (s : MachineState) : Keep .three s ((initR .three).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem cmp_three_keep (s : MachineState) : Keep .three s ((cmpR .three).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem iter_three_keep (s : MachineState) : Keep .three s ((iterR .three).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem exit_three_keep (s : MachineState) : Keep .three s ((exitR .three).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem init_four_keep (s : MachineState) : Keep .four s ((initR .four).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem cmp_four_keep (s : MachineState) : Keep .four s ((cmpR .four).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem iter_four_keep (s : MachineState) : Keep .four s ((iterR .four).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
private theorem exit_four_keep (s : MachineState) : Keep .four s ((exitR .four).toState s) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro reg a b c e f
  cases reg <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl) | exact False.elim (e rfl) | exact False.elim (f rfl) | rfl
theorem regFrame (d : Degree) (s : MachineState) :
    Keep d s ((initR d).toState s) ∧ Keep d s ((cmpR d).toState s) ∧
    Keep d s ((iterR d).toState s) ∧ Keep d s ((exitR d).toState s) := by
  cases d
  · exact ⟨init_two_keep s,cmp_two_keep s,iter_two_keep s,exit_two_keep s⟩
  · exact ⟨init_three_keep s,cmp_three_keep s,iter_three_keep s,exit_three_keep s⟩
  · exact ⟨init_four_keep s,cmp_four_keep s,iter_four_keep s,exit_four_keep s⟩
def bracket (n k : Nat) (s : MachineState) (d : Degree) (r : Nat) :=
  s.getReg .x27 = W r ∧ s.getReg (dst d) = W n ∧
  s.getReg .x6 = W (n.choose k) ∧ s.getReg .x5 = W ((n+1).choose k)

theorem init (d : Degree) (s : MachineState) (pc : s.pc=start d) (r : Nat) (rank : s.getReg .x27=W r) :
    let t := (initR d).toState s
    Steps VerifyImage.image s 3 3 t ∧ t.pc = start d+12 ∧
    bracket (degree d-1) (degree d) t d r := by
  cases d
  · exact ⟨VerifyBlocks.init2_steps s pc,rfl,rank,rfl,rfl,rfl⟩
  · exact ⟨VerifyBlocks.init3_steps s pc,rfl,rank,rfl,rfl,rfl⟩
  · exact ⟨VerifyBlocks.init4_steps s pc,rfl,rank,rfl,rfl,rfl⟩
theorem test (d : Degree) (s : MachineState) (pc : s.pc=start d+12) :
    let t := (cmpR d).toState s
    Steps VerifyImage.image s 1 1 t ∧
    t.pc = (if BitVec.ult (s.getReg .x27) (s.getReg .x5) then start d+44 else start d+16) ∧
    ∀ reg, t.getReg reg = s.getReg reg := by
  cases d
  · exact ⟨VerifyBlocks.cmp2_steps s pc,rfl,fun reg => by cases reg <;> rfl⟩
  · exact ⟨VerifyBlocks.cmp3_steps s pc,rfl,fun reg => by cases reg <;> rfl⟩
  · exact ⟨VerifyBlocks.cmp4_steps s pc,rfl,fun reg => by cases reg <;> rfl⟩
private def denom : Degree → Word → Word
  | .two,n => n
  | .three,n => n + 0xffffffffffffffff#64
  | .four,n => n + 0xfffffffffffffffe#64

private theorem recurrence (d : Degree) (n : Fin 58) (live : degree d-1 ≤ n.val) :
    rv64_divu ((W ((n.val+1).choose (degree d))) * (W n.val + 2))
      (denom d (W n.val)) = W ((n.val+2).choose (degree d)) := by
  cases d
  · have hc : ∀ j : Fin 58, 1 ≤ j.val →
        rv64_divu (W ((j.val+1).choose 2) * (W j.val+2)) (denom .two (W j.val)) =
        W ((j.val+2).choose 2) := by decide +kernel
    exact hc n live
  · have hc : ∀ j : Fin 58, 2 ≤ j.val →
        rv64_divu (W ((j.val+1).choose 3) * (W j.val+2)) (denom .three (W j.val)) =
        W ((j.val+2).choose 3) := by decide +kernel
    exact hc n live
  · have hc : ∀ j : Fin 58, 3 ≤ j.val →
        rv64_divu (W ((j.val+1).choose 4) * (W j.val+2)) (denom .four (W j.val)) =
        W ((j.val+2).choose 4) := by decide +kernel
    exact hc n live
theorem bump (d : Degree) (s : MachineState) (pc : s.pc=start d+16)
    (n r : Nat) (h : bracket n (degree d) s d r) (hn : n<58) (live : degree d-1 ≤ n):
    let t := (iterR d).toState s
    Steps VerifyImage.image s 7 13 t ∧ t.pc=start d+12 ∧ bracket (n+1) (degree d) t d r := by
  obtain ⟨hr,hd,h6,h5⟩ := h
  have update := recurrence d ⟨n,hn⟩ live
  cases d
  · refine ⟨VerifyBlocks.iter2_steps s pc,rfl,hr,?_,h5,?_⟩
    · change s.getReg .x24 + 1 = W (n+1)
      rw [show s.getReg .x24 = W n from hd]
      exact ofNat64_add n 1
    · change rv64_divu (s.getReg .x5 * (s.getReg .x24 + 2)) (s.getReg .x24) = _
      rw [h5,show s.getReg .x24 = W n from hd]
      exact update
  · refine ⟨VerifyBlocks.iter3_steps s pc,rfl,hr,?_,h5,?_⟩
    · change s.getReg .x25 + 1 = W (n+1)
      rw [show s.getReg .x25 = W n from hd]
      exact ofNat64_add n 1
    · rw [Result.toState_getReg]
      simp only [iterR,VerifyBlocks.iter3.res,RegFile.get,E.eval,BinOp.eval]
      rw [h5,show s.getReg .x25 = W n from hd]
      exact update
  · refine ⟨VerifyBlocks.iter4_steps s pc,rfl,hr,?_,h5,?_⟩
    · change s.getReg .x26 + 1 = W (n+1)
      rw [show s.getReg .x26 = W n from hd]
      exact ofNat64_add n 1
    · rw [Result.toState_getReg]
      simp only [iterR,VerifyBlocks.iter4.res,RegFile.get,E.eval,BinOp.eval]
      rw [h5,show s.getReg .x26 = W n from hd]
      exact update
theorem finish (d : Degree) (s : MachineState) (pc : s.pc=start d+44)
    (n r : Nat) (h : bracket n (degree d) s d r) (lo : n.choose (degree d) ≤ r) :
    let t := (exitR d).toState s
    Steps VerifyImage.image s 1 1 t ∧ t.pc=start d+48 ∧
    t.getReg (dst d)=W n ∧ t.getReg .x27=W (r-n.choose (degree d)) := by
  obtain ⟨hr,hd,h6,_⟩ := h
  have diff : s.getReg .x27 - s.getReg .x6 = W (r-n.choose (degree d)) := by
    rw [hr,h6]
    obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le lo
    rw [eq,Nat.add_sub_cancel_left]
    unfold W
    rw [←ofNat64_add]
    simp
  cases d
  · exact ⟨VerifyBlocks.exit2_steps s pc,rfl,hd,diff⟩
  · exact ⟨VerifyBlocks.exit3_steps s pc,rfl,hd,diff⟩
  · exact ⟨VerifyBlocks.exit4_steps s pc,rfl,hd,diff⟩

private theorem test_lt (r n : Nat) (d : Degree) (hr : r<424270) (hn : n<58) :
    (W r).ult (W ((n+1).choose (degree d))) = decide (r < (n+1).choose (degree d)) := by
  have small : ∀ n : Fin 58, ∀ k : Fin 5, (n.val+1).choose k.val < 2^64 := by decide +kernel
  have dk : degree d < 5 := by cases d <;> decide
  rw [BitVec.ult_eq_decide,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r<2^64), Nat.mod_eq_of_lt (small ⟨n,hn⟩ ⟨_,dk⟩)]

theorem walk (d : Degree) (r b : Nat) (hr : r<424270) (endLt : b<58)
    (lower : b.choose (degree d) ≤ r) (upper : r < (b+1).choose (degree d))
    (delta n : Nat) (hdelta : n + delta=b) (live : degree d-1 ≤ n)
    (s : MachineState) (pc : s.pc=start d+12) (h : bracket n (degree d) s d r) :
    ∃ t, Steps VerifyImage.image s (8*delta+2) (14*delta+2) t ∧
      t.pc=start d+48 ∧ t.getReg (dst d)=W b ∧ t.getReg .x27=W (r-b.choose (degree d)) ∧ Keep d s t := by
  induction delta generalizing s n with
  | zero =>
    have nb : n=b := by omega
    subst n
    let t := (cmpR d).toState s
    obtain ⟨c,ct,regs⟩ := test d s pc
    have p : t.pc = start d+44 := by
      dsimp only [t]
      rw [ct,h.1,h.2.2.2,test_lt r b d hr endLt,if_pos (decide_eq_true upper)]
    have th : bracket b (degree d) t d r := ⟨(regs _).trans h.1,(regs _).trans h.2.1,
      (regs _).trans h.2.2.1,(regs _).trans h.2.2.2⟩
    obtain ⟨finish,fp,bar,rem⟩ := finish d t p b r th lower
    exact ⟨_,c.trans finish,fp,bar,rem,keep_trans (regFrame d s).2.1 (regFrame d t).2.2.2⟩
  | succ delta ih =>
    let t := (cmpR d).toState s
    obtain ⟨c,ct,regs⟩ := test d s pc
    have tested : (n+1).choose (degree d) ≤ r :=
      (Nat.choose_le_choose (degree d) (by omega : n+1 ≤ b)).trans lower
    have p : t.pc = start d+16 := by
      dsimp only [t]
      rw [ct,h.1,h.2.2.2,test_lt r n d hr (by omega),if_neg (by simp [Nat.not_lt_of_ge tested])]
    have th : bracket n (degree d) t d r := ⟨(regs _).trans h.1,(regs _).trans h.2.1,
      (regs _).trans h.2.2.1,(regs _).trans h.2.2.2⟩
    obtain ⟨bump,bp,post⟩ := bump d t p n r th (by omega) live
    obtain ⟨u,tail,up,bar,rem,keep⟩ := ih (n+1) (by omega) (by omega) _ bp post
    refine ⟨u, (c.trans (bump.trans tail)).of_eq (by omega) (by omega), up, bar, rem, ?_⟩
    exact keep_trans (regFrame d s).2.1 (keep_trans (regFrame d t).2.2.1 keep)

theorem run (d : Degree) (r b : Nat) (hr : r<424270) (endLt : b<58) (live : degree d-1 ≤ b)
    (lower : b.choose (degree d) ≤ r) (upper : r < (b+1).choose (degree d))
    (s : MachineState) (pc : s.pc=start d) (rank : s.getReg .x27=W r) :
    ∃ k c t, k ≤ 480 ∧ c ≤ 840 ∧ Steps VerifyImage.image s k c t ∧ t.pc=start d+48 ∧
      t.getReg (dst d)=W b ∧ t.getReg .x27=W (r-b.choose (degree d)) ∧ Keep d s t := by
  obtain ⟨initial,ip,ih⟩ := init d s pc r rank
  obtain ⟨t,tail,last,bars,rem,keep⟩ := walk d r b hr endLt lower upper
    (b - (degree d-1)) (degree d-1) (by omega) le_rfl _ ip ih
  refine ⟨_,_,t,?_,?_,initial.trans tail,last,bars,rem,keep_trans (regFrame d s).1 keep⟩ <;> omega

end ShrincsGolfCandidate.V3.Compact2941.VerifyBars
