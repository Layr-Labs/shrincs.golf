import ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks
import ShrincsGolfCandidate.Wct5.Machine.GridUnrankMath
import ShrincsGolfCandidate.Wct5.Machine.GridChoose

namespace ShrincsGolfCandidate.Wct5.Machine.GridVerifyLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.CounterGrid
open Rv Helpers Images GridVerifyBlocks GridUnrankMath

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def clob : List Reg := [.x7,.x10,.x11,.x12,.x20,.x21,.x22,.x23]

private structure Run (s t : MachineState) (budget : Nat) : Prop where
  path : ∃ n c, Steps verifyImage s n c t ∧ n ≤ budget ∧ c ≤ budget
  regs : RegsPreserved clob s t
  mem : ∀ a, t.getMem a = s.getMem a

private theorem Run.trans {s t u : MachineState} {n m : Nat} (h : Run s t n) (g : Run t u m) :
    Run s u (n+m) := by
  obtain ⟨k,c,hk,hc1,hc2⟩ := h.path
  obtain ⟨j,d,hj,hd1,hd2⟩ := g.path
  exact ⟨⟨k+j,c+d,hk.trans hj,by omega,by omega⟩,
    fun r hr => (g.regs r hr).trans (h.regs r hr), fun a => (g.mem a).trans (h.mem a)⟩

private theorem Run.mono {s t : MachineState} {n m : Nat} (h : Run s t n) (hle : n ≤ m) :
    Run s t m := by
  obtain ⟨k,c,hk,h1,h2⟩ := h.path
  exact ⟨⟨k,c,hk,le_trans h1 hle,le_trans h2 hle⟩,h.regs,h.mem⟩

private structure Data (s : MachineState) (a b k r : Nat) : Prop where
  acc : s.getReg .x20 = BitVec.ofNat 64 a
  bar : s.getReg .x21 = BitVec.ofNat 64 b
  index : s.getReg .x22 = BitVec.ofNat 64 k
  rank : s.getReg .x23 = BitVec.ofNat 64 r

private theorem choose_small (b k : Nat) (hb : b ≤ 131) (hk : k ≤ 5) : b.choose k < 2^64 := by
  have hbound : ∀ j : Fin 6, (131 : Nat).choose j.val < 2^64 := by
    intro j; rw [Nat.choose_eq_fast_choose]; fin_cases j <;> decide
  exact lt_of_le_of_lt (Nat.choose_le_choose k hb) (hbound ⟨k,by omega⟩)

private theorem word_dec (n : Nat) (h : 0 < n) :
    BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    change BitVec.ofNat 64 (n+1) + 18446744073709551615#64 = BitVec.ofNat 64 n
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide,
      BitVec.add_zero]

private theorem word_sub (n b : Nat) (hb : b ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 b = BitVec.ofNat 64 (n-b) := by
  rw [show n = n-b+b by omega] at ⊢
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
  simp

private theorem call_frame (s : MachineState) : RegsPreserved [.x7] s (callState s) :=
  SymState.regsPreserved (st := callSym.res.st) (by decide) s _
private theorem test_frame (s : MachineState) : RegsPreserved [] s (testState s) :=
  SymState.regsPreserved (st := testSym.res.st) (by decide) s _
private theorem miss_frame (s : MachineState) : RegsPreserved [.x21] s (missState s) :=
  SymState.regsPreserved (st := missSym.res.st) (by decide) s _
private theorem found_frame (s : MachineState) : RegsPreserved clob s (foundState s) :=
  SymState.regsPreserved (st := foundSym.res.st) (by decide) s _

private theorem compare_spec (s : MachineState) (a b k r : Nat)
    (hp : s.pc=0x1830#64) (hd : Data s a b k r) (hb : b ≤ 131)
    (hk : 0 < k) (hk5 : k ≤ 5) (hr : r < 2^64) :
    ∃ t, Run s t 63 ∧ Data t a b k r ∧ t.getReg .x10 = BitVec.ofNat 64 (b.choose k) ∧
      t.pc = if b.choose k ≤ r then 0x1840#64 else 0x1838#64 := by
  have hf := call_frame s
  obtain ⟨v,n,c,hstep,hn,hc,hvp,hval,hregs,hmem⟩ := GridChoose.choose_spec GridChoose.verifyCodeAt
    (callState s) rfl b k (by omega) hk hk5
    ((hf .x21 (by decide)).trans hd.bar) ((hf .x22 (by decide)).trans hd.index)
  have link : (callState s).getReg .x7 = 0x1834#64 := by
    simp only [callState,Result.toState_getReg,callSym.res,RegFile.get,E.eval]
  have hpc : v.pc = 0x1834#64 := by rw [hvp,link]; decide
  have htest := test_frame v
  have hmain : RegsPreserved [.x7,.x10,.x11,.x12] s (testState v) := by
    intro q hq
    exact (htest q (by simp)).trans ((hregs q (by simp at hq ⊢; tauto)).trans (hf q (by simp at hq ⊢; tauto)))
  have hacc := (hmain .x20 (by decide)).trans hd.acc
  have hbar := (hmain .x21 (by decide)).trans hd.bar
  have hidx := (hmain .x22 (by decide)).trans hd.index
  have hvr := ((hregs .x23 (by decide)).trans (hf .x23 (by decide))).trans hd.rank
  have hvn := choose_small b k hb hk5
  refine ⟨testState v, ⟨⟨1+n+1,1+c+1,((callSteps s hp).trans hstep).trans (testSteps v hpc),by omega,by omega⟩,
    hmain.mono (by decide),fun x => ?_⟩,⟨hacc,hbar,hidx,(htest .x23 (by simp)).trans hvr⟩,
    (htest .x10 (by simp)).trans hval,?_⟩
  · change v.getMem x = s.getMem x
    exact hmem x
  · change (if !(BitVec.ult (v.getReg .x23) (v.getReg .x10)) then _ else _) = _
    rw [hvr,hval]
    simp only [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hvn,E.eval]
    by_cases hh : b.choose k ≤ r
    · simp [hh,Nat.not_lt.mpr hh]
    · simp [hh,Nat.lt_of_not_ge hh]

private theorem miss_spec (s : MachineState) (a b k r : Nat) (hp : s.pc=0x1838#64)
    (hd : Data s a b k r) (hb : 0 < b) :
    Run s (missState s) 2 ∧ (missState s).pc = 0x1830#64 ∧ Data (missState s) a (b-1) k r := by
  have hf := miss_frame s
  refine ⟨⟨⟨2,2,missSteps s hp,le_rfl,le_rfl⟩,hf.mono (by decide),fun _ => rfl⟩,rfl,
    ⟨(hf .x20 (by decide)).trans hd.acc,?_,(hf .x22 (by decide)).trans hd.index,
     (hf .x23 (by decide)).trans hd.rank⟩⟩
  change s.getReg .x21 + 18446744073709551615#64 = _
  rw [hd.bar,word_dec b hb]

/-- Scan down to the maximal feasible bar. The bound charges one call per candidate. -/
private theorem scan_spec (a k bound r : Nat) (hk5 : k+1 ≤ 5)
    (hr : r < (bound+(k+1)).choose (k+1)) (hr64 : r < 2^64) :
    ∀ b (s : MachineState), bar k bound r ≤ b → b ≤ bound+k → b ≤ 131 →
      s.pc = 0x1830#64 → Data s a b (k+1) r →
      ∃ t, Run s t (65*(b+1-bar k bound r)) ∧ t.pc = 0x1840#64 ∧ Data t a (bar k bound r) (k+1) r ∧
        t.getReg .x10 = BitVec.ofNat 64 ((bar k bound r).choose (k+1)) := by
  intro b
  induction b with
  | zero =>
    intro s hmin hmax hb hp hd
    have heq : 0 = bar k bound r := by omega
    have hfit := (scan_accept_iff k bound r 0 hr hmin hmax).mpr heq
    obtain ⟨t,hh,ht,hv,hp'⟩ := compare_spec s a 0 (k+1) r hp hd hb (by omega) hk5 hr64
    exact ⟨t,hh.mono (by omega),by simpa [hfit] using hp',heq ▸ ht,heq ▸ hv⟩
  | succ b ih =>
    intro s hmin hmax hb hp hd
    obtain ⟨t,hh,ht,hv,hp'⟩ := compare_spec s a (b+1) (k+1) r hp hd hb (by omega) hk5 hr64
    by_cases hfit : (b+1).choose (k+1) ≤ r
    · have heq := (scan_accept_iff k bound r (b+1) hr hmin hmax).mp hfit
      exact ⟨t,hh.mono (by omega),by simpa [hfit] using hp',heq ▸ ht,heq ▸ hv⟩
    · obtain ⟨hmiss,hpm,hdm⟩ := miss_spec t a (b+1) (k+1) r (by simpa [hfit] using hp') ht (by omega)
      have hnext := (scan_step k bound r (b+1) hr hmin (by omega)).2
      obtain ⟨u,hu,hpu,hdu,hlu⟩ := ih (missState t) (by omega) (by omega) (by omega) hpm hdm
      exact ⟨u,((hh.trans hmiss).trans hu).mono (by omega),hpu,hdu,hlu⟩

private theorem found_spec (s : MachineState) (a b k r v : Nat)
    (hp : s.pc = 0x1840#64) (hd : Data s a b (k+1) r) (h10 : s.getReg .x10 = BitVec.ofNat 64 v)
    (hb : b ≤ 131) (hk : k < 5) (hv : v ≤ r) :
    Run s (foundState s) 6 ∧
    (foundState s).pc = (if k = 0 then 0x1858#64 else 0x1830#64) ∧
    (foundState s).getReg .x20 = BitVec.ofNat 64 (a*256+b) ∧
    (0 < b → (foundState s).getReg .x21 = BitVec.ofNat 64 (b-1)) ∧
    (foundState s).getReg .x22 = BitVec.ofNat 64 k ∧
    (foundState s).getReg .x23 = BitVec.ofNat 64 (r-v) := by
  have hdec : s.getReg .x22 + 18446744073709551615#64 = BitVec.ofNat 64 k := by
    rw [hd.index,word_dec (k+1) (by omega)]; rfl
  refine ⟨⟨⟨6,6,foundSteps s hp,le_rfl,le_rfl⟩,found_frame s,fun _ => rfl⟩,?_,?_,?_,hdec,?_⟩
  · simp only [foundState,Result.toState_pc,foundSym.res,E.eval,CmpOp.eval,BinOp.eval,hdec]
    by_cases h : k = 0
    · subst k; rfl
    · have hne : BitVec.ofNat 64 k ≠ 0#64 := by
        intro eq; have e := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)] at e
        omega
      simp [h,hne]
  · change (s.getReg .x20 <<< 8 ||| s.getReg .x21) = _
    rw [hd.acc,hd.bar,append_word a b (by omega)]
  · intro hb'
    change s.getReg .x21 + 18446744073709551615#64 = _
    rw [hd.bar,word_dec b hb']
  · change s.getReg .x23 - s.getReg .x10 = _
    rw [hd.rank,h10,word_sub r v hv]

/-- A bar is consumed at each stage, and the remaining stages start below it.
    Charging to the decreasing upper candidate accounts for all calls across all five stages. -/
private theorem stages (k : Nat) :
    ∀ (a bound r : Nat) (s : MachineState), 0 < k → k ≤ 5 → bound+k ≤ 132 →
      r < (bound+k).choose k → r < 2^64 → s.pc = 0x1830#64 → Data s a (bound+k-1) k r →
      ∃ t, Run s t (72*(bound+k)) ∧ t.pc = 0x1858#64 ∧
        t.getReg .x20 = BitVec.ofNat 64 (appendBars a (bars k bound r)) := by
  induction k with
  | zero => intro a bound r s hk; omega
  | succ k ih =>
    intro a bound r s _ hk hbound hr hr64 hp hd
    let b := bar k bound r
    have hb := stage_spec k bound r hr
    change k ≤ b ∧ b ≤ bound+k ∧ b.choose (k+1) ≤ r ∧ r-b.choose (k+1) < b.choose k at hb
    obtain ⟨t,hscan,ht,htd,htv⟩ := scan_spec a k bound r hk hr hr64 (bound+k) s
      hb.2.1 le_rfl (by omega) hp (by simpa using hd)
    obtain ⟨hf,hpcf,hacc,hbar,hidx,hrank⟩ := found_spec t a b k r (b.choose (k+1)) ht htd htv
      (by omega) (by omega) hb.2.2.1
    change Run s t (65*(bound+k+1-b)) at hscan
    change _ = BitVec.ofNat 64 (a*256+b) at hacc
    by_cases hz : k = 0
    · subst k
      exact ⟨foundState t,(hscan.trans hf).mono (by omega),by simpa using hpcf,hacc⟩
    · have heq : b-k+k = b := Nat.sub_add_cancel hb.1
      have hbb : 0 < b := by omega
      obtain ⟨u,hu,hpu,hau⟩ := ih (a*256+b) (b-k) (r-b.choose (k+1)) (foundState t)
        (by omega) (by omega) (by omega) (by simpa only [heq] using hb.2.2.2)
        (by omega) (by simpa [hz] using hpcf)
        ⟨hacc,by rw [heq]; exact hbar hbb,hidx,hrank⟩
      exact ⟨u,((hscan.trans hf).trans hu).mono (by omega),hpu,hau⟩

/-- Exact RV64 simulation of all five iterations, preserving memory and non-clobbered registers. -/
theorem loop_spec (s : MachineState) (r : Nat) (hp : s.pc = 0x1830#64) (hr : r < 309319296)
    (h21 : s.getReg .x21 = 131#64) (h22 : s.getReg .x22 = 5#64) (h20 : s.getReg .x20 = 0#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 r) :
    ∃ (t : MachineState) (steps cycles : Nat), Steps verifyImage s steps cycles t ∧ steps ≤ 9504 ∧
      cycles ≤ 9504 ∧ t.pc = 0x1858#64 ∧ t.getReg .x20 = BitVec.ofNat 64 (appendBars 0 (bars 5 127 r)) ∧
      RegsPreserved clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,ht,hpc,hreg⟩ := stages 5 0 127 r s (by decide) (by decide) (by decide)
    (by simpa only [show (127+5).choose 5 = 309319296 by rw [Nat.choose_eq_fast_choose]; decide] using hr)
    (by omega) hp ⟨h20,h21,h22,h23⟩
  obtain ⟨n,c,hs,hn,hc⟩ := ht.path
  exact ⟨t,n,c,hs,hn,hc,hpc,hreg,ht.regs,ht.mem⟩

end ShrincsGolfCandidate.Wct5.Machine.GridVerifyLoop
