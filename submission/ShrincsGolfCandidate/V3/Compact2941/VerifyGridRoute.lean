import ShrincsGolfCandidate.V3.Compact2941.VerifyBars

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyGridRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
open VerifyBars
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Values where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  ab : Nat
  abc : Nat

def values (h : Colex.Highs) : Values :=
  let b := h.h0+h.h1+1
  let c := h.h0+h.h1+h.h2+2
  let d := h.h0+h.h1+h.h2+h.h3+3
  let ab := h.h0+b.choose 2
  ⟨h.h0,b,c,d,ab,ab+c.choose 3⟩

theorem bar_ranges (h : Colex.Highs) (fits : Colex.Fits h) :
    let v := values h
    let r := Colex.rank (Colex.bars h)
    3 ≤ v.d ∧ v.d < 58 ∧ v.d.choose 4 ≤ r ∧ r < (v.d+1).choose 4 ∧
    2 ≤ v.c ∧ v.c < 58 ∧ v.c.choose 3 ≤ v.abc ∧ v.abc < (v.c+1).choose 3 ∧
    1 ≤ v.b ∧ v.b < 58 ∧ v.b.choose 2 ≤ v.ab ∧ v.ab < (v.b+1).choose 2 ∧
    r-v.d.choose 4 = v.abc ∧ v.abc - v.c.choose 3 = v.ab ∧ v.ab - v.b.choose 2 = v.a := by
  intro v r
  have ab : v.a < v.b := by dsimp [v,values];omega
  have bc : v.b+1 ≤ v.c := by dsimp [v,values];omega
  have cd : v.c+1 ≤ v.d := by dsimp [v,values];omega
  have dfit : v.d < 58 := by
    change h.h3+(h.h2+(h.h1+(h.h0+0))) ≤54 at fits
    dsimp [v,values];omega
  have rb : v.ab < (v.b+1).choose 2 := by
    rw [Nat.choose_succ_succ']
    change v.a+v.b.choose 2 < v.b.choose 1 + v.b.choose 2
    simp only [Nat.choose_one_right]; omega
  have rc : v.abc < (v.c+1).choose 3 := by
    rw [Nat.choose_succ_succ']
    change v.ab+v.c.choose 3 < v.c.choose 2+v.c.choose 3
    have le := Nat.choose_le_choose 2 bc
    omega
  have sum : r = v.abc+v.d.choose 4 := Colex.rank_formula h
  have rd : r < (v.d+1).choose 4 := by
    rw [sum,Nat.choose_succ_succ']
    change v.abc + v.d.choose 4 < v.d.choose 3 + v.d.choose 4
    have le := Nat.choose_le_choose 3 cd
    omega
  have abVal : v.ab=v.a+v.b.choose 2 := rfl
  have abcVal : v.abc=v.ab+v.c.choose 3 := rfl
  exact ⟨by omega,dfit,by omega,rd,by omega,by omega,by omega,rc,by omega,by omega,
    by omega,rb,by omega,by omega,by omega⟩

theorem route (r : Nat) (hr : r<424270) (s : MachineState) (pc : s.pc=0x20d8) (rank : s.getReg .x27=W r) :
    let v := values (Colex.decode r)
    ∃ k c t, k ≤ 1900 ∧ c ≤ 3300 ∧ Steps VerifyImage.image s k c t ∧ t.pc=0x2168 ∧
      t.getReg .x26 = W v.d ∧ t.getReg .x25 = W v.c ∧ t.getReg .x24 = W v.b ∧ t.getReg .x27=W v.a ∧
      (∀ a,t.getMem a=s.getMem a) ∧
      ∀ reg, reg ∉ [.x5,.x6,.x7,.x24,.x25,.x26,.x27] → t.getReg reg = s.getReg reg := by
  intro v
  let h := Colex.decode r
  obtain ⟨fit,rr⟩ := Colex.decode_spec r hr
  obtain ⟨dmin,dmax,dlo,dhi,cmin,cmax,clo,chi,bmin,bmax,blo,bhi,s4,s3,s2⟩ := bar_ranges h fit
  change Colex.rank (Colex.bars h) = r at rr
  rw [rr] at dlo dhi s4
  change r-v.d.choose 4 = v.abc at s4
  change v.abc-v.c.choose 3 = v.ab at s3
  change v.ab-v.b.choose 2 = v.a at s2
  obtain ⟨k4,c4,t4,bk4,bc4,p4,pc4,b4,g4,f4⟩ :=
    VerifyBars.run .four r v.d hr dmax dmin dlo dhi s pc rank
  change t4.getReg .x27=W (r-v.d.choose 4) at g4
  rw [s4] at g4
  obtain ⟨k3,c3,t3,bk3,bc3,p3,pc3,b3,g3,f3⟩ :=
    VerifyBars.run .three v.abc v.c (by omega) cmax cmin clo chi t4 pc4 g4
  change t3.getReg .x27=W (v.abc-v.c.choose 3) at g3
  rw [s3] at g3
  obtain ⟨k2,c2,t2,bk2,bc2,p2,pc2,b2,g2,f2⟩ :=
    VerifyBars.run .two v.ab v.b (by omega) bmax bmin blo bhi t3 pc3 g3
  change t2.getReg .x27=W (v.ab-v.b.choose 2) at g2
  rw [s2] at g2
  refine ⟨_,_,t2,by omega,by omega,(p4.trans p3).trans p2,pc2,?_,?_,b2,g2,?_,?_⟩
  · exact (f2.2 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((f3.2 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans b4)
  · exact (f2.2 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans b3
  · intro a;exact (f2.1 a).trans ((f3.1 a).trans (f4.1 a))
  · intro reg right
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at right
    obtain ⟨x5,x6,x7,x24,x25,x26,x27⟩ := right
    exact (f2.2 _ x5 x6 x7 x27 x24).trans ((f3.2 _ x5 x6 x7 x27 x25).trans (f4.2 _ x5 x6 x7 x27 x26))
end ShrincsGolfCandidate.V3.Compact2941.VerifyGridRoute
