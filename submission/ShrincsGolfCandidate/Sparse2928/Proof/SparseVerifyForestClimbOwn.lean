import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestClimbStart
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000

def keep (r:Reg) := !([Reg.x5,.x6,.x10,.x11,.x12,.x14,.x15,.x18,.x20,.x24,.x29,.x30,.x31].contains r)
def memOK (a:Word) := (a.toNat<dst ∨ dst+32≤a.toNat) ∧ (a.toNat<src ∨ src+64≤a.toNat)
structure Frame (s t:MachineState) : Prop where
  regs : ∀ r,keep r=true→t.getReg r=s.getReg r
  mem : ∀ a:Word,memOK a→t.getMem a=s.getMem a

theorem siteFrame (l : Fin 11) (j : Fin 4) (s : MachineState) (r:Reg) (ok:keep r=true) (three:s.getReg .x26=3) :
    (site l j s).getReg r=s.getReg r := by
  by_cases lower:l.val<10 <;> simp only [site,lower,if_true,if_false] <;> fin_cases j <;> cases r <;>
    first | cases (show false=true from ok) | exact three.symm | rfl

theorem physicallyReady (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (a:Word) (x:Node129) (h:Need s l j i a x) :
    let t:=ready l j s
    Frame s t ∧ t.getReg .x15=wn (allowance l j).val ∧ t.getReg .x18=wn (j.val+1) ∧
      t.getReg .x20=wn (2^28*j.val) ∧ t.getReg .x24=wn j.val := by
  intro t
  have cap:=(picked s l j h.pc h.before h.three h.row h.ten).choose_spec.2.2.2
  let m:=site l j s
  have lv:m.getReg .x24=wn j.val := by by_cases lo:l.val<10 <;> simp only [m,site,lo,if_true,if_false] <;> fin_cases j <;> rfl
  refine ⟨⟨?_,?_⟩,cap,?_,?_,lv⟩
  · intro r good
    have f: t.getReg r = m.getReg r := by
      have spm:m.getReg .x2=sp :=(siteFrame l j s _ (by decide) h.three).trans h.stack
      have z:m.getReg .x9=0xffe868 :=(siteFrame l j s _ (by decide) h.three).trans h.zeros
      cases r <;> first | cases (show false=true from good) | exact spm.symm | exact z.symm | rfl
    exact f.trans (siteFrame l j s r good h.three)
  · intro u o
    have f:=result_frame_outside_constants mine.res m src (src+64) u o.2 (by decide +kernel)
    have same:m.getMem u=s.getMem u :=by
      by_cases lo:l.val<10 <;> simp only [m,site,lo,if_true,if_false] <;> fin_cases j <;> rfl
    exact f.trans same
  · by_cases lo:l.val<10 <;> simp only [t,ready,site,lo,if_true,if_false] <;> fin_cases j <;> rfl
  · change (m.getReg .x24 <<< 28)=_
    rw [lv,VerifyForestEdge.shifted]

theorem reach (ans:Tape) (n:Nat) (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (a:Word) (x:Node129) (h:Need s l j i a x) :
    let cap:=(allowance l j).val
    let v:=VerifyForestChain.chainOn ans n l.val i.val j.val a 0 x cap
    ∃ t k c, Trace Images.verifyImage ans n s k c cap cap t ∧ k≤17+17*cap ∧ c≤17+146*cap ∧ t.pc=0x1ab0 ∧
      t.getReg .x30=v.1 ∧ t.getReg .x29=v.2.1 ∧ t.getReg .x31=topBit64 v.2.2 ∧ t.getReg .x15=wn cap ∧
      t.getReg .x18=wn (j.val+1) ∧ t.getReg .x20=wn (2^28*j.val) ∧ t.getReg .x24=wn j.val ∧ Frame s t := by
  intro cap v
  obtain ⟨k,pre,kb,pc,readySt⟩:=mine_steps s l j i a x h
  obtain ⟨pf,ca,pr,sh,lev⟩:=physicallyReady s l j i a x h
  have nz:=positive l j
  have z:cap-1+1=cap := by omega
  have prep : VerifyForestChain.State .own (ready l j s) l.val i.val j.val 0 (cap-1+1) a x := by rw [z];exact readySt
  have b:(allowance l j).val<12 :=(allowance l j).isLt
  obtain ⟨t,tr,done,vals,fr⟩:=VerifyForestChain.walk ans n .own (ready l j s) l.val i.val j.val 0 (cap-1) a x prep pc l.isLt i.isLt (by have:=j.isLt;omega) (by change 0+((allowance l j).val-1)+1≤11;omega)
  rw [z] at tr vals
  refine ⟨t,_,_,Trace.ordinary pre tr,by omega,by omega,done,vals.lowerWord,vals.upperWord,vals.topWord,
    (fr.regs _ (by decide)).trans ca,(fr.regs _ (by decide)).trans pr,(fr.regs _ (by decide)).trans sh,
    (fr.regs _ (by decide)).trans lev,⟨?_,?_⟩⟩
  · intro r kr
    have also : VerifyForestChain.keeps .own r=true := by cases r <;> first | cases (show false=true from kr) | rfl
    exact (fr.regs r also).trans (pf.regs r kr)
  · intro u ok
    have inp:u.toNat<src ∨ src+32≤u.toNat := by rcases ok.2 with h|h;exact Or.inl h;exact Or.inr (by omega)
    exact (fr.mem u ok.1 inp).trans (pf.mem u ok)

end ShrincsGolfCandidate.Sparse2928.VerifyForestClimb
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestClimb.reach
