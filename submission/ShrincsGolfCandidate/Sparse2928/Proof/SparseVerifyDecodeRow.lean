import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRowLoop
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRowHead
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord VerifyDecodeDivide VerifyDecodeDivBlocks VerifyDecodeRowHead
open VerifyDecodeRowLoop (State keep rows writeAll)
open VerifyDecodePut (count outBase)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

def lastBit (a : Word) : Word := if (a+0xfffffffffffffff6#64).ult 1#64 then 1 else 0
private theorem vals : ∀ j : Fin 11,
    0xffeb6c#64+(W j.val)*20#64=W (outBase j) ∧ (lastBit (W j.val) ^^^ 5#64)= W (count j) ∧
    lastBit (W j.val)*204#64+0xfffe8a#64 =W (VerifyDecodeData.row (VerifyDecodeDigit.isLast j) 0) ∧
    2≤den j ∧ den j<2^31 ∧ amount j<17 ∧ 0<count j ∧ count j≤5 := by decide +kernel

def body (s : MachineState) := layout.res.toState (divide.res.toState s)

private theorem fixed_body (s : MachineState) : preserves s (body s) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

private theorem divFlag (s : MachineState) : (divide.res.toState s).getReg .x19=lastBit (s.getReg .x10) := by
  have e : divide.res.st.regs.get .x19=E.bin .sltu (.bin .add (.reg .x10) (.c 0xfffffffffffffff6#64)) (.c 1#64) := rfl
  rw [Result.toState_getReg,e];rfl

private theorem flags (s : MachineState) :
    (body s).getReg .x19=lastBit (s.getReg .x10) ^^^ 5#64 ∧
      (body s).getReg .x20=lastBit (s.getReg .x10)*s.getReg .x7+0xfffe8a#64 := by
  let t:=divide.res.toState s
  have h : t.getReg .x19=lastBit (s.getReg .x10) := divFlag s
  have h7 : t.getReg .x7=s.getReg .x7 := rfl
  constructor
  · exact (congrArg (fun x : Word => x ^^^ 5#64) h)
  · exact (congrArg₂ (fun x y : Word => x*y+0xfffe8a#64) h h7)

private theorem enter (s : MachineState) (j : Fin 11) (f : Fixed s) (x10:s.getReg .x10=W j.val)
    (x30:s.getReg .x30=W (amount j)) (rank : Nat)
    (r : (divide.res.toState s).getReg .x9=W rank) :
    State (body s) j 0 (amount j) rank := by
  obtain ⟨a,b,c,_⟩:=vals j
  constructor
  · rfl
  · exact r
  · exact x10
  · change s.getReg .x11+s.getReg .x10*s.getReg .x6=_
    rw [f.x11,x10,f.x6];exact a
  · rw [(flags s).1]
    rw [x10];exact b
  · rw [(flags s).2]
    rw [x10,f.x7];exact c
  · exact f.x28
  · exact x30

private theorem input_irrel {s t : MachineState} (regs : ∀ r : Reg,r∉[.x9,.x30] → t.getReg r=s.getReg r) :
    input t=input s := by
  unfold input;rw [regs .x18 (by decide),regs .x15 (by decide),regs .x17 (by decide),regs .x14 (by decide),
    regs .x16 (by decide),regs .x13 (by decide)]

private theorem output_irrel {s t : MachineState} (regs : ∀ r : Reg,keep r → t.getReg r=s.getReg r) :
    output t=output s := by
  unfold output;rw [regs .x31 (by decide),regs .x15 (by decide),regs .x17 (by decide),regs .x14 (by decide),
    regs .x16 (by decide),regs .x13 (by decide)]

def digits (j : Fin 11) (rank : Nat) := RankedWords.unrank (VerifyDecodeDigit.isLast j) 0 (amount j) rank (count j)

theorem row (s : MachineState) (j : Fin 11) (pc:s.pc=0x12c4) (x10:s.getReg .x10=W j.val)
    (f : Fixed s) (tab : VerifyDecodeData.Present s) :
    let n:=num (input s)
    ∃ k cost t, Steps Images.verifyImage s k cost t ∧ k≤700 ∧ cost≤700 ∧ t.pc=0x12b8 ∧
      t.mem=writeAll j 0 s.mem (digits j (n%den j)) ∧ num (output t)=n/den j ∧ t.getReg .x10=W j.val ∧
      preserves s t ∧ VerifyDecodeData.Present t := by
  intro n
  obtain ⟨d,a,p,co,apc,am,den0,sum0,regs⟩:=VerifyDecodeRowHead.begin s j pc f.x5 x10
  have fa : Fixed a := keep_fixed (fun r hr => regs r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at *;tauto)) f
  have xj := (regs .x10 (by decide)).trans x10
  obtain ⟨_,_,_,lo,hi,hsm,cpos,csmall⟩:=vals j
  obtain ⟨div,mid,above,r,mm⟩:=VerifyDecodeDivide.run a (den j) apc den0 lo hi fa.x12
  have pnum: num (input a)=n:=congrArg num (input_irrel regs)
  rw [pnum] at above r
  have b:=enter a j fa xj sum0 _ r
  have bm:(body a).mem=s.mem:=am
  have pres : VerifyDecodeData.Present (body a) := fun addr ha => (congrFun bm addr).trans (tab addr ha)
  have depart:=layout_steps _ mid
  have rk:=Nat.mod_lt n (show 0<den j by omega)
  obtain ⟨n',u,path,uc,done,um,unch,ut⟩:=rows (count j) (body a) j 0 (amount j) (n%den j) (Nat.zero_add _) cpos hsm (by omega) rfl b pres
  rw [bm] at um
  have fr : preserves s u := by
    intro rr hr
    refine (unch rr ?_).trans (((fixed_body a) rr hr).trans (regs rr ?_)) <;>
      simp only [keep,List.mem_cons,List.not_mem_nil,or_false,not_or] at * <;> tauto
  refine ⟨_,_,_,((p.trans div).trans depart).trans path,?_,?_,done,um,?_,(unch .x10 (by decide)).trans xj,fr,ut⟩
  · change d+35+9+n'≤700;omega
  · change d+71+15+n'≤700;omega
  · exact (congrArg num (output_irrel unch)).trans above
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRow
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeRow.row
