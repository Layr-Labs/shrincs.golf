import ShrincsGolfCandidate.Caps2833.WirePackGroupsInvoke
import ShrincsGolfCandidate.Caps2833.WirePackGroupsArg4Digit

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local irreducible] suffix
theorem first_call (r : Bool) (m : Material) (valid : Valid r m) (sp : Nat) (bounds : GoodSp sp)
    (s : MachineState) (p : s.pc=0x2b7c#64) (bank : Bank (sp+32) 0 0 s)
    (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    ∃t k c top,Steps signImage s k c t ∧ c≤238 ∧ t.pc=finishPC 0 ∧ Bank (sp+32) top (suffix r m 4 36) t ∧
       sizeValue 0 t=W top ∧ RegsPreserved tailChanges s t ∧ MemEqOutside (stackFrame (sp+32)) s t := by
  let n:=Simplex.encode4 (coarse r m)
  let rv:=bucket r 3
  let d:=m.counters 3%rv
  have B := bounds_at valid 4 36 (by decide)
  have eql : n*rv+d=suffix r m 4 36 := by
    have H:=suffix_next r m 4 36 (by decide)
    rw [show 36+1=37 by decide,tail_start] at H;exact H
  have hn : n<F5Caps2833.Wire.Limbs.B := (bounds_at valid 4 37 (by decide)).2.2.trans (by decide : simplexRadix<F5Caps2833.Wire.Limbs.B)
  obtain ⟨floor,room,align⟩:=bounds
  obtain ⟨u,U,point,reg,mem⟩:=first_branch s p n hn f.countRank
  have fu:=fixed_keep f (reg.mono (by decide))
  have bu:=bank_mem bank mem
  have ru : u.getReg .x11+12#64=ba r 3 := by rw [fu.bucketBase];cases r<;>rfl
  have ok : ∀j : Bool,accessValid (ba j 3) 4=true ∧ bucket j 3<2^32 := by decide +kernel
  have rad : (u.getWord32 (u.getReg .x11+12#64)).zeroExtend 64=W rv := by
    rw [ru,getWord32_congr _ _ mem,src.bucketWord];exact extend32 _ (ok r).2
  have safe : accessValid (u.getReg .x11+12#64) 4=true:=ru ▸ (ok r).1
  by_cases z : n=0
  · rw [if_pos z] at point
    have inv : Invocation 0 (sp+32) 0 rv d u := ⟨point,fu.rem3,by intro h;contradiction⟩
    obtain ⟨t,k,c,T,cost,pc,b,ret,rt,mt⟩:=invoke 0 (sp+32) 0 0 rv d u (by omega) (by omega) (by omega)
      bu B.2.1 B.2.2 (by rw [←z,eql];exact suffix_small valid 4 36 (by decide)) inv fu.stack fu.bank
    have ee : 0*rv+d=suffix r m 4 36:=z ▸ eql
    rw [ee] at b
    exact ⟨t,1+k,1+c,_,U.trans T,by omega,pc,b,ret.received (by decide),reg.trans rt (by decide) (by decide),
      fun q h=>(mt q h).trans (mem q)⟩
  · rw [if_neg z] at point
    obtain ⟨a,A,ba,inv,ra,ma⟩:=first_positive (sp+32) n rv d u point (by omega) (by omega) (by omega) hn
      (by omega) fu.stack fu.countRank fu.rem3 safe rad
    obtain ⟨t,k,c,T,cost,pc,b,ret,rt,mt⟩:=invoke 0 (sp+32) 1 n rv d a (by omega) (by omega) (by omega)
      ba B.2.1 B.2.2 (by rw [eql];exact suffix_small valid 4 36 (by decide)) inv
      ((ra _ (by decide)).trans fu.stack) ((ra _ (by decide)).trans fu.bank)
    rw [eql] at b
    have rr : RegsPreserved tailChanges s a:=reg.trans ra (by decide) (by decide)
    exact ⟨t,_,_,_,(U.trans A).trans T,by omega,pc,b,ret.received (by decide),rr.trans rt (by decide) (by decide),
      fun q h=>(mt q h).trans ((ma q h).trans (mem q))⟩
#print axioms first_call
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
