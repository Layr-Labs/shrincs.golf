import ShrincsGolfCandidate.Caps2833.WirePackGroupsFirstCall
import ShrincsGolfCandidate.Caps2833.WirePackGroupsTailCall
import ShrincsGolfCandidate.Caps2833.WirePackGroupsInvoke

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] suffix
theorem tail_kept {r : Bool} {m : Material} {sp : Nat} {s t : MachineState} (gs : GoodSp sp)
    (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s)
    (rt : RegsPreserved tailChanges s t) (mt : MemEqOutside (stackFrame (sp+32)) s t) :
    SimplexRank.Fixed r m sp t ∧ Inputs (sp+32) r m t :=
  ⟨fixed_keep f (rt.mono (by decide)),sources_keep (by have :=gs.1;omega) (by have :=gs.2.1;omega) src (widen_stack mt)⟩

theorem tail_all (r : Bool) (m : Material) (valid : Valid r m) (sp : Nat) (gs : GoodSp sp)
    (s : MachineState) (p : s.pc=0x2b7c#64) (bank : Bank (sp+32) 0 0 s)
    (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    ∃t k c top,Steps signImage s k c t ∧ c≤1890 ∧ t.pc=0x2e44#64 ∧ Bank (sp+32) top (suffix r m 4 29) t ∧
       t.getReg .x21=29#64 ∧ RegsPreserved tailChanges s t ∧ MemEqOutside (stackFrame (sp+32)) s t := by
  obtain ⟨s0,k0,c0,n0,H0,bill0,p0,B0,len0,R0,M0⟩:=first_call r m valid sp gs s p bank f src
  obtain ⟨f0,src0⟩:=tail_kept gs f src R0 M0
  obtain ⟨s1,k1,c1,n1,H1,bill1,p1,B1,len1,last1,R1,M1⟩:=tail_step 0 r m valid sp gs n0 s0 p0 B0 len0 f0 src0
  obtain ⟨f1,src1⟩:=tail_kept gs f0 src0 R1 M1
  obtain ⟨s2,k2,c2,n2,H2,bill2,p2,B2,len2,last2,R2,M2⟩:=tail_step 1 r m valid sp gs n1 s1 p1 B1 (len1 (by decide)) f1 src1
  obtain ⟨f2,src2⟩:=tail_kept gs f1 src1 R2 M2
  obtain ⟨s3,k3,c3,n3,H3,bill3,p3,B3,len3,last3,R3,M3⟩:=tail_step 2 r m valid sp gs n2 s2 p2 B2 (len2 (by decide)) f2 src2
  obtain ⟨f3,src3⟩:=tail_kept gs f2 src2 R3 M3
  obtain ⟨s4,k4,c4,n4,H4,bill4,p4,B4,len4,last4,R4,M4⟩:=tail_step 3 r m valid sp gs n3 s3 p3 B3 (len3 (by decide)) f3 src3
  obtain ⟨f4,src4⟩:=tail_kept gs f3 src3 R4 M4
  obtain ⟨s5,k5,c5,n5,H5,bill5,p5,B5,len5,last5,R5,M5⟩:=tail_step 4 r m valid sp gs n4 s4 p4 B4 (len4 (by decide)) f4 src4
  obtain ⟨f5,src5⟩:=tail_kept gs f4 src4 R5 M5
  obtain ⟨s6,k6,c6,n6,H6,bill6,p6,B6,len6,last6,R6,M6⟩:=tail_step 5 r m valid sp gs n5 s5 p5 B5 (len5 (by decide)) f5 src5
  obtain ⟨f6,src6⟩:=tail_kept gs f5 src5 R6 M6
  obtain ⟨s7,k7,c7,n7,H7,bill7,p7,B7,len7,last7,R7,M7⟩:=tail_step 6 r m valid sp gs n6 s6 p6 B6 (len6 (by decide)) f6 src6
  exact ⟨s7,_,_,n7,(((((((H0.trans H1).trans H2).trans H3).trans H4).trans H5).trans H6).trans H7),by omega,p7,B7,last7 rfl,(((((((R0.trans (c:=tailChanges) R1 (by decide) (by decide)).trans (c:=tailChanges) R2 (by decide) (by decide)).trans (c:=tailChanges) R3 (by decide) (by decide)).trans (c:=tailChanges) R4 (by decide) (by decide)).trans (c:=tailChanges) R5 (by decide) (by decide)).trans (c:=tailChanges) R6 (by decide) (by decide)).trans (c:=tailChanges) R7 (by decide) (by decide)),(((((((M0.trans M1).trans M2).trans M3).trans M4).trans M5).trans M6).trans M7)⟩

theorem setup_group (r : Bool) (m : Material) (valid : Valid r m) (sp : Nat) (gs : GoodSp sp) (g : Fin 5)
    (s : MachineState) (p : s.pc=0x2b70#64) (index : s.getReg .x12=W g.val)
    (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    ∃t k c top,Steps signImage s k c t ∧ c≤1893 ∧ t.pc=0x2e44#64 ∧ Bank (sp+32) top (suffix r m g (nodeCount g)) t ∧
       t.getReg .x21=W (nodeCount g) ∧ RegsPreserved tailChanges s t ∧ MemEqOutside (stackFrame (sp+32)) s t := by
  obtain ⟨u,T,p0,B0,count,R,M⟩:=reset g (sp+32) s p (by omega) (by have:=gs.2.1;omega) (by have:=gs.2.2;omega) f.stack index f.fourth
  by_cases last:g.val=4
  · have eq : g=4:=Fin.ext last
    subst g
    obtain ⟨fu,su⟩:=tail_kept gs f src (R.mono (by decide)) M
    obtain ⟨t,k,c,n,H,C,pc,B,count',Rt,Mt⟩:=tail_all r m valid sp gs u (by simpa using p0) B0 fu su
    exact ⟨t,_,_,n,T.trans H,by omega,pc,B,count',R.trans Rt (by decide) (by decide),M.trans Mt⟩
  · rw [if_neg last] at p0
    rw [initial_small _ _ g last,show nodeCount g=36 by simp [nodeCount,last]]
    exact ⟨u,3,3,0,T,by decide,p0,B0,count,R.mono (by decide),M⟩
#print axioms tail_all
#print axioms setup_group
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
