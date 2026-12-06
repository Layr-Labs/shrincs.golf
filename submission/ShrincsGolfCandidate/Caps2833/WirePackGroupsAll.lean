import ShrincsGolfCandidate.Caps2833.WirePackGroupsOne
import ShrincsGolfCandidate.Caps2833.WirePackReady

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
theorem all_groups (r : Bool) (m : Material) (valid : Valid r m) (sp : Nat) (gs : GoodSp sp)
    (s : MachineState) (mask : Mask) (p : s.pc=0x2b70#64) (ix : s.getReg .x12=0#64)
    (f : SimplexRank.Fixed r m sp s) (source : Inputs (sp+32) r m s) (out : emitted s (encode r m) mask)
    (pref : covers mask 0 19897) :
    ∃t k c,Steps signImage s k c t ∧ c≤62500 ∧ t.pc=0x2fc4#64 ∧ wireAt t (encode r m) ∧
      RegsPreserved allChanges s t ∧ MemEqOutside (workRanges (sp+32)) s t := by
  have keep {a b : MachineState} (fa : SimplexRank.Fixed r m sp a) (sa : Inputs (sp+32) r m a)
      (rt : RegsPreserved allChanges a b) (mt : MemEqOutside (workRanges (sp+32)) a b) :
      SimplexRank.Fixed r m sp b ∧ Inputs (sp+32) r m b :=
      ⟨fixed_keep fa rt,sources_keep (by have:=gs.1;omega) (by have:=gs.2.1;omega) sa mt⟩
  obtain ⟨t0,n0,c0,m0,H0,cost0,p0,i0,out0,more0,span0,R0,M0⟩:=one_group r m valid sp gs 0 s mask p ix f source out
  have int0 : covers m0 (0+19897) 545:=span0
  have pref0 : covers m0 0 20442:=covers_join (covers_more pref more0) int0
  obtain ⟨f0,src0⟩:=keep f source R0 M0
  obtain ⟨t1,n1,c1,m1,H1,cost1,p1,i1,out1,more1,span1,R1,M1⟩:=one_group r m valid sp gs 1 t0 m0 p0 i0 f0 src0 out0
  have int1 : covers m1 (0+20442) 545:=span1
  have pref1 : covers m1 0 20987:=covers_join (covers_more pref0 more1) int1
  obtain ⟨f1,src1⟩:=keep f0 src0 R1 M1
  obtain ⟨t2,n2,c2,m2,H2,cost2,p2,i2,out2,more2,span2,R2,M2⟩:=one_group r m valid sp gs 2 t1 m1 p1 i1 f1 src1 out1
  have int2 : covers m2 (0+20987) 545:=span2
  have pref2 : covers m2 0 21532:=covers_join (covers_more pref1 more2) int2
  obtain ⟨f2,src2⟩:=keep f1 src1 R2 M2
  obtain ⟨t3,n3,c3,m3,H3,cost3,p3,i3,out3,more3,span3,R3,M3⟩:=one_group r m valid sp gs 3 t2 m2 p2 i2 f2 src2 out2
  have int3 : covers m3 (0+21532) 545:=span3
  have pref3 : covers m3 0 22077:=covers_join (covers_more pref2 more3) int3
  obtain ⟨f3,src3⟩:=keep f2 src2 R3 M3
  obtain ⟨t4,n4,c4,m4,H4,cost4,p4,i4,out4,more4,span4,R4,M4⟩:=one_group r m valid sp gs 4 t3 m3 p3 i3 f3 src3 out3
  have int4 : covers m4 (0+22077) 587:=span4
  have pref4 : covers m4 0 22664:=covers_join (covers_more pref3 more4) int4
  exact ⟨t4,_,_,((((H0.trans H1).trans H2).trans H3).trans H4),by omega,p4,WirePut.complete out4 pref4,((((R0.trans (c:=allChanges) R1 (by decide) (by decide)).trans (c:=allChanges) R2 (by decide) (by decide)).trans (c:=allChanges) R3 (by decide) (by decide)).trans (c:=allChanges) R4 (by decide) (by decide)),((((M0.trans M1).trans M2).trans M3).trans M4)⟩

theorem group_tail : GroupTail := by
  intro s u r m mask stk valid ready
  let sp:=localSP s
  have gs : GoodSp sp:=by obtain ⟨al,lo,hi,ra⟩:=stk;dsimp [GoodSp,sp,localSP];omega
  obtain ⟨a,A,p,f,ix,gp,tp,ma⟩:=SimplexRank.start r m sp u mask gs valid ready.live
  have old:=sources r m sp u ready.rom ready.live.data ready.highDigits
  have trivMem : MemEqOutside (workRanges (sp+32)) u a:=fun q _=>ma q
  have src:=sources_keep (by have:=gs.1;omega) (by have:=gs.2.1;omega) old trivMem
  obtain ⟨t,n,c,T,price,atEnd,wire,R,M⟩:=all_groups r m valid sp gs a mask p ix f src (output_mem ready.live.output ma) ready.direct
  have mt:=trivMem.trans M
  have ts : t.getReg .x2=W sp:=(R _ (by decide)).trans f.stack
  have readySP : u.getReg .x2=W sp:=ready.live.stack
  obtain ⟨os,og,ot,ob⟩:=ready.preserved
  have safe : intact s t := by
    refine ⟨ts.trans (readySP.symm.trans os),(R _ (by decide)).trans (gp.trans og),(R _ (by decide)).trans (tp.trans ot),?_⟩
    intro i;have I:=i.isLt
    have oldWord:=ob i;rw [readySP] at oldWord;rw [ts]
    apply Eq.trans _ oldWord
    apply mt;intro rng hr;simp only [workRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;>right <;>dsimp only <;>simp only [BitVec.toNat_add,W,BitVec.toNat_ofNat] <;>have :=gs.1 <;>have :=gs.2.1 <;>omega
  have joined : MemEqOutside (ranges s) s t := by
    intro q outside
    have S:=outside (WirePack.stackFrame s) (by simp [ranges])
    change q.toNat<(s.getReg .x2).toNat-944 ∨ (s.getReg .x2).toNat≤q.toNat at S
    refine (mt q (fun rng hr=>?_)).trans (ready.frame q outside)
    simp only [workRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · have floor:=stk.2.1;dsimp [sp,localSP];omega
    · exact outside _ (by simp [ranges])
  exact ⟨t,_,_,A.trans T,by omega,atEnd,safe,wire,joined⟩

#print axioms group_tail
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WireCodec
open F5Caps2833.Wire.RV
theorem pack_wire_spec : PackSpec := WirePack.pack_of_groups WirePackProof.Groups.group_tail
#print axioms pack_wire_spec
end ShrincsGolfCandidate.Caps2833.WireCodec
end
