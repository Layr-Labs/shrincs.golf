import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.Caps2833.WireReadFinish
import ShrincsGolfCandidate.Caps2833.WireRouteRow10

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem cleared (v : Word) : replaceWord32 v 1 0=.ofNat 64 (v.toNat%2^32) := by
  have E : replaceWord32 v 1 0=(v.truncate 32).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq;intro j hj
    rw [PacketMemory.replaceWord32_getLsbD _ 1 _ (by decide) j hj]
    by_cases small : j<32 <;> simp [small,hj,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.getLsbD_setWidth] <;> omega
  rw [E]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat]

def retained32 (s : MachineState) (p : Nat) : Nat := (s.getMem (.ofNat 64 p)).toNat%2^32

def WordPost (i : Nat) (s t : MachineState) :=
  t.getMem (.ofNat 64 (base i))=merged s (112*i) 64 ∧
  t.getMem (.ofNat 64 (base i+8))=((merged s (112*i+64) 48).truncate 48).zeroExtend 64 ∧
  t.getMem (.ofNat 64 (base i+16))=.ofNat 64 (retained32 s (base i+16))

def Row (i : Nat) := ∀ (s : MachineState), Input i s →
  ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤36 ∧ t.pc=exitPc i ∧
    t.getReg .x5=.ofNat 64 (112*(i+1)) ∧ t.getReg .x6=.ofNat 64 (112*(i+1)+64) ∧
    t.getReg .x10=.ofNat 64 (base (i+1)) ∧ WordPost i s t ∧ RegsPreserved clobbered s t ∧
    MemEqOutside [(base i,base i+24)] s t

theorem limit_frame (u : Result) (s : MachineState) (i : Nat) (cap : i<172)
    (keys : u.st.mem.map Prod.fst=[⟨none,.ofNat 64 (base i+16)⟩,⟨none,.ofNat 64 (base i+8)⟩,⟨none,.ofNat 64 (base i)⟩]) :
    MemEqOutside [(base i,base i+24)] s (u.toState s) := by
  intro a ha
  have far:=ha (base i,base i+24) (by simp)
  have room : base i+24<2^64 := by unfold base;omega
  apply Result.toState_getMem_frame
  intro q h eq
  have H:=List.mem_map_of_mem (f:=Prod.fst) h
  rw [keys] at H
  simp only [List.mem_cons,List.not_mem_nil,or_false] at H
  rw [eq] at far
  rcases H with h|h|h <;> rw [h] at far <;>
    simp only [Addr.eval,BitVec.toNat_ofNat] at far <;> omega
#print axioms cleared
#print axioms limit_frame
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open RiscvZkvm.Rv64
set_option autoImplicit false
theorem low_mask (x : Word) : x &&& 0xffffffffffff#64=(x.truncate 48).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  interval_cases i <;> simp [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,BitVec.getElem_setWidth]
#print axioms low_mask
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighSalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireSaltEnd
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 8192
private def words : List (BitVec 32) := [0xe8873483,0xea774383,0xfe95bc23,0xe9073483,0x1e1793,0x13f393,0xf3e7b3,0x114f3b3,0x3079793,0x77e7b3,0xf5b023,0xfe579b,0x21e1e13,0x30e5393,0xf5b423,0x38863]
private theorem code : CodeAt verifyImage 0x21f4#64 words := Verify.Code.codeAt 1149 _ (by decide) (by decide +kernel)
def seed : SymState := {SymState.init with regs:={RegFile.init with r11:=.c 0x1c1068,r14:=.c 0xb60,r17:=.c 0xffffffffffff}}
shrincs_block block := symRunAux {} words 0x21f4 16 seed
abbrev out (s : MachineState) := block.res.toState s
theorem run (s : MachineState) (p : s.pc=0x21f4#64) (dest : s.getReg .x11=0x1c1068)
    (bytes : s.getReg .x14=0xb60) (mask : s.getReg .x17=0xffffffffffff) : Steps verifyImage s 16 16 (out s) := by
  have E : seed.toState s 0x21f4=s := by
    apply MachineState.ext' (a:=seed.toState s 0x21f4) (b:=s) ?_ rfl rfl p.symm rfl rfl rfl rfl
    funext j;cases j <;> first | exact dest.symm | exact bytes.symm | exact mask.symm | rfl
  have h:=(symRunAux_sound {} verifyImage s _ _ _ seed _ block code
    (by intro o ho;change o∈([] : List Oblig) at ho;cases ho)).1
  rwa [E] at h

theorem clean_regs (s : MachineState) (dest : s.getReg .x11=0x1c1068)
    (bytes : s.getReg .x14=0xb60) (mask : s.getReg .x17=0xffffffffffff) :
    RegsPreserved [.x7,.x9,.x15,.x28] s (out s) := by
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | exact dest.symm | exact bytes.symm | exact mask.symm | rfl

theorem clean_frame (s : MachineState) : MemEqOutside [(0x1c1060,0x1c1078)] s (out s) := by
  intro a ha
  have outside:=ha (0x1c1060,0x1c1078) (by simp)
  apply Result.toState_getMem_frame
  intro q h eq
  have inside : (q.1.eval s).toNat≥0x1c1060 ∧ (q.1.eval s).toNat<0x1c1078 := by
    simp only [block.res,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> subst q <;> simp only [Addr.eval] <;> decide +kernel
  rw [eq] at outside;simp only at outside;omega

private theorem truncate48 (x : Word) : x &&& 0xffffffffffff#64=(x <<< 16) >>> 16 := by
  rw [WireLow.low_mask]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] <;> omega
theorem middle (s : MachineState) : (out s).getMem 0x1c1068#64=rawMid (s.getMem 0x9f0#64) (s.getReg .x28) (s.getByte 0xa07#64) := by
  change (((((s.getByte 0xa07#64).zeroExtend 64 &&& 1#64) ||| (s.getReg .x28 <<< 1)) <<< 48) ||| (s.getMem 0x9f0#64 &&& 0xffffffffffff#64))=_
  rw [truncate48];rfl

theorem branch (s : MachineState) : (out s).pc=(if rawHigh (s.getReg .x28)=0 then 0x2240#64 else 0x2234#64) := by
  change (if (rawHigh (s.getReg .x28)==0#64) then 0x2240#64 else 0x2234#64)=_
  by_cases z : rawHigh (s.getReg .x28)=0 <;> simp [z]

theorem test_upper (s : MachineState) (r : Raw) (wire : wireAt s r) (carry : (s.getReg .x28).toNat=saltCarry r)
    (top : rawHigh (s.getReg .x28)≠0) : ((out s).getMem 0x1c1068#64).toNat<1863927295777964032 := by
  obtain ⟨_,m,e⟩:=physical_lanes wire
  have h:=salt_lanes_bounds r
  have positive : saltCarry r/2^15≠0 := by
    intro z;apply top
    rw [rawHigh_nat _ (by rw [carry];exact h.2.2.2),carry,z];rfl
  have cap:=salt_cap_all r
  rw [salt_lanes,salt_limit_split] at cap
  rw [middle,rawMid_nat,m,e,carry,BitVec.toNat_ofNat]
  change saltUpper r%2^64<_
  rw [←upper_floor] at positive
  omega
#print axioms run
#print axioms test_upper
end ShrincsGolfCandidate.Caps2833.WireHighSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV

def rowFee (i : Nat) : Nat := match i%4 with | 0=>21 | 1=>35 | 2=>35 | _=>28
def lowFee : Nat→Nat | 0=>0 | n+1=>lowFee n+rowFee n
def TightRow (i : Nat) := ∀ (s : MachineState), Input i s →
  ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤rowFee i ∧ t.pc=exitPc i ∧
    t.getReg .x5=.ofNat 64 (112*(i+1)) ∧ t.getReg .x6=.ofNat 64 (112*(i+1)+64) ∧
    t.getReg .x10=.ofNat 64 (base (i+1)) ∧ WordPost i s t ∧ RegsPreserved clobbered s t ∧
    MemEqOutside [(base i,base i+24)] s t

end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low0 := fixed 0
theorem at_0 : Row 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 0).toState s 0x231c) 21 21 (low0.res.toState s) := computed low0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low0.res.toState s).getMem a=memEval s low0.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low0.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low0.res.toState s).getReg reg=((seed 0).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 0 (by decide) rfl

shrincs_block low1 := fixed 1
theorem at_1 : Row 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 1).toState s 0x231c) 35 35 (low1.res.toState s) := computed low1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low1.res.toState s).getMem a=memEval s low1.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low1.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low1.res.toState s).getReg reg=((seed 1).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 1 (by decide) rfl

shrincs_block low2 := fixed 2
theorem at_2 : Row 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 2).toState s 0x231c) 35 35 (low2.res.toState s) := computed low2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low2.res.toState s).getMem a=memEval s low2.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low2.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low2.res.toState s).getReg reg=((seed 2).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 2 (by decide) rfl

shrincs_block low3 := fixed 3
theorem at_3 : Row 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 3).toState s 0x231c) 28 28 (low3.res.toState s) := computed low3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low3.res.toState s).getMem a=memEval s low3.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low3.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low3.res.toState s).getReg reg=((seed 3).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 3 (by decide) rfl

shrincs_block low4 := fixed 4
theorem at_4 : Row 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 4).toState s 0x231c) 21 21 (low4.res.toState s) := computed low4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low4.res.toState s).getMem a=memEval s low4.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low4.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low4.res.toState s).getReg reg=((seed 4).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 4 (by decide) rfl

shrincs_block low5 := fixed 5
theorem at_5 : Row 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 5).toState s 0x231c) 35 35 (low5.res.toState s) := computed low5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low5.res.toState s).getMem a=memEval s low5.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low5.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low5.res.toState s).getReg reg=((seed 5).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 5 (by decide) rfl

shrincs_block low6 := fixed 6
theorem at_6 : Row 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 6).toState s 0x231c) 35 35 (low6.res.toState s) := computed low6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low6.res.toState s).getMem a=memEval s low6.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low6.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low6.res.toState s).getReg reg=((seed 6).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 6 (by decide) rfl

shrincs_block low7 := fixed 7
theorem at_7 : Row 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 7).toState s 0x231c) 28 28 (low7.res.toState s) := computed low7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low7.res.toState s).getMem a=memEval s low7.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low7.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low7.res.toState s).getReg reg=((seed 7).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 7 (by decide) rfl
theorem block_0 (i : Fin 8) : Row (0+i.val) := by
  fin_cases i
  · exact at_0
  · exact at_1
  · exact at_2
  · exact at_3
  · exact at_4
  · exact at_5
  · exact at_6
  · exact at_7
#print axioms block_0
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low8 := fixed 8
theorem at_8 : Row 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 8).toState s 0x231c) 21 21 (low8.res.toState s) := computed low8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low8.res.toState s).getMem a=memEval s low8.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low8.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low8.res.toState s).getReg reg=((seed 8).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 8 (by decide) rfl

shrincs_block low9 := fixed 9
theorem at_9 : Row 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 9).toState s 0x231c) 35 35 (low9.res.toState s) := computed low9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low9.res.toState s).getMem a=memEval s low9.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low9.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low9.res.toState s).getReg reg=((seed 9).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 9 (by decide) rfl

shrincs_block low10 := fixed 10
theorem at_10 : Row 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 10).toState s 0x231c) 35 35 (low10.res.toState s) := computed low10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low10.res.toState s).getMem a=memEval s low10.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low10.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low10.res.toState s).getReg reg=((seed 10).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 10 (by decide) rfl

shrincs_block low11 := fixed 11
theorem at_11 : Row 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 11).toState s 0x231c) 28 28 (low11.res.toState s) := computed low11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low11.res.toState s).getMem a=memEval s low11.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low11.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low11.res.toState s).getReg reg=((seed 11).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 11 (by decide) rfl

shrincs_block low12 := fixed 12
theorem at_12 : Row 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 12).toState s 0x231c) 21 21 (low12.res.toState s) := computed low12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low12.res.toState s).getMem a=memEval s low12.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low12.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low12.res.toState s).getReg reg=((seed 12).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 12 (by decide) rfl

shrincs_block low13 := fixed 13
theorem at_13 : Row 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 13).toState s 0x231c) 35 35 (low13.res.toState s) := computed low13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low13.res.toState s).getMem a=memEval s low13.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low13.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low13.res.toState s).getReg reg=((seed 13).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 13 (by decide) rfl

shrincs_block low14 := fixed 14
theorem at_14 : Row 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 14).toState s 0x231c) 35 35 (low14.res.toState s) := computed low14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low14.res.toState s).getMem a=memEval s low14.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low14.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low14.res.toState s).getReg reg=((seed 14).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 14 (by decide) rfl

shrincs_block low15 := fixed 15
theorem at_15 : Row 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 15).toState s 0x231c) 28 28 (low15.res.toState s) := computed low15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low15.res.toState s).getMem a=memEval s low15.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low15.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low15.res.toState s).getReg reg=((seed 15).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 15 (by decide) rfl
theorem block_1 (i : Fin 8) : Row (8+i.val) := by
  fin_cases i
  · exact at_8
  · exact at_9
  · exact at_10
  · exact at_11
  · exact at_12
  · exact at_13
  · exact at_14
  · exact at_15
#print axioms block_1
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low16 := fixed 16
theorem at_16 : Row 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 16).toState s 0x231c) 21 21 (low16.res.toState s) := computed low16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low16.res.toState s).getMem a=memEval s low16.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low16.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low16.res.toState s).getReg reg=((seed 16).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 16 (by decide) rfl

shrincs_block low17 := fixed 17
theorem at_17 : Row 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 17).toState s 0x231c) 35 35 (low17.res.toState s) := computed low17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low17.res.toState s).getMem a=memEval s low17.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low17.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low17.res.toState s).getReg reg=((seed 17).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 17 (by decide) rfl

shrincs_block low18 := fixed 18
theorem at_18 : Row 18 := by
  intro s arg
  have st : Steps verifyImage ((seed 18).toState s 0x231c) 35 35 (low18.res.toState s) := computed low18 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low18.res.toState s).getMem a=memEval s low18.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low18.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low18.res.toState s).getReg reg=((seed 18).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 18 (by decide) rfl

shrincs_block low19 := fixed 19
theorem at_19 : Row 19 := by
  intro s arg
  have st : Steps verifyImage ((seed 19).toState s 0x231c) 28 28 (low19.res.toState s) := computed low19 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low19.res.toState s).getMem a=memEval s low19.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low19.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low19.res.toState s).getReg reg=((seed 19).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 19 (by decide) rfl

shrincs_block low20 := fixed 20
theorem at_20 : Row 20 := by
  intro s arg
  have st : Steps verifyImage ((seed 20).toState s 0x231c) 21 21 (low20.res.toState s) := computed low20 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low20.res.toState s).getMem a=memEval s low20.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low20.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low20.res.toState s).getReg reg=((seed 20).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 20 (by decide) rfl

shrincs_block low21 := fixed 21
theorem at_21 : Row 21 := by
  intro s arg
  have st : Steps verifyImage ((seed 21).toState s 0x231c) 35 35 (low21.res.toState s) := computed low21 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low21.res.toState s).getMem a=memEval s low21.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low21.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low21.res.toState s).getReg reg=((seed 21).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 21 (by decide) rfl

shrincs_block low22 := fixed 22
theorem at_22 : Row 22 := by
  intro s arg
  have st : Steps verifyImage ((seed 22).toState s 0x231c) 35 35 (low22.res.toState s) := computed low22 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low22.res.toState s).getMem a=memEval s low22.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low22.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low22.res.toState s).getReg reg=((seed 22).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 22 (by decide) rfl

shrincs_block low23 := fixed 23
theorem at_23 : Row 23 := by
  intro s arg
  have st : Steps verifyImage ((seed 23).toState s 0x231c) 28 28 (low23.res.toState s) := computed low23 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low23.res.toState s).getMem a=memEval s low23.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low23.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | rfl | exact cleared _ | (apply BitVec.eq_of_getLsbD_eq; intro bit bound; interval_cases bit <;> simp [BitVec.getElem_setWidth,BitVec.getElem_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and,BitVec.getLsbD_or])
  · intro reg hr
    have same : (low23.res.toState s).getReg reg=((seed 23).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 23 (by decide) rfl
theorem block_2 (i : Fin 8) : Row (16+i.val) := by
  fin_cases i
  · exact at_16
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20
  · exact at_21
  · exact at_22
  · exact at_23
#print axioms block_2
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low24 := fixed 24
theorem at_24 : Row 24 := by
  intro s arg
  have st : Steps verifyImage ((seed 24).toState s 0x231c) 21 21 (low24.res.toState s) := computed low24 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low24.res.toState s).getMem a=memEval s low24.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low24.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low24.res.toState s).getReg reg=((seed 24).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 24 (by decide) rfl

shrincs_block low25 := fixed 25
theorem at_25 : Row 25 := by
  intro s arg
  have st : Steps verifyImage ((seed 25).toState s 0x231c) 35 35 (low25.res.toState s) := computed low25 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low25.res.toState s).getMem a=memEval s low25.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low25.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low25.res.toState s).getReg reg=((seed 25).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 25 (by decide) rfl

shrincs_block low26 := fixed 26
theorem at_26 : Row 26 := by
  intro s arg
  have st : Steps verifyImage ((seed 26).toState s 0x231c) 35 35 (low26.res.toState s) := computed low26 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low26.res.toState s).getMem a=memEval s low26.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low26.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low26.res.toState s).getReg reg=((seed 26).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 26 (by decide) rfl

shrincs_block low27 := fixed 27
theorem at_27 : Row 27 := by
  intro s arg
  have st : Steps verifyImage ((seed 27).toState s 0x231c) 28 28 (low27.res.toState s) := computed low27 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low27.res.toState s).getMem a=memEval s low27.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low27.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low27.res.toState s).getReg reg=((seed 27).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 27 (by decide) rfl

shrincs_block low28 := fixed 28
theorem at_28 : Row 28 := by
  intro s arg
  have st : Steps verifyImage ((seed 28).toState s 0x231c) 21 21 (low28.res.toState s) := computed low28 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low28.res.toState s).getMem a=memEval s low28.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low28.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low28.res.toState s).getReg reg=((seed 28).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 28 (by decide) rfl

shrincs_block low29 := fixed 29
theorem at_29 : Row 29 := by
  intro s arg
  have st : Steps verifyImage ((seed 29).toState s 0x231c) 35 35 (low29.res.toState s) := computed low29 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low29.res.toState s).getMem a=memEval s low29.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low29.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low29.res.toState s).getReg reg=((seed 29).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 29 (by decide) rfl

shrincs_block low30 := fixed 30
theorem at_30 : Row 30 := by
  intro s arg
  have st : Steps verifyImage ((seed 30).toState s 0x231c) 35 35 (low30.res.toState s) := computed low30 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low30.res.toState s).getMem a=memEval s low30.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low30.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low30.res.toState s).getReg reg=((seed 30).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 30 (by decide) rfl

shrincs_block low31 := fixed 31
theorem at_31 : Row 31 := by
  intro s arg
  have st : Steps verifyImage ((seed 31).toState s 0x231c) 28 28 (low31.res.toState s) := computed low31 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low31.res.toState s).getMem a=memEval s low31.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low31.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low31.res.toState s).getReg reg=((seed 31).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 31 (by decide) rfl
theorem block_3 (i : Fin 8) : Row (24+i.val) := by
  fin_cases i
  · exact at_24
  · exact at_25
  · exact at_26
  · exact at_27
  · exact at_28
  · exact at_29
  · exact at_30
  · exact at_31
#print axioms block_3
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low32 := fixed 32
theorem at_32 : Row 32 := by
  intro s arg
  have st : Steps verifyImage ((seed 32).toState s 0x231c) 21 21 (low32.res.toState s) := computed low32 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low32.res.toState s).getMem a=memEval s low32.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low32.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low32.res.toState s).getReg reg=((seed 32).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 32 (by decide) rfl

shrincs_block low33 := fixed 33
theorem at_33 : Row 33 := by
  intro s arg
  have st : Steps verifyImage ((seed 33).toState s 0x231c) 35 35 (low33.res.toState s) := computed low33 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low33.res.toState s).getMem a=memEval s low33.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low33.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low33.res.toState s).getReg reg=((seed 33).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 33 (by decide) rfl

shrincs_block low34 := fixed 34
theorem at_34 : Row 34 := by
  intro s arg
  have st : Steps verifyImage ((seed 34).toState s 0x231c) 35 35 (low34.res.toState s) := computed low34 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low34.res.toState s).getMem a=memEval s low34.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low34.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low34.res.toState s).getReg reg=((seed 34).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 34 (by decide) rfl

shrincs_block low35 := fixed 35
theorem at_35 : Row 35 := by
  intro s arg
  have st : Steps verifyImage ((seed 35).toState s 0x231c) 28 28 (low35.res.toState s) := computed low35 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low35.res.toState s).getMem a=memEval s low35.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low35.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low35.res.toState s).getReg reg=((seed 35).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 35 (by decide) rfl

shrincs_block low36 := fixed 36
theorem at_36 : Row 36 := by
  intro s arg
  have st : Steps verifyImage ((seed 36).toState s 0x231c) 21 21 (low36.res.toState s) := computed low36 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low36.res.toState s).getMem a=memEval s low36.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low36.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low36.res.toState s).getReg reg=((seed 36).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 36 (by decide) rfl

shrincs_block low37 := fixed 37
theorem at_37 : Row 37 := by
  intro s arg
  have st : Steps verifyImage ((seed 37).toState s 0x231c) 35 35 (low37.res.toState s) := computed low37 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low37.res.toState s).getMem a=memEval s low37.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low37.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low37.res.toState s).getReg reg=((seed 37).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 37 (by decide) rfl

shrincs_block low38 := fixed 38
theorem at_38 : Row 38 := by
  intro s arg
  have st : Steps verifyImage ((seed 38).toState s 0x231c) 35 35 (low38.res.toState s) := computed low38 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low38.res.toState s).getMem a=memEval s low38.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low38.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low38.res.toState s).getReg reg=((seed 38).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 38 (by decide) rfl

shrincs_block low39 := fixed 39
theorem at_39 : Row 39 := by
  intro s arg
  have st : Steps verifyImage ((seed 39).toState s 0x231c) 28 28 (low39.res.toState s) := computed low39 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low39.res.toState s).getMem a=memEval s low39.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low39.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low39.res.toState s).getReg reg=((seed 39).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 39 (by decide) rfl
theorem block_4 (i : Fin 8) : Row (32+i.val) := by
  fin_cases i
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39
#print axioms block_4
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low40 := fixed 40
theorem at_40 : Row 40 := by
  intro s arg
  have st : Steps verifyImage ((seed 40).toState s 0x231c) 21 21 (low40.res.toState s) := computed low40 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low40.res.toState s).getMem a=memEval s low40.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low40.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low40.res.toState s).getReg reg=((seed 40).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 40 (by decide) rfl

shrincs_block low41 := fixed 41
theorem at_41 : Row 41 := by
  intro s arg
  have st : Steps verifyImage ((seed 41).toState s 0x231c) 35 35 (low41.res.toState s) := computed low41 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low41.res.toState s).getMem a=memEval s low41.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low41.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low41.res.toState s).getReg reg=((seed 41).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 41 (by decide) rfl

shrincs_block low42 := fixed 42
theorem at_42 : Row 42 := by
  intro s arg
  have st : Steps verifyImage ((seed 42).toState s 0x231c) 35 35 (low42.res.toState s) := computed low42 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low42.res.toState s).getMem a=memEval s low42.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low42.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low42.res.toState s).getReg reg=((seed 42).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 42 (by decide) rfl

shrincs_block low43 := fixed 43
theorem at_43 : Row 43 := by
  intro s arg
  have st : Steps verifyImage ((seed 43).toState s 0x231c) 28 28 (low43.res.toState s) := computed low43 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low43.res.toState s).getMem a=memEval s low43.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low43.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low43.res.toState s).getReg reg=((seed 43).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 43 (by decide) rfl

shrincs_block low44 := fixed 44
theorem at_44 : Row 44 := by
  intro s arg
  have st : Steps verifyImage ((seed 44).toState s 0x231c) 21 21 (low44.res.toState s) := computed low44 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low44.res.toState s).getMem a=memEval s low44.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low44.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low44.res.toState s).getReg reg=((seed 44).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 44 (by decide) rfl

shrincs_block low45 := fixed 45
theorem at_45 : Row 45 := by
  intro s arg
  have st : Steps verifyImage ((seed 45).toState s 0x231c) 35 35 (low45.res.toState s) := computed low45 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low45.res.toState s).getMem a=memEval s low45.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low45.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low45.res.toState s).getReg reg=((seed 45).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 45 (by decide) rfl

shrincs_block low46 := fixed 46
theorem at_46 : Row 46 := by
  intro s arg
  have st : Steps verifyImage ((seed 46).toState s 0x231c) 35 35 (low46.res.toState s) := computed low46 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low46.res.toState s).getMem a=memEval s low46.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low46.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low46.res.toState s).getReg reg=((seed 46).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 46 (by decide) rfl

shrincs_block low47 := fixed 47
theorem at_47 : Row 47 := by
  intro s arg
  have st : Steps verifyImage ((seed 47).toState s 0x231c) 28 28 (low47.res.toState s) := computed low47 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low47.res.toState s).getMem a=memEval s low47.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low47.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low47.res.toState s).getReg reg=((seed 47).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 47 (by decide) rfl
theorem block_5 (i : Fin 8) : Row (40+i.val) := by
  fin_cases i
  · exact at_40
  · exact at_41
  · exact at_42
  · exact at_43
  · exact at_44
  · exact at_45
  · exact at_46
  · exact at_47
#print axioms block_5
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low48 := fixed 48
theorem at_48 : Row 48 := by
  intro s arg
  have st : Steps verifyImage ((seed 48).toState s 0x231c) 21 21 (low48.res.toState s) := computed low48 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low48.res.toState s).getMem a=memEval s low48.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low48.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low48.res.toState s).getReg reg=((seed 48).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 48 (by decide) rfl

shrincs_block low49 := fixed 49
theorem at_49 : Row 49 := by
  intro s arg
  have st : Steps verifyImage ((seed 49).toState s 0x231c) 35 35 (low49.res.toState s) := computed low49 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low49.res.toState s).getMem a=memEval s low49.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low49.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low49.res.toState s).getReg reg=((seed 49).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 49 (by decide) rfl

shrincs_block low50 := fixed 50
theorem at_50 : Row 50 := by
  intro s arg
  have st : Steps verifyImage ((seed 50).toState s 0x231c) 35 35 (low50.res.toState s) := computed low50 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low50.res.toState s).getMem a=memEval s low50.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low50.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low50.res.toState s).getReg reg=((seed 50).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 50 (by decide) rfl

shrincs_block low51 := fixed 51
theorem at_51 : Row 51 := by
  intro s arg
  have st : Steps verifyImage ((seed 51).toState s 0x231c) 28 28 (low51.res.toState s) := computed low51 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low51.res.toState s).getMem a=memEval s low51.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low51.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low51.res.toState s).getReg reg=((seed 51).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 51 (by decide) rfl

shrincs_block low52 := fixed 52
theorem at_52 : Row 52 := by
  intro s arg
  have st : Steps verifyImage ((seed 52).toState s 0x231c) 21 21 (low52.res.toState s) := computed low52 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low52.res.toState s).getMem a=memEval s low52.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low52.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low52.res.toState s).getReg reg=((seed 52).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 52 (by decide) rfl

shrincs_block low53 := fixed 53
theorem at_53 : Row 53 := by
  intro s arg
  have st : Steps verifyImage ((seed 53).toState s 0x231c) 35 35 (low53.res.toState s) := computed low53 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low53.res.toState s).getMem a=memEval s low53.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low53.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low53.res.toState s).getReg reg=((seed 53).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 53 (by decide) rfl

shrincs_block low54 := fixed 54
theorem at_54 : Row 54 := by
  intro s arg
  have st : Steps verifyImage ((seed 54).toState s 0x231c) 35 35 (low54.res.toState s) := computed low54 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low54.res.toState s).getMem a=memEval s low54.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low54.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low54.res.toState s).getReg reg=((seed 54).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 54 (by decide) rfl

shrincs_block low55 := fixed 55
theorem at_55 : Row 55 := by
  intro s arg
  have st : Steps verifyImage ((seed 55).toState s 0x231c) 28 28 (low55.res.toState s) := computed low55 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low55.res.toState s).getMem a=memEval s low55.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low55.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low55.res.toState s).getReg reg=((seed 55).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 55 (by decide) rfl
theorem block_6 (i : Fin 8) : Row (48+i.val) := by
  fin_cases i
  · exact at_48
  · exact at_49
  · exact at_50
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54
  · exact at_55
#print axioms block_6
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low56 := fixed 56
theorem at_56 : Row 56 := by
  intro s arg
  have st : Steps verifyImage ((seed 56).toState s 0x231c) 21 21 (low56.res.toState s) := computed low56 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low56.res.toState s).getMem a=memEval s low56.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low56.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low56.res.toState s).getReg reg=((seed 56).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 56 (by decide) rfl

shrincs_block low57 := fixed 57
theorem at_57 : Row 57 := by
  intro s arg
  have st : Steps verifyImage ((seed 57).toState s 0x231c) 35 35 (low57.res.toState s) := computed low57 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low57.res.toState s).getMem a=memEval s low57.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low57.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low57.res.toState s).getReg reg=((seed 57).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 57 (by decide) rfl

shrincs_block low58 := fixed 58
theorem at_58 : Row 58 := by
  intro s arg
  have st : Steps verifyImage ((seed 58).toState s 0x231c) 35 35 (low58.res.toState s) := computed low58 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low58.res.toState s).getMem a=memEval s low58.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low58.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low58.res.toState s).getReg reg=((seed 58).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 58 (by decide) rfl

shrincs_block low59 := fixed 59
theorem at_59 : Row 59 := by
  intro s arg
  have st : Steps verifyImage ((seed 59).toState s 0x231c) 28 28 (low59.res.toState s) := computed low59 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low59.res.toState s).getMem a=memEval s low59.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low59.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low59.res.toState s).getReg reg=((seed 59).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 59 (by decide) rfl

shrincs_block low60 := fixed 60
theorem at_60 : Row 60 := by
  intro s arg
  have st : Steps verifyImage ((seed 60).toState s 0x231c) 21 21 (low60.res.toState s) := computed low60 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low60.res.toState s).getMem a=memEval s low60.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low60.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low60.res.toState s).getReg reg=((seed 60).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 60 (by decide) rfl

shrincs_block low61 := fixed 61
theorem at_61 : Row 61 := by
  intro s arg
  have st : Steps verifyImage ((seed 61).toState s 0x231c) 35 35 (low61.res.toState s) := computed low61 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low61.res.toState s).getMem a=memEval s low61.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low61.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low61.res.toState s).getReg reg=((seed 61).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 61 (by decide) rfl

shrincs_block low62 := fixed 62
theorem at_62 : Row 62 := by
  intro s arg
  have st : Steps verifyImage ((seed 62).toState s 0x231c) 35 35 (low62.res.toState s) := computed low62 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low62.res.toState s).getMem a=memEval s low62.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low62.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low62.res.toState s).getReg reg=((seed 62).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 62 (by decide) rfl

shrincs_block low63 := fixed 63
theorem at_63 : Row 63 := by
  intro s arg
  have st : Steps verifyImage ((seed 63).toState s 0x231c) 28 28 (low63.res.toState s) := computed low63 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low63.res.toState s).getMem a=memEval s low63.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low63.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low63.res.toState s).getReg reg=((seed 63).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 63 (by decide) rfl
theorem block_7 (i : Fin 8) : Row (56+i.val) := by
  fin_cases i
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59
  · exact at_60
  · exact at_61
  · exact at_62
  · exact at_63
#print axioms block_7
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low64 := fixed 64
theorem at_64 : Row 64 := by
  intro s arg
  have st : Steps verifyImage ((seed 64).toState s 0x231c) 21 21 (low64.res.toState s) := computed low64 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low64.res.toState s).getMem a=memEval s low64.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low64.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low64.res.toState s).getReg reg=((seed 64).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 64 (by decide) rfl

shrincs_block low65 := fixed 65
theorem at_65 : Row 65 := by
  intro s arg
  have st : Steps verifyImage ((seed 65).toState s 0x231c) 35 35 (low65.res.toState s) := computed low65 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low65.res.toState s).getMem a=memEval s low65.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low65.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low65.res.toState s).getReg reg=((seed 65).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 65 (by decide) rfl

shrincs_block low66 := fixed 66
theorem at_66 : Row 66 := by
  intro s arg
  have st : Steps verifyImage ((seed 66).toState s 0x231c) 35 35 (low66.res.toState s) := computed low66 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low66.res.toState s).getMem a=memEval s low66.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low66.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low66.res.toState s).getReg reg=((seed 66).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 66 (by decide) rfl

shrincs_block low67 := fixed 67
theorem at_67 : Row 67 := by
  intro s arg
  have st : Steps verifyImage ((seed 67).toState s 0x231c) 28 28 (low67.res.toState s) := computed low67 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low67.res.toState s).getMem a=memEval s low67.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low67.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low67.res.toState s).getReg reg=((seed 67).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 67 (by decide) rfl

shrincs_block low68 := fixed 68
theorem at_68 : Row 68 := by
  intro s arg
  have st : Steps verifyImage ((seed 68).toState s 0x231c) 21 21 (low68.res.toState s) := computed low68 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low68.res.toState s).getMem a=memEval s low68.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low68.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low68.res.toState s).getReg reg=((seed 68).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 68 (by decide) rfl

shrincs_block low69 := fixed 69
theorem at_69 : Row 69 := by
  intro s arg
  have st : Steps verifyImage ((seed 69).toState s 0x231c) 35 35 (low69.res.toState s) := computed low69 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low69.res.toState s).getMem a=memEval s low69.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low69.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low69.res.toState s).getReg reg=((seed 69).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 69 (by decide) rfl

shrincs_block low70 := fixed 70
theorem at_70 : Row 70 := by
  intro s arg
  have st : Steps verifyImage ((seed 70).toState s 0x231c) 35 35 (low70.res.toState s) := computed low70 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low70.res.toState s).getMem a=memEval s low70.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low70.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low70.res.toState s).getReg reg=((seed 70).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 70 (by decide) rfl

shrincs_block low71 := fixed 71
theorem at_71 : Row 71 := by
  intro s arg
  have st : Steps verifyImage ((seed 71).toState s 0x231c) 28 28 (low71.res.toState s) := computed low71 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low71.res.toState s).getMem a=memEval s low71.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low71.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low71.res.toState s).getReg reg=((seed 71).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 71 (by decide) rfl
theorem block_8 (i : Fin 8) : Row (64+i.val) := by
  fin_cases i
  · exact at_64
  · exact at_65
  · exact at_66
  · exact at_67
  · exact at_68
  · exact at_69
  · exact at_70
  · exact at_71
#print axioms block_8
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low72 := fixed 72
theorem at_72 : Row 72 := by
  intro s arg
  have st : Steps verifyImage ((seed 72).toState s 0x231c) 21 21 (low72.res.toState s) := computed low72 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low72.res.toState s).getMem a=memEval s low72.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low72.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low72.res.toState s).getReg reg=((seed 72).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 72 (by decide) rfl

shrincs_block low73 := fixed 73
theorem at_73 : Row 73 := by
  intro s arg
  have st : Steps verifyImage ((seed 73).toState s 0x231c) 35 35 (low73.res.toState s) := computed low73 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low73.res.toState s).getMem a=memEval s low73.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low73.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low73.res.toState s).getReg reg=((seed 73).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 73 (by decide) rfl

shrincs_block low74 := fixed 74
theorem at_74 : Row 74 := by
  intro s arg
  have st : Steps verifyImage ((seed 74).toState s 0x231c) 35 35 (low74.res.toState s) := computed low74 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low74.res.toState s).getMem a=memEval s low74.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low74.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low74.res.toState s).getReg reg=((seed 74).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 74 (by decide) rfl

shrincs_block low75 := fixed 75
theorem at_75 : Row 75 := by
  intro s arg
  have st : Steps verifyImage ((seed 75).toState s 0x231c) 28 28 (low75.res.toState s) := computed low75 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low75.res.toState s).getMem a=memEval s low75.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low75.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low75.res.toState s).getReg reg=((seed 75).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 75 (by decide) rfl

shrincs_block low76 := fixed 76
theorem at_76 : Row 76 := by
  intro s arg
  have st : Steps verifyImage ((seed 76).toState s 0x231c) 21 21 (low76.res.toState s) := computed low76 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low76.res.toState s).getMem a=memEval s low76.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low76.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low76.res.toState s).getReg reg=((seed 76).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 76 (by decide) rfl

shrincs_block low77 := fixed 77
theorem at_77 : Row 77 := by
  intro s arg
  have st : Steps verifyImage ((seed 77).toState s 0x231c) 35 35 (low77.res.toState s) := computed low77 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low77.res.toState s).getMem a=memEval s low77.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low77.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low77.res.toState s).getReg reg=((seed 77).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 77 (by decide) rfl

shrincs_block low78 := fixed 78
theorem at_78 : Row 78 := by
  intro s arg
  have st : Steps verifyImage ((seed 78).toState s 0x231c) 35 35 (low78.res.toState s) := computed low78 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low78.res.toState s).getMem a=memEval s low78.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low78.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low78.res.toState s).getReg reg=((seed 78).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 78 (by decide) rfl

shrincs_block low79 := fixed 79
theorem at_79 : Row 79 := by
  intro s arg
  have st : Steps verifyImage ((seed 79).toState s 0x231c) 28 28 (low79.res.toState s) := computed low79 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low79.res.toState s).getMem a=memEval s low79.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low79.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low79.res.toState s).getReg reg=((seed 79).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 79 (by decide) rfl
theorem block_9 (i : Fin 8) : Row (72+i.val) := by
  fin_cases i
  · exact at_72
  · exact at_73
  · exact at_74
  · exact at_75
  · exact at_76
  · exact at_77
  · exact at_78
  · exact at_79
#print axioms block_9
end ShrincsGolfCandidate.Caps2833.WireLow
end
