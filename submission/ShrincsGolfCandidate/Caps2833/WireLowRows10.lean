import ShrincsGolfCandidate.Caps2833.WireLowRow
import ShrincsGolfCandidate.Caps2833.KeygenRodata

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


shrincs_block low80 := fixed 80
theorem at_80 : Row 80 := by
  intro s arg
  have st : Steps verifyImage ((seed 80).toState s 0x231c) 21 21 (low80.res.toState s) := computed low80 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low80.res.toState s).getMem a=memEval s low80.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low80.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low80.res.toState s).getReg reg=((seed 80).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 80 (by decide) rfl

shrincs_block low81 := fixed 81
theorem at_81 : Row 81 := by
  intro s arg
  have st : Steps verifyImage ((seed 81).toState s 0x231c) 35 35 (low81.res.toState s) := computed low81 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low81.res.toState s).getMem a=memEval s low81.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low81.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low81.res.toState s).getReg reg=((seed 81).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 81 (by decide) rfl

shrincs_block low82 := fixed 82
theorem at_82 : Row 82 := by
  intro s arg
  have st : Steps verifyImage ((seed 82).toState s 0x231c) 35 35 (low82.res.toState s) := computed low82 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low82.res.toState s).getMem a=memEval s low82.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low82.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low82.res.toState s).getReg reg=((seed 82).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 82 (by decide) rfl

shrincs_block low83 := fixed 83
theorem at_83 : Row 83 := by
  intro s arg
  have st : Steps verifyImage ((seed 83).toState s 0x231c) 28 28 (low83.res.toState s) := computed low83 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low83.res.toState s).getMem a=memEval s low83.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low83.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low83.res.toState s).getReg reg=((seed 83).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 83 (by decide) rfl

shrincs_block low84 := fixed 84
theorem at_84 : Row 84 := by
  intro s arg
  have st : Steps verifyImage ((seed 84).toState s 0x231c) 21 21 (low84.res.toState s) := computed low84 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low84.res.toState s).getMem a=memEval s low84.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low84.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low84.res.toState s).getReg reg=((seed 84).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 84 (by decide) rfl

shrincs_block low85 := fixed 85
theorem at_85 : Row 85 := by
  intro s arg
  have st : Steps verifyImage ((seed 85).toState s 0x231c) 35 35 (low85.res.toState s) := computed low85 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low85.res.toState s).getMem a=memEval s low85.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low85.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low85.res.toState s).getReg reg=((seed 85).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 85 (by decide) rfl

shrincs_block low86 := fixed 86
theorem at_86 : Row 86 := by
  intro s arg
  have st : Steps verifyImage ((seed 86).toState s 0x231c) 35 35 (low86.res.toState s) := computed low86 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low86.res.toState s).getMem a=memEval s low86.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low86.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low86.res.toState s).getReg reg=((seed 86).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 86 (by decide) rfl

shrincs_block low87 := fixed 87
theorem at_87 : Row 87 := by
  intro s arg
  have st : Steps verifyImage ((seed 87).toState s 0x231c) 28 28 (low87.res.toState s) := computed low87 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low87.res.toState s).getMem a=memEval s low87.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low87.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low87.res.toState s).getReg reg=((seed 87).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 87 (by decide) rfl
theorem block_10 (i : Fin 8) : Row (80+i.val) := by
  fin_cases i
  · exact at_80
  · exact at_81
  · exact at_82
  · exact at_83
  · exact at_84
  · exact at_85
  · exact at_86
  · exact at_87
#print axioms block_10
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


shrincs_block low88 := fixed 88
theorem at_88 : Row 88 := by
  intro s arg
  have st : Steps verifyImage ((seed 88).toState s 0x231c) 21 21 (low88.res.toState s) := computed low88 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low88.res.toState s).getMem a=memEval s low88.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low88.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low88.res.toState s).getReg reg=((seed 88).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 88 (by decide) rfl

shrincs_block low89 := fixed 89
theorem at_89 : Row 89 := by
  intro s arg
  have st : Steps verifyImage ((seed 89).toState s 0x231c) 35 35 (low89.res.toState s) := computed low89 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low89.res.toState s).getMem a=memEval s low89.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low89.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low89.res.toState s).getReg reg=((seed 89).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 89 (by decide) rfl

shrincs_block low90 := fixed 90
theorem at_90 : Row 90 := by
  intro s arg
  have st : Steps verifyImage ((seed 90).toState s 0x231c) 35 35 (low90.res.toState s) := computed low90 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low90.res.toState s).getMem a=memEval s low90.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low90.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low90.res.toState s).getReg reg=((seed 90).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 90 (by decide) rfl

shrincs_block low91 := fixed 91
theorem at_91 : Row 91 := by
  intro s arg
  have st : Steps verifyImage ((seed 91).toState s 0x231c) 28 28 (low91.res.toState s) := computed low91 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low91.res.toState s).getMem a=memEval s low91.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low91.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low91.res.toState s).getReg reg=((seed 91).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 91 (by decide) rfl

shrincs_block low92 := fixed 92
theorem at_92 : Row 92 := by
  intro s arg
  have st : Steps verifyImage ((seed 92).toState s 0x231c) 21 21 (low92.res.toState s) := computed low92 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low92.res.toState s).getMem a=memEval s low92.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low92.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low92.res.toState s).getReg reg=((seed 92).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 92 (by decide) rfl

shrincs_block low93 := fixed 93
theorem at_93 : Row 93 := by
  intro s arg
  have st : Steps verifyImage ((seed 93).toState s 0x231c) 35 35 (low93.res.toState s) := computed low93 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low93.res.toState s).getMem a=memEval s low93.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low93.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low93.res.toState s).getReg reg=((seed 93).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 93 (by decide) rfl

shrincs_block low94 := fixed 94
theorem at_94 : Row 94 := by
  intro s arg
  have st : Steps verifyImage ((seed 94).toState s 0x231c) 35 35 (low94.res.toState s) := computed low94 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low94.res.toState s).getMem a=memEval s low94.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low94.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low94.res.toState s).getReg reg=((seed 94).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 94 (by decide) rfl

shrincs_block low95 := fixed 95
theorem at_95 : Row 95 := by
  intro s arg
  have st : Steps verifyImage ((seed 95).toState s 0x231c) 28 28 (low95.res.toState s) := computed low95 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low95.res.toState s).getMem a=memEval s low95.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low95.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low95.res.toState s).getReg reg=((seed 95).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 95 (by decide) rfl
theorem block_11 (i : Fin 8) : Row (88+i.val) := by
  fin_cases i
  · exact at_88
  · exact at_89
  · exact at_90
  · exact at_91
  · exact at_92
  · exact at_93
  · exact at_94
  · exact at_95
#print axioms block_11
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


shrincs_block low96 := fixed 96
theorem at_96 : Row 96 := by
  intro s arg
  have st : Steps verifyImage ((seed 96).toState s 0x231c) 21 21 (low96.res.toState s) := computed low96 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low96.res.toState s).getMem a=memEval s low96.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low96.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low96.res.toState s).getReg reg=((seed 96).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 96 (by decide) rfl

shrincs_block low97 := fixed 97
theorem at_97 : Row 97 := by
  intro s arg
  have st : Steps verifyImage ((seed 97).toState s 0x231c) 35 35 (low97.res.toState s) := computed low97 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low97.res.toState s).getMem a=memEval s low97.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low97.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low97.res.toState s).getReg reg=((seed 97).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 97 (by decide) rfl

shrincs_block low98 := fixed 98
theorem at_98 : Row 98 := by
  intro s arg
  have st : Steps verifyImage ((seed 98).toState s 0x231c) 35 35 (low98.res.toState s) := computed low98 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low98.res.toState s).getMem a=memEval s low98.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low98.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low98.res.toState s).getReg reg=((seed 98).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 98 (by decide) rfl

shrincs_block low99 := fixed 99
theorem at_99 : Row 99 := by
  intro s arg
  have st : Steps verifyImage ((seed 99).toState s 0x231c) 28 28 (low99.res.toState s) := computed low99 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low99.res.toState s).getMem a=memEval s low99.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low99.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low99.res.toState s).getReg reg=((seed 99).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 99 (by decide) rfl

shrincs_block low100 := fixed 100
theorem at_100 : Row 100 := by
  intro s arg
  have st : Steps verifyImage ((seed 100).toState s 0x231c) 21 21 (low100.res.toState s) := computed low100 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low100.res.toState s).getMem a=memEval s low100.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low100.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low100.res.toState s).getReg reg=((seed 100).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 100 (by decide) rfl

shrincs_block low101 := fixed 101
theorem at_101 : Row 101 := by
  intro s arg
  have st : Steps verifyImage ((seed 101).toState s 0x231c) 35 35 (low101.res.toState s) := computed low101 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low101.res.toState s).getMem a=memEval s low101.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low101.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low101.res.toState s).getReg reg=((seed 101).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 101 (by decide) rfl

shrincs_block low102 := fixed 102
theorem at_102 : Row 102 := by
  intro s arg
  have st : Steps verifyImage ((seed 102).toState s 0x231c) 35 35 (low102.res.toState s) := computed low102 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low102.res.toState s).getMem a=memEval s low102.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low102.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low102.res.toState s).getReg reg=((seed 102).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 102 (by decide) rfl

shrincs_block low103 := fixed 103
theorem at_103 : Row 103 := by
  intro s arg
  have st : Steps verifyImage ((seed 103).toState s 0x231c) 28 28 (low103.res.toState s) := computed low103 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low103.res.toState s).getMem a=memEval s low103.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low103.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low103.res.toState s).getReg reg=((seed 103).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 103 (by decide) rfl
theorem block_12 (i : Fin 8) : Row (96+i.val) := by
  fin_cases i
  · exact at_96
  · exact at_97
  · exact at_98
  · exact at_99
  · exact at_100
  · exact at_101
  · exact at_102
  · exact at_103
#print axioms block_12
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


shrincs_block low104 := fixed 104
theorem at_104 : Row 104 := by
  intro s arg
  have st : Steps verifyImage ((seed 104).toState s 0x231c) 21 21 (low104.res.toState s) := computed low104 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low104.res.toState s).getMem a=memEval s low104.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low104.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low104.res.toState s).getReg reg=((seed 104).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 104 (by decide) rfl

shrincs_block low105 := fixed 105
theorem at_105 : Row 105 := by
  intro s arg
  have st : Steps verifyImage ((seed 105).toState s 0x231c) 35 35 (low105.res.toState s) := computed low105 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low105.res.toState s).getMem a=memEval s low105.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low105.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low105.res.toState s).getReg reg=((seed 105).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 105 (by decide) rfl

shrincs_block low106 := fixed 106
theorem at_106 : Row 106 := by
  intro s arg
  have st : Steps verifyImage ((seed 106).toState s 0x231c) 35 35 (low106.res.toState s) := computed low106 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low106.res.toState s).getMem a=memEval s low106.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low106.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low106.res.toState s).getReg reg=((seed 106).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 106 (by decide) rfl

shrincs_block low107 := fixed 107
theorem at_107 : Row 107 := by
  intro s arg
  have st : Steps verifyImage ((seed 107).toState s 0x231c) 28 28 (low107.res.toState s) := computed low107 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low107.res.toState s).getMem a=memEval s low107.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low107.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low107.res.toState s).getReg reg=((seed 107).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 107 (by decide) rfl

shrincs_block low108 := fixed 108
theorem at_108 : Row 108 := by
  intro s arg
  have st : Steps verifyImage ((seed 108).toState s 0x231c) 21 21 (low108.res.toState s) := computed low108 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low108.res.toState s).getMem a=memEval s low108.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low108.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low108.res.toState s).getReg reg=((seed 108).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 108 (by decide) rfl

shrincs_block low109 := fixed 109
theorem at_109 : Row 109 := by
  intro s arg
  have st : Steps verifyImage ((seed 109).toState s 0x231c) 35 35 (low109.res.toState s) := computed low109 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low109.res.toState s).getMem a=memEval s low109.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low109.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low109.res.toState s).getReg reg=((seed 109).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 109 (by decide) rfl

shrincs_block low110 := fixed 110
theorem at_110 : Row 110 := by
  intro s arg
  have st : Steps verifyImage ((seed 110).toState s 0x231c) 35 35 (low110.res.toState s) := computed low110 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low110.res.toState s).getMem a=memEval s low110.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low110.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low110.res.toState s).getReg reg=((seed 110).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 110 (by decide) rfl

shrincs_block low111 := fixed 111
theorem at_111 : Row 111 := by
  intro s arg
  have st : Steps verifyImage ((seed 111).toState s 0x231c) 28 28 (low111.res.toState s) := computed low111 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low111.res.toState s).getMem a=memEval s low111.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low111.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low111.res.toState s).getReg reg=((seed 111).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 111 (by decide) rfl
theorem block_13 (i : Fin 8) : Row (104+i.val) := by
  fin_cases i
  · exact at_104
  · exact at_105
  · exact at_106
  · exact at_107
  · exact at_108
  · exact at_109
  · exact at_110
  · exact at_111
#print axioms block_13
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


shrincs_block loRow112 := fixed 112
theorem at_112 : Row 112 := by
  intro s arg
  have st : Steps verifyImage ((seed 112).toState s 0x231c) 21 21 (loRow112.res.toState s) := computed loRow112 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (loRow112.res.toState s).getMem a=memEval s loRow112.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [loRow112.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (loRow112.res.toState s).getReg reg=((seed 112).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 112 (by decide) rfl

shrincs_block low113 := fixed 113
theorem at_113 : Row 113 := by
  intro s arg
  have st : Steps verifyImage ((seed 113).toState s 0x231c) 35 35 (low113.res.toState s) := computed low113 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low113.res.toState s).getMem a=memEval s low113.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low113.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low113.res.toState s).getReg reg=((seed 113).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 113 (by decide) rfl

shrincs_block low114 := fixed 114
theorem at_114 : Row 114 := by
  intro s arg
  have st : Steps verifyImage ((seed 114).toState s 0x231c) 35 35 (low114.res.toState s) := computed low114 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low114.res.toState s).getMem a=memEval s low114.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low114.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low114.res.toState s).getReg reg=((seed 114).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 114 (by decide) rfl

shrincs_block low115 := fixed 115
theorem at_115 : Row 115 := by
  intro s arg
  have st : Steps verifyImage ((seed 115).toState s 0x231c) 28 28 (low115.res.toState s) := computed low115 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low115.res.toState s).getMem a=memEval s low115.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low115.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low115.res.toState s).getReg reg=((seed 115).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 115 (by decide) rfl

shrincs_block low116 := fixed 116
theorem at_116 : Row 116 := by
  intro s arg
  have st : Steps verifyImage ((seed 116).toState s 0x231c) 21 21 (low116.res.toState s) := computed low116 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low116.res.toState s).getMem a=memEval s low116.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low116.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low116.res.toState s).getReg reg=((seed 116).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 116 (by decide) rfl

shrincs_block low117 := fixed 117
theorem at_117 : Row 117 := by
  intro s arg
  have st : Steps verifyImage ((seed 117).toState s 0x231c) 35 35 (low117.res.toState s) := computed low117 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low117.res.toState s).getMem a=memEval s low117.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low117.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low117.res.toState s).getReg reg=((seed 117).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 117 (by decide) rfl

shrincs_block low118 := fixed 118
theorem at_118 : Row 118 := by
  intro s arg
  have st : Steps verifyImage ((seed 118).toState s 0x231c) 35 35 (low118.res.toState s) := computed low118 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low118.res.toState s).getMem a=memEval s low118.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low118.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low118.res.toState s).getReg reg=((seed 118).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 118 (by decide) rfl

shrincs_block low119 := fixed 119
theorem at_119 : Row 119 := by
  intro s arg
  have st : Steps verifyImage ((seed 119).toState s 0x231c) 28 28 (low119.res.toState s) := computed low119 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low119.res.toState s).getMem a=memEval s low119.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low119.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low119.res.toState s).getReg reg=((seed 119).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 119 (by decide) rfl
theorem block_14 (i : Fin 8) : Row (112+i.val) := by
  fin_cases i
  · exact at_112
  · exact at_113
  · exact at_114
  · exact at_115
  · exact at_116
  · exact at_117
  · exact at_118
  · exact at_119
#print axioms block_14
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


shrincs_block low120 := fixed 120
theorem at_120 : Row 120 := by
  intro s arg
  have st : Steps verifyImage ((seed 120).toState s 0x231c) 21 21 (low120.res.toState s) := computed low120 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low120.res.toState s).getMem a=memEval s low120.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low120.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low120.res.toState s).getReg reg=((seed 120).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 120 (by decide) rfl

shrincs_block low121 := fixed 121
theorem at_121 : Row 121 := by
  intro s arg
  have st : Steps verifyImage ((seed 121).toState s 0x231c) 35 35 (low121.res.toState s) := computed low121 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low121.res.toState s).getMem a=memEval s low121.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low121.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low121.res.toState s).getReg reg=((seed 121).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 121 (by decide) rfl

shrincs_block low122 := fixed 122
theorem at_122 : Row 122 := by
  intro s arg
  have st : Steps verifyImage ((seed 122).toState s 0x231c) 35 35 (low122.res.toState s) := computed low122 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low122.res.toState s).getMem a=memEval s low122.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low122.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low122.res.toState s).getReg reg=((seed 122).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 122 (by decide) rfl

shrincs_block low123 := fixed 123
theorem at_123 : Row 123 := by
  intro s arg
  have st : Steps verifyImage ((seed 123).toState s 0x231c) 28 28 (low123.res.toState s) := computed low123 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low123.res.toState s).getMem a=memEval s low123.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low123.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low123.res.toState s).getReg reg=((seed 123).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 123 (by decide) rfl

shrincs_block low124 := fixed 124
theorem at_124 : Row 124 := by
  intro s arg
  have st : Steps verifyImage ((seed 124).toState s 0x231c) 21 21 (low124.res.toState s) := computed low124 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low124.res.toState s).getMem a=memEval s low124.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low124.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low124.res.toState s).getReg reg=((seed 124).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 124 (by decide) rfl

shrincs_block low125 := fixed 125
theorem at_125 : Row 125 := by
  intro s arg
  have st : Steps verifyImage ((seed 125).toState s 0x231c) 35 35 (low125.res.toState s) := computed low125 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low125.res.toState s).getMem a=memEval s low125.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low125.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low125.res.toState s).getReg reg=((seed 125).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 125 (by decide) rfl

shrincs_block low126 := fixed 126
theorem at_126 : Row 126 := by
  intro s arg
  have st : Steps verifyImage ((seed 126).toState s 0x231c) 35 35 (low126.res.toState s) := computed low126 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low126.res.toState s).getMem a=memEval s low126.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low126.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low126.res.toState s).getReg reg=((seed 126).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 126 (by decide) rfl

shrincs_block low127 := fixed 127
theorem at_127 : Row 127 := by
  intro s arg
  have st : Steps verifyImage ((seed 127).toState s 0x231c) 28 28 (low127.res.toState s) := computed low127 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low127.res.toState s).getMem a=memEval s low127.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low127.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low127.res.toState s).getReg reg=((seed 127).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 127 (by decide) rfl
theorem block_15 (i : Fin 8) : Row (120+i.val) := by
  fin_cases i
  · exact at_120
  · exact at_121
  · exact at_122
  · exact at_123
  · exact at_124
  · exact at_125
  · exact at_126
  · exact at_127
#print axioms block_15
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


shrincs_block low128 := fixed 128
theorem at_128 : Row 128 := by
  intro s arg
  have st : Steps verifyImage ((seed 128).toState s 0x231c) 21 21 (low128.res.toState s) := computed low128 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low128.res.toState s).getMem a=memEval s low128.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low128.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low128.res.toState s).getReg reg=((seed 128).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 128 (by decide) rfl

shrincs_block low129 := fixed 129
theorem at_129 : Row 129 := by
  intro s arg
  have st : Steps verifyImage ((seed 129).toState s 0x231c) 35 35 (low129.res.toState s) := computed low129 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low129.res.toState s).getMem a=memEval s low129.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low129.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low129.res.toState s).getReg reg=((seed 129).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 129 (by decide) rfl

shrincs_block low130 := fixed 130
theorem at_130 : Row 130 := by
  intro s arg
  have st : Steps verifyImage ((seed 130).toState s 0x231c) 35 35 (low130.res.toState s) := computed low130 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low130.res.toState s).getMem a=memEval s low130.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low130.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low130.res.toState s).getReg reg=((seed 130).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 130 (by decide) rfl

shrincs_block low131 := fixed 131
theorem at_131 : Row 131 := by
  intro s arg
  have st : Steps verifyImage ((seed 131).toState s 0x231c) 28 28 (low131.res.toState s) := computed low131 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low131.res.toState s).getMem a=memEval s low131.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low131.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low131.res.toState s).getReg reg=((seed 131).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 131 (by decide) rfl

shrincs_block low132 := fixed 132
theorem at_132 : Row 132 := by
  intro s arg
  have st : Steps verifyImage ((seed 132).toState s 0x231c) 21 21 (low132.res.toState s) := computed low132 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low132.res.toState s).getMem a=memEval s low132.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low132.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low132.res.toState s).getReg reg=((seed 132).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 132 (by decide) rfl

shrincs_block low133 := fixed 133
theorem at_133 : Row 133 := by
  intro s arg
  have st : Steps verifyImage ((seed 133).toState s 0x231c) 35 35 (low133.res.toState s) := computed low133 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low133.res.toState s).getMem a=memEval s low133.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low133.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low133.res.toState s).getReg reg=((seed 133).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 133 (by decide) rfl

shrincs_block low134 := fixed 134
theorem at_134 : Row 134 := by
  intro s arg
  have st : Steps verifyImage ((seed 134).toState s 0x231c) 35 35 (low134.res.toState s) := computed low134 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low134.res.toState s).getMem a=memEval s low134.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low134.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low134.res.toState s).getReg reg=((seed 134).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 134 (by decide) rfl

shrincs_block low135 := fixed 135
theorem at_135 : Row 135 := by
  intro s arg
  have st : Steps verifyImage ((seed 135).toState s 0x231c) 28 28 (low135.res.toState s) := computed low135 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low135.res.toState s).getMem a=memEval s low135.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low135.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low135.res.toState s).getReg reg=((seed 135).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 135 (by decide) rfl
theorem block_16 (i : Fin 8) : Row (128+i.val) := by
  fin_cases i
  · exact at_128
  · exact at_129
  · exact at_130
  · exact at_131
  · exact at_132
  · exact at_133
  · exact at_134
  · exact at_135
#print axioms block_16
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


shrincs_block low136 := fixed 136
theorem at_136 : Row 136 := by
  intro s arg
  have st : Steps verifyImage ((seed 136).toState s 0x231c) 21 21 (low136.res.toState s) := computed low136 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low136.res.toState s).getMem a=memEval s low136.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low136.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low136.res.toState s).getReg reg=((seed 136).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 136 (by decide) rfl

shrincs_block low137 := fixed 137
theorem at_137 : Row 137 := by
  intro s arg
  have st : Steps verifyImage ((seed 137).toState s 0x231c) 35 35 (low137.res.toState s) := computed low137 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low137.res.toState s).getMem a=memEval s low137.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low137.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low137.res.toState s).getReg reg=((seed 137).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 137 (by decide) rfl

shrincs_block low138 := fixed 138
theorem at_138 : Row 138 := by
  intro s arg
  have st : Steps verifyImage ((seed 138).toState s 0x231c) 35 35 (low138.res.toState s) := computed low138 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low138.res.toState s).getMem a=memEval s low138.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low138.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low138.res.toState s).getReg reg=((seed 138).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 138 (by decide) rfl

shrincs_block low139 := fixed 139
theorem at_139 : Row 139 := by
  intro s arg
  have st : Steps verifyImage ((seed 139).toState s 0x231c) 28 28 (low139.res.toState s) := computed low139 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low139.res.toState s).getMem a=memEval s low139.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low139.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low139.res.toState s).getReg reg=((seed 139).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 139 (by decide) rfl

shrincs_block low140 := fixed 140
theorem at_140 : Row 140 := by
  intro s arg
  have st : Steps verifyImage ((seed 140).toState s 0x231c) 21 21 (low140.res.toState s) := computed low140 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low140.res.toState s).getMem a=memEval s low140.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low140.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low140.res.toState s).getReg reg=((seed 140).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 140 (by decide) rfl

shrincs_block low141 := fixed 141
theorem at_141 : Row 141 := by
  intro s arg
  have st : Steps verifyImage ((seed 141).toState s 0x231c) 35 35 (low141.res.toState s) := computed low141 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low141.res.toState s).getMem a=memEval s low141.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low141.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low141.res.toState s).getReg reg=((seed 141).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 141 (by decide) rfl

shrincs_block low142 := fixed 142
theorem at_142 : Row 142 := by
  intro s arg
  have st : Steps verifyImage ((seed 142).toState s 0x231c) 35 35 (low142.res.toState s) := computed low142 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low142.res.toState s).getMem a=memEval s low142.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low142.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low142.res.toState s).getReg reg=((seed 142).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 142 (by decide) rfl

shrincs_block low143 := fixed 143
theorem at_143 : Row 143 := by
  intro s arg
  have st : Steps verifyImage ((seed 143).toState s 0x231c) 28 28 (low143.res.toState s) := computed low143 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low143.res.toState s).getMem a=memEval s low143.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low143.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low143.res.toState s).getReg reg=((seed 143).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 143 (by decide) rfl
theorem block_17 (i : Fin 8) : Row (136+i.val) := by
  fin_cases i
  · exact at_136
  · exact at_137
  · exact at_138
  · exact at_139
  · exact at_140
  · exact at_141
  · exact at_142
  · exact at_143
#print axioms block_17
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


shrincs_block low144 := fixed 144
theorem at_144 : Row 144 := by
  intro s arg
  have st : Steps verifyImage ((seed 144).toState s 0x231c) 21 21 (low144.res.toState s) := computed low144 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low144.res.toState s).getMem a=memEval s low144.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low144.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low144.res.toState s).getReg reg=((seed 144).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 144 (by decide) rfl

shrincs_block low145 := fixed 145
theorem at_145 : Row 145 := by
  intro s arg
  have st : Steps verifyImage ((seed 145).toState s 0x231c) 35 35 (low145.res.toState s) := computed low145 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low145.res.toState s).getMem a=memEval s low145.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low145.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low145.res.toState s).getReg reg=((seed 145).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 145 (by decide) rfl

shrincs_block low146 := fixed 146
theorem at_146 : Row 146 := by
  intro s arg
  have st : Steps verifyImage ((seed 146).toState s 0x231c) 35 35 (low146.res.toState s) := computed low146 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low146.res.toState s).getMem a=memEval s low146.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low146.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low146.res.toState s).getReg reg=((seed 146).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 146 (by decide) rfl

shrincs_block low147 := fixed 147
theorem at_147 : Row 147 := by
  intro s arg
  have st : Steps verifyImage ((seed 147).toState s 0x231c) 28 28 (low147.res.toState s) := computed low147 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low147.res.toState s).getMem a=memEval s low147.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low147.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low147.res.toState s).getReg reg=((seed 147).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 147 (by decide) rfl

shrincs_block low148 := fixed 148
theorem at_148 : Row 148 := by
  intro s arg
  have st : Steps verifyImage ((seed 148).toState s 0x231c) 21 21 (low148.res.toState s) := computed low148 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low148.res.toState s).getMem a=memEval s low148.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low148.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low148.res.toState s).getReg reg=((seed 148).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 148 (by decide) rfl

shrincs_block low149 := fixed 149
theorem at_149 : Row 149 := by
  intro s arg
  have st : Steps verifyImage ((seed 149).toState s 0x231c) 35 35 (low149.res.toState s) := computed low149 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low149.res.toState s).getMem a=memEval s low149.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low149.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low149.res.toState s).getReg reg=((seed 149).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 149 (by decide) rfl

shrincs_block low150 := fixed 150
theorem at_150 : Row 150 := by
  intro s arg
  have st : Steps verifyImage ((seed 150).toState s 0x231c) 35 35 (low150.res.toState s) := computed low150 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low150.res.toState s).getMem a=memEval s low150.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low150.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low150.res.toState s).getReg reg=((seed 150).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 150 (by decide) rfl

shrincs_block low151 := fixed 151
theorem at_151 : Row 151 := by
  intro s arg
  have st : Steps verifyImage ((seed 151).toState s 0x231c) 28 28 (low151.res.toState s) := computed low151 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low151.res.toState s).getMem a=memEval s low151.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low151.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low151.res.toState s).getReg reg=((seed 151).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 151 (by decide) rfl
theorem block_18 (i : Fin 8) : Row (144+i.val) := by
  fin_cases i
  · exact at_144
  · exact at_145
  · exact at_146
  · exact at_147
  · exact at_148
  · exact at_149
  · exact at_150
  · exact at_151
#print axioms block_18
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


shrincs_block low152 := fixed 152
theorem at_152 : Row 152 := by
  intro s arg
  have st : Steps verifyImage ((seed 152).toState s 0x231c) 21 21 (low152.res.toState s) := computed low152 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low152.res.toState s).getMem a=memEval s low152.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low152.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low152.res.toState s).getReg reg=((seed 152).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 152 (by decide) rfl

shrincs_block low153 := fixed 153
theorem at_153 : Row 153 := by
  intro s arg
  have st : Steps verifyImage ((seed 153).toState s 0x231c) 35 35 (low153.res.toState s) := computed low153 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low153.res.toState s).getMem a=memEval s low153.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low153.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low153.res.toState s).getReg reg=((seed 153).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 153 (by decide) rfl

shrincs_block low154 := fixed 154
theorem at_154 : Row 154 := by
  intro s arg
  have st : Steps verifyImage ((seed 154).toState s 0x231c) 35 35 (low154.res.toState s) := computed low154 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low154.res.toState s).getMem a=memEval s low154.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low154.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low154.res.toState s).getReg reg=((seed 154).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 154 (by decide) rfl

shrincs_block low155 := fixed 155
theorem at_155 : Row 155 := by
  intro s arg
  have st : Steps verifyImage ((seed 155).toState s 0x231c) 28 28 (low155.res.toState s) := computed low155 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low155.res.toState s).getMem a=memEval s low155.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low155.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low155.res.toState s).getReg reg=((seed 155).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 155 (by decide) rfl

shrincs_block low156 := fixed 156
theorem at_156 : Row 156 := by
  intro s arg
  have st : Steps verifyImage ((seed 156).toState s 0x231c) 21 21 (low156.res.toState s) := computed low156 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low156.res.toState s).getMem a=memEval s low156.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low156.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low156.res.toState s).getReg reg=((seed 156).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 156 (by decide) rfl

shrincs_block low157 := fixed 157
theorem at_157 : Row 157 := by
  intro s arg
  have st : Steps verifyImage ((seed 157).toState s 0x231c) 35 35 (low157.res.toState s) := computed low157 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low157.res.toState s).getMem a=memEval s low157.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low157.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low157.res.toState s).getReg reg=((seed 157).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 157 (by decide) rfl

shrincs_block low158 := fixed 158
theorem at_158 : Row 158 := by
  intro s arg
  have st : Steps verifyImage ((seed 158).toState s 0x231c) 35 35 (low158.res.toState s) := computed low158 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low158.res.toState s).getMem a=memEval s low158.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low158.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low158.res.toState s).getReg reg=((seed 158).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 158 (by decide) rfl

shrincs_block low159 := fixed 159
theorem at_159 : Row 159 := by
  intro s arg
  have st : Steps verifyImage ((seed 159).toState s 0x231c) 28 28 (low159.res.toState s) := computed low159 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low159.res.toState s).getMem a=memEval s low159.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low159.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low159.res.toState s).getReg reg=((seed 159).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 159 (by decide) rfl
theorem block_19 (i : Fin 8) : Row (152+i.val) := by
  fin_cases i
  · exact at_152
  · exact at_153
  · exact at_154
  · exact at_155
  · exact at_156
  · exact at_157
  · exact at_158
  · exact at_159
#print axioms block_19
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


shrincs_block low160 := fixed 160
theorem at_160 : Row 160 := by
  intro s arg
  have st : Steps verifyImage ((seed 160).toState s 0x231c) 21 21 (low160.res.toState s) := computed low160 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low160.res.toState s).getMem a=memEval s low160.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low160.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low160.res.toState s).getReg reg=((seed 160).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 160 (by decide) rfl

shrincs_block low161 := fixed 161
theorem at_161 : Row 161 := by
  intro s arg
  have st : Steps verifyImage ((seed 161).toState s 0x231c) 35 35 (low161.res.toState s) := computed low161 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low161.res.toState s).getMem a=memEval s low161.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low161.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low161.res.toState s).getReg reg=((seed 161).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 161 (by decide) rfl

shrincs_block low162 := fixed 162
theorem at_162 : Row 162 := by
  intro s arg
  have st : Steps verifyImage ((seed 162).toState s 0x231c) 35 35 (low162.res.toState s) := computed low162 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low162.res.toState s).getMem a=memEval s low162.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low162.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low162.res.toState s).getReg reg=((seed 162).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 162 (by decide) rfl

shrincs_block low163 := fixed 163
theorem at_163 : Row 163 := by
  intro s arg
  have st : Steps verifyImage ((seed 163).toState s 0x231c) 28 28 (low163.res.toState s) := computed low163 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low163.res.toState s).getMem a=memEval s low163.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low163.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low163.res.toState s).getReg reg=((seed 163).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 163 (by decide) rfl

shrincs_block low164 := fixed 164
theorem at_164 : Row 164 := by
  intro s arg
  have st : Steps verifyImage ((seed 164).toState s 0x231c) 21 21 (low164.res.toState s) := computed low164 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low164.res.toState s).getMem a=memEval s low164.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low164.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low164.res.toState s).getReg reg=((seed 164).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 164 (by decide) rfl

shrincs_block low165 := fixed 165
theorem at_165 : Row 165 := by
  intro s arg
  have st : Steps verifyImage ((seed 165).toState s 0x231c) 35 35 (low165.res.toState s) := computed low165 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low165.res.toState s).getMem a=memEval s low165.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low165.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low165.res.toState s).getReg reg=((seed 165).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 165 (by decide) rfl

shrincs_block low166 := fixed 166
theorem at_166 : Row 166 := by
  intro s arg
  have st : Steps verifyImage ((seed 166).toState s 0x231c) 35 35 (low166.res.toState s) := computed low166 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low166.res.toState s).getMem a=memEval s low166.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low166.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low166.res.toState s).getReg reg=((seed 166).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 166 (by decide) rfl

shrincs_block low167 := fixed 167
theorem at_167 : Row 167 := by
  intro s arg
  have st : Steps verifyImage ((seed 167).toState s 0x231c) 28 28 (low167.res.toState s) := computed low167 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low167.res.toState s).getMem a=memEval s low167.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low167.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low167.res.toState s).getReg reg=((seed 167).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 167 (by decide) rfl
theorem block_20 (i : Fin 8) : Row (160+i.val) := by
  fin_cases i
  · exact at_160
  · exact at_161
  · exact at_162
  · exact at_163
  · exact at_164
  · exact at_165
  · exact at_166
  · exact at_167
#print axioms block_20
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


shrincs_block low168 := fixed 168
theorem at_168 : Row 168 := by
  intro s arg
  have st : Steps verifyImage ((seed 168).toState s 0x231c) 21 21 (low168.res.toState s) := computed low168 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low168.res.toState s).getMem a=memEval s low168.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low168.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low168.res.toState s).getReg reg=((seed 168).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 168 (by decide) rfl

shrincs_block low169 := fixed 169
theorem at_169 : Row 169 := by
  intro s arg
  have st : Steps verifyImage ((seed 169).toState s 0x231c) 35 35 (low169.res.toState s) := computed low169 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low169.res.toState s).getMem a=memEval s low169.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low169.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low169.res.toState s).getReg reg=((seed 169).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 169 (by decide) rfl

shrincs_block low170 := fixed 170
theorem at_170 : Row 170 := by
  intro s arg
  have st : Steps verifyImage ((seed 170).toState s 0x231c) 35 35 (low170.res.toState s) := computed low170 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low170.res.toState s).getMem a=memEval s low170.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low170.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low170.res.toState s).getReg reg=((seed 170).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 170 (by decide) rfl

shrincs_block low171 := fixed 171
theorem at_171 : Row 171 := by
  intro s arg
  have st : Steps verifyImage ((seed 171).toState s 0x231c) 28 28 (low171.res.toState s) := computed low171 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low171.res.toState s).getMem a=memEval s low171.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low171.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low171.res.toState s).getReg reg=((seed 171).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 171 (by decide) rfl
theorem block_21 (i : Fin 4) : Row (168+i.val) := by
  fin_cases i
  · exact at_168
  · exact at_169
  · exact at_170
  · exact at_171
#print axioms block_21
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
set_option maxHeartbeats 350000
theorem all_rows (i : Fin 172) : Row i.val := by
  have cap:=i.isLt
  by_cases h0 : i.val<8
  · have row:=block_0 (⟨i.val-0,by omega⟩ : Fin 8)
    change Row (0+(i.val-0)) at row
    simpa only [show 0+(i.val-0)=i.val by omega] using row
  by_cases h1 : i.val<16
  · have row:=block_1 (⟨i.val-8,by omega⟩ : Fin 8)
    change Row (8+(i.val-8)) at row
    simpa only [show 8+(i.val-8)=i.val by omega] using row
  by_cases h2 : i.val<24
  · have row:=block_2 (⟨i.val-16,by omega⟩ : Fin 8)
    change Row (16+(i.val-16)) at row
    simpa only [show 16+(i.val-16)=i.val by omega] using row
  by_cases h3 : i.val<32
  · have row:=block_3 (⟨i.val-24,by omega⟩ : Fin 8)
    change Row (24+(i.val-24)) at row
    simpa only [show 24+(i.val-24)=i.val by omega] using row
  by_cases h4 : i.val<40
  · have row:=block_4 (⟨i.val-32,by omega⟩ : Fin 8)
    change Row (32+(i.val-32)) at row
    simpa only [show 32+(i.val-32)=i.val by omega] using row
  by_cases h5 : i.val<48
  · have row:=block_5 (⟨i.val-40,by omega⟩ : Fin 8)
    change Row (40+(i.val-40)) at row
    simpa only [show 40+(i.val-40)=i.val by omega] using row
  by_cases h6 : i.val<56
  · have row:=block_6 (⟨i.val-48,by omega⟩ : Fin 8)
    change Row (48+(i.val-48)) at row
    simpa only [show 48+(i.val-48)=i.val by omega] using row
  by_cases h7 : i.val<64
  · have row:=block_7 (⟨i.val-56,by omega⟩ : Fin 8)
    change Row (56+(i.val-56)) at row
    simpa only [show 56+(i.val-56)=i.val by omega] using row
  by_cases h8 : i.val<72
  · have row:=block_8 (⟨i.val-64,by omega⟩ : Fin 8)
    change Row (64+(i.val-64)) at row
    simpa only [show 64+(i.val-64)=i.val by omega] using row
  by_cases h9 : i.val<80
  · have row:=block_9 (⟨i.val-72,by omega⟩ : Fin 8)
    change Row (72+(i.val-72)) at row
    simpa only [show 72+(i.val-72)=i.val by omega] using row
  by_cases h10 : i.val<88
  · have row:=block_10 (⟨i.val-80,by omega⟩ : Fin 8)
    change Row (80+(i.val-80)) at row
    simpa only [show 80+(i.val-80)=i.val by omega] using row
  by_cases h11 : i.val<96
  · have row:=block_11 (⟨i.val-88,by omega⟩ : Fin 8)
    change Row (88+(i.val-88)) at row
    simpa only [show 88+(i.val-88)=i.val by omega] using row
  by_cases h12 : i.val<104
  · have row:=block_12 (⟨i.val-96,by omega⟩ : Fin 8)
    change Row (96+(i.val-96)) at row
    simpa only [show 96+(i.val-96)=i.val by omega] using row
  by_cases h13 : i.val<112
  · have row:=block_13 (⟨i.val-104,by omega⟩ : Fin 8)
    change Row (104+(i.val-104)) at row
    simpa only [show 104+(i.val-104)=i.val by omega] using row
  by_cases h14 : i.val<120
  · have row:=block_14 (⟨i.val-112,by omega⟩ : Fin 8)
    change Row (112+(i.val-112)) at row
    simpa only [show 112+(i.val-112)=i.val by omega] using row
  by_cases h15 : i.val<128
  · have row:=block_15 (⟨i.val-120,by omega⟩ : Fin 8)
    change Row (120+(i.val-120)) at row
    simpa only [show 120+(i.val-120)=i.val by omega] using row
  by_cases h16 : i.val<136
  · have row:=block_16 (⟨i.val-128,by omega⟩ : Fin 8)
    change Row (128+(i.val-128)) at row
    simpa only [show 128+(i.val-128)=i.val by omega] using row
  by_cases h17 : i.val<144
  · have row:=block_17 (⟨i.val-136,by omega⟩ : Fin 8)
    change Row (136+(i.val-136)) at row
    simpa only [show 136+(i.val-136)=i.val by omega] using row
  by_cases h18 : i.val<152
  · have row:=block_18 (⟨i.val-144,by omega⟩ : Fin 8)
    change Row (144+(i.val-144)) at row
    simpa only [show 144+(i.val-144)=i.val by omega] using row
  by_cases h19 : i.val<160
  · have row:=block_19 (⟨i.val-152,by omega⟩ : Fin 8)
    change Row (152+(i.val-152)) at row
    simpa only [show 152+(i.val-152)=i.val by omega] using row
  by_cases h20 : i.val<168
  · have row:=block_20 (⟨i.val-160,by omega⟩ : Fin 8)
    change Row (160+(i.val-160)) at row
    simpa only [show 160+(i.val-160)=i.val by omega] using row
  by_cases h21 : i.val<172
  · have row:=block_21 (⟨i.val-168,by omega⟩ : Fin 4)
    change Row (168+(i.val-168)) at row
    simpa only [show 168+(i.val-168)=i.val by omega] using row
  omega
#print axioms all_rows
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


theorem tight_0 : TightRow 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 0).toState s 0x231c) 21 21 (low0.res.toState s) := computed low0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low0.res.toState s).getMem a=memEval s low0.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low0.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low0.res.toState s).getReg reg=((seed 0).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 0 (by decide) rfl

theorem tight_1 : TightRow 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 1).toState s 0x231c) 35 35 (low1.res.toState s) := computed low1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low1.res.toState s).getMem a=memEval s low1.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low1.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low1.res.toState s).getReg reg=((seed 1).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 1 (by decide) rfl

theorem tight_2 : TightRow 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 2).toState s 0x231c) 35 35 (low2.res.toState s) := computed low2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low2.res.toState s).getMem a=memEval s low2.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low2.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low2.res.toState s).getReg reg=((seed 2).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 2 (by decide) rfl

theorem tight_3 : TightRow 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 3).toState s 0x231c) 28 28 (low3.res.toState s) := computed low3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low3.res.toState s).getMem a=memEval s low3.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low3.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low3.res.toState s).getReg reg=((seed 3).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 3 (by decide) rfl

theorem tight_4 : TightRow 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 4).toState s 0x231c) 21 21 (low4.res.toState s) := computed low4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low4.res.toState s).getMem a=memEval s low4.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low4.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low4.res.toState s).getReg reg=((seed 4).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 4 (by decide) rfl

theorem tight_5 : TightRow 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 5).toState s 0x231c) 35 35 (low5.res.toState s) := computed low5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low5.res.toState s).getMem a=memEval s low5.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low5.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low5.res.toState s).getReg reg=((seed 5).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 5 (by decide) rfl

theorem tight_6 : TightRow 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 6).toState s 0x231c) 35 35 (low6.res.toState s) := computed low6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low6.res.toState s).getMem a=memEval s low6.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low6.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low6.res.toState s).getReg reg=((seed 6).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 6 (by decide) rfl

theorem tight_7 : TightRow 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 7).toState s 0x231c) 28 28 (low7.res.toState s) := computed low7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low7.res.toState s).getMem a=memEval s low7.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low7.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low7.res.toState s).getReg reg=((seed 7).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 7 (by decide) rfl
theorem tightBlock_0 (i : Fin 8) : TightRow (0+i.val) := by
  fin_cases i
  · exact tight_0
  · exact tight_1
  · exact tight_2
  · exact tight_3
  · exact tight_4
  · exact tight_5
  · exact tight_6
  · exact tight_7
#print axioms tightBlock_0
end ShrincsGolfCandidate.Caps2833.WireLow
end
