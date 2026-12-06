import ShrincsGolfCandidate.Caps2833.WireLowRow
import ShrincsGolfCandidate.Caps2833.WireLowRows10

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


theorem tight_8 : TightRow 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 8).toState s 0x231c) 21 21 (low8.res.toState s) := computed low8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low8.res.toState s).getMem a=memEval s low8.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low8.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low8.res.toState s).getReg reg=((seed 8).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 8 (by decide) rfl

theorem tight_9 : TightRow 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 9).toState s 0x231c) 35 35 (low9.res.toState s) := computed low9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low9.res.toState s).getMem a=memEval s low9.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low9.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low9.res.toState s).getReg reg=((seed 9).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 9 (by decide) rfl

theorem tight_10 : TightRow 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 10).toState s 0x231c) 35 35 (low10.res.toState s) := computed low10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low10.res.toState s).getMem a=memEval s low10.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low10.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low10.res.toState s).getReg reg=((seed 10).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 10 (by decide) rfl

theorem tight_11 : TightRow 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 11).toState s 0x231c) 28 28 (low11.res.toState s) := computed low11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low11.res.toState s).getMem a=memEval s low11.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low11.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low11.res.toState s).getReg reg=((seed 11).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 11 (by decide) rfl

theorem tight_12 : TightRow 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 12).toState s 0x231c) 21 21 (low12.res.toState s) := computed low12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low12.res.toState s).getMem a=memEval s low12.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low12.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low12.res.toState s).getReg reg=((seed 12).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 12 (by decide) rfl

theorem tight_13 : TightRow 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 13).toState s 0x231c) 35 35 (low13.res.toState s) := computed low13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low13.res.toState s).getMem a=memEval s low13.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low13.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low13.res.toState s).getReg reg=((seed 13).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 13 (by decide) rfl

theorem tight_14 : TightRow 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 14).toState s 0x231c) 35 35 (low14.res.toState s) := computed low14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low14.res.toState s).getMem a=memEval s low14.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low14.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low14.res.toState s).getReg reg=((seed 14).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 14 (by decide) rfl

theorem tight_15 : TightRow 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 15).toState s 0x231c) 28 28 (low15.res.toState s) := computed low15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low15.res.toState s).getMem a=memEval s low15.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low15.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low15.res.toState s).getReg reg=((seed 15).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 15 (by decide) rfl
theorem tightBlock_1 (i : Fin 8) : TightRow (8+i.val) := by
  fin_cases i
  · exact tight_8
  · exact tight_9
  · exact tight_10
  · exact tight_11
  · exact tight_12
  · exact tight_13
  · exact tight_14
  · exact tight_15
#print axioms tightBlock_1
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


theorem tight_16 : TightRow 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 16).toState s 0x231c) 21 21 (low16.res.toState s) := computed low16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low16.res.toState s).getMem a=memEval s low16.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low16.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low16.res.toState s).getReg reg=((seed 16).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 16 (by decide) rfl

theorem tight_17 : TightRow 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 17).toState s 0x231c) 35 35 (low17.res.toState s) := computed low17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low17.res.toState s).getMem a=memEval s low17.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low17.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low17.res.toState s).getReg reg=((seed 17).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 17 (by decide) rfl

theorem tight_18 : TightRow 18 := by
  intro s arg
  have st : Steps verifyImage ((seed 18).toState s 0x231c) 35 35 (low18.res.toState s) := computed low18 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low18.res.toState s).getMem a=memEval s low18.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low18.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low18.res.toState s).getReg reg=((seed 18).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 18 (by decide) rfl

theorem tight_19 : TightRow 19 := by
  intro s arg
  have st : Steps verifyImage ((seed 19).toState s 0x231c) 28 28 (low19.res.toState s) := computed low19 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low19.res.toState s).getMem a=memEval s low19.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low19.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low19.res.toState s).getReg reg=((seed 19).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 19 (by decide) rfl

theorem tight_20 : TightRow 20 := by
  intro s arg
  have st : Steps verifyImage ((seed 20).toState s 0x231c) 21 21 (low20.res.toState s) := computed low20 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,21,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low20.res.toState s).getMem a=memEval s low20.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low20.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low20.res.toState s).getReg reg=((seed 20).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 20 (by decide) rfl

theorem tight_21 : TightRow 21 := by
  intro s arg
  have st : Steps verifyImage ((seed 21).toState s 0x231c) 35 35 (low21.res.toState s) := computed low21 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low21.res.toState s).getMem a=memEval s low21.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low21.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low21.res.toState s).getReg reg=((seed 21).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 21 (by decide) rfl

theorem tight_22 : TightRow 22 := by
  intro s arg
  have st : Steps verifyImage ((seed 22).toState s 0x231c) 35 35 (low22.res.toState s) := computed low22 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,35,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low22.res.toState s).getMem a=memEval s low22.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low22.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low22.res.toState s).getReg reg=((seed 22).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 22 (by decide) rfl

theorem tight_23 : TightRow 23 := by
  intro s arg
  have st : Steps verifyImage ((seed 23).toState s 0x231c) 28 28 (low23.res.toState s) := computed low23 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,28,st,by decide,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have access (a : Word) : (low23.res.toState s).getMem a=memEval s low23.res.st.mem a := rfl
    refine ⟨?_,?_,?_⟩ <;> rw [access] <;> simp only [low23.res,memEval,Addr.eval,E.eval,BinOp.eval,StoreKind.merge,base,retained32,merged,sourceWord]
    all_goals first | (rw [←low_mask]; rfl) | rfl | exact cleared _
  · intro reg hr
    have same : (low23.res.toState s).getReg reg=((seed 23).toState s 0x231c).getReg reg := by
      cases reg <;> first | exact (hr (by decide)).elim | rfl
    rw [seed_eq arg] at same;exact same
  · exact limit_frame _ _ 23 (by decide) rfl
theorem tightBlock_2 (i : Fin 8) : TightRow (16+i.val) := by
  fin_cases i
  · exact tight_16
  · exact tight_17
  · exact tight_18
  · exact tight_19
  · exact tight_20
  · exact tight_21
  · exact tight_22
  · exact tight_23
#print axioms tightBlock_2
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


theorem tight_24 : TightRow 24 := by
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

theorem tight_25 : TightRow 25 := by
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

theorem tight_26 : TightRow 26 := by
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

theorem tight_27 : TightRow 27 := by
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

theorem tight_28 : TightRow 28 := by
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

theorem tight_29 : TightRow 29 := by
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

theorem tight_30 : TightRow 30 := by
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

theorem tight_31 : TightRow 31 := by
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
theorem tightBlock_3 (i : Fin 8) : TightRow (24+i.val) := by
  fin_cases i
  · exact tight_24
  · exact tight_25
  · exact tight_26
  · exact tight_27
  · exact tight_28
  · exact tight_29
  · exact tight_30
  · exact tight_31
#print axioms tightBlock_3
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


theorem tight_32 : TightRow 32 := by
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

theorem tight_33 : TightRow 33 := by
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

theorem tight_34 : TightRow 34 := by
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

theorem tight_35 : TightRow 35 := by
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

theorem tight_36 : TightRow 36 := by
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

theorem tight_37 : TightRow 37 := by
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

theorem tight_38 : TightRow 38 := by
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

theorem tight_39 : TightRow 39 := by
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
theorem tightBlock_4 (i : Fin 8) : TightRow (32+i.val) := by
  fin_cases i
  · exact tight_32
  · exact tight_33
  · exact tight_34
  · exact tight_35
  · exact tight_36
  · exact tight_37
  · exact tight_38
  · exact tight_39
#print axioms tightBlock_4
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


theorem tight_40 : TightRow 40 := by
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

theorem tight_41 : TightRow 41 := by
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

theorem tight_42 : TightRow 42 := by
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

theorem tight_43 : TightRow 43 := by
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

theorem tight_44 : TightRow 44 := by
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

theorem tight_45 : TightRow 45 := by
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

theorem tight_46 : TightRow 46 := by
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

theorem tight_47 : TightRow 47 := by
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
theorem tightBlock_5 (i : Fin 8) : TightRow (40+i.val) := by
  fin_cases i
  · exact tight_40
  · exact tight_41
  · exact tight_42
  · exact tight_43
  · exact tight_44
  · exact tight_45
  · exact tight_46
  · exact tight_47
#print axioms tightBlock_5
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


theorem tight_48 : TightRow 48 := by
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

theorem tight_49 : TightRow 49 := by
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

theorem tight_50 : TightRow 50 := by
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

theorem tight_51 : TightRow 51 := by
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

theorem tight_52 : TightRow 52 := by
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

theorem tight_53 : TightRow 53 := by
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

theorem tight_54 : TightRow 54 := by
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

theorem tight_55 : TightRow 55 := by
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
theorem tightBlock_6 (i : Fin 8) : TightRow (48+i.val) := by
  fin_cases i
  · exact tight_48
  · exact tight_49
  · exact tight_50
  · exact tight_51
  · exact tight_52
  · exact tight_53
  · exact tight_54
  · exact tight_55
#print axioms tightBlock_6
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


theorem tight_56 : TightRow 56 := by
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

theorem tight_57 : TightRow 57 := by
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

theorem tight_58 : TightRow 58 := by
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

theorem tight_59 : TightRow 59 := by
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

theorem tight_60 : TightRow 60 := by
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

theorem tight_61 : TightRow 61 := by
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

theorem tight_62 : TightRow 62 := by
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

theorem tight_63 : TightRow 63 := by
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
theorem tightBlock_7 (i : Fin 8) : TightRow (56+i.val) := by
  fin_cases i
  · exact tight_56
  · exact tight_57
  · exact tight_58
  · exact tight_59
  · exact tight_60
  · exact tight_61
  · exact tight_62
  · exact tight_63
#print axioms tightBlock_7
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


theorem tight_64 : TightRow 64 := by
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

theorem tight_65 : TightRow 65 := by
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

theorem tight_66 : TightRow 66 := by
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

theorem tight_67 : TightRow 67 := by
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

theorem tight_68 : TightRow 68 := by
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

theorem tight_69 : TightRow 69 := by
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

theorem tight_70 : TightRow 70 := by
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

theorem tight_71 : TightRow 71 := by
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
theorem tightBlock_8 (i : Fin 8) : TightRow (64+i.val) := by
  fin_cases i
  · exact tight_64
  · exact tight_65
  · exact tight_66
  · exact tight_67
  · exact tight_68
  · exact tight_69
  · exact tight_70
  · exact tight_71
#print axioms tightBlock_8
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


theorem tight_72 : TightRow 72 := by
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

theorem tight_73 : TightRow 73 := by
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

theorem tight_74 : TightRow 74 := by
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

theorem tight_75 : TightRow 75 := by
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

theorem tight_76 : TightRow 76 := by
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

theorem tight_77 : TightRow 77 := by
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

theorem tight_78 : TightRow 78 := by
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

theorem tight_79 : TightRow 79 := by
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
theorem tightBlock_9 (i : Fin 8) : TightRow (72+i.val) := by
  fin_cases i
  · exact tight_72
  · exact tight_73
  · exact tight_74
  · exact tight_75
  · exact tight_76
  · exact tight_77
  · exact tight_78
  · exact tight_79
#print axioms tightBlock_9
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


theorem tight_80 : TightRow 80 := by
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

theorem tight_81 : TightRow 81 := by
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

theorem tight_82 : TightRow 82 := by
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

theorem tight_83 : TightRow 83 := by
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

theorem tight_84 : TightRow 84 := by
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

theorem tight_85 : TightRow 85 := by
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

theorem tight_86 : TightRow 86 := by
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

theorem tight_87 : TightRow 87 := by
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
theorem tightBlock_10 (i : Fin 8) : TightRow (80+i.val) := by
  fin_cases i
  · exact tight_80
  · exact tight_81
  · exact tight_82
  · exact tight_83
  · exact tight_84
  · exact tight_85
  · exact tight_86
  · exact tight_87
#print axioms tightBlock_10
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


theorem tight_88 : TightRow 88 := by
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

theorem tight_89 : TightRow 89 := by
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

theorem tight_90 : TightRow 90 := by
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

theorem tight_91 : TightRow 91 := by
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

theorem tight_92 : TightRow 92 := by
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

theorem tight_93 : TightRow 93 := by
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

theorem tight_94 : TightRow 94 := by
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

theorem tight_95 : TightRow 95 := by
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
theorem tightBlock_11 (i : Fin 8) : TightRow (88+i.val) := by
  fin_cases i
  · exact tight_88
  · exact tight_89
  · exact tight_90
  · exact tight_91
  · exact tight_92
  · exact tight_93
  · exact tight_94
  · exact tight_95
#print axioms tightBlock_11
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


theorem tight_96 : TightRow 96 := by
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

theorem tight_97 : TightRow 97 := by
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

theorem tight_98 : TightRow 98 := by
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

theorem tight_99 : TightRow 99 := by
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

theorem tight_100 : TightRow 100 := by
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

theorem tight_101 : TightRow 101 := by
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

theorem tight_102 : TightRow 102 := by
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

theorem tight_103 : TightRow 103 := by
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
theorem tightBlock_12 (i : Fin 8) : TightRow (96+i.val) := by
  fin_cases i
  · exact tight_96
  · exact tight_97
  · exact tight_98
  · exact tight_99
  · exact tight_100
  · exact tight_101
  · exact tight_102
  · exact tight_103
#print axioms tightBlock_12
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


theorem tight_104 : TightRow 104 := by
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

theorem tight_105 : TightRow 105 := by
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

theorem tight_106 : TightRow 106 := by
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

theorem tight_107 : TightRow 107 := by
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

theorem tight_108 : TightRow 108 := by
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

theorem tight_109 : TightRow 109 := by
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

theorem tight_110 : TightRow 110 := by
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

theorem tight_111 : TightRow 111 := by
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
theorem tightBlock_13 (i : Fin 8) : TightRow (104+i.val) := by
  fin_cases i
  · exact tight_104
  · exact tight_105
  · exact tight_106
  · exact tight_107
  · exact tight_108
  · exact tight_109
  · exact tight_110
  · exact tight_111
#print axioms tightBlock_13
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


theorem tight_112 : TightRow 112 := by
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

theorem tight_113 : TightRow 113 := by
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

theorem tight_114 : TightRow 114 := by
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

theorem tight_115 : TightRow 115 := by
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

theorem tight_116 : TightRow 116 := by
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

theorem tight_117 : TightRow 117 := by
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

theorem tight_118 : TightRow 118 := by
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

theorem tight_119 : TightRow 119 := by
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
theorem tightBlock_14 (i : Fin 8) : TightRow (112+i.val) := by
  fin_cases i
  · exact tight_112
  · exact tight_113
  · exact tight_114
  · exact tight_115
  · exact tight_116
  · exact tight_117
  · exact tight_118
  · exact tight_119
#print axioms tightBlock_14
end ShrincsGolfCandidate.Caps2833.WireLow
end
