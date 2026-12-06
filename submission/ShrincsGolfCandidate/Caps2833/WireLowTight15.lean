import ShrincsGolfCandidate.Caps2833.WireLowRow
import ShrincsGolfCandidate.Caps2833.WireLowRows10
import ShrincsGolfCandidate.Caps2833.WireLowTight01
import ShrincsGolfCandidate.Caps2833.WireReadFinish
import ShrincsGolfCandidate.Caps2833.WireNativeCompare
import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WirePackNodeSuffix
import ShrincsGolfCandidate.Caps2833.WirePutImages

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192


theorem tight_120 : TightRow 120 := by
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

theorem tight_121 : TightRow 121 := by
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

theorem tight_122 : TightRow 122 := by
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

theorem tight_123 : TightRow 123 := by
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

theorem tight_124 : TightRow 124 := by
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

theorem tight_125 : TightRow 125 := by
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

theorem tight_126 : TightRow 126 := by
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

theorem tight_127 : TightRow 127 := by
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
theorem tightBlock_15 (i : Fin 8) : TightRow (120+i.val) := by
  fin_cases i
  · exact tight_120
  · exact tight_121
  · exact tight_122
  · exact tight_123
  · exact tight_124
  · exact tight_125
  · exact tight_126
  · exact tight_127
#print axioms tightBlock_15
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


theorem tight_128 : TightRow 128 := by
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

theorem tight_129 : TightRow 129 := by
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

theorem tight_130 : TightRow 130 := by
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

theorem tight_131 : TightRow 131 := by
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

theorem tight_132 : TightRow 132 := by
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

theorem tight_133 : TightRow 133 := by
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

theorem tight_134 : TightRow 134 := by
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

theorem tight_135 : TightRow 135 := by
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
theorem tightBlock_16 (i : Fin 8) : TightRow (128+i.val) := by
  fin_cases i
  · exact tight_128
  · exact tight_129
  · exact tight_130
  · exact tight_131
  · exact tight_132
  · exact tight_133
  · exact tight_134
  · exact tight_135
#print axioms tightBlock_16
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


theorem tight_136 : TightRow 136 := by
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

theorem tight_137 : TightRow 137 := by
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

theorem tight_138 : TightRow 138 := by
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

theorem tight_139 : TightRow 139 := by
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

theorem tight_140 : TightRow 140 := by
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

theorem tight_141 : TightRow 141 := by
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

theorem tight_142 : TightRow 142 := by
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

theorem tight_143 : TightRow 143 := by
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
theorem tightBlock_17 (i : Fin 8) : TightRow (136+i.val) := by
  fin_cases i
  · exact tight_136
  · exact tight_137
  · exact tight_138
  · exact tight_139
  · exact tight_140
  · exact tight_141
  · exact tight_142
  · exact tight_143
#print axioms tightBlock_17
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


theorem tight_144 : TightRow 144 := by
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

theorem tight_145 : TightRow 145 := by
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

theorem tight_146 : TightRow 146 := by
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

theorem tight_147 : TightRow 147 := by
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

theorem tight_148 : TightRow 148 := by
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

theorem tight_149 : TightRow 149 := by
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

theorem tight_150 : TightRow 150 := by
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

theorem tight_151 : TightRow 151 := by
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
theorem tightBlock_18 (i : Fin 8) : TightRow (144+i.val) := by
  fin_cases i
  · exact tight_144
  · exact tight_145
  · exact tight_146
  · exact tight_147
  · exact tight_148
  · exact tight_149
  · exact tight_150
  · exact tight_151
#print axioms tightBlock_18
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


theorem tight_152 : TightRow 152 := by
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

theorem tight_153 : TightRow 153 := by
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

theorem tight_154 : TightRow 154 := by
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

theorem tight_155 : TightRow 155 := by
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

theorem tight_156 : TightRow 156 := by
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

theorem tight_157 : TightRow 157 := by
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

theorem tight_158 : TightRow 158 := by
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

theorem tight_159 : TightRow 159 := by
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
theorem tightBlock_19 (i : Fin 8) : TightRow (152+i.val) := by
  fin_cases i
  · exact tight_152
  · exact tight_153
  · exact tight_154
  · exact tight_155
  · exact tight_156
  · exact tight_157
  · exact tight_158
  · exact tight_159
#print axioms tightBlock_19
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


theorem tight_160 : TightRow 160 := by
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

theorem tight_161 : TightRow 161 := by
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

theorem tight_162 : TightRow 162 := by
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

theorem tight_163 : TightRow 163 := by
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

theorem tight_164 : TightRow 164 := by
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

theorem tight_165 : TightRow 165 := by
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

theorem tight_166 : TightRow 166 := by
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

theorem tight_167 : TightRow 167 := by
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
theorem tightBlock_20 (i : Fin 8) : TightRow (160+i.val) := by
  fin_cases i
  · exact tight_160
  · exact tight_161
  · exact tight_162
  · exact tight_163
  · exact tight_164
  · exact tight_165
  · exact tight_166
  · exact tight_167
#print axioms tightBlock_20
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


theorem tight_168 : TightRow 168 := by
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

theorem tight_169 : TightRow 169 := by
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

theorem tight_170 : TightRow 170 := by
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

theorem tight_171 : TightRow 171 := by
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
theorem tightBlock_21 (i : Fin 4) : TightRow (168+i.val) := by
  fin_cases i
  · exact tight_168
  · exact tight_169
  · exact tight_170
  · exact tight_171
#print axioms tightBlock_21
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
set_option maxHeartbeats 350000
theorem all_tight_rows (i : Fin 172) : TightRow i.val := by
  have cap:=i.isLt
  by_cases h0 : i.val<8
  · have row:=tightBlock_0 (⟨i.val-0,by omega⟩ : Fin 8)
    change TightRow (0+(i.val-0)) at row
    simpa only [show 0+(i.val-0)=i.val by omega] using row
  by_cases h1 : i.val<16
  · have row:=tightBlock_1 (⟨i.val-8,by omega⟩ : Fin 8)
    change TightRow (8+(i.val-8)) at row
    simpa only [show 8+(i.val-8)=i.val by omega] using row
  by_cases h2 : i.val<24
  · have row:=tightBlock_2 (⟨i.val-16,by omega⟩ : Fin 8)
    change TightRow (16+(i.val-16)) at row
    simpa only [show 16+(i.val-16)=i.val by omega] using row
  by_cases h3 : i.val<32
  · have row:=tightBlock_3 (⟨i.val-24,by omega⟩ : Fin 8)
    change TightRow (24+(i.val-24)) at row
    simpa only [show 24+(i.val-24)=i.val by omega] using row
  by_cases h4 : i.val<40
  · have row:=tightBlock_4 (⟨i.val-32,by omega⟩ : Fin 8)
    change TightRow (32+(i.val-32)) at row
    simpa only [show 32+(i.val-32)=i.val by omega] using row
  by_cases h5 : i.val<48
  · have row:=tightBlock_5 (⟨i.val-40,by omega⟩ : Fin 8)
    change TightRow (40+(i.val-40)) at row
    simpa only [show 40+(i.val-40)=i.val by omega] using row
  by_cases h6 : i.val<56
  · have row:=tightBlock_6 (⟨i.val-48,by omega⟩ : Fin 8)
    change TightRow (48+(i.val-48)) at row
    simpa only [show 48+(i.val-48)=i.val by omega] using row
  by_cases h7 : i.val<64
  · have row:=tightBlock_7 (⟨i.val-56,by omega⟩ : Fin 8)
    change TightRow (56+(i.val-56)) at row
    simpa only [show 56+(i.val-56)=i.val by omega] using row
  by_cases h8 : i.val<72
  · have row:=tightBlock_8 (⟨i.val-64,by omega⟩ : Fin 8)
    change TightRow (64+(i.val-64)) at row
    simpa only [show 64+(i.val-64)=i.val by omega] using row
  by_cases h9 : i.val<80
  · have row:=tightBlock_9 (⟨i.val-72,by omega⟩ : Fin 8)
    change TightRow (72+(i.val-72)) at row
    simpa only [show 72+(i.val-72)=i.val by omega] using row
  by_cases h10 : i.val<88
  · have row:=tightBlock_10 (⟨i.val-80,by omega⟩ : Fin 8)
    change TightRow (80+(i.val-80)) at row
    simpa only [show 80+(i.val-80)=i.val by omega] using row
  by_cases h11 : i.val<96
  · have row:=tightBlock_11 (⟨i.val-88,by omega⟩ : Fin 8)
    change TightRow (88+(i.val-88)) at row
    simpa only [show 88+(i.val-88)=i.val by omega] using row
  by_cases h12 : i.val<104
  · have row:=tightBlock_12 (⟨i.val-96,by omega⟩ : Fin 8)
    change TightRow (96+(i.val-96)) at row
    simpa only [show 96+(i.val-96)=i.val by omega] using row
  by_cases h13 : i.val<112
  · have row:=tightBlock_13 (⟨i.val-104,by omega⟩ : Fin 8)
    change TightRow (104+(i.val-104)) at row
    simpa only [show 104+(i.val-104)=i.val by omega] using row
  by_cases h14 : i.val<120
  · have row:=tightBlock_14 (⟨i.val-112,by omega⟩ : Fin 8)
    change TightRow (112+(i.val-112)) at row
    simpa only [show 112+(i.val-112)=i.val by omega] using row
  by_cases h15 : i.val<128
  · have row:=tightBlock_15 (⟨i.val-120,by omega⟩ : Fin 8)
    change TightRow (120+(i.val-120)) at row
    simpa only [show 120+(i.val-120)=i.val by omega] using row
  by_cases h16 : i.val<136
  · have row:=tightBlock_16 (⟨i.val-128,by omega⟩ : Fin 8)
    change TightRow (128+(i.val-128)) at row
    simpa only [show 128+(i.val-128)=i.val by omega] using row
  by_cases h17 : i.val<144
  · have row:=tightBlock_17 (⟨i.val-136,by omega⟩ : Fin 8)
    change TightRow (136+(i.val-136)) at row
    simpa only [show 136+(i.val-136)=i.val by omega] using row
  by_cases h18 : i.val<152
  · have row:=tightBlock_18 (⟨i.val-144,by omega⟩ : Fin 8)
    change TightRow (144+(i.val-144)) at row
    simpa only [show 144+(i.val-144)=i.val by omega] using row
  by_cases h19 : i.val<160
  · have row:=tightBlock_19 (⟨i.val-152,by omega⟩ : Fin 8)
    change TightRow (152+(i.val-152)) at row
    simpa only [show 152+(i.val-152)=i.val by omega] using row
  by_cases h20 : i.val<168
  · have row:=tightBlock_20 (⟨i.val-160,by omega⟩ : Fin 8)
    change TightRow (160+(i.val-160)) at row
    simpa only [show 160+(i.val-160)=i.val by omega] using row
  by_cases h21 : i.val<172
  · have row:=tightBlock_21 (⟨i.val-168,by omega⟩ : Fin 4)
    change TightRow (168+(i.val-168)) at row
    simpa only [show 168+(i.val-168)=i.val by omega] using row
  omega
#print axioms all_tight_rows
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 150000

theorem low96 (raw : Raw) (i : Fin 4) :
    digit (fun _=>quotientBase) (readPlane raw 1) i.val =
      (raw.extractLsb' (19264+96*i.val) 96).toNat := by
  rw [field_offset,digit_formula,volume_const]
  have V : volume widths 1=2^19264 := by decide +kernel
  rw [V]
  change ((raw.toNat/2^19264%2^(4*96))/(2^96)^i.val)%2^96=_
  rw [←pow_mul,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have I:=i.isLt
  have split : 2^(4*96)=2^(96*i.val)*(2^96*2^(96*(3-i.val))) := by
    rw [←pow_add,←pow_add];congr 1;omega
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.div_div_eq_div_mul,←pow_add]

theorem quotient_words {s : MachineState} {raw : Raw} (bytes : wireAt s raw) (r : Bool) (i : Fin 4) :
    let P:=19264+96*i.val
    let low:=(WireLow.merged s P 64).toNat
    let mid:=((WireLow.merged s (P+64) 32).truncate 32).toNat
    let hi:=digit (tailRad r) (readPlane raw 9) (29+i.val)
    let q:=(assemble r (readPlane raw)).quotients i
    low=q%2^64 ∧ mid+2^32*hi=q/2^64 := by
  intro p lo mid hi q
  have I:=i.isLt
  have full:=low96 raw i
  have a:=WireLow.extracted bytes p 64 (by dsimp [p];omega) (by dsimp [p];omega) (by decide)
  have b:=WireLow.extracted bytes (p+64) 32 (by dsimp [p];omega) (by dsimp [p];omega) (by decide)
  have av : WireLow.merged s p 64=raw.extractLsb' p 64 := by simpa using a
  change (WireLow.merged s p 64).toNat=(digit (fun _=>quotientBase) (readPlane raw 1) i.val+2^96*hi)%2^64 ∧
       ((WireLow.merged s (p+64) 32).truncate 32).toNat+2^32*hi=(digit (fun _=>quotientBase) (readPlane raw 1) i.val+2^96*hi)/2^64
  rw [av,b,full]
  change _=( (raw.extractLsb' p 96).toNat+2^96*hi)%2^64 ∧ _=((raw.extractLsb' p 96).toNat+2^96*hi)/2^64
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,pow_add]
  rw [←Nat.div_div_eq_div_mul]
  omega

theorem cap (r : Bool) (i : Fin 4) (q : Nat) :
    (((rawQMax r i).2<q/2^64) ∨ (q/2^64=(rawQMax r i).2 ∧ (rawQMax r i).1≤q%2^64)) ↔ qCap r i≤q :=
  reject_qmax r i q
#print axioms quotient_words
end ShrincsGolfCandidate.Caps2833.WireScalar
end

section
namespace F5Caps2833.Wire.RV
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 300000
open ShrincsGolfCandidate.Caps2833.PacketMemory
theorem read_after_store32 (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a=v := getWord32_setWord32_eq s a v

theorem read32_after_distinct (s : MachineState) (a b : Word) (v : BitVec 32)
    (ha : a.toNat%4=0) (hb : b.toNat%4=0) (ne : a≠b) :
    (s.setWord32 a v).getWord32 b=s.getWord32 b := getWord32_setWord32_ne s a b v ha hb (Ne.symm ne)

theorem getWord32_congr (s t : MachineState) (eq : ∀ a,t.getMem a=s.getMem a) (a : Word) :
    t.getWord32 a=s.getWord32 a := by unfold MachineState.getWord32;rw [eq]

#print axioms read32_after_distinct
end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def maskWords : List (BitVec 32) := [0x005892b3#32,0xfff2c293#32,0x005372b3#32]
theorem maskCode : CodeAt verifyImage 0x1dd8#64 maskWords :=
  Verify.Code.codeAt 886 maskWords (by decide) (by decide +kernel)
shrincs_block maskSym := symRun {} maskWords 0x1dd8#64 3
abbrev maskState (s : MachineState) := maskSym.res.toState s
theorem mask_steps (s : MachineState) (p : s.pc=0x1dd8#64) :
    Steps verifyImage s 3 3 (maskState s) := symRun_sound maskSym maskCode s p (by trivial)

def commitWords : List (BitVec 32) := [0x00562023#32]
theorem commitCode : CodeAt verifyImage 0x1de4#64 commitWords :=
  Verify.Code.codeAt 889 commitWords (by decide) (by decide +kernel)

def headerWords : List (BitVec 32) := [0x04c16283#32]
theorem headerCode : CodeAt verifyImage 0x1de8#64 headerWords :=
  Verify.Code.codeAt 890 headerWords (by decide) (by decide +kernel)

def advanceWords : List (BitVec 32) := [0x00158593#32,0x00460613#32,0x02070713#32,0xfe06869b#32,0x0455f663#32]
theorem advanceCode : CodeAt verifyImage 0x1dec#64 advanceWords :=
  Verify.Code.codeAt 891 advanceWords (by decide) (by decide +kernel)
shrincs_block advanceSym := symRun {} advanceWords 0x1dec#64 5
abbrev advanceState (s : MachineState) := advanceSym.res.toState s
theorem advance_steps (s : MachineState) (p : s.pc=0x1dec#64) :
    Steps verifyImage s 5 5 (advanceState s) := symRun_sound advanceSym advanceCode s p (by trivial)

def restartWords : List (BitVec 32) := [0x00000593#32,0x06028e63#32]
theorem restartCode : CodeAt verifyImage 0x1e48#64 restartWords :=
  Verify.Code.codeAt 914 restartWords (by decide) (by decide +kernel)
shrincs_block restartSym := symRun {} restartWords 0x1e48#64 2
abbrev restartState (s : MachineState) := restartSym.res.toState s
theorem restart_steps (s : MachineState) (p : s.pc=0x1e48#64) :
    Steps verifyImage s 2 2 (restartState s) := symRun_sound restartSym restartCode s p (by trivial)

theorem commit_word (s : MachineState) (p : s.pc=0x1de4#64) (valid : accessValid (s.getReg .x12) 4=true) :
    Steps verifyImage s 1 1 ((s.setWord32 (s.getReg .x12) ((s.getReg .x5).truncate 32)).setPC 0x1de8) := by
  have H := (commitCode.fetch s p).trans (show decodeInstruction 0x00562023#32=some (.base (.SW .x12 .x5 0)) from rfl)
  apply (Steps.step H ?_ (Steps.refl _)).of_eq rfl (by decide)
  rw [classify_sound (show classify (.base (.SW .x12 .x5 0))=some (.store .w .x12 .x5 0) from rfl)]
  simp only [Micro.exec,StoreKind.write,StoreKind.width,p]
  rw [show (s.getReg .x12+(0:Word))=s.getReg .x12 by bv_omega,valid]
  rfl

theorem load_count (s : MachineState) (p : s.pc=0x1de8#64)
    (valid : accessValid (s.getReg .x2+76) 4=true) :
    Steps verifyImage s 1 1 ((s.setReg .x5 ((s.getWord32 (s.getReg .x2+76)).zeroExtend 64)).setPC 0x1dec) := by
  have H := (headerCode.fetch s p).trans (show decodeInstruction 0x04c16283#32=some (.base (.LWU .x5 .x2 76)) from rfl)
  apply (Steps.step H ?_ (Steps.refl _)).of_eq rfl (by decide)
  rw [classify_sound (show classify (.base (.LWU .x5 .x2 76))=some (.load .wu .x5 .x2 76) from rfl)]
  simp only [Micro.exec,LoadKind.read,LoadKind.width,p]
  rw [valid]
  rfl

theorem next_pc (s : MachineState) (i : Nat) (hi : i<18)
    (cur : s.getReg .x11=BitVec.ofNat 64 i) (n : s.getReg .x5=18) :
    (advanceState s).pc=(if i+1=18 then 0x1e48#64 else 0x1e00#64) := by
  change (if !BitVec.ult (s.getReg .x11+1) (s.getReg .x5) then 0x1e48#64 else 0x1e00#64)=_
  rw [cur,n]
  interval_cases i <;> decide +kernel

theorem advance_regs (s : MachineState) :
    (advanceState s).getReg .x11=s.getReg .x11+1 ∧ (advanceState s).getReg .x12=s.getReg .x12+4 ∧
    (advanceState s).getReg .x14=s.getReg .x14+32 ∧ (∀ a,(advanceState s).getMem a=s.getMem a) :=
  ⟨rfl,rfl,rfl,fun _=>rfl⟩
#print axioms commit_word
end ShrincsGolfCandidate.Caps2833.WireFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def maskWords : List (BitVec 32) := [0x01031833#32,0xfff84813#32,0x010cf833#32]
theorem maskCode : CodeAt verifyImage 0x203c#64 maskWords :=
  Verify.Code.codeAt 1039 maskWords (by decide) (by decide +kernel)
shrincs_block maskSym := symRun {} maskWords 0x203c#64 3
abbrev maskState (s : MachineState) := maskSym.res.toState s
theorem mask_steps (s : MachineState) (p : s.pc=0x203c#64) :
    Steps verifyImage s 3 3 (maskState s) := symRun_sound maskSym maskCode s p (by trivial)

def commitWords : List (BitVec 32) := [0x010e2023#32]
theorem commitCode : CodeAt verifyImage 0x2048#64 commitWords :=
  Verify.Code.codeAt 1042 commitWords (by decide) (by decide +kernel)

def headerWords : List (BitVec 32) := [0x07416803#32]
theorem headerCode : CodeAt verifyImage 0x204c#64 headerWords :=
  Verify.Code.codeAt 1043 headerWords (by decide) (by decide +kernel)

def advanceWords : List (BitVec 32) := [0x00150513#32,0x004e0e13#32,0x020a8a93#32,0xfe0c0c1b#32,0x05057663#32]
theorem advanceCode : CodeAt verifyImage 0x2050#64 advanceWords :=
  Verify.Code.codeAt 1044 advanceWords (by decide) (by decide +kernel)
shrincs_block advanceSym := symRun {} advanceWords 0x2050#64 5
abbrev advanceState (s : MachineState) := advanceSym.res.toState s
theorem advance_steps (s : MachineState) (p : s.pc=0x2050#64) :
    Steps verifyImage s 5 5 (advanceState s) := symRun_sound advanceSym advanceCode s p (by trivial)

theorem commit_word (s : MachineState) (p : s.pc=0x2048#64) (valid : accessValid (s.getReg .x28) 4=true) :
    Steps verifyImage s 1 1 ((s.setWord32 (s.getReg .x28) ((s.getReg .x16).truncate 32)).setPC 0x204c) := by
  have H := (commitCode.fetch s p).trans (show decodeInstruction 0x010e2023#32=some (.base (.SW .x28 .x16 0)) from rfl)
  apply (Steps.step H ?_ (Steps.refl _)).of_eq rfl (by decide)
  rw [classify_sound (show classify (.base (.SW .x28 .x16 0))=some (.store .w .x28 .x16 0) from rfl)]
  simp only [Micro.exec,StoreKind.write,StoreKind.width,p]
  rw [show (s.getReg .x28+(0:Word))=s.getReg .x28 by bv_omega,valid]
  rfl

theorem load_count (s : MachineState) (p : s.pc=0x204c#64)
    (valid : accessValid (s.getReg .x2+116) 4=true) :
    Steps verifyImage s 1 1 ((s.setReg .x16 ((s.getWord32 (s.getReg .x2+116)).zeroExtend 64)).setPC 0x2050) := by
  have H := (headerCode.fetch s p).trans (show decodeInstruction 0x07416803#32=some (.base (.LWU .x16 .x2 116)) from rfl)
  apply (Steps.step H ?_ (Steps.refl _)).of_eq rfl (by decide)
  rw [classify_sound (show classify (.base (.LWU .x16 .x2 116))=some (.load .wu .x16 .x2 116) from rfl)]
  simp only [Micro.exec,LoadKind.read,LoadKind.width,p]
  rw [valid]
  rfl

theorem next_pc (s : MachineState) (i count : Nat) (hi : i<count) (cap : count≤19)
    (cur : s.getReg .x10=BitVec.ofNat 64 i) (n : s.getReg .x16=BitVec.ofNat 64 count) :
    (advanceState s).pc=(if i+1=count then 0x20ac#64 else 0x2064#64) := by
  change (if !BitVec.ult (s.getReg .x10+1) (s.getReg .x16) then 0x20ac#64 else 0x2064#64)=_
  have up : s.getReg .x10+1=BitVec.ofNat 64 (i+1) := (congrArg (·+1#64) cur).trans (BitVec.ofNat_add (n:=64) (x:=i) (y:=1)).symm
  rw [up,n]
  have low : i+1<2^64 := by omega
  have high : count<2^64 := by omega
  by_cases last : i+1=count
  · simp [BitVec.ult,last]
  · have less : i+1<count := by omega
    simp [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt high,last,less] <;> omega
theorem advance_regs (s : MachineState) :
    (advanceState s).getReg .x10=s.getReg .x10+1 ∧ (advanceState s).getReg .x28=s.getReg .x28+4 ∧
    (advanceState s).getReg .x21=s.getReg .x21+32 ∧ (∀ a,(advanceState s).getMem a=s.getMem a) :=
  ⟨rfl,rfl,rfl,fun _=>rfl⟩
#print axioms commit_word
end ShrincsGolfCandidate.Caps2833.WireGroupFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def nodeRanges (sp : Nat) : List (Nat×Nat) := [(80,2920),(sp+152,sp+840)]
def nodeClobber : List Reg := [.x1,.x8,.x10,.x13,.x14,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def highPrefix (s : MachineState) (sp : Nat) (m : Material) (k : Nat) := ∀ j, 1≤j → j≤k →
  s.getWord32 (highSlot sp j)=BitVec.ofNat 32 (F5Caps2833.Wire.hi m j)

theorem data_frame {s t : MachineState} {r : Bool} {m : Material} (sp : Nat)
    (lo : 0xbff000≤sp) (frame : MemEqOutside (nodeRanges sp) s t) (old : outputAt s r m) : outputAt t r m := by
  have move (addr v : Nat) (low : 2920≤addr) (upper : addr<0xbff000) (x : atWord s addr v) : atWord t addr v := by
    change t.getMem (.ofNat 64 addr)=_
    rw [frame];exact x
    intro rng hr
    simp only [nodeRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
  constructor
  · intro i
    obtain ⟨x,y,q⟩:=old.1 i
    obtain H|H|H:=slot_regions r i <;>
      exact ⟨move _ _ (by omega) (by omega) x,move _ _ (by omega) (by omega) y,move _ _ (by omega) (by omega) q⟩
  · intro i
    have I:=i.isLt
    obtain ⟨x,y,q⟩:=old.2 i
    exact ⟨move _ _ (by omega) (by omega) x,move _ _ (by omega) (by omega) y,move _ _ (by omega) (by omega) q⟩

theorem node_constants {s t : MachineState} {r : Bool} (sp : Nat)
    (lo : 0xbff000≤sp) (hi : sp≤0xe00000) (old : NodeConst r (.ofNat 64 sp) s)
    (reg : RegsPreserved nodeClobber s t) (frame : MemEqOutside (nodeRanges sp) s t) :
    NodeConst r (.ofNat 64 sp) t := by
  have mem (k : Nat) (small : k≤24) :
      t.getMem (BitVec.ofNat 64 sp+.ofNat 64 k)=s.getMem (BitVec.ofNat 64 sp+.ofNat 64 k) := by
    apply frame;intro rng hr
    simp only [nodeRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> dsimp only <;> simp only [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
  rcases old with ⟨stack,span,stride,first,addr0,addr8,addr16,bits,eight,ones,parN,parStart,hiBase,count,border,mat,pathEnd,pathBase⟩
  constructor <;> first | exact (reg _ (by decide)).trans (by assumption) |
    exact (mem 16 (by decide)).trans pathEnd | exact (mem 24 (by decide)).trans pathBase

theorem high_slot_frame {s t : MachineState} (sp : Nat) (lo : 0xbff000≤sp) (hi : sp≤0xe00000)
    (al : sp%8=0) (k : Nat) (inBank : 1≤k ∧ k≤172) (v : BitVec 32)
    (write : ∀q,t.getMem q=(s.setWord32 (highSlot sp k) v).getMem q) :
    MemEqOutside [(sp+152,sp+840)] s t := by
  intro q hq;rw [write];unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro eq
  have Q:=congrArg BitVec.toNat eq
  simp only [alignToDword_toNat,highSlot,BitVec.toNat_ofNat] at Q
  have O:=hq (sp+152,sp+840) (by simp)
  dsimp only at O;omega

theorem high_commit {s u t : MachineState} (sp : Nat) (lo : 0xbff000≤sp) (hi : sp≤0xe00000)
    (al : sp%8=0) (i : Fin 172) (m : Material) (old : highPrefix s sp m i.val)
    (wire : MemEqOutside [(80,2920)] s u)
    (write : ∀q,t.getMem q=(u.setWord32 (highSlot sp (i.val+1)) (.ofNat 32 (F5Caps2833.Wire.hi m (i.val+1)))).getMem q) :
    highPrefix t sp m (i.val+1) := by
  intro j hj last
  have I:=i.isLt
  rw [getWord32_congr _ _ write]
  by_cases same : j=i.val+1
  · subst j;rw [read_after_store32]
  · have ne : highSlot sp (i.val+1)≠highSlot sp j := by
      intro e;have K:=congrArg BitVec.toNat e
      simp only [highSlot,BitVec.toNat_ofNat] at K;omega
    rw [read32_after_distinct _ _ _ _ (by simp only [highSlot,BitVec.toNat_ofNat];omega)
          (by simp only [highSlot,BitVec.toNat_ofNat];omega) ne]
    have eq : u.getWord32 (highSlot sp j)=s.getWord32 (highSlot sp j) := by
      unfold MachineState.getWord32;rw [wire]
      intro rng hr;rcases List.mem_singleton.mp hr with rfl
      right;dsimp only;simp only [alignToDword_toNat,highSlot,BitVec.toNat_ofNat];omega
    exact eq.trans (old j hj (by omega))
#print axioms high_commit
#print axioms node_constants
#print axioms data_frame
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure NodesAt (r : Bool) (sp : Nat) (m : Material) (k : Nat) (msk : Mask) (s : MachineState) : Prop where
  pc : s.pc = if k=172 then 0x2800#64 else 0x26a4#64
  index : s.getReg .x10=.ofNat 64 k
  fixed : NodeConst r (.ofNat 64 sp) s
  data : outputAt s r m
  digits : highPrefix s sp m k
  output : emitted s (encode r m) msk
  lowBits : covers msk 0 (112*k)
  parityBits : covers msk 19760 (min k 136)

theorem node_next (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (i : Fin 172)
    (range : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m)
    (msk : Mask) (cur : NodesAt r sp m i.val msk s) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤289 ∧ NodesAt r sp m (i.val+1) m' t ∧
      includesMask msk m' ∧ RegsPreserved nodeClobber s t ∧ MemEqOutside (nodeRanges sp) s t := by
  have I:=i.isLt
  have ok (k : Nat) (bound : k≤24) (al : k%8=0) : accessValid (BitVec.ofNat 64 sp+.ofNat 64 k) 8=true := by
    obtain ⟨L,H,A⟩:=range
    simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  obtain ⟨a,n,c,m1,run1,time1,P1,high,out,mor1,bits,r1,f1⟩:=
    node_stage s r (.ofNat 64 sp) i m msk (by simpa only [if_neg (by omega : i.val≠172)] using cur.pc)
      cur.index cur.fixed (ok 16 (by decide) (by decide)) (ok 24 (by decide) (by decide)) valid cur.data cur.output
  obtain ⟨b,k,m2,run2,time2,P2,out2,mor2,parity,r2,f2⟩:=node_gate a r m m1 i P1
    ((r1 _ (by decide)).trans cur.index) ((r1 _ (by decide)).trans cur.fixed.parN)
    ((r1 _ (by decide)).trans cur.fixed.parStart) valid high out (covers_more cur.parityBits mor1)
  have oldreg (q : Reg) (h1 : q∉stageRegs) (h2 : q∉[.x8,.x13,.x14,.x22]) :
      b.getReg q=s.getReg q := (r2 q h2).trans (r1 q h1)
  have ptr:= (oldreg .x31 (by decide) (by decide)).trans cur.fixed.hiBase
  have addr : b.getReg .x31=.ofNat 64 (sp+148) := ptr.trans (BitVec.ofNat_add ..).symm
  obtain ⟨run3,pc',idx',mem,r3⟩:=store_next b P2 r m valid sp range i
    ((oldreg _ (by decide) (by decide)).trans cur.index) ((oldreg _ (by decide) (by decide)).trans cur.fixed.count)
    addr ((r2 _ (by decide)).trans high)
  let t:=storing b
  have wire : MemEqOutside [(80,2920)] s b := fun q h=>(f2 q h).trans (f1 q h)
  have scratch:=high_slot_frame sp range.1 range.2.1 range.2.2 (i.val+1) (by omega) _ mem
  have frame : MemEqOutside (nodeRanges sp) s t := by
    intro q o
    exact (scratch q (fun a h=>o a (by simp only [List.mem_singleton] at h;subst a;simp [nodeRanges]))).trans
      (wire q (fun a h=>o a (by simp only [List.mem_singleton] at h;subst a;simp [nodeRanges])))
  have regs : RegsPreserved nodeClobber s t := by
    intro q h
    have old (a : List Reg) (incl : ∀j : Reg,j∈a → j∈nodeClobber) : q∉a := fun e=>h (incl q e)
    exact (r3 q (old _ (by decide))).trans (oldreg q (old _ (by decide)) (old _ (by decide)))
  have out3 : emitted t (encode r m) m2 := by
    apply emitted_of_byte_frame out2
    intro j;unfold MachineState.getByte;rw [scratch]
    intro rng hr;rcases List.mem_singleton.mp hr with rfl
    left;dsimp only;have J:=j.isLt
    simp only [alignToDword_toNat,wireAddress,BitVec.toNat_ofNat];omega
  have lows : covers m2 0 (112*(i.val+1)) := by
    have O:=covers_more (covers_more cur.lowBits mor1) mor2
    have N:=covers_more bits mor2
    rw [show 112*(i.val+1)=112*i.val+112 by omega]
    exact covers_join O (by simpa only [Nat.zero_add] using N)
  refine ⟨t,n+k+7,c+k+7,m2,(run1.trans run2).trans run3,by omega,?_,
    fun i h=>mor2 i (mor1 i h),regs,frame⟩
  exact ⟨pc',idx',node_constants sp range.1 range.2.1 cur.fixed regs frame,
    data_frame sp range.1 frame cur.data,high_commit sp range.1 range.2.1 range.2.2 i m cur.digits wire mem,
    out3,lows,parity⟩

theorem nodes_loop (s : MachineState) (r : Bool) (sp : Nat) (m : Material) (k remaining : Nat)
    (range : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (valid : Valid r m)
    (endAt : k+remaining=172) (msk : Mask) (cur : NodesAt r sp m k msk s) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤289*remaining ∧ NodesAt r sp m 172 m' t ∧
      includesMask msk m' ∧ RegsPreserved nodeClobber s t ∧ MemEqOutside (nodeRanges sp) s t := by
  induction remaining generalizing s k msk with
  | zero =>
    have K : k=172 := by omega
    exact ⟨s,0,0,msk,Steps.refl _,by decide,K ▸ cur,fun _ e=>e,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ rem ih =>
    let i : Fin 172:=⟨k,by omega⟩
    obtain ⟨u,n,c,m1,run,price,atU,more,reg,frame⟩:=node_next s r sp m i range valid msk cur
    obtain ⟨t,n2,c2,m2,rest,cost,atT,last,reg2,frame2⟩:=ih u (k+1) (by omega) m1 atU
    exact ⟨t,n+n2,c+c2,m2,run.trans rest,by omega,atT,fun i h=>last i (more i h),
      fun q h=>(reg2 q h).trans (reg q h),fun q h=>(frame2 q h).trans (frame q h)⟩
#print axioms nodes_loop
end ShrincsGolfCandidate.Caps2833.WirePack
end
