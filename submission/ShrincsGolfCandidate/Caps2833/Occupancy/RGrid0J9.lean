import ShrincsGolfCandidate.Caps2833.Occupancy.Filter
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J9A12
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RGrid0J9
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert false 9 [8,10,10,6] 0 225)
theorem actual_input : insert false 9 [8,10,10,6] 0 225=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 4800 sparse (1,8,1))
private theorem stage1 : stage 4800 sparse (1,8,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 4800 grid1 (1,8,2))
private theorem stage2 : stage 4800 grid1 (1,8,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 4800 grid2 (1,8,4))
private theorem stage3 : stage 4800 grid2 (1,8,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 4800 grid3 (8,10,1))
private theorem stage4 : stage 4800 grid3 (8,10,1)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 4800 grid4 (8,10,2))
private theorem stage5 : stage 4800 grid4 (8,10,2)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 4800 grid5 (8,10,4))
private theorem stage6 : stage 4800 grid5 (8,10,4)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 4800 grid6 (8,10,8))
private theorem stage7 : stage 4800 grid6 (8,10,8)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 4800 grid7 (80,10,1))
private theorem stage8 : stage 4800 grid7 (80,10,1)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 4800 grid8 (80,10,2))
private theorem stage9 : stage 4800 grid8 (80,10,2)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 4800 grid9 (80,10,4))
private theorem stage10 : stage 4800 grid9 (80,10,4)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 4800 grid10 (80,10,8))
private theorem stage11 : stage 4800 grid10 (80,10,8)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 4800 grid11 (800,6,1))
private theorem stage12 : stage 4800 grid11 (800,6,1)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 4800 grid12 (800,6,2))
private theorem stage13 : stage 4800 grid12 (800,6,2)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 4800 grid13 (800,6,4))
private theorem stage14 : stage 4800 grid13 (800,6,4)=grid14 := by decide +kernel
theorem actual_prefix : prefixGrid false 9 [8,10,10,6]=grid14 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells false 9).1=225 from rfl,actual_input]
  rw [show geometry 1 6 [8,10,10,6]=[(1,8,1),(1,8,2),(1,8,4),(8,10,1),(8,10,2),(8,10,4),(8,10,8),(80,10,1),(80,10,2),(80,10,4),(80,10,8),(800,6,1),(800,6,2),(800,6,4)] by decide +kernel,show ([8,10,10,6]:List Nat).prod=4800 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14]
end F5Caps2833.Occupancy.Grid.RGrid0J9
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J0
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 0 [7,10,11,12] 0 246)
theorem actual_input : insert true 0 [7,10,11,12] 0 246=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 9240 sparse (1,7,1))
private theorem stage1 : stage 9240 sparse (1,7,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 9240 grid1 (1,7,2))
private theorem stage2 : stage 9240 grid1 (1,7,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 9240 grid2 (1,7,4))
private theorem stage3 : stage 9240 grid2 (1,7,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 9240 grid3 (7,10,1))
private theorem stage4 : stage 9240 grid3 (7,10,1)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 9240 grid4 (7,10,2))
private theorem stage5 : stage 9240 grid4 (7,10,2)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 9240 grid5 (7,10,4))
private theorem stage6 : stage 9240 grid5 (7,10,4)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 9240 grid6 (7,10,8))
private theorem stage7 : stage 9240 grid6 (7,10,8)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 9240 grid7 (70,11,1))
private theorem stage8 : stage 9240 grid7 (70,11,1)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 9240 grid8 (70,11,2))
private theorem stage9 : stage 9240 grid8 (70,11,2)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 9240 grid9 (70,11,4))
private theorem stage10 : stage 9240 grid9 (70,11,4)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 9240 grid10 (70,11,8))
private theorem stage11 : stage 9240 grid10 (70,11,8)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 9240 grid11 (770,12,1))
private theorem stage12 : stage 9240 grid11 (770,12,1)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 9240 grid12 (770,12,2))
private theorem stage13 : stage 9240 grid12 (770,12,2)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 9240 grid13 (770,12,4))
private theorem stage14 : stage 9240 grid13 (770,12,4)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 9240 grid14 (770,12,8))
private theorem stage15 : stage 9240 grid14 (770,12,8)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 0 [7,10,11,12]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 0).1=246 from rfl,actual_input]
  rw [show geometry 1 6 [7,10,11,12]=[(1,7,1),(1,7,2),(1,7,4),(7,10,1),(7,10,2),(7,10,4),(7,10,8),(70,11,1),(70,11,2),(70,11,4),(70,11,8),(770,12,1),(770,12,2),(770,12,4),(770,12,8)] by decide +kernel,show ([7,10,11,12]:List Nat).prod=9240 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J0
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J1
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 1 [9,10,10,6] 0 240)
theorem actual_input : insert true 1 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 1 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 1).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J1
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J10
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 10 [9,10,10,6] 0 240)
theorem actual_input : insert true 10 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 10 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 10).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J10
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J11
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 11 [9,10,12,18] 0 704)
theorem actual_input : insert true 11 [9,10,12,18] 0 704=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 19440 sparse (1,9,1))
private theorem stage1 : stage 19440 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 19440 grid1 (1,9,2))
private theorem stage2 : stage 19440 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 19440 grid2 (1,9,4))
private theorem stage3 : stage 19440 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 19440 grid3 (1,9,8))
private theorem stage4 : stage 19440 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 19440 grid4 (9,10,1))
private theorem stage5 : stage 19440 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 19440 grid5 (9,10,2))
private theorem stage6 : stage 19440 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 19440 grid6 (9,10,4))
private theorem stage7 : stage 19440 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 19440 grid7 (9,10,8))
private theorem stage8 : stage 19440 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 19440 grid8 (90,12,1))
private theorem stage9 : stage 19440 grid8 (90,12,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 19440 grid9 (90,12,2))
private theorem stage10 : stage 19440 grid9 (90,12,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 19440 grid10 (90,12,4))
private theorem stage11 : stage 19440 grid10 (90,12,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 19440 grid11 (90,12,8))
private theorem stage12 : stage 19440 grid11 (90,12,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 19440 grid12 (1080,18,1))
private theorem stage13 : stage 19440 grid12 (1080,18,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 19440 grid13 (1080,18,2))
private theorem stage14 : stage 19440 grid13 (1080,18,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 19440 grid14 (1080,18,4))
private theorem stage15 : stage 19440 grid14 (1080,18,4)=grid15 := by decide +kernel
def grid16:Nat:=natLiteral% (stage 19440 grid15 (1080,18,8))
private theorem stage16 : stage 19440 grid15 (1080,18,8)=grid16 := by decide +kernel
def grid17:Nat:=natLiteral% (stage 19440 grid16 (1080,18,16))
private theorem stage17 : stage 19440 grid16 (1080,18,16)=grid17 := by decide +kernel
theorem actual_prefix : prefixGrid true 11 [9,10,12,18]=grid17 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 11).1=704 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,12,18]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,12,1),(90,12,2),(90,12,4),(90,12,8),(1080,18,1),(1080,18,2),(1080,18,4),(1080,18,8),(1080,18,16)] by decide +kernel,show ([9,10,12,18]:List Nat).prod=19440 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15,stage16,stage17]
end F5Caps2833.Occupancy.Grid.RGrid1J11
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J2
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 2 [9,10,10,6] 0 240)
theorem actual_input : insert true 2 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 2 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 2).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J2
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J3
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 3 [9,10,10,6] 0 240)
theorem actual_input : insert true 3 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 3 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 3).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J3
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J4
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 4 [9,10,10,6] 0 240)
theorem actual_input : insert true 4 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 4 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 4).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J4
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J5
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 5 [7,8,9,8,10] 0 1253)
theorem actual_input : insert true 5 [7,8,9,8,10] 0 1253=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 40320 sparse (1,7,1))
private theorem stage1 : stage 40320 sparse (1,7,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 40320 grid1 (1,7,2))
private theorem stage2 : stage 40320 grid1 (1,7,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 40320 grid2 (1,7,4))
private theorem stage3 : stage 40320 grid2 (1,7,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 40320 grid3 (7,8,1))
private theorem stage4 : stage 40320 grid3 (7,8,1)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 40320 grid4 (7,8,2))
private theorem stage5 : stage 40320 grid4 (7,8,2)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 40320 grid5 (7,8,4))
private theorem stage6 : stage 40320 grid5 (7,8,4)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 40320 grid6 (56,9,1))
private theorem stage7 : stage 40320 grid6 (56,9,1)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 40320 grid7 (56,9,2))
private theorem stage8 : stage 40320 grid7 (56,9,2)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 40320 grid8 (56,9,4))
private theorem stage9 : stage 40320 grid8 (56,9,4)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 40320 grid9 (56,9,8))
private theorem stage10 : stage 40320 grid9 (56,9,8)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 40320 grid10 (504,8,1))
private theorem stage11 : stage 40320 grid10 (504,8,1)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 40320 grid11 (504,8,2))
private theorem stage12 : stage 40320 grid11 (504,8,2)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 40320 grid12 (504,8,4))
private theorem stage13 : stage 40320 grid12 (504,8,4)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 40320 grid13 (4032,10,1))
private theorem stage14 : stage 40320 grid13 (4032,10,1)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 40320 grid14 (4032,10,2))
private theorem stage15 : stage 40320 grid14 (4032,10,2)=grid15 := by decide +kernel
def grid16:Nat:=natLiteral% (stage 40320 grid15 (4032,10,4))
private theorem stage16 : stage 40320 grid15 (4032,10,4)=grid16 := by decide +kernel
def grid17:Nat:=natLiteral% (stage 40320 grid16 (4032,10,8))
private theorem stage17 : stage 40320 grid16 (4032,10,8)=grid17 := by decide +kernel
theorem actual_prefix : prefixGrid true 5 [7,8,9,8,10]=grid17 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 5).1=1253 from rfl,actual_input]
  rw [show geometry 1 6 [7,8,9,8,10]=[(1,7,1),(1,7,2),(1,7,4),(7,8,1),(7,8,2),(7,8,4),(56,9,1),(56,9,2),(56,9,4),(56,9,8),(504,8,1),(504,8,2),(504,8,4),(4032,10,1),(4032,10,2),(4032,10,4),(4032,10,8)] by decide +kernel,show ([7,8,9,8,10]:List Nat).prod=40320 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15,stage16,stage17]
end F5Caps2833.Occupancy.Grid.RGrid1J5
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J6
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 6 [9,10,10,6] 0 240)
theorem actual_input : insert true 6 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 6 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 6).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J6
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J7
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 7 [9,10,10,6] 0 240)
theorem actual_input : insert true 7 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 7 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 7).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J7
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J8
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 8 [9,10,10,6] 0 240)
theorem actual_input : insert true 8 [9,10,10,6] 0 240=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 5400 sparse (1,9,1))
private theorem stage1 : stage 5400 sparse (1,9,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 5400 grid1 (1,9,2))
private theorem stage2 : stage 5400 grid1 (1,9,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 5400 grid2 (1,9,4))
private theorem stage3 : stage 5400 grid2 (1,9,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 5400 grid3 (1,9,8))
private theorem stage4 : stage 5400 grid3 (1,9,8)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 5400 grid4 (9,10,1))
private theorem stage5 : stage 5400 grid4 (9,10,1)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 5400 grid5 (9,10,2))
private theorem stage6 : stage 5400 grid5 (9,10,2)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 5400 grid6 (9,10,4))
private theorem stage7 : stage 5400 grid6 (9,10,4)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 5400 grid7 (9,10,8))
private theorem stage8 : stage 5400 grid7 (9,10,8)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 5400 grid8 (90,10,1))
private theorem stage9 : stage 5400 grid8 (90,10,1)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 5400 grid9 (90,10,2))
private theorem stage10 : stage 5400 grid9 (90,10,2)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 5400 grid10 (90,10,4))
private theorem stage11 : stage 5400 grid10 (90,10,4)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 5400 grid11 (90,10,8))
private theorem stage12 : stage 5400 grid11 (90,10,8)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 5400 grid12 (900,6,1))
private theorem stage13 : stage 5400 grid12 (900,6,1)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 5400 grid13 (900,6,2))
private theorem stage14 : stage 5400 grid13 (900,6,2)=grid14 := by decide +kernel
def grid15:Nat:=natLiteral% (stage 5400 grid14 (900,6,4))
private theorem stage15 : stage 5400 grid14 (900,6,4)=grid15 := by decide +kernel
theorem actual_prefix : prefixGrid true 8 [9,10,10,6]=grid15 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 8).1=240 from rfl,actual_input]
  rw [show geometry 1 6 [9,10,10,6]=[(1,9,1),(1,9,2),(1,9,4),(1,9,8),(9,10,1),(9,10,2),(9,10,4),(9,10,8),(90,10,1),(90,10,2),(90,10,4),(90,10,8),(900,6,1),(900,6,2),(900,6,4)] by decide +kernel,show ([9,10,10,6]:List Nat).prod=5400 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14,stage15]
end F5Caps2833.Occupancy.Grid.RGrid1J8
end

section
namespace F5Caps2833.Occupancy.Grid.RGrid1J9
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def sparse : Nat := natLiteral% (insert true 9 [8,10,10,6] 0 225)
theorem actual_input : insert true 9 [8,10,10,6] 0 225=sparse := by decide +kernel
def grid1:Nat:=natLiteral% (stage 4800 sparse (1,8,1))
private theorem stage1 : stage 4800 sparse (1,8,1)=grid1 := by decide +kernel
def grid2:Nat:=natLiteral% (stage 4800 grid1 (1,8,2))
private theorem stage2 : stage 4800 grid1 (1,8,2)=grid2 := by decide +kernel
def grid3:Nat:=natLiteral% (stage 4800 grid2 (1,8,4))
private theorem stage3 : stage 4800 grid2 (1,8,4)=grid3 := by decide +kernel
def grid4:Nat:=natLiteral% (stage 4800 grid3 (8,10,1))
private theorem stage4 : stage 4800 grid3 (8,10,1)=grid4 := by decide +kernel
def grid5:Nat:=natLiteral% (stage 4800 grid4 (8,10,2))
private theorem stage5 : stage 4800 grid4 (8,10,2)=grid5 := by decide +kernel
def grid6:Nat:=natLiteral% (stage 4800 grid5 (8,10,4))
private theorem stage6 : stage 4800 grid5 (8,10,4)=grid6 := by decide +kernel
def grid7:Nat:=natLiteral% (stage 4800 grid6 (8,10,8))
private theorem stage7 : stage 4800 grid6 (8,10,8)=grid7 := by decide +kernel
def grid8:Nat:=natLiteral% (stage 4800 grid7 (80,10,1))
private theorem stage8 : stage 4800 grid7 (80,10,1)=grid8 := by decide +kernel
def grid9:Nat:=natLiteral% (stage 4800 grid8 (80,10,2))
private theorem stage9 : stage 4800 grid8 (80,10,2)=grid9 := by decide +kernel
def grid10:Nat:=natLiteral% (stage 4800 grid9 (80,10,4))
private theorem stage10 : stage 4800 grid9 (80,10,4)=grid10 := by decide +kernel
def grid11:Nat:=natLiteral% (stage 4800 grid10 (80,10,8))
private theorem stage11 : stage 4800 grid10 (80,10,8)=grid11 := by decide +kernel
def grid12:Nat:=natLiteral% (stage 4800 grid11 (800,6,1))
private theorem stage12 : stage 4800 grid11 (800,6,1)=grid12 := by decide +kernel
def grid13:Nat:=natLiteral% (stage 4800 grid12 (800,6,2))
private theorem stage13 : stage 4800 grid12 (800,6,2)=grid13 := by decide +kernel
def grid14:Nat:=natLiteral% (stage 4800 grid13 (800,6,4))
private theorem stage14 : stage 4800 grid13 (800,6,4)=grid14 := by decide +kernel
theorem actual_prefix : prefixGrid true 9 [8,10,10,6]=grid14 := by
  unfold prefixGrid
  rw [show (ShrincsGolfCandidate.Caps2833.Forest.Rows.cells true 9).1=225 from rfl,actual_input]
  rw [show geometry 1 6 [8,10,10,6]=[(1,8,1),(1,8,2),(1,8,4),(8,10,1),(8,10,2),(8,10,4),(8,10,8),(80,10,1),(80,10,2),(80,10,4),(80,10,8),(800,6,1),(800,6,2),(800,6,4)] by decide +kernel,show ([8,10,10,6]:List Nat).prod=4800 by decide]
  simp only [List.foldl_cons,List.foldl_nil,stage1,stage2,stage3,stage4,stage5,stage6,stage7,stage8,stage9,stage10,stage11,stage12,stage13,stage14]
end F5Caps2833.Occupancy.Grid.RGrid1J9
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 0 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S0
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 1 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S1
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 2 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S2
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 3 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S3
end
