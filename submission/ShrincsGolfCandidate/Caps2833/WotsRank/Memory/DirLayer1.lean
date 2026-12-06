import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows00
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows01
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows02
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows03
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows04
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows05
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows06
import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.CatalogRows07

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace L1
def caps : List Nat := [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 41, 41, 41, 41, 41, 41, 41, 41]
theorem header (b : Bool) : LayerHeader b 1 22 506 3504347682330904390901184007561194 187331914054363156024404593492198747658 := by cases b <;> decide +kernel

def d0 : Desc := ⟨21,50396,4,row021⟩
theorem d0_header (s : Bool) : Header s d0 ∧ Linked s 1 0 42 d0 := by cases s <;> decide +kernel
theorem d0_safe : SafeDesc d0 := by decide +kernel
theorem d0_cells (b : Bool) : Cells b d0 := by
  cases b
  · exact romRow021
  · exact signCells_of_verify d0 d0_safe romRow021
theorem d0_spec : d0.t.Spec (caps.drop 1) := row021_spec

def d1 : Desc := ⟨20,43724,4,row020⟩
theorem d1_header (s : Bool) : Header s d1 ∧ Linked s 1 1 42 d1 := by cases s <;> decide +kernel
theorem d1_safe : SafeDesc d1 := by decide +kernel
theorem d1_cells (b : Bool) : Cells b d1 := by
  cases b
  · exact romRow020
  · exact signCells_of_verify d1 d1_safe romRow020
theorem d1_spec : d1.t.Spec (caps.drop 2) := row020_spec

def d2 : Desc := ⟨19,37388,4,row019⟩
theorem d2_header (s : Bool) : Header s d2 ∧ Linked s 1 2 42 d2 := by cases s <;> decide +kernel
theorem d2_safe : SafeDesc d2 := by decide +kernel
theorem d2_cells (b : Bool) : Cells b d2 := by
  cases b
  · exact romRow019
  · exact signCells_of_verify d2 d2_safe romRow019
theorem d2_spec : d2.t.Spec (caps.drop 3) := row019_spec

def d3 : Desc := ⟨18,31388,4,row018⟩
theorem d3_header (s : Bool) : Header s d3 ∧ Linked s 1 3 42 d3 := by cases s <;> decide +kernel
theorem d3_safe : SafeDesc d3 := by decide +kernel
theorem d3_cells (b : Bool) : Cells b d3 := by
  cases b
  · exact romRow018
  · exact signCells_of_verify d3 d3_safe romRow018
theorem d3_spec : d3.t.Spec (caps.drop 4) := row018_spec

def d4 : Desc := ⟨17,27140,3,row017⟩
theorem d4_header (s : Bool) : Header s d4 ∧ Linked s 1 4 42 d4 := by cases s <;> decide +kernel
theorem d4_safe : SafeDesc d4 := by decide +kernel
theorem d4_cells (b : Bool) : Cells b d4 := by
  cases b
  · exact romRow017
  · exact signCells_of_verify d4 d4_safe romRow017
theorem d4_spec : d4.t.Spec (caps.drop 5) := row017_spec

def d5 : Desc := ⟨16,23144,3,row016⟩
theorem d5_header (s : Bool) : Header s d5 ∧ Linked s 1 5 42 d5 := by cases s <;> decide +kernel
theorem d5_safe : SafeDesc d5 := by decide +kernel
theorem d5_cells (b : Bool) : Cells b d5 := by
  cases b
  · exact romRow016
  · exact signCells_of_verify d5 d5_safe romRow016
theorem d5_spec : d5.t.Spec (caps.drop 6) := row016_spec

def d6 : Desc := ⟨15,19400,3,row015⟩
theorem d6_header (s : Bool) : Header s d6 ∧ Linked s 1 6 42 d6 := by cases s <;> decide +kernel
theorem d6_safe : SafeDesc d6 := by decide +kernel
theorem d6_cells (b : Bool) : Cells b d6 := by
  cases b
  · exact romRow015
  · exact signCells_of_verify d6 d6_safe romRow015
theorem d6_spec : d6.t.Spec (caps.drop 7) := row015_spec

def d7 : Desc := ⟨14,15908,3,row014⟩
theorem d7_header (s : Bool) : Header s d7 ∧ Linked s 1 7 42 d7 := by cases s <;> decide +kernel
theorem d7_safe : SafeDesc d7 := by decide +kernel
theorem d7_cells (b : Bool) : Cells b d7 := by
  cases b
  · exact romRow014
  · exact signCells_of_verify d7 d7_safe romRow014
theorem d7_spec : d7.t.Spec (caps.drop 8) := row014_spec

def d8 : Desc := ⟨13,12668,3,row013⟩
theorem d8_header (s : Bool) : Header s d8 ∧ Linked s 1 8 42 d8 := by cases s <;> decide +kernel
theorem d8_safe : SafeDesc d8 := by decide +kernel
theorem d8_cells (b : Bool) : Cells b d8 := by
  cases b
  · exact romRow013
  · exact signCells_of_verify d8 d8_safe romRow013
theorem d8_spec : d8.t.Spec (caps.drop 9) := row013_spec

def d9 : Desc := ⟨12,9680,3,row012⟩
theorem d9_header (s : Bool) : Header s d9 ∧ Linked s 1 9 42 d9 := by cases s <;> decide +kernel
theorem d9_safe : SafeDesc d9 := by decide +kernel
theorem d9_cells (b : Bool) : Cells b d9 := by
  cases b
  · exact romRow012
  · exact signCells_of_verify d9 d9_safe romRow012
theorem d9_spec : d9.t.Spec (caps.drop 10) := row012_spec

def d10 : Desc := ⟨11,7856,2,row011⟩
theorem d10_header (s : Bool) : Header s d10 ∧ Linked s 1 10 42 d10 := by cases s <;> decide +kernel
theorem d10_safe : SafeDesc d10 := by decide +kernel
theorem d10_cells (b : Bool) : Cells b d10 := by
  cases b
  · exact romRow011
  · exact signCells_of_verify d10 d10_safe romRow011
theorem d10_spec : d10.t.Spec (caps.drop 11) := row011_spec

def d11 : Desc := ⟨10,6200,2,row010⟩
theorem d11_header (s : Bool) : Header s d11 ∧ Linked s 1 11 42 d11 := by cases s <;> decide +kernel
theorem d11_safe : SafeDesc d11 := by decide +kernel
theorem d11_cells (b : Bool) : Cells b d11 := by
  cases b
  · exact romRow010
  · exact signCells_of_verify d11 d11_safe romRow010
theorem d11_spec : d11.t.Spec (caps.drop 12) := row010_spec

def d12 : Desc := ⟨9,4712,2,row009⟩
theorem d12_header (s : Bool) : Header s d12 ∧ Linked s 1 12 42 d12 := by cases s <;> decide +kernel
theorem d12_safe : SafeDesc d12 := by decide +kernel
theorem d12_cells (b : Bool) : Cells b d12 := by
  cases b
  · exact romRow009
  · exact signCells_of_verify d12 d12_safe romRow009
theorem d12_spec : d12.t.Spec (caps.drop 13) := row009_spec

def d13 : Desc := ⟨8,3392,2,row008⟩
theorem d13_header (s : Bool) : Header s d13 ∧ Linked s 1 13 42 d13 := by cases s <;> decide +kernel
theorem d13_safe : SafeDesc d13 := by decide +kernel
theorem d13_cells (b : Bool) : Cells b d13 := by
  cases b
  · exact romRow008
  · exact signCells_of_verify d13 d13_safe romRow008
theorem d13_spec : d13.t.Spec (caps.drop 14) := row008_spec

def d14 : Desc := ⟨7,2240,2,row007⟩
theorem d14_header (s : Bool) : Header s d14 ∧ Linked s 1 14 41 d14 := by cases s <;> decide +kernel
theorem d14_safe : SafeDesc d14 := by decide +kernel
theorem d14_cells (b : Bool) : Cells b d14 := by
  cases b
  · exact romRow007
  · exact signCells_of_verify d14 d14_safe romRow007
theorem d14_spec : d14.t.Spec (caps.drop 15) := row007_spec

def d15 : Desc := ⟨6,1248,2,row006⟩
theorem d15_header (s : Bool) : Header s d15 ∧ Linked s 1 15 41 d15 := by cases s <;> decide +kernel
theorem d15_safe : SafeDesc d15 := by decide +kernel
theorem d15_cells (b : Bool) : Cells b d15 := by
  cases b
  · exact romRow006
  · exact signCells_of_verify d15 d15_safe romRow006
theorem d15_spec : d15.t.Spec (caps.drop 16) := row006_spec

def d16 : Desc := ⟨5,836,1,row005⟩
theorem d16_header (s : Bool) : Header s d16 ∧ Linked s 1 16 41 d16 := by cases s <;> decide +kernel
theorem d16_safe : SafeDesc d16 := by decide +kernel
theorem d16_cells (b : Bool) : Cells b d16 := by
  cases b
  · exact romRow005
  · exact signCells_of_verify d16 d16_safe romRow005
theorem d16_spec : d16.t.Spec (caps.drop 17) := row005_spec

def d17 : Desc := ⟨4,504,1,row004⟩
theorem d17_header (s : Bool) : Header s d17 ∧ Linked s 1 17 41 d17 := by cases s <;> decide +kernel
theorem d17_safe : SafeDesc d17 := by decide +kernel
theorem d17_cells (b : Bool) : Cells b d17 := by
  cases b
  · exact romRow004
  · exact signCells_of_verify d17 d17_safe romRow004
theorem d17_spec : d17.t.Spec (caps.drop 18) := row004_spec

def d18 : Desc := ⟨3,256,1,row003⟩
theorem d18_header (s : Bool) : Header s d18 ∧ Linked s 1 18 41 d18 := by cases s <;> decide +kernel
theorem d18_safe : SafeDesc d18 := by decide +kernel
theorem d18_cells (b : Bool) : Cells b d18 := by
  cases b
  · exact romRow003
  · exact signCells_of_verify d18 d18_safe romRow003
theorem d18_spec : d18.t.Spec (caps.drop 19) := row003_spec

def d19 : Desc := ⟨2,88,1,row002⟩
theorem d19_header (s : Bool) : Header s d19 ∧ Linked s 1 19 41 d19 := by cases s <;> decide +kernel
theorem d19_safe : SafeDesc d19 := by decide +kernel
theorem d19_cells (b : Bool) : Cells b d19 := by
  cases b
  · exact romRow002
  · exact signCells_of_verify d19 d19_safe romRow002
theorem d19_spec : d19.t.Spec (caps.drop 20) := row002_spec

def d20 : Desc := ⟨1,4,1,row001⟩
theorem d20_header (s : Bool) : Header s d20 ∧ Linked s 1 20 41 d20 := by cases s <;> decide +kernel
theorem d20_safe : SafeDesc d20 := by decide +kernel
theorem d20_cells (b : Bool) : Cells b d20 := by
  cases b
  · exact romRow001
  · exact signCells_of_verify d20 d20_safe romRow001
theorem d20_spec : d20.t.Spec (caps.drop 21) := row001_spec

def d21 : Desc := ⟨0,0,1,row000⟩
theorem d21_header (s : Bool) : Header s d21 ∧ Linked s 1 21 41 d21 := by cases s <;> decide +kernel
theorem d21_safe : SafeDesc d21 := by decide +kernel
theorem d21_cells (b : Bool) : Cells b d21 := by
  cases b
  · exact romRow000
  · exact signCells_of_verify d21 d21_safe romRow000
theorem d21_spec : d21.t.Spec (caps.drop 22) := row000_spec
end L1
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
