import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck false 3 0 16=true := by decide +kernel
private theorem part16 : sliceCheck false 3 16 16=true := by decide +kernel
private theorem part32 : sliceCheck false 3 32 16=true := by decide +kernel
private theorem part48 : sliceCheck false 3 48 16=true := by decide +kernel
private theorem part64 : sliceCheck false 3 64 16=true := by decide +kernel
theorem chunk0R3B0 : sliceCheck false 3 0 80=true := (slice_join (r:=false) (j:=3) (s:=0) (n:=32) (m:=48) (slice_join (r:=false) (j:=3) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=false) (j:=3) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=false) (j:=3) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck false 3 80 16=true := by decide +kernel
private theorem part96 : sliceCheck false 3 96 16=true := by decide +kernel
private theorem part112 : sliceCheck false 3 112 16=true := by decide +kernel
private theorem part128 : sliceCheck false 3 128 16=true := by decide +kernel
private theorem part144 : sliceCheck false 3 144 16=true := by decide +kernel
theorem chunk0R3B1 : sliceCheck false 3 80 80=true := (slice_join (r:=false) (j:=3) (s:=80) (n:=32) (m:=48) (slice_join (r:=false) (j:=3) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=false) (j:=3) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=false) (j:=3) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck false 3 160 16=true := by decide +kernel
private theorem part176 : sliceCheck false 3 176 16=true := by decide +kernel
private theorem part192 : sliceCheck false 3 192 16=true := by decide +kernel
private theorem part208 : sliceCheck false 3 208 16=true := by decide +kernel
private theorem part224 : sliceCheck false 3 224 16=true := by decide +kernel
theorem chunk0R3B2 : sliceCheck false 3 160 80=true := (slice_join (r:=false) (j:=3) (s:=160) (n:=32) (m:=48) (slice_join (r:=false) (j:=3) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=false) (j:=3) (s:=192) (n:=16) (m:=32) part192 (slice_join (r:=false) (j:=3) (s:=208) (n:=16) (m:=16) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit0_3 : checkCells false 3=true :=
 check_of_slice (r:=false) (j:=3) (n:=240) (by decide +kernel) (by decide +kernel) (slice_join (r:=false) (j:=3) (s:=0) (n:=80) (m:=160) chunk0R3B0 (slice_join (r:=false) (j:=3) (s:=80) (n:=80) (m:=80) chunk0R3B1 chunk0R3B2))
end F5Caps2833.Occupancy
end
