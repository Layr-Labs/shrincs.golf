import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck true 0 0 16=true := by decide +kernel
private theorem part16 : sliceCheck true 0 16 16=true := by decide +kernel
private theorem part32 : sliceCheck true 0 32 16=true := by decide +kernel
private theorem part48 : sliceCheck true 0 48 16=true := by decide +kernel
private theorem part64 : sliceCheck true 0 64 16=true := by decide +kernel
theorem chunk1R0B0 : sliceCheck true 0 0 80=true := (slice_join (r:=true) (j:=0) (s:=0) (n:=32) (m:=48) (slice_join (r:=true) (j:=0) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=true) (j:=0) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=true) (j:=0) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck true 0 80 16=true := by decide +kernel
private theorem part96 : sliceCheck true 0 96 16=true := by decide +kernel
private theorem part112 : sliceCheck true 0 112 16=true := by decide +kernel
private theorem part128 : sliceCheck true 0 128 16=true := by decide +kernel
private theorem part144 : sliceCheck true 0 144 16=true := by decide +kernel
theorem chunk1R0B1 : sliceCheck true 0 80 80=true := (slice_join (r:=true) (j:=0) (s:=80) (n:=32) (m:=48) (slice_join (r:=true) (j:=0) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=true) (j:=0) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=true) (j:=0) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck true 0 160 16=true := by decide +kernel
private theorem part176 : sliceCheck true 0 176 16=true := by decide +kernel
private theorem part192 : sliceCheck true 0 192 16=true := by decide +kernel
private theorem part208 : sliceCheck true 0 208 16=true := by decide +kernel
private theorem part224 : sliceCheck true 0 224 16=true := by decide +kernel
theorem chunk1R0B2 : sliceCheck true 0 160 80=true := (slice_join (r:=true) (j:=0) (s:=160) (n:=32) (m:=48) (slice_join (r:=true) (j:=0) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=true) (j:=0) (s:=192) (n:=16) (m:=32) part192 (slice_join (r:=true) (j:=0) (s:=208) (n:=16) (m:=16) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part240 : sliceCheck true 0 240 6=true := by decide +kernel
theorem chunk1R0B3 : sliceCheck true 0 240 6=true := part240
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit1_0 : checkCells true 0=true :=
 check_of_slice (r:=true) (j:=0) (n:=246) (by decide +kernel) (by decide +kernel) (slice_join (r:=true) (j:=0) (s:=0) (n:=160) (m:=86) (slice_join (r:=true) (j:=0) (s:=0) (n:=80) (m:=80) chunk1R0B0 chunk1R0B1) (slice_join (r:=true) (j:=0) (s:=160) (n:=80) (m:=6) chunk1R0B2 chunk1R0B3))
end F5Caps2833.Occupancy
end
