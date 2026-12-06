import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R5B0

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part720 : sliceCheck false 5 720 16=true := by decide +kernel
private theorem part736 : sliceCheck false 5 736 16=true := by decide +kernel
private theorem part752 : sliceCheck false 5 752 16=true := by decide +kernel
private theorem part768 : sliceCheck false 5 768 16=true := by decide +kernel
private theorem part784 : sliceCheck false 5 784 16=true := by decide +kernel
theorem chunk0R5B9 : sliceCheck false 5 720 80=true := (slice_join (r:=false) (j:=5) (s:=720) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=720) (n:=16) (m:=16) part720 part736) (slice_join (r:=false) (j:=5) (s:=752) (n:=16) (m:=32) part752 (slice_join (r:=false) (j:=5) (s:=768) (n:=16) (m:=16) part768 part784)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit0_5 : checkCells false 5=true :=
 check_of_slice (r:=false) (j:=5) (n:=1197) (by decide +kernel) (by decide +kernel) (slice_join (r:=false) (j:=5) (s:=0) (n:=560) (m:=637) (slice_join (r:=false) (j:=5) (s:=0) (n:=240) (m:=320) (slice_join (r:=false) (j:=5) (s:=0) (n:=80) (m:=160) chunk0R5B0 (slice_join (r:=false) (j:=5) (s:=80) (n:=80) (m:=80) chunk0R5B1 chunk0R5B2)) (slice_join (r:=false) (j:=5) (s:=240) (n:=160) (m:=160) (slice_join (r:=false) (j:=5) (s:=240) (n:=80) (m:=80) chunk0R5B3 chunk0R5B4) (slice_join (r:=false) (j:=5) (s:=400) (n:=80) (m:=80) chunk0R5B5 chunk0R5B6))) (slice_join (r:=false) (j:=5) (s:=560) (n:=320) (m:=317) (slice_join (r:=false) (j:=5) (s:=560) (n:=160) (m:=160) (slice_join (r:=false) (j:=5) (s:=560) (n:=80) (m:=80) chunk0R5B7 chunk0R5B8) (slice_join (r:=false) (j:=5) (s:=720) (n:=80) (m:=80) chunk0R5B9 chunk0R5B10)) (slice_join (r:=false) (j:=5) (s:=880) (n:=160) (m:=157) (slice_join (r:=false) (j:=5) (s:=880) (n:=80) (m:=80) chunk0R5B11 chunk0R5B12) (slice_join (r:=false) (j:=5) (s:=1040) (n:=80) (m:=77) chunk0R5B13 chunk0R5B14))))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck false 6 0 16=true := by decide +kernel
private theorem part16 : sliceCheck false 6 16 16=true := by decide +kernel
private theorem part32 : sliceCheck false 6 32 16=true := by decide +kernel
private theorem part48 : sliceCheck false 6 48 16=true := by decide +kernel
private theorem part64 : sliceCheck false 6 64 16=true := by decide +kernel
theorem chunk0R6B0 : sliceCheck false 6 0 80=true := (slice_join (r:=false) (j:=6) (s:=0) (n:=32) (m:=48) (slice_join (r:=false) (j:=6) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=false) (j:=6) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=false) (j:=6) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck false 6 80 16=true := by decide +kernel
private theorem part96 : sliceCheck false 6 96 16=true := by decide +kernel
private theorem part112 : sliceCheck false 6 112 16=true := by decide +kernel
private theorem part128 : sliceCheck false 6 128 16=true := by decide +kernel
private theorem part144 : sliceCheck false 6 144 16=true := by decide +kernel
theorem chunk0R6B1 : sliceCheck false 6 80 80=true := (slice_join (r:=false) (j:=6) (s:=80) (n:=32) (m:=48) (slice_join (r:=false) (j:=6) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=false) (j:=6) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=false) (j:=6) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck false 6 160 16=true := by decide +kernel
private theorem part176 : sliceCheck false 6 176 16=true := by decide +kernel
private theorem part192 : sliceCheck false 6 192 16=true := by decide +kernel
private theorem part208 : sliceCheck false 6 208 16=true := by decide +kernel
private theorem part224 : sliceCheck false 6 224 16=true := by decide +kernel
theorem chunk0R6B2 : sliceCheck false 6 160 80=true := (slice_join (r:=false) (j:=6) (s:=160) (n:=32) (m:=48) (slice_join (r:=false) (j:=6) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=false) (j:=6) (s:=192) (n:=16) (m:=32) part192 (slice_join (r:=false) (j:=6) (s:=208) (n:=16) (m:=16) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit0_6 : checkCells false 6=true :=
 check_of_slice (r:=false) (j:=6) (n:=240) (by decide +kernel) (by decide +kernel) (slice_join (r:=false) (j:=6) (s:=0) (n:=80) (m:=160) chunk0R6B0 (slice_join (r:=false) (j:=6) (s:=80) (n:=80) (m:=80) chunk0R6B1 chunk0R6B2))
end F5Caps2833.Occupancy
end
