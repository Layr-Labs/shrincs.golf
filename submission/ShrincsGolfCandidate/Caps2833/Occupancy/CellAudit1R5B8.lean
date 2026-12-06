import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R5B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R5B14P1168

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part640 : sliceCheck true 5 640 16=true := by decide +kernel
private theorem part656 : sliceCheck true 5 656 16=true := by decide +kernel
private theorem part672 : sliceCheck true 5 672 16=true := by decide +kernel
private theorem part688 : sliceCheck true 5 688 16=true := by decide +kernel
private theorem part704 : sliceCheck true 5 704 16=true := by decide +kernel
theorem chunk1R5B8 : sliceCheck true 5 640 80=true := (slice_join (r:=true) (j:=5) (s:=640) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=640) (n:=16) (m:=16) part640 part656) (slice_join (r:=true) (j:=5) (s:=672) (n:=16) (m:=32) part672 (slice_join (r:=true) (j:=5) (s:=688) (n:=16) (m:=16) part688 part704)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part720 : sliceCheck true 5 720 16=true := by decide +kernel
private theorem part736 : sliceCheck true 5 736 16=true := by decide +kernel
private theorem part752 : sliceCheck true 5 752 16=true := by decide +kernel
private theorem part768 : sliceCheck true 5 768 16=true := by decide +kernel
private theorem part784 : sliceCheck true 5 784 16=true := by decide +kernel
theorem chunk1R5B9 : sliceCheck true 5 720 80=true := (slice_join (r:=true) (j:=5) (s:=720) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=720) (n:=16) (m:=16) part720 part736) (slice_join (r:=true) (j:=5) (s:=752) (n:=16) (m:=32) part752 (slice_join (r:=true) (j:=5) (s:=768) (n:=16) (m:=16) part768 part784)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit1_5 : checkCells true 5=true :=
 check_of_slice (r:=true) (j:=5) (n:=1253) (by decide +kernel) (by decide +kernel) (slice_join (r:=true) (j:=5) (s:=0) (n:=640) (m:=613) (slice_join (r:=true) (j:=5) (s:=0) (n:=320) (m:=320) (slice_join (r:=true) (j:=5) (s:=0) (n:=160) (m:=160) (slice_join (r:=true) (j:=5) (s:=0) (n:=80) (m:=80) chunk1R5B0 chunk1R5B1) (slice_join (r:=true) (j:=5) (s:=160) (n:=80) (m:=80) chunk1R5B2 chunk1R5B3)) (slice_join (r:=true) (j:=5) (s:=320) (n:=160) (m:=160) (slice_join (r:=true) (j:=5) (s:=320) (n:=80) (m:=80) chunk1R5B4 chunk1R5B5) (slice_join (r:=true) (j:=5) (s:=480) (n:=80) (m:=80) chunk1R5B6 chunk1R5B7))) (slice_join (r:=true) (j:=5) (s:=640) (n:=320) (m:=293) (slice_join (r:=true) (j:=5) (s:=640) (n:=160) (m:=160) (slice_join (r:=true) (j:=5) (s:=640) (n:=80) (m:=80) chunk1R5B8 chunk1R5B9) (slice_join (r:=true) (j:=5) (s:=800) (n:=80) (m:=80) chunk1R5B10 chunk1R5B11)) (slice_join (r:=true) (j:=5) (s:=960) (n:=160) (m:=133) (slice_join (r:=true) (j:=5) (s:=960) (n:=80) (m:=80) chunk1R5B12 chunk1R5B13) (slice_join (r:=true) (j:=5) (s:=1120) (n:=80) (m:=53) chunk1R5B14 chunk1R5B15))))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck true 6 0 16=true := by decide +kernel
private theorem part16 : sliceCheck true 6 16 16=true := by decide +kernel
private theorem part32 : sliceCheck true 6 32 16=true := by decide +kernel
private theorem part48 : sliceCheck true 6 48 16=true := by decide +kernel
private theorem part64 : sliceCheck true 6 64 16=true := by decide +kernel
theorem chunk1R6B0 : sliceCheck true 6 0 80=true := (slice_join (r:=true) (j:=6) (s:=0) (n:=32) (m:=48) (slice_join (r:=true) (j:=6) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=true) (j:=6) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=true) (j:=6) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck true 6 80 16=true := by decide +kernel
private theorem part96 : sliceCheck true 6 96 16=true := by decide +kernel
private theorem part112 : sliceCheck true 6 112 16=true := by decide +kernel
private theorem part128 : sliceCheck true 6 128 16=true := by decide +kernel
private theorem part144 : sliceCheck true 6 144 16=true := by decide +kernel
theorem chunk1R6B1 : sliceCheck true 6 80 80=true := (slice_join (r:=true) (j:=6) (s:=80) (n:=32) (m:=48) (slice_join (r:=true) (j:=6) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=true) (j:=6) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=true) (j:=6) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck true 6 160 16=true := by decide +kernel
private theorem part176 : sliceCheck true 6 176 16=true := by decide +kernel
private theorem part192 : sliceCheck true 6 192 16=true := by decide +kernel
private theorem part208 : sliceCheck true 6 208 16=true := by decide +kernel
private theorem part224 : sliceCheck true 6 224 16=true := by decide +kernel
theorem chunk1R6B2 : sliceCheck true 6 160 80=true := (slice_join (r:=true) (j:=6) (s:=160) (n:=32) (m:=48) (slice_join (r:=true) (j:=6) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=true) (j:=6) (s:=192) (n:=16) (m:=32) part192 (slice_join (r:=true) (j:=6) (s:=208) (n:=16) (m:=16) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit1_6 : checkCells true 6=true :=
 check_of_slice (r:=true) (j:=6) (n:=240) (by decide +kernel) (by decide +kernel) (slice_join (r:=true) (j:=6) (s:=0) (n:=80) (m:=160) chunk1R6B0 (slice_join (r:=true) (j:=6) (s:=80) (n:=80) (m:=80) chunk1R6B1 chunk1R6B2))
end F5Caps2833.Occupancy
end
