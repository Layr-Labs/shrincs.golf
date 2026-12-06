import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck true 5 0 16=true := by decide +kernel
private theorem part16 : sliceCheck true 5 16 16=true := by decide +kernel
private theorem part32 : sliceCheck true 5 32 16=true := by decide +kernel
private theorem part48 : sliceCheck true 5 48 16=true := by decide +kernel
private theorem part64 : sliceCheck true 5 64 16=true := by decide +kernel
theorem chunk1R5B0 : sliceCheck true 5 0 80=true := (slice_join (r:=true) (j:=5) (s:=0) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=true) (j:=5) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=true) (j:=5) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck true 5 80 16=true := by decide +kernel
private theorem part96 : sliceCheck true 5 96 16=true := by decide +kernel
private theorem part112 : sliceCheck true 5 112 16=true := by decide +kernel
private theorem part128 : sliceCheck true 5 128 16=true := by decide +kernel
private theorem part144 : sliceCheck true 5 144 16=true := by decide +kernel
theorem chunk1R5B1 : sliceCheck true 5 80 80=true := (slice_join (r:=true) (j:=5) (s:=80) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=true) (j:=5) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=true) (j:=5) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part800 : sliceCheck true 5 800 16=true := by decide +kernel
private theorem part816 : sliceCheck true 5 816 16=true := by decide +kernel
private theorem part832 : sliceCheck true 5 832 16=true := by decide +kernel
private theorem part848 : sliceCheck true 5 848 16=true := by decide +kernel
private theorem part864 : sliceCheck true 5 864 16=true := by decide +kernel
theorem chunk1R5B10 : sliceCheck true 5 800 80=true := (slice_join (r:=true) (j:=5) (s:=800) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=800) (n:=16) (m:=16) part800 part816) (slice_join (r:=true) (j:=5) (s:=832) (n:=16) (m:=32) part832 (slice_join (r:=true) (j:=5) (s:=848) (n:=16) (m:=16) part848 part864)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part880 : sliceCheck true 5 880 16=true := by decide +kernel
private theorem part896 : sliceCheck true 5 896 16=true := by decide +kernel
private theorem part912 : sliceCheck true 5 912 16=true := by decide +kernel
private theorem part928 : sliceCheck true 5 928 16=true := by decide +kernel
private theorem part944 : sliceCheck true 5 944 16=true := by decide +kernel
theorem chunk1R5B11 : sliceCheck true 5 880 80=true := (slice_join (r:=true) (j:=5) (s:=880) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=880) (n:=16) (m:=16) part880 part896) (slice_join (r:=true) (j:=5) (s:=912) (n:=16) (m:=32) part912 (slice_join (r:=true) (j:=5) (s:=928) (n:=16) (m:=16) part928 part944)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part960 : sliceCheck true 5 960 16=true := by decide +kernel
private theorem part976 : sliceCheck true 5 976 16=true := by decide +kernel
private theorem part992 : sliceCheck true 5 992 16=true := by decide +kernel
private theorem part1008 : sliceCheck true 5 1008 16=true := by decide +kernel
private theorem part1024 : sliceCheck true 5 1024 16=true := by decide +kernel
theorem chunk1R5B12 : sliceCheck true 5 960 80=true := (slice_join (r:=true) (j:=5) (s:=960) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=960) (n:=16) (m:=16) part960 part976) (slice_join (r:=true) (j:=5) (s:=992) (n:=16) (m:=32) part992 (slice_join (r:=true) (j:=5) (s:=1008) (n:=16) (m:=16) part1008 part1024)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1040 : sliceCheck true 5 1040 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1056 : sliceCheck true 5 1056 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1072 : sliceCheck true 5 1072 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1088 : sliceCheck true 5 1088 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1104 : sliceCheck true 5 1104 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem chunk1R5B13 : sliceCheck true 5 1040 80=true := (slice_join (r:=true) (j:=5) (s:=1040) (n:=32) (m:=48) (slice_join (r:=true) (j:=5) (s:=1040) (n:=16) (m:=16) lastpart1040 lastpart1056) (slice_join (r:=true) (j:=5) (s:=1072) (n:=16) (m:=32) lastpart1072 (slice_join (r:=true) (j:=5) (s:=1088) (n:=16) (m:=16) lastpart1088 lastpart1104)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1120 : sliceCheck true 5 1120 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1136 : sliceCheck true 5 1136 16=true := by decide +kernel
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option maxHeartbeats 6000000
theorem lastpart1152 : sliceCheck true 5 1152 16=true := by decide +kernel
end F5Caps2833.Occupancy
end
