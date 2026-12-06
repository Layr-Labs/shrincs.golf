import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck false 5 0 16=true := by decide +kernel
private theorem part16 : sliceCheck false 5 16 16=true := by decide +kernel
private theorem part32 : sliceCheck false 5 32 16=true := by decide +kernel
private theorem part48 : sliceCheck false 5 48 16=true := by decide +kernel
private theorem part64 : sliceCheck false 5 64 16=true := by decide +kernel
theorem chunk0R5B0 : sliceCheck false 5 0 80=true := (slice_join (r:=false) (j:=5) (s:=0) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=false) (j:=5) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=false) (j:=5) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck false 5 80 16=true := by decide +kernel
private theorem part96 : sliceCheck false 5 96 16=true := by decide +kernel
private theorem part112 : sliceCheck false 5 112 16=true := by decide +kernel
private theorem part128 : sliceCheck false 5 128 16=true := by decide +kernel
private theorem part144 : sliceCheck false 5 144 16=true := by decide +kernel
theorem chunk0R5B1 : sliceCheck false 5 80 80=true := (slice_join (r:=false) (j:=5) (s:=80) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=false) (j:=5) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=false) (j:=5) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part800 : sliceCheck false 5 800 16=true := by decide +kernel
private theorem part816 : sliceCheck false 5 816 16=true := by decide +kernel
private theorem part832 : sliceCheck false 5 832 16=true := by decide +kernel
private theorem part848 : sliceCheck false 5 848 16=true := by decide +kernel
private theorem part864 : sliceCheck false 5 864 16=true := by decide +kernel
theorem chunk0R5B10 : sliceCheck false 5 800 80=true := (slice_join (r:=false) (j:=5) (s:=800) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=800) (n:=16) (m:=16) part800 part816) (slice_join (r:=false) (j:=5) (s:=832) (n:=16) (m:=32) part832 (slice_join (r:=false) (j:=5) (s:=848) (n:=16) (m:=16) part848 part864)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part880 : sliceCheck false 5 880 16=true := by decide +kernel
private theorem part896 : sliceCheck false 5 896 16=true := by decide +kernel
private theorem part912 : sliceCheck false 5 912 16=true := by decide +kernel
private theorem part928 : sliceCheck false 5 928 16=true := by decide +kernel
private theorem part944 : sliceCheck false 5 944 16=true := by decide +kernel
theorem chunk0R5B11 : sliceCheck false 5 880 80=true := (slice_join (r:=false) (j:=5) (s:=880) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=880) (n:=16) (m:=16) part880 part896) (slice_join (r:=false) (j:=5) (s:=912) (n:=16) (m:=32) part912 (slice_join (r:=false) (j:=5) (s:=928) (n:=16) (m:=16) part928 part944)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part960 : sliceCheck false 5 960 16=true := by decide +kernel
private theorem part976 : sliceCheck false 5 976 16=true := by decide +kernel
private theorem part992 : sliceCheck false 5 992 16=true := by decide +kernel
private theorem part1008 : sliceCheck false 5 1008 16=true := by decide +kernel
private theorem part1024 : sliceCheck false 5 1024 16=true := by decide +kernel
theorem chunk0R5B12 : sliceCheck false 5 960 80=true := (slice_join (r:=false) (j:=5) (s:=960) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=960) (n:=16) (m:=16) part960 part976) (slice_join (r:=false) (j:=5) (s:=992) (n:=16) (m:=32) part992 (slice_join (r:=false) (j:=5) (s:=1008) (n:=16) (m:=16) part1008 part1024)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part1040 : sliceCheck false 5 1040 16=true := by decide +kernel
private theorem part1056 : sliceCheck false 5 1056 16=true := by decide +kernel
private theorem part1072 : sliceCheck false 5 1072 16=true := by decide +kernel
private theorem part1088 : sliceCheck false 5 1088 16=true := by decide +kernel
private theorem part1104 : sliceCheck false 5 1104 16=true := by decide +kernel
theorem chunk0R5B13 : sliceCheck false 5 1040 80=true := (slice_join (r:=false) (j:=5) (s:=1040) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=1040) (n:=16) (m:=16) part1040 part1056) (slice_join (r:=false) (j:=5) (s:=1072) (n:=16) (m:=32) part1072 (slice_join (r:=false) (j:=5) (s:=1088) (n:=16) (m:=16) part1088 part1104)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part1120 : sliceCheck false 5 1120 16=true := by decide +kernel
private theorem part1136 : sliceCheck false 5 1136 16=true := by decide +kernel
private theorem part1152 : sliceCheck false 5 1152 16=true := by decide +kernel
private theorem part1168 : sliceCheck false 5 1168 16=true := by decide +kernel
private theorem part1184 : sliceCheck false 5 1184 13=true := by decide +kernel
theorem chunk0R5B14 : sliceCheck false 5 1120 77=true := (slice_join (r:=false) (j:=5) (s:=1120) (n:=32) (m:=45) (slice_join (r:=false) (j:=5) (s:=1120) (n:=16) (m:=16) part1120 part1136) (slice_join (r:=false) (j:=5) (s:=1152) (n:=16) (m:=29) part1152 (slice_join (r:=false) (j:=5) (s:=1168) (n:=16) (m:=13) part1168 part1184)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck false 5 160 16=true := by decide +kernel
private theorem part176 : sliceCheck false 5 176 16=true := by decide +kernel
private theorem part192 : sliceCheck false 5 192 16=true := by decide +kernel
private theorem part208 : sliceCheck false 5 208 16=true := by decide +kernel
private theorem part224 : sliceCheck false 5 224 16=true := by decide +kernel
theorem chunk0R5B2 : sliceCheck false 5 160 80=true := (slice_join (r:=false) (j:=5) (s:=160) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=false) (j:=5) (s:=192) (n:=16) (m:=32) part192 (slice_join (r:=false) (j:=5) (s:=208) (n:=16) (m:=16) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part240 : sliceCheck false 5 240 16=true := by decide +kernel
private theorem part256 : sliceCheck false 5 256 16=true := by decide +kernel
private theorem part272 : sliceCheck false 5 272 16=true := by decide +kernel
private theorem part288 : sliceCheck false 5 288 16=true := by decide +kernel
private theorem part304 : sliceCheck false 5 304 16=true := by decide +kernel
theorem chunk0R5B3 : sliceCheck false 5 240 80=true := (slice_join (r:=false) (j:=5) (s:=240) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=240) (n:=16) (m:=16) part240 part256) (slice_join (r:=false) (j:=5) (s:=272) (n:=16) (m:=32) part272 (slice_join (r:=false) (j:=5) (s:=288) (n:=16) (m:=16) part288 part304)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part320 : sliceCheck false 5 320 16=true := by decide +kernel
private theorem part336 : sliceCheck false 5 336 16=true := by decide +kernel
private theorem part352 : sliceCheck false 5 352 16=true := by decide +kernel
private theorem part368 : sliceCheck false 5 368 16=true := by decide +kernel
private theorem part384 : sliceCheck false 5 384 16=true := by decide +kernel
theorem chunk0R5B4 : sliceCheck false 5 320 80=true := (slice_join (r:=false) (j:=5) (s:=320) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=320) (n:=16) (m:=16) part320 part336) (slice_join (r:=false) (j:=5) (s:=352) (n:=16) (m:=32) part352 (slice_join (r:=false) (j:=5) (s:=368) (n:=16) (m:=16) part368 part384)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part400 : sliceCheck false 5 400 16=true := by decide +kernel
private theorem part416 : sliceCheck false 5 416 16=true := by decide +kernel
private theorem part432 : sliceCheck false 5 432 16=true := by decide +kernel
private theorem part448 : sliceCheck false 5 448 16=true := by decide +kernel
private theorem part464 : sliceCheck false 5 464 16=true := by decide +kernel
theorem chunk0R5B5 : sliceCheck false 5 400 80=true := (slice_join (r:=false) (j:=5) (s:=400) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=400) (n:=16) (m:=16) part400 part416) (slice_join (r:=false) (j:=5) (s:=432) (n:=16) (m:=32) part432 (slice_join (r:=false) (j:=5) (s:=448) (n:=16) (m:=16) part448 part464)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part480 : sliceCheck false 5 480 16=true := by decide +kernel
private theorem part496 : sliceCheck false 5 496 16=true := by decide +kernel
private theorem part512 : sliceCheck false 5 512 16=true := by decide +kernel
private theorem part528 : sliceCheck false 5 528 16=true := by decide +kernel
private theorem part544 : sliceCheck false 5 544 16=true := by decide +kernel
theorem chunk0R5B6 : sliceCheck false 5 480 80=true := (slice_join (r:=false) (j:=5) (s:=480) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=480) (n:=16) (m:=16) part480 part496) (slice_join (r:=false) (j:=5) (s:=512) (n:=16) (m:=32) part512 (slice_join (r:=false) (j:=5) (s:=528) (n:=16) (m:=16) part528 part544)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part560 : sliceCheck false 5 560 16=true := by decide +kernel
private theorem part576 : sliceCheck false 5 576 16=true := by decide +kernel
private theorem part592 : sliceCheck false 5 592 16=true := by decide +kernel
private theorem part608 : sliceCheck false 5 608 16=true := by decide +kernel
private theorem part624 : sliceCheck false 5 624 16=true := by decide +kernel
theorem chunk0R5B7 : sliceCheck false 5 560 80=true := (slice_join (r:=false) (j:=5) (s:=560) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=560) (n:=16) (m:=16) part560 part576) (slice_join (r:=false) (j:=5) (s:=592) (n:=16) (m:=32) part592 (slice_join (r:=false) (j:=5) (s:=608) (n:=16) (m:=16) part608 part624)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part640 : sliceCheck false 5 640 16=true := by decide +kernel
private theorem part656 : sliceCheck false 5 656 16=true := by decide +kernel
private theorem part672 : sliceCheck false 5 672 16=true := by decide +kernel
private theorem part688 : sliceCheck false 5 688 16=true := by decide +kernel
private theorem part704 : sliceCheck false 5 704 16=true := by decide +kernel
theorem chunk0R5B8 : sliceCheck false 5 640 80=true := (slice_join (r:=false) (j:=5) (s:=640) (n:=32) (m:=48) (slice_join (r:=false) (j:=5) (s:=640) (n:=16) (m:=16) part640 part656) (slice_join (r:=false) (j:=5) (s:=672) (n:=16) (m:=32) part672 (slice_join (r:=false) (j:=5) (s:=688) (n:=16) (m:=16) part688 part704)))
end F5Caps2833.Occupancy
end
