-- Concrete LZ0 op streams for Keygen (`kg_extra`), Sign (`pre`), and Sign (`rest`).
import ShrincsGolfCandidate.Match.Machine.Lz0

namespace ShrincsGolfCandidate.S2769.Machine.Lz0Data

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Survive Lz0

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def kgOps : List LzOp := [
  .zero 1, .lit [0xec#8,0x98#8], .zero 5, .lit [0x88#8,0xd2#8,0xda#8], .zero 5, .lit [0x01#8], .zero 7,
  .lit [0x0d#8], .zero 2, .m1 11 16, .lit [0x08#8], .zero 3, .lit [0x70#8], .zero 1, .m1 4 44,
  .lit [0x04#8,0x02#8], .zero 28, .lit [0x40#8], .zero 4, .m1 13 72, .lit [0x5c#8,0x1c#8], .m1 5 85,
  .m1 7 64, .lit [0xd8#8], .zero 2, .lit [0x32#8], .m1 2 73, .zero 20, .lit [0x40#8,0x51#8,0x05#8], .zero 2,
  .lit [0x20#8], .zero 10, .m1 8 103, .lit [0xdd#8], .m1 3 23, .lit [0x80#8], .zero 3,
  .lit [0x80#8,0xa2#8,0x7a#8], .zero 2, .lit [0x2c#8,0xd9#8], .m1 4 64, .lit [0x60#8], .zero 20,
  .lit [0x70#8,0x19#8], .m1 3 186, .lit [0x10#8], .zero 9, .m1 2 168, .zero 7, .lit [0x22#8], .m1 3 176,
  .lit [0x24#8], .zero 3, .lit [0x40#8,0x08#8,0x7f#8], .zero 2, .lit [0x6c#8], .m1 5 64, .lit [0x50#8],
  .zero 10, .m1 10 51, .lit [0x60#8,0x66#8], .m1 3 104, .m1 6 53, .m1 6 242, .zero 7, .lit [0xda#8],
  .zero 1, .m1 6 151, .lit [0x40#8,0x3b#8,0x82#8], .zero 2, .lit [0x90#8], .m1 4 128, .m1 2 229, .zero 20,
  .lit [0xe0#8,0x28#8], .m1 4 117, .m1 18 88, .lit [0xa0#8], .m1 7 100, .lit [0x40#8,0xc9#8,0x84#8],
  .zero 2, .lit [0xd0#8], .m1 5 192, .lit [0x30#8], .zero 21, .lit [0x1e#8], .m1 11 245, .m1 4 116, .zero 7,
  .lit [0x79#8], .m1 8 128, .lit [0x89#8,0x88#8], .zero 2, .lit [0x10#8,0xda#8], .m1 3 192, .m1 2 143,
  .zero 20, .lit [0xb0#8,0x16#8], .m1 14 128, .lit [0x27#8], .m1 8 64, .m2 7 468,
  .lit [0x10#8,0xfe#8,0x8b#8], .zero 2, .lit [0xac#8], .m1 4 64, .lit [0x27#8], .m1 24 64, .m1 13 89,
  .lit [0x19#8], .zero 7, .lit [0x8c#8], .m1 7 64, .lit [0x40#8,0x35#8,0x8e#8,0x00#8,0x20#8,0xaf#8],
  .m1 4 128, .m1 2 219, .zero 20, .lit [0x40#8,0x1a#8], .m1 14 64, .lit [0x4e#8], .zero 7, .lit [0x0d#8],
  .m1 7 128, .lit [0xc0#8,0x34#8,0x96#8,0x00#8,0xe0#8,0xb8#8], .m1 4 192, .lit [0x4e#8], .m1 21 64,
  .lit [0x70#8,0x02#8], .m1 12 128, .m1 3 231, .m1 15 64, .lit [0xa0#8,0xae#8,0x96#8,0x00#8,0x20#8,0xbf#8],
  .m1 4 192, .zero 2, .m1 36 64, .lit [0x9c#8], .zero 7, .lit [0x05#8], .zero 7,
  .lit [0xe0#8,0x2a#8,0x98#8], .m1 2 68, .m2 4 740, .lit [0x31#8,0x38#8,0x01#8], .zero 4,
  .lit [0xc0#8,0x97#8,0x0d#8], .zero 13, .lit [0x78#8], .zero 7, .lit [0x48#8], .zero 7, .lit [0x64#8],
  .m1 15 64, .lit [0xc0#8,0x59#8], .m1 8 64, .m1 8 241, .m1 30 64, .m1 2 102, .zero 6]

def preOps : List LzOp := [
  .lit [0x20#8,0x33#8,0xad#8], .zero 5, .lit [0x88#8,0x57#8,0xb1#8], .zero 5, .lit [0x54#8,0xc9#8,0x14#8],
  .zero 5, .lit [0x0a#8], .zero 2, .m1 9 16, .lit [0x48#8], .zero 5, .lit [0x70#8], .zero 1, .m1 4 44,
  .lit [0x04#8,0x02#8], .zero 14, .lit [0x10#8], .zero 11, .lit [0x80#8,0x04#8], .zero 10, .lit [0x01#8],
  .zero 7, .lit [0xdf#8,0x26#8], .zero 3, .lit [0x02#8], .m1 6 64, .lit [0xa0#8,0x37#8,0xad#8], .m1 3 12,
  .m1 2 73, .zero 20, .lit [0xd0#8,0x49#8,0x07#8], .zero 2, .lit [0x40#8], .zero 10, .m1 8 103,
  .lit [0x3a#8,0x09#8], .m1 6 77, .lit [0xa0#8,0x93#8,0x7e#8,0x00#8,0xa0#8,0xb7#8], .m1 5 64, .lit [0x60#8],
  .zero 20, .lit [0xe0#8,0xba#8], .m1 2 114, .m1 2 161, .zero 10, .m1 8 139, .lit [0x56#8,0x03#8],
  .m1 3 152, .zero 3, .lit [0x20#8,0x7f#8,0x85#8], .m1 3 128, .lit [0xae#8], .m1 4 140, .lit [0x50#8],
  .zero 20, .lit [0x20#8,0xa0#8], .m1 14 205, .lit [0x08#8], .zero 7, .lit [0x83#8,0x01#8], .m1 6 151,
  .lit [0x20#8,0x80#8,0x8a#8], .m1 3 128, .m1 4 64, .m1 2 166, .zero 20, .lit [0x90#8,0x48#8], .m1 11 53,
  .m1 11 75, .lit [0xc9#8], .zero 1, .m1 6 151, .lit [0x20#8,0x09#8,0x8f#8], .m1 3 128, .lit [0xaf#8],
  .m1 4 217, .lit [0x30#8], .zero 20, .lit [0xb0#8,0x25#8], .m1 4 181, .zero 8, .m1 10 203, .lit [0x73#8],
  .m1 7 151, .lit [0x20#8,0xbf#8,0x93#8], .m1 3 128, .m1 4 64, .m1 2 230, .zero 20, .lit [0x90#8,0x15#8],
  .zero 1, .m1 3 220, .zero 9, .m1 9 165, .lit [0x48#8], .m1 8 64, .lit [0x23#8,0x99#8], .m1 3 128,
  .lit [0xb0#8], .m1 3 192, .m1 2 230, .zero 20, .lit [0x80#8,0x0d#8], .m1 4 64, .m1 11 16, .zero 7,
  .lit [0x3f#8], .m2 7 460, .lit [0x20#8,0xe3#8,0x9f#8], .m1 3 192, .lit [0xb1#8], .m1 3 192, .zero 22,
  .lit [0xd0#8,0x0b#8], .zero 1, .m1 11 153, .m1 4 53, .m2 14 328,
  .lit [0x20#8,0xb3#8,0xab#8,0x00#8,0xa0#8,0x57#8,0xb1#8], .m2 10 537, .lit [0x40#8,0x0d#8], .zero 13,
  .lit [0xc0#8], .m1 8 176, .zero 5, .m1 10 204, .lit [0x60#8,0xef#8,0xb0#8], .zero 5,
  .lit [0xe8#8,0x1d#8,0xb6#8], .zero 5, .lit [0x34#8,0x75#8,0x0f#8], .zero 5, .lit [0x0e#8], .zero 2,
  .m1 9 16, .lit [0x5a#8], .zero 5, .lit [0x70#8], .m1 4 44, .m2 29 672, .lit [0xa0#8,0x05#8], .zero 8,
  .m1 10 135, .lit [0x7f#8,0x25#8], .m2 9 672, .zero 2, .lit [0xf5#8], .m1 3 108, .lit [0x12#8], .m1 2 251,
  .zero 20, .lit [0xd0#8,0x07#8], .m2 22 672, .lit [0x0f#8], .m2 8 672, .lit [0x0f#8,0x7e#8], .zero 2,
  .lit [0x75#8,0xb1#8], .m1 3 64, .m2 23 736, .lit [0xb2#8], .m2 22 672, .lit [0x4d#8], .m2 7 672,
  .lit [0xe0#8,0xda#8,0x84#8], .m1 3 128, .m1 4 64, .m2 22 736, .lit [0x70#8,0x9e#8], .m2 20 672, .m1 3 60,
  .m1 3 201, .lit [0x36#8], .zero 3, .lit [0x60#8,0xce#8,0x89#8], .zero 2, .lit [0x75#8,0xb2#8], .m1 3 192,
  .m2 14 736, .lit [0x34#8], .zero 1, .m2 10 521, .lit [0xc0#8,0x06#8], .zero 7, .m1 11 75, .lit [0xb8#8],
  .zero 1, .m1 6 151, .lit [0x60#8,0x4e#8,0x8e#8], .zero 2, .lit [0xe1#8], .m1 4 64, .m2 22 736,
  .lit [0x80#8,0x22#8], .m2 22 672, .lit [0x6e#8], .m1 7 151, .lit [0x60#8,0x9e#8,0x92#8], .zero 2,
  .lit [0x61#8,0xb3#8], .m1 3 192, .m2 22 736, .lit [0xa0#8,0x14#8], .m2 22 672, .lit [0x46#8], .m1 8 128,
  .lit [0xc6#8,0x97#8], .m1 3 128, .m1 4 64, .m2 22 736, .lit [0x20#8,0x0d#8], .m1 14 128, .lit [0x78#8],
  .m1 8 64, .m2 7 1132, .lit [0x60#8,0xed#8,0x9d#8], .zero 2, .lit [0xc1#8,0xb5#8], .zero 2,
  .lit [0x12#8,0x78#8], .m1 23 64, .m1 4 232, .m2 18 992, .lit [0x51#8], .m1 8 64, .lit [0x56#8,0x9e#8],
  .zero 2, .lit [0xc2#8], .m1 4 64, .m2 22 800, .lit [0x30#8,0x0f#8], .m1 14 64, .lit [0xf0#8], .zero 7,
  .lit [0x09#8], .m1 8 128, .lit [0x93#8,0xac#8], .zero 2, .lit [0xe0#8], .m1 4 128, .lit [0xf0#8],
  .m1 21 64, .lit [0xb0#8], .m2 14 1183, .m1 2 101, .m1 16 64, .lit [0xae#8], .m1 3 64, .lit [0xe2#8],
  .m1 4 192, .zero 2, .m1 36 64, .lit [0xe0#8,0x01#8], .zero 6, .lit [0x03#8], .zero 7,
  .lit [0x60#8,0xd8#8,0xaf#8], .zero 2, .lit [0x1e#8,0xb6#8], .zero 2, .lit [0x11#8,0xc0#8], .m1 6 19,
  .lit [0x4e#8,0x0e#8], .zero 13, .lit [0x48#8], .m1 13 8, .m1 4 204, .m1 15 64, .lit [0xe1#8], .m1 8 64,
  .m2 9 928, .m1 29 64, .m1 2 102, .zero 6, .lit [0xc0#8,0x9b#8,0xad#8], .zero 5,
  .lit [0xa8#8,0xb8#8,0xb1#8], .zero 5, .lit [0xda#8,0xe2#8,0x13#8], .m2 8 1600, .m1 8 16, .m2 7 1393,
  .lit [0x70#8], .m1 3 44, .m2 19 1600, .zero 12, .m2 19 928, .lit [0x14#8,0x28#8], .m2 10 1600,
  .lit [0xc0#8,0xa0#8], .m1 3 108, .lit [0x22#8], .m2 22 1600, .lit [0xc0#8,0x83#8], .m2 22 1600,
  .lit [0x5d#8], .m2 7 1600, .lit [0x80#8,0x07#8,0x7f#8,0x00#8,0xc0#8,0x20#8,0xae#8], .m1 3 64, .m2 23 864,
  .lit [0xc1#8], .m2 22 1600, .lit [0x5b#8], .m2 7 1600, .lit [0x40#8,0x0d#8,0x86#8], .m1 3 128, .m1 4 64,
  .m2 22 1600, .lit [0x10#8,0xa1#8], .m2 22 1600, .lit [0x84#8], .m1 3 201, .lit [0x3c#8], .zero 3,
  .lit [0xc0#8,0x15#8,0x8b#8], .m1 3 128, .lit [0xaf#8], .m1 3 192, .m1 11 166, .m1 11 51,
  .lit [0xc0#8,0x48#8], .m1 4 164, .m1 18 24, .lit [0xc3#8], .zero 1, .m1 6 151,
  .lit [0xc0#8,0xa1#8,0x8f#8,0x00#8,0xc0#8,0x98#8], .m1 4 64, .m2 22 1600, .lit [0x90#8,0x24#8],
  .m2 22 1600, .lit [0x72#8], .m1 7 151, .lit [0xc0#8,0x33#8,0x94#8,0x00#8,0xc0#8,0x18#8,0xb0#8], .m1 3 192,
  .m2 22 1600, .lit [0x60#8], .m2 31 1600, .lit [0xc0#8,0x8b#8,0x99#8], .m1 3 128, .m1 4 64, .m2 54 1600,
  .lit [0xc0#8,0x4b#8,0xa0#8], .m1 3 192, .lit [0xb1#8], .m1 3 192, .m2 54 1600,
  .lit [0xc0#8,0x1b#8,0xac#8], .m1 2 196, .m2 4 612, .lit [0x21#8], .m2 40 1600, .zero 7,
  .lit [0xec#8,0x98#8], .zero 5, .lit [0x88#8,0xd2#8,0xda#8], .m2 13 2200, .lit [0x0d#8], .m1 8 103,
  .m1 9 102, .lit [0x70#8], .m1 4 44, .m2 3 2272, .zero 18, .m2 15 1878, .m1 13 72, .lit [0x5c#8,0x1c#8],
  .m1 5 225, .m1 7 64, .lit [0xd8#8], .zero 2, .lit [0x32#8], .m2 22 2272, .lit [0x40#8,0x51#8,0x05#8],
  .m1 5 225, .m1 16 159, .lit [0xdd#8,0x05#8], .m2 6 2208, .lit [0x80#8,0xa2#8,0x7a#8], .zero 2,
  .lit [0x2c#8,0xd9#8], .m1 3 64, .m2 23 1536, .lit [0x19#8], .m1 3 186, .lit [0x10#8], .m2 18 2272,
  .lit [0x22#8], .m1 3 232, .lit [0x24#8], .zero 3, .lit [0x40#8,0x08#8,0x7f#8], .zero 2, .lit [0x6c#8],
  .m1 4 64, .m2 12 2272, .m1 10 51, .lit [0x60#8,0x66#8], .m2 4 2464, .m2 18 2272, .lit [0xda#8], .zero 1,
  .m1 6 151, .lit [0x40#8,0x3b#8,0x82#8], .zero 2, .lit [0x90#8], .m1 4 128, .m2 22 2272,
  .lit [0xe0#8,0x28#8], .m1 4 117, .m1 18 88, .m2 8 2359, .lit [0x40#8,0xc9#8,0x84#8], .zero 2,
  .lit [0xd0#8], .m1 5 192, .lit [0x30#8], .zero 21, .lit [0x1e#8], .m1 4 245, .m2 18 2272, .lit [0x79#8],
  .m1 8 128, .lit [0x89#8,0x88#8], .zero 2, .lit [0x10#8,0xda#8], .m1 3 192, .m2 22 2272,
  .lit [0xb0#8,0x16#8], .m1 14 128, .lit [0x27#8], .m1 8 64, .m2 7 2668, .lit [0x10#8,0xfe#8,0x8b#8],
  .zero 2, .lit [0xac#8], .m1 4 64, .lit [0x27#8], .m1 24 64, .m1 13 89, .lit [0x19#8], .zero 7,
  .lit [0x8c#8], .m1 7 64, .lit [0x40#8,0x35#8,0x8e#8,0x00#8,0x20#8,0xaf#8], .m1 4 128, .m2 22 2336,
  .lit [0x40#8,0x1a#8], .m1 14 64, .lit [0x4e#8], .zero 7, .lit [0x0d#8], .m2 8 736,
  .lit [0x34#8,0x96#8,0x00#8,0xe0#8,0xb8#8], .m1 4 192, .lit [0x4e#8], .m1 21 64, .lit [0x70#8,0x02#8],
  .m1 12 128, .m1 3 231, .m1 15 64, .lit [0xa0#8,0xae#8,0x96#8], .m2 3 2532, .m1 4 192, .zero 2, .m1 36 64,
  .lit [0x9c#8], .m2 15 1331, .lit [0xe0#8,0x2a#8,0x98#8], .m1 2 68, .m2 4 740, .lit [0x31#8,0x38#8,0x01#8],
  .zero 4, .lit [0xc0#8,0x97#8,0x0d#8], .zero 13, .lit [0x78#8], .m2 15 2400, .lit [0x64#8], .m1 15 64,
  .lit [0xc0#8,0x59#8], .m1 8 64, .m1 8 241, .m1 30 64, .m1 2 102, .zero 6, .lit [0x1f#8,0x3d#8,0x11#8],
  .zero 5, .lit [0x50#8], .m1 10 234, .zero 7, .lit [0x9e#8], .zero 7, .m1 14 169, .lit [0x10#8],
  .m2 15 3104, .lit [0x57#8,0x25#8], .zero 6, .lit [0x1c#8,0x02#8], .m1 15 64, .lit [0x05#8,0x9e#8],
  .m1 7 88, .lit [0x07#8], .zero 5, .lit [0x80#8,0x43#8], .m1 7 200, .m1 7 120, .m1 8 47,
  .lit [0x48#8,0x09#8], .m1 7 175, .m1 7 144, .lit [0xa0#8,0x00#8,0x7e#8], .zero 6, .lit [0x8c#8],
  .m1 6 128, .lit [0x80#8,0xbd#8], .m1 7 169, .lit [0x28#8], .m1 8 121, .m2 14 3104, .lit [0xbc#8,0x03#8],
  .zero 6, .lit [0xd8#8], .zero 7, .lit [0xa0#8,0xf6#8,0x84#8], .zero 6, .lit [0x2c#8,0x9f#8], .zero 5,
  .lit [0x40#8,0xb3#8], .zero 7, .lit [0x1b#8], .m1 7 96, .m2 15 3104, .lit [0x0b#8,0x02#8], .m1 14 208,
  .lit [0xa0#8,0x90#8,0x8a#8], .m1 7 97, .m1 6 42, .lit [0x10#8,0x62#8], .m2 8 3024, .m2 22 3384,
  .lit [0x17#8], .zero 1, .m1 15 64, .lit [0xb1#8,0x90#8], .zero 6, .lit [0x06#8], .m1 6 106,
  .lit [0x50#8,0x04#8], .m1 16 64, .m1 14 80, .lit [0x05#8], .m1 16 64, .lit [0x3b#8,0x91#8], .zero 6,
  .lit [0x0a#8], .m1 6 170, .lit [0xf0#8], .m1 8 48, .m2 23 1226, .lit [0x03#8], .zero 15,
  .lit [0xa0#8,0x77#8], .m1 7 64, .lit [0x12#8], .m1 6 234, .lit [0x48#8], .zero 13, .m2 17 3104,
  .m2 65 512, .m2 65 512, .m2 65 512, .zero 6, .lit [0x20#8], .m2 26 512, .m1 10 49, .m2 19 2624,
  .lit [0xd0#8], .zero 7, .lit [0xd8#8], .m2 16 512, .lit [0x4c#8,0x9f#8], .zero 6, .lit [0x27#8],
  .m2 15 576, .m2 15 3896, .lit [0x18#8,0x01#8], .m2 15 576, .zero 1, .lit [0x8d#8], .zero 6, .lit [0xfc#8],
  .m1 6 42, .lit [0x80#8,0x34#8], .m2 28 512, .m2 4 2479, .m2 16 640, .lit [0x93#8], .zero 7, .lit [0xa1#8],
  .zero 5, .lit [0x30#8,0x03#8], .m2 23 512, .m2 24 576, .lit [0x5c#8,0x94#8], .zero 6,
  .lit [0x08#8,0xa1#8], .m2 24 576, .m1 6 152, .m2 24 576, .lit [0xd4#8,0x94#8], .m1 7 217, .m1 6 128,
  .lit [0x48#8], .zero 24, .m2 63 1088, .m2 65 1088, .zero 7, .m2 65 1088, .m2 65 576, .m1 7 64, .m2 25 576,
  .m1 8 64, .m2 22 4472, .lit [0x73#8], .zero 7, .lit [0xd8#8], .m2 16 576, .lit [0x8c#8,0x9f#8],
  .m2 7 4120, .m2 15 1216, .m1 15 112, .lit [0xe3#8], .m2 16 1152, .lit [0xb2#8,0x8f#8], .zero 6,
  .lit [0xec#8,0xa2#8], .zero 5, .lit [0x90#8,0x2a#8], .m2 23 1088, .m1 8 136, .m1 16 64,
  .lit [0x56#8,0x9a#8], .zero 6, .lit [0xf4#8,0xa2#8], .zero 6, .lit [0x03#8], .m2 23 576, .m1 8 215,
  .m1 16 128, .lit [0xd6#8,0x9b#8], .zero 6, .lit [0x04#8,0xa3#8], .m2 7 4120, .m1 16 128, .m1 8 177,
  .m2 23 1216, .lit [0x96#8,0x9c#8], .zero 6, .lit [0x24#8,0xa3#8], .m2 30 640, .lit [0x02#8], .m2 9 4832,
  .m2 8 4184, .m2 8 3264, .m2 13 1752]

def restOps : List LzOp := [
  .zero 4, .lit [0x60#8,0x03#8], .zero 10, .lit [0xdf#8,0x2b#8,0x04#8], .zero 13,
  .lit [0x61#8,0x37#8,0xcc#8,0x13#8], .zero 12, .lit [0xad#8,0xa4#8,0xf5#8,0x03#8], .m1 28 16,
  .lit [0xe5#8,0x14#8,0xfd#8,0x62#8], .zero 12, .lit [0x99#8,0x22#8,0x33#8,0x02#8], .m1 28 80,
  .lit [0x3f#8,0x5e#8,0xe8#8,0x6a#8], .m1 16 64, .m1 16 128, .m1 53 16, .m1 65 64, .m1 65 128, .m1 65 192,
  .m1 65 240, .m1 65 240, .m1 65 240, .m1 65 240, .lit [0x5c#8,0xe0#8,0x0f#8,0x05#8], .zero 13,
  .lit [0xbd#8,0x3a#8,0x08#8], .zero 12, .lit [0x09#8], .zero 8, .lit [0x02#8], .zero 14, .lit [0x15#8],
  .zero 7, .lit [0x36#8], .zero 7, .lit [0xbb#8,0x01#8], .zero 6, .lit [0xe0#8,0xb7#8], .zero 6,
  .lit [0x01#8], .zero 7, .lit [0xa0#8,0xf9#8,0xad#8,0x5c#8], .m1 4 27,
  .lit [0x3d#8,0x9c#8,0x66#8,0x0d#8,0x98#8,0xcf#8,0xa7#8,0x05#8,0x26#8,0x08#8,0xdf#8,0x1b#8,0xf4#8,0xbb#8],
  .zero 2, .lit [0x96#8,0x9a#8,0xbe#8,0x1a#8,0x52#8,0x48#8,0x57#8,0xae#8,0x90#8,0xc1#8,0xff#8], .m1 13 96,
  .lit [0xe0#8,0x25#8], .zero 6, .lit [0x88#8], .m1 3 24, .lit [0xb0#8,0xb3#8,0xff#8,0x35#8,0x0a#8],
  .zero 7, .lit [0xe0#8,0x03#8], .m1 14 144, .lit [0x16#8], .zero 7, .lit [0x2b#8], .zero 7, .lit [0x8e#8],
  .m1 7 128, .lit [0xb7#8,0xdd#8], .m1 14 175, .lit [0x35#8,0x4c#8,0x6f#8,0xa4#8], .m1 4 155,
  .lit [0x07#8,0x40#8,0x0e#8,0xfd#8,0xf7#8,0xac#8,0x4b#8,0xb9#8,0x44#8,0xe6#8,0x11#8,0x1d#8,0xe0#8,0x9b#8],
  .zero 2,
  .lit [0xf4#8,0xde#8,0x9f#8,0xb3#8,0xd8#8,0x18#8,0x38#8,0xd2#8,0xb8#8,0x81#8,0xff#8,0x00#8,0x10#8,0x13#8],
  .zero 2, .lit [0xc0#8], .m1 7 96, .lit [0x80#8,0x28#8], .zero 6, .lit [0x20#8,0x7b#8], .m1 3 128,
  .lit [0x6e#8,0xff#8,0x2a#8], .m2 16 256, .lit [0x13#8], .m2 30 256, .m2 65 256, .lit [0x40#8,0x2b#8],
  .m2 14 256, .m1 8 240, .lit [0x9c#8], .m1 7 224, .lit [0x1c#8], .m2 31 256, .lit [0x63#8,0xd7#8],
  .zero 14, .lit [0x79#8,0x50#8,0x6f#8,0x98#8], .m1 4 155,
  .lit [0x91#8,0xf4#8,0x5d#8,0x82#8,0x89#8,0x01#8,0x4d#8,0xbb#8,0x4f#8,0x30#8,0x84#8,0x60#8,0x74#8,0xa0#8],
  .zero 2, .lit [0x6c#8,0xc0#8,0x56#8,0xc4#8,0x6b#8,0x42#8,0x38#8,0xcc#8], .m1 3 228, .zero 5,
  .lit [0x38#8], .m1 8 192, .lit [0x2d#8], .m2 14 256, .lit [0x8d#8,0x39#8,0xf9#8,0xff#8,0x3f#8], .zero 3,
  .lit [0x83#8,0xee#8,0xa9#8,0xcb#8,0xa2#8,0xf5#8,0x7f#8,0x00#8,0x6f#8,0x7c#8,0x14#8], .zero 5,
  .lit [0x01#8,0xfa#8,0x0e#8,0xec#8,0x0e#8,0xfa#8], .zero 2, .lit [0x15#8,0x06#8], .m1 6 249,
  .lit [0x65#8,0x0e#8,0xc3#8,0x32#8,0x03#8], .zero 3, .lit [0x85#8,0xb2#8], .m1 6 250,
  .lit [0x15#8,0x88#8,0x17#8,0xb1#8,0xd0#8,0xc8#8,0xff#8,0xff#8], .zero 8, .zero 64, .zero 64,
  .lit [0x04#8,0x06#8,0x08#8,0x08#8,0x04#8], .zero 2, .lit [0x01#8,0x06#8,0x06#8,0x07#8,0x05#8], .m1 3 8,
  .lit [0x05#8,0x08#8,0x08#8,0x06#8], .zero 1, .m1 3 176, .lit [0x09#8], .m1 7 8, .lit [0x0c#8], .m1 7 16,
  .lit [0x0f#8], .m1 7 24, .lit [0x12#8], .m1 5 32, .m1 3 223, .m1 7 40, .lit [0x18#8], .m1 7 48,
  .lit [0x1b#8], .m1 7 56, .lit [0x1e#8], .m1 7 64, .lit [0x21#8], .m1 7 72, .lit [0x24#8], .m1 7 80,
  .lit [0x27#8], .m1 7 88, .lit [0x2a#8,0x09#8,0x0c#8,0x11#8], .m1 4 96, .lit [0x2d#8], .zero 16, .zero 64,
  .zero 64, .zero 64, .zero 64, .zero 64, .zero 64, .zero 64, .zero 64, .zero 64]

def kgBytes : List Byte := encOps kgOps ++ List.replicate 12 0#8
def preBytes : List Byte := encOps preOps ++ List.replicate 7 0#8
def restBytes : List Byte := List.replicate 6 0#8 ++ encOps restOps

theorem kg_meta :
    kgOps ≠ [] ∧ opsSafe 0xfffe90 0xfff690 0 kgOps = true ∧
    (encOps kgOps).length = 324 ∧ (evalOps [] kgOps).length = 864 ∧
    opsCost kgOps = 6238 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  rw [evalOps_length]; decide +kernel

theorem kgBytes_len : kgBytes.length = 336 := by
  rw [kgBytes, List.length_append, List.length_replicate, kg_meta.2.2.1]

theorem pre_meta :
    preOps ≠ [] ∧ opsSafe 0xfff6a0 0xff2970 0 preOps = true ∧
    (encOps preOps).length = 1529 ∧ (evalOps [] preOps).length = 4896 ∧
    opsCost preOps = 35773 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  rw [evalOps_length]; decide +kernel

theorem preBytes_len : preBytes.length = 1536 := by
  rw [preBytes, List.length_append, List.length_replicate, pre_meta.2.2.1]

theorem rest_meta :
    restOps ≠ [] ∧ opsSafe 0xfffe46 0xfff7b0 0 restOps = true ∧
    (encOps restOps).length = 442 ∧ (evalOps [] restOps).length = 2128 ∧
    opsCost restOps = 12599 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  rw [evalOps_length]; decide +kernel

theorem restBytes_len : restBytes.length = 448 := by
  rw [restBytes, List.length_append, List.length_replicate, rest_meta.2.2.1]

theorem rest_eq : evalOps [] restOps = (dataSections.drop 16).flatMap Prod.snd := by
  rw [← evalOpsRev_eq restOps 0xfffe46 0xfff7b0 [] rest_meta.2.1]
  decide +kernel

end ShrincsGolfCandidate.S2769.Machine.Lz0Data
