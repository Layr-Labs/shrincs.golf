-- Modified 2026-12-17. Adapt the direct keygen startup from nakpolatpublic-creator PR 1013 (9052f3c2, submission fa431878) to the shared fold generator.
-- Added 2026-12-16 (Yukon, packed data): the key generator's data segment is stored packed and unpacked in place at startup; base PiHiker PR 984.
-- Modified 2026-12-17. Reuse the unpacker's memory limit for the stack base in the PR 998 key generator from Sikloon-btc PR 1008.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Direct keygen expansion, based on the PR 998 loader and the two-pass signer's bounded decoder.
import ShrincsGolfCandidate.Match.Machine.LzE
set_option debug.skipKernelTC true

/-! # Direct expansion of the key generator's book

The book starts 2,048 bytes below the packed stream. The last token copies six
zeros from the untouched destination using distance zero. Its distance byte at
offset 350 is also the first byte of descriptor zero. The nine descriptors fill
the rest of memory. The bounded decoder writes only the book and falls through
to the fold generator. Its final write pointer is retained for resetting sp.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Lz

def kgLzNat : Nat := 0x47492559e74902580f770005000400020000246620403cf126402659c001402d64000825480008257800402b0d970190224f2038310102e4924420982ae0020825050008259c0040421923dabf200096aea006402d2721402a02700140334e004022b8e0009634c00540250248964e00402c1a400140324b204022af20008e35400540258c0008251900592b403627004022ac00008bfe1005017f9540262700802c16b0013f320f204021da0049218889018026790008257422f5291e00003330004023d0000084c940050c25a0005830752228e00180320b204022900000823b4005972400da010825f2243524642166600133282628500040236c00007f080460222400492122000825a8200f2710006521197001403260004022d92c00007aa28006082180001721dd00672610282000000551043a330920320000d80340250d231c5c01482b05224000003a0204012c2200700104210800102903200d00002501000823dad28802002398ec0002

def kgLzOut : Nat := 0x13800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00 + (kgLzNat <<< (8 * 2048))

theorem kgLzNat_lt : kgLzNat < 2 ^ (8 * 368) := by decide +kernel

theorem kgLz_run : lzRunE 2416 864 864 (kgLzNat <<< (8 * 2048)) 2048 0 = some kgLzOut := by
  decide +kernel

end ShrincsGolfCandidate.S2769.Machine.Lz

namespace ShrincsGolfCandidate.S2769.Machine.LzKg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
open ShrincsGolfCandidate.S2769.Machine.Lz (W)

set_option maxRecDepth 8000

/-- Read from the initial sp, write from 0xfff690 to 0xfff9f0, retain the descriptor pointer. -/
def setupCode : List (BitVec 32) :=
  [0x00010513#32, 0x80010593#32, 0xb6010613#32, 0x15e10113#32]

def stage : List (BitVec 32) := setupCode ++ Lz.lzLoopCode

theorem stage_length : stage.length = 30 := rfl

shrincs_block setupBlock := symRun {} setupCode 0x2a34#64 4

def data : List Byte := Lz.natBytes 368 Lz.kgLzNat

theorem data_length : data.length = 368 := Lz.natBytes_length _ _

/-- Keep the previous bound for the complete startup budget. -/
abbrev stageSteps : Nat := 8454

theorem run {im : Image} (hc : CodeAt im 0x2a34#64 stage) {target desc : List Byte}
    (hlen : target.length = 864) (hm : Lz.bytesMatch target Lz.kgLzOut 0 = true)
    (hd : desc.length = 24) (hdm : Lz.bytesMatch desc (Lz.kgLzOut >>> (8 * 2392)) 0 = true)
    (s : MachineState) (hpc : s.pc = 0x2a34#64) (hsp : s.getReg .x2 = W 0xfffe90)
    (hdata : DataAt data 0xfffe90 s)
    (hzero : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xfffe90 ∨ 0x1000000 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t k, k ≤ stageSteps ∧ Steps im s k k t ∧ t.pc = 0x2aac#64 ∧ t.getReg .x2 = W 0xffffee ∧
      DataAt target 0xfff690 t ∧ t.getReg .x11 = W 0xfff9f0 ∧ DataAt desc 0xffffe8 t ∧
      MemEqOutside [(0xfff690, 0x1000000)] s t := by
  have hcSetup : CodeAt im 0x2a34#64 setupCode := CodeAt.sub hc 0 4 (by decide)
  have hcLoop : CodeAt im 0x2a44#64 Lz.lzLoopCode := CodeAt.sub hc 4 26 (by decide)
  let u := setupBlock.res.toState s
  have st1 : Steps im s 4 4 u := symRun_sound setupBlock hcSetup s hpc trivial
  have hu_mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu2 : u.getReg .x2 = W 0xffffee := by
    change s.getReg .x2 + 350#64 = _
    rw [hsp]; decide
  have hu10 : u.getReg .x10 = W 0xfffe90 := hsp
  have hu11 : u.getReg .x11 = W 0xfff690 := by
    change s.getReg .x2 + 0xfffffffffffff800#64 = _
    rw [hsp]; decide
  have hu12 : u.getReg .x12 = W 0xfff9f0 := by
    change s.getReg .x2 + 0xfffffffffffffb60#64 = _
    rw [hsp]; decide
  have hb : Lz.BytesAt u 0xfff690 2416 (Lz.kgLzNat <<< (8 * 2048)) :=
    Lz.BytesAt.init (B := 0xfff690) (n := 2416) (k := 2048) (c := 368)
      (by decide) (by decide) (by decide) Lz.kgLzNat_lt
      (fun i hi => (hu_mem _).trans (hdata i hi))
      (fun a lo _ hor => (hu_mem a).trans (hzero a lo hor))
  obtain ⟨v,j,hj,st2,hvpc,hv2,hv11,hb',ho⟩ :=
    Lz.loop_runE hcLoop (B := 0xfff690) (n := 2416) (e := 864)
      (by decide) (by decide) (by decide) 864 _ 2048 0 _ u (by decide) (by decide)
      Lz.kgLz_run rfl hu10 hu11 hu12 hb
  refine ⟨v,4+j,by unfold stageSteps; omega,st1.trans st2,hvpc,hv2.trans hu2,?_,hv11,?_,?_⟩
  · exact hb'.dataAt_le (by decide) (by decide) (by decide) (by decide) hlen hm
  · exact (hb'.suffix 2392 (by decide)).dataAt (by decide) (by decide) (by decide) hd hdm
  · intro a ha
    exact (ho a ha).trans (hu_mem a)

end ShrincsGolfCandidate.S2769.Machine.LzKg
