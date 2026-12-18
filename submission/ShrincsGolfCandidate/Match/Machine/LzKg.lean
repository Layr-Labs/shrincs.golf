-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-18 (Yukon, keygen stg): the keygen packed-data stage sets up in four words and falls into the generator glue, which now follows it (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
import ShrincsGolfCandidate.Match.Machine.Lz
-- Added 2026-12-16 (Yukon, packed data): the key generator's data segment is stored packed and unpacked in place at startup; base PiHiker PR 984.

/-! # The key generator's packed data segment (`LzKg`)

`kgLzNat` is the packed data segment of the key generator (373 bytes, little-endian, as one
number) and `kgLzOut` the unpacked region `[0xfffc80, 2^24)` (896 bytes), which is the data segment
the startup code was written for.  The packed segment is loaded at `0xfffe80`, offset `512` of the
region.  `kgLz_run` is the kernel evaluation of the unpacking model on it; `run` lifts it to
any image that holds the 30-word stage at `0x2a14`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Lz

/-- The packed data segment of the key generator. -/
def kgLzNat : Nat := 0xb82c47492559e74902580f77094621040002ca986620403cf126402659c001402d64000825480008257800402b0d970190224f2038310102e4924420982ae0020825050008259c0040421923dabf200096aea006402d6721402a02700140334e004022b8e0009634c00540250248964e00402c1a40014032db208022af20008e35400540258c0008251900592b403627004022ac00008bfe1005017f9540262700802c16b0013f321b204021da0049218889018026790008257422f5291e0001403230004023d0000084c940050c25a0005830752228e0018032e5204022900000823b4005972400da010825f2243524642166600133283828500040236c00007f080460222400492122000825a820102710006521197001403260004022d92c00007aa28006082180001721dd00672610282000000551043a330920320000d80340250d231c5c01482b0a2240000139000204022c2200700104210800102908200d0001240001010823dad2880201220098ec0003

/-- The unpacked region of the key generator. -/
def kgLzOut : Nat := 0x47492559e74902580f770005000400020000000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00

theorem kgLzNat_lt : kgLzNat < 2 ^ (8 * 373) := by decide +kernel

/-- The model unpacks the key generator's data segment in place. -/
theorem kgLz_run : lzRun 896 896 (kgLzNat <<< (8 * 512)) 512 0 = some kgLzOut := by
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

/-- The setup words of the unpacking stage: `a0` = the packed stream (the initial `sp`),
`a2` = the memory limit, `sp` = `a1` = the base `0xfffc80` of the region (`a2 - 896`). -/
def setupCode : List (BitVec 32) :=
  [0x00010513#32, 0x01000637#32, 0xc8060113#32, 0xc8060593#32]

/-- The unpacking stage: setup and the unpacking loop.  The loop ends on the word after it,
the generator glue at `0x2a8c`. -/
def stage : List (BitVec 32) := setupCode ++ Lz.lzLoopCode

theorem stage_length : stage.length = 30 := rfl

shrincs_block setupBlock := symRun {} setupCode 0x1000#64 4

/-- The stored (packed) data segment. -/
def data : List Byte := Lz.natBytes 373 Lz.kgLzNat

theorem data_length : data.length = 373 := Lz.natBytes_length _ _

/-- A bound on the steps of the stage: 4 setup words and the loop. -/
abbrev stageSteps : Nat := 8454

private theorem setup {im : Image} {pc : Word} (hc : CodeAt im pc setupCode)
    (s : MachineState) (hp : s.pc = pc) {d : Nat} (h2 : s.getReg .x2 = W d) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 4) ∧ u.getReg .x2 = W 0xfffc80 ∧
      u.getReg .x10 = W d ∧ u.getReg .x11 = W 0xfffc80 ∧ u.getReg .x12 = W 0x1000000 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc setupBlock (by decide) hc s hp
    (by simp [Result.obligs, setupBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval, h2]
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, setupBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

/-- The unpacking stage, for any image that holds it at `0x2a14`: from the packed data at
`0xfffe80` (the initial `sp`) to the list `target` in `[0xfffc80, 2^24)`, ending at the generator
glue `0x2a8c` with `sp` = `0xfffc80`.  `target` is any list matching the kernel-evaluated region
`Lz.kgLzOut`. -/
theorem run {im : Image} (hc : CodeAt im 0x2a14#64 stage) {target : List Byte}
    (hlen : target.length = 896) (hm : Lz.bytesMatch target Lz.kgLzOut 0 = true)
    (s : MachineState) (hpc : s.pc = 0x2a14#64) (hsp : s.getReg .x2 = W 0xfffe80)
    (hdata : DataAt data 0xfffe80 s)
    (hzero : ∀ a : Word, 0xfffc80 ≤ a.toNat → (a.toNat < 0xfffe80 ∨ 0xfffff5 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t k, k ≤ stageSteps ∧ Steps im s k k t ∧ t.pc = 0x2a8c#64 ∧ t.getReg .x2 = W 0xfffc80 ∧
      DataAt target 0xfffc80 t ∧ MemEqOutside [(0xfffc80, 0x1000000)] s t := by
  have hcSetup : CodeAt im 0x2a14#64 setupCode := CodeAt.sub hc 0 4 (by decide)
  have hcLoop : CodeAt im 0x2a24#64 Lz.lzLoopCode := CodeAt.sub hc 4 26 (by decide)
  obtain ⟨u, st1, hu_pc, hu2, hu10, hu11, hu12, hu_mem⟩ := setup hcSetup s hpc hsp
  obtain ⟨v, j, hj, st2, hv_pc, hv2, hv_data, hv_out⟩ :=
    Lz.unpack_run hcLoop (B := 0xfffc80) (n := 896) (k := 512) (c := 373) (pad := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      Lz.kgLzNat_lt Lz.kgLz_run hlen hm u hu_pc hu10 hu11 hu12
      (fun i hi => (hu_mem _).trans (hdata i hi))
      (fun a hlo _ hor => (hu_mem a).trans (hzero a hlo hor))
  refine ⟨v, 4 + j, by unfold stageSteps; omega, st1.trans st2, ?_, hv2.trans hu2, hv_data, ?_⟩
  · rw [hv_pc]; decide
  · intro a ha
    exact (hv_out a ha).trans (hu_mem a)

end ShrincsGolfCandidate.S2769.Machine.LzKg
