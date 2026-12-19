-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): M7's 23-word stage moves from 0x2a34 to 0x2a14 (the keygen tree image is 8 words shorter); its words are unchanged.
-- Modified 2026-12-18 (Yukon, short keygen decoder in the fall-through stage): YBHM056's 19-word one-byte-distance decoder and packed stream (PR 1024, 4c9c375c; shared limit setup after mdvillagra fb3613be) replace the 26-word loop of the stage at 0x2a34, which keeps its four setup words and still falls through into the glue, now at 0x2a90; keygen 7,337 bytes, total 45,001 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline): the unpacking stage now sits at 0x2a34 and falls through into the glue; the glue runs the table generator body inline and resets sp itself (no jal/ret); keygen 7,365 bytes, total 47,901 bytes.
-- Modified 2026-12-18 (Yukon, keygen setup): the unpacking stage derives a1 and sp from a2 = 2^24; four setup words, keygen 7,377 bytes, total 47,913 bytes.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
import ShrincsGolfCandidate.Match.Machine.KgShort
-- Added 2026-12-16 (Yukon, packed data): the key generator's data segment is stored packed and unpacked in place at startup; base PiHiker PR 984.

/-! # The key generator's packed data segment (`LzKg`)

`kgLzNat` is the packed data segment of the key generator (373 bytes, little-endian, as one
number) and `kgLzOut` the unpacked region `[0xfffc80, 2^24)` (896 bytes), which is the data segment
the startup code was written for.  The packed segment is loaded at `0xfffe80`, offset `512` of the
region.  `kgLz_run` is the kernel evaluation of the unpacking model on it; `run` lifts it to
any image that holds the 23-word stage at `0x2a34`.
-/
-- Merge M8: with RKursatV's keygen cuts (PR 1029) the stage is at 0x2a14 and the glue at 0x2a70.

namespace ShrincsGolfCandidate.S2769.Machine.Lz

/-- The packed data segment of the key generator. -/
def kgLzNat : Nat := 0xb82c47492559e74902580f7700050004000200000000136624403cf126402659c001402d64000825480008257800402b0d97c000034f2238310000dad2a000982ae00a0825050008259c0040421923dabf200096aea006402d2721402a02700140334e004022b8e0009634c00540250d0008254e00402c1a400140324b204022af20008e35400540258c0008251900592b403627004022ac00008bfe048422010040292700802c16b0010032200032028e2149218889018026790000257422f5291e00003330004023d0000084c940050c25a0005830752228e00100320b204022900000823b4005972400da010025f2243524642166600133280028500040236c00007f080460222400000222040025a820002710000001197005003260004022d92c00007aa28000000080000005dd0e672600282000000551043a337000320000d80540250d231c5c01482b00224000003a0204012c2200700000000805102900000d02002501000023dad28802002398ec0002

/-- The unpacked region of the key generator. -/
def kgLzOut : Nat := 0x47492559e74902580f770005000400020000000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00

theorem kgLzNat_lt : kgLzNat < 2 ^ (8 * 373) := by decide +kernel

/-- The model unpacks the key generator's data segment in place. -/
theorem kgLz_run : shortRun 896 896 (kgLzNat <<< (8 * 512)) 512 0 = some kgLzOut := by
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
`a2` = the memory limit, `a1` = `sp` = the base `0xfffc80` of the region (`a2 - 896`). -/
def setupCode : List (BitVec 32) :=
  [0x00010513#32, 0x01000637#32, 0xc8060593#32, 0x00058113#32]

/-- The unpacking stage: setup and the one-byte-distance decoder, which falls through into the
keygen glue at `0x2a90`. -/
-- Merge M8: the glue is at 0x2a70.
def stage : List (BitVec 32) := setupCode ++ Lz.shortCode

theorem stage_length : stage.length = 23 := rfl

shrincs_block setupBlock := symRun {} setupCode 0x1000#64 4

/-- The stored (packed) data segment. -/
def data : List Byte := Lz.natBytes 373 Lz.kgLzNat

theorem data_length : data.length = 373 := Lz.natBytes_length _ _

/-- Steps of the stage: 4 setup words, the loop, the final jump (a bound). -/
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

/-- The unpacking stage, for any image that holds it at `0x2ae0`: from the packed data at
`0xfffe80` (the initial `sp`) to the list `target` in `[0xfffc80, 2^24)`, ending at the old entry
target `0x2a34` with `sp` = `0xfffc80`.  `target` is any list matching the kernel-evaluated region
`Lz.kgLzOut`. -/
-- Merge M8: the stage is at 0x2a14 and ends at the glue, 0x2a70.
theorem run {im : Image} (hc : CodeAt im 0x2974#64 stage) {target : List Byte}
    (hlen : target.length = 896) (hm : Lz.bytesMatch target Lz.kgLzOut 0 = true)
    (s : MachineState) (hpc : s.pc = 0x2974#64) (hsp : s.getReg .x2 = W 0xfffe80)
    (hdata : DataAt data 0xfffe80 s)
    (hzero : ∀ a : Word, 0xfffc80 ≤ a.toNat → (a.toNat < 0xfffe80 ∨ 0xfffff5 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t k, k ≤ stageSteps ∧ Steps im s k k t ∧ t.pc = 0x29d0#64 ∧ t.getReg .x2 = W 0xfffc80 ∧
      DataAt target 0xfffc80 t ∧ MemEqOutside [(0xfffc80, 0x1000000)] s t := by
  have hcSetup : CodeAt im 0x2974#64 setupCode := CodeAt.sub hc 0 4 (by decide)
  have hcLoop : CodeAt im 0x2984#64 Lz.shortCode := CodeAt.sub hc 4 19 (by decide)
  obtain ⟨u, st1, hu_pc, hu2, hu10, hu11, hu12, hu_mem⟩ := setup hcSetup s hpc hsp
  obtain ⟨v, j, hj, st2, hv_pc, hv2, hv_data, hv_out⟩ :=
    Lz.short_unpack_run hcLoop (B := 0xfffc80) (n := 896) (k := 512) (c := 373) (pad := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      Lz.kgLzNat_lt Lz.kgLz_run hlen hm u hu_pc hu10 hu11 hu12
      (fun i hi => (hu_mem _).trans (hdata i hi))
      (fun a hlo _ hor => (hu_mem a).trans (hzero a hlo hor))
  refine ⟨v, 4 + j, by unfold stageSteps; omega, st1.trans st2, ?_, hv2.trans hu2, hv_data, ?_⟩
  · rw [hv_pc]; decide
  · intro a ha
    exact (hv_out a ha).trans (hu_mem a)

end ShrincsGolfCandidate.S2769.Machine.LzKg
