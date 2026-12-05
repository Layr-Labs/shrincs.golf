import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,892 B` `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`)

`unpackSig_spec`: verify's `unpack_sig` (`106` insns at `VR_PC_unpack_sig`) keeps `ra` in `s4`, never touches the
stack and runs one fixed path. It copies `SMALL` (`37` `SIG` words + zero limb `37`) into the `38` limbs, peels the
`4` counters (`divmod_limbs` by `htMaxCtr l` read from `HT_PARAMS`, stored at `CTRS[1 + l]`), peels the carried-`sq`
chunk (`8,940,100 = 46² · 65²`; digit `l` at `0x48ff - l`, just below `HIDIG`), peels `3` chunks of `141⁴` and `41`
of `67⁴` (`176` non-carried hi digits into `HIDIG`), ORs the final quotient into the fail flag `s5`, and walks the
`181` wire nodes into `NARR` with one merge for every kind (`NarrSigAtVer`: full `NarrAt` on non-carried slots,
`(lo0, lo1_part, sq)` on carried `auth[l][0]` slots `144, 153, 162, 172`, `94b` `R` at slot `12`). It returns
`a0 = (s5 ≠ 0)`: `a0 = 1` iff `decodeSig sig = none`. Every path costs exactly `29,206` steps / `41,716` cycles.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### Code slices and symbolic blocks -/

def usLit : List (BitVec 32) := [0x00008a13#32, 0x05000293#32, 0x00005337#32, 0x09430393#32, 0x0002ee03#32, 0x81c32023#32, 0x00428293#32, 0x00430313#32, 0xfe7318e3#32, 0x80032023#32, 0xffc00493#32, 0x05c48293#32, 0x00729293#32, 0x0402b503#32, 0xf95ff0ef#32, 0x26f48293#32, 0x00329293#32, 0x00a2b023#32, 0x00148493#32, 0xfe04c0e3#32, 0x00887537#32, 0xa4450513#32, 0xf75ff0ef#32, 0x000059b7#32, 0x90098993#32, 0x02e00293#32, 0x02557333#32, 0xfe698fa3#32, 0x02555533#32, 0x02557333#32, 0xfe698f23#32, 0x02555533#32, 0x04100293#32, 0x02557333#32, 0xfe698ea3#32, 0x02555533#32, 0xfea98e23#32, 0x00098713#32, 0x02c00a93#32, 0x04300593#32, 0x02aab313#32, 0x00031463#32, 0x08d00593#32, 0x02b58533#32, 0x02a50533#32, 0xf19ff0ef#32, 0x00470393#32, 0x02b57333#32, 0x00670023#32, 0x02b55533#32, 0x00170713#32, 0xfe7718e3#32, 0xfffa8a93#32, 0xfc0a94e3#32, 0x000052b7#32, 0x09828313#32, 0x8002be03#32, 0x01caeab3#32, 0x00828293#32, 0xfe629ae3#32, 0x4a000913#32, 0x00090513#32, 0x04000593#32, 0xe9dff0ef#32, 0x00060713#32, 0x01e00593#32, 0x00000813#32, 0x00c00293#32, 0x04548c63#32, 0x09000293#32, 0x02548c63#32, 0x09900293#32, 0x02548863#32, 0x0a200293#32, 0x02548463#32, 0x0ac00293#32, 0x02548063#32, 0x08d4b293#32, 0x00d4b313#32, 0x03928593#32, 0x406585b3#32, 0x0009c803#32, 0x00198993#32, 0x01c0006f#32, 0x409982b3#32, 0x0002c803#32, 0x0a24b313#32, 0x02c30593#32, 0x40b003b3#32, 0x00781833#32, 0x04090513#32, 0xe2dff0ef#32, 0x00b81333#32, 0x006667b3#32, 0x40b003b3#32, 0x00785833#32, 0x00b90933#32, 0x04090913#32, 0x00048513#32, 0xba1ff0ef#32, 0x00148493#32, 0x0b54b293#32, 0xf4029ee3#32, 0x01503533#32, 0x000a0093#32, 0x00008067#32]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 4
shrincs_block usS0 := symRun {} usB0 0x1000#64 8
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x5, .x6, .x7, .x20] usS0.res.st.regs = true := rfl
theorem usM0 : usS0.res.st.mem = [] := rfl
def usB6 : List (BitVec 32) := (usLit.drop 6).take 3
shrincs_block usS6 := symRun {} usB6 0x1000#64 7
theorem usI6 : allPcIndep usB6 = true := rfl
theorem usP6 : regFilePreserved [.x5, .x6] usS6.res.st.regs = true := rfl
theorem usM6 : usS6.res.st.mem = [] := rfl
def usB10 : List (BitVec 32) := (usLit.drop 10).take 1
shrincs_block usS10 := symRun {} usB10 0x1000#64 5
theorem usI10 : allPcIndep usB10 = true := rfl
theorem usP10 : regFilePreserved [.x9] usS10.res.st.regs = true := rfl
theorem usM10 : usS10.res.st.mem = [] := rfl
def usB11 : List (BitVec 32) := (usLit.drop 11).take 3
shrincs_block usS11 := symRun {} usB11 0x1000#64 7
theorem usI11 : allPcIndep usB11 = true := rfl
theorem usP11 : regFilePreserved [.x5, .x10] usS11.res.st.regs = true := rfl
theorem usM11 : usS11.res.st.mem = [] := rfl
def usB15 : List (BitVec 32) := (usLit.drop 15).take 5
shrincs_block usS15 := symRun {} usB15 0x1000#64 9
theorem usI15 : allPcIndep usB15 = true := rfl
theorem usP15 : regFilePreserved [.x5, .x9] usS15.res.st.regs = true := rfl
def usB20 : List (BitVec 32) := (usLit.drop 20).take 2
shrincs_block usS20 := symRun {} usB20 0x1000#64 6
theorem usI20 : allPcIndep usB20 = true := rfl
theorem usP20 : regFilePreserved [.x10] usS20.res.st.regs = true := rfl
theorem usM20 : usS20.res.st.mem = [] := rfl
def usB23 : List (BitVec 32) := (usLit.drop 23).take 4
shrincs_block usS23 := symRun {} usB23 0x1000#64 8
theorem usI23 : allPcIndep usB23 = true := rfl
theorem usP23 : regFilePreserved [.x5, .x6, .x19] usS23.res.st.regs = true := rfl
theorem usM23 : usS23.res.st.mem = [] := rfl
def usB28 : List (BitVec 32) := (usLit.drop 28).take 2
shrincs_block usS28 := symRun {} usB28 0x1000#64 6
theorem usI28 : allPcIndep usB28 = true := rfl
theorem usP28 : regFilePreserved [.x6, .x10] usS28.res.st.regs = true := rfl
theorem usM28 : usS28.res.st.mem = [] := rfl
def usB31 : List (BitVec 32) := (usLit.drop 31).take 3
shrincs_block usS31 := symRun {} usB31 0x1000#64 7
theorem usI31 : allPcIndep usB31 = true := rfl
theorem usP31 : regFilePreserved [.x5, .x6, .x10] usS31.res.st.regs = true := rfl
theorem usM31 : usS31.res.st.mem = [] := rfl
def usB35 : List (BitVec 32) := (usLit.drop 35).take 1
shrincs_block usS35 := symRun {} usB35 0x1000#64 5
theorem usI35 : allPcIndep usB35 = true := rfl
theorem usP35 : regFilePreserved [.x10] usS35.res.st.regs = true := rfl
theorem usM35 : usS35.res.st.mem = [] := rfl
def usB37 : List (BitVec 32) := (usLit.drop 37).take 2
shrincs_block usS37 := symRun {} usB37 0x1000#64 6
theorem usI37 : allPcIndep usB37 = true := rfl
theorem usP37 : regFilePreserved [.x14, .x21] usS37.res.st.regs = true := rfl
theorem usM37 : usS37.res.st.mem = [] := rfl
def usB39 : List (BitVec 32) := (usLit.drop 39).take 3
shrincs_block usS39 := symRun {} usB39 0x1000#64 7
theorem usI39 : allPcIndep usB39 = true := rfl
theorem usP39 : regFilePreserved [.x6, .x11] usS39.res.st.regs = true := rfl
theorem usM39 : usS39.res.st.mem = [] := rfl
def usB42 : List (BitVec 32) := (usLit.drop 42).take 3
shrincs_block usS42 := symRun {} usB42 0x1000#64 7
theorem usI42 : allPcIndep usB42 = true := rfl
theorem usP42 : regFilePreserved [.x10, .x11] usS42.res.st.regs = true := rfl
theorem usM42 : usS42.res.st.mem = [] := rfl
def usB43 : List (BitVec 32) := (usLit.drop 43).take 2
shrincs_block usS43 := symRun {} usB43 0x1000#64 6
theorem usI43 : allPcIndep usB43 = true := rfl
theorem usP43 : regFilePreserved [.x10] usS43.res.st.regs = true := rfl
theorem usM43 : usS43.res.st.mem = [] := rfl
def usB46 : List (BitVec 32) := (usLit.drop 46).take 1
shrincs_block usS46 := symRun {} usB46 0x1000#64 5
theorem usI46 : allPcIndep usB46 = true := rfl
theorem usP46 : regFilePreserved [.x7] usS46.res.st.regs = true := rfl
theorem usM46 : usS46.res.st.mem = [] := rfl
def usB47 : List (BitVec 32) := (usLit.drop 47).take 1
shrincs_block usS47 := symRun {} usB47 0x1000#64 5
theorem usI47 : allPcIndep usB47 = true := rfl
theorem usP47 : regFilePreserved [.x6] usS47.res.st.regs = true := rfl
theorem usM47 : usS47.res.st.mem = [] := rfl
def usB49 : List (BitVec 32) := (usLit.drop 49).take 3
shrincs_block usS49 := symRun {} usB49 0x1000#64 7
theorem usI49 : allPcIndep usB49 = true := rfl
theorem usP49 : regFilePreserved [.x10, .x14] usS49.res.st.regs = true := rfl
theorem usM49 : usS49.res.st.mem = [] := rfl
def usB52 : List (BitVec 32) := (usLit.drop 52).take 2
shrincs_block usS52 := symRun {} usB52 0x1000#64 6
theorem usI52 : allPcIndep usB52 = true := rfl
theorem usP52 : regFilePreserved [.x21] usS52.res.st.regs = true := rfl
theorem usM52 : usS52.res.st.mem = [] := rfl
def usB54 : List (BitVec 32) := (usLit.drop 54).take 2
shrincs_block usS54 := symRun {} usB54 0x1000#64 6
theorem usI54 : allPcIndep usB54 = true := rfl
theorem usP54 : regFilePreserved [.x5, .x6] usS54.res.st.regs = true := rfl
theorem usM54 : usS54.res.st.mem = [] := rfl
def usB56 : List (BitVec 32) := (usLit.drop 56).take 4
shrincs_block usS56 := symRun {} usB56 0x1000#64 8
theorem usI56 : allPcIndep usB56 = true := rfl
theorem usP56 : regFilePreserved [.x5, .x21, .x28] usS56.res.st.regs = true := rfl
theorem usM56 : usS56.res.st.mem = [] := rfl
def usB60 : List (BitVec 32) := (usLit.drop 60).take 1
shrincs_block usS60 := symRun {} usB60 0x1000#64 5
theorem usI60 : allPcIndep usB60 = true := rfl
theorem usP60 : regFilePreserved [.x18] usS60.res.st.regs = true := rfl
theorem usM60 : usS60.res.st.mem = [] := rfl
def usB61 : List (BitVec 32) := (usLit.drop 61).take 2
shrincs_block usS61 := symRun {} usB61 0x1000#64 6
theorem usI61 : allPcIndep usB61 = true := rfl
theorem usP61 : regFilePreserved [.x10, .x11] usS61.res.st.regs = true := rfl
theorem usM61 : usS61.res.st.mem = [] := rfl
def usB64 : List (BitVec 32) := (usLit.drop 64).take 5
shrincs_block usS64 := symRun {} usB64 0x1000#64 9
theorem usI64 : allPcIndep usB64 = true := rfl
theorem usP64 : regFilePreserved [.x5, .x11, .x14, .x16] usS64.res.st.regs = true := rfl
theorem usM64 : usS64.res.st.mem = [] := rfl
def usB69 : List (BitVec 32) := (usLit.drop 69).take 2
shrincs_block usS69 := symRun {} usB69 0x1000#64 6
theorem usI69 : allPcIndep usB69 = true := rfl
theorem usP69 : regFilePreserved [.x5] usS69.res.st.regs = true := rfl
theorem usM69 : usS69.res.st.mem = [] := rfl
def usB71 : List (BitVec 32) := (usLit.drop 71).take 2
shrincs_block usS71 := symRun {} usB71 0x1000#64 6
theorem usI71 : allPcIndep usB71 = true := rfl
theorem usP71 : regFilePreserved [.x5] usS71.res.st.regs = true := rfl
theorem usM71 : usS71.res.st.mem = [] := rfl
def usB73 : List (BitVec 32) := (usLit.drop 73).take 2
shrincs_block usS73 := symRun {} usB73 0x1000#64 6
theorem usI73 : allPcIndep usB73 = true := rfl
theorem usP73 : regFilePreserved [.x5] usS73.res.st.regs = true := rfl
theorem usM73 : usS73.res.st.mem = [] := rfl
def usB75 : List (BitVec 32) := (usLit.drop 75).take 2
shrincs_block usS75 := symRun {} usB75 0x1000#64 6
theorem usI75 : allPcIndep usB75 = true := rfl
theorem usP75 : regFilePreserved [.x5] usS75.res.st.regs = true := rfl
theorem usM75 : usS75.res.st.mem = [] := rfl
def usB77 : List (BitVec 32) := (usLit.drop 77).take 4
shrincs_block usS77 := symRun {} usB77 0x1000#64 8
theorem usI77 : allPcIndep usB77 = true := rfl
theorem usP77 : regFilePreserved [.x5, .x6, .x11] usS77.res.st.regs = true := rfl
theorem usM77 : usS77.res.st.mem = [] := rfl
def usB82 : List (BitVec 32) := (usLit.drop 82).take 2
shrincs_block usS82 := symRun {} usB82 0x1000#64 6
theorem usI82 : allPcIndep usB82 = true := rfl
theorem usP82 : regFilePreserved [.x19] usS82.res.st.regs = true := rfl
theorem usM82 : usS82.res.st.mem = [] := rfl
def usB84 : List (BitVec 32) := (usLit.drop 84).take 1
shrincs_block usS84 := symRun {} usB84 0x1000#64 5
theorem usI84 : allPcIndep usB84 = true := rfl
theorem usP84 : regFilePreserved [.x5] usS84.res.st.regs = true := rfl
theorem usM84 : usS84.res.st.mem = [] := rfl
def usB86 : List (BitVec 32) := (usLit.drop 86).take 4
shrincs_block usS86 := symRun {} usB86 0x1000#64 8
theorem usI86 : allPcIndep usB86 = true := rfl
theorem usP86 : regFilePreserved [.x6, .x7, .x11, .x16] usS86.res.st.regs = true := rfl
theorem usM86 : usS86.res.st.mem = [] := rfl
def usB90 : List (BitVec 32) := (usLit.drop 90).take 1
shrincs_block usS90 := symRun {} usB90 0x1000#64 5
theorem usI90 : allPcIndep usB90 = true := rfl
theorem usP90 : regFilePreserved [.x10] usS90.res.st.regs = true := rfl
theorem usM90 : usS90.res.st.mem = [] := rfl
def usB92 : List (BitVec 32) := (usLit.drop 92).take 7
shrincs_block usS92 := symRun {} usB92 0x1000#64 11
theorem usI92 : allPcIndep usB92 = true := rfl
theorem usP92 : regFilePreserved [.x6, .x7, .x10, .x15, .x16, .x18] usS92.res.st.regs = true := rfl
theorem usM92 : usS92.res.st.mem = [] := rfl
def usB100 : List (BitVec 32) := (usLit.drop 100).take 3
shrincs_block usS100 := symRun {} usB100 0x1000#64 7
theorem usI100 : allPcIndep usB100 = true := rfl
theorem usP100 : regFilePreserved [.x5, .x9] usS100.res.st.regs = true := rfl
theorem usM100 : usS100.res.st.mem = [] := rfl
def usB103 : List (BitVec 32) := (usLit.drop 103).take 2
shrincs_block usS103 := symRun {} usB103 0x1000#64 6
theorem usI103 : allPcIndep usB103 = true := rfl
theorem usP103 : regFilePreserved [.x1, .x10] usS103.res.st.regs = true := rfl
theorem usM103 : usS103.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

theorem codeAt_us : CodeAt verifyImage US usLit := usCode_eq ▸ codeAt_unpackSig_verify

/-! ### Frame invariant (`ra` kept in `s4`, no stack) -/

/-- Registers `unpack_sig` may change inside its body (`ra` is restored from `s4` on return; `sp` is never
    written). -/
def usClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`181 × 32` B), `LIMBS` + carried `sq` + `HIDIG`. -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x46a0), (0x4800, 0x49c8)]

/-- The memory footprint `unpack_sig` reports: `usRegions` and the `16` bytes below `sp` (no longer written;
    kept so the callers' footprint is unchanged). -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 16, sp.toNat)]

/-- Frame invariant of the `unpack_sig` body relative to the entry state `s0`. -/
structure UsFrame (s0 u : MachineState) : Prop where
  ra : u.getReg .x20 = s0.getReg .x1
  regs : RegsPreserved usClob s0 u
  mem : MemEqOutside usRegions s0 u

theorem outside_usRegions {a : Word} (h : 0x49c8 ≤ a.toNat ∨ a.toNat < 0x1358 ∨
    (0x1378 ≤ a.toNat ∧ a.toNat < 0x3000)) :
    ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem UsFrame.step {s0 u v : MachineState} (h : UsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ usClob) (hx20 : Reg.x20 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    UsFrame s0 v where
  ra := (hr .x20 hx20).trans h.ra
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a ha).trans (h.mem a ha)

theorem UsFrame.sigBits {s0 u : MachineState} {sig : Bytes S_BYTES} (h : UsFrame s0 u) (hs : SigBitsAt s0 sig) :
    SigBitsAt u sig :=
  SigBitsAt.of_getMem hs (fun a h1 h2 => h.mem a (outside_usRegions (Or.inr (Or.inl (by omega)))))

theorem UsFrame.htParams {s0 u : MachineState} (h : UsFrame s0 u) (ht : HtParamsTableAt s0) :
    HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.mem a (outside_usRegions (Or.inr (Or.inr ⟨by omega, by omega⟩))))

/-! ### Call helpers (`call` + callee + return to `pcU (idx + 1)`) -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x1de8 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x1de8 from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 106)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23136) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 14 14 v ∧ v.pc = pcU (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem us_call_divmod (s0 : MachineState) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 106)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ v, Steps verifyImage u 310 538 v ∧ v.pc = pcU (idx + 1) ∧ LimbsAt v (FracCodec.divModLimbs32 D ls).1 ∧
      v.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4898 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, ha1, hr1, hm1⟩ := divModLimbs_spec codeAt_divModLimbs_verify v0 hpc0 D hD0 hD ls hlen
    hok (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hl1, ha1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step (c := divModLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x49c8) (by simp [usRegions]); dsimp only at this; omega))

/-- Raw `write_sig_node` call writing arbitrary `(v14, v15, v16)` to `NARR[i]`. -/
theorem us_call_wsn_raw (s0 : MachineState) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 106)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (v14 v15 v16 : Word)
    (h14 : u.getReg .x14 = v14) (h15 : u.getReg .x15 = v15) (h16 : u.getReg .x16 = v16) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcU (idx + 1) ∧
      v.getMem (narrW i 0) = v14 ∧ v.getMem (narrW i 8) = v15 ∧ v.getMem (narrW i 16) = v16 ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, m0, m8, m16, hother, hr1⟩ := writeSigNode_spec codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0])
  have hfar : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) →
      v.getMem a = u.getMem a := fun a ha => by
    have h0 : a ≠ narrW i 0 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    have h8 : a ≠ narrW i 8 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    have h16' : a ≠ narrW i 16 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    exact (hother a h0 h8 h16').trans (hm0 a)
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)],
    by rw [m0, hr0 .x14 (by decide), h14], by rw [m8, hr0 .x15 (by decide), h15],
    by rw [m16, hr0 .x16 (by decide), h16], RegsPreserved.sigCat hr0 hr1, hfar, ?_⟩
  exact hfr0.step (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => by
    have h0 : a ≠ narrW i 0 := fun h => by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    have h8 : a ≠ narrW i 8 := fun h => by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    have h16' : a ≠ narrW i 16 := fun h => by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    exact hother a h0 h8 h16')

/-- `sw rs2, off(rs1)` with a general offset. -/
theorem step_sw_off {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rs1 rs2 : Reg} {off : BitVec 12} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.SW rs1 rs2 off)))
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (u.getReg rs1 + signExtend12 off) 4 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ a, v.getMem a = (u.setWord32 (u.getReg rs1 + signExtend12 off) ((u.getReg rs2).truncate 32)).getMem a) ∧
      RegsPreserved [] u v := by
  have hf : fetch image u = some (.base (.SW rs1 rs2 off)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_sw hf hv
  refine ⟨_, hst, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · intro a; rw [MachineState.getMem_setPC]
  · exact (setWord32_regsPreserved [] u _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

/-- `LimbsAt` survives any frame keeping the limb dwords `[0x4800, 0x4898)`. -/
theorem LimbsAt.of_getMem {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4898 → v.getMem a = u.getMem a) : LimbsAt v ls := by
  intro i hi
  unfold N_LIMBS at hi
  have : v.getWord32 (limbA i) = u.getWord32 (limbA i) := by
    unfold MachineState.getWord32
    rw [hm _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
      (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  rw [this]; exact h i (by unfold N_LIMBS; omega)

/-! ### Phase 1: `ra → s4`, `SMALL` → `LIMBS` (`37` words, then limb `37 = 0`; `191` steps) -/

def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 0x5094 ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧ UsFrame s0 u

theorem limbA_align' {i j : Nat} (hi : i < 38) (hj : j < 38) (h : i ≠ j) :
    (limbA i : Word) ≠ limbA j := by
  intro he; have := congrArg BitVec.toNat he
  rw [limbA_toNat (by omega), limbA_toNat (by omega)] at this; omega

theorem limbA_store (k : Nat) (hk : k ≤ 37) :
    BitVec.ofNat 64 (0x5000 + 4 * k) + signExtend12 0x800#12 = limbA k := by
  rw [show signExtend12 0x800#12 = BitVec.ofNat 64 (2 ^ 64 - 2048) from rfl,
    bv_ofNat_add_neg_nat (by omega) (by omega)]; unfold limbA; exact congrArg (BitVec.ofNat 64) (by omega)

theorem limb_store_frame (s : MachineState) {k : Nat} (hk : k < 38) (x : BitVec 32) (a : Word)
    (ha : ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    (s.setWord32 (limbA k) x).getMem a = s.getMem a :=
  setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [limbA_toNat (by omega)]; omega)
    (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
      have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this)

theorem us_lcp_iter (s0 : MachineState) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 4) (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 37 then pcU 9 else pcU 4) ∧ LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (80 + 4 * k)).toNat = 80 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 4 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 + signExtend12 0x800#12 = limbA k := by
    rw [hr1 .x6 (by decide), h6]; exact limbA_store k (by omega)
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw_off codeAt_us 5 0x81c32023#32 (rs1 := .x6) (rs2 := .x28)
    (off := 0x800#12) rfl rfl u1 hpc1 (by rw [hu1x6]; exact limbA_valid (by omega))
  rw [hu1x6] at hm2
  have hst3 := symRun_reloc usS6 usI6 (CodeAt.sub codeAt_us 6 3 (by decide)) u2 hpc2 trivial
  set v := usS6.res.st.toState u2 (usS6.res.pc.eval u2 + (pcU 6 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6] u2 v := SymState.regsPreserved usP6 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM6 u2 _
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (BitVec.ofNat 64 (80 + 4 * k)) := by
    rw [hx28, trunc32_zext32, h5]
  have hu2x6 : u2.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) := by
    rw [hr2 .x6 (by simp), hr1 .x6 (by decide), h6]
  have hu2x7 : u2.getReg .x7 = BitVec.ofNat 64 0x5094 := by
    rw [hr2 .x7 (by simp), hr1 .x7 (by decide), h7]
  have hx6n : BitVec.ofNat 64 (0x5000 + 4 * k) + 4#64 = BitVec.ofNat 64 (0x5000 + 4 * (k + 1)) := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 1
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS6.res, E.eval, CmpOp.eval, BinOp.eval, hu2x6, hu2x7, hx6n]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 0x5000 + 4 * (k + 1) = 0x5094 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (0x5000 + 4 * (k + 1)) ≠ BitVec.ofNat 64 0x5094 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS6.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS6.res, RegFile.get, E.eval, BinOp.eval, hu2x6, hx6n]
  · rw [hr3 .x7 (by decide), hu2x7]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2]
    by_cases hik : i = k
    · subst hik
      rw [getWord32_setWord32_eq, hword]
      exact sig_word32 (hfr.sigBits hsig) (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (by rw [limbA_toNat (by omega)]; omega)
        (by rw [limbA_toNat (by omega)]; omega) (limbA_align' (by omega) (by omega) hik), getWord32_congr hm1]
      exact hw i (by omega)
  · have hfr1 := hfr.step (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2]; exact limb_store_frame _ (by omega) _ a ha)
    exact hfr2.step (c := [.x5, .x6]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem us_lcp_loop (s0 : MachineState) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 4 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 9 ∧ LcpInv s0 sig 37 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_lcp_iter s0 sig hsig k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- `ctrS l`: `s1 = l - 4` in the counter loop. -/
def ctrS (l : Nat) : Word := BitVec.ofNat 64 l + 0xfffffffffffffffc#64

theorem us_p1 (s : MachineState) (hpc : s.pc = pcU 0) (sig : Bytes S_BYTES) (hsig : SigBitsAt s sig) :
    ∃ v, Steps verifyImage s 191 191 v ∧ v.pc = pcU 11 ∧ v.getReg .x9 = ctrS 0 ∧
      LimbsAt v (limbsOfNat 38 (sig.toNat % 2 ^ 1184)) ∧ UsFrame s v := by
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 4 (by decide)) s hpc trivial
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 4 := by simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6, .x7, .x20] s u0 := SymState.regsPreserved usP0 s _
  have hm0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil usM0 s _
  have hfr0 : UsFrame s u0 :=
    ⟨by simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval], hr0.mono (by decide),
      fun a _ => hm0 a⟩
  have hinv0 : LcpInv s sig 0 u0 := by
    refine ⟨?_, ?_, ?_, fun i hi => by omega, hfr0⟩
    · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, h5, h6, h7, hw, hfr1⟩ := us_lcp_loop s sig hsig 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hu1x6 : u1.getReg .x6 + signExtend12 0x800#12 = limbA 37 := by rw [h6]; exact limbA_store 37 le_rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw_off codeAt_us 9 0x80032023#32 (rs1 := .x6) (rs2 := .x0)
    (off := 0x800#12) rfl rfl u1 hpc1 (by rw [hu1x6]; exact limbA_valid (by omega))
  rw [hu1x6] at hm2
  have hst3 := symRun_reloc usS10 usI10 (CodeAt.sub codeAt_us 10 1 (by decide)) u2 hpc2 trivial
  set v := usS10.res.st.toState u2 (usS10.res.pc.eval u2 + (pcU 10 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved usP10 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM10 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS10.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS10.res, RegFile.get, E.eval] <;> try rfl, ?_, ?_⟩
  · intro i hi
    unfold N_LIMBS at hi
    rw [getWord32_congr hm3, getWord32_congr hm2, limbsOfNat_getD _ _ _ hi]
    by_cases hik : i = 37
    · subst hik
      rw [getWord32_setWord32_eq, smallLimb_37]; simp [MachineState.getReg, RegFile.get]
    · rw [getWord32_setWord32_ne _ _ _ _ (by have := limbA_toNat (i := 37) (by omega); omega)
        (by rw [limbA_toNat (by omega)]; omega) (limbA_align' (by omega) (by omega) hik), hw i (by omega),
        smallLimb_lo _ (by omega)]
  · have hfr2 := hfr1.step (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2]; exact limb_store_frame _ (by omega) _ a ha)
    exact hfr2.step (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

/-! ### Phase 2: the four counters (`4 × 318` steps / `4 × 546` cycles) -/

/-- The four counters at `CTRS[1..4]`. -/
def CtrsAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htMaxCtr l)

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = ctrS l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  (∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htMaxCtr k)) ∧ UsFrame s0 u

theorem hp_addr (l : Nat) (hl : l < 4) :
    (ctrS l + 92#64) <<< 7 + 64#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  interval_cases l <;> decide

theorem hp_addr_toNat (l : Nat) (hl : l < 4) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64).toNat = 0x2c00 + 128 * l + 64 := by
  interval_cases l <;> decide

theorem ctr_addr (l : Nat) (hl : l < 4) : (ctrS l + 623#64) <<< 3 = ctrW l := by
  interval_cases l <;> decide

theorem ctr_next (l : Nat) (hl : l < 4) : ctrS l + 1#64 = ctrS (l + 1) := by
  interval_cases l <;> decide

theorem ctr_slt (l : Nat) (hl : l < 4) : BitVec.slt (ctrS (l + 1)) 0#64 = decide (l + 1 < 4) := by
  interval_cases l <;> decide

theorem us_ctr_iter (s0 : MachineState) (ht : HtParamsTableAt s0) (V l : Nat) (hl : l < 4) (u : MachineState)
    (hpc : u.pc = pcU 11) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 318 546 v ∧ v.pc = (if l + 1 < 4 then pcU 11 else pcU 20) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hobl0 : usS11.res.obligs u := by
    simp only [Result.obligs, usS11.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    rw [hp_addr l hl]
    exact accessValid_of_nat _ 8 (by rw [hp_addr_toNat l hl]; unfold MEMORY_BYTES; omega)
      (by rw [hp_addr_toNat l hl]; omega)
  have hst0 := symRun_reloc usS11 usI11 (CodeAt.sub codeAt_us 11 3 (by decide)) u hpc hobl0
  set u0 := usS11.res.st.toState u (usS11.res.pc.eval u + (pcU 11 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x10] u u0 := SymState.regsPreserved usP11 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM11 u _
  have hu0pc : u0.pc = pcU 14 := by simp only [hu0, SymState.toState_pc, usS11.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu0, SymState.toState_getReg, usS11.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_addr l hl, hp6]
  have hfr0 := hfr.step (c := [.x5, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hD0 := htMaxCtr_pos l
  have hDle : htMaxCtr l ≤ 2 ^ 32 := le_trans (htMaxCtr_le l) (by norm_num)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 14 0xf95ff0ef#32 0x1fff94#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htMaxCtr l) hD0 hDle ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hu1x9 : u1.getReg .x9 = ctrS l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hobl2 : usS15.res.obligs u1 := by
    simp only [Result.obligs, usS15.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3,
      BitVec.add_zero]
    rw [ctr_addr l hl]; exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS15 usI15 (CodeAt.sub codeAt_us 15 5 (by decide)) u1 hpc1 hobl2
  set v := usS15.res.st.toState u1 (usS15.res.pc.eval u1 + (pcU 15 - 0x1000#64)) with hv
  have hvr : RegsPreserved [.x5, .x9] u1 v := SymState.regsPreserved usP15 u1 _
  have hvm : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS15.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9, h3,
      BitVec.add_zero]
    rw [ctr_addr l hl]
  have hvm' : ∀ a : Word, (a.toNat < 0x1358 ∨ 0x1378 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha; rw [hvm, if_neg]; intro he; rw [he, ctrW_toNat hl] at ha; omega
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS15.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [ctr_next l hl, ctr_slt l hl]
    by_cases h : l + 1 < 4
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS15.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    exact ctr_next l hl
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen], (FracCodec.divModLimbs32_ok hD0 hDle hok).1,
      LimbsAt.of_getMem hla1 (fun a h1 h2 => hvm' a (Or.inr (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [hvm, if_pos rfl, ha1, hrm, hval]
    · rw [hvm, if_neg (fun he => hkl (by
        have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hctr k (by omega)
  · exact hfr1.step (c := [.x5, .x9]) (by decide) (by decide) hvr (fun a ha => hvm' a (by
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; omega))

theorem us_ctr_loop (s0 : MachineState) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 11 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (318 * m) (546 * m) v ∧ v.pc = pcU 20 ∧ CtrInv s0 V 4 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro l hlm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_ctr_iter s0 ht V l (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hl : l + 1 = 4 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hl] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (l + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-! ### Phase 2b: the 4 carried `sq` digits (`SQP = 46² · 65²`, digit `l` at `0x48ff - l`; `326 / 572`) -/

def sqA (l : Nat) : Word := BitVec.ofNat 64 (0x48ff - l)

theorem sqA_toNat {l : Nat} (hl : l < 4) : (sqA l).toNat = 0x48ff - l :=
  bv_ofNat_toNat_of_lt (by omega)

theorem sqA_ne {i j : Nat} (hi : i < 4) (hj : j < 4) (h : i ≠ j) : sqA i ≠ sqA j := by
  intro he; have := congrArg BitVec.toNat he; rw [sqA_toNat hi, sqA_toNat hj] at this; omega

def SqAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, (u.getByte (sqA l)).toNat = sqdig V l

theorem trunc8_ofNat_toNat {n : Nat} (hn : n < 256) : ((BitVec.ofNat 64 n).truncate 8).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem sq_store_frame {l : Nat} (hl : l < 4) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0x48f8 ∨ 0x4900 ≤ a.toNat) : (s.setByte (sqA l) b).getMem a = s.getMem a :=
  setByte_frame _ _ _ (lo := 0x48f8) (hi := 0x4900) (by rw [sqA_toNat hl]; omega)
    (by rw [sqA_toNat hl]; omega) (by norm_num) (by norm_num) a ha

theorem sq_store_usFrame {l : Nat} (hl : l < 4) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) : (s.setByte (sqA l) b).getMem a = s.getMem a :=
  sq_store_frame hl s b a (by have := ha (0x4800, 0x49c8) (by simp [usRegions]); dsimp only at this; omega)

theorem us_sq (s0 : MachineState) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 20) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 326 572 v ∧ v.pc = pcU 37 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP)) ∧
      SqAt v V ∧ CtrsAt v V ∧ v.getReg .x19 = BitVec.ofNat 64 0x4900 ∧ v.getReg .x9 = u.getReg .x9 ∧
      UsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 2 (by decide)) u hpc trivial
  set u0 := usS20.res.st.toState u (usS20.res.pc.eval u + (pcU 20 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP20 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM20 u _
  have hu0pc : u0.pc = pcU 22 := by simp only [hu0, SymState.toState_pc, usS20.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 8940100 := by
    simp only [hu0, SymState.toState_getReg, usS20.res, RegFile.get, E.eval] <;> decide
  have hfr0 := hfr.step (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 22 0xf75ff0ef#32 0x1fff74#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 8940100 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 8940100) ls
  set rem := (V / CTRP) % SQP with hrem_def
  have hrem_eq : (FracCodec.divModLimbs32 8940100 ls).2 = rem := by
    rw [hrm, hval, hrem_def, SQP_val, show ctrProd 4 = CTRP by decide]
  have hrem_lt : rem < 8940100 := by rw [hrem_def, SQP_val]; exact Nat.mod_lt _ (by norm_num)
  have hu1a0 : u1.getReg .x10 = BitVec.ofNat 64 rem := by rw [ha1, hrem_eq]
  have hsqc := sqdig_of_chunk V
  dsimp only at hsqc
  -- w23..26: s3 = 0x4900, t0 = 46, t1 = rem % 46
  have hst2 := symRun_reloc usS23 usI23 (CodeAt.sub codeAt_us 23 4 (by decide)) u1 hpc1 trivial
  set u2 := usS23.res.st.toState u1 (usS23.res.pc.eval u1 + (pcU 23 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x19] u1 u2 := SymState.regsPreserved usP23 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM23 u1 _
  have hu2pc : u2.pc = pcU 27 := by simp only [hu2, SymState.toState_pc, usS23.res, E.eval]; decide
  have hu2x19 : u2.getReg .x19 = BitVec.ofNat 64 0x4900 := by
    simp only [hu2, SymState.toState_getReg, usS23.res, RegFile.get, E.eval] <;> decide
  have hu2x5 : u2.getReg .x5 = BitVec.ofNat 64 46 := by
    simp only [hu2, SymState.toState_getReg, usS23.res, RegFile.get, E.eval] <;> decide
  have hu2x6 : u2.getReg .x6 = BitVec.ofNat 64 (rem % 46) := by
    simp only [hu2, SymState.toState_getReg, usS23.res, RegFile.get, E.eval, BinOp.eval, hu1a0]
    exact rv64_remu_ofNat' rem 46 (by omega) (by norm_num) (by norm_num)
  have hu2x10 : u2.getReg .x10 = BitVec.ofNat 64 rem := (hr2 .x10 (by decide)).trans hu1a0
  have hfr2 := hfr1.step (c := [.x5, .x6, .x19]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- w27: sb t1, -1(s3)
  have hse0 : u2.getReg .x19 + signExtend12 0xfff#12 = sqA 0 := by rw [hu2x19]; decide
  obtain ⟨u3, hs3, hpc3, hm3, hr3⟩ := step_sb codeAt_us 27 0xfe698fa3#32 (rs1 := .x19) (rs2 := .x6) (off := 0xfff#12)
    rfl rfl u2 hu2pc (by rw [hse0]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr3 := hfr2.step (c := []) (by decide) (by decide) hr3 (fun a ha => by
    rw [hm3, hse0]; exact sq_store_usFrame (by norm_num) _ _ a ha)
  -- w28..29: a0 = rem / 46; t1 = (rem / 46) % 46
  have hst4 := symRun_reloc usS28 usI28 (CodeAt.sub codeAt_us 28 2 (by decide)) u3 hpc3 trivial
  set u4 := usS28.res.st.toState u3 (usS28.res.pc.eval u3 + (pcU 28 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6, .x10] u3 u4 := SymState.regsPreserved usP28 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM28 u3 _
  have hu4pc : u4.pc = pcU 30 := by simp only [hu4, SymState.toState_pc, usS28.res, E.eval]; decide
  have hu3x5 : u3.getReg .x5 = BitVec.ofNat 64 46 := (hr3 .x5 (by simp)).trans hu2x5
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 0x4900 := (hr3 .x19 (by simp)).trans hu2x19
  have hu3x10 : u3.getReg .x10 = BitVec.ofNat 64 rem := (hr3 .x10 (by simp)).trans hu2x10
  have hdiv1 : rv64_divu (BitVec.ofNat 64 rem) (BitVec.ofNat 64 46) = BitVec.ofNat 64 (rem / 46) :=
    rv64_divu_ofNat' rem 46 (by omega) (by norm_num) (by norm_num)
  have hu4x10 : u4.getReg .x10 = BitVec.ofNat 64 (rem / 46) := by
    simp only [hu4, SymState.toState_getReg, usS28.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5, hdiv1]
  have hu4x6 : u4.getReg .x6 = BitVec.ofNat 64 ((rem / 46) % 46) := by
    simp only [hu4, SymState.toState_getReg, usS28.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5, hdiv1]
    exact rv64_remu_ofNat' (rem / 46) 46 (by omega) (by norm_num) (by norm_num)
  have hu4x5 : u4.getReg .x5 = BitVec.ofNat 64 46 := (hr4 .x5 (by decide)).trans hu3x5
  have hu4x19 : u4.getReg .x19 = BitVec.ofNat 64 0x4900 := (hr4 .x19 (by decide)).trans hu3x19
  have hfr4 := hfr3.step (c := [.x6, .x10]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  -- w30: sb t1, -2(s3)
  have hse1 : u4.getReg .x19 + signExtend12 0xffe#12 = sqA 1 := by rw [hu4x19]; decide
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sb codeAt_us 30 0xfe698f23#32 (rs1 := .x19) (rs2 := .x6) (off := 0xffe#12)
    rfl rfl u4 hu4pc (by rw [hse1]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr5 := hfr4.step (c := []) (by decide) (by decide) hr5 (fun a ha => by
    rw [hm5, hse1]; exact sq_store_usFrame (by norm_num) _ _ a ha)
  -- w31..33: a0 = rem / 2116; t0 = 65; t1 = (rem / 2116) % 65
  have hst6 := symRun_reloc usS31 usI31 (CodeAt.sub codeAt_us 31 3 (by decide)) u5 hpc5 trivial
  set u6 := usS31.res.st.toState u5 (usS31.res.pc.eval u5 + (pcU 31 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x5, .x6, .x10] u5 u6 := SymState.regsPreserved usP31 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM31 u5 _
  have hu6pc : u6.pc = pcU 34 := by simp only [hu6, SymState.toState_pc, usS31.res, E.eval]; decide
  have hu5x5 : u5.getReg .x5 = BitVec.ofNat 64 46 := (hr5 .x5 (by simp)).trans hu4x5
  have hu5x19 : u5.getReg .x19 = BitVec.ofNat 64 0x4900 := (hr5 .x19 (by simp)).trans hu4x19
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 (rem / 46) := (hr5 .x10 (by simp)).trans hu4x10
  have hdiv2 : rv64_divu (BitVec.ofNat 64 (rem / 46)) (BitVec.ofNat 64 46) = BitVec.ofNat 64 (rem / 2116) := by
    rw [rv64_divu_ofNat' (rem / 46) 46 (by omega) (by norm_num) (by norm_num), Nat.div_div_eq_div_mul]
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 (rem / 2116) := by
    simp only [hu6, SymState.toState_getReg, usS31.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5, hdiv2]
  have hu6x5 : u6.getReg .x5 = BitVec.ofNat 64 65 := by
    simp only [hu6, SymState.toState_getReg, usS31.res, RegFile.get, E.eval] <;> decide
  have hu6x6 : u6.getReg .x6 = BitVec.ofNat 64 ((rem / 2116) % 65) := by
    simp only [hu6, SymState.toState_getReg, usS31.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5, hdiv2]
    exact rv64_remu_ofNat' (rem / 2116) 65 (by omega) (by norm_num) (by norm_num)
  have hu6x19 : u6.getReg .x19 = BitVec.ofNat 64 0x4900 := (hr6 .x19 (by decide)).trans hu5x19
  have hfr6 := hfr5.step (c := [.x5, .x6, .x10]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  -- w34: sb t1, -3(s3)
  have hse2 : u6.getReg .x19 + signExtend12 0xffd#12 = sqA 2 := by rw [hu6x19]; decide
  obtain ⟨u7, hs7, hpc7, hm7, hr7⟩ := step_sb codeAt_us 34 0xfe698ea3#32 (rs1 := .x19) (rs2 := .x6) (off := 0xffd#12)
    rfl rfl u6 hu6pc (by rw [hse2]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr7 := hfr6.step (c := []) (by decide) (by decide) hr7 (fun a ha => by
    rw [hm7, hse2]; exact sq_store_usFrame (by norm_num) _ _ a ha)
  -- w35: a0 = rem / 137540
  have hst8 := symRun_reloc usS35 usI35 (CodeAt.sub codeAt_us 35 1 (by decide)) u7 hpc7 trivial
  set u8 := usS35.res.st.toState u7 (usS35.res.pc.eval u7 + (pcU 35 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x10] u7 u8 := SymState.regsPreserved usP35 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usM35 u7 _
  have hu8pc : u8.pc = pcU 36 := by simp only [hu8, SymState.toState_pc, usS35.res, E.eval]; decide
  have hu7x5 : u7.getReg .x5 = BitVec.ofNat 64 65 := (hr7 .x5 (by simp)).trans hu6x5
  have hu7x19 : u7.getReg .x19 = BitVec.ofNat 64 0x4900 := (hr7 .x19 (by simp)).trans hu6x19
  have hu7x10 : u7.getReg .x10 = BitVec.ofNat 64 (rem / 2116) := (hr7 .x10 (by simp)).trans hu6x10
  have hu8x10 : u8.getReg .x10 = BitVec.ofNat 64 (rem / 137540) := by
    simp only [hu8, SymState.toState_getReg, usS35.res, RegFile.get, E.eval, BinOp.eval, hu7x10, hu7x5]
    rw [rv64_divu_ofNat' (rem / 2116) 65 (by omega) (by norm_num) (by norm_num), Nat.div_div_eq_div_mul]
  have hu8x19 : u8.getReg .x19 = BitVec.ofNat 64 0x4900 := (hr8 .x19 (by decide)).trans hu7x19
  have hfr8 := hfr7.step (c := [.x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  -- w36: sb a0, -4(s3)
  have hse3 : u8.getReg .x19 + signExtend12 0xffc#12 = sqA 3 := by rw [hu8x19]; decide
  obtain ⟨v, hs9, hpc9, hm9, hr9⟩ := step_sb codeAt_us 36 0xfea98e23#32 (rs1 := .x19) (rs2 := .x10) (off := 0xffc#12)
    rfl rfl u8 hu8pc (by rw [hse3]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr9 := hfr8.step (c := []) (by decide) (by decide) hr9 (fun a ha => by
    rw [hm9, hse3]; exact sq_store_usFrame (by norm_num) _ _ a ha)
  have hfar_sb : ∀ a : Word, (a.toNat < 0x48f8 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u1.getMem a := fun a ha => by
    rw [hm9, hse3, sq_store_frame (by norm_num) _ _ a ha, hm8, hm7, hse2, sq_store_frame (by norm_num) _ _ a ha, hm6,
        hm5, hse1, sq_store_frame (by norm_num) _ _ a ha, hm4, hm3, hse0, sq_store_frame (by norm_num) _ _ a ha, hm2]
  refine ⟨v, Steps.of_eq (((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6).trans hs7).trans hst8).trans hs9) rfl rfl,
    hpc9, ?_, ?_, ?_, (hr9 .x19 (by simp)).trans hu8x19, ?_, hfr9⟩
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok (D := 8940100) (by norm_num) (by norm_num) hok).1,
      LimbsAt.of_getMem hla1 (fun a _ ha2 => hfar_sb a (Or.inl (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul, SQP_val]; rfl
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [getByte_congr hm9, hse3, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm8, getByte_congr hm7, hse2, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm6, getByte_congr hm5, hse1, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm4, getByte_congr hm3, hse0, getByte_setByte_eq, hu2x6,
          trunc8_ofNat_toNat (by omega), hsqc.1]
    · rw [getByte_congr hm9, hse3, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm8, getByte_congr hm7, hse2, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm6, getByte_congr hm5, hse1, getByte_setByte_eq, hu4x6,
          trunc8_ofNat_toNat (by omega), hsqc.2.1]
    · rw [getByte_congr hm9, hse3, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm8, getByte_congr hm7, hse2, getByte_setByte_eq, hu6x6,
          trunc8_ofNat_toNat (by omega), hsqc.2.2.1]
    · rw [getByte_congr hm9, hse3, getByte_setByte_eq, hu8x10,
          trunc8_ofNat_toNat (by omega), hsqc.2.2.2]
  · intro l hl
    rw [hfar_sb _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]
    exact hct l hl
  · rw [hr9 .x9 (by simp), hr8 .x9 (by decide), hr7 .x9 (by simp), hr6 .x9 (by decide), hr5 .x9 (by simp),
      hr4 .x9 (by decide), hr3 .x9 (by simp), hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide)]

/-! ### Phase 3: `44` chunks (`141⁴` for the first `3`, then `67⁴`; `3 × 339 + 41 × 338` steps) -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 184) : (hidigA j).toNat = 0x4900 + j := by
  unfold hidigA; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem hidigA_ne {i j : Nat} (hi : i < 184) (hj : j < 184) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

/-- The decoded non-carried hi digits `HIDIG[j] = hdig V j`, `j < n`. -/
def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < n, (u.getByte (hidigA j)).toNat = hdig V j

/-- Radix of chunk `k` (`141` for the slot chunks `0..2`, `67` after). -/
def crad (k : Nat) : Nat := if k < 3 then 141 else 67

/-- Product of the radices peeled before chunk `k`. -/
def cpre (k : Nat) : Nat :=
  if k ≤ 3 then CTRP * SQP * 141 ^ (4 * k) else CTRP * SQP * 141 ^ 12 * 67 ^ (4 * (k - 3))

theorem crad_cases (k : Nat) : crad k = 141 ∨ crad k = 67 := by unfold crad; split_ifs <;> simp

theorem cpre_succ (k : Nat) : cpre (k + 1) = cpre k * crad k ^ 4 := by
  unfold cpre crad
  rcases Nat.lt_or_ge k 3 with h | h
  · have h1 : k + 1 ≤ 3 := by omega
    have h2 : k ≤ 3 := by omega
    simp only [h1, h2, h, ↓reduceIte]
    rw [Nat.mul_assoc (CTRP * SQP) (141 ^ (4 * k)), ← pow_add, show 4 * (k + 1) = 4 * k + 4 by ring]
  · have h1 : ¬ (k + 1 ≤ 3) := by omega
    have h2 : ¬ k < 3 := by omega
    simp only [h1, h2, ↓reduceIte]
    rcases Nat.eq_or_lt_of_le h with h3 | h3
    · subst h3; norm_num
    · have h4 : ¬ k ≤ 3 := by omega
      simp only [h4, ↓reduceIte]
      rw [Nat.mul_assoc (CTRP * SQP * 141 ^ 12), ← pow_add, show 4 * (k + 1 - 3) = 4 * (k - 3) + 4 by omega]

theorem crad_pos (k : Nat) : 0 < crad k := by unfold crad; split_ifs <;> omega

theorem hdig_chunk0 (V k m : Nat) (hk : k < 3) (hm : m < 4) :
    hdig V (4 * k + m) = ((V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4 / 141 ^ m) % 141 := by
  rw [chunkDigit _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP), ← pow_add, hdig_g0 V (by omega)]

theorem hdig_chunk1 (V k m : Nat) (hm : m < 4) :
    hdig V (12 + 4 * k + m) = ((V / (CTRP * SQP * 141 ^ 12 * 67 ^ (4 * k))) % 67 ^ 4 / 67 ^ m) % 67 := by
  rw [chunkDigit _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP * 141 ^ 12), ← pow_add,
    hdig_g1 V (by omega)]
  congr 4; omega

theorem hiProd_176 : hiProd 176 = 141 ^ 12 * 67 ^ 164 := by unfold hiProd; rw [if_neg (by norm_num)]

theorem hdig_chunk (V k m : Nat) (hk : k < 44) (hm : m < 4) :
    hdig V (4 * k + m) = ((V / cpre k) % crad k ^ 4 / crad k ^ m) % crad k := by
  unfold cpre crad
  rcases Nat.lt_or_ge k 3 with h | h
  · have h2 : k ≤ 3 := by omega
    simp only [h2, h, ↓reduceIte]
    exact hdig_chunk0 V k m h hm
  · have h2 : ¬ k < 3 := by omega
    simp only [h2, ↓reduceIte]
    have := hdig_chunk1 V (k - 3) m hm
    rw [show 12 + 4 * (k - 3) + m = 4 * k + m by omega] at this
    rcases Nat.eq_or_lt_of_le h with h3 | h3
    · subst h3; simpa using this
    · have h4 : ¬ k ≤ 3 := by omega
      simp only [h4, ↓reduceIte]; exact this

/-- Chunk-loop invariant after `k` chunks (`a4 = HIDIG + 4k`, `s5 = 44 - k`). -/
def ChunkInv (s0 : MachineState) (V k : Nat) (u : MachineState) : Prop :=
  u.getReg .x14 = BitVec.ofNat 64 (0x4900 + 4 * k) ∧ u.getReg .x21 = BitVec.ofNat 64 (44 - k) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / cpre k) ∧
  HidigAt u V (4 * k) ∧ SqAt u V ∧ CtrsAt u V ∧ UsFrame s0 u

/-- Byte store into `HIDIG` (frame: every dword outside `[0x4900, 0x49b0)`). -/
theorem hidig_store_frame {j : Nat} (hj : j < 176) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0x4900 ∨ 0x49b0 ≤ a.toNat) : (s.setByte (hidigA j) b).getMem a = s.getMem a :=
  setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b0) (by rw [hidigA_toNat (by omega)]; omega)
    (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha

theorem SqAt.of_getMem {u v : MachineState} {V : Nat} (h : SqAt u V)
    (hm : ∀ a : Word, 0x48f8 ≤ a.toNat → a.toNat < 0x4900 → v.getMem a = u.getMem a) : SqAt v V := by
  intro l hl
  have : v.getByte (sqA l) = u.getByte (sqA l) := by
    unfold MachineState.getByte
    rw [hm _ (by rw [alignToDword_toNat, sqA_toNat hl]; omega) (by rw [alignToDword_toNat, sqA_toNat hl]; omega)]
  rw [this]; exact h l hl

theorem HidigAt.of_getMem {u v : MachineState} {V n : Nat} (hn : n ≤ 176) (h : HidigAt u V n)
    (hm : ∀ a : Word, 0x4900 ≤ a.toNat → a.toNat < 0x49b0 → v.getMem a = u.getMem a) : HidigAt v V n := by
  intro j hj
  have : v.getByte (hidigA j) = u.getByte (hidigA j) := by
    unfold MachineState.getByte
    rw [hm _ (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)
      (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)]
  rw [this]; exact h j hj

theorem CtrsAt.of_getMem {u v : MachineState} {V : Nat} (h : CtrsAt u V)
    (hm : ∀ a : Word, a.toNat < 0x1378 → v.getMem a = u.getMem a) : CtrsAt v V := by
  intro l hl; rw [hm _ (by rw [ctrW_toNat hl]; omega)]; exact h l hl

/-- Digit-split invariant (`m` of the `4` digits of chunk `k`'s remainder `c` stored). -/
def SplitInv (s0 : MachineState) (V k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x11 = BitVec.ofNat 64 (crad k) ∧ u.getReg .x7 = BitVec.ofNat 64 (0x4900 + 4 * k + 4) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / crad k ^ m) ∧ u.getReg .x14 = BitVec.ofNat 64 (0x4900 + 4 * k + m) ∧
  u.getReg .x21 = BitVec.ofNat 64 (44 - k) ∧ LimbsAt u ls ∧ HidigAt u V (4 * k + m) ∧ SqAt u V ∧ CtrsAt u V ∧
  UsFrame s0 u

theorem us_split_iter (s0 : MachineState) (V k c m : Nat) (ls : List Nat)
    (hk : k < 44) (hm : m < 4) (hc : c = (V / cpre k) % crad k ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 47) (hinv : SplitInv s0 V k c m ls u) :
    ∃ v, Steps verifyImage u 5 11 v ∧ v.pc = (if m + 1 = 4 then pcU 52 else pcU 47) ∧
      SplitInv s0 V k c (m + 1) ls v ∧ RegsPreserved [.x6, .x10, .x14] u v := by
  obtain ⟨h11, h7, h10, h14, h21, hla, hhd, hsq, hct, hfr⟩ := hinv
  have hB := crad_cases k
  have hB0 : 0 < crad k := by rcases hB with h | h <;> omega
  have hc4 : c < crad k ^ 4 := by rw [hc]; exact Nat.mod_lt _ (pow_pos (crad_pos k) 4)
  have hc32 : crad k ^ 4 < 2 ^ 32 := by rcases hB with h | h <;> rw [h] <;> norm_num
  have hcm : c / crad k ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hBlt : crad k < 2 ^ 64 := by rcases hB with h | h <;> omega
  have hst0 := symRun_reloc usS47 usI47 (CodeAt.sub codeAt_us 47 1 (by decide)) u hpc trivial
  set u0 := usS47.res.st.toState u (usS47.res.pc.eval u + (pcU 47 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP47 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM47 u _
  have hu0pc : u0.pc = pcU 48 := by simp only [hu0, SymState.toState_pc, usS47.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / crad k ^ m) % crad k) := by
    simp only [hu0, SymState.toState_getReg, usS47.res, RegFile.get, E.eval, BinOp.eval, h10, h11]
    exact rv64_remu_ofNat' _ _ hcm hB0 hBlt
  have hu0x14 : u0.getReg .x14 = hidigA (4 * k + m) := by
    rw [hr0 .x14 (by decide), h14]; unfold hidigA; exact congrArg (BitVec.ofNat 64) (by omega)
  have hse0 : u0.getReg .x14 + signExtend12 0#12 = hidigA (4 * k + m) := by
    rw [hu0x14, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 48 0x00670023#32 (rs1 := .x14) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hse0]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hst2 := symRun_reloc usS49 usI49 (CodeAt.sub codeAt_us 49 3 (by decide)) u1 hpc1 trivial
  set v := usS49.res.st.toState u1 (usS49.res.pc.eval u1 + (pcU 49 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x10, .x14] u1 v := SymState.regsPreserved usP49 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM49 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b0 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hx14n : BitVec.ofNat 64 (0x4900 + 4 * k + m) + 1#64 = BitVec.ofNat 64 (0x4900 + 4 * k + (m + 1)) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ((hr0.sigCat hr1).sigCat hr2).mono (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS49.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x14 (by decide), h14,
      hu1 .x7 (by decide), h7, hx14n]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 0x4900 + 4 * k + (m + 1) = 0x4900 + 4 * k + 4 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (0x4900 + 4 * k + (m + 1)) ≠ BitVec.ofNat 64 (0x4900 + 4 * k + 4) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x11 (by decide), hu1 .x11 (by decide), h11]
  · rw [hr2 .x7 (by decide), hu1 .x7 (by decide), h7]
  · simp only [hv, SymState.toState_getReg, usS49.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x11 (by decide), h11]
    rw [rv64_divu_ofNat' _ _ hcm hB0 hBlt, Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS49.res, RegFile.get, E.eval, BinOp.eval, hu1 .x14 (by decide), h14,
      hx14n]
  · rw [hr2 .x21 (by decide), hu1 .x21 (by decide), h21]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat
        (lt_of_lt_of_le (Nat.mod_lt _ hB0) (by rcases hB with h | h <;> rw [h] <;> norm_num)), hc]
      exact (hdig_chunk V k m hk hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · exact SqAt.of_getMem hsq (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · exact CtrsAt.of_getMem hct (fun a h1 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · have hfr0 := hfr.step (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49c8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step (c := [.x10, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop (s0 : MachineState) (V k c : Nat) (ls : List Nat)
    (hk : k < 44) (hc : c = (V / cpre k) % crad k ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 47 → SplitInv s0 V k c m ls u →
      ∃ v, Steps verifyImage u (5 * n) (11 * n) v ∧ v.pc = pcU 52 ∧ SplitInv s0 V k c 4 ls v ∧
        RegsPreserved [.x6, .x10, .x14] u v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_split_iter s0 V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1, hr1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

theorem bv_ofNat_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

/-- Radix selection of chunk `k` (`pcU 39 .. pcU 45`): `a1 = crad k`, `a0 = crad k ^ 4`. -/
theorem us_rdx (s0 : MachineState) (k : Nat) (hk : k < 44) (u : MachineState) (hpc : u.pc = pcU 39)
    (h21 : u.getReg .x21 = BitVec.ofNat 64 (44 - k)) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u (if k < 3 then 6 else 5) (if k < 3 then 12 else 11) v ∧ v.pc = pcU 45 ∧
      v.getReg .x11 = BitVec.ofNat 64 (crad k) ∧ v.getReg .x10 = BitVec.ofNat 64 (crad k ^ 4) ∧
      RegsPreserved [.x6, .x10, .x11] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS39 usI39 (CodeAt.sub codeAt_us 39 3 (by decide)) u hpc trivial
  set u0 := usS39.res.st.toState u (usS39.res.pc.eval u + (pcU 39 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6, .x11] u u0 := SymState.regsPreserved usP39 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM39 u _
  have hfr0 := hfr.step (c := [.x6, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsl : BitVec.ult (BitVec.ofNat 64 (44 - k)) 42#64 = decide (3 ≤ k) := by
    rw [show (42#64 : Word) = BitVec.ofNat 64 42 from rfl, bv_ult_ofNat (by omega) (by norm_num)]
    by_cases h : 3 ≤ k
    · rw [decide_eq_true (by omega : 44 - k < 42), decide_eq_true h]
    · rw [decide_eq_false (by omega : ¬ 44 - k < 42), decide_eq_false h]
  by_cases h3 : k < 3
  · have hu0pc : u0.pc = pcU 42 := by
      simp only [hu0, SymState.toState_pc, usS39.res, E.eval, CmpOp.eval, BinOp.eval, h21, hsl,
        decide_eq_false (by omega : ¬ 3 ≤ k)]
      decide
    have hst1 := symRun_reloc usS42 usI42 (CodeAt.sub codeAt_us 42 3 (by decide)) u0 hu0pc trivial
    set v := usS42.res.st.toState u0 (usS42.res.pc.eval u0 + (pcU 42 - 0x1000#64)) with hv
    have hr1 : RegsPreserved [.x10, .x11] u0 v := SymState.regsPreserved usP42 u0 _
    have hm1 : ∀ a, v.getMem a = u0.getMem a := SymState.memEq_of_nil usM42 u0 _
    have hB : crad k = 141 := by unfold crad; rw [if_pos h3]
    refine ⟨v, Steps.of_eq (hst0.trans hst1) (by rw [if_pos h3]; rfl) (by rw [if_pos h3]; rfl), ?_, ?_, ?_,
      (hr0.sigCat hr1).mono (by decide), fun a => (hm1 a).trans (hm0 a),
      hfr0.step (c := [.x10, .x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩
    · simp only [hv, SymState.toState_pc, usS42.res, E.eval]; decide
    · simp only [hv, SymState.toState_getReg, usS42.res, RegFile.get, E.eval, hB] <;> try rfl
    · simp only [hv, SymState.toState_getReg, usS42.res, RegFile.get, E.eval, BinOp.eval, hB] <;> decide
  · have hu0pc : u0.pc = pcU 43 := by
      simp only [hu0, SymState.toState_pc, usS39.res, E.eval, CmpOp.eval, BinOp.eval, h21, hsl,
        decide_eq_true (by omega : 3 ≤ k)]
      decide
    have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 67 := by
      simp only [hu0, SymState.toState_getReg, usS39.res, RegFile.get, E.eval] <;> try rfl
    have hst1 := symRun_reloc usS43 usI43 (CodeAt.sub codeAt_us 43 2 (by decide)) u0 hu0pc trivial
    set v := usS43.res.st.toState u0 (usS43.res.pc.eval u0 + (pcU 43 - 0x1000#64)) with hv
    have hr1 : RegsPreserved [.x10] u0 v := SymState.regsPreserved usP43 u0 _
    have hm1 : ∀ a, v.getMem a = u0.getMem a := SymState.memEq_of_nil usM43 u0 _
    have hB : crad k = 67 := by unfold crad; rw [if_neg h3]
    refine ⟨v, Steps.of_eq (hst0.trans hst1) (by rw [if_neg h3]; rfl) (by rw [if_neg h3]; rfl), ?_, ?_, ?_,
      (hr0.sigCat hr1).mono (by decide), fun a => (hm1 a).trans (hm0 a),
      hfr0.step (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩
    · simp only [hv, SymState.toState_pc, usS43.res, E.eval]; decide
    · rw [hr1 .x11 (by decide), hu0x11, hB]
    · simp only [hv, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, BinOp.eval, hu0x11, hB,
        bv_ofNat_mul] <;> decide

/-- Registers one chunk iteration may clobber (`s1`, `s3`, `s4` are kept). -/
def chunkClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x21, .x28, .x29]

theorem us_chunk_iter (s0 : MachineState) (V k : Nat) (hk : k < 44)
    (u : MachineState) (hpc : u.pc = pcU 39) (hinv : ChunkInv s0 V k u) :
    ∃ v, Steps verifyImage u (if k < 3 then 339 else 338) (if k < 3 then 597 else 596) v ∧
      v.pc = (if k + 1 = 44 then pcU 54 else pcU 39) ∧ ChunkInv s0 V (k + 1) v ∧ RegsPreserved chunkClob u v := by
  obtain ⟨h14, h21, ⟨ls, hlen, hok, hla, hval⟩, hhd, hsq, hct, hfr⟩ := hinv
  have hB := crad_cases k
  have hD0 : 0 < crad k ^ 4 := pow_pos (crad_pos k) 4
  have hD : crad k ^ 4 ≤ 2 ^ 32 := by rcases hB with h | h <;> rw [h] <;> norm_num
  obtain ⟨u0, hs0, hpc0, h011, h010, hr0, hm0, hfr0⟩ := us_rdx s0 k hk u hpc h21 hfr
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 45 0xf19ff0ef#32 0x1fff18#21 rfl rfl
    (by decide) (by norm_num) u0 hpc0 hfr0 (crad k ^ 4) hD0 hD ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) h010
  have hst2 := symRun_reloc usS46 usI46 (CodeAt.sub codeAt_us 46 1 (by decide)) u1 hpc1 trivial
  set u2 := usS46.res.st.toState u1 (usS46.res.pc.eval u1 + (pcU 46 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x7] u1 u2 := SymState.regsPreserved usP46 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM46 u1 _
  have hu2pc : u2.pc = pcU 47 := by simp only [hu2, SymState.toState_pc, usS46.res, E.eval]; decide
  have hu1x14 : u1.getReg .x14 = BitVec.ofNat 64 (0x4900 + 4 * k) := by
    rw [hr1 .x14 (by decide), hr0 .x14 (by decide), h14]
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / cpre k) % crad k ^ 4 with hc
  have hm01 : ∀ a : Word, (a.toNat < 0x4800 ∨ 0x4898 ≤ a.toNat) → u2.getMem a = u.getMem a :=
    fun a ha => by rw [hm2, hm1 a ha, hm0]
  have hsplit : SplitInv s0 V k c 0 (FracCodec.divModLimbs32 (crad k ^ 4) ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr2 .x11 (by decide), hr1 .x11 (by decide), h011]
    · simp only [hu2, SymState.toState_getReg, usS46.res, RegFile.get, E.eval, BinOp.eval, hu1x14]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, pow_zero, Nat.div_one]
    · rw [hr2 .x14 (by decide), hu1x14, Nat.add_zero]
    · rw [hr2 .x21 (by decide), hr1 .x21 (by decide), hr0 .x21 (by decide), h21]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · exact HidigAt.of_getMem (by omega) hhd (fun a h1 _ => hm01 a (Or.inr (by omega)))
    · exact SqAt.of_getMem hsq (fun a h1 _ => hm01 a (Or.inr (by omega)))
    · exact CtrsAt.of_getMem hct (fun a h1 => hm01 a (Or.inl (by omega)))
    · exact hfr1.step (c := [.x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, ⟨h311, h37, h310, h314, h321, hla3, hhd3, hsq3, hct3, hfr3⟩, hr3⟩ :=
    us_split_loop s0 V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS52 usI52 (CodeAt.sub codeAt_us 52 2 (by decide)) u3 hpc3 trivial
  set v := usS52.res.st.toState u3 (usS52.res.pc.eval u3 + (pcU 52 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x21] u3 v := SymState.regsPreserved usP52 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM52 u3 _
  have hk1bv : BitVec.ofNat 64 (44 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (44 - (k + 1)) := by
    rw [show 44 - k = (44 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hs0.trans hs1).trans hst2).trans hs3).trans hst4)
      (by split_ifs <;> rfl) (by split_ifs <;> rfl), ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [hv, SymState.toState_pc, usS52.res, E.eval, CmpOp.eval, BinOp.eval, h321, hk1bv]
    by_cases h0 : k + 1 = 44
    · rw [if_pos h0, show 44 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (44 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x14 (by decide), h314, show 0x4900 + 4 * k + 4 = 0x4900 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS52.res, RegFile.get, E.eval, BinOp.eval, h321, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 hD hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul, cpre_succ]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [getByte_congr hm4]; exact hsq3 l hl
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step (c := [.x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  · exact (((((hr0.sigCat hr1).sigCat hr2).sigCat hr3).sigCat hr4)).mono (by decide)

theorem us_chunk_loop (s0 : MachineState) (V : Nat) :
    ∀ m k, k + m = 44 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 39 → ChunkInv s0 V k u →
      ∃ v, Steps verifyImage u (338 * m + (3 - min k 3)) (596 * m + (3 - min k 3)) v ∧ v.pc = pcU 54 ∧
        ChunkInv s0 V 44 v ∧ RegsPreserved chunkClob u v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_chunk_iter s0 V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 44 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      refine ⟨w1, Steps.of_eq hs1 ?_ ?_, hpc1, hinv1, hr1⟩ <;> split_ifs <;> omega
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      refine ⟨w2, Steps.of_eq (hs1.trans hs2) ?_ ?_, hpc2, hinv2, hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩
        <;> split_ifs <;> omega

theorem cpre_44 : cpre 44 = smallRadices.prod := by
  unfold cpre; rw [if_neg (by norm_num), smallRadices_prod, hiProd_176, ← Nat.mul_assoc]

/-- Phase 3: `us_B37`, then the `44` chunks. -/
theorem us_chunks (s0 : MachineState) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 37)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP))
    (hsq : SqAt u V) (hct : CtrsAt u V) (h19 : u.getReg .x19 = BitVec.ofNat 64 0x4900) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 14877 26229 v ∧ v.pc = pcU 54 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 176 ∧ SqAt v V ∧ CtrsAt v V ∧ v.getReg .x21 = 0#64 ∧
      RegsPreserved chunkClob u v ∧ UsFrame s0 v := by
  obtain ⟨ls2, hlen2, hok2, hla2, hval2⟩ := hls
  have hst3 := symRun_reloc usS37 usI37 (CodeAt.sub codeAt_us 37 2 (by decide)) u hpc trivial
  set t3 := usS37.res.st.toState u (usS37.res.pc.eval u + (pcU 37 - 0x1000#64)) with ht3
  have hr3 : RegsPreserved [.x14, .x21] u t3 := SymState.regsPreserved usP37 u _
  have hm3 : ∀ a, t3.getMem a = u.getMem a := SymState.memEq_of_nil usM37 u _
  have hpc3 : t3.pc = pcU 39 := by simp only [ht3, SymState.toState_pc, usS37.res, E.eval]; decide
  have hinv3 : ChunkInv s0 V 0 t3 := by
    refine ⟨?_, ?_, ⟨ls2, hlen2, hok2, LimbsAt.of_getMem hla2 (fun a _ _ => hm3 a), ?_⟩, fun j hj => by omega,
      fun l hl => by rw [getByte_congr hm3]; exact hsq l hl,
      fun l hl => by rw [hm3]; exact hct l hl,
      hfr.step (c := [.x14, .x21]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    · simp only [ht3, SymState.toState_getReg, usS37.res, RegFile.get, E.eval, h19]
    · simp only [ht3, SymState.toState_getReg, usS37.res, RegFile.get, E.eval] <;> try rfl
    · rw [hval2]; simp [cpre]
  obtain ⟨v, hs4, hpc4, ⟨_, h21, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd4, hsq4, hct4, hfr4⟩, hr4⟩ :=
    us_chunk_loop s0 V 44 0 rfl (by norm_num) t3 hpc3 hinv3
  refine ⟨v, Steps.of_eq (hst3.trans hs4) rfl rfl, hpc4, ⟨ls4, hlen4, hok4, hla4, by rw [hval4, cpre_44]⟩,
    fun j hj => hhd4 j (by omega), hsq4, hct4, by rw [h21],
    (hr3.sigCat hr4).mono (by decide), hfr4⟩

/-! ### Phase 4: OR the final quotient into `s5` (`2 + 19 × 4 + 1` steps) -/

/-- Dword `j` of `LIMBS` (limbs `2j`, `2j + 1`). -/
def limbDw (j : Nat) : Word := BitVec.ofNat 64 (0x4800 + 8 * j)

theorem limbDw_toNat {j : Nat} (hj : j < 32) : (limbDw j).toNat = 0x4800 + 8 * j := by
  unfold limbDw; rw [bv_ofNat_toNat_of_lt (by omega)]

def ZqInv (s0 base : MachineState) (F : Word) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + 8 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 0x5098 ∧
  (u.getReg .x21 = 0#64 ↔ F = 0#64 ∧ ∀ j < k, base.getMem (limbDw j) = 0#64) ∧
  (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (F : Word) (k : Nat) (hk : k < 19) (u : MachineState)
    (hpc : u.pc = pcU 56) (hinv : ZqInv s0 base F k u) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = (if k + 1 = 19 then pcU 60 else pcU 56) ∧
      ZqInv s0 base F (k + 1) v ∧ RegsPreserved [.x5, .x21, .x28] u v := by
  obtain ⟨h5, h6, h21, hmb, hfr⟩ := hinv
  have hA : BitVec.ofNat 64 (0x5000 + 8 * k) + 0xfffffffffffff800#64 = limbDw k := by
    rw [show (0xfffffffffffff800#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2048) from rfl,
      bv_ofNat_add_neg_nat (by omega) (by omega)]; unfold limbDw; exact congrArg (BitVec.ofNat 64) (by omega)
  have hobl : usS56.res.obligs u := by
    simp only [Result.obligs, usS56.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, hA]
    exact accessValid_of_nat _ 8 (by rw [limbDw_toNat (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [limbDw_toNat (by omega)]; omega)
  have hst := symRun_reloc usS56 usI56 (CodeAt.sub codeAt_us 56 4 (by decide)) u hpc hobl
  set v := usS56.res.st.toState u (usS56.res.pc.eval u + (pcU 56 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x5, .x21, .x28] u v := SymState.regsPreserved usP56 u _
  have hm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil usM56 u _
  refine ⟨v, hst, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hr⟩
  · simp only [hv, SymState.toState_pc, usS56.res, E.eval, CmpOp.eval, BinOp.eval, h5, h6]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    by_cases h0 : k + 1 = 19
    · rw [if_pos h0, show 0x5000 + 8 * k + 8 = 0x5098 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (0x5000 + 8 * k + 8) ≠ BitVec.ofNat 64 0x5098 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS56.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 0x5000 + 8 * k + 8 = 0x5000 + 8 * (k + 1) by ring]
  · rw [hr .x6 (by decide), h6]
  · simp only [hv, SymState.toState_getReg, usS56.res, RegFile.get, E.eval, BinOp.eval, h5, hA]
    rw [BitVec.or_eq_zero_iff, h21, hmb]
    constructor
    · rintro ⟨⟨hF, ha⟩, hb⟩; refine ⟨hF, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact hb
      · exact ha j (by omega)
    · rintro ⟨hF, h⟩; exact ⟨⟨hF, fun j hj => h j (by omega)⟩, h k (by omega)⟩
  · intro a; rw [hm, hmb]
  · exact hfr.step (c := [.x5, .x21, .x28]) (by decide) (by decide) hr (fun a _ => hm a)

theorem us_zq_loop (s0 base : MachineState) (F : Word) :
    ∀ m k, k + m = 19 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 56 → ZqInv s0 base F k u →
      ∃ v, Steps verifyImage u (4 * m) (4 * m) v ∧ v.pc = pcU 60 ∧ ZqInv s0 base F 19 v ∧
        RegsPreserved [.x5, .x21, .x28] u v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_zq_iter s0 base F k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 19 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1, hr1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2, hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

/-- A `LIMBS` dword is zero iff both of its limbs are. -/
theorem limbDw_zero_iff (u : MachineState) {j : Nat} (hj : j < 19) :
    u.getMem (limbDw j) = 0#64 ↔ u.getWord32 (limbA (2 * j)) = 0#32 ∧ u.getWord32 (limbA (2 * j + 1)) = 0#32 := by
  have ha : ∀ i, i / 2 = j → i < 38 → alignToDword (limbA i) = limbDw j := by
    intro i hi hi38
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), limbDw_toNat (by omega)]; omega
  have hb0 : byteOffset (limbA (2 * j)) / 4 = 0 := by rw [byteOffset_eq, limbA_toNat (by omega)]; omega
  have hb1 : byteOffset (limbA (2 * j + 1)) / 4 = 1 := by rw [byteOffset_eq, limbA_toNat (by omega)]; omega
  unfold MachineState.getWord32
  rw [ha (2 * j) (by omega) (by omega), ha (2 * j + 1) (by omega) (by omega), hb0, hb1]
  generalize u.getMem (limbDw j) = w
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi32 : i < 32
    · have := congrArg (fun x : BitVec 32 => x.getLsbD i) h0
      simp only [extractWord32_getLsbD, hi32, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add,
        BitVec.getLsbD_zero] at this
      simpa using this
    · have := congrArg (fun x : BitVec 32 => x.getLsbD (i - 32)) h1
      simp only [extractWord32_getLsbD, show i - 32 < 32 by omega, decide_true, Bool.true_and, Nat.one_mul,
        show 32 + (i - 32) = i by omega, BitVec.getLsbD_zero] at this
      simpa using this

theorem us_zq (s0 : MachineState) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (u : MachineState) (hpc : u.pc = pcU 54) (hla : LimbsAt u ls) (h21 : u.getReg .x21 = 0#64)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 79 79 v ∧ v.pc = pcU 61 ∧
      (v.getReg .x21 = 0#64 ↔ FracCodec.ofLimbs ls = 0) ∧
      v.getReg .x18 = BitVec.ofNat 64 1184 ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x18, .x21, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS54 usI54 (CodeAt.sub codeAt_us 54 2 (by decide)) u hpc trivial
  set u0 := usS54.res.st.toState u (usS54.res.pc.eval u + (pcU 54 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved usP54 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM54 u _
  have hu0pc : u0.pc = pcU 56 := by simp only [hu0, SymState.toState_pc, usS54.res, E.eval]; decide
  have hinv0 : ZqInv s0 u 0#64 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS54.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS54.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr0 .x21 (by decide), h21]; exact ⟨fun h => ⟨h, fun j hj => by omega⟩, fun h => h.1⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h21', hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u 0#64 19 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS60 usI60 (CodeAt.sub codeAt_us 60 1 (by decide)) u1 hpc1 trivial
  set v := usS60.res.st.toState u1 (usS60.res.pc.eval u1 + (pcU 60 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved usP60 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM60 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, fun a => (hm2 a).trans (hmb a),
    ((hr0.sigCat hr1).sigCat hr2).mono (by decide),
    hfr1.step (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS60.res, E.eval]; decide
  · rw [hr2 .x21 (by decide), h21', ofLimbs_eq_zero_iff, hlen]
    unfold N_LIMBS
    constructor
    · rintro ⟨-, h⟩; intro i hi
      have hd := (limbDw_zero_iff u (j := i / 2) (by omega)).mp (h (i / 2) (by omega))
      rw [← hla i (by unfold N_LIMBS; omega)]
      rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
      · rw [show 2 * q / 2 = q by omega] at hd; simp [hd.1]
      · rw [show (2 * q + 1) / 2 = q by omega] at hd; simp [hd.2]
    · intro h; refine ⟨rfl, fun j hj => (limbDw_zero_iff u hj).mpr ⟨?_, ?_⟩⟩
      · apply BitVec.eq_of_toNat_eq; rw [hla (2 * j) (by unfold N_LIMBS; omega), h (2 * j) (by omega)] <;> rfl
      · apply BitVec.eq_of_toNat_eq; rw [hla (2 * j + 1) (by unfold N_LIMBS; omega), h (2 * j + 1) (by omega)] <;> rfl
  · simp only [hv, SymState.toState_getReg, usS60.res, RegFile.get, E.eval] <;> try rfl

/-! ### Phase 5: the `181`-node wire walk (`12,458` steps) -/

/-- Wire node `i` rebuilt from signature bits and decoded `SMALL` digits (`R` = node `12`, carried `auth[l][0]`
    at `144, 153, 162, 172`, non-carried slots via `hdig`). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 12 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 12 then (sig.extractLsb' 2636 94).setWidth 129
  else if i < 141 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else match narrCarryLayer i with
  | some l => ofParts (sig.extractLsb' (wirePos i) (htCarryRawBits l)) (sqdig V l)
  | none => merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (hcount i))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧
  HidigAt u V 176 ∧ SqAt u V ∧ CtrsAt u V ∧ (∀ k < i, NarrAtVer u k (wireNode sig V k)) ∧ UsFrame s0 u

private theorem bv_beq_ofNat_eq' {i c : Nat} (hi : i < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 c) = decide (i = c) := by
  by_cases h : i = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hc] at this
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

/-- `neg t2, a1` as a shift amount: `(-n) mod 64 = 64 - n` for `1 ≤ n ≤ 64`. -/
theorem neg_mod64 (n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64) :
    (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  omega

theorem shl_shl_zero (x : Word) {a b : Nat} (h : 64 ≤ a + b) : (x <<< a) <<< b = 0#64 := by
  rw [← BitVec.shiftLeft_add]; exact BitVec.shiftLeft_eq_zero h

theorem shl_shr_cancel {s a : Nat} (hs : s * 2 ^ a < 2 ^ 64) :
    (BitVec.ofNat 64 s <<< a) >>> a = BitVec.ofNat 64 s := by
  apply BitVec.eq_of_toNat_eq
  have hs' : s < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hs
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hs', Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]

/-- Facts about the carried slot `141 + htAuthBase l` (`144, 153, 162, 172`). -/
theorem cy_slot (l : Nat) (hl : l < 4) :
    let i := 141 + htAuthBase l
    i < 181 ∧ narrCarryLayer i = some l ∧ wireNb i = htCarryRawBits l - 64 ∧ 44 ≤ wireNb i ∧ wireNb i ≤ 45 ∧
    BitVec.ofNat 64 (0x4900 + hcount i) - BitVec.ofNat 64 i = sqA l ∧
    BinOp.eval .add (BinOp.eval .sltu (BitVec.ofNat 64 i) 162#64) 44#64 = BitVec.ofNat 64 (wireNb i) ∧
    hcount (i + 1) = hcount i ∧ htCarrySqRadix l ≤ 65 := by
  interval_cases l <;> decide

theorem wireNb_bounds {i : Nat} (hi : i < 181) : 1 ≤ wireNb i ∧ wireNb i < 64 := by
  have hall : (List.range 181).all (fun k => decide (1 ≤ wireNb k ∧ wireNb k < 64)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

/-- Registers the walk head may clobber. -/
def walkClobPre : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x16, .x28, .x29]

/-- Walk head (`pcU 61 .. pcU 69 / 90`): first `64` bits of node `i` into `a4`; presets `a1 = 30`, `a6 = 0`. -/
theorem us_walk_pre (s0 : MachineState) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 61)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = (if i = 12 then pcU 90 else pcU 69) ∧
      v.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      v.getReg .x11 = BitVec.ofNat 64 30 ∧ v.getReg .x16 = 0#64 ∧
      RegsPreserved walkClobPre u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw : 64 ≤ wireW i := by unfold wireW; omega
  have hst0 := symRun_reloc usS61 usI61 (CodeAt.sub codeAt_us 61 2 (by decide)) u hpc trivial
  set u0 := usS61.res.st.toState u (usS61.res.pc.eval u + (pcU 61 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP61 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM61 u _
  have hu0pc : u0.pc = pcU 63 := by simp only [hu0, SymState.toState_pc, usS61.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu0, SymState.toState_getReg, usS61.res, RegFile.get, E.eval, h18]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu0, SymState.toState_getReg, usS61.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 sig hsig 63 0xe9dff0ef#32 0x1ffe9c#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega) hu0a0 hu0a1
  have hst2 := symRun_reloc usS64 usI64 (CodeAt.sub codeAt_us 64 5 (by decide)) u1 hpc1 trivial
  set v := usS64.res.st.toState u1 (usS64.res.pc.eval u1 + (pcU 64 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x11, .x14, .x16] u1 v := SymState.regsPreserved usP64 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM64 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    (((hr0.sigCat hr1).sigCat hr2).mono (by decide)), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step (c := [.x5, .x11, .x14, .x16]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS64.res, E.eval, CmpOp.eval, hu1x9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · simp only [hv, SymState.toState_getReg, usS64.res, RegFile.get, E.eval, hx12]
  · simp only [hv, SymState.toState_getReg, usS64.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, usS64.res, RegFile.get, E.eval] <;> try rfl

def wchk (i : Nat) : Nat :=
  if i = 144 then 2 else if i = 153 then 4 else if i = 162 then 6 else 8

/-- Carried-slot dispatch (`pcU 69 .. pcU 77`): branch to `us_cy` on `144, 153, 162, 172`. -/
theorem us_walk_disp (s0 : MachineState) (i : Nat) (hi : i < 181)
    (u : MachineState) (hpc : u.pc = pcU 69) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u (wchk i) (wchk i) v ∧
      v.pc = (if i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172 then pcU 84 else pcU 77) ∧
      RegsPreserved [.x5] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS69 usI69 (CodeAt.sub codeAt_us 69 2 (by decide)) u hpc trivial
  set u0 := usS69.res.st.toState u (usS69.res.pc.eval u + (pcU 69 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved usP69 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM69 u _
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases h144 : i = 144
  · subst h144
    refine ⟨u0, Steps.of_eq hst0 rfl rfl, ?_, hr0, hm0, hfr0⟩
    simp only [hu0, SymState.toState_pc, usS69.res, E.eval, CmpOp.eval, h9]; decide
  have hu0pc : u0.pc = pcU 71 := by
    simp only [hu0, SymState.toState_pc, usS69.res, E.eval, CmpOp.eval, h9,
      show (144#64 : Word) = BitVec.ofNat 64 144 from rfl, @bv_beq_ofNat_eq' i 144 (by omega) (by norm_num),
      h144, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc usS71 usI71 (CodeAt.sub codeAt_us 71 2 (by decide)) u0 hu0pc trivial
  set u1 := usS71.res.st.toState u0 (usS71.res.pc.eval u0 + (pcU 71 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 (SymState.regsPreserved usP71 u0 _)).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM71 u0 _ a).trans (hm0 a)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  by_cases h153 : i = 153
  · subst h153
    refine ⟨u1, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, hr1, hm1, hfr1⟩
    simp only [hu1, SymState.toState_pc, usS71.res, E.eval, CmpOp.eval, hu0x9]; decide
  have hu1pc : u1.pc = pcU 73 := by
    simp only [hu1, SymState.toState_pc, usS71.res, E.eval, CmpOp.eval, hu0x9,
      show (153#64 : Word) = BitVec.ofNat 64 153 from rfl, @bv_beq_ofNat_eq' i 153 (by omega) (by norm_num),
      h153, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc usS73 usI73 (CodeAt.sub codeAt_us 73 2 (by decide)) u1 hu1pc trivial
  set u2 := usS73.res.st.toState u1 (usS73.res.pc.eval u1 + (pcU 73 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5] u u2 := (RegsPreserved.sigCat hr1 (SymState.regsPreserved usP73 u1 _)).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM73 u1 _ a).trans (hm1 a)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  by_cases h162 : i = 162
  · subst h162
    refine ⟨u2, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, ?_, hr2, hm2, hfr2⟩
    simp only [hu2, SymState.toState_pc, usS73.res, E.eval, CmpOp.eval, hu1x9]; decide
  have hu2pc : u2.pc = pcU 75 := by
    simp only [hu2, SymState.toState_pc, usS73.res, E.eval, CmpOp.eval, hu1x9,
      show (162#64 : Word) = BitVec.ofNat 64 162 from rfl, @bv_beq_ofNat_eq' i 162 (by omega) (by norm_num),
      h162, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc usS75 usI75 (CodeAt.sub codeAt_us 75 2 (by decide)) u2 hu2pc trivial
  set u3 := usS75.res.st.toState u2 (usS75.res.pc.eval u2 + (pcU 75 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5] u u3 := (RegsPreserved.sigCat hr2 (SymState.regsPreserved usP75 u2 _)).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM75 u2 _ a).trans (hm2 a)
  have hfr3 := hfr.step (c := [.x5]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  by_cases h172 : i = 172
  · subst h172
    refine ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_, hr3, hm3, hfr3⟩
    simp only [hu3, SymState.toState_pc, usS75.res, E.eval, CmpOp.eval, hu2x9]; decide
  have hu3pc : u3.pc = pcU 77 := by
    simp only [hu3, SymState.toState_pc, usS75.res, E.eval, CmpOp.eval, hu2x9,
      show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, @bv_beq_ofNat_eq' i 172 (by omega) (by norm_num),
      h172, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  refine ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3)
    (by simp [usS69.res, usS71.res, usS73.res, usS75.res, wchk, h144, h153, h162])
    (by simp [usS69.res, usS71.res, usS73.res, usS75.res, wchk, h144, h153, h162]),
    by simp only [h144, h153, h162, h172, or_self, ↓reduceIte]; exact hu3pc, hr3, hm3, hfr3⟩

/-- Non-carried digit fetch (`pcU 77 .. pcU 90`): `a1 = wireNb i`, `a6 = HIDIG[hcount i]`, `s3++`. -/
theorem us_walk_lo (s0 : MachineState) (V i : Nat) (hi : i < 181) (hR : i ≠ 12) (hnc : narrCarryLayer i = none)
    (u : MachineState) (hpc : u.pc = pcU 77) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i)) (hhd : HidigAt u V 176) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 7 7 v ∧ v.pc = pcU 90 ∧
      v.getReg .x11 = BitVec.ofNat 64 (wireNb i) ∧ v.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount i)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      RegsPreserved [.x5, .x6, .x11, .x16, .x19] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hhc : hcount i < 176 := by
    have h1 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
    have h2 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
    have h3 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
    have h4 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
    unfold hcount; split_ifs <;> omega
  have hst0 := symRun_reloc usS77 usI77 (CodeAt.sub codeAt_us 77 4 (by decide)) u hpc trivial
  set u0 := usS77.res.st.toState u (usS77.res.pc.eval u + (pcU 77 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x11] u u0 := SymState.regsPreserved usP77 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM77 u _
  have hu0pc : u0.pc = pcU 81 := by simp only [hu0, SymState.toState_pc, usS77.res, E.eval]; decide
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, h9]
    exact kindNb_eval i (by omega) hR hnc
  have hu0x19 : u0.getReg .x19 = hidigA (hcount i) := by rw [hr0 .x19 (by decide), h19]; rfl
  obtain ⟨u1, hs1, hpc1, hx16, hr1, hm1⟩ := step_lbu codeAt_us 81 0x0009c803#32 (rd := .x16) (rs := .x19) rfl rfl
    (by decide) u0 hu0pc (by
      rw [hu0x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hd : u1.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx16, hu0x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt141 _ _) (by norm_num)), getByte_congr hm0]
    exact hhd (hcount i) hhc
  have hst2 := symRun_reloc usS82 usI82 (CodeAt.sub codeAt_us 82 2 (by decide)) u1 hpc1 trivial
  set v := usS82.res.st.toState u1 (usS82.res.pc.eval u1 + (pcU 82 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x19] u1 v := SymState.regsPreserved usP82 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM82 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    ((hr0.sigCat hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    ((hfr.step (c := [.x5, .x6, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step
      (c := [.x16]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step (c := [.x19]) (by decide) (by decide) hr2
      (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS82.res, E.eval]; decide
  · rw [hr2 .x11 (by decide), hr1 .x11 (by decide), hu0x11]
  · rw [hr2 .x16 (by decide), hd]
  · simp only [hv, SymState.toState_getReg, usS82.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ_nonCarried hR hnc, Nat.add_assoc]

/-- Carried-slot digit fetch (`pcU 84 .. pcU 90`): `a1 = wireNb i`, `a6 = sq_l << (64 - wireNb i)`. -/
theorem us_walk_cy (s0 : MachineState) (V l : Nat) (hl : l < 4)
    (u : MachineState) (hpc : u.pc = pcU 84) (h9 : u.getReg .x9 = BitVec.ofNat 64 (141 + htAuthBase l))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (141 + htAuthBase l))) (hsq : SqAt u V)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = pcU 90 ∧
      v.getReg .x11 = BitVec.ofNat 64 (wireNb (141 + htAuthBase l)) ∧
      v.getReg .x16 = BitVec.ofNat 64 (sqdig V l) <<< (64 - wireNb (141 + htAuthBase l)) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x16] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨hi181, hncl, hnbeq, hnb1, hnb2, haddr, hnbev, hhc, hsqr⟩ := cy_slot l hl
  have hst0 := symRun_reloc usS84 usI84 (CodeAt.sub codeAt_us 84 1 (by decide)) u hpc trivial
  set u0 := usS84.res.st.toState u (usS84.res.pc.eval u + (pcU 84 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved usP84 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM84 u _
  have hu0pc : u0.pc = pcU 85 := by simp only [hu0, SymState.toState_pc, usS84.res, E.eval]; decide
  have hu0x5 : u0.getReg .x5 = sqA l := by
    simp only [hu0, SymState.toState_getReg, usS84.res, RegFile.get, E.eval, BinOp.eval, h9, h19]
    exact haddr
  obtain ⟨u1, hs1, hpc1, hx16, hr1, hm1⟩ := step_lbu codeAt_us 85 0x0002c803#32 (rd := .x16) (rs := .x5) rfl rfl
    (by decide) u0 hu0pc (by
      rw [hu0x5]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat hl]; unfold MEMORY_BYTES; omega) (by omega))
  have hu1x16 : u1.getReg .x16 = BitVec.ofNat 64 (sqdig V l) := by
    rw [hx16, hu0x5]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    have hlt : sqdig V l < 65 := lt_of_lt_of_le (sqdig_lt V l) hsqr
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (by omega), getByte_congr hm0]
    exact hsq l hl
  have hst2 := symRun_reloc usS86 usI86 (CodeAt.sub codeAt_us 86 4 (by decide)) u1 hpc1 trivial
  set v := usS86.res.st.toState u1 (usS86.res.pc.eval u1 + (pcU 86 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x6, .x7, .x11, .x16] u1 v := SymState.regsPreserved usP86 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM86 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hshn : (0#64 - BitVec.ofNat 64 (wireNb (141 + htAuthBase l))).toNat % 64 = 64 - wireNb (141 + htAuthBase l) :=
    neg_mod64 _ (by omega) (by omega)
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_,
    ((hr0.sigCat hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    ((hfr.step (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step
      (c := [.x16]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step (c := [.x6, .x7, .x11, .x16]) (by decide)
      (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS86.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS86.res, RegFile.get, E.eval, hu1x9]; exact hnbev
  · simp only [hv, SymState.toState_getReg, usS86.res, RegFile.get, E.eval, hu1x9, hu1x16, hnbev]
    simp only [BinOp.eval, hshn]

/-- Registers the walk tail may clobber. -/
def walkClobTail : List Reg := [.x1, .x5, .x6, .x7, .x9, .x10, .x12, .x15, .x16, .x18, .x28, .x29]

/-- Walk tail (`pcU 90 .. pcU 103 / 61`): the second `get_bits`, the merge, `write_sig_node`, `s1++`. -/
theorem us_walk_tail (s0 : MachineState) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) (i nb : Nat)
    (hi : i < 181) (hnb1 : 1 ≤ nb) (hnb : nb < 64) (hpn : wirePos i + 64 + nb ≤ 23136)
    (u : MachineState) (hpc : u.pc = pcU 90) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i)) (h11 : u.getReg .x11 = BitVec.ofNat 64 nb)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 33 33 v ∧ v.pc = (if i + 1 < 181 then pcU 61 else pcU 103) ∧
      v.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i + nb + 64) ∧
      v.getMem (narrW i 0) = u.getReg .x14 ∧
      v.getMem (narrW i 8) = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) nb) ||| (u.getReg .x16 <<< nb) ∧
      v.getMem (narrW i 16) = u.getReg .x16 >>> (64 - nb) ∧
      RegsPreserved walkClobTail u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  have hst0 := symRun_reloc usS90 usI90 (CodeAt.sub codeAt_us 90 1 (by decide)) u hpc trivial
  set u0 := usS90.res.st.toState u (usS90.res.pc.eval u + (pcU 90 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP90 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM90 u _
  have hu0pc : u0.pc = pcU 91 := by simp only [hu0, SymState.toState_pc, usS90.res, E.eval]; decide
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, usS90.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 sig hsig 91 0xe2dff0ef#32 0x1ffe2c#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) nb hnb1 (by omega) (by omega) hu0x10 (by rw [hr0 .x11 (by decide), h11])
  have hu1 : ∀ r, r ∉ (.x10 :: .x1 :: getBitsClob) → u1.getReg r = u.getReg r :=
    fun r hr => (hr1 r (fun h => hr (List.mem_cons_of_mem _ h))).trans (hr0 r (fun h => hr (by simp at h; simp [h])))
  have hst2 := symRun_reloc usS92 usI92 (CodeAt.sub codeAt_us 92 7 (by decide)) u1 hpc1 trivial
  set u2 := usS92.res.st.toState u1 (usS92.res.pc.eval u1 + (pcU 92 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x6, .x7, .x10, .x15, .x16, .x18] u1 u2 := SymState.regsPreserved usP92 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM92 u1 _
  have hu2pc : u2.pc = pcU 99 := by simp only [hu2, SymState.toState_pc, usS92.res, E.eval]; decide
  have hsh : (BitVec.ofNat 64 nb).toNat % 64 = nb := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hshn : (0#64 - BitVec.ofNat 64 nb).toNat % 64 = 64 - nb := neg_mod64 nb hnb1 (by omega)
  have hx11 : u1.getReg .x11 = BitVec.ofNat 64 nb := by rw [hu1 .x11 (by decide), h11]
  have hx16 : u1.getReg .x16 = u.getReg .x16 := hu1 .x16 (by decide)
  have hfr2 := hfr1.step (c := [.x6, .x7, .x10, .x15, .x16, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, m0, m8, m16, hr3, hm3, hfr3⟩ := us_call_wsn_raw s0 99 0xba1ff0ef#32 0x1ffba0#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 i (by unfold N_NARR; omega)
    (by simp only [hu2, SymState.toState_getReg, usS92.res, RegFile.get, E.eval]; rw [hu1 .x9 (by decide), h9])
    (u.getReg .x14) (BitVec.ofNat 64 (sigWin sig (wirePos i + 64) nb) ||| (u.getReg .x16 <<< nb))
    (u.getReg .x16 >>> (64 - nb))
    (by rw [hr2 .x14 (by decide), hu1 .x14 (by decide)])
    (by simp only [hu2, SymState.toState_getReg, usS92.res, RegFile.get, E.eval, BinOp.eval, hx12, hx11, hx16, hsh])
    (by simp only [hu2, SymState.toState_getReg, usS92.res, RegFile.get, E.eval, BinOp.eval, hx11, hx16, hshn])
  have hst4 := symRun_reloc usS100 usI100 (CodeAt.sub codeAt_us 100 3 (by decide)) u3 hpc3 trivial
  set v := usS100.res.st.toState u3 (usS100.res.pc.eval u3 + (pcU 100 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x5, .x9] u3 v := SymState.regsPreserved usP100 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM100 u3 _
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hu1 .x9 (by decide), h9]
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) 181#64 = decide (i + 1 < 181) := by
    rw [show (181#64 : Word) = BitVec.ofNat 64 181 from rfl, bv_ult_ofNat (by omega) (by norm_num)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_,
    by rw [hm4, m0], by rw [hm4, m8], by rw [hm4, m16], ?_, ?_,
    hfr3.step (c := [.x5, .x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, usS100.res, E.eval, CmpOp.eval, BinOp.eval, hu3x9, hi1, hult]
    by_cases h : i + 1 < 181
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS100.res, RegFile.get, E.eval, BinOp.eval, hu3x9, hi1]
  · rw [hr4 .x18 (by decide), hr3 .x18 (by decide)]
    simp only [hu2, SymState.toState_getReg, usS92.res, RegFile.get, E.eval, BinOp.eval, hx11,
      hu1 .x18 (by decide), h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, bv_ofNat_add]
  · exact ((((hr0.sigCat hr1).sigCat hr2).sigCat hr3).sigCat hr4).mono (by decide)
  · intro a ha
    rw [hm4, hm3 a ha, hm2, hm1, hm0]

/-- Cost of walk iteration `i`. -/
def wcost (i : Nat) : Nat :=
  if i = 12 then 54 else if i = 144 then 62 else if i = 153 then 64
  else if i = 162 then 66 else if i = 172 then 68 else 69

/-- Registers one walk iteration may clobber (`s4`, `s5` are kept). -/
def walkClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

theorem us_walk_iter (s0 : MachineState) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) (V i : Nat)
    (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 61) (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 181 then pcU 61 else pcU 103) ∧
      WalkInv s0 sig V (i + 1) v ∧ RegsPreserved walkClob u v := by
  obtain ⟨h9, h18, h19, hhd, hsq, hct, hn, hfr⟩ := hinv
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  obtain ⟨hnb1, hnb64⟩ := wireNb_bounds hi
  obtain ⟨u1, hs1, hpc1, h114, h111, h116, hr1, hm1, hfr1⟩ := us_walk_pre s0 sig hsig i hi u hpc h9 h18 hfr
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans h18
  have hu1x19 : u1.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr1 .x19 (by decide)).trans h19
  have hhd1 : HidigAt u1 V 176 := fun j hj => by rw [getByte_congr hm1]; exact hhd j hj
  have hsq1 : SqAt u1 V := fun l hl => by rw [getByte_congr hm1]; exact hsq l hl
  -- Reach `us_m` (`pcU 90`) with `a1 = wireNb i` and the hi word `a6 = hd`.
  have hmid : ∃ u2 k hd, Steps verifyImage u1 k k u2 ∧ 21 + k + 33 = wcost i ∧ u2.pc = pcU 90 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      u2.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧ u2.getReg .x11 = BitVec.ofNat 64 (wireNb i) ∧
      u2.getReg .x16 = hd ∧ u2.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      (∀ st : MachineState, st.getMem (narrW i 0) = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) →
        st.getMem (narrW i 8) = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) ||| (hd <<< wireNb i) →
        st.getMem (narrW i 16) = hd >>> (64 - wireNb i) → NarrAtVer st i (wireNode sig V i)) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x16, .x19] u1 u2 ∧ (∀ a, u2.getMem a = u1.getMem a) ∧
      UsFrame s0 u2 := by
    by_cases h12 : i = 12
    · subst h12
      rw [if_pos rfl] at hpc1
      have hrr := rNode_regs sig 2636
      refine ⟨u1, 0, 0#64, Steps.refl _, by decide, hpc1, hu1x9, h114, hu1x18, by rw [h111]; rfl, h116,
        by rw [hu1x19]; rfl, ?_, fun _ _ => rfl, fun _ => rfl, hfr1⟩
      intro st e0 e8 e16
      unfold NarrAtVer wireNode
      simp only [show narrCarryLayer 12 = none by decide, show ¬ 12 < 12 by decide, ↓reduceIte]
      rw [show wirePos 12 = 2636 by decide] at e0 e8
      rw [BitVec.zero_shiftLeft, BitVec.or_zero, show wireNb 12 = 30 from rfl] at e8
      rw [BitVec.zero_ushiftRight] at e16
      exact ⟨by rw [e0, ← hrr.1], by rw [e8, ← hrr.2.1], by rw [e16, ← hrr.2.2]⟩
    rw [if_neg h12] at hpc1
    obtain ⟨u3, hs3, hpc3, hr3, hm3, hfr3⟩ := us_walk_disp s0 i hi u1 hpc1 hu1x9 hfr1
    have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans hu1x9
    have hu3x14 := (hr3 .x14 (by decide)).trans h114
    have hu3x18 := (hr3 .x18 (by decide)).trans hu1x18
    have hu3x19 := (hr3 .x19 (by decide)).trans hu1x19
    by_cases hcy : i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172
    · rw [if_pos hcy] at hpc3
      obtain ⟨l, hl, hil⟩ : ∃ l, l < 4 ∧ i = 141 + htAuthBase l := by
        rcases hcy with h | h | h | h
        · exact ⟨0, by norm_num, by rw [h]; decide⟩
        · exact ⟨1, by norm_num, by rw [h]; decide⟩
        · exact ⟨2, by norm_num, by rw [h]; decide⟩
        · exact ⟨3, by norm_num, by rw [h]; decide⟩
      obtain ⟨_, hncl, hnbeq, hnbl, hnbh, _, _, hhc, hsqr⟩ := cy_slot l hl
      rw [← hil] at hncl hnbeq hnbl hnbh hhc
      obtain ⟨u4, hs4, hpc4, h411, h416, hr4, hm4, hfr4⟩ := us_walk_cy s0 V l hl u3 hpc3 (by rw [hu3x9, hil])
        (by rw [hu3x19, hil]) (fun l' hl' => by rw [getByte_congr hm3]; exact hsq1 l' hl') hfr3
      rw [← hil] at h411 h416
      have hk : 21 + (wchk i + 6) + 33 = wcost i := by
        rcases hcy with h | h | h | h <;> subst h <;> decide
      refine ⟨u4, wchk i + 6, BitVec.ofNat 64 (sqdig V l) <<< (64 - wireNb i), Steps.of_eq (hs3.trans hs4) rfl rfl,
        hk, hpc4, (hr4 .x9 (by decide)).trans hu3x9, (hr4 .x14 (by decide)).trans hu3x14,
        (hr4 .x18 (by decide)).trans hu3x18, h411, h416,
        by rw [hr4 .x19 (by decide), hu3x19, hhc], ?_, (hr3.sigCat hr4).mono (by decide),
        fun a => (hm4 a).trans (hm3 a), hfr4⟩
      intro st e0 e8 e16
      have hcr := carriedNode_regs sig l (wirePos i) (sqdig V l) (sqdig_lt V l)
      have hge : 141 ≤ i := by rw [hil]; omega
      unfold NarrAtVer wireNode
      simp only [show ¬ i < 12 by omega, show i ≠ 12 by omega, show ¬ i < 141 by omega, ↓reduceIte, hncl]
      rw [shl_shl_zero (BitVec.ofNat 64 (sqdig V l)) (a := 64 - wireNb i) (b := wireNb i) (by omega),
        BitVec.or_zero, hnbeq] at e8
      have hpow : 2 ^ (64 - wireNb i) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsq65 : sqdig V l < 65 := lt_of_lt_of_le (sqdig_lt V l) hsqr
      have hbound : sqdig V l * 2 ^ (64 - wireNb i) < 2 ^ 64 :=
        calc sqdig V l * 2 ^ (64 - wireNb i) ≤ 64 * 2 ^ 20 := Nat.mul_le_mul (by omega) hpow
          _ < 2 ^ 64 := by norm_num
      rw [shl_shr_cancel hbound] at e16
      exact ⟨by rw [e0, ← hcr.1], by rw [e8, ← hcr.2.1], by rw [e16, ← hcr.2.2]⟩
    · rw [if_neg hcy] at hpc3
      simp only [not_or] at hcy
      obtain ⟨h144, h153, h162, h172⟩ := hcy
      have hnc : narrCarryLayer i = none := by
        unfold narrCarryLayer; split_ifs with h141
        · rfl
        · unfold merkleCarryLayer; split <;> first | rfl | omega
      obtain ⟨u4, hs4, hpc4, h411, h416, h419, hr4, hm4, hfr4⟩ := us_walk_lo s0 V i hi h12 hnc u3 hpc3 hu3x9 hu3x19
        (fun j hj => by rw [getByte_congr hm3]; exact hhd1 j hj) hfr3
      refine ⟨u4, wchk i + 7, BitVec.ofNat 64 (hdig V (hcount i)), Steps.of_eq (hs3.trans hs4) rfl rfl,
        by simp [wchk, wcost, h12, h144, h153, h162, h172], hpc4, (hr4 .x9 (by decide)).trans hu3x9,
        (hr4 .x14 (by decide)).trans hu3x14, (hr4 .x18 (by decide)).trans hu3x18, h411, h416, h419, ?_,
        (hr3.sigCat hr4).mono (by decide), fun a => (hm4 a).trans (hm3 a), hfr4⟩
      intro st e0 e8 e16
      unfold NarrAtVer; rw [hnc]
      unfold wireNode
      by_cases h12' : i < 12
      · have hc : hcount i = i := by unfold hcount; split_ifs <;> omega
        have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos h12']
        have hr := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt141 V i) (by norm_num))
        rw [if_pos h12']; rw [hnb, hc] at e8 e16
        exact ⟨e0.trans hr.1.symm, e8.trans hr.2.1.symm, e16.trans hr.2.2.symm⟩
      · by_cases h141 : i < 141
        · have hc : hcount i = i - 1 := by unfold hcount; split_ifs <;> omega
          have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg h12', if_neg h12, if_pos h141]
          have hd128 : hdig V (i - 1) < 128 := by
            have := hdig_lt V (i - 1); unfold hiRad at this; rw [if_neg (by omega)] at this; omega
          have hr := node122_regs sig (wirePos i) (hdig V (i - 1)) hd128
          rw [if_neg h12', if_neg h12, if_pos h141]; rw [hnb, hc] at e8 e16
          exact ⟨e0.trans hr.1.symm, e8.trans hr.2.1.symm, e16.trans hr.2.2.symm⟩
        · have hnb : wireNb i = 57 := by
            unfold wireNb; rw [if_neg h12', if_neg h12, if_neg h141]
            have hmc : merkleCarryLayer (i - 141) = none := by
              unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
            unfold merkleRawBits; rw [hmc]; rfl
          have hr := node121_regs sig (wirePos i) (hdig V (hcount i)) (lt_trans (hdig_lt141 V _) (by norm_num))
          rw [if_neg h12', if_neg h12, if_neg h141, hnc]; rw [hnb] at e8 e16
          exact ⟨e0.trans hr.1.symm, e8.trans hr.2.1.symm, e16.trans hr.2.2.symm⟩
  obtain ⟨u2, k, hd, hs2, hk, hpc2, h29, h214, h218, h211, h216, h219, hver, hr2, hm2, hfr2⟩ := hmid
  obtain ⟨v, hs5, hpc5, h59, h518, m0, m8, m16, hr5, hm5, hfr5⟩ := us_walk_tail s0 sig hsig i (wireNb i) hi hnb1 hnb64
    (by rw [Nat.add_assoc, show 64 + wireNb i = wireW i from rfl, ← hp1]; exact hp2) u2 hpc2 h29 h218 h211 hfr2
  have hfar : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a :=
    fun a ha => by rw [hm5 a ha, hm2, hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs5) (by omega) (by omega), hpc5, ⟨h59, ?_, ?_, ?_, ?_, ?_, ?_, hfr5⟩,
    ((hr1.sigCat hr2).sigCat hr5).mono (by decide)⟩
  · rw [h518, show wirePos i + wireNb i + 64 = wirePos (i + 1) by rw [hp1]; unfold wireW; omega]
  · rw [hr5 .x19 (by decide), h219]
  · exact HidigAt.of_getMem le_rfl hhd (fun a h1 _ => hfar a (Or.inr (by omega)))
  · exact SqAt.of_getMem hsq (fun a h1 _ => hfar a (Or.inr (by omega)))
  · exact CtrsAt.of_getMem hct (fun a h1 => hfar a (Or.inl (by omega)))
  · intro k hk
    by_cases hki : k = i
    · subst hki; exact hver v (by rw [m0, h214]) (by rw [m8, h216]) (by rw [m16, h216])
    · have hklt : k < i := by omega
      have hsame : ∀ off < 24, v.getMem (narrW k off) = u.getMem (narrW k off) := fun off hoff =>
        hfar _ (by rw [narrW_toNat (by unfold N_NARR; omega) (by omega)]; omega)
      have hprev := hn k hklt
      unfold NarrAtVer at hprev ⊢
      cases hcl : narrCarryLayer k with
      | some l => rw [hcl] at hprev; exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
                         (hsame 16 (by norm_num)).trans hprev.2.2⟩
      | none => rw [hcl] at hprev; exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
                       (hsame 16 (by norm_num)).trans hprev.2.2⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => wcost k + wsum (k + 1) m

theorem us_walk_loop (s0 : MachineState) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ m k, k + m = 181 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 61 → WalkInv s0 sig V k u →
      ∃ v, Steps verifyImage u (wsum k m) (wsum k m) v ∧ v.pc = pcU 103 ∧ WalkInv s0 sig V 181 v ∧
        RegsPreserved walkClob u v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_walk_iter s0 sig hsig V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, Steps.of_eq hs1 (by simp [wsum]) (by simp [wsum]), hpc1, hinv1, hr1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by simp [wsum]) (by simp [wsum]), hpc2, hinv2,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

theorem wsum_walk : wsum 0 181 = 12458 := by decide +kernel

/-- Phase 5: the `181`-node walk from `us_walk` (`pcU 61`) to `pcU 103`. -/
theorem us_walk (s0 : MachineState) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 61) (h9 : u.getReg .x9 = BitVec.ofNat 64 0) (h18 : u.getReg .x18 = BitVec.ofNat 64 1184)
    (h19 : u.getReg .x19 = BitVec.ofNat 64 0x4900) (hhd : HidigAt u V 176) (hsq : SqAt u V)
    (hct : CtrsAt u V) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 12458 12458 v ∧ v.pc = pcU 103 ∧
      (∀ k < 181, NarrAtVer v k (wireNode sig V k)) ∧ CtrsAt v V ∧ RegsPreserved walkClob u v ∧ UsFrame s0 v := by
  have hinv0 : WalkInv s0 sig V 0 u :=
    ⟨h9, by rw [h18]; rfl, by rw [h19]; rfl, hhd, hsq, hct, fun k hk => by omega, hfr⟩
  obtain ⟨v, hs1, hpc1, ⟨_, _, _, _, _, hct1, hn1, hfr1⟩, hr1⟩ :=
    us_walk_loop s0 sig hsig V 181 0 rfl (by norm_num) u hpc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, hs1, hpc1, hn1, hct1, hr1, hfr1⟩

/-! ### Epilogue (`a0 = (s5 ≠ 0)`, `ra ← s4`, `ret`) -/

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra` is restored, `sp` is never written). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (u : MachineState) (hfr : UsFrame s0 u) (hpc : u.pc = pcU 103) :
    ∃ t, Steps verifyImage u 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      (u.getReg .x21 = 0#64 → t.getReg .x10 = 0#64) ∧ (u.getReg .x21 ≠ 0#64 → t.getReg .x10 = 1#64) ∧
      t.getReg .x1 = s0.getReg .x1 ∧ RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS103 usI103 (CodeAt.sub codeAt_us 103 2 (by decide)) u hpc trivial
  set w := usS103.res.st.toState u (usS103.res.pc.eval u + (pcU 103 - 0x1000#64)) with hw
  have hr0 : RegsPreserved [.x1, .x10] u w := SymState.regsPreserved usP103 u _
  have hm0 : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil usM103 u _
  have hwpc : w.pc = pcU 105 := by simp only [hw, SymState.toState_pc, usS103.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, usS103.res, RegFile.get, E.eval]; rw [hfr.ra]
  have hfrw := hfr.step (c := [.x1, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hret := Steps.of_ret codeAt_us 105 rfl w hwpc
  refine ⟨_, Steps.of_eq (hst0.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, fun a => by rw [MachineState.getMem_setPC, hm0]⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · intro h0; rw [MachineState.getReg_setPC]
    simp only [hw, SymState.toState_getReg, usS103.res, RegFile.get, E.eval, BinOp.eval, h0]; decide
  · intro h0; rw [MachineState.getReg_setPC]
    simp only [hw, SymState.toState_getReg, usS103.res, RegFile.get, E.eval, BinOp.eval]
    have hlt : BitVec.ult 0#64 (u.getReg .x21) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos (u.getReg .x21).toNat with hz | hz
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hz]; rfl)) h0
      · exact hz
    simp only [hlt, ↓reduceIte]; rfl
  · rw [MachineState.getReg_setPC, hw1]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hfrw.regs r hr

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1184).toNat = sig.toNat % 2 ^ 1184 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1184) : decodeSig sig = none := by
  unfold decodeSig; rw [extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

theorem merkleSmallIdx_eq {i : Nat} (hi1 : 141 ≤ i) (hi2 : i < 181) :
    merkleSmallIdx (i - 141) = match narrCarryLayer i with | some l => 4 + l | none => 8 + hcount i := by
  have hall : (List.range 40).all (fun k =>
      decide (merkleSmallIdx k = match narrCarryLayer (141 + k) with | some l => 4 + l | none => 8 + hcount (141 + k))) = true := by
    decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hall (i - 141) (List.mem_range.mpr (by omega)))
  simpa [show 141 + (i - 141) = i by omega] using hk

/-- A successful decode is exactly what `unpack_sig` computes: `SMALL` canonical, `NARR` holds `wireNode`
    in verify's `NarrSigAtVer` layout, and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.toNat % 2 ^ 1184 < smallRadices.prod ∧
    (∀ i < 181, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1184) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1184) / ctrProd l.val) % htMaxCtr l.val) := by
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1184 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  refine ⟨hlt, ?_, ?_⟩
  · intro i hi
    unfold wireNode
    by_cases h12 : i < 12
    · rw [if_pos h12]
      have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h12]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1184 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (8 + i) 0) = _
      rw [decode_small_hi V (by omega)]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 12
      · subst hR
        rw [if_neg h12, if_pos rfl, show narrNodeOf p 12 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h12, if_neg hR]
        by_cases h141 : i < 141
        · rw [if_pos h141]
          have hw : wirePos i = 2730 + 122 * (i - 13) := by unfold wirePos; rw [if_neg (by omega), if_pos h141]
          have e : narrNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2730 + 122 * (i - 13)) 122)
            ((FracCodec.decode smallRadices V).getD (20 + (i - 13)) 0) = _
          rw [show 20 + (i - 13) = 8 + (i - 1) by omega, decode_small_hi V (by omega), hw]
        · rw [if_neg h141]
          have hw : wirePos i = merkleBitOff (i - 141) := by unfold wirePos; rw [if_neg (by omega), if_neg h141]
          have e : narrNodeOf p i = p.merkle ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos hi]
          have hidx := merkleSmallIdx_eq (by omega) hi
          rw [e, hmk, hidx]
          cases hcL : narrCarryLayer i with
          | some l =>
            have hl : l < 4 := by
              unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL
              unfold merkleCarryLayer at hcL; split at hcL <;> (try cases hcL) <;> omega
            have hmc : merkleCarryLayer (i - 141) = some l := by
              unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
            have hrb : merkleRawBits (i - 141) = htCarryRawBits l := by unfold merkleRawBits; rw [hmc]
            dsimp only
            rw [decode_small_sq V hl, hw, hrb]
          | none =>
            have hmc : merkleCarryLayer (i - 141) = none := by
              unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
            have hrb : merkleRawBits (i - 141) = 121 := by unfold merkleRawBits; rw [hmc]; rfl
            have hhc : hcount i < 176 := by
              have h144 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              have h153 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              have h162 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              have h172 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              unfold hcount; split_ifs <;> omega
            dsimp only
            rw [decode_small_hi V hhc, hw, hrb]
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]


/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Steps / cycles of `unpack_sig` (one fixed path: accept and reject cost the same). -/
def US_STEPS : Nat := 29206
def US_CYCLES : Nat := 41716

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra`; `sp` is never used): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised, `unpack_sig` returns to `ra` with `a0 = 1` iff `decodeSig sig = none`;
    on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAtVer t p` and `CTRS[1 + l] = p.ctrsHt l`, in
    exactly `29,206` steps / `41,716` cycles (every path). -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAtVer t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1184 with hV
  obtain ⟨t1, hs1, hpc1, h9, hl1, hfr1⟩ := us_p1 s (by rw [hpc]; decide) sig hsig
  have hV1184 : V < 2 ^ 1184 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9, ⟨limbsOfNat 38 V, limbsOfNat_length 38 V, limbsOfNat_ok 38 V, hl1, ?_⟩, fun k hk => by omega, hfr1⟩
    rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1184 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
    simp [ctrProd]
  obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
  have h29 : t2.getReg .x9 = ctrS 4 := hinv2'.1
  obtain ⟨t3, hs3, hpc3, hls3, hsq3, hct3, h319, h39, hfr3⟩ := us_sq s V t2 hpc2 hinv2'
  obtain ⟨t4, hs4, hpc4, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd4, hsq4, hct4, h421, hr4, hfr4⟩ :=
    us_chunks s V t3 hpc3 hls3 hsq3 hct3 h319 hfr3
  obtain ⟨t5, hs5, hpc5, hz5, h518, hm5, hr5, hfr5⟩ := us_zq s ls4 hlen4 t4 hpc4 hla4 h421 hfr4
  obtain ⟨t6, hs6, hpc6, hn6, hct6, hr6, hfr6⟩ := us_walk s sig hsig V t5 hpc5
    (by rw [hr5 .x9 (by decide), hr4 .x9 (by decide), h39, h29]; decide) h518
    (by rw [hr5 .x19 (by decide), hr4 .x19 (by decide), h319])
    (fun j hj => by rw [getByte_congr hm5]; exact hhd4 j hj)
    (fun l hl => by rw [getByte_congr hm5]; exact hsq4 l hl)
    (fun l hl => by rw [hm5]; exact hct4 l hl) hfr5
  obtain ⟨t, hs7, hpc7, hok7, hfail7, hx1, hr7, hm7⟩ := us_epi s t6 hfr6 hpc6
  have hall := (((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7
  have h621 : t6.getReg .x21 = t5.getReg .x21 := hr6 .x21 (by decide)
  have hzero : FracCodec.ofLimbs ls4 = 0 ↔ V < smallRadices.prod := by
    rw [hval4, Nat.div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exfalso; have := FracCodec.prod_pos smallRadices_pos; omega
      · exact h
    · intro h; exact Or.inr h
  have hregs : RegsPreserved unpackSigClob s t := by
    intro r hr'
    by_cases e1 : r = .x1
    · subst e1; exact hx1
    · have hcl : usClob = .x1 :: unpackSigClob := rfl
      exact hr7 r (fun hm => hr' (by rw [hcl] at hm; exact (List.mem_cons.mp hm).resolve_left e1))
  have hmem : MemEqOutside (usMem (s.getReg .x2)) s t := fun a ha =>
    (hm7 a).trans (hfr6.mem a (fun rng hr => ha rng (List.mem_append_left _ hr)))
  refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc7, hregs, hmem, ?_, ?_⟩
  · intro hnone
    apply hfail7
    rw [h621]; intro h0
    have hlt := hzero.mp (hz5.mp h0)
    unfold decodeSig at hnone
    rw [extract0_toNat, ← hV] at hnone
    cases hd : FracCodec.decodeChecked smallRadices V with
    | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
    | some ds => rw [hd] at hnone; simp at hnone
  · intro p hp
    obtain ⟨hlt, hwire, hctrs⟩ := decodeSig_wire hp
    refine ⟨rfl, rfl, hok7 (by rw [h621]; exact hz5.mpr (hzero.mpr hlt)), fun i hi => ?_, fun l => ?_⟩
    · rw [hwire i (by unfold N_NARR at hi; omega)]
      have hnv := hn6 i (by unfold N_NARR at hi; omega)
      unfold NarrAtVer at hnv ⊢
      cases hcl : narrCarryLayer i with
      | some l => rw [hcl] at hnv; exact ⟨by rw [hm7, hnv.1], by rw [hm7, hnv.2.1], by rw [hm7, hnv.2.2]⟩
      | none => rw [hcl] at hnv; exact ⟨by rw [hm7, hnv.1], by rw [hm7, hnv.2.1], by rw [hm7, hnv.2.2]⟩
    · rw [hm7, hct6 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAtVer t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
