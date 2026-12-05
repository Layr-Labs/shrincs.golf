import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-! # Machine refinement for canonical signature unpacking -/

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

def usLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x00006537#32, 0xa0f50513#32, 0x00100593#32, 0xf75ff0ef#32, 0x1e061863#32,
  0x05000293#32, 0x00005337#32, 0x80030313#32, 0x02400393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32,
  0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x48000513#32, 0x01600593#32, 0xf3dff0ef#32, 0x00005337#32,
  0x89030313#32, 0x00c32023#32, 0x00000493#32, 0x00749293#32, 0x00003337#32, 0xc0030313#32, 0x006282b3#32,
  0x00058537#32, 0xf51ff0ef#32, 0x00349293#32, 0x00001337#32, 0x35830313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00148493#32, 0x00400293#32, 0xfc54c6e3#32, 0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x178f2537#32,
  0x99150513#32, 0xf19ff0ef#32, 0x08d00293#32, 0x00400393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32,
  0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32, 0x08d00513#32, 0xee9ff0ef#32,
  0x00a48023#32, 0x00148493#32, 0x02900913#32, 0x01338537#32, 0xb5150513#32, 0xed1ff0ef#32, 0x04300293#32,
  0x00400393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32,
  0xfff90913#32, 0xfc0918e3#32, 0x00001537#32, 0x18950513#32, 0xe9dff0ef#32, 0x04300293#32, 0x02557333#32,
  0x00648023#32, 0x02555333#32, 0x006480a3#32, 0x000052b7#32, 0x80028293#32, 0x02500313#32, 0x00000393#32,
  0x0002ee03#32, 0x01c3e3b3#32, 0x00428293#32, 0xfff30313#32, 0xfe0318e3#32, 0x0a039263#32, 0x00000493#32,
  0x49600913#32, 0x000059b7#32, 0x90098993#32, 0x0b400a13#32, 0x00090513#32, 0x04000593#32, 0xe05ff0ef#32,
  0x00060713#32, 0x00d00293#32, 0x04548463#32, 0x08b4b293#32, 0x00e4b313#32, 0x03928a93#32, 0x406a8ab3#32,
  0x04090513#32, 0x000a8593#32, 0xdddff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32, 0x006667b3#32,
  0x04000393#32, 0x415383b3#32, 0x0072d833#32, 0x01590933#32, 0x04090913#32, 0x01c0006f#32, 0x04090513#32,
  0x02100593#32, 0xda9ff0ef#32, 0x00060793#32, 0x00000813#32, 0x06190913#32, 0x00048513#32, 0xb0dff0ef#32,
  0x00148493#32, 0xf944c0e3#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x01010113#32,
  0x00008067#32
]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 5
shrincs_block usS0 := symRun {} usB0 0x1000#64 9
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2, .x10, .x11] usS0.res.st.regs = true := rfl
def usB6 : List (BitVec 32) := (usLit.drop 6).take 1
shrincs_block usS6 := symRun {} usB6 0x1000#64 5
theorem usI6 : allPcIndep usB6 = true := rfl
theorem usP6 : regFilePreserved [] usS6.res.st.regs = true := rfl
theorem usM6 : usS6.res.st.mem = [] := rfl
def usB7 : List (BitVec 32) := (usLit.drop 7).take 4
shrincs_block usS7 := symRun {} usB7 0x1000#64 8
theorem usI7 : allPcIndep usB7 = true := rfl
theorem usP7 : regFilePreserved [.x5, .x6, .x7] usS7.res.st.regs = true := rfl
theorem usM7 : usS7.res.st.mem = [] := rfl
def usB13 : List (BitVec 32) := (usLit.drop 13).take 4
shrincs_block usS13 := symRun {} usB13 0x1000#64 8
theorem usI13 : allPcIndep usB13 = true := rfl
theorem usP13 : regFilePreserved [.x5, .x6, .x7] usS13.res.st.regs = true := rfl
theorem usM13 : usS13.res.st.mem = [] := rfl
def usB17 : List (BitVec 32) := (usLit.drop 17).take 2
shrincs_block usS17 := symRun {} usB17 0x1000#64 6
theorem usI17 : allPcIndep usB17 = true := rfl
theorem usP17 : regFilePreserved [.x10, .x11] usS17.res.st.regs = true := rfl
theorem usM17 : usS17.res.st.mem = [] := rfl
def usB20 : List (BitVec 32) := (usLit.drop 20).take 2
shrincs_block usS20 := symRun {} usB20 0x1000#64 6
theorem usI20 : allPcIndep usB20 = true := rfl
theorem usP20 : regFilePreserved [.x6] usS20.res.st.regs = true := rfl
theorem usM20 : usS20.res.st.mem = [] := rfl
def usB23 : List (BitVec 32) := (usLit.drop 23).take 1
shrincs_block usS23 := symRun {} usB23 0x1000#64 5
theorem usI23 : allPcIndep usB23 = true := rfl
theorem usP23 : regFilePreserved [.x9] usS23.res.st.regs = true := rfl
theorem usM23 : usS23.res.st.mem = [] := rfl
def usB24 : List (BitVec 32) := (usLit.drop 24).take 5
shrincs_block usS24 := symRun {} usB24 0x1000#64 9
theorem usI24 : allPcIndep usB24 = true := rfl
theorem usP24 : regFilePreserved [.x5, .x6, .x10] usS24.res.st.regs = true := rfl
theorem usM24 : usS24.res.st.mem = [] := rfl
def usB30 : List (BitVec 32) := (usLit.drop 30).take 8
shrincs_block usS30 := symRun {} usB30 0x1000#64 12
theorem usI30 : allPcIndep usB30 = true := rfl
theorem usP30 : regFilePreserved [.x5, .x6, .x9] usS30.res.st.regs = true := rfl
def usB38 : List (BitVec 32) := (usLit.drop 38).take 3
shrincs_block usS38 := symRun {} usB38 0x1000#64 7
theorem usI38 : allPcIndep usB38 = true := rfl
theorem usP38 : regFilePreserved [.x9, .x18] usS38.res.st.regs = true := rfl
theorem usM38 : usS38.res.st.mem = [] := rfl
def usB41 : List (BitVec 32) := (usLit.drop 41).take 2
shrincs_block usS41 := symRun {} usB41 0x1000#64 6
theorem usI41 : allPcIndep usB41 = true := rfl
theorem usP41 : regFilePreserved [.x10] usS41.res.st.regs = true := rfl
theorem usM41 : usS41.res.st.mem = [] := rfl
def usB44 : List (BitVec 32) := (usLit.drop 44).take 2
shrincs_block usS44 := symRun {} usB44 0x1000#64 6
theorem usI44 : allPcIndep usB44 = true := rfl
theorem usP44 : regFilePreserved [.x5, .x7] usS44.res.st.regs = true := rfl
theorem usM44 : usS44.res.st.mem = [] := rfl
def usB46 : List (BitVec 32) := (usLit.drop 46).take 1
shrincs_block usS46 := symRun {} usB46 0x1000#64 5
theorem usI46 : allPcIndep usB46 = true := rfl
theorem usP46 : regFilePreserved [.x6] usS46.res.st.regs = true := rfl
theorem usM46 : usS46.res.st.mem = [] := rfl
def usB48 : List (BitVec 32) := (usLit.drop 48).take 4
shrincs_block usS48 := symRun {} usB48 0x1000#64 8
theorem usI48 : allPcIndep usB48 = true := rfl
theorem usP48 : regFilePreserved [.x7, .x9, .x10] usS48.res.st.regs = true := rfl
theorem usM48 : usS48.res.st.mem = [] := rfl
def usB52 : List (BitVec 32) := (usLit.drop 52).take 2
shrincs_block usS52 := symRun {} usB52 0x1000#64 6
theorem usI52 : allPcIndep usB52 = true := rfl
theorem usP52 : regFilePreserved [.x18] usS52.res.st.regs = true := rfl
theorem usM52 : usS52.res.st.mem = [] := rfl
def usB54 : List (BitVec 32) := (usLit.drop 58).take 1
shrincs_block usS54 := symRun {} usB54 0x1000#64 5
theorem usI54 : allPcIndep usB54 = true := rfl
theorem usP54 : regFilePreserved [.x18] usS54.res.st.regs = true := rfl
theorem usM54 : usS54.res.st.mem = [] := rfl
def usB55 : List (BitVec 32) := (usLit.drop 59).take 2
shrincs_block usS55 := symRun {} usB55 0x1000#64 6
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x10] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl
def usB58 : List (BitVec 32) := (usLit.drop 62).take 2
shrincs_block usS58 := symRun {} usB58 0x1000#64 6
theorem usI58 : allPcIndep usB58 = true := rfl
theorem usP58 : regFilePreserved [.x5, .x7] usS58.res.st.regs = true := rfl
theorem usM58 : usS58.res.st.mem = [] := rfl
def usB60 : List (BitVec 32) := (usLit.drop 64).take 1
shrincs_block usS60 := symRun {} usB60 0x1000#64 5
theorem usI60 : allPcIndep usB60 = true := rfl
theorem usP60 : regFilePreserved [.x6] usS60.res.st.regs = true := rfl
theorem usM60 : usS60.res.st.mem = [] := rfl
def usB62 : List (BitVec 32) := (usLit.drop 66).take 4
shrincs_block usS62 := symRun {} usB62 0x1000#64 8
theorem usI62 : allPcIndep usB62 = true := rfl
theorem usP62 : regFilePreserved [.x7, .x9, .x10] usS62.res.st.regs = true := rfl
theorem usM62 : usS62.res.st.mem = [] := rfl
def usB66 : List (BitVec 32) := (usLit.drop 70).take 2
shrincs_block usS66 := symRun {} usB66 0x1000#64 6
theorem usI66 : allPcIndep usB66 = true := rfl
theorem usP66 : regFilePreserved [.x18] usS66.res.st.regs = true := rfl
theorem usM66 : usS66.res.st.mem = [] := rfl
def usB68 : List (BitVec 32) := (usLit.drop 80).take 4
shrincs_block usS68 := symRun {} usB68 0x1000#64 8
theorem usI68 : allPcIndep usB68 = true := rfl
theorem usP68 : regFilePreserved [.x5, .x6, .x7] usS68.res.st.regs = true := rfl
theorem usM68 : usS68.res.st.mem = [] := rfl
def usB73 : List (BitVec 32) := (usLit.drop 85).take 4
shrincs_block usS73 := symRun {} usB73 0x1000#64 8
theorem usI73 : allPcIndep usB73 = true := rfl
theorem usP73 : regFilePreserved [.x5, .x6, .x7] usS73.res.st.regs = true := rfl
theorem usM73 : usS73.res.st.mem = [] := rfl
def usB77 : List (BitVec 32) := (usLit.drop 89).take 1
shrincs_block usS77 := symRun {} usB77 0x1000#64 5
theorem usI77 : allPcIndep usB77 = true := rfl
theorem usP77 : regFilePreserved [] usS77.res.st.regs = true := rfl
theorem usM77 : usS77.res.st.mem = [] := rfl
def usB78 : List (BitVec 32) := (usLit.drop 90).take 5
shrincs_block usS78 := symRun {} usB78 0x1000#64 9
theorem usI78 : allPcIndep usB78 = true := rfl
theorem usP78 : regFilePreserved [.x9, .x18, .x19, .x20] usS78.res.st.regs = true := rfl
theorem usM78 : usS78.res.st.mem = [] := rfl
def usB83 : List (BitVec 32) := (usLit.drop 95).take 2
shrincs_block usS83 := symRun {} usB83 0x1000#64 6
theorem usI83 : allPcIndep usB83 = true := rfl
theorem usP83 : regFilePreserved [.x10, .x11] usS83.res.st.regs = true := rfl
theorem usM83 : usS83.res.st.mem = [] := rfl
def usB86 : List (BitVec 32) := (usLit.drop 98).take 3
shrincs_block usS86 := symRun {} usB86 0x1000#64 7
theorem usI86 : allPcIndep usB86 = true := rfl
theorem usP86 : regFilePreserved [.x5, .x14] usS86.res.st.regs = true := rfl
theorem usM86 : usS86.res.st.mem = [] := rfl
def usB89 : List (BitVec 32) := (usLit.drop 101).take 6
shrincs_block usS89 := symRun {} usB89 0x1000#64 10
theorem usI89 : allPcIndep usB89 = true := rfl
theorem usP89 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS89.res.st.regs = true := rfl
theorem usM89 : usS89.res.st.mem = [] := rfl
def usB97 : List (BitVec 32) := (usLit.drop 109).take 9
shrincs_block usS97 := symRun {} usB97 0x1000#64 13
theorem usI97 : allPcIndep usB97 = true := rfl
theorem usP97 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS97.res.st.regs = true := rfl
theorem usM97 : usS97.res.st.mem = [] := rfl
def usB106 : List (BitVec 32) := (usLit.drop 118).take 2
shrincs_block usS106 := symRun {} usB106 0x1000#64 6
theorem usI106 : allPcIndep usB106 = true := rfl
theorem usP106 : regFilePreserved [.x10, .x11] usS106.res.st.regs = true := rfl
theorem usM106 : usS106.res.st.mem = [] := rfl
def usB109 : List (BitVec 32) := (usLit.drop 121).take 3
shrincs_block usS109 := symRun {} usB109 0x1000#64 7
theorem usI109 : allPcIndep usB109 = true := rfl
theorem usP109 : regFilePreserved [.x15, .x16, .x18] usS109.res.st.regs = true := rfl
theorem usM109 : usS109.res.st.mem = [] := rfl
def usB112 : List (BitVec 32) := (usLit.drop 124).take 1
shrincs_block usS112 := symRun {} usB112 0x1000#64 5
theorem usI112 : allPcIndep usB112 = true := rfl
theorem usP112 : regFilePreserved [.x10] usS112.res.st.regs = true := rfl
theorem usM112 : usS112.res.st.mem = [] := rfl
def usB114 : List (BitVec 32) := (usLit.drop 126).take 2
shrincs_block usS114 := symRun {} usB114 0x1000#64 6
theorem usI114 : allPcIndep usB114 = true := rfl
theorem usP114 : regFilePreserved [.x9] usS114.res.st.regs = true := rfl
theorem usM114 : usS114.res.st.mem = [] := rfl
def usB116 : List (BitVec 32) := (usLit.drop 128).take 2
shrincs_block usS116 := symRun {} usB116 0x1000#64 6
theorem usI116 : allPcIndep usB116 = true := rfl
theorem usP116 : regFilePreserved [.x10] usS116.res.st.regs = true := rfl
theorem usM116 : usS116.res.st.mem = [] := rfl
def usB118 : List (BitVec 32) := (usLit.drop 130).take 3
shrincs_block usS118 := symRun {} usB118 0x1000#64 7
theorem usI118 : allPcIndep usB118 = true := rfl
theorem usP118 : regFilePreserved [.x1, .x2, .x10] usS118.res.st.regs = true := rfl
theorem usM118 : usS118.res.st.mem = [] := rfl
def usB119 : List (BitVec 32) := (usLit.drop 131).take 2
shrincs_block usS119 := symRun {} usB119 0x1000#64 6
theorem usI119 : allPcIndep usB119 = true := rfl
theorem usP119 : regFilePreserved [.x1, .x2] usS119.res.st.regs = true := rfl
theorem usM119 : usS119.res.st.mem = [] := rfl


set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

theorem codeAt_us : CodeAt verifyImage US usLit := usCode_eq ▸ codeAt_unpackSig_verify

/-! ### Stack and frame invariant -/

/-- `unpack_sig`'s stack slot (`sp - 16`, holds `ra`). -/
def spU (s0 : MachineState) : Word := s0.getReg .x2 + 0xfffffffffffffff0#64

theorem spU_toNat {s0 : MachineState} (h : SpOK (s0.getReg .x2)) :
    (spU s0).toNat = (s0.getReg .x2).toNat - 16 := by
  obtain ⟨_, hlo, _⟩ := h
  unfold spU
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := (s0.getReg .x2).isLt; omega

/-- Registers `unpack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def usClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`181 × 32` B), `LIMBS` + `HIDIG`. -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x4680), (0x4800, 0x49b8)]

/-- All memory `unpack_sig` may write: `usRegions` and its stack slot. -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 16, sp.toNat)]

/-- Frame invariant of the `unpack_sig` body relative to the entry state `s0`. -/
structure UsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spU s0
  ra : u.getMem (spU s0) = s0.getReg .x1
  regs : RegsPreserved usClob s0 u
  mem : MemEqOutside (usMem (s0.getReg .x2)) s0 u

theorem outside_usRegions {a : Word} (h : 0x49b8 ≤ a.toNat ∨ a.toNat < 0x1358) :
    ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem outside_usMem {sp : Word} (hsp : SpOK sp) {a : Word} (h : 0x49b8 ≤ a.toNat ∧ a.toNat + 16 < sp.toNat ∨
    a.toNat < 0x1358) : ∀ rng ∈ usMem sp, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  have := hsp.2.1
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem UsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ usClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    UsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spU_toNat hsp
    have := hsp.2.1
    rw [hm _ (outside_usRegions (Or.inl (by omega))), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

theorem UsFrame.sigBits {s0 u : MachineState} {sig : Bytes S_BYTES} (hsp : SpOK (s0.getReg .x2))
    (h : UsFrame s0 u) (hs : SigBitsAt s0 sig) : SigBitsAt u sig :=
  SigBitsAt.of_getMem hs (fun a h1 h2 => h.mem a (outside_usMem hsp (Or.inr (by omega))))

theorem UsFrame.htParams {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u)
    (ht : HtParamsTableAt s0) : HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.mem a (by
    intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega))

/-! ### Phase 0: prologue and pad bit (`22` steps) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (sig : Bytes S_BYTES) (hsig : SigBitsAt s sig)
    (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps verifyImage s 22 22 t ∧ t.pc = (if sig.getLsbD 23055 then pcU 130 else pcU 7) ∧ UsFrame s t := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spU at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 5 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 5 := by simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x2, .x10, .x11] s u0 := SymState.regsPreserved usP0 s _
  have hu0x2 : u0.getReg .x2 = spU s := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 23055 := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 1 := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
  have hu0m : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  obtain ⟨v0, hv0s, hv0pc, hv0ra, hv0r, hv0m⟩ :=
    jal_call codeAt_us 5 0xf75ff0ef#32 0x1fff74#21 rfl rfl AutoLayout.VR_PC_get_bits (by decide) u0 hu0pc
  have hsigv0 : SigBitsAt v0 sig := SigBitsAt.of_getMem hsig (fun a h1 h2 => by
    rw [hv0m, hu0m, if_neg]; intro he; rw [he, h16] at h2; omega)
  obtain ⟨t1, ht1s, ht1pc, ht1x12, ht1r, ht1m⟩ :=
    getBits_spec codeAt_getBits_verify v0 hv0pc 23055 1 (by norm_num) le_rfl (by norm_num)
      (by rw [hv0r .x10 (by decide), hu0x10]) (by rw [hv0r .x11 (by decide), hu0x11])
  rw [getBits_sigWin hsigv0 (by norm_num) (by unfold S_BYTES; norm_num), sigWin_one] at ht1x12
  have ht1pc' : t1.pc = pcU 6 := by rw [ht1pc, hv0ra]; decide
  have hst2 := symRun_reloc usS6 usI6 (CodeAt.sub codeAt_us 6 1 (by decide)) t1 ht1pc' trivial
  set t2 := usS6.res.st.toState t1 (usS6.res.pc.eval t1 + (pcU 6 - 0x1000#64)) with ht2
  have ht2r : RegsPreserved [] t1 t2 := SymState.regsPreserved usP6 t1 _
  have ht2m : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil usM6 t1 _
  refine ⟨t2, Steps.of_eq (((hst0.trans hv0s).trans ht1s).trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [ht2, SymState.toState_pc, usS6.res, E.eval, CmpOp.eval, ht1x12]
    cases sig.getLsbD 23055 <;> decide
  · rw [ht2r .x2 (by simp), ht1r .x2 (by decide), hv0r .x2 (by decide), hu0x2]
  · rw [ht2m, ht1m, hv0m, hu0m, if_pos rfl]
  · exact (((hu0r.sigCat hv0r).sigCat ht1r).sigCat ht2r).mono (by decide)
  · intro a ha
    rw [ht2m, ht1m, hv0m, hu0m, if_neg]
    intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [usMem])
    rw [h16] at this; omega

/-! ### Call helpers (`call` + callee + return to `pcU (idx + 1)`) -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x1f78 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x1f78 from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 134)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23056) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcU (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem us_call_divmod (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 134)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ v, Steps verifyImage u 340 562 v ∧ v.pc = pcU (idx + 1) ∧ LimbsAt v (FracCodec.divModLimbs32 D ls).1 ∧
      v.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, ha1, hr1, hm1⟩ := divModLimbs_spec codeAt_divModLimbs_verify v0 hpc0 D hD0 hD ls hlen
    hok (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hl1, ha1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := divModLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))

theorem us_call_wsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 134)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (h14 : u.getReg .x14 = nodeLo0 nd)
    (h15 : u.getReg .x15 = nodeLo1 nd) (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcU (idx + 1) ∧ NarrAt v i nd ∧
      (∀ j nd', j < N_NARR → j ≠ i → NarrAt u j nd' → NarrAt v j nd') ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hn1, hoth, hm1, hr1⟩ := writeSigNode_narr codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd (by rw [hr0 .x14 (by decide), h14])
    (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hn1, ?_,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  · intro j nd' hj hne ⟨e0, e8, e16⟩
    exact hoth j nd' hj hne ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · unfold N_NARR at hi
    exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this; omega))

/-! ### Phase 1: `SMALL` → `LIMBS` (`242` steps) -/

/-- Loop invariant of `us_lcp` (`pcU 11`) after `k` limbs. -/
def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (36 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧ UsFrame s0 u

theorem limbA_frame' {i : Nat} (hi : i < 37) (a : Word)
    (ha : ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) (s : MachineState) (v : BitVec 32) :
    (s.setWord32 (limbA i) v).getMem a = s.getMem a :=
  setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49b8) (by rw [limbA_toNat (by omega)]; omega)
    (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a
    (by have := ha (0x4800, 0x49b8) (by simp [usRegions]); simpa using this)

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (k : Nat) (hk : k < 36) (u : MachineState) (hpc : u.pc = pcU 11)
    (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 36 then pcU 17 else pcU 11) ∧
      LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hsigu := hfr.sigBits hsp hsig
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 11 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by
      rw [h5]; exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  have hu1_6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 12 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1_6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS13 usI13 (CodeAt.sub codeAt_us 13 4 (by decide)) u2 hpc2 trivial
  set v := usS13.res.st.toState u2 (usS13.res.pc.eval u2 + (pcU 13 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP13 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM13 u2 _
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) := by rw [hr2 .x5 (by simp), hr1 .x5 (by decide), h5]
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) := by rw [hr2 .x6 (by simp), hu1_6]; rfl
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (36 - k) := by rw [hr2 .x7 (by simp), hr1 .x7 (by decide), h7]
  have hk1bv : BitVec.ofNat 64 (36 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (36 - (k + 1)) := by
    rw [show 36 - k = (36 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS13.res, E.eval, CmpOp.eval, BinOp.eval, hu2_7, hk1bv]
    by_cases h0 : k + 1 = 36
    · rw [if_pos h0, show 36 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (36 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hk1bv]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1_6]
    by_cases hik : i = k
    · subst hik
      rw [getWord32_setWord32_eq, hx28, trunc32_zext32, h5]
      exact sig_word32 hsigu (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm1]
      exact hw i (by omega)
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1_6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem us_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) :
    ∀ m k, k + m = 36 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 11 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (6 * m) (6 * m) v ∧ v.pc = pcU 17 ∧ LcpInv s0 sig 36 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_lcp_iter s0 hsp sig hsig k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 36 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem trunc32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 64 n).truncate 32).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem us_p1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (u : MachineState) (hpc : u.pc = pcU 7) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 242 242 v ∧ v.pc = pcU 24 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAt v (limbsOfNat 37 (sig.toNat % 2 ^ 1174)) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS7 usI7 (CodeAt.sub codeAt_us 7 4 (by decide)) u hpc trivial
  set u0 := usS7.res.st.toState u (usS7.res.pc.eval u + (pcU 7 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP7 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM7 u _
  have hinv0 : LcpInv s0 sig 0 u0 := by
    refine ⟨?_, ?_, ?_, fun i hi => by omega, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0
      (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
  have hu0pc : u0.pc = pcU 11 := by simp only [hu0, SymState.toState_pc, usS7.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, h5, h6, h7, hw, hfr1⟩ := us_lcp_loop s0 hsp sig hsig 36 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS17 usI17 (CodeAt.sub codeAt_us 17 2 (by decide)) u1 hpc1 trivial
  set u2 := usS17.res.st.toState u1 (usS17.res.pc.eval u1 + (pcU 17 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP17 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM17 u1 _
  have hu2pc : u2.pc = pcU 19 := by simp only [hu2, SymState.toState_pc, usS17.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 19 0xf3dff0ef#32 0x1fff3c#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 1152 22 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
  have hst4 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 2 (by decide)) u3 hpc3 trivial
  set u4 := usS20.res.st.toState u3 (usS20.res.pc.eval u3 + (pcU 20 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved usP20 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM20 u3 _
  have hu4pc : u4.pc = pcU 22 := by simp only [hu4, SymState.toState_pc, usS20.res, E.eval]; decide
  have hu4x6 : u4.getReg .x6 = limbA 36 := by
    simp only [hu4, SymState.toState_getReg, usS20.res, RegFile.get, E.eval] <;> try rfl
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 (sigWin sig 1152 22) := by rw [hr4 .x12 (by decide), hx12]
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sw codeAt_us 22 0x00c32023#32 (rs1 := .x6) (rs2 := .x12) rfl rfl u4 hu4pc
    (by rw [hu4x6]; exact limbA_valid (by omega))
  have hst6 := symRun_reloc usS23 usI23 (CodeAt.sub codeAt_us 23 1 (by decide)) u5 hpc5 trivial
  set v := usS23.res.st.toState u5 (usS23.res.pc.eval u5 + (pcU 23 - 0x1000#64)) with hv
  have hr6 : RegsPreserved [.x9] u5 v := SymState.regsPreserved usP23 u5 _
  have hm6 : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil usM23 u5 _
  refine ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6) rfl rfl,
    ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS23.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS23.res, RegFile.get, E.eval] <;> try rfl
  · intro i hi
    unfold N_LIMBS at hi
    rw [getWord32_congr hm6, getWord32_congr hm5, hu4x6, limbsOfNat_getD _ _ _ hi]
    by_cases hik : i = 36
    · subst hik
      rw [getWord32_setWord32_eq, hu4x12, trunc32_ofNat_toNat (lt_trans (sigWin_lt _ _ _) (by norm_num)),
        smallLimb_37]
      rfl
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm4, getWord32_congr hm3, getWord32_congr hm2,
        hw i (by omega), smallLimb_lo _ (by omega)]
  · have hfr4 := hfr3.step hsp (c := [.x6]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
      rw [hm5, hu4x6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr5.step hsp (c := [.x9]) (by decide) (by decide) hr6 (fun a _ => hm6 a)

/-! ### Phase 2: the four counters (`4 × 362` steps) -/

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  (∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htWireRadix k)) ∧
  UsFrame s0 u

theorem hp_radix_addr (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  congr 1; omega

theorem LimbsAt.of_getMem {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4900 → v.getMem a = u.getMem a) : LimbsAt v ls := by
  intro i hi
  unfold N_LIMBS at hi
  have : v.getWord32 (limbA i) = u.getWord32 (limbA i) := by
    unfold MachineState.getWord32
    rw [hm _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
      (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  rw [this]; exact h i (by unfold N_LIMBS; omega)

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 24) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 353 575 v ∧ v.pc = (if l + 1 < 4 then pcU 24 else pcU 38) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  -- the counter radix is the constant `lui a0, 0x58` (`htWireRadix l = 0x58000`): no table access
  have hobl : usS24.res.obligs u := by
    simp only [Result.obligs, usS24.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
  have hst0 := symRun_reloc usS24 usI24 (CodeAt.sub codeAt_us 24 5 (by decide)) u hpc hobl
  set u0 := usS24.res.st.toState u (usS24.res.pc.eval u + (pcU 24 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 29 := by simp only [hu0, SymState.toState_pc, usS24.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6, .x10] u u0 := SymState.regsPreserved usP24 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM24 u _
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htWireRadix l) := by
    simp only [hu0, SymState.toState_getReg, usS24.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rfl
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 29 0xf51ff0ef#32 0x1fff50#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htWireRadix l) (htWireRadix_pos l)
    (by rw [htWireRadix_eq]; norm_num) ls hlen hok (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi)
    hu0a0
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hC : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
    rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS30.res.obligs u1 := by
    simp only [Result.obligs, usS30.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]; exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS30 usI30 (CodeAt.sub codeAt_us 30 8 (by decide)) u1 hpc1 hobl2
  set v := usS30.res.st.toState u1 (usS30.res.pc.eval u1 + (pcU 30 - 0x1000#64)) with hv
  have hvr : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP30 u1 _
  have hvm : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS30.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]
  have hvm' : ∀ a : Word, (a.toNat < 0x1358 ∨ 0x1378 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha; rw [hvm, if_neg]; intro he; rw [he, ctrW_toNat hl] at ha; omega
  have hD0 := htWireRadix_pos l
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS30.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : l + 1 < 4
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS30.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by rw [htWireRadix_eq]; norm_num) hok).1,
      LimbsAt.of_getMem hla1 (fun a h1 h2 => hvm' a (Or.inr (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [hvm, if_pos rfl, ha1, hrm, hval]
    · rw [hvm, if_neg (fun he => hkl (by
        have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hctr k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hvr (fun a ha => hvm' a (by
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; omega))

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 24 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (353 * m) (575 * m) v ∧ v.pc = pcU 38 ∧ CtrInv s0 V 4 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro l hlm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_ctr_iter s0 hsp ht V l (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : l + 1 = 4 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (l + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-! ### Phase 3: `3` chunks of `141⁴`, then `42` chunks of `67⁴` (`3 + 3 × 379 + 1 + 42 × 379` steps) -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 184) : (hidigA j).toNat = 0x4900 + j := by
  unfold hidigA; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem hidigA_ne {i j : Nat} (hi : i < 184) (hj : j < 184) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

/-- The decoded hi digits `HIDIG[j] = hdig V j`, `j < n`. -/
def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < n, (u.getByte (hidigA j)).toNat = hdig V j

/-- The four counters at `CTRS[1..4]`. -/
def CtrsAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htWireRadix l)

/-- Chunk-loop invariant of a group (base `B`, first digit `j0`, `N` chunks, prefix product `P0`) after `k`
    chunks. -/
def ChunkInv (s0 : MachineState) (V B j0 N P0 k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + 4 * k) ∧ u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / (P0 * B ^ (4 * k))) ∧
  HidigAt u V (j0 + 4 * k) ∧ CtrsAt u V ∧ UsFrame s0 u

/-- Byte store into `HIDIG` (frame: every dword outside `[0x4900, 0x49b8)`). -/
theorem hidig_store_frame {j : Nat} (hj : j < 180) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) : (s.setByte (hidigA j) b).getMem a = s.getMem a :=
  setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b8) (by rw [hidigA_toNat (by omega)]; omega)
    (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha

/-- Digit-split invariant (`m` of the `4` digits of chunk `c` stored). -/
def SplitInv (s0 : MachineState) (V B j0 N k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 B ∧ u.getReg .x7 = BitVec.ofNat 64 (4 - m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / B ^ m) ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + 4 * k + m) ∧
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧ LimbsAt u ls ∧ HidigAt u V (j0 + 4 * k + m) ∧ CtrsAt u V ∧
  UsFrame s0 u

/-- Slot digits: `hdig V (4k + m)` is digit `m` of chunk `k` of `V / CTRP` (base `141`). -/
theorem hdig_chunk0 (V k m : Nat) (hk : k < 3) (hm : m < 4) :
    hdig V (0 + 4 * k + m) = ((V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4 / 141 ^ m) % 141 := by
  rw [chunkDigit _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g0 V (by omega)]
  congr 4; omega

/-- Chain / Merkle digits: `hdig V (12 + 4k + m)` is digit `m` of chunk `k` of `V / (CTRP · 141¹²)` (base `67`). -/
theorem hdig_chunk1 (V k m : Nat) (hm : m < 4) :
    hdig V (13 + 4 * k + m) = ((V / (CTRP * 141 ^ 13 * 67 ^ (4 * k))) % 67 ^ 4 / 67 ^ m) % 67 := by
  rw [chunkDigit _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 141 ^ 13), ← pow_add,
    hdig_g1 V (by omega)]
  congr 4; omega

theorem chunkD_val0 : (395254161 : Nat) = 141 ^ 4 := by norm_num
theorem chunkD_val1 : (20151121 : Nat) = 67 ^ 4 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 46) (hinv : SplitInv s0 V 141 0 3 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 52 else pcU 46) ∧
      SplitInv s0 V 141 0 3 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 141 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 141 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS46 usI46 (CodeAt.sub codeAt_us 46 1 (by decide)) u hpc trivial
  set u0 := usS46.res.st.toState u (usS46.res.pc.eval u + (pcU 46 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP46 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM46 u _
  have hu0pc : u0.pc = pcU 47 := by simp only [hu0, SymState.toState_pc, usS46.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 141 ^ m) % 141) := by
    simp only [hu0, SymState.toState_getReg, usS46.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (0 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 47 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (0 + 4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS48 usI48 (CodeAt.sub codeAt_us 48 4 (by decide)) u1 hpc1 trivial
  set v := usS48.res.st.toState u1 (usS48.res.pc.eval u1 + (pcU 48 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP48 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM48 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS48.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 0 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk0 V k m hk hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 3) (hc : c = (V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 46 → SplitInv s0 V 141 0 3 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 52 ∧ SplitInv s0 V 141 0 3 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter0 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 3)
    (u : MachineState) (hpc : u.pc = pcU 41) (hinv : ChunkInv s0 V 141 0 3 CTRP k u) :
    ∃ v, Steps verifyImage u 370 616 v ∧ v.pc = (if k + 1 = 3 then pcU 54 else pcU 41) ∧
      ChunkInv s0 V 141 0 3 CTRP (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS41 usI41 (CodeAt.sub codeAt_us 41 2 (by decide)) u hpc trivial
  set u0 := usS41.res.st.toState u (usS41.res.pc.eval u + (pcU 41 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP41 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM41 u _
  have hu0pc : u0.pc = pcU 43 := by simp only [hu0, SymState.toState_pc, usS41.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 395254161 := by
    simp only [hu0, SymState.toState_getReg, usS41.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 43 0xf19ff0ef#32 0x1fff18#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 395254161 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS44 usI44 (CodeAt.sub codeAt_us 44 2 (by decide)) u1 hpc1 trivial
  set u2 := usS44.res.st.toState u1 (usS44.res.pc.eval u1 + (pcU 44 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP44 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM44 u1 _
  have hu2pc : u2.pc = pcU 46 := by simp only [hu2, SymState.toState_pc, usS44.res, E.eval]; decide
  have hD0 : 0 < 395254161 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4 with hc
  have hsplit : SplitInv s0 V 141 0 3 k c 0 (FracCodec.divModLimbs32 395254161 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS44.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS44.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val0, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS52 usI52 (CodeAt.sub codeAt_us 52 2 (by decide)) u3 hpc3 trivial
  set v := usS52.res.st.toState u3 (usS52.res.pc.eval u3 + (pcU 52 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP52 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM52 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS52.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 0 + 4 * k + 4 = 0x4900 + 0 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS52.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val0, Nat.div_div_eq_div_mul, Nat.mul_assoc CTRP (141 ^ (4 * k)) (141 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 3 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 41 → ChunkInv s0 V 141 0 3 CTRP k u →
      ∃ v, Steps verifyImage u (370 * m) (616 * m) v ∧ v.pc = pcU 54 ∧ ChunkInv s0 V 141 0 3 CTRP 3 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter0 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 3 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_split_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 41) (hm : m < 4) (hc : c = (V / ((CTRP * 141 ^ 13) * 67 ^ (4 * k))) % 67 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 64) (hinv : SplitInv s0 V 67 13 41 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 70 else pcU 64) ∧
      SplitInv s0 V 67 13 41 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 67 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 67 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS60 usI60 (CodeAt.sub codeAt_us 64 1 (by decide)) u hpc trivial
  set u0 := usS60.res.st.toState u (usS60.res.pc.eval u + (pcU 64 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP60 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM60 u _
  have hu0pc : u0.pc = pcU 65 := by simp only [hu0, SymState.toState_pc, usS60.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 67 ^ m) % 67) := by
    simp only [hu0, SymState.toState_getReg, usS60.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (13 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 65 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (13 + 4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS62 usI62 (CodeAt.sub codeAt_us 66 4 (by decide)) u1 hpc1 trivial
  set v := usS62.res.st.toState u1 (usS62.res.pc.eval u1 + (pcU 66 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP62 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM62 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS62.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 13 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk1 V k m hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 41) (hc : c = (V / ((CTRP * 141 ^ 13) * 67 ^ (4 * k))) % 67 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 64 → SplitInv s0 V 67 13 41 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 70 ∧ SplitInv s0 V 67 13 41 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter1 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 41)
    (u : MachineState) (hpc : u.pc = pcU 59) (hinv : ChunkInv s0 V 67 13 41 (CTRP * 141 ^ 13) k u) :
    ∃ v, Steps verifyImage u 370 616 v ∧ v.pc = (if k + 1 = 41 then pcU 72 else pcU 59) ∧
      ChunkInv s0 V 67 13 41 (CTRP * 141 ^ 13) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 59 2 (by decide)) u hpc trivial
  set u0 := usS55.res.st.toState u (usS55.res.pc.eval u + (pcU 59 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM55 u _
  have hu0pc : u0.pc = pcU 61 := by simp only [hu0, SymState.toState_pc, usS55.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 20151121 := by
    simp only [hu0, SymState.toState_getReg, usS55.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 61 0xed1ff0ef#32 0x1ffed0#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 20151121 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS58 usI58 (CodeAt.sub codeAt_us 62 2 (by decide)) u1 hpc1 trivial
  set u2 := usS58.res.st.toState u1 (usS58.res.pc.eval u1 + (pcU 62 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP58 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM58 u1 _
  have hu2pc : u2.pc = pcU 64 := by simp only [hu2, SymState.toState_pc, usS58.res, E.eval]; decide
  have hD0 : 0 < 20151121 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / ((CTRP * 141 ^ 13) * 67 ^ (4 * k))) % 67 ^ 4 with hc
  have hsplit : SplitInv s0 V 67 13 41 k c 0 (FracCodec.divModLimbs32 20151121 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS58.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS58.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val1, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop1 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS66 usI66 (CodeAt.sub codeAt_us 70 2 (by decide)) u3 hpc3 trivial
  set v := usS66.res.st.toState u3 (usS66.res.pc.eval u3 + (pcU 70 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP66 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM66 u3 _
  have hk1bv : BitVec.ofNat 64 (41 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (41 - (k + 1)) := by
    rw [show 41 - k = (41 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS66.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 41
    · rw [if_pos h0, show 41 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (41 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 13 + 4 * k + 4 = 0x4900 + 13 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS66.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val1, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 141 ^ 13) (67 ^ (4 * k)) (67 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 41 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 59 → ChunkInv s0 V 67 13 41 (CTRP * 141 ^ 13) k u →
      ∃ v, Steps verifyImage u (370 * m) (616 * m) v ∧ v.pc = pcU 72 ∧ ChunkInv s0 V 67 13 41 (CTRP * 141 ^ 13) 41 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter1 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 41 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

private theorem us_put_digit (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (V j idx : Nat) (hj : j < 179) (u : MachineState) (hpc : u.pc = pcU idx)
    (w : BitVec 32) (rd : Reg) (off : BitVec 12)
    (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.SB .x9 rd off)))
    (ha : u.getReg .x9 + signExtend12 off = hidigA j)
    (hd : u.getReg rd = BitVec.ofNat 64 (hdig V j)) (hin : HidigAt u V j) (hf : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 1 1 t ∧ t.pc = pcU (idx + 1) ∧ HidigAt t V (j + 1) ∧
      RegsPreserved [] u t ∧ UsFrame s0 t ∧
      (∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → t.getMem a = u.getMem a) := by
  obtain ⟨t, hs, hp, hm, hr⟩ := step_sb codeAt_us idx w hw hdec u hpc (by
    rw [ha]
    exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have frame : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → t.getMem a = u.getMem a :=
    fun a ha' => by rw [hm, ha, hidig_store_frame (by omega) _ _ a ha']
  refine ⟨t, hs, hp, ?_, hr, hf.step hsp (c := []) (by decide) (by decide) hr ?_, frame⟩
  · intro l hl
    rw [getByte_congr hm, ha, hd]
    by_cases h : l = j
    · subst l
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (lt_trans (hdig_lt141 _ _) (by decide))]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) h)]
      exact hin l (by omega)
  · intro a ha'
    apply frame
    have := ha' (0x4800, 0x49b8) (by simp [usRegions])
    dsimp only at this
    omega

private def usSlotTail : List (BitVec 32) := (usLit.drop 54).take 1
private def usStartChains : List (BitVec 32) := (usLit.drop 57).take 2
private def usChainTail : List (BitVec 32) := (usLit.drop 72).take 2
private def usPenultimate : List (BitVec 32) := (usLit.drop 75).take 2
private def usLast : List (BitVec 32) := (usLit.drop 78).take 1

shrincs_block usSlotTailRun := symRun {} usSlotTail 0x1000#64 4
shrincs_block usStartChainsRun := symRun {} usStartChains 0x1000#64 4
shrincs_block usChainTailRun := symRun {} usChainTail 0x1000#64 4
shrincs_block usPenultimateRun := symRun {} usPenultimate 0x1000#64 4
shrincs_block usLastRun := symRun {} usLast 0x1000#64 4

private theorem us_slot_tail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (V : Nat) (s : MachineState) (hp : s.pc = pcU 54)
    (inv : ChunkInv s0 V 141 0 3 CTRP 3 s) :
    ∃ t, Steps verifyImage s 344 566 t ∧ t.pc = pcU 59 ∧ ChunkInv s0 V 67 13 41 (CTRP * 141 ^ 13) 0 t := by
  obtain ⟨h9, _, ⟨ls, hl, hok, hla, hval⟩, hhd, hct, hf⟩ := inv
  have hc := CodeAt.sub codeAt_us 54 1 (by decide)
  have st1 := symRun_reloc usSlotTailRun rfl hc s hp trivial
  let s1 := usSlotTailRun.res.st.toState s (usSlotTailRun.res.pc.eval s + (pcU 54 - 0x1000#64))
  have p1 : s1.pc = pcU 55 := by simp only [s1, SymState.toState_pc, usSlotTailRun.res, E.eval]; decide
  have mem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have reg1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved rfl s _
  have frame1 := hf.step hsp (c := [.x10]) (by decide) (by decide) reg1 (fun a _ => mem1 a)
  have a1 : s1.getReg .x10 = BitVec.ofNat 64 141 := by simp [s1, usSlotTailRun.res, RegFile.get, E.eval]
  obtain ⟨s2, st2, p2, limbs2, a2, reg2, mem2, frame2⟩ :=
    us_call_divmod s0 hsp 55 0xee9ff0ef#32 0x1ffee8#21 rfl rfl (by decide) (by decide)
      s1 p1 frame1 141 (by decide) (by decide) ls hl hok
      (LimbsAt.of_getMem hla fun a _ _ => mem1 a) a1
  obtain ⟨quotient, digit⟩ := FracCodec.divModLimbs32_spec (by decide : 0 < 141) ls
  have h9s2 : s2.getReg .x9 = hidigA 12 :=
    (reg2 .x9 (by decide)).trans ((reg1 .x9 (by decide)).trans h9)
  have hdigit : s2.getReg .x10 = BitVec.ofNat 64 (hdig V 12) := by
    rw [a2, digit, hval, hdig_g0 V (by decide : 12 < 13)]
  have digs2 : HidigAt s2 V 12 := by
    intro j hj
    unfold MachineState.getByte
    rw [mem2 _ (.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), mem1]
    exact hhd j hj
  obtain ⟨s3, st3, p3, digs3, reg3, frame3, mem3⟩ :=
    us_put_digit s0 hsp V 12 56 (by decide) s2 p2 0x00a48023#32 .x10 0#12 rfl rfl
      (by rw [h9s2]; rfl) hdigit digs2 frame2
  have st4 := symRun_reloc usStartChainsRun rfl (CodeAt.sub codeAt_us 57 2 (by decide)) s3 p3 trivial
  let t := usStartChainsRun.res.st.toState s3 (usStartChainsRun.res.pc.eval s3 + (pcU 57 - 0x1000#64))
  have reg4 : RegsPreserved [.x9, .x18] s3 t := SymState.regsPreserved rfl s3 _
  have mem4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
  have qlt : 141 ≤ 2 ^ 32 := by decide
  refine ⟨t, Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl, ?_, ?_, ?_,
    ⟨_, by rw [FracCodec.length_divModLimbs32, hl], (FracCodec.divModLimbs32_ok (by decide) qlt hok).1,
      LimbsAt.of_getMem limbs2 (fun a _ hi => (mem4 a).trans (mem3 a (.inl (by omega)))), ?_⟩,
    ?_, ?_, frame3.step hsp (c := [.x9, .x18]) (by decide) (by decide) reg4 (fun a _ => mem4 a)⟩
  · simp only [t, SymState.toState_pc, usStartChainsRun.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, usStartChainsRun.res, RegFile.get, E.eval, BinOp.eval,
      reg3 .x9 (by decide), h9s2]; rfl
  · simp only [t, SymState.toState_getReg, usStartChainsRun.res, RegFile.get, E.eval]
  · rw [quotient, hval, Nat.div_div_eq_div_mul, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc]
    rfl
  · intro j hj
    rw [getByte_congr mem4]
    exact digs3 j hj
  · intro l hl'
    rw [mem4, mem3 _ (.inl (by rw [ctrW_toNat hl']; omega)),
      mem2 _ (.inl (by rw [ctrW_toNat hl']; omega)), mem1]
    exact hct l hl'

private theorem us_chain_tail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (V : Nat) (s : MachineState) (hp : s.pc = pcU 72)
    (inv : ChunkInv s0 V 67 13 41 (CTRP * 141 ^ 13) 41 s) :
    ∃ t, Steps verifyImage s 347 575 t ∧ t.pc = pcU 80 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt t ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt t V 179 ∧ CtrsAt t V ∧ UsFrame s0 t := by
  obtain ⟨h9, _, ⟨ls, hl, hok, hla, hval⟩, hhd, hct, hf⟩ := inv
  let Q := V / ((CTRP * 141 ^ 13) * 67 ^ (4 * 41))
  let r := Q % (67 ^ 2)
  have rlt : r < 67 ^ 2 := Nat.mod_lt _ (by decide)
  have d0 : hdig V 177 = r % 67 := by
    rw [hdig_g1 V (by decide : 13 ≤ 177)]
    change Q % 67 = (Q % (67 * 67)) % 67
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  have d1 : hdig V 178 = r / 67 := by
    unfold r
    rw [hdig_g1 V (by decide : 13 ≤ 178)]
    change (V / ((CTRP * 141 ^ 13) * 67 ^ 165)) % 67 = (Q % (67 * 67)) / 67
    rw [Nat.mod_mul_right_div_self, show Q / 67 = V / ((CTRP * 141 ^ 13) * 67 ^ 165) by
      dsimp only [Q]; rw [Nat.div_div_eq_div_mul]; rfl]
  have st1 := symRun_reloc usChainTailRun rfl (CodeAt.sub codeAt_us 72 2 (by decide)) s hp trivial
  let s1 := usChainTailRun.res.st.toState s (usChainTailRun.res.pc.eval s + (pcU 72 - 0x1000#64))
  have p1 : s1.pc = pcU 74 := by simp only [s1, SymState.toState_pc, usChainTailRun.res, E.eval]; decide
  have mem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have reg1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved rfl s _
  have frame1 := hf.step hsp (c := [.x10]) (by decide) (by decide) reg1 (fun a _ => mem1 a)
  have a1 : s1.getReg .x10 = BitVec.ofNat 64 (67 ^ 2) := by simp [s1, usChainTailRun.res, RegFile.get, E.eval]
  obtain ⟨s2, st2, p2, limbs2, a2, reg2, mem2, frame2⟩ :=
    us_call_divmod s0 hsp 74 0xe9dff0ef#32 0x1ffe9c#21 rfl rfl (by decide) (by decide)
      s1 p1 frame1 (67 ^ 2) (by decide) (by decide) ls hl hok
      (LimbsAt.of_getMem hla fun a _ _ => mem1 a) a1
  obtain ⟨quotient, digit⟩ := FracCodec.divModLimbs32_spec (by decide : 0 < 67 ^ 2) ls
  have rem2 : s2.getReg .x10 = BitVec.ofNat 64 r := by rw [a2, digit, hval]
  have h9s2 : s2.getReg .x9 = hidigA 177 :=
    (reg2 .x9 (by decide)).trans ((reg1 .x9 (by decide)).trans h9)
  have digs2 : HidigAt s2 V 177 := by
    intro j hj
    unfold MachineState.getByte
    rw [mem2 _ (.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), mem1]
    exact hhd j hj
  have st3 := symRun_reloc usPenultimateRun rfl (CodeAt.sub codeAt_us 75 2 (by decide)) s2 p2 trivial
  let s3 := usPenultimateRun.res.st.toState s2 (usPenultimateRun.res.pc.eval s2 + (pcU 75 - 0x1000#64))
  have p3 : s3.pc = pcU 77 := by simp only [s3, SymState.toState_pc, usPenultimateRun.res, E.eval]; decide
  have mem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
  have reg3 : RegsPreserved [.x5, .x6] s2 s3 := SymState.regsPreserved rfl s2 _
  have frame3 := frame2.step hsp (c := [.x5, .x6]) (by decide) (by decide) reg3 (fun a _ => mem3 a)
  have d3 : s3.getReg .x6 = BitVec.ofNat 64 (hdig V 177) := by
    simp only [s3, SymState.toState_getReg, usPenultimateRun.res, RegFile.get, E.eval, d0, rem2]
    exact rv64_remu_ofNat' _ _ (by omega) (by decide) (by decide)
  obtain ⟨s4, st4, p4, digs4, reg4, frame4, mem4⟩ :=
    us_put_digit s0 hsp V 177 77 (by decide) s3 p3 0x00648023#32 .x6 0#12 rfl rfl
      (by rw [reg3 .x9 (by decide), h9s2]; rfl) d3
      (fun j hj => by rw [getByte_congr mem3]; exact digs2 j hj) frame3
  have st5 := symRun_reloc usLastRun rfl (CodeAt.sub codeAt_us 78 1 (by decide)) s4 p4 trivial
  let s5 := usLastRun.res.st.toState s4 (usLastRun.res.pc.eval s4 + (pcU 78 - 0x1000#64))
  have p5 : s5.pc = pcU 79 := by simp only [s5, SymState.toState_pc, usLastRun.res, E.eval]; decide
  have mem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rfl s4 _
  have reg5 : RegsPreserved [.x6] s4 s5 := SymState.regsPreserved rfl s4 _
  have rem4 : s4.getReg .x10 = BitVec.ofNat 64 r := by rw [reg4 .x10 (by decide), reg3 .x10 (by decide), rem2]
  have base4 : s4.getReg .x5 = BitVec.ofNat 64 67 := by
    rw [reg4 .x5 (by decide)]
    simp [s3, usPenultimateRun.res, RegFile.get, E.eval]
  have d5 : s5.getReg .x6 = BitVec.ofNat 64 (hdig V 178) := by
    simp only [s5, SymState.toState_getReg, usLastRun.res, RegFile.get, E.eval, d1, rem4, base4]
    exact rv64_divu_ofNat' _ _ (by omega) (by decide) (by decide)
  obtain ⟨t, st6, p6, digs6, _, frame6, mem6⟩ :=
    us_put_digit s0 hsp V 178 79 (by decide) s5 p5 0x006480a3#32 .x6 1#12 rfl rfl
      (by rw [reg5 .x9 (by decide), reg4 .x9 (by decide), reg3 .x9 (by decide), h9s2]; decide) d5
      (fun j hj => by rw [getByte_congr mem5]; exact digs4 j hj)
      (frame4.step hsp (c := [.x6]) (by decide) (by decide) reg5 (fun a _ => mem5 a))
  have outside : ∀ a : Word, a.toNat < 0x4900 → t.getMem a = s2.getMem a := fun a ha => by
    rw [mem6 a (.inl ha), mem5, mem4 a (.inl ha), mem3]
  refine ⟨t, Steps.of_eq (((((st1.trans st2).trans st3).trans st4).trans st5).trans st6) rfl rfl, p6,
    ⟨_, by rw [FracCodec.length_divModLimbs32, hl], (FracCodec.divModLimbs32_ok (by decide) (by decide) hok).1,
      LimbsAt.of_getMem limbs2 (fun a _ hi => outside a (by omega)), ?_⟩, digs6, ?_, frame6⟩
  · rw [quotient, hval, Nat.div_div_eq_div_mul, smallRadices_prod]
    rfl
  · intro l hl'
    rw [outside _ (by rw [ctrW_toNat hl']; omega), mem2 _ (.inl (by rw [ctrW_toNat hl']; omega)), mem1]
    exact hct l hl'

/-- Decode the thirteen slot digits and the 166 remaining digits. -/
theorem us_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 38) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 16974 28248 v ∧ v.pc = pcU 80 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 179 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨_, ⟨ls, hl, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have st0 := symRun_reloc usS38 usI38 (CodeAt.sub codeAt_us 38 3 (by decide)) u hpc trivial
  let s := usS38.res.st.toState u (usS38.res.pc.eval u + (pcU 38 - 0x1000#64))
  have reg0 : RegsPreserved [.x9, .x18] u s := SymState.regsPreserved usP38 u _
  have mem0 : ∀ a, s.getMem a = u.getMem a := SymState.memEq_of_nil usM38 u _
  have p0 : s.pc = pcU 41 := by simp only [s, SymState.toState_pc, usS38.res, E.eval]; decide
  have inv : ChunkInv s0 V 141 0 3 CTRP 0 s := by
    refine ⟨?_, ?_, ⟨ls, hl, hok, LimbsAt.of_getMem hla (fun a _ _ => mem0 a), ?_⟩, fun j hj => by omega,
      fun l hl => by rw [mem0]; exact hctr l hl,
      hfr.step hsp (c := [.x9, .x18]) (by decide) (by decide) reg0 (fun a _ => mem0 a)⟩
    · rfl
    · rfl
    · rw [hval]; simp [CTRP]
  obtain ⟨s1, st1, p1, inv1⟩ := us_chunk_loop0 s0 hsp V 3 0 rfl (by decide) s p0 inv
  obtain ⟨s2, st2, p2, inv2⟩ := us_slot_tail s0 hsp V s1 p1 inv1
  obtain ⟨s3, st3, p3, inv3⟩ := us_chunk_loop1 s0 hsp V 41 0 rfl (by decide) s2 p2 inv2
  obtain ⟨t, st4, pt, rest⟩ := us_chain_tail s0 hsp V s3 p3 inv3
  exact ⟨t, Steps.of_eq ((((st0.trans st1).trans st2).trans st3).trans st4) rfl rfl, pt, rest⟩

/-! ### Phase 4: zero final quotient (`190` steps) -/

def ZqInv (s0 base : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (37 - k) ∧
  (u.getReg .x7 = 0#64 ↔ ∀ i < k, ls.getD i 0 = 0) ∧ (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 84) (hinv : ZqInv s0 base ls k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 37 then pcU 89 else pcU 84) ∧
      ZqInv s0 base ls (k + 1) v ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  obtain ⟨h5, h6, h7, hmb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 84 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hst2 := symRun_reloc usS73 usI73 (CodeAt.sub codeAt_us 85 4 (by decide)) u1 hpc1 trivial
  set v := usS73.res.st.toState u1 (usS73.res.pc.eval u1 + (pcU 85 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved usP73 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM73 u1 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hlimb : (u.getWord32 (limbA k)).toNat = ls.getD k 0 := by
    rw [getWord32_congr hmb]; exact hla k (by unfold N_LIMBS; omega)
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, RegsPreserved.sigCat hr1 hr2 |>.mono
    (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS73.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS73.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS73.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS73.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), hx28]
    rw [BitVec.or_eq_zero_iff, h7, h5]
    have hz : ((u.getWord32 (BitVec.ofNat 64 (0x4800 + 4 * k))).zeroExtend 64 = 0#64) ↔ ls.getD k 0 = 0 := by
      rw [← hlimb]; constructor
      · intro h; have := congrArg BitVec.toNat h
        change (BitVec.setWidth 64 _).toNat = _ at this
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))] at this
        simpa [limbA] using this
      · intro h; apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 64 _).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))]
        simpa [limbA] using h
    rw [hz]
    constructor
    · rintro ⟨ha, hb⟩ i hi; by_cases hik : i = k
      · subst hik; exact hb
      · exact ha i (by omega)
    · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · intro a; rw [hm2, hm1, hmb]
  · exact (hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
      (c := [.x5, .x6, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_zq_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 84 → ZqInv s0 base ls k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 89 ∧ ZqInv s0 base ls 37 v ∧
        RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_zq_iter s0 base hsp ls hla k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1, hr1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2, hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

theorem us_zq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (u : MachineState) (hpc : u.pc = pcU 80) (hla : LimbsAt u ls) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 190 190 v ∧ v.pc = (if FracCodec.ofLimbs ls = 0 then pcU 90 else pcU 130) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS68 usI68 (CodeAt.sub codeAt_us 80 4 (by decide)) u hpc trivial
  set u0 := usS68.res.st.toState u (usS68.res.pc.eval u + (pcU 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP68 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM68 u _
  have hu0pc : u0.pc = pcU 84 := by simp only [hu0, SymState.toState_pc, usS68.res, E.eval]; decide
  have hinv0 : ZqInv s0 u ls 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS68.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS68.res, RegFile.get, E.eval] <;> try rfl
    · have hx7 : u0.getReg .x7 = 0#64 := by
        simp only [hu0, SymState.toState_getReg, usS68.res, RegFile.get, E.eval] <;> try rfl
      rw [hx7]; exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h7, hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u hsp ls hla 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS77 usI77 (CodeAt.sub codeAt_us 89 1 (by decide)) u1 hpc1 trivial
  set v := usS77.res.st.toState u1 (usS77.res.pc.eval u1 + (pcU 89 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP77 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM77 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, fun a => (hm2 a).trans (hmb a),
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  have hz : FracCodec.ofLimbs ls = 0 ↔ u1.getReg .x7 = 0#64 := by
    rw [ofLimbs_eq_zero_iff, h7, hlen]; rfl
  by_cases h0 : FracCodec.ofLimbs ls = 0
  · have hx : u1.getReg .x7 = 0#64 := hz.mp h0
    simp only [hv, SymState.toState_pc, usS77.res, E.eval, CmpOp.eval, hx, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, if_pos h0]; decide
  · have hne : u1.getReg .x7 ≠ 0#64 := fun h => h0 (hz.mpr h)
    simp only [hv, SymState.toState_pc, usS77.res, E.eval, CmpOp.eval, bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
    decide

/-! ### Phase 5: the `181`-node wire walk (`5 + 180 × 64 + 53` steps) -/

/-- Wire node `i` rebuilt from the signature bits and the decoded hi digits (`R` = node `12` is raw). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 13 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 13 then (sig.extractLsb' 2747 97).setWidth 129
  else if i < 139 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧ u.getReg .x20 = BitVec.ofNat 64 180 ∧
  HidigAt u V 179 ∧ CtrsAt u V ∧ (∀ k < i, NarrAt u k (wireNode sig V k)) ∧ UsFrame s0 u

/-- Registers the walk prefix may clobber. -/
def walkClobPre : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29]

theorem us_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcU 95)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = (if i = 13 then pcU 118 else pcU 101) ∧
      v.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      RegsPreserved walkClobPre u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw := wireW_ge i
  have hst0 := symRun_reloc usS83 usI83 (CodeAt.sub codeAt_us 95 2 (by decide)) u hpc trivial
  set u0 := usS83.res.st.toState u (usS83.res.pc.eval u + (pcU 95 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP83 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM83 u _
  have hu0pc : u0.pc = pcU 97 := by simp only [hu0, SymState.toState_pc, usS83.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu0, SymState.toState_getReg, usS83.res, RegFile.get, E.eval, h18]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu0, SymState.toState_getReg, usS83.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 97 0xe05ff0ef#32 0x1ffe04#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega) hu0a0 hu0a1
  have hst2 := symRun_reloc usS86 usI86 (CodeAt.sub codeAt_us 98 3 (by decide)) u1 hpc1 trivial
  set v := usS86.res.st.toState u1 (usS86.res.pc.eval u1 + (pcU 98 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x14] u1 v := SymState.regsPreserved usP86 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM86 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide)), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x5, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS86.res, E.eval, CmpOp.eval, hu1x9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · simp only [hv, SymState.toState_getReg, usS86.res, RegFile.get, E.eval, hx12]

/-- Registers the `R` section may clobber. -/
def walkClobR : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x28, .x29]

theorem us_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (u : MachineState) (hpc : u.pc = pcU 118)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13)) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = pcU 124 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos 13 + 64) 33) ∧ v.getReg .x16 = 0#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (13 + 1)) ∧
      RegsPreserved walkClobR u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hw12 : wirePos 13 = 2747 := rfl
  have hst0 := symRun_reloc usS106 usI106 (CodeAt.sub codeAt_us 118 2 (by decide)) u hpc trivial
  set u0 := usS106.res.st.toState u (usS106.res.pc.eval u + (pcU 118 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP106 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM106 u _
  have hu0pc : u0.pc = pcU 120 := by simp only [hu0, SymState.toState_pc, usS106.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 120 0xda9ff0ef#32 0x1ffda8#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) (wirePos 13 + 64) 33
    (by norm_num) (by norm_num) (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS106.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, usS106.res, RegFile.get, E.eval] <;> try rfl)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos 13) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc usS109 usI109 (CodeAt.sub codeAt_us 121 3 (by decide)) u1 hpc1 trivial
  set v := usS109.res.st.toState u1 (usS109.res.pc.eval u1 + (pcU 121 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x15, .x16, .x18] u1 v := SymState.regsPreserved usP109 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM109 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS109.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS109.res, RegFile.get, E.eval, hx12]
  · simp only [hv, SymState.toState_getReg, usS109.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, usS109.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
    rw [show (97#64 : Word) = BitVec.ofNat 64 97 from rfl, bv_ofNat_add, show wirePos 13 + 97 = wirePos (13 + 1) from rfl]

/-- Registers the FRAC-node middle section may clobber (`a4`, `s1`, `s4` are kept). -/
def walkClobMid : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x19, .x21, .x28, .x29]

theorem us_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 180) (hR : i ≠ 13) (u : MachineState) (hpc : u.pc = pcU 101)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i)) (hhd : HidigAt u V 179) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 32 32 v ∧ v.pc = pcU 124 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) |||
        (BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i) ∧
      v.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hnb := wireNb_cases i
  have hw : wirePos (i + 1) = wirePos i + wireNb i + 64 := by
    rw [wirePos_succ hi]; unfold wireW; rw [if_neg hR]; omega
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hhc : hcount i < 179 := by unfold hcount; split_ifs <;> omega
  have hst0 := symRun_reloc usS89 usI89 (CodeAt.sub codeAt_us 101 6 (by decide)) u hpc trivial
  set u0 := usS89.res.st.toState u (usS89.res.pc.eval u + (pcU 101 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u u0 := SymState.regsPreserved usP89 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM89 u _
  have hu0pc : u0.pc = pcU 107 := by simp only [hu0, SymState.toState_pc, usS89.res, E.eval]; decide
  have hu0x21 : u0.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS89.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS89.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, usS89.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 107 0xdddff0ef#32 0x1ffddc#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (by omega) (by omega) (by omega) hu0x10 hu0x11
  have hu1x19 : u1.getReg .x19 = hidigA (hcount i) := by rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  obtain ⟨u2, hs2, hpc2, hx5, hr2, hm2⟩ := step_lbu codeAt_us 108 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u1 hpc1 (by
      rw [hu1x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hd : u2.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx5, hu1x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt141 _ _) (by norm_num)), getByte_congr hm1, getByte_congr hm0]
    exact hhd (hcount i) hhc
  have hst3 := symRun_reloc usS97 usI97 (CodeAt.sub codeAt_us 109 9 (by decide)) u2 hpc2 trivial
  set v := usS97.res.st.toState u2 (usS97.res.pc.eval u2 + (pcU 109 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u2 v := SymState.regsPreserved usP97 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM97 u2 _
  have hu2x21 : u2.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    rw [hr2 .x21 (by decide), hr1 .x21 (by decide), hu0x21]
  have hu2x12 : u2.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) := by
    rw [hr2 .x12 (by decide), hx12]
  have hsh : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
  have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).mono (by decide),
    fun a => (((hm3 a).trans (hm2 a)).trans (hm1 a)).trans (hm0 a),
    (hfr1.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)).step hsp
      (c := [.x6, .x7, .x15, .x16, .x18, .x19]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, usS97.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS97.res, RegFile.get, E.eval, BinOp.eval, hu2x12, hd, hu2x21, hsh]
  · simp only [hv, SymState.toState_getReg, usS97.res, RegFile.get, E.eval, BinOp.eval, hd, hu2x21, hsub, hsh2]
  · simp only [hv, SymState.toState_getReg, usS97.res, RegFile.get, E.eval, BinOp.eval, hu2x21]
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw]
  · simp only [hv, SymState.toState_getReg, usS97.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ hR, Nat.add_assoc]

theorem us_walk_join (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (V i : Nat)
    (hi : i < 180) (u : MachineState) (hpc : u.pc = pcU 124) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1))) (h20 : u.getReg .x20 = BitVec.ofNat 64 180)
    (hhd : HidigAt u V 179) (hct : CtrsAt u V) (hn : ∀ k < i, NarrAt u k (wireNode sig V k)) (hfr : UsFrame s0 u)
    (h14 : u.getReg .x14 = nodeLo0 (wireNode sig V i)) (h15 : u.getReg .x15 = nodeLo1 (wireNode sig V i))
    (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i))) :
    ∃ v, Steps verifyImage u 11 11 v ∧ v.pc = (if i + 1 < 180 then pcU 95 else pcU 128) ∧
      WalkInv s0 sig V (i + 1) v := by
  have hst0 := symRun_reloc usS112 usI112 (CodeAt.sub codeAt_us 124 1 (by decide)) u hpc trivial
  set u0 := usS112.res.st.toState u (usS112.res.pc.eval u + (pcU 124 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP112 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM112 u _
  have hu0pc : u0.pc = pcU 125 := by simp only [hu0, SymState.toState_pc, usS112.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hnar, hoth, hr1, hm1, hfr1⟩ := us_call_wsn s0 hsp 125 0xb0dff0ef#32 0x1ffb0c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, usS112.res, RegFile.get, E.eval, h9]) (wireNode sig V i)
    (by rw [hr0 .x14 (by decide), h14]) (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  have hst2 := symRun_reloc usS114 usI114 (CodeAt.sub codeAt_us 126 2 (by decide)) u1 hpc1 trivial
  set v := usS114.res.st.toState u1 (usS114.res.pc.eval u1 + (pcU 126 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved usP114 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM114 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x20 : u1.getReg .x20 = BitVec.ofNat 64 180 := by rw [hr1 .x20 (by decide), hr0 .x20 (by decide), h20]
  have hfar : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x4680 ≤ a.toNat) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm2, hm1 a (by omega), hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS114.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x20]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 180
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS114.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  · rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · rw [hr2 .x20 (by decide), hu1x20]
  · intro j hj
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
    exact hhd j hj
  · intro l hl; rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · intro k hk
    have hnv : ∀ j nd, NarrAt u1 j nd → NarrAt v j nd := fun j nd ⟨e0, e8, e16⟩ =>
      ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩
    by_cases hki : k = i
    · subst hki; exact hnv _ _ hnar
    · refine hnv _ _ (hoth k _ (by unfold N_NARR; omega) hki ?_)
      obtain ⟨e0, e8, e16⟩ := hn k (by omega)
      exact ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

/-- Steps of walk iteration `i` (`53` for `R`, `64` otherwise). -/
def wcost (i : Nat) : Nat := if i = 13 then 53 else 64

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcU 95)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 180 then pcU 95 else pcU 128) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, h14, hr1, hm1, hfr1⟩ := us_walk_pre s0 hsp sig hsig i hi u hpc h9 h18 hfr
  have hnarr1 : ∀ k < i, NarrAt u1 k (wireNode sig V k) := fun k hk =>
    let ⟨e0, e8, e16⟩ := hn k hk; ⟨by rw [hm1, e0], by rw [hm1, e8], by rw [hm1, e16]⟩
  by_cases hR : i = 13
  · subst hR
    rw [if_pos rfl] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', hr2, hm2, hfr2⟩ := us_walk_r s0 hsp sig hsig u1 hpc1
      (by rw [hr1 .x18 (by decide), h18]) hfr1
    have hnode : wireNode sig V 13 = (sig.extractLsb' (wirePos 13) 97).setWidth 129 := by
      unfold wireNode wirePos; simp
    obtain ⟨r0, r1, r2⟩ := rNode_regs sig (wirePos 13)
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V 13 hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18'
      (by rw [hr2 .x19 (by decide), hr1 .x19 (by decide), h19, show hcount (13 + 1) = hcount 13 from rfl])
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      (by rw [hr2 .x14 (by decide), h14, hnode, r0]) (by rw [h15, hnode, r1]) (by rw [h16, hnode, r2])
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost]) (by simp [wcost]), hpc3, hinv⟩
  · rw [if_neg hR] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', h19', hr2, hm2, hfr2⟩ := us_walk_lo s0 hsp sig hsig V i hi hR u1
      hpc1 (by rw [hr1 .x9 (by decide), h9]) (by rw [hr1 .x18 (by decide), h18])
      (by rw [hr1 .x19 (by decide), h19]) (fun j hj => by unfold MachineState.getByte; rw [hm1]; exact hhd j hj) hfr1
    have hregs : u2.getReg .x14 = nodeLo0 (wireNode sig V i) ∧ u2.getReg .x15 = nodeLo1 (wireNode sig V i) ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i)) := by
      by_cases h12 : i < 13
      · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V i) := by
          unfold wireNode; rw [if_pos h12]
        have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos (by omega)]
        have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
        obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt141 _ _) (by norm_num))
        rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
      · by_cases h141 : i < 139
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h12, if_neg hR, if_pos h141]
          have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg (by omega), if_pos h141]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          have hd : hdig V (i - 1) < 128 := by
            have := hdig_lt V (i - 1); unfold hiRad at this; rw [if_neg (by omega)] at this; omega
          obtain ⟨r0, r1, r2⟩ := node122_regs sig (wirePos i) (hdig V (i - 1)) hd
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h12, if_neg hR, if_neg h141]
          have hnb : wireNb i = 57 := by unfold wireNb; rw [if_neg (by omega), if_neg h141]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans (hdig_lt141 _ _) (by norm_num))
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V i hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18' h19'
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      hregs.1 hregs.2.1 hregs.2.2
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost, hR]) (by simp [wcost, hR]), hpc3, hinv⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => wcost k + wsum (k + 1) m

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ m i, i + m = 180 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 95 → WalkInv s0 sig V i u →
      ∃ v, Steps verifyImage u (wsum i m) (wsum i m) v ∧ v.pc = pcU 128 ∧ WalkInv s0 sig V 180 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 180 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [wsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem wsum_walk : wsum 0 180 = 11509 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 90) (hhd : HidigAt u V 179) (hct : CtrsAt u V)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 11514 11514 v ∧ v.pc = pcU 128 ∧ (∀ k < 180, NarrAt v k (wireNode sig V k)) ∧
      CtrsAt v V ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS78 usI78 (CodeAt.sub codeAt_us 90 5 (by decide)) u hpc trivial
  set u0 := usS78.res.st.toState u (usS78.res.pc.eval u + (pcU 90 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP78 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM78 u _
  have hu0pc : u0.pc = pcU 95 := by simp only [hu0, SymState.toState_pc, usS78.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j hj => by unfold MachineState.getByte; rw [hm0]; exact hhd j hj,
      fun l hl => by rw [hm0]; exact hct l hl, fun k hk => by omega,
      hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS78.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS78.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS78.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS78.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, ⟨_, _, _, _, _, hct1, hn1, hfr1⟩⟩ :=
    us_walk_loop s0 hsp sig hsig V 180 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hn1, hct1, hfr1⟩

/-! ### Epilogues -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    {start len : Nat} {fuel : Nat} {r : Result} (hrun : symRun {} ((usLit.drop start).take len) 0x1000#64 fuel = some r)
    (hind : allPcIndep ((usLit.drop start).take len) = true) (hlen : start + len ≤ usLit.length)
    (hpc : u.pc = pcU start) (hpcr : r.pc.eval u + (pcU start - 0x1000#64) = pcU 133)
    (hobl : r.obligs u ↔ accessValid (u.getReg .x2) 8 = true)
    (hx1 : (r.st.toState u (pcU 133)).getReg .x1 = u.getMem (u.getReg .x2))
    (hx2 : (r.st.toState u (pcU 133)).getReg .x2 = u.getReg .x2 + 16#64)
    (hpres : regFilePreserved [.x1, .x2, .x10] r.st.regs = true) (hmem : r.st.mem = []) :
    ∃ v, Steps verifyImage u (r.steps + 1) (r.cycles + 1) v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x10 = (r.st.toState u (pcU 133)).getReg .x10 ∧ v.getReg .x1 = s0.getReg .x1 ∧
      v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hob : r.obligs u := hobl.mpr (by
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega))
  have hst := symRun_reloc hrun hind (CodeAt.sub codeAt_us start len hlen) u hpc hob
  rw [hpcr] at hst
  set w := r.st.toState u (pcU 133) with hw
  have hret := Steps.of_ret codeAt_us 133 rfl w (by rw [hw, SymState.toState_pc])
  have hr : RegsPreserved [.x1, .x2, .x10] u w := SymState.regsPreserved hpres u _
  have hm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil hmem u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by rw [hx1, hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by rw [hx2, hfr.sp, spU_add16]
  refine ⟨_, hst.trans hret, ?_, by rw [MachineState.getReg_setPC], by rw [MachineState.getReg_setPC, hw1],
    by rw [MachineState.getReg_setPC, hw2], fun q hq => by rw [MachineState.getReg_setPC]; exact (hr q (fun h => hq
      (by simp at h; rcases h with rfl | rfl | rfl <;> decide))).trans (hfr.regs q hq),
    fun a => by rw [MachineState.getMem_setPC, hm]⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

theorem us_ret_ok (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 128)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 0#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS116 usI116 (CodeAt.sub codeAt_us 128 2 (by decide)) u hpc trivial
  set u0 := usS116.res.st.toState u (usS116.res.pc.eval u + (pcU 128 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM116 u _
  have hu0pc : u0.pc = pcU 131 := by simp only [hu0, SymState.toState_pc, usS116.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0 hfr0 usS119 usI119 (by decide) hu0pc
    (by simp only [usS119.res, E.eval]; decide)
    (by simp only [Result.obligs, usS119.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS119.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS119.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM119
  refine ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, ?_, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS119.res, RegFile.get, E.eval]
  simp only [hu0, SymState.toState_getReg, usS116.res, RegFile.get, E.eval] <;> try rfl

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 130)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 1#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u hfr usS118 usI118 (by decide) hpc
    (by simp only [usS118.res, E.eval]; decide)
    (by simp only [Result.obligs, usS118.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS118.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS118.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM118
  refine ⟨v, Steps.of_eq hs1 rfl rfl, hpc1, ?_, hx1, hx2, hr1, hm1⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS118.res, RegFile.get, E.eval] <;> try rfl

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1174).toNat = sig.toNat % 2 ^ 1174 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_pad {sig : Bytes S_BYTES} (h : sig.getLsbD 23055 = true) : decodeSig sig = none := by
  unfold decodeSig; rw [if_neg (by rw [h]; decide)]

theorem decodeSig_big {sig : Bytes S_BYTES} (h0 : sig.getLsbD 23055 = false)
    (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1174) : decodeSig sig = none := by
  unfold decodeSig; rw [if_pos h0, extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

/-- A successful decode is exactly what `unpack_sig` computes: pad clear, `SMALL` canonical, `NARR` holds
    `wireNode` and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.getLsbD 23055 = false ∧ sig.toNat % 2 ^ 1174 < smallRadices.prod ∧
    (∀ i < 180, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1174) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1174) / ctrProd l.val) % htWireRadix l.val) := by
  obtain ⟨ds, hds, hpad, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1174 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  refine ⟨hpad, hlt, ?_, ?_⟩
  · intro i hi
    unfold wireNode
    by_cases h12 : i < 13
    · rw [if_pos h12]
      have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h12]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1174 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (4 + i) 0) = _
      rw [decode_small_hi V (by omega)]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 13
      · subst hR
        rw [if_neg h12, if_pos rfl, show narrNodeOf p 13 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h12, if_neg hR]
        by_cases h141 : i < 139
        · rw [if_pos h141]
          have hw : wirePos i = 2844 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h141]
          have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2844 + 122 * (i - 14)) 122)
            ((FracCodec.decode smallRadices V).getD (17 + (i - 14)) 0) = _
          rw [show 17 + (i - 14) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
        · rw [if_neg h141]
          have hw : wirePos i = 18094 + 121 * (i - 139) := by unfold wirePos; rw [if_neg (by omega), if_neg h141]
          have e : narrNodeOf p i = p.merkle ⟨i - 139, by unfold MERKLE_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos hi]
          rw [e, hmk]
          show merkleOfParts (sig.extractLsb' (18094 + 121 * (i - 139)) 121)
            ((FracCodec.decode smallRadices V).getD (142 + (i - 139)) 0) = _
          rw [show 142 + (i - 139) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Steps / cycles of `unpack_sig` on the accept path (reject paths: pad `26 / 26`, `SMALL ≥ ∏` `18,976 / 31,228`). -/
def US_STEPS : Nat := 30359
def US_CYCLES : Nat := 42521

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised, `unpack_sig` returns to `ra` with `a0 = 1` iff `decodeSig sig = none`;
    on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAt t p` and `CTRS[1 + l] = p.ctrsHt l`, in exactly
    `30,555` steps / `42,807` cycles (always `≤`). Only `usMem sp` (`CTRS[1..4]`, `NARR`, `LIMBS`/`HIDIG`, its
    `16`-byte stack slot) and `unpackSigClob` change. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAt t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1174 with hV
  have hregs : ∀ v : MachineState, v.getReg .x1 = s.getReg .x1 → v.getReg .x2 = s.getReg .x2 →
      RegsPreserved usClob s v → RegsPreserved unpackSigClob s v := by
    intro v h1 h2 hr r hr'
    by_cases e1 : r = .x1
    · subst e1; exact h1
    · by_cases e2 : r = .x2
      · subst e2; exact h2
      · exact hr r (by simp only [usClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
                       tauto)
  have hmemF : ∀ u v : MachineState, UsFrame s u → (∀ a, v.getMem a = u.getMem a) →
      MemEqOutside (usMem (s.getReg .x2)) s v := fun u v hf hm a ha => (hm a).trans (hf.mem a ha)
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) sig hsig hsp
  by_cases hpad : sig.getLsbD 23055 = true
  · rw [if_pos hpad] at hpc0
    obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_ret_fail s hsp t0 hpc0 hfr0
    have hnone := decodeSig_pad hpad
    refine ⟨t, 26, 26, Steps.of_eq (hs0.trans hs1) rfl rfl, by unfold US_STEPS; norm_num,
      by unfold US_CYCLES; norm_num, hpc1, hregs t hx1 hx2 hr1, hmemF t0 t hfr0 hm1, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp
  · have hpad' : sig.getLsbD 23055 = false := by simpa using hpad
    rw [if_neg hpad] at hpc0
    obtain ⟨t1, hs1, hpc1, h9, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
    have hV1174 : V < 2 ^ 1174 := Nat.mod_lt _ (by positivity)
    have hinv2 : CtrInv s V 0 t1 := by
      refine ⟨h9, ⟨limbsOfNat 37 V, limbsOfNat_length 37 V, limbsOfNat_ok 37 V, hl1, ?_⟩, fun k hk => by omega,
        hfr1⟩
      rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1174 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
      simp [ctrProd]
    obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
    obtain ⟨t5, hs5, hpc5, ⟨ls5, hlen5, hok5, hla5, hval5⟩, hhd5, hct5, hfr5⟩ :=
      us_chunks s hsp V t2 hpc2 hinv2'
    obtain ⟨t6, hs6, hpc6, hm6, hr6, hfr6⟩ := us_zq s hsp ls5 hlen5 t5 hpc5 hla5 hfr5
    have hzero : FracCodec.ofLimbs ls5 = 0 ↔ V < smallRadices.prod := by
      rw [hval5, Nat.div_eq_zero_iff]
      constructor
      · rintro (h | h)
        · exfalso; have := FracCodec.prod_pos smallRadices_pos; omega
        · exact h
      · intro h; exact Or.inr h
    by_cases hz : FracCodec.ofLimbs ls5 = 0
    · rw [if_pos hz] at hpc6
      obtain ⟨t7, hs7, hpc7, hn7, hct7, hfr7⟩ := us_walk s hsp sig hsig V t6 hpc6
        (fun j hj => by rw [getByte_congr hm6]; exact hhd5 j hj) (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
      obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_ok s hsp t7 hpc7 hfr7
      have hlt := hzero.mp hz
      have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs7 |>.trans hs8
      refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc8, hregs t hx1 hx2 hr8,
        hmemF t7 t hfr7 hm8, ?_, ?_⟩
      · intro hnone
        exfalso
        unfold decodeSig at hnone
        rw [if_pos hpad', extract0_toNat, ← hV] at hnone
        cases hd : FracCodec.decodeChecked smallRadices V with
        | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
        | some ds => rw [hd] at hnone; simp at hnone
      · intro p hp
        obtain ⟨_, _, hwire, hctrs⟩ := decodeSig_wire hp
        refine ⟨rfl, rfl, hx10, fun i hi => ?_, fun l => ?_⟩
        · rw [hwire i (by unfold N_NARR at hi; omega)]
          obtain ⟨e0, e8, e16⟩ := hn7 i (by unfold N_NARR at hi; omega)
          exact ⟨by rw [hm8, e0], by rw [hm8, e8], by rw [hm8, e16]⟩
        · rw [hm8, hct7 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
    · rw [if_neg hz] at hpc6
      obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
      have hnone : decodeSig sig = none := decodeSig_big hpad' (by
        have := mt hzero.mpr hz; omega)
      have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs8
      refine ⟨t, 18844, 31006, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num, by unfold US_CYCLES; norm_num,
        hpc8, hregs t hx1 hx2 hr8, hmemF t6 t hfr6 hm8, fun _ => hx10, ?_⟩
      intro p hp; rw [hnone] at hp; cases hp

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAt t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
