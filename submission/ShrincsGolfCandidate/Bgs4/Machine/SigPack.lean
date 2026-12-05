import ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec

/-!
# The 2,888-byte signer packer

The mixed-radix accumulator writes the 37 wire limbs into signature memory.
The 181 raw fields follow at bit 1178. The limb scratch area and the signature
buffer start at zero and the packer preserves the rest of the signer state.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigPack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignBgsTree
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SignSigMem
open ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### Code slices and symbolic blocks -/

def psLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x0b300493#32, 0x00c00293#32, 0x06548263#32, 0x09000293#32,
  0x04548e63#32, 0x09900293#32, 0x04548a63#32, 0x0a200293#32, 0x04548663#32, 0x0ac00293#32,
  0x04548263#32, 0x00048513#32, 0xf14ff0ef#32, 0x08d4b293#32, 0x00d4b313#32, 0x03928393#32,
  0x406383b3#32, 0x0077d5b3#32, 0x04000e13#32, 0x407e0e33#32, 0x01c81e33#32, 0x01c5e5b3#32,
  0x04100513#32, 0x04400e13#32, 0x026e0e33#32, 0x01c50533#32, 0xf19ff0ef#32, 0xfff48493#32,
  0xf804dae3#32, 0x0b400513#32, 0xeccff0ef#32, 0x02a7d593#32, 0x0001de37#32, 0xfb1e0e13#32,
  0x03c5d5b3#32, 0x01200513#32, 0xef1ff0ef#32, 0x00300493#32, 0x00749293#32, 0x00003337#32,
  0xc0030313#32, 0x006282b3#32, 0x0682b503#32, 0x0702be03#32, 0x0782be83#32, 0x0582bf03#32,
  0xe8cff0ef#32, 0x01d7d5b3#32, 0x03c5d5b3#32, 0x000f0513#32, 0xeb9ff0ef#32, 0xfff48493#32,
  0xfc04d4e3#32, 0x00300493#32, 0x00749293#32, 0x00003337#32, 0xc0030313#32, 0x006282b3#32,
  0x0402b503#32, 0x00349293#32, 0x00001337#32, 0x35830313#32, 0x006282b3#32, 0x0002b583#32,
  0xe81ff0ef#32, 0xfff48493#32, 0xfc04d8e3#32, 0x000052b7#32, 0x80028293#32, 0x05000313#32,
  0x02500393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32,
  0xfe0396e3#32, 0x00000493#32, 0x49a00913#32, 0x0b500993#32, 0x00048513#32, 0xe00ff0ef#32,
  0x00090513#32, 0x04000593#32, 0x00070613#32, 0xe5dff0ef#32, 0x00c00293#32, 0x04548063#32,
  0x09000293#32, 0x04548063#32, 0x09900293#32, 0x02548c63#32, 0x0a200293#32, 0x02548c63#32,
  0x0ac00293#32, 0x02548863#32, 0x0b400293#32, 0x02548863#32, 0x08d4b293#32, 0x00d4b313#32,
  0x03928593#32, 0x406585b3#32, 0x0200006f#32, 0x01d00593#32, 0x0180006f#32, 0x02500593#32,
  0x0100006f#32, 0x02b00593#32, 0x0080006f#32, 0x02a00593#32, 0x04090513#32, 0x00078613#32,
  0xdf1ff0ef#32, 0x00b90933#32, 0x04090913#32, 0x00148493#32, 0xf734c8e3#32, 0x00013083#32,
  0x01010113#32, 0x00008067#32]

def psB0 : List (BitVec 32) := (psLit.drop 0).take 2
shrincs_block psS0 := symRun {} psB0 0x1000#64 9
theorem psI0 : allPcIndep psB0 = true := rfl
theorem psP0 : regFilePreserved [.x2, .x5, .x6] psS0.res.st.regs = true := rfl
def psB2 : List (BitVec 32) := (psLit.drop 2).take 1
shrincs_block psS2 := symRun {} psB2 0x1000#64 5
theorem psI2 : allPcIndep psB2 = true := rfl
theorem psP2 : regFilePreserved [.x9] psS2.res.st.regs = true := rfl
theorem psM2 : psS2.res.st.mem = [] := rfl
def psB3 : List (BitVec 32) := (psLit.drop 3).take 2
shrincs_block psS3 := symRun {} psB3 0x1000#64 6
theorem psI3 : allPcIndep psB3 = true := rfl
theorem psP3 : regFilePreserved [.x5] psS3.res.st.regs = true := rfl
theorem psM3 : psS3.res.st.mem = [] := rfl
def psB5 : List (BitVec 32) := (psLit.drop 5).take 2
shrincs_block psS5 := symRun {} psB5 0x1000#64 6
theorem psI5 : allPcIndep psB5 = true := rfl
theorem psP5 : regFilePreserved [.x5] psS5.res.st.regs = true := rfl
theorem psM5 : psS5.res.st.mem = [] := rfl
def psB7 : List (BitVec 32) := (psLit.drop 7).take 2
shrincs_block psS7 := symRun {} psB7 0x1000#64 6
theorem psI7 : allPcIndep psB7 = true := rfl
theorem psP7 : regFilePreserved [.x5] psS7.res.st.regs = true := rfl
theorem psM7 : psS7.res.st.mem = [] := rfl
def psB9 : List (BitVec 32) := (psLit.drop 9).take 2
shrincs_block psS9 := symRun {} psB9 0x1000#64 6
theorem psI9 : allPcIndep psB9 = true := rfl
theorem psP9 : regFilePreserved [.x5] psS9.res.st.regs = true := rfl
theorem psM9 : psS9.res.st.mem = [] := rfl
def psB11 : List (BitVec 32) := (psLit.drop 11).take 2
shrincs_block psS11 := symRun {} psB11 0x1000#64 6
theorem psI11 : allPcIndep psB11 = true := rfl
theorem psP11 : regFilePreserved [.x5] psS11.res.st.regs = true := rfl
theorem psM11 : psS11.res.st.mem = [] := rfl
def psB13 : List (BitVec 32) := (psLit.drop 13).take 1
shrincs_block psS13 := symRun {} psB13 0x1000#64 5
theorem psI13 : allPcIndep psB13 = true := rfl
theorem psP13 : regFilePreserved [.x10] psS13.res.st.regs = true := rfl
theorem psM13 : psS13.res.st.mem = [] := rfl
def psB15 : List (BitVec 32) := (psLit.drop 15).take 13
shrincs_block psS15 := symRun {} psB15 0x1000#64 17
theorem psI15 : allPcIndep psB15 = true := rfl
theorem psP15 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28] psS15.res.st.regs = true := rfl
theorem psM15 : psS15.res.st.mem = [] := rfl
def psB29 : List (BitVec 32) := (psLit.drop 29).take 2
shrincs_block psS29 := symRun {} psB29 0x1000#64 6
theorem psI29 : allPcIndep psB29 = true := rfl
theorem psP29 : regFilePreserved [.x9] psS29.res.st.regs = true := rfl
theorem psM29 : psS29.res.st.mem = [] := rfl
def psB31 : List (BitVec 32) := (psLit.drop 31).take 1
shrincs_block psS31 := symRun {} psB31 0x1000#64 5
theorem psI31 : allPcIndep psB31 = true := rfl
theorem psP31 : regFilePreserved [.x10] psS31.res.st.regs = true := rfl
theorem psM31 : psS31.res.st.mem = [] := rfl
def psB33 : List (BitVec 32) := (psLit.drop 33).take 5
shrincs_block psS33 := symRun {} psB33 0x1000#64 9
theorem psI33 : allPcIndep psB33 = true := rfl
theorem psP33 : regFilePreserved [.x10, .x11, .x28] psS33.res.st.regs = true := rfl
theorem psM33 : psS33.res.st.mem = [] := rfl
def psB39 : List (BitVec 32) := (psLit.drop 39).take 1
shrincs_block psS39 := symRun {} psB39 0x1000#64 5
theorem psI39 : allPcIndep psB39 = true := rfl
theorem psP39 : regFilePreserved [.x9] psS39.res.st.regs = true := rfl
theorem psM39 : psS39.res.st.mem = [] := rfl
def psB40 : List (BitVec 32) := (psLit.drop 40).take 8
shrincs_block psS40 := symRun {} psB40 0x1000#64 12
theorem psI40 : allPcIndep psB40 = true := rfl
theorem psP40 : regFilePreserved [.x5, .x6, .x10, .x28, .x29, .x30] psS40.res.st.regs = true := rfl
theorem psM40 : psS40.res.st.mem = [] := rfl
def psB49 : List (BitVec 32) := (psLit.drop 49).take 3
shrincs_block psS49 := symRun {} psB49 0x1000#64 7
theorem psI49 : allPcIndep psB49 = true := rfl
theorem psP49 : regFilePreserved [.x10, .x11] psS49.res.st.regs = true := rfl
theorem psM49 : psS49.res.st.mem = [] := rfl
def psB53 : List (BitVec 32) := (psLit.drop 53).take 2
shrincs_block psS53 := symRun {} psB53 0x1000#64 6
theorem psI53 : allPcIndep psB53 = true := rfl
theorem psP53 : regFilePreserved [.x9] psS53.res.st.regs = true := rfl
theorem psM53 : psS53.res.st.mem = [] := rfl
def psB55 : List (BitVec 32) := (psLit.drop 55).take 1
shrincs_block psS55 := symRun {} psB55 0x1000#64 5
theorem psI55 : allPcIndep psB55 = true := rfl
theorem psP55 : regFilePreserved [.x9] psS55.res.st.regs = true := rfl
theorem psM55 : psS55.res.st.mem = [] := rfl
def psB56 : List (BitVec 32) := (psLit.drop 56).take 10
shrincs_block psS56 := symRun {} psB56 0x1000#64 14
theorem psI56 : allPcIndep psB56 = true := rfl
theorem psP56 : regFilePreserved [.x5, .x6, .x10, .x11] psS56.res.st.regs = true := rfl
theorem psM56 : psS56.res.st.mem = [] := rfl
def psB67 : List (BitVec 32) := (psLit.drop 67).take 2
shrincs_block psS67 := symRun {} psB67 0x1000#64 6
theorem psI67 : allPcIndep psB67 = true := rfl
theorem psP67 : regFilePreserved [.x9] psS67.res.st.regs = true := rfl
theorem psM67 : psS67.res.st.mem = [] := rfl
def psB69 : List (BitVec 32) := (psLit.drop 69).take 4
shrincs_block psS69 := symRun {} psB69 0x1000#64 8
theorem psI69 : allPcIndep psB69 = true := rfl
theorem psP69 : regFilePreserved [.x5, .x6, .x7] psS69.res.st.regs = true := rfl
theorem psM69 : psS69.res.st.mem = [] := rfl
def psB75 : List (BitVec 32) := (psLit.drop 75).take 4
shrincs_block psS75 := symRun {} psB75 0x1000#64 8
theorem psI75 : allPcIndep psB75 = true := rfl
theorem psP75 : regFilePreserved [.x5, .x6, .x7] psS75.res.st.regs = true := rfl
theorem psM75 : psS75.res.st.mem = [] := rfl
def psB79 : List (BitVec 32) := (psLit.drop 79).take 3
shrincs_block psS79 := symRun {} psB79 0x1000#64 7
theorem psI79 : allPcIndep psB79 = true := rfl
theorem psP79 : regFilePreserved [.x9, .x18, .x19] psS79.res.st.regs = true := rfl
theorem psM79 : psS79.res.st.mem = [] := rfl
def psB82 : List (BitVec 32) := (psLit.drop 82).take 1
shrincs_block psS82 := symRun {} psB82 0x1000#64 5
theorem psI82 : allPcIndep psB82 = true := rfl
theorem psP82 : regFilePreserved [.x10] psS82.res.st.regs = true := rfl
theorem psM82 : psS82.res.st.mem = [] := rfl
def psB84 : List (BitVec 32) := (psLit.drop 84).take 3
shrincs_block psS84 := symRun {} psB84 0x1000#64 7
theorem psI84 : allPcIndep psB84 = true := rfl
theorem psP84 : regFilePreserved [.x10, .x11, .x12] psS84.res.st.regs = true := rfl
theorem psM84 : psS84.res.st.mem = [] := rfl
def psB88 : List (BitVec 32) := (psLit.drop 88).take 2
shrincs_block psS88 := symRun {} psB88 0x1000#64 6
theorem psI88 : allPcIndep psB88 = true := rfl
theorem psP88 : regFilePreserved [.x5] psS88.res.st.regs = true := rfl
theorem psM88 : psS88.res.st.mem = [] := rfl
def psB90 : List (BitVec 32) := (psLit.drop 90).take 2
shrincs_block psS90 := symRun {} psB90 0x1000#64 6
theorem psI90 : allPcIndep psB90 = true := rfl
theorem psP90 : regFilePreserved [.x5] psS90.res.st.regs = true := rfl
theorem psM90 : psS90.res.st.mem = [] := rfl
def psB92 : List (BitVec 32) := (psLit.drop 92).take 2
shrincs_block psS92 := symRun {} psB92 0x1000#64 6
theorem psI92 : allPcIndep psB92 = true := rfl
theorem psP92 : regFilePreserved [.x5] psS92.res.st.regs = true := rfl
theorem psM92 : psS92.res.st.mem = [] := rfl
def psB94 : List (BitVec 32) := (psLit.drop 94).take 2
shrincs_block psS94 := symRun {} psB94 0x1000#64 6
theorem psI94 : allPcIndep psB94 = true := rfl
theorem psP94 : regFilePreserved [.x5] psS94.res.st.regs = true := rfl
theorem psM94 : psS94.res.st.mem = [] := rfl
def psB96 : List (BitVec 32) := (psLit.drop 96).take 2
shrincs_block psS96 := symRun {} psB96 0x1000#64 6
theorem psI96 : allPcIndep psB96 = true := rfl
theorem psP96 : regFilePreserved [.x5] psS96.res.st.regs = true := rfl
theorem psM96 : psS96.res.st.mem = [] := rfl
def psB98 : List (BitVec 32) := (psLit.drop 98).take 2
shrincs_block psS98 := symRun {} psB98 0x1000#64 6
theorem psI98 : allPcIndep psB98 = true := rfl
theorem psP98 : regFilePreserved [.x5] psS98.res.st.regs = true := rfl
theorem psM98 : psS98.res.st.mem = [] := rfl
def psB100 : List (BitVec 32) := (psLit.drop 100).take 5
shrincs_block psS100 := symRun {} psB100 0x1000#64 9
theorem psI100 : allPcIndep psB100 = true := rfl
theorem psP100 : regFilePreserved [.x5, .x6, .x11] psS100.res.st.regs = true := rfl
theorem psM100 : psS100.res.st.mem = [] := rfl
def psB105 : List (BitVec 32) := (psLit.drop 105).take 2
shrincs_block psS105 := symRun {} psB105 0x1000#64 6
theorem psI105 : allPcIndep psB105 = true := rfl
theorem psP105 : regFilePreserved [.x11] psS105.res.st.regs = true := rfl
theorem psM105 : psS105.res.st.mem = [] := rfl
def psB107 : List (BitVec 32) := (psLit.drop 107).take 2
shrincs_block psS107 := symRun {} psB107 0x1000#64 6
theorem psI107 : allPcIndep psB107 = true := rfl
theorem psP107 : regFilePreserved [.x11] psS107.res.st.regs = true := rfl
theorem psM107 : psS107.res.st.mem = [] := rfl
def psB109 : List (BitVec 32) := (psLit.drop 109).take 2
shrincs_block psS109 := symRun {} psB109 0x1000#64 6
theorem psI109 : allPcIndep psB109 = true := rfl
theorem psP109 : regFilePreserved [.x11] psS109.res.st.regs = true := rfl
theorem psM109 : psS109.res.st.mem = [] := rfl
def psB111 : List (BitVec 32) := (psLit.drop 111).take 1
shrincs_block psS111 := symRun {} psB111 0x1000#64 5
theorem psI111 : allPcIndep psB111 = true := rfl
theorem psP111 : regFilePreserved [.x11] psS111.res.st.regs = true := rfl
theorem psM111 : psS111.res.st.mem = [] := rfl
def psB112 : List (BitVec 32) := (psLit.drop 112).take 2
shrincs_block psS112 := symRun {} psB112 0x1000#64 6
theorem psI112 : allPcIndep psB112 = true := rfl
theorem psP112 : regFilePreserved [.x10, .x12] psS112.res.st.regs = true := rfl
theorem psM112 : psS112.res.st.mem = [] := rfl
def psB115 : List (BitVec 32) := (psLit.drop 115).take 4
shrincs_block psS115 := symRun {} psB115 0x1000#64 8
theorem psI115 : allPcIndep psB115 = true := rfl
theorem psP115 : regFilePreserved [.x9, .x18] psS115.res.st.regs = true := rfl
theorem psM115 : psS115.res.st.mem = [] := rfl
def psB119 : List (BitVec 32) := (psLit.drop 119).take 2
shrincs_block psS119 := symRun {} psB119 0x1000#64 6
theorem psI119 : allPcIndep psB119 = true := rfl
theorem psP119 : regFilePreserved [.x1, .x2] psS119.res.st.regs = true := rfl
theorem psM119 : psS119.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem psCode_eq : packSigCode = psLit := rfl

abbrev PS : Word := AutoLayout.SG_PC_pack_sig
abbrev pcP (k : Nat) : Word := PS + BitVec.ofNat 64 (4 * k)

theorem codeAt_ps : CodeAt signImage PS psLit := psCode_eq ▸ codeAt_packSig_sign

theorem pcP_toNat {k : Nat} (hk : k < 1000) : (pcP k).toNat = 0x2a0c + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (PS : Word).toNat = 0x2a0c from rfl]; omega

theorem pcP_even {k : Nat} (hk : k < 1000) : pcP k &&& ~~~1#64 = pcP k :=
  and_not1_of_even (by rw [pcP_toNat hk]; omega)

/-! ### Frame invariant -/

/-- Registers `pack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def psClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30]

/-- Memory `pack_sig` writes (besides its stack slot): `SIG` dwords `[80, 3024)` and `[LIMBS, WBUF_END)`. -/
def psRegions : List (Nat × Nat) := [(80, 3024), (0x4800, 0x5b80)]

def psMem (sp : Word) : List (Nat × Nat) := psRegions ++ [(sp.toNat - 16, sp.toNat)]

def spP (s0 : MachineState) : Word := s0.getReg .x2 + 0xfffffffffffffff0#64

theorem spP_toNat {s0 : MachineState} (h : SpOK (s0.getReg .x2)) :
    (spP s0).toNat = (s0.getReg .x2).toNat - 16 := by
  obtain ⟨_, hlo, _⟩ := h
  unfold spP
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := (s0.getReg .x2).isLt; omega

structure PsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spP s0
  ra : u.getMem (spP s0) = s0.getReg .x1
  regs : RegsPreserved psClob s0 u
  mem : MemEqOutside (psMem (s0.getReg .x2)) s0 u

theorem PsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ psClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    PsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spP_toNat hsp
    have := hsp.2.1
    rw [hm _ (by
      intro rng hrng; simp only [psRegions, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> dsimp only <;> omega), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

/-- Dwords in `[3024, 0x4800)` (`CTRS`, `HT_PARAMS`, `NARR`) and below `80` are never written. -/
theorem PsFrame.keep {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {a : Word}
    (ha : (3024 ≤ a.toNat ∧ a.toNat < 0x4800) ∨ a.toNat < 80) : u.getMem a = s0.getMem a :=
  h.mem a (by
    intro rng hr; simp only [psMem, psRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega)

theorem PsFrame.narr {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {i : Nat} {nd : Node}
    (hi : i < N_NARR) (hn : NarrAt s0 i nd) : NarrAt u i nd := by
  obtain ⟨e0, e8, e16⟩ := hn
  exact ⟨by rw [h.keep hsp (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e0],
    by rw [h.keep hsp (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e8],
    by rw [h.keep hsp (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e16]⟩

theorem PsFrame.htParams {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u)
    (ht : HtParamsTableAt s0) : HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.keep hsp (Or.inl ⟨by omega, by omega⟩))

/-! ### Call helpers -/

theorem ps_call_rsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 122)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcP (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem ps_call_muladd (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 122)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 309 423 v ∧ v.pc = pcP (idx + 1) ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, _, hr1, hm1⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v0 hpc0 D c hD hc ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
    (by rw [hr0 .x11 (by decide), ha1])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], hl1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := mulAddLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem ps_call_putbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 122)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 19 19 t ∧ t.pc = pcP (idx + 1) ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      RegsPreserved (.x1 :: putBitsClob) u t ∧ PsFrame s0 t := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨t, hs1, hpc1, hbits, hm1, hr1⟩ := putBits_spec codeAt_putBits_sign v0 hpc0 pos n v (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x12 (by decide), ha2])
  refine ⟨t, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], ?_,
    RegsPreserved.sigCat hr0 hr1, ?_⟩
  · intro b hb; rw [hbits b hb]; unfold WbufBit; rw [hm0]
  · exact hfr0.step hsp (c := putBitsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (80, 3024) (by simp [psRegions]); dsimp only at this; omega))

/-! ### Phase 0: save the return address. The limb and signature buffers start at zero. -/

theorem ps_q0 (s : MachineState) (hpc : s.pc = pcP 0) (hsp : SpOK (s.getReg .x2)) (hz : PackScratchZero s) :
    ∃ v, Steps signImage s 2 2 v ∧ v.pc = pcP 2 ∧
      PackScratchZero v ∧ PsFrame s v := by
  have h16 := spP_toNat hsp
  have hlo := hsp.2.1
  have hobl : psS0.res.obligs s := by
    obtain ⟨hal, hlo, hhi⟩ := hsp
    simp only [Result.obligs, psS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    unfold spP at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc psS0 psI0 (CodeAt.sub codeAt_ps 0 2 (by decide)) s hpc hobl
  set u0 := psS0.res.st.toState s (psS0.res.pc.eval s + (pcP 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcP 2 := by simp only [hu0, SymState.toState_pc, psS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x2, .x5, .x6] s u0 := SymState.regsPreserved psP0 s _
  have hu0m : ∀ a, u0.getMem a = if a = spP s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, psS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  have hfr0 : PsFrame s u0 := by
    refine ⟨by simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl,
      by rw [hu0m, if_pos rfl], hu0r.mono (by decide), fun a ha => ?_⟩
    rw [hu0m, if_neg]; intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [psMem])
    have hlo := hsp.2.1; rw [h16] at this; omega
  refine ⟨u0, hst0, hu0pc, ⟨fun j hj => ?_, fun j hj => ?_⟩, hfr0⟩
  · rw [hu0m, if_neg]
    · exact hz.1 j hj
    · intro he
      have he' := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), h16] at he'
      omega
  · rw [hu0m, if_neg]
    · exact hz.2 j hj
    · intro he
      have he' := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), h16] at he'
      omega

/-! ### Phase 1: Horner over the `175` non-carried hi digits (`60,066` steps / `80,541` cycles) -/

/-- `WBUF` dwords `0..367` are zero. -/
def WbufZero (u : MachineState) : Prop := ∀ k < 368, u.getMem (wbufW k) = 0#64

theorem hcount_lt {i : Nat} (hi : i < 180) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) : hcount i < 175 := by
  have h1 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h2 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h3 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h4 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h180 : ¬ (180 < i) := by omega
  unfold hcount; rw [if_neg h180]
  split_ifs <;> omega

theorem nonCarried_merkle_inv {i : Nat} (hi1 : 141 ≤ i) (hi2 : i < 180) (hnc : narrCarryLayer i = none) :
    nonCarriedMerkleSlot (hcount i - 140) = i - 141 := by
  have hall : (List.range 39).all (fun k =>
      if merkleCarryLayer k == none then
        decide (nonCarriedMerkleSlot (hcount (141 + k) - 140) = k)
      else true) = true := by decide +kernel
  have hk := List.all_eq_true.mp hall (i - 141) (List.mem_range.mpr (by omega))
  have hmc : merkleCarryLayer (i - 141) = none := by
    unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
  rw [hmc] at hk; simp only [beq_self_eq_true, ↓reduceIte, show 141 + (i - 141) = i by omega] at hk
  exact of_decide_eq_true hk

theorem wireNb_nonCarried {i : Nat} (hi : i < 180) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) :
    wireNb i = 57 ∨ wireNb i = 58 := by
  by_cases h12 : i < 12
  · left; unfold wireNb; rw [if_pos h12]
  · by_cases h141 : i < 141
    · right; unfold wireNb; rw [if_neg h12, if_neg hR, if_pos h141]
    · left
      unfold wireNb; rw [if_neg h12, if_neg hR, if_neg h141]
      have hmc : merkleCarryLayer (i - 141) = none := by
        unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
      unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl

/-- The `SMALL` hi digit of non-carried wire node `i < 180` (`SMALL` digit `9 + hcount i`) is `NARR[i] / 2^(64 + wireNb i)`. -/
theorem smallDigit_node (p : ParsedSig) {i : Nat} (hi : i < 180) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) :
    (smallDigits p).getD (9 + hcount i) 0 = (narrNodeOf p i).toNat / 2 ^ (64 + wireNb i) := by
  have hhc := hcount_lt hi hR hnc
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_neg (show ¬ (9 + hcount i < D_LAYERS) by unfold D_LAYERS; omega),
      dif_neg (show ¬ (9 + hcount i < 8) by omega),
      dif_neg (show ¬ (9 + hcount i = 8) by omega)]
  by_cases h12 : i < 12
  · have hc : hcount i = i := by
      unfold hcount; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]; omega
    rw [dif_pos (show 9 + hcount i < 21 by omega)]
    have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h12]
    have hk : 9 + hcount i - 9 = i := by omega
    simp only [hk]
    rw [e, show 64 + wireNb i = 121 by unfold wireNb; rw [if_pos h12]]
  · by_cases h141 : i < 141
    · have hc : hcount i = i - 1 := by
        unfold hcount; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]; omega
      rw [dif_neg (show ¬ (9 + hcount i < 21) by omega), dif_pos (show 9 + hcount i < 149 by omega)]
      have e : narrNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
      have hk : 9 + hcount i - 21 = i - 13 := by omega
      simp only [hk]
      rw [e, show 64 + wireNb i = 122 by unfold wireNb; rw [if_neg h12, if_neg hR, if_pos h141]]
    · have hc_ge : 140 ≤ hcount i := by
        unfold hcount; rw [if_pos (by omega), if_neg (by omega : ¬ (180 < i))]
        split_ifs <;> omega
      rw [dif_neg (show ¬ (9 + hcount i < 21) by omega),
          dif_neg (show ¬ (9 + hcount i < 149) by omega),
          dif_pos (show 9 + hcount i < 184 by omega)]
      dsimp only
      have hslot : nonCarriedMerkleSlot (9 + hcount i - 149) = i - 141 := by
        rw [show 9 + hcount i - 149 = hcount i - 140 by omega]
        exact nonCarried_merkle_inv (by omega) hi hnc
      have hk_lt : i - 141 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
      have e : narrNodeOf p i = p.merkle ⟨i - 141, hk_lt⟩ := by
        unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos (by omega)]
      have hnb : wireNb i = 57 := by
        have hmc : merkleCarryLayer (i - 141) = none := by
          unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
        unfold wireNb; rw [if_neg h12, if_neg hR, if_neg h141]
        unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
      simp only [hslot, hk_lt, ↓reduceDIte, e, hnb]

/-- The radix of `SMALL` digit `9 + hcount i` (non-carried `i < 180, i ≠ 12`): `133` for slots (`i < 13`), `65` otherwise. -/
theorem smallRadix_node {i : Nat} (hi : i < 180) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) :
    smallRadices.getD (9 + hcount i) 0 = if i < 13 then 133 else 65 := by
  rw [smallRadices_getD_hi (hcount_lt hi hR hnc)]
  unfold hiRad
  by_cases h12 : i < 12
  · have hc : hcount i = i := by
      unfold hcount; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]; omega
    rw [hc, if_pos h12, if_pos (by omega)]
  · have hge12 : ¬ (hcount i < 12) := by
      unfold hcount; rw [if_pos (by omega : 12 < i), if_neg (by omega : ¬ (180 < i))]
      split_ifs <;> omega
    rw [if_neg hge12, if_neg (by omega)]

theorem smallRadices_getD_le {d : Nat} (hd : d < 184) : smallRadices.getD d 0 ≤ 2 ^ 23 := by
  by_cases h4 : d < 4
  · rw [smallRadices_getD_lo h4]; exact htMaxCtr_le d
  · by_cases h9 : d < 9
    · rw [show d = 4 + (d - 4) by omega, smallRadices_getD_sq (by omega)]
      have : d - 4 = 0 ∨ d - 4 = 1 ∨ d - 4 = 2 ∨ d - 4 = 3 ∨ d - 4 = 4 := by omega
      rcases this with h | h | h | h | h <;> rw [h] <;> decide
    · rw [show d = 9 + (d - 9) by omega, smallRadices_getD_hi (by omega)]
      unfold hiRad; split_ifs <;> norm_num

/-- One Horner step `acc ← acc · r_d + x_d` keeps the limb vector exact (no carry out). -/
theorem horner_step (p : ParsedSig) (hp : Encodable p) {d : Nat} (hd : d < 184) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hval : FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (d + 1)) ((smallDigits p).drop (d + 1))) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by
  have hv := valid_smallDigits hp
  obtain ⟨_, hlt⟩ := (valid_iff_getD _ _).mp hv
  have hxr : (smallDigits p).getD d 0 < smallRadices.getD d 0 := hlt d (by rw [smallDigits_length]; omega)
  have hr := smallRadices_getD_le hd
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans hr (by norm_num)
  have hxc : (smallDigits p).getD d 0 < 2 ^ 32 := by omega
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok hxc
  have hspec := FracCodec.mulAddLimbs32_spec (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)
  have henc := encode_drop_succ (rs := smallRadices) (xs := smallDigits p) (i := d)
    (by rw [smallRadices_length]; omega) (by rw [smallDigits_length]; omega)
  have hbound := encode_drop_lt hv smallRadices_pos d
  have hP : smallRadices.prod < 2 ^ (32 * ls.length) := by
    rw [hlen]; unfold N_LIMBS
    exact lt_trans smallRadices_prod_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hE : FracCodec.ofLimbs ls * smallRadices.getD d 0 + (smallDigits p).getD d 0 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by rw [henc, hval]; ring
  rw [hE] at hspec
  have hc0 : (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2 = 0 := by
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2
      with h | h
    · exact h
    · exfalso
      have h1 := Nat.le_mul_of_pos_right (2 ^ (32 * ls.length)) h
      omega
  refine ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok', ?_⟩
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hspec
  exact hspec

/-- Horner invariant at the loop head (`pcP 3`, `s1 = i`): the limbs hold the encoding of the digits after
    node `i`'s (`SMALL` indices `9 + hcount (i + 1) .. 183`). -/
def HorInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (9 + hcount (i + 1)))
      ((smallDigits p).drop (9 + hcount (i + 1)))) ∧
  WbufZero u ∧ PsFrame s0 u

/-- Check cost for `w10..w19` (`beq s1, 12/144/153/162/172, ps_hor_next`). -/
def hchk (i : Nat) : Nat :=
  if i = 12 then 2 else if i = 144 then 4 else if i = 153 then 6
  else if i = 162 then 8 else 10

/-- Steps / cycles of Horner iteration `i`. -/
def hcost (i : Nat) : Nat :=
  if i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172 then hchk i + 2 else 343

def hcostc (i : Nat) : Nat :=
  if i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172 then hchk i + 2 else 460

private theorem bv_beq_ofNat_eq {i c : Nat} (hi : i < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 c) = decide (i = c) := by
  by_cases h : i = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hc] at this
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

/-- Skip-check cascade `w10..w19`: jumps to `pcP 29` if `i ∈ {12,144,153,162,172}`, else falls to `pcP 13`. -/
theorem ps_hor_chk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i ≤ 179)
    (u : MachineState) (hpc : u.pc = pcP 3) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u (hchk i) (hchk i) v ∧
      v.pc = (if i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172 then pcP 29 else pcP 13) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ RegsPreserved [.x5] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      PsFrame s0 v := by
  have hst0 := symRun_reloc psS3 psI3 (CodeAt.sub codeAt_ps 3 2 (by decide)) u hpc trivial
  set u0 := psS3.res.st.toState u (psS3.res.pc.eval u + (pcP 3 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP3 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM3 u _
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases h12 : i = 12
  · subst h12
    refine ⟨u0, Steps.of_eq hst0 rfl rfl, ?_, hu0x9, hr0, hm0, hfr0⟩
    simp only [hu0, SymState.toState_pc, psS3.res, E.eval, CmpOp.eval, h9]; decide
  have hu0pc : u0.pc = pcP 5 := by
    simp only [hu0, SymState.toState_pc, psS3.res, E.eval, CmpOp.eval, h9,
      show (12#64 : Word) = BitVec.ofNat 64 12 from rfl, @bv_beq_ofNat_eq i 12 (by omega) (by norm_num), h12,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc psS5 psI5 (CodeAt.sub codeAt_ps 5 2 (by decide)) u0 hu0pc trivial
  set u1 := psS5.res.st.toState u0 (psS5.res.pc.eval u0 + (pcP 5 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 (SymState.regsPreserved psP5 u0 _)).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM5 u0 _ a).trans (hm0 a)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  by_cases h144 : i = 144
  · subst h144
    refine ⟨u1, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, hu1x9, hr1, hm1, hfr1⟩
    simp only [hu1, SymState.toState_pc, psS5.res, E.eval, CmpOp.eval, hu0x9]; decide
  have hu1pc : u1.pc = pcP 7 := by
    simp only [hu1, SymState.toState_pc, psS5.res, E.eval, CmpOp.eval, hu0x9,
      show (144#64 : Word) = BitVec.ofNat 64 144 from rfl, @bv_beq_ofNat_eq i 144 (by omega) (by norm_num), h144,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc psS7 psI7 (CodeAt.sub codeAt_ps 7 2 (by decide)) u1 hu1pc trivial
  set u2 := psS7.res.st.toState u1 (psS7.res.pc.eval u1 + (pcP 7 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5] u u2 := (RegsPreserved.sigCat hr1 (SymState.regsPreserved psP7 u1 _)).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM7 u1 _ a).trans (hm1 a)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  by_cases h153 : i = 153
  · subst h153
    refine ⟨u2, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, ?_, hu2x9, hr2, hm2, hfr2⟩
    simp only [hu2, SymState.toState_pc, psS7.res, E.eval, CmpOp.eval, hu1x9]; decide
  have hu2pc : u2.pc = pcP 9 := by
    simp only [hu2, SymState.toState_pc, psS7.res, E.eval, CmpOp.eval, hu1x9,
      show (153#64 : Word) = BitVec.ofNat 64 153 from rfl, @bv_beq_ofNat_eq i 153 (by omega) (by norm_num), h153,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 2 (by decide)) u2 hu2pc trivial
  set u3 := psS9.res.st.toState u2 (psS9.res.pc.eval u2 + (pcP 9 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5] u u3 := (RegsPreserved.sigCat hr2 (SymState.regsPreserved psP9 u2 _)).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM9 u2 _ a).trans (hm2 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans h9
  have hfr3 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  by_cases h162 : i = 162
  · subst h162
    refine ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_, hu3x9, hr3, hm3, hfr3⟩
    simp only [hu3, SymState.toState_pc, psS9.res, E.eval, CmpOp.eval, hu2x9]; decide
  have hu3pc : u3.pc = pcP 11 := by
    simp only [hu3, SymState.toState_pc, psS9.res, E.eval, CmpOp.eval, hu2x9,
      show (162#64 : Word) = BitVec.ofNat 64 162 from rfl, @bv_beq_ofNat_eq i 162 (by omega) (by norm_num), h162,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst4 := symRun_reloc psS11 psI11 (CodeAt.sub codeAt_ps 11 2 (by decide)) u3 hu3pc trivial
  set u4 := psS11.res.st.toState u3 (psS11.res.pc.eval u3 + (pcP 11 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5] u u4 := (RegsPreserved.sigCat hr3 (SymState.regsPreserved psP11 u3 _)).mono (by decide)
  have hm4 : ∀ a, u4.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM11 u3 _ a).trans (hm3 a)
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans h9
  have hfr4 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  have hchk10 : hchk i = 10 := by simp [hchk, h12, h144, h153, h162]
  by_cases h172 : i = 172
  · subst h172
    refine ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl, ?_, hu4x9, hr4, hm4, hfr4⟩
    simp only [hu4, SymState.toState_pc, psS11.res, E.eval, CmpOp.eval, hu3x9]; decide
  · refine ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) (by rw [hchk10]; rfl) (by rw [hchk10]; rfl),
      ?_, hu4x9, hr4, hm4, hfr4⟩
    rw [if_neg (by simp [h12, h144, h153, h162, h172])]
    simp only [hu4, SymState.toState_pc, psS11.res, E.eval, CmpOp.eval, hu3x9,
      show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, @bv_beq_ofNat_eq i 172 (by omega) (by norm_num), h172,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem ps_hor_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s0 p) (i : Nat) (hi : i ≤ 179) (u : MachineState) (hpc : u.pc = pcP 3)
    (hinv : HorInv s0 p i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 3 else pcP 31) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (9 + hcount i)) ((smallDigits p).drop (9 + hcount i))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  obtain ⟨u0, hst0, hu0pc, hu0x9, hr0, hm0, hfr0⟩ := ps_hor_chk s0 hsp i hi u hpc h9 hfr
  have htail : ∀ w : MachineState, w.pc = pcP 29 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 3 else pcP 31) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS29 psI29 (CodeAt.sub codeAt_ps 29 2 (by decide)) w hwpc trivial
    set v := psS29.res.st.toState w (psS29.res.pc.eval w + (pcP 29 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP29 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM29 w _
    refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS29.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · have hsub : BitVec.ofNat 64 i + 0xffffffffffffffff#64 = BitVec.ofNat 64 (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          exact bv_ofNat_add_neg1 (by omega)
        rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
      · have hi0 : i = 0 := by omega
        subst hi0; rw [if_neg h1]; decide
    · simp only [hv, SymState.toState_getReg, psS29.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hsk : i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172
  · rw [if_pos hsk] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    have hcs : hcount (i + 1) = hcount i := hcount_succ_skip (by
      rcases hsk with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide)))
    rw [hcs] at hval
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by simp [hcost, hsk]) (by simp [hcostc, hsk]), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1, hval⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
  · rw [if_neg hsk] at hu0pc
    have hR : i ≠ 12 := fun h => hsk (Or.inl h)
    have hi' : i < 180 := by omega
    have h180 : i ≠ 180 := by omega
    have hnc : narrCarryLayer i = none := by
      unfold narrCarryLayer
      by_cases h141 : i < 141
      · rw [if_pos h141]
      · rw [if_neg h141]; unfold merkleCarryLayer
        split
        · omega
        · omega
        · omega
        · omega
        · rfl
    have hni : NarrAt s0 i (narrNodeOf p i) := by
      have hns := hnarr i (by unfold N_NARR; omega)
      unfold NarrAtSign at hns; rwa [hnc, if_neg h180] at hns
    have hst1 := symRun_reloc psS13 psI13 (CodeAt.sub codeAt_ps 13 1 (by decide)) u0 hu0pc trivial
    set u1 := psS13.res.st.toState u0 (psS13.res.pc.eval u0 + (pcP 13 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP13 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM13 u0 _
    have hu1pc : u1.pc = pcP 14 := by simp only [hu1, SymState.toState_pc, psS13.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 14 0xf14ff0ef#32 0x1ff714#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS13.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) hni)
    have hst3 := symRun_reloc psS15 psI15 (CodeAt.sub codeAt_ps 15 13 (by decide)) u2 hpc2 trivial
    set u3 := psS15.res.st.toState u2 (psS15.res.pc.eval u2 + (pcP 15 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP15 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM15 u2 _
    have hu3pc : u3.pc = pcP 28 := by simp only [hu3, SymState.toState_pc, psS15.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_nonCarried hi' hR hnc
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (9 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS15.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega) hR hnc h180, h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb, smallDigit_node p hi' hR hnc]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (9 + hcount i) 0) := by
      rw [smallRadix_node hi' hR hnc]
      simp only [hu3, SymState.toState_getReg, psS15.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
    have hhc := hcount_lt hi' hR hnc
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 28 0xf19ff0ef#32 0x1fff18#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
      (lt_of_lt_of_le (hsx.2 (9 + hcount i) (by rw [smallDigits_length]; omega))
        (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := 9 + hcount i) (by omega) hlen hok
      (by rw [hval, hcount_succ_nonCarried hR hnc h180, Nat.add_assoc])
    have hchk10 : hchk i = 10 := by
      have h144 : i ≠ 144 := fun h => hsk (Or.inr (Or.inl h))
      have h153 : i ≠ 153 := fun h => hsk (Or.inr (Or.inr (Or.inl h)))
      have h162 : i ≠ 162 := fun h => hsk (Or.inr (Or.inr (Or.inr (Or.inl h))))
      simp [hchk, hR, h144, h153, h162]
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by rw [hchk10, show hcost i = 343 by simp [hcost, hsk]]; try rfl)
      (by rw [hchk10, show hcostc i = 460 by simp [hcostc, hsk]]; try rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5, hval'⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

/-- Total steps / cycles of Horner iterations `i, i - 1, …, 0`. -/
def hsum : Nat → Nat
  | 0 => hcost 0
  | i + 1 => hcost (i + 1) + hsum i

def hsumc : Nat → Nat
  | 0 => hcostc 0
  | i + 1 => hcostc (i + 1) + hsumc i

theorem ps_hor_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s0 p) :
    ∀ i, i ≤ 179 → ∀ u : MachineState, u.pc = pcP 3 → HorInv s0 p i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 31 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 9) ((smallDigits p).drop 9)) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp p hp hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp p hp hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1
      ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) rfl rfl, hpc2, hres⟩

theorem hsum_179 : hsum 179 = 60065 ∧ hsumc 179 = 80540 := by decide

theorem limbsAt_zero {u : MachineState} (hz : ∀ j < 19, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) :
    LimbsAt u (List.replicate N_LIMBS 0) := by
  intro i hi
  unfold N_LIMBS at hi
  have hal : alignToDword (limbA i) = BitVec.ofNat 64 (0x4800 + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hx : extractWord32 0#64 (byteOffset (limbA i) / 4) = 0#32 := by
    simp [extractWord32]
  have hg : (List.replicate N_LIMBS 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [hg]
  simp only [MachineState.getWord32, hal, hz (i / 2) (by omega), hx]
  rfl

theorem ps_q1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s0 p) (u : MachineState) (hpc : u.pc = pcP 2)
    (hz : PackScratchZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 60066 80541 v ∧ v.pc = pcP 31 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 9) ((smallDigits p).drop 9)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS2 psI2 (CodeAt.sub codeAt_ps 2 1 (by decide)) u hpc trivial
  set u0 := psS2.res.st.toState u (psS2.res.pc.eval u + (pcP 2 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP2 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM2 u _
  have hu0pc : u0.pc = pcP 3 := by simp only [hu0, SymState.toState_pc, psS2.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hinv : HorInv s0 p 179 u0 := by
    refine ⟨?_, ⟨List.replicate N_LIMBS 0, List.length_replicate, fun x hx => by
        rw [List.mem_replicate.mp hx |>.2]; norm_num, LimbsAt.of_getMem' (limbsAt_zero hz.1) hm0, ?_⟩,
      fun k hk => ?_, hfr0⟩
    · simp only [hu0, SymState.toState_getReg, psS2.res, RegFile.get, E.eval] <;> try rfl
    · rw [show (9 + hcount 180) = 184 from rfl,
          List.drop_eq_nil_of_le (by rw [smallRadices_length]), List.drop_eq_nil_of_le (by rw [smallDigits_length])]
      unfold FracCodec.encode N_LIMBS
      simp [FracCodec.ofLimbs]
    · rw [hm0]; exact hz.2 k hk
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop s0 hsp p hp hnarr 179 le_rfl u0 hu0pc hinv
  rw [hsum_179.1, hsum_179.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### Phase 1a: Horner `sq38` (radix `18`, `NARR[180] = auth[3][8]`, `323` steps / `440` cycles) -/

theorem auth38Strip_sq {a38 : Node} (ha38 : InMerkle a38) :
    (auth38Strip a38).toNat / 2 ^ HMSG_CARRY_RAW_BITS = auth38Sq a38 :=
  ofParts_hi hmsgCarried_fits (a38.setWidth HMSG_CARRY_RAW_BITS) (auth38Sq_lt ha38)

theorem ps_q1a (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s0 p) (u : MachineState) (hpc : u.pc = pcP 31)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 9) ((smallDigits p).drop 9))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 323 440 v ∧ v.pc = pcP 39 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 8) ((smallDigits p).drop 8)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hls
  have hst0 := symRun_reloc psS31 psI31 (CodeAt.sub codeAt_ps 31 1 (by decide)) u hpc trivial
  set u0 := psS31.res.st.toState u (psS31.res.pc.eval u + (pcP 31 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP31 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM31 u _
  have hu0pc : u0.pc = pcP 32 := by simp only [hu0, SymState.toState_pc, psS31.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 180 := by
    simp only [hu0, SymState.toState_getReg, psS31.res, RegFile.get, E.eval]
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hns := hnarr 180 (by decide)
  unfold NarrAtSign at hns
  have hnc180 : narrCarryLayer 180 = none := by decide
  rw [hnc180, if_pos rfl] at hns
  obtain ⟨a38, ha38M, ha38S, ha38N⟩ := hns
  obtain ⟨u1, hs1, hpc1, _, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 32 0xeccff0ef#32 0x1ff6cc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 180 (by decide) hu0a0 a38 (hfr0.narr hsp (by decide) ha38N)
  have hst2 := symRun_reloc psS33 psI33 (CodeAt.sub codeAt_ps 33 5 (by decide)) u1 hpc1 trivial
  set u2 := psS33.res.st.toState u1 (psS33.res.pc.eval u1 + (pcP 33 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x28] u1 u2 := SymState.regsPreserved psP33 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM33 u1 _
  have hu2pc : u2.pc = pcP 38 := by simp only [hu2, SymState.toState_pc, psS33.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x28]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hsq38_eq : auth38Sq a38 = (smallDigits p).getD 8 0 := by
    rw [smallDigits_getD_sq38 p, ← auth38Strip_sq ha38M, ha38S]; rfl
  have hu2a0 : u2.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD 8 0) := by
    rw [smallRadices_getD_sq38]
    simp only [hu2, SymState.toState_getReg, psS33.res, RegFile.get, E.eval]; decide
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD 8 0) := by
    simp only [hu2, SymState.toState_getReg, psS33.res, RegFile.get, E.eval, BinOp.eval, h15]
    have h42 : (42#64 : Word).toNat % 64 = 42 := rfl
    rw [h42, show (42 : Nat) = HMSG_CARRY_RAW_BITS - 64 by decide,
        show (118705#64 : Word) = BitVec.ofNat 64 HMSG_CARRY_T from rfl,
        hmsgCarriedSq_regs ha38M, hsq38_eq]
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := ps_call_muladd s0 hsp 38 0xef1ff0ef#32 0x1ffef0#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _ (le_trans (smallRadices_getD_le (by decide)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 8 (by rw [smallDigits_length]; decide))
      (le_trans (smallRadices_getD_le (by decide)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu2a0 hu2a1
  obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := 8) (by decide) hlen hok hval
  refine ⟨u3, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3,
    ⟨_, hlen', hok', hla3, hval'⟩,
    fun k hk => by rw [hm3 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk,
    hfr3⟩

/-! ### Phase 1b: Horner over the four HT carried `sq` digits (`1,321` steps / `1,789` cycles) -/

theorem hp_off_addr (l k : Nat) :
    (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k) =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  rw [bv_ofNat_shl, bv_ofNat_add, show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
  rw [show l * 2 ^ 7 + (11264 + k) = 0x2c00 + 128 * l + k by omega]

theorem hp_off_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)).toNat = 11264 + 128 * l + k := by
  rw [bv_ofNat_shl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega

def SqInvP (s0 : MachineState) (p : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + (l + 1))) ((smallDigits p).drop (4 + (l + 1)))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem narrCarryLayer_authBase (l : Nat) (hl : l < 4) : narrCarryLayer (141 + htAuthBase l) = some l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem auth0Strip_sq {l : Nat} {a0 : Node} (ha0 : InMerkle a0) :
    (auth0Strip l a0).toNat / 2 ^ htCarryRawBits l = auth0Sq l a0 :=
  ofParts_hi (carried_fits l) (a0.setWidth (htCarryRawBits l)) (auth0Sq_lt ha0)

theorem ps_sq_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s0 p) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 40) (hinv : SqInvP s0 p l u) :
    ∃ v, Steps signImage u 330 447 v ∧ v.pc = (if 1 ≤ l then pcP 40 else pcP 55) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + l)) ((smallDigits p).drop (4 + l))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hht := hfr.htParams hsp ht l hl
  have hSQR : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 88#64) =
      BitVec.ofNat 64 (htCarrySqRadix l) := hht.2.2.2.2.2.2.2.2.2.2.2.1
  have hAB : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 104#64) =
      BitVec.ofNat 64 (141 + htAuthBase l) := hht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64) =
      BitVec.ofNat 64 (htCarryT l) := hht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRL : u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 120#64) =
      BitVec.ofNat 64 (htCarryRawBits l - 64) := hht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hobl : psS40.res.obligs u := by
    simp only [Result.obligs, psS40.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hA := hp_off_toNat l 88 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 120 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 112 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hA]; omega)
    · have hA := hp_off_toNat l 104 hl (by norm_num)
      exact accessValid_of_nat _ 8 (by rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hA]; unfold MEMORY_BYTES; omega)
        (by rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hA]; omega)
  have hst0 := symRun_reloc psS40 psI40 (CodeAt.sub codeAt_ps 40 8 (by decide)) u hpc hobl
  set u0 := psS40.res.st.toState u (psS40.res.pc.eval u + (pcP 40 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x28, .x29, .x30] u u0 := SymState.regsPreserved psP40 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM40 u _
  have hu0pc : u0.pc = pcP 48 := by simp only [hu0, SymState.toState_pc, psS40.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, hp_off_addr l 104]; exact hAB
  have hu0t3 : u0.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, hp_off_addr l 112]; exact hT
  have hu0t4 : u0.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, hp_off_addr l 120]; exact hRL
  have hu0t5 : u0.getReg .x30 = BitVec.ofNat 64 (htCarrySqRadix l) := by
    simp only [hu0, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, hp_off_addr l 88]; exact hSQR
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x28, .x29, .x30]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hAB_lt : 141 + htAuthBase l < N_NARR := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hns := hnarr (141 + htAuthBase l) hAB_lt
  unfold NarrAtSign at hns
  rw [narrCarryLayer_authBase l hl] at hns
  obtain ⟨a0, ha0M, ha0S, ha0N⟩ := hns
  obtain ⟨u1, hs1, hpc1, _, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 48 0xe8cff0ef#32 0x1ff68c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (141 + htAuthBase l) hAB_lt hu0a0 a0 (hfr0.narr hsp hAB_lt ha0N)
  have hu1t3 : u1.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := (hr1 .x28 (by decide)).trans hu0t3
  have hu1t4 : u1.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := (hr1 .x29 (by decide)).trans hu0t4
  have hu1t5 : u1.getReg .x30 = BitVec.ofNat 64 (htCarrySqRadix l) := (hr1 .x30 (by decide)).trans hu0t5
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hst2 := symRun_reloc psS49 psI49 (CodeAt.sub codeAt_ps 49 3 (by decide)) u1 hpc1 trivial
  set u2 := psS49.res.st.toState u1 (psS49.res.pc.eval u1 + (pcP 49 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved psP49 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM49 u1 _
  have hu2pc : u2.pc = pcP 52 := by simp only [hu2, SymState.toState_pc, psS49.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hrl_sh : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsq_eq : auth0Sq l a0 = (smallDigits p).getD (4 + l) 0 := by
    rw [smallDigits_getD_sq p hl, ← auth0Strip_sq ha0M, ha0S]
    have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl4 with rfl | rfl | rfl | rfl <;> rfl
  have hu2a0 : u2.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + l) 0) := by
    rw [smallRadices_getD_sq_ht hl]
    simp only [hu2, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, hu1t5]
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) := by
    simp only [hu2, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, BinOp.eval, h15, hu1t3, hu1t4, hrl_sh]
    rw [carriedSq_regs l ha0M, hsq_eq]
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u3, hs3, hpc3, hla3, hr3, hm3, hfr3⟩ := ps_call_muladd s0 hsp 52 0xeb9ff0ef#32 0x1ffeb8#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 (4 + l) (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]; exact hla j hj)
    hu2a0 hu2a1
  have hst4 := symRun_reloc psS53 psI53 (CodeAt.sub codeAt_ps 53 2 (by decide)) u3 hpc3 trivial
  set v := psS53.res.st.toState u3 (psS53.res.pc.eval u3 + (pcP 53 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved psP53 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM53 u3 _
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 l := (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9)
  obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := 4 + l) (by omega) hlen hok (by rw [hval, Nat.add_assoc])
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl,
    ?_, ?_, ⟨_, hlen', hok', LimbsAt.of_getMem' hla3 hm4, hval'⟩, ?_,
    hfr3.step hsp (c := [.x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS53.res, E.eval, CmpOp.eval, BinOp.eval, hu3x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS53.res, RegFile.get, E.eval, BinOp.eval, hu3x9]
  · intro k hk
    rw [hm4, hm3 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm2, hm1, hm0]; exact hwz k hk

theorem ps_q1b (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s0 p) (ht : HtParamsTableAt s0) (u : MachineState) (hpc : u.pc = pcP 39)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 8) ((smallDigits p).drop 8))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1321 1789 v ∧ v.pc = pcP 55 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS39 psI39 (CodeAt.sub codeAt_ps 39 1 (by decide)) u hpc trivial
  set u0 := psS39.res.st.toState u (psS39.res.pc.eval u + (pcP 39 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP39 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM39 u _
  have hu0pc : u0.pc = pcP 40 := by simp only [hu0, SymState.toState_pc, psS39.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hls
  have hinv3 : SqInvP s0 p 3 u0 := ⟨by simp only [hu0, SymState.toState_getReg, psS39.res, RegFile.get, E.eval] <;> try rfl,
    ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0, hval⟩, fun k hk => by rw [hm0]; exact hwz k hk, hfr0⟩
  obtain ⟨u1, hs1, hpc1, hx1, hls1, hwz1, hfr1⟩ := ps_sq_iter s0 hsp p hp hnarr ht 3 (by norm_num) u0 hu0pc hinv3
  rw [if_pos (by norm_num)] at hpc1
  obtain ⟨u2, hs2, hpc2, hx2, hls2, hwz2, hfr2⟩ := ps_sq_iter s0 hsp p hp hnarr ht 2 (by norm_num) u1 hpc1
    ⟨by rw [hx1]; decide, hls1, hwz1, hfr1⟩
  rw [if_pos (by norm_num)] at hpc2
  obtain ⟨u3, hs3, hpc3, hx3, hls3, hwz3, hfr3⟩ := ps_sq_iter s0 hsp p hp hnarr ht 1 (by norm_num) u2 hpc2
    ⟨by rw [hx2]; decide, hls2, hwz2, hfr2⟩
  rw [if_pos (by norm_num)] at hpc3
  obtain ⟨v, hs4, hpc4, _, hls4, hwz4, hfr4⟩ := ps_sq_iter s0 hsp p hp hnarr ht 0 (by norm_num) u3 hpc3
    ⟨by rw [hx3]; decide, hls3, hwz3, hfr3⟩
  rw [if_neg (by norm_num)] at hpc4
  exact ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hs2).trans hs3).trans hs4) rfl rfl, hpc4, hls4, hwz4, hfr4⟩

/-! ### Phase 2: Horner over the four counters (`1 + 4 × 321` steps) -/

theorem hp_radix_addr' (l : Nat) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  rw [show l * 2 ^ 7 + 11328 = 0x2c00 + 128 * l + 64 by omega]

theorem ctr_addr (l : Nat) : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
  rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
  rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]

def CtrInvP (s0 : MachineState) (p : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (l + 1)) ((smallDigits p).drop (l + 1))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 56) (hinv : CtrInvP s0 p l u) :
    ∃ v, Steps signImage u 321 435 v ∧ v.pc = (if 1 ≤ l then pcP 56 else pcP 69) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop l) ((smallDigits p).drop l)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA7 : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]
    rw [show l * 2 ^ 7 + 11328 = 11328 + 128 * l by omega]
  have hobl : psS56.res.obligs u := by
    simp only [Result.obligs, psS56.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr, hA7]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc psS56 psI56 (CodeAt.sub codeAt_ps 56 10 (by decide)) u hpc hobl
  set u0 := psS56.res.st.toState u (psS56.res.pc.eval u + (pcP 56 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP56 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM56 u _
  have hu0pc : u0.pc = pcP 66 := by simp only [hu0, SymState.toState_pc, psS56.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS56.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr' l, hp6, smallRadices_getD_lo hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS56.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 66 0xe81ff0ef#32 0x1ffe80#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 l (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS67 psI67 (CodeAt.sub codeAt_ps 67 2 (by decide)) u1 hpc1 trivial
  set v := psS67.res.st.toState u1 (psS67.res.pc.eval u1 + (pcP 67 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP67 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM67 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := l) (by omega) hlen hok hval
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2, hval'⟩, ?_,
    hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS67.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · have hsub : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hl0 : l = 0 := by omega
      subst hl0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS67.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inl (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk

theorem ps_q2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 55)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1285 1741 v ∧ v.pc = pcP 69 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS55 psI55 (CodeAt.sub codeAt_ps 55 1 (by decide)) u hpc trivial
  set u0 := psS55.res.st.toState u (psS55.res.pc.eval u + (pcP 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM55 u _
  have hu0pc : u0.pc = pcP 56 := by simp only [hu0, SymState.toState_pc, psS55.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hls
  have hinv3 : CtrInvP s0 p 3 u0 := ⟨by simp only [hu0, SymState.toState_getReg, psS55.res, RegFile.get, E.eval] <;> try rfl,
    ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0, hval⟩, fun k hk => by rw [hm0]; exact hwz k hk, hfr0⟩
  obtain ⟨u1, hs1, hpc1, hx1, hls1, hwz1, hfr1⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 3 (by norm_num) u0 hu0pc hinv3
  rw [if_pos (by norm_num)] at hpc1
  obtain ⟨u2, hs2, hpc2, hx2, hls2, hwz2, hfr2⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 2 (by norm_num) u1 hpc1
    ⟨by rw [hx1]; decide, hls1, hwz1, hfr1⟩
  rw [if_pos (by norm_num)] at hpc2
  obtain ⟨u3, hs3, hpc3, hx3, hls3, hwz3, hfr3⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 1 (by norm_num) u2 hpc2
    ⟨by rw [hx2]; decide, hls2, hwz2, hfr2⟩
  rw [if_pos (by norm_num)] at hpc3
  obtain ⟨v, hs4, hpc4, _, hls4, hwz4, hfr4⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 0 (by norm_num) u3 hpc3
    ⟨by rw [hx3]; decide, hls3, hwz3, hfr3⟩
  rw [if_neg (by norm_num)] at hpc4
  exact ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hs2).trans hs3).trans hs4) rfl rfl, hpc4, hls4, hwz4, hfr4⟩

/-! ### `WBUF` bit-level helpers -/

theorem wbufW_inj {a b : Nat} (ha : a < 368) (hb : b < 368) (h : wbufW a = wbufW b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [wbufW_toNat (by omega), wbufW_toNat (by omega)] at this; omega

theorem wbuf_align32 {j : Nat} (hj : j < 736) : alignToDword (BitVec.ofNat 64 (80 + 4 * j)) = wbufW (j / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo32 {j : Nat} (hj : j < 736) : byteOffset (BitVec.ofNat 64 (80 + 4 * j)) / 4 = j % 2 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbuf_align8 {k : Nat} (hk : k < 2944) : alignToDword (BitVec.ofNat 64 (80 + k)) = wbufW (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo8 {k : Nat} (hk : k < 2944) : byteOffset (BitVec.ofNat 64 (80 + k)) = k % 8 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbufBit_setWord32 (s : MachineState) {j : Nat} (hj : j < 736) (v : BitVec 32) {b : Nat} (hb : b < 23552) :
    WbufBit (s.setWord32 (BitVec.ofNat 64 (80 + 4 * j)) v) b =
      if b / 32 = j then v.getLsbD (b % 32) else WbufBit s b := by
  unfold WbufBit
  simp only [MachineState.setWord32, wbuf_align32 hj, wbuf_bo32 hj]
  by_cases hd : b / 64 = j / 2
  · rw [hd, MachineState.getMem_setMem_eq, replaceWord32_getLsbD _ _ _ (by omega) _ (by omega)]
    by_cases hbj : b / 32 = j
    · rw [if_pos hbj, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hbj, if_neg (by omega)]
  · rw [MachineState.getMem_setMem_ne (fun h => hd (wbufW_inj (by omega) (by omega) h)), if_neg (by omega)]

theorem wbuf_getByte_bit (s : MachineState) {k r : Nat} (hk : k < 2944) (hr : r < 8) :
    (s.getByte (BitVec.ofNat 64 (80 + k))).getLsbD r = WbufBit s (8 * k + r) := by
  unfold WbufBit
  simp only [MachineState.getByte, extractByte_getLsbD, wbuf_align8 hk, wbuf_bo8 hk, hr, decide_true,
    Bool.true_and]
  rw [show (8 * k + r) / 64 = k / 8 by omega, show (8 * k + r) % 64 = k % 8 * 8 + r by omega]

/-! ### Phase 3: `LIMBS → WBUF` (`229` steps, `37` limbs = `[0, 1184)`) -/

def LcpInvP (s0 : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (80 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧ LimbsAt u ls ∧
  (∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false)) ∧ PsFrame s0 u

theorem limb_bit {ls : List Nat} (hok : FracCodec.LimbsOK ls) {u : MachineState} (hla : LimbsAt u ls) {k : Nat}
    (hk : k < 38) (r : Nat) (hr : r < 32) :
    (u.getWord32 (limbA k)).getLsbD r = (FracCodec.ofLimbs ls).testBit (32 * k + r) := by
  rw [← BitVec.testBit_toNat, hla k (by unfold N_LIMBS; omega), ofLimbs_getD ls hok k, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

/-- One limb copy `lwu t3, 0(t0); sw t3, 0(t1)` from `LIMBS[k]` to `WBUF + 4k` (code index `idx`). -/
theorem ps_limb_copy (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 38) (idx : Nat) (hidx1 : psLit[idx]? = some 0x0002ee03#32)
    (hidx2 : psLit[idx + 1]? = some 0x01c32023#32) (u : MachineState) (hpc : u.pc = pcP idx)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (80 + 4 * k))
    (hla : LimbsAt u ls)
    (hwb : ∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP (idx + 2) ∧ RegsPreserved [.x28] u v ∧ LimbsAt v ls ∧
      (∀ b < 23552, WbufBit v b = (if b < 32 * (k + 1) then (FracCodec.ofLimbs ls).testBit b else false)) ∧
      PsFrame s0 v := by
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_ps idx 0x0002ee03#32 (rd := .x28) (rs := .x5) hidx1 rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hA : (BitVec.ofNat 64 (80 + 4 * k)).toNat = 80 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_ps (idx + 1) 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) hidx2 rfl
    u1 hpc1 (by rw [hr1 .x6 (by decide), h6]
                exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 = BitVec.ofNat 64 (80 + 4 * k) := by rw [hr1 .x6 (by decide), h6]
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (limbA k) := by rw [hx28, trunc32_zext32, h5]; rfl
  have hfar : ∀ a : Word, (a.toNat < 80 + 4 * k - (80 + 4 * k) % 8 ∨
      80 + 4 * k - (80 + 4 * k) % 8 + 8 ≤ a.toNat) → u2.getMem a = u.getMem a := by
    intro a ha
    rw [hm2, hu1x6, getMem_setWord32_ne _ _ _ _ (by intro h; rw [h, alignToDword_toNat, hA] at ha; omega), hm1]
  refine ⟨u2, Steps.of_eq (hs1.trans hs2) rfl rfl, hpc2, (RegsPreserved.sigCat hr1 hr2).mono (by decide), ?_, ?_, ?_⟩
  · intro i hi
    unfold N_LIMBS at hi
    unfold MachineState.getWord32
    rw [hfar _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
    exact hla i hi
  · intro b hb
    have hbit : WbufBit u2 b = WbufBit (u.setWord32 (BitVec.ofNat 64 (80 + 4 * k)) (u.getWord32 (limbA k))) b := by
      unfold WbufBit; rw [hm2, hu1x6, hword, setWord32_congr hm1]
    rw [hbit, wbufBit_setWord32 u (by omega) _ hb]
    by_cases hbk : b / 32 = k
    · rw [if_pos hbk, if_pos (by omega), limb_bit hok hla hk (b % 32) (Nat.mod_lt _ (by norm_num)),
        show 32 * k + b % 32 = b by omega]
    · rw [if_neg hbk, hwb b hb]
      by_cases hlt : b < 32 * k
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    exact hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]
      exact setWord32_frame _ _ _ (lo := 80) (hi := 3024) (by rw [hA]; omega) (by rw [hA]; omega)
        (by norm_num) (by norm_num) a (by
          have := ha (80, 3024) (by simp [psRegions]); simpa using this))

theorem ps_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcP 73) (hinv : LcpInvP s0 ls k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcP 79 else pcP 73) ∧ LcpInvP s0 ls (k + 1) v := by
  obtain ⟨h5, h6, h7, hla, hwb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hr1, hla1, hwb1, hfr1⟩ := ps_limb_copy s0 hsp ls hok k (by omega) 73 rfl rfl u hpc h5 h6
    hla hwb hfr
  have hst2 := symRun_reloc psS75 psI75 (CodeAt.sub codeAt_ps 75 4 (by decide)) u1 hpc1 trivial
  set v := psS75.res.st.toState u1 (psS75.res.pc.eval u1 + (pcP 75 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved psP75 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM75 u1 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ?_, ?_, ?_, LimbsAt.of_getMem' hla1 hm2,
    fun b hb => by unfold WbufBit; rw [hm2]; exact hwb1 b hb,
    hfr1.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS75.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS75.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, hk1bv]

theorem ps_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 73 → LcpInvP s0 ls k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 79 ∧ LcpInvP s0 ls 37 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_lcp_iter s0 hsp ls hok k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (u : MachineState) (hpc : u.pc = pcP 69) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hval : FracCodec.ofLimbs ls = smallOf p)
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 229 229 v ∧ v.pc = pcP 82 ∧
      v.getReg .x9 = 0#64 ∧ v.getReg .x18 = BitVec.ofNat 64 1178 ∧ v.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit v b = (if b < 1178 then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS69 psI69 (CodeAt.sub codeAt_ps 69 4 (by decide)) u hpc trivial
  set u0 := psS69.res.st.toState u (psS69.res.pc.eval u + (pcP 69 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP69 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM69 u _
  have hu0pc : u0.pc = pcP 73 := by simp only [hu0, SymState.toState_pc, psS69.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS69.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, _, hwb1, hfr1⟩⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc psS79 psI79 (CodeAt.sub codeAt_ps 79 3 (by decide)) u1 hpc1 trivial
  set v := psS79.res.st.toState u1 (psS79.res.pc.eval u1 + (pcP 79 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x18, .x19] u1 v := SymState.regsPreserved psP79 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM79 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl,
    by simp only [hv, SymState.toState_pc, psS79.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl,
    by simp only [hv, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl, ?_,
    hfr1.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  intro b hb
  unfold WbufBit; rw [hm2]
  have h := hwb1 b hb
  unfold WbufBit at h; rw [h, hval]
  by_cases hsmall : b < 1178
  · rw [if_pos (show b < 1184 by omega), if_pos hsmall, sigBit_small p hsmall]
  · rw [if_neg hsmall]
    have hz : (smallOf p).testBit b = false :=
      Nat.testBit_lt_two_pow ((smallOf_lt hp).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz]

/-! ### Phase 4: OR the `181` wire nodes into `WBUF` (`13,164` steps / cycles) -/

theorem wbuf_put_step (p : ParsedSig) {u v : MachineState} (pos n : Nat) (w : Word) (hpos : pos + n ≤ 23552)
    (hprev : ∀ b < 23552, WbufBit u b = (if b < pos then sigBit p b else false))
    (hput : ∀ b < 2 ^ 20, WbufBit v b = (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && w.getLsbD (b - pos))))
    (hmatch : ∀ j < n, w.getLsbD j = sigBit p (pos + j)) :
    ∀ b < 23552, WbufBit v b = (if b < pos + n then sigBit p b else false) := by
  intro b hb
  rw [hput b (by omega), hprev b hb]
  by_cases h1 : b < pos
  · have h2 : ¬ (pos ≤ b) := by omega
    simp [h1, h2, show b < pos + n by omega]
  · by_cases h2 : b < pos + n
    · have h3 : pos ≤ b := by omega
      simp [h1, h2, h3, hmatch (b - pos) (by omega), show pos + (b - pos) = b by omega]
    · simp [h1, h2]

def PWalkInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 181 ∧
  (∀ b < 23552, WbufBit u b = (if b < wirePos i then sigBit p b else false)) ∧ PsFrame s0 u

def wnbCost (i : Nat) : Nat :=
  if i = 12 then 4 else if i = 144 then 6 else if i = 153 then 8
  else if i = 162 then 10 else if i = 172 then 12 else if i = 180 then 13 else 17

def pwcost (i : Nat) : Nat := 56 + wnbCost i

theorem ps_walk_nb (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 181)
    (u : MachineState) (hpc : u.pc = pcP 88) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u (wnbCost i) (wnbCost i) v ∧ v.pc = pcP 112 ∧
      v.getReg .x11 = BitVec.ofNat 64 (wireNb i) ∧
      RegsPreserved [.x5, .x6, .x11] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS88 psI88 (CodeAt.sub codeAt_ps 88 2 (by decide)) u hpc trivial
  set u0 := psS88.res.st.toState u (psS88.res.pc.eval u + (pcP 88 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP88 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM88 u _
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases h12 : i = 12
  · subst h12
    have hu0pc : u0.pc = pcP 105 := by simp only [hu0, SymState.toState_pc, psS88.res, E.eval, CmpOp.eval, h9]; decide
    have hstA := symRun_reloc psS105 psI105 (CodeAt.sub codeAt_ps 105 2 (by decide)) u0 hu0pc trivial
    set v := psS105.res.st.toState u0 (psS105.res.pc.eval u0 + (pcP 105 - 0x1000#64)) with hv
    have hrA : RegsPreserved [.x11] u0 v := SymState.regsPreserved psP105 u0 _
    have hmA : ∀ a, v.getMem a = u0.getMem a := SymState.memEq_of_nil psM105 u0 _
    refine ⟨v, Steps.of_eq (hst0.trans hstA) rfl rfl,
      by simp only [hv, SymState.toState_pc, psS105.res, E.eval]; decide,
      by simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval]; decide,
      (RegsPreserved.sigCat hr0 hrA).mono (by decide), fun a => (hmA a).trans (hm0 a),
      hfr0.step hsp (c := [.x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩
  have hu0pc : u0.pc = pcP 90 := by
    simp only [hu0, SymState.toState_pc, psS88.res, E.eval, CmpOp.eval, h9,
      show (12#64 : Word) = BitVec.ofNat 64 12 from rfl, @bv_beq_ofNat_eq i 12 (by omega) (by norm_num), h12,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc psS90 psI90 (CodeAt.sub codeAt_ps 90 2 (by decide)) u0 hu0pc trivial
  set u1 := psS90.res.st.toState u0 (psS90.res.pc.eval u0 + (pcP 90 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 (SymState.regsPreserved psP90 u0 _)).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM90 u0 _ a).trans (hm0 a)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  by_cases h144 : i = 144
  · subst h144
    have hu1pc : u1.pc = pcP 107 := by simp only [hu1, SymState.toState_pc, psS90.res, E.eval, CmpOp.eval, hu0x9]; decide
    have hstA := symRun_reloc psS107 psI107 (CodeAt.sub codeAt_ps 107 2 (by decide)) u1 hu1pc trivial
    set v := psS107.res.st.toState u1 (psS107.res.pc.eval u1 + (pcP 107 - 0x1000#64)) with hv
    have hrA : RegsPreserved [.x11] u1 v := SymState.regsPreserved psP107 u1 _
    have hmA : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM107 u1 _
    refine ⟨v, Steps.of_eq ((hst0.trans hst1).trans hstA) rfl rfl,
      by simp only [hv, SymState.toState_pc, psS107.res, E.eval]; decide,
      by simp only [hv, SymState.toState_getReg, psS107.res, RegFile.get, E.eval]; decide,
      (RegsPreserved.sigCat hr1 hrA).mono (by decide), fun a => (hmA a).trans (hm1 a),
      hfr1.step hsp (c := [.x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩
  have hu1pc : u1.pc = pcP 92 := by
    simp only [hu1, SymState.toState_pc, psS90.res, E.eval, CmpOp.eval, hu0x9,
      show (144#64 : Word) = BitVec.ofNat 64 144 from rfl, @bv_beq_ofNat_eq i 144 (by omega) (by norm_num), h144,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc psS92 psI92 (CodeAt.sub codeAt_ps 92 2 (by decide)) u1 hu1pc trivial
  set u2 := psS92.res.st.toState u1 (psS92.res.pc.eval u1 + (pcP 92 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5] u u2 := (RegsPreserved.sigCat hr1 (SymState.regsPreserved psP92 u1 _)).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM92 u1 _ a).trans (hm1 a)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  by_cases h153 : i = 153
  · subst h153
    have hu2pc : u2.pc = pcP 107 := by simp only [hu2, SymState.toState_pc, psS92.res, E.eval, CmpOp.eval, hu1x9]; decide
    have hstA := symRun_reloc psS107 psI107 (CodeAt.sub codeAt_ps 107 2 (by decide)) u2 hu2pc trivial
    set v := psS107.res.st.toState u2 (psS107.res.pc.eval u2 + (pcP 107 - 0x1000#64)) with hv
    have hrA : RegsPreserved [.x11] u2 v := SymState.regsPreserved psP107 u2 _
    have hmA : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM107 u2 _
    refine ⟨v, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstA) rfl rfl,
      by simp only [hv, SymState.toState_pc, psS107.res, E.eval]; decide,
      by simp only [hv, SymState.toState_getReg, psS107.res, RegFile.get, E.eval]; decide,
      (RegsPreserved.sigCat hr2 hrA).mono (by decide), fun a => (hmA a).trans (hm2 a),
      hfr2.step hsp (c := [.x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩
  have hu2pc : u2.pc = pcP 94 := by
    simp only [hu2, SymState.toState_pc, psS92.res, E.eval, CmpOp.eval, hu1x9,
      show (153#64 : Word) = BitVec.ofNat 64 153 from rfl, @bv_beq_ofNat_eq i 153 (by omega) (by norm_num), h153,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc psS94 psI94 (CodeAt.sub codeAt_ps 94 2 (by decide)) u2 hu2pc trivial
  set u3 := psS94.res.st.toState u2 (psS94.res.pc.eval u2 + (pcP 94 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5] u u3 := (RegsPreserved.sigCat hr2 (SymState.regsPreserved psP94 u2 _)).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM94 u2 _ a).trans (hm2 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans h9
  have hfr3 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  by_cases h162 : i = 162
  · subst h162
    have hu3pc : u3.pc = pcP 109 := by simp only [hu3, SymState.toState_pc, psS94.res, E.eval, CmpOp.eval, hu2x9]; decide
    have hstA := symRun_reloc psS109 psI109 (CodeAt.sub codeAt_ps 109 2 (by decide)) u3 hu3pc trivial
    set v := psS109.res.st.toState u3 (psS109.res.pc.eval u3 + (pcP 109 - 0x1000#64)) with hv
    have hrA : RegsPreserved [.x11] u3 v := SymState.regsPreserved psP109 u3 _
    have hmA : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM109 u3 _
    refine ⟨v, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstA) rfl rfl,
      by simp only [hv, SymState.toState_pc, psS109.res, E.eval]; decide,
      by simp only [hv, SymState.toState_getReg, psS109.res, RegFile.get, E.eval]; decide,
      (RegsPreserved.sigCat hr3 hrA).mono (by decide), fun a => (hmA a).trans (hm3 a),
      hfr3.step hsp (c := [.x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩
  have hu3pc : u3.pc = pcP 96 := by
    simp only [hu3, SymState.toState_pc, psS94.res, E.eval, CmpOp.eval, hu2x9,
      show (162#64 : Word) = BitVec.ofNat 64 162 from rfl, @bv_beq_ofNat_eq i 162 (by omega) (by norm_num), h162,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst4 := symRun_reloc psS96 psI96 (CodeAt.sub codeAt_ps 96 2 (by decide)) u3 hu3pc trivial
  set u4 := psS96.res.st.toState u3 (psS96.res.pc.eval u3 + (pcP 96 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5] u u4 := (RegsPreserved.sigCat hr3 (SymState.regsPreserved psP96 u3 _)).mono (by decide)
  have hm4 : ∀ a, u4.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM96 u3 _ a).trans (hm3 a)
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans h9
  have hfr4 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  by_cases h172 : i = 172
  · subst h172
    have hu4pc : u4.pc = pcP 109 := by simp only [hu4, SymState.toState_pc, psS96.res, E.eval, CmpOp.eval, hu3x9]; decide
    have hstA := symRun_reloc psS109 psI109 (CodeAt.sub codeAt_ps 109 2 (by decide)) u4 hu4pc trivial
    set v := psS109.res.st.toState u4 (psS109.res.pc.eval u4 + (pcP 109 - 0x1000#64)) with hv
    have hrA : RegsPreserved [.x11] u4 v := SymState.regsPreserved psP109 u4 _
    have hmA : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil psM109 u4 _
    refine ⟨v, Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstA) rfl rfl,
      by simp only [hv, SymState.toState_pc, psS109.res, E.eval]; decide,
      by simp only [hv, SymState.toState_getReg, psS109.res, RegFile.get, E.eval]; decide,
      (RegsPreserved.sigCat hr4 hrA).mono (by decide), fun a => (hmA a).trans (hm4 a),
      hfr4.step hsp (c := [.x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩
  have hu4pc : u4.pc = pcP 98 := by
    simp only [hu4, SymState.toState_pc, psS96.res, E.eval, CmpOp.eval, hu3x9,
      show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, @bv_beq_ofNat_eq i 172 (by omega) (by norm_num), h172,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst5 := symRun_reloc psS98 psI98 (CodeAt.sub codeAt_ps 98 2 (by decide)) u4 hu4pc trivial
  set u5 := psS98.res.st.toState u4 (psS98.res.pc.eval u4 + (pcP 98 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x5] u u5 := (RegsPreserved.sigCat hr4 (SymState.regsPreserved psP98 u4 _)).mono (by decide)
  have hm5 : ∀ a, u5.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM98 u4 _ a).trans (hm4 a)
  have hu5x9 : u5.getReg .x9 = BitVec.ofNat 64 i := (hr5 .x9 (by decide)).trans h9
  have hfr5 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  by_cases h180 : i = 180
  · subst h180
    have hu5pc : u5.pc = pcP 111 := by simp only [hu5, SymState.toState_pc, psS98.res, E.eval, CmpOp.eval, hu4x9]; decide
    have hstA := symRun_reloc psS111 psI111 (CodeAt.sub codeAt_ps 111 1 (by decide)) u5 hu5pc trivial
    set v := psS111.res.st.toState u5 (psS111.res.pc.eval u5 + (pcP 111 - 0x1000#64)) with hv
    have hrA : RegsPreserved [.x11] u5 v := SymState.regsPreserved psP111 u5 _
    have hmA : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil psM111 u5 _
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hstA) rfl rfl,
      by simp only [hv, SymState.toState_pc, psS111.res, E.eval]; decide,
      by simp only [hv, SymState.toState_getReg, psS111.res, RegFile.get, E.eval]; decide,
      (RegsPreserved.sigCat hr5 hrA).mono (by decide), fun a => (hmA a).trans (hm5 a),
      hfr5.step hsp (c := [.x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩
  have hu5pc : u5.pc = pcP 100 := by
    simp only [hu5, SymState.toState_pc, psS98.res, E.eval, CmpOp.eval, hu4x9,
      show (180#64 : Word) = BitVec.ofNat 64 180 from rfl, @bv_beq_ofNat_eq i 180 (by omega) (by norm_num), h180,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hnc : narrCarryLayer i = none := by
    unfold narrCarryLayer
    by_cases h141 : i < 141
    · rw [if_pos h141]
    · rw [if_neg h141]; unfold merkleCarryLayer
      split <;> first | omega | rfl
  have hstA := symRun_reloc psS100 psI100 (CodeAt.sub codeAt_ps 100 5 (by decide)) u5 hu5pc trivial
  set v := psS100.res.st.toState u5 (psS100.res.pc.eval u5 + (pcP 100 - 0x1000#64)) with hv
  have hrA : RegsPreserved [.x5, .x6, .x11] u5 v := SymState.regsPreserved psP100 u5 _
  have hmA : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil psM100 u5 _
  have hcost17 : wnbCost i = 17 := by simp [wnbCost, h12, h144, h153, h162, h172, h180]
  refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hstA)
    (by rw [hcost17]; rfl) (by rw [hcost17]; rfl),
    by simp only [hv, SymState.toState_pc, psS100.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, psS100.res, RegFile.get, E.eval, hu5x9]
       exact kindNb_eval i (by omega) h12 hnc h180,
    (RegsPreserved.sigCat hr5 hrA).mono (by decide), fun a => (hmA a).trans (hm5 a),
    hfr5.step hsp (c := [.x5, .x6, .x11]) (by decide) (by decide) hrA (fun a _ => hmA a)⟩

theorem wireNb_bounds {i : Nat} (hi : i < 181) : 1 ≤ wireNb i ∧ wireNb i ≤ 64 := by
  have hall : (List.range 181).all (fun k => decide (1 ≤ wireNb k ∧ wireNb k ≤ 64)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem sign_node_raw (s0 : MachineState) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p) {i : Nat} (hi : i < 181) :
    ∃ N : Node, NarrAt s0 i N ∧ ∀ j < wireW i, N.getLsbD j = (narrNodeOf p i).getLsbD j := by
  have hns := hnarr i (by unfold N_NARR; omega)
  unfold NarrAtSign at hns
  cases hcl : narrCarryLayer i with
  | none =>
    rw [hcl] at hns
    by_cases h180 : i = 180
    · rw [if_pos h180] at hns
      obtain ⟨a38, ha38M, ha38S, ha38N⟩ := hns
      refine ⟨a38, ha38N, fun j hj => ?_⟩
      subst h180
      have hw : wireW 180 = HMSG_CARRY_RAW_BITS := by decide
      rw [hw] at hj
      rw [← ha38S, auth38Strip_getLsbD ha38M hj]
    · rw [if_neg h180] at hns
      exact ⟨narrNodeOf p i, hns, fun _ _ => rfl⟩
  | some l =>
    rw [hcl] at hns
    obtain ⟨a0, ha0M, ha0S, ha0N⟩ := hns
    refine ⟨a0, ha0N, fun j hj => ?_⟩
    have hw : wireW i = htCarryRawBits l := by
      have hi141 : 141 ≤ i := by
        by_contra h; unfold narrCarryLayer at hcl; rw [if_pos (by omega)] at hcl; cases hcl
      have hmc : merkleCarryLayer (i - 141) = some l := by
        unfold narrCarryLayer at hcl; rwa [if_neg (by omega)] at hcl
      have h180 : i - 141 ≠ HMSG_CARRY_SLOT := by
        intro heq; rw [heq] at hmc; simp [HMSG_CARRY_SLOT, merkleCarryLayer] at hmc
      unfold wireW wireNb
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      unfold merkleRawBits; rw [if_neg h180, hmc]; dsimp only
      have h64 : 64 ≤ htCarryRawBits l := by
        unfold htCarryRawBits; split <;> norm_num
      omega
    rw [hw] at hj
    rw [← ha0S, auth0Strip_getLsbD l ha0M hj]

theorem ps_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 82) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 181 then pcP 82 else pcP 119) ∧
      PWalkInv s0 p (i + 1) v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
  have hst0 := symRun_reloc psS82 psI82 (CodeAt.sub codeAt_ps 82 1 (by decide)) u hpc trivial
  set u0 := psS82.res.st.toState u (psS82.res.pc.eval u + (pcP 82 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP82 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM82 u _
  have hu0pc : u0.pc = pcP 83 := by simp only [hu0, SymState.toState_pc, psS82.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨N, hN_narr, hN_bits⟩ := sign_node_raw s0 p hnarr hi
  obtain ⟨u1, hs1, hpc1, h14, h15, _, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 83 0xe00ff0ef#32 0x1ff600#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS82.res, RegFile.get, E.eval, h9]) N
    (hfr0.narr hsp (by unfold N_NARR; omega) hN_narr)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18)
  have hu1x19 : u1.getReg .x19 = BitVec.ofNat 64 181 := (hr1 .x19 (by decide)).trans ((hr0 .x19 (by decide)).trans h19)
  have hst2 := symRun_reloc psS84 psI84 (CodeAt.sub codeAt_ps 84 3 (by decide)) u1 hpc1 trivial
  set u2 := psS84.res.st.toState u1 (psS84.res.pc.eval u1 + (pcP 84 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP84 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM84 u1 _
  have hu2pc : u2.pc = pcP 87 := by simp only [hu2, SymState.toState_pc, psS84.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hpos_le := wirePos_le (show i ≤ 181 by omega)
  have hpos_ge := wirePos_ge (show i ≤ 181 by omega)
  have hpos_succ_le := wirePos_le (show i + 1 ≤ 181 by omega)
  rw [wirePos_succ hi] at hpos_succ_le
  obtain ⟨u3, hs3, hpc3, hput3, hr3, hfr3⟩ := ps_call_putbits s0 hsp 87 0xe5dff0ef#32 0x1ffe5c#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 N)
    (by omega) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, psS84.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS84.res, RegFile.get, E.eval])
    (by simp only [hu2, SymState.toState_getReg, psS84.res, RegFile.get, E.eval, h14])
  have hwb3 : ∀ b < 23552, WbufBit u3 b = (if b < wirePos i + 64 then sigBit p b else false) :=
    wbuf_put_step p (wirePos i) 64 (nodeLo0 N) (by unfold wireW at hpos_succ_le; omega)
      (fun b hb => by unfold WbufBit; rw [hm2, hm1, hm0]; exact hwb b hb) hput3
      (fun j hj => by
        rw [nodeLo0_getLsbD N hj, sigBit_wire p hi (by unfold wireW; omega), hN_bits j (by unfold wireW; omega)])
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hu1x9)
  have hu3x15 : u3.getReg .x15 = nodeLo1 N := (hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans h15)
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hu1x18)
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 181 := (hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans hu1x19)
  obtain ⟨u4, hs4, hpc4, hu4x11, hr4, hm4, hfr4⟩ := ps_walk_nb s0 hsp i hi u3 hpc3 hu3x9 hfr3
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans hu3x9
  have hu4x15 : u4.getReg .x15 = nodeLo1 N := (hr4 .x15 (by decide)).trans hu3x15
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr4 .x18 (by decide)).trans hu3x18
  have hu4x19 : u4.getReg .x19 = BitVec.ofNat 64 181 := (hr4 .x19 (by decide)).trans hu3x19
  have hst5 := symRun_reloc psS112 psI112 (CodeAt.sub codeAt_ps 112 2 (by decide)) u4 hpc4 trivial
  set u5 := psS112.res.st.toState u4 (psS112.res.pc.eval u4 + (pcP 112 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10, .x12] u4 u5 := SymState.regsPreserved psP112 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil psM112 u4 _
  have hu5pc : u5.pc = pcP 114 := by simp only [hu5, SymState.toState_pc, psS112.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10, .x12]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  obtain ⟨hnb1, hnb64⟩ := wireNb_bounds hi
  obtain ⟨u6, hs6, hpc6, hput6, hr6, hfr6⟩ := ps_call_putbits s0 hsp 114 0xdf1ff0ef#32 0x1ffdf0#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 (wirePos i + 64) (wireNb i) (nodeLo1 N)
    (by omega) hnb1 hnb64
    (by simp only [hu5, SymState.toState_getReg, psS112.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    ((hr5 .x11 (by decide)).trans hu4x11)
    (by simp only [hu5, SymState.toState_getReg, psS112.res, RegFile.get, E.eval, hu4x15])
  have hwb6 : ∀ b < 23552, WbufBit u6 b = (if b < wirePos (i + 1) then sigBit p b else false) := by
    rw [wirePos_succ hi]; unfold wireW
    have h1 := wbuf_put_step p (wirePos i + 64) (wireNb i) (nodeLo1 N)
      (by unfold wireW at hpos_succ_le; omega)
      (fun b hb => by unfold WbufBit; rw [hm5, hm4]; exact hwb3 b hb) hput6
      (fun j hj => by
        rw [nodeLo1_getLsbD N (by omega), show wirePos i + 64 + j = wirePos i + (64 + j) by omega,
          sigBit_wire p hi (by unfold wireW; omega), hN_bits (64 + j) (by unfold wireW; omega)])
    simpa only [Nat.add_assoc] using h1
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 i := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hu4x9)
  have hu6x11 : u6.getReg .x11 = BitVec.ofNat 64 (wireNb i) := (hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hu4x11)
  have hu6x18 : u6.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hu4x18)
  have hu6x19 : u6.getReg .x19 = BitVec.ofNat 64 181 := (hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hu4x19)
  have hst7 := symRun_reloc psS115 psI115 (CodeAt.sub codeAt_ps 115 4 (by decide)) u6 hpc6 trivial
  set v := psS115.res.st.toState u6 (psS115.res.pc.eval u6 + (pcP 115 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x9, .x18] u6 v := SymState.regsPreserved psP115 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil psM115 u6 _
  have hi1bv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  refine ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hs4).trans hst5).trans hs6).trans hst7)
    (by simp only [psS82.res, psS84.res, psS112.res, psS115.res, pwcost]; omega)
    (by simp only [psS82.res, psS84.res, psS112.res, psS115.res, pwcost]; omega), ?_, ?_, ?_, ?_, ?_,
    hfr6.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  · simp only [hv, SymState.toState_pc, psS115.res, E.eval, CmpOp.eval, BinOp.eval, hu6x9, hu6x19, hi1bv,
      bv_ofNat_slt (show i + 1 < 2 ^ 63 by omega) (show 181 < 2 ^ 63 by norm_num)]
    by_cases hlt : i + 1 < 181
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
  · simp only [hv, SymState.toState_getReg, psS115.res, RegFile.get, E.eval, BinOp.eval, hu6x9, hi1bv]
  · simp only [hv, SymState.toState_getReg, psS115.res, RegFile.get, E.eval, BinOp.eval, hu6x18, hu6x11]
    rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, wirePos_succ hi]; unfold wireW; congr 1; omega
  · exact (hr7 .x19 (by decide)).trans hu6x19
  · intro b hb; unfold WbufBit; rw [hm7]; exact hwb6 b hb

def pwsum : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => pwcost i + pwsum (i + 1) n

theorem ps_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p) :
    ∀ n i, i + n = 181 → 1 ≤ n → ∀ u : MachineState, u.pc = pcP 82 → PWalkInv s0 p i u →
      ∃ v, Steps signImage u (pwsum i n) (pwsum i n) v ∧ v.pc = pcP 119 ∧ PWalkInv s0 p 181 v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro i hin _ u hpc hinv
    obtain ⟨w, hs1, hpc1, hinv1⟩ := ps_walk_iter s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hi1 : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hi1] at hinv1
      exact ⟨w, Steps.of_eq hs1 (by simp [pwsum]) (by simp [pwsum]), hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨v, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w hpc1 hinv1
      exact ⟨v, Steps.of_eq (hs1.trans hs2) (by simp [pwsum]) (by simp [pwsum]), hpc2, hinv2⟩

theorem pwsum_walk : pwsum 0 181 = 13164 := by decide +kernel

theorem ps_q4 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p)
    (u : MachineState) (hpc : u.pc = pcP 82) (hinv : PWalkInv s0 p 0 u) :
    ∃ v, Steps signImage u 13164 13164 v ∧ v.pc = pcP 119 ∧
      (∀ b < 23096, WbufBit v b = sigBit p b) ∧ PsFrame s0 v := by
  obtain ⟨v, hs, hpc1, ⟨_, _, _, hwb, hfr⟩⟩ := ps_walk_loop s0 hsp p hnarr 181 0 rfl (by norm_num) u hpc hinv
  rw [pwsum_walk] at hs
  refine ⟨v, hs, hpc1, fun b hb => ?_, hfr⟩
  rw [hwb b (by omega), wirePos_181]
  rw [if_pos hb]

/-! ### Phase 5: restore the stack and return -/

theorem spP_add16 (s0 : MachineState) : spP s0 + 16#64 = s0.getReg .x2 := by
  unfold spP; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `pack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def packSigClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30]

theorem ps_epilogue (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState)
    (hpc : u.pc = pcP 119) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      (∀ a, t.getMem a = u.getMem a) ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
  have h16 := spP_toNat hsp
  have ⟨hal, hlo, hhi⟩ := hsp
  have hobl : psS119.res.obligs u := by
    simp only [Result.obligs, psS119.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS119 psI119 (CodeAt.sub codeAt_ps 119 2 (by decide)) u hpc hobl
  set w := psS119.res.st.toState u (psS119.res.pc.eval u + (pcP 119 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 121 := by simp only [hw, SymState.toState_pc, psS119.res, E.eval]; decide
  have hr2 : RegsPreserved [.x1, .x2] u w := SymState.regsPreserved psP119 u _
  have hm2 : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil psM119 u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS119.res, RegFile.get, E.eval]; rw [hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, psS119.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr.sp, spP_add16]
  have hret := Steps.of_ret codeAt_ps 121 rfl w hwpc
  refine ⟨_, Steps.of_eq (hst2.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · intro a; rw [MachineState.getMem_setPC, hm2]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases e1 : r = .x1
    · subst e1; exact hw1
    · by_cases e2 : r = .x2
      · subst e2; exact hw2
      · rw [hr2 r (by simp [e1, e2])]
        apply hfr.regs r
        show r ∉ Reg.x1 :: Reg.x2 :: packSigClob
        simp only [List.mem_cons, not_or]; exact ⟨e1, e2, hr⟩
  · intro a ha; rw [MachineState.getMem_setPC, hm2]; exact hfr.mem a ha

theorem ps_q5 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 119) (hwb : ∀ b < 23096, WbufBit u b = sigBit p b) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
  obtain ⟨t, hs, hpc', hm, hr, hmem⟩ := ps_epilogue s0 hsp u hpc hfr
  refine ⟨t, hs, hpc', ?_, hr, hmem⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 23096 := by unfold S_BYTES at hi; omega
  rw [readBuffer_getLsbD _ 80 S_BYTES i hi, getLsbD_encodeSig p i hi, getByte_congr hm]
  rw [wbuf_getByte_bit u (k := i / 8) (r := i % 8) (by omega) (Nat.mod_lt _ (by norm_num)),
    show 8 * (i / 8) + i % 8 = i by omega, hwb i (by omega)]

/-! ### `pack_sig` ↔ `encodeSig` -/

def PS_STEPS : Nat := 76393
def PS_CYCLES : Nat := 97909

/-- **`pack_sig` spec** (sign image, called with `ra` and an `SpOK` stack): with the `181` wire nodes of an
    encodable `p` in `NARR` (`NarrSigAtSign`: full Merkle `a0` on carried `auth[l][0]` slots), its counters at
    `CTRS[1..4]` and `HT_PARAMS` initialised, `pack_sig` returns to `ra` with `readBuffer t 80 2887 = encodeSig p`
    in exactly `76,393` steps / `97,909` cycles. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp hz
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1 s hsp p hp hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t1a, hs1a, hpc1a, hls1a, hwz1a, hfr1a⟩ := ps_q1a s hsp p hp hnarr t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t1b, hs1b, hpc1b, hls1b, hwz1b, hfr1b⟩ := ps_q1b s hsp p hp hnarr ht t1a hpc1a hls1a hwz1a hfr1a
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr2⟩ := ps_q2 s hsp p hp hctrs ht t1b hpc1b hls1b hwz1b hfr1b
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hwb3, hfr3⟩ := ps_q3 s hsp p hp t2 hpc2 ls hlen hok hla hval hwz hfr2
  obtain ⟨t4, hs4, hpc4, hwb4, hfr4⟩ := ps_q4 s hsp p hnarr t3 hpc3 ⟨h9, h18, h19, hwb3, hfr3⟩
  obtain ⟨t, hs5, hpc5, hbuf, hregs, hmem⟩ := ps_q5 s hsp p t4 hpc4 hwb4 hfr4
  exact ⟨t, Steps.of_eq (((((((hs0.trans hs1).trans hs1a).trans hs1b).trans hs2).trans hs3).trans hs4).trans hs5) rfl rfl,
    hpc5, hbuf, hregs, hmem⟩

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
