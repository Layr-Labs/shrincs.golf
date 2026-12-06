import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,874 B` `pack_sig`: code, symbolic blocks, frame, call helpers (`SigPackCode.lean`)

Value-independent part of the `pack_sig` proof, shared by `SigPack` (the value spec `packSig_spec`) and
`SignPackGen` (halting on arbitrary `NARR` contents). The proofs live in `SigPack.lean`; the layout:

`packSig_spec`: with the signer's FULL view `P` in `NARR` (`EncodableFull`: full Merkle nodes in the gate-carry
slot `40` and in the four HT-carry slots `32..35`), sign's `pack_sig` (`93` words at `SG_PC_pack_sig`) with its
stubs `pk2` (`35` words, `SG_PC_pk2`) and `gcpk` (`12` words, `SG_PC_gcpk`) writes the wire view
`wv P = gcStripSig (htCarryStripSig P)` as `encodeSig (wv P)` to `SIG = 80`:
0. zero `[LIMBS, WBUF_END)`;
1. Horner over the `175` node hi digits of wire nodes `179..0` (`SMALL` digits `182..8`; `R` = node `13` and the
   four HT-carried nodes `171..174` are skipped): `read_sig_node` + `muladd_limbs` by `150` (step-1 slots) / `69`;
   node `179`'s digit is `x >> 121` of the full gate-carry node (= the stripped node's `>> 105`); `j pk2`;
2. `pk2`: the four carried `sq` digits (`SMALL` digits `7..4`, layer `l = 3..0`, node `139 + htCarrySlot l`,
   `sq = (x >> 107) / T_l`, radix `htCarrySqRadix l`), then the four counters (radix `HT_PARAMS[l] + 64 =
   htMaxCtr l`); `j pack_sig + 160`;
3. copy the `37` limbs into `WBUF` (`SMALL` = bits `[0, 1182)`);
4. raw-stream walk over wire nodes `0..178` (`put_bits`: `13 × 121 | R 97 | 125 × 122 | Merkle 0..31 × 121 |
   carried 32..35 × 107 (the low bits of the full node = those of the stripped node) | 36..39 × 121`), then `gcpk`
   writes node `179` as the `105` bits `x >> 16`;
5. copy `2,874` bytes `WBUF → SIG`.
Exactly `92,735` steps / `113,597` cycles.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigPack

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

def psLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x000052b7#32, 0x80028293#32, 0x27000313#32, 0x0002b023#32, 0x00828293#32, 0xfff30313#32, 0xfe031ae3#32, 0x0b300493#32, 0x00d00293#32, 0x04548863#32, 0xf5548293#32, 0x0042b293#32, 0x04029263#32, 0x00048513#32, 0xf34ff0ef#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928393#32, 0x406383b3#32, 0x0077d5b3#32, 0x04000e13#32, 0x407e0e33#32, 0x01c81e33#32, 0x01c5e5b3#32, 0x04500513#32, 0x05100e13#32, 0x026e0e33#32, 0x01c50533#32, 0xf09ff0ef#32, 0xfff48493#32, 0xfa04d4e3#32, 0x5710006f#32, 0x00001337#32, 0x006282b3#32, 0x3582b583#32, 0xeedff0ef#32, 0xfff48493#32, 0xfe04d0e3#32, 0x000052b7#32, 0x80028293#32, 0x00005337#32, 0x02400393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x0002ee03#32, 0x01c32023#32, 0x00000493#32, 0x49e00913#32, 0x0b300993#32, 0x00048513#32, 0xe94ff0ef#32, 0x00090513#32, 0x04000593#32, 0x00070613#32, 0xec1ff0ef#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928593#32, 0x406585b3#32, 0xff348293#32, 0x00029463#32, 0x02100593#32, 0xf5548293#32, 0x0042b293#32, 0x00028463#32, 0x02b00593#32, 0x04090513#32, 0x00078613#32, 0xe89ff0ef#32, 0x00b90933#32, 0x04090913#32, 0x00148493#32, 0xfb34c2e3#32, 0x27c0006f#32, 0x2780006f#32, 0x05000313#32, 0x000013b7#32, 0xb3a38393#32, 0x0002ce03#32, 0x01c30023#32, 0x00128293#32, 0x00130313#32, 0xfff38393#32, 0xfe0396e3#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]

def psB0 : List (BitVec 32) := (psLit.drop 0).take 5
shrincs_block psS0 := symRun {} psB0 0x1000#64 9
theorem psI0 : allPcIndep psB0 = true := rfl
theorem psP0 : regFilePreserved [.x2, .x5, .x6] psS0.res.st.regs = true := rfl
def psB5 : List (BitVec 32) := (psLit.drop 5).take 4
shrincs_block psS5 := symRun {} psB5 0x1000#64 8
theorem psI5 : allPcIndep psB5 = true := rfl
theorem psP5 : regFilePreserved [.x5, .x6] psS5.res.st.regs = true := rfl
def psB9 : List (BitVec 32) := (psLit.drop 9).take 1
shrincs_block psS9 := symRun {} psB9 0x1000#64 5
theorem psI9 : allPcIndep psB9 = true := rfl
theorem psP9 : regFilePreserved [.x9] psS9.res.st.regs = true := rfl
theorem psM9 : psS9.res.st.mem = [] := rfl
def psB10 : List (BitVec 32) := (psLit.drop 10).take 2
shrincs_block psS10 := symRun {} psB10 0x1000#64 6
theorem psI10 : allPcIndep psB10 = true := rfl
theorem psP10 : regFilePreserved [.x5] psS10.res.st.regs = true := rfl
theorem psM10 : psS10.res.st.mem = [] := rfl
def psB12 : List (BitVec 32) := (psLit.drop 12).take 3
shrincs_block psS12 := symRun {} psB12 0x1000#64 7
theorem psI12 : allPcIndep psB12 = true := rfl
theorem psP12 : regFilePreserved [.x5] psS12.res.st.regs = true := rfl
theorem psM12 : psS12.res.st.mem = [] := rfl
def psB15 : List (BitVec 32) := (psLit.drop 15).take 1
shrincs_block psS15 := symRun {} psB15 0x1000#64 5
theorem psI15 : allPcIndep psB15 = true := rfl
theorem psP15 : regFilePreserved [.x10] psS15.res.st.regs = true := rfl
theorem psM15 : psS15.res.st.mem = [] := rfl
def psB17 : List (BitVec 32) := (psLit.drop 17).take 13
shrincs_block psS17 := symRun {} psB17 0x1000#64 17
theorem psI17 : allPcIndep psB17 = true := rfl
theorem psP17 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28] psS17.res.st.regs = true := rfl
theorem psM17 : psS17.res.st.mem = [] := rfl
def psB31 : List (BitVec 32) := (psLit.drop 31).take 2
shrincs_block psS31 := symRun {} psB31 0x1000#64 6
theorem psI31 : allPcIndep psB31 = true := rfl
theorem psP31 : regFilePreserved [.x9] psS31.res.st.regs = true := rfl
theorem psM31 : psS31.res.st.mem = [] := rfl
def psB33 : List (BitVec 32) := (psLit.drop 33).take 1
shrincs_block psS33 := symRun {} psB33 0x1000#64 5
theorem psI33 : allPcIndep psB33 = true := rfl
theorem psP33 : regFilePreserved [] psS33.res.st.regs = true := rfl
theorem psM33 : psS33.res.st.mem = [] := rfl
def psB40 : List (BitVec 32) := (psLit.drop 40).take 4
shrincs_block psS40 := symRun {} psB40 0x1000#64 8
theorem psI40 : allPcIndep psB40 = true := rfl
theorem psP40 : regFilePreserved [.x5, .x6, .x7] psS40.res.st.regs = true := rfl
theorem psM40 : psS40.res.st.mem = [] := rfl
def psB46 : List (BitVec 32) := (psLit.drop 46).take 4
shrincs_block psS46 := symRun {} psB46 0x1000#64 8
theorem psI46 : allPcIndep psB46 = true := rfl
theorem psP46 : regFilePreserved [.x5, .x6, .x7] psS46.res.st.regs = true := rfl
theorem psM46 : psS46.res.st.mem = [] := rfl
def psB52 : List (BitVec 32) := (psLit.drop 52).take 3
shrincs_block psS52 := symRun {} psB52 0x1000#64 7
theorem psI52 : allPcIndep psB52 = true := rfl
theorem psP52 : regFilePreserved [.x9, .x18, .x19] psS52.res.st.regs = true := rfl
theorem psM52 : psS52.res.st.mem = [] := rfl
def psB55 : List (BitVec 32) := (psLit.drop 55).take 1
shrincs_block psS55 := symRun {} psB55 0x1000#64 5
theorem psI55 : allPcIndep psB55 = true := rfl
theorem psP55 : regFilePreserved [.x10] psS55.res.st.regs = true := rfl
theorem psM55 : psS55.res.st.mem = [] := rfl
def psB57 : List (BitVec 32) := (psLit.drop 57).take 3
shrincs_block psS57 := symRun {} psB57 0x1000#64 7
theorem psI57 : allPcIndep psB57 = true := rfl
theorem psP57 : regFilePreserved [.x10, .x11, .x12] psS57.res.st.regs = true := rfl
theorem psM57 : psS57.res.st.mem = [] := rfl
def psB61 : List (BitVec 32) := (psLit.drop 61).take 6
shrincs_block psS61 := symRun {} psB61 0x1000#64 10
theorem psI61 : allPcIndep psB61 = true := rfl
theorem psP61 : regFilePreserved [.x5, .x6, .x11] psS61.res.st.regs = true := rfl
theorem psM61 : psS61.res.st.mem = [] := rfl
def psB67 : List (BitVec 32) := (psLit.drop 67).take 1
shrincs_block psS67 := symRun {} psB67 0x1000#64 5
theorem psI67 : allPcIndep psB67 = true := rfl
theorem psP67 : regFilePreserved [.x11] psS67.res.st.regs = true := rfl
theorem psM67 : psS67.res.st.mem = [] := rfl
def psB68 : List (BitVec 32) := (psLit.drop 68).take 3
shrincs_block psS68 := symRun {} psB68 0x1000#64 7
theorem psI68 : allPcIndep psB68 = true := rfl
theorem psP68 : regFilePreserved [.x5] psS68.res.st.regs = true := rfl
theorem psM68 : psS68.res.st.mem = [] := rfl
def psB71 : List (BitVec 32) := (psLit.drop 71).take 1
shrincs_block psS71 := symRun {} psB71 0x1000#64 5
theorem psI71 : allPcIndep psB71 = true := rfl
theorem psP71 : regFilePreserved [.x11] psS71.res.st.regs = true := rfl
theorem psM71 : psS71.res.st.mem = [] := rfl
def psB72 : List (BitVec 32) := (psLit.drop 72).take 2
shrincs_block psS72 := symRun {} psB72 0x1000#64 6
theorem psI72 : allPcIndep psB72 = true := rfl
theorem psP72 : regFilePreserved [.x10, .x12] psS72.res.st.regs = true := rfl
theorem psM72 : psS72.res.st.mem = [] := rfl
def psB75 : List (BitVec 32) := (psLit.drop 75).take 4
shrincs_block psS75 := symRun {} psB75 0x1000#64 8
theorem psI75 : allPcIndep psB75 = true := rfl
theorem psP75 : regFilePreserved [.x9, .x18] psS75.res.st.regs = true := rfl
theorem psM75 : psS75.res.st.mem = [] := rfl
def psB79 : List (BitVec 32) := (psLit.drop 79).take 1
shrincs_block psS79 := symRun {} psB79 0x1000#64 5
theorem psI79 : allPcIndep psB79 = true := rfl
theorem psP79 : regFilePreserved [] psS79.res.st.regs = true := rfl
theorem psM79 : psS79.res.st.mem = [] := rfl
def psB81 : List (BitVec 32) := (psLit.drop 81).take 3
shrincs_block psS81 := symRun {} psB81 0x1000#64 7
theorem psI81 : allPcIndep psB81 = true := rfl
theorem psP81 : regFilePreserved [.x6, .x7] psS81.res.st.regs = true := rfl
theorem psM81 : psS81.res.st.mem = [] := rfl
def psB86 : List (BitVec 32) := (psLit.drop 86).take 4
shrincs_block psS86 := symRun {} psB86 0x1000#64 8
theorem psI86 : allPcIndep psB86 = true := rfl
theorem psP86 : regFilePreserved [.x5, .x6, .x7] psS86.res.st.regs = true := rfl
theorem psM86 : psS86.res.st.mem = [] := rfl
def psB90 : List (BitVec 32) := (psLit.drop 90).take 2
shrincs_block psS90 := symRun {} psB90 0x1000#64 6
theorem psI90 : allPcIndep psB90 = true := rfl
theorem psP90 : regFilePreserved [.x1, .x2] psS90.res.st.regs = true := rfl
theorem psM90 : psS90.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem psCode_eq : packSigCode = psLit := rfl

abbrev PS : Word := AutoLayout.SG_PC_pack_sig
abbrev pcP (k : Nat) : Word := PS + BitVec.ofNat 64 (4 * k)

theorem codeAt_ps : CodeAt signImage PS psLit := psCode_eq ▸ codeAt_packSig_sign

theorem pcP_toNat {k : Nat} (hk : k < 1000) : (pcP k).toNat = 0x2530 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (PS : Word).toNat = 0x2530 from rfl]; omega

theorem pcP_even {k : Nat} (hk : k < 1000) : pcP k &&& ~~~1#64 = pcP k :=
  and_not1_of_even (by rw [pcP_toNat hk]; omega)

/-! #### `pk2` (`35` words at `SG_PC_pk2`): carried `sq` digits and counters -/

def pkLit : List (BitVec 32) := [0x00300493#32, 0x0034b293#32, 0x00229293#32, 0x0a848513#32, 0x00550533#32, 0x96dfe0ef#32, 0x02b7d313#32, 0x01581393#32, 0x00736333#32, 0x0024b293#32, 0x0000d5b7#32, 0x58a58593#32, 0x000013b7#32, 0xd6938393#32, 0x025383b3#32, 0x007585b3#32, 0x02b355b3#32, 0x01500513#32, 0x40550533#32, 0x940ff0ef#32, 0xfff48493#32, 0xfa04d8e3#32, 0x00300493#32, 0x00749293#32, 0x00003337#32, 0x006282b3#32, 0xc402b503#32, 0x00349293#32, 0x00001337#32, 0x006282b3#32, 0x3582b583#32, 0x910ff0ef#32, 0xfff48493#32, 0xfc04dce3#32, 0xa24ff06f#32]

def pkB0 : List (BitVec 32) := (pkLit.drop 0).take 1
shrincs_block pkS0 := symRun {} pkB0 0x1000#64 5
theorem pkI0 : allPcIndep pkB0 = true := rfl
theorem pkP0 : regFilePreserved [.x9] pkS0.res.st.regs = true := rfl
theorem pkM0 : pkS0.res.st.mem = [] := rfl
def pkB1 : List (BitVec 32) := (pkLit.drop 1).take 4
shrincs_block pkS1 := symRun {} pkB1 0x1000#64 8
theorem pkI1 : allPcIndep pkB1 = true := rfl
theorem pkP1 : regFilePreserved [.x5, .x10] pkS1.res.st.regs = true := rfl
theorem pkM1 : pkS1.res.st.mem = [] := rfl
def pkB6 : List (BitVec 32) := (pkLit.drop 6).take 13
shrincs_block pkS6 := symRun {} pkB6 0x1000#64 17
theorem pkI6 : allPcIndep pkB6 = true := rfl
theorem pkP6 : regFilePreserved [.x5, .x6, .x7, .x10, .x11] pkS6.res.st.regs = true := rfl
theorem pkM6 : pkS6.res.st.mem = [] := rfl
def pkB20 : List (BitVec 32) := (pkLit.drop 20).take 2
shrincs_block pkS20 := symRun {} pkB20 0x1000#64 6
theorem pkI20 : allPcIndep pkB20 = true := rfl
theorem pkP20 : regFilePreserved [.x9] pkS20.res.st.regs = true := rfl
theorem pkM20 : pkS20.res.st.mem = [] := rfl
def pkB22 : List (BitVec 32) := (pkLit.drop 22).take 1
shrincs_block pkS22 := symRun {} pkB22 0x1000#64 5
theorem pkI22 : allPcIndep pkB22 = true := rfl
theorem pkP22 : regFilePreserved [.x9] pkS22.res.st.regs = true := rfl
theorem pkM22 : pkS22.res.st.mem = [] := rfl
def pkB23 : List (BitVec 32) := (pkLit.drop 23).take 8
shrincs_block pkS23 := symRun {} pkB23 0x1000#64 12
theorem pkI23 : allPcIndep pkB23 = true := rfl
theorem pkP23 : regFilePreserved [.x5, .x6, .x10, .x11] pkS23.res.st.regs = true := rfl
theorem pkM23 : pkS23.res.st.mem = [] := rfl
def pkB32 : List (BitVec 32) := (pkLit.drop 32).take 2
shrincs_block pkS32 := symRun {} pkB32 0x1000#64 6
theorem pkI32 : allPcIndep pkB32 = true := rfl
theorem pkP32 : regFilePreserved [.x9] pkS32.res.st.regs = true := rfl
theorem pkM32 : pkS32.res.st.mem = [] := rfl
def pkB34 : List (BitVec 32) := (pkLit.drop 34).take 1
shrincs_block pkS34 := symRun {} pkB34 0x1000#64 5
theorem pkI34 : allPcIndep pkB34 = true := rfl
theorem pkP34 : regFilePreserved [] pkS34.res.st.regs = true := rfl
theorem pkM34 : pkS34.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem pkCode_eq : AutoLayout.SG_CODE_pk2 = pkLit := rfl

abbrev PK : Word := AutoLayout.SG_PC_pk2
abbrev pcK (k : Nat) : Word := PK + BitVec.ofNat 64 (4 * k)

theorem codeAt_pk : CodeAt signImage PK pkLit := pkCode_eq ▸ AutoLayout.codeAt_SG_pk2

theorem pcK_toNat {k : Nat} (hk : k < 1000) : (pcK k).toNat = 0x3324 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (PK : Word).toNat = 0x3324 from rfl]; omega

theorem pcK_even {k : Nat} (hk : k < 1000) : pcK k &&& ~~~1#64 = pcK k :=
  and_not1_of_even (by rw [pcK_toNat hk]; omega)

/-! ### Frame invariant -/

/-- Registers `pack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def psClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

/-- Memory `pack_sig` writes (besides its stack slot): `SIG` dwords `[80, 2968)` and `[LIMBS, WBUF_END)`. -/
def psRegions : List (Nat × Nat) := [(80, 2968), (0x4800, 0x5b80)]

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

/-- Dwords in `[2968, 0x4800)` (`CTRS`, `HT_PARAMS`, `NARR`) and below `80` are never written. -/
theorem PsFrame.keep {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {a : Word}
    (ha : (2968 ≤ a.toNat ∧ a.toNat < 0x4800) ∨ a.toNat < 80) : u.getMem a = s0.getMem a :=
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
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 93)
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
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 93)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 301 412 v ∧ v.pc = pcP (idx + 1) ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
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
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 93)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 21 21 t ∧ t.pc = pcP (idx + 1) ∧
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
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem pk_call_rsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : pkLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcK idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 35)
    (u : MachineState) (hpc : u.pc = pcK idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcK (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_pk idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcK_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem pk_call_muladd (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : pkLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcK idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 35)
    (u : MachineState) (hpc : u.pc = pcK idx) (hfr : PsFrame s0 u) (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 301 412 v ∧ v.pc = pcK (idx + 1) ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_pk idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, _, hr1, hm1⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v0 hpc0 D c hD hc ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
    (by rw [hr0 .x11 (by decide), ha1])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcK_even (by omega)], hl1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := mulAddLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

/-! ### Phase 0: prologue and zeroing `[LIMBS, WBUF_END)` (`2,501` steps) -/

def ZeroInv (s0 : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 8 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (624 - k) ∧
  (∀ j < k, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s0 u

theorem ps_zero_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 624) (u : MachineState)
    (hpc : u.pc = pcP 5) (hinv : ZeroInv s0 k u) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if k + 1 = 624 then pcP 9 else pcP 5) ∧ ZeroInv s0 (k + 1) v := by
  obtain ⟨h5, h6, hz, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x4800 + 8 * k)).toNat = 0x4800 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hobl : psS5.res.obligs u := by
    simp only [Result.obligs, psS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega)
  have hst := symRun_reloc psS5 psI5 (CodeAt.sub codeAt_ps 5 4 (by decide)) u hpc hobl
  set v := psS5.res.st.toState u (psS5.res.pc.eval u + (pcP 5 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x5, .x6] u v := SymState.regsPreserved psP5 u _
  have hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (0x4800 + 8 * k) then 0#64 else u.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, psS5.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero]
  have hk1bv : BitVec.ofNat 64 (624 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (624 - (k + 1)) := by
    rw [show 624 - k = (624 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS5.res, E.eval, CmpOp.eval, BinOp.eval, h6, hk1bv]
    by_cases h0 : k + 1 = 624
    · rw [if_pos h0, show 624 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (624 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS5.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 0x4800 + 8 * k + 8 = 0x4800 + 8 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS5.res, RegFile.get, E.eval, BinOp.eval, h6, hk1bv]
  · intro j hj
    rw [hm]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]
    · rw [if_neg (fun h => hjk (by have := congrArg BitVec.toNat h; rw [hA, bv_ofNat_toNat_of_lt (by omega)] at this; omega))]
      exact hz j (by omega)
  · exact hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr (fun a ha => by
      rw [hm, if_neg]; intro he; rw [he] at ha
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; rw [hA] at this; omega)

theorem ps_zero_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 624 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 5 → ZeroInv s0 k u →
      ∃ v, Steps signImage u (4 * m) (4 * m) v ∧ v.pc = pcP 9 ∧ ZeroInv s0 624 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_zero_iter s0 hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 624 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q0 (s : MachineState) (hpc : s.pc = pcP 0) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s 2501 2501 t ∧ t.pc = pcP 9 ∧
      (∀ j < 624, t.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s t := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : psS0.res.obligs s := by
    simp only [Result.obligs, psS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spP at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc psS0 psI0 (CodeAt.sub codeAt_ps 0 5 (by decide)) s hpc hobl
  set u0 := psS0.res.st.toState s (psS0.res.pc.eval s + (pcP 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcP 5 := by simp only [hu0, SymState.toState_pc, psS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x2, .x5, .x6] s u0 := SymState.regsPreserved psP0 s _
  have hu0m : ∀ a, u0.getMem a = if a = spP s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, psS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  have hfr0 : PsFrame s u0 := by
    refine ⟨by simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl,
      by rw [hu0m, if_pos rfl], hu0r.mono (by decide), fun a ha => ?_⟩
    rw [hu0m, if_neg]; intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [psMem])
    rw [h16] at this; omega
  have hinv0 : ZeroInv s 0 u0 := by
    refine ⟨?_, ?_, fun j hj => by omega, hfr0⟩
    · simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, ⟨_, _, hz, hfr1⟩⟩ := ps_zero_loop s hsp 624 0 rfl (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hz, hfr1⟩

/-! ### Gate carry: wire node `179` (Merkle slot `40`, `105` raw bits = `x >> 16`) by the stub `gcpk`

`pack_sig` word `80` is `j gcpk`; `gcpk` (sign words `1594..1605`, `AutoLayout.SG_PC_gcpk`) is
`li a0, 179; call read_sig_node; put_bits(s2, 48, a4 >> 16); put_bits(s2 + 48, 57, a5); lui t0, 0x5; j pack_sig+81`. -/

def gpLit : List (BitVec 32) := [0x0b300513#32, 0xbb8ff0ef#32, 0x00090513#32, 0x03000593#32, 0x01075613#32,
  0xbe5ff0ef#32, 0x03090513#32, 0x03900593#32, 0x00078613#32, 0xbd5ff0ef#32, 0x000052b7#32, 0xd61ff06f#32]

abbrev GP : Word := AutoLayout.SG_PC_gcpk
abbrev pcG (k : Nat) : Word := GP + BitVec.ofNat 64 (4 * k)

set_option maxRecDepth 100000 in
theorem codeAt_gp : CodeAt signImage GP gpLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pcG_toNat {k : Nat} (hk : k < 1000) : (pcG k).toNat = 0x28e8 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (GP : Word).toNat = 0x28e8 from rfl]; omega

theorem pcG_even {k : Nat} (hk : k < 1000) : pcG k &&& ~~~1#64 = pcG k :=
  and_not1_of_even (by rw [pcG_toNat hk]; omega)

def gpB0 : List (BitVec 32) := (gpLit.drop 0).take 1
shrincs_block gpS0 := symRun {} gpB0 0x1000#64 5
theorem gpI0 : allPcIndep gpB0 = true := rfl
theorem gpP0 : regFilePreserved [.x10] gpS0.res.st.regs = true := rfl
theorem gpM0 : gpS0.res.st.mem = [] := rfl
def gpB2 : List (BitVec 32) := (gpLit.drop 2).take 3
shrincs_block gpS2 := symRun {} gpB2 0x1000#64 7
theorem gpI2 : allPcIndep gpB2 = true := rfl
theorem gpP2 : regFilePreserved [.x10, .x11, .x12] gpS2.res.st.regs = true := rfl
theorem gpM2 : gpS2.res.st.mem = [] := rfl
def gpB6 : List (BitVec 32) := (gpLit.drop 6).take 3
shrincs_block gpS6 := symRun {} gpB6 0x1000#64 7
theorem gpI6 : allPcIndep gpB6 = true := rfl
theorem gpP6 : regFilePreserved [.x10, .x11, .x12] gpS6.res.st.regs = true := rfl
theorem gpM6 : gpS6.res.st.mem = [] := rfl
def gpB10 : List (BitVec 32) := (gpLit.drop 10).take 2
shrincs_block gpS10 := symRun {} gpB10 0x1000#64 6
theorem gpI10 : allPcIndep gpB10 = true := rfl
theorem gpP10 : regFilePreserved [.x5] gpS10.res.st.regs = true := rfl
theorem gpM10 : gpS10.res.st.mem = [] := rfl

theorem gp_call_rsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : gpLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcG idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 12)
    (u : MachineState) (hpc : u.pc = pcG idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcG (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_gp idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcG_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem gp_call_putbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : gpLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcG idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 12)
    (u : MachineState) (hpc : u.pc = pcG idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 21 21 t ∧ t.pc = pcG (idx + 1) ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      RegsPreserved (.x1 :: putBitsClob) u t ∧ PsFrame s0 t := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_gp idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨t, hs1, hpc1, hbits, hm1, hr1⟩ := putBits_spec codeAt_putBits_sign v0 hpc0 pos n v (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x12 (by decide), ha2])
  refine ⟨t, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcG_even (by omega)], ?_,
    RegsPreserved.sigCat hr0 hr1, ?_⟩
  · intro b hb; rw [hbits b hb]; unfold WbufBit; rw [hm0]
  · exact hfr0.step hsp (c := putBitsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem gcStrip_getLsbD (x : Node) {j : Nat} (hj : j < 113) : (gcStrip x).getLsbD j = x.getLsbD (16 + j) := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, gcStrip_toNat, Nat.testBit_div_two_pow, Nat.add_comm]

/-! ### `WBUF` bit-level store lemmas -/

theorem wbuf_align32 {j : Nat} (hj : j < 736) :
    alignToDword (BitVec.ofNat 64 (0x5000 + 4 * j)) = wbufW (j / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo32 {j : Nat} (hj : j < 736) : byteOffset (BitVec.ofNat 64 (0x5000 + 4 * j)) / 4 = j % 2 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbuf_align8 {k : Nat} (hk : k < 2944) : alignToDword (BitVec.ofNat 64 (0x5000 + k)) = wbufW (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo8 {k : Nat} (hk : k < 2944) : byteOffset (BitVec.ofNat 64 (0x5000 + k)) = k % 8 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbufBit_setWord32 (s : MachineState) {j : Nat} (hj : j < 736) (v : BitVec 32) {b : Nat} (hb : b < 23552) :
    WbufBit (s.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * j)) v) b =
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
    (s.getByte (BitVec.ofNat 64 (0x5000 + k))).getLsbD r = WbufBit s (8 * k + r) := by
  unfold WbufBit
  simp only [MachineState.getByte, extractByte_getLsbD, wbuf_align8 hk, wbuf_bo8 hk, hr, decide_true,
    Bool.true_and]
  rw [show (8 * k + r) / 64 = k / 8 by omega, show (8 * k + r) % 64 = k % 8 * 8 + r by omega]

theorem limbsAt_zero {u : MachineState} (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) :
    LimbsAt u (List.replicate 37 0) := by
  intro i hi
  unfold N_LIMBS at hi
  have hal : alignToDword (limbA i) = BitVec.ofNat 64 (0x4800 + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hx : ∀ q, extractWord32 0#64 q = 0#32 := by
    intro q; apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [extractWord32_getLsbD]; simp
  have hg : (List.replicate 37 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [hg]
  simp only [MachineState.getWord32, hal, hz (i / 2) (by omega), hx]
  rfl

/-- One `put_bits` of a correct field extends the `WBUF` prefix invariant. -/
theorem wbuf_put_step {u v : MachineState} (p : ParsedSig) (pos n : Nat) (w : Word)
    (hput : ∀ b, b < 2 ^ 20 → WbufBit v b =
      (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && w.getLsbD (b - pos))))
    (hinv : ∀ b < 23552, WbufBit u b = (if b < pos then sigBit p b else false))
    (hw : ∀ j < n, w.getLsbD j = sigBit p (pos + j)) :
    ∀ b < 23552, WbufBit v b = (if b < pos + n then sigBit p b else false) := by
  intro b hb
  rw [hput b (by omega), hinv b hb]
  by_cases h1 : b < pos
  · simp [h1, show b < pos + n by omega]
  · by_cases h2 : b < pos + n
    · rw [hw (b - pos) (by omega), show pos + (b - pos) = b by omega]
      simp [h1, h2, show pos ≤ b by omega]
    · simp [h1, h2]

theorem trunc8_zext8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num)), Nat.mod_eq_of_lt b.isLt]

theorem sig_byte_ne {i j : Nat} (hi : i < 2874) (hj : j < 2874) (h : i ≠ j) :
    (BitVec.ofNat 64 (80 + i) : Word) ≠ BitVec.ofNat 64 (80 + j) := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega

theorem spP_add16 (s0 : MachineState) : spP s0 + 16#64 = s0.getReg .x2 := by
  unfold spP; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `pack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def packSigClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

/-! ### Small evaluation lemmas for the stage-2 code -/

/-- `addi t0, s1, -171; sltiu t0, t0, 4`: the HT-carried flag of wire node `i` (`171 ≤ i < 175`). -/
theorem carried_ult {i : Nat} (hi : i < 2 ^ 63) :
    BitVec.ult (BitVec.ofNat 64 i + 0xffffffffffffff55#64) 4#64 = decide (171 ≤ i ∧ i < 175) := by
  unfold BitVec.ult
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (0xffffffffffffff55#64 : Word).toNat = 18446744073709551445 from rfl,
    show (4#64 : Word).toNat = 4 from rfl]
  by_cases h : 171 ≤ i ∧ i < 175
  · rw [decide_eq_true h]; exact decide_eq_true (by omega)
  · rw [decide_eq_false h]; exact decide_eq_false (by omega)

theorem carried_ult_t {i : Nat} (h : 171 ≤ i ∧ i < 175) :
    BitVec.ult (BitVec.ofNat 64 i + 0xffffffffffffff55#64) 4#64 = true := by
  rw [carried_ult (by omega)]; exact decide_eq_true h

theorem carried_ult_f {i : Nat} (hi : i < 2 ^ 63) (h : ¬ (171 ≤ i ∧ i < 175)) :
    BitVec.ult (BitVec.ofNat 64 i + 0xffffffffffffff55#64) 4#64 = false := by
  rw [carried_ult hi]; exact decide_eq_false h

/-- `addi t0, s1, -13` is nonzero away from `R`. -/
theorem r_ne {i : Nat} (hi : i < 2 ^ 63) (h : i ≠ 13) : BitVec.ofNat 64 i + 0xfffffffffffffff3#64 ≠ 0#64 := by
  intro he; have := congrArg BitVec.toNat he
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (0xfffffffffffffff3#64 : Word).toNat = 18446744073709551603 from rfl,
    show (0#64 : Word).toNat = 0 from rfl] at this
  omega

/-- `NARR` index of the node carrying layer `l`'s digest carry (`pk2`'s `s1 + 168 + 4 · (s1 < 3)`). -/
def sqNode (l : Nat) : Nat := if l < 3 then 172 + l else 171

theorem sqNode_eq {l : Nat} (hl : l < 4) : sqNode l = 139 + htCarrySlot l := by
  rw [htCarrySlot_eq]; unfold sqNode htCarryLevel; split_ifs <;> omega

theorem sqNode_range {l : Nat} (hl : l < 4) : 171 ≤ sqNode l ∧ sqNode l < 175 := by
  unfold sqNode; split_ifs <;> omega

/-- `pk2` words `1..4`: `a0 = s1 + 168 + ((s1 < 3) << 2)`. -/
theorem sq_node_eval {l : Nat} (hl : l < 4) :
    BinOp.eval .add (BinOp.eval .add (BitVec.ofNat 64 l) 0xa8#64)
      (BinOp.eval .sll (BinOp.eval .sltu (BitVec.ofNat 64 l) 3#64) 2#64) = BitVec.ofNat 64 (sqNode l) := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- `pk2` words `17..18`: the `sq` radix `21 - (s1 < 2)`. -/
theorem sq_rad_eval {l : Nat} (hl : l < 4) :
    BinOp.eval .sub 0x15#64 (BinOp.eval .sltu (BitVec.ofNat 64 l) 2#64) = BitVec.ofNat 64 (htCarrySqRadix l) := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- `(lo1 >> 43) | (hi << 21)` is `node >> 107`. -/
theorem sq_hi_regs (N : Node) :
    (nodeLo1 N >>> 43) ||| (BitVec.ofNat 64 (nodeHiBit N) <<< 21) = BitVec.ofNat 64 (N.toNat / 2 ^ 107) := by
  have hN := N.isLt
  have hhi : nodeHiBit N < 2 := by rw [nodeHiBit_eq_div]; omega
  apply BitVec.eq_of_toNat_eq
  have hlo : (nodeLo1 N >>> 43).toNat < 2 ^ 21 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat]; omega
  rw [bv_or_shl_toNat _ _ 21 (by omega) hlo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    nodeLo1_toNat, bv_ofNat_toNat_of_lt (show nodeHiBit N < 2 ^ 64 by omega), nodeHiBit_eq_div,
    bv_ofNat_toNat_of_lt (show N.toNat / 2 ^ 107 < 2 ^ 64 by omega)]
  omega

theorem htCarryT_lt (l : Nat) : htCarryT l < 2 ^ 64 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htCarryT]; decide

/-- `pk2` words `6..16`: `sq = (node >> 107) / T_l` (`T_l = 54666 + 3433 · (s1 < 2)`). -/
theorem sq_div_eval (N : Node) {l : Nat} (hl : l < 4) :
    BinOp.eval .divu (BinOp.eval .or (BinOp.eval .srl (nodeLo1 N) 0x2b#64)
        (BinOp.eval .sll (BitVec.ofNat 64 (nodeHiBit N)) 0x15#64))
      (BinOp.eval .add (BinOp.eval .mul 0xd69#64 (BinOp.eval .sltu (BitVec.ofNat 64 l) 2#64)) 0xd58a#64) =
    BitVec.ofNat 64 (htCarrySq l N) := by
  have hT : BinOp.eval .add (BinOp.eval .mul 0xd69#64 (BinOp.eval .sltu (BitVec.ofNat 64 l) 2#64)) 0xd58a#64 =
      BitVec.ofNat 64 (htCarryT l) := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hA : BinOp.eval .or (BinOp.eval .srl (nodeLo1 N) 0x2b#64)
      (BinOp.eval .sll (BitVec.ofNat 64 (nodeHiBit N)) 0x15#64) = BitVec.ofNat 64 (N.toNat / 2 ^ 107) :=
    sq_hi_regs N
  rw [hT, hA, show htCarrySq l N = N.toNat / 2 ^ 107 / htCarryT l from rfl]
  exact rv64_divu_ofNat' _ _ (by have := N.isLt; omega) (htCarryT_pos l) (htCarryT_lt l)

theorem hp_radix_addr' (l : Nat) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  rw [show l * 2 ^ 7 + 11328 = 0x2c00 + 128 * l + 64 by omega]

theorem hp_addr_nat (l : Nat) : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (0x2c40 + 128 * l) := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]; congr 1; omega

theorem ctr_addr (l : Nat) : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
  rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
  rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]

/-! ### Shared invariants, Phase 3 (`LIMBS → WBUF`) and Phase 5 (`WBUF → SIG`) loops, cost tables -/

/-- `WBUF` dwords `0..367` are zero. -/
def WbufZero (u : MachineState) : Prop := ∀ k < 368, u.getMem (wbufW k) = 0#64

theorem smallRadices_getD_le {d : Nat} (hd : d < 183) : smallRadices.getD d 0 ≤ 2 ^ 23 := by
  by_cases h4 : d < 4
  · rw [smallRadices_getD_lo h4]; exact le_trans (htWireRadix_le d) (htMaxCtr_le d)
  · rw [show d = 4 + (d - 4) by omega, smallRadices_getD_hi (by omega)]
    exact le_trans (hiRad_le150 _) (by norm_num)

/-! ### Phase 3: `LIMBS → WBUF` (`225` steps) -/

def LcpInvP (s0 : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (36 - k) ∧ LimbsAt u ls ∧
  (∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false)) ∧ PsFrame s0 u

theorem limb_bit {ls : List Nat} (hok : FracCodec.LimbsOK ls) {u : MachineState} (hla : LimbsAt u ls) {k : Nat}
    (hk : k < 37) (r : Nat) (hr : r < 32) :
    (u.getWord32 (limbA k)).getLsbD r = (FracCodec.ofLimbs ls).testBit (32 * k + r) := by
  rw [← BitVec.testBit_toNat, hla k (by unfold N_LIMBS; omega), ofLimbs_getD ls hok k, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

/-- One limb copy `lwu t3, 0(t0); sw t3, 0(t1)` from `LIMBS[k]` to `WBUF + 4k` (code index `idx`). -/
theorem ps_limb_copy (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 37) (idx : Nat) (hidx1 : psLit[idx]? = some 0x0002ee03#32)
    (hidx2 : psLit[idx + 1]? = some 0x01c32023#32) (u : MachineState) (hpc : u.pc = pcP idx)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k))
    (hla : LimbsAt u ls)
    (hwb : ∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP (idx + 2) ∧ RegsPreserved [.x28] u v ∧ LimbsAt v ls ∧
      (∀ b < 23552, WbufBit v b = (if b < 32 * (k + 1) then (FracCodec.ofLimbs ls).testBit b else false)) ∧
      PsFrame s0 v := by
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_ps idx 0x0002ee03#32 (rd := .x28) (rs := .x5) hidx1 rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hA : (BitVec.ofNat 64 (0x5000 + 4 * k)).toNat = 0x5000 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_ps (idx + 1) 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) hidx2 rfl
    u1 hpc1 (by rw [hr1 .x6 (by decide), h6]
                exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) := by rw [hr1 .x6 (by decide), h6]
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (limbA k) := by rw [hx28, trunc32_zext32, h5]; rfl
  have hfar : ∀ a : Word, (a.toNat < 0x5000 + 4 * k - (0x5000 + 4 * k) % 8 ∨
      0x5000 + 4 * k - (0x5000 + 4 * k) % 8 + 8 ≤ a.toNat) → u2.getMem a = u.getMem a := by
    intro a ha
    rw [hm2, hu1x6, getMem_setWord32_ne _ _ _ _ (by intro h; rw [h, alignToDword_toNat, hA] at ha; omega), hm1]
  refine ⟨u2, Steps.of_eq (hs1.trans hs2) rfl rfl, hpc2, (RegsPreserved.sigCat hr1 hr2).mono (by decide), ?_, ?_, ?_⟩
  · intro i hi
    unfold N_LIMBS at hi
    unfold MachineState.getWord32
    rw [hfar _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
    exact hla i (by unfold N_LIMBS; omega)
  · intro b hb
    have e : WbufBit u2 b = WbufBit (u.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * k)) (u.getWord32 (limbA k))) b := by
      unfold WbufBit; rw [hm2, hu1x6, hword, setWord32_congr hm1]
    rw [e, wbufBit_setWord32 _ (by omega) _ hb]
    by_cases hbk : b / 32 = k
    · rw [if_pos hbk, if_pos (by omega), limb_bit hok hla (by omega) _ (by omega)]; congr 1; omega
    · rw [if_neg hbk, hwb b hb]
      by_cases hlt : b < 32 * k
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    exact hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]; exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x5b80) (by rw [hA]; omega)
        (by rw [hA]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x5b80) (by simp [psRegions]); simpa using this))

theorem ps_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 36) (u : MachineState) (hpc : u.pc = pcP 44) (hinv : LcpInvP s0 ls k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 36 then pcP 50 else pcP 44) ∧ LcpInvP s0 ls (k + 1) v := by
  obtain ⟨h5, h6, h7, hla, hwb, hfr⟩ := hinv
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok k (by omega) 44 rfl rfl u hpc h5 h6
    hla hwb hfr
  have hst3 := symRun_reloc psS46 psI46 (CodeAt.sub codeAt_ps 46 4 (by decide)) u2 hpc2 trivial
  set v := psS46.res.st.toState u2 (psS46.res.pc.eval u2 + (pcP 46 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP46 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM46 u2 _
  have hk1bv : BitVec.ofNat 64 (36 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (36 - (k + 1)) := by
    rw [show 36 - k = (36 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq (hs2.trans hst3) rfl rfl, ?_, ?_, ?_, ?_, LimbsAt.of_getMem' hla2 hm3,
    fun b hb => by unfold WbufBit; rw [hm3]; exact hwb2 b hb,
    hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS46.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 36
    · rw [if_pos h0, show 36 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (36 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS46.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS46.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x5000 + 4 * k + 4 = 0x5000 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS46.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]

theorem ps_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ m k, k + m = 36 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 44 → LcpInvP s0 ls k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 50 ∧ LcpInvP s0 ls 36 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_lcp_iter s0 hsp ls hok k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 36 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩


def CpInv (s0 base : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + k) ∧ u.getReg .x6 = BitVec.ofNat 64 (80 + k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (2874 - k) ∧
  (∀ j < k, u.getByte (BitVec.ofNat 64 (80 + j)) = base.getByte (BitVec.ofNat 64 (0x5000 + j))) ∧
  (∀ a : Word, (a.toNat < 80 ∨ 2968 ≤ a.toNat) → u.getMem a = base.getMem a) ∧ PsFrame s0 u


theorem ps_cp_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 2874)
    (u : MachineState) (hpc : u.pc = pcP 84) (hinv : CpInv s0 base k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 2874 then pcP 90 else pcP 84) ∧ CpInv s0 base (k + 1) v := by
  obtain ⟨h5, h6, h7, hb, hfar, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x5000 + k)).toNat = 0x5000 + k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (80 + k)).toNat = 80 + k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lbu codeAt_ps 84 0x0002ce03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hsrc : u.getByte (BitVec.ofNat 64 (0x5000 + k)) = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hA]; omega))]
  have hse : u1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (80 + k) := by
    rw [hr1 .x6 (by decide), h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb codeAt_ps 85 0x01c30023#32 (rs1 := .x6) (rs2 := .x28) (off := 0#12)
    rfl rfl u1 hpc1 (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hB]; unfold MEMORY_BYTES; omega) (by omega))
  have hval : (u1.getReg .x28).truncate 8 = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    rw [hx28, trunc8_zext8, h5, hsrc]
  have hst3 := symRun_reloc psS86 psI86 (CodeAt.sub codeAt_ps 86 4 (by decide)) u2 hpc2 trivial
  set v := psS86.res.st.toState u2 (psS86.res.pc.eval u2 + (pcP 86 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP86 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM86 u2 _
  have hk1bv : BitVec.ofNat 64 (2874 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2874 - (k + 1)) := by
    rw [show 2874 - k = (2874 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hmem : ∀ a, v.getMem a = (u.setByte (BitVec.ofNat 64 (80 + k)) (base.getByte (BitVec.ofNat 64 (0x5000 + k)))).getMem a := by
    intro a; rw [hm3, hm2, hse, hval, setByte_congr hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS86.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 2874
    · rw [if_pos h0, show 2874 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (2874 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS86.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro j hj
    rw [getByte_congr hmem]
    by_cases hjk : j = k
    · subst hjk; rw [getByte_setByte_eq]
    · rw [getByte_setByte_ne _ _ _ _ (sig_byte_ne (by omega) (by omega) hjk)]; exact hb j (by omega)
  · intro a ha
    rw [hmem, setByte_frame _ _ _ (lo := 80) (hi := 2968) (by rw [hB]; omega) (by rw [hB]; omega) (by norm_num)
      (by norm_num) a ha]
    exact hfar a ha
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hse]; exact setByte_frame _ _ _ (lo := 80) (hi := 2968) (by rw [hB]; omega) (by rw [hB]; omega)
        (by norm_num) (by norm_num) a (by have := ha (80, 2968) (by simp [psRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem ps_cp_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 2874 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 84 → CpInv s0 base k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 90 ∧ CpInv s0 base 2874 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_cp_iter s0 base hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 2874 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩


/-- Steps / cycles of Horner iteration `i` (`R` and the four HT-carried nodes only decrement). -/
def hcost (i : Nat) : Nat := if i = 13 then 4 else if 171 ≤ i ∧ i < 175 then 7 else 330
def hcostc (i : Nat) : Nat := if i = 13 then 4 else if 171 ≤ i ∧ i < 175 then 7 else 444

/-- Total steps / cycles of Horner iterations `i, i - 1, …, 0`. -/
def hsum : Nat → Nat
  | 0 => hcost 0
  | i + 1 => hcost (i + 1) + hsum i

def hsumc : Nat → Nat
  | 0 => hcostc 0
  | i + 1 => hcostc (i + 1) + hsumc i

set_option maxRecDepth 100000 in
theorem hsum_180 : hsum 179 = 57782 ∧ hsumc 179 = 77732 := by decide +kernel

/-- Steps of walk iteration `i`: `69`, `+1` for `R` (`li a1, 33`) and the carried nodes (`li a1, 43`). -/
def pwcost (i : Nat) : Nat := if i = 13 ∨ (171 ≤ i ∧ i < 175) then 70 else 69

def pwsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => pwcost k + pwsum (k + 1) m

set_option maxRecDepth 100000 in
theorem pwsum_walk : pwsum 0 179 = 12356 := by decide +kernel

/-! ### Exact cost of `pack_sig` -/

/-- `2,501 + 57,783 + 2,560 + 225 + 12,416 + 17,250` (phases 0..5). -/
def PS_STEPS : Nat := 92735
/-- `2,501 + 77,733 + 3,472 + 225 + 12,416 + 17,250` (`mul`/`divu` cost `4`). -/
def PS_CYCLES : Nat := 113597

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
