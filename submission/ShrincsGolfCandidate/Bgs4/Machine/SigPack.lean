import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,899 B` `pack_sig` ↔ `Scheme.encodeSig` (`SigPack.lean`)

`packSig_spec`: sign's `pack_sig` (`97` insns at `SG_PC_pack_sig`) zeroes `[LIMBS, WBUF_END)`, Horner-encodes
`SMALL` (the `180` hi digits of wire nodes `180..0`, `R` = node `12` skipped, via `read_sig_node` +
`muladd_limbs` by `141` (slots) / `67` (chain, Merkle), then the `4` counters by `htMaxCtr l`), copies the `38`
limbs into `WBUF` (`SMALL` = bits `[0, 1186)`), ORs the `181` wire nodes into the raw stream with `put_bits`
(`12 × 121 | R 97 | 128 × 122 | 40 × 121` from bit `1186`), and copies `2,899` bytes `WBUF → SIG`. Result:
`readBuffer t 80 2899 = encodeSig p` in exactly `93,845` steps / `115,361` cycles.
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

def psLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x0b400493#32, 0x00c00293#32, 0x04548263#32, 0x00048513#32,
  0xf70ff0ef#32, 0x08d4b293#32, 0x00d4b313#32, 0x03928393#32, 0x406383b3#32, 0x0077d5b3#32,
  0x04000e13#32, 0x407e0e33#32, 0x01c81e33#32, 0x01c5e5b3#32, 0x04300513#32, 0x04a00e13#32,
  0x026e0e33#32, 0x01c50533#32, 0xf35ff0ef#32, 0xfff48493#32, 0xfa04dae3#32, 0x00300493#32,
  0x00017537#32, 0x00349293#32, 0x00001337#32, 0x006282b3#32, 0x3582b583#32, 0xf11ff0ef#32,
  0xfff48493#32, 0xfe04d2e3#32, 0x000052b7#32, 0x80028293#32, 0x00005337#32, 0x02600393#32,
  0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32,
  0x00000493#32, 0x4a200913#32, 0x0b500993#32, 0x00048513#32, 0xed0ff0ef#32, 0x00090513#32,
  0x04000593#32, 0x00070613#32, 0xeedff0ef#32, 0x00c00293#32, 0x02548663#32, 0x08d4b293#32,
  0x00d4b313#32, 0x03928593#32, 0x406585b3#32, 0x04090513#32, 0x00078613#32, 0xec9ff0ef#32,
  0x00b90933#32, 0x04090913#32, 0x0180006f#32, 0x04090513#32, 0x02100593#32, 0x00078613#32,
  0xeadff0ef#32, 0x06190913#32, 0x00148493#32, 0xfb34c0e3#32, 0x000052b7#32, 0x05000313#32,
  0x000013b7#32, 0xb5338393#32, 0x0002ce03#32, 0x01c30023#32, 0x00128293#32, 0x00130313#32,
  0xfff38393#32, 0xfe0396e3#32, 0x00013083#32, 0x01010113#32, 0x00008067#32
]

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
def psB5 : List (BitVec 32) := (psLit.drop 5).take 1
shrincs_block psS5 := symRun {} psB5 0x1000#64 5
theorem psI5 : allPcIndep psB5 = true := rfl
theorem psP5 : regFilePreserved [.x10] psS5.res.st.regs = true := rfl
theorem psM5 : psS5.res.st.mem = [] := rfl
def psB7 : List (BitVec 32) := (psLit.drop 7).take 13
shrincs_block psS7 := symRun {} psB7 0x1000#64 17
theorem psI7 : allPcIndep psB7 = true := rfl
theorem psP7 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28] psS7.res.st.regs = true := rfl
theorem psM7 : psS7.res.st.mem = [] := rfl
def psB21 : List (BitVec 32) := (psLit.drop 21).take 2
shrincs_block psS21 := symRun {} psB21 0x1000#64 6
theorem psI21 : allPcIndep psB21 = true := rfl
theorem psP21 : regFilePreserved [.x9] psS21.res.st.regs = true := rfl
theorem psM21 : psS21.res.st.mem = [] := rfl
def psB23 : List (BitVec 32) := (psLit.drop 23).take 1
shrincs_block psS23 := symRun {} psB23 0x1000#64 5
theorem psI23 : allPcIndep psB23 = true := rfl
theorem psP23 : regFilePreserved [.x9] psS23.res.st.regs = true := rfl
theorem psM23 : psS23.res.st.mem = [] := rfl
def psB24 : List (BitVec 32) := (psLit.drop 24).take 5
shrincs_block psS24 := symRun {} psB24 0x1000#64 14
theorem psI24 : allPcIndep psB24 = true := rfl
theorem psP24 : regFilePreserved [.x5, .x6, .x10, .x11] psS24.res.st.regs = true := rfl
theorem psM24 : psS24.res.st.mem = [] := rfl
def psB30 : List (BitVec 32) := (psLit.drop 30).take 2
shrincs_block psS30 := symRun {} psB30 0x1000#64 6
theorem psI30 : allPcIndep psB30 = true := rfl
theorem psP30 : regFilePreserved [.x9] psS30.res.st.regs = true := rfl
theorem psM30 : psS30.res.st.mem = [] := rfl
def psB32 : List (BitVec 32) := (psLit.drop 32).take 4
shrincs_block psS32 := symRun {} psB32 0x1000#64 8
theorem psI32 : allPcIndep psB32 = true := rfl
theorem psP32 : regFilePreserved [.x5, .x6, .x7] psS32.res.st.regs = true := rfl
theorem psM32 : psS32.res.st.mem = [] := rfl
def psB38 : List (BitVec 32) := (psLit.drop 38).take 4
shrincs_block psS38 := symRun {} psB38 0x1000#64 8
theorem psI38 : allPcIndep psB38 = true := rfl
theorem psP38 : regFilePreserved [.x5, .x6, .x7] psS38.res.st.regs = true := rfl
theorem psM38 : psS38.res.st.mem = [] := rfl
def psB42 : List (BitVec 32) := (psLit.drop 42).take 3
shrincs_block psS42 := symRun {} psB42 0x1000#64 7
theorem psI42 : allPcIndep psB42 = true := rfl
theorem psP42 : regFilePreserved [.x9, .x18, .x19] psS42.res.st.regs = true := rfl
theorem psM42 : psS42.res.st.mem = [] := rfl
def psB45 : List (BitVec 32) := (psLit.drop 45).take 1
shrincs_block psS45 := symRun {} psB45 0x1000#64 5
theorem psI45 : allPcIndep psB45 = true := rfl
theorem psP45 : regFilePreserved [.x10] psS45.res.st.regs = true := rfl
theorem psM45 : psS45.res.st.mem = [] := rfl
def psB47 : List (BitVec 32) := (psLit.drop 47).take 3
shrincs_block psS47 := symRun {} psB47 0x1000#64 7
theorem psI47 : allPcIndep psB47 = true := rfl
theorem psP47 : regFilePreserved [.x10, .x11, .x12] psS47.res.st.regs = true := rfl
theorem psM47 : psS47.res.st.mem = [] := rfl
def psB51 : List (BitVec 32) := (psLit.drop 51).take 2
shrincs_block psS51 := symRun {} psB51 0x1000#64 6
theorem psI51 : allPcIndep psB51 = true := rfl
theorem psP51 : regFilePreserved [.x5] psS51.res.st.regs = true := rfl
theorem psM51 : psS51.res.st.mem = [] := rfl
def psB53 : List (BitVec 32) := (psLit.drop 53).take 6
shrincs_block psS53 := symRun {} psB53 0x1000#64 10
theorem psI53 : allPcIndep psB53 = true := rfl
theorem psP53 : regFilePreserved [.x5, .x6, .x10, .x11, .x12] psS53.res.st.regs = true := rfl
theorem psM53 : psS53.res.st.mem = [] := rfl
def psB60 : List (BitVec 32) := (psLit.drop 60).take 3
shrincs_block psS60 := symRun {} psB60 0x1000#64 7
theorem psI60 : allPcIndep psB60 = true := rfl
theorem psP60 : regFilePreserved [.x18] psS60.res.st.regs = true := rfl
theorem psM60 : psS60.res.st.mem = [] := rfl
def psB63 : List (BitVec 32) := (psLit.drop 63).take 3
shrincs_block psS63 := symRun {} psB63 0x1000#64 7
theorem psI63 : allPcIndep psB63 = true := rfl
theorem psP63 : regFilePreserved [.x10, .x11, .x12] psS63.res.st.regs = true := rfl
theorem psM63 : psS63.res.st.mem = [] := rfl
def psB67 : List (BitVec 32) := (psLit.drop 67).take 1
shrincs_block psS67 := symRun {} psB67 0x1000#64 5
theorem psI67 : allPcIndep psB67 = true := rfl
theorem psP67 : regFilePreserved [.x18] psS67.res.st.regs = true := rfl
theorem psM67 : psS67.res.st.mem = [] := rfl
def psB68 : List (BitVec 32) := (psLit.drop 68).take 2
shrincs_block psS68 := symRun {} psB68 0x1000#64 6
theorem psI68 : allPcIndep psB68 = true := rfl
theorem psP68 : regFilePreserved [.x9] psS68.res.st.regs = true := rfl
theorem psM68 : psS68.res.st.mem = [] := rfl
def psB70 : List (BitVec 32) := (psLit.drop 70).take 4
shrincs_block psS70 := symRun {} psB70 0x1000#64 8
theorem psI70 : allPcIndep psB70 = true := rfl
theorem psP70 : regFilePreserved [.x5, .x6, .x7] psS70.res.st.regs = true := rfl
theorem psM70 : psS70.res.st.mem = [] := rfl
def psB76 : List (BitVec 32) := (psLit.drop 76).take 4
shrincs_block psS76 := symRun {} psB76 0x1000#64 8
theorem psI76 : allPcIndep psB76 = true := rfl
theorem psP76 : regFilePreserved [.x5, .x6, .x7] psS76.res.st.regs = true := rfl
theorem psM76 : psS76.res.st.mem = [] := rfl
def psB80 : List (BitVec 32) := (psLit.drop 80).take 2
shrincs_block psS80 := symRun {} psB80 0x1000#64 6
theorem psI80 : allPcIndep psB80 = true := rfl
theorem psP80 : regFilePreserved [.x1, .x2] psS80.res.st.regs = true := rfl
theorem psM80 : psS80.res.st.mem = [] := rfl


set_option maxRecDepth 100000 in
theorem psCode_eq : packSigCode = psLit := rfl

abbrev PS : Word := AutoLayout.SG_PC_pack_sig
abbrev pcP (k : Nat) : Word := PS + BitVec.ofNat 64 (4 * k)

theorem codeAt_ps : CodeAt signImage PS psLit := psCode_eq ▸ codeAt_packSig_sign

theorem pcP_toNat {k : Nat} (hk : k < 1000) : (pcP k).toNat = PS.toNat + 4 * k := by
  have hPS : (PS : Word).toNat < 0x3000 := by decide
  rw [show pcP k = PS + BitVec.ofNat 64 (4 * k) from rfl, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem pcP_even {k : Nat} (hk : k < 1000) : pcP k &&& ~~~1#64 = pcP k :=
  and_not1_of_even (by
    have hPS : (PS : Word).toNat % 2 = 0 := by decide
    rw [pcP_toNat hk]
    omega)

/-! ### Frame invariant -/

/-- Registers `pack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def psClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

/-- Memory `pack_sig` writes (besides its stack slot): `SIG` dwords `[80, 2984)` and `[LIMBS, WBUF_END)`. -/
def psRegions : List (Nat × Nat) := [(80, 2984), (0x4800, 0x5b80)]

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

/-- Dwords in `[2984, 0x4800)` (`CTRS`, `HT_PARAMS`, `NARR`) and below `80` are never written. -/
theorem PsFrame.keep {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {a : Word}
    (ha : (2984 ≤ a.toNat ∧ a.toNat < 0x4800) ∨ a.toNat < 80) : u.getMem a = s0.getMem a :=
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
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 97)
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
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 97)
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
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 97)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 20 20 t ∧ t.pc = pcP (idx + 1) ∧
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

/-! ### Phase 0: save the return address -/

theorem ps_q0 (s : MachineState) (hpc : s.pc = pcP 0) (hsp : SpOK (s.getReg .x2)) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = pcP 2 ∧
      (∀ j < 624, t.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s t := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : psS0.res.obligs s := by
    simp only [Result.obligs, psS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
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
    rw [h16] at this; omega
  refine ⟨u0, hst0, hu0pc, fun j hj => ?_, hfr0⟩
  rw [hu0m, if_neg]
  · exact hz j hj
  · intro he
    have he' := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), h16] at he'
    omega

/-! ### Phase 1: Horner over the `180` hi digits (`1 + 180 × 335 + 4` steps) -/

/-- `WBUF` dwords `0..367` are zero. -/
def WbufZero (u : MachineState) : Prop := ∀ k < 368, u.getMem (wbufW k) = 0#64

theorem hcount_lt {i : Nat} (hi : i < 181) (hR : i ≠ 12) : hcount i < 180 := by
  unfold hcount; split_ifs <;> omega

/-- The `SMALL` hi digit of wire node `i ≠ 12` (`SMALL` digit `4 + hcount i`) is `NARR[i] / 2^(64 + wireNb i)`. -/
theorem smallDigit_node (p : ParsedSig) {i : Nat} (hi : i < 181) (hR : i ≠ 12) :
    (smallDigits p).getD (4 + hcount i) 0 = (narrNodeOf p i).toNat / 2 ^ (64 + wireNb i) := by
  have hhc := hcount_lt hi hR
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_neg (show ¬ (4 + hcount i < D_LAYERS) by unfold D_LAYERS; omega)]
  by_cases h12 : i < 12
  · have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
    rw [dif_pos (show 4 + hcount i < 16 by omega)]
    have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      unfold narrNodeOf; rw [dif_pos h12]
    have hk : 4 + hcount i - 4 = i := by omega
    simp only [hk]
    rw [e, show 64 + wireNb i = 121 by unfold wireNb; split_ifs <;> omega]
  · have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
    rw [dif_neg (show ¬ (4 + hcount i < 16) by omega)]
    by_cases h141 : i < 141
    · rw [dif_pos (show 4 + hcount i < 144 by omega)]
      have e : narrNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
      have hk : 4 + hcount i - 16 = i - 13 := by omega
      simp only [hk]
      rw [e, show 64 + wireNb i = 122 by unfold wireNb; split_ifs <;> omega]
    · rw [dif_neg (show ¬ (4 + hcount i < 144) by omega), dif_pos (show 4 + hcount i < 184 by omega)]
      have e : narrNodeOf p i = p.merkle ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos hi]
      have hk : 4 + hcount i - 144 = i - 141 := by omega
      simp only [hk]
      rw [e, show 64 + wireNb i = 121 by unfold wireNb; split_ifs <;> omega]

/-- The radix of `SMALL` digit `4 + hcount i` (`i ≠ 12`): `141` for slots (`i < 13`), `67` otherwise. -/
theorem smallRadix_node {i : Nat} (hi : i < 181) (hR : i ≠ 12) :
    smallRadices.getD (4 + hcount i) 0 = if i < 13 then 141 else 67 := by
  rw [smallRadices_getD_hi (hcount_lt hi hR)]
  unfold hiRad hcount
  split_ifs <;> omega

theorem smallRadices_getD_le {d : Nat} (hd : d < 184) : smallRadices.getD d 0 ≤ 2 ^ 23 := by
  by_cases h4 : d < 4
  · rw [smallRadices_getD_lo h4]; exact le_trans (htWireRadix_le d) (htMaxCtr_le d)
  · rw [show d = 4 + (d - 4) by omega, smallRadices_getD_hi (by omega)]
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
    node `i`'s. -/
def HorInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + hcount (i + 1)))
      ((smallDigits p).drop (4 + hcount (i + 1)))) ∧
  WbufZero u ∧ PsFrame s0 u

/-- Steps / cycles of Horner iteration `i` (`R` = node `12` only decrements). -/
def hcost (i : Nat) : Nat := if i = 12 then 4 else 335
def hcostc (i : Nat) : Nat := if i = 12 then 4 else 452

theorem ps_hor_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAt s0 p) (i : Nat) (hi : i ≤ 180) (u : MachineState) (hpc : u.pc = pcP 3)
    (hinv : HorInv s0 p i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 3 else pcP 23) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + hcount i)) ((smallDigits p).drop (4 + hcount i))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS3 psI3 (CodeAt.sub codeAt_ps 3 2 (by decide)) u hpc trivial
  set u0 := psS3.res.st.toState u (psS3.res.pc.eval u + (pcP 3 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP3 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM3 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 12 then pcP 21 else pcP 5) := by
    simp only [hu0, SymState.toState_pc, psS3.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  -- the common tail `addi s1, s1, -1; bgez s1, ps_hor`
  have htail : ∀ w : MachineState, w.pc = pcP 21 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 3 else pcP 23) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS21 psI21 (CodeAt.sub codeAt_ps 21 2 (by decide)) w hwpc trivial
    set v := psS21.res.st.toState w (psS21.res.pc.eval w + (pcP 21 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP21 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM21 w _
    refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS21.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
      · rw [if_neg h1, show i = 0 by omega]; decide
    · simp only [hv, SymState.toState_getReg, psS21.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hR : i = 12
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1, ?_⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
    rw [hval, hR]; try rfl
  · rw [if_neg hR] at hu0pc
    have hi' : i < 181 := by omega
    have hst1 := symRun_reloc psS5 psI5 (CodeAt.sub codeAt_ps 5 1 (by decide)) u0 hu0pc trivial
    set u1 := psS5.res.st.toState u0 (psS5.res.pc.eval u0 + (pcP 5 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP5 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM5 u0 _
    have hu1pc : u1.pc = pcP 6 := by simp only [hu1, SymState.toState_pc, psS5.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 6 0xf70ff0ef#32 0x1ff770#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS5.res, RegFile.get, E.eval, hu0x9]) (narrNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
    have hst3 := symRun_reloc psS7 psI7 (CodeAt.sub codeAt_ps 7 13 (by decide)) u2 hpc2 trivial
    set u3 := psS7.res.st.toState u2 (psS7.res.pc.eval u2 + (pcP 7 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u2 u3 := SymState.regsPreserved psP7 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM7 u2 _
    have hu3pc : u3.pc = pcP 20 := by simp only [hu3, SymState.toState_pc, psS7.res, E.eval]; decide
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    have hnb := wireNb_cases i
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS7.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega), h15, h16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb, smallDigit_node p hi' hR]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + hcount i) 0) := by
      rw [smallRadix_node hi' hR]
      simp only [hu3, SymState.toState_getReg, psS7.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hfr3 := hfr2.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
    have hhc := hcount_lt hi' hR
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 20 0xf35ff0ef#32 0x1fff34#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
      (lt_of_lt_of_le (hsx.2 (4 + hcount i) (by rw [smallDigits_length]; omega))
        (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := 4 + hcount i) (by omega) hlen hok
      (by rw [hval, hcount_succ hR, Nat.add_assoc])
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by rw [show hcost i = 335 by simp [hcost, hR]]; try rfl)
      (by rw [show hcostc i = 452 by simp [hcostc, hR]]; try rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5, hval'⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

/-- Total steps / cycles of Horner iterations `i, i - 1, …, 0`. -/
def hsum : Nat → Nat
  | 0 => hcost 0
  | i + 1 => hcost (i + 1) + hsum i

def hsumc : Nat → Nat
  | 0 => hcostc 0
  | i + 1 => hcostc (i + 1) + hsumc i

theorem ps_hor_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAt s0 p) :
    ∀ i, i ≤ 180 → ∀ u : MachineState, u.pc = pcP 3 → HorInv s0 p i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 23 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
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
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

set_option maxRecDepth 100000 in
theorem hsum_180 : hsum 180 = 60304 ∧ hsumc 180 = 81364 := by decide +kernel

theorem limbsAt_zero {u : MachineState} (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) :
    LimbsAt u (List.replicate 38 0) := by
  intro i hi
  unfold N_LIMBS at hi
  have hal : alignToDword (limbA i) = BitVec.ofNat 64 (0x4800 + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hx : ∀ q, extractWord32 0#64 q = 0#32 := by
    intro q; apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [extractWord32_getLsbD]; simp
  have hg : (List.replicate 38 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [hg]
  simp only [MachineState.getWord32, hal, hz (i / 2) (by omega), hx]
  rfl

theorem ps_q1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAt s0 p) (u : MachineState) (hpc : u.pc = pcP 2)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 60305 81365 v ∧ v.pc = pcP 23 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS2 psI2 (CodeAt.sub codeAt_ps 2 1 (by decide)) u hpc trivial
  set u0 := psS2.res.st.toState u (psS2.res.pc.eval u + (pcP 2 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP2 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM2 u _
  have hu0pc : u0.pc = pcP 3 := by simp only [hu0, SymState.toState_pc, psS2.res, E.eval]; decide
  have hinv : HorInv s0 p 180 u0 := by
    refine ⟨?_, ⟨List.replicate 38 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0, ?_⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS2.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [show 4 + hcount (180 + 1) = 184 from rfl, List.drop_eq_nil_of_le (by rw [smallRadices_length]),
        FracCodec.encode_nil_left]
      simp [FracCodec.ofLimbs]
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop s0 hsp p hp hnarr 180 le_rfl u0 hu0pc hinv
  rw [hsum_180.1, hsum_180.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### Phase 2: Horner over the four counters (`1 + 4 × 316` steps)

The counter radix is the `lui a0, 0x17` constant `0x17000 = htWireRadix l` (word `35` of `pack_sig`), not
`HT_PARAMS[l] + 64`; the counters in `CTRS` are already reduced modulo it (`SignHt.hwOk`). -/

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
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 24) (hinv : CtrInvP s0 p l u) :
    ∃ v, Steps signImage u 316 430 v ∧ v.pc = (if 1 ≤ l then pcP 24 else pcP 32) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop l) ((smallDigits p).drop l)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hobl : psS24.res.obligs u := by
    simp only [Result.obligs, psS24.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst0 := symRun_reloc psS24 psI24 (CodeAt.sub codeAt_ps 24 5 (by decide)) u hpc hobl
  set u0 := psS24.res.st.toState u (psS24.res.pc.eval u + (pcP 24 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP24 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM24 u _
  have hu0pc : u0.pc = pcP 29 := by simp only [hu0, SymState.toState_pc, psS24.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS24.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [smallRadices_getD_lo hl]; rfl
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS24.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 29 0xf11ff0ef#32 0x1fff10#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 l (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS30 psI30 (CodeAt.sub codeAt_ps 30 2 (by decide)) u1 hpc1 trivial
  set v := psS30.res.st.toState u1 (psS30.res.pc.eval u1 + (pcP 30 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP30 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM30 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := l) (by omega) hlen hok hval
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2, hval'⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS30.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS30.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 24 → CtrInvP s0 p l u →
      ∃ v, Steps signImage u (316 * (l + 1)) (430 * (l + 1)) v ∧ v.pc = pcP 32 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, ⟨ls, hl1, hl2, hl3, hl4⟩, hwz, hfr⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 0 (by norm_num) u
      hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, ⟨ls, hl1, hl2, hl3, by rw [hl4]; rfl⟩, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_ctr_iter s0 hsp p hp hctrs ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

theorem ps_q2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 23)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1265 1721 v ∧ v.pc = pcP 32 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS23 psI23 (CodeAt.sub codeAt_ps 23 1 (by decide)) u hpc trivial
  set u0 := psS23.res.st.toState u (psS23.res.pc.eval u + (pcP 23 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP23 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM23 u _
  have hu0pc : u0.pc = pcP 24 := by simp only [hu0, SymState.toState_pc, psS23.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3, hl4⟩ := hls
  have hinv0 : CtrInvP s0 p 3 u0 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' hl3 hm0, by rw [hl4]⟩, fun k hk => by rw [hm0]; exact hwz k hk,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS23.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop s0 hsp p hp hctrs ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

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

/-! ### Phase 3: `LIMBS → WBUF` (`231` steps) -/

def LcpInvP (s0 : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (38 - k) ∧ LimbsAt u ls ∧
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
    (k : Nat) (hk : k < 38) (u : MachineState) (hpc : u.pc = pcP 36) (hinv : LcpInvP s0 ls k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 38 then pcP 42 else pcP 36) ∧ LcpInvP s0 ls (k + 1) v := by
  obtain ⟨h5, h6, h7, hla, hwb, hfr⟩ := hinv
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok k (by omega) 36 rfl rfl u hpc h5 h6
    hla hwb hfr
  have hst3 := symRun_reloc psS38 psI38 (CodeAt.sub codeAt_ps 38 4 (by decide)) u2 hpc2 trivial
  set v := psS38.res.st.toState u2 (psS38.res.pc.eval u2 + (pcP 38 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP38 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM38 u2 _
  have hk1bv : BitVec.ofNat 64 (38 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (38 - (k + 1)) := by
    rw [show 38 - k = (38 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq (hs2.trans hst3) rfl rfl, ?_, ?_, ?_, ?_, LimbsAt.of_getMem' hla2 hm3,
    fun b hb => by unfold WbufBit; rw [hm3]; exact hwb2 b hb,
    hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS38.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 38
    · rw [if_pos h0, show 38 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (38 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS38.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS38.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x5000 + 4 * k + 4 = 0x5000 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS38.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]

theorem ps_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ m k, k + m = 38 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 36 → LcpInvP s0 ls k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 42 ∧ LcpInvP s0 ls 38 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_lcp_iter s0 hsp ls hok k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 38 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (u : MachineState) (hpc : u.pc = pcP 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hval : FracCodec.ofLimbs ls = smallOf p) (hwz : WbufZero u)
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 235 235 v ∧ v.pc = pcP 45 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos 0 then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS32 psI32 (CodeAt.sub codeAt_ps 32 4 (by decide)) u hpc trivial
  set u0 := psS32.res.st.toState u (psS32.res.pc.eval u + (pcP 32 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP32 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM32 u _
  have hu0pc : u0.pc = pcP 36 := by simp only [hu0, SymState.toState_pc, psS32.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS32.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS32.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS32.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u2, hs1, hpc2, _, _, _, _, hwb2, hfr2⟩ := ps_lcp_loop s0 hsp ls hok 38 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst4 := symRun_reloc psS42 psI42 (CodeAt.sub codeAt_ps 42 3 (by decide)) u2 hpc2 trivial
  set v := psS42.res.st.toState u2 (psS42.res.pc.eval u2 + (pcP 42 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u2 v := SymState.regsPreserved psP42 u2 _
  have hm4 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM42 u2 _
  have hsmall := smallOf_lt hp
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS42.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS42.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS42.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS42.res, RegFile.get, E.eval] <;> try rfl
  · intro b hb
    unfold WbufBit; rw [hm4]
    have := hwb2 b hb; unfold WbufBit at this; rw [this, wirePos_0, hval]
    by_cases hlt : b < 1186
    · rw [if_pos (by omega), if_pos hlt, sigBit_small p hlt]
    · rw [if_neg hlt]
      by_cases h2 : b < 32 * (37 + 1)
      · rw [if_pos h2]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by decide) (by omega)))
      · rw [if_neg h2]

/-! ### Phase 4: the `181`-node raw-stream walk (`180 × 67 + 62` steps) -/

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

def PWalkInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 181 ∧
  (∀ b < 23552, WbufBit u b = (if b < wirePos i then sigBit p b else false)) ∧ PsFrame s0 u

theorem ps_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 45) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u 34 34 v ∧ v.pc = (if i = 12 then pcP 63 else pcP 53) ∧
      v.getReg .x15 = nodeLo1 (narrNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos i + 64 then sigBit p b else false)) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ hi
  have hw := wireW_ge i
  have hst0 := symRun_reloc psS45 psI45 (CodeAt.sub codeAt_ps 45 1 (by decide)) u hpc trivial
  set u0 := psS45.res.st.toState u (psS45.res.pc.eval u + (pcP 45 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP45 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM45 u _
  have hu0pc : u0.pc = pcP 46 := by simp only [hu0, SymState.toState_pc, psS45.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 46 0xed0ff0ef#32 0x1ff6d0#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS45.res, RegFile.get, E.eval, h9]) (narrNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS47 psI47 (CodeAt.sub codeAt_ps 47 3 (by decide)) u1 hpc1 trivial
  set u2 := psS47.res.st.toState u1 (psS47.res.pc.eval u1 + (pcP 47 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP47 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM47 u1 _
  have hu2pc : u2.pc = pcP 50 := by simp only [hu2, SymState.toState_pc, psS47.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 50 0xeedff0ef#32 0x1ffeec#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (narrNodeOf p i)) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS47.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, h14])
  have hst4 := symRun_reloc psS51 psI51 (CodeAt.sub codeAt_ps 51 2 (by decide)) u3 hpc3 trivial
  set v := psS51.res.st.toState u3 (psS51.res.pc.eval u3 + (pcP 51 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x5] u3 v := SymState.regsPreserved psP51 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM51 u3 _
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hwb3 := wbuf_put_step p (wirePos i) 64 (nodeLo0 (narrNodeOf p i)) hput
    (fun b hb => by unfold WbufBit; rw [hm2, hm1, hm0]; exact hwb b hb)
    (fun j hj => by rw [nodeLo0_getLsbD _ hj, sigBit_wire p hi (by omega)])
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, hfr3.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS51.res, E.eval, CmpOp.eval, hu3x9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [hr4 .x15 (by decide), hu3 .x15 (by decide), h15]
  · rw [hr4 .x9 (by decide), hu3x9]
  · rw [hr4 .x18 (by decide), hu3 .x18 (by decide), hu1x18]
  · rw [hr4 .x19 (by decide), hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · intro b hb; unfold WbufBit; rw [hm4]; exact hwb3 b hb

theorem ps_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 181)
    (hR : i ≠ 12) (u : MachineState) (hpc : u.pc = pcP 53) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p i)) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos i + 64 then sigBit p b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 29 29 v ∧ v.pc = pcP 68 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos (i + 1) then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hw1 : wirePos (i + 1) = wirePos i + 64 + wireNb i := by
    rw [wirePos_succ hi]; unfold wireW; rw [if_neg hR]; omega
  have hnb := wireNb_cases i
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hst0 := symRun_reloc psS53 psI53 (CodeAt.sub codeAt_ps 53 6 (by decide)) u hpc trivial
  set u0 := psS53.res.st.toState u (psS53.res.pc.eval u + (pcP 53 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] u u0 := SymState.regsPreserved psP53 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM53 u _
  have hu0pc : u0.pc = pcP 59 := by simp only [hu0, SymState.toState_pc, psS53.res, E.eval]; decide
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, psS53.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 59 0xec9ff0ef#32 0x1ffec8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (nodeLo1 (narrNodeOf p i)) (by omega) (by omega) (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS53.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu0x11
    (by simp only [hu0, SymState.toState_getReg, psS53.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step p (wirePos i + 64) (wireNb i) (nodeLo1 (narrNodeOf p i)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), Nat.add_assoc,
        sigBit_wire p hi (by unfold wireW; rw [if_neg hR]; omega)])
  have hst2 := symRun_reloc psS60 psI60 (CodeAt.sub codeAt_ps 60 3 (by decide)) u1 hpc1 trivial
  set v := psS60.res.st.toState u1 (psS60.res.pc.eval u1 + (pcP 60 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP60 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM60 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), ?_,
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS60.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS60.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, hr1 .x11 (by decide), hu0x11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw1]
    congr 1; omega
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw1]

theorem ps_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 63) (h15 : u.getReg .x15 = nodeLo1 (narrNodeOf p 12))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 12))
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos 12 + 64 then sigBit p b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 24 24 v ∧ v.pc = pcP 68 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (12 + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos (12 + 1) then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hw12 : wirePos 12 = 2638 := rfl
  have hw13 : wirePos (12 + 1) = wirePos 12 + 64 + 33 := rfl
  have hst0 := symRun_reloc psS63 psI63 (CodeAt.sub codeAt_ps 63 3 (by decide)) u hpc trivial
  set u0 := psS63.res.st.toState u (psS63.res.pc.eval u + (pcP 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11, .x12] u u0 := SymState.regsPreserved psP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM63 u _
  have hu0pc : u0.pc = pcP 66 := by simp only [hu0, SymState.toState_pc, psS63.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 66 0xeadff0ef#32 0x1ffeac#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos 12 + 64) 33 (nodeLo1 (narrNodeOf p 12)) (by omega) (by norm_num) (by norm_num)
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step p (wirePos 12 + 64) 33 (nodeLo1 (narrNodeOf p 12)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), Nat.add_assoc,
        sigBit_wire p (by norm_num) (by unfold wireW; rw [if_pos rfl]; omega)])
  have hst2 := symRun_reloc psS67 psI67 (CodeAt.sub codeAt_ps 67 1 (by decide)) u1 hpc1 trivial
  set v := psS67.res.st.toState u1 (psS67.res.pc.eval u1 + (pcP 67 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP67 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM67 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), ?_,
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS67.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS67.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, show (97#64 : Word) = BitVec.ofNat 64 97 from rfl,
      bv_ofNat_add, show wirePos 12 + 97 = wirePos (12 + 1) from rfl]
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw13]

def pwcost (i : Nat) : Nat := if i = 12 then 60 else 65

theorem ps_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 45) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 181 then pcP 45 else pcP 70) ∧
      PWalkInv s0 p (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hwb, hfr1⟩ := ps_walk_pre s0 hsp p hnarr i hi u hpc hinv
  have hmid : ∃ u2 k, Steps signImage u1 k k u2 ∧ k + 36 = pwcost i ∧ u2.pc = pcP 68 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      u2.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit u2 b = (if b < wirePos (i + 1) then sigBit p b else false)) ∧ PsFrame s0 u2 := by
    by_cases hR : i = 12
    · subst hR
      rw [if_pos rfl] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hwb2, hfr2⟩ := ps_walk_r s0 hsp p u1 hpc1 h15 h18 hwb hfr1
      exact ⟨u2, 24, hs2, by simp [pwcost], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hwb2, hfr2⟩
    · rw [if_neg hR] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hwb2, hfr2⟩ := ps_walk_lo s0 hsp p i hi hR u1 hpc1 h9 h15 h18 hwb hfr1
      exact ⟨u2, 29, hs2, by simp [pwcost, hR], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hwb2, hfr2⟩
  obtain ⟨u2, k, hs2, hk, hpc2, h9', h18', h19', hwb2, hfr2⟩ := hmid
  have hst3 := symRun_reloc psS68 psI68 (CodeAt.sub codeAt_ps 68 2 (by decide)) u2 hpc2 trivial
  set v := psS68.res.st.toState u2 (psS68.res.pc.eval u2 + (pcP 68 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved psP68 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM68 u2 _
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) (by rw [← hk]; show 34 + k + 2 = k + 36; omega)
    (by rw [← hk]; show 34 + k + 2 = k + 36; omega), ?_, ?_, ?_, ?_,
    ?_, hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS68.res, E.eval, CmpOp.eval, BinOp.eval, h9', h19']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 181
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS68.res, RegFile.get, E.eval, BinOp.eval, h9']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr3 .x18 (by decide), h18']
  · rw [hr3 .x19 (by decide), h19']
  · intro b hb; unfold WbufBit; rw [hm3]; exact hwb2 b hb

def pwsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => pwcost k + pwsum (k + 1) m

theorem ps_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p) :
    ∀ m i, i + m = 181 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 45 → PWalkInv s0 p i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 70 ∧ PWalkInv s0 p 181 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem pwsum_walk : pwsum 0 181 = 11760 := by decide +kernel

theorem ps_q4 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrSigAt s0 p)
    (u : MachineState) (hpc : u.pc = pcP 45) (hinv : PWalkInv s0 p 0 u) :
    ∃ v, Steps signImage u 11760 11760 v ∧ v.pc = pcP 70 ∧ (∀ b < 23552, WbufBit v b = sigBit p b) ∧
      PsFrame s0 v := by
  obtain ⟨v, hs, hpc1, ⟨_, _, _, hwb, hfr⟩⟩ := ps_walk_loop s0 hsp p hnarr 181 0 rfl (by norm_num) u hpc hinv
  rw [pwsum_walk] at hs
  refine ⟨v, hs, hpc1, fun b hb => ?_, hfr⟩
  rw [hwb b hb, wirePos_181]
  split_ifs with h
  · rfl
  · exact (sigBit_pad p (by omega)).symm

/-! ### Phase 5: `WBUF → SIG` (`4 + 2,899 × 6` steps), epilogue -/

def CpInv (s0 base : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + k) ∧ u.getReg .x6 = BitVec.ofNat 64 (80 + k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (2899 - k) ∧
  (∀ j < k, u.getByte (BitVec.ofNat 64 (80 + j)) = base.getByte (BitVec.ofNat 64 (0x5000 + j))) ∧
  (∀ a : Word, (a.toNat < 80 ∨ 2984 ≤ a.toNat) → u.getMem a = base.getMem a) ∧ PsFrame s0 u

theorem trunc8_zext8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num)), Nat.mod_eq_of_lt b.isLt]

theorem sig_byte_ne {i j : Nat} (hi : i < 2899) (hj : j < 2899) (h : i ≠ j) :
    (BitVec.ofNat 64 (80 + i) : Word) ≠ BitVec.ofNat 64 (80 + j) := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega

theorem ps_cp_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 2899)
    (u : MachineState) (hpc : u.pc = pcP 74) (hinv : CpInv s0 base k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 2899 then pcP 80 else pcP 74) ∧ CpInv s0 base (k + 1) v := by
  obtain ⟨h5, h6, h7, hb, hfar, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x5000 + k)).toNat = 0x5000 + k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (80 + k)).toNat = 80 + k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lbu codeAt_ps 74 0x0002ce03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hsrc : u.getByte (BitVec.ofNat 64 (0x5000 + k)) = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hA]; omega))]
  have hse : u1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (80 + k) := by
    rw [hr1 .x6 (by decide), h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb codeAt_ps 75 0x01c30023#32 (rs1 := .x6) (rs2 := .x28) (off := 0#12)
    rfl rfl u1 hpc1 (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hB]; unfold MEMORY_BYTES; omega) (by omega))
  have hval : (u1.getReg .x28).truncate 8 = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    rw [hx28, trunc8_zext8, h5, hsrc]
  have hst3 := symRun_reloc psS76 psI76 (CodeAt.sub codeAt_ps 76 4 (by decide)) u2 hpc2 trivial
  set v := psS76.res.st.toState u2 (psS76.res.pc.eval u2 + (pcP 76 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP76 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM76 u2 _
  have hk1bv : BitVec.ofNat 64 (2899 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2899 - (k + 1)) := by
    rw [show 2899 - k = (2899 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hmem : ∀ a, v.getMem a = (u.setByte (BitVec.ofNat 64 (80 + k)) (base.getByte (BitVec.ofNat 64 (0x5000 + k)))).getMem a := by
    intro a; rw [hm3, hm2, hse, hval, setByte_congr hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS76.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 2899
    · rw [if_pos h0, show 2899 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (2899 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS76.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS76.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS76.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro j hj
    rw [getByte_congr hmem]
    by_cases hjk : j = k
    · subst hjk; rw [getByte_setByte_eq]
    · rw [getByte_setByte_ne _ _ _ _ (sig_byte_ne (by omega) (by omega) hjk)]; exact hb j (by omega)
  · intro a ha
    rw [hmem, setByte_frame _ _ _ (lo := 80) (hi := 2984) (by rw [hB]; omega) (by rw [hB]; omega) (by norm_num)
      (by norm_num) a ha]
    exact hfar a ha
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hse]; exact setByte_frame _ _ _ (lo := 80) (hi := 2984) (by rw [hB]; omega) (by rw [hB]; omega)
        (by norm_num) (by norm_num) a (by have := ha (80, 2984) (by simp [psRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem ps_cp_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 2899 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 74 → CpInv s0 base k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 80 ∧ CpInv s0 base 2899 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_cp_iter s0 base hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 2899 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem spP_add16 (s0 : MachineState) : spP s0 + 16#64 = s0.getReg .x2 := by
  unfold spP; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `pack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def packSigClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

theorem ps_q5 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 70) (hwb : ∀ b < 23552, WbufBit u b = sigBit p b) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17401 17401 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS70 psI70 (CodeAt.sub codeAt_ps 70 4 (by decide)) u hpc trivial
  set u0 := psS70.res.st.toState u (psS70.res.pc.eval u + (pcP 70 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP70 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM70 u _
  have hu0pc : u0.pc = pcP 74 := by simp only [hu0, SymState.toState_pc, psS70.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS70.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS70.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS70.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2899 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS80.res.obligs u1 := by
    simp only [Result.obligs, psS80.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS80 psI80 (CodeAt.sub codeAt_ps 80 2 (by decide)) u1 hpc1 hobl
  set w := psS80.res.st.toState u1 (psS80.res.pc.eval u1 + (pcP 80 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 82 := by simp only [hw, SymState.toState_pc, psS80.res, E.eval]; decide
  have hr2 : RegsPreserved [.x1, .x2] u1 w := SymState.regsPreserved psP80 u1 _
  have hm2 : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil psM80 u1 _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS80.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, psS80.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr1.sp, spP_add16]
  have hret := Steps.of_ret codeAt_ps 82 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' : i < 23192 := by unfold S_BYTES at hi; omega
    rw [readBuffer_getLsbD _ 80 S_BYTES i hi, getLsbD_encodeSig p i hi]
    unfold MachineState.getByte; rw [MachineState.getMem_setPC, hm2]
    have := hb1 (i / 8) (by omega); unfold MachineState.getByte at this; rw [this]
    have hbit := wbuf_getByte_bit u (k := i / 8) (r := i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
    unfold MachineState.getByte at hbit
    rw [hbit, show 8 * (i / 8) + i % 8 = i by omega, hwb i (by omega)]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases e1 : r = .x1
    · subst e1; exact hw1
    · by_cases e2 : r = .x2
      · subst e2; exact hw2
      · rw [hr2 r (by simp [e1, e2])]
        apply hfr1.regs r
        show r ∉ Reg.x1 :: Reg.x2 :: packSigClob
        simp only [List.mem_cons, not_or]; exact ⟨e1, e2, hr⟩
  · intro a ha; rw [MachineState.getMem_setPC, hm2]; exact hfr1.mem a ha

/-! ### `pack_sig` ↔ `encodeSig` -/

def PS_STEPS : Nat := 90968
def PS_CYCLES : Nat := 112484

/-- **`pack_sig` spec** (sign image, called with `ra` and an `SpOK` stack): with the `181` wire nodes of an
    encodable `p` in `NARR`, its counters at `CTRS[1..4]` and `HT_PARAMS` initialised, `pack_sig` returns to `ra`
    with `readBuffer t 80 2899 = encodeSig p` (the bytes `Submission.run .sign` outputs), in exactly `93,845` steps /
    `115,361` cycles. Only `psMem sp` (`SIG` dwords `[80, 2984)`, `[LIMBS, WBUF_END)`, its `16`-byte stack slot)
    and `packSigClob` change. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t := by
  obtain ⟨t0, hs0, hpc0, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide) hsp hz
  obtain ⟨t1, hs1, hpc1, hls1, hwz1, hfr1⟩ := ps_q1 s hsp p hp hnarr t0 hpc0 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr2⟩ := ps_q2 s hsp p hp hctrs ht t1 hpc1 hls1 hwz1 hfr1
  obtain ⟨t3, hs3, hpc3, h9, h18, h19, hwb3, hfr3⟩ := ps_q3 s hsp p hp t2 hpc2 ls hlen hok hla hval hwz hfr2
  obtain ⟨t4, hs4, hpc4, hwb4, hfr4⟩ := ps_q4 s hsp p hnarr t3 hpc3 ⟨h9, h18, h19, hwb3, hfr3⟩
  obtain ⟨t, hs5, hpc5, hbuf, hregs, hmem⟩ := ps_q5 s hsp p t4 hpc4 hwb4 hfr4
  exact ⟨t, Steps.of_eq ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4 |>.trans hs5) rfl rfl, hpc5, hbuf,
    hregs, hmem⟩

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
