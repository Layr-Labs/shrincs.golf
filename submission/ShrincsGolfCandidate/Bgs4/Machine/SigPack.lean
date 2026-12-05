import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,892 B` `pack_sig` ↔ `Scheme.encodeSig` (`SigPack.lean`)

`packSig_spec`: sign's `pack_sig` (`90` insns at `SG_PC_pack_sig`) zeroes `[LIMBS, WBUF_END)` and then walks the
`181` wire nodes downward (`180 .. 0`). One `read_sig_node` per node feeds both the Horner step (`muladd_limbs` by
`141` / `67` on the `176` non-carried hi digits; `R` = node `12` and the carried `auth[l][0]` nodes `144, 153, 162,
172` skip it) and the raw-stream `put_bits` pair (`lo1`, then `lo0`), filling `WBUF` from `wirePos 181 = 23136`
down to `1184`. It then Horner-encodes the `4` carried `sq` digits (`HT_PARAMS[l] + 104/112/120`, radix `46 / 46 /
65 / 65`) and the `4` counters (`HT_PARAMS[l] + 64`), copies limbs `36 .. 0` into `WBUF` bits `[0, 1184)` and
`362` dwords `WBUF → SIG`. Result: `readBuffer t 80 2892 = encodeSig p` in exactly `67,957` steps / `88,945`
cycles. `packSig_run` needs only in-range counters for its control flow and carries every value fact under
`Encodable p →`, so it also gives the halting run used by `SignPackGen`.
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
  0x00008993#32, 0x00004937#32, 0x6e090913#32, 0x00006337#32, 0xa6030313#32,
  0x12093023#32, 0x00890913#32, 0xfe691ce3#32, 0x0b400493#32, 0x00048513#32,
  0xf84ff0ef#32, 0x02c00e93#32, 0x0ac00293#32, 0x04548e63#32, 0x0a200293#32,
  0x04548a63#32, 0x02d00e93#32, 0x09900293#32, 0x04548463#32, 0x09000293#32,
  0x04548063#32, 0x01e00e93#32, 0x00c00293#32, 0x02548a63#32, 0x08d4b293#32,
  0x00d4b313#32, 0x03928e93#32, 0x406e8eb3#32, 0x01d7d5b3#32, 0x41d00e33#32,
  0x01c81e33#32, 0x01c5e5b3#32, 0x40600333#32, 0x04a37313#32, 0x04330513#32,
  0xf05ff0ef#32, 0x41d90533#32, 0x000e8593#32, 0x00078613#32, 0xf1dff0ef#32,
  0xfc050913#32, 0x00090513#32, 0x04000593#32, 0x00070613#32, 0xf09ff0ef#32,
  0xfff48493#32, 0xf604d6e3#32, 0x000034b7#32, 0xd8048493#32, 0x0684b503#32,
  0x0704be03#32, 0x0784be83#32, 0xedcff0ef#32, 0x01d7d5b3#32, 0x03c5d5b3#32,
  0x02e00513#32, 0x1004f293#32, 0x00028463#32, 0x04100513#32, 0xea5ff0ef#32,
  0xf8048493#32, 0x4004f293#32, 0xfc0296e3#32, 0x20048493#32, 0x00300e93#32,
  0x0404b503#32, 0x26be8293#32, 0x00329293#32, 0x0002b583#32, 0xe7dff0ef#32,
  0xf8048493#32, 0xfffe8e93#32, 0xfe0ed2e3#32, 0x000053b7#32, 0x09038313#32,
  0x80036e03#32, 0x01c32023#32, 0xff830313#32, 0x80033e03#32, 0x01c33023#32,
  0xfe731ae3#32, 0x05000293#32, 0x70090393#32, 0x00033e03#32, 0x01c2b023#32,
  0x00830313#32, 0x00828293#32, 0xfe7298e3#32, 0x00098093#32, 0x00008067#32]

def psB0 : List (BitVec 32) := (psLit.drop 0).take 5
shrincs_block psS0 := symRun {} psB0 0x1000#64 9
theorem psI0 : allPcIndep psB0 = true := rfl
theorem psP0 : regFilePreserved [.x6, .x18, .x19] psS0.res.st.regs = true := rfl
theorem psM0 : psS0.res.st.mem = [] := rfl
def psB5 : List (BitVec 32) := (psLit.drop 5).take 3
shrincs_block psS5 := symRun {} psB5 0x1000#64 7
theorem psI5 : allPcIndep psB5 = true := rfl
theorem psP5 : regFilePreserved [.x18] psS5.res.st.regs = true := rfl
def psB8 : List (BitVec 32) := (psLit.drop 8).take 1
shrincs_block psS8 := symRun {} psB8 0x1000#64 5
theorem psI8 : allPcIndep psB8 = true := rfl
theorem psP8 : regFilePreserved [.x9] psS8.res.st.regs = true := rfl
theorem psM8 : psS8.res.st.mem = [] := rfl
def psB9 : List (BitVec 32) := (psLit.drop 9).take 1
shrincs_block psS9 := symRun {} psB9 0x1000#64 5
theorem psI9 : allPcIndep psB9 = true := rfl
theorem psP9 : regFilePreserved [.x10] psS9.res.st.regs = true := rfl
theorem psM9 : psS9.res.st.mem = [] := rfl
def psB11 : List (BitVec 32) := (psLit.drop 11).take 3
shrincs_block psS11 := symRun {} psB11 0x1000#64 7
theorem psI11 : allPcIndep psB11 = true := rfl
theorem psP11 : regFilePreserved [.x5, .x29] psS11.res.st.regs = true := rfl
theorem psM11 : psS11.res.st.mem = [] := rfl
def psB14 : List (BitVec 32) := (psLit.drop 14).take 2
shrincs_block psS14 := symRun {} psB14 0x1000#64 6
theorem psI14 : allPcIndep psB14 = true := rfl
theorem psP14 : regFilePreserved [.x5] psS14.res.st.regs = true := rfl
theorem psM14 : psS14.res.st.mem = [] := rfl
def psB16 : List (BitVec 32) := (psLit.drop 16).take 3
shrincs_block psS16 := symRun {} psB16 0x1000#64 7
theorem psI16 : allPcIndep psB16 = true := rfl
theorem psP16 : regFilePreserved [.x5, .x29] psS16.res.st.regs = true := rfl
theorem psM16 : psS16.res.st.mem = [] := rfl
def psB19 : List (BitVec 32) := (psLit.drop 19).take 2
shrincs_block psS19 := symRun {} psB19 0x1000#64 6
theorem psI19 : allPcIndep psB19 = true := rfl
theorem psP19 : regFilePreserved [.x5] psS19.res.st.regs = true := rfl
theorem psM19 : psS19.res.st.mem = [] := rfl
def psB21 : List (BitVec 32) := (psLit.drop 21).take 3
shrincs_block psS21 := symRun {} psB21 0x1000#64 7
theorem psI21 : allPcIndep psB21 = true := rfl
theorem psP21 : regFilePreserved [.x5, .x29] psS21.res.st.regs = true := rfl
theorem psM21 : psS21.res.st.mem = [] := rfl
def psB24 : List (BitVec 32) := (psLit.drop 24).take 11
shrincs_block psS24 := symRun {} psB24 0x1000#64 15
theorem psI24 : allPcIndep psB24 = true := rfl
theorem psP24 : regFilePreserved [.x5, .x6, .x10, .x11, .x28, .x29] psS24.res.st.regs = true := rfl
theorem psM24 : psS24.res.st.mem = [] := rfl
def psB36 : List (BitVec 32) := (psLit.drop 36).take 3
shrincs_block psS36 := symRun {} psB36 0x1000#64 7
theorem psI36 : allPcIndep psB36 = true := rfl
theorem psP36 : regFilePreserved [.x10, .x11, .x12] psS36.res.st.regs = true := rfl
theorem psM36 : psS36.res.st.mem = [] := rfl
def psB40 : List (BitVec 32) := (psLit.drop 40).take 4
shrincs_block psS40 := symRun {} psB40 0x1000#64 8
theorem psI40 : allPcIndep psB40 = true := rfl
theorem psP40 : regFilePreserved [.x10, .x11, .x12, .x18] psS40.res.st.regs = true := rfl
theorem psM40 : psS40.res.st.mem = [] := rfl
def psB45 : List (BitVec 32) := (psLit.drop 45).take 2
shrincs_block psS45 := symRun {} psB45 0x1000#64 6
theorem psI45 : allPcIndep psB45 = true := rfl
theorem psP45 : regFilePreserved [.x9] psS45.res.st.regs = true := rfl
theorem psM45 : psS45.res.st.mem = [] := rfl
def psB47 : List (BitVec 32) := (psLit.drop 47).take 2
shrincs_block psS47 := symRun {} psB47 0x1000#64 6
theorem psI47 : allPcIndep psB47 = true := rfl
theorem psP47 : regFilePreserved [.x9] psS47.res.st.regs = true := rfl
theorem psM47 : psS47.res.st.mem = [] := rfl
def psB49 : List (BitVec 32) := (psLit.drop 49).take 3
shrincs_block psS49 := symRun {} psB49 0x1000#64 7
theorem psI49 : allPcIndep psB49 = true := rfl
theorem psP49 : regFilePreserved [.x10, .x28, .x29] psS49.res.st.regs = true := rfl
theorem psM49 : psS49.res.st.mem = [] := rfl
def psB53 : List (BitVec 32) := (psLit.drop 53).take 5
shrincs_block psS53 := symRun {} psB53 0x1000#64 9
theorem psI53 : allPcIndep psB53 = true := rfl
theorem psP53 : regFilePreserved [.x5, .x10, .x11] psS53.res.st.regs = true := rfl
theorem psM53 : psS53.res.st.mem = [] := rfl
def psB58 : List (BitVec 32) := (psLit.drop 58).take 1
shrincs_block psS58 := symRun {} psB58 0x1000#64 5
theorem psI58 : allPcIndep psB58 = true := rfl
theorem psP58 : regFilePreserved [.x10] psS58.res.st.regs = true := rfl
theorem psM58 : psS58.res.st.mem = [] := rfl
def psB60 : List (BitVec 32) := (psLit.drop 60).take 3
shrincs_block psS60 := symRun {} psB60 0x1000#64 7
theorem psI60 : allPcIndep psB60 = true := rfl
theorem psP60 : regFilePreserved [.x5, .x9] psS60.res.st.regs = true := rfl
theorem psM60 : psS60.res.st.mem = [] := rfl
def psB63 : List (BitVec 32) := (psLit.drop 63).take 2
shrincs_block psS63 := symRun {} psB63 0x1000#64 6
theorem psI63 : allPcIndep psB63 = true := rfl
theorem psP63 : regFilePreserved [.x9, .x29] psS63.res.st.regs = true := rfl
theorem psM63 : psS63.res.st.mem = [] := rfl
def psB65 : List (BitVec 32) := (psLit.drop 65).take 4
shrincs_block psS65 := symRun {} psB65 0x1000#64 8
theorem psI65 : allPcIndep psB65 = true := rfl
theorem psP65 : regFilePreserved [.x5, .x10, .x11] psS65.res.st.regs = true := rfl
theorem psM65 : psS65.res.st.mem = [] := rfl
def psB70 : List (BitVec 32) := (psLit.drop 70).take 3
shrincs_block psS70 := symRun {} psB70 0x1000#64 7
theorem psI70 : allPcIndep psB70 = true := rfl
theorem psP70 : regFilePreserved [.x9, .x29] psS70.res.st.regs = true := rfl
theorem psM70 : psS70.res.st.mem = [] := rfl
def psB73 : List (BitVec 32) := (psLit.drop 73).take 2
shrincs_block psS73 := symRun {} psB73 0x1000#64 6
theorem psI73 : allPcIndep psB73 = true := rfl
theorem psP73 : regFilePreserved [.x6, .x7] psS73.res.st.regs = true := rfl
theorem psM73 : psS73.res.st.mem = [] := rfl
def psB77 : List (BitVec 32) := (psLit.drop 77).take 4
shrincs_block psS77 := symRun {} psB77 0x1000#64 8
theorem psI77 : allPcIndep psB77 = true := rfl
theorem psP77 : regFilePreserved [.x6, .x28] psS77.res.st.regs = true := rfl
def psB81 : List (BitVec 32) := (psLit.drop 81).take 2
shrincs_block psS81 := symRun {} psB81 0x1000#64 6
theorem psI81 : allPcIndep psB81 = true := rfl
theorem psP81 : regFilePreserved [.x5, .x7] psS81.res.st.regs = true := rfl
theorem psM81 : psS81.res.st.mem = [] := rfl
def psB83 : List (BitVec 32) := (psLit.drop 83).take 5
shrincs_block psS83 := symRun {} psB83 0x1000#64 9
theorem psI83 : allPcIndep psB83 = true := rfl
theorem psP83 : regFilePreserved [.x5, .x6, .x28] psS83.res.st.regs = true := rfl
def psB88 : List (BitVec 32) := (psLit.drop 88).take 1
shrincs_block psS88 := symRun {} psB88 0x1000#64 5
theorem psI88 : allPcIndep psB88 = true := rfl
theorem psP88 : regFilePreserved [.x1] psS88.res.st.regs = true := rfl
theorem psM88 : psS88.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem psCode_eq : packSigCode = psLit := rfl

abbrev PS : Word := AutoLayout.SG_PC_pack_sig
abbrev pcP (k : Nat) : Word := PS + BitVec.ofNat 64 (4 * k)

theorem codeAt_ps : CodeAt signImage PS psLit := psCode_eq ▸ codeAt_packSig_sign

theorem pcP_toNat {k : Nat} (hk : k < 1000) : (pcP k).toNat = 0x22f8 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (PS : Word).toNat = 0x22f8 from rfl]; omega

theorem pcP_even {k : Nat} (hk : k < 1000) : pcP k &&& ~~~1#64 = pcP k :=
  and_not1_of_even (by rw [pcP_toNat hk]; omega)

/-! ### Small arithmetic helpers -/

theorem bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem bv_m2048 {a : Nat} (h : 2048 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xfffffffffffff800#64 = BitVec.ofNat 64 (a - 2048) :=
  bv_ofNat_add_neg_nat (a := a) (k := 2048) h ha

theorem bv_m128 {a : Nat} (h : 128 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xffffffffffffff80#64 = BitVec.ofNat 64 (a - 128) :=
  bv_ofNat_add_neg_nat (a := a) (k := 128) h ha

theorem bv_m64 {a : Nat} (h : 64 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (a - 64) :=
  bv_ofNat_add_neg_nat (a := a) (k := 64) h ha

theorem bv_m8 {a : Nat} (h : 8 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (a - 8) :=
  bv_ofNat_add_neg_nat (a := a) (k := 8) h ha

theorem bv_add8 (a : Nat) : BitVec.ofNat 64 a + 8#64 = BitVec.ofNat 64 (a + 8) := bv_ofNat_add a 8

/-- `HT_PARAMS[l]` base address. -/
theorem hp_toNat (l : Nat) (hl : l < 4) (k : Nat) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  have hb : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)).toNat = 0x2c00 + 128 * l := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_HT_PARAMS]; omega
  rw [BitVec.toNat_add, hb, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem hp_valid (l : Nat) (hl : l < 4) (k : Nat) (hk : k < 128) (h8 : k % 8 = 0) :
    accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) 8 = true :=
  accessValid_of_nat _ 8 (by rw [hp_toNat l hl k hk]; unfold MEMORY_BYTES; omega) (by rw [hp_toNat l hl k hk]; omega)

theorem hp_dec {l : Nat} (hl : 1 ≤ l) (hl4 : l < 4) :
    ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 0xffffffffffffff80#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * (l - 1)) := by
  rw [BitVec.add_assoc, bv_m128 (by omega) (by omega), show 128 * l - 128 = 128 * (l - 1) by omega]

/-! ### Frame invariant -/

/-- Registers `pack_sig` may change inside its body (`ra` is restored from `s3` on return; `sp` is untouched). -/
def psClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

/-- Memory `pack_sig` writes: `SIG` dwords `[80, 2984)` and `[LIMBS, WBUF_END)`. -/
def psRegions : List (Nat × Nat) := [(80, 2984), (0x4800, 0x5b80)]

/-- The spec's memory frame (kept from the stack-frame version; no stack slot is written). -/
def psMem (sp : Word) : List (Nat × Nat) := psRegions ++ [(sp.toNat - 16, sp.toNat)]

structure PsFrame (s0 u : MachineState) : Prop where
  ra : u.getReg .x19 = s0.getReg .x1
  regs : RegsPreserved psClob s0 u
  mem : MemEqOutside psRegions s0 u

theorem PsFrame.step {s0 u v : MachineState} (h : PsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ psClob) (hx19 : Reg.x19 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    PsFrame s0 v where
  ra := (hr .x19 hx19).trans h.ra
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a ha).trans (h.mem a ha)

/-- Dwords in `[2984, 0x4800)` (`CTRS`, `HT_PARAMS`, `NARR`) and below `80` are never written. -/
theorem PsFrame.keep {s0 u : MachineState} (h : PsFrame s0 u) {a : Word}
    (ha : (2984 ≤ a.toNat ∧ a.toNat < 0x4800) ∨ a.toNat < 80) : u.getMem a = s0.getMem a :=
  h.mem a (by
    intro rng hr; simp only [psRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> omega)

theorem PsFrame.narr {s0 u : MachineState} (h : PsFrame s0 u) {i : Nat} {nd : Node}
    (hi : i < N_NARR) (hn : NarrAt s0 i nd) : NarrAt u i nd := by
  obtain ⟨e0, e8, e16⟩ := hn
  exact ⟨by rw [h.keep (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e0],
    by rw [h.keep (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e8],
    by rw [h.keep (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e16]⟩

theorem PsFrame.htParams {s0 u : MachineState} (h : PsFrame s0 u) (ht : HtParamsTableAt s0) :
    HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.keep (Or.inl ⟨by omega, by omega⟩))

theorem psRegions_hi {a : Word} (ha : ∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    a.toNat < 0x4800 ∨ 0x5b80 ≤ a.toNat := by
  have := ha (0x4800, 0x5b80) (by simp [psRegions]); simpa using this

theorem psRegions_lo {a : Word} (ha : ∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    a.toNat < 80 ∨ 2984 ≤ a.toNat := by
  have := ha (80, 2984) (by simp [psRegions]); simpa using this

/-- `LimbsAt` only reads below `WBUF`. -/
theorem LimbsAt.of_low {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, a.toNat < 0x5000 → v.getMem a = u.getMem a) : LimbsAt v ls := by
  intro i hi
  unfold N_LIMBS at hi
  unfold MachineState.getWord32
  rw [hm _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  exact h i (by unfold N_LIMBS; omega)

/-! ### Call helpers -/

theorem ps_call_rsn (s0 : MachineState) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 90)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcP (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem ps_call_muladd (s0 : MachineState) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 90)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 270 384 v ∧ v.pc = pcP (idx + 1) ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, _, hr1, hm1⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v0 hpc0 D c hD hc ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
    (by rw [hr0 .x11 (by decide), ha1])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], hl1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step (c := mulAddLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := psRegions_hi ha; omega))

theorem ps_call_putbits (s0 : MachineState) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 90)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 19 19 t ∧ t.pc = pcP (idx + 1) ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      RegsPreserved (.x1 :: putBitsClob) u t ∧ (∀ a : Word, a.toNat < 0x5000 → t.getMem a = u.getMem a) ∧
      PsFrame s0 t := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨t, hs1, hpc1, hbits, hm1, hr1⟩ := putBits_spec codeAt_putBits_sign v0 hpc0 pos n v (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x12 (by decide), ha2])
  refine ⟨t, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], ?_,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a (Or.inl (by omega))).trans (hm0 a), ?_⟩
  · intro b hb; rw [hbits b hb]; unfold WbufBit; rw [hm0]
  · exact hfr0.step (c := putBitsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := psRegions_hi ha; omega))

/-- `lwu rd, off(rs)` with a non-zero offset. -/
theorem step_lwu_off {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rd rs : Reg} {off : BitVec 12} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LWU rd rs off))) (hrd : rd ≠ .x0)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (u.getReg rs + signExtend12 off) 4 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      v.getReg rd = (u.getWord32 (u.getReg rs + signExtend12 off)).zeroExtend 64 ∧
      RegsPreserved [rd] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hf : fetch image u = some (.base (.LWU rd rs off)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_lwu hf hv
  refine ⟨_, hst, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]
  · exact (setReg_regsPreserved (by simp) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

/-! ### Phase 0: prologue and zeroing `[LIMBS, WBUF_END)` (`5 + 3 × 624 + 1` steps) -/

def ZeroInv (s0 : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x18 = BitVec.ofNat 64 (0x46e0 + 8 * k) ∧ u.getReg .x6 = 0x5a60#64 ∧
  (∀ j < k, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s0 u

theorem ps_zero_iter (s0 : MachineState) (k : Nat) (hk : k < 624) (u : MachineState)
    (hpc : u.pc = pcP 5) (hinv : ZeroInv s0 k u) :
    ∃ v, Steps signImage u 3 3 v ∧ v.pc = (if k + 1 = 624 then pcP 8 else pcP 5) ∧ ZeroInv s0 (k + 1) v := by
  obtain ⟨h18, h6, hz, hfr⟩ := hinv
  have hA : BitVec.ofNat 64 (0x46e0 + 8 * k) + 288#64 = BitVec.ofNat 64 (0x4800 + 8 * k) := by
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, bv_ofNat_add]; congr 1; omega
  have hAn : (BitVec.ofNat 64 (0x4800 + 8 * k)).toNat = 0x4800 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hobl : psS5.res.obligs u := by
    simp only [Result.obligs, psS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18, hA]
    exact accessValid_of_nat _ 8 (by rw [hAn]; unfold MEMORY_BYTES; omega) (by rw [hAn]; omega)
  have hst := symRun_reloc psS5 psI5 (CodeAt.sub codeAt_ps 5 3 (by decide)) u hpc hobl
  set v := psS5.res.st.toState u (psS5.res.pc.eval u + (pcP 5 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x18] u v := SymState.regsPreserved psP5 u _
  have hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (0x4800 + 8 * k) then 0#64 else u.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, psS5.res, memEval, Addr.eval, E.eval, h18, hA]
  have hx18 : v.getReg .x18 = BitVec.ofNat 64 (0x46e0 + 8 * (k + 1)) := by
    simp only [hv, SymState.toState_getReg, psS5.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [bv_add8]; congr 1 <;> omega
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ⟨hx18, by rw [hr .x6 (by decide), h6], ?_, ?_⟩⟩
  · simp only [hv, SymState.toState_pc, psS5.res, E.eval, CmpOp.eval, BinOp.eval, h18, h6, bv_add8]
    by_cases h0 : k + 1 = 624
    · rw [if_pos h0, show 0x46e0 + 8 * k + 8 = 0x5a60 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (0x46e0 + 8 * k + 8) ≠ 0x5a60#64 :=
        bv_ofNat_ne (b := 0x5a60) (by omega) (by norm_num) (by omega)
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · intro j hj
    rw [hm]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]
    · rw [if_neg (bv_ofNat_ne (by omega) (by omega) (by omega))]
      exact hz j (by omega)
  · exact hfr.step (c := [.x18]) (by decide) (by decide) hr (fun a ha => by
      rw [hm, if_neg]; intro he; rw [he] at ha
      have := psRegions_hi ha; rw [hAn] at this; omega)

theorem ps_zero_loop (s0 : MachineState) :
    ∀ m k, k + m = 624 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 5 → ZeroInv s0 k u →
      ∃ v, Steps signImage u (3 * m) (3 * m) v ∧ v.pc = pcP 8 ∧ ZeroInv s0 624 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_zero_iter s0 k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 624 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q0 (s : MachineState) (hpc : s.pc = pcP 0) :
    ∃ t, Steps signImage s 1878 1878 t ∧ t.pc = pcP 9 ∧ t.getReg .x9 = BitVec.ofNat 64 180 ∧
      t.getReg .x18 = BitVec.ofNat 64 23136 ∧
      (∀ j < 624, t.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s t := by
  have hst0 := symRun_reloc psS0 psI0 (CodeAt.sub codeAt_ps 0 5 (by decide)) s hpc trivial
  set u0 := psS0.res.st.toState s (psS0.res.pc.eval s + (pcP 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcP 5 := by simp only [hu0, SymState.toState_pc, psS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x6, .x18, .x19] s u0 := SymState.regsPreserved psP0 s _
  have hu0m : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil psM0 s _
  have hfr0 : PsFrame s u0 := by
    refine ⟨?_, hu0r.mono (by decide), fun a _ => hu0m a⟩
    simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have hinv0 : ZeroInv s 0 u0 := by
    refine ⟨?_, ?_, fun j hj => by omega, hfr0⟩
    · simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨h18, _, hz, hfr1⟩⟩ := ps_zero_loop s 624 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc psS8 psI8 (CodeAt.sub codeAt_ps 8 1 (by decide)) u1 hpc1 trivial
  set v := psS8.res.st.toState u1 (psS8.res.pc.eval u1 + (pcP 8 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP8 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM8 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, fun j hj => by rw [hm2]; exact hz j hj,
    hfr1.step (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS8.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS8.res, RegFile.get, E.eval] <;> try rfl
  · rw [hr2 .x18 (by decide), h18]


/-! ### Value-side helpers -/

theorem sigBit_hi (p : ParsedSig) {b : Nat} (hb : 23136 ≤ b) : sigBit p b = false := by
  unfold sigBit
  simp only [show ¬ b < 1184 by omega, show ¬ b < 2636 by omega, show ¬ b < 2730 by omega,
    show ¬ b < 18346 by omega, show ¬ b < 23136 by omega, ↓reduceIte]

theorem hcount_lt {i : Nat} (hi : i < 181) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) : hcount i < 176 := by
  have h1 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h2 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h3 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h4 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  unfold hcount; split_ifs <;> omega

theorem nonCarried_merkle_inv {i : Nat} (hi1 : 141 ≤ i) (hi2 : i < 181) (hnc : narrCarryLayer i = none) :
    nonCarriedMerkleSlot (hcount i - 140) = i - 141 := by
  have hall : (List.range 40).all (fun k =>
      if merkleCarryLayer k == none then
        decide (nonCarriedMerkleSlot (hcount (141 + k) - 140) = k)
      else true) = true := by decide +kernel
  have hk := List.all_eq_true.mp hall (i - 141) (List.mem_range.mpr (by omega))
  have hmc : merkleCarryLayer (i - 141) = none := by
    unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
  rw [hmc] at hk; simp only [beq_self_eq_true, ↓reduceIte, show 141 + (i - 141) = i by omega] at hk
  exact of_decide_eq_true hk

theorem wireNb_nonCarried {i : Nat} (hi : i < 181) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) :
    wireNb i = 57 ∨ wireNb i = 58 := by
  by_cases h12 : i < 12
  · left; unfold wireNb; rw [if_pos h12]
  · by_cases h141 : i < 141
    · right; unfold wireNb; rw [if_neg h12, if_neg hR, if_pos h141]
    · left
      have h1 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
      have h2 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
      have h3 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
      have h4 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
      unfold wireNb; rw [if_neg h12, if_neg hR, if_neg h141]
      have hmc : merkleCarryLayer (i - 141) = none := by
        unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
      unfold merkleRawBits; rw [hmc]; rfl

/-- The `SMALL` hi digit of non-carried wire node `i` (`SMALL` digit `8 + hcount i`) is `NARR[i] / 2^(64 + wireNb i)`. -/
theorem smallDigit_node (p : ParsedSig) {i : Nat} (hi : i < 181) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) :
    (smallDigits p).getD (8 + hcount i) 0 = (narrNodeOf p i).toNat / 2 ^ (64 + wireNb i) := by
  have hhc := hcount_lt hi hR hnc
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_neg (show ¬ (8 + hcount i < D_LAYERS) by unfold D_LAYERS; omega),
      dif_neg (show ¬ (8 + hcount i < 8) by omega)]
  by_cases h12 : i < 12
  · have hc : hcount i = i := by unfold hcount; split_ifs <;> omega
    rw [dif_pos (show 8 + hcount i < 20 by omega)]
    have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h12]
    have hk : 8 + hcount i - 8 = i := by omega
    simp only [hk]
    rw [e, show 64 + wireNb i = 121 by unfold wireNb; rw [if_pos h12]]
  · by_cases h141 : i < 141
    · have hc : hcount i = i - 1 := by unfold hcount; split_ifs <;> omega
      rw [dif_neg (show ¬ (8 + hcount i < 20) by omega), dif_pos (show 8 + hcount i < 148 by omega)]
      have e : narrNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
        unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
      have hk : 8 + hcount i - 20 = i - 13 := by omega
      simp only [hk]
      rw [e, show 64 + wireNb i = 122 by unfold wireNb; rw [if_neg h12, if_neg hR, if_pos h141]]
    · have hc_ge : 140 ≤ hcount i := by unfold hcount; split_ifs <;> omega
      rw [dif_neg (show ¬ (8 + hcount i < 20) by omega),
          dif_neg (show ¬ (8 + hcount i < 148) by omega),
          dif_pos (show 8 + hcount i < 184 by omega)]
      dsimp only
      have hslot : nonCarriedMerkleSlot (8 + hcount i - 148) = i - 141 := by
        rw [show 8 + hcount i - 148 = hcount i - 140 by omega]
        exact nonCarried_merkle_inv (by omega) hi hnc
      have hk_lt : i - 141 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
      have e : narrNodeOf p i = p.merkle ⟨i - 141, hk_lt⟩ := by
        unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos hi]
      have hnb : wireNb i = 57 := by
        have hmc : merkleCarryLayer (i - 141) = none := by
          unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
        unfold wireNb; rw [if_neg h12, if_neg hR, if_neg h141]; unfold merkleRawBits; rw [hmc]; rfl
      simp only [hslot, hk_lt, ↓reduceDIte, e, hnb]

/-- The radix of `SMALL` digit `8 + hcount i` (non-carried `i ≠ 12`): `141` for slots (`i < 13`), `67` otherwise. -/
theorem smallRadix_node {i : Nat} (hi : i < 181) (hR : i ≠ 12) (hnc : narrCarryLayer i = none) :
    smallRadices.getD (8 + hcount i) 0 = if i < 13 then 141 else 67 := by
  rw [smallRadices_getD_hi (hcount_lt hi hR hnc)]
  unfold hiRad hcount
  split_ifs <;> omega

theorem smallRadices_getD_le {d : Nat} (hd : d < 184) : smallRadices.getD d 0 ≤ 2 ^ 23 := by
  by_cases h4 : d < 4
  · rw [smallRadices_getD_lo h4]; exact htMaxCtr_le d
  · by_cases h8 : d < 8
    · rw [show d = 4 + (d - 4) by omega, smallRadices_getD_sq (by omega)]
      have : d - 4 = 0 ∨ d - 4 = 1 ∨ d - 4 = 2 ∨ d - 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    · rw [show d = 8 + (d - 8) by omega, smallRadices_getD_hi (by omega)]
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

/-- Counters in range (the only value fact the control flow needs). -/
def PsCtrsOK (p : ParsedSig) : Prop := ∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val

theorem psCtrsOK_of {p : ParsedSig} (hp : Encodable p) : PsCtrsOK p := hp.1

theorem node_div_lt (x : Node) (k : Nat) (hk : 97 ≤ k) : x.toNat / 2 ^ k < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 2 ^ 129 := x.isLt
    _ ≤ 2 ^ k * 2 ^ 32 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem smallDigits_lt32 (p : ParsedSig) (hc : PsCtrsOK p) {d : Nat} (hd : d < 184) :
    (smallDigits p).getD d 0 < 2 ^ 32 := by
  rw [smallDigits_getD p hd]
  unfold smallDigitAt
  split_ifs with h0 hsq h1 h2
  · have := hc ⟨d, h0⟩; have := htMaxCtr_le d; dsimp only at *; omega
  · dsimp only; split_ifs
    · exact node_div_lt _ (htCarryRawBits (d - 4)) (by
        have : d - 4 = 0 ∨ d - 4 = 1 ∨ d - 4 = 2 ∨ d - 4 = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> decide)
    · norm_num
  · exact node_div_lt _ 121 (by norm_num)
  · exact node_div_lt _ 122 (by norm_num)
  · dsimp only; split_ifs
    · exact node_div_lt _ 121 (by norm_num)
    · norm_num

/-- The limb vector stays well formed (length, limbs `< 2^32`) under any in-range Horner step. -/
theorem horner_step_ok (p : ParsedSig) (hc : PsCtrsOK p) {d : Nat} (hd : d < 184) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 := by
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans (smallRadices_getD_le hd) (by norm_num)
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok (smallDigits_lt32 p hc hd)
  exact ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok'⟩

/-- Limb invariant: a well-formed vector whose value (when `p` is encodable) is the encoding of the digits
    from `d` on. -/
def LimbInv (p : ParsedSig) (d : Nat) (u : MachineState) : Prop :=
  ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    (Encodable p → FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d))

theorem LimbInv.of_low {p : ParsedSig} {d : Nat} {u v : MachineState} (h : LimbInv p d u)
    (hm : ∀ a : Word, a.toNat < 0x5000 → v.getMem a = u.getMem a) : LimbInv p d v := by
  obtain ⟨ls, h1, h2, h3, h4⟩ := h; exact ⟨ls, h1, h2, LimbsAt.of_low h3 hm, h4⟩

/-- One Horner step `acc ← acc · r_d + x_d` through `muladd_limbs` (call at code index `idx`). -/
theorem ps_horner_call (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 90)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (d : Nat) (hd : d < 184)
    (hinv : LimbInv p (d + 1) u)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD d 0))
    (ha1 : u.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD d 0)) :
    ∃ v, Steps signImage u 270 384 v ∧ v.pc = pcP (idx + 1) ∧ LimbInv p d v ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hinv
  obtain ⟨v, hs, hpc1, hla1, hr, hm, hfr1⟩ := ps_call_muladd s0 idx w off hw hdec htgt hidx u hpc hfr _ _
    (le_trans (smallRadices_getD_le hd) (by norm_num)) (smallDigits_lt32 p hc hd) ls hlen hok hla ha0 ha1
  obtain ⟨hlen', hok'⟩ := horner_step_ok p hc hd hlen hok
  exact ⟨v, hs, hpc1, ⟨_, hlen', hok', hla1, fun hE => (horner_step p hE hd hlen hok (hval hE)).2.2⟩, hr, hm, hfr1⟩

theorem wireNb_bounds {i : Nat} (hi : i < 181) : 1 ≤ wireNb i ∧ wireNb i ≤ 64 := by
  have hall : (List.range 181).all (fun k => decide (1 ≤ wireNb k ∧ wireNb k ≤ 64)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

/-- Sign-side node at `NARR[i]`: it agrees with `narrNodeOf p i` on all `< wireW i` raw bits, and it is
    `narrNodeOf p i` itself unless `i` is a carried `auth[l][0]` slot. -/
theorem sign_node_raw (s0 : MachineState) (p : ParsedSig) (hnarr : NarrSigAtSign s0 p) {i : Nat} (hi : i < 181) :
    ∃ nd : Node, NarrAt s0 i nd ∧ (∀ j < wireW i, nd.getLsbD j = (narrNodeOf p i).getLsbD j) ∧
      (narrCarryLayer i = none → nd = narrNodeOf p i) := by
  have h := hnarr i (by unfold N_NARR; omega)
  unfold NarrAtSign at h
  cases hc : narrCarryLayer i with
  | none =>
    rw [hc] at h
    exact ⟨narrNodeOf p i, h, fun _ _ => rfl, fun _ => rfl⟩
  | some l =>
    rw [hc] at h
    obtain ⟨a0, ha0M, ha0S, ha0N⟩ := h
    have hw_eq : wireW i = htCarryRawBits l := by
      have hi141 : 141 ≤ i := by
        by_contra hlt; unfold narrCarryLayer at hc; rw [if_pos (by omega)] at hc; cases hc
      have hmc : merkleCarryLayer (i - 141) = some l := by
        unfold narrCarryLayer at hc; rw [if_neg (by omega)] at hc; exact hc
      have hrl : 64 ≤ htCarryRawBits l := by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by
          unfold merkleCarryLayer at hmc; split at hmc <;> (try cases hmc) <;> omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      unfold wireW wireNb
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      unfold merkleRawBits; rw [hmc]; dsimp only; omega
    refine ⟨a0, ha0N, fun j hj => ?_, fun h => by cases h⟩
    rw [← ha0S, auth0Strip_getLsbD l ha0M (by omega)]

/-- A `put_bits` of a correct field just below the filled tail extends it downward. -/
theorem wbuf_put_down (p : ParsedSig) {u v : MachineState} (pos n : Nat) (w : Word)
    (hput : ∀ b, b < 2 ^ 20 → WbufBit v b =
      (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && w.getLsbD (b - pos))))
    (hinv : ∀ b < 23552, WbufBit u b = (if pos + n ≤ b then sigBit p b else false))
    (hw : ∀ j < n, w.getLsbD j = sigBit p (pos + j)) :
    ∀ b < 23552, WbufBit v b = (if pos ≤ b then sigBit p b else false) := by
  intro b hb
  rw [hput b (by omega), hinv b hb]
  by_cases h1 : pos + n ≤ b
  · simp [h1, show pos ≤ b by omega, show ¬ b < pos + n by omega]
  · by_cases h2 : pos ≤ b
    · rw [hw (b - pos) (by omega), show pos + (b - pos) = b by omega]
      simp [h1, h2, show b < pos + n by omega]
    · simp [h1, h2]

/-! ### Phase 1: the merged hi-digit Horner / raw-stream walk over wire nodes `180 .. 0` -/

/-- Nodes whose hi digit is not Horner-encoded here: `R` (node `12`) and the carried `auth[l][0]` slots. -/
def PsSkip (i : Nat) : Prop := i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172

instance (i : Nat) : Decidable (PsSkip i) :=
  inferInstanceAs (Decidable (i = 12 ∨ i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172))

/-- Steps of the compare cascade `pcP 11 → pcP 36 / pcP 24`. -/
def ccost (i : Nat) : Nat :=
  if i = 172 then 3 else if i = 162 then 5 else if i = 153 then 8 else if i = 144 then 10 else 13

private theorem bv_beq_ofNat_eq {i c : Nat} (hi : i < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 c) = decide (i = c) := by
  by_cases h : i = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hc] at this
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

theorem ps_casc (s0 : MachineState) (i : Nat) (hi : i ≤ 180) (u : MachineState) (hpc : u.pc = pcP 11)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u (ccost i) (ccost i) v ∧ v.pc = (if PsSkip i then pcP 36 else pcP 24) ∧
      (PsSkip i → v.getReg .x29 = BitVec.ofNat 64 (wireNb i)) ∧
      RegsPreserved [.x5, .x29] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS11 psI11 (CodeAt.sub codeAt_ps 11 3 (by decide)) u hpc trivial
  set u0 := psS11.res.st.toState u (psS11.res.pc.eval u + (pcP 11 - 0x1000#64)) with hu0
  have hrB0 : RegsPreserved [.x5, .x29] u u0 := SymState.regsPreserved psP11 u _
  have hr0 : RegsPreserved [.x5, .x29] u u0 := hrB0
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM11 u _
  have h9_0 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step (c := [.x5, .x29]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have h29_0 : u0.getReg .x29 = 44#64 := by
    simp only [hu0, SymState.toState_getReg, psS11.res, RegFile.get, E.eval] <;> try rfl
  by_cases h172 : i = 172
  · subst h172
    have hpcA : u0.pc = pcP 36 := by
      simp only [hu0, SymState.toState_pc, psS11.res, E.eval, CmpOp.eval, h9]; decide
    exact ⟨u0, Steps.of_eq hst0 rfl rfl, by rw [if_pos (by decide)]; exact hpcA,
      fun _ => by rw [h29_0]; decide, hr0, hm0, hfr0⟩
  have hpc0 : u0.pc = pcP 14 := by
    simp only [hu0, SymState.toState_pc, psS11.res, E.eval, CmpOp.eval, h9,
      show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, @bv_beq_ofNat_eq i 172 (by omega) (by norm_num), h172,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 2 (by decide)) u0 hpc0 trivial
  set u1 := psS14.res.st.toState u0 (psS14.res.pc.eval u0 + (pcP 14 - 0x1000#64)) with hu1
  have hrB1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved psP14 u0 _
  have hr1 : RegsPreserved [.x5, .x29] u u1 := (RegsPreserved.sigCat hr0 hrB1).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM14 u0 _ a).trans (hm0 a)
  have h9_1 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step (c := [.x5, .x29]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  have h29_1 : u1.getReg .x29 = 44#64 := (hrB1 .x29 (by decide)).trans h29_0
  by_cases h162 : i = 162
  · subst h162
    have hpcA : u1.pc = pcP 36 := by
      simp only [hu1, SymState.toState_pc, psS14.res, E.eval, CmpOp.eval, h9_0]; decide
    exact ⟨u1, Steps.of_eq (hst0.trans hst1) rfl rfl, by rw [if_pos (by decide)]; exact hpcA,
      fun _ => by rw [h29_1]; decide, hr1, hm1, hfr1⟩
  have hpc1 : u1.pc = pcP 16 := by
    simp only [hu1, SymState.toState_pc, psS14.res, E.eval, CmpOp.eval, h9_0,
      show (162#64 : Word) = BitVec.ofNat 64 162 from rfl, @bv_beq_ofNat_eq i 162 (by omega) (by norm_num), h162,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc psS16 psI16 (CodeAt.sub codeAt_ps 16 3 (by decide)) u1 hpc1 trivial
  set u2 := psS16.res.st.toState u1 (psS16.res.pc.eval u1 + (pcP 16 - 0x1000#64)) with hu2
  have hrB2 : RegsPreserved [.x5, .x29] u1 u2 := SymState.regsPreserved psP16 u1 _
  have hr2 : RegsPreserved [.x5, .x29] u u2 := (RegsPreserved.sigCat hr1 hrB2).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM16 u1 _ a).trans (hm1 a)
  have h9_2 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step (c := [.x5, .x29]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have h29_2 : u2.getReg .x29 = 45#64 := by
    simp only [hu2, SymState.toState_getReg, psS16.res, RegFile.get, E.eval] <;> try rfl
  by_cases h153 : i = 153
  · subst h153
    have hpcA : u2.pc = pcP 36 := by
      simp only [hu2, SymState.toState_pc, psS16.res, E.eval, CmpOp.eval, h9_1]; decide
    exact ⟨u2, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, by rw [if_pos (by decide)]; exact hpcA,
      fun _ => by rw [h29_2]; decide, hr2, hm2, hfr2⟩
  have hpc2 : u2.pc = pcP 19 := by
    simp only [hu2, SymState.toState_pc, psS16.res, E.eval, CmpOp.eval, h9_1,
      show (153#64 : Word) = BitVec.ofNat 64 153 from rfl, @bv_beq_ofNat_eq i 153 (by omega) (by norm_num), h153,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc psS19 psI19 (CodeAt.sub codeAt_ps 19 2 (by decide)) u2 hpc2 trivial
  set u3 := psS19.res.st.toState u2 (psS19.res.pc.eval u2 + (pcP 19 - 0x1000#64)) with hu3
  have hrB3 : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved psP19 u2 _
  have hr3 : RegsPreserved [.x5, .x29] u u3 := (RegsPreserved.sigCat hr2 hrB3).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM19 u2 _ a).trans (hm2 a)
  have h9_3 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans h9
  have hfr3 := hfr.step (c := [.x5, .x29]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have h29_3 : u3.getReg .x29 = 45#64 := (hrB3 .x29 (by decide)).trans h29_2
  by_cases h144 : i = 144
  · subst h144
    have hpcA : u3.pc = pcP 36 := by
      simp only [hu3, SymState.toState_pc, psS19.res, E.eval, CmpOp.eval, h9_2]; decide
    exact ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, by rw [if_pos (by decide)]; exact hpcA,
      fun _ => by rw [h29_3]; decide, hr3, hm3, hfr3⟩
  have hpc3 : u3.pc = pcP 21 := by
    simp only [hu3, SymState.toState_pc, psS19.res, E.eval, CmpOp.eval, h9_2,
      show (144#64 : Word) = BitVec.ofNat 64 144 from rfl, @bv_beq_ofNat_eq i 144 (by omega) (by norm_num), h144,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst4 := symRun_reloc psS21 psI21 (CodeAt.sub codeAt_ps 21 3 (by decide)) u3 hpc3 trivial
  set u4 := psS21.res.st.toState u3 (psS21.res.pc.eval u3 + (pcP 21 - 0x1000#64)) with hu4
  have hrB4 : RegsPreserved [.x5, .x29] u3 u4 := SymState.regsPreserved psP21 u3 _
  have hr4 : RegsPreserved [.x5, .x29] u u4 := (RegsPreserved.sigCat hr3 hrB4).mono (by decide)
  have hm4 : ∀ a, u4.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil psM21 u3 _ a).trans (hm3 a)
  have h9_4 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans h9
  have hfr4 := hfr.step (c := [.x5, .x29]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  have h29_4 : u4.getReg .x29 = 30#64 := by
    simp only [hu4, SymState.toState_getReg, psS21.res, RegFile.get, E.eval] <;> try rfl
  by_cases h12 : i = 12
  · subst h12
    have hpcA : u4.pc = pcP 36 := by
      simp only [hu4, SymState.toState_pc, psS21.res, E.eval, CmpOp.eval, h9_3]; decide
    exact ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl, by rw [if_pos (by decide)]; exact hpcA,
      fun _ => by rw [h29_4]; decide, hr4, hm4, hfr4⟩
  have hpc4 : u4.pc = pcP 24 := by
    simp only [hu4, SymState.toState_pc, psS21.res, E.eval, CmpOp.eval, h9_3,
      show (12#64 : Word) = BitVec.ofNat 64 12 from rfl, @bv_beq_ofNat_eq i 12 (by omega) (by norm_num), h12,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hns : ¬ PsSkip i := by unfold PsSkip; omega
  refine ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) ?_ ?_, by rw [if_neg hns]; exact hpc4,
    fun h => absurd h hns, hr4, hm4, hfr4⟩ <;>
    simp only [ccost, if_neg h172, if_neg h162, if_neg h153, if_neg h144] <;> rfl


/-- `ps_put` … `bgez s1, ps_main`: `put_bits(wirePos i + 64, wireNb i, lo1)`, `s2 ← wirePos i`,
    `put_bits(wirePos i, 64, lo0)`, `s1 ← i - 1` (`47` steps). -/
theorem ps_put_tail (s0 : MachineState) (p : ParsedSig) (i : Nat) (hi : i ≤ 180) (u : MachineState)
    (hpc : u.pc = pcP 36) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1))) (h29 : u.getReg .x29 = BitVec.ofNat 64 (wireNb i))
    (nd : Node) (hraw : ∀ j < wireW i, nd.getLsbD j = (narrNodeOf p i).getLsbD j)
    (h14 : u.getReg .x14 = nodeLo0 nd) (h15 : u.getReg .x15 = nodeLo1 nd)
    (hwb : ∀ b < 23552, WbufBit u b = if wirePos (i + 1) ≤ b then sigBit p b else false) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 47 47 v ∧ v.pc = (if 1 ≤ i then pcP 9 else pcP 47) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      (∀ a : Word, a.toNat < 0x5000 → v.getMem a = u.getMem a) ∧
      (∀ b < 23552, WbufBit v b = if wirePos i ≤ b then sigBit p b else false) ∧ PsFrame s0 v := by
  have hi' : i < 181 := by omega
  have hnb := wireNb_bounds hi'
  have hp1 := wirePos_succ hi'
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hWW : wireW i = 64 + wireNb i := rfl
  have hst0 := symRun_reloc psS36 psI36 (CodeAt.sub codeAt_ps 36 3 (by decide)) u hpc trivial
  set u0 := psS36.res.st.toState u (psS36.res.pc.eval u + (pcP 36 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11, .x12] u u0 := SymState.regsPreserved psP36 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM36 u _
  have hu0pc : u0.pc = pcP 39 := by simp only [hu0, SymState.toState_pc, psS36.res, E.eval]; decide
  have hfr0 := hfr.step (c := [.x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hA : BitVec.ofNat 64 (wirePos (i + 1)) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (wirePos i + 64) := by
    rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, psS36.res, RegFile.get, E.eval, BinOp.eval, h18, h29, hA]
  obtain ⟨u1, hs1, hpc1, hput1, hr1, hlow1, hfr1⟩ := ps_call_putbits s0 39 0xf1dff0ef#32 0x1fff1c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i + 64) (wireNb i) (nodeLo1 nd) (by omega) hnb.1 hnb.2
    hu0x10 (by simp only [hu0, SymState.toState_getReg, psS36.res, RegFile.get, E.eval, h29])
    (by simp only [hu0, SymState.toState_getReg, psS36.res, RegFile.get, E.eval, h15])
  have hwb1 : ∀ b < 23552, WbufBit u1 b = if wirePos i + 64 ≤ b then sigBit p b else false :=
    wbuf_put_down p (wirePos i + 64) (wireNb i) (nodeLo1 nd) hput1
      (fun b hb => by
        rw [show wirePos i + 64 + wireNb i = wirePos (i + 1) by omega, ← hwb b hb]; unfold WbufBit; rw [hm0])
      (fun j hj => by
        rw [nodeLo1_getLsbD nd (show j < 64 by omega), hraw (64 + j) (by omega), Nat.add_assoc,
          sigBit_wire p hi' (show 64 + j < wireW i by omega)])
  have hu1x10 : u1.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by rw [hr1 .x10 (by decide), hu0x10]
  have hu1x14 : u1.getReg .x14 = nodeLo0 nd := by rw [hr1 .x14 (by decide), hr0 .x14 (by decide), h14]
  have hst2 := symRun_reloc psS40 psI40 (CodeAt.sub codeAt_ps 40 4 (by decide)) u1 hpc1 trivial
  set u2 := psS40.res.st.toState u1 (psS40.res.pc.eval u1 + (pcP 40 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12, .x18] u1 u2 := SymState.regsPreserved psP40 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM40 u1 _
  have hu2pc : u2.pc = pcP 44 := by simp only [hu2, SymState.toState_pc, psS40.res, E.eval]; decide
  have hfr2 := hfr1.step (c := [.x10, .x11, .x12, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hS : BitVec.ofNat 64 (wirePos i + 64) + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (wirePos i) := by
    rw [bv_m64 (by omega) (by omega), Nat.add_sub_cancel]
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu2, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, hu1x10, hS]
  obtain ⟨u3, hs3, hpc3, hput3, hr3, hlow3, hfr3⟩ := ps_call_putbits s0 44 0xf09ff0ef#32 0x1fff08#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 nd) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, BinOp.eval, hu1x10, hS])
    (by simp only [hu2, SymState.toState_getReg, psS40.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS40.res, RegFile.get, E.eval, hu1x14])
  have hwb3 : ∀ b < 23552, WbufBit u3 b = if wirePos i ≤ b then sigBit p b else false :=
    wbuf_put_down p (wirePos i) 64 (nodeLo0 nd) hput3
      (fun b hb => by rw [← hwb1 b hb]; unfold WbufBit; rw [hm2])
      (fun j hj => by rw [nodeLo0_getLsbD nd hj, hraw j (by omega), sigBit_wire p hi' (show j < wireW i by omega)])
  have hst4 := symRun_reloc psS45 psI45 (CodeAt.sub codeAt_ps 45 2 (by decide)) u3 hpc3 trivial
  set v := psS45.res.st.toState u3 (psS45.res.pc.eval u3 + (pcP 45 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved psP45 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM45 u3 _
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr3.step (c := [.x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS45.res, E.eval, CmpOp.eval, BinOp.eval, hu3x9]
    by_cases h1 : 1 ≤ i
    · have hsub : BitVec.ofNat 64 i + 0xffffffffffffffff#64 = BitVec.ofNat 64 (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        exact bv_ofNat_add_neg1 (by omega)
      rw [if_pos h1, hsub, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [Nat.not_lt_zero, decide_false, Bool.not_false, ↓reduceIte]; decide
    · have hi0 : i = 0 := by omega
      subst hi0; rw [if_neg h1]; decide
  · simp only [hv, SymState.toState_getReg, psS45.res, RegFile.get, E.eval, BinOp.eval, hu3x9]
  · rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hu2x18]
  · intro a ha; rw [hm4, hlow3 a ha, hm2, hlow1 a ha, hm0]
  · intro b hb; unfold WbufBit; rw [hm4]; exact hwb3 b hb

/-- Loop-head invariant at `ps_main` (`pcP 9`, node `i` next): `s1 = i`, `s2 = wirePos (i + 1)`, the limbs encode
    the digits after node `i`'s hi digit, and `WBUF` holds the signature bits from `wirePos (i + 1)` up (zeros
    below). -/
def MainInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
  LimbInv p (8 + hcount (i + 1)) u ∧
  (∀ b < 23552, WbufBit u b = if wirePos (i + 1) ≤ b then sigBit p b else false) ∧ PsFrame s0 u

def mcost (i : Nat) : Nat := if PsSkip i then 56 + ccost i else 350
def mcostc (i : Nat) : Nat := if PsSkip i then 56 + ccost i else 464

theorem ps_main_iter (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (hnarr : NarrSigAtSign s0 p)
    (i : Nat) (hi : i ≤ 180) (u : MachineState) (hpc : u.pc = pcP 9) (hinv : MainInv s0 p i u) :
    ∃ v, Steps signImage u (mcost i) (mcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 9 else pcP 47) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      LimbInv p (8 + hcount i) v ∧
      (∀ b < 23552, WbufBit v b = if wirePos i ≤ b then sigBit p b else false) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, hli, hwb, hfr⟩ := hinv
  have hi' : i < 181 := by omega
  have hst0 := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  set u0 := psS9.res.st.toState u (psS9.res.pc.eval u + (pcP 9 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP9 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM9 u _
  have hu0pc : u0.pc = pcP 10 := by simp only [hu0, SymState.toState_pc, psS9.res, E.eval]; decide
  have hfr0 := hfr.step (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨nd, hndN, hraw, hnone⟩ := sign_node_raw s0 p hnarr hi'
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 10 0xf84ff0ef#32 0x1ff784#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS9.res, RegFile.get, E.eval, h9]) nd
    (hfr0.narr (by unfold N_NARR; omega) hndN)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  obtain ⟨u2, hs2, hpc2, h29s, hr2, hm2, hfr2⟩ := ps_casc s0 i hi u1 hpc1 hu1x9 hfr1
  have hm02 : ∀ a, u2.getMem a = u.getMem a := fun a => (hm2 a).trans ((hm1 a).trans (hm0 a))
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hu1x9]
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) := by rw [hr2 .x18 (by decide), hu1x18]
  have hu2x14 : u2.getReg .x14 = nodeLo0 nd := by rw [hr2 .x14 (by decide), h14]
  have hu2x15 : u2.getReg .x15 = nodeLo1 nd := by rw [hr2 .x15 (by decide), h15]
  have hu2x16 : u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by rw [hr2 .x16 (by decide), h16]
  by_cases hsk : PsSkip i
  · rw [if_pos hsk] at hpc2
    obtain ⟨v, hs3, hpc3, hx9, hx18, hlow, hwbv, hfrv⟩ := ps_put_tail s0 p i hi u2 hpc2 hu2x9 hu2x18 (h29s hsk)
      nd hraw hu2x14 hu2x15 (fun b hb => by rw [← hwb b hb]; unfold WbufBit; rw [hm02]) hfr2
    have hhc : hcount (i + 1) = hcount i := hcount_succ_skip (by
      unfold PsSkip at hsk
      rcases hsk with h | h | h | h | h
      · exact Or.inl h
      all_goals (subst h; exact Or.inr (by decide)))
    refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hs3) ?_ ?_, hpc3, hx9, hx18,
      LimbInv.of_low (hhc ▸ hli) (fun a ha => (hlow a ha).trans (hm02 a)), hwbv, hfrv⟩ <;>
      (simp only [psS9.res, mcost, mcostc, if_pos hsk] <;> omega)
  · rw [if_neg hsk] at hpc2
    have hR : i ≠ 12 := fun h => hsk (Or.inl h)
    have hnc : narrCarryLayer i = none := by
      unfold PsSkip at hsk
      unfold narrCarryLayer; split_ifs with h141
      · rfl
      · unfold merkleCarryLayer; split <;> first | rfl | omega
    have hnd : nd = narrNodeOf p i := hnone hnc
    have hcc : ccost i = 13 := by
      unfold PsSkip at hsk
      unfold ccost; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hst3 := symRun_reloc psS24 psI24 (CodeAt.sub codeAt_ps 24 11 (by decide)) u2 hpc2 trivial
    set u3 := psS24.res.st.toState u2 (psS24.res.pc.eval u2 + (pcP 24 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x5, .x6, .x10, .x11, .x28, .x29] u2 u3 := SymState.regsPreserved psP24 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM24 u2 _
    have hu3pc : u3.pc = pcP 35 := by simp only [hu3, SymState.toState_pc, psS24.res, E.eval]; decide
    have hfr3 := hfr2.step (c := [.x5, .x6, .x10, .x11, .x28, .x29]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
    have hnb := wireNb_nonCarried hi' hR hnc
    have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsh2 : ((0#64 : Word) - BitVec.ofNat 64 (wireNb i)).toNat % 64 = 64 - wireNb i := by
      rcases hnb with h | h <;> rw [h] <;> decide
    have hu3x29 : u3.getReg .x29 = BitVec.ofNat 64 (wireNb i) := by
      simp only [hu3, SymState.toState_getReg, psS24.res, RegFile.get, E.eval, hu2x9]
      exact kindNb_eval i (by omega) hR hnc
    have hdig : u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (8 + hcount i) 0) := by
      simp only [hu3, SymState.toState_getReg, psS24.res, RegFile.get, E.eval, hu2x9]
      rw [kindNb_eval i (by omega) hR hnc, hu2x15, hu2x16]
      simp only [BinOp.eval, hsh1, hsh2]
      rw [hiDigit_regs _ _ hnb, hnd, smallDigit_node p hi' hR hnc]
    have hrad : u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (8 + hcount i) 0) := by
      rw [smallRadix_node hi' hR hnc]
      simp only [hu3, SymState.toState_getReg, psS24.res, RegFile.get, E.eval, hu2x9]
      rw [sltu13_eval i (by omega)]
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, ↓reduceIte]; decide
    have hhc := hcount_lt hi' hR hnc
    have hli3 : LimbInv p (8 + hcount i + 1) u3 := by
      have e : 8 + hcount i + 1 = 8 + hcount (i + 1) := by have := hcount_succ_nonCarried hR hnc; omega
      rw [e]; exact LimbInv.of_low hli (fun a _ => (hm3 a).trans (hm02 a))
    obtain ⟨u4, hs4, hpc4, hli4, hr4, hm4, hfr4⟩ := ps_horner_call s0 p hc 35 0xf05ff0ef#32 0x1fff04#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 (8 + hcount i) (by omega) hli3 hrad hdig
    obtain ⟨v, hs5, hpc5, hx9, hx18, hlow, hwbv, hfrv⟩ := ps_put_tail s0 p i hi u4 hpc4
      (by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hu2x9])
      (by rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hu2x18])
      (by rw [hr4 .x29 (by decide), hu3x29]) nd hraw
      (by rw [hr4 .x14 (by decide), hr3 .x14 (by decide), hu2x14])
      (by rw [hr4 .x15 (by decide), hr3 .x15 (by decide), hu2x15])
      (fun b hb => by
        rw [← hwb b hb]; unfold WbufBit
        rw [hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm02]) hfr4
    refine ⟨v, Steps.of_eq (((((hst0.trans hs1).trans hs2).trans hst3).trans hs4).trans hs5) ?_ ?_, hpc5, hx9, hx18,
      LimbInv.of_low hli4 hlow, hwbv, hfrv⟩ <;>
      (simp only [psS9.res, psS24.res, mcost, mcostc, if_neg hsk, hcc] <;> omega)

/-- Total steps / cycles of main iterations `i, i - 1, …, 0`. -/
def msum : Nat → Nat
  | 0 => mcost 0
  | i + 1 => mcost (i + 1) + msum i

def msumc : Nat → Nat
  | 0 => mcostc 0
  | i + 1 => mcostc (i + 1) + msumc i

theorem msum_180 : msum 180 = 61919 ∧ msumc 180 = 81983 := by decide

/-- `WBUF` after the walk: signature bits from `1184` up, zeros below. -/
def WalkDone (p : ParsedSig) (u : MachineState) : Prop :=
  ∀ b < 23552, WbufBit u b = if 1184 ≤ b then sigBit p b else false

theorem ps_main_loop (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (hnarr : NarrSigAtSign s0 p) :
    ∀ i, i ≤ 180 → ∀ u : MachineState, u.pc = pcP 9 → MainInv s0 p i u →
      ∃ v, Steps signImage u (msum i) (msumc i) v ∧ v.pc = pcP 47 ∧ v.getReg .x18 = BitVec.ofNat 64 1184 ∧
        LimbInv p 8 v ∧ WalkDone p v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hx18, hli, hwb, hfr⟩ := ps_main_iter s0 p hc hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hx18, hli, hwb, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hx18, hli, hwb, hfr⟩ := ps_main_iter s0 p hc hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1
      ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hx18, hli, hwb, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) rfl rfl, hpc2, hres⟩

theorem limbsAt_zero {u : MachineState} (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) :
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

theorem ps_q1 (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (hnarr : NarrSigAtSign s0 p)
    (u : MachineState) (hpc : u.pc = pcP 9) (h9 : u.getReg .x9 = BitVec.ofNat 64 180)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 23136)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 61919 81983 v ∧ v.pc = pcP 47 ∧ v.getReg .x18 = BitVec.ofNat 64 1184 ∧
      LimbInv p 8 v ∧ WalkDone p v ∧ PsFrame s0 v := by
  have hinv : MainInv s0 p 180 u := by
    unfold MainInv
    simp only [Nat.reduceAdd, wirePos_181, hcount_181]
    refine ⟨h9, h18, ⟨List.replicate N_LIMBS 0, List.length_replicate, fun x hx => by
        rw [List.mem_replicate.mp hx |>.2]; norm_num, limbsAt_zero hz, fun _ => ?_⟩, fun b hb => ?_, hfr⟩
    · rw [List.drop_eq_nil_of_le (by rw [smallRadices_length]), List.drop_eq_nil_of_le (by rw [smallDigits_length])]
      unfold FracCodec.encode N_LIMBS
      simp [FracCodec.ofLimbs]
    · unfold WbufBit
      rw [show wbufW (b / 64) = BitVec.ofNat 64 (0x4800 + 8 * (256 + b / 64)) by unfold wbufW; congr 1; omega,
        hz (256 + b / 64) (by omega)]
      split_ifs with h
      · rw [sigBit_hi p h]; simp
      · simp
  obtain ⟨v, hs, hpc1, hres⟩ := ps_main_loop s0 p hc hnarr 180 le_rfl u hpc hinv
  rw [msum_180.1, msum_180.2] at hs
  exact ⟨v, hs, hpc1, hres⟩


/-! ### Phase 2: Horner over the four carried `sq` digits (`HT_PARAMS[3] … HT_PARAMS[0]`, `1,160` steps) -/

theorem narrCarryLayer_authBase (l : Nat) (hl : l < 4) : narrCarryLayer (141 + htAuthBase l) = some l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem auth0Strip_sq {l : Nat} {a0 : Node} (ha0 : InMerkle a0) :
    (auth0Strip l a0).toNat / 2 ^ htCarryRawBits l = auth0Sq l a0 := by
  have hto := ofParts_toNat (carried_fits l) (a0.setWidth (htCarryRawBits l)) (auth0Sq_lt ha0)
  change (ofParts (a0.setWidth (htCarryRawBits l)) (auth0Sq l a0)).toNat / 2 ^ htCarryRawBits l = auth0Sq l a0
  rw [hto, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (a0.setWidth (htCarryRawBits l)).isLt, Nat.zero_add]


/-- `sq` loop head (`pcP 49`, layer `l` next): `s1 = &HT_PARAMS[l]`. -/
def SqInv (s0 : MachineState) (p : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧ u.getReg .x18 = BitVec.ofNat 64 1184 ∧
  LimbInv p (4 + (l + 1)) u ∧ WalkDone p u ∧ PsFrame s0 u

def sqcost (l : Nat) : Nat := if 2 ≤ l then 290 else 289
def sqcostc (l : Nat) : Nat := if 2 ≤ l then 407 else 406

theorem ps_sq_iter (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (hnarr : NarrSigAtSign s0 p)
    (ht : HtParamsTableAt s0) (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 49)
    (hinv : SqInv s0 p l u) :
    ∃ v, Steps signImage u (sqcost l) (sqcostc l) v ∧ v.pc = (if 1 ≤ l then pcP 49 else pcP 63) ∧
      v.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 0xffffffffffffff80#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p (4 + l) v ∧ WalkDone p v ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, hli, hwd, hfr⟩ := hinv
  have htu := hfr.htParams ht l hl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAB, hT, hRL⟩ := htu
  have hobl : psS49.res.obligs u := by
    simp only [Result.obligs, psS49.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9]
    exact ⟨hp_valid l hl 120 (by norm_num) (by norm_num), hp_valid l hl 112 (by norm_num) (by norm_num),
      hp_valid l hl 104 (by norm_num) (by norm_num)⟩
  have hst0 := symRun_reloc psS49 psI49 (CodeAt.sub codeAt_ps 49 3 (by decide)) u hpc hobl
  set u0 := psS49.res.st.toState u (psS49.res.pc.eval u + (pcP 49 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x28, .x29] u u0 := SymState.regsPreserved psP49 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM49 u _
  have hu0pc : u0.pc = pcP 52 := by simp only [hu0, SymState.toState_pc, psS49.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hu0, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, BinOp.eval, h9]; exact hAB
  have hu0t3 : u0.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by
    simp only [hu0, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, BinOp.eval, h9]; exact hT
  have hu0t4 : u0.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
    simp only [hu0, SymState.toState_getReg, psS49.res, RegFile.get, E.eval, BinOp.eval, h9]; exact hRL
  have hfr0 := hfr.step (c := [.x10, .x28, .x29]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hab_lt : 141 + htAuthBase l < N_NARR := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hns := hnarr (141 + htAuthBase l) hab_lt
  unfold NarrAtSign at hns
  rw [narrCarryLayer_authBase l hl] at hns
  obtain ⟨a0, ha0M, ha0Strip, ha0Narr⟩ := hns
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 52 0xedcff0ef#32 0x1ff6dc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (141 + htAuthBase l) hab_lt hu0a0 a0 (hfr0.narr hab_lt ha0Narr)
  have hu1x9 : u1.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1t3 : u1.getReg .x28 = BitVec.ofNat 64 (htCarryT l) := by rw [hr1 .x28 (by decide), hu0t3]
  have hu1t4 : u1.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by rw [hr1 .x29 (by decide), hu0t4]
  have hst2 := symRun_reloc psS53 psI53 (CodeAt.sub codeAt_ps 53 5 (by decide)) u1 hpc1 trivial
  set u2 := psS53.res.st.toState u1 (psS53.res.pc.eval u1 + (pcP 53 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x10, .x11] u1 u2 := SymState.regsPreserved psP53 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM53 u1 _
  have hfr2 := hfr1.step (c := [.x5, .x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hrl_sh : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hsq_eq : auth0Sq l a0 = (smallDigits p).getD (4 + l) 0 := by
    rw [← auth0Strip_sq ha0M, ha0Strip, smallDigits_getD_sq p hl]
    have e : narrNodeOf p (141 + htAuthBase l) = p.merkle ⟨htAuthBase l, by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide⟩ := by
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [e]
  have hu2a1 : u2.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) := by
    simp only [hu2, SymState.toState_getReg, psS53.res, RegFile.get, E.eval, BinOp.eval, h15, hu1t3, hu1t4, hrl_sh]
    rw [carriedSq_regs l ha0M, hsq_eq]
  have hu2x9 : u2.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by rw [hr2 .x9 (by decide), hu1x9]
  have hrad_mid : ∃ u3 k, Steps signImage u2 k k u3 ∧ k = (if 2 ≤ l then 1 else 0) ∧ u3.pc = pcP 59 ∧
      u3.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD (4 + l) 0) ∧
      u3.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD (4 + l) 0) ∧
      u3.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧ u3.getReg .x18 = u2.getReg .x18 ∧
      (∀ a, u3.getMem a = u2.getMem a) ∧ PsFrame s0 u3 := by
    by_cases hl2 : 2 ≤ l
    · have hu2pc : u2.pc = pcP 58 := by
        simp only [hu2, SymState.toState_pc, psS53.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
        have : l = 2 ∨ l = 3 := by omega
        rcases this with rfl | rfl <;> decide
      have hst3 := symRun_reloc psS58 psI58 (CodeAt.sub codeAt_ps 58 1 (by decide)) u2 hu2pc trivial
      set u3 := psS58.res.st.toState u2 (psS58.res.pc.eval u2 + (pcP 58 - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved psP58 u2 _
      have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM58 u2 _
      refine ⟨u3, 1, Steps.of_eq hst3 rfl rfl, by simp [hl2],
        by simp only [hu3, SymState.toState_pc, psS58.res, E.eval]; decide,
        ?_, (hr3 .x11 (by decide)).trans hu2a1, (hr3 .x9 (by decide)).trans hu2x9, hr3 .x18 (by decide),
        hm3, hfr2.step (c := [.x10]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
      rw [smallRadices_getD_sq hl]
      have : l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl <;>
        (simp only [hu3, SymState.toState_getReg, psS58.res, RegFile.get, E.eval]; decide)
    · have hu2pc : u2.pc = pcP 59 := by
        simp only [hu2, SymState.toState_pc, psS53.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
        have : l = 0 ∨ l = 1 := by omega
        rcases this with rfl | rfl <;> decide
      refine ⟨u2, 0, Steps.refl _, by simp [hl2], hu2pc, ?_, hu2a1, hu2x9, rfl, fun _ => rfl, hfr2⟩
      rw [smallRadices_getD_sq hl]
      have : l = 0 ∨ l = 1 := by omega
      rcases this with rfl | rfl <;>
        (simp only [hu2, SymState.toState_getReg, psS53.res, RegFile.get, E.eval]; decide)
  obtain ⟨u3, km, hst3, hkm, hu3pc, hu3a0, hu3a1, hu3x9, hu3x18, hm3, hfr3⟩ := hrad_mid
  obtain ⟨u4, hs4, hpc4, hli4, hr4, hm4, hfr4⟩ := ps_horner_call s0 p hc 59 0xea5ff0ef#32 0x1ffea4#21 rfl rfl
    (by decide) (by norm_num) u3 hu3pc hfr3 (4 + l) (by omega)
    (LimbInv.of_low hli (fun a _ => by rw [hm3, hm2, hm1, hm0])) hu3a0 hu3a1
  have hst5 := symRun_reloc psS60 psI60 (CodeAt.sub codeAt_ps 60 3 (by decide)) u4 hpc4 trivial
  set v := psS60.res.st.toState u4 (psS60.res.pc.eval u4 + (pcP 60 - 0x1000#64)) with hv
  have hr5 : RegsPreserved [.x5, .x9] u4 v := SymState.regsPreserved psP60 u4 _
  have hm5 : ∀ a, v.getMem a = u4.getMem a := SymState.memEq_of_nil psM60 u4 _
  have hu4x9 : u4.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := (hr4 .x9 (by decide)).trans hu3x9
  have hvx9 : v.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 0xffffffffffffff80#64 := by
    simp only [hv, SymState.toState_getReg, psS60.res, RegFile.get, E.eval, BinOp.eval, hu4x9]
  refine ⟨v, Steps.of_eq (((((hst0.trans hs1).trans hst2).trans hst3).trans hs4).trans hst5)
    (by simp only [psS49.res, psS53.res, psS60.res, hkm, sqcost]; split_ifs <;> omega)
    (by simp only [psS49.res, psS53.res, psS60.res, hkm, sqcostc]; split_ifs <;> omega),
    ?_, hvx9, ?_, LimbInv.of_low hli4 (fun a _ => hm5 a), ?_,
    hfr4.step (c := [.x5, .x9]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
  · simp only [hv, SymState.toState_pc, psS60.res, E.eval, CmpOp.eval, BinOp.eval, hu4x9]
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hu3x18, hr2 .x18 (by decide), hr1 .x18 (by decide),
      hr0 .x18 (by decide), h18]
  · intro b hb
    rw [← hwd b hb]; unfold WbufBit
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]

def sqsum : Nat → Nat
  | 0 => sqcost 0
  | l + 1 => sqcost (l + 1) + sqsum l

def sqsumc : Nat → Nat
  | 0 => sqcostc 0
  | l + 1 => sqcostc (l + 1) + sqsumc l

theorem ps_sq_loop (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (hnarr : NarrSigAtSign s0 p)
    (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 49 → SqInv s0 p l u →
      ∃ v, Steps signImage u (sqsum l) (sqsumc l) v ∧ v.pc = pcP 63 ∧
        v.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + 0xffffffffffffff80#64 ∧
        v.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p 4 v ∧ WalkDone p v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, hx9, hx18, hli, hwd, hfr⟩ := ps_sq_iter s0 p hc hnarr ht 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hx9, hx18, hli, hwd, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hx18, hli, hwd, hfr⟩ := ps_sq_iter s0 p hc hnarr ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1
      ⟨by rw [hx9, hp_dec (by omega) hl, Nat.add_sub_cancel], hx18, hli, hwd, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) rfl rfl, hpc2, hres⟩

theorem ps_q2 (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (hnarr : NarrSigAtSign s0 p)
    (ht : HtParamsTableAt s0) (u : MachineState) (hpc : u.pc = pcP 47) (h18 : u.getReg .x18 = BitVec.ofNat 64 1184)
    (hli : LimbInv p 8 u) (hwd : WalkDone p u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1160 1628 v ∧ v.pc = pcP 63 ∧
      v.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + 0xffffffffffffff80#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p 4 v ∧ WalkDone p v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS47 psI47 (CodeAt.sub codeAt_ps 47 2 (by decide)) u hpc trivial
  set u0 := psS47.res.st.toState u (psS47.res.pc.eval u + (pcP 47 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP47 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM47 u _
  have hu0pc : u0.pc = pcP 49 := by simp only [hu0, SymState.toState_pc, psS47.res, E.eval]; decide
  have hinv0 : SqInv s0 p 3 u0 := by
    refine ⟨?_, by rw [hr0 .x18 (by decide), h18], LimbInv.of_low hli (fun a _ => hm0 a),
      fun b hb => by rw [← hwd b hb]; unfold WbufBit; rw [hm0],
      hfr.step (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS47.res, RegFile.get, E.eval, BinOp.eval]; decide
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_sq_loop s0 p hc hnarr ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### Phase 3: Horner over the four counters (`HT_PARAMS[l] + 64` radix, `CTRS[l]` digit, `1,110` steps) -/

theorem ctr_addr (l : Nat) : (BitVec.ofNat 64 l + 619#64) <<< 3 = ctrW l := by
  rw [show (619#64 : Word) = BitVec.ofNat 64 619 from rfl, bv_ofNat_add, bv_ofNat_shl]; unfold ctrW
  congr 1; rw [show (2 : Nat) ^ 3 = 8 by norm_num]; omega

def CtrInv (s0 : MachineState) (p : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧ u.getReg .x29 = BitVec.ofNat 64 l ∧
  u.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p (l + 1) u ∧ WalkDone p u ∧ PsFrame s0 u

theorem ps_ctr_iter (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (ht : HtParamsTableAt s0)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 65) (hinv : CtrInv s0 p l u) :
    ∃ v, Steps signImage u 277 391 v ∧ v.pc = (if 1 ≤ l then pcP 65 else pcP 73) ∧
      v.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 0xffffffffffffff80#64 ∧
      v.getReg .x29 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p l v ∧ WalkDone p v ∧ PsFrame s0 v := by
  obtain ⟨h9, h29, h18, hli, hwd, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hobl : psS65.res.obligs u := by
    simp only [Result.obligs, psS65.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h29, h3,
      BitVec.add_zero]
    rw [ctr_addr]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      hp_valid l hl 64 (by norm_num) (by norm_num)⟩
  have hst0 := symRun_reloc psS65 psI65 (CodeAt.sub codeAt_ps 65 4 (by decide)) u hpc hobl
  set u0 := psS65.res.st.toState u (psS65.res.pc.eval u + (pcP 65 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x10, .x11] u u0 := SymState.regsPreserved psP65 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM65 u _
  have hu0pc : u0.pc = pcP 69 := by simp only [hu0, SymState.toState_pc, psS65.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS65.res, RegFile.get, E.eval, BinOp.eval, h9]
    rw [smallRadices_getD_lo hl]; exact HtParamsTableAt.radix (hfr.htParams ht) hl
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS65.res, RegFile.get, E.eval, BinOp.eval, h29, h3, BitVec.add_zero]
    rw [ctr_addr, hfr.keep (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step (c := [.x5, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hli1, hr1, hm1, hfr1⟩ := ps_horner_call s0 p hc 69 0xe7dff0ef#32 0x1ffe7c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 l (by omega) (LimbInv.of_low hli (fun a _ => hm0 a)) hu0a0 hu0a1
  have hst2 := symRun_reloc psS70 psI70 (CodeAt.sub codeAt_ps 70 3 (by decide)) u1 hpc1 trivial
  set v := psS70.res.st.toState u1 (psS70.res.pc.eval u1 + (pcP 70 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x29] u1 v := SymState.regsPreserved psP70 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM70 u1 _
  have hu1x9 : u1.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x29 : u1.getReg .x29 = BitVec.ofNat 64 l := by rw [hr1 .x29 (by decide), hr0 .x29 (by decide), h29]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    LimbInv.of_low hli1 (fun a _ => hm2 a), ?_, hfr1.step (c := [.x9, .x29]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS70.res, E.eval, CmpOp.eval, BinOp.eval, hu1x29]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS70.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · simp only [hv, SymState.toState_getReg, psS70.res, RegFile.get, E.eval, BinOp.eval, hu1x29]
  · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  · intro b hb
    rw [← hwd b hb]; unfold WbufBit
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]

theorem ps_ctr_loop (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (ht : HtParamsTableAt s0)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 65 → CtrInv s0 p l u →
      ∃ v, Steps signImage u (277 * (l + 1)) (391 * (l + 1)) v ∧ v.pc = pcP 73 ∧
        v.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p 0 v ∧ WalkDone p v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, _, hx18, hli, hwd, hfr⟩ := ps_ctr_iter s0 p hc ht hctrs 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, hx18, hli, hwd, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hx29, hx18, hli, hwd, hfr⟩ := ps_ctr_iter s0 p hc ht hctrs (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1
      ⟨by rw [hx9, hp_dec (by omega) hl, Nat.add_sub_cancel], by rw [hx29, bv_ofNat_add_neg1 (by omega)],
        hx18, hli, hwd, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

theorem ps_q3 (s0 : MachineState) (p : ParsedSig) (hc : PsCtrsOK p) (ht : HtParamsTableAt s0)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (u : MachineState) (hpc : u.pc = pcP 63)
    (h9 : u.getReg .x9 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + 0xffffffffffffff80#64)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 1184) (hli : LimbInv p 4 u) (hwd : WalkDone p u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1110 1566 v ∧ v.pc = pcP 73 ∧
      v.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbInv p 0 v ∧ WalkDone p v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS63 psI63 (CodeAt.sub codeAt_ps 63 2 (by decide)) u hpc trivial
  set u0 := psS63.res.st.toState u (psS63.res.pc.eval u + (pcP 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x29] u u0 := SymState.regsPreserved psP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM63 u _
  have hu0pc : u0.pc = pcP 65 := by simp only [hu0, SymState.toState_pc, psS63.res, E.eval]; decide
  have hinv0 : CtrInv s0 p 3 u0 := by
    refine ⟨?_, ?_, by rw [hr0 .x18 (by decide), h18], LimbInv.of_low hli (fun a _ => hm0 a),
      fun b hb => by rw [← hwd b hb]; unfold WbufBit; rw [hm0],
      hfr.step (c := [.x9, .x29]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval, BinOp.eval, h9]; decide
    · simp only [hu0, SymState.toState_getReg, psS63.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop s0 p hc ht hctrs 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

theorem bv_m2056 {a : Nat} (h : 2056 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xfffffffffffff7f8#64 = BitVec.ofNat 64 (a - 2056) :=
  bv_ofNat_add_neg_nat (a := a) (k := 2056) h ha

/-! ### `WBUF` bit-level store lemmas -/

theorem wbuf_align32 {j : Nat} (hj : j < 736) : alignToDword (BitVec.ofNat 64 (0x5000 + 4 * j)) = wbufW (j / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo32 {j : Nat} (hj : j < 736) : byteOffset (BitVec.ofNat 64 (0x5000 + 4 * j)) / 4 = j % 2 := by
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

theorem limb_bit {ls : List Nat} (hok : FracCodec.LimbsOK ls) {u : MachineState} (hla : LimbsAt u ls) {k : Nat}
    (hk : k < 38) (r : Nat) (hr : r < 32) :
    (u.getWord32 (limbA k)).getLsbD r = (FracCodec.ofLimbs ls).testBit (32 * k + r) := by
  rw [← BitVec.testBit_toNat, hla k (by unfold N_LIMBS; omega), ofLimbs_getD ls hok k, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

/-- Bit `r` of limb dword `k` (limbs `2k`, `2k + 1`) is bit `64 k + r` of the limb value. -/
theorem limb_dword_bit {ls : List Nat} (hok : FracCodec.LimbsOK ls) {u : MachineState} (hla : LimbsAt u ls)
    {k : Nat} (hk : k < 19) {r : Nat} (hr : r < 64) :
    (u.getMem (BitVec.ofNat 64 (0x4800 + 8 * k))).getLsbD r = (FracCodec.ofLimbs ls).testBit (64 * k + r) := by
  have hb := limb_bit hok hla (k := 2 * k + r / 32) (by omega) (r % 32) (Nat.mod_lt _ (by norm_num))
  have hal : alignToDword (limbA (2 * k + r / 32)) = BitVec.ofNat 64 (0x4800 + 8 * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : byteOffset (limbA (2 * k + r / 32)) / 4 = r / 32 := by
    rw [byteOffset_eq, limbA_toNat (by omega)]; omega
  unfold MachineState.getWord32 at hb
  rw [extractWord32_getLsbD, hal, hbo] at hb
  simp only [Nat.mod_lt _ (show 32 > 0 by norm_num), decide_true, Bool.true_and] at hb
  rw [show r / 32 * 32 + r % 32 = r by omega, show 32 * (2 * k + r / 32) + r % 32 = 64 * k + r by omega] at hb
  exact hb

/-! ### Phase 4: limbs `36 .. 0` → `WBUF` bits `[0, 1184)` (`lwu`/`sw` of limb `36`, then `18` dwords downward;
    `76` steps) -/

def LcpInv (s0 : MachineState) (p : ParsedSig) (ls : List Nat) (j : Nat) (u : MachineState) : Prop :=
  u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * j) ∧ u.getReg .x7 = 0x5000#64 ∧
  u.getReg .x18 = BitVec.ofNat 64 1184 ∧ LimbsAt u ls ∧
  (∀ b < 23552, WbufBit u b = if b < 64 * j then false
    else if b < 1184 then (FracCodec.ofLimbs ls).testBit b else sigBit p b) ∧ PsFrame s0 u

theorem ps_lcp_iter (s0 : MachineState) (p : ParsedSig) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (j : Nat) (hj : j < 18) (u : MachineState) (hpc : u.pc = pcP 77) (hinv : LcpInv s0 p ls (j + 1) u) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if j = 0 then pcP 81 else pcP 77) ∧ LcpInv s0 p ls j v := by
  obtain ⟨h6, h7, h18, hla, hwb, hfr⟩ := hinv
  have hS : BitVec.ofNat 64 (0x5000 + 8 * (j + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (0x5000 + 8 * j) := by
    rw [bv_m8 (by omega) (by omega)]; congr 1 <;> omega
  have hL : BitVec.ofNat 64 (0x5000 + 8 * j) + 0xfffffffffffff800#64 = BitVec.ofNat 64 (0x4800 + 8 * j) := by
    rw [bv_m2048 (by omega) (by omega)]; congr 1 <;> omega
  have hLF : BitVec.ofNat 64 (0x5000 + 8 * (j + 1)) + 0xfffffffffffff7f8#64 = BitVec.ofNat 64 (0x4800 + 8 * j) := by
    rw [bv_m2056 (by omega) (by omega)]; congr 1 <;> omega
  have hSn : (BitVec.ofNat 64 (0x4800 + 8 * j)).toNat = 0x4800 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
  have hDn : (BitVec.ofNat 64 (0x5000 + 8 * j)).toNat = 0x5000 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
  have hobl : psS77.res.obligs u := by
    simp only [Result.obligs, psS77.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h6, hS, hL, hLF,
      BitVec.add_zero]
    refine ⟨?_, ?_⟩ <;> first
      | exact accessValid_of_nat _ 8 (by rw [hSn]; unfold MEMORY_BYTES; omega) (by rw [hSn]; omega)
      | exact accessValid_of_nat _ 8 (by rw [hDn]; unfold MEMORY_BYTES; omega) (by rw [hDn]; omega)
  have hst := symRun_reloc psS77 psI77 (CodeAt.sub codeAt_ps 77 4 (by decide)) u hpc hobl
  set v := psS77.res.st.toState u (psS77.res.pc.eval u + (pcP 77 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x6, .x28] u v := SymState.regsPreserved psP77 u _
  have hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (0x5000 + 8 * j) then
      u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) else u.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, psS77.res, memEval, Addr.eval, E.eval, BinOp.eval, h6, hS, hL,
      hLF, BitVec.add_zero]
  have hfar : ∀ a : Word, a ≠ BitVec.ofNat 64 (0x5000 + 8 * j) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm, if_neg ha]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ⟨?_, by rw [hr .x7 (by decide), h7], by rw [hr .x18 (by decide), h18], ?_,
    ?_, ?_⟩⟩
  · simp only [hv, SymState.toState_pc, psS77.res, E.eval, CmpOp.eval, BinOp.eval, h6, h7, hS]
    by_cases h0 : j = 0
    · subst h0; rw [if_pos rfl]; decide
    · have hne : BitVec.ofNat 64 (0x5000 + 8 * j) ≠ 0x5000#64 :=
        bv_ofNat_ne (b := 0x5000) (by omega) (by norm_num) (by omega)
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS77.res, RegFile.get, E.eval, BinOp.eval, h6, hS]
  · intro i hi
    unfold MachineState.getWord32
    rw [hfar _ (by
      intro he; have := congrArg BitVec.toNat he
      rw [alignToDword_toNat, limbA_toNat (by unfold N_LIMBS at hi; omega), hDn] at this
      unfold N_LIMBS at hi; omega)]
    exact hla i hi
  · intro b hb
    unfold WbufBit
    by_cases hbk : b / 64 = j
    · rw [hm, if_pos (by unfold wbufW; rw [hbk]), limb_dword_bit hok hla (by omega) (Nat.mod_lt _ (by norm_num)),
        if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · rw [hfar _ (fun he => hbk (wbufW_inj (by omega) (by omega) (by rw [he]; unfold wbufW; rfl)))]
      have := hwb b hb; unfold WbufBit at this; rw [this]
      by_cases hlt : b < 64 * j
      · rw [if_pos (show b < 64 * (j + 1) by omega), if_pos hlt]
      · rw [if_neg (show ¬ b < 64 * (j + 1) by omega), if_neg hlt]
  · exact hfr.step (c := [.x6, .x28]) (by decide) (by decide) hr (fun a ha => hfar a (by
      intro he; rw [he] at ha; have := psRegions_hi ha; rw [hDn] at this; omega))

theorem ps_lcp_loop (s0 : MachineState) (p : ParsedSig) (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ j, j < 18 → ∀ u : MachineState, u.pc = pcP 77 → LcpInv s0 p ls (j + 1) u →
      ∃ v, Steps signImage u (4 * (j + 1)) (4 * (j + 1)) v ∧ v.pc = pcP 81 ∧ LcpInv s0 p ls 0 v := by
  intro j
  induction j with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, hinv1⟩ := ps_lcp_iter s0 p ls hok 0 (by norm_num) u hpc hinv
    rw [if_pos rfl] at hpc1
    exact ⟨v, hs, hpc1, hinv1⟩
  | succ j ih =>
    intro hj u hpc hinv
    obtain ⟨w, hs, hpc1, hinv1⟩ := ps_lcp_iter s0 p ls hok (j + 1) hj u hpc hinv
    rw [if_neg (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hinv2⟩ := ih (by omega) w hpc1 hinv1
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q4 (s0 : MachineState) (p : ParsedSig) (u : MachineState) (hpc : u.pc = pcP 73)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 1184) (hli : LimbInv p 0 u) (hwd : WalkDone p u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 76 76 v ∧ v.pc = pcP 81 ∧ v.getReg .x6 = 0x5000#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 1184 ∧ (Encodable p → ∀ b < 23552, WbufBit v b = sigBit p b) ∧
      PsFrame s0 v := by
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hli
  have hst0 := symRun_reloc psS73 psI73 (CodeAt.sub codeAt_ps 73 2 (by decide)) u hpc trivial
  set u0 := psS73.res.st.toState u (psS73.res.pc.eval u + (pcP 73 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6, .x7] u u0 := SymState.regsPreserved psP73 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM73 u _
  have hu0pc : u0.pc = pcP 75 := by simp only [hu0, SymState.toState_pc, psS73.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = 0x5090#64 := by
    simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x7 : u0.getReg .x7 = 0x5000#64 := by
    simp only [hu0, SymState.toState_getReg, psS73.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hfr0 := hfr.step (c := [.x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hA : (0x5090#64 : Word) + signExtend12 0x800#12 = limbA 36 := by decide
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu_off codeAt_ps 75 0x80036e03#32 (rd := .x28) (rs := .x6)
    (off := 0x800#12) rfl rfl (by decide) u0 hu0pc (by rw [hu0x6, hA]; exact limbA_valid (by norm_num))
  have hu1x6 : u1.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * 36) := by rw [hr1 .x6 (by decide), hu0x6]
  have hfr1 := hfr0.step (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  have hB : (BitVec.ofNat 64 (0x5000 + 4 * 36)).toNat = 0x5000 + 4 * 36 := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_ps 76 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl
    u1 hpc1 (by rw [hu1x6]; exact accessValid_of_nat _ 4 (by rw [hB]; unfold MEMORY_BYTES; omega) (by rw [hB]))
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (limbA 36) := by
    rw [hx28, trunc32_zext32, hu0x6, hA, getWord32_congr hm0]
  have hmem12 : ∀ a, u1.getMem a = u.getMem a := fun a => (hm1 a).trans (hm0 a)
  have hfar2 : ∀ a : Word, (a.toNat < 0x5090 ∨ 0x5098 ≤ a.toNat) → u2.getMem a = u.getMem a := by
    intro a ha
    rw [hm2, hu1x6, setWord32_congr hmem12]
    exact setWord32_frame _ _ _ (lo := 0x5090) (hi := 0x5098) (by rw [hB]) (by rw [hB]; omega) (by norm_num)
      (by norm_num) a ha
  have hbit2 : ∀ b < 23552, WbufBit u2 b =
      if b / 32 = 36 then (u.getWord32 (limbA 36)).getLsbD (b % 32) else WbufBit u b := by
    intro b hb
    have : WbufBit u2 b = WbufBit (u.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * 36)) (u.getWord32 (limbA 36))) b := by
      unfold WbufBit; rw [hm2, hu1x6, hword, setWord32_congr hmem12]
    rw [this, wbufBit_setWord32 u (by norm_num) _ hb]
  have hinv2 : LcpInv s0 p ls 18 u2 := by
    refine ⟨by rw [hr2 .x6 (by decide), hu1x6], by rw [hr2 .x7 (by decide), hr1 .x7 (by decide), hu0x7],
      by rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18], ?_, ?_, ?_⟩
    · intro i hi
      unfold N_LIMBS at hi
      unfold MachineState.getWord32
      rw [hfar2 _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
      exact hla i (by unfold N_LIMBS; omega)
    · intro b hb
      rw [hbit2 b hb]
      by_cases h36 : b / 32 = 36
      · rw [if_pos h36, limb_bit hok hla (k := 36) (by norm_num) (b % 32) (Nat.mod_lt _ (by norm_num)),
          if_neg (show ¬ b < 64 * 18 by omega), if_pos (show b < 1184 by omega), show 32 * 36 + b % 32 = b by omega]
      · rw [if_neg h36, hwd b hb]
        by_cases hlt : b < 64 * 18
        · rw [if_neg (show ¬ 1184 ≤ b by omega), if_pos hlt]
        · rw [if_pos (show 1184 ≤ b by omega), if_neg hlt, if_neg (show ¬ b < 1184 by omega)]
    · exact hfr1.step (c := []) (by decide) (by decide) hr2 (fun a ha => by
        rw [hm2, hu1x6]
        exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x5b80) (by rw [hB]; omega) (by rw [hB]; omega)
          (by norm_num) (by norm_num) a (psRegions_hi ha))
  obtain ⟨v, hs3, hpc3, ⟨hv6, _, hv18, _, hwbv, hfrv⟩⟩ := ps_lcp_loop s0 p ls hok 17 (by norm_num) u2 hpc2 hinv2
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hs3) rfl rfl, hpc3, by rw [hv6], hv18,
    fun hE b hb => ?_, hfrv⟩
  rw [hwbv b hb, if_neg (by omega)]
  split_ifs with h
  · rw [sigBit_small p h, hval hE]; simp only [List.drop_zero]; rfl
  · rfl

/-! ### Phase 5: `WBUF → SIG` as `362` dwords (`2 + 362 × 5` steps), epilogue -/

def CpInv (s0 base : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 8 * k) ∧ u.getReg .x5 = BitVec.ofNat 64 (80 + 8 * k) ∧
  u.getReg .x7 = 2976#64 ∧
  (∀ j < k, u.getMem (BitVec.ofNat 64 (80 + 8 * j)) = base.getMem (wbufW j)) ∧
  (∀ a : Word, (a.toNat < 80 ∨ 2976 ≤ a.toNat) → u.getMem a = base.getMem a) ∧ PsFrame s0 u

theorem ps_cp_iter (s0 base : MachineState) (k : Nat) (hk : k < 362)
    (u : MachineState) (hpc : u.pc = pcP 83) (hinv : CpInv s0 base k u) :
    ∃ v, Steps signImage u 5 5 v ∧ v.pc = (if k + 1 = 362 then pcP 88 else pcP 83) ∧ CpInv s0 base (k + 1) v := by
  obtain ⟨h6, h5, h7, hb, hfar, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x5000 + 8 * k)).toNat = 0x5000 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (80 + 8 * k)).toNat = 80 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hobl : psS83.res.obligs u := by
    simp only [Result.obligs, psS83.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5, h6, BitVec.add_zero]
    refine ⟨?_, ?_⟩ <;> first
      | exact accessValid_of_nat _ 8 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega)
      | exact accessValid_of_nat _ 8 (by rw [hB]; unfold MEMORY_BYTES; omega) (by rw [hB]; omega)
  have hst := symRun_reloc psS83 psI83 (CodeAt.sub codeAt_ps 83 5 (by decide)) u hpc hobl
  set v := psS83.res.st.toState u (psS83.res.pc.eval u + (pcP 83 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x5, .x6, .x28] u v := SymState.regsPreserved psP83 u _
  have hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (80 + 8 * k) then
      u.getMem (BitVec.ofNat 64 (0x5000 + 8 * k)) else u.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, psS83.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h6,
      BitVec.add_zero]
  have hsrc : u.getMem (BitVec.ofNat 64 (0x5000 + 8 * k)) = base.getMem (wbufW k) := by
    rw [hfar _ (Or.inr (by rw [hA]; omega))]; rfl
  have hfar' : ∀ a : Word, a ≠ BitVec.ofNat 64 (80 + 8 * k) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm, if_neg ha]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, by rw [hr .x7 (by decide), h7], ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS83.res, E.eval, CmpOp.eval, BinOp.eval, h5, h7, bv_add8]
    by_cases h0 : k + 1 = 362
    · rw [if_pos h0, show 80 + 8 * k + 8 = 2976 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (80 + 8 * k + 8) ≠ 2976#64 :=
        bv_ofNat_ne (b := 2976) (by omega) (by norm_num) (by omega)
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS83.res, RegFile.get, E.eval, BinOp.eval, h6, bv_add8]
    congr 1 <;> omega
  · simp only [hv, SymState.toState_getReg, psS83.res, RegFile.get, E.eval, BinOp.eval, h5, bv_add8]
    congr 1 <;> omega
  · intro j hj
    by_cases hjk : j = k
    · subst hjk; rw [hm, if_pos rfl, hsrc]
    · rw [hfar' _ (bv_ofNat_ne (by omega) (by omega) (by omega))]; exact hb j (by omega)
  · intro a ha
    rw [hfar' _ (by intro he; rw [he, hB] at ha; omega)]; exact hfar a ha
  · exact hfr.step (c := [.x5, .x6, .x28]) (by decide) (by decide) hr (fun a ha => hfar' a (by
      intro he; rw [he] at ha; have := psRegions_lo ha; rw [hB] at this; omega))

theorem ps_cp_loop (s0 base : MachineState) :
    ∀ m k, k + m = 362 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 83 → CpInv s0 base k u →
      ∃ v, Steps signImage u (5 * m) (5 * m) v ∧ v.pc = pcP 88 ∧ CpInv s0 base 362 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_cp_iter s0 base k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 362 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- A `SIG` byte read as a bit of its (copied) dword. -/
theorem sig_getByte_bit (s : MachineState) {k r : Nat} (hk : k < 2904) (hr : r < 8) :
    (s.getByte (BitVec.ofNat 64 (80 + k))).getLsbD r =
      (s.getMem (BitVec.ofNat 64 (80 + 8 * (k / 8)))).getLsbD (k % 8 * 8 + r) := by
  have hal : alignToDword (BitVec.ofNat 64 (80 + k)) = BitVec.ofNat 64 (80 + 8 * (k / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : byteOffset (BitVec.ofNat 64 (80 + k)) = k % 8 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
  simp only [MachineState.getByte, extractByte_getLsbD, hal, hbo, hr, decide_true, Bool.true_and]

/-- Registers `pack_sig` clobbers (as seen by its caller; `ra` is restored, `sp` untouched). -/
def packSigClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

theorem ps_q5 (s0 : MachineState) (p : ParsedSig) (u : MachineState) (hpc : u.pc = pcP 81)
    (h6 : u.getReg .x6 = 0x5000#64) (h18 : u.getReg .x18 = BitVec.ofNat 64 1184)
    (hwb : Encodable p → ∀ b < 23552, WbufBit u b = sigBit p b) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 1814 1814 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      (Encodable p → readBuffer t 80 S_BYTES = encodeSig p) ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
  have hst0 := symRun_reloc psS81 psI81 (CodeAt.sub codeAt_ps 81 2 (by decide)) u hpc trivial
  set u0 := psS81.res.st.toState u (psS81.res.pc.eval u + (pcP 81 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x7] u u0 := SymState.regsPreserved psP81 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM81 u _
  have hu0pc : u0.pc = pcP 83 := by simp only [hu0, SymState.toState_pc, psS81.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨by rw [hr0 .x6 (by decide), h6], ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step (c := [.x5, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS81.res, RegFile.get, E.eval, BinOp.eval, h18] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u 362 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc psS88 psI88 (CodeAt.sub codeAt_ps 88 1 (by decide)) u1 hpc1 trivial
  set w := psS88.res.st.toState u1 (psS88.res.pc.eval u1 + (pcP 88 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 89 := by simp only [hw, SymState.toState_pc, psS88.res, E.eval]; decide
  have hr2 : RegsPreserved [.x1] u1 w := SymState.regsPreserved psP88 u1 _
  have hm2 : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil psM88 u1 _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS88.res, RegFile.get, E.eval]; rw [hfr1.ra]
  have hret := Steps.of_ret codeAt_ps 89 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · intro hE
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' : i < 23136 := by unfold S_BYTES at hi; omega
    rw [readBuffer_getLsbD _ 80 S_BYTES i hi, getLsbD_encodeSig p i hi]
    have hbit := sig_getByte_bit (w.setPC (w.getReg .x1 &&& ~~~1#64)) (k := i / 8) (r := i % 8) (by omega)
      (Nat.mod_lt _ (by norm_num))
    rw [hbit, MachineState.getMem_setPC, hm2, show i / 8 / 8 = i / 64 by omega, hb1 (i / 64) (by omega)]
    have := hwb hE i (by omega); unfold WbufBit at this
    rw [show i / 8 % 8 * 8 + i % 8 = i % 64 by omega, this]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases e1 : r = .x1
    · subst e1; exact hw1
    · rw [hr2 r (by simp [e1])]
      apply hfr1.regs r
      show r ∉ Reg.x1 :: packSigClob
      simp only [List.mem_cons, not_or]
      exact ⟨e1, hr⟩
  · intro a ha; rw [MachineState.getMem_setPC, hm2]
    exact hfr1.mem a (fun rng hrng => ha rng (List.mem_append_left _ hrng))

/-! ### `pack_sig` ↔ `encodeSig` -/

def PS_STEPS : Nat := 67957
def PS_CYCLES : Nat := 88945

/-- **`pack_sig` run** on any wire nodes with in-range counters: returns to `ra` after exactly `PS_STEPS` steps /
    `PS_CYCLES` cycles, and (for an encodable `p`) leaves `readBuffer t 80 2892 = encodeSig p`. -/
theorem packSig_run (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hc : PsCtrsOK p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (Encodable p → readBuffer t 80 S_BYTES = encodeSig p) ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t := by
  obtain ⟨t0, hs0, hpc0, h9, h18, hz0, hfr0⟩ := ps_q0 s (by rw [hpc]; decide)
  obtain ⟨t1, hs1, hpc1, h18', hli1, hwd1, hfr1⟩ := ps_q1 s p hc hnarr t0 hpc0 h9 h18 hz0 hfr0
  obtain ⟨t2, hs2, hpc2, h9'', h18'', hli2, hwd2, hfr2⟩ := ps_q2 s p hc hnarr ht t1 hpc1 h18' hli1 hwd1 hfr1
  obtain ⟨t3, hs3, hpc3, h18c, hli3, hwd3, hfr3⟩ := ps_q3 s p hc ht hctrs t2 hpc2 h9'' h18'' hli2 hwd2 hfr2
  obtain ⟨t4, hs4, hpc4, h6, h18d, hwb4, hfr4⟩ := ps_q4 s p t3 hpc3 h18c hli3 hwd3 hfr3
  obtain ⟨t, hs5, hpc5, hbuf, hregs, hmem⟩ := ps_q5 s p t4 hpc4 h6 h18d hwb4 hfr4
  exact ⟨t, Steps.of_eq (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5) rfl rfl, hpc5, hbuf,
    hregs, hmem⟩

/-- **`pack_sig` spec** (sign image, called with `ra`): with the `181` wire nodes of an encodable `p` in `NARR`
    (`NarrSigAtSign`: full Merkle `a0` on carried `auth[l][0]` slots), its counters at `CTRS[1..4]` and
    `HT_PARAMS` initialised, `pack_sig` returns to `ra` with `readBuffer t 80 2892 = encodeSig p` in exactly
    `67,957` steps / `88,945` cycles. Only `psMem sp` (`SIG` dwords `[80, 2984)`, `[LIMBS, WBUF_END)`; no stack
    slot is written) and `packSigClob` change. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t := by
  obtain ⟨t, hs, hpc', hbuf, hregs, hmem⟩ := packSig_run s hpc p (psCtrsOK_of hp) hnarr hctrs ht
  exact ⟨t, hs, hpc', hbuf hp, hregs, hmem⟩

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
