import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SelGammaData
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.SelExpand

/-!
# `sel_gamma`: rebuild the D180 select table from an Elias-gamma gap stream (`SelGamma.lean`)

The sign and verify images carry the `600`-B stream `selGammaData` (`gamma(gap + 1)` per table entry, read LSB
first from little-endian dwords) in place of the `4,600`-B select table. `32` instructions, run once at entry,
write halfword `k` of the table (`= d180Sel k`) at `0xffe800 + 2k` and set `sp = 0xffe800`:

    lui t1, 0xfff ; addi t1, t1, -2048 ; lui a2, 0x1000 ; addi a2, a2, -1544 ; li t0, -1 ; li t6, 0
    gap:  li t3, -1
    z:    addi t3, t3, 1 ; jal t5, rb ; beqz t4, z
          li a3, 1 ; j vchk
    vl:   jal t5, rb ; add a3, a3, a3 ; add a3, a3, t4 ; addi t3, t3, -1
    vchk: bnez t3, vl
          add t0, t0, a3 ; sh t0, 0(t1) ; addi t1, t1, 2 ; bne t1, a2, gap
          lui sp, 0xfff ; addi sp, sp, -2048 ; j init_tables
    rb:   srli t4, t6, 6 ; slli t4, t4, 3 ; add t4, t4, sp ; ld t4, 0(t4) ; srl t4, t4, t6 ; andi t4, t4, 1
          addi t6, t6, 1 ; jalr zero, 0(t5)

`rb` is branchless: `t4 = ` bit `t6` of the stream (dword `t6 / 64` at `sp + 8 (t6 / 64)`), `t6 += 1`, `9` steps
per call. An entry with `N` leading zeros takes `19 + 24 N` steps; `73,132` in all (`+ 1` for `j init_tables`).

Model: `gbit i` is stream bit `i`, `gz` counts zeros, `gv` reads bits MSB first, `gTab k acc i` lists the next `k`
positions; `gTab_eq` (`decide +kernel`) says `gTab 2300 0 0` is the select table.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SelGamma

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SelExpand

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Code -/

/-- The `23` words before `j init_tables`. -/
def sgA : List (BitVec 32) := [
  0x00fff337#32, 0x80030313#32, 0x01000637#32, 0x9f860613#32, 0xfff00293#32, 0x00000f93#32,
  0xfff00e13#32, 0x001e0e13#32, 0x04000f6f#32, 0xfe0e8ce3#32, 0x00100693#32, 0x0140006f#32,
  0x03000f6f#32, 0x00d686b3#32, 0x01d686b3#32, 0xfffe0e13#32, 0xfe0e18e3#32, 0x00d282b3#32,
  0x00531023#32, 0x00230313#32, 0xfcc314e3#32, 0x00fff137#32, 0x80010113#32]

/-- The bit reader `rb` (after `j init_tables`, at `+96`). -/
def sgB : List (BitVec 32) := [
  0x006fde93#32, 0x003e9e93#32, 0x002e8eb3#32, 0x000ebe83#32, 0x01fedeb3#32, 0x001efe93#32,
  0x001f8f93#32, 0x000f0067#32]

theorem sgA_len : sgA.length = 23 := rfl
theorem sgB_len : sgB.length = 8 := rfl

/-! ### Functional model -/

/-- The stream as a little-endian number (`600` B). -/
def gS : Nat := 0x286041eb070a02c101604f710376b515bb5ebc8d76bd7ae440ed6a2b575ebc8ffd7af5e23faf5ebd7aa0f58385015b40243b5eba8ddaf5eb91024d616aebd7a67febd7af54ff5ebd7affe0ef425aebd7a67fffaf5ea9fff6926be4d7cca69ae4f700740086bec9cddaf5f7640648ddaf5f33554b96af54fffd7effe47c0c66df2f5eb45d2694ffafa4d29a77ffbd93493ff9a0276467fffffac9fffd26bffe934a69dff268c6524fe8c6534274d01be4a030c76bec9cddaf5eb249018104bd7da6b92e445ebdffffbdfff4a0a868cad29a7d91749a309ffd268ca49ffda534d2bf960633e95397af9749a309ff21346329fc9a319493fa3194d3792b523356bafb4fffffffeff5934efff49a32927f93463194fd18c6509d8c6539d5024376be656ed7ac481daf995abaf5e99f5d7af5c481df334aebd7ad3fd7deffc9fff64a7fc9383df69ae924fd7cba4d2927ff49a32927f9346534effd07b269ae92493ff884d194ff2528c653fd28c6329fa318ca13d36919cb5d7da7febafebeda9a329fea0ca7f106329fd0c628f46329cfffffd64fffffffd7fd93493ffa4d18ca7fa18c653fa18c51b18cb1632923f1056ba67ffd7ad3fffffd69fffebd7aa7a067ffff5a7ffffff93ffffffffffff264d7f7d06ffff5f7ffff5ffff924d3bffd268ca49fe4d194d24ffc19fff5ebeffffebffae919493fe42318ca7fa518c653f463194a6956bccffffeb27ffff5ffd748c653fc863194af106319cc318a3631963ffffebeffffffff5d23194ffe18c62fd067348314661962c678ffffffffffd924f7fe218c652bf4182230d14858b19e1810

/-- Stream dword `j`. -/
def gdw (j : Nat) : Nat := (gS >>> (64 * j)) % 2 ^ 64

/-- Stream bit `i` (bit `i % 64` of dword `i / 64`). -/
def gbit (i : Nat) : Nat := (gdw (i / 64) / 2 ^ (i % 64)) % 2

/-- Zero bits from position `i` before the next one-bit (fuel `f`). -/
def gz : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, i => if gbit i = 1 then 0 else gz f (i + 1) + 1

/-- Shift `m` bits from position `i` into `a`, MSB first. -/
def gv : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | m + 1, a, i => gv m (2 * a + gbit i) (i + 1)

/-- Leading zeros, gap value (`= gap + 1`) and next position of the entry at bit `i`. -/
def gN (i : Nat) : Nat := gz 64 i
def gV (i : Nat) : Nat := gv (gN i) 1 (i + gN i + 1)
def gI (i : Nat) : Nat := i + 2 * gN i + 1

/-- The next `k` table entries from bit `i`, `acc` = previous entry `+ 1`. -/
def gTab : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, acc, i => (acc + gV i - 1) :: gTab k (acc + gV i) (gI i)

/-- Steps of the next `k` entries (`19 + 24 N` each). -/
def gStp : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => (19 + 24 * gN i) + gStp k (gI i)

/-- Side conditions of the next `k` entries: a one-bit within `64`, bits in range, entries below `2^16`. -/
def gOk : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, acc, i => decide (gN i < 64) && decide (gI i ≤ 4800) && decide (acc + gV i ≤ 2 ^ 16) &&
      gOk k (acc + gV i) (gI i)

set_option maxRecDepth 100000 in
/-- **The data fact**: decoding the stream gives the D180 select table. -/
theorem gTab_eq : gTab 2300 0 0 = (List.range 2300).map d180SelN := by decide +kernel

set_option maxRecDepth 100000 in
theorem gOk_all : gOk 2300 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem gStp_val : gStp 2300 0 = 73124 := by decide +kernel

/-- Total `sel_gamma` steps (= cycles), without `j init_tables`. -/
def SG_STEPS : Nat := 73132

theorem gdw_lt (j : Nat) : gdw j < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem gbit_cases (i : Nat) : gbit i = 0 ∨ gbit i = 1 := by
  unfold gbit; exact Nat.mod_two_eq_zero_or_one _

theorem gv_ge : ∀ (m a i : Nat), a ≤ gv m a i
  | 0, a, i => le_refl a
  | m + 1, a, i => by
    show a ≤ gv m (2 * a + gbit i) (i + 1)
    exact le_trans (by omega) (gv_ge m (2 * a + gbit i) (i + 1))

/-! ### The loaded stream -/

/-- The `75` stream dwords `gdw j` at `mb + 8j`. -/
def DataAt (mb : Word) (s : MachineState) : Prop :=
  ∀ j < 75, s.getMem (mb + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (gdw j)

theorem DataAt.of_memEq {mb : Word} {s t : MachineState} (h : DataAt mb s) (hm : ∀ a, t.getMem a = s.getMem a) :
    DataAt mb t := fun j hj => (hm _).trans (h j hj)

/-- The `75` loaded stream dwords are the `gdw j`. -/
theorem selGamma_chunks : ∀ j < 75,
    bytesToWordLE ((selGammaData.drop (8 * j)).take 8) = BitVec.ofNat 64 (gdw j) := by
  decide +kernel

/-- Splitting a loaded byte stream at a dword boundary: writing `A ++ B` is writing `A`, then `B` at `A.length`. -/
theorem writeBytesAsWords_append (s : MachineState) (base : Word) (A B : List (BitVec 8))
    (hA : A.length % 8 = 0) :
    s.writeBytesAsWords base (A ++ B) =
      (s.writeBytesAsWords base A).writeBytesAsWords (base + BitVec.ofNat 64 A.length) B := by
  induction A using WellFounded.induction (measure List.length).wf generalizing s base with
  | h A ih =>
    cases A with
    | nil =>
      have h0 : s.writeBytesAsWords base [] = s := by unfold MachineState.writeBytesAsWords; rfl
      rw [List.nil_append, show BitVec.ofNat 64 ([] : List (BitVec 8)).length = 0#64 from rfl, BitVec.add_zero, h0]
    | cons a A' =>
      have hlen : 8 ≤ (a :: A').length := by
        simp only [List.length_cons] at hA ⊢; omega
      have htake : ((a :: A') ++ B).take 8 = (a :: A').take 8 := List.take_append_of_le_length hlen
      have hdrop : ((a :: A') ++ B).drop 8 = (a :: A').drop 8 ++ B := List.drop_append_of_le_length hlen
      rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      rw [← List.cons_append, htake, hdrop,
        ih ((a :: A').drop 8) (show ((a :: A').drop 8).length < (a :: A').length by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega) _ _
          (by simp only [List.length_drop, List.length_cons] at hA ⊢; omega)]
      congr 1
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop, List.length_cons]
      have h8 : (8 : Word).toNat = 8 := rfl
      rw [h8]
      simp only [List.length_cons] at hlen
      omega

/-- Dword `k` of the second part `B` of a loaded `A ++ B` (`A` dword-aligned) sits at `A.length + 8k`. -/
theorem getMem_wbaw_chunk_append (k : Nat) (A B : List (BitVec 8)) (base : Word) (s : MachineState)
    (hA : A.length % 8 = 0) (hk : 8 * k < B.length) (hb : base.toNat + (A.length + B.length) + 8 < 2 ^ 64) :
    (s.writeBytesAsWords base (A ++ B)).getMem (base + BitVec.ofNat 64 (A.length + 8 * k)) =
      bytesToWordLE ((B.drop (8 * k)).take 8) := by
  have he : A.length + 8 * k = 8 * (A.length / 8 + k) := by omega
  rw [he, getMem_wbaw_chunk (A.length / 8 + k) (A ++ B) base s (by rw [List.length_append]; omega)
    (by rw [List.length_append]; exact hb), ← he, List.drop_append, List.drop_of_length_le (by omega),
    List.nil_append, Nat.add_sub_cancel_left]

/-- The stream as a prefix of the loaded data: the `75` stream dwords are the `gdw j` at `mb + 8j`. -/
theorem gamma_loaded_prefix (s : MachineState) (mb : Word) (data : List (BitVec 8)) (hpre : selGammaData <+: data)
    (hmb : mb.toNat + data.length + 8 < 2 ^ 64) :
    DataAt mb (s.writeBytesAsWords mb data) := by
  obtain ⟨rest, rfl⟩ := hpre
  intro j hj
  have hlen : (selGammaData ++ rest).length = 600 + rest.length := by
    rw [List.length_append, selGammaData_length]
  rw [getMem_wbaw_chunk j _ mb s (by rw [hlen]; omega) hmb,
    List.drop_append_of_le_length (by rw [selGammaData_length]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, selGammaData_length]; omega)]
  exact selGamma_chunks j hj

/-- `selGammaData` loaded at `mb` holds `gdw j` at `mb + 8j`. -/
theorem gamma_loaded (s : MachineState) (mb : Word) (hmb : mb.toNat + 600 + 8 < 2 ^ 64) :
    DataAt mb (s.writeBytesAsWords mb selGammaData) :=
  gamma_loaded_prefix s mb selGammaData (List.prefix_refl _) (by rw [selGammaData_length]; exact hmb)

/-! ### Bit-vector helpers -/

private theorem bv_and1 {y : Nat} (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 y &&& 1#64 = BitVec.ofNat 64 (y % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : Word).toNat = 1 := rfl
  rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (by omega : y % 2 < 2 ^ 64)]

private theorem bv_and_not1_even' {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false (by omega)]; rfl
  · simp [hi0]

private theorem rb_addr (mb : Word) (i : Nat) (hi : i < 4800) :
    ((BitVec.ofNat 64 i >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64)) + mb =
      mb + BitVec.ofNat 64 (8 * (i / 64)) := by
  rw [show ((6#64 : Word).toNat % 64) = 6 from rfl, show ((3#64 : Word).toNat % 64) = 3 from rfl,
    bv_ofNat_shr (by omega), bv_ofNat_shl, BitVec.add_comm]
  congr 2
  rw [show (2 : Nat) ^ 6 = 64 from rfl, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]

private theorem rb_bit (i : Nat) (hi : i < 4800) :
    (BitVec.ofNat 64 (gdw (i / 64)) >>> ((BitVec.ofNat 64 i).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (gbit i) := by
  rw [bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), bv_ofNat_shr (gdw_lt _),
    bv_and1 (lt_of_le_of_lt (Nat.div_le_self _ _) (gdw_lt _))]
  rfl

private theorem bv_dbl (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (2 * a + b) := by
  rw [bv_ofNat_add, bv_ofNat_add]; congr 1; omega

private theorem acc_step {x : Word} {acc v : Nat} (h : x + 1#64 = BitVec.ofNat 64 acc) (hv : 1 ≤ v)
    (hb : acc + v ≤ 2 ^ 16) : x + BitVec.ofNat 64 v = BitVec.ofNat 64 (acc + v - 1) := by
  bv_omega

private theorem tb_step (n : Nat) (hn : n < 2300) :
    TB + BitVec.ofNat 64 (2 * n) + 2#64 = TB + BitVec.ofNat 64 (2 * (n + 1)) := by
  unfold TB; bv_omega

private theorem rp_trans {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) : RegsPreserved c s u :=
  h₁.trans h₂ (fun _ h => h) (fun _ h => h)

/-! ### Single steps outside the symbolic blocks -/

private theorem step_jal30 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x30 off))) :
    Steps image s 1 1 ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x30 off)) =
      some ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem step_jr30 {image : Image} {s : MachineState}
    (hf : fetch image s = some (.base (.JALR .x0 .x30 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg .x30 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 .x30 0#12)) =
      some (s.setPC (s.getReg .x30 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem step_j0' {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  exact Steps.step hf hs (Steps.refl _)

private theorem decode_ld29 : decodeInstruction 0x000ebe83#32 = some (.base (.LD .x29 .x29 0#12)) := rfl
private theorem decode_jr30 : decodeInstruction 0x000f0067#32 = some (.base (.JALR .x0 .x30 0#12)) := rfl
private theorem decode_call8 : decodeInstruction 0x04000f6f#32 = some (.base (.JAL .x30 64#21)) := rfl
private theorem decode_call12 : decodeInstruction 0x03000f6f#32 = some (.base (.JAL .x30 48#21)) := rfl
private theorem decode_sh65 : decodeInstruction 0x00531023#32 = some (.base (.SH .x6 .x5 0#12)) := rfl
private theorem hse0 : signExtend12 0#12 = 0#64 := rfl

/-! ### Basic blocks -/

private def sgBlkPro : List (BitVec 32) := (sgA.drop 0).take 6
private def sgBlkGap : List (BitVec 32) := (sgA.drop 6).take 1
private def sgBlkZ1  : List (BitVec 32) := (sgA.drop 7).take 1
private def sgBlkZ2  : List (BitVec 32) := (sgA.drop 9).take 1
private def sgBlkV0  : List (BitVec 32) := (sgA.drop 10).take 2
private def sgBlkV1  : List (BitVec 32) := (sgA.drop 13).take 3
private def sgBlkV2  : List (BitVec 32) := (sgA.drop 16).take 1
private def sgBlkP1  : List (BitVec 32) := (sgA.drop 17).take 1
private def sgBlkP2  : List (BitVec 32) := (sgA.drop 19).take 2
private def sgBlkEpi : List (BitVec 32) := (sgA.drop 21).take 2
private def sgBlkR1  : List (BitVec 32) := (sgB.drop 0).take 3
private def sgBlkR2  : List (BitVec 32) := (sgB.drop 4).take 3

shrincs_block sgSymPro := symRun {} sgBlkPro 0x1000#64 8
shrincs_block sgSymGap := symRun {} sgBlkGap 0x1000#64 3
shrincs_block sgSymZ1 := symRun {} sgBlkZ1 0x1000#64 3
shrincs_block sgSymZ2 := symRun {} sgBlkZ2 0x1000#64 3
shrincs_block sgSymV0 := symRun {} sgBlkV0 0x1000#64 4
shrincs_block sgSymV1 := symRun {} sgBlkV1 0x1000#64 5
shrincs_block sgSymV2 := symRun {} sgBlkV2 0x1000#64 3
shrincs_block sgSymP1 := symRun {} sgBlkP1 0x1000#64 3
shrincs_block sgSymP2 := symRun {} sgBlkP2 0x1000#64 4
shrincs_block sgSymEpi := symRun {} sgBlkEpi 0x1000#64 4
shrincs_block sgSymR1 := symRun {} sgBlkR1 0x1000#64 5
shrincs_block sgSymR2 := symRun {} sgBlkR2 0x1000#64 5

private theorem sgIndepPro : allPcIndep sgBlkPro = true := rfl
private theorem sgIndepGap : allPcIndep sgBlkGap = true := rfl
private theorem sgIndepZ1 : allPcIndep sgBlkZ1 = true := rfl
private theorem sgIndepZ2 : allPcIndep sgBlkZ2 = true := rfl
private theorem sgIndepV0 : allPcIndep sgBlkV0 = true := rfl
private theorem sgIndepV1 : allPcIndep sgBlkV1 = true := rfl
private theorem sgIndepV2 : allPcIndep sgBlkV2 = true := rfl
private theorem sgIndepP1 : allPcIndep sgBlkP1 = true := rfl
private theorem sgIndepP2 : allPcIndep sgBlkP2 = true := rfl
private theorem sgIndepEpi : allPcIndep sgBlkEpi = true := rfl
private theorem sgIndepR1 : allPcIndep sgBlkR1 = true := rfl
private theorem sgIndepR2 : allPcIndep sgBlkR2 = true := rfl

private theorem sgPresPro : regFilePreserved [.x5, .x6, .x12, .x31] sgSymPro.res.st.regs = true := rfl
private theorem sgPresGap : regFilePreserved [.x28] sgSymGap.res.st.regs = true := rfl
private theorem sgPresZ1 : regFilePreserved [.x28] sgSymZ1.res.st.regs = true := rfl
private theorem sgPresZ2 : regFilePreserved [] sgSymZ2.res.st.regs = true := rfl
private theorem sgPresV0 : regFilePreserved [.x13] sgSymV0.res.st.regs = true := rfl
private theorem sgPresV1 : regFilePreserved [.x13, .x28] sgSymV1.res.st.regs = true := rfl
private theorem sgPresV2 : regFilePreserved [] sgSymV2.res.st.regs = true := rfl
private theorem sgPresP1 : regFilePreserved [.x5] sgSymP1.res.st.regs = true := rfl
private theorem sgPresP2 : regFilePreserved [.x6] sgSymP2.res.st.regs = true := rfl
private theorem sgPresEpi : regFilePreserved [.x2] sgSymEpi.res.st.regs = true := rfl
private theorem sgPresR1 : regFilePreserved [.x29] sgSymR1.res.st.regs = true := rfl
private theorem sgPresR2 : regFilePreserved [.x29, .x31] sgSymR2.res.st.regs = true := rfl

private theorem sgMemPro : sgSymPro.res.st.mem = [] := rfl
private theorem sgMemGap : sgSymGap.res.st.mem = [] := rfl
private theorem sgMemZ1 : sgSymZ1.res.st.mem = [] := rfl
private theorem sgMemZ2 : sgSymZ2.res.st.mem = [] := rfl
private theorem sgMemV0 : sgSymV0.res.st.mem = [] := rfl
private theorem sgMemV1 : sgSymV1.res.st.mem = [] := rfl
private theorem sgMemV2 : sgSymV2.res.st.mem = [] := rfl
private theorem sgMemP1 : sgSymP1.res.st.mem = [] := rfl
private theorem sgMemP2 : sgSymP2.res.st.mem = [] := rfl
private theorem sgMemEpi : sgSymEpi.res.st.mem = [] := rfl
private theorem sgMemR1 : sgSymR1.res.st.mem = [] := rfl
private theorem sgMemR2 : sgSymR2.res.st.mem = [] := rfl

/-! ### The bit reader -/

/-- **`rb`**: `t4 = gbit i`, `t6 = i + 1`, return to `t5`; `8` steps, only `t4, t6` written, no memory written. -/
theorem rb_spec {image : Image} {rb : Word} (hB : CodeAt image rb sgB)
    (mb : Word) (hmb : mb.toNat + 600 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0)
    (i : Nat) (hi : i < 4800) (u : MachineState) (hpc : u.pc = rb)
    (h2 : u.getReg .x2 = mb) (h31 : u.getReg .x31 = BitVec.ofNat 64 i) (hD : DataAt mb u) :
    ∃ w : MachineState, Steps image u 8 8 w ∧ w.pc = u.getReg .x30 &&& ~~~1#64 ∧
      w.getReg .x29 = BitVec.ofNat 64 (gbit i) ∧ w.getReg .x31 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved [.x29, .x31] u w ∧ (∀ a, w.getMem a = u.getMem a) := by
  -- srli t4, t6, 6 ; slli t4, t4, 3 ; add t4, t4, sp
  have hsub1 : CodeAt image rb sgBlkR1 := by
    have := CodeAt.sub hB 0 3 (by decide); simpa [sgBlkR1] using this
  have hst1 := symRun_reloc sgSymR1 sgIndepR1 hsub1 u hpc trivial
  set u1 := sgSymR1.res.st.toState u (sgSymR1.res.pc.eval u + (rb - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x29] u u1 := SymState.regsPreserved sgPresR1 u _
  have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil sgMemR1 u _
  have hpc1 : u1.pc = rb + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu1, SymState.toState_pc, sgSymR1.res, E.eval]; bv_omega
  have hj : i / 64 < 75 := by omega
  have haddr : u1.getReg .x29 = mb + BitVec.ofNat 64 (8 * (i / 64)) := by
    simp only [hu1, SymState.toState_getReg, sgSymR1.res, RegFile.get, E.eval, BinOp.eval, h31, h2]
    exact rb_addr mb i hi
  -- ld t4, 0(t4)
  have hmbj : (mb + BitVec.ofNat 64 (8 * (i / 64))).toNat = mb.toNat + 8 * (i / 64) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmb; omega
  have hld : sgB[3]? = some 0x000ebe83#32 := rfl
  have hf2 : fetch image u1 = some (.base (.LD .x29 .x29 0#12)) := by
    rw [CodeAt.fetch_at hB 3 _ hld u1 hpc1, decode_ld29]
  have hv2 : accessValid (u1.getReg .x29 + signExtend12 0#12) 8 = true := by
    rw [haddr, hse0, BitVec.add_zero]
    apply accessValid_of_nat
    · rw [hmbj]; omega
    · rw [hmbj]; omega
  have hst2 := Steps.of_ld' hf2 hv2
  set u2 := (u1.setReg .x29 (u1.getMem (u1.getReg .x29 + signExtend12 0#12))).setPC (u1.pc + 4#64) with hu2
  have hr2 : RegsPreserved [.x29] u1 u2 :=
    (setReg_regsPreserved (by decide) u1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 (gdw (i / 64)) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hse0, BitVec.add_zero,
      hm1]
    exact hD _ hj
  have hu2_31 : u2.getReg .x31 = BitVec.ofNat 64 i := by
    rw [hr2 .x31 (by decide), hr1 .x31 (by decide), h31]
  have hpc2 : u2.pc = rb + 16#64 := by
    rw [hu2]; show u1.pc + 4#64 = _; rw [hpc1]; bv_omega
  -- srl t4, t4, t6 ; andi t4, t4, 1 ; addi t6, t6, 1
  have hsub3 : CodeAt image (rb + 16#64) sgBlkR2 := CodeAt.sub hB 4 3 (by decide)
  have hst3 := symRun_reloc sgSymR2 sgIndepR2 hsub3 u2 hpc2 trivial
  set u3 := sgSymR2.res.st.toState u2 (sgSymR2.res.pc.eval u2 + (rb + 16#64 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x29, .x31] u2 u3 := SymState.regsPreserved sgPresR2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil sgMemR2 u2 _
  have hpc3 : u3.pc = rb + BitVec.ofNat 64 (4 * 7) := by
    simp only [hu3, SymState.toState_pc, sgSymR2.res, E.eval]; bv_omega
  have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 (gbit i) := by
    simp only [hu3, SymState.toState_getReg, sgSymR2.res, RegFile.get, E.eval, BinOp.eval, hu2_29, hu2_31]
    exact rb_bit i hi
  have hu3_31 : u3.getReg .x31 = BitVec.ofNat 64 (i + 1) := by
    simp only [hu3, SymState.toState_getReg, sgSymR2.res, RegFile.get, E.eval, BinOp.eval, hu2_31]
    exact bv_ofNat_add i 1
  -- jalr zero, 0(t5)
  have hjr : sgB[7]? = some 0x000f0067#32 := rfl
  have hf4 : fetch image u3 = some (.base (.JALR .x0 .x30 0#12)) := by
    rw [CodeAt.fetch_at hB 7 _ hjr u3 hpc3, decode_jr30]
  have hst4 := step_jr30 hf4
  have hu3_30 : u3.getReg .x30 = u.getReg .x30 := by
    rw [hr3 .x30 (by decide), hr2 .x30 (by decide), hr1 .x30 (by decide)]
  refine ⟨u3.setPC (u3.getReg .x30 &&& ~~~1#64), Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4)
    rfl rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · show u3.getReg .x30 &&& ~~~1#64 = _; rw [hu3_30]
  · rw [MachineState.getReg_setPC]; exact hu3_29
  · rw [MachineState.getReg_setPC]; exact hu3_31
  · exact rp_trans (rp_trans (rp_trans (hr1.mono (by decide)) (hr2.mono (by decide))) hr3)
      (setPC_regsPreserved _ _ _)
  · intro a; rw [MachineState.getMem_setPC, hm3, hm2, hm1]

/-- A `jal t5, rb` at word `idx`: `9` steps back to `idx + 1` with `t4 = gbit i`, `t6 = i + 1`. -/
private theorem call_rb {image : Image} {base : Word} (hA : CodeAt image base sgA)
    (hB : CodeAt image (base + 96#64) sgB) (idx : Nat) (w32 : BitVec 32) (off : BitVec 21)
    (hw : sgA[idx]? = some w32) (hdec : decodeInstruction w32 = some (.base (.JAL .x30 off)))
    (hoff : BitVec.ofNat 64 (4 * idx) + signExtend21 off = 96#64)
    (mb : Word) (hmb : mb.toNat + 600 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0)
    (i : Nat) (hi : i < 4800) (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (h2 : u.getReg .x2 = mb) (h31 : u.getReg .x31 = BitVec.ofNat 64 i) (hD : DataAt mb u) :
    ∃ w : MachineState, Steps image u 9 9 w ∧ w.pc = base + BitVec.ofNat 64 (4 * idx + 4) ∧
      w.getReg .x29 = BitVec.ofNat 64 (gbit i) ∧ w.getReg .x31 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved [.x29, .x30, .x31] u w ∧ (∀ a, w.getMem a = u.getMem a) := by
  have hf : fetch image u = some (.base (.JAL .x30 off)) := by
    rw [CodeAt.fetch_at hA idx _ hw u hpc, hdec]
  have hst1 := step_jal30 hf
  set u1 := (u.setReg .x30 (u.pc + 4#64)).setPC (u.pc + signExtend21 off) with hu1
  have hpc1 : u1.pc = base + 96#64 := by
    show u.pc + signExtend21 off = _
    rw [hpc, BitVec.add_assoc, hoff]
  have hr1 : RegsPreserved [.x30] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨w, hst, hpcw, hw29, hw31, hrw, hmw⟩ := rb_spec hB mb hmb hmb8 i hi u1 hpc1
    (by rw [hr1 .x2 (by decide), h2]) (by rw [hr1 .x31 (by decide), h31]) (hD.of_memEq hm1)
  have hx30 : u1.getReg .x30 = base + BitVec.ofNat 64 (4 * idx + 4) := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc, BitVec.add_assoc]
    congr 1
    exact bv_ofNat_add _ _
  refine ⟨w, Steps.of_eq (hst1.trans hst) rfl rfl, ?_, hw29, hw31, ?_, fun a => (hmw a).trans (hm1 a)⟩
  · rw [hpcw, hx30]
    apply bv_and_not1_even'
    have h4 := hA.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact rp_trans (hr1.mono (by decide)) (hrw.mono (by decide))

private theorem hoff8 : BitVec.ofNat 64 (4 * 8) + signExtend21 64#21 = 96#64 := by decide
private theorem hoff12 : BitVec.ofNat 64 (4 * 12) + signExtend21 48#21 = 96#64 := by decide

/-! ### The zero run (`z: addi t3, t3, 1 ; jal t5, rb ; beqz t4, z`) -/

private theorem zloop {image : Image} {base : Word} (hA : CodeAt image base sgA)
    (hB : CodeAt image (base + 96#64) sgB) (mb : Word) (hmb : mb.toNat + 600 ≤ MEMORY_BYTES)
    (hmb8 : mb.toNat % 8 = 0) :
    ∀ (f i c : Nat) (u : MachineState), gz f i < f → i + gz f i < 4800 →
      u.pc = base + 28#64 → u.getReg .x28 + 1#64 = BitVec.ofNat 64 c → u.getReg .x31 = BitVec.ofNat 64 i →
      u.getReg .x2 = mb → DataAt mb u →
      ∃ w : MachineState, Steps image u (11 * (gz f i + 1)) (11 * (gz f i + 1)) w ∧ w.pc = base + 40#64 ∧
        w.getReg .x28 = BitVec.ofNat 64 (c + gz f i) ∧ w.getReg .x31 = BitVec.ofNat 64 (i + gz f i + 1) ∧
        w.getReg .x2 = mb ∧ RegsPreserved [.x28, .x29, .x30, .x31] u w ∧ (∀ a, w.getMem a = u.getMem a) := by
  intro f
  induction f with
  | zero => intro i c u hz; simp [gz] at hz
  | succ f ih =>
    intro i c u hz hi hpc h28 h31 h2 hD
    -- addi t3, t3, 1
    have hsub1 : CodeAt image (base + 28#64) sgBlkZ1 := CodeAt.sub hA 7 1 (by decide)
    have hst1 := symRun_reloc sgSymZ1 sgIndepZ1 hsub1 u hpc trivial
    set u1 := sgSymZ1.res.st.toState u (sgSymZ1.res.pc.eval u + (base + 28#64 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x28] u u1 := SymState.regsPreserved sgPresZ1 u _
    have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil sgMemZ1 u _
    have hpc1 : u1.pc = base + 32#64 := by
      simp only [hu1, SymState.toState_pc, sgSymZ1.res, E.eval]; bv_omega
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 c := by
      simp only [hu1, SymState.toState_getReg, sgSymZ1.res, RegFile.get, E.eval, BinOp.eval]; exact h28
    -- jal t5, rb
    obtain ⟨u2, hst2, hpc2, hu2_29, hu2_31, hr2, hm2⟩ :=
      call_rb hA hB 8 0x04000f6f#32 64#21 rfl decode_call8 hoff8 mb hmb hmb8 i (by omega) u1 hpc1
        (by rw [hr1 .x2 (by decide), h2]) (by rw [hr1 .x31 (by decide), h31]) (hD.of_memEq hm1)
    -- beqz t4, z
    have hsub3 : CodeAt image (base + 36#64) sgBlkZ2 := CodeAt.sub hA 9 1 (by decide)
    have hst3 := symRun_reloc sgSymZ2 sgIndepZ2 hsub3 u2 (hpc2.trans rfl) trivial
    set u3 := sgSymZ2.res.st.toState u2 (sgSymZ2.res.pc.eval u2 + (base + 36#64 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved sgPresZ2 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil sgMemZ2 u2 _
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 c := by
      rw [hr3 .x28 (by simp), hr2 .x28 (by decide), hu1_28]
    have hu3_31 : u3.getReg .x31 = BitVec.ofNat 64 (i + 1) := by rw [hr3 .x31 (by simp), hu2_31]
    have hu3_2 : u3.getReg .x2 = mb := by
      rw [hr3 .x2 (by simp), hr2 .x2 (by decide), hr1 .x2 (by decide), h2]
    have hr13 : RegsPreserved [.x28, .x29, .x30, .x31] u u3 :=
      rp_trans (rp_trans (hr1.mono (by decide)) (hr2.mono (by decide))) (hr3.mono (by simp))
    have hm13 : ∀ a, u3.getMem a = u.getMem a := fun a => by rw [hm3, hm2, hm1]
    rcases gbit_cases i with hb | hb
    · -- a zero bit: loop
      have hc : (BitVec.ofNat 64 0 == 0#64) = true := by decide
      have hpc3 : u3.pc = base + 28#64 := by
        simp only [hu3, SymState.toState_pc, sgSymZ2.res, E.eval, CmpOp.eval, hu2_29, hb, hc, if_true]
        bv_omega
      have hz' : gz (f + 1) i = gz f (i + 1) + 1 := by simp [gz, hb]
      rw [hz'] at hz hi
      obtain ⟨w, hst, hpcw, hw28, hw31, hw2, hrw, hmw⟩ :=
        ih (i + 1) (c + 1) u3 (by omega) (by omega) hpc3 (by rw [hu3_28]; exact bv_ofNat_add c 1) hu3_31
          hu3_2 (hD.of_memEq hm13)
      refine ⟨w, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst)
        (by simp only [sgSymZ1.res, sgSymZ2.res, hz'] <;> omega)
        (by simp only [sgSymZ1.res, sgSymZ2.res, hz'] <;> omega), hpcw, ?_, ?_, hw2, rp_trans hr13 hrw,
        fun a => (hmw a).trans (hm13 a)⟩
      · rw [hw28, hz']; congr 1; omega
      · rw [hw31, hz']; congr 1; omega
    · -- a one bit: done
      have hc : (BitVec.ofNat 64 1 == 0#64) = false := by decide
      have hpc3 : u3.pc = base + 40#64 := by
        simp only [hu3, SymState.toState_pc, sgSymZ2.res, E.eval, CmpOp.eval, hu2_29, hb, hc,
          Bool.false_eq_true, if_false]
        bv_omega
      have hz' : gz (f + 1) i = 0 := by simp [gz, hb]
      refine ⟨u3, Steps.of_eq ((hst1.trans hst2).trans hst3)
        (by simp only [sgSymZ1.res, sgSymZ2.res, hz'] <;> omega)
        (by simp only [sgSymZ1.res, sgSymZ2.res, hz'] <;> omega), hpc3, ?_, ?_, hu3_2, hr13, hm13⟩
      · rw [hu3_28, hz', Nat.add_zero]
      · rw [hu3_31, hz', Nat.add_zero]

/-! ### The value bits (`vchk: bnez t3, vl`; `vl: jal t5, rb ; add a3, a3, a3 ; add a3, a3, t4 ; addi t3, t3, -1`) -/

private theorem vloop {image : Image} {base : Word} (hA : CodeAt image base sgA)
    (hB : CodeAt image (base + 96#64) sgB) (mb : Word) (hmb : mb.toNat + 600 ≤ MEMORY_BYTES)
    (hmb8 : mb.toNat % 8 = 0) :
    ∀ (m a i : Nat) (u : MachineState), m < 64 → i + m ≤ 4800 →
      u.pc = base + 64#64 → u.getReg .x28 = BitVec.ofNat 64 m → u.getReg .x13 = BitVec.ofNat 64 a →
      u.getReg .x31 = BitVec.ofNat 64 i → u.getReg .x2 = mb → DataAt mb u →
      ∃ w : MachineState, Steps image u (13 * m + 1) (13 * m + 1) w ∧ w.pc = base + 68#64 ∧
        w.getReg .x13 = BitVec.ofNat 64 (gv m a i) ∧ w.getReg .x31 = BitVec.ofNat 64 (i + m) ∧
        w.getReg .x2 = mb ∧ RegsPreserved [.x13, .x28, .x29, .x30, .x31] u w ∧ (∀ a, w.getMem a = u.getMem a) := by
  intro m
  induction m with
  | zero =>
    intro a i u hm hi hpc h28 h13 h31 h2 hD
    have hsub1 : CodeAt image (base + 64#64) sgBlkV2 := CodeAt.sub hA 16 1 (by decide)
    have hst1 := symRun_reloc sgSymV2 sgIndepV2 hsub1 u hpc trivial
    set u1 := sgSymV2.res.st.toState u (sgSymV2.res.pc.eval u + (base + 64#64 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [] u u1 := SymState.regsPreserved sgPresV2 u _
    have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil sgMemV2 u _
    have hc : (BitVec.ofNat 64 0 != 0#64) = false := by decide
    refine ⟨u1, Steps.of_eq hst1 (by simp only [sgSymV2.res] <;> omega) (by simp only [sgSymV2.res] <;> omega),
      ?_, ?_, ?_, ?_, hr1.mono (by simp), hm1⟩
    · simp only [hu1, SymState.toState_pc, sgSymV2.res, E.eval, CmpOp.eval, h28, hc, Bool.false_eq_true, if_false]
      bv_omega
    · rw [hr1 .x13 (by simp), h13]; rfl
    · rw [hr1 .x31 (by simp), h31]; rfl
    · rw [hr1 .x2 (by simp), h2]
  | succ m ih =>
    intro a i u hm hi hpc h28 h13 h31 h2 hD
    -- bnez t3, vl (taken)
    have hsub1 : CodeAt image (base + 64#64) sgBlkV2 := CodeAt.sub hA 16 1 (by decide)
    have hst1 := symRun_reloc sgSymV2 sgIndepV2 hsub1 u hpc trivial
    set u1 := sgSymV2.res.st.toState u (sgSymV2.res.pc.eval u + (base + 64#64 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [] u u1 := SymState.regsPreserved sgPresV2 u _
    have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil sgMemV2 u _
    have hc : (BitVec.ofNat 64 (m + 1) != 0#64) = true := by
      rw [bne_iff_ne]; intro h
      have h' := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'
      exact Nat.succ_ne_zero m h'
    have hpc1 : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [hu1, SymState.toState_pc, sgSymV2.res, E.eval, CmpOp.eval, h28, hc, if_true]
      bv_omega
    -- jal t5, rb
    obtain ⟨u2, hst2, hpc2, hu2_29, hu2_31, hr2, hm2⟩ :=
      call_rb hA hB 12 0x03000f6f#32 48#21 rfl decode_call12 hoff12 mb hmb hmb8 i (by omega) u1 hpc1
        (by rw [hr1 .x2 (by simp), h2]) (by rw [hr1 .x31 (by simp), h31]) (hD.of_memEq hm1)
    -- add a3, a3, a3 ; add a3, a3, t4 ; addi t3, t3, -1
    have hsub3 : CodeAt image (base + 52#64) sgBlkV1 := CodeAt.sub hA 13 3 (by decide)
    have hst3 := symRun_reloc sgSymV1 sgIndepV1 hsub3 u2 (hpc2.trans rfl) trivial
    set u3 := sgSymV1.res.st.toState u2 (sgSymV1.res.pc.eval u2 + (base + 52#64 - 0x1000#64)) with hu3
    have hr3 : RegsPreserved [.x13, .x28] u2 u3 := SymState.regsPreserved sgPresV1 u2 _
    have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil sgMemV1 u2 _
    have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 a := by
      rw [hr2 .x13 (by decide), hr1 .x13 (by simp), h13]
    have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 (m + 1) := by
      rw [hr2 .x28 (by decide), hr1 .x28 (by simp), h28]
    have hpc3 : u3.pc = base + 64#64 := by
      simp only [hu3, SymState.toState_pc, sgSymV1.res, E.eval]; bv_omega
    have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 (2 * a + gbit i) := by
      simp only [hu3, SymState.toState_getReg, sgSymV1.res, RegFile.get, E.eval, BinOp.eval, hu2_13, hu2_29]
      exact bv_dbl a (gbit i)
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 m := by
      simp only [hu3, SymState.toState_getReg, sgSymV1.res, RegFile.get, E.eval, BinOp.eval, hu2_28]
      exact bv_ofNat_add_neg1 (by omega)
    have hu3_31 : u3.getReg .x31 = BitVec.ofNat 64 (i + 1) := by rw [hr3 .x31 (by decide), hu2_31]
    have hu3_2 : u3.getReg .x2 = mb := by
      rw [hr3 .x2 (by decide), hr2 .x2 (by decide), hr1 .x2 (by simp), h2]
    have hm13 : ∀ a, u3.getMem a = u.getMem a := fun a => by rw [hm3, hm2, hm1]
    obtain ⟨w, hst, hpcw, hw13, hw31, hw2, hrw, hmw⟩ :=
      ih (2 * a + gbit i) (i + 1) u3 (by omega) (by omega) hpc3 hu3_28 hu3_13 hu3_31 hu3_2 (hD.of_memEq hm13)
    refine ⟨w, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst)
      (by simp only [sgSymV2.res, sgSymV1.res] <;> omega) (by simp only [sgSymV2.res, sgSymV1.res] <;> omega),
      hpcw, ?_, ?_, hw2, ?_, fun a => (hmw a).trans (hm13 a)⟩
    · rw [hw13]; simp only [gv]
    · rw [hw31]; congr 1; omega
    · exact rp_trans (rp_trans (rp_trans (hr1.mono (by simp)) (hr2.mono (by decide))) (hr3.mono (by decide))) hrw

/-! ### One table entry (`gap .. bne t1, a2, gap`) -/

private theorem gentry {image : Image} {base : Word} (hA : CodeAt image base sgA)
    (hB : CodeAt image (base + 96#64) sgB) (mb : Word) (hmb : mb.toNat + 600 ≤ MEMORY_BYTES)
    (hmb8 : mb.toNat % 8 = 0) (acc i n v : Nat) (L : List Nat) (u : MachineState)
    (hn : gz 64 i = n) (hvv : gv n 1 (i + n + 1) = v) (hn64 : n < 64) (hI : i + 2 * n + 1 ≤ 4800)
    (hacc : acc + v ≤ 2 ^ 16) (hL : L.length < 2300)
    (hpc : u.pc = base + 24#64) (h5 : u.getReg .x5 + 1#64 = BitVec.ofNat 64 acc)
    (h6 : u.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length)) (h12 : u.getReg .x12 = 0xfff9f8#64)
    (h31 : u.getReg .x31 = BitVec.ofNat 64 i) (h2 : u.getReg .x2 = mb) (hD : DataAt mb u) (htab : TabAt L u) :
    ∃ w : MachineState, Steps image u (19 + 24 * n) (19 + 24 * n) w ∧
      w.pc = (if L.length + 1 = 2300 then base + 84#64 else base + 24#64) ∧
      w.getReg .x5 + 1#64 = BitVec.ofNat 64 (acc + v) ∧
      w.getReg .x6 = TB + BitVec.ofNat 64 (2 * (L.length + 1)) ∧ w.getReg .x12 = 0xfff9f8#64 ∧
      w.getReg .x31 = BitVec.ofNat 64 (i + 2 * n + 1) ∧ w.getReg .x2 = mb ∧
      RegsPreserved [.x5, .x6, .x13, .x28, .x29, .x30, .x31] u w ∧ TabAt (L ++ [acc + v - 1]) w ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → w.getMem a = u.getMem a) := by
  have hv1 : 1 ≤ v := by rw [← hvv]; exact gv_ge n 1 _
  -- li t3, -1
  have hsub1 : CodeAt image (base + 24#64) sgBlkGap := CodeAt.sub hA 6 1 (by decide)
  have hst1 := symRun_reloc sgSymGap sgIndepGap hsub1 u hpc trivial
  set u1 := sgSymGap.res.st.toState u (sgSymGap.res.pc.eval u + (base + 24#64 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x28] u u1 := SymState.regsPreserved sgPresGap u _
  have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil sgMemGap u _
  have hpc1 : u1.pc = base + 28#64 := by
    simp only [hu1, SymState.toState_pc, sgSymGap.res, E.eval]; bv_omega
  have hu1_28 : u1.getReg .x28 + 1#64 = BitVec.ofNat 64 0 := by
    simp only [hu1, SymState.toState_getReg, sgSymGap.res, RegFile.get, E.eval] <;> decide
  -- the zero run
  obtain ⟨u2, hst2, hpc2, hu2_28, hu2_31, hu2_2, hr2, hm2⟩ :=
    zloop hA hB mb hmb hmb8 64 i 0 u1 (by rw [hn]; exact hn64) (by rw [hn]; omega) hpc1 hu1_28
      (by rw [hr1 .x31 (by decide), h31]) (by rw [hr1 .x2 (by decide), h2]) (hD.of_memEq hm1)
  rw [hn, Nat.zero_add] at hu2_28
  rw [hn] at hst2 hu2_31
  -- li a3, 1 ; j vchk
  have hsub3 : CodeAt image (base + 40#64) sgBlkV0 := CodeAt.sub hA 10 2 (by decide)
  have hst3 := symRun_reloc sgSymV0 sgIndepV0 hsub3 u2 hpc2 trivial
  set u3 := sgSymV0.res.st.toState u2 (sgSymV0.res.pc.eval u2 + (base + 40#64 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x13] u2 u3 := SymState.regsPreserved sgPresV0 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil sgMemV0 u2 _
  have hpc3 : u3.pc = base + 64#64 := by
    simp only [hu3, SymState.toState_pc, sgSymV0.res, E.eval]; bv_omega
  have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 1 := by
    simp only [hu3, SymState.toState_getReg, sgSymV0.res, RegFile.get, E.eval] <;> rfl
  -- the value bits
  obtain ⟨u4, hst4, hpc4, hu4_13, hu4_31, hu4_2, hr4, hm4⟩ :=
    vloop hA hB mb hmb hmb8 n 1 (i + n + 1) u3 hn64 (by omega) hpc3 (by rw [hr3 .x28 (by decide), hu2_28])
      hu3_13 (by rw [hr3 .x31 (by decide), hu2_31]) (by rw [hr3 .x2 (by decide), hu2_2])
      ((hD.of_memEq hm1).of_memEq (fun a => by rw [hm3, hm2]))
  rw [hvv] at hu4_13
  -- add t0, t0, a3
  have hsub5 : CodeAt image (base + 68#64) sgBlkP1 := CodeAt.sub hA 17 1 (by decide)
  have hst5 := symRun_reloc sgSymP1 sgIndepP1 hsub5 u4 hpc4 trivial
  set u5 := sgSymP1.res.st.toState u4 (sgSymP1.res.pc.eval u4 + (base + 68#64 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x5] u4 u5 := SymState.regsPreserved sgPresP1 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil sgMemP1 u4 _
  have hr15 : RegsPreserved [.x5, .x6, .x13, .x28, .x29, .x30, .x31] u u5 :=
    rp_trans (rp_trans (rp_trans (rp_trans (hr1.mono (by decide)) (hr2.mono (by decide))) (hr3.mono (by decide)))
      (hr4.mono (by decide))) (hr5.mono (by decide))
  have hm15 : ∀ a, u5.getMem a = u.getMem a := fun a => by rw [hm5, hm4, hm3, hm2, hm1]
  have hpc5 : u5.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu5, SymState.toState_pc, sgSymP1.res, E.eval]; bv_omega
  have hu4_5 : u4.getReg .x5 = u.getReg .x5 := by
    rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide)]
  have hu5_5 : u5.getReg .x5 = BitVec.ofNat 64 (acc + v - 1) := by
    simp only [hu5, SymState.toState_getReg, sgSymP1.res, RegFile.get, E.eval, BinOp.eval, hu4_13, hu4_5]
    exact acc_step h5 hv1 hacc
  have hu5_6 : u5.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length) := by
    rw [hr5 .x6 (by decide), hr4 .x6 (by decide), hr3 .x6 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h6]
  have hu5_12 : u5.getReg .x12 = 0xfff9f8#64 := by
    rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide),
      hr1 .x12 (by decide), h12]
  have hu5_31 : u5.getReg .x31 = BitVec.ofNat 64 (i + 2 * n + 1) := by
    rw [hr5 .x31 (by decide), hu4_31]; congr 1; omega
  have hu5_2 : u5.getReg .x2 = mb := by rw [hr5 .x2 (by decide), hu4_2]
  have htab5 : TabAt L u5 := htab.of_memEq hm15
  -- sh t0, 0(t1)
  have hshc : sgA[18]? = some 0x00531023#32 := rfl
  have hf6 : fetch image u5 = some (.base (.SH .x6 .x5 0#12)) := by
    rw [CodeAt.fetch_at hA 18 _ hshc u5 hpc5, decode_sh65]
  have hv6 : accessValid (u5.getReg .x6 + signExtend12 0#12) 2 = true := by
    rw [hu5_6, hse0, BitVec.add_zero]
    apply accessValid_of_nat
    · rw [tb_addr_toNat _ hL]; unfold TB_LO MEMORY_BYTES; omega
    · rw [tb_addr_toNat _ hL]; unfold TB_LO; omega
  have hst6 := Steps.of_sh hf6 hv6
  set u6 := (u5.setHalfword (u5.getReg .x6 + signExtend12 0#12) ((u5.getReg .x5).truncate 16)).setPC
    (u5.pc + 4#64) with hu6
  have hu6_eq : u6 = (u5.setHalfword (TB + BitVec.ofNat 64 (2 * L.length))
      ((BitVec.ofNat 64 (acc + v - 1)).truncate 16)).setPC (u5.pc + 4#64) := by
    rw [hu6, hu5_6, hu5_5, hse0, BitVec.add_zero]
  have hpc6 : u6.pc = base + 76#64 := by
    rw [hu6_eq]; show u5.pc + 4#64 = _; rw [hpc5]; bv_omega
  have hr6 : RegsPreserved [] u5 u6 :=
    (setHalfword_regsPreserved [] u5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have htab6 : TabAt (L ++ [acc + v - 1]) u6 := by
    rw [hu6_eq]
    exact (TabAt.set htab5 (acc + v - 1) (by omega) hL).of_memEq (fun a => MachineState.getMem_setPC)
  have hm6 : ∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → u6.getMem a = u5.getMem a := by
    intro a ha
    rw [hu6_eq, MachineState.getMem_setPC, frame_setHalfword L.length hL _ a ha]
  -- addi t1, t1, 2 ; bne t1, a2, gap
  have hsub7 : CodeAt image (base + 76#64) sgBlkP2 := CodeAt.sub hA 19 2 (by decide)
  have hst7 := symRun_reloc sgSymP2 sgIndepP2 hsub7 u6 hpc6 trivial
  set w := sgSymP2.res.st.toState u6 (sgSymP2.res.pc.eval u6 + (base + 76#64 - 0x1000#64)) with hw
  have hr7 : RegsPreserved [.x6] u6 w := SymState.regsPreserved sgPresP2 u6 _
  have hm7 : ∀ a, w.getMem a = u6.getMem a := SymState.memEq_of_nil sgMemP2 u6 _
  have hu6_6 : u6.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length) := by rw [hr6 .x6 (by simp), hu5_6]
  have hu6_12 : u6.getReg .x12 = 0xfff9f8#64 := by rw [hr6 .x12 (by simp), hu5_12]
  have hw6 : w.getReg .x6 = TB + BitVec.ofNat 64 (2 * (L.length + 1)) := by
    simp only [hw, SymState.toState_getReg, sgSymP2.res, RegFile.get, E.eval, BinOp.eval, hu6_6]
    exact tb_step L.length hL
  refine ⟨w, Steps.of_eq ((((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7)
    (by simp only [sgSymGap.res, sgSymV0.res, sgSymP1.res, sgSymP2.res] <;> omega)
    (by simp only [sgSymGap.res, sgSymV0.res, sgSymP1.res, sgSymP2.res] <;> omega), ?_, ?_, hw6, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [hw, SymState.toState_pc, sgSymP2.res, E.eval, CmpOp.eval, BinOp.eval, hu6_6, hu6_12]
    rw [tb_step L.length hL]
    by_cases hend : L.length + 1 = 2300
    · have hc : (TB + BitVec.ofNat 64 (2 * (L.length + 1)) != 0xfff9f8#64) = false := by rw [hend]; decide
      simp only [hc, Bool.false_eq_true, if_false, if_pos hend]; bv_omega
    · have hc : (TB + BitVec.ofNat 64 (2 * (L.length + 1)) != 0xfff9f8#64) = true := by
        rw [bne_iff_ne]; intro h
        have h' := congrArg BitVec.toNat h
        rw [tb_addr_toNat _ (by omega), show (0xfff9f8#64 : Word).toNat = 0xfff9f8 from rfl] at h'
        unfold TB_LO at h'; omega
      simp only [hc, if_true, if_neg hend]; bv_omega
  · rw [hr7 .x5 (by decide), hr6 .x5 (by simp), hu5_5, bv_ofNat_add]; congr 1; omega
  · rw [hr7 .x12 (by decide), hu6_12]
  · rw [hr7 .x31 (by decide), hr6 .x31 (by simp), hu5_31]
  · rw [hr7 .x2 (by decide), hr6 .x2 (by simp), hu5_2]
  · exact rp_trans (rp_trans hr15 (hr6.mono (by simp))) (hr7.mono (by decide))
  · exact htab6.of_memEq hm7
  · intro a ha; rw [hm7, hm6 a ha, hm15]

/-! ### The entry loop -/

private theorem gouter {image : Image} {base : Word} (hA : CodeAt image base sgA)
    (hB : CodeAt image (base + 96#64) sgB) (mb : Word) (hmb : mb.toNat + 600 ≤ MEMORY_BYTES)
    (hmb8 : mb.toNat % 8 = 0) (hmb_lo : TB_LO + 4600 ≤ mb.toNat) (s₀ : MachineState) (hD₀ : DataAt mb s₀) :
    ∀ (k acc i : Nat) (L : List Nat) (u : MachineState), L.length + k = 2300 → 0 < k → gOk k acc i = true →
      u.pc = base + 24#64 → u.getReg .x5 + 1#64 = BitVec.ofNat 64 acc →
      u.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length) → u.getReg .x12 = 0xfff9f8#64 →
      u.getReg .x31 = BitVec.ofNat 64 i → u.getReg .x2 = mb → TabAt L u →
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → u.getMem a = s₀.getMem a) →
      ∃ w : MachineState, Steps image u (gStp k i) (gStp k i) w ∧ w.pc = base + 84#64 ∧
        RegsPreserved [.x5, .x6, .x13, .x28, .x29, .x30, .x31] u w ∧ TabAt (L ++ gTab k acc i) w ∧
        (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → w.getMem a = s₀.getMem a) := by
  intro k
  induction k with
  | zero => intro acc i L u _ h; omega
  | succ k ih =>
    intro acc i L u hk _ hok hpc h5 h6 h12 h31 h2 htab hmem
    have hok' : (decide (gN i < 64) && decide (gI i ≤ 4800) && decide (acc + gV i ≤ 2 ^ 16) &&
        gOk k (acc + gV i) (gI i)) = true := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨⟨hn64, hI⟩, hacc⟩, hok2⟩ := hok'
    have hD : DataAt mb u := fun j hj => by
      rw [hmem _ (Or.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmb; omega))]
      exact hD₀ j hj
    obtain ⟨w, hst, hpcw, hw5, hw6, hw12, hw31, hw2, hrw, htw, hmw⟩ :=
      gentry hA hB mb hmb hmb8 acc i (gN i) (gV i) L u rfl rfl hn64 hI hacc (by omega) hpc h5 h6 h12 h31 h2 hD
        htab
    have hlist : L ++ gTab (k + 1) acc i = (L ++ [acc + gV i - 1]) ++ gTab k (acc + gV i) (gI i) := by
      rw [List.append_assoc]; rfl
    rw [hlist]
    by_cases hend : L.length + 1 = 2300
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [if_pos hend] at hpcw
      refine ⟨w, Steps.of_eq hst rfl rfl, hpcw, hrw, ?_, fun a ha => (hmw a ha).trans (hmem a ha)⟩
      rw [show gTab 0 (acc + gV i) (gI i) = [] from rfl, List.append_nil]; exact htw
    · rw [if_neg hend] at hpcw
      obtain ⟨w2, hst2, hpc2, hrw2, htw2, hmw2⟩ :=
        ih (acc + gV i) (gI i) (L ++ [acc + gV i - 1]) w
          (by rw [List.length_append, List.length_singleton]; omega) (by omega) hok2 hpcw hw5
          (by rw [hw6, List.length_append, List.length_singleton]) hw12 hw31 hw2 htw
          (fun a ha => (hmw a ha).trans (hmem a ha))
      exact ⟨w2, Steps.of_eq (hst.trans hst2) rfl rfl, hpc2, rp_trans hrw hrw2, htw2, hmw2⟩

/-! ### `sel_gamma` spec -/

/-- **`sel_gamma`**: with the `75` stream dwords `gdw j` at `mb + 8j` (`mb = sp`, 8-aligned, above the table), the
    `23` words before `j init_tables` and the `8`-word `rb` at `+96` run `73,132` steps (= cycles), leave
    `d180Sel k` at `TB + 2k` for every `k < 2300`, set `sp = TB`, clobber only `sp, t0, t1, a2, a3, t3 .. t6`, and
    write no memory outside `[TB, TB + 4600)`. -/
theorem selGamma_spec {image : Image} {base : Word} (hA : CodeAt image base sgA)
    (hB : CodeAt image (base + 96#64) sgB)
    (s : MachineState) (hpc : s.pc = base) (mb : Word) (hsp : s.getReg .x2 = mb)
    (hmb : mb.toNat + 600 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0) (hmb_lo : TB_LO + 4600 ≤ mb.toNat)
    (hD : DataAt mb s) :
    ∃ t : MachineState, Steps image s SG_STEPS SG_STEPS t ∧ t.pc = base + 92#64 ∧ t.getReg .x2 = TB ∧
      (∀ k < 2300, (t.getHalfword (TB + BitVec.ofNat 64 (2 * k))).toNat = d180Sel k) ∧
      RegsPreserved [.x2, .x5, .x6, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  -- prologue
  have hsub0 : CodeAt image base sgBlkPro := by
    have := CodeAt.sub hA 0 6 (by decide); simpa [sgBlkPro] using this
  have hst0 := symRun_reloc sgSymPro sgIndepPro hsub0 s hpc trivial
  set u := sgSymPro.res.st.toState s (sgSymPro.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x6, .x12, .x31] s u := SymState.regsPreserved sgPresPro s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil sgMemPro s _
  have hupc : u.pc = base + 24#64 := by
    simp only [hu, SymState.toState_pc, sgSymPro.res, E.eval]; bv_omega
  have hu5 : u.getReg .x5 + 1#64 = BitVec.ofNat 64 0 := by
    simp only [hu, SymState.toState_getReg, sgSymPro.res, RegFile.get, E.eval] <;> decide
  have hu6 : u.getReg .x6 = TB + BitVec.ofNat 64 (2 * ([] : List Nat).length) := by
    simp only [hu, SymState.toState_getReg, sgSymPro.res, RegFile.get, E.eval] <;> decide
  have hu12 : u.getReg .x12 = 0xfff9f8#64 := by
    simp only [hu, SymState.toState_getReg, sgSymPro.res, RegFile.get, E.eval] <;> decide
  have hu31 : u.getReg .x31 = BitVec.ofNat 64 0 := by
    simp only [hu, SymState.toState_getReg, sgSymPro.res, RegFile.get, E.eval] <;> decide
  have hu2 : u.getReg .x2 = mb := by rw [hr0 .x2 (by decide), hsp]
  obtain ⟨w, hstL, hpcL, hrL, htabL, hmL⟩ :=
    gouter hA hB mb hmb hmb8 hmb_lo s hD 2300 0 0 [] u rfl (by decide) gOk_all hupc hu5 hu6 hu12 hu31 hu2
      (TabAt.nil u) (fun a _ => hm0 a)
  -- epilogue
  have hsubE : CodeAt image (base + 84#64) sgBlkEpi := CodeAt.sub hA 21 2 (by decide)
  have hstE := symRun_reloc sgSymEpi sgIndepEpi hsubE w hpcL trivial
  set t := sgSymEpi.res.st.toState w (sgSymEpi.res.pc.eval w + (base + 84#64 - 0x1000#64)) with ht
  have hrE : RegsPreserved [.x2] w t := SymState.regsPreserved sgPresEpi w _
  have hmE : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil sgMemEpi w _
  refine ⟨t, Steps.of_eq ((hst0.trans hstL).trans hstE) (by rw [gStp_val]; rfl) (by rw [gStp_val]; rfl),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ht, SymState.toState_pc, sgSymEpi.res, E.eval]; bv_omega
  · simp only [ht, SymState.toState_getReg, sgSymEpi.res, RegFile.get, E.eval] <;> rfl
  · intro k hk
    have htab : TabAt ([] ++ gTab 2300 0 0) t := htabL.of_memEq hmE
    rw [List.nil_append, gTab_eq] at htab
    rw [htab k (by simp [hk]), d180SelByte_eq k hk]
    simp [List.getD_eq_getElem?_getD, hk]
  · exact rp_trans (rp_trans (hr0.mono (by decide)) (hrL.mono (by decide))) (hrE.mono (by decide))
  · intro a ha; rw [hmE, hmL a ha]

/-- **`SELX`** (`sel_gamma`, then `j init_tables` = the word `wj` at `sx + 92`, then `rb`): `73,133` steps (= cycles)
    from `sx` to the jump target `it`, with the select table at `SEL_BASE = TB` (`SelTableAt`), `sp = TB`, only
    `sp, t0, t1, a2, a3, t3 .. t6` clobbered and no memory written outside `[TB, TB + 4600)`. -/
theorem selgx_spec {image : Image} {sx : Word} (wj : BitVec 32) (off : BitVec 21) (it : Word)
    (hcode : CodeAt image sx (sgA ++ wj :: sgB))
    (hdec : decodeInstruction wj = some (.base (.JAL .x0 off)))
    (hit : sx + 92#64 + signExtend21 off = it)
    (s : MachineState) (hpc : s.pc = sx) (mb : Word) (hsp : s.getReg .x2 = mb)
    (hmb : mb.toNat + 600 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0) (hmb_lo : TB_LO + 4600 ≤ mb.toNat)
    (hD : DataAt mb s) :
    ∃ t : MachineState, Steps image s (SG_STEPS + 1) (SG_STEPS + 1) t ∧ t.pc = it ∧ t.getReg .x2 = TB ∧
      SelTableAt t ∧ RegsPreserved [.x2, .x5, .x6, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  obtain ⟨h1, h2, h3, h4⟩ := hcode
  have hA : CodeAt image sx sgA :=
    ⟨h1, h2, by simp only [List.length_append, List.length_cons, sgA_len, sgB_len] at h3 ⊢; omega,
      (List.prefix_append _ _).trans h4⟩
  have hB : CodeAt image (sx + 96#64) sgB := CodeAt.sub ⟨h1, h2, h3, h4⟩ 24 8
    (by simp only [List.length_append, List.length_cons, sgA_len, sgB_len] <;> omega)
  obtain ⟨u, hst, hpcu, hspu, htab, hregs, hmem⟩ := selGamma_spec hA hB s hpc mb hsp hmb hmb8 hmb_lo hD
  have hf : fetch image u = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at ⟨h1, h2, h3, h4⟩ 23 wj (by simp [sgA]) u (by rw [hpcu] <;> rfl), hdec]
  refine ⟨u.setPC (u.pc + signExtend21 off), hst.trans (step_j0' hf), ?_, ?_, ?_, ?_, ?_⟩
  · show u.pc + signExtend21 off = it
    rw [hpcu]; exact hit
  · rw [MachineState.getReg_setPC]; exact hspu
  · intro k hk
    unfold MachineState.getHalfword
    rw [MachineState.getMem_setPC]
    exact htab k hk
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a ha; rw [MachineState.getMem_setPC]; exact hmem a ha

/-- `Images.imageData` (`selGammaData ++ initLitsData`) loaded at `mb` holds the gamma stream at `mb`. -/
theorem imageData_gamma (s : MachineState) (mb : Word) (hmb : mb.toNat + 792 + 8 < 2 ^ 64) :
    DataAt mb (s.writeBytesAsWords mb Images.imageData) :=
  gamma_loaded_prefix s mb Images.imageData ⟨Images.initLitsData, rfl⟩ (by rw [Images.imageData_length]; exact hmb)

/-- `Images.imageData` loaded at `mb` holds the literal block (`Images.initLitsData`) at `mb + 600`. -/
theorem imageData_lits (s : MachineState) (mb : Word) (hmb : mb.toNat + 792 + 8 < 2 ^ 64) :
    ∀ k < 24, (s.writeBytesAsWords mb Images.imageData).getMem (mb + BitVec.ofNat 64 (600 + 8 * k)) =
      bytesToWordLE ((Images.initLitsData.drop (8 * k)).take 8) := by
  intro k hk
  have h := getMem_wbaw_chunk_append k selGammaData Images.initLitsData mb s
    (by rw [selGammaData_length]) (by rw [Images.initLitsData_length]; omega)
    (by rw [selGammaData_length, Images.initLitsData_length]; omega)
  rw [selGammaData_length] at h
  exact h

end ShrincsGolfCandidate.Bgs4.Machine.SelGamma
