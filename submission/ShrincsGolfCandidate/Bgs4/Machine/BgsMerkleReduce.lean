import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

/-!
# `S = 2,899 B` inline signer forest reduce (`BgsMerkleReduce.lean`)

`sign`'s `_start` words `141..213` (`0x1234..0x1358`): `li s0, 0; li s1, 8; mv s3, s6`, then the level loop
`sign_u_level` (`0x1240`) / pair loop `sign_u_pair` (`0x1270`) and the merged exit `sign_u_merged` (`0x1320`):

- each level `h` writes the sibling `merkleNodeOf cur[idx ^^^ 1]` to `NARR[141 + h]` (`write_sig_node`);
- levels `h = 0, 1` pair the `R` array in place: `wireBgsMerkle pos 0 h gp (merkleNodeOf a) (merkleNodeOf b)`,
  `hout_red(56)`, store at slot `gp`;
- level `h = u - 1 = 2` jumps to `sign_u_merged`, which copies the two remaining nodes to `CHILD` (`0x2a40`):
  the forest root is never hashed (merged `H_wots`).

`bgsMerkleReduce_spec` simulates this against `Scheme.bgsMerkleReduceM pos 2 0 uIdx roots []` in exact query
lockstep (`6` queries) and exposes exactly what `Scheme.bgsSignFtsM` consumes: the two auth nodes `res.2` at
`NARR[141], NARR[142]`, the third auth node `merkleNodeOf (res.1.getD (uIdx / 4 ^^^ 1) 0)` at `NARR[143]`, and the
merged children `(merkleNodeOf res.1[0], merkleNodeOf res.1[1])` at `CHILD`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsMerkleReduce

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slice (`signCode[132..203)`), blocks, calls -/

/-- `_start` words `141..213` of `signImage` (`0x1234..0x1358`). -/
def uCode : List (BitVec 32) := [
  0x00000413#32, 0x00800493#32, 0x000b0993#32, 0x0019c293#32, 0x00529293#32, 0x005902b3#32,
  0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x08d40513#32, 0x07d000ef#32, 0x00200293#32,
  0x0a540c63#32, 0x0014d493#32, 0x00000193#32, 0x00619293#32, 0x005902b3#32, 0x0002b383#32,
  0x0082be03#32, 0x0102be83#32, 0x0202bf03#32, 0x0282bf83#32, 0x0302b683#32, 0x00001337#32,
  0x60000513#32, 0x01019593#32, 0x00b56533#32, 0x01c41593#32, 0x00b56533#32, 0x028e9e93#32,
  0x01d56533#32, 0x02969693#32, 0x00d56533#32, 0x00a33023#32, 0x00433423#32, 0x00733823#32,
  0x01c33c23#32, 0x03e33023#32, 0x03f33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x20030613#32, 0x00000073#32, 0x03800513#32, 0x7ac000ef#32,
  0x00519293#32, 0x005902b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32, 0x00118193#32,
  0xf691c2e3#32, 0x0019d993#32, 0x00140413#32, 0xf29ff06f#32, 0x00003337#32, 0x00093383#32,
  0xa4733023#32, 0x00893383#32, 0xa4733423#32, 0x01093383#32, 0xa4733823#32, 0x02093383#32,
  0xa6733023#32, 0x02893383#32, 0xa6733423#32, 0x03093383#32, 0xa6733823#32]

theorem uCode_len : uCode.length = 71 := rfl

/-- `PC` of `uCode[0]` (`signCode[132]`). -/
abbrev U0 : Word := 0x1210#64

set_option maxRecDepth 8000 in
private theorem uCode_take_eq :
    (signImage.code.drop ((U0.toNat - 0x1000) / 4)).take uCode.length = uCode := by
  change (signCode.drop 132).take 71 = uCode
  rfl

theorem codeAt_u : CodeAt signImage U0 uCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [uCode_len]; decide) uCode_take_eq

theorem uSub (i len : Nat) (h : i + len ≤ 71) :
    CodeAt signImage (U0 + BitVec.ofNat 64 (4 * i)) ((uCode.drop i).take len) :=
  CodeAt.sub codeAt_u i len (by rw [uCode_len]; exact h)

theorem uPC_level : U0 + BitVec.ofNat 64 (4 * 3) = AutoLayout.SG_PC_sign_u_level := by decide
theorem uPC_pair : U0 + BitVec.ofNat 64 (4 * 15) = AutoLayout.SG_PC_sign_u_pair := by decide
theorem uPC_merged : U0 + BitVec.ofNat 64 (4 * 58) = AutoLayout.SG_PC_sign_u_merged := by decide

def uBlkInit : List (BitVec 32) := (uCode.drop 0).take 3
def uBlkLvlPre : List (BitVec 32) := (uCode.drop 3).take 7
def uBlkLvlChk : List (BitVec 32) := (uCode.drop 11).take 2
def uBlkLvlMid : List (BitVec 32) := (uCode.drop 13).take 2
def uBlkPairPre : List (BitVec 32) := (uCode.drop 15).take 30
def uBlkRedPre : List (BitVec 32) := (uCode.drop 46).take 1
def uBlkPairPost : List (BitVec 32) := (uCode.drop 48).take 7
def uBlkLvlNext : List (BitVec 32) := (uCode.drop 55).take 3
def uBlkMergedA : List (BitVec 32) := (uCode.drop 58).take 3
def uBlkM8 : List (BitVec 32) := (uCode.drop 61).take 2
def uBlkM16 : List (BitVec 32) := (uCode.drop 63).take 2
def uBlkM32 : List (BitVec 32) := (uCode.drop 65).take 2
def uBlkM40 : List (BitVec 32) := (uCode.drop 67).take 2
def uBlkM48 : List (BitVec 32) := (uCode.drop 69).take 2

shrincs_block uSymInit := symRun {} uBlkInit 0x1000#64 6
shrincs_block uSymLvlPre := symRun {} uBlkLvlPre 0x1000#64 12
shrincs_block uSymLvlChk := symRun {} uBlkLvlChk 0x1000#64 6
shrincs_block uSymLvlMid := symRun {} uBlkLvlMid 0x1000#64 6
shrincs_block uSymPairPre := symRun {} uBlkPairPre 0x1000#64 40
shrincs_block uSymRedPre := symRun {} uBlkRedPre 0x1000#64 4
shrincs_block uSymPairPost := symRun {} uBlkPairPost 0x1000#64 12
shrincs_block uSymLvlNext := symRun {} uBlkLvlNext 0x1000#64 6
shrincs_block uSymMergedA := symRun {} uBlkMergedA 0x1000#64 6
shrincs_block uSymM8 := symRun {} uBlkM8 0x1000#64 4
shrincs_block uSymM16 := symRun {} uBlkM16 0x1000#64 4
shrincs_block uSymM32 := symRun {} uBlkM32 0x1000#64 4
shrincs_block uSymM40 := symRun {} uBlkM40 0x1000#64 4
shrincs_block uSymM48 := symRun {} uBlkM48 0x1000#64 4

theorem uIndepInit : allPcIndep uBlkInit = true := rfl
theorem uIndepLvlPre : allPcIndep uBlkLvlPre = true := rfl
theorem uIndepLvlChk : allPcIndep uBlkLvlChk = true := rfl
theorem uIndepLvlMid : allPcIndep uBlkLvlMid = true := rfl
theorem uIndepPairPre : allPcIndep uBlkPairPre = true := rfl
theorem uIndepRedPre : allPcIndep uBlkRedPre = true := rfl
theorem uIndepPairPost : allPcIndep uBlkPairPost = true := rfl
theorem uIndepLvlNext : allPcIndep uBlkLvlNext = true := rfl
theorem uIndepMergedA : allPcIndep uBlkMergedA = true := rfl
theorem uIndepM8 : allPcIndep uBlkM8 = true := rfl
theorem uIndepM16 : allPcIndep uBlkM16 = true := rfl
theorem uIndepM32 : allPcIndep uBlkM32 = true := rfl
theorem uIndepM40 : allPcIndep uBlkM40 = true := rfl
theorem uIndepM48 : allPcIndep uBlkM48 = true := rfl

theorem uPresInit : regFilePreserved [.x8, .x9, .x19] uSymInit.res.st.regs = true := rfl
theorem uPresLvlPre : regFilePreserved [.x5, .x10, .x14, .x15, .x16] uSymLvlPre.res.st.regs = true := rfl
theorem uPresLvlChk : regFilePreserved [.x5] uSymLvlChk.res.st.regs = true := rfl
theorem uPresLvlMid : regFilePreserved [.x3, .x9] uSymLvlMid.res.st.regs = true := rfl
theorem uPresPairPre : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]
    uSymPairPre.res.st.regs = true := rfl
theorem uPresRedPre : regFilePreserved [.x10] uSymRedPre.res.st.regs = true := rfl
theorem uPresPairPost : regFilePreserved [.x3, .x5] uSymPairPost.res.st.regs = true := rfl
theorem uPresLvlNext : regFilePreserved [.x8, .x19] uSymLvlNext.res.st.regs = true := rfl
theorem uPresMergedA : regFilePreserved [.x6, .x7] uSymMergedA.res.st.regs = true := rfl
theorem uPresM8 : regFilePreserved [.x7] uSymM8.res.st.regs = true := rfl
theorem uPresM16 : regFilePreserved [.x7] uSymM16.res.st.regs = true := rfl
theorem uPresM32 : regFilePreserved [.x7] uSymM32.res.st.regs = true := rfl
theorem uPresM40 : regFilePreserved [.x7] uSymM40.res.st.regs = true := rfl
theorem uPresM48 : regFilePreserved [.x7] uSymM48.res.st.regs = true := rfl

theorem uMemNilInit : uSymInit.res.st.mem = [] := rfl
theorem uMemNilLvlPre : uSymLvlPre.res.st.mem = [] := rfl
theorem uMemNilLvlChk : uSymLvlChk.res.st.mem = [] := rfl
theorem uMemNilLvlMid : uSymLvlMid.res.st.mem = [] := rfl
theorem uMemNilRedPre : uSymRedPre.res.st.mem = [] := rfl
theorem uMemNilLvlNext : uSymLvlNext.res.st.mem = [] := rfl

theorem uEcall : uCode[45]? = some 0x00000073#32 := rfl

theorem uCallWSN : ∀ s, s.pc = U0 + BitVec.ofNat 64 (4 * 10) →
    Steps signImage s 1 1 ((s.setReg .x1 (U0 + BitVec.ofNat 64 (4 * 11))).setPC
      AutoLayout.SG_PC_write_sig_node) :=
  Steps.of_jal_ra_code codeAt_u 10 0x07d000ef#32 _ rfl rfl _ _ rfl (by decide)

theorem uCallRed : ∀ s, s.pc = U0 + BitVec.ofNat 64 (4 * 47) →
    Steps signImage s 1 1 ((s.setReg .x1 (U0 + BitVec.ofNat 64 (4 * 48))).setPC AutoLayout.SG_PC_hout_red) :=
  Steps.of_jal_ra_code codeAt_u 47 0x7ac000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### 2. Array / wire helpers -/

/-- Slot `k` of the 32-byte-strided `R` array at `ptr` holds `merkleNodeOf a`. -/
def SlotAt (s : MachineState) (ptr : Word) (k : Nat) (a : BitVec 256) : Prop :=
  s.getMem (ptr + BitVec.ofNat 64 (32 * k)) = nodeLo0 (merkleNodeOf a) ∧
  s.getMem (ptr + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 (merkleNodeOf a) ∧
  s.getMem (ptr + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a))

/-- Admissible `R` array base (`ADDR_RNEXT` or `ADDR_RCUR`). -/
def PtrOk (ptr : Word) : Prop := ptr.toNat % 8 = 0 ∧ 0x1800 ≤ ptr.toNat ∧ ptr.toNat + 2048 ≤ 0x2800

theorem ptrOk_of (ptr : Word) (h : ptr = ADDR_RNEXT ∨ ptr = ADDR_RCUR) : PtrOk ptr := by
  unfold PtrOk; rcases h with rfl | rfl <;> decide

theorem arr_toNat {ptr : Word} (hp : PtrOk ptr) {off : Nat} (hoff : off ≤ 2048) :
    (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off :=
  bv_add_small_toNat (by have := hp.2.2; omega)

theorem arr_av {ptr : Word} (hp : PtrOk ptr) {off : Nat} (hoff : off + 8 ≤ 2048) (h8 : off % 8 = 0) :
    accessValid (ptr + BitVec.ofNat 64 off) 8 = true := by
  have hm : MEMORY_BYTES = 0x1000000 := rfl
  have := hp.2.2; have := hp.1
  exact accessValid_of_nat _ 8 (by rw [arr_toNat hp (by omega)]; omega) (by rw [arr_toNat hp (by omega)]; omega)

theorem arr_ne {ptr : Word} (hp : PtrOk ptr) {a b : Nat} (ha : a ≤ 2048) (hb : b ≤ 2048) (hab : a ≠ b) :
    ptr + BitVec.ofNat 64 a ≠ ptr + BitVec.ofNat 64 b := by
  intro h; have := congrArg BitVec.toNat h
  rw [arr_toNat hp ha, arr_toNat hp hb] at this; omega

theorem arr_off (ptr : Word) (a c : Nat) :
    ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 c = ptr + BitVec.ofNat 64 (a + c) := by
  rw [BitVec.add_assoc, bv_ofNat_add]

theorem pack_wireBgsMerkle_w0 (h idx : Nat) (left right : Node)
    (hh : h < 32) (hidx : idx < 4096) :
    (((1536#64 ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 h <<< 28)) |||
        (BitVec.ofNat 64 (nodeHiBit left) <<< 40)) |||
      (BitVec.ofNat 64 (nodeHiBit right) <<< 41) =
    packHdr0 TAG_CIRCUIT KIND_BGS_MERKLE 0 idx h 0 (hiMaskOf [left, right]) := by
  have hnl : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hnr : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  have hhm : hiMaskOf [left, right] = nodeHiBit left + nodeHiBit right * 2 := by
    simp [hiMaskOf]
  have h1 : (1536#64 : Word) ||| (BitVec.ofNat 64 idx <<< 16) =
      BitVec.ofNat 64 (1536 + idx * 2 ^ 16) := by
    rw [show (1536#64 : Word) = BitVec.ofNat 64 1536 by rfl]
    exact bv_or_shift_eq_add (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (1536 + idx * 2 ^ 16) ||| (BitVec.ofNat 64 h <<< 28) =
      BitVec.ofNat 64 ((1536 + idx * 2 ^ 16) + h * 2 ^ 28) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3 : BitVec.ofNat 64 ((1536 + idx * 2 ^ 16) + h * 2 ^ 28) |||
        (BitVec.ofNat 64 (nodeHiBit left) <<< 40) =
      BitVec.ofNat 64 (((1536 + idx * 2 ^ 16) + h * 2 ^ 28) + nodeHiBit left * 2 ^ 40) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h4 : BitVec.ofNat 64 (((1536 + idx * 2 ^ 16) + h * 2 ^ 28) + nodeHiBit left * 2 ^ 40) |||
        (BitVec.ofNat 64 (nodeHiBit right) <<< 41) =
      BitVec.ofNat 64 ((((1536 + idx * 2 ^ 16) + h * 2 ^ 28) + nodeHiBit left * 2 ^ 40) +
        nodeHiBit right * 2 ^ 41) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  rw [h1, h2, h3, h4, packHdr0, hhm]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt (by omega : idx < 4096), Nat.mod_eq_of_lt (by omega : h < 32),
      Nat.mod_eq_of_lt (by omega : nodeHiBit left + nodeHiBit right * 2 < 2 ^ 24)]
  simp [TAG_CIRCUIT, KIND_BGS_MERKLE]; ring

/-! ### 3. `sign_u_pair` loop ↔ `bgsMerklePairM` -/

/-- Memory the pair loop touches: `HBUF`, `HOUT`, the `R` array. -/
def uPairMem (ptr : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (ptr.toNat, ptr.toNat + 2048)]

/-- Registers the pair loop clobbers. -/
def uPairClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

/-- One pair, after the `ecall`: `li a0, 56; call hout_red; slli/add; sd a4..a6; addi gp; blt`. -/
private theorem uPairTail_spec (ptr : Word) (hp : PtrOk ptr) (gp half : Nat) (hgp : gp < half)
    (hhalf : half ≤ 32) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 46))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 gp)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 half)
    (hx18 : s.getReg .x18 = ptr)
    (h0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (h1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (h2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps signImage s 24 27 t ∧
      t.pc = (if gp + 1 < half then U0 + BitVec.ofNat 64 (4 * 15) else U0 + BitVec.ofNat 64 (4 * 55)) ∧
      t.getReg .x3 = BitVec.ofNat 64 (gp + 1) ∧
      SlotAt t ptr gp ans ∧
      (∀ a : Word, a ≠ ptr + BitVec.ofNat 64 (32 * gp) → a ≠ ptr + BitVec.ofNat 64 (32 * gp + 8) →
        a ≠ ptr + BitVec.ofNat 64 (32 * gp + 16) → t.getMem a = s.getMem a) ∧
      RegsPreserved uPairClob s t := by
  -- li a0, 56
  have hst0 := symRun_reloc uSymRedPre uIndepRedPre (uSub 46 1 (by omega)) s hpc
    (by simp only [Result.obligs, uSymRedPre.res, Oblig.all])
  set s1 := uSymRedPre.res.st.toState s
    (uSymRedPre.res.pc.eval s + (U0 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  have hpc1 : s1.pc = U0 + BitVec.ofNat 64 (4 * 47) := by
    simp only [s1, SymState.toState_pc, uSymRedPre.res, E.eval]; decide
  have hr1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved uPresRedPre s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil uMemNilRedPre s _
  have hs1_10 : s1.getReg .x10 = 56#64 := by
    simp only [s1, SymState.toState_getReg, uSymRedPre.res, RegFile.get, E.eval]
  -- call hout_red
  have hst1 := uCallRed s1 hpc1
  set s2 := (s1.setReg .x1 (U0 + BitVec.ofNat 64 (4 * 48))).setPC AutoLayout.SG_PC_hout_red with hs2def
  have hr2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s3, hst2, hpc3, h14, h15, h16, hr3, hm3⟩ :=
    houtRed_merkle_spec codeAt_houtRed_sign s2 rfl ans
      (by rw [hm2, hm1]; exact h0) (by rw [hm2, hm1]; exact h1) (by rw [hm2, hm1]; exact h2)
      (by rw [hr2 .x10 (by decide), hs1_10])
  have hpc3' : s3.pc = U0 + BitVec.ofNat 64 (4 * 48) := by
    rw [hpc3, hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_and_not1_even (by decide)
  have hr13 : RegsPreserved ([.x10] ++ [.x1] ++ houtRedClob) s s3 := rpApp (rpApp hr1 hr2) hr3
  have hs3_3 : s3.getReg .x3 = BitVec.ofNat 64 gp := by rw [hr13 .x3 (by decide), hx3]
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 half := by rw [hr13 .x9 (by decide), hx9]
  have hs3_18 : s3.getReg .x18 = ptr := by rw [hr13 .x18 (by decide), hx18]
  -- PairPost: store a4..a6 at slot gp, gp += 1, blt
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hwr_base : ptr + (BitVec.ofNat 64 gp <<< 5) = ptr + BitVec.ofNat 64 (32 * gp) := by
    rw [bv_ofNat_shl]; congr 2; omega
  have hobl : uSymPairPost.res.obligs s3 := by
    simp only [Result.obligs, uSymPairPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, hs3_18, hs3_3, hsh5, BitVec.add_zero, hwr_base, arr_off]
    exact ⟨arr_av hp (by omega) (by omega), arr_av hp (by omega) (by omega),
      arr_av hp (by omega) (by omega)⟩
  have hst3 := symRun_reloc uSymPairPost uIndepPairPost (uSub 48 7 (by omega)) s3 hpc3' hobl
  set t := uSymPairPost.res.st.toState s3
    (uSymPairPost.res.pc.eval s3 + (U0 + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have hr4 : RegsPreserved [.x3, .x5] s3 t := SymState.regsPreserved uPresPairPost s3 _
  have hne08 := arr_ne hp (a := 32 * gp) (b := 32 * gp + 8) (by omega) (by omega) (by omega)
  have hne016 := arr_ne hp (a := 32 * gp) (b := 32 * gp + 16) (by omega) (by omega) (by omega)
  have hne816 := arr_ne hp (a := 32 * gp + 8) (b := 32 * gp + 16) (by omega) (by omega) (by omega)
  have hslt : BitVec.slt (BitVec.ofNat 64 gp + 1#64) (BitVec.ofNat 64 half) = decide (gp + 1 < half) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    exact bv_ofNat_slt (by omega) (by omega)
  refine ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, SymState.toState_pc, uSymPairPost.res, E.eval, CmpOp.eval, BinOp.eval, hs3_3, hs3_9, hslt]
    by_cases hlt : gp + 1 < half
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [t, SymState.toState_getReg, uSymPairPost.res, RegFile.get, E.eval, BinOp.eval, hs3_3,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [t, SymState.toState_getMem, uSymPairPost.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hs3_18, hs3_3, hsh5, BitVec.add_zero, hwr_base, arr_off, Nat.add_zero,
        hne08, hne016, ↓reduceIte]
      exact h14
    · simp only [t, SymState.toState_getMem, uSymPairPost.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hs3_18, hs3_3, hsh5, BitVec.add_zero, hwr_base, arr_off, hne816, ↓reduceIte]
      exact h15
    · simp only [t, SymState.toState_getMem, uSymPairPost.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hs3_18, hs3_3, hsh5, BitVec.add_zero, hwr_base, arr_off, ↓reduceIte]
      exact h16
  · intro a ha0 ha8 ha16
    simp only [t, SymState.toState_getMem, uSymPairPost.res, memEval, Addr.eval, E.eval,
      BinOp.eval, hs3_18, hs3_3, hsh5, BitVec.add_zero, hwr_base, arr_off, Nat.add_zero,
      ha0, ha8, ha16, ↓reduceIte]
    rw [hm3, hm2, hm1]
  · exact hr13.trans hr4 (c := uPairClob) (by decide) (by decide)


theorem slot_keep {s t : MachineState} {ptr : Word} {k : Nat} {a : BitVec 256}
    (h0 : t.getMem (ptr + BitVec.ofNat 64 (32 * k)) = s.getMem (ptr + BitVec.ofNat 64 (32 * k)))
    (h8 : t.getMem (ptr + BitVec.ofNat 64 (32 * k + 8)) = s.getMem (ptr + BitVec.ofNat 64 (32 * k + 8)))
    (h16 : t.getMem (ptr + BitVec.ofNat 64 (32 * k + 16)) = s.getMem (ptr + BitVec.ofNat 64 (32 * k + 16)))
    (hs : SlotAt s ptr k a) : SlotAt t ptr k a :=
  ⟨h0.trans hs.1, h8.trans hs.2.1, h16.trans hs.2.2⟩

/-- A memory frame that avoids `[ptr + 32 k, ptr + 32 k + 24)` keeps slot `k`. -/
theorem slot_keep_mem {ranges : List (Nat × Nat)} {s t : MachineState} {ptr : Word} {k : Nat} {a : BitVec 256}
    (hp : PtrOk ptr) (hk : 32 * k + 24 ≤ 2048) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, r.2 ≤ ptr.toNat + 32 * k ∨ ptr.toNat + 32 * k + 24 ≤ r.1)
    (hs : SlotAt s ptr k a) : SlotAt t ptr k a := by
  have key : ∀ c, c ≤ 16 → t.getMem (ptr + BitVec.ofNat 64 (32 * k + c)) =
      s.getMem (ptr + BitVec.ofNat 64 (32 * k + c)) := fun c hc =>
    hm _ (fun r hrr => by have := hr r hrr; rw [arr_toNat hp (by omega)]; omega)
  exact slot_keep (by simpa using key 0 (by omega)) (key 8 (by omega)) (key 16 (by omega)) hs

theorem getD_rev_cons_lt {acc : List (BitVec 256)} {ans : BitVec 256} {k : Nat} (hk : k < acc.length) :
    (ans :: acc).reverse.getD k 0 = acc.reverse.getD k 0 := by
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hk)]

theorem getD_rev_cons_eq {acc : List (BitVec 256)} {ans : BitVec 256} :
    (ans :: acc).reverse.getD acc.length 0 = ans := by
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- Exact lockstep simulation of `sign_u_pair` (`uCode[15..55)`) against `bgsMerklePairM pos h`. -/
theorem uPair_loop (pos h half : Nat) (ptr : Word) (hp : PtrOk ptr)
    (hh : h < 32) (hhalf : 1 ≤ half ∧ half ≤ 32) :
    ∀ (rem gp : Nat) (rest acc : List (BitVec 256)) (s : MachineState),
      1 ≤ rem → gp + rem = half → acc.length = gp → rest.length = 2 * rem →
      s.pc = U0 + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x4 = BitVec.ofNat 64 (bgsWord1 pos 0 0) →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x9 = BitVec.ofNat 64 half →
      s.getReg .x18 = ptr →
      s.getReg .x3 = BitVec.ofNat 64 gp →
      (∀ k, k < gp → SlotAt s ptr k (acc.reverse.getD k 0)) →
      (∀ j, j < rest.length → SlotAt s ptr (2 * gp + j) (rest.getD j 0)) →
      SimRun signImage s (bgsMerklePairM pos h gp rest acc) (55 * rem)
        (fun t nxt cost =>
          t.pc = U0 + BitVec.ofNat 64 (4 * 55) ∧
          nxt.length = half ∧
          (∀ k, k < half → SlotAt t ptr k (nxt.getD k 0)) ∧
          RegsPreserved uPairClob s t ∧
          MemEqOutside (uPairMem ptr) s t ∧
          cost.steps = 55 * rem ∧ cost.cycles = 187 * rem ∧ cost.blocks = rem ∧ cost.calls = rem) := by
  have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
  have hp1 := hp.1; have hp2 := hp.2.1; have hp3 := hp.2.2
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro gp rest acc s _ hgpr hacc hrest hpc hx4 hx8 hx9 hx18 hx3 hdone hrem
    cases rest with
    | nil => simp at hrest
    | cons a rest1 =>
      cases rest1 with
      | nil => simp at hrest; omega
      | cons b rest' =>
        have hgp_lt : gp < half := by omega
        have hrest' : rest'.length = 2 * rem' := by simp at hrest; omega
        have hbase_read : ptr + (BitVec.ofNat 64 gp <<< 6) = ptr + BitVec.ofNat 64 (32 * (2 * gp)) := by
          rw [bv_ofNat_shl]; congr 2; omega
        have hbase_off : ∀ c : Nat, (ptr + (BitVec.ofNat 64 gp <<< 6)) + BitVec.ofNat 64 c =
            ptr + BitVec.ofNat 64 (32 * (2 * gp) + c) := fun c => by
          rw [hbase_read, arr_off]
        have ha_mem : SlotAt s ptr (2 * gp) a := by simpa using hrem 0 (by simp)
        have hb_mem : SlotAt s ptr (2 * gp + 1) b := by simpa using hrem 1 (by simp)
        -- 1. PairPre (`uCode[15..46)`): load the two children, pack `wireBgsMerkle` into `HBUF`
        have hoblPre : uSymPairPre.res.obligs s := by
          have h0 : accessValid (ptr + (BitVec.ofNat 64 gp <<< 6)) 8 = true := by
            rw [hbase_read]; exact arr_av hp (by omega) (by omega)
          have h8 : accessValid (ptr + (BitVec.ofNat 64 gp <<< 6) + 8#64) 8 = true := by
            rw [hbase_off 8]; exact arr_av hp (by omega) (by omega)
          have h16 : accessValid (ptr + (BitVec.ofNat 64 gp <<< 6) + 16#64) 8 = true := by
            rw [hbase_off 16]; exact arr_av hp (by omega) (by omega)
          have h32 : accessValid (ptr + (BitVec.ofNat 64 gp <<< 6) + 32#64) 8 = true := by
            rw [hbase_off 32]; exact arr_av hp (by omega) (by omega)
          have h40 : accessValid (ptr + (BitVec.ofNat 64 gp <<< 6) + 40#64) 8 = true := by
            rw [hbase_off 40]; exact arr_av hp (by omega) (by omega)
          have h48 : accessValid (ptr + (BitVec.ofNat 64 gp <<< 6) + 48#64) 8 = true := by
            rw [hbase_off 48]; exact arr_av hp (by omega) (by omega)
          simp only [Result.obligs, uSymPairPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hx18, hx3, hsh6, BitVec.add_zero, h0, h8, h16, h32, h40, h48]
          decide
        have hstPre := symRun_reloc uSymPairPre uIndepPairPre (uSub 15 30 (by omega)) s hpc hoblPre
        set s1 := uSymPairPre.res.st.toState s
          (uSymPairPre.res.pc.eval s + (U0 + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
        have hpc1 : s1.pc = U0 + BitVec.ofNat 64 (4 * 45) := by
          simp only [s1, SymState.toState_pc, uSymPairPre.res, E.eval]; decide
        have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s1 :=
          SymState.regsPreserved uPresPairPre s _
        have hmem1 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
          apply SymState.memEqOutside s _
          intro kv hkv addr ha
          have h0 := ha (0x1000, 0x1040) (by simp)
          simp only [uSymPairPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
        have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, uSymPairPre.res, RegFile.get, E.eval]
        have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, uSymPairPre.res, RegFile.get, E.eval, ADDR_HBUF]
        have hs1_x11 : s1.getReg .x11 = 64#64 := by simp [s1, uSymPairPre.res, RegFile.get, E.eval]
        have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, uSymPairPre.res, RegFile.get, E.eval, ADDR_HOUT]
        have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
          rw [CodeAt.fetch_at codeAt_u 45 _ uEcall s1 hpc1, decode_ecall]
        have hvalid : hashArgumentsValid s1 = true :=
          hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12
            le_rfl (by decide) (by decide) (by decide) (by decide)
        have hquery : hashInput s1 = wireBgsMerkle pos 0 h gp (merkleNodeOf a) (merkleNodeOf b) := by
          rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
          unfold wireBgsMerkle wireCircuit
          apply mkQuery_congr; intro j hj
          have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [s1, SymState.toState_getMem, uSymPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hx8, hsh6, hsh16, hsh28, hsh40, hsh41, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide,
              BitVec.reduceEq]
            rw [hbase_off 16, hbase_off 48, ha_mem.2.2,
                show 32 * (2 * gp) + 48 = 32 * (2 * gp + 1) + 16 by omega, hb_mem.2.2]
            exact pack_wireBgsMerkle_w0 h gp _ _ hh (by omega)
          · simp only [s1, SymState.toState_getMem, uSymPairPre.res, memEval, Addr.eval, E.eval,
              ADDR_HBUF, hx4, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide, BitVec.reduceEq]
            rfl
          · simp only [s1, SymState.toState_getMem, uSymPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_read]; exact ha_mem.1
          · simp only [s1, SymState.toState_getMem, uSymPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 8]; exact ha_mem.2.1
          · simp only [s1, SymState.toState_getMem, uSymPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 32, show 32 * (2 * gp) + 32 = 32 * (2 * gp + 1) by omega]; exact hb_mem.1
          · simp only [s1, SymState.toState_getMem, uSymPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 40, show 32 * (2 * gp) + 40 = 32 * (2 * gp + 1) + 8 by omega]; exact hb_mem.2.1
          · simp [s1, uSymPairPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
          · simp [s1, uSymPairPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
        have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
        have hPreSt : uSymPairPre.res.steps = 30 := rfl
        have hPreCy : uSymPairPre.res.cycles = 30 := rfl
        unfold bgsMerklePairM
        refine (SimRun.bind hPreHash (m₂ := 24 + 55 * rem')
          (P₂ := fun _ _ _ (t : MachineState) (nxt : List (BitVec 256)) (c : ExecCost) =>
            t.pc = U0 + BitVec.ofNat 64 (4 * 55) ∧
            nxt.length = half ∧
            (∀ k, k < half → SlotAt t ptr k (nxt.getD k 0)) ∧
            RegsPreserved uPairClob s t ∧
            MemEqOutside (uPairMem ptr) s t ∧
            c.steps = 24 + 55 * rem' ∧ c.cycles = 27 + 187 * rem' ∧ c.blocks = rem' ∧ c.calls = rem')
          (fun sH ans c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
            subst hsH
            have hpcH : (writeHash s1 ans).pc = U0 + BitVec.ofNat 64 (4 * 46) := by
              rw [writeHash_pc, hpc1]; decide
            have hwOut := writeHash_getMem_words s1 ans
            rw [hs1_x12] at hwOut
            obtain ⟨s2, hstT, hpc2, hs2_3, hslot2, hfar2, hregsT⟩ :=
              uPairTail_spec ptr hp gp half hgp_lt hhalf.2 ans (writeHash s1 ans) hpcH
                (by rw [writeHash_getReg, hregs1 .x3 (by decide), hx3])
                (by rw [writeHash_getReg, hregs1 .x9 (by decide), hx9])
                (by rw [writeHash_getReg, hregs1 .x18 (by decide), hx18])
                hwOut.1 hwOut.2.1 hwOut.2.2.1
            have hregs_s_s2 : RegsPreserved uPairClob s s2 :=
              (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans
                hregsT (by decide) (fun _ h => h)
            -- every array dword other than slot `gp` is untouched from `s` to `s2`
            have hkeep : ∀ off : Nat, off + 8 ≤ 2048 → off ≠ 32 * gp → off ≠ 32 * gp + 8 →
                off ≠ 32 * gp + 16 →
                s2.getMem (ptr + BitVec.ofNat 64 off) = s.getMem (ptr + BitVec.ofNat 64 off) := by
              intro off hoff h0 h8 h16
              have hoffn := arr_toNat hp (off := off) (by omega)
              rw [hfar2 _ (arr_ne hp (by omega) (by omega) h0) (arr_ne hp (by omega) (by omega) h8)
                    (arr_ne hp (by omega) (by omega) h16),
                  writeHash_getMem_ne s1 ans _
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h; rw [hoffn] at this
                        simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h; rw [hoffn] at this
                        simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h; rw [hoffn] at this
                        simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h; rw [hoffn] at this
                        simp [ADDR_HOUT] at this; omega),
                  hmem1 _ (fun r hr => by simp at hr; subst hr; right; rw [hoffn]; omega)]
            have hmem_s_s2 : MemEqOutside (uPairMem ptr) s s2 := by
              intro addr ha
              have h0 := ha (0x1000, 0x1040) (by simp [uPairMem])
              have h1 := ha (0x1200, 0x1220) (by simp [uPairMem])
              have h2 := ha (ptr.toNat, ptr.toNat + 2048) (by simp [uPairMem])
              have hne_wr : ∀ off : Nat, off < 2048 → addr ≠ ptr + BitVec.ofNat 64 off := fun off hoff heq => by
                rw [heq, arr_toNat hp (by omega)] at h2; omega
              rw [hfar2 addr (hne_wr _ (by omega)) (hne_wr _ (by omega)) (hne_wr _ (by omega)),
                  writeHash_getMem_ne s1 ans addr
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
                  hmem1 addr (fun r hr => by simp at hr; subst hr; exact h0)]
            have hdone2 : ∀ k, k < gp + 1 → SlotAt s2 ptr k ((ans :: acc).reverse.getD k 0) := by
              intro k hk
              by_cases hkl : k < gp
              · rw [getD_rev_cons_lt (by omega)]
                exact slot_keep (hkeep _ (by omega) (by omega) (by omega) (by omega))
                  (hkeep _ (by omega) (by omega) (by omega) (by omega))
                  (hkeep _ (by omega) (by omega) (by omega) (by omega)) (hdone k hkl)
              · have hkeq : k = acc.length := by omega
                rw [hkeq, getD_rev_cons_eq, hacc]; exact hslot2
            have hrest2 : ∀ j, j < rest'.length → SlotAt s2 ptr (2 * (gp + 1) + j) (rest'.getD j 0) := by
              intro j hj
              have hprev := hrem (j + 2) (by simp; omega)
              simp only [List.getD_cons_succ] at hprev
              rw [show 2 * (gp + 1) + j = 2 * gp + (j + 2) by omega]
              exact slot_keep (hkeep _ (by omega) (by omega) (by omega) (by omega))
                (hkeep _ (by omega) (by omega) (by omega) (by omega))
                (hkeep _ (by omega) (by omega) (by omega) (by omega)) hprev
            cases rem' with
            | zero =>
              have hrest_nil : rest' = [] := by
                cases rest' with | nil => rfl | cons _ _ => simp at hrest'
              subst hrest_nil
              have hge : ¬ (gp + 1 < half) := by omega
              rw [if_neg hge] at hpc2
              unfold bgsMerklePairM
              refine (SimRun.of_steps_val (ans :: acc).reverse hstT).conseq (by omega) ?_
              rintro t nxt c ⟨rfl, rfl, rfl⟩ _
              refine ⟨hpc2, by simp [hacc]; omega, fun k hk => hdone2 k (by omega),
                hregs_s_s2, hmem_s_s2, by simp, by simp, by simp, by simp⟩
            | succ rem'' =>
              have hlt : gp + 1 < half := by omega
              rw [if_pos hlt] at hpc2
              have hrec := ih (gp + 1) rest' (ans :: acc) s2
                (by omega) (by omega) (by simp [hacc]) hrest' hpc2
                (by rw [hregs_s_s2 .x4 (by decide), hx4])
                (by rw [hregs_s_s2 .x8 (by decide), hx8])
                (by rw [hregs_s_s2 .x9 (by decide), hx9])
                (by rw [hregs_s_s2 .x18 (by decide), hx18])
                hs2_3 hdone2 hrest2
              refine (SimRun.steps_then hstT hrec).conseq (by omega) ?_
              rintro t nxt c ⟨c', ⟨htpc, htlen, hbuf, hregs', hmem', hst', hcy', hbl', hca'⟩, _, rfl⟩ _
              exact ⟨htpc, htlen, hbuf,
                hregs_s_s2.trans hregs' (fun _ h => h) (fun _ h => h),
                hmem_s_s2.trans hmem',
                by simp [ExecCost.add, hst'] <;> omega,
                by simp [ExecCost.add, hcy'] <;> omega,
                by simp [ExecCost.add, hbl'],
                by simp [ExecCost.add, hca']⟩)).conseq (by omega) ?_
        rintro t nxt cost ⟨sH, ans, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
          ⟨htpc, htlen, hbuf, hregs, hmem, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
        refine ⟨htpc, htlen, hbuf, hregs, hmem, ?_, ?_, ?_, ?_⟩
        · simp only [ExecCost.add, hst2]; omega
        · simp only [ExecCost.add, hcy2, blocks_wireBgsMerkle, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul]; omega
        · simp only [ExecCost.add, hbl2, blocks_wireBgsMerkle]; omega
        · simp only [ExecCost.add, hca2]; omega


/-! ### 4. `sign_u_merged` (`uCode[58..72)`): the two level-`u - 1` nodes → `CHILD` -/

/-- `CHILD` (`0x2a40`) holds the merged forest-root children `c0`, `c1` (`hwots_child_to_hbuf` layout). -/
def ChildAt (s : MachineState) (c0 c1 : Node) : Prop :=
  s.getMem ADDR_CHILD = nodeLo0 c0 ∧
  s.getMem (ADDR_CHILD + 8#64) = nodeLo1 c0 ∧
  s.getMem (ADDR_CHILD + 16#64) = BitVec.ofNat 64 (nodeHiBit c0) ∧
  s.getMem (ADDR_CHILD + 32#64) = nodeLo0 c1 ∧
  s.getMem (ADDR_CHILD + 40#64) = nodeLo1 c1 ∧
  s.getMem (ADDR_CHILD + 48#64) = BitVec.ofNat 64 (nodeHiBit c1)

private theorem uMergedA_spec (ptr : Word) (hp : PtrOk ptr) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 58)) (hx18 : s.getReg .x18 = ptr) :
    ∃ t : MachineState, Steps signImage s 3 3 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 61) ∧
      t.getReg .x6 = 0x3000#64 ∧
      t.getMem ADDR_CHILD = s.getMem ptr ∧
      (∀ a : Word, a ≠ ADDR_CHILD → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x6, .x7] s t := by
  have hobl : uSymMergedA.res.obligs s := by
    simp only [Result.obligs, uSymMergedA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18,
      BitVec.add_zero]
    first
    | (simpa using arr_av hp (off := 0) (by omega) (by omega))
    | (refine ⟨?_, ?_⟩ <;> first | (simpa using arr_av hp (off := 0) (by omega) (by omega)) | decide)
  have hst := symRun_reloc uSymMergedA uIndepMergedA (uSub 58 3 (by omega)) s hpc hobl
  have hc : (12288#64 : Word) + 18446744073709550144#64 = ADDR_CHILD := by decide
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved uPresMergedA s _⟩
  · simp only [SymState.toState_pc, uSymMergedA.res, E.eval]; decide
  · simp only [SymState.toState_getReg, uSymMergedA.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  · rw [SymState.toState_getMem]
    simp only [uSymMergedA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx18, BitVec.add_zero]
    rw [if_pos (by decide)]
  · intro a ha
    rw [SymState.toState_getMem]
    simp only [uSymMergedA.res, memEval, Addr.eval, E.eval, BinOp.eval, hx18, BitVec.add_zero]
    rw [if_neg (by intro h; exact ha (h.trans (by decide)))]

private theorem uM8_spec (ptr : Word) (hp : PtrOk ptr) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 61)) (hx18 : s.getReg .x18 = ptr)
    (hx6 : s.getReg .x6 = 0x3000#64) :
    ∃ t : MachineState, Steps signImage s 2 2 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 63) ∧
      t.getMem (ADDR_CHILD + 8#64) = s.getMem (ptr + BitVec.ofNat 64 8) ∧
      (∀ a : Word, a ≠ ADDR_CHILD + 8#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x7] s t := by
  have hobl : uSymM8.res.obligs s := by
    simp only [Result.obligs, uSymM8.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, hx6]
    refine ⟨?_, ?_⟩ <;> first | exact arr_av hp (by omega) (by omega) | decide
  have hst := symRun_reloc uSymM8 uIndepM8 (uSub 61 2 (by omega)) s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved uPresM8 s _⟩
  · simp only [SymState.toState_pc, uSymM8.res, E.eval]; decide
  · rw [SymState.toState_getMem]
    simp only [uSymM8.res, memEval, Addr.eval, E.eval, hx18, hx6]
    first | rfl | (rw [if_pos (by decide)]) | (rw [if_pos (by decide)]; rfl)
  · intro a ha
    rw [SymState.toState_getMem]
    simp only [uSymM8.res, memEval, Addr.eval, E.eval, hx18, hx6]
    rw [if_neg (by intro h; exact ha (h.trans (by decide)))]

private theorem uM16_spec (ptr : Word) (hp : PtrOk ptr) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 63)) (hx18 : s.getReg .x18 = ptr)
    (hx6 : s.getReg .x6 = 0x3000#64) :
    ∃ t : MachineState, Steps signImage s 2 2 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 65) ∧
      t.getMem (ADDR_CHILD + 16#64) = s.getMem (ptr + BitVec.ofNat 64 16) ∧
      (∀ a : Word, a ≠ ADDR_CHILD + 16#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x7] s t := by
  have hobl : uSymM16.res.obligs s := by
    simp only [Result.obligs, uSymM16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, hx6]
    refine ⟨?_, ?_⟩ <;> first | exact arr_av hp (by omega) (by omega) | decide
  have hst := symRun_reloc uSymM16 uIndepM16 (uSub 63 2 (by omega)) s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved uPresM16 s _⟩
  · simp only [SymState.toState_pc, uSymM16.res, E.eval]; decide
  · rw [SymState.toState_getMem]
    simp only [uSymM16.res, memEval, Addr.eval, E.eval, hx18, hx6]
    first | rfl | (rw [if_pos (by decide)]) | (rw [if_pos (by decide)]; rfl)
  · intro a ha
    rw [SymState.toState_getMem]
    simp only [uSymM16.res, memEval, Addr.eval, E.eval, hx18, hx6]
    rw [if_neg (by intro h; exact ha (h.trans (by decide)))]

private theorem uM32_spec (ptr : Word) (hp : PtrOk ptr) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 65)) (hx18 : s.getReg .x18 = ptr)
    (hx6 : s.getReg .x6 = 0x3000#64) :
    ∃ t : MachineState, Steps signImage s 2 2 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 67) ∧
      t.getMem (ADDR_CHILD + 32#64) = s.getMem (ptr + BitVec.ofNat 64 32) ∧
      (∀ a : Word, a ≠ ADDR_CHILD + 32#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x7] s t := by
  have hobl : uSymM32.res.obligs s := by
    simp only [Result.obligs, uSymM32.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, hx6]
    refine ⟨?_, ?_⟩ <;> first | exact arr_av hp (by omega) (by omega) | decide
  have hst := symRun_reloc uSymM32 uIndepM32 (uSub 65 2 (by omega)) s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved uPresM32 s _⟩
  · simp only [SymState.toState_pc, uSymM32.res, E.eval]; decide
  · rw [SymState.toState_getMem]
    simp only [uSymM32.res, memEval, Addr.eval, E.eval, hx18, hx6]
    first | rfl | (rw [if_pos (by decide)]) | (rw [if_pos (by decide)]; rfl)
  · intro a ha
    rw [SymState.toState_getMem]
    simp only [uSymM32.res, memEval, Addr.eval, E.eval, hx18, hx6]
    rw [if_neg (by intro h; exact ha (h.trans (by decide)))]

private theorem uM40_spec (ptr : Word) (hp : PtrOk ptr) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 67)) (hx18 : s.getReg .x18 = ptr)
    (hx6 : s.getReg .x6 = 0x3000#64) :
    ∃ t : MachineState, Steps signImage s 2 2 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 69) ∧
      t.getMem (ADDR_CHILD + 40#64) = s.getMem (ptr + BitVec.ofNat 64 40) ∧
      (∀ a : Word, a ≠ ADDR_CHILD + 40#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x7] s t := by
  have hobl : uSymM40.res.obligs s := by
    simp only [Result.obligs, uSymM40.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, hx6]
    refine ⟨?_, ?_⟩ <;> first | exact arr_av hp (by omega) (by omega) | decide
  have hst := symRun_reloc uSymM40 uIndepM40 (uSub 67 2 (by omega)) s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved uPresM40 s _⟩
  · simp only [SymState.toState_pc, uSymM40.res, E.eval]; decide
  · rw [SymState.toState_getMem]
    simp only [uSymM40.res, memEval, Addr.eval, E.eval, hx18, hx6]
    first | rfl | (rw [if_pos (by decide)]) | (rw [if_pos (by decide)]; rfl)
  · intro a ha
    rw [SymState.toState_getMem]
    simp only [uSymM40.res, memEval, Addr.eval, E.eval, hx18, hx6]
    rw [if_neg (by intro h; exact ha (h.trans (by decide)))]

private theorem uM48_spec (ptr : Word) (hp : PtrOk ptr) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 69)) (hx18 : s.getReg .x18 = ptr)
    (hx6 : s.getReg .x6 = 0x3000#64) :
    ∃ t : MachineState, Steps signImage s 2 2 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 71) ∧
      t.getMem (ADDR_CHILD + 48#64) = s.getMem (ptr + BitVec.ofNat 64 48) ∧
      (∀ a : Word, a ≠ ADDR_CHILD + 48#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x7] s t := by
  have hobl : uSymM48.res.obligs s := by
    simp only [Result.obligs, uSymM48.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, hx6]
    refine ⟨?_, ?_⟩ <;> first | exact arr_av hp (by omega) (by omega) | decide
  have hst := symRun_reloc uSymM48 uIndepM48 (uSub 69 2 (by omega)) s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved uPresM48 s _⟩
  · simp only [SymState.toState_pc, uSymM48.res, E.eval]; decide
  · rw [SymState.toState_getMem]
    simp only [uSymM48.res, memEval, Addr.eval, E.eval, hx18, hx6]
    first | rfl | (rw [if_pos (by decide)]) | (rw [if_pos (by decide)]; rfl)
  · intro a ha
    rw [SymState.toState_getMem]
    simp only [uSymM48.res, memEval, Addr.eval, E.eval, hx18, hx6]
    rw [if_neg (by intro h; exact ha (h.trans (by decide)))]

/-- `sign_u_merged`: copy `R[0]`, `R[1]` (`merkleNodeOf c0`, `merkleNodeOf c1`) to `CHILD`. -/
theorem uMerged_spec (ptr : Word) (hp : PtrOk ptr) (c0 c1 : BitVec 256) (s : MachineState)
    (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 58)) (hx18 : s.getReg .x18 = ptr)
    (h0 : SlotAt s ptr 0 c0) (h1 : SlotAt s ptr 1 c1) :
    ∃ t : MachineState, Steps signImage s 13 13 t ∧ t.pc = U0 + BitVec.ofNat 64 (4 * 71) ∧
      ChildAt t (merkleNodeOf c0) (merkleNodeOf c1) ∧
      (∀ a : Word, (a.toNat < 0x2a40 ∨ 0x2a78 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x6, .x7] s t := by
  have hCh : ADDR_CHILD.toNat = 0x2a40 := rfl
  have hp2 := hp.2.2
  -- `ptr + off` never meets `CHILD`
  have hpc_ne : ∀ (off c : Nat), off ≤ 48 → c ≤ 48 → ptr + BitVec.ofNat 64 off ≠ ADDR_CHILD + BitVec.ofNat 64 c :=
    fun off c ho hc h => by
      have := congrArg BitVec.toNat h
      rw [arr_toNat hp (by omega), bv_add_small_toNat (by rw [hCh]; omega), hCh] at this; omega
  have hch_ne : ∀ (a b : Nat), a ≤ 48 → b ≤ 48 → a ≠ b →
      ADDR_CHILD + BitVec.ofNat 64 a ≠ ADDR_CHILD + BitVec.ofNat 64 b := fun a b ha hb hab h => by
    have := congrArg BitVec.toNat h
    rw [bv_add_small_toNat (by rw [hCh]; omega), bv_add_small_toNat (by rw [hCh]; omega)] at this; omega
  have hch0 : ADDR_CHILD = ADDR_CHILD + BitVec.ofNat 64 0 := by simp
  obtain ⟨sA, hstA, hpcA, hA6, hA0, hAo, hrA⟩ := uMergedA_spec ptr hp s hpc hx18
  have hA18 : sA.getReg .x18 = ptr := by rw [hrA .x18 (by decide), hx18]
  obtain ⟨s8, hst8, hpc8, h8v, h8o, hr8⟩ := uM8_spec ptr hp sA hpcA hA18 hA6
  have h8_6 : s8.getReg .x6 = 0x3000#64 := by rw [hr8 .x6 (by decide), hA6]
  have h8_18 : s8.getReg .x18 = ptr := by rw [hr8 .x18 (by decide), hA18]
  obtain ⟨s16, hst16, hpc16, h16v, h16o, hr16⟩ := uM16_spec ptr hp s8 hpc8 h8_18 h8_6
  have h16_6 : s16.getReg .x6 = 0x3000#64 := by rw [hr16 .x6 (by decide), h8_6]
  have h16_18 : s16.getReg .x18 = ptr := by rw [hr16 .x18 (by decide), h8_18]
  obtain ⟨s32, hst32, hpc32, h32v, h32o, hr32⟩ := uM32_spec ptr hp s16 hpc16 h16_18 h16_6
  have h32_6 : s32.getReg .x6 = 0x3000#64 := by rw [hr32 .x6 (by decide), h16_6]
  have h32_18 : s32.getReg .x18 = ptr := by rw [hr32 .x18 (by decide), h16_18]
  obtain ⟨s40, hst40, hpc40, h40v, h40o, hr40⟩ := uM40_spec ptr hp s32 hpc32 h32_18 h32_6
  have h40_6 : s40.getReg .x6 = 0x3000#64 := by rw [hr40 .x6 (by decide), h32_6]
  have h40_18 : s40.getReg .x18 = ptr := by rw [hr40 .x18 (by decide), h32_18]
  obtain ⟨t, hst48, hpc48, h48v, h48o, hr48⟩ := uM48_spec ptr hp s40 hpc40 h40_18 h40_6
  -- reads of the array see `s`
  have rd : ∀ off : Nat, off ≤ 48 → ∀ u : MachineState,
      (∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) → u.getMem a = s.getMem a) →
      u.getMem (ptr + BitVec.ofNat 64 off) = s.getMem (ptr + BitVec.ofNat 64 off) :=
    fun off ho u hu => hu _ (fun c hc => hpc_ne off c ho hc)
  have hfr : ∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) →
      t.getMem a = s.getMem a := by
    intro a ha
    rw [h48o a (ha 48 (by omega)), h40o a (ha 40 (by omega)), h32o a (ha 32 (by omega)),
      h16o a (ha 16 (by omega)), h8o a (ha 8 (by omega)), hAo a (by rw [hch0]; exact ha 0 (by omega))]
  have hfrA : ∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) → sA.getMem a = s.getMem a :=
    fun a ha => hAo a (by rw [hch0]; exact ha 0 (by omega))
  have hfr8 : ∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) → s8.getMem a = s.getMem a :=
    fun a ha => (h8o a (ha 8 (by omega))).trans (hfrA a ha)
  have hfr16 : ∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) → s16.getMem a = s.getMem a :=
    fun a ha => (h16o a (ha 16 (by omega))).trans (hfr8 a ha)
  have hfr32 : ∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) → s32.getMem a = s.getMem a :=
    fun a ha => (h32o a (ha 32 (by omega))).trans (hfr16 a ha)
  have hfr40 : ∀ a : Word, (∀ c, c ≤ 48 → a ≠ ADDR_CHILD + BitVec.ofNat 64 c) → s40.getMem a = s.getMem a :=
    fun a ha => (h40o a (ha 40 (by omega))).trans (hfr32 a ha)
  have hs0 : s.getMem ptr = nodeLo0 (merkleNodeOf c0) := by simpa using h0.1
  have hs8 : s.getMem (ptr + BitVec.ofNat 64 8) = nodeLo1 (merkleNodeOf c0) := by simpa using h0.2.1
  have hs16 : s.getMem (ptr + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf c0)) := by
    simpa using h0.2.2
  have hs32 : s.getMem (ptr + BitVec.ofNat 64 32) = nodeLo0 (merkleNodeOf c1) := by simpa using h1.1
  have hs40 : s.getMem (ptr + BitVec.ofNat 64 40) = nodeLo1 (merkleNodeOf c1) := by simpa using h1.2.1
  have hs48 : s.getMem (ptr + BitVec.ofNat 64 48) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf c1)) := by
    simpa using h1.2.2
  have k0 : t.getMem ADDR_CHILD = sA.getMem ADDR_CHILD := by
    rw [h48o _ (by rw [hch0]; exact hch_ne 0 48 (by omega) (by omega) (by omega)),
      h40o _ (by rw [hch0]; exact hch_ne 0 40 (by omega) (by omega) (by omega)),
      h32o _ (by rw [hch0]; exact hch_ne 0 32 (by omega) (by omega) (by omega)),
      h16o _ (by rw [hch0]; exact hch_ne 0 16 (by omega) (by omega) (by omega)),
      h8o _ (by rw [hch0]; exact hch_ne 0 8 (by omega) (by omega) (by omega))]
  refine ⟨t, Steps.of_eq (((((hstA.trans hst8).trans hst16).trans hst32).trans hst40).trans hst48) rfl rfl,
    hpc48, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [k0, hA0, hs0]
  · rw [h48o _ (hch_ne 8 48 (by omega) (by omega) (by omega)), h40o _ (hch_ne 8 40 (by omega) (by omega) (by omega)),
      h32o _ (hch_ne 8 32 (by omega) (by omega) (by omega)), h16o _ (hch_ne 8 16 (by omega) (by omega) (by omega)),
      h8v, rd 8 (by omega) sA hfrA, hs8]
  · rw [h48o _ (hch_ne 16 48 (by omega) (by omega) (by omega)), h40o _ (hch_ne 16 40 (by omega) (by omega) (by omega)),
      h32o _ (hch_ne 16 32 (by omega) (by omega) (by omega)), h16v, rd 16 (by omega) s8 hfr8, hs16]
  · rw [h48o _ (hch_ne 32 48 (by omega) (by omega) (by omega)), h40o _ (hch_ne 32 40 (by omega) (by omega) (by omega)),
      h32v, rd 32 (by omega) s16 hfr16, hs32]
  · rw [h48o _ (hch_ne 40 48 (by omega) (by omega) (by omega)), h40v, rd 40 (by omega) s32 hfr32, hs40]
  · rw [h48v, rd 48 (by omega) s40 hfr40, hs48]
  · intro a ha
    apply hfr a
    intro c hc h
    rw [h, bv_add_small_toNat (by rw [hCh]; omega), hCh] at ha; omega
  · exact ((((hrA.trans hr8 (c := [.x6, .x7]) (by decide) (by decide)).trans hr16 (c := [.x6, .x7]) (by decide)
      (by decide)).trans hr32 (c := [.x6, .x7]) (by decide) (by decide)).trans hr40 (c := [.x6, .x7]) (by decide)
      (by decide)).trans hr48 (c := [.x6, .x7]) (by decide) (by decide)


/-! ### 5. `sign_u_level` head: sibling auth node → `NARR[141 + h]`, `beq s0, 2` -/

theorem getD_rev_cons_lt' {α : Type} {acc : List α} {x d : α} {k : Nat} (hk : k < acc.length) :
    (x :: acc).reverse.getD k d = acc.reverse.getD k d := by
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hk)]

theorem getD_rev_cons_eq' {α : Type} {acc : List α} {x d : α} :
    (x :: acc).reverse.getD acc.length d = x := by
  rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

private theorem xor1_bv (idx : Nat) (h : idx < 8) :
    BitVec.ofNat 64 idx ^^^ 1#64 = BitVec.ofNat 64 (idx ^^^ 1) := by
  interval_cases idx <;> decide

private theorem xor1_lt (idx : Nat) (h : idx < 8) : idx ^^^ 1 < 8 := by
  interval_cases idx <;> decide

private theorem uLvlHead_spec (ptr : Word) (hp : PtrOk ptr) (h idx : Nat) (cur : List (BitVec 256))
    (hh : h ≤ 2) (hidx : idx < 8) (hsib : idx ^^^ 1 < cur.length)
    (s : MachineState) (hpc : s.pc = U0 + BitVec.ofNat 64 (4 * 3))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 h) (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hx18 : s.getReg .x18 = ptr)
    (hslot : SlotAt s ptr (idx ^^^ 1) (cur.getD (idx ^^^ 1) 0)) :
    ∃ t : MachineState, Steps signImage s 17 17 t ∧
      t.pc = (if h = 2 then U0 + BitVec.ofNat 64 (4 * 58) else U0 + BitVec.ofNat 64 (4 * 13)) ∧
      NarrAt t (141 + h) (merkleNodeOf (cur.getD (idx ^^^ 1) 0)) ∧
      (∀ j nd', j < N_NARR → j ≠ 141 + h → NarrAt s j nd' → NarrAt t j nd') ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * (141 + h) ∨ 0x3000 + 32 * (141 + h) + 24 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hx1 := xor1_lt idx hidx
  have hsl : BitVec.ofNat 64 (idx ^^^ 1) <<< 5 = BitVec.ofNat 64 (32 * (idx ^^^ 1)) := by
    rw [bv_ofNat_shl]; congr 1; omega
  -- LvlPre (`uCode[3..10)`)
  have hobl : uSymLvlPre.res.obligs s := by
    simp only [Result.obligs, uSymLvlPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx19, hx18, hsh5, xor1_bv idx hidx, hsl, arr_off, BitVec.add_zero]
    refine ⟨?_, ?_, ?_⟩ <;> exact arr_av hp (by omega) (by omega)
  have hst0 := symRun_reloc uSymLvlPre uIndepLvlPre (uSub 3 7 (by omega)) s hpc hobl
  set s1 := uSymLvlPre.res.st.toState s
    (uSymLvlPre.res.pc.eval s + (U0 + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
  have hpc1 : s1.pc = U0 + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, uSymLvlPre.res, E.eval]; decide
  have hr1 : RegsPreserved [.x5, .x10, .x14, .x15, .x16] s s1 := SymState.regsPreserved uPresLvlPre s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil uMemNilLvlPre s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (141 + h) := by
    simp only [s1, SymState.toState_getReg, uSymLvlPre.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rw [show (141#64 : Word) = BitVec.ofNat 64 141 from rfl, bv_ofNat_add, Nat.add_comm]
  have hs1_14 : s1.getReg .x14 = nodeLo0 (merkleNodeOf (cur.getD (idx ^^^ 1) 0)) := by
    simp only [s1, SymState.toState_getReg, uSymLvlPre.res, RegFile.get, E.eval, BinOp.eval,
      hx19, hx18, hsh5, xor1_bv idx hidx, hsl, BitVec.add_zero]
    exact hslot.1
  have hs1_15 : s1.getReg .x15 = nodeLo1 (merkleNodeOf (cur.getD (idx ^^^ 1) 0)) := by
    simp only [s1, SymState.toState_getReg, uSymLvlPre.res, RegFile.get, E.eval, BinOp.eval,
      hx19, hx18, hsh5, xor1_bv idx hidx, hsl, arr_off]
    exact hslot.2.1
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (cur.getD (idx ^^^ 1) 0))) := by
    simp only [s1, SymState.toState_getReg, uSymLvlPre.res, RegFile.get, E.eval, BinOp.eval,
      hx19, hx18, hsh5, xor1_bv idx hidx, hsl, arr_off]
    exact hslot.2.2
  -- call write_sig_node
  have hst1 := uCallWSN s1 hpc1
  set s2 := (s1.setReg .x1 (U0 + BitVec.ofNat 64 (4 * 11))).setPC AutoLayout.SG_PC_write_sig_node with hs2def
  have hr2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s3, hst2, hpc3, hnarr, hother, hfar, hr3⟩ :=
    writeSigNode_narr codeAt_writeSigNode_sign s2 rfl (141 + h) (by unfold N_NARR; omega)
      (by rw [hr2 .x10 (by decide), hs1_10]) (merkleNodeOf (cur.getD (idx ^^^ 1) 0))
      (by rw [hr2 .x14 (by decide), hs1_14]) (by rw [hr2 .x15 (by decide), hs1_15])
      (by rw [hr2 .x16 (by decide), hs1_16])
  have hpc3' : s3.pc = U0 + BitVec.ofNat 64 (4 * 11) := by
    rw [hpc3, hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_and_not1_even (by decide)
  have hr13 : RegsPreserved ([.x5, .x10, .x14, .x15, .x16] ++ [.x1] ++ writeSigNodeClob) s s3 :=
    rpApp (rpApp hr1 hr2) hr3
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 h := by rw [hr13 .x8 (by decide), hx8]
  -- LvlChk (`li t0, 2; beq s0, t0, sign_u_merged`)
  have hst3 := symRun_reloc uSymLvlChk uIndepLvlChk (uSub 11 2 (by omega)) s3 hpc3'
    (by simp only [Result.obligs, uSymLvlChk.res, Oblig.all])
  set t := uSymLvlChk.res.st.toState s3
    (uSymLvlChk.res.pc.eval s3 + (U0 + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hr4 : RegsPreserved [.x5] s3 t := SymState.regsPreserved uPresLvlChk s3 _
  have hm4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil uMemNilLvlChk s3 _
  have hbeq : (BitVec.ofNat 64 h == 2#64) = decide (h = 2) := by interval_cases h <;> decide
  refine ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_,
    ⟨by rw [hm4]; exact hnarr.1, by rw [hm4]; exact hnarr.2.1, by rw [hm4]; exact hnarr.2.2⟩,
    fun j nd' hj hne hjs => ?_, fun a ha => ?_, ?_⟩
  · simp only [t, SymState.toState_pc, uSymLvlChk.res, E.eval, CmpOp.eval, hs3_8, hbeq]
    by_cases h2 : h = 2
    · simp only [h2, decide_true, ↓reduceIte]; decide
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · have hj2 : NarrAt s2 j nd' := by
      obtain ⟨e0, e8, e16⟩ := hjs
      exact ⟨by rw [hm2, hm1, e0], by rw [hm2, hm1, e8], by rw [hm2, hm1, e16]⟩
    obtain ⟨e0, e8, e16⟩ := hother j nd' hj hne hj2
    exact ⟨by rw [hm4, e0], by rw [hm4, e8], by rw [hm4, e16]⟩
  · rw [hm4, hfar a ha, hm2, hm1]
  · exact hr13.trans hr4 (by decide) (by decide)

/-! ### 6. Level loop ↔ `bgsMerkleReduceM` -/

/-- Registers the forest reduce clobbers (keeps `sp`, `tp`, `s2 = R`, `s4..s11`). -/
def uLvlClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x19, .x28, .x29, .x30, .x31]

/-- Memory the forest reduce writes: `HBUF`, `HOUT`, the `R` array, `NARR[141..144)`, `CHILD`. -/
def uLvlMem (ptr : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (ptr.toNat, ptr.toNat + 2048),
   (0x3000 + 32 * 141, 0x3000 + 32 * 143 + 24), (0x2a40, 0x2a78)]

def uLvlSteps : Nat → Nat
  | 0 => 30
  | r + 1 => 22 + 55 * 2 ^ (r + 1) + uLvlSteps r

def uLvlCycles : Nat → Nat
  | 0 => 30
  | r + 1 => 22 + 187 * 2 ^ (r + 1) + uLvlCycles r

private theorem narr_frame_ok (ptr : Word) (hp : PtrOk ptr) :
    ∀ r ∈ uPairMem ptr, r.2 ≤ 0x3000 ∨ 0x46a0 ≤ r.1 := by
  intro r hr
  have := hp.2.2
  simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> (dsimp only) <;> omega

theorem uLevel_spec (pos : Nat) (ptr : Word) (hp : PtrOk ptr) :
    ∀ (rem h idx : Nat) (cur : List (BitVec 256)) (auth : List Node) (s : MachineState),
      h + rem = 2 → cur.length = 2 ^ (rem + 1) → idx < 2 ^ (rem + 1) → auth.length = h →
      s.pc = U0 + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x4 = BitVec.ofNat 64 (bgsWord1 pos 0 0) →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x9 = BitVec.ofNat 64 (2 ^ (rem + 1)) →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x18 = ptr →
      (∀ k, k < cur.length → SlotAt s ptr k (cur.getD k 0)) →
      (∀ i, i < h → NarrAt s (141 + i) (auth.reverse.getD i 0)) →
      SimRun signImage s (bgsMerkleReduceM pos rem h idx cur auth) (uLvlSteps rem)
        (fun t res cost =>
          t.pc = U0 + BitVec.ofNat 64 (4 * 71) ∧
          res.1.length = 2 ∧ res.2.length = 2 ∧
          (∀ i, i < 2 → NarrAt t (141 + i) (res.2.getD i 0)) ∧
          NarrAt t 143 (merkleNodeOf (res.1.getD (idx / 2 ^ rem ^^^ 1) 0)) ∧
          ChildAt t (merkleNodeOf (res.1.getD 0 0)) (merkleNodeOf (res.1.getD 1 0)) ∧
          RegsPreserved uLvlClob s t ∧
          MemEqOutside (uLvlMem ptr) s t ∧
          cost.steps = uLvlSteps rem ∧ cost.cycles = uLvlCycles rem ∧
          cost.blocks = 2 ^ (rem + 1) - 2 ∧ cost.calls = 2 ^ (rem + 1) - 2) := by
  have hp3 := hp.2.2
  intro rem
  induction rem with
  | zero =>
    intro h idx cur auth s hh hlen hidx hauth hpc hx4 hx8 hx9 hx19 hx18 hslots hnarr
    have h2 : h = 2 := by omega
    subst h2
    have hidx2 : idx < 2 := by simpa using hidx
    have hlen2 : cur.length = 2 := by simpa using hlen
    have hsib : idx ^^^ 1 < 2 := by interval_cases idx <;> decide
    obtain ⟨t1, hst1, hpc1, hn1, ho1, hf1, hr1⟩ :=
      uLvlHead_spec ptr hp 2 idx cur (le_refl _) (by omega) (by omega) s hpc hx8 hx19 hx18
        (hslots _ (by omega))
    rw [if_pos rfl] at hpc1
    have hkeep1 : ∀ k, k < 2 → SlotAt t1 ptr k (cur.getD k 0) := fun k hk =>
      slot_keep (hf1 _ (Or.inl (by rw [arr_toNat hp (by omega)]; omega)))
        (hf1 _ (Or.inl (by rw [arr_toNat hp (by omega)]; omega)))
        (hf1 _ (Or.inl (by rw [arr_toNat hp (by omega)]; omega))) (hslots k (by omega))
    obtain ⟨t, hst2, hpc2, hch, hf2, hr2⟩ :=
      uMerged_spec ptr hp (cur.getD 0 0) (cur.getD 1 0) t1 hpc1 (by rw [hr1 .x18 (by decide), hx18])
        (hkeep1 0 (by omega)) (hkeep1 1 (by omega))
    have hm2 : MemEqOutside [(0x2a40, 0x2a78)] t1 t := fun a ha => hf2 a (ha (0x2a40, 0x2a78) (by simp))
    unfold bgsMerkleReduceM
    refine (SimRun.of_steps_val (cur, auth.reverse) (hst1.trans hst2)).conseq (by simp [uLvlSteps]) ?_
    rintro u res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨hpc2, hlen2, by simp [hauth], fun i hi => ?_, ?_, hch,
      (hr1.trans hr2 (by decide) (by decide)), fun a ha => ?_, rfl, rfl, by simp, by simp⟩
    · have n0 := hnarr i (by omega)
      have n1 := ho1 _ _ (by unfold N_NARR; omega) (by omega) n0
      exact NarrAt.of_memEqOutside (by unfold N_NARR; omega) hm2 (by simp) n1
    · simpa using NarrAt.of_memEqOutside (by unfold N_NARR; omega) hm2 (by simp) hn1
    · rw [hf2 a (ha (0x2a40, 0x2a78) (by simp [uLvlMem])), hf1 a (by
        have := ha _ (show (0x3000 + 32 * 141, 0x3000 + 32 * 143 + 24) ∈ uLvlMem ptr by simp [uLvlMem])
        omega)]
  | succ rem ih =>
    intro h idx cur auth s hh hlen hidx hauth hpc hx4 hx8 hx9 hx19 hx18 hslots hnarr
    have hrem1 : rem ≤ 1 := by omega
    have hh1 : h ≤ 1 := by omega
    have hpow : 2 ^ (rem + 1 + 1) = 2 * 2 ^ (rem + 1) := by rw [pow_succ]; ring
    have hhalf : 2 ^ (rem + 1) ≤ 4 := by interval_cases rem <;> decide
    have hhalf1 : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_two_pow
    have hidx8 : idx < 8 := by interval_cases rem <;> simp at hidx <;> omega
    have hsib : idx ^^^ 1 < cur.length := by
      rw [hlen]
      interval_cases rem <;> simp at hidx ⊢ <;> interval_cases idx <;> decide
    obtain ⟨t1, hst1, hpc1, hn1, ho1, hf1, hr1⟩ :=
      uLvlHead_spec ptr hp h idx cur (by omega) hidx8 hsib s hpc hx8 hx19 hx18 (hslots _ hsib)
    rw [if_neg (by omega)] at hpc1
    -- LvlMid: `srli s1, s1, 1; li gp, 0`
    have hstM := symRun_reloc uSymLvlMid uIndepLvlMid (uSub 13 2 (by omega)) t1 hpc1
      (by simp only [Result.obligs, uSymLvlMid.res, Oblig.all])
    set t2 := uSymLvlMid.res.st.toState t1
      (uSymLvlMid.res.pc.eval t1 + (U0 + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
    have hpc2 : t2.pc = U0 + BitVec.ofNat 64 (4 * 15) := by
      simp only [t2, SymState.toState_pc, uSymLvlMid.res, E.eval]; decide
    have hrM : RegsPreserved [.x3, .x9] t1 t2 := SymState.regsPreserved uPresLvlMid t1 _
    have hmM : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil uMemNilLvlMid t1 _
    have hr12 : RegsPreserved [.x1, .x3, .x5, .x6, .x9, .x10, .x14, .x15, .x16] s t2 :=
      hr1.trans hrM (by decide) (by decide)
    have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 (2 ^ (rem + 1)) := by
      simp only [t2, SymState.toState_getReg, uSymLvlMid.res, RegFile.get, E.eval, BinOp.eval,
        hr1 .x9 (by decide), hx9]
      interval_cases rem <;> decide
    have ht2_3 : t2.getReg .x3 = BitVec.ofNat 64 0 := by
      simp only [t2, SymState.toState_getReg, uSymLvlMid.res, RegFile.get, E.eval]
    have hslots2 : ∀ k, k < cur.length → SlotAt t2 ptr k (cur.getD k 0) := fun k hk =>
      slot_keep (by rw [hmM]; exact hf1 _ (Or.inl (by rw [arr_toNat hp (by rw [hlen] at hk; omega)]; omega)))
        (by rw [hmM]; exact hf1 _ (Or.inl (by rw [arr_toNat hp (by rw [hlen] at hk; omega)]; omega)))
        (by rw [hmM]; exact hf1 _ (Or.inl (by rw [arr_toNat hp (by rw [hlen] at hk; omega)]; omega)))
        (hslots k hk)
    have hMst : uSymLvlMid.res.steps = 2 := rfl
    have hMcy : uSymLvlMid.res.cycles = 2 := rfl
    -- pair loop
    have hPair := uPair_loop pos h (2 ^ (rem + 1)) ptr hp (by omega) ⟨hhalf1, by omega⟩
      (2 ^ (rem + 1)) 0 cur [] t2 hhalf1 (by omega) rfl (by rw [hlen, hpow]) hpc2
      (by rw [hr12 .x4 (by decide), hx4]) (by rw [hr12 .x8 (by decide), hx8]) ht2_9
      (by rw [hr12 .x18 (by decide), hx18]) ht2_3 (fun k hk => absurd hk (by omega))
      (fun j hj => by simpa using hslots2 j hj)
    rw [bgsMerkleReduceM]
    refine (SimRun.steps_then (hst1.trans hstM) (SimRun.bind hPair
      (m₂ := 3 + uLvlSteps rem)
      (P₂ := fun _ _ _ (t : MachineState) (res : List (BitVec 256) × List Node) (c : ExecCost) =>
          t.pc = U0 + BitVec.ofNat 64 (4 * 71) ∧
          res.1.length = 2 ∧ res.2.length = 2 ∧
          (∀ i, i < 2 → NarrAt t (141 + i) (res.2.getD i 0)) ∧
          NarrAt t 143 (merkleNodeOf (res.1.getD (idx / 2 ^ (rem + 1) ^^^ 1) 0)) ∧
          ChildAt t (merkleNodeOf (res.1.getD 0 0)) (merkleNodeOf (res.1.getD 1 0)) ∧
          RegsPreserved uLvlClob s t ∧
          MemEqOutside (uLvlMem ptr) s t ∧
          c.steps = 3 + uLvlSteps rem ∧ c.cycles = 3 + uLvlCycles rem ∧
          c.blocks = 2 ^ (rem + 1) - 2 ∧ c.calls = 2 ^ (rem + 1) - 2)
      (fun t3 nxt cP ⟨h3pc, h3len, h3slots, h3r, h3m, _, _, _, _⟩ _ => by
        have hr_s_t3 : RegsPreserved uLvlClob s t3 :=
          hr12.trans h3r (by decide) (by decide)
        -- LvlNext: `srli s3, s3, 1; addi s0, s0, 1; j sign_u_level`
        have hstN := symRun_reloc uSymLvlNext uIndepLvlNext (uSub 55 3 (by omega)) t3 h3pc
          (by simp only [Result.obligs, uSymLvlNext.res, Oblig.all])
        set t4 := uSymLvlNext.res.st.toState t3
          (uSymLvlNext.res.pc.eval t3 + (U0 + BitVec.ofNat 64 (4 * 55) - 0x1000#64))
        have hpc4 : t4.pc = U0 + BitVec.ofNat 64 (4 * 3) := by
          simp only [t4, SymState.toState_pc, uSymLvlNext.res, E.eval]; decide
        have hrN : RegsPreserved [.x8, .x19] t3 t4 := SymState.regsPreserved uPresLvlNext t3 _
        have hmN : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil uMemNilLvlNext t3 _
        have hr_s_t4 : RegsPreserved uLvlClob s t4 := hr_s_t3.trans hrN (fun _ h => h) (by decide)
        have h4_19 : t4.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
          simp only [t4, SymState.toState_getReg, uSymLvlNext.res, RegFile.get, E.eval, BinOp.eval,
            h3r .x19 (by decide), hr12 .x19 (by decide), hx19]
          rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shr_small (by omega)]; rfl
        have h4_8 : t4.getReg .x8 = BitVec.ofNat 64 (h + 1) := by
          simp only [t4, SymState.toState_getReg, uSymLvlNext.res, RegFile.get, E.eval, BinOp.eval,
            h3r .x8 (by decide), hr12 .x8 (by decide), hx8]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        -- `NARR[141 + i]` for `i ≤ h` at `t4`
        have hnarr4 : ∀ i, i < h + 1 →
            NarrAt t4 (141 + i) ((merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth).reverse.getD i 0) := by
          intro i hi
          have hk : 141 + i < N_NARR := by unfold N_NARR; omega
          have hat1 : NarrAt t1 (141 + i) ((merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth).reverse.getD i 0) := by
            by_cases hih : i < h
            · rw [getD_rev_cons_lt' (by omega)]
              exact ho1 _ _ hk (by omega) (hnarr i hih)
            · have hieq : i = auth.length := by omega
              rw [hieq, getD_rev_cons_eq']; rw [hauth]; exact hn1
          have hat2 : NarrAt t2 (141 + i) _ :=
            NarrAt.of_memEqOutside hk (ranges := []) (fun a _ => hmM a) (by simp) hat1
          have hat3 := NarrAt.of_memEqOutside hk h3m (narr_frame_ok ptr hp) hat2
          exact NarrAt.of_memEqOutside hk (ranges := []) (fun a _ => hmN a) (by simp) hat3
        have hrec := ih (h + 1) (idx / 2) nxt (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth) t4
          (by omega) h3len (by rw [hpow] at hidx; omega) (by simp [hauth]) hpc4
          (by rw [hr_s_t4 .x4 (by decide), hx4]) h4_8
          (by rw [hrN .x9 (by decide), h3r .x9 (by decide), ht2_9])
          h4_19 (by rw [hr_s_t4 .x18 (by decide), hx18])
          (fun k hk => by
            have := h3slots k (by omega)
            exact slot_keep (by rw [hmN]) (by rw [hmN]) (by rw [hmN]) this)
          hnarr4
        refine (SimRun.steps_then hstN hrec).conseq le_rfl ?_
        rintro t res c ⟨c', ⟨htpc, hl1, hl2, hn, h143, hchild, hrT, hmT, hst', hcy', hbl', hca'⟩, _, rfl⟩ _
        have hdiv : idx / 2 ^ (rem + 1) = idx / 2 / 2 ^ rem := by
          rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
        refine ⟨htpc, hl1, hl2, hn, by rw [hdiv]; exact h143, hchild,
          hr_s_t4.trans hrT (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, ?_, ?_⟩
        · have hm_t2_t4 : MemEqOutside (uLvlMem ptr) t2 t4 := fun a ha => by
            rw [hmN a, h3m a (fun r hr => by
              simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ha _ (by simp [uLvlMem])
              · exact ha _ (by simp [uLvlMem])
              · exact ha _ (by simp [uLvlMem]))]
          have hm_s_t2 : MemEqOutside (uLvlMem ptr) s t2 := fun a ha => by
            rw [hmM a, hf1 a (by
              have := ha _ (show (0x3000 + 32 * 141, 0x3000 + 32 * 143 + 24) ∈ uLvlMem ptr by simp [uLvlMem])
              omega)]
          exact (hm_s_t2.trans hm_t2_t4).trans hmT
        · simp only [ExecCost.add, hst']; rfl
        · simp only [ExecCost.add, hcy']; rfl
        · simp only [ExecCost.add, hbl'] <;> omega
        · simp only [ExecCost.add, hca'] <;> omega))).conseq (by simp only [uLvlSteps]; omega) ?_
    rintro t res cost ⟨c0, ⟨t3, nxt, cP, cR, ⟨_, _, _, _, _, hPst, hPcy, hPbl, hPca⟩, _,
      ⟨htpc, hl1, hl2, hn, h143, hchild, hrT, hmT, hRst, hRcy, hRbl, hRca⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨htpc, hl1, hl2, hn, h143, hchild, hrT, hmT, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add, hPst, hRst, uLvlSteps]; omega
    · simp only [ExecCost.add, hPcy, hRcy, uLvlCycles]; omega
    · simp only [ExecCost.add, hPbl, hRbl]; rw [hpow]; omega
    · simp only [ExecCost.add, hPca, hRca]; rw [hpow]; omega


/-! ### 7. Top level: `li s0, 0; li s1, 8; mv s3, s6` + the `u - 1 = 2` reduce levels + merged exit -/

theorem uLvlSteps_two : 3 + uLvlSteps 2 = 407 := by decide
theorem uLvlCycles_two : 3 + uLvlCycles 2 = 1199 := by decide

/-- **Inline signer forest reduce** (`sign` `_start` words `141..213`, `0x1234 → 0x1358`). From the layer-0
    owner roots `roots` (`R` array at `s2 = ptr`, `merkleNodeOf` form, as `bgs_build_owner` leaves them) and
    `s6 = uIdx`, it runs `Scheme.bgsMerkleReduceM pos (BGS_U - 1) 0 uIdx roots []` in exact query lockstep
    (`6` `wireBgsMerkle` queries) and leaves exactly what `Scheme.bgsSignFtsM` consumes:
    - the two auth nodes `res.2` at `NARR[narrForestAuth 0]`, `NARR[narrForestAuth 1]`;
    - the third auth node `merkleNodeOf (res.1.getD (uIdx / 2 ^ (BGS_U - 1) ^^^ 1) 0)` at `NARR[narrForestAuth 2]`;
    - the merged forest-root children `(merkleNodeOf res.1[0], merkleNodeOf res.1[1])` at `CHILD`.
    `414` steps, `1206` cycles. -/
theorem bgsMerkleReduce_spec (pos uIdx : Nat) (roots : List (BitVec 256)) (ptr : Word) (s : MachineState)
    (hu : uIdx < 8) (hlen : roots.length = 8) (hptr : ptr = ADDR_RNEXT ∨ ptr = ADDR_RCUR)
    (hpc : s.pc = U0)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 (bgsWord1 pos 0 0))
    (hx18 : s.getReg .x18 = ptr)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 uIdx)
    (hroots : RootArrayAt s ptr roots) :
    SimRun signImage s (bgsMerkleReduceM pos (BGS_U - 1) 0 uIdx roots []) (3 + uLvlSteps 2)
      (fun t res cost =>
        t.pc = U0 + BitVec.ofNat 64 (4 * 71) ∧
        res.1.length = 2 ∧ res.2.length = 2 ∧
        (∀ i, i < 2 → NarrAt t (narrForestAuth i) (res.2.getD i 0)) ∧
        NarrAt t (narrForestAuth 2) (merkleNodeOf (res.1.getD (uIdx / 2 ^ (BGS_U - 1) ^^^ 1) 0)) ∧
        ChildAt t (merkleNodeOf (res.1.getD 0 0)) (merkleNodeOf (res.1.getD 1 0)) ∧
        RegsPreserved uLvlClob s t ∧
        MemEqOutside (uLvlMem ptr) s t ∧
        cost.steps = 3 + uLvlSteps 2 ∧ cost.cycles = 3 + uLvlCycles 2 ∧
        cost.blocks = 6 ∧ cost.calls = 6) := by
  have hp := ptrOk_of ptr hptr
  have hU : BGS_U - 1 = 2 := rfl
  rw [hU]
  have hst0 := symRun_reloc uSymInit uIndepInit (uSub 0 3 (by omega)) s
    (by rw [hpc]; decide) (by simp only [Result.obligs, uSymInit.res, Oblig.all])
  set s1 := uSymInit.res.st.toState s
    (uSymInit.res.pc.eval s + (U0 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = U0 + BitVec.ofNat 64 (4 * 3) := by
    simp only [s1, SymState.toState_pc, uSymInit.res, E.eval]; decide
  have hr1 : RegsPreserved [.x8, .x9, .x19] s s1 := SymState.regsPreserved uPresInit s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil uMemNilInit s _
  have hInitSt : uSymInit.res.steps = 3 := rfl
  have hInitCy : uSymInit.res.cycles = 3 := rfl
  have hLvl := uLevel_spec pos ptr hp 2 0 uIdx roots [] s1 rfl (by rw [hlen]; rfl) (by simpa using hu) rfl hpc1
    (by rw [hr1 .x4 (by decide), hx4])
    (by simp only [s1, SymState.toState_getReg, uSymInit.res, RegFile.get, E.eval] <;> rfl)
    (by simp only [s1, SymState.toState_getReg, uSymInit.res, RegFile.get, E.eval] <;> rfl)
    (by simp only [s1, SymState.toState_getReg, uSymInit.res, RegFile.get, E.eval, hx22])
    (by rw [hr1 .x18 (by decide), hx18])
    (fun k hk => by
      obtain ⟨e0, e8, e16⟩ := hroots k hk
      exact ⟨by rw [hm1]; exact e0, by rw [hm1]; exact e8, by rw [hm1]; exact e16⟩)
    (fun i hi => absurd hi (by omega))
  refine (SimRun.steps_then hst0 hLvl).conseq (by omega) ?_
  rintro t res c ⟨c', ⟨htpc, hl1, hl2, hn, h143, hch, hrT, hmT, hst', hcy', hbl', hca'⟩, _, rfl⟩ _
  refine ⟨htpc, hl1, hl2, fun i hi => by simpa [narrForestAuth] using hn i hi,
    by simpa [narrForestAuth] using h143, hch,
    hr1.trans hrT (by decide) (fun _ h => h), fun a ha => by rw [hmT a ha, hm1], ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add, hst', hInitSt]
  · simp only [ExecCost.add, hcy', hInitCy]
  · simp only [ExecCost.add, hbl'] <;> decide
  · simp only [ExecCost.add, hca'] <;> decide

/-- The reduce's frame never touches the D180 select table, any `NARR` slot outside `141..143`, or the
    owner-tree scratch beyond `HBUF`/`HOUT`. -/
theorem uLvlMem_below_sel (ptr : Word) (hp : PtrOk ptr) : ∀ r ∈ uLvlMem ptr, r.2 ≤ SEL_LO := by
  intro r hr
  have := hp.2.2
  simp only [uLvlMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  unfold SEL_LO
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsMerkleReduce
