import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.SaveRestore

/-!
# Code of the field and tree routines at any base address

`FieldAt image b sv rs`: `mulmod`, `coefs` (65w), `poly_at` (16w), and shared `CODE_save` / `CODE_restore`
at `sv` / `rs` (shared between `keygenImage` and `signImage`).
`TreeAt image E`: `signImage`'s full 85w `ht_leaf` + 64w `ht_tree` and everything they call.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base

/-- `jal t0, tgt` at `pc`. -/
def CallT0At (image : Image) (pc tgt : BitVec 64) : Prop :=
  ∃ (w : BitVec 32) (off : BitVec 21), CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x5 off)) ∧ pc + signExtend21 off = tgt

/-- `jal x0, tgt` at `pc`. -/
def JumpAt (image : Image) (pc tgt : BitVec 64) : Prop :=
  ∃ (w : BitVec 32) (off : BitVec 21), CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc + signExtend21 off = tgt

theorem CallT0At.step {image : Image} {pc tgt : BitVec 64} (h : CallT0At image pc tgt) (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 1 1 ((s.setReg .x5 (pc + 4#64)).setPC tgt) := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x5 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x5 off)) = some ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := rfl
  rw [hpc, ht] at hs
  exact Steps.step hf hs (Steps.refl _)

theorem JumpAt.step {image : Image} {pc tgt : BitVec 64} (h : JumpAt image pc tgt) (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 1 1 (s.setPC tgt) := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := rfl
  rw [hpc, ht] at hs
  exact Steps.step hf hs (Steps.refl _)

/-- `mulmod` for the prime `140 * 2 ^ 121 - 89`. -/
def mulmodC : List (BitVec 32) := [
  0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60eb3#32, 0x00e282b3#32, 0x00e2bf33#32, 0x01e30333#32, 0x00730333#32, 0x00733f33#32,
  0x00f30333#32, 0x00f33fb3#32, 0x01de0e33#32, 0x01ee0e33#32, 0x01fe0e33#32, 0x010e0e33#32, 0x007e1e13#32, 0x03935e93#32, 0x01de6e33#32, 0x08c00f13#32,
  0x03ee58b3#32, 0x03ee7e33#32, 0x00188893#32, 0x05900f93#32, 0x03f88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x00735313#32, 0x01f30333#32,
  0x03935f93#32, 0x01fe0e33#32, 0x00731313#32, 0x00735313#32, 0x01ee3fb3#32, 0x41f888b3#32, 0xffff8e93#32, 0x01eefeb3#32, 0x41de0e33#32, 0x41f00fb3#32,
  0x059fff93#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32, 0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32, 0x41e305b3#32, 0x41f60633#32, 0x00008067#32]

/-- Shared 61-word body of `coefs` (words 2..62, identical in `keygenImage` and `signImage`). -/
def coefsBody : List (BitVec 32) := [
  0x00261293#32, 0x405686b3#32, 0x00400293#32, 0x0056e463#32, 0x00028693#32, 0x00070993#32, 0x00669293#32, 0x005702b3#32, 0x12573023#32, 0x02028a13#32,
  0x00001837#32, 0x00c51313#32, 0x01061393#32, 0x00736333#32, 0x00136313#32, 0x00b83423#32, 0x01003383#32, 0x00783823#32, 0x01803383#32, 0x00783c23#32,
  0x02083023#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x00004937#32, 0x00090613#32, 0x00080513#32, 0x04000593#32, 0x00000293#32, 0x100003b7#32,
  0x00683023#32, 0x00000073#32, 0x00730333#32, 0x02060613#32, 0xff860493#32, 0xfff68693#32, 0xfe06d4e3#32, 0x00000513#32, 0x00000593#32, 0x00000613#32,
  0x00100693#32, 0x02069693#32, 0x00000793#32, 0x00000813#32, 0x00048a93#32, 0x000abb03#32, 0x020b5713#32, 0xe75ff0ef#32, 0x02089b93#32, 0x020b1713#32,
  0x02075713#32, 0xe65ff0ef#32, 0x011bebb3#32, 0x017ab023#32, 0xff8a8a93#32, 0xfd2afce3#32, 0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32,
  0xfb49e2e3#32]

/-- Shared 12-word body of `poly_at` (words 2..13, identical in `keygenImage` and `signImage`). -/
def polyAtBody : List (BitVec 32) := [
  0x1205b403#32, 0x00058493#32, 0x00050693#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00043703#32, 0x00843783#32, 0x01043803#32, 0xe09ff0ef#32,
  0xfe040413#32, 0xfe9476e3#32]

/-- Offsets of `coefs` and `poly_at` from `mulmod` (identical in `keygenImage` and `signImage`). -/
abbrev FIELD_coefs69 : BitVec 64 := 0xc8#64
abbrev FIELD_poly_at69 : BitVec 64 := 0x1cc#64

/-- Field routines (`mulmod`, 65w `coefs`, 16w `poly_at`, plus `save`/`restore`). -/
structure FieldAt (image : Image) (b sv rs : BitVec 64) : Prop where
  mulmod : CodeAt image b mulmodC
  save : CodeAt image sv CODE_save
  restore : CodeAt image rs CODE_restore
  coefs_s0 : CodeAt image (b + FIELD_coefs69) [0xfb010113#32]
  coefs_sv : CallT0At image (b + FIELD_coefs69 + 4#64) (sv + 16#64)
  coefs_body : CodeAt image (b + FIELD_coefs69 + 8#64) coefsBody
  coefs_s1 : CodeAt image (b + FIELD_coefs69 + 252#64) [0x05010293#32]
  coefs_rs : JumpAt image (b + FIELD_coefs69 + 256#64) (rs + 16#64)
  poly_s0 : CodeAt image (b + FIELD_poly_at69) [0xfe010113#32]
  poly_sv : CallT0At image (b + FIELD_poly_at69 + 4#64) (sv + 40#64)
  poly_body : CodeAt image (b + FIELD_poly_at69 + 8#64) polyAtBody
  poly_s1 : CodeAt image (b + FIELD_poly_at69 + 56#64) [0x02010293#32]
  poly_rs : JumpAt image (b + FIELD_poly_at69 + 60#64) (rs + 40#64)

/-- Segments of `signImage`'s 85w `CODE_SG_ht_leaf`. -/
def sgLeafS0 : List (BitVec 32) := [0xf8010113#32]
def sgLeafS1 : List (BitVec 32) := [
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x60018293#32, 0x78018313#32,
  0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00397513#32, 0x01600293#32, 0x02550533#32, 0x01b50533#32, 0x00150513#32, 0x000b0593#32]
def sgLeafS2 : List (BitVec 32) := [
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098263#32, 0x06d13423#32, 0x26018293#32, 0x003d9313#32, 0x006282b3#32,
  0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32, 0x00000793#32, 0x00000893#32]
def sgLeafS3 : List (BitVec 32) := [
  0x005d9313#32, 0x006982b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00000893#32]
def sgLeafS4 : List (BitVec 32) := [
  0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00000893#32]
def sgLeafS5 : List (BitVec 32) := [
  0x004d9293#32, 0x61018313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34dece3#32, 0x000a0513#32]
def sgLeafS6 : List (BitVec 32) := [
  0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32,
  0x04000593#32, 0x04018613#32, 0x00000073#32]
def sgLeafS7 : List (BitVec 32) := [0x08010293#32]

/-- Segments of `signImage`'s 64w `CODE_SG_ht_tree`. -/
def sgTreeS0 : List (BitVec 32) := [0xf9010113#32]
def sgTreeS1 : List (BitVec 32) := [
  0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32, 0x003b7293#32, 0x02029663#32,
  0x002b5613#32, 0x0029d293#32, 0x30020b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32, 0x008ab683#32, 0x000b8713#32]
def sgTreeS2 : List (BitVec 32) := [
  0x013b1c63#32, 0x36018293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32,
  0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def sgTreeS3 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def sgTreeS4 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf45b62e3#32, 0x06013503#32, 0x00090593#32, 0x00048613#32]
def sgTreeS5 : List (BitVec 32) := [0x07010293#32]

/-- Entry points used by the sign tree routines. -/
structure TreeEnt where
  run_chain : BitVec 64
  run_fold : BitVec 64
  fold_buf : BitVec 64
  hout_nodem : BitVec 64
  save : BitVec 64
  restore : BitVec 64
  field : BitVec 64
  leaf_pos : BitVec 64
  ht_leaf : BitVec 64
  ht_tree : BitVec 64
  ms_search : BitVec 64

/-- What `ht_leaf` uses of the fold routines. -/
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  buf : FoldBuf image E.fold_buf

/-- Code of `signImage`'s 85w `ht_leaf` and 64w `ht_tree` with everything they call except `ms_search`. -/
structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  save : CodeAt image E.save CODE_save
  restore : CodeAt image E.restore CODE_restore
  field : FieldAt image E.field E.save E.restore
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) sgLeafS0
  ht_leaf_sv : CallT0At image (E.ht_leaf + 0x4#64) E.save
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x8#64) sgLeafS1
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x58#64) (E.field + FIELD_poly_at69)
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0x5c#64) sgLeafS2
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xa0#64) E.run_fold
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0xa4#64) sgLeafS3
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xcc#64) E.run_fold
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0xd0#64) sgLeafS4
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0xe4#64) E.run_fold
  ht_leaf_s5 : CodeAt image (E.ht_leaf + 0xe8#64) sgLeafS5
  ht_leaf_c5 : CallAt image (E.ht_leaf + 0x110#64) E.fold_buf
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x114#64) sgLeafS6
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x148#64) E.hout_nodem
  ht_leaf_s7 : CodeAt image (E.ht_leaf + 0x14c#64) sgLeafS7
  ht_leaf_rs : JumpAt image (E.ht_leaf + 0x150#64) E.restore
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x0#64) sgTreeS0
  ht_tree_sv : CallT0At image (E.ht_tree + 0x4#64) (E.save + 8#64)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x8#64) sgTreeS1
  ht_tree_c0 : CallAt image (E.ht_tree + 0x54#64) (E.field + FIELD_coefs69)
  ht_tree_s2 : CodeAt image (E.ht_tree + 0x58#64) sgTreeS2
  ht_tree_c1 : CallAt image (E.ht_tree + 0x98#64) E.ht_leaf
  ht_tree_s3 : CodeAt image (E.ht_tree + 0x9c#64) sgTreeS3
  ht_tree_c2 : CallAt image (E.ht_tree + 0xb0#64) E.leaf_pos
  ht_tree_s4 : CodeAt image (E.ht_tree + 0xb4#64) sgTreeS4
  ht_tree_c3 : CallAt image (E.ht_tree + 0xf4#64) E.ms_search
  ht_tree_s5 : CodeAt image (E.ht_tree + 0xf8#64) sgTreeS5
  ht_tree_rs : JumpAt image (E.ht_tree + 0xfc#64) (E.restore + 8#64)

/-- The three places for coefficients. The third is for the sibling leaf of the layer above, which `ht_sign` computes first. -/
abbrev CBuf (b : Word) : Prop := b = ADDR_COEF_A ∨ b = ADDR_COEF_B ∨ b = 0x4700#64
theorem cbuf {b : Word} (h : b = ADDR_COEF_A ∨ b = ADDR_COEF_B) : CBuf b := h.imp_right Or.inl

/-- Polynomial coefficients as `coefs` leaves them: 32 bytes each, address of the last one at offset 288. -/
structure CoefAt (s : MachineState) (a : Word) (cs : List Nat) : Prop where
  pos : 1 ≤ cs.length
  len : cs.length ≤ 9
  lt : ∀ x ∈ cs, x < P_F
  mem : ∀ i < cs.length, S2795.Machine.MemPreds.NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 (cs.getD i 0))
  last : s.getMem (a + 288#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1))

theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
  cases cs with
  | nil => exact (by norm_num [P_F] : 0 < P_F)
  | cons c cs => exact Nat.mod_lt _ (by norm_num [P_F])

end ShrincsGolfCandidate.S2769.Machine
