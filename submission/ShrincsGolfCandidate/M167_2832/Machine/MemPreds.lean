import ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs

/-!
# `M167_2832` Shared Memory Predicates, Header Packing, & ABI Helpers (`MemPreds.lean`)

Reusable across `HtLeafProof`, `L3HeapProof`, `VerifyProof`, and `SignProof`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.MemPreds

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### ABI Caller-Clobbered Registers & Memory Predicates -/

/-- All caller-saved registers (RV64 ABI). Every callee-saved reg (`sp` = `.x2`, `s0..s11`) is outside this list. -/
def callerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Secret seed `skSeed` stored in low-memory input slot `0x10..0x1f`. -/
def SkSeedInMem (s : MachineState) (skSeed : BitVec 128) : Prop :=
  s.getMem 0x10#64 = skSeed.extractLsb' 0 64 ∧
  s.getMem 0x18#64 = skSeed.extractLsb' 64 64

/-- Secret PRF key `skPrf` stored in low-memory input slot `0x00..0x0f`. -/
def SkPrfInMem (s : MachineState) (skPrf : BitVec 128) : Prop :=
  s.getMem 0x00#64 = skPrf.extractLsb' 0 64 ∧
  s.getMem 0x08#64 = skPrf.extractLsb' 64 64

/-- A 129-bit `Node` stored as 3 consecutive u64 words (`lo0`, `lo1`, `hiBit`) in a 32-byte slot. -/
def NodeAt (s : MachineState) (addr : Word) (nd : Node) : Prop :=
  s.getMem addr = nodeLo0 nd ∧
  s.getMem (addr + 8#64) = nodeLo1 nd ∧
  s.getMem (addr + 16#64) = BitVec.ofNat 64 (nodeHiBit nd)

/-- `WotsDigits` stored as `L` u64 words at `ADDR_WOTS_DIGS[0..L-1]`. -/
def WotsDigsInMem (s : MachineState) (digs : WotsDigits) (L : Nat) : Prop :=
  ∀ c < L, s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 (wotsNat digs c)

/-- Full L3 Merkle heap stored in `ADDR_L3_HEAP[2..1023]` (`levels[k][j]` at slot `2^(9-k) + j`). -/
def L3HeapInMem (s : MachineState) (hp : L3Heap) : Prop :=
  hp.levels.length = 9 ∧
  ∀ k < 9, (hp.level k).length = 2 ^ (9 - k) ∧
    ∀ j < 2 ^ (9 - k), NodeAt s (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - k) + j)))
      ((hp.level k).getD j 0)

theorem SkSeedInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {skSeed : BitVec 128}
    (hm : MemEqOutside ranges s t) (hsk : SkSeedInMem s skSeed)
    (h0 : ∀ r ∈ ranges, 0x10 < r.1 ∨ r.2 ≤ 0x10)
    (h8 : ∀ r ∈ ranges, 0x18 < r.1 ∨ r.2 ≤ 0x18) :
    SkSeedInMem t skSeed :=
  ⟨(hm 0x10#64 h0).trans hsk.1, (hm 0x18#64 h8).trans hsk.2⟩

theorem NodeAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {addr : Word} {nd : Node}
    (hm : MemEqOutside ranges s t) (hn : NodeAt s addr nd)
    (h0 : ∀ r ∈ ranges, addr.toNat < r.1 ∨ r.2 ≤ addr.toNat)
    (h8 : ∀ r ∈ ranges, (addr + 8#64).toNat < r.1 ∨ r.2 ≤ (addr + 8#64).toNat)
    (h16 : ∀ r ∈ ranges, (addr + 16#64).toNat < r.1 ∨ r.2 ≤ (addr + 16#64).toNat) :
    NodeAt t addr nd :=
  ⟨(hm addr h0).trans hn.1, (hm (addr + 8#64) h8).trans hn.2.1, (hm (addr + 16#64) h16).trans hn.2.2⟩

theorem WotsDigsInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {digs : WotsDigits} {L : Nat}
    (hm : MemEqOutside ranges s t) (hd : WotsDigsInMem s digs L)
    (hout : ∀ c < L, ∀ r ∈ ranges,
      (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat < r.1 ∨
      r.2 ≤ (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat) :
    WotsDigsInMem t digs L :=
  fun c hc => (hm _ (hout c hc)).trans (hd c hc)

/-! ### Shared save/restore millicode of the sign image (namespace `SgMilli`; see `SgMilli.lean`) -/

/-- The shared save (`0..13`) and restore (`14..28`) code. -/
def _root_.ShrincsGolfCandidate.M167_2832.Machine.SgMilli.CODE_milli : List (BitVec 32) := [
  0x07b13023#32, 0x05a13c23#32, 0x05913823#32, 0x05813423#32, 0x05713023#32, 0x03613c23#32, 0x03513823#32, 0x03413423#32,
  0x03313023#32, 0x01213c23#32, 0x00913823#32, 0x00813423#32, 0x00113023#32, 0x00028067#32,
  0x06013d83#32, 0x05813d03#32, 0x05013c83#32, 0x04813c03#32, 0x04013b83#32, 0x03813b03#32, 0x03013a83#32, 0x02813a03#32,
  0x02013983#32, 0x01813903#32, 0x01013483#32, 0x00813403#32, 0x00013083#32, 0x00510133#32, 0x00008067#32
]

/-- The copy in the sign image (`1882..1910`). -/
abbrev _root_.ShrincsGolfCandidate.M167_2832.Machine.SgMilli.SG_PC_milli : BitVec 64 := 0x2d68#64

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.SgMilli.codeAt_SG_milli : CodeAt signImage SgMilli.SG_PC_milli SgMilli.CODE_milli := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1882).take 29 = SgMilli.CODE_milli := by decide +kernel
  exact h ▸ List.take_prefix 29 (signImage.code.drop 1882)

/-- Shared "header + hash" helper at the end of the sign image (after the millicode): `t1` -> `HBUF[0]`, `a1` -> `HBUF[8]`,
    the secret seed `[0x10], [0x18]` -> `HBUF[16..32)`, zeros -> `HBUF[32..64)`, one-block hash into `HOUT`, `jalr x0, 0(t6)`. -/
def _root_.ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash.CODE_hdr_hash : List (BitVec 32) := [
  0x00001537#32, 0x00653023#32, 0x00b53423#32, 0x01003383#32, 0x00753823#32, 0x01803383#32, 0x00753c23#32, 0x02053023#32,
  0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x000f8067#32
]

/-- The copy in the sign image (`1911..1926`). -/
abbrev _root_.ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash.SG_PC_hdr_hash : BitVec 64 := 0x2ddc#64

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash.codeAt_SG_hdr_hash :
    CodeAt signImage SgHdrHash.SG_PC_hdr_hash SgHdrHash.CODE_hdr_hash := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1911).take 16 = SgHdrHash.CODE_hdr_hash := by decide +kernel
  exact h ▸ List.take_prefix 16 (signImage.code.drop 1911)

/-! ### Shared short routines at the end of the sign image (namespace `SgShared`), each entered with `jal t4, R`
    and left with `jalr x0, 0(t4)`; specs of `st3` / `ld6` in `SgShared.lean`, of `cp9` / `unr11` in `SgShared2.lean` -/

/-- `sd a0, 0(t0) ; sd a1, 8(t0) ; sd a2, 16(t0) ; jalr x0, 0(t4)` (`1927..1930`). -/
def _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.CODE_st3 : List (BitVec 32) := [
  0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x000e8067#32
]

abbrev _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.SG_PC_st3 : BitVec 64 := 0x2e1c#64

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.codeAt_SG_st3 : CodeAt signImage SgShared.SG_PC_st3 SgShared.CODE_st3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1927).take 4 = SgShared.CODE_st3 := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 1927)

/-- `ld a2, 0(t0) ; ld a3, 8(t0) ; ld a4, 16(t0) ; ld a5, 32(t0) ; ld a6, 40(t0) ; ld a7, 48(t0) ; jalr x0, 0(t4)` (`1931..1937`). -/
def _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.CODE_ld6 : List (BitVec 32) := [
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x000e8067#32
]

abbrev _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.SG_PC_ld6 : BitVec 64 := 0x2e2c#64

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.codeAt_SG_ld6 : CodeAt signImage SgShared.SG_PC_ld6 SgShared.CODE_ld6 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1931).take 7 = SgShared.CODE_ld6 := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 1931)

/-- `[48],[56],[64],[72]` -> `24..48(a0)` via `t1`, `sd zero, 56(a0)`, `jalr x0, 0(t4)` (`1938..1947`). -/
def _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.CODE_cp9 : List (BitVec 32) := [
  0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32, 0x000e8067#32
]

abbrev _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.SG_PC_cp9 : BitVec 64 := 0x2e48#64

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.codeAt_SG_cp9 : CodeAt signImage SgShared.SG_PC_cp9 SgShared.CODE_cp9 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1938).take 10 = SgShared.CODE_cp9 := by decide +kernel
  exact h ▸ List.take_prefix 10 (signImage.code.drop 1938)

/-- The 11-instruction address block of `unrank_wots_mitm_SG` plus `jalr x0, 0(t4)` (`1948..1959`). -/
def _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.CODE_unr11 : List (BitVec 32) := [
  0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32, 0x000e8067#32
]

abbrev _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.SG_PC_unr11 : BitVec 64 := 0x2e70#64

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.SgShared.codeAt_SG_unr11 : CodeAt signImage SgShared.SG_PC_unr11 SgShared.CODE_unr11 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1948).take 12 = SgShared.CODE_unr11 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 1948)

/-- Shared `CodeAt` bundle for `hout_nodem`, `hash_merge_m`, `run_chain`, `ht_leaf`, `ht_pad_leaf`, `build_l3_heap`, `pis_starts`, `rep_leaf`, `rep_nodem`, the shared millicode, the `hdr_hash` helper and the shared `st3` / `ld6` routines. -/
structure HtLeafCode (image : Image) (baseHnm : Word) : Prop where
  hnm : CodeAt image baseHnm CODE_hout_nodem
  hmm : CodeAt image (baseHnm + 0x34#64) CODE_hash_merge_m
  rc  : CodeAt image (baseHnm + 0x84#64) CODE_run_chain
  hl  : CodeAt image (baseHnm + 0x138#64) CODE_ht_leaf
  hpl : CodeAt image (baseHnm + 0x34c#64) CODE_ht_pad_leaf
  bl3 : CodeAt image (baseHnm + 0x3bc#64) CODE_build_l3_heap
  ps  : CodeAt image (baseHnm + 0x270#64) CODE_pis_starts
  rl  : CodeAt image (baseHnm + 0x199c#64) CODE_rep_leaf
  rep : RepAt image (baseHnm + 0x19ac#64)
  milli : CodeAt image (baseHnm + 0x1aa8#64) SgMilli.CODE_milli
  hh  : CodeAt image (baseHnm + 0x1b1c#64) SgHdrHash.CODE_hdr_hash
  st3 : CodeAt image (baseHnm + 0x1b5c#64) SgShared.CODE_st3
  ld6 : CodeAt image (baseHnm + 0x1b6c#64) SgShared.CODE_ld6

theorem htLeafCode_SG : HtLeafCode signImage 0x12c0#64 :=
  ⟨codeAt_SG_hout_nodem, codeAt_SG_hash_merge_m, codeAt_SG_run_chain,
   codeAt_SG_ht_leaf, codeAt_SG_ht_pad_leaf, codeAt_SG_build_l3_heap, codeAt_SG_pis_starts,
   codeAt_SG_rep_leaf, codeAt_SG_rep_nodem,
   (show (0x12c0#64 + 0x1aa8#64 : Word) = SgMilli.SG_PC_milli from rfl) ▸ SgMilli.codeAt_SG_milli,
   (show (0x12c0#64 + 0x1b1c#64 : Word) = SgHdrHash.SG_PC_hdr_hash from rfl) ▸ SgHdrHash.codeAt_SG_hdr_hash,
   (show (0x12c0#64 + 0x1b5c#64 : Word) = SgShared.SG_PC_st3 from rfl) ▸ SgShared.codeAt_SG_st3,
   (show (0x12c0#64 + 0x1b6c#64 : Word) = SgShared.SG_PC_ld6 from rfl) ▸ SgShared.codeAt_SG_ld6⟩

/-! ### `seedNode`, `hiMaskOf`, and `packHdr0` Lemmas -/

theorem seedNode_parts (x : BitVec 128) :
    nodeLo0 (seedNode x) = x.extractLsb' 0 64 ∧
    nodeLo1 (seedNode x) = x.extractLsb' 64 64 ∧
    nodeHiBit (seedNode x) = 0 := by
  have hxlt : x.toNat < 2 ^ 128 := x.isLt
  have h129 : (seedNode x).toNat = x.toNat := by
    unfold seedNode
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hxlt (Nat.pow_lt_pow_right (by decide) (by decide)))]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, h129]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, h129]
  · unfold nodeHiBit
    have hbit : (seedNode x).getLsbD 128 = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD]
      unfold seedNode
      simp [BitVec.getElem?_setWidth]
    have hge : (seedNode x)[128] = false := by
      rw [← BitVec.getLsbD_eq_getElem]; exact hbit
    simp [hge]

theorem seedNode_extract256_lo (prf : BitVec 256) :
    nodeLo0 (seedNode (prf.extractLsb' 0 128)) = prf.extractLsb' 0 64 ∧
    nodeLo1 (seedNode (prf.extractLsb' 0 128)) = prf.extractLsb' 64 64 ∧
    nodeHiBit (seedNode (prf.extractLsb' 0 128)) = 0 := by
  obtain ⟨h0, h1, h2⟩ := seedNode_parts (prf.extractLsb' 0 128)
  refine ⟨?_, ?_, h2⟩
  · rw [h0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp [hi, h128]
  · rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : 64 + i < 128 := by omega
    simp [hi, h128]

theorem seedNode_extract256_hi (prf : BitVec 256) :
    nodeLo0 (seedNode (prf.extractLsb' 128 128)) = prf.extractLsb' 128 64 ∧
    nodeLo1 (seedNode (prf.extractLsb' 128 128)) = prf.extractLsb' 192 64 ∧
    nodeHiBit (seedNode (prf.extractLsb' 128 128)) = 0 := by
  obtain ⟨h0, h1, h2⟩ := seedNode_parts (prf.extractLsb' 128 128)
  refine ⟨?_, ?_, h2⟩
  · rw [h0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp [hi, h128]
  · rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : 64 + i < 128 := by omega
    have h192 : 128 + (64 + i) = 192 + i := by omega
    simp [hi, h128, h192]

theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x < 2 := nodeHiBit_lt2 x
      have hmul : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by
        rcases (show nodeHiBit x = 0 ∨ nodeHiBit x = 1 by omega) with h | h <;> simp [h]
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by decide)

theorem hiMaskOf_append_singleton (xs : List Node) (nd : Node) :
    hiMaskOf (xs ++ [nd]) = hiMaskOf xs + nodeHiBit nd * 2 ^ xs.length := by
  unfold hiMaskOf
  rw [List.zipIdx_append, List.foldl_append]
  simp

theorem hiMaskOf_or_append (xs : List Node) (nd : Node) (hlen : xs.length < 24) :
    BitVec.ofNat 64 (hiMaskOf xs) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< xs.length) =
      BitVec.ofNat 64 (hiMaskOf (xs ++ [nd])) := by
  rw [hiMaskOf_append_singleton]
  have hlt1 : hiMaskOf xs < 2 ^ xs.length := hiMaskOf_lt_pow xs
  have hlt2 : nodeHiBit nd * 2 ^ xs.length < 2 ^ 64 := by
    have hb : nodeHiBit nd < 2 := nodeHiBit_lt2 nd
    have h1 : nodeHiBit nd * 2 ^ xs.length < 2 * 2 ^ xs.length :=
      Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
    have h2 : 2 * 2 ^ xs.length ≤ 2 ^ 64 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add hlt1 (by omega) hlt2

/-- General header OR-packing without reducing large powers of 2. -/
private theorem add_zero_mod_mul' (a m b : Nat) : a + (0 % m) * b = a := by simp

theorem packHdr0_or_fields (tag kind layer idx1 idx2 hiMask : Nat)
    (htag : tag < 256) (hkind : kind < 16) (hlayer : layer < 16)
    (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hhi : hiMask < 2 ^ 24) :
    ((BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 kind <<< 8)) |||
      (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 idx1 <<< 16) |||
      (BitVec.ofNat 64 idx2 <<< 28) |||
      (BitVec.ofNat 64 hiMask <<< 40) =
      packHdr0 tag kind layer idx1 idx2 0 hiMask := by
  have h1 : BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 kind <<< 8) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8) :=
    bv_or_shift_eq_add htag (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (tag + kind * 2 ^ 8) ||| (BitVec.ofNat 64 layer <<< 12) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3 : BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12) ||| (BitVec.ofNat 64 idx1 <<< 16) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h4lt : idx2 * 2 ^ 28 < 2 ^ 64 := by
    have ha : idx2 * 2 ^ 28 < 2 ^ 5 * 2 ^ 28 := Nat.mul_lt_mul_of_pos_right hi2 (Nat.pow_pos (by decide))
    have hb : (2 : Nat) ^ 5 * 2 ^ 28 ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le ha hb
  have h4 : BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16) ||| (BitVec.ofNat 64 idx2 <<< 28) =
      BitVec.ofNat 64 (tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28) :=
    bv_or_shift_eq_add (by omega) (by decide) h4lt
  have h5a : tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28 < 2 ^ 40 := by
    have : tag + kind * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 + idx2 * 2 ^ 28 < 2 ^ 33 := by omega
    exact lt_trans this (Nat.pow_lt_pow_right (by decide) (by decide))
  have h5b : hiMask * 2 ^ 40 < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 := by rw [← pow_add]
    have hmul : hiMask * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide : 0 < 2))
    linarith
  have h5 := bv_or_shift_eq_add h5a (by decide) h5b
  rw [h1, h2, h3, h4, h5]
  unfold packHdr0
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt htag, Nat.mod_eq_of_lt hkind, Nat.mod_eq_of_lt hlayer,
    Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hhi, add_zero_mod_mul']

theorem packHdr0_prfHt (layer lf pair : Nat) (hly : layer < 16) (hlf : lf < 4096) (hp : pair < 32) :
    ((1#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16)) |||
      (BitVec.ofNat 64 pair <<< 28) = packHdr0 TAG_PRF 0 layer lf pair 0 0 := by
  have h := packHdr0_or_fields TAG_PRF 0 layer lf pair 0 (by decide) (by decide) hly hlf hp (by decide)
  simpa [TAG_PRF] using h

theorem packHdr0_fHt (layer lf ch : Nat) (hly : layer < 16) (hlf : lf < 4096) (hc : ch < 32) :
    ((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) |||
      (BitVec.ofNat 64 ch <<< 28) = packHdr0 0 KIND_F_HT layer lf ch 0 0 := by
  have h := packHdr0_or_fields 0 KIND_F_HT layer lf ch 0 (by decide) (by decide) hly hlf hc (by decide)
  simpa [KIND_F_HT] using h

theorem packHdr0_wotsLeaf (layer lf hiMask : Nat) (hly : layer < 16) (hlf : lf < 4096) (hhi : hiMask < 2 ^ 24) :
    (((256#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16)) |||
      (BitVec.ofNat 64 hiMask <<< 40)) = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 hiMask := by
  have h := packHdr0_or_fields 0 KIND_WOTS_LEAF layer lf 0 hiMask (by decide) (by decide) hly hlf (by decide) hhi
  simpa [KIND_WOTS_LEAF, show (1#64 <<< 8 : Word) = 256#64 from rfl] using h

theorem packHdr0_hHt3 (idx h : Nat) (hidx : idx < 4096) (hh : h < 32) :
    ((0x3200#64 ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 h <<< 28)) =
      packHdr0 0 KIND_H_HT 3 idx h 0 0 := by
  have hm := packHdr0_or_fields 0 KIND_H_HT 3 idx h 0 (by decide) (by decide) (by decide) hidx hh (by decide)
  simpa [KIND_H_HT, show ((0#64 ||| (2#64 <<< 8)) ||| (3#64 <<< 12) : Word) = 0x3200#64 from rfl] using hm

/-! ### Reusable 3-insn 8-byte Zeroing Loop (`sd zero, 0(x5); addi x5, x5, 8; bltu x5, x6, -8`) -/

def CODE_zeroLoop : List (BitVec 32) := [0x0002b023#32, 0x00828293#32, 0xfe62ece3#32]
shrincs_block zeroLoopSym := symRun {} CODE_zeroLoop 0x1000#64 6
private theorem zeroLoopIndep : allPcIndep CODE_zeroLoop = true := rfl
private theorem zeroLoopPres : regFilePreserved [.x5] zeroLoopSym.res.st.regs = true := rfl

theorem zeroLoop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_zeroLoop)
    (lo hi : Nat) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hle : lo < hi) (hhiM : hi ≤ 0x1000000) :
    ∀ (cnt : Nat) (cur : Nat) (_hcur8 : cur % 8 = 0) (_hlo_cur : lo ≤ cur)
      (_hcnt : cur + 8 * (cnt + 1) = hi) (s : MachineState),
      s.pc = base →
      s.getReg .x5 = BitVec.ofNat 64 cur →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t : MachineState,
        Steps image s (3 * (cnt + 1)) (3 * (cnt + 1)) t ∧
        t.pc = base + 12#64 ∧
        RegsPreserved [.x5] s t ∧
        (∀ j, cur ≤ j → j < hi → j % 8 = 0 → t.getMem (BitVec.ofNat 64 j) = 0#64) ∧
        MemEqOutside [(cur, hi)] s t := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligs s := by
      simp only [Result.obligs, zeroLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5,
        BitVec.add_zero, and_true]
      exact accessValid_of_nat (BitVec.ofNat 64 cur) 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8)
    have hst := symRun_reloc zeroLoopSym zeroLoopIndep hcode s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 hi := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 hi) = false := by simp [BitVec.ult]
    refine ⟨u, Steps.of_eq hst (by simp [zeroLoopSym.res]) (by simp [zeroLoopSym.res]), ?_,
      SymState.regsPreserved zeroLoopPres s _, ?_, ?_⟩
    · simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    · intro j hj1 hj2 hj8
      have hjc : j = cur := by omega
      subst hjc
      simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5]
    · apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (cur, hi) (by simp)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : cur < 2 ^ 64)] at this
      omega
  | succ k ih =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligs s := by
      simp only [Result.obligs, zeroLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5,
        BitVec.add_zero, and_true]
      exact accessValid_of_nat (BitVec.ofNat 64 cur) 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8)
    have hst := symRun_reloc zeroLoopSym zeroLoopIndep hcode s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 (cur + 8) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hultT : (BitVec.ofNat 64 (cur + 8)).ult (BitVec.ofNat 64 hi) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : cur + 8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : hi < 2 ^ 64), decide_eq_true (by omega)]
    have hupc : u.pc = base := by
      simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, hadd8, hultT, ↓reduceIte]
      have h := bv_reloc_eq base 0x1000#64 0#64 rfl
      simp only [BitVec.add_zero] at h
      exact h
    have hreg1 : RegsPreserved [.x5] s u := SymState.regsPreserved zeroLoopPres s _
    have hmem1 : MemEqOutside [(cur, hi)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (cur, hi) (by simp)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : cur < 2 ^ 64)] at this
      omega
    obtain ⟨t, hstT, htpc, hregT, hzeroT, hmemT⟩ := ih (cur + 8) (by omega) (by omega) (by omega) u hupc
      (by simp [hu, zeroLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8])
      (by rw [hreg1 .x6 (by decide), hx6])
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [zeroLoopSym.res]; omega) (by simp [zeroLoopSym.res]; omega),
      htpc, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro j hj1 hj2 hj8
      by_cases hjc : j = cur
      · subst hjc
        rw [hmemT (BitVec.ofNat 64 j) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5]
      · exact hzeroT j (by omega) hj2 hj8
    · intro a ha
      have h0 := ha (cur, hi) (by simp)
      rw [hmemT a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)]
      exact hmem1 a ha

/-! ### `SimRun.then_exists_steps` & `Steps.of_j` Combinators -/

theorem Steps.of_j {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem SimRun.then_exists_steps {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m k : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (h : SimRun image s ideal m P)
    (hstep : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ u k' cyc', k' ≤ k ∧ Steps image t k' cyc' u ∧ Q u a (c.add ⟨k', cyc', 0, 0⟩)) :
    SimRun image s ideal (m + k) Q := by
  have hb := h.bind (ideal₂ := fun a => pure a) (m₂ := k)
    (P₂ := fun _ _ c₁ u a c₂ => Q u a (c₁.add c₂))
    (fun t a c hP hcm => by
      obtain ⟨u, k', cyc', hk', hst, hQ⟩ := hstep t a c hP hcm
      exact (SimRun.of_steps_val a hst).conseq hk' (fun v b c' ⟨hv, hb', hc'⟩ _ => by
        subst hv; subst hb'; subst hc'; exact hQ))
  rw [bind_pure] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, _, _, _, _, _, hQ, _, hc⟩ _ => hc ▸ hQ)

theorem bv_and_not_one_of_even {a : Word} (h : a.toNat % 2 = 0) : a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have ha0 : a.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]; simp [h]
    have ha0' : a[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact ha0
    simp [ha0']
  · simp [hi0]

theorem bv_ret_align {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply bv_and_not_one_of_even
  have hba : base.toNat % 4 = 0 := hcode.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : (base.toNat + 4 * k % 2 ^ 64) % 2 ^ 64 % 2 = (base.toNat + 4 * k % 2 ^ 64) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have h2 : 4 * k % 2 ^ 64 % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]; omega
  rw [h1]; omega

end ShrincsGolfCandidate.M167_2832.Machine.MemPreds
