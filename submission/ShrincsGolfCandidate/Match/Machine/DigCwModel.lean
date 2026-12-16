-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.CodeWPlain

/-! # Four-byte weighted rank entries of the survive verifier -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

/-- Legacy data byte used by the signer's packer. -/
def rob (a : Nat) : Nat := (roWords.getD (a / 8) 0).toNat / 2 ^ (8 * (a % 8)) % 256

end ShrincsGolfCandidate.S2769.Machine.Dig

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- The narrow round-one case uses the synthetic book on lanes zero through two. -/
def rankBase (U ow r : Nat) : Nat :=
  if r = 0 then RO_F_R0 else if r = 1 then
    if U = 16 then (if CodeW.lane1 ow < 3 then RO_F_R1_SYN else RO_F_R1_RAW) else RO_F_R1_WIDE
  else if r = 14 then RO_F_R14 else RO_F_MID

theorem rankBase_bounds (U ow r : Nat) :
    rankBase U ow r % 8 = 0 ∧ RO_F_MID ≤ rankBase U ow r ∧ rankBase U ow r + 2048 ≤ RO_TOP_LIMIT := by
  unfold rankBase
  split_ifs <;> decide

theorem DataAt.byte {s : MachineState} {bs : List Byte} {base : Nat}
    (h : DataAt bs base s) (ha : base % 8 = 0) {i : Nat} (hi : i < bs.length)
    (hu : base + i < 2^64) :
    s.getByte (BitVec.ofNat 64 (base+i)) = bs[i]?.getD 0 := by
  have he : (BitVec.ofNat 64 base).toNat = base := bv_ofNat_toNat_of_lt (by omega)
  have heq := getByte_aligned_eq s (BitVec.ofNat 64 base) (by omega)
    (i/8) (i%8) (by omega) (by omega)
  rw [he, Nat.div_add_mod, bv_ofNat_add, h _ (by omega), extractByte_bytesToWordLE _ _ (by omega),
    List.getElem?_take, if_pos (by omega), List.getElem?_drop, Nat.div_add_mod] at heq
  exact heq

private theorem rankRows_byte (ws : List (List Nat)) {k j : Nat} (hk : k < ws.length) (hj : j < 4) :
    (ws.flatMap rankRow)[4*k+j]? = some (BitVec.ofNat 8 ((ws.getD k []).getD j 0)) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons d ws ih =>
    have len : (rankRow d).length = 4 := by simp [rankRow]
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
      simp [rankRow, List.getElem?_range hj]
    | succ k =>
      rw [List.getElem?_append_right (by omega), len, show 4*(k+1)+j-4 = 4*k+j by omega]
      exact ih (by simp at hk; omega)

theorem rankTable_byte (U ow r k j : Nat) (hr : r < 15) (hk : k < CodeW.roundN r) (hj : j < 4) :
    (rankTable U ow r)[4*k+j]? = some (BitVec.ofNat 8 ((CodeW.digitsAt U ow r k).getD j 0)) := by
  have hn := (CodeW.wordsAt_ok U ow r hr).1
  have hl : ((CodeW.wordsAt U ow r).flatMap rankRow).length = CodeW.roundN r * 4 := by
    simp [List.length_flatMap, rankRow, List.sum_replicate, hn, Nat.mul_comm]
  rw [rankTable, List.getElem?_append_left (by omega)]
  exact rankRows_byte _ (by omega) hj

theorem rankTable_mem (U ow r : Nat) (hr : r < 15) :
    (rankBase U ow r, rankTable U ow r) ∈ dataSections := by
  have zero : (RO_F_R0, rankTable 16 0 0) ∈ dataSections := List.mem_of_getElem? (i := 15) rfl
  have raw : (RO_F_R1_RAW, rankTable 16 96 1) ∈ dataSections := List.mem_of_getElem? (i := 14) rfl
  have syn : (RO_F_R1_SYN, rankTable 16 0 1) ∈ dataSections := List.mem_of_getElem? (i := 12) rfl
  have wide : (RO_F_R1_WIDE, rankTable 32 0 1) ∈ dataSections := List.mem_of_getElem? (i := 10) rfl
  have last : (RO_F_R14, rankTable 16 0 14) ∈ dataSections := List.mem_of_getElem? (i := 8) rfl
  have mid : (RO_F_MID, rankTable 16 0 2) ∈ dataSections := List.mem_of_getElem? (i := 7) rfl
  by_cases h0 : r = 0
  · subst r; exact zero
  by_cases h1 : r = 1
  · subst r
    simp only [rankBase, Nat.one_ne_zero, if_false, if_true, rankTable, CodeW.wordsAt, if_pos (by decide : 1 < 2)]
    split_ifs
    · exact syn
    · exact raw
    · exact wide
  by_cases he : r = 14
  · subst r; exact last
  have hw : CodeW.wordsAt U ow r = CodeW.words 2 := by
    simp only [CodeW.wordsAt, if_neg h1, CodeW.words, CodeW.caps, CodeW.roundE, CodeW.roundWt,
      if_neg h0, if_neg (by omega : ¬r < 2), if_pos (by omega : r < 14)]
    rfl
  simp only [rankBase, if_neg h0, if_neg h1, if_neg he, rankTable, hw, if_neg (by omega : ¬r < 2)]
  exact mid

theorem rankDigit_lt (U ow r k j : Nat) (hr : r < 15) (hk : k < CodeW.roundN r) :
    (CodeW.digitsAt U ow r k).getD j 0 < 256 := by
  obtain ⟨len, h⟩ := CodeW.wordsAt_ok U ow r hr
  have mem : CodeW.digitsAt U ow r k ∈ CodeW.wordsAt U ow r := by
    rw [CodeW.digitsAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  by_cases hj : j < (CodeW.digitsAt U ow r k).length
  · have hb := (h _ mem).2.2 _ hj
    have hc : ∀ x ∈ CodeW.capsAt U ow r, x < 256 := by
      unfold CodeW.capsAt CodeW.caps
      split_ifs <;> decide
    apply lt_of_le_of_lt hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← (h _ mem).1]; exact hj)]
    exact hc _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    decide

theorem RodataAt.rankDigit {s : MachineState} (h : RodataAt s) (U ow r k j : Nat)
    (hr : r < 15) (hk : k < CodeW.roundN r) (hj : j < 4) :
    (s.getByte (BitVec.ofNat 64 (rankBase U ow r + (4*k+j)))).zeroExtend 64 =
      BitVec.ofNat 64 ((CodeW.digitsAt U ow r k).getD j 0) := by
  obtain ⟨ha, _, hu⟩ := rankBase_bounds U ow r
  have hi : 4*k+j < (rankTable U ow r).length := by
    rw [rankTable_length _ _ _ hr]
    unfold CodeW.roundN at hk
    split_ifs at * <;> omega
  have hb : 4*k+j < 2048 := by rw [rankTable_length _ _ _ hr] at hi; split at hi <;> omega
  rw [(h.section (rankTable_mem U ow r hr)).byte ha hi (by unfold RO_TOP_LIMIT at hu; omega),
    rankTable_byte U ow r k j hr hk hj, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  have hl := rankDigit_lt U ow r k j hr hk
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end ShrincsGolfCandidate.S2769.Machine.Survive
