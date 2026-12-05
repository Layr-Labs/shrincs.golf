import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.CarryCodebook
import ShrincsGolfCandidate.Bgs4.WotsDpData
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,889 B` verified RV64IM specs for `decode_wots` and `dw_unrank_half` (`DecodeWots.lean`)

Provides in `namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers`:
1. `WotsDpTableAt` 64-bit dword read lemmas (`getMem_dp0`, `getMem_dp1`, `getMem_spl_lo`, `getMem_spl_hi`)
   bridging the `184,656`-byte ROM table at `WOTS_DP_BASE = 0xfd04e0` to `CarryCodebook.halfDp` and
   `CarryCodebook.halfSplitPref`.
2. `dwUnrankHalf_spec`: shared `36`-insn half-unranking routine (`dw_unrank_half`), matching
   `CarryCodebook.unrankHalf` and tracking the last `sp = w - 2` digit index in `a7`.
3. `decodeWotsPrefix40_spec` + `decodeWotsBody_spec`: shared `40`-insn base-`2^32` 136-bit divider and
   `137`-insn binary-search + restoring-division + two-half unranking body.
4. `decodeWotsVerify_spec` (`180` insns, matches `CarryCodebook.decodeHWotsCarry`) and
   `decodeWotsSign_spec` (`181` insns, matches `CarryCodebook.decodeHWotsFor`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.WotsDpData hiding WOTS_DP_BASE DP0_0_BASE DP1_0_BASE SPL_0_BASE DP0_1_BASE DP1_1_BASE SPL_1_BASE
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open scoped BigOperators

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: `WotsDpData` ↔ `CarryCodebook` Bridge & `WotsDpTableAt` Dword Reads
    ============================================================================ -/

private theorem dpCnt_le_pow (w b : Nat) : ∀ k c s, dpCnt w b k c s ≤ w ^ k
  | 0, c, s => by
    unfold dpCnt
    split_ifs <;> simp
  | k + 1, c, s => by
    unfold dpCnt
    calc ∑ d ∈ Finset.range w,
          if d ≤ s then
            if d = b then if c = 0 then 0 else dpCnt w b k (c - 1) (s - d)
            else dpCnt w b k c (s - d)
          else 0
      _ ≤ ∑ _d ∈ Finset.range w, w ^ k := by
          apply Finset.sum_le_sum; intro d _
          split_ifs
          · exact Nat.zero_le _
          · exact dpCnt_le_pow w b k (c - 1) (s - d)
          · exact dpCnt_le_pow w b k c (s - d)
          · exact Nat.zero_le _
      _ = w * w ^ k := by simp [Finset.sum_const, smul_eq_mul]
      _ = w ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]

theorem halfDp_lt_2p63 (l : Nat) (hl : l < 4) (k c s : Nat) (hk : k ≤ htL l / 2) :
    halfDp (htW l) (htW l - 2) k c s < 2 ^ 63 := by
  have h1 : halfDp (htW l) (htW l - 2) k c s ≤ (htW l) ^ k := dpCnt_le_pow _ _ k c s
  have h2 : (htW l) ^ k ≤ (htW l) ^ (htL l / 2) := Nat.pow_le_pow_right (htW_pos l) hk
  have h3 : (htW l) ^ (htL l / 2) < 2 ^ 63 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [htW, htL]
  omega

set_option maxRecDepth 65536 in
private theorem dpCnt_sum_eq_N_HTX_0 : dpCnt 65 63 20 0 524 + dpCnt 65 63 20 1 524 = N_HTX_0 := by
  have h := (dpRows_spec 65 63 524 (by decide) (by decide) 20).2.2 524 le_rfl
  rw [← h.1, ← h.2]; decide

set_option maxRecDepth 65536 in
private theorem dpCnt_sum_eq_N_HTX_2 : dpCnt 43 41 22 0 402 + dpCnt 43 41 22 1 402 = N_HTX_2 := by
  have h := (dpRows_spec 43 41 402 (by decide) (by decide) 22).2.2 402 le_rfl
  rw [← h.1, ← h.2]; decide

theorem halfSplitPref_total_eq (l : Nat) :
    halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) (htV l + 1) = N_HTX l := by
  rw [sum_halfSplitCount_eq_card]
  rcases l with _ | _ | _ | _ | n
  · simpa [htL, htW, htV, N_HTX] using dpCnt_sum_eq_N_HTX_0
  · simpa [htL, htW, htV, N_HTX] using dpCnt_sum_eq_N_HTX_0
  · simpa [htL, htW, htV, N_HTX] using dpCnt_sum_eq_N_HTX_2
  · simpa [htL, htW, htV, N_HTX, N_HTX_3, N_HTX_2] using dpCnt_sum_eq_N_HTX_2
  · simpa [htL, htW, htV, N_HTX, N_HTX_3, N_HTX_2] using dpCnt_sum_eq_N_HTX_2

theorem halfSplitPref_le_N_HTX (l : Nat) (sL : Nat) (hsL : sL ≤ htV l + 1) :
    halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) sL ≤ N_HTX l := by
  rw [← halfSplitPref_total_eq l]
  exact halfSplitPref_mono (htL l / 2) (htW l) (htW l - 2) (htV l) hsL

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]; ring

private theorem flatMap_getD_of_const_len {α β : Type} (l : List α) (f : α → List β) (c : Nat) (dflt : β)
    (hc : 0 < c) (hf : ∀ x ∈ l, (f x).length = c) (i j : Nat) (hi : i < l.length) (hj : j < c) :
    (l.flatMap f).getD (i * c + j) dflt = (f l[i]).getD j dflt := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_cons] at hi ⊢
    cases i with
    | zero =>
      have hfa : (f a).length = c := hf a (by simp)
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
    | succ i' =>
      have hfa : (f a).length = c := hf a (by simp)
      have hge : (f a).length ≤ (i' + 1) * c + j := by rw [hfa, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD]
      have hsub : (i' + 1) * c + j - (f a).length = i' * c + j := by rw [hfa, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      simpa using ih (fun x hx => hf x (by simp [hx])) i' (by omega)

private theorem splitCount_eq_halfSplitCount (w sp V h sL : Nat) (hw : 0 < w) (hsp : sp < w) (hsL : sL ≤ V) :
    splitCount w sp V h sL = halfSplitCount h w sp V sL := by
  have hspec := dpRows_spec w sp V hw hsp h
  have hL := hspec.2.2 sL hsL
  have hR := hspec.2.2 (V - sL) (by omega)
  unfold splitCount halfSplitCount halfDp
  simp only [hL.1, hL.2, hR.1, hR.2]

private theorem splitPrefixesAux_getD (f : Nat → Nat) :
    ∀ n acc out,
      (∀ j < out.length, out.reverse.getD j 0 = ∑ k ∈ Finset.range j, f k) →
      acc = ∑ k ∈ Finset.range out.length, f k →
      ∀ j < out.length + n + 1,
        (splitPrefixesAux f n acc out).getD j 0 = ∑ k ∈ Finset.range j, f k
  | 0, acc, out, hout, hacc, j, hj => by
    simp only [splitPrefixesAux, List.reverse_cons]
    have hlen : out.reverse.length = out.length := List.length_reverse
    by_cases hlt : j < out.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact hout j hlt
    · have hjeq : j = out.length := by omega
      subst hjeq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp [hacc]
  | n + 1, acc, out, hout, hacc, j, hj => by
    simp only [splitPrefixesAux]
    apply splitPrefixesAux_getD f n (acc + f out.length) (acc :: out)
    · intro k hk
      simp only [List.length_cons] at hk
      rw [List.reverse_cons]
      have hlen : out.reverse.length = out.length := List.length_reverse
      by_cases hlt : k < out.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        exact hout k hlt
      · have hkeq : k = out.length := by omega
        subst hkeq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        simp [hacc]
    · simp only [List.length_cons, Finset.sum_range_succ, hacc]
    · simp only [List.length_cons]; omega

private theorem splitPrefixes_getD_eq (w sp V h sL : Nat) (hw : 0 < w) (hsp : sp < w) (hsL : sL ≤ V + 1) :
    (splitPrefixes w sp V h).getD sL 0 = halfSplitPref h w sp V sL := by
  unfold splitPrefixes halfSplitPref
  rw [splitPrefixesAux_getD (splitCount w sp V h) (V + 1) 0 [] (by simp) (by simp) sL (by simp; omega)]
  apply Finset.sum_congr rfl; intro j hj
  exact splitCount_eq_halfSplitCount w sp V h j hw hsp (by have := Finset.mem_range.mp hj; omega)

private theorem u64Bytes_getD (n j : Nat) (hj : j < 8) :
    (u64Bytes n).getD j 0#8 = BitVec.ofNat 8 (n >>> (8 * j)) := by
  unfold u64Bytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hj]

private theorem u128Bytes_getD_lo (n j : Nat) (hj : j < 8) :
    (u128Bytes n).getD j 0#8 = BitVec.ofNat 8 (n >>> (8 * j)) := by
  unfold u128Bytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [u64Bytes_length]; exact hj),
      ← List.getD_eq_getElem?_getD, u64Bytes_getD n j hj]

private theorem u128Bytes_getD_hi (n j : Nat) (hj : j < 8) :
    (u128Bytes n).getD (8 + j) 0#8 = BitVec.ofNat 8 ((n >>> 64) >>> (8 * j)) := by
  unfold u128Bytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [u64Bytes_length]; omega),
      u64Bytes_length, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, u64Bytes_getD _ j hj]

/-- Core byte-to-dword bridge: if `WotsDpTableAt s` holds and 8 aligned bytes at `off` equal `u64Bytes val`,
    then `s.getMem (WOTS_DP_BASE + off) = BitVec.ofNat 64 val`. -/
private theorem getMem_of_u64Bytes {s : MachineState} (hs : WotsDpTableAt s)
    {off val : Nat} (hal : off % 8 = 0) (hbnd : off + 8 ≤ 184656)
    (hbytes : ∀ j < 8, wotsDpData.getD (off + j) 0#8 = BitVec.ofNat 8 (val >>> (8 * j))) :
    s.getMem (WOTS_DP_BASE + BitVec.ofNat 64 off) = BitVec.ofNat 64 val := by
  set addr := WOTS_DP_BASE + BitVec.ofNat 64 off
  have haddr_toNat : addr.toNat = DATA_LO + off := wots_dp_addr_toNat off (by omega)
  have haddr_al : addr.toNat % 8 = 0 := by rw [haddr_toNat, DATA_LO]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  set j := i / 8
  set r := i % 8
  have hj : j < 8 := by omega
  have hr : r < 8 := Nat.mod_lt i (by decide)
  have haddrj : addr + BitVec.ofNat 64 j = WOTS_DP_BASE + BitVec.ofNat 64 (off + j) := by
    simp only [addr, BitVec.add_assoc, bv_ofNat_add]
  have haddrj_toNat : (addr + BitVec.ofNat 64 j).toNat = DATA_LO + off + j := by
    rw [haddrj, wots_dp_addr_toNat (off + j) (by omega)]; omega
  have halign : alignToDword (addr + BitVec.ofNat 64 j) = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, haddrj_toNat, haddr_toNat, DATA_LO]; omega
  have hpos : (addr + BitVec.ofNat 64 j &&& 7#64).toNat = j := by
    have hmod : (addr + BitVec.ofNat 64 j &&& 7#64).toNat = (addr + BitVec.ofNat 64 j).toNat % 8 := by
      rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod, haddrj_toNat, DATA_LO]; omega
  have hbyte := hs (off + j) (by omega)
  rw [← haddrj] at hbyte
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD r) hbyte
  unfold MachineState.getByte byteOffset at hbit
  rw [halign, hpos, extractByte_getLsbD, hbytes j hj] at hbit
  simp only [hr, decide_true, Bool.true_and, show j * 8 + r = i by omega] at hbit
  rw [hbit, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hr, hi, decide_true, Bool.true_and, Nat.testBit_shiftRight, show 8 * j + r = i by omega]

private theorem wotsFamilyBytes_getD_dp0 (h w sp V : Nat) (hw : 0 < w) (hsp : sp < w)
    (k sum j : Nat) (hk : k ≤ h) (hsum : sum ≤ V) (hj : j < 8) :
    (wotsFamilyBytes h w sp V).getD (8 * (k * (V + 1) + sum) + j) 0#8 =
      BitVec.ofNat 8 (halfDp w sp k 0 sum >>> (8 * j)) := by
  unfold wotsFamilyBytes
  set rows := dpRowsAll h w sp V
  set b0 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes
  have hrow_len : ∀ r ∈ rows, ((List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes).length = (V + 1) * 8 := by
    intro r _; rw [length_flatMap_const _ _ 8 (fun _ _ => u64Bytes_length _), List.length_ofFn]
  have hb0_len : b0.length = (h + 1) * ((V + 1) * 8) := by
    rw [length_flatMap_const rows _ ((V + 1) * 8) hrow_len]; simp [rows, dpRowsAll]
  have hoff_lt : 8 * (k * (V + 1) + sum) + j < b0.length := by
    rw [hb0_len, show (h + 1) * ((V + 1) * 8) = 8 * ((h + 1) * (V + 1)) by ring]
    have : k * (V + 1) + sum < (h + 1) * (V + 1) := by
      calc k * (V + 1) + sum < k * (V + 1) + (V + 1) := by omega
        _ = (k + 1) * (V + 1) := by ring
        _ ≤ (h + 1) * (V + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hoff_lt, ← List.getD_eq_getElem?_getD]
  have hidx : 8 * (k * (V + 1) + sum) + j = k * ((V + 1) * 8) + (sum * 8 + j) := by ring
  rw [hidx]
  have hrows_len : rows.length = h + 1 := by simp [rows, dpRowsAll]
  rw [flatMap_getD_of_const_len rows _ ((V + 1) * 8) 0#8 (by omega) hrow_len k (sum * 8 + j) (by omega) (by omega)]
  have hrowk : rows[k]'(by omega) = dpRows w sp V k := by simp only [rows, dpRowsAll, List.getElem_ofFn]
  rw [hrowk]
  set lst := List.ofFn fun s : Fin (V + 1) => (dpRows w sp V k).1.getD s.val 0
  have hlst_len : lst.length = V + 1 := by simp [lst]
  rw [flatMap_getD_of_const_len lst u64Bytes 8 0#8 (by decide) (fun _ _ => u64Bytes_length _) sum j (by omega) hj]
  have hlsts : lst[sum]'(by omega) = (dpRows w sp V k).1.getD sum 0 := by simp only [lst, List.getElem_ofFn]
  rw [hlsts, u64Bytes_getD _ j hj, (dpRows_spec w sp V hw hsp k).2.2 sum hsum |>.1]
  rfl

private theorem wotsFamilyBytes_getD_dp1 (h w sp V : Nat) (hw : 0 < w) (hsp : sp < w)
    (k sum j : Nat) (hk : k ≤ h) (hsum : sum ≤ V) (hj : j < 8) :
    (wotsFamilyBytes h w sp V).getD ((h + 1) * ((V + 1) * 8) + 8 * (k * (V + 1) + sum) + j) 0#8 =
      BitVec.ofNat 8 (halfDp w sp k 1 sum >>> (8 * j)) := by
  unfold wotsFamilyBytes
  set rows := dpRowsAll h w sp V
  set b0 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes
  set b1 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.2.getD s.val 0).flatMap u64Bytes
  have hrow_len0 : ∀ r ∈ rows, ((List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes).length = (V + 1) * 8 := by
    intro r _; rw [length_flatMap_const _ _ 8 (fun _ _ => u64Bytes_length _), List.length_ofFn]
  have hrow_len1 : ∀ r ∈ rows, ((List.ofFn fun s : Fin (V + 1) => r.2.getD s.val 0).flatMap u64Bytes).length = (V + 1) * 8 := by
    intro r _; rw [length_flatMap_const _ _ 8 (fun _ _ => u64Bytes_length _), List.length_ofFn]
  have hb0_len : b0.length = (h + 1) * ((V + 1) * 8) := by
    rw [length_flatMap_const rows _ ((V + 1) * 8) hrow_len0]; simp [rows, dpRowsAll]
  have hb1_len : b1.length = (h + 1) * ((V + 1) * 8) := by
    rw [length_flatMap_const rows _ ((V + 1) * 8) hrow_len1]; simp [rows, dpRowsAll]
  have hoff_lt : 8 * (k * (V + 1) + sum) + j < b1.length := by
    rw [hb1_len, show (h + 1) * ((V + 1) * 8) = 8 * ((h + 1) * (V + 1)) by ring]
    have : k * (V + 1) + sum < (h + 1) * (V + 1) := by
      calc k * (V + 1) + sum < k * (V + 1) + (V + 1) := by omega
        _ = (k + 1) * (V + 1) := by ring
        _ ≤ (h + 1) * (V + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hb0_len]; omega), hb0_len,
      show (h + 1) * ((V + 1) * 8) + 8 * (k * (V + 1) + sum) + j - (h + 1) * ((V + 1) * 8) =
        8 * (k * (V + 1) + sum) + j by omega,
      List.getElem?_append_left hoff_lt, ← List.getD_eq_getElem?_getD]
  have hidx : 8 * (k * (V + 1) + sum) + j = k * ((V + 1) * 8) + (sum * 8 + j) := by ring
  rw [hidx]
  have hrows_len : rows.length = h + 1 := by simp [rows, dpRowsAll]
  rw [flatMap_getD_of_const_len rows _ ((V + 1) * 8) 0#8 (by omega) hrow_len1 k (sum * 8 + j) (by omega) (by omega)]
  have hrowk : rows[k]'(by omega) = dpRows w sp V k := by simp only [rows, dpRowsAll, List.getElem_ofFn]
  rw [hrowk]
  set lst := List.ofFn fun s : Fin (V + 1) => (dpRows w sp V k).2.getD s.val 0
  have hlst_len : lst.length = V + 1 := by simp [lst]
  rw [flatMap_getD_of_const_len lst u64Bytes 8 0#8 (by decide) (fun _ _ => u64Bytes_length _) sum j (by omega) hj]
  have hlsts : lst[sum]'(by omega) = (dpRows w sp V k).2.getD sum 0 := by simp only [lst, List.getElem_ofFn]
  rw [hlsts, u64Bytes_getD _ j hj, (dpRows_spec w sp V hw hsp k).2.2 sum hsum |>.2]
  rfl

private theorem wotsFamilyBytes_getD_spl (h w sp V : Nat) (hw : 0 < w) (hsp : sp < w)
    (sL j : Nat) (hsL : sL ≤ V + 1) (hj : j < 16) :
    (wotsFamilyBytes h w sp V).getD (2 * ((h + 1) * ((V + 1) * 8)) + 16 * sL + j) 0#8 =
      (u128Bytes (halfSplitPref h w sp V sL)).getD j 0#8 := by
  unfold wotsFamilyBytes
  set rows := dpRowsAll h w sp V
  set b0 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes
  set b1 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.2.getD s.val 0).flatMap u64Bytes
  have hlen01 : (b0 ++ b1).length = 2 * ((h + 1) * ((V + 1) * 8)) := by
    have hfl := wotsFamilyBytes_length h w sp V
    unfold wotsFamilyBytes at hfl
    have hbs : ((splitPrefixes w sp V h).flatMap u128Bytes).length = (V + 2) * 16 := by
      rw [length_flatMap_const _ _ 16 (fun _ _ => u128Bytes_length _), splitPrefixes_length]
    rw [List.length_append] at hfl
    change (b0 ++ b1).length + ((splitPrefixes w sp V h).flatMap u128Bytes).length = _ at hfl
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen01]; omega), hlen01,
      show 2 * ((h + 1) * ((V + 1) * 8)) + 16 * sL + j - 2 * ((h + 1) * ((V + 1) * 8)) = sL * 16 + j by omega,
      ← List.getD_eq_getElem?_getD]
  have hspl_len : (splitPrefixes w sp V h).length = V + 2 := splitPrefixes_length w sp V h
  rw [flatMap_getD_of_const_len (splitPrefixes w sp V h) u128Bytes 16 0#8 (by decide)
      (fun _ _ => u128Bytes_length _) sL j (by omega) hj]
  have hget : (splitPrefixes w sp V h)[sL]'(by omega) = halfSplitPref h w sp V sL := by
    have h1 := splitPrefixes_getD_eq w sp V h sL hw hsp hsL
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
  rw [hget]

private theorem bv_base_shift (a b c n : Nat) (h : a = b + c) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 n = BitVec.ofNat 64 b + BitVec.ofNat 64 (c + n) := by
  rw [bv_ofNat_add, bv_ofNat_add, h, Nat.add_assoc]

private theorem bv_base_shift8 (a b c n : Nat) (h : a = b + c) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 n + 8#64 = BitVec.ofNat 64 b + BitVec.ofNat 64 (c + n + 8) := by
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add, h]
  congr 1; omega

/-- `WotsDpTableAt` read of `dp0[k][sum]` at layer `l < 4`. -/
theorem WotsDpTableAt.getMem_dp0 {s : MachineState} (hs : WotsDpTableAt s)
    (l : Nat) (hl : l < 4) (k sum : Nat) (hk : k ≤ htL l / 2) (hsum : sum ≤ htV l) :
    s.getMem (htDp0Base l + BitVec.ofNat 64 (8 * (k * (htV l + 1) + sum))) =
      BitVec.ofNat 64 (halfDp (htW l) (htW l - 2) k 0 sum) := by
  have hlen0 : (wotsFamilyBytes 10 65 63 524).length = 100816 := by rw [wotsFamilyBytes_length]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [htDp0Base, htL, htW, htV, DP0_0_BASE] at hk hsum ⊢
    change s.getMem (WOTS_DP_BASE + BitVec.ofNat 64 (8 * (k * 525 + sum))) = _
    apply getMem_of_u64Bytes hs (off := 8 * (k * 525 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp0 10 65 63 524 (by decide) (by decide) k sum j hk hsum hj
  · simp [htDp0Base, htL, htW, htV, DP0_0_BASE] at hk hsum ⊢
    change s.getMem (WOTS_DP_BASE + BitVec.ofNat 64 (8 * (k * 525 + sum))) = _
    apply getMem_of_u64Bytes hs (off := 8 * (k * 525 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp0 10 65 63 524 (by decide) (by decide) k sum j hk hsum hj
  · simp [htDp0Base, htL, htW, htV, DP0_1_BASE] at hk hsum ⊢
    rw [show (0xfe8eb0#64 : Word) + BitVec.ofNat 64 (8 * (k * 403 + sum)) =
        WOTS_DP_BASE + BitVec.ofNat 64 (100816 + 8 * (k * 403 + sum)) from
          bv_base_shift 0xfe8eb0 0xfd04e0 100816 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 100816 + 8 * (k * 403 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 100816 + 8 * (k * 403 + sum) + j - 100816 = 8 * (k * 403 + sum) + j by omega, ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp0 11 43 41 402 (by decide) (by decide) k sum j hk hsum hj
  · simp [htDp0Base, htL, htW, htV, DP0_1_BASE] at hk hsum ⊢
    rw [show (0xfe8eb0#64 : Word) + BitVec.ofNat 64 (8 * (k * 403 + sum)) =
        WOTS_DP_BASE + BitVec.ofNat 64 (100816 + 8 * (k * 403 + sum)) from
          bv_base_shift 0xfe8eb0 0xfd04e0 100816 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 100816 + 8 * (k * 403 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 100816 + 8 * (k * 403 + sum) + j - 100816 = 8 * (k * 403 + sum) + j by omega, ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp0 11 43 41 402 (by decide) (by decide) k sum j hk hsum hj

/-- `WotsDpTableAt` read of `dp1[k][sum]` at layer `l < 4`. -/
theorem WotsDpTableAt.getMem_dp1 {s : MachineState} (hs : WotsDpTableAt s)
    (l : Nat) (hl : l < 4) (k sum : Nat) (hk : k ≤ htL l / 2) (hsum : sum ≤ htV l) :
    s.getMem (htDp1Base l + BitVec.ofNat 64 (8 * (k * (htV l + 1) + sum))) =
      BitVec.ofNat 64 (halfDp (htW l) (htW l - 2) k 1 sum) := by
  have hlen0 : (wotsFamilyBytes 10 65 63 524).length = 100816 := by rw [wotsFamilyBytes_length]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [htDp1Base, htL, htW, htV, DP1_0_BASE] at hk hsum ⊢
    rw [show (0xfdb958#64 : Word) + BitVec.ofNat 64 (8 * (k * 525 + sum)) =
        WOTS_DP_BASE + BitVec.ofNat 64 (46200 + 8 * (k * 525 + sum)) from
          bv_base_shift 0xfdb958 0xfd04e0 46200 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 46200 + 8 * (k * 525 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp1 10 65 63 524 (by decide) (by decide) k sum j hk hsum hj
  · simp [htDp1Base, htL, htW, htV, DP1_0_BASE] at hk hsum ⊢
    rw [show (0xfdb958#64 : Word) + BitVec.ofNat 64 (8 * (k * 525 + sum)) =
        WOTS_DP_BASE + BitVec.ofNat 64 (46200 + 8 * (k * 525 + sum)) from
          bv_base_shift 0xfdb958 0xfd04e0 46200 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 46200 + 8 * (k * 525 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp1 10 65 63 524 (by decide) (by decide) k sum j hk hsum hj
  · simp [htDp1Base, htL, htW, htV, DP1_1_BASE] at hk hsum ⊢
    rw [show (0xff25d0#64 : Word) + BitVec.ofNat 64 (8 * (k * 403 + sum)) =
        WOTS_DP_BASE + BitVec.ofNat 64 (139504 + 8 * (k * 403 + sum)) from
          bv_base_shift 0xff25d0 0xfd04e0 139504 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 139504 + 8 * (k * 403 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 139504 + 8 * (k * 403 + sum) + j - 100816 = 38688 + 8 * (k * 403 + sum) + j by omega, ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp1 11 43 41 402 (by decide) (by decide) k sum j hk hsum hj
  · simp [htDp1Base, htL, htW, htV, DP1_1_BASE] at hk hsum ⊢
    rw [show (0xff25d0#64 : Word) + BitVec.ofNat 64 (8 * (k * 403 + sum)) =
        WOTS_DP_BASE + BitVec.ofNat 64 (139504 + 8 * (k * 403 + sum)) from
          bv_base_shift 0xff25d0 0xfd04e0 139504 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 139504 + 8 * (k * 403 + sum)) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 139504 + 8 * (k * 403 + sum) + j - 100816 = 38688 + 8 * (k * 403 + sum) + j by omega, ← List.getD_eq_getElem?_getD]
    exact wotsFamilyBytes_getD_dp1 11 43 41 402 (by decide) (by decide) k sum j hk hsum hj

/-- `WotsDpTableAt` read of `spl[sL]` low 64 bits at layer `l < 4`. -/
theorem WotsDpTableAt.getMem_spl_lo {s : MachineState} (hs : WotsDpTableAt s)
    (l : Nat) (hl : l < 4) (sL : Nat) (hsL : sL ≤ htV l + 1) :
    s.getMem (htSplBase l + BitVec.ofNat 64 (16 * sL)) =
      BitVec.ofNat 64 (halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) sL) := by
  have hlen0 : (wotsFamilyBytes 10 65 63 524).length = 100816 := by rw [wotsFamilyBytes_length]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [htSplBase, htL, htW, htV, SPL_0_BASE] at hsL ⊢
    rw [show (0xfe6dd0#64 : Word) + BitVec.ofNat 64 (16 * sL) =
        WOTS_DP_BASE + BitVec.ofNat 64 (92400 + 16 * sL) from
          bv_base_shift 0xfe6dd0 0xfd04e0 92400 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 92400 + 16 * sL) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD,
        wotsFamilyBytes_getD_spl 10 65 63 524 (by decide) (by decide) sL j hsL (by omega), u128Bytes_getD_lo _ j hj]
  · simp [htSplBase, htL, htW, htV, SPL_0_BASE] at hsL ⊢
    rw [show (0xfe6dd0#64 : Word) + BitVec.ofNat 64 (16 * sL) =
        WOTS_DP_BASE + BitVec.ofNat 64 (92400 + 16 * sL) from
          bv_base_shift 0xfe6dd0 0xfd04e0 92400 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 92400 + 16 * sL) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD,
        wotsFamilyBytes_getD_spl 10 65 63 524 (by decide) (by decide) sL j hsL (by omega), u128Bytes_getD_lo _ j hj]
  · simp [htSplBase, htL, htW, htV, SPL_1_BASE] at hsL ⊢
    rw [show (0xffbcf0#64 : Word) + BitVec.ofNat 64 (16 * sL) =
        WOTS_DP_BASE + BitVec.ofNat 64 (178192 + 16 * sL) from
          bv_base_shift 0xffbcf0 0xfd04e0 178192 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 178192 + 16 * sL) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 178192 + 16 * sL + j - 100816 = 77376 + 16 * sL + j by omega, ← List.getD_eq_getElem?_getD,
        wotsFamilyBytes_getD_spl 11 43 41 402 (by decide) (by decide) sL j hsL (by omega), u128Bytes_getD_lo _ j hj]
  · simp [htSplBase, htL, htW, htV, SPL_1_BASE] at hsL ⊢
    rw [show (0xffbcf0#64 : Word) + BitVec.ofNat 64 (16 * sL) =
        WOTS_DP_BASE + BitVec.ofNat 64 (178192 + 16 * sL) from
          bv_base_shift 0xffbcf0 0xfd04e0 178192 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 178192 + 16 * sL) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 178192 + 16 * sL + j - 100816 = 77376 + 16 * sL + j by omega, ← List.getD_eq_getElem?_getD,
        wotsFamilyBytes_getD_spl 11 43 41 402 (by decide) (by decide) sL j hsL (by omega), u128Bytes_getD_lo _ j hj]

/-- `WotsDpTableAt` read of `spl[sL]` high 64 bits at layer `l < 4`. -/
theorem WotsDpTableAt.getMem_spl_hi {s : MachineState} (hs : WotsDpTableAt s)
    (l : Nat) (hl : l < 4) (sL : Nat) (hsL : sL ≤ htV l + 1) :
    s.getMem (htSplBase l + BitVec.ofNat 64 (16 * sL) + 8#64) =
      BitVec.ofNat 64 (halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) sL / 2 ^ 64) := by
  have hlen0 : (wotsFamilyBytes 10 65 63 524).length = 100816 := by rw [wotsFamilyBytes_length]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [htSplBase, htL, htW, htV, SPL_0_BASE] at hsL ⊢
    rw [show (0xfe6dd0#64 : Word) + BitVec.ofNat 64 (16 * sL) + 8#64 =
        WOTS_DP_BASE + BitVec.ofNat 64 (92400 + 16 * sL + 8) from
          bv_base_shift8 0xfe6dd0 0xfd04e0 92400 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 92400 + 16 * sL + 8) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD,
        show 92400 + 16 * sL + 8 + j = 92400 + 16 * sL + (8 + j) by omega,
        wotsFamilyBytes_getD_spl 10 65 63 524 (by decide) (by decide) sL (8 + j) hsL (by omega),
        u128Bytes_getD_hi _ j hj]; simp only [Nat.shiftRight_eq_div_pow]
  · simp [htSplBase, htL, htW, htV, SPL_0_BASE] at hsL ⊢
    rw [show (0xfe6dd0#64 : Word) + BitVec.ofNat 64 (16 * sL) + 8#64 =
        WOTS_DP_BASE + BitVec.ofNat 64 (92400 + 16 * sL + 8) from
          bv_base_shift8 0xfe6dd0 0xfd04e0 92400 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 92400 + 16 * sL + 8) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen0]; omega), ← List.getD_eq_getElem?_getD,
        show 92400 + 16 * sL + 8 + j = 92400 + 16 * sL + (8 + j) by omega,
        wotsFamilyBytes_getD_spl 10 65 63 524 (by decide) (by decide) sL (8 + j) hsL (by omega),
        u128Bytes_getD_hi _ j hj]; simp only [Nat.shiftRight_eq_div_pow]
  · simp [htSplBase, htL, htW, htV, SPL_1_BASE] at hsL ⊢
    rw [show (0xffbcf0#64 : Word) + BitVec.ofNat 64 (16 * sL) + 8#64 =
        WOTS_DP_BASE + BitVec.ofNat 64 (178192 + 16 * sL + 8) from
          bv_base_shift8 0xffbcf0 0xfd04e0 178192 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 178192 + 16 * sL + 8) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 178192 + 16 * sL + 8 + j - 100816 = 77376 + 16 * sL + (8 + j) by omega, ← List.getD_eq_getElem?_getD,
        wotsFamilyBytes_getD_spl 11 43 41 402 (by decide) (by decide) sL (8 + j) hsL (by omega),
        u128Bytes_getD_hi _ j hj]; simp only [Nat.shiftRight_eq_div_pow]
  · simp [htSplBase, htL, htW, htV, SPL_1_BASE] at hsL ⊢
    rw [show (0xffbcf0#64 : Word) + BitVec.ofNat 64 (16 * sL) + 8#64 =
        WOTS_DP_BASE + BitVec.ofNat 64 (178192 + 16 * sL + 8) from
          bv_base_shift8 0xffbcf0 0xfd04e0 178192 _ (by decide)]
    apply getMem_of_u64Bytes hs (off := 178192 + 16 * sL + 8) (by omega) (by omega)
    intro j hj; unfold wotsDpData
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
        show 178192 + 16 * sL + 8 + j - 100816 = 77376 + 16 * sL + (8 + j) by omega, ← List.getD_eq_getElem?_getD,
        wotsFamilyBytes_getD_spl 11 43 41 402 (by decide) (by decide) sL (8 + j) hsL (by omega),
        u128Bytes_getD_hi _ j hj]; simp only [Nat.shiftRight_eq_div_pow]

/-! ============================================================================
    SECTION 2: `dw_unrank_half` (`36` insns, shared between `sign` and `verify`)
    ============================================================================ -/

private theorem getByte_setPC (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := rfl
private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

/-- Last index (starting at `off`) of an element equal to `sp` in `ds`, defaulting to `acc`. -/
def lastHitList (sp : Nat) : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | off, acc, d :: ds => lastHitList sp (off + 1) (if d = sp then off else acc) ds

theorem lastHitList_append (sp : Nat) : ∀ off acc xs ys,
    lastHitList sp off acc (xs ++ ys) = lastHitList sp (off + xs.length) (lastHitList sp off acc xs) ys
  | _, _, [], _ => by simp [lastHitList]
  | off, acc, x :: xs, ys => by
    simp only [List.cons_append, lastHitList, List.length_cons]
    rw [lastHitList_append sp (off + 1) _ xs ys, show off + 1 + xs.length = off + (xs.length + 1) by omega]

theorem lastHitList_eq_step1Idx (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
    (hlt : ∀ d ∈ ds, d < htW l) (hcnt : (ds.filter (· == htW l - 2)).length ≤ 1) :
    lastHitList (htW l - 2) 0 0 ds = Scheme.step1Idx l (listToWotsDigits ds) := by
  have hw80 := htW_le_80 l
  have hL24 := htL_le_24 l
  have hget : ∀ (i : Nat) (hi : i < ds.length), (listToWotsDigits ds ⟨i, by omega⟩).val = ds.getD i 0 := by
    intro i hi
    simp only [listToWotsDigits]
    have hmem : ds.getD i 0 ∈ ds := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (hlt _ hmem) hw80)
  have haux : ∀ (xs : List Nat) (off acc : Nat),
      (xs.filter (· == htW l - 2)).length ≤ 1 →
      lastHitList (htW l - 2) off acc xs =
        match (List.range xs.length).find? (fun j => xs.getD j 0 == htW l - 2) with
        | some j => off + j
        | none => acc := by
    intro xs
    induction xs with
    | nil => intro off acc _; rfl
    | cons x rest ih =>
      intro off acc hflt
      simp only [lastHitList, List.length_cons, List.range_succ_eq_map, List.find?_cons]
      simp only [List.filter_cons] at hflt
      by_cases hx : x = htW l - 2
      · have hbeq : (x == htW l - 2) = true := beq_iff_eq.mpr hx
        simp only [List.getD_cons_zero, hbeq, ↓reduceIte, List.length_cons] at hflt
        simp only [hx, ↓reduceIte, List.getD_cons_zero, beq_self_eq_true]
        have hrest0 : (rest.filter (· == htW l - 2)).length = 0 := by omega
        rw [ih (off + 1) off (by omega)]
        have hnone : (List.range rest.length).find? (fun j => rest.getD j 0 == htW l - 2) = none := by
          rw [List.find?_eq_none]; intro j hj
          have hjlt := List.mem_range.mp hj
          have hmem : rest.getD j 0 ∈ rest := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]; exact List.getElem_mem hjlt
          intro htrue
          have hmemf : rest.getD j 0 ∈ rest.filter (· == htW l - 2) := List.mem_filter.mpr ⟨hmem, htrue⟩
          have hpos := List.length_pos_of_mem hmemf; omega
        rw [hnone]; simp
      · have hbeq : (x == htW l - 2) = false := beq_false_of_ne hx
        simp only [hx, ↓reduceIte, List.getD_cons_zero, hbeq, Bool.false_eq_true] at hflt ⊢
        rw [ih (off + 1) acc hflt]
        have hfind_map : ((List.range rest.length).map (· + 1)).find? (fun j => (x :: rest).getD j 0 == htW l - 2) =
            ((List.range rest.length).find? (fun j => rest.getD j 0 == htW l - 2)).map (· + 1) := by
          rw [List.find?_map]; congr 1
        rw [hfind_map]
        generalize hopt : (List.range rest.length).find? (fun j => rest.getD j 0 == htW l - 2) = opt
        cases opt with
        | none => rfl
        | some j => change off + 1 + j = off + (j + 1); omega
  rw [haux ds 0 0 hcnt]
  unfold Scheme.step1Idx Scheme.htVf
  rw [← hlen]
  have hcongr : (List.range ds.length).find? (fun j => ds.getD j 0 == htW l - 2) =
      (List.range ds.length).find? (fun i =>
        (if h : i < 24 then (listToWotsDigits ds ⟨i, h⟩).val else 0) == htW l - 2) := by
    have : ∀ (ls : List Nat), (∀ i ∈ ls, i < ds.length) →
        ls.find? (fun j => ds.getD j 0 == htW l - 2) =
        ls.find? (fun i => (if h : i < 24 then (listToWotsDigits ds ⟨i, h⟩).val else 0) == htW l - 2) := by
      intro ls hls; induction ls with
      | nil => rfl
      | cons a t iht =>
        have ha := hls a (by simp)
        simp only [List.find?_cons, show a < 24 by omega, ↓reduceDIte, hget a ha]
        rw [iht (fun x hx => hls x (by simp [hx]))]
    exact this (List.range ds.length) (fun i hi => List.mem_range.mp hi)
  rw [hcongr]
  cases (List.range ds.length).find? (fun i =>
      (if h : i < 24 then (listToWotsDigits ds ⟨i, h⟩).val else 0) == htW l - 2) with
  | none => rfl
  | some j => simp

/-- Exact set of registers clobbered by `dw_unrank_half` (preserves `ra, sp, s0..s11, a6`). -/
def dwUnrankHalfClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x28, .x29, .x30, .x31]

/-- Memory range written by `dw_unrank_half`: `ADDR_DIGITS[0..24)` (`[0x1300, 0x1318)`). -/
def dwDigitsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private def dwuhBlkInit  : List (BitVec 32) := (dwUnrankHalfCode.drop 0).take 3
private def dwuhBlkPos   : List (BitVec 32) := (dwUnrankHalfCode.drop 3).take 6
private def dwuhBlkD0    : List (BitVec 32) := (dwUnrankHalfCode.drop 9).take 1
private def dwuhBlkD1    : List (BitVec 32) := (dwUnrankHalfCode.drop 10).take 1
private def dwuhBlkD2    : List (BitVec 32) := (dwUnrankHalfCode.drop 11).take 3
private def dwuhBlkNsp   : List (BitVec 32) := (dwUnrankHalfCode.drop 14).take 2
private def dwuhBlkLd1   : List (BitVec 32) := (dwUnrankHalfCode.drop 16).take 2
private def dwuhBlkLd0   : List (BitVec 32) := (dwUnrankHalfCode.drop 18).take 1
private def dwuhBlkCmp   : List (BitVec 32) := (dwUnrankHalfCode.drop 19).take 1
private def dwuhBlkSub   : List (BitVec 32) := (dwUnrankHalfCode.drop 20).take 1
private def dwuhBlkSkip  : List (BitVec 32) := (dwUnrankHalfCode.drop 21).take 4
private def dwuhBlkS1Chk : List (BitVec 32) := (dwUnrankHalfCode.drop 26).take 1
private def dwuhBlkS1Set : List (BitVec 32) := (dwUnrankHalfCode.drop 27).take 3
private def dwuhBlkNext  : List (BitVec 32) := (dwUnrankHalfCode.drop 30).take 5

shrincs_block dwuhSymInit  := symRun {} dwuhBlkInit  0x1000#64 6
shrincs_block dwuhSymPos   := symRun {} dwuhBlkPos   0x1000#64 8
shrincs_block dwuhSymD0    := symRun {} dwuhBlkD0    0x1000#64 4
shrincs_block dwuhSymD1    := symRun {} dwuhBlkD1    0x1000#64 4
shrincs_block dwuhSymD2    := symRun {} dwuhBlkD2    0x1000#64 6
shrincs_block dwuhSymNsp   := symRun {} dwuhBlkNsp   0x1000#64 4
shrincs_block dwuhSymLd1   := symRun {} dwuhBlkLd1   0x1000#64 4
shrincs_block dwuhSymLd0   := symRun {} dwuhBlkLd0   0x1000#64 4
shrincs_block dwuhSymCmp   := symRun {} dwuhBlkCmp   0x1000#64 4
shrincs_block dwuhSymSub   := symRun {} dwuhBlkSub   0x1000#64 4
shrincs_block dwuhSymSkip  := symRun {} dwuhBlkSkip  0x1000#64 6
shrincs_block dwuhSymS1Chk := symRun {} dwuhBlkS1Chk 0x1000#64 4
shrincs_block dwuhSymS1Set := symRun {} dwuhBlkS1Set 0x1000#64 6
shrincs_block dwuhSymNext  := symRun {} dwuhBlkNext  0x1000#64 8

private theorem dwuhIndepInit  : allPcIndep dwuhBlkInit  = true := rfl
private theorem dwuhIndepPos   : allPcIndep dwuhBlkPos   = true := rfl
private theorem dwuhIndepD0    : allPcIndep dwuhBlkD0    = true := rfl
private theorem dwuhIndepD1    : allPcIndep dwuhBlkD1    = true := rfl
private theorem dwuhIndepD2    : allPcIndep dwuhBlkD2    = true := rfl
private theorem dwuhIndepNsp   : allPcIndep dwuhBlkNsp   = true := rfl
private theorem dwuhIndepLd1   : allPcIndep dwuhBlkLd1   = true := rfl
private theorem dwuhIndepLd0   : allPcIndep dwuhBlkLd0   = true := rfl
private theorem dwuhIndepCmp   : allPcIndep dwuhBlkCmp   = true := rfl
private theorem dwuhIndepSub   : allPcIndep dwuhBlkSub   = true := rfl
private theorem dwuhIndepSkip  : allPcIndep dwuhBlkSkip  = true := rfl
private theorem dwuhIndepS1Chk : allPcIndep dwuhBlkS1Chk = true := rfl
private theorem dwuhIndepS1Set : allPcIndep dwuhBlkS1Set = true := rfl
private theorem dwuhIndepNext  : allPcIndep dwuhBlkNext  = true := rfl

private theorem dwuhPresInit  : regFilePreserved [.x5, .x14] dwuhSymInit.res.st.regs = true := rfl
private theorem dwuhPresPos   : regFilePreserved [.x6, .x7, .x28, .x29] dwuhSymPos.res.st.regs = true := rfl
private theorem dwuhPresD0    : regFilePreserved [] dwuhSymD0.res.st.regs = true := rfl
private theorem dwuhPresD1    : regFilePreserved [] dwuhSymD1.res.st.regs = true := rfl
private theorem dwuhPresD2    : regFilePreserved [.x15, .x31] dwuhSymD2.res.st.regs = true := rfl
private theorem dwuhPresNsp   : regFilePreserved [.x15] dwuhSymNsp.res.st.regs = true := rfl
private theorem dwuhPresLd1   : regFilePreserved [.x31] dwuhSymLd1.res.st.regs = true := rfl
private theorem dwuhPresLd0   : regFilePreserved [.x31] dwuhSymLd0.res.st.regs = true := rfl
private theorem dwuhPresCmp   : regFilePreserved [] dwuhSymCmp.res.st.regs = true := rfl
private theorem dwuhPresSub   : regFilePreserved [.x12] dwuhSymSub.res.st.regs = true := rfl
private theorem dwuhPresSkip  : regFilePreserved [.x7, .x28, .x29] dwuhSymSkip.res.st.regs = true := rfl
private theorem dwuhPresS1Chk : regFilePreserved [] dwuhSymS1Chk.res.st.regs = true := rfl
private theorem dwuhPresS1Set : regFilePreserved [.x17, .x30] dwuhSymS1Set.res.st.regs = true := rfl
private theorem dwuhPresNext  : regFilePreserved [.x5, .x10, .x11, .x13] dwuhSymNext.res.st.regs = true := rfl

private theorem dwuhMemInit  : dwuhSymInit.res.st.mem = [] := rfl
private theorem dwuhMemPos   : dwuhSymPos.res.st.mem = [] := rfl
private theorem dwuhMemD0    : dwuhSymD0.res.st.mem = [] := rfl
private theorem dwuhMemD1    : dwuhSymD1.res.st.mem = [] := rfl
private theorem dwuhMemD2    : dwuhSymD2.res.st.mem = [] := rfl
private theorem dwuhMemNsp   : dwuhSymNsp.res.st.mem = [] := rfl
private theorem dwuhMemLd1   : dwuhSymLd1.res.st.mem = [] := rfl
private theorem dwuhMemLd0   : dwuhSymLd0.res.st.mem = [] := rfl
private theorem dwuhMemCmp   : dwuhSymCmp.res.st.mem = [] := rfl
private theorem dwuhMemSub   : dwuhSymSub.res.st.mem = [] := rfl
private theorem dwuhMemSkip  : dwuhSymSkip.res.st.mem = [] := rfl
private theorem dwuhMemS1Chk : dwuhSymS1Chk.res.st.mem = [] := rfl
private theorem dwuhMemS1Set : dwuhSymS1Set.res.st.mem = [] := rfl
private theorem dwuhMemNext  : dwuhSymNext.res.st.mem = [] := rfl

private theorem decode_sb_x13_x29_0 : decodeInstruction 0x01d68023#32 = some (.base (.SB .x13 .x29 0#12)) := rfl

private theorem accessValid_dp_dword (l : Nat) (hl : l < 4) (k sum : Nat) (hk : k ≤ htL l / 2) (hsum : sum ≤ htV l) :
    accessValid (htDp0Base l + BitVec.ofNat 64 (8 * (k * (htV l + 1) + sum))) 8 = true ∧
    accessValid (htDp1Base l + BitVec.ofNat 64 (8 * (k * (htV l + 1) + sum))) 8 = true := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [htDp0Base, htDp1Base, htL, htV, DP0_0_BASE, DP1_0_BASE, DP0_1_BASE, DP1_1_BASE,
      show 0 < 2 by decide, show 1 < 2 by decide, show ¬ (2 < 2) by decide, show ¬ (3 < 2) by decide,
      ↓reduceIte] at hk hsum ⊢ <;>
    constructor <;>
    exact accessValid_of_nat _ 8
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp [MEMORY_BYTES]; omega)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)

private theorem bv_sub_ofNat_eq {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem bv_dp_sub8 (base : Word) (row sum d0 : Nat) (h : d0 < sum) (hbnd : 8 * (row + sum) < 2 ^ 64) :
    base + BitVec.ofNat 64 (8 * (row + (sum - d0))) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (8 * (row + (sum - (d0 + 1)))) := by
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  have h1 : 8 * (row + (sum - d0)) - 8 = 8 * (row + (sum - (d0 + 1))) := by omega
  simpa [h1] using bv_ofNat_add_neg8 (n := 8 * (row + (sum - d0))) (by omega) (by omega)

private theorem halfDp_succ_eq_rankSum (w sp k rkk rs : Nat) (hrkk : rkk ≤ 1) :
    halfDp w sp (k + 1) rkk rs = rankHalfDigitSum w sp k rkk rs w := by
  unfold halfDp rankHalfDigitSum
  simp only [halfDp]
  conv_lhs => unfold dpCnt
  apply Finset.sum_congr rfl
  intro d _
  by_cases hds : d ≤ rs <;> by_cases hdb : d = sp <;> by_cases hc0 : rkk = 0 <;>
    simp [hds, hdb, hc0, show rkk - 1 = 0 by omega]

private theorem rankHalfDigitSum_eq_above (w sp k rkk rs : Nat) :
    ∀ n, rs < n → rankHalfDigitSum w sp k rkk rs n = rankHalfDigitSum w sp k rkk rs (rs + 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : rs < m
    · unfold rankHalfDigitSum; rw [Finset.sum_range_succ]
      have h0 : ¬ (m ≤ rs) := by omega
      simp only [h0, ↓reduceIte, ite_self, Nat.add_zero]
      exact ih hm
    · have : m = rs := by omega
      subst this; rfl

/-- Inner digit search loop `dw_uh_d` (`words 9..25` of `dw_unrank_half`):
    finds `unrankHalfDigit w sp k rkk rs rk fuel` and lands at `dw_uh_pick` (`word 25`). -/
private theorem dwuh_digit_loop {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (l : Nat) (hl : l < 4) (k rkk rs : Nat) (hk : k < htL l / 2) (hrkk : rkk ≤ 1) (hrs : rs ≤ htV l) :
    ∀ (fuel rk : Nat) (s : MachineState),
      fuel ≤ htW l →
      rk < rankHalfDigitSum (htW l) (htW l - 2) k rkk rs (htW l) -
           rankHalfDigitSum (htW l) (htW l - 2) k rkk rs (htW l - fuel) →
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x10 = BitVec.ofNat 64 rkk →
      s.getReg .x12 = BitVec.ofNat 64 rk →
      s.getReg .x14 = BitVec.ofNat 64 (htW l - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (htW l - fuel) →
      s.getReg .x7  = htDp0Base l + BitVec.ofNat 64 (8 * (k * (htV l + 1) + (rs - (htW l - fuel)))) →
      s.getReg .x28 = htDp1Base l + BitVec.ofNat 64 (8 * (k * (htV l + 1) + (rs - (htW l - fuel)))) →
      WotsDpTableAt s →
      let res := unrankHalfDigit (htW l) (htW l - 2) k rkk rs rk fuel
      ∃ (n : Nat) (t : MachineState),
        Steps image s n n t ∧
        n ≤ 11 * (res.1 - (htW l - fuel)) + 6 ∧
        t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
        t.getReg .x29 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x15 = BitVec.ofNat 64 res.2.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 res.2.2 ∧
        htW l - fuel ≤ res.1 ∧ res.1 < htW l ∧ res.1 ≤ rs ∧
        res.2.1 ≤ 1 ∧ res.2.2 < halfDp (htW l) (htW l - 2) k res.2.1 (rs - res.1) ∧
        RegsPreserved [.x7, .x12, .x15, .x28, .x29, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  set w := htW l
  set sp := w - 2
  set V := htV l
  have hw_lt : w < 80 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [w, htW]
  have hV_le : V ≤ 524 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [V, htV]
  have hV_lt : V < 600 := by omega
  have hk_lt : k < 12 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htL] at hk <;> omega
  have hsubD0   : CodeAt image (base + BitVec.ofNat 64 (4 * 9))  dwuhBlkD0   := CodeAt.sub hcode 9 1 (by decide)
  have hsubD1   : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dwuhBlkD1   := CodeAt.sub hcode 10 1 (by decide)
  have hsubD2   : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dwuhBlkD2   := CodeAt.sub hcode 11 3 (by decide)
  have hsubNsp  : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dwuhBlkNsp  := CodeAt.sub hcode 14 2 (by decide)
  have hsubLd1  : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dwuhBlkLd1  := CodeAt.sub hcode 16 2 (by decide)
  have hsubLd0  : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) dwuhBlkLd0  := CodeAt.sub hcode 18 1 (by decide)
  have hsubCmp  : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) dwuhBlkCmp  := CodeAt.sub hcode 19 1 (by decide)
  have hsubSub  : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) dwuhBlkSub  := CodeAt.sub hcode 20 1 (by decide)
  have hsubSkip : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwuhBlkSkip := CodeAt.sub hcode 21 4 (by decide)
  intro fuel
  induction fuel with
  | zero =>
    intro rk s _ hlt; simp only [Nat.sub_zero, Nat.sub_self] at hlt; omega
  | succ fuel ih =>
    intro rk s hfw hlt hpc ha0 ha2 ha4 ht4 ht2 ht3 hdp
    set d0 := w - (fuel + 1)
    have hwf : w - fuel = d0 + 1 := by omega
    have hd0_le_rs : d0 ≤ rs := by
      by_contra hgt
      have hgt' : rs < d0 := by omega
      have h1 := rankHalfDigitSum_eq_above w sp k rkk rs w (by omega)
      have h2 := rankHalfDigitSum_eq_above w sp k rkk rs d0 hgt'
      omega
    have hsum_step : rankHalfDigitSum w sp k rkk rs (d0 + 1) =
        rankHalfDigitSum w sp k rkk rs d0 +
          (if d0 = sp then if rkk = 0 then 0 else halfDp w sp k 0 (rs - d0)
           else halfDp w sp k rkk (rs - d0)) := by
      unfold rankHalfDigitSum; rw [Finset.sum_range_succ]; simp [hd0_le_rs]
    have hsum_mono : rankHalfDigitSum w sp k rkk rs (d0 + 1) ≤ rankHalfDigitSum w sp k rkk rs w := by
      unfold rankHalfDigitSum; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hval_dp := accessValid_dp_dword l hl k (rs - d0) (by omega) (by omega)
    have hmem_dp0 : s.getMem (htDp0Base l + BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - d0)))) =
        BitVec.ofNat 64 (halfDp w sp k 0 (rs - d0)) := WotsDpTableAt.getMem_dp0 hdp l hl k (rs - d0) (by omega) (by omega)
    have hmem_dp1 : s.getMem (htDp1Base l + BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - d0)))) =
        BitVec.ofNat 64 (halfDp w sp k 1 (rs - d0)) := WotsDpTableAt.getMem_dp1 hdp l hl k (rs - d0) (by omega) (by omega)
    have hdp0_lt : halfDp w sp k 0 (rs - d0) < 2 ^ 63 := halfDp_lt_2p63 l hl k 0 (rs - d0) (by omega)
    have hdp1_lt : halfDp w sp k 1 (rs - d0) < 2 ^ 63 := halfDp_lt_2p63 l hl k 1 (rs - d0) (by omega)
    have hrk_lt64 : rk < 2 ^ 64 := by
      have htot : rankHalfDigitSum w sp k rkk rs w = halfDp w sp (k + 1) rkk rs := (halfDp_succ_eq_rankSum w sp k rkk rs hrkk).symm
      have hlt63 : halfDp w sp (k + 1) rkk rs < 2 ^ 63 := halfDp_lt_2p63 l hl (k + 1) rkk rs (by omega)
      omega
    -- Helper for executing `dw_uh_skip` (words 21..24) + recursive call on `fuel`
    have do_skip : ∀ (rk' : Nat) (sS : MachineState) (preN : Nat),
        Steps image s preN preN sS → preN ≤ 7 →
        sS.pc = base + BitVec.ofNat 64 (4 * 21) →
        sS.getReg .x12 = BitVec.ofNat 64 rk' →
        rk' < rankHalfDigitSum w sp k rkk rs w - rankHalfDigitSum w sp k rkk rs (w - fuel) →
        RegsPreserved [.x12, .x15, .x31] s sS →
        (∀ a, sS.getMem a = s.getMem a) →
        let res := unrankHalfDigit w sp k rkk rs rk' fuel
        ∃ (n : Nat) (t : MachineState),
          Steps image s n n t ∧
          n ≤ 11 * (res.1 - d0) + 6 ∧
          t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
          t.getReg .x29 = BitVec.ofNat 64 res.1 ∧
          t.getReg .x15 = BitVec.ofNat 64 res.2.1 ∧
          t.getReg .x12 = BitVec.ofNat 64 res.2.2 ∧
          d0 ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ rs ∧
          res.2.1 ≤ 1 ∧ res.2.2 < halfDp w sp k res.2.1 (rs - res.1) ∧
          RegsPreserved [.x7, .x12, .x15, .x28, .x29, .x31] s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro rk' sS preN hstPre hpreN hpcS ha2S hrk' hregPre hmemPre
      have hd0_lt_rs : d0 < rs := by
        by_contra hnot
        have h1 := rankHalfDigitSum_eq_above w sp k rkk rs w (by omega)
        have h2 := rankHalfDigitSum_eq_above w sp k rkk rs (d0 + 1) (by omega)
        rw [hwf] at hrk'; omega
      have hstSk := symRun_reloc dwuhSymSkip dwuhIndepSkip hsubSkip sS hpcS trivial
      set sN := dwuhSymSkip.res.st.toState sS (dwuhSymSkip.res.pc.eval sS + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
      have hregSk : RegsPreserved [.x7, .x28, .x29] sS sN := SymState.regsPreserved dwuhPresSkip sS _
      have hmemSk : ∀ a, sN.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemSkip sS _ a).trans (hmemPre a)
      have hsN_pc : sN.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [sN, SymState.toState_pc, dwuhSymSkip.res, E.eval]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffd0#64
        rwa [show BitVec.ofNat 64 (4 * 21) + 0xffffffffffffffd0#64 = BitVec.ofNat 64 (4 * 9) by decide] at hrel
      have hsN_t4 : sN.getReg .x29 = BitVec.ofNat 64 (w - fuel) := by
        simp only [sN, SymState.toState_getReg, dwuhSymSkip.res, RegFile.get, E.eval, BinOp.eval,
          hregPre .x29 (by decide), ht4, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hwf]
      have hkV : k * (V + 1) ≤ 12 * 600 := Nat.mul_le_mul (by omega) (by omega)
      have hsN_t2 : sN.getReg .x7 = htDp0Base l + BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - (w - fuel)))) := by
        simp only [sN, SymState.toState_getReg, dwuhSymSkip.res, RegFile.get, E.eval, BinOp.eval,
          hregPre .x7 (by decide), ht2, hwf]
        exact bv_dp_sub8 (htDp0Base l) (k * (V + 1)) rs d0 hd0_lt_rs (by omega)
      have hsN_t3 : sN.getReg .x28 = htDp1Base l + BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - (w - fuel)))) := by
        simp only [sN, SymState.toState_getReg, dwuhSymSkip.res, RegFile.get, E.eval, BinOp.eval,
          hregPre .x28 (by decide), ht3, hwf]
        exact bv_dp_sub8 (htDp1Base l) (k * (V + 1)) rs d0 hd0_lt_rs (by omega)
      have hdpN : WotsDpTableAt sN := hdp.of_getMem_eq (fun a _ => hmemSk a)
      obtain ⟨nRec, t, hstRec, hnRec, htpc, htt4, hta5, hta2, hd1, hd2, hd3, hnk1, hrk1, hregRec, hmemRec⟩ :=
        ih rk' sN (by omega) hrk' hsN_pc
          ((hregSk .x10 (by decide)).trans ((hregPre .x10 (by decide)).trans ha0))
          ((hregSk .x12 (by decide)).trans ha2S)
          ((hregSk .x14 (by decide)).trans ((hregPre .x14 (by decide)).trans ha4))
          hsN_t4 hsN_t2 hsN_t3 hdpN
      refine ⟨preN + 4 + nRec, t,
        Steps.of_eq ((hstPre.trans hstSk).trans hstRec) (by simp only [dwuhSymSkip.res]) (by simp only [dwuhSymSkip.res]),
        by rw [hwf] at hd1 hnRec; omega,
        htpc, htt4, hta5, hta2, by rw [hwf] at hd1; omega, hd2, hd3, hnk1, hrk1,
        (hregPre.trans hregSk (by decide) (by decide)).trans hregRec (fun _ h => h) (fun _ h => h),
        fun a => (hmemRec a).trans (hmemSk a)⟩
    -- Helper for executing `dw_uh_cmp` (word 19) -> either `pick` (word 25) or `sub` + `skip`
    have do_cmp : ∀ (cnt nk : Nat) (sC : MachineState) (preN : Nat),
        Steps image s preN preN sC → preN ≤ 5 →
        sC.pc = base + BitVec.ofNat 64 (4 * 19) →
        sC.getReg .x15 = BitVec.ofNat 64 nk →
        sC.getReg .x31 = BitVec.ofNat 64 cnt →
        cnt < 2 ^ 63 → nk ≤ 1 →
        (d0 = sp → rkk = 1 ∧ nk = 0 ∧ cnt = halfDp w sp k 0 (rs - d0)) →
        (d0 ≠ sp → nk = rkk ∧ cnt = halfDp w sp k rkk (rs - d0)) →
        RegsPreserved [.x15, .x31] s sC →
        (∀ a, sC.getMem a = s.getMem a) →
        let res := if rk < cnt then (d0, nk, rk) else unrankHalfDigit w sp k rkk rs (rk - cnt) fuel
        ∃ (n : Nat) (t : MachineState),
          Steps image s n n t ∧
          n ≤ 11 * (res.1 - d0) + 6 ∧
          t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
          t.getReg .x29 = BitVec.ofNat 64 res.1 ∧
          t.getReg .x15 = BitVec.ofNat 64 res.2.1 ∧
          t.getReg .x12 = BitVec.ofNat 64 res.2.2 ∧
          d0 ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ rs ∧
          res.2.1 ≤ 1 ∧ res.2.2 < halfDp w sp k res.2.1 (rs - res.1) ∧
          RegsPreserved [.x7, .x12, .x15, .x28, .x29, .x31] s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro cnt nk sC preN hstPre hpreN hpcC ha5C ht6C hcnt_lt hnk1 hspC hnspC hregPre hmemPre
      have hstCmp := symRun_reloc dwuhSymCmp dwuhIndepCmp hsubCmp sC hpcC trivial
      set sM := dwuhSymCmp.res.st.toState sC (dwuhSymCmp.res.pc.eval sC + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
      have hregCmp : RegsPreserved [] sC sM := SymState.regsPreserved dwuhPresCmp sC _
      have hmemCmp : ∀ a, sM.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemCmp sC _ a).trans (hmemPre a)
      have hult : BitVec.ult (BitVec.ofNat 64 rk) (BitVec.ofNat 64 cnt) = decide (rk < cnt) := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt hrk_lt64, bv_ofNat_toNat_of_lt (by omega)]
      have hsC_a2 : sC.getReg .x12 = BitVec.ofNat 64 rk := (hregPre .x12 (by decide)).trans ha2
      by_cases hltC : rk < cnt
      · rw [if_pos hltC]; dsimp only
        have hsM_pc : sM.pc = base + BitVec.ofNat 64 (4 * 25) := by
          simp only [sM, SymState.toState_pc, dwuhSymCmp.res, E.eval, CmpOp.eval, hsC_a2, ht6C,
            hult, hltC, decide_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0x18#64
          rwa [show BitVec.ofNat 64 (4 * 19) + 0x18#64 = BitVec.ofNat 64 (4 * 25) by decide] at hrel
        have hrk_dp : rk < halfDp w sp k nk (rs - d0) := by
          by_cases hsp : d0 = sp
          · obtain ⟨_, hnk0, hcnt_eq⟩ := hspC hsp; rw [hnk0, ← hcnt_eq]; exact hltC
          · obtain ⟨hnk_eq, hcnt_eq⟩ := hnspC hsp; rw [hnk_eq, ← hcnt_eq]; exact hltC
        refine ⟨preN + 1, sM,
          Steps.of_eq (hstPre.trans hstCmp) (by simp only [dwuhSymCmp.res]) (by simp only [dwuhSymCmp.res]),
          by omega, hsM_pc,
          (hregCmp .x29 (by simp)).trans ((hregPre .x29 (by decide)).trans ht4),
          (hregCmp .x15 (by simp)).trans ha5C,
          (hregCmp .x12 (by simp)).trans hsC_a2,
          le_rfl, by omega, hd0_le_rs, hnk1, hrk_dp,
          hregPre.trans hregCmp (by decide) (by simp), hmemCmp⟩
      · rw [if_neg hltC]
        have hsM_pc : sM.pc = base + BitVec.ofNat 64 (4 * 20) := by
          simp only [sM, SymState.toState_pc, dwuhSymCmp.res, E.eval, CmpOp.eval, hsC_a2, ht6C,
            hult, hltC, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 19) + 4#64 = BitVec.ofNat 64 (4 * 20) by decide] at hrel
        have hstSub := symRun_reloc dwuhSymSub dwuhIndepSub hsubSub sM hsM_pc trivial
        set sSub := dwuhSymSub.res.st.toState sM (dwuhSymSub.res.pc.eval sM + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
        have hregSub : RegsPreserved [.x12] sM sSub := SymState.regsPreserved dwuhPresSub sM _
        have hmemSub : ∀ a, sSub.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemSub sM _ a).trans (hmemCmp a)
        have hsSub_pc : sSub.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [sSub, SymState.toState_pc, dwuhSymSub.res, E.eval]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 20) + 4#64 = BitVec.ofNat 64 (4 * 21) by decide] at hrel
        have hsSub_a2 : sSub.getReg .x12 = BitVec.ofNat 64 (rk - cnt) := by
          simp only [sSub, SymState.toState_getReg, dwuhSymSub.res, RegFile.get, E.eval, BinOp.eval,
            (hregCmp .x12 (by simp)).trans hsC_a2, (hregCmp .x31 (by simp)).trans ht6C]
          exact bv_sub_ofNat_eq (by omega) hrk_lt64
        have hrk'_lt : rk - cnt < rankHalfDigitSum w sp k rkk rs w - rankHalfDigitSum w sp k rkk rs (w - fuel) := by
          rw [hwf, hsum_step]
          by_cases hsp : d0 = sp
          · obtain ⟨hr1, _, hcnt_eq⟩ := hspC hsp; simp [hsp, hr1, ← hcnt_eq] at *; omega
          · obtain ⟨_, hcnt_eq⟩ := hnspC hsp; simp [hsp, ← hcnt_eq] at *; omega
        exact do_skip (rk - cnt) sSub (preN + 2)
          (Steps.of_eq ((hstPre.trans hstCmp).trans hstSub)
            (by simp only [dwuhSymCmp.res, dwuhSymSub.res])
            (by simp only [dwuhSymCmp.res, dwuhSymSub.res]))
          (by omega) hsSub_pc hsSub_a2 hrk'_lt
          ((hregPre.trans hregCmp (by decide) (by simp)).trans hregSub (fun _ h => h) (by decide))
          hmemSub
    -- Step 1: word 9 `bne t4, a4, dw_uh_not_sp`
    have hstD0 := symRun_reloc dwuhSymD0 dwuhIndepD0 hsubD0 s hpc trivial
    set s1 := dwuhSymD0.res.st.toState s (dwuhSymD0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
    have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved dwuhPresD0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwuhMemD0 s _
    have hstep_val : unrankHalfDigit w sp k rkk rs rk (fuel + 1) =
        if d0 = sp then
          if rkk = 0 then unrankHalfDigit w sp k rkk rs rk fuel
          else let cnt := halfDp w sp k 0 (rs - d0)
               if rk < cnt then (d0, 0, rk) else unrankHalfDigit w sp k rkk rs (rk - cnt) fuel
        else let cnt := halfDp w sp k rkk (rs - d0)
             if rk < cnt then (d0, rkk, rk) else unrankHalfDigit w sp k rkk rs (rk - cnt) fuel := by
      simp only [unrankHalfDigit, d0, hd0_le_rs, ↓reduceIte]
    dsimp only
    rw [hstep_val]
    by_cases hsp : d0 = sp
    · rw [if_pos hsp]
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [s1, SymState.toState_pc, dwuhSymD0.res, E.eval, CmpOp.eval, ht4, ha4, hsp,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 4#64
        rwa [show BitVec.ofNat 64 (4 * 9) + 4#64 = BitVec.ofNat 64 (4 * 10) by decide] at hrel
      -- word 10: `beq a0, zero, dw_uh_skip`
      have hstD1 := symRun_reloc dwuhSymD1 dwuhIndepD1 hsubD1 s1 hs1_pc trivial
      set s2 := dwuhSymD1.res.st.toState s1 (dwuhSymD1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
      have hreg2 : RegsPreserved [] s s2 := hreg1.trans (SymState.regsPreserved dwuhPresD1 s1 _) (by simp) (by simp)
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemD1 s1 _ a).trans (hmem1 a)
      by_cases hc0 : rkk = 0
      · rw [if_pos hc0]
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [s2, SymState.toState_pc, dwuhSymD1.res, E.eval, CmpOp.eval,
            (hreg1 .x10 (by simp)).trans ha0, hc0, show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 0x2c#64
          rwa [show BitVec.ofNat 64 (4 * 10) + 0x2c#64 = BitVec.ofNat 64 (4 * 21) by decide] at hrel
        have hrk'_lt : rk < rankHalfDigitSum w sp k rkk rs w - rankHalfDigitSum w sp k rkk rs (w - fuel) := by
          rw [hwf, hsum_step]; simp [hsp, hc0] at *; omega
        exact do_skip rk s2 2 (Steps.of_eq (hstD0.trans hstD1) (by simp only [dwuhSymD0.res, dwuhSymD1.res])
            (by simp only [dwuhSymD0.res, dwuhSymD1.res])) (by omega) hs2_pc
          ((hreg2 .x12 (by simp)).trans ha2) hrk'_lt (hreg2.mono (by simp)) hmem2
      · rw [if_neg hc0]
        have hr1 : rkk = 1 := by omega
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
          simp only [s2, SymState.toState_pc, dwuhSymD1.res, E.eval, CmpOp.eval,
            (hreg1 .x10 (by simp)).trans ha0, hr1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 10) + 4#64 = BitVec.ofNat 64 (4 * 11) by decide] at hrel
        have hoblD2 : dwuhSymD2.res.obligs s2 := by
          simp only [Result.obligs, dwuhSymD2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            (hreg2 .x7 (by simp)).trans ht2, BitVec.add_zero]
          exact hval_dp.1
        have hstD2 := symRun_reloc dwuhSymD2 dwuhIndepD2 hsubD2 s2 hs2_pc hoblD2
        set s3 := dwuhSymD2.res.st.toState s2 (dwuhSymD2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
        have hreg3 : RegsPreserved [.x15, .x31] s s3 :=
          hreg2.trans (SymState.regsPreserved dwuhPresD2 s2 _) (by simp) (fun _ h => h)
        have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemD2 s2 _ a).trans (hmem2 a)
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [s3, SymState.toState_pc, dwuhSymD2.res, E.eval]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0x20#64
          rwa [show BitVec.ofNat 64 (4 * 11) + 0x20#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
        have hs3_a5 : s3.getReg .x15 = BitVec.ofNat 64 0 := by
          simp only [s3, SymState.toState_getReg, dwuhSymD2.res, RegFile.get, E.eval]
        have hs3_t6 : s3.getReg .x31 = BitVec.ofNat 64 (halfDp w sp k 0 (rs - d0)) := by
          simp only [s3, SymState.toState_getReg, dwuhSymD2.res, RegFile.get, E.eval, Addr.eval,
            (hreg2 .x7 (by simp)).trans ht2, BitVec.add_zero, hmem2, hmem_dp0]
        exact do_cmp (halfDp w sp k 0 (rs - d0)) 0 s3 5
          (Steps.of_eq ((hstD0.trans hstD1).trans hstD2)
            (by simp only [dwuhSymD0.res, dwuhSymD1.res, dwuhSymD2.res])
            (by simp only [dwuhSymD0.res, dwuhSymD1.res, dwuhSymD2.res]))
          (by omega) hs3_pc hs3_a5 hs3_t6 hdp0_lt (by omega)
          (fun _ => ⟨hr1, rfl, rfl⟩) (fun hne => absurd hsp hne) hreg3 hmem3
    · rw [if_neg hsp]
      have hne_sp : (BitVec.ofNat 64 d0 != BitVec.ofNat 64 sp) = true := by
        rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hsp h1
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s1, SymState.toState_pc, dwuhSymD0.res, E.eval, CmpOp.eval, ht4, ha4, hne_sp, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 0x14#64
        rwa [show BitVec.ofNat 64 (4 * 9) + 0x14#64 = BitVec.ofNat 64 (4 * 14) by decide] at hrel
      -- words 14..15: `addi a5, a0, 0; beq a0, zero, dw_uh_ld0`
      have hstNsp := symRun_reloc dwuhSymNsp dwuhIndepNsp hsubNsp s1 hs1_pc trivial
      set s2 := dwuhSymNsp.res.st.toState s1 (dwuhSymNsp.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
      have hreg2 : RegsPreserved [.x15] s s2 :=
        hreg1.trans (SymState.regsPreserved dwuhPresNsp s1 _) (by simp) (fun _ h => h)
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemNsp s1 _ a).trans (hmem1 a)
      have hs2_a5 : s2.getReg .x15 = BitVec.ofNat 64 rkk := by
        simp only [s2, SymState.toState_getReg, dwuhSymNsp.res, RegFile.get, E.eval, BinOp.eval,
          (hreg1 .x10 (by simp)).trans ha0, BitVec.add_zero]
      by_cases hc0 : rkk = 0
      · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [s2, SymState.toState_pc, dwuhSymNsp.res, E.eval, CmpOp.eval,
            (hreg1 .x10 (by simp)).trans ha0, hc0, show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x10#64
          rwa [show BitVec.ofNat 64 (4 * 14) + 0x10#64 = BitVec.ofNat 64 (4 * 18) by decide] at hrel
        have hoblLd0 : dwuhSymLd0.res.obligs s2 := by
          simp only [Result.obligs, dwuhSymLd0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            (hreg2 .x7 (by decide)).trans ht2, BitVec.add_zero]
          exact hval_dp.1
        have hstLd0 := symRun_reloc dwuhSymLd0 dwuhIndepLd0 hsubLd0 s2 hs2_pc hoblLd0
        set s3 := dwuhSymLd0.res.st.toState s2 (dwuhSymLd0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
        have hreg3 : RegsPreserved [.x15, .x31] s s3 :=
          hreg2.trans (SymState.regsPreserved dwuhPresLd0 s2 _) (by decide) (by decide)
        have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemLd0 s2 _ a).trans (hmem2 a)
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [s3, SymState.toState_pc, dwuhSymLd0.res, E.eval]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 18) + 4#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
        have hs3_t6 : s3.getReg .x31 = BitVec.ofNat 64 (halfDp w sp k rkk (rs - d0)) := by
          simp only [s3, SymState.toState_getReg, dwuhSymLd0.res, RegFile.get, E.eval, Addr.eval,
            (hreg2 .x7 (by decide)).trans ht2, BitVec.add_zero, hmem2, hc0, hmem_dp0]
        exact do_cmp (halfDp w sp k rkk (rs - d0)) rkk s3 4
          (Steps.of_eq ((hstD0.trans hstNsp).trans hstLd0)
            (by simp only [dwuhSymD0.res, dwuhSymNsp.res, dwuhSymLd0.res])
            (by simp only [dwuhSymD0.res, dwuhSymNsp.res, dwuhSymLd0.res]))
          (by omega) hs3_pc ((SymState.regsPreserved dwuhPresLd0 s2 _ .x15 (by decide)).trans hs2_a5)
          hs3_t6 (by rw [hc0]; exact hdp0_lt) hrkk
          (fun heq => absurd heq hsp) (fun _ => ⟨rfl, rfl⟩) hreg3 hmem3
      · have hr1 : rkk = 1 := by omega
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [s2, SymState.toState_pc, dwuhSymNsp.res, E.eval, CmpOp.eval,
            (hreg1 .x10 (by simp)).trans ha0, hr1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 8#64
          rwa [show BitVec.ofNat 64 (4 * 14) + 8#64 = BitVec.ofNat 64 (4 * 16) by decide] at hrel
        have hoblLd1 : dwuhSymLd1.res.obligs s2 := by
          simp only [Result.obligs, dwuhSymLd1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            (hreg2 .x28 (by decide)).trans ht3, BitVec.add_zero]
          exact hval_dp.2
        have hstLd1 := symRun_reloc dwuhSymLd1 dwuhIndepLd1 hsubLd1 s2 hs2_pc hoblLd1
        set s3 := dwuhSymLd1.res.st.toState s2 (dwuhSymLd1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
        have hreg3 : RegsPreserved [.x15, .x31] s s3 :=
          hreg2.trans (SymState.regsPreserved dwuhPresLd1 s2 _) (by decide) (by decide)
        have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwuhMemLd1 s2 _ a).trans (hmem2 a)
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [s3, SymState.toState_pc, dwuhSymLd1.res, E.eval]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x0c#64
          rwa [show BitVec.ofNat 64 (4 * 16) + 0x0c#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
        have hs3_t6 : s3.getReg .x31 = BitVec.ofNat 64 (halfDp w sp k rkk (rs - d0)) := by
          simp only [s3, SymState.toState_getReg, dwuhSymLd1.res, RegFile.get, E.eval, Addr.eval,
            (hreg2 .x28 (by decide)).trans ht3, BitVec.add_zero, hmem2, hr1, hmem_dp1]
        exact do_cmp (halfDp w sp k rkk (rs - d0)) rkk s3 5
          (Steps.of_eq ((hstD0.trans hstNsp).trans hstLd1)
            (by simp only [dwuhSymD0.res, dwuhSymNsp.res, dwuhSymLd1.res])
            (by simp only [dwuhSymD0.res, dwuhSymNsp.res, dwuhSymLd1.res]))
          (by omega) hs3_pc ((SymState.regsPreserved dwuhPresLd1 s2 _ .x15 (by decide)).trans hs2_a5)
          hs3_t6 (by rw [hr1]; exact hdp1_lt) hrkk
          (fun heq => absurd heq hsp) (fun _ => ⟨rfl, rfl⟩) hreg3 hmem3

/-- Word 25 of `dw_unrank_half`: `sb t4, 0(a3)` storing digit `d` at `ADDR_DIGITS + off`. -/
private theorem dwuh_sb_step {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (d off : Nat) (s2 : MachineState)
    (hd : d < 80) (hoff : off < 24)
    (hpc : s2.pc = base + BitVec.ofNat 64 (4 * 25))
    (ha3 : s2.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off)
    (ht4 : s2.getReg .x29 = BitVec.ofNat 64 d) :
    ∃ s3 : MachineState,
      Steps image s2 1 1 s3 ∧
      s3.pc = base + BitVec.ofNat 64 (4 * 26) ∧
      (∀ r, s3.getReg r = s2.getReg r) ∧
      (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 off)).toNat = d ∧
      (∀ i < off, s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)) ∧
      MemEqOutside dwDigitsMem s2 s3 := by
  have hsb_code : dwUnrankHalfCode[25]? = some 0x01d68023#32 := rfl
  have hfetch_sb : fetch image s2 = some (.base (.SB .x13 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode 25 0x01d68023#32 hsb_code s2 hpc, decode_sb_x13_x29_0]
  have hvalid_sb : accessValid (s2.getReg .x13 + signExtend12 0#12) 1 = true := by
    rw [ha3, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
  have hstSb := Steps.of_sb hfetch_sb hvalid_sb
  set s3 := (s2.setByte (s2.getReg .x13 + signExtend12 0#12) ((s2.getReg .x29).truncate 8)).setPC (s2.pc + 4#64)
  refine ⟨s3, hstSb, ?_, fun r => by simp only [s3, MachineState.getReg_setPC]; rfl, ?_, ?_, ?_⟩
  · simp only [s3, pc_setPC, hpc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, bv_ofNat_add]
  · simp only [s3, getByte_setPC, ha3, ht4, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
      getByte_setByte_eq, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · intro i hi
    simp only [s3, getByte_setPC, ha3, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    rw [getByte_setByte_ne _ _ _ _ (by
      intro heq; have h1 := congrArg BitVec.toNat heq
      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; omega)]
  · intro a ha
    simp only [s3, MachineState.getMem_setPC, ha3, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact setByte_memEqOutside s2 (ADDR_DIGITS + BitVec.ofNat 64 off) _ (ranges := dwDigitsMem) (fun addr haddr heq => by
      have h1 := haddr (0x1300, 0x1318) (by simp [dwDigitsMem])
      rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)] at h1; omega) a ha

/-- Words 27..30 of `dw_unrank_half`: sets `a7 := a3 - ADDR_DIGITS = off`. -/
private theorem dwuh_s1_set_step {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (off : Nat) (s4a : MachineState) (hoff : off < 24)
    (hpc : s4a.pc = base + BitVec.ofNat 64 (4 * 27))
    (ha3 : s4a.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off) :
    ∃ s4 : MachineState,
      Steps image s4a 3 3 s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 30) ∧
      s4.getReg .x17 = BitVec.ofNat 64 off ∧
      RegsPreserved [.x17, .x30] s4a s4 ∧
      (∀ a, s4.getMem a = s4a.getMem a) := by
  have hsubS1Set : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) dwuhBlkS1Set := CodeAt.sub hcode 27 3 (by decide)
  have hstS1S := symRun_reloc dwuhSymS1Set dwuhIndepS1Set hsubS1Set s4a hpc trivial
  set s4 := dwuhSymS1Set.res.st.toState s4a (dwuhSymS1Set.res.pc.eval s4a + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [s4, SymState.toState_pc, dwuhSymS1Set.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0x0c#64
    rwa [show BitVec.ofNat 64 (4 * 27) + 0x0c#64 = BitVec.ofNat 64 (4 * 30) by decide] at hrel
  have hs4_a7 : s4.getReg .x17 = BitVec.ofNat 64 off := by
    simp only [s4, SymState.toState_getReg, dwuhSymS1Set.res, RegFile.get, E.eval, BinOp.eval, ha3, ADDR_DIGITS]
    generalize BitVec.ofNat 64 off = x
    bv_omega
  exact ⟨s4, Steps.of_eq hstS1S (by simp only [dwuhSymS1Set.res]) (by simp only [dwuhSymS1Set.res]),
    hs4_pc, hs4_a7, SymState.regsPreserved dwuhPresS1Set s4a _, SymState.memEq_of_nil dwuhMemS1Set s4a _⟩

/-- Words 26..30 of `dw_unrank_half`: update `a7 := off` iff `d = sp`. -/
private theorem dwuh_s1_step {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (d sp off initA7 : Nat) (s3 : MachineState)
    (hd : d < 80) (hsp_lt : sp < 80) (hoff : off < 24)
    (hpc : s3.pc = base + BitVec.ofNat 64 (4 * 26))
    (ht4 : s3.getReg .x29 = BitVec.ofNat 64 d)
    (ha4 : s3.getReg .x14 = BitVec.ofNat 64 sp)
    (ha3 : s3.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off)
    (ha7 : s3.getReg .x17 = BitVec.ofNat 64 initA7) :
    ∃ (nS1 : Nat) (s4 : MachineState),
      Steps image s3 nS1 nS1 s4 ∧ nS1 ≤ 4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 30) ∧
      s4.getReg .x17 = BitVec.ofNat 64 (if d = sp then off else initA7) ∧
      RegsPreserved [.x17, .x30] s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hsubS1Chk : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) dwuhBlkS1Chk := CodeAt.sub hcode 26 1 (by decide)
  have hstS1C := symRun_reloc dwuhSymS1Chk dwuhIndepS1Chk hsubS1Chk s3 hpc trivial
  set s4a := dwuhSymS1Chk.res.st.toState s3 (dwuhSymS1Chk.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hreg4a : RegsPreserved [] s3 s4a := SymState.regsPreserved dwuhPresS1Chk s3 _
  have hmem4a : ∀ a, s4a.getMem a = s3.getMem a := SymState.memEq_of_nil dwuhMemS1Chk s3 _
  by_cases hsp : d = sp
  · have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [s4a, SymState.toState_pc, dwuhSymS1Chk.res, E.eval, CmpOp.eval, ht4, ha4, hsp,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 4#64
      rwa [show BitVec.ofNat 64 (4 * 26) + 4#64 = BitVec.ofNat 64 (4 * 27) by decide] at hrel
    obtain ⟨s4, hstS1S, hs4_pc, hs4_a7, hreg4, hmem4⟩ :=
      dwuh_s1_set_step hcode off s4a hoff hs4a_pc ((hreg4a .x13 (by simp)).trans ha3)
    refine ⟨4, s4, Steps.of_eq (hstS1C.trans hstS1S) (by simp only [dwuhSymS1Chk.res])
        (by simp only [dwuhSymS1Chk.res]), le_rfl, hs4_pc, by rw [if_pos hsp]; exact hs4_a7,
      hreg4a.trans hreg4 (by simp) (fun _ h => h), fun a => (hmem4 a).trans (hmem4a a)⟩
  · have hne_sp : (BitVec.ofNat 64 d != BitVec.ofNat 64 sp) = true := by
      rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hsp h1
    have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 30) := by
      simp only [s4a, SymState.toState_pc, dwuhSymS1Chk.res, E.eval, CmpOp.eval, ht4, ha4, hne_sp, ↓reduceIte]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0x10#64
      rwa [show BitVec.ofNat 64 (4 * 26) + 0x10#64 = BitVec.ofNat 64 (4 * 30) by decide] at hrel
    refine ⟨1, s4a, Steps.of_eq hstS1C (by simp only [dwuhSymS1Chk.res]) (by simp only [dwuhSymS1Chk.res]),
      by omega, hs4a_pc, by rw [if_neg hsp]; exact (hreg4a .x17 (by simp)).trans ha7,
      hreg4a.mono (by simp), hmem4a⟩

/-- One iteration body of `dw_uh_pos` (`words 3..30`): runs `dwuhBlkPos`, `dwuh_digit_loop`,
    `dwuh_sb_step`, and `dwuh_s1_step`, stopping at word 30. -/
private theorem dwuh_pos_step {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (l : Nat) (hl : l < 4)
    (k rkk rs rk off initA7 : Nat) (s : MachineState)
    (hk : k < htL l / 2) (hrkk : rkk ≤ 1) (hrs : rs ≤ htV l)
    (hrk : rk < halfDp (htW l) (htW l - 2) (k + 1) rkk rs)
    (hoff : off + (k + 1) ≤ 24)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 3))
    (ht0 : s.getReg .x5  = BitVec.ofNat 64 k)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 rkk)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rs)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 rk)
    (ha3 : s.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htW l - 2))
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 initA7)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (htV l + 1))
    (hs10 : s.getReg .x26 = htDp0Base l)
    (hs11 : s.getReg .x27 = htDp1Base l)
    (hdp : WotsDpTableAt s) :
    let res := unrankHalfDigit (htW l) (htW l - 2) k rkk rs rk (htW l)
    ∃ (n c : Nat) (s4 : MachineState),
      Steps image s n c s4 ∧
      n ≤ 17 + 11 * res.1 ∧
      c ≤ 20 + 11 * res.1 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 30) ∧
      s4.getReg .x5  = BitVec.ofNat 64 k ∧
      s4.getReg .x11 = BitVec.ofNat 64 rs ∧
      s4.getReg .x12 = BitVec.ofNat 64 res.2.2 ∧
      s4.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off ∧
      s4.getReg .x14 = BitVec.ofNat 64 (htW l - 2) ∧
      s4.getReg .x15 = BitVec.ofNat 64 res.2.1 ∧
      s4.getReg .x17 = BitVec.ofNat 64 (if res.1 = htW l - 2 then off else initA7) ∧
      s4.getReg .x29 = BitVec.ofNat 64 res.1 ∧
      res.1 < htW l ∧ res.1 ≤ rs ∧ res.2.1 ≤ 1 ∧
      res.2.2 < halfDp (htW l) (htW l - 2) k res.2.1 (rs - res.1) ∧
      (s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 off)).toNat = res.1 ∧
      (∀ i < off, s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)) ∧
      RegsPreserved dwUnrankHalfClob s s4 ∧
      MemEqOutside dwDigitsMem s s4 := by
  set w := htW l
  set sp := w - 2
  set V := htV l
  have hw_lt : w < 80 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [w, htW]
  have hV_le : V ≤ 524 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [V, htV]
  have hsubPos : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) dwuhBlkPos := CodeAt.sub hcode 3 6 (by decide)
  -- 1. dwuhBlkPos (6 steps, 9 cycles)
  have hstPos := symRun_reloc dwuhSymPos dwuhIndepPos hsubPos s hpc trivial
  set s1 := dwuhSymPos.res.st.toState s (dwuhSymPos.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
  have hreg1 : RegsPreserved [.x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved dwuhPresPos s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwuhMemPos s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, dwuhSymPos.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 0x18#64
    rwa [show BitVec.ofNat 64 (4 * 3) + 0x18#64 = BitVec.ofNat 64 (4 * 9) by decide] at hrel
  have hs1_t4 : s1.getReg .x29 = BitVec.ofNat 64 (w - w) := by
    simp only [s1, SymState.toState_getReg, dwuhSymPos.res, RegFile.get, E.eval, Nat.sub_self]
  have hidxk : (((BitVec.ofNat 64 k * BitVec.ofNat 64 (V + 1)) + BitVec.ofNat 64 rs) <<< ((3#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - (w - w)))) := by
    rw [Nat.sub_self, Nat.sub_zero, ← BitVec.ofNat_mul, bv_ofNat_add]
    simpa [show (3#64 : Word).toNat % 64 = 3 from rfl, show 2 ^ 3 = 8 by decide, Nat.mul_comm] using
      bv_ofNat_shl (k * (V + 1) + rs) 3
  have hs1_t2 : s1.getReg .x7 = htDp0Base l + BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - (w - w)))) := by
    simp only [s1, SymState.toState_getReg, dwuhSymPos.res, RegFile.get, E.eval, BinOp.eval, ht0, hs9, ha1, hs10, hidxk]
  have hs1_t3 : s1.getReg .x28 = htDp1Base l + BitVec.ofNat 64 (8 * (k * (V + 1) + (rs - (w - w)))) := by
    simp only [s1, SymState.toState_getReg, dwuhSymPos.res, RegFile.get, E.eval, BinOp.eval, ht0, hs9, ha1, hs11, hidxk]
  -- 2. Inner digit loop
  have hrk_sum : rk < rankHalfDigitSum w sp k rkk rs w - rankHalfDigitSum w sp k rkk rs (w - w) := by
    rw [Nat.sub_self, show rankHalfDigitSum w sp k rkk rs 0 = 0 by simp [rankHalfDigitSum],
        Nat.sub_zero, ← halfDp_succ_eq_rankSum w sp k rkk rs hrkk]; exact hrk
  obtain ⟨nD, s2, hstD, hnD, hs2_pc, hs2_t4, hs2_a5, hs2_a2, _, hd_lt, hd_le, hnk1, hrk1, hregD, hmemD⟩ :=
    dwuh_digit_loop hcode l hl k rkk rs hk hrkk hrs w rk s1 le_rfl hrk_sum hs1_pc
      ((hreg1 .x10 (by decide)).trans ha0) ((hreg1 .x12 (by decide)).trans ha2)
      ((hreg1 .x14 (by decide)).trans ha4) hs1_t4 hs1_t2 hs1_t3 (hdp.of_getMem_eq fun a _ => hmem1 a)
  set res := unrankHalfDigit w sp k rkk rs rk w
  have hreg12 : RegsPreserved dwUnrankHalfClob s s2 := hreg1.trans hregD (by decide) (by decide)
  have hmem12 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem1 a)
  have hs2_a3 : s2.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off :=
    (hregD .x13 (by decide)).trans ((hreg1 .x13 (by decide)).trans ha3)
  -- 3. Word 25: `sb t4, 0(a3)`
  obtain ⟨s3, hstSb, hs3_pc, hreg23, hs3_byte_eq, hs3_byte_lt, hmem23⟩ :=
    dwuh_sb_step hcode res.1 off s2 (by omega) (by omega) hs2_pc hs2_a3 hs2_t4
  have hreg3 : RegsPreserved dwUnrankHalfClob s s3 := fun r hr => (hreg23 r).trans (hreg12 r hr)
  have hmem3_out : MemEqOutside dwDigitsMem s s3 := fun a ha => (hmem23 a ha).trans (hmem12 a)
  have hs3_a4 : s3.getReg .x14 = BitVec.ofNat 64 sp :=
    (hreg23 .x14).trans ((hregD .x14 (by decide)).trans ((hreg1 .x14 (by decide)).trans ha4))
  have hs3_a3 : s3.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off := (hreg23 .x13).trans hs2_a3
  have hs3_a7 : s3.getReg .x17 = BitVec.ofNat 64 initA7 :=
    (hreg23 .x17).trans ((hregD .x17 (by decide)).trans ((hreg1 .x17 (by decide)).trans ha7))
  have hs3_t4 : s3.getReg .x29 = BitVec.ofNat 64 res.1 := (hreg23 .x29).trans hs2_t4
  -- 4. Words 26..30: update `a7` iff `res.1 = sp`
  obtain ⟨nS1, s4, hstS1, hnS1, hs4_pc, hs4_a7, hreg4, hmem4⟩ :=
    dwuh_s1_step hcode res.1 sp off initA7 s3 (by omega) (by omega) (by omega) hs3_pc hs3_t4 hs3_a4 hs3_a3 hs3_a7
  have hnD' : nD ≤ 11 * res.1 + 6 := by simpa [w] using hnD
  refine ⟨6 + nD + 1 + nS1, 9 + nD + 1 + nS1, s4,
    Steps.of_eq (((hstPos.trans hstD).trans hstSb).trans hstS1)
      (by simp only [dwuhSymPos.res]) (by simp only [dwuhSymPos.res]),
    by omega, by omega, hs4_pc,
    (hreg4 .x5 (by decide)).trans ((hreg23 .x5).trans ((hregD .x5 (by decide)).trans ((hreg1 .x5 (by decide)).trans ht0))),
    (hreg4 .x11 (by decide)).trans ((hreg23 .x11).trans ((hregD .x11 (by decide)).trans ((hreg1 .x11 (by decide)).trans ha1))),
    (hreg4 .x12 (by decide)).trans ((hreg23 .x12).trans hs2_a2),
    (hreg4 .x13 (by decide)).trans hs3_a3,
    (hreg4 .x14 (by decide)).trans hs3_a4,
    (hreg4 .x15 (by decide)).trans ((hreg23 .x15).trans hs2_a5),
    hs4_a7,
    (hreg4 .x29 (by decide)).trans hs3_t4,
    hd_lt, hd_le, hnk1, hrk1,
    by have : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 off) = s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 off) := by
         unfold MachineState.getByte; rw [hmem4]
       rw [this, hs3_byte_eq],
    fun i hi => by
      have : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hmem4]
      rw [this, hs3_byte_lt i hi]; unfold MachineState.getByte; rw [hmem12],
    hreg3.trans hreg4 (fun _ h => h) (by decide),
    fun a ha => by rw [hmem4]; exact hmem3_out a ha⟩

/-- Outer position loop `dw_uh_pos` (`words 3..35` of `dw_unrank_half`):
    unranks `k + 1` digits into `ADDR_DIGITS[off .. off + k + 1)`. -/
private theorem dwuh_pos_loop {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (l : Nat) (hl : l < 4) :
    ∀ (k rkk rs rk off initA7 : Nat) (s : MachineState),
      k < htL l / 2 → rkk ≤ 1 → rs ≤ htV l →
      rk < halfDp (htW l) (htW l - 2) (k + 1) rkk rs →
      off + (k + 1) ≤ 24 → initA7 < 24 →
      s.pc = base + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5  = BitVec.ofNat 64 k →
      s.getReg .x10 = BitVec.ofNat 64 rkk →
      s.getReg .x11 = BitVec.ofNat 64 rs →
      s.getReg .x12 = BitVec.ofNat 64 rk →
      s.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off →
      s.getReg .x14 = BitVec.ofNat 64 (htW l - 2) →
      s.getReg .x17 = BitVec.ofNat 64 initA7 →
      s.getReg .x25 = BitVec.ofNat 64 (htV l + 1) →
      s.getReg .x26 = htDp0Base l →
      s.getReg .x27 = htDp1Base l →
      WotsDpTableAt s →
      let ds := unrankHalf (htW l) (htW l - 2) (k + 1) rkk rs rk
      ∃ (n c : Nat) (t : MachineState),
        Steps image s n c t ∧
        n ≤ 22 * (k + 1) + 11 * rs ∧
        c ≤ 25 * (k + 1) + 11 * rs ∧
        t.pc = base + BitVec.ofNat 64 (4 * 35) ∧
        t.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 (off + (k + 1)) ∧
        t.getReg .x17 = BitVec.ofNat 64 (lastHitList (htW l - 2) off initA7 ds) ∧
        (∀ j < k + 1, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = ds.getD j 0) ∧
        (∀ i < off, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)) ∧
        RegsPreserved dwUnrankHalfClob s t ∧
        MemEqOutside dwDigitsMem s t := by
  set w := htW l
  set sp := w - 2
  set V := htV l
  have hV_le : V ≤ 524 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [V, htV]
  have hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) dwuhBlkNext := CodeAt.sub hcode 30 5 (by decide)
  intro k
  induction k with
  | zero =>
    intro rkk rs rk off initA7 s hk hrkk hrs hrk hoff hinit hpc ht0 ha0 ha1 ha2 ha3 ha4 ha7 hs9 hs10 hs11 hdp
    obtain ⟨nB, cB, s4, hstB, hnB, hcB, hs4_pc, hs4_t0, _, _, hs4_a3, _, _, hs4_a7, _, _, hd_le, _, _, hs4_byte_eq, hs4_byte_lt, hregB, hmemB⟩ :=
      dwuh_pos_step hcode l hl 0 rkk rs rk off initA7 s hk hrkk hrs hrk hoff hpc ht0 ha0 ha1 ha2 ha3 ha4 ha7 hs9 hs10 hs11 hdp
    set res := unrankHalfDigit w sp 0 rkk rs rk w
    have hstNext := symRun_reloc dwuhSymNext dwuhIndepNext hsubNext s4 hs4_pc trivial
    set t := dwuhSymNext.res.st.toState s4 (dwuhSymNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
    have hreg5 : RegsPreserved [.x5, .x10, .x11, .x13] s4 t := SymState.regsPreserved dwuhPresNext s4 _
    have hmem5 : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil dwuhMemNext s4 _
    have ht_pc : t.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [t, SymState.toState_pc, dwuhSymNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_t0,
        show (BitVec.slt (0#64 + 0xffffffffffffffff#64) 0#64) = true by decide, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0x14#64
      rwa [show BitVec.ofNat 64 (4 * 30) + 0x14#64 = BitVec.ofNat 64 (4 * 35) by decide] at hrel
    have ht_a3 : t.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 (off + 1) := by
      simp only [t, SymState.toState_getReg, dwuhSymNext.res, RegFile.get, E.eval, BinOp.eval,
        hs4_a3, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, bv_ofNat_add]
    have hds_eq : unrankHalf w sp 1 rkk rs rk = [res.1] := rfl
    refine ⟨nB + 5, cB + 5, t,
      Steps.of_eq (hstB.trans hstNext) (by simp only [dwuhSymNext.res]) (by simp only [dwuhSymNext.res]),
      by omega, by omega, ht_pc, ht_a3,
      by rw [hds_eq]; simp only [lastHitList]; exact (hreg5 .x17 (by decide)).trans hs4_a7,
      fun j hj => by
        have hjeq : j = 0 := by omega
        subst hjeq; rw [hds_eq]; simp only [Nat.add_zero, List.getD_cons_zero]
        have : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 off) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 off) := by
          unfold MachineState.getByte; rw [hmem5]
        rw [this, hs4_byte_eq],
      fun i hi => by
        have : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          unfold MachineState.getByte; rw [hmem5]
        rw [this, hs4_byte_lt i hi],
      hregB.trans hreg5 (fun _ h => h) (by decide),
      fun a ha => by rw [hmem5]; exact hmemB a ha⟩
  | succ k ih =>
    intro rkk rs rk off initA7 s hk hrkk hrs hrk hoff hinit hpc ht0 ha0 ha1 ha2 ha3 ha4 ha7 hs9 hs10 hs11 hdp
    obtain ⟨nB, cB, s4, hstB, hnB, hcB, hs4_pc, hs4_t0, hs4_a1, hs4_a2, hs4_a3, hs4_a4, hs4_a5, hs4_a7, hs4_t4, _, hd_le, hnk1, hrk1, hs4_byte_eq, hs4_byte_lt, hregB, hmemB⟩ :=
      dwuh_pos_step hcode l hl (k + 1) rkk rs rk off initA7 s hk hrkk hrs hrk hoff hpc ht0 ha0 ha1 ha2 ha3 ha4 ha7 hs9 hs10 hs11 hdp
    set res := unrankHalfDigit w sp (k + 1) rkk rs rk w
    set nextA7 := if res.1 = sp then off else initA7
    have hstNext := symRun_reloc dwuhSymNext dwuhIndepNext hsubNext s4 hs4_pc trivial
    set s5 := dwuhSymNext.res.st.toState s4 (dwuhSymNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
    have hreg5 : RegsPreserved [.x5, .x10, .x11, .x13] s4 s5 := SymState.regsPreserved dwuhPresNext s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwuhMemNext s4 _
    have ht0_dec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
      have hk12 : k + 1 < 2 ^ 64 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htL] at hk <;> omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hk12,
          show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
          bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hslt_false : BitVec.slt (BitVec.ofNat 64 k) 0#64 = false := by
      have hk12 : k < 2 ^ 63 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htL] at hk <;> omega
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt hk12 (by decide)]; simp
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 3) := by
      simp only [s5, SymState.toState_pc, dwuhSymNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_t0,
        ht0_dec, hslt_false, Bool.not_false, ↓reduceIte]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0xffffffffffffff94#64
      rwa [show BitVec.ofNat 64 (4 * 30) + 0xffffffffffffff94#64 = BitVec.ofNat 64 (4 * 3) by decide] at hrel
    have hs5_t0 : s5.getReg .x5 = BitVec.ofNat 64 k := by
      simp only [s5, SymState.toState_getReg, dwuhSymNext.res, RegFile.get, E.eval, BinOp.eval, hs4_t0, ht0_dec]
    have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 res.2.1 := by
      simp only [s5, SymState.toState_getReg, dwuhSymNext.res, RegFile.get, E.eval, BinOp.eval, hs4_a5, BitVec.add_zero]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 (rs - res.1) := by
      simp only [s5, SymState.toState_getReg, dwuhSymNext.res, RegFile.get, E.eval, BinOp.eval, hs4_a1, hs4_t4]
      exact bv_sub_ofNat_eq hd_le (by omega)
    have hs5_a2 : s5.getReg .x12 = BitVec.ofNat 64 res.2.2 := (hreg5 .x12 (by decide)).trans hs4_a2
    have hs5_a3 : s5.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 (off + 1) := by
      simp only [s5, SymState.toState_getReg, dwuhSymNext.res, RegFile.get, E.eval, BinOp.eval,
        hs4_a3, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs5_a4 : s5.getReg .x14 = BitVec.ofNat 64 sp := (hreg5 .x14 (by decide)).trans hs4_a4
    have hreg_s5 : RegsPreserved dwUnrankHalfClob s s5 := hregB.trans hreg5 (fun _ h => h) (by decide)
    have hmem_s5_out : MemEqOutside dwDigitsMem s s5 := fun a ha => by rw [hmem5]; exact hmemB a ha
    have hdp_s5 : WotsDpTableAt s5 := hdp.of_memEqOutside hmem_s5_out (by intro r hr; simp [dwDigitsMem] at hr; rw [hr]; decide)
    obtain ⟨nRec, cRec, t, hstRec, hnRec, hcRec, ht_pc, ht_a3, ht_a7, ht_bytes, ht_prev, hregRec, hmemRec⟩ :=
      ih res.2.1 (rs - res.1) res.2.2 (off + 1) nextA7 s5
        (by omega) hnk1 (by omega) hrk1 (by omega) (by unfold nextA7; split_ifs <;> omega)
        hs5_pc hs5_t0 hs5_a0 hs5_a1 hs5_a2 hs5_a3
        hs5_a4 ((hreg5 .x17 (by decide)).trans hs4_a7)
        ((hreg_s5 .x25 (by decide)).trans hs9) ((hreg_s5 .x26 (by decide)).trans hs10)
        ((hreg_s5 .x27 (by decide)).trans hs11) hdp_s5
    have hds_eq : unrankHalf w sp (k + 2) rkk rs rk = res.1 :: unrankHalf w sp (k + 1) res.2.1 (rs - res.1) res.2.2 := rfl
    refine ⟨nB + 5 + nRec, cB + 5 + cRec, t,
      Steps.of_eq ((hstB.trans hstNext).trans hstRec)
        (by simp only [dwuhSymNext.res]) (by simp only [dwuhSymNext.res]),
      by omega, by omega, ht_pc, by rw [show off + (k + 1 + 1) = off + 1 + (k + 1) by omega]; exact ht_a3,
      by rw [hds_eq]; simp only [lastHitList]; exact ht_a7,
      fun j hj => by
        rw [hds_eq]
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [ht_prev off (by omega)]
          have : s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 off) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 off) := by
            unfold MachineState.getByte; rw [hmem5]
          rw [this, hs4_byte_eq]
        | succ j' =>
          simp only [List.getD_cons_succ, show off + (j' + 1) = off + 1 + j' by omega]
          exact ht_bytes j' (by omega),
      fun i hi => by
        rw [ht_prev i (by omega)]
        have : s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          unfold MachineState.getByte; rw [hmem5]
        rw [this, hs4_byte_lt i hi],
      hreg_s5.trans hregRec (fun _ h => h) (fun _ h => h),
      hmem_s5_out.trans hmemRec⟩

/-- Full verified relocatable RV64IM spec for `dw_unrank_half` (`36` insns, shared between `sign` and `verify`):
    unranks `h = htL l / 2` digits into `ADDR_DIGITS[off .. off + h)`, advances `a3` by `h`,
    updates `a7` to the last index in `[off, off + h)` whose digit equals `htW l - 2` (or `initA7`),
    preserves `ra, sp, s0..s11, a6` and all memory outside `ADDR_DIGITS[0..24)`. -/
theorem dwUnrankHalf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base dwUnrankHalfCode)
    (l : Nat) (hl : l < 4) (rkk rs rk off initA7 : Nat)
    (hrkk : rkk ≤ 1) (hrs : rs ≤ htV l)
    (hrk : rk < halfDp (htW l) (htW l - 2) (htL l / 2) rkk rs)
    (hoff : off + htL l / 2 ≤ 24) (hinit : initA7 < 24)
    (s : MachineState) (hpc : s.pc = base)
    (htab : HtParamsTableAt s) (hdp : WotsDpTableAt s)
    (hs0  : s.getReg .x8  = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hs8  : s.getReg .x24 = BitVec.ofNat 64 (htL l / 2))
    (hs9  : s.getReg .x25 = BitVec.ofNat 64 (htV l + 1))
    (hs10 : s.getReg .x26 = htDp0Base l)
    (hs11 : s.getReg .x27 = htDp1Base l)
    (ha0  : s.getReg .x10 = BitVec.ofNat 64 rkk)
    (ha1  : s.getReg .x11 = BitVec.ofNat 64 rs)
    (ha2  : s.getReg .x12 = BitVec.ofNat 64 rk)
    (ha3  : s.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 off)
    (ha7  : s.getReg .x17 = BitVec.ofNat 64 initA7) :
    let ds := unrankHalf (htW l) (htW l - 2) (htL l / 2) rkk rs rk
    ∃ (n c : Nat) (t : MachineState),
      Steps image s n c t ∧
      n ≤ 4 + 22 * (htL l / 2) + 11 * rs ∧
      c ≤ 4 + 25 * (htL l / 2) + 11 * rs ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = ADDR_DIGITS + BitVec.ofNat 64 (off + htL l / 2) ∧
      t.getReg .x17 = BitVec.ofNat 64 (lastHitList (htW l - 2) off initA7 ds) ∧
      (∀ j < htL l / 2, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = ds.getD j 0) ∧
      (∀ i < off, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)) ∧
      RegsPreserved dwUnrankHalfClob s t ∧
      MemEqOutside dwDigitsMem s t := by
  have hh_pos : 0 < htL l / 2 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htL]
  have hw_ge2 : 2 ≤ htW l := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htW]
  have hw_lt : htW l < 80 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htW]
  have hh_lt : htL l / 2 < 12 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htL]
  have hsubInit : CodeAt image base dwuhBlkInit := by simpa [dwuhBlkInit] using CodeAt.sub hcode 0 3 (by decide)
  have hret_code : dwUnrankHalfCode[35]? = some 0x00008067#32 := rfl
  have hval_w : accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 16#64) 8 = true := by
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
        bv_ofNat_add, bv_ofNat_add]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hmem_w : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 16#64) = BitVec.ofNat 64 (htW l) :=
    (htab l hl).2.2.1
  -- 1. Init (`0..3`, 3 steps/cycles)
  have hoblInit : dwuhSymInit.res.obligs s := by
    simp only [Result.obligs, dwuhSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs0]
    exact hval_w
  have hstInit := symRun_reloc dwuhSymInit dwuhIndepInit hsubInit s hpc hoblInit
  set s1 := dwuhSymInit.res.st.toState s (dwuhSymInit.res.pc.eval s + (base - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x14] s s1 := SymState.regsPreserved dwuhPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwuhMemInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [s1, SymState.toState_pc, dwuhSymInit.res, E.eval]
    exact bv_reloc_pc0 base 0x0c#64
  have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 (htL l / 2 - 1) := by
    simp only [s1, SymState.toState_getReg, dwuhSymInit.res, RegFile.get, E.eval, BinOp.eval, hs8]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
        bv_ofNat_toNat_of_lt (by omega)]; omega
  have hs1_a4 : s1.getReg .x14 = BitVec.ofNat 64 (htW l - 2) := by
    simp only [s1, SymState.toState_getReg, dwuhSymInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs0, hmem_w]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        show (0xfffffffffffffffe#64 : Word).toNat = 2 ^ 64 - 2 by decide,
        bv_ofNat_toNat_of_lt (by omega)]; omega
  -- 2. Outer loop on `htL l / 2 - 1`
  set hm1 := htL l / 2 - 1
  have hhm1 : hm1 + 1 = htL l / 2 := by omega
  obtain ⟨nL, cL, s2, hstL, hnL, hcL, hs2_pc, hs2_a3, hs2_a7, hs2_bytes, hs2_prev, hregL, hmemL⟩ :=
    dwuh_pos_loop hcode l hl hm1 rkk rs rk off initA7 s1
      (by omega) hrkk hrs (by rw [hhm1]; exact hrk) (by omega) hinit hs1_pc hs1_t0
      ((hreg1 .x10 (by decide)).trans ha0) ((hreg1 .x11 (by decide)).trans ha1)
      ((hreg1 .x12 (by decide)).trans ha2) ((hreg1 .x13 (by decide)).trans ha3) hs1_a4
      ((hreg1 .x17 (by decide)).trans ha7) ((hreg1 .x25 (by decide)).trans hs9)
      ((hreg1 .x26 (by decide)).trans hs10) ((hreg1 .x27 (by decide)).trans hs11)
      (hdp.of_getMem_eq fun a _ => hmem1 a)
  -- 3. `ret` (word 35)
  have hstRet := Steps.of_ret hcode 35 hret_code s2 hs2_pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hregAll : RegsPreserved dwUnrankHalfClob s s2 := hreg1.trans hregL (by decide) (fun _ h => h)
  refine ⟨3 + nL + 1, 3 + cL + 1, t,
    Steps.of_eq ((hstInit.trans hstL).trans hstRet) (by simp only [dwuhSymInit.res]) (by simp only [dwuhSymInit.res]),
    by omega, by omega,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    by rw [show t.getReg .x13 = s2.getReg .x13 from MachineState.getReg_setPC, ← hhm1]; exact hs2_a3,
    by rw [show t.getReg .x17 = s2.getReg .x17 from MachineState.getReg_setPC]; simpa [hhm1] using hs2_a7,
    fun j hj => by rw [getByte_setPC]; simpa [hhm1] using hs2_bytes j (by omega),
    fun i hi => by rw [getByte_setPC, hs2_prev i hi]; unfold MachineState.getByte; rw [hmem1],
    hregAll.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC, hmemL a ha, hmem1 a]⟩

/-! ============================================================================
    SECTION 3: `decode_wots` Shared Prefix (`40` insns: 136-bit div by `489 * P_l`)
    ============================================================================ -/

private def dwPrefixCode : List (BitVec 32) := decodeWotsVerifyCode.take 40

private theorem dwPrefixCode_eq_sign : dwPrefixCode = decodeWotsSignCode.take 40 := rfl

private def dwpBlk0 : List (BitVec 32) := (dwPrefixCode.drop 0).take 10
private def dwpBlk1 : List (BitVec 32) := (dwPrefixCode.drop 10).take 13
private def dwpBlk2 : List (BitVec 32) := (dwPrefixCode.drop 23).take 13
private def dwpBlk3 : List (BitVec 32) := (dwPrefixCode.drop 36).take 4

shrincs_block dwpSym0 := symRun {} dwpBlk0 0x1000#64 14
shrincs_block dwpSym1 := symRun {} dwpBlk1 0x1000#64 16
shrincs_block dwpSym2 := symRun {} dwpBlk2 0x1000#64 16
shrincs_block dwpSym3 := symRun {} dwpBlk3 0x1000#64 8

private theorem dwpIndep0 : allPcIndep dwpBlk0 = true := rfl
private theorem dwpIndep1 : allPcIndep dwpBlk1 = true := rfl
private theorem dwpIndep2 : allPcIndep dwpBlk2 = true := rfl
private theorem dwpIndep3 : allPcIndep dwpBlk3 = true := rfl

private theorem dwpPres0 : regFilePreserved [.x5, .x6, .x7, .x14, .x15, .x28] dwpSym0.res.st.regs = true := rfl
private theorem dwpPres1 : regFilePreserved [.x15, .x28, .x29, .x30, .x31] dwpSym1.res.st.regs = true := rfl
private theorem dwpPres2 : regFilePreserved [.x14, .x28, .x29, .x30, .x31] dwpSym2.res.st.regs = true := rfl
private theorem dwpPres3 : regFilePreserved [.x12, .x29, .x30] dwpSym3.res.st.regs = true := rfl

private theorem dwpMem0 : dwpSym0.res.st.mem = [] := rfl
private theorem dwpMem1 : dwpSym1.res.st.mem = [] := rfl
private theorem dwpMem2 : dwpSym2.res.st.mem = [] := rfl
private theorem dwpMem3 : dwpSym3.res.st.mem = [] := rfl

private theorem rv64_divu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

private theorem rv64_remu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

private theorem bv_or_shl32 (lo hi : Nat) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    (BitVec.ofNat 64 lo) ||| ((BitVec.ofNat 64 hi) <<< ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (lo + hi * 2 ^ 32) := by
  change (BitVec.ofNat 64 lo) ||| ((BitVec.ofNat 64 hi) <<< 32) = _
  exact bv_or_shift_eq_add hlo (by decide) (by omega)

private theorem bv_or_shl32_symm (hi lo : Nat) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    ((BitVec.ofNat 64 hi) <<< ((32#64 : Word).toNat % 64)) ||| (BitVec.ofNat 64 lo) =
      BitVec.ofNat 64 (lo + hi * 2 ^ 32) := by
  rw [BitVec.or_comm]; exact bv_or_shl32 lo hi hlo hhi

private theorem bv_hi32_ofNat (w : Nat) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w) >>> ((32#64 : Word).toNat % 64) = BitVec.ofNat 64 (w / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 w >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hw, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by omega)]

private theorem bv_lo32_ofNat (w : Nat) (hw : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w) <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64) =
      BitVec.ofNat 64 (w % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 w <<< 32) >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  have h1 : w * 2 ^ 32 % 2 ^ 64 = (w % 2 ^ 32) * 2 ^ 32 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right]
  rw [h1, Nat.mul_div_cancel _ (by positivity)]

/-- Base-`2^32` 2-limb division of `rem * 2^64 + w` by `D` (`rem < D < 2^32`, `w < 2^64`). -/
private theorem divmod_u64_by_u32_step (rem w D : Nat)
    (hrem : rem < D) (hD0 : 0 < D) (hD32 : D < 2 ^ 32) (hw : w < 2 ^ 64) :
    let hi := w / 2 ^ 32
    let lo := w % 2 ^ 32
    let t1 := hi + rem * 2 ^ 32
    let q1 := t1 / D
    let r1 := t1 % D
    let t2 := lo + r1 * 2 ^ 32
    let q2 := t2 / D
    let r2 := t2 % D
    q1 < 2 ^ 32 ∧ q2 < 2 ^ 32 ∧ t1 < 2 ^ 64 ∧ t2 < 2 ^ 64 ∧
    q2 + q1 * 2 ^ 32 = (rem * 2 ^ 64 + w) / D ∧
    r2 = (rem * 2 ^ 64 + w) % D ∧ r2 < D := by
  dsimp only
  set hi := w / 2 ^ 32
  set lo := w % 2 ^ 32
  set t1 := hi + rem * 2 ^ 32
  set q1 := t1 / D
  set r1 := t1 % D
  set t2 := lo + r1 * 2 ^ 32
  set q2 := t2 / D
  set r2 := t2 % D
  have hhi : hi < 2 ^ 32 := by omega
  have hlo : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hr1 : r1 < D := Nat.mod_lt _ hD0
  have hr2 : r2 < D := Nat.mod_lt _ hD0
  have hq1 : q1 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hD0).mpr (by
    have : rem + 1 ≤ D := hrem
    have hmul : (rem + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ this
    rw [Nat.mul_comm D (2 ^ 32)] at hmul; omega)
  have hq2 : q2 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hD0).mpr (by
    have : r1 + 1 ≤ D := hr1
    have hmul : (r1 + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ this
    rw [Nat.mul_comm D (2 ^ 32)] at hmul; omega)
  have ht1 : t1 < 2 ^ 64 := by
    have : rem * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by decide)
    omega
  have ht2 : t2 < 2 ^ 64 := by
    have : r1 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right (lt_trans hr1 hD32) (by decide)
    omega
  have hdecomp : rem * 2 ^ 64 + w = (q2 + q1 * 2 ^ 32) * D + r2 := by
    have hw_eq : w = hi * 2 ^ 32 + lo := by rw [Nat.mul_comm]; exact (Nat.div_add_mod w (2 ^ 32)).symm
    have h1 : t1 = q1 * D + r1 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t1 D).symm
    have h2 : t2 = q2 * D + r2 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t2 D).symm
    have hmul : t1 * 2 ^ 32 + lo = rem * 2 ^ 64 + w := by
      have : t1 * 2 ^ 32 + lo = (hi + rem * 2 ^ 32) * 2 ^ 32 + lo := rfl
      rw [this, hw_eq]; ring
    calc rem * 2 ^ 64 + w = t1 * 2 ^ 32 + lo := hmul.symm
      _ = (q1 * D + r1) * 2 ^ 32 + lo := by rw [h1]
      _ = q1 * 2 ^ 32 * D + (lo + r1 * 2 ^ 32) := by ring
      _ = q1 * 2 ^ 32 * D + (q2 * D + r2) := by rw [← h2]
      _ = (q2 + q1 * 2 ^ 32) * D + r2 := by ring
  refine ⟨hq1, hq2, ht1, ht2, ?_, ?_, hr2⟩
  · rw [hdecomp, Nat.add_comm ((q2 + q1 * 2 ^ 32) * D) r2, Nat.add_mul_div_right _ _ hD0, Nat.div_eq_of_lt hr2, Nat.zero_add]
  · rw [hdecomp, Nat.add_comm ((q2 + q1 * 2 ^ 32) * D) r2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]

private theorem extract136_decomp (ans : BitVec 256) :
    (ans.extractLsb' 0 136).toNat =
      (ans.extractLsb' 0 64).toNat + 2 ^ 64 * ((ans.extractLsb' 64 64).toNat + 2 ^ 64 * ((ans.extractLsb' 128 64).toNat % 256)) := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

/-- Shared `40`-insn prefix of `decode_wots` (identical in `signImage` and `verifyImage`):
    divides 136-bit `HOUT[0..17)` by `D = 489 * htCarryP l`, leaving:
    - `t0 = ADDR_HT_PARAMS + 128*l`
    - `(a5, a4) = (rank / 2^64, rank % 2^64)` where `rank = u / D`
    - `a2 = (u % D) / 489` (the carry payload)
    - `(t4, t5) = (N_HTX l / 2^64, N_HTX l % 2^64)`. -/
private theorem decodeWotsPrefix40_spec {image : Image} {base : Word}
    (hcode : CodeAt image base dwPrefixCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (htab : HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let u := (ans.extractLsb' 0 136).toNat
    let D := WOTS_HIT_K * htCarryP l
    let rank := u / D
    let pay := (u % D) / WOTS_HIT_K
    ∃ t : MachineState,
      Steps image s 40 67 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 40) ∧
      t.getReg .x5  = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      t.getReg .x14 = BitVec.ofNat 64 (rank % 2 ^ 64) ∧
      t.getReg .x15 = BitVec.ofNat 64 (rank / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 pay ∧
      t.getReg .x29 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
      t.getReg .x30 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) ∧
      rank < 2 ^ 128 ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x14, .x15, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base dwpBlk0 := by simpa [dwpBlk0] using CodeAt.sub hcode 0 10 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dwpBlk1 := CodeAt.sub hcode 10 13 (by decide)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) dwpBlk2 := CodeAt.sub hcode 23 13 (by decide)
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) dwpBlk3 := CodeAt.sub hcode 36 4 (by decide)
  set D := WOTS_HIT_K * htCarryP l
  have hD_bounds : 256 < D ∧ D < 2 ^ 32 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [D, WOTS_HIT_K, htCarryP]
  have hD0 : 0 < D := by omega
  have hD64 : D < 2 ^ 64 := by omega
  set w0 := (ans.extractLsb' 0 64).toNat
  set w1 := (ans.extractLsb' 64 64).toNat
  set b16 := (ans.extractLsb' 128 64).toNat % 256
  have hw0 : w0 < 2 ^ 64 := (ans.extractLsb' 0 64).isLt
  have hw1 : w1 < 2 ^ 64 := (ans.extractLsb' 64 64).isLt
  have hb16 : b16 < 256 := Nat.mod_lt _ (by decide)
  have ht0_eq : (BitVec.ofNat 64 l <<< ((7#64 : Word).toNat % 64)) + 0x2c00#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    rw [show (7#64 : Word).toNat % 64 = 7 from rfl, bv_ofNat_shl l 7,
        show 2 ^ 7 = 128 by decide, Nat.mul_comm l 128, BitVec.add_comm]; rfl
  have hhtp_valid : ∀ off, off < 128 → off % 8 = 0 →
      accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have ht0_48 : (BitVec.ofNat 64 l <<< ((7#64 : Word).toNat % 64)) + 11312#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 48#64 := by
    rw [← ht0_eq, BitVec.add_assoc]; rfl
  have htl := htab l hl
  have hmD : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 48#64) = BitVec.ofNat 64 D :=
    htl.2.2.2.2.2.2.1
  have hmNlo : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 32#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    rw [htl.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hmNhi : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) :=
    htl.2.2.2.2.2.1
  -- Block 0 (10 steps, 10 cycles)
  have hobl0 : dwpSym0.res.obligs s := by
    simp only [Result.obligs, dwpSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, ht0_48]
    exact hhtp_valid 48 (by decide) (by decide)
  have hst0 := symRun_reloc dwpSym0 dwpIndep0 hsub0 s hpc hobl0
  set s1 := dwpSym0.res.st.toState s (dwpSym0.res.pc.eval s + (base - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x28] s s1 := SymState.regsPreserved dwpPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwpMem0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, dwpSym0.res, E.eval]; exact bv_reloc_pc0 base 0x28#64
  have hs1_t0 : s1.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    simp only [s1, SymState.toState_getReg, dwpSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, ht0_eq]
  have hs1_t1 : s1.getReg .x6 = BitVec.ofNat 64 D := by
    simp only [s1, SymState.toState_getReg, dwpSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, ha0, ht0_48, hmD]
  have hs1_a4 : s1.getReg .x14 = BitVec.ofNat 64 w0 := by
    simp only [s1, SymState.toState_getReg, dwpSym0.res, RegFile.get, E.eval, Addr.eval, show (0x1200#64 : Word) = ADDR_HOUT from rfl, hm0]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hs1_a5 : s1.getReg .x15 = BitVec.ofNat 64 w1 := by
    simp only [s1, SymState.toState_getReg, dwpSym0.res, RegFile.get, E.eval, Addr.eval, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, hm8]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hs1_t3 : s1.getReg .x28 = BitVec.ofNat 64 b16 := by
    simp only [s1, SymState.toState_getReg, dwpSym0.res, RegFile.get, E.eval, Addr.eval, LoadKind.read]
    have hbyte : (s.getByte 0x1210#64).zeroExtend 64 = BitVec.ofNat 64 b16 := by
      unfold MachineState.getByte
      have hal : alignToDword 0x1210#64 = ADDR_HOUT + 16#64 := rfl
      have hbo : byteOffset 0x1210#64 = 0 := rfl
      rw [hal, hbo, hm16]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, extractByte, BitVec.truncate_eq_setWidth,
          BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp [b16, Nat.mod_eq_of_lt (by omega : b16 < 2 ^ 64)]
    exact hbyte
  -- Block 1 (13 steps, 25 cycles): divide `(b16 * 2^64 + w1)` by `D`
  have hstep1 := divmod_u64_by_u32_step b16 w1 D (by omega) hD0 hD_bounds.2 hw1
  obtain ⟨hq11, hq12, ht11, ht12, hq1_eq, hr1_eq, hr1_lt⟩ := hstep1
  have hst1 := symRun_reloc dwpSym1 dwpIndep1 hsub1 s1 hs1_pc trivial
  set s2 := dwpSym1.res.st.toState s1 (dwpSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hreg2 : RegsPreserved [.x15, .x28, .x29, .x30, .x31] s1 s2 := SymState.regsPreserved dwpPres1 s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwpMem1 s1 _ a).trans (hmem1 a)
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s2, SymState.toState_pc, dwpSym1.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 0x34#64
    rwa [show BitVec.ofNat 64 (4 * 10) + 0x34#64 = BitVec.ofNat 64 (4 * 23) by decide] at hrel
  have hs2_a5 : s2.getReg .x15 = BitVec.ofNat 64 ((b16 * 2 ^ 64 + w1) / D) := by
    simp only [s2, SymState.toState_getReg, dwpSym1.res, RegFile.get, E.eval, BinOp.eval, hs1_a5, hs1_t3, hs1_t1,
      bv_hi32_ofNat w1 hw1, bv_lo32_ofNat w1 hw1,
      bv_or_shl32 (w1 / 2 ^ 32) b16 (by omega) (by omega),
      rv64_divu_ofNat' _ D ht11 hD0 hD64, rv64_remu_ofNat' _ D ht11 hD0 hD64,
      bv_or_shl32 (w1 % 2 ^ 32) ((w1 / 2 ^ 32 + b16 * 2 ^ 32) % D) (Nat.mod_lt _ (by decide)) (lt_trans (Nat.mod_lt _ hD0) hD_bounds.2),
      rv64_divu_ofNat' _ D ht12 hD0 hD64,
      bv_or_shl32_symm _ _ hq12 hq11, hq1_eq]
  have hs2_t3 : s2.getReg .x28 = BitVec.ofNat 64 ((b16 * 2 ^ 64 + w1) % D) := by
    simp only [s2, SymState.toState_getReg, dwpSym1.res, RegFile.get, E.eval, BinOp.eval, hs1_a5, hs1_t3, hs1_t1,
      bv_hi32_ofNat w1 hw1, bv_lo32_ofNat w1 hw1,
      bv_or_shl32 (w1 / 2 ^ 32) b16 (by omega) (by omega),
      rv64_remu_ofNat' _ D ht11 hD0 hD64,
      bv_or_shl32 (w1 % 2 ^ 32) ((w1 / 2 ^ 32 + b16 * 2 ^ 32) % D) (Nat.mod_lt _ (by decide)) (lt_trans (Nat.mod_lt _ hD0) hD_bounds.2),
      rv64_remu_ofNat' _ D ht12 hD0 hD64, hr1_eq]
  -- Block 2 (13 steps, 25 cycles): divide `(r_mid * 2^64 + w0)` by `D`
  set rMid := (b16 * 2 ^ 64 + w1) % D
  set qHi := (b16 * 2 ^ 64 + w1) / D
  have hstep2 := divmod_u64_by_u32_step rMid w0 D (Nat.mod_lt _ hD0) hD0 hD_bounds.2 hw0
  obtain ⟨hq21, hq22, ht21, ht22, hq2_eq, hr2_eq, hr2_lt⟩ := hstep2
  have hst2 := symRun_reloc dwpSym2 dwpIndep2 hsub2 s2 hs2_pc trivial
  set s3 := dwpSym2.res.st.toState s2 (dwpSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hreg3 : RegsPreserved [.x14, .x28, .x29, .x30, .x31] s2 s3 := SymState.regsPreserved dwpPres2 s2 _
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwpMem2 s2 _ a).trans (hmem2 a)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s3, SymState.toState_pc, dwpSym2.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 23)) 0x34#64
    rwa [show BitVec.ofNat 64 (4 * 23) + 0x34#64 = BitVec.ofNat 64 (4 * 36) by decide] at hrel
  have hs2_a4 : s2.getReg .x14 = BitVec.ofNat 64 w0 := (hreg2 .x14 (by decide)).trans hs1_a4
  have hs2_t1 : s2.getReg .x6 = BitVec.ofNat 64 D := (hreg2 .x6 (by decide)).trans hs1_t1
  have hs3_a4 : s3.getReg .x14 = BitVec.ofNat 64 ((rMid * 2 ^ 64 + w0) / D) := by
    simp only [s3, SymState.toState_getReg, dwpSym2.res, RegFile.get, E.eval, BinOp.eval, hs2_a4, hs2_t3, hs2_t1,
      bv_hi32_ofNat w0 hw0, bv_lo32_ofNat w0 hw0,
      bv_or_shl32 (w0 / 2 ^ 32) rMid (by omega) (lt_trans (Nat.mod_lt _ hD0) hD_bounds.2),
      rv64_divu_ofNat' _ D ht21 hD0 hD64, rv64_remu_ofNat' _ D ht21 hD0 hD64,
      bv_or_shl32 (w0 % 2 ^ 32) ((w0 / 2 ^ 32 + rMid * 2 ^ 32) % D) (Nat.mod_lt _ (by decide)) (lt_trans (Nat.mod_lt _ hD0) hD_bounds.2),
      rv64_divu_ofNat' _ D ht22 hD0 hD64,
      bv_or_shl32_symm _ _ hq22 hq21, hq2_eq]
  have hs3_t3 : s3.getReg .x28 = BitVec.ofNat 64 ((rMid * 2 ^ 64 + w0) % D) := by
    simp only [s3, SymState.toState_getReg, dwpSym2.res, RegFile.get, E.eval, BinOp.eval, hs2_a4, hs2_t3, hs2_t1,
      bv_hi32_ofNat w0 hw0, bv_lo32_ofNat w0 hw0,
      bv_or_shl32 (w0 / 2 ^ 32) rMid (by omega) (lt_trans (Nat.mod_lt _ hD0) hD_bounds.2),
      rv64_remu_ofNat' _ D ht21 hD0 hD64,
      bv_or_shl32 (w0 % 2 ^ 32) ((w0 / 2 ^ 32 + rMid * 2 ^ 32) % D) (Nat.mod_lt _ (by decide)) (lt_trans (Nat.mod_lt _ hD0) hD_bounds.2),
      rv64_remu_ofNat' _ D ht22 hD0 hD64, hr2_eq]
  -- Combine the two 64-bit divisions into exact 136-bit `u / D` and `u % D`
  set u := (ans.extractLsb' 0 136).toNat
  set qLo := (rMid * 2 ^ 64 + w0) / D
  set rFin := (rMid * 2 ^ 64 + w0) % D
  have hqLo_lt : qLo < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hD0).mpr (by
    have : rMid + 1 ≤ D := Nat.mod_lt _ hD0
    have hmul : (rMid + 1) * 2 ^ 64 ≤ D * 2 ^ 64 := Nat.mul_le_mul_right _ this
    rw [Nat.mul_comm D (2 ^ 64)] at hmul; omega)
  have hqHi_lt : qHi < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hD0).mpr (by
    have : b16 + 1 ≤ D := by omega
    have hmul : (b16 + 1) * 2 ^ 64 ≤ D * 2 ^ 64 := Nat.mul_le_mul_right _ this
    rw [Nat.mul_comm D (2 ^ 64)] at hmul; omega)
  have hu_eq : u = (qLo + qHi * 2 ^ 64) * D + rFin := by
    have hu0 : u = w0 + 2 ^ 64 * (w1 + 2 ^ 64 * b16) := extract136_decomp ans
    have h1 : b16 * 2 ^ 64 + w1 = qHi * D + rMid := by rw [Nat.mul_comm qHi D]; exact (Nat.div_add_mod (b16 * 2 ^ 64 + w1) D).symm
    have h2 : rMid * 2 ^ 64 + w0 = qLo * D + rFin := by rw [Nat.mul_comm qLo D]; exact (Nat.div_add_mod (rMid * 2 ^ 64 + w0) D).symm
    calc u = (b16 * 2 ^ 64 + w1) * 2 ^ 64 + w0 := by rw [hu0]; ring
      _ = (qHi * D + rMid) * 2 ^ 64 + w0 := by rw [h1]
      _ = qHi * 2 ^ 64 * D + (rMid * 2 ^ 64 + w0) := by ring
      _ = qHi * 2 ^ 64 * D + (qLo * D + rFin) := by rw [h2]
      _ = (qLo + qHi * 2 ^ 64) * D + rFin := by ring
  have hrank_eq : u / D = qLo + qHi * 2 ^ 64 := by
    rw [hu_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hD0, Nat.div_eq_of_lt (Nat.mod_lt _ hD0), Nat.zero_add]
  have hrem_eq : u % D = rFin := by
    rw [hu_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hD0)]
  have hqLo_eq : (u / D) % 2 ^ 64 = qLo := by
    rw [hrank_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqLo_lt]
  have hqHi_eq : (u / D) / 2 ^ 64 = qHi := by
    rw [hrank_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hqLo_lt, Nat.zero_add]
  -- Block 3 (4 steps, 7 cycles): `pay = rFin / 489`, load `N_HTX_hi` and `N_HTX_lo`
  have hs3_t0 : s3.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) :=
    (hreg3 .x5 (by decide)).trans ((hreg2 .x5 (by decide)).trans hs1_t0)
  have hobl3 : dwpSym3.res.obligs s3 := by
    simp only [Result.obligs, dwpSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_t0]
    exact ⟨hhtp_valid 32 (by decide) (by decide), hhtp_valid 40 (by decide) (by decide)⟩
  have hst3 := symRun_reloc dwpSym3 dwpIndep3 hsub3 s3 hs3_pc hobl3
  set t := dwpSym3.res.st.toState s3 (dwpSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
  have hreg4 : RegsPreserved [.x12, .x29, .x30] s3 t := SymState.regsPreserved dwpPres3 s3 _
  have hmem4 : ∀ a, t.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwpMem3 s3 _ a).trans (hmem3 a)
  have ht_pc : t.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [t, SymState.toState_pc, dwpSym3.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0x10#64
    rwa [show BitVec.ofNat 64 (4 * 36) + 0x10#64 = BitVec.ofNat 64 (4 * 40) by decide] at hrel
  have hregAll : RegsPreserved [.x5, .x6, .x7, .x12, .x14, .x15, .x28, .x29, .x30, .x31] s t :=
    ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans hreg4
      (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3)
      (by simp only [dwpSym0.res, dwpSym1.res, dwpSym2.res, dwpSym3.res])
      (by simp only [dwpSym0.res, dwpSym1.res, dwpSym2.res, dwpSym3.res]),
    ht_pc, (hreg4 .x5 (by decide)).trans hs3_t0,
    by rw [hqLo_eq]; exact (hreg4 .x14 (by decide)).trans hs3_a4,
    by rw [hqHi_eq]; exact (hreg4 .x15 (by decide)).trans ((hreg3 .x15 (by decide)).trans hs2_a5),
    by simp only [t, SymState.toState_getReg, dwpSym3.res, RegFile.get, E.eval, BinOp.eval, hs3_t3]
       rw [hrem_eq, show (489#64 : Word) = BitVec.ofNat 64 WOTS_HIT_K from rfl]
       exact rv64_divu_ofNat' rFin WOTS_HIT_K (lt_trans (Nat.mod_lt _ hD0) hD64) (by decide) (by decide),
    by simp only [t, SymState.toState_getReg, dwpSym3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_t0, hmem3, hmNhi],
    by simp only [t, SymState.toState_getReg, dwpSym3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_t0, hmem3, hmNlo],
    by rw [hrank_eq]; have : (qHi + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ hqHi_lt; omega,
    hregAll, hmem4⟩

/-! ============================================================================
    SECTION 4: `decode_wots` Shared Body (`137` insns + adjacent `dw_unrank_half`)
    ============================================================================ -/

private def dwbCode : List (BitVec 32) := decodeWotsVerifyCode.drop 43

private theorem dwbCode_eq_sign : dwbCode = decodeWotsSignCode.drop 44 := rfl

private theorem dwbCode_len : dwbCode.length = 137 := rfl

private def dwbBlkSave1  : List (BitVec 32) := (dwbCode.drop 0).take 7
private def dwbBlkSave2  : List (BitVec 32) := (dwbCode.drop 7).take 7
private def dwbBlkInit   : List (BitVec 32) := (dwbCode.drop 14).take 8
private def dwbBlkBsChk  : List (BitVec 32) := (dwbCode.drop 22).take 1
private def dwbBlkBsMid  : List (BitVec 32) := (dwbCode.drop 23).take 8
private def dwbBlkBsNe   : List (BitVec 32) := (dwbCode.drop 31).take 1
private def dwbBlkBsLo   : List (BitVec 32) := (dwbCode.drop 32).take 1
private def dwbBlkBsLe   : List (BitVec 32) := (dwbCode.drop 33).take 2
private def dwbBlkBsGt   : List (BitVec 32) := (dwbCode.drop 35).take 2
private def dwbBlkSubSpl : List (BitVec 32) := (dwbCode.drop 37).take 10
private def dwbBlkDpA    : List (BitVec 32) := (dwbCode.drop 47).take 10
private def dwbBlkDpB    : List (BitVec 32) := (dwbCode.drop 57).take 9
private def dwbBlkC00Ne  : List (BitVec 32) := (dwbCode.drop 66).take 1
private def dwbBlkC00Lo  : List (BitVec 32) := (dwbCode.drop 67).take 1
private def dwbBlkTry01  : List (BitVec 32) := (dwbCode.drop 68).take 7
private def dwbBlkC01Ne  : List (BitVec 32) := (dwbCode.drop 75).take 1
private def dwbBlkC01Lo  : List (BitVec 32) := (dwbCode.drop 76).take 1
private def dwbBlkC10    : List (BitVec 32) := (dwbCode.drop 77).take 8
private def dwbBlkC00    : List (BitVec 32) := (dwbCode.drop 85).take 4
private def dwbBlkC01    : List (BitVec 32) := (dwbCode.drop 89).take 3
private def dwbBlkDivIni : List (BitVec 32) := (dwbCode.drop 92).take 3
private def dwbBlkDivA   : List (BitVec 32) := (dwbCode.drop 95).take 5
private def dwbBlkDivSub : List (BitVec 32) := (dwbCode.drop 100).take 2
private def dwbBlkDivEnd : List (BitVec 32) := (dwbCode.drop 102).take 2
private def dwbBlkCall1  : List (BitVec 32) := (dwbCode.drop 104).take 8
private def dwbBlkCall2  : List (BitVec 32) := (dwbCode.drop 113).take 3
private def dwbBlkEpi1   : List (BitVec 32) := (dwbCode.drop 117).take 9
private def dwbBlkEpi2   : List (BitVec 32) := (dwbCode.drop 126).take 8
private def dwbBlkFail   : List (BitVec 32) := (dwbCode.drop 135).take 1

shrincs_block dwbSymSave1  := symRun {} dwbBlkSave1  0x1000#64 10
shrincs_block dwbSymSave2  := symRun {} dwbBlkSave2  0x1000#64 10
shrincs_block dwbSymInit   := symRun {} dwbBlkInit   0x1000#64 12
shrincs_block dwbSymBsChk  := symRun {} dwbBlkBsChk  0x1000#64 4
shrincs_block dwbSymBsMid  := symRun {} dwbBlkBsMid  0x1000#64 12
shrincs_block dwbSymBsNe   := symRun {} dwbBlkBsNe   0x1000#64 4
shrincs_block dwbSymBsLo   := symRun {} dwbBlkBsLo   0x1000#64 4
shrincs_block dwbSymBsLe   := symRun {} dwbBlkBsLe   0x1000#64 4
shrincs_block dwbSymBsGt   := symRun {} dwbBlkBsGt   0x1000#64 4
shrincs_block dwbSymSubSpl := symRun {} dwbBlkSubSpl 0x1000#64 14
shrincs_block dwbSymDpA    := symRun {} dwbBlkDpA    0x1000#64 14
shrincs_block dwbSymDpB    := symRun {} dwbBlkDpB    0x1000#64 14
shrincs_block dwbSymC00Ne  := symRun {} dwbBlkC00Ne  0x1000#64 4
shrincs_block dwbSymC00Lo  := symRun {} dwbBlkC00Lo  0x1000#64 4
shrincs_block dwbSymTry01  := symRun {} dwbBlkTry01  0x1000#64 10
shrincs_block dwbSymC01Ne  := symRun {} dwbBlkC01Ne  0x1000#64 4
shrincs_block dwbSymC01Lo  := symRun {} dwbBlkC01Lo  0x1000#64 4
shrincs_block dwbSymC10    := symRun {} dwbBlkC10    0x1000#64 12
shrincs_block dwbSymC00    := symRun {} dwbBlkC00    0x1000#64 6
shrincs_block dwbSymC01    := symRun {} dwbBlkC01    0x1000#64 6
shrincs_block dwbSymDivIni := symRun {} dwbBlkDivIni 0x1000#64 6
shrincs_block dwbSymDivA   := symRun {} dwbBlkDivA   0x1000#64 8
shrincs_block dwbSymDivSub := symRun {} dwbBlkDivSub 0x1000#64 4
shrincs_block dwbSymDivEnd := symRun {} dwbBlkDivEnd 0x1000#64 4
shrincs_block dwbSymCall1  := symRun {} dwbBlkCall1  0x1000#64 12
shrincs_block dwbSymCall2  := symRun {} dwbBlkCall2  0x1000#64 6
shrincs_block dwbSymEpi1   := symRun {} dwbBlkEpi1   0x1000#64 12
shrincs_block dwbSymEpi2   := symRun {} dwbBlkEpi2   0x1000#64 12
shrincs_block dwbSymFail   := symRun {} dwbBlkFail   0x1000#64 4

private theorem dwbIndepSave1  : allPcIndep dwbBlkSave1  = true := rfl
private theorem dwbIndepSave2  : allPcIndep dwbBlkSave2  = true := rfl
private theorem dwbIndepInit   : allPcIndep dwbBlkInit   = true := rfl
private theorem dwbIndepBsChk  : allPcIndep dwbBlkBsChk  = true := rfl
private theorem dwbIndepBsMid  : allPcIndep dwbBlkBsMid  = true := rfl
private theorem dwbIndepBsNe   : allPcIndep dwbBlkBsNe   = true := rfl
private theorem dwbIndepBsLo   : allPcIndep dwbBlkBsLo   = true := rfl
private theorem dwbIndepBsLe   : allPcIndep dwbBlkBsLe   = true := rfl
private theorem dwbIndepBsGt   : allPcIndep dwbBlkBsGt   = true := rfl
private theorem dwbIndepSubSpl : allPcIndep dwbBlkSubSpl = true := rfl
private theorem dwbIndepDpA    : allPcIndep dwbBlkDpA    = true := rfl
private theorem dwbIndepDpB    : allPcIndep dwbBlkDpB    = true := rfl
private theorem dwbIndepC00Ne  : allPcIndep dwbBlkC00Ne  = true := rfl
private theorem dwbIndepC00Lo  : allPcIndep dwbBlkC00Lo  = true := rfl
private theorem dwbIndepTry01  : allPcIndep dwbBlkTry01  = true := rfl
private theorem dwbIndepC01Ne  : allPcIndep dwbBlkC01Ne  = true := rfl
private theorem dwbIndepC01Lo  : allPcIndep dwbBlkC01Lo  = true := rfl
private theorem dwbIndepC10    : allPcIndep dwbBlkC10    = true := rfl
private theorem dwbIndepC00    : allPcIndep dwbBlkC00    = true := rfl
private theorem dwbIndepC01    : allPcIndep dwbBlkC01    = true := rfl
private theorem dwbIndepDivIni : allPcIndep dwbBlkDivIni = true := rfl
private theorem dwbIndepDivA   : allPcIndep dwbBlkDivA   = true := rfl
private theorem dwbIndepDivSub : allPcIndep dwbBlkDivSub = true := rfl
private theorem dwbIndepDivEnd : allPcIndep dwbBlkDivEnd = true := rfl
private theorem dwbIndepCall1  : allPcIndep dwbBlkCall1  = true := rfl
private theorem dwbIndepCall2  : allPcIndep dwbBlkCall2  = true := rfl
private theorem dwbIndepEpi1   : allPcIndep dwbBlkEpi1   = true := rfl
private theorem dwbIndepEpi2   : allPcIndep dwbBlkEpi2   = true := rfl
private theorem dwbIndepFail   : allPcIndep dwbBlkFail   = true := rfl

private theorem dwbPresSave1  : regFilePreserved [.x2] dwbSymSave1.res.st.regs = true := rfl
private theorem dwbPresSave2  : regFilePreserved [] dwbSymSave2.res.st.regs = true := rfl
private theorem dwbPresInit   : regFilePreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21] dwbSymInit.res.st.regs = true := rfl
private theorem dwbPresBsChk  : regFilePreserved [] dwbSymBsChk.res.st.regs = true := rfl
private theorem dwbPresBsMid  : regFilePreserved [.x7, .x28, .x29, .x30] dwbSymBsMid.res.st.regs = true := rfl
private theorem dwbPresBsNe   : regFilePreserved [] dwbSymBsNe.res.st.regs = true := rfl
private theorem dwbPresBsLo   : regFilePreserved [] dwbSymBsLo.res.st.regs = true := rfl
private theorem dwbPresBsLe   : regFilePreserved [.x5] dwbSymBsLe.res.st.regs = true := rfl
private theorem dwbPresBsGt   : regFilePreserved [.x6] dwbSymBsGt.res.st.regs = true := rfl
private theorem dwbPresSubSpl : regFilePreserved [.x9, .x18, .x22, .x23, .x28, .x29, .x30, .x31] dwbSymSubSpl.res.st.regs = true := rfl
private theorem dwbPresDpA    : regFilePreserved [.x5, .x6, .x24, .x25, .x26, .x27] dwbSymDpA.res.st.regs = true := rfl
private theorem dwbPresDpB    : regFilePreserved [.x7, .x28, .x29, .x30] dwbSymDpB.res.st.regs = true := rfl
private theorem dwbPresC00Ne  : regFilePreserved [] dwbSymC00Ne.res.st.regs = true := rfl
private theorem dwbPresC00Lo  : regFilePreserved [] dwbSymC00Lo.res.st.regs = true := rfl
private theorem dwbPresTry01  : regFilePreserved [.x9, .x18, .x29, .x30, .x31] dwbSymTry01.res.st.regs = true := rfl
private theorem dwbPresC01Ne  : regFilePreserved [] dwbSymC01Ne.res.st.regs = true := rfl
private theorem dwbPresC01Lo  : regFilePreserved [] dwbSymC01Lo.res.st.regs = true := rfl
private theorem dwbPresC10    : regFilePreserved [.x9, .x10, .x13, .x16, .x18, .x31] dwbSymC10.res.st.regs = true := rfl
private theorem dwbPresC00    : regFilePreserved [.x10, .x13, .x16] dwbSymC00.res.st.regs = true := rfl
private theorem dwbPresC01    : regFilePreserved [.x10, .x13, .x16] dwbSymC01.res.st.regs = true := rfl
private theorem dwbPresDivIni : regFilePreserved [.x5, .x6, .x7] dwbSymDivIni.res.st.regs = true := rfl
private theorem dwbPresDivA   : regFilePreserved [.x5, .x6, .x28] dwbSymDivA.res.st.regs = true := rfl
private theorem dwbPresDivSub : regFilePreserved [.x5, .x6] dwbSymDivSub.res.st.regs = true := rfl
private theorem dwbPresDivEnd : regFilePreserved [.x7] dwbSymDivEnd.res.st.regs = true := rfl
private theorem dwbPresCall1  : regFilePreserved [.x9, .x11, .x12, .x13, .x17, .x18, .x21] dwbSymCall1.res.st.regs = true := rfl
private theorem dwbPresCall2  : regFilePreserved [.x10, .x11, .x12] dwbSymCall2.res.st.regs = true := rfl
private theorem dwbPresEpi1   : regFilePreserved [.x1, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20] dwbSymEpi1.res.st.regs = true := rfl
private theorem dwbPresEpi2   : regFilePreserved [.x2, .x21, .x22, .x23, .x24, .x25, .x26, .x27] dwbSymEpi2.res.st.regs = true := rfl
private theorem dwbPresFail   : regFilePreserved [.x10] dwbSymFail.res.st.regs = true := rfl

private theorem dwbMemInit   : dwbSymInit.res.st.mem = [] := rfl
private theorem dwbMemBsChk  : dwbSymBsChk.res.st.mem = [] := rfl
private theorem dwbMemBsMid  : dwbSymBsMid.res.st.mem = [] := rfl
private theorem dwbMemBsNe   : dwbSymBsNe.res.st.mem = [] := rfl
private theorem dwbMemBsLo   : dwbSymBsLo.res.st.mem = [] := rfl
private theorem dwbMemBsLe   : dwbSymBsLe.res.st.mem = [] := rfl
private theorem dwbMemBsGt   : dwbSymBsGt.res.st.mem = [] := rfl
private theorem dwbMemSubSpl : dwbSymSubSpl.res.st.mem = [] := rfl
private theorem dwbMemDpA    : dwbSymDpA.res.st.mem = [] := rfl
private theorem dwbMemDpB    : dwbSymDpB.res.st.mem = [] := rfl
private theorem dwbMemC00Ne  : dwbSymC00Ne.res.st.mem = [] := rfl
private theorem dwbMemC00Lo  : dwbSymC00Lo.res.st.mem = [] := rfl
private theorem dwbMemTry01  : dwbSymTry01.res.st.mem = [] := rfl
private theorem dwbMemC01Ne  : dwbSymC01Ne.res.st.mem = [] := rfl
private theorem dwbMemC01Lo  : dwbSymC01Lo.res.st.mem = [] := rfl
private theorem dwbMemC10    : dwbSymC10.res.st.mem = [] := rfl
private theorem dwbMemC00    : dwbSymC00.res.st.mem = [] := rfl
private theorem dwbMemC01    : dwbSymC01.res.st.mem = [] := rfl
private theorem dwbMemDivIni : dwbSymDivIni.res.st.mem = [] := rfl
private theorem dwbMemDivA   : dwbSymDivA.res.st.mem = [] := rfl
private theorem dwbMemDivSub : dwbSymDivSub.res.st.mem = [] := rfl
private theorem dwbMemDivEnd : dwbSymDivEnd.res.st.mem = [] := rfl
private theorem dwbMemCall1  : dwbSymCall1.res.st.mem = [] := rfl
private theorem dwbMemCall2  : dwbSymCall2.res.st.mem = [] := rfl
private theorem dwbMemEpi1   : dwbSymEpi1.res.st.mem = [] := rfl
private theorem dwbMemEpi2   : dwbSymEpi2.res.st.mem = [] := rfl
private theorem dwbMemFail   : dwbSymFail.res.st.mem = [] := rfl

private theorem rv64_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a * b) / 2 ^ 64) := by
  unfold rv64_mulhu
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hab : a * b < 2 ^ 128 := by
    calc a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by decide
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (lt_trans ha (by decide)), Nat.mod_eq_of_lt (lt_trans hb (by decide)),
      Nat.mod_eq_of_lt hab]

private theorem bv_sub128_lo (a b : Nat) (hba : b ≤ a) :
    BitVec.ofNat 64 (a % 2 ^ 64) - BitVec.ofNat 64 (b % 2 ^ 64) = BitVec.ofNat 64 ((a - b) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
  omega

private theorem bv_sub128_hi (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 128) :
    BitVec.ofNat 64 (a / 2 ^ 64) - BitVec.ofNat 64 (b / 2 ^ 64) -
      (if BitVec.ult (BitVec.ofNat 64 (a % 2 ^ 64)) (BitVec.ofNat 64 (b % 2 ^ 64)) then 1#64 else 0#64) =
      BitVec.ofNat 64 ((a - b) / 2 ^ 64) := by
  have hult : BitVec.ult (BitVec.ofNat 64 (a % 2 ^ 64)) (BitVec.ofNat 64 (b % 2 ^ 64)) =
      decide (a % 2 ^ 64 < b % 2 ^ 64) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
        bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
  rw [hult]
  apply BitVec.eq_of_toNat_eq
  have ha_eq : a = 2 ^ 64 * (a / 2 ^ 64) + a % 2 ^ 64 := (Nat.div_add_mod a (2 ^ 64)).symm
  have hb_eq : b = 2 ^ 64 * (b / 2 ^ 64) + b % 2 ^ 64 := (Nat.div_add_mod b (2 ^ 64)).symm
  split_ifs with hlt
  · have hlt' : a % 2 ^ 64 < b % 2 ^ 64 := of_decide_eq_true hlt
    rw [BitVec.toNat_sub, BitVec.toNat_sub,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  · have hge' : b % 2 ^ 64 ≤ a % 2 ^ 64 := by
      rw [decide_eq_true_eq] at hlt; omega
    rw [BitVec.toNat_sub, BitVec.toNat_sub,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega

private theorem accessValid_spl_dword (l : Nat) (hl : l < 4) (sL : Nat) (hsL : sL ≤ htV l + 1) :
    accessValid (htSplBase l + BitVec.ofNat 64 (16 * sL)) 8 = true ∧
    accessValid (htSplBase l + BitVec.ofNat 64 (16 * sL) + 8#64) 8 = true := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [htSplBase, htV, SPL_0_BASE, SPL_1_BASE,
      show 0 < 2 by decide, show 1 < 2 by decide, show ¬ (2 < 2) by decide, show ¬ (3 < 2) by decide,
      ↓reduceIte] at hsL ⊢ <;>
    constructor <;>
    exact accessValid_of_nat _ 8
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- Binary search loop `dw_bs_loop` (`words 22..37` of `dwbCode`):
    computes `findSplitGo (htL l / 2) (htW l) (htW l - 2) (htV l) rank fuel lo hi`. -/
private theorem dwb_bs_loop {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (l : Nat) (hl : l < 4) (rank : Nat) (hrank : rank < N_HTX l) :
    ∀ (fuel lo hi : Nat) (s : MachineState),
      lo ≤ hi → hi ≤ htV l → hi - lo < 2 ^ fuel →
      halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) lo ≤ rank →
      rank < halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) (hi + 1) →
      s.pc = bBase + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x5  = BitVec.ofNat 64 lo →
      s.getReg .x6  = BitVec.ofNat 64 hi →
      s.getReg .x9  = BitVec.ofNat 64 (rank % 2 ^ 64) →
      s.getReg .x18 = BitVec.ofNat 64 (rank / 2 ^ 64) →
      s.getReg .x21 = htSplBase l →
      WotsDpTableAt s →
      let sL := findSplitGo (htL l / 2) (htW l) (htW l - 2) (htV l) rank fuel lo hi
      ∃ (n : Nat) (t : MachineState),
        Steps image s n n t ∧
        n ≤ 13 * fuel + 1 ∧
        t.pc = bBase + BitVec.ofNat 64 (4 * 37) ∧
        t.getReg .x5 = BitVec.ofNat 64 sL ∧
        lo ≤ sL ∧ sL ≤ hi ∧
        halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) sL ≤ rank ∧
        rank < halfSplitPref (htL l / 2) (htW l) (htW l - 2) (htV l) (sL + 1) ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  set h := htL l / 2
  set w := htW l
  set sp := w - 2
  set V := htV l
  have hV_le : V ≤ 524 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [V, htV]
  have hV_lt : V < 600 := by omega
  have hN_lt : N_HTX l < 2 ^ 128 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [N_HTX, N_HTX_0, N_HTX_2, N_HTX_3]
  have hrank128 : rank < 2 ^ 128 := lt_trans hrank hN_lt
  have hsubChk : CodeAt image (bBase + BitVec.ofNat 64 (4 * 22)) dwbBlkBsChk := CodeAt.sub hcode 22 1 (by rw [dwbCode_len]; decide)
  have hsubMid : CodeAt image (bBase + BitVec.ofNat 64 (4 * 23)) dwbBlkBsMid := CodeAt.sub hcode 23 8 (by rw [dwbCode_len]; decide)
  have hsubNe  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 31)) dwbBlkBsNe  := CodeAt.sub hcode 31 1 (by rw [dwbCode_len]; decide)
  have hsubLo  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 32)) dwbBlkBsLo  := CodeAt.sub hcode 32 1 (by rw [dwbCode_len]; decide)
  have hsubLe  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 33)) dwbBlkBsLe  := CodeAt.sub hcode 33 2 (by rw [dwbCode_len]; decide)
  have hsubGt  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 35)) dwbBlkBsGt  := CodeAt.sub hcode 35 2 (by rw [dwbCode_len]; decide)
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi s hle hhiV hspan hlo hhi hpc ht0 ht1 hs1 hs2 hs5 hdp
    have heq : lo = hi := by omega
    subst heq
    have hstChk := symRun_reloc dwbSymBsChk dwbIndepBsChk hsubChk s hpc trivial
    set t := dwbSymBsChk.res.st.toState s (dwbSymBsChk.res.pc.eval s + (bBase + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
    have hreg := SymState.regsPreserved dwbPresBsChk s (dwbSymBsChk.res.pc.eval s + (bBase + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
    have ht_pc : t.pc = bBase + BitVec.ofNat 64 (4 * 37) := by
      simp only [t, SymState.toState_pc, dwbSymBsChk.res, E.eval, CmpOp.eval, ht0, ht1,
        BitVec.ult, Nat.lt_irrefl, decide_false, Bool.not_false, ↓reduceIte]
      have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 22)) 0x3c#64
      rwa [show BitVec.ofNat 64 (4 * 22) + 0x3c#64 = BitVec.ofNat 64 (4 * 37) by decide] at hrel
    refine ⟨1, t, Steps.of_eq hstChk (by simp only [dwbSymBsChk.res]) (by simp only [dwbSymBsChk.res]),
      by omega, ht_pc, (hreg .x5 (by simp)).trans ht0, le_rfl, le_rfl, hlo, hhi,
      hreg.mono (by simp), SymState.memEq_of_nil dwbMemBsChk s _⟩
  | succ fuel ih =>
    intro lo hi s hle hhiV hspan hlo hhi hpc ht0 ht1 hs1 hs2 hs5 hdp
    have hstChk := symRun_reloc dwbSymBsChk dwbIndepBsChk hsubChk s hpc trivial
    set s1 := dwbSymBsChk.res.st.toState s (dwbSymBsChk.res.pc.eval s + (bBase + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
    have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved dwbPresBsChk s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwbMemBsChk s _
    have hult_lh : BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 hi) = decide (lo < hi) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    dsimp only
    rw [findSplitGo]
    by_cases hlt : lo < hi
    · rw [if_pos hlt]
      have hs1_pc : s1.pc = bBase + BitVec.ofNat 64 (4 * 23) := by
        simp only [s1, SymState.toState_pc, dwbSymBsChk.res, E.eval, CmpOp.eval, ht0, ht1,
          hult_lh, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 22)) 4#64
        rwa [show BitVec.ofNat 64 (4 * 22) + 4#64 = BitVec.ofNat 64 (4 * 23) by decide] at hrel
      set mid := (lo + hi + 1) / 2
      have hmid_le : mid ≤ V := by omega
      have hmid_bv : ((BitVec.ofNat 64 lo + BitVec.ofNat 64 hi + 1#64) >>> ((1#64 : Word).toNat % 64)) =
          BitVec.ofNat 64 mid := by
        apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 64 lo + BitVec.ofNat 64 hi + 1#64) >>> 1).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
            bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      have hmid_shl4 : (BitVec.ofNat 64 mid <<< ((4#64 : Word).toNat % 64)) = BitVec.ofNat 64 (16 * mid) := by
        simpa [show (4#64 : Word).toNat % 64 = 4 from rfl, show 2 ^ 4 = 16 by decide, Nat.mul_comm] using bv_ofNat_shl mid 4
      have hval_spl := accessValid_spl_dword l hl mid (by omega)
      have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 lo := (hreg1 .x5 (by simp)).trans ht0
      have hs1_t1 : s1.getReg .x6 = BitVec.ofNat 64 hi := (hreg1 .x6 (by simp)).trans ht1
      have hs1_s1 : s1.getReg .x9 = BitVec.ofNat 64 (rank % 2 ^ 64) := (hreg1 .x9 (by simp)).trans hs1
      have hs1_s2 : s1.getReg .x18 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hreg1 .x18 (by simp)).trans hs2
      have hs1_s5 : s1.getReg .x21 = htSplBase l := (hreg1 .x21 (by simp)).trans hs5
      have hoblMid : dwbSymBsMid.res.obligs s1 := by
        simp only [Result.obligs, dwbSymBsMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs1_t0, hs1_t1, hs1_s5, hmid_bv, hmid_shl4, BitVec.add_zero]
        exact ⟨hval_spl.2, hval_spl.1⟩
      have hstMid := symRun_reloc dwbSymBsMid dwbIndepBsMid hsubMid s1 hs1_pc hoblMid
      set s2 := dwbSymBsMid.res.st.toState s1 (dwbSymBsMid.res.pc.eval s1 + (bBase + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
      have hreg2 : RegsPreserved [.x7, .x28, .x29, .x30] s s2 :=
        hreg1.trans (SymState.regsPreserved dwbPresBsMid s1 _) (by simp) (fun _ h => h)
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwbMemBsMid s1 _ a).trans (hmem1 a)
      set Pmid := halfSplitPref h w sp V mid
      have hPmid_lt : Pmid < 2 ^ 128 := lt_of_le_of_lt (halfSplitPref_le_N_HTX l mid (by omega)) hN_lt
      have hm_lo : s1.getMem (htSplBase l + BitVec.ofNat 64 (16 * mid)) = BitVec.ofNat 64 (Pmid % 2 ^ 64) := by
        rw [hmem1, WotsDpTableAt.getMem_spl_lo hdp l hl mid (by omega)]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_mod]
      have hm_hi : s1.getMem (htSplBase l + BitVec.ofNat 64 (16 * mid) + 8#64) = BitVec.ofNat 64 (Pmid / 2 ^ 64) := by
        rw [hmem1, WotsDpTableAt.getMem_spl_hi hdp l hl mid (by omega)]
      have hs2_t2 : s2.getReg .x7 = BitVec.ofNat 64 mid := by
        simp only [s2, SymState.toState_getReg, dwbSymBsMid.res, RegFile.get, E.eval, BinOp.eval, hs1_t0, hs1_t1, hmid_bv]
      have hs2_t4 : s2.getReg .x29 = BitVec.ofNat 64 (Pmid % 2 ^ 64) := by
        simp only [s2, SymState.toState_getReg, dwbSymBsMid.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hs1_t0, hs1_t1, hs1_s5, hmid_bv, hmid_shl4, BitVec.add_zero, hm_lo]
      have hs2_t5 : s2.getReg .x30 = BitVec.ofNat 64 (Pmid / 2 ^ 64) := by
        simp only [s2, SymState.toState_getReg, dwbSymBsMid.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hs1_t0, hs1_t1, hs1_s5, hmid_bv, hmid_shl4, hm_hi]
      -- Branch dispatch: reach word 33 (`dw_bs_le`) iff `Pmid ≤ rank`, else word 35 (`dw_bs_gt`)
      have hult_hi : BitVec.ult (BitVec.ofNat 64 (Pmid / 2 ^ 64)) (BitVec.ofNat 64 (rank / 2 ^ 64)) =
          decide (Pmid / 2 ^ 64 < rank / 2 ^ 64) := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      have hbranch : ∃ (nB : Nat) (sB : MachineState),
          Steps image s2 nB nB sB ∧ nB ≤ 2 ∧
          sB.pc = (if Pmid ≤ rank then bBase + BitVec.ofNat 64 (4 * 33) else bBase + BitVec.ofNat 64 (4 * 35)) ∧
          RegsPreserved [] s2 sB ∧ (∀ a, sB.getMem a = s2.getMem a) := by
        by_cases hhi_lt : Pmid / 2 ^ 64 < rank / 2 ^ 64
        · have hs2_pc : s2.pc = bBase + BitVec.ofNat 64 (4 * 33) := by
            simp only [s2, SymState.toState_pc, dwbSymBsMid.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              hs1_t0, hs1_t1, hs1_s2, hs1_s5, hmid_bv, hmid_shl4, hm_hi, hult_hi, hhi_lt, decide_true, ↓reduceIte]
            have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 23)) 0x28#64
            rwa [show BitVec.ofNat 64 (4 * 23) + 0x28#64 = BitVec.ofNat 64 (4 * 33) by decide] at hrel
          have hle_ok : Pmid ≤ rank := by omega
          exact ⟨0, s2, Steps.refl _, by omega, by rw [if_pos hle_ok]; exact hs2_pc, RegsPreserved.refl _ _, fun _ => rfl⟩
        · have hs2_pc : s2.pc = bBase + BitVec.ofNat 64 (4 * 31) := by
            simp only [s2, SymState.toState_pc, dwbSymBsMid.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              hs1_t0, hs1_t1, hs1_s2, hs1_s5, hmid_bv, hmid_shl4, hm_hi, hult_hi, hhi_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 23)) 0x20#64
            rwa [show BitVec.ofNat 64 (4 * 23) + 0x20#64 = BitVec.ofNat 64 (4 * 31) by decide] at hrel
          have hstNe := symRun_reloc dwbSymBsNe dwbIndepBsNe hsubNe s2 hs2_pc trivial
          set s3 := dwbSymBsNe.res.st.toState s2 (dwbSymBsNe.res.pc.eval s2 + (bBase + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
          have hreg3 : RegsPreserved [] s2 s3 := SymState.regsPreserved dwbPresBsNe s2 _
          have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dwbMemBsNe s2 _
          have hs2_s2 : s2.getReg .x18 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hreg2 .x18 (by decide)).trans hs2
          by_cases hhi_eq : Pmid / 2 ^ 64 = rank / 2 ^ 64
          · have hs3_pc : s3.pc = bBase + BitVec.ofNat 64 (4 * 32) := by
              simp only [s3, SymState.toState_pc, dwbSymBsNe.res, E.eval, CmpOp.eval, hs2_t5, hs2_s2,
                hhi_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 31)) 4#64
              rwa [show BitVec.ofNat 64 (4 * 31) + 4#64 = BitVec.ofNat 64 (4 * 32) by decide] at hrel
            have hstLo := symRun_reloc dwbSymBsLo dwbIndepBsLo hsubLo s3 hs3_pc trivial
            set s4 := dwbSymBsLo.res.st.toState s3 (dwbSymBsLo.res.pc.eval s3 + (bBase + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
            have hreg4 : RegsPreserved [] s2 s4 := hreg3.trans (SymState.regsPreserved dwbPresBsLo s3 _) (by simp) (by simp)
            have hmem4 : ∀ a, s4.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil dwbMemBsLo s3 _ a).trans (hmem3 a)
            have hs3_s1 : s3.getReg .x9 = BitVec.ofNat 64 (rank % 2 ^ 64) := (hreg3 .x9 (by simp)).trans ((hreg2 .x9 (by decide)).trans hs1)
            have hs3_t4 : s3.getReg .x29 = BitVec.ofNat 64 (Pmid % 2 ^ 64) := (hreg3 .x29 (by simp)).trans hs2_t4
            have hult_lo : BitVec.ult (BitVec.ofNat 64 (rank % 2 ^ 64)) (BitVec.ofNat 64 (Pmid % 2 ^ 64)) =
                decide (rank % 2 ^ 64 < Pmid % 2 ^ 64) := by
              rw [BitVec.ult, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
            by_cases hlo_lt : rank % 2 ^ 64 < Pmid % 2 ^ 64
            · have hs4_pc : s4.pc = bBase + BitVec.ofNat 64 (4 * 35) := by
                simp only [s4, SymState.toState_pc, dwbSymBsLo.res, E.eval, CmpOp.eval, hs3_s1, hs3_t4,
                  hult_lo, hlo_lt, decide_true, ↓reduceIte]
                have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 32)) 0x0c#64
                rwa [show BitVec.ofNat 64 (4 * 32) + 0x0c#64 = BitVec.ofNat 64 (4 * 35) by decide] at hrel
              refine ⟨2, s4, Steps.of_eq (hstNe.trans hstLo) (by simp only [dwbSymBsNe.res, dwbSymBsLo.res])
                  (by simp only [dwbSymBsNe.res, dwbSymBsLo.res]), le_rfl,
                by rw [if_neg (by omega)]; exact hs4_pc, hreg4, hmem4⟩
            · have hs4_pc : s4.pc = bBase + BitVec.ofNat 64 (4 * 33) := by
                simp only [s4, SymState.toState_pc, dwbSymBsLo.res, E.eval, CmpOp.eval, hs3_s1, hs3_t4,
                  hult_lo, hlo_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 32)) 4#64
                rwa [show BitVec.ofNat 64 (4 * 32) + 4#64 = BitVec.ofNat 64 (4 * 33) by decide] at hrel
              refine ⟨2, s4, Steps.of_eq (hstNe.trans hstLo) (by simp only [dwbSymBsNe.res, dwbSymBsLo.res])
                  (by simp only [dwbSymBsNe.res, dwbSymBsLo.res]), le_rfl,
                by rw [if_pos (by omega)]; exact hs4_pc, hreg4, hmem4⟩
          · have hne_hi : (BitVec.ofNat 64 (Pmid / 2 ^ 64) != BitVec.ofNat 64 (rank / 2 ^ 64)) = true := by
              rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
              rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hhi_eq h1
            have hs3_pc : s3.pc = bBase + BitVec.ofNat 64 (4 * 35) := by
              simp only [s3, SymState.toState_pc, dwbSymBsNe.res, E.eval, CmpOp.eval, hs2_t5, hs2_s2, hne_hi, ↓reduceIte]
              have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 31)) 0x10#64
              rwa [show BitVec.ofNat 64 (4 * 31) + 0x10#64 = BitVec.ofNat 64 (4 * 35) by decide] at hrel
            refine ⟨1, s3, Steps.of_eq hstNe (by simp only [dwbSymBsNe.res]) (by simp only [dwbSymBsNe.res]),
              by omega, by rw [if_neg (by omega)]; exact hs3_pc, hreg3, hmem3⟩
      obtain ⟨nB, sB, hstB, hnB, hsB_pc, hregB, hmemB⟩ := hbranch
      have hreg_sB : RegsPreserved [.x7, .x28, .x29, .x30] s sB := hreg2.trans hregB (fun _ h => h) (by simp)
      have hmem_sB : ∀ a, sB.getMem a = s.getMem a := fun a => (hmemB a).trans (hmem2 a)
      by_cases hmid_ok : Pmid ≤ rank
      · rw [if_pos hmid_ok]
        have hsB_pc' : sB.pc = bBase + BitVec.ofNat 64 (4 * 33) := by rw [hsB_pc, if_pos hmid_ok]
        have hstLe := symRun_reloc dwbSymBsLe dwbIndepBsLe hsubLe sB hsB_pc' trivial
        set sN := dwbSymBsLe.res.st.toState sB (dwbSymBsLe.res.pc.eval sB + (bBase + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
        have hregN : RegsPreserved [.x5] sB sN := SymState.regsPreserved dwbPresBsLe sB _
        have hmemN : ∀ a, sN.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwbMemBsLe sB _ a).trans (hmem_sB a)
        have hsN_pc : sN.pc = bBase + BitVec.ofNat 64 (4 * 22) := by
          simp only [sN, SymState.toState_pc, dwbSymBsLe.res, E.eval]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 33)) 0xffffffffffffffd4#64
          rwa [show BitVec.ofNat 64 (4 * 33) + 0xffffffffffffffd4#64 = BitVec.ofNat 64 (4 * 22) by decide] at hrel
        have hsN_t0 : sN.getReg .x5 = BitVec.ofNat 64 mid := by
          simp only [sN, SymState.toState_getReg, dwbSymBsLe.res, RegFile.get, E.eval, BinOp.eval,
            (hregB .x7 (by simp)).trans hs2_t2, BitVec.add_zero]
        obtain ⟨nRec, t, hstRec, hnRec, ht_pc, ht_t0, hs1', hs2', hp1, hp2, hregRec, hmemRec⟩ :=
          ih mid hi sN (by omega) hhiV (by rw [pow_succ] at hspan; omega) hmid_ok hhi hsN_pc hsN_t0
            ((hregN .x6 (by decide)).trans ((hreg_sB .x6 (by decide)).trans ht1))
            ((hregN .x9 (by decide)).trans ((hreg_sB .x9 (by decide)).trans hs1))
            ((hregN .x18 (by decide)).trans ((hreg_sB .x18 (by decide)).trans hs2))
            ((hregN .x21 (by decide)).trans ((hreg_sB .x21 (by decide)).trans hs5))
            (hdp.of_getMem_eq fun a _ => hmemN a)
        refine ⟨1 + 8 + nB + 2 + nRec, t,
          Steps.of_eq ((((hstChk.trans hstMid).trans hstB).trans hstLe).trans hstRec)
            (by simp only [dwbSymBsChk.res, dwbSymBsMid.res, dwbSymBsLe.res])
            (by simp only [dwbSymBsChk.res, dwbSymBsMid.res, dwbSymBsLe.res]),
          by omega, ht_pc, ht_t0, by omega, hs2', hp1, hp2,
          (hreg_sB.trans hregN (by decide) (by decide)).trans hregRec (fun _ h => h) (fun _ h => h),
          fun a => (hmemRec a).trans (hmemN a)⟩
      · rw [if_neg hmid_ok]
        have hsB_pc' : sB.pc = bBase + BitVec.ofNat 64 (4 * 35) := by rw [hsB_pc, if_neg hmid_ok]
        have hstGt := symRun_reloc dwbSymBsGt dwbIndepBsGt hsubGt sB hsB_pc' trivial
        set sN := dwbSymBsGt.res.st.toState sB (dwbSymBsGt.res.pc.eval sB + (bBase + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
        have hregN : RegsPreserved [.x6] sB sN := SymState.regsPreserved dwbPresBsGt sB _
        have hmemN : ∀ a, sN.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwbMemBsGt sB _ a).trans (hmem_sB a)
        have hsN_pc : sN.pc = bBase + BitVec.ofNat 64 (4 * 22) := by
          simp only [sN, SymState.toState_pc, dwbSymBsGt.res, E.eval]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 35)) 0xffffffffffffffcc#64
          rwa [show BitVec.ofNat 64 (4 * 35) + 0xffffffffffffffcc#64 = BitVec.ofNat 64 (4 * 22) by decide] at hrel
        have hsN_t1 : sN.getReg .x6 = BitVec.ofNat 64 (mid - 1) := by
          simp only [sN, SymState.toState_getReg, dwbSymBsGt.res, RegFile.get, E.eval, BinOp.eval,
            (hregB .x7 (by simp)).trans hs2_t2]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
              show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
              bv_ofNat_toNat_of_lt (by omega)]; omega
        obtain ⟨nRec, t, hstRec, hnRec, ht_pc, ht_t0, hs1', hs2', hp1, hp2, hregRec, hmemRec⟩ :=
          ih lo (mid - 1) sN (by omega) (by omega) (by rw [pow_succ] at hspan; omega) hlo
            (by rw [show mid - 1 + 1 = mid by omega]; omega) hsN_pc
            ((hregN .x5 (by decide)).trans ((hreg_sB .x5 (by decide)).trans ht0)) hsN_t1
            ((hregN .x9 (by decide)).trans ((hreg_sB .x9 (by decide)).trans hs1))
            ((hregN .x18 (by decide)).trans ((hreg_sB .x18 (by decide)).trans hs2))
            ((hregN .x21 (by decide)).trans ((hreg_sB .x21 (by decide)).trans hs5))
            (hdp.of_getMem_eq fun a _ => hmemN a)
        refine ⟨1 + 8 + nB + 2 + nRec, t,
          Steps.of_eq ((((hstChk.trans hstMid).trans hstB).trans hstGt).trans hstRec)
            (by simp only [dwbSymBsChk.res, dwbSymBsMid.res, dwbSymBsGt.res])
            (by simp only [dwbSymBsChk.res, dwbSymBsMid.res, dwbSymBsGt.res]),
          by omega, ht_pc, ht_t0, hs1', by omega, hp1, hp2,
          (hreg_sB.trans hregN (by decide) (by decide)).trans hregRec (fun _ h => h) (fun _ h => h),
          fun a => (hmemRec a).trans (hmemN a)⟩
    · rw [if_neg hlt]
      have heq : lo = hi := by omega
      have hs1_pc : s1.pc = bBase + BitVec.ofNat 64 (4 * 37) := by
        simp only [s1, SymState.toState_pc, dwbSymBsChk.res, E.eval, CmpOp.eval, ht0, ht1,
          hult_lh, hlt, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 22)) 0x3c#64
        rwa [show BitVec.ofNat 64 (4 * 22) + 0x3c#64 = BitVec.ofNat 64 (4 * 37) by decide] at hrel
      refine ⟨1, s1, Steps.of_eq hstChk (by simp only [dwbSymBsChk.res]) (by simp only [dwbSymBsChk.res]),
        by omega, hs1_pc, (hreg1 .x5 (by simp)).trans ht0, le_rfl, hle, hlo, by rw [heq]; exact hhi,
        hreg1.mono (by simp), hmem1⟩

/-- Restoring 64-bit division loop `dw_div_loop` (`words 95..104` of `dwbCode`):
    divides `N < 2^64 * nR` by `nR < 2^63` in `j` iterations (`j ≤ 64`). -/
private theorem dwb_div_loop {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (N nR : Nat) (hnR0 : 0 < nR) (hnR63 : nR < 2 ^ 63) (hN : N < 2 ^ 64 * nR) :
    ∀ (j : Nat) (s : MachineState),
      1 ≤ j → j ≤ 64 →
      s.pc = bBase + BitVec.ofNat 64 (4 * 95) →
      s.getReg .x5  = BitVec.ofNat 64 ((N / 2 ^ j) % nR) →
      s.getReg .x6  = BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + (N / 2 ^ j) / nR) →
      s.getReg .x7  = BitVec.ofNat 64 j →
      s.getReg .x13 = BitVec.ofNat 64 nR →
      ∃ (n : Nat) (t : MachineState),
        Steps image s n n t ∧
        n ≤ 9 * j ∧
        t.pc = bBase + BitVec.ofNat 64 (4 * 104) ∧
        t.getReg .x5 = BitVec.ofNat 64 (N % nR) ∧
        t.getReg .x6 = BitVec.ofNat 64 (N / nR) ∧
        RegsPreserved [.x5, .x6, .x7, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hsubA   : CodeAt image (bBase + BitVec.ofNat 64 (4 * 95))  dwbBlkDivA   := CodeAt.sub hcode 95 5 (by rw [dwbCode_len]; decide)
  have hsubSub : CodeAt image (bBase + BitVec.ofNat 64 (4 * 100)) dwbBlkDivSub := CodeAt.sub hcode 100 2 (by rw [dwbCode_len]; decide)
  have hsubEnd : CodeAt image (bBase + BitVec.ofNat 64 (4 * 102)) dwbBlkDivEnd := CodeAt.sub hcode 102 2 (by rw [dwbCode_len]; decide)
  intro j
  induction j with
  | zero => intro s h1; omega
  | succ j ih =>
    intro s _ hj64 hpc ht0 ht1 ht2 ha3
    set rem := (N / 2 ^ (j + 1)) % nR
    set q := (N / 2 ^ (j + 1)) / nR
    set lo := N % 2 ^ (j + 1)
    set bit := (N / 2 ^ j) % 2
    have hrem_lt : rem < nR := Nat.mod_lt _ hnR0
    have hq_lt : q < 2 ^ (64 - (j + 1)) := (Nat.div_lt_iff_lt_mul hnR0).mpr (by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (j + 1))]
      have : 2 ^ (64 - (j + 1)) * nR * 2 ^ (j + 1) = 2 ^ 64 * nR := by
        rw [Nat.mul_right_comm, ← pow_add, show 64 - (j + 1) + (j + 1) = 64 by omega]
      omega)
    have hlo_eq : lo = bit * 2 ^ j + N % 2 ^ j := by
      have h1 : N % (2 ^ j * 2) = (N / 2 ^ j % 2) * 2 ^ j + N % 2 ^ j := by
        have hdm := Nat.div_add_mod (N % (2 ^ j * 2)) (2 ^ j)
        rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.mul_comm] at hdm
        exact hdm.symm
      simpa only [lo, bit, pow_succ] using h1
    have hlo_mul : lo * 2 ^ (64 - (j + 1)) + q < 2 ^ 64 := by
      have h1 : lo < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
      have h2 : (lo + 1) * 2 ^ (64 - (j + 1)) ≤ 2 ^ (j + 1) * 2 ^ (64 - (j + 1)) := Nat.mul_le_mul_right _ h1
      rw [← pow_add, show j + 1 + (64 - (j + 1)) = 64 by omega] at h2
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hbit_lt : bit < 2 := Nat.mod_lt _ (by decide)
    have ht1_top : BitVec.ofNat 64 (lo * 2 ^ (64 - (j + 1)) + q) >>> ((63#64 : Word).toNat % 64) =
        BitVec.ofNat 64 bit := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 (lo * 2 ^ (64 - (j + 1)) + q) >>> 63).toNat = _
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hlo_mul, Nat.shiftRight_eq_div_pow,
          bv_ofNat_toNat_of_lt (by omega)]
      have hpow63 : 2 ^ j * 2 ^ (64 - (j + 1)) = 2 ^ 63 := by
        rw [← pow_add, show j + (64 - (j + 1)) = 63 by omega]
      have htail : (N % 2 ^ j) * 2 ^ (64 - (j + 1)) + q < 2 ^ 63 := by
        have h1 : N % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
        have h2 : (N % 2 ^ j + 1) * 2 ^ (64 - (j + 1)) ≤ 2 ^ j * 2 ^ (64 - (j + 1)) := Nat.mul_le_mul_right _ h1
        rw [hpow63, Nat.add_mul, Nat.one_mul] at h2; omega
      have hsplit : lo * 2 ^ (64 - (j + 1)) + q = ((N % 2 ^ j) * 2 ^ (64 - (j + 1)) + q) + bit * 2 ^ 63 := by
        rw [hlo_eq, Nat.add_mul, Nat.mul_assoc, hpow63]; ring
      rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt htail, Nat.zero_add]
    have ht1_shl : BitVec.ofNat 64 (lo * 2 ^ (64 - (j + 1)) + q) <<< ((1#64 : Word).toNat % 64) =
        BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q) := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 (lo * 2 ^ (64 - (j + 1)) + q) <<< 1).toNat = _
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hlo_mul, Nat.shiftLeft_eq, show 2 ^ 1 = 2 by rfl]
      have hpow : 2 ^ (64 - (j + 1)) * 2 = 2 ^ (64 - j) := by
        rw [← pow_succ, show 64 - (j + 1) + 1 = 64 - j by omega]
      have hpow64 : 2 ^ j * 2 ^ (64 - j) = 2 ^ 64 := by rw [← pow_add, show j + (64 - j) = 64 by omega]
      have hres_lt : (N % 2 ^ j) * 2 ^ (64 - j) + 2 * q < 2 ^ 64 := by
        have h1 : N % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
        have h2 : (N % 2 ^ j + 1) * 2 ^ (64 - j) ≤ 2 ^ j * 2 ^ (64 - j) := Nat.mul_le_mul_right _ h1
        rw [hpow64, Nat.add_mul, Nat.one_mul] at h2
        have : 2 * q < 2 ^ (64 - j) := by rw [← hpow]; omega
        omega
      have heq : (lo * 2 ^ (64 - (j + 1)) + q) * 2 = ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q) + bit * 2 ^ 64 := by
        calc (lo * 2 ^ (64 - (j + 1)) + q) * 2
            = bit * (2 ^ j * (2 ^ (64 - (j + 1)) * 2)) + (N % 2 ^ j) * (2 ^ (64 - (j + 1)) * 2) + 2 * q := by
              rw [hlo_eq]; ring
          _ = bit * (2 ^ j * 2 ^ (64 - j)) + (N % 2 ^ j) * 2 ^ (64 - j) + 2 * q := by rw [hpow]
          _ = ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q) + bit * 2 ^ 64 := by rw [hpow64]; ring
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hres_lt, bv_ofNat_toNat_of_lt hres_lt]
    set t0' := 2 * rem + bit
    have ht0'_lt : t0' < 2 * nR := by omega
    have ht0'_64 : t0' < 2 ^ 64 := by omega
    have ht0_new : ((BitVec.ofNat 64 rem <<< ((1#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 bit) =
        BitVec.ofNat 64 t0' := by
      rw [BitVec.or_comm, show (1#64 : Word).toNat % 64 = 1 from rfl]
      simpa [t0', Nat.mul_comm, Nat.add_comm] using bv_or_shift_eq_add (a := bit) (b := rem) (k := 1) hbit_lt (by decide) (by omega)
    have hstep_div : N / 2 ^ j = 2 * q * nR + t0' := by
      have h1 : N / 2 ^ j = 2 * (N / 2 ^ (j + 1)) + bit := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod (N / 2 ^ j) 2).symm
      have h2 : N / 2 ^ (j + 1) = q * nR + rem := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ nR).symm
      rw [h1, h2]; simp only [t0']; ring
    -- Block A (`95..100`, 5 steps)
    have hstA := symRun_reloc dwbSymDivA dwbIndepDivA hsubA s hpc trivial
    set s1 := dwbSymDivA.res.st.toState s (dwbSymDivA.res.pc.eval s + (bBase + BitVec.ofNat 64 (4 * 95) - 0x1000#64))
    have hreg1 : RegsPreserved [.x5, .x6, .x28] s s1 := SymState.regsPreserved dwbPresDivA s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwbMemDivA s _
    have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 t0' := by
      simp only [s1, SymState.toState_getReg, dwbSymDivA.res, RegFile.get, E.eval, BinOp.eval, ht0, ht1, ht1_top, ht0_new]
    have hs1_t1 : s1.getReg .x6 = BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q) := by
      simp only [s1, SymState.toState_getReg, dwbSymDivA.res, RegFile.get, E.eval, BinOp.eval, ht1, ht1_shl]
    have hult_rem : BitVec.ult (BitVec.ofNat 64 t0') (BitVec.ofNat 64 nR) = decide (t0' < nR) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt ht0'_64, bv_ofNat_toNat_of_lt (by omega)]
    -- Reach word 102 (`dw_div_ns`) with updated `(t0, t1)`
    have hmid : ∃ (nM : Nat) (s2 : MachineState),
        Steps image s1 nM nM s2 ∧ nM ≤ 2 ∧
        s2.pc = bBase + BitVec.ofNat 64 (4 * 102) ∧
        s2.getReg .x5 = BitVec.ofNat 64 ((N / 2 ^ j) % nR) ∧
        s2.getReg .x6 = BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + (N / 2 ^ j) / nR) ∧
        RegsPreserved [.x5, .x6] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
      by_cases hlt : t0' < nR
      · have hs1_pc : s1.pc = bBase + BitVec.ofNat 64 (4 * 102) := by
          simp only [s1, SymState.toState_pc, dwbSymDivA.res, E.eval, BinOp.eval, CmpOp.eval, ht0, ht1, ha3,
            ht1_top, ht0_new, hult_rem, hlt, decide_true, ↓reduceIte]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 95)) 0x1c#64
          rwa [show BitVec.ofNat 64 (4 * 95) + 0x1c#64 = BitVec.ofNat 64 (4 * 102) by decide] at hrel
        have hq' : (N / 2 ^ j) / nR = 2 * q := by
          rw [hstep_div, Nat.add_comm, Nat.add_mul_div_right _ _ hnR0, Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hr' : (N / 2 ^ j) % nR = t0' := by
          rw [hstep_div, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        exact ⟨0, s1, Steps.refl _, by omega, hs1_pc, by rw [hr']; exact hs1_t0, by rw [hq']; exact hs1_t1,
          RegsPreserved.refl _ _, fun _ => rfl⟩
      · have hs1_pc : s1.pc = bBase + BitVec.ofNat 64 (4 * 100) := by
          simp only [s1, SymState.toState_pc, dwbSymDivA.res, E.eval, BinOp.eval, CmpOp.eval, ht0, ht1, ha3,
            ht1_top, ht0_new, hult_rem, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 95)) 0x14#64
          rwa [show BitVec.ofNat 64 (4 * 95) + 0x14#64 = BitVec.ofNat 64 (4 * 100) by decide] at hrel
        have hstSub := symRun_reloc dwbSymDivSub dwbIndepDivSub hsubSub s1 hs1_pc trivial
        set s2 := dwbSymDivSub.res.st.toState s1 (dwbSymDivSub.res.pc.eval s1 + (bBase + BitVec.ofNat 64 (4 * 100) - 0x1000#64))
        have hs2_pc : s2.pc = bBase + BitVec.ofNat 64 (4 * 102) := by
          simp only [s2, SymState.toState_pc, dwbSymDivSub.res, E.eval]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 100)) 8#64
          rwa [show BitVec.ofNat 64 (4 * 100) + 8#64 = BitVec.ofNat 64 (4 * 102) by decide] at hrel
        have hstep_div' : N / 2 ^ j = (2 * q + 1) * nR + (t0' - nR) := by rw [hstep_div, Nat.add_mul, Nat.one_mul]; omega
        have hq' : (N / 2 ^ j) / nR = 2 * q + 1 := by
          rw [hstep_div', Nat.add_comm, Nat.add_mul_div_right _ _ hnR0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hr' : (N / 2 ^ j) % nR = t0' - nR := by
          rw [hstep_div', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hs2_t0 : s2.getReg .x5 = BitVec.ofNat 64 ((N / 2 ^ j) % nR) := by
          simp only [s2, SymState.toState_getReg, dwbSymDivSub.res, RegFile.get, E.eval, BinOp.eval,
            hs1_t0, (hreg1 .x13 (by decide)).trans ha3, hr']
          exact bv_sub_ofNat_eq (by omega) ht0'_64
        have hs2_t1 : s2.getReg .x6 = BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + (N / 2 ^ j) / nR) := by
          simp only [s2, SymState.toState_getReg, dwbSymDivSub.res, RegFile.get, E.eval, BinOp.eval, hs1_t1, hq']
          have heven : ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q) % 2 = 0 := by
            have h2dvd : 2 ∣ 2 ^ (64 - j) := dvd_pow_self 2 (by omega)
            obtain ⟨m, hm⟩ := h2dvd
            have h2e : (N % 2 ^ j) * 2 ^ (64 - j) + 2 * q = 2 * ((N % 2 ^ j) * m + q) := by rw [hm]; ring
            rw [h2e]; omega
          have hor : BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q) ||| 1#64 =
              BitVec.ofNat 64 ((N % 2 ^ j) * 2 ^ (64 - j) + 2 * q + 1) := by
            rw [BitVec.or_comm]
            set X := (N % 2 ^ j) * 2 ^ (64 - j) + 2 * q
            have hbound : X / 2 * 2 ^ 1 < 2 ^ 64 := by
              have hpow64 : 2 ^ j * 2 ^ (64 - j) = 2 ^ 64 := by rw [← pow_add, show j + (64 - j) = 64 by omega]
              have h1 : N % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
              have h2 : (N % 2 ^ j + 1) * 2 ^ (64 - j) ≤ 2 ^ j * 2 ^ (64 - j) := Nat.mul_le_mul_right _ h1
              rw [hpow64, Nat.add_mul, Nat.one_mul] at h2
              have : 2 * q < 2 ^ (64 - j) := by
                have hpw : 2 ^ (64 - (j + 1)) * 2 = 2 ^ (64 - j) := by rw [← pow_succ, show 64 - (j + 1) + 1 = 64 - j by omega]
                omega
              omega
            have hbv := bv_or_shift_eq_add (a := 1) (b := X / 2) (k := 1) (by decide) (by decide) hbound
            have hsh : BitVec.ofNat 64 (X / 2) <<< 1 = BitVec.ofNat 64 X := by
              rw [bv_ofNat_shl, show 2 ^ 1 = 2 by rfl]; congr 1; omega
            rw [hsh] at hbv
            have hsum : 1 + X / 2 * 2 ^ 1 = X + 1 := by omega
            rw [hsum] at hbv
            exact hbv
          simpa [Nat.add_assoc] using hor
        refine ⟨2, s2, Steps.of_eq hstSub (by simp only [dwbSymDivSub.res]) (by simp only [dwbSymDivSub.res]),
          le_rfl, hs2_pc, hs2_t0, hs2_t1, SymState.regsPreserved dwbPresDivSub s1 _,
          SymState.memEq_of_nil dwbMemDivSub s1 _⟩
    obtain ⟨nM, s2, hstM, hnM, hs2_pc, hs2_t0, hs2_t1, hregM, hmemM⟩ := hmid
    -- Block End (`102..104`, 2 steps): `t2 -= 1; bne t2, zero, dw_div_loop`
    have hstEnd := symRun_reloc dwbSymDivEnd dwbIndepDivEnd hsubEnd s2 hs2_pc trivial
    set s3 := dwbSymDivEnd.res.st.toState s2 (dwbSymDivEnd.res.pc.eval s2 + (bBase + BitVec.ofNat 64 (4 * 102) - 0x1000#64))
    have hregEnd : RegsPreserved [.x7] s2 s3 := SymState.regsPreserved dwbPresDivEnd s2 _
    have hmemEnd : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwbMemDivEnd s2 _ a).trans ((hmemM a).trans (hmem1 a))
    have hs2_t2 : s2.getReg .x7 = BitVec.ofNat 64 (j + 1) := (hregM .x7 (by decide)).trans ((hreg1 .x7 (by decide)).trans ht2)
    have ht2_dec : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp; omega
    have hreg_s3 : RegsPreserved [.x5, .x6, .x7, .x28] s s3 :=
      (hreg1.trans hregM (by decide) (by decide)).trans hregEnd (fun _ h => h) (by decide)
    cases j with
    | zero =>
      have hs3_pc : s3.pc = bBase + BitVec.ofNat 64 (4 * 104) := by
        simp only [s3, SymState.toState_pc, dwbSymDivEnd.res, E.eval, BinOp.eval, CmpOp.eval, hs2_t2,
          ht2_dec, show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 102)) 8#64
        rwa [show BitVec.ofNat 64 (4 * 102) + 8#64 = BitVec.ofNat 64 (4 * 104) by decide] at hrel
      refine ⟨5 + nM + 2, s3,
        Steps.of_eq ((hstA.trans hstM).trans hstEnd)
          (by simp only [dwbSymDivA.res, dwbSymDivEnd.res])
          (by simp only [dwbSymDivA.res, dwbSymDivEnd.res]),
        by omega, hs3_pc,
        by simpa using (hregEnd .x5 (by decide)).trans hs2_t0,
        by simpa [Nat.mod_one] using (hregEnd .x6 (by decide)).trans hs2_t1,
        hreg_s3, hmemEnd⟩
    | succ j' =>
      have hne0 : (BitVec.ofNat 64 (j' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
      have hs3_pc : s3.pc = bBase + BitVec.ofNat 64 (4 * 95) := by
        simp only [s3, SymState.toState_pc, dwbSymDivEnd.res, E.eval, BinOp.eval, CmpOp.eval, hs2_t2,
          ht2_dec, hne0, ↓reduceIte]
        have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 102)) 0xffffffffffffffe4#64
        rwa [show BitVec.ofNat 64 (4 * 102) + 0xffffffffffffffe4#64 = BitVec.ofNat 64 (4 * 95) by decide] at hrel
      have hs3_t2 : s3.getReg .x7 = BitVec.ofNat 64 (j' + 1) := by
        simp only [s3, SymState.toState_getReg, dwbSymDivEnd.res, RegFile.get, E.eval, BinOp.eval, hs2_t2, ht2_dec]
      obtain ⟨nRec, t, hstRec, hnRec, ht_pc, ht_t0, ht_t1, hregRec, hmemRec⟩ :=
        ih s3 (by omega) (by omega) hs3_pc
          ((hregEnd .x5 (by decide)).trans hs2_t0)
          ((hregEnd .x6 (by decide)).trans hs2_t1) hs3_t2
          ((hreg_s3 .x13 (by decide)).trans ha3)
      refine ⟨5 + nM + 2 + nRec, t,
        Steps.of_eq (((hstA.trans hstM).trans hstEnd).trans hstRec)
          (by simp only [dwbSymDivA.res, dwbSymDivEnd.res])
          (by simp only [dwbSymDivA.res, dwbSymDivEnd.res]),
        by omega, ht_pc, ht_t0, ht_t1,
        hreg_s3.trans hregRec (fun _ h => h) (fun _ h => h),
        fun a => (hmemRec a).trans (hmemEnd a)⟩

/-- Exact caller-saved register clobber set of `decode_wots` (all callee-saved regs `ra, sp, s0..s11` preserved!). -/
def decodeWotsClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Memory regions written by `decode_wots` on acceptance: `ADDR_DIGITS[0..24)` and the `112`-byte stack frame. -/
def dwMem (sp : Word) : List (Nat × Nat) :=
  [(0x1300, 0x1318), (sp.toNat - 112, sp.toNat)]

/-- Shared `dw_fail` tail (`words 135..137` of `dwbCode`, 2 steps/cycles, 0 writes). -/
private theorem dwb_fail_spec {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (s : MachineState) (hpc : s.pc = bBase + BitVec.ofNat 64 (4 * 135)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubFail : CodeAt image (bBase + BitVec.ofNat 64 (4 * 135)) dwbBlkFail :=
    CodeAt.sub hcode 135 1 (by rw [dwbCode_len]; decide)
  have hretFail : dwbCode[136]? = some 0x00008067#32 := rfl
  have hstFail := symRun_reloc dwbSymFail dwbIndepFail hsubFail s hpc trivial
  set s1 := dwbSymFail.res.st.toState s (dwbSymFail.res.pc.eval s + (bBase + BitVec.ofNat 64 (4 * 135) - 0x1000#64))
  have hreg1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved dwbPresFail s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwbMemFail s _
  have hs1_pc : s1.pc = bBase + BitVec.ofNat 64 (4 * 136) := by
    simp only [s1, SymState.toState_pc, dwbSymFail.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 135)) 4#64
    rwa [show BitVec.ofNat 64 (4 * 135) + 4#64 = BitVec.ofNat 64 (4 * 136) by decide] at hrel
  have hstRet := Steps.of_ret hcode 136 hretFail s1 hs1_pc
  set t := s1.setPC (s1.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hreg1 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s1, dwbSymFail.res, RegFile.get, E.eval],
    hreg1.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem1]⟩

private theorem bv_pc_add_jal (b : Word) (k : Nat) (off : BitVec 21) (m : Nat)
    (h : BitVec.ofNat 64 (4 * k) + signExtend21 off = BitVec.ofNat 64 (4 * m)) :
    b + BitVec.ofNat 64 (4 * k) + signExtend21 off = b + BitVec.ofNat 64 (4 * m) := by
  rw [BitVec.add_assoc, h]

private theorem bv_pc_add4 (b : Word) (k : Nat) :
    b + BitVec.ofNat 64 (4 * k) + 4#64 = b + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; apply congrArg (b + ·)
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]

private theorem bv_even_and_not1 (b : Word) (h4 : b.toNat % 4 = 0) (k : Nat) :
    (b + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = b + BitVec.ofNat 64 (4 * k) := by
  have heven : (b + BitVec.ofNat 64 (4 * k)).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true,
      Bool.true_and, Bool.not_true, Bool.and_false]
    symm
    rw [BitVec.getLsbD, Nat.testBit_zero, heven]; rfl
  | succ i' =>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true,
      Bool.true_and, Nat.succ_ne_zero, decide_false, Bool.and_false, Bool.not_false, Bool.and_true]

private theorem decode_jal_ra_112 : decodeInstruction 0x064000ef#32 = some (.base (.JAL .x1 0x64#21)) := rfl
private theorem decode_jal_ra_116 : decodeInstruction 0x054000ef#32 = some (.base (.JAL .x1 0x54#21)) := rfl

private theorem sp_sub112_add (sp : Word) (hlo : 0x3000 + 112 ≤ sp.toNat) (hhi : sp.toNat ≤ DATA_LO)
    (off : Nat) (hoff : off ≤ 96) :
    (sp + 0xffffffffffffff90#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 112 + off := by
  have h1 : (sp + 0xffffffffffffff90#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_add, show (0xffffffffffffff90#64 : Word).toNat = 2 ^ 64 - 112 by decide]
    unfold DATA_LO at hhi; omega
  rw [BitVec.toNat_add, h1, bv_ofNat_toNat_of_lt (by omega)]
  unfold DATA_LO at hhi; omega

private theorem sp_sub112_valid (sp : Word) (hal : sp.toNat % 8 = 0)
    (hlo : 0x3000 + 112 ≤ sp.toNat) (hhi : sp.toNat ≤ DATA_LO) (off : Nat) (hoff : off ≤ 96) (ho8 : off % 8 = 0) :
    accessValid (sp + 0xffffffffffffff90#64 + BitVec.ofNat 64 off) 8 = true := by
  apply accessValid_of_nat _ 8
  · rw [sp_sub112_add sp hlo hhi off hoff]; unfold DATA_LO at hhi; simp [MEMORY_BYTES]; omega
  · rw [sp_sub112_add sp hlo hhi off hoff]; omega

private theorem sp_sub112_valid_fold (sp : Word) (hal : sp.toNat % 8 = 0)
    (hlo : 0x3000 + 112 ≤ sp.toNat) (hhi : sp.toNat ≤ DATA_LO)
    (off : Nat) (hoff : off ≤ 96) (ho8 : off % 8 = 0) (k : Word)
    (hk : k = 0xffffffffffffff90#64 + BitVec.ofNat 64 off) :
    accessValid (sp + k) 8 = true := by
  rw [hk, ← BitVec.add_assoc]
  exact sp_sub112_valid sp hal hlo hhi off hoff ho8

private theorem sp_sub112_add_112 (sp : Word) : sp + 0xffffffffffffff90#64 + 112#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffff90#64 : Word) + 112#64 = 0#64 by decide, BitVec.add_zero]

private theorem sp_ne_of_off {sp : Word} {a b : Nat} (hlo : 0x3000 + 112 ≤ sp.toNat) (hhi : sp.toNat ≤ DATA_LO)
    (ha : a ≤ 96) (hb : b ≤ 96) (hne : a ≠ b) :
    sp + 0xffffffffffffff90#64 + BitVec.ofNat 64 a ≠ sp + 0xffffffffffffff90#64 + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [sp_sub112_add sp hlo hhi a ha, sp_sub112_add sp hlo hhi b hb] at h1
  omega

private theorem unrankWotsCarry_eq_branch (l rank : Nat) :
    let h := htL l / 2
    let w := htW l
    let spw := w - 2
    let V := htV l
    let sL := findSplit h w spw V rank
    let sR := V - sL
    let sub := rank - halfSplitPref h w spw V sL
    let d0L := halfDp w spw h 0 sL
    let d0R := halfDp w spw h 0 sR
    let d1R := halfDp w spw h 1 sR
    let c00 := d0L * d0R
    let c01 := d0L * d1R
    let kL := if sub < c00 then 0 else if sub < c00 + c01 then 0 else 1
    let kR := if sub < c00 then 0 else if sub < c00 + c01 then 1 else 0
    let nR := if sub < c00 then d0R else if sub < c00 + c01 then d1R else d0R
    let sub' := if sub < c00 then sub else if sub < c00 + c01 then sub - c00 else sub - c00 - c01
    unrankWotsCarry l rank =
      listToWotsDigits (unrankHalf w spw h kL sL (sub' / nR) ++ unrankHalf w spw h kR sR (sub' % nR)) := by
  unfold unrankWotsCarry
  dsimp only
  split_ifs <;> rfl

private theorem dwb_save1_spec {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (s : MachineState) (hpc : s.pc = bBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 + 112 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ DATA_LO) :
    let sp0 := s.getReg .x2
    let sp1 := sp0 + 0xffffffffffffff90#64
    ∃ sS1 : MachineState,
      Steps image s 7 7 sS1 ∧
      sS1.pc = bBase + BitVec.ofNat 64 (4 * 7) ∧
      sS1.getReg .x2 = sp1 ∧
      RegsPreserved [.x2] s sS1 ∧
      MemEqOutside (dwMem sp0) s sS1 ∧
      sS1.getMem sp1 = s.getReg .x1 ∧
      sS1.getMem (sp1 + 8#64)  = s.getReg .x8 ∧
      sS1.getMem (sp1 + 16#64) = s.getReg .x9 ∧
      sS1.getMem (sp1 + 24#64) = s.getReg .x18 ∧
      sS1.getMem (sp1 + 32#64) = s.getReg .x19 ∧
      sS1.getMem (sp1 + 40#64) = s.getReg .x20 := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffff90#64
  have hsubSave1 : CodeAt image bBase dwbBlkSave1 := by simpa [dwbBlkSave1] using CodeAt.sub hcode 0 7 (by rw [dwbCode_len]; decide)
  have hoblS1 : dwbSymSave1.res.obligs s := by
    simp only [Result.obligs, dwbSymSave1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sp_sub112_valid_fold sp0 hsp_al hsp_lo hsp_hi 40 (by decide) (by decide) _ rfl
    · exact sp_sub112_valid_fold sp0 hsp_al hsp_lo hsp_hi 32 (by decide) (by decide) _ rfl
    · exact sp_sub112_valid_fold sp0 hsp_al hsp_lo hsp_hi 24 (by decide) (by decide) _ rfl
    · exact sp_sub112_valid_fold sp0 hsp_al hsp_lo hsp_hi 16 (by decide) (by decide) _ rfl
    · exact sp_sub112_valid_fold sp0 hsp_al hsp_lo hsp_hi 8  (by decide) (by decide) _ rfl
    · exact sp_sub112_valid_fold sp0 hsp_al hsp_lo hsp_hi 0  (by decide) (by decide) _ rfl
  have hstS1 := symRun_reloc dwbSymSave1 dwbIndepSave1 hsubSave1 s hpc hoblS1
  set sS1 := dwbSymSave1.res.st.toState s (dwbSymSave1.res.pc.eval s + (bBase - 0x1000#64))
  have hregS1 : RegsPreserved [.x2] s sS1 := SymState.regsPreserved dwbPresSave1 s _
  have hsS1_pc : sS1.pc = bBase + BitVec.ofNat 64 (4 * 7) := by
    simp only [sS1, SymState.toState_pc, dwbSymSave1.res, E.eval]; exact bv_reloc_pc0 bBase 0x1c#64
  have hsS1_sp : sS1.getReg .x2 = sp1 := by
    simp only [sS1, SymState.toState_getReg, dwbSymSave1.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hmemS1_out : MemEqOutside (dwMem sp0) s sS1 := by
    intro a ha
    have hnot : ∀ off, off ≤ 96 → a ≠ sp1 + BitVec.ofNat 64 off := by
      intro off hoff heq
      have h1 := ha (sp0.toNat - 112, sp0.toNat) (by simp [dwMem])
      rw [heq, sp_sub112_add sp0 hsp_lo hsp_hi off hoff] at h1; omega
    have hnot_fold : ∀ off k, off ≤ 96 → k = 0xffffffffffffff90#64 + BitVec.ofNat 64 off → a ≠ sp0 + k := by
      intro off k hoff hk
      rw [hk, ← BitVec.add_assoc]; exact hnot off hoff
    simp only [sS1, SymState.toState_getMem, dwbSymSave1.res]
    refine memEval_frame s _ a (fun p hp => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval]
    · exact hnot_fold 40 _ (by decide) rfl
    · exact hnot_fold 32 _ (by decide) rfl
    · exact hnot_fold 24 _ (by decide) rfl
    · exact hnot_fold 16 _ (by decide) rfl
    · exact hnot_fold 8  _ (by decide) rfl
    · exact hnot_fold 0  _ (by decide) rfl
  have hfold_ne : ∀ (a b : Nat) (k : Word), a ≤ 40 → b ≤ 40 → a ≠ b →
      k = 0xffffffffffffff90#64 + BitVec.ofNat 64 b →
      sp1 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), k⟩ := fun a b k ha hb hne hk => by
    dsimp only [Addr.eval, E.eval]
    rw [hk, ← BitVec.add_assoc]
    exact sp_ne_of_off hsp_lo hsp_hi (by omega) (by omega) hne
  have hfold_ne0 : ∀ (b : Nat) (k : Word), 0 < b → b ≤ 40 →
      k = 0xffffffffffffff90#64 + BitVec.ofNat 64 b →
      sp1 ≠ Addr.eval s ⟨some (.reg .x2), k⟩ := fun b k hb1 hb2 hk => by
    have := hfold_ne 0 b k (by decide) hb2 (by omega) hk
    simpa [BitVec.add_zero] using this
  have hfold_eq : ∀ (a : Nat) (k : Word), k = 0xffffffffffffff90#64 + BitVec.ofNat 64 a →
      sp1 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), k⟩ := fun a k hk => by
    dsimp only [Addr.eval, E.eval]; rw [hk, ← BitVec.add_assoc]
  have hfold_eq0 : sp1 = Addr.eval s ⟨some (.reg .x2), 0xffffffffffffff90#64⟩ := rfl
  have hS1_mem :
      sS1.getMem sp1 = s.getReg .x1 ∧ sS1.getMem (sp1 + 8#64) = s.getReg .x8 ∧
      sS1.getMem (sp1 + 16#64) = s.getReg .x9 ∧ sS1.getMem (sp1 + 24#64) = s.getReg .x18 ∧
      sS1.getMem (sp1 + 32#64) = s.getReg .x19 ∧ sS1.getMem (sp1 + 40#64) = s.getReg .x20 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sS1]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave1.res, memEval]
      rw [if_neg (hfold_ne0 40 0xffffffffffffffb8#64 (by decide) (by decide) (by decide)),
          if_neg (hfold_ne0 32 0xffffffffffffffb0#64 (by decide) (by decide) (by decide)),
          if_neg (hfold_ne0 24 0xffffffffffffffa8#64 (by decide) (by decide) (by decide)),
          if_neg (hfold_ne0 16 0xffffffffffffffa0#64 (by decide) (by decide) (by decide)),
          if_neg (hfold_ne0 8  0xffffffffffffff98#64 (by decide) (by decide) (by decide)),
          if_pos hfold_eq0]; rfl
    · dsimp only [sS1]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave1.res, memEval]
      rw [if_neg (hfold_ne 8 40 0xffffffffffffffb8#64 (by decide) (by decide) (by decide) (by decide)),
          if_neg (hfold_ne 8 32 0xffffffffffffffb0#64 (by decide) (by decide) (by decide) (by decide)),
          if_neg (hfold_ne 8 24 0xffffffffffffffa8#64 (by decide) (by decide) (by decide) (by decide)),
          if_neg (hfold_ne 8 16 0xffffffffffffffa0#64 (by decide) (by decide) (by decide) (by decide)),
          if_pos (hfold_eq 8 0xffffffffffffff98#64 (by decide))]; rfl
    · dsimp only [sS1]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave1.res, memEval]
      rw [if_neg (hfold_ne 16 40 0xffffffffffffffb8#64 (by decide) (by decide) (by decide) (by decide)),
          if_neg (hfold_ne 16 32 0xffffffffffffffb0#64 (by decide) (by decide) (by decide) (by decide)),
          if_neg (hfold_ne 16 24 0xffffffffffffffa8#64 (by decide) (by decide) (by decide) (by decide)),
          if_pos (hfold_eq 16 0xffffffffffffffa0#64 (by decide))]; rfl
    · dsimp only [sS1]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave1.res, memEval]
      rw [if_neg (hfold_ne 24 40 0xffffffffffffffb8#64 (by decide) (by decide) (by decide) (by decide)),
          if_neg (hfold_ne 24 32 0xffffffffffffffb0#64 (by decide) (by decide) (by decide) (by decide)),
          if_pos (hfold_eq 24 0xffffffffffffffa8#64 (by decide))]; rfl
    · dsimp only [sS1]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave1.res, memEval]
      rw [if_neg (hfold_ne 32 40 0xffffffffffffffb8#64 (by decide) (by decide) (by decide) (by decide)),
          if_pos (hfold_eq 32 0xffffffffffffffb0#64 (by decide))]; rfl
    · dsimp only [sS1]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave1.res, memEval]
      rw [if_pos (hfold_eq 40 0xffffffffffffffb8#64 (by decide))]; rfl
  exact ⟨sS1, Steps.of_eq hstS1 (by simp only [dwbSymSave1.res]) (by simp only [dwbSymSave1.res]),
    hsS1_pc, hsS1_sp, hregS1, hmemS1_out, hS1_mem.1, hS1_mem.2.1, hS1_mem.2.2.1,
    hS1_mem.2.2.2.1, hS1_mem.2.2.2.2.1, hS1_mem.2.2.2.2.2⟩

/-- Prologue of `dwbCode` (`words 0..14`, `14` steps/cycles): pushes `ra, s0..s11` to `[sp0 - 112, sp0)`. -/
private theorem dwb_save_spec {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (s : MachineState) (hpc : s.pc = bBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 + 112 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ DATA_LO)
    (htab : HtParamsTableAt s) (hdp : WotsDpTableAt s) :
    let sp0 := s.getReg .x2
    let sp1 := sp0 + 0xffffffffffffff90#64
    ∃ sS2 : MachineState,
      Steps image s 14 14 sS2 ∧
      sS2.pc = bBase + BitVec.ofNat 64 (4 * 14) ∧
      sS2.getReg .x2 = sp1 ∧
      RegsPreserved [.x2] s sS2 ∧
      MemEqOutside (dwMem sp0) s sS2 ∧
      HtParamsTableAt sS2 ∧
      WotsDpTableAt sS2 ∧
      sS2.getMem sp1 = s.getReg .x1 ∧
      sS2.getMem (sp1 + 8#64)  = s.getReg .x8 ∧
      sS2.getMem (sp1 + 16#64) = s.getReg .x9 ∧
      sS2.getMem (sp1 + 24#64) = s.getReg .x18 ∧
      sS2.getMem (sp1 + 32#64) = s.getReg .x19 ∧
      sS2.getMem (sp1 + 40#64) = s.getReg .x20 ∧
      sS2.getMem (sp1 + 48#64) = s.getReg .x21 ∧
      sS2.getMem (sp1 + 56#64) = s.getReg .x22 ∧
      sS2.getMem (sp1 + 64#64) = s.getReg .x23 ∧
      sS2.getMem (sp1 + 72#64) = s.getReg .x24 ∧
      sS2.getMem (sp1 + 80#64) = s.getReg .x25 ∧
      sS2.getMem (sp1 + 88#64) = s.getReg .x26 ∧
      sS2.getMem (sp1 + 96#64) = s.getReg .x27 := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffff90#64
  obtain ⟨sS1, hstS1, hsS1_pc, hsS1_sp, hregS1, hmemS1_out, hS1_0, hS1_8, hS1_16, hS1_24, hS1_32, hS1_40⟩ :=
    dwb_save1_spec hcode s hpc hsp_al hsp_lo hsp_hi
  have hsubSave2 : CodeAt image (bBase + BitVec.ofNat 64 (4 * 7)) dwbBlkSave2 := CodeAt.sub hcode 7 7 (by rw [dwbCode_len]; decide)
  have hoblS2 : dwbSymSave2.res.obligs sS1 := by
    simp only [Result.obligs, dwbSymSave2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsS1_sp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 96 (by decide) (by decide)
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 88 (by decide) (by decide)
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 80 (by decide) (by decide)
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 72 (by decide) (by decide)
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 64 (by decide) (by decide)
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 56 (by decide) (by decide)
    · exact sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 48 (by decide) (by decide)
  have hstS2 := symRun_reloc dwbSymSave2 dwbIndepSave2 hsubSave2 sS1 hsS1_pc hoblS2
  set sS2 := dwbSymSave2.res.st.toState sS1 (dwbSymSave2.res.pc.eval sS1 + (bBase + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have hregS2 : RegsPreserved [.x2] s sS2 := hregS1.trans (SymState.regsPreserved dwbPresSave2 sS1 _) (fun _ h => h) (by simp)
  have hsS2_pc : sS2.pc = bBase + BitVec.ofNat 64 (4 * 14) := by
    simp only [sS2, SymState.toState_pc, dwbSymSave2.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 7)) 0x1c#64
    rwa [show BitVec.ofNat 64 (4 * 7) + 0x1c#64 = BitVec.ofNat 64 (4 * 14) by decide] at hrel
  have hsS2_sp : sS2.getReg .x2 = sp1 := (SymState.regsPreserved dwbPresSave2 sS1 _ .x2 (by simp)).trans hsS1_sp
  have hmemS2_out : MemEqOutside (dwMem sp0) s sS2 := by
    intro a ha
    have hnot : ∀ off, off ≤ 96 → a ≠ sp1 + BitVec.ofNat 64 off := by
      intro off hoff heq
      have h1 := ha (sp0.toNat - 112, sp0.toNat) (by simp [dwMem])
      rw [heq, sp_sub112_add sp0 hsp_lo hsp_hi off hoff] at h1; omega
    rw [show sS2.getMem a = sS1.getMem a from by
      simp only [sS2, SymState.toState_getMem, dwbSymSave2.res]
      refine memEval_frame sS1 _ a (fun p hp => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Addr.eval, E.eval, hsS1_sp]
      · exact hnot 96 (by decide)
      · exact hnot 88 (by decide)
      · exact hnot 80 (by decide)
      · exact hnot 72 (by decide)
      · exact hnot 64 (by decide)
      · exact hnot 56 (by decide)
      · exact hnot 48 (by decide)]
    exact hmemS1_out a ha
  have hsave_vals :
      sS2.getMem sp1 = s.getReg .x1 ∧
      sS2.getMem (sp1 + 8#64)  = s.getReg .x8 ∧
      sS2.getMem (sp1 + 16#64) = s.getReg .x9 ∧
      sS2.getMem (sp1 + 24#64) = s.getReg .x18 ∧
      sS2.getMem (sp1 + 32#64) = s.getReg .x19 ∧
      sS2.getMem (sp1 + 40#64) = s.getReg .x20 ∧
      sS2.getMem (sp1 + 48#64) = s.getReg .x21 ∧
      sS2.getMem (sp1 + 56#64) = s.getReg .x22 ∧
      sS2.getMem (sp1 + 64#64) = s.getReg .x23 ∧
      sS2.getMem (sp1 + 72#64) = s.getReg .x24 ∧
      sS2.getMem (sp1 + 80#64) = s.getReg .x25 ∧
      sS2.getMem (sp1 + 88#64) = s.getReg .x26 ∧
      sS2.getMem (sp1 + 96#64) = s.getReg .x27 := by
    have hsp1_eq : ∀ (a b : BitVec 64), (sp1 + a = sp1 + b) ↔ a = b := fun a b =>
      ⟨fun h => by have h1 := congrArg (fun y => y - sp1) h; simpa [BitVec.add_comm] using h1,
       fun h => h ▸ rfl⟩
    have hS2_old : ∀ a, (∀ off ∈ ([48#64, 56#64, 64#64, 72#64, 80#64, 88#64, 96#64] : List Word), a ≠ sp1 + off) →
        sS2.getMem a = sS1.getMem a := fun a hne => by
      simp only [sS2, SymState.toState_getMem, dwbSymSave2.res]
      refine memEval_frame sS1 _ a (fun p hp => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Addr.eval, E.eval, hsS1_sp] <;> exact hne _ (by simp)
    have hne_lt48 : ∀ c : BitVec 64, c ∈ ([0#64, 8#64, 16#64, 24#64, 32#64, 40#64] : List Word) →
        ∀ off ∈ ([48#64, 56#64, 64#64, 72#64, 80#64, 88#64, 96#64] : List Word), sp1 + c ≠ sp1 + off := by
      intro c hc off hoff heq
      have hce : c = off := (hsp1_eq c off).mp heq
      subst hce; simp at hc hoff
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hoff with h | h | h | h | h | h | h <;> cases h
    have hs2_ne : ∀ (a b : Nat), a ≤ 96 → b ≤ 96 → a ≠ b →
        sp1 + BitVec.ofNat 64 a ≠ Addr.eval sS1 ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ := fun a b ha hb hne => by
      dsimp only [Addr.eval, E.eval]; rw [hsS1_sp]; exact sp_ne_of_off hsp_lo hsp_hi ha hb hne
    have hs2_eq : ∀ (a : Nat),
        sp1 + BitVec.ofNat 64 a = Addr.eval sS1 ⟨some (.reg .x2), BitVec.ofNat 64 a⟩ := fun a => by
      dsimp only [Addr.eval, E.eval]; rw [hsS1_sp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS2_old sp1 (fun off hoff => by simpa [BitVec.add_zero] using hne_lt48 0#64 (by simp) off hoff)]; exact hS1_0
    · rw [hS2_old _ (hne_lt48 8#64 (by simp))]; exact hS1_8
    · rw [hS2_old _ (hne_lt48 16#64 (by simp))]; exact hS1_16
    · rw [hS2_old _ (hne_lt48 24#64 (by simp))]; exact hS1_24
    · rw [hS2_old _ (hne_lt48 32#64 (by simp))]; exact hS1_32
    · rw [hS2_old _ (hne_lt48 40#64 (by simp))]; exact hS1_40
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_neg (hs2_ne 48 96 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 48 88 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 48 80 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 48 72 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 48 64 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 48 56 (by decide) (by decide) (by decide)),
          if_pos (hs2_eq 48)]; exact hregS1 .x21 (by decide)
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_neg (hs2_ne 56 96 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 56 88 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 56 80 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 56 72 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 56 64 (by decide) (by decide) (by decide)),
          if_pos (hs2_eq 56)]; exact hregS1 .x22 (by decide)
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_neg (hs2_ne 64 96 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 64 88 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 64 80 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 64 72 (by decide) (by decide) (by decide)),
          if_pos (hs2_eq 64)]; exact hregS1 .x23 (by decide)
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_neg (hs2_ne 72 96 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 72 88 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 72 80 (by decide) (by decide) (by decide)),
          if_pos (hs2_eq 72)]; exact hregS1 .x24 (by decide)
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_neg (hs2_ne 80 96 (by decide) (by decide) (by decide)),
          if_neg (hs2_ne 80 88 (by decide) (by decide) (by decide)),
          if_pos (hs2_eq 80)]; exact hregS1 .x25 (by decide)
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_neg (hs2_ne 88 96 (by decide) (by decide) (by decide)),
          if_pos (hs2_eq 88)]; exact hregS1 .x26 (by decide)
    · dsimp only [sS2]; rw [SymState.toState_getMem]; dsimp only [dwbSymSave2.res, memEval]
      rw [if_pos (hs2_eq 96)]; exact hregS1 .x27 (by decide)
  have htabS2 : HtParamsTableAt sS2 := by
    intro l' hl'
    have hmeq : ∀ off, off < 128 → sS2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l') + BitVec.ofNat 64 off) =
        s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l') + BitVec.ofNat 64 off) := fun off hoff =>
      hmemS2_out _ (fun rng hrng => by
        simp only [dwMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
            bv_ofNat_toNat_of_lt (by omega)]
        rcases hrng with rfl | rfl <;> omega)
    have hmeq0 : sS2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l')) =
        s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l')) := by
      simpa [BitVec.add_zero] using hmeq 0 (by decide)
    have horig := htab l' hl'
    simpa only [hmeq0, hmeq 8 (by decide), hmeq 16 (by decide), hmeq 24 (by decide),
      hmeq 32 (by decide), hmeq 40 (by decide), hmeq 48 (by decide), hmeq 56 (by decide),
      hmeq 64 (by decide), hmeq 72 (by decide), hmeq 80 (by decide), hmeq 88 (by decide),
      hmeq 96 (by decide), hmeq 104 (by decide), hmeq 112 (by decide)] using horig
  have hdpS2 : WotsDpTableAt sS2 := hdp.of_memEqOutside hmemS2_out (fun rng hrng => by
    simp only [dwMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl
    · decide
    · exact hsp_hi)
  exact ⟨sS2, Steps.of_eq (hstS1.trans hstS2) (by simp only [dwbSymSave2.res])
      (by simp only [dwbSymSave2.res]),
    hsS2_pc, hsS2_sp, hregS2, hmemS2_out, htabS2, hdpS2, hsave_vals⟩

/-- Epilogue of `dwbCode` (`words 117..135`, `18` steps/cycles): restores `ra, sp, s0..s11`, sets `a0=1, a1=a7, a2=s3`, and `ret`. -/
private theorem dwb_epi_spec {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (s sH2 : MachineState)
    (hpc : sH2.pc = bBase + BitVec.ofNat 64 (4 * 117))
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 + 112 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ DATA_LO)
    (hsp : sH2.getReg .x2 = s.getReg .x2 + 0xffffffffffffff90#64)
    (hgp : sH2.getReg .x3 = s.getReg .x3) (htp : sH2.getReg .x4 = s.getReg .x4)
    (hsave :
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64) = s.getReg .x1 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 8#64)  = s.getReg .x8 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 16#64) = s.getReg .x9 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 24#64) = s.getReg .x18 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 32#64) = s.getReg .x19 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 40#64) = s.getReg .x20 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 48#64) = s.getReg .x21 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 56#64) = s.getReg .x22 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 64#64) = s.getReg .x23 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 72#64) = s.getReg .x24 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 80#64) = s.getReg .x25 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 88#64) = s.getReg .x26 ∧
      sH2.getMem (s.getReg .x2 + 0xffffffffffffff90#64 + 96#64) = s.getReg .x27) :
    ∃ t : MachineState,
      Steps image sH2 18 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧
      t.getReg .x11 = sH2.getReg .x17 ∧
      t.getReg .x12 = sH2.getReg .x19 ∧
      RegsPreserved decodeWotsClob s t ∧
      (∀ a, t.getMem a = sH2.getMem a) := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffff90#64
  have hsubEpi1 : CodeAt image (bBase + BitVec.ofNat 64 (4 * 117)) dwbBlkEpi1 := CodeAt.sub hcode 117 9 (by rw [dwbCode_len]; decide)
  have hsubEpi2 : CodeAt image (bBase + BitVec.ofNat 64 (4 * 126)) dwbBlkEpi2 := CodeAt.sub hcode 126 8 (by rw [dwbCode_len]; decide)
  have hret_code : dwbCode[134]? = some 0x00008067#32 := rfl
  have hoblE1 : dwbSymEpi1.res.obligs sH2 := by
    simp only [Result.obligs, dwbSymEpi1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    exact ⟨sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 40 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 32 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 24 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 16 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 8 (by decide) (by decide),
      by simpa [BitVec.add_zero] using sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 0 (by decide) (by decide)⟩
  have hstE1 := symRun_reloc dwbSymEpi1 dwbIndepEpi1 hsubEpi1 sH2 hpc hoblE1
  set sE1 := dwbSymEpi1.res.st.toState sH2 (dwbSymEpi1.res.pc.eval sH2 + (bBase + BitVec.ofNat 64 (4 * 117) - 0x1000#64))
  have hregE1 : RegsPreserved [.x1, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20] sH2 sE1 := SymState.regsPreserved dwbPresEpi1 sH2 _
  have hmemE1 : ∀ a, sE1.getMem a = sH2.getMem a := SymState.memEq_of_nil dwbMemEpi1 sH2 _
  have hsE1_pc : sE1.pc = bBase + BitVec.ofNat 64 (4 * 126) := by
    simp only [sE1, SymState.toState_pc, dwbSymEpi1.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 117)) 0x24#64
    rwa [show BitVec.ofNat 64 (4 * 117) + 0x24#64 = BitVec.ofNat 64 (4 * 126) by decide] at hrel
  have hsE1_sp : sE1.getReg .x2 = sp1 := (hregE1 .x2 (by decide)).trans hsp
  have hoblE2 : dwbSymEpi2.res.obligs sE1 := by
    simp only [Result.obligs, dwbSymEpi2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsE1_sp]
    exact ⟨sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 96 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 88 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 80 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 72 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 64 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 56 (by decide) (by decide),
      sp_sub112_valid sp0 hsp_al hsp_lo hsp_hi 48 (by decide) (by decide)⟩
  have hstE2 := symRun_reloc dwbSymEpi2 dwbIndepEpi2 hsubEpi2 sE1 hsE1_pc hoblE2
  set sE2 := dwbSymEpi2.res.st.toState sE1 (dwbSymEpi2.res.pc.eval sE1 + (bBase + BitVec.ofNat 64 (4 * 126) - 0x1000#64))
  have hregE2 : RegsPreserved [.x2, .x21, .x22, .x23, .x24, .x25, .x26, .x27] sE1 sE2 := SymState.regsPreserved dwbPresEpi2 sE1 _
  have hmemE2 : ∀ a, sE2.getMem a = sH2.getMem a := fun a => (SymState.memEq_of_nil dwbMemEpi2 sE1 _ a).trans (hmemE1 a)
  have hsE2_pc : sE2.pc = bBase + BitVec.ofNat 64 (4 * 134) := by
    simp only [sE2, SymState.toState_pc, dwbSymEpi2.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 126)) 0x20#64
    rwa [show BitVec.ofNat 64 (4 * 126) + 0x20#64 = BitVec.ofNat 64 (4 * 134) by decide] at hrel
  have hstRet := Steps.of_ret hcode 134 hret_code sE2 hsE2_pc
  set t := sE2.setPC (sE2.getReg .x1 &&& ~~~1#64)
  have hreg_final : RegsPreserved decodeWotsClob s t := by
    intro r hr
    rw [show t.getReg r = sE2.getReg r from MachineState.getReg_setPC]
    cases r with
    | x0 => rfl
    | x1  => rw [hregE2 .x1  (by decide)]; simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero, hsave.1]
    | x2  => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, BinOp.eval, hsE1_sp, sp1, sp_sub112_add_112]; rfl
    | x3  => exact (hregE2 .x3 (by decide)).trans ((hregE1 .x3 (by decide)).trans hgp)
    | x4  => exact (hregE2 .x4 (by decide)).trans ((hregE1 .x4 (by decide)).trans htp)
    | x8  => rw [hregE2 .x8  (by decide)]; simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsave.2.1]
    | x9  => rw [hregE2 .x9  (by decide)]; simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsave.2.2.1]
    | x18 => rw [hregE2 .x18 (by decide)]; simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsave.2.2.2.1]
    | x19 => rw [hregE2 .x19 (by decide)]; simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsave.2.2.2.2.1]
    | x20 => rw [hregE2 .x20 (by decide)]; simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hsave.2.2.2.2.2.1]
    | x21 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.1]
    | x22 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.2.1]
    | x23 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.2.2.1]
    | x24 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.2.2.2.1]
    | x25 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.2.2.2.2.1]
    | x26 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.2.2.2.2.2.1]
    | x27 => simp only [sE2, SymState.toState_getReg, dwbSymEpi2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsE1_sp, hmemE1, hsave.2.2.2.2.2.2.2.2.2.2.2.2]
    | _ => simp [decodeWotsClob] at hr
  refine ⟨t, Steps.of_eq ((hstE1.trans hstE2).trans hstRet) (by simp only [dwbSymEpi1.res, dwbSymEpi2.res])
      (by simp only [dwbSymEpi1.res, dwbSymEpi2.res]),
    by change sE2.getReg .x1 &&& ~~~1#64 = _; rw [← show t.getReg .x1 = sE2.getReg .x1 from MachineState.getReg_setPC, hreg_final .x1 (by decide)],
    by rw [show t.getReg .x10 = sE2.getReg .x10 from MachineState.getReg_setPC, hregE2 .x10 (by decide)]; simp [sE1, dwbSymEpi1.res, RegFile.get, E.eval],
    by rw [show t.getReg .x11 = sE2.getReg .x11 from MachineState.getReg_setPC, hregE2 .x11 (by decide)]
       simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero],
    by rw [show t.getReg .x12 = sE2.getReg .x12 from MachineState.getReg_setPC, hregE2 .x12 (by decide)]
       simp only [sE1, SymState.toState_getReg, dwbSymEpi1.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero],
    hreg_final,
    fun a => by rw [show t.getMem a = sE2.getMem a from MachineState.getMem_setPC, hmemE2 a]⟩

set_option maxHeartbeats 800000 in
/-- Shared `137`-insn acceptance body of `decode_wots` (from `dw_rank_ok` to `ret`, calling adjacent `dw_unrank_half` twice):
    unranks `v = unrankWotsCarry l rank` into `ADDR_DIGITS[0..htL l)`, returns `a0 = 1`,
    `a1 = Scheme.step1Idx l v`, `a2 = pay`, restores all callee-saved regs `ra, sp, s0..s11`. -/
private theorem decodeWotsBody_spec {image : Image} {bBase : Word}
    (hcode : CodeAt image bBase dwbCode)
    (huh : CodeAt image (bBase + BitVec.ofNat 64 (4 * 137)) dwUnrankHalfCode)
    (l : Nat) (hl : l < 4) (rank pay : Nat) (hrank : rank < N_HTX l) (hpay : pay < htCarryP l)
    (s : MachineState) (hpc : s.pc = bBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 + 112 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ DATA_LO)
    (htab : HtParamsTableAt s) (hdp : WotsDpTableAt s)
    (ht0 : s.getReg .x5  = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (rank / 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 pay) :
    let v := unrankWotsCarry l rank
    ∃ (n c : Nat) (t : MachineState),
      Steps image s n c t ∧
      n ≤ 7400 ∧ c ≤ 7400 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) ∧
      t.getReg .x12 = BitVec.ofNat 64 pay ∧
      (∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside (dwMem (s.getReg .x2)) s t := by
  set h := htL l / 2
  set w := htW l
  set spw := w - 2
  set V := htV l
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffff90#64
  have hh_even : h + h = htL l := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [h, htL]
  have hL_le24 : htL l ≤ 24 := htL_le_24 l
  have hw_le80 : w ≤ 80 := htW_le_80 l
  have hV_le : V ≤ 524 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [V, htV]
  have hV_lt : V < 600 := by omega
  have hN_lt : N_HTX l < 2 ^ 128 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [N_HTX, N_HTX_0, N_HTX_2, N_HTX_3]
  have hrank128 : rank < 2 ^ 128 := lt_trans hrank hN_lt
  have hhtp_valid : ∀ off, off < 128 → off % 8 = 0 →
      accessValid (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsubInit   : CodeAt image (bBase + BitVec.ofNat 64 (4 * 14))  dwbBlkInit   := CodeAt.sub hcode 14 8 (by rw [dwbCode_len]; decide)
  have hsubSubSpl : CodeAt image (bBase + BitVec.ofNat 64 (4 * 37))  dwbBlkSubSpl := CodeAt.sub hcode 37 10 (by rw [dwbCode_len]; decide)
  have hsubDpA    : CodeAt image (bBase + BitVec.ofNat 64 (4 * 47))  dwbBlkDpA    := CodeAt.sub hcode 47 10 (by rw [dwbCode_len]; decide)
  have hsubDpB    : CodeAt image (bBase + BitVec.ofNat 64 (4 * 57))  dwbBlkDpB    := CodeAt.sub hcode 57 9 (by rw [dwbCode_len]; decide)
  have hsubC00Ne  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 66))  dwbBlkC00Ne  := CodeAt.sub hcode 66 1 (by rw [dwbCode_len]; decide)
  have hsubC00Lo  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 67))  dwbBlkC00Lo  := CodeAt.sub hcode 67 1 (by rw [dwbCode_len]; decide)
  have hsubTry01  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 68))  dwbBlkTry01  := CodeAt.sub hcode 68 7 (by rw [dwbCode_len]; decide)
  have hsubC01Ne  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 75))  dwbBlkC01Ne  := CodeAt.sub hcode 75 1 (by rw [dwbCode_len]; decide)
  have hsubC01Lo  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 76))  dwbBlkC01Lo  := CodeAt.sub hcode 76 1 (by rw [dwbCode_len]; decide)
  have hsubC10    : CodeAt image (bBase + BitVec.ofNat 64 (4 * 77))  dwbBlkC10    := CodeAt.sub hcode 77 8 (by rw [dwbCode_len]; decide)
  have hsubC00    : CodeAt image (bBase + BitVec.ofNat 64 (4 * 85))  dwbBlkC00    := CodeAt.sub hcode 85 4 (by rw [dwbCode_len]; decide)
  have hsubC01    : CodeAt image (bBase + BitVec.ofNat 64 (4 * 89))  dwbBlkC01    := CodeAt.sub hcode 89 3 (by rw [dwbCode_len]; decide)
  have hsubDivIni : CodeAt image (bBase + BitVec.ofNat 64 (4 * 92))  dwbBlkDivIni := CodeAt.sub hcode 92 3 (by rw [dwbCode_len]; decide)
  have hsubCall1  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 104)) dwbBlkCall1  := CodeAt.sub hcode 104 8 (by rw [dwbCode_len]; decide)
  have hsubCall2  : CodeAt image (bBase + BitVec.ofNat 64 (4 * 113)) dwbBlkCall2  := CodeAt.sub hcode 113 3 (by rw [dwbCode_len]; decide)
  have hjal1_code : dwbCode[112]? = some 0x064000ef#32 := rfl
  have hjal2_code : dwbCode[116]? = some 0x054000ef#32 := rfl
  -- 1. Save1 + Save2 (`0..14`, 14 steps/cycles)
  obtain ⟨sS2, hstS12, hsS2_pc, hsS2_sp, hregS2, hmemS2_out, htabS2, hdpS2, hsave_vals⟩ :=
    dwb_save_spec hcode s hpc hsp_al hsp_lo hsp_hi htab hdp
  -- 2. Init (`14..22`, 8 steps/cycles)
  have hsS2_t0 : sS2.getReg .x5 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := (hregS2 .x5 (by decide)).trans ht0
  have hsS2_a4 : sS2.getReg .x14 = BitVec.ofNat 64 (rank % 2 ^ 64) := (hregS2 .x14 (by decide)).trans ha4
  have hsS2_a5 : sS2.getReg .x15 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hregS2 .x15 (by decide)).trans ha5
  have hsS2_a2 : sS2.getReg .x12 = BitVec.ofNat 64 pay := (hregS2 .x12 (by decide)).trans ha2
  have hoblInit : dwbSymInit.res.obligs sS2 := by
    simp only [Result.obligs, dwbSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsS2_t0, BitVec.add_zero]
    exact ⟨hhtp_valid 96 (by decide) (by decide), hhtp_valid 24 (by decide) (by decide)⟩
  have hstInit := symRun_reloc dwbSymInit dwbIndepInit hsubInit sS2 hsS2_pc hoblInit
  set sI := dwbSymInit.res.st.toState sS2 (dwbSymInit.res.pc.eval sS2 + (bBase + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hregI : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21] sS2 sI := SymState.regsPreserved dwbPresInit sS2 _
  have hmemI : ∀ a, sI.getMem a = sS2.getMem a := SymState.memEq_of_nil dwbMemInit sS2 _
  have htlS2 := htabS2 l hl
  have hsI_pc : sI.pc = bBase + BitVec.ofNat 64 (4 * 22) := by
    simp only [sI, SymState.toState_pc, dwbSymInit.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 14)) 0x20#64
    rwa [show BitVec.ofNat 64 (4 * 14) + 0x20#64 = BitVec.ofNat 64 (4 * 22) by decide] at hrel
  have hsI_s0 : sI.getReg .x8 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, hsS2_t0, BitVec.add_zero]
  have hsI_s1 : sI.getReg .x9 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, hsS2_a4, BitVec.add_zero]
  have hsI_s2 : sI.getReg .x18 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, hsS2_a5, BitVec.add_zero]
  have hsI_s3 : sI.getReg .x19 = BitVec.ofNat 64 pay := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, hsS2_a2, BitVec.add_zero]
  have hsI_s4 : sI.getReg .x20 = BitVec.ofNat 64 V := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsS2_t0, BitVec.add_zero]
    exact htlS2.2.2.2.1
  have hsI_s5 : sI.getReg .x21 = htSplBase l := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsS2_t0, BitVec.add_zero]
    exact htlS2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsI_t0 : sI.getReg .x5 = BitVec.ofNat 64 0 := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval]
  have hsI_t1 : sI.getReg .x6 = BitVec.ofNat 64 V := by
    simp only [sI, SymState.toState_getReg, dwbSymInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsS2_t0, BitVec.add_zero]
    exact htlS2.2.2.2.1
  -- 3. Binary search (`22..37`, ≤ 157 steps/cycles)
  have hV_4096 : V < 2 ^ 12 := by omega
  obtain ⟨nBs, sB, hstBs, hnBs, hsB_pc, hsB_t0, _, hsL_leV, hpref_le, hpref_lt, hregBs, hmemBs⟩ :=
    dwb_bs_loop hcode l hl rank hrank 12 0 V sI (Nat.zero_le V) le_rfl (by omega)
      (by simp [halfSplitPref_zero]) (by rw [halfSplitPref_total_eq l]; exact hrank)
      hsI_pc hsI_t0 hsI_t1 hsI_s1 hsI_s2 hsI_s5 (hdpS2.of_getMem_eq fun a _ => hmemI a)
  set sL := findSplit h w spw V rank
  have hsL_def : findSplitGo (htL l / 2) (htW l) (htW l - 2) (htV l) rank 12 0 V = sL := rfl
  rw [hsL_def] at hsB_t0 hsL_leV hpref_le hpref_lt
  set sR := V - sL
  set sub := rank - halfSplitPref h w spw V sL
  have hmemBI : ∀ a, sB.getMem a = sS2.getMem a := fun a => (hmemBs a).trans (hmemI a)
  have hdpB : WotsDpTableAt sB := hdpS2.of_getMem_eq fun a _ => hmemBI a
  -- 4. SubSpl (`37..47`, 10 steps/cycles): `s6 = sL`, `s7 = sR`, `(s2, s1) = sub`
  have hsB_s1 : sB.getReg .x9 = BitVec.ofNat 64 (rank % 2 ^ 64) := (hregBs .x9 (by decide)).trans hsI_s1
  have hsB_s2 : sB.getReg .x18 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hregBs .x18 (by decide)).trans hsI_s2
  have hsB_s4 : sB.getReg .x20 = BitVec.ofNat 64 V := (hregBs .x20 (by decide)).trans hsI_s4
  have hsB_s5 : sB.getReg .x21 = htSplBase l := (hregBs .x21 (by decide)).trans hsI_s5
  have hsL_shl4 : (BitVec.ofNat 64 sL <<< ((4#64 : Word).toNat % 64)) = BitVec.ofNat 64 (16 * sL) := by
    simpa [show (4#64 : Word).toNat % 64 = 4 from rfl, show 2 ^ 4 = 16 by decide, Nat.mul_comm] using bv_ofNat_shl sL 4
  have hoblSub : dwbSymSubSpl.res.obligs sB := by
    simp only [Result.obligs, dwbSymSubSpl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsB_t0, hsB_s5, hsL_shl4, BitVec.add_zero]
    have hv := accessValid_spl_dword l hl sL (by omega)
    exact ⟨hv.2, hv.1⟩
  have hstSub := symRun_reloc dwbSymSubSpl dwbIndepSubSpl hsubSubSpl sB hsB_pc hoblSub
  set sU := dwbSymSubSpl.res.st.toState sB (dwbSymSubSpl.res.pc.eval sB + (bBase + BitVec.ofNat 64 (4 * 37) - 0x1000#64))
  have hregU : RegsPreserved [.x9, .x18, .x22, .x23, .x28, .x29, .x30, .x31] sB sU := SymState.regsPreserved dwbPresSubSpl sB _
  have hmemU : ∀ a, sU.getMem a = sS2.getMem a := fun a => (SymState.memEq_of_nil dwbMemSubSpl sB _ a).trans (hmemBI a)
  have hsU_pc : sU.pc = bBase + BitVec.ofNat 64 (4 * 47) := by
    simp only [sU, SymState.toState_pc, dwbSymSubSpl.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 37)) 0x28#64
    rwa [show BitVec.ofNat 64 (4 * 37) + 0x28#64 = BitVec.ofNat 64 (4 * 47) by decide] at hrel
  have hm_spl_lo : sB.getMem (htSplBase l + BitVec.ofNat 64 (16 * sL)) = BitVec.ofNat 64 (halfSplitPref h w spw V sL % 2 ^ 64) := by
    rw [WotsDpTableAt.getMem_spl_lo hdpB l hl sL (by omega)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_mod]
  have hm_spl_hi : sB.getMem (htSplBase l + BitVec.ofNat 64 (16 * sL) + 8#64) = BitVec.ofNat 64 (halfSplitPref h w spw V sL / 2 ^ 64) :=
    WotsDpTableAt.getMem_spl_hi hdpB l hl sL (by omega)
  have hsU_s6 : sU.getReg .x22 = BitVec.ofNat 64 sL := by
    simp only [sU, SymState.toState_getReg, dwbSymSubSpl.res, RegFile.get, E.eval, BinOp.eval, hsB_t0, BitVec.add_zero]
  have hsU_s7 : sU.getReg .x23 = BitVec.ofNat 64 sR := by
    simp only [sU, SymState.toState_getReg, dwbSymSubSpl.res, RegFile.get, E.eval, BinOp.eval, hsB_s4, hsB_t0, BitVec.add_zero]
    exact bv_sub_ofNat_eq hsL_leV (by omega)
  have hsU_s1 : sU.getReg .x9 = BitVec.ofNat 64 (sub % 2 ^ 64) := by
    simp only [sU, SymState.toState_getReg, dwbSymSubSpl.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsB_s1, hsB_t0, hsB_s5, hsL_shl4, BitVec.add_zero, hm_spl_lo]
    exact bv_sub128_lo rank (halfSplitPref h w spw V sL) hpref_le
  have hsU_s2 : sU.getReg .x18 = BitVec.ofNat 64 (sub / 2 ^ 64) := by
    simp only [sU, SymState.toState_getReg, dwbSymSubSpl.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsB_s1, hsB_s2, hsB_t0, hsB_s5, hsL_shl4, BitVec.add_zero, hm_spl_lo, hm_spl_hi]
    exact bv_sub128_hi rank (halfSplitPref h w spw V sL) hpref_le hrank128
  -- 5. DpA (`47..57`, 10 steps, 11 cycles) + DpB (`57..66`, 9 steps, 11 cycles): load `s8..s11, t1=d0L, t2=d0R, t3=d1R`, `c00`
  have hsU_s0 : sU.getReg .x8 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := (hregU .x8 (by decide)).trans ((hregBs .x8 (by decide)).trans hsI_s0)
  have hsU_s4 : sU.getReg .x20 = BitVec.ofNat 64 V := (hregU .x20 (by decide)).trans hsB_s4
  have hL_shr1 : (BitVec.ofNat 64 (htL l) >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 h := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (htL l) >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  have hmU_L : sU.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 8#64) = BitVec.ofNat 64 (htL l) := by rw [hmemU]; exact htlS2.2.1
  have hmU_dp0 : sU.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 56#64) = htDp0Base l := by rw [hmemU]; exact htlS2.2.2.2.2.2.2.2.1
  have hmU_dp1 : sU.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 88#64) = htDp1Base l := by rw [hmemU]; exact htlS2.2.2.2.2.2.2.2.2.2.2.2.1
  have hidxL : ((BitVec.ofNat 64 h * (BitVec.ofNat 64 V + 1#64) + BitVec.ofNat 64 sL) <<< ((3#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (8 * (h * (V + 1) + sL)) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, ← BitVec.ofNat_mul, bv_ofNat_add]
    simpa [show (3#64 : Word).toNat % 64 = 3 from rfl, show 2 ^ 3 = 8 by decide, Nat.mul_comm] using bv_ofNat_shl (h * (V + 1) + sL) 3
  have hoblDpA : dwbSymDpA.res.obligs sU := by
    simp only [Result.obligs, dwbSymDpA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsU_s0, hsU_s4, hsU_s6, hmU_L, hmU_dp0, hmU_dp1, hL_shr1, hidxL, BitVec.add_zero]
    exact ⟨(accessValid_dp_dword l hl h sL le_rfl hsL_leV).1,
      hhtp_valid 88 (by decide) (by decide), hhtp_valid 56 (by decide) (by decide),
      hhtp_valid 8 (by decide) (by decide)⟩
  have hstDpA := symRun_reloc dwbSymDpA dwbIndepDpA hsubDpA sU hsU_pc hoblDpA
  set sDA := dwbSymDpA.res.st.toState sU (dwbSymDpA.res.pc.eval sU + (bBase + BitVec.ofNat 64 (4 * 47) - 0x1000#64))
  have hregDA : RegsPreserved [.x5, .x6, .x24, .x25, .x26, .x27] sU sDA := SymState.regsPreserved dwbPresDpA sU _
  have hmemDA : ∀ a, sDA.getMem a = sS2.getMem a := fun a => (SymState.memEq_of_nil dwbMemDpA sU _ a).trans (hmemU a)
  have hdpDA : WotsDpTableAt sDA := hdpS2.of_getMem_eq fun a _ => hmemDA a
  set d0L := halfDp w spw h 0 sL
  set d1L := halfDp w spw h 1 sL
  set d0R := halfDp w spw h 0 sR
  set d1R := halfDp w spw h 1 sR
  have hd0L_lt : d0L < 2 ^ 63 := halfDp_lt_2p63 l hl h 0 sL le_rfl
  have hd1L_lt : d1L < 2 ^ 63 := halfDp_lt_2p63 l hl h 1 sL le_rfl
  have hd0R_lt : d0R < 2 ^ 63 := halfDp_lt_2p63 l hl h 0 sR le_rfl
  have hd1R_lt : d1R < 2 ^ 63 := halfDp_lt_2p63 l hl h 1 sR le_rfl
  have hsDA_pc : sDA.pc = bBase + BitVec.ofNat 64 (4 * 57) := by
    simp only [sDA, SymState.toState_pc, dwbSymDpA.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 47)) 0x28#64
    rwa [show BitVec.ofNat 64 (4 * 47) + 0x28#64 = BitVec.ofNat 64 (4 * 57) by decide] at hrel
  have hsDA_t0 : sDA.getReg .x5 = BitVec.ofNat 64 (h * (V + 1)) := by
    simp only [sDA, SymState.toState_getReg, dwbSymDpA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsU_s0, hsU_s4, hmU_L, hL_shr1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, ← BitVec.ofNat_mul]
  have hsDA_t1 : sDA.getReg .x6 = BitVec.ofNat 64 d0L := by
    simp only [sDA, SymState.toState_getReg, dwbSymDpA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsU_s0, hsU_s4, hsU_s6, hmU_L, hmU_dp0, hL_shr1, hidxL, BitVec.add_zero, hmemU]
    exact WotsDpTableAt.getMem_dp0 hdpS2 l hl h sL le_rfl hsL_leV
  have hsDA_s8 : sDA.getReg .x24 = BitVec.ofNat 64 h := by
    simp only [sDA, SymState.toState_getReg, dwbSymDpA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsU_s0, hmU_L, hL_shr1]
  have hsDA_s9 : sDA.getReg .x25 = BitVec.ofNat 64 (V + 1) := by
    simp only [sDA, SymState.toState_getReg, dwbSymDpA.res, RegFile.get, E.eval, BinOp.eval, hsU_s4,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hsDA_s10 : sDA.getReg .x26 = htDp0Base l := by
    simp only [sDA, SymState.toState_getReg, dwbSymDpA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsU_s0, hmU_dp0]
  have hsDA_s11 : sDA.getReg .x27 = htDp1Base l := by
    simp only [sDA, SymState.toState_getReg, dwbSymDpA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsU_s0, hmU_dp1]
  -- DpB (`57..66`, 9 steps, 11 cycles)
  have hsDA_s7 : sDA.getReg .x23 = BitVec.ofNat 64 sR := (hregDA .x23 (by decide)).trans hsU_s7
  have hsDA_s1 : sDA.getReg .x9 = BitVec.ofNat 64 (sub % 2 ^ 64) := (hregDA .x9 (by decide)).trans hsU_s1
  have hsDA_s2 : sDA.getReg .x18 = BitVec.ofNat 64 (sub / 2 ^ 64) := (hregDA .x18 (by decide)).trans hsU_s2
  have hidxR : ((BitVec.ofNat 64 (h * (V + 1)) + BitVec.ofNat 64 sR) <<< ((3#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (8 * (h * (V + 1) + sR)) := by
    rw [bv_ofNat_add]
    simpa [show (3#64 : Word).toNat % 64 = 3 from rfl, show 2 ^ 3 = 8 by decide, Nat.mul_comm] using bv_ofNat_shl (h * (V + 1) + sR) 3
  have hoblDpB : dwbSymDpB.res.obligs sDA := by
    simp only [Result.obligs, dwbSymDpB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsDA_t0, hsDA_s7, hsDA_s10, hsDA_s11, hidxR, BitVec.add_zero]
    exact accessValid_dp_dword l hl h sR le_rfl (by omega)
  have hstDpB := symRun_reloc dwbSymDpB dwbIndepDpB hsubDpB sDA hsDA_pc hoblDpB
  set sDB := dwbSymDpB.res.st.toState sDA (dwbSymDpB.res.pc.eval sDA + (bBase + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have hregDB : RegsPreserved [.x7, .x28, .x29, .x30] sDA sDB := SymState.regsPreserved dwbPresDpB sDA _
  have hmemDB : ∀ a, sDB.getMem a = sS2.getMem a := fun a => (SymState.memEq_of_nil dwbMemDpB sDA _ a).trans (hmemDA a)
  set c00 := d0L * d0R
  set c01 := d0L * d1R
  set c10 := d1L * d0R
  have hc00_lt : c00 < 2 ^ 128 := by
    calc c00 < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hd0L_lt hd0R_lt
      _ < 2 ^ 128 := by decide
  have hc01_lt : c01 < 2 ^ 128 := by
    calc c01 < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul'' hd0L_lt hd1R_lt
      _ < 2 ^ 128 := by decide
  have hsub_lt : sub < c00 + c01 + c10 := by
    have h1 : rank < halfSplitPref h w spw V sL + (c00 + c01 + c10) := by
      rw [halfSplitPref_succ] at hpref_lt; exact hpref_lt
    have h2 : halfSplitPref h w spw V sL ≤ rank := hpref_le
    omega
  have hsub128 : sub < 2 ^ 128 := by omega
  have hmDA_d0R : sDA.getMem (htDp0Base l + BitVec.ofNat 64 (8 * (h * (V + 1) + sR))) = BitVec.ofNat 64 d0R :=
    WotsDpTableAt.getMem_dp0 hdpDA l hl h sR le_rfl (by omega)
  have hmDA_d1R : sDA.getMem (htDp1Base l + BitVec.ofNat 64 (8 * (h * (V + 1) + sR))) = BitVec.ofNat 64 d1R :=
    WotsDpTableAt.getMem_dp1 hdpDA l hl h sR le_rfl (by omega)
  have hsDB_t2 : sDB.getReg .x7 = BitVec.ofNat 64 d0R := by
    simp only [sDB, SymState.toState_getReg, dwbSymDpB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsDA_t0, hsDA_s7, hsDA_s10, hidxR, BitVec.add_zero, hmDA_d0R]
  have hsDB_t3 : sDB.getReg .x28 = BitVec.ofNat 64 d1R := by
    simp only [sDB, SymState.toState_getReg, dwbSymDpB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsDA_t0, hsDA_s7, hsDA_s11, hidxR, BitVec.add_zero, hmDA_d1R]
  have hsDB_t4 : sDB.getReg .x29 = BitVec.ofNat 64 (c00 % 2 ^ 64) := by
    simp only [sDB, SymState.toState_getReg, dwbSymDpB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsDA_t0, hsDA_t1, hsDA_s7, hsDA_s10, hidxR, BitVec.add_zero, hmDA_d0R, ← BitVec.ofNat_mul]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, c00]
  have hsDB_t5 : sDB.getReg .x30 = BitVec.ofNat 64 (c00 / 2 ^ 64) := by
    simp only [sDB, SymState.toState_getReg, dwbSymDpB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hsDA_t0, hsDA_t1, hsDA_s7, hsDA_s10, hidxR, BitVec.add_zero, hmDA_d0R]
    exact rv64_mulhu_ofNat d0L d0R (by omega) (by omega)
  -- 6. Case split `c00 / c01 / c10` (`words 66..92`) -> lands at `dw_div` (`word 92`)
  set kL := if sub < c00 then 0 else if sub < c00 + c01 then 0 else 1
  set kR := if sub < c00 then 0 else if sub < c00 + c01 then 1 else 0
  set nR := if sub < c00 then d0R else if sub < c00 + c01 then d1R else d0R
  set sub' := if sub < c00 then sub else if sub < c00 + c01 then sub - c00 else sub - c00 - c01
  have hcase_bounds : kL ≤ 1 ∧ kR ≤ 1 ∧ kL + kR ≤ 1 ∧ 0 < nR ∧ nR < 2 ^ 63 ∧
      sub' < halfDp w spw h kL sL * nR := by
    by_cases h00 : sub < c00
    · simp only [kL, kR, nR, sub', h00, ↓reduceIte]
      have hd0R_pos : 0 < d0R := by by_contra hz; simp only [c00, show d0R = 0 by omega, Nat.mul_zero] at h00; omega
      exact ⟨by omega, by omega, by omega, hd0R_pos, hd0R_lt, h00⟩
    · by_cases h01 : sub < c00 + c01
      · simp only [kL, kR, nR, sub', h00, h01, ↓reduceIte]
        have hd1R_pos : 0 < d1R := by by_contra hz; simp only [c01, show d1R = 0 by omega, Nat.mul_zero] at h01; omega
        exact ⟨by omega, by omega, by omega, hd1R_pos, hd1R_lt, by change sub - c00 < c01; omega⟩
      · simp only [kL, kR, nR, sub', h00, h01, ↓reduceIte]
        have hd0R_pos : 0 < d0R := by by_contra hz; simp only [c10, show d0R = 0 by omega, Nat.mul_zero] at hsub_lt; omega
        exact ⟨by omega, by omega, by omega, hd0R_pos, hd0R_lt, by change sub - c00 - c01 < c10; omega⟩
  obtain ⟨hkL1, hkR1, hkLR1, hnR0, hnR63, hsub'_lt⟩ := hcase_bounds
  have hsub'_lt_64 : sub' < 2 ^ 64 * nR := by
    have h1 : halfDp w spw h kL sL < 2 ^ 63 := halfDp_lt_2p63 l hl h kL sL le_rfl
    have h2 : halfDp w spw h kL sL * nR ≤ 2 ^ 64 * nR := Nat.mul_le_mul_right nR (by omega)
    omega
  have hsub'_128 : sub' < 2 ^ 128 := by
    calc sub' < 2 ^ 64 * nR := hsub'_lt_64
      _ < 2 ^ 64 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_left hnR63 (by positivity)
      _ < 2 ^ 128 := by decide
  have hdiv_entry : ∃ (nC cC : Nat) (sDV : MachineState),
      Steps image sDB nC cC sDV ∧ nC ≤ 25 ∧ cC ≤ 35 ∧
      sDV.pc = bBase + BitVec.ofNat 64 (4 * 92) ∧
      sDV.getReg .x10 = BitVec.ofNat 64 kL ∧
      sDV.getReg .x16 = BitVec.ofNat 64 kR ∧
      sDV.getReg .x13 = BitVec.ofNat 64 nR ∧
      sDV.getReg .x9  = BitVec.ofNat 64 (sub' % 2 ^ 64) ∧
      sDV.getReg .x18 = BitVec.ofNat 64 (sub' / 2 ^ 64) ∧
      RegsPreserved [.x9, .x10, .x13, .x16, .x18, .x29, .x30, .x31] sDB sDV ∧
      (∀ a, sDV.getMem a = sDB.getMem a) := by
    -- Dispatch `sub < c00` -> word 85 (`dw_c00`) vs word 68 (`dw_try_c01`)
    have hult00_hi : BitVec.ult (BitVec.ofNat 64 (sub / 2 ^ 64)) (BitVec.ofNat 64 (c00 / 2 ^ 64)) =
        decide (sub / 2 ^ 64 < c00 / 2 ^ 64) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hstep00 : ∃ (n0 : Nat) (s0 : MachineState),
        Steps image sDB n0 n0 s0 ∧ n0 ≤ 2 ∧
        s0.pc = (if sub < c00 then bBase + BitVec.ofNat 64 (4 * 85) else bBase + BitVec.ofNat 64 (4 * 68)) ∧
        RegsPreserved [] sDB s0 ∧ (∀ a, s0.getMem a = sDB.getMem a) := by
      by_cases hhi : sub / 2 ^ 64 < c00 / 2 ^ 64
      · have hsDB_pc : sDB.pc = bBase + BitVec.ofNat 64 (4 * 85) := by
          simp only [sDB, SymState.toState_pc, dwbSymDpB.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hsDA_t0, hsDA_t1, hsDA_s2, hsDA_s7, hsDA_s10, hidxR, BitVec.add_zero, hmDA_d0R,
            rv64_mulhu_ofNat d0L d0R (by omega) (by omega), show d0L * d0R = c00 from rfl,
            hult00_hi, hhi, decide_true, ↓reduceIte]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 57)) 0x70#64
          rwa [show BitVec.ofNat 64 (4 * 57) + 0x70#64 = BitVec.ofNat 64 (4 * 85) by decide] at hrel
        exact ⟨0, sDB, Steps.refl _, by omega, by rw [if_pos (by omega)]; exact hsDB_pc, RegsPreserved.refl _ _, fun _ => rfl⟩
      · have hsDB_pc : sDB.pc = bBase + BitVec.ofNat 64 (4 * 66) := by
          simp only [sDB, SymState.toState_pc, dwbSymDpB.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hsDA_t0, hsDA_t1, hsDA_s2, hsDA_s7, hsDA_s10, hidxR, BitVec.add_zero, hmDA_d0R,
            rv64_mulhu_ofNat d0L d0R (by omega) (by omega), show d0L * d0R = c00 from rfl,
            hult00_hi, hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 57)) 0x24#64
          rwa [show BitVec.ofNat 64 (4 * 57) + 0x24#64 = BitVec.ofNat 64 (4 * 66) by decide] at hrel
        have hstNe := symRun_reloc dwbSymC00Ne dwbIndepC00Ne hsubC00Ne sDB hsDB_pc trivial
        set sN := dwbSymC00Ne.res.st.toState sDB (dwbSymC00Ne.res.pc.eval sDB + (bBase + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
        have hregN : RegsPreserved [] sDB sN := SymState.regsPreserved dwbPresC00Ne sDB _
        have hmemN : ∀ a, sN.getMem a = sDB.getMem a := SymState.memEq_of_nil dwbMemC00Ne sDB _
        have hsDB_s2 : sDB.getReg .x18 = BitVec.ofNat 64 (sub / 2 ^ 64) := (hregDB .x18 (by decide)).trans hsDA_s2
        by_cases hheq : sub / 2 ^ 64 = c00 / 2 ^ 64
        · have hsN_pc : sN.pc = bBase + BitVec.ofNat 64 (4 * 67) := by
            simp only [sN, SymState.toState_pc, dwbSymC00Ne.res, E.eval, CmpOp.eval, hsDB_s2, hsDB_t5,
              hheq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 66)) 4#64
            rwa [show BitVec.ofNat 64 (4 * 66) + 4#64 = BitVec.ofNat 64 (4 * 67) by decide] at hrel
          have hstLo := symRun_reloc dwbSymC00Lo dwbIndepC00Lo hsubC00Lo sN hsN_pc trivial
          set sL0 := dwbSymC00Lo.res.st.toState sN (dwbSymC00Lo.res.pc.eval sN + (bBase + BitVec.ofNat 64 (4 * 67) - 0x1000#64))
          have hregL0 : RegsPreserved [] sDB sL0 := hregN.trans (SymState.regsPreserved dwbPresC00Lo sN _) (by simp) (by simp)
          have hmemL0 : ∀ a, sL0.getMem a = sDB.getMem a := fun a => (SymState.memEq_of_nil dwbMemC00Lo sN _ a).trans (hmemN a)
          have hsN_s1 : sN.getReg .x9 = BitVec.ofNat 64 (sub % 2 ^ 64) := (hregN .x9 (by simp)).trans ((hregDB .x9 (by decide)).trans hsDA_s1)
          have hsN_t4 : sN.getReg .x29 = BitVec.ofNat 64 (c00 % 2 ^ 64) := (hregN .x29 (by simp)).trans hsDB_t4
          have hult00_lo : BitVec.ult (BitVec.ofNat 64 (sub % 2 ^ 64)) (BitVec.ofNat 64 (c00 % 2 ^ 64)) =
              decide (sub % 2 ^ 64 < c00 % 2 ^ 64) := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
          by_cases hlo : sub % 2 ^ 64 < c00 % 2 ^ 64
          · have hsL0_pc : sL0.pc = bBase + BitVec.ofNat 64 (4 * 85) := by
              simp only [sL0, SymState.toState_pc, dwbSymC00Lo.res, E.eval, CmpOp.eval, hsN_s1, hsN_t4,
                hult00_lo, hlo, decide_true, ↓reduceIte]
              have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 67)) 0x48#64
              rwa [show BitVec.ofNat 64 (4 * 67) + 0x48#64 = BitVec.ofNat 64 (4 * 85) by decide] at hrel
            refine ⟨2, sL0, Steps.of_eq (hstNe.trans hstLo) (by simp only [dwbSymC00Ne.res, dwbSymC00Lo.res])
                (by simp only [dwbSymC00Ne.res, dwbSymC00Lo.res]), le_rfl, by rw [if_pos (by omega)]; exact hsL0_pc, hregL0, hmemL0⟩
          · have hsL0_pc : sL0.pc = bBase + BitVec.ofNat 64 (4 * 68) := by
              simp only [sL0, SymState.toState_pc, dwbSymC00Lo.res, E.eval, CmpOp.eval, hsN_s1, hsN_t4,
                hult00_lo, hlo, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 67)) 4#64
              rwa [show BitVec.ofNat 64 (4 * 67) + 4#64 = BitVec.ofNat 64 (4 * 68) by decide] at hrel
            refine ⟨2, sL0, Steps.of_eq (hstNe.trans hstLo) (by simp only [dwbSymC00Ne.res, dwbSymC00Lo.res])
                (by simp only [dwbSymC00Ne.res, dwbSymC00Lo.res]), le_rfl, by rw [if_neg (by omega)]; exact hsL0_pc, hregL0, hmemL0⟩
        · have hne_hi : (BitVec.ofNat 64 (sub / 2 ^ 64) != BitVec.ofNat 64 (c00 / 2 ^ 64)) = true := by
            rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hheq h1
          have hsN_pc : sN.pc = bBase + BitVec.ofNat 64 (4 * 68) := by
            simp only [sN, SymState.toState_pc, dwbSymC00Ne.res, E.eval, CmpOp.eval, hsDB_s2, hsDB_t5, hne_hi, ↓reduceIte]
            have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 66)) 8#64
            rwa [show BitVec.ofNat 64 (4 * 66) + 8#64 = BitVec.ofNat 64 (4 * 68) by decide] at hrel
          refine ⟨1, sN, Steps.of_eq hstNe (by simp only [dwbSymC00Ne.res]) (by simp only [dwbSymC00Ne.res]),
            by omega, by rw [if_neg (by omega)]; exact hsN_pc, hregN, hmemN⟩
    obtain ⟨n0, s0, hst0, hn0, hs0_pc, hreg0, hmem0⟩ := hstep00
    by_cases h00 : sub < c00
    · -- Branch `dw_c00` (4 steps/cycles)
      have hs0_pc' : s0.pc = bBase + BitVec.ofNat 64 (4 * 85) := by rw [hs0_pc, if_pos h00]
      have hst00 := symRun_reloc dwbSymC00 dwbIndepC00 hsubC00 s0 hs0_pc' trivial
      set sDV := dwbSymC00.res.st.toState s0 (dwbSymC00.res.pc.eval s0 + (bBase + BitVec.ofNat 64 (4 * 85) - 0x1000#64))
      have hregDV : RegsPreserved [.x10, .x13, .x16] s0 sDV := SymState.regsPreserved dwbPresC00 s0 _
      have hsDV_pc : sDV.pc = bBase + BitVec.ofNat 64 (4 * 92) := by
        simp only [sDV, SymState.toState_pc, dwbSymC00.res, E.eval]
        have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 85)) 0x1c#64
        rwa [show BitVec.ofNat 64 (4 * 85) + 0x1c#64 = BitVec.ofNat 64 (4 * 92) by decide] at hrel
      refine ⟨_, _, sDV, hst0.trans hst00,
        by simp only [dwbSymC00.res]; omega, by simp only [dwbSymC00.res]; omega, hsDV_pc,
        by simp only [kL, h00, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC00.res, RegFile.get, E.eval],
        by simp only [kR, h00, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC00.res, RegFile.get, E.eval],
        by simp only [nR, h00, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC00.res, RegFile.get, E.eval, BinOp.eval,
             (hreg0 .x7 (by simp)).trans hsDB_t2, BitVec.add_zero],
        by simp only [sub', h00, ↓reduceIte]; exact (hregDV .x9 (by decide)).trans ((hreg0 .x9 (by simp)).trans ((hregDB .x9 (by decide)).trans hsDA_s1)),
        by simp only [sub', h00, ↓reduceIte]; exact (hregDV .x18 (by decide)).trans ((hreg0 .x18 (by simp)).trans ((hregDB .x18 (by decide)).trans hsDA_s2)),
        hreg0.trans hregDV (by simp) (by decide),
        fun a => (SymState.memEq_of_nil dwbMemC00 s0 _ a).trans (hmem0 a)⟩
    · -- Branch `dw_try_c01` (`68..75`, 7 steps, 9 cycles)
      have hs0_pc' : s0.pc = bBase + BitVec.ofNat 64 (4 * 68) := by rw [hs0_pc, if_neg h00]
      have hstT01 := symRun_reloc dwbSymTry01 dwbIndepTry01 hsubTry01 s0 hs0_pc' trivial
      set sT := dwbSymTry01.res.st.toState s0 (dwbSymTry01.res.pc.eval s0 + (bBase + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
      have hregT : RegsPreserved [.x9, .x18, .x29, .x30, .x31] s0 sT := SymState.regsPreserved dwbPresTry01 s0 _
      have hmemT : ∀ a, sT.getMem a = sDB.getMem a := fun a => (SymState.memEq_of_nil dwbMemTry01 s0 _ a).trans (hmem0 a)
      set sub1 := sub - c00
      have hsub1_128 : sub1 < 2 ^ 128 := by omega
      have hs0_s1 : s0.getReg .x9 = BitVec.ofNat 64 (sub % 2 ^ 64) := (hreg0 .x9 (by simp)).trans ((hregDB .x9 (by decide)).trans hsDA_s1)
      have hs0_s2 : s0.getReg .x18 = BitVec.ofNat 64 (sub / 2 ^ 64) := (hreg0 .x18 (by simp)).trans ((hregDB .x18 (by decide)).trans hsDA_s2)
      have hs0_t1 : s0.getReg .x6 = BitVec.ofNat 64 d0L := (hreg0 .x6 (by simp)).trans ((hregDB .x6 (by decide)).trans hsDA_t1)
      have hs0_t3 : s0.getReg .x28 = BitVec.ofNat 64 d1R := (hreg0 .x28 (by simp)).trans hsDB_t3
      have hs0_t4 : s0.getReg .x29 = BitVec.ofNat 64 (c00 % 2 ^ 64) := (hreg0 .x29 (by simp)).trans hsDB_t4
      have hs0_t5 : s0.getReg .x30 = BitVec.ofNat 64 (c00 / 2 ^ 64) := (hreg0 .x30 (by simp)).trans hsDB_t5
      have hsT_s1 : sT.getReg .x9 = BitVec.ofNat 64 (sub1 % 2 ^ 64) := by
        simp only [sT, SymState.toState_getReg, dwbSymTry01.res, RegFile.get, E.eval, BinOp.eval, hs0_s1, hs0_t4]
        exact bv_sub128_lo sub c00 (by omega)
      have hsT_s2 : sT.getReg .x18 = BitVec.ofNat 64 (sub1 / 2 ^ 64) := by
        simp only [sT, SymState.toState_getReg, dwbSymTry01.res, RegFile.get, E.eval, BinOp.eval, hs0_s1, hs0_s2, hs0_t4, hs0_t5]
        exact bv_sub128_hi sub c00 (by omega) hsub128
      have hsT_t4 : sT.getReg .x29 = BitVec.ofNat 64 (c01 % 2 ^ 64) := by
        simp only [sT, SymState.toState_getReg, dwbSymTry01.res, RegFile.get, E.eval, BinOp.eval, hs0_t1, hs0_t3, ← BitVec.ofNat_mul]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, c01]
      have hsT_t5 : sT.getReg .x30 = BitVec.ofNat 64 (c01 / 2 ^ 64) := by
        simp only [sT, SymState.toState_getReg, dwbSymTry01.res, RegFile.get, E.eval, BinOp.eval, hs0_t1, hs0_t3]
        exact rv64_mulhu_ofNat d0L d1R (by omega) (by omega)
      have hult01_hi : BitVec.ult (BitVec.ofNat 64 (sub1 / 2 ^ 64)) (BitVec.ofNat 64 (c01 / 2 ^ 64)) =
          decide (sub1 / 2 ^ 64 < c01 / 2 ^ 64) := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      have hsub1_hi_eq : BitVec.ofNat 64 (sub / 2 ^ 64) - BitVec.ofNat 64 (c00 / 2 ^ 64) -
          (if (BitVec.ofNat 64 (sub % 2 ^ 64)).ult (BitVec.ofNat 64 (c00 % 2 ^ 64)) = true then (1 : Word) else 0) =
          BitVec.ofNat 64 (sub1 / 2 ^ 64) :=
        bv_sub128_hi sub c00 (by omega) hsub128
      have hstep01 : ∃ (n1 : Nat) (s1 : MachineState),
          Steps image sT n1 n1 s1 ∧ n1 ≤ 2 ∧
          s1.pc = (if sub1 < c01 then bBase + BitVec.ofNat 64 (4 * 89) else bBase + BitVec.ofNat 64 (4 * 77)) ∧
          RegsPreserved [] sT s1 ∧ (∀ a, s1.getMem a = sT.getMem a) := by
        by_cases hhi : sub1 / 2 ^ 64 < c01 / 2 ^ 64
        · have hsT_pc : sT.pc = bBase + BitVec.ofNat 64 (4 * 89) := by
            simp only [sT, SymState.toState_pc, dwbSymTry01.res, E.eval, BinOp.eval, CmpOp.eval,
              hs0_s1, hs0_s2, hs0_t1, hs0_t3, hs0_t4, hs0_t5,
              hsub1_hi_eq,
              rv64_mulhu_ofNat d0L d1R (by omega) (by omega), show d0L * d1R = c01 from rfl,
              hult01_hi, hhi, decide_true, ↓reduceIte]
            have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 68)) 0x54#64
            rwa [show BitVec.ofNat 64 (4 * 68) + 0x54#64 = BitVec.ofNat 64 (4 * 89) by decide] at hrel
          exact ⟨0, sT, Steps.refl _, by omega, by rw [if_pos (by omega)]; exact hsT_pc, RegsPreserved.refl _ _, fun _ => rfl⟩
        · have hsT_pc : sT.pc = bBase + BitVec.ofNat 64 (4 * 75) := by
            simp only [sT, SymState.toState_pc, dwbSymTry01.res, E.eval, BinOp.eval, CmpOp.eval,
              hs0_s1, hs0_s2, hs0_t1, hs0_t3, hs0_t4, hs0_t5,
              hsub1_hi_eq,
              rv64_mulhu_ofNat d0L d1R (by omega) (by omega), show d0L * d1R = c01 from rfl,
              hult01_hi, hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 68)) 0x1c#64
            rwa [show BitVec.ofNat 64 (4 * 68) + 0x1c#64 = BitVec.ofNat 64 (4 * 75) by decide] at hrel
          have hstNe := symRun_reloc dwbSymC01Ne dwbIndepC01Ne hsubC01Ne sT hsT_pc trivial
          set sN := dwbSymC01Ne.res.st.toState sT (dwbSymC01Ne.res.pc.eval sT + (bBase + BitVec.ofNat 64 (4 * 75) - 0x1000#64))
          have hregN : RegsPreserved [] sT sN := SymState.regsPreserved dwbPresC01Ne sT _
          have hmemN : ∀ a, sN.getMem a = sT.getMem a := SymState.memEq_of_nil dwbMemC01Ne sT _
          by_cases hheq : sub1 / 2 ^ 64 = c01 / 2 ^ 64
          · have hsN_pc : sN.pc = bBase + BitVec.ofNat 64 (4 * 76) := by
              simp only [sN, SymState.toState_pc, dwbSymC01Ne.res, E.eval, CmpOp.eval, hsT_s2, hsT_t5,
                hheq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 75)) 4#64
              rwa [show BitVec.ofNat 64 (4 * 75) + 4#64 = BitVec.ofNat 64 (4 * 76) by decide] at hrel
            have hstLo := symRun_reloc dwbSymC01Lo dwbIndepC01Lo hsubC01Lo sN hsN_pc trivial
            set sL1 := dwbSymC01Lo.res.st.toState sN (dwbSymC01Lo.res.pc.eval sN + (bBase + BitVec.ofNat 64 (4 * 76) - 0x1000#64))
            have hregL1 : RegsPreserved [] sT sL1 := hregN.trans (SymState.regsPreserved dwbPresC01Lo sN _) (by simp) (by simp)
            have hmemL1 : ∀ a, sL1.getMem a = sT.getMem a := fun a => (SymState.memEq_of_nil dwbMemC01Lo sN _ a).trans (hmemN a)
            have hsN_s1 : sN.getReg .x9 = BitVec.ofNat 64 (sub1 % 2 ^ 64) := (hregN .x9 (by simp)).trans hsT_s1
            have hsN_t4 : sN.getReg .x29 = BitVec.ofNat 64 (c01 % 2 ^ 64) := (hregN .x29 (by simp)).trans hsT_t4
            have hult01_lo : BitVec.ult (BitVec.ofNat 64 (sub1 % 2 ^ 64)) (BitVec.ofNat 64 (c01 % 2 ^ 64)) =
                decide (sub1 % 2 ^ 64 < c01 % 2 ^ 64) := by
              rw [BitVec.ult, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
            by_cases hlo : sub1 % 2 ^ 64 < c01 % 2 ^ 64
            · have hsL1_pc : sL1.pc = bBase + BitVec.ofNat 64 (4 * 89) := by
                simp only [sL1, SymState.toState_pc, dwbSymC01Lo.res, E.eval, CmpOp.eval, hsN_s1, hsN_t4,
                  hult01_lo, hlo, decide_true, ↓reduceIte]
                have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 76)) 0x34#64
                rwa [show BitVec.ofNat 64 (4 * 76) + 0x34#64 = BitVec.ofNat 64 (4 * 89) by decide] at hrel
              refine ⟨2, sL1, Steps.of_eq (hstNe.trans hstLo) (by simp only [dwbSymC01Ne.res, dwbSymC01Lo.res])
                  (by simp only [dwbSymC01Ne.res, dwbSymC01Lo.res]), le_rfl, by rw [if_pos (by omega)]; exact hsL1_pc, hregL1, hmemL1⟩
            · have hsL1_pc : sL1.pc = bBase + BitVec.ofNat 64 (4 * 77) := by
                simp only [sL1, SymState.toState_pc, dwbSymC01Lo.res, E.eval, CmpOp.eval, hsN_s1, hsN_t4,
                  hult01_lo, hlo, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 76)) 4#64
                rwa [show BitVec.ofNat 64 (4 * 76) + 4#64 = BitVec.ofNat 64 (4 * 77) by decide] at hrel
              refine ⟨2, sL1, Steps.of_eq (hstNe.trans hstLo) (by simp only [dwbSymC01Ne.res, dwbSymC01Lo.res])
                  (by simp only [dwbSymC01Ne.res, dwbSymC01Lo.res]), le_rfl, by rw [if_neg (by omega)]; exact hsL1_pc, hregL1, hmemL1⟩
          · have hne_hi : (BitVec.ofNat 64 (sub1 / 2 ^ 64) != BitVec.ofNat 64 (c01 / 2 ^ 64)) = true := by
              rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
              rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hheq h1
            have hsN_pc : sN.pc = bBase + BitVec.ofNat 64 (4 * 77) := by
              simp only [sN, SymState.toState_pc, dwbSymC01Ne.res, E.eval, CmpOp.eval, hsT_s2, hsT_t5, hne_hi, ↓reduceIte]
              have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 75)) 8#64
              rwa [show BitVec.ofNat 64 (4 * 75) + 8#64 = BitVec.ofNat 64 (4 * 77) by decide] at hrel
            refine ⟨1, sN, Steps.of_eq hstNe (by simp only [dwbSymC01Ne.res]) (by simp only [dwbSymC01Ne.res]),
              by omega, by rw [if_neg (by omega)]; exact hsN_pc, hregN, hmemN⟩
      obtain ⟨n1, s1, hst1, hn1, hs1_pc, hreg1, hmem1⟩ := hstep01
      have hreg_s1 : RegsPreserved [.x9, .x18, .x29, .x30, .x31] sDB s1 :=
        (hreg0.trans hregT (by simp) (fun _ h => h)).trans hreg1 (fun _ h => h) (by simp)
      have hmem_s1 : ∀ a, s1.getMem a = sDB.getMem a := fun a => (hmem1 a).trans (hmemT a)
      by_cases h01 : sub < c00 + c01
      · -- Branch `dw_c01` (`89..92`, 3 steps/cycles)
        have h01' : sub1 < c01 := by omega
        have hs1_pc' : s1.pc = bBase + BitVec.ofNat 64 (4 * 89) := by rw [hs1_pc, if_pos h01']
        have hst01 := symRun_reloc dwbSymC01 dwbIndepC01 hsubC01 s1 hs1_pc' trivial
        set sDV := dwbSymC01.res.st.toState s1 (dwbSymC01.res.pc.eval s1 + (bBase + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
        have hregDV : RegsPreserved [.x10, .x13, .x16] s1 sDV := SymState.regsPreserved dwbPresC01 s1 _
        have hsDV_pc : sDV.pc = bBase + BitVec.ofNat 64 (4 * 92) := by
          simp only [sDV, SymState.toState_pc, dwbSymC01.res, E.eval]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 89)) 0x0c#64
          rwa [show BitVec.ofNat 64 (4 * 89) + 0x0c#64 = BitVec.ofNat 64 (4 * 92) by decide] at hrel
        refine ⟨_, _, sDV, ((hst0.trans hstT01).trans hst1).trans hst01,
          by simp only [dwbSymTry01.res, dwbSymC01.res]; omega,
          by simp only [dwbSymTry01.res, dwbSymC01.res]; omega,
          hsDV_pc,
          by simp only [kL, h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC01.res, RegFile.get, E.eval],
          by simp only [kR, h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC01.res, RegFile.get, E.eval],
          by simp only [nR, h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC01.res, RegFile.get, E.eval, BinOp.eval,
               (hreg_s1 .x28 (by decide)).trans hsDB_t3, BitVec.add_zero],
          by simp only [sub', h00, h01, ↓reduceIte]; exact (hregDV .x9 (by decide)).trans ((hreg1 .x9 (by simp)).trans hsT_s1),
          by simp only [sub', h00, h01, ↓reduceIte]; exact (hregDV .x18 (by decide)).trans ((hreg1 .x18 (by simp)).trans hsT_s2),
          hreg_s1.trans hregDV (by decide) (by decide),
          fun a => (SymState.memEq_of_nil dwbMemC01 s1 _ a).trans (hmem_s1 a)⟩
      · -- Branch `dw_c10` (`77..85`, 8 steps/cycles)
        have h01' : ¬ (sub1 < c01) := by omega
        have hs1_pc' : s1.pc = bBase + BitVec.ofNat 64 (4 * 77) := by rw [hs1_pc, if_neg h01']
        have hst10 := symRun_reloc dwbSymC10 dwbIndepC10 hsubC10 s1 hs1_pc' trivial
        set sDV := dwbSymC10.res.st.toState s1 (dwbSymC10.res.pc.eval s1 + (bBase + BitVec.ofNat 64 (4 * 77) - 0x1000#64))
        have hregDV : RegsPreserved [.x9, .x10, .x13, .x16, .x18, .x31] s1 sDV := SymState.regsPreserved dwbPresC10 s1 _
        have hsDV_pc : sDV.pc = bBase + BitVec.ofNat 64 (4 * 92) := by
          simp only [sDV, SymState.toState_pc, dwbSymC10.res, E.eval]
          have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 77)) 0x3c#64
          rwa [show BitVec.ofNat 64 (4 * 77) + 0x3c#64 = BitVec.ofNat 64 (4 * 92) by decide] at hrel
        refine ⟨_, _, sDV, ((hst0.trans hstT01).trans hst1).trans hst10,
          by simp only [dwbSymTry01.res, dwbSymC10.res]; omega,
          by simp only [dwbSymTry01.res, dwbSymC10.res]; omega,
          hsDV_pc,
          by simp only [kL, h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC10.res, RegFile.get, E.eval],
          by simp only [kR, h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC10.res, RegFile.get, E.eval],
          by simp only [nR, h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC10.res, RegFile.get, E.eval, BinOp.eval,
               (hreg_s1 .x7 (by decide)).trans hsDB_t2, BitVec.add_zero],
          by simp only [sub', h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC10.res, RegFile.get, E.eval, BinOp.eval,
               (hreg1 .x9 (by simp)).trans hsT_s1, (hreg1 .x29 (by simp)).trans hsT_t4]
             exact bv_sub128_lo sub1 c01 (by omega),
          by simp only [sub', h00, h01, ↓reduceIte, sDV, SymState.toState_getReg, dwbSymC10.res, RegFile.get, E.eval, BinOp.eval,
               (hreg1 .x9 (by simp)).trans hsT_s1, (hreg1 .x18 (by simp)).trans hsT_s2,
               (hreg1 .x29 (by simp)).trans hsT_t4, (hreg1 .x30 (by simp)).trans hsT_t5]
             exact bv_sub128_hi sub1 c01 (by omega) hsub1_128,
          hreg_s1.trans hregDV (by decide) (by decide),
          fun a => (SymState.memEq_of_nil dwbMemC10 s1 _ a).trans (hmem_s1 a)⟩
  obtain ⟨nC, cC, sDV, hstC, hnC, hcC, hsDV_pc, hsDV_a0, hsDV_a6, hsDV_a3, hsDV_s1, hsDV_s2, hregC, hmemC⟩ := hdiv_entry
  have hmemDV : ∀ a, sDV.getMem a = sS2.getMem a := fun a => (hmemC a).trans (hmemDB a)
  -- 7. DivIni (`92..95`, 3 steps) + DivLoop (`95..104`, ≤ 576 steps)
  have hstDI := symRun_reloc dwbSymDivIni dwbIndepDivIni hsubDivIni sDV hsDV_pc trivial
  set sDI := dwbSymDivIni.res.st.toState sDV (dwbSymDivIni.res.pc.eval sDV + (bBase + BitVec.ofNat 64 (4 * 92) - 0x1000#64))
  have hregDI : RegsPreserved [.x5, .x6, .x7] sDV sDI := SymState.regsPreserved dwbPresDivIni sDV _
  have hmemDI : ∀ a, sDI.getMem a = sS2.getMem a := fun a => (SymState.memEq_of_nil dwbMemDivIni sDV _ a).trans (hmemDV a)
  have hsDI_pc : sDI.pc = bBase + BitVec.ofNat 64 (4 * 95) := by
    simp only [sDI, SymState.toState_pc, dwbSymDivIni.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 92)) 0x0c#64
    rwa [show BitVec.ofNat 64 (4 * 92) + 0x0c#64 = BitVec.ofNat 64 (4 * 95) by decide] at hrel
  have hsub'_div64 : sub' / 2 ^ 64 < nR := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [Nat.mul_comm nR]; exact hsub'_lt_64)
  have hsDI_t0 : sDI.getReg .x5 = BitVec.ofNat 64 ((sub' / 2 ^ 64) % nR) := by
    rw [Nat.mod_eq_of_lt hsub'_div64]
    simp only [sDI, SymState.toState_getReg, dwbSymDivIni.res, RegFile.get, E.eval, BinOp.eval, hsDV_s2, BitVec.add_zero]
  have hsDI_t1 : sDI.getReg .x6 = BitVec.ofNat 64 ((sub' % 2 ^ 64) * 2 ^ (64 - 64) + (sub' / 2 ^ 64) / nR) := by
    rw [Nat.sub_self, pow_zero, Nat.mul_one, Nat.div_eq_of_lt hsub'_div64, Nat.add_zero]
    simp only [sDI, SymState.toState_getReg, dwbSymDivIni.res, RegFile.get, E.eval, BinOp.eval, hsDV_s1, BitVec.add_zero]
  have hsDI_t2 : sDI.getReg .x7 = BitVec.ofNat 64 64 := by
    simp only [sDI, SymState.toState_getReg, dwbSymDivIni.res, RegFile.get, E.eval]
  obtain ⟨nDiv, sD, hstDiv, hnDiv, hsD_pc, hsD_t0, hsD_t1, hregDiv, hmemDiv⟩ :=
    dwb_div_loop hcode sub' nR hnR0 hnR63 hsub'_lt_64 64 sDI (by decide) le_rfl hsDI_pc
      hsDI_t0 hsDI_t1 hsDI_t2 ((hregDI .x13 (by decide)).trans hsDV_a3)
  set rL := sub' / nR
  set rR := sub' % nR
  have hrL_lt : rL < halfDp w spw h kL sL := (Nat.div_lt_iff_lt_mul hnR0).mpr hsub'_lt
  have hrR_lt : rR < halfDp w spw h kR sR := by
    have hmod := Nat.mod_lt sub' hnR0
    by_cases h00 : sub < c00
    · simp only [rR, kR, nR, h00, ↓reduceIte] at hmod ⊢; exact hmod
    · by_cases h01 : sub < c00 + c01
      · simp only [rR, kR, nR, h00, h01, ↓reduceIte] at hmod ⊢; exact hmod
      · simp only [rR, kR, nR, h00, h01, ↓reduceIte] at hmod ⊢; exact hmod
  have hmemDD : ∀ a, sD.getMem a = sS2.getMem a := fun a => (hmemDiv a).trans (hmemDI a)
  -- Collect invariant registers still intact in `sD`: `sp = sp1`, `s0`, `s3 = pay`, `s6 = sL`, `s7 = sR`, `s8 = h`, `s9 = V+1`, `s10 = dp0`, `s11 = dp1`, `a0 = kL`, `a6 = kR`
  have hreg_I_to_D : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x13, .x16, .x18, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31] sI sD :=
    (((((hregBs.trans hregU (by decide) (by decide)).trans hregDA (fun _ h => h) (by decide)).trans
        hregDB (fun _ h => h) (by decide)).trans hregC (fun _ h => h) (by decide)).trans
      hregDI (fun _ h => h) (by decide)).trans hregDiv (fun _ h => h) (by decide)
  have hreg_DA_to_D : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x13, .x16, .x18, .x28, .x29, .x30, .x31] sDA sD :=
    ((hregDB.trans hregC (by decide) (by decide)).trans hregDI (fun _ h => h) (by decide)).trans hregDiv (fun _ h => h) (by decide)
  have hreg_DV_to_D : RegsPreserved [.x5, .x6, .x7, .x28] sDV sD := hregDI.trans hregDiv (by decide) (by decide)
  -- 8. Call1 prep (`104..112`, 8 steps) + `jal ra, dw_unrank_half` (`112`, 1 step) + `dwUnrankHalf_spec` (left half)
  have hstC1 := symRun_reloc dwbSymCall1 dwbIndepCall1 hsubCall1 sD hsD_pc trivial
  set sC1 := dwbSymCall1.res.st.toState sD (dwbSymCall1.res.pc.eval sD + (bBase + BitVec.ofNat 64 (4 * 104) - 0x1000#64))
  have hregC1 : RegsPreserved [.x9, .x11, .x12, .x13, .x17, .x18, .x21] sD sC1 := SymState.regsPreserved dwbPresCall1 sD _
  have hmemC1 : ∀ a, sC1.getMem a = sS2.getMem a := fun a => (SymState.memEq_of_nil dwbMemCall1 sD _ a).trans (hmemDD a)
  have hsC1_pc : sC1.pc = bBase + BitVec.ofNat 64 (4 * 112) := by
    simp only [sC1, SymState.toState_pc, dwbSymCall1.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 104)) 0x20#64
    rwa [show BitVec.ofNat 64 (4 * 104) + 0x20#64 = BitVec.ofNat 64 (4 * 112) by decide] at hrel
  have hfetchJ1 : fetch image sC1 = some (.base (.JAL .x1 0x64#21)) := by
    rw [CodeAt.fetch_at hcode 112 0x064000ef#32 hjal1_code sC1 hsC1_pc, decode_jal_ra_112]
  have hstJ1 := Steps.of_jal_ra hfetchJ1
  set sJ1 := (sC1.setReg .x1 (sC1.pc + 4#64)).setPC (sC1.pc + signExtend21 0x64#21)
  have hsJ1_pc : sJ1.pc = bBase + BitVec.ofNat 64 (4 * 137) := by
    simp only [sJ1, pc_setPC, hsC1_pc]; exact bv_pc_add_jal bBase 112 0x64#21 137 (by decide)
  have hsJ1_ra : sJ1.getReg .x1 = bBase + BitVec.ofNat 64 (4 * 113) := by
    simp only [sJ1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hsC1_pc]
    exact bv_pc_add4 bBase 112
  have hregJ1 : RegsPreserved [.x1] sC1 sJ1 := fun r hr => by
    have hne : Reg.x1 ≠ r := fun heq => hr (by simp [← heq])
    simp only [sJ1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne sC1 .x1 r _ hne]
  have hmemJ1 : ∀ a, sJ1.getMem a = sS2.getMem a := fun a => by
    simp only [sJ1, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmemC1 a
  have htabJ1 : HtParamsTableAt sJ1 := by
    intro l' hl'; have horig := htabS2 l' hl'; simpa only [hmemJ1] using horig
  obtain ⟨nH1, cH1, sH1, hstH1, hnH1, hcH1, hsH1_pc, hsH1_a3, hsH1_a7, hsH1_bytes, _, hregH1, hmemH1⟩ :=
    dwUnrankHalf_spec huh l hl kL sL rL 0 0 hkL1 hsL_leV hrL_lt (by omega) (by decide) sJ1 hsJ1_pc htabJ1
      (hdpS2.of_getMem_eq fun a _ => hmemJ1 a)
      ((hregJ1 .x8 (by decide)).trans ((hregC1 .x8 (by decide)).trans ((hreg_I_to_D .x8 (by decide)).trans hsI_s0)))
      ((hregJ1 .x24 (by decide)).trans ((hregC1 .x24 (by decide)).trans ((hreg_DA_to_D .x24 (by decide)).trans hsDA_s8)))
      ((hregJ1 .x25 (by decide)).trans ((hregC1 .x25 (by decide)).trans ((hreg_DA_to_D .x25 (by decide)).trans hsDA_s9)))
      ((hregJ1 .x26 (by decide)).trans ((hregC1 .x26 (by decide)).trans ((hreg_DA_to_D .x26 (by decide)).trans hsDA_s10)))
      ((hregJ1 .x27 (by decide)).trans ((hregC1 .x27 (by decide)).trans ((hreg_DA_to_D .x27 (by decide)).trans hsDA_s11)))
      ((hregJ1 .x10 (by decide)).trans ((hregC1 .x10 (by decide)).trans ((hreg_DV_to_D .x10 (by decide)).trans hsDV_a0)))
      ((hregJ1 .x11 (by decide)).trans (by simp only [sC1, SymState.toState_getReg, dwbSymCall1.res, RegFile.get, E.eval, BinOp.eval, (hreg_DA_to_D .x22 (by decide)).trans ((hregDA .x22 (by decide)).trans hsU_s6), BitVec.add_zero]))
      ((hregJ1 .x12 (by decide)).trans (by simp only [sC1, SymState.toState_getReg, dwbSymCall1.res, RegFile.get, E.eval, BinOp.eval, hsD_t1, BitVec.add_zero]))
      ((hregJ1 .x13 (by decide)).trans (by simp only [sC1, SymState.toState_getReg, dwbSymCall1.res, RegFile.get, E.eval, BinOp.eval]; rfl))
      ((hregJ1 .x17 (by decide)).trans (by simp only [sC1, SymState.toState_getReg, dwbSymCall1.res, RegFile.get, E.eval]))
  set dsL := unrankHalf w spw h kL sL rL
  have hBase_even : (bBase + BitVec.ofNat 64 (4 * 113)) &&& ~~~1#64 = bBase + BitVec.ofNat 64 (4 * 113) :=
    bv_even_and_not1 bBase hcode.2.1 113
  have hsH1_pc' : sH1.pc = bBase + BitVec.ofNat 64 (4 * 113) := by rw [hsH1_pc, hsJ1_ra, hBase_even]
  -- 9. Call2 prep (`113..116`, 3 steps) + `jal ra, dw_unrank_half` (`116`, 1 step) + `dwUnrankHalf_spec` (right half)
  have hstC2 := symRun_reloc dwbSymCall2 dwbIndepCall2 hsubCall2 sH1 hsH1_pc' trivial
  set sC2 := dwbSymCall2.res.st.toState sH1 (dwbSymCall2.res.pc.eval sH1 + (bBase + BitVec.ofNat 64 (4 * 113) - 0x1000#64))
  have hregC2 : RegsPreserved [.x10, .x11, .x12] sH1 sC2 := SymState.regsPreserved dwbPresCall2 sH1 _
  have hmemC2 : ∀ a, sC2.getMem a = sH1.getMem a := SymState.memEq_of_nil dwbMemCall2 sH1 _
  have hsC2_pc : sC2.pc = bBase + BitVec.ofNat 64 (4 * 116) := by
    simp only [sC2, SymState.toState_pc, dwbSymCall2.res, E.eval]
    have hrel := bv_reloc_pc bBase (BitVec.ofNat 64 (4 * 113)) 0x0c#64
    rwa [show BitVec.ofNat 64 (4 * 113) + 0x0c#64 = BitVec.ofNat 64 (4 * 116) by decide] at hrel
  have hfetchJ2 : fetch image sC2 = some (.base (.JAL .x1 0x54#21)) := by
    rw [CodeAt.fetch_at hcode 116 0x054000ef#32 hjal2_code sC2 hsC2_pc, decode_jal_ra_116]
  have hstJ2 := Steps.of_jal_ra hfetchJ2
  set sJ2 := (sC2.setReg .x1 (sC2.pc + 4#64)).setPC (sC2.pc + signExtend21 0x54#21)
  have hsJ2_pc : sJ2.pc = bBase + BitVec.ofNat 64 (4 * 137) := by
    simp only [sJ2, pc_setPC, hsC2_pc]; exact bv_pc_add_jal bBase 116 0x54#21 137 (by decide)
  have hsJ2_ra : sJ2.getReg .x1 = bBase + BitVec.ofNat 64 (4 * 117) := by
    simp only [sJ2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hsC2_pc]
    exact bv_pc_add4 bBase 116
  have hregJ2 : RegsPreserved [.x1] sC2 sJ2 := fun r hr => by
    have hne : Reg.x1 ≠ r := fun heq => hr (by simp [← heq])
    simp only [sJ2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne sC2 .x1 r _ hne]
  have hmemJ2_out : MemEqOutside dwDigitsMem sS2 sJ2 := fun a ha => by
    simp only [sJ2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemC2]
    exact (hmemH1 a ha).trans (hmemJ1 a)
  have htabJ2 : HtParamsTableAt sJ2 := by
    intro l' hl'
    have hmeq : ∀ off, off < 128 → sJ2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l') + BitVec.ofNat 64 off) =
        sS2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l') + BitVec.ofNat 64 off) := fun off hoff =>
      hmemJ2_out _ (fun rng hrng => by
        simp only [dwDigitsMem, List.mem_singleton] at hrng; subst hrng
        rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hmeq0 : sJ2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l')) =
        sS2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l')) := by
      simpa [BitVec.add_zero] using hmeq 0 (by decide)
    have horig := htabS2 l' hl'
    simpa only [hmeq0, hmeq 8 (by decide), hmeq 16 (by decide), hmeq 24 (by decide),
      hmeq 32 (by decide), hmeq 40 (by decide), hmeq 48 (by decide), hmeq 56 (by decide),
      hmeq 64 (by decide), hmeq 72 (by decide), hmeq 80 (by decide), hmeq 88 (by decide),
      hmeq 96 (by decide), hmeq 104 (by decide), hmeq 112 (by decide)] using horig
  have hlastL_lt : lastHitList spw 0 0 dsL < 24 := by
    have hlenL : dsL.length = h := (unrankHalf_spec w spw h kL sL rL hkL1 hrL_lt).1
    have haux : ∀ (xs : List Nat) (off acc : Nat), acc < 24 → off + xs.length ≤ 24 → lastHitList spw off acc xs < 24 := by
      intro xs; induction xs with
      | nil => intro _ _ h _; exact h
      | cons x rest ihr =>
        intro off acc ha ho; simp only [lastHitList, List.length_cons] at ho ⊢
        exact ihr (off + 1) _ (by split_ifs <;> omega) (by omega)
    exact haux dsL 0 0 (by decide) (by omega)
  have hsH1_s5 : sH1.getReg .x21 = BitVec.ofNat 64 kR :=
    (hregH1 .x21 (by decide)).trans ((hregJ1 .x21 (by decide)).trans (by
      simp only [sC1, SymState.toState_getReg, dwbSymCall1.res, RegFile.get, E.eval, BinOp.eval,
        (hreg_DV_to_D .x16 (by decide)).trans hsDV_a6, BitVec.add_zero]))
  have hsH1_s2 : sH1.getReg .x18 = BitVec.ofNat 64 rR :=
    (hregH1 .x18 (by decide)).trans ((hregJ1 .x18 (by decide)).trans (by
      simp only [sC1, SymState.toState_getReg, dwbSymCall1.res, RegFile.get, E.eval, BinOp.eval, hsD_t0, BitVec.add_zero]))
  have hsH1_s7 : sH1.getReg .x23 = BitVec.ofNat 64 sR :=
    (hregH1 .x23 (by decide)).trans ((hregJ1 .x23 (by decide)).trans ((hregC1 .x23 (by decide)).trans
      ((hreg_DA_to_D .x23 (by decide)).trans hsDA_s7)))
  obtain ⟨nH2, cH2, sH2, hstH2, hnH2, hcH2, hsH2_pc, _, hsH2_a7, hsH2_bytes, hsH2_prev, hregH2, hmemH2⟩ :=
    dwUnrankHalf_spec huh l hl kR sR rR h (lastHitList spw 0 0 dsL) hkR1 (by omega) hrR_lt (by omega) hlastL_lt
      sJ2 hsJ2_pc htabJ2 (hdpS2.of_memEqOutside hmemJ2_out (by intro r hr; simp [dwDigitsMem] at hr; rw [hr]; decide))
      ((hregJ2 .x8 (by decide)).trans ((hregC2 .x8 (by decide)).trans ((hregH1 .x8 (by decide)).trans
        ((hregJ1 .x8 (by decide)).trans ((hregC1 .x8 (by decide)).trans ((hreg_I_to_D .x8 (by decide)).trans hsI_s0))))))
      ((hregJ2 .x24 (by decide)).trans ((hregC2 .x24 (by decide)).trans ((hregH1 .x24 (by decide)).trans
        ((hregJ1 .x24 (by decide)).trans ((hregC1 .x24 (by decide)).trans ((hreg_DA_to_D .x24 (by decide)).trans hsDA_s8))))))
      ((hregJ2 .x25 (by decide)).trans ((hregC2 .x25 (by decide)).trans ((hregH1 .x25 (by decide)).trans
        ((hregJ1 .x25 (by decide)).trans ((hregC1 .x25 (by decide)).trans ((hreg_DA_to_D .x25 (by decide)).trans hsDA_s9))))))
      ((hregJ2 .x26 (by decide)).trans ((hregC2 .x26 (by decide)).trans ((hregH1 .x26 (by decide)).trans
        ((hregJ1 .x26 (by decide)).trans ((hregC1 .x26 (by decide)).trans ((hreg_DA_to_D .x26 (by decide)).trans hsDA_s10))))))
      ((hregJ2 .x27 (by decide)).trans ((hregC2 .x27 (by decide)).trans ((hregH1 .x27 (by decide)).trans
        ((hregJ1 .x27 (by decide)).trans ((hregC1 .x27 (by decide)).trans ((hreg_DA_to_D .x27 (by decide)).trans hsDA_s11))))))
      ((hregJ2 .x10 (by decide)).trans (by simp only [sC2, SymState.toState_getReg, dwbSymCall2.res, RegFile.get, E.eval, BinOp.eval, hsH1_s5, BitVec.add_zero]))
      ((hregJ2 .x11 (by decide)).trans (by simp only [sC2, SymState.toState_getReg, dwbSymCall2.res, RegFile.get, E.eval, BinOp.eval, hsH1_s7, BitVec.add_zero]))
      ((hregJ2 .x12 (by decide)).trans (by simp only [sC2, SymState.toState_getReg, dwbSymCall2.res, RegFile.get, E.eval, BinOp.eval, hsH1_s2, BitVec.add_zero]))
      ((hregJ2 .x13 (by decide)).trans ((hregC2 .x13 (by decide)).trans (by simpa using hsH1_a3)))
      ((hregJ2 .x17 (by decide)).trans ((hregC2 .x17 (by decide)).trans hsH1_a7))
  set dsR := unrankHalf w spw h kR sR rR
  have hBase_even2 : (bBase + BitVec.ofNat 64 (4 * 117)) &&& ~~~1#64 = bBase + BitVec.ofNat 64 (4 * 117) :=
    bv_even_and_not1 bBase hcode.2.1 117
  have hsH2_pc' : sH2.pc = bBase + BitVec.ofNat 64 (4 * 117) := by rw [hsH2_pc, hsJ2_ra, hBase_even2]
  -- 10. Epilogue: Epi1 (`117..126`, 9 steps) + Epi2 (`126..134`, 8 steps) + `ret` (`134`, 1 step)
  have hmemH2_out : MemEqOutside dwDigitsMem sS2 sH2 := hmemJ2_out.trans hmemH2
  have hmemH2_sp : ∀ off, off ≤ 96 → sH2.getMem (sp1 + BitVec.ofNat 64 off) = sS2.getMem (sp1 + BitVec.ofNat 64 off) := fun off hoff =>
    hmemH2_out _ (fun rng hrng => by
      simp only [dwDigitsMem, List.mem_singleton] at hrng; subst hrng
      rw [sp_sub112_add sp0 hsp_lo hsp_hi off hoff]; omega)
  have hsH2_sp : sH2.getReg .x2 = sp1 :=
    (hregH2 .x2 (by decide)).trans ((hregJ2 .x2 (by decide)).trans ((hregC2 .x2 (by decide)).trans
      ((hregH1 .x2 (by decide)).trans ((hregJ1 .x2 (by decide)).trans ((hregC1 .x2 (by decide)).trans
        ((hreg_I_to_D .x2 (by decide)).trans ((hregI .x2 (by decide)).trans hsS2_sp)))))))
  have hsH2_s3 : sH2.getReg .x19 = BitVec.ofNat 64 pay :=
    (hregH2 .x19 (by decide)).trans ((hregJ2 .x19 (by decide)).trans ((hregC2 .x19 (by decide)).trans
      ((hregH1 .x19 (by decide)).trans ((hregJ1 .x19 (by decide)).trans ((hregC1 .x19 (by decide)).trans
        ((hreg_I_to_D .x19 (by decide)).trans hsI_s3))))))
  have hsH2_gp : sH2.getReg .x3 = s.getReg .x3 :=
    (hregH2 .x3 (by decide)).trans ((hregJ2 .x3 (by decide)).trans ((hregC2 .x3 (by decide)).trans
      ((hregH1 .x3 (by decide)).trans ((hregJ1 .x3 (by decide)).trans ((hregC1 .x3 (by decide)).trans
        ((hreg_I_to_D .x3 (by decide)).trans ((hregI .x3 (by decide)).trans (hregS2 .x3 (by decide)))))))))
  have hsH2_tp : sH2.getReg .x4 = s.getReg .x4 :=
    (hregH2 .x4 (by decide)).trans ((hregJ2 .x4 (by decide)).trans ((hregC2 .x4 (by decide)).trans
      ((hregH1 .x4 (by decide)).trans ((hregJ1 .x4 (by decide)).trans ((hregC1 .x4 (by decide)).trans
        ((hreg_I_to_D .x4 (by decide)).trans ((hregI .x4 (by decide)).trans (hregS2 .x4 (by decide)))))))))
  have hsaveH2 :
      sH2.getMem sp1 = s.getReg .x1 ∧
      sH2.getMem (sp1 + 8#64)  = s.getReg .x8 ∧
      sH2.getMem (sp1 + 16#64) = s.getReg .x9 ∧
      sH2.getMem (sp1 + 24#64) = s.getReg .x18 ∧
      sH2.getMem (sp1 + 32#64) = s.getReg .x19 ∧
      sH2.getMem (sp1 + 40#64) = s.getReg .x20 ∧
      sH2.getMem (sp1 + 48#64) = s.getReg .x21 ∧
      sH2.getMem (sp1 + 56#64) = s.getReg .x22 ∧
      sH2.getMem (sp1 + 64#64) = s.getReg .x23 ∧
      sH2.getMem (sp1 + 72#64) = s.getReg .x24 ∧
      sH2.getMem (sp1 + 80#64) = s.getReg .x25 ∧
      sH2.getMem (sp1 + 88#64) = s.getReg .x26 ∧
      sH2.getMem (sp1 + 96#64) = s.getReg .x27 := by
    have hsp0_m0 : sH2.getMem sp1 = sS2.getMem sp1 := by
      simpa [BitVec.add_zero] using hmemH2_sp 0 (by decide)
    exact ⟨hsp0_m0.trans hsave_vals.1, (hmemH2_sp 8 (by decide)).trans hsave_vals.2.1,
      (hmemH2_sp 16 (by decide)).trans hsave_vals.2.2.1, (hmemH2_sp 24 (by decide)).trans hsave_vals.2.2.2.1,
      (hmemH2_sp 32 (by decide)).trans hsave_vals.2.2.2.2.1, (hmemH2_sp 40 (by decide)).trans hsave_vals.2.2.2.2.2.1,
      (hmemH2_sp 48 (by decide)).trans hsave_vals.2.2.2.2.2.2.1, (hmemH2_sp 56 (by decide)).trans hsave_vals.2.2.2.2.2.2.2.1,
      (hmemH2_sp 64 (by decide)).trans hsave_vals.2.2.2.2.2.2.2.2.1, (hmemH2_sp 72 (by decide)).trans hsave_vals.2.2.2.2.2.2.2.2.2.1,
      (hmemH2_sp 80 (by decide)).trans hsave_vals.2.2.2.2.2.2.2.2.2.2.1, (hmemH2_sp 88 (by decide)).trans hsave_vals.2.2.2.2.2.2.2.2.2.2.2.1,
      (hmemH2_sp 96 (by decide)).trans hsave_vals.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨t, hstEpi, ht_pc, ht_a0, ht_a1, ht_a2, hreg_final, hmemEpi⟩ :=
    dwb_epi_spec hcode s sH2 hsH2_pc' hsp_al hsp_lo hsp_hi hsH2_sp hsH2_gp hsH2_tp hsaveH2
  -- Verify `unrankWotsCarry l rank = listToWotsDigits (dsL ++ dsR)` and `a7 = Scheme.step1Idx l v`
  have hv_eq : unrankWotsCarry l rank = listToWotsDigits (dsL ++ dsR) :=
    unrankWotsCarry_eq_branch l rank
  have hspecL := unrankHalf_spec w spw h kL sL rL hkL1 hrL_lt
  have hspecR := unrankHalf_spec w spw h kR sR rR hkR1 hrR_lt
  have hstep1_eq : lastHitList spw h (lastHitList spw 0 0 dsL) dsR = Scheme.step1Idx l (unrankWotsCarry l rank) := by
    have hlenL : dsL.length = h := hspecL.1
    rw [hv_eq, show h = 0 + dsL.length by omega, ← lastHitList_append]
    exact lastHitList_eq_step1Idx l (dsL ++ dsR) (by rw [List.length_append, hlenL, hspecR.1, hh_even])
      (fun d hd => by rcases List.mem_append.mp hd with h1 | h2; exact hspecL.2.1 d h1; exact hspecR.2.1 d h2)
      (by rw [List.filter_append, List.length_append, hspecL.2.2.2.1, hspecR.2.2.2.1]; omega)
  have hmem_final : MemEqOutside (dwMem sp0) s t := fun a ha => by
    rw [hmemEpi a]
    exact (hmemH2_out a (fun rng hrng => by simp [dwDigitsMem] at hrng; rw [hrng]; exact ha (0x1300, 0x1318) (by simp [dwMem]))).trans (hmemS2_out a ha)
  have hstAll := ((((((((((((((hstS12.trans hstInit).trans hstBs).trans hstSub).trans hstDpA).trans hstDpB).trans hstC).trans hstDI).trans hstDiv).trans hstC1).trans hstJ1).trans hstH1).trans hstC2).trans hstJ2).trans hstH2).trans hstEpi
  refine ⟨_, _, t, hstAll,
    by simp only [dwbSymInit.res, dwbSymSubSpl.res, dwbSymDpA.res, dwbSymDpB.res, dwbSymDivIni.res, dwbSymCall1.res, dwbSymCall2.res]; omega,
    by simp only [dwbSymInit.res, dwbSymSubSpl.res, dwbSymDpA.res, dwbSymDpB.res, dwbSymDivIni.res, dwbSymCall1.res, dwbSymCall2.res]; omega,
    ht_pc, ht_a0,
    by rw [ht_a1, hsH2_a7, hstep1_eq],
    by rw [ht_a2, hsH2_s3],
    fun i hi => by
      have hbt : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = sH2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hmemEpi]
      rw [hbt, hv_eq]
      unfold wotsNat; rw [dif_pos (by omega)]
      simp only [listToWotsDigits]
      by_cases hih : i < h
      · rw [hsH2_prev i hih]
        have hj2 : sJ2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = sH1.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
          rw [getByte_setPC]; unfold MachineState.getByte; rw [MachineState.getMem_setReg, hmemC2]
        rw [hj2]
        have hbL := hsH1_bytes i hih; simp only [Nat.zero_add] at hbL; rw [hbL]
        have hlenL : dsL.length = h := hspecL.1
        have hmemL : dsL.getD i 0 ∈ dsL := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
        have hlt80 : dsL.getD i 0 < 80 := lt_of_lt_of_le (hspecL.2.1 _ hmemL) hw_le80
        rw [List.getD_eq_getElem?_getD (l := dsL ++ dsR), List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hlt80]
      · have hih' : i - h < h := by omega
        have hbR := hsH2_bytes (i - h) hih'
        rw [show h + (i - h) = i by omega] at hbR; rw [hbR]
        have hlenR : dsR.length = h := hspecR.1
        have hmemR : dsR.getD (i - h) 0 ∈ dsR := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
        have hlt80 : dsR.getD (i - h) 0 < 80 := lt_of_lt_of_le (hspecR.2.1 _ hmemR) hw_le80
        rw [List.getD_eq_getElem?_getD (l := dsL ++ dsR), List.getElem?_append_right (by rw [hspecL.1]; omega), hspecL.1, ← List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hlt80],
    hreg_final, hmem_final⟩

/-! ============================================================================
    SECTION 5: Top-Level `decodeWotsVerify_spec` (`180` insns) & `decodeWotsSign_spec` (`181` insns)
    ============================================================================ -/

private def dwVBlkB0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 40).take 1
private def dwVBlkB1 : List (BitVec 32) := (decodeWotsVerifyCode.drop 41).take 1
private def dwVBlkB2 : List (BitVec 32) := (decodeWotsVerifyCode.drop 42).take 1

private def dwSBlkB0 : List (BitVec 32) := (decodeWotsSignCode.drop 40).take 1
private def dwSBlkB1 : List (BitVec 32) := (decodeWotsSignCode.drop 41).take 1
private def dwSBlkB2 : List (BitVec 32) := (decodeWotsSignCode.drop 42).take 1
private def dwSBlkB3 : List (BitVec 32) := (decodeWotsSignCode.drop 43).take 1

shrincs_block dwVSymB0 := symRun {} dwVBlkB0 0x1000#64 4
shrincs_block dwVSymB1 := symRun {} dwVBlkB1 0x1000#64 4
shrincs_block dwVSymB2 := symRun {} dwVBlkB2 0x1000#64 4

shrincs_block dwSSymB0 := symRun {} dwSBlkB0 0x1000#64 4
shrincs_block dwSSymB1 := symRun {} dwSBlkB1 0x1000#64 4
shrincs_block dwSSymB2 := symRun {} dwSBlkB2 0x1000#64 4
shrincs_block dwSSymB3 := symRun {} dwSBlkB3 0x1000#64 4

private theorem dwVIndepB0 : allPcIndep dwVBlkB0 = true := rfl
private theorem dwVIndepB1 : allPcIndep dwVBlkB1 = true := rfl
private theorem dwVIndepB2 : allPcIndep dwVBlkB2 = true := rfl
private theorem dwSIndepB0 : allPcIndep dwSBlkB0 = true := rfl
private theorem dwSIndepB1 : allPcIndep dwSBlkB1 = true := rfl
private theorem dwSIndepB2 : allPcIndep dwSBlkB2 = true := rfl
private theorem dwSIndepB3 : allPcIndep dwSBlkB3 = true := rfl

private theorem dwVPresB0 : regFilePreserved [] dwVSymB0.res.st.regs = true := rfl
private theorem dwVPresB1 : regFilePreserved [] dwVSymB1.res.st.regs = true := rfl
private theorem dwVPresB2 : regFilePreserved [] dwVSymB2.res.st.regs = true := rfl
private theorem dwSPresB0 : regFilePreserved [] dwSSymB0.res.st.regs = true := rfl
private theorem dwSPresB1 : regFilePreserved [] dwSSymB1.res.st.regs = true := rfl
private theorem dwSPresB2 : regFilePreserved [] dwSSymB2.res.st.regs = true := rfl
private theorem dwSPresB3 : regFilePreserved [] dwSSymB3.res.st.regs = true := rfl

private theorem dwVMemB0 : dwVSymB0.res.st.mem = [] := rfl
private theorem dwVMemB1 : dwVSymB1.res.st.mem = [] := rfl
private theorem dwVMemB2 : dwVSymB2.res.st.mem = [] := rfl
private theorem dwSMemB0 : dwSSymB0.res.st.mem = [] := rfl
private theorem dwSMemB1 : dwSSymB1.res.st.mem = [] := rfl
private theorem dwSMemB2 : dwSSymB2.res.st.mem = [] := rfl
private theorem dwSMemB3 : dwSSymB3.res.st.mem = [] := rfl

/-- Verified relocatable RV64IM spec for `decode_wots` in `verifyImage` (`180` insns + adjacent `dw_unrank_half`):
    matches `CarryCodebook.decodeHWotsCarry l ans` (`a0 = 1, a1 = step1Idx, a2 = pay`, digits in `ADDR_DIGITS`)
    on acceptance (`≤ 7200` steps/cycles), or `a0 = 0` with zero memory writes on rejection. -/
theorem decodeWotsVerify_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode)
    (huh : CodeAt image (base + BitVec.ofNat 64 (4 * 180)) dwUnrankHalfCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 + 112 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ DATA_LO)
    (htab : HtParamsTableAt s) (hdp : WotsDpTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (n c : Nat) (t : MachineState),
      Steps image s n c t ∧ n ≤ 7500 ∧ c ≤ 7500 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeHWotsCarry l ans with
       | some (v, pay) =>
         t.getReg .x10 = 1#64 ∧
         t.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) ∧
         t.getReg .x12 = BitVec.ofNat 64 pay ∧
         (∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
         MemEqOutside (dwMem (s.getReg .x2)) s t
       | none =>
         t.getReg .x10 = 0#64 ∧ (∀ a, t.getMem a = s.getMem a) ∧ n ≤ 46 ∧ c ≤ 73) ∧
      RegsPreserved decodeWotsClob s t := by
  have hpref : CodeAt image base dwPrefixCode := by simpa [dwPrefixCode] using CodeAt.sub hcode 0 40 (by decide)
  have hbody : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) dwbCode := by
    have := CodeAt.sub hcode 43 137 (by decide)
    simpa [dwbCode, List.take_of_length_le (by decide : (decodeWotsVerifyCode.drop 43).length ≤ 137)] using this
  have huh' : CodeAt image ((base + BitVec.ofNat 64 (4 * 43)) + BitVec.ofNat 64 (4 * 137)) dwUnrankHalfCode := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 43) + BitVec.ofNat 64 (4 * 137) = BitVec.ofNat 64 (4 * 180) by decide]
    exact huh
  have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwVBlkB0 := CodeAt.sub hcode 40 1 (by decide)
  have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) dwVBlkB1 := CodeAt.sub hcode 41 1 (by decide)
  have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) dwVBlkB2 := CodeAt.sub hcode 42 1 (by decide)
  obtain ⟨sP, hstP, hsP_pc, hsP_t0, hsP_a4, hsP_a5, hsP_a2, hsP_t4, hsP_t5, hrank128, hregP, hmemP⟩ :=
    decodeWotsPrefix40_spec hpref l hl ans s hpc ha0 htab hm0 hm8 hm16
  set u := (ans.extractLsb' 0 136).toNat
  set D := WOTS_HIT_K * htCarryP l
  set rank := u / D
  set pay := (u % D) / WOTS_HIT_K
  have hN_lt : N_HTX l < 2 ^ 128 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [N_HTX, N_HTX_0, N_HTX_2, N_HTX_3]
  have hpay_lt : pay < htCarryP l := by
    have hD0 : 0 < D := Nat.mul_pos (by decide) (htCarryP_pos l)
    have hmod := Nat.mod_lt u hD0
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < WOTS_HIT_K)).mpr (by rw [Nat.mul_comm (htCarryP l) WOTS_HIT_K]; exact hmod)
  -- 3-instruction 128-bit compare `rank < N_HTX l` -> word 43 (`dw_rank_ok`) or word 178 (`dw_fail`)
  have hstB0 := symRun_reloc dwVSymB0 dwVIndepB0 hsubB0 sP hsP_pc trivial
  set s0 := dwVSymB0.res.st.toState sP (dwVSymB0.res.pc.eval sP + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64))
  have hreg0 : RegsPreserved [] sP s0 := SymState.regsPreserved dwVPresB0 sP _
  have hmem0 : ∀ a, s0.getMem a = sP.getMem a := SymState.memEq_of_nil dwVMemB0 sP _
  have hult_hi : BitVec.ult (BitVec.ofNat 64 (rank / 2 ^ 64)) (BitVec.ofNat 64 (N_HTX l / 2 ^ 64)) =
      decide (rank / 2 ^ 64 < N_HTX l / 2 ^ 64) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hbr : ∃ (nB : Nat) (sB : MachineState),
      Steps image sP nB nB sB ∧ nB ≤ 3 ∧
      sB.pc = (if rank < N_HTX l then base + BitVec.ofNat 64 (4 * 43) else (base + BitVec.ofNat 64 (4 * 43)) + BitVec.ofNat 64 (4 * 135)) ∧
      RegsPreserved [] sP sB ∧ (∀ a, sB.getMem a = sP.getMem a) := by
    by_cases hhi : rank / 2 ^ 64 < N_HTX l / 2 ^ 64
    · have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 43) := by
        simp only [s0, SymState.toState_pc, dwVSymB0.res, E.eval, CmpOp.eval, hsP_a5, hsP_t4, hult_hi, hhi, decide_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 0x0c#64
        rwa [show BitVec.ofNat 64 (4 * 40) + 0x0c#64 = BitVec.ofNat 64 (4 * 43) by decide] at hrel
      exact ⟨1, s0, Steps.of_eq hstB0 (by simp only [dwVSymB0.res]) (by simp only [dwVSymB0.res]),
        by omega, by rw [if_pos (by omega)]; exact hs0_pc, hreg0, hmem0⟩
    · have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 41) := by
        simp only [s0, SymState.toState_pc, dwVSymB0.res, E.eval, CmpOp.eval, hsP_a5, hsP_t4, hult_hi, hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 4#64
        rwa [show BitVec.ofNat 64 (4 * 40) + 4#64 = BitVec.ofNat 64 (4 * 41) by decide] at hrel
      have hstB1 := symRun_reloc dwVSymB1 dwVIndepB1 hsubB1 s0 hs0_pc trivial
      set s1 := dwVSymB1.res.st.toState s0 (dwVSymB1.res.pc.eval s0 + (base + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
      have hreg1 : RegsPreserved [] sP s1 := hreg0.trans (SymState.regsPreserved dwVPresB1 s0 _) (by simp) (by simp)
      have hmem1 : ∀ a, s1.getMem a = sP.getMem a := fun a => (SymState.memEq_of_nil dwVMemB1 s0 _ a).trans (hmem0 a)
      by_cases hheq : rank / 2 ^ 64 = N_HTX l / 2 ^ 64
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 42) := by
          simp only [s1, SymState.toState_pc, dwVSymB1.res, E.eval, CmpOp.eval,
            (hreg0 .x15 (by simp)).trans hsP_a5, (hreg0 .x29 (by simp)).trans hsP_t4,
            hheq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 41) + 4#64 = BitVec.ofNat 64 (4 * 42) by decide] at hrel
        have hstB2 := symRun_reloc dwVSymB2 dwVIndepB2 hsubB2 s1 hs1_pc trivial
        set s2 := dwVSymB2.res.st.toState s1 (dwVSymB2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
        have hreg2 : RegsPreserved [] sP s2 := hreg1.trans (SymState.regsPreserved dwVPresB2 s1 _) (by simp) (by simp)
        have hmem2 : ∀ a, s2.getMem a = sP.getMem a := fun a => (SymState.memEq_of_nil dwVMemB2 s1 _ a).trans (hmem1 a)
        have hult_lo : BitVec.ult (BitVec.ofNat 64 (rank % 2 ^ 64)) (BitVec.ofNat 64 (N_HTX l % 2 ^ 64)) =
            decide (rank % 2 ^ 64 < N_HTX l % 2 ^ 64) := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
        by_cases hlo : rank % 2 ^ 64 < N_HTX l % 2 ^ 64
        · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 43) := by
            simp only [s2, SymState.toState_pc, dwVSymB2.res, E.eval, CmpOp.eval,
              (hreg1 .x14 (by simp)).trans hsP_a4, (hreg1 .x30 (by simp)).trans hsP_t5,
              hult_lo, hlo, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 4#64
            rwa [show BitVec.ofNat 64 (4 * 42) + 4#64 = BitVec.ofNat 64 (4 * 43) by decide] at hrel
          refine ⟨3, s2, Steps.of_eq ((hstB0.trans hstB1).trans hstB2)
              (by simp only [dwVSymB0.res, dwVSymB1.res, dwVSymB2.res])
              (by simp only [dwVSymB0.res, dwVSymB1.res, dwVSymB2.res]),
            le_rfl, by rw [if_pos (by omega)]; exact hs2_pc, hreg2, hmem2⟩
        · have hs2_pc : s2.pc = (base + BitVec.ofNat 64 (4 * 43)) + BitVec.ofNat 64 (4 * 135) := by
            simp only [s2, SymState.toState_pc, dwVSymB2.res, E.eval, CmpOp.eval,
              (hreg1 .x14 (by simp)).trans hsP_a4, (hreg1 .x30 (by simp)).trans hsP_t5,
              hult_lo, hlo, decide_false, Bool.not_false, ↓reduceIte]
            have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 0x220#64
            rw [BitVec.add_assoc]
            rwa [show BitVec.ofNat 64 (4 * 42) + 0x220#64 = BitVec.ofNat 64 (4 * 43) + BitVec.ofNat 64 (4 * 135) by decide] at hrel
          refine ⟨3, s2, Steps.of_eq ((hstB0.trans hstB1).trans hstB2)
              (by simp only [dwVSymB0.res, dwVSymB1.res, dwVSymB2.res])
              (by simp only [dwVSymB0.res, dwVSymB1.res, dwVSymB2.res]),
            le_rfl, by rw [if_neg (by omega)]; exact hs2_pc, hreg2, hmem2⟩
      · have hne_hi : (BitVec.ofNat 64 (rank / 2 ^ 64) != BitVec.ofNat 64 (N_HTX l / 2 ^ 64)) = true := by
          rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hheq h1
        have hs1_pc : s1.pc = (base + BitVec.ofNat 64 (4 * 43)) + BitVec.ofNat 64 (4 * 135) := by
          simp only [s1, SymState.toState_pc, dwVSymB1.res, E.eval, CmpOp.eval,
            (hreg0 .x15 (by simp)).trans hsP_a5, (hreg0 .x29 (by simp)).trans hsP_t4, hne_hi, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 0x224#64
          rw [BitVec.add_assoc]
          rwa [show BitVec.ofNat 64 (4 * 41) + 0x224#64 = BitVec.ofNat 64 (4 * 43) + BitVec.ofNat 64 (4 * 135) by decide] at hrel
        refine ⟨2, s1, Steps.of_eq (hstB0.trans hstB1)
            (by simp only [dwVSymB0.res, dwVSymB1.res]) (by simp only [dwVSymB0.res, dwVSymB1.res]),
          by omega, by rw [if_neg (by omega)]; exact hs1_pc, hreg1, hmem1⟩
  obtain ⟨nB, sB, hstB, hnB, hsB_pc, hregB, hmemB⟩ := hbr
  have hreg_sB : RegsPreserved decodeWotsClob s sB := hregP.trans hregB (by decide) (by simp)
  have hmem_sB : ∀ a, sB.getMem a = s.getMem a := fun a => (hmemB a).trans (hmemP a)
  by_cases hr_ok : rank < N_HTX l
  · have hsB_pc' : sB.pc = base + BitVec.ofNat 64 (4 * 43) := by rw [hsB_pc, if_pos hr_ok]
    have hsB_sp : sB.getReg .x2 = s.getReg .x2 := hreg_sB .x2 (by decide)
    have htabB : HtParamsTableAt sB := by intro l' hl'; have := htab l' hl'; simpa only [hmem_sB] using this
    obtain ⟨nBody, cBody, t, hstBody, hnBody, hcBody, ht_pc, ht_a0, ht_a1, ht_a2, ht_bytes, hregBody, hmemBody⟩ :=
      decodeWotsBody_spec hbody huh' l hl rank pay hr_ok hpay_lt sB hsB_pc'
        (by rw [hsB_sp]; exact hsp_al) (by rw [hsB_sp]; exact hsp_lo) (by rw [hsB_sp]; exact hsp_hi)
        htabB (hdp.of_getMem_eq fun a _ => hmem_sB a)
        ((hregB .x5 (by simp)).trans hsP_t0) ((hregB .x14 (by simp)).trans hsP_a4)
        ((hregB .x15 (by simp)).trans hsP_a5) ((hregB .x12 (by simp)).trans hsP_a2)
    have hdec : decodeHWotsCarry l ans = some (unrankWotsCarry l rank, pay) := by
      unfold decodeHWotsCarry; dsimp only; rw [if_pos hr_ok]
    refine ⟨40 + nB + nBody, 67 + nB + cBody, t, (hstP.trans hstB).trans hstBody,
      by omega, by omega,
      ht_pc.trans (congrArg (· &&& ~~~1#64) (hreg_sB .x1 (by decide))),
      ?_, hreg_sB.trans hregBody (fun _ h => h) (fun _ h => h)⟩
    rw [hdec]
    exact ⟨ht_a0, ht_a1, ht_a2, ht_bytes, fun a ha => by rw [hmemBody a (by rw [hsB_sp]; exact ha), hmem_sB a]⟩
  · have hsB_pc' : sB.pc = (base + BitVec.ofNat 64 (4 * 43)) + BitVec.ofNat 64 (4 * 135) := by rw [hsB_pc, if_neg hr_ok]
    obtain ⟨t, hstF, ht_pc, ht_a0, hregF, hmemF⟩ := dwb_fail_spec hbody sB hsB_pc'
    have hdec : decodeHWotsCarry l ans = none := by
      unfold decodeHWotsCarry; dsimp only; rw [if_neg hr_ok]
    refine ⟨40 + nB + 2, 67 + nB + 2, t, (hstP.trans hstB).trans hstF,
      by omega, by omega,
      ht_pc.trans (congrArg (· &&& ~~~1#64) (hreg_sB .x1 (by decide))),
      by rw [hdec]; exact ⟨ht_a0, fun a => (hmemF a).trans (hmem_sB a), by omega, by omega⟩,
      hreg_sB.trans hregF (fun _ h => h) (by decide)⟩

/-- Verified relocatable RV64IM spec for `decode_wots` in `signImage` (`181` insns + adjacent `dw_unrank_half`):
    matches `CarryCodebook.decodeHWotsFor l target ans` (`a0 = 1, a1 = step1Idx, a2 = target`, digits in `ADDR_DIGITS`)
    on acceptance (`≤ 7200` steps/cycles), or `a0 = 0` with zero memory writes on rejection. -/
theorem decodeWotsSign_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsSignCode)
    (huh : CodeAt image (base + BitVec.ofNat 64 (4 * 181)) dwUnrankHalfCode)
    (l : Nat) (hl : l < 4) (target : Nat) (htgt : target < 2 ^ 64)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 target)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3000 + 112 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ DATA_LO)
    (htab : HtParamsTableAt s) (hdp : WotsDpTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (n c : Nat) (t : MachineState),
      Steps image s n c t ∧ n ≤ 7500 ∧ c ≤ 7500 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeHWotsFor l target ans with
       | some v =>
         t.getReg .x10 = 1#64 ∧
         t.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) ∧
         t.getReg .x12 = BitVec.ofNat 64 target ∧
         (∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
         MemEqOutside (dwMem (s.getReg .x2)) s t
       | none =>
         t.getReg .x10 = 0#64 ∧ (∀ a, t.getMem a = s.getMem a) ∧ n ≤ 46 ∧ c ≤ 73) ∧
      RegsPreserved decodeWotsClob s t := by
  have hpref : CodeAt image base dwPrefixCode := by
    rw [dwPrefixCode_eq_sign]; simpa using CodeAt.sub hcode 0 40 (by decide)
  have hbody : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) dwbCode := by
    rw [dwbCode_eq_sign]
    have := CodeAt.sub hcode 44 137 (by decide)
    simpa [List.take_of_length_le (by decide : (decodeWotsSignCode.drop 44).length ≤ 137)] using this
  have huh' : CodeAt image ((base + BitVec.ofNat 64 (4 * 44)) + BitVec.ofNat 64 (4 * 137)) dwUnrankHalfCode := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 44) + BitVec.ofNat 64 (4 * 137) = BitVec.ofNat 64 (4 * 181) by decide]
    exact huh
  have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwSBlkB0 := CodeAt.sub hcode 40 1 (by decide)
  have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) dwSBlkB1 := CodeAt.sub hcode 41 1 (by decide)
  have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) dwSBlkB2 := CodeAt.sub hcode 42 1 (by decide)
  have hsubB3 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) dwSBlkB3 := CodeAt.sub hcode 43 1 (by decide)
  obtain ⟨sP, hstP, hsP_pc, hsP_t0, hsP_a4, hsP_a5, hsP_a2, hsP_t4, hsP_t5, hrank128, hregP, hmemP⟩ :=
    decodeWotsPrefix40_spec hpref l hl ans s hpc ha0 htab hm0 hm8 hm16
  set u := (ans.extractLsb' 0 136).toNat
  set D := WOTS_HIT_K * htCarryP l
  set rank := u / D
  set pay := (u % D) / WOTS_HIT_K
  have hN_lt : N_HTX l < 2 ^ 128 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [N_HTX, N_HTX_0, N_HTX_2, N_HTX_3]
  have hpay_lt : pay < htCarryP l := by
    have hD0 : 0 < D := Nat.mul_pos (by decide) (htCarryP_pos l)
    have hmod := Nat.mod_lt u hD0
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < WOTS_HIT_K)).mpr (by rw [Nat.mul_comm (htCarryP l) WOTS_HIT_K]; exact hmod)
  have hpay_64 : pay < 2 ^ 64 := by
    have : htCarryP l < 2 ^ 64 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [htCarryP]
    omega
  -- 3-insn compare `rank < N_HTX l` -> word 43 (`dw_rank_ok`) or word 179 (`dw_fail`)
  have hstB0 := symRun_reloc dwSSymB0 dwSIndepB0 hsubB0 sP hsP_pc trivial
  set s0 := dwSSymB0.res.st.toState sP (dwSSymB0.res.pc.eval sP + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64))
  have hreg0 : RegsPreserved [] sP s0 := SymState.regsPreserved dwSPresB0 sP _
  have hmem0 : ∀ a, s0.getMem a = sP.getMem a := SymState.memEq_of_nil dwSMemB0 sP _
  have hult_hi : BitVec.ult (BitVec.ofNat 64 (rank / 2 ^ 64)) (BitVec.ofNat 64 (N_HTX l / 2 ^ 64)) =
      decide (rank / 2 ^ 64 < N_HTX l / 2 ^ 64) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hbr : ∃ (nB : Nat) (sB : MachineState),
      Steps image sP nB nB sB ∧ nB ≤ 3 ∧
      sB.pc = (if rank < N_HTX l then base + BitVec.ofNat 64 (4 * 43) else (base + BitVec.ofNat 64 (4 * 44)) + BitVec.ofNat 64 (4 * 135)) ∧
      RegsPreserved [] sP sB ∧ (∀ a, sB.getMem a = sP.getMem a) := by
    by_cases hhi : rank / 2 ^ 64 < N_HTX l / 2 ^ 64
    · have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 43) := by
        simp only [s0, SymState.toState_pc, dwSSymB0.res, E.eval, CmpOp.eval, hsP_a5, hsP_t4, hult_hi, hhi, decide_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 0x0c#64
        rwa [show BitVec.ofNat 64 (4 * 40) + 0x0c#64 = BitVec.ofNat 64 (4 * 43) by decide] at hrel
      exact ⟨1, s0, Steps.of_eq hstB0 (by simp only [dwSSymB0.res]) (by simp only [dwSSymB0.res]),
        by omega, by rw [if_pos (by omega)]; exact hs0_pc, hreg0, hmem0⟩
    · have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 41) := by
        simp only [s0, SymState.toState_pc, dwSSymB0.res, E.eval, CmpOp.eval, hsP_a5, hsP_t4, hult_hi, hhi, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 4#64
        rwa [show BitVec.ofNat 64 (4 * 40) + 4#64 = BitVec.ofNat 64 (4 * 41) by decide] at hrel
      have hstB1 := symRun_reloc dwSSymB1 dwSIndepB1 hsubB1 s0 hs0_pc trivial
      set s1 := dwSSymB1.res.st.toState s0 (dwSSymB1.res.pc.eval s0 + (base + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
      have hreg1 : RegsPreserved [] sP s1 := hreg0.trans (SymState.regsPreserved dwSPresB1 s0 _) (by simp) (by simp)
      have hmem1 : ∀ a, s1.getMem a = sP.getMem a := fun a => (SymState.memEq_of_nil dwSMemB1 s0 _ a).trans (hmem0 a)
      by_cases hheq : rank / 2 ^ 64 = N_HTX l / 2 ^ 64
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 42) := by
          simp only [s1, SymState.toState_pc, dwSSymB1.res, E.eval, CmpOp.eval,
            (hreg0 .x15 (by simp)).trans hsP_a5, (hreg0 .x29 (by simp)).trans hsP_t4,
            hheq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 41) + 4#64 = BitVec.ofNat 64 (4 * 42) by decide] at hrel
        have hstB2 := symRun_reloc dwSSymB2 dwSIndepB2 hsubB2 s1 hs1_pc trivial
        set s2 := dwSSymB2.res.st.toState s1 (dwSSymB2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
        have hreg2 : RegsPreserved [] sP s2 := hreg1.trans (SymState.regsPreserved dwSPresB2 s1 _) (by simp) (by simp)
        have hmem2 : ∀ a, s2.getMem a = sP.getMem a := fun a => (SymState.memEq_of_nil dwSMemB2 s1 _ a).trans (hmem1 a)
        have hult_lo : BitVec.ult (BitVec.ofNat 64 (rank % 2 ^ 64)) (BitVec.ofNat 64 (N_HTX l % 2 ^ 64)) =
            decide (rank % 2 ^ 64 < N_HTX l % 2 ^ 64) := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
        by_cases hlo : rank % 2 ^ 64 < N_HTX l % 2 ^ 64
        · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 43) := by
            simp only [s2, SymState.toState_pc, dwSSymB2.res, E.eval, CmpOp.eval,
              (hreg1 .x14 (by simp)).trans hsP_a4, (hreg1 .x30 (by simp)).trans hsP_t5,
              hult_lo, hlo, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 4#64
            rwa [show BitVec.ofNat 64 (4 * 42) + 4#64 = BitVec.ofNat 64 (4 * 43) by decide] at hrel
          refine ⟨3, s2, Steps.of_eq ((hstB0.trans hstB1).trans hstB2)
              (by simp only [dwSSymB0.res, dwSSymB1.res, dwSSymB2.res])
              (by simp only [dwSSymB0.res, dwSSymB1.res, dwSSymB2.res]),
            le_rfl, by rw [if_pos (by omega)]; exact hs2_pc, hreg2, hmem2⟩
        · have hs2_pc : s2.pc = (base + BitVec.ofNat 64 (4 * 44)) + BitVec.ofNat 64 (4 * 135) := by
            simp only [s2, SymState.toState_pc, dwSSymB2.res, E.eval, CmpOp.eval,
              (hreg1 .x14 (by simp)).trans hsP_a4, (hreg1 .x30 (by simp)).trans hsP_t5,
              hult_lo, hlo, decide_false, Bool.not_false, ↓reduceIte]
            have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 0x224#64
            rw [BitVec.add_assoc]
            rwa [show BitVec.ofNat 64 (4 * 42) + 0x224#64 = BitVec.ofNat 64 (4 * 44) + BitVec.ofNat 64 (4 * 135) by decide] at hrel
          refine ⟨3, s2, Steps.of_eq ((hstB0.trans hstB1).trans hstB2)
              (by simp only [dwSSymB0.res, dwSSymB1.res, dwSSymB2.res])
              (by simp only [dwSSymB0.res, dwSSymB1.res, dwSSymB2.res]),
            le_rfl, by rw [if_neg (by omega)]; exact hs2_pc, hreg2, hmem2⟩
      · have hne_hi : (BitVec.ofNat 64 (rank / 2 ^ 64) != BitVec.ofNat 64 (N_HTX l / 2 ^ 64)) = true := by
          rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hheq h1
        have hs1_pc : s1.pc = (base + BitVec.ofNat 64 (4 * 44)) + BitVec.ofNat 64 (4 * 135) := by
          simp only [s1, SymState.toState_pc, dwSSymB1.res, E.eval, CmpOp.eval,
            (hreg0 .x15 (by simp)).trans hsP_a5, (hreg0 .x29 (by simp)).trans hsP_t4, hne_hi, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 0x228#64
          rw [BitVec.add_assoc]
          rwa [show BitVec.ofNat 64 (4 * 41) + 0x228#64 = BitVec.ofNat 64 (4 * 44) + BitVec.ofNat 64 (4 * 135) by decide] at hrel
        refine ⟨2, s1, Steps.of_eq (hstB0.trans hstB1)
            (by simp only [dwSSymB0.res, dwSSymB1.res]) (by simp only [dwSSymB0.res, dwSSymB1.res]),
          by omega, by rw [if_neg (by omega)]; exact hs1_pc, hreg1, hmem1⟩
  obtain ⟨nB, sB, hstB, hnB, hsB_pc, hregB, hmemB⟩ := hbr
  have hreg_sB : RegsPreserved decodeWotsClob s sB := hregP.trans hregB (by decide) (by simp)
  have hmem_sB : ∀ a, sB.getMem a = s.getMem a := fun a => (hmemB a).trans (hmemP a)
  by_cases hr_ok : rank < N_HTX l
  · -- Word 43: `bne a2, a1, dw_fail`
    have hsB_pc' : sB.pc = base + BitVec.ofNat 64 (4 * 43) := by rw [hsB_pc, if_pos hr_ok]
    have hstB3 := symRun_reloc dwSSymB3 dwSIndepB3 hsubB3 sB hsB_pc' trivial
    set s3 := dwSSymB3.res.st.toState sB (dwSSymB3.res.pc.eval sB + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
    have hreg3 : RegsPreserved [] sB s3 := SymState.regsPreserved dwSPresB3 sB _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwSMemB3 sB _ a).trans (hmem_sB a)
    have hreg_s3 : RegsPreserved decodeWotsClob s s3 := hreg_sB.trans hreg3 (fun _ h => h) (by simp)
    have hsB_a2 : sB.getReg .x12 = BitVec.ofNat 64 pay := (hregB .x12 (by simp)).trans hsP_a2
    have hsB_a1 : sB.getReg .x11 = BitVec.ofNat 64 target := (hregB .x11 (by simp)).trans ((hregP .x11 (by decide)).trans ha1)
    by_cases hpay_eq : pay = target
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 44) := by
        simp only [s3, SymState.toState_pc, dwSSymB3.res, E.eval, CmpOp.eval, hsB_a2, hsB_a1, hpay_eq,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 4#64
        rwa [show BitVec.ofNat 64 (4 * 43) + 4#64 = BitVec.ofNat 64 (4 * 44) by decide] at hrel
      have hs3_sp : s3.getReg .x2 = s.getReg .x2 := hreg_s3 .x2 (by decide)
      have htab3 : HtParamsTableAt s3 := by intro l' hl'; have := htab l' hl'; simpa only [hmem3] using this
      obtain ⟨nBody, cBody, t, hstBody, hnBody, hcBody, ht_pc, ht_a0, ht_a1, ht_a2, ht_bytes, hregBody, hmemBody⟩ :=
        decodeWotsBody_spec hbody huh' l hl rank pay hr_ok hpay_lt s3 hs3_pc
          (by rw [hs3_sp]; exact hsp_al) (by rw [hs3_sp]; exact hsp_lo) (by rw [hs3_sp]; exact hsp_hi)
          htab3 (hdp.of_getMem_eq fun a _ => hmem3 a)
          ((hreg3 .x5 (by simp)).trans ((hregB .x5 (by simp)).trans hsP_t0))
          ((hreg3 .x14 (by simp)).trans ((hregB .x14 (by simp)).trans hsP_a4))
          ((hreg3 .x15 (by simp)).trans ((hregB .x15 (by simp)).trans hsP_a5))
          ((hreg3 .x12 (by simp)).trans hsB_a2)
      have hdec : decodeHWotsFor l target ans = some (unrankWotsCarry l rank) := by
        unfold decodeHWotsFor decodeHWotsCarry; dsimp only; rw [if_pos hr_ok]; dsimp only; rw [if_pos hpay_eq]
      refine ⟨40 + nB + 1 + nBody, 67 + nB + 1 + cBody, t,
        Steps.of_eq (((hstP.trans hstB).trans hstB3).trans hstBody)
          (by simp only [dwSSymB3.res]) (by simp only [dwSSymB3.res]),
        by omega, by omega,
        ht_pc.trans (congrArg (· &&& ~~~1#64) (hreg_s3 .x1 (by decide))),
        ?_, hreg_s3.trans hregBody (fun _ h => h) (fun _ h => h)⟩
      rw [hdec]
      exact ⟨ht_a0, ht_a1, by rw [← hpay_eq]; exact ht_a2, ht_bytes, fun a ha => by rw [hmemBody a (by rw [hs3_sp]; exact ha), hmem3 a]⟩
    · have hne_pay : (BitVec.ofNat 64 pay != BitVec.ofNat 64 target) = true := by
        rw [bne_iff_ne]; intro heq; have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt hpay_64, bv_ofNat_toNat_of_lt htgt] at h1; exact hpay_eq h1
      have hs3_pc : s3.pc = (base + BitVec.ofNat 64 (4 * 44)) + BitVec.ofNat 64 (4 * 135) := by
        simp only [s3, SymState.toState_pc, dwSSymB3.res, E.eval, CmpOp.eval, hsB_a2, hsB_a1, hne_pay, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0x220#64
        rw [BitVec.add_assoc]
        rwa [show BitVec.ofNat 64 (4 * 43) + 0x220#64 = BitVec.ofNat 64 (4 * 44) + BitVec.ofNat 64 (4 * 135) by decide] at hrel
      obtain ⟨t, hstF, ht_pc, ht_a0, hregF, hmemF⟩ := dwb_fail_spec hbody s3 hs3_pc
      have hdec : decodeHWotsFor l target ans = none := by
        unfold decodeHWotsFor decodeHWotsCarry; dsimp only; rw [if_pos hr_ok]; dsimp only; rw [if_neg hpay_eq]
      refine ⟨40 + nB + 1 + 2, 67 + nB + 1 + 2, t,
        Steps.of_eq (((hstP.trans hstB).trans hstB3).trans hstF)
          (by simp only [dwSSymB3.res]) (by simp only [dwSSymB3.res]),
        by omega, by omega,
        ht_pc.trans (congrArg (· &&& ~~~1#64) (hreg_s3 .x1 (by decide))),
        by rw [hdec]; exact ⟨ht_a0, fun a => (hmemF a).trans (hmem3 a), by omega, by omega⟩,
        hreg_s3.trans hregF (fun _ h => h) (by decide)⟩
  · have hsB_pc' : sB.pc = (base + BitVec.ofNat 64 (4 * 44)) + BitVec.ofNat 64 (4 * 135) := by rw [hsB_pc, if_neg hr_ok]
    obtain ⟨t, hstF, ht_pc, ht_a0, hregF, hmemF⟩ := dwb_fail_spec hbody sB hsB_pc'
    have hdec : decodeHWotsFor l target ans = none := by
      unfold decodeHWotsFor decodeHWotsCarry; dsimp only; rw [if_neg hr_ok]
    refine ⟨40 + nB + 2, 67 + nB + 2, t, (hstP.trans hstB).trans hstF,
      by omega, by omega,
      ht_pc.trans (congrArg (· &&& ~~~1#64) (hreg_sB .x1 (by decide))),
      by rw [hdec]; exact ⟨ht_a0, fun a => (hmemF a).trans (hmem_sB a), by omega, by omega⟩,
      hreg_sB.trans hregF (fun _ h => h) (by decide)⟩

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
