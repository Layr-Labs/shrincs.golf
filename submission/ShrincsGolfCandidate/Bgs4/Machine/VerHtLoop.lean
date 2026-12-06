import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,876 B` `verify` hypertree loop (`ver_ht_loop`, `_start` words `264..329`, carry stub `0x22c0`)

Proves `verHtLoop_spec`: from `ver_ht_loop = 0x1424` with `gp = l`, `tp = remPos`, the ordered merged-root
children `cur : Node × Node` at `CHILD` (`VerTree.ChildAt`) and the wire nodes of `wcOrSig p acc` in `NARR`
(`NarrSigAt`; `acc` = the WOTS-carried bits read so far, ORed into `NARR[179].lo0`), the `d = 4` HT loop
lockstep-simulates `Scheme.verifyHtLoop p rem remPos cur acc`:

* per layer: `HT_PARAMS[l]` → `s3 = h`, `s5 = OB_l`, `s0 = AB_l = 139 + htAuthBase l`, `s4 = leaf`, `s2 = tree`;
  merged `H_wots` header (`hwots_child_to_hbuf`: `lo128(CHILD[0])`, `lo128(CHILD[1])` in words `2..5`, the two
  `nodeHiBit`s in `w0[48..50)`, the counter `CTRS[l + 1]` (sent in full) in `w0[24..48)`);
* word `314` jumps to the carry stub (`0x22c0`, `33` words): `ld t4, 64(s10); bgeu t2, t4, ver_fail` (the
  counter-range guard of `Scheme.resolveHWots`), the `H_wots` `ecall`, then the carried answer bits are cleared in
  `HOUT` (`a &&& ~~~ wotsMask l`) and their value `wotsRest l a` is ORed into `NARR[179].lo0`; back to word `315`
  (`mv a0, gp; call decode_wots`), so `decode_wots` decodes `decodeHWotsW l a`; a failure (word `317`) goes to
  `ver_fail` (`HT_CANDS = 1`: no retry);
* `ht_ver_tree` (`VerTree.htVerTree_spec`, `verTreeM`) on `reconstructWotsChains l v (htStep1Of p l)
  (htOthersOf p l)` and the auth path in `NARR`, `htAuthOf (wcOrSig p acc') l` (`= htAuthOf p l` on the merged
  layers, the restored `auth[3][8]` at the top);
* merged layers (`l < 3`) leave the next children in `CHILD`; the top layer (`l = 3`) leaves the raw root in
  `HOUT` and exits to the PK check (word `329`).

Exact per-layer step / cycle bounds (`htLayerMaxSteps`, `htLayerMaxCycles`) built from
`VerTree.htVerTreeMaxSteps / MaxCycles` at `sumV = htV l`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Bit / list helpers -/

private theorem RegsPreserved.trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) :
    RegsPreserved c s u := fun r hr => (h₂ r hr).trans (h₁ r hr)

private theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ rng₁ ∈ r₁, ∃ rng₂ ∈ r₂, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro rng₁ hrng₁
  obtain ⟨rng₂, hrng₂, hlo, hhi⟩ := hsub rng₁ hrng₁
  have := ha rng₂ hrng₂
  omega

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 37) (hhl : hl ≤ 16) :
    (BitVec.ofNat 64 remPos &&& ((1#64 <<< hl) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (remPos % 2 ^ hl) := by
  have hpow : 1 ≤ 2 ^ hl := Nat.one_le_pow hl 2 (by decide)
  have hpow_lt : 2 ^ hl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask : (1#64 <<< hl) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hl - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
    have h1 := bv_ofNat_add_neg1 (n := 2 ^ hl - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow] at h1
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (lt_trans hrem (by decide)),
      bv_ofNat_toNat_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by omega)) hpow_lt)]

/-- Low part of the `H_wots` header word: `4 | l << 8 | leaf << 12 | ctr << 24`. -/
private theorem pack_hwots_w0_lo (l leaf ctrL : Nat) (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    (((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 ctrL <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 + (ctrL % 2 ^ 24) * 2 ^ 24) := by
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
  rw [bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]
  have ha2 : 4 + l * 2 ^ 8 < 2 ^ 12 := by omega
  rw [bv_or_shift_eq_add ha2 (by decide) (by omega)]
  have ha3 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  have hb3 : ctrL * 2 ^ 24 < 2 ^ 64 := by
    calc ctrL * 2 ^ 24 ≤ (2 ^ 24 - 1) * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hc)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

private theorem or_rot (x a b c d : Word) :
    ((((x ||| a) ||| b) ||| c) ||| d) = ((((a ||| b) ||| c) ||| d) ||| x) := by
  ac_rfl

/-- Merged `H_wots` header word `w0 = ((nhi(left) | nhi(right) << 1) << 48) | 4 | l << 8 | leaf << 12 |
    ctr << 24` (`hwots_child_to_hbuf` + `ori t0, t3, 4`). -/
private theorem pack_hwots_w0 (l leaf ctrL : Nat) (left right : Node) (hl : l < 16) (hlf : leaf < 4096)
    (hc : ctrL < 2 ^ 24) :
    (((((BitVec.ofNat 64 (nodeHiBit left) ||| (BitVec.ofNat 64 (nodeHiBit right) <<< 1)) <<< 48) ||| 4#64) |||
        (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) ||| (BitVec.ofNat 64 ctrL <<< 24) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 + (ctrL % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit left * 2 ^ 48 + nodeHiBit right * 2 ^ 49) := by
  have hb0 : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hb1 : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  rw [or_rot, pack_hwots_w0_lo l leaf ctrL hl hlf hc,
    bv_or_shift_eq_add (a := nodeHiBit left) (b := nodeHiBit right) (k := 1) (by omega) (by decide) (by omega)]
  have hA : TAG_H_WOTS + l % 16 * 2 ^ 8 + leaf % 4096 * 2 ^ 12 + ctrL % 2 ^ 24 * 2 ^ 24 < 2 ^ 48 := by
    rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]; omega
  have hX : (nodeHiBit left + nodeHiBit right * 2 ^ 1) * 2 ^ 48 < 2 ^ 64 := by omega
  rw [bv_or_shift_eq_add hA (by decide) hX]
  congr 1
  ring

/-! ### `NARR` ↔ reconstructed HT chains / auth path -/

/-- Chain `i` of `reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)` is `NARR[chainIdxNat …]`. -/
theorem narr_reconstruct (p : ParsedSig) {l : Nat} (hl : l < 4) (v : WotsDigits) (i : Nat) (hi : i < htL l) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).getD i 0 =
      narrNodeOf p (chainIdxNat l (14 + htOthBase l) (step1Idx l v) i) := by
  have hsi : step1Idx l v < htL l := step1Idx_lt l v
  have hlen : (htOthersOf p l).length = htL l - 1 := length_htOthersOf p l
  set si := step1Idx l v with hsidef
  set o := htOthersOf p l with hodef
  have htk : (o.take si).length = si := by simp [List.length_take]; omega
  unfold reconstructWotsChains insertAt
  rw [← hsidef]
  unfold chainIdxNat
  by_cases hlt : i < si
  · rw [if_neg (by omega), if_neg (by omega), Nat.sub_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take,
      if_pos hlt, ← List.getD_eq_getElem?_getD]
    rw [show 14 + htOthBase l + i = narrHtOther l i from rfl, narrNodeOf_htOther p hl (by omega)]
  · by_cases heq : i = si
    · subst heq
      rw [if_pos rfl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [show 9 + l = narrStep1Ht l from rfl, narrNodeOf_step1Ht p hl]
    · have hgt : si < i := by omega
      rw [if_neg heq, if_pos hgt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk]
      rw [show i - si = (i - si - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      rw [show 14 + htOthBase l + i - 1 = narrHtOther l (i - 1) by unfold narrHtOther; omega,
        narrNodeOf_htOther p hl (by omega)]
      congr 1; omega

theorem narr_reconstruct_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (v : WotsDigits) (i : Nat)
    (hi : i < (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l))[i] =
      narrNodeOf p (chainIdxNat l (14 + htOthBase l) (step1Idx l v) i) := by
  have hL : (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length = htL l :=
    length_reconstructWotsChains l v _ (length_htOthersOf p l)
  rw [← narr_reconstruct p hl v i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem narr_htAuth_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (i : Nat)
    (hi : i < (htAuthOf p l).length) :
    (htAuthOf p l)[i] = narrNodeOf p (139 + htAuthBase l + i) := by
  have hL : (htAuthOf p l).length = htHeight l := length_htAuthOf p l
  rw [show 139 + htAuthBase l + i = narrHtAuth l i from rfl, narrNodeOf_htAuth p hl (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]


/-! ### The WOTS carry on `NARR[179]` (`WotsCarry.wcOr`, `Scheme.wcOrSig`) -/

theorem nodeLo0_wcOr (n : Node) (a : BitVec 64) : nodeLo0 (WotsCarry.wcOr n a) = nodeLo0 n ||| a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [nodeLo0, WotsCarry.wcOr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi,
    show i < 129 by omega]

theorem nodeLo1_wcOr (n : Node) (a : BitVec 64) : nodeLo1 (WotsCarry.wcOr n a) = nodeLo1 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha : a.getLsbD (64 + i) = false := BitVec.getLsbD_of_ge a (64 + i) (by omega)
  simp [nodeLo1, WotsCarry.wcOr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, ha]

theorem nodeHiBit_wcOr (n : Node) (a : BitVec 64) : nodeHiBit (WotsCarry.wcOr n a) = nodeHiBit n := by
  have ha : a.getLsbD 128 = false := BitVec.getLsbD_of_ge a 128 (by omega)
  simp [nodeHiBit, nodeHi, WotsCarry.wcOr, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, ha]

theorem wcOr_wcOr (n : Node) (a b : BitVec 64) :
    WotsCarry.wcOr (WotsCarry.wcOr n a) b = WotsCarry.wcOr n (a ||| b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [WotsCarry.wcOr, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  cases n.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> simp

theorem wcOr_zero (n : Node) : WotsCarry.wcOr n 0 = n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [WotsCarry.wcOr, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]

theorem wcOrSig_zero (p : ParsedSig) : wcOrSig p 0 = p := by
  refine ParsedSig.ext' rfl rfl rfl rfl ?_
  funext k
  simp only [wcOrSig]
  split
  · exact wcOr_zero _
  · rfl

/-- `narrNodeOf` of a carry restoration: only node `179` (Merkle slot `40`) changes. -/
theorem narrNodeOf_wcOrSig (p : ParsedSig) (a : BitVec 64) (i : Nat) :
    narrNodeOf (wcOrSig p a) i = if i = 179 then WotsCarry.wcOr (narrNodeOf p 179) a else narrNodeOf p i := by
  by_cases h179 : i = 179
  · subst h179; rw [if_pos rfl]; rfl
  · rw [if_neg h179]
    unfold narrNodeOf
    split_ifs with h1 h2 h3 h4 <;> try rfl
    simp only [wcOrSig]
    split_ifs with h5
    · exfalso; simp only [GC_SLOT] at h5; omega
    · rfl

/-- The merged layers' auth paths do not contain the carry slot `40` (`htAuthBase l + i < 32`). -/
theorem htAuthOf_wcOrSig {l : Nat} (hl : l < 3) (p : ParsedSig) (a : BitVec 64) :
    htAuthOf (wcOrSig p a) l = htAuthOf p l := by
  unfold htAuthOf
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hlt : htAuthBase l + i < 32 := by interval_cases l <;> simp only [htAuthBase, htHeight] at hi ⊢ <;> omega
  split
  · simp only [wcOrSig]
    rw [if_neg (by simp only [GC_SLOT]; omega)]
  · rfl

/-- Chain `i` of the reconstructed HT chains is read from the `NARR` of the restored signature (the carry only
    touches Merkle slot `40`). -/
theorem narr_reconstruct_getElem_wc (p : ParsedSig) (acc : BitVec 64) {l : Nat} (hl : l < 4) (v : WotsDigits)
    (i : Nat) (hi : i < (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l))[i] =
      narrNodeOf (wcOrSig p acc) (chainIdxNat l (14 + htOthBase l) (step1Idx l v) i) :=
  narr_reconstruct_getElem (wcOrSig p acc) hl v i hi

/-- `NARR` after a layer's carry stub: `NARR[179].lo0` gained `rest`; every other `NARR` word is unchanged. -/
theorem NarrSigAt.wcOr {p : ParsedSig} {acc rest : BitVec 64} {ranges : List (Nat × Nat)}
    {s t : MachineState} (h : NarrSigAt s (wcOrSig p acc)) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, (r.2 ≤ 0x3000 ∨ 0x4680 ≤ r.1) ∨ (r.1 = 0x4660 ∧ r.2 = 0x4668))
    (h0 : t.getMem (narrW 179 0) = s.getMem (narrW 179 0) ||| rest) :
    NarrSigAt t (wcOrSig p (acc ||| rest)) := by
  have key : ∀ i k, i < N_NARR → k < 32 → (i ≠ 179 ∨ 8 ≤ k) → t.getMem (narrW i k) = s.getMem (narrW i k) :=
    fun i k hi hk hik => hm _ (fun r hrr => by
      have := hr r hrr; rw [narrW_toNat hi hk]; unfold N_NARR at hi; omega)
  intro i hi
  obtain ⟨e0, e8, e16⟩ := h i hi
  rw [narrNodeOf_wcOrSig] at e0 e8 e16 ⊢
  by_cases h179 : i = 179
  · subst h179
    rw [if_pos rfl] at e0 e8 e16 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, e0, ← wcOr_wcOr, nodeLo0_wcOr (WotsCarry.wcOr _ acc) rest]
    · rw [key 179 8 hi (by decide) (Or.inr (by decide)), e8, ← wcOr_wcOr, nodeLo1_wcOr (WotsCarry.wcOr _ acc) rest]
    · rw [key 179 16 hi (by decide) (Or.inr (by decide)), e16, ← wcOr_wcOr,
        nodeHiBit_wcOr (WotsCarry.wcOr _ acc) rest]
  · rw [if_neg h179] at e0 e8 e16 ⊢
    exact ⟨by rw [key i 0 hi (by decide) (Or.inl h179), e0], by rw [key i 8 hi (by decide) (Or.inr (by decide)), e8],
      by rw [key i 16 hi (by decide) (Or.inr (by decide)), e16]⟩

/-! ### Bit algebra of the carry stub -/

open WotsCarry in
theorem wc_w0 (l : Nat) (a : BitVec 256) :
    a.extractLsb' 0 64 ^^^ ((a.extractLsb' 0 64 >>> (64 - wX l)) <<< (64 - wX l)) =
      (a &&& ~~~ wotsMask l).extractLsb' 0 64 := by
  have hx := wX_le l; have hx1 := wX_pos l; have hy := wY_le l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_not, wotsMask_getLsbD]
  by_cases h : i < 64 - wX l
  · have h1 : ¬ (64 - wX l ≤ i ∧ i < 64) := by omega
    have h2 : ¬ (136 - wY l ≤ i ∧ i < 136) := by unfold wY at *; omega
    simp [h, hi, show i < 256 by omega]
    intro _; unfold wY at *; omega
  · have h1 : (64 - wX l ≤ i ∧ i < 64) := by omega
    have e : 64 - wX l + (i - (64 - wX l)) = i := by omega
    simp [h, hi, h1, e, show i < 256 by omega]

open WotsCarry in
theorem wc_w2 (l : Nat) (a : BitVec 256) :
    a.extractLsb' 128 64 ^^^ (a.extractLsb' 128 64 &&& 255#64) =
      (a &&& ~~~ wotsMask l).extractLsb' 128 64 := by
  have hx := wX_le l; have hx1 := wX_pos l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h255 : (255#64 : BitVec 64).getLsbD i = decide (i < 8) := by
    rw [show (255#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_two_pow_sub_one]; simp [hi]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not,
    wotsMask_getLsbD, h255]
  unfold wY
  by_cases h : i < 8
  · have h2 : (136 - 8 ≤ 128 + i ∧ 128 + i < 136) := by omega
    simp [h, hi, h2, show 128 + i < 256 by omega]
  · simp [h, hi, show 128 + i < 256 by omega]
    intro _; omega

open WotsCarry in
theorem wc_w1 (l : Nat) (a : BitVec 256) :
    (a &&& ~~~ wotsMask l).extractLsb' 64 64 = a.extractLsb' 64 64 := by
  have hx := wX_le l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, wotsMask_getLsbD]
  unfold wY
  have h1 : ¬ (64 - wX l ≤ 64 + i ∧ 64 + i < 64) := by omega
  have h2 : ¬ (136 - 8 ≤ 64 + i ∧ 64 + i < 136) := by omega
  simp [hi, h2, show 64 + i < 256 by omega]

open WotsCarry in
theorem wc_rest (l : Nat) (a : BitVec 256) :
    ((a.extractLsb' 0 64 >>> (64 - wX l)) ||| ((a.extractLsb' 128 64 &&& 255#64) <<< (64 - (64 - wX l)))) <<<
        wOff l = wotsRest l a := by
  have hx := wX_le l; have hx1 := wX_pos l; have ho := wOff_le l; have ho1 := wOff_ge l
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h255 : ∀ i, (255#64 : BitVec 64).getLsbD i = decide (i < 8 ∧ i < 64) := by
    intro i
    rw [show (255#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_two_pow_sub_one]; by_cases h : i < 64 <;> simp [h] <;> omega
  rw [wotsRest_getLsbD]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, h255]
  unfold wY
  have e64 : 64 - (64 - wX l) = wX l := by omega
  rw [e64]
  by_cases h1 : j < wOff l
  · have a1 : ¬ (wOff l ≤ j ∧ j < wOff l + wX l) := by omega
    have a2 : ¬ (wOff l + wX l ≤ j ∧ j < wOff l + wX l + 8) := by omega
    simp [h1, hj, a1, a2]
  · by_cases h2 : j < wOff l + wX l
    · have a1 : (wOff l ≤ j ∧ j < wOff l + wX l) := by omega
      have a2 : ¬ (wOff l + wX l ≤ j ∧ j < wOff l + wX l + 8) := by omega
      have e1 : 64 - wX l + (j - wOff l) < 64 := by omega
      have e2 : j - wOff l < wX l := by omega
      simp [h1, hj, a1, a2, e1, e2, show 0 + (64 - wX l + (j - wOff l)) = 64 - wX l + (j - wOff l) by omega]
    · by_cases h3 : j < wOff l + wX l + 8
      · have a1 : ¬ (wOff l ≤ j ∧ j < wOff l + wX l) := by omega
        have a2 : (wOff l + wX l ≤ j ∧ j < wOff l + wX l + 8) := by omega
        have e1 : ¬ (64 - wX l + (j - wOff l) < 64) := by omega
        have e2 : ¬ (j - wOff l < wX l) := by omega
        have e3 : j - wOff l - wX l < 8 := by omega
        have e4 : 128 + (j - wOff l - wX l) = 136 - 8 + (j - (wOff l + wX l)) := by omega
        simp [h1, hj, a1, a2, e1, e2, e3, e4, show j - wOff l - wX l < 64 by omega]
        intro _; omega
      · have a1 : ¬ (wOff l ≤ j ∧ j < wOff l + wX l) := by omega
        have a2 : ¬ (wOff l + wX l ≤ j ∧ j < wOff l + wX l + 8) := by omega
        have e1 : ¬ (64 - wX l + (j - wOff l) < 64) := by omega
        have e2 : ¬ (j - wOff l < wX l) := by omega
        have e3 : ¬ (j - wOff l - wX l < 8) := by omega
        simp [h1, hj, a1, a2, e1, e2, e3]

/-- The stub's shift `t3 = sltiu(gp, 2) + 60 = 64 - wX l`. -/
theorem wc_k (l : Nat) (hl : l < 4) :
    ((if (BitVec.ofNat 64 l).ult 2#64 = true then (1 : Word) else 0) + 60#64).toNat % 64 = 64 - WotsCarry.wX l := by
  interval_cases l <;> decide

/-- The stub's `t6 = 64 - t3 = wX l`. -/
theorem wc_k2 (l : Nat) (hl : l < 4) :
    (64#64 - ((if (BitVec.ofNat 64 l).ult 2#64 = true then (1 : Word) else 0) + 60#64)).toNat % 64 =
      64 - (64 - WotsCarry.wX l) := by
  interval_cases l <;> decide

/-- The stub's field offset `t6 = 11 l + 16 + [l = 3] = wOff l`. -/
theorem wc_off (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l <<< ((3#64 : Word).toNat % 64) + BitVec.ofNat 64 l <<< ((1#64 : Word).toNat % 64) +
          BitVec.ofNat 64 l + 16#64 +
        if (BitVec.ofNat 64 l + 18446744073709551613#64).ult 1#64 = true then (1 : Word) else 0).toNat % 64 =
      WotsCarry.wOff l := by
  interval_cases l <;> decide

/-! ### `_start` HT-loop blocks -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private def vrBlkHtInit  : List (BitVec 32) := (verifyTopCode.drop 264).take 1
private def vrBlkHtAddr  : List (BitVec 32) := (verifyTopCode.drop 265).take 12
private def vrBlkHtHdrA  : List (BitVec 32) := (verifyTopCode.drop 277).take 19
private def vrBlkHtCtr   : List (BitVec 32) := (verifyTopCode.drop 296).take 5
private def vrBlkHtHdrB  : List (BitVec 32) := (verifyTopCode.drop 301).take 13
private def vrBlkHtJ     : List (BitVec 32) := (verifyTopCode.drop 314).take 1
private def vrBlkHtDw    : List (BitVec 32) := (verifyTopCode.drop 315).take 1
private def vrBlkHtChk   : List (BitVec 32) := (verifyTopCode.drop 317).take 1
private def vrBlkHtPreA  : List (BitVec 32) := (verifyTopCode.drop 318).take 2
private def vrBlkHtPreB  : List (BitVec 32) := (verifyTopCode.drop 320).take 4
private def vrBlkHtPost  : List (BitVec 32) := (verifyTopCode.drop 325).take 4

shrincs_block vrSymHtInit := symRun {} vrBlkHtInit 0x1000#64 4
shrincs_block vrSymHtAddr := symRun {} vrBlkHtAddr 0x1000#64 16
shrincs_block vrSymHtHdrA := symRun {} vrBlkHtHdrA 0x1000#64 24
shrincs_block vrSymHtCtr  := symRun {} vrBlkHtCtr  0x1000#64 8
shrincs_block vrSymHtHdrB := symRun {} vrBlkHtHdrB 0x1000#64 16
shrincs_block vrSymHtJ    := symRun {} vrBlkHtJ    0x1000#64 4
shrincs_block vrSymHtDw   := symRun {} vrBlkHtDw   0x1000#64 4
shrincs_block vrSymHtChk  := symRun {} vrBlkHtChk  0x1000#64 4
shrincs_block vrSymHtPreA := symRun {} vrBlkHtPreA 0x1000#64 4
shrincs_block vrSymHtPreB := symRun {} vrBlkHtPreB 0x1000#64 8
shrincs_block vrSymHtPost := symRun {} vrBlkHtPost 0x1000#64 8

private theorem vrIndepHtInit : allPcIndep vrBlkHtInit = true := rfl
private theorem vrIndepHtAddr : allPcIndep vrBlkHtAddr = true := rfl
private theorem vrIndepHtHdrA : allPcIndep vrBlkHtHdrA = true := rfl
private theorem vrIndepHtCtr  : allPcIndep vrBlkHtCtr  = true := rfl
private theorem vrIndepHtHdrB : allPcIndep vrBlkHtHdrB = true := rfl
private theorem vrIndepHtJ    : allPcIndep vrBlkHtJ    = true := rfl
private theorem vrIndepHtDw   : allPcIndep vrBlkHtDw   = true := rfl
private theorem vrIndepHtChk  : allPcIndep vrBlkHtChk  = true := rfl
private theorem vrIndepHtPreA : allPcIndep vrBlkHtPreA = true := rfl
private theorem vrIndepHtPreB : allPcIndep vrBlkHtPreB = true := rfl
private theorem vrIndepHtPost : allPcIndep vrBlkHtPost = true := rfl

private theorem vrPresHtInit : regFilePreserved [.x3] vrSymHtInit.res.st.regs = true := rfl
private theorem vrPresHtAddr : regFilePreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26]
    vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtHdrA : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdrA.res.st.regs = true := rfl
private theorem vrPresHtCtr  : regFilePreserved [.x5, .x7] vrSymHtCtr.res.st.regs = true := rfl
private theorem vrPresHtHdrB : regFilePreserved [.x5, .x10, .x11, .x12, .x28] vrSymHtHdrB.res.st.regs = true := rfl
private theorem vrPresHtJ    : regFilePreserved [] vrSymHtJ.res.st.regs = true := rfl
private theorem vrPresHtDw   : regFilePreserved [.x10] vrSymHtDw.res.st.regs = true := rfl
private theorem vrPresHtChk  : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
private theorem vrPresHtPreA : regFilePreserved [.x5] vrSymHtPreA.res.st.regs = true := rfl
private theorem vrPresHtPreB : regFilePreserved [.x9, .x24, .x25] vrSymHtPreB.res.st.regs = true := rfl
private theorem vrPresHtPost : regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

private theorem vrMemNilHtInit : vrSymHtInit.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtCtr  : vrSymHtCtr.res.st.mem = [] := rfl
private theorem vrMemNilHtJ    : vrSymHtJ.res.st.mem = [] := rfl
private theorem vrMemNilHtDw   : vrSymHtDw.res.st.mem = [] := rfl
private theorem vrMemNilHtChk  : vrSymHtChk.res.st.mem = [] := rfl
private theorem vrMemNilHtPreB : vrSymHtPreB.res.st.mem = [] := rfl
private theorem vrMemNilHtPost : vrSymHtPost.res.st.mem = [] := rfl

private theorem vrCallDw : ∀ s : MachineState, s.pc = TP 316 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_decode_wots) :=
  Steps.of_jal_ra_code codeAt_verifyTop 316 0x650000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallVt : ∀ s : MachineState, s.pc = TP 324 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_verifyTop 324 0x065000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### The carry stub (`0x22c0`, verify words `1200..1232`)

`0: ld t4, 64(s10); 1: bgeu t2, t4, ver_fail; 2: ecall` (`H_wots`); `3..31`: `t3 = 64 - wX l`,
`x0 = HOUT[0] >> t3`, `HOUT[0] ^= x0 << t3`, `y = HOUT[2] & 255`, `HOUT[2] ^= y`, `field = x0 | y << wX l`,
`t6 = 11 l + 16 + [l = 3] = wOff l`, `NARR[179].lo0 |= field << t6`; `32: j 0x14ec` (word `315`). -/

private abbrev WP (k : Nat) : Word := 0x22c0#64 + BitVec.ofNat 64 (4 * k)

private def wcLit : List (BitVec 32) := [
  0x040d3e83#32, 0xabd3fa63#32, 0x00000073#32, 0x000012b7#32, 0x2002b303#32, 0x0021be13#32, 0x03ce0e13#32,
  0x01c35eb3#32, 0x01ce9f33#32, 0x01e34333#32, 0x2062b023#32, 0x2102b303#32, 0x0ff37f13#32, 0x01e34333#32,
  0x2062b823#32, 0x04000f93#32, 0x41cf8fb3#32, 0x01ff1f33#32, 0x01eeeeb3#32, 0x00319f93#32, 0x00119f13#32,
  0x01ef8fb3#32, 0x003f8fb3#32, 0x010f8f93#32, 0xffd18f13#32, 0x001f3f13#32, 0x01ef8fb3#32, 0x01fe9eb3#32,
  0x000042b7#32, 0x6602b303#32, 0x01d36333#32, 0x6662b023#32, 0x9acff06f#32]
set_option maxRecDepth 100000 in
private theorem codeAt_wc : CodeAt verifyImage 0x22c0#64 wcLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def wcBlk0 : List (BitVec 32) := (wcLit.drop 0).take 2
private def wcBlk3a : List (BitVec 32) := (wcLit.drop 3).take 12
private def wcBlk3b : List (BitVec 32) := (wcLit.drop 15).take 18
shrincs_block wcSym0 := symRun {} wcBlk0 0x1000#64 6
shrincs_block wcSym3a := symRun {} wcBlk3a 0x1000#64 16
shrincs_block wcSym3b := symRun {} wcBlk3b 0x1000#64 24
set_option maxRecDepth 100000 in
private theorem wcIndep0 : allPcIndep wcBlk0 = true := rfl
set_option maxRecDepth 100000 in
private theorem wcIndep3a : allPcIndep wcBlk3a = true := rfl
set_option maxRecDepth 100000 in
private theorem wcIndep3b : allPcIndep wcBlk3b = true := rfl
private theorem wcPres0 : regFilePreserved [.x29] wcSym0.res.st.regs = true := rfl
private theorem wcPres3a : regFilePreserved [.x5, .x6, .x28, .x29, .x30] wcSym3a.res.st.regs = true := rfl
private theorem wcPres3b : regFilePreserved [.x5, .x6, .x29, .x30, .x31] wcSym3b.res.st.regs = true := rfl
private theorem wcMemNil0 : wcSym0.res.st.mem = [] := rfl

private theorem wc_ecall : wcLit[2]? = some 0x00000073#32 := by decide

/-! ### Hypertree-phase memory invariant -/

/-- `unpack_sig`'s HT counters at `CTRS[l + 1] = ADDR_CTRS + 8 (l + 1)`. -/
def CtrsHtAt (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Memory invariant of the hypertree phase: wire nodes in `NARR`, `HT_PARAMS`, HT counters. -/
def HtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigAt s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s

/-- Ranges avoiding `CTRS[1..5)`, `HT_PARAMS` and `NARR`. -/
def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges, (rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) ∧ (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) ∧
    (rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1)

private theorem htParams_word_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
    bv_ofNat_toNat_small (by omega)]

theorem htParams_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hpar : HtParamsTableAt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) : HtParamsTableAt t := by
  intro l hl
  have hw : ∀ k, k < 128 → t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) := fun k hk =>
    hm _ (fun rng hrng => by
      have := hs rng hrng
      rw [htParams_word_toNat l k hl hk]; omega)
  have hw0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) := by
    have h0 := hw 0 (by decide)
    rwa [BitVec.add_zero] at h0
  have hpl := hpar l hl
  simp only at hpl ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13⟩ := hpl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7,
    (hw 64 (by decide)).trans h8, (hw 72 (by decide)).trans h9, (hw 80 (by decide)).trans h10,
    (hw 104 (by decide)).trans h13⟩

theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (hctr : CtrsHtAt p s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) : CtrsHtAt p t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

theorem NarrSigAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (h : NarrSigAt s p) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1) : NarrSigAt t p :=
  fun i hi => NarrAt.of_memEqOutside hi hm hs (h i hi)

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  ⟨NarrSigAt.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).1)⟩

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- Memory written while the counter of a layer is resolved: `HBUF`, `HOUT`, `DIGITS` and `NARR[179].lo0` (the
    carried bits). -/
def htResMem : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318), (0x4660, 0x4668)]

/-- The counters of the layers `≥ l0` (not yet resolved) are still `unpack_sig`'s. -/
def CtrsFrom (p : ParsedSig) (l0 : Nat) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, l0 ≤ l.val →
    s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Hypertree invariant for the layers `≥ l0`: the wire nodes with the carried bits `acc` restored in `NARR`,
    `HT_PARAMS`, the counters not yet resolved. -/
def HtInvFrom (p : ParsedSig) (acc : BitVec 64) (l0 : Nat) (s : MachineState) : Prop :=
  NarrSigAt s (wcOrSig p acc) ∧ HtParamsTableAt s ∧ CtrsFrom p l0 s

theorem HtInv.from0 {p : ParsedSig} {s : MachineState} (h : HtInv p s) : HtInvFrom p 0 0 s :=
  ⟨by rw [wcOrSig_zero]; exact h.1, h.2.1, fun l _ => h.2.2 l⟩

theorem HtInvFrom.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {acc : BitVec 64} {l0 : Nat}
    {s t : MachineState} (h : HtInvFrom p acc l0 s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) :
    HtInvFrom p acc l0 t :=
  ⟨NarrSigAt.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   fun l hl0 => by
     have hl : l.val < 4 := l.isLt
     rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
       have := (hs rng hrng).1
       rw [bv_ofNat_toNat_small (by omega)]; omega)]
     exact h.2.2 l hl0⟩

theorem HtInvFrom.of_memEq {p : ParsedSig} {acc : BitVec 64} {l0 : Nat} {s t : MachineState}
    (h : HtInvFrom p acc l0 s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInvFrom p acc l0 t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- Resolving the counter of layer `l` (carried bits now `acc'`) keeps the invariant for the later layers. -/
theorem HtInvFrom.resolve {p : ParsedSig} {acc acc' : BitVec 64} {l : Nat} {s t : MachineState}
    (h : HtInvFrom p acc l s) (hm : MemEqOutside htResMem s t) (hn : NarrSigAt t (wcOrSig p acc')) :
    HtInvFrom p acc' (l + 1) t := by
  refine ⟨hn, htParams_of_memEqOutside h.2.1 hm ?_, fun j hj => ?_⟩
  · intro rng hrng
    simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · have hj4 : j.val < 4 := j.isLt
    rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (j.val + 1))) (fun rng hrng => by
      rw [bv_ofNat_toNat_small (by omega)]
      simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)]
    exact h.2.2 j (by omega)

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
private theorem htSafe_dw : HtSafe decodeWotsMem := by unfold HtSafe decodeWotsMem; decide
private theorem htSafe_preA : HtSafe [(0x1380, 0x1388)] := by unfold HtSafe; decide
private theorem htSafe_vt {sp : Word} (hsp : 0x6000 ≤ sp.toNat) : HtSafe (htVerTreeMem sp) := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### Per-layer pre-hash (`ver_ht_loop` → word `314`, `49` steps) -/

private theorem htPre_spec (l remPos ctrL : Nat) (cur : Node × Node) (s : MachineState)
    (hl : l < 4) (hrem : remPos < 2 ^ 37) (hctrB : ctrL < 2 ^ 24)
    (hpc : s.pc = TP 265)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hpar0 : HtParamsTableAt s)
    (hcell : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 ctrL) :
    ∃ s4 : MachineState, Steps verifyImage s 49 49 s4 ∧
      s4.pc = TP 314 ∧
      hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) ctrL
        cur.1 cur.2 ∧
      hashArgumentsValid s4 = true ∧ s4.getReg .x5 = 0#64 ∧ s4.getReg .x12 = ADDR_HOUT ∧
      s4.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
      s4.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      s4.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      s4.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      s4.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
      s4.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      s4.getReg .x7 = BitVec.ofNat 64 ctrL ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 ∧
      MemEqOutside [(0x1000, 0x1040)] s s4 := by
  have hsubAddr : CodeAt verifyImage (TP 265) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 265 12 (by rw [verifyTopCode_len]; decide)
  have hsubHdrA : CodeAt verifyImage (TP 277) vrBlkHtHdrA :=
    CodeAt.sub codeAt_verifyTop 277 19 (by rw [verifyTopCode_len]; decide)
  have hsubCtr : CodeAt verifyImage (TP 296) vrBlkHtCtr :=
    CodeAt.sub codeAt_verifyTop 296 5 (by rw [verifyTopCode_len]; decide)
  have hsubHdrB : CodeAt verifyImage (TP 301) vrBlkHtHdrB :=
    CodeAt.sub codeAt_verifyTop 301 13 (by rw [verifyTopCode_len]; decide)
  have hpar := hpar0 l hl
  simp only at hpar
  obtain ⟨hp0, _, _, _, _, _, _, _, _, hp72, _, hp104⟩ := hpar
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have haddr : BitVec.ofNat 64 l <<< 7 + 11264#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have haddr72 : BitVec.ofNat 64 l <<< 7 + 11336#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 72#64 := by
    interval_cases l <;> decide
  have haddr104 : BitVec.ofNat 64 l <<< 7 + 11368#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 104#64 := by
    interval_cases l <;> decide
  have hcaddr : BitVec.ofNat 64 l <<< 3 + 4952#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  -- 1. HtAddr [265..276]
  have hoblA : vrSymHtAddr.res.obligs s := by
    simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh7]
    interval_cases l <;> decide
  have hst1 : Steps verifyImage s 12 12 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc hoblA
  set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (TP 265 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 277 := by
    simp only [hs1d, SymState.toState_pc, vrSymHtAddr.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26] s s1 :=
    SymState.regsPreserved vrPresHtAddr s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtAddr s _
  have hs1_26 : s1.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr]
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr, hp0]
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr72, hp72]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr104, hp104]
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4, hsh7,
      haddr, hp0, hmod]
    exact bv_and_two_pow_sub_one hrem (by omega)
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4, hsh7,
      haddr, hp0, hmod]
    exact bv_ofNat_shr (lt_trans hrem (by decide))
  -- 2. HtHdrA [277..295] (`hwots_child_to_hbuf`): lo128 of CHILD[0], CHILD[1] → HBUF[16..48), zero
  --    HBUF[48..64), `t3 = (nhi0 | nhi1 << 1) << 48`, tree → HBUF[8]
  have hst2 : Steps verifyImage s1 19 19 _ := symRun_reloc vrSymHtHdrA vrIndepHtHdrA hsubHdrA s1 hpc1 trivial
  set s2 := vrSymHtHdrA.res.st.toState s1 (vrSymHtHdrA.res.pc.eval s1 + (TP 277 - 0x1000#64)) with hs2d
  have hpc2 : s2.pc = TP 296 := by
    simp only [hs2d, SymState.toState_pc, vrSymHtHdrA.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved vrPresHtHdrA s1 _
  obtain ⟨hC0, hC8, hC16, hC32, hC40, hC48⟩ := hC
  have hs2_28 : s2.getReg .x28 =
      (BitVec.ofNat 64 (nodeHiBit cur.1) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 1)) <<< 48 := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
    simp only [hs2d, SymState.toState_getReg, vrSymHtHdrA.res, RegFile.get, E.eval, BinOp.eval, hsh1, hsh48,
      hmem1]
    rw [show (10832#64 : Word) = ADDR_CHILD + 16#64 from rfl, show (10864#64 : Word) = ADDR_CHILD + 48#64 from rfl,
      hC16, hC48]
  have hs2_6 : s2.getReg .x6 = 0x1000#64 := by simp [hs2d, vrSymHtHdrA.res, RegFile.get, E.eval]
  have hm2 : ∀ a : Word, s2.getMem a = memEval s1 vrSymHtHdrA.res.st.mem a := fun a =>
    SymState.toState_getMem _ _ _ a
  -- 3. HtCtr [296..300]: t2 = CTRS[l + 1]
  have hoblC : vrSymHtCtr.res.obligs s2 := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    simp only [Result.obligs, vrSymHtCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_3, hsh3]
    interval_cases l <;> decide
  have hst3 : Steps verifyImage s2 5 5 _ := symRun_reloc vrSymHtCtr vrIndepHtCtr hsubCtr s2 hpc2 hoblC
  set s3 := vrSymHtCtr.res.st.toState s2 (vrSymHtCtr.res.pc.eval s2 + (TP 296 - 0x1000#64)) with hs3d
  have hpc3 : s3.pc = TP 301 := by
    simp only [hs3d, SymState.toState_pc, vrSymHtCtr.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x5, .x7] s2 s3 := SymState.regsPreserved vrPresHtCtr s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilHtCtr s2 _
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 ctrL := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    have hc := hcell
    have hm2c : s2.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
        s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) := by
      rw [hm2]
      have hne : ∀ kv ∈ vrSymHtHdrA.res.st.mem, BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) ≠ kv.1.eval s1 := by
        intro kv hkv
        simp only [vrSymHtHdrA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval]; interval_cases l <;> decide)
      rw [memEval_eq_of_ne s1 _ _ hne, hmem1]
    simp only [hs3d, SymState.toState_getReg, vrSymHtCtr.res, RegFile.get, E.eval, BinOp.eval, hs2_3, hsh3,
      hcaddr, hm2c, hc]
  -- 4. HtHdrB [301..313]: w0 → HBUF[0], a0 = HBUF, a1 = 64, a2 = HOUT
  have hs3_6 : s3.getReg .x6 = 0x1000#64 := by rw [hregs3 .x6 (by decide), hs2_6]
  have hoblB : vrSymHtHdrB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtHdrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6]
    decide
  have hst4 : Steps verifyImage s3 13 13 _ := symRun_reloc vrSymHtHdrB vrIndepHtHdrB hsubHdrB s3 hpc3 hoblB
  set s4 := vrSymHtHdrB.res.st.toState s3 (vrSymHtHdrB.res.pc.eval s3 + (TP 301 - 0x1000#64)) with hs4d
  have hpc4 : s4.pc = TP 314 := by
    simp only [hs4d, SymState.toState_pc, vrSymHtHdrB.res, E.eval]; decide
  have hregs4 : RegsPreserved [.x5, .x10, .x11, .x12, .x28] s3 s4 := SymState.regsPreserved vrPresHtHdrB s3 _
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_HOUT := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval, ADDR_HOUT]
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval]
  have hregs_all : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 := by
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs2.mono (by decide))
    exact hregs1.mono (by decide)
  have hm4 : ∀ a : Word, s4.getMem a = memEval s3 vrSymHtHdrB.res.st.mem a := fun a =>
    SymState.toState_getMem _ _ _ a
  have hmemB : MemEqOutside [(0x1000, 0x1040)] s s4 := by
    intro a ha
    have h1 := ha (0x1000, 0x1040) List.mem_cons_self
    have hne8 : ∀ kv ∈ vrSymHtHdrA.res.st.mem, a ≠ kv.1.eval s1 := by
      intro kv hkv heq
      simp only [vrSymHtHdrA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval] at heq; rw [heq] at h1; revert h1; decide)
    have hne0 : ∀ kv ∈ vrSymHtHdrB.res.st.mem, a ≠ kv.1.eval s3 := by
      intro kv hkv heq
      simp only [vrSymHtHdrB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv
      simp only [Addr.eval, E.eval, hs3_6] at heq; rw [heq] at h1; revert h1; decide
    rw [hm4, memEval_eq_of_ne s3 _ _ hne0, hmem3, hm2, memEval_eq_of_ne s1 _ _ hne8, hmem1]
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs1 .x3 (by decide), hs3]
  have hs3_3 : s3.getReg .x3 = BitVec.ofNat 64 l := by
    rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), hs1_3]
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    rw [hregs3 .x20 (by decide), hregs2 .x20 (by decide), hs1_20]
  have hs1_18' : s1.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := hs1_18
  have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
  have hs3_28 : s3.getReg .x28 =
      (BitVec.ofNat 64 (nodeHiBit cur.1) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 1)) <<< 48 := by
    rw [hregs3 .x28 (by decide), hs2_28]
  have hq : hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
      ctrL cur.1 cur.2 := by
    rw [hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHWots
    apply mkQuery_congr; intro j hj
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide, hm4]
      simp only [vrSymHtHdrB.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_6, BitVec.add_zero,
        ↓reduceIte, hs3_3, hs3_20, hs3_7, hs3_28, hsh8, hsh12, hsh24]
      exact pack_hwots_w0 l _ _ cur.1 cur.2 (by omega) hleaf_lt hctrB
    all_goals
      first
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide])
      | (rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide])
    all_goals
      rw [hm4]
      simp only [vrSymHtHdrB.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, BitVec.reduceEq,
        ↓reduceIte]
      rw [hmem3, hm2]
      simp only [vrSymHtHdrA.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte, Nat.reduceEqDiff]
    · exact hs1_18'
    · rw [hmem1]; exact hC0
    · rw [hmem1]; exact hC8
    · rw [hmem1]; exact hC32
    · rw [hmem1]; exact hC40
  refine ⟨s4, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl, hpc4, hq,
    hashArgumentsValid_of _ ADDR_HBUF ADDR_HOUT 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide), hs4_5, hs4_12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hregs_all, hmemB⟩
  · rw [hregs4 .x8 (by decide), hregs3 .x8 (by decide), hregs2 .x8 (by decide), hs1_8]
  · rw [hregs4 .x18 (by decide), hregs3 .x18 (by decide), hregs2 .x18 (by decide), hs1_18]
  · rw [hregs4 .x19 (by decide), hregs3 .x19 (by decide), hregs2 .x19 (by decide), hs1_19]
  · rw [hregs4 .x20 (by decide), hs3_20]
  · rw [hregs4 .x21 (by decide), hregs3 .x21 (by decide), hregs2 .x21 (by decide), hs1_21]
  · rw [hregs4 .x26 (by decide), hregs3 .x26 (by decide), hregs2 .x26 (by decide), hs1_26]
  · rw [hregs4 .x7 (by decide), hs3_7]

/-! ### Word `314` (`j 0x22c0`) and the counter-range guard (stub words `0..1`) -/

private theorem bv_ofNat_ult_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

/-- `[314]` `j 0x22c0`, then stub words `0..1`: `t4 = HT_PARAMS[l].maxCtr`; `bgeu t2, t4, ver_fail`. -/
private theorem htGuard_steps (l c : Nat) (s : MachineState) (hl : l < 4) (hc : c < 2 ^ 24)
    (hpc : s.pc = TP 314) (hs7 : s.getReg .x7 = BitVec.ofNat 64 c)
    (hs26 : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hmax : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64) = BitVec.ofNat 64 (htMaxCtr l)) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (if c < htMaxCtr l then WP 2 else TP 350) ∧
      RegsPreserved [.x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubJ : CodeAt verifyImage (TP 314) vrBlkHtJ :=
    CodeAt.sub codeAt_verifyTop 314 1 (by rw [verifyTopCode_len]; decide)
  have hstJ : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtJ vrIndepHtJ hsubJ s hpc trivial
  set s1 := vrSymHtJ.res.st.toState s (vrSymHtJ.res.pc.eval s + (TP 314 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = WP 0 := by simp only [hs1d, SymState.toState_pc, vrSymHtJ.res, E.eval]; decide
  have hr1 : RegsPreserved [] s s1 := SymState.regsPreserved vrPresHtJ s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtJ s _
  have hs1_26 : s1.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by rw [hr1 .x26 (by simp), hs26]
  have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 c := by rw [hr1 .x7 (by simp), hs7]
  have hobl : wcSym0.res.obligs s1 := by
    simp only [Result.obligs, wcSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_26]
    interval_cases l <;> decide
  have hst0 := symRun_reloc wcSym0 wcIndep0 (CodeAt.sub codeAt_wc 0 2 (by decide)) s1 hpc1 hobl
  set t := wcSym0.res.st.toState s1 (wcSym0.res.pc.eval s1 + (WP 0 - 0x1000#64)) with ht
  have hmaxB : htMaxCtr l < 2 ^ 24 := Nat.lt_of_le_of_lt (htMaxCtr_le l) (by decide)
  have hmax1 : s1.getMem (s1.getReg .x26 + 64#64) = BitVec.ofNat 64 (htMaxCtr l) := by rw [hs1_26, hm1, hmax]
  refine ⟨t, Steps.of_eq (hstJ.trans hst0) rfl rfl, ?_, ?_, ?_⟩
  · simp only [ht, SymState.toState_pc, wcSym0.res, E.eval, CmpOp.eval, BinOp.eval, hs1_7, hmax1]
    rw [bv_ofNat_ult_small (by omega) (by omega)]
    by_cases h : c < htMaxCtr l
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; decide
  · exact hr1.trans (SymState.regsPreserved wcPres0 s1 _) (fun _ h => by simp at h) (fun _ h => h)
  · intro a; rw [SymState.memEq_of_nil wcMemNil0 s1 _ a, hm1]

private theorem hashInput_congr {s t : MachineState} (h10 : t.getReg .x10 = s.getReg .x10)
    (h11 : t.getReg .x11 = s.getReg .x11) (hm : ∀ a, t.getMem a = s.getMem a) : hashInput t = hashInput s := by
  have hrb : ∀ b k, readBuffer t b k = readBuffer s b k := fun b k =>
    readBuffer_eq_of_getByte t s b k (fun j _ => by unfold MachineState.getByte; rw [hm])
  unfold hashInput
  rw [h11, h10]
  simp only [hrb]

private theorem hashArgumentsValid_congr {s t : MachineState} (h10 : t.getReg .x10 = s.getReg .x10)
    (h11 : t.getReg .x11 = s.getReg .x11) (h12 : t.getReg .x12 = s.getReg .x12) :
    hashArgumentsValid t = hashArgumentsValid s := by
  unfold hashArgumentsValid; rw [h10, h11, h12]

/-! ### Stub words `3..32`: clear the carried bits in `HOUT`, OR them into `NARR[179].lo0` -/

/-- `t3 = sltiu(gp, 2) + 60 = 64 - wX l` as a word. -/
theorem wc_t3 (l : Nat) (hl : l < 4) :
    ((if (BitVec.ofNat 64 l).ult 2#64 = true then (1 : Word) else 0) + 60#64) =
      BitVec.ofNat 64 (64 - WotsCarry.wX l) := by
  interval_cases l <;> decide

/-- `64 - t3 = wX l` as a shift amount. -/
theorem wc_sub (l : Nat) (hl : l < 4) :
    ((64#64 : Word) - BitVec.ofNat 64 (64 - WotsCarry.wX l)).toNat % 64 = 64 - (64 - WotsCarry.wX l) := by
  interval_cases l <;> decide

/-- The state after stub words `3..14` (`HOUT` words `0` and `2` cleared). -/
private abbrev wc3aOut (u : MachineState) : MachineState :=
  wcSym3a.res.st.toState u (wcSym3a.res.pc.eval u + (WP 3 - 0x1000#64))

/-- The state after stub words `15..32` (`NARR[179].lo0 |= rest`, back to word `315`). -/
private abbrev wc3bOut (u : MachineState) : MachineState :=
  wcSym3b.res.st.toState u (wcSym3b.res.pc.eval u + (WP 15 - 0x1000#64))

private theorem wc3a_run (u : MachineState) (hpc : u.pc = WP 3) : Steps verifyImage u 12 12 (wc3aOut u) :=
  Steps.of_eq (symRun_reloc wcSym3a wcIndep3a (CodeAt.sub codeAt_wc 3 12 (by decide)) u hpc trivial) rfl rfl

private theorem wc3b_run (u : MachineState) (hpc : u.pc = WP 15) : Steps verifyImage u 18 18 (wc3bOut u) :=
  Steps.of_eq (symRun_reloc wcSym3b wcIndep3b (CodeAt.sub codeAt_wc 15 18 (by decide)) u hpc trivial) rfl rfl

private theorem wc3a_pc (u : MachineState) : (wc3aOut u).pc = WP 15 := by
  simp only [wc3aOut, SymState.toState_pc, wcSym3a.res, E.eval]; decide

private theorem wc3b_pc (u : MachineState) : (wc3bOut u).pc = TP 315 := by
  simp only [wc3bOut, SymState.toState_pc, wcSym3b.res, E.eval]; decide

private theorem wc3a_frame (u : MachineState) :
    MemEqOutside [(0x1200, 0x1208), (0x1210, 0x1218)] u (wc3aOut u) := by
  apply SymState.memEqOutside
  intro kv hkv x hx
  have hx1 := hx (0x1200, 0x1208) (by simp)
  have hx2 := hx (0x1210, 0x1218) (by simp)
  simp only [wcSym3a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl <;>
    (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at hx1 hx2; revert hx1 hx2; decide)

private theorem wc3b_frame (u : MachineState) : MemEqOutside [(0x4660, 0x4668)] u (wc3bOut u) := by
  apply SymState.memEqOutside
  intro kv hkv x hx
  have hx1 := hx (0x4660, 0x4668) (by simp)
  simp only [wcSym3b.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  subst hkv
  simp only [Addr.eval, E.eval]; intro heq; rw [heq] at hx1; revert hx1; decide

set_option maxHeartbeats 1000000 in
private theorem wc3a_w0 (l : Nat) (hl : l < 4) (a : BitVec 256) (u : MachineState)
    (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) (h0 : u.getMem 4608#64 = a.extractLsb' 0 64) :
    (wc3aOut u).getMem 4608#64 = (a &&& ~~~ WotsCarry.wotsMask l).extractLsb' 0 64 := by
  simp only [wc3aOut, SymState.toState_getMem, wcSym3a.res, memEval, Addr.eval, E.eval, BinOp.eval,
    BitVec.reduceEq, ↓reduceIte, hu3, h0, wc_k l hl]
  exact wc_w0 l a

set_option maxHeartbeats 1000000 in
private theorem wc3a_w2 (l : Nat) (a : BitVec 256) (u : MachineState)
    (h2 : u.getMem 4624#64 = a.extractLsb' 128 64) :
    (wc3aOut u).getMem 4624#64 = (a &&& ~~~ WotsCarry.wotsMask l).extractLsb' 128 64 := by
  simp only [wc3aOut, SymState.toState_getMem, wcSym3a.res, memEval, Addr.eval, E.eval, BinOp.eval,
    BitVec.reduceEq, ↓reduceIte, h2]
  exact wc_w2 l a

private theorem wc3a_x28 (l : Nat) (hl : l < 4) (u : MachineState) (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    (wc3aOut u).getReg .x28 = BitVec.ofNat 64 (64 - WotsCarry.wX l) := by
  simp only [wc3aOut, SymState.toState_getReg, wcSym3a.res, RegFile.get, E.eval, BinOp.eval, hu3]
  exact wc_t3 l hl

private theorem wc3a_x29 (l : Nat) (hl : l < 4) (a : BitVec 256) (u : MachineState)
    (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) (h0 : u.getMem 4608#64 = a.extractLsb' 0 64) :
    (wc3aOut u).getReg .x29 = a.extractLsb' 0 64 >>> (64 - WotsCarry.wX l) := by
  simp only [wc3aOut, SymState.toState_getReg, wcSym3a.res, RegFile.get, E.eval, BinOp.eval, hu3, h0, wc_k l hl]

private theorem wc3a_x30 (a : BitVec 256) (u : MachineState) (h2 : u.getMem 4624#64 = a.extractLsb' 128 64) :
    (wc3aOut u).getReg .x30 = a.extractLsb' 128 64 &&& 255#64 := by
  simp only [wc3aOut, SymState.toState_getReg, wcSym3a.res, RegFile.get, E.eval, BinOp.eval, h2]

set_option maxHeartbeats 1000000 in
private theorem wc3b_narr (l : Nat) (hl : l < 4) (a : BitVec 256) (u : MachineState)
    (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) (h28 : u.getReg .x28 = BitVec.ofNat 64 (64 - WotsCarry.wX l))
    (h29 : u.getReg .x29 = a.extractLsb' 0 64 >>> (64 - WotsCarry.wX l))
    (h30 : u.getReg .x30 = a.extractLsb' 128 64 &&& 255#64) :
    (wc3bOut u).getMem 18016#64 = u.getMem 18016#64 ||| WotsCarry.wotsRest l a := by
  simp only [wc3bOut, SymState.toState_getMem, wcSym3b.res, memEval, Addr.eval, E.eval, BinOp.eval,
    BitVec.reduceEq, ↓reduceIte, hu3, h28, h29, h30, wc_sub l hl, wc_off l hl]
  rw [wc_rest l a]

/-- After the `H_wots` answer `a` is in `HOUT` (stub word `3`): `HOUT` becomes `a &&& ~~~ wotsMask l` on its three
    low words, `NARR[179].lo0` gains `wotsRest l a`, and the stub jumps back to word `315`. -/
private theorem htWcarry_steps (l : Nat) (hl : l < 4) (a : BitVec 256) (u : MachineState)
    (hpc : u.pc = WP 3) (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) (hH : HoutAt u a) :
    ∃ t, Steps verifyImage u 30 30 t ∧ t.pc = TP 315 ∧
      t.getMem ADDR_HOUT = (a &&& ~~~ WotsCarry.wotsMask l).extractLsb' 0 64 ∧
      t.getMem (ADDR_HOUT + 8#64) = (a &&& ~~~ WotsCarry.wotsMask l).extractLsb' 64 64 ∧
      t.getMem (ADDR_HOUT + 16#64) = (a &&& ~~~ WotsCarry.wotsMask l).extractLsb' 128 64 ∧
      t.getMem (narrW 179 0) = u.getMem (narrW 179 0) ||| WotsCarry.wotsRest l a ∧
      RegsPreserved [.x5, .x6, .x28, .x29, .x30, .x31] u t ∧
      MemEqOutside [(0x1200, 0x1208), (0x1210, 0x1218), (0x4660, 0x4668)] u t := by
  obtain ⟨hH0, hH8, hH16, _⟩ := hH
  have h0 : u.getMem 4608#64 = a.extractLsb' 0 64 := hH0
  have h2 : u.getMem 4624#64 = a.extractLsb' 128 64 := hH16
  have hm1 := wc3a_frame u
  have hr1 : RegsPreserved [.x5, .x6, .x28, .x29, .x30] u (wc3aOut u) := SymState.regsPreserved wcPres3a u _
  have hm2 := wc3b_frame (wc3aOut u)
  have hr2 : RegsPreserved [.x5, .x6, .x29, .x30, .x31] (wc3aOut u) (wc3bOut (wc3aOut u)) :=
    SymState.regsPreserved wcPres3b _ _
  have hu1_3 : (wc3aOut u).getReg .x3 = BitVec.ofNat 64 l := by rw [hr1 .x3 (by decide), hu3]
  have e0 : ADDR_HOUT = 4608#64 := rfl
  have e8 : ADDR_HOUT + 8#64 = 4616#64 := by decide
  have e16 : ADDR_HOUT + 16#64 = 4624#64 := by decide
  have en : narrW 179 0 = 18016#64 := by decide
  have f2 : ∀ x : Word, x.toNat < 0x4660 ∨ 0x4668 ≤ x.toNat →
      (wc3bOut (wc3aOut u)).getMem x = (wc3aOut u).getMem x := fun x hx => hm2 x (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hx)
  have f1 : ∀ x : Word, (x.toNat < 0x1200 ∨ 0x1208 ≤ x.toNat) → (x.toNat < 0x1210 ∨ 0x1218 ≤ x.toNat) →
      (wc3aOut u).getMem x = u.getMem x := fun x hx hx' => hm1 x (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl
    · exact hx
    · exact hx')
  refine ⟨wc3bOut (wc3aOut u), Steps.of_eq ((wc3a_run u hpc).trans (wc3b_run _ (wc3a_pc u))) rfl rfl,
    wc3b_pc _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, f2 4608#64 (by decide), wc3a_w0 l hl a u hu3 h0]
  · rw [wc_w1, e8, f2 4616#64 (by decide), f1 4616#64 (by decide) (by decide), ← e8]; exact hH8
  · rw [e16, f2 4624#64 (by decide), wc3a_w2 l a u h2]
  · rw [en, wc3b_narr l hl a _ hu1_3 (wc3a_x28 l hl u hu3) (wc3a_x29 l hl a u hu3 h0) (wc3a_x30 a u h2),
      f1 18016#64 (by decide) (by decide)]
  · exact hr1.trans hr2 (by decide) (by decide)
  · intro x hx
    have hx1 := hx (0x1200, 0x1208) (by simp)
    have hx2 := hx (0x1210, 0x1218) (by simp)
    have hx3 := hx (0x4660, 0x4668) (by simp)
    rw [f2 x hx3, f1 x hx1 hx2]

/-! ### Words `315..317`: `mv a0, gp; call decode_wots; beqz a0, ver_fail` -/

/-- `decode_wots` step / cycle bounds (`CodebookHelpers.decodeWots_spec`). -/
def dwMaxSteps : Nat := 267
def dwMaxCycles : Nat := 402

/-- `[315..317]` with the cleared answer `ans` in `HOUT`: `mv a0, gp; call decode_wots; beqz a0, ver_fail`. -/
private theorem htDecode_steps (l : Nat) (ans : BitVec 256) (u : MachineState)
    (hl4 : l < 4) (hpcH : u.pc = TP 315)
    (h0 : u.getMem ADDR_HOUT = ans.extractLsb' 0 64) (h8 : u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (h16 : u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) (hparU : HtParamsTableAt u)
    (hu3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ (s8 : MachineState) (n c : Nat), Steps verifyImage u n c s8 ∧ n ≤ 3 + dwMaxSteps ∧ c ≤ 3 + dwMaxCycles ∧
      RegsPreserved (.x1 :: decodeWotsClob) u s8 ∧ MemEqOutside decodeWotsMem u s8 ∧
      match decodeHWots l ans with
      | none => s8.pc = TP 350
      | some vHt => s8.pc = TP 318 ∧ s8.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
          ∀ ci < htL l, (s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci := by
  have hsubDw : CodeAt verifyImage (TP 315) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 315 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 317) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 317 1 (by rw [verifyTopCode_len]; decide)
  -- [315] mv a0, gp
  have hstDw : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcH trivial
  set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 315 - 0x1000#64)) with hs5d
  have hpc5 : s5.pc = TP 316 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
  have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
    simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, hu3]
  -- [316] call decode_wots
  have hstJ := vrCallDw s5 hpc5
  set s6 := (s5.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_decode_wots with hs6d
  have hm6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
    rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
  have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10]
  have hpar6 : HtParamsTableAt s6 :=
    htParams_of_memEqOutside (ranges := []) hparU (fun a _ => hm6 a) (fun _ h => by simp at h)
  obtain ⟨s7, nDw, cDw, hstDwR, hnDw, hcDw, hpc7', hdwSome, hdwNone, hregs7, hmem7⟩ :=
    decodeWots_spec codeAt_decodeWots_verify l hl4 ans s6 rfl hs6_10 hpar6
      (by rw [hm6]; exact h0) (by rw [hm6]; exact h8) (by rw [hm6]; exact h16)
  have hpc7 : s7.pc = TP 317 := by
    rw [hpc7', hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  -- [317] beqz a0, ver_fail
  have hstChk : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7 trivial
  set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 317 - 0x1000#64)) with hs8d
  have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
  have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
  have hDwAll : Steps verifyImage u (1 + 1 + nDw + 1) (1 + 1 + cDw + 1) s8 :=
    Steps.of_eq (((hstDw.trans hstJ).trans hstDwR).trans hstChk) (by omega) (by omega)
  have hregs_u8 : RegsPreserved (.x1 :: decodeWotsClob) u s8 := by
    refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
    refine RegsPreserved.trans_same ?_ ((setReg_regsPreserved (by decide) s5 _).trans
      (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
    exact hregs5.mono (by decide)
  have hmem_u8 : MemEqOutside decodeWotsMem u s8 := by
    intro a ha; rw [hmem8, hmem7 a ha, hm6]
  refine ⟨s8, _, _, hDwAll, by unfold dwMaxSteps; omega, by unfold dwMaxCycles; omega, hregs_u8, hmem_u8, ?_⟩
  cases hdw : decodeHWots l ans with
  | none =>
    have h7_10 : s7.getReg .x10 = 0#64 := hdwNone hdw
    show s8.pc = TP 350
    simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
      beq_self_eq_true, ↓reduceIte]
    decide
  | some vHt =>
    obtain ⟨h7_10, h7_11, h7dig⟩ := hdwSome vHt hdw
    refine ⟨?_, ?_, ?_⟩
    · simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    · rw [hregs8 .x11 (by decide)]; exact h7_11
    · intro ci hci
      have hgb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
          s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte; rw [hmem8]
      rw [hgb]; exact h7dig ci hci

/-! ### `ver_ht_loop` (`verifyHtLoop`) -/

/-- Memory written by the HT loop: `HBUF`, `HOUT`, `DIGITS`, `CTRS[1..5)`, `CTRS[6]`, `EBUF`, `CHILD`,
    `NARR[179].lo0` (the carried bits) and `ht_ver_tree`'s frame. -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1378), (0x1380, 0x1388), (0x2800, 0x2980),
    (0x2a40, 0x2a78), (0x4660, 0x4668), (sp.toNat - 32, sp.toNat)]

/-- Steps of one layer's counter resolution (`HT_CANDS = 1`): `49` pre-hash, `j` + guard (`3`), the `H_wots`
    `ecall` (`1`), the stub tail (`30`), `mv a0, gp` + `call` (`2`), `decode_wots`, `beqz` (`1`). -/
def htResSteps : Nat := 86 + dwMaxSteps

/-- Cycles of one layer's counter resolution: the `H_wots` `ecall` costs `130` (one block). -/
def htResCycles : Nat := 215 + dwMaxCycles

/-- Per-layer step bound: the counter resolution, `11` glue (`7` before and `4` after `ht_ver_tree`) and
    `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat := htResSteps + 11 + htVerTreeMaxSteps (htL l) (htHeight l) (htV l)

/-- Per-layer cycle bound. -/
def htLayerMaxCycles (l : Nat) : Nat := htResCycles + 11 + htVerTreeMaxCycles (htL l) (htHeight l) (htV l)

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)

private theorem htLayerMaxSteps_ge (l : Nat) : htResSteps + 11 ≤ htLayerMaxSteps l := by
  unfold htLayerMaxSteps; omega
private theorem htLayerMaxCycles_ge (l : Nat) : htResCycles + 11 ≤ htLayerMaxCycles l := by
  unfold htLayerMaxCycles; omega

private theorem writeHash_memEqOutside_hout (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1200, 0x1220)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1200, 0x1220) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem cover_one {sp : Word} {a b : Nat} (h : (a, b) ∈ verHtMem sp) :
    ∀ rng₁ ∈ [(a, b)], ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
  exact ⟨(a, b), h, le_rfl, le_rfl⟩

private theorem cover_vt (sp : Word) :
    ∀ rng₁ ∈ htVerTreeMem sp, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a40, 0x2a78), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 32, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

private theorem cover_res (sp : Word) :
    ∀ rng₁ ∈ htResMem, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htResMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1300, 0x1318), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x4660, 0x4668), by simp [verHtMem], le_rfl, le_rfl⟩

/-! ### Counter resolution of one layer (`Scheme.resolveHWots`, `HT_CANDS = 1`) -/

private theorem resolveHWots_lt (l tree leaf c0 : Nat) (cur : Node × Node) (hc : c0 < htMaxCtr l) :
    resolveHWots l tree leaf c0 cur HT_CANDS 0 =
      qQuery (wireHWots l tree leaf c0 cur.1 cur.2) >>= fun wAns =>
        match decodeHWotsW l wAns with
        | some vHt => pure (some (vHt, WotsCarry.wotsRest l wAns))
        | none => pure none := by
  unfold HT_CANDS
  simp only [resolveHWots]
  rw [show c0 + 0 * htWireRadix l = c0 by omega, if_pos hc]
  rfl

private theorem resolveHWots_ge (l tree leaf c0 : Nat) (cur : Node × Node) (hc : ¬ c0 < htMaxCtr l) :
    resolveHWots l tree leaf c0 cur HT_CANDS 0 = pure none := by
  have hc' : ¬ c0 + 0 * htWireRadix l < htMaxCtr l := by rw [Nat.zero_mul, Nat.add_zero]; exact hc
  unfold HT_CANDS
  simp only [resolveHWots, hc', ↓reduceIte]

/-- Registers clobbered while a counter is resolved: the pre-hash registers, `ra` and `decode_wots`'s (the carry
    stub's are among the latter). -/
def htAttClob : List Reg := [.x1, .x8, .x18, .x19, .x20, .x21, .x26] ++ decodeWotsClob

/-- The state at `[318]` once a layer's `H_wots` answer has decoded to `vHt`: `a1 = step1Idx`, the digits in
    `DIGITS`, and the layer registers of the pre-hash block. -/
def HtDecoded (l remPos : Nat) (vHt : WotsDigits) (t : MachineState) : Prop :=
  t.pc = TP 318 ∧ wotsValid l vHt ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
  (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci) ∧
  t.getReg .x3 = BitVec.ofNat 64 l ∧
  t.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
  t.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
  t.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
  t.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
  t.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
  t.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)

/-- Postcondition of the counter resolution of layer `l` started in `s` with the carried bits `acc` restored in
    `NARR`: on success `NARR` holds `wcOrSig p (acc ||| rest)`. -/
def ResPost (p : ParsedSig) (acc : BitVec 64) (l remPos : Nat) (s t : MachineState)
    (res : Option (WotsDigits × BitVec 64)) : Prop :=
  MemEqOutside htResMem s t ∧ RegsPreserved htAttClob s t ∧
  match res with
  | none => t.pc = AutoLayout.VR_PC_ver_fail
  | some (vHt, rest) => HtDecoded l remPos vHt t ∧ NarrSigAt t (wcOrSig p (acc ||| rest))

private theorem htParamsBounds (l : Nat) (hl : l < 4) :
    14 + htOthBase l + htL l ≤ N_NARR ∧ 139 + htAuthBase l + htHeight l ≤ N_NARR ∧
    1 ≤ htHeight l ∧ htHeight l < 32 ∧ 1 ≤ htW l := by
  interval_cases l <;> decide

private theorem SimRun.of_eq' {image : Image} {s : MachineState} {α : Type}
    {i₁ i₂ : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : i₁ = i₂) (hr : SimRun image s i₂ m P) : SimRun image s i₁ m P := h ▸ hr

private theorem narr179_toNat : (narrW 179 0).toNat = 0x4660 := by decide

set_option maxHeartbeats 1000000 in
/-- **Counter resolution** of layer `l` (`HT_CANDS = 1`): from `ver_ht_loop` with `CTRS[l + 1] = c0` and the
    carried bits `acc` restored in `NARR`, the layer body and the carry stub lockstep-simulate
    `Scheme.resolveHWots … HT_CANDS 0`: a counter `≥ htMaxCtr l` fails before the hash; otherwise one `H_wots`
    query, whose answer either decodes with the carried bits cleared (`HtDecoded` at `[318]`, `NARR[179]` gained
    `wotsRest l a`) or falls to `ver_fail`. -/
private theorem htResolve_spec (p : ParsedSig) (acc : BitVec 64) (l remPos : Nat) (cur : Node × Node) (c0 : Nat)
    (hl4 : l < 4) (hremPos : remPos < 2 ^ 37) (hc0 : c0 < htWireRadix l) (s : MachineState)
    (hpc : s.pc = TP 265) (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hpar : HtParamsTableAt s)
    (hcell : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 c0)
    (hnarr : NarrSigAt s (wcOrSig p acc)) :
    SimRun verifyImage s
      (resolveHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c0 cur HT_CANDS 0) htResSteps
      (fun t res c => ResPost p acc l remPos s t res ∧ c.steps ≤ htResSteps ∧ c.cycles ≤ htResCycles) := by
  have hctrB : c0 < 2 ^ 24 := by rw [htWireRadix_eq] at hc0; omega
  obtain ⟨s4, hst4, hpc4, hq4, hv4, hs4_5, hs4_12, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21, hs4_26, hs4_7,
      hregs4, hmem4⟩ := htPre_spec l remPos c0 cur s hl4 hremPos hctrB hpc hs3 hs4 hC hpar hcell
  have hpar4 : HtParamsTableAt s4 := htParams_of_memEqOutside hpar hmem4 (by decide)
  have hpl := hpar4 l hl4
  simp only at hpl
  obtain ⟨_, _, _, _, _, _, _, _, hp64, _, _, _⟩ := hpl
  obtain ⟨s5, hst5, hpc5, hregs5, hmem5⟩ := htGuard_steps l c0 s4 hl4 hctrB hpc4 hs4_7 hs4_26 hp64
  have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs4 .x3 (by decide), hs3]
  have hmem_s5 : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat) → s5.getMem a = s.getMem a := fun a ha => by
    rw [hmem5, hmem4 a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)]
  have hregs_s5 : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28, .x29]
      s s5 := hregs4.trans hregs5 (by decide) (by decide)
  have hpar5 : HtParamsTableAt s5 :=
    htParams_of_memEqOutside (ranges := []) hpar4 (fun a _ => hmem5 a) (fun _ h => by simp at h)
  by_cases hlt : c0 < htMaxCtr l
  · rw [if_pos hlt] at hpc5
    refine SimRun.of_eq' (resolveHWots_lt l _ _ c0 cur hlt) ?_
    have hs5_5 : s5.getReg .x5 = 0#64 := by rw [hregs5 .x5 (by decide), hs4_5]
    have hfE : fetch verifyImage s5 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_wc 2 0x00000073#32 wc_ecall s5 hpc5, decode_ecall]
    have hv5 : hashArgumentsValid s5 = true := by
      rw [hashArgumentsValid_congr (hregs5 .x10 (by decide)) (hregs5 .x11 (by decide))
        (hregs5 .x12 (by decide))]; exact hv4
    have hq5 : hashInput s5 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c0 cur.1 cur.2 := by
      rw [hashInput_congr (hregs5 .x10 (by decide)) (hregs5 .x11 (by decide)) hmem5]; exact hq4
    have hPreHash := SimRun.steps_then (hst4.trans hst5) (SimRun.of_hash hfE hs5_5 hv5 hq5)
    refine (SimRun.bind hPreHash (m₂ := 33 + dwMaxSteps)
      (P₂ := fun _ _ _ t res c =>
        ResPost p acc l remPos s t res ∧ c.steps ≤ 33 + dwMaxSteps ∧ c.cycles ≤ 33 + dwMaxCycles)
      (fun sH wAns _ ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
      subst hsH
      set u := writeHash s5 wAns with hu
      have hpcU : u.pc = WP 3 := by rw [hu, writeHash_pc, hpc5]; decide
      have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by rw [hregs5 .x12 (by decide), hs4_12]
      have hHu : HoutAt u wAns := HoutAt.writeHash wAns hs5_12
      have hmemU : MemEqOutside [(0x1200, 0x1220)] s5 u := writeHash_memEqOutside_hout s5 wAns hs5_12
      have hregsU : ∀ r, u.getReg r = s5.getReg r := fun r => by rw [hu, writeHash_getReg]
      have hu3 : u.getReg .x3 = BitVec.ofNat 64 l := by rw [hregsU, hregs5 .x3 (by decide), hs4_3]
      obtain ⟨u3, hstW, hpcW, hW0, hW8, hW16, hWn, hregsW, hmemW⟩ := htWcarry_steps l hl4 wAns u hpcU hu3 hHu
      have hparW : HtParamsTableAt u3 :=
        htParams_of_memEqOutside (htParams_of_memEqOutside hpar5 hmemU (by decide)) hmemW (by decide)
      have hu3_3 : u3.getReg .x3 = BitVec.ofNat 64 l := by rw [hregsW .x3 (by decide), hu3]
      obtain ⟨s8, n8, c8, hst8, hn8, hc8, hregs8, hmem8, hmatch8⟩ :=
        htDecode_steps l (wAns &&& ~~~ WotsCarry.wotsMask l) u3 hl4 hpcW hW0 hW8 hW16 hparW hu3_3
      have hstAll : Steps verifyImage u (30 + n8) (30 + c8) s8 := hstW.trans hst8
      -- frames `s → s8`
      have hmem_s8 : MemEqOutside htResMem s s8 := by
        intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp [htResMem])
        have h2 := ha (0x1200, 0x1220) (by simp [htResMem])
        have h3 := ha (0x1300, 0x1318) (by simp [htResMem])
        have h4 := ha (0x4660, 0x4668) (by simp [htResMem])
        rw [hmem8 a (fun rng hrng => by
              simp only [decodeWotsMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h3),
          hmemW a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              dsimp only at h2 h4
              rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega),
          hmemU a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h2),
          hmem_s5 a (by dsimp only at h1; omega)]
      have hregs48 : RegsPreserved (.x1 :: decodeWotsClob) s4 s8 :=
        RegsPreserved.trans_same (RegsPreserved.trans_same (RegsPreserved.trans_same (hregs5.mono (by decide))
          (fun r _ => hregsU r)) (hregsW.mono (by decide))) hregs8
      have hregs_s8 : RegsPreserved htAttClob s s8 :=
        RegsPreserved.trans_same (hregs4.mono (by decide)) (hregs48.mono (by decide))
      have hnarr8 : NarrSigAt s8 (wcOrSig p (acc ||| WotsCarry.wotsRest l wAns)) := by
        refine NarrSigAt.wcOr hnarr hmem_s8 (by unfold htResMem; decide) ?_
        rw [hmem8 _ (fun rng hrng => by
              simp only [decodeWotsMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              rw [narr179_toNat]; decide),
          hWn, hmemU _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
              rw [narr179_toNat]; decide),
          hmem_s5 _ (by rw [narr179_toNat]; decide)]
      have hdwW : decodeHWotsW l wAns = decodeHWots l (wAns &&& ~~~ WotsCarry.wotsMask l) := rfl
      rw [hdwW]
      cases hdw : decodeHWots l (wAns &&& ~~~ WotsCarry.wotsMask l) with
      | some vHt =>
        rw [hdw] at hmatch8
        obtain ⟨hpc8, h8_11, h8dig⟩ := hmatch8
        refine (SimRun.of_steps_val (some (vHt, WotsCarry.wotsRest l wAns)) hstAll).conseq
          (m₂ := 33 + dwMaxSteps) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨⟨hmem_s8, hregs_s8, ⟨hpc8, decodeHWots_valid hdw, h8_11, h8dig, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnarr8⟩,
          by dsimp only; omega, by dsimp only; omega⟩
        · rw [hregs_s8 .x3 (by decide), hs3]
        · rw [hregs48 .x8 (by decide), hs4_8]
        · rw [hregs48 .x18 (by decide), hs4_18]
        · rw [hregs48 .x19 (by decide), hs4_19]
        · rw [hregs48 .x20 (by decide), hs4_20]
        · rw [hregs48 .x21 (by decide), hs4_21]
        · rw [hregs48 .x26 (by decide), hs4_26]
      | none =>
        rw [hdw] at hmatch8
        refine (SimRun.of_steps_val (none : Option (WotsDigits × BitVec 64)) hstAll).conseq
          (m₂ := 33 + dwMaxSteps) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨⟨hmem_s8, hregs_s8, by show _ = AutoLayout.VR_PC_ver_fail; rw [hmatch8]; decide⟩,
          by dsimp only; omega, by dsimp only; omega⟩)).conseq
      (m₂ := htResSteps) (by unfold htResSteps; omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hpost, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨hpost, ?_, ?_⟩
    · simp only [ExecCost.add] at *; unfold htResSteps; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; unfold htResCycles; omega
  · rw [if_neg hlt] at hpc5
    refine SimRun.of_eq' (resolveHWots_ge l _ _ c0 cur hlt) ?_
    have hst := hst4.trans hst5
    refine (SimRun.of_steps_val (none : Option (WotsDigits × BitVec 64)) hst).conseq
      (by unfold htResSteps; omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨fun a ha => hmem_s5 a ?_, hregs_s5.mono (by decide),
      by show _ = AutoLayout.VR_PC_ver_fail; rw [hpc5]; decide⟩,
      by dsimp only; unfold htResSteps; omega, by dsimp only; unfold htResCycles; omega⟩
    have := ha (0x1000, 0x1040) (by simp [htResMem]); dsimp only at this; omega

set_option maxHeartbeats 1000000 in
/-- **`ver_ht_loop` spec**: exact lockstep simulation of the `d = 4` hypertree loop of `verify`'s
    `_start` against `Scheme.verifyHtLoop p rem remPos cur acc` (`cur` = ordered merged-root children at
    `CHILD`, `acc` = the carried bits read so far, restored in `NARR[179]`). The counters of the layers `≥ l` are
    `unpack_sig`'s; each layer first resolves its counter (`htResolve_spec`). -/
theorem verHtLoop_spec (p : ParsedSig) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (acc : BitVec 64) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtInvFrom p acc l s →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur acc) (htLoopMaxSteps rem l)
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot) := by
  have hsubPreA : CodeAt verifyImage (TP 318) vrBlkHtPreA :=
    CodeAt.sub codeAt_verifyTop 318 2 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 320) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 320 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 325) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  have hspN : sp.toNat < 2 ^ 64 := sp.isLt
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos cur acc s _ hlrem hremPos hpc hsp hs3 hs4 hC hinv
    have hlD : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hlD
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    obtain ⟨hob, hab, hhl_ge, hhl_lt, hw1⟩ := htParamsBounds l hl4
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    have hRes := htResolve_spec p acc l remPos cur (p.ctrsHt ⟨l, hlD⟩) hl4 hremPos (hctrs ⟨l, hlD⟩) s
      (by rw [hpc]; decide) hs3 hs4 hC hinv.2.1 (hinv.2.2 ⟨l, hlD⟩ le_rfl) hinv.1
    unfold verifyHtLoop
    simp only [hl_eq]
    let Pht2 : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
      MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
      c.steps ≤ (htLayerMaxSteps l - htResSteps) + htLoopMaxSteps rem' (l + 1) ∧
      c.cycles ≤ (htLayerMaxCycles l - htResCycles) + htLoopMaxCycles rem' (l + 1) ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot
    refine (SimRun.bind hRes (m₂ := (htLayerMaxSteps l - htResSteps) + htLoopMaxSteps rem' (l + 1))
      (P₂ := fun _ _ _ => Pht2)
      (fun s8 res _ ⟨⟨hmemR, hregsR, hmatchR⟩, _, _⟩ _ => by
      have hmem_s_s8 : MemEqOutside (verHtMem sp) s s8 := MemEqOutside.mono hmemR (cover_res sp)
      have hs8_2 : s8.getReg .x2 = sp := by rw [hregsR .x2 (by decide), hsp]
      cases res with
      | none =>
        have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := hmatchR
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) (Steps.refl s8)).conseq
          (m₂ := (htLayerMaxSteps l - htResSteps) + htLoopMaxSteps rem' (l + 1)) (Nat.zero_le _) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hmem_s_s8, hs8_2, Nat.zero_le _, Nat.zero_le _, hpc8⟩
      | some vr =>
        obtain ⟨vHt, rest⟩ := vr
        obtain ⟨⟨hpc8, hvalidW, h8_11, h8dig, hs8_3, hs8_8, hs8_18, hs8_19, hs8_20, hs8_21, hs8_26⟩, hnarr8⟩ :=
          hmatchR
        have hinv8 : HtInvFrom p (acc ||| rest) (l + 1) s8 := hinv.resolve hmemR hnarr8
        -- [318..319] CTRS[6] = step1Idx
        have hoblA : vrSymHtPreA.res.obligs s8 := by
          simp only [Result.obligs, vrSymHtPreA.res, Oblig.all]; try decide
        have hstPA : Steps verifyImage s8 2 2 _ := symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s8 hpc8 hoblA
        set s9 := vrSymHtPreA.res.st.toState s8 (vrSymHtPreA.res.pc.eval s8 + (TP 318 - 0x1000#64)) with hs9d
        have hpc9 : s9.pc = TP 320 := by simp only [hs9d, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
        have hregs9 : RegsPreserved [.x5] s8 s9 := SymState.regsPreserved vrPresHtPreA s8 _
        have hm9 : ∀ a, s9.getMem a = if a = 4992#64 then s8.getReg .x11 else s8.getMem a := fun a => by
          simp only [hs9d, SymState.toState_getMem, vrSymHtPreA.res, memEval]; rfl
        have hs9_ctr : s9.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
          rw [hm9, if_pos (show ADDR_CTRS + 48#64 = 4992#64 from rfl)]; exact h8_11
        have hmem9 : MemEqOutside [(0x1380, 0x1388)] s8 s9 := by
          intro a ha
          have h1 := ha (0x1380, 0x1388) List.mem_cons_self
          rw [hm9, if_neg (fun heq => by rw [heq] at h1; revert h1; decide)]
        have hinv9 : HtInvFrom p (acc ||| rest) (l + 1) s9 := hinv8.of_memEqOutside hmem9 htSafe_preA
        -- [320..323] s1 = gp, s8 = L, s9 = w - 1
        have hs9_26 : s9.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
          rw [hregs9 .x26 (by decide), hs8_26]
        have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs9 .x3 (by decide), hs8_3]
        have hparl := hinv9.2.1 l hl4
        simp only at hparl
        obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _⟩ := hparl
        have hoblB : vrSymHtPreB.res.obligs s9 := by
          simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_26]
          interval_cases l <;> decide
        have hstPB : Steps verifyImage s9 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9 hpc9 hoblB
        set s10 := vrSymHtPreB.res.st.toState s9 (vrSymHtPreB.res.pc.eval s9 + (TP 320 - 0x1000#64)) with hs10d
        have hpc10 : s10.pc = TP 324 := by
          simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
        have hregs10 : RegsPreserved [.x9, .x24, .x25] s9 s10 := SymState.regsPreserved vrPresHtPreB s9 _
        have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9 _
        have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9_3]
        have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9_26]
          exact hpL
        have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9_26]
          rw [hpW]
          have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
          rwa [Nat.sub_add_cancel hw1] at h
        -- [324] call ht_ver_tree
        have hstJ2 := vrCallVt s10 hpc10
        set s11 := (s10.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree with hs11d
        have hm11 : ∀ a, s11.getMem a = s9.getMem a := fun a => by
          rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
        have hinv11 : HtInvFrom p (acc ||| rest) (l + 1) s11 := hinv9.of_memEq hm11
        have hregs_8_11 : RegsPreserved [.x1, .x5, .x9, .x24, .x25] s8 s11 := by
          have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
            (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
          exact hregs9.mono (by decide)
        have hr11 : ∀ r, r ∉ [Reg.x1, .x5, .x9, .x24, .x25] → s11.getReg r = s8.getReg r :=
          fun r hr => hregs_8_11 r hr
        have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
          rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
        have hs11_ra : s11.getReg .x1 = TP 325 := by
          rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
        have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
        have hdig11 : ∀ ci < htL l,
            (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
          have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
              s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
            have hm9' : ∀ a, (a.toNat < 0x1380 ∨ 0x1388 ≤ a.toNat) → s9.getMem a = s8.getMem a :=
              fun a ha => hmem9 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)
            unfold MachineState.getByte
            rw [hm11, hm9' _ (by
              left
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
              have hal := (alignToDword_add_byteOffset (BitVec.ofNat 64 (0x1300 + ci)))
              have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
              rw [bv_ofNat_toNat_small (by omega)] at h1
              omega)]
          rw [hgb, h8dig ci hci]
          simp [wotsNat, htVf, show ci < 24 by omega]
        have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
          (14 + htOthBase l) (139 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
          (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) (htAuthOf (wcOrSig p (acc ||| rest)) l)
          hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
          (length_htAuthOf _ l) hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
          s11 rfl
          (by rw [hr11 .x8 (by decide), hs8_8])
          (by rw [hs11_r .x9 (by decide), hs10_9])
          (by rw [hr11 .x18 (by decide), hs8_18])
          (by rw [hr11 .x19 (by decide), hs8_19])
          (by rw [hr11 .x20 (by decide), hs8_20])
          (by rw [hr11 .x21 (by decide), hs8_21])
          (by rw [hs11_r .x24 (by decide), hs10_24])
          (by rw [hs11_r .x25 (by decide), hs10_25])
          (by rw [hr11 .x2 (by decide), hs8_2]; exact hsp_al)
          (by rw [hr11 .x2 (by decide), hs8_2]; exact hsp_lo)
          (by rw [hr11 .x2 (by decide), hs8_2]; exact hsp_hi)
          (by rw [hm11]; exact hs9_ctr)
          hdig11
          (fun i hi => by
            rw [narr_reconstruct_getElem_wc p (acc ||| rest) hl4 vHt i hi]
            have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
            exact hinv11.1 _ (chainIdxNat_lt hl4 (by omega) hob))
          (fun i hi => by
            rw [narr_htAuth_getElem _ hl4 i hi]
            have hL := length_htAuthOf (wcOrSig p (acc ||| rest)) l
            exact hinv11.1 _ (by omega))
        dsimp only at hvt
        rw [hsumV] at hvt
        have hPrep : Steps verifyImage s8 (2 + 4 + 1) (2 + 4 + 1) s11 := (hstPA.trans hstPB).trans hstJ2
        have hVtRun := SimRun.steps_then hPrep hvt
        have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
          have h9 : MemEqOutside (verHtMem sp) s8 s9 := MemEqOutside.mono hmem9 (cover_one (by simp [verHtMem]))
          intro a ha; rw [hm11, h9 a ha, hmem_s_s8 a ha]
        let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
          c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot
        have hauthLen := length_htAuthOf (wcOrSig p (acc ||| rest)) l
        refine SimRun.of_eq' (i₂ := verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
            (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l))
              (htAuthOf (wcOrSig p (acc ||| rest)) l) >>=
          fun top => if htMerged l then
              verifyHtLoop p rem' (remPos / 2 ^ htHeight l)
                (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                  ((htAuthOf (wcOrSig p (acc ||| rest)) l).getD (htHeight l - 1) 0)) (acc ||| rest)
            else pure (some top)) ?_ ?_
        · by_cases hl3 : l = 3
          · subst hl3
            rw [verTreeM_top _ _ _ _ _ _ hauthLen]
            simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
          · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
            rw [verTreeM_merged hl3, htAuthOf_wcOrSig (by omega)]
            simp only [hm, ↓reduceIte, bind_assoc]
        refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
          (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _, _, _⟩, _, _⟩ _ => by
            have hpc12' : s12.pc = TP 325 := by rw [hpc12, hs11_ra]; decide
            have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs8_2]
            rw [hs11_2] at hmem12
            have hinv12 : HtInvFrom p (acc ||| rest) (l + 1) s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo)
            -- [325..328] tp = s2, gp++, blt gp, 4
            have hstPost : Steps verifyImage s12 4 4 _ :=
              symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
            set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 325 - 0x1000#64))
              with hs13d
            have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
            have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
            have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
              rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs8_3]
            have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs8_18]
            have hs12_2 : s12.getReg .x2 = sp := by
              rw [hregs12 .x2 (by decide), hr11 .x2 (by decide), hs8_2]
            have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
              simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
              rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
            have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hs12_18]
            have hs13_2 : s13.getReg .x2 = sp := by rw [hregs13 .x2 (by decide), hs12_2]
            have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
              have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
              intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
            cases rem' with
            | zero =>
              have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
              subst hl3
              have hH13 : HoutAt s13 top := HoutAt.of_memEq hmem13 hH12
              have hpc13 : s13.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) := by
                simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
                decide
              simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte]
              refine (SimRun.of_steps_val (some top) hstPost).conseq (m₂ := 4 + htLoopMaxSteps 0 (3 + 1))
                (by simp [htLoopMaxSteps]) ?_
              rintro t res c ⟨rfl, rfl, rfl⟩ _
              exact ⟨hmem_s_s13, hs13_2, by simp [htLoopMaxSteps], by simp [htLoopMaxCycles], hpc13, hH13⟩
            | succ rem'' =>
              have hlt4 : l + 1 < 4 := by unfold D_LAYERS at hlrem; omega
              have hl3 : l ≠ 3 := by omega
              have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
              simp only [hm, ↓reduceIte]
              have hC13 := ChildAt.of_memEq hmem13 (hCh12 hl3)
              have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                  show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                  bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                simp [hlt4]
              have hpc13 : s13.pc = AutoLayout.VR_PC_ver_ht_loop := by
                simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs12_3, hslt, ↓reduceIte]
                decide
              have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
              have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ (acc ||| rest) s13 (by omega) (by omega)
                htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
              refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                le_rfl ?_
              rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
              refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := (htLayerMaxSteps l - htResSteps) + htLoopMaxSteps rem' (l + 1))
          (by unfold htLayerMaxSteps; omega) ?_
        rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
          ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
        refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
        · simp only [ExecCost.add] at *; unfold htLayerMaxSteps; omega
        · simp only [ExecCost.add] at *; unfold htLayerMaxCycles; omega)).conseq
      (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sR, resR, c1, c2, ⟨_, hst1, hcy1⟩, _, ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; have := htLayerMaxSteps_ge l; omega
    · simp only [ExecCost.add, htLoopMaxCycles] at *; have := htLayerMaxCycles_ge l; omega

/-- Exact values of the HT-loop bounds for the full `d = 4` loop. -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 57417 ∧ htLoopMaxCycles 4 0 = 310157 := by decide

/-- **HT phase entry** (`_start` word `264` = `ver_ht_init`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p D_LAYERS pos cur 0` (`cur` = the merged forest root's children at `CHILD`; no carried
    bits read yet). -/
theorem verHt_spec (p : ParsedSig) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 264))
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) :
    SimRun verifyImage s (verifyHtLoop p D_LAYERS pos cur 0) (1 + htLoopMaxSteps 4 0)
      (fun t res cost =>
        MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
        cost.steps ≤ 1 + htLoopMaxSteps 4 0 ∧ cost.cycles ≤ 1 + htLoopMaxCycles 4 0 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot) := by
  have hsubInit : CodeAt verifyImage (TP 264) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 264 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s + (TP 264 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = AutoLayout.VR_PC_ver_ht_loop := by
    simp only [hs1d, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 0 := by simp [hs1d, vrSymHtInit.res, RegFile.get, E.eval]
  have hloop := verHtLoop_spec p sp hsp_al hsp_lo hsp_hi hctrs 4 0 pos cur 0 s1 (by omega) (by decide) hpos
    hpc1 (by rw [hregs1 .x2 (by decide), hsp]) hs1_3 (by rw [hregs1 .x4 (by decide), hs4])
    (ChildAt.of_memEq hmem1 hC) (hinv.from0.of_memEq hmem1)
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
  exact ⟨fun a ha => by rw [hmemT a ha, hmem1], hspT, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, hmatch⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
