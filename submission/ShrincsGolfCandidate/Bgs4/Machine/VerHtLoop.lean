import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots

/-!
# `S = 2,874 B` `verify` hypertree loop (stage 2, U-T HT digest carry): `_start` words `264..328` + `ht_carry`

Proves `verHtLoop_spec`: from `ver_ht_loop = 0x1424` with `gp = l`, `tp = remPos`, the ordered merged-root
children `cur : Node × Node` at `CHILD` (`VerTree.ChildAt`), the wire nodes of a `ParsedSig p` in `NARR`
(`NarrSigAt`), `HT_PARAMS`, the HT counters, `HT2` and both WOTS DP tables (`HtInv`), the `d = 4` HT loop
lockstep-simulates `Scheme.verifyHtLoop p rem remPos cur`:

* per layer: `HT_PARAMS[l]` → `s3 = h`, `s5 = OB_l`, `s0 = AB_l`, `s4 = leaf`, `s2 = tree`; merged `H_wots`
  (`hwots_child_to_hbuf`) with the transmitted counter `CTRS[l + 1]` in `w0[24..48)` (words `265..314`, unchanged
  from stage 1, `htPre_spec`);
* `check_hwots_carry` (word `316`, `UnrankWots.checkHwotsCarry_spec`) = `Codebook.decodeHWotsCarry`: a reject
  goes to `ver_fail` (word `317`, no counter retry any more);
* `ht_carry` (`0x22c0`, 23 words): the carried wire node `w = NARR[htCarryNarr l]` (`htCarryWire p l`, `< 2^128`)
  is rebuilt in place as `htCarrySplice l w carry` (`NARR` word 1 `+= (q - sq) << 43`), rejecting
  `q = carry + T_l · sq ≥ HT_CARRY_MAXQ` (`htCarryReconstruct`); then `wots_unrank` (`UnrankWots.wotsUnrank_spec`)
  writes the digits `unrankWots l rank` to `DIGITS` and returns `step1Idx` → `CTRS[6]` (word `319`);
* `ht_ver_tree` (`VerTree.htVerTree_spec`, `verTreeM`) on `p' = htCarrySetSlot p l x`;
* merged layers (`l < 3`) leave the next children in `CHILD`; the top layer (`l = 3`) leaves the raw root in
  `HOUT` and exits to the PK check (word `329`).

Per-layer bounds: `131 + U_l + tree` steps, `281 + U_l + tree` cycles (`U_l = wotsUnrankMaxCycles l`; the
`130`-cycle `H_wots` block and the `4`-cycle `mul` of `ht_carry` included).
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
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots (WotsDpTableAt SpWotsUnrankOk wotsUnrankMaxCycles
  wotsUnrankClob wotsUnrank_spec checkHwotsCarry_spec checkHwotsCarryClob hwotsCarryOk
  checkHwotsCarryCode wotsUnrankCode divmod128_64Code unrankHalf0Code unrankHalf1Code wotsGrpOfLayer
  wotsGrpDpBase wotsGrpEnd decodeHWotsCarry_isSome_iff_ok)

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

/-! ### `_start` HT-loop blocks -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private def vrBlkHtInit  : List (BitVec 32) := (verifyTopCode.drop 264).take 1
private def vrBlkHtAddr  : List (BitVec 32) := (verifyTopCode.drop 265).take 12
private def vrBlkHtHdrA  : List (BitVec 32) := (verifyTopCode.drop 277).take 19
private def vrBlkHtCtr   : List (BitVec 32) := (verifyTopCode.drop 296).take 5
private def vrBlkHtHdrB  : List (BitVec 32) := (verifyTopCode.drop 301).take 13
private def vrBlkHtDw    : List (BitVec 32) := (verifyTopCode.drop 315).take 1
private def vrBlkHtChk   : List (BitVec 32) := (verifyTopCode.drop 317).take 1
private def vrBlkHtJc    : List (BitVec 32) := (verifyTopCode.drop 318).take 1
private def vrBlkHt319   : List (BitVec 32) := (verifyTopCode.drop 319).take 1
private def vrBlkHtPreB  : List (BitVec 32) := (verifyTopCode.drop 320).take 4
private def vrBlkHtPost  : List (BitVec 32) := (verifyTopCode.drop 325).take 4

shrincs_block vrSymHtInit := symRun {} vrBlkHtInit 0x1000#64 4
shrincs_block vrSymHtAddr := symRun {} vrBlkHtAddr 0x1000#64 16
shrincs_block vrSymHtHdrA := symRun {} vrBlkHtHdrA 0x1000#64 24
shrincs_block vrSymHtCtr  := symRun {} vrBlkHtCtr  0x1000#64 8
shrincs_block vrSymHtHdrB := symRun {} vrBlkHtHdrB 0x1000#64 16
shrincs_block vrSymHtDw   := symRun {} vrBlkHtDw   0x1000#64 4
shrincs_block vrSymHtChk  := symRun {} vrBlkHtChk  0x1000#64 4
shrincs_block vrSymHtJc   := symRun {} vrBlkHtJc   0x1000#64 4
shrincs_block vrSymHt319  := symRun {} vrBlkHt319  0x1000#64 4
shrincs_block vrSymHtPreB := symRun {} vrBlkHtPreB 0x1000#64 8
shrincs_block vrSymHtPost := symRun {} vrBlkHtPost 0x1000#64 8

private theorem vrIndepHtInit : allPcIndep vrBlkHtInit = true := rfl
private theorem vrIndepHtAddr : allPcIndep vrBlkHtAddr = true := rfl
private theorem vrIndepHtHdrA : allPcIndep vrBlkHtHdrA = true := rfl
private theorem vrIndepHtCtr  : allPcIndep vrBlkHtCtr  = true := rfl
private theorem vrIndepHtHdrB : allPcIndep vrBlkHtHdrB = true := rfl
private theorem vrIndepHtDw   : allPcIndep vrBlkHtDw   = true := rfl
private theorem vrIndepHtChk  : allPcIndep vrBlkHtChk  = true := rfl
private theorem vrIndepHtJc   : allPcIndep vrBlkHtJc   = true := rfl
private theorem vrIndepHt319  : allPcIndep vrBlkHt319  = true := rfl
private theorem vrIndepHtPreB : allPcIndep vrBlkHtPreB = true := rfl
private theorem vrIndepHtPost : allPcIndep vrBlkHtPost = true := rfl

private theorem vrPresHtInit : regFilePreserved [.x3] vrSymHtInit.res.st.regs = true := rfl
private theorem vrPresHtAddr : regFilePreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26]
    vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtHdrA : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdrA.res.st.regs = true := rfl
private theorem vrPresHtCtr  : regFilePreserved [.x5, .x7] vrSymHtCtr.res.st.regs = true := rfl
private theorem vrPresHtHdrB : regFilePreserved [.x5, .x10, .x11, .x12, .x28] vrSymHtHdrB.res.st.regs = true := rfl
private theorem vrPresHtDw   : regFilePreserved [.x10] vrSymHtDw.res.st.regs = true := rfl
private theorem vrPresHtChk  : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
private theorem vrPresHtJc   : regFilePreserved [] vrSymHtJc.res.st.regs = true := rfl
private theorem vrPresHt319  : regFilePreserved [] vrSymHt319.res.st.regs = true := rfl
private theorem vrPresHtPreB : regFilePreserved [.x9, .x24, .x25] vrSymHtPreB.res.st.regs = true := rfl
private theorem vrPresHtPost : regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

private theorem vrMemNilHtInit : vrSymHtInit.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtCtr  : vrSymHtCtr.res.st.mem = [] := rfl
private theorem vrMemNilHtDw   : vrSymHtDw.res.st.mem = [] := rfl
private theorem vrMemNilHtChk  : vrSymHtChk.res.st.mem = [] := rfl
private theorem vrMemNilHtJc   : vrSymHtJc.res.st.mem = [] := rfl
private theorem vrMemNilHtPreB : vrSymHtPreB.res.st.mem = [] := rfl
private theorem vrMemNilHtPost : vrSymHtPost.res.st.mem = [] := rfl

private theorem vrCallChc : ∀ s : MachineState, s.pc = TP 316 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_check_hwots_carry) :=
  Steps.of_jal_ra_code codeAt_verifyTop 316 0x118010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallVt : ∀ s : MachineState, s.pc = TP 324 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_verifyTop 324 0x065000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### Callee code in the verify image -/

set_option maxRecDepth 100000 in
theorem codeAt_chc_vr : CodeAt verifyImage AutoLayout.VR_PC_check_hwots_carry checkHwotsCarryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_wu_vr : CodeAt verifyImage AutoLayout.VR_PC_wots_unrank wotsUnrankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_dm_vr : CodeAt verifyImage (AutoLayout.VR_PC_wots_unrank - 284#64) divmod128_64Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_h0_vr : CodeAt verifyImage (AutoLayout.VR_PC_wots_unrank - 224#64) unrankHalf0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
theorem codeAt_h1_vr : CodeAt verifyImage (AutoLayout.VR_PC_wots_unrank - 144#64) unrankHalf1Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! ### `ht_carry` (`0x22c0`, 23 words)

```
 0 slli t0, gp, 7 ; lui t1, 0x5e ; add t0, t0, t1      # t0 = HT2 + 128 l
 3 ld t1, 120(t0) ; slli t1, t1, 5 ; lui t2, 3 ; add t1, t1, t2   # t1 = NARR + 32 htCarryNarr l
 7 ld t2, 8(t1) ; srli t3, t2, 43                      # sq
 9 ld t4, 112(t0) ; mul t4, t4, t3 ; add t4, t4, a2     # q = carry + T_l sq
12 ld t5, 96(t0) ; bgeu t4, t5, ver_fail               # q < HT_CARRY_MAXQ
14 sub t4, t4, t3 ; slli t4, t4, 43 ; add t2, t2, t4 ; sd t2, 8(t1)
18 mv a0, gp ; mv a2, a3 ; jal ra, wots_unrank
21 lui t0, 1 ; j _start + 4·319
```
-/

def htCarryCode : List (BitVec 32) :=
  [0x00719293#32, 0x0005e337#32, 0x006282b3#32, 0x0782b303#32, 0x00531313#32, 0x000033b7#32, 0x00730333#32,
   0x00833383#32, 0x02b3de13#32, 0x0702be83#32, 0x03ce8eb3#32, 0x00ce8eb3#32, 0x0602bf03#32, 0xa9eef263#32,
   0x41ce8eb3#32, 0x02be9e93#32, 0x01d383b3#32, 0x00733423#32, 0x00018513#32, 0x00068613#32, 0x700000ef#32,
   0x000012b7#32, 0x9e4ff06f#32]

set_option maxRecDepth 100000 in
theorem codeAt_htCarry : CodeAt verifyImage AutoLayout.VR_PC_ht_carry htCarryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private abbrev HC (k : Nat) : Word := AutoLayout.VR_PC_ht_carry + BitVec.ofNat 64 (4 * k)

private def hcBlkA : List (BitVec 32) := (htCarryCode.drop 0).take 4
private def hcBlkB : List (BitVec 32) := (htCarryCode.drop 4).take 9
private def hcBlkC : List (BitVec 32) := (htCarryCode.drop 13).take 1
private def hcBlkD : List (BitVec 32) := (htCarryCode.drop 14).take 6
private def hcBlkE : List (BitVec 32) := (htCarryCode.drop 21).take 2

shrincs_block hcSymA := symRun {} hcBlkA 0x1000#64 8
shrincs_block hcSymB := symRun {} hcBlkB 0x1000#64 12
shrincs_block hcSymC := symRun {} hcBlkC 0x1000#64 4
shrincs_block hcSymD := symRun {} hcBlkD 0x1000#64 8
shrincs_block hcSymE := symRun {} hcBlkE 0x1000#64 4

private theorem hcIndepA : allPcIndep hcBlkA = true := rfl
private theorem hcIndepB : allPcIndep hcBlkB = true := rfl
private theorem hcIndepC : allPcIndep hcBlkC = true := rfl
private theorem hcIndepD : allPcIndep hcBlkD = true := rfl
private theorem hcIndepE : allPcIndep hcBlkE = true := rfl

private theorem hcPresA : regFilePreserved [.x5, .x6] hcSymA.res.st.regs = true := rfl
private theorem hcPresB : regFilePreserved [.x6, .x7, .x28, .x29, .x30] hcSymB.res.st.regs = true := rfl
private theorem hcPresC : regFilePreserved [] hcSymC.res.st.regs = true := rfl
private theorem hcPresD : regFilePreserved [.x7, .x10, .x12, .x29] hcSymD.res.st.regs = true := rfl
private theorem hcPresE : regFilePreserved [.x5] hcSymE.res.st.regs = true := rfl

private theorem hcMemNilA : hcSymA.res.st.mem = [] := rfl
private theorem hcMemNilB : hcSymB.res.st.mem = [] := rfl
private theorem hcMemNilC : hcSymC.res.st.mem = [] := rfl
private theorem hcMemNilE : hcSymE.res.st.mem = [] := rfl

private theorem hcCallWu : ∀ s : MachineState, s.pc = HC 20 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (HC 21)).setPC AutoLayout.VR_PC_wots_unrank) :=
  Steps.of_jal_ra_code codeAt_htCarry 20 0x700000ef#32 _ rfl rfl _ _ (by decide) (by decide)

/-! ### The carried node -/

/-- `narrNodeOf` of the view with slot `htCarrySlot l` replaced. -/
theorem narrNodeOf_htCarrySetSlot (p : ParsedSig) (l : Nat) (x : Node) (i : Nat) :
    narrNodeOf (htCarrySetSlot p l x) i = if i = 139 + htCarrySlot l then x else narrNodeOf p i := by
  have hk := htCarrySlot_range l
  unfold narrNodeOf
  by_cases h1 : i < 13
  · rw [dif_pos h1, dif_pos h1, if_neg (show ¬ (i = 139 + htCarrySlot l) by omega)]; rfl
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i = 13
    · rw [if_pos h2, if_pos h2, if_neg (show ¬ (i = 139 + htCarrySlot l) by omega)]; rfl
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : i < 139
      · rw [dif_pos h3, dif_pos h3, if_neg (show ¬ (i = 139 + htCarrySlot l) by omega)]; rfl
      · rw [dif_neg h3, dif_neg h3]
        by_cases h4 : i < 180
        · rw [dif_pos h4, dif_pos h4]
          show (if i - 139 = htCarrySlot l then x else p.merkle _) = _
          by_cases h5 : i = 139 + htCarrySlot l
          · rw [if_pos (show i - 139 = htCarrySlot l by omega), if_pos h5]
          · rw [if_neg (show ¬ (i - 139 = htCarrySlot l) by omega), if_neg h5]
        · rw [dif_neg h4, dif_neg h4, if_neg (show ¬ (i = 139 + htCarrySlot l) by omega)]

/-- `NARR[htCarryNarr l]` holds the carried wire node of layer `l`. -/
theorem narrNodeOf_carryNarr (p : ParsedSig) {l : Nat} (hl : l < 4) :
    narrNodeOf p (htCarryNarr l) = htCarryWire p l := by
  have hk := htCarrySlot_range l
  rw [htCarryNarr_eq hl]
  unfold narrNodeOf htCarryWire
  rw [dif_neg (show ¬ (139 + htCarrySlot l < 13) by omega), if_neg (show ¬ (139 + htCarrySlot l = 13) by omega),
    dif_neg (show ¬ (139 + htCarrySlot l < 139) by omega), dif_pos (show 139 + htCarrySlot l < 180 by omega)]
  exact congrArg p.merkle (Fin.ext (by simp))

/-- The other layers' carried wire nodes are untouched by a splice. -/
theorem htCarryWire_setSlot_ne (p : ParsedSig) {l l' : Nat} (hl : l < 4) (hl' : l' < 4) (hne : l' ≠ l)
    (x : Node) : htCarryWire (htCarrySetSlot p l x) l' = htCarryWire p l' := by
  have hs : htCarrySlot l' ≠ htCarrySlot l := by
    rw [htCarrySlot_eq, htCarrySlot_eq]; unfold htCarryLevel; split_ifs <;> omega
  unfold htCarryWire
  show (if htCarrySlot l' = htCarrySlot l then x else p.merkle _) = _
  rw [if_neg hs]

private theorem carry_words_gen (T c : Nat) (w : Node) (hw : w.toNat < 2 ^ 128) (hT1 : 1 ≤ T)
    (hT : T ≤ 58099) (hc : c < T) :
    (BitVec.ult (BitVec.ofNat 64 T * (nodeLo1 w >>> 43) + BitVec.ofNat 64 c) (BitVec.ofNat 64 1130496) =
        decide (c + T * (w.toNat / 2 ^ 107) < 1130496)) ∧
    (c + T * (w.toNat / 2 ^ 107) < 1130496 →
      nodeLo1 w + ((BitVec.ofNat 64 T * (nodeLo1 w >>> 43) + BitVec.ofNat 64 c) - nodeLo1 w >>> 43) <<< 43 =
        nodeLo1 (BitVec.ofNat 129 (w.toNat % 2 ^ 107 + (c + T * (w.toNat / 2 ^ 107)) * 2 ^ 107)) ∧
      nodeLo0 (BitVec.ofNat 129 (w.toNat % 2 ^ 107 + (c + T * (w.toNat / 2 ^ 107)) * 2 ^ 107)) = nodeLo0 w ∧
      nodeHiBit (BitVec.ofNat 129 (w.toNat % 2 ^ 107 + (c + T * (w.toNat / 2 ^ 107)) * 2 ^ 107)) =
        nodeHiBit w) := by
  have hsq : w.toNat / 2 ^ 107 < 2 ^ 21 := by omega
  have hP : T * (w.toNat / 2 ^ 107) ≤ 58099 * (2 ^ 21 - 1) := Nat.mul_le_mul hT (by omega)
  have hPge : w.toNat / 2 ^ 107 ≤ T * (w.toNat / 2 ^ 107) := Nat.le_mul_of_pos_left _ hT1
  have h3 : (nodeLo1 w >>> 43).toNat = w.toNat / 2 ^ 107 := by
    rw [BitVec.toNat_ushiftRight, nodeLo1_toNat, Nat.shiftRight_eq_div_pow]; omega
  have h4 : (BitVec.ofNat 64 T * (nodeLo1 w >>> 43) + BitVec.ofNat 64 c).toNat =
      c + T * (w.toNat / 2 ^ 107) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, h3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show T < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
    omega
  refine ⟨?_, fun hq => ?_⟩
  · rw [BitVec.ult, h4]; simp
  · have hx : (BitVec.ofNat 129 (w.toNat % 2 ^ 107 + (c + T * (w.toNat / 2 ^ 107)) * 2 ^ 107)).toNat =
        w.toNat % 2 ^ 107 + (c + T * (w.toNat / 2 ^ 107)) * 2 ^ 107 := by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [nodeLo1_toNat, hx, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, h4, h3, nodeLo1_toNat,
        Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      rw [nodeLo0_toNat, nodeLo0_toNat, hx]; omega
    · rw [nodeHiBit_eq_div, nodeHiBit_eq_div, hx]; omega

/-- The words `ht_carry` computes for layer `l` from the carried wire node `w` and the carry `c`. -/
private theorem carry_words {l : Nat} (hl : l < 4) (w : Node) (c : Nat) (hw : w.toNat < 2 ^ 128)
    (hc : c < htCarryT l) :
    (BitVec.ult (BitVec.ofNat 64 (htCarryT l) * (nodeLo1 w >>> 43) + BitVec.ofNat 64 c)
        (BitVec.ofNat 64 HT_CARRY_MAXQ) =
        decide (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ)) ∧
    (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ →
      nodeLo1 w + ((BitVec.ofNat 64 (htCarryT l) * (nodeLo1 w >>> 43) + BitVec.ofNat 64 c) -
          nodeLo1 w >>> 43) <<< 43 = nodeLo1 (htCarrySplice l w c) ∧
      nodeLo0 (htCarrySplice l w c) = nodeLo0 w ∧ nodeHiBit (htCarrySplice l w c) = nodeHiBit w) := by
  have hT : 1 ≤ htCarryT l ∧ htCarryT l ≤ 58099 := by interval_cases l <;> decide
  have h := carry_words_gen (htCarryT l) c w hw hT.1 hT.2 hc
  unfold htCarrySplice HT_CARRY_MAXQ HT_CARRY_LO
  exact h

private theorem htCarryNarr_range {l : Nat} (hl : l < 4) : 171 ≤ htCarryNarr l ∧ htCarryNarr l ≤ 174 := by
  interval_cases l <;> decide

/-! ### Hypertree-phase memory invariant -/

/-- `unpack_sig`'s HT counters at `CTRS[l + 1] = ADDR_CTRS + 8 (l + 1)`. -/
def CtrsHtAt (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- Memory invariant of the hypertree phase: wire nodes in `NARR`, `HT_PARAMS`, HT counters. -/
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


/-- Memory invariant of the hypertree phase: wire nodes in `NARR`, `HT_PARAMS`, HT counters, `HT2` and both
    WOTS DP tables. -/
def HtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigAt s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s ∧ Ht2ParamsAt s ∧ WotsDpTableAt 0 s ∧ WotsDpTableAt 1 s

/-- Ranges avoiding `CTRS[1..5)`, `HT_PARAMS`, `NARR` and the DP / `HT2` region `[0x40000, 0x5e200)`. -/
def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges, (rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) ∧ (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) ∧
    (rng.2 ≤ 0x3000 ∨ 0x4680 ≤ rng.1) ∧ (rng.2 ≤ 0x40000 ∨ 0x5e200 ≤ rng.1)

private theorem wotsGrpDpBase_zero : wotsGrpDpBase 0 = 0x40000 := rfl
private theorem wotsGrpDpBase_one : wotsGrpDpBase 1 = 0x50000 := rfl
private theorem wotsGrpEnd_zero : wotsGrpEnd 0 = 0x4f060 := rfl
private theorem wotsGrpEnd_one : wotsGrpEnd 1 = 0x5ccb0 := rfl

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  ⟨NarrSigAt.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2.1),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2.1 hm (fun rng hrng => (hs rng hrng).1),
   h.2.2.2.1.of_memEqOutside hm (fun rng hrng => by have := (hs rng hrng).2.2.2; omega),
   h.2.2.2.2.1.of_memEqOutside hm (fun rng hrng => by
     have := (hs rng hrng).2.2.2; rw [wotsGrpDpBase_zero, wotsGrpEnd_zero]; omega),
   h.2.2.2.2.2.of_memEqOutside hm (fun rng hrng => by
     have := (hs rng hrng).2.2.2; rw [wotsGrpDpBase_one, wotsGrpEnd_one]; omega)⟩

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- `ht_carry`'s in-place splice of `NARR[htCarryNarr l]` word 1 turns the invariant for `p` into the one for
    `htCarrySetSlot p l x` (word 0 and the hi word are unchanged). -/
theorem HtInv.setSlot {p : ParsedSig} {l : Nat} {x : Node} {s t : MachineState} (hl : l < 4)
    (h : HtInv p s)
    (hm : ∀ a, t.getMem a = if a = narrW (htCarryNarr l) 8 then nodeLo1 x else s.getMem a)
    (hlo0 : nodeLo0 x = nodeLo0 (htCarryWire p l)) (hhi : nodeHiBit x = nodeHiBit (htCarryWire p l)) :
    HtInv (htCarrySetSlot p l x) t := by
  have hn := htCarryNarr_range hl
  have hnN : htCarryNarr l < N_NARR := by unfold N_NARR; omega
  have hnw : (narrW (htCarryNarr l) 8).toNat = 0x3000 + 32 * htCarryNarr l + 8 := narrW_toNat hnN (by decide)
  have hmo : MemEqOutside [(0x3000 + 32 * htCarryNarr l + 8, 0x3000 + 32 * htCarryNarr l + 16)] s t := by
    intro a ha
    have h1 := ha _ List.mem_cons_self
    rw [hm, if_neg]
    intro heq; rw [heq, hnw] at h1; dsimp only at h1; omega
  have hr : ∀ rng ∈ [((0x3000 + 32 * htCarryNarr l + 8 : Nat), (0x3000 + 32 * htCarryNarr l + 16 : Nat))],
      0x3000 ≤ rng.1 ∧ rng.2 ≤ 0x45e0 := by
    intro rng hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    subst hrng; dsimp only; omega
  refine ⟨?_, htParams_of_memEqOutside h.2.1 hmo (fun rng hrng => by have := hr rng hrng; omega),
    ctrsHt_of_memEqOutside h.2.2.1 hmo (fun rng hrng => by have := hr rng hrng; omega),
    h.2.2.2.1.of_memEqOutside hmo (fun rng hrng => by have := hr rng hrng; omega),
    h.2.2.2.2.1.of_memEqOutside hmo (fun rng hrng => by
      have := hr rng hrng; rw [wotsGrpDpBase_zero, wotsGrpEnd_zero]; omega),
    h.2.2.2.2.2.of_memEqOutside hmo (fun rng hrng => by
      have := hr rng hrng; rw [wotsGrpDpBase_one, wotsGrpEnd_one]; omega)⟩
  intro i hi
  rw [narrNodeOf_htCarrySetSlot]
  obtain ⟨h0, h8, h16⟩ := h.1 i hi
  by_cases hin : i = 139 + htCarrySlot l
  · rw [if_pos hin]
    rw [← htCarryNarr_eq hl] at hin
    subst hin
    rw [narrNodeOf_carryNarr p hl] at h0 h8 h16
    have hne0 : narrW (htCarryNarr l) 0 ≠ narrW (htCarryNarr l) 8 :=
      narrW_ne hnN hnN (by decide) (by decide) (Or.inr (by decide))
    have hne16 : narrW (htCarryNarr l) 16 ≠ narrW (htCarryNarr l) 8 :=
      narrW_ne hnN hnN (by decide) (by decide) (Or.inr (by decide))
    refine ⟨?_, ?_, ?_⟩
    · rw [hm, if_neg hne0, h0, hlo0]
    · rw [hm, if_pos rfl]
    · rw [hm, if_neg hne16, h16, hhi]
  · rw [if_neg hin]
    have hin' : i ≠ htCarryNarr l := by rw [htCarryNarr_eq hl]; exact hin
    have hneK : ∀ k, k < 32 → narrW i k ≠ narrW (htCarryNarr l) 8 := fun k hk =>
      narrW_ne hi hnN hk (by decide) (Or.inl hin')
    refine ⟨?_, ?_, ?_⟩
    · rw [hm, if_neg (hneK 0 (by decide))]; exact h0
    · rw [hm, if_neg (hneK 8 (by decide))]; exact h8
    · rw [hm, if_neg (hneK 16 (by decide))]; exact h16

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
private theorem htSafe_preA : HtSafe [(0x1380, 0x1388)] := by unfold HtSafe; decide
private theorem htSafe_vt {sp : Word} (hsp : 0x5e200 + 32 ≤ sp.toNat) : HtSafe (htVerTreeMem sp) := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
private theorem htSafe_unrank {sp : Word} (hsp : 0x5e200 + 96 ≤ sp.toNat) :
    HtSafe [(0x1300, 0x1318), (sp.toNat - 96, sp.toNat)] := by
  intro rng hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-! ### Per-layer pre-hash (`ver_ht_loop` → `ecall`, `49` steps) -/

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
      (by decide) (by decide), hs4_5, hs4_12, ?_, ?_, ?_, ?_, ?_, ?_, hregs_all, hmemB⟩
  · rw [hregs4 .x8 (by decide), hregs3 .x8 (by decide), hregs2 .x8 (by decide), hs1_8]
  · rw [hregs4 .x18 (by decide), hregs3 .x18 (by decide), hregs2 .x18 (by decide), hs1_18]
  · rw [hregs4 .x19 (by decide), hregs3 .x19 (by decide), hregs2 .x19 (by decide), hs1_19]
  · rw [hregs4 .x20 (by decide), hs3_20]
  · rw [hregs4 .x21 (by decide), hregs3 .x21 (by decide), hregs2 .x21 (by decide), hs1_21]
  · rw [hregs4 .x26 (by decide), hregs3 .x26 (by decide), hregs2 .x26 (by decide), hs1_26]


/-! ### `ht_carry` + `wots_unrank` -/

private theorem getByte_eq_of_getMem {s t : MachineState} (a : Word)
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

/-- `ht_carry` (entered by `j ht_carry` with `check_hwots_carry`'s `a1 = rank % 2^64`, `a2 = carry`,
    `a3 = rank / 2^64`): either rejects `q ≥ HT_CARRY_MAXQ` (`htCarryReconstruct = none`, `ver_fail`) or rebuilds
    `NARR[htCarryNarr l]` as `htCarrySplice l w carry`, runs `wots_unrank` and jumps back to `_start` word `319`
    with `t0 = 0x1000`, `a0 = step1Idx`. -/
private theorem htCarry_spec (p : ParsedSig) (l rank carry : Nat) (s : MachineState)
    (hl : l < 4) (hrank : rank < N_HTX l) (hcarry : carry < htCarryT l)
    (hcw : (htCarryWire p l).toNat < 2 ^ 128)
    (hpc : s.pc = AutoLayout.VR_PC_ht_carry)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hs11 : s.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64))
    (hs12 : s.getReg .x12 = BitVec.ofNat 64 carry)
    (hs13 : s.getReg .x13 = BitVec.ofNat 64 (rank / 2 ^ 64))
    (hspU : SpWotsUnrankOk (s.getReg .x2)) (hinv : HtInv p s) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧
      n ≤ 23 + wotsUnrankMaxCycles l ∧ c ≤ 26 + wotsUnrankMaxCycles l ∧
      RegsPreserved (.x1 :: wotsUnrankClob) s t ∧
      MemEqOutside [(0x1300, 0x1318), (0x4560, 0x45e0), ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat)] s t ∧
      (htCarryReconstruct l (htCarryWire p l) carry = none → t.pc = AutoLayout.VR_PC_ver_fail) ∧
      (∀ x, htCarryReconstruct l (htCarryWire p l) carry = some x →
        t.pc = TP 319 ∧ t.getReg .x5 = 0x1000#64 ∧
        t.getReg .x10 = BitVec.ofNat 64 (step1Idx l (unrankWots l rank)) ∧
        (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf (unrankWots l rank) ci) ∧
        HtInv (htCarrySetSlot p l x) t) := by
  have hn := htCarryNarr_range hl
  have hnN : htCarryNarr l < N_NARR := by unfold N_NARR; omega
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsh43 : (43#64 : Word).toNat % 64 = 43 := rfl
  have haddrT : BitVec.ofNat 64 l <<< 7 + 385024#64 = ADDR_HT2 + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have haddr120 : BitVec.ofNat 64 l <<< 7 + 385144#64 = ADDR_HT2 + BitVec.ofNat 64 (128 * l) + 120#64 := by
    interval_cases l <;> decide
  have haddrN0 : BitVec.ofNat 64 (htCarryNarr l) <<< 5 + 12288#64 = narrW (htCarryNarr l) 0 := by
    interval_cases l <;> decide
  have haddrN8 : BitVec.ofNat 64 (htCarryNarr l) <<< 5 + 12296#64 = narrW (htCarryNarr l) 8 := by
    interval_cases l <;> decide
  have haddrN8' : narrW (htCarryNarr l) 0 + 8#64 = narrW (htCarryNarr l) 8 := by
    interval_cases l <;> decide
  have hnw8 : (narrW (htCarryNarr l) 8).toNat = 0x3000 + 32 * htCarryNarr l + 8 := narrW_toNat hnN (by decide)
  obtain ⟨hNarr, hpar, hctr, hht, hwd0, hwd1⟩ := hinv
  obtain ⟨_, _, _, _, _, _, _, h96, h112, h120⟩ := hht l hl
  have hNw : NarrAt s (htCarryNarr l) (htCarryWire p l) := by
    have h := hNarr (htCarryNarr l) hnN
    rwa [narrNodeOf_carryNarr p hl] at h
  obtain ⟨hNw0, hNw8, hNw16⟩ := hNw
  -- A [0..3]: t0 = HT2 + 128 l, t1 = htCarryNarr l
  have hsubA : CodeAt verifyImage (HC 0) hcBlkA := CodeAt.sub codeAt_htCarry 0 4 (by decide)
  have hpc0 : s.pc = HC 0 := by rw [hpc]; decide
  have hoblA : hcSymA.res.obligs s := by
    simp only [Result.obligs, hcSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh7]
    interval_cases l <;> decide
  have hstA : Steps verifyImage s 4 4 _ := symRun_reloc hcSymA hcIndepA hsubA s hpc0 hoblA
  set sA := hcSymA.res.st.toState s (hcSymA.res.pc.eval s + (HC 0 - 0x1000#64)) with hsAd
  have hpcA : sA.pc = HC 4 := by simp only [hsAd, SymState.toState_pc, hcSymA.res, E.eval]; decide
  have hregsA : RegsPreserved [.x5, .x6] s sA := SymState.regsPreserved hcPresA s _
  have hmemA : ∀ a, sA.getMem a = s.getMem a := SymState.memEq_of_nil hcMemNilA s _
  have hA5 : sA.getReg .x5 = ADDR_HT2 + BitVec.ofNat 64 (128 * l) := by
    simp only [hsAd, SymState.toState_getReg, hcSymA.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7, haddrT]
  have hA6 : sA.getReg .x6 = BitVec.ofNat 64 (htCarryNarr l) := by
    simp only [hsAd, SymState.toState_getReg, hcSymA.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7, haddr120,
      h120]
  have hA12 : sA.getReg .x12 = BitVec.ofNat 64 carry := by rw [hregsA .x12 (by decide), hs12]
  -- B [4..12]: t1 = NARR[n], t2 = lo1, t3 = sq, t4 = T sq + carry, t5 = MaxQ
  have hsubB : CodeAt verifyImage (HC 4) hcBlkB := CodeAt.sub codeAt_htCarry 4 9 (by decide)
  have hoblB : hcSymB.res.obligs sA := by
    simp only [Result.obligs, hcSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hA5, hA6, hsh5]
    interval_cases l <;> decide
  have hstB : Steps verifyImage sA 9 12 _ := symRun_reloc hcSymB hcIndepB hsubB sA hpcA hoblB
  set sB := hcSymB.res.st.toState sA (hcSymB.res.pc.eval sA + (HC 4 - 0x1000#64)) with hsBd
  have hpcB : sB.pc = HC 13 := by simp only [hsBd, SymState.toState_pc, hcSymB.res, E.eval]; decide
  have hregsB : RegsPreserved [.x6, .x7, .x28, .x29, .x30] sA sB := SymState.regsPreserved hcPresB sA _
  have hmemB : ∀ a, sB.getMem a = sA.getMem a := SymState.memEq_of_nil hcMemNilB sA _
  have hB6 : sB.getReg .x6 = narrW (htCarryNarr l) 0 := by
    simp only [hsBd, SymState.toState_getReg, hcSymB.res, RegFile.get, E.eval, BinOp.eval, hA6, hsh5, haddrN0]
  have hB7 : sB.getReg .x7 = nodeLo1 (htCarryWire p l) := by
    simp only [hsBd, SymState.toState_getReg, hcSymB.res, RegFile.get, E.eval, BinOp.eval, hA6, hsh5, haddrN8,
      hmemA, hNw8]
  have hB28 : sB.getReg .x28 = nodeLo1 (htCarryWire p l) >>> 43 := by
    simp only [hsBd, SymState.toState_getReg, hcSymB.res, RegFile.get, E.eval, BinOp.eval, hA6, hsh5, haddrN8,
      hmemA, hNw8, hsh43]
  have hB29 : sB.getReg .x29 =
      BitVec.ofNat 64 (htCarryT l) * (nodeLo1 (htCarryWire p l) >>> 43) + BitVec.ofNat 64 carry := by
    simp only [hsBd, SymState.toState_getReg, hcSymB.res, RegFile.get, E.eval, BinOp.eval, hA5, hA6, hA12, hsh5,
      haddrN8, hmemA, hNw8, hsh43, h112]
  have hB30 : sB.getReg .x30 = BitVec.ofNat 64 HT_CARRY_MAXQ := by
    simp only [hsBd, SymState.toState_getReg, hcSymB.res, RegFile.get, E.eval, BinOp.eval, hA5, hmemA, h96]
  -- C [13]: bgeu t4, t5, ver_fail
  have hsubC : CodeAt verifyImage (HC 13) hcBlkC := CodeAt.sub codeAt_htCarry 13 1 (by decide)
  have hstC : Steps verifyImage sB 1 1 _ := symRun_reloc hcSymC hcIndepC hsubC sB hpcB trivial
  set sC := hcSymC.res.st.toState sB (hcSymC.res.pc.eval sB + (HC 13 - 0x1000#64)) with hsCd
  have hregsC : RegsPreserved [] sB sC := SymState.regsPreserved hcPresC sB _
  have hmemC : ∀ a, sC.getMem a = sB.getMem a := SymState.memEq_of_nil hcMemNilC sB _
  obtain ⟨hult, hsplice⟩ := carry_words hl (htCarryWire p l) carry hcw hcarry
  have hcond : BitVec.ult (sB.getReg .x29) (sB.getReg .x30) =
      decide (carry + htCarryT l * ((htCarryWire p l).toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ) := by
    rw [hB29, hB30]; exact hult
  have hrecDef : htCarryReconstruct l (htCarryWire p l) carry =
      if carry + htCarryT l * ((htCarryWire p l).toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ then
        some (htCarrySplice l (htCarryWire p l) carry) else none := rfl
  have hregs_sC : RegsPreserved (.x1 :: wotsUnrankClob) s sC := by
    refine RegsPreserved.trans_same ?_ (hregsC.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregsB.mono (by decide))
    exact hregsA.mono (by decide)
  have hmem_sC : ∀ a, sC.getMem a = s.getMem a := fun a => by rw [hmemC, hmemB, hmemA]
  by_cases hq : carry + htCarryT l * ((htCarryWire p l).toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ
  swap
  · -- reject: `q ≥ HT_CARRY_MAXQ`
    have hpcF : sC.pc = AutoLayout.VR_PC_ver_fail := by
      have hc' : BitVec.ult (sB.getReg .x29) (sB.getReg .x30) = false := by rw [hcond]; exact decide_eq_false hq
      simp only [hsCd, SymState.toState_pc, hcSymC.res, E.eval, CmpOp.eval, hc', Bool.not_false,
        ↓reduceIte] <;> decide
    refine ⟨sC, _, _, (hstA.trans hstB).trans hstC, by omega, by omega, hregs_sC,
      fun a _ => hmem_sC a, fun _ => hpcF, fun x hx => ?_⟩
    rw [hrecDef, if_neg hq] at hx; cases hx
  -- accept
  have hpcS : sC.pc = HC 14 := by
    have hc' : BitVec.ult (sB.getReg .x29) (sB.getReg .x30) = true := by rw [hcond]; exact decide_eq_true hq
    simp only [hsCd, SymState.toState_pc, hcSymC.res, E.eval, CmpOp.eval, hc', Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] <;> decide
  obtain ⟨hlo1, hlo0, hhi⟩ := hsplice hq
  -- D [14..19]: NARR[n].w1 := lo1 + (q - sq) << 43; a0 = l; a2 = rank / 2^64
  have hC6 : sC.getReg .x6 = narrW (htCarryNarr l) 0 := by rw [hregsC .x6 (by decide), hB6]
  have hC7 : sC.getReg .x7 = nodeLo1 (htCarryWire p l) := by rw [hregsC .x7 (by decide), hB7]
  have hC28 : sC.getReg .x28 = nodeLo1 (htCarryWire p l) >>> 43 := by rw [hregsC .x28 (by decide), hB28]
  have hC29 : sC.getReg .x29 =
      BitVec.ofNat 64 (htCarryT l) * (nodeLo1 (htCarryWire p l) >>> 43) + BitVec.ofNat 64 carry := by
    rw [hregsC .x29 (by decide), hB29]
  have hsubD : CodeAt verifyImage (HC 14) hcBlkD := CodeAt.sub codeAt_htCarry 14 6 (by decide)
  have hoblD : hcSymD.res.obligs sC := by
    simp only [Result.obligs, hcSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hC6]
    interval_cases l <;> decide
  have hstD : Steps verifyImage sC 6 6 _ := symRun_reloc hcSymD hcIndepD hsubD sC hpcS hoblD
  set sD := hcSymD.res.st.toState sC (hcSymD.res.pc.eval sC + (HC 14 - 0x1000#64)) with hsDd
  have hpcD : sD.pc = HC 20 := by simp only [hsDd, SymState.toState_pc, hcSymD.res, E.eval]; decide
  have hregsD : RegsPreserved [.x7, .x10, .x12, .x29] sC sD := SymState.regsPreserved hcPresD sC _
  have hmD : ∀ a, sD.getMem a = if a = narrW (htCarryNarr l) 8 then
      nodeLo1 (htCarrySplice l (htCarryWire p l) carry) else s.getMem a := by
    intro a
    simp only [hsDd, SymState.toState_getMem, hcSymD.res, memEval, Addr.eval, E.eval, BinOp.eval, hC6, hC7,
      hC28, hC29, hsh43, haddrN8', hlo1, hmem_sC]
  have hD10 : sD.getReg .x10 = BitVec.ofNat 64 l := by
    simp only [hsDd, SymState.toState_getReg, hcSymD.res, RegFile.get, E.eval]
    rw [hregsC .x3 (by decide), hregsB .x3 (by decide), hregsA .x3 (by decide), hs3]
  have hD12 : sD.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by
    simp only [hsDd, SymState.toState_getReg, hcSymD.res, RegFile.get, E.eval]
    rw [hregsC .x13 (by decide), hregsB .x13 (by decide), hregsA .x13 (by decide), hs13]
  have hinvD : HtInv (htCarrySetSlot p l (htCarrySplice l (htCarryWire p l) carry)) sD :=
    HtInv.setSlot hl ⟨hNarr, hpar, hctr, hht, hwd0, hwd1⟩ hmD hlo0 hhi
  -- [20] jal ra, wots_unrank
  have hstJ := hcCallWu sD hpcD
  set sJ := (sD.setReg .x1 (HC 21)).setPC AutoLayout.VR_PC_wots_unrank with hsJd
  have hmJ : ∀ a, sJ.getMem a = sD.getMem a := fun a => by
    rw [hsJd, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hrJ : ∀ r, r ≠ .x1 → sJ.getReg r = sD.getReg r := fun r hr => by
    rw [hsJd, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hJ1 : sJ.getReg .x1 = HC 21 := by
    rw [hsJd, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hregsJ : RegsPreserved [.x1] sD sJ :=
    (setReg_regsPreserved (by decide) sD _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregs_sJ : RegsPreserved (.x1 :: wotsUnrankClob) s sJ := by
    refine RegsPreserved.trans_same ?_ (hregsJ.mono (by decide))
    exact RegsPreserved.trans_same hregs_sC (hregsD.mono (by decide))
  have hJ2 : sJ.getReg .x2 = s.getReg .x2 := hregs_sJ .x2 (by decide)
  have hinvJ := hinvD.of_memEq hmJ
  have hdpJ : WotsDpTableAt (wotsGrpOfLayer l) sJ := by
    unfold wotsGrpOfLayer
    split
    · exact hinvJ.2.2.2.2.1
    · exact hinvJ.2.2.2.2.2
  obtain ⟨_, _, j32, j40, _, _, _, _, _, _⟩ := hinvJ.2.2.2.1 l hl
  have hJ10 : sJ.getReg .x10 = BitVec.ofNat 64 l := by rw [hrJ .x10 (by decide), hD10]
  have hJ11 : sJ.getReg .x11 = BitVec.ofNat 64 (rank % 2 ^ 64) := by
    rw [hrJ .x11 (by decide), hregsD .x11 (by decide), hregsC .x11 (by decide), hregsB .x11 (by decide),
      hregsA .x11 (by decide), hs11]
  have hJ12 : sJ.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := by rw [hrJ .x12 (by decide), hD12]
  obtain ⟨kU, cU, tU, hkU, hcU, hstU, hpcU, hU10, hregsU, hmemU, hdigU⟩ :=
    wotsUnrank_spec codeAt_wu_vr codeAt_dm_vr codeAt_h0_vr codeAt_h1_vr l rank hl hrank sJ rfl hdpJ
      (by rw [hJ2]; exact hspU) j32 j40 hJ10 hJ11 hJ12
  have hpcU' : tU.pc = HC 21 := by rw [hpcU, hJ1]; decide
  -- E [21..22]: lui t0, 1; j _start + 4·319
  have hsubE : CodeAt verifyImage (HC 21) hcBlkE := CodeAt.sub codeAt_htCarry 21 2 (by decide)
  have hstE : Steps verifyImage tU 2 2 _ := symRun_reloc hcSymE hcIndepE hsubE tU hpcU' trivial
  set tE := hcSymE.res.st.toState tU (hcSymE.res.pc.eval tU + (HC 21 - 0x1000#64)) with htEd
  have hpcE : tE.pc = TP 319 := by simp only [htEd, SymState.toState_pc, hcSymE.res, E.eval]; decide
  have hregsE : RegsPreserved [.x5] tU tE := SymState.regsPreserved hcPresE tU _
  have hmemE : ∀ a, tE.getMem a = tU.getMem a := SymState.memEq_of_nil hcMemNilE tU _
  have hE5 : tE.getReg .x5 = 0x1000#64 := by simp [htEd, hcSymE.res, RegFile.get, E.eval]
  have hregs_all : RegsPreserved (.x1 :: wotsUnrankClob) s tE := by
    refine RegsPreserved.trans_same ?_ (hregsE.mono (by decide))
    exact RegsPreserved.trans_same hregs_sJ (hregsU.mono (by decide))
  have hspJ : 0x5e200 + 96 ≤ (sJ.getReg .x2).toNat := by
    rw [hJ2]; have := hspU.1; omega
  refine ⟨tE, _, _, ((((((hstA.trans hstB).trans hstC).trans hstD).trans hstJ).trans hstU).trans hstE),
    by omega, by omega, hregs_all, ?_, fun hx => ?_, fun x hx => ?_⟩
  · -- memory frame
    intro a ha
    have h1 := ha (0x1300, 0x1318) (by simp)
    have h2 := ha (0x4560, 0x45e0) (by simp)
    have h3 := ha ((s.getReg .x2).toNat - 96, (s.getReg .x2).toNat) (by simp)
    rw [hmemE, hmemU a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h1
          · rw [hJ2]; exact h3),
      hmJ, hmD, if_neg (fun heq => by rw [heq, hnw8] at h2; dsimp only at h2; omega)]
  · rw [hrecDef, if_pos hq] at hx; cases hx
  · rw [hrecDef, if_pos hq] at hx
    cases hx
    refine ⟨hpcE, hE5, ?_, ?_, ?_⟩
    · rw [hregsE .x10 (by decide), hU10]
    · intro ci hci
      have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
      rw [getByte_eq_of_getMem _ (hmemE _), hdigU ci hci, BitVec.toNat_ofNat]
      simp only [htVf, show ci < 24 by omega, ↓reduceDIte]
      exact Nat.mod_eq_of_lt (lt_trans (Fin.isLt _) (by decide))
    · refine (hinvJ.of_memEqOutside hmemU (htSafe_unrank hspJ)).of_memEq hmemE


/-! ### `[315..324]`: `check_hwots_carry`, `ht_carry`, `CTRS[6]`, `ht_ver_tree` arguments -/

/-- Registers changed between `_start` word `315` and `ht_ver_tree`'s entry. -/
def htMidClob : List Reg := [.x1, .x9, .x24, .x25] ++ wotsUnrankClob

/-- Memory written between word `315` and `ht_ver_tree`'s entry: `DIGITS`, `CTRS[6]`, the carried `NARR` words
    (`NARR[171..175)`) and `wots_unrank`'s `96 B` frame. -/
def htMidMem (sp : Word) : List (Nat × Nat) :=
  [(0x1300, 0x1318), (0x1380, 0x1388), (0x4560, 0x45e0), (sp.toNat - 96, sp.toNat)]

/-- The state at `ht_ver_tree`'s entry (from word `324`) once layer `l` decoded to `vHt` and the carried node was
    rebuilt (`p` is the updated view `htCarrySetSlot p₀ l x`). -/
def HtMidPost (p : ParsedSig) (l : Nat) (vHt : WotsDigits) (t : MachineState) : Prop :=
  t.pc = AutoLayout.VR_PC_ht_ver_tree ∧ t.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 325) ∧
  wotsValid l vHt ∧ t.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) ∧
  (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci) ∧
  HtInv p t ∧
  t.getReg .x9 = BitVec.ofNat 64 l ∧ t.getReg .x24 = BitVec.ofNat 64 (htL l) ∧
  t.getReg .x25 = BitVec.ofNat 64 (htW l - 1)

private theorem htMid_spec (p : ParsedSig) (l : Nat) (sp : Word) (wAns : BitVec 256) (u : MachineState)
    (hl4 : l < 4) (hspU : SpWotsUnrankOk sp) (hcw : (htCarryWire p l).toNat < 2 ^ 128)
    (hpc : u.pc = TP 315) (hH : HoutAt u wAns) (hinv : HtInv p u)
    (hu2 : u.getReg .x2 = sp) (hu3 : u.getReg .x3 = BitVec.ofNat 64 l)
    (hu26 : u.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage u n c t ∧
      n ≤ 77 + wotsUnrankMaxCycles l ∧ c ≤ 98 + wotsUnrankMaxCycles l ∧
      RegsPreserved htMidClob u t ∧ MemEqOutside (htMidMem sp) u t ∧
      (decodeHWotsCarry l wAns = none → t.pc = AutoLayout.VR_PC_ver_fail) ∧
      (∀ vHt carry, decodeHWotsCarry l wAns = some (vHt, carry) →
        htCarryReconstruct l (htCarryWire p l) carry = none → t.pc = AutoLayout.VR_PC_ver_fail) ∧
      (∀ vHt carry x, decodeHWotsCarry l wAns = some (vHt, carry) →
        htCarryReconstruct l (htCarryWire p l) carry = some x →
        HtMidPost (htCarrySetSlot p l x) l vHt t) := by
  have hsubDw : CodeAt verifyImage (TP 315) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 315 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 317) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 317 1 (by rw [verifyTopCode_len]; decide)
  have hsubJc : CodeAt verifyImage (TP 318) vrBlkHtJc :=
    CodeAt.sub codeAt_verifyTop 318 1 (by rw [verifyTopCode_len]; decide)
  have hsub319 : CodeAt verifyImage (TP 319) vrBlkHt319 :=
    CodeAt.sub codeAt_verifyTop 319 1 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 320) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 320 4 (by rw [verifyTopCode_len]; decide)
  have hspN : 0x5e200 + 96 ≤ sp.toNat := by have := hspU.1; omega
  -- [315] mv a0, gp
  have hstDw : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpc trivial
  set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 315 - 0x1000#64)) with hs5d
  have hpc5 : s5.pc = TP 316 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
  have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
    simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, hu3]
  -- [316] call check_hwots_carry
  have hstJ := vrCallChc s5 hpc5
  set s6 := (s5.setReg .x1 (TP 317)).setPC AutoLayout.VR_PC_check_hwots_carry with hs6d
  have hm6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
    rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
  have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10]
  have hregsJ6 : RegsPreserved [.x1] s5 s6 :=
    (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hht6 : Ht2ParamsAt s6 := hinv.2.2.2.1.of_getMem (fun a _ _ => hm6 a)
  obtain ⟨k7, c7, s7, hk7, hc7, hst7, hpc7', h7_10, h7ok, hregs7, hmem7⟩ :=
    checkHwotsCarry_spec codeAt_chc_vr l hl4 wAns s6 rfl hs6_10 (UnrankWots.HtCarryParamsAt.of_ht2 hht6)
      (by rw [hm6]; exact hH.1) (by rw [hm6]; exact hH.2.1) (by rw [hm6]; exact hH.2.2.1)
  have hk7' : k7 ≤ 44 := by split at hk7 <;> omega
  have hc7' : c7 ≤ 62 := by split at hc7 <;> omega
  have hpc7 : s7.pc = TP 317 := by
    rw [hpc7', hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  -- [317] beqz a0, ver_fail
  have hstChk : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7 trivial
  set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 317 - 0x1000#64)) with hs8d
  have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresHtChk s7 _
  have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHtChk s7 _
  have hregs_u8 : RegsPreserved (.x1 :: checkHwotsCarryClob) u s8 := by
    refine RegsPreserved.trans_same ?_ (hregs8.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregsJ6.mono (by decide))
    exact hregs5.mono (by decide)
  have hmem_u8 : ∀ a, s8.getMem a = u.getMem a := fun a => by rw [hmem8, hmem7, hm6]
  have hst_u8 : Steps verifyImage u (1 + 1 + k7 + 1) (1 + 1 + c7 + 1) s8 :=
    ((hstDw.trans hstJ).trans hst7).trans hstChk
  by_cases hok : hwotsCarryOk l wAns
  swap
  · -- `check_hwots_carry` rejects
    have hdecN : decodeHWotsCarry l wAns = none := by
      cases h : decodeHWotsCarry l wAns with
      | none => rfl
      | some _ => exact absurd ((decodeHWotsCarry_isSome_iff_ok l wAns).mp (by rw [h]; rfl)) hok
    have h7_10' : s7.getReg .x10 = 0#64 := by rw [h7_10, if_neg hok]
    have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10', beq_self_eq_true,
        ↓reduceIte]
      decide
    refine ⟨s8, _, _, hst_u8, by omega, by omega, hregs_u8.mono (by decide), fun a _ => hmem_u8 a,
      fun _ => hpc8, ?_, ?_⟩
    · intro vHt carry h; rw [hdecN] at h; cases h
    · intro vHt carry x h; rw [hdecN] at h; cases h
  -- `check_hwots_carry` accepts
  have h7_10' : s7.getReg .x10 = 1#64 := by rw [h7_10, if_pos hok]
  obtain ⟨h7_11, h7_12, h7_13⟩ := h7ok hok
  have hpc8 : s8.pc = TP 318 := by
    simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10',
      show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    decide
  -- [318] j ht_carry
  have hstJc : Steps verifyImage s8 1 1 _ := symRun_reloc vrSymHtJc vrIndepHtJc hsubJc s8 hpc8 trivial
  set s9 := vrSymHtJc.res.st.toState s8 (vrSymHtJc.res.pc.eval s8 + (TP 318 - 0x1000#64)) with hs9d
  have hpc9 : s9.pc = AutoLayout.VR_PC_ht_carry := by
    simp only [hs9d, SymState.toState_pc, vrSymHtJc.res, E.eval]; decide
  have hregs9 : RegsPreserved [] s8 s9 := SymState.regsPreserved vrPresHtJc s8 _
  have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil vrMemNilHtJc s8 _
  have hr9 : ∀ r, s9.getReg r = s7.getReg r := fun r => by
    rw [hregs9 r (by simp), hregs8 r (by simp)]
  have hregs_u9 : RegsPreserved (.x1 :: checkHwotsCarryClob) u s9 :=
    RegsPreserved.trans_same hregs_u8 (hregs9.mono (by decide))
  have hdec : decodeHWotsCarry l wAns =
      some (unrankWots l (hWotsX136 wAns % N_HTX l), (hWotsX136 wAns / N_HTX l) % htCarryT l) := by
    unfold decodeHWotsCarry
    rw [if_pos (show hWotsX136 wAns < WOTS_HIT_K * htCarryT l * N_HTX l from hok)]
  have hNpos : 0 < N_HTX l := by interval_cases l <;> decide
  have hrank : hWotsX136 wAns % N_HTX l < N_HTX l := Nat.mod_lt _ hNpos
  have hinv9 : HtInv p s9 := hinv.of_memEq (fun a => by rw [hmem9, hmem_u8])
  obtain ⟨t, n, c, hstC, hnC, hcC, hregsC, hmemC, hfailC, hokC⟩ :=
    htCarry_spec p l (hWotsX136 wAns % N_HTX l) ((hWotsX136 wAns / N_HTX l) % htCarryT l) s9 hl4 hrank
      (Nat.mod_lt _ (htCarryT_pos l)) hcw hpc9
      (by rw [hregs_u9 .x3 (by decide), hu3]) (by rw [hr9]; exact h7_11) (by rw [hr9]; exact h7_12)
      (by rw [hr9]; exact h7_13) (by rw [hregs_u9 .x2 (by decide), hu2]; exact hspU) hinv9
  have hs9_2 : s9.getReg .x2 = sp := by rw [hregs_u9 .x2 (by decide), hu2]
  rw [hs9_2] at hmemC
  have hregs_ut : RegsPreserved htMidClob u t :=
    RegsPreserved.trans hregs_u9 hregsC (by decide) (by decide)
  have hmem_ut : MemEqOutside (htMidMem sp) u t := by
    intro a ha
    rw [hmemC a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl
      · exact ha _ (by simp [htMidMem])
      · exact ha _ (by simp [htMidMem])
      · exact ha _ (by simp [htMidMem])), hmem9, hmem_u8]
  have hst_ut : Steps verifyImage u (1 + 1 + k7 + 1 + 1 + n) (1 + 1 + c7 + 1 + 1 + c) t :=
    (hst_u8.trans hstJc).trans hstC
  cases hrec : htCarryReconstruct l (htCarryWire p l) ((hWotsX136 wAns / N_HTX l) % htCarryT l) with
  | none =>
    -- `q ≥ HT_CARRY_MAXQ`
    have hpcT := hfailC hrec
    refine ⟨t, _, _, hst_ut, by omega, by omega, hregs_ut, hmem_ut, (fun h => by rw [hdec] at h; cases h), ?_, ?_⟩
    · intro vHt carry h hr
      rw [hdec] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hpcT
    · intro vHt carry x h hr
      rw [hdec] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hrec] at hr; cases hr
  | some x =>
    obtain ⟨hpcS, hS5, hS10, hdigS, hinvS⟩ := hokC x hrec
    -- [319] sd a0, 896(t0)   (CTRS[6] = step1Idx)
    have hobl319 : vrSymHt319.res.obligs t := by
      simp only [Result.obligs, vrSymHt319.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hS5]; decide
    have hst319 : Steps verifyImage t 1 1 _ := symRun_reloc vrSymHt319 vrIndepHt319 hsub319 t hpcS hobl319
    set s19 := vrSymHt319.res.st.toState t (vrSymHt319.res.pc.eval t + (TP 319 - 0x1000#64)) with hs19d
    have hpc19 : s19.pc = TP 320 := by simp only [hs19d, SymState.toState_pc, vrSymHt319.res, E.eval]; decide
    have hregs19 : RegsPreserved [] t s19 := SymState.regsPreserved vrPresHt319 t _
    have hctr19 : s19.getMem (ADDR_CTRS + 48#64) =
        BitVec.ofNat 64 (step1Idx l (unrankWots l (hWotsX136 wAns % N_HTX l))) := by
      simp only [hs19d, SymState.toState_getMem, vrSymHt319.res, memEval, Addr.eval, E.eval, hS5]
      split
      · exact hS10
      · rename_i h; exact (h (by decide)).elim
    have hm19 : ∀ a, a ≠ ADDR_CTRS + 48#64 → s19.getMem a = t.getMem a := by
      intro a ha
      simp only [hs19d, SymState.toState_getMem, vrSymHt319.res, memEval, Addr.eval, E.eval, hS5]
      split
      · rename_i h; exact absurd (h.trans (by decide)) ha
      · rfl
    have hmem19 : MemEqOutside [(0x1380, 0x1388)] t s19 := by
      intro a ha
      have h1 := ha (0x1380, 0x1388) List.mem_cons_self
      exact hm19 a (fun heq => by rw [heq] at h1; revert h1; decide)
    have hinv19 := hinvS.of_memEqOutside hmem19 htSafe_preA
    -- [320..323] s1 = gp, s8 = L, s9 = w - 1
    have hs19_26 : s19.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
      rw [hregs19 .x26 (by decide), hregsC .x26 (by decide), hregs_u9 .x26 (by decide), hu26]
    have hs19_3 : s19.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs19 .x3 (by decide), hregsC .x3 (by decide), hregs_u9 .x3 (by decide), hu3]
    have hparl := hinv19.2.1 l hl4
    simp only at hparl
    obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _⟩ := hparl
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    have hoblB : vrSymHtPreB.res.obligs s19 := by
      simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs19_26]
      interval_cases l <;> decide
    have hstPB : Steps verifyImage s19 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s19 hpc19 hoblB
    set s20 := vrSymHtPreB.res.st.toState s19 (vrSymHtPreB.res.pc.eval s19 + (TP 320 - 0x1000#64)) with hs20d
    have hpc20 : s20.pc = TP 324 := by
      simp only [hs20d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
    have hregs20 : RegsPreserved [.x9, .x24, .x25] s19 s20 := SymState.regsPreserved vrPresHtPreB s19 _
    have hmem20 : ∀ a, s20.getMem a = s19.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s19 _
    have hs20_9 : s20.getReg .x9 = BitVec.ofNat 64 l := by
      simp only [hs20d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs19_3]
    have hs20_24 : s20.getReg .x24 = BitVec.ofNat 64 (htL l) := by
      simp only [hs20d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs19_26]
      exact hpL
    have hs20_25 : s20.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
      simp only [hs20d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs19_26]
      rw [hpW]
      have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
      rwa [Nat.sub_add_cancel hw1] at h
    -- [324] call ht_ver_tree
    have hstJ2 := vrCallVt s20 hpc20
    set s21 := (s20.setReg .x1 (TP 325)).setPC AutoLayout.VR_PC_ht_ver_tree with hs21d
    have hm21 : ∀ a, s21.getMem a = s19.getMem a := fun a => by
      rw [hs21d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem20]
    have hs21_r : ∀ r, r ≠ .x1 → s21.getReg r = s20.getReg r := fun r hr => by
      rw [hs21d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hregsJ21 : RegsPreserved [.x1] s20 s21 :=
      (setReg_regsPreserved (by decide) s20 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hregs_t21 : RegsPreserved htMidClob t s21 := by
      refine RegsPreserved.trans_same ?_ (hregsJ21.mono (by decide))
      refine RegsPreserved.trans_same ?_ (hregs20.mono (by decide))
      exact hregs19.mono (by decide)
    have hmem_t21 : ∀ a, a ≠ ADDR_CTRS + 48#64 → s21.getMem a = t.getMem a := fun a ha => by
      rw [hm21, hm19 a ha]
    refine ⟨s21, _, _, ((hst_ut.trans hst319).trans hstPB).trans hstJ2, by omega, by omega,
      RegsPreserved.trans_same hregs_ut hregs_t21, ?_, (fun h => by rw [hdec] at h; cases h), ?_, ?_⟩
    · intro a ha
      rw [hmem_t21 a (fun heq => by
            have h1 := ha (0x1380, 0x1388) (by simp [htMidMem])
            rw [heq] at h1; revert h1; decide),
        hmem_ut a ha]
    · intro vHt carry h hr
      rw [hdec] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hrec] at hr; cases hr
    · intro vHt carry x' h hr
      rw [hdec] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hrec] at hr
      cases hr
      refine ⟨by rw [hs21d]; rfl, by rw [hs21d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        (unrankWots_validX hrank).1, by rw [hm21]; exact hctr19, ?_, hinv19.of_memEq hm21,
        by rw [hs21_r .x9 (by decide), hs20_9], by rw [hs21_r .x24 (by decide), hs20_24],
        by rw [hs21_r .x25 (by decide), hs20_25]⟩
      intro ci hci
      have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
      rw [getByte_eq_of_getMem _ (hmem_t21 _ ?_)]
      · exact hdigS ci hci
      · rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
        intro heq
        have h1 := congrArg BitVec.toNat heq
        have hal : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
          unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
        rw [bv_ofNat_toNat_small (by omega)] at hal
        rw [show (ADDR_CTRS + 48#64 : Word).toNat = 0x1380 from rfl] at h1
        omega


/-! ### `ver_ht_loop` (`verifyHtLoop`) -/

/-- Memory written by the HT loop: `HBUF`, `HOUT`, `DIGITS`, `CTRS[6]`, `EBUF`, `CHILD`, the carried `NARR` words
    (`NARR[171..175)`) and the `96 B` stack frame (`wots_unrank`, `ht_ver_tree`). -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1380, 0x1388), (0x2800, 0x2980), (0x2a40, 0x2a78),
    (0x4560, 0x45e0), (sp.toNat - 96, sp.toNat)]

/-- Per-layer step bound: `49` pre-hash + `1` `H_wots` + `77 + U_l` (`check_hwots_carry ≤ 44`, `ht_carry ≤ 23 + U_l`,
    `10` glue) + `ht_ver_tree` at `sumV = htV l` + `4` post. -/
def htLayerMaxSteps (l : Nat) : Nat :=
  131 + wotsUnrankMaxCycles l + htVerTreeMaxSteps (htL l) (htHeight l) (htV l)

/-- Per-layer cycle bound: `49` + the `130`-cycle `H_wots` block + `98 + U_l` (`check_hwots_carry ≤ 62`,
    `ht_carry ≤ 26 + U_l` with its `4`-cycle `mul`, `10` glue) + `ht_ver_tree` + `4`. -/
def htLayerMaxCycles (l : Nat) : Nat :=
  281 + wotsUnrankMaxCycles l + htVerTreeMaxCycles (htL l) (htHeight l) (htV l)

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)

private theorem htLayerMaxSteps_ge (l : Nat) : 131 + wotsUnrankMaxCycles l ≤ htLayerMaxSteps l := by
  unfold htLayerMaxSteps; omega
private theorem htLayerMaxCycles_ge (l : Nat) : 281 + wotsUnrankMaxCycles l ≤ htLayerMaxCycles l := by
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

private theorem cover_hbuf (sp : Word) :
    ∀ rng₁ ∈ [((0x1000 : Nat), (0x1040 : Nat))], ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
  exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, by decide⟩

private theorem cover_vt (sp : Word) :
    ∀ rng₁ ∈ htVerTreeMem sp, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a40, 0x2a78), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 96, sp.toNat), by simp [verHtMem], by dsimp only; omega, le_rfl⟩

private theorem cover_mid (sp : Word) :
    ∀ rng₁ ∈ htMidMem sp, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [htMidMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x1300, 0x1318), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1380, 0x1388), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(0x4560, 0x45e0), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 96, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

private theorem htParamsBounds (l : Nat) (hl : l < 4) :
    14 + htOthBase l + htL l ≤ N_NARR ∧ 139 + htAuthBase l + htHeight l ≤ N_NARR ∧
    1 ≤ htHeight l ∧ htHeight l < 32 ∧ 1 ≤ htW l := by
  interval_cases l <;> decide

private theorem SimRun.of_eq' {image : Image} {s : MachineState} {α : Type}
    {i₁ i₂ : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : i₁ = i₂) (hr : SimRun image s i₂ m P) : SimRun image s i₁ m P := h ▸ hr

/-- **`ver_ht_loop` spec**: exact lockstep simulation of the `d = 4` hypertree loop of `verify`'s `_start` against
    `Scheme.verifyHtLoop p rem remPos cur` (`cur` = ordered merged-root children at `CHILD`). Each layer sends one
    `H_wots` query; a `decodeHWotsCarry` or `htCarryReconstruct` reject goes to `ver_fail`; otherwise the carried
    wire node is rebuilt in `NARR` and the rest of the loop runs on `htCarrySetSlot p l x`. -/
theorem verHtLoop_spec (sp : Word) (hspU : SpWotsUnrankOk sp) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (p : ParsedSig) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      (∀ j : Fin D_LAYERS, p.ctrsHt j < htWireRadix j.val) →
      (∀ j, l ≤ j → j < 4 → (htCarryWire p j).toNat < 2 ^ 128) →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtInv p s →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur) (htLoopMaxSteps rem l)
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot) := by
  have hsubPost : CodeAt verifyImage (TP 325) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 325 4 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[314]? = some 0x00000073#32 := rfl
  have hspL : 0x1f0040 ≤ sp.toNat := hspU.1
  have hspSel : sp.toNat ≤ SEL_LO := hspU.2.1
  have hsp_al : sp.toNat % 8 = 0 := hspU.2.2
  have hsp_hi : sp.toNat ≤ MEMORY_BYTES := le_trans hspSel (by decide)
  have hsp_lo : 0x6000 ≤ sp.toNat := by omega
  have hsp_vt : 0x5e200 + 32 ≤ sp.toNat := by omega
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos cur p s _ hlrem hremPos hctrs hcw hpc hsp hs3 hs4 hC hinv
    have hlD : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hlD
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    obtain ⟨hob, hab, hhl_ge, hhl_lt, hw1⟩ := htParamsBounds l hl4
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    have hctrB : p.ctrsHt ⟨l, hlD⟩ < 2 ^ 24 :=
      lt_of_lt_of_le (hctrs ⟨l, hlD⟩) (le_trans (htWireRadix_le l) (le_trans (htMaxCtr_le l) (by decide)))
    obtain ⟨s4, hst4, hpc4, hq4, hv4, hs4_5, hs4_12, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21, hs4_26,
        hregs4, hmem4⟩ :=
      htPre_spec l remPos (p.ctrsHt ⟨l, hlD⟩) cur s hl4 hremPos hctrB (by rw [hpc]; decide) hs3 hs4 hC hinv.2.1
        (hinv.2.2.1 ⟨l, hlD⟩)
    have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_verifyTop 314 _ hecall_code s4 hpc4, decode_ecall]
    have hPreHash := SimRun.steps_then hst4 (SimRun.of_hash hfEcall hs4_5 hv4 hq4)
    have hinv4 : HtInv p s4 := hinv.of_memEqOutside hmem4 htSafe_hbuf
    have hs4_2 : s4.getReg .x2 = sp := by rw [hregs4 .x2 (by decide), hsp]
    have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs4 .x3 (by decide), hs3]
    have hmem_s4 : MemEqOutside (verHtMem sp) s s4 := MemEqOutside.mono hmem4 (cover_hbuf sp)
    unfold verifyHtLoop
    simp only [hl_eq]
    let PL : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
      MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
      c.steps ≤ (htLayerMaxSteps l - 50) + htLoopMaxSteps rem' (l + 1) ∧
      c.cycles ≤ (htLayerMaxCycles l - 179) + htLoopMaxCycles rem' (l + 1) ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot
    refine (SimRun.bind hPreHash (m₂ := (htLayerMaxSteps l - 50) + htLoopMaxSteps rem' (l + 1))
      (P₂ := fun _ _ _ => PL)
      (fun sH wAns _ ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
      subst hsH
      set u := writeHash s4 wAns with hu
      have hpcH : u.pc = TP 315 := by rw [hu, writeHash_pc, hpc4]; decide
      have hHu : HoutAt u wAns := HoutAt.writeHash wAns hs4_12
      have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := writeHash_memEqOutside_hout s4 wAns hs4_12
      have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by rw [hu, writeHash_getReg]
      have hinvU : HtInv p u := hinv4.of_memEqOutside hmemU htSafe_hout
      have hmem_s_u : MemEqOutside (verHtMem sp) s u :=
        MemEqOutside.trans hmem_s4 (MemEqOutside.mono hmemU (cover_one (by simp [verHtMem])))
      obtain ⟨t, n, c, hstM, hnM, hcM, hregsM, hmemM, hfail1, hfail2, hokM⟩ :=
        htMid_spec p l sp wAns u hl4 hspU (hcw l le_rfl hl4) hpcH hHu hinvU
          (by rw [hregsU, hs4_2]) (by rw [hregsU, hs4_3]) (by rw [hregsU, hs4_26])
      have hmem_s_t : MemEqOutside (verHtMem sp) s t :=
        MemEqOutside.trans hmem_s_u (MemEqOutside.mono hmemM (cover_mid sp))
      have hT2 : t.getReg .x2 = sp := by rw [hregsM .x2 (by decide), hregsU, hs4_2]
      have hT3 : t.getReg .x3 = BitVec.ofNat 64 l := by rw [hregsM .x3 (by decide), hregsU, hs4_3]
      have hT8 : t.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) := by
        rw [hregsM .x8 (by decide), hregsU, hs4_8]
      have hT18 : t.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
        rw [hregsM .x18 (by decide), hregsU, hs4_18]
      have hT19 : t.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
        rw [hregsM .x19 (by decide), hregsU, hs4_19]
      have hT20 : t.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
        rw [hregsM .x20 (by decide), hregsU, hs4_20]
      have hT21 : t.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) := by
        rw [hregsM .x21 (by decide), hregsU, hs4_21]
      cases hdec : decodeHWotsCarry l wAns with
      | none =>
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) hstM).conseq
          (m₂ := (htLayerMaxSteps l - 50) + htLoopMaxSteps rem' (l + 1)) (by unfold htLayerMaxSteps; omega) ?_
        rintro t' res c' ⟨rfl, rfl, rfl⟩ _
        exact ⟨hmem_s_t, hT2, by dsimp only; unfold htLayerMaxSteps; omega,
          by dsimp only; unfold htLayerMaxCycles; omega, hfail1 hdec⟩
      | some vc =>
        obtain ⟨vHt, carry⟩ := vc
        dsimp only
        cases hrec : htCarryReconstruct l (htCarryWire p l) carry with
        | none =>
          refine (SimRun.of_steps_val (none : Option (BitVec 256)) hstM).conseq
            (m₂ := (htLayerMaxSteps l - 50) + htLoopMaxSteps rem' (l + 1)) (by unfold htLayerMaxSteps; omega) ?_
          rintro t' res c' ⟨rfl, rfl, rfl⟩ _
          exact ⟨hmem_s_t, hT2, by dsimp only; unfold htLayerMaxSteps; omega,
            by dsimp only; unfold htLayerMaxCycles; omega, hfail2 vHt carry hdec hrec⟩
        | some x =>
          dsimp only
          have hpost := hokM vHt carry x hdec hrec
          have hcwP : ∀ j, l + 1 ≤ j → j < 4 → (htCarryWire (htCarrySetSlot p l x) j).toNat < 2 ^ 128 :=
            fun j hj1 hj2 => by
              rw [htCarryWire_setSlot_ne p hl4 hj2 (by omega) x]; exact hcw j (by omega) hj2
          have hctrsP : ∀ j : Fin D_LAYERS, (htCarrySetSlot p l x).ctrsHt j < htWireRadix j.val := hctrs
          generalize hp' : htCarrySetSlot p l x = p' at hpost hcwP hctrsP ⊢
          obtain ⟨hpcT, hraT, hvalidW, hctrT, hdigT, hinvT, hT9, hT24, hT25⟩ := hpost
          have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
          have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
            (14 + htOthBase l) (139 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
            (reconstructWotsChains l vHt (htStep1Of p' l) (htOthersOf p' l)) (htAuthOf p' l)
            hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p' l))
            (length_htAuthOf p' l) hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
            t hpcT hT8 hT9 hT18 hT19 hT20 hT21 hT24 hT25
            (by rw [hT2]; exact hsp_al) (by rw [hT2]; exact hsp_lo) (by rw [hT2]; exact hsp_hi)
            hctrT hdigT
            (fun i hi => by
              rw [narr_reconstruct_getElem p' hl4 vHt i hi]
              have hL := length_reconstructWotsChains l vHt (htStep1Of p' l) (length_htOthersOf p' l)
              exact hinvT.1 _ (chainIdxNat_lt hl4 (by omega) hob))
            (fun i hi => by
              rw [narr_htAuth_getElem p' hl4 i hi]
              have hL := length_htAuthOf p' l
              exact hinvT.1 _ (by omega))
          dsimp only at hvt
          rw [hsumV] at hvt
          have hVtRun := SimRun.steps_then hstM hvt
          let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
            MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
            c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
            c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
            match res with
            | none => t.pc = AutoLayout.VR_PC_ver_fail
            | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 329) ∧ HoutAt t topRoot
          have hauthLen := length_htAuthOf p' l
          refine SimRun.of_eq' (i₂ := verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
              (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p' l) (htOthersOf p' l)) (htAuthOf p' l) >>=
            fun top => if htMerged l then
                verifyHtLoop p' rem' (remPos / 2 ^ htHeight l)
                  (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                    ((htAuthOf p' l).getD (htHeight l - 1) 0))
              else pure (some top)) ?_ ?_
          · by_cases hl3 : l = 3
            · subst hl3
              rw [verTreeM_top _ _ _ _ _ _ hauthLen]
              simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
            · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
              rw [verTreeM_merged hl3]
              simp only [hm, ↓reduceIte, bind_assoc]
          refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
            (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _, _, _⟩, _, _⟩ _ => by
              have hpc12' : s12.pc = TP 325 := by rw [hpc12, hraT]; decide
              rw [hT2] at hmem12
              have hinv12 : HtInv p' s12 := hinvT.of_memEqOutside hmem12 (htSafe_vt hsp_vt)
              -- [325..328] tp = s2, gp++, blt gp, 4
              have hstPost : Steps verifyImage s12 4 4 _ :=
                symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
              set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 325 - 0x1000#64))
                with hs13d
              have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
              have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
              have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs12 .x3 (by decide), hT3]
              have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                rw [hregs12 .x18 (by decide), hT18]
              have hs12_2 : s12.getReg .x2 = sp := by rw [hregs12 .x2 (by decide), hT2]
              have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hs12_18]
              have hs13_2 : s13.getReg .x2 = sp := by rw [hregs13 .x2 (by decide), hs12_2]
              have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
                have h12 : MemEqOutside (verHtMem sp) t s12 := MemEqOutside.mono hmem12 (cover_vt sp)
                intro a ha; rw [hmem13, h12 a ha, hmem_s_t a ha]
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
                rintro t' res c ⟨rfl, rfl, rfl⟩ _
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
                have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ p' s13 (by omega) (by omega)
                  htree_lt hctrsP hcwP hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
                refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                  le_rfl ?_
                rintro t' res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
                refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                  by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
            (m₂ := (htLayerMaxSteps l - 50) + htLoopMaxSteps rem' (l + 1))
            (by unfold htLayerMaxSteps; omega) ?_
          rintro t' res c' ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
            ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
          refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
          · simp only [ExecCost.add] at *; unfold htLayerMaxSteps; omega
          · simp only [ExecCost.add] at *; unfold htLayerMaxCycles; omega)).conseq
      (m₂ := htLoopMaxSteps (rem' + 1) l)
      (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sH, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; have := htLayerMaxSteps_ge l; omega
    · simp only [ExecCost.add, htLoopMaxCycles, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *
      have := htLayerMaxCycles_ge l; omega

/-- Exact values of the HT-loop bounds for the full `d = 4` loop. -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 75685 ∧ htLoopMaxCycles 4 0 = 327969 := by decide

/-- **HT phase entry** (`_start` word `264` = `ver_ht_init`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p D_LAYERS pos cur` (`cur` = the merged forest root's children at `CHILD`). -/
theorem verHt_spec (p : ParsedSig) (sp : Word) (hspU : SpWotsUnrankOk sp)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val)
    (hcw : ∀ l, l < 4 → (htCarryWire p l).toNat < 2 ^ 128)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 264))
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) :
    SimRun verifyImage s (verifyHtLoop p D_LAYERS pos cur) (1 + htLoopMaxSteps 4 0)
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
  have hloop := verHtLoop_spec sp hspU 4 0 pos cur p s1 (by omega) (by decide) hpos hctrs
    (fun j _ hj => hcw j hj) hpc1 (by rw [hregs1 .x2 (by decide), hsp]) hs1_3
    (by rw [hregs1 .x4 (by decide), hs4]) (ChildAt.of_memEq hmem1 hC) (hinv.of_memEq hmem1)
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
  exact ⟨fun a ha => by rw [hmemT a ha, hmem1], hspT, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, hmatch⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
