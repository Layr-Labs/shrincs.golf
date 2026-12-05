import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.DecodeWots
import ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,889 B` `verify` hypertree loop (`ver_ht_loop`, `_start` words `256..325`)

Proves `verHtLoop_spec`: from `ver_ht_loop = 0x13ec` with `gp = l`, `tp = remPos`, the ordered merged-root
children `cur : Node × Node` at `CHILD` (`VerTree.ChildAt`) and the wire nodes of a `ParsedSig p` in `NARR`
(`NarrSigAt`), the `d = 4` HT loop lockstep-simulates `Scheme.verifyHtLoop p rem remPos cur`:

* per layer: `HT_PARAMS[l]` → `s3 = h`, `s5 = OB_l`, `s0 = AB_l = 141 + htAuthBase l`, `s4 = leaf`, `s2 = tree`;
  merged `H_wots` (`hwots_child_to_hbuf`): `lo128(CHILD[0])`, `lo128(CHILD[1])` in words `2..5`, the two
  `nodeHiBit`s in `w0[48..50)`, `CTRS[l + 1]` in `w0[24..48)`; `decode_wots` (`a1 = step1Idx` → `CTRS[6]`,
  `a2` = carried payload); `muladd_128_check` splices `NARR[141 + htAuthBase l] := x · P_l + pay`;
  `ht_ver_tree` (`VerTree.htVerTree_spec`, `verTreeM`) on `reconstructWotsChains l v (htStep1Of p l)
  (htOthersOf p l)` and `auth0 :: (htAuthOf p l).tail`;
* merged layers (`l < 3`) leave the next children in `CHILD`; the top layer (`l = 3`) leaves the raw root in
  `HOUT` and exits to the PK check (word `316`);
* `decode_wots` or splice failure branches to `ver_fail` exactly when the ideal returns `none`.

Exact per-layer step / cycle bounds (`htLayerMaxSteps`, `htLayerMaxCycles`) built from
`VerTree.htVerTreeMaxSteps / MaxCycles` at `sumV = htV l`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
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
      narrNodeOf p (chainIdxNat l (13 + htOthBase l) (step1Idx l v) i) := by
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
    rw [show 13 + htOthBase l + i = narrHtOther l i from rfl, narrNodeOf_htOther p hl (by omega)]
  · by_cases heq : i = si
    · subst heq
      rw [if_pos rfl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [show 8 + l = narrStep1Ht l from rfl, narrNodeOf_step1Ht p hl]
    · have hgt : si < i := by omega
      rw [if_neg heq, if_pos hgt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htk]
      rw [show i - si = (i - si - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      rw [show 13 + htOthBase l + i - 1 = narrHtOther l (i - 1) by unfold narrHtOther; omega,
        narrNodeOf_htOther p hl (by omega)]
      congr 1; omega

theorem narr_reconstruct_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (v : WotsDigits) (i : Nat)
    (hi : i < (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length) :
    (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l))[i] =
      narrNodeOf p (chainIdxNat l (13 + htOthBase l) (step1Idx l v) i) := by
  have hL : (reconstructWotsChains l v (htStep1Of p l) (htOthersOf p l)).length = htL l :=
    length_reconstructWotsChains l v _ (length_htOthersOf p l)
  rw [← narr_reconstruct p hl v i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem narr_htAuth_getElem (p : ParsedSig) {l : Nat} (hl : l < 4) (i : Nat)
    (hi : i < (htAuthOf p l).length) :
    (htAuthOf p l)[i] = narrNodeOf p (141 + htAuthBase l + i) := by
  have hL : (htAuthOf p l).length = htHeight l := length_htAuthOf p l
  rw [show 141 + htAuthBase l + i = narrHtAuth l i from rfl, narrNodeOf_htAuth p hl (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ### `_start` HT-loop blocks -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private def vrBlkHtInit  : List (BitVec 32) := (verifyTopCode.drop 256).take 1
private def vrBlkHtAddr  : List (BitVec 32) := (verifyTopCode.drop 257).take 12
private def vrBlkHtHdrA  : List (BitVec 32) := (verifyTopCode.drop 269).take 19
private def vrBlkHtCtr   : List (BitVec 32) := (verifyTopCode.drop 288).take 6
private def vrBlkHtHdrB  : List (BitVec 32) := (verifyTopCode.drop 294).take 13
private def vrBlkHtDw    : List (BitVec 32) := (verifyTopCode.drop 308).take 1
private def vrBlkHtChk   : List (BitVec 32) := (verifyTopCode.drop 310).take 1
private def vrBlkHtPreA  : List (BitVec 32) := (verifyTopCode.drop 311).take 2
private def vrBlkHtMa    : List (BitVec 32) := (verifyTopCode.drop 313).take 2
private def vrBlkHtMaChk : List (BitVec 32) := (verifyTopCode.drop 316).take 1
private def vrBlkHtPreB  : List (BitVec 32) := (verifyTopCode.drop 317).take 4
private def vrBlkHtPost  : List (BitVec 32) := (verifyTopCode.drop 322).take 4

shrincs_block vrSymHtInit := symRun {} vrBlkHtInit 0x1000#64 4
shrincs_block vrSymHtAddr := symRun {} vrBlkHtAddr 0x1000#64 16
shrincs_block vrSymHtHdrA := symRun {} vrBlkHtHdrA 0x1000#64 24
shrincs_block vrSymHtCtr  := symRun {} vrBlkHtCtr  0x1000#64 8
shrincs_block vrSymHtHdrB := symRun {} vrBlkHtHdrB 0x1000#64 16
shrincs_block vrSymHtDw   := symRun {} vrBlkHtDw   0x1000#64 4
shrincs_block vrSymHtChk  := symRun {} vrBlkHtChk  0x1000#64 4
shrincs_block vrSymHtPreA := symRun {} vrBlkHtPreA 0x1000#64 4
shrincs_block vrSymHtMa   := symRun {} vrBlkHtMa   0x1000#64 4
shrincs_block vrSymHtMaChk := symRun {} vrBlkHtMaChk 0x1000#64 4
shrincs_block vrSymHtPreB := symRun {} vrBlkHtPreB 0x1000#64 8
shrincs_block vrSymHtPost := symRun {} vrBlkHtPost 0x1000#64 8

private theorem vrIndepHtInit : allPcIndep vrBlkHtInit = true := rfl
private theorem vrIndepHtAddr : allPcIndep vrBlkHtAddr = true := rfl
private theorem vrIndepHtHdrA : allPcIndep vrBlkHtHdrA = true := rfl
private theorem vrIndepHtCtr  : allPcIndep vrBlkHtCtr  = true := rfl
private theorem vrIndepHtHdrB : allPcIndep vrBlkHtHdrB = true := rfl
private theorem vrIndepHtDw   : allPcIndep vrBlkHtDw   = true := rfl
private theorem vrIndepHtChk  : allPcIndep vrBlkHtChk  = true := rfl
private theorem vrIndepHtPreA : allPcIndep vrBlkHtPreA = true := rfl
private theorem vrIndepHtMa   : allPcIndep vrBlkHtMa   = true := rfl
private theorem vrIndepHtMaChk : allPcIndep vrBlkHtMaChk = true := rfl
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
private theorem vrPresHtPreA : regFilePreserved [.x5] vrSymHtPreA.res.st.regs = true := rfl
private theorem vrPresHtMa   : regFilePreserved [.x10, .x11] vrSymHtMa.res.st.regs = true := rfl
private theorem vrPresHtMaChk : regFilePreserved [] vrSymHtMaChk.res.st.regs = true := rfl
private theorem vrPresHtPreB : regFilePreserved [.x9, .x24, .x25] vrSymHtPreB.res.st.regs = true := rfl
private theorem vrPresHtPost : regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

private theorem vrMemNilHtInit : vrSymHtInit.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtCtr  : vrSymHtCtr.res.st.mem = [] := rfl
private theorem vrMemNilHtDw   : vrSymHtDw.res.st.mem = [] := rfl
private theorem vrMemNilHtChk  : vrSymHtChk.res.st.mem = [] := rfl
private theorem vrMemNilHtMa   : vrSymHtMa.res.st.mem = [] := rfl
private theorem vrMemNilHtMaChk : vrSymHtMaChk.res.st.mem = [] := rfl
private theorem vrMemNilHtPreB : vrSymHtPreB.res.st.mem = [] := rfl
private theorem vrMemNilHtPost : vrSymHtPost.res.st.mem = [] := rfl

private theorem vrCallDw : ∀ s : MachineState, s.pc = TP 309 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 310)).setPC AutoLayout.VR_PC_decode_wots) :=
  Steps.of_jal_ra_code codeAt_verifyTop 309 0x6f4000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallMa : ∀ s : MachineState, s.pc = TP 315 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 316)).setPC AutoLayout.VR_PC_muladd_128_check) :=
  Steps.of_jal_ra_code codeAt_verifyTop 315 0x140010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrOblPreB (l : Nat) (hl : l < 4) (s : MachineState)
    (h : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) : vrSymHtPreB.res.obligs s := by
  simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h]
  interval_cases l <;> decide

private theorem vrCallVt : ∀ s : MachineState, s.pc = TP 321 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 322)).setPC AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_verifyTop 321 0x339000ef#32 _ rfl rfl _ _ rfl (by decide)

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
    (rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1)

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
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hpl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7,
    (hw 64 (by decide)).trans h8, (hw 72 (by decide)).trans h9, (hw 80 (by decide)).trans h10,
    (hw 88 (by decide)).trans h11, (hw 96 (by decide)).trans h12,
    (hw 104 (by decide)).trans h13, (hw 112 (by decide)).trans h14⟩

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
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) : NarrSigAt t p :=
  fun i hi => NarrAt.of_memEqOutside hi hm hs (h i hi)

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  ⟨NarrSigAt.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).1)⟩

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

/-- Loop invariant of layer `L`: `HtInv` except the auth slots `NARR[141 + htAuthBase l']` (`l' < L`) already
    spliced by `muladd_128_check`, plus the `decode_wots` DP table. -/
def HtInvL (p : ParsedSig) (L : Nat) (s : MachineState) : Prop :=
  (∀ i < N_NARR, (∀ l' < L, i ≠ 141 + htAuthBase l') → NarrAt s i (narrNodeOf p i)) ∧
  HtParamsTableAt s ∧ CtrsHtAt p s ∧ WotsDpTableAt s

theorem HtInvL.ofHtInv {p : ParsedSig} {s : MachineState} (h : HtInv p s) (hdp : WotsDpTableAt s) :
    HtInvL p 0 s :=
  ⟨fun i hi _ => h.1 i hi, h.2.1, h.2.2, hdp⟩

theorem HtInvL.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {L : Nat} {s t : MachineState}
    (h : HtInvL p L s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges)
    (hd : ∀ rng ∈ ranges, rng.2 ≤ DATA_LO) : HtInvL p L t :=
  ⟨fun i hi hne => NarrAt.of_memEqOutside hi hm (fun rng hrng => (hs rng hrng).2.2) (h.1 i hi hne),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2.1 hm (fun rng hrng => (hs rng hrng).1),
   h.2.2.2.of_memEqOutside hm hd⟩

theorem HtInvL.of_memEq {p : ParsedSig} {L : Nat} {s t : MachineState}
    (h : HtInvL p L s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInvL p L t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h) (fun _ h => by simp at h)

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
private theorem htSafe_preA : HtSafe [(0x1380, 0x1388)] := by unfold HtSafe; decide
private theorem htSafe_vt {sp : Word} (hsp : 0x6000 ≤ sp.toNat) : HtSafe (htVerTreeMem sp) := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### Per-layer pre-hash (`ver_ht_loop` → `ecall`, `50` steps) -/

private theorem htPre_spec (p : ParsedSig) {L : Nat} (l remPos : Nat) (cur : Node × Node) (s : MachineState)
    (hl : l < 4) (hlD : l < D_LAYERS) (hrem : remPos < 2 ^ 37) (hctrB : p.ctrsHt ⟨l, hlD⟩ < 2 ^ 24)
    (hpc : s.pc = TP 257)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hinv : HtInvL p L s) :
    ∃ s4 : MachineState, Steps verifyImage s 50 50 s4 ∧
      s4.pc = TP 307 ∧
      hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (p.ctrsHt ⟨l, hlD⟩)
        cur.1 cur.2 ∧
      hashArgumentsValid s4 = true ∧ s4.getReg .x5 = 0#64 ∧ s4.getReg .x12 = ADDR_HOUT ∧
      s4.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      s4.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      s4.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      s4.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      s4.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      s4.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 ∧
      MemEqOutside [(0x1000, 0x1040)] s s4 := by
  have hsubAddr : CodeAt verifyImage (TP 257) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 257 12 (by rw [verifyTopCode_len]; decide)
  have hsubHdrA : CodeAt verifyImage (TP 269) vrBlkHtHdrA :=
    CodeAt.sub codeAt_verifyTop 269 19 (by rw [verifyTopCode_len]; decide)
  have hsubCtr : CodeAt verifyImage (TP 288) vrBlkHtCtr :=
    CodeAt.sub codeAt_verifyTop 288 6 (by rw [verifyTopCode_len]; decide)
  have hsubHdrB : CodeAt verifyImage (TP 294) vrBlkHtHdrB :=
    CodeAt.sub codeAt_verifyTop 294 13 (by rw [verifyTopCode_len]; decide)
  have hpar := hinv.2.1 l hl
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
  have hcaddr : (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  -- 1. HtAddr [251..262]
  have hoblA : vrSymHtAddr.res.obligs s := by
    simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh7]
    interval_cases l <;> decide
  have hst1 : Steps verifyImage s 12 12 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc hoblA
  set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (TP 257 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 269 := by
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
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr72, hp72]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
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
  -- 2. HtHdrA [263..281] (`hwots_child_to_hbuf`): lo128 of CHILD[0], CHILD[1] → HBUF[16..48), zero
  --    HBUF[48..64), `t3 = (nhi0 | nhi1 << 1) << 48`, tree → HBUF[8]
  have hst2 : Steps verifyImage s1 19 19 _ := symRun_reloc vrSymHtHdrA vrIndepHtHdrA hsubHdrA s1 hpc1 trivial
  set s2 := vrSymHtHdrA.res.st.toState s1 (vrSymHtHdrA.res.pc.eval s1 + (TP 269 - 0x1000#64)) with hs2d
  have hpc2 : s2.pc = TP 288 := by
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
  -- 3. HtCtr [282..287]: t2 = CTRS[l + 1]
  have hoblC : vrSymHtCtr.res.obligs s2 := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    simp only [Result.obligs, vrSymHtCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_3, hsh3]
    interval_cases l <;> decide
  have hst3 : Steps verifyImage s2 6 6 _ := symRun_reloc vrSymHtCtr vrIndepHtCtr hsubCtr s2 hpc2 hoblC
  set s3 := vrSymHtCtr.res.st.toState s2 (vrSymHtCtr.res.pc.eval s2 + (TP 288 - 0x1000#64)) with hs3d
  have hpc3 : s3.pc = TP 294 := by
    simp only [hs3d, SymState.toState_pc, vrSymHtCtr.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x5, .x7] s2 s3 := SymState.regsPreserved vrPresHtCtr s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilHtCtr s2 _
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩) := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
    have hc := hinv.2.2.1 ⟨l, hlD⟩
    simp only at hc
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
  -- 4. HtHdrB [288..300]: w0 → HBUF[0], a0 = HBUF, a1 = 64, a2 = HOUT
  have hs3_6 : s3.getReg .x6 = 0x1000#64 := by rw [hregs3 .x6 (by decide), hs2_6]
  have hoblB : vrSymHtHdrB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtHdrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6]
    decide
  have hst4 : Steps verifyImage s3 13 13 _ := symRun_reloc vrSymHtHdrB vrIndepHtHdrB hsubHdrB s3 hpc3 hoblB
  set s4 := vrSymHtHdrB.res.st.toState s3 (vrSymHtHdrB.res.pc.eval s3 + (TP 294 - 0x1000#64)) with hs4d
  have hpc4 : s4.pc = TP 307 := by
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
      (p.ctrsHt ⟨l, hlD⟩) cur.1 cur.2 := by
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

/-! ### `ver_ht_loop` (`verifyHtLoop`) -/

/-- Memory written by the HT loop: `HBUF`, `HOUT`, `DIGITS`, `CTRS[6]`, `EBUF`, `CHILD`, the spliced `NARR`
    auth slots (`muladd_128_check`) and the callees' stack frames (`decode_wots`: `112` bytes). -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1380, 0x1388), (0x2800, 0x2980),
    (0x2a40, 0x2a78), (0x3000, 0x46a0), (sp.toNat - 112, sp.toNat)]

/-- Per-layer step bound: `7,613` (`51` pre-hash + `H_wots`, `decode_wots ≤ 7,500`, `muladd_128_check ≤ 44`,
    `14` glue, `4` post) + `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat := 7613 + htVerTreeMaxSteps (htL l) (htHeight l) (htV l)

/-- Per-layer cycle bound: `7,998` (`180` pre-hash incl. the `H_wots` block, `decode_wots ≤ 7,500`,
    `muladd_128_check ≤ 300`, `14` glue, `4` post) + `ht_ver_tree`. -/
def htLayerMaxCycles (l : Nat) : Nat := 7998 + htVerTreeMaxCycles (htL l) (htHeight l) (htV l)

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)


private theorem htLayerMaxSteps_ge (l : Nat) : 7613 ≤ htLayerMaxSteps l := by unfold htLayerMaxSteps; omega
private theorem htLayerMaxCycles_ge (l : Nat) : 7998 ≤ htLayerMaxCycles l := by unfold htLayerMaxCycles; omega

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
  · exact ⟨(sp.toNat - 112, sp.toNat), by simp [verHtMem], by show sp.toNat - 112 ≤ sp.toNat - 32; omega, le_rfl⟩

private theorem htParamsBounds (l : Nat) (hl : l < 4) :
    13 + htOthBase l + htL l ≤ N_NARR ∧ 141 + htAuthBase l + htHeight l ≤ N_NARR ∧
    1 ≤ htHeight l ∧ htHeight l < 32 ∧ 1 ≤ htW l := by
  interval_cases l <;> decide

private theorem cover_dw (sp : Word) :
    ∀ rng₁ ∈ dwMem sp, ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [dwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(0x1300, 0x1318), by simp [verHtMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 112, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

private theorem cover_mc (sp : Word) {idx : Nat} (hidx : idx < 181) :
    ∀ rng₁ ∈ [(0x3000 + 32 * idx, 0x3000 + 32 * idx + 24), (sp.toNat - 32, sp.toNat)],
      ∃ rng₂ ∈ verHtMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := by
  intro rng hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(0x3000, 0x46a0), by simp [verHtMem], by show 0x3000 ≤ 0x3000 + 32 * idx; omega,
      by show 0x3000 + 32 * idx + 24 ≤ 0x46a0; omega⟩
  · exact ⟨(sp.toNat - 112, sp.toNat), by simp [verHtMem], by show sp.toNat - 112 ≤ sp.toNat - 32; omega, le_rfl⟩

/-- `muladd_128_check`'s write ranges avoid `CTRS[1..5)`, `HT_PARAMS` and the `decode_wots` DP table. -/
private theorem mc_ranges_ok {sp : Word} {idx : Nat} (hidx : idx < 181) (hlo : 0x6000 ≤ sp.toNat)
    (hhi : sp.toNat ≤ DATA_LO) :
    ∀ rng ∈ [(0x3000 + 32 * idx, 0x3000 + 32 * idx + 24), (sp.toNat - 32, sp.toNat)],
      (rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) ∧ (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) ∧ rng.2 ≤ DATA_LO := by
  intro rng hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  unfold DATA_LO at hhi ⊢
  rcases hrng with rfl | rfl <;> simp only <;> omega

private theorem dl_one {a b : Nat} (h : b ≤ DATA_LO) : ∀ rng ∈ [(a, b)], rng.2 ≤ DATA_LO := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h

private theorem htSafe_dwm {sp : Word} (hsp : 0x6000 ≤ sp.toNat) : HtSafe (dwMem sp) := by
  intro rng hrng
  simp only [dwMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl <;> simp <;> omega

private theorem dl_dwm {sp : Word} (hsp : sp.toNat ≤ DATA_LO) : ∀ rng ∈ dwMem sp, rng.2 ≤ DATA_LO := by
  intro rng hrng
  simp only [dwMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl
  · decide
  · exact hsp

private theorem dl_vt {sp : Word} (hsp : sp.toNat ≤ DATA_LO) : ∀ rng ∈ htVerTreeMem sp, rng.2 ≤ DATA_LO := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> first | decide | exact hsp

private theorem htChainBound (l : Nat) (hl : l < 4) : 13 + htOthBase l + htL l ≤ 144 := by
  interval_cases l <;> decide

private theorem htCarryP_le (l : Nat) : htCarryP l ≤ 53614 := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryP]

private theorem htAuthBase_mono {l' l : Nat} (h : l' < l) (hl : l < 4) : htAuthBase l' + 1 ≤ htAuthBase l := by
  interval_cases l <;> interval_cases l' <;> decide

private theorem narrAt_of_memEq {s t : MachineState} {j : Nat} {nd : Node}
    (hm : ∀ a, t.getMem a = s.getMem a) (h : NarrAt s j nd) : NarrAt t j nd :=
  ⟨(hm _).trans h.1, (hm _).trans h.2.1, (hm _).trans h.2.2⟩

/-- `NARR[141 + htAuthBase l]` is the carried Merkle slot `htAuthBase l`. -/
private theorem htAuthOf_head (p : ParsedSig) {l : Nat} (hl : l < D_LAYERS) :
    narrNodeOf p (141 + htAuthBase l) = p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩ := by
  have hl4 : l < 4 := hl
  have hh : 0 < (htAuthOf p l).length := by rw [length_htAuthOf]; interval_cases l <;> decide
  have h := narr_htAuth_getElem p hl4 0 hh
  rw [Nat.add_zero] at h
  rw [← h]
  simp [htAuthOf, htAuthBase_lt l hl]

private theorem SimRun.of_eq' {image : Image} {s : MachineState} {α : Type}
    {i₁ i₂ : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : i₁ = i₂) (hr : SimRun image s i₂ m P) : SimRun image s i₁ m P := h ▸ hr

/-- **`ver_ht_loop` spec**: exact lockstep simulation of the `d = 4` hypertree loop of `verify`'s
    `_start` against `Scheme.verifyHtLoop p rem remPos cur` (`cur` = ordered merged-root children at
    `CHILD`). -/
theorem verHtLoop_spec (p : ParsedSig) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ DATA_LO)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (hauth : ∀ l (hl : l < D_LAYERS), (p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtInvL p l s →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur) (htLoopMaxSteps rem l)
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 326) ∧ HoutAt t topRoot) := by
  have hsubDw : CodeAt verifyImage (TP 308) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 308 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 310) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 310 1 (by rw [verifyTopCode_len]; decide)
  have hsubPreA : CodeAt verifyImage (TP 311) vrBlkHtPreA :=
    CodeAt.sub codeAt_verifyTop 311 2 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 317) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 317 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 322) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 322 4 (by rw [verifyTopCode_len]; decide)
  have hsubMa : CodeAt verifyImage (TP 313) vrBlkHtMa :=
    CodeAt.sub codeAt_verifyTop 313 2 (by rw [verifyTopCode_len]; decide)
  have hsubMaChk : CodeAt verifyImage (TP 316) vrBlkHtMaChk :=
    CodeAt.sub codeAt_verifyTop 316 1 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[307]? = some 0x00000073#32 := rfl
  have hsp_mb : sp.toNat ≤ MEMORY_BYTES := le_trans hsp_hi (by decide)
  have huh : CodeAt verifyImage (AutoLayout.VR_PC_decode_wots + BitVec.ofNat 64 (4 * 180)) dwUnrankHalfCode := by
    rw [show AutoLayout.VR_PC_decode_wots + BitVec.ofNat 64 (4 * 180) = AutoLayout.VR_PC_dw_unrank_half by decide]
    exact codeAt_dwUnrankHalf_verify
  have hspN : sp.toNat < 2 ^ 64 := sp.isLt
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos cur s _ hlrem hremPos hpc hsp hs3 hs4 hC hinv
    have hlD : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hlD
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    obtain ⟨hob, hab, hhl_ge, hhl_lt, hw1⟩ := htParamsBounds l hl4
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    obtain ⟨s4, hst4, hpc4, hq4, hv4, hs4_5, hs4_12, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21, hs4_26,
        hregs4, hmem4⟩ :=
      htPre_spec p l remPos cur s hl4 hlD hremPos (hctrs ⟨l, hlD⟩) (by rw [hpc]; decide) hs3 hs4 hC hinv
    have hinv4 : HtInvL p l s4 := hinv.of_memEqOutside hmem4 htSafe_hbuf (dl_one (by decide))
    have hs4_2 : s4.getReg .x2 = sp := by rw [hregs4 .x2 (by decide), hsp]
    have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs4 .x3 (by decide), hs3]
    have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_verifyTop 307 _ hecall_code s4 hpc4, decode_ecall]
    have hPreHash := SimRun.steps_then hst4 (SimRun.of_hash hfEcall hs4_5 hv4 hq4)
    unfold verifyHtLoop
    simp only [hl_eq]
    let Pht2 : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
      MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
      c.steps ≤ (htLayerMaxSteps l - 51) + htLoopMaxSteps rem' (l + 1) ∧
      c.cycles ≤ (htLayerMaxCycles l - 180) + htLoopMaxCycles rem' (l + 1) ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 326) ∧ HoutAt t topRoot
    refine (SimRun.bind hPreHash (m₂ := (htLayerMaxSteps l - 51) + htLoopMaxSteps rem' (l + 1))
      (P₂ := fun _ _ _ => Pht2)
      (fun sH wAns _ ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
      subst hsH
      set u := writeHash s4 wAns with hu
      have hpcH : u.pc = TP 308 := by rw [hu, writeHash_pc, hpc4]; decide
      have hHu : HoutAt u wAns := HoutAt.writeHash wAns hs4_12
      have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := writeHash_memEqOutside_hout s4 wAns hs4_12
      have hinvU : HtInvL p l u := hinv4.of_memEqOutside hmemU htSafe_hout (dl_one (by decide))
      have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by rw [hu, writeHash_getReg]
      -- [302] mv a0, gp
      have hstDw : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcH trivial
      set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 308 - 0x1000#64)) with hs5d
      have hpc5 : s5.pc = TP 309 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
      have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
      have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
      have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
        simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, hregsU, hs4_3]
      -- [303] call decode_wots
      have hstJ := vrCallDw s5 hpc5
      set s6 := (s5.setReg .x1 (TP 310)).setPC AutoLayout.VR_PC_decode_wots with hs6d
      have hm6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
        rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
      have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 l := by
        rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10]
      have hinv6 : HtInvL p l s6 := hinvU.of_memEq hm6
      have hs6_2 : s6.getReg .x2 = sp := by
        rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregs5 .x2 (by decide), hregsU, hs4_2]
      obtain ⟨nDw, cDw, s7, hstDwR, hnDw, hcDw, hpc7', hdwR, hregs7⟩ :=
        decodeWotsVerify_spec codeAt_decodeWots_verify huh l hl4 wAns s6 rfl hs6_10
          (by rw [hs6_2]; exact hsp_al) (by rw [hs6_2]; omega) (by rw [hs6_2]; exact hsp_hi)
          hinv6.2.1 hinv6.2.2.2
          (by rw [hm6]; exact hHu.1) (by rw [hm6]; exact hHu.2.1) (by rw [hm6]; exact hHu.2.2.1)
      rw [hs6_2] at hdwR
      have hmem7 : MemEqOutside (dwMem sp) s6 s7 := by
        revert hdwR
        cases decodeHWotsCarry l wAns with
        | none => intro h a _; exact h.2.1 a
        | some vp => obtain ⟨v, pay⟩ := vp; intro h; exact h.2.2.2.2
      have hpc7 : s7.pc = TP 310 := by
        rw [hpc7', hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
      have hinv7 : HtInvL p l s7 := hinv6.of_memEqOutside hmem7 (htSafe_dwm hsp_lo) (dl_dwm hsp_hi)
      -- [304] beqz a0, ver_fail
      have hstChk : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7 trivial
      set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 310 - 0x1000#64)) with hs8d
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
      have hmem_s_s8 : MemEqOutside (verHtMem sp) s s8 := by
        have h1 : MemEqOutside (verHtMem sp) s s4 := MemEqOutside.mono hmem4 (cover_hbuf sp)
        have h2 : MemEqOutside (verHtMem sp) s4 u := MemEqOutside.mono hmemU (cover_one (by simp [verHtMem]))
        have h3 : MemEqOutside (verHtMem sp) u s7 := by
          have h37 : MemEqOutside (verHtMem sp) s6 s7 := MemEqOutside.mono hmem7 (cover_dw sp)
          intro a ha; rw [h37 a ha, hm6]
        intro a ha; rw [hmem8, h3 a ha, h2 a ha, h1 a ha]
      have hs8_2 : s8.getReg .x2 = sp := by rw [hregs_u8 .x2 (by decide), hregsU, hs4_2]
      cases hdw : decodeHWotsCarry l wAns with
      | none =>
        rw [hdw] at hdwR
        have h7_10 : s7.getReg .x10 = 0#64 := hdwR.1
        have hpc8 : s8.pc = AutoLayout.VR_PC_ver_fail := by
          simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
            beq_self_eq_true, ↓reduceIte]
          decide
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) hDwAll).conseq
          (m₂ := (htLayerMaxSteps l - 51) + htLoopMaxSteps rem' (l + 1))
          (by have := htLayerMaxSteps_ge l; omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hmem_s_s8, hs8_2, by have := htLayerMaxSteps_ge l; simp; omega,
          by have := htLayerMaxCycles_ge l; simp; omega, hpc8⟩
      | some vp =>
        obtain ⟨vHt, pay⟩ := vp
        have hlD : l < D_LAYERS := hl4
        have hidxN : 141 + htAuthBase l < N_NARR := by interval_cases l <;> decide
        have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
        have hWlt : htW l - 1 + 1 < 2 ^ 64 := by interval_cases l <;> decide
        rw [hdw] at hdwR
        obtain ⟨h7_10, h7_11, h7_12, h7dig, _⟩ := hdwR
        have hpayP : pay < htCarryP l := decodeHWotsCarry_payload_lt hdw
        have hpc8 : s8.pc = TP 311 := by
          simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
            show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          decide
        -- [311..312] CTRS[6] = step1Idx
        have hoblA : vrSymHtPreA.res.obligs s8 := by
          simp only [Result.obligs, vrSymHtPreA.res, Oblig.all]; try decide
        have hstPA : Steps verifyImage s8 2 2 _ := symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s8 hpc8 hoblA
        set s9 := vrSymHtPreA.res.st.toState s8 (vrSymHtPreA.res.pc.eval s8 + (TP 311 - 0x1000#64)) with hs9d
        have hpc9 : s9.pc = TP 313 := by simp only [hs9d, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
        have hregs9 : RegsPreserved [.x5] s8 s9 := SymState.regsPreserved vrPresHtPreA s8 _
        have hm9 : ∀ a, s9.getMem a = if a = 4992#64 then s8.getReg .x11 else s8.getMem a := fun a => by
          simp only [hs9d, SymState.toState_getMem, vrSymHtPreA.res, memEval]; rfl
        have hs9_ctr : s9.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
          rw [hm9, if_pos (show ADDR_CTRS + 48#64 = 4992#64 from rfl), hregs8 .x11 (by decide)]; exact h7_11
        have hmem9 : MemEqOutside [(0x1380, 0x1388)] s8 s9 := by
          intro a ha
          have h1 := ha (0x1380, 0x1388) List.mem_cons_self
          rw [hm9, if_neg (fun heq => by rw [heq] at h1; revert h1; decide)]
        have hinv9 : HtInvL p l s9 :=
          (hinv7.of_memEq hmem8).of_memEqOutside hmem9 htSafe_preA (dl_one (by decide))
        have hs9_26 : s9.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
          rw [hregs9 .x26 (by decide), hregs_u8 .x26 (by decide), hregsU, hs4_26]
        have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs9 .x3 (by decide), hregs_u8 .x3 (by decide), hregsU, hs4_3]
        have hs9_8 : s9.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
          rw [hregs9 .x8 (by decide), hregs_u8 .x8 (by decide), hregsU, hs4_8]
        have hparl := hinv9.2.1 l hl4
        simp only at hparl
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpCP⟩ := hparl
        -- [313..314] a0 = s0 (`141 + htAuthBase l`), a1 = `htCarryP l`
        have hoblM : vrSymHtMa.res.obligs s9 := by
          simp only [Result.obligs, vrSymHtMa.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_26]
          interval_cases l <;> decide
        have hstM : Steps verifyImage s9 2 2 _ := symRun_reloc vrSymHtMa vrIndepHtMa hsubMa s9 hpc9 hoblM
        set s9m := vrSymHtMa.res.st.toState s9 (vrSymHtMa.res.pc.eval s9 + (TP 313 - 0x1000#64)) with hs9md
        have hpc9m : s9m.pc = TP 315 := by simp only [hs9md, SymState.toState_pc, vrSymHtMa.res, E.eval]; decide
        have hregs9m : RegsPreserved [.x10, .x11] s9 s9m := SymState.regsPreserved vrPresHtMa s9 _
        have hmem9m : ∀ a, s9m.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilHtMa s9 _
        have hs9m_10 : s9m.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
          simp only [hs9md, SymState.toState_getReg, vrSymHtMa.res, RegFile.get, E.eval, BinOp.eval, hs9_8,
            BitVec.add_zero]
        have hs9m_11 : s9m.getReg .x11 = BitVec.ofNat 64 (htCarryP l) := by
          simp only [hs9md, SymState.toState_getReg, vrSymHtMa.res, RegFile.get, E.eval, BinOp.eval, hs9_26]
          exact hpCP
        -- [315] call muladd_128_check
        have hstJM := vrCallMa s9m hpc9m
        set s9c := (s9m.setReg .x1 (TP 316)).setPC AutoLayout.VR_PC_muladd_128_check with hs9cd
        have hm9c : ∀ a, s9c.getMem a = s9.getMem a := fun a => by
          rw [hs9cd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem9m]
        have hs9c_r : ∀ r, r ≠ .x1 → s9c.getReg r = s9m.getReg r := fun r hr => by
          rw [hs9cd, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
        have hs9c_2 : s9c.getReg .x2 = sp := by
          rw [hs9c_r .x2 (by decide), hregs9m .x2 (by decide), hregs9 .x2 (by decide), hs8_2]
        have hs9c_12 : s9c.getReg .x12 = BitVec.ofNat 64 pay := by
          rw [hs9c_r .x12 (by decide), hregs9m .x12 (by decide), hregs9 .x12 (by decide),
            hregs8 .x12 (by decide), h7_12]
        have hinv9c : HtInvL p l s9c := hinv9.of_memEq hm9c
        set nd := p.merkle ⟨htAuthBase l, htAuthBase_lt l hlD⟩ with hndd
        have hnd : NarrAt s9c (141 + htAuthBase l) nd := by
          rw [hndd, ← htAuthOf_head p hlD]
          exact hinv9c.1 _ hidxN (fun l' hl' => by have := htAuthBase_mono hl' hl4; omega)
        have hnd112 : nd.toNat < 2 ^ 112 := hauth l hlD
        have hPle := htCarryP_le l
        have hv : nd.toNat * htCarryP l + pay < 2 ^ 128 := by
          have h1 : nd.toNat * htCarryP l ≤ (2 ^ 112 - 1) * 53614 := Nat.mul_le_mul (by omega) hPle
          have h2 : pay < 53614 := lt_of_lt_of_le hpayP hPle
          exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt h1 h2) (by norm_num)
        obtain ⟨s9d, kM, cM, hstMR, hkM, hcM, hpcM', hx10M, hnarrM, hothM, hmemM, hregsM⟩ :=
          mulAdd128Check_spec s9c rfl (141 + htAuthBase l) hidxN
            (by rw [hs9c_r .x10 (by decide), hs9m_10]) (htCarryP l) pay (lt_of_le_of_lt hPle (by norm_num))
            (lt_trans (lt_of_lt_of_le hpayP hPle) (by norm_num))
            (by rw [hs9c_r .x11 (by decide), hs9m_11]) hs9c_12 nd hnd (lt_trans hnd112 (by norm_num)) hv
            (by rw [hs9c_2]; exact hsp_al) (by rw [hs9c_2]; exact hsp_lo) (by rw [hs9c_2]; exact hsp_mb)
        rw [hs9c_2] at hmemM
        have hmcOk := mc_ranges_ok (idx := 141 + htAuthBase l) hidxN hsp_lo hsp_hi
        have hpc9d : s9d.pc = TP 316 := by
          rw [hpcM', hs9cd, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
        -- [316] beqz a0, ver_fail
        have hstMC : Steps verifyImage s9d 1 1 _ :=
          symRun_reloc vrSymHtMaChk vrIndepHtMaChk hsubMaChk s9d hpc9d trivial
        set s9e := vrSymHtMaChk.res.st.toState s9d (vrSymHtMaChk.res.pc.eval s9d + (TP 316 - 0x1000#64))
          with hs9ed
        have hregs9e : RegsPreserved [] s9d s9e := SymState.regsPreserved vrPresHtMaChk s9d _
        have hmem9e : ∀ a, s9e.getMem a = s9d.getMem a := SymState.memEq_of_nil vrMemNilHtMaChk s9d _
        have hregs_9_9e : RegsPreserved (.x1 :: .x10 :: .x11 :: mulAddClob) s9 s9e := by
          refine RegsPreserved.trans_same ?_ (hregs9e.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregsM.mono (by decide))
          refine RegsPreserved.trans_same ?_ ((setReg_regsPreserved (by decide) s9m _).trans
            (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
          exact hregs9m.mono (by decide)
        have hmem_8_9e : MemEqOutside (verHtMem sp) s8 s9e := by
          have h9 : MemEqOutside (verHtMem sp) s8 s9 := MemEqOutside.mono hmem9 (cover_one (by simp [verHtMem]))
          have hM : MemEqOutside (verHtMem sp) s9c s9d := MemEqOutside.mono hmemM (cover_mc sp hidxN)
          intro a ha; rw [hmem9e, hM a ha, hm9c, h9 a ha]
        have hMaAll : Steps verifyImage s8 (2 + 2 + 1 + kM + 1) (2 + 2 + 1 + cM + 1) s9e :=
          Steps.of_eq ((((hstPA.trans hstM).trans hstJM).trans hstMR).trans hstMC) (by omega) (by omega)
        have hs9e_2 : s9e.getReg .x2 = sp := by rw [hregs_9_9e .x2 (by decide), hregs9 .x2 (by decide), hs8_2]
        by_cases hfit : nd.toNat * htCarryP l + pay < MERKLE_RADIX
        swap
        · -- the spliced auth node is out of range: `ver_fail`
          have hsplN : spliceNode nd (htCarryP l) pay = none := by
            unfold spliceNode; dsimp only; rw [if_neg hfit]
          have h9d_10 : s9d.getReg .x10 = 0#64 := by rw [hx10M, if_neg hfit]
          have hpc9e : s9e.pc = AutoLayout.VR_PC_ver_fail := by
            simp only [hs9ed, SymState.toState_pc, vrSymHtMaChk.res, E.eval, CmpOp.eval, h9d_10,
              beq_self_eq_true, ↓reduceIte]
            decide
          simp only [hsplN]
          refine (SimRun.of_steps_val (none : Option (BitVec 256)) (hDwAll.trans hMaAll)).conseq
            (m₂ := (htLayerMaxSteps l - 51) + htLoopMaxSteps rem' (l + 1))
            (by have := htLayerMaxSteps_ge l; omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨fun a ha => (hmem_8_9e a ha).trans (hmem_s_s8 a ha), hs9e_2,
            by have := htLayerMaxSteps_ge l; simp; omega, by have := htLayerMaxCycles_ge l; simp; omega, hpc9e⟩
        -- the spliced auth node `auth0` is in range
        have hspl : spliceNode nd (htCarryP l) pay = some (BitVec.ofNat 129 (nd.toNat * htCarryP l + pay)) := by
          unfold spliceNode; dsimp only; rw [if_pos hfit]
        simp only [hspl]
        set auth0 : Node := BitVec.ofNat 129 (nd.toNat * htCarryP l + pay) with hauth0d
        have h9d_10 : s9d.getReg .x10 = 1#64 := by rw [hx10M, if_pos hfit]
        have hpc9e : s9e.pc = TP 317 := by
          simp only [hs9ed, SymState.toState_pc, vrSymHtMaChk.res, E.eval, CmpOp.eval, h9d_10,
            show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          decide
        have hnarr0 : NarrAt s9e (141 + htAuthBase l) auth0 := narrAt_of_memEq hmem9e (hnarrM hfit)
        have hmem_c_e : MemEqOutside [(0x3000 + 32 * (141 + htAuthBase l), 0x3000 + 32 * (141 + htAuthBase l) + 24),
            (sp.toNat - 32, sp.toNat)] s9c s9e := fun a ha => (hmem9e a).trans (hmemM a ha)
        have hinv9e : HtInvL p (l + 1) s9e := by
          refine ⟨fun i hi hne => narrAt_of_memEq hmem9e (hothM i _ hi (hne l (by omega))
              (hinv9c.1 i hi (fun l' hl' => hne l' (by omega)))), ?_, ?_, ?_⟩
          · exact htParams_of_memEqOutside hinv9c.2.1 hmem_c_e (fun rng hrng => (hmcOk rng hrng).2.1)
          · exact ctrsHt_of_memEqOutside hinv9c.2.2.1 hmem_c_e (fun rng hrng => (hmcOk rng hrng).1)
          · exact hinv9c.2.2.2.of_memEqOutside hmem_c_e (fun rng hrng => (hmcOk rng hrng).2.2)
        have hm9e' : ∀ a, a.toNat < 0x3000 → s9e.getMem a = s9.getMem a := fun a ha => by
          rw [hmem9e, hmemM a (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> simp only <;> omega), hm9c]
        set authN : List Node := auth0 :: (htAuthOf p l).tail with hauthNd
        have hauthLen : authN.length = htHeight l := by
          rw [hauthNd, List.length_cons, List.length_tail, length_htAuthOf]; omega
        -- [317..320] s1 = gp, s8 = L, s9 = w - 1
        have hs9e_26 : s9e.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
          rw [hregs_9_9e .x26 (by decide), hs9_26]
        have hs9e_3 : s9e.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs_9_9e .x3 (by decide), hs9_3]
        have hpar9e := hinv9e.2.1 l hl4
        simp only at hpar9e
        obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hpar9e
        have hoblB : vrSymHtPreB.res.obligs s9e := vrOblPreB l hl4 s9e hs9e_26
        have hstPB : Steps verifyImage s9e 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9e hpc9e hoblB
        set s10 := vrSymHtPreB.res.st.toState s9e (vrSymHtPreB.res.pc.eval s9e + (TP 317 - 0x1000#64)) with hs10d
        have hpc10 : s10.pc = TP 321 := by
          simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
        have hregs10 : RegsPreserved [.x9, .x24, .x25] s9e s10 := SymState.regsPreserved vrPresHtPreB s9e _
        have hmem10 : ∀ a, s10.getMem a = s9e.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9e _
        have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9e_3]
        have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9e_26]
          exact hpL
        have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
          simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9e_26]
          rw [hpW]
          have h := bv_ofNat_add_neg1 (n := htW l - 1) hWlt
          rwa [Nat.sub_add_cancel hw1] at h
        -- [311] call ht_ver_tree
        have hstJ2 := vrCallVt s10 hpc10
        set s11 := (s10.setReg .x1 (TP 322)).setPC AutoLayout.VR_PC_ht_ver_tree with hs11d
        have hm11 : ∀ a, s11.getMem a = s9e.getMem a := fun a => by
          rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
        have hinv11 : HtInvL p (l + 1) s11 := hinv9e.of_memEq hm11
        have hregs_u11 : RegsPreserved (.x1 :: .x5 :: .x9 :: .x24 :: .x25 :: decodeWotsClob) u s11 := by
          have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
            (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs_9_9e.mono (by decide))
          refine RegsPreserved.trans_same ?_ (hregs9.mono (by decide))
          exact hregs_u8.mono (by decide)
        have hr11 : ∀ r, r ∉ (Reg.x1 :: .x5 :: .x9 :: .x24 :: .x25 :: decodeWotsClob) →
            s11.getReg r = s4.getReg r :=
          fun r hr => by rw [hregs_u11 r hr, hregsU]
        have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
          rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
        have hs11_ra : s11.getReg .x1 = TP 322 := by
          rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        have hvalidW : wotsValid l vHt := (decodeHWotsCarry_valid hdw).1
        have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
        have hdig11 : ∀ ci < htL l,
            (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
          have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
              s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
            have hm9' : ∀ a, (a.toNat < 0x1380 ∨ 0x1388 ≤ a.toNat) → s9.getMem a = s8.getMem a :=
              fun a ha => hmem9 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)
            have hA : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat < 0x1380 := by
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
              have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
              rw [bv_ofNat_toNat_small (by omega)] at h1
              omega
            unfold MachineState.getByte
            rw [hm11, hm9e' _ (by omega), hm9' _ (Or.inl hA), hmem8]
          rw [hgb, h7dig ci hci]
          simp [wotsNat, htVf, show ci < 24 by omega]
        have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
          (13 + htOthBase l) (141 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
          (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) authN
          hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
          hauthLen hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
          s11 rfl
          (by rw [hr11 .x8 (by decide), hs4_8])
          (by rw [hs11_r .x9 (by decide), hs10_9])
          (by rw [hr11 .x18 (by decide), hs4_18])
          (by rw [hr11 .x19 (by decide), hs4_19])
          (by rw [hr11 .x20 (by decide), hs4_20])
          (by rw [hr11 .x21 (by decide), hs4_21])
          (by rw [hs11_r .x24 (by decide), hs10_24])
          (by rw [hs11_r .x25 (by decide), hs10_25])
          (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_al)
          (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_lo)
          (by rw [hr11 .x2 (by decide), hs4_2]; exact hsp_mb)
          (by rw [hm11, hm9e' _ (by decide)]; exact hs9_ctr)
          hdig11
          (fun i hi => by
            rw [narr_reconstruct_getElem p hl4 vHt i hi]
            have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
            refine hinv11.1 _ (chainIdxNat_lt hl4 (by omega) hob) (fun l' hl' => ?_)
            have hcb := htChainBound l hl4
            have h3 : 3 ≤ htAuthBase l' := by
              have : l' < 4 := by omega
              interval_cases l' <;> decide
            unfold chainIdxNat; split_ifs <;> omega)
          (fun i hi => by
            cases i with
            | zero => simpa [hauthNd] using narrAt_of_memEq hm11 hnarr0
            | succ j =>
              have hL := length_htAuthOf p l
              have hj : j + 1 < (htAuthOf p l).length := by
                simp only [hauthNd, List.length_cons, List.length_tail] at hi; omega
              simp only [hauthNd, List.getElem_cons_succ, List.getElem_tail]
              rw [narr_htAuth_getElem p hl4 (j + 1) hj]
              refine hinv11.1 _ (by omega) (fun l' hl' => ?_)
              rcases Nat.lt_succ_iff_lt_or_eq.mp hl' with h | h
              · have := htAuthBase_mono h hl4; omega
              · subst h; omega)
        dsimp only at hvt
        rw [hsumV] at hvt
        have hPrep : Steps verifyImage u (1 + 1 + nDw + 1 + (2 + 2 + 1 + kM + 1) + 4 + 1)
            (1 + 1 + cDw + 1 + (2 + 2 + 1 + cM + 1) + 4 + 1) s11 :=
          Steps.of_eq (((hDwAll.trans hMaAll).trans hstPB).trans hstJ2) (by omega) (by omega)
        have hVtRun := SimRun.steps_then hPrep hvt
        have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
          intro a ha; rw [hm11, hmem_8_9e a ha, hmem_s_s8 a ha]
        let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
          c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 326) ∧ HoutAt t topRoot
        refine SimRun.of_eq' (i₂ := verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
            (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) authN >>=
          fun top => if htMerged l then
              verifyHtLoop p rem' (remPos / 2 ^ htHeight l)
                (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                  (authN.getD (htHeight l - 1) 0))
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
            have hpc12' : s12.pc = TP 322 := by rw [hpc12, hs11_ra]; decide
            have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs4_2]
            rw [hs11_2] at hmem12
            have hinv12 : HtInvL p (l + 1) s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo) (dl_vt hsp_hi)
            -- [312..315] tp = s2, gp++, blt gp, 4
            have hstPost : Steps verifyImage s12 4 4 _ :=
              symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
            set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 322 - 0x1000#64))
              with hs13d
            have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
            have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
            have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
              rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs4_3]
            have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs4_18]
            have hs12_2 : s12.getReg .x2 = sp := by
              rw [hregs12 .x2 (by decide), hr11 .x2 (by decide), hs4_2]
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
              have hpc13 : s13.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 326) := by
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
              have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) _ s13 (by omega) (by omega)
                htree_lt hpc13 hs13_2 hs13_3 hs13_4 hC13 (hinv12.of_memEq hmem13)
              refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 4 + htLoopMaxSteps (rem'' + 1) (l + 1))
                le_rfl ?_
              rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
              refine ⟨fun a ha => by rw [hmemT a ha, hmem_s_s13 a ha], hspT,
                by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := (htLayerMaxSteps l - 51) + htLoopMaxSteps rem' (l + 1))
          (by unfold htLayerMaxSteps; omega) ?_
        rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
          ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
        refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
        · simp only [ExecCost.add] at *; unfold htLayerMaxSteps; omega
        · simp only [ExecCost.add] at *; unfold htLayerMaxCycles; omega)).conseq
      (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; have := htLayerMaxSteps_ge l; omega
    · simp only [ExecCost.add, htLoopMaxCycles, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *
      have := htLayerMaxCycles_ge l; omega

/-- Exact values of the HT-loop bounds for the full `d = 4` loop. -/
theorem htLoopMax_four : htLoopMaxSteps 4 0 = 86569 ∧ htLoopMaxCycles 4 0 = 340585 := by decide

/-- **HT phase entry** (`_start` word `250` = `vu_done`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p D_LAYERS pos cur` (`cur` = the merged forest root's children at `CHILD`). -/
theorem verHt_spec (p : ParsedSig) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ DATA_LO)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (hauth : ∀ l (hl : l < D_LAYERS), (p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 256))
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) (hdp : WotsDpTableAt s) :
    SimRun verifyImage s (verifyHtLoop p D_LAYERS pos cur) (1 + htLoopMaxSteps 4 0)
      (fun t res cost =>
        MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
        cost.steps ≤ 1 + htLoopMaxSteps 4 0 ∧ cost.cycles ≤ 1 + htLoopMaxCycles 4 0 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 326) ∧ HoutAt t topRoot) := by
  have hsubInit : CodeAt verifyImage (TP 256) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 256 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s + (TP 256 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = AutoLayout.VR_PC_ver_ht_loop := by
    simp only [hs1d, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 0 := by simp [hs1d, vrSymHtInit.res, RegFile.get, E.eval]
  have hloop := verHtLoop_spec p sp hsp_al hsp_lo hsp_hi hctrs hauth 4 0 pos cur s1 (by omega) (by decide) hpos
    hpc1 (by rw [hregs1 .x2 (by decide), hsp]) hs1_3 (by rw [hregs1 .x4 (by decide), hs4])
    (ChildAt.of_memEq hmem1 hC) ((HtInvL.ofHtInv hinv hdp).of_memEq hmem1)
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
  exact ⟨fun a ha => by rw [hmemT a ha, hmem1], hspT, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, hmatch⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
