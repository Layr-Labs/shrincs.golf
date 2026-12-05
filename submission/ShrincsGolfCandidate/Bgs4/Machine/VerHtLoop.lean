import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.TableFacts
import ShrincsGolfCandidate.Bgs4.Machine.VerSigCodec

/-!
# Verification hypertree loop

`verHtResolve_spec` simulates each `H_wots` query in a wire counter’s residue
class. The retry code updates only the current counter. The invariant keeps
later counters at their transmitted residues. Once a candidate succeeds,
`verHtLoop_spec` reconstructs the carried authentication node, checks the
WOTS chains and climbs the Merkle path. Merged layers write the ordered
children for the following layer, while the top layer passes its root to the
public-key check.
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
open ShrincsGolfCandidate.Bgs4.Machine.VerSigCodec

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

private def vrBlkHtInit  : List (BitVec 32) := (verifyTopCode.drop 205).take 1
private def vrBlkHtAddr  : List (BitVec 32) := (verifyTopCode.drop 206).take 11
private def vrBlkHtHdrA  : List (BitVec 32) := (verifyTopCode.drop 217).take 18
private def vrBlkHtCtr   : List (BitVec 32) := (verifyTopCode.drop 235).take 3
private def vrBlkHtHdrB  : List (BitVec 32) := (verifyTopCode.drop 238).take 12
private def vrBlkHtDw    : List (BitVec 32) := (verifyTopCode.drop 251).take 1
private def vrBlkHtChk   : List (BitVec 32) := (verifyTopCode.drop 253).take 1
private def vrBlkHtPreA  : List (BitVec 32) := (verifyTopCode.drop 254).take 2
private def vrBlkHtCarryA : List (BitVec 32) := (verifyTopCode.drop 256).take 2
private def vrBlkHtCarryB : List (BitVec 32) := (verifyTopCode.drop 259).take 9
private def vrBlkHtCarryC : List (BitVec 32) := (verifyTopCode.drop 268).take 4
private def vrBlkHtPreB   : List (BitVec 32) := (verifyTopCode.drop 273).take 4
private def vrBlkHtPost   : List (BitVec 32) := (verifyTopCode.drop 278).take 4

shrincs_block vrSymHtInit   := symRun {} vrBlkHtInit   0x1000#64 4
shrincs_block vrSymHtAddr   := symRun {} vrBlkHtAddr   0x1000#64 16
shrincs_block vrSymHtHdrA   := symRun {} vrBlkHtHdrA   0x1000#64 24
shrincs_block vrSymHtCtr    := symRun {} vrBlkHtCtr    0x1000#64 8
shrincs_block vrSymHtHdrB   := symRun {} vrBlkHtHdrB   0x1000#64 16
shrincs_block vrSymHtDw     := symRun {} vrBlkHtDw     0x1000#64 4
shrincs_block vrSymHtChk    := symRun {} vrBlkHtChk    0x1000#64 4
shrincs_block vrSymHtPreA   := symRun {} vrBlkHtPreA   0x1000#64 4
shrincs_block vrSymHtCarryA := symRun {} vrBlkHtCarryA 0x1000#64 4
shrincs_block vrSymHtCarryB := symRun {} vrBlkHtCarryB 0x1000#64 16
shrincs_block vrSymHtCarryC := symRun {} vrBlkHtCarryC 0x1000#64 8
shrincs_block vrSymHtPreB   := symRun {} vrBlkHtPreB   0x1000#64 8
shrincs_block vrSymHtPost   := symRun {} vrBlkHtPost   0x1000#64 8

private theorem vrIndepHtInit   : allPcIndep vrBlkHtInit   = true := rfl
private theorem vrIndepHtAddr   : allPcIndep vrBlkHtAddr   = true := rfl
private theorem vrIndepHtHdrA   : allPcIndep vrBlkHtHdrA   = true := rfl
private theorem vrIndepHtCtr    : allPcIndep vrBlkHtCtr    = true := rfl
private theorem vrIndepHtHdrB   : allPcIndep vrBlkHtHdrB   = true := rfl
private theorem vrIndepHtDw     : allPcIndep vrBlkHtDw     = true := rfl
private theorem vrIndepHtChk    : allPcIndep vrBlkHtChk    = true := rfl
private theorem vrIndepHtPreA   : allPcIndep vrBlkHtPreA   = true := rfl
private theorem vrIndepHtCarryA : allPcIndep vrBlkHtCarryA = true := rfl
private theorem vrIndepHtCarryB : allPcIndep vrBlkHtCarryB = true := rfl
private theorem vrIndepHtCarryC : allPcIndep vrBlkHtCarryC = true := rfl
private theorem vrIndepHtPreB   : allPcIndep vrBlkHtPreB   = true := rfl
private theorem vrIndepHtPost   : allPcIndep vrBlkHtPost   = true := rfl

private theorem vrPresHtInit   : regFilePreserved [.x3] vrSymHtInit.res.st.regs = true := rfl
private theorem vrPresHtAddr   : regFilePreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26]
    vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtHdrA   : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdrA.res.st.regs = true := rfl
private theorem vrPresHtCtr    : regFilePreserved [.x5, .x7] vrSymHtCtr.res.st.regs = true := rfl
private theorem vrPresHtHdrB   : regFilePreserved [.x5, .x10, .x11, .x12, .x28] vrSymHtHdrB.res.st.regs = true := rfl
private theorem vrPresHtDw     : regFilePreserved [.x10] vrSymHtDw.res.st.regs = true := rfl
private theorem vrPresHtChk    : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
private theorem vrPresHtPreA   : regFilePreserved [.x5] vrSymHtPreA.res.st.regs = true := rfl
private theorem vrPresHtCarryA : regFilePreserved [.x10, .x30] vrSymHtCarryA.res.st.regs = true := rfl
private theorem vrPresHtCarryB : regFilePreserved [.x5, .x7, .x28, .x29] vrSymHtCarryB.res.st.regs = true := rfl
private theorem vrPresHtCarryC : regFilePreserved [.x10, .x15, .x16, .x28] vrSymHtCarryC.res.st.regs = true := rfl
private theorem vrPresHtPreB   : regFilePreserved [.x9, .x24, .x25] vrSymHtPreB.res.st.regs = true := rfl
private theorem vrPresHtPost   : regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

private theorem vrMemNilHtInit   : vrSymHtInit.res.st.mem   = [] := rfl
private theorem vrMemNilHtAddr   : vrSymHtAddr.res.st.mem   = [] := rfl
private theorem vrMemNilHtCtr    : vrSymHtCtr.res.st.mem    = [] := rfl
private theorem vrMemNilHtDw     : vrSymHtDw.res.st.mem     = [] := rfl
private theorem vrMemNilHtChk    : vrSymHtChk.res.st.mem    = [] := rfl
private theorem vrMemNilHtCarryA : vrSymHtCarryA.res.st.mem = [] := rfl
private theorem vrMemNilHtCarryB : vrSymHtCarryB.res.st.mem = [] := rfl
private theorem vrMemNilHtCarryC : vrSymHtCarryC.res.st.mem = [] := rfl
private theorem vrMemNilHtPreB   : vrSymHtPreB.res.st.mem   = [] := rfl
private theorem vrMemNilHtPost   : vrSymHtPost.res.st.mem   = [] := rfl

private def vrBlkHtRetryA : List (BitVec 32) := (AutoLayout.verifyRetryCode.drop 0).take 10
private def vrBlkHtRetryS : List (BitVec 32) := (AutoLayout.verifyRetryCode.drop 10).take 2
private def vrBlkHtRetryF : List (BitVec 32) := (AutoLayout.verifyRetryCode.drop 12).take 1
shrincs_block vrSymHtRetryA := symRun {} vrBlkHtRetryA 0x1000#64 14
shrincs_block vrSymHtRetryS := symRun {} vrBlkHtRetryS 0x1000#64 6
shrincs_block vrSymHtRetryF := symRun {} vrBlkHtRetryF 0x1000#64 4
private theorem vrIndepHtRetryA : allPcIndep vrBlkHtRetryA = true := rfl
private theorem vrIndepHtRetryS : allPcIndep vrBlkHtRetryS = true := rfl
private theorem vrIndepHtRetryF : allPcIndep vrBlkHtRetryF = true := rfl
private theorem vrPresHtRetryA : regFilePreserved [.x5, .x6, .x7] vrSymHtRetryA.res.st.regs = true := rfl
private theorem vrPresHtRetryS : regFilePreserved [] vrSymHtRetryS.res.st.regs = true := rfl
private theorem vrPresHtRetryF : regFilePreserved [] vrSymHtRetryF.res.st.regs = true := rfl
private theorem vrMemNilHtRetryA : vrSymHtRetryA.res.st.mem = [] := rfl
private theorem vrMemNilHtRetryF : vrSymHtRetryF.res.st.mem = [] := rfl

private theorem vrCallDw : ∀ s : MachineState, s.pc = TP 252 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 253)).setPC AutoLayout.VR_PC_decode_wots) :=
  Steps.of_jal_ra_code codeAt_verifyTop 252 0x3bc000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallRsn : ∀ s : MachineState, s.pc = TP 258 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 259)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 258 0x5fc000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallWsn : ∀ s : MachineState, s.pc = TP 272 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 273)).setPC AutoLayout.VR_PC_write_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 272 0x5a8000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallVt : ∀ s : MachineState, s.pc = TP 277 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 278)).setPC AutoLayout.VR_PC_ht_ver_tree) :=
  Steps.of_jal_ra_code codeAt_verifyTop 277 0x5cc000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### Hypertree-phase memory invariant -/

/-- `unpack_sig`'s HT counters at `CTRS[l + 1] = ADDR_CTRS + 8 (l + 1)`. -/
def CtrsHtAt (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (p.ctrsHt l)

/-- HT counters from layer `l` onward still hold `p.ctrsHt`. -/
def CtrsHtFrom (l : Nat) (p : ParsedSig) (s : MachineState) : Prop :=
  ∀ k : Fin D_LAYERS, l ≤ k.val → s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (k.val + 1))) = BitVec.ofNat 64 (p.ctrsHt k)

/-- Verify-side `NARR` invariant at layer `l`: every slot other than already-spliced `AB_{l'}` (`l' < l`)
    still matches `NarrAtVer s i (narrNodeOf p i)`. At `l = 0` this is `NarrSigAtVer s p`. -/
def NarrSigFrom (l : Nat) (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ i < N_NARR, (∀ l' < l, i ≠ 141 + htAuthBase l') → NarrAtVer s i (narrNodeOf p i)

/-- Memory invariant of the hypertree phase from layer `l` onward. -/
def HtInvFrom (l : Nat) (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigFrom l s p ∧ HtParamsTableAt s ∧ CtrsHtFrom l p s

/-- Initial HT-phase invariant (at `l = 0`, matching `unpack_sig`'s `NarrSigAtVer`). -/
def HtInv (p : ParsedSig) (s : MachineState) : Prop :=
  NarrSigAtVer s p ∧ HtParamsTableAt s ∧ CtrsHtAt p s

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
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hpl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7,
    (hw 64 (by decide)).trans h8, (hw 72 (by decide)).trans h9, (hw 80 (by decide)).trans h10,
    (hw 88 (by decide)).trans h11, (hw 96 (by decide)).trans h12,
    (hw 104 (by decide)).trans h13, (hw 112 (by decide)).trans h14, (hw 120 (by decide)).trans h15⟩

theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (hctr : CtrsHtAt p s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) : CtrsHtAt p t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

theorem NarrAtVer.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {i : Nat} {w : Node}
    (hi : i < N_NARR) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) (h : NarrAtVer s i w) : NarrAtVer t i w := by
  have hget : ∀ k, k < 32 → t.getMem (narrW i k) = s.getMem (narrW i k) := fun k hk =>
    hm (narrW i k) (fun rng hrng => by
      have := hs rng hrng
      rw [narrW_toNat hi hk]; unfold N_NARR at hi; omega)
  unfold NarrAtVer at h ⊢
  cases hc : narrCarryLayer i <;> simp only [hc] at h ⊢
  · exact NarrAt.of_memEqOutside hi hm hs h
  · exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

theorem NarrSigFrom.of_memEqOutside {ranges : List (Nat × Nat)} {l : Nat} {s t : MachineState} {p : ParsedSig}
    (h : NarrSigFrom l s p) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46a0 ≤ rng.1) : NarrSigFrom l t p :=
  fun i hi hne => NarrAtVer.of_memEqOutside hi hm hs (h i hi hne)

theorem ctrsHtFrom_of_memEqOutside {ranges : List (Nat × Nat)} {l : Nat} {s t : MachineState} {p : ParsedSig}
    (hctr : CtrsHtFrom l p s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1358 ∨ 0x1378 ≤ rng.1) : CtrsHtFrom l p t := by
  intro k hk
  have hk4 : k.val < 4 := k.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (k.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr k hk

theorem HtInvFrom.of_memEqOutside {ranges : List (Nat × Nat)} {l : Nat} {p : ParsedSig} {s t : MachineState}
    (h : HtInvFrom l p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInvFrom l p t :=
  ⟨NarrSigFrom.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).2.2),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHtFrom_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).1)⟩

theorem HtInvFrom.of_memEq {l : Nat} {p : ParsedSig} {s t : MachineState}
    (h : HtInvFrom l p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInvFrom l p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) : HtInv p t :=
  ⟨fun i hi => NarrAtVer.of_memEqOutside hi hm (fun rng hrng => (hs rng hrng).2.2) (h.1 i hi),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.1),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).1)⟩

theorem HtInv.of_memEq {p : ParsedSig} {s t : MachineState}
    (h : HtInv p s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv p t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

theorem HtInv.toFrom0 {p : ParsedSig} {s : MachineState} (h : HtInv p s) : HtInvFrom 0 p s :=
  ⟨fun i hi _ => h.1 i hi, h.2.1, fun k _ => h.2.2 k⟩

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
private theorem htSafe_dw : HtSafe decodeWotsMem := by unfold HtSafe decodeWotsMem; decide
private theorem htSafe_preA : HtSafe [(0x1380, 0x1388)] := by unfold HtSafe; decide
private theorem htSafe_vt {sp : Word} (hsp : 0x6000 ≤ sp.toNat) : HtSafe (htVerTreeMem sp) := by
  intro rng hrng
  simp only [htVerTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### Per-layer pre-hash (`ver_ht_loop` → `ecall`, `44` steps) -/

private theorem htPre_spec (l remPos ctrL : Nat) (cur : Node × Node) (s : MachineState)
    (hl : l < 4) (hrem : remPos < 2 ^ 37) (hctrB : ctrL < 2 ^ 24)
    (hpc : s.pc = TP 206)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hC : ChildAt s cur) (hpar0 : HtParamsTableAt s)
    (hctrAt : s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) = BitVec.ofNat 64 ctrL) :
    ∃ s4 : MachineState, Steps verifyImage s 44 44 s4 ∧
      s4.pc = TP 250 ∧
      hashInput s4 = wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) ctrL
        cur.1 cur.2 ∧
      hashArgumentsValid s4 = true ∧ s4.getReg .x5 = 0#64 ∧ s4.getReg .x12 = ADDR_HOUT ∧
      s4.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      s4.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      s4.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      s4.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      s4.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      s4.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x26, .x28] s s4 ∧
      MemEqOutside [(0x1000, 0x1040)] s s4 := by
  have hsubAddr : CodeAt verifyImage (TP 206) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 206 11 (by rw [verifyTopCode_len]; decide)
  have hsubHdrA : CodeAt verifyImage (TP 217) vrBlkHtHdrA :=
    CodeAt.sub codeAt_verifyTop 217 18 (by rw [verifyTopCode_len]; decide)
  have hsubCtr : CodeAt verifyImage (TP 235) vrBlkHtCtr :=
    CodeAt.sub codeAt_verifyTop 235 3 (by rw [verifyTopCode_len]; decide)
  have hsubHdrB : CodeAt verifyImage (TP 238) vrBlkHtHdrB :=
    CodeAt.sub codeAt_verifyTop 238 12 (by rw [verifyTopCode_len]; decide)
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
  have hBase : BitVec.ofNat 64 l <<< 7 + 12288#64 = 0x3000#64 + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have hcaddr : BitVec.ofNat 64 l <<< 3 + 0x1000#64 + 856#64 =
      BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hcaddr' : 0x1000#64 + (BitVec.ofNat 64 l <<< 3) + 856#64 =
      BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  -- 1. HtAddr [251..262]
  have hoblA : vrSymHtAddr.res.obligs s := by
    simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hsh7]
    interval_cases l <;> decide
  have hst1 : Steps verifyImage s 11 11 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc hoblA
  set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (TP 206 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 217 := by
    simp only [hs1d, SymState.toState_pc, vrSymHtAddr.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x8, .x18, .x19, .x20, .x21, .x26] s s1 :=
    SymState.regsPreserved vrPresHtAddr s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtAddr s _
  have hs1_26 : s1.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      hBase]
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
  have hst2 : Steps verifyImage s1 18 18 _ := symRun_reloc vrSymHtHdrA vrIndepHtHdrA hsubHdrA s1 hpc1 trivial
  set s2 := vrSymHtHdrA.res.st.toState s1 (vrSymHtHdrA.res.pc.eval s1 + (TP 217 - 0x1000#64)) with hs2d
  have hpc2 : s2.pc = TP 235 := by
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
    simp only [Result.obligs, vrSymHtCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_3, hsh3, hs2_6]
    interval_cases l <;> decide
  have hst3 : Steps verifyImage s2 3 3 _ := symRun_reloc vrSymHtCtr vrIndepHtCtr hsubCtr s2 hpc2 hoblC
  set s3 := vrSymHtCtr.res.st.toState s2 (vrSymHtCtr.res.pc.eval s2 + (TP 235 - 0x1000#64)) with hs3d
  have hpc3 : s3.pc = TP 238 := by
    simp only [hs3d, SymState.toState_pc, vrSymHtCtr.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x5, .x7] s2 s3 := SymState.regsPreserved vrPresHtCtr s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilHtCtr s2 _
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 ctrL := by
    have hs2_3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs3]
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
      hs2_6, hcaddr, hcaddr', hm2c, hctrAt]
  -- 4. HtHdrB [288..300]: w0 → HBUF[0], a0 = HBUF, a1 = 64, a2 = HOUT
  have hs3_6 : s3.getReg .x6 = 0x1000#64 := by rw [hregs3 .x6 (by decide), hs2_6]
  have hoblB : vrSymHtHdrB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtHdrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6]
    decide
  have hst4 : Steps verifyImage s3 12 12 _ := symRun_reloc vrSymHtHdrB vrIndepHtHdrB hsubHdrB s3 hpc3 hoblB
  set s4 := vrSymHtHdrB.res.st.toState s3 (vrSymHtHdrB.res.pc.eval s3 + (TP 238 - 0x1000#64)) with hs4d
  have hpc4 : s4.pc = TP 250 := by
    simp only [hs4d, SymState.toState_pc, vrSymHtHdrB.res, E.eval]; decide
  have hregs4 : RegsPreserved [.x5, .x10, .x11, .x12, .x28] s3 s4 := SymState.regsPreserved vrPresHtHdrB s3 _
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval, BinOp.eval, hs3_6, ADDR_HBUF, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_HOUT := by simp [hs4d, vrSymHtHdrB.res, RegFile.get, E.eval, BinOp.eval, hs3_6, ADDR_HBUF, ADDR_HOUT]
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

/-! ### `ver_ht_loop` (`verifyHtLoop`) -/

/-- Memory written by the HT loop: `HBUF`, `HOUT`, `DIGITS`, `CTRS[6]`, `EBUF`, `CHILD` and `ht_ver_tree`'s
    frame. -/
def verHtMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1378), (0x1380, 0x1388), (0x2800, 0x2980),
    (0x2a40, 0x2a78), (0x3000, 0x46a0), (sp.toNat - 32, sp.toNat)]

def RES_ITER_STEPS : Nat := 377
def RES_ITER_CYCLES : Nat := 690

/-- Per-layer step bound: `7 * 377 = 2639` (`resolveHWots`) + `42` (carry splice & glue) +
    `ht_ver_tree` at `sumV = htV l`. -/
def htLayerMaxSteps (l : Nat) : Nat := HT_CANDS * RES_ITER_STEPS + 42 + htVerTreeMaxSteps (htL l) (htHeight l) (htV l)

/-- Per-layer cycle bound: `7 * 690 = 4830` (`resolveHWots`) + `45` (carry splice & glue) +
    `ht_ver_tree`. -/
def htLayerMaxCycles (l : Nat) : Nat := HT_CANDS * RES_ITER_CYCLES + 45 + htVerTreeMaxCycles (htL l) (htHeight l) (htV l)

def htLoopMaxSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxSteps l + htLoopMaxSteps rem (l + 1)

def htLoopMaxCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => htLayerMaxCycles l + htLoopMaxCycles rem (l + 1)


private theorem htLayerMaxSteps_ge (l : Nat) : HT_CANDS * RES_ITER_STEPS + 42 ≤ htLayerMaxSteps l := by
  unfold htLayerMaxSteps; omega
private theorem htLayerMaxCycles_ge (l : Nat) : HT_CANDS * RES_ITER_CYCLES + 45 ≤ htLayerMaxCycles l := by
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
  · exact ⟨(sp.toNat - 32, sp.toNat), by simp [verHtMem], le_rfl, le_rfl⟩

private theorem htParamsBounds (l : Nat) (hl : l < 4) :
    13 + htOthBase l + htL l ≤ N_NARR ∧ 141 + htAuthBase l + htHeight l ≤ N_NARR ∧
    1 ≤ htHeight l ∧ htHeight l < 32 ∧ 1 ≤ htW l := by
  interval_cases l <;> decide

private theorem SimRun.of_eq' {image : Image} {s : MachineState} {α : Type}
    {i₁ i₂ : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : i₁ = i₂) (hr : SimRun image s i₂ m P) : SimRun image s i₁ m P := h ▸ hr


/-- Register arithmetic for carry splice (`auth0Reconstruct`):
    given `InCarried l w` and `carry < htCarryT l`, the reconstructed `q = carry + htCarryT l * sq` satisfies
    `q < htCarryMaxQ l` iff `auth0Reconstruct l w carry = some auth0`, and then `auth0` has register words
    `(w % 2^64, ((w % 2^rb) / 2^64) ||| (q <<< (rb - 64)), 0)`. -/
private theorem carrySplice_arith (l : Nat) (hl : l < 4) (w : Node) (carry : Nat)
    (hw : InCarried l w) (hc : carry < htCarryT l) :
    let rb := htCarryRawBits l
    let lo0 := w.toNat % 2 ^ 64
    let lo1 := (w.toNat % 2 ^ rb) / 2 ^ 64
    let sq := w.toNat / 2 ^ rb
    let q := carry + htCarryT l * sq
    (67#64 : Word) <<< (57 - (rb - 64)) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    q < 2 ^ 64 ∧
    (q < htCarryMaxQ l →
      ∃ auth0 : Node, auth0Reconstruct l w carry = some auth0 ∧
        nodeLo0 auth0 = BitVec.ofNat 64 lo0 ∧
        nodeLo1 auth0 = BitVec.ofNat 64 lo1 ||| (BitVec.ofNat 64 q <<< (rb - 64)) ∧
        BitVec.ofNat 64 (nodeHiBit auth0) = 0#64) ∧
    (¬ q < htCarryMaxQ l → auth0Reconstruct l w carry = none) := by
  dsimp only
  have hsq : w.toNat / 2 ^ htCarryRawBits l < htCarrySqRadix l := hi_lt_of_inCarried hw
  have hmax : (67#64 : Word) <<< (57 - (htCarryRawBits l - 64)) = BitVec.ofNat 64 (htCarryMaxQ l) := by
    interval_cases l <;> decide
  have hq_lt64 : carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l) < 2 ^ 64 := by
    have h1 : htCarryT l ≤ 8530 := by interval_cases l <;> decide
    have h2 : htCarrySqRadix l ≤ 65 := by interval_cases l <;> decide
    have h3 : carry < 8530 := lt_of_lt_of_le hc h1
    have h4 : w.toNat / 2 ^ htCarryRawBits l < 65 := lt_of_lt_of_le hsq h2
    have : htCarryT l * (w.toNat / 2 ^ htCarryRawBits l) ≤ 8530 * 65 := Nat.mul_le_mul h1 (Nat.le_of_lt h4)
    omega
  refine ⟨hmax, hq_lt64, ?_, ?_⟩
  · intro hq
    refine ⟨BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
        (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l), ?_, ?_, ?_, ?_⟩
    · unfold auth0Reconstruct; dsimp only; rw [if_pos hq]
    · have hrb : htCarryRawBits l = 109 ∨ htCarryRawBits l = 108 := by interval_cases l <;> decide
      have hmq : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := htCarryMaxQ_mul l
      have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ (by positivity)
      have hval_lt : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
        rw [← hmq]
        have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
            2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
        omega
      have hlt128 : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 128 :=
        lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
      apply BitVec.eq_of_toNat_eq
      rw [nodeLo0_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt128 (by norm_num)),
        BitVec.toNat_ofNat]
      rcases hrb with hrb | hrb <;> rw [hrb] <;> omega
    · have hrb : htCarryRawBits l = 109 ∨ htCarryRawBits l = 108 := by interval_cases l <;> decide
      have hmq : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := htCarryMaxQ_mul l
      have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ (by positivity)
      have hval_lt : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
        rw [← hmq]
        have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
            2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
        omega
      have hlt128 : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 128 :=
        lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
      apply BitVec.eq_of_toNat_eq
      rw [nodeLo1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt128 (by norm_num))]
      rcases hrb with hrb | hrb
      · rw [hrb] at hq hq_lt64 hmq hlo_lt hval_lt hlt128 ⊢
        have hq_lt19 : carry + htCarryT l * (w.toNat / 2 ^ 109) < 2 ^ 19 := by
          have : htCarryMaxQ l ≤ 2 ^ 19 := by
            interval_cases l <;> first | decide | (simp [htCarryRawBits] at hrb)
          omega
        rw [show 109 - 64 = 45 by decide]
        have hlo1_lt : (BitVec.ofNat 64 (w.toNat % 2 ^ 109 / 2 ^ 64)).toNat < 2 ^ 45 := by
          rw [BitVec.toNat_ofNat]; omega
        rw [bv_or_shl_toNat _ _ 45 (by decide) hlo1_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hq_lt64]
        omega
      · rw [hrb] at hq hq_lt64 hmq hlo_lt hval_lt hlt128 ⊢
        have hq_lt20 : carry + htCarryT l * (w.toNat / 2 ^ 108) < 2 ^ 20 := by
          have : htCarryMaxQ l ≤ 2 ^ 20 := by interval_cases l <;> decide
          omega
        rw [show 108 - 64 = 44 by decide]
        have hlo1_lt : (BitVec.ofNat 64 (w.toNat % 2 ^ 108 / 2 ^ 64)).toNat < 2 ^ 44 := by
          rw [BitVec.toNat_ofNat]; omega
        rw [bv_or_shl_toNat _ _ 44 (by decide) hlo1_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hq_lt64]
        omega
    · have hmq : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := htCarryMaxQ_mul l
      have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ (by positivity)
      have hval_lt : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
        rw [← hmq]
        have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
            2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
        omega
      have hlt128 : w.toNat % 2 ^ htCarryRawBits l +
          (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 128 :=
        lt_trans hval_lt (by unfold MERKLE_RADIX; norm_num)
      rw [nodeHiBit_eq_div, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt128 (by norm_num)),
        Nat.div_eq_of_lt hlt128]
  · intro hnq; unfold auth0Reconstruct; dsimp only; rw [if_neg hnq]

private theorem htAuthOf_head (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (htAuthOf p l).getD 0 0 = p.merkle ⟨htAuthBase l, by interval_cases l <;> decide⟩ := by
  have hpos : 0 < (htAuthOf p l).length := by rw [length_htAuthOf p l]; interval_cases l <;> decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  have h := narr_htAuth_getElem p hl 0 hpos
  rw [Nat.add_zero] at h
  have hn : narrNodeOf p (141 + htAuthBase l) = p.merkle ⟨htAuthBase l, by interval_cases l <;> decide⟩ := by
    interval_cases l <;> rfl
  exact h.trans hn

private theorem htAuthOf_inCarried (p : ParsedSig) (hp : EncodableFull p) {l : Nat} (hl : l < 4) :
    InCarried l ((htAuthOf p l).getD 0 0) := by
  rw [htAuthOf_head p hl]
  have hmi := hp.2.2.2 ⟨htAuthBase l, by interval_cases l <;> decide⟩
  interval_cases l <;> simpa [InMerkleSlotFull, htAuthBase, merkleCarryLayer] using hmi

private theorem narr_nonCarried_htAuth {l i : Nat} (hl : l < 4) (hi1 : 1 ≤ i) (hi : i < htHeight l) :
    narrCarryLayer (141 + htAuthBase l + i) = none := by
  have hall : ∀ l < 4, ∀ i < htHeight l, 1 ≤ i → narrCarryLayer (141 + htAuthBase l + i) = none := by
    intro l' hl' i' hi' h1
    interval_cases l' <;> {
      simp only [htHeight, htAuthBase] at hi' ⊢
      interval_cases i' <;> decide
    }
  exact hall l hl i hi hi1

private theorem htAuthBase_ne_of_lt {l l' : Nat} (hl : l < 4) (hl' : l' < l) :
    141 + htAuthBase l ≠ 141 + htAuthBase l' := by
  interval_cases l <;> interval_cases l' <;> decide

private theorem htAuth_slot_ne_prev {l l' i : Nat} (hl : l < 4) (hl' : l' < l) (hi : i < htHeight l) :
    141 + htAuthBase l + i ≠ 141 + htAuthBase l' := by
  interval_cases l <;> interval_cases l' <;> simp only [htAuthBase, htHeight] at hi ⊢ <;> omega

private theorem htAuth_slot_ne_head {l i : Nat} (hi1 : 1 ≤ i) :
    141 + htAuthBase l + i ≠ 141 + htAuthBase l := by omega

private theorem chain_slot_ne_auth {l l' i : Nat} (hl : l < 4) (hl' : l' < 4) (hi : i < htL l)
    {s1 : Nat} (hs1 : s1 < htL l) : chainIdxNat l (13 + htOthBase l) s1 i ≠ 141 + htAuthBase l' := by
  have hlt : chainIdxNat l (13 + htOthBase l) s1 i < 141 := by
    unfold chainIdxNat
    split_ifs
    · omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
  omega

private theorem chain_slot_nonCarried {l i : Nat} (hl : l < 4) (hi : i < htL l)
    {s1 : Nat} (hs1 : s1 < htL l) :
    narrCarryLayer (chainIdxNat l (13 + htOthBase l) s1 i) = none := by
  have hlt : chainIdxNat l (13 + htOthBase l) s1 i < 141 := by
    unfold chainIdxNat
    split_ifs
    · omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
    · interval_cases l <;> simp [htOthBase, htL] at hi hs1 ⊢ <;> omega
  unfold narrCarryLayer; rw [if_pos hlt]

private def htCarrySpliceClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29, .x30]

/-- Carry-splice sub-proof (`_start` words `307..323`): given `a2 = carry`, `s0 = AB_l`, `s10 = &HT_PARAMS[l]`,
    and `NarrAtVer s AB_l w` (`InCarried l w`), either branches to `VR_PC_ver_fail` (`19` steps / `22` cycles)
    when `auth0Reconstruct l w carry = none`, or reaches `TP 273` (`31` steps / `34` cycles) with
    `NarrAt t AB_l auth0` and every other memory word unchanged. -/
private theorem htCarrySplice_spec (l : Nat) (hl : l < 4) (w : Node) (carry : Nat)
    (hw : InCarried l w) (hc : carry < htCarryT l) (s : MachineState)
    (hpc : s.pc = TP 256)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 carry)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l))
    (h26 : s.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l))
    (hpar : HtParamsTableAt s)
    (hnav : NarrAtVer s (141 + htAuthBase l) w) :
    match auth0Reconstruct l w carry with
    | none =>
      ∃ t, Steps verifyImage s 19 22 t ∧ t.pc = AutoLayout.VR_PC_ver_fail ∧
        RegsPreserved htCarrySpliceClob s t ∧ (∀ a, t.getMem a = s.getMem a)
    | some auth0 =>
      ∃ t, Steps verifyImage s 31 34 t ∧ t.pc = TP 273 ∧
        NarrAt t (141 + htAuthBase l) auth0 ∧
        RegsPreserved htCarrySpliceClob s t ∧
        (∀ a : Word, a ≠ narrW (141 + htAuthBase l) 0 → a ≠ narrW (141 + htAuthBase l) 8 →
          a ≠ narrW (141 + htAuthBase l) 16 → t.getMem a = s.getMem a) := by
  have hsubA : CodeAt verifyImage (TP 256) vrBlkHtCarryA :=
    CodeAt.sub codeAt_verifyTop 256 2 (by rw [verifyTopCode_len]; decide)
  have hsubB : CodeAt verifyImage (TP 259) vrBlkHtCarryB :=
    CodeAt.sub codeAt_verifyTop 259 9 (by rw [verifyTopCode_len]; decide)
  have hsubC : CodeAt verifyImage (TP 268) vrBlkHtCarryC :=
    CodeAt.sub codeAt_verifyTop 268 4 (by rw [verifyTopCode_len]; decide)
  have hab_lt : 141 + htAuthBase l < N_NARR := by interval_cases l <;> decide
  -- Unpack NarrAtVer at AB_l
  have hcl : narrCarryLayer (141 + htAuthBase l) = some l := by interval_cases l <;> decide
  unfold NarrAtVer at hnav; rw [hcl] at hnav
  obtain ⟨hm0, hm8, hm16⟩ := hnav
  -- [307..308] t5 = a2 (carry), a0 = s0 (AB_l)
  have hstA : Steps verifyImage s 2 2 _ := symRun_reloc vrSymHtCarryA vrIndepHtCarryA hsubA s hpc trivial
  set s1 := vrSymHtCarryA.res.st.toState s (vrSymHtCarryA.res.pc.eval s + (TP 256 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 258 := by simp only [hs1d, SymState.toState_pc, vrSymHtCarryA.res, E.eval]; decide
  have hrA : RegsPreserved [.x10, .x30] s s1 := SymState.regsPreserved vrPresHtCarryA s _
  have hmA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtCarryA s _
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 carry := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtCarryA.res, RegFile.get, E.eval, BinOp.eval, h12]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    simp only [hs1d, SymState.toState_getReg, vrSymHtCarryA.res, RegFile.get, E.eval, BinOp.eval, h8]
  -- [309] call read_sig_node
  have hstJ1 := vrCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (TP 259)).setPC AutoLayout.VR_PC_read_sig_node with hs2d
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmA]
  obtain ⟨s3, hstRsn, hpc3, hs3_14, hs3_15, hs3_16, hm3, hrRsn⟩ :=
    readSigNode_spec codeAt_readSigNode_verify s2 rfl (141 + htAuthBase l) hab_lt
      (by rw [hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_10])
  have hpc3' : s3.pc = TP 259 := by
    rw [hpc3, hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hm3s : ∀ a, s3.getMem a = s.getMem a := fun a => (hm3 a).trans (hm2 a)
  have hs3_14' : s3.getReg .x14 = BitVec.ofNat 64 (w.toNat % 2 ^ 64) := by rw [hs3_14, hm2, hm0]
  have hs3_15' : s3.getReg .x15 = BitVec.ofNat 64 ((w.toNat % 2 ^ htCarryRawBits l) / 2 ^ 64) := by
    rw [hs3_15, hm2, hm8]
  have hs3_16' : s3.getReg .x16 = BitVec.ofNat 64 (w.toNat / 2 ^ htCarryRawBits l) := by rw [hs3_16, hm2, hm16]
  have hr_s_s3 : RegsPreserved htCarrySpliceClob s s3 := by
    refine RegsPreserved.trans_same ?_ (hrRsn.mono (by decide))
    refine RegsPreserved.trans_same (hrA.mono (by decide)) ?_
    exact ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)).mono (by decide)
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 carry := by
    rw [hrRsn .x30 (by decide), hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_30]
  have hs3_26 : s3.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) := by
    rw [hr_s_s3 .x26 (by decide), h26]
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
    rw [hr_s_s3 .x8 (by decide), h8]
  -- [310..318] compute hi = carry + T_l * sq, max_hi = 67 << (57 - raw_lo1), bgeu ver_fail
  have hoblB : vrSymHtCarryB.res.obligs s3 := by
    simp only [Result.obligs, vrSymHtCarryB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_26]
    interval_cases l <;> decide
  have hstB : Steps verifyImage s3 9 12 _ := symRun_reloc vrSymHtCarryB vrIndepHtCarryB hsubB s3 hpc3' hoblB
  set s4 := vrSymHtCarryB.res.st.toState s3 (vrSymHtCarryB.res.pc.eval s3 + (TP 259 - 0x1000#64)) with hs4d
  have hrB : RegsPreserved [.x5, .x7, .x28, .x29] s3 s4 := SymState.regsPreserved vrPresHtCarryB s3 _
  have hmB : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilHtCarryB s3 _
  have hm4s : ∀ a, s4.getMem a = s.getMem a := fun a => (hmB a).trans (hm3s a)
  have hr_s_s4 : RegsPreserved htCarrySpliceClob s s4 :=
    RegsPreserved.trans_same hr_s_s3 (hrB.mono (by decide))
  have hparl := hpar l hl
  simp only at hparl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpT, hpRb⟩ := hparl
  have carryTAddr : 0x3000#64 + BitVec.ofNat 64 (128 * l) + 18446744073709550704#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64 := by interval_cases l <;> decide
  have carryBitsAddr : 0x3000#64 + BitVec.ofNat 64 (128 * l) + 18446744073709550712#64 =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 120#64 := by interval_cases l <;> decide
  have hmT : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 112#64) = BitVec.ofNat 64 (htCarryT l) := by
    rw [hm3s]; exact hpT
  have hmRb : s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 120#64) =
      BitVec.ofNat 64 (htCarryRawBits l - 64) := by rw [hm3s]; exact hpRb
  obtain ⟨hmaxQ, hq_lt64, hSome, hNone⟩ := carrySplice_arith l hl w carry hw hc
  set sq := w.toNat / 2 ^ htCarryRawBits l
  set q := carry + htCarryT l * sq
  have hT_mul : BitVec.ofNat 64 (htCarryT l) * BitVec.ofNat 64 sq + BitVec.ofNat 64 carry =
      BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, q]
    have hTlt : htCarryT l < 2 ^ 64 := by interval_cases l <;> decide
    have hsqlt : sq < 2 ^ 64 := lt_trans (hi_lt_of_inCarried hw) (by interval_cases l <;> decide)
    have hclt : carry < 2 ^ 64 := lt_trans hc hTlt
    rw [Nat.mod_eq_of_lt hTlt, Nat.mod_eq_of_lt hsqlt, Nat.mod_eq_of_lt hclt]
    have hm_lt : htCarryT l * sq < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm_lt, Nat.add_comm]
  have hsh_sub : ((57#64 : Word) - BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 =
      57 - (htCarryRawBits l - 64) := by interval_cases l <;> decide
  have hmax_lt64 : htCarryMaxQ l < 2 ^ 64 := by interval_cases l <;> decide
  have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 q := by
    simp only [hs4d, SymState.toState_getReg, vrSymHtCarryB.res, RegFile.get, E.eval, BinOp.eval,
      hs3_26, carryTAddr, carryBitsAddr, hs3_16', hs3_30, hmT]
    exact hT_mul
  have hs4_29 : s4.getReg .x29 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
    simp only [hs4d, SymState.toState_getReg, vrSymHtCarryB.res, RegFile.get, E.eval, BinOp.eval, hs3_26, carryBitsAddr, hmRb]
  have hcmp : (BitVec.ofNat 64 q).ult (BitVec.ofNat 64 (htCarryMaxQ l)) = decide (q < htCarryMaxQ l) :=
    bv_ult_ofNat hq_lt64 hmax_lt64
  have hst_to_s4 : Steps verifyImage s 19 22 s4 :=
    Steps.of_eq (((hstA.trans hstJ1).trans hstRsn).trans hstB) rfl rfl
  by_cases hq : q < htCarryMaxQ l
  · obtain ⟨auth0, hrec, hlo0, hlo1, hhi0⟩ := hSome hq
    rw [hrec]
    have hpc4 : s4.pc = TP 268 := by
      simp only [hs4d, SymState.toState_pc, vrSymHtCarryB.res, E.eval, CmpOp.eval, BinOp.eval,
        hs3_26, carryTAddr, carryBitsAddr, hs3_16', hs3_30, hmT, hmRb, hT_mul, hsh_sub, hmaxQ, hcmp, hq, decide_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      decide
    -- [319..322] splice hi << raw_lo1 into a5, a6 = 0, a0 = s0
    have hstC : Steps verifyImage s4 4 4 _ := symRun_reloc vrSymHtCarryC vrIndepHtCarryC hsubC s4 hpc4 trivial
    set s5 := vrSymHtCarryC.res.st.toState s4 (vrSymHtCarryC.res.pc.eval s4 + (TP 268 - 0x1000#64)) with hs5d
    have hpc5 : s5.pc = TP 272 := by simp only [hs5d, SymState.toState_pc, vrSymHtCarryC.res, E.eval]; decide
    have hrC : RegsPreserved [.x10, .x15, .x16, .x28] s4 s5 := SymState.regsPreserved vrPresHtCarryC s4 _
    have hmC : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil vrMemNilHtCarryC s4 _
    have hm5s : ∀ a, s5.getMem a = s.getMem a := fun a => (hmC a).trans (hm4s a)
    have hsh_rb : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
      interval_cases l <;> decide
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (141 + htAuthBase l) := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtCarryC.res, RegFile.get, E.eval, BinOp.eval,
        hrB .x8 (by decide), hs3_8]
    have hs5_14 : s5.getReg .x14 = nodeLo0 auth0 := by
      rw [hrC .x14 (by decide), hrB .x14 (by decide), hs3_14', hlo0]
    have hs5_15 : s5.getReg .x15 = nodeLo1 auth0 := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtCarryC.res, RegFile.get, E.eval, BinOp.eval,
        hrB .x15 (by decide), hs3_15', hs4_28, hs4_29, hsh_rb]
      exact hlo1.symm
    have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit auth0) := by
      simp only [hs5d, SymState.toState_getReg, vrSymHtCarryC.res, RegFile.get, E.eval, BinOp.eval, hhi0]
    -- [323] call write_sig_node
    have hstJ2 := vrCallWsn s5 hpc5
    set s6 := (s5.setReg .x1 (TP 273)).setPC AutoLayout.VR_PC_write_sig_node with hs6d
    have hm6s : ∀ a, s6.getMem a = s.getMem a := fun a => by
      rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hm5s]
    obtain ⟨s7, hstWsn, hpc7, h7m0, h7m8, h7m16, h7mEq, hrWsn⟩ :=
      writeSigNode_spec codeAt_writeSigNode_verify s6 rfl (141 + htAuthBase l) hab_lt
        (by rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10])
    have hpc7' : s7.pc = TP 273 := by
      rw [hpc7, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
    have h7narr : NarrAt s7 (141 + htAuthBase l) auth0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [h7m0, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_14]
      · rw [h7m8, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_15]
      · rw [h7m16, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_16]
    have hr_s_s7 : RegsPreserved htCarrySpliceClob s s7 := by
      refine RegsPreserved.trans_same ?_ (hrWsn.mono (by decide))
      refine RegsPreserved.trans_same (RegsPreserved.trans_same hr_s_s4 (hrC.mono (by decide))) ?_
      exact ((setReg_regsPreserved (clob := [.x1]) (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)).mono (by decide)
    exact ⟨s7, Steps.of_eq (((hst_to_s4.trans hstC).trans hstJ2).trans hstWsn) rfl rfl,
      hpc7', h7narr, hr_s_s7, fun a h0 h8 h16 => (h7mEq a h0 h8 h16).trans (hm6s a)⟩
  · rw [hNone hq]
    have hpc4 : s4.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs4d, SymState.toState_pc, vrSymHtCarryB.res, E.eval, CmpOp.eval, BinOp.eval,
        hs3_26, carryTAddr, carryBitsAddr, hs3_16', hs3_30, hmT, hmRb, hT_mul, hsh_sub, hmaxQ, hcmp, hq, decide_false,
        Bool.not_false, ↓reduceIte]
      decide
    exact ⟨s4, hst_to_s4, hpc4, hr_s_s4, hm4s⟩

/-- **`resolveHWots` lockstep simulation**: from `ver_ht_loop` with `CTRS[1 + l]` holding
    `r + j * htWireRadix l` (`r = p.ctrsHt ⟨l, hlD⟩ < htWireRadix l`), runs at most `remCand` attempts
    (`j + remCand = HT_CANDS`) via `AutoLayout.VR_PC_ht_retry` (`0x1f50`). -/
private theorem verHtResolve_spec (p : ParsedSig) (sp : Word)
    (l remPos : Nat) (cur : Node × Node)
    (hl4 : l < 4) (hlD : l < D_LAYERS) (hremPos : remPos < 2 ^ 37)
    (hrLt : p.ctrsHt ⟨l, hlD⟩ < htWireRadix l) :
    ∀ (remCand j : Nat) (s : MachineState),
      1 ≤ remCand → j + remCand = HT_CANDS →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur →
      NarrSigFrom l s p → HtParamsTableAt s → CtrsHtFrom (l + 1) p s →
      s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
        BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l) →
      SimRun verifyImage s
        (resolveHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (p.ctrsHt ⟨l, hlD⟩) cur remCand j)
        (remCand * RES_ITER_STEPS)
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ remCand * RES_ITER_STEPS ∧ cost.cycles ≤ remCand * RES_ITER_CYCLES ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some (vHt, carry) =>
              t.pc = TP 254 ∧
              t.getReg .x3 = BitVec.ofNat 64 l ∧
              t.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
              t.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
              t.getReg .x12 = BitVec.ofNat 64 carry ∧
              t.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
              t.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
              t.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
              t.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
              t.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) ∧
              wotsValid l vHt ∧ carry < htCarryT l ∧
              (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci) ∧
              NarrSigFrom l t p ∧ HtParamsTableAt t ∧ CtrsHtFrom (l + 1) p t) := by
  have hsubDw : CodeAt verifyImage (TP 251) vrBlkHtDw :=
    CodeAt.sub codeAt_verifyTop 251 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 253) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 253 1 (by rw [verifyTopCode_len]; decide)
  have hsubRetA : CodeAt verifyImage AutoLayout.VR_PC_ht_retry vrBlkHtRetryA :=
    CodeAt.sub AutoLayout.codeAt_VR_retry 0 10 (by decide)
  have hsubRetS : CodeAt verifyImage AutoLayout.VR_PC_ht_retry_store vrBlkHtRetryS :=
    CodeAt.sub AutoLayout.codeAt_VR_retry 10 2 (by decide)
  have hsubRetF : CodeAt verifyImage AutoLayout.VR_PC_ht_retry_fail vrBlkHtRetryF :=
    CodeAt.sub AutoLayout.codeAt_VR_retry 12 1 (by decide)
  have hecall_code : verifyTopCode[250]? = some 0x00000073#32 := rfl
  have hReq : htWireRadix l = 278528 := rfl
  have hKeq : HT_CANDS = 7 := rfl
  intro remCand
  induction remCand with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro j s _ hjrem hpc hsp hs3 hs4 hC hNarr hPar hCtrsGt hCtrL
    have hctr24 : p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l < 2 ^ 24 := by
      rw [hReq] at hrLt ⊢; rw [hKeq] at hjrem; omega
    obtain ⟨s4, hst4, hpc4, hq4, hv4, hs4_5, hs4_12, hs4_8, hs4_18, hs4_19, hs4_20, hs4_21, hs4_26,
        hregs4, hmem4⟩ :=
      htPre_spec l remPos (p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l) cur s hl4 hremPos hctr24
        (by rw [hpc]; decide) hs3 hs4 hC hPar hCtrL
    have hNarr4 : NarrSigFrom l s4 p := NarrSigFrom.of_memEqOutside hNarr hmem4 (fun r hr => (htSafe_hbuf r hr).2.2)
    have hPar4 : HtParamsTableAt s4 := htParams_of_memEqOutside hPar hmem4 (fun r hr => (htSafe_hbuf r hr).2.1)
    have hCtrsGt4 : CtrsHtFrom (l + 1) p s4 := ctrsHtFrom_of_memEqOutside hCtrsGt hmem4 (fun r hr => (htSafe_hbuf r hr).1)
    have hCtrL4 : s4.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
        BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l) := by
      rw [hmem4 _ (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; rw [bv_ofNat_toNat_small (by omega)]; omega)]
      exact hCtrL
    have hC4 : ChildAt s4 cur := by
      obtain ⟨c0, c8, c16, c32, c40, c48⟩ := hC
      have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a78 → s4.getMem a = s.getMem a := fun a h1 h2 =>
        hmem4 a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega)
      exact ⟨(hk _ (by decide) (by decide)).trans c0, (hk _ (by decide) (by decide)).trans c8,
        (hk _ (by decide) (by decide)).trans c16, (hk _ (by decide) (by decide)).trans c32,
        (hk _ (by decide) (by decide)).trans c40, (hk _ (by decide) (by decide)).trans c48⟩
    have hs4_2 : s4.getReg .x2 = sp := by rw [hregs4 .x2 (by decide), hsp]
    have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs4 .x3 (by decide), hs3]
    have hs4_4 : s4.getReg .x4 = BitVec.ofNat 64 remPos := by rw [hregs4 .x4 (by decide), hs4]
    have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_verifyTop 250 _ hecall_code s4 hpc4, decode_ecall]
    have hPreHash := SimRun.steps_then hst4 (SimRun.of_hash hfEcall hs4_5 hv4 hq4)
    unfold resolveHWots
    refine (SimRun.bind hPreHash (m₂ := 332 + rem' * RES_ITER_STEPS)
      (P₂ := fun _ _ _ t res cost =>
        MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
        cost.steps ≤ 332 + rem' * RES_ITER_STEPS ∧ cost.cycles ≤ 512 + rem' * RES_ITER_CYCLES ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some (vHt, carry) =>
            t.pc = TP 254 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
            t.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
            t.getReg .x11 = BitVec.ofNat 64 (step1Idx l vHt) ∧
            t.getReg .x12 = BitVec.ofNat 64 carry ∧
            t.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
            t.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
            t.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
            t.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
            t.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) ∧
            wotsValid l vHt ∧ carry < htCarryT l ∧
            (∀ ci < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wotsNat vHt ci) ∧
            NarrSigFrom l t p ∧ HtParamsTableAt t ∧ CtrsHtFrom (l + 1) p t)
      (fun sH wAns _ ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
        subst hsH
        set u := writeHash s4 wAns with huDef
        have hpcU : u.pc = TP 251 := by rw [huDef, writeHash_pc, hpc4]; decide
        have hHoutU : HoutAt u wAns := HoutAt.writeHash wAns hs4_12
        have hmemU : MemEqOutside [(0x1200, 0x1220)] s4 u := writeHash_memEqOutside_hout s4 wAns hs4_12
        have hNarrU : NarrSigFrom l u p := NarrSigFrom.of_memEqOutside hNarr4 hmemU (fun r hr => (htSafe_hout r hr).2.2)
        have hParU : HtParamsTableAt u := htParams_of_memEqOutside hPar4 hmemU (fun r hr => (htSafe_hout r hr).2.1)
        have hCtrsGtU : CtrsHtFrom (l + 1) p u := ctrsHtFrom_of_memEqOutside hCtrsGt4 hmemU (fun r hr => (htSafe_hout r hr).1)
        have hCtrLU : u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
            BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l) := by
          rw [hmemU _ (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; rw [bv_ofNat_toNat_small (by omega)]; omega)]
          exact hCtrL4
        have hregsU : ∀ r, u.getReg r = s4.getReg r := fun r => by rw [huDef, writeHash_getReg]
        have hstDw : Steps verifyImage u 1 1 _ := symRun_reloc vrSymHtDw vrIndepHtDw hsubDw u hpcU trivial
        set s5 := vrSymHtDw.res.st.toState u (vrSymHtDw.res.pc.eval u + (TP 251 - 0x1000#64)) with hs5d
        have hpc5 : s5.pc = TP 252 := by simp only [hs5d, SymState.toState_pc, vrSymHtDw.res, E.eval]; decide
        have hregs5 : RegsPreserved [.x10] u s5 := SymState.regsPreserved vrPresHtDw u _
        have hmem5 : ∀ a, s5.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilHtDw u _
        have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
          simp only [hs5d, SymState.toState_getReg, vrSymHtDw.res, RegFile.get, E.eval, hregsU, hs4_3]
        have hstJ := vrCallDw s5 hpc5
        set s6 := (s5.setReg .x1 (TP 253)).setPC AutoLayout.VR_PC_decode_wots with hs6d
        have hm6 : ∀ a, s6.getMem a = u.getMem a := fun a => by
          rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5]
        have hPar6 : HtParamsTableAt s6 := htParams_of_memEqOutside hParU (ranges := []) (fun a _ => hm6 a) (by simp)
        have hs6Param : s6.getReg .x26 = (BitVec.ofNat 64 l <<< 7) + 12288#64 := by
          rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs5 .x26 (by decide), hregsU, hs4_26]
          interval_cases l <;> decide
        have hs6_ra : s6.getReg .x1 = TP 253 := by
          rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        obtain ⟨s7, nDw, cDw, hstDwR, hnDw, hcDw, hpc7, hdwSome, hdwNone, hregs7, hmem7⟩ :=
          VerifyWots.decodeWots_spec codeAt_decodeWots_verify l hl4 wAns s6 rfl hs6Param hPar6
            (by rw [hm6]; exact hHoutU.1) (by rw [hm6]; exact hHoutU.2.1) (by rw [hm6]; exact hHoutU.2.2.1)
        have hpc7' : s7.pc = TP 253 := by rw [hpc7, hs6_ra]; decide
        have hstChk : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s7 hpc7' trivial
        set s8 := vrSymHtChk.res.st.toState s7 (vrSymHtChk.res.pc.eval s7 + (TP 253 - 0x1000#64)) with hs8d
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
        have hmem_u8 : MemEqOutside decodeWotsMem u s8 := fun a ha => by
          rw [hmem8, hmem7 a ha, hm6]
        have hmem_s_s8 : MemEqOutside (verHtMem sp) s s8 := by
          have h1 : MemEqOutside (verHtMem sp) s s4 := MemEqOutside.mono hmem4 (cover_hbuf sp)
          have h2 : MemEqOutside (verHtMem sp) s4 u := MemEqOutside.mono hmemU (cover_one (by simp [verHtMem]))
          have h3 : MemEqOutside (verHtMem sp) u s8 :=
            MemEqOutside.mono hmem_u8 (cover_one (by simp [verHtMem, decodeWotsMem]))
          intro a ha; rw [h3 a ha, h2 a ha, h1 a ha]
        have hNarr8 : NarrSigFrom l s8 p := NarrSigFrom.of_memEqOutside hNarrU hmem_u8 (fun r hr => (htSafe_dw r hr).2.2)
        have hPar8 : HtParamsTableAt s8 := htParams_of_memEqOutside hParU hmem_u8 (fun r hr => (htSafe_dw r hr).2.1)
        have hCtrsGt8 : CtrsHtFrom (l + 1) p s8 := ctrsHtFrom_of_memEqOutside hCtrsGtU hmem_u8 (fun r hr => (htSafe_dw r hr).1)
        have hCtrL8 : s8.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
            BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l) := by
          rw [hmem_u8 _ (fun r hr => by simp [decodeWotsMem] at hr; rcases hr with ⟨rfl, rfl⟩; rw [bv_ofNat_toNat_small (by omega)]; omega)]
          exact hCtrLU
        have hs8_2 : s8.getReg .x2 = sp := by rw [hregs_u8 .x2 (by decide), hregsU, hs4_2]
        have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs_u8 .x3 (by decide), hregsU, hs4_3]
        have hs8_4 : s8.getReg .x4 = BitVec.ofNat 64 remPos := by rw [hregs_u8 .x4 (by decide), hregsU, hs4_4]
        cases hdw : decodeHWotsCarry l wAns with
        | some vc =>
          rcases vc with ⟨vHt, carry⟩
          obtain ⟨h7_10, h7_11, h7_12, h7dig⟩ := hdwSome vHt carry hdw
          have hpc8 : s8.pc = TP 254 := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
              show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]; decide
          refine (SimRun.of_steps_val (some (vHt, carry)) hDwAll).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨hmem_s_s8, hs8_2, by simp; omega, by simp; omega, hpc8, hs8_3,
            by rw [hregs_u8 .x8 (by decide), hregsU, hs4_8],
            by rw [hregs8 .x11 (by simp), h7_11],
            by rw [hregs8 .x12 (by simp), h7_12],
            by rw [hregs_u8 .x18 (by decide), hregsU, hs4_18],
            by rw [hregs_u8 .x19 (by decide), hregsU, hs4_19],
            by rw [hregs_u8 .x20 (by decide), hregsU, hs4_20],
            by rw [hregs_u8 .x21 (by decide), hregsU, hs4_21],
            by rw [hregs_u8 .x26 (by decide), hregsU, hs4_26],
            decodeHWotsCarry_valid hdw, decodeHWotsCarry_carry_lt hdw,
            fun ci hci => by unfold MachineState.getByte; rw [hmem8 _]; exact h7dig ci hci,
            hNarr8, hPar8, hCtrsGt8⟩
        | none =>
          have h7_10 : s7.getReg .x10 = 0#64 := hdwNone hdw
          have hpc8 : s8.pc = AutoLayout.VR_PC_ht_retry := by
            simp only [hs8d, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, h7_10,
              beq_self_eq_true, ↓reduceIte]; decide
          have hcaddr : (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
            interval_cases l <;> decide
          have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
          have hoblRA : vrSymHtRetryA.res.obligs s8 := by
            simp only [Result.obligs, vrSymHtRetryA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs8_3, hsh3]
            interval_cases l <;> decide
          have hstRA : Steps verifyImage s8 10 10 _ :=
            symRun_reloc vrSymHtRetryA vrIndepHtRetryA hsubRetA s8 hpc8 hoblRA
          set sRA := vrSymHtRetryA.res.st.toState s8
            (vrSymHtRetryA.res.pc.eval s8 + (AutoLayout.VR_PC_ht_retry - 0x1000#64)) with hsRAd
          have hregsRA : RegsPreserved [.x5, .x6, .x7] s8 sRA := SymState.regsPreserved vrPresHtRetryA s8 _
          have hmemRA : ∀ a, sRA.getMem a = s8.getMem a := SymState.memEq_of_nil vrMemNilHtRetryA s8 _
          have haddC : BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + j * htWireRadix l) + 0x44000#64 =
              BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + (j + 1) * htWireRadix l) := by
            rw [show (0x44000#64 : Word) = BitVec.ofNat 64 278528 from rfl, bv_ofNat_add, hReq, Nat.succ_mul, Nat.add_assoc]
          have hsRA_5 : sRA.getReg .x5 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
            simp only [hsRAd, SymState.toState_getReg, vrSymHtRetryA.res, RegFile.get, E.eval, BinOp.eval, hs8_3, hsh3]
            exact hcaddr
          have hsRA_7 : sRA.getReg .x7 = BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + (j + 1) * htWireRadix l) := by
            simp only [hsRAd, SymState.toState_getReg, vrSymHtRetryA.res, RegFile.get, E.eval, BinOp.eval, hs8_3, hsh3]
            rw [hcaddr, hCtrL8, haddC]
          have hultRA : BitVec.ult (BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + (j + 1) * htWireRadix l)) 0x1dc000#64 =
              decide (j + 1 < HT_CANDS) := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by rw [hReq] at hrLt ⊢; rw [hKeq] at hjrem; omega)]
            have h1dc : (0x1dc000#64 : Word).toNat = 1949696 := rfl
            rw [h1dc]; rw [hReq] at hrLt ⊢; rw [hKeq] at hjrem ⊢
            by_cases h : j + 1 < 7 <;> simp [h] <;> omega
          cases rem' with
          | zero =>
            have hjnot : ¬ (j + 1 < HT_CANDS) := by omega
            have hpcRA : sRA.pc = AutoLayout.VR_PC_ht_retry_fail := by
              simp only [hsRAd, SymState.toState_pc, vrSymHtRetryA.res, E.eval, BinOp.eval, CmpOp.eval, hs8_3, hsh3]
              rw [hcaddr, hCtrL8, haddC, hultRA]
              simp only [hjnot, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              decide
            have hstRF : Steps verifyImage sRA 1 1 _ :=
              symRun_reloc vrSymHtRetryF vrIndepHtRetryF hsubRetF sRA hpcRA trivial
            set sRF := vrSymHtRetryF.res.st.toState sRA
              (vrSymHtRetryF.res.pc.eval sRA + (AutoLayout.VR_PC_ht_retry_fail - 0x1000#64)) with hsRFd
            have hpcRF : sRF.pc = AutoLayout.VR_PC_ver_fail := by
              simp only [hsRFd, SymState.toState_pc, vrSymHtRetryF.res, E.eval]; decide
            have hmemRF : ∀ a, sRF.getMem a = sRA.getMem a := SymState.memEq_of_nil vrMemNilHtRetryF sRA _
            refine (SimRun.of_steps_val none ((hDwAll.trans hstRA).trans hstRF)).conseq (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨fun a ha => by rw [hmemRF, hmemRA, hmem_s_s8 a ha],
              by rw [SymState.regsPreserved vrPresHtRetryF sRA _ .x2 (by simp), hregsRA .x2 (by decide), hs8_2],
              by simp; omega, by simp; omega, hpcRF⟩
          | succ rem'' =>
            have hjlt : j + 1 < HT_CANDS := by omega
            have hpcRA : sRA.pc = AutoLayout.VR_PC_ht_retry_store := by
              simp only [hsRAd, SymState.toState_pc, vrSymHtRetryA.res, E.eval, BinOp.eval, CmpOp.eval, hs8_3, hsh3]
              rw [hcaddr, hCtrL8, haddC, hultRA]
              simp only [hjlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              decide
            have hoblRS : vrSymHtRetryS.res.obligs sRA := by
              simp only [Result.obligs, vrSymHtRetryS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsRA_5]
              interval_cases l <;> decide
            have hstRS : Steps verifyImage sRA 2 2 _ :=
              symRun_reloc vrSymHtRetryS vrIndepHtRetryS hsubRetS sRA hpcRA hoblRS
            set sRS := vrSymHtRetryS.res.st.toState sRA
              (vrSymHtRetryS.res.pc.eval sRA + (AutoLayout.VR_PC_ht_retry_store - 0x1000#64)) with hsRSd
            have hpcRS : sRS.pc = AutoLayout.VR_PC_ver_ht_loop := by
              simp only [hsRSd, SymState.toState_pc, vrSymHtRetryS.res, E.eval]; decide
            have hregsRS : RegsPreserved [] sRA sRS := SymState.regsPreserved vrPresHtRetryS sRA _
            have hmRS : ∀ a, sRS.getMem a =
                if a = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) then
                  BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + (j + 1) * htWireRadix l)
                else s8.getMem a := fun a => by
              simp only [hsRSd, SymState.toState_getMem, vrSymHtRetryS.res, memEval, Addr.eval, E.eval, hsRA_5, hsRA_7,
                hmemRA, BitVec.add_zero]
            have hmemRS_out : MemEqOutside [(0x1358, 0x1378)] s8 sRS := fun a ha => by
              have h1 := ha (0x1358, 0x1378) List.mem_cons_self
              rw [hmRS, if_neg (fun heq => by rw [heq, bv_ofNat_toNat_small (by omega)] at h1; omega)]
            have hmem_s_sRS : MemEqOutside (verHtMem sp) s sRS := fun a ha => by
              rw [MemEqOutside.mono hmemRS_out (cover_one (by simp [verHtMem])) a ha, hmem_s_s8 a ha]
            have hCRS : ChildAt sRS cur := by
              have hC8 : ChildAt s8 cur := by
                obtain ⟨c0, c8, c16, c32, c40, c48⟩ := hC4
                have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a78 → s8.getMem a = s4.getMem a := fun a h1 h2 => by
                  rw [hmem_u8 a (fun r hr => by simp [decodeWotsMem] at hr; rcases hr with ⟨rfl, rfl⟩; omega),
                    hmemU a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega)]
                exact ⟨(hk _ (by decide) (by decide)).trans c0, (hk _ (by decide) (by decide)).trans c8,
                  (hk _ (by decide) (by decide)).trans c16, (hk _ (by decide) (by decide)).trans c32,
                  (hk _ (by decide) (by decide)).trans c40, (hk _ (by decide) (by decide)).trans c48⟩
              obtain ⟨c0, c8, c16, c32, c40, c48⟩ := hC8
              have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a78 → sRS.getMem a = s8.getMem a := fun a h1 h2 =>
                hmemRS_out a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega)
              exact ⟨(hk _ (by decide) (by decide)).trans c0, (hk _ (by decide) (by decide)).trans c8,
                (hk _ (by decide) (by decide)).trans c16, (hk _ (by decide) (by decide)).trans c32,
                (hk _ (by decide) (by decide)).trans c40, (hk _ (by decide) (by decide)).trans c48⟩
            have hNarrRS : NarrSigFrom l sRS p := NarrSigFrom.of_memEqOutside hNarr8 hmemRS_out (by simp)
            have hParRS : HtParamsTableAt sRS := htParams_of_memEqOutside hPar8 hmemRS_out (by simp)
            have hCtrsGtRS : CtrsHtFrom (l + 1) p sRS := fun k hk => by
              rw [hmRS, if_neg (fun heq => by
                have := congrArg BitVec.toNat heq
                have hk4 : k.val < 4 := k.isLt
                rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega)]
              exact hCtrsGt8 k hk
            have hCtrLRS : sRS.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) =
                BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩ + (j + 1) * htWireRadix l) := by
              rw [hmRS, if_pos rfl]
            have hrec := ih (j + 1) sRS (by omega) (by omega) hpcRS
              (by rw [hregsRS .x2 (by simp), hregsRA .x2 (by decide), hs8_2])
              (by rw [hregsRS .x3 (by simp), hregsRA .x3 (by decide), hs8_3])
              (by rw [hregsRS .x4 (by simp), hregsRA .x4 (by decide), hs8_4])
              hCRS hNarrRS hParRS hCtrsGtRS hCtrLRS
            refine (SimRun.steps_then ((hDwAll.trans hstRA).trans hstRS) hrec).conseq (by omega) ?_
            rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
            exact ⟨fun a ha => by rw [hmemT a ha, hmem_s_sRS a ha], hspT,
              by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
      (by unfold RES_ITER_STEPS; rw [Nat.succ_mul]; omega) ?_
    rintro t res cost ⟨sH, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, RES_ITER_STEPS] at *; rw [Nat.succ_mul]; omega
    · simp only [ExecCost.add, RES_ITER_CYCLES, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *
      rw [Nat.succ_mul]; omega

/-- **`ver_ht_loop` spec**: exact lockstep simulation of the `d = 4` hypertree loop of `verify`'s
    `_start` against `Scheme.verifyHtLoop p rem remPos cur` (`cur` = ordered merged-root children at
    `CHILD`). -/
theorem verHtLoop_spec (p : ParsedSig) (hp : EncodableFull p) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) :
    ∀ (rem l remPos : Nat) (cur : Node × Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = AutoLayout.VR_PC_ver_ht_loop →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      ChildAt s cur → HtInvFrom l p s →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur) (htLoopMaxSteps rem l)
        (fun t res cost =>
          MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
          cost.steps ≤ htLoopMaxSteps rem l ∧ cost.cycles ≤ htLoopMaxCycles rem l ∧
          match res with
          | none => t.pc = AutoLayout.VR_PC_ver_fail
          | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 282) ∧ HoutAt t topRoot) := by
  have hsubPreA : CodeAt verifyImage (TP 254) vrBlkHtPreA :=
    CodeAt.sub codeAt_verifyTop 254 2 (by rw [verifyTopCode_len]; decide)
  have hsubPreB : CodeAt verifyImage (TP 273) vrBlkHtPreB :=
    CodeAt.sub codeAt_verifyTop 273 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 278) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 278 4 (by rw [verifyTopCode_len]; decide)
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
    have hRes := verHtResolve_spec p sp l remPos cur hl4 hlD hremPos (hctrs ⟨l, hlD⟩)
      HT_CANDS 0 s (by decide) rfl hpc hsp hs3 hs4 hC
      hinv.1 hinv.2.1 (fun k hk => hinv.2.2 k (by omega))
      (by simpa using hinv.2.2 ⟨l, hlD⟩ le_rfl)
    unfold verifyHtLoop
    simp only [hl_eq]
    let Pht2 : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
      MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
      c.steps ≤ (htLayerMaxSteps l - HT_CANDS * RES_ITER_STEPS) + htLoopMaxSteps rem' (l + 1) ∧
      c.cycles ≤ (htLayerMaxCycles l - HT_CANDS * RES_ITER_CYCLES) + htLoopMaxCycles rem' (l + 1) ∧
      match res with
      | none => t.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 282) ∧ HoutAt t topRoot
    refine (SimRun.bind hRes (m₂ := (htLayerMaxSteps l - HT_CANDS * RES_ITER_STEPS) + htLoopMaxSteps rem' (l + 1))
      (P₂ := fun _ _ _ => Pht2) (fun s8 res1 _ hP8 _ => by
      obtain ⟨hmem_s_s8, hs8_2, _, _, hmatch8⟩ := hP8
      cases res1 with
      | none =>
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) (Steps.refl s8)).conseq (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hmem_s_s8, hs8_2, by simp, by simp, hmatch8⟩
      | some vc =>
        rcases vc with ⟨vHt, carry⟩
        obtain ⟨hpc8, hs8_3, hs8_8, hs8_11, hs8_12, hs8_18, hs8_19, hs8_20, hs8_21, hs8_26,
          hvalidW, hcarry_lt, h8dig, hNarr8, hPar8, hCtrsGt8⟩ := hmatch8
        -- [305..306] CTRS[6] = step1Idx
        have hoblA : vrSymHtPreA.res.obligs s8 := by
          simp only [Result.obligs, vrSymHtPreA.res, Oblig.all]; try decide
        have hstPA : Steps verifyImage s8 2 2 _ := symRun_reloc vrSymHtPreA vrIndepHtPreA hsubPreA s8 hpc8 hoblA
        set s9 := vrSymHtPreA.res.st.toState s8 (vrSymHtPreA.res.pc.eval s8 + (TP 254 - 0x1000#64)) with hs9d
        have hpc9 : s9.pc = TP 256 := by simp only [hs9d, SymState.toState_pc, vrSymHtPreA.res, E.eval]; decide
        have hregs9 : RegsPreserved [.x5] s8 s9 := SymState.regsPreserved vrPresHtPreA s8 _
        have hm9 : ∀ a, s9.getMem a = if a = 4992#64 then s8.getReg .x11 else s8.getMem a := fun a => by
          simp only [hs9d, SymState.toState_getMem, vrSymHtPreA.res, memEval]; rfl
        have hs9_ctr : s9.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
          rw [hm9, if_pos (show ADDR_CTRS + 48#64 = 4992#64 from rfl), hs8_11]
        have hmem9 : MemEqOutside [(0x1380, 0x1388)] s8 s9 := by
          intro a ha
          have h1 := ha (0x1380, 0x1388) List.mem_cons_self
          rw [hm9, if_neg (fun heq => by rw [heq] at h1; revert h1; decide)]
        have hNarr9 : NarrSigFrom l s9 p := NarrSigFrom.of_memEqOutside hNarr8 hmem9 (fun r hr => (htSafe_preA r hr).2.2)
        have hPar9 : HtParamsTableAt s9 := htParams_of_memEqOutside hPar8 hmem9 (fun r hr => (htSafe_preA r hr).2.1)
        have hCtrsGt9 : CtrsHtFrom (l + 1) p s9 := ctrsHtFrom_of_memEqOutside hCtrsGt8 hmem9 (fun r hr => (htSafe_preA r hr).1)
        have hs9_26 : s9.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) := by
          rw [hregs9 .x26 (by decide), hs8_26]
        have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs9 .x3 (by decide), hs8_3]
        have hs9_8 : s9.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
          rw [hregs9 .x8 (by decide), hs8_8]
        have hs9_12 : s9.getReg .x12 = BitVec.ofNat 64 carry := by
          rw [hregs9 .x12 (by decide), hs8_12]
        -- [307..323] Carry splice for auth[l][0]
        have hnav9 : NarrAtVer s9 (141 + htAuthBase l) ((htAuthOf p l).getD 0 0) := by
          have hab_lt : 141 + htAuthBase l < N_NARR := by interval_cases l <;> decide
          have h1 := hNarr9 (141 + htAuthBase l) hab_lt (fun l' hl' => htAuthBase_ne_of_lt hl4 hl')
          have hEq : narrNodeOf p (141 + htAuthBase l) = (htAuthOf p l).getD 0 0 := by
            rw [htAuthOf_head p hl4]; interval_cases l <;> rfl
          rwa [hEq] at h1
        have hSplice := htCarrySplice_spec l hl4 ((htAuthOf p l).getD 0 0) carry
          (htAuthOf_inCarried p hp hl4) hcarry_lt s9 hpc9 hs9_12 hs9_8 hs9_26 hPar9 hnav9
        have hmem_s_s9 : MemEqOutside (verHtMem sp) s s9 := by
          have h9 : MemEqOutside (verHtMem sp) s8 s9 := MemEqOutside.mono hmem9 (cover_one (by simp [verHtMem]))
          intro a ha; rw [h9 a ha, hmem_s_s8 a ha]
        cases hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) carry with
        | none =>
          dsimp only; rw [hrec] at hSplice ⊢
          obtain ⟨s9f, hstF, hpc9f, hrF, hmF⟩ := hSplice
          refine (SimRun.of_steps_val (none : Option (BitVec 256)) (hstPA.trans hstF)).conseq
            (m₂ := (htLayerMaxSteps l - HT_CANDS * RES_ITER_STEPS) + htLoopMaxSteps rem' (l + 1))
            (by unfold htLayerMaxSteps; omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨fun a ha => by rw [hmF, hmem_s_s9 a ha],
            by rw [hrF .x2 (by decide), hregs9 .x2 (by decide), hs8_2],
            by unfold htLayerMaxSteps; simp; omega,
            by unfold htLayerMaxCycles; simp; omega, hpc9f⟩
        | some auth0 =>
          dsimp only; rw [hrec] at hSplice ⊢
          obtain ⟨s9c, hstC, hpc9c, h9cAuth0, hrC, hmC⟩ := hSplice
          have hab_lt : 141 + htAuthBase l < N_NARR := by interval_cases l <;> decide
          have hmem9c_out : MemEqOutside [(0x3000, 0x46a0)] s9 s9c := by
            intro a ha
            have h1 := ha (0x3000, 0x46a0) List.mem_cons_self
            have hne : ∀ k < 32, a ≠ narrW (141 + htAuthBase l) k := fun k hk heq => by
              rw [heq, narrW_toNat hab_lt hk] at h1; unfold N_NARR at hab_lt; omega
            exact hmC a (hne 0 (by decide)) (hne 8 (by decide)) (hne 16 (by decide))
          have hpar9c : HtParamsTableAt s9c :=
            htParams_of_memEqOutside hPar9 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
          have hctr9c : CtrsHtFrom (l + 1) p s9c :=
            ctrsHtFrom_of_memEqOutside hCtrsGt9 hmem9c_out (by intro r hr; simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)
          have hnarr9c_from : NarrSigFrom (l + 1) s9c p := by
            intro i hi hne
            have hneL : i ≠ 141 + htAuthBase l := hne l (by omega)
            have hnePrev : ∀ l' < l, i ≠ 141 + htAuthBase l' := fun l' hl' => hne l' (by omega)
            have hprev := hNarr9 i hi hnePrev
            have hneqW : ∀ k < 32, ∀ k' < 32, narrW i k ≠ narrW (141 + htAuthBase l) k' := fun k hk k' hk' heq => by
              have := congrArg BitVec.toNat heq
              rw [narrW_toNat hi hk, narrW_toNat hab_lt hk'] at this; omega
            have hget : ∀ k < 32, s9c.getMem (narrW i k) = s9.getMem (narrW i k) := fun k hk =>
              hmC (narrW i k) (hneqW k hk 0 (by decide)) (hneqW k hk 8 (by decide)) (hneqW k hk 16 (by decide))
            unfold NarrAtVer at hprev ⊢
            cases hc : narrCarryLayer i <;> simp only [hc] at hprev ⊢
            · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                (hget 16 (by decide)).trans hprev.2.2⟩
            · exact ⟨(hget 0 (by decide)).trans hprev.1, (hget 8 (by decide)).trans hprev.2.1,
                (hget 16 (by decide)).trans hprev.2.2⟩
          have hinv9c : HtInvFrom (l + 1) p s9c := ⟨hnarr9c_from, hpar9c, hctr9c⟩
          -- [324..327] s1 = gp, s8 = L, s9 = w - 1
          have hs9c_26 : s9c.getReg .x26 = 0x3000#64 + BitVec.ofNat 64 (128 * l) := by
            rw [hrC .x26 (by decide), hs9_26]
          have hs9c_3 : s9c.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hrC .x3 (by decide), hs9_3]
          have hparl := hpar9c l hl4
          simp only at hparl
          obtain ⟨_, hpL, hpW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hparl
          have hoblB : vrSymHtPreB.res.obligs s9c := by
            simp only [Result.obligs, vrSymHtPreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9c_26]
            interval_cases l <;> decide
          have hstPB : Steps verifyImage s9c 4 4 _ := symRun_reloc vrSymHtPreB vrIndepHtPreB hsubPreB s9c hpc9c hoblB
          set s10 := vrSymHtPreB.res.st.toState s9c (vrSymHtPreB.res.pc.eval s9c + (TP 273 - 0x1000#64)) with hs10d
          have hpc10 : s10.pc = TP 277 := by
            simp only [hs10d, SymState.toState_pc, vrSymHtPreB.res, E.eval]; decide
          have hregs10 : RegsPreserved [.x9, .x24, .x25] s9c s10 := SymState.regsPreserved vrPresHtPreB s9c _
          have hmem10 : ∀ a, s10.getMem a = s9c.getMem a := SymState.memEq_of_nil vrMemNilHtPreB s9c _
          have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 l := by
            simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, hs9c_3]
          have memL : 0x3000#64 + BitVec.ofNat 64 (128 * l) + 18446744073709550600#64 =
              ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 8#64 := by
            interval_cases l <;> decide
          have memW : 0x3000#64 + BitVec.ofNat 64 (128 * l) + 18446744073709550608#64 =
              ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 16#64 := by
            interval_cases l <;> decide
          have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 (htL l) := by
            simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9c_26, memL]
            exact hpL
          have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
            simp only [hs10d, SymState.toState_getReg, vrSymHtPreB.res, RegFile.get, E.eval, BinOp.eval, hs9c_26, memW]
            rw [hpW]
            have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
            rwa [Nat.sub_add_cancel hw1] at h
          -- [328] call ht_ver_tree
          have hstJ2 := vrCallVt s10 hpc10
          set s11 := (s10.setReg .x1 (TP 278)).setPC AutoLayout.VR_PC_ht_ver_tree with hs11d
          have hm11 : ∀ a, s11.getMem a = s9c.getMem a := fun a => by
            rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
          have hinv11 : HtInvFrom (l + 1) p s11 := hinv9c.of_memEq hm11
          have hregs_811 : RegsPreserved (.x1 :: .x5 :: .x9 :: .x24 :: .x25 :: htCarrySpliceClob) s8 s11 := by
            have hregsJ2 : RegsPreserved [.x1] s10 s11 :=
              (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
            refine RegsPreserved.trans_same ?_ (hregsJ2.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hrC.mono (by decide))
            exact hregs9.mono (by decide)
          have hr11 : ∀ r, r ∉ (Reg.x1 :: .x5 :: .x9 :: .x24 :: .x25 :: htCarrySpliceClob) →
              s11.getReg r = s8.getReg r := fun r hr => hregs_811 r hr
          have hs11_r : ∀ r, r ≠ .x1 → s11.getReg r = s10.getReg r := fun r hr => by
            rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
          have hs11_ra : s11.getReg .x1 = TP 278 := by
            rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
          have hL24 : htL l ≤ 24 := by interval_cases l <;> decide
          have hdig11 : ∀ ci < htL l,
              (s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
            have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
                s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
              have haddr_lt : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat < 0x1380 := by
                rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add]
                have h1 : (alignToDword (BitVec.ofNat 64 (0x1300 + ci))).toNat ≤ (BitVec.ofNat 64 (0x1300 + ci)).toNat := by
                  unfold alignToDword; simp [BitVec.toNat_and]; exact Nat.and_le_left
                rw [bv_ofNat_toNat_small (by omega)] at h1
                omega
              have hm9' : ∀ a, (a.toNat < 0x1380 ∨ 0x1388 ≤ a.toNat) → s9.getMem a = s8.getMem a :=
                fun a ha => hmem9 a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)
              have hm9c' : ∀ a, a.toNat < 0x3000 → s9c.getMem a = s9.getMem a :=
                fun a ha => hmem9c_out a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; omega)
              unfold MachineState.getByte
              rw [hm11, hm9c' _ (by omega), hm9' _ (Or.inl haddr_lt)]
            rw [hgb, h8dig ci hci]
            simp [wotsNat, htVf, show ci < 24 by omega]
          have hctr11 : s11.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l vHt) := by
            rw [hm11, hmem9c_out _ (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; decide)]; exact hs9_ctr
          let auth := auth0 :: (htAuthOf p l).tail
          have hauthLen : auth.length = htHeight l := by
            have h0 := length_htAuthOf p l
            simp only [auth, List.length_cons, List.length_tail, h0]; omega
          have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
            (13 + htOthBase l) (141 + htAuthBase l) (step1Idx l vHt) (htVf vHt)
            (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth
            hl4 hhl_ge hhl_lt hleaf_lt (length_reconstructWotsChains l vHt _ (length_htOthersOf p l))
            hauthLen hob hab (step1Idx_lt l vHt) (fun ci hci => htVf_le hvalidW ci hci)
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
            hctr11 hdig11
            (fun i hi => by
              have hL := length_reconstructWotsChains l vHt (htStep1Of p l) (length_htOthersOf p l)
              have hiL : i < htL l := by omega
              rw [narr_reconstruct_getElem p hl4 vHt i hi]
              have hv1 := hinv11.1 _ (chainIdxNat_lt hl4 hiL hob)
                (fun l' hl' => chain_slot_ne_auth hl4 (by omega) hiL (step1Idx_lt l vHt))
              unfold NarrAtVer at hv1
              rwa [chain_slot_nonCarried hl4 hiL (step1Idx_lt l vHt)] at hv1)
            (fun i hi => by
              cases i with
              | zero =>
                simp only [auth, Nat.add_zero, List.getElem_cons_zero]
                exact ⟨by rw [hm11]; exact h9cAuth0.1, by rw [hm11]; exact h9cAuth0.2.1,
                  by rw [hm11]; exact h9cAuth0.2.2⟩
              | succ j =>
                have hj1 : j + 1 < htHeight l := by omega
                have hget : auth[j + 1] = (htAuthOf p l)[j + 1]'(by rw [length_htAuthOf]; exact hj1) := by
                  simp only [auth, List.getElem_cons_succ, List.getElem_tail]
                rw [hget, narr_htAuth_getElem p hl4 (j + 1) (by rw [length_htAuthOf]; exact hj1)]
                have hv1 := hinv11.1 (141 + htAuthBase l + (j + 1)) (by omega) (fun l' hl' => by
                  by_cases he : l' = l
                  · subst he; exact htAuth_slot_ne_head (by omega)
                  · exact htAuth_slot_ne_prev hl4 (by omega) hj1)
                unfold NarrAtVer at hv1
                rwa [narr_nonCarried_htAuth hl4 (by omega) hj1] at hv1)
          dsimp only at hvt
          rw [hsumV] at hvt
          have hPrep : Steps verifyImage s8 38 41 s11 :=
            Steps.of_eq (((hstPA.trans hstC).trans hstPB).trans hstJ2) (by omega) (by omega)
          have hVtRun := SimRun.steps_then hPrep hvt
          have hmem_s_s11 : MemEqOutside (verHtMem sp) s s11 := by
            have h9c : MemEqOutside (verHtMem sp) s9 s9c := MemEqOutside.mono hmem9c_out (cover_one (by simp [verHtMem]))
            intro a ha; rw [hm11, h9c a ha, hmem_s_s9 a ha]
          let PhtTail : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
            MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
            c.steps ≤ 4 + htLoopMaxSteps rem' (l + 1) ∧
            c.cycles ≤ 4 + htLoopMaxCycles rem' (l + 1) ∧
            match res with
            | none => t.pc = AutoLayout.VR_PC_ver_fail
            | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 282) ∧ HoutAt t topRoot
          refine SimRun.of_eq' (i₂ := verTreeM l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htHeight l)
              (htVf vHt) (reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)) auth >>=
            fun top => if htMerged l then
                verifyHtLoop p rem' (remPos / 2 ^ htHeight l)
                  (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                    (auth.getD (htHeight l - 1) 0))
              else pure (some top)) ?_ ?_
          · by_cases hl3 : l = 3
            · subst hl3
              rw [verTreeM_top _ _ _ _ _ _ hauthLen]
              simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]; rfl
            · have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
              rw [verTreeM_merged hl3]
              simp only [hm, ↓reduceIte, bind_assoc]; rfl
          refine (SimRun.bind hVtRun (m₂ := 4 + htLoopMaxSteps rem' (l + 1)) (P₂ := fun _ _ _ => PhtTail)
            (fun s12 top _ ⟨_, ⟨hpc12, hH12, hCh12, hregs12, hmem12, _, _, _, _⟩, _, _⟩ _ => by
              have hpc12' : s12.pc = TP 278 := by rw [hpc12, hs11_ra]; decide
              have hs11_2 : s11.getReg .x2 = sp := by rw [hr11 .x2 (by decide), hs8_2]
              rw [hs11_2] at hmem12
              have hinv12 : HtInvFrom (l + 1) p s12 := hinv11.of_memEqOutside hmem12 (htSafe_vt hsp_lo)
              -- [329..332] tp = s2, gp++, blt gp, 4
              have hstPost : Steps verifyImage s12 4 4 _ :=
                symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s12 hpc12' trivial
              set s13 := vrSymHtPost.res.st.toState s12 (vrSymHtPost.res.pc.eval s12 + (TP 278 - 0x1000#64))
                with hs13d
              have hregs13 : RegsPreserved [.x3, .x4, .x5] s12 s13 := SymState.regsPreserved vrPresHtPost s12 _
              have hmem13 : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil vrMemNilHtPost s12 _
              have hs12_3 : s12.getReg .x3 = BitVec.ofNat 64 l := by
                rw [hregs12 .x3 (by decide), hr11 .x3 (by decide), hs8_3]
              have hs12_18 : s12.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                rw [hregs12 .x18 (by decide), hr11 .x18 (by decide), hs8_18]
              have hs13_2 : s13.getReg .x2 = sp := by
                rw [hregs13 .x2 (by decide), hregs12 .x2 (by decide), hs11_2]
              have hs13_3 : s13.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_3]
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have hs13_4 : s13.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                simp only [hs13d, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hs12_18]
              have hmem_s_s13 : MemEqOutside (verHtMem sp) s s13 := by
                have h12 : MemEqOutside (verHtMem sp) s11 s12 := MemEqOutside.mono hmem12 (cover_vt sp)
                intro a ha; rw [hmem13, h12 a ha, hmem_s_s11 a ha]
              cases rem' with
              | zero =>
                have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
                subst hl3
                simp only [show htMerged 3 = false from rfl, Bool.false_eq_true, ↓reduceIte]
                have hpc13 : s13.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 282) := by
                  simp only [hs13d, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs12_3]
                  decide
                refine (SimRun.of_steps_val (some top) hstPost).conseq (m₂ := 4 + htLoopMaxSteps 0 4)
                  (by simp [htLoopMaxSteps]) ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                refine ⟨hmem_s_s13, hs13_2, by simp [htLoopMaxSteps], by simp [htLoopMaxCycles], hpc13, ?_⟩
                have hH12' : HoutAt s12 top := hH12
                exact ⟨by rw [hmem13]; exact hH12'.1, by rw [hmem13]; exact hH12'.2.1,
                  by rw [hmem13]; exact hH12'.2.2.1, by rw [hmem13]; exact hH12'.2.2.2⟩
              | succ rem'' =>
                have hlt3 : l < 3 := by unfold D_LAYERS at hlrem; omega
                have hne3 : l ≠ 3 := by omega
                have hm : htMerged l = true := by unfold htMerged; simp only [decide_eq_true_eq]; omega
                simp only [hm, ↓reduceIte]
                have hC13 : ChildAt s13 (mergedChildren (remPos % 2 ^ htHeight l / 2 ^ (htHeight l - 1)) top
                    (auth.getD (htHeight l - 1) 0)) := ChildAt.of_memEq hmem13 (hCh12 hne3)
                have hlt4 : l + 1 < 4 := by omega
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
            (m₂ := (htLayerMaxSteps l - HT_CANDS * RES_ITER_STEPS) + htLoopMaxSteps rem' (l + 1))
            (by unfold htLayerMaxSteps; omega) ?_
          rintro t res c ⟨s12, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
            ⟨hmemT, hspT, hstT, hcyT, hmatch⟩, _, rfl⟩ _
          refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
          · simp only [ExecCost.add] at *; unfold htLayerMaxSteps; omega
          · simp only [ExecCost.add] at *; unfold htLayerMaxCycles; omega)).conseq
      (m₂ := htLoopMaxSteps (rem' + 1) l) (by simp only [htLoopMaxSteps]; have := htLayerMaxSteps_ge l; omega) ?_
    rintro t res cost ⟨s8, res1, c1, c2, ⟨_, _, hst1, hcy1, _⟩, _,
      ⟨hmemT, hspT, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨hmemT, hspT, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add, htLoopMaxSteps] at *; have := htLayerMaxSteps_ge l; omega
    · simp only [ExecCost.add, htLoopMaxCycles] at *; have := htLayerMaxCycles_ge l; omega

theorem htLoopMax_four : htLoopMaxSteps 4 0 = 62763 ∧ htLoopMaxCycles 4 0 = 322563 := by decide

/-- **HT phase entry** (`_start` word `250` = `vu_done`, `li gp, 0`, then `ver_ht_loop`): simulates
    `Scheme.verifyHtLoop p D_LAYERS pos cur` (`cur` = the merged forest root's children at `CHILD`). -/
theorem verHt_spec (p : ParsedSig) (hp : EncodableFull p) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val)
    (pos : Nat) (cur : Node × Node) (s : MachineState) (hpos : pos < 2 ^ 37)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 205))
    (hsp : s.getReg .x2 = sp) (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hC : ChildAt s cur) (hinv : HtInv p s) :
    SimRun verifyImage s (verifyHtLoop p D_LAYERS pos cur) (1 + htLoopMaxSteps 4 0)
      (fun t res cost =>
        MemEqOutside (verHtMem sp) s t ∧ t.getReg .x2 = sp ∧
        cost.steps ≤ 1 + htLoopMaxSteps 4 0 ∧ cost.cycles ≤ 1 + htLoopMaxCycles 4 0 ∧
        match res with
        | none => t.pc = AutoLayout.VR_PC_ver_fail
        | some topRoot => t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 282) ∧ HoutAt t topRoot) := by
  have hsubInit : CodeAt verifyImage (TP 205) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 205 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s + (TP 205 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = AutoLayout.VR_PC_ver_ht_loop := by
    simp only [hs1d, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 0 := by simp [hs1d, vrSymHtInit.res, RegFile.get, E.eval]
  have hloop := verHtLoop_spec p hp sp hsp_al hsp_lo hsp_hi hctrs 4 0 pos cur s1 (by omega) (by decide) hpos
    hpc1 (by rw [hregs1 .x2 (by decide), hsp]) hs1_3 (by rw [hregs1 .x4 (by decide), hs4])
    (ChildAt.of_memEq hmem1 hC) (hinv.toFrom0.of_memEq hmem1)
  refine (SimRun.steps_then hst0 hloop).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hmemT, hspT, hst', hcy', hmatch⟩, _, rfl⟩ _
  exact ⟨fun a ha => by rw [hmemT a ha, hmem1], hspT, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, hmatch⟩

end ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
