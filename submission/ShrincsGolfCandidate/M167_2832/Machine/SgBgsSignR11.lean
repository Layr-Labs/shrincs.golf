import ShrincsGolfCandidate.M167_2832.Machine.BgsBuildOwnerProof
import ShrincsGolfCandidate.M167_2832.Machine.W2826Images

/-!
# `M167_2832` BGS Sign Common & Round 11 Proof (`SgBgsSignR11.lean`)

Shared helpers for `bgs_sign` (`SG_PC_bgs_sign`) plus Phase 1: `bs_r11_spec` (`13..38`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.M167_2832.Machine.W2826Search
open ShrincsGolfCandidate.M167_2832.Machine.W2826Images

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Bundled `CodeAt` hypotheses for `bgs_sign` and all its callees. -/
structure BgsSignCode (image : Image) extends BgsOwnerCode image where
  hnm2     : Rep2At image SG_PC_rep_nodem_e2
  unrankCw : CodeAt image SG_PC_unrank_cw CODE_unrank_cw
  bgsSign  : CodeAt image SG_PC_bgs_sign  CODE_bgs_sign
  ws       : CodeAt image SG_PC_cw_wsearch CODE_cw_wsearch_body
  wsj      : ∀ u : MachineState, u.pc = SG_PC_cw_wsearch + BitVec.ofNat 64 (4 * 25) →
               Steps image u 1 1 (u.setPC SG_PC_unrank_cw)

theorem bgsSignCode_SG : BgsSignCode signImage :=
  ⟨bgsOwnerCode_SG, codeAt_SG_rep2, codeAt_SG_unrank_cw, codeAt_SG_bgs_sign, codeAt_SG_wsearch_body, sg_wsearch_jmp⟩

theorem steps_le_cycles {image : Image} {s t : MachineState} {st cyc : Nat}
    (h : Steps image s st cyc t) : st ≤ cyc := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have hi : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> omega
    omega

theorem bs_jal {image : Image} (hc : CodeAt image SG_PC_bgs_sign CODE_bgs_sign)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_bgs_sign[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at hc idx w hw s hpc, hd])

/-- Rank radix of shape `sh` (`BGS_WT0`, `BGS_WTM`, `BGS_NL`). -/
def wRadix (sh : Nat) : Nat := if sh = 0 then BGS_WT0 else if sh = 1 then BGS_WTM else BGS_NL

/-- Codebook index of rank `rk` of shape `sh` (cumulative-table lookup for the weighted shapes). -/
def wIdx (sh rk : Nat) : Nat := if sh = 0 then BgsCode.idx0 rk else if sh = 1 then BgsCode.idxM rk else BgsCode.idxL rk

theorem gd_rank_lt (gd : GoodDigest) (ri : Nat) (hri : ri < 12) :
    gd.rank ri < wRadix (bgsShapeIdx ri) := by
  by_cases h0 : ri = 0
  · subst h0; simp [GoodDigest.rank, bgsShapeIdx, wRadix]
  · by_cases h11 : ri = 11
    · subst h11; simp [GoodDigest.rank, bgsShapeIdx, wRadix]
    · have hsub : ri - 1 < 10 := by omega
      simp [GoodDigest.rank, h0, h11, hsub, bgsShapeIdx, wRadix]

theorem gd_roundDigits_eq (gd : GoodDigest) (ri : Nat) (hri : ri < 12) :
    BgsCode.unrankRec (bgsShapeOf (bgsShapeIdx ri)) 0 (bgsShapeOf (bgsShapeIdx ri)).E
      (wIdx (bgsShapeIdx ri) (gd.rank ri)) = gd.roundDigits ri := by
  by_cases h0 : ri = 0
  · subst h0; rfl
  · by_cases h11 : ri = 11
    · subst h11; rfl
    · have hsub : ri - 1 < 10 := by omega
      simp [GoodDigest.rank, GoodDigest.roundDigits, h0, h11, hsub, bgsShapeIdx, bgsShapeOf,
        BgsCode.unrankM, shapeM, wIdx]

/-- Weighted unrank on the sign side: search wrapper, tail jump, `unrank_cw` (the `unrankCw_spec` form). -/
theorem wUnrankCw_spec_SG {image : Image} {outPtr : Word} (hc : BgsSignCode image)
    (sh rk : Nat) (hsh : sh < 3) (hrk : rk < wRadix sh)
    (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_cw_wsearch) (hro : RodataAt s)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = outPtr) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 700 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unrankCwClob s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * (bgsShapeOf sh).m)] s t ∧
      ∀ i < (bgsShapeOf sh).m, t.getMem (outPtr + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((BgsCode.unrankRec (bgsShapeOf sh) 0 (bgsShapeOf sh).E (wIdx sh rk)).getD i 0) := by
  have hrW : rk < wsCum sh (wsN sh) := by
    rw [wsCum_top sh hsh]; rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> simpa [wRadix] using hrk
  obtain ⟨t, k, i, hk, hst, htpc, hi, hdig, hpres, hmem⟩ :=
    W2826Unrank.wUnrankCw_spec hc.ws hc.wsj hc.unrankCw wsCum s (hro.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by simp))
      hpc sh rk hsh outPtr hout8 houtHi ha0 ha1 ha2
      (rodata_wsTab hro sh hsh) (wsCum_lt sh hsh) (wsCum_zero sh) hrW
  have hidx : wIdx sh rk = i := by
    obtain ⟨_, hc1, hc2⟩ := hi
    rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl
    · have hsum : BgsCode.BGS_W0_LEX.sum = BGS_WT0 := by decide
      have hr0 : rk < BgsCode.BGS_W0_LEX.sum := by rw [hsum]; simpa [wRadix] using hrk
      have h := (BgsCode.cumIdx_eq_iff BgsCode.BGS_W0_LEX hr0 i).2 ⟨by simpa [wsCum] using hc1, by simpa [wsCum] using hc2⟩
      simpa [wIdx, BgsCode.idx0] using h
    · have hsum : BgsCode.BGS_WM_LEX.sum = BGS_WTM := by decide
      have hr1 : rk < BgsCode.BGS_WM_LEX.sum := by rw [hsum]; simpa [wRadix] using hrk
      have h := (BgsCode.cumIdx_eq_iff BgsCode.BGS_WM_LEX hr1 i).2 ⟨by simpa [wsCum] using hc1, by simpa [wsCum] using hc2⟩
      simpa [wIdx, BgsCode.idxM] using h
    · have hsum : BgsCode.BGS_WL_LEX.sum = BGS_NL := by decide
      have hr2 : rk < BgsCode.BGS_WL_LEX.sum := by rw [hsum]; simpa [wRadix] using hrk
      have h := (BgsCode.cumIdx_eq_iff BgsCode.BGS_WL_LEX hr2 i).2 ⟨by simpa [wsCum] using hc1, by simpa [wsCum] using hc2⟩
      simpa [wIdx, BgsCode.idxL] using h
  have hk700 : k ≤ 700 := by
    have hb : 106 + (11 + 18 * (bgsShapeOf sh).m + 7 * (bgsShapeOf sh).E) ≤ 700 := by
      rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 by omega) with rfl | rfl | rfl <;> decide
    omega
  refine ⟨k, k, t, hst, hk700, htpc, ?_, hmem, fun j hj => by rw [hdig j hj, hidx]⟩
  intro r hr
  exact hpres r (by simpa [VfUnrankCwProof.unrankCwClob, unrankCwClob] using hr)

theorem gd_roundDigits_le (gd : GoodDigest) (ri : Nat) (hri : ri < 12) :
    ∀ d (hd : d < (bgsShapeOf (bgsShapeIdx ri)).m),
      (gd.roundDigits ri).getD d 0 ≤ (bgsShapeOf (bgsShapeIdx ri)).caps ⟨d, hd⟩ := by
  by_cases h0 : ri = 0
  · subst h0; intro d hd
    have h := r0Digit_le gd.rk0 ⟨d, hd⟩
    change (unrank0 gd.rk0.val).getD d 0 ≤ cap0 d
    rw [unrank0_getD gd.rk0 ⟨d, hd⟩]; exact h
  · by_cases h11 : ri = 11
    · subst h11; intro d hd
      have h := rLDigit_le gd.rk11 ⟨d, hd⟩
      change (unrankL gd.rk11.val).getD d 0 ≤ capL d
      rw [unrankL_getD gd.rk11 ⟨d, hd⟩]; exact h
    · have hsub : ri - 1 < 10 := by omega
      have hsh1 : bgsShapeIdx ri = 1 := by simp [bgsShapeIdx, h0, h11]
      intro d hd
      have hd4 : d < 4 := by simpa [hsh1, bgsShapeOf, shapeM] using hd
      have h := rMDigit_le (gd.rkM ⟨ri - 1, hsub⟩) ⟨d, hd4⟩
      have heq : (bgsShapeOf (bgsShapeIdx ri)).caps ⟨d, hd⟩ = capM d := by
        generalize hb : bgsShapeIdx ri = sh at hd ⊢; rw [hsh1] at hb; subst hb; rfl
      rw [heq]; simp only [GoodDigest.roundDigits, h0, h11, hsub, ↓reduceIte, ↓reduceDIte]
      rw [show d = (⟨d, hd4⟩ : Fin 4).val from rfl, unrankM_getD (gd.rkM ⟨ri - 1, hsub⟩) ⟨d, hd4⟩]; exact h

theorem gd_leaf_lt (gd : GoodDigest) (ri : Nat) (hri : ri < 12) :
    gd.leaf ri < 2 ^ bgsRoundL ri := by
  by_cases h11 : ri = 11
  · subst h11; simp [GoodDigest.leaf, bgsRoundL]
  · have hlt : ri < 11 := by omega
    simp [GoodDigest.leaf, hlt, bgsRoundL, h11]

theorem gd_owner_lt (gd : GoodDigest) (ri : Nat) : gd.owner ri < 256 :=
  bgsOwnerOf_lt_256 gd.uInit gd.leaves0 ri

theorem nodeArrayAt_append {s : MachineState} {base : Word} {n1 n2 : Nat} {l1 l2 : List Node}
    (h1 : NodeArrayAt s base n1 l1)
    (h2 : NodeArrayAt s (base + BitVec.ofNat 64 (32 * n1)) n2 l2) :
    NodeArrayAt s base (n1 + n2) (l1 ++ l2) := by
  refine ⟨by rw [List.length_append, h1.1, h2.1], fun i hi => ?_⟩
  by_cases hlt : i < n1
  · have hget : (l1 ++ l2).getD i 0 = l1.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h1.1]; omega)]
    rw [hget]; exact h1.2 i hlt
  · have hge : l1.length ≤ i := by rw [h1.1]; omega
    have hget : (l1 ++ l2).getD i 0 = l2.getD (i - n1) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1.1]
    rw [hget]
    have haddr : base + BitVec.ofNat 64 (32 * i) = base + BitVec.ofNat 64 (32 * n1) + BitVec.ofNat 64 (32 * (i - n1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.add_mod_mod, Nat.mod_add_mod, show 32 * n1 + 32 * (i - n1) = 32 * i by omega]
    rw [haddr]; exact h2.2 (i - n1) (by omega)

theorem nodeArrayAt_singleton {s : MachineState} {base : Word} {nd : Node}
    (h : NodeAt s base nd) : NodeArrayAt s base 1 [nd] := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hi0 : i = 0 := by omega
  subst hi0; simpa using h

theorem nodeArrayAt_nil (s : MachineState) (base : Word) : NodeArrayAt s base 0 [] :=
  ⟨rfl, fun _ h => by omega⟩

theorem bv_outptr_eq (outBase : Word) (ow : Nat) (how : ow < 256) :
    outBase + (BitVec.ofNat 64 ow <<< 5) = outBase + BitVec.ofNat 64 (32 * ow) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv_outptr6_eq (outBase : Word) (ow : Nat) (how : ow < 256) :
    outBase + (BitVec.ofNat 64 ow <<< 6) = outBase + BitVec.ofNat 64 (64 * ow) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv_ri8_eq (base : Word) (ri : Nat) (hri : ri < 12) :
    base + (BitVec.ofNat 64 ri <<< 3) = base + BitVec.ofNat 64 (8 * ri) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem optActiveWord_ite (ow openOw targetLf : Nat) :
    optActiveWord (if ow = openOw then some targetLf else none) =
      if ow = openOw then BitVec.ofNat 64 targetLf else 0xffffffffffffffff#64 := by
  split_ifs <;> rfl

/-- Memory footprint of one BGS round owner loop (`ri ∈ 0..11`). -/
def bsRoundRange (sp' outBase : Word) (ri : Nat) : List (Nat × Nat) :=
  if ri = 11 then
    [(0x1000, 0x1060), (0x2000, 0x2018), (0x2000 + 32 * 53, 0x2000 + 32 * 55),
     (outBase.toNat, outBase.toNat + 64 * 256), (0x5c200, 0x5c600), (sp'.toNat - 144, sp'.toNat)]
  else
    [(0x1000, 0x1060), (0x2000 + 32 * (9 + 4 * ri), 0x2000 + 32 * (9 + 4 * ri + 4)),
     (outBase.toNat, outBase.toNat + (if ri = 0 then 32 * 16 else 64 * 256)),
     (0x5c200, 0x5c600), (sp'.toNat - 144, sp'.toNat)]

/-- Memory footprint of round `ri` including `ADDR_BGS_DIGS`. -/
def bsRoundFullRange (sp' outBase : Word) (ri : Nat) : List (Nat × Nat) :=
  (0x1240, 0x1260) :: bsRoundRange sp' outBase ri

/-- Memory footprint of middle rounds `rem..1`. -/
def bsMidRange (sp' : Word) (rem : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x2000 + 32 * 13, 0x2000 + 32 * (9 + 4 * (rem + 1))),
   (0xa0000, 0xa8000), (0x5c200, 0x5c600), (sp'.toNat - 144, sp'.toNat)]

def bsOwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x28, .x29, .x30, .x31]

def bsRoundClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31]

def bsMidClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x28, .x29, .x30, .x31]

def bsR0Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x23, .x28, .x29, .x30, .x31]

theorem bboRange_sub_bsRoundRange (sp' outBase : Word) (ri ow nOwners slot : Nat) (hasAct : Bool)
    (hn : nOwners = if ri = 0 then 16 else 256) (hslot : slot = if ri = 0 then 32 else 64) (how : ow < nOwners)
    (houtHi : outBase.toNat + slot * nOwners < 2 ^ 64) :
    ∀ r ∈ bboRange sp' (outBase + BitVec.ofNat 64 (slot * ow)) ri hasAct,
      ∃ r' ∈ bsRoundRange sp' outBase ri, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  have hle : slot * ow + bboOutLen ri ≤ (if ri = 0 then 32 * 16 else 64 * 256) ∧ slot * ow ≤ slot * nOwners := by
    unfold bboOutLen; split_ifs at * <;> subst hn hslot <;> omega
  generalize slot * ow = k at hle ⊢
  have hop : (outBase + BitVec.ofNat 64 k).toNat = outBase.toNat + k := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  intro r hr; unfold bboRange at hr; unfold bsRoundRange
  by_cases h11 : ri = 11
  · rw [if_pos h11] at hr ⊢
    by_cases ha : hasAct = true
    · rw [if_pos ha] at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          by rw [hop]; omega, by rw [hop]; subst h11; have := hle.1; simp at this; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩
    · rw [if_neg ha] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          by rw [hop]; omega, by rw [hop]; subst h11; have := hle.1; simp at this; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩
  · rw [if_neg h11] at hr ⊢
    by_cases ha : hasAct = true
    · rw [if_pos ha] at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          by rw [hop]; omega, by rw [hop]; have := hle.1; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
    · rw [if_neg ha] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          by rw [hop]; omega, by rw [hop]; have := hle.1; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩

-- ============================================================================
-- Phase 1: Round 11 (`13..38`, `+0x34` → `+0x9c`)
-- ============================================================================

private def bsR11PreBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 13).take 6
private def bsR11PostUBlk : List (BitVec 32) := (CODE_bgs_sign.drop 20).take 8
private def bsR11LoopABlk : List (BitVec 32) := (CODE_bgs_sign.drop 28).take 5
private def bsR11ActBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 33).take 1
private def bsR11LoopBBlk : List (BitVec 32) := (CODE_bgs_sign.drop 34).take 2
private def bsR11LoopCBlk : List (BitVec 32) := (CODE_bgs_sign.drop 37).take 2

shrincs_block bsR11PreSym   := symRun {} bsR11PreBlk   0x1000#64 10
shrincs_block bsR11PostUSym := symRun {} bsR11PostUBlk 0x1000#64 12
shrincs_block bsR11LoopASym := symRun {} bsR11LoopABlk 0x1000#64 8
shrincs_block bsR11ActSym   := symRun {} bsR11ActBlk   0x1000#64 4
shrincs_block bsR11LoopBSym := symRun {} bsR11LoopBBlk 0x1000#64 4
shrincs_block bsR11LoopCSym := symRun {} bsR11LoopCBlk 0x1000#64 4

private theorem bsIndepR11Pre   : allPcIndep bsR11PreBlk   = true := rfl
private theorem bsIndepR11PostU : allPcIndep bsR11PostUBlk = true := rfl
private theorem bsIndepR11LoopA : allPcIndep bsR11LoopABlk = true := rfl
private theorem bsIndepR11Act   : allPcIndep bsR11ActBlk   = true := rfl
private theorem bsIndepR11LoopB : allPcIndep bsR11LoopBBlk = true := rfl
private theorem bsIndepR11LoopC : allPcIndep bsR11LoopCBlk = true := rfl

private theorem bsPresR11Pre   : regFilePreserved [.x5, .x10, .x11, .x12] bsR11PreSym.res.st.regs = true := rfl
private theorem bsPresR11PostU : regFilePreserved [.x5, .x18, .x19, .x20, .x21] bsR11PostUSym.res.st.regs = true := rfl
private theorem bsPresR11LoopA : regFilePreserved [.x10, .x11, .x12, .x13] bsR11LoopASym.res.st.regs = true := rfl
private theorem bsPresR11Act   : regFilePreserved [.x13] bsR11ActSym.res.st.regs = true := rfl
private theorem bsPresR11LoopB : regFilePreserved [.x14] bsR11LoopBSym.res.st.regs = true := rfl
private theorem bsPresR11LoopC : regFilePreserved [.x20] bsR11LoopCSym.res.st.regs = true := rfl

private theorem bsMemR11Pre   : bsR11PreSym.res.st.mem   = [] := rfl
private theorem bsMemR11PostU : bsR11PostUSym.res.st.mem = [] := rfl
private theorem bsMemR11LoopA : bsR11LoopASym.res.st.mem = [] := rfl
private theorem bsMemR11Act   : bsR11ActSym.res.st.mem   = [] := rfl
private theorem bsMemR11LoopB : bsR11LoopBSym.res.st.mem = [] := rfl
private theorem bsMemR11LoopC : bsR11LoopCSym.res.st.mem = [] := rfl

private theorem bs_r11_loop_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' : Word)
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO) :
    ∀ (rem : Nat) (roots : List (Node × Node)) (gdAcc : Option Node) (edsAcc : List Node)
      (hrem : rem ≤ 256) (hlen : roots.length = 256 - rem) (s : MachineState),
      s.pc = SG_PC_bgs_sign + (if rem = 0 then 0x9c#64 else 0x70#64) →
      SkSeedInMem s skSeed →
      RodataAt s →
      DecodedHMsgAt s gd carry →
      BgsDigsInMem s (gd.roundDigits 11) 3 →
      PairArrayAt s ADDR_BGS_ROWA (256 - rem) roots.reverse →
      (gd.owner 11 < 256 - rem → ∃ g, gdAcc = some g ∧ NodeAt s ADDR_NARR g) →
      (gd.owner 11 < 256 - rem → NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 53)) 2 edsAcc) →
      s.getReg .x2  = sp' →
      s.getReg .x8  = ADDR_BGS_ROWA →
      s.getReg .x18 = BitVec.ofNat 64 (gd.owner 11) →
      s.getReg .x19 = BitVec.ofNat 64 (gd.leaf 11) →
      s.getReg .x20 = BitVec.ofNat 64 (256 - rem) →
      s.getReg .x21 = 256#64 →
      SimRun image s
        (bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11) [] (gd.roundDigits 11)
          rem roots gdAcc edsAcc)
        (rem * 4912)
        (fun t res c =>
          t.pc = SG_PC_bgs_sign + 0x9c#64 ∧
          RegsPreserved bsOwClob s t ∧
          MemEqOutside (bsRoundRange sp' ADDR_BGS_ROWA 11) s t ∧
          PairArrayAt t ADDR_BGS_ROWA 256 res.1 ∧
          (∃ g, res.2.1 = some g ∧ NodeAt t ADDR_NARR g) ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 53)) 2 res.2.2 ∧
          c.steps ≤ rem * 4912 ∧
          c.cycles ≤ rem * 27012) := by
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hpos : gd.posNat < 2 ^ 40 := by have := htPosToNat_lt gd.htPos; dsimp only [GoodDigest.posNat]; omega
  have how_op : gd.owner 11 < 256 := gd_owner_lt gd 11
  have hlf_op : gd.leaf 11 < 4 := by simpa [bgsRoundL] using gd_leaf_lt gd 11 (by decide)
  set base := SG_PC_bgs_sign
  intro rem
  induction rem with
  | zero =>
    intro roots gdAcc edsAcc _ hlen s hpc _ _ _ _ harr hgd heds _ _ _ _ _ _
    simp only [Nat.sub_zero, ↓reduceIte, Nat.zero_mul] at hpc hlen harr hgd heds ⊢
    exact (SimRun.of_steps_val (roots.reverse, gdAcc, edsAcc) (Steps.refl s)).conseq le_rfl (by
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, fun _ _ => rfl, fun _ _ => rfl, harr, hgd how_op, heds how_op, le_rfl, le_rfl⟩)
  | succ rem' ih =>
    intro roots gdAcc edsAcc hrem hlen s hpc hsk hro hdm hdigs harr hgd heds hsp h8 h18 h19 h20 h21
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    set ow := 256 - (rem' + 1)
    have how : ow < 256 := by omega
    set act : Option Nat := if ow = gd.owner 11 then some (gd.leaf 11) else none
    set outPtr : Word := ADDR_BGS_ROWA + BitVec.ofNat 64 (64 * ow)
    have hout_n : outPtr.toNat = 0xa0000 + 64 * ow := by
      dsimp only [outPtr, ADDR_BGS_ROWA]; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
    have hblkA := symRun_reloc bsR11LoopASym bsIndepR11LoopA (CodeAt.sub hc.bgsSign 28 5 (by decide)) s hpc (by trivial)
    set s1 := bsR11LoopASym.res.st.toState s (bsR11LoopASym.res.pc.eval s + ((base + 0x70#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := regsPreserved_of_sym bsPresR11LoopA s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemR11LoopA s _
    obtain ⟨stAct, cycAct, s2, hstAct, hstAct_le, hcycAct_le, hs2pc, hs2pr1, hs2m1, hs2_13⟩ :
        ∃ stAct cycAct s2, Steps image s1 stAct cycAct s2 ∧ stAct ≤ 1 ∧ cycAct ≤ 1 ∧
          s2.pc = base + 0x88#64 ∧ RegsPreserved [.x13] s1 s2 ∧ MemEqOutside [] s1 s2 ∧
          s2.getReg .x13 = optActiveWord act := by
      by_cases heq : ow = gd.owner 11
      · have hs1pc : s1.pc = base + 0x84#64 := by
          rw [SymState.toState_pc]; dsimp only [bsR11LoopASym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h20, h18, heq]; exact bne_self_eq_false _)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x70#64 0x1014#64 0x84#64 (by decide)
        have hblkAct := symRun_reloc bsR11ActSym bsIndepR11Act (CodeAt.sub hc.bgsSign 33 1 (by decide)) s1 hs1pc (by trivial)
        set s2 := bsR11ActSym.res.st.toState s1 (bsR11ActSym.res.pc.eval s1 + ((base + 0x84#64) - 0x1000#64))
        refine ⟨_, _, s2, hblkAct, by dsimp only [bsR11ActSym.res]; decide, by dsimp only [bsR11ActSym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bsR11ActSym.res, E.eval]; exact bv_reloc_off base 0x84#64 0x1004#64 0x88#64 (by decide),
          regsPreserved_of_sym bsPresR11Act s1 _, memEqOutside_of_sym_empty bsMemR11Act s1 _,
          by rw [SymState.toState_getReg]; dsimp only [bsR11ActSym.res, RegFile.get, E.eval]
             rw [hs1pr .x19 (by simp), h19, optActiveWord_ite, if_pos heq]⟩
      · have hne : BitVec.ofNat 64 ow ≠ BitVec.ofNat 64 (gd.owner 11) := fun h => heq (by
          have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
        refine ⟨0, 0, s1, Steps.refl s1, by omega, by omega,
          by rw [SymState.toState_pc]; dsimp only [bsR11LoopASym.res]
             rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h20, h18]; simp [hne])]
             dsimp only [E.eval]; exact bv_reloc_off base 0x70#64 0x1018#64 0x88#64 (by decide),
          fun _ _ => rfl, fun _ _ => rfl,
          by rw [SymState.toState_getReg]; dsimp only [bsR11LoopASym.res, RegFile.get, E.eval]
             rw [optActiveWord_ite, if_neg heq]⟩
    have hblkB := symRun_reloc bsR11LoopBSym bsIndepR11LoopB (CodeAt.sub hc.bgsSign 34 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := bsR11LoopBSym.res.st.toState s2 (bsR11LoopBSym.res.pc.eval s2 + ((base + 0x88#64) - 0x1000#64))
    have hs3pc : s3.pc = base + 0x90#64 := by
      rw [SymState.toState_pc]; dsimp only [bsR11LoopBSym.res, E.eval]
      exact bv_reloc_off base 0x88#64 0x1008#64 0x90#64 (by decide)
    have hs3pr2 : RegsPreserved [.x14] s2 s3 := regsPreserved_of_sym bsPresR11LoopB s2 _
    have hs3m2 : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bsMemR11LoopB s2 _
    have hjal := bs_jal hc.bgsSign 36 0xaedff0ef#32 0x1ffaec#21 rfl rfl s3 hs3pc
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1ffaec#21)
    have hs4pc : s4.pc = SG_PC_bgs_build_owner := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
    have hs4_ra : s4.getReg .x1 = base + 0x94#64 := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
    have hs4pr : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] s s4 := by
      intro r hr
      have hr' : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.1.symm]
      exact (hs3pr2 r (by simp [hr'.2.2.2.2.2])).trans ((hs2pr1 r (by simp [hr'.2.2.2.2.1])).trans
        (hs1pr r (by simp [hr'.2.1, hr'.2.2.1, hr'.2.2.2.1, hr'.2.2.2.2.1])))
    have hs4m : MemEqOutside [] s s4 :=
      (hs1m.trans hs2m1).trans (hs3m2.trans (fun _ _ => by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]))
    have hpre_st := ((hblkA.trans hstAct).trans hblkB).trans hjal
    have hbbo := bgsBuildOwner_spec hc.toBgsOwnerCode skSeed gd.posNat 11 ow [] act (gd.roundDigits 11)
      0#64 outPtr sp' hpos (by decide) how
      (fun al hal => by dsimp only [act] at hal; split_ifs at hal; simp at hal; subst hal; simpa [bgsRoundL] using hlf_op)
      (gd_roundDigits_le gd 11 (by decide)) (fun h => by omega)
      (by rw [hout_n]; omega) (by rw [if_neg (by decide), hout_n]; omega)
      hsp8 hspLo hspHi s4 hs4pc
      (hro.of_memEqOutside hs4m (by simp))
      (hsk.of_memEqOutside hs4m (by simp) (by simp))
      ((hs4m ADDR_POS (by simp)).trans hdm.1)
      (fun h => by omega)
      (fun _ => hdigs.of_memEqOutside (by decide) hs4m (by simp))
      ((hs4pr .x2 (by decide)).trans hsp)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x10 (by simp), hs2pr1 .x10 (by simp), SymState.toState_getReg]; rfl)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x11 (by simp), hs2pr1 .x11 (by simp), SymState.toState_getReg]
          dsimp only [bsR11LoopASym.res, RegFile.get, E.eval]; exact h20)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x12 (by simp), hs2pr1 .x12 (by simp), SymState.toState_getReg]; rfl)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x13 (by simp)]; exact hs2_13)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsR11LoopBSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_6, hs2pr1 .x8 (by simp), hs1pr .x8 (by simp), h8,
              hs2pr1 .x20 (by simp), hs1pr .x20 (by simp), h20]
          exact bv_outptr6_eq ADDR_BGS_ROWA ow how)
    have hrun1 := SimRun.steps_then hpre_st hbbo
    have hbind := hrun1.bind
      (ideal₂ := fun rO =>
        bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11) [] (gd.roundDigits 11)
          rem' (rO.1 :: roots) (if ow = gd.owner 11 then rO.2.1 else gdAcc) (if ow = gd.owner 11 then rO.2.2 else edsAcc))
      (m₂ := 2 + rem' * 4912)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x9c#64 ∧
        RegsPreserved bsOwClob s t ∧
        MemEqOutside (bsRoundRange sp' ADDR_BGS_ROWA 11) s t ∧
        PairArrayAt t ADDR_BGS_ROWA 256 res.1 ∧
        (∃ g, res.2.1 = some g ∧ NodeAt t ADDR_NARR g) ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 53)) 2 res.2.2 ∧
        c2.steps ≤ 2 + rem' * 4912 ∧
        c2.cycles ≤ 2 + rem' * 27012)
      (fun s5 rO _ hP5 _ => by
        obtain ⟨c5', ⟨hs5pc, hs5pr4, _, hs5m4, hs5out, hs5g, hs5ed, _, _⟩, _, rfl⟩ := hP5
        have hs5pc' : s5.pc = base + 0x94#64 := by rw [hs5pc, hs4_ra]; decide
        have hs5pr : RegsPreserved bsOwClob s s5 :=
          (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))
        have hs5m_bbo : MemEqOutside (bboRange sp' outPtr 11 act.isSome) s s5 :=
          (sgMemEq_nil_weaken hs4m).trans hs5m4
        have hs5m_rnd : MemEqOutside (bsRoundRange sp' ADDR_BGS_ROWA 11) s s5 :=
          hs5m_bbo.sgWeaken (bboRange_sub_bsRoundRange sp' ADDR_BGS_ROWA 11 ow 256 64 act.isSome rfl rfl how (by decide))
        have hblkC := symRun_reloc bsR11LoopCSym bsIndepR11LoopC (CodeAt.sub hc.bgsSign 37 2 (by decide)) s5 hs5pc' (by trivial)
        set s6 := bsR11LoopCSym.res.st.toState s5 (bsR11LoopCSym.res.pc.eval s5 + ((base + 0x94#64) - 0x1000#64))
        have hs6pr5 : RegsPreserved [.x20] s5 s6 := regsPreserved_of_sym bsPresR11LoopC s5 _
        have hs6m5 : MemEqOutside [] s5 s6 := memEqOutside_of_sym_empty bsMemR11LoopC s5 _
        have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 ow := (hs5pr4 .x20 (by decide)).trans ((hs4pr .x20 (by decide)).trans h20)
        have hs5_21 : s5.getReg .x21 = 256#64 := (hs5pr4 .x21 (by decide)).trans ((hs4pr .x21 (by decide)).trans h21)
        have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (256 - rem') := by
          rw [SymState.toState_getReg]; dsimp only [bsR11LoopCSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs5_20]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
            bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hs6pc : s6.pc = base + (if rem' = 0 then 0x9c#64 else 0x70#64) := by
          rw [SymState.toState_pc]; dsimp only [bsR11LoopCSym.res]
          by_cases hr0 : rem' = 0
          · rw [if_pos hr0, sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_20, hs5_21]
              have : (BitVec.ofNat 64 ow + 1#64).toNat = 256 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x94#64 0x1008#64 0x9c#64 (by decide)
          · rw [if_neg hr0, sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_20, hs5_21]
              have : (BitVec.ofNat 64 ow + 1#64).toNat = ow + 1 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x94#64 0x0fdc#64 0x70#64 (by decide)
        have hs6m_rnd : MemEqOutside (bsRoundRange sp' ADDR_BGS_ROWA 11) s s6 :=
          hs5m_rnd.trans (sgMemEq_nil_weaken hs6m5)
        have hs6m_bbo : MemEqOutside (bboRange sp' outPtr 11 act.isSome) s s6 :=
          hs5m_bbo.trans (sgMemEq_nil_weaken hs6m5)
        have hs6pr : RegsPreserved bsOwClob s s6 := hs5pr.sgComp (hs6pr5.sgWeaken (by decide))
        have hs6arr : PairArrayAt s6 ADDR_BGS_ROWA (256 - rem') (rO.1 :: roots).reverse := by
          rw [List.reverse_cons, show 256 - rem' = ow + 1 by omega]
          have harr_old : PairArrayAt s6 ADDR_BGS_ROWA ow roots.reverse :=
            harr.of_memEqOutside hs6m_bbo (by simp [ADDR_BGS_ROWA, MEMORY_BYTES]; omega)
              (fun r hr => by
                unfold bboRange bboOutLen at hr; simp only [show ¬(11 = 0) by decide, ↓reduceIte] at hr
                split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega)
                · rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
          exact harr_old.snoc (hs5out.1.of_memEqOutside hs6m5 (by simp) (by simp) (by simp))
            ((hs5out.2 (by decide)).of_memEqOutside hs6m5 (by simp) (by simp) (by simp))
        have hs6gd : gd.owner 11 < 256 - rem' →
            ∃ g, (if ow = gd.owner 11 then rO.2.1 else gdAcc) = some g ∧ NodeAt s6 ADDR_NARR g := by
          intro hlt
          by_cases heq : ow = gd.owner 11
          · rw [if_pos heq]
            obtain ⟨g, hg, hnd⟩ := hs5g rfl (by dsimp only [act]; rw [if_pos heq]; rfl)
            exact ⟨g, hg, hnd.of_memEqOutside hs6m5 (by simp) (by simp) (by simp)⟩
          · rw [if_neg heq]
            obtain ⟨g, hg, hnd⟩ := hgd (by omega)
            have haF : act.isSome = false := by dsimp only [act]; rw [if_neg heq]; rfl
            exact ⟨g, hg, hnd.of_memEqOutside hs6m_bbo
              (fun r hr => by unfold bboRange at hr; rw [haF] at hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
              (fun r hr => by unfold bboRange at hr; rw [haF] at hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
              (fun r hr => by unfold bboRange at hr; rw [haF] at hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))⟩
        have hs6eds : gd.owner 11 < 256 - rem' →
            NodeArrayAt s6 (ADDR_NARR + BitVec.ofNat 64 (32 * 53)) 2 (if ow = gd.owner 11 then rO.2.2 else edsAcc) := by
          intro hlt
          by_cases heq : ow = gd.owner 11
          · rw [if_pos heq]
            exact (hs5ed (by dsimp only [act]; rw [if_pos heq]; rfl)).of_memEqOutside hs6m5 (by decide) (by simp)
          · rw [if_neg heq]
            have haF : act.isSome = false := by dsimp only [act]; rw [if_neg heq]; rfl
            exact (heds (by omega)).of_memEqOutside hs6m_bbo (by decide)
              (fun r hr => by unfold bboRange at hr; rw [haF] at hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
        have hrec := ih (rO.1 :: roots) (if ow = gd.owner 11 then rO.2.1 else gdAcc)
          (if ow = gd.owner 11 then rO.2.2 else edsAcc) (by omega) (by simp [hlen]; omega) s6 hs6pc
          (hsk.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
            (fun r hr => by unfold bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega)))
          (hro.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega)))
          (hdm.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega)))
          (hdigs.of_memEqOutside (by decide) hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega)))
          hs6arr hs6gd hs6eds
          ((hs6pr .x2 (by decide)).trans hsp) ((hs6pr .x8 (by decide)).trans h8)
          ((hs6pr .x18 (by decide)).trans h18) ((hs6pr .x19 (by decide)).trans h19)
          hs6_20 ((hs6pr .x21 (by decide)).trans h21)
        exact (SimRun.steps_then hblkC hrec).conseq (by dsimp only [bsR11LoopCSym.res]; omega) (by
          rintro t res c ⟨c', ⟨htpc, htpr, htm, htarr, htgd, hted, hst', hcyc'⟩, _, rfl⟩ _
          exact ⟨htpc, hs6pr.sgComp htpr, hs6m_rnd.trans htm, htarr, htgd, hted,
            by dsimp only [ExecCost.add, bsR11LoopCSym.res] at *; omega,
            by dsimp only [ExecCost.add, bsR11LoopCSym.res] at *; omega⟩))
    refine hbind.conseq (m₂ := (rem' + 1) * 4912)
      (by simp only [bsR11LoopASym.res, bsR11LoopBSym.res, bboMaxSteps, ↓reduceIte]; omega) ?_
    rintro t res c ⟨_, rO, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
      ⟨htpc, htpr, htm, htarr, htgd, hted, hst2, hcyc2⟩, _, rfl⟩ _
    exact ⟨htpc, htpr, htm, htarr, htgd, hted,
      by simp only [ExecCost.add, bsR11LoopASym.res, bsR11LoopBSym.res, bboMaxSteps, ↓reduceIte] at *; omega,
      by simp only [ExecCost.add, bsR11LoopASym.res, bsR11LoopBSym.res, bboMaxCycles, ↓reduceIte] at *; omega⟩

/-- Full round 11 (`13..38`, `+0x34` → `+0x9c`): calls `unrank_cw(2, rk11)` then `256` owners → `ROWA`. -/
theorem bs_r11_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' : Word)
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign + 0x34#64)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdm : DecodedHMsgAt s gd carry)
    (hsp : s.getReg .x2 = sp') (h8 : s.getReg .x8 = ADDR_BGS_ROWA) :
    SimRun image s
      (bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11) [] (gd.roundDigits 11) 256 [] none [])
      1258300
      (fun t res c =>
        t.pc = SG_PC_bgs_sign + 0x9c#64 ∧
        RegsPreserved bsRoundClob s t ∧
        MemEqOutside (bsRoundFullRange sp' ADDR_BGS_ROWA 11) s t ∧
        PairArrayAt t ADDR_BGS_ROWA 256 res.1 ∧
        (∃ g, res.2.1 = some g ∧ NodeAt t ADDR_NARR g) ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 53)) 2 res.2.2 ∧
        c.steps ≤ 1258300 ∧
        c.cycles ≤ 6920000) := by
  set base := SG_PC_bgs_sign
  have hblk0 := symRun_reloc bsR11PreSym bsIndepR11Pre (CodeAt.sub hc.bgsSign 13 6 (by decide)) s hpc (by trivial)
  set s1 := bsR11PreSym.res.st.toState s (bsR11PreSym.res.pc.eval s + ((base + 0x34#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x4c#64 := by
    rw [SymState.toState_pc]; dsimp only [bsR11PreSym.res, E.eval]
    exact bv_reloc_off base 0x34#64 0x1018#64 0x4c#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := regsPreserved_of_sym bsPresR11Pre s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemR11Pre s _
  have hjal := bs_jal hc.bgsSign 19 0x525000ef#32 0x000d24#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x000d24#21)
  have hs2pc : s2.pc = SG_PC_cw_wsearch := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x50#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2m : MemEqOutside [] s s2 :=
    hs1m.trans (fun _ _ => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
  obtain ⟨stU, cycU, s3, hstU, hcycU, hs3pc, hs3pr2, hs3m2, hs3digs⟩ :=
    wUnrankCw_spec_SG (outPtr := ADDR_BGS_DIGS) hc 2 (gd.rank 11) (by decide)
      (by simpa [bgsShapeIdx] using gd_rank_lt gd 11 (by decide))
      (by decide) (by decide) s2 hs2pc (hro.of_memEqOutside hs2m (by simp))
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; rfl)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsR11PreSym.res, RegFile.get, E.eval, Addr.eval]
          simpa [ADDR_BGS_RK] using hdm.2.2.2.2.2.2 11 (by decide))
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; rfl)
  have hstU_le : stU ≤ 700 := le_trans (steps_le_cycles hstU) hcycU
  have hs3pc' : s3.pc = base + 0x50#64 := by rw [hs3pc, hs2_ra]; decide
  have hs3m_d : MemEqOutside [(0x1240, 0x1260)] s s3 :=
    (sgMemEq_nil_weaken hs2m).trans (hs3m2.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩))
  have hs3dm : DecodedHMsgAt s3 gd carry := hdm.of_memEqOutside hs3m_d (by intro r hr; simp at hr; subst hr; right; decide)
  have hblkP := symRun_reloc bsR11PostUSym bsIndepR11PostU (CodeAt.sub hc.bgsSign 20 8 (by decide)) s3 hs3pc' (by trivial)
  set s4 := bsR11PostUSym.res.st.toState s3 (bsR11PostUSym.res.pc.eval s3 + ((base + 0x50#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x70#64 := by
    rw [SymState.toState_pc]; dsimp only [bsR11PostUSym.res, E.eval]
    exact bv_reloc_off base 0x50#64 0x1020#64 0x70#64 (by decide)
  have hs4pr3 : RegsPreserved [.x5, .x18, .x19, .x20, .x21] s3 s4 := regsPreserved_of_sym bsPresR11PostU s3 _
  have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bsMemR11PostU s3 _
  have hs4m_d : MemEqOutside [(0x1240, 0x1260)] s s4 := hs3m_d.trans (sgMemEq_nil_weaken hs4m3)
  have hs4pr : RegsPreserved bsRoundClob s s4 := by
    intro r hr
    have hnot1 : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 := by
      simp only [bsRoundClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; tauto
    have hnotU : r ∉ unrankCwClob := by revert hr; cases r <;> decide
    rw [hs4pr3 r (by simp [hnot1]), hs3pr2 r hnotU]
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hnot1.1.symm]
    exact hs1pr r (by simp [hnot1])
  have hs4digs : BgsDigsInMem s4 (gd.roundDigits 11) 3 := by
    refine ⟨by change (unrankRec shapeL 0 BGS_EL (BgsCode.idxL gd.rk11.val)).length = 3
               unfold unrankRec; simp [shapeL]; unfold unrankRec; simp [shapeL]
               unfold unrankRec; simp [shapeL]; unfold unrankRec; simp [shapeL],
            fun d hd => by rw [hs4m3 _ (by simp)]; have h := hs3digs d hd
                           have heq : unrankRec (bgsShapeOf 2) 0 (bgsShapeOf 2).E (wIdx 2 (gd.rank 11)) = gd.roundDigits 11 :=
                             gd_roundDigits_eq gd 11 (by decide)
                           rwa [heq] at h⟩
  have hloop := bs_r11_loop_spec hc skSeed gd carry sp' hsp8 hspLo hspHi 256 [] none [] le_rfl rfl s4 hs4pc
    (hsk.of_memEqOutside hs4m_d (by intro r hr; simp at hr; subst hr; left; omega) (by intro r hr; simp at hr; subst hr; left; omega))
    (hro.of_memEqOutside hs4m_d (by intro r hr; simp at hr; subst hr; decide))
    (hs3dm.of_memEqOutside hs4m3 (by simp)) hs4digs (pairArrayAt_nil s4 ADDR_BGS_ROWA)
    (fun h => by omega) (fun h => by omega)
    ((hs4pr .x2 (by decide)).trans hsp) ((hs4pr .x8 (by decide)).trans h8)
    (by rw [SymState.toState_getReg]; dsimp only [bsR11PostUSym.res, RegFile.get, E.eval, Addr.eval]
        simpa [ADDR_OWNERS] using hs3dm.2.2.2.2.2.1 11 (by decide))
    (by rw [SymState.toState_getReg]; dsimp only [bsR11PostUSym.res, RegFile.get, E.eval, Addr.eval]
        simpa [ADDR_LEAVES] using hs3dm.2.2.2.2.1 11 (by decide))
    (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl)
  exact (SimRun.steps_then (((hblk0.trans hjal).trans hstU).trans hblkP) hloop).conseq
    (by dsimp only [bsR11PreSym.res, bsR11PostUSym.res]; omega) (by
      rintro t res c ⟨c', ⟨htpc, htpr, htm, htarr, htgd, hted, hst', hcyc'⟩, _, rfl⟩ _
      exact ⟨htpc, hs4pr.sgComp (htpr.sgWeaken (by decide)),
        (hs4m_d.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
          (htm.sgWeaken (by intro r hr; exact ⟨_, List.mem_cons_of_mem _ hr, le_rfl, le_rfl⟩)),
        htarr, htgd, hted,
        by dsimp only [ExecCost.add, bsR11PreSym.res, bsR11PostUSym.res] at *; omega,
        by dsimp only [ExecCost.add, bsR11PreSym.res, bsR11PostUSym.res] at *; omega⟩)

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
