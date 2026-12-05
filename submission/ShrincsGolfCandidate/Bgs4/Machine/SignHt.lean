import ShrincsGolfCandidate.Bgs4.Machine.SignHtPre

/-!
# Wave 9B (`S = 2,888 B`) signer: the hypertree phase of `_start` (`SignHt.lean`)

Composes `SignHtPre` (`htPre`, `hwSearch`, `htTree`, `htTail`) with `SignUnrankWots.wotsUnrank_spec_sign`
inside `hwOk` (`sign_hwots_ok`, `[324..344)`), proving `htLayer`, `htLoop`, and `ht_spec`
(lockstep simulation of `Scheme.signHtLoopE (skSeedOf sk) l3Cache D_LAYERS pos cur [] [] [] []`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignUnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Leaf
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignHtPre
open ShrincsGolfCandidate.Bgs4.Machine.SignBgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. `sign_hwots_ok` (`[324..344)`): `wots_unrank` once on hit, save `step1Idx` & `ctr`, load `OB/AB`, branch `gp == 3` -/

def okUnrClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31]

def okFullMem (l : Nat) : List (Nat × Nat) :=
  [(0x1300, 0x1318), (0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388), (SIGN_SEL_LO - 96, SIGN_SEL_LO)]

theorem staticFree_okFullMem (l : Nat) (hl : l < 4) : ∀ r ∈ okFullMem l, StaticFree r := by
  intro r hr
  simp only [okFullMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> (simp only [StaticFree, SIGN_SEL_LO]; omega)

theorem hwOk (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (l ctr : Nat) (v : WotsDigits)
    (hl : l < 4) (hv : wotsValidX l v) (s : MachineState)
    (hpc : s.pc = 0x1510#64) (hstat : SignStatic sk msg l3Cache s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (rankWots l v % 2 ^ 64))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (rankWots l v / 2 ^ 64)) :
    ∃ k c u, k ≤ 20 + wotsUnrankMaxCycles l ∧ c ≤ 20 + wotsUnrankMaxCycles l ∧
      Steps signImage s k c u ∧
      u.pc = (if l < 3 then 0x1560#64 else 0x1568#64) ∧
      u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      u.getReg .x9 = BitVec.ofNat 64 l ∧
      u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      RegsPreserved okUnrClob s u ∧ MemEqOutside (okFullMem l) s u ∧
      u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 (step1Idx l v) ∧
      u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr ∧
      (∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  have hrank : rankWots l v < N_HTX l := rankWots_lt hv
  have hunr : unrankWots l (rankWots l v) = v := unrankWots_rankWots hv
  -- 1. `[324..326)`: `addi a0, gp, 0; addi a2, a3, 0`
  have hst0 := symRun_reloc tSymOk0 tIndepOk0 tcOk0 s hpc trivial
  set s0 := tSymOk0.res.st.toState s (tSymOk0.res.pc.eval s + (0x1510#64 - 0x1000#64))
  have hpc0 : s0.pc = 0x1518#64 := by simp only [s0, SymState.toState_pc, tSymOk0.res, E.eval]; decide
  have hregs0 : RegsPreserved [.x10, .x12] s s0 := SymState.regsPreserved tPresOk0 s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilOk0 s _
  -- 2. `[326]`: `call wots_unrank`
  have hj : Steps signImage s0 1 1 ((s0.setReg .x1 0x151c#64).setPC AutoLayout.SG_PC_wots_unrank) :=
    Steps.of_jal_ra_code tcUnr 0 _ _ rfl rfl _ _ rfl (by decide) s0 (by rw [hpc0]; rfl)
  set s0j := (s0.setReg .x1 0x151c#64).setPC AutoLayout.SG_PC_wots_unrank
  have hs0jm : ∀ a, s0j.getMem a = s.getMem a := fun a => by
    simp only [s0j, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0]
  have hs0jr : ∀ rg, rg ≠ .x1 → s0j.getReg rg = s0.getReg rg := fun rg h => by
    simp only [s0j, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  have hsp0j : s0j.getReg .x2 = SIGN_SEL_BASE := by
    rw [hs0jr .x2 (by decide), hregs0 .x2 (by decide), hstat.sp]
  have hdp0j : WotsDpTableAt (wotsGrpOfLayer l) s0j := by
    unfold wotsGrpOfLayer
    split_ifs
    · exact hstat.wdp0.of_getMem_eq fun a _ _ => hs0jm a
    · exact hstat.wdp1.of_getMem_eq fun a _ _ => hs0jm a
  have hpar := hstat.ht l hl; simp only at hpar
  obtain ⟨kU, cU, sU, hkU, hcU, hstU, hpcU, hsU_a0, hregsU, hmemU, hdigU⟩ :=
    wotsUnrank_spec_sign l (rankWots l v) hl hrank s0j rfl hdp0j
      (by rw [hsp0j]; unfold SpWotsUnrankOk; decide)
      (by rw [hs0jm]; exact hpar.2.2.2.2.1)
      (by rw [hs0jm]; exact hpar.2.2.2.2.2.1)
      (by rw [hs0jr .x10 (by decide)]; simp [s0, tSymOk0.res, RegFile.get, E.eval, hx3])
      (by rw [hs0jr .x11 (by decide), hregs0 .x11 (by decide), hx11])
      (by rw [hs0jr .x12 (by decide)]; simp [s0, tSymOk0.res, RegFile.get, E.eval, hx13])
  rw [hunr] at hsU_a0 hdigU
  have hpcU' : sU.pc = 0x151c#64 := by
    rw [hpcU]; simp only [s0j, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have r0j : RegsPreserved [.x1, .x10, .x12] s s0j :=
    hregs0.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s0 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
      (by decide) (by decide)
  have rU : RegsPreserved (.x1 :: wotsUnrankClob) s sU := r0j.trans hregsU (by decide) (by decide)
  have hmU : MemEqOutside [(0x1300, 0x1318), (SIGN_SEL_LO - 96, SIGN_SEL_LO)] s sU := fun a ha => by
    rw [hmemU a (by rw [hsp0j, SIGN_SEL_BASE_toNat]; exact ha), hs0jm]
  have hsU_x3 : sU.getReg .x3 = BitVec.ofNat 64 l := (rU .x3 (by decide)).trans hx3
  have hsU_x8 : sU.getReg .x8 = BitVec.ofNat 64 ctr := (rU .x8 (by decide)).trans hx8
  -- 3. `[327..335)`: store `step1Idx` at `0x1380` and `ctr` at `0x1358 + 8 * l`
  have hobl1 : tSymOk1.res.obligs sU := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsU_x3, sh3]; decide)
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 sU hpcU' hobl1
  set s1 := tSymOk1.res.st.toState sU (tSymOk1.res.pc.eval sU + (0x151c#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x153c#64 := by simp only [s1, SymState.toState_pc, tSymOk1.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6] sU s1 := SymState.regsPreserved tPresOk1 sU _
  have haddr : BitVec.ofNat 64 l <<< 3 + 4952#64 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    interval_cases l <;> decide
  have hmA : s1.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsU_x3, sh3,
      haddr, ↓reduceIte, hsU_x8]
  have hmB : s1.getMem 4992#64 = BitVec.ofNat 64 (step1Idx l v) := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsU_x3, sh3,
      haddr, ctrs48_ne l hl, ↓reduceIte, hsU_a0]
  have hmem1 : MemEqOutside (okMem l) sU s1 := by
    intro a ha
    have h0 := ha (0x1358 + 8 * l, 0x1360 + 8 * l) (by simp [okMem])
    have h1 := ha (0x1380, 0x1388) (by simp [okMem])
    have hne1 : a ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
      intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    have hne2 : a ≠ 4992#64 := by intro heq; rw [heq] at h1; simp at h1
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsU_x3, sh3,
      haddr, hne1, hne2, ↓reduceIte]
  have hm_s_s1 : MemEqOutside (okFullMem l) s s1 := fun a ha => by
    rw [hmem1 a (fun r hr => by simp [okMem] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [okFullMem])),
      hmU a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [okFullMem]))]
  have hstat1 : SignStatic sk msg l3Cache s1 :=
    hstat.of_memEqOutside ((hregs1 .x2 (by decide)).trans (rU .x2 (by decide))) hm_s_s1 (staticFree_okFullMem l hl)
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hsU_x3
  -- 4. `[335..344)`: load `OB_l`, `AB_l`, set `s1 = gp`, `beq gp, 3, sh_do_l3`
  obtain ⟨_, _, _, _, mOB, mAB, _, _⟩ := htp_mem s1 l hl hstat1.ht
  have hobl2 : tSymOk2.res.obligs s1 := by
    simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_x3, sh7]
    exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
  have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 s1 hpc1 hobl2
  set u := tSymOk2.res.st.toState s1 (tSymOk2.res.pc.eval s1 + (0x153c#64 - 0x1000#64))
  have hregs2 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s1 u := SymState.regsPreserved tPresOk2 s1 _
  have hmem2 : ∀ a, u.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilOk2 s1 _
  have hstAll : Steps signImage s (2 + 1 + kU + 8 + 9) (2 + 1 + cU + 8 + 9) u :=
    Steps.of_eq (((hst0.trans hj).trans hstU).trans (hst1.trans hst2))
      (by simp [tSymOk0.res, tSymOk1.res, tSymOk2.res])
      (by simp [tSymOk0.res, tSymOk1.res, tSymOk2.res])
  refine ⟨2 + 1 + kU + 8 + 9, 2 + 1 + cU + 8 + 9, u, by omega, by omega, hstAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [u, SymState.toState_pc, tSymOk2.res, E.eval, CmpOp.eval, hs1_x3]; decide)
  · simp only [u, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hs1_x3, sh7, mAB]
  · simp [u, tSymOk2.res, RegFile.get, E.eval, hs1_x3]
  · simp only [u, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hs1_x3, sh7, mOB]
  · exact (rU.trans hregs1 (by decide) (by decide)).trans hregs2 (fun _ h => h) (by decide)
  · intro a ha; rw [hmem2, hm_s_s1 a ha]
  · rw [hmem2, show ADDR_CTRS + 48#64 = 4992#64 by decide, hmB]
  · rw [hmem2, hmA]
  · intro i hi
    have h1 : u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = sU.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
      apply getByte_of_getMem
      rw [hmem2]
      apply hmem1
      intro r hr
      have hal : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat ≤ (ADDR_DIGITS + BitVec.ofNat 64 i).toNat := by
        simp only [alignToDword, BitVec.toNat_and]; exact Nat.and_le_left
      have hL24 : htL l ≤ 24 := htL_le_24 l
      have hd := digits_toNat i (lt_of_lt_of_le hi (ht_cfg l hl).2.2.2.1)
      simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (left; dsimp only; omega)
    rw [h1, hdigU i hi, BitVec.toNat_ofNat]
    have hlt : (v ⟨i, lt_of_lt_of_le hi (htL_le_24 l)⟩).val < 256 := by
      have := (v ⟨i, lt_of_lt_of_le hi (htL_le_24 l)⟩).isLt; omega
    rw [Nat.mod_eq_of_lt hlt]; unfold wotsNat; simp [lt_of_lt_of_le hi (htL_le_24 l)]

/-! ### 2. One complete HT layer (`htLayerM`) -/

def layerMem (l : Nat) : List (Nat × Nat) :=
  hwMem ++ (0x1008, 0x1040) :: okFullMem l ++ treeMem l

def LAYER_STEPS (l : Nat) : Nat :=
  55053 + (17 + CHC_MAX_STEPS) * htMaxCtr l + (20 + wotsUnrankMaxCycles l) + htTreeMaxSteps l + 4

def LAYER_CYCLES (l : Nat) : Nat :=
  320056 + (17 + CHC_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l +
    (20 + wotsUnrankMaxCycles l) + htTreeMaxCycles l + 4

/-- Registers clobbered across one HT layer (preserves `x2 = sp` and `x0`). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x26, .x27, .x28, .x29, .x30, .x31]

/-- Postcondition of `htLayer` on a successful layer `l`. -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x13e0#64 else 0x157c#64) ∧
  t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
  (l + 1 < 4 → SignBuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < htMaxCtr l ∧
  t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (8 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (13 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, SignSigCodec.NarrAtSign t (141 + htAuthBase l + h) ((htAuthStrip l r.2.1).getD h 0))

theorem memEq_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutside (layerMem l) s t :=
  fun a ha => h a (fun x hx => ha x (hsub x hx))

theorem preMem_sub_layer (l : Nat) : ∀ x ∈ preMem, ∃ y ∈ layerMem l, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [layerMem, hwMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [layerMem, treeMem], le_rfl, by omega⟩
  · exact ⟨(SIGN_SEL_LO - 96, SIGN_SEL_LO), by simp [layerMem, okFullMem], by unfold SIGN_SEL_LO; omega, le_rfl⟩

theorem htLayer (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree)
    (pos l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l) (s : MachineState)
    (hpc : s.pc = 0x13e0#64) (hstat : SignStatic sk msg l3Cache s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : SignBuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerM (skSeedOf sk) l3Cache l remPos cur) (LAYER_STEPS l)
      (fun t o c =>
        c.steps ≤ LAYER_STEPS l ∧ c.cycles ≤ LAYER_CYCLES l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = AutoLayout.SG_PC_memo_reject ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
            t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  have hrp_lt : remPos < 2 ^ 37 := by
    rw [hrp]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hpos posLimit_le)
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  have hleaf4 : remPos % 2 ^ htHeight l < 4096 :=
    lt_of_lt_of_le hleaf (by interval_cases l <;> decide)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have htree3 : l = 3 → remPos / 2 ^ htHeight l = 0 := by
    intro hl3; subst hl3; rw [hrp]
    unfold POS_LIMIT HT_INST at hpos
    simp only [htBitOffset, htHeight, htN] at hpos ⊢; omega
  have hP := htPre sk msg l3Cache l remPos cur hl hrp_lt s hpc hstat hx3 hx4 hch
  unfold htLayerM
  refine (SimRun.bind hP (m₂ := (17 + CHC_MAX_STEPS) * htMaxCtr l + (20 + wotsUnrankMaxCycles l) + htTreeMaxSteps l + 4)
    (P₂ := fun _ _ _ t o c =>
      c.steps ≤ (17 + CHC_MAX_STEPS) * htMaxCtr l + (20 + wotsUnrankMaxCycles l) + htTreeMaxSteps l + 4 ∧
      c.cycles ≤ (17 + CHC_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l +
        (20 + wotsUnrankMaxCycles l) + htTreeMaxCycles l + 4 ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = AutoLayout.SG_PC_memo_reject ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
          t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun u1 sibNd c₀ hP0 _ => ?_)).conseq (by unfold LAYER_STEPS; omega) ?_
  · obtain ⟨_, _, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x22, h1x26, h1x27, h1tail⟩ := hP0
    have hstat1 : SignStatic sk msg l3Cache u1 :=
      hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 staticFree_preMem
    have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
    have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
    have hmax1 : 1 ≤ htMaxCtr l := by interval_cases l <;> decide
    have hS := hwSearch sk msg l3Cache l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
      (auth0Carry l sibNd) cur hl hleaf4 (auth0Carry_lt l sibNd)
      (htMaxCtr l) 0 u1 hmax1 (by omega) hpc1 hstat1 h1x3 h1x8 h1x9 h1x21 h1x22 h1tail
    refine (SimRun.bind hS (m₂ := (20 + wotsUnrankMaxCycles l) + htTreeMaxSteps l + 4)
      (P₂ := fun _ _ _ t o c =>
        c.steps ≤ (20 + wotsUnrankMaxCycles l) + htTreeMaxSteps l + 4 ∧
        c.cycles ≤ (20 + wotsUnrankMaxCycles l) + htTreeMaxCycles l + 4 ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = AutoLayout.SG_PC_memo_reject ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
            t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t)
      (fun t found c₁ hP1 _ => ?_)).conseq (by omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hmT⟩ := hP1
      have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
      have hmem_sT : MemEqOutside (layerMem l) s t :=
        (SignBgsOwnerBase.memEq_sub hmem1 (preMem_sub_layer l)).trans
          (memEq_layer hmemT (by intro x hx; simp [layerMem, hx]))
      have htx3 : t.getReg .x3 = BitVec.ofNat 64 l := (hregsT .x3 (by decide)).trans h1x3
      have htx4 : t.getReg .x4 = BitVec.ofNat 64 remPos := (hregsT .x4 (by decide)).trans h1x4
      rcases found with _ | ⟨ctr, v⟩
      · refine (SimRun.of_steps_val none (Steps.refl t)).conseq (by omega) ?_
        rintro u o c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregs_sT, hmem_sT, hmT, htx3, htx4⟩
      · obtain ⟨hctr, hpcT, htx8, hv, htx11, htx13⟩ := hmT
        have hstatT : SignStatic sk msg l3Cache t :=
          hstat1.of_memEqOutside (hregsT .x2 (by decide)) hmemT staticFree_hwMem
        obtain ⟨k2, c2, u2, hk2, hc2, hst2, hpc2, hu2x8, hu2x9, hu2x21, hregs2, hmem2, hu2sI, hu2ctr, hdig2⟩ :=
          hwOk sk msg l3Cache l ctr v hl hv t hpcT hstatT htx3 htx8 htx11 htx13
        have hstat2 : SignStatic sk msg l3Cache u2 :=
          hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okFullMem l hl)
        have hk : ∀ r, r ∉ okUnrClob → r ∉ hwClob → u2.getReg r = u1.getReg r := fun r h2 h1 =>
          (hregs2 r h2).trans (hregsT r h1)
        have hT := SignHtPre.htTree sk msg l3Cache l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v
          hl hleaf hpres rfl hv u2 hpc2 hstat2 hu2x8 hu2x9
          ((hk .x18 (by decide) (by decide)).trans h1x18) ((hk .x19 (by decide) (by decide)).trans h1x19)
          ((hk .x20 (by decide) (by decide)).trans h1x20) hu2x21
          ((hk .x26 (by decide) (by decide)).trans h1x26) ((hk .x27 (by decide) (by decide)).trans h1x27)
          hu2sI hdig2 htree3
        refine (SimRun.steps_then hst2 (SimRun.bind hT (m₂ := 4)
          (P₂ := fun t3 r _ (t4 : MachineState)
            (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
            c = ⟨4, 4, 0, 0⟩ ∧ o = some (ctr, v, r) ∧ LayerOk l remPos ctr v r t4 ∧
            RegsPreserved [.x3, .x4, .x5] t3 t4 ∧ (∀ a, t4.getMem a = t3.getMem a))
          (fun t3 r c3 hP3 _ => ?_))).conseq (by omega) ?_
        · obtain ⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3, _, _⟩ := hP3
          have hx3_3 : t3.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
          obtain ⟨t4, hst4, hpc4, hx3_4, hx4_4, hregs4, hmem4⟩ := htTail l hl t3 hpc3 hx3_3
          refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq le_rfl ?_
          rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
          have hsI := step1Idx_lt l v
          refine ⟨rfl, rfl, ⟨hpc4, hx3_4, ?_, fun h => SignBuildTree.ChildAt.of_eq (hch3 (by omega)) hmem4, hctr, ?_, hl1,
            hl2, ?_, ?_, fun h hh => narrAtSign_of_eq hmem4 (narrAtSign_htAuth hl hl1 hn2 h hh)⟩, hregs4, hmem4⟩
          · rw [hx4_4, hregs3 .x18 (by decide), hk .x18 (by decide) (by decide), h1x18]
          · rw [hmem4, hmem3 _ ?_, hu2ctr]
            rw [bv_ofNat_toNat_of_lt (by omega)]
            exact treeMem_gap l _ (by omega) (by omega)
          · have h := hn1 (step1Idx l v) hsI
            unfold chainIdxNat at h
            rw [if_pos rfl] at h
            exact narrAt_of_eq hmem4 h
          · intro j hj
            exact narrAt_of_eq hmem4 (narr_removeAt hl2 hsI hn1 j hj)
        · rintro t4 o c ⟨c', ⟨t3, r, c3, c4, ⟨_, _, _, _, _, _, hregs3, hmem3, hcs3, hcc3⟩, _,
            ⟨rfl, rfl, hok, hregs4, hmem4⟩, _, rfl⟩, _, rfl⟩ _
          refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, ?_, ?_, hok⟩
          · have r23 : RegsPreserved htClob t t3 := hregs2.trans hregs3 (by decide) (by decide)
            exact (hregs_sT.trans r23 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (by decide)
          · intro a ha
            rw [hmem4, memEq_layer hmem3 (by intro x hx; simp [layerMem, hx]) a ha,
              memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]) a ha, hmem_sT a ha]
    · rintro t o c ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hregs, hmem, hm⟩
  · rintro t o c ⟨t₀, sibNd, c₀, c₁, ⟨hcs0, hcc0, _⟩, _, ⟨hcs1, hcc1, hregs, hmem, hm⟩, _, rfl⟩ _
    refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS; omega,
      by simp only [ExecCost.add]; unfold LAYER_CYCLES; omega, hregs, hmem, hm⟩

/-! ### 3. The layer loop (`htLoop`) and top-level `ht_spec` -/

/-- Footprint of the whole HT phase. -/
def htMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740),
   (0x2800, 0x2980), (0x2a00, 0x2a80), (SIGN_SEL_LO - 96, SIGN_SEL_LO),
   narrRng 8 11, narrRng 61 140, narrRng 144 180]

theorem staticFree_htMem : ∀ r ∈ htMem, StaticFree r := by
  intro r hr
  simp only [htMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [StaticFree, SIGN_SEL_LO]; omega)

theorem layerMem_sub (l : Nat) (hl : l < 4) : ∀ x ∈ layerMem l, ∃ y ∈ htMem, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [layerMem, hwMem, okFullMem, treeMem, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htMem], le_rfl, by omega⟩
  · exact ⟨(0x1200, 0x1220), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1000, 0x11c0), by simp [htMem], by omega, by omega⟩
  · exact ⟨(0x1300, 0x1318), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1358, 0x1388), by simp [htMem], by omega, by omega⟩
  · exact ⟨(0x1358, 0x1388), by simp [htMem], by omega, by omega⟩
  · exact ⟨(SIGN_SEL_LO - 96, SIGN_SEL_LO), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1000, 0x11c0), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1600, 0x1740), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [htMem], le_rfl, le_rfl⟩
  · exact ⟨(SIGN_SEL_LO - 96, SIGN_SEL_LO), by simp [htMem], by unfold SIGN_SEL_LO; omega, le_rfl⟩
  · exact ⟨narrRng 8 11, by simp [htMem], by simp [narrRng]; omega, by simp [narrRng]; omega⟩
  · exact ⟨narrRng 61 140, by simp [htMem], by interval_cases l <;> decide, by interval_cases l <;> decide⟩
  · exact ⟨narrRng 144 180, by simp [htMem], by interval_cases l <;> decide, by interval_cases l <;> decide⟩

theorem layerMem_disj (l : Nat) (hl : l < 4) (k : Nat)
    (h : (8 ≤ k ∧ k < 8 + l) ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) :
    ∀ r ∈ layerMem l, r.2 ≤ 0x3000 + 32 * k ∨ 0x3000 + 32 * k + 24 ≤ r.1 := by
  have hk : k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l) := by omega
  intro r hr
  simp only [layerMem, hwMem, okFullMem, treeMem, narrRng, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp only [SIGN_SEL_LO]; interval_cases l <;> (simp only [htOthBase, htAuthBase, htL, htHeight] at h hk ⊢; omega))

theorem layerMem_ctrs (l j : Nat) (hl : l < 4) (hj : j < 4) (hjl : j ≠ l) :
    ∀ r ∈ layerMem l, (0x1350 + 8 * (1 + j)) < r.1 ∨ r.2 ≤ (0x1350 + 8 * (1 + j)) := by
  intro r hr
  simp only [layerMem, hwMem, okFullMem, treeMem, narrRng, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SIGN_SEL_LO]; omega)

/-- Loop invariant after `k` layers (`0 ≤ k ≤ 4`). -/
structure HtInv (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (pos k remPos : Nat)
    (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = (if k < 4 then 0x13e0#64 else 0x157c#64)
  st : SignStatic sk msg l3Cache s
  gp : s.getReg .x3 = BitVec.ofNat 64 k
  tp : s.getReg .x4 = BitVec.ofNat 64 remPos
  rp : remPos = pos / 2 ^ htBitOffset k
  child : k < 4 → SignBuildTree.ChildAt s cur.1 cur.2
  len1 : s1s.length = k
  len2 : oths.length = htOthBase k - 48
  len3 : auths.length = htAuthBase k - 3
  len4 : ctrs.length = k
  s1 : ∀ j < k, NarrAt s (8 + j) (s1s.getD j 0)
  oth : ∀ j < htOthBase k - 48, NarrAt s (61 + j) (oths.getD j 0)
  auth : ∀ j < htAuthBase k - 3, SignSigCodec.NarrAtSign s (144 + j) (auths.getD j 0)
  ctr : ∀ j < k, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) = BitVec.ofNat 64 (ctrs.reverse.getD j 0) ∧
    ctrs.reverse.getD j 0 < htMaxCtr j

theorem HtInv.step {sk : SecretKey} {msg : Message} {l3Cache : MerkleTree} {pos l remPos : Nat} {cur : Node × Node}
    {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState} (hl : l < 4)
    (ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv sk msg l3Cache pos l remPos cur s1s oths auths ctrs s)
    (hstat : SignStatic sk msg l3Cache t) (hmem : MemEqOutside (layerMem l) s t)
    (hok : LayerOk l remPos ctr v r t) :
    HtInv sk msg l3Cache pos (l + 1) (remPos / 2 ^ htHeight l) r.1
      (s1s ++ [r.2.2.getD (step1Idx l v) 0]) (oths ++ removeAt (step1Idx l v) r.2.2)
      (auths ++ htAuthStrip l r.2.1) (ctr :: ctrs) t := by
  obtain ⟨hpc, hgp, htp, hch, hctr, hcm, hl1, hl2, hs1, hoth, hauth⟩ := hok
  have hbo : htBitOffset (l + 1) = htBitOffset l + htHeight l := by interval_cases l <;> decide
  have hob : htOthBase (l + 1) - 48 = (htOthBase l - 48) + (htL l - 1) := by interval_cases l <;> decide
  have hab : htAuthBase (l + 1) - 3 = (htAuthBase l - 3) + htHeight l := by interval_cases l <;> decide
  have hkeep : ∀ k nd, k < N_NARR →
      ((8 ≤ k ∧ k < 8 + l) ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) →
      NarrAt s k nd → NarrAt t k nd := fun k nd hk hdisj hN =>
    SignBgsOwnerBase.narrAt_keep hk hmem (layerMem_disj l hl k hdisj) hN
  have hkeepSign : ∀ k nd, k < N_NARR →
      (144 ≤ k ∧ k < 141 + htAuthBase l) → SignSigCodec.NarrAtSign s k nd → SignSigCodec.NarrAtSign t k nd := by
    intro k nd hk hdisj hN
    unfold SignSigCodec.NarrAtSign at hN ⊢
    cases hnc : SignSigCodec.narrCarryLayer k with
    | none =>
      rw [hnc] at hN
      split_ifs at hN ⊢
      · obtain ⟨a38, hM, hS, hA⟩ := hN; exact ⟨a38, hM, hS, hkeep k a38 hk (Or.inr (Or.inr hdisj)) hA⟩
      · exact hkeep k nd hk (Or.inr (Or.inr hdisj)) hN
    | some l' =>
      rw [hnc] at hN
      obtain ⟨a0, hM, hS, hA⟩ := hN
      exact ⟨a0, hM, hS, hkeep k a0 hk (Or.inr (Or.inr hdisj)) hA⟩
  refine ⟨hpc, hstat, hgp, htp, ?_, hch, by simp [hinv.len1], ?_, ?_, by simp [hinv.len4], ?_, ?_, ?_, ?_⟩
  · rw [hinv.rp, Nat.div_div_eq_div_mul, ← pow_add, hbo]
  · rw [List.length_append, hinv.len2, length_removeAt _ _ (by rw [hl2]; exact step1Idx_lt l v), hl2, hob]
  · rw [List.length_append, hinv.len3, length_htAuthStrip', hl1, hab]
  · intro j hj
    by_cases hjl : j < l
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len1]; omega)]
      exact hkeep (8 + j) _ (by unfold N_NARR; omega) (Or.inl (by omega)) (hinv.s1 j hjl)
    · have heq : j = l := by omega
      subst heq; rw [getD_app_right' _ _ _ _ (by rw [hinv.len1]), hinv.len1, Nat.sub_self]; exact hs1
  · intro j hj
    have hob_ge : 48 ≤ htOthBase l := (ht_cfg l hl).2.2.2.2.1
    by_cases hjl : j < htOthBase l - 48
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len2]; omega)]
      exact hkeep (61 + j) _ (by interval_cases l <;> (simp [htOthBase, N_NARR] at hjl ⊢; try omega))
        (Or.inr (Or.inl (by omega))) (hinv.oth j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len2]; omega), hinv.len2]
      have h1 := hoth (j - (htOthBase l - 48)) (by omega)
      rwa [show 13 + htOthBase l + (j - (htOthBase l - 48)) = 61 + j by omega] at h1
  · intro j hj
    have hab_ge : 3 ≤ htAuthBase l := (ht_cfg l hl).2.2.2.2.2.1
    by_cases hjl : j < htAuthBase l - 3
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len3]; omega)]
      exact hkeepSign (144 + j) _ (by interval_cases l <;> (simp [htAuthBase, N_NARR] at hjl ⊢; try omega))
        (by omega) (hinv.auth j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len3]; omega), hinv.len3]
      have h1 := hauth (j - (htAuthBase l - 3)) (by omega)
      rwa [show 141 + htAuthBase l + (j - (htAuthBase l - 3)) = 144 + j by omega] at h1
  · intro j hj
    rw [List.reverse_cons]
    by_cases hjl : j < l
    · rw [getD_app_left' _ _ _ _ (by simp [hinv.len4]; omega)]
      have hmemC : t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) =
          s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) :=
        hmem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact layerMem_ctrs l j hl (by omega) (by omega))
      rw [hmemC]; exact hinv.ctr j hjl
    · have heq : j = l := by omega
      subst heq; rw [getD_app_right' _ _ _ _ (by simp [hinv.len4]), List.length_reverse, hinv.len4, Nat.sub_self]
      exact ⟨hcm, hctr⟩

/-- Postcondition of `htLoop` / `ht_spec`. -/
def HtPost (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic sk msg l3Cache t ∧ MemEqOutside htMem s t ∧ RegsPreserved htClob s t ∧
  match res with
  | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x157c#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0)) ∧
      (∀ j < 80, NarrAt t (61 + j) (oths.getD j 0)) ∧
      (∀ j < 37, SignSigCodec.NarrAtSign t (144 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctrs.getD l 0) ∧
        ctrs.getD l 0 < htMaxCtr l)

def htStepsRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS (D_LAYERS - (rem + 1)) + htStepsRem rem

def htCyclesRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES (D_LAYERS - (rem + 1)) + htCyclesRem rem

theorem htLoop (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (pos : Nat) (hpos : pos < POS_LIMIT)
    (s0 : MachineState) :
    ∀ (rem : Nat) (_hrem : rem ≤ D_LAYERS) (remPos : Nat) (cur : Node × Node)
      (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState),
      HtInv sk msg l3Cache pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutside htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (signHtLoopE (skSeedOf sk) l3Cache rem remPos cur s1s oths auths ctrs) (htStepsRem rem)
        (fun t res c => HtPost sk msg l3Cache pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧ c.cycles ≤ htCyclesRem rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ remPos cur s1s oths auths ctrs s hinv hmem0 hregs0
    have h4 : D_LAYERS - 0 = 4 := rfl
    rw [h4] at hinv
    unfold signHtLoopE
    refine (SimRun.of_steps_val (Sum.inr (s1s, oths, auths, ctrs.reverse)) (Steps.refl s)).conseq (by decide) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨hinv.st, hmem0, hregs0, by simpa using hinv.pc, hinv.len1, ?_, ?_, by simp [hinv.len4],
      hinv.s1, hinv.oth, hinv.auth, hinv.ctr⟩, by simp, by simp⟩
    · rw [hinv.len2]; rfl
    · rw [hinv.len3]; rfl
  | succ rem ih =>
    intro hrem remPos cur s1s oths auths ctrs s hinv hmem0 hregs0
    rw [signHtLoopE_succ]
    have hl : D_LAYERS - (rem + 1) < 4 := by unfold D_LAYERS; omega
    have hrem' : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at hrem ⊢; omega
    have hpc : s.pc = 0x13e0#64 := by rw [hinv.pc, if_pos hl]
    have hL := htLayer sk msg l3Cache pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st
      hinv.gp hinv.tp (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRem rem)
      (P₂ := fun _ _ _ t res c => HtPost sk msg l3Cache pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧
        c.cycles ≤ htCyclesRem rem)
      (fun t o c₁ hP _ => ?_)).conseq (by simp only [htStepsRem]; omega) ?_
    · obtain ⟨_, _, hregsL, hmemL, hm⟩ := hP
      have hmemH : MemEqOutside htMem s t := SignBgsOwnerBase.memEq_sub hmemL (layerMem_sub _ hl)
      have hmem0t : MemEqOutside htMem s0 t := hmem0.trans hmemH
      have hregs0t : RegsPreserved htClob s0 t := hregs0.trans hregsL (fun _ h => h) (fun _ h => h)
      have hstatT : SignStatic sk msg l3Cache t :=
        hinv.st.of_memEqOutside (hregsL .x2 (by decide)) hmemH staticFree_htMem
      rcases o with _ | ⟨ctr, v, r⟩
      · refine (SimRun.of_steps_val (Sum.inl (D_LAYERS - (rem + 1))) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        obtain ⟨hpcT, hx3T, hx4T⟩ := hm
        exact ⟨⟨hstatT, hmem0t, hregs0t, hpcT, hl, hx3T, by rw [hx4T, hinv.rp]; rfl⟩, by simp, by simp⟩
      · have hinv' := HtInv.step hl ctr v r hinv hstatT hmemL hm
        rw [← hrem'] at hinv'
        exact ih (by omega) _ _ _ _ _ _ t hinv' hmem0t hregs0t
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hpost, hcs2, hcc2⟩, _, rfl⟩ _
      refine ⟨hpost, by simp only [ExecCost.add, htStepsRem]; omega, by simp only [ExecCost.add, htCyclesRem]; omega⟩

/-! ### 4. Top-level HT phase (`ht_spec`) -/

theorem ctrs_cell (l : Nat) : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

def HT_STEPS : Nat := 1 + htStepsRem D_LAYERS
def HT_CYCLES : Nat := 1 + htCyclesRem D_LAYERS

theorem ht_spec (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree) (pos : Nat) (cur : Node × Node)
    (hpos : pos < POS_LIMIT) (s : MachineState) (hpc : s.pc = 0x13dc#64) (hstat : SignStatic sk msg l3Cache s)
    (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (hch : SignBuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (signHtLoopE (skSeedOf sk) l3Cache D_LAYERS pos cur [] [] [] []) HT_STEPS
      (fun t res c => HtPost sk msg l3Cache pos s t res ∧ c.steps ≤ HT_STEPS ∧ c.cycles ≤ HT_CYCLES) := by
  have hst := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s1 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x13dc#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved tPresLi s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilLi s _
  have hinv : HtInv sk msg l3Cache pos (D_LAYERS - D_LAYERS) pos cur [] [] [] [] s1 := by
    rw [show D_LAYERS - D_LAYERS = 0 from rfl]
    refine ⟨?_, hstat.of_memEqOutside (ranges := []) (hregs1 .x2 (by decide)) (fun a _ => hmem1 a) (by simp), ?_,
      (hregs1 .x4 (by decide)).trans htp, by simp [htBitOffset], fun _ => SignBuildTree.ChildAt.of_eq hch hmem1,
      rfl, rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by decide +revert),
      fun j hj => absurd hj (by decide +revert), fun j hj => absurd hj (by omega)⟩
    · simp only [s1, SymState.toState_pc, tSymLi.res, E.eval]; decide
    · simp [s1, tSymLi.res, RegFile.get, E.eval]
  have hL := htLoop sk msg l3Cache pos hpos s D_LAYERS le_rfl pos cur [] [] [] [] s1 hinv (fun a _ => hmem1 a)
    (hregs1.mono (by decide))
  refine (SimRun.steps_then hst hL).conseq (le_of_eq (by rw [show tSymLi.res.steps = 1 from rfl]; rfl)) ?_
  rintro t res c ⟨c', ⟨hpost, hcs, hcc⟩, _, rfl⟩ _
  have e1 : tSymLi.res.steps = 1 := rfl
  have e2 : tSymLi.res.cycles = 1 := rfl
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add, HT_STEPS, e1]; omega
  · simp only [ExecCost.add, HT_CYCLES, e2]; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignHt
