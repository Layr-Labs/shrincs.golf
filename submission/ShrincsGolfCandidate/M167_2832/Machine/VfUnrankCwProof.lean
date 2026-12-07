import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` BGS Lexicographic Codeword Unranking Proof (`VfUnrankCwProof.lean`)

Proves `unrankCw_spec` for `CODE_unrank_cw` (`0x1384`, 32 insns) against `BgsCode.unrankRec`
for all three shapes `sh ∈ {0, 1, 2}` (`shape0`, `shapeM`, `shapeL`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Code slices and symbolic basic blocks for `CODE_unrank_cw` -/

def unrankCwClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def ucwB0   : List (BitVec 32) := CODE_unrank_cw.take 4
private def ucwB1   : List (BitVec 32) := (CODE_unrank_cw.drop 7).take 3
private def ucwI0   : List (BitVec 32) := (CODE_unrank_cw.drop 10).take 1
private def ucwBrL  : List (BitVec 32) := (CODE_unrank_cw.drop 12).take 1
private def ucwMovL : List (BitVec 32) := (CODE_unrank_cw.drop 13).take 1
private def ucwLim  : List (BitVec 32) := (CODE_unrank_cw.drop 14).take 4
private def ucwDPre : List (BitVec 32) := (CODE_unrank_cw.drop 18).take 2
private def ucwDBr  : List (BitVec 32) := (CODE_unrank_cw.drop 21).take 1
private def ucwDNxt : List (BitVec 32) := (CODE_unrank_cw.drop 22).take 3
private def ucwPick : List (BitVec 32) := (CODE_unrank_cw.drop 25).take 6

shrincs_block ucwSym0    := symRun {} ucwB0   0x1000#64 8
shrincs_block ucwSym1    := symRun {} ucwB1   0x1000#64 6
shrincs_block ucwSymI0   := symRun {} ucwI0   0x1000#64 4
shrincs_block ucwSymBrL  := symRun {} ucwBrL  0x1000#64 4
shrincs_block ucwSymMovL := symRun {} ucwMovL 0x1000#64 4
shrincs_block ucwSymLim  := symRun {} ucwLim  0x1000#64 8
shrincs_block ucwSymDPre := symRun {} ucwDPre 0x1000#64 6
shrincs_block ucwSymDBr  := symRun {} ucwDBr  0x1000#64 4
shrincs_block ucwSymDNxt := symRun {} ucwDNxt 0x1000#64 6
shrincs_block ucwSymPick := symRun {} ucwPick 0x1000#64 10

private theorem ucwIndep0    : allPcIndep ucwB0   = true := rfl
private theorem ucwIndep1    : allPcIndep ucwB1   = true := rfl
private theorem ucwIndepI0   : allPcIndep ucwI0   = true := rfl
private theorem ucwIndepBrL  : allPcIndep ucwBrL  = true := rfl
private theorem ucwIndepMovL : allPcIndep ucwMovL = true := rfl
private theorem ucwIndepLim  : allPcIndep ucwLim  = true := rfl
private theorem ucwIndepDPre : allPcIndep ucwDPre = true := rfl
private theorem ucwIndepDBr  : allPcIndep ucwDBr  = true := rfl
private theorem ucwIndepDNxt : allPcIndep ucwDNxt = true := rfl
private theorem ucwIndepPick : allPcIndep ucwPick = true := rfl

private theorem ucwPres0    : regFilePreserved unrankCwClob ucwSym0.res.st.regs    = true := rfl
private theorem ucwPres1    : regFilePreserved unrankCwClob ucwSym1.res.st.regs    = true := rfl
private theorem ucwPresI0   : regFilePreserved unrankCwClob ucwSymI0.res.st.regs   = true := rfl
private theorem ucwPresBrL  : regFilePreserved []           ucwSymBrL.res.st.regs  = true := rfl
private theorem ucwPresMovL : regFilePreserved unrankCwClob ucwSymMovL.res.st.regs = true := rfl
private theorem ucwPresLim  : regFilePreserved unrankCwClob ucwSymLim.res.st.regs  = true := rfl
private theorem ucwPresDPre : regFilePreserved unrankCwClob ucwSymDPre.res.st.regs = true := rfl
private theorem ucwPresDBr  : regFilePreserved []           ucwSymDBr.res.st.regs  = true := rfl
private theorem ucwPresDNxt : regFilePreserved unrankCwClob ucwSymDNxt.res.st.regs = true := rfl
private theorem ucwPresPick : regFilePreserved unrankCwClob ucwSymPick.res.st.regs = true := rfl

private theorem ucwMem0    : ucwSym0.res.st.mem    = [] := rfl
private theorem ucwMem1    : ucwSym1.res.st.mem    = [] := rfl
private theorem ucwMemI0   : ucwSymI0.res.st.mem   = [] := rfl
private theorem ucwMemBrL  : ucwSymBrL.res.st.mem  = [] := rfl
private theorem ucwMemMovL : ucwSymMovL.res.st.mem = [] := rfl
private theorem ucwMemLim  : ucwSymLim.res.st.mem  = [] := rfl
private theorem ucwMemDPre : ucwSymDPre.res.st.mem = [] := rfl
private theorem ucwMemDBr  : ucwSymDBr.res.st.mem  = [] := rfl
private theorem ucwMemDNxt : ucwSymDNxt.res.st.mem = [] := rfl

/-! ### Shape bounds & `unrankDigit` / `unrankRec` helpers -/

theorem bgsShape_bounds (sh : Nat) (hsh : sh < 3) :
    (bgsShapeOf sh).m ≤ 4 ∧ 0 < (bgsShapeOf sh).m ∧ (bgsShapeOf sh).E ≤ 21 ∧
    bgsSwRowOf sh + (bgsShapeOf sh).m ≤ 12 := by
  rcases sh with _ | _ | _ | k
  · decide
  · decide
  · decide
  · omega

theorem bgsShape_cap_lt (sh : Nat) (hsh : sh < 3) (i : Nat) (hi : i < (bgsShapeOf sh).m) :
    (bgsShapeOf sh).caps ⟨i, hi⟩ ≤ 21 := by
  rcases sh with _ | _ | _ | k
  · change cap0 i ≤ 21; unfold cap0; rcases i with _ | _ | _ | _ | j <;> simp
  · change capM i ≤ 21; unfold capM; rcases i with _ | _ | _ | _ | j <;> simp
  · change capL i ≤ 21; unfold capL; rcases i with _ | _ | _ | j <;> simp
  · omega

theorem bgsShape_sw0 (sh : Nat) (hsh : sh < 3) :
    BgsCode.sw (bgsShapeOf sh) 0 (bgsShapeOf sh).E = (bgsShapeOf sh).N := by
  rcases sh with _ | _ | _ | k
  · exact sw_shape0
  · exact sw_shapeM
  · exact sw_shapeL
  · omega

private theorem accessValid_rodata (off : Nat) (hoff : off < 1040) :
    accessValid (DATA_BASE + BitVec.ofNat 64 off) 1 = true :=
  accessValid_of_nat _ 1
    (by rw [rodata_addr_toNat off hoff]; unfold RODATA_LO MEMORY_BYTES; omega)
    (Nat.mod_one _)

/-! ### Inner `d`-loop (`ucw_d_loop`, `[18..24]`) -/

private theorem ucw_d_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw)
    (sh : Nat) (hsh : sh < 3)
    (i : Nat) (hi : i < (bgsShapeOf sh).m)
    (rem : Nat) (hrem : rem ≤ (bgsShapeOf sh).E) :
    let B := bgsShapeOf sh
    let lim := min (B.caps ⟨i, hi⟩) rem
    ∀ (fuel d r : Nat) (_hdf : d + fuel = lim + 1)
      (_hr : r < ∑ k ∈ Finset.range fuel, sw B (i + 1) (rem - (d + k)))
      (s : MachineState),
      RodataAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      s.getReg .x7 = BitVec.ofNat 64 lim →
      s.getReg .x11 = BitVec.ofNat 64 r →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      s.getReg .x28 = DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i)) →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := unrankDigit B i rem r d fuel
      ∃ t : MachineState,
        Steps image s (7 * (p.1 - d) + 4) (7 * (p.1 - d) + 4) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
        t.getReg .x11 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        d ≤ p.1 ∧ p.1 ≤ lim ∧ p.2 < sw B (i + 1) (rem - p.1) ∧
        RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro B lim fuel
  have hshB := bgsShape_bounds sh hsh
  have hlim_le : lim ≤ 21 := by
    have := bgsShape_cap_lt sh hsh i hi; omega
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr s hro hpc hx7 hx11 hx14 hx28 hx29
    have hd_le_rem : d ≤ rem := by omega
    have hr_lt256 : r < 2 ^ 64 := by
      have hsw_le : ∀ k < fuel + 1, sw B (i + 1) (rem - (d + k)) < 256 := fun k hk =>
        bgsSw_lt_256 sh hsh i hi (rem - (d + k)) (by omega)
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1), sw B (i + 1) (rem - (d + k))) ≤ (fuel + 1) * 256 := by
        calc _ ≤ ∑ _k ∈ Finset.range (fuel + 1), 256 := Finset.sum_le_sum fun k hk => le_of_lt (hsw_le k (Finset.mem_range.mp hk))
          _ = (fuel + 1) * 256 := by simp
      omega
    -- `[18..19]` ucwDPre
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) ucwDPre := by
      simpa [ucwDPre] using CodeAt.sub hcode 18 2 (by decide)
    have hstPre := symRun_reloc ucwSymDPre ucwIndepDPre hsubPre s hpc
      (by simp [Result.obligs, ucwSymDPre.res, Oblig.all])
    set u1 := ucwSymDPre.res.st.toState s _ with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu1, SymState.toState_pc, ucwSymDPre.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ucwMemDPre s _
    have hreg1 : RegsPreserved [.x30] s u1 := SymState.regsPreserved (by decide) s _
    have hu1_30 : u1.getReg .x30 = DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i) + (rem - d)) := by
      simp only [hu1, SymState.toState_getReg, ucwSymDPre.res, RegFile.get, E.eval, BinOp.eval,
        hx14, hx29, hx28, bv_ofNat_sub hd_le_rem (by omega : rem < 2 ^ 64)]
      rw [BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
    have hoff_lt : 0x260 + 32 * (bgsSwRowOf sh + i) + (rem - d) < 1040 := by
      rcases sh with _ | _ | _ | k
      · change i < 4 at hi; change rem ≤ 12 at hrem; simp only [bgsSwRowOf]; omega
      · change i < 4 at hi; change rem ≤ 10 at hrem; simp only [bgsSwRowOf]; omega
      · change i < 3 at hi; change rem ≤ 21 at hrem; simp only [bgsSwRowOf]; omega
      · omega
    have hu1_30_ro : u1.getReg .x30 + signExtend12 0#12 =
        DATA_BASE + BitVec.ofNat 64 (0x260 + 32 * (bgsSwRowOf sh + i) + (rem - d)) := by
      rw [hu1_30, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
      congr 1
      change BitVec.ofNat 64 0x260 + BitVec.ofNat 64 _ = _
      rw [bv_ofNat_add]; congr 1; omega
    -- `[20]` lbu x31, 0(x30)
    have hf20 : fetch image u1 = some (.base (.LBU .x31 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 20 0x000f4f83#32 rfl u1 hu1pc]; rfl
    have hval20 : accessValid (u1.getReg .x30 + signExtend12 0#12) 1 = true := by
      rw [hu1_30_ro]; exact accessValid_rodata _ hoff_lt
    have hst20 := Steps.of_lbu hf20 hval20
    set u2 := (u1.setReg .x31 ((u1.getByte (u1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 21) := by
      rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hreg2 : RegsPreserved [.x31] u1 u2 := fun reg hreg => by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp))]
    have hcnt_lt : sw B (i + 1) (rem - d) < 256 := bgsSw_lt_256 sh hsh i hi (rem - d) (by omega)
    have hu2_31 : u2.getReg .x31 = BitVec.ofNat 64 (sw B (i + 1) (rem - d)) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        show u1.getByte (u1.getReg .x30 + signExtend12 0#12) = s.getByte (u1.getReg .x30) by
          simp only [MachineState.getByte, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hmem1],
        hu1_30, hro.swByte sh hsh i hi (rem - d) (by omega)]
      exact bv_ofNat_zext8 _ hcnt_lt
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 r := by
      rw [hreg2 .x11 (by decide), hreg1 .x11 (by decide), hx11]
    -- `[21]` bltu x11, x31, +16 -> [25]
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) ucwDBr := by
      simpa [ucwDBr] using CodeAt.sub hcode 21 1 (by decide)
    have hstBr := symRun_reloc ucwSymDBr ucwIndepDBr hsubBr u2 hu2pc
      (by simp [Result.obligs, ucwSymDBr.res, Oblig.all])
    set u3 := ucwSymDBr.res.st.toState u2 _ with hu3
    have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil ucwMemDBr, hmem2]
    have hreg3 : RegsPreserved [] u2 u3 := SymState.regsPreserved ucwPresDBr u2 _
    have hult_eq : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (sw B (i + 1) (rem - d))) =
        decide (r < sw B (i + 1) (rem - d)) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt256, bv_ofNat_toNat_of_lt (by omega)]
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold unrankDigit
    by_cases hlt : r < sw B (i + 1) (rem - d)
    · rw [if_pos hlt]
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 25) := by
        simp only [hu3, SymState.toState_pc, ucwSymDBr.res, E.eval, CmpOp.eval,
          hu2_11, hu2_31, hult_eq, decide_eq_true hlt, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨u3, Steps.of_eq (hstPre.trans (hst20.trans hstBr))
          (by simp [ucwSymDPre.res, ucwSymDBr.res]) (by simp [ucwSymDPre.res, ucwSymDBr.res]),
        hu3pc,
        by rw [hreg3 .x11 (by decide), hu2_11],
        by rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29],
        le_rfl, by omega, hlt,
        (hreg1.mono (by decide)).trans ((hreg2.mono (by decide)).trans (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        hmem3⟩
    · rw [if_neg hlt]
      have hrc : r - sw B (i + 1) (rem - d) <
          ∑ k ∈ Finset.range fuel, sw B (i + 1) (rem - (d + 1 + k)) := by
        have hsum : (∑ k ∈ Finset.range fuel, sw B (i + 1) (rem - (d + (k + 1)))) =
            ∑ k ∈ Finset.range fuel, sw B (i + 1) (rem - (d + 1 + k)) := by
          apply Finset.sum_congr rfl; intro k _; congr 2; omega
        omega
      have hfuel_pos : 0 < fuel := by
        by_contra h0; have hf0 : fuel = 0 := by omega
        subst hf0; simp at hrc
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu3, SymState.toState_pc, ucwSymDBr.res, E.eval, CmpOp.eval,
          hu2_11, hu2_31, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      -- `[22..24]` ucwDNxt
      have hsubNxt : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) ucwDNxt := by
        simpa [ucwDNxt] using CodeAt.sub hcode 22 3 (by decide)
      have hstNxt := symRun_reloc ucwSymDNxt ucwIndepDNxt hsubNxt u3 hu3pc
        (by simp [Result.obligs, ucwSymDNxt.res, Oblig.all])
      set u4 := ucwSymDNxt.res.st.toState u3 _ with hu4
      have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
        rw [SymState.memEq_of_nil ucwMemDNxt, hmem3]
      have hreg4 : RegsPreserved [.x11, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
      have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 lim := by
        rw [hreg3 .x7 (by decide), hreg2 .x7 (by decide), hreg1 .x7 (by decide), hx7]
      have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 r := by rw [hreg3 .x11 (by decide), hu2_11]
      have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 d := by
        rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
      have hu3_31 : u3.getReg .x31 = BitVec.ofNat 64 (sw B (i + 1) (rem - d)) := by
        rw [hreg3 .x31 (by decide), hu2_31]
      have hd1_add : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hgeu_T : (!(BitVec.ofNat 64 lim).ult (BitVec.ofNat 64 (d + 1))) = true := by
        rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by omega : d + 1 < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : lim < 2 ^ 64), decide_eq_true (by omega)]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [hu4, SymState.toState_pc, ucwSymDNxt.res, E.eval, BinOp.eval, CmpOp.eval,
          hu3_7, hu3_29, hd1_add, hgeu_T, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (r - sw B (i + 1) (rem - d)) := by
        simp only [hu4, SymState.toState_getReg, ucwSymDNxt.res, RegFile.get, E.eval, BinOp.eval,
          hu3_11, hu3_31]
        exact bv_ofNat_sub (by omega) hr_lt256
      have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [hu4, SymState.toState_getReg, ucwSymDNxt.res, RegFile.get, E.eval, BinOp.eval,
          hu3_29, hd1_add]
      have hreg_s4 : RegsPreserved [.x11, .x29, .x30, .x31] s u4 :=
        (hreg1.mono (by decide)).trans
          ((hreg2.mono (by decide)).trans
            ((hreg3.mono (by decide)).trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      obtain ⟨t, hstT, htpc, ht11, ht29, hdp1, hp1lim, hp2lt, hregT, hmemT⟩ :=
        ih (d + 1) (r - sw B (i + 1) (rem - d)) (by omega) hrc u4 (rodataAt_of_memEq hro hmem4) hu4pc
          (by rw [hreg_s4 .x7 (by decide), hx7]) hu4_11
          (by rw [hreg_s4 .x14 (by decide), hx14])
          (by rw [hreg_s4 .x28 (by decide), hx28]) hu4_29
      refine ⟨t, Steps.of_eq (hstPre.trans (hst20.trans (hstBr.trans (hstNxt.trans hstT))))
          (by simp [ucwSymDPre.res, ucwSymDBr.res, ucwSymDNxt.res]; omega)
          (by simp [ucwSymDPre.res, ucwSymDBr.res, ucwSymDNxt.res]; omega),
        htpc, ht11, ht29, by omega, hp1lim, hp2lt,
        hreg_s4.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => (hmemT a).trans (hmem4 a)⟩

/-! ### Outer `i`-loop (`ucw_i_loop`, `[10..30]`) -/

private theorem ucw_i_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw)
    (sh : Nat) (hsh : sh < 3)
    (outPtr : Word) (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO) :
    let B := bgsShapeOf sh
    ∀ (remI i rem r : Nat) (_him : i + (remI + 1) = B.m)
      (_hrem : rem ≤ B.E) (_hr : r < sw B i rem) (s : MachineState),
      RodataAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) →
      s.getReg .x11 = BitVec.ofNat 64 r →
      s.getReg .x12 = outPtr →
      s.getReg .x13 = BitVec.ofNat 64 B.m →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      s.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) →
      s.getReg .x16 = DATA_BASE + RO_SW_BASE →
      s.getReg .x17 = BitVec.ofNat 64 i →
      ∃ t : MachineState, ∃ k : Nat,
        k ≤ 18 * (remI + 1) + 7 * rem ∧
        Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
        (∀ j < remI + 1, t.getMem (outPtr + BitVec.ofNat 64 (8 * (i + j))) =
          BitVec.ofNat 64 ((unrankRec B i rem r).getD j 0)) ∧
        RegsPreserved unrankCwClob s t ∧
        MemEqOutside [(outPtr.toNat + 8 * i, outPtr.toNat + 8 * B.m)] s t := by
  intro B remI
  have hBm : B.m = (bgsShapeOf sh).m := rfl
  have hBE : B.E = (bgsShapeOf sh).E := rfl
  have hshB : B.m ≤ 4 ∧ 0 < B.m ∧ B.E ≤ 21 ∧ bgsSwRowOf sh + B.m ≤ 12 := bgsShape_bounds sh hsh
  have houtHi' : outPtr.toNat + 8 * B.m ≤ RODATA_LO := houtHi
  induction remI with
  | zero =>
    intro i rem r him hrem hr s hro hpc hx5 hx11 hx12 hx13 hx14 hx15 hx16 hx17
    have hi : i < B.m := by omega
    -- `[10]` add x6, x5, x17
    have hsubI0 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) ucwI0 := by
      simpa [ucwI0] using CodeAt.sub hcode 10 1 (by decide)
    have hstI0 := symRun_reloc ucwSymI0 ucwIndepI0 hsubI0 s hpc
      (by simp [Result.obligs, ucwSymI0.res, Oblig.all])
    set u1 := ucwSymI0.res.st.toState s _ with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [hu1, SymState.toState_pc, ucwSymI0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ucwMemI0 s _
    have hreg1 : RegsPreserved [.x6] s u1 := SymState.regsPreserved (by decide) s _
    have hu1_6 : u1.getReg .x6 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh + i) := by
      simp only [hu1, SymState.toState_getReg, ucwSymI0.res, RegFile.get, E.eval, BinOp.eval, hx5, hx17]
      rw [BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
    have hu1_6_ro : u1.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + i) := by
      rw [hu1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
      congr 1; change BitVec.ofNat 64 0x240 + BitVec.ofNat 64 _ = _; rw [bv_ofNat_add]; congr 1; omega
    -- `[11]` lbu x7, 0(x6)
    have hf11 : fetch image u1 = some (.base (.LBU .x7 .x6 0#12)) := by
      rw [CodeAt.fetch_at hcode 11 0x00034383#32 rfl u1 hu1pc]; rfl
    have hval11 : accessValid (u1.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [hu1_6_ro]; exact accessValid_rodata _ (by omega)
    have hst11 := Steps.of_lbu hf11 hval11
    set u2 := (u1.setReg .x7 ((u1.getByte (u1.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 12) := by
      rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hreg2 : RegsPreserved [.x7] u1 u2 := fun reg hreg => by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp))]
    have hcap_lt : B.caps ⟨i, hi⟩ ≤ 21 := bgsShape_cap_lt sh hsh i hi
    have hcap_eq : B.caps ⟨i, hi⟩ = (bgsShapeOf sh).caps ⟨i, hi⟩ := rfl
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (B.caps ⟨i, hi⟩) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        show u1.getByte (u1.getReg .x6 + signExtend12 0#12) = s.getByte (u1.getReg .x6) by
          simp only [MachineState.getByte, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hmem1],
        hu1_6, hro.bgsMeta_cap sh hsh i hi]
      exact bv_ofNat_zext8 _ (by omega)
    -- `[12..13]` min(caps[i], rem)
    set lim := min (B.caps ⟨i, hi⟩) rem
    have hmin_steps : ∃ u3 : MachineState, ∃ kMin : Nat, kMin ≤ 2 ∧ Steps image u2 kMin kMin u3 ∧
        u3.pc = base + BitVec.ofNat 64 (4 * 14) ∧ u3.getReg .x7 = BitVec.ofNat 64 lim ∧
        RegsPreserved [.x7] u2 u3 ∧ (∀ a, u3.getMem a = s.getMem a) := by
      have hsubBrL : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) ucwBrL := by
        simpa [ucwBrL] using CodeAt.sub hcode 12 1 (by decide)
      have hstBrL := symRun_reloc ucwSymBrL ucwIndepBrL hsubBrL u2 hu2pc
        (by simp [Result.obligs, ucwSymBrL.res, Oblig.all])
      set v1 := ucwSymBrL.res.st.toState u2 _ with hv1
      have hv1_14 : u2.getReg .x14 = BitVec.ofNat 64 rem := by
        rw [hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
      have hult : (BitVec.ofNat 64 (B.caps ⟨i, hi⟩)).ult (BitVec.ofNat 64 rem) =
          decide (B.caps ⟨i, hi⟩ < rem) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hlt : B.caps ⟨i, hi⟩ < rem
      · have hlim_eq : lim = B.caps ⟨i, hi⟩ := by omega
        refine ⟨v1, 1, by omega, Steps.of_eq hstBrL (by simp [ucwSymBrL.res]) (by simp [ucwSymBrL.res]),
          by simp only [hv1, SymState.toState_pc, ucwSymBrL.res, E.eval, CmpOp.eval,
               hu2_7, hv1_14, hult, decide_eq_true hlt, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
          by rw [SymState.regsPreserved ucwPresBrL u2 _ .x7 (by decide), hu2_7, hlim_eq],
          (SymState.regsPreserved ucwPresBrL u2 _).mono (by decide),
          fun a => by rw [SymState.memEq_of_nil ucwMemBrL, hmem2]⟩
      · have hlim_eq : lim = rem := by omega
        have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 13) := by
          simp only [hv1, SymState.toState_pc, ucwSymBrL.res, E.eval, CmpOp.eval,
            hu2_7, hv1_14, hult, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubMov : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) ucwMovL := by
          simpa [ucwMovL] using CodeAt.sub hcode 13 1 (by decide)
        have hstMov := symRun_reloc ucwSymMovL ucwIndepMovL hsubMov v1 hv1pc
          (by simp [Result.obligs, ucwSymMovL.res, Oblig.all])
        set v2 := ucwSymMovL.res.st.toState v1 _ with hv2
        refine ⟨v2, 2, le_rfl, Steps.of_eq (hstBrL.trans hstMov)
            (by simp [ucwSymBrL.res, ucwSymMovL.res]) (by simp [ucwSymBrL.res, ucwSymMovL.res]),
          by simp only [hv2, SymState.toState_pc, ucwSymMovL.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hv2, SymState.toState_getReg, ucwSymMovL.res, RegFile.get, E.eval, BinOp.eval,
               BitVec.add_zero, hlim_eq]
             rw [hv1, SymState.regsPreserved ucwPresBrL u2 _ .x14 (by decide), hv1_14],
          (SymState.regsPreserved ucwPresBrL u2 _).trans (SymState.regsPreserved (by decide) v1 _)
            (by decide) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil ucwMemMovL, SymState.memEq_of_nil ucwMemBrL, hmem2]⟩
    obtain ⟨u3, kMin, hkMin, hstMin, hu3pc, hu3_7, hreg3, hmem3⟩ := hmin_steps
    -- `[14..17]` ucwLim
    have hsubLim : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) ucwLim := by
      simpa [ucwLim] using CodeAt.sub hcode 14 4 (by decide)
    have hstLim := symRun_reloc ucwSymLim ucwIndepLim hsubLim u3 hu3pc
      (by simp [Result.obligs, ucwSymLim.res, Oblig.all])
    set u4 := ucwSymLim.res.st.toState u3 _ with hu4
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hu4, SymState.toState_pc, ucwSymLim.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil ucwMemLim, hmem3]
    have hreg4 : RegsPreserved [.x28, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hreg_s4 : RegsPreserved [.x6, .x7, .x28, .x29] s u4 :=
      (hreg1.mono (by decide)).trans
        ((hreg2.mono (by decide)).trans
          ((hreg3.mono (by decide)).trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hu4_28 : u4.getReg .x28 = DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i)) := by
      have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) := by
        rw [hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15 (by decide), hx15]
      have hu3_16 : u3.getReg .x16 = DATA_BASE + RO_SW_BASE := by
        rw [hreg3 .x16 (by decide), hreg2 .x16 (by decide), hreg1 .x16 (by decide), hx16]
      have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 i := by
        rw [hreg3 .x17 (by decide), hreg2 .x17 (by decide), hreg1 .x17 (by decide), hx17]
      simp only [hu4, SymState.toState_getReg, ucwSymLim.res, RegFile.get, E.eval, BinOp.eval,
        hu3_15, hu3_16, hu3_17, show (5#64 : Word).toNat % 64 = 5 from rfl]
      rw [bv_ofNat_add (bgsSwRowOf sh) i, bv_shl_ofNat_eq (bgsSwRowOf sh + i) 5 (by decide) (by omega),
        show (bgsSwRowOf sh + i) * 2 ^ 5 = 32 * (bgsSwRowOf sh + i) by omega]
    -- `[18..24]` d-loop
    have hr_sum : r < ∑ k ∈ Finset.range (lim + 1), sw B (i + 1) (rem - (0 + k)) := by
      simpa only [Nat.zero_add, sw_lt B hi rem] using hr
    obtain ⟨u5, hstD, hu5pc, hu5_11, hu5_29, _, hp1lim, _, hregD, hmemD⟩ :=
      ucw_d_loop_spec hcode sh hsh i hi rem hrem (lim + 1) 0 r (by omega) hr_sum u4
        (rodataAt_of_memEq hro hmem4) hu4pc
        (by rw [hreg4 .x7 (by decide), hu3_7])
        (by rw [hreg_s4 .x11 (by decide), hx11])
        (by rw [hreg_s4 .x14 (by decide), hx14])
        hu4_28
        (by simp [hu4, ucwSymLim.res, RegFile.get, E.eval])
    set p := unrankDigit B i rem r 0 (lim + 1)
    have hreg_s5 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30, .x31] s u5 :=
      (hreg_s4.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem4 a)
    -- `[25..30]` ucwPick (final iteration: i + 1 = B.m, branch not taken -> [31])
    have hu5_12 : u5.getReg .x12 = outPtr := by rw [hreg_s5 .x12 (by decide), hx12]
    have hu5_13 : u5.getReg .x13 = BitVec.ofNat 64 B.m := by rw [hreg_s5 .x13 (by decide), hx13]
    have hu5_14 : u5.getReg .x14 = BitVec.ofNat 64 rem := by rw [hreg_s5 .x14 (by decide), hx14]
    have hu5_17 : u5.getReg .x17 = BitVec.ofNat 64 i := by rw [hreg_s5 .x17 (by decide), hx17]
    have haddr_sd : outPtr + (BitVec.ofNat 64 i <<< 3) = outPtr + BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (outPtr + BitVec.ofNat 64 (8 * i)).toNat = outPtr.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by unfold RODATA_LO at houtHi; omega)
    have hsubPick : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) ucwPick := by
      simpa [ucwPick] using CodeAt.sub hcode 25 6 (by decide)
    have hoblPick : ucwSymPick.res.obligs u5 := by
      simp only [Result.obligs, ucwSymPick.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu5_12, hu5_17, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr_sd, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8
        (by rw [haddr_toNat]; unfold RODATA_LO MEMORY_BYTES at *; omega)
        (by rw [haddr_toNat]; omega)
    have hstPick := symRun_reloc ucwSymPick ucwIndepPick hsubPick u5 hu5pc hoblPick
    set t := ucwSymPick.res.st.toState u5 _ with ht
    have hregPick : RegsPreserved unrankCwClob u5 t := SymState.regsPreserved ucwPresPick u5 _
    have hi1_add : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 B.m := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = B.m by omega]
    have hultF : (BitVec.ofNat 64 B.m).ult (BitVec.ofNat 64 B.m) = false := by simp [BitVec.ult]
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 31) := by
      simp only [ht, SymState.toState_pc, ucwSymPick.res, E.eval, BinOp.eval, CmpOp.eval,
        hu5_17, hu5_13, hi1_add, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hunr_eq : unrankRec B i rem r = p.1 :: unrankRec B (i + 1) (rem - p.1) p.2 := by
      conv_lhs => rw [unrankRec, dif_pos hi]
    refine ⟨t, 1 + 1 + kMin + 4 + (7 * (p.1 - 0) + 4) + 6, by omega,
      Steps.of_eq (hstI0.trans (hst11.trans (hstMin.trans (hstLim.trans (hstD.trans hstPick)))))
        (by simp [ucwSymI0.res, ucwSymLim.res, ucwSymPick.res]; omega)
        (by simp [ucwSymI0.res, ucwSymLim.res, ucwSymPick.res]; omega),
      htpc, ?_,
      (hreg_s5.mono (by decide)).trans hregPick (fun _ h => h) (fun _ h => h), ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.add_zero, hunr_eq, List.getD_cons_zero]
      simp only [ht, SymState.toState_getMem, ucwSymPick.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu5_12, hu5_17, hu5_29, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr_sd, BitVec.add_zero, ↓reduceIte]
    · intro a ha
      rw [ht, SymState.toState_getMem]
      have hne : ∀ kv ∈ ucwSymPick.res.st.mem, a ≠ kv.1.eval u5 := by
        intro kv hkv; simp only [ucwSymPick.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq
        have h0 := ha (outPtr.toNat + 8 * i, outPtr.toNat + 8 * B.m) (by simp)
        have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu5_12, hu5_17,
          show (3#64 : Word).toNat % 64 = 3 from rfl, haddr_sd, BitVec.add_zero, haddr_toNat] at h1
        omega
      rw [memEval_eq_of_ne u5 _ a hne, hmem5]
  | succ remI ih =>
    intro i rem r him hrem hr s hro hpc hx5 hx11 hx12 hx13 hx14 hx15 hx16 hx17
    have hi : i < B.m := by omega
    -- `[10]` add x6, x5, x17
    have hsubI0 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) ucwI0 := by
      simpa [ucwI0] using CodeAt.sub hcode 10 1 (by decide)
    have hstI0 := symRun_reloc ucwSymI0 ucwIndepI0 hsubI0 s hpc
      (by simp [Result.obligs, ucwSymI0.res, Oblig.all])
    set u1 := ucwSymI0.res.st.toState s _ with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [hu1, SymState.toState_pc, ucwSymI0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ucwMemI0 s _
    have hreg1 : RegsPreserved [.x6] s u1 := SymState.regsPreserved (by decide) s _
    have hu1_6 : u1.getReg .x6 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh + i) := by
      simp only [hu1, SymState.toState_getReg, ucwSymI0.res, RegFile.get, E.eval, BinOp.eval, hx5, hx17]
      rw [BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
    have hu1_6_ro : u1.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + i) := by
      rw [hu1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
      congr 1; change BitVec.ofNat 64 0x240 + BitVec.ofNat 64 _ = _; rw [bv_ofNat_add]; congr 1; omega
    -- `[11]` lbu x7, 0(x6)
    have hf11 : fetch image u1 = some (.base (.LBU .x7 .x6 0#12)) := by
      rw [CodeAt.fetch_at hcode 11 0x00034383#32 rfl u1 hu1pc]; rfl
    have hval11 : accessValid (u1.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [hu1_6_ro]; exact accessValid_rodata _ (by omega)
    have hst11 := Steps.of_lbu hf11 hval11
    set u2 := (u1.setReg .x7 ((u1.getByte (u1.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 12) := by
      rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hreg2 : RegsPreserved [.x7] u1 u2 := fun reg hreg => by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp))]
    have hcap_lt : B.caps ⟨i, hi⟩ ≤ 21 := bgsShape_cap_lt sh hsh i hi
    have hcap_eq : B.caps ⟨i, hi⟩ = (bgsShapeOf sh).caps ⟨i, hi⟩ := rfl
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (B.caps ⟨i, hi⟩) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        show u1.getByte (u1.getReg .x6 + signExtend12 0#12) = s.getByte (u1.getReg .x6) by
          simp only [MachineState.getByte, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hmem1],
        hu1_6, hro.bgsMeta_cap sh hsh i hi]
      exact bv_ofNat_zext8 _ (by omega)
    -- `[12..13]` min(caps[i], rem)
    set lim := min (B.caps ⟨i, hi⟩) rem
    have hmin_steps : ∃ u3 : MachineState, ∃ kMin : Nat, kMin ≤ 2 ∧ Steps image u2 kMin kMin u3 ∧
        u3.pc = base + BitVec.ofNat 64 (4 * 14) ∧ u3.getReg .x7 = BitVec.ofNat 64 lim ∧
        RegsPreserved [.x7] u2 u3 ∧ (∀ a, u3.getMem a = s.getMem a) := by
      have hsubBrL : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) ucwBrL := by
        simpa [ucwBrL] using CodeAt.sub hcode 12 1 (by decide)
      have hstBrL := symRun_reloc ucwSymBrL ucwIndepBrL hsubBrL u2 hu2pc
        (by simp [Result.obligs, ucwSymBrL.res, Oblig.all])
      set v1 := ucwSymBrL.res.st.toState u2 _ with hv1
      have hv1_14 : u2.getReg .x14 = BitVec.ofNat 64 rem := by
        rw [hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
      have hult : (BitVec.ofNat 64 (B.caps ⟨i, hi⟩)).ult (BitVec.ofNat 64 rem) =
          decide (B.caps ⟨i, hi⟩ < rem) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hlt : B.caps ⟨i, hi⟩ < rem
      · have hlim_eq : lim = B.caps ⟨i, hi⟩ := by omega
        refine ⟨v1, 1, by omega, Steps.of_eq hstBrL (by simp [ucwSymBrL.res]) (by simp [ucwSymBrL.res]),
          by simp only [hv1, SymState.toState_pc, ucwSymBrL.res, E.eval, CmpOp.eval,
               hu2_7, hv1_14, hult, decide_eq_true hlt, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
          by rw [SymState.regsPreserved ucwPresBrL u2 _ .x7 (by decide), hu2_7, hlim_eq],
          (SymState.regsPreserved ucwPresBrL u2 _).mono (by decide),
          fun a => by rw [SymState.memEq_of_nil ucwMemBrL, hmem2]⟩
      · have hlim_eq : lim = rem := by omega
        have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 13) := by
          simp only [hv1, SymState.toState_pc, ucwSymBrL.res, E.eval, CmpOp.eval,
            hu2_7, hv1_14, hult, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubMov : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) ucwMovL := by
          simpa [ucwMovL] using CodeAt.sub hcode 13 1 (by decide)
        have hstMov := symRun_reloc ucwSymMovL ucwIndepMovL hsubMov v1 hv1pc
          (by simp [Result.obligs, ucwSymMovL.res, Oblig.all])
        set v2 := ucwSymMovL.res.st.toState v1 _ with hv2
        refine ⟨v2, 2, le_rfl, Steps.of_eq (hstBrL.trans hstMov)
            (by simp [ucwSymBrL.res, ucwSymMovL.res]) (by simp [ucwSymBrL.res, ucwSymMovL.res]),
          by simp only [hv2, SymState.toState_pc, ucwSymMovL.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hv2, SymState.toState_getReg, ucwSymMovL.res, RegFile.get, E.eval, BinOp.eval,
               BitVec.add_zero, hlim_eq]
             rw [hv1, SymState.regsPreserved ucwPresBrL u2 _ .x14 (by decide), hv1_14],
          (SymState.regsPreserved ucwPresBrL u2 _).trans (SymState.regsPreserved (by decide) v1 _)
            (by decide) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil ucwMemMovL, SymState.memEq_of_nil ucwMemBrL, hmem2]⟩
    obtain ⟨u3, kMin, hkMin, hstMin, hu3pc, hu3_7, hreg3, hmem3⟩ := hmin_steps
    -- `[14..17]` ucwLim
    have hsubLim : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) ucwLim := by
      simpa [ucwLim] using CodeAt.sub hcode 14 4 (by decide)
    have hstLim := symRun_reloc ucwSymLim ucwIndepLim hsubLim u3 hu3pc
      (by simp [Result.obligs, ucwSymLim.res, Oblig.all])
    set u4 := ucwSymLim.res.st.toState u3 _ with hu4
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hu4, SymState.toState_pc, ucwSymLim.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil ucwMemLim, hmem3]
    have hreg4 : RegsPreserved [.x28, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hreg_s4 : RegsPreserved [.x6, .x7, .x28, .x29] s u4 :=
      (hreg1.mono (by decide)).trans
        ((hreg2.mono (by decide)).trans
          ((hreg3.mono (by decide)).trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hu4_28 : u4.getReg .x28 = DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i)) := by
      have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) := by
        rw [hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15 (by decide), hx15]
      have hu3_16 : u3.getReg .x16 = DATA_BASE + RO_SW_BASE := by
        rw [hreg3 .x16 (by decide), hreg2 .x16 (by decide), hreg1 .x16 (by decide), hx16]
      have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 i := by
        rw [hreg3 .x17 (by decide), hreg2 .x17 (by decide), hreg1 .x17 (by decide), hx17]
      simp only [hu4, SymState.toState_getReg, ucwSymLim.res, RegFile.get, E.eval, BinOp.eval,
        hu3_15, hu3_16, hu3_17, show (5#64 : Word).toNat % 64 = 5 from rfl]
      rw [bv_ofNat_add (bgsSwRowOf sh) i, bv_shl_ofNat_eq (bgsSwRowOf sh + i) 5 (by decide) (by omega),
        show (bgsSwRowOf sh + i) * 2 ^ 5 = 32 * (bgsSwRowOf sh + i) by omega]
    -- `[18..24]` d-loop
    have hr_sum : r < ∑ k ∈ Finset.range (lim + 1), sw B (i + 1) (rem - (0 + k)) := by
      simpa only [Nat.zero_add, sw_lt B hi rem] using hr
    obtain ⟨u5, hstD, hu5pc, hu5_11, hu5_29, _, hp1lim, hp2lt, hregD, hmemD⟩ :=
      ucw_d_loop_spec hcode sh hsh i hi rem hrem (lim + 1) 0 r (by omega) hr_sum u4
        (rodataAt_of_memEq hro hmem4) hu4pc
        (by rw [hreg4 .x7 (by decide), hu3_7])
        (by rw [hreg_s4 .x11 (by decide), hx11])
        (by rw [hreg_s4 .x14 (by decide), hx14])
        hu4_28
        (by simp [hu4, ucwSymLim.res, RegFile.get, E.eval])
    set p := unrankDigit B i rem r 0 (lim + 1)
    have hreg_s5 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30, .x31] s u5 :=
      (hreg_s4.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem4 a)
    -- `[25..30]` ucwPick (loops back to [10] since i + 1 < B.m)
    have hu5_12 : u5.getReg .x12 = outPtr := by rw [hreg_s5 .x12 (by decide), hx12]
    have hu5_13 : u5.getReg .x13 = BitVec.ofNat 64 B.m := by rw [hreg_s5 .x13 (by decide), hx13]
    have hu5_14 : u5.getReg .x14 = BitVec.ofNat 64 rem := by rw [hreg_s5 .x14 (by decide), hx14]
    have hu5_17 : u5.getReg .x17 = BitVec.ofNat 64 i := by rw [hreg_s5 .x17 (by decide), hx17]
    have haddr_sd : outPtr + (BitVec.ofNat 64 i <<< 3) = outPtr + BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (outPtr + BitVec.ofNat 64 (8 * i)).toNat = outPtr.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by unfold RODATA_LO at houtHi; omega)
    have hsubPick : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) ucwPick := by
      simpa [ucwPick] using CodeAt.sub hcode 25 6 (by decide)
    have hoblPick : ucwSymPick.res.obligs u5 := by
      simp only [Result.obligs, ucwSymPick.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu5_12, hu5_17, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr_sd, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8
        (by rw [haddr_toNat]; unfold RODATA_LO MEMORY_BYTES at *; omega)
        (by rw [haddr_toNat]; omega)
    have hstPick := symRun_reloc ucwSymPick ucwIndepPick hsubPick u5 hu5pc hoblPick
    set u6 := ucwSymPick.res.st.toState u5 _ with hu6
    have hregPick : RegsPreserved [.x14, .x17, .x30] u5 u6 := SymState.regsPreserved (by decide) u5 _
    have hi1_add : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hultT : (BitVec.ofNat 64 (i + 1)).ult (BitVec.ofNat 64 B.m) = true := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        decide_eq_true (by omega)]
    have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu6, SymState.toState_pc, ucwSymPick.res, E.eval, BinOp.eval, CmpOp.eval,
        hu5_17, hu5_13, hi1_add, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hmem6 : MemEqOutside [(outPtr.toNat + 8 * i, outPtr.toNat + 8 * (i + 1))] s u6 := by
      intro a ha
      have h0 := ha (outPtr.toNat + 8 * i, outPtr.toNat + 8 * (i + 1)) (by simp)
      rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
        intro kv hkv; simp only [ucwSymPick.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu5_12, hu5_17,
          show (3#64 : Word).toNat % 64 = 3 from rfl, haddr_sd, BitVec.add_zero, haddr_toNat] at h1
        omega), hmem5]
    have hro6 : RodataAt u6 := hro.of_memEqOutside hmem6 (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
    have hreg_s6 : RegsPreserved [.x6, .x7, .x11, .x14, .x17, .x28, .x29, .x30, .x31] s u6 :=
      (hreg_s5.mono (by decide)).trans (hregPick.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu6_14 : u6.getReg .x14 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [hu6, SymState.toState_getReg, ucwSymPick.res, RegFile.get, E.eval, BinOp.eval,
        hu5_14, hu5_29]
      exact bv_ofNat_sub (by omega) (by omega)
    have hu6_17 : u6.getReg .x17 = BitVec.ofNat 64 (i + 1) := by
      simp only [hu6, SymState.toState_getReg, ucwSymPick.res, RegFile.get, E.eval, BinOp.eval,
        hu5_17, hi1_add]
    have hu6_slot : u6.getMem (outPtr + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 p.1 := by
      simp only [hu6, SymState.toState_getMem, ucwSymPick.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu5_12, hu5_17, hu5_29, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr_sd, BitVec.add_zero, ↓reduceIte]
    obtain ⟨t, kT, hkT, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (i + 1) (rem - p.1) p.2 (by omega) (by omega) hp2lt u6 hro6 hu6pc
        (by rw [hreg_s6 .x5 (by decide), hx5])
        (by rw [hregPick .x11 (by decide), hu5_11])
        (by rw [hreg_s6 .x12 (by decide), hx12])
        (by rw [hreg_s6 .x13 (by decide), hx13])
        hu6_14
        (by rw [hreg_s6 .x15 (by decide), hx15])
        (by rw [hreg_s6 .x16 (by decide), hx16])
        hu6_17
    have hunr_eq : unrankRec B i rem r = p.1 :: unrankRec B (i + 1) (rem - p.1) p.2 := by
      conv_lhs => rw [unrankRec, dif_pos hi]
    refine ⟨t, 1 + 1 + kMin + 4 + (7 * (p.1 - 0) + 4) + 6 + kT, by omega,
      Steps.of_eq (hstI0.trans (hst11.trans (hstMin.trans (hstLim.trans (hstD.trans (hstPick.trans hstT))))))
        (by simp [ucwSymI0.res, ucwSymLim.res, ucwSymPick.res]; omega)
        (by simp [ucwSymI0.res, ucwSymLim.res, ucwSymPick.res]; omega),
      htpc, ?_,
      (hreg_s6.mono (by decide)).trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
    · intro j hj
      rw [hunr_eq]
      cases j with
      | zero =>
        rw [Nat.add_zero, List.getD_cons_zero]
        rw [hmemT (outPtr + BitVec.ofNat 64 (8 * i)) (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          left; rw [haddr_toNat]; omega)]
        exact hu6_slot
      | succ j' =>
        rw [List.getD_cons_succ, show i + (j' + 1) = (i + 1) + j' by omega]
        exact htMem j' (by omega)
    · intro a ha
      have h0 := ha (outPtr.toNat + 8 * i, outPtr.toNat + 8 * B.m) (by simp)
      rw [hmemT a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)]
      exact hmem6 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)

/-! ### Top-level `unrankCw_spec` -/

theorem unrankCw_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base)
    (sh rk : Nat) (hsh : sh < 3) (hrk : rk < (bgsShapeOf sh).N)
    (outPtr : Word) (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = outPtr) :
    let B := bgsShapeOf sh
    ∃ t : MachineState, ∃ k : Nat,
      k ≤ 11 + 18 * B.m + 7 * B.E ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i < B.m, t.getMem (outPtr + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((unrankRec B 0 B.E rk).getD i 0)) ∧
      RegsPreserved unrankCwClob s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * B.m)] s t := by
  intro B
  have hBm : B.m = (bgsShapeOf sh).m := rfl
  have hBE : B.E = (bgsShapeOf sh).E := rfl
  have hshB : B.m ≤ 4 ∧ 0 < B.m ∧ B.E ≤ 21 ∧ bgsSwRowOf sh + B.m ≤ 12 := bgsShape_bounds sh hsh
  have houtHi' : outPtr.toNat + 8 * B.m ≤ RODATA_LO := houtHi
  -- `[0..3]` ucwB0
  have hsub0 : CodeAt image base ucwB0 := by simpa [ucwB0] using CodeAt.sub hcode 0 4 (by decide)
  have hst0 := symRun_reloc ucwSym0 ucwIndep0 hsub0 s hpc
    (by simp [Result.obligs, ucwSym0.res, Oblig.all])
  set u1 := ucwSym0.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu1, SymState.toState_pc, ucwSym0.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil ucwMem0 s _
  have hreg1 : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved (by decide) s _
  have hu1_5 : u1.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
    simp only [hu1, SymState.toState_getReg, ucwSym0.res, RegFile.get, E.eval, BinOp.eval, ha0,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [bv_shl_ofNat_eq sh 3 (by decide) (by omega), show sh * 2 ^ 3 = 8 * sh by omega, BitVec.add_comm]
    congr 1
  have hfields := hro.bgsMeta_fields sh hsh
  have hro_off : ∀ off < 8,
      u1.getReg .x5 + signExtend12 (BitVec.ofNat 12 off) = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + off) := by
    intro off hoff
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hu1_5, hse]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_BGS_META]
    omega
  -- `[4]` lbu x13, 4(x5)
  have hf4 : fetch image u1 = some (.base (.LBU .x13 .x5 4#12)) := by
    rw [CodeAt.fetch_at hcode 4 0x0042c683#32 rfl u1 hu1pc]; rfl
  have hst4 := Steps.of_lbu hf4 (by rw [hro_off 4 (by decide)]; exact accessValid_rodata _ (by omega))
  set u2 := (u1.setReg .x13 ((u1.getByte (u1.getReg .x5 + signExtend12 4#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 5) := by
    rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hu2_5 : u2.getReg .x5 = u1.getReg .x5 := by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 B.m := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show u1.getByte (u1.getReg .x5 + signExtend12 4#12) = s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 4#64) by
        simp only [MachineState.getByte, hu1_5, show signExtend12 4#12 = 4#64 from rfl, hmem1],
      hfields.1]
    exact bv_ofNat_zext8 _ (by omega)
  -- `[5]` lbu x14, 5(x5)
  have hf5 : fetch image u2 = some (.base (.LBU .x14 .x5 5#12)) := by
    rw [CodeAt.fetch_at hcode 5 0x0052c703#32 rfl u2 hu2pc]; rfl
  have hst5 := Steps.of_lbu hf5 (by rw [hu2_5, hro_off 5 (by decide)]; exact accessValid_rodata _ (by omega))
  set u3 := (u2.setReg .x14 ((u2.getByte (u2.getReg .x5 + signExtend12 5#12)).zeroExtend 64)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 6) := by
    rw [hu3]; change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2]
  have hu3_5 : u3.getReg .x5 = u1.getReg .x5 := by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_5]
  have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 B.E := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show u2.getByte (u2.getReg .x5 + signExtend12 5#12) = s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 5#64) by
        simp only [MachineState.getByte, hu2_5, hu1_5, show signExtend12 5#12 = 5#64 from rfl, hmem2],
      hfields.2.1]
    exact bv_ofNat_zext8 _ (by omega)
  -- `[6]` lbu x15, 6(x5)
  have hf6 : fetch image u3 = some (.base (.LBU .x15 .x5 6#12)) := by
    rw [CodeAt.fetch_at hcode 6 0x0062c783#32 rfl u3 hu3pc]; rfl
  have hst6 := Steps.of_lbu hf6 (by rw [hu3_5, hro_off 6 (by decide)]; exact accessValid_rodata _ (by omega))
  set u4 := (u3.setReg .x15 ((u3.getByte (u3.getReg .x5 + signExtend12 6#12)).zeroExtend 64)).setPC (u3.pc + 4#64) with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 7) := by
    rw [hu4]; change u3.pc + 4#64 = _; rw [hu3pc, BitVec.add_assoc]; rfl
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
  have hu4_15 : u4.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show u3.getByte (u3.getReg .x5 + signExtend12 6#12) = s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 6#64) by
        simp only [MachineState.getByte, hu3_5, hu1_5, show signExtend12 6#12 = 6#64 from rfl, hmem3],
      hfields.2.2]
    exact bv_ofNat_zext8 _ (by omega)
  -- `[7..9]` ucwB1
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) ucwB1 := by
    simpa [ucwB1] using CodeAt.sub hcode 7 3 (by decide)
  have hst1 := symRun_reloc ucwSym1 ucwIndep1 hsub1 u4 hu4pc
    (by simp [Result.obligs, ucwSym1.res, Oblig.all])
  set u5 := ucwSym1.res.st.toState u4 _ with hu5
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu5, SymState.toState_pc, ucwSym1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil ucwMem1, hmem4]
  have hreg_u14 : RegsPreserved [.x13, .x14, .x15] u1 u4 := fun reg hreg => by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp)),
      hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp)),
      hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hreg (by subst h; simp))]
  have hreg_u45 : RegsPreserved [.x16, .x17] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hreg_s5 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s u5 :=
    (hreg1.mono (by decide)).trans
      ((hreg_u14.mono (by decide)).trans (hreg_u45.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  -- `[10..30]` outer loop
  have hrk_sw : rk < sw B 0 B.E := by rw [bgsShape_sw0 sh hsh]; exact hrk
  obtain ⟨u6, kL, hkL, hstL, hu6pc, hu6Mem, hregL, hmemL⟩ :=
    ucw_i_loop_spec hcode sh hsh outPtr hout8 houtHi (B.m - 1) 0 B.E rk (by omega) le_rfl hrk_sw u5
      (rodataAt_of_memEq hro hmem5) hu5pc
      (by rw [hreg_u45 .x5 (by decide), hreg_u14 .x5 (by decide), hu1_5])
      (by rw [hreg_s5 .x11 (by decide), ha1])
      (by rw [hreg_s5 .x12 (by decide), ha2])
      (by rw [hreg_u45 .x13 (by decide), hu4, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_13])
      (by rw [hreg_u45 .x14 (by decide), hu4, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_14])
      (by rw [hreg_u45 .x15 (by decide), hu4_15])
      (by simp [hu5, ucwSym1.res, RegFile.get, E.eval, DATA_BASE, RO_SW_BASE])
      (by simp [hu5, ucwSym1.res, RegFile.get, E.eval])
  -- `[31]` ret
  have hret := Steps.of_ret hcode 31 rfl u6 hu6pc
  have hregAll : RegsPreserved unrankCwClob s u6 :=
    (hreg_s5.mono (by decide)).trans hregL (fun _ h => h) (fun _ h => h)
  refine ⟨_, 4 + 1 + 1 + 1 + 3 + kL + 1, by omega,
    Steps.of_eq (hst0.trans (hst4.trans (hst5.trans (hst6.trans (hst1.trans (hstL.trans hret))))))
      (by simp [ucwSym0.res, ucwSym1.res]; omega) (by simp [ucwSym0.res, ucwSym1.res]; omega),
    by change u6.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    fun i hi => by rw [MachineState.getMem_setPC]; simpa only [Nat.zero_add] using hu6Mem i (by omega),
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      rw [MachineState.getMem_setPC]
      rw [hmemL a (by simpa only [Nat.mul_zero, Nat.add_zero] using ha), hmem5]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof
