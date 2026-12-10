import ShrincsGolfCandidate.M167_2832.Machine.SmallMix
import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

/-!
# `unpack_sig[98..104]`: the 37 Merkle digits `144..180` (`VfUnpackSigTail.lean`)

After the `134^4` loop 8 limbs are left:
1. `[98]`: end address of the digits.
2. `[99..104]` (`us_mix_loop`): one digit of radix 67 per pass.

`us_mix_spec` is the whole stage.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.SmallMix

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def utInit : List (BitVec 32) := (CODE_unpack_sig.drop 89).take 1
private def utPre  : List (BitVec 32) := (CODE_unpack_sig.drop 90).take 2
private def utPost : List (BitVec 32) := (CODE_unpack_sig.drop 93).take 3

shrincs_block utSymInit := symRun {} utInit 0x1000#64 3
shrincs_block utSymPre  := symRun {} utPre  0x1000#64 4
shrincs_block utSymPost := symRun {} utPost 0x1000#64 8

private theorem utIndepInit : allPcIndep utInit = true := rfl
private theorem utIndepPre  : allPcIndep utPre  = true := rfl
private theorem utIndepPost : allPcIndep utPost = true := rfl

private theorem utMemInit : utSymInit.res.st.mem = [] := rfl
private theorem utMemPre  : utSymPre.res.st.mem  = [] := rfl

/-- Digit `i` of a mixed-radix decoding. -/
theorem decode_getD (L : List Nat) : ∀ (v i : Nat), i < L.length →
    (FracCodec.decode L v).getD i 0 = v / (L.take i).prod % L.getD i 0 := by
  induction L with
  | nil => intro v i hi; simp at hi
  | cons r L ih =>
    intro v i hi
    cases i with
    | zero => simp [FracCodec.decode_cons]
    | succ i =>
      rw [FracCodec.decode_cons, List.getD_cons_succ, List.getD_cons_succ, List.take_succ_cons, List.prod_cons,
        ← Nat.div_div_eq_div_mul]
      exact ih (v / r) i (by simpa using hi)

theorem take_succ_prod (L : List Nat) (i : Nat) (hi : i < L.length) :
    (L.take (i + 1)).prod = (L.take i).prod * L.getD i 0 := by
  rw [List.take_add_one, List.prod_append, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  simp

private theorem digAddr_toNat (i : Nat) (hi : i < 200) :
    (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
  rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem take144_prod : (smallRadList.take 144).prod = smallHeadList.prod * 141 ^ 5 * 134 ^ 128 := by
  have hl : (smallHeadList ++ List.replicate 5 141 ++ List.replicate 128 134).length = 144 := by
    simp only [List.length_append, List.length_replicate, smallHeadList_len]
  rw [smallRadList_eq_split, smallTailList, ← List.append_assoc, List.take_left' hl]
  simp only [List.prod_append, List.prod_replicate]

/-- Pass `[99..104]` for digit `144 + j`. -/
private theorem us_mix_step {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig) (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat)
    (j : Nat) (hj : j < 37) (s : MachineState)
    (hlimbs : LimbsInMem s 8 (v0 / (smallRadList.take (144 + j)).prod))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (144 + j))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 90))
    (hx9 : s.getReg .x9 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 181))
    (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j))) :
    ∃ u : MachineState,
      Steps image s 78 126 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * (if j + 1 < 37 then 90 else 96)) ∧
      u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + (j + 1))) ∧
      LimbsInMem u 8 (v0 / (smallRadList.take (144 + (j + 1))).prod) ∧
      SmallDigsInMem u (FracCodec.decode smallRadList v0) (144 + (j + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x18, .x28, .x29] s u ∧
      MemEqOutside [(0x1800, 0x1840), (0x1a00 + 8 * (144 + j), 0x1a00 + 8 * (144 + (j + 1)))] s u := by
  have hlenR : 144 + j < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
  have hrad := merkleRad_eq j hj
  -- `[99..101]` divide
  have hstN := symRun_reloc utSymPre utIndepPre (CodeAt.sub hcode 90 2 (by decide)) s hpc
    (by simp [Result.obligs, utSymPre.res, Oblig.all])
  set u3 := utSymPre.res.st.toState s _ with hu3
  have hregN : RegsPreserved [.x10, .x11] s u3 := SymState.regsPreserved (by decide) s _
  have hmemN : ∀ a, u3.getMem a = s.getMem a := SymState.memEq_of_nil utMemPre s _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 92) := by
    simp only [hu3, SymState.toState_pc, utSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf : fetch image u3 = some (.base (.JAL .x1 0x1ffe50#21)) := by
    rw [CodeAt.fetch_at hcode 92 0xe51ff0ef#32 (by decide) u3 hu3pc]; rfl
  have hjal := Steps.of_jal_ra hf
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ffe50#21) with hu4
  have hu4pc : u4.pc = base - 0x40#64 := by
    change u3.pc + signExtend21 0x1ffe50#21 = base - 0x40#64
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 92) + signExtend21 0x1ffe50#21 = -0x40#64 by decide,
      ← sub_eq_add_neg]
  set curV := v0 / (smallRadList.take (144 + j)).prod with hcurV
  have hregJ : RegsPreserved [.x1] u3 u4 := fun r hr => by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemN]
  obtain ⟨u5, hstD, hu5pc, hu5_10, hlimbs5, hregD, hmemD⟩ :=
    divmodLimbs32_spec hdml 8 curV 67 (by decide) (by decide) (by decide) (by decide)
      u4 hu4pc ⟨hlimbs.1, fun i hi => by rw [hmem4]; exact hlimbs.2 i hi⟩
      (by rw [hregJ .x10 (by decide)]; simp [hu3, utSymPre.res, RegFile.get, E.eval])
      (by rw [hregJ .x11 (by decide)]; simp [hu3, utSymPre.res, RegFile.get, E.eval])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 93) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
    exact jal_ret_pc_eq hbase4 92 (by decide)
  have hreg5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29] s u5 :=
    ((hregN.mono (by decide)).trans
      (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu5_9 : u5.getReg .x9 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 181) := by rw [hreg5 .x9 (by decide), hx9]
  have hu5_18 : u5.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j)) := by
    rw [hreg5 .x18 (by decide), hx18]
  -- `[102..104]` store the digit
  have haj := digAddr_toNat (144 + j) (by omega)
  have hstQ := symRun_reloc utSymPost utIndepPost (CodeAt.sub hcode 93 3 (by decide)) u5 hu5pc'
    (by simp only [Result.obligs, utSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu5_18, BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8 (by rw [haj]; unfold MEMORY_BYTES; omega) (by rw [haj]; omega))
  set u6 := utSymPost.res.st.toState u5 _ with hu6
  have hregQ : RegsPreserved [.x18] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemQ : MemEqOutside [(0x1a00 + 8 * (144 + j), 0x1a00 + 8 * (144 + (j + 1)))] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [utSymPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu5_18, BitVec.add_zero] at h1
      rw [haj] at h1; omega)]
  have hmem6 : MemEqOutside [(0x1800, 0x1840), (0x1a00 + 8 * (144 + j), 0x1a00 + 8 * (144 + (j + 1)))] s u6 := by
    intro a ha
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
        hmemD a (by intro r hr; simp at hr; subst hr; omega), hmem4]
  have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j)) + 8#64 =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + (j + 1))) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
    exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
  have hult_eq : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + (j + 1)))).ult
      (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 181)) = decide (j + 1 < 37) := by
    rw [BitVec.ult, digAddr_toNat _ (by omega), digAddr_toNat _ (by decide), decide_eq_decide]; omega
  refine ⟨u6, Steps.of_eq (hstN.trans (hjal.trans (hstD.trans hstQ))) rfl rfl,
    ?_, ?_, ?_, fun i hi => ?_, (hreg5.mono (by decide)).trans (hregQ.mono (by decide)) (fun _ h => h) (fun _ h => h), hmem6⟩
  · simp only [hu6, SymState.toState_pc, utSymPost.res, E.eval, BinOp.eval, CmpOp.eval, hu5_18, hu5_9, hnext18, hult_eq]
    by_cases h : j + 1 < 37
    · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
  · simp only [hu6, SymState.toState_getReg, utSymPost.res, RegFile.get, E.eval, BinOp.eval, hu5_18, hnext18]
  · have he : curV / 67 = v0 / (smallRadList.take (144 + (j + 1))).prod := by
      rw [hcurV, Nat.div_div_eq_div_mul, ← Nat.add_assoc, take_succ_prod _ _ hlenR, hrad]
    rw [← he]
    exact hlimbs5.of_memEqOutside (by decide) hmemQ (by intro r hr; simp at hr; subst hr; omega)
  · by_cases hij : i < 144 + j
    · have ha := digAddr_toNat i (by omega)
      rw [hmem6 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
      exact hdigs i hij
    · obtain rfl : i = 144 + j := by omega
      rw [decode_getD _ _ _ hlenR, hrad, ← hcurV]
      simp only [hu6, SymState.toState_getMem, utSymPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu5_18, hu5_10, BitVec.add_zero, ↓reduceIte]

/-- Loop `[99..104]`: digits `144 + j .. 180`, 8 limbs. -/
private theorem us_mix_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig) (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) :
    ∀ (rem j : Nat) (_hjr : j + (rem + 1) = 37) (s : MachineState),
      LimbsInMem s 8 (v0 / (smallRadList.take (144 + j)).prod) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (144 + j) →
      s.pc = base + BitVec.ofNat 64 (4 * 90) →
      s.getReg .x9 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 181) →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + j)) →
      ∃ t : MachineState,
        Steps image s (78 * (rem + 1)) (126 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 96) ∧
        LimbsInMem t 8 (v0 / smallRadList.prod) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 181 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1840), (0x1a00 + 8 * (144 + j), 0x1a00 + 8 * 181)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j hjr s hlimbs hdigs hpc hx9 hx18
    obtain rfl : j = 36 := by omega
    obtain ⟨u, hst, hupc, _, hl, hd, hreg, hmem⟩ :=
      us_mix_step hcode hdml hbase4 v0 36 (by decide) s hlimbs hdigs hpc hx9 hx18
    have hall : smallRadList.take (144 + (36 + 1)) = smallRadList :=
      List.take_of_length_le (by rw [smallRadList_length])
    rw [hall] at hl
    exact ⟨u, hst, by simpa using hupc, hl, hd, hreg, hmem⟩
  | succ rem ih =>
    intro j hjr s hlimbs hdigs hpc hx9 hx18
    obtain ⟨u, hst, hupc, hu18, hl, hd, hreg, hmem⟩ :=
      us_mix_step hcode hdml hbase4 v0 j (by omega) s hlimbs hdigs hpc hx9 hx18
    obtain ⟨t, hst', htpc, htl, htd, hreg', hmem'⟩ :=
      ih (j + 1) (by omega) u hl hd (by simpa [show j + 1 < 37 by omega] using hupc)
        (by rw [hreg .x9 (by decide), hx9]) hu18
    exact ⟨t, Steps.of_eq (hst.trans hst') (by omega) (by omega), htpc, htl, htd,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmem' a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

def usTailClob : List Reg := [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x18, .x28, .x29]

/-- `CODE_unpack_sig[98..104]`: digits `144..180`, then the limbs hold the quotient by the full radix product. -/
theorem us_mix_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) (s : MachineState)
    (hlimbs : LimbsInMem s 8 (v0 / (smallHeadList.prod * 141 ^ 5 * 134 ^ 128)))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) 144)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 89))
    (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 144))
    (hx19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s 2887 4663 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 96) ∧
      LimbsInMem t 8 (v0 / smallRadList.prod) ∧
      SmallDigsInMem t (FracCodec.decode smallRadList v0) 181 ∧
      RegsPreserved usTailClob s t ∧
      MemEqOutside [(0x1800, 0x1840), (0x1e80, 0x1fa8)] s t := by
  have hstA := symRun_reloc utSymInit utIndepInit (CodeAt.sub hcode 89 1 (by decide)) s hpc
    (by simp [Result.obligs, utSymInit.res, Oblig.all])
  set u1 := utSymInit.res.st.toState s _ with hu1
  have hregA : RegsPreserved [.x9] s u1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil utMemInit s _
  obtain ⟨t, hst, htpc, hl2, hd2, hreg2, hmem2⟩ :=
    us_mix_loop hcode hdml hbase4 v0 36 0 (by decide) u1
      (by rw [Nat.add_zero, take144_prod]; exact ⟨hlimbs.1, fun i hi => by rw [hmem1]; exact hlimbs.2 i hi⟩)
      (fun i hi => by rw [hmem1]; exact hdigs i hi)
      (by simp only [hu1, SymState.toState_pc, utSymInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, utSymInit.res, RegFile.get, E.eval, BinOp.eval, hx19])
      (by rw [hregA .x18 (by decide), hx18])
  exact ⟨t, Steps.of_eq (hstA.trans hst) rfl rfl, htpc, hl2, hd2,
    (hregA.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by rw [hmem2 a ha, hmem1]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail
