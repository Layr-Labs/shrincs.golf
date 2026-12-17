-- Signer prefix preparation: LZ0 preBytes + FoldGen (odd1 & even) + scratch 0 = 1.
import ShrincsGolfCandidate.Match.Machine.DpSchedule

/-! # Unpack preBytes via LZ0, synthesize both fold tables via FoldGen, and initialize scratch -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {s t : MachineState}

def Blank (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 → s.getMem (W q) = 0#64

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t

abbrev prep1Code : List (BitVec 32) := (prepCode.drop 0).take 6
abbrev prep2Code : List (BitVec 32) := (prepCode.drop 6).take 7
abbrev prep3Code : List (BitVec 32) := (prepCode.drop 13).take 3
abbrev prep4Code : List (BitVec 32) := (prepCode.drop 17).take 6

shrincs_block prep1Block := symRun {} prep1Code 0x7f7c#64 7
shrincs_block prep2Block := symRun {} prep2Code 0x7f94#64 8
shrincs_block prep3Block := symRun {} prep3Code 0x7fb0#64 4
shrincs_block prep4Block := symRun {} prep4Code 0x7fc0#64 7

/-- Run `lz0Sub` (`Lz0.code ++ [ret]`) at `0x7fd8` and return to `s.getReg .x1 &&& ~~~1#64`. -/
theorem lz0_sub_run (hc : CodeAt im 0x7fd8 lz0Sub) (ops : List Lz0.LzOp) (src dst : Nat)
    (hne : ops ≠ []) (hsafe : Lz0.opsSafe src dst 0 ops = true)
    (hsrc_end : src + (Lz0.encOps ops).length ≤ MEMORY_BYTES)
    (hdst_end : dst + (Lz0.evalOps [] ops).length ≤ MEMORY_BYTES)
    (hsrc : Lz0.BytesAt s src (Lz0.encOps ops))
    (hpc : s.pc = 0x7fd8#64) (h10 : s.getReg .x10 = W src)
    (h11 : s.getReg .x11 = W dst) (h12 : s.getReg .x12 = W (dst + (Lz0.evalOps [] ops).length)) :
    ∃ t, Steps im s (Lz0.opsCost ops + 1) (Lz0.opsCost ops + 1) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      Lz0.BytesAt t dst (Lz0.evalOps [] ops) ∧
      Lz0.ByteFrame dst (dst + (Lz0.evalOps [] ops).length) s t ∧
      t.getReg .x10 = W (src + (Lz0.encOps ops).length) ∧
      t.getReg .x11 = W (dst + (Lz0.evalOps [] ops).length) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t := by
  have hcLz : CodeAt im 0x7fd8#64 Lz0.code := by
    have h := CodeAt.sub hc 0 34 (by decide)
    rw [show (0x7fd8 : Word) + BitVec.ofNat 64 (4 * 0) = 0x7fd8#64 from rfl,
      lz0Sub, List.drop_zero, List.take_left' Lz0.code_len] at h
    exact h
  obtain ⟨u, hu, hupc, hubytes, hufr, hu10, hu11, hupres⟩ :=
    Lz0.lz0_run hcLz ops src dst hne hsafe hsrc_end hdst_end hsrc hpc h10 h11 h12
  have hupc' : u.pc = 0x8060#64 := by rw [hupc]; rfl
  have hfret : fetch im u = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 34 0x00008067#32 (by decide) u (by rw [hupc']; rfl)]; rfl
  have hret := FoldGen.BootNtt.Steps.of_jalr_reg hfret
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), hu.trans hret, ?_, hubytes,
    hufr.congr (fun _ => rfl) (fun _ => MachineState.getMem_setPC), hu10, hu11, hupres⟩
  change u.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
  rw [hupres .x1 (by decide)]

private theorem eq_of_slices {xs ys : List Byte} {width count : Nat}
    (rows : ∀ i : Fin count, (xs.drop (i.val * width)).take width =
      (ys.drop (i.val * width)).take width)
    (tail : xs.drop (count * width) = ys.drop (count * width)) : xs = ys := by
  induction count generalizing xs ys with
  | zero => simpa using tail
  | succ n ih =>
    have head : xs.take width = ys.take width := by simpa using rows ⟨0, by omega⟩
    have rest : xs.drop width = ys.drop width := by
      apply ih
      · intro i
        simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using rows i.succ
      · simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using tail
    calc
      xs = xs.take width ++ xs.drop width := (List.take_append_drop _ _).symm
      _ = ys.take width ++ ys.drop width := by rw [head, rest]
      _ = ys := List.take_append_drop _ _

set_option maxHeartbeats 4000000 in
theorem folds_eq : (dataSections.take 2).flatMap Prod.snd =
    paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0) := by
  have hlen : 1 < dataSections.length := by decide
  have hodd : (dataSections.getD 0 (0, [])).2 = paddedFoldTable (row91 1) := by
    refine eq_of_slices (width := 172) (count := 9) ?_ (by decide +kernel)
    intro i; fin_cases i <;> decide +kernel
  have heven : (dataSections.getD 1 (0, [])).2 = paddedFoldTable (row91 0) := by
    refine eq_of_slices (width := 216) (count := 9) ?_ (by decide +kernel)
    intro i; fin_cases i <;> decide +kernel
  have h2 : dataSections.take 2 = [dataSections.getD 0 (0, []), dataSections.getD 1 (0, [])] := by
    rw [List.take_succ_eq_append_getElem hlen, List.take_one, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hlen]
    rfl
  rw [h2, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hodd, heven]

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x7f7c)
    (r : s.getReg .x2 = W 0xfff6a0) (empty : Blank s)
    (hPre : DataAt Lz0Data.preBytes 0xfff6a0 s)
    (hDesc : DataAt FoldGen.sgDesc 0xfffca0 s) :
    ∃ t, Steps im s 47955 53085 t ∧ t.pc = 0x7ccc ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ DataAt (Lz0.evalOps [] Lz0Data.preOps ++ (dataSections.take 2).flatMap Prod.snd) 0xff2970 t ∧
      MemEqOutside [(scratch 0, scratch 0 + 8), (0xff2970, 0xff4a40)] s t := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  -- 1. prep1Code: x10=0xfff6a0, x11=0xff2970, x12=0xff3c90, jal x1, 0x7fd8
  have hc1 : CodeAt im 0x7f7c#64 prep1Code := CodeAt.sub h.prep 0 6 (by decide)
  have hs1 : Steps im s 6 6 (prep1Block.res.toState s) := symRun_sound prep1Block hc1 s hp trivial
  let u1 := prep1Block.res.toState s
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu1_10 : u1.getReg .x10 = W 0xfff6a0 := by
    change s.getReg .x2 = W 0xfff6a0; exact r
  -- 2. lz0Sub on preOps: 0xfff6a0 -> 0xff2970..0xff3c90
  have hpm := Lz0Data.pre_meta
  have hsrc_all : Lz0.BytesAt u1 0xfff6a0 Lz0Data.preBytes :=
    (Lz0.dataAt_to_bytesAt hPre (by decide) (by rw [Lz0Data.preBytes_len]) (by rw [Lz0Data.preBytes_len]; decide)).congr hu1_mem
  have hsrc : Lz0.BytesAt u1 0xfff6a0 (Lz0.encOps Lz0Data.preOps) := fun i hi => by
    have h' := hsrc_all i (by rw [Lz0Data.preBytes, List.length_append]; omega)
    simpa [Lz0Data.preBytes, List.getElem_append_left hi] using h'
  obtain ⟨u2, hs2, hu2_pc, hu2_bytes, hu2_fr, hu2_10, hu2_11, -⟩ :=
    lz0_sub_run h.lz0 Lz0Data.preOps 0xfff6a0 0xff2970 hpm.1 hpm.2.1
      (by rw [hpm.2.2.1]; decide) (by rw [hpm.2.2.2.1]; decide) hsrc rfl hu1_10 rfl
      (by rw [hpm.2.2.2.1]; rfl)
  rw [hpm.2.2.2.2] at hs2
  rw [hpm.2.2.1] at hu2_10
  rw [hpm.2.2.2.1] at hu2_fr hu2_11
  have hu2_pc' : u2.pc = 0x7f94#64 := by rw [hu2_pc, show u1.getReg .x1 = 0x7f94#64 from rfl]; rfl
  have hu2_pre : DataAt (Lz0.evalOps [] Lz0Data.preOps) 0xff2970 u2 :=
    Lz0.bytesAt_to_dataAt hu2_bytes (by decide) (by rw [hpm.2.2.2.1]) (by rw [hpm.2.2.2.1]; decide)
  have hu2_out : MemEqOutside [(0xff2970, 0xff3c90)] s u2 := fun k hk => by
    simp only [List.mem_singleton, forall_eq] at hk
    exact (hu2_fr.mem k (by omega)).trans (hu1_mem k)
  -- 3. prep2Code: x2=0xfffca0, x10=0xff3c90, x30=32768, x31=72, x12=42, x13=7, jal x1, 0x8064
  have hc2 : CodeAt im 0x7f94#64 prep2Code := CodeAt.sub h.prep 6 7 (by decide)
  have hs3 : Steps im u2 7 7 (prep2Block.res.toState u2) := symRun_sound prep2Block hc2 u2 hu2_pc' trivial
  let u3 := prep2Block.res.toState u2
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
  have hu3_2 : u3.getReg .x2 = W 0xfffca0 := by
    change u2.getReg .x10 + 7#64 = W 0xfffca0; rw [hu2_10]; rfl
  have hu3_10 : u3.getReg .x10 = W 0xff3c90 := by
    change u2.getReg .x11 = W 0xff3c90; exact hu2_11
  -- 4. tab_run odd1: 0xff3c90..0xff42a0
  have hdesc_odd : ∀ i < 9, (u3.getHalfword (W (0xfffca0 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    have e0 : u3.getHalfword (W (0xfffca0 + 2 * i)) = s.getHalfword (W (0xfffca0 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu3_mem, hu2_out _ (by simp; rw [FoldGen.align_toNat (by omega)]; omega)]
    rw [e0, FoldGen.half_of_dataAt hDesc (by decide) (by rw [FoldGen.sgDesc_length]; decide) i
      (by rw [FoldGen.sgDesc_length]; omega), FoldGen.sgDesc_odd_halves i hi]
  obtain ⟨u4, hs4, hu4_pc, hw4, hu4_10, hu4_2, hu4_pres⟩ :=
    FoldGen.tab_run h.tab (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffca0) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u3 rfl hu3_2 hu3_10 rfl rfl rfl rfl hdesc_odd
  have hu4_pc' : u4.pc = 0x7fb0#64 := by rw [hu4_pc, show u3.getReg .x1 = 0x7fb0#64 from rfl]; rfl
  have hu4_30 : u4.getReg .x30 = W 32768 := hu4_pres .x30 (by decide)
  have hu4_31 : u4.getReg .x31 = W 72 := hu4_pres .x31 (by decide)
  -- 5. prep3Code: x12=53, x13=6, jal x1, 0x8064
  have hc3 : CodeAt im 0x7fb0#64 prep3Code := CodeAt.sub h.prep 13 3 (by decide)
  have hs5 : Steps im u4 3 3 (prep3Block.res.toState u4) := symRun_sound prep3Block hc3 u4 hu4_pc' trivial
  let u5 := prep3Block.res.toState u4
  have hu5_mem : ∀ q, u5.getMem q = u4.getMem q := SymState.memEq_of_nil rfl u4 _
  have hu5_rp : RegsPreserved [.x1, .x12, .x13] u4 u5 := SymState.regsPreserved rfl u4 _
  have hu5_2 : u5.getReg .x2 = W 0xfffcb2 := (hu5_rp .x2 (by decide)).trans hu4_2
  have hu5_10 : u5.getReg .x10 = W 0xff42a0 := (hu5_rp .x10 (by decide)).trans hu4_10
  -- 6. tab_run even: 0xff42a0..0xff4a3c
  have hdesc_even : ∀ i < 9, (u5.getHalfword (W (0xfffcb2 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have hlen4 : (FoldGen.tabCells 7 43 FoldGen.descOdd).length = 388 := by
      rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
    have e0 : u5.getHalfword (W (0xfffcb2 + 2 * i)) = s.getHalfword (W (0xfffcb2 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu5_mem, hw4.keys _ (Or.inr (by rw [hlen4, FoldGen.align_toNat (by omega)]; omega)),
        hu3_mem, hu2_out _ (by simp; rw [FoldGen.align_toNat (by omega)]; omega)]
    rw [e0, show 0xfffcb2 + 2 * i = 0xfffca0 + 2 * (i + 9) by omega,
      FoldGen.half_of_dataAt hDesc (by decide) (by rw [FoldGen.sgDesc_length]; decide) (i + 9)
        (by rw [FoldGen.sgDesc_length]; omega),
      FoldGen.sgDesc_even_halves i hi]
  obtain ⟨u6, hs6, hu6_pc, hw6, hu6_10, -, -⟩ :=
    FoldGen.tab_run h.tab (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffcb2) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u5 rfl hu5_2 hu5_10 rfl rfl
      ((hu5_rp .x30 (by decide)).trans hu4_30) ((hu5_rp .x31 (by decide)).trans hu4_31) hdesc_even
  have hu6_pc' : u6.pc = 0x7fbc#64 := by rw [hu6_pc, show u5.getReg .x1 = 0x7fbc#64 from rfl]; rfl
  -- 7. sw x0, 0(x10) at 0x7fbc -> writes 0 at 0xff4a3c
  have hfsw : fetch im u6 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at h.prep 16 0x00052023#32 (by decide) u6 (by rw [hu6_pc']; rfl)]; rfl
  have hs7 := FoldGen.step_sw hfsw (p := 0xff4a3c) (v := 0)
    (by rw [hu6_10]; rfl) rfl (by decide) (by decide)
  let u7 := (u6.setWord32 (W 0xff4a3c) (BitVec.ofNat 32 0)).setPC (u6.pc + 4)
  have hu7_pc : u7.pc = 0x7fc0#64 := by change u6.pc + 4 = _; rw [hu6_pc']; rfl
  have hu7_10 : u7.getReg .x10 = W 0xff4a3c := hu6_10
  -- 8. prep4Code: x9=0xff4a40, x11=scratch 0, sd 1 at scratch 0, j 0x7ccc
  have hc4 : CodeAt im 0x7fc0#64 prep4Code := CodeAt.sub h.prep 17 6 (by decide)
  have hs8 : Steps im u7 6 6 (prep4Block.res.toState u7) :=
    symRun_sound prep4Block hc4 u7 hu7_pc (by simp only [prep4Block.res, Result.obligs, Oblig.all])
  let t := prep4Block.res.toState u7
  have ht_9 : t.getReg .x9 = W 0xff4a40 := by
    change u7.getReg .x10 + 4#64 = W 0xff4a40; rw [hu7_10]; rfl
  have ht_s0 : t.getMem (W (scratch 0)) = 1#64 := by
    rw [show t = prep4Block.res.st.toState u7 (prep4Block.res.pc.eval u7) from rfl, SymState.toState_getMem]; rfl
  have ht_fr8 : MemEqOutside [(scratch 0, scratch 0 + 8)] u7 t := by
    change MemEqOutside _ u7 (prep4Block.res.st.toState u7 (prep4Block.res.pc.eval u7))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [prep4Block.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst kv
    have out := hb _ (List.mem_cons_self ..)
    rintro rfl
    exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨ scratch 0 + 8 ≤ (W (scratch 0)).toNat)) out
  -- Combine frames s -> u7 -> t
  have hlen4 : (FoldGen.tabCells 7 43 FoldGen.descOdd).length = 388 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have hlen6 : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have hfr_u7 : MemEqOutside [(0xff2970, 0xff4a40)] s u7 := fun k hk => by
    simp only [List.mem_singleton, forall_eq] at hk
    have h76 : u7.getMem k = u6.getMem k := by
      change (u6.setWord32 (W 0xff4a3c) _).getMem k = u6.getMem k
      exact FoldGen.key_setWord32 u6 _ (by decide) k (by omega)
    have h64 : u6.getMem k = u4.getMem k := by
      rw [hw6.keys k (by rw [hlen6]; omega), hu5_mem]
    have h42 : u4.getMem k = u2.getMem k := by
      rw [hw4.keys k (by rw [hlen4]; omega), hu3_mem]
    rw [h76, h64, h42, hu2_out k (by simp; omega)]
  have hfr_all : MemEqOutside [(scratch 0, scratch 0 + 8), (0xff2970, 0xff4a40)] s t := fun k hk => by
    simp only [List.forall_mem_cons] at hk
    exact (ht_fr8 k (by simpa using hk.1)).trans (hfr_u7 k (by simpa using hk.2.1))
  -- Prove DataAt for pre, odd1, even at t
  have ht_pre : DataAt (Lz0.evalOps [] Lz0Data.preOps) 0xff2970 t := by
    apply keep_data hu2_pre _ (by rw [hpm.2.2.2.1]; decide)
    intro x hx1 hx2
    rw [hpm.2.2.2.1] at hx2
    have h76 : u7.getMem x = u6.getMem x :=
      FoldGen.key_setWord32 u6 _ (by decide) x (by omega)
    rw [ht_fr8 x (by simp [scratch]; omega), h76, hw6.keys x (by rw [hlen6]; omega),
      hu5_mem, hw4.keys x (by rw [hlen4]; omega), hu3_mem]
  have ht_odd : DataAt (paddedFoldTable (row91 1)) 0xff3c90 t := by
    rw [← FoldGen.tabWords_odd1]
    have hu4_odd : DataAt (wordsLE (FoldGen.pairWords (FoldGen.tabCells 7 43 FoldGen.descOdd))) 0xff3c90 u4 :=
      FoldGen.dataAt_of_cells hw4.cells (by decide) (by rw [hlen4]; decide)
    apply keep_data hu4_odd _ (by rw [FoldGen.wordsLE_length', FoldGen.pairWords_length, hlen4]; decide)
    intro x hx1 hx2
    rw [FoldGen.wordsLE_length', FoldGen.pairWords_length, hlen4] at hx2
    have h76 : u7.getMem x = u6.getMem x :=
      FoldGen.key_setWord32 u6 _ (by decide) x (by omega)
    rw [ht_fr8 x (by simp [scratch]; omega), h76, hw6.keys x (by rw [hlen6]; omega), hu5_mem]
  have ht_even : DataAt (paddedFoldTable (row91 0)) 0xff42a0 t := by
    rw [← FoldGen.tabWords_even]
    have hcells7 : ∀ g < (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).length,
        FoldGen.w32 u7 (0xff42a0 + 4 * g) = (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD g 0 := by
      intro g hg
      rw [List.length_append, List.length_singleton, hlen6] at hg
      have hw32 : FoldGen.w32 u7 (0xff42a0 + 4 * g) =
          if 0xff42a0 + 4 * g = 0xff4a3c then 0 else FoldGen.w32 u6 (0xff42a0 + 4 * g) :=
        FoldGen.w32_setWord32 u6 (BitVec.ofNat 32 0) (by decide) (by decide) (by omega) (by omega)
      rw [hw32]
      by_cases hlast : g = 487
      · subst hlast; simp [hlen6]
      · rw [if_neg (by omega), hw6.cells g (by rw [hlen6]; omega),
          List.getD_eq_getElem _ _ (by rw [hlen6]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hlen6]; omega),
          List.getElem_append_left (by rw [hlen6]; omega)]
    have hu7_even : DataAt (wordsLE (FoldGen.pairWords (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]))) 0xff42a0 u7 :=
      FoldGen.dataAt_of_cells hcells7 (by decide) (by rw [List.length_append, hlen6]; decide)
    apply keep_data hu7_even _ (by rw [FoldGen.wordsLE_length', FoldGen.pairWords_length, List.length_append, hlen6]; decide)
    intro x hx1 hx2
    rw [FoldGen.wordsLE_length', FoldGen.pairWords_length, List.length_append, hlen6] at hx2
    exact ht_fr8 x (by simp [scratch]; omega)
  have ht_folds : DataAt ((dataSections.take 2).flatMap Prod.snd) 0xff3c90 t := by
    rw [folds_eq]
    exact joinData ht_odd ht_even (by rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length, hlen4])
      (by rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length, hlen4])
  have ht_all : DataAt (Lz0.evalOps [] Lz0Data.preOps ++ (dataSections.take 2).flatMap Prod.snd) 0xff2970 t :=
    joinData ht_pre ht_folds (by rw [hpm.2.2.2.1]) (by rw [hpm.2.2.2.1])
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 →
      (q < scratch 0 ∨ scratch 0 + 8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [hfr_all (W q) (by
      simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (by omega : q < 2 ^ 64)]
      exact ⟨e, Or.inl v, by simp⟩), empty q l v]
  refine ⟨t, Steps.of_eq (((((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7).trans hs8)
    (by unfold FoldGen.tabSteps; norm_num) (by unfold FoldGen.tabCycles; norm_num),
    rfl, rfl, ht_9, ?_, ?_, ht_all, hfr_all⟩
  · intro w p i hi
    rw [WDp.count, Nat.zero_sub]
    cases i with
    | zero => exact ht_s0
    | succ i =>
      rw [zero _ (by unfold scratch; omega) (by unfold scratch; omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch; omega) (by unfold scratch; omega) (by unfold scratch; omega)

end ShrincsGolfCandidate.S2769.Machine.DpBoot
