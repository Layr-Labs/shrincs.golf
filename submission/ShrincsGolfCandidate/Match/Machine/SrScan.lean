import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.Match.Machine.SrTwins

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 8000

private def compareLow : List (BitVec 32) := (CODE_KG_twin_scan.drop 10).take 2
private def compareHigh : List (BitVec 32) := (CODE_KG_twin_scan.drop 12).take 2
private def markTwo : List (BitVec 32) := (CODE_KG_twin_scan.drop 14).take 8
private def nextEarlier : List (BitVec 32) := (CODE_KG_twin_scan.drop 22).take 2
private def nextOuter : List (BitVec 32) := (CODE_KG_twin_scan.drop 24).take 3
private def readOuter : List (BitVec 32) := (CODE_KG_twin_scan.drop 7).take 3

shrincs_block compareLowSym := symRun {} compareLow 0x1000#64 3
shrincs_block compareHighSym := symRun {} compareHigh 0x1000#64 3
shrincs_block markTwoSym := symRun { noAlias := true } markTwo 0x1000#64 9
shrincs_block nextEarlierSym := symRun {} nextEarlier 0x1000#64 3
shrincs_block nextOuterSym := symRun {} nextOuter 0x1000#64 4
shrincs_block readOuterSym := symRun {} readOuter 0x1000#64 4

private theorem compare_low_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 10)
    (hmem : Ok (s.getReg .x7)) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = ad b (if s.getMem (s.getReg .x7) = s.getReg .x5 then 12 else 22) ∧
      RegsPreserved [.x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have step := symRun_reloc compareLowSym rfl (CodeAt.sub hc 10 2 (by decide)) s hpc (by
    simp only [Result.obligs, compareLowSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    simpa only [BitVec.add_zero] using hmem)
  refine ⟨_, step, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, compareLowSym.res, E.eval, CmpOp.eval, BinOp.eval, bne_iff_ne]
  by_cases h : s.getMem (s.getReg .x7) = s.getReg .x5
  · rw [if_pos h, if_neg (fun e => e h.symm)]
    exact bv_reloc_off b 40#64 _ 48#64 rfl
  · rw [if_neg h, if_pos (Ne.symm h)]
    exact bv_reloc_off b 40#64 _ 88#64 rfl

private theorem compare_high_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 12)
    (hmem : Ok (s.getReg .x7 + 8#64)) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = ad b (if s.getMem (s.getReg .x7 + 8#64) = s.getReg .x6 then 14 else 22) ∧
      RegsPreserved [.x28] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have step := symRun_reloc compareHighSym rfl (CodeAt.sub hc 12 2 (by decide)) s hpc (by
    simp only [Result.obligs, compareHighSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    exact hmem)
  refine ⟨_, step, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, compareHighSym.res, E.eval, CmpOp.eval, BinOp.eval, bne_iff_ne]
  by_cases h : s.getMem (s.getReg .x7 + 8#64) = s.getReg .x6
  · rw [if_pos h, if_neg (fun e => e h.symm)]
    exact bv_reloc_off b 48#64 _ 56#64 rfl
  · rw [if_neg h, if_pos (Ne.symm h)]
    exact bv_reloc_off b 48#64 _ 88#64 rfl

private theorem mark_two_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 14)
    (hi : Ok (s.getReg .x7 + 16#64)) (hj : Ok (s.getReg .x14 + 16#64))
    (hne : s.getReg .x7 + 16#64 ≠ s.getReg .x14 + 16#64) (hm : s.getReg .x30 = tbit) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = ad b 24 ∧ t.getReg .x17 = 1#64 ∧
      RegsPreserved [.x17,.x28] s t ∧
      (∀ a, t.getMem a =
        if a = s.getReg .x14 + 16#64 ∨ a = s.getReg .x7 + 16#64 then s.getMem a ||| tbit else s.getMem a) := by
  have step := symRun_reloc markTwoSym rfl (CodeAt.sub hc 14 8 (by decide)) s hpc (by
    simp only [Result.obligs, markTwoSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    exact ⟨Ne.symm hne, hj, hi⟩)
  refine ⟨_, step, ?_, rfl, SymState.regsPreserved rfl s _, ?_⟩
  · simp only [SymState.toState_pc, markTwoSym.res, E.eval]
    exact bv_reloc_off b 56#64 _ 96#64 rfl
  · have hn : s.getReg .x7 ≠ s.getReg .x14 := fun e => hne (congrArg (· + 16#64) e)
    intro a
    simp only [SymState.toState_getMem, markTwoSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hm]
    by_cases h : a = s.getReg .x14 + 16#64
    · simp [h]
    · by_cases h' : a = s.getReg .x7 + 16#64
      · simp [h, h', hn]
      · simp [h, h', hn]

private theorem next_earlier_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 22) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = ad b (if (s.getReg .x7 + 24#64).toNat < (s.getReg .x14).toNat then 10 else 24) ∧
      t.getReg .x7 = s.getReg .x7 + 24#64 ∧ RegsPreserved [.x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have step := symRun_reloc nextEarlierSym rfl (CodeAt.sub hc 22 2 (by decide)) s hpc (by simp [Result.obligs, nextEarlierSym.res, Oblig.all])
  refine ⟨_, step, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, nextEarlierSym.res, E.eval, CmpOp.eval, BinOp.eval, VfCommonHelpers.bv_ult_eq]
  by_cases h : (s.getReg .x7 + 24#64).toNat < (s.getReg .x14).toNat
  · simp only [h, decide_true, if_true]
    exact bv_reloc_off b 88#64 _ 40#64 rfl
  · simp only [h, decide_false, if_false, Bool.false_eq_true]
    exact bv_reloc_off b 88#64 _ 96#64 rfl

private theorem next_outer_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 24) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = ad b (if s.getReg .x16 - 1#64 = 0#64 then 27 else 7) ∧
      t.getReg .x16 = s.getReg .x16 - 1#64 ∧ t.getReg .x14 = s.getReg .x14 + 24#64 ∧
      RegsPreserved [.x14,.x16] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have step := symRun_reloc nextOuterSym rfl (CodeAt.sub hc 24 3 (by decide)) s hpc (by simp [Result.obligs, nextOuterSym.res, Oblig.all])
  have eq : s.getReg .x16 + 0xffffffffffffffff#64 = s.getReg .x16 - 1#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  refine ⟨_, step, ?_, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_pc, nextOuterSym.res, E.eval, CmpOp.eval, BinOp.eval, bne_iff_ne, eq]
    by_cases h : s.getReg .x16 - 1#64 = 0#64
    · rw [if_pos h, if_neg (fun e => e h)]; exact bv_reloc_off b 96#64 _ 108#64 rfl
    · rw [if_neg h, if_pos h]; exact bv_reloc_off b 96#64 _ 28#64 rfl
  · simpa only [SymState.toState_getReg, nextOuterSym.res, RegFile.get, E.eval, BinOp.eval] using eq

private theorem read_outer_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 7)
    (h0 : Ok (s.getReg .x14)) (h8 : Ok (s.getReg .x14 + 8#64)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = ad b 10 ∧
      t.getReg .x5 = s.getMem (s.getReg .x14) ∧ t.getReg .x6 = s.getMem (s.getReg .x14 + 8#64) ∧
      t.getReg .x7 = s.getReg .x13 ∧ RegsPreserved [.x5,.x6,.x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have step := symRun_reloc readOuterSym rfl (CodeAt.sub hc 7 3 (by decide)) s hpc (by
    simp only [Result.obligs, readOuterSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h8, h0⟩)
  refine ⟨_, step, ?_, ?_, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_pc, readOuterSym.res, E.eval]; exact bv_reloc_off b 28#64 _ 40#64 rfl
  · simp only [SymState.toState_getReg, readOuterSym.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  · simp only [SymState.toState_getReg, readOuterSym.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

private def probeSame (s : MachineState) : Prop :=
  s.getMem (s.getReg .x7) = s.getReg .x5 ∧ s.getMem (s.getReg .x7 + 8#64) = s.getReg .x6

private theorem compare_pair_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState) (hpc : s.pc = ad b 10)
    (h0 : Ok (s.getReg .x7)) (h8 : Ok (s.getReg .x7 + 8#64))
    (h1 : Ok (s.getReg .x7 + 16#64)) (h2 : Ok (s.getReg .x14 + 16#64))
    (hne : s.getReg .x7 + 16#64 ≠ s.getReg .x14 + 16#64) (hm : s.getReg .x30 = tbit) :
    ∃ t n, Steps image s n n t ∧ RegsPreserved [.x17,.x28] s t ∧
      ((probeSame s ∧ n = 12 ∧ t.pc = ad b 24 ∧ t.getReg .x17 = 1#64 ∧
        (∀ a, t.getMem a =
          if a = s.getReg .x14 + 16#64 ∨ a = s.getReg .x7 + 16#64 then s.getMem a ||| tbit else s.getMem a)) ∨
      ¬probeSame s ∧ ∃ t n, Steps image s n n t ∧ n ≤ 4 ∧ t.pc = ad b 22 ∧
        RegsPreserved [.x28] s t ∧ (∀ a, t.getMem a = s.getMem a)) := by
  obtain ⟨u, a1, p1, g1, m1⟩ := compare_low_spec hc s hpc h0
  by_cases lo : s.getMem (s.getReg .x7) = s.getReg .x5
  · rw [if_pos lo] at p1
    have u7 := g1 .x7 (by decide)
    have u6 := g1 .x6 (by decide)
    obtain ⟨v, a2, p2, g2, m2⟩ := compare_high_spec hc u p1 (by rwa [u7])
    rw [u7, u6, m1] at p2
    by_cases hi : s.getMem (s.getReg .x7 + 8#64) = s.getReg .x6
    · rw [if_pos hi] at p2
      have g := g1.trans g2 (c := [.x28]) (by decide) (by decide)
      have v7 := g .x7 (by decide)
      have v14 := g .x14 (by decide)
      have v30 := g .x30 (by decide)
      have eqMem : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
      obtain ⟨t,a3,p3,flag,g3,mt⟩ := mark_two_spec hc v p2 (by rwa [v7]) (by rwa [v14]) (by rwa [v7,v14]) (by rwa [v30])
      refine ⟨t,12,(a1.trans a2).trans a3,g.trans g3 (by decide) (by decide),Or.inl ⟨⟨lo,hi⟩,rfl,p3,flag,?_⟩⟩
      intro a
      rw [mt, v14, v7, eqMem]
    · rw [if_neg hi] at p2
      refine ⟨v, 4, a1.trans a2, (g1.trans g2 (c := [.x28]) (by decide) (by decide)).mono (by decide), Or.inr ?_⟩
      exact ⟨fun h => hi h.2, v, 4, a1.trans a2, le_rfl, p2, g1.trans g2 (by decide) (by decide), fun a => (m2 a).trans (m1 a)⟩
  · rw [if_neg lo] at p1
    exact ⟨u, 2, a1, g1.mono (by decide), Or.inr ⟨fun h => lo h.1, u, 2, a1, by decide, p1, g1, m1⟩⟩

private def atEntry (eb i : Nat) : Word := BitVec.ofNat 64 (eb + 24 * i)

private def sameEntry (s : MachineState) (eb i j : Nat) : Prop :=
  s.getMem (atEntry eb i) = s.getMem (atEntry eb j) ∧
  s.getMem (atEntry eb i + 8#64) = s.getMem (atEntry eb j + 8#64)

private structure ScanInner (s : MachineState) (eb i j : Nat) : Prop where
  ptr : s.getReg .x7 = atEntry eb i
  outer : s.getReg .x14 = atEntry eb j
  lo : s.getReg .x5 = s.getMem (atEntry eb j)
  hi : s.getReg .x6 = s.getMem (atEntry eb j + 8#64)
  mark : s.getReg .x30 = tbit

private def scanInnerClob : List Reg := [.x7, .x17, .x28]

private theorem atEntry_advance (eb i : Nat) : atEntry eb i + 24#64 = atEntry eb (i + 1) := by
  unfold atEntry
  rw [ad8]
  congr 1

private theorem mark_word (eb i : Nat) : atEntry eb i + 16#64 = BitVec.ofNat 64 (eb + 24 * i + 16) := by
  unfold atEntry
  exact ad8 _ _

private theorem compare_inner_run {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) {eb m j : Nat} (e8 : eb % 8 = 0)
    (eB : eb + 24 * m ≤ MEMORY_BYTES) (hj : j < m) :
    ∀ (gap : Nat) {i : Nat} {s : MachineState}, i + (gap + 1) = j → s.pc = ad b 10 →
      ScanInner s eb i j →
      ∃ t n, n ≤ 6 * (gap + 1) + 6 ∧ Steps image s n n t ∧ t.pc = ad b 24 ∧
        RegsPreserved scanInnerClob s t ∧
        ((∃ k, i ≤ k ∧ k < j ∧ sameEntry s eb k j ∧ t.getReg .x17 = 1#64 ∧
            Mk eb m (fun p => p = k ∨ p = j) s t) ∨
          (∀ k, i ≤ k → k < j → ¬ sameEntry s eb k j) ∧ t.getReg .x17 = s.getReg .x17 ∧
            (∀ w, t.getMem w = s.getMem w)) := by
  intro gap
  induction gap with
  | zero =>
    intro i s hg pc h
    have hm : MEMORY_BYTES = 2^24 := rfl
    have k0 : Ok (s.getReg .x7) := by rw [h.ptr]; exact ok (by omega) (by omega)
    have k8 : Ok (s.getReg .x7 + 8#64) := by rw [h.ptr]; unfold atEntry; rw [ad8]; exact ok (by omega) (by omega)
    have k16 : Ok (s.getReg .x7 + 16#64) := by rw [h.ptr, mark_word]; exact ok (by omega) (by omega)
    have j16 : Ok (s.getReg .x14 + 16#64) := by rw [h.outer, mark_word]; exact ok (by omega) (by omega)
    have ne : s.getReg .x7 + 16#64 ≠ s.getReg .x14 + 16#64 := by
      rw [h.ptr, h.outer, mark_word, mark_word]
      exact ne' (by omega) (by omega) (by omega)
    have hit : probeSame s ↔ sameEntry s eb i j := by simp only [probeSame, sameEntry, h.ptr, h.lo, h.hi]
    obtain ⟨v, n, a1, g1, hc1⟩ := compare_pair_spec hc s pc k0 k8 k16 j16 ne h.mark
    rcases hc1 with ⟨hs, rfl, pv, flag, mv⟩ | ⟨hs, u, n, a2, hn, pu, gu, mu⟩
    · refine ⟨v, 12, by decide, a1, pv, g1.mono (by decide), .inl ⟨i, le_rfl, by omega, hit.mp hs, flag, ?_⟩⟩
      intro w
      rw [mv, h.outer, h.ptr, mark_word, mark_word]
      have hiff : (∃ k < m, (k = i ∨ k = j) ∧ w = BitVec.ofNat 64 (eb + 24 * k + 16)) ↔
          w = BitVec.ofNat 64 (eb + 24 * j + 16) ∨ w = BitVec.ofNat 64 (eb + 24 * i + 16) := by
        constructor
        · rintro ⟨k, _, hk, hw⟩
          rcases hk with rfl | rfl
          · exact .inr hw
          · exact .inl hw
        · rintro (hw | hw)
          · exact ⟨j, hj, Or.inr rfl, hw⟩
          · exact ⟨i, by omega, Or.inl rfl, hw⟩
      simp only [hiff]
    · obtain ⟨t,a3,pt,t7,gt,mt⟩ := next_earlier_spec hc u pu
      have u7 := (gu .x7 (by decide)).trans h.ptr
      have u14 := (gu .x14 (by decide)).trans h.outer
      rw [u7,u14,atEntry_advance] at pt
      have ee : i + 1 = j := by omega
      rw [ee] at pt
      simp only [lt_self_iff_false, if_false] at pt
      refine ⟨t,n+2,by omega,a2.trans a3,pt,gu.trans gt (by decide) (by decide),.inr ⟨?_,?_,?_⟩⟩
      · intro k h1 h2
        have : k = i := by omega
        subst k
        exact fun e => hs (hit.mpr e)
      · rw [gt .x17 (by decide), gu .x17 (by decide)]
      · intro w; rw [mt, mu]
  | succ gap ih =>
    intro i s hg pc h
    have hm : MEMORY_BYTES = 2^24 := rfl
    have k0 : Ok (s.getReg .x7) := by rw [h.ptr]; exact ok (by omega) (by omega)
    have k8 : Ok (s.getReg .x7 + 8#64) := by rw [h.ptr]; unfold atEntry; rw [ad8]; exact ok (by omega) (by omega)
    have k16 : Ok (s.getReg .x7 + 16#64) := by rw [h.ptr, mark_word]; exact ok (by omega) (by omega)
    have j16 : Ok (s.getReg .x14 + 16#64) := by rw [h.outer, mark_word]; exact ok (by omega) (by omega)
    have ne : s.getReg .x7 + 16#64 ≠ s.getReg .x14 + 16#64 := by
      rw [h.ptr,h.outer,mark_word,mark_word]
      exact ne' (by omega) (by omega) (by omega)
    have hit : probeSame s ↔ sameEntry s eb i j := by simp only [probeSame, sameEntry, h.ptr, h.lo, h.hi]
    obtain ⟨v, n, a1, g1, hc1⟩ := compare_pair_spec hc s pc k0 k8 k16 j16 ne h.mark
    rcases hc1 with ⟨hs,rfl,pv,flag,mv⟩ | ⟨hs,u,n,a2,hn,pu,gu,mu⟩
    · refine ⟨v,12,by omega,a1,pv,g1.mono (by decide),.inl ⟨i,le_rfl,by omega,hit.mp hs,flag,?_⟩⟩
      intro w
      rw [mv,h.outer,h.ptr,mark_word,mark_word]
      have hiff : (∃ k < m, (k = i ∨ k = j) ∧ w = BitVec.ofNat 64 (eb + 24 * k + 16)) ↔
          w = BitVec.ofNat 64 (eb + 24 * j + 16) ∨ w = BitVec.ofNat 64 (eb + 24 * i + 16) := by
        constructor
        · rintro ⟨k, _, hk, hw⟩
          rcases hk with rfl | rfl
          · exact .inr hw
          · exact .inl hw
        · rintro (hw | hw)
          · exact ⟨j,hj,Or.inr rfl,hw⟩
          · exact ⟨i,by omega,Or.inl rfl,hw⟩
      simp only [hiff]
    · obtain ⟨t,a3,pt,t7,gt,mt⟩ := next_earlier_spec hc u pu
      have u7 := (gu .x7 (by decide)).trans h.ptr
      have u14 := (gu .x14 (by decide)).trans h.outer
      have gg := gu.trans gt (c := scanInnerClob) (by decide) (by decide)
      have mm : ∀ a, t.getMem a = s.getMem a := fun a => (mt a).trans (mu a)
      rw [u7,u14,atEntry_advance] at pt
      have hx : (atEntry eb (i+1)).toNat < (atEntry eb j).toNat := by
        unfold atEntry
        rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
        omega
      rw [if_pos hx] at pt
      have inv : ScanInner t eb (i+1) j := by
        refine ⟨?_,?_,?_,?_,?_⟩
        · rw [t7,u7,atEntry_advance]
        · rw [gg .x14 (by decide),h.outer]
        · rw [gg .x5 (by decide),h.lo,mm]
        · rw [gg .x6 (by decide),h.hi,mm]
        · rw [gg .x30 (by decide),h.mark]
      obtain ⟨z,k,hk,a4,pz,gz,hz⟩ := ih (by omega) pt inv
      refine ⟨z,n+2+k,by omega,(a2.trans a3).trans a4,pz,gg.trans gz (by decide) (by decide),?_⟩
      rcases hz with ⟨x,h1,h2,hs',hx17,hxmk⟩ | ⟨hn',z17,mz⟩
      · refine .inl ⟨x,by omega,h2,?_,hx17,?_⟩
        · simpa only [sameEntry,mm] using hs'
        · intro w; rw [hxmk,mm]
      · refine .inr ⟨?_,?_,?_⟩
        · intro k h1 h2
          by_cases e : k = i
          · subst k; exact fun h => hs (hit.mpr h)
          · simpa only [sameEntry,mm] using hn' k (by omega) h2
        · rw [z17,gt .x17 (by decide),gu .x17 (by decide)]
        · intro w; rw [mz,mm]

private theorem no_match {key : Nat → Nat} {n i : Nat} (hi : i ≤ n)
    (none : ∀ j < n, key j ≠ key n) :
    Dup key (n + 1) i ↔ Dup key n i := by
  constructor
  · rintro ⟨j, hj, hjne, he⟩
    by_cases hjn : j = n
    · subst j
      exact False.elim (none i (by omega) he.symm)
    · exact ⟨j, by omega, hjne, he⟩
  · rintro ⟨j, hj, hjne, he⟩
    exact ⟨j, by omega, hjne, he⟩

private theorem one_match {key : Nat → Nat} {n i k : Nat} (hi : i ≤ n) (hk : k < n)
    (he : key k = key n) :
    Dup key (n + 1) i ↔ Dup key n i ∨ i = n ∨ i = k := by
  constructor
  · rintro ⟨j, hj, hne, hval⟩
    by_cases h : j < n
    · exact .inl ⟨j, h, hne, hval⟩
    · have hje : j = n := by omega
      subst j
      by_cases hik : i = k
      · exact .inr (.inr hik)
      · exact .inl ⟨k, hk, Ne.symm hik, he.trans hval⟩
  · rintro (⟨j, hj, hjne, hval⟩ | hin | hik)
    · exact ⟨j, by omega, hjne, hval⟩
    · subst i; exact ⟨k, by omega, by omega, he⟩
    · subst i; exact ⟨n, by omega, by omega, he.symm⟩


private theorem sameEntry_iff {s : MachineState} {eb m i j : Nat} {K : Nat → Nat}
    (hK : Ks s eb m K) (hi : i < m) (hj : j < m) : sameEntry s eb i j ↔ K i = K j := by
  rw [← hK i hi, ← hK j hj]
  unfold keyAt sameEntry atEntry
  rw [ad8, ad8]
  constructor
  · rintro ⟨hl, hh⟩
    rw [hl, hh]
  · intro h
    apply And.intro <;> apply BitVec.eq_of_toNat_eq <;> omega

def scanMarked (K : Nat → Nat) (j i : Nat) : Prop := i < j ∧ Dup K j i

private def scanLoopClob : List Reg := [.x5, .x6, .x7, .x14, .x16, .x17, .x28]

private structure ScanOuter (s : MachineState) (eb m j : Nat) : Prop where
  base : s.getReg .x13 = atEntry eb 0
  ptr : s.getReg .x14 = atEntry eb j
  remaining : s.getReg .x16 = BitVec.ofNat 64 (m - j)
  mark : s.getReg .x30 = tbit

open Classical in
private theorem compare_outer_run {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) {eb m j : Nat} {s : MachineState} {K : Nat → Nat}
    (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ MEMORY_BYTES) (hj : 0 < j) (hjm : j < m)
    (mB : m < 2^64) (ps : s.pc = ad b 7) (hs : ScanOuter s eb m j) (hK : Ks s eb m K) :
    ∃ t n, n ≤ 6 * j + 12 ∧ Steps image s n n t ∧
        t.pc = ad b (if j + 1 = m then 27 else 7) ∧ RegsPreserved scanLoopClob s t ∧
        ScanOuter t eb m (j + 1) ∧
        t.getReg .x17 = (if ∃ k < j, K k = K j then 1#64 else s.getReg .x17) ∧
        ∃ P : Nat → Prop, Mk eb m P s t ∧ ∀ k, scanMarked K (j + 1) k ↔ scanMarked K j k ∨ P k := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have j0 : Ok (s.getReg .x14) := by rw [hs.ptr]; exact ok (by omega) (by omega)
  have j8 : Ok (s.getReg .x14 + 8#64) := by rw [hs.ptr]; unfold atEntry; rw [ad8]; exact ok (by omega) (by omega)
  obtain ⟨u, a1, pu, u5, u6, u7, gu, mu⟩ := read_outer_spec hc s ps j0 j8
  have hin : ScanInner u eb 0 j := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [u7, hs.base]
    · rw [gu .x14 (by decide),hs.ptr]
    · rw [u5, hs.ptr, mu]
    · rw [u6, hs.ptr, mu]
    · rw [gu .x30 (by decide), hs.mark]
  have jpred : j - 1 + 1 = j := by omega
  obtain ⟨v,n,hn,a2,pv,gv,hv⟩ := compare_inner_run hc e8 eB hjm (j - 1) (by simpa only [Nat.zero_add] using jpred) pu hin
  have gg := gu.trans gv (c := [.x5,.x6,.x7,.x17,.x28]) (by decide) (by decide)
  obtain ⟨t,a3,pt,t16,t14,gt,mt⟩ := next_outer_spec hc v pv
  have old16 : v.getReg .x16 = BitVec.ofNat 64 (m - j) := (gg .x16 (by decide)).trans hs.remaining
  have e16 : v.getReg .x16 - 1#64 = BitVec.ofNat 64 (m - (j + 1)) := by
    rw [old16, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega : 1 ≤ m - j)]
    congr 1
  have e0 : v.getReg .x16 - 1#64 = 0#64 ↔ j + 1 = m := by
    rw [e16]
    constructor
    · intro h
      have hh := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      simp only [BitVec.toNat_ofNat] at hh
      omega
    · intro h; rw [h, Nat.sub_self]
  have g := gg.trans gt (c := scanLoopClob) (by decide) (by decide)
  have hK' := hK.same mu
  rw [jpred] at hn
  have cost : 3 + n + 3 ≤ 6 * j + 12 := by omega
  refine ⟨t,3+n+3,cost,(a1.trans a2).trans a3,by simpa only [e0] using pt,g,?_,?_,?_⟩
  · refine ⟨?_,?_,t16.trans e16,?_⟩
    · rw [g .x13 (by decide), hs.base]
    · rw [t14, gg .x14 (by decide), hs.ptr, atEntry_advance]
    · rw [g .x30 (by decide), hs.mark]
  · rw [gt .x17 (by decide)]
    rcases hv with ⟨k,_,hk,hh,v17,_⟩ | ⟨hh,v17,_⟩
    · rw [v17, if_pos ⟨k,hk,(sameEntry_iff hK' (by omega) hjm).mp hh⟩]
    · rw [v17, gu .x17 (by decide), if_neg]
      rintro ⟨k,hk,h⟩
      exact hh k (by omega) hk ((sameEntry_iff hK' (by omega) hjm).mpr h)
  · rcases hv with ⟨k,_,hk,hh,_,mv⟩ | ⟨hh,_,mv⟩
    · refine ⟨fun p => p = k ∨ p = j, ?_, ?_⟩
      · intro w
        rw [mt, mv, mu]
      · intro i
        have ke := (sameEntry_iff hK' (by omega) hjm).mp hh
        constructor
        · rintro ⟨hi,hd⟩
          rcases (one_match (by omega : i ≤ j) hk ke).mp hd with hh | e | e
          · by_cases eq : i = j
            · exact Or.inr (Or.inr eq)
            · exact Or.inl ⟨by omega,hh⟩
          · exact Or.inr (Or.inr e)
          · exact Or.inr (Or.inl e)
        · rintro (⟨hi,hd⟩ | e | e)
          · exact ⟨by omega, (one_match (by omega) hk ke).mpr (Or.inl hd)⟩
          · subst i; exact ⟨by omega, (one_match (by omega) hk ke).mpr (Or.inr (Or.inr rfl))⟩
          · subst i; exact ⟨by omega, (one_match (by omega) hk ke).mpr (Or.inr (Or.inl rfl))⟩
    · refine ⟨fun _ => False, Mk.refl (fun w => (mt w).trans ((mv w).trans (mu w))) (fun _ => id), ?_⟩
      intro i
      have miss : ∀ k < j, K k ≠ K j := fun k hk e => hh k (by omega) hk ((sameEntry_iff hK' (by omega) hjm).mpr e)
      simp only [or_false]
      constructor
      · rintro ⟨hi,hd⟩
        have hd' := (no_match (by omega : i ≤ j) miss).mp hd
        have hne : i ≠ j := by
          intro e
          subst i
          obtain ⟨k,hk,_,he⟩ := hd'
          exact miss k hk he
        exact ⟨by omega, hd'⟩
      · rintro ⟨hi,hd⟩
        exact ⟨by omega, (no_match (by omega) miss).mpr hd⟩


private theorem scanPotential_succ (j : Nat) :
    scanPotential (j + 1) = scanPotential j + (6 * j + 16) := by
  unfold scanPotential
  ring

open Classical in
private theorem flagged_succ (K : Nat → Nat) (j : Nat) :
    (∃ i, scanMarked K (j + 1) i) ↔ (∃ i, scanMarked K j i) ∨ ∃ k < j, K k = K j := by
  by_cases hit : ∃ k < j, K k = K j
  · obtain ⟨k,hk,h⟩ := hit
    exact iff_of_true ⟨j,by omega,k,by omega,by omega,h⟩ (Or.inr ⟨k,hk,h⟩)
  · refine (iff_of_eq ?_).trans (or_iff_left_of_imp (fun h => False.elim (hit h))).symm
    congr 1
    funext i
    apply propext
    have miss : ∀ k < j, K k ≠ K j := fun k hk h => hit ⟨k,hk,h⟩
    constructor
    · rintro ⟨hi,hd⟩
      have hd' := (no_match (by omega : i ≤ j) miss).mp hd
      have hne : i ≠ j := by
        intro e
        subst i
        obtain ⟨k,hk,_,he⟩ := hd'
        exact miss k hk he
      exact ⟨by omega,hd'⟩
    · rintro ⟨hi,hd⟩
      exact ⟨by omega,(no_match (by omega) miss).mpr hd⟩

open Classical in
private theorem outer_run {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) {eb m : Nat} {s : MachineState} {K : Nat → Nat}
    (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ MEMORY_BYTES) (mB : m < 2^64) (hK : Ks s eb m K) :
    ∀ (remain : Nat) {j : Nat} {u : MachineState}, 0 < j → j + remain = m →
      u.pc = ad b (if j = m then 27 else 7) → ScanOuter u eb m j →
      u.getReg .x17 = (if ∃ i, scanMarked K j i then 1#64 else 0#64) →
      Mk eb m (scanMarked K j) s u →
      ∃ t n, n + scanPotential j ≤ scanPotential m ∧ Steps image u n n t ∧ t.pc = ad b 27 ∧
        RegsPreserved scanLoopClob u t ∧ t.getReg .x17 = (if ∃ i < m, Dup K m i then 1#64 else 0#64) ∧
        Mk eb m (scanMarked K m) s t := by
  intro remain
  induction remain with
  | zero =>
    intro j u hj he hp ho flag marked
    have h : j = m := by omega
    subst j
    rw [if_pos rfl] at hp
    refine ⟨u, 0, by simp, Steps.refl _, hp, fun _ _ => rfl, ?_, marked⟩
    by_cases h : ∃ i < m, Dup K m i
    · rw [if_pos h]; exact flag.trans (if_pos (show ∃ i, scanMarked K m i from h))
    · rw [if_neg h]; exact flag.trans (if_neg (show ¬ ∃ i, scanMarked K m i from h))
  | succ remain ih =>
    intro j u hj he hp ho flag marked
    rw [if_neg (by omega)] at hp
    obtain ⟨v,n,hn,a1,pv,gv,hv,v17,P,mv,union⟩ :=
      compare_outer_run hc e8 eB hj (by omega) mB hp ho (marked.ks eB hK)
    have vf : v.getReg .x17 = (if ∃ i, scanMarked K (j + 1) i then 1#64 else 0#64) := by
      rw [v17,flag,flagged_succ]
      by_cases recent : ∃ k < j, K k = K j
      · rw [if_pos recent, if_pos (Or.inr recent)]
      · rw [if_neg recent]
        by_cases earlier : ∃ i, scanMarked K j i
        · rw [if_pos earlier, if_pos (Or.inl earlier)]
        · rw [if_neg earlier, if_neg (fun h => h.elim earlier recent)]
    obtain ⟨t,k,hk,a2,pt,gt,t17,mt⟩ := ih (j := j+1) (by omega) (by omega) pv hv vf (marked.trans mv union)
    have cost : n + k + scanPotential j ≤ scanPotential m := by
      rw [scanPotential_succ] at hk
      omega
    exact ⟨t,n+k,cost,a1.trans a2,pt,gv.trans gt (fun _ h => h) (fun _ h => h),t17,mt⟩

private def scanEmpty : List (BitVec 32) := CODE_KG_twin_scan.take 2
private def scanSingle : List (BitVec 32) := (CODE_KG_twin_scan.drop 2).take 2
private def scanStart : List (BitVec 32) := (CODE_KG_twin_scan.drop 4).take 3

shrincs_block scanEmptySym := symRun {} scanEmpty 0x1000#64 3
shrincs_block scanSingleSym := symRun {} scanSingle 0x1000#64 3
shrincs_block scanStartSym := symRun {} scanStart 0x1000#64 4

private theorem scan_empty_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState)
    (ps : s.pc = b) : ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if s.getReg .x25 = 0#64 then 27 else 2) ∧
      t.getReg .x17 = 0#64 ∧ RegsPreserved [.x17] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have a := symRun_reloc scanEmptySym rfl (CodeAt.sub hc 0 2 (by decide)) s
    (by rw [ps]; exact (BitVec.add_zero _).symm)
    (by simp [Result.obligs, scanEmptySym.res, Oblig.all])
  refine ⟨_,a,?_,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc,scanEmptySym.res,E.eval,CmpOp.eval,RegFile.get,BitVec.add_zero,beq_iff_eq]
  by_cases h : s.getReg .x25 = 0#64
  · simp only [h, if_pos]
    exact bv_reloc_off b 0#64 _ 108#64 rfl
  · simp only [h, if_false]
    exact bv_reloc_off b 0#64 _ 8#64 rfl

private theorem scan_single_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState)
    (ps : s.pc = ad b 2) : ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if s.getReg .x25 - 1#64 = 0#64 then 27 else 4) ∧
      t.getReg .x16 = s.getReg .x25 - 1#64 ∧ RegsPreserved [.x16] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have a := symRun_reloc scanSingleSym rfl (CodeAt.sub hc 2 2 (by decide)) s ps
    (by simp [Result.obligs, scanSingleSym.res, Oblig.all])
  have eq : s.getReg .x25 + 0xffffffffffffffff#64 = s.getReg .x25 - 1#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  refine ⟨_,a,?_,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_pc,scanSingleSym.res,E.eval,CmpOp.eval,RegFile.get,BinOp.eval,eq,beq_iff_eq]
    by_cases h : s.getReg .x25 - 1#64 = 0#64
    · rw [if_pos h, if_pos h]; exact bv_reloc_off b 8#64 _ 108#64 rfl
    · rw [if_neg h, if_neg h]; exact bv_reloc_off b 8#64 _ 16#64 rfl
  · simpa only [SymState.toState_getReg,scanSingleSym.res,RegFile.get,E.eval,BinOp.eval] using eq

private theorem scan_start_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_twin_scan) (s : MachineState)
    (ps : s.pc = ad b 4) : ∃ t, Steps image s 3 3 t ∧ t.pc = ad b 7 ∧
      t.getReg .x14 = s.getReg .x13 + 24#64 ∧ t.getReg .x30 = tbit ∧
      RegsPreserved [.x14,.x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have a := symRun_reloc scanStartSym rfl (CodeAt.sub hc 4 3 (by decide)) s ps
    (by simp [Result.obligs, scanStartSym.res, Oblig.all])
  refine ⟨_,a,?_,rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc,scanStartSym.res,E.eval]
  exact bv_reloc_off b 16#64 _ 28#64 rfl


private abbrev scanClob : List Reg := [.x5,.x6,.x7,.x14,.x16,.x17,.x28,.x30]

open Classical in
private theorem scan_to_ret {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) {eb m : Nat} {s : MachineState}
    (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ MEMORY_BYTES) (mB : m < 2 ^ 64)
    (ps : s.pc = b) (s13 : s.getReg .x13 = BitVec.ofNat 64 eb) (s25 : s.getReg .x25 = BitVec.ofNat 64 m) :
    ∃ t n, n ≤ scanPotential m + 7 ∧ Steps image s n n t ∧ t.pc = ad b 27 ∧
      RegsPreserved scanClob s t ∧
      t.getReg .x17 = (if ∃ i < m, Dup (keyAt s eb) m i then 1#64 else 0#64) ∧
      Mk eb m (scanMarked (keyAt s eb) m) s t := by
  obtain ⟨u,a1,pu,u17,gu,mu⟩ := scan_empty_spec hc s ps
  have E : ∀ i j : Nat, i < 2^64 → j < 2^64 → (BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j) := by
    intro i j hi hj
    constructor
    · intro h
      have hh := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hj] at hh
    · exact congrArg (BitVec.ofNat 64)
  have short {v : MachineState} {k : Nat} (bound : m ≤ 1) (hk : k ≤ 7)
      (run : Steps image s k k v) (pc : v.pc = ad b 27) (g : RegsPreserved scanClob s v)
      (vf : v.getReg .x17 = 0#64) (mem : ∀ w, v.getMem w = s.getMem w) :
      ∃ t n, n ≤ scanPotential m + 7 ∧ Steps image s n n t ∧ t.pc = ad b 27 ∧
        RegsPreserved scanClob s t ∧ t.getReg .x17 =
          (if ∃ i < m, Dup (keyAt s eb) m i then 1#64 else 0#64) ∧
        Mk eb m (scanMarked (keyAt s eb) m) s t := by
    have no : ∀ i, ¬scanMarked (keyAt s eb) m i := by
      rintro i ⟨hi,j,hj,hne,_⟩
      exact hne (by omega)
    exact ⟨v,k,by omega,run,pc,g,vf.trans (if_neg (fun ⟨i,h⟩ => no i h)).symm,Mk.refl mem no⟩
  rw [s25] at pu
  by_cases zero : m = 0
  · have pc : u.pc = ad b 27 := by simpa [zero] using pu
    exact short (by omega) (by decide) a1 pc (gu.mono (by decide)) u17 mu
  · have pc : u.pc = ad b 2 := by rw [if_neg (fun h => zero ((E m 0 mB (by decide)).mp h))] at pu; exact pu
    obtain ⟨v,a2,pv,v16,gv,mv⟩ := scan_single_spec hc u pc
    have V : ∀ w, v.getMem w = s.getMem w := fun w => (mv w).trans (mu w)
    have g := gu.trans gv (c := [.x16,.x17]) (by decide) (by decide)
    have sub : u.getReg .x25 - 1#64 = BitVec.ofNat 64 (m - 1) := by
      rw [gu .x25 (by decide),s25,BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega : 1 ≤ m)]
    rw [sub] at pv v16
    by_cases one : m = 1
    · have vp : v.pc = ad b 27 := by simpa [one] using pv
      exact short (by omega) (by decide) (a1.trans a2) vp (g.mono (by decide)) ((gv .x17 (by decide)).trans u17) V
    · have vp : v.pc = ad b 4 := by
        rw [if_neg (fun h => one (by have z := (E (m-1) 0 (by omega) (by decide)).mp h; omega))] at pv
        exact pv
      obtain ⟨w,a3,pw,w14,w30,gw,mw⟩ := scan_start_spec hc v vp
      have gg := g.trans gw (c := [.x14,.x16,.x17,.x30]) (by decide) (by decide)
      have mm : ∀ a, w.getMem a = s.getMem a := fun a => (mw a).trans (V a)
      have S : ScanOuter w eb m 1 := by
        refine ⟨?_,?_,(gw .x16 (by decide)).trans v16,w30⟩
        · rw [gg .x13 (by decide),s13]; simp [atEntry]
        · rw [w14,g .x13 (by decide),s13, ← show atEntry eb 0 = BitVec.ofNat 64 eb by simp [atEntry]]
          exact atEntry_advance eb 0
      have empty : ∀ i, ¬scanMarked (keyAt s eb) 1 i := by
        rintro i ⟨hi,j,hj,hne,_⟩
        exact hne (by omega)
      have flag : w.getReg .x17 = (if ∃ i, scanMarked (keyAt s eb) 1 i then 1#64 else 0#64) := by
        rw [gw .x17 (by decide), gv .x17 (by decide), u17, if_neg (fun ⟨i,hi⟩ => empty i hi)]
      obtain ⟨t,n,hn,a4,pt,gt,tf,mt⟩ := outer_run hc e8 eB mB (fun _ _ => rfl) (m - 1)
        (j := 1) (by omega) (by omega) (by simpa only [if_neg (Ne.symm one)] using pw) S flag (Mk.refl mm empty)
      have cost : 2 + 2 + 3 + n ≤ scanPotential m + 7 := by omega
      exact ⟨t,2+2+3+n,cost,((a1.trans a2).trans a3).trans a4,pt,gg.trans gt (by decide) (by decide),tf,mt⟩

open Classical in
theorem scan_spec {image : Image} {b : Word}
    (hc : CodeAt image b CODE_KG_twin_scan) {eb m : Nat} {s : MachineState}
    (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ MEMORY_BYTES) (mB : m < 2 ^ 64)
    (ps : s.pc = b) (s13 : s.getReg .x13 = BitVec.ofNat 64 eb) (s25 : s.getReg .x25 = BitVec.ofNat 64 m) :
    ∃ t n, n ≤ scanPotential m + 8 ∧ Steps image s n n t ∧
      t.getReg .x17 = (if ∃ i < m, Dup (keyAt s eb) m i then 1#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved leafClob s t ∧
      Mk eb m (scanMarked (keyAt s eb) m) s t := by
  obtain ⟨t,n,hn,run,pt,gt,tf,mt⟩ := scan_to_ret hc e8 eB mB ps s13 s25
  have cost : n + 1 ≤ scanPotential m + 8 := by omega
  refine ⟨_,n+1,cost,run.trans (Steps.of_ret hc 27 rfl t pt),?_,?_,?_,?_⟩
  · exact (MachineState.getReg_setPC ..).trans tf
  · exact congrArg (· &&& ~~~1#64) (gt .x1 (by decide))
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact (gt.mono (by decide)) r hr
  · intro a
    rw [MachineState.getMem_setPC]
    exact mt a

end ShrincsGolfCandidate.S2769.Machine.Sr
