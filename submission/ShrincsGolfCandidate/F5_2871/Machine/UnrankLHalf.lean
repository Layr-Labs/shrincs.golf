import ShrincsGolfCandidate.F5_2871.Machine.UnrankLBuild

/-!
# n2868 a1: `unrank_half` (words 94..112 of `UNRANKL_CODE`, n2850) — `unrankHalf_spec` (`Machine/UnrankLHalf.lean`, tt)

Lexicographic half unranker over the layer-`l` count table (`DpTablesAt`): `a0 = k` digits, `a1 = sm` (sum),
`a2 = r` (rank), `a3 = out` (dword output pointer), `a4 = dpR l`, `a5 = dpST l`, `a6 = w - 1`. Writes the complement
digits `w - 1 - e_i` of `UnrankL.half w k sm r` at `out + 8 i`.

```
[0]      HLOOP: beq a0, zero -> [18]
[1..6]   a0 -= 1 ; t0 = a0 * a5 + a4 + (a1 << 3) ; t2 = 0          (t0 = dpEnt l (k-1) sm)
[7..8]   DLOOP: t3 = ld 0(t0) ; bltu a2, t3 -> [13]
[9..12]  a2 -= t3 ; t2 += 1 ; t0 -= 8 ; j [7]
[13..17] DFOUND: t4 = a6 - t2 ; sd t4, 0(a3) ; a3 += 8 ; a1 -= t2 ; j [0]
[18]     HDONE: ret
```
The scan is `UnrankL.halfFind` literally (the guard `d < w ∧ d ≤ s` always holds for a valid rank).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.UnrankL

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.UnrankL
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.UnrankLCode

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- `unrank_half` (words 94..112 of `UNRANKL_CODE`; n2850: same 19 words as before). -/
def UNRANK_HALF_CODE : List (BitVec 32) := (UNRANKL_CODE.drop 94).take 19

private def uhBlkHead : List (BitVec 32) := UNRANK_HALF_CODE.take 1
private def uhBlkSetup : List (BitVec 32) := (UNRANK_HALF_CODE.drop 1).take 6
private def uhBlkLd : List (BitVec 32) := (UNRANK_HALF_CODE.drop 7).take 2
private def uhBlkNext : List (BitVec 32) := (UNRANK_HALF_CODE.drop 9).take 4
private def uhBlkFound : List (BitVec 32) := (UNRANK_HALF_CODE.drop 13).take 5

shrincs_block uhSymHead := symRun {} uhBlkHead 0x1000#64 4
shrincs_block uhSymSetup := symRun {} uhBlkSetup 0x1000#64 8
shrincs_block uhSymLd := symRun {} uhBlkLd 0x1000#64 4
shrincs_block uhSymNext := symRun {} uhBlkNext 0x1000#64 6
shrincs_block uhSymFound := symRun {} uhBlkFound 0x1000#64 6

private theorem uhIndepHead : allPcIndep uhBlkHead = true := by decide
private theorem uhIndepSetup : allPcIndep uhBlkSetup = true := by decide
private theorem uhIndepLd : allPcIndep uhBlkLd = true := by decide
private theorem uhIndepNext : allPcIndep uhBlkNext = true := by decide
private theorem uhIndepFound : allPcIndep uhBlkFound = true := by decide

private theorem uhMemNilHead : uhSymHead.res.st.mem = [] := rfl
private theorem uhMemNilSetup : uhSymSetup.res.st.mem = [] := rfl
private theorem uhMemNilLd : uhSymLd.res.st.mem = [] := rfl
private theorem uhMemNilNext : uhSymNext.res.st.mem = [] := rfl

/-! ### The scan segment -/

/-- Remaining block sizes of the digit scan from `d` on. -/
private def uhSeg (w k s d : Nat) : Nat :=
  ∑ d' ∈ Finset.Ico d w, if d' ≤ s then cnt w k (s - d') else 0

private theorem uhSeg_zero (w k s : Nat) : uhSeg w k s 0 = cnt w (k + 1) s := by
  unfold uhSeg; rw [← Finset.range_eq_Ico]; rfl

private theorem uhSeg_succ (w k s d : Nat) (hd : d < w) :
    uhSeg w k s d = (if d ≤ s then cnt w k (s - d) else 0) + uhSeg w k s (d + 1) := by
  unfold uhSeg; rw [Finset.sum_eq_sum_Ico_succ_bot hd]

private theorem uhSeg_of_ge (w k s d : Nat) (hd : w ≤ d) : uhSeg w k s d = 0 := by
  unfold uhSeg; rw [Finset.Ico_eq_empty_of_le hd, Finset.sum_empty]

private theorem uhSeg_of_gt (w k s d : Nat) (hd : s < d) : uhSeg w k s d = 0 := by
  unfold uhSeg
  apply Finset.sum_eq_zero; intro d' hd'
  have : d ≤ d' := (Finset.mem_Ico.mp hd').1
  simp [show ¬ d' ≤ s by omega]

/-! ### Word arithmetic -/

private theorem uh_dec (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  have hm1 : (0xffffffffffffffff#64 : Word) = -(BitVec.ofNat 64 1) := by decide
  rw [hm1, ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) hk, Nat.add_sub_cancel]

private theorem uh_sub8 (a : Nat) (h8 : 8 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (a - 8) := by
  have hm8 : (0xfffffffffffffff8#64 : Word) = -(BitVec.ofNat 64 8) := by decide
  rw [hm8, ← BitVec.sub_eq_add_neg, bv_ofNat_sub h8 ha]

private theorem uh_eq_ofNat_ne {a : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0) :
    (BitVec.ofNat 64 a == 0#64) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h; have := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt ha] at this; exact h0 this

private theorem uh_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-! ### Inner scan `[7..12]` -/

private theorem uh_inner {image : Image} {base : Word} (hcode : CodeAt image base UNRANK_HALF_CODE)
    (l : Fin 4) (k s : Nat) (hk : k ≤ rkB l) (hs : s ≤ htVerifyChains l) :
    ∀ m d r (u : MachineState), htW l - d = m → r < uhSeg (htW l) k s d → r < 2 ^ 64 →
      u.pc = base + BitVec.ofNat 64 (4 * 7) → DpTablesAt u →
      u.getReg .x5 = BitVec.ofNat 64 (dpEnt l k (s - d)) → u.getReg .x7 = BitVec.ofNat 64 d →
      u.getReg .x12 = BitVec.ofNat 64 r →
      ∃ st t, st ≤ 6 * ((halfFind (htW l) k s d r).1 - d) + 2 ∧ Steps image u st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 13) ∧
        t.getReg .x7 = BitVec.ofNat 64 (halfFind (htW l) k s d r).1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (halfFind (htW l) k s d r).2 ∧
        RegsPreserved [.x5, .x7, .x12, .x28] u t ∧ (∀ a, t.getMem a = u.getMem a) ∧
        d ≤ (halfFind (htW l) k s d r).1 ∧ (halfFind (htW l) k s d r).1 ≤ s ∧
        (halfFind (htW l) k s d r).1 < htW l ∧
        (halfFind (htW l) k s d r).2 < cnt (htW l) k (s - (halfFind (htW l) k s d r).1) := by
  intro m
  induction m with
  | zero =>
    intro d r u hm hr
    rw [uhSeg_of_ge _ _ _ _ (by omega)] at hr; omega
  | succ m ih =>
    intro d r u hm hr hr64 hpc hdp h5 h7 h12
    have hdw : d < htW l := by omega
    have hds : d ≤ s := by
      by_contra h; rw [uhSeg_of_gt _ _ _ _ (by omega)] at hr; omega
    have hx : s - d ≤ htVerifyChains l := by omega
    obtain ⟨hb1, hb2, hb3, _, hb5, hb6⟩ := dpEnt_bounds l k (s - d) hk hx
    have hent64 : dpEnt l k (s - d) < 2 ^ 64 := by unfold ADDR_DP_END at hb6; omega
    have hcnt := hdp l k (s - d) hk hx
    have hc64 : cnt (htW l) k (s - d) < 2 ^ 64 := cnt_lt64 l k (s - d) hk
    have hsubLd : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) uhBlkLd := CodeAt.sub hcode 7 2 (by decide)
    have hstLd := symRun_reloc uhSymLd uhIndepLd hsubLd u hpc (by
      simp only [Result.obligs, uhSymLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      exact accessValid_dp _ (by omega) hb3)
    set u1 := uhSymLd.res.st.toState u (uhSymLd.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64))
      with hu1
    have hreg1 : RegsPreserved [.x28] u u1 := SymState.regsPreserved (by decide) u _
    have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil uhMemNilLd u _
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (cnt (htW l) k (s - d)) := by
      simp only [hu1, SymState.toState_getReg, uhSymLd.res, RegFile.get, E.eval, h5, hcnt]
    have hhf : halfFind (htW l) k s d r =
        if r < cnt (htW l) k (s - d) then (d, r) else halfFind (htW l) k s (d + 1) (r - cnt (htW l) k (s - d)) := by
      rw [halfFind]; simp [hdw, hds]
    by_cases hlt : r < cnt (htW l) k (s - d)
    · -- found at `d`
      have hf : halfFind (htW l) k s d r = (d, r) := by rw [hhf, if_pos hlt]
      have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 13) := by
        simp only [hu1, SymState.toState_pc, uhSymLd.res, E.eval, CmpOp.eval, h12, h5, hcnt,
          uh_ult hr64 hc64, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨_, u1, by simp [uhSymLd.res, hf], hstLd, hu1_pc, ?_, ?_,
        fun reg hreg => hreg1 reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hmem1, ?_⟩
      · rw [hf, hreg1 .x7 (by decide), h7]
      · rw [hf, hreg1 .x12 (by decide), h12]
      · rw [hf]; exact ⟨le_rfl, hds, hdw, hlt⟩
    · -- continue at `d + 1`
      have hf : halfFind (htW l) k s d r = halfFind (htW l) k s (d + 1) (r - cnt (htW l) k (s - d)) := by
        rw [hhf, if_neg hlt]
      have hseg := uhSeg_succ (htW l) k s d hdw
      rw [if_pos hds] at hseg
      have hr' : r - cnt (htW l) k (s - d) < uhSeg (htW l) k s (d + 1) := by omega
      have hds1 : d + 1 ≤ s := by
        by_contra h; rw [uhSeg_of_gt _ _ _ _ (by omega)] at hr'; omega
      have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [hu1, SymState.toState_pc, uhSymLd.res, E.eval, CmpOp.eval, h12, h5, hcnt,
          uh_ult hr64 hc64, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubNx : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) uhBlkNext := CodeAt.sub hcode 9 4 (by decide)
      have hstNx := symRun_reloc uhSymNext uhIndepNext hsubNx u1 hu1_pc
        (by simp [Result.obligs, uhSymNext.res, Oblig.all])
      set u2 := uhSymNext.res.st.toState u1 (uhSymNext.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64))
        with hu2
      have hreg2 : RegsPreserved [.x5, .x7, .x12] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil uhMemNilNext u1 _
      have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 7) := by
        simp only [hu2, SymState.toState_pc, uhSymNext.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hent' : dpEnt l k (s - d) - 8 = dpEnt l k (s - (d + 1)) := by unfold dpEnt; omega
      have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (dpEnt l k (s - (d + 1))) := by
        simp only [hu2, SymState.toState_getReg, uhSymNext.res, RegFile.get, E.eval, BinOp.eval,
          hreg1 .x5 (by decide), h5]
        rw [uh_sub8 _ (by unfold dpEnt; omega) hent64, hent']
      have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (d + 1) := by
        simp only [hu2, SymState.toState_getReg, uhSymNext.res, RegFile.get, E.eval, BinOp.eval,
          hreg1 .x7 (by decide), h7, bv_ofNat_add]
      have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (r - cnt (htW l) k (s - d)) := by
        simp only [hu2, SymState.toState_getReg, uhSymNext.res, RegFile.get, E.eval, BinOp.eval,
          hreg1 .x12 (by decide), h12, hu1_28]
        exact bv_ofNat_sub (by omega) hr64
      have hdp2 : DpTablesAt u2 := hdp.of_getMem_eq (fun a _ _ => by rw [hmem2 a, hmem1 a])
      obtain ⟨st, t, hst_le, hst, htpc, ht7, ht12, hregT, hmemT, hge, hle, hlw, hrem⟩ :=
        ih (d + 1) (r - cnt (htW l) k (s - d)) u2 (by omega) hr' (by omega) hu2_pc hdp2 hu2_5 hu2_7 hu2_12
      rw [hf]
      refine ⟨_, t, ?_, (hstLd.trans hstNx).trans hst, htpc, ht7, ht12, ?_, ?_, by omega, hle, hlw, hrem⟩
      · simp only [uhSymLd.res, uhSymNext.res]; omega
      · intro reg hreg
        rw [hregT reg hreg, hreg2 reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
          hreg1 reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
      · intro a; rw [hmemT a, hmem2 a, hmem1 a]

/-! ### Outer loop and the spec -/

theorem unrankHalf_spec {image : Image} {base : Word} (hcode : CodeAt image base UNRANK_HALF_CODE)
    (l : Fin 4) (k sm r out : Nat) (hk : k ≤ rkB l) (hs : sm ≤ htVerifyChains l)
    (hr : r < cnt (htW l) k sm) (hout1 : 0x1500 ≤ out) (hout2 : out + 8 * k ≤ 0x15B0) (hout3 : out % 8 = 0)
    (s : MachineState) (hpc : s.pc = base) (hdp : DpTablesAt s)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 k) (ha1 : s.getReg .x11 = BitVec.ofNat 64 sm)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 r) (ha3 : s.getReg .x13 = BitVec.ofNat 64 out)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (dpR l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (dpST l))
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (htW l - 1)) :
    ∃ st cyc t, st ≤ 14 * k + 6 * sm + 2 ∧ cyc ≤ 17 * k + 6 * sm + 2 ∧ Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i, i < k → t.getMem (BitVec.ofNat 64 (out + 8 * i)) =
        BitVec.ofNat 64 (htW l - 1 - (half (htW l) k sm r).getD i 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] s t ∧
      MemEqOutside [(out, out + 8 * k)] s t := by
  have hW : htW l = 53 ∨ htW l = 69 ∨ htW l = 43 := by
    rcases layerC l with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
  have hB : rkB l ≤ 11 := by rcases layerC l with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega
  induction k generalizing sm r out s with
  | zero =>
    have hsubH : CodeAt image base uhBlkHead := by simpa [uhBlkHead] using CodeAt.sub hcode 0 1 (by decide)
    have hstH := symRun_reloc uhSymHead uhIndepHead hsubH s hpc (by simp [Result.obligs, uhSymHead.res, Oblig.all])
    set u1 := uhSymHead.res.st.toState s (uhSymHead.res.pc.eval s + (base - 0x1000#64)) with hu1
    have hreg1 : RegsPreserved [] s u1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uhMemNilHead s _
    have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hu1, SymState.toState_pc, uhSymHead.res, E.eval, CmpOp.eval, ha0,
        show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := Steps.of_ret hcode 18 rfl u1 hu1_pc
    refine ⟨_, _, u1.setPC (u1.getReg .x1 &&& ~~~1#64), by simp [uhSymHead.res], by simp [uhSymHead.res],
      hstH.trans hret, by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hreg1 .x1 (by simp)],
      fun i hi => absurd hi (Nat.not_lt_zero _),
      fun reg _ => by rw [MachineState.getReg_setPC, hreg1 reg (by simp)],
      fun a _ => by rw [MachineState.getMem_setPC, hmem1 a]⟩
  | succ k ih =>
    have hk64 : k + 1 < 2 ^ 64 := by omega
    -- [0] beq not taken
    have hsubH : CodeAt image base uhBlkHead := by simpa [uhBlkHead] using CodeAt.sub hcode 0 1 (by decide)
    have hstH := symRun_reloc uhSymHead uhIndepHead hsubH s hpc (by simp [Result.obligs, uhSymHead.res, Oblig.all])
    set u1 := uhSymHead.res.st.toState s (uhSymHead.res.pc.eval s + (base - 0x1000#64)) with hu1
    have hreg1 : RegsPreserved [] s u1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uhMemNilHead s _
    have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu1, SymState.toState_pc, uhSymHead.res, E.eval, CmpOp.eval, ha0,
        uh_eq_ofNat_ne hk64 (Nat.succ_ne_zero k), Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hu1_eq : ∀ reg, u1.getReg reg = s.getReg reg := fun reg => hreg1 reg (by simp)
    -- [1..6] set-up
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) uhBlkSetup := CodeAt.sub hcode 1 6 (by decide)
    have hstS := symRun_reloc uhSymSetup uhIndepSetup hsubS u1 hu1_pc
      (by simp [Result.obligs, uhSymSetup.res, Oblig.all])
    set u2 := uhSymSetup.res.st.toState u1 (uhSymSetup.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64))
      with hu2
    have hreg2 : RegsPreserved [.x5, .x6, .x7, .x10] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil uhMemNilSetup u1 _
    have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [hu2, SymState.toState_pc, uhSymSetup.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hxs : sm ≤ htVerifyChains l := hs
    obtain ⟨_, hb2, _, _, _, hb6⟩ := dpEnt_bounds l k sm (by omega) hxs
    have hent64 : dpEnt l k sm < 2 ^ 64 := by unfold ADDR_DP_END at hb6; omega
    have hV : htVerifyChains l ≤ 552 := by
      rcases layerC l with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> omega
    have h8sm : 8 * sm < 2 ^ 64 := by omega
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 k := by
      simp only [hu2, SymState.toState_getReg, uhSymSetup.res, RegFile.get, E.eval, BinOp.eval, hu1_eq, ha0]
      exact uh_dec k hk64
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (dpEnt l k sm) := by
      simp only [hu2, SymState.toState_getReg, uhSymSetup.res, RegFile.get, E.eval, BinOp.eval, hu1_eq, ha0,
        ha1, ha4, ha5, uh_dec k hk64, bv_ofNat_mul, bv_ofNat_add, bv_shl3 sm h8sm]
      congr 1; unfold dpEnt; ring
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 0 := by
      simp only [hu2, SymState.toState_getReg, uhSymSetup.res, RegFile.get, E.eval]; try rfl
    have hu2_eq : ∀ reg, reg ∉ [.x5, .x6, .x7, .x10] → u2.getReg reg = s.getReg reg := fun reg h => by
      rw [hreg2 reg h, hu1_eq]
    -- [7..12] scan
    have hdp2 : DpTablesAt u2 := hdp.of_getMem_eq (fun a _ _ => by rw [hmem2 a, hmem1 a])
    have hr0 : r < uhSeg (htW l) k sm 0 := by rw [uhSeg_zero]; exact hr
    have hr64 : r < 2 ^ 64 := lt_of_lt_of_le hr (by
      have := cnt_lt64 l (k + 1) sm hk; omega)
    obtain ⟨stI, u3, hstI_le, hstI, hu3_pc, hu3_7, hu3_12, hreg3, hmem3, _, hdF_le, hdF_w, hrF⟩ :=
      uh_inner hcode l k sm (by omega) hs (htW l - 0) 0 r u2 rfl hr0 hr64 hu2_pc hdp2
        (by rw [hu2_5, Nat.sub_zero]) hu2_7 (by rw [hreg2 .x12 (by decide), hu1_eq, ha2])
    set dF := (halfFind (htW l) k sm 0 r).1 with hdF
    set rF := (halfFind (htW l) k sm 0 r).2 with hrF_def
    have hu3_eq : ∀ reg, reg ∉ [.x5, .x6, .x7, .x10, .x12, .x28] → u3.getReg reg = s.getReg reg := fun reg h => by
      rw [hreg3 reg (fun hm => h (reg_mem_of_subset rfl hm)), hu2_eq reg (fun hm => h (reg_mem_of_subset rfl hm))]
    -- [13..17] store the digit, advance
    have hout64 : out < 2 ^ 64 := by omega
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) uhBlkFound := CodeAt.sub hcode 13 5 (by decide)
    have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 out := by rw [hu3_eq .x13 (by decide), ha3]
    have hstF := symRun_reloc uhSymFound uhIndepFound hsubF u3 hu3_pc (by
      simp only [Result.obligs, uhSymFound.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_13, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt hout64]
      · simp only [MEMORY_BYTES]; omega
      · exact hout3)
    set u4 := uhSymFound.res.st.toState u3 (uhSymFound.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64))
      with hu4
    have hreg4 : RegsPreserved [.x11, .x13, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hu4_pc : u4.pc = base := by
      simp only [hu4, SymState.toState_pc, uhSymFound.res, E.eval]
      exact (bv_reloc_off base _ _ 0#64 rfl).trans (BitVec.add_zero base)
    have hW1 : htW l - 1 < 2 ^ 64 := by omega
    have hval : BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 dF = BitVec.ofNat 64 (htW l - 1 - dF) :=
      bv_ofNat_sub (by omega) hW1
    have hu4_m : u4.getMem (BitVec.ofNat 64 out) = BitVec.ofNat 64 (htW l - 1 - dF) := by
      simp only [hu4, SymState.toState_getMem, uhSymFound.res, memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get,
        hu3_13, BitVec.add_zero, ↓reduceIte, hu3_eq .x16 (by decide), ha6, hu3_7, hval]
    have hmem4 : MemEqOutside [(out, out + 8)] u3 u4 := by
      rw [hu4]; apply SymState.memEqOutside u3 _
      intro kv hkv a ha; have h0 := ha (out, out + 8) (by simp); dsimp only at h0
      simp only [uhSymFound.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv
      intro heq; simp only [Addr.eval, E.eval, RegFile.get, hu3_13, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt hout64] at this; omega
    have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (sm - dF) := by
      simp only [hu4, SymState.toState_getReg, uhSymFound.res, RegFile.get, E.eval, BinOp.eval,
        hu3_eq .x11 (by decide), ha1, hu3_7]
      exact bv_ofNat_sub hdF_le (by omega)
    have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (out + 8) := by
      simp only [hu4, SymState.toState_getReg, uhSymFound.res, RegFile.get, E.eval, BinOp.eval, hu3_13, bv_ofNat_add]
    have hu4_eq : ∀ reg, reg ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] →
        u4.getReg reg = s.getReg reg := fun reg h => by
      rw [hreg4 reg (fun hm => h (reg_mem_of_subset rfl hm)), hu3_eq reg (fun hm => h (reg_mem_of_subset rfl hm))]
    have hdp4 : DpTablesAt u4 := by
      have h3 : DpTablesAt u3 := hdp2.of_getMem_eq (fun a _ _ => by rw [hmem3 a])
      exact h3.of_memEqOutside hmem4 (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_DP_toNat]; omega)
    -- recursion on `k`
    obtain ⟨stR, cycR, t, hstR_le, hcycR_le, hstR, htpc, hdig, hregR, hmemR⟩ :=
      ih (sm - dF) rF (out + 8) (by omega) (by omega) hrF (by omega) (by omega) (by omega) u4 hu4_pc hdp4
        (by rw [hreg4 .x10 (by decide), hreg3 .x10 (by decide), hu2_10]) hu4_11
        (by rw [hreg4 .x12 (by decide), hu3_12]) hu4_13
        (by rw [hu4_eq .x14 (by decide), ha4]) (by rw [hu4_eq .x15 (by decide), ha5])
        (by rw [hu4_eq .x16 (by decide), ha6])
    have hhalf : half (htW l) (k + 1) sm r = dF :: half (htW l) k (sm - dF) rF := rfl
    refine ⟨_, _, t, ?_, ?_, (((hstH.trans hstS).trans hstI).trans hstF).trans hstR, ?_, ?_, ?_, ?_⟩
    · simp only [uhSymHead.res, uhSymSetup.res, uhSymFound.res]; omega
    · simp only [uhSymHead.res, uhSymSetup.res, uhSymFound.res]; omega
    · rw [htpc, hu4_eq .x1 (by decide)]
    · intro i hi
      rw [hhalf]
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero]
        rw [hmemR _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; dsimp only
          rw [bv_ofNat_toNat_of_lt hout64]; omega), hu4_m]
      | succ i =>
        simp only [List.getD_cons_succ]
        rw [show out + 8 * (i + 1) = out + 8 + 8 * i by ring]
        exact hdig i (by omega)
    · intro reg hreg; rw [hregR reg hreg, hu4_eq reg hreg]
    · intro a ha
      have hA := ha (out, out + 8 * (k + 1)) (by simp); dsimp only at hA
      rw [hmemR a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega),
        hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega), hmem3 a, hmem2 a,
        hmem1 a]

end ShrincsGolfCandidate.F5_2871.Machine.UnrankL
