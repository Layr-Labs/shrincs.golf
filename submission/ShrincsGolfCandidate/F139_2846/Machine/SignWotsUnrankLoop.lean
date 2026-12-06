import ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank
import ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren
import ShrincsGolfCandidate.F139_2846.Machine.CommonSub

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

open private smallSigned from ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

set_option maxRecDepth 8000

shrincs_block testBlock := symRun {} sign_block_21c0 0x21c0#64 2
shrincs_block middleBlock := symRun {} sign_block_21c8 0x21c8#64 7

abbrev testClobbers : List Reg := [.x10]
abbrev middleClobbers : List Reg := [.x1, .x10, .x11, .x12, .x25]

private theorem ltWord {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb, decide_eq_true_eq]

/-- Test the open interval before selecting another midpoint. -/
theorem test (s : MachineState) (lo hi : Nat) (hhi : hi ≤ 70) (hlo : lo < hi)
    (hpc : s.pc = 0x21c0#64) (hLo : s.getReg .x8 = BitVec.ofNat 64 lo)
    (hHi : s.getReg .x26 = BitVec.ofNat 64 hi) :
    ∃ t, Steps signImage s 2 2 t ∧
      t.pc = (if lo + 1 < hi then 0x21c8#64 else 0x2220#64) ∧
      RegsPreserved testClobbers s t ∧ t.mem = s.mem := by
  let t := testBlock.res.toState s
  have hadd : BinOp.eval (.w .add) (BitVec.ofNat 64 lo) 1#64 = BitVec.ofNat 64 (lo + 1) := by
    have hloMax : lo < 70 := by omega
    interval_cases lo <;> decide
  have hlt := ltWord (a := lo + 1) (b := hi) (by omega) (by omega)
  refine ⟨t, symRun_sound testBlock codeAt_sign_block_21c0 s hpc (by simp [Result.obligs, testBlock.res, Oblig.all]),
    ?_, SymState.regsPreserved (st := testBlock.res.st) rfl s _, rfl⟩
  have hbr : (BitVec.ofNat 64 (lo + 1)).ult (BitVec.ofNat 64 hi) = decide (lo + 1 < hi) :=
    Bool.eq_iff_iff.mpr (hlt.trans (Iff.of_eq decide_eq_true_eq.symm))
  simp only [t, testBlock.res, Result.toState, SymState.toState, E.eval, CmpOp.eval, hLo, hHi, hadd, hbr]
  by_cases hh : lo + 1 < hi <;> simp [hh]

theorem subw_ofNat (x y : Nat) (hxy : y ≤ x) (hx : x ≤ 506) :
    BinOp.eval (.w .sub) (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (x - y) := by
  have hLow (a : Nat) (ha : a ≤ 506) : (BitVec.ofNat 64 a).truncate 32 = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  change ((BitVec.ofNat 64 x).truncate 32 - (BitVec.ofNat 64 y).truncate 32).signExtend 64 = _
  rw [hLow x hx, hLow y (by omega)]
  have hNat : (BitVec.ofNat 32 x - BitVec.ofNat 32 y).toNat = x - y := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32), Nat.mod_eq_of_lt (by omega : y < 2 ^ 32)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [smallSigned _ (by rw [hNat]; omega), hNat, bv_ofNat_toNat_of_lt (by omega)]

/-- The nonterminal branch computes the midpoint and calls the cumulative
    count routine with the width, suffix length, and remaining sum. -/
theorem middle (s : MachineState) (lo hi sum width suffix : Nat)
    (hhi : hi ≤ 70) (hlo : lo + 1 < hi) (hs : hi ≤ sum + 1) (hsMax : sum ≤ 506)
    (hpc : s.pc = 0x21c8#64)
    (hLo : s.getReg .x8 = BitVec.ofNat 64 lo) (hHi : s.getReg .x26 = BitVec.ofNat 64 hi)
    (hSum : s.getReg .x23 = BitVec.ofNat 64 sum)
    (hWidth : s.getReg .x19 = BitVec.ofNat 64 width)
    (hSuffix : s.getReg .x20 = BitVec.ofNat 64 suffix) :
    let mid := (lo + hi) / 2
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = sign_pc_cumulative ∧ t.getReg .x1 = 0x21e4#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 mid ∧ t.getReg .x12 = BitVec.ofNat 64 (sum - mid) ∧
      t.getReg .x10 = BitVec.ofNat 64 width ∧ t.getReg .x11 = BitVec.ofNat 64 suffix ∧
      RegsPreserved middleClobbers s t ∧ t.mem = s.mem := by
  let mid := (lo + hi) / 2
  let t := middleBlock.res.toState s
  have hshift : BinOp.eval (.w .srl) (BitVec.ofNat 64 (hi + lo)) 1#64 = BitVec.ofNat 64 mid := by
    have hn : hi + lo < 140 := by omega
    rw [show mid = (hi + lo) / 2 by simp [mid, Nat.add_comm]]
    generalize hi + lo = n at hn ⊢
    interval_cases n <;> decide
  have hMid : t.getReg .x25 = BitVec.ofNat 64 mid := by
    change BinOp.eval (.w .srl) (s.getReg .x26 + s.getReg .x8) 1#64 = _
    rw [hHi, hLo, bv_ofNat_add, hshift]
  have hMidSum : mid ≤ sum := by dsimp [mid]; omega
  have hTail : t.getReg .x12 = BitVec.ofNat 64 (sum - mid) := by
    change BinOp.eval (.w .sub) (s.getReg .x23) (t.getReg .x25) = _
    rw [hSum, hMid]
    exact subw_ofNat sum mid hMidSum hsMax
  exact ⟨t, symRun_sound middleBlock codeAt_sign_block_21c8 s hpc (by simp [Result.obligs, middleBlock.res, Oblig.all]),
    rfl, rfl, hMid, hTail, hWidth, hSuffix, SymState.regsPreserved (st := middleBlock.res.st) rfl s _, rfl⟩

open private cmp_limb sub_limb from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

private abbrev rankBits (s : MachineState) : BitVec 128 := s.getReg .x18 ++ s.getReg .x9
private abbrev resultBits (s : MachineState) : BitVec 128 := s.getReg .x11 ++ s.getReg .x10
private abbrev baseBits (s : MachineState) : BitVec 128 := s.getReg .x22 ++ s.getReg .x21
private abbrev skipped (s : MachineState) : BitVec 128 := baseBits s - resultBits s

shrincs_block subtractBlock := symRun {} sign_block_21e4 0x21e4#64 5
shrincs_block highBlock := symRun {} sign_block_21f8 0x21f8#64 2
shrincs_block lowBlock := symRun {} sign_block_2208 0x2208#64 2
shrincs_block lowerBlock := symRun {} sign_block_2200 0x2200#64 2
shrincs_block upperBlock := symRun {} sign_block_2210 0x2210#64 4

abbrev cmpClobbers : List Reg := [.x10, .x11, .x12]

private theorem compare (s : MachineState) (hpc : s.pc = 0x21e4#64) :
    ∃ t, Steps signImage s 7 7 t ∧
      t.pc = (if (rankBits s).ult (skipped s) then 0x2200#64 else 0x2210#64) ∧
      resultBits t = skipped s ∧ RegsPreserved cmpClobbers s t ∧ t.mem = s.mem := by
  let u := subtractBlock.res.toState s
  have hsu : Steps signImage s 5 5 u :=
    symRun_sound subtractBlock codeAt_sign_block_21e4 s hpc (by simp [Result.obligs, subtractBlock.res, Oblig.all])
  have huReg : RegsPreserved cmpClobbers s u :=
    SymState.regsPreserved (st := subtractBlock.res.st) rfl s _
  have huRank : rankBits u = rankBits s := by
    unfold rankBits
    rw [huReg .x18 (by decide), huReg .x9 (by decide)]
  have huDiff : resultBits u = skipped s := by
    change ((s.getReg .x22 - s.getReg .x11 -
        (if (s.getReg .x21).ult (s.getReg .x10) then 1#64 else 0#64)) ++
        (s.getReg .x21 - s.getReg .x10)) = skipped s
    exact sub_limb _ _ _ _
  have huPc : u.pc = (if u.getReg .x18 = u.getReg .x11 then 0x2208#64 else 0x21f8#64) := by
    change (if CmpOp.eval .eq (u.getReg .x18) (u.getReg .x11) then _ else _) = _
    simp [CmpOp.eval, E.eval]
  by_cases he : u.getReg .x18 = u.getReg .x11
  · rw [if_pos he] at huPc
    let t := lowBlock.res.toState u
    have hut : Steps signImage u 2 2 t :=
      symRun_sound lowBlock codeAt_sign_block_2208 u huPc (by simp [Result.obligs, lowBlock.res, Oblig.all])
    have htReg : RegsPreserved cmpClobbers u t :=
      SymState.regsPreserved (st := lowBlock.res.st) rfl u _
    refine ⟨t, hsu.trans hut, ?_, huDiff, huReg.trans htReg (fun _ x => x) (fun _ x => x), rfl⟩
    have hCmp := cmp_limb (u.getReg .x18) (u.getReg .x9) (u.getReg .x11) (u.getReg .x10)
    change (if u.getReg .x18 = u.getReg .x11 then (u.getReg .x9).ult (u.getReg .x10) else
      (u.getReg .x18).ult (u.getReg .x11)) = (rankBits u).ult (resultBits u) at hCmp
    rw [if_pos he, huRank, huDiff] at hCmp
    rw [← hCmp]
    change (if CmpOp.eval .ne
        (if (u.getReg .x9).ult (u.getReg .x10) then 1#64 else 0#64) 0#64 then _ else _) = _
    by_cases h : (u.getReg .x9).ult (u.getReg .x10) = true <;> simp [h, CmpOp.eval, E.eval]
  · rw [if_neg he] at huPc
    let t := highBlock.res.toState u
    have hut : Steps signImage u 2 2 t :=
      symRun_sound highBlock codeAt_sign_block_21f8 u huPc (by simp [Result.obligs, highBlock.res, Oblig.all])
    have htReg : RegsPreserved cmpClobbers u t :=
      SymState.regsPreserved (st := highBlock.res.st) rfl u _
    refine ⟨t, hsu.trans hut, ?_, huDiff, huReg.trans htReg (fun _ x => x) (fun _ x => x), rfl⟩
    have hCmp := cmp_limb (u.getReg .x18) (u.getReg .x9) (u.getReg .x11) (u.getReg .x10)
    change (if u.getReg .x18 = u.getReg .x11 then (u.getReg .x9).ult (u.getReg .x10) else
      (u.getReg .x18).ult (u.getReg .x11)) = (rankBits u).ult (resultBits u) at hCmp
    rw [if_neg he, huRank, huDiff] at hCmp
    rw [← hCmp]
    change (if CmpOp.eval .eq
        (if (u.getReg .x18).ult (u.getReg .x11) then 1#64 else 0#64) 0#64 then _ else _) = _
    by_cases h : (u.getReg .x18).ult (u.getReg .x11) = true <;> simp [h, CmpOp.eval, E.eval]

abbrev updateClobbers : List Reg := [.x8, .x10, .x11, .x12, .x24, .x26, .x27]
private abbrev remembered (s : MachineState) : BitVec 128 := s.getReg .x24 ++ s.getReg .x27

/-- Subtract the midpoint's cumulative count, compare the two-limb rank and
    update the half-open search interval and the remembered skipped count. -/
theorem update (s : MachineState) (hpc : s.pc = 0x21e4#64) :
    ∃ k t, k ≤ 11 ∧ Steps signImage s k k t ∧ t.pc = 0x21c0#64 ∧
      t.getReg .x8 = (if (rankBits s).ult (skipped s) then s.getReg .x8 else s.getReg .x25) ∧
      t.getReg .x26 = (if (rankBits s).ult (skipped s) then s.getReg .x25 else s.getReg .x26) ∧
      remembered t = (if (rankBits s).ult (skipped s) then remembered s else skipped s) ∧
      RegsPreserved updateClobbers s t ∧ t.mem = s.mem := by
  obtain ⟨u, hsu, huPc, huDiff, huReg, huMem⟩ := compare s hpc
  by_cases hl : (rankBits s).ult (skipped s) = true
  · rw [if_pos hl] at huPc ⊢
    let t := lowerBlock.res.toState u
    have hut : Steps signImage u 2 2 t :=
      symRun_sound lowerBlock codeAt_sign_block_2200 u huPc (by simp [Result.obligs, lowerBlock.res, Oblig.all])
    have htReg : RegsPreserved [.x26] u t :=
      SymState.regsPreserved (st := lowerBlock.res.st) rfl u _
    refine ⟨9, t, by decide, hsu.trans hut, rfl, (huReg .x8 (by decide)), by rw [if_pos hl]; exact huReg .x25 (by decide),
      ?_, huReg.trans htReg (by intro r h; simp at h ⊢; tauto) (by intro r h; simp at h ⊢; tauto), huMem⟩
    rw [if_pos hl]
    change remembered u = remembered s
    unfold remembered
    rw [huReg .x24 (by decide), huReg .x27 (by decide)]
  · rw [if_neg hl] at huPc ⊢
    let t := upperBlock.res.toState u
    have hut : Steps signImage u 4 4 t :=
      symRun_sound upperBlock codeAt_sign_block_2210 u huPc (by simp [Result.obligs, upperBlock.res, Oblig.all])
    have htReg : RegsPreserved [.x8, .x24, .x27] u t :=
      SymState.regsPreserved (st := upperBlock.res.st) rfl u _
    exact ⟨11, t, le_rfl, hsu.trans hut, rfl, huReg .x25 (by decide), by rw [if_neg hl]; exact huReg .x26 (by decide),
      by rw [if_neg hl]; exact huDiff,
      huReg.trans htReg (by intro r h; simp at h ⊢; tauto) (by intro r h; simp at h ⊢; tauto), huMem⟩

open private bisect from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank

abbrev cumulativeClobbers : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

abbrev searchClobbers : List Reg :=
  [.x8, .x24, .x25, .x26, .x27] ++ cumulativeClobbers

structure SearchAt (s : MachineState) (lo hi width suffix sum rank base skippedTotal : Nat) : Prop where
  pc : s.pc = 0x21c0#64
  loReg : s.getReg .x8 = BitVec.ofNat 64 lo
  hiReg : s.getReg .x26 = BitVec.ofNat 64 hi
  widthReg : s.getReg .x19 = BitVec.ofNat 64 width
  suffixReg : s.getReg .x20 = BitVec.ofNat 64 suffix
  sumReg : s.getReg .x23 = BitVec.ofNat 64 sum
  rankReg : rankBits s = BitVec.ofNat 128 rank
  baseReg : baseBits s = BitVec.ofNat 128 base
  skippedReg : remembered s = BitVec.ofNat 128 skippedTotal

def CumulativeAt (s : MachineState) (width suffix bound : Nat) : Prop :=
  s.pc = sign_pc_cumulative ∧ s.getReg .x1 = 0x21e4#64 ∧
  s.getReg .x10 = BitVec.ofNat 64 width ∧ s.getReg .x11 = BitVec.ofNat 64 suffix ∧
  s.getReg .x12 = BitVec.ofNat 64 bound

/-- The arithmetic callee's interface at the midpoint call site. -/
def Cumulative (origin : MachineState) (scratch : List (Nat × Nat)) (gas width suffix sum : Nat)
    (cdf : Nat → Nat) : Prop :=
  ∀ s b, b ≤ sum → CumulativeAt s width suffix b →
    s.getReg .x2 = origin.getReg .x2 → MemEqOutside scratch origin s →
    ∃ k c t, k ≤ gas ∧ c ≤ gas ∧ Steps signImage s k c t ∧ t.pc = 0x21e4#64 ∧
      resultBits t = BitVec.ofNat 128 (cdf b) ∧ RegsPreserved cumulativeClobbers s t ∧
      MemEqOutside scratch s t

private theorem eqMem_frame {s t : MachineState} {scratch : List (Nat × Nat)} (h : t.mem = s.mem) :
    MemEqOutside scratch s t := by
  intro a _
  simp only [MachineState.getMem, h]

private theorem iteration (origin s : MachineState) (scratch : List (Nat × Nat))
    (cdf count : Nat → Nat) (gas lo hi width suffix sum rank base : Nat)
    (hCum : Cumulative origin scratch gas width suffix sum cdf)
    (hSp : s.getReg .x2 = origin.getReg .x2) (hFrame : MemEqOutside scratch origin s)
    (hHi : hi ≤ 70) (hSum : hi ≤ sum + 1) (hMax : sum ≤ 506) (hCont : lo + 1 < hi)
    (hRank : rank < 2 ^ 128) (hBase : base < 2 ^ 128)
    (hCount : ∀ i, lo < i → i < hi → cdf (sum - i) + count i = base)
    (h : SearchAt s lo hi width suffix sum rank base (count lo)) :
    let mid := (lo + hi) / 2
    let lo' := if rank < count mid then lo else mid
    let hi' := if rank < count mid then mid else hi
    ∃ k c t, k ≤ gas + 20 ∧ c ≤ gas + 20 ∧ Steps signImage s k c t ∧
      SearchAt t lo' hi' width suffix sum rank base (count lo') ∧
      RegsPreserved searchClobbers s t ∧ MemEqOutside scratch s t := by
  dsimp only
  let mid := (lo + hi) / 2
  obtain ⟨u, hsu, huPc, huReg, huMem⟩ := test s lo hi hHi (by omega) h.pc h.loReg h.hiReg
  rw [if_pos hCont] at huPc
  obtain ⟨v, huv, hvPc, hvRa, hvMid, hvBound, hvWidth, hvSuffix, hvReg, hvMem⟩ :=
    middle u lo hi sum width suffix hHi hCont hSum hMax huPc
      ((huReg .x8 (by decide)).trans h.loReg) ((huReg .x26 (by decide)).trans h.hiReg)
      ((huReg .x23 (by decide)).trans h.sumReg) ((huReg .x19 (by decide)).trans h.widthReg)
      ((huReg .x20 (by decide)).trans h.suffixReg)
  have hsv : RegsPreserved middleClobbers s v :=
    huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => x)
  obtain ⟨kc, cc, w, hkc, hcc, hvw, hwPc, hwResult, hwReg, hwMem⟩ := hCum v (sum - mid) (by omega)
    ⟨hvPc, hvRa, hvWidth, hvSuffix, hvBound⟩ ((hsv .x2 (by decide)).trans hSp)
    (hFrame.trans (eqMem_frame (hvMem.trans huMem)))
  have hsw : RegsPreserved searchClobbers s w :=
    hsv.trans hwReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x)
  have hskeep : RegsPreserved (middleClobbers ++ cumulativeClobbers) s w :=
    hsv.trans hwReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x)
  have hMidCount := hCount mid (by dsimp [mid]; omega) (by dsimp [mid]; omega)
  have hwBase : baseBits w = BitVec.ofNat 128 base := by
    change (w.getReg .x22 ++ w.getReg .x21) = BitVec.ofNat 128 base
    rw [hsw .x22 (by decide), hsw .x21 (by decide)]
    exact h.baseReg
  have hwRank : rankBits w = BitVec.ofNat 128 rank := by
    change (w.getReg .x18 ++ w.getReg .x9) = BitVec.ofNat 128 rank
    rw [hsw .x18 (by decide), hsw .x9 (by decide)]
    exact h.rankReg
  have hwSkip : skipped w = BitVec.ofNat 128 (count mid) := by
    change baseBits w - resultBits w = _
    rw [hwBase, hwResult, eq_comm]
    apply BitVec.eq_sub_iff_add_eq.mpr
    rw [← BitVec.ofNat_add, Nat.add_comm, hMidCount]
  have hwCompare : (rankBits w).ult (skipped w) = true ↔ rank < count mid := by
    simp only [hwRank, hwSkip, BitVec.ult, decide_eq_true_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRank, Nat.mod_eq_of_lt (by omega : count mid < 2 ^ 128)]
  obtain ⟨ku, t, hku, hwt, htPc, htLo, htHi, htSkip, htReg, htMem⟩ := update w hwPc
  have hst := hsw.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x :
    ∀ r ∈ updateClobbers, r ∈ searchClobbers)
  refine ⟨2 + 7 + kc + ku, 2 + 7 + cc + ku, t, by omega, by omega, ((hsu.trans huv).trans hvw).trans hwt,
    ⟨htPc, ?_, ?_, (hst .x19 (by decide)).trans h.widthReg, (hst .x20 (by decide)).trans h.suffixReg,
      (hst .x23 (by decide)).trans h.sumReg, ?_, ?_, ?_⟩, hst,
    (eqMem_frame (hvMem.trans huMem)).trans (hwMem.trans (eqMem_frame htMem))⟩
  · rw [htLo, hskeep .x8 (by decide), h.loReg, hwReg .x25 (by decide), hvMid]
    by_cases hm : rank < count mid <;> simp only [hwCompare, hm, mid, if_true, if_false]
  · rw [htHi, hskeep .x26 (by decide), h.hiReg, hwReg .x25 (by decide), hvMid]
    by_cases hm : rank < count mid <;> simp only [hwCompare, hm, mid, if_true, if_false]
  · change (t.getReg .x18 ++ t.getReg .x9) = BitVec.ofNat 128 rank
    rw [hst .x18 (by decide), hst .x9 (by decide)]
    exact h.rankReg
  · change (t.getReg .x22 ++ t.getReg .x21) = BitVec.ofNat 128 base
    rw [hst .x22 (by decide), hst .x21 (by decide)]
    exact h.baseReg
  · have hwRemember : remembered w = BitVec.ofNat 128 (count lo) := by
      change (w.getReg .x24 ++ w.getReg .x27) = BitVec.ofNat 128 (count lo)
      rw [hskeep .x24 (by decide), hskeep .x27 (by decide)]
      exact h.skippedReg
    rw [htSkip, hwRemember]
    by_cases hm : rank < count mid
    · rw [if_pos (hwCompare.mpr hm), if_pos hm]
    · rw [if_neg (fun h => hm (hwCompare.mp h)), if_neg hm, hwSkip]

/-- Run the RV64 interval search up to the residual-rank subtraction.
    The initial interval and the cumulative callee are supplied by the
    surrounding digit loop. -/
theorem search (origin s : MachineState) (scratch : List (Nat × Nat))
    (cdf count : Nat → Nat) (gas fuel lo hi width suffix sum rank base : Nat)
    (hCum : Cumulative origin scratch gas width suffix sum cdf)
    (hSp : s.getReg .x2 = origin.getReg .x2) (hFrame : MemEqOutside scratch origin s)
    (hHi : hi ≤ 70) (hSum : hi ≤ sum + 1) (hMax : sum ≤ 506) (hNonempty : lo < hi)
    (hRank : rank < 2 ^ 128) (hBase : base < 2 ^ 128) (hSpan : hi ≤ lo + 2 ^ fuel)
    (hCount : ∀ i, lo < i → i < hi → cdf (sum - i) + count i = base)
    (h : SearchAt s lo hi width suffix sum rank base (count lo)) :
    let d := bisect count rank fuel lo hi
    ∃ k c t, k ≤ fuel * (gas + 20) + 2 ∧ c ≤ fuel * (gas + 20) + 2 ∧ Steps signImage s k c t ∧
      t.pc = 0x2220#64 ∧ t.getReg .x8 = BitVec.ofNat 64 d ∧
      remembered t = BitVec.ofNat 128 (count d) ∧ RegsPreserved searchClobbers s t ∧
      MemEqOutside scratch s t := by
  induction fuel generalizing s lo hi with
  | zero =>
    have hn : ¬ lo + 1 < hi := by simp at hSpan; omega
    obtain ⟨t, hst, htPc, htReg, htMem⟩ := test s lo hi hHi hNonempty h.pc h.loReg h.hiReg
    exact ⟨2, 2, t, by simp, by simp, hst, by rw [htPc, if_neg hn],
      (htReg .x8 (by decide)).trans h.loReg, by
        change (t.getReg .x24 ++ t.getReg .x27) = BitVec.ofNat 128 (count lo)
        rw [htReg .x24 (by decide), htReg .x27 (by decide)]
        exact h.skippedReg,
      htReg.mono (fun _ x => reg_mem_of_subset (by decide) x), eqMem_frame htMem⟩
  | succ fuel ih =>
    by_cases hc : lo + 1 < hi
    · obtain ⟨ki, ci, u, hki, hci, hsu, hu, huReg, huMem⟩ :=
        iteration origin s scratch cdf count gas lo hi width suffix sum rank base hCum
          hSp hFrame hHi hSum hMax hc hRank hBase hCount h
      rw [pow_succ] at hSpan
      have huSp := (huReg .x2 (by decide)).trans hSp
      let mid := (lo + hi) / 2
      by_cases hm : rank < count mid
      · change SearchAt u (if rank < count mid then lo else mid) (if rank < count mid then mid else hi)
            width suffix sum rank base (count (if rank < count mid then lo else mid)) at hu
        simp only [if_pos hm] at hu
        simp only [bisect, if_pos hc, ← show mid = (lo + hi) / 2 from rfl, if_pos hm]
        obtain ⟨ku, cu, t, hku, hcu, hut, htPc, htLo, htSk, htReg, htMem⟩ :=
          ih u lo mid huSp (hFrame.trans huMem) (by dsimp [mid]; omega) (by dsimp [mid]; omega)
            (by dsimp [mid]; omega) (by dsimp [mid]; omega)
            (fun i hl hh => hCount i hl (by dsimp [mid] at hh; omega)) hu
        exact ⟨ki + ku, ci + cu, t, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, hsu.trans hut, htPc, htLo, htSk,
          huReg.trans htReg (fun _ x => x) (fun _ x => x), huMem.trans htMem⟩
      · change SearchAt u (if rank < count mid then lo else mid) (if rank < count mid then mid else hi)
            width suffix sum rank base (count (if rank < count mid then lo else mid)) at hu
        simp only [if_neg hm] at hu
        simp only [bisect, if_pos hc, ← show mid = (lo + hi) / 2 from rfl, if_neg hm]
        obtain ⟨ku, cu, t, hku, hcu, hut, htPc, htLo, htSk, htReg, htMem⟩ :=
          ih u mid hi huSp (hFrame.trans huMem) hHi hSum
            (by dsimp [mid]; omega) (by dsimp [mid]; omega)
            (fun i hl hh => hCount i (by dsimp [mid] at hl; omega) hh) hu
        exact ⟨ki + ku, ci + cu, t, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, hsu.trans hut, htPc, htLo, htSk,
          huReg.trans htReg (fun _ x => x) (fun _ x => x), huMem.trans htMem⟩
    · simp only [bisect, if_neg hc]
      obtain ⟨t, hst, htPc, htReg, htMem⟩ := test s lo hi hHi hNonempty h.pc h.loReg h.hiReg
      exact ⟨2, 2, t, by omega, by omega, hst, by rw [htPc, if_neg hc],
        (htReg .x8 (by decide)).trans h.loReg, by
          change (t.getReg .x24 ++ t.getReg .x27) = BitVec.ofNat 128 (count lo)
          rw [htReg .x24 (by decide), htReg .x27 (by decide)]
          exact h.skippedReg,
        htReg.mono (fun _ x => reg_mem_of_subset (by decide) x), eqMem_frame htMem⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
