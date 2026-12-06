import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankHead
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankMath
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRun

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankSearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit (word stack rankLow)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank (lower upper)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords (pair)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankMath
open private ways from ShrincsGolfCandidate.F139_2846.Digits

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev clobbers : List Reg :=
  [.x1, .x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x25, .x26, .x27]

structure Core (s : MachineState) (l : Fin 4) (k sum r : Nat) : Prop where
  sp : s.getReg .x2 = stack
  layer : s.getReg .x8 = word l.val
  width : s.getReg .x20 = word (htW l)
  suffix : s.getReg .x21 = word k
  weight : s.getReg .x24 = word sum
  rank : s.getReg .x19 ++ s.getMem rankLow = BitVec.ofNat 128 r
  data : RodataAt verifyImage s

theorem Core.transport {s t : MachineState} {l k sum r} (h : Core s l k sum r)
    (hm : t.mem = s.mem) (hf : RegsPreserved clobbers s t) : Core t l k sum r :=
  ⟨(hf .x2 (by decide)).trans h.sp, (hf .x8 (by decide)).trans h.layer,
    (hf .x20 (by decide)).trans h.width, (hf .x21 (by decide)).trans h.suffix,
    (hf .x24 (by decide)).trans h.weight, by
      rw [hf .x19 (by decide), show t.getMem rankLow = s.getMem rankLow by simp only [MachineState.getMem, hm]]
      exact h.rank,
    fun i hi => by simpa only [MachineState.getByte, MachineState.getMem, hm] using h.data i hi⟩

structure At (s : MachineState) (l : Fin 4) (k sum r lo hi : Nat) : Prop extends Core s l k sum r where
  pc : s.pc = 0x23a4#64
  loReg : s.getReg .x18 = word lo
  hiReg : s.getReg .x27 = word hi
  base : pair s .x22 .x23 = BitVec.ofNat 128 (count l k (sum - lower (htW l) k sum + 1))
  skipped : pair s .x25 .x9 = BitVec.ofNat 128 (mass l k sum lo)

private theorem round (s : MachineState) (l : Fin 4) (k sum r lo hi : Nat)
    (hk : 0 < k) (hK : k + 1 ≤ htL l) (hs : sum ≤ htTargetSum l)
    (hreach : htTargetSum l ≤ sum + (htL l - (k + 1)) * (htW l - 1))
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum)
    (hl : lower (htW l) k sum ≤ lo) (hh : hi ≤ upper (htW l) sum) (hw : lo + 1 < hi)
    (h : At s l k sum r lo hi) :
    let mid := (lo + hi) / 2
    let small := (bucketAt l k sum r).1 < mid
    ∃ n c, c ≤ 95 ∧ ∃ t, Steps verifyImage s n c t ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t ∧ At t l k sum r (if small then lo else mid) (if small then mid else hi) := by
  let mid := (lo + hi) / 2
  have hmlo : lo < mid := by dsimp [mid]; omega
  have hmhi : mid < hi := by dsimp [mid]; omega
  have hhW : hi ≤ htW l := hh.trans (Nat.min_le_left ..)
  have hhS : hi ≤ sum + 1 := hh.trans (Nat.min_le_right ..)
  have hmS : mid ≤ sum := by omega
  obtain ⟨u, hsu, hup, hum, hur⟩ := VerifyAccHtUnrankHead.search_head s lo hi (by omega)
    (hhW.trans (width_le l)) h.pc h.loReg h.hiReg
  have hu := h.toCore.transport hum (hur.mono (by decide))
  obtain ⟨v, huv, hvp, hvra, hv10, hv11, hv12, hv13, hv26, hvm, hvr⟩ :=
    VerifyAccHtUnrankHead.call_mid u l k sum lo hi hw (hhW.trans (width_le l)) hmS (hs.trans (sum_le l))
      (hup.trans (if_pos hw)) hu.layer ((hur .x18 (by decide)).trans h.loReg)
      hu.width hu.suffix hu.weight ((hur .x27 (by decide)).trans h.hiReg)
  have hv := hu.transport hvm (hvr.mono (by decide))
  obtain ⟨ncdf, ccdf, hcdf, w, hvw, hwp, hwVal, hwm, hwr⟩ :=
    VerifyAccHtCdfRun.run v l k (sum - mid) hk (by omega)
      (lookup_bound l k sum mid (by omega) hreach (hmhi.trans_le hhW))
      ((Nat.sub_le ..).trans hs) hvp hv10 hv11 hv12 hv13 hv.data
  have hwp' : w.pc = 0x23cc#64 := by rw [hwp, hvra]; rfl
  have hwm' := hwm.trans (hvm.trans hum)
  have hreg : RegsPreserved clobbers s w :=
    (hur.trans (c := clobbers) hvr (by decide) (by decide)).trans hwr (by decide) (by decide)
  have hwCore := h.toCore.transport hwm' hreg
  have hb : pair w .x22 .x23 = BitVec.ofNat 128 (count l k (sum - lower (htW l) k sum + 1)) := by
    rw [pair, hreg .x22 (by decide), hreg .x23 (by decide), ← pair, h.base]
  obtain ⟨j, hj, z, hwz, hzp, hzVal, hzm, hzr⟩ :=
    VerifyAccHtUnrankCompare.run w _ _ _ hwp' hwCore.sp hwCore.rank hb hwVal
  rw [mass_word l k sum mid (by omega) hs (by omega)] at hzp hzVal
  have hc : (BitVec.ofNat 128 r).ult (BitVec.ofNat 128 (mass l k sum mid)) = true ↔
      (bucketAt l k sum r).1 < mid := by
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (rank_lt l (k + 1) sum r hK hs hr),
      Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt (count_lt l k _ (by omega) (by omega)))]
    exact compare l k sum r mid hs hmS hr
  have hzm' := hzm.trans hwm'
  have hr' := hreg.trans (c := clobbers) hzr (fun _ x => x) (by decide)
  have hp := (((hsu.trans huv).trans hvw).trans hwz)
  have hzlo : z.getReg .x18 = word lo := by
    rw [hzr .x18 (by decide), hwr .x18 (by decide), hvr .x18 (by decide), hur .x18 (by decide), h.loReg]
  have hzhi : z.getReg .x27 = word hi := by
    rw [hzr .x27 (by decide), hwr .x27 (by decide), hvr .x27 (by decide), hur .x27 (by decide), h.hiReg]
  have hzmid : z.getReg .x26 = word mid := by rw [hzr .x26 (by decide), hwr .x26 (by decide), hv26]
  have hzskip : pair z .x25 .x9 = BitVec.ofNat 128 (mass l k sum lo) := by
    rw [pair, hzr .x25 (by decide), hzr .x9 (by decide), hwr .x25 (by decide), hwr .x9 (by decide),
      hvr .x25 (by decide), hvr .x9 (by decide), hur .x25 (by decide), hur .x9 (by decide), ← pair, h.skipped]
  have hout (t : MachineState) (hmem : t.mem = s.mem) (hregs : RegsPreserved clobbers s t)
      (hpc : t.pc = 0x23a4#64) (a b : Nat) (ha : t.getReg .x18 = word a) (hb : t.getReg .x27 = word b)
      (hs : pair t .x25 .x9 = BitVec.ofNat 128 (mass l k sum a)) :
      At t l k sum r a b := by
    refine ⟨h.toCore.transport hmem hregs, hpc, ha, hb, ?_, hs⟩
    rw [pair, hregs .x22 (by decide), hregs .x23 (by decide), ← pair, h.base]
  by_cases he : (bucketAt l k sum r).1 < mid
  · dsimp only
    simp only [show (bucketAt l k sum r).1 < (lo + hi) / 2 from he, if_true]
    have hzpc : z.pc = 0x23e8#64 := by rw [hzp, hc.mpr he]; rfl
    obtain ⟨t, hzt, htp, ht27, htm, htr⟩ := VerifyAccHtUnrankHead.shrink_high z hzpc
    have hm' := htm.trans hzm'
    have htr' := hr'.trans (c := clobbers) htr (fun _ x => x) (by decide)
    refine ⟨2 + 8 + ncdf + j + 2, 2 + 8 + ccdf + j + 2, by omega, t, hp.trans hzt, hm', htr',
      hout t hm' htr' htp lo mid ((htr .x18 (by decide)).trans hzlo) (ht27.trans hzmid) ?_⟩
    rw [pair, htr .x25 (by decide), htr .x9 (by decide), ← pair, hzskip]
  · dsimp only
    simp only [show ¬(bucketAt l k sum r).1 < (lo + hi) / 2 from he, if_false]
    have hzpc : z.pc = 0x23fc#64 := by rw [hzp, Bool.eq_false_iff.mpr (mt hc.mp he)]; rfl
    obtain ⟨t, hzt, htp, ht18, ht25, ht9, htm, htr⟩ := VerifyAccHtUnrankHead.shrink_low z hzpc
    have hm' := htm.trans hzm'
    have htr' := hr'.trans (c := clobbers) htr (fun _ x => x) (by decide)
    refine ⟨2 + 8 + ncdf + j + 4, 2 + 8 + ccdf + j + 4, by omega, t, hp.trans hzt, hm', htr',
      hout t hm' htr' htp mid hi (ht18.trans hzmid) ((htr .x27 (by decide)).trans hzhi) ?_⟩
    rw [pair, ht25, ht9, ← pair, hzVal]

theorem run (s : MachineState) (l : Fin 4) (k sum r lo hi fuel : Nat)
    (hk : 0 < k) (hK : k + 1 ≤ htL l) (hs : sum ≤ htTargetSum l)
    (hreach : htTargetSum l ≤ sum + (htL l - (k + 1)) * (htW l - 1))
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum)
    (hl : lower (htW l) k sum ≤ lo) (hh : hi ≤ upper (htW l) sum)
    (hlo : lo ≤ (bucketAt l k sum r).1) (hhi : (bucketAt l k sum r).1 < hi)
    (hw : hi - lo ≤ 2 ^ fuel) (h : At s l k sum r lo hi) :
    ∃ n c, c ≤ 95 * fuel + 2 ∧ ∃ t, Steps verifyImage s n c t ∧ t.pc = 0x240c#64 ∧
      t.getReg .x18 = word (bucketAt l k sum r).1 ∧
      pair t .x25 .x9 = BitVec.ofNat 128 (mass l k sum (bucketAt l k sum r).1) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let d := (bucketAt l k sum r).1
  by_cases hwide : lo + 1 < hi
  · cases fuel with
    | zero => simp only [pow_zero] at hw; omega
    | succ fuel =>
      let mid := (lo + hi) / 2
      have hm0 : lo < mid := by dsimp [mid]; omega
      have hm1 : mid < hi := by dsimp [mid]; omega
      have hm2 : mid - lo ≤ 2 ^ fuel := by rw [pow_succ] at hw; dsimp [mid]; omega
      have hm3 : hi - mid ≤ 2 ^ fuel := by rw [pow_succ] at hw; dsimp [mid]; omega
      obtain ⟨n, c, hc, u, hsu, hum, hur, hu⟩ := round s l k sum r lo hi hk hK hs hreach hr hl hh hwide h
      have hnext : ∃ n' c', c' ≤ 95 * fuel + 2 ∧ ∃ t, Steps verifyImage u n' c' t ∧
          t.pc = 0x240c#64 ∧ t.getReg .x18 = word d ∧ pair t .x25 .x9 = BitVec.ofNat 128 (mass l k sum d) ∧
          t.mem = u.mem ∧ RegsPreserved clobbers u t := by
        by_cases he : d < mid
        · simp only [show (bucketAt l k sum r).1 < (lo + hi) / 2 from he, if_true] at hu
          exact run u l k sum r lo mid fuel hk hK hs hreach hr hl (by omega) hlo he hm2 hu
        · simp only [show ¬(bucketAt l k sum r).1 < (lo + hi) / 2 from he, if_false] at hu
          exact run u l k sum r mid hi fuel hk hK hs hreach hr (by omega) hh (Nat.le_of_not_gt he) hhi hm3 hu
      obtain ⟨n', c', hc', t, hut, htp, ht18, htSkip, htm, htr⟩ := hnext
      exact ⟨n + n', c + c', by omega, t, hsu.trans hut, htp, ht18, htSkip, htm.trans hum,
        hur.trans htr (fun _ x => x) (fun _ x => x)⟩
  · have he : lo = d := by omega
    obtain ⟨t, hst, htp, htm, htr⟩ := VerifyAccHtUnrankHead.search_head s lo hi (by omega)
      (hh.trans ((Nat.min_le_left ..).trans (width_le l))) h.pc h.loReg h.hiReg
    refine ⟨2, 2, by omega, t, hst, htp.trans (if_neg hwide), ?_, ?_, htm, htr.mono (by decide)⟩
    · rw [htr .x18 (by decide), h.loReg, he]
    · rw [pair, htr .x25 (by decide), htr .x9 (by decide), ← pair, h.skipped, he]
termination_by fuel

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankSearch
