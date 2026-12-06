import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRead

import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankMath

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup (word clobbers)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords (pair sub_pair)
open private full_words imageNat_lt entry_location rowMaximum_small from
  ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

shrincs_block reflectTest := symRun {} verify_block_2bd8 0x2bd8#64 2
shrincs_block reflectReturn := symRun {} verify_block_2bdc 0x2bdc#64 8

private theorem total_words (s : MachineState) (l : Fin 4) (k : Nat) (hk : k < htL l)
    (hro : RodataAt verifyImage s) (h12 : s.getReg .x12 = word (rowAddress l k)) :
    s.getMem (s.getReg .x12 + 24#64) ++ s.getMem (s.getReg .x12 + 16#64) = BitVec.ofNat 128 (total l k) := by
  let a := rowAddress l k
  have hh : 0xfdef90 ≤ a ∧ a + 32 ≤ 0xfffff7 ∧ a % 8 = 0 := by
    have := l.isLt
    have := hk.trans_le (htL_le_23 l)
    dsimp [a, rowAddress, rowsBase]
    omega
  rw [h12, ← show word 24 = 24#64 from rfl, ← show word 16 = 16#64 from rfl, bv_ofNat_add, bv_ofNat_add,
    VerifyAccHtCdfMemory.aligned_word s hro (a + 24) (show 0xfdef90 ≤ _ by omega) (by omega) (by omega),
    VerifyAccHtCdfMemory.aligned_word s hro (a + 16) (show 0xfdef90 ≤ _ by omega) (by omega) (by omega)]
  simpa only [total, a, Nat.add_assoc] using full_words (a + 16) (show 0xfdef90 ≤ _ by omega)

private theorem entry_le_total (l : Fin 4) (k b : Nat)
    (hk : 0 < k) (hK : k < htL l) (hb : b ≤ htTargetSum l)
    (hi : firstIndex l k ≤ min b (maximum l k - 1 - b))
    (hI : min b (maximum l k - 1 - b) ≤ lastIndex l k) :
    entry l k (min b (maximum l k - 1 - b)) ≤ total l k := by
  let i := min b (maximum l k - 1 - b)
  obtain ⟨_, _, ht, he⟩ := VerifyAccHtCdfTable.row_spec l k hk hK
  have hc := he i hi hI
  rw [VerifyAccHtCdf.closedCount_eq _ (htTargetSum l) _ _ hk (by
    have hi' : i ≤ b := Nat.min_le_left ..; omega),
    ← VerifyAccHtCdf.count_eq_cumulative _ _ _ _ (by have hi' : i ≤ b := Nat.min_le_left ..; omega)] at hc
  have he' : entry l k i = VerifyAccHtCdf.count (htW l) k (i + 1) := Int.ofNat_inj.mp hc
  change entry l k i ≤ total l k
  rw [he', ht]
  exact VerifyAccHtCdf.count_le_pow _ _ _

private theorem return_count (s : MachineState) (l : Fin 4) (k b : Nat)
    (hk : 0 < k) (hK : k < htL l) (hb : b ≤ htTargetSum l) (hbMax : b < maximum l k)
    (hi : firstIndex l k ≤ min b (maximum l k - 1 - b))
    (hI : min b (maximum l k - 1 - b) ≤ lastIndex l k)
    (hp : s.pc = 0x2bd8#64)
    (h12 : s.getReg .x12 = word (rowAddress l k)) (h13 : s.getReg .x13 = word b)
    (h14 : s.getReg .x14 = word (maximum l k - 1 - b)) (hro : RodataAt verifyImage s)
    (hPair : pair s .x10 .x11 = BitVec.ofNat 128 (entry l k (min b (maximum l k - 1 - b)))) :
    ∃ n ≤ 8, ∃ t, Steps verifyImage s n n t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      pair t .x10 .x11 = BitVec.ofNat 128 (lookup l k (b : Int)) ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t := by
  let m := maximum l k - 1 - b
  let u := reflectTest.res.toState s
  have hsu := symRun_sound reflectTest codeAt_verify_block_2bd8 s hp (by
    simp [reflectTest.res, Result.obligs, Oblig.all])
  have hs : maximum l k ≤ 1518 := rowMaximum_small l k hK
  have hup : u.pc = if b ≤ m then 0x2b6c#64 else 0x2bdc#64 := by
    change (if !(s.getReg .x14).ult (s.getReg .x13) then 0x2b6c#64 else 0x2bdc#64) = _
    rw [h14, h13]
    have he : (word m).ult (word b) = true ↔ m < b := by
      rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by dsimp [m]; omega),
        bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : b ≤ m
    · rw [if_pos h, Bool.eq_false_iff.mpr (mt he.mp (by omega))]; rfl
    · rw [if_neg h, he.mpr (by omega)]; rfl
  have hur : RegsPreserved [] s u := SymState.regsPreserved (st := reflectTest.res.st) rfl s _
  have hv : ∀ o ∈ reflectReturn.res.st.obl, o.holds u := by
    have hrow : (u.getReg .x12) = word (rowAddress l k) := h12
    have ha : rowAddress l k + 32 ≤ 0xfffff7 ∧ rowAddress l k % 8 = 0 := by
      have := l.isLt
      have := hK.trans_le (htL_le_23 l)
      unfold rowAddress rowsBase
      omega
    intro o ho
    simp only [reflectReturn.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;>
      simp only [Oblig.holds, E.eval, Addr.eval, hrow] <;>
      first
      | rw [← show word 24 = 24#64 from rfl, bv_ofNat_add]
        apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;>
          first | (change _ ≤ 2 ^ 24; omega) | omega
      | rw [← show word 16 = 16#64 from rfl, bv_ofNat_add]
        apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;>
          first | (change _ ≤ 2 ^ 24; omega) | omega
  have hlookup : lookup l k (b : Int) =
      if b ≤ m then entry l k (min b m) else total l k - entry l k (min b m) := by
    simp only [lookup, show ¬(b : Int) < 0 by omega, if_false, Int.toNat_natCast, Nat.not_le.mpr hbMax]
    change (if min b m = b then entry l k (min b m) else _) = _
    by_cases h : b ≤ m
    · rw [if_pos h, if_pos (Nat.min_eq_left h)]
    · rw [if_neg h, if_neg (by rw [Nat.min_eq_right (by omega : m ≤ b)]; omega)]
  by_cases h : b ≤ m
  · let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
    have hut := Steps.of_ret codeAt_verify_block_2b6c 0 rfl u (hup.trans (if_pos h))
    refine ⟨2, by decide, t, hsu.trans hut, hur .x1 (by decide) ▸ rfl, ?_, rfl, hur.mono (by simp)⟩
    change pair u .x10 .x11 = _
    rw [pair, hur .x10 (by decide), hur .x11 (by decide), ← pair, hPair, hlookup, if_pos h]
  · let t := reflectReturn.res.toState u
    have hut := symRun_sound reflectReturn codeAt_verify_block_2bdc u (hup.trans (if_neg h))
      ((Oblig.all_iff u _).mpr hv)
    refine ⟨8, le_rfl, t, hsu.trans hut, rfl, ?_, rfl,
      hur.trans (SymState.regsPreserved (st := reflectReturn.res.st) (clob := clobbers) rfl u _) (by simp) (fun _ x => x)⟩
    have hsub :
        pair t .x10 .x11 =
          (s.getMem (s.getReg .x12 + 24#64) ++ s.getMem (s.getReg .x12 + 16#64)) - pair s .x10 .x11 :=
      sub_pair (s.getMem (s.getReg .x12 + 16#64)) (s.getMem (s.getReg .x12 + 24#64))
        (s.getReg .x10) (s.getReg .x11)
    rw [hsub, total_words s l k hK hro h12, hPair, hlookup, if_neg h]
    have het := entry_le_total l k b hk hK hb hi hI
    change BitVec.ofNat 128 (total l k) - BitVec.ofNat 128 (entry l k (min b m)) =
      BitVec.ofNat 128 (total l k - entry l k (min b m))
    have ht : total l k < 2 ^ 128 := imageNat_lt _ 16
    change entry l k (min b m) ≤ total l k at het
    exact VerifyAccHtUnrankMath.sub128 ht het

/-- Execute the table-based inclusive CDF for a reachable nonnegative bound. -/
theorem run (s : MachineState) (l : Fin 4) (k b : Nat) (hk : 0 < k) (hK : k < htL l)
    (hlo : lowerBound l k ≤ b) (hhi : b ≤ htTargetSum l)
    (hp : s.pc = 0x2aa0#64)
    (h10 : s.getReg .x10 = word l.val) (h11 : s.getReg .x11 = word (htW l))
    (h12 : s.getReg .x12 = word k) (h13 : s.getReg .x13 = word b) (hro : RodataAt verifyImage s) :
    ∃ n c, c ≤ 73 ∧ ∃ t, Steps verifyImage s n c t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      pair t .x10 .x11 = BitVec.ofNat 128 (VerifyAccHtUnrank.cumulative (htW l) (htTargetSum l) k (b + 1)) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  obtain ⟨u, hsu, hup, hu10, hu12, hu13, hum, hur⟩ :=
    VerifyAccHtCdfLookup.dispatch s l k b hK hhi hp h10 h11 h12 h13
  have hLookup := VerifyAccHtCdfTable.lookup_eq_cumulative l k (b : Int) hk hK hlo hhi
  have huData : RodataAt verifyImage u := by
    intro i hi
    simpa only [MachineState.getByte, MachineState.getMem, hum] using hro i hi
  by_cases hfull : maximum l k ≤ b
  · obtain ⟨t, hut, htp, ht, htm, htr⟩ :=
      VerifyAccHtCdfLookup.full u l k hK (hup.trans (if_pos hfull)) hu12 huData
    rw [hur .x1 (by decide)] at htp
    have hr : lookup l k (b : Int) = total l k := by
      simp only [lookup, show ¬(b : Int) < 0 by omega, if_false, Int.toNat_natCast, hfull, if_true]
    rw [← hr, hLookup] at ht
    exact ⟨15, 21, by decide, t, hsu.trans hut, htp, ht, htm.trans hum, hur.trans htr (fun _ x => x) (fun _ x => x)⟩
  · let m := maximum l k - 1 - b
    let i := min b m
    obtain ⟨hi, hI⟩ := index_bounds l k b hlo (Nat.le_min.mpr ⟨hhi, by omega⟩)
    obtain ⟨p, hpb, v, huv, hvp, hv11, hv14, hvm, hvr⟩ :=
      VerifyAccHtCdfLookup.reflect u l k b hK (Nat.lt_of_not_ge hfull) (hup.trans (if_neg hfull)) hu10 hu13
    have hvData : RodataAt verifyImage v := by
      intro i hi
      simpa only [MachineState.getByte, MachineState.getMem, hvm] using huData i hi
    obtain ⟨w, hvw, hwp, hw10, hw11, hwm, hwr⟩ :=
      VerifyAccHtCdfLookup.address v l k i hk hK hi hI hvp hv11 ((hvr .x12 (by decide)).trans hu12) hvData
    have hwData : RodataAt verifyImage w := by
      intro i hi
      simpa only [MachineState.getByte, MachineState.getMem, hwm] using hvData i hi
    obtain ⟨⟨hs, hS, _, _⟩, _, _, _⟩ := VerifyAccHtCdfTable.row_spec l k hk hK
    obtain ⟨ha, hend, _⟩ := entry_location l k i hk hK hi hI
    have read : ∃ n ≤ 26, ∃ z, Steps verifyImage w n n z ∧ z.pc = 0x2bd8#64 ∧
        pair z .x10 .x11 = BitVec.ofNat 128 (entry l k i) ∧ z.mem = w.mem ∧ RegsPreserved VerifyAccHtCdfRead.clobbers w z := by
      by_cases hw : 8 < size l k
      · exact VerifyAccHtCdfRead.wide w _ _ ha (by simpa only [hw, if_true] using hend) hw hS
          (hwp.trans (if_pos hw)) hw10 hw11 hwData
      · obtain ⟨n, hn, z, hs, hp, hv, hm, hr⟩ := VerifyAccHtCdfRead.narrow w _ _ ha
          (by simpa only [hw, if_false] using hend) hs (by omega) (hwp.trans (if_neg hw)) hw10 hw11 hwData
        exact ⟨n, by omega, z, hs, hp, hv, hm, hr⟩
    obtain ⟨q, hq, z, hwz, hzp, hv, hzm, hzr⟩ := read
    have hzr' : RegsPreserved clobbers s z :=
      hur.trans (hvr.trans (hwr.mono (c₂ := clobbers) (by decide)) (by decide) (fun _ h => h)) (fun _ h => h) (fun _ h => h) |>.trans hzr
        (fun _ h => h) (by decide)
    have hZData : RodataAt verifyImage z := by
      intro i hi
      simpa only [MachineState.getByte, MachineState.getMem, hzm] using hwData i hi
    obtain ⟨n, hn, t, hzt, htp, ht, htm, htr⟩ := return_count z l k b hk hK hhi (Nat.lt_of_not_ge hfull)
      hi hI hzp ((hzr .x12 (by decide)).trans ((hwr .x12 (by decide)).trans ((hvr .x12 (by decide)).trans hu12)))
      ((hzr .x13 (by decide)).trans ((hwr .x13 (by decide)).trans ((hvr .x13 (by decide)).trans hu13)))
      ((hzr .x14 (by decide)).trans ((hwr .x14 (by decide)).trans hv14)) hZData hv
    rw [hzr' .x1 (by decide)] at htp
    rw [hLookup] at ht
    exact ⟨12 + p + 13 + q + n, 18 + p + 16 + q + n, by omega, t,
      ((((hsu.trans huv).trans hvw).trans hwz).trans hzt), htp, ht,
      htm.trans (hzm.trans (hwm.trans (hvm.trans hum))), hzr'.trans htr (fun _ h => h) (fun _ h => h)⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRun
