import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankSearch
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankStore

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit (word stack rankLow)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankStore (digitAddr dstSlot workRanges saved)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank (lower upper digits select select_eq_bucket)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankSearch (Core)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankMath
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords (pair)
open private digitNat from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankStore
open private ways ways_eq_layerCount from ShrincsGolfCandidate.F139_2846.Digits

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev ranges : List (Nat × Nat) :=
  VerifyAccHtUnrankInit.ranges ++ VerifyAccHtUnrankStore.digitRange

private theorem rodata_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hf : MemEqOutside rs s t) (ha : ∀ a ∈ rs, a.1 % 8 = 0 ∧ a.2 % 8 = 0)
    (hb : ∀ a ∈ rs, a.2 ≤ 0xfdef90) (h : RodataAt verifyImage s) : RodataAt verifyImage t := by
  intro i hi
  have hn : i < 135271 := by
    have hl : verifyImage.data.length = 135271 := by simpa only [verifyImage] using verifyRodataBytes_length
    rwa [hl] at hi
  refine (hf.getByte ha _ (fun a hr => Or.inr ?_)).trans (h i hi)
  rw [dataBase_verify, bv_ofNat_toNat_of_lt (by omega)]
  exact (hb a hr).trans (by omega)

private theorem work_rodata {s t : MachineState} (hf : MemEqOutside workRanges s t)
    (h : RodataAt verifyImage s) : RodataAt verifyImage t :=
  rodata_frame hf (by decide) (by decide) h

private theorem init_search (s : MachineState) (l : Fin 4) (k sum r : Nat)
    (hk : 0 < k) (hK : k + 1 ≤ htL l) (hs : sum ≤ htTargetSum l)
    (hreach : htTargetSum l ≤ sum + (htL l - (k + 1)) * (htW l - 1))
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum)
    (hp : s.pc = 0x2358#64) (h : Core s l k sum r) :
    ∃ n c, c ≤ 95 ∧ ∃ t, Steps verifyImage s n c t ∧ t.mem = s.mem ∧
      VerifyAccHtUnrankSearch.At t l k sum r (lower (htW l) k sum) (upper (htW l) sum) := by
  let lo := lower (htW l) k sum
  let hi := upper (htW l) sum
  obtain ⟨_, hhi, _, _, _⟩ := bucket_spec l k sum r hs hr
  have hlo : lo < htW l := (bucket_spec l k sum r hs hr).1.trans_lt (hhi.trans_le (Nat.min_le_left ..))
  obtain ⟨a, ha, u, hsu, hup, hu27, hum, hur⟩ := VerifyAccHtUnrankHead.init_upper s _ sum
    (width_le l) (hs.trans (sum_le l)) hp h.width h.weight
  have hu := h.transport hum (hur.mono (by decide))
  obtain ⟨v, huv, hvp, hvra, hv10, hv11, hv12, hv13, hv18, hvm, hvr⟩ :=
    VerifyAccHtUnrankHead.call_base u l k sum (by omega) hs hup hu.layer hu.width hu.suffix hu.weight
  have hv := hu.transport hvm (hvr.mono (by decide))
  obtain ⟨b, c, hc, w, hvw, hwp, hwVal, hwm, hwr⟩ :=
    VerifyAccHtCdfRun.run v l k (sum - lo) hk (by omega) (lookup_bound l k sum lo (by omega) hreach hlo)
      ((Nat.sub_le ..).trans hs) hvp hv10 hv11 hv12 hv13 hv.data
  have hwp' : w.pc = 0x2394#64 := by rw [hwp, hvra]; rfl
  have hw := hv.transport hwm (hwr.mono (by decide))
  obtain ⟨t, hwt, htp, ht22, ht23, ht25, ht9, htm, htr⟩ := VerifyAccHtUnrankHead.start_search w hwp'
  have ht : Core t l k sum r :=
    ⟨(htr .x2 (by decide)).trans hw.sp, (htr .x8 (by decide)).trans hw.layer,
      (htr .x20 (by decide)).trans hw.width, (htr .x21 (by decide)).trans hw.suffix,
      (htr .x24 (by decide)).trans hw.weight, by
        rw [htr .x19 (by decide), show t.getMem rankLow = w.getMem rankLow by simp only [MachineState.getMem, htm]]
        exact hw.rank,
      fun i hi => by simpa only [MachineState.getByte, MachineState.getMem, htm] using hw.data i hi⟩
  refine ⟨a + 12 + b + 4, a + 15 + c + 4, by omega, t, (((hsu.trans huv).trans hvw).trans hwt),
    htm.trans (hwm.trans (hvm.trans hum)), ⟨ht, htp, ?_, ?_, ?_, ?_⟩⟩
  · rw [htr .x18 (by decide), hwr .x18 (by decide), hv18]
  · rw [htr .x27 (by decide), hwr .x27 (by decide), hvr .x27 (by decide), hu27]
  · rw [pair, ht22, ht23, ← pair, hwVal]
  · rw [pair, ht25, ht9, mass_start]
    rfl

private theorem digit (s : MachineState) (l : Fin 4) (i k sum r : Nat)
    (hi : i < 23) (hk : 0 < k) (hK : i + (k + 1) = htL l) (hs : sum ≤ htTargetSum l)
    (hreach : htTargetSum l ≤ sum + i * (htW l - 1))
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum)
    (hp : s.pc = 0x2354#64) (h : Core s l k sum r) (hdst : s.getReg .x13 = digitAddr i) :
    let b := bucketAt l k sum r
    ∃ n c, c ≤ 776 ∧ ∃ t, Steps verifyImage s n c t ∧ t.pc = (if k = 1 then 0x2438#64 else 0x2354#64) ∧
      Core t l (k - 1) (sum - b.1) b.2 ∧ t.getReg .x13 = digitAddr (i + 1) ∧
      t.getByte (digitAddr i) = BitVec.ofNat 8 b.1 ∧
      (∀ j < 23, j < i → t.getByte (digitAddr j) = s.getByte (digitAddr j)) ∧ MemEqOutside workRanges s t := by
  let b := bucketAt l k sum r
  let lo := lower (htW l) k sum
  let hi' := upper (htW l) sum
  have hreach' : htTargetSum l ≤ sum + (htL l - (k + 1)) * (htW l - 1) := by
    rwa [show htL l - (k + 1) = i by omega]
  have hw : hi' - lo ≤ 2 ^ 7 := (Nat.sub_le _ _).trans ((Nat.min_le_left ..).trans ((width_le l).trans (by decide)))
  obtain ⟨hlo, hhi, hb, hrem, he⟩ := bucket_spec l k sum r hs hr
  obtain ⟨u, hsu, hup, hudst, huf, hur⟩ := VerifyAccHtUnrankStore.save s (digitAddr i) hp h.sp hdst
  have huf' : MemEqOutside workRanges s u := huf.mono (by
    intro a ha range hr
    simp only [List.mem_singleton] at hr
    subst range
    have hn := ha (dstSlot.toNat, (stack + 24#64).toNat) (by simp [workRanges, VerifyAccHtUnrankStore.locals])
    change a.toNat < 0xfdee08 ∨ 0xfdee18 ≤ a.toNat at hn
    change a.toNat < 0xfdee08 ∨ 0xfdee10 ≤ a.toNat
    omega)
  have hRank : u.getMem rankLow = s.getMem rankLow := huf _ (by decide)
  have hu : Core u l k sum r :=
    ⟨(hur .x2 (by simp)).trans h.sp, (hur .x8 (by simp)).trans h.layer, (hur .x20 (by simp)).trans h.width,
     (hur .x21 (by simp)).trans h.suffix, (hur .x24 (by simp)).trans h.weight,
     by rw [hur .x19 (by simp), hRank, h.rank], work_rodata huf' h.data⟩
  obtain ⟨n, c, hc, v, huv, hvm, hv⟩ := init_search u l k sum r hk (by omega) hs hreach' hr hup hu
  obtain ⟨n', c', hc', w, hvw, hwp, hw18, hwskip, hwm, hwr⟩ :=
    VerifyAccHtUnrankSearch.run v l k sum r lo hi' 7 hk (by omega) hs hreach' hr le_rfl le_rfl hlo hhi hw hv
  have hw := hv.toCore.transport hwm hwr
  have hwm' := hwm.trans hvm
  have hmem (addr : Word) : w.getMem addr = u.getMem addr := by simp only [MachineState.getMem, hwm']
  have hK' : k ≤ 22 := by have := htL_le_23 l; omega
  obtain ⟨t, hwt, htp, htrank, ht21, ht24, ht13, htByte, htOther, htf, htr⟩ :=
    VerifyAccHtUnrankStore.commit w i b.1 sum k _ _ hi hb (hs.trans (sum_le l)) hk hK' hwp hw.sp
      hw.rank hwskip hw18 hw.suffix hw.weight ((hmem _).trans hudst)
  have hwtf : MemEqOutside workRanges u w := fun a _ => hmem a
  have hf := (huf'.trans hwtf).trans htf
  have he' : r - mass l k sum b.1 = b.2 := by change r = mass l k sum b.1 + b.2 at he; omega
  have hrank := sub128 (rank_lt l (k + 1) sum r (by omega) hs hr) (show mass l k sum b.1 ≤ r by
    change r = mass l k sum b.1 + b.2 at he
    omega)
  rw [hrank, he'] at htrank
  refine ⟨1 + n + n' + 13, 1 + c + c' + 13, by omega, t, (((hsu.trans huv).trans hvw).trans hwt), htp,
    ⟨(htr .x2 (by decide)).trans hw.sp, (htr .x8 (by decide)).trans hw.layer,
      (htr .x20 (by decide)).trans hw.width, ht21, ht24, htrank, work_rodata hf h.data⟩,
    ht13, htByte, ?_, hf⟩
  intro j hj hji
  rw [htOther j hj (by omega)]
  have he : w.getByte (digitAddr j) = u.getByte (digitAddr j) := by
    simp only [MachineState.getByte, MachineState.getMem, hwm']
  rw [he]
  apply huf.getByte (by decide)
  intro a ha
  simp only [List.mem_singleton] at ha
  subst a
  rw [digitNat j hj]
  right
  change 0xfdee10 ≤ 0xfdeeb1 + j
  omega

private theorem saved_frame {s t : MachineState} (h : MemEqOutside workRanges s t)
    {r : Reg} {o : Nat} (hr : (r, o) ∈ saved) :
    t.getMem (stack + word o) = s.getMem (stack + word o) := by
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h' | h' | h' | h' | h' | h' | h' | h' <;>
    injection h' with _ ho <;> subst o <;> exact h _ (by decide)

private theorem loop (s : MachineState) (l : Fin 4) (i k sum r : Nat)
    (hK : i + (k + 1) = htL l) (hs : sum ≤ htTargetSum l)
    (hreach : htTargetSum l ≤ sum + i * (htW l - 1))
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum)
    (hp : s.pc = (if k = 0 then 0x2438#64 else 0x2354#64))
    (h : Core s l k sum r) (hdst : s.getReg .x13 = digitAddr i) :
    ∃ n c, c ≤ 776 * k + 16 ∧ ∃ t, Steps verifyImage s n c t ∧
      t.pc = (s.getMem (stack + 120#64) &&& ~~~1#64) ∧ t.getReg .x2 = VerifyStart.stack ∧
      (∀ reg o, (reg, o) ∈ saved → t.getReg reg = s.getMem (stack + word o)) ∧
      (∀ j : Fin (k + 1), t.getByte (digitAddr (i + j.val)) =
        BitVec.ofNat 8 (digits (htW l) (htTargetSum l) (k + 1) sum r j)) ∧
      (∀ j < 23, j < i → t.getByte (digitAddr j) = s.getByte (digitAddr j)) ∧ MemEqOutside workRanges s t := by
  have hL := htL_le_23 l
  have hi : i < 23 := by omega
  cases k with
  | zero =>
    obtain ⟨t, hst, htp, htsp, hts, htb, hto, htf⟩ :=
      VerifyAccHtUnrankStore.finish s i sum hi (hp.trans (if_pos rfl)) h.sp hdst h.weight
    refine ⟨16, 16, by omega, t, hst, htp, htsp, hts, ?_, fun j hj hji => hto j hj (by omega), htf⟩
    intro j
    have hj : j.val = 0 := by omega
    simpa only [hj, Nat.add_zero, digits] using htb
  | succ k =>
    let b := bucketAt l (k + 1) sum r
    obtain ⟨_, hub, hb, hr', _⟩ := bucket_spec l (k + 1) sum r hs hr
    obtain ⟨n, c, hc, u, hsu, hup, hu, hudst, hubyte, huold, huf⟩ :=
      digit s l i (k + 1) sum r hi (by omega) hK hs hreach hr (hp.trans (if_neg (by omega))) h hdst
    have hup' : u.pc = (if k = 0 then 0x2438#64 else 0x2354#64) := by
      simpa only [Nat.add_eq_right] using hup
    have hreach' : htTargetSum l ≤ sum - b.1 + (i + 1) * (htW l - 1) := by
      have hbW : b.1 < htW l := hub.trans_le (Nat.min_le_left ..)
      change b.1 ≤ sum at hb
      rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨n', c', hc', t, hut, htp, htsp, hts, htb, hto, htf⟩ :=
      loop u l (i + 1) k (sum - b.1) b.2 (by omega) ((Nat.sub_le ..).trans hs) hreach' hr' hup' hu hudst
    have hra : u.getMem (stack + 120#64) = s.getMem (stack + 120#64) :=
      saved_frame huf (r := .x1) (o := 120) (by decide)
    refine ⟨n + n', c + c', by omega, t, hsu.trans hut, ?_, htsp, ?_, ?_, ?_, huf.trans htf⟩
    · rwa [hra] at htp
    · exact fun reg o ho => (hts reg o ho).trans (saved_frame huf ho)
    · intro j
      let picked := select (htW l) (htTargetSum l) (k + 1) sum r
      change t.getByte (digitAddr (i + j.val)) =
        BitVec.ofNat 8 (Fin.cons (α := fun _ => Nat) picked.1
          (digits (htW l) (htTargetSum l) (k + 1) (sum - picked.1) picked.2) j)
      have hpicked : picked = b := select_eq_bucket _ _ _ _ _ (width_le l) hs hr
      rw [hpicked]
      refine Fin.cases ?_ (fun a => ?_) j
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using (hto i hi (by omega)).trans hubyte
      · simp only [Fin.val_succ, Fin.cons_succ]
        rw [show i + (a.val + 1) = i + 1 + a.val by omega]
        exact htb a
    · intro j hj hji
      exact (hto j hj (by omega)).trans (huold j hj hji)
termination_by k

/-- Execute all fixed-sum digit stores and restore the caller's saved registers. -/
theorem run (s : MachineState) (l : Fin 4) (r : Fin (layerCount l))
    (hpc : s.pc = verify_pc_unrank_wots) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h10 : s.getReg .x10 = word l.val) (h13 : s.getReg .x13 = VerifyAccRankCall.digitsPtr)
    (hrank : pair s .x11 .x12 = BitVec.ofNat 128 r.val) (hro : RodataAt verifyImage s) :
    ∃ n c, c ≤ 17200 ∧ ∃ t, Steps verifyImage s n c t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = VerifyStart.stack ∧
      (∀ reg o, (reg, o) ∈ saved → t.getReg reg = s.getReg reg) ∧
      (∀ j : Fin (htL l), t.getByte (digitAddr j.val) = BitVec.ofNat 8 (unrankWots l r j)) ∧
      MemEqOutside ranges s t := by
  obtain ⟨u, hsu, hu, huf, h1, h8, h9, h18, h19, h20, h21, h27⟩ :=
    VerifyAccHtUnrankInit.run s l r _ hpc hsp h10 h13 hrank hro
  have hL : 0 < htL l := by fin_cases l <;> decide
  have he : htL l - 1 + 1 = htL l := by omega
  have hnonzero : htL l - 1 ≠ 0 := by fin_cases l <;> decide
  have huCore : Core u l (htL l - 1) (htTargetSum l) r.val :=
    ⟨hu.sp, hu.layer, hu.width, hu.suffix, hu.weight, hu.rank, rodata_frame huf (by decide) (by decide) hro⟩
  obtain ⟨n, c, hc, t, hut, htp, htsp, hts, htb, _, htf⟩ :=
    loop u l 0 (htL l - 1) (htTargetSum l) r.val (by simp [he]) le_rfl (by simp)
      (by rw [he, ways_eq_layerCount]; exact r.isLt) (by simpa only [if_neg hnonzero] using hu.pc) huCore
      (by simpa only [digitAddr, show word 0 = 0#64 from rfl, BitVec.add_zero] using hu.output)
  have hm : ∀ reg o, (reg, o) ∈ saved → u.getMem (stack + word o) = s.getReg reg := by
    intro reg o ho
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with hh | hh | hh | hh | hh | hh | hh | hh <;> injection hh with e₁ e₂ <;>
      subst reg <;> subst o <;> assumption
  have hLf := htL_le_23 l
  refine ⟨32 + n, 32 + c, by omega, t, hsu.trans hut, ?_, htsp, ?_, ?_, ?_⟩
  · rwa [h1] at htp
  · exact fun reg o ho => (hts reg o ho).trans (hm reg o ho)
  · intro j
    have hh := htb (Fin.cast he.symm j)
    simp only [Nat.zero_add, Fin.val_cast] at hh
    have eq (m : Nat) (h : m = htL l) :
        digits (htW l) (htTargetSum l) m (htTargetSum l) r.val (Fin.cast h.symm j) =
          unrankWots l r j := by
      subst m
      exact congrFun (VerifyAccHtUnrank.digits_eq_unrankWots l r) j
    rw [eq _ he] at hh
    exact hh
  · exact (huf.mono (by
      intro a ha rd hd
      exact ha rd (List.mem_append_left _ hd))).trans (htf.mono (by
      intro a ha rd hd
      simp only [workRanges, VerifyAccHtUnrankStore.locals, VerifyAccHtUnrankStore.digitRange,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · have hh := ha (stack.toNat, VerifyStart.stack.toNat) (by decide)
        change a.toNat < 0xfdee00 ∨ 0xfdee80 ≤ a.toNat at hh
        change a.toNat < 0xfdee08 ∨ 0xfdee18 ≤ a.toNat
        omega
      · exact ha _ (by decide)))

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankLoop
