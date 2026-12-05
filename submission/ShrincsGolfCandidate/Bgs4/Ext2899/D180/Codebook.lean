import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# EXT-4 `D180` BGS-CC codebook (`9L5` butterfly, self-contained)

Constant-sum code `c = [5, 6, 7, 6, 5, 8]`, `E = 14`, `N = 6804` codewords in lexicographic order
(digit 0 most significant), PCW keep mask with `BGS_NK = 2300` kept ranks (`kept_2300.json`,
`.bin` sha256 `e47c21fd95a9ea2414bd53d1f9c458c52b6acb34b80b85a76d01ab45047c406c`). No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

def BGS_E : Nat := 14
def BGS_N : Nat := 6804
def BGS_NK : Nat := 2300

/-- Chain length caps `c_d`, `d = 0..5`: `[5, 6, 7, 6, 5, 8]`. -/
def bgsCap : Nat → Nat
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 6
  | 4 => 5
  | _ => 8

end ShrincsGolfCandidate.Bgs4.Ext2899.D180

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open scoped BigOperators

/-! ### 0. Shared 1D Sliding-Window Convolution & Little-Endian Radix Engine -/

def convWinGo (rem pref : Nat) (front back : List Nat) (lag : Nat) (acc : List Nat) : List Nat :=
  match rem with
  | 0 => acc.reverse
  | rem + 1 =>
    let x := front.headD 0
    let front' := front.tail
    let p1 := pref + x
    if lag > 0 then
      convWinGo rem p1 front' back (lag - 1) (p1 :: acc)
    else
      let y := back.headD 0
      let p2 := p1 - y
      convWinGo rem p2 front' back.tail 0 (p2 :: acc)

def convWin (w maxS : Nat) (cur : List Nat) : List Nat :=
  convWinGo (maxS + 1) 0 cur cur w []

def convSpec (w : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0

theorem convSpec_zero (w : Nat) (f : Nat → Nat) :
    convSpec w f 0 = if w = 0 then 0 else f 0 := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    unfold convSpec
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ k ∈ Finset.range w, (if k + 1 ≤ 0 then f (0 - (k + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    rw [h0, Nat.zero_add]; rfl

theorem convSpec_succ (w : Nat) (f : Nat → Nat) (s : Nat) :
    convSpec w f (s + 1) =
      if w = 0 then 0
      else convSpec w f s + f (s + 1) - (if w ≤ s + 1 then f (s + 1 - w) else 0) := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, convSpec]
    have hbal :
        (∑ d ∈ Finset.range (w + 1), if d ≤ s + 1 then f (s + 1 - d) else 0) +
          (if w + 1 ≤ s + 1 then f (s + 1 - (w + 1)) else 0) =
        (∑ d ∈ Finset.range (w + 1), if d ≤ s then f (s - d) else 0) + f (s + 1) := by
      rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then f (s + 1 - d) else 0) (w + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ≤ s
      · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
      · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]
    omega

private theorem getD_drop (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  have h := getD_drop l k 0
  rw [Nat.add_zero] at h
  rw [← h]
  cases l.drop k <;> rfl

private theorem tail_drop (l : List Nat) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by
  rw [List.tail_drop]

private theorem convWinGo_spec (w : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s, cur.getD s 0 = f s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = convSpec w f i) →
      ∀ (pref : Nat),
      (if k = 0 then pref = 0 else pref = convSpec w f (k - 1)) →
      let res := convWinGo rem pref (cur.drop k) (cur.drop (k - w)) (w - k) acc
      res.length = k + rem ∧ ∀ i < k + rem, res.getD i 0 = convSpec w f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc pref _
    simp only [convWinGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc pref hpref
    simp only [convWinGo, headD_drop, tail_drop, hcur]
    have hstep_val :
        (if w - k > 0 then pref + f k else pref + f k - f (k - w)) = convSpec w f k := by
      cases k with
      | zero =>
        simp only [↓reduceIte] at hpref
        have hpos : w - 0 > 0 := by omega
        simp only [hpos, ↓reduceIte, hpref, Nat.zero_add, convSpec_zero, show w ≠ 0 by omega]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpref
        rw [hpref, convSpec_succ w f k']
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : k' + 1 < w
        · simp [show w - (k' + 1) > 0 by omega, show ¬ (w ≤ k' + 1) by omega]
        · simp [show w ≤ k' + 1 by omega]
    have hacc' : ∀ (v : Nat), v = convSpec w f k →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 = convSpec w f i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq
        simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : w - k > 0
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w) = cur.drop (k + 1 - w) := by
        rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega]
      have hlag' : w - k - 1 = w - (k + 1) := by omega
      rw [hback, hlag']
      have hres := ih (k + 1) ((pref + f k) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k) (by simp [hstep_val])
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w + 1) = cur.drop (k + 1 - w) := by
        rw [show k - w + 1 = k + 1 - w by omega]
      have hres := ih (k + 1) ((pref + f k - f (k - w)) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k - f (k - w)) (by simp [hstep_val])
      rw [show w - (k + 1) = 0 by omega] at hres
      rw [hback]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem convWin_spec (w maxS : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s ≤ maxS, cur.getD s 0 = f s) (hcur0 : ∀ s > maxS, cur.getD s 0 = 0) :
    (convWin w maxS cur).length = maxS + 1 ∧
      ∀ s ≤ maxS, (convWin w maxS cur).getD s 0 = convSpec w f s := by
  let g : Nat → Nat := fun s => if s ≤ maxS then f s else 0
  have hg : ∀ s, cur.getD s 0 = g s := by
    intro s; by_cases hs : s ≤ maxS
    · simp only [g, hs, ↓reduceIte]; exact hcur s hs
    · simp only [g, hs, ↓reduceIte]; exact hcur0 s (by omega)
  have hgo := convWinGo_spec w hw cur g hg (maxS + 1) 0 [] rfl (by intro i hi; cases hi) 0 rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [convWin, hgo.2 s (by omega)]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≤ s
  · simp [hd, g, show s - d ≤ maxS by omega]
  · simp [hd]

/-! ### PCW keep mask (`2300` of `6804` ranks) -/

/-- Bit `r` is set iff rank `r` (codeword `bgsUnrank r`) is kept. -/
def pcwMask : Nat := 0x80000900000001e0000000000001e00000000000000000002c00000000000000020000008e40000000000000000099dc01a677de01d9df7de000000000000000033b8034defbc03ffbefbe03fdf7df7c0000000001e0000000000001e00000000000000000002c0000000000000000000000000000000000000000000010000677de0099df7de00000000000000003120014defbe83ffbefbe87fdf7df7e00000000000000067002bbdf7d07fffdf7d0fff30c77e3bc8218778800000000000000000000000000000000000000000000000000000000001000000000000000000000010001de7102677de70000000000000000000820133bef20edaca6fa1fffdf3ffc40000000000000010412797df61663087fef318430cffe738c31ffe0000000000233883fffffee3fff31dffe6308619ff8c208218fe10410c23c000000000000000000000000000000000000000000013c8000000000000000000020800cef388133befb88000000000000000004100015f7987656517dcffff9cfff2000000000100000c20d8430f38b318411ff98c20863ff3086186ff0000000000001041fa865f796630823ff11841043fc610410c7f08208613e376209bbde61fffffff9ff71867ff318410c7fc61041043f08208211e0820840f00000000004000133bc834cefb800000000000000000cef20d37befa0fdefbef0000000000000000019e4186f7df61ff79cffe3ffce21ff88000000000000073cc3b318fef2cc610c7fe6308218ff8c208619fc00000000000e718766318ffc88c2087fc4210410ff08410410fc208208478498832ef7987ff7bfde490c2087f80000410fe00010410fc00820803c2082103fffffb8fffffffeff38c31ff98c20821fc00820821f801041007041040030410807c00000000dde83fff7d87fffffd87fffdf7d080000000000107ffffb0fffffff8ffffffffffffe38efcc000000000009ffff79ffffeffffe31867ff318410c7fc610430c7e000000041fffbef3ffffdffecc410c7fe22082087f842082087e10410421d6ee41ffffee3ffffdffecc41043fc02082086f000082083c00410401c1041000fffffde7fffffffd9882087f800104105e000004103800020803800820018208001ffffffffff38c73ff80820821bc00000820300000100300004003041000208000

/-- PCW membership of rank `r`. -/
def pcwKeep (r : Nat) : Bool := pcwMask.testBit r

theorem pcwKeep_eq_testBit (r : Nat) (_hr : r < 8 * 851) : pcwKeep r = pcwMask.testBit r := rfl

/-- Number of set bits of `m` in `[lo, lo + 2^d)` (balanced recursion, kernel-friendly). -/
def bitCnt (m lo : Nat) : Nat → Nat
  | 0 => if m.testBit lo then 1 else 0
  | d + 1 => bitCnt m lo d + bitCnt m (lo + 2 ^ d) d

theorem bitCnt_eq (m : Nat) : ∀ (d lo : Nat),
    bitCnt m lo d = ∑ i ∈ Finset.range (2 ^ d), if m.testBit (lo + i) then 1 else 0 := by
  intro d
  induction d with
  | zero => intro lo; simp only [bitCnt, pow_zero, Finset.sum_range_one, Nat.add_zero]
  | succ d ih =>
    intro lo
    rw [bitCnt, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl; intro i _; rw [Nat.add_assoc]

theorem pcwMask_lt : pcwMask < 2 ^ BGS_N := by decide +kernel

private theorem bitCnt_pcwMask : bitCnt pcwMask 0 13 = BGS_NK := by decide +kernel

/-- Exactly `BGS_NK = 2300` ranks pass the PCW gate. -/
theorem card_pcwKeep : (Finset.univ.filter fun r : Fin BGS_N => pcwKeep r.val = true).card = BGS_NK := by
  rw [Finset.card_filter]
  have h1 : (∑ r : Fin BGS_N, if pcwKeep r.val = true then 1 else 0) =
      ∑ i ∈ Finset.range BGS_N, if pcwMask.testBit i = true then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if pcwMask.testBit i = true then 1 else 0) BGS_N]
    apply Finset.sum_congr rfl; intro r _
    rw [pcwKeep_eq_testBit r.val (lt_of_lt_of_le r.isLt (by decide))]
  rw [h1, ← bitCnt_pcwMask, bitCnt_eq]
  have hsplit : 2 ^ 13 = BGS_N + (2 ^ 13 - BGS_N) := by decide
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (2 ^ 13 - BGS_N),
      if pcwMask.testBit (0 + (BGS_N + x)) = true then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    rw [Nat.zero_add, Nat.testBit_lt_two_pow (lt_of_lt_of_le pcwMask_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp
  rw [htail, Nat.add_zero]
  simp only [Nat.zero_add]

theorem bgsN_pos : 0 < BGS_N := by decide

/-! ### Variable-capacity BGS-CC suffix DP and lexicographic unranking -/

abbrev BgsDigits := Fin 6 → Fin 10

def bgsSum (v : BgsDigits) : Nat := ∑ j : Fin 6, (v j).val

def bgsValid (v : BgsDigits) : Prop :=
  (∀ j : Fin 6, (v j).val ≤ bgsCap j.val) ∧ bgsSum v = BGS_E

instance : DecidablePred bgsValid := fun v => by
  unfold bgsValid; infer_instance

theorem bgsCap_le_nine (j : Nat) : bgsCap j ≤ 9 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => simp [bgsCap]

/-- Suffix DP: `bgsDp m s` = number of length-`m` suffix vectors `(e_{6-m}, …, e_5)`
    with `0 ≤ e_j ≤ bgsCap j` summing to `s`. -/
def bgsDp : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s => convSpec (bgsCap (5 - m) + 1) (bgsDp m) s

def bgsDpFast : Nat → List Nat
  | 0 => 1 :: List.replicate BGS_E 0
  | m + 1 => convWin (bgsCap (5 - m) + 1) BGS_E (bgsDpFast m)

theorem bgsDpFast_spec : ∀ (m : Nat),
    (bgsDpFast m).length = BGS_E + 1 ∧ ∀ s ≤ BGS_E, (bgsDpFast m).getD s 0 = bgsDp m s := by
  intro m
  induction m with
  | zero =>
    simp only [bgsDpFast, List.length_cons, List.length_replicate, bgsDp]
    refine ⟨trivial, fun s hs => ?_⟩
    cases s with
    | zero => rfl
    | succ s' => simp [List.getD_eq_getElem?_getD, show s' < BGS_E by omega]
  | succ m ih =>
    have h0 : ∀ s > BGS_E, (bgsDpFast m).getD s 0 = 0 := by
      intro s hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ s)]; rfl
    exact convWin_spec (bgsCap (5 - m) + 1) BGS_E (Nat.succ_pos _) _ (bgsDp m) ih.2 h0

theorem bgsDp_eq_fast (m s : Nat) (hs : s ≤ BGS_E) :
    bgsDp m s = (bgsDpFast m).getD s 0 :=
  ((bgsDpFast_spec m).2 s hs).symm

theorem bgsDp_6_E : bgsDp 6 BGS_E = BGS_N := by
  rw [bgsDp_eq_fast 6 BGS_E le_rfl]; rfl

/-- Exact cardinality of suffix vectors of length `m ≤ 6` with capacities `bgsCap (6 - m + i)`. -/
theorem card_bgsSuffix_eq : ∀ (m : Nat), m ≤ 6 → ∀ (s : Nat),
    (Finset.univ.filter (fun v : Fin m → Fin 10 =>
      (∀ i : Fin m, (v i).val ≤ bgsCap (6 - m + i.val)) ∧ ∑ i : Fin m, (v i).val = s)).card =
      bgsDp m s := by
  intro m
  induction m with
  | zero =>
    intro _ s; cases s <;> simp [bgsDp]
  | succ m ih =>
    intro hm s
    simp only [bgsDp, convSpec]
    let firstVal : (Fin (m + 1) → Fin 10) → Nat := fun v => (v 0).val
    have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin (m + 1) → Fin 10 =>
        (∀ i : Fin (m + 1), (v i).val ≤ bgsCap (6 - (m + 1) + i.val)) ∧ ∑ i, (v i).val = s),
        firstVal v ∈ Finset.range (bgsCap (5 - m) + 1) := by
      intro v hv
      have h0 := (Finset.mem_filter.mp hv).2.1 0
      simp only [Fin.val_zero, Nat.add_zero, show 6 - (m + 1) = 5 - m by omega] at h0
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le h0)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d ≤ bgsCap (5 - m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hd6 : d < 10 := lt_of_le_of_lt (le_trans hdw (bgsCap_le_nine _)) (by decide)
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte, ← ih (by omega) (s - d)]
      apply Finset.card_bij (fun (v : Fin (m + 1) → Fin 10) _ => fun i : Fin m => v i.succ)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Fin.sum_univ_succ] at hv
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hv.1.1 i.succ
          rwa [show 6 - (m + 1) + i.succ.val = 6 - m + i.val by simp; omega] at hi
        · have h1 : (v 0).val + ∑ i : Fin m, (v i.succ).val = s := hv.1.2
          have h2 : (v 0).val = d := hv.2
          omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hv1.2.trans hv2.2.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨Fin.cons ⟨d, hd6⟩ u, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
            Fin.cons_zero, Fin.cons_succ, firstVal]
          refine ⟨⟨fun i => Fin.cases ?_ (fun j => ?_) i, by omega⟩, trivial⟩
          · simp [show 6 - (m + 1) = 5 - m by omega, hdw]
          · have hj := hu.1 j
            rwa [show 6 - (m + 1) + j.succ.val = 6 - m + j.val by simp; omega]
        · funext j; simp
    · simp only [hds, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hfirst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Fin.sum_univ_succ] at hv
      change (v 0).val = d at hfirst
      omega

theorem card_bgsValid : (Finset.univ.filter bgsValid).card = BGS_N := by
  have h := card_bgsSuffix_eq 6 le_rfl BGS_E
  simp only [Nat.sub_self, Nat.zero_add] at h
  rw [← bgsDp_6_E, ← h]
  rfl

def bgsUnrankStep (m_rem rem r d : Nat) : Nat → Nat × Nat
  | 0 => (d, r)
  | fuel + 1 =>
    let c := if d ≤ rem then bgsDp m_rem (rem - d) else 0
    if r < c then (d, r)
    else bgsUnrankStep m_rem rem (r - c) (d + 1) fuel

private theorem bgsUnrankStep_spec (m rem cap : Nat) :
    ∀ (fuel d r : Nat), d + fuel = cap + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp m (rem - (d + k)) else 0) →
      let p := bgsUnrankStep m rem r d fuel
      d ≤ p.1 ∧ p.1 ≤ cap ∧ p.1 ≤ rem ∧ p.2 < bgsDp m (rem - p.1) ∧
        r = p.2 + ∑ k ∈ Finset.range (p.1 - d), bgsDp m (rem - (d + k)) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold bgsUnrankStep
    by_cases hlt : r < (if d ≤ rem then bgsDp m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt, by simp⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then bgsDp m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
          apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (r - c) (by omega) hrc
      refine ⟨by omega, h2, h3, h4, ?_⟩
      have hdrem : d ≤ rem := by omega
      have hc : c = bgsDp m (rem - d) := by simp [c, hdrem]
      have hsub : (bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - d =
          ((bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ k ∈ Finset.range ((bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)),
          bgsDp m (rem - (d + (k + 1)))) =
          ∑ k ∈ Finset.range ((bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)),
            bgsDp m (rem - (d + 1 + k)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hshift]; omega

def bgsUnrankRec : (m : Nat) → (rem r : Nat) → Fin m → Nat
  | 0, _, _, i => Fin.elim0 i
  | 1, rem, _, _ => rem
  | m + 2, rem, r, i =>
    let cap := bgsCap (5 - (m + 1))
    let (d, r') := bgsUnrankStep (m + 1) rem r 0 (cap + 1)
    if h : i.val = 0 then d
    else bgsUnrankRec (m + 1) (rem - d) r' ⟨i.val - 1, by omega⟩

def bgsRankRec : (m : Nat) → (rem : Nat) → (Fin m → Nat) → Nat
  | 0, _, _ => 0
  | 1, _, _ => 0
  | m + 2, rem, v =>
    let d := v 0
    (∑ k ∈ Finset.range d, bgsDp (m + 1) (rem - k)) +
      bgsRankRec (m + 1) (rem - d) (fun j => v j.succ)

private theorem bgsUnrankRec_spec : ∀ (m : Nat), m ≤ 6 → ∀ (rem r : Nat),
    r < bgsDp m rem →
    (∀ i : Fin m, bgsUnrankRec m rem r i ≤ bgsCap (6 - m + i.val)) ∧
    (∑ i : Fin m, bgsUnrankRec m rem r i) = rem ∧
    bgsRankRec m rem (bgsUnrankRec m rem r) = r := by
  intro m
  induction m with
  | zero =>
    intro _ rem r hr
    cases rem with
    | zero => simp [bgsDp] at hr; exact ⟨fun i => Fin.elim0 i, by simp, by simp [bgsRankRec, hr]⟩
    | succ rem => simp [bgsDp] at hr
  | succ m ih =>
    cases m with
    | zero =>
      intro _ rem r hr
      have hdp : bgsDp 1 rem = if rem ≤ bgsCap 5 then 1 else 0 := by
        simp only [bgsDp, convSpec, Nat.sub_zero]
        by_cases h : rem ≤ bgsCap 5
        · rw [Finset.sum_eq_single rem]
          · simp [h]
          · intro b hb hne; by_cases hle : b ≤ rem
            · simp [hle, show rem - b ≠ 0 by omega]
            · simp [hle]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        · simp only [h, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hbw : b ≤ bgsCap 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          simp [show b ≤ rem by omega, show rem - b ≠ 0 by omega]
      rw [hdp] at hr
      have hle : rem ≤ bgsCap 5 := by by_contra hc; simp [hc] at hr
      simp only [hle, ↓reduceIte] at hr
      have hr0 : r = 0 := by omega
      exact ⟨fun i => by simp [bgsUnrankRec, Fin.eq_zero i, hle], by simp [bgsUnrankRec], by simp [bgsRankRec, hr0]⟩
    | succ m' =>
      intro hm rem r hr
      have hst := bgsUnrankStep_spec (m' + 1) rem (bgsCap (5 - (m' + 1))) (bgsCap (5 - (m' + 1)) + 1) 0 r
        (by omega) (by simpa [bgsDp, convSpec] using hr)
      set p := bgsUnrankStep (m' + 1) rem r 0 (bgsCap (5 - (m' + 1)) + 1)
      obtain ⟨_, hp1c, hp1rem, hp2, hreq⟩ := hst
      obtain ⟨ih_le, ih_sum, ih_rank⟩ := ih (by omega) (rem - p.1) p.2 hp2
      have h0 : bgsUnrankRec (m' + 2) rem r 0 = p.1 := by simp [bgsUnrankRec, p]
      have hsucc : ∀ j : Fin (m' + 1), bgsUnrankRec (m' + 2) rem r j.succ =
          bgsUnrankRec (m' + 1) (rem - p.1) p.2 j := by
        intro j; simp [bgsUnrankRec, p]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [h0, show 6 - (m' + 2) + (0 : Fin (m' + 2)).val = 5 - (m' + 1) by simp]
          exact hp1c
        · rw [hsucc j, show 6 - (m' + 2) + j.succ.val = 6 - (m' + 1) + j.val by simp; omega]
          exact ih_le j
      · rw [Fin.sum_univ_succ, h0]
        simp_rw [hsucc]
        rw [ih_sum]; omega
      · simp only [bgsRankRec, h0]
        simp_rw [hsucc]
        rw [ih_rank]
        simp only [Nat.sub_zero, Nat.zero_add] at hreq
        omega

/-- Lexicographic unranking `Fin 6804 → BgsDigits`. -/
def bgsUnrank (r : Fin BGS_N) : BgsDigits :=
  fun j =>
    ⟨bgsUnrankRec 6 BGS_E r.val j,
     lt_of_le_of_lt
       (le_trans ((bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).1 j)
         (by simpa using bgsCap_le_nine j.val))
       (by decide)⟩

theorem bgsUnrank_cap (r : Fin BGS_N) (j : Fin 6) : (bgsUnrank r j).val ≤ bgsCap j.val := by
  simpa [bgsUnrank] using
    (bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).1 j

theorem bgsUnrank_sum (r : Fin BGS_N) : (∑ j : Fin 6, (bgsUnrank r j).val) = BGS_E :=
  (bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).2.1

theorem bgsUnrank_bgsSum (r : Fin BGS_N) : bgsSum (bgsUnrank r) = BGS_E :=
  bgsUnrank_sum r

theorem bgsUnrank_valid (r : Fin BGS_N) : bgsValid (bgsUnrank r) :=
  ⟨bgsUnrank_cap r, bgsUnrank_sum r⟩

theorem bgsUnrank_inj : Function.Injective bgsUnrank := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (bgsUnrankRec_spec 6 le_rfl BGS_E r1.val (by rw [bgsDp_6_E]; exact r1.isLt)).2.2
  have h2 := (bgsUnrankRec_spec 6 le_rfl BGS_E r2.val (by rw [bgsDp_6_E]; exact r2.isLt)).2.2
  have hfun : bgsUnrankRec 6 BGS_E r1.val = bgsUnrankRec 6 BGS_E r2.val := by
    funext j; exact congrArg Fin.val (congrFun h j)
  rw [← h1, ← h2, hfun]

/-- Bijection between `Fin 6804` and valid BGS-CC codewords `{v : BgsDigits // bgsValid v}`. -/
noncomputable def bgsUnrankEquiv : Fin BGS_N ≃ {v : BgsDigits // bgsValid v} :=
  Equiv.ofBijective
    (fun r => ⟨bgsUnrank r, bgsUnrank_valid r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bgsUnrank_inj (congrArg Subtype.val h),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_bgsValid]⟩)

private theorem bgsUnrank_val_fun (r : Fin BGS_N) :
    (fun j : Fin 6 => (bgsUnrank r j).val) = bgsUnrankRec 6 BGS_E r.val := by
  funext j; rfl

theorem bgsRankRec_bgsUnrank (r : Fin BGS_N) :
    bgsRankRec 6 BGS_E (fun j => (bgsUnrank r j).val) = r.val := by
  rw [bgsUnrank_val_fun]
  exact (bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).2.2

theorem bgsUnrank_of_rank (u : BgsDigits) (hu : bgsValid u) (r : Fin BGS_N)
    (h : bgsRankRec 6 BGS_E (fun j => (u j).val) = r.val) : bgsUnrank r = u := by
  obtain ⟨r', hr'⟩ : ∃ r', bgsUnrank r' = u :=
    ⟨bgsUnrankEquiv.symm ⟨u, hu⟩, congrArg Subtype.val (bgsUnrankEquiv.apply_symm_apply ⟨u, hu⟩)⟩
  have h1 := bgsRankRec_bgsUnrank r'
  rw [hr', h] at h1
  have : r' = r := Fin.ext h1.symm
  rw [← this, hr']

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
