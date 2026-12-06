import ShrincsGolfCandidate.Bgs4.Ext2899.OccLayer2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTLocal2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert1_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert2_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert3_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTCert4_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTXC1_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTXC2_2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTXC3_2899

/-!
# EXT-16 · `GTChain2899`: the guard-top excess through the `9L5-2883` butterfly DP (`m_cut = 16`)

* `numGT_val`, `hX_cert`, `X8_le` : base GT excess for `1 ≤ A.card ≤ 10` from the `GTCert1..4_2899` kernel certs
  and `v0X` (`GTXC1_2899`).
* `gtOnly_card_sum_le`, `gtOnly_le_v0X17` : extends the base GT bound to `11 ≤ A.card ≤ 15` using the exact
  `gtRoute` count `A.card * (32 * 377 * 301) / LRN^2` (over `BgsLocal.KD`), and `1` for `A.card ≥ 16`.
* `layP`, `excRec` : layer-indexed excess predicate (`layP 0 = gtOnly`, `layP (k+1) = baseCov`) and butterfly recursion.
* `dfsL4`, `tot4Lit`, `wfExtTab`, `wfExtLit` : kernel-verified local inclusion-exclusion bounds for the `11` extra
  `(j, v)` cells `(11..12, 1..4)` and `(8..10, 4)`, combined with `BgsLocal.fUb160`.
* `soundXVec`, `excRec_le_soundXVec`, `soundXVal_le_XCv` : 8 butterfly layers (`bflyOneStep_le_step17_with`,
  `D_out = 128`) and kernel comparison `soundXVal q ≤ XCv q` for `1 ≤ q ≤ 100`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899

/-! ### 1. Kernel chunk bridge (`GTCert1..4_2899` -> `numGT`) -/

def numLit : List Int :=
  [119, 356634267, 67208072258945, 7846773729614640843, 762967591101179319778361,
   67717518304206608224133052027, 5695811028429068393418374860897625,
   462500421591992608689532976784812126283, 36636477199668851946827805492594651762059801,
   2849587380360804002160292614635481948370829493147]

private def maskU (m : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter fun j => (m.val / 2 ^ j.val) % 2 = 1

private def uMask (U : Finset (Fin 4)) : Fin 16 :=
  ⟨∑ j ∈ U, 2 ^ j.val, by
    have hle : ∑ j ∈ U, 2 ^ j.val ≤ ∑ j : Fin 4, 2 ^ j.val :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ U)
    have h15 : (∑ j : Fin 4, 2 ^ j.val) = 15 := by decide
    omega⟩

private def fin16EquivFinset4 : Fin 16 ≃ Finset (Fin 4) where
  toFun := maskU
  invFun := uMask
  left_inv := by decide
  right_inv := by decide

private theorem sgnL_eq : ∀ m : Fin 16, sgnL.getD m.val 1 = (-1 : Int) ^ (maskU m).card := by decide

private theorem notMemL_eq : ∀ (m : Fin 16) (b : Fin 5),
    (notMemL.getD m.val []).getD b.val false =
      decide (⟨b.val, by omega⟩ ∉ Finset.map e4emb (maskU m)) := by decide

private theorem mod_pow_mask : ∀ (m : Fin 16) (b : Fin 5),
    maskU ⟨m.val % 2 ^ b.val, Nat.mod_lt _ (by positivity) |>.trans_le (by
        have h2 : 2 ^ b.val ≤ 16 := by revert b; decide
        exact h2)⟩ =
      (maskU m).filter (fun j => j.val < b.val) := by decide

private theorem dblN_getD (P : Nat) (l : List Nat) (m : Nat) (hm : m < 2 * l.length) :
    (dblN P l).getD m 0 =
      if m < l.length then l.getD m 0 else (l.getD (m - l.length) 0) &&& P := by
  unfold dblN
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hlt : m < l.length
  · rw [if_pos hlt, List.getElem?_eq_getElem hlt]
    simp [List.getD_eq_getElem?_getD, hlt]
  · rw [if_neg hlt, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, hlt, show m - l.length < l.length by omega]

private theorem dblN_step (k : Nat) (hk : k < 4) (d : Nat → Nat) (l : List Nat) (hl : l.length = 2 ^ k)
    (P : Nat) (hP : P = bitsOf keptList (fun r => decide (digNat r k < d k)))
    (hL : ∀ i < 2 ^ k, l.getD i 0 =
      bitsOf keptList (fun r => decide (∀ j : Fin 4, j.val < k → (i / 2 ^ j.val) % 2 = 1 → digNat r j.val < d j.val))) :
    ∀ i < 2 ^ (k + 1), (dblN P l).getD i 0 =
      bitsOf keptList (fun r => decide (∀ j : Fin 4, j.val < k + 1 → (i / 2 ^ j.val) % 2 = 1 → digNat r j.val < d j.val)) := by
  intro i hi
  have hi2 : i < 2 * l.length := by rw [hl, Nat.mul_comm, ← Nat.pow_succ]; exact hi
  rw [dblN_getD P l i hi2, hl]
  by_cases hlt : i < 2 ^ k
  · rw [if_pos hlt, hL i hlt]
    congr 1; funext r; simp only [decide_eq_decide]
    have hzk : (i / 2 ^ k) % 2 = 0 := by rw [Nat.div_eq_of_lt hlt]
    exact ⟨fun h j hj1 hbit => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj | hjeq
      · exact h j hj hbit
      · exfalso; rw [hjeq, hzk] at hbit; omega,
      fun h j hj => h j (by omega)⟩
  · rw [if_neg hlt, hL (i - 2 ^ k) (by rw [Nat.pow_succ, Nat.mul_comm] at hi; omega), hP, bitsOf_land]
    congr 1; funext r
    have hbitk : (i / 2 ^ k) % 2 = 1 := by
      rw [Nat.pow_succ, Nat.mul_comm] at hi
      have hdiv1 : i / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv1]
    have hsub : ∀ j < k, ((i - 2 ^ k) / 2 ^ j) % 2 = (i / 2 ^ j) % 2 := by
      intro j hj
      have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
      have hdiv : i - 2 ^ k + 2 ^ k = i := Nat.sub_add_cancel (by omega)
      have h1 : i / 2 ^ j = (i - 2 ^ k) / 2 ^ j + 2 ^ (k - j) := by
        calc i / 2 ^ j = ((i - 2 ^ k) + 2 ^ k) / 2 ^ j := by rw [hdiv]
          _ = ((i - 2 ^ k) + 2 ^ j * 2 ^ (k - j)) / 2 ^ j := by rw [← hpow]
          _ = (i - 2 ^ k) / 2 ^ j + 2 ^ (k - j) := Nat.add_mul_div_left _ _ (pow_pos (by decide) j)
      rw [h1]
      obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      rw [ht, Nat.add_mul_mod_self_left]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj | hjeq
      · exact h1 j hj (by rw [hsub j hj]; exact hb)
      · exact hjeq ▸ h2
    · intro h
      refine ⟨fun j hj hb => h j (by omega) (by rw [← hsub j hj]; exact hb), h ⟨k, hk⟩ (by simp) hbitk⟩

private theorem M4L_getD (d : Nat → Nat) (hd : ∀ j < 4, d j ≤ 10) (m : Fin 16) :
    (M4L d).getD m.val 0 =
      bitsOf keptList (fun r => decide (∀ j ∈ maskU m, digNat r j.val < d j.val)) := by
  have hP : ∀ j, j < 4 → Pk j (d j) = bitsOf keptList (fun r => decide (digNat r j < d j)) := by
    intro j hj; unfold Pk; rw [min_eq_left (hd j hj)]; exact BTab.P_eq tbLit_valid (by omega) (hd j hj)
  have h0 : ∀ i < 2 ^ 0, ([tbLit.ones] : List Nat).getD i 0 =
      bitsOf keptList (fun r => decide (∀ j : Fin 4, j.val < 0 → (i / 2 ^ j.val) % 2 = 1 → digNat r j.val < d j.val)) := by
    intro i hi; obtain rfl : i = 0 := by omega
    simp [tbLit_valid.1]
  have h1 := dblN_step 0 (by decide) d [tbLit.ones] rfl (Pk 0 (d 0)) (hP 0 (by decide)) h0
  have h2 := dblN_step 1 (by decide) d _ (by simp [dblN]) (Pk 1 (d 1)) (hP 1 (by decide)) h1
  have h3 := dblN_step 2 (by decide) d _ (by simp [dblN]) (Pk 2 (d 2)) (hP 2 (by decide)) h2
  have h4 := dblN_step 3 (by decide) d _ (by simp [dblN]) (Pk 3 (d 3)) (hP 3 (by decide)) h3
  have hm := h4 m.val m.isLt
  unfold M4L; rw [hm]
  congr 1; funext r; simp only [decide_eq_decide, maskU, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h j hb => h j j.isLt hb, fun h j _ hb => h j hb⟩

private theorem foldl_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc m => acc + f m) 0 = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

private theorem foldl_range_nat (n : Nat) (f : Nat → Nat) :
    (List.range n).foldl (fun acc m => acc + f m) 0 = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

private theorem foldl_congr_range {α : Type} (n : Nat) (f g : α → Nat → α)
    (h : ∀ acc m, m < n → f acc m = g acc m) (init : α) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  have hc : ∀ l : List Nat, (∀ m ∈ l, m < n) → l.foldl f init = l.foldl g init := by
    intro l
    induction l generalizing init with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.foldl_cons]
      rw [h init x (hx x (List.mem_cons_self ..))]
      exact ih (g init x) fun y hy => hx y (List.mem_cons_of_mem x hy)
  exact hc (List.range n) (fun m hm => List.mem_range.mp hm)

private theorem pop_kept (p : Nat → Bool) : pop (bitsOf keptList p) = keptList.countP p :=
  pop_bitsOf keptList p (by rw [keptList_length]; decide)

private theorem KD_d_le : ∀ x ∈ BgsLocal.KD, ∀ j < 6, dKD x j ≤ 10 := by
  have h : BgsLocal.KD.all (fun x => (List.range 6).all fun j => decide (dKD x j ≤ 10)) = true := by
    decide +kernel
  intro x hx j hj
  rw [List.all_eq_true] at h
  have := h x hx
  rw [List.all_eq_true] at this
  exact of_decide_eq_true (this j (List.mem_range.mpr hj))

theorem tkKm_eq_tkD (n : Nat) (x : Nat) (hx : x ∈ BgsLocal.KD) :
    tkKm n (dKD x) = tkD n (dKDLocal x) := by
  have hd : ∀ j < 4, dKD x j ≤ 10 := fun j hj => KD_d_le x hx j (by omega)
  have hd5 : dKD x 5 = dKDLocal x 5 := by simp [dKDLocal, dKD, digP, Nat.shiftRight_eq_div_pow]
  unfold tkKm tkD
  rw [hd5]
  by_cases h5 : dKDLocal x 5 = 0
  · rw [if_neg (by simp [h5]), if_pos h5]
    let ms := M4L (dKD x)
    let gM : Nat → Int := fun m =>
      let sg := sgnL.getD m 1
      let f7 := pop (ms.getD m 0 &&& Qk45)
      if f7 = 0 then 0
      else
        let nm := notMemL.getD m []
        let dU := List.foldl (fun dacc b => if nm.getD b false = true then
            dacc + 2 ^ (4 - b) * pop (ms.getD (m % 2 ^ b) 0) else dacc) 0 (List.range 5)
        sg * ↑f7 * ↑dU ^ (n - 1)
    have hfold16 :
        (List.range 16).foldl (fun acc m =>
          let sg := sgnL.getD m 1
          let f7 := pop (ms.getD m 0 &&& Qk45)
          if f7 = 0 then acc
          else
            let nm := notMemL.getD m []
            let dU := List.foldl (fun dacc b => if nm.getD b false = true then
                dacc + 2 ^ (4 - b) * pop (ms.getD (m % 2 ^ b) 0) else dacc) 0 (List.range 5)
            acc + sg * ↑f7 * ↑dU ^ (n - 1)) 0 =
        (List.range 16).foldl (fun acc m => acc + gM m) 0 := by
      refine foldl_congr_range 16 _ _ (fun acc m _ => ?_) 0
      dsimp only [gM]
      split_ifs <;> ring
    change (List.range 16).foldl (fun acc m =>
        let sg := sgnL.getD m 1
        let f7 := pop (ms.getD m 0 &&& Qk45)
        if f7 = 0 then acc
        else
          let nm := notMemL.getD m []
          let dU := List.foldl (fun dacc b => if nm.getD b false = true then
              dacc + 2 ^ (4 - b) * pop (ms.getD (m % 2 ^ b) 0) else dacc) 0 (List.range 5)
          acc + sg * ↑f7 * ↑dU ^ (n - 1)) 0 = _
    rw [hfold16, foldl_range_int, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv fin16EquivFinset4 _ _ fun m => ?_
    dsimp only [fin16EquivFinset4, Equiv.coe_fn_mk, gM]
    have hQk45 : Qk45 = bitsOf keptList (fun r => decide (digNat r 4 = 5)) := by
      unfold Qk45; exact BTab.Q_eq tbLit_valid (by decide) (by decide)
    have hdk : ∀ j : Fin 4, dKD x j.val = dKDLocal x j.val := fun j => by
      simp only [dKD, dKDLocal, digP, show j.val < 6 by omega, ↓reduceIte,
        Nat.shiftRight_eq_div_pow, show (16 : Nat) = 2 ^ 4 from rfl, ← pow_mul]
    have hf7 : pop (ms.getD m.val 0 &&& Qk45) = cntF7 (dKDLocal x) (maskU m) := by
      change pop ((M4L (dKD x)).getD m.val 0 &&& Qk45) = _
      rw [M4L_getD (dKD x) hd m, hQk45, bitsOf_land, pop_kept]
      unfold cntF7
      refine congrArg (fun p => List.countP p keptList) (funext fun r => ?_)
      rw [Bool.and_comm]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine and_congr Iff.rfl ?_
      constructor
      · intro h j hj; simpa [hdk j] using h j hj
      · intro h j hj; simpa [hdk j] using h j hj
    have hdU : List.foldl (fun dacc b => if (notMemL.getD m.val []).getD b false = true then
          dacc + 2 ^ (4 - b) * pop (ms.getD (m.val % 2 ^ b) 0) else dacc) 0 (List.range 5) =
        cntD (dKDLocal x) (Finset.map e4emb (maskU m)) := by
      let gB : Nat → Nat := fun b =>
        if (notMemL.getD m.val []).getD b false = true then
          2 ^ (4 - b) * pop (ms.getD (m.val % 2 ^ b) 0)
        else 0
      have hfoldB : List.foldl (fun dacc b => if (notMemL.getD m.val []).getD b false = true then
            dacc + 2 ^ (4 - b) * pop (ms.getD (m.val % 2 ^ b) 0) else dacc) 0 (List.range 5) =
          (List.range 5).foldl (fun acc b => acc + gB b) 0 := by
        refine foldl_congr_range 5 _ _ (fun acc b _ => ?_) 0
        dsimp only [gB]; split_ifs <;> ring
      rw [hfoldB, foldl_range_nat, ← Fin.sum_univ_eq_sum_range]
      unfold cntD
      apply Finset.sum_congr rfl; intro b _
      dsimp only [gB]
      rw [notMemL_eq m b]
      have hb2 : ∀ k : Fin 5, 2 ^ k.val ≤ 16 := by decide
      have hmmod := mod_pow_mask m b
      let m' : Fin 16 := ⟨m.val % 2 ^ b.val, (Nat.mod_lt _ (by positivity)).trans_le (hb2 b)⟩
      have hpop : pop (ms.getD m'.val 0) =
          cntA (dKDLocal x) ((Finset.map e4emb (maskU m)).filter fun i => i.val < b.val) := by
        change pop ((M4L (dKD x)).getD m'.val 0) = _
        rw [M4L_getD (dKD x) hd m', hmmod, pop_kept]
        unfold cntA
        refine congrArg (fun p => List.countP p keptList) (funext fun r => ?_)
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_map]
        have he4v : ∀ k : Fin 4, (e4emb k).val = k.val := fun _ => rfl
        constructor
        · rintro h i ⟨⟨j, hj, hij⟩, hib⟩
          subst hij
          have hj4 : j.val < b.val := he4v j ▸ hib
          have := h j ⟨hj, hj4⟩
          rw [he4v j, ← hdk j]; exact this
        · rintro h j ⟨hj, hjb⟩
          have := h (e4emb j) ⟨⟨j, hj, rfl⟩, (he4v j).symm ▸ hjb⟩
          rw [he4v j] at this
          rw [hdk j]; exact this
      change (if decide (⟨b.val, by omega⟩ ∉ Finset.map e4emb (maskU m)) = true then
          2 ^ (4 - b.val) * pop (ms.getD m'.val 0) else 0) =
        if ⟨b.val, by omega⟩ ∈ Finset.map e4emb (maskU m) then 0 else
          2 ^ (4 - b.val) * cntA (dKDLocal x) ((Finset.map e4emb (maskU m)).filter fun i => i.val < b.val)
      rw [hpop]
      by_cases hmem : (⟨b.val, by omega⟩ : Fin 6) ∈ Finset.map e4emb (maskU m)
      · simp [hmem]
      · simp [hmem]
    rw [sgnL_eq m, hf7, hdU]
    split_ifs with hz
    · rw [hz, Nat.cast_zero, zero_mul, mul_zero]
    · ring
  · rw [if_pos h5, if_neg h5]

private theorem flatMap_chunks (xs : List Nat) : ∀ n, xs.length = n * 115 →
    ((List.range n).map fun c => List.take 115 (List.drop (115 * c) xs)).flatten = xs
  | 0, h => by cases xs <;> simp_all
  | n + 1, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons]
    have hdrop0 : List.drop (115 * 0) xs = xs := by simp
    rw [hdrop0]
    have ih := flatMap_chunks (List.drop 115 xs) n (by simp [h]; omega)
    have hshift : List.map (fun c => List.take 115 (List.drop (115 * c) (List.drop 115 xs))) (List.range n) =
        List.map (fun c => List.take 115 (List.drop (115 * c) xs)) (List.map Nat.succ (List.range n)) := by
      rw [List.map_map]
      apply List.map_congr_left; intro c _
      rw [Function.comp_apply, List.drop_drop, Nat.mul_succ, Nat.add_comm 115]
    rw [← hshift, ih, List.take_append_drop]

private theorem KD_flatten : BgsLocal.KD = ((List.range 20).map kdChunk).flatten :=
  (flatMap_chunks BgsLocal.KD 20 (by rw [KD_length])).symm

private theorem numGT_eq_numKm (n : Nat) : numGT n = numKm n BgsLocal.KD := by
  rw [numGT_eq_KD]
  unfold numKm
  refine congrArg List.sum ?_
  apply List.map_congr_left; intro x hx
  exact (tkKm_eq_tkD n x hx).symm

private theorem list_sum_flatten_map {α : Type} (ls : List (List α)) (f : α → Int) :
    (ls.flatten.map f).sum = (ls.map fun xs => (xs.map f).sum).sum := by
  induction ls with
  | nil => simp
  | cons xs ls ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem numKm_getD_numVec (n : Nat) (h1 : 1 ≤ n) (h10 : n ≤ 10) (xs : List Nat) :
    numKm n xs = (numVec xs).getD (n - 1) 0 := by
  unfold numVec
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, show n - 1 + 1 = n by omega]

theorem numGT_val (n : Nat) (h1 : 1 ≤ n) (h10 : n ≤ 10) : numGT n = numLit.getD (n - 1) 0 := by
  rw [numGT_eq_numKm]
  have hchunks : numKm n BgsLocal.KD =
      (numVec (kdChunk 0)).getD (n - 1) 0 + (numVec (kdChunk 1)).getD (n - 1) 0 +
      (numVec (kdChunk 2)).getD (n - 1) 0 + (numVec (kdChunk 3)).getD (n - 1) 0 +
      (numVec (kdChunk 4)).getD (n - 1) 0 + (numVec (kdChunk 5)).getD (n - 1) 0 +
      (numVec (kdChunk 6)).getD (n - 1) 0 + (numVec (kdChunk 7)).getD (n - 1) 0 +
      (numVec (kdChunk 8)).getD (n - 1) 0 + (numVec (kdChunk 9)).getD (n - 1) 0 +
      (numVec (kdChunk 10)).getD (n - 1) 0 + (numVec (kdChunk 11)).getD (n - 1) 0 +
      (numVec (kdChunk 12)).getD (n - 1) 0 + (numVec (kdChunk 13)).getD (n - 1) 0 +
      (numVec (kdChunk 14)).getD (n - 1) 0 + (numVec (kdChunk 15)).getD (n - 1) 0 +
      (numVec (kdChunk 16)).getD (n - 1) 0 + (numVec (kdChunk 17)).getD (n - 1) 0 +
      (numVec (kdChunk 18)).getD (n - 1) 0 + (numVec (kdChunk 19)).getD (n - 1) 0 := by
    unfold numKm
    conv_lhs => rw [KD_flatten]
    rw [list_sum_flatten_map, List.map_map]
    simp only [Function.comp_apply, List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    simp only [show ∀ xs, (List.map (fun x => tkKm n (dKD x)) xs).sum = numKm n xs from fun _ => rfl,
      numKm_getD_numVec n h1 h10]
    ring
  rw [hchunks, numVec_chunk0, numVec_chunk1, numVec_chunk2, numVec_chunk3, numVec_chunk4,
      numVec_chunk5, numVec_chunk6, numVec_chunk7, numVec_chunk8, numVec_chunk9,
      numVec_chunk10, numVec_chunk11, numVec_chunk12, numVec_chunk13, numVec_chunk14,
      numVec_chunk15, numVec_chunk16, numVec_chunk17, numVec_chunk18, numVec_chunk19]
  interval_cases n <;> rfl

/-! ### 2. Base GT excess (`v0X17` for `A.card = 1..10`, `11..15`, and `16+`) -/

private def vec12Get (v : ConvOcc.Vec12) : Nat → Nat
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5
  | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | _ => v.v11

theorem hX_cert (n : Nat) (h1 : 1 ≤ n) (h10 : n ≤ 10) :
    32 * n * (numLit.getD (n - 1) 0).toNat * SCALE160 ≤ vec12Get v0X n * LRN ^ (n + 1) := by
  have h : ((List.range' 1 10).all fun m =>
      decide (32 * m * (numLit.getD (m - 1) 0).toNat * SCALE160 ≤ vec12Get v0X m * LRN ^ (m + 1))) = true := by
    decide +kernel
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩))

theorem card_dg_eq_KD (i : Fin 6) (c : Nat) :
    (∑ k : Fin ShrincsGolfCandidate.Bgs4.BGS_NK, if dg k i = c then 1 else 0) =
      (BgsLocal.KD.map fun x => if BgsLocal.digP x i.val = c then 1 else 0).sum := by
  have h1 : (∑ k : Fin ShrincsGolfCandidate.Bgs4.BGS_NK, if dg k i = c then 1 else 0) =
      ∑ r ∈ BgsLocal.keptRanks, if BgsLocal.digNat ↑r i.val = c then 1 else 0 := by
    rw [← Finset.sum_coe_sort BgsLocal.keptRanks]
    exact Fintype.sum_equiv ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.keptEquiv9 _ _ fun k => by
      have hdg : dg k i = BgsLocal.digNat ↑(ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.kr9 k) i.val := by
        unfold dg; exact (BgsLocal.digNat_fin (ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.kr9 k) i).symm
      rw [hdg, ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.keptEquiv9_apply]
  have h2 := sum_keptRanks (fun r => if BgsLocal.digNat r i.val = c then 1 else 0)
  have h3 : (BgsLocal.keptList.map fun r => if BgsLocal.digNat r i.val = c then 1 else 0).sum =
      (BgsLocal.KD.map fun x => if BgsLocal.digP x i.val = c then 1 else 0).sum := by
    refine congrArg List.sum ?_
    rw [← BgsLocal.KD_rank, List.map_map]
    apply List.map_congr_left; intro x hx
    dsimp only [Function.comp_apply]
    rw [BgsLocal.digNat_KD x hx i.val i.isLt]
  exact h1.trans (h2.trans h3)

private theorem kd50_val : (BgsLocal.KD.map fun x => if BgsLocal.digP x 5 = 0 then 1 else 0).sum = 377 := by
  decide +kernel

private theorem kd45_val : (BgsLocal.KD.map fun x => if BgsLocal.digP x 4 = 5 then 1 else 0).sum = 301 := by
  decide +kernel

private theorem sum_dg50_eq :
    (∑ k : Fin ShrincsGolfCandidate.Bgs4.BGS_NK, if dg k ⟨5, by decide⟩ = 0 then 1 else 0) = 377 :=
  (card_dg_eq_KD ⟨5, by decide⟩ 0).trans kd50_val

private theorem sum_dg45_eq :
    (∑ k : Fin ShrincsGolfCandidate.Bgs4.BGS_NK, if dg k ⟨4, by decide⟩ = 5 then 1 else 0) = 301 :=
  (card_dg_eq_KD ⟨4, by decide⟩ 5).trans kd45_val

def gtRouteUb (n : Nat) : Nat :=
  ConvOcc.divCeil (n * (32 * 377 * 301) * SCALE160) (LRN ^ 2)

def v0X17 : V17 :=
  ⟨0, v0X.v1, v0X.v2, v0X.v3, v0X.v4, v0X.v5, v0X.v6, v0X.v7, v0X.v8, v0X.v9, v0X.v10,
   gtRouteUb 11, gtRouteUb 12, gtRouteUb 13, gtRouteUb 14, gtRouteUb 15, SCALE160⟩

theorem v0X17_c0 : v0X17.c0 = 0 := rfl

theorem v0X17_isMono : v0X17.isMono = true := by decide +kernel

private theorem v0X17_get_le10 (n : Nat) (h1 : 1 ≤ n) (h10 : n ≤ 10) :
    v0X17.get n = vec12Get v0X n := by
  interval_cases n <;> rfl

private theorem v0X17_get_11_15 (n : Nat) (h11 : 11 ≤ n) (h15 : n ≤ 15) :
    v0X17.get n = gtRouteUb n := by
  interval_cases n <;> rfl

private theorem v0X17_get_16 : v0X17.get 16 = SCALE160 := rfl

theorem ev_indicator_count {q : Nat} (R : LeafRank → (Fin q → LeafRank) → Prop) [∀ t p, Decidable (R t p)] :
    expectedValue sampleLeafRank (fun tgt =>
      expectedValue (sampleVec sampleLeafRank q) (fun pri => if R tgt pri then (1 : ENNReal) else 0)) =
      ((∑ tgt : LeafRank, (Finset.univ.filter fun pri => R tgt pri).card : Nat) : ENNReal) /
        ((LRN ^ (q + 1) : Nat) : ENNReal) := by
  have hinv : ((32 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹ = (LRN : ENNReal)⁻¹ := by
    unfold LRN; push_cast; rfl
  simp only [expectedValue_def, tsum_fintype, probOutput_sampleLeafRank, probOutput_sampleVec,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hinv, mul_ite, mul_one, mul_zero]
  rw [← Finset.mul_sum]
  have hinner : ∀ tgt : LeafRank,
      (∑ pri : Fin q → LeafRank,
        if R tgt pri then ((LRN : ENNReal)⁻¹) ^ q else 0) =
      ((LRN : ENNReal)⁻¹) ^ q * ((Finset.univ.filter fun pri => R tgt pri).card : ENNReal) := by
    intro tgt
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun tgt _ => hinner tgt), ← Finset.mul_sum, ← mul_assoc]
  have hpow : (LRN : ENNReal)⁻¹ * ((LRN : ENNReal)⁻¹) ^ q = ((LRN ^ (q + 1) : Nat) : ENNReal)⁻¹ := by
    rw [← pow_succ', ← ENNReal.inv_pow, ← Nat.cast_pow]
  rw [hpow, Nat.cast_sum, div_eq_mul_inv, mul_comm]

theorem gtOnly_card_sum_le {q : Nat} (A : Finset (Fin q)) :
    (∑ tgt : LeafRank, (Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri).card) ≤
      A.card * (32 * 377 * 301) * LRN ^ (q - 1) := by
  have hstep : ∀ (tgt : LeafRank) (a : Fin q),
      (Finset.univ.filter fun pri : Fin q → LeafRank =>
        sib (pri a).1.val = tgt.1.val ∧ dg (pri a).2 ⟨4, by decide⟩ = 5).card =
      301 * LRN ^ (q - 1) := by
    intro tgt a
    let eCoord : (Fin q → LeafRank) ≃ LeafRank × ({b : Fin q // b ≠ a} → LeafRank) :=
      { toFun := fun pri => (pri a, fun b => pri b.1)
        invFun := fun p b => if hb : b = a then p.1 else p.2 ⟨b, hb⟩
        left_inv := fun pri => by funext b; dsimp only; split_ifs with hb; exact hb ▸ rfl; rfl
        right_inv := fun p => by
          ext1
          · simp
          · funext b; simp [b.2] }
    have hrest : Fintype.card ({b : Fin q // b ≠ a} → LeafRank) = LRN ^ (q - 1) := by
      have hcard_sub : Fintype.card {b : Fin q // b ≠ a} = q - 1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun b : Fin q => b ≠ a) = Finset.univ.erase a := by ext b; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      rw [Fintype.card_fun, hcard_sub, card_LeafRank]
    rw [Finset.card_filter]
    have hsum_eq : (∑ pri : Fin q → LeafRank,
          if sib (pri a).1.val = tgt.1.val ∧ dg (pri a).2 ⟨4, by decide⟩ = 5 then 1 else 0) =
        ∑ p : LeafRank × ({b : Fin q // b ≠ a} → LeafRank),
          if sib p.1.1.val = tgt.1.val ∧ dg p.1.2 ⟨4, by decide⟩ = 5 then 1 else 0 :=
      Fintype.sum_equiv eCoord _ _ (fun pri => by dsimp only [eCoord]; rfl)
    have hprod : (∑ p : LeafRank × ({b : Fin q // b ≠ a} → LeafRank),
          if sib p.1.1.val = tgt.1.val ∧ dg p.1.2 ⟨4, by decide⟩ = 5 then 1 else 0) =
        (∑ x : LeafRank, if sib x.1.val = tgt.1.val ∧ dg x.2 ⟨4, by decide⟩ = 5 then 1 else 0) *
          LRN ^ (q - 1) := by
      rw [Fintype.sum_prod_type]
      trans (∑ x : LeafRank,
          (if sib x.1.val = tgt.1.val ∧ dg x.2 ⟨4, by decide⟩ = 5 then 1 else 0) * LRN ^ (q - 1))
      · apply Finset.sum_congr rfl; intro x _
        have hc := Finset.sum_const (s := (Finset.univ : Finset ({b : Fin q // b ≠ a} → LeafRank)))
          (if sib x.1.val = tgt.1.val ∧ dg x.2 ⟨4, by decide⟩ = 5 then 1 else 0)
        exact hc.trans (by rw [Finset.card_univ, hrest, smul_eq_mul, mul_comm])
      · exact (Finset.sum_mul ..).symm
    let tgt1Sib : Fin 32 := ⟨sib tgt.1.val, sib_lt tgt.1.isLt⟩
    have hsib_iff : ∀ x1 : Fin 32, ∀ x2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK,
        (sib x1.val = tgt.1.val ∧ dg x2 ⟨4, by decide⟩ = 5) ↔
        (x1 = tgt1Sib ∧ dg x2 ⟨4, by decide⟩ = 5) := by
      intro x1 x2; constructor
      · rintro ⟨h1, h2⟩; exact ⟨Fin.ext (by simpa [tgt1Sib, sib_sib] using congrArg sib h1), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; exact sib_sib tgt.1.val, h2⟩
    have hsum1 : (∑ x : LeafRank, if sib x.1.val = tgt.1.val ∧ dg x.2 ⟨4, by decide⟩ = 5 then 1 else 0) = 301 := by
      have hpr := Fintype.sum_prod_type (fun x : LeafRank =>
        if sib x.1.val = tgt.1.val ∧ dg x.2 ⟨4, by decide⟩ = 5 then 1 else 0)
      have hite : (∑ x1 : Fin 32, ∑ x2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK,
            if sib x1.val = tgt.1.val ∧ dg x2 ⟨4, by decide⟩ = 5 then 1 else 0) =
          ∑ x1 : Fin 32, if x1 = tgt1Sib then
            ∑ x2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK, if dg x2 ⟨4, by decide⟩ = 5 then 1 else 0 else 0 := by
        apply Finset.sum_congr rfl; intro x1 _
        by_cases hx : x1 = tgt1Sib
        · rw [if_pos hx]; apply Finset.sum_congr rfl; intro x2 _
          rw [if_congr (hsib_iff x1 x2) rfl rfl]; simp [hx]
        · rw [if_neg hx]
          exact (Finset.sum_congr rfl fun x2 _ => by
            rw [if_congr (hsib_iff x1 x2) rfl rfl]; simp [hx]).trans Finset.sum_const_zero
      have h32 := Finset.sum_ite_eq' (Finset.univ : Finset (Fin 32)) tgt1Sib
        (fun _ => ∑ x2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK, if dg x2 ⟨4, by decide⟩ = 5 then 1 else 0)
      exact hpr.trans (hite.trans ((h32.trans (if_pos (Finset.mem_univ tgt1Sib))).trans sum_dg45_eq))
    exact hsum_eq.trans (hprod.trans (by rw [hsum1]))
  have hsum_t : (∑ tgt : LeafRank, if dg tgt.2 ⟨5, by decide⟩ = 0 then A.card * (301 * LRN ^ (q - 1)) else 0) =
      (32 * 377) * (A.card * (301 * LRN ^ (q - 1))) := by
    have h1 := Fintype.sum_prod_type (fun tgt : LeafRank =>
      if dg tgt.2 ⟨5, by decide⟩ = 0 then A.card * (301 * LRN ^ (q - 1)) else 0)
    have h2 : (∑ t2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK,
          if dg t2 ⟨5, by decide⟩ = 0 then A.card * (301 * LRN ^ (q - 1)) else 0) =
        377 * (A.card * (301 * LRN ^ (q - 1))) := by
      have ha : (∑ t2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK,
            if dg t2 ⟨5, by decide⟩ = 0 then A.card * (301 * LRN ^ (q - 1)) else 0) =
          ∑ t2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK,
            (if dg t2 ⟨5, by decide⟩ = 0 then 1 else 0) * (A.card * (301 * LRN ^ (q - 1))) :=
        Finset.sum_congr rfl fun t2 _ => by split_ifs <;> simp
      exact ha.trans ((Finset.sum_mul ..).symm.trans (by rw [sum_dg50_eq]))
    have h3 : (∑ _t1 : Fin 32, ∑ t2 : Fin ShrincsGolfCandidate.Bgs4.BGS_NK,
          if dg t2 ⟨5, by decide⟩ = 0 then A.card * (301 * LRN ^ (q - 1)) else 0) =
        32 * (377 * (A.card * (301 * LRN ^ (q - 1)))) := by
      rw [Finset.sum_congr rfl fun _ _ => h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact h1.trans (h3.trans (by ring))
  calc (∑ tgt : LeafRank, (Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri).card)
      ≤ ∑ tgt : LeafRank,
          if dg tgt.2 ⟨5, by decide⟩ = 0 then
            ∑ a ∈ A, (Finset.univ.filter fun pri : Fin q → LeafRank =>
              sib (pri a).1.val = tgt.1.val ∧ dg (pri a).2 ⟨4, by decide⟩ = 5).card
          else 0 := by
        apply Finset.sum_le_sum; intro tgt _
        by_cases h5 : dg tgt.2 ⟨5, by decide⟩ = 0
        · rw [if_pos h5]
          have hsub : (Finset.univ.filter fun pri : Fin q → LeafRank => gtOnly A tgt pri) ⊆
              A.biUnion (fun a => Finset.univ.filter fun pri =>
                sib (pri a).1.val = tgt.1.val ∧ dg (pri a).2 ⟨4, by decide⟩ = 5) := by
            intro pri hp
            have hc := gtOnly_char (Finset.mem_filter.mp hp).2
            obtain ⟨a, ha, hsa⟩ := hc.2.2.1
            exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩⟩
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        · rw [if_neg h5, Finset.card_eq_zero.mpr]
          ext pri; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact h5 (gtOnly_char h).1
    _ = ∑ tgt : LeafRank, if dg tgt.2 ⟨5, by decide⟩ = 0 then A.card * (301 * LRN ^ (q - 1)) else 0 := by
        apply Finset.sum_congr rfl; intro tgt _
        split_ifs
        · rw [Finset.sum_congr rfl (fun a _ => hstep tgt a), Finset.sum_const, smul_eq_mul]
        · rfl
    _ = (32 * 377) * (A.card * (301 * LRN ^ (q - 1))) := hsum_t
    _ = A.card * (32 * 377 * 301) * LRN ^ (q - 1) := by ring

private theorem divCeil_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ ConvOcc.divCeil a b * b := by
  unfold ConvOcc.divCeil
  have hm := Nat.mod_lt (a + b - 1) hb
  have hdiv := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at hdiv
  omega

theorem gtOnly_le_v0X17 {q : Nat} (A : Finset (Fin q)) (hA : A.card ≠ 0) :
    expectedValue sampleLeafRank (fun tgt =>
      expectedValue (sampleVec sampleLeafRank q) (fun pri => if gtOnly A tgt pri then (1 : ENNReal) else 0)) ≤
      ratToENNReal ((v0X17.get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
  have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hA
  have hAq : A.card ≤ q := (Finset.card_le_univ A).trans_eq (Fintype.card_fin q)
  have hLRN : 0 < LRN := by unfold LRN D180.BGS_NK; decide
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  by_cases h16 : 16 ≤ A.card
  · rw [min_eq_right h16, v0X17_get_16, div_self (ne_of_gt hS)]
    have h1 : ratToENNReal 1 = 1 := by
      have : (1 : ℚ) = ((1 : Nat) : ℚ) := by norm_num
      rw [this, ratToENNReal_nat]; simp
    rw [h1]
    refine (expectedValue_mono _ fun _ =>
        (expectedValue_mono _ fun _ => by split_ifs <;> simp).trans
          (le_of_eq (expectedValue_const (by simp) 1))).trans ?_
    exact le_of_eq (expectedValue_const (by simp) 1)
  · have hA15 : A.card ≤ 15 := by omega
    rw [min_eq_left (by omega : A.card ≤ 16), ev_indicator_count]
    by_cases h10 : A.card ≤ 10
    · rw [v0X17_get_le10 A.card hA1 h10]
      have htot := gtOnly_total_le A
      rw [numGT_val A.card hA1 h10] at htot
      have hcert := hX_cert A.card hA1 h10
      have hnn : (0 : Int) ≤ numLit.getD (A.card - 1) 0 := by
        have h : ((List.range' 1 10).all fun m => decide ((0 : Int) ≤ numLit.getD (m - 1) 0)) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp h A.card (List.mem_range'.mpr ⟨A.card - 1, by omega, by omega⟩))
      have hnat : (∑ tgt : LeafRank, (Finset.univ.filter fun pri => gtOnly A tgt pri).card) ≤
          32 * A.card * (numLit.getD (A.card - 1) 0).toNat * LRN ^ (q - A.card) := by
        rw [← Int.toNat_of_nonneg hnn] at htot
        exact_mod_cast htot
      have hdiv : (((32 * A.card * (numLit.getD (A.card - 1) 0).toNat * LRN ^ (q - A.card) : Nat) : ENNReal)) /
            ((LRN ^ (q + 1) : Nat) : ENNReal) ≤
          ratToENNReal ((vec12Get v0X A.card : ℚ) / (SCALE160 : ℚ)) := by
        rw [← ratToENNReal_div_nat _ _ (pow_pos hLRN (q + 1))]
        apply ratToENNReal_mono
        have hpow_split : (LRN : ℚ) ^ (q + 1) = (LRN : ℚ) ^ (q - A.card) * (LRN : ℚ) ^ (A.card + 1) := by
          rw [← pow_add]; congr 1; omega
        push_cast
        rw [hpow_split]
        have hLpos : (0 : ℚ) < (LRN : ℚ) ^ (q - A.card) := pow_pos (Nat.cast_pos.mpr hLRN) _
        have hc : ((32 : ℚ) * A.card * (numLit.getD (A.card - 1) 0).toNat * (LRN : ℚ) ^ (q - A.card)) /
              ((LRN : ℚ) ^ (q - A.card) * (LRN : ℚ) ^ (A.card + 1)) =
            ((32 * A.card * (numLit.getD (A.card - 1) 0).toNat : Nat) : ℚ) /
              ((LRN ^ (A.card + 1) : Nat) : ℚ) := by
          push_cast; field_simp [ne_of_gt hLpos]
        rw [hc, div_le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hLRN (A.card + 1))) hS]
        exact_mod_cast hcert
      exact (ENNReal.div_le_div_right (Nat.cast_le.mpr hnat) _).trans hdiv
    · have hA11 : 11 ≤ A.card := by omega
      rw [v0X17_get_11_15 A.card hA11 hA15]
      have hnat := gtOnly_card_sum_le A
      have hdiv : ((A.card * (32 * 377 * 301) * LRN ^ (q - 1) : Nat) : ENNReal) /
            ((LRN ^ (q + 1) : Nat) : ENNReal) ≤
          ratToENNReal ((gtRouteUb A.card : ℚ) / (SCALE160 : ℚ)) := by
        rw [← ratToENNReal_div_nat _ _ (pow_pos hLRN (q + 1))]
        apply ratToENNReal_mono
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hLRN (q + 1))) hS]
        have hmulN : A.card * (32 * 377 * 301) * LRN ^ (q - 1) * SCALE160 ≤
            gtRouteUb A.card * LRN ^ (q + 1) := by
          have hpowN : LRN ^ (q + 1) = LRN ^ 2 * LRN ^ (q - 1) := by
            rw [← pow_add]; congr 1; omega
          have h1 := Nat.mul_le_mul_right (LRN ^ (q - 1))
            (divCeil_mul_ge (A.card * (32 * 377 * 301) * SCALE160) (LRN ^ 2) (pow_pos hLRN 2))
          rw [hpowN]
          calc A.card * (32 * 377 * 301) * LRN ^ (q - 1) * SCALE160
              = A.card * (32 * 377 * 301) * SCALE160 * LRN ^ (q - 1) := by ring
            _ ≤ gtRouteUb A.card * LRN ^ 2 * LRN ^ (q - 1) := h1
            _ = gtRouteUb A.card * (LRN ^ 2 * LRN ^ (q - 1)) := by ring
        exact_mod_cast hmulN
      exact (ENNReal.div_le_div_right (Nat.cast_le.mpr hnat) _).trans hdiv

/-! ### 3. Layer-indexed excess predicate `layP` and butterfly recursion `excRec` -/

def layP {q : Nat} (k : Nat) (A : Finset (Fin q)) (tgt : LeafRank) (pri : Fin q → LeafRank) : Prop :=
  if k = 0 then gtOnly A tgt pri else baseCov A tgt pri

private instance instDecidableLayP {q : Nat} (k : Nat) (A : Finset (Fin q))
    (tgt : LeafRank) (pri : Fin q → LeafRank) : Decidable (layP k A tgt pri) := by
  unfold layP; infer_instance

noncomputable def excRec (q : Nat) : Nat → Finset (Fin q) → (Fin q → Bool) → ENNReal
  | 0, _, _ => 1
  | r + 1, A, c =>
      expectedValue sampleLeafRank (fun tgt =>
        expectedValue (sampleVec sampleLeafRank q) (fun pri =>
          if layP r A tgt pri then
            excRec q r {a | (a ∈ A ∨ c a = true) ∧ (pri a).1 = tgt.1}
              (fun a => (pri a).1.val % 4 == tgt.1.val % 4)
          else 0))

theorem excRec_one (q : Nat) (A : Finset (Fin q)) (c : Fin q → Bool) :
    excRec q 1 A c = expectedValue sampleLeafRank (fun tgt =>
      expectedValue (sampleVec sampleLeafRank q) (fun pri => if gtOnly A tgt pri then (1 : ENNReal) else 0)) := by
  rw [excRec]
  refine expectedValue_congr_fun fun tgt => expectedValue_congr_fun fun pri => ?_
  by_cases h : gtOnly A tgt pri
  · rw [if_pos (show layP 0 A tgt pri by unfold layP; rw [if_pos rfl]; exact h), if_pos h, excRec]
  · rw [if_neg (show ¬ layP 0 A tgt pri by unfold layP; rw [if_pos rfl]; exact h), if_neg h]

theorem excRec_succ_succ (q r : Nat) (A : Finset (Fin q)) (c : Fin q → Bool) :
    excRec q (r + 2) A c =
      bflyOneStep (fun X c' => excRec q (r + 1) X c') A c := by
  rw [excRec]
  unfold bflyOneStep
  refine expectedValue_congr_fun fun tgt => expectedValue_congr_fun fun pri => ?_
  have hiff : layP (r + 1) A tgt pri ↔
      ∀ i : Fin 6, ∃ a ∈ A, BgsLocal.priorCoversReq
        (tgt.1, D180.Codebook.bgsUnrank (ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.kr9 tgt.2))
        ((pri a).1, D180.Codebook.bgsUnrank (ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.kr9 (pri a).2)) i := by
    unfold layP baseCov cv; simp
  by_cases h : layP (r + 1) A tgt pri
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hp => h (hiff.mpr hp))]

theorem excRec_empty (q : Nat) : ∀ (r : Nat) (c : Fin q → Bool), excRec q (r + 1) ∅ c = 0 := by
  intro r c
  rw [excRec]
  refine (expectedValue_congr_fun fun tgt =>
      (expectedValue_congr_fun fun pri => ?_).trans (expectedValue_const (by simp) 0)).trans
    (expectedValue_const (by simp) 0)
  have hn : ¬ layP r (∅ : Finset (Fin q)) tgt pri := by
    unfold layP
    split_ifs
    · intro hg
      obtain ⟨a, ha, _⟩ := (gtOnly_char hg).2.2.1
      exact Finset.notMem_empty a ha
    · intro hb
      obtain ⟨a, ha, _⟩ := hb ⟨0, by decide⟩
      exact Finset.notMem_empty a ha
  rw [if_neg hn]

/-! ### 4. Extended `dfsL4` local-IE bounds (`PAIRS4` + `wfExtLit`) -/

def PAIRS4 : List (Nat × Nat) :=
  [(11,1),(11,2),(11,3),(11,4),
   (12,1),(12,2),(12,3),(12,4),
   (8,4),(9,4),(10,4)]

def leafW4 (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) : Int × Int × Int × Int :=
  (List.range' 1 (bgsCap 5)).foldl (fun w c =>
    let em := Em &&& pqQ pq 5 c
    if em = 0 then w
    else
      let e := (pop em : Int)
      let a := (pop (Am &&& pqP pq 5 c) : Int)
      let a2 := a * a
      (w.1 - sgn * e * a, w.2.1 - sgn * e * a2, w.2.2.1 - sgn * e * a2 * a, w.2.2.2 - sgn * e * a2 * a2))
    (sgn * (pop Em : Int) * (pop Am : Int),
     sgn * (pop Em : Int) * (pop Am : Int) ^ 2,
     sgn * (pop Em : Int) * (pop Am : Int) ^ 3,
     sgn * (pop Em : Int) * (pop Am : Int) ^ 4)

def wsel4 (v : Nat) (w : Int × Int × Int × Int) : Int :=
  if v = 1 then w.1 else if v = 2 then w.2.1 else if v = 3 then w.2.2.1 else w.2.2.2

def accLeaf4 (w : Int × Int × Int × Int) (D : Nat) : List Int :=
  PAIRS4.map fun mv => wsel4 mv.2 w * (D : Int) ^ (mv.1 - mv.2)

def dfsL4 (pq : List (List (Nat × Nat))) : Nat → Nat → Nat → Nat → Nat → Int → List Int
  | 0, _, Am, Em, D, sgn => accLeaf4 (leafW4 pq Am Em sgn) D
  | n + 1, k, Am, Em, D, sgn =>
    let z := dfsL4 pq n (k + 1) Am Em (D + 2 ^ (4 - k) * pop Am) sgn
    (List.range' 1 (bgsCap k)).foldl (fun acc c =>
      let em := Em &&& pqQ pq k c
      if em = 0 then acc else accAdd acc (dfsL4 pq n (k + 1) (Am &&& pqP pq k c) em D (-sgn))) z

private theorem length_accAdd4 : ∀ (a b : List Int), a.length = b.length → (accAdd a b).length = a.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    have := length_accAdd4 xs ys (by simpa using h)
    simpa [accAdd] using this
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem getD_accAdd4 : ∀ (a b : List Int) (i : Nat), a.length = b.length →
    (accAdd a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], [], _, _ => by simp [accAdd]
  | x :: xs, y :: ys, 0, _ => by simp [accAdd]
  | x :: xs, y :: ys, i + 1, h => by
    have := getD_accAdd4 xs ys i (by simpa using h)
    simpa [accAdd] using this
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem dfsL4_length (pq : List (List (Nat × Nat))) : ∀ (n k Am Em D : Nat) (sgn : Int),
    (dfsL4 pq n k Am Em D sgn).length = 11
  | 0, _, _, _, _, _ => by simp [dfsL4, accLeaf4, PAIRS4]
  | n + 1, k, Am, Em, D, sgn => by
    simp only [dfsL4]
    generalize List.range' 1 (bgsCap k) = l
    have h0 := dfsL4_length pq n (k + 1) Am Em (D + 2 ^ (4 - k) * pop Am) sgn
    generalize dfsL4 pq n (k + 1) Am Em (D + 2 ^ (4 - k) * pop Am) sgn = z at h0 ⊢
    induction l generalizing z with
    | nil => exact h0
    | cons c l ih =>
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact h0
      · exact (length_accAdd4 _ _ (h0.trans (dfsL4_length pq n (k + 1) _ _ _ _).symm)).trans h0

private theorem sum_range_succ_list4 {M : Type} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ∑ c ∈ Finset.range (n + 1), f c = f 0 + ((List.range' 1 n).map f).sum := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  rw [List.range'_eq_map_range, List.map_map]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp [Function.comp, Nat.add_comm]

private theorem Qt_eq_zero (pq : List (List (Nat × Nat))) : ∀ (n k : Nat) (t : Fin 6 → Nat), Qt pq n k 0 t = 0
  | 0, _, _ => rfl
  | n + 1, k, t => by
    simp only [Qt, stepE]
    split_ifs
    · exact Qt_eq_zero pq n (k + 1) t
    · simp only [Nat.zero_and]; exact Qt_eq_zero pq n (k + 1) t

private theorem specSum_Em_zero (pq : List (List (Nat × Nat))) (n k Am D : Nat) (sgn : Int) (m v : Nat) :
    specSum pq n k Am 0 D sgn m v = 0 := by
  unfold specSum term
  refine (Finset.sum_congr rfl fun t _ => ?_).trans Finset.sum_const_zero
  rw [Qt_eq_zero]; simp [pop]

private theorem wsel4_leafStep (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) (v : Nat)
    (hv : 1 ≤ v ∧ v ≤ 4) (w : Int × Int × Int × Int) (c : Nat) :
    wsel4 v (let em := Em &&& pqQ pq 5 c; if em = 0 then w else
      let e := (pop em : Int); let a := (pop (Am &&& pqP pq 5 c) : Int); let a2 := a * a
      (w.1 - sgn * e * a, w.2.1 - sgn * e * a2, w.2.2.1 - sgn * e * a2 * a, w.2.2.2 - sgn * e * a2 * a2)) =
      wsel4 v w - sgn * (pop (Em &&& pqQ pq 5 c) : Int) * (pop (Am &&& pqP pq 5 c) : Int) ^ v := by
  dsimp only
  by_cases hE : (Em &&& pqQ pq 5 c) = 0
  · simp only [hE, ↓reduceIte, pop]; ring
  · simp only [hE, ↓reduceIte]
    unfold wsel4
    split_ifs with h1 h2 h3
    · subst h1; ring
    · subst h2; ring
    · subst h3; ring
    · have h4 : v = 4 := by omega
      subst h4; ring

private theorem wsel4_foldl (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) (v : Nat)
    (hv : 1 ≤ v ∧ v ≤ 4) : ∀ (l : List Nat) (w : Int × Int × Int × Int),
    wsel4 v (l.foldl (fun w c =>
      let em := Em &&& pqQ pq 5 c
      if em = 0 then w else
        let e := (pop em : Int); let a := (pop (Am &&& pqP pq 5 c) : Int); let a2 := a * a
        (w.1 - sgn * e * a, w.2.1 - sgn * e * a2, w.2.2.1 - sgn * e * a2 * a, w.2.2.2 - sgn * e * a2 * a2)) w) =
      wsel4 v w + (l.map fun c => -sgn * (pop (Em &&& pqQ pq 5 c) : Int) * (pop (Am &&& pqP pq 5 c) : Int) ^ v).sum
  | [], w => by simp
  | c :: l, w => by
    rw [List.foldl_cons, wsel4_foldl pq Am Em sgn v hv l, wsel4_leafStep pq Am Em sgn v hv]
    simp only [List.map_cons, List.sum_cons]; ring

theorem PAIRS4_valid (i : Nat) (hi : i < 11) :
    1 ≤ (PAIRS4.getD i (0, 0)).2 ∧ (PAIRS4.getD i (0, 0)).2 ≤ 4 ∧
      (PAIRS4.getD i (0, 0)).2 ≤ (PAIRS4.getD i (0, 0)).1 := by
  interval_cases i <;> decide

private theorem getD_accLeaf4 (w : Int × Int × Int × Int) (D i : Nat) (hi : i < 11) :
    (accLeaf4 w D).getD i 0 =
      wsel4 (PAIRS4.getD i (0, 0)).2 w * (D : Int) ^ ((PAIRS4.getD i (0, 0)).1 - (PAIRS4.getD i (0, 0)).2) := by
  unfold accLeaf4
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [PAIRS4]; omega)]
  rfl

theorem dfsL4_getD (pq : List (List (Nat × Nat))) : ∀ (n k : Nat), k + n = 5 →
    ∀ (Am Em D : Nat) (sgn : Int) (i : Nat), i < 11 →
    (dfsL4 pq n k Am Em D sgn).getD i 0 =
      specSum pq (n + 1) k Am Em D sgn (PAIRS4.getD i (0, 0)).1 (PAIRS4.getD i (0, 0)).2
  | 0, k, hk, Am, Em, D, sgn, i, hi => by
    obtain rfl : k = 5 := by omega
    obtain ⟨hv1, hv4, -⟩ := PAIRS4_valid i hi
    simp only [dfsL4]
    rw [getD_accLeaf4 _ _ _ hi, specSum_step pq 0 5 Am Em D sgn _ _ (by decide),
      show D180.bgsCap 5 = 8 from rfl, sum_range_succ_list4]
    generalize PAIRS4.getD i (0, 0) = mv at hv1 hv4 ⊢
    obtain ⟨m, v⟩ := mv
    simp only at hv1 hv4 ⊢
    have hleaf : ∀ c, specSum pq 0 6 (stepA pq 5 c Am) (stepE pq 5 c Em) (stepD 5 c Am D) (stepS c sgn) m v =
        stepS c sgn * (pop (stepE pq 5 c Em) : Int) * (pop (stepA pq 5 c Am) : Int) ^ v * (D : Int) ^ (m - v) := by
      intro c
      unfold specSum; rw [sum_Tset_six]; unfold term
      have hD : stepD 5 c Am D = D := by simp [stepD]
      simp only [nzc, Pt, Qt, Dt, hD, pow_zero, mul_one, Nat.add_zero]
    simp only [hleaf]
    unfold leafW4
    rw [wsel4_foldl pq Am Em sgn v ⟨hv1, hv4⟩, show bgsCap 5 = 8 from rfl, add_mul,
      ← List.sum_map_mul_right]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [stepS, stepA, stepE, ↓reduceIte]
      unfold wsel4
      split_ifs with h1 h2 h3
      · subst h1; ring
      · subst h2; ring
      · subst h3; ring
      · have h4 : v = 4 := by omega
        subst h4; ring
    · refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
      have hc0 : c ≠ 0 := by simp [List.mem_range'] at hc; omega
      simp only [stepS, stepA, stepE, hc0, ↓reduceIte]
  | n + 1, k, hk, Am, Em, D, sgn, i, hi => by
    have hk5 : k < 5 := by omega
    rw [specSum_step pq (n + 1) k Am Em D sgn _ _ (by omega), sum_range_succ_list4]
    have hz := dfsL4_getD pq n (k + 1) (by omega) Am Em (D + 2 ^ (4 - k) * pop Am) sgn i hi
    have h0 : specSum pq (n + 1) (k + 1) (stepA pq k 0 Am) (stepE pq k 0 Em) (stepD k 0 Am D) (stepS 0 sgn)
        (PAIRS4.getD i (0, 0)).1 (PAIRS4.getD i (0, 0)).2 =
          (dfsL4 pq n (k + 1) Am Em (D + 2 ^ (4 - k) * pop Am) sgn).getD i 0 := by
      rw [hz]; simp [stepA, stepE, stepD, stepS, hk5]
    rw [h0]
    simp only [dfsL4]
    have hmem : ∀ c ∈ List.range' 1 (D180.bgsCap k), c ≠ 0 := by
      intro c hc; simp [List.mem_range'] at hc; omega
    have hl0 := dfsL4_length pq n (k + 1) Am Em (D + 2 ^ (4 - k) * pop Am) sgn
    rw [show bgsCap k = D180.bgsCap k from rfl]
    generalize List.range' 1 (D180.bgsCap k) = l at hmem ⊢
    generalize dfsL4 pq n (k + 1) Am Em (D + 2 ^ (4 - k) * pop Am) sgn = z at hl0 ⊢
    induction l generalizing z with
    | nil => simp
    | cons c l ih =>
      have hc0 : c ≠ 0 := hmem c (List.mem_cons_self ..)
      have hmem' : ∀ c ∈ l, c ≠ 0 := fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc')
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hchild : specSum pq (n + 1) (k + 1) (stepA pq k c Am) (stepE pq k c Em) (stepD k c Am D)
          (stepS c sgn) (PAIRS4.getD i (0, 0)).1 (PAIRS4.getD i (0, 0)).2 =
          (if (Em &&& pqQ pq k c) = 0 then 0
            else (dfsL4 pq n (k + 1) (Am &&& pqP pq k c) (Em &&& pqQ pq k c) D (-sgn)).getD i 0) := by
        simp only [stepA, stepE, stepD, stepS, hc0, ↓reduceIte]
        split_ifs with hE
        · rw [hE]; exact specSum_Em_zero _ _ _ _ _ _ _ _
        · rw [dfsL4_getD pq n (k + 1) (by omega) _ _ _ _ i hi]
      rw [hchild]
      split_ifs with hE
      · rw [ih hmem' z hl0]; ring
      · have hlc := dfsL4_length pq n (k + 1) (Am &&& pqP pq k c) (Em &&& pqQ pq k c) D (-sgn)
        rw [ih hmem' _ (by rw [length_accAdd4 _ _ (hl0.trans hlc.symm), hl0]),
          getD_accAdd4 _ _ _ (hl0.trans hlc.symm)]; ring

def slice4 (c0 c1 : Nat) : List Int :=
  dfsL4 pqLit 3 2 (stepA pqLit 1 c1 (stepA pqLit 0 c0 tbLit.ones))
    (stepE pqLit 1 c1 (stepE pqLit 0 c0 tbLit.ones))
    (stepD 1 c1 (stepA pqLit 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0))
    (stepS c1 (stepS c0 1))

def row4 (c0 : Nat) : List Int :=
  (List.range 7).foldl (fun acc c1 => accAdd acc (slice4 c0 c1)) (List.replicate 11 0)

private theorem row4_0 : row4 0 =
    [3894330256214022684131737439007793340641974341421880135, 233366956593566150518605221777017639330122326879770191,
     9817343872815573426660736433195279140924145994676075, 365362744888333841291739428680601609635790913853431,
     299249017390651331211897006312022115375074214123304852636363,
     17405103890131284779908976764435421311091805887323262004763,
     723786464574476064598895689193586375425594325624628890771, 26789094298996322615292561877404351569773219759422412747,
     893837606239507521812032980936756187, 66858179859900560853486721335591584309943,
     4958353301252810028067569315567518433656498827] := by decide +kernel

private theorem row4_1 : row4 1 =
    [-2464009215611273013763923808447067518406961103, -244753280092511157013264582701579003294272829,
     -19478777332882855574840455944341413923463543, -1432857013146167371447084859514206279744877,
     -27596945502299561814642182225438773681870266930681, -2695010544105322664130605885830850714151904527043,
     -212899732788287153050726465130053498702447645761, -15602381759214585144055488345672423798629828419,
     -1075992231785562706428034096819, -11918937483080879000307247755845733,
     -131041183374394824565717868398490536891] := by decide +kernel

private theorem row4_2 : row4 2 =
    [-834569170261382528499222834647122360825586282195, -83966552392537590247568295908647276161422684171,
     -6749853764689390513095412104214817493194934239, -500145020103534848858290122911115212655719339,
     -16423093278603899143610271171077690522952433057773141, -1623750775720316538758109164890824784054053711059209,
     -129500541221555466933746709656238674429292069107673, -9555305612759886671103552252186697795970632615753,
     -69760187637165146362591698776953, -1353108334581402458378410751292900923,
     -26078192042054399612813222593516243223113] := by decide +kernel

private theorem row4_3 : row4 3 =
    [-12727304071771300297797527373502863897577590604282, -1319405374218344234604544883430623460915680378190,
     -106563052378021859170365231770854254058845418552, -7888304339559409477156719564973059424681207866,
     -328207439407685566738873418353788835166026842915563750, -33376585127938893590746830930784433343130864407545218,
     -2672780439346848482782380545580071853747393504542096, -196951797606388931814628780667847472802494634856982,
     -496156936001761533010651444498342, -12530796415402164990271602594702226794,
     -314987177593757419211363478280637923352374] := by decide +kernel

private theorem row4_4 : row4 4 =
    [-71540519071691401579579344708899308552104790478090, -7150862301150890114503612663840265378945845981088,
     -561603196867982053845252221472157367173137724862, -40699689093637916035014582676344060102216077072,
     -2170941005727452551995438944798964051022888480627500340, -213140067711678873929232592651078924082249299964017026,
     -16607378234539176029388632860282404349226487163465720, -1198608952766270489110761491885129800713058823881506,
     -1560348174343436321420963277792786, -46479075425910654139138119448160169896,
     -1377926015945190642096531970048197706833018] := by decide +kernel

private theorem row4_5 : row4 5 =
    [-182916366875782551371045759463384183696363782179696, -17569922694622838377309198650047901010118005757856,
     -1347885221277753219137311599940382520229750871680, -96167142556212777877233955060492100707038922464,
     -6161051930226961627802054037180485488129361840396087674, -582408926850137190774813737223445948500129176840991398,
     -44365969118089441836079268100692799745170783317398426, -3154016698712906828844886573237884700228783979670710,
     -2672162984470020045569320135962710, -88599805887152670993892559146347535680,
     -2924100305597379325826166222911028065969366] := by decide +kernel

def tot4Lit : List Int :=
  [3894062234990823961884687503389489098716399951265374769, 233340832191890485815777399839259829191417182630696057,
   9815321052012507647255214833889535587623777142263199, 365217488174467314507333793686092029786138042181813,
   299240340739585745005951764520708428833570599211837588780777,
   17404273338105808760528820549034845225130245609776433864869, 723722688733243134788793352114643698780918252966126731095,
   26784535150639242529941535352950820175429255652721559377, 889038101964823353202963026345628577,
   66709205154900030880026040336403325630917, 4953710078520448271885997874955816655226584065]

private theorem ieLocalSum_eq_tot4 (i : Nat) (hi : i < 11) :
    ieLocalSum (PAIRS4.getD i (0, 0)).1 (PAIRS4.getD i (0, 0)).2 = tot4Lit.getD i 0 := by
  obtain ⟨hv1, -, -⟩ := PAIRS4_valid i hi
  rw [ieLocalSum_eq_gSum _ _ hv1, gSum_eq_specSum tbLit_valid, specSum_top_split]
  have hcap0 : D180.bgsCap 0 = 5 := rfl
  have hcap1 : D180.bgsCap 1 = 6 := rfl
  rw [hcap0, hcap1, show mkPQ tbLit = pqLit from rfl]
  have hrow : ∀ c0, (∑ c1 ∈ Finset.range 7,
      specSum pqLit 4 2 (stepA pqLit 1 c1 (stepA pqLit 0 c0 tbLit.ones))
        (stepE pqLit 1 c1 (stepE pqLit 0 c0 tbLit.ones))
        (stepD 1 c1 (stepA pqLit 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0))
        (stepS c1 (stepS c0 1)) (PAIRS4.getD i (0, 0)).1 (PAIRS4.getD i (0, 0)).2) =
      (row4 c0).getD i 0 := by
    intro c0
    have hfold : ∀ (n : Nat) (acc : List Int) (hacc : acc.length = 11),
        ((List.range n).foldl (fun a c1 => accAdd a (slice4 c0 c1)) acc).getD i 0 =
          acc.getD i 0 + ∑ c1 ∈ Finset.range n, (slice4 c0 c1).getD i 0 := by
      intro n
      induction n with
      | zero => intro acc _; simp
      | succ n ih =>
        intro acc hacc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            Finset.sum_range_succ, ← add_assoc, ← ih acc hacc]
        have hlen := show ((List.range n).foldl (fun a c1 => accAdd a (slice4 c0 c1)) acc).length = 11 by
          clear ih; generalize List.range n = l
          induction l generalizing acc with
          | nil => exact hacc
          | cons c l ih2 => exact ih2 _ ((length_accAdd4 _ _ (hacc.trans (dfsL4_length _ _ _ _ _ _ _).symm)).trans hacc)
        exact getD_accAdd4 _ _ i (by rw [hlen]; exact (dfsL4_length _ _ _ _ _ _ _).symm)
    rw [show row4 c0 = (List.range 7).foldl (fun acc c1 => accAdd acc (slice4 c0 c1)) (List.replicate 11 0) from rfl,
        hfold 7 (List.replicate 11 0) (List.length_replicate ..)]
    have hrep : (List.replicate 11 (0 : Int)).getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]; rfl
    rw [hrep, zero_add]
    apply Finset.sum_congr rfl; intro c1 _
    exact (dfsL4_getD pqLit 3 2 (by decide) _ _ _ _ i hi).symm
  rw [Finset.sum_congr rfl fun c0 _ => hrow c0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [row4_0, row4_1, row4_2, row4_3, row4_4, row4_5]
  interval_cases i <;> decide +kernel

def fUbExt (j v : Nat) : Nat :=
  if v = 0 then SCALE160
  else if j ≤ 10 ∧ v ≤ 3 then BgsLocal.fUb160 j v
  else match PAIRS4.findIdx? (fun p => p.1 == j && p.2 == v) with
  | some idx =>
    let den := BGS_NK ^ (j + 1) * 31 ^ (j - v)
    let raw := (tot4Lit.getD idx 0).toNat
    ConvOcc.divCeil (raw * SCALE160) den
  | none => SCALE160

def wfMkExt (r : V17) (j : Nat) : V17 :=
  ⟨0,
   ConvOcc.divCeil (r.c1 * fUbExt j 1) SCALE160,
   ConvOcc.divCeil (r.c2 * fUbExt j 2) SCALE160,
   ConvOcc.divCeil (r.c3 * fUbExt j 3) SCALE160,
   ConvOcc.divCeil (r.c4 * fUbExt j 4) SCALE160,
   ConvOcc.divCeil (r.c5 * fUbExt j 5) SCALE160,
   ConvOcc.divCeil (r.c6 * fUbExt j 6) SCALE160,
   ConvOcc.divCeil (r.c7 * fUbExt j 7) SCALE160,
   ConvOcc.divCeil (r.c8 * fUbExt j 8) SCALE160,
   ConvOcc.divCeil (r.c9 * fUbExt j 9) SCALE160,
   ConvOcc.divCeil (r.c10 * fUbExt j 10) SCALE160,
   ConvOcc.divCeil (r.c11 * fUbExt j 11) SCALE160,
   ConvOcc.divCeil (r.c12 * fUbExt j 12) SCALE160,
   ConvOcc.divCeil (r.c13 * fUbExt j 13) SCALE160,
   ConvOcc.divCeil (r.c14 * fUbExt j 14) SCALE160,
   ConvOcc.divCeil (r.c15 * fUbExt j 15) SCALE160,
   0⟩

def wfExtTab : List V17 := (List.range 16).map fun j => wfMkExt (b32Tab.getD j default) j

def wfExtLit : List V17 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 19857359202865528779941370009732106245325171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 1167528272687836794343717416733411444804995688, 76991271232010425322368282832188582220197869, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 4845255630027234825900899955493916920647748987, 533261508644539694620727405781214871237716793, 7524906384685173458767295523116306150580566, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 10663949954664146768291408975787531241215963147, 1508647298865663116458665531208633562458922310, 46443263561782141819812565193767819058120650, 1393796574908163946345982392040522594123776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 18095989622581989224671086307653391333480734891, 3042304707489648285491787566639354575579813917, 140780359446947794630159318725636628028798494, 6751202159711419115113352211446281315287040, 43556142965880123323311949751266331066368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 26759231692731201056489038456097458589337014361, 5146234186181961931456888213732881877064025255, 312670834963475815383696852086837216724371348, 19620681276661311803298179864515755072552960, 253170080989178216816750707929235549323264, 1361129467683753853853498429727072845824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 36346424377626720925057752320611632830009005593, 7817786077928137510628824394308458825604918591, 582833990930707863661827142196261862041144191, 44350914969119840222038594068749154695249920, 858404805853932391394295369072564284424192, 9230159202730455821444036226586712735744, 42535295865117307932921825928971026432, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 46597307710708385976786809185237035648884014703, 11042164934806084700521670605854085596937595669, 970377316293618857040991415012573440578391567, 45926925119377641338432427578361091347080618, 2217545748455992011101929703437457734762496, 35766866910580516308095640378023511851008, 329648542954659136480144150949525454848, 1329227995784915872903807060280344576, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 57290425654544702526707424914614173440702969328, 14794942813410239406301959888982835861396502151, 1492447851421888887700516431174247635848334835, 84280567709741716035860184712367014167563480, 4833556748587670086698737400461333656240128, 103947456958874625520402954848630831316992, 1437061616942967173093128408045587529728, 11589206588249735266880067806819254272, 41538374868278621028243970633760768, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 68239280876818591708470506295713556828539329908, 19044770912274687261573932728118615857937807074, 2164015490217205638711398218680852106348257313, 141723936590778810205326018756522825051545839, 9365016200388610792978803713393833958965248, 251747747322274483682225906274027794595840, 4640511471378331496446560484313876398080, 56135219411834655198950328439280762880, 402403006536449141211113465514557440, 1298074214633706907132624082305024, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 79288661385839014279541138403381521348222227982, 23755760841347063263418821759545967468566969509, 2997809049993845643388410616756049465037986740, 223090469575817446678572416202472347219326727, 16632658980898522293780062845142173854203904, 536537386480597493347743962746521737232384, 12362612591718836252252165040242436341760, 199396977285787681487938145810361876480, 2144053519202018080515463933444751360, 13832603349690439229132025377062912, 40564819207303340847894502572032, 0, 0, 0, 0, 0⟩,
   ⟨0, 90310674276039561513342180740610881382416777690, 28889333941748777676490684111412924189558699844, 4004354951581194216228015789760622288503202904, 333447150626143508069799623480151320157634855, 27622094378992188809313318653539681579302912, 1039541186306157643361253927821385865887744, 28743074275746294286486283718563664494592, 579497465236820449324320236261364203520, 8308207386907820061997422742098411520, 80402006970075678019329897504178176, 471566023284901337356773592399872, 1267650600228229401496703205376, 0, 0, 0, 0⟩,
   ⟨0, 405632987762840980750885246155419624744916353024, 78509610534743415629203596030081217692564455424, 9286082966475027655067092003557993490518376448, 748877658586695778634442903512741410525675520, 43483218885679109727161200849126920611168256, 1870245973577596117297255950500082606931968, 60330515276696648945072772596776858288128, 1459609240565241506735631595083311087616, 26157871694717589726445010664575467520, 337520925093130190018645298897747968, 2969392302872113108668433714642944, 15964474746624264025099105992704, 39614081257132168796771975168, 0, 0, 0⟩,
   ⟨0, 423184415117963907802606242383298358507917541376, 88732216073121464539256147596498042912950452224, 11449318202983414779258857754386844246832316416, 1015665324458206149772963187889155538025447424, 65526795126335880630513754057364873420996608, 3170651377080768417605504228582171294564352, 116890373348599757331078496906255162933248, 3299325054194347989183667251386234437632, 70953226971921462132982091427660955648, 1144406886643894550531969216575176704, 13424127702567678012105210751614976, 108259094375545790420203312513024, 537265977049855039306219913216, 1237940039285380274899124224, 0, 0⟩,
   ⟨0, 439242752298779502518330139973736019433441198080, 99183847293272790891235838058585552775293173760, 13864408761425228834258773061952819205148508160, 1341716976912118919444397393092208310175662080, 95218624167956826541215298864608331689885696, 5119280869244990674258887035731630736015360, 212320404715230027964654301021127542046720, 6849045313394517031117880678100888453120, 171839846572622291103316002676366376960, 3325932514308818537483535535671607296, 48767338919484142778350960933601280, 524379988381549922347859794984960, 3903573114502853019959254056960, 17988816195865682119627898880, 38685626227668133590597632, 0⟩]

private def v17Eq (a b : V17) : Bool :=
  a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2 && a.c3 == b.c3 &&
  a.c4 == b.c4 && a.c5 == b.c5 && a.c6 == b.c6 && a.c7 == b.c7 &&
  a.c8 == b.c8 && a.c9 == b.c9 && a.c10 == b.c10 && a.c11 == b.c11 &&
  a.c12 == b.c12 && a.c13 == b.c13 && a.c14 == b.c14 && a.c15 == b.c15 && a.c16 == b.c16

private theorem v17Eq_eq {a b : V17} (h : v17Eq a b = true) : a = b := by
  cases a; cases b
  simp only [v17Eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; rfl

private theorem list_v17Eq_eq : ∀ (xs ys : List V17), List.isEqv xs ys v17Eq = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.isEqv, Bool.and_eq_true] at h
    rw [v17Eq_eq h.1, list_v17Eq_eq xs ys h.2]
  | [], _ :: _, h => by simp [List.isEqv] at h
  | _ :: _, [], h => by simp [List.isEqv] at h

private theorem wfExt_eq : wfExtTab = wfExtLit :=
  list_v17Eq_eq wfExtTab wfExtLit (by decide +kernel)

private theorem hcell_pairs_ok :
    ((List.range' 1 15).all fun m => (List.range' 1 m).all fun v =>
      let idx? := PAIRS4.findIdx? (fun p => p.1 == m && p.2 == v)
      idx?.isNone || (List.range 11).any fun i =>
        (idx? == some i) && (PAIRS4.getD i (0, 0) == (m, v))) = true := by
  decide +kernel

private theorem hcell_ext : ∀ m v, 1 ≤ m → m ≤ 15 → 1 ≤ v → v ≤ m →
    fUbExt m v = SCALE160 ∨
      (BgsLocal.ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤
        (fUbExt m v : ℚ) / (SCALE160 : ℚ) := by
  intro m v hm1 hm15 hv1 hvm
  unfold fUbExt
  have hv0 : v ≠ 0 := by omega
  simp only [hv0, ↓reduceIte]
  by_cases hbase : m ≤ 10 ∧ v ≤ 3
  · right
    simp only [hbase, Occ2899.scale160_eq]
    exact BgsLocal.ieLocalSum_div_le_fUb160 m v hm1 hbase.1 hv1 hbase.2 hvm
  · simp only [hbase, ↓reduceIte]
    have hpair_cases : ∀ i < 11, PAIRS4.getD i (0, 0) = (m, v) →
        (BgsLocal.ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤
          (ConvOcc.divCeil ((tot4Lit.getD i 0).toNat * SCALE160) (BGS_NK ^ (m + 1) * 31 ^ (m - v)) : ℚ) /
            (SCALE160 : ℚ) := by
      intro i hi hmv
      have hie := ieLocalSum_eq_tot4 i hi
      rw [hmv] at hie
      have htot_nn : (0 : Int) ≤ tot4Lit.getD i 0 := by
        have h : ((List.range 11).all fun j => decide ((0 : Int) ≤ tot4Lit.getD j 0)) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
      have hie_q : (BgsLocal.ieLocalSum m v : ℚ) = ((tot4Lit.getD i 0).toNat : ℚ) := by
        rw [hie]; exact_mod_cast (Int.toNat_of_nonneg htot_nn).symm
      have hden_pos : 0 < BGS_NK ^ (m + 1) * 31 ^ (m - v) :=
        Nat.mul_pos (pow_pos (by unfold BGS_NK; decide) _) (pow_pos (by decide) _)
      have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
      rw [hie_q, show ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) =
          ((BGS_NK ^ (m + 1) * 31 ^ (m - v) : Nat) : ℚ) by push_cast; rfl,
        div_le_div_iff₀ (Nat.cast_pos.mpr hden_pos) hS]
      have hmul := divCeil_mul_ge ((tot4Lit.getD i 0).toNat * SCALE160) (BGS_NK ^ (m + 1) * 31 ^ (m - v)) hden_pos
      exact_mod_cast hmul
    have hm_ok := List.all_eq_true.mp hcell_pairs_ok m (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
    have hmv_ok := List.all_eq_true.mp hm_ok v (List.mem_range'.mpr ⟨v - 1, by omega, by omega⟩)
    rcases Bool.or_eq_true_iff.mp hmv_ok with hnone | hany
    · left; rw [Option.isNone_iff_eq_none.mp hnone]
    · obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      right; rw [heq.1]; exact hpair_cases i (List.mem_range.mp hi) heq.2

private theorem wfMkExt_get (r : V17) (j v : Nat) (hv1 : 1 ≤ v) (hv15 : v ≤ 15) :
    (wfMkExt r j).get v = ConvOcc.divCeil (r.get v * fUbExt j v) SCALE160 := by
  match v with
  | 1 => rw [show ∀ x : V17, x.get 1 = x.c1 from fun _ => rfl]; rfl
  | 2 => rw [show ∀ x : V17, x.get 2 = x.c2 from fun _ => rfl]; rfl
  | 3 => rw [show ∀ x : V17, x.get 3 = x.c3 from fun _ => rfl]; rfl
  | 4 => rw [show ∀ x : V17, x.get 4 = x.c4 from fun _ => rfl]; rfl
  | 5 => rw [show ∀ x : V17, x.get 5 = x.c5 from fun _ => rfl]; rfl
  | 6 => rw [show ∀ x : V17, x.get 6 = x.c6 from fun _ => rfl]; rfl
  | 7 => rw [show ∀ x : V17, x.get 7 = x.c7 from fun _ => rfl]; rfl
  | 8 => rw [show ∀ x : V17, x.get 8 = x.c8 from fun _ => rfl]; rfl
  | 9 => rw [show ∀ x : V17, x.get 9 = x.c9 from fun _ => rfl]; rfl
  | 10 => rw [show ∀ x : V17, x.get 10 = x.c10 from fun _ => rfl]; rfl
  | 11 => rw [show ∀ x : V17, x.get 11 = x.c11 from fun _ => rfl]; rfl
  | 12 => rw [show ∀ x : V17, x.get 12 = x.c12 from fun _ => rfl]; rfl
  | 13 => rw [show ∀ x : V17, x.get 13 = x.c13 from fun _ => rfl]; rfl
  | 14 => rw [show ∀ x : V17, x.get 14 = x.c14 from fun _ => rfl]; rfl
  | 15 => rw [show ∀ x : V17, x.get 15 = x.c15 from fun _ => rfl]; rfl
  | 0 | _ + 16 => omega

private theorem hwf_ext : ∀ m v, 1 ≤ m → m ≤ 15 → 1 ≤ v → v ≤ m →
    Occ.binomPmf (1 / 32) m v * ((fUbExt m v : ℚ) / (SCALE160 : ℚ)) ≤
      ((wfExtLit.getD m default).get v : ℚ) / (SCALE160 : ℚ) := by
  intro m v hm1 hm15 hv1 hvm
  rw [← wfExt_eq]
  have hwf_get : (wfExtTab.getD m default).get v =
      ConvOcc.divCeil ((b32Tab.getD m default).get v * fUbExt m v) SCALE160 := by
    have htab : wfExtTab.getD m default = wfMkExt (b32Tab.getD m default) m := by
      unfold wfExtTab
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    rw [htab, wfMkExt_get _ m v hv1 (by omega)]
  rw [hwf_get]
  have hb32 : Occ.binomPmf (1 / 32) m v ≤ ((b32Tab.getD m default).get v : ℚ) / (SCALE160 : ℚ) := by
    unfold b32Tab; rw [bTable_getD 32 100 m (by omega)]
    exact rawToUb17_p_ge 32 (by decide) m v (by omega)
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  have hmul : Occ.binomPmf (1 / 32) m v * ((fUbExt m v : ℚ) / (SCALE160 : ℚ)) ≤
      ((((b32Tab.getD m default).get v * fUbExt m v : Nat) : ℚ) / (SCALE160 : ℚ)) / (SCALE160 : ℚ) := by
    calc Occ.binomPmf (1 / 32) m v * ((fUbExt m v : ℚ) / (SCALE160 : ℚ))
        ≤ (((b32Tab.getD m default).get v : ℚ) / (SCALE160 : ℚ)) * ((fUbExt m v : ℚ) / (SCALE160 : ℚ)) :=
          mul_le_mul_of_nonneg_right hb32 (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS))
      _ = ((((b32Tab.getD m default).get v * fUbExt m v : Nat) : ℚ) / (SCALE160 : ℚ)) / (SCALE160 : ℚ) := by
          push_cast; ring
  exact hmul.trans (div_le_div_of_nonneg_right (divCeil_scale_spec' _) (le_of_lt hS))

/-! ### 5. Monotone butterfly DP `soundXVec` (`8` steps, `D_out = 128`) and `soundXVal_le_XCv` -/

def monoUpV17 (u : V17) : V17 :=
  let c1 := u.c1
  let c2 := max c1 u.c2
  let c3 := max c2 u.c3
  let c4 := max c3 u.c4
  let c5 := max c4 u.c5
  let c6 := max c5 u.c6
  let c7 := max c6 u.c7
  let c8 := max c7 u.c8
  let c9 := max c8 u.c9
  let c10 := max c9 u.c10
  let c11 := max c10 u.c11
  let c12 := max c11 u.c12
  let c13 := max c12 u.c13
  let c14 := max c13 u.c14
  let c15 := max c14 u.c15
  let c16 := max c15 u.c16
  ⟨0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩

private theorem monoUp_c0 (u : V17) : (monoUpV17 u).c0 = 0 := rfl

private theorem isMono_mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 : Nat)
    (h0 : c0 ≤ c1) (h1 : c1 ≤ c2) (h2 : c2 ≤ c3) (h3 : c3 ≤ c4) (h4 : c4 ≤ c5)
    (h5 : c5 ≤ c6) (h6 : c6 ≤ c7) (h7 : c7 ≤ c8) (h8 : c8 ≤ c9) (h9 : c9 ≤ c10)
    (h10 : c10 ≤ c11) (h11 : c11 ≤ c12) (h12 : c12 ≤ c13) (h13 : c13 ≤ c14)
    (h14 : c14 ≤ c15) (h15 : c15 ≤ c16) :
    (V17.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16).isMono = true := by
  simp only [V17.isMono, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩

private theorem monoUp_isMono (u : V17) : (monoUpV17 u).isMono = true :=
  isMono_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Nat.zero_le _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private theorem get_le_monoUp (u : V17) (hu0 : u.c0 = 0) (k : Nat) (hk : k ≤ 16) :
    u.get k ≤ (monoUpV17 u).get k := by
  match k with
  | 0 => show u.c0 ≤ 0; rw [hu0]
  | 1 => exact le_rfl
  | 2 => exact Nat.le_max_right _ _
  | 3 => exact Nat.le_max_right _ _
  | 4 => exact Nat.le_max_right _ _
  | 5 => exact Nat.le_max_right _ _
  | 6 => exact Nat.le_max_right _ _
  | 7 => exact Nat.le_max_right _ _
  | 8 => exact Nat.le_max_right _ _
  | 9 => exact Nat.le_max_right _ _
  | 10 => exact Nat.le_max_right _ _
  | 11 => exact Nat.le_max_right _ _
  | 12 => exact Nat.le_max_right _ _
  | 13 => exact Nat.le_max_right _ _
  | 14 => exact Nat.le_max_right _ _
  | 15 => exact Nat.le_max_right _ _
  | 16 => exact Nat.le_max_right _ _
  | _ + 17 => omega

def soundXVec (q : Nat) : Nat → V17
  | 0 => v0X17
  | s + 1 => monoUpV17 (step17 q (b32Tab.getD q default) wfExtLit wfExtLit b128Tab (soundXVec q s))

theorem soundXVec_c0 (q s : Nat) : (soundXVec q s).c0 = 0 := by
  cases s with
  | zero => exact v0X17_c0
  | succ s => exact monoUp_c0 _

theorem soundXVec_mono (q s : Nat) : (soundXVec q s).isMono = true := by
  cases s with
  | zero => exact v0X17_isMono
  | succ s => exact monoUp_isMono _

theorem excRec_le_soundXVec (q : Nat) (hq1 : 1 ≤ q) (hq100 : q ≤ 100) :
    ∀ (r : Nat) (_hr : r ≤ 8) (A : Finset (Fin q)) (p : Fin q → ℚ),
      (∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 1 / 4) →
      bernoulliWrap (fun X c' => if X.card = 0 then 0 else excRec q (r + 1) X c') A p ≤
        ratToENNReal (((soundXVec q r).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
  intro r hr
  induction r with
  | zero =>
    intro A p hp
    by_cases hA0 : A.card = 0
    · have hzero : bernoulliWrap (fun X c' => if X.card = 0 then (0 : ENNReal) else excRec q 1 X c') A p = 0 := by
        unfold bernoulliWrap
        refine (Finset.sum_congr rfl fun C _ => ?_).trans Finset.sum_const_zero
        simp [hA0]
      rw [hzero]; exact zero_le
    · have hbase : ∀ c', excRec q 1 A c' ≤ ratToENNReal (((soundXVec q 0).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
        intro c'
        rw [excRec_one]
        exact gtOnly_le_v0X17 A hA0
      have hbw : bernoulliWrap (fun X c' => if X.card = 0 then 0 else excRec q 1 X c') A p ≤
          bernoulliWrap (fun _ _ => ratToENNReal (((soundXVec q 0).get (min A.card 16) : ℚ) / (SCALE160 : ℚ))) A p := by
        unfold bernoulliWrap
        apply Finset.sum_le_sum; intro C _
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        dsimp only
        rw [if_neg hA0]
        exact hbase _
      have hp1 : ∀ a ∈ Aᶜ, 0 ≤ p a ∧ p a ≤ 1 := fun a ha =>
        ⟨(hp a (Finset.mem_compl.mp ha)).1, (hp a (Finset.mem_compl.mp ha)).2.trans (by norm_num)⟩
      refine hbw.trans (le_of_eq ?_)
      unfold bernoulliWrap
      rw [← Finset.sum_mul]
      have hnn : ∀ C ∈ Aᶜ.powerset, 0 ≤ (∏ a ∈ C, p a) * (∏ a ∈ Aᶜ \ C, (1 - p a)) := by
        intro C hC
        exact mul_nonneg
          (Finset.prod_nonneg fun a ha => (hp1 a (Finset.mem_powerset.mp hC ha)).1)
          (Finset.prod_nonneg fun a ha => sub_nonneg.mpr (hp1 a (Finset.mem_sdiff.mp ha).1).2)
      have hprod : ∀ C ∈ Aᶜ.powerset,
          ((∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a))) =
          ratToENNReal ((∏ a ∈ C, p a) * (∏ a ∈ Aᶜ \ C, (1 - p a))) := by
        intro C hC
        rw [← ratToENNReal_prod _ _ (fun a ha => (hp1 a (Finset.mem_powerset.mp hC ha)).1),
            ← ratToENNReal_prod _ _ (fun a ha => sub_nonneg.mpr (hp1 a (Finset.mem_sdiff.mp ha).1).2),
            ← ratToENNReal_mul (Finset.prod_nonneg fun a ha => (hp1 a (Finset.mem_powerset.mp hC ha)).1)]
      rw [Finset.sum_congr rfl hprod, ← ratToENNReal_sum Aᶜ.powerset _ hnn]
      have h1 : (∑ C ∈ Aᶜ.powerset, (∏ a ∈ C, p a) * (∏ a ∈ Aᶜ \ C, (1 - p a))) = 1 := by
        simpa [Occ2899.subsetAvg] using Occ2899.subsetAvg_one Aᶜ p
      rw [h1, ← Nat.cast_one (R := ℚ), ratToENNReal_nat, Nat.cast_one, one_mul]
  | succ r ih =>
    intro A p hp
    have hp128 : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 32 / ((128 : Nat) : ℚ) := fun a ha => by
      have := hp a ha; refine ⟨this.1, this.2.trans (by norm_num)⟩
    have hstep := bflyOneStep_le_step17_with hq1 hq100 (Or.inl rfl) fUbExt wfExtLit
      hcell_ext hwf_ext (soundXVec q r) (soundXVec_c0 q r) (soundXVec_mono q r)
      (fun X c' => excRec q (r + 1) X c') (ih (by omega)) A p hp128
    simp only [if_neg (by decide : ¬ (128 : Nat) = 160)] at hstep
    have hbw : bernoulliWrap (fun X c' => if X.card = 0 then 0 else excRec q (r + 2) X c') A p =
        bernoulliWrap (bflyOneStep (fun X c' => excRec q (r + 1) X c')) A p := by
      unfold bernoulliWrap
      apply Finset.sum_congr rfl; intro C _
      congr 1
      dsimp only
      by_cases hA0 : A.card = 0
      · rw [if_pos hA0]
        have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
        subst hAe
        unfold bflyOneStep
        refine (expectedValue_congr_fun fun tgt =>
          (expectedValue_congr_fun fun pri => by simp).trans (expectedValue_const (by simp) 0)).trans
          (expectedValue_const (by simp) 0) |>.symm
      · rw [if_neg hA0, ← excRec_succ_succ]
    rw [hbw]
    refine hstep.trans (ratToENNReal_mono (div_le_div_of_nonneg_right ?_ (by unfold SCALE160; positivity)))
    exact_mod_cast get_le_monoUp _ rfl (min A.card 16) (Nat.min_le_right _ _)

def soundXVal (q : Nat) : Nat :=
  exp17 (b16Tab.getD q default) (soundXVec q 8) 0

private def soundXAux (q : Nat) (b32q : V17) (wf b128s : List V17) (v0 : V17) : Nat → V17
  | 0 => v0
  | s + 1 => monoUpV17 (step17 q b32q wf wf b128s (soundXAux q b32q wf b128s v0 s))

private theorem soundXVec_eq_aux (q s : Nat) :
    soundXVec q s = soundXAux q (b32Tab.getD q default) wfExtLit b128Tab v0X17 s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [soundXVec, soundXAux, ih]

private def soundXValAux (q : Nat) : Nat :=
  exp17 (b16Tab.getD q default) (soundXAux q (b32Tab.getD q default) wfExtLit b128Tab v0X17 8) 0

def xcLit : List Nat :=
  [75, 33440370, 364154611, 2165605386, 9365163541, 32957897203, 100102078426, 271867752717, 675836281348, 1563119205026,
   3404127974722, 7044016976659, 13947677192551, 26576131869227, 48951971949941, 87492020764717, 152211871485824,
   258440644579522, 429226853406944, 698669504218474, 1116474660197435, 1754119183423253, 2713103139382375,
   4135893749002091, 6220310635064332, 9238278810796856, 13560087383943880, 19685543962119794, 28283713660582200,
   40243284686184660, 56736017889724598, 79296224673263805, 109919786602459940, 151186892701007697,
   206413439848464540, 279836932757127962, 376843749308162853, 504245823306807392, 670616161055190255,
   886694174297115954, 1165873606856143568, 1524787885911432204, 1984010075506050875, 2568887288198268961,
   3310532464469987802, 4246999908101993909, 5424674925286944869, 6899912419307313335, 8740964413133242271,
   11030242290822494281, 13866966157436859853, 17370261220762725572, 21682769614492517706, 26974855744988693524,
   33449494202630901269, 41347941703296117427, 50956308606006790829, 62613161502702142432, 76718306434550221808,
   93742922723464810328, 114241240515570225633, 138863981246937739126, 168373809729238280213, 203663079821899709005,
   245774193158638580769, 295922932626696139741, 355525179803090826357, 426227478933005282564, 509941969946816336388,
   608886280170014462409, 725629039563662112188, 863141768388525319542, 1024857980030611067941, 1214740446350657411307,
   1437357689393709134434, 1697970892766550206838, 2002632569693609636291, 2358298484016030068943, 2772954496613592525817,
   3255760204407131654050, 3817211453836659617457, 4469324047201208436252, 5225841220282727439147, 6102467755150955076120,
   7117133904953484333082, 8290292649932516409509, 9645254178077859557505, 11208561892029400647988, 13010414688490546601770,
   15085140740020027227412, 17471728534249616723416, 20214421495049353924806, 23363383126751318733991, 26975440289170413767117,
   31114912930847886657743, 35854539383810512480068, 41276507158401846030194, 47473600074712875360796, 54550473531221889705481,
   62625070744942866901069]

private theorem xcLit_eq (q : Nat) (h1 : 1 ≤ q) (h100 : q ≤ 100) :
    xcLit.getD (q - 1) 0 = XCv q := by
  match q with
  | 1 => exact XCv_1.symm | 2 => exact XCv_2.symm | 3 => exact XCv_3.symm | 4 => exact XCv_4.symm
  | 5 => exact XCv_5.symm | 6 => exact XCv_6.symm | 7 => exact XCv_7.symm | 8 => exact XCv_8.symm
  | 9 => exact XCv_9.symm | 10 => exact XCv_10.symm | 11 => exact XCv_11.symm | 12 => exact XCv_12.symm
  | 13 => exact XCv_13.symm | 14 => exact XCv_14.symm | 15 => exact XCv_15.symm | 16 => exact XCv_16.symm
  | 17 => exact XCv_17.symm | 18 => exact XCv_18.symm | 19 => exact XCv_19.symm | 20 => exact XCv_20.symm
  | 21 => exact XCv_21.symm | 22 => exact XCv_22.symm | 23 => exact XCv_23.symm | 24 => exact XCv_24.symm
  | 25 => exact XCv_25.symm | 26 => exact XCv_26.symm | 27 => exact XCv_27.symm | 28 => exact XCv_28.symm
  | 29 => exact XCv_29.symm | 30 => exact XCv_30.symm | 31 => exact XCv_31.symm | 32 => exact XCv_32.symm
  | 33 => exact XCv_33.symm | 34 => exact XCv_34.symm | 35 => exact XCv_35.symm | 36 => exact XCv_36.symm
  | 37 => exact XCv_37.symm | 38 => exact XCv_38.symm | 39 => exact XCv_39.symm | 40 => exact XCv_40.symm
  | 41 => exact XCv_41.symm | 42 => exact XCv_42.symm | 43 => exact XCv_43.symm | 44 => exact XCv_44.symm
  | 45 => exact XCv_45.symm | 46 => exact XCv_46.symm | 47 => exact XCv_47.symm | 48 => exact XCv_48.symm
  | 49 => exact XCv_49.symm | 50 => exact XCv_50.symm | 51 => exact XCv_51.symm | 52 => exact XCv_52.symm
  | 53 => exact XCv_53.symm | 54 => exact XCv_54.symm | 55 => exact XCv_55.symm | 56 => exact XCv_56.symm
  | 57 => exact XCv_57.symm | 58 => exact XCv_58.symm | 59 => exact XCv_59.symm | 60 => exact XCv_60.symm
  | 61 => exact XCv_61.symm | 62 => exact XCv_62.symm | 63 => exact XCv_63.symm | 64 => exact XCv_64.symm
  | 65 => exact XCv_65.symm | 66 => exact XCv_66.symm | 67 => exact XCv_67.symm | 68 => exact XCv_68.symm
  | 69 => exact XCv_69.symm | 70 => exact XCv_70.symm | 71 => exact XCv_71.symm | 72 => exact XCv_72.symm
  | 73 => exact XCv_73.symm | 74 => exact XCv_74.symm | 75 => exact XCv_75.symm | 76 => exact XCv_76.symm
  | 77 => exact XCv_77.symm | 78 => exact XCv_78.symm | 79 => exact XCv_79.symm | 80 => exact XCv_80.symm
  | 81 => exact XCv_81.symm | 82 => exact XCv_82.symm | 83 => exact XCv_83.symm | 84 => exact XCv_84.symm
  | 85 => exact XCv_85.symm | 86 => exact XCv_86.symm | 87 => exact XCv_87.symm | 88 => exact XCv_88.symm
  | 89 => exact XCv_89.symm | 90 => exact XCv_90.symm | 91 => exact XCv_91.symm | 92 => exact XCv_92.symm
  | 93 => exact XCv_93.symm | 94 => exact XCv_94.symm | 95 => exact XCv_95.symm | 96 => exact XCv_96.symm
  | 97 => exact XCv_97.symm | 98 => exact XCv_98.symm | 99 => exact XCv_99.symm | 100 => exact XCv_100.symm
  | 0 | _ + 101 => omega

def checkAllSoundX : Bool :=
  (List.range' 1 100).all fun q => decide (soundXValAux q ≤ xcLit.getD (q - 1) 0)

-- Memory: one kernel decide over all 100 loads peaked at ~11.7 GiB; ten chunks of 10 loads each
-- free the kernel caches between declarations.
def checkSoundXRange (lo n : Nat) : Bool :=
  (List.range n).all fun j => decide (soundXValAux (lo + j + 1) ≤ xcLit.getD (lo + j) 0)

private theorem checkSoundX_0 : checkSoundXRange 0 10 = true := by decide +kernel
private theorem checkSoundX_1 : checkSoundXRange 10 10 = true := by decide +kernel
private theorem checkSoundX_2 : checkSoundXRange 20 10 = true := by decide +kernel
private theorem checkSoundX_3 : checkSoundXRange 30 10 = true := by decide +kernel
private theorem checkSoundX_4 : checkSoundXRange 40 10 = true := by decide +kernel
private theorem checkSoundX_5 : checkSoundXRange 50 10 = true := by decide +kernel
private theorem checkSoundX_6 : checkSoundXRange 60 10 = true := by decide +kernel
private theorem checkSoundX_7 : checkSoundXRange 70 10 = true := by decide +kernel
private theorem checkSoundX_8 : checkSoundXRange 80 10 = true := by decide +kernel
private theorem checkSoundX_9 : checkSoundXRange 90 10 = true := by decide +kernel

private theorem checkSoundX_at {q : Nat} (h1 : 1 ≤ q) (h100 : q ≤ 100) :
    soundXValAux q ≤ xcLit.getD (q - 1) 0 := by
  have key : ∀ lo, checkSoundXRange lo 10 = true → lo < q → q ≤ lo + 10 →
      soundXValAux q ≤ xcLit.getD (q - 1) 0 := by
    intro lo h hlo hhi
    unfold checkSoundXRange at h
    rw [List.all_eq_true] at h
    have hmem := h (q - lo - 1) (List.mem_range.mpr (by omega))
    rw [show lo + (q - lo - 1) + 1 = q by omega, show lo + (q - lo - 1) = q - 1 by omega] at hmem
    exact of_decide_eq_true hmem
  rcases (show q ≤ 10 ∨ (10 < q ∧ q ≤ 20) ∨ (20 < q ∧ q ≤ 30) ∨ (30 < q ∧ q ≤ 40) ∨ (40 < q ∧ q ≤ 50) ∨
      (50 < q ∧ q ≤ 60) ∨ (60 < q ∧ q ≤ 70) ∨ (70 < q ∧ q ≤ 80) ∨ (80 < q ∧ q ≤ 90) ∨ (90 < q ∧ q ≤ 100) by omega)
    with h | h | h | h | h | h | h | h | h | h
  · exact key 0 checkSoundX_0 (by omega) (by omega)
  · exact key 10 checkSoundX_1 (by omega) (by omega)
  · exact key 20 checkSoundX_2 (by omega) (by omega)
  · exact key 30 checkSoundX_3 (by omega) (by omega)
  · exact key 40 checkSoundX_4 (by omega) (by omega)
  · exact key 50 checkSoundX_5 (by omega) (by omega)
  · exact key 60 checkSoundX_6 (by omega) (by omega)
  · exact key 70 checkSoundX_7 (by omega) (by omega)
  · exact key 80 checkSoundX_8 (by omega) (by omega)
  · exact key 90 checkSoundX_9 (by omega) (by omega)

theorem soundXVal_le_XCv (q : Nat) (h1 : 1 ≤ q) (h100 : q ≤ 100) :
    soundXVal q ≤ XCv q := by
  rw [← xcLit_eq q h1 h100]
  unfold soundXVal
  rw [soundXVec_eq_aux q 8]
  change soundXValAux q ≤ xcLit.getD (q - 1) 0
  exact checkSoundX_at h1 h100

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
