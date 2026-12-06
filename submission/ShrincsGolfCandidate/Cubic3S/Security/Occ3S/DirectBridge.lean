import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectTail
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBase

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
  (midCws midDigit midCovCount probMidCov MidCfg OtherLeaf3 card_otherLeaf3 divergesAt3 sharesPrefix3
   tupleCoversMidReq tupleCoversMidAll priorCoversMidReq priorCoversMidReq_same extCoversReq sibLeaves3)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
  (termCws termDigit termCovCount probTermCov OtherLeaf2 divergesAt2 sharesPrefix2
   tupleCoversTermReq tupleCoversTermAll priorCoversTermReq)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
open ShrincsGolfCandidate.Lib.NegAssoc
open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Lib.VarDecomp
open scoped ENNReal Classical

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem termDigit_eq_decodeTermCw60 (r : Fin 60) (j : Fin 3) :
    termDigit r j = Codebook.decodeTermCw r j := termDigit_eq_decodeTermCw r j

private theorem midDigit_eq_decodeMidCw40 (r : Fin 40) (j : Fin 3) :
    midDigit r j = Codebook.decodeMidCw r j := midDigit_eq_decodeMidCw r j

private def eB : HMsgBody ≃ ((Fin 17 → Fin 8) × Fin 4) × ((Fin 16 → Fin 40) × Fin 60) :=
  bodyEquiv.trans (Equiv.prodCongr path53EquivDigits (Equiv.refl _))

private def ePathF (q : Nat) : (Fin q → (Fin 17 → Fin 8)) ≃
    (Fin q → Fin 8) × (Fin q → Fin 8) × (Fin q → Fin 8) × (Fin 14 → Fin q → Fin 8) :=
  { toFun := fun g =>
      (fun i => g i 0, fun i => g i 1, fun i => g i 2, fun j i => g i ⟨j.val + 3, by omega⟩)
    invFun := fun ⟨w0, l0, l1, lt⟩ i k =>
      if h0 : k.val = 0 then w0 i
      else if h1 : k.val = 1 then l0 i
      else if h2 : k.val = 2 then l1 i
      else lt ⟨k.val - 3, by have := k.isLt; omega⟩ i
    left_inv := fun g => funext fun i => funext fun k => by
      dsimp only
      by_cases h0 : k.val = 0
      · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
      · by_cases h1 : k.val = 1
        · rw [dif_neg h0, dif_pos h1]; congr 1; exact Fin.ext h1.symm
        · by_cases h2 : k.val = 2
          · rw [dif_neg h0, dif_neg h1, dif_pos h2]; congr 1; exact Fin.ext h2.symm
          · rw [dif_neg h0, dif_neg h1, dif_neg h2]; congr 1; exact Fin.ext (by dsimp; omega)
    right_inv := fun ⟨w0, l0, l1, lt⟩ =>
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => funext fun i => by
        dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        simp))) }

private def eMrF (q : Nat) : (Fin q → (Fin 16 → Fin 40)) ≃
    (Fin q → Fin 40) × (Fin q → Fin 40) × (Fin 14 → Fin q → Fin 40) :=
  { toFun := fun g => (fun i => g i 0, fun i => g i 1, fun j i => g i ⟨j.val + 2, by omega⟩)
    invFun := fun ⟨r0, r1, rt⟩ i s =>
      if h0 : s.val = 0 then r0 i
      else if h1 : s.val = 1 then r1 i
      else rt ⟨s.val - 2, by have := s.isLt; omega⟩ i
    left_inv := fun g => funext fun i => funext fun s => by
      dsimp only
      by_cases h0 : s.val = 0
      · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
      · by_cases h1 : s.val = 1
        · rw [dif_neg h0, dif_pos h1]; congr 1; exact Fin.ext h1.symm
        · rw [dif_neg h0, dif_neg h1]; congr 1; exact Fin.ext (by dsimp; omega)
    right_inv := fun ⟨r0, r1, rt⟩ =>
      Prod.ext rfl (Prod.ext rfl (funext fun j => funext fun i => by
        dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp)) }

private def eTmr : (Fin 16 → Fin 40) ≃ Fin 40 × Fin 40 × (Fin 14 → Fin 40) :=
  { toFun := fun g => (g 0, g 1, fun j => g ⟨j.val + 2, by omega⟩)
    invFun := fun ⟨t0, t1, tt⟩ s =>
      if h0 : s.val = 0 then t0
      else if h1 : s.val = 1 then t1
      else tt ⟨s.val - 2, by have := s.isLt; omega⟩
    left_inv := fun g => funext fun s => by
      dsimp only
      by_cases h0 : s.val = 0
      · rw [dif_pos h0]; congr 1; exact Fin.ext h0.symm
      · by_cases h1 : s.val = 1
        · rw [dif_neg h0, dif_pos h1]; congr 1; exact Fin.ext h1.symm
        · rw [dif_neg h0, dif_neg h1]; congr 1; exact Fin.ext (by dsimp; omega)
    right_inv := fun ⟨t0, t1, tt⟩ =>
      Prod.ext rfl (Prod.ext rfl (funext fun j => by
        dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; simp)) }

private def eAll (q : Nat) : (Fin q → HMsgBody) ≃
    ((Fin q → Fin 8) × (Fin q → Fin 8) × (Fin q → Fin 8) × (Fin 14 → Fin q → Fin 8)) ×
    (Fin q → Fin 4) ×
    ((Fin q → Fin 40) × (Fin q → Fin 40) × (Fin 14 → Fin q → Fin 40)) ×
    (Fin q → Fin 60) :=
  { toFun := fun f =>
      ((ePathF q) (fun i => (eB (f i)).1.1),
       fun i => (eB (f i)).1.2,
       (eMrF q) (fun i => (eB (f i)).2.1),
       fun i => (eB (f i)).2.2)
    invFun := fun ⟨pF, px, mF, ptr⟩ i =>
      eB.symm (((ePathF q).symm pF i, px i), ((eMrF q).symm mF i, ptr i))
    left_inv := fun f => funext fun i => by
      dsimp only
      rw [(ePathF q).symm_apply_apply, (eMrF q).symm_apply_apply]
      simp
    right_inv := fun ⟨pF, px, mF, ptr⟩ => by
      dsimp only
      simp only [Equiv.apply_symm_apply, (ePathF q).apply_symm_apply, (eMrF q).apply_symm_apply] }

private theorem hcov_iff_aux (q : Nat) (td : Fin 17 → Fin 8) (tx : Fin 4) :
    ∀ tw0 tw1 tmrT ttr w0 l0 l1 lt px r0 r1 rt ptr,
    let M0 := Finset.univ.filter fun i : Fin q => w0 i = td 0
    let R0 := Finset.univ \ M0
    let V0 := M0.filter fun i => l0 i = td 1
    let B0 := R0.filter fun i => l0 i = td 1
    let M1 := V0
    let N2_1 := B0
    let Rem_1 := (M0 \ V0) ∪ (R0 \ B0)
    let V1 := M1.filter fun i => l1 i = td 2
    let B1_2 := N2_1.filter fun i => l1 i = td 2
    let B2_2 := Rem_1.filter fun i => l1 i = td 2
    bodyDirectCovered
      (List.ofFn ((eAll q).symm ((w0, l0, l1, lt), px, (r0, r1, rt), ptr)))
      (eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr))) ↔
    (∀ j : Fin 3,
      (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
      (∃ i ∈ V0, midDigit tw0 j ≤ midDigit (r0 i) j) ∨
      (∃ i ∈ M0 \ V0, divergesAt3 j (l0 i) (td 1) ∨
        (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (r0 i) j))) ∧
    (∀ j : Fin 3,
      (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ M1 \ V1, l1 i = lf) ∨
      (∃ i ∈ V1, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
      (∃ i ∈ M1 \ V1, divergesAt3 j (l1 i) (td 2) ∨
        (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))) ∧
    tailDirectOk 14 le_rfl td tx
      (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
      ttr V1 B1_2 B2_2 ((M1 \ V1) ∪ (N2_1 \ B1_2) ∪ (Rem_1 \ B2_2))
      lt px rt ptr := by
  intro tw0 tw1 tmrT ttr w0 l0 l1 lt px r0 r1 rt ptr
  -- Auxiliary digit-extraction identities for `p_i` and `t`
  set pf := (eAll q).symm ((w0, l0, l1, lt), px, (r0, r1, rt), ptr)
  set tg := eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr))
  have htg_d : pathToDigits tg.path53 = (td, tx) := path53EquivDigits.apply_symm_apply (td, tx)
  have hpf_d : ∀ i : Fin q, pathToDigits (pf i).path53 = ((ePathF q).symm (w0, l0, l1, lt) i, px i) :=
    fun i => path53EquivDigits.apply_symm_apply _
  have hpf_m : ∀ i : Fin q, (pf i).midRanks = (eMrF q).symm (r0, r1, rt) i := fun _ => rfl
  have hpf_t : ∀ i : Fin q, (pf i).termRank = ptr i := fun _ => rfl
  have htg_m : tg.midRanks = eTmr.symm (tw0, tw1, tmrT) := rfl
  have htg_t : tg.termRank = ttr := rfl
  -- Generic helper: for ANY `s ≥ 2`, `tailDirectOk (16 - s)` holds iff rows `s..15` and terminal row `16` are directly covered!
  have htail_eq : ∀ (k : Nat) (hk : k ≤ 14) (M N1 N2 Rem : Finset (Fin q)),
      (∀ i : Fin q, i ∈ M ↔ pathOwnerAt (pf i).path53 (16 - k) = pathOwnerAt tg.path53 (16 - k)) →
      (∀ i : Fin q, i ∈ N1 ↔
        pathOwnerAt (pf i).path53 (16 - k) ≠ pathOwnerAt tg.path53 (16 - k) ∧
        (pathToDigits (pf i).path53).1 ⟨16 - k - 1, by omega⟩ = td ⟨16 - k - 1, by omega⟩ ∧
        (pathToDigits (pf i).path53).1 ⟨16 - k, by omega⟩ = td ⟨16 - k, by omega⟩) →
      (∀ i : Fin q, i ∈ N2 ↔
        (pathToDigits (pf i).path53).1 ⟨16 - k - 1, by omega⟩ ≠ td ⟨16 - k - 1, by omega⟩ ∧
        (pathToDigits (pf i).path53).1 ⟨16 - k, by omega⟩ = td ⟨16 - k, by omega⟩) →
      (∀ i : Fin q, i ∈ Rem ↔ (pathToDigits (pf i).path53).1 ⟨16 - k, by omega⟩ ≠ td ⟨16 - k, by omega⟩) →
      (tailDirectOk k hk td tx
          (fun s => if h : 15 - s.val < k then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
          ttr M N1 N2 Rem
          (fun j => lt ⟨(14 - k) + j.val, by omega⟩) px
          (fun j => rt ⟨(14 - k) + j.val, by omega⟩) ptr ↔
        (bodyTermCovered (List.ofFn pf) tg ∧
         ∀ s : Fin R_MID, 16 - k ≤ s.val → ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg s j)) := by
    intro k
    induction k with
    | zero =>
      intro hk M N1 N2 Rem hM _ _ _
      unfold tailDirectOk bodyTermCovered bodyTermLeafReq bodyTermEdgeReq
      have h16 : 16 - 0 = 16 := rfl
      rw [h16] at hM
      have hown16 : ∀ i : Fin q, pathTermOwner (pf i).path53 = pathTermOwner tg.path53 ↔ i ∈ M := fun i => by
        rw [hM i]; unfold pathOwnerAt; simp [R_MID, Fin.ext_iff]
      have hlf_p : ∀ i : Fin q, pathTermLeaf (pf i).path53 = px i := fun i => by
        rw [pathTermLeaf_eq_digit, hpf_d i]
      have hlf_t : pathTermLeaf tg.path53 = tx := by rw [pathTermLeaf_eq_digit, htg_d]
      constructor
      · rintro ⟨⟨i, hi, hpx, hle⟩, hedges⟩
        refine ⟨⟨⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown16 i).mpr hi, by rw [hlf_p, hlf_t, hpx],
          by rw [hpf_t, htg_t, ← termDigit_eq_decodeTermCw60, ← termDigit_eq_decodeTermCw60]; exact hle⟩, fun j => ?_⟩,
          fun s hs => absurd hs (by have := s.isLt; unfold R_MID at *; omega)⟩
        obtain ⟨i', hi', hje⟩ := hedges j
        refine ⟨pf i', List.mem_ofFn.mpr ⟨i', rfl⟩, (hown16 i').mpr hi', ?_⟩
        simpa only [hlf_p, hlf_t, hpf_t, htg_t, ← termDigit_eq_decodeTermCw60] using hje
      · rintro ⟨⟨⟨p, hp, hown, hlf, hle⟩, hedges⟩, _⟩
        rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        refine ⟨⟨i, (hown16 i).mp hown, by simpa [hlf_p, hlf_t] using hlf,
          by simpa [hpf_t, htg_t, termDigit_eq_decodeTermCw60] using hle⟩, fun j => ?_⟩
        obtain ⟨p', hp', hown', hje⟩ := hedges j
        rw [List.mem_ofFn] at hp'; obtain ⟨i', rfl⟩ := hp'
        refine ⟨i', (hown16 i').mp hown', ?_⟩
        simpa only [hlf_p, hlf_t, hpf_t, htg_t, termDigit_eq_decodeTermCw60] using hje
    | succ k' ihk =>
      intro hk M N1 N2 Rem hM hN1 hN2 hRem
      set s : Fin R_MID := ⟨15 - k', by unfold R_MID; omega⟩
      have hs_eq : 16 - (k' + 1) = s.val := by dsimp [s]; omega
      have hs2 : 2 ≤ s.val := by simp [s]; omega
      have hdig_p : ∀ i : Fin q, lt ⟨14 - (k' + 1) + 0, by omega⟩ i = (pathToDigits (pf i).path53).1 ⟨s.val + 1, by omega⟩ := by
        intro i; rw [hpf_d i]
        dsimp only [ePathF, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        congr 1; exact Fin.ext (by dsimp [s]; omega)
      have hmr_p : ∀ i : Fin q, rt ⟨14 - (k' + 1) + 0, by omega⟩ i = (pf i).midRanks s := by
        intro i; rw [hpf_m i]
        dsimp only [eMrF, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; exact Fin.ext (by dsimp [s]; omega)
      have hmr_t : (if h : 15 - s.val < k' + 1 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩) = tg.midRanks s := by
        rw [dif_pos (by dsimp [s]; omega), htg_m]
        dsimp only [eTmr, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; exact Fin.ext (by dsimp [s]; omega)
      have hlf_p : ∀ i : Fin q, pathMidLeaf (pf i).path53 s = lt ⟨14 - (k' + 1) + 0, by omega⟩ i := fun i => by
        rw [pathMidLeaf_eq_digit, hdig_p i]
      have hlf_t : pathMidLeaf tg.path53 s = td ⟨s.val + 1, by omega⟩ := by
        rw [pathMidLeaf_eq_digit, htg_d]
      have hown_s : ∀ i : Fin q, pathMidOwner (pf i).path53 s = pathMidOwner tg.path53 s ↔ i ∈ M := fun i => by
        rw [hM i, hs_eq]; unfold pathOwnerAt; simp [s.isLt, Fin.ext_iff]
      -- Child owner in row `s + 1` matches `childOwner s (who_s t) lf` (for `lf ≠ ℓ*`) iff `i ∈ (M \ V) ∪ (N1 \ A)` and `leaf_s(i) = lf`!
      have hchild_iff : ∀ (i : Fin q) (lf : Fin 8), lf ≠ td ⟨s.val + 1, by omega⟩ →
          (pathOwnerAt (pf i).path53 (s.val + 1) = childOwner s.val (pathMidOwner tg.path53 s).val lf.val ↔
            (i ∈ M \ (M.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩) ∨
             i ∈ N1 \ (N1.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩)) ∧
            lt ⟨14 - (k' + 1) + 0, by omega⟩ i = lf) := by
        intro i lf hne
        have hw1 : ftsRowWidth (s.val + 1) = 512 := by
          have : 2 ≤ s.val + 1 := by omega
          match h : s.val + 1 with | 0 | 1 => omega | _ + 2 => rfl
        -- Use `pathOwnerAt_ge2_iff` at `s + 1`: `who_{s+1}(p) = (d_{s-1}, d_s, d_{s+1})`
        have h1 : pathOwnerAt (pf i).path53 (s.val + 1) =
            ((pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩).val * 64 +
            ((pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩).val * 8 +
            ((pathToDigits (pf i).path53).1 ⟨s.val + 1, by omega⟩).val := by
          have hrow : pathOwnerAt (pf i).path53 (s.val + 1) = ((pf i).path53.toNat / 2 ^ (50 - 3 * (s.val + 1))) % 512 := by
            unfold pathOwnerAt; by_cases hlt : s.val + 1 < R_MID
            · rw [dif_pos hlt]; unfold pathMidOwner; simp [hw1]
            · rw [dif_neg hlt]; have : s.val + 1 = 16 := by unfold R_MID at hlt; omega
              rw [this]; simp [pathTermOwner, W_FULL]
          rw [hrow]; simp only [pathToDigits]
          have hd6 : (pf i).path53.toNat / 2 ^ (50 - 3 * (s.val - 1)) = ((pf i).path53.toNat / 2 ^ (50 - 3 * (s.val + 1))) / 64 := by
            rw [show 50 - 3 * (s.val - 1) = (50 - 3 * (s.val + 1)) + 6 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
          have hd3 : (pf i).path53.toNat / 2 ^ (50 - 3 * s.val) = ((pf i).path53.toNat / 2 ^ (50 - 3 * (s.val + 1))) / 8 := by
            rw [show 50 - 3 * s.val = (50 - 3 * (s.val + 1)) + 3 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
          rw [hd6, hd3]; omega
        have h2 : childOwner s.val (pathMidOwner tg.path53 s).val lf.val =
            (td ⟨s.val - 1, by omega⟩).val * 64 + (td ⟨s.val, by omega⟩).val * 8 + lf.val := by
          unfold childOwner; rw [hw1]
          have htg_ow : (pathMidOwner tg.path53 s).val % 64 =
              (td ⟨s.val - 1, by omega⟩).val * 8 + (td ⟨s.val, by omega⟩).val := by
            have htd1 : td ⟨s.val - 1, by omega⟩ = (pathToDigits tg.path53).1 ⟨s.val - 1, by omega⟩ := by rw [htg_d]
            have htd2 : td ⟨s.val, by omega⟩ = (pathToDigits tg.path53).1 ⟨s.val, by omega⟩ := by rw [htg_d]
            rw [htd1, htd2]; simp only [pathMidOwner, pathToDigits]
            have hw0 : ftsRowWidth s.val = 512 := by match h : s.val with | 0 | 1 => omega | _ + 2 => rfl
            rw [hw0]
            have hd3 : tg.path53.toNat / 2 ^ (50 - 3 * (s.val - 1)) = (tg.path53.toNat / 2 ^ (50 - 3 * s.val)) / 8 := by
              rw [show 50 - 3 * (s.val - 1) = (50 - 3 * s.val) + 3 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
            rw [hd3]; omega
          have hlf_lt := lf.isLt
          have : ((pathMidOwner tg.path53 s).val * 8 + lf.val) % 512 =
              ((pathMidOwner tg.path53 s).val % 64) * 8 + lf.val := by omega
          rw [this, htg_ow]; ring
        rw [h1, h2]
        have hlt1 := ((pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩).isLt
        have hlt2 := ((pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩).isLt
        have hlt3 := ((pathToDigits (pf i).path53).1 ⟨s.val + 1, by omega⟩).isLt
        have hlt4 := (td ⟨s.val - 1, by omega⟩).isLt
        have hlt5 := (td ⟨s.val, by omega⟩).isLt
        have hlt6 := lf.isLt
        have hbase : ((pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩).val * 64 +
            ((pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩).val * 8 +
            ((pathToDigits (pf i).path53).1 ⟨s.val + 1, by omega⟩).val =
            (td ⟨s.val - 1, by omega⟩).val * 64 + (td ⟨s.val, by omega⟩).val * 8 + lf.val ↔
            (pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩ = td ⟨s.val - 1, by omega⟩ ∧
            (pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩ = td ⟨s.val, by omega⟩ ∧
            (pathToDigits (pf i).path53).1 ⟨s.val + 1, by omega⟩ = lf := by
          simp only [Fin.ext_iff]; omega
        rw [hbase, ← hdig_p i]
        have hMN1_iff : i ∈ M ∨ i ∈ N1 ↔
            (pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩ = td ⟨s.val - 1, by omega⟩ ∧
            (pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩ = td ⟨s.val, by omega⟩ := by
          have hMi := hM i; have hN1i := hN1 i; simp only [hs_eq] at hMi hN1i
          rw [hMi, hN1i]; simp only [ne_eq]; rw [pathOwnerAt_ge2_iff _ _ s.val hs2 (by omega), htg_d]
          constructor
          · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases h0 : (pathToDigits (pf i).path53).1 ⟨s.val - 2, by omega⟩ = td ⟨s.val - 2, by omega⟩
            · exact Or.inl ⟨h0, h1, h2⟩
            · exact Or.inr ⟨fun h => h0 h.1, h1, h2⟩
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hd1, hd2, hdl⟩
          refine ⟨?_, hdl⟩
          have hmem := hMN1_iff.mpr ⟨hd1, hd2⟩
          rcases hmem with hm | hn1
          · left; exact ⟨hm, fun h => hne (hdl.symm.trans h.2)⟩
          · right; exact ⟨hn1, fun h => hne (hdl.symm.trans h.2)⟩
        · rintro ⟨hmem, hdl⟩
          have hpair : i ∈ M ∨ i ∈ N1 := by rcases hmem with ⟨hm, _⟩ | ⟨hn1, _⟩; exact Or.inl hm; exact Or.inr hn1
          obtain ⟨hd1, hd2⟩ := hMN1_iff.mp hpair
          exact ⟨hd1, hd2, hdl⟩
      -- Prove row `s` head equivalence
      have hhead_iff :
          (∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td ⟨s.val + 1, by omega⟩) →
              (∃ i ∈ M \ (M.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩),
                lt ⟨14 - (k' + 1) + 0, by omega⟩ i = lf) ∨
              (∃ i ∈ N1 \ (N1.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩),
                lt ⟨14 - (k' + 1) + 0, by omega⟩ i = lf)) ∨
            (∃ i ∈ M.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩,
              midDigit (tg.midRanks s) j ≤ midDigit ((pf i).midRanks s) j) ∨
            (∃ i ∈ M \ (M.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩),
              divergesAt3 j (lt ⟨14 - (k' + 1) + 0, by omega⟩ i) (td ⟨s.val + 1, by omega⟩) ∨
              (sharesPrefix3 (j.val + 1) (lt ⟨14 - (k' + 1) + 0, by omega⟩ i) (td ⟨s.val + 1, by omega⟩) ∧
               midDigit (tg.midRanks s) j ≤ midDigit ((pf i).midRanks s) j))) ↔
          (∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg s j) := by
        refine forall_congr' fun j => ?_
        unfold bodyMidEdgeReqDirect bodyOwnerDirect
        constructor
        · rintro (hext | ⟨i, hi, hle⟩ | ⟨i, hi, hloc⟩)
          · left; intro lf hsib
            have hdiv := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf tg.path53 s)).mpr hsib
            rw [hlf_t] at hdiv
            have hne : lf ≠ td ⟨s.val + 1, by omega⟩ := fun h => hdiv.2 (by rw [h]; rfl)
            rcases hext lf hdiv with ⟨i, hi, hdl⟩ | ⟨i, hi, hdl⟩
            · exact ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hchild_iff i lf hne).mpr ⟨Or.inl hi, hdl⟩⟩
            · exact ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hchild_iff i lf hne).mpr ⟨Or.inr hi, hdl⟩⟩
          · right
            have hiM : i ∈ M := (Finset.mem_filter.mp hi).1
            have hil : pathMidLeaf (pf i).path53 s = pathMidLeaf tg.path53 s := by
              rw [hlf_p, hlf_t]; exact (Finset.mem_filter.mp hi).2
            refine ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown_s i).mpr hiM, Or.inr ⟨by rw [hil], ?_⟩⟩
            simpa [midDigit_eq_decodeMidCw] using hle
          · right
            have hiM : i ∈ M := (Finset.mem_sdiff.mp hi).1
            refine ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown_s i).mpr hiM, ?_⟩
            rw [← hlf_p i, ← hlf_t] at hloc
            rcases hloc with hdiv | ⟨hsh, hle⟩
            · exact Or.inl ((divergesAt3_iff_siblingIdx j _ _).mp hdiv)
            · exact Or.inr ⟨by simpa [sharesPrefix3, show 3 - (j.val + 1) = 2 - j.val by omega] using hsh,
                by simpa [midDigit_eq_decodeMidCw] using hle⟩
        · rintro (hext | ⟨p, hp, hown, hloc⟩)
          · left; intro lf hdiv
            have hne : lf ≠ td ⟨s.val + 1, by omega⟩ := fun h => hdiv.2 (by rw [h]; rfl)
            have hsib := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf tg.path53 s)).mp (hlf_t.symm ▸ hdiv)
            obtain ⟨p, hp, hown1⟩ := hext lf hsib
            rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
            obtain ⟨hm | hn1, hdl⟩ := (hchild_iff i lf hne).mp hown1
            · exact Or.inl ⟨i, hm, hdl⟩
            · exact Or.inr ⟨i, hn1, hdl⟩
          · rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
            have hiM : i ∈ M := (hown_s i).mp hown
            by_cases heql : lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩
            · right; left
              refine ⟨i, Finset.mem_filter.mpr ⟨hiM, heql⟩, ?_⟩
              have hsame : pathMidLeaf (pf i).path53 s = pathMidLeaf tg.path53 s := by rw [hlf_p, hlf_t, heql]
              rcases hloc with hsib | ⟨_, hle⟩
              · rw [hsame] at hsib; exact absurd hsib.symm (siblingIdx_ne_self _)
              · simpa [midDigit_eq_decodeMidCw] using hle
            · right; right
              refine ⟨i, Finset.mem_sdiff.mpr ⟨hiM, fun h => heql (Finset.mem_filter.mp h).2⟩, ?_⟩
              rw [← hlf_p i, ← hlf_t]
              rcases hloc with hsib | ⟨hsh, hle⟩
              · exact Or.inl ((divergesAt3_iff_siblingIdx j _ _).mpr hsib)
              · exact Or.inr ⟨by simpa [sharesPrefix3, show 3 - (j.val + 1) = 2 - j.val by omega] using hsh,
                  by simpa [midDigit_eq_decodeMidCw] using hle⟩
      -- Now invoke `ihk` for `k'` (rows `s+1..16`)!
      set V' := M.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩
      set A' := N1.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩
      set B1' := N2.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩
      set B2' := Rem.filter fun i => lt ⟨14 - (k' + 1) + 0, by omega⟩ i = td ⟨s.val + 1, by omega⟩
      have hih_k := ihk (by omega) (V' ∪ A') B1' B2' ((M \ V') ∪ (N1 \ A') ∪ (N2 \ B1') ∪ (Rem \ B2'))
        (fun i => by
          simp only [show 16 - k' = s.val + 1 by dsimp [s]; omega]; rw [pathOwnerAt_ge2_iff _ _ (s.val + 1) (by omega) (by omega), htg_d]
          simp only [V', A', Finset.mem_union, Finset.mem_filter, hdig_p i, show s.val + 1 - 2 = s.val - 1 by omega,
            show s.val + 1 - 1 = s.val by omega]
          have hMN1' : (i ∈ M ∨ i ∈ N1) ↔
              (pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩ = td ⟨s.val - 1, by omega⟩ ∧
              (pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩ = td ⟨s.val, by omega⟩ := by
            have hMi := hM i; have hN1i := hN1 i; simp only [hs_eq] at hMi hN1i
            rw [hMi, hN1i]; simp only [ne_eq]; rw [pathOwnerAt_ge2_iff _ _ s.val hs2 (by omega), htg_d]
            constructor
            · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases h0 : (pathToDigits (pf i).path53).1 ⟨s.val - 2, by omega⟩ = td ⟨s.val - 2, by omega⟩
              · exact Or.inl ⟨h0, h1, h2⟩
              · exact Or.inr ⟨fun h => h0 h.1, h1, h2⟩
          tauto)
        (fun i => by
          have hN2i := hN2 i; simp only [hs_eq] at hN2i
          simp only [show 16 - k' = s.val + 1 by dsimp [s]; omega, ne_eq]
          rw [pathOwnerAt_ge2_iff _ _ (s.val + 1) (by omega) (by omega), htg_d]
          simp only [B1', Finset.mem_filter, hN2i, hdig_p i, show s.val + 1 - 2 = s.val - 1 by omega,
            show s.val + 1 - 1 = s.val by omega]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun h => h1 h.1, h2, h3⟩,
                 fun ⟨hne, h2, h3⟩ => ⟨⟨fun h1 => hne ⟨h1, h2, h3⟩, h2⟩, h3⟩⟩)
        (fun i => by
          have hRi := hRem i; simp only [hs_eq] at hRi
          simp only [show 16 - k' = s.val + 1 by dsimp [s]; omega]
          simp only [B2', Finset.mem_filter, hRi, hdig_p i, show s.val + 1 - 1 = s.val by omega])
        (fun i => by
          simp only [show 16 - k' = s.val + 1 by dsimp [s]; omega]
          simp only [V', A', B1', B2', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, hdig_p i]
          have hall : i ∈ M ∨ i ∈ N1 ∨ i ∈ N2 ∨ i ∈ Rem := by
            have hMi := hM i; have hN1i := hN1 i; have hN2i := hN2 i; have hRi := hRem i
            simp only [hs_eq] at hMi hN1i hN2i hRi
            rw [hMi, hN1i, hN2i, hRi]; simp only [ne_eq]; rw [pathOwnerAt_ge2_iff _ _ s.val hs2 (by omega), htg_d]
            by_cases h3 : (pathToDigits (pf i).path53).1 ⟨s.val, by omega⟩ = td ⟨s.val, by omega⟩
            · by_cases h2 : (pathToDigits (pf i).path53).1 ⟨s.val - 1, by omega⟩ = td ⟨s.val - 1, by omega⟩
              · by_cases h1 : (pathToDigits (pf i).path53).1 ⟨s.val - 2, by omega⟩ = td ⟨s.val - 2, by omega⟩
                · exact Or.inl ⟨h1, h2, h3⟩
                · exact Or.inr (Or.inl ⟨fun h => h1 h.1, h2, h3⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
            · exact Or.inr (Or.inr (Or.inr h3))
          constructor
          · rintro (((⟨h, hn⟩ | ⟨h, hn⟩) | ⟨h, hn⟩) | ⟨h, hn⟩) hp <;> exact hn ⟨h, hp⟩
          · intro hp
            rcases hall with h | h | h | h
            · exact Or.inl (Or.inl (Or.inl ⟨h, fun ⟨_, hp'⟩ => hp hp'⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨h, fun ⟨_, hp'⟩ => hp hp'⟩))
            · exact Or.inl (Or.inr ⟨h, fun ⟨_, hp'⟩ => hp hp'⟩)
            · exact Or.inr ⟨h, fun ⟨_, hp'⟩ => hp hp'⟩)
      unfold tailDirectOk
      have hidx_pd : (fun j : Fin k' => lt ⟨14 - (k' + 1) + j.succ.val, by omega⟩) =
          (fun j : Fin k' => lt ⟨14 - k' + j.val, by omega⟩) :=
        funext fun j => by congr 1; exact Fin.ext (by dsimp; omega)
      have hidx_mr : (fun j : Fin k' => rt ⟨14 - (k' + 1) + j.succ.val, by omega⟩) =
          (fun j : Fin k' => rt ⟨14 - k' + j.val, by omega⟩) :=
        funext fun j => by congr 1; exact Fin.ext (by dsimp; omega)
      have htail_tmr : ∀ (f1 f2 : Fin 16 → Fin 40) (k0 : Nat) (hk0 : k0 ≤ 14)
          (M0 N10 N20 R0 : Finset (Fin q)) pd0 pmr0,
          (∀ s0 : Fin 16, 15 - s0.val < k0 → f1 s0 = f2 s0) →
          (tailDirectOk k0 hk0 td tx f1 ttr M0 N10 N20 R0 pd0 px pmr0 ptr ↔
           tailDirectOk k0 hk0 td tx f2 ttr M0 N10 N20 R0 pd0 px pmr0 ptr) := by
        intro f1 f2 k0
        induction k0 with
        | zero => intros; rfl
        | succ m ihm =>
          intro hm M0 N10 N20 R0 pd0 pmr0 hf
          unfold tailDirectOk; dsimp only
          rw [hf ⟨15 - m, by omega⟩ (by dsimp; omega)]
          exact and_congr_right fun _ => ihm (by omega) _ _ _ _ _ _ fun s0 hs0 => hf s0 (by omega)
      dsimp only
      have hmr_t' : (if h : 15 - (15 - k') < k' + 1 then tmrT ⟨13 - (15 - (15 - k')), by omega⟩ else ⟨0, by decide⟩) =
          tg.midRanks s := hmr_t
      rw [hmr_t', hidx_pd, hidx_mr]
      have hmr_eq : rt ⟨14 - (k' + 1) + (0 : Fin (k' + 1)).val, by omega⟩ = fun i => (pf i).midRanks s := funext hmr_p
      rw [hmr_eq]
      rw [htail_tmr _ (fun s0 => if h : 15 - s0.val < k' then tmrT ⟨13 - (15 - s0.val), by omega⟩ else ⟨0, by decide⟩)
          k' (by omega) _ _ _ _ _ _ (fun s0 hs0 => by rw [dif_pos (by omega), dif_pos hs0])]
      refine (and_congr hhead_iff hih_k).trans ?_
      constructor
      · rintro ⟨hs_cov, hterm, hrest⟩
        refine ⟨hterm, fun s' hs' => ?_⟩
        rcases Nat.eq_or_lt_of_le hs' with heq | hlt
        · have hsEq : s' = s := Fin.ext (by dsimp [s]; omega)
          rw [hsEq]; exact hs_cov
        · exact hrest s' (by omega)
      · rintro ⟨hterm, hall⟩
        exact ⟨hall s (by dsimp [s]; omega), hterm, fun s' hs' => hall s' (by omega)⟩
  -- Apply `htail_eq 14` (rows 2..16) and also match row 0 and row 1!
  have h14 := htail_eq 14 le_rfl
    ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter (fun i => l0 i = td 1) |>.filter fun i => l1 i = td 2)
    (((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)).filter fun i => l0 i = td 1).filter fun i => l1 i = td 2)
    ((((Finset.univ.filter fun i : Fin q => w0 i = td 0) \ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1)) ∪
      ((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)) \ ((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)).filter fun i => l0 i = td 1))).filter fun i => l1 i = td 2)
    (((((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1) \ (((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1).filter fun i => l1 i = td 2)) ∪
      (((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)).filter fun i => l0 i = td 1) \ (((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)).filter fun i => l0 i = td 1).filter fun i => l1 i = td 2))) ∪
      ((((Finset.univ.filter fun i : Fin q => w0 i = td 0) \ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1)) ∪
        ((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)) \ ((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)).filter fun i => l0 i = td 1))) \
       ((((Finset.univ.filter fun i : Fin q => w0 i = td 0) \ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1)) ∪
         ((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)) \ ((Finset.univ \ (Finset.univ.filter fun i : Fin q => w0 i = td 0)).filter fun i => l0 i = td 1))).filter fun i => l1 i = td 2)))
    (fun i => by
      simp only [Nat.reduceSub]
      rw [pathOwnerAt_ge2_iff _ _ 2 le_rfl (by decide), htg_d, hpf_d i]
      simp [ePathF, Finset.mem_filter]; tauto)
    (fun i => by
      simp only [Nat.reduceSub, ne_eq]
      rw [pathOwnerAt_ge2_iff _ _ 2 le_rfl (by decide), htg_d, hpf_d i]
      simp [ePathF, Finset.mem_filter, Finset.mem_sdiff]; tauto)
    (fun i => by
      simp only [Nat.reduceSub]
      rw [hpf_d i]
      simp [ePathF, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
      by_cases h0 : w0 i = td 0 <;> tauto)
    (fun i => by
      simp only [Nat.reduceSub]
      rw [hpf_d i]
      simp [ePathF, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
      by_cases h0 : w0 i = td 0 <;> by_cases h1 : l0 i = td 1 <;> tauto)
  have hlt14 : (fun j : Fin 14 => lt ⟨14 - 14 + j.val, by omega⟩) = lt :=
    funext fun j => congrArg lt (Fin.ext (Nat.zero_add j.val))
  have hrt14 : (fun j : Fin 14 => rt ⟨14 - 14 + j.val, by omega⟩) = rt :=
    funext fun j => congrArg rt (Fin.ext (Nat.zero_add j.val))
  rw [hlt14, hrt14] at h14
  -- Row 0 & Row 1 equivalences (each has unique parent so `r_ext = 0`!)
  have hrow0 :
      (∀ j : Fin 3,
        (∀ lf : Fin 8, divergesAt3 j lf (td 1) →
          ∃ i ∈ (Finset.univ.filter fun i : Fin q => w0 i = td 0) \ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1), l0 i = lf) ∨
        (∃ i ∈ (Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1, midDigit tw0 j ≤ midDigit (r0 i) j) ∨
        (∃ i ∈ (Finset.univ.filter fun i : Fin q => w0 i = td 0) \ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1),
          divergesAt3 j (l0 i) (td 1) ∨
          (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (r0 i) j))) ↔
      (∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg ⟨0, by decide⟩ j) := by
    refine forall_congr' fun j => ?_
    unfold bodyMidEdgeReqDirect bodyOwnerDirect
    have hown0 : ∀ i, pathMidOwner (pf i).path53 ⟨0, by decide⟩ = pathMidOwner tg.path53 ⟨0, by decide⟩ ↔ w0 i = td 0 := fun i => by
      rw [pathMidOwner_zero_iff, hpf_d i, htg_d]; rfl
    have hlf0_p : ∀ i, pathMidLeaf (pf i).path53 ⟨0, by decide⟩ = l0 i := fun i => by
      rw [pathMidLeaf_eq_digit, hpf_d i]; rfl
    have hlf0_t : pathMidLeaf tg.path53 ⟨0, by decide⟩ = td 1 := by
      rw [pathMidLeaf_eq_digit, htg_d]; rfl
    have hmr0_t : tg.midRanks ⟨0, by decide⟩ = tw0 := by rw [htg_m]; rfl
    have hmr0_p : ∀ i, (pf i).midRanks ⟨0, by decide⟩ = r0 i := fun i => by rw [hpf_m i]; rfl
    have hchild0 : ∀ i (lf : Fin 8),
        pathOwnerAt (pf i).path53 1 = childOwner 0 (pathMidOwner tg.path53 ⟨0, by decide⟩).val lf.val ↔
        w0 i = td 0 ∧ l0 i = lf := fun i lf => by
      have h1 : pathOwnerAt (pf i).path53 1 = (w0 i).val * 8 + (l0 i).val := by
        have hlink := (childOwner_ftsMidOwner ⟨⟨0, by decide⟩, (pf i).path53, (pf i).midRanks, (pf i).termRank⟩ ⟨0, by decide⟩).symm
        change pathOwnerAt (pf i).path53 1 = childOwner 0 (pathMidOwner (pf i).path53 ⟨0, by decide⟩).val (pathMidLeaf (pf i).path53 ⟨0, by decide⟩).val at hlink
        rw [hlink]; unfold childOwner
        have hw1 : ftsRowWidth 1 = 64 := rfl
        have h0 : (pathMidOwner (pf i).path53 ⟨0, by decide⟩).val = (w0 i).val := by
          have := hpf_d i; simp only [pathMidOwner, ftsRowWidth, pathToDigits, ePathF] at this ⊢
          exact congrArg (fun x => (x.1 0).val) this
        have hl : (pathMidLeaf (pf i).path53 ⟨0, by decide⟩).val = (l0 i).val := congrArg Fin.val (hlf0_p i)
        rw [hw1, h0, hl]; omega
      have h2 : childOwner 0 (pathMidOwner tg.path53 ⟨0, by decide⟩).val lf.val = (td 0).val * 8 + lf.val := by
        unfold childOwner
        have hw1 : ftsRowWidth 1 = 64 := rfl
        have h0 : (pathMidOwner tg.path53 ⟨0, by decide⟩).val = (td 0).val := by
          have := htg_d; simp only [pathMidOwner, ftsRowWidth, pathToDigits] at this ⊢
          exact congrArg (fun x => (x.1 0).val) this
        rw [hw1, h0]; omega
      rw [h1, h2]; simp only [Fin.ext_iff]; omega
    constructor
    · rintro (hext | ⟨i, hi, hle⟩ | ⟨i, hi, hloc⟩)
      · left; intro lf hsib
        have hdiv := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf tg.path53 ⟨0, by decide⟩)).mpr hsib
        rw [hlf0_t] at hdiv
        obtain ⟨i, hi, hdl⟩ := hext lf hdiv
        have hw0 : w0 i = td 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        exact ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hchild0 i lf).mpr ⟨hw0, hdl⟩⟩
      · right
        have hw0 : w0 i = td 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hl0 : l0 i = td 1 := (Finset.mem_filter.mp hi).2
        refine ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown0 i).mpr hw0, Or.inr ⟨by rw [hlf0_p, hlf0_t, hl0], ?_⟩⟩
        rw [hmr0_p, hmr0_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40]; exact hle
      · right
        have hw0 : w0 i = td 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        refine ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown0 i).mpr hw0, ?_⟩
        rw [hlf0_p, hlf0_t]
        rcases hloc with hdiv | ⟨hsh, hle⟩
        · exact Or.inl ((divergesAt3_iff_siblingIdx j _ _).mp hdiv)
        · exact Or.inr ⟨by simpa [sharesPrefix3, show 3 - (j.val + 1) = 2 - j.val by omega] using hsh,
            by rw [hmr0_p, hmr0_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40]; exact hle⟩
    · rintro (hext | ⟨p, hp, hown, hloc⟩)
      · left; intro lf hdiv
        have hne : lf ≠ td 1 := fun h => hdiv.2 (by rw [h]; rfl)
        have hsib := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf tg.path53 ⟨0, by decide⟩)).mp (hlf0_t.symm ▸ hdiv)
        obtain ⟨p, hp, hown1⟩ := hext lf hsib
        rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        obtain ⟨hw0, hl0⟩ := (hchild0 i lf).mp hown1
        exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩,
          fun h => hne (hl0.symm.trans (Finset.mem_filter.mp h).2)⟩, hl0⟩
      · rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        have hw0 : w0 i = td 0 := (hown0 i).mp hown
        by_cases hl0 : l0 i = td 1
        · right; left
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, hl0⟩, ?_⟩
          rw [hlf0_p, hlf0_t, hl0] at hloc
          rcases hloc with hsib | ⟨_, hle⟩
          · exact absurd hsib.symm (siblingIdx_ne_self _)
          · rw [hmr0_p, hmr0_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40] at hle; exact hle
        · right; right
          refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩,
            fun h => hl0 (Finset.mem_filter.mp h).2⟩, ?_⟩
          rw [hlf0_p, hlf0_t] at hloc
          rcases hloc with hsib | ⟨hsh, hle⟩
          · exact Or.inl ((divergesAt3_iff_siblingIdx j _ _).mpr hsib)
          · exact Or.inr ⟨by simpa [sharesPrefix3, show 3 - (j.val + 1) = 2 - j.val by omega] using hsh,
              by rw [hmr0_p, hmr0_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40] at hle; exact hle⟩
  have hrow1 :
      (∀ j : Fin 3,
        (∀ lf : Fin 8, divergesAt3 j lf (td 2) →
          ∃ i ∈ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1) \
            (((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1).filter fun i => l1 i = td 2), l1 i = lf) ∨
        (∃ i ∈ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1).filter fun i => l1 i = td 2,
          midDigit tw1 j ≤ midDigit (r1 i) j) ∨
        (∃ i ∈ ((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1) \
            (((Finset.univ.filter fun i : Fin q => w0 i = td 0).filter fun i => l0 i = td 1).filter fun i => l1 i = td 2),
          divergesAt3 j (l1 i) (td 2) ∨
          (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))) ↔
      (∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg ⟨1, by decide⟩ j) := by
    refine forall_congr' fun j => ?_
    unfold bodyMidEdgeReqDirect bodyOwnerDirect
    have hown1 : ∀ i, pathMidOwner (pf i).path53 ⟨1, by decide⟩ = pathMidOwner tg.path53 ⟨1, by decide⟩ ↔
        w0 i = td 0 ∧ l0 i = td 1 := fun i => by
      rw [pathMidOwner_one_iff, hpf_d i, htg_d]; rfl
    have hlf1_p : ∀ i, pathMidLeaf (pf i).path53 ⟨1, by decide⟩ = l1 i := fun i => by
      rw [pathMidLeaf_eq_digit, hpf_d i]; rfl
    have hlf1_t : pathMidLeaf tg.path53 ⟨1, by decide⟩ = td 2 := by
      rw [pathMidLeaf_eq_digit, htg_d]; rfl
    have hmr1_t : tg.midRanks ⟨1, by decide⟩ = tw1 := by rw [htg_m]; rfl
    have hmr1_p : ∀ i, (pf i).midRanks ⟨1, by decide⟩ = r1 i := fun i => by rw [hpf_m i]; rfl
    have hchild1 : ∀ i (lf : Fin 8),
        pathOwnerAt (pf i).path53 2 = childOwner 1 (pathMidOwner tg.path53 ⟨1, by decide⟩).val lf.val ↔
        w0 i = td 0 ∧ l0 i = td 1 ∧ l1 i = lf := fun i lf => by
      have h1 : pathOwnerAt (pf i).path53 2 = (w0 i).val * 64 + (l0 i).val * 8 + (l1 i).val := by
        have hlink := (childOwner_ftsMidOwner ⟨⟨0, by decide⟩, (pf i).path53, (pf i).midRanks, (pf i).termRank⟩ ⟨1, by decide⟩).symm
        change pathOwnerAt (pf i).path53 2 = childOwner 1 (pathMidOwner (pf i).path53 ⟨1, by decide⟩).val (pathMidLeaf (pf i).path53 ⟨1, by decide⟩).val at hlink
        rw [hlink]; unfold childOwner
        have hw2 : ftsRowWidth 2 = 512 := rfl
        have h1o : (pathMidOwner (pf i).path53 ⟨1, by decide⟩).val = (w0 i).val * 8 + (l0 i).val := by
          have h0 := hpf_d i; simp only [pathMidOwner, ftsRowWidth, pathToDigits, ePathF] at h0 ⊢
          have hd0 := congrArg (fun x => (x.1 0).val) h0
          have hd1 := congrArg (fun x => (x.1 1).val) h0
          have hlt53 : (pf i).path53.toNat < 2 ^ 53 := (pf i).path53.isLt
          have hdiv : (pf i).path53.toNat / 2 ^ 50 = ((pf i).path53.toNat / 2 ^ 47) / 8 := by
            rw [Nat.div_div_eq_div_mul]; rfl
          simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.reduceSub,
            Equiv.coe_fn_symm_mk, Nat.one_ne_zero, ↓reduceDIte] at hd0 hd1 ⊢
          rw [hdiv] at hd0; omega
        have hl : (pathMidLeaf (pf i).path53 ⟨1, by decide⟩).val = (l1 i).val := congrArg Fin.val (hlf1_p i)
        rw [hw2, h1o, hl]; omega
      have h2 : childOwner 1 (pathMidOwner tg.path53 ⟨1, by decide⟩).val lf.val =
          (td 0).val * 64 + (td 1).val * 8 + lf.val := by
        unfold childOwner
        have hw2 : ftsRowWidth 2 = 512 := rfl
        have h1o : (pathMidOwner tg.path53 ⟨1, by decide⟩).val = (td 0).val * 8 + (td 1).val := by
          have h0 := htg_d; simp only [pathMidOwner, ftsRowWidth, pathToDigits] at h0 ⊢
          have hd0 := congrArg (fun x => (x.1 0).val) h0
          have hd1 := congrArg (fun x => (x.1 1).val) h0
          have hlt53 : tg.path53.toNat < 2 ^ 53 := tg.path53.isLt
          have hdiv : tg.path53.toNat / 2 ^ 50 = (tg.path53.toNat / 2 ^ 47) / 8 := by
            rw [Nat.div_div_eq_div_mul]; rfl
          simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.sub_zero, Nat.reduceSub] at hd0 hd1 ⊢
          rw [hdiv] at hd0; omega
        rw [hw2, h1o]; omega
      rw [h1, h2]; simp only [Fin.ext_iff]; omega
    constructor
    · rintro (hext | ⟨i, hi, hle⟩ | ⟨i, hi, hloc⟩)
      · left; intro lf hsib
        have hdiv := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf tg.path53 ⟨1, by decide⟩)).mpr hsib
        rw [hlf1_t] at hdiv
        obtain ⟨i, hi, hdl⟩ := hext lf hdiv
        have hi1 := (Finset.mem_sdiff.mp hi).1
        have hw0 : w0 i = td 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
        have hl0 : l0 i = td 1 := (Finset.mem_filter.mp hi1).2
        exact ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hchild1 i lf).mpr ⟨hw0, hl0, hdl⟩⟩
      · right
        have hi1 := (Finset.mem_filter.mp hi).1
        have hw0 : w0 i = td 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
        have hl0 : l0 i = td 1 := (Finset.mem_filter.mp hi1).2
        have hl1 : l1 i = td 2 := (Finset.mem_filter.mp hi).2
        refine ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown1 i).mpr ⟨hw0, hl0⟩, Or.inr ⟨by rw [hlf1_p, hlf1_t, hl1], ?_⟩⟩
        rw [hmr1_p, hmr1_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40]; exact hle
      · right
        have hi1 := (Finset.mem_sdiff.mp hi).1
        have hw0 : w0 i = td 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
        have hl0 : l0 i = td 1 := (Finset.mem_filter.mp hi1).2
        refine ⟨pf i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hown1 i).mpr ⟨hw0, hl0⟩, ?_⟩
        rw [hlf1_p, hlf1_t]
        rcases hloc with hdiv | ⟨hsh, hle⟩
        · exact Or.inl ((divergesAt3_iff_siblingIdx j _ _).mp hdiv)
        · exact Or.inr ⟨by simpa [sharesPrefix3, show 3 - (j.val + 1) = 2 - j.val by omega] using hsh,
            by rw [hmr1_p, hmr1_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40]; exact hle⟩
    · rintro (hext | ⟨p, hp, hown, hloc⟩)
      · left; intro lf hdiv
        have hne : lf ≠ td 2 := fun h => hdiv.2 (by rw [h]; rfl)
        have hsib := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf tg.path53 ⟨1, by decide⟩)).mp (hlf1_t.symm ▸ hdiv)
        obtain ⟨p, hp, hown2⟩ := hext lf hsib
        rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        obtain ⟨hw0, hl0, hl1⟩ := (hchild1 i lf).mp hown2
        exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, hl0⟩,
          fun h => hne (hl1.symm.trans (Finset.mem_filter.mp h).2)⟩, hl1⟩
      · rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        obtain ⟨hw0, hl0⟩ := (hown1 i).mp hown
        by_cases hl1 : l1 i = td 2
        · right; left
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, hl0⟩, hl1⟩, ?_⟩
          rw [hlf1_p, hlf1_t, hl1] at hloc
          rcases hloc with hsib | ⟨_, hle⟩
          · exact absurd hsib.symm (siblingIdx_ne_self _)
          · rw [hmr1_p, hmr1_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40] at hle; exact hle
        · right; right
          refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, hl0⟩,
            fun h => hl1 (Finset.mem_filter.mp h).2⟩, ?_⟩
          rw [hlf1_p, hlf1_t] at hloc
          rcases hloc with hsib | ⟨hsh, hle⟩
          · exact Or.inl ((divergesAt3_iff_siblingIdx j _ _).mpr hsib)
          · exact Or.inr ⟨by simpa [sharesPrefix3, show 3 - (j.val + 1) = 2 - j.val by omega] using hsh,
              by rw [hmr1_p, hmr1_t, ← midDigit_eq_decodeMidCw40, ← midDigit_eq_decodeMidCw40] at hle; exact hle⟩
  dsimp only
  rw [hrow0, hrow1, h14]
  unfold bodyDirectCovered
  constructor
  · rintro ⟨hterm, hall⟩
    exact ⟨hall ⟨0, by decide⟩, hall ⟨1, by decide⟩, hterm, fun s _ => hall s⟩
  · rintro ⟨h0, h1, hterm, hge2⟩
    refine ⟨hterm, fun s => ?_⟩
    match s with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨k + 2, hk⟩ => exact hge2 ⟨k + 2, hk⟩ (by dsimp; omega)

private theorem h15_sum_aux (q : Nat) (td : Fin 17 → Fin 8) (tx : Fin 4) :
    ∀ (w0 l0 : Fin q → Fin 8),
    let M0 := Finset.univ.filter fun i : Fin q => w0 i = td 0
    let R0 := Finset.univ \ M0
    let V0 := M0.filter fun i => l0 i = td 1
    let B0 := R0.filter fun i => l0 i = td 1
    (∑ tw1 : Fin 40, ∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60,
     ∑ l1 : Fin q → Fin 8, ∑ lt : Fin 14 → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
     ∑ r1 : Fin q → Fin 40, ∑ rt : Fin 14 → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
      if (∀ j : Fin 3,
          (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
          (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
          (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
            (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))) ∧
         tailDirectOk 14 le_rfl td tx
          (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
          ttr (V0.filter fun i => l1 i = td 2) (B0.filter fun i => l1 i = td 2)
          (((M0 \ V0) ∪ (R0 \ B0)).filter fun i => l1 i = td 2)
          ((V0 \ (V0.filter fun i => l1 i = td 2)) ∪ (B0 \ (B0.filter fun i => l1 i = td 2)) ∪
            (((M0 \ V0) ∪ (R0 \ B0)) \ (((M0 \ V0) ∪ (R0 \ B0)).filter fun i => l1 i = td 2)))
          lt px rt ptr
      then (1 : ℚ) else 0) =
    ((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
      ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q *
        exact3DRow1 ((M0.card - V0.card) + (R0.card - B0.card)) B0.card V0.card) := by
  classical
  intro w0 l0
  dsimp only
  set M0 := Finset.univ.filter fun i : Fin q => w0 i = td 0
  set R0 := Finset.univ \ M0
  set V0 := M0.filter fun i => l0 i = td 1
  set B0 := R0.filter fun i => l0 i = td 1
  set Rem1 := (M0 \ V0) ∪ (R0 \ B0)
  have hdisj_M0R0 : Disjoint M0 R0 := Finset.disjoint_sdiff
  have hdisj_V0B0 : Disjoint V0 B0 := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_M0R0
  have hdisj_V0R1 : Disjoint V0 Rem1 := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_sdiff, Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_M0R0⟩
  have hdisj_B0R1 : Disjoint B0 Rem1 := Finset.disjoint_union_right.mpr
    ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_M0R0.symm, Finset.disjoint_sdiff⟩
  have huniv1 : V0 ∪ B0 ∪ Rem1 = Finset.univ := by
    ext i; simp only [V0, B0, Rem1, R0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, iff_true, true_and]
    by_cases h0 : w0 i = td 0 <;> by_cases h1 : l0 i = td 1 <;> tauto
  have hcard_R1 : Rem1.card = (M0.card - V0.card) + (R0.card - B0.card) := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_M0R0),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  -- Reorder `(l1, tw1, r1)` outside `(tmrT, ttr, lt, px, rt, ptr)`, apply `avg_tailDirectOk_eq 14`,
  -- then apply `avg_fin_fiber_eq_avgQ` on `(V0, B0, Rem1)` + `local_mid_avg_eq` with `E = ∅`!
  have h14_val : ∀ l1 : Fin q → Fin 8,
      (∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60, ∑ lt : Fin 14 → Fin q → Fin 8,
       ∑ px : Fin q → Fin 4, ∑ rt : Fin 14 → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
        if tailDirectOk 14 le_rfl td tx
            (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
            ttr (V0.filter fun i => l1 i = td 2) (B0.filter fun i => l1 i = td 2)
            (Rem1.filter fun i => l1 i = td 2)
            ((V0 \ (V0.filter fun i => l1 i = td 2)) ∪ (B0 \ (B0.filter fun i => l1 i = td 2)) ∪
              (Rem1 \ (Rem1.filter fun i => l1 i = td 2)))
            lt px rt ptr
        then (1 : ℚ) else 0) =
      ((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
        exact3DState 14
          ((V0.card - (V0.filter fun i => l1 i = td 2).card) +
           (B0.card - (B0.filter fun i => l1 i = td 2).card) +
           (Rem1.card - (Rem1.filter fun i => l1 i = td 2).card))
          (Rem1.filter fun i => l1 i = td 2).card
          (B0.filter fun i => l1 i = td 2).card
          (V0.filter fun i => l1 i = td 2).card := by
    intro l1
    set V1 := V0.filter fun i => l1 i = td 2
    set B1 := B0.filter fun i => l1 i = td 2
    set B2 := Rem1.filter fun i => l1 i = td 2
    have hR2 : ((V0 \ V1) ∪ (B0 \ B1) ∪ (Rem1 \ B2)).card =
        (V0.card - V1.card) + (B0.card - B1.card) + (Rem1.card - B2.card) := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_V0R1,
             Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_B0R1⟩),
          Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_V0B0),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have h14' := avg_tailDirectOk_eq 14 le_rfl td tx V1 B1 B2 ((V0 \ V1) ∪ (B0 \ B1) ∪ (Rem1 \ B2))
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_V0B0)
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_V0R1)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_sdiff, Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_V0B0⟩,
        Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_V0R1⟩)
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_B0R1)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_V0B0.symm, Finset.disjoint_sdiff⟩,
        Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_B0R1⟩)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_V0R1.symm,
         Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdisj_B0R1.symm⟩,
        Finset.disjoint_sdiff⟩)
      (by
        ext i; simp only [V1, B1, B2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, iff_true]
        have hi : i ∈ V0 ∪ B0 ∪ Rem1 := by rw [huniv1]; exact Finset.mem_univ i
        simp only [Finset.mem_union] at hi; by_cases hl1 : l1 i = td 2 <;> tauto)
    rw [hR2] at h14'
    have hpos : (0 : ℚ) < (40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q := by positivity
    rw [← h14', ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  -- Factor the 3-block partition `(V0, B0, Rem1)` on `l1` and evaluate row 1 via `local_mid_avg_eq` (`E = ∅`)!
  let e3 : (Fin q → Fin 8) ≃ (V0 → Fin 8) × (B0 → Fin 8) × (Rem1 → Fin 8) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1, fun i => f i.1)
      invFun := fun ⟨a, b, c⟩ i =>
        if h1 : i ∈ V0 then a ⟨i, h1⟩
        else if h2 : i ∈ B0 then b ⟨i, h2⟩
        else c ⟨i, by
          have hi : i ∈ V0 ∪ B0 ∪ Rem1 := by rw [huniv1]; exact Finset.mem_univ i
          simp only [Finset.mem_union] at hi; tauto⟩
      left_inv := fun f => funext fun i => by
        by_cases h1 : i ∈ V0; · simp [h1]
        by_cases h2 : i ∈ B0; · simp [h1, h2]
        simp [h1, h2]
      right_inv := fun ⟨a, b, c⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (Prod.ext (funext fun ⟨i, hi⟩ => by simp [Finset.disjoint_right.mp hdisj_V0B0 hi, hi])
          (funext fun ⟨i, hi⟩ => by
            simp [Finset.disjoint_right.mp hdisj_V0R1 hi, Finset.disjoint_right.mp hdisj_B0R1 hi])) }
  let eR1 : (Fin q → Fin 40) ≃ (V0 → Fin 40) × ((Finset.univ \ V0 : Finset (Fin q)) → Fin 40) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1)
      invFun := fun p i => if h : i ∈ V0 then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun f => funext fun i => by by_cases h : i ∈ V0 <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  -- Reorder `(l1, tw1, r1)` outside the `14`-row tail, substitute `h14_val`, and evaluate via `avg_fin_fiber_eq_avgQ`!
  have hstep_15 :
      (∑ tw1 : Fin 40, ∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60,
       ∑ l1 : Fin q → Fin 8, ∑ lt : Fin 14 → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
       ∑ r1 : Fin q → Fin 40, ∑ rt : Fin 14 → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
        if (∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
            (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
            (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
              (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))) ∧
           tailDirectOk 14 le_rfl td tx
            (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
            ttr (V0.filter fun i => l1 i = td 2) (B0.filter fun i => l1 i = td 2)
            (Rem1.filter fun i => l1 i = td 2)
            ((V0 \ (V0.filter fun i => l1 i = td 2)) ∪ (B0 \ (B0.filter fun i => l1 i = td 2)) ∪
              (Rem1 \ (Rem1.filter fun i => l1 i = td 2)))
            lt px rt ptr
        then (1 : ℚ) else 0) =
      ((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
      ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q *
        (((8 : ℚ) ^ V0.card)⁻¹ * ∑ fV : V0 → Fin 8,
         ((8 : ℚ) ^ B0.card)⁻¹ * ∑ fB : B0 → Fin 8,
         ((8 : ℚ) ^ Rem1.card)⁻¹ * ∑ fR : Rem1 → Fin 8,
          let V1 := V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2
          let B1 := B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2
          let B2 := Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2
          (((40 : ℚ) * (40 : ℚ) ^ V0.card)⁻¹ *
            ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1), fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                  (∃ i : V1, midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                  (∃ i : ↥(V0 \ V1), divergesAt3 j (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∨
                    (sharesPrefix3 (j.val + 1) (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∧
                     midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
              then (1 : ℚ) else 0) *
          exact3DState 14 ((V0.card - V1.card) + (B0.card - B1.card) + (Rem1.card - B2.card)) B2.card B1.card V1.card)) := by
    -- Pull `l1` out, then `r1`, factor `if H ∧ T` using `h14_val`, factor `eR1`, re-index `l1` via `e3`!
    have hcomm1 : ∀ (F : Fin 40 → (Fin 14 → Fin 40) → Fin 60 → (Fin q → Fin 8) →
        (Fin 14 → Fin q → Fin 8) → (Fin q → Fin 4) → (Fin q → Fin 40) →
        (Fin 14 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ),
      (∑ tw1, ∑ tmrT, ∑ ttr, ∑ l1, ∑ lt, ∑ px, ∑ r1, ∑ rt, ∑ ptr, F tw1 tmrT ttr l1 lt px r1 rt ptr) =
      (∑ l1, ∑ tw1, ∑ r1, ∑ tmrT, ∑ ttr, ∑ lt, ∑ px, ∑ rt, ∑ ptr, F tw1 tmrT ttr l1 lt px r1 rt ptr) := by
      intro F
      conv_lhs => arg 2; ext tw1; arg 2; ext tmrT; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext tw1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun tw1 _ => ?_
      conv_lhs => arg 2; ext tmrT; arg 2; ext ttr; arg 2; ext lt; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext tmrT; arg 2; ext ttr; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext tmrT; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hcomm1]
    have hinner_split : ∀ (l1 : Fin q → Fin 8) (tw1 : Fin 40) (r1 : Fin q → Fin 40),
        (∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60, ∑ lt : Fin 14 → Fin q → Fin 8,
         ∑ px : Fin q → Fin 4, ∑ rt : Fin 14 → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
          if (∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
              (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
              (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
                (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))) ∧
             tailDirectOk 14 le_rfl td tx
              (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
              ttr (V0.filter fun i => l1 i = td 2) (B0.filter fun i => l1 i = td 2)
              (Rem1.filter fun i => l1 i = td 2)
              ((V0 \ (V0.filter fun i => l1 i = td 2)) ∪ (B0 \ (B0.filter fun i => l1 i = td 2)) ∪
                (Rem1 \ (Rem1.filter fun i => l1 i = td 2)))
              lt px rt ptr
          then (1 : ℚ) else 0) =
        (if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
            (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
            (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
              (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))
         then (1 : ℚ) else 0) *
        (((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
          exact3DState 14
            ((V0.card - (V0.filter fun i => l1 i = td 2).card) +
             (B0.card - (B0.filter fun i => l1 i = td 2).card) +
             (Rem1.card - (Rem1.filter fun i => l1 i = td 2).card))
            (Rem1.filter fun i => l1 i = td 2).card
            (B0.filter fun i => l1 i = td 2).card
            (V0.filter fun i => l1 i = td 2).card) := by
      intro l1 tw1 r1
      by_cases hH : ∀ j : Fin 3,
          (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
          (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
          (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
            (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))
      · rw [if_pos hH, one_mul]
        have hrew : ∀ (tmrT : Fin 14 → Fin 40) (ttr : Fin 60) (lt : Fin 14 → Fin q → Fin 8)
            (px : Fin q → Fin 4) (rt : Fin 14 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
            (if (∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
                (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
                (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
                  (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))) ∧
               tailDirectOk 14 le_rfl td tx
                (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                ttr (V0.filter fun i => l1 i = td 2) (B0.filter fun i => l1 i = td 2)
                (Rem1.filter fun i => l1 i = td 2)
                ((V0 \ (V0.filter fun i => l1 i = td 2)) ∪ (B0 \ (B0.filter fun i => l1 i = td 2)) ∪
                  (Rem1 \ (Rem1.filter fun i => l1 i = td 2)))
                lt px rt ptr
            then (1 : ℚ) else 0) =
            (if tailDirectOk 14 le_rfl td tx
                (fun s => if h : 15 - s.val < 14 then tmrT ⟨13 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                ttr (V0.filter fun i => l1 i = td 2) (B0.filter fun i => l1 i = td 2)
                (Rem1.filter fun i => l1 i = td 2)
                ((V0 \ (V0.filter fun i => l1 i = td 2)) ∪ (B0 \ (B0.filter fun i => l1 i = td 2)) ∪
                  (Rem1 \ (Rem1.filter fun i => l1 i = td 2)))
                lt px rt ptr
            then (1 : ℚ) else 0) := fun _ _ _ _ _ _ => if_congr (and_iff_right hH) rfl rfl
        simp_rw [hrew]
        exact h14_val l1
      · rw [if_neg hH, zero_mul]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            if_neg (fun h => hH h.1)
    simp_rw [hinner_split, ← Finset.sum_mul]
    have hcard_V0c : (Finset.univ \ V0 : Finset (Fin q)).card = q - V0.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ V0), Finset.card_univ, Fintype.card_fin]
    have hq3 : V0.card + B0.card + Rem1.card = q := by
      have h1 : (V0 ∪ B0 ∪ Rem1).card = q := by rw [huniv1, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_V0R1, hdisj_B0R1⟩),
          Finset.card_union_of_disjoint hdisj_V0B0] at h1
      exact h1
    have hV0q : V0.card ≤ q := by omega
    have hpow40 : (40 : ℚ) ^ q = (40 : ℚ) ^ V0.card * (40 : ℚ) ^ (q - V0.card) := by
      rw [← pow_add, Nat.add_sub_of_le hV0q]
    have hpow8 : (8 : ℚ) ^ q = (8 : ℚ) ^ V0.card * (8 : ℚ) ^ B0.card * (8 : ℚ) ^ Rem1.card := by
      rw [← pow_add, ← pow_add, hq3]
    rw [← Equiv.sum_comp e3.symm]; simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun fV _ => Finset.sum_congr rfl fun fB _ => Finset.sum_congr rfl fun fR _ => ?_
    set l1 := e3.symm (fV, fB, fR)
    have hl1_V : ∀ i (hi : i ∈ V0), l1 i = fV ⟨i, hi⟩ := fun i hi => by simp [l1, e3, hi]
    have hl1_B : ∀ i (hi : i ∈ B0), l1 i = fB ⟨i, hi⟩ := fun i hi => by
      simp [l1, e3, Finset.disjoint_right.mp hdisj_V0B0 hi, hi]
    have hl1_R : ∀ i (hi : i ∈ Rem1), l1 i = fR ⟨i, hi⟩ := fun i hi => by
      simp [l1, e3, Finset.disjoint_right.mp hdisj_V0R1 hi, Finset.disjoint_right.mp hdisj_B0R1 hi]
    have hV1e : (V0.filter fun i => l1 i = td 2) = V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2 := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hl1_V i hi]⟩, fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hl1_V i hi]⟩⟩
    have hB1e : (B0.filter fun i => l1 i = td 2) = B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2 := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hl1_B i hi]⟩, fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hl1_B i hi]⟩⟩
    have hB2e : (Rem1.filter fun i => l1 i = td 2) = Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2 := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hl1_R i hi]⟩, fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hl1_R i hi]⟩⟩
    have hr1_eq : (∑ tw1 : Fin 40, ∑ r1 : Fin q → Fin 40,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
            (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit (r1 i) j) ∨
            (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
              (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit (r1 i) j))
        then (1 : ℚ) else 0) =
        (40 : ℚ) ^ (q - V0.card) *
        ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 2) →
                ∃ i : ↥(V0 \ (V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2)), fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
              (∃ i : V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2,
                midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
              (∃ i : ↥(V0 \ (V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2)),
                divergesAt3 j (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∨
                (sharesPrefix3 (j.val + 1) (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∧
                 midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tw1 _ => ?_
      rw [← Equiv.sum_comp eR1.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun pm _ => ?_
      have hconst : ∀ pC : (Finset.univ \ V0 : Finset (Fin q)) → Fin 40,
          (∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), l1 i = lf) ∨
            (∃ i ∈ V0.filter fun i => l1 i = td 2, midDigit tw1 j ≤ midDigit ((eR1.symm (pm, pC)) i) j) ∨
            (∃ i ∈ V0 \ (V0.filter fun i => l1 i = td 2), divergesAt3 j (l1 i) (td 2) ∨
              (sharesPrefix3 (j.val + 1) (l1 i) (td 2) ∧ midDigit tw1 j ≤ midDigit ((eR1.symm (pm, pC)) i) j))) ↔
          (∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) →
              ∃ i : ↥(V0 \ (V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2)), fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
            (∃ i : V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2,
              midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
            (∃ i : ↥(V0 \ (V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2)),
              divergesAt3 j (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∨
              (sharesPrefix3 (j.val + 1) (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∧
               midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))) := fun pC => by
        rw [hV1e]
        refine forall_congr' fun j => or_congr ?_ (or_congr ?_ ?_)
        · refine forall_congr' fun lf => imp_congr_right fun _ => ?_
          exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by rwa [← hl1_V i (Finset.mem_sdiff.mp hi).1]⟩,
                 fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by rwa [hl1_V i (Finset.mem_sdiff.mp hi).1]⟩⟩
        · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by simpa [eR1, (Finset.mem_filter.mp hi).1] using h⟩,
                 fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by simpa [eR1, (Finset.mem_filter.mp hi).1] using h⟩⟩
        · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by simpa [eR1, (Finset.mem_sdiff.mp hi).1, hl1_V i (Finset.mem_sdiff.mp hi).1] using h⟩,
                 fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by simpa [eR1, (Finset.mem_sdiff.mp hi).1, hl1_V i (Finset.mem_sdiff.mp hi).1] using h⟩⟩
      simp_rw [if_congr (hconst _) rfl rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe, hcard_V0c, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hr1_eq, hV1e, hB1e, hB2e, hpow40, hpow8]
    field_simp
    simp_rw [← Finset.sum_div]
    have hne : (40 : ℚ) * (40 : ℚ) ^ V0.card ≠ 0 := by positivity
    rw [show ∀ (S E : ℚ), 40 * E * 40 ^ V0.card * (S / (40 * 40 ^ V0.card)) =
        S * E * ((40 * 40 ^ V0.card) / (40 * 40 ^ V0.card)) from fun S E => by ring,
      div_self hne, mul_one]
  rw [hstep_15]; congr 3
  -- Now apply `avg_fin_fiber_eq_avgQ` on `V0`, `B0`, `Rem1` + `local_mid_avg_eq` (`E = ∅`)!
  rw [← hcard_R1]; unfold exact3DRow1
  apply avg_fin_fiber_eq_avgQ (by decide) V0 (td 2)
  intro V1 hV1
  have hV1sub : V1 ⊆ V0 := Finset.mem_powerset.mp hV1
  let eFV : {fV : V0 → Fin 8 // V0.filter (fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2) = V1} ≃
      ((V0 \ V1 : Finset (Fin q)) → OtherLeaf3 (td 2)) :=
    { toFun := fun ⟨fV, hfV⟩ ⟨i, hi⟩ =>
        ⟨fV ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
          (Finset.mem_sdiff.mp hi).2 (hfV ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
      invFun := fun ol =>
        ⟨fun ⟨i, hi⟩ => if h : i ∈ V1 then td 2 else (ol ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
         by ext i; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ V1; · exact h
              · rw [dif_neg h] at hv; exact absurd hv (ol _).2
            · intro h; exact ⟨hV1sub h, hV1sub h, by rw [dif_pos h]⟩⟩
      left_inv := fun ⟨fV, hfV⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
        dsimp only; by_cases h : i ∈ V1
        · rw [dif_pos h]; rw [← hfV] at h; exact (Finset.mem_filter.mp h).2.2.symm
        · rw [dif_neg h])
      right_inv := fun ol => funext fun ⟨i, hi⟩ => Subtype.ext (by
        dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
  -- Inner `(fB, fR)` averages equal `avgQ (1/8) B0.card fun b1 => avgQ (1/8) Rem1.card fun b2 => exact3DState 14 ...`
  have hBR : ∀ v1 : Nat,
      ((8 : ℚ) ^ B0.card)⁻¹ * ∑ fB : B0 → Fin 8,
      ((8 : ℚ) ^ Rem1.card)⁻¹ * ∑ fR : Rem1 → Fin 8,
        exact3DState 14 ((V0.card - v1) +
          (B0.card - (B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2).card) +
          (Rem1.card - (Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2).card))
          (Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2).card
          (B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2).card v1 =
      avgQ (1 / 8) B0.card fun b1 => avgQ (1 / 8) Rem1.card fun b2 =>
        exact3DState 14 ((V0.card - v1) + (B0.card - b1) + (Rem1.card - b2)) b2 b1 v1 := by
    intro v1
    have hR_in : ∀ b1 : Nat,
        ((8 : ℚ) ^ Rem1.card)⁻¹ * ∑ fR : Rem1 → Fin 8,
          exact3DState 14 ((V0.card - v1) + (B0.card - b1) +
            (Rem1.card - (Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2).card))
            (Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2).card b1 v1 =
        avgQ (1 / 8) Rem1.card fun b2 =>
          exact3DState 14 ((V0.card - v1) + (B0.card - b1) + (Rem1.card - b2)) b2 b1 v1 := by
      intro b1
      apply avg_fin_fiber_eq_avgQ (by decide) Rem1 (td 2)
      intro B2 hB2
      have hc : ∀ fR ∈ Finset.univ.filter (fun fR : Rem1 → Fin 8 => Rem1.filter (fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2) = B2),
          exact3DState 14 ((V0.card - v1) + (B0.card - b1) +
            (Rem1.card - (Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2).card))
            (Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2).card b1 v1 =
          exact3DState 14 ((V0.card - v1) + (B0.card - b1) + (Rem1.card - B2.card)) B2.card b1 v1 := by
        intro fR hfR; rw [(Finset.mem_filter.mp hfR).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; refine congrArg (· * _) ?_
      let eF : {fR : Rem1 → Fin 8 // Rem1.filter (fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2) = B2} ≃
          ((Rem1 \ B2 : Finset (Fin q)) → OtherLeaf3 (td 2)) :=
        { toFun := fun ⟨f, hf⟩ ⟨i, hi⟩ =>
            ⟨f ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
              (Finset.mem_sdiff.mp hi).2 (hf ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
          invFun := fun g =>
            ⟨fun ⟨i, hi⟩ => if h : i ∈ B2 then td 2 else (g ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
             by ext i; simp only [Finset.mem_filter]; constructor
                · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ B2; · exact h
                  · rw [dif_neg h] at hv; exact absurd hv (g _).2
                · intro h; exact ⟨Finset.mem_powerset.mp hB2 h, Finset.mem_powerset.mp hB2 h, by rw [dif_pos h]⟩⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
            dsimp only; by_cases h : i ∈ B2
            · rw [dif_pos h]; rw [← hf] at h; exact (Finset.mem_filter.mp h).2.2.symm
            · rw [dif_neg h])
          right_inv := fun g => funext fun ⟨i, hi⟩ => Subtype.ext (by
            dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
      have := Fintype.card_congr eF
      simp only [Fintype.card_coe, Fintype.card_fun, card_otherLeaf3,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB2)] at this
      rw [← Fintype.card_subtype, this]; norm_num
    simp_rw [hR_in]
    apply avg_fin_fiber_eq_avgQ (by decide) B0 (td 2)
    intro B1 hB1
    have hc : ∀ fB ∈ Finset.univ.filter (fun fB : B0 → Fin 8 => B0.filter (fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2) = B1),
        (avgQ (1 / 8) Rem1.card fun b2 =>
          exact3DState 14 ((V0.card - v1) + (B0.card - (B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2).card) + (Rem1.card - b2))
            b2 (B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2).card v1) =
        (avgQ (1 / 8) Rem1.card fun b2 =>
          exact3DState 14 ((V0.card - v1) + (B0.card - B1.card) + (Rem1.card - b2)) b2 B1.card v1) := by
      intro fB hfB; rw [(Finset.mem_filter.mp hfB).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; congr 1
    let eF : {fB : B0 → Fin 8 // B0.filter (fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2) = B1} ≃
        ((B0 \ B1 : Finset (Fin q)) → OtherLeaf3 (td 2)) :=
      { toFun := fun ⟨f, hf⟩ ⟨i, hi⟩ =>
          ⟨f ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
            (Finset.mem_sdiff.mp hi).2 (hf ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
        invFun := fun g =>
          ⟨fun ⟨i, hi⟩ => if h : i ∈ B1 then td 2 else (g ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
           by ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ B1; · exact h
                · rw [dif_neg h] at hv; exact absurd hv (g _).2
              · intro h; exact ⟨Finset.mem_powerset.mp hB1 h, Finset.mem_powerset.mp hB1 h, by rw [dif_pos h]⟩⟩
        left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
          dsimp only; by_cases h : i ∈ B1
          · rw [dif_pos h]; rw [← hf] at h; exact (Finset.mem_filter.mp h).2.2.symm
          · rw [dif_neg h])
        right_inv := fun g => funext fun ⟨i, hi⟩ => Subtype.ext (by
          dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
    have := Fintype.card_congr eF
    simp only [Fintype.card_coe, Fintype.card_fun, card_otherLeaf3,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB1)] at this
    rw [← Fintype.card_subtype, this]; norm_num
  -- Pull `hBR V1.card` out of the `fV` fiber sum and close via `local_mid_avg_eq (E = ∅)`!
  have hfibV : ∀ fV ∈ Finset.univ.filter (fun fV : V0 → Fin 8 => V0.filter (fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2) = V1),
      (((8 : ℚ) ^ B0.card)⁻¹ * ∑ fB : B0 → Fin 8, ((8 : ℚ) ^ Rem1.card)⁻¹ * ∑ fR : Rem1 → Fin 8,
        let V1' := V0.filter fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2
        let B1 := B0.filter fun i => ∃ hi : i ∈ B0, fB ⟨i, hi⟩ = td 2
        let B2 := Rem1.filter fun i => ∃ hi : i ∈ Rem1, fR ⟨i, hi⟩ = td 2
        (((40 : ℚ) * (40 : ℚ) ^ V0.card)⁻¹ *
          ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1'), fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                (∃ i : V1', midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                (∃ i : ↥(V0 \ V1'), divergesAt3 j (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∨
                  (sharesPrefix3 (j.val + 1) (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∧
                   midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
        exact3DState 14 ((V0.card - V1'.card) + (B0.card - B1.card) + (Rem1.card - B2.card)) B2.card B1.card V1'.card) =
      (((40 : ℚ) * (40 : ℚ) ^ V0.card)⁻¹ *
        ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1), fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
              (∃ i : V1, midDigit tw1 j ≤ midDigit (pm ⟨i.1, hV1sub i.2⟩) j) ∨
              (∃ i : ↥(V0 \ V1), divergesAt3 j (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∨
                (sharesPrefix3 (j.val + 1) (fV ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∧
                 midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0) *
      (avgQ (1 / 8) B0.card fun b1 => avgQ (1 / 8) Rem1.card fun b2 =>
        exact3DState 14 ((V0.card - V1.card) + (B0.card - b1) + (Rem1.card - b2)) b2 b1 V1.card) := by
    intro fV hfV
    have hV1' := (Finset.mem_filter.mp hfV).2
    rw [← hBR V1.card]
    dsimp only
    simp_rw [← Finset.mul_sum]
    simp_rw [mul_left_comm ((8 : ℚ) ^ Rem1.card)⁻¹]
    rw [mul_left_comm]
    refine congrArg₂ (· * ·) ?_ (by simp only [hV1'])
    refine congrArg _ (Finset.sum_congr rfl fun tw1 _ => Finset.sum_congr rfl fun pm _ => if_congr ?_ rfl rfl)
    refine forall_congr' fun j => or_congr ?_ (or_congr ?_ ?_)
    · refine forall_congr' fun lf => imp_congr_right fun _ => ?_
      exact ⟨fun ⟨i, h⟩ => ⟨⟨i.1, hV1' ▸ i.2⟩, h⟩, fun ⟨i, h⟩ => ⟨⟨i.1, hV1'.symm ▸ i.2⟩, h⟩⟩
    · exact ⟨fun ⟨i, h⟩ => ⟨⟨i.1, hV1' ▸ i.2⟩, h⟩, fun ⟨i, h⟩ => ⟨⟨i.1, hV1'.symm ▸ i.2⟩, h⟩⟩
    · exact ⟨fun ⟨i, h⟩ => ⟨⟨i.1, hV1' ▸ i.2⟩, h⟩, fun ⟨i, h⟩ => ⟨⟨i.1, hV1'.symm ▸ i.2⟩, h⟩⟩
  rw [Finset.sum_congr rfl hfibV, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_coe_sort]
  have hlm0 := local_mid_avg_eq (td 2) V0 V1 ∅ hV1sub (Finset.disjoint_empty_right V0)
  simp only [Finset.card_empty, pow_zero, mul_one, Fintype.sum_unique, IsEmpty.exists_iff, or_false] at hlm0
  let eSub : ↥(Finset.univ.filter fun fV : V0 → Fin 8 => V0.filter (fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2) = V1) ≃
      {fV : V0 → Fin 8 // V0.filter (fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2) = V1} :=
    { toFun := fun ⟨f, h⟩ => ⟨f, (Finset.mem_filter.mp h).2⟩
      invFun := fun ⟨f, h⟩ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_ol : (∑ fV : ↥(Finset.univ.filter fun fV : V0 → Fin 8 => V0.filter (fun i => ∃ hi : i ∈ V0, fV ⟨i, hi⟩ = td 2) = V1),
      ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1), fV.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
            (∃ i : V1, midDigit tw1 j ≤ midDigit (pm ⟨i.1, hV1sub i.2⟩) j) ∨
            (∃ i : ↥(V0 \ V1), divergesAt3 j (fV.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∨
              (sharesPrefix3 (j.val + 1) (fV.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 2) ∧
               midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0) =
      ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40, ∑ ol : ↥(V0 \ V1) → OtherLeaf3 (td 2),
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1), (ol i).1 = lf) ∨
            (∃ i : V1, midDigit tw1 j ≤ midDigit (pm ⟨i.1, hV1sub i.2⟩) j) ∨
            (∃ i : ↥(V0 \ V1), divergesAt3 j (ol i).1 (td 2) ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 (td 2) ∧
               midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0 := by
    trans (∑ ol : ↥(V0 \ V1) → OtherLeaf3 (td 2), ∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1), (ol i).1 = lf) ∨
            (∃ i : V1, midDigit tw1 j ≤ midDigit (pm ⟨i.1, hV1sub i.2⟩) j) ∨
            (∃ i : ↥(V0 \ V1), divergesAt3 j (ol i).1 (td 2) ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 (td 2) ∧
               midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0)
    · exact Fintype.sum_equiv (eSub.trans eFV) _ _ fun _ => rfl
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun tw1 _ => Finset.sum_comm
  rw [hsum_ol]
  have hcoef : ((40 : ℚ) * (40 : ℚ) ^ V0.card)⁻¹ *
      (∑ tw1 : Fin 40, ∑ pm : V0 → Fin 40, ∑ ol : ↥(V0 \ V1) → OtherLeaf3 (td 2),
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 2) → ∃ i : ↥(V0 \ V1), (ol i).1 = lf) ∨
            (∃ i : V1, midDigit tw1 j ≤ midDigit (pm ⟨i.1, hV1sub i.2⟩) j) ∨
            (∃ i : ↥(V0 \ V1), divergesAt3 j (ol i).1 (td 2) ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 (td 2) ∧
               midDigit tw1 j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0) =
      ((8 - 1 : Nat) : ℚ) ^ (V0.card - V1.card) * probMidCov 0 V0.card V1.card 0 := by
    rw [← hlm0]; norm_num; field_simp
  rw [hcoef, mul_assoc]

private theorem hpull_w0_aux (q : Nat) (td : Fin 17 → Fin 8) :
    ((40 : ℚ) ^ 16 * 60 * (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q)⁻¹ *
    (((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
     (∑ w0 : Fin q → Fin 8,
      let M0 := Finset.univ.filter fun i : Fin q => w0 i = td 0
      let R0 := Finset.univ \ M0
      ∑ l0 : Fin q → Fin 8,
        let V0 := M0.filter fun i => l0 i = td 1
        let B0 := R0.filter fun i => l0 i = td 1
        ((40 : ℚ) ^ (q - M0.card) *
          ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
                (∃ (i : Fin q) (hi : i ∈ V0), midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                (∃ (i : Fin q) (hi : i ∈ M0 \ V0), divergesAt3 j (l0 i) (td 1) ∨
                  (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
            then (1 : ℚ) else 0) *
        ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q *
          exact3DRow1 ((M0.card - V0.card) + (R0.card - B0.card)) B0.card V0.card))) =
    ((8 : ℚ) ^ (Finset.univ : Finset (Fin q)).card)⁻¹ *
    ∑ w0 : ↥(Finset.univ : Finset (Fin q)) → Fin 8,
      let M0 := Finset.univ.filter fun i : Fin q => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0
      let R0 := Finset.univ \ M0
      avgQ (1 / 8) M0.card fun v0 =>
        probMidCov 0 M0.card v0 0 * avgQ (1 / 8) (q - M0.card) fun b0 =>
          exact3DRow1 ((M0.card - v0) + ((q - M0.card) - b0)) b0 v0 := by
  classical
  have hcard_u : (Finset.univ : Finset (Fin q)).card = q := by simp
  rw [hcard_u]
  let eU : (Fin q → Fin 8) ≃ (↥(Finset.univ : Finset (Fin q)) → Fin 8) :=
    { toFun := fun f ⟨i, _⟩ => f i
      invFun := fun g i => g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eU.symm]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w0 _ => ?_
  set M0 := Finset.univ.filter fun i : Fin q => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0
  set R0 := Finset.univ \ M0
  have hM0_eq : (Finset.univ.filter fun i : Fin q => eU.symm w0 i = td 0) = M0 := by
    ext i; simp [M0, eU]
  have hR0_card : R0.card = q - M0.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M0), Finset.card_univ, Fintype.card_fin]
  have hM0q : M0.card ≤ q := by simpa using Finset.card_le_univ M0
  let e2 : (Fin q → Fin 8) ≃ (M0 → Fin 8) × (R0 → Fin 8) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1)
      invFun := fun ⟨a, b⟩ i => if h : i ∈ M0 then a ⟨i, h⟩ else b ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun f => funext fun i => by by_cases h : i ∈ M0 <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  rw [hM0_eq]
  dsimp only
  rw [show (Finset.univ \ M0 : Finset (Fin q)) = R0 from rfl, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
  -- Simplify the giant rational scaling factor to `((8)^q)⁻¹ * ((8)^M0.card)⁻¹ * ((8)^R0.card)⁻¹ * ((40 * 40^M0.card)⁻¹)`!
  have hscale0 :
      ((40 : ℚ) ^ 16 * 60 * (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q)⁻¹ *
      ((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
      (40 : ℚ) ^ (q - M0.card) * ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q) =
      ((8 : ℚ) ^ q)⁻¹ * ((8 : ℚ) ^ M0.card)⁻¹ * ((8 : ℚ) ^ R0.card)⁻¹ * ((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ := by
    have hpow8 : (8 : ℚ) ^ q = (8 : ℚ) ^ M0.card * (8 : ℚ) ^ R0.card := by
      rw [hR0_card, ← pow_add, Nat.add_sub_of_le hM0q]
    have hpow40 : (40 : ℚ) ^ q = (40 : ℚ) ^ M0.card * (40 : ℚ) ^ (q - M0.card) := by
      rw [← pow_add, Nat.add_sub_of_le hM0q]
    have h17 : (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q =
        ((8 : ℚ) ^ q) ^ 17 * ((4 * 60 : ℚ) ^ q) * ((40 : ℚ) ^ q) ^ 16 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 17 q, mul_comm 16 q,
          pow_mul, pow_mul]; ring
    have h14 : ((8 * 40 : ℚ) ^ q) ^ 14 = ((8 : ℚ) ^ q) ^ 14 * ((40 : ℚ) ^ q) ^ 14 := by
      rw [mul_pow, mul_pow]
    rw [h17, h14]
    have h17s : ((8 : ℚ) ^ q) ^ 17 = ((8 : ℚ) ^ q) ^ 14 * (8 : ℚ) ^ q * (8 : ℚ) ^ q * (8 : ℚ) ^ q := by ring
    have h16s : ((40 : ℚ) ^ q) ^ 16 = ((40 : ℚ) ^ q) ^ 14 * (40 : ℚ) ^ q * (40 : ℚ) ^ q := by ring
    have h40_16 : (40 : ℚ) ^ 16 = (40 : ℚ) ^ 14 * 40 * 40 := by ring
    rw [h17s, h16s, h40_16, hpow8, hpow40]
    field_simp
  have hterm0 : ∀ (fM : M0 → Fin 8) (fR : R0 → Fin 8),
      ((40 : ℚ) ^ 16 * 60 * (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q)⁻¹ *
      ((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
      (((40 : ℚ) ^ (q - M0.card) *
        ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ (M0.filter fun i => e2.symm (fM, fR) i = td 1), e2.symm (fM, fR) i = lf) ∨
              (∃ (i : Fin q) (hi : i ∈ M0.filter fun i => e2.symm (fM, fR) i = td 1), midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
              (∃ (i : Fin q) (hi : i ∈ M0 \ (M0.filter fun i => e2.symm (fM, fR) i = td 1)), divergesAt3 j (e2.symm (fM, fR) i) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (e2.symm (fM, fR) i) (td 1) ∧ midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
          then (1 : ℚ) else 0) *
       ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q *
        exact3DRow1 ((M0.card - (M0.filter fun i => e2.symm (fM, fR) i = td 1).card) +
          (R0.card - (R0.filter fun i => e2.symm (fM, fR) i = td 1).card))
          (R0.filter fun i => e2.symm (fM, fR) i = td 1).card
          (M0.filter fun i => e2.symm (fM, fR) i = td 1).card)) =
      ((8 : ℚ) ^ q)⁻¹ *
      (((8 : ℚ) ^ M0.card)⁻¹ * (((8 : ℚ) ^ R0.card)⁻¹ *
        ((((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ *
          ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf (td 1) →
                  ∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                (∃ i : M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1,
                  midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                (∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)),
                  divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∨
                  (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∧
                   midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
         exact3DRow1 ((M0.card - (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1).card) +
           ((q - M0.card) - (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card))
           (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card
           (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1).card))) := by
    intro fM fR
    have hV0e : (M0.filter fun i => e2.symm (fM, fR) i = td 1) = M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1 := by
      ext i; simp only [Finset.mem_filter, e2, Equiv.coe_fn_symm_mk]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [dif_pos hi] at h⟩,
             fun ⟨hi, _, h⟩ => ⟨hi, by rwa [dif_pos hi]⟩⟩
    have hB0e : (R0.filter fun i => e2.symm (fM, fR) i = td 1) = R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1 := by
      ext i; simp only [Finset.mem_filter, e2, Equiv.coe_fn_symm_mk]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [dif_neg (Finset.mem_sdiff.mp hi).2] at h⟩,
             fun ⟨hi, _, h⟩ => ⟨hi, by rwa [dif_neg (Finset.mem_sdiff.mp hi).2]⟩⟩
    have hsum_c : (∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ (M0.filter fun i => e2.symm (fM, fR) i = td 1), e2.symm (fM, fR) i = lf) ∨
            (∃ (i : Fin q) (hi : i ∈ M0.filter fun i => e2.symm (fM, fR) i = td 1), midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
            (∃ (i : Fin q) (hi : i ∈ M0 \ (M0.filter fun i => e2.symm (fM, fR) i = td 1)), divergesAt3 j (e2.symm (fM, fR) i) (td 1) ∨
              (sharesPrefix3 (j.val + 1) (e2.symm (fM, fR) i) (td 1) ∧ midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
        then (1 : ℚ) else 0) =
        ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) →
                ∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
              (∃ i : M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1,
                midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
              (∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)),
                divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∧
                 midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun tw0 _ => Finset.sum_congr rfl fun pm0 _ => if_congr ?_ rfl rfl
      refine forall_congr' fun j => or_congr ?_ (or_congr ?_ ?_)
      · refine forall_congr' fun lf => imp_congr_right fun _ => ?_
        exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hV0e ▸ hi⟩, by simpa [e2, (Finset.mem_sdiff.mp hi).1] using h⟩,
               fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hV0e.symm ▸ hi, by simpa [e2, (Finset.mem_sdiff.mp hi).1] using h⟩⟩
      · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hV0e ▸ hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hV0e.symm ▸ hi, h⟩⟩
      · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hV0e ▸ hi⟩, by simpa [e2, (Finset.mem_sdiff.mp hi).1] using h⟩,
               fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hV0e.symm ▸ hi, by simpa [e2, (Finset.mem_sdiff.mp hi).1] using h⟩⟩
    rw [hsum_c, hV0e, hB0e, hR0_card]
    have hrearr : ∀ (a b c d s e : ℚ), a * b * ((c * s) * (d * e)) = (a * b * c * d) * s * e :=
      fun _ _ _ _ _ _ => by ring
    rw [hrearr, hscale0, hR0_card]; ring
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun fM _ => (Finset.mul_sum _ _ _).trans
    (Finset.sum_congr rfl fun fR _ => hterm0 fM fR)).trans ?_
  refine (Finset.sum_congr rfl fun fM _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  -- Apply `avg_fin_fiber_eq_avgQ` on `M0` (outer) and `R0` (inner) + `local_mid_avg_eq` (`E = ∅`)!
  have hinner_R0 : ∀ v0 : Nat,
      ((8 : ℚ) ^ R0.card)⁻¹ * ∑ fR : R0 → Fin 8,
        exact3DRow1 ((M0.card - v0) + ((q - M0.card) - (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card))
          (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card v0 =
      avgQ (1 / 8) (q - M0.card) fun b0 => exact3DRow1 ((M0.card - v0) + ((q - M0.card) - b0)) b0 v0 := by
    intro v0
    rw [← hR0_card]
    apply avg_fin_fiber_eq_avgQ (by decide) R0 (td 1)
    intro B0 hB0
    have hc : ∀ fR ∈ Finset.univ.filter (fun fR : R0 → Fin 8 => R0.filter (fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1) = B0),
        exact3DRow1 ((M0.card - v0) + (R0.card - (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card))
          (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card v0 =
        exact3DRow1 ((M0.card - v0) + (R0.card - B0.card)) B0.card v0 := by
      intro fR hfR; rw [(Finset.mem_filter.mp hfR).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; congr 1
    let eF : {fR : R0 → Fin 8 // R0.filter (fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1) = B0} ≃
        ((R0 \ B0 : Finset (Fin q)) → OtherLeaf3 (td 1)) :=
      { toFun := fun ⟨f, hf⟩ ⟨i, hi⟩ =>
          ⟨f ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
            (Finset.mem_sdiff.mp hi).2 (hf ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
        invFun := fun g =>
          ⟨fun ⟨i, hi⟩ => if h : i ∈ B0 then td 1 else (g ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
           by ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ B0; · exact h
                · rw [dif_neg h] at hv; exact absurd hv (g _).2
              · intro h; exact ⟨Finset.mem_powerset.mp hB0 h, Finset.mem_powerset.mp hB0 h, by rw [dif_pos h]⟩⟩
        left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
          dsimp only; by_cases h : i ∈ B0
          · rw [dif_pos h]; rw [← hf] at h; exact (Finset.mem_filter.mp h).2.2.symm
          · rw [dif_neg h])
        right_inv := fun g => funext fun ⟨i, hi⟩ => Subtype.ext (by
          dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
    have := Fintype.card_congr eF
    simp only [Fintype.card_coe, Fintype.card_fun, card_otherLeaf3,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB0)] at this
    rw [← Fintype.card_subtype, this]; norm_num
  have hpull_R0 : ∀ fM : M0 → Fin 8,
      (((8 : ℚ) ^ R0.card)⁻¹ * ∑ fR : R0 → Fin 8,
        ((((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ *
          ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf (td 1) →
                  ∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                (∃ i : M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1,
                  midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                (∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)),
                  divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∨
                  (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∧
                   midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
         exact3DRow1 ((M0.card - (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1).card) +
           ((q - M0.card) - (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card))
           (R0.filter fun i => ∃ hi : i ∈ R0, fR ⟨i, hi⟩ = td 1).card
           (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1).card)) =
      (((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ *
        ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) →
                ∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
              (∃ i : M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1,
                midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
              (∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1)),
                divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∧
                 midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0) *
      (avgQ (1 / 8) (q - M0.card) fun b0 =>
        exact3DRow1 ((M0.card - (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1).card) + ((q - M0.card) - b0))
          b0 (M0.filter fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1).card) := by
    intro fM
    rw [← hinner_R0, ← Finset.mul_sum]; ring
  simp_rw [hpull_R0]
  apply avg_fin_fiber_eq_avgQ (by decide) M0 (td 1)
  intro V0 hV0
  have hV0sub : V0 ⊆ M0 := Finset.mem_powerset.mp hV0
  let eFM0 : {fM : M0 → Fin 8 // M0.filter (fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1) = V0} ≃
      ((M0 \ V0 : Finset (Fin q)) → OtherLeaf3 (td 1)) :=
    { toFun := fun ⟨fM, hfM⟩ ⟨i, hi⟩ =>
        ⟨fM ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
          (Finset.mem_sdiff.mp hi).2 (hfM ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
      invFun := fun ol =>
        ⟨fun ⟨i, hi⟩ => if h : i ∈ V0 then td 1 else (ol ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
         by ext i; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ V0; · exact h
              · rw [dif_neg h] at hv; exact absurd hv (ol _).2
            · intro h; exact ⟨hV0sub h, hV0sub h, by rw [dif_pos h]⟩⟩
      left_inv := fun ⟨fM, hfM⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
        dsimp only; by_cases h : i ∈ V0
        · rw [dif_pos h]; rw [← hfM] at h; exact (Finset.mem_filter.mp h).2.2.symm
        · rw [dif_neg h])
      right_inv := fun ol => funext fun ⟨i, hi⟩ => Subtype.ext (by
        dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
  rw [← Finset.sum_coe_sort]
  let eSub0 : ↥(Finset.univ.filter fun fM : M0 → Fin 8 => M0.filter (fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1) = V0) ≃
      {fM : M0 → Fin 8 // M0.filter (fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1) = V0} :=
    { toFun := fun ⟨f, h⟩ => ⟨f, (Finset.mem_filter.mp h).2⟩
      invFun := fun ⟨f, h⟩ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsimp_V : ∀ fM : ↥(Finset.univ.filter fun fM : M0 → Fin 8 => M0.filter (fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1) = V0),
      (((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ *
        ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) →
                ∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM.1 ⟨i, hi⟩ = td 1)), fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
              (∃ i : M0.filter fun i => ∃ hi : i ∈ M0, fM.1 ⟨i, hi⟩ = td 1,
                midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
              (∃ i : ↥(M0 \ (M0.filter fun i => ∃ hi : i ∈ M0, fM.1 ⟨i, hi⟩ = td 1)),
                divergesAt3 j (fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) (td 1) ∧
                 midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0) *
      (avgQ (1 / 8) (q - M0.card) fun b0 =>
        exact3DRow1 ((M0.card - (M0.filter fun i => ∃ hi : i ∈ M0, fM.1 ⟨i, hi⟩ = td 1).card) + ((q - M0.card) - b0))
          b0 (M0.filter fun i => ∃ hi : i ∈ M0, fM.1 ⟨i, hi⟩ = td 1).card) =
      (((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ *
        ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i : ↥(M0 \ V0), ((eSub0.trans eFM0) fM i).1 = lf) ∨
              (∃ i : V0, midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, hV0sub i.2⟩) j) ∨
              (∃ i : ↥(M0 \ V0), divergesAt3 j ((eSub0.trans eFM0) fM i).1 (td 1) ∨
                (sharesPrefix3 (j.val + 1) ((eSub0.trans eFM0) fM i).1 (td 1) ∧
                 midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0) *
      (avgQ (1 / 8) (q - M0.card) fun b0 =>
        exact3DRow1 ((M0.card - V0.card) + ((q - M0.card) - b0)) b0 V0.card) := by
    intro fM; have h := (Finset.mem_filter.mp fM.2).2
    refine congrArg₂ (· * ·) ?_ (by simp only [h])
    refine congrArg _ (Finset.sum_congr rfl fun tw0 _ => Finset.sum_congr rfl fun pm0 _ => if_congr ?_ rfl rfl)
    refine forall_congr' fun j => or_congr ?_ (or_congr ?_ ?_)
    · refine forall_congr' fun lf => imp_congr_right fun _ => ?_
      exact ⟨fun ⟨⟨i, hi⟩, hv⟩ => ⟨⟨i, h ▸ hi⟩, hv⟩, fun ⟨⟨i, hi⟩, hv⟩ => ⟨⟨i, h.symm ▸ hi⟩, hv⟩⟩
    · exact ⟨fun ⟨⟨i, hi⟩, hv⟩ => ⟨⟨i, h ▸ hi⟩, hv⟩, fun ⟨⟨i, hi⟩, hv⟩ => ⟨⟨i, h.symm ▸ hi⟩, hv⟩⟩
    · exact ⟨fun ⟨⟨i, hi⟩, hv⟩ => ⟨⟨i, h ▸ hi⟩, hv⟩, fun ⟨⟨i, hi⟩, hv⟩ => ⟨⟨i, h.symm ▸ hi⟩, hv⟩⟩
  simp_rw [hsimp_V, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_ol0 : (∑ fM : ↥(Finset.univ.filter fun fM : M0 → Fin 8 => M0.filter (fun i => ∃ hi : i ∈ M0, fM ⟨i, hi⟩ = td 1) = V0),
      ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i : ↥(M0 \ V0), ((eSub0.trans eFM0) fM i).1 = lf) ∨
            (∃ i : V0, midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, hV0sub i.2⟩) j) ∨
            (∃ i : ↥(M0 \ V0), divergesAt3 j ((eSub0.trans eFM0) fM i).1 (td 1) ∨
              (sharesPrefix3 (j.val + 1) ((eSub0.trans eFM0) fM i).1 (td 1) ∧
               midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0) =
      ∑ ol : ↥(M0 \ V0) → OtherLeaf3 (td 1), ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i : ↥(M0 \ V0), (ol i).1 = lf) ∨
            (∃ i : V0, midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, hV0sub i.2⟩) j) ∨
            (∃ i : ↥(M0 \ V0), divergesAt3 j (ol i).1 (td 1) ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 (td 1) ∧
               midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0 :=
    Fintype.sum_equiv (eSub0.trans eFM0) _ _ fun _ => rfl
  rw [hsum_ol0]
  have hlm0 := local_mid_avg_eq (td 1) M0 V0 ∅ hV0sub (Finset.disjoint_empty_right M0)
  simp only [Finset.card_empty, pow_zero, mul_one, Fintype.sum_unique, IsEmpty.exists_iff, or_false] at hlm0
  have hcomm_ol : (∑ ol : ↥(M0 \ V0) → OtherLeaf3 (td 1), ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
      if ∀ j : Fin 3,
          (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i : ↥(M0 \ V0), (ol i).1 = lf) ∨
          (∃ i : V0, midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, hV0sub i.2⟩) j) ∨
          (∃ i : ↥(M0 \ V0), divergesAt3 j (ol i).1 (td 1) ∨
            (sharesPrefix3 (j.val + 1) (ol i).1 (td 1) ∧
             midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
      then (1 : ℚ) else 0) =
      ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40, ∑ ol : ↥(M0 \ V0) → OtherLeaf3 (td 1),
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i : ↥(M0 \ V0), (ol i).1 = lf) ∨
            (∃ i : V0, midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, hV0sub i.2⟩) j) ∨
            (∃ i : ↥(M0 \ V0), divergesAt3 j (ol i).1 (td 1) ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 (td 1) ∧
               midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun tw0 _ => Finset.sum_comm
  rw [hcomm_ol]
  have hcoef : ((40 : ℚ) * (40 : ℚ) ^ M0.card)⁻¹ *
      (∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40, ∑ ol : ↥(M0 \ V0) → OtherLeaf3 (td 1),
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i : ↥(M0 \ V0), (ol i).1 = lf) ∨
            (∃ i : V0, midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, hV0sub i.2⟩) j) ∨
            (∃ i : ↥(M0 \ V0), divergesAt3 j (ol i).1 (td 1) ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 (td 1) ∧
               midDigit tw0 j ≤ midDigit (pm0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0) =
      ((8 - 1 : Nat) : ℚ) ^ (M0.card - V0.card) * probMidCov 0 M0.card V0.card 0 := by
    rw [← hlm0]; norm_num; field_simp
  rw [hcoef, mul_assoc]

/-- **MASTER DIRECT COVERAGE IDENTITY**:
    `cover1 bodyDist bodyDirectCovered q = ENNReal.ofReal ((exact3D q : ℚ) : ℝ)` for ALL `q : ℕ`! -/
theorem cover1_bodyDirectCovered_eq_exact3D (q : Nat) :
    cover1 bodyDist bodyDirectCovered q = ENNReal.ofReal ((exact3D q : ℚ) : ℝ) := by
  classical
  rw [bodyDist, cover1_uniform_eq_rat]
  congr 1
  -- Show the exact rational average over `(t, f)` equals `exact3D q`!
  suffices hrat : ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
      (∑ t : HMsgBody, ∑ f : Fin q → HMsgBody, if bodyDirectCovered (List.ofFn f) t then (1 : ℚ) else 0) =
      exact3D q by
    rw [hrat]
  -- Decompose every `HMsgBody` via `bodyEquiv` + `path53EquivDigits` into `(digits : Fin 17 → Fin 8, x16 : Fin 4, mr : Fin 16 → Fin 40, tr : Fin 60)`!
  -- Fix `t.path53` (i.e. `(td, tx)`): by showing for EVERY fixed `(td, tx)` that averaging over
  -- `(t.midRanks, t.termRank, f)` gives `exact3D q`, averaging over `(td, tx)` gives `exact3D q`!
  have hcardB : Fintype.card HMsgBody = 8 ^ 17 * 4 * (40 ^ 16 * 60) := by
    rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  -- For EVERY fixed target path `(td, tx)`, the average over `(tmr, ttr, f)` equals `exact3D q`!
  have hfixed : ∀ (td : Fin 17 → Fin 8) (tx : Fin 4),
      ((40 : ℚ) ^ 16 * 60 * (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q)⁻¹ *
        (∑ tmr : Fin 16 → Fin 40, ∑ ttr : Fin 60, ∑ f : Fin q → HMsgBody,
          if bodyDirectCovered (List.ofFn f) (eB.symm ((td, tx), (tmr, ttr))) then (1 : ℚ) else 0) =
      exact3D q := by
    intro td tx
    -- Now evaluate the exact rational sum by re-indexing via `eTmr` and `(eAll q)`, calling
    -- `avg_tailDirectOk_eq 14` on `(tmrT, ttr, lt, px, rt, ptr)`, then applying `local_mid_avg_eq` (with `E = ∅`)
    -- and `avg_fin_fiber_eq_avgQ` on `l1` (row 1), `l0` (row 0), and `w0` (top)!
    rw [← Equiv.sum_comp eTmr.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hcomp_all : ∀ (tw0 tw1 : Fin 40) (tmrT : Fin 14 → Fin 40) (ttr : Fin 60),
        (∑ f : Fin q → HMsgBody,
          if bodyDirectCovered (List.ofFn f) (eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr))) then (1 : ℚ) else 0) =
        ∑ w0 : Fin q → Fin 8, ∑ l0 : Fin q → Fin 8, ∑ l1 : Fin q → Fin 8, ∑ lt : Fin 14 → Fin q → Fin 8,
        ∑ px : Fin q → Fin 4, ∑ r0 : Fin q → Fin 40, ∑ r1 : Fin q → Fin 40, ∑ rt : Fin 14 → Fin q → Fin 40,
        ∑ ptr : Fin q → Fin 60,
          if bodyDirectCovered (List.ofFn ((eAll q).symm ((w0, l0, l1, lt), px, (r0, r1, rt), ptr)))
              (eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr)))
          then (1 : ℚ) else 0 := fun tw0 tw1 tmrT ttr => by
      rw [← Equiv.sum_comp (eAll q).symm]
      simp_rw [Fintype.sum_prod_type]
    rw [show (∑ tw0 : Fin 40, ∑ tw1 : Fin 40, ∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60,
        ∑ f : Fin q → HMsgBody,
          if bodyDirectCovered (List.ofFn f) (eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr))) then (1 : ℚ) else 0) = _ from
      Finset.sum_congr rfl fun tw0 _ => Finset.sum_congr rfl fun tw1 _ =>
        Finset.sum_congr rfl fun tmrT _ => Finset.sum_congr rfl fun ttr _ =>
          hcomp_all tw0 tw1 tmrT ttr]
    -- Apply `hcov_iff` inside the sum, pull `(w0, l0, l1)` outermost, evaluate the inner `14`-row tail
    -- via `avg_tailDirectOk_eq 14`, and then peel row `1` (`l1, tw1, r1`) and row `0` (`l0, tw0, r0`) and `w0`!
    have hreord :
        (∑ tw0 : Fin 40, ∑ tw1 : Fin 40, ∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60,
         ∑ w0 : Fin q → Fin 8, ∑ l0 : Fin q → Fin 8, ∑ l1 : Fin q → Fin 8, ∑ lt : Fin 14 → Fin q → Fin 8,
         ∑ px : Fin q → Fin 4, ∑ r0 : Fin q → Fin 40, ∑ r1 : Fin q → Fin 40, ∑ rt : Fin 14 → Fin q → Fin 40,
         ∑ ptr : Fin q → Fin 60,
          if bodyDirectCovered (List.ofFn ((eAll q).symm ((w0, l0, l1, lt), px, (r0, r1, rt), ptr)))
              (eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr)))
          then (1 : ℚ) else 0) =
        ((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
        (∑ w0 : Fin q → Fin 8,
          let M0 := Finset.univ.filter fun i : Fin q => w0 i = td 0
          let R0 := Finset.univ \ M0
          ∑ l0 : Fin q → Fin 8,
            let V0 := M0.filter fun i => l0 i = td 1
            let B0 := R0.filter fun i => l0 i = td 1
            ((40 : ℚ) ^ (q - M0.card) *
              ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
                    (∃ (i : Fin q) (hi : i ∈ V0), midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                    (∃ (i : Fin q) (hi : i ∈ M0 \ V0), divergesAt3 j (l0 i) (td 1) ∨
                      (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
                then (1 : ℚ) else 0) *
            ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q *
              exact3DRow1 ((M0.card - V0.card) + (R0.card - B0.card)) B0.card V0.card)) := by
      -- Notice: for fixed `(w0, l0)`, the inner sum over `(tw1, r1, l1, tmrT, ttr, lt, px, rt, ptr)`
      -- is literally `avg_tailDirectOk_eq` at `k = 15` (`N1 = ∅`), which equals
      -- `((40^15 * 60 * (8*40)^q^15 * (4*60)^q) * exact3DRow1 ...)`!
      -- Let's verify using `exact3DRow1_eq_state15` directly!
      -- Now assemble row 0 (`w0, l0, tw0, r0`) + `(h15_sum_aux q td tx)`!
      have hcomm0 : ∀ (F : Fin 40 → Fin 40 → (Fin 14 → Fin 40) → Fin 60 →
          (Fin q → Fin 8) → (Fin q → Fin 8) → (Fin q → Fin 8) → (Fin 14 → Fin q → Fin 8) →
          (Fin q → Fin 4) → (Fin q → Fin 40) → (Fin q → Fin 40) → (Fin 14 → Fin q → Fin 40) →
          (Fin q → Fin 60) → ℚ),
        (∑ tw0, ∑ tw1, ∑ tmrT, ∑ ttr, ∑ w0, ∑ l0, ∑ l1, ∑ lt, ∑ px, ∑ r0, ∑ r1, ∑ rt, ∑ ptr,
          F tw0 tw1 tmrT ttr w0 l0 l1 lt px r0 r1 rt ptr) =
        (∑ w0, ∑ l0, ∑ tw0, ∑ r0, ∑ tw1, ∑ tmrT, ∑ ttr, ∑ l1, ∑ lt, ∑ px, ∑ r1, ∑ rt, ∑ ptr,
          F tw0 tw1 tmrT ttr w0 l0 l1 lt px r0 r1 rt ptr) := by
        intro F
        -- Move `w0`, `l0`, `tw0`, `r0` to the front cleanly
        conv_lhs => arg 2; ext tw0; arg 2; ext tw1; arg 2; ext tmrT; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw0; arg 2; ext tw1; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw0; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w0 _ => ?_
        conv_lhs => arg 2; ext tw0; arg 2; ext tw1; arg 2; ext tmrT; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw0; arg 2; ext tw1; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw0; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l0 _ => Finset.sum_congr rfl fun tw0 _ => ?_
        conv_lhs => arg 2; ext tw1; arg 2; ext tmrT; arg 2; ext ttr; arg 2; ext l1; arg 2; ext lt; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw1; arg 2; ext tmrT; arg 2; ext ttr; arg 2; ext l1; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw1; arg 2; ext tmrT; arg 2; ext ttr; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw1; arg 2; ext tmrT; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext tw1; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hcomm0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l0 _ => ?_
      set M0 := Finset.univ.filter fun i : Fin q => w0 i = td 0
      set R0 := Finset.univ \ M0
      set V0 := M0.filter fun i => l0 i = td 1
      set B0 := R0.filter fun i => l0 i = td 1
      have hsplit0 : ∀ tw0 r0,
          (∑ tw1 : Fin 40, ∑ tmrT : Fin 14 → Fin 40, ∑ ttr : Fin 60,
           ∑ l1 : Fin q → Fin 8, ∑ lt : Fin 14 → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
           ∑ r1 : Fin q → Fin 40, ∑ rt : Fin 14 → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
            if bodyDirectCovered (List.ofFn ((eAll q).symm ((w0, l0, l1, lt), px, (r0, r1, rt), ptr)))
                (eB.symm ((td, tx), (eTmr.symm (tw0, tw1, tmrT), ttr)))
            then (1 : ℚ) else 0) =
          (if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
              (∃ i ∈ V0, midDigit tw0 j ≤ midDigit (r0 i) j) ∨
              (∃ i ∈ M0 \ V0, divergesAt3 j (l0 i) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (r0 i) j))
           then (1 : ℚ) else 0) *
          (((40 : ℚ) ^ 14 * 60 * ((8 * 40 : ℚ) ^ q) ^ 14 * (4 * 60 : ℚ) ^ q) *
            ((40 : ℚ) * (40 : ℚ) ^ q * (8 : ℚ) ^ q *
              exact3DRow1 ((M0.card - V0.card) + (R0.card - B0.card)) B0.card V0.card)) := by
        intro tw0 r0
        by_cases hH : ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
            (∃ i ∈ V0, midDigit tw0 j ≤ midDigit (r0 i) j) ∨
            (∃ i ∈ M0 \ V0, divergesAt3 j (l0 i) (td 1) ∨
              (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (r0 i) j))
        · rw [if_pos hH, one_mul]
          refine (Finset.sum_congr rfl fun tw1 _ => Finset.sum_congr rfl fun tmrT _ =>
            Finset.sum_congr rfl fun ttr _ => Finset.sum_congr rfl fun l1 _ =>
            Finset.sum_congr rfl fun lt _ => Finset.sum_congr rfl fun px _ =>
            Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun rt _ =>
            Finset.sum_congr rfl fun ptr _ =>
              if_congr (((hcov_iff_aux q td tx) tw0 tw1 tmrT ttr w0 l0 l1 lt px r0 r1 rt ptr).trans
                ⟨fun h => h.2, fun h => ⟨hH, h⟩⟩) rfl rfl).trans ?_
          exact (h15_sum_aux q td tx) w0 l0
        · rw [if_neg hH, zero_mul]
          refine (Finset.sum_congr rfl fun tw1 _ => Finset.sum_congr rfl fun tmrT _ =>
            Finset.sum_congr rfl fun ttr _ => Finset.sum_congr rfl fun l1 _ =>
            Finset.sum_congr rfl fun lt _ => Finset.sum_congr rfl fun px _ =>
            Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun rt _ =>
            Finset.sum_congr rfl fun ptr _ =>
              if_neg (fun hc => hH (((hcov_iff_aux q td tx) tw0 tw1 tmrT ttr w0 l0 l1 lt px r0 r1 rt ptr).mp hc).1)).trans ?_
          simp only [Finset.sum_const_zero]
      simp_rw [hsplit0, ← Finset.sum_mul]
      -- Factor `r0 : Fin q → Fin 40` into `(M0 → Fin 40) × ((univ \ M0) → Fin 40)`
      let eR0 : (Fin q → Fin 40) ≃ (M0 → Fin 40) × ((Finset.univ \ M0 : Finset (Fin q)) → Fin 40) :=
        { toFun := fun f => (fun i => f i.1, fun i => f i.1)
          invFun := fun p i => if h : i ∈ M0 then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
          left_inv := fun f => funext fun i => by by_cases h : i ∈ M0 <;> simp [h]
          right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
            (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
      have hcard_M0c : (Finset.univ \ M0 : Finset (Fin q)).card = q - M0.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ M0), Finset.card_univ, Fintype.card_fin]
      have hr0_eq : (∑ tw0 : Fin 40, ∑ r0 : Fin q → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
              (∃ i ∈ V0, midDigit tw0 j ≤ midDigit (r0 i) j) ∨
              (∃ i ∈ M0 \ V0, divergesAt3 j (l0 i) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (r0 i) j))
          then (1 : ℚ) else 0) =
          (40 : ℚ) ^ (q - M0.card) *
          ∑ tw0 : Fin 40, ∑ pm0 : M0 → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
                (∃ (i : Fin q) (hi : i ∈ V0), midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                (∃ (i : Fin q) (hi : i ∈ M0 \ V0), divergesAt3 j (l0 i) (td 1) ∨
                  (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
            then (1 : ℚ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tw0 _ => ?_
        rw [← Equiv.sum_comp eR0.symm, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun pm0 _ => ?_
        have hc : ∀ pC : (Finset.univ \ M0 : Finset (Fin q)) → Fin 40,
            (∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
              (∃ i ∈ V0, midDigit tw0 j ≤ midDigit ((eR0.symm (pm0, pC)) i) j) ∨
              (∃ i ∈ M0 \ V0, divergesAt3 j (l0 i) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit ((eR0.symm (pm0, pC)) i) j))) ↔
            (∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf (td 1) → ∃ i ∈ M0 \ V0, l0 i = lf) ∨
              (∃ (i : Fin q) (hi : i ∈ V0), midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
              (∃ (i : Fin q) (hi : i ∈ M0 \ V0), divergesAt3 j (l0 i) (td 1) ∨
                (sharesPrefix3 (j.val + 1) (l0 i) (td 1) ∧ midDigit tw0 j ≤ midDigit (pm0 ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))) := fun pC => by
          refine forall_congr' fun j => or_congr_right (or_congr ?_ ?_)
          · exact exists_congr fun i =>
              ⟨fun ⟨hi, h⟩ => ⟨hi, by simpa [eR0, (Finset.mem_filter.mp hi).1] using h⟩,
               fun ⟨hi, h⟩ => ⟨hi, by simpa [eR0, (Finset.mem_filter.mp hi).1] using h⟩⟩
          · exact exists_congr fun i =>
              ⟨fun ⟨hi, h⟩ => ⟨hi, by simpa [eR0, (Finset.mem_sdiff.mp hi).1] using h⟩,
               fun ⟨hi, h⟩ => ⟨hi, by simpa [eR0, (Finset.mem_sdiff.mp hi).1] using h⟩⟩
        simp_rw [if_congr (hc _) rfl rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_coe, hcard_M0c, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hr0_eq]; ring
    rw [hreord]
    -- Final 2 binomial steps: `w0` (`Bin(q, 1/8)`) and `l0` (`Bin(m0, 1/8)` × `Bin(q - m0, 1/8)` + `local_mid_avg_eq` at row 0)!
    unfold exact3D
    rw [hpull_w0_aux q td]
    have hcard_u : (Finset.univ : Finset (Fin q)).card = q := by simp
    conv_rhs => arg 2; rw [← hcard_u]
    apply avg_fin_fiber_eq_avgQ (by decide) (Finset.univ : Finset (Fin q)) (td 0)
    intro M0 hM0
    have hc : ∀ w0 ∈ Finset.univ.filter (fun w0 : ↥(Finset.univ : Finset (Fin q)) → Fin 8 =>
        Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0) = M0),
        (avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0).card fun v0 =>
          probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0).card v0 0 *
          avgQ (1 / 8) (q - (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0).card) fun b0 =>
            exact3DRow1 (((Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0).card - v0) +
              ((q - (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0).card) - b0)) b0 v0) =
        (avgQ (1 / 8) M0.card fun v0 =>
          probMidCov 0 M0.card v0 0 * avgQ (1 / 8) (q - M0.card) fun b0 =>
            exact3DRow1 ((M0.card - v0) + ((q - M0.card) - b0)) b0 v0) := by
      intro w0 hw0; rw [(Finset.mem_filter.mp hw0).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; refine congrArg (· * _) ?_
    let eF : {w0 : ↥(Finset.univ : Finset (Fin q)) → Fin 8 //
        Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, w0 ⟨i, hi⟩ = td 0) = M0} ≃
        ((Finset.univ \ M0 : Finset (Fin q)) → OtherLeaf3 (td 0)) :=
      { toFun := fun ⟨f, hf⟩ ⟨i, hi⟩ =>
          ⟨f ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
            (Finset.mem_sdiff.mp hi).2 (hf ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
        invFun := fun g =>
          ⟨fun ⟨i, hi⟩ => if h : i ∈ M0 then td 0 else (g ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
           by ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ M0; · exact h
                · rw [dif_neg h] at hv; exact absurd hv (g _).2
              · intro h; exact ⟨Finset.mem_univ _, Finset.mem_univ _, by rw [dif_pos h]⟩⟩
        left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
          dsimp only; by_cases h : i ∈ M0
          · rw [dif_pos h]; rw [← hf] at h; exact (Finset.mem_filter.mp h).2.2.symm
          · rw [dif_neg h])
        right_inv := fun g => funext fun ⟨i, hi⟩ => Subtype.ext (by
          dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
    have := Fintype.card_congr eF
    simp only [Fintype.card_coe, Fintype.card_fun, card_otherLeaf3,
      Finset.card_sdiff_of_subset (Finset.subset_univ M0)] at this
    rw [← Fintype.card_subtype, this]; norm_num
  -- Average `hfixed` over all `(td, tx)` (`8^17 * 4` equal terms)!
  rw [Fintype.sum_equiv eB _ (fun x => ∑ f : Fin q → HMsgBody, if bodyDirectCovered (List.ofFn f) (eB.symm x) then (1 : ℚ) else 0)
      (fun t => by simp), Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hterm_fixed : ∀ (td : Fin 17 → Fin 8) (tx : Fin 4),
      (∑ p : (Fin 16 → Fin 40) × Fin 60, ∑ f : Fin q → HMsgBody,
        if bodyDirectCovered (List.ofFn f) (eB.symm ((td, tx), p)) then (1 : ℚ) else 0) =
      ((40 : ℚ) ^ 16 * 60 * (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q) * exact3D q := by
    intro td tx
    rw [Fintype.sum_prod_type]
    have hpos : (0 : ℚ) < (40 : ℚ) ^ 16 * 60 * (8 ^ 17 * 4 * (40 ^ 16 * 60) : ℚ) ^ q := by positivity
    rw [← hfixed td tx, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  simp_rw [hterm_fixed, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, hcardB]
  push_cast
  rw [pow_succ']
  field_simp
  ring

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
