import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSoundBase

/-!
# `Cubic3S` Exact 3D/1D Markov Recurrences, Unconditional Monotonicity & 1D Domination (`DPSoundMono.lean`)

1. Monotonicity of `probTermCov`, `exactGLeaf`, and `probMidCov` (`probMidCov_mono_r`,
   `probMidCov_mono_v`, `probMidCov_ext_le_other`).
2. `exact3DState s rem2 n2 n1 m`: exact 3D De Bruijn Markov DP parameterized with explicit `rem2`
   (zero `Nat` subtraction underflow!), proving all 4 unconditional 1-trial coupling monotonicities
   (`exact3DState_mono_all`) and `exact3D_mono : Monotone exact3D`.
3. `exact3DDom q s n2 n1 m` (unbounded `b2 ~ Bin(q, 1/8)`), `exact3DState_le_dom`, exact algebraic
   collapse `exact3DDom_avg_n2`, and `exact3D_le_exact1D`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
  (probTermCov probTermCov_nonneg probTermCov_le_one termCovCount
   tupleCoversTermAll tupleCoversTermReq OtherLeaf2 card_otherLeaf2 TERM_N)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Wloc
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open scoped BigOperators

set_option maxHeartbeats 1200000

/-! ### 1. Exact Monotonicity of `probTermCov`, `exactGLeaf`, and `probMidCov` -/

theorem termCovCount_mono_bd (ℓ : Fin 4) (v bd : Nat) :
    termCovCount ℓ v bd * 180 ≤ termCovCount ℓ v (bd + 1) := by
  let e : (Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N)) ×
          (OtherLeaf2 ℓ × Fin TERM_N) ≃
          Fin TERM_N × (Fin v → Fin TERM_N) × (Fin (bd + 1) → OtherLeaf2 ℓ × Fin TERM_N) :=
    { toFun := fun p => (p.1.1, p.1.2.1, Fin.snoc p.1.2.2 p.2)
      invFun := fun t => ((t.1, t.2.1, Fin.init t.2.2), t.2.2 (Fin.last bd))
      left_inv := fun ⟨⟨w, s, o⟩, x⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ⟨w, s, o⟩ => by simp [Fin.snoc_init_self] }
  have hsub :
      ((Finset.univ.filter fun t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) =>
          tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true) ×ˢ
        (Finset.univ : Finset (OtherLeaf2 ℓ × Fin TERM_N))).map e.toEmbedding ⊆
      Finset.univ.filter fun t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin (bd + 1) → OtherLeaf2 ℓ × Fin TERM_N) =>
        tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨⟨⟨w, s, o⟩, x⟩, hmem, rfl⟩ := ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hmem ⊢
    have hreq : ∀ i : Fin 3, tupleCoversTermReq ℓ w s o i = true →
        tupleCoversTermReq ℓ w s (Fin.snoc o x) i = true := by
      intro i hi
      simp only [tupleCoversTermReq, decide_eq_true_eq] at hi ⊢
      rcases hi with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨k, hk⟩
      · exact Or.inr ⟨k.castSucc, by simpa [Fin.snoc_castSucc] using hk⟩
    simp only [tupleCoversTermAll, Bool.and_eq_true] at hmem ⊢
    exact ⟨⟨hreq 0 hmem.1.1, hreq 1 hmem.1.2⟩, hreq 2 hmem.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      card_otherLeaf2 ℓ, Fintype.card_fin] at hcard
  simpa [termCovCount, TERM_N] using hcard

theorem termCovCount_mono_v (ℓ : Fin 4) (v bd : Nat) :
    termCovCount ℓ v bd * 60 ≤ termCovCount ℓ (v + 1) bd := by
  let e : (Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N)) × Fin TERM_N ≃
          Fin TERM_N × (Fin (v + 1) → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) :=
    { toFun := fun p => (p.1.1, Fin.snoc p.1.2.1 p.2, p.1.2.2)
      invFun := fun t => ((t.1, Fin.init t.2.1, t.2.2), t.2.1 (Fin.last v))
      left_inv := fun ⟨⟨w, s, o⟩, x⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ⟨w, s, o⟩ => by simp [Fin.snoc_init_self] }
  have hsub :
      ((Finset.univ.filter fun t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) =>
          tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true) ×ˢ
        (Finset.univ : Finset (Fin TERM_N))).map e.toEmbedding ⊆
      Finset.univ.filter fun t : Fin TERM_N × (Fin (v + 1) → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) =>
        tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨⟨⟨w, s, o⟩, x⟩, hmem, rfl⟩ := ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hmem ⊢
    have hreq : ∀ i : Fin 3, tupleCoversTermReq ℓ w s o i = true →
        tupleCoversTermReq ℓ w (Fin.snoc s x) o i = true := by
      intro i hi
      simp only [tupleCoversTermReq, decide_eq_true_eq] at hi ⊢
      rcases hi with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨k.castSucc, by simpa [Fin.snoc_castSucc] using hk⟩
      · exact Or.inr ⟨k, hk⟩
    simp only [tupleCoversTermAll, Bool.and_eq_true] at hmem ⊢
    exact ⟨⟨hreq 0 hmem.1.1, hreq 1 hmem.1.2⟩, hreq 2 hmem.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [termCovCount, TERM_N] using hcard

theorem probTermCov_mono_other (ℓ : Fin 4) (m v : Nat) (hvm : v ≤ m) :
    probTermCov ℓ m v ≤ probTermCov ℓ (m + 1) v := by
  unfold probTermCov
  rw [show m + 1 - v = (m - v) + 1 by omega, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : (termCovCount ℓ v (m - v) : ℚ) * 180 ≤ (termCovCount ℓ v (m - v + 1) : ℚ) := by
    exact_mod_cast termCovCount_mono_bd ℓ v (m - v)
  push_cast
  nlinarith [show (0 : ℚ) ≤ 60 * 60 ^ v * 180 ^ (m - v) by positivity]

theorem probTermCov_mono_same (ℓ : Fin 4) (m v : Nat) :
    probTermCov ℓ m v ≤ probTermCov ℓ (m + 1) (v + 1) := by
  unfold probTermCov
  rw [Nat.add_sub_add_right, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : (termCovCount ℓ v (m - v) : ℚ) * 60 ≤ (termCovCount ℓ (v + 1) (m - v) : ℚ) := by
    exact_mod_cast termCovCount_mono_v ℓ v (m - v)
  push_cast
  nlinarith [show (0 : ℚ) ≤ 60 * 60 ^ v * 180 ^ (m - v) by positivity]

theorem exactGLeaf_mono : Monotone exactGLeaf := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    unfold exactGLeaf
    simp only [avgQ]
    have h1 : avgQ (1 / 4) m (fun v => probTermCov 0 m v) ≤
        avgQ (1 / 4) m (fun v => probTermCov 0 (m + 1) v) :=
      avgQ_mono (by norm_num) (by norm_num) m fun v hv => probTermCov_mono_other 0 m v hv
    have h2 : avgQ (1 / 4) m (fun v => probTermCov 0 m v) ≤
        avgQ (1 / 4) m (fun v => probTermCov 0 (m + 1) (v + 1)) :=
      avgQ_mono (by norm_num) (by norm_num) m fun v _ => probTermCov_mono_same 0 m v
    linarith

theorem midCovCount_mono_r (ℓ : Fin 8) (v bd r : Nat) :
    midCovCount ℓ v bd r * 7 ≤ midCovCount ℓ v bd (r + 1) := by
  let e : MidCfg ℓ v bd r × OtherLeaf3 ℓ ≃ MidCfg ℓ v bd (r + 1) :=
    { toFun := fun p => (p.1.1, p.1.2.1, p.1.2.2.1, Fin.snoc p.1.2.2.2 p.2)
      invFun := fun t => ((t.1, t.2.1, t.2.2.1, Fin.init t.2.2.2), t.2.2.2 (Fin.last r))
      left_inv := fun ⟨⟨w, s, o, ext⟩, x⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ⟨w, s, o, ext⟩ => by simp [Fin.snoc_init_self] }
  have hsub :
      ((Finset.univ.filter fun t : MidCfg ℓ v bd r => tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true) ×ˢ
        (Finset.univ : Finset (OtherLeaf3 ℓ))).map e.toEmbedding ⊆
      Finset.univ.filter fun t : MidCfg ℓ v bd (r + 1) => tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨⟨⟨w, s, o, ext⟩, x⟩, hmem, rfl⟩ := ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hmem ⊢
    have hreq : ∀ i : Fin 3, tupleCoversMidReq ℓ w s o ext i = true →
        tupleCoversMidReq ℓ w s o (Fin.snoc ext x) i = true := by
      intro i hi
      simp only [tupleCoversMidReq, decide_eq_true_eq, extCoversReq] at hi ⊢
      rcases hi with h | h | hall
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr fun a ha => ?_)
        obtain ⟨t', ht'⟩ := hall a ha
        exact ⟨t'.castSucc, by simpa [Fin.snoc_castSucc] using ht'⟩
    simp only [tupleCoversMidAll, Bool.and_eq_true] at hmem ⊢
    exact ⟨⟨hreq 0 hmem.1.1, hreq 1 hmem.1.2⟩, hreq 2 hmem.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, card_otherLeaf3 ℓ] at hcard
  simpa [midCovCount] using hcard

theorem midCovCount_mono_v (ℓ : Fin 8) (v bd r : Nat) :
    midCovCount ℓ v bd r * 40 ≤ midCovCount ℓ (v + 1) bd r := by
  let e : MidCfg ℓ v bd r × Fin MID_N ≃ MidCfg ℓ (v + 1) bd r :=
    { toFun := fun p => (p.1.1, Fin.snoc p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)
      invFun := fun t => ((t.1, Fin.init t.2.1, t.2.2.1, t.2.2.2), t.2.1 (Fin.last v))
      left_inv := fun ⟨⟨w, s, o, ext⟩, x⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ⟨w, s, o, ext⟩ => by simp [Fin.snoc_init_self] }
  have hsub :
      ((Finset.univ.filter fun t : MidCfg ℓ v bd r => tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true) ×ˢ
        (Finset.univ : Finset (Fin MID_N))).map e.toEmbedding ⊆
      Finset.univ.filter fun t : MidCfg ℓ (v + 1) bd r => tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨⟨⟨w, s, o, ext⟩, x⟩, hmem, rfl⟩ := ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hmem ⊢
    have hreq : ∀ i : Fin 3, tupleCoversMidReq ℓ w s o ext i = true →
        tupleCoversMidReq ℓ w (Fin.snoc s x) o ext i = true := by
      intro i hi
      simp only [tupleCoversMidReq, decide_eq_true_eq] at hi ⊢
      rcases hi with ⟨k, hk⟩ | h | h
      · exact Or.inl ⟨k.castSucc, by simpa [Fin.snoc_castSucc] using hk⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    simp only [tupleCoversMidAll, Bool.and_eq_true] at hmem ⊢
    exact ⟨⟨hreq 0 hmem.1.1, hreq 1 hmem.1.2⟩, hreq 2 hmem.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [midCovCount, MID_N] using hcard

theorem midCovCount_ext_le_bd (ℓ : Fin 8) (v bd r : Nat) :
    midCovCount ℓ v bd (r + 1) * 40 ≤ midCovCount ℓ v (bd + 1) r := by
  let e : MidCfg ℓ v bd (r + 1) × Fin MID_N ≃ MidCfg ℓ v (bd + 1) r :=
    { toFun := fun p =>
        (p.1.1, p.1.2.1, Fin.snoc p.1.2.2.1 (p.1.2.2.2 (Fin.last r), p.2), Fin.init p.1.2.2.2)
      invFun := fun t =>
        ((t.1, t.2.1, Fin.init t.2.2.1, Fin.snoc t.2.2.2 (t.2.2.1 (Fin.last bd)).1), (t.2.2.1 (Fin.last bd)).2)
      left_inv := fun ⟨⟨w, s, o, ext⟩, a⟩ => by simp [Fin.init_snoc, Fin.snoc_last, Fin.snoc_init_self]
      right_inv := fun ⟨w, s, o, ext⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · simp [Fin.snoc_last, Fin.snoc_init_self]
        · simp [Fin.init_snoc] }
  have hsub :
      ((Finset.univ.filter fun t : MidCfg ℓ v bd (r + 1) => tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true) ×ˢ
        (Finset.univ : Finset (Fin MID_N))).map e.toEmbedding ⊆
      Finset.univ.filter fun t : MidCfg ℓ v (bd + 1) r => tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
    intro t ht
    rw [Finset.mem_map] at ht
    obtain ⟨⟨⟨w, s, o, ext⟩, a⟩, hmem, rfl⟩ := ht
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hmem ⊢
    have hreq : ∀ i : Fin 3, tupleCoversMidReq ℓ w s o ext i = true →
        tupleCoversMidReq ℓ w s (Fin.snoc o (ext (Fin.last r), a)) (Fin.init ext) i = true := by
      intro i hi
      simp only [tupleCoversMidReq, decide_eq_true_eq, extCoversReq] at hi ⊢
      rcases hi with h | ⟨k, hk⟩ | hall
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k.castSucc, by simpa [Fin.snoc_castSucc] using hk⟩)
      · by_cases hlast : ext (Fin.last r) ∈ sibLeaves3 ℓ i
        · refine Or.inr (Or.inl ⟨Fin.last bd, ?_⟩)
          simp only [Fin.snoc_last, priorCoversMidReq]
          exact Or.inl (Finset.mem_filter.mp hlast).2
        · refine Or.inr (Or.inr fun b hb => ?_)
          obtain ⟨t', ht'⟩ := hall b hb
          have hne : t' ≠ Fin.last r := by intro heq; subst heq; exact hlast (ht' ▸ hb)
          let k : Fin r := ⟨t'.val, by have := t'.isLt; have : t'.val ≠ r := fun h => hne (Fin.ext h); omega⟩
          exact ⟨k, by simpa [Fin.init, k] using ht'⟩
    simp only [tupleCoversMidAll, Bool.and_eq_true] at hmem ⊢
    exact ⟨⟨hreq 0 hmem.1.1, hreq 1 hmem.1.2⟩, hreq 2 hmem.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [midCovCount, MID_N] using hcard

theorem probMidCov_mono_r (ℓ : Fin 8) (m v r : Nat) :
    probMidCov ℓ m v r ≤ probMidCov ℓ m v (r + 1) := by
  unfold probMidCov
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (midCovCount ℓ v (m - v) r : ℚ) * 7 ≤ (midCovCount ℓ v (m - v) (r + 1) : ℚ) := by
    exact_mod_cast midCovCount_mono_r ℓ v (m - v) r
  push_cast; nlinarith [show (0 : ℚ) ≤ 40 * 40 ^ v * 280 ^ (m - v) * 7 ^ r by positivity]

theorem probMidCov_mono_v (ℓ : Fin 8) (m v r : Nat) :
    probMidCov ℓ m v r ≤ probMidCov ℓ (m + 1) (v + 1) r := by
  unfold probMidCov
  rw [Nat.add_sub_add_right, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (midCovCount ℓ v (m - v) r : ℚ) * 40 ≤ (midCovCount ℓ (v + 1) (m - v) r : ℚ) := by
    exact_mod_cast midCovCount_mono_v ℓ v (m - v) r
  push_cast; nlinarith [show (0 : ℚ) ≤ 40 * 40 ^ v * 280 ^ (m - v) * 7 ^ r by positivity]

theorem probMidCov_ext_le_other (ℓ : Fin 8) (m v r : Nat) (hvm : v ≤ m) :
    probMidCov ℓ m v (r + 1) ≤ probMidCov ℓ (m + 1) v r := by
  unfold probMidCov
  rw [show m + 1 - v = (m - v) + 1 by omega, pow_succ (280 : Nat), pow_succ (7 : Nat),
      div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (midCovCount ℓ v (m - v) (r + 1) : ℚ) * 40 ≤ (midCovCount ℓ v (m - v + 1) r : ℚ) := by
    exact_mod_cast midCovCount_ext_le_bd ℓ v (m - v) r
  push_cast
  have hfac : (40 : ℚ) * 40 ^ v * (280 ^ (m - v) * 280) * 7 ^ r =
      40 * (40 * 40 ^ v * 280 ^ (m - v) * (7 ^ r * 7)) := by ring
  rw [hfac]
  nlinarith [show (0 : ℚ) ≤ 40 * 40 ^ v * 280 ^ (m - v) * (7 ^ r * 7) by positivity]

theorem probMidCov_mono_other (ℓ : Fin 8) (m v r : Nat) (hvm : v ≤ m) :
    probMidCov ℓ m v r ≤ probMidCov ℓ (m + 1) v r :=
  (probMidCov_mono_r ℓ m v r).trans (probMidCov_ext_le_other ℓ m v r hvm)

/-! ### 2. Explicit-`rem2` Exact 3D Markov Recurrence (`exact3DState`) & Unconditional Monotonicity -/

/-- Exact 3D De Bruijn Markov DP at `s` mid rows above the terminal row (`W = 512`),
    with explicit `rem2` so `rem2 + n2 + n1 + m = q` is preserved identically with zero underflow! -/
def exact3DState : Nat → Nat → Nat → Nat → Nat → ℚ
  | 0, _, _, _, m => exactGLeaf m
  | s + 1, rem2, n2, n1, m =>
    avgQ (1 / 8) m fun v =>
      avgQ (1 / 8) n1 fun a =>
        probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 =>
            avgQ (1 / 8) rem2 fun b2 =>
              exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a)

theorem exact3DState_nonneg (s rem2 n2 n1 m : Nat) : 0 ≤ exact3DState s rem2 n2 n1 m := by
  induction s generalizing rem2 n2 n1 m with
  | zero => exact exactGLeaf_nonneg m
  | succ s ih =>
    refine avgQ_nonneg (by norm_num) (by norm_num) m fun v _ =>
      avgQ_nonneg (by norm_num) (by norm_num) n1 fun a _ =>
        mul_nonneg (probMidCov_nonneg 0 m v (n1 - a))
          (avgQ_nonneg (by norm_num) (by norm_num) n2 fun b1 _ =>
            avgQ_nonneg (by norm_num) (by norm_num) rem2 fun b2 _ => ih _ b2 b1 (v + a))

theorem exact3DState_le_one (s rem2 n2 n1 m : Nat) : exact3DState s rem2 n2 n1 m ≤ 1 := by
  induction s generalizing rem2 n2 n1 m with
  | zero => exact exactGLeaf_le_one m
  | succ s ih =>
    refine avgQ_le_one (by norm_num) (by norm_num) m fun v _ =>
      avgQ_le_one (by norm_num) (by norm_num) n1 fun a _ =>
        mul_le_one₀ (probMidCov_le_one 0 m v (n1 - a))
          (avgQ_nonneg (by norm_num) (by norm_num) n2 fun b1 _ =>
            avgQ_nonneg (by norm_num) (by norm_num) rem2 fun b2 _ => exact3DState_nonneg s _ b2 b1 (v + a))
          (avgQ_le_one (by norm_num) (by norm_num) n2 fun b1 _ =>
            avgQ_le_one (by norm_num) (by norm_num) rem2 fun b2 _ => ih _ b2 b1 (v + a))

/-- **Unconditional 1-Trial Coupling Monotonicity** of `exact3DState`:
    1. `rem2 ↦ rem2 + 1` (adding 1 fresh prior),
    2. `(rem2 + 1, n2) ↦ (rem2, n2 + 1)` (promoting `rem2 → n2`),
    3. `(n2 + 1, n1) ↦ (n2, n1 + 1)` (promoting `n2 → n1`),
    4. `(n1 + 1, m) ↦ (n1, m + 1)` (promoting `n1 → m`). -/
theorem exact3DState_mono_all (s : Nat) :
    (∀ rem2 n2 n1 m, exact3DState s rem2 n2 n1 m ≤ exact3DState s (rem2 + 1) n2 n1 m) ∧
    (∀ rem2 n2 n1 m, exact3DState s (rem2 + 1) n2 n1 m ≤ exact3DState s rem2 (n2 + 1) n1 m) ∧
    (∀ rem2 n2 n1 m, exact3DState s rem2 (n2 + 1) n1 m ≤ exact3DState s rem2 n2 (n1 + 1) m) ∧
    (∀ rem2 n2 n1 m, exact3DState s rem2 n2 (n1 + 1) m ≤ exact3DState s rem2 n2 n1 (m + 1)) := by
  induction s with
  | zero =>
    refine ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
            fun _ _ _ m => exactGLeaf_mono (Nat.le_succ m)⟩
  | succ s ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have hrem : ∀ rem2 n2 n1 m, exact3DState (s + 1) rem2 n2 n1 m ≤ exact3DState (s + 1) (rem2 + 1) n2 n1 m := by
      intro rem2 n2 n1 m
      refine avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
        avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
          mul_le_mul_of_nonneg_left
            (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 hb1 => ?_)
            (probMidCov_nonneg 0 m v (n1 - a))
      simp only [avgQ]
      have hA : avgQ (1 / 8) rem2 (fun b2 => exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a)) ≤
          avgQ (1 / 8) rem2 (fun b2 => exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 + 1 - b2)) b2 b1 (v + a)) :=
        avgQ_mono (by norm_num) (by norm_num) rem2 fun b2 hb2 => by
          rw [show (m - v) + (n1 - a) + (n2 - b1) + (rem2 + 1 - b2) =
                  ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
          exact ih1 _ b2 b1 (v + a)
      have hB : avgQ (1 / 8) rem2 (fun b2 => exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a)) ≤
          avgQ (1 / 8) rem2 (fun b2 => exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 + 1 - (b2 + 1))) (b2 + 1) b1 (v + a)) :=
        avgQ_mono (by norm_num) (by norm_num) rem2 fun b2 _ => by
          rw [Nat.add_sub_add_right]
          exact (ih1 _ b2 b1 (v + a)).trans (ih2 _ b2 b1 (v + a))
      linarith
    have hr2n2 : ∀ rem2 n2 n1 m, exact3DState (s + 1) (rem2 + 1) n2 n1 m ≤ exact3DState (s + 1) rem2 (n2 + 1) n1 m := by
      intro rem2 n2 n1 m
      refine avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
        avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
          mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 m v (n1 - a))
      -- Expand avgQ on rem2+1 on LHS and n2+1 on RHS; both split as (7/8)*same + (1/8)*(b2+1 vs b1+1)
      have hL : (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) (rem2 + 1) fun b2 =>
          exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 + 1 - b2)) b2 b1 (v + a)) =
        (1 - 1 / 8) * (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
          exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a)) +
        (1 / 8) * (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
          exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) (b2 + 1) b1 (v + a)) := by
        simp only [avgQ]
        rw [← avgQ_mul_left (1 / 8) (1 - 1 / 8), ← avgQ_mul_left (1 / 8) (1 / 8), ← avgQ_add]
        refine avgQ_congr (1 / 8) n2 fun b1 hb1 => ?_
        congr 1
        · congr 1; refine avgQ_congr (1 / 8) rem2 fun b2 hb2 => by
            rw [show (m - v) + (n1 - a) + (n2 - b1) + (rem2 + 1 - b2) =
                    ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
        · congr 1; refine avgQ_congr (1 / 8) rem2 fun b2 _ => by rw [Nat.add_sub_add_right]
      have hR : (avgQ (1 / 8) (n2 + 1) fun b1 => avgQ (1 / 8) rem2 fun b2 =>
          exact3DState s ((m - v) + (n1 - a) + (n2 + 1 - b1) + (rem2 - b2)) b2 b1 (v + a)) =
        (1 - 1 / 8) * (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
          exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a)) +
        (1 / 8) * (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
          exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 (b1 + 1) (v + a)) := by
        simp only [avgQ]
        congr 1
        · congr 1; refine avgQ_congr (1 / 8) n2 fun b1 hb1 => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [show (m - v) + (n1 - a) + (n2 + 1 - b1) + (rem2 - b2) =
                    ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
        · congr 1; refine avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [Nat.add_sub_add_right]
      rw [hL, hR]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact avgQ_mono (by norm_num) (by norm_num) n2 fun b1 _ =>
        avgQ_mono (by norm_num) (by norm_num) rem2 fun b2 _ => ih3 _ b2 b1 (v + a)
    have hn2n1 : ∀ rem2 n2 n1 m, exact3DState (s + 1) rem2 (n2 + 1) n1 m ≤ exact3DState (s + 1) rem2 n2 (n1 + 1) m := by
      intro rem2 n2 n1 m
      refine avgQ_mono (by norm_num) (by norm_num) m fun v hv => ?_
      have hL : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) (n2 + 1) fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 + 1 - b1) + (rem2 - b2)) b2 b1 (v + a)) =
        (1 - 1 / 8) * (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a)) +
        (1 / 8) * (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 (b1 + 1) (v + a)) := by
        simp only [avgQ]
        rw [← avgQ_mul_left (1 / 8) (1 - 1 / 8), ← avgQ_mul_left (1 / 8) (1 / 8), ← avgQ_add]
        refine avgQ_congr (1 / 8) n1 fun a _ => ?_
        have hsub1 : (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 + 1 - b1) + (rem2 - b2)) b2 b1 (v + a)) =
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a) :=
          avgQ_congr (1 / 8) n2 fun b1 hb1 => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [show (m - v) + (n1 - a) + (n2 + 1 - b1) + (rem2 - b2) =
                    ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
        have hsub2 : (avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 + 1 - (b1 + 1)) + (rem2 - b2)) b2 (b1 + 1) (v + a)) =
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 (b1 + 1) (v + a) :=
          avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [Nat.add_sub_add_right]
        rw [hsub1, hsub2]; ring
      have hR : (avgQ (1 / 8) (n1 + 1) fun a => probMidCov 0 m v (n1 + 1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 + 1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a)) =
        (1 - 1 / 8) * (avgQ (1 / 8) n1 fun a => probMidCov 0 m v ((n1 - a) + 1) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a)) +
        (1 / 8) * (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 ((v + a) + 1)) := by
        simp only [avgQ]
        congr 1
        · congr 1; refine avgQ_congr (1 / 8) n1 fun a ha => ?_
          rw [show n1 + 1 - a = (n1 - a) + 1 by omega]
          congr 1; refine avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [show (m - v) + ((n1 - a) + 1) + (n2 - b1) + (rem2 - b2) =
                    ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
        · congr 1; refine avgQ_congr (1 / 8) n1 fun a _ => ?_
          rw [Nat.add_sub_add_right]
          exact congrArg (probMidCov 0 m v (n1 - a) * ·)
            (avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
              rw [show v + (a + 1) = (v + a) + 1 by omega])
      rw [hL, hR]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      · exact avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
          mul_le_mul_of_nonneg_right (probMidCov_mono_r 0 m v (n1 - a))
            (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
              avgQ_nonneg (by norm_num) (by norm_num) rem2 fun _ _ => exact3DState_nonneg s _ _ _ _)
      · exact avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
          mul_le_mul_of_nonneg_left
            (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 _ =>
              avgQ_mono (by norm_num) (by norm_num) rem2 fun b2 _ => ih4 _ b2 b1 (v + a))
            (probMidCov_nonneg 0 m v (n1 - a))
    have hn1m : ∀ rem2 n2 n1 m, exact3DState (s + 1) rem2 n2 (n1 + 1) m ≤ exact3DState (s + 1) rem2 n2 n1 (m + 1) := by
      intro rem2 n2 n1 m
      have hL : exact3DState (s + 1) rem2 n2 (n1 + 1) m =
        (1 - 1 / 8) * (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v ((n1 - a) + 1) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a)) +
        (1 / 8) * (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 ((v + a) + 1)) := by
        simp only [exact3DState, avgQ]
        rw [← avgQ_mul_left (1 / 8) (1 - 1 / 8), ← avgQ_mul_left (1 / 8) (1 / 8), ← avgQ_add]
        refine avgQ_congr (1 / 8) m fun v _ => ?_
        congr 1
        · congr 1; refine avgQ_congr (1 / 8) n1 fun a ha => ?_
          rw [show n1 + 1 - a = (n1 - a) + 1 by omega]
          congr 1; refine avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [show (m - v) + ((n1 - a) + 1) + (n2 - b1) + (rem2 - b2) =
                    ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
        · congr 1; refine avgQ_congr (1 / 8) n1 fun a _ => ?_
          rw [Nat.add_sub_add_right]
          exact congrArg (probMidCov 0 m v (n1 - a) * ·)
            (avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
              rw [show v + (a + 1) = (v + a) + 1 by omega])
      have hR : exact3DState (s + 1) rem2 n2 n1 (m + 1) =
        (1 - 1 / 8) * (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s (((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1) b2 b1 (v + a)) +
        (1 / 8) * (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) (v + 1) (n1 - a) *
          avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) rem2 fun b2 =>
            exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 ((v + a) + 1)) := by
        simp only [exact3DState, avgQ]
        congr 1
        · congr 1; refine avgQ_congr (1 / 8) m fun v hv => avgQ_congr (1 / 8) n1 fun a _ => ?_
          congr 1; refine avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [show (m + 1 - v) + (n1 - a) + (n2 - b1) + (rem2 - b2) =
                    ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) + 1 by omega]
        · congr 1; refine avgQ_congr (1 / 8) m fun v _ => avgQ_congr (1 / 8) n1 fun a _ => ?_
          congr 1; refine avgQ_congr (1 / 8) n2 fun b1 _ => avgQ_congr (1 / 8) rem2 fun b2 _ => by
            rw [Nat.add_sub_add_right, show (v + 1) + a = (v + a) + 1 by omega]
      rw [hL, hR]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      · exact avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
          avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
            mul_le_mul_of_nonneg_right (probMidCov_ext_le_other 0 m v (n1 - a) hv)
              (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                avgQ_nonneg (by norm_num) (by norm_num) rem2 fun _ _ => exact3DState_nonneg s _ _ _ _)
      · exact avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
          avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
            mul_le_mul_of_nonneg_right (probMidCov_mono_v 0 m v (n1 - a))
              (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                avgQ_nonneg (by norm_num) (by norm_num) rem2 fun _ _ => exact3DState_nonneg s _ _ _ _)
    exact ⟨hrem, hr2n2, hn2n1, hn1m⟩

/-- Exact Row 1 (`s = 1`, `W_1 = 64`, `n1_1 = 0`) + Row 0 (`s = 0`, `W_0 = 8`) 3D direct coverage. -/
def exact3DRow1 (rem1 b0 m1 : Nat) : ℚ :=
  avgQ (1 / 8) m1 fun v1 =>
    probMidCov 0 m1 v1 0 *
      avgQ (1 / 8) b0 fun b1 =>
        avgQ (1 / 8) rem1 fun b2 =>
          exact3DState 14 ((m1 - v1) + (b0 - b1) + (rem1 - b2)) b2 b1 v1

/-- Exact `u = 3, R_mid = 16` direct coverage at load `q`. -/
def exact3D (q : Nat) : ℚ :=
  avgQ (1 / 8) q fun m0 =>
    avgQ (1 / 8) m0 fun v0 =>
      probMidCov 0 m0 v0 0 *
        avgQ (1 / 8) (q - m0) fun b0 =>
          exact3DRow1 ((m0 - v0) + ((q - m0) - b0)) b0 v0

theorem exact3DRow1_eq_state15 (rem1 b0 m1 : Nat) :
    exact3DRow1 rem1 b0 m1 = exact3DState 15 rem1 b0 0 m1 := by
  unfold exact3DRow1
  conv_rhs => unfold exact3DState
  simp only [avgQ, Nat.sub_zero, Nat.add_zero]

theorem exact3D_nonneg (q : Nat) : 0 ≤ exact3D q := by
  refine avgQ_nonneg (by norm_num) (by norm_num) q fun m0 _ =>
    avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ =>
      mul_nonneg (probMidCov_nonneg 0 m0 v0 0)
        (avgQ_nonneg (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
          rw [exact3DRow1_eq_state15]; exact exact3DState_nonneg 15 _ b0 0 v0)

theorem exact3D_le_one (q : Nat) : exact3D q ≤ 1 := by
  refine avgQ_le_one (by norm_num) (by norm_num) q fun m0 _ =>
    avgQ_le_one (by norm_num) (by norm_num) m0 fun v0 _ =>
      mul_le_one₀ (probMidCov_le_one 0 m0 v0 0)
        (avgQ_nonneg (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
          rw [exact3DRow1_eq_state15]; exact exact3DState_nonneg 15 _ b0 0 v0)
        (avgQ_le_one (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
          rw [exact3DRow1_eq_state15]; exact exact3DState_le_one 15 _ b0 0 v0)

/-- **Exact Monotonicity of `exact3D` in `q` (`Monotone exact3D`)**! -/
theorem exact3D_mono : Monotone exact3D := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step q _ ih =>
    refine ih.trans ?_
    have h15 := exact3DState_mono_all 15
    -- Note: exact3D q = avgQ (1/8) q (fun m0 => avgQ (1/8) m0 (fun v0 => probMidCov 0 m0 v0 0 * avgQ (1/8) (q - m0) (fun b0 => exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0)))
    -- Split the (q+1)-th trial in exact3D (q + 1): with prob 7/8 it goes to q - m0; with prob 1/8 it goes to m0!
    have hEq : ∀ n, exact3D n = avgQ (1 / 8) n fun m0 => avgQ (1 / 8) m0 fun v0 =>
        probMidCov 0 m0 v0 0 * avgQ (1 / 8) (n - m0) fun b0 =>
          exact3DState 15 ((m0 - v0) + (n - m0 - b0)) b0 0 v0 := fun n => by
      unfold exact3D
      refine avgQ_congr (1 / 8) n fun m0 _ => avgQ_congr (1 / 8) m0 fun v0 _ =>
        congrArg (probMidCov 0 m0 v0 0 * ·) (avgQ_congr (1 / 8) (n - m0) fun b0 _ => exact3DRow1_eq_state15 _ b0 v0)
    rw [hEq q, hEq (q + 1)]
    conv_rhs => rw [avgQ]
    -- Part 1 (7/8): (q + 1 - m0) = (q - m0) + 1 gives extra trial in b0
    have hPart1 : (avgQ (1 / 8) q fun m0 => avgQ (1 / 8) m0 fun v0 =>
        probMidCov 0 m0 v0 0 * avgQ (1 / 8) (q - m0) fun b0 =>
          exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0) ≤
      (avgQ (1 / 8) q fun m0 => avgQ (1 / 8) m0 fun v0 =>
        probMidCov 0 m0 v0 0 * avgQ (1 / 8) (q + 1 - m0) fun b0 =>
          exact3DState 15 ((m0 - v0) + (q + 1 - m0 - b0)) b0 0 v0) := by
      refine avgQ_mono (by norm_num) (by norm_num) q fun m0 hm0 =>
        avgQ_mono (by norm_num) (by norm_num) m0 fun v0 _ =>
          mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 m0 v0 0)
      rw [show q + 1 - m0 = (q - m0) + 1 by omega]
      conv_rhs => rw [avgQ]
      have hA : avgQ (1 / 8) (q - m0) (fun b0 => exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0) ≤
          avgQ (1 / 8) (q - m0) (fun b0 => exact3DState 15 ((m0 - v0) + (q - m0 + 1 - b0)) b0 0 v0) :=
        avgQ_mono (by norm_num) (by norm_num) (q - m0) fun b0 hb0 => by
          rw [show (m0 - v0) + (q - m0 + 1 - b0) = ((m0 - v0) + (q - m0 - b0)) + 1 by omega]
          exact h15.1 _ b0 0 v0
      have hB : avgQ (1 / 8) (q - m0) (fun b0 => exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0) ≤
          avgQ (1 / 8) (q - m0) (fun b0 => exact3DState 15 ((m0 - v0) + (q - m0 + 1 - (b0 + 1))) (b0 + 1) 0 v0) :=
        avgQ_mono (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
          rw [Nat.add_sub_add_right]
          exact (h15.1 _ b0 0 v0).trans (h15.2.1 _ b0 0 v0)
      linarith
    -- Part 2 (1/8): m0 + 1 gives extra trial in v0 (7/8 other leaf + rem+1, 1/8 same leaf v0+1)
    have hPart2 : (avgQ (1 / 8) q fun m0 => avgQ (1 / 8) m0 fun v0 =>
        probMidCov 0 m0 v0 0 * avgQ (1 / 8) (q - m0) fun b0 =>
          exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0) ≤
      (avgQ (1 / 8) q fun m0 => avgQ (1 / 8) (m0 + 1) fun v0 =>
        probMidCov 0 (m0 + 1) v0 0 * avgQ (1 / 8) (q + 1 - (m0 + 1)) fun b0 =>
          exact3DState 15 ((m0 + 1 - v0) + (q + 1 - (m0 + 1) - b0)) b0 0 v0) := by
      refine avgQ_mono (by norm_num) (by norm_num) q fun m0 _ => ?_
      conv_rhs => rw [avgQ]
      simp only [Nat.add_sub_add_right]
      have hA : (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0 * avgQ (1 / 8) (q - m0) fun b0 =>
            exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0) ≤
          (avgQ (1 / 8) m0 fun v0 => probMidCov 0 (m0 + 1) v0 0 * avgQ (1 / 8) (q - m0) fun b0 =>
            exact3DState 15 ((m0 + 1 - v0) + (q - m0 - b0)) b0 0 v0) :=
        avgQ_mono (by norm_num) (by norm_num) m0 fun v0 hv0 =>
          mul_le_mul (probMidCov_mono_other 0 m0 v0 0 hv0)
            (avgQ_mono (by norm_num) (by norm_num) (q - m0) fun b0 _ => by
              rw [show (m0 + 1 - v0) + (q - m0 - b0) = ((m0 - v0) + (q - m0 - b0)) + 1 by omega]
              exact h15.1 _ b0 0 v0)
            (avgQ_nonneg (by norm_num) (by norm_num) (q - m0) fun _ _ => exact3DState_nonneg 15 _ _ _ _)
            (probMidCov_nonneg 0 (m0 + 1) v0 0)
      have hB : (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0 * avgQ (1 / 8) (q - m0) fun b0 =>
            exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 v0) ≤
          (avgQ (1 / 8) m0 fun v0 => probMidCov 0 (m0 + 1) (v0 + 1) 0 * avgQ (1 / 8) (q - m0) fun b0 =>
            exact3DState 15 ((m0 - v0) + (q - m0 - b0)) b0 0 (v0 + 1)) :=
        avgQ_mono (by norm_num) (by norm_num) m0 fun v0 _ =>
          mul_le_mul (probMidCov_mono_v 0 m0 v0 0)
            (avgQ_mono (by norm_num) (by norm_num) (q - m0) fun b0 _ =>
              (h15.1 _ b0 0 v0).trans ((h15.2.1 _ b0 0 v0).trans ((h15.2.2.1 _ b0 0 v0).trans (h15.2.2.2 _ b0 0 v0))))
            (avgQ_nonneg (by norm_num) (by norm_num) (q - m0) fun _ _ => exact3DState_nonneg 15 _ _ _ _)
            (probMidCov_nonneg 0 (m0 + 1) (v0 + 1) 0)
      linarith
    linarith

/-! ### 3. Exact 1D Matrix-Power Domination (`exact3D q ≤ exact1D q`) -/

/-- Unbounded-`rem2` 3D recurrence (`b2 ~ Bin(q, 1/8)` always). -/
def exact3DDom (q : Nat) : Nat → Nat → Nat → Nat → ℚ
  | 0, _, _, m => exactGLeaf m
  | s + 1, n2, n1, m =>
    exactWloc m n1 fun mp =>
      avgQ (1 / 8) n2 fun b1 =>
        avgQ (1 / 8) q fun b2 =>
          exact3DDom q s b2 b1 mp

/-- Exact 1D matrix-power recurrence `H_s(q, m)` (`s = 0..14`). -/
def exact1DRow (q : Nat) : Nat → Nat → ℚ
  | 0, m => exactGLeaf m
  | s + 1, m =>
    avgQ (1 / 64) q fun n1 =>
      exactWloc m n1 fun mp => exact1DRow q s mp

/-- Exact 1D Row 1 + Row 0 closure matching `DPCore.eval1D160`. -/
def exact1D (q : Nat) : ℚ :=
  avgQ (1 / 8) q fun m0 =>
    avgQ (1 / 8) m0 fun v0 =>
      probMidCov 0 m0 v0 0 *
        avgQ (1 / 8) v0 fun v1 =>
          probMidCov 0 v0 v1 0 * exact1DRow q 14 v1

theorem exact3DDom_nonneg (q s n2 n1 m : Nat) : 0 ≤ exact3DDom q s n2 n1 m := by
  induction s generalizing n2 n1 m with
  | zero => exact exactGLeaf_nonneg m
  | succ s ih =>
    refine exactWloc_nonneg m n1 fun mp _ =>
      avgQ_nonneg (by norm_num) (by norm_num) n2 fun b1 _ =>
        avgQ_nonneg (by norm_num) (by norm_num) q fun b2 _ => ih b2 b1 mp

theorem exact3DDom_mono_all (q s : Nat) :
    (∀ n2 n1 m, exact3DDom q s n2 n1 m ≤ exact3DDom q s (n2 + 1) n1 m) ∧
    (∀ n2 n1 m, exact3DDom q s n2 n1 m ≤ exact3DDom q s n2 (n1 + 1) m) ∧
    (∀ n2 n1 m, exact3DDom q s n2 n1 m ≤ exact3DDom q s n2 n1 (m + 1)) := by
  induction s with
  | zero =>
    exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ m => exactGLeaf_mono (Nat.le_succ m)⟩
  | succ s ih =>
    rcases ih with ⟨ih2, ih1, ihm⟩
    have hm_n2 : ∀ n2 n1 m, exact3DDom q (s + 1) n2 n1 m ≤ exact3DDom q (s + 1) (n2 + 1) n1 m := by
      intro n2 n1 m
      refine avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
        avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
          mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 m v (n1 - a))
      exact avgQ_le_avgQ_succ (by norm_num) (by norm_num) n2 fun b1 _ =>
        avgQ_mono (by norm_num) (by norm_num) q fun b2 _ => ih1 b2 b1 (v + a)
    have hm_n1 : ∀ n2 n1 m, exact3DDom q (s + 1) n2 n1 m ≤ exact3DDom q (s + 1) n2 (n1 + 1) m := by
      intro n2 n1 m
      refine avgQ_mono (by norm_num) (by norm_num) m fun v _ => ?_
      simp only [avgQ]
      have hA : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * avgQ (1 / 8) n2 fun b1 =>
            avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + a)) ≤
          (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 + 1 - a) * avgQ (1 / 8) n2 fun b1 =>
            avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + a)) :=
        avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
          mul_le_mul_of_nonneg_right
            (by rw [show n1 + 1 - a = (n1 - a) + 1 by omega]; exact probMidCov_mono_r 0 m v (n1 - a))
            (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
              avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDom_nonneg q s _ _ _)
      have hB : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * avgQ (1 / 8) n2 fun b1 =>
            avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + a)) ≤
          (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 + 1 - (a + 1)) * avgQ (1 / 8) n2 fun b1 =>
            avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + (a + 1))) :=
        avgQ_mono (by norm_num) (by norm_num) n1 fun a _ => by
          rw [Nat.add_sub_add_right, show v + (a + 1) = (v + a) + 1 by omega]
          exact mul_le_mul_of_nonneg_left
            (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 _ =>
              avgQ_mono (by norm_num) (by norm_num) q fun b2 _ => ihm b2 b1 (v + a))
            (probMidCov_nonneg 0 m v (n1 - a))
      linarith
    have hm_m : ∀ n2 n1 m, exact3DDom q (s + 1) n2 n1 m ≤ exact3DDom q (s + 1) n2 n1 (m + 1) := by
      intro n2 n1 m
      simp only [exact3DDom, exactWloc, avgQ]
      have hA : (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
            avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + a)) ≤
          (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) v (n1 - a) *
            avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + a)) :=
        avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
          avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
            mul_le_mul_of_nonneg_right (probMidCov_mono_other 0 m v (n1 - a) hv)
              (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDom_nonneg q s _ _ _)
      have hB : (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
            avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + a)) ≤
          (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) (v + 1) (n1 - a) *
            avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDom q s b2 b1 (v + 1 + a)) :=
        avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
          avgQ_mono (by norm_num) (by norm_num) n1 fun a _ => by
            rw [show v + 1 + a = (v + a) + 1 by omega]
            exact mul_le_mul (probMidCov_mono_v 0 m v (n1 - a))
              (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 _ =>
                avgQ_mono (by norm_num) (by norm_num) q fun b2 _ => ihm b2 b1 (v + a))
              (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDom_nonneg q s _ _ _)
              (probMidCov_nonneg 0 (m + 1) (v + 1) (n1 - a))
      linarith
    exact ⟨hm_n2, hm_n1, hm_m⟩

theorem exact3DDom_mono_n2_le (q s n1 m : Nat) : Monotone (fun n2 => exact3DDom q s n2 n1 m) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((exact3DDom_mono_all q s).1 _ n1 m)

/-- **Step A**: `exact3DState s rem2 n2 n1 m ≤ exact3DDom q s n2 n1 m` whenever `rem2 + n2 + n1 + m ≤ q`. -/
theorem exact3DState_le_dom (q s : Nat) :
    ∀ rem2 n2 n1 m, rem2 + n2 + n1 + m ≤ q → exact3DState s rem2 n2 n1 m ≤ exact3DDom q s n2 n1 m := by
  induction s with
  | zero => intro _ _ _ _ _; exact le_rfl
  | succ s ih =>
    intro rem2 n2 n1 m hsum
    refine avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
      avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
        mul_le_mul_of_nonneg_left
          (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 hb1 => ?_)
          (probMidCov_nonneg 0 m v (n1 - a))
    calc avgQ (1 / 8) rem2 (fun b2 => exact3DState s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a))
        ≤ avgQ (1 / 8) rem2 (fun b2 => exact3DDom q s b2 b1 (v + a)) :=
          avgQ_mono (by norm_num) (by norm_num) rem2 fun b2 hb2 =>
            ih _ b2 b1 (v + a) (by omega)
      _ ≤ avgQ (1 / 8) q (fun b2 => exact3DDom q s b2 b1 (v + a)) :=
          avgQ_mono_n (by norm_num) (by norm_num) (exact3DDom_mono_n2_le q s b1 (v + a)) (by omega)

/-- **Step B (Exact Algebraic Collapse)**: averaging `exact3DDom` over `n2 ~ Bin(q, 1/8)` equals `exact1DRow`! -/
theorem exact3DDom_avg_n2 (q s n1 m : Nat) :
    avgQ (1 / 8) q (fun n2 => exact3DDom q s n2 n1 m) =
      match s with
      | 0 => exactGLeaf m
      | s' + 1 => exactWloc m n1 fun mp => exact1DRow q s' mp := by
  induction s generalizing n1 m with
  | zero => simp [exact3DDom, avgQ_const]
  | succ s ih =>
    simp only [exact3DDom, exactWloc]
    rw [avgQ_comm]
    refine avgQ_congr (1 / 8) m fun v _ => ?_
    rw [avgQ_comm]
    refine avgQ_congr (1 / 8) n1 fun a _ => ?_
    rw [avgQ_mul_left]
    congr 1
    rw [avgQ_thin]
    have h64 : (1 / 8 : ℚ) * (1 / 8 : ℚ) = 1 / 64 := by norm_num
    rw [h64]
    cases s with
    | zero => simp only [exact3DDom, exact1DRow, avgQ_const]
    | succ s' =>
      simp only [exact1DRow]
      refine avgQ_congr (1 / 64) q fun b1 _ => ih b1 (v + a)

/-- **Master 1D Domination Theorem**: `exact3D q ≤ exact1D q` for EVERY `q : Nat`! -/
theorem exact3D_le_exact1D (q : Nat) : exact3D q ≤ exact1D q := by
  unfold exact3D exact1D
  refine avgQ_mono (by norm_num) (by norm_num) q fun m0 hm0 =>
    avgQ_mono (by norm_num) (by norm_num) m0 fun v0 hv0 =>
      mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 m0 v0 0)
  have h1 : avgQ (1 / 8) (q - m0) (fun b0 => exact3DRow1 ((m0 - v0) + (q - m0 - b0)) b0 v0) ≤
      avgQ (1 / 8) (q - m0) (fun b0 => exact3DDom q 15 b0 0 v0) :=
    avgQ_mono (by norm_num) (by norm_num) (q - m0) fun b0 hb0 => by
      rw [exact3DRow1_eq_state15]
      exact exact3DState_le_dom q 15 _ b0 0 v0 (by omega)
  have h2 : avgQ (1 / 8) (q - m0) (fun b0 => exact3DDom q 15 b0 0 v0) ≤
      avgQ (1 / 8) q (fun b0 => exact3DDom q 15 b0 0 v0) :=
    avgQ_mono_n (by norm_num) (by norm_num) (exact3DDom_mono_n2_le q 15 0 v0) (by omega)
  have h3 : avgQ (1 / 8) q (fun b0 => exact3DDom q 15 b0 0 v0) =
      avgQ (1 / 8) v0 (fun v1 => probMidCov 0 v0 v1 0 * exact1DRow q 14 v1) := by
    rw [exact3DDom_avg_n2 q 15 0 v0]
    simp [exactWloc, avgQ]
  exact h1.trans (h2.trans (le_of_eq h3))

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
