import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs

/-!
# EXT-9: the 2,883 B (`9L5`) core codebook and EXT-4's self-contained `D180` codebook agree

EXT-6's core `Codebook` (`ShrincsGolfCandidate.Bgs4.Codebook`) and EXT-4's `D180/Codebook.lean`
(`ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook`) both carry a verbatim copy of the Wave D suffix DP and
lexicographic unranking (`convWin`, `bgsDp`, `bgsUnrankStep`, `bgsUnrankRec`, `bgsUnrank`), with the same caps
`c = [5,6,7,6,5,8]` (`6` levels, `Fin 6`), `E = 14`, `N = 6804`, `BGS_NP = 2300`, and the same 851 B keep mask literal.
This file proves that, so EXT-4's inclusion–exclusion certificate (`D180.BgsLocal.ieLocalSum`, stated over EXT-4's
`keptRanks`/`bgsUnrank`) is about the codewords the 2,883 B scheme actually uses:

* `bgsUnrank_core_eq` : core `bgsUnrank r = D180.bgsUnrank r` (structural induction on the identical equations);
* `pcwMask_core_eq`   : the two keep-mask literals are equal;
* `kr9 k`             : the core select map `d180SelFin k`, viewed in EXT-4's `Fin BGS_N`; it lands in
                        `D180.BgsLocal.keptRanks` and is injective, so `keptEquiv9 : Fin 2300 ≃ keptRanks`;
* `d180Unrank_eq_kr9` : core `d180Unrank k = D180.bgsUnrank (kr9 k)` (the digits of `Scheme.layerCw`).

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899

theorem bgsCap_core_eq (n : Nat) : ShrincsGolfCandidate.Bgs4.bgsCap n = D180.bgsCap n := by
  rcases n with _ | _ | _ | _ | _ | n <;> rfl

theorem bgsE_core_eq : ShrincsGolfCandidate.Bgs4.BGS_E = D180.BGS_E := rfl

theorem bgsN_core_eq : ShrincsGolfCandidate.Bgs4.BGS_N = D180.BGS_N := rfl

theorem bgsNP_core_eq : ShrincsGolfCandidate.Bgs4.BGS_NP = D180.BGS_NK := rfl

theorem bgsValid_core_iff (v : ShrincsGolfCandidate.Bgs4.Codebook.BgsDigits) :
    ShrincsGolfCandidate.Bgs4.Codebook.bgsValid v ↔ D180.Codebook.bgsValid v := by
  simp only [ShrincsGolfCandidate.Bgs4.Codebook.bgsValid, D180.Codebook.bgsValid,
    ShrincsGolfCandidate.Bgs4.Codebook.bgsSum, D180.Codebook.bgsSum, bgsCap_core_eq, bgsE_core_eq]

theorem convSpec_core_eq (w : Nat) (f : Nat → Nat) (s : Nat) :
    ShrincsGolfCandidate.Bgs4.Codebook.convSpec w f s = D180.Codebook.convSpec w f s := rfl

theorem bgsDp_core_eq : ∀ m s, ShrincsGolfCandidate.Bgs4.Codebook.bgsDp m s = D180.Codebook.bgsDp m s
  | 0, s => by simp only [ShrincsGolfCandidate.Bgs4.Codebook.bgsDp, D180.Codebook.bgsDp]
  | m + 1, s => by
    rw [ShrincsGolfCandidate.Bgs4.Codebook.bgsDp, D180.Codebook.bgsDp, convSpec_core_eq, bgsCap_core_eq]
    have h : ShrincsGolfCandidate.Bgs4.Codebook.bgsDp m = D180.Codebook.bgsDp m := funext (bgsDp_core_eq m)
    rw [h]

theorem bgsUnrankStep_core_eq (m rem : Nat) : ∀ fuel r d,
    ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankStep m rem r d fuel = D180.Codebook.bgsUnrankStep m rem r d fuel
  | 0, r, d => by simp only [ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankStep, D180.Codebook.bgsUnrankStep]
  | fuel + 1, r, d => by
    simp only [ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankStep, D180.Codebook.bgsUnrankStep, bgsDp_core_eq,
      bgsUnrankStep_core_eq m rem fuel]

theorem bgsUnrankRec_core_eq : ∀ (m rem r : Nat) (i : Fin m),
    ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankRec m rem r i = D180.Codebook.bgsUnrankRec m rem r i
  | 0, _, _, i => Fin.elim0 i
  | 1, rem, r, i => by simp only [ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankRec, D180.Codebook.bgsUnrankRec]
  | m + 2, rem, r, i => by
    have hs := bgsUnrankStep_core_eq (m + 1) rem (ShrincsGolfCandidate.Bgs4.bgsCap (5 - (m + 1)) + 1) r 0
    rw [bgsCap_core_eq] at hs
    simp only [ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankRec, D180.Codebook.bgsUnrankRec]
    rw [bgsCap_core_eq, hs]
    generalize D180.Codebook.bgsUnrankStep (m + 1) rem r 0 (D180.bgsCap (5 - (m + 1)) + 1) = p
    obtain ⟨d, r'⟩ := p
    dsimp only
    split_ifs
    · rfl
    · exact bgsUnrankRec_core_eq (m + 1) (rem - d) r' _

/-- The two lexicographic unrankers are the same function (structural induction on the identical definitions). -/
theorem bgsUnrank_core_eq (r : Fin ShrincsGolfCandidate.Bgs4.BGS_N) :
    ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank r = D180.Codebook.bgsUnrank ⟨r.val, r.isLt⟩ := by
  funext j
  unfold ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank D180.Codebook.bgsUnrank
  apply Fin.ext
  dsimp only
  have hE : ShrincsGolfCandidate.Bgs4.BGS_E = D180.BGS_E := rfl
  rw [bgsUnrankRec_core_eq, hE]

/-- The two keep-mask literals are equal. -/
theorem pcwMask_core_eq : ShrincsGolfCandidate.Bgs4.Codebook.pcwMask = D180.Codebook.pcwMask := by
  decide +kernel

/-- The core select map as an element of EXT-4's `Fin BGS_N`. -/
def kr9 (k : Fin ShrincsGolfCandidate.Bgs4.BGS_NP) : Fin D180.BGS_N :=
  ⟨(ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k).val,
    (ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k).isLt⟩

theorem kr9_kept (k : Fin ShrincsGolfCandidate.Bgs4.BGS_NP) : D180.Codebook.pcwKeep (kr9 k).val = true := by
  have h := ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin_keep k
  have hlt : (ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k).val < 8 * 851 :=
    lt_of_lt_of_le (ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k).isLt (by decide)
  rw [ShrincsGolfCandidate.Bgs4.Codebook.pcwKeep_eq_testBit _ hlt, pcwMask_core_eq] at h
  exact h

theorem kr9_mem (k : Fin ShrincsGolfCandidate.Bgs4.BGS_NP) : kr9 k ∈ D180.BgsLocal.keptRanks :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, kr9_kept k⟩

theorem kr9_injective : Function.Injective kr9 := fun _ _ h =>
  ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin_inj (Fin.ext (congrArg Fin.val h))

/-- `kr9` enumerates EXT-4's kept ranks exactly once each. -/
noncomputable def keptEquiv9 : Fin ShrincsGolfCandidate.Bgs4.BGS_NP ≃ {x : Fin D180.BGS_N // x ∈ D180.BgsLocal.keptRanks} :=
  Equiv.ofBijective (fun k => ⟨kr9 k, kr9_mem k⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => kr9_injective (congrArg Subtype.val h), ?_⟩
    rw [Fintype.card_fin, Fintype.card_coe, D180.BgsLocal.card_keptRanks]
    rfl)

theorem keptEquiv9_apply (k : Fin ShrincsGolfCandidate.Bgs4.BGS_NP) : (keptEquiv9 k).1 = kr9 k := rfl

/-- The digits the 2,883 B scheme uses (`Codebook.d180Unrank`, i.e. `Scheme.layerCw`) are EXT-4's
    `bgsUnrank` of the kept rank `kr9 k`. -/
theorem d180Unrank_eq_kr9 (k : Fin ShrincsGolfCandidate.Bgs4.BGS_NP) :
    ShrincsGolfCandidate.Bgs4.Codebook.d180Unrank k = D180.Codebook.bgsUnrank (kr9 k) := by
  unfold ShrincsGolfCandidate.Bgs4.Codebook.d180Unrank
  exact bgsUnrank_core_eq _

end ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.bgsCap_core_eq
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.bgsValid_core_iff
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.bgsUnrank_core_eq
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.pcwMask_core_eq
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.keptEquiv9
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.d180Unrank_eq_kr9
#print axioms ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankEquiv
#print axioms ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank_cap
#print axioms ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank_sum
#print axioms ShrincsGolfCandidate.Bgs4.Codebook.d180Unrank_valid
