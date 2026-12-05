import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairBridge2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.MaxForm2899Closure
import ShrincsGolfCandidate.RhoGlue.TablesD180
import ShrincsGolfCandidate.RhoGlue.KernelFoldB2

namespace ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Ext2899

private theorem pcwMask_eq :
    D180.Codebook.pcwMask = ShrincsGolfCandidate.Bgs4.Codebook.pcwMask := rfl

private theorem pcwKeep_eq (r : Fin BGS_N) :
    D180.Codebook.pcwKeep r.val = ShrincsGolfCandidate.Bgs4.pcwKeep r.val := by
  unfold D180.Codebook.pcwKeep
  rw [pcwMask_eq, ← ShrincsGolfCandidate.Bgs4.Codebook.pcwKeep_eq_testBit r.val (by
    have := r.isLt; unfold BGS_N at this; omega)]

private theorem bgsCap_eq : ∀ j, D180.bgsCap j = ShrincsGolfCandidate.Bgs4.bgsCap j
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => rfl

private theorem convSpec_eq {f g : ℕ → ℕ} (hfg : ∀ s, f s = g s) (k s : ℕ) :
    D180.Codebook.convSpec k f s = ShrincsGolfCandidate.Bgs4.Codebook.convSpec k g s := by
  unfold D180.Codebook.convSpec ShrincsGolfCandidate.Bgs4.Codebook.convSpec
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp [hfg]

private theorem bgsDp_eq : ∀ m s, D180.Codebook.bgsDp m s = ShrincsGolfCandidate.Bgs4.Codebook.bgsDp m s
  | 0, _ => rfl
  | m + 1, s => by
    unfold D180.Codebook.bgsDp ShrincsGolfCandidate.Bgs4.Codebook.bgsDp
    rw [bgsCap_eq (5 - m)]
    exact convSpec_eq (bgsDp_eq m) _ s

private theorem bgsUnrankStep_eq (m_rem rem : ℕ) :
    ∀ fuel r d,
      D180.Codebook.bgsUnrankStep m_rem rem r d fuel =
        ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankStep m_rem rem r d fuel
  | 0, _, _ => rfl
  | fuel + 1, r, d => by
    unfold D180.Codebook.bgsUnrankStep ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankStep
    simp only [bgsDp_eq]
    by_cases h1 : d ≤ rem
    · simp only [h1, ite_true]
      by_cases h2 : r < ShrincsGolfCandidate.Bgs4.Codebook.bgsDp m_rem (rem - d)
      · simp only [h2, ite_true]
      · simp only [h2, ite_false]
        exact bgsUnrankStep_eq m_rem rem fuel _ _
    · simp only [h1, ite_false]
      by_cases h2 : r < 0
      · simp only [h2, ite_true]
      · simp only [h2, ite_false]
        exact bgsUnrankStep_eq m_rem rem fuel _ _

private theorem bgsUnrankRec_eq :
    ∀ m rem r (i : Fin m),
      D180.Codebook.bgsUnrankRec m rem r i =
        ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankRec m rem r i
  | 0, _, _, i => Fin.elim0 i
  | 1, _, _, _ => rfl
  | m + 2, rem, r, i => by
    unfold D180.Codebook.bgsUnrankRec ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankRec
    dsimp only
    rw [bgsCap_eq (5 - (m + 1)), bgsUnrankStep_eq (m + 1) rem]
    cases ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankStep (m + 1) rem r 0
        (ShrincsGolfCandidate.Bgs4.bgsCap (5 - (m + 1)) + 1) with
    | mk d r' =>
      dsimp only
      split_ifs
      · rfl
      · exact bgsUnrankRec_eq (m + 1) (rem - d) r' _

private noncomputable def eCode : Fin BGS_NK ≃ ShrincsGolfCandidate.RhoGlue.D180.KC :=
  Equiv.ofBijective
    (fun k => ⟨ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [pcwKeep_eq]; exact ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin_keep k⟩⟩)
    ⟨fun a b h => ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin_inj (congrArg Subtype.val h),
     fun ⟨r, hr⟩ => by
       have hr' : ShrincsGolfCandidate.Bgs4.pcwKeep r.val = true := by
         rw [← pcwKeep_eq r]; exact (Finset.mem_filter.mp hr).2
       obtain ⟨k, hk⟩ := ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin_surj_kept r hr'
       exact ⟨k, Subtype.ext hk⟩⟩

attribute [local irreducible] D180.Codebook.bgsUnrankRec ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrankRec

private theorem bgsUnrank_val_eq (r : Fin BGS_N) (i : Fin 6) :
    (D180.Codebook.bgsUnrank r i).val = (ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank r i).val := by
  unfold D180.Codebook.bgsUnrank ShrincsGolfCandidate.Bgs4.Codebook.bgsUnrank
  exact bgsUnrankRec_eq 6 BGS_E r.val i

private theorem digK_eCode (k : Fin BGS_NK) :
    ShrincsGolfCandidate.RhoGlue.D180.digK (eCode k) = Ext12.dig9 k := by
  funext i
  have h1 : (eCode k).val = ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k := rfl
  unfold ShrincsGolfCandidate.RhoGlue.D180.digK Ext12.dig9 ShrincsGolfCandidate.Bgs4.Codebook.d180Unrank
  rw [h1]
  exact bgsUnrank_val_eq (ShrincsGolfCandidate.Bgs4.Codebook.d180SelFin k) i

private noncomputable def eBody :
    ShrincsGolfCandidate.RhoB2.Body 16 (Fin BGS_NK) ≃
    ShrincsGolfCandidate.RhoB2.Body 16 ShrincsGolfCandidate.RhoGlue.D180.KC :=
  Equiv.prodCongr (Equiv.refl (Fin 16))
    (Equiv.prodCongr (Equiv.refl (Fin 9 → Fin 32)) (Equiv.arrowCongr (Equiv.refl (Fin 9)) eCode))

private theorem openOwnerNat_eBody (b : ShrincsGolfCandidate.RhoB2.Body 16 (Fin BGS_NK)) :
    ∀ k : ℕ, ShrincsGolfCandidate.RhoB2.openOwnerNat (eBody b) k =
      ShrincsGolfCandidate.RhoB2.openOwnerNat b k
  | 0 => rfl
  | k + 1 => by
    simp only [ShrincsGolfCandidate.RhoB2.openOwnerNat]
    split_ifs
    · rw [openOwnerNat_eBody b k]; rfl
    · rfl

private theorem req_dig9_iff (l1 l2 : Fin 32) (c1 c2 : Fin BGS_NK) (i : Fin 6) :
    ShrincsGolfCandidate.RhoB2.req Ext12.dig9 (l1, c1) (l2, c2) i ↔
      ShrincsGolfCandidate.RhoB2.req ShrincsGolfCandidate.RhoGlue.D180.digK (l1, eCode c1) (l2, eCode c2) i := by
  unfold ShrincsGolfCandidate.RhoB2.req
  rw [digK_eCode c1, digK_eCode c2]

private theorem coveredBy_dig9_iff {q : ℕ}
    (pri : Fin q → ShrincsGolfCandidate.RhoB2.Body 16 (Fin BGS_NK))
    (t : ShrincsGolfCandidate.RhoB2.Body 16 (Fin BGS_NK)) :
    ShrincsGolfCandidate.RhoB2.coveredBy Ext12.dig9 pri t ↔
      ShrincsGolfCandidate.RhoB2.coveredBy ShrincsGolfCandidate.RhoGlue.D180.digK
        (Equiv.arrowCongr (Equiv.refl (Fin q)) eBody pri) (eBody t) := by
  unfold ShrincsGolfCandidate.RhoB2.coveredBy ShrincsGolfCandidate.RhoB2.coveredAtLayer
  refine forall_congr' fun s => forall_congr' fun i => exists_congr fun a => and_congr ?_ ?_
  · change ShrincsGolfCandidate.RhoB2.openOwnerNat (pri a) s.val =
      ShrincsGolfCandidate.RhoB2.openOwnerNat t s.val ↔
      ShrincsGolfCandidate.RhoB2.openOwnerNat (eBody (pri a)) s.val =
        ShrincsGolfCandidate.RhoB2.openOwnerNat (eBody t) s.val
    rw [openOwnerNat_eBody, openOwnerNat_eBody]
  · exact req_dig9_iff _ _ _ _ i

private theorem pairCount_dig9_eq_digK (q : ℕ) :
    ShrincsGolfCandidate.RhoB2.pairCount Ext12.dig9 16 q =
      ShrincsGolfCandidate.RhoB2.pairCount ShrincsGolfCandidate.RhoGlue.D180.digK 16 q := by
  classical
  unfold ShrincsGolfCandidate.RhoB2.pairCount
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) eBody) _ _ fun pri => ?_
  refine Fintype.sum_equiv eBody _ _ fun t1 => ?_
  refine Fintype.sum_equiv eBody _ _ fun t2 => ?_
  by_cases h : ShrincsGolfCandidate.RhoB2.coveredBy Ext12.dig9 pri t1 ∧
      ShrincsGolfCandidate.RhoB2.coveredBy Ext12.dig9 pri t2
  · have h' := (and_congr (coveredBy_dig9_iff pri t1) (coveredBy_dig9_iff pri t2)).mp h
    rw [if_pos h, if_pos h']
  · have h' : ¬ (ShrincsGolfCandidate.RhoB2.coveredBy ShrincsGolfCandidate.RhoGlue.D180.digK
        (Equiv.arrowCongr (Equiv.refl (Fin q)) eBody pri) (eBody t1) ∧
      ShrincsGolfCandidate.RhoB2.coveredBy ShrincsGolfCandidate.RhoGlue.D180.digK
        (Equiv.arrowCongr (Equiv.refl (Fin q)) eBody pri) (eBody t2)) :=
      fun x => h ((and_congr (coveredBy_dig9_iff pri t1) (coveredBy_dig9_iff pri t2)).mpr x)
    rw [if_neg h, if_neg h']

private theorem exactPairCover_dig9_eq_digK (q : ℕ) :
    ShrincsGolfCandidate.RhoB2.exactPairCover Ext12.dig9 16 q =
      ShrincsGolfCandidate.RhoB2.exactPairCover ShrincsGolfCandidate.RhoGlue.D180.digK 16 q := by
  unfold ShrincsGolfCandidate.RhoB2.exactPairCover ShrincsGolfCandidate.RhoB2.pairCoverQ
  have hcard : Fintype.card (ShrincsGolfCandidate.RhoB2.Body 16 (Fin BGS_NK)) =
      Fintype.card (ShrincsGolfCandidate.RhoB2.Body 16 ShrincsGolfCandidate.RhoGlue.D180.KC) :=
    Fintype.card_congr eBody
  rw [pairCount_dig9_eq_digK q, hcard]

theorem hB2_2899 : Ext12.HB2Hyp := by
  intro q _ _
  rw [Ext12.pairCoverR_eq, exactPairCover_dig9_eq_digK]
  exact ShrincsGolfCandidate.RhoGlue.D180.exactPairCover_le_D180
    ShrincsGolfCandidate.RhoGlue.kernelFold_tkD180 q

end ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly
