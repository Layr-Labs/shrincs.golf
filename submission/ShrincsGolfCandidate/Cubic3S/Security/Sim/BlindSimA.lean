import ShrincsGolfCandidate.Cubic3S.Security.Sim.BlindSimSign
import ShrincsGolfCandidate.Cubic3S.Security.Sim.OverlayLaw

/-!
# Cubic3S Track S3: Universal Finite Domain & `trimmed_eq_realOnSecrets` (`Sim/BlindSimA.lean`)

Port of `Bgs4/Ext2899/BlindSim2899A.lean` onto `Cubic3S`:
- `finite_seed`, `finite_site` (all 10 `Cubic3S.Site` constructors), `finite_wotsLeaf`.
- `interactFootprint`, `verifyFootprint`, `signFootprint`, `hmsgDomain`, and universal `allDomain sgn Q adv`.
- `trimmed_eq_realOnSecrets` and `real_le_realOnSecrets` (eager `sampleFullSecrets M_FTS M_WOTS D` + `fullOverlay`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Lib.FiniteTable
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend

/-! ### 1. Finiteness of `Seed`, `Site`, and `WotsLeaf` -/

private theorem htL_le_32 (l : Nat) (hl : l < D_LAYERS) : htL l ≤ 32 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem htMaxStep_le_128 (l : Nat) (hl : l < D_LAYERS) (ci : Nat) : htMaxStep l ci ≤ 128 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> (unfold htMaxStep htBase htWLo; split_ifs <;> decide)

private theorem ftsRowWidth_le_512 (s : Nat) : ftsRowWidth s ≤ 512 := by
  match s with
  | 0 => decide
  | 1 => decide
  | _ + 2 => simp [ftsRowWidth]

private theorem termCap_le_16 (j : Nat) : termCap j ≤ 16 := by
  match j with
  | 0 | 1 => decide
  | _ + 2 => simp [termCap, CAPS_TERM_2]

private theorem midPhysCap_le_16 (j : Nat) : midPhysCap j ≤ 16 := by
  match j with
  | 0 | 1 => decide
  | _ + 2 => simp [midPhysCap, PHYS_MID_2]

theorem finite_seed : Finite Seed := by
  let enc : Seed → Fin 2 × Fin D_LAYERS × Fin HT_INST × Fin 1024 × Fin 32 := fun s =>
    match s with
    | .fts pos who leaf =>
        have hwho : who.val < 1024 := lt_trans who.isLt (by decide)
        have hlf : leaf.val < 32 := lt_trans leaf.isLt (by decide)
        (0, ⟨0, by decide⟩, pos, ⟨who.val, hwho⟩, ⟨leaf.val, hlf⟩)
    | .ht l tr lf ci =>
        have htr : tr.val < HT_INST :=
          lt_trans (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htTreeBits_le_28 l.val l.isLt)))
            (by decide)
        have hlf : lf.val < 1024 :=
          lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val l.isLt)) (by decide))
        have hci : ci.val < 32 := lt_of_lt_of_le ci.isLt (htL_le_32 l.val l.isLt)
        (1, l, ⟨tr.val, htr⟩, ⟨lf.val, hlf⟩, ⟨ci.val, hci⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  · rcases h with ⟨_, _, rfl, hwho, hlf⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hlf)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rcases h with ⟨_, rfl, htr, hlf, hci⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hci)

theorem finite_site : Finite Site := by
  let enc : Site → Fin 10 × Fin HT_INST × Fin 1024 × Fin 1024 × Fin 32 × Fin 128 × Fin 32 := fun s =>
    match s with
    | .ftsTermLeafGuard pos who leaf step =>
        (0, pos, ⟨who.val, lt_trans who.isLt (by decide)⟩,
          ⟨leaf.val, lt_trans leaf.isLt (by decide)⟩,
          ⟨step.val, lt_trans step.isLt (by decide)⟩, 0, 0)
    | .ftsTermLeaf pos who leaf =>
        (1, pos, ⟨who.val, lt_trans who.isLt (by decide)⟩,
          ⟨leaf.val, lt_trans leaf.isLt (by decide)⟩, 0, 0, 0)
    | .ftsTermEdgeGuard pos who j idx step =>
        (2, pos, ⟨who.val, lt_trans who.isLt (by decide)⟩,
          ⟨idx.val, lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show j.val + 1 ≤ 2 by have := j.isLt; unfold L_TERM at this; omega)) (by decide))⟩,
          ⟨j.val, lt_trans j.isLt (by decide)⟩,
          ⟨step.val, lt_of_lt_of_le step.isLt (le_trans (termCap_le_16 j.val) (by decide))⟩, 0)
    | .ftsTermNode pos who j pidx =>
        (3, pos, ⟨who.val, lt_trans who.isLt (by decide)⟩,
          ⟨pidx.val, lt_of_lt_of_le pidx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show j.val ≤ 2 by have := j.isLt; unfold L_TERM at this; omega)) (by decide))⟩,
          ⟨j.val, lt_trans j.isLt (by decide)⟩, 0, 0)
    | .ftsMidEdgeGuard pos r who j idx step =>
        (4, pos, ⟨r.val, lt_trans r.isLt (by decide)⟩,
          ⟨who.val, lt_of_lt_of_le who.isLt (le_trans (ftsRowWidth_le_512 r.val) (by decide))⟩,
          ⟨j.val, lt_trans j.isLt (by decide)⟩,
          ⟨idx.val, lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show j.val + 1 ≤ 3 by have := j.isLt; unfold L_MID at this; omega)) (by decide))⟩,
          ⟨step.val, lt_of_lt_of_le step.isLt (le_trans (midPhysCap_le_16 j.val) (by decide))⟩)
    | .ftsMidNode pos r who j pidx =>
        (5, pos, ⟨r.val, lt_trans r.isLt (by decide)⟩,
          ⟨who.val, lt_of_lt_of_le who.isLt (le_trans (ftsRowWidth_le_512 r.val) (by decide))⟩,
          ⟨j.val, lt_trans j.isLt (by decide)⟩,
          ⟨pidx.val, lt_of_lt_of_le pidx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show j.val ≤ 3 by have := j.isLt; unfold L_MID at this; omega)) (by decide))⟩, 0)
    | .ftsUpper pos k pidx =>
        (6, pos, ⟨k.val, lt_trans k.isLt (by decide)⟩,
          ⟨pidx.val, lt_of_lt_of_le pidx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show U_TOP - 1 - k.val ≤ 3 by unfold U_TOP; omega)) (by decide))⟩, 0, 0, 0)
    | .htF l tr lf ci step =>
        (7, ⟨tr.val, lt_trans (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (htTreeBits_le_28 l.val l.isLt))) (by decide)⟩,
          ⟨l.val, lt_trans l.isLt (by decide)⟩,
          ⟨lf.val, lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (htHeight_le_ten l.val l.isLt)) (by decide))⟩,
          ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_32 l.val l.isLt)⟩,
          ⟨step.val, lt_of_lt_of_le step.isLt (htMaxStep_le_128 l.val l.isLt ci.val)⟩, 0)
    | .htLeaf l tr lf =>
        (8, ⟨tr.val, lt_trans (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (htTreeBits_le_28 l.val l.isLt))) (by decide)⟩,
          ⟨l.val, lt_trans l.isLt (by decide)⟩,
          ⟨lf.val, lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (htHeight_le_ten l.val l.isLt)) (by decide))⟩, 0, 0, 0)
    | .htH l tr h idx =>
        (9, ⟨tr.val, lt_trans (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (htTreeBits_le_28 l.val l.isLt))) (by decide)⟩,
          ⟨l.val, lt_trans l.isLt (by decide)⟩,
          ⟨idx.val, lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show htHeight l.val - 1 - h.val ≤ 10 by have := htHeight_le_ten l.val l.isLt; omega))⟩,
          ⟨h.val, lt_of_lt_of_le h.isLt (le_trans (htHeight_le_ten l.val l.isLt) (by decide))⟩, 0, 0)
  refine Finite.of_injective enc ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Prod.mk.injEq] at h
  all_goals try exact absurd h.1 (by decide)
  · rcases h with ⟨_, rfl, hwho, hlf, hst, _, _⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, hwho, hlf, _, _, _⟩
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, rfl, hwho, hidx, hj, hst, _⟩
    have hjEq : _ = _ := Fin.ext (Fin.mk.inj hj)
    subst hjEq
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hidx)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, hwho, hpidx, hj, _, _⟩
    have hjEq : _ = _ := Fin.ext (Fin.mk.inj hj)
    subst hjEq
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hpidx)
  · rcases h with ⟨_, rfl, hr, hwho, hj, hidx, hst⟩
    have hrEq : _ = _ := Fin.ext (Fin.mk.inj hr)
    have hjEq : _ = _ := Fin.ext (Fin.mk.inj hj)
    subst hrEq; subst hjEq
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hidx)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, rfl, hr, hwho, hj, hpidx, _⟩
    have hrEq : _ = _ := Fin.ext (Fin.mk.inj hr)
    have hjEq : _ = _ := Fin.ext (Fin.mk.inj hj)
    subst hrEq; subst hjEq
    congr 1
    · exact Fin.ext (Fin.mk.inj hwho)
    · exact Fin.ext (Fin.mk.inj hpidx)
  · rcases h with ⟨_, rfl, hk, hpidx, _, _, _⟩
    have hkEq : _ = _ := Fin.ext (Fin.mk.inj hk)
    subst hkEq
    congr 1; exact Fin.ext (Fin.mk.inj hpidx)
  · rcases h with ⟨_, htr, hl, hlf, hci, hst, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    have hciEq : _ = _ := Fin.ext (Fin.mk.inj hci)
    subst hciEq
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
    · exact Fin.ext (Fin.mk.inj hst)
  · rcases h with ⟨_, htr, hl, hlf, _, _, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    congr 1
    · exact Fin.ext (Fin.mk.inj htr)
    · exact Fin.ext (Fin.mk.inj hlf)
  · rcases h with ⟨_, htr, hl, hidx, hh, _, _⟩
    have hlEq : _ = _ := Fin.ext (Fin.mk.inj hl)
    subst hlEq
    have htrEq : _ = _ := Fin.ext (Fin.mk.inj htr)
    have hhEq : _ = _ := Fin.ext (Fin.mk.inj hh)
    subst htrEq; subst hhEq
    congr 1; exact Fin.ext (Fin.mk.inj hidx)

theorem finite_wotsLeaf : Finite WotsLeaf := by
  let enc : WotsLeaf → Fin D_LAYERS × Fin (2 ^ 28) × Fin 1024 := fun w =>
    have htr : w.tree.val < 2 ^ 28 :=
      lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (htTreeBits_le_28 w.l.val w.l.isLt))
    have hlf : w.leaf.val < 1024 :=
      lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val w.l.isLt)) (by decide))
    (w.l, ⟨w.tree.val, htr⟩, ⟨w.leaf.val, hlf⟩)
  refine Finite.of_injective enc ?_
  intro a b h
  rcases a with ⟨la, ta, lfa⟩; rcases b with ⟨lb, tb, lfb⟩
  simp only [enc, Prod.mk.injEq] at h
  rcases h with ⟨rfl, htr, hlf⟩
  congr 1
  · exact Fin.ext (Fin.mk.inj htr)
  · exact Fin.ext (Fin.mk.inj hlf)

/-! ### 2. Universal Finite Query Domain `allDomain` -/

/-- Noncomputable finite set of all elements of a `Finite` type (never kernel-evaluated). -/
noncomputable def finsetUniv (α : Type) [Finite α] : Finset α :=
  (Set.finite_univ : (Set.univ : Set α).Finite).toFinset

theorem mem_finsetUniv {α : Type} [Finite α] (x : α) : x ∈ finsetUniv α := by
  simp [finsetUniv]

/-- All queries reachable by `adv` across all coin/hash/sign responses within budget `rem`. -/
noncomputable def interactFootprint {α : Type} :
    OracleComp (World + SigningSpec cubicSizes) α → Nat → Finset Query :=
  OracleComp.construct
    (fun _ _ => ∅)
    (fun q _ tails rem =>
      match q with
      | .inl (.inl coin) => (finsetUniv (unifSpec.Range coin)).biUnion (fun x => tails x rem)
      | .inl (.inr hq) =>
          if rem = 0 then ∅
          else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => tails ans (rem - 1)))
      | .inr _ =>
          if rem = 0 then ∅
          else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => tails osig (rem - 1)))

/-- All queries reachable by `cut (fun _ => 1) (verifyIdeal (msg, pk, sig)) rem` across all `(msg, sig)`. -/
noncomputable def verifyFootprint (pk : PublicKey) (rem : Nat) : Finset Query :=
  (finsetUniv Message).biUnion fun msg =>
    (finsetUniv (Bytes S_BYTES)).biUnion fun sig =>
      footprint (liftM (cut (fun _ => 1) (verifyIdeal (msg, pk, sig)) rem) : OracleComp World _)

/-- All queries any run of `sgn` can make over every `(sk, msg)` and oracle answer. -/
noncomputable def signFootprint (sgn : SignProg) : Finset Query :=
  (finsetUniv (SecretKey × Message)).biUnion fun x =>
    footprint (liftM (sgn x) : OracleComp World _)

/-- All `H_msg` queries `wireHMsg r m` (97-bit `r`). -/
noncomputable def hmsgDomain : Finset Query :=
  (finsetUniv (RVal × Message)).image fun p => wireHMsg p.1 p.2

theorem wireHMsg_mem_hmsgDomain (r : RVal) (m : Message) : wireHMsg r m ∈ hmsgDomain := by
  unfold hmsgDomain
  exact Finset.mem_image.mpr ⟨(r, m), mem_finsetUniv _, rfl⟩

/-- Universal finite query domain for sign program `sgn`. -/
noncomputable def allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) : Finset Query :=
  footprint (gameTrimmed (progWith sgn) Q adv) ∪
    ((finsetUniv PublicKey).biUnion fun pk => interactFootprint (adv pk) Q ∪ verifyFootprint pk Q) ∪
    ((@finsetUniv Site finite_site).image fun s => siteQuery s (List.replicate (parents s).length 0)) ∪
    ((@finsetUniv Seed finite_seed).image fun s => prfQuery (seedPrfAddr s) 0) ∪
    ((@finsetUniv WotsLeaf finite_wotsLeaf).image fun w => wireHWots w.l.val w.tree.val w.leaf.val 0 0 0) ∪
    hmsgDomain ∪
    signFootprint sgn

theorem hmsgDomain_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) :
    hmsgDomain ⊆ allDomain sgn Q adv := by
  intro q hq; unfold allDomain
  simp only [Finset.mem_union]
  exact Or.inl (Or.inr hq)

theorem wireHMsg_mem_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) (r : RVal) (m : Message) :
    wireHMsg r m ∈ allDomain sgn Q adv :=
  hmsgDomain_subset_allDomain sgn Q adv (wireHMsg_mem_hmsgDomain r m)

theorem signFootprint_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) :
    signFootprint sgn ⊆ allDomain sgn Q adv := by
  intro q hq; unfold allDomain
  simp only [Finset.mem_union]
  exact Or.inr hq

theorem footprint_sign_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes)
    (x : SecretKey × Message) :
    footprint (liftM (sgn x) : OracleComp World _) ⊆ allDomain sgn Q adv := by
  intro q hq
  apply signFootprint_subset_allDomain
  unfold signFootprint
  exact Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv _, hq⟩

theorem footprint_gameTrimmed_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) :
    footprint (gameTrimmed (progWith sgn) Q adv) ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq)))))

theorem interactFootprint_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes)
    (pk : PublicKey) : interactFootprint (adv pk) Q ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inl hq⟩)))))

theorem verifyFootprint_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes)
    (pk : PublicKey) : verifyFootprint pk Q ⊆ allDomain sgn Q adv := by
  unfold allDomain
  intro q hq
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨pk, mem_finsetUniv pk, Or.inr hq⟩)))))

theorem mem_listSite_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) (s : Site) :
    s ∈ listSite (allDomain sgn Q adv) := by
  rw [mem_listSite]
  have hqMem : siteQuery s (List.replicate (parents s).length 0) ∈ allDomain sgn Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, @mem_finsetUniv Site finite_site s, rfl⟩))))
  have hpad0 : ∀ l tree leaf, s = .htLeaf l tree leaf → ¬ leaf.val < htN l.val →
      nodeHi ((List.replicate (parents s).length (0 : Node)).getD 0 0) = false ∧
      nodeHi ((List.replicate (parents s).length (0 : Node)).getD 1 0) = false := by
    intro _ _ _ _ _
    have hget : ∀ k, (List.replicate (parents s).length (0 : Node)).getD k 0 = 0 := by
      intro k
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hget 0, hget 1]
    exact ⟨by decide, by decide⟩
  exact mem_domSite_of_frame hqMem (frame_siteQuery s _ (List.length_replicate) hpad0)

theorem mem_listSeed_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) (sd : Seed) :
    sd ∈ listSeed (allDomain sgn Q adv) := by
  rw [mem_listSeed]
  have hqMem : prfQuery (seedPrfAddr sd) 0 ∈ allDomain sgn Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨sd, @mem_finsetUniv Seed finite_seed sd, rfl⟩)))
  have hprf : prfFrameSk 0 (prfQuery (seedPrfAddr sd) 0) = some (prfAddrSeeds (seedPrfAddr sd)) :=
    prfFrameSk_prfQuery (seedPrfAddr sd) 0
  have hm := mem_domSeed_of_prfFrameSk hqMem hprf
  cases sd with
  | fts pos who leaf =>
    by_cases hev : leaf.val % 2 = 0
    · have hc : (prfAddrSeeds (seedPrfAddr (.fts pos who leaf))).1 = .fts pos who leaf := by
        dsimp only [seedPrfAddr, prfAddrSeeds]
        exact congrArg (Seed.fts pos who) (Fin.ext (by dsimp only; omega))
      rw [← hc]; exact hm.1
    · have hc : (prfAddrSeeds (seedPrfAddr (.fts pos who leaf))).2 = some (.fts pos who leaf) := by
        dsimp only [seedPrfAddr, prfAddrSeeds]
        exact congrArg some (congrArg (Seed.fts pos who) (Fin.ext (by dsimp only; omega)))
      exact hm.2 (.fts pos who leaf) hc
  | ht l tr lf ci =>
    by_cases hev : ci.val % 2 = 0
    · have hc : (prfAddrSeeds (seedPrfAddr (.ht l tr lf ci))).1 = .ht l tr lf ci := by
        dsimp only [seedPrfAddr, prfAddrSeeds]
        split_ifs <;> exact congrArg (Seed.ht l tr lf) (Fin.ext (by dsimp only; omega))
      rw [← hc]; exact hm.1
    · have h1 : 2 * (ci.val / 2) + 1 < htL l.val := by have := ci.isLt; omega
      have hc : (prfAddrSeeds (seedPrfAddr (.ht l tr lf ci))).2 = some (.ht l tr lf ci) := by
        dsimp only [seedPrfAddr, prfAddrSeeds]
        rw [dif_pos h1]
        exact congrArg some (congrArg (Seed.ht l tr lf) (Fin.ext (by dsimp only; omega)))
      exact hm.2 (.ht l tr lf ci) hc

theorem mem_listWots_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) (w : WotsLeaf)
    (ha : wotsActive w) :
    w ∈ listWots (allDomain sgn Q adv) := by
  rw [mem_listWots]
  have hqMem : wireHWots w.l.val w.tree.val w.leaf.val 0 0 0 ∈ allDomain sgn Q adv := by
    unfold allDomain
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨w, @mem_finsetUniv WotsLeaf finite_wotsLeaf w, rfl⟩))
  exact mem_domWots_of_wotsFrame hqMem (wotsFrame_wireHWots w 0 (by decide) 0 0) ha

theorem mem_listWots_allDomain_pos (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes)
    (l : Fin D_LAYERS) (pos : Fin HT_INST) :
    wotsLeafOfPos l pos ∈ listWots (allDomain sgn Q adv) :=
  mem_listWots_allDomain sgn Q adv (wotsLeafOfPos l pos) (wotsActive_wotsLeafOfPos l pos)

theorem mem_listMsg_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) (m : Message) :
    m ∈ listMsg (allDomain sgn Q adv) := by
  rw [mem_listMsg]
  exact mem_domMsg_of_hMsgFrame (wireHMsg_mem_allDomain sgn Q adv 0 m) (hMsgFrame_wireHMsg 0 m)

/-! ### 3. Footprint & `trimmed_eq_realOnSecrets` -/

theorem footprint_bind_subset {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (x : α) (hx : x ∈ support p) :
    footprint (k x) ⊆ footprint (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp only [pure_bind]; exact Finset.Subset.refl _
  | query_bind q f ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, _, hv⟩
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin => exact (mem_footprint_query_inl coin _ r).mpr ⟨v, ih v hv hr⟩
    | inr hq => exact (mem_footprint_query_inr hq _ r).mpr (Or.inr ⟨v, ih v hv hr⟩)

theorem simulateQ_fixed_congr_on_footprint {α : Type} {h1 h2 : Hash}
    (p : OracleComp World α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) :
    simulateQ (fixed h1) p = simulateQ (fixed h2) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    cases q with
    | inl coin =>
      change (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h1) (k v)) =
        (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h2) (k v))
      congr 1; funext v
      exact ih v (fun r hr => hag r ((mem_footprint_query_inl coin k r).mpr ⟨v, hr⟩))
    | inr hq =>
      have heq : h1 hq = h2 hq := hag hq ((mem_footprint_query_inr hq k hq).mpr (Or.inl rfl))
      change (pure (h1 hq) >>= fun v => simulateQ (fixed h1) (k v)) =
        (pure (h2 hq) >>= fun v => simulateQ (fixed h2) (k v))
      simp only [pure_bind, ← heq]
      exact ih (h1 hq) (fun r hr => hag r ((mem_footprint_query_inr hq k r).mpr (Or.inr ⟨h1 hq, hr⟩)))

theorem simulateQ_fixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin k ih =>
    change simulateQ (fixed h) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => liftM (k x)) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change (query (spec := unifSpec) coin >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World α)) = _
    simp_rw [ih]; rfl

theorem mem_support_liftProb {α : Type} (p : ProbComp α) {x : α} (hx : x ∈ support p) :
    x ∈ support (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind coin k ih =>
    rw [mem_support_bind_iff] at hx
    rcases hx with ⟨v, hv, hkv⟩
    change x ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun u => liftM (k u))
    rw [mem_support_bind_iff]
    exact ⟨v, by simp, ih v hkv⟩

theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply tsum_congr; intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
  · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
    rw [hz, zero_mul, zero_mul]

theorem sampleFullSecretsForSk_sk_eq {mFts mWots : Nat} (D : Finset Query) (sk : SecretKey)
    {ω : FullSecrets mFts mWots} (hω : ω ∈ support (sampleFullSecretsForSk mFts mWots D sk)) :
    ω.sk = sk := by
  unfold sampleFullSecretsForSk at hω
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hω
  rcases hω with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rfl

/-- Replace the shared lazy random oracle of the trimmed game by eager
    `ω ← sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv)` and `g ← tableDraw (allDomain sgn Q adv)`,
    combined by `fullOverlay`. Holds for every sign program `sgn`. -/
theorem trimmed_eq_realOnSecrets (sgn : SignProg) (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain sgn Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] := by
  set D := allDomain sgn Q adv
  rw [← probOutput_evalSPMF, shared_eager (gameTrimmed (progWith sgn) Q adv) D
      (footprint_gameTrimmed_subset_allDomain sgn Q adv) ∅]
  have hStep1 :
      𝒮[tableDraw D >>= fun g => simulateQ (fixed (extend D ∅ g)) (gameTrimmed (progWith sgn) Q adv)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith sgn) Q adv sk)] := by
    have hgm : ∀ g : D → BitVec 256,
        simulateQ (fixed (extend D ∅ g)) (gameTrimmed (progWith sgn) Q adv) =
        (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
          simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith sgn) Q adv sk)) := by
      intro g
      unfold gameTrimmed
      rw [simulateQ_bind, simulateQ_fixed_liftProb]
    simp_rw [hgm]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hStep1]
  have hStep2 :
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk (progWith sgn) Q adv sk)] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw D >>= fun g =>
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω)) (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] := by
    unfold sampleFullSecrets
    simp only [bind_assoc]
    apply evalSPMF_bind_congr' _; intro sk
    rw [← fullOverlay_law M_WOTS_le_pow24 D sk
      (fun t => simulateQ (fixed (extend D ∅ t)) (gameTrimmedWithSk (progWith sgn) Q adv sk))]
    apply evalSPMF_bind_congr_support; intro ω hω
    have hskEq : ω.sk = sk := sampleFullSecretsForSk_sk_eq D sk hω
    rw [hskEq]
    apply evalSPMF_bind_congr' _; intro g
    have hfpSub : footprint (gameTrimmedWithSk (progWith sgn) Q adv sk) ⊆ D := by
      have hskMem : sk ∈ support (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) :=
        mem_support_liftProb ($ᵗ SecretKey) (by simp)
      have hsub1 : footprint (gameTrimmedWithSk (progWith sgn) Q adv sk) ⊆
          footprint (gameTrimmed (progWith sgn) Q adv) :=
        footprint_bind_subset (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)
          (gameTrimmedWithSk (progWith sgn) Q adv) sk hskMem
      exact hsub1.trans (footprint_gameTrimmed_subset_allDomain sgn Q adv)
    have hsimEq :
        simulateQ (fixed (extend D ∅ (fun q : D => fullOverlay (extend D ∅ g) ω q.val)))
          (gameTrimmedWithSk (progWith sgn) Q adv sk) =
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω))
          (gameTrimmedWithSk (progWith sgn) Q adv sk) := by
      apply simulateQ_fixed_congr_on_footprint
      intro q hq
      have hqD : q ∈ D := hfpSub hq
      simp [extend, hqD]
    rw [hsimEq]
  rw [hStep2, probOutput_evalSPMF]

/-- Trimming + eager planted secrets: real experiment within `Q` queries is at most the eager game on `FullSecrets`. -/
theorem real_le_realOnSecrets (sgn : SignProg) (hI : SignIface sgn) (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain sgn Q adv) ∅ g) ω))
          (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] :=
  (real_le_trimmed_with sgn hI adv Q).trans (le_of_eq (trimmed_eq_realOnSecrets sgn adv Q))

end ShrincsGolfCandidate.Cubic3S.Security.Sim
