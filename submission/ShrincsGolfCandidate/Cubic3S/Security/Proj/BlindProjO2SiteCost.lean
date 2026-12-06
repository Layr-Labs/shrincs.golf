import ShrincsGolfCandidate.Cubic3S.Security.SiteMass
import ShrincsGolfCandidate.Cubic3S.Security.Sim.BlindSimC
import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindBoundPrm
import ShrincsGolfCandidate.Cubic3S.Security.Proj.BadExtRow0Bound

/-!
# Cubic3S Track S4: Per-Query Non-`H_msg` Cost Bound (`Proj/BlindProjO2SiteCost.lean`)

Port of `Bgs4/Ext2899/BlindProjO2SiteCost.lean` onto `Cubic3S`:
- `sampleFnOnto` laws (`sampleFnOnto_split_filter`, `sampleFnOnto_eval_one`, `sampleFnOnto_eval_two`).
- Frozen `C2+` point-mass bounds `mS`, `m1`, `mC`, `mA`, `mW = MAX_HT_FIBER / 2^256`.
- Monotone `BadExtRow0M sd` super-event (`BadExtRow0 sd → BadExtRow0M sd`) guarding row-0 root
  `ftsMidNode pos 0 who 0 0` pair symmetry.
- `wotsValid w := w.l.val = 0 → w.tree.val * 512 + w.leaf.val < HT_INST` guarding valid `H_wots`
  merged child pairs.
- `queryBadO_prob_le`: every non-`H_msg` query check costs `≤ c2899` unconditionally.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Lib.Kernel
open ShrincsGolfCandidate.Lib.R97ProbBase
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.HitMult4
open ShrincsGolfCandidate.Cubic3S.Security.SiteMass
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Disclosed
open ShrincsGolfCandidate.Cubic3S.Security.Sim
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BB
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BadExt (BadExtRow0M badExtRow0M_mono)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome

/-! ### 1. `sampleFnOnto`: sampling independent draws onto a base function -/

/-- Sample independent draws from `m` at every key in `L`, updating the base function `f0`. -/
def sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure f0
  | a :: rest => do
      let v ← m
      let f ← sampleFnOnto rest f0 m
      return Function.update f a v

@[simp] theorem sampleFnOnto_nil {α β : Type} [DecidableEq α] (f0 : α → β) (m : ProbComp β) :
    sampleFnOnto [] f0 m = pure f0 := rfl

@[simp] theorem probFailure_sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) (hm : Pr[⊥ | m] = 0) :
    Pr[⊥ | sampleFnOnto L f0 m] = 0 := by
  induction L with
  | nil => simp [sampleFnOnto]
  | cons a rest ih => simp [sampleFnOnto, hm, ih]

theorem sampleFnOnto_const_eq_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : ProbComp β) :
    sampleFnOnto L (fun _ => dflt) m = sampleFn L dflt m := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [sampleFnOnto, sampleFn, ih]

theorem sampleFnOnto_apply_not_mem {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) {a : α} (ha : a ∉ L) {f : α → β} (hf : f ∈ support (sampleFnOnto L f0 m)) :
    f a = f0 a := by
  induction L generalizing f with
  | nil =>
    simp only [sampleFnOnto, support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  | cons x rest ih =>
    have hne : a ≠ x := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : a ∉ rest := fun h => ha (List.mem_cons_of_mem x h)
    simp only [sampleFnOnto, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨v, _, f', hf', rfl⟩
    rw [Function.update_of_ne hne]
    exact ih hnot hf'

theorem sampleFnOnto_append {α β : Type} [DecidableEq α] (L1 L2 : List α) (f0 : α → β)
    (m : ProbComp β) :
    𝒮[sampleFnOnto (L1 ++ L2) f0 m] =
      𝒮[sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto L1 f1 m] := by
  induction L1 with
  | nil => simp [sampleFnOnto]
  | cons a rest ih =>
    simp only [List.cons_append, sampleFnOnto]
    trans 𝒮[m >>= fun v => sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto rest f1 m >>= fun f =>
        pure (Function.update f a v)]
    · apply evalSPMF_bind_congr' _; intro v
      simpa only [bind_assoc, pure_bind] using
        Lib.R97ProbBase.evalSPMF_bind_left ih (fun f => pure (Function.update f a v))
    · rw [evalSPMF_bind_bind_swap]

theorem sampleFnOnto_perm {α β : Type} [DecidableEq α] {L1 L2 : List α} (hp : L1.Perm L2)
    (hnd : L1.Nodup) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto L1 f0 m] = 𝒮[sampleFnOnto L2 f0 m] := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rw [List.nodup_cons] at hnd
    simp only [sampleFnOnto]
    apply evalSPMF_bind_congr' _; intro v
    exact Lib.R97ProbBase.evalSPMF_bind_left (ih hnd.2) (fun f => pure (Function.update f x v))
  | swap x y rest =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hxy : y ≠ x := fun h => hnd.1 (h ▸ List.mem_cons_self)
    simp only [sampleFnOnto, bind_assoc, pure_bind]
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro vx
    apply evalSPMF_bind_congr' _; intro vy
    apply evalSPMF_bind_congr' _; intro f
    rw [Function.update_comm hxy]
  | trans hp1 _ ih1 ih2 =>
    exact (ih1 hnd).trans (ih2 (hp1.nodup_iff.mp hnd))

theorem list_filter_split_perm {α : Type} (L : List α) (P Q : α → Bool)
    (hPQ : ∀ x, P x = true → Q x = true) :
    (L.filter (fun x => !P x)).Perm
      (L.filter (fun x => !Q x) ++ L.filter (fun x => Q x && !P x)) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases hP : P a <;> cases hQ : Q a
    · simp only [List.filter_cons, hP, hQ, Bool.not_false, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · simp only [List.filter_cons, hP, hQ, Bool.not_false, Bool.not_true, Bool.true_and,
        ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · exact absurd (hPQ a hP) (by simp [hQ])
    · simp only [List.filter_cons, hP, hQ, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ih

/-- Monotone filter-split law for lazy reveal. -/
theorem sampleFnOnto_split_filter {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto (L.filter (fun x => !P x)) f0 m] =
      𝒮[sampleFnOnto (L.filter (fun x => Q x && !P x)) f0 m >>= fun f1 =>
        sampleFnOnto (L.filter (fun x => !Q x)) f1 m] := by
  rw [sampleFnOnto_perm (list_filter_split_perm L P Q hPQ) (hnd.filter _), sampleFnOnto_append]

theorem sampleFnOnto_eval_one {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a : α} (ha : a ∈ L) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a)] = 𝒮[m] := by
  have hp : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  rw [Lib.R97ProbBase.evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) (fun f => pure (f a))]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_self]
  trans 𝒮[m >>= fun v => pure v]
  · apply evalSPMF_bind_congr' _; intro v
    exact Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ hm) _
  · simp

theorem sampleFnOnto_eval_two {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a, f b)] =
      𝒮[m >>= fun va => m >>= fun vb => pure (va, vb)] := by
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hp : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  rw [Lib.R97ProbBase.evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) (fun f => pure (f a, f b))]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_self, Function.update_of_ne hab.symm]
  apply evalSPMF_bind_congr' _; intro va
  apply evalSPMF_bind_congr' _; intro vb
  exact Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ hm) _

/-! ### 2. Point-mass constants and arithmetic bounds against `c2899` -/

noncomputable def mS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def m1 : ℝ≥0∞ := fr 1 (141 * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mC : ℝ≥0∞ := fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mA : ℝ≥0∞ := fr 1 (134 * 2 ^ 120) + fr 1 (2 ^ 184)
noncomputable def mW : ℝ≥0∞ := fr MAX_HT_FIBER (2 ^ 256)

theorem m1_le_mC : m1 ≤ mC := by
  unfold m1 mC
  exact add_le_add (fr_le_fr (by positivity) (by positivity) (by norm_num)) le_rfl

theorem mC_le_mA : mC ≤ mA := by
  unfold mC mA
  exact add_le_add (fr_le_fr (by positivity) (by positivity) (by norm_num))
    (fr_le_fr (by positivity) (by positivity) (by norm_num))

theorem mS_le_mA : mS ≤ mA := by
  unfold mS mA
  refine le_trans ?_ le_self_add
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

private theorem mA_le_inv2_127 : mA ≤ fr 1 (2 ^ 127) := by
  unfold mA
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

private theorem mA_sq_le : mA * mA ≤ fr 1 (2 ^ 254) := by
  refine (mul_le_mul' mA_le_inv2_127 mA_le_inv2_127).trans ?_
  unfold fr
  simp only [Nat.cast_one, one_div]
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← Nat.cast_mul]
  exact le_of_eq (congrArg (fun n : ℕ => ((n : ℝ≥0∞))⁻¹) (by norm_num))

theorem mC_add_mC_le_c2899 : mC + mC ≤ c2899 := by
  unfold mC c2899 cNum cDen
  rw [show fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185) + (fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185)) =
      (fr 1 (134 * 2 ^ 121) + fr 1 (134 * 2 ^ 121)) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185)) by ring]
  rw [fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity),
    fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mS_add_m1_le_c2899 : mS + m1 ≤ c2899 := by
  unfold mS m1 c2899 cNum cDen
  rw [← add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mA_add_mA_sq_le_c2899 : mA + mA * mA ≤ c2899 := by
  refine le_trans (add_le_add le_rfl mA_sq_le) ?_
  unfold mA c2899 cNum cDen
  rw [add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mA_le_c2899 : mA ≤ c2899 := le_trans le_self_add mA_add_mA_sq_le_c2899

theorem mS_le_c2899 : mS ≤ c2899 := mS_le_mA.trans mA_le_c2899

private theorem max_ht_fiber_arith :
    (MAX_HT_FIBER * 2 ^ 254 + 2 ^ 256) * cDen ≤ cNum * (2 ^ 256 * 2 ^ 254) := by
  decide

theorem mW_add_mA_sq_le_c2899 : mW + mA * mA ≤ c2899 := by
  refine le_trans (add_le_add le_rfl mA_sq_le) ?_
  unfold mW c2899
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by unfold cDen; positivity)
    (by simpa [one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using max_ht_fiber_arith)

/-! ### 3. Uniform point-mass lemmas for seeds, keys, and sites -/

theorem probEvent_uniform_bitVec128_eq (g : BitVec 128) :
    Pr[fun x : BitVec 128 => x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  unfold mS
  refine (probEvent_uniform_toNat_le 128 (fun n => n = g.toNat) (fun x => x = g)
    (fun x hx => hx ▸ rfl)).trans ?_
  have hc : ((Finset.range (2 ^ 128)).filter (fun n => n = g.toNat)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {g.toNat}) ?_) (by simp)
    intro n hn; simp only [Finset.mem_filter] at hn; simp [hn.2]
  exact fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)

private theorem nodeLo_seedNode_eq (x : BitVec 128) : nodeLo (seedNode x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold nodeLo seedNode mkNode
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem probEvent_uniform_seedNode_eq (g : Node) :
    Pr[fun x : BitVec 128 => seedNode x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_uniform_bitVec128_eq (nodeLo g))
  have h := congrArg nodeLo hx
  rwa [nodeLo_seedNode_eq] at h

theorem probEvent_uniform_skSeedOf_eq (g : BitVec 128) :
    Pr[fun sk : SecretKey => skSeedOf sk = g | ($ᵗ SecretKey : ProbComp SecretKey)] ≤ mS :=
  probEvent_uniform_seedLo_le g

theorem probEvent_uniform_skPrfOf_eq (g : BitVec 128) :
    Pr[fun sk : SecretKey => skPrfOf sk = g | ($ᵗ SecretKey : ProbComp SecretKey)] ≤ mS :=
  probEvent_uniform_seedHi_le g

/-- Per-site upper bound on the point mass of `siteRed s`. -/
noncomputable def siteRedBound : Site → ℝ≥0∞
  | .ftsTermLeafGuard _ _ _ st => if st.val = 0 then m1 else mC
  | .ftsTermLeaf .. => mC
  | .ftsTermEdgeGuard .. => mC
  | .ftsTermNode .. => mC
  | .ftsMidEdgeGuard .. => mC
  | .ftsMidNode _ s _ j _ => if s.val = 0 ∧ j.val = 0 then mA else mC
  | .ftsUpper .. => mA
  | .htF _ _ _ _ st => if st.val = 0 then m1 else mC
  | .htLeaf .. => mA
  | .htH .. => mA

theorem siteRedBound_le_mA (s : Site) : siteRedBound s ≤ mA := by
  cases s with
  | ftsTermLeafGuard _ _ _ st =>
      simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC.trans mC_le_mA; exact mC_le_mA]
  | ftsTermLeaf => exact mC_le_mA
  | ftsTermEdgeGuard => exact mC_le_mA
  | ftsTermNode => exact mC_le_mA
  | ftsMidEdgeGuard => exact mC_le_mA
  | ftsMidNode _ s _ j _ =>
      simp only [siteRedBound]; split_ifs <;> [exact le_rfl; exact mC_le_mA]
  | ftsUpper => exact le_rfl
  | htF _ _ _ _ st =>
      simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC.trans mC_le_mA; exact mC_le_mA]
  | htLeaf => exact le_rfl
  | htH => exact le_rfl

theorem probEvent_siteRed_le (s : Site) (g : Node) :
    Pr[fun x : BitVec 256 => siteRed s x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  cases s with
  | ftsTermLeafGuard _ _ _ st =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_step1NodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | ftsTermLeaf => exact probEvent_uniform_chainNodeOf_le g
  | ftsTermEdgeGuard => exact probEvent_uniform_chainNodeOf_le g
  | ftsTermNode => exact probEvent_uniform_chainNodeOf_le g
  | ftsMidEdgeGuard => exact probEvent_uniform_chainNodeOf_le g
  | ftsMidNode _ s _ j _ =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_merkleNodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | ftsUpper => exact probEvent_uniform_merkleNodeOf_le g
  | htF _ _ _ _ st =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_step1NodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | htLeaf => exact probEvent_uniform_merkleNodeOf_le g
  | htH => exact probEvent_uniform_merkleNodeOf_le g

theorem probEvent_matchesSite_le (s : Site) (v : CircuitVals) :
    Pr[fun y : BitVec 256 => matchesSite v s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  unfold matchesSite
  split_ifs with htop
  · subst htop
    exact (probEvent_uniform_pkRootOf_le _).trans mS_le_mA
  · exact probEvent_siteRed_le s (siteRed s (v.av s))

/-! ### 4. Monotone Row-0 External-Closure Event `BadExtRow0M` & Valid `H_wots` Predicate -/

private theorem ftsMidOwner_succ0 (p : HMsgOut) :
    (ftsMidOwner p ⟨1, by decide⟩).val =
      (ftsMidOwner p ⟨0, by decide⟩).val * 8 + (ftsMidLeaf p ⟨0, by decide⟩).val := by
  simp only [ftsMidOwner, ftsMidLeaf, ftsRowWidth]
  have hlt : p.path53.toNat < 2 ^ 53 := p.path53.isLt
  omega

private theorem ftsMidOwner_succ1 (p : HMsgOut) :
    (ftsMidOwner p ⟨2, by decide⟩).val =
      (ftsMidOwner p ⟨1, by decide⟩).val * 8 + (ftsMidLeaf p ⟨1, by decide⟩).val := by
  simp only [ftsMidOwner, ftsMidLeaf, ftsRowWidth]
  have hlt : p.path53.toNat < 2 ^ 53 := p.path53.isLt
  omega

theorem badExtRow0_imp_badExtRow0M {sd : List HMsgOut} (h : BadExtRow0 sd) : BadExtRow0M sd := by
  obtain ⟨pos, who, b, hno0, hrow1⟩ := h
  refine ⟨pos, b, fun w3 => ?_⟩
  let lf0 : Nat := 4 * b.val + w3.val / 64
  let lf1 : Nat := (w3.val / 8) % 8
  let lf2 : Nat := w3.val % 8
  have hlf0 : lf0 < 8 := by have := b.isLt; have := w3.isLt; omega
  have hlf1 : lf1 < 8 := Nat.mod_lt _ (by decide)
  have hlf2 : lf2 < 8 := Nat.mod_lt _ (by decide)
  have h1 : ownerRootDisclosed sd pos 1 (childOwner 0 who.val lf0) :=
    hrow1 ⟨lf0, hlf0⟩ (by dsimp [lf0]; have := b.isLt; have := w3.isLt; omega)
  have hc0 : childOwner 0 who.val lf0 = who.val * 8 + lf0 := by
    simp only [childOwner, ftsRowWidth]
    have hwho : who.val < 8 := who.isLt
    exact Nat.mod_eq_of_lt (by omega)
  -- Unfold row 1 → row 2: since `who` is unvisited at row 0, `w1 = 8*who + lf0` is unvisited at row 1.
  have hrow2 : ownerRootDisclosed sd pos 2 (childOwner 1 (childOwner 0 who.val lf0) lf1) := by
    have h1' : ownerRootDisclosedRev sd pos 15 (childOwner 0 who.val lf0) := by
      simpa [ownerRootDisclosed, S_TERM, R_MID] using h1
    rcases h1' with ⟨p, hpMem, hpos, hown1⟩ | hall2
    · exfalso; apply hno0
      refine ⟨p, hpMem, hpos, ?_⟩
      apply Fin.ext
      have hlink := ftsMidOwner_succ0 p
      simp only [ftsOwnerAt, R_MID, show (16 - 1 - 14 : Nat) < 16 by decide, ↓reduceDIte] at hown1
      have h1val : (ftsMidOwner p ⟨1, by decide⟩).val = who.val * 8 + lf0 := by rw [hown1, hc0]
      have hlfLt := (ftsMidLeaf p ⟨0, by decide⟩).isLt
      omega
    · simpa [ownerRootDisclosed, S_TERM, R_MID] using hall2 ⟨lf1, hlf1⟩
  have hc1 : childOwner 1 (childOwner 0 who.val lf0) lf1 = (who.val * 8 + lf0) * 8 + lf1 := by
    rw [hc0]; simp only [childOwner, ftsRowWidth]
    have hwho : who.val < 8 := who.isLt
    exact Nat.mod_eq_of_lt (by omega)
  -- Unfold row 2 → row 3: similarly unvisited at row 2 since `w2 / 64 = who`.
  have hrow3 : ownerRootDisclosed sd pos 3 (childOwner 2 (childOwner 1 (childOwner 0 who.val lf0) lf1) lf2) := by
    have h2' : ownerRootDisclosedRev sd pos 14 (childOwner 1 (childOwner 0 who.val lf0) lf1) := by
      simpa [ownerRootDisclosed, S_TERM, R_MID] using hrow2
    rcases h2' with ⟨p, hpMem, hpos, hown2⟩ | hall3
    · exfalso; apply hno0
      refine ⟨p, hpMem, hpos, ?_⟩
      apply Fin.ext
      have hlink1 := ftsMidOwner_succ1 p
      have hlink0 := ftsMidOwner_succ0 p
      simp only [ftsOwnerAt, R_MID, show (16 - 1 - 13 : Nat) < 16 by decide, ↓reduceDIte] at hown2
      have h2val : (ftsMidOwner p ⟨2, by decide⟩).val = (who.val * 8 + lf0) * 8 + lf1 := by rw [hown2, hc1]
      have hl0lt := (ftsMidLeaf p ⟨0, by decide⟩).isLt
      have hl1lt := (ftsMidLeaf p ⟨1, by decide⟩).isLt
      omega
    · simpa [ownerRootDisclosed, S_TERM, R_MID] using hall3 ⟨lf2, hlf2⟩
  have hc2 : childOwner 2 (childOwner 1 (childOwner 0 who.val lf0) lf1) lf2 = 256 * b.val + w3.val := by
    rw [hc1]; simp only [childOwner, ftsRowWidth]
    have := b.isLt; have := w3.isLt
    dsimp [lf0, lf1, lf2]
    omega
  rwa [hc2] at hrow3

/-- For any active `WotsLeaf`, both merged child sites exist, are distinct, and give `honestMsgChild`. -/
theorem honestMsgChildSite_some_of_valid {w : WotsLeaf} (hv : wotsActive w) :
    ∃ s0 s1 : Site,
      honestMsgChildSite w 0 = some s0 ∧
      honestMsgChildSite w 1 = some s1 ∧
      s0 ≠ s1 ∧
      ∀ v : CircuitVals, honestMsgChild v w = (labelNode v (.inr s0), labelNode v (.inr s1)) := by
  by_cases hl0 : w.l.val = 0
  · have hp : w.tree.val * 512 + w.leaf.val < HT_INST := hv hl0
    refine ⟨.ftsUpper ⟨w.tree.val * 512 + w.leaf.val, hp⟩ ⟨1, by decide⟩ ⟨0, by decide⟩,
            .ftsUpper ⟨w.tree.val * 512 + w.leaf.val, hp⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, ?_, ?_, ?_, ?_⟩
    · unfold honestMsgChildSite; simp [hl0, hp]
    · unfold honestMsgChildSite; simp [hl0, hp]
    · intro h; simp [Site.ftsUpper.injEq] at h
    · intro v; unfold honestMsgChild forestChildren; simp [hl0, hp]
  · let lp : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    have hcTree : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val < 2 ^ htTreeBits lp.val := by
      have htb := htTreeBits_eq_add lp.val (by dsimp [lp]; have := w.l.isLt; unfold D_LAYERS at *; omega)
      have hsucc : lp.val + 1 = w.l.val := by dsimp [lp]; omega
      rw [hsucc] at htb
      rw [htb, pow_add]
      have h1 : (w.tree.val + 1) * 2 ^ htHeight w.l.val ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt w.tree.isLt)
      have h2 := w.leaf.isLt
      nlinarith
    let cTree : Fin (2 ^ htTreeBits lp.val) := ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, hcTree⟩
    have hht_ge : 2 ≤ htHeight lp.val := by
      have hlt : lp.val < D_LAYERS := lp.isLt
      have : lp.val = 0 ∨ lp.val = 1 ∨ lp.val = 2 ∨ lp.val = 3 := by unfold D_LAYERS at hlt; omega
      rcases this with h | h | h | h <;> (rw [h]; decide)
    let hTop : Fin (htHeight lp.val) := ⟨htHeight lp.val - 2, by omega⟩
    have hpow_ge : 2 ≤ 2 ^ (htHeight lp.val - 1 - hTop.val) := by
      have hlt : lp.val < D_LAYERS := lp.isLt
      have : lp.val = 0 ∨ lp.val = 1 ∨ lp.val = 2 ∨ lp.val = 3 := by unfold D_LAYERS at hlt; omega
      dsimp only [hTop]
      rcases this with h | h | h | h <;> (rw [h]; decide)
    refine ⟨.htH lp cTree hTop ⟨0, by omega⟩,
            .htH lp cTree hTop ⟨1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · unfold honestMsgChildSite; simp [hl0]; exact ⟨rfl, rfl, rfl⟩
    · unfold honestMsgChildSite; simp [hl0]; exact ⟨rfl, rfl, rfl⟩
    · intro h
      simp only [Site.htH.injEq] at h
      have := congrArg Fin.val (eq_of_heq h.2.2.2)
      simp at this
    · intro v; unfold honestMsgChild; simp [hl0]; exact ⟨rfl, rfl⟩

/-! ### 5. `sampleRem`, `queryBadO`, and the static one-query cost bound `≤ c2899` -/

/-- Sample the remaining undisclosed secrets (`sk`, undisclosed `sv`, undisclosed `av`) onto `v0`. -/
noncomputable def sampleRem (D : Finset Query) (sd : List HMsgOut) (sw : SignedWots)
    (v0 : CircuitVals) : ProbComp (SecretKey × CircuitVals) := by
  classical
  exact do
    let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
    let sv ← sampleFnOnto ((listSeed D).filter (fun s => !decide (Disclosed sd sw (.inl s))))
      v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOnto ((listSite D).filter (fun s => !decide (Disclosed sd sw (.inr s))))
      v0.av ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return (sk, ⟨sv, av⟩)

@[simp] theorem probFailure_sampleRem (D : Finset Query) (sd : List HMsgOut) (sw : SignedWots)
    (v0 : CircuitVals) : Pr[⊥ | sampleRem D sd sw v0] = 0 := by
  classical
  simp [sampleRem]

/-- Fixed WOTS target `(ctr, cw)` determined solely by `wotsRaw w`. -/
noncomputable def wotsTarget (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Option (Nat × WotsDigits w.l.val) :=
  firstSome (decodeHWots w.l.val) (htSearchCap M_WOTS w.l.val)
    (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (wotsRaw w))

/-- Per-query non-`H_msg` bad event (gated by `¬ BadExtRow0M sd`). -/
def queryBadO (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (sd : List HMsgOut)
    (sw : SignedWots) (q : Query) (y : BitVec 256) (sk : SecretKey) (v : CircuitVals) : Prop :=
  ¬ BadExtRow0M sd ∧
  match frame q with
  | some (s, xs) => UndisclosedParentsMatch v sd sw s xs ∨ matchesSite v s y
  | none =>
    if queryTag q = TAG_FTS_PRF ∨ queryTag q = TAG_WOTS_PRF then extractSkSeed q = skSeedOf sk
    else if queryTag q = TAG_PRF_MSG then extractSkPrf q = skPrfOf sk
    else
      match wotsFrame q with
      | some (w, _, lt, rt) =>
          (wotsActive w ∧ sw w = none ∧ (lt, rt) = honestMsgChild v w) ∨
          (match wotsTarget wotsRaw w with
           | some (_, cw0) => decodeHWots w.l.val y = some cw0
           | none => False)
      | none => False

theorem probEvent_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂]) (P : α → Prop) :
    Pr[P | m₁] = Pr[P | m₂] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  have ho : Pr[= x | m₁] = Pr[= x | m₂] := by
    change (evalSPMF m₁).toPMF (some x) = (evalSPMF m₂).toPMF (some x)
    rw [h]
  simp [ho]

theorem probEvent_comp_of_bind_eq {α β : Type} {m : ProbComp α} {m' : ProbComp β}
    {f : α → β} (h : 𝒮[m >>= fun x => pure (f x)] = 𝒮[m']) (Q : β → Prop) :
    Pr[fun x => Q (f x) | m] = Pr[Q | m'] := by
  classical
  have h1 : Pr[fun x => Q (f x) | m] = Pr[Q | m >>= fun x => pure (f x)] := by
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun x => ?_
    by_cases hx : Q (f x) <;> simp [hx]
  rw [h1]
  exact probEvent_of_evalSPMF_eq h Q

private theorem probEvent_sampleRem_seed {D : Finset Query} (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {sd : List HMsgOut} {sw : SignedWots} {v0 : CircuitVals}
    {s : Seed} (hnot : ¬ Disclosed sd sw (.inl s)) (g : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 (.inl s) = g | sampleRem D sd sw v0] ≤ mS := by
  classical
  have hmem : s ∈ (listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hnot]⟩
  have hnd : ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s')))).Nodup :=
    (listSeed_nodup D).filter _
  have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.sv s)] = 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    trans 𝒮[sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))))
        v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s)]
    · apply evalSPMF_bind_congr' _; intro sv
      exact Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)) _
    · exact sampleFnOnto_eval_one _ hnd v0.sv _ (by simp) hmem
  simp only [labelNode]
  rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => p.2.sv s) hlaw (fun x => seedNode x = g)]
  exact probEvent_uniform_seedNode_eq g

private theorem probEvent_sampleRem_site {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    {sd : List HMsgOut} {sw : SignedWots} {v0 : CircuitVals}
    {s : Site} (hnot : ¬ Disclosed sd sw (.inr s)) (g : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 (.inr s) = g | sampleRem D sd sw v0] ≤
      siteRedBound s := by
  classical
  have hmem : s ∈ (listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSite D s).mpr (hSite s), by simp [hnot]⟩
  have hnd : ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))).Nodup :=
    (listSite_nodup D).filter _
  have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.av s)] = 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp),
      Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
    exact sampleFnOnto_eval_one _ hnd v0.av _ (by simp) hmem
  simp only [labelNode]
  rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => p.2.av s) hlaw (fun x => siteRed s x = g)]
  exact probEvent_siteRed_le s g

private theorem probEvent_prod_le {α β : Type} (m1 : ProbComp α) (m2 : ProbComp β)
    (P : α → Prop) (Q : β → Prop) (b1 b2 : ℝ≥0∞) (h1 : Pr[P | m1] ≤ b1) (h2 : Pr[Q | m2] ≤ b2) :
    Pr[fun p : α × β => P p.1 ∧ Q p.2 | m1 >>= fun x => m2 >>= fun y => pure (x, y)] ≤ b1 * b2 := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ x, Pr[= x | m1] * Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] ≤
      (if P x then Pr[= x | m1] else 0) * b2 := by
    intro x
    by_cases hx : P x
    · rw [if_pos hx]
      refine mul_le_mul' le_rfl ?_
      have : Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] = Pr[Q | m2] := by
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
        refine tsum_congr fun y => by by_cases hy : Q y <;> simp [hx, hy]
      rw [this]; exact h2
    · rw [if_neg hx, zero_mul]
      have : Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] = 0 := by
        rw [probEvent_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun y => by simp [hx]
      rw [this, mul_zero]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, ← probEvent_eq_tsum_ite]
  exact mul_le_mul' h1 le_rfl

private theorem probEvent_sampleRem_two_labels {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {sd : List HMsgOut} {sw : SignedWots} {v0 : CircuitVals}
    {u0 u1 : Label} (hne : u0 ≠ u1)
    (hn0 : ¬ Disclosed sd sw u0) (hn1 : ¬ Disclosed sd sw u1) (g0 g1 : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 u0 = g0 ∧ labelNode p.2 u1 = g1 |
      sampleRem D sd sw v0] ≤ mA * mA := by
  classical
  have hndS := (listSeed_nodup D).filter (fun s' => !decide (Disclosed sd sw (.inl s')))
  have hndA := (listSite_nodup D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))
  have hmemS : ∀ s, ¬ Disclosed sd sw (.inl s) →
      s ∈ (listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))) := fun s hs => by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hs]⟩
  have hmemA : ∀ s, ¬ Disclosed sd sw (.inr s) →
      s ∈ (listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s'))) := fun s hs => by
    rw [List.mem_filter]; exact ⟨(mem_listSite D s).mpr (hSite s), by simp [hs]⟩
  have hmix : ∀ (s0 : Seed) (s1 : Site) (hs0 : ¬ Disclosed sd sw (.inl s0))
      (hs1 : ¬ Disclosed sd sw (.inr s1)),
      𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.sv s0, p.2.av s1)] =
        𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (x, y)] := by
    intro s0 s1 hs0 hs1
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    trans 𝒮[(sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))))
        v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s0)) >>= fun x =>
        (sampleFnOnto ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s'))))
        v0.av ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av => pure (av s1)) >>= fun y =>
        pure (x, y)]
    · simp only [bind_assoc, pure_bind]
    · rw [Lib.R97ProbBase.evalSPMF_bind_left (sampleFnOnto_eval_one _ hndS v0.sv _ (by simp) (hmemS s0 hs0))]
      apply evalSPMF_bind_congr' _; intro x
      exact Lib.R97ProbBase.evalSPMF_bind_left (sampleFnOnto_eval_one _ hndA v0.av _ (by simp) (hmemA s1 hs1)) _
  cases u0 with
  | inl s0 =>
    cases u1 with
    | inl s1 =>
      have hne' : s0 ≠ s1 := fun h => hne (h ▸ rfl)
      have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.sv s0, p.2.sv s1)] =
          𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun y => pure (x, y)] := by
        unfold sampleRem; simp only [bind_assoc, pure_bind]
        rw [Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
        trans 𝒮[sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))))
            v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s0, sv s1)]
        · apply evalSPMF_bind_congr' _; intro sv
          exact Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)) _
        · exact sampleFnOnto_eval_two _ hndS v0.sv _ (by simp) (hmemS s0 hn0) (hmemS s1 hn1) hne'
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s0, p.2.sv s1)) hlaw
        (fun q => seedNode q.1 = g0 ∧ seedNode q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_uniform_seedNode_eq g0).trans mS_le_mA)
        ((probEvent_uniform_seedNode_eq g1).trans mS_le_mA)
    | inr s1 =>
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s0, p.2.av s1))
        (hmix s0 s1 hn0 hn1) (fun q => seedNode q.1 = g0 ∧ siteRed s1 q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_uniform_seedNode_eq g0).trans mS_le_mA)
        ((probEvent_siteRed_le s1 g1).trans (siteRedBound_le_mA s1))
  | inr s0 =>
    cases u1 with
    | inl s1 =>
      have hev : (fun p : SecretKey × CircuitVals => labelNode p.2 (.inr s0) = g0 ∧ labelNode p.2 (.inl s1) = g1) =
          (fun p : SecretKey × CircuitVals => seedNode (p.2.sv s1) = g1 ∧ siteRed s0 (p.2.av s0) = g0) := by
        funext p; exact propext and_comm
      rw [hev, probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s1, p.2.av s0))
        (hmix s1 s0 hn1 hn0) (fun q => seedNode q.1 = g1 ∧ siteRed s0 q.2 = g0)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_uniform_seedNode_eq g1).trans mS_le_mA)
        ((probEvent_siteRed_le s0 g0).trans (siteRedBound_le_mA s0))
    | inr s1 =>
      have hne' : s0 ≠ s1 := fun h => hne (h ▸ rfl)
      have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure (p.2.av s0, p.2.av s1)] =
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (x, y)] := by
        unfold sampleRem; simp only [bind_assoc, pure_bind]
        rw [Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp),
          Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
        exact sampleFnOnto_eval_two _ hndA v0.av _ (by simp) (hmemA s0 hn0) (hmemA s1 hn1) hne'
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.av s0, p.2.av s1)) hlaw
        (fun q => siteRed s0 q.1 = g0 ∧ siteRed s1 q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mA mA ((probEvent_siteRed_le s0 g0).trans (siteRedBound_le_mA s0))
        ((probEvent_siteRed_le s1 g1).trans (siteRedBound_le_mA s1))

private theorem probEvent_sampleRem_sk {D : Finset Query} {sd : List HMsgOut}
    {sw : SignedWots} {v0 : CircuitVals} (P : SecretKey → Prop) :
    Pr[fun p : SecretKey × CircuitVals => P p.1 | sampleRem D sd sw v0] =
      Pr[P | ($ᵗ SecretKey : ProbComp SecretKey)] := by
  classical
  have hlaw : 𝒮[sampleRem D sd sw v0 >>= fun p => pure p.1] = 𝒮[($ᵗ SecretKey : ProbComp SecretKey)] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure sk]
    · apply evalSPMF_bind_congr' _; intro sk
      rw [Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)),
        Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
    · simp
  exact probEvent_comp_of_bind_eq (f := Prod.fst) hlaw P

private theorem probEvent_fst_le {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0)
    (P : BitVec 256 → Prop) (b : ℝ≥0∞)
    (hb : Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ b) :
    Pr[fun p : BitVec 256 × α => P p.1 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ y, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
      Pr[fun p : BitVec 256 × α => P p.1 | m >>= fun a => pure (y, a)] =
      if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0 := by
    intro y
    by_cases hy : P y
    · rw [if_pos hy]
      have h1 : Pr[fun p : BitVec 256 × α => P p.1 | m >>= fun a => pure (y, a)] = 1 := by
        rw [probEvent_bind_eq_tsum]
        have : ∀ a, Pr[= a | m] * Pr[fun p : BitVec 256 × α => P p.1 | (pure (y, a) : ProbComp _)] = Pr[= a | m] :=
          fun a => by rw [probEvent_pure]; simp [hy]
        simp_rw [this]
        rw [tsum_probOutput_eq_sub, hm, tsub_zero]
      rw [h1, mul_one]
    · rw [if_neg hy]
      have h0 : Pr[fun p : BitVec 256 × α => P p.1 | m >>= fun a => pure (y, a)] = 0 := by
        rw [probEvent_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun a => by
          change Pr[= a | m] * Pr[fun p : BitVec 256 × α => P p.1 | (pure (y, a) : ProbComp _)] = 0
          rw [probEvent_pure]; simp [hy]
      rw [h0, mul_zero]
  simp_rw [hterm, ← probEvent_eq_tsum_ite]
  exact hb

private theorem probEvent_snd_le {α : Type} (m : ProbComp α) (Q : α → Prop) (b : ℝ≥0∞)
    (hb : Pr[Q | m] ≤ b) :
    Pr[fun p : BitVec 256 × α => Q p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ y, Pr[fun p : BitVec 256 × α => Q p.2 | m >>= fun a => pure (y, a)] = Pr[Q | m] := by
    intro y
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun a => by by_cases ha : Q a <;> simp [ha]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have h1 : ∑' y, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 1 := by
    rw [tsum_probOutput_eq_sub, probFailure_uniformSample, tsub_zero]
  rw [h1, one_mul]
  exact hb

private theorem probEvent_matchesSite_joint_le (D : Finset Query) (sd : List HMsgOut)
    (sw : SignedWots) (v0 : CircuitVals) (s : Site) :
    Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ siteRedBound s := by
  classical
  have hswap : 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] =
      𝒮[sampleRem D sd sw v0 >>= fun sv =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] :=
    evalSPMF_bind_bind_swap _ _ _
  rw [probEvent_of_evalSPMF_eq hswap]
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ sv : SecretKey × CircuitVals,
      Pr[= sv | sampleRem D sd sw v0] *
        Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] ≤
      Pr[= sv | sampleRem D sd sw v0] * siteRedBound s := by
    intro sv
    refine mul_le_mul' le_rfl ?_
    have hpe : Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] =
        Pr[fun y : BitVec 256 => matchesSite sv.2 s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
      rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
      refine tsum_congr fun y => by by_cases hy : matchesSite sv.2 s y <;> simp [hy]
    rw [hpe]
    exact probEvent_matchesSite_le s sv.2
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, probFailure_sampleRem, tsub_zero, one_mul]

/-- Helper for 2-parent sites with distinct parents that are disclosed iff each other (`0` or `2` undisclosed). -/
private theorem probEvent_pair_le
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {sd : List HMsgOut} {sw : SignedWots} {v0 : CircuitVals} {s : Site} {xs : List Node}
    {u0 u1 : Label} (h0 : (parents s)[0]? = some u0) (h1 : (parents s)[1]? = some u1)
    (hne : u0 ≠ u1)
    (hcases : (∀ u ∈ parents s, Disclosed sd sw u) ∨ (¬ Disclosed sd sw u0 ∧ ¬ Disclosed sd sw u1)) :
    Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
      sampleRem D sd sw v0] + siteRedBound s ≤ c2899 := by
  rcases hcases with hall | ⟨hn0, hn1⟩
  · have hz : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
        sampleRem D sd sw v0] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro p _ hpm
      obtain ⟨u, hu, hnot⟩ := hpm.1
      exact hnot (hall u hu)
    rw [hz, zero_add]
    exact (siteRedBound_le_mA s).trans mA_le_c2899
  · have hbd : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
        sampleRem D sd sw v0] ≤ mA * mA := by
      cases hx0 : xs[0]? with
      | none =>
        have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
            sampleRem D sd sw v0] = 0 := by
          rw [probEvent_eq_zero_iff]; intro p _ hpm
          have := hpm.2 0 u0 h0 hn0; rw [hx0] at this; cases this
        rw [this]; exact bot_le
      | some g0 =>
        cases hx1 : xs[1]? with
        | none =>
          have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
              sampleRem D sd sw v0] = 0 := by
            rw [probEvent_eq_zero_iff]; intro p _ hpm
            have := hpm.2 1 u1 h1 hn1; rw [hx1] at this; cases this
          rw [this]; exact bot_le
        | some g1 =>
          refine (probEvent_mono fun p _ hpm => ?_).trans
            (probEvent_sampleRem_two_labels hSite hSeed hne hn0 hn1 g0 g1)
          have e0 := hpm.2 0 u0 h0 hn0
          have e1 := hpm.2 1 u1 h1 hn1
          rw [hx0, Option.some.injEq] at e0
          rw [hx1, Option.some.injEq] at e1
          exact ⟨e0.symm, e1.symm⟩
    calc Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
          sampleRem D sd sw v0] + siteRedBound s
        ≤ mA * mA + mA := add_le_add hbd (siteRedBound_le_mA s)
      _ = mA + mA * mA := add_comm _ _
      _ ≤ c2899 := mA_add_mA_sq_le_c2899

private theorem probEvent_parentHit_le
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (sd : List HMsgOut) (sw : SignedWots) (hcons : SignedConsistent sd sw)
    (hnoBad : ¬ BadExtRow0 sd) (v0 : CircuitVals) (s : Site) (xs : List Node) :
    Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
      sampleRem D sd sw v0] + siteRedBound s ≤ c2899 := by
  have hsingle : ∀ (i : Nat) (u : Label) (b : ℝ≥0∞),
      (parents s)[i]? = some u → ¬ Disclosed sd sw u →
      (∀ g : Node, Pr[fun p : SecretKey × CircuitVals => labelNode p.2 u = g | sampleRem D sd sw v0] ≤ b) →
      Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] ≤ b := by
    intro i u b hi hnot hbd
    cases hx : xs[i]? with
    | none =>
      have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]
        intro p _ hp
        have := hp.2 i u hi hnot
        rw [hx] at this; cases this
      rw [this]; exact bot_le
    | some g =>
      refine (probEvent_mono fun p _ hp => ?_).trans (hbd g)
      have := hp.2 i u hi hnot
      rw [hx, Option.some.injEq] at this
      exact this.symm
  -- Helper when a site has `siteRedBound s = mC` and every parent is a site with `siteRedBound ≤ mC`.
  have hmC_all : siteRedBound s = mC →
      (∀ u ∈ parents s, ∃ ps : Site, u = .inr ps ∧ siteRedBound ps ≤ mC) →
      Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
        sampleRem D sd sw v0] + siteRedBound s ≤ c2899 := by
    intro hsC hparC
    by_cases hall : ∀ u ∈ parents s, Disclosed sd sw u
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
          sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1; exact hnot (hall u hu)
      rw [h0, zero_add]
      exact (siteRedBound_le_mA s).trans mA_le_c2899
    · push_neg at hall
      obtain ⟨u, hu, hnot⟩ := hall
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hu
      have hgetOpt : (parents s)[i]? = some u := by rw [List.getElem?_eq_getElem hi, hget]
      obtain ⟨ps, rfl, hpsLe⟩ := hparC u hu
      have hbd := hsingle i (.inr ps) mC hgetOpt hnot
        (fun g => (probEvent_sampleRem_site hSite hnot g).trans hpsLe)
      rw [hsC]
      exact (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
  cases s with
  | ftsTermLeafGuard pos who leaf st =>
    by_cases hdisc : Disclosed sd sw (ftsTermLeafLabel pos who leaf st.val (le_of_lt st.isLt))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.ftsTermLeafGuard pos who leaf st) xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]
      exact (siteRedBound_le_mA _).trans mA_le_c2899
    · rcases st with ⟨sv, hsv⟩
      cases sv with
      | zero =>
        have hbd := hsingle 0 (.inl (.fts pos who leaf)) mS rfl hdisc
          (fun g => probEvent_sampleRem_seed hSeed hdisc g)
        simpa only [siteRedBound, ↓reduceIte] using (add_le_add hbd le_rfl).trans mS_add_m1_le_c2899
      | succ k =>
        have hbd := hsingle 0 (.inr (.ftsTermLeafGuard pos who leaf ⟨k, by omega⟩)) mC rfl hdisc
          (fun g => (probEvent_sampleRem_site hSite hdisc g).trans (by
            simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
        simpa only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
          (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
  | ftsTermLeaf pos who leaf =>
    refine hmC_all rfl fun u hu => ?_
    simp only [parents, List.mem_singleton] at hu; subst hu
    exact ⟨_, rfl, by simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]⟩
  | ftsTermEdgeGuard pos who j idx st =>
    refine hmC_all rfl fun u hu => ?_
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      unfold ftsTermEdgeLabel; split_ifs
      · exact ⟨_, rfl, le_rfl⟩
      · exact ⟨_, rfl, le_rfl⟩
    | succ k =>
      exact ⟨_, rfl, le_rfl⟩
  | ftsTermNode pos who j pidx =>
    refine hmC_all rfl fun u hu => ?_
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact ⟨_, rfl, le_rfl⟩
  | ftsMidEdgeGuard pos s who j idx st =>
    refine hmC_all rfl fun u hu => ?_
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      unfold ftsMidEdgeLabel; split_ifs with hj2 hj1
      · refine ⟨_, rfl, ?_⟩
        unfold ftsOwnerRootSite; split_ifs
        · exact le_rfl
        · simp only [siteRedBound]; exact le_rfl
      · exact ⟨_, rfl, by simp [siteRedBound]⟩
      · exact ⟨_, rfl, by simp [siteRedBound]⟩
    | succ k =>
      exact ⟨_, rfl, le_rfl⟩
  | ftsMidNode pos s who j pidx =>
    by_cases h00 : s.val = 0 ∧ j.val = 0
    · obtain ⟨hs0, hj0⟩ := h00
      have hsEq : s = ⟨0, by decide⟩ := Fin.ext hs0
      have hjEq : j = ⟨0, by decide⟩ := Fin.ext hj0
      subst hsEq; subst hjEq
      have hpEq : pidx = ⟨0, by decide⟩ := Fin.ext (by have : pidx.val < 2 ^ 0 := pidx.isLt; omega)
      subst hpEq
      have hiff := ftsMidRow0Root_parents_disclosed_iff sw hnoBad pos who
      simp only [parents, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hiff
      refine probEvent_pair_le D hSite hSeed rfl rfl ?_ ?_
      · intro heq
        simp only [Sum.inr.injEq, Site.ftsMidEdgeGuard.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2.2.1)
        simp at this
      · by_cases hd0 : Disclosed sd sw (.inr (.ftsMidEdgeGuard pos ⟨0, by decide⟩ who ⟨0, by decide⟩
            ⟨0, by decide⟩ ⟨midPhysCap 0 - 1, by decide⟩))
        · left
          intro u hu
          simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hd0
          · exact hiff.mp hd0
        · right
          exact ⟨hd0, fun hd1 => hd0 (hiff.mpr hd1)⟩
    · refine hmC_all (by simp [siteRedBound, h00]) fun u hu => ?_
      simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact ⟨_, rfl, le_rfl⟩
  | ftsUpper pos k pidx =>
    have hiff := ftsUpper_parents_disclosed_iff sd sw pos k pidx
    simp only [parents, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hiff
    refine probEvent_pair_le D hSite hSeed rfl rfl ?_ ?_
    · intro heq
      simp only [Sum.inr.injEq] at heq
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        simp only [ftsUpperSite, Site.ftsMidNode.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.1)
        dsimp only at this; omega
      | succ k' =>
        simp only [ftsUpperSite, Site.ftsUpper.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2)
        dsimp only at this; omega
    · by_cases hd0 : Disclosed sd sw (.inr (ftsUpperSite pos k.val (2 * pidx.val) (le_of_lt k.isLt) (by have := pidx.isLt; have := k.isLt; rw [show U_TOP - k.val = (U_TOP - 1 - k.val) + 1 by omega, pow_succ]; omega)))
      · left
        intro u hu
        simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hd0
        · exact hiff.mp hd0
      · right
        exact ⟨hd0, fun hd1 => hd0 (hiff.mpr hd1)⟩
  | htF l tree leaf ci st =>
    by_cases hdisc : Disclosed sd sw (htChainLabel l tree leaf ci st.val (le_of_lt st.isLt))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.htF l tree leaf ci st) xs | sampleRem D sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]
      exact (siteRedBound_le_mA _).trans mA_le_c2899
    · rcases st with ⟨sv, hsv⟩
      cases sv with
      | zero =>
        have hbd := hsingle 0 (.inl (.ht l tree leaf ci)) mS rfl hdisc
          (fun g => probEvent_sampleRem_seed hSeed hdisc g)
        simpa only [siteRedBound, ↓reduceIte] using (add_le_add hbd le_rfl).trans mS_add_m1_le_c2899
      | succ k =>
        have hbd := hsingle 0 (.inr (.htF l tree leaf ci ⟨k, by omega⟩)) mC rfl hdisc
          (fun g => (probEvent_sampleRem_site hSite hdisc g).trans (by
            simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
        simpa only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
          (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
  | htLeaf l tree leaf =>
    by_cases hpres : leaf.val < htN l.val
    · have h0 : 0 < htL l.val := htL_pos l.val
      have h1 : 1 < htL l.val := one_lt_htL l.val
      have hp0 : (parents (.htLeaf l tree leaf))[0]? =
          some (.inr (.htF l tree leaf ⟨0, h0⟩
            ⟨htMaxStep l.val 0 - 1, by have := htMaxStep_pos l.val 0; dsimp only; omega⟩)) := by
        simp [parents, hpres, h0]; exact (Fin.heq_ext_iff (by simp)).mpr (by simp)
      have hp1 : (parents (.htLeaf l tree leaf))[1]? =
          some (.inr (.htF l tree leaf ⟨1, h1⟩
            ⟨htMaxStep l.val 1 - 1, by have := htMaxStep_pos l.val 1; dsimp only; omega⟩)) := by
        simp [parents, hpres, h1]; exact (Fin.heq_ext_iff (by simp)).mpr (by simp)
      refine probEvent_pair_le D hSite hSeed hp0 hp1 ?_ ?_
      · intro heq
        simp only [Sum.inr.injEq, Site.htF.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2.1)
        simp at this
      · by_cases hsw : (sw ⟨l, tree, leaf⟩).isSome
        · left
          intro u hu
          simp only [parents, hpres, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at hu
          obtain ⟨ci, rfl⟩ := hu
          exact (htLeaf_present_parent_disclosed_iff sd sw l tree leaf ci).mpr hsw
        · right
          exact ⟨fun h => hsw ((htLeaf_present_parent_disclosed_iff sd sw l tree leaf ⟨0, h0⟩).mp h),
                 fun h => hsw ((htLeaf_present_parent_disclosed_iff sd sw l tree leaf ⟨1, h1⟩).mp h)⟩
    · have hp0 : (parents (.htLeaf l tree leaf))[0]? = some (.inl (.ht l tree leaf ⟨0, htL_pos l.val⟩)) := by
        simp [parents, hpres]
      have hp1 : (parents (.htLeaf l tree leaf))[1]? = some (.inl (.ht l tree leaf ⟨1, one_lt_htL l.val⟩)) := by
        simp [parents, hpres]
      refine probEvent_pair_le D hSite hSeed hp0 hp1 ?_ (Or.inr ⟨?_, ?_⟩)
      · intro heq
        simp only [Sum.inl.injEq, Seed.ht.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2)
        simp at this
      · exact htLeaf_extPad_parents_not_disclosed hcons l tree leaf hpres ⟨0, htL_pos l.val⟩
      · exact htLeaf_extPad_parents_not_disclosed hcons l tree leaf hpres ⟨1, one_lt_htL l.val⟩
  | htH l tree h idx =>
    have hiff := htH_parents_disclosed_iff sd sw l tree h idx
    simp only [parents, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hiff
    refine probEvent_pair_le D hSite hSeed rfl rfl ?_ ?_
    · intro heq
      simp only [Sum.inr.injEq] at heq
      rcases h with ⟨hv, hhv⟩
      cases hv with
      | zero =>
        simp only [htTreeSite, Site.htLeaf.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2)
        dsimp only at this; omega
      | succ h' =>
        simp only [htTreeSite, Site.htH.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2)
        dsimp only at this; omega
    · by_cases hd0 : Disclosed sd sw (.inr (htTreeSite l tree h.val (2 * idx.val) (le_of_lt h.isLt) (by have := idx.isLt; have := h.isLt; rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ]; omega)))
      · left
        intro u hu
        simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hd0
        · exact hiff.mp hd0
      · right
        exact ⟨hd0, fun hd1 => hd0 (hiff.mpr hd1)⟩

/-- **Master per-query cost bound (`≤ c2899`)**. -/
theorem queryBadO_prob_le
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (sd : List HMsgOut) (sw : SignedWots) (hcons : SignedConsistent sd sw)
    (v0 : CircuitVals) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (q : Query) :
    Pr[fun p => queryBadO wotsRaw sd sw q p.1 p.2.1 p.2.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ c2899 := by
  by_cases hbadM : BadExtRow0M sd
  · have hz : Pr[fun p => queryBadO wotsRaw sd sw q p.1 p.2.1 p.2.2 |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
          sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] = 0 := by
      rw [probEvent_eq_zero_iff]; intro p _ hp; exact hp.1 hbadM
    rw [hz]; exact bot_le
  have hnoBad : ¬ BadExtRow0 sd := fun hb => hbadM (badExtRow0_imp_badExtRow0M hb)
  refine (probEvent_mono fun p _ hp => hp.2).trans ?_
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    refine (probEvent_or_le _ _ _).trans ?_
    have h1 := probEvent_snd_le (sampleRem D sd sw v0)
      (fun sv => UndisclosedParentsMatch sv.2 sd sw s xs) _ le_rfl
    have h2 := probEvent_matchesSite_joint_le D sd sw v0 s
    exact (add_le_add h1 h2).trans (probEvent_parentHit_le D hSite hSeed sd sw hcons hnoBad v0 s xs)
  | none =>
    split_ifs with hprf hprfMsg
    · refine (probEvent_snd_le (sampleRem D sd sw v0)
        (fun sv => extractSkSeed q = skSeedOf sv.1) mS ?_).trans mS_le_c2899
      rw [probEvent_sampleRem_sk (fun sk => extractSkSeed q = skSeedOf sk)]
      exact (probEvent_mono fun sk _ h => h.symm).trans (probEvent_uniform_skSeedOf_eq _)
    · refine (probEvent_snd_le (sampleRem D sd sw v0)
        (fun sv => extractSkPrf q = skPrfOf sv.1) mS ?_).trans mS_le_c2899
      rw [probEvent_sampleRem_sk (fun sk => extractSkPrf q = skPrfOf sk)]
      exact (probEvent_mono fun sk _ h => h.symm).trans (probEvent_uniform_skPrfOf_eq _)
    · cases hwf : wotsFrame q with
      | none =>
        simp
      | some wf =>
        rcases wf with ⟨w, _, lt, rt⟩
        refine (probEvent_or_le _ _ _).trans ?_
        have h1 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            wotsActive w ∧ sw w = none ∧ (lt, rt) = honestMsgChild p.2.2 w |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ mA * mA := by
          refine probEvent_snd_le (sampleRem D sd sw v0)
            (fun sv => wotsActive w ∧ sw w = none ∧ (lt, rt) = honestMsgChild sv.2 w) (mA * mA) ?_
          by_cases hok : wotsActive w ∧ sw w = none
          · obtain ⟨s0, s1, hs0, hs1, hne, hpair⟩ := honestMsgChildSite_some_of_valid hok.1
            have hn0 := not_disclosed_honestMsgChildSite hcons hok.2 0 hs0
            have hn1 := not_disclosed_honestMsgChildSite hcons hok.2 1 hs1
            have hneL : (Sum.inr s0 : Label) ≠ Sum.inr s1 := fun h => hne (Sum.inr.inj h)
            refine (probEvent_mono fun sv _ h => ?_).trans
              (probEvent_sampleRem_two_labels hSite hSeed hneL hn0 hn1 lt rt)
            have hEq := h.2.2.trans (hpair sv.2)
            have hp := Prod.mk.inj hEq
            exact ⟨hp.1.symm, hp.2.symm⟩
          · have : Pr[fun sv : SecretKey × CircuitVals =>
                wotsActive w ∧ sw w = none ∧ (lt, rt) = honestMsgChild sv.2 w |
                sampleRem D sd sw v0] = 0 := by
              rw [probEvent_eq_zero_iff]; intro _ _ h; exact hok ⟨h.1, h.2.1⟩
            rw [this]; exact bot_le
        have h2 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            (match wotsTarget wotsRaw w with | some (_, cw0) => decodeHWots w.l.val p.1 = some cw0 | none => False) |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D sd sw v0 >>= fun sv => pure (y, sv)] ≤ mW := by
          cases hwt : wotsTarget wotsRaw w with
          | none => simp
          | some cw =>
            refine probEvent_fst_le (sampleRem D sd sw v0) (probFailure_sampleRem _ _ _ _)
              (fun y => decodeHWots w.l.val y = some cw.2) mW ?_
            exact probEvent_uniform_decodeHWots_le_max w.l.val w.l.isLt cw.2
        calc _ ≤ mA * mA + mW := add_le_add h1 h2
          _ = mW + mA * mA := add_comm _ _
          _ ≤ c2899 := mW_add_mA_sq_le_c2899

end ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjO2
