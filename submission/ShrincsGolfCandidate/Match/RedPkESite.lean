import ShrincsGolfCandidate.Match.PkChain
import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkELaw

/-!
# Price of a call at a site (`PkESite.lean`)

Package E, B3 of `BillLaw.lean`. `S2795/RedBillMass.lean` and `RedBillSite.lean` at 2,769: with shared merge groups and doubled leaves. The sites
left are chain steps, merged leaves, inner nodes of an owner and hypertree leaves. None of them needs the surcharge (`site_le`).
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolfCandidate.S2769.Fold (foldA)
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (cE ofQ)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.S2795.Red (Gen.call Gen.price_hidden frac_mass_le frac_red_fields)
open scoped ENNReal

/-! ### Nodes -/

theorem red_toNat (A k : Nat) (hA : 0 < A) (h : A * 2 ^ k ≤ 2 ^ 129) (x : BitVec 256) :
    (BitVec.ofNat 129 ((x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k)).toNat =
      (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (x.extractLsb' 0 k).isLt
  have h2 : (x.extractLsb' 128 64).toNat % A + 1 ≤ A := Nat.mod_lt _ hA
  have h3 := Nat.mul_le_mul_right (2 ^ k) h2
  rw [Nat.succ_mul] at h3; omega

theorem mass_step1 (g : Node) : Pr[fun x : BitVec 256 => step1NodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 STEP1_RADIX + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_1 (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_1 121 x _ (red_toNat HI_1 121 (by decide) (by decide) x)
theorem mass_chain (g : Node) : Pr[fun x : BitVec 256 => chainNodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 CHAIN_RADIX + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_A (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_A 121 x _ (red_toNat HI_A 121 (by decide) (by decide) x)
theorem mass_merkle (g : Node) : Pr[fun x : BitVec 256 => merkleNodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 MERKLE_RADIX + fr 1 (2 ^ 184) := by
  apply frac_mass_le HI_A (by decide) (by decide) 120 8 rfl (g.toNat % 2 ^ 120) (g.toNat / 2 ^ 120)
  intro x hx; subst hx; exact frac_red_fields HI_A 120 x _ (red_toNat HI_A 120 (by decide) (by decide) x)

/-! ### Numbers -/

/-- Lift the exact conditional grid inequality to the probability scale. -/
private theorem grid_bound {a b : Nat} (hb : 0 < b) (h : (a : ℚ) / b ≤ SmGrid.nC) :
    fr a b ≤ nC := by
  rw [nC, fr_add (by decide) (by decide)]
  apply fr_le_fr hb.ne' (by decide)
  have he : SmGrid.nC = ((1 * 2 ^ 185 + CHAIN_RADIX * 1 : Nat) : ℚ) /
      ((CHAIN_RADIX * 2 ^ 185 : Nat) : ℚ) := by decide +kernel
  rw [he, div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr (by decide))] at h
  exact_mod_cast h

/-- A fresh physical answer is reduced modulo M in a shared group. -/
theorem mergeNodeOf_mass (x : Node) :
    Pr[fun y : BitVec 256 => mergeNodeOf y = x | $ᵗ BitVec 256] ≤ nC := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256 (fun a => SmGrid.X a = x.toNat) _
    (fun y hy => by rw [← hy, mergeNodeOf_toNat]; rfl)).trans ?_
  apply grid_bound (by decide)
  exact (SmGrid.fresh_mass (SmGrid.modM_mass x.toNat)).trans (by decide +kernel)

attribute [local irreducible] SmGrid.given

open Classical in
/-- Joint posterior for an arbitrary test of all five raw answers and all eight labels. -/
theorem group_joint (sd : List GoodDigest) (sw : Words) (w0 : Plant) (g : MergeGroup)
    (closed : ∀ j, ¬ RawVisible sd sw (g.site j)) (A : SmGrid.Raw → (Fin 8 → Node) → Prop) :
    Pr[fun w => A (groupRaw g w) (fun j => labelNode w.vals (.inr (g.site j))) | rem sd sw w0] =
      fr ((groupGiven sd sw w0 g).filter fun r =>
        A r (fun j => BitVec.ofNat 129 (SmGrid.output r j).val)).card (groupGiven sd sw w0 g).card := by
  simp_rw [group_value]
  exact group_law sd sw w0 g closed (fun r => A r (fun j => BitVec.ofNat 129 (SmGrid.output r j).val))

/-- Applies equally to a physical label and to a label synthesized from two answers. -/
theorem group_hidden (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (g : MergeGroup) (i : Fin 8) (hi : ¬ Disclosed sd sw (.inr (g.site i))) (x : Node) :
    Pr[fun w => labelNode w.vals (.inr (g.site i)) = x | rem sd sw w0] ≤ nC := by
  by_cases hx : ∃ v : SmGrid.Node, BitVec.ofNat 129 v.val = x
  · obtain ⟨v, rfl⟩ := hx
    have hc := group_closed sd sw g i hi
    have hn : i ∉ groupShown sd sw g := fun h => hi ((mem_groupShown g i).mp h)
    refine (probEvent_mono fun w _ hw => ?_).trans
      ((group_law sd sw w0 g hc (fun r => SmGrid.output r i = v)).trans_le ?_)
    · rw [group_value] at hw
      exact grid_node_inj hw
    · exact grid_bound (SmGrid.given_pos (groupShown sd sw g) (SmGrid.output (groupRaw g w0)))
        (SmGrid.group_hidden_le_nC _ _ i hn v)
  · rw [probEvent_eq_zero_iff.mpr fun w _ hw => hx ⟨_, (group_value g w i).symm.trans hw⟩]
    exact bot_le

theorem chain_chain : nC + nC ≤ cE := by
  rw [cE_eq]; unfold nC
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem start_chain : nP + nC ≤ cE := by
  rw [cE_eq]; unfold nP nC
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem seed_guard : nS + n1 ≤ cE := by
  rw [cE_eq]; unfold nS n1
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem n1_le : n1 ≤ nC := add_le_add (fr_le_fr (by norm_num) (by norm_num) (by norm_num)) le_rfl
/-- Two guessed chain ends next to a leaf. -/
theorem nC_sq : nC * nC ≤ fr 1 (2 ^ 252) := by
  have h : nC ≤ fr 1 (2 ^ 126) := by
    unfold nC; rw [fr_add (by norm_num) (by positivity)]
    exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
  refine (mul_le_mul' h h).trans (le_of_eq ?_)
  unfold fr
  rw [← ENNReal.mul_div_mul_comm (.inl (by positivity)) (.inl (by finiteness))]
  norm_num
/-- A doubled leaf: `HI_A * 2^119` values. -/
noncomputable def nL : ℝ≥0∞ := fr 1 (HI_A * 2 ^ 119) + fr 1 (2 ^ (119 + 64))

theorem mass_leaf (l : Nat) (g : Node) : Pr[fun x : BitVec 256 => leafNodeOf l x = g | ($ᵗ BitVec 256)] ≤
    fr 1 (HI_A * 2 ^ leafLo l) + fr 1 (2 ^ (leafLo l + 64)) := by
  apply frac_mass_le HI_A (by decide) (by decide) (leafLo l) (128 - leafLo l) (by have := leafLo_le l; omega) (g.toNat % 2 ^ leafLo l) (g.toNat / 2 ^ leafLo l)
  intro x hx; subst hx; exact frac_red_fields HI_A (leafLo l) x _ (leafNodeOf_toNat l x)

theorem nL_le : nL ≤ nM + nM := by
  unfold nL nM
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem nRep_eq : nRep = nM := rfl

/-- A first or a second call at a doubled leaf: two guessed chain ends, or the input guessed, and the payment. -/
theorem rep_room : nC * nC + mRep ≤ cE := by
  refine (add_le_add nC_sq le_rfl).trans ?_
  rw [cE_eq]; unfold mRep nRep; repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem rep_room2 : fr 1 (2 ^ 256) + mRep ≤ cE := by
  rw [cE_eq]; unfold mRep nRep; repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem merkle_room : nM + nC * nC ≤ cE := by
  refine (add_le_add le_rfl nC_sq).trans ?_
  rw [cE_eq]; unfold nM; rw [fr_add (by norm_num) (by norm_num), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-! ### Values of labels -/

/-- Largest point mass of the node of a site, and of any label. -/
noncomputable def siteMass : Site → ℝ≥0∞
  | .bgsGuard _ _ _ st => if st.val = 0 then n1 else nC
  | .htLeaf l .. => if DBL l.val then nL else nM
  | _ => nC
/-- Point mass of the output of a call at a site that strikes in one call: a doubled leaf strikes through the repeat potential. -/
noncomputable def siteOut : Site → ℝ≥0∞
  | .htLeaf l .. => if DBL l.val then 0 else nM
  | s => siteMass s
noncomputable def labMass : Label → ℝ≥0∞
  | .inl (.inl _) => nS
  | .inl (.inr _) => nP
  | .inr s => siteMass s

theorem mass_site (s : Site) (g : Node) : Pr[fun x : BitVec 256 => siteRed s x = g | ($ᵗ BitVec 256)] ≤ siteMass s := by
  cases s with
  | bgsGuard _ _ _ st => simp only [siteRed, siteMass]; split_ifs; exacts [mass_step1 g, mass_chain g]
  | bgsMerge =>
    simp only [siteRed, siteMass]
    split_ifs
    · exact mergeNodeOf_mass g
    · exact mass_chain g
  | bgsEdge | bgsNode | htF => exact mass_chain g
  | htLeaf l _ _ =>
    simp only [siteRed, siteMass]
    by_cases hd : DBL l.val = true
    · rw [if_pos hd]; have := mass_leaf l.val g; rwa [show leafLo l.val = 119 by simp [leafLo, hd]] at this
    · rw [if_neg hd, leafNodeOf_single (by simpa using hd)]; exact mass_merkle g
theorem siteOut_le (s : Site) : siteOut s ≤ siteMass s := by
  cases s with
  | htLeaf l _ _ => simp only [siteOut, siteMass]; split_ifs; exacts [bot_le, le_rfl]
  | _ => exact le_rfl
theorem siteOut_room (s : Site) : siteOut s + siteRep s ≤ cE := by
  cases s with
  | bgsGuard _ _ _ st => simp only [siteOut, siteMass, siteRep, add_zero]; split_ifs; exacts [n1_le.trans (le_self_add.trans chain_chain), le_self_add.trans chain_chain]
  | bgsMerge | bgsEdge | bgsNode | htF => simp only [siteOut, siteMass, siteRep, add_zero]; exact le_self_add.trans chain_chain
  | htLeaf l _ _ =>
    simp only [siteOut, siteRep]; split_ifs
    · rw [zero_add]; exact le_add_self.trans rep_room
    · rw [add_zero]; exact le_self_add.trans merkle_room

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- **Guessing one hidden value.** -/
theorem label_hidden (hk : SkipOk sw) {u : Label} (hu : ¬ Disclosed sd sw u) (x : Node) :
    Pr[fun w => labelNode w.vals u = x | rem sd sw w0] ≤ labMass u := by
  rcases u with (g | c) | s
  · exact guard_hidden hu x
  · exact start_hidden hk hu x
  · cases hp : s.shared with
    | false =>
      simp only [label_plain _ hp]
      exact site_hidden_plain sd sw w0 hp hu (A := fun z => siteRed s z = x) (mass_site s x)
    | true =>
      obtain ⟨i, hi⟩ := s.shared_index hp
      generalize s.group hp = g at hi
      subst s
      exact group_hidden sd sw w0 g i hu x

/-! ### A call at a site -/

/-- Price of the call `xs` at `s`, for the secrets given everything shown. -/
noncomputable def sitePrice (sd : List GoodDigest) (sw : Words) (w0 : Plant) (s : Site) (xs : List Node) : ℝ≥0∞ :=
  Pr[fun x : BitVec 256 × Plant => HiddenMatch x.2.vals sd sw s xs ∨ s.dbl = false ∧ siteRed s x.1 = labelNode x.2.vals (.inr s) | Gen.call (BitVec 256) (rem sd sw w0)]

theorem mass_out (s : Site) (g : Node) : Pr[fun x : BitVec 256 => s.dbl = false ∧ siteRed s x = g | ($ᵗ BitVec 256)] ≤ siteOut s := by
  cases s with
  | htLeaf l t lf =>
    simp only [siteOut, Site.dbl]
    by_cases hd : DBL l.val = true
    · rw [if_pos hd, probEvent_eq_zero_iff.2 fun x _ h => by rw [hd] at h; exact absurd h.1 (by decide)]
    · rw [if_neg hd]
      refine (probEvent_mono fun x _ h => h.2).trans ?_
      have := mass_site (.htLeaf l t lf) g; simp only [siteMass, if_neg hd] at this; exact this
  | _ => exact (probEvent_mono fun x _ h => h.2).trans (mass_site _ g)

/-- **General price**: the guess of the hidden inputs plus the output. -/
theorem sitePrice_le (s : Site) (xs : List Node) {a : ℝ≥0∞} (ha : Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ a) :
    sitePrice sd sw w0 s xs ≤ a + siteOut s :=
  Gen.price_hidden (rem sd sw w0) (G := fun w => HiddenMatch w.vals sd sw s xs) (T := fun y w => s.dbl = false ∧ siteRed s y = labelNode w.vals (.inr s)) ha
    fun _ => mass_out s _

/-- One hidden input is guessed. -/
theorem match_one (hk : SkipOk sw) {s : Site} (xs : List Node) {u : Label} (hu : u ∈ parents s) (hd : ¬ Disclosed sd sw u) :
    Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ labMass u := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
  rcases hx : xs[i]? with _ | g
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 i u hi hd; rw [hx] at this; cases this]; exact bot_le
  · refine (probEvent_mono fun w _ h => ?_).trans (label_hidden hk hd g)
    have := h.2 i u hi hd; rw [hx] at this; exact (Option.some.inj this).symm

/-- Shared merge labels occur only as the sole input of an edge step. -/
private theorem parent_plain {s a b : Site} (ha : (.inr a : Label) ∈ parents s)
    (hb : (.inr b : Label) ∈ parents s) (hne : a ≠ b) : a.shared = false := by
  have chain (l t f c k hk) (he : (.inr a : Label) = chainLabel l t f c k hk) :
      a.shared = false := by
    cases k <;> cases he
    rfl
  cases s with
  | bgsGuard | bgsEdge =>
    exact (hne (Sum.inr.inj ((List.mem_singleton.mp ha).trans
      (List.mem_singleton.mp hb).symm))).elim
  | bgsMerge | bgsNode =>
    simp only [parents, topEdge, edgeEnd, List.mem_cons, List.not_mem_nil, or_false,
      Sum.inr.injEq] at ha
    rcases ha with rfl | rfl <;> rfl
  | htLeaf =>
    obtain ⟨_, _, he⟩ := List.mem_map.mp ha
    exact chain _ _ _ _ _ _ he.symm
  | htF =>
    rw [parents, List.mem_cons] at ha
    rcases ha with ha | ha
    · exact chain _ _ _ _ _ _ ha
    split at ha
    · contradiction
    rw [foldEnds, List.mem_cons] at ha
    rcases ha with ha | ha
    · exact chain _ _ _ _ _ _ ha
    split at ha
    · exact chain _ _ _ _ _ _ (List.mem_singleton.mp ha)
    · contradiction

/-- Two hidden inputs are guessed. -/
theorem match_two {s : Site} (xs : List Node) {i j : Nat} {a b : Site} (hi : (parents s)[i]? = some (.inr a)) (hj : (parents s)[j]? = some (.inr b))
    (hne : a ≠ b) (ha : ¬ Disclosed sd sw (.inr a)) (hb : ¬ Disclosed sd sw (.inr b)) :
    Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ siteMass a * siteMass b := by
  rcases hx : xs[i]? with _ | g
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 i _ hi ha; rw [hx] at this; cases this]; exact bot_le
  rcases hy : xs[j]? with _ | g'
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 j _ hj hb; rw [hy] at this; cases this]; exact bot_le
  have pa := parent_plain (List.mem_of_getElem? hi) (List.mem_of_getElem? hj) hne
  have pb := parent_plain (List.mem_of_getElem? hj) (List.mem_of_getElem? hi) hne.symm
  refine (probEvent_mono fun w _ h => ?_).trans (sites_hidden_plain sd sw w0 pa pb hne ha hb (A := fun z => siteRed a z = g) (B := fun z => siteRed b z = g')
    (mass_site a g) (mass_site b g'))
  have h1 := h.2 i _ hi ha; have h2 := h.2 j _ hj hb
  rw [hx, label_plain _ pa] at h1; rw [hy, label_plain _ pb] at h2
  exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩

/-- **Second preimage**: all inputs are disclosed. -/
theorem price_second {s : Site} (xs : List Node) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : sitePrice sd sw w0 s xs + siteRep s ≤ cE := by
  refine (add_le_add (sitePrice_le s xs (a := 0) (le_of_eq (probEvent_eq_zero_iff.2 fun w _ h => ?_))) le_rfl).trans ?_
  · obtain ⟨u, hu, hn⟩ := h.1; exact hn (hd u hu)
  · rw [zero_add]; exact siteOut_room s

/-- **One hidden input is enough** if it and the output together cost at most `cE`. -/
theorem price_one (hk : SkipOk sw) {s : Site} (hs : siteRep s = 0) (xs : List Node) (h : ∀ u ∈ parents s, labMass u + siteMass s ≤ cE) :
    sitePrice sd sw w0 s xs + siteRep s ≤ cE := by
  by_cases hd : ∀ u ∈ parents s, Disclosed sd sw u
  · exact price_second xs hd
  · push Not at hd
    obtain ⟨u, hu, hn⟩ := hd
    rw [hs, add_zero]
    exact (sitePrice_le s xs (match_one hk xs hu hn)).trans ((add_le_add le_rfl (siteOut_le s)).trans (h u hu))

theorem labMass_edge (pos r ow d i) : ∀ st hst, labMass (edgeLabel pos r ow d i st hst) = nC
  | 0, _ => by
    unfold edgeLabel
    split_ifs <;> rfl
  | _ + 1, _ => rfl

/-- **An absorbing step costs what an ordinary step costs**: one hidden input is guessed, or the answer hits. -/
theorem price_step (hk : SkipOk sw) (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) (st : Fin (htW l.val - 1)) (xs : List Node) :
    sitePrice sd sw w0 (.htF l tree lf ci st) xs + siteRep (.htF l tree lf ci st) ≤ cE := by
  by_cases hd : Disclosed sd sw (chainLabel l tree lf ci st.val st.isLt.le)
  · exact price_second xs fun u hu => (disclosed_iff u).2 (fold_known ((discK_chain ..).1 ((disclosed_iff _).1 hd)) u hu)
  · rw [show siteRep (.htF l tree lf ci st) = 0 from rfl, add_zero]
    refine (sitePrice_le _ xs (a := labMass (chainLabel l tree lf ci st.val st.isLt.le)) ?_).trans ?_
    · rcases hx : xs[0]? with _ | g
      · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 0 _ rfl hd; rw [hx] at this; cases this]; exact bot_le
      · refine (probEvent_mono fun w _ h => ?_).trans (label_hidden hk hd g)
        have := h.2 0 _ rfl hd; rw [hx] at this; exact (Option.some.inj this).symm
    · obtain ⟨_ | k, hst⟩ := st
      · exact start_chain
      · exact chain_chain

theorem endLabel_eq (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val)) :
    endLabel l tree lf c = .inr (.htF l tree lf c ⟨htW l.val - 2, by have := foldShape l; omega⟩) := by
  have key : ∀ st (hst : st ≤ htW l.val - 1) k (e : st = k + 1), chainLabel l tree lf c st hst = .inr (.htF l tree lf c ⟨k, by omega⟩) := by
    rintro _ _ k rfl; rfl
  exact key _ _ _ (by have := foldShape l; omega)

theorem price_leaf (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (xs : List Node) :
    sitePrice sd sw w0 (.htLeaf l tree lf) xs + siteRep (.htLeaf l tree lf) ≤ cE := by
  by_cases hs : (sw ⟨l, tree, lf⟩).isSome
  · refine price_second xs fun u hu => (disclosed_iff u).2 ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hu
    exact (discK_end ..).2 hs
  have hA := (foldShape l).1
  have hn : ∀ c, ¬ Disclosed sd sw (endLabel l tree lf c) := fun c h => hs ((discK_end ..).1 ((disclosed_iff _).1 h))
  have k0 : (parents (.htLeaf l tree lf))[0]? = some (endLabel l tree lf ⟨foldA l.val + 0, by omega⟩) := rfl
  have k1 : (parents (.htLeaf l tree lf))[1]? = some (endLabel l tree lf ⟨foldA l.val + 1, by omega⟩) := rfl
  refine (add_le_add (sitePrice_le _ xs (a := nC * nC) ?_) le_rfl).trans ?_
  swap
  · simp only [siteOut, siteRep]
    split_ifs
    · rw [add_zero]; exact rep_room
    · rw [add_zero, add_comm]; exact merkle_room
  rcases hx : xs[0]? with _ | g
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 0 _ k0 (hn _); rw [hx] at this; cases this]; exact bot_le
  rcases hy : xs[1]? with _ | g'
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 1 _ k1 (hn _); rw [hy] at this; cases this]; exact bot_le
  have a := hn ⟨foldA l.val + 0, by omega⟩
  have b := hn ⟨foldA l.val + 1, by omega⟩
  rw [endLabel_eq] at a b k0 k1
  refine (probEvent_mono fun w _ h => ?_).trans (sites_hidden_plain sd sw w0
    (s := .htF l tree lf _ _) (t := .htF l tree lf _ _) rfl rfl (fun e => ?_) a b
    (A := fun z => chainNodeOf z = g) (B := fun z => chainNodeOf z = g')
    (mass_chain g) (mass_chain g'))
  · have h1 := h.2 0 _ k0 a; have h2 := h.2 1 _ k1 b
    rw [hx] at h1; rw [hy] at h2
    exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩
  · have := congrArg (fun s : Site => match s with | .htF _ _ _ c _ => c.val | _ => 0) e
    dsimp only at this; omega

/-- **Price of a call at any site**, without surcharge. -/
theorem site_le (hk : SkipOk sw) (s : Site) (xs : List Node) : sitePrice sd sw w0 s xs + siteRep s ≤ cE := by
  cases s with
  | bgsGuard pos ow x st =>
    refine price_one hk rfl xs fun u hu => ?_
    obtain rfl := List.mem_singleton.1 hu
    obtain ⟨_ | k, hst⟩ := st
    · exact seed_guard
    · refine (add_le_add ?_ le_rfl).trans chain_chain
      change (if k = 0 then n1 else nC) ≤ nC
      split_ifs; exacts [n1_le, le_rfl]
  | bgsMerge pos r ow x =>
    refine price_one hk rfl xs fun u hu => ?_
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact chain_chain
  | bgsEdge pos r ow d i st =>
    refine price_one hk rfl xs fun u hu => ?_
    obtain rfl := List.mem_singleton.1 hu
    rw [labMass_edge]; exact chain_chain
  | bgsNode pos r ow d i hd =>
    refine price_one hk rfl xs fun u hu => ?_
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact chain_chain
  | htF l tree lf ci st => exact price_step hk l tree lf ci st xs
  | htLeaf l tree lf => exact price_leaf l tree lf xs

/-- B3. Site calls cost at most `cE`. -/
theorem site_price_le (raw : CtrTab) (hk : SkipOk sw) {q : Query} (h : (frame q).isSome) : price raw sd sw w0 q + repCost q ≤ cE := by
  obtain ⟨⟨s, xs⟩, hf⟩ := Option.isSome_iff_exists.1 h
  unfold price queryBad repCost; rw [hf]
  exact site_le hk s xs
/-- B3. Site calls, with the payment of a doubled leaf. -/
theorem site_price (raw : CtrTab) (hk : SkipOk sw) (_hc : SignedConsistent sd sw) {q : Query} (h : (frame q).isSome) :
    price raw sd sw w0 q + repCost q ≤ cE + cE * surcharge sd := (site_price_le raw hk h).trans le_self_add

end ShrincsGolfCandidate.S2769.Red.PkE

namespace ShrincsGolfCandidate.S2769.Red

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

export PkE (site_hidden_plain sites_hidden_plain group_joint group_hidden)

/-- Explicit parameters for the disclosure interface. Package E keeps its implicit arguments. -/
protected theorem label_hidden (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (hk : SkipOk sw) {u : Label} (hu : ¬ Disclosed sd sw u) (x : Node) :
    Pr[fun w => labelNode w.vals u = x | rem sd sw w0] ≤ PkE.labMass u :=
  PkE.label_hidden hk hu x

end ShrincsGolfCandidate.S2769.Red
