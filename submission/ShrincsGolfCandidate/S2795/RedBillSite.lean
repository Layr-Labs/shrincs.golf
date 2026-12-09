import ShrincsGolfCandidate.S2795.RedBillLaw
import ShrincsGolfCandidate.S2795.RedFtsStrike

/-!
# Price of one hash call (`RedBillSite.lean`)

`queryBad`: call `q` with the fresh answer `y` strikes, or guesses a hidden value. Output hits of doubled nodes are not in it: each call there
pays `mRep` to the potential in `RedBillRep.lean` (`repCost`).

`query_price`: whatever has been signed, one call costs at most `cE`, plus `cE / 2` if `HalfBad`, plus `cE` if `RootBad`.
By kind of strike: `price_second`, `price_single`, `price_pair` (hidden), `price_part`, `price_half`, `price_root`.
`queryBad_of_strike`: every strike at a site that is hashed once is such a call.

All numbers are in the section "Numbers".
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Security (HalfBad RootBad cE ofQ)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

/-! ### Numbers -/

/-- Guard start; chain start; first guard step; chain value; Merkle node with `e` extra calls; counter hash. -/
noncomputable def mS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def mP : ℝ≥0∞ := fr 1 P_F
noncomputable def m1 : ℝ≥0∞ := fr 1 STEP1_RADIX + fr 1 (2 ^ 185)
noncomputable def mC : ℝ≥0∞ := fr 1 CHAIN_RADIX + fr 1 (2 ^ 185)
noncomputable def mM (e : Nat) : ℝ≥0∞ := fr 1 (MERKLE_RADIX e) + fr 1 (2 ^ 184)
noncomputable def mW : ℝ≥0∞ := fr K_HIT_144 (2 ^ 144)
/-- One call at a doubled node: half the point mass, and the small terms of `RepeatCore`. -/
noncomputable def mRep : ℝ≥0∞ := mM 1 / 2 + fr 1 (2 ^ 184)

theorem cE_eq : cE = fr (2 ^ 59 + 140) (140 * 2 ^ 179) := by
  unfold cE ofQ Sheet.c fr
  rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1 <;> · rw [← ENNReal.ofReal_natCast]; congr 1; norm_num

theorem mM_eq (e : Nat) : mM e = fr (2 ^ 64 + mHi e) (mHi e * 2 ^ 184) := by
  have h := mHi_pos e
  unfold mM
  rw [fr_add (by positivity) (by positivity)]
  refine le_antisymm (fr_le_fr (by positivity) (by positivity) (le_of_eq ?_)) (fr_le_fr (by positivity) (by positivity) (le_of_eq ?_)) <;>
    · simp only [MERKLE_RADIX, LO_A]; ring

theorem chain_chain : mC + mC ≤ cE := by
  rw [cE_eq]; unfold mC
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem start_chain : mP + mC ≤ cE := by
  rw [cE_eq]; unfold mP mC
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem seed_guard : mS + m1 ≤ cE := by
  rw [cE_eq]; unfold mS m1
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem m1_le : m1 ≤ mC := add_le_add (fr_le_fr (by norm_num) (by norm_num) (by norm_num)) le_rfl
theorem mC_le : mC ≤ mM 0 := by
  rw [mM_eq]; unfold mC; rw [fr_add (by norm_num) (by positivity)]
  exact fr_le_fr (by norm_num) (by norm_num [mHi]) (by norm_num [mHi])
theorem mS_le : mS ≤ mM 0 := by rw [mM_eq]; exact fr_le_fr (by norm_num) (by norm_num [mHi]) (by norm_num [mHi])
theorem mM_le : ∀ e, mM e ≤ mM 1
  | 0 => by rw [mM_eq, mM_eq]; exact fr_le_fr (by norm_num [mHi]) (by norm_num [mHi]) (by norm_num [mHi])
  | _ + 1 => le_rfl
theorem mM_one_sq : mM 1 * mM 1 ≤ fr 1 (2 ^ 252) := by
  have h : mM 1 ≤ ip 126 := by rw [mM_eq, ip_eq_fr]; exact fr_le_fr (by norm_num [mHi]) (by norm_num) (by norm_num [mHi])
  refine (mul_le_mul' h h).trans (le_of_eq ?_)
  rw [← ip_eq_fr]; unfold ip
  rw [← ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)), ← pow_add]
/-- A single Merkle node, or one call of a doubled node, next to two guessed inputs. -/
theorem merkle_sq : mM 0 + mM 1 * mM 1 ≤ cE := by
  refine (add_le_add le_rfl mM_one_sq).trans ?_
  rw [cE_eq, mM_eq, fr_add (by norm_num [mHi]) (by positivity)]
  exact fr_le_fr (by norm_num [mHi]) (by norm_num) (by norm_num [mHi])
theorem mRep_eq : mRep = fr (2 ^ 64 + 70) (140 * 2 ^ 184) + fr 1 (2 ^ 184) := by
  unfold mRep; rw [mM_eq]; congr 1
  unfold fr
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (.inr (by norm_num)) (.inr (by norm_num))]
  congr 2; norm_num [mHi]
theorem rep_sq : mRep + mM 1 * mM 1 ≤ cE := by
  refine (add_le_add le_rfl mM_one_sq).trans ?_
  rw [cE_eq, mRep_eq, fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by positivity)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem wots_sq : mW + mM 1 * mM 1 ≤ cE := by
  refine (add_le_add le_rfl mM_one_sq).trans ?_
  rw [cE_eq]; unfold mW; rw [fr_add (by norm_num) (by positivity)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem mid_rep : fr 1 (2 ^ 256) + mRep ≤ cE := by
  rw [cE_eq, mRep_eq, fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem merkle_le : mM 0 ≤ cE := le_self_add.trans merkle_sq
theorem mRep_le : mRep ≤ cE := le_self_add.trans rep_sq
theorem mM1_le_two_cE : mM 1 ≤ cE + cE := by
  rw [cE_eq, mM_eq, fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num [mHi]) (by norm_num) (by norm_num [mHi])
/-- **Half-known round-0 root**: one chain value and one call at a doubled node, at most `1.5 cE`. -/
theorem chain_rep : mC + mRep ≤ cE + cE / 2 := by
  have e : cE / 2 = fr (2 ^ 59 + 140) (140 * 2 ^ 180) := by
    rw [cE_eq]; unfold fr
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (.inr (by norm_num)) (.inr (by norm_num))]
    congr 2; norm_num
  rw [e, cE_eq, mRep_eq]; unfold mC
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num),
    fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
/-- **Node above a known doubled root**: one doubled Merkle node and one call at a doubled node, at most `3 cE`. -/
theorem merkle1_rep : mM 1 + mRep ≤ cE + 2 * cE := by
  rw [show (2 : ℝ≥0∞) * cE = cE + cE from two_mul cE, add_comm cE (cE + cE)]
  exact add_le_add mM1_le_two_cE mRep_le

/-! ### Values of labels -/

/-- Largest point mass of the node of a site, and of any label. -/
noncomputable def siteMass : Site → ℝ≥0∞
  | .bgsGuard _ _ _ st => if st.val = 0 then m1 else mC
  | .bgsMerge .. | .bgsEdge .. | .htF .. => mC
  | .bgsNode _ r _ d _ _ => if r.val = 0 ∧ d.val = 0 then mM 1 else mC
  | .bgsMerkle .. => mM 1
  | .htLeaf l .. => mM (htLeafExtra l.val)
  | .htH l _ k _ => mM (htNodeExtra l.val k.val)
noncomputable def labMass : Label → ℝ≥0∞
  | .inl (.inl _) => mS
  | .inl (.inr _) => mP
  | .inr s => siteMass s

theorem mass_site (s : Site) (g : Node) : Pr[fun x : BitVec 256 => siteRed s x = g | ($ᵗ BitVec 256)] ≤ siteMass s := by
  cases s with
  | bgsGuard _ _ _ st => simp only [siteRed, siteMass]; split_ifs; exacts [mass_step1 g, mass_chain g]
  | bgsNode _ r _ d _ _ => simp only [siteRed, siteMass]; split_ifs; exacts [mass_merkle 1 g, mass_chain g]
  | bgsMerge | bgsEdge | htF => exact mass_chain g
  | bgsMerkle => exact mass_merkle 1 g
  | htLeaf l => exact mass_merkle (htLeafExtra l.val) g
  | htH l _ k => exact mass_merkle (htNodeExtra l.val k.val) g

/-- A site hashed once is at most a single Merkle node. -/
theorem siteMass_le_single {s : Site} (h : siteExtra s = 0) : siteMass s ≤ mM 0 := by
  cases s with
  | bgsGuard _ _ _ st => simp only [siteMass]; split_ifs; exacts [m1_le.trans mC_le, mC_le]
  | bgsNode _ r _ d _ _ =>
    have hnd : ¬ (r.val = 0 ∧ d.val = 0) := by
      intro ha; simp [siteExtra, ftsRootExtra, ha.1, ha.2] at h
    simp only [siteMass, if_neg hnd]; exact mC_le
  | bgsMerge | bgsEdge | htF => exact mC_le
  | bgsMerkle => simp [siteExtra] at h
  | htLeaf l => have h : htLeafExtra l.val = 0 := h; simp only [siteMass, h, le_rfl]
  | htH l _ k _ => have h : htNodeExtra l.val k.val = 0 := h; simp only [siteMass, h, le_rfl]
theorem siteMass_le (s : Site) : siteMass s ≤ mM 1 := by
  by_cases h : siteExtra s = 0
  · exact (siteMass_le_single h).trans (mM_le 0)
  · cases s with
    | bgsGuard | bgsMerge | bgsEdge | htF => exact absurd rfl h
    | bgsNode _ r _ d _ _ =>
      have ha : r.val = 0 ∧ d.val = 0 := by
        by_contra hna; apply h; simp [siteExtra, ftsRootExtra]; intro h1 h2; exact absurd ⟨congrArg Fin.val h1, h2⟩ hna
      simp only [siteMass, if_pos ha, le_rfl]
    | bgsMerkle => exact le_rfl
    | htLeaf l => exact mM_le _
    | htH l _ k => exact mM_le _

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- **Guessing one hidden value.** -/
theorem label_hidden (hk : SkipOk sw) {u : Label} (hu : ¬ Disclosed sd sw u) (x : Node) :
    Pr[fun w => labelNode w.vals u = x | rem sd sw w0] ≤ labMass u := by
  rcases u with (g | c) | s
  · exact guard_hidden hu x
  · exact start_hidden hk hu x
  · exact site_hidden hu (A := fun z => siteRed s z = x) (mass_site s x)

/-! ### A call at a site -/

/-- The hidden inputs of `s` are guessed. -/
def HiddenMatch (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧ ∀ (i : Nat) u, (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)

/-- The call `xs` at `s` guesses the hidden inputs, or its answer hits (sites hashed once). -/
def siteBad (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) (y : BitVec 256) (v : CircuitVals) : Prop :=
  HiddenMatch v sd sw s xs ∨ siteExtra s = 0 ∧ matchesSite v s y

/-- Payment to the potential of the doubled nodes. -/
noncomputable def siteRep (s : Site) : ℝ≥0∞ := if siteExtra s = 0 then 0 else mRep

/-- Price of the call `xs` at `s`, for the secrets given everything signed. -/
noncomputable def sitePrice (sd : List GoodDigest) (sw : Words) (w0 : Plant) (s : Site) (xs : List Node) : ℝ≥0∞ :=
  Pr[fun x : BitVec 256 × Plant => siteBad sd sw s xs x.1 x.2.vals | Gen.call (BitVec 256) (rem sd sw w0)] + siteRep s

/-- Price of hitting the output of `s`. -/
noncomputable def siteOut (s : Site) : ℝ≥0∞ := if s = topRootSite then mS else if siteExtra s = 0 then siteMass s else mRep

theorem siteOut_single {s : Site} (h1 : s ≠ topRootSite) (h : siteExtra s = 0) : siteOut s = siteMass s := by rw [siteOut, if_neg h1, if_pos h]
theorem siteOut_rep {s : Site} (h1 : s ≠ topRootSite) (h : siteExtra s ≠ 0) : siteOut s = mRep := by rw [siteOut, if_neg h1, if_neg h]

theorem siteOut_sq (s : Site) : siteOut s + mM 1 * mM 1 ≤ cE := by
  unfold siteOut
  split_ifs with h1 h2
  · exact (add_le_add mS_le le_rfl).trans merkle_sq
  · exact (add_le_add (siteMass_le_single h2) le_rfl).trans merkle_sq
  · exact rep_sq

theorem mass_matches (s : Site) (h0 : siteExtra s = 0) (v : CircuitVals) : Pr[fun y => matchesSite v s y | ($ᵗ BitVec 256)] ≤ siteOut s := by
  unfold matchesSite siteOut
  split_ifs with h1
  · refine probEvent_uniform_lowBits_le 128 128 rfl (pkRootOf (v.av topRootSite)).toNat _ fun x hx => ?_
    rw [← hx, pkRootOf, toNat_extract]; simp
  · exact mass_site s _

/-- **General price**: the guess of the hidden inputs plus the output. -/
theorem sitePrice_le (s : Site) (xs : List Node) {a : ℝ≥0∞} (ha : Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ a) :
    sitePrice sd sw w0 s xs ≤ a + siteOut s := by
  unfold sitePrice siteRep
  by_cases h0 : siteExtra s = 0
  · rw [if_pos h0, add_zero]
    refine (probEvent_mono fun x _ h => ?_).trans (Gen.price_hidden (rem sd sw w0) (G := fun w => HiddenMatch w.vals sd sw s xs)
      (T := fun y w => matchesSite w.vals s y) ha fun w => mass_matches s h0 w.vals)
    exact h.imp id And.right
  · rw [if_neg h0, siteOut, if_neg (ne_topRootSite_of_extra (Nat.pos_of_ne_zero h0)), if_neg h0]
    refine add_le_add ((probEvent_mono fun x _ h => ?_).trans (Gen.call_snd_le (Y := BitVec 256) _ ha)) le_rfl
    exact h.resolve_right fun a => h0 a.1

/-- One hidden input is guessed. -/
theorem match_one (hk : SkipOk sw) {s : Site} (xs : List Node) {u : Label} (hu : u ∈ parents s) (hd : ¬ Disclosed sd sw u) :
    Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ labMass u := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
  rcases hx : xs[i]? with _ | g
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 i u hi hd; rw [hx] at this; cases this]; exact bot_le
  · refine (probEvent_mono fun w _ h => ?_).trans (label_hidden hk hd g)
    have := h.2 i u hi hd; rw [hx] at this; exact (Option.some.inj this).symm

/-- Two hidden inputs are guessed. -/
theorem match_two {s : Site} (xs : List Node) {i j : Nat} {a b : Site} (hi : (parents s)[i]? = some (.inr a)) (hj : (parents s)[j]? = some (.inr b))
    (hne : a ≠ b) (ha : ¬ Disclosed sd sw (.inr a)) (hb : ¬ Disclosed sd sw (.inr b)) :
    Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ mM 1 * mM 1 := by
  rcases hx : xs[i]? with _ | g
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 i _ hi ha; rw [hx] at this; cases this]; exact bot_le
  rcases hy : xs[j]? with _ | g'
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 j _ hj hb; rw [hy] at this; cases this]; exact bot_le
  refine (probEvent_mono fun w _ h => ?_).trans (sites_hidden hne ha hb (A := fun z => siteRed a z = g) (B := fun z => siteRed b z = g')
    ((mass_site a g).trans (siteMass_le a)) ((mass_site b g').trans (siteMass_le b)))
  have h1 := h.2 i _ hi ha; have h2 := h.2 j _ hj hb
  rw [hx] at h1; rw [hy] at h2
  exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩

/-! ### Prices by kind -/

/-- **Second preimage**: all inputs are disclosed. -/
theorem price_second {s : Site} (xs : List Node) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : sitePrice sd sw w0 s xs ≤ cE := by
  refine (sitePrice_le s xs (a := 0) (le_of_eq (probEvent_eq_zero_iff.2 fun w _ h => ?_))).trans ?_
  · obtain ⟨u, hu, hn⟩ := h.1; exact hn (hd u hu)
  · rw [zero_add]; exact le_self_add.trans (siteOut_sq s)

theorem edgeEnd_mass (pos r ow d i) : labMass (edgeEnd pos r ow d i) = mC := rfl

theorem labMass_edge (pos r ow d i) : ∀ st hst, labMass (edgeLabel pos r ow d i st hst) = mC
  | 0, _ => by
    unfold edgeLabel
    split_ifs
    · rfl
    · rfl
    · exact if_neg fun h => Nat.succ_ne_zero _ h.2
  | _ + 1, _ => rfl

theorem htL_ge (l : Nat) : 21 ≤ htL l := by unfold htL; split <;> decide

/-- One-input sites: the hidden input and the output together cost at most `cE`. -/
theorem single_mass {s : Site} {u : Label} (hp : parents s = [u]) : labMass u + siteOut s ≤ cE := by
  cases s with
  | bgsGuard pos ow x st =>
    obtain rfl := (List.cons.inj hp).1
    rw [siteOut_single (fun h => by cases h) rfl]
    obtain ⟨st, hst⟩ := st
    rcases st with _ | k
    · exact seed_guard
    · refine (add_le_add ?_ le_rfl).trans chain_chain
      change (if k = 0 then m1 else mC) ≤ mC
      split_ifs; exacts [m1_le, le_rfl]
  | bgsEdge pos r ow d i st =>
    obtain rfl := (List.cons.inj hp).1
    rw [siteOut_single (fun h => by cases h) rfl, labMass_edge]; exact chain_chain
  | htF l tree lf ci st =>
    obtain rfl := (List.cons.inj hp).1
    rw [siteOut_single (fun h => by cases h) rfl]
    obtain ⟨st, hst⟩ := st
    rcases st with _ | k
    · exact start_chain
    · exact chain_chain
  | bgsMerge | bgsNode | bgsMerkle | htH => exact absurd (congrArg List.length hp) (by simp [parents, topEdges])
  | htLeaf l tree lf =>
    have h := congrArg List.length hp
    rw [parents_length] at h
    have := htL_ge l.val
    simp only [arity, List.length_cons, List.length_nil] at h; omega

/-- **Hidden, one input**: chain steps, the first step from a start, guard steps. -/
theorem price_single (hk : SkipOk sw) {s : Site} {u : Label} (hp : parents s = [u]) (xs : List Node) : sitePrice sd sw w0 s xs ≤ cE := by
  by_cases hd : Disclosed sd sw u
  · exact price_second xs fun v hv => by rw [hp, List.mem_singleton] at hv; rwa [hv]
  · exact (sitePrice_le s xs (match_one hk xs (by rw [hp]; exact List.mem_singleton_self u) hd)).trans (single_mass hp)

theorem edgeEnd_ne (pos r ow d) {i j : Fin (2 ^ (d.val + 1))} (h : i.val ≠ j.val) : edgeEnd pos r ow d i ≠ edgeEnd pos r ow d j := fun e => by
  simp only [edgeEnd, Sum.inr.injEq, Site.bgsEdge.injEq, heq_eq_eq, true_and, and_true] at e
  exact h (congrArg Fin.val e)

theorem ownerNode_inj {pos : PosN} {i j : Nat} : ∀ {k hk hi hj}, ownerNode pos k i hk hi = ownerNode pos k j hk hj → i = j
  | 0, _, _, _, h => congrArg (fun s : Site => match s with | .bgsNode _ _ ow _ _ _ => ow.val | _ => 0) h
  | _ + 1, _, _, _, h => by
    simp only [ownerNode, Site.bgsMerkle.injEq, heq_eq_eq, true_and] at h; exact congrArg Fin.val h

theorem htNode_inj {l : Fin 4} {tree : TreeN l.val} {i j : Nat} : ∀ {k hk hi hj}, htNode l tree k i hk hi = htNode l tree k j hk hj → i = j
  | 0, _, _, _, h => by
    simp only [htNode, Site.htLeaf.injEq, heq_eq_eq, true_and] at h; exact congrArg Fin.val h
  | k + 1, _, hi, hj, h => by
    have key : ∀ x, x < htWidth l.val (k + 1) → ¬ x < htCalls l.val k → htDeep l.val / 2 ≤ x := fun x hx hc => by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact Nat.le_of_not_lt hc
      · rw [htWidth_succ (by omega)] at hx; exact absurd hx hc
    simp only [htNode] at h
    split_ifs at h with h1 h2 h2
    · simp only [Site.htH.injEq, heq_eq_eq, true_and] at h; exact congrArg Fin.val h
    · simp only [Site.htLeaf.injEq, heq_eq_eq, true_and, Fin.mk.injEq] at h
      have := key i hi h1; have := key j hj h2; omega

/-- Sites with two or more inputs: the first two are different sites. -/
theorem two_parents (s : Site) (h : 2 ≤ arity s) : ∃ a b : Site, (parents s)[0]? = some (.inr a) ∧ (parents s)[1]? = some (.inr b) ∧ a ≠ b := by
  cases s with
  | bgsGuard | bgsEdge | htF => exact absurd h (by simp [arity])
  | bgsMerge pos r ow x => exact ⟨_, _, rfl, rfl, fun e => edgeEnd_ne _ _ _ _ Nat.zero_ne_one (congrArg Sum.inr e)⟩
  | bgsNode pos r ow d i hr => exact ⟨_, _, rfl, rfl, fun e => edgeEnd_ne _ _ _ _ (by dsimp only; omega) (congrArg Sum.inr e)⟩
  | bgsMerkle pos k i => exact ⟨_, _, rfl, rfl, fun e => absurd (ownerNode_inj e) (by omega)⟩
  | htH l tree k i => exact ⟨_, _, rfl, rfl, fun e => absurd (htNode_inj e) (by omega)⟩
  | htLeaf l tree lf =>
    have h0 : 0 < htL l.val := by change 2 ≤ htL l.val at h; omega
    have hw : htW l.val - 1 = (htW l.val - 2) + 1 := by have := htW_bounds l.val; omega
    have key : ∀ c : Fin (htL l.val), (parents (.htLeaf l tree lf))[c.val]? = some (.inr (.htF l tree lf c ⟨htW l.val - 2, by omega⟩)) := fun c => by
      simp only [parents, List.getElem?_map, List.getElem?_eq_getElem (l := List.finRange (htL l.val)) (i := c.val) (by simp), List.getElem_finRange,
        Option.map_some]
      congr 1
      have : ∀ st (hst : st ≤ htW l.val - 1) k (e : st = k + 1), chainLabel l tree lf c st hst = .inr (.htF l tree lf c ⟨k, by omega⟩) := by
        rintro _ _ k rfl; rfl
      exact this _ _ _ hw
    refine ⟨_, _, key ⟨0, h0⟩, key ⟨1, h⟩, fun e => ?_⟩
    exact absurd (congrArg (fun s : Site => match s with | .htF _ _ _ c _ => c.val | _ => 0) e) Nat.zero_ne_one

/-- **Hidden pair**: no input is disclosed. -/
theorem price_pair {s : Site} (h2 : 2 ≤ arity s) (hd : ∀ u ∈ parents s, ¬ Disclosed sd sw u) (xs : List Node) : sitePrice sd sw w0 s xs ≤ cE := by
  obtain ⟨a, b, ha, hb, hne⟩ := two_parents s h2
  refine (sitePrice_le s xs (match_two xs ha hb hne (hd _ (List.mem_of_getElem? ha)) (hd _ (List.mem_of_getElem? hb)))).trans ?_
  rw [add_comm]; exact siteOut_sq s

/-- **One known half and a chain output** (merged leaves, nodes inside an owner): `2 / CHAIN_RADIX`, at most `cE`. No bad event is needed. -/
theorem price_part (hk : SkipOk sw) {s : Site} (hs : ChainPair s) (hd : PartIn sd sw s) (xs : List Node) : sitePrice sd sw w0 s xs ≤ cE := by
  obtain ⟨u, hu, hn⟩ := hd.2
  refine (sitePrice_le s xs (match_one hk xs hu hn)).trans ?_
  obtain ⟨pos, r, ow, d, i, rfl⟩ := parents_chainPair hs u hu
  have e : siteOut s = mC := by
    cases s <;> first | exact hs.elim | skip
    · exact siteOut_single (fun h => by cases h) rfl
    · exact (siteOut_single (fun h => by cases h) (by simp [siteExtra, ftsRootExtra]; intro _ h2; exact hs h2)).trans (if_neg fun a => hs a.2)
  rw [edgeEnd_mass, e]; exact chain_chain

/-- **Round-0 root with one known half**: at most `1.5 cE`. -/
theorem price_half (hk : SkipOk sw) (pos : PosN) (o : Fin (posU pos.val)) (hd : PartIn sd sw (ownerRoot pos o)) (xs : List Node) :
    sitePrice sd sw w0 (ownerRoot pos o) xs ≤ cE + cE / 2 := by
  obtain ⟨u, hu, hn⟩ := hd.2
  refine (sitePrice_le _ xs (match_one hk xs hu hn)).trans ?_
  have e : labMass u = mC := by
    simp only [ownerRoot, parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rfl
  rw [e, siteOut_rep (fun h => by cases h) (by simp [siteExtra, ownerRoot, ftsRootExtra])]
  exact chain_rep

theorem ownerNode_mass (pos) : ∀ k i hk hi, siteMass (ownerNode pos k i hk hi) = mM 1
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

/-- **Node of the owner tree with one known child**: at most `3 cE`. -/
theorem price_root (hk : SkipOk sw) (pos : PosN) (k i) (hd : PartIn sd sw (.bgsMerkle pos k i)) (xs : List Node) :
    sitePrice sd sw w0 (.bgsMerkle pos k i) xs ≤ cE + 2 * cE := by
  obtain ⟨u, hu, hn⟩ := hd.2
  refine (sitePrice_le _ xs (match_one hk xs hu hn)).trans ?_
  have e : labMass u = mM 1 := by
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact ownerNode_mass ..
  rw [e, siteOut_rep (fun h => by cases h) (by simp [siteExtra])]
  exact merkle1_rep

open Classical in
/-- Factor on `cE`: 1, and more only after a bad event (`1/2` for `HalfBad`, plus `3/2` for `RootBad` since `RootBad → HalfBad`, total `2`). -/
noncomputable def surcharge (sd : List GoodDigest) : ℝ≥0∞ := (if HalfBad sd then 1 / 2 else 0) + if RootBad sd then 3 / 2 else 0

/-- **Price of a call at any site.** -/
theorem site_price (hk : SkipOk sw) (s : Site) (xs : List Node) : sitePrice sd sw w0 s xs ≤ cE + cE * surcharge sd := by
  by_cases h2 : 2 ≤ arity s
  swap
  · obtain ⟨u, hp⟩ : ∃ u, parents s = [u] := by
      cases s with
      | bgsGuard | bgsEdge | htF => exact ⟨_, rfl⟩
      | bgsMerge | bgsNode | bgsMerkle | htH => exact absurd le_rfl h2
      | htLeaf l => exact absurd ((by decide : 2 ≤ 21).trans (htL_ge l.val)) h2
    exact (price_single hk hp xs).trans le_self_add
  by_cases hA : AllOrNone sd sw s
  · rcases hA with hd | hd
    · exact (price_second xs hd).trans le_self_add
    · exact (price_pair h2 hd xs).trans le_self_add
  have hp := partIn_of_not hA
  have hHalf : HalfBad sd → cE + cE / 2 ≤ cE + cE * surcharge sd := fun h => by
    refine add_le_add le_rfl ?_
    unfold surcharge; rw [if_pos h, mul_add, mul_one_div]; exact le_self_add
  have hRoot : RootBad sd → cE + 2 * cE ≤ cE + cE * surcharge sd := fun h => by
    refine add_le_add le_rfl ?_
    have hH := halfBad_of_rootBad h
    have hsum : (1 / 2 : ℝ≥0∞) + 3 / 2 = 2 := by
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    unfold surcharge; rw [if_pos hH, if_pos h, hsum, mul_comm]
  cases s with
  | bgsGuard | bgsEdge | htF => exact absurd h2 (by simp [arity])
  | bgsMerge => exact (price_part hk (s := .bgsMerge ..) trivial hp xs).trans le_self_add
  | bgsNode pos r ow d i hr =>
    by_cases hd : d.val = 0
    · obtain ⟨o, e⟩ := bgsNode_root (pos := pos) (ow := ow) (i := i) (hr := hr) hd
      rw [e] at hp hA ⊢
      exact (price_half hk pos o hp xs).trans (hHalf (by by_contra hH; exact hA (allOrNone_ownerRoot hH pos o)))
    · exact (price_part hk (s := .bgsNode pos r ow d i hr) hd hp xs).trans le_self_add
  | bgsMerkle pos k i => exact (price_root hk pos k i hp xs).trans (hRoot (by by_contra hR; exact hA (allOrNone_bgsMerkle hR pos k i)))
  | htLeaf => exact absurd (allOrNone_htLeaf ..) hA
  | htH => exact absurd (allOrNone_htH ..) hA

/-- A call that strikes a site hashed once is bad. -/
theorem siteBad_of_strike {h : Hash} {w : Plant} {Q : Query → Prop} {s : Site} {xs : List Node} (h0 : siteExtra s = 0)
    (a : IsStrike h w.vals sd sw Q s xs) : siteBad sd sw s xs (h (siteQuery s xs)) w.vals := by
  refine .inr ⟨h0, ?_⟩
  have b := a.hit; rw [h0] at b; exact b

/-! ### Any call -/

/-- Call `q` with the answer `y` strikes or guesses a secret. `tgt` holds the words that the signer uses, chosen before the secrets are drawn. -/
noncomputable def queryBad (tgt : Words) (sd : List GoodDigest) (sw : Words) (q : Query) (y : BitVec 256) (w : Plant) : Prop :=
  match frame q with
  | some (s, xs) => siteBad sd sw s xs y w.vals
  | none => match repFrame q with
    | some (s, i, x) => ¬ MidDisclosed sd sw s ∧ x = callAns w.vals s i
    | none => match prfAny q with
      | some (k, _) => skSeedOf w.key = k
      | none => match prfMsgFrame q with
        | some (k, _) => skPrfOf w.key = k
        | none => match wotsFrame q with
          | some (f, _, lt, rt) => (sw f = none ∧ (lt, rt) = msgPair w.vals f) ∨
              ∃ ds, tgt f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds
          | none => False

/-- Payment of `q` to the potential of the doubled nodes. -/
noncomputable def repCost (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s, _) => siteRep s
  | none => match repFrame q with
    | some _ => mRep
    | none => 0

theorem msgChild_ne (f : WotsLeaf) : msgChild f 0 ≠ msgChild f 1 := fun e => by
  unfold msgChild at e
  split_ifs at e
  · exact absurd (ownerNode_inj e) (by decide)
  · exact absurd (htNode_inj e) (by decide)

theorem key_prf (k : BitVec 128) : Pr[fun x : BitVec 256 => skPrfOf x = k | ($ᵗ BitVec 256)] ≤ cE := by
  refine (probEvent_uniform_lowBits_le 128 128 rfl k.toNat _ fun x hx => ?_).trans (mS_le.trans merkle_le)
  rw [← hx, skPrfOf, toNat_extract]; simp

theorem key_seed (k : BitVec 128) : Pr[fun x : BitVec 256 => skSeedOf x = k | ($ᵗ BitVec 256)] ≤ cE := by
  refine le_trans ?_ (mS_le.trans merkle_le)
  refine (probEvent_uniform_toNat_le 256 (fun n => True ∧ n / 2 ^ 128 = k.toNat) _ fun x hx => ⟨trivial, ?_⟩).trans ?_
  · rw [← hx, skSeedOf, toNat_extract]
    exact (Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact x.isLt)).symm
  · have hc := card_range_mul_filter (2 ^ 128) (fun _ => True) (fun y => y = k.toNat) (2 ^ 128)
    rw [← pow_add, card_true] at hc
    have hle := hc.trans_le (Nat.mul_le_mul_left _ (card_filter_eq_le _ _))
    exact (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hle)).trans
      (fr_le_fr (by positivity) (by positivity) (by norm_num))

/-- The second call of a doubled node on its hidden first answer. -/
theorem mid_price {s : Site} {i : Nat} (hi : i < siteExtra s) (x : BitVec 256) :
    Pr[fun z : BitVec 256 × Plant => ¬ MidDisclosed sd sw s ∧ x = callAns z.2.vals s i | Gen.call (BitVec 256) (rem sd sw w0)] ≤ fr 1 (2 ^ 256) := by
  have h : Pr[fun w : Plant => ¬ MidDisclosed sd sw s ∧ x = callAns w.vals s i | rem sd sw w0] ≤ fr 1 (2 ^ 256) := by
    by_cases hd : MidDisclosed sd sw s
    · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 hd]; exact bot_le
    · refine (probEvent_mono fun w _ h => ?_).trans (mid_hidden hd x)
      have := h.2; rwa [callAns_of_lt _ hi] at this
  exact Gen.call_snd_le (Y := BitVec 256) _ h

theorem seed_price (k : BitVec 128) : Pr[fun z : BitVec 256 × Plant => skSeedOf z.2.key = k | Gen.call (BitVec 256) (rem sd sw w0)] ≤ cE :=
  Gen.call_snd_le (Y := BitVec 256) _ (Q := fun w : Plant => skSeedOf w.key = k) (key_hidden (A := fun z => skSeedOf z = k) (key_seed k))
theorem prf_price (k : BitVec 128) : Pr[fun z : BitVec 256 × Plant => skPrfOf z.2.key = k | Gen.call (BitVec 256) (rem sd sw w0)] ≤ cE :=
  Gen.call_snd_le (Y := BitVec 256) _ (Q := fun w : Plant => skPrfOf w.key = k) (key_hidden (A := fun z => skPrfOf z = k) (key_prf k))

/-- **Counter hash**: the pair of an unsigned leaf is guessed, or the answer gives the signer's word and carry. -/
theorem wots_price (tgt : Words) (hc : SignedConsistent sd sw) (f : WotsLeaf) (lt rt : Node) :
    Pr[fun x : BitVec 256 × Plant => (sw f = none ∧ (lt, rt) = msgPair x.2.vals f) ∨
      ∃ ds, tgt f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf x.2.vals f) x.1 = some ds | Gen.call (BitVec 256) (rem sd sw w0)] ≤ cE := by
  have h1 : Pr[fun w : Plant => sw f = none ∧ (lt, rt) = msgPair w.vals f | rem sd sw w0] ≤ mM 1 * mM 1 := by
    by_cases h0 : sw f = none
    · have hn : ∀ b, ¬ Disclosed sd sw (.inr (msgChild f b)) := fun b h => by rw [disclosed_msgChild hc, h0] at h; cases h
      refine (probEvent_mono fun w _ h => ?_).trans (sites_hidden (msgChild_ne f) (hn 0) (hn 1) (A := fun z => siteRed (msgChild f 0) z = lt)
        (B := fun z => siteRed (msgChild f 1) z = rt) ((mass_site _ lt).trans (siteMass_le _)) ((mass_site _ rt).trans (siteMass_le _)))
      have e := Prod.mk.inj h.2; exact ⟨e.1.symm, e.2.symm⟩
    · rw [probEvent_eq_zero_iff.2 fun w _ h => h0 h.1]; exact bot_le
  have h2 : ∀ w : Plant, Pr[fun y => ∃ ds, tgt f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds | ($ᵗ BitVec 256)] ≤ mW := fun w => by
    rcases ht : tgt f with _ | ds
    · rw [probEvent_eq_zero_iff.2 fun y _ h => by obtain ⟨_, h, _⟩ := h; cases h]; exact bot_le
    · refine (probEvent_mono fun y _ h => ?_).trans (mass_wots f.l.isLt (auth0CarryOf w.vals f) ds)
      obtain ⟨ds', e, h⟩ := h; rwa [Option.some.inj e]
  refine (Gen.price_hidden (rem sd sw w0) h1 h2).trans ?_
  rw [add_comm]; exact wots_sq

/-- **The price of one hash call** (the interface `ChargeOK` of the 2,803 proof). Whatever has been signed, and however many starts of a leaf group
are known: at most `cE`, plus `cE / 2` after `HalfBad`, plus `cE` after `RootBad`. -/
theorem query_price (tgt : Words) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (w0 : Plant) (q : Query) :
    Pr[fun x : BitVec 256 × Plant => queryBad tgt sd sw q x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)] + repCost q ≤ cE + cE * surcharge sd := by
  unfold queryBad repCost
  rcases frame q with _ | ⟨s, xs⟩
  swap; · exact site_price hk s xs
  refine le_trans ?_ (le_self_add (b := cE * surcharge sd))
  rcases hr : repFrame q with _ | ⟨s, i, x⟩
  swap; · exact (add_le_add (mid_price (siteRepQuery_of_repFrame hr).2 x) (le_refl mRep)).trans mid_rep
  refine (add_zero _).trans_le ?_
  rcases prfAny q with _ | ⟨k, _⟩
  swap; · exact seed_price k
  rcases prfMsgFrame q with _ | ⟨k, _⟩
  swap; · exact prf_price k
  rcases wotsFrame q with _ | ⟨f, _, lt, rt⟩
  · exact (probEvent_eq_zero_iff.2 fun _ _ h => h).trans_le bot_le
  · exact wots_price tgt hc f lt rt

/-- **Strikes are bad calls**, at every site that is hashed once (all few-time sites are). -/
theorem queryBad_of_strike {tgt : Words} {h : Hash} {w : Plant} {Q : Query → Prop} {s : Site} {xs : List Node} (h0 : siteExtra s = 0)
    (a : IsStrike h w.vals sd sw Q s xs) : queryBad tgt sd sw (siteQuery s xs) (h (siteQuery s xs)) w := by
  unfold queryBad; rw [frame_siteQuery s xs a.len]; exact siteBad_of_strike h0 a

end ShrincsGolfCandidate.S2795.Red
