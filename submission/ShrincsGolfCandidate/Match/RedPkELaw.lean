import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.SmGrid
import ShrincsGolfCandidate.Match.NumPrime
import ShrincsGolfCandidate.S2795.RedBillMass

/-!
# Hidden secrets given everything shown (`PkELaw.lean`)

Package E, D3 of `BillLaw.lean`, and the laws of hidden starts, guard starts and site answers (`S2795/RedField.lean`, `RedBillLaw.lean`). Every group has
up to 25 coefficients, and at most 24 of its starts are ever shown, so a hidden start is uniform below `P_F`.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.S2795.Red (Gen.Points Gen.Free Gen.eval Gen.start_free Gen.unif_tower Gen.polyP mass_seed mass_start card_getD_eq)
open scoped ENNReal

/-! ### Chain starts -/

theorem prime_P : Nat.Prime P_F := Match2769.prime_PF
instance : Fact (Nat.Prime P_F) := ⟨prime_P⟩
instance : NeZero P_F := ⟨prime_P.ne_zero⟩

/-- A chain of a leaf group: leaf modulo 12, chain. -/
abbrev GPt : Type := Fin 12 × Fin L_MAX
def feNode (a : Fe) : Node := BitVec.ofNat 129 a.val
theorem p_lt : P_F < 2 ^ 129 := by decide +kernel
theorem feNode_toNat (a : Fe) : (feNode a).toNat = a.val := by rw [feNode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a.isLt.trans p_lt)]
theorem feNode_injective : Function.Injective feNode := fun a b h => Fin.ext (by rw [← feNode_toNat a, h, feNode_toNat])
def ptNat (x : GPt) : Nat := L_MAX * x.1.val + x.2.val + 1
theorem points : Gen.Points P_F ptNat where
  lt x := by
    have h1 := x.1.isLt; have h2 := x.2.isLt
    have h3 : 265 < P_F := by decide +kernel
    refine lt_trans ?_ h3
    unfold ptNat; simp only [L_MAX] at h2 ⊢; omega
  inj x y h := by
    have h1 := x.2.isLt; have h2 := y.2.isLt
    unfold ptNat at h; simp only [L_MAX] at h h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
def startF {n : Nat} (a : Fin n → Fe) (x : GPt) : Fe := Gen.eval ptNat a x
theorem polyAt_eq (x : Nat) : ∀ cs, polyAt x cs = Gen.polyP P_F x cs
  | [] => rfl
  | c :: cs => by rw [polyAt, Gen.polyP, polyAt_eq x cs]

theorem htL_le (l : Nat) : htL l ≤ 22 := by unfold htL; split <;> decide
def ptOf (c : ChainSeed) : GPt := (⟨c.leaf.val % 12, Nat.mod_lt _ (by decide)⟩, ⟨c.ci.val, lt_of_lt_of_le c.ci.isLt (htL_le c.l.val)⟩)
/-- A chain is given by its group and its place there. -/
theorem grp_pt_inj {c d : ChainSeed} (h1 : c.grp = d.grp) (h2 : ptOf c = ptOf d) : c = d := by
  obtain ⟨l, t, lf, ci⟩ := c; obtain ⟨l', t', lf', ci'⟩ := d
  simp only [ChainSeed.grp, Sigma.mk.injEq] at h1
  obtain ⟨rfl, h1⟩ := h1
  simp only [heq_eq_eq, Prod.mk.injEq, Fin.mk.injEq] at h1
  simp only [ptOf, Prod.mk.injEq, Fin.mk.injEq] at h2
  obtain ⟨rfl, h1⟩ := h1
  obtain rfl : lf = lf' := Fin.ext (by omega)
  obtain rfl : ci = ci' := Fin.ext h2.2
  rfl

/-- Start of a chain, as an element of the field. -/
def feOf (w : Plant) (c : ChainSeed) : Fe := startF (w.co c.grp) (ptOf c)
/-- **The scheme's start is the polynomial of the group** at the point of the chain. -/
theorem start_eq (w : Plant) (c : ChainSeed) : w.vals.st c = feNode (feOf w c) := by
  change startOf (List.ofFn fun j => (w.co c.grp j).val) c.leaf.val c.ci.val = _
  rw [startOf, polyAt_eq]; rfl
theorem start_iff (a b : Plant) (c : ChainSeed) : a.vals.st c = b.vals.st c ↔ feOf a c = feOf b c := by
  rw [start_eq, start_eq]; exact feNode_injective.eq_iff

/-! ### The class -/

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

theorem seen_symm {a b : Plant} (h : Seen sd sw a b) : Seen sd sw b a :=
  ⟨fun g k => (h.gs g k).symm, fun g k => (h.fe g k).symm, fun g k => (h.av g k).symm,
    fun s hs k => (h.merge s hs k).symm, fun g k => (h.sr g k).symm, h.rt.symm, fun f => (h.al f).symm, fun m k => (h.mid m k).symm⟩
theorem seen_trans {a b c : Plant} (h : Seen sd sw a b) (h' : Seen sd sw b c) : Seen sd sw a c :=
  ⟨fun g k => (h'.gs g k).trans (h.gs g k), fun g k => (h'.fe g k).trans (h.fe g k), fun g k => (h'.av g k).trans (h.av g k),
    fun s hs k => (h'.merge s hs k).trans (h.merge s hs k),
    fun g k => (h'.sr g k).trans (h.sr g k), h'.rt.trans h.rt, fun f => (h'.al f).trans (h.al f), fun m k => (h'.mid m k).trans (h.mid m k)⟩
theorem seen_mono {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (hp : ∀ t, Pub sd sw t → Pub sd' sw' t)
    {a b : Plant} (h : Seen sd' sw' a b) : Seen sd sw a b :=
  ⟨fun g k => h.gs g (hm _ k), fun g k => h.fe g (hm _ k), fun g k =>
    h.av g ⟨hm _ k.1, k.2.1, k.2.2.imp_right fun ho u hu => hm _ (ho u hu)⟩,
    fun s hs k => h.merge s hs (hm _ k), fun t k => h.sr t (hp t k), h.rt, h.al, fun m k => h.mid m fun u hu => hm _ (k u hu)⟩

/-- D3. **Signing shows more.** -/
theorem rem_reveal {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (hp : ∀ t, Pub sd sw t → Pub sd' sw' t)
    (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd' sw' a b → f a = f b) :
    expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) (f w)) = expectedValue (rem sd sw w0) fun w => f w w :=
  Gen.unif_tower _ _ (Seen sd' sw') Seen.refl (fun _ _ h => funext fun _ => propext ⟨seen_trans h, seen_trans (seen_symm h)⟩)
    (fun _ _ h h' => seen_trans h (seen_mono hm hp h')) f hf

/-- A uniform plant is uniform on the class of everything. -/
theorem plant_unif (f : Plant → ℝ≥0∞) : expectedValue ($ᵗ Plant) f = expectedValue (S2795.Red.Gen.unif (fun _ : Plant => True) ⟨Classical.arbitrary _, trivial⟩) f := by
  classical
  have := Fintype.ofFinite Plant
  simp only [expectedValue_def, S2795.Red.Gen.prob_unif_eq, probOutput_uniformSample, if_true]
  refine tsum_congr fun w => ?_
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Plant => trivial), Nat.card_eq_fintype_card]
theorem plant_rem (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd sw a b → f a = f b) :
    expectedValue ($ᵗ Plant) (fun w => expectedValue (rem sd sw w) (f w)) = expectedValue ($ᵗ Plant) fun w => f w w := by
  rw [plant_unif, plant_unif]
  exact Gen.unif_tower _ _ (Seen sd sw) Seen.refl (fun _ _ h => funext fun _ => propext ⟨seen_trans h, seen_trans (seen_symm h)⟩) (fun _ _ _ _ => trivial) f hf

/-! ### At most 8 starts of a group are shown -/

open Classical in
/-- Places of the known starts of group `g`. -/
noncomputable def knownPts (sd : List GoodDigest) (sw : Words) (g : Grp) : Finset GPt :=
  Finset.univ.filter fun x => ∃ c : ChainSeed, c.grp = g ∧ ptOf c = x ∧ Disclosed sd sw (.inl (.inr c))

theorem grpLeaves_gt {l : Nat} {lf : Nat} (h : lf < htN l) : lf % 12 < grpLeaves l (lf / 12) := by unfold grpLeaves; omega

/-- **At most `START_MAX` known starts per leaf.** -/
theorem known_le (hk : SkipOk sw) (g : Grp) : (knownPts sd sw g).card ≤ START_MAX * grpLeaves g.1.val g.2.2.val := by
  classical
  have hmap : ∀ x ∈ knownPts sd sw g, x.1.val ∈ Finset.range (grpLeaves g.1.val g.2.2.val) := fun x hx => by
    obtain ⟨c, rfl, rfl, -⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_range.2 (grpLeaves_gt c.leaf.isLt)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine (Finset.sum_le_card_nsmul _ _ START_MAX fun j _ => ?_).trans (by rw [Finset.card_range, smul_eq_mul, Nat.mul_comm])
  rcases Finset.eq_empty_or_nonempty ((knownPts sd sw g).filter fun x => x.1.val = j) with h0 | ⟨x0, h0⟩
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨h0, hj0⟩ := Finset.mem_filter.1 h0
  obtain ⟨c0, hg0, rfl, hd0⟩ := (Finset.mem_filter.1 h0).2
  obtain ⟨ds, e0, -⟩ := (disclosed_iff _).1 hd0
  obtain ⟨ok, hs⟩ := hk _ _ e0
  refine le_trans ?_ hs
  rw [startsOf, ← card_getD_eq, ok.1]
  refine Finset.card_le_card_of_injOn (fun x => x.2.val) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨hx, hj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨c, hg, rfl, hd⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨ds', e, hd⟩ := (disclosed_iff _).1 hd
    have hcc : c.grp = c0.grp := hg.trans hg0.symm
    obtain ⟨l, t, lf, ci⟩ := c; obtain ⟨l', t', lf', ci'⟩ := c0
    simp only [ChainSeed.grp, Sigma.mk.injEq] at hcc
    obtain ⟨rfl, hcc⟩ := hcc
    simp only [heq_eq_eq, Prod.mk.injEq, Fin.mk.injEq] at hcc
    obtain ⟨rfl, hcc⟩ := hcc
    have hjj : lf.val % 12 = lf'.val % 12 := hj.trans hj0.symm
    obtain rfl : lf = lf' := Fin.ext (by omega)
    obtain rfl : ds' = ds := Option.some.inj (e.symm.trans e0)
    dsimp only at hd ok ⊢
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 ci.isLt, ?_⟩)
    have hlen : ci.val < ds'.length := ok.1.symm ▸ ci.isLt
    have h1 : ds'.getD ci.val 0 < htW l.val := by rw [List.getD_eq_getElem _ _ hlen]; exact ok.2.1 _ (List.getElem_mem hlen)
    change ds'.getD ci.val 0 = _
    omega
  · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    exact Prod.ext (Fin.ext (h1.trans h2.symm)) (Fin.ext h)

theorem coefs_le (g : Grp) : grpCoefs g.1.val g.2.2.val ≤ Fintype.card GPt := by
  have h : grpLeaves g.1.val g.2.2.val ≤ 12 := Nat.min_le_left _ _
  have h2 : Fintype.card GPt = 264 := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
  unfold grpCoefs; omega

/-! ### Hidden values -/

/-- **A hidden start can be reset** without changing anything shown, however many starts of its group are known. -/
theorem start_resets (hk : SkipOk sw) {c : ChainSeed} (hc : ¬ Disclosed sd sw (.inl (.inr c))) :
    ∃ put, Gen.Free (Seen sd sw w0) (fun w => feOf w c) put := by
  classical
  have hcK : ptOf c ∉ knownPts sd sw c.grp := fun h => by
    obtain ⟨d, hg, hp, hd⟩ := (Finset.mem_filter.1 h).2
    exact hc (grp_pt_inj hg hp ▸ hd)
  obtain ⟨put, h1, h2, h3, h4⟩ := Gen.start_free (n := grpCoefs c.grp.1.val c.grp.2.2.val) points (knownPts sd sw c.grp) (ptOf c) hcK
    (Nat.lt_succ_of_le (known_le hk c.grp)) (coefs_le _)
  refine ⟨fun w u => { w with co := Function.update w.co c.grp (put (w.co c.grp) u) }, fun w u => ?_, fun w u u' => ?_, fun w => ?_, fun w u h => ?_⟩
  · change startF (Function.update w.co c.grp _ c.grp) (ptOf c) = u
    rw [Function.update_self]; exact h1 _ _
  · change { w with co := Function.update (Function.update w.co c.grp _) c.grp (put (Function.update w.co c.grp _ c.grp) u') } = _
    rw [Function.update_self, h2, Function.update_idem]
  · change { w with co := Function.update w.co c.grp (put (w.co c.grp) (Gen.eval ptNat (w.co c.grp) (ptOf c))) } = w
    rw [h3, Function.update_eq_self]
  · refine ⟨h.gs, fun d hd => ((start_iff _ w d).2 ?_).trans (h.fe d hd), h.av, h.merge, h.sr, h.rt, h.al, h.mid⟩
    change startF (Function.update w.co c.grp _ d.grp) (ptOf d) = startF (w.co d.grp) (ptOf d)
    by_cases e : d.grp = c.grp
    · have hdK : ptOf d ∈ knownPts sd sw c.grp := Finset.mem_filter.2 ⟨Finset.mem_univ _, d, e, rfl, hd⟩
      generalize d.grp = g at e; subst e
      rw [Function.update_self]; exact h4 _ _ _ hdK
    · rw [Function.update_of_ne e]

/-- **Price of guessing a hidden chain start: `1 / P_F`**, even if 8 other starts of its group are known. -/
theorem start_hidden (hk : SkipOk sw) {c : ChainSeed} (hc : ¬ Disclosed sd sw (.inl (.inr c))) (x : Node) :
    Pr[fun w => labelNode w.vals (.inl (.inr c)) = x | rem sd sw w0] ≤ fr 1 P_F := by
  obtain ⟨put, F⟩ := start_resets (w0 := w0) hk hc
  have e : (fun w : Plant => labelNode w.vals (.inl (.inr c)) = x) = fun w => feNode (feOf w c) = x := funext fun w => by rw [← start_eq]; rfl
  rw [e]
  refine F.prob_le _ (A := fun u => feNode u = x) ?_
  by_cases h : ∃ g, feNode g = x
  · obtain ⟨g, rfl⟩ := h
    exact (probEvent_mono fun u _ hu => feNode_injective hu).trans (mass_start g)
  · rw [show Pr[fun u => feNode u = x | ($ᵗ Fe)] = 0 from probEvent_eq_zero_iff.2 fun u _ hu => h ⟨u, hu⟩]; exact bot_le

theorem guard_hidden {g : GuardSeed} (hg : ¬ Disclosed sd sw (.inl (.inl g))) (x : Node) :
    Pr[fun w => labelNode w.vals (.inl (.inl g)) = x | rem sd sw w0] ≤ fr 1 (2 ^ 128) := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.gs g) fun w u => { w with gs := Function.update w.gs g u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨fun d hd => (Function.update_of_ne (fun e : d = g => hg (e ▸ hd)) _ _).trans (h.gs d hd), h.fe, h.av, h.merge, h.sr, h.rt, h.al, h.mid⟩⟩
  exact F.prob_le _ (A := fun u => seedNode u = x) (mass_seed x)

/-- An update outside every shared group leaves all merge observations intact. -/
private theorem seen_plain_update {w : Plant} (h : Seen sd sw w0 w) {s : Site}
    (hp : s.shared = false) (hs : ¬ Disclosed sd sw (.inr s)) (u : BitVec 256) :
    Seen sd sw w0 {w with av := Function.update w.av s u} := by
  classical
  refine ⟨h.gs, h.fe, fun d hd => ?_, fun d hd hu => ?_, h.sr, h.rt, h.al, h.mid⟩
  · exact (Function.update_of_ne (fun e : d = s => hs (e ▸ hd.1)) _ _).trans (h.av d hd)
  · refine Eq.trans ?_ (h.merge d hd hu)
    obtain ⟨j, hj⟩ := d.shared_index hd
    generalize d.group hd = g at hj
    rw [← hj, g.value_site, g.value_site]
    refine congrArg (fun f => smValue f j.val) (funext fun k => ?_)
    apply Function.update_of_ne
    intro e
    have := g.shared_site ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    rw [e, hp] at this
    contradiction

theorem site_hidden_plain (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    {s : Site} (hp : s.shared = false) (hs : ¬ Disclosed sd sw (.inr s))
    {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.av s) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.av s) fun w u => { w with av := Function.update w.av s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => seen_plain_update h hp hs u⟩
  exact F.prob_le _ hA

/-- Two distinct hidden ordinary sites are independent. -/
theorem sites_hidden_plain (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    {s t : Site} (ps : s.shared = false) (pt : t.shared = false) (hne : s ≠ t)
    (hs : ¬ Disclosed sd sw (.inr s)) (ht : ¬ Disclosed sd sw (.inr t))
    {A B : BitVec 256 → Prop} {a b : ℝ≥0∞}
    (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun w => A (w.av s) ∧ B (w.av t) | rem sd sw w0] ≤ a * b := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => (w.av s, w.av t)) fun w u => { w with av := Function.update (Function.update w.av s u.1) t u.2 } := by
    refine ⟨fun w u => ?_, fun w u u' => ?_, fun w => ?_,
      fun w u h => seen_plain_update (seen_plain_update h ps hs u.1) pt ht u.2⟩
    · dsimp only; rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
    · dsimp only; rw [Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, Function.update_idem]
    · dsimp only; rw [Function.update_eq_self, Function.update_eq_self]
  exact F.pair_le _ hA hB

/-- The fold answer of a doubled leaf whose inputs are not all shown. -/
theorem mid_hidden {m : MidN} (hs : ¬ InOpen sd sw m.site) {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.mid m) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.mid m) fun w u => { w with mid := Function.update w.mid m u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨h.gs, h.fe, h.av, h.merge, h.sr, h.rt, h.al, fun d hd => (Function.update_of_ne (fun e : d = m => hs (e ▸ hd)) _ _).trans (h.mid d hd)⟩⟩
  exact F.prob_le _ hA

/-! ### Shared merge posterior

Swap the five physical answers with a tuple compatible with the disclosed
outputs. Keeping the rest of the plant fixed makes this a bijection even
when a disclosed synthesized lane constrains two hidden answers. -/

private theorem prob_slice {Ω R : Type} [Finite Ω] (S : Ω → Prop) (h : ∃ w, S w)
    (D : Finset R) (get : Ω → R) (put : Ω → R → Ω)
    (get_mem : ∀ w, S w → get w ∈ D)
    (put_mem : ∀ w r, S w → r ∈ D → S (put w r))
    (read : ∀ w r, r ∈ D → get (put w r) = r)
    (restore : ∀ w r, put (put w r) (get w) = w)
    (P : R → Prop) [DecidablePred P] :
    Pr[fun w => P (get w) | S2795.Red.Gen.unif S h] = fr (D.filter P).card D.card := by
  let e : {w // S w ∧ P (get w)} × ↥D ≃ {w // S w} × ↥(D.filter P) :=
    { toFun := fun x =>
        (⟨put x.1.1 x.2.1, put_mem _ _ x.1.2.1 x.2.2⟩,
         ⟨get x.1.1, Finset.mem_filter.mpr ⟨get_mem _ x.1.2.1, x.1.2.2⟩⟩)
      invFun := fun y =>
        have hy := Finset.mem_filter.mp y.2.2
        (⟨put y.1.1 y.2.1, put_mem _ _ y.1.2 hy.1, by rw [read _ _ hy.1]; exact hy.2⟩,
         ⟨get y.1.1, get_mem _ y.1.2⟩)
      left_inv := fun x => Prod.ext (Subtype.ext (restore _ _)) (Subtype.ext (read _ _ x.2.2))
      right_inv := fun y => Prod.ext (Subtype.ext (restore _ _))
        (Subtype.ext (read _ _ (Finset.mem_filter.mp y.2.2).1)) }
  have eq := Nat.card_congr e
  have card (d : Finset R) : Nat.card ↥d = d.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_prod, Nat.card_prod, card, card, Nat.mul_comm _ D.card] at eq
  have : Nonempty {w // S w} := ⟨⟨h.choose, h.choose_spec⟩⟩
  have hd := Finset.card_pos.mpr (show D.Nonempty from ⟨_, get_mem _ h.choose_spec⟩)
  rw [S2795.Red.Gen.prob_unif, fr, ENNReal.div_eq_div_iff (by exact_mod_cast hd.ne')
    (ENNReal.natCast_ne_top _) (S2795.Red.Gen.card_ne_zero' _) (ENNReal.natCast_ne_top _),
    ← Nat.cast_mul, ← Nat.cast_mul, eq]

/-- In the order of the two components of the grid, ((3,4,5),(6,7)). -/
def groupRaw (g : MergeGroup) (w : Plant) : SmGrid.Raw :=
  let a := fun j => (w.av (g.site j)).toNat
  ((a 3, a 4, a 5), (a 6, a 7))

private theorem raw_nat (a : BitVec 256) :
    (mergeNodeOf a).toNat = SmGrid.X a.toNat := by
  simp only [mergeNodeOf_toNat, SmGrid.X, SmGrid.M, CHAIN_RADIX, HI_A]

private theorem syn_nat (A : Nat → Nat) (a b : BitVec 256) :
    (smSyn A a b).toNat = SmGrid.syn A a.toNat b.toNat := by
  simp only [smSyn_toNat, SmGrid.syn, SmGrid.X, SmGrid.Q, mergeQuot, SmGrid.M, CHAIN_RADIX, HI_A]

/-- Unpack the grid on a symbolic tuple before substituting the circuit answers. -/
private theorem grid_coords (r : SmGrid.Raw) :
    SmGrid.Y0 r.1.1 r.1.2.1 = (SmGrid.output r 0).val ∧
    SmGrid.Y1 r.1.1 r.1.2.2 = (SmGrid.output r 1).val ∧
    SmGrid.Y2 r.2.1 r.2.2 = (SmGrid.output r 2).val ∧
    SmGrid.X r.1.1 = (SmGrid.output r 3).val ∧
    SmGrid.X r.1.2.1 = (SmGrid.output r 4).val ∧
    SmGrid.X r.1.2.2 = (SmGrid.output r 5).val ∧
    SmGrid.X r.2.1 = (SmGrid.output r 6).val ∧
    SmGrid.X r.2.2 = (SmGrid.output r 7).val :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem lane_nat (f : Nat → BitVec 256) (r : SmGrid.Raw)
    (h3 : r.1.1 = (f 3).toNat) (h4 : r.1.2.1 = (f 4).toNat)
    (h5 : r.1.2.2 = (f 5).toNat) (h6 : r.2.1 = (f 6).toNat)
    (h7 : r.2.2 = (f 7).toNat) (i : Fin 8) :
    (smValue f i.val).toNat = (SmGrid.output r i).val := by
  have ha : smA0 = SmGrid.A0 := by
    funext q
    simp only [smA0, SmGrid.A0, SM_B, SM_S0, SmGrid.B, SmGrid.s0]
  have hb : smA1 = SmGrid.A1 := by
    funext q
    simp only [smA1, SmGrid.A1, SM_B, SM_S1, SmGrid.B, SmGrid.s1]
  have y0 (a b : BitVec 256) : (smSyn smA0 a b).toNat = SmGrid.syn SmGrid.A0 a.toNat b.toNat := by
    rw [ha, syn_nat]
  have y1 (a b : BitVec 256) : (smSyn smA1 a b).toNat = SmGrid.syn SmGrid.A1 a.toNat b.toNat := by
    rw [hb, syn_nat]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := grid_coords r
  have lanes : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide
  rcases lanes i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← e0, h3, h4, SmGrid.Y0, show (0 : Fin 8).val = 0 by rfl, smValue, if_pos (by decide),
        show smA 0 = smA0 by rfl, show smFst 0 = 3 by rfl, show smSnd 0 = 4 by rfl, y0]
  · rw [← e1, h3, h5, SmGrid.Y1, show (1 : Fin 8).val = 1 by rfl, smValue, if_pos (by decide),
        show smA 1 = smA1 by rfl, show smFst 1 = 3 by rfl, show smSnd 1 = 5 by rfl, y1]
  · rw [← e2, h6, h7, SmGrid.Y2, show (2 : Fin 8).val = 2 by rfl, smValue, if_pos (by decide),
        show smA 2 = smA0 by rfl, show smFst 2 = 6 by rfl, show smSnd 2 = 7 by rfl, y0]
  · rw [← e3, h3, show (3 : Fin 8).val = 3 by rfl, smValue, if_neg (by decide), raw_nat]
  · rw [← e4, h4, show (4 : Fin 8).val = 4 by rfl, smValue, if_neg (by decide), raw_nat]
  · rw [← e5, h5, show (5 : Fin 8).val = 5 by rfl, smValue, if_neg (by decide), raw_nat]
  · rw [← e6, h6, show (6 : Fin 8).val = 6 by rfl, smValue, if_neg (by decide), raw_nat]
  · rw [← e7, h7, show (7 : Fin 8).val = 7 by rfl, smValue, if_neg (by decide), raw_nat]

theorem group_value (g : MergeGroup) (w : Plant) (i : Fin 8) :
    labelNode w.vals (.inr (g.site i)) =
      BitVec.ofNat 129 (SmGrid.output (groupRaw g w) i).val := by
  rw [g.value_site]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    ((SmGrid.output (groupRaw g w) i).isLt.trans (by decide : SmGrid.M < 2 ^ 129))]
  exact lane_nat (fun k => w.vals.av (g.site ⟨k % 8, Nat.mod_lt _ (by decide)⟩))
    (groupRaw g w) rfl rfl rfl rfl rfl i

theorem grid_node_inj : Function.Injective (fun x : SmGrid.Node => BitVec.ofNat 129 x.val) := by
  have h (x : SmGrid.Node) : (BitVec.ofNat 129 x.val).toNat = x.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (x.isLt.trans (by decide : SmGrid.M < 2 ^ 129))]
  intro x y he
  exact Fin.ext ((h x).symm.trans ((congrArg BitVec.toNat he).trans (h y)))

open Classical in
noncomputable def groupShown (sd : List GoodDigest) (sw : Words) (g : MergeGroup) : Finset (Fin 8) :=
  Finset.univ.filter fun j => Disclosed sd sw (.inr (g.site j))

theorem mem_groupShown (g : MergeGroup) (j : Fin 8) :
    j ∈ groupShown sd sw g ↔ Disclosed sd sw (.inr (g.site j)) := by
  simp [groupShown]

noncomputable def groupGiven (sd : List GoodDigest) (sw : Words) (w0 : Plant) (g : MergeGroup) :=
  SmGrid.given (groupShown sd sw g) (SmGrid.output (groupRaw g w0))

attribute [local irreducible] SmGrid.given SmGrid.answers

theorem mem_groupGiven (g : MergeGroup) (r : SmGrid.Raw) :
    r ∈ groupGiven sd sw w0 g ↔ r ∈ SmGrid.answers ∧
      ∀ j ∈ groupShown sd sw g, SmGrid.output r j = SmGrid.output (groupRaw g w0) j :=
  SmGrid.mem_given (groupShown sd sw g) (SmGrid.output (groupRaw g w0)) r

private theorem raw_mem (g : MergeGroup) (w : Plant) (h : Seen sd sw w0 w) :
    groupRaw g w ∈ groupGiven sd sw w0 g := by
  refine (mem_groupGiven g (groupRaw g w)).mpr ⟨?_, fun j hj => grid_node_inj ?_⟩
  · simp only [SmGrid.answers, SmGrid.triples, SmGrid.pairs, Finset.mem_product,
      Finset.mem_range, groupRaw]
    exact ⟨⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _⟩, BitVec.isLt _, BitVec.isLt _⟩
  · have he := h.label ((mem_groupShown g j).mp hj)
    rw [group_value, group_value] at he
    exact he

private def rawAt (r : SmGrid.Raw) : Nat → Nat
  | 3 => r.1.1
  | 4 => r.1.2.1
  | 5 => r.1.2.2
  | 6 => r.2.1
  | _ => r.2.2

private def physical (g : MergeGroup) (s : Site) : Prop :=
  ∃ j : Fin 8, 3 ≤ j.val ∧ g.site j = s

open Classical in
private noncomputable def putGroup (g : MergeGroup) (w : Plant) (r : SmGrid.Raw) : Plant :=
  { w with av := fun s => if physical g s then BitVec.ofNat 256 (rawAt r s.lane) else w.av s }

private theorem read_group (g : MergeGroup) (w : Plant) (r : SmGrid.Raw)
    (hr : r ∈ groupGiven sd sw w0 g) : groupRaw g (putGroup g w r) = r := by
  have h : r ∈ SmGrid.answers := ((mem_groupGiven (sd := sd) (sw := sw) (w0 := w0) g r).mp hr).1
  simp only [SmGrid.answers, SmGrid.triples, SmGrid.pairs, Finset.mem_product, Finset.mem_range] at h
  have e (j : Fin 8) (hj : 3 ≤ j.val) (hb : rawAt r j.val < SmGrid.T) :
      ((putGroup g w r).av (g.site j)).toNat = rawAt r j.val := by
    simp only [putGroup, if_pos (show physical g (g.site j) from ⟨j, hj, rfl⟩), g.lane_site,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rawAt r j.val < 2 ^ 256 from hb)]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  exacts [e 3 (by decide) h.1.1, e 4 (by decide) h.1.2.1, e 5 (by decide) h.1.2.2,
    e 6 (by decide) h.2.1, e 7 (by decide) h.2.2]

private theorem restore_group (g : MergeGroup) (w : Plant) (r : SmGrid.Raw) :
    putGroup g (putGroup g w r) (groupRaw g w) = w := by
  have e : (putGroup g (putGroup g w r) (groupRaw g w)).av = w.av := by
    funext s
    by_cases hs : physical g s
    · obtain ⟨j, hj, rfl⟩ := hs
      simp only [putGroup, if_pos (show physical g (g.site j) from ⟨j, hj, rfl⟩), g.lane_site]
      have h : rawAt (groupRaw g w) j.val = (w.av (g.site j)).toNat := by
        fin_cases j <;> first | rfl | exact absurd hj (by decide)
      rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp [putGroup, hs]
  exact congrArg (fun av => {w with av := av}) e

private theorem put_seen (g : MergeGroup) (closed : ∀ j, ¬ RawVisible sd sw (g.site j))
    (w : Plant) (r : SmGrid.Raw) (h : Seen sd sw w0 w) (hr : r ∈ groupGiven sd sw w0 g) :
    Seen sd sw w0 (putGroup g w r) := by
  refine ⟨h.gs, h.fe, fun s hs => ?_, fun s hs hu => ?_, h.sr, h.rt, h.al, h.mid⟩
  · have hn : ¬ physical g s := by
      rintro ⟨j, _, rfl⟩
      exact closed j hs
    simpa only [putGroup, if_neg hn] using h.av s hs
  · obtain ⟨j, hj⟩ := s.shared_index hs
    generalize s.group hs = g' at hj
    subst s
    rw [group_value, group_value]
    by_cases e : g' = g
    · subst g'
      rw [read_group g w r hr, ((mem_groupGiven g r).mp hr).2 j ((mem_groupShown g j).mpr hu)]
    · have off (k : Fin 8) : ¬ physical g (g'.site k) := by
        rintro ⟨l, _, he⟩
        have eq : ∀ (s t : Site) (hs : s.shared = true) (ht : t.shared = true),
            s = t → s.group hs = t.group ht := by rintro s _ _ _ rfl; rfl
        exact e ((g'.group_site k (g'.shared_site k)).symm.trans
          ((eq _ _ (g'.shared_site k) (g.shared_site l) he.symm).trans (g.group_site l _)))
      have same : groupRaw g' (putGroup g w r) = groupRaw g' w := by
        simp only [groupRaw, putGroup, if_neg (off _)]
      rw [same, ← group_value, ← group_value]
      exact h.label hu

/-- The joint law of all five raw answers. Any event on the eight labels
can also be read on this same tuple by `group_value`. -/
theorem group_law (sd : List GoodDigest) (sw : Words) (w0 : Plant) (g : MergeGroup)
    (closed : ∀ j, ¬ RawVisible sd sw (g.site j)) (P : SmGrid.Raw → Prop) [DecidablePred P] :
    Pr[fun w => P (groupRaw g w) | rem sd sw w0] =
      fr ((groupGiven sd sw w0 g).filter P).card (groupGiven sd sw w0 g).card :=
  prob_slice (Seen sd sw w0) ⟨w0, Seen.refl w0⟩ (groupGiven sd sw w0 g) (groupRaw g) (putGroup g) (raw_mem g) (put_seen g closed)
    (read_group g) (restore_group g) P

end ShrincsGolfCandidate.S2769.Red.PkE
