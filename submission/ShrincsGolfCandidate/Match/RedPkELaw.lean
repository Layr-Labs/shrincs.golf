import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.NumPrime
import ShrincsGolfCandidate.S2795.RedBillMass

/-!
# Hidden secrets given everything shown (`PkELaw.lean`)

Package E, D3 of `BillLaw.lean`, and the laws of hidden starts, guard starts and site answers (`S2795/RedField.lean`, `RedBillLaw.lean`). Every group has
9 coefficients, and at most 8 of its starts are ever shown, so a hidden start is uniform below `P_F`.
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

/-- A chain of a leaf group: leaf modulo 4, chain. -/
abbrev GPt : Type := Fin 4 × Fin L_MAX
def feNode (a : Fe) : Node := BitVec.ofNat 129 a.val
theorem p_lt : P_F < 2 ^ 129 := by decide +kernel
theorem feNode_toNat (a : Fe) : (feNode a).toNat = a.val := by rw [feNode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a.isLt.trans p_lt)]
theorem feNode_injective : Function.Injective feNode := fun a b h => Fin.ext (by rw [← feNode_toNat a, h, feNode_toNat])
def ptNat (x : GPt) : Nat := L_MAX * x.1.val + x.2.val + 1
theorem points : Gen.Points P_F ptNat where
  lt x := by
    have h1 := x.1.isLt; have h2 := x.2.isLt
    have h3 : 89 < P_F := by decide +kernel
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
def ptOf (c : ChainSeed) : GPt := (⟨c.leaf.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨c.ci.val, lt_of_lt_of_le c.ci.isLt (htL_le c.l.val)⟩)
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
  ⟨fun g k => (h.gs g k).symm, fun g k => (h.fe g k).symm, fun g k => (h.av g k).symm, fun g k => (h.sr g k).symm, h.rt.symm, fun f => (h.al f).symm, fun m k => (h.mid m k).symm⟩
theorem seen_trans {a b c : Plant} (h : Seen sd sw a b) (h' : Seen sd sw b c) : Seen sd sw a c :=
  ⟨fun g k => (h'.gs g k).trans (h.gs g k), fun g k => (h'.fe g k).trans (h.fe g k), fun g k => (h'.av g k).trans (h.av g k),
    fun g k => (h'.sr g k).trans (h.sr g k), h'.rt.trans h.rt, fun f => (h'.al f).trans (h.al f), fun m k => (h'.mid m k).trans (h.mid m k)⟩
theorem seen_mono {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (hp : ∀ t, Pub sd sw t → Pub sd' sw' t)
    {a b : Plant} (h : Seen sd' sw' a b) : Seen sd sw a b :=
  ⟨fun g k => h.gs g (hm _ k), fun g k => h.fe g (hm _ k), fun g k => h.av g (hm _ k), fun t k => h.sr t (hp t k), h.rt, h.al, fun m k => h.mid m fun u hu => hm _ (k u hu)⟩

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

theorem grpLeaves_gt {l : Nat} {lf : Nat} (h : lf < htN l) : lf % 4 < grpLeaves l (lf / 4) := by unfold grpLeaves; omega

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
    have hjj : lf.val % 4 = lf'.val % 4 := hj.trans hj0.symm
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
  have h : grpLeaves g.1.val g.2.2.val ≤ 4 := Nat.min_le_left _ _
  have h2 : Fintype.card GPt = 88 := by decide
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
  · refine ⟨h.gs, fun d hd => ((start_iff _ w d).2 ?_).trans (h.fe d hd), h.av, h.sr, h.rt, h.al, h.mid⟩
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
      fun w u h => ⟨fun d hd => (Function.update_of_ne (fun e : d = g => hg (e ▸ hd)) _ _).trans (h.gs d hd), h.fe, h.av, h.sr, h.rt, h.al, h.mid⟩⟩
  exact F.prob_le _ (A := fun u => seedNode u = x) (mass_seed x)

theorem site_hidden {s : Site} (hs : ¬ Disclosed sd sw (.inr s)) {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.av s) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.av s) fun w u => { w with av := Function.update w.av s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨h.gs, h.fe, fun d hd => (Function.update_of_ne (fun e : d = s => hs (e ▸ hd)) _ _).trans (h.av d hd), h.sr, h.rt, h.al, h.mid⟩⟩
  exact F.prob_le _ hA

/-- Two hidden sites are independent. -/
theorem sites_hidden {s t : Site} (hne : s ≠ t) (hs : ¬ Disclosed sd sw (.inr s)) (ht : ¬ Disclosed sd sw (.inr t)) {A B : BitVec 256 → Prop}
    {a b : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun w => A (w.av s) ∧ B (w.av t) | rem sd sw w0] ≤ a * b := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => (w.av s, w.av t)) fun w u => { w with av := Function.update (Function.update w.av s u.1) t u.2 } := by
    refine ⟨fun w u => ?_, fun w u u' => ?_, fun w => ?_, fun w u h => ⟨h.gs, h.fe, fun d hd => ?_, h.sr, h.rt, h.al, h.mid⟩⟩
    · dsimp only; rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
    · dsimp only; rw [Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, Function.update_idem]
    · dsimp only; rw [Function.update_eq_self, Function.update_eq_self]
    · dsimp only
      rw [Function.update_of_ne (fun e : d = t => ht (e ▸ hd)), Function.update_of_ne (fun e : d = s => hs (e ▸ hd))]; exact h.av d hd
  exact F.pair_le _ hA hB


/-- The fold answer of a doubled leaf whose inputs are not all shown. -/
theorem mid_hidden {m : MidN} (hs : ¬ InOpen sd sw m.site) {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.mid m) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.mid m) fun w u => { w with mid := Function.update w.mid m u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨h.gs, h.fe, h.av, h.sr, h.rt, h.al, fun d hd => (Function.update_of_ne (fun e : d = m => hs (e ▸ hd)) _ _).trans (h.mid d hd)⟩⟩
  exact F.prob_le _ hA

end ShrincsGolfCandidate.S2769.Red.PkE
