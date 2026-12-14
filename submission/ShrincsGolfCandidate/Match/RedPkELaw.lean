import ShrincsGolfCandidate.Match.RedPkERep
import ShrincsGolfCandidate.Match.SmHistory
import ShrincsGolfCandidate.Match.J3Outputs
import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.SmGrid
import ShrincsGolfCandidate.Match.NumPrime
import ShrincsGolfCandidate.S2795.RedBillMass

/-!
# Hidden secrets given everything shown (`PkELaw.lean`)

Refresh the hidden polynomial starts and ordinary answers outside the
search inputs. Neither the physical memo nor the selected pairs change.
For shared octets refresh the five raw answers jointly given the visible outputs.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.S2795.Red (Gen.Points Gen.Free Gen.eval Gen.start_free Gen.unif_tower Gen.polyP mass_start card_getD_eq)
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

/-- Static answers that feed a physical search directly. All other
ordinary sites can be refreshed without changing a single search read. -/
def Feeds : Site → Prop
  | .htLeaf .. => True
  | .htF l _ _ _ n => n.val = htW l.val - 2
  | .bgsEdge _ r _ d _ n => r.val = 0 ∧ d.val = 2 ∧ n.val = cap r.val d.val - 1
  | _ => False

structure SameSearch (a b : Plant) : Prop where
  streams : b.sr = a.sr
  raw : ∀ s, Feeds s → b.av s = a.av s

namespace SameSearch
variable {a b : Plant} (h : SameSearch a b)
include h

theorem ends (l t lf c) :
    labelNode b.vals (endLabel l t lf c) = labelNode a.vals (endLabel l t lf c) := by
  have key : ∀ st (hs : st ≤ htW l.val - 1) k (e : st = k + 1),
      chainLabel l t lf c st hs = .inr (.htF l t lf c ⟨k, by omega⟩) := by
    rintro _ _ k rfl; rfl
  rw [endLabel, key _ _ (htW l.val - 2) (by have := foldShape l; omega)]
  exact congrArg chainNodeOf (h.raw (.htF l t lf c ⟨htW l.val - 2, by have := foldShape l; omega⟩) rfl)

theorem parents_eq (l t lf n) :
    (parents (.htLeaf l t lf n)).map (labelNode b.vals) =
      (parents (.htLeaf l t lf n)).map (labelNode a.vals) := by
  refine List.map_congr_left ?_
  intro u hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  exact h.ends _ _ _ _

theorem fixed : fixedLeaf b.vals = fixedLeaf a.vals := by
  funext q
  unfold fixedLeaf
  cases frame q with
  | none => rfl
  | some e =>
    obtain ⟨s,xs⟩ := e
    cases s <;> try rfl
    case htLeaf l t lf n =>
      have he : b.vals.av (.htLeaf l t lf n) = a.vals.av (.htLeaf l t lf n) := h.raw _ trivial
      simp only [h.parents_eq, he]

theorem quarter (p i hi) :
    let u := STree.quarter p i hi
    (labelNode b.vals u.1, labelNode b.vals u.2) = (labelNode a.vals u.1, labelNode a.vals u.2) := by
  have each (o : OwnerN p.val 0) (j : Fin (2 ^ (2 + 1))) :
      labelNode b.vals (edgeEnd p 0 o ⟨2, by decide⟩ j) =
        labelNode a.vals (edgeEnd p 0 o ⟨2, by decide⟩ j) := by
    unfold edgeEnd
    simp only [labelNode,siteValue,Site.sources,Site.virtual,Site.shared,Bool.false_and,
      Bool.false_eq_true,dite_false,siteRed]
    exact congrArg chainNodeOf (h.raw _ ⟨rfl,rfl,rfl⟩)
  exact Prod.ext (each _ _) (each _ _)

theorem ctx (t : STree) : ctxOf b.vals t = ctxOf a.vals t := by
  cases t with
  | ht l tree => simp only [ctxOf, leafVals, h.parents_eq]
  | fts p =>
    have he : ownerTops b.vals p = ownerTops a.vals p :=
      List.map_congr_left fun i _ => h.quarter _ _ _
    simp only [ctxOf, he]

theorem inputs (t k i) (u : Label × Label) (he : STree.inputs t k i = some u) :
    (labelNode b.vals u.1, labelNode b.vals u.2) = (labelNode a.vals u.1, labelNode a.vals u.2) := by
  cases t with
  | ht => cases he
  | fts p =>
    rw [STree.inputs] at he
    split at he
    · cases he; exact h.quarter _ _ _
    · cases he

omit h in
theorem map_low (n : Nat) (f g : Label → Node) (xs : Option (Label × Label))
    (e : ∀ u, xs = some u → (f u.1,f u.2) = (g u.1,g u.2)) :
    xs.map (fun u => (n, f u.1, f u.2)) = xs.map (fun u => (n, g u.1, g u.2)) := by
  cases xs with
  | none => rfl
  | some u => exact congrArg (fun z => some (n,z)) (e u rfl)

omit h in
theorem made_congr (v v' : CircuitVals) (t : STree) (k i : Nat)
    (e : ∀ u, t.inputs k i = some u →
      (labelNode v u.1,labelNode v u.2) = (labelNode v' u.1,labelNode v' u.2)) :
    madeOf v t k i = madeOf v' t k i := by
  funext x
  cases x with
  | up => rfl
  | low _ n => exact map_low n (labelNode v) (labelNode v') (t.inputs k i) e

theorem made (t k i) : madeOf b.vals t k i = madeOf a.vals t k i :=
  made_congr _ _ _ _ _ (h.inputs t k i)

theorem prog (t) : treeProg b.vals t = treeProg a.vals t := by
  unfold treeProg
  cases t.up <;> simp only [realU,h.ctx]

theorem run (t) : treeRun b.vals (b.sr t) t = treeRun a.vals (a.sr t) t := by
  rw [treeRun,treeRun,h.fixed,h.streams,h.prog]

theorem calls (t) : callsOf b.vals (b.sr t) t = callsOf a.vals (a.sr t) t := by
  rw [callsOf,callsOf,h.run]

theorem pair (t) : pairA b.vals (b.sr t) t = pairA a.vals (a.sr t) t := by
  rw [pairA,pairA,h.run]

theorem top (t) : topPair b.vals (b.sr t) t = topPair a.vals (a.sr t) t := by
  simp only [topPair,pairOf,srchRun,h.fixed,h.streams,h.ctx]

theorem root : rootPair b.vals b.sr = rootPair a.vals a.sr :=
  congrArg (fun x => x.getD (0,0)) (h.top topTree)

theorem selected (t k i) : b.selected t k i = a.selected t k i := by
  simp only [Plant.selected,chosenA,h.pair]

theorem input (t k i) : b.input t k i = a.input t k i := by
  rw [Plant.input,Plant.input,h.selected,h.made]

theorem guard (p o d i st) : b.guardAt p o d i st = a.guardAt p o d i st := by
  have e (t) : b.searchHash t = a.searchHash t := by
    rw [Plant.searchHash,Plant.searchHash,h.calls,h.fixed,h.streams]
  simp only [Plant.guardAt,Plant.start,h.input,e]

theorem readAt (t q) : b.readAt t q = a.readAt t q := by
  unfold Plant.readAt
  rw [h.calls,h.streams]

theorem early (ds ws c) : EarlyNode ds ws c b = EarlyNode ds ws c a := by
  have e : b.input = a.input := funext fun t => funext fun k => funext fun i => h.input t k i
  unfold EarlyNode
  rw [h.calls, e]

theorem records (ds ws) : publicReads ds ws b = publicReads ds ws a := by
  classical
  funext r
  cases r with
  | inl c =>
    simp only [publicReads]
    exact if_congr (and_congr Iff.rfl (not_congr (Iff.of_eq (h.early ds ws c)))) (h.readAt _ _) rfl
  | inr r =>
    have e : r.hidden ds b = r.hidden ds a := by rw [GuardRead.hidden, GuardRead.hidden, h.guard]
    simp only [publicReads]
    exact if_congr (Iff.of_eq e) rfl (h.readAt _ _)

theorem seen (hr : b.rt = a.rt)
    (hg : ∀ g, Disclosed sd sw (.inl (.inl g)) → b.gs g = a.gs g)
    (hf : ∀ c, Disclosed sd sw (.inl (.inr c)) → b.vals.st c = a.vals.st c)
    (hv : ∀ s, RawVisible sd sw s → b.av s = a.av s)
    (hm : ∀ s, s.shared = true → Disclosed sd sw (.inr s) →
      labelNode b.vals (.inr s) = labelNode a.vals (.inr s)) :
    Seen sd sw a b :=
  ⟨hg,hf,hv,hm,fun _ _ _ => congrFun h.streams _,fun _ _ _ _ _ => h.raw _ trivial,
    fun _ _ => ⟨fun _ _ _ => congrArg _ (h.selected _ _ _),
      fun _ => congrArg _ (h.input _ _ _),fun _ _ _ _ _ _ _ _ _ => h.guard _ _ _ _ _⟩,
    hr,h.root,fun _ => congrArg _ (h.pair _),fun _ _ _ => h.pair _,
    fun _ _ _ _ => h.readAt _ _,fun _ _ _ _ => h.records _ _⟩

end SameSearch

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
  exact Gen.unif_tower _ _ (Seen sd sw) Seen.refl (fun _ _ h => funext fun _ => propext ⟨Seen.trans h, Seen.trans h.symm⟩) (fun _ _ _ _ => trivial) f hf

/-! ### Bound the number of revealed starts per leaf group -/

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
  · refine h.trans (SameSearch.seen ⟨rfl,fun _ _ => rfl⟩ rfl (fun _ _ => rfl)
      (fun d hd => (start_iff _ w d).2 ?_) (fun _ _ => rfl) (fun _ _ _ => rfl))
    change startF (Function.update w.co c.grp _ d.grp) (ptOf d) = startF (w.co d.grp) (ptOf d)
    by_cases e : d.grp = c.grp
    · have hdK : ptOf d ∈ knownPts sd sw c.grp := Finset.mem_filter.2 ⟨Finset.mem_univ _, d, e, rfl, hd⟩
      generalize d.grp = g at e; subst e
      rw [Function.update_self]; exact h4 _ _ _ hdK
    · rw [Function.update_of_ne e]

/-- **Price of guessing a hidden chain start: `1 / P_F`** given the skip rule. -/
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

/-- An update outside every shared group leaves all merge observations intact. -/
private theorem seen_plain_update {w : Plant} (h : Seen sd sw w0 w) {s : Site}
    (hp : s.shared = false) (hn : ¬ Feeds s) (hs : ¬ Disclosed sd sw (.inr s)) (u : BitVec 256) :
    Seen sd sw w0 {w with av := Function.update w.av s u} := by
  classical
  refine h.trans (SameSearch.seen ⟨rfl, fun d hd =>
    Function.update_of_ne (fun e : d = s => hn (e ▸ hd)) _ _⟩ rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun d hd => ?_) (fun d hd hu => ?_))
  · exact Function.update_of_ne (fun e : d = s => hs (e ▸ hd.1)) _ _
  · obtain ⟨j, hj⟩ := d.shared_index hd
    generalize d.group hd = g at hj
    rw [← hj, g.value_site, g.value_site]
    refine congrArg (fun f => smValue f j.val) (funext fun k => ?_)
    apply Function.update_of_ne
    intro e
    have := g.shared_site ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    rw [e, hp] at this
    contradiction

theorem site_hidden_plain (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    {s : Site} (hp : s.shared = false) (hn : ¬ Feeds s) (hs : ¬ Disclosed sd sw (.inr s))
    {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.av s) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.av s) fun w u => { w with av := Function.update w.av s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => seen_plain_update h hp hn hs u⟩
  exact F.prob_le _ hA

/-- Two distinct hidden ordinary sites are independent. -/
theorem sites_hidden_plain (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    {s t : Site} (ps : s.shared = false) (pt : t.shared = false) (hne : s ≠ t)
    (ns : ¬ Feeds s) (nt : ¬ Feeds t) (hs : ¬ Disclosed sd sw (.inr s)) (ht : ¬ Disclosed sd sw (.inr t))
    {A B : BitVec 256 → Prop} {a b : ℝ≥0∞}
    (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun w => A (w.av s) ∧ B (w.av t) | rem sd sw w0] ≤ a * b := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => (w.av s, w.av t)) fun w u => { w with av := Function.update (Function.update w.av s u.1) t u.2 } := by
    refine ⟨fun w u => ?_, fun w u u' => ?_, fun w => ?_,
      fun w u h => seen_plain_update (seen_plain_update h ps ns hs u.1) pt nt ht u.2⟩
    · dsimp only; rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
    · dsimp only; rw [Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, Function.update_idem]
    · dsimp only; rw [Function.update_eq_self, Function.update_eq_self]
  exact F.pair_le _ hA hB

open ShrincsGolfCandidate.J8 (MergeKeyR1 hiddenParents)

theorem no_feed (k : MergeKeyR1) (i : Fin 2) : ¬ Feeds (k.site i) :=
  fun h => Nat.succ_ne_zero _ h.1

theorem guess_one (k : MergeKeyR1) (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (i : Fin 2) (hi : i ∈ hiddenParents (k.disc sd)) :
    Pr[fun w => k.truth w i = k.input i | rem sd sw w0] ≤ nC :=
  site_hidden_plain sd sw w0 rfl (no_feed k i) ((k.hidden_iff sd sw i).mp hi)
    (A := fun x => chainNodeOf x = k.input i) (J3.Mass.mass_chain _)

theorem guess_two (k : MergeKeyR1) (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (hi : ∀ i, i ∈ hiddenParents (k.disc sd)) :
    Pr[fun w => k.truth w 0 = k.input 0 ∧ k.truth w 1 = k.input 1 | rem sd sw w0] ≤ nC * nC :=
  sites_hidden_plain sd sw w0 rfl rfl k.site_ne (no_feed k 0) (no_feed k 1)
    ((k.hidden_iff sd sw 0).mp (hi 0)) ((k.hidden_iff sd sw 1).mp (hi 1))
    (A := fun x => chainNodeOf x = k.input 0) (B := fun x => chainNodeOf x = k.input 1)
    (J3.Mass.mass_chain _) (J3.Mass.mass_chain _)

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
  refine h.trans (SameSearch.seen ⟨rfl, ?_⟩ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s hs => ?_) (fun s hs hu => ?_))
  · intro s hs
    have hn : ¬ physical g s := by
      rintro ⟨j, _, rfl⟩
      exact hs
    simp only [putGroup, if_neg hn]
  · have hn : ¬ physical g s := by
      rintro ⟨j, _, rfl⟩
      exact closed j hs
    simp only [putGroup, if_neg hn]
  · obtain ⟨j, hj⟩ := s.shared_index hs
    generalize s.group hs = g' at hj
    subst s
    refine Eq.trans ?_ (h.label hu).symm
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
