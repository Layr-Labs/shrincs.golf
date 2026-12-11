import ShrincsGolfCandidate.S2795.RedBillMass
import ShrincsGolfCandidate.S2795.RedBias
import ShrincsGolfCandidate.S2795.RedDiscUse

/-!
# Hidden secrets given everything the forger has seen (`RedBillLaw.lean`)

`Plant` holds all secrets of the planted game: the key, guard chain starts, the coefficients of all leaf groups, and the answers of all sites.
`Seen sd sw w0` is the class of plants that agree with `w0` on everything disclosed, and `rem` is the uniform law on it.

`known_le`: every signed word shows at most 2 starts, so of a group with `2 n + 1` coefficients at most `2 n` starts are ever known.
Hence every hidden start is uniform below `P_F`, however many of its group are known (`start_hidden`).
Hidden guard starts, site answers and first answers of doubled nodes are uniform, and two hidden sites are independent.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

/-! ### The class -/

structure Plant where
  key : SecretKey
  gs : GuardSeed → BitVec 128
  co : CoefTab
  av : Site → BitVec 256
  mv : Site → BitVec 256

theorem finite_plant : Finite Plant := by
  have := finite_bitVec256; have := finite_site; have := finite_guardSeed
  have : Finite (BitVec 128) := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h
  have : Finite SecretKey := finite_bitVec256
  exact Finite.of_injective (fun w : Plant => (w.key, w.gs, w.co, w.av, w.mv)) fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
noncomputable instance : Finite Plant := finite_plant

/-- Start of a chain. -/
def Plant.fe (w : Plant) (c : ChainSeed) : Fe := startF (w.co c.grp) c.pt
def Plant.vals (w : Plant) : CircuitVals := ⟨w.gs, fun c => feNode (w.fe c), w.av, fun x => w.mv x.1⟩

/-- All inputs of `s` are disclosed: the forger may ask for its calls. -/
def MidDisclosed (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := ∀ u ∈ parents s, Disclosed sd sw u

/-- `w` agrees with `w0` on everything disclosed. -/
structure Seen (sd : List GoodDigest) (sw : Words) (w0 w : Plant) : Prop where
  gs : ∀ g, Disclosed sd sw (.inl (.inl g)) → w.gs g = w0.gs g
  fe : ∀ c, Disclosed sd sw (.inl (.inr c)) → w.fe c = w0.fe c
  av : ∀ s, Disclosed sd sw (.inr s) → w.av s = w0.av s
  mv : ∀ s, MidDisclosed sd sw s → w.mv s = w0.mv s

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

theorem Seen.refl (w : Plant) : Seen sd sw w w := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Seen.symm {a b : Plant} (h : Seen sd sw a b) : Seen sd sw b a :=
  ⟨fun g k => (h.gs g k).symm, fun g k => (h.fe g k).symm, fun g k => (h.av g k).symm, fun g k => (h.mv g k).symm⟩
theorem Seen.trans {a b c : Plant} (h : Seen sd sw a b) (h' : Seen sd sw b c) : Seen sd sw a c :=
  ⟨fun g k => (h'.gs g k).trans (h.gs g k), fun g k => (h'.fe g k).trans (h.fe g k), fun g k => (h'.av g k).trans (h.av g k),
    fun g k => (h'.mv g k).trans (h.mv g k)⟩
theorem Seen.mono {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) {a b : Plant} (h : Seen sd' sw' a b) :
    Seen sd sw a b := ⟨fun g k => h.gs g (hm _ k), fun g k => h.fe g (hm _ k), fun g k => h.av g (hm _ k), fun g k => h.mv g fun u hu => hm u (k u hu)⟩

/-- **Secrets given the seen values.** -/
noncomputable def rem (sd : List GoodDigest) (sw : Words) (w0 : Plant) : ProbComp Plant := Gen.unif (Seen sd sw w0) ⟨w0, Seen.refl w0⟩

/-- **Signing shows more**: draw the secrets, show what the signature shows, draw the rest again. Every mean stays the same.
`f` may depend on what is shown, not on the rest. -/
theorem rem_reveal {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (f : Plant → Plant → ℝ≥0∞)
    (hf : ∀ a b, Seen sd' sw' a b → f a = f b) :
    expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) (f w)) = expectedValue (rem sd sw w0) fun w => f w w :=
  Gen.unif_tower _ _ (Seen sd' sw') Seen.refl (fun a b h => funext fun c => propext ⟨h.trans, h.symm.trans⟩)
    (fun a b h h' => h.trans (h'.mono hm)) f hf

/-! ### At most `2 n` starts of a group are known -/

/-- Signed words are words and obey the skip rule. -/
def SkipOk (sw : Words) : Prop := ∀ w ds, sw w = some ds → WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX

theorem card_getD_eq (a : Nat) : ∀ l : List Nat, ((Finset.range l.length).filter fun i => l.getD i 0 = a).card = l.count a
  | [] => rfl
  | x :: l => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ← card_getD_eq a l, Finset.card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]

open Classical in
/-- Places of the known starts of group `g`. -/
noncomputable def knownPts (sd : List GoodDigest) (sw : Words) (g : Grp) : Finset GPt :=
  Finset.univ.filter fun x => ∃ c : ChainSeed, c.grp = g ∧ c.pt = x ∧ Disclosed sd sw (.inl (.inr c))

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

theorem coefs_le (g : Grp) : g.coefs ≤ Fintype.card GPt := by
  rcases grp_sizes g with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h] <;> decide

/-! ### Hidden values -/

/-- **A hidden start can be reset** without changing anything seen, however many starts of its group are known. -/
theorem start_resets (hk : SkipOk sw) {c : ChainSeed} (hc : ¬ Disclosed sd sw (.inl (.inr c))) :
    ∃ put, Gen.Free (Seen sd sw w0) (fun w => w.fe c) put := by
  classical
  have hcK : c.pt ∉ knownPts sd sw c.grp := fun h => by
    obtain ⟨d, hg, hp, hd⟩ := (Finset.mem_filter.1 h).2
    exact hc (ChainSeed.grp_pt_inj hg hp ▸ hd)
  obtain ⟨put, h1, h2, h3, h4⟩ := Gen.start_free (n := c.grp.coefs) points (knownPts sd sw c.grp) c.pt hcK
    (Nat.lt_succ_of_le (known_le hk c.grp)) (coefs_le _)
  refine ⟨fun w u => { w with co := Function.update w.co c.grp (put (w.co c.grp) u) }, fun w u => ?_, fun w u u' => ?_, fun w => ?_, fun w u h => ?_⟩
  · change startF (Function.update w.co c.grp _ c.grp) c.pt = u
    rw [Function.update_self]; exact h1 _ _
  · change { w with co := Function.update (Function.update w.co c.grp _) c.grp (put (Function.update w.co c.grp _ c.grp) u') } = _
    rw [Function.update_self, h2, Function.update_idem]
  · change { w with co := Function.update w.co c.grp (put (w.co c.grp) (Gen.eval ptNat (w.co c.grp) c.pt)) } = w
    rw [h3, Function.update_eq_self]
  · refine ⟨h.gs, fun d hd => (?_ : _ = w.fe d).trans (h.fe d hd), h.av, h.mv⟩
    change startF (Function.update w.co c.grp _ d.grp) d.pt = startF (w.co d.grp) d.pt
    by_cases e : d.grp = c.grp
    · have hdK : d.pt ∈ knownPts sd sw c.grp := Finset.mem_filter.2 ⟨Finset.mem_univ _, d, e, rfl, hd⟩
      generalize d.grp = g at e; subst e
      rw [Function.update_self]; exact h4 _ _ _ hdK
    · rw [Function.update_of_ne e]

/-- **Price of guessing a hidden chain start: `1 / P_F`**, even if 8 other starts of its group (6 in the small group) are known. -/
theorem start_hidden (hk : SkipOk sw) {c : ChainSeed} (hc : ¬ Disclosed sd sw (.inl (.inr c))) (x : Node) :
    Pr[fun w => labelNode w.vals (.inl (.inr c)) = x | rem sd sw w0] ≤ fr 1 P_F := by
  obtain ⟨put, F⟩ := start_resets (w0 := w0) hk hc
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
      fun w u h => ⟨fun d hd => (Function.update_of_ne (fun e : d = g => hg (e ▸ hd)) _ _).trans (h.gs d hd), h.fe, h.av, h.mv⟩⟩
  exact F.prob_le _ (A := fun u => seedNode u = x) (mass_seed x)

theorem site_hidden {s : Site} (hs : ¬ Disclosed sd sw (.inr s)) {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.av s) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.av s) fun w u => { w with av := Function.update w.av s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨h.gs, h.fe, fun d hd => (Function.update_of_ne (fun e : d = s => hs (e ▸ hd)) _ _).trans (h.av d hd), h.mv⟩⟩
  exact F.prob_le _ hA

/-- Two hidden sites are independent. -/
theorem sites_hidden {s t : Site} (hne : s ≠ t) (hs : ¬ Disclosed sd sw (.inr s)) (ht : ¬ Disclosed sd sw (.inr t)) {A B : BitVec 256 → Prop}
    {a b : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun w => A (w.av s) ∧ B (w.av t) | rem sd sw w0] ≤ a * b := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => (w.av s, w.av t)) fun w u => { w with av := Function.update (Function.update w.av s u.1) t u.2 } := by
    refine ⟨fun w u => ?_, fun w u u' => ?_, fun w => ?_, fun w u h => ⟨h.gs, h.fe, fun d hd => ?_, h.mv⟩⟩
    · dsimp only; rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
    · dsimp only; rw [Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, Function.update_idem]
    · dsimp only; rw [Function.update_eq_self, Function.update_eq_self]
    · dsimp only
      rw [Function.update_of_ne (fun e : d = t => ht (e ▸ hd)), Function.update_of_ne (fun e : d = s => hs (e ▸ hd))]; exact h.av d hd
  exact F.pair_le _ hA hB

/-- The first answer of a doubled node is uniform while an input is hidden. -/
theorem mid_hidden {s : Site} (hs : ¬ MidDisclosed sd sw s) (x : BitVec 256) : Pr[fun w => x = w.mv s | rem sd sw w0] ≤ fr 1 (2 ^ 256) := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.mv s) fun w u => { w with mv := Function.update w.mv s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨h.gs, h.fe, h.av, fun d hd => (Function.update_of_ne (fun e : d = s => hs (e ▸ hd)) _ _).trans (h.mv d hd)⟩⟩
  exact F.prob_le _ (A := fun u => x = u) ((probEvent_mono fun u _ hu => hu.symm).trans (probEvent_uniform_eq256_le x))

/-- The key is never shown. -/
theorem key_hidden {A : SecretKey → Prop} {a : ℝ≥0∞} (hA : Pr[A | ($ᵗ BitVec 256)] ≤ a) : Pr[fun w => A w.key | rem sd sw w0] ≤ a := by
  have F : Gen.Free (U := BitVec 256) (Seen sd sw w0) (fun w => w.key) fun w u => { w with key := u } :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ h => ⟨h.gs, h.fe, h.av, h.mv⟩⟩
  exact F.prob_le _ hA

end ShrincsGolfCandidate.S2795.Red
