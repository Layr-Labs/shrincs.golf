import ShrincsGolfCandidate.Match.RedPkFCalls
import ShrincsGolfCandidate.Match.RedPkEPot

/-! Conditional input guesses at static sites. Replay the search after
changing a hidden parent, including an absorbing end or a quarter input.
Shared labels are priced using the conditional octet law. -/

namespace ShrincsGolfCandidate.S2769.Red.PkE
open ShrincsGolfCandidate.S2769.Fold (foldA)
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.S2795.Red (Gen.Free)
open scoped ENNReal

export J3.Mass (red_toNat mass_step1 mass_chain mergeNodeOf_mass)

/-- Lift the exact conditional grid inequality to the probability scale. -/
private theorem grid_bound {a b : Nat} (hb : 0 < b) (h : (a : ℚ) / b ≤ SmGrid.nC) :
    fr a b ≤ nC := by
  rw [nC, fr_add (by decide) (by decide)]
  apply fr_le_fr hb.ne' (by decide)
  have he : SmGrid.nC = ((1 * 2 ^ 185 + CHAIN_RADIX * 1 : Nat) : ℚ) /
      ((CHAIN_RADIX * 2 ^ 185 : Nat) : ℚ) := by decide +kernel
  rw [he, div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr (by decide))] at h
  exact_mod_cast h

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

theorem n1_le : n1 ≤ nC := add_le_add (fr_le_fr (by norm_num) (by norm_num) (by norm_num)) le_rfl

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- These raw answers can be changed without replacing a fixed HT read. -/
def Ordinary : Site → Prop
  | .htLeaf .. => False
  | _ => True

private theorem seen_ordinary_update {w : Plant} (h : Seen sd sw w0 w) {s : Site}
    (hp : s.shared = false) (hn : Ordinary s) (hs : ¬ Disclosed sd sw (.inr s)) (u : BitVec 256) :
    Seen sd sw w0 {w with av := Function.update w.av s u} := by
  classical
  refine h.trans (PkF.Shift.seen (a := w) (b := {w with av := Function.update w.av s u}) ⟨rfl, fun l t lf n =>
    Function.update_of_ne (fun e : Site.htLeaf l t lf n = s => (show ¬ Ordinary (.htLeaf l t lf n) from id) (e.symm ▸ hn)) _ _⟩ rfl (fun _ _ => rfl)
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

theorem site_hidden_ordinary (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    {s : Site} (hp : s.shared = false) (hn : Ordinary s) (hs : ¬ Disclosed sd sw (.inr s))
    {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.av s) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.av s) fun w u => { w with av := Function.update w.av s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => seen_ordinary_update h hp hn hs u⟩
  exact F.prob_le _ hA

/-- Two distinct hidden ordinary sites are independent. -/
theorem sites_hidden_ordinary (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    {s t : Site} (ps : s.shared = false) (pt : t.shared = false) (hne : s ≠ t)
    (ns : Ordinary s) (nt : Ordinary t) (hs : ¬ Disclosed sd sw (.inr s)) (ht : ¬ Disclosed sd sw (.inr t))
    {A B : BitVec 256 → Prop} {a b : ℝ≥0∞}
    (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun w => A (w.av s) ∧ B (w.av t) | rem sd sw w0] ≤ a * b := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => (w.av s, w.av t)) fun w u => { w with av := Function.update (Function.update w.av s u.1) t u.2 } := by
    refine ⟨fun w u => ?_, fun w u u' => ?_, fun w => ?_,
      fun w u h => seen_ordinary_update (seen_ordinary_update h ps ns hs u.1) pt nt ht u.2⟩
    · dsimp only; rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
    · dsimp only; rw [Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, Function.update_idem]
    · dsimp only; rw [Function.update_eq_self, Function.update_eq_self]
  exact F.pair_le _ hA hB


theorem ordinary_mass {s : Site} (hs : Ordinary s) (x : Node) :
    Pr[fun z : BitVec 256 => siteRed s z = x | $ᵗ BitVec 256] ≤ nC := by
  cases s with
  | htLeaf => exact False.elim hs
  | bgsGuard =>
    simp only [siteRed]; split
    · exact (mass_step1 x).trans n1_le
    · exact mass_chain x
  | bgsMerge =>
    simp only [siteRed]; split
    · exact mergeNodeOf_mass x
    · exact mass_chain x
  | _ => exact mass_chain x

theorem site_hidden {s : Site} (hs : Ordinary s) (hu : ¬ Disclosed sd sw (.inr s)) (x : Node) :
    Pr[fun w => labelNode w.vals (.inr s) = x | rem sd sw w0] ≤ nC := by
  cases hp : s.shared with
  | false =>
    simp only [label_plain _ hp]
    exact site_hidden_ordinary sd sw w0 hp hs hu (A := fun z => siteRed s z = x)
      (ordinary_mass hs x)
  | true =>
    obtain ⟨i,hi⟩ := s.shared_index hp
    generalize s.group hp = g at hi
    subst s
    exact group_hidden sd sw w0 g i hu x

def Parent : Label → Prop
  | .inr s => Ordinary s
  | _ => False

theorem one_parent {s : Site} (xs : List Node) (hp : ∀ u ∈ parents s, Parent u) :
    Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] ≤ nC := by
  by_cases e : ∃ u ∈ parents s, ¬ Disclosed sd sw u
  · obtain ⟨u,hu,hd⟩ := e
    have h := hp u hu
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hu
    cases u with
    | inl => exact False.elim h
    | inr t =>
      cases hx : xs[i]? with
      | none =>
        rw [probEvent_eq_zero_iff.mpr fun w _ hm => by
          have := hm.2 i _ hi hd; rw [hx] at this; cases this]
        exact bot_le
      | some x =>
        refine (probEvent_mono fun w _ hm => ?_).trans (site_hidden (s := t) h hd x)
        have := hm.2 i _ hi hd; rw [hx] at this; exact (Option.some.inj this).symm
  · rw [probEvent_eq_zero_iff.mpr fun _ _ h => e h.1]; exact bot_le

theorem parent_edge (p r o d i) : ∀ st hst, Parent (edgeLabel p r o d i st hst)
  | 0,_ => by unfold edgeLabel; split_ifs <;> trivial
  | _+1,_ => trivial


theorem endLabel_eq (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val)) :
    endLabel l tree lf c = .inr (.htF l tree lf c ⟨htW l.val - 2, by have := foldShape l; omega⟩) := by
  have key : ∀ st (hst : st ≤ htW l.val - 1) k (e : st = k + 1), chainLabel l tree lf c st hst = .inr (.htF l tree lf c ⟨k, by omega⟩) := by
    rintro _ _ k rfl; rfl
  exact key _ _ _ (by have := foldShape l; omega)

theorem price_leaf (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) (xs : List Node) :
    Pr[fun w => HiddenMatch w.vals sd sw (.htLeaf l tree lf n) xs | rem sd sw w0] ≤ nC * nC := by
  by_cases hs : (sw ⟨l, tree, lf⟩).isSome
  · refine le_trans (b := 0) ?_ bot_le
    refine le_of_eq (probEvent_eq_zero_iff.mpr fun w _ h => ?_)
    obtain ⟨u,hu,hd⟩ := h.1
    apply hd; apply (disclosed_iff u).2
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hu
    exact (discK_end ..).2 hs
  have hA := (foldShape l).1
  have hn : ∀ c, ¬ Disclosed sd sw (endLabel l tree lf c) := fun c h => hs ((discK_end ..).1 ((disclosed_iff _).1 h))
  have k0 : (parents (.htLeaf l tree lf n))[0]? = some (endLabel l tree lf ⟨foldA l.val + 0, by omega⟩) := rfl
  have k1 : (parents (.htLeaf l tree lf n))[1]? = some (endLabel l tree lf ⟨foldA l.val + 1, by omega⟩) := rfl
  rcases hx : xs[0]? with _ | g
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 0 _ k0 (hn _); rw [hx] at this; cases this]; exact bot_le
  rcases hy : xs[1]? with _ | g'
  · rw [probEvent_eq_zero_iff.2 fun w _ h => by have := h.2 1 _ k1 (hn _); rw [hy] at this; cases this]; exact bot_le
  have a := hn ⟨foldA l.val + 0, by omega⟩
  have b := hn ⟨foldA l.val + 1, by omega⟩
  rw [endLabel_eq] at a b k0 k1
  refine (probEvent_mono fun w _ h => ?_).trans (sites_hidden_ordinary sd sw w0
    (s := .htF l tree lf _ _) (t := .htF l tree lf _ _) rfl rfl (fun e => ?_) trivial trivial a b
    (A := fun z => chainNodeOf z = g) (B := fun z => chainNodeOf z = g')
    (mass_chain g) (mass_chain g'))
  · have h1 := h.2 0 _ k0 a; have h2 := h.2 1 _ k1 b
    rw [hx] at h1; rw [hy] at h2
    exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩
  · have := congrArg (fun s : Site => match s with | .htF _ _ _ c _ => c.val | _ => 0) e
    dsimp only at this; omega


theorem price_step (hk : SkipOk sw) (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val))
    (ci : Fin (htL l.val)) (st : Fin (htW l.val - 1)) (xs : List Node) :
    Pr[fun w => HiddenMatch w.vals sd sw (.htF l tree lf ci st) xs | rem sd sw w0] ≤
      if st.val = 0 then nP else nC := by
  by_cases hd : Disclosed sd sw (chainLabel l tree lf ci st.val st.isLt.le)
  · refine le_trans (b := 0) ?_ bot_le
    refine le_of_eq (probEvent_eq_zero_iff.mpr fun w _ h => ?_)
    obtain ⟨u,hu,hn⟩ := h.1
    exact hn ((disclosed_iff u).2 (fold_known ((discK_chain ..).1 ((disclosed_iff _).1 hd)) u hu))
  cases hx : xs[0]? with
  | none =>
    rw [probEvent_eq_zero_iff.mpr fun w _ h => by have := h.2 0 _ rfl hd; rw [hx] at this; cases this]
    exact bot_le
  | some g =>
    refine le_trans (b := Pr[fun w => labelNode w.vals (chainLabel l tree lf ci st.val st.isLt.le) = g | rem sd sw w0]) (probEvent_mono ?_) ?_
    · intro w _ h
      have := h.2 0 _ rfl hd; rw [hx] at this; exact (Option.some.inj this).symm
    · obtain ⟨_ | k,hst⟩ := st
      · exact start_hidden hk hd g
      · exact site_hidden (s := .htF l tree lf ci ⟨k,by omega⟩) trivial hd g


open J8 (regular mergeFrameR1 seedExtra)

theorem at_site {w : Plant} {q : Query} {y : BitVec 256} {s : Site} {xs : List Node}
    (hf : frame q = some (s,xs)) (h : regular w (sd,sw,q,y)) :
    HiddenMatch w.vals sd sw s xs := by
  simpa only [J3.Guess,hf] using h.1

theorem at_zero {q : Query} {y : BitVec 256} {p o l} {xs : List Node}
    (hm : mergeFrameR1 q = none) (hf : frame q = some (.bgsGuard p o l 0,xs)) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤ fr 1 P_D := by
  let g : GuardSeed := ⟨p,o,l⟩
  have hidden (w : Plant) (h : regular w (sd,sw,q,y)) : ¬ Disclosed sd sw (.inl (.inl g)) := by
    obtain ⟨u,hu,hd⟩ := (at_site hf h).1
    obtain rfl := List.mem_singleton.mp hu
    exact hd
  by_cases hd : Disclosed sd sw (.inl (.inl g))
  · rw [probEvent_eq_zero_iff.mpr fun w _ h => hidden w h hd]
    exact bot_le
  cases hx : xs[0]? with
  | none =>
    rw [probEvent_eq_zero_iff.mpr fun w _ h => by
      have := (at_site hf h).2 0 _ rfl hd; rw [hx] at this; cases this]
    exact bot_le
  | some z =>
    refine (probEvent_mono fun w _ h => ?_).trans (guard_hidden hd z)
    have ht : ¬ ((J8.goodHalves w p).length < 125 ∨ 125 ≤ (guardPoints sd p).card) :=
      fun bad => h.2 hm (.inr (.inr ⟨p,o,l,0,xs,hf,rfl,bad⟩))
    have he := (at_site hf h).2 0 _ rfl hd
    rw [hx] at he
    exact ⟨le_of_not_gt (fun e => ht (.inl e)),lt_of_not_ge (fun e => ht (.inr e)),
      (Option.some.inj he).symm⟩

/-- All the static frames in the non-merge estimate. A step-zero
guard outside the bad event consumes exactly the added field margin. -/
theorem regular_site (hk : SkipOk sw) {q : Query} {y : BitVec 256} {s : Site} {xs : List Node}
    (hm : mergeFrameR1 q = none) (hf : frame q = some (s,xs)) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤ J4.baseGuess w0 q + seedExtra := by
  have he : Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      Pr[fun w => HiddenMatch w.vals sd sw s xs | rem sd sw w0] :=
    probEvent_mono fun _ _ h => at_site hf h
  rw [J4.baseGuess,hf]
  cases s with
  | bgsGuard p o l st =>
    obtain ⟨_ | k,hst⟩ := st
    · change _ ≤ nS + seedExtra
      rw [J8.seedExtra_add]; exact at_zero hm hf
    · refine he.trans ((one_parent xs ?_).trans le_self_add)
      intro u hu; obtain rfl := List.mem_singleton.mp hu; trivial
  | bgsMerge | bgsNode =>
    refine he.trans ((one_parent xs ?_).trans le_self_add)
    intro u hu
    simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> trivial
  | bgsEdge =>
    refine he.trans ((one_parent xs ?_).trans le_self_add)
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact parent_edge ..
  | htF => exact he.trans ((price_step hk _ _ _ _ _ xs).trans le_self_add)
  | htLeaf => exact he.trans ((price_leaf _ _ _ _ xs).trans le_self_add)

end ShrincsGolfCandidate.S2769.Red.PkE
