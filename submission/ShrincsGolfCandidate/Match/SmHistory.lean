import ShrincsGolfCandidate.Match.J8GuessR1

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

/-! The decoder identifies the ordered pair as well as the masked child. -/

abbrev Key := MergeGroup × Node × Node

instance groupFinite : Fintype MergeGroup :=
  Fintype.ofInjective (fun g : MergeGroup => (g.pos, g.r, g.t)) (by
    rintro ⟨p,r,t,h⟩ ⟨p',r',t',h'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl)

def idx : RawLane → Fin 8
  | .l3 => 3 | .l4 => 4 | .l5 => 5 | .l6 => 6 | .l7 => 7

theorem idx_ge (v : RawLane) : 3 ≤ (idx v).val := by cases v <;> decide

def addr (i : Key) (v : RawLane) :=
  siteQuery (i.1.site (idx v)) [i.2.1, i.2.2]

def key (i : Key) : MergeKeyR1 :=
  ⟨i.1.pos, i.1.r, ⟨i.1.t.val, by
    have := i.1.round
    simp only [CodeW.nOwners, if_neg (show i.1.r.val + 1 ≠ 0 by omega),
      if_neg (show i.1.r.val + 1 ≠ 1 by omega)]
    exact i.1.t.isLt⟩, i.2.1, i.2.2⟩

theorem key_inj : Function.Injective key := by
  rintro ⟨⟨p,r,t,h⟩,a,b⟩ ⟨⟨p',r',t',h'⟩,a',b'⟩ e
  have E := congrArg (fun k : MergeKeyR1 => (k.pos,k.r,k.c.val,k.a,k.b)) e
  simp only [key, Prod.mk.injEq] at E
  obtain ⟨rfl,rfl,ht,rfl,rfl⟩ := E
  cases Fin.ext ht
  rfl

theorem frame_addr (i : Key) (v : RawLane) :
    frame (addr i v) = some (i.1.site (idx v), [i.2.1, i.2.2]) := by
  rw [addr, frame_site _ _ rfl, (raw_site_spec _ _ (idx_ge v)).1]
  rfl

theorem key_addr (i : Key) (v : RawLane) : mergeFrameR1 (addr i v) = some (key i) := by
  simp only [mergeFrameR1, frame_addr, MergeGroup.site, if_pos i.1.round]
  exact congrArg (fun c => some (MergeKeyR1.mk i.1.pos i.1.r c i.2.1 i.2.2))
    (Fin.ext (i.1.child_eq (idx v)))

theorem addr_inj {i j : Key} {v u : RawLane} (h : addr i v = addr j u) :
    i = j ∧ v = u := by
  have e := key_addr i v
  rw [h, key_addr] at e
  have he := frame_addr i v
  rw [h, frame_addr] at he
  have el := congrArg Site.lane (congrArg Prod.fst (Option.some.inj he))
  simp only [MergeGroup.lane_site] at el
  exact ⟨key_inj (Option.some.inj e).symm, by cases v <;> cases u <;> first | rfl | cases el⟩

def Physical (q : Query) := ∃ i v, q = addr i v

theorem physical_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) (hs : s.shared = true) : Physical q := by
  obtain ⟨j, hj⟩ := s.shared_index hs
  generalize s.group hs = g at hj
  subst s
  obtain ⟨⟨hl, hv⟩, he⟩ := S2795.Red.decodeBy_spec hf
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hl)
  change (g.site j).virtual = false at hv
  rw [g.virtual_site, decide_eq_false_iff_not] at hv
  obtain ⟨v,rfl⟩ : ∃ v, idx v = j := by
    exact (by decide : ∀ j : Fin 8, ¬ j.val < 3 → ∃ v, idx v = j) j hv
  exact ⟨(g,a,b),v,he.symm⟩

theorem key_iff (q : Query) (i : Key) :
    mergeFrameR1 q = some (key i) ↔ ∃ v, q = addr i v := by
  refine ⟨fun h => ?_, by rintro ⟨v,rfl⟩; exact key_addr i v⟩
  have hp : Physical q := by
    unfold mergeFrameR1 at h
    split at h
    · rename_i p r o x a b hf
      split at h
      · apply physical_of_frame hf
        have he := congrArg (fun k : MergeKeyR1 => smMasked k.r.val k.c.val) (Option.some.inj h)
        exact he.trans i.1.masked
      · cases h
    · cases h
  obtain ⟨j,v,rfl⟩ := hp
  rw [key_addr] at h
  exact ⟨v, congrArg (fun k => addr k v) (key_inj (Option.some.inj h))⟩

def states (sd : List GoodDigest) (xs : List Check) (i : Key) : GroupState :=
  ⟨fun v => memo ⟨[],[],xs⟩ (addr i v), (key i).disc sd, (key i).seenH xs⟩

def Consistent (xs : List Check) : Prop :=
  ∀ c ∈ xs, ∀ d ∈ xs, c.2.2.1 = d.2.2.1 → c.2.2.2 = d.2.2.2

theorem ans_iff {xs : List Check} (hc : Consistent xs) (sd : List GoodDigest)
    (i : Key) (v : RawLane) (y : BitVec 256) :
    (states sd xs i).ans v = some y ↔
      ∃ c ∈ xs, c.2.2.1 = addr i v ∧ c.2.2.2 = y := by
  refine ⟨fun h => memo_some (st := ⟨[],[],xs⟩) h, ?_⟩
  rintro ⟨c,hc',e,rfl⟩
  change memo ⟨[],[],xs⟩ (addr i v) = _
  cases hm : memo ⟨[],[],xs⟩ (addr i v) with
  | none => exact (memo_none hm ⟨c,hc',e⟩).elim
  | some z =>
    obtain ⟨d,hd,ed,rfl⟩ := memo_some hm
    exact congrArg some (hc d hd c hc' (ed.trans e.symm))

/-- All eight labels have the same two disclosure parents, in this order. -/
theorem parents_key (i : Key) (j : Fin 8) :
    parents (i.1.site j) = [.inr ((key i).site 0), .inr ((key i).site 1)] := by
  refine congrArg (fun c : OwnerN i.1.pos.val (i.1.r.val + 1) =>
    [topEdge i.1.pos ⟨i.1.r.val + 1, by omega⟩ c 0,
     topEdge i.1.pos ⟨i.1.r.val + 1, by omega⟩ c 1])
      (a₁ := ⟨_, Red.child_lt (i.1.owner_lt j) i.1.leaf_lt⟩)
      (a₂ := (key i).c) ?_
  exact Fin.ext (i.1.child_eq j)

theorem disc_iff (sd : List GoodDigest) (sw : Words) (xs : List Check) (i : Key) (u : Fin 2) :
    u ∈ (states sd xs i).disc ↔ Disclosed sd sw (.inr ((key i).site u)) := by
  simp only [states, MergeKeyR1.disc, Finset.mem_filter, Finset.mem_univ, true_and,
    (key i).disclosed_iff sd sw]

theorem seen_iff (sd : List GoodDigest) (xs : List Check) (i : Key) (H : Finset (Fin 2)) :
    H ∈ (states sd xs i).seenH ↔ ∃ c ∈ xs, (∃ v, c.2.2.1 = addr i v) ∧
      hiddenParents ((key i).disc c.1) = H := by
  simp only [states, MergeKeyR1.mem_seenH, key_iff]

theorem states_nil (sd : List GoodDigest) (i : Key) :
    states sd [] i = GroupState.init.disclose ((key i).disc sd) := by
  have e : (key i).seenH [] = ∅ := by ext; simp [MergeKeyR1.mem_seenH]
  unfold states
  rw [e]
  rfl

theorem states_cons (sd : List GoodDigest) (sw : Words) (xs : List Check)
    (i : Key) (v : RawLane) (y : BitVec 256) :
    states sd ((sd,sw,addr i v,y)::xs) =
      Function.update (states sd xs) i ((states sd xs i).query v y) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    unfold states GroupState.query
    rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
    · funext u
      by_cases hu : u = v
      · subst u; rw [Function.update_self]; simp [memo]
      · have hn : addr i v ≠ addr i u := fun h => hu (addr_inj h).2.symm
        rw [Function.update_of_ne hu]
        simp [memo, hn]
    · ext H
      simp [MergeKeyR1.mem_seenH, key_addr, eq_comm]
  · have ne : key i ≠ key j := fun h => hj (key_inj h).symm
    rw [Function.update_of_ne hj]
    unfold states
    rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
    · funext u
      have hn : addr i v ≠ addr j u := fun h => hj (addr_inj h).1.symm
      simp [memo, hn]
    · ext H
      simp [MergeKeyR1.mem_seenH, key_addr, ne]

theorem states_plain (sd : List GoodDigest) (sw : Words) (xs : List Check)
    {q : Query} (hp : ¬ Physical q) (y : BitVec 256) :
    states sd ((sd,sw,q,y)::xs) = states sd xs := by
  funext i
  unfold states
  rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
  · funext v
    have hn : q ≠ addr i v := fun h => hp ⟨i,v,h⟩
    simp [memo, hn]
  · have hn : mergeFrameR1 q ≠ some (key i) := fun h => hp ⟨i,(key_iff q i).mp h⟩
    ext H
    simp [MergeKeyR1.mem_seenH, hn]

end
end ShrincsGolfCandidate.J8.Shared
