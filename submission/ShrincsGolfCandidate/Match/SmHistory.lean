-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SmWeight
import ShrincsGolfCandidate.Match.RedBillDet1
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open scoped ENNReal

/-- Only the child selects the disclosure parents. The full group index
also distinguishes the two stride-32 octets that can share this child.
The five physical lanes within one octet share a guess history. -/
structure MergeKeyR1 where
  pos : PosN
  r : Fin 14
  c : OwnerN pos.val (r.val + 1)
  group : Nat
  a : Node
  b : Node

/-- Only the eight-lane rounds participate. The frame length condition forces
exactly two inputs at every merge, as shown in `mergeFrameR1_merge`. -/
noncomputable def mergeFrameR1 (q : Query) : Option MergeKeyR1 :=
  match frame q with
  | some (.bgsMerge p r o x, [a, b]) =>
    if 1 ≤ r.val then some ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, smGroup r.val o.val x.val, a, b⟩
    else none
  | _ => none

theorem mergeFrameR1_merge {q : Query} {p : PosN} {r : Fin 14}
    {o : OwnerN p.val r.val} {x : Fin (2 ^ roundL r.val)} {xs : List Node}
    (hf : frame q = some (.bgsMerge p r o x, xs)) (hr : 1 ≤ r.val) :
    ∃ a b, xs = [a, b] ∧ mergeFrameR1 q =
      some ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, smGroup r.val o.val x.val, a, b⟩ := by
  have hl : xs.length = 2 := (S2795.Red.decodeBy_spec hf).1.1
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  exact ⟨a, b, rfl, by simp only [mergeFrameR1, hf, if_pos hr]⟩

namespace MergeKeyR1

variable (k : MergeKeyR1)

/-- Site whose answer supplies side `i` of the child's top pair. -/
def site (i : Fin 2) : Site :=
  .bgsEdge k.pos ⟨k.r.val + 1, by omega⟩ k.c ⟨0, S2795.Red.roundL_pos _⟩ i
    ⟨CodeW.capAt (posU k.pos.val) k.c.val (k.r.val + 1) 0 - 1, Nat.sub_lt
      (owner_cap _ _ ⟨k.r.val + 1, by omega⟩ ⟨0, S2795.Red.roundL_pos _⟩).1 (by decide)⟩

theorem site_ne : k.site 0 ≠ k.site 1 := by
  intro e
  have h := congrArg (fun s : Site => match s with
    | .bgsEdge _ _ _ _ i _ => i.val
    | _ => 0) e
  exact Nat.zero_ne_one h

def input (i : Fin 2) : Node := if i = 0 then k.a else k.b

def truth (w : Plant) (i : Fin 2) : Node := chainNodeOf (w.av (k.site i))

/-- Top edges depend only on the digest part of the signing history. -/
theorem disclosed_iff (sd : List PairedVerify.Item) (sw : Words) (i : Fin 2) :
    Disclosed sd sw (.inr (k.site i)) ↔ Disclosed sd (fun _ => none) (.inr (k.site i)) := by
  simp only [PkE.disclosed_iff, site, PkE.DiscK]

open Classical in
noncomputable def disc (sd : List PairedVerify.Item) : Finset (Fin 2) :=
  Finset.univ.filter fun i => Disclosed sd (fun _ => none) (.inr (k.site i))

theorem hidden_iff (sd : List PairedVerify.Item) (sw : Words) (i : Fin 2) :
    i ∈ hiddenParents (k.disc sd) ↔ ¬ Disclosed sd sw (.inr (k.site i)) := by
  simp only [hiddenParents, disc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, k.disclosed_iff sd sw]

/-- Equivalent closed form through the edge predicate over `hist`.
Its subtree clause uses `CodeW.known`, defined by `CodeW.knownRev`. -/
theorem hidden_edgeK (sd : List PairedVerify.Item) (i : Fin 2) :
    i ∈ hiddenParents (k.disc sd) ↔
      ¬ CodeW.View.EdgeK (posU k.pos.val) (hist sd k.pos.val) (k.r.val + 1) k.c.val 0 i.val
        (CodeW.capAt (posU k.pos.val) k.c.val (k.r.val + 1) 0) := by
  rw [k.hidden_iff sd (fun _ => none)]
  exact not_congr (PkE.disclosed_edgeEnd k.pos ⟨k.r.val + 1, by omega⟩ k.c
    ⟨0, S2795.Red.roundL_pos _⟩ i)

theorem hidden_anti {sd sd' : List PairedVerify.Item} (hd : ∀ g ∈ sd, g ∈ sd') :
    hiddenParents (k.disc sd') ⊆ hiddenParents (k.disc sd) := by
  intro i hi
  rw [k.hidden_iff sd (fun _ => none)]
  exact fun h => (k.hidden_iff sd' (fun _ => none) i).mp hi
    (Red.disclosed_mono hd (fun _ _ h => h) h)

/- Each old check contributes its own snapshot, even after further signatures. -/
open Classical in
noncomputable def seenH (earlier : List Check) : Finset (Finset (Fin 2)) :=
  Finset.univ.filter fun H => ∃ ch ∈ earlier, mergeFrameR1 ch.2.2.1 = some k ∧
    hiddenParents (k.disc ch.1) = H

theorem mem_seenH (earlier : List Check) (H : Finset (Fin 2)) :
    H ∈ k.seenH earlier ↔ ∃ ch ∈ earlier, mergeFrameR1 ch.2.2.1 = some k ∧
      hiddenParents (k.disc ch.1) = H := by
  simp only [seenH, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Only the disclosure and history fields are read by `GroupState.guessCharge`. -/
noncomputable def charge (earlier : List Check) (sd : List PairedVerify.Item) : ℝ≥0∞ :=
  GroupState.guessCharge ⟨fun _ => none, k.disc sd, k.seenH earlier⟩

theorem charge_le (earlier : List Check) (sd : List PairedVerify.Item) :
    k.charge earlier sd ≤ PkE.nC := by
  unfold charge GroupState.guessCharge
  dsimp only
  split
  · exact bot_le
  split
  · exact bot_le
  · exact le_rfl
  · exact (mul_le_mul' (le_refl PkE.nC) nC_le_one).trans (mul_one _).le

/-- The concrete two-input event expressed in the coordinates of `SmWeight`. -/
theorem match_iff (sd : List PairedVerify.Item) (sw : Words) (w : Plant) (s : Site)
    (hp : parents s = [.inr (k.site 0), .inr (k.site 1)]) :
    HiddenMatch w.vals sd sw s [k.a, k.b] ↔
      MergeHiddenMatch (k.truth w) k.input (k.disc sd) := by
  unfold HiddenMatch
  rw [hp]
  constructor
  · rintro ⟨⟨u, hu, hn⟩, h⟩
    constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨0, (k.hidden_iff sd sw 0).mpr hn⟩
      · exact ⟨1, (k.hidden_iff sd sw 1).mpr hn⟩
    · intro i hi
      have hn := (k.hidden_iff sd sw i).mp hi
      fin_cases i
      · exact Option.some.inj (h 0 _ rfl hn)
      · exact Option.some.inj (h 1 _ rfl hn)
  · rintro ⟨⟨i, hi⟩, h⟩
    constructor
    · refine ⟨.inr (k.site i), ?_, (k.hidden_iff sd sw i).mp hi⟩
      fin_cases i <;> simp
    · rintro (_ | (_ | n)) u hu hn
      · obtain rfl := Option.some.inj hu
        exact congrArg some (h 0 ((k.hidden_iff sd sw 0).mpr hn))
      · obtain rfl := Option.some.inj hu
        exact congrArg some (h 1 ((k.hidden_iff sd sw 1).mpr hn))
      · simp at hu

end MergeKeyR1

namespace Shared
open Classical
noncomputable section

/-- First recorded answer to a physical check, independent of the signer. -/
noncomputable def checkMemo (st : DetSt) (q : Query) : Option (BitVec 256) :=
  (st.checks.find? fun ch => decide (ch.2.2.1 = q)).map fun ch => ch.2.2.2

theorem checkMemo_none {st : DetSt} {q : Query} (h : checkMemo st q = none) : ¬ ∃ ch ∈ st.checks, ch.2.2.1 = q := by
  rintro ⟨ch, hc, e⟩
  unfold checkMemo at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h ch hc (by simp [e])

theorem checkMemo_some {st : DetSt} {q : Query} {y : BitVec 256} (h : checkMemo st q = some y) : ∃ ch ∈ st.checks, ch.2.2.1 = q ∧ ch.2.2.2 = y := by
  unfold checkMemo at h
  obtain ⟨ch, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨ch, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, rfl⟩

/-! The decoder identifies the ordered pair as well as the masked child. -/

abbrev Key := MergeGroup × Node × Node

instance groupFinite : Fintype MergeGroup :=
  Fintype.ofInjective (fun g : MergeGroup => (g.pos, g.r, g.t)) (by
    rintro ⟨p,r,t,sz,h⟩ ⟨p',r',t',sz',h'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl)

def idx : RawLane → Fin 8
  | .l3 => 3 | .l4 => 4 | .l5 => 5 | .l6 => 6 | .l7 => 7

theorem idx_ge (v : RawLane) : 3 ≤ (idx v).val := by cases v <;> decide

def addr (i : Key) (v : RawLane) :=
  siteQuery (i.1.site (idx v)) [i.2.1, i.2.2]

def key (i : Key) : MergeKeyR1 :=
  ⟨i.1.pos, i.1.r, ⟨i.1.t.val % 512, by
    have := i.1.round
    simp only [CodeW.nOwners, if_neg (show i.1.r.val + 1 ≠ 0 by omega),
      if_neg (show i.1.r.val + 1 ≠ 1 by omega)]
    exact Nat.mod_lt _ (by decide)⟩, i.1.t.val, i.2.1, i.2.2⟩

theorem key_inj : Function.Injective key := by
  rintro ⟨⟨p,r,t,sz,h⟩,a,b⟩ ⟨⟨p',r',t',sz',h'⟩,a',b'⟩ e
  have E := congrArg (fun k : MergeKeyR1 => (k.pos,k.r,k.group,k.a,k.b)) e
  simp only [key, Prod.mk.injEq] at E
  obtain ⟨rfl,rfl,ht,rfl,rfl⟩ := E
  cases Fin.ext ht
  rfl

theorem frame_addr (i : Key) (v : RawLane) :
    frame (addr i v) = some (i.1.site (idx v), [i.2.1, i.2.2]) := by
  rw [addr, frame_site _ _ rfl, i.1.virtual_site, decide_eq_false (Nat.not_lt.mpr (idx_ge v))]
  rfl

theorem key_addr (i : Key) (v : RawLane) : mergeFrameR1 (addr i v) = some (key i) := by
  simp only [mergeFrameR1, frame_addr, MergeGroup.site, if_pos i.1.round, i.1.group_eq]
  exact congrArg (fun c => some (MergeKeyR1.mk i.1.pos i.1.r c i.1.t.val i.2.1 i.2.2))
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
  obtain ⟨⟨hl, hv, -⟩, he⟩ := S2795.Red.decodeBy_spec hf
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
        have he := congrArg (fun k : MergeKeyR1 => smMaskedAt (posU k.pos.val) k.r.val k.c.val) (Option.some.inj h)
        exact he.trans i.1.masked
      · cases h
    · cases h
  obtain ⟨j,v,rfl⟩ := hp
  rw [key_addr] at h
  exact ⟨v, congrArg (fun k => addr k v) (key_inj (Option.some.inj h))⟩

def states (sd : List PairedVerify.Item) (xs : List Check) (i : Key) : GroupState :=
  ⟨fun v => checkMemo ⟨[],[],xs⟩ (addr i v), (key i).disc sd, (key i).seenH xs⟩

def Consistent (xs : List Check) : Prop :=
  ∀ c ∈ xs, ∀ d ∈ xs, c.2.2.1 = d.2.2.1 → c.2.2.2 = d.2.2.2

theorem ans_iff {xs : List Check} (hc : Consistent xs) (sd : List PairedVerify.Item)
    (i : Key) (v : RawLane) (y : BitVec 256) :
    (states sd xs i).ans v = some y ↔
      ∃ c ∈ xs, c.2.2.1 = addr i v ∧ c.2.2.2 = y := by
  refine ⟨fun h => checkMemo_some (st := ⟨[],[],xs⟩) h, ?_⟩
  rintro ⟨c,hc',e,rfl⟩
  change checkMemo ⟨[],[],xs⟩ (addr i v) = _
  cases hm : checkMemo ⟨[],[],xs⟩ (addr i v) with
  | none => exact (checkMemo_none hm ⟨c,hc',e⟩).elim
  | some z =>
    obtain ⟨d,hd,ed,rfl⟩ := checkMemo_some hm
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

theorem disc_iff (sd : List PairedVerify.Item) (sw : Words) (xs : List Check) (i : Key) (u : Fin 2) :
    u ∈ (states sd xs i).disc ↔ Disclosed sd sw (.inr ((key i).site u)) := by
  simp only [states, MergeKeyR1.disc, Finset.mem_filter, Finset.mem_univ, true_and,
    (key i).disclosed_iff sd sw]

theorem seen_iff (sd : List PairedVerify.Item) (xs : List Check) (i : Key) (H : Finset (Fin 2)) :
    H ∈ (states sd xs i).seenH ↔ ∃ c ∈ xs, (∃ v, c.2.2.1 = addr i v) ∧
      hiddenParents ((key i).disc c.1) = H := by
  simp only [states, MergeKeyR1.mem_seenH, key_iff]

theorem states_nil (sd : List PairedVerify.Item) (i : Key) :
    states sd [] i = GroupState.init.disclose ((key i).disc sd) := by
  have e : (key i).seenH [] = ∅ := by ext; simp [MergeKeyR1.mem_seenH]
  unfold states
  rw [e]
  rfl

theorem states_cons (sd : List PairedVerify.Item) (sw : Words) (xs : List Check)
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
      · subst u; rw [Function.update_self]; simp [checkMemo]
      · have hn : addr i v ≠ addr i u := fun h => hu (addr_inj h).2.symm
        rw [Function.update_of_ne hu]
        simp [checkMemo, hn]
    · ext H
      simp [MergeKeyR1.mem_seenH, key_addr, eq_comm]
  · have ne : key i ≠ key j := fun h => hj (key_inj h).symm
    rw [Function.update_of_ne hj]
    unfold states
    rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
    · funext u
      have hn : addr i v ≠ addr j u := fun h => hj (addr_inj h).1.symm
      simp [checkMemo, hn]
    · ext H
      simp [MergeKeyR1.mem_seenH, key_addr, ne]

theorem states_plain (sd : List PairedVerify.Item) (sw : Words) (xs : List Check)
    {q : Query} (hp : ¬ Physical q) (y : BitVec 256) :
    states sd ((sd,sw,q,y)::xs) = states sd xs := by
  funext i
  unfold states
  rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
  · funext v
    have hn : q ≠ addr i v := fun h => hp ⟨i,v,h⟩
    simp [checkMemo, hn]
  · have hn : mergeFrameR1 q ≠ some (key i) := fun h => hp ⟨i,(key_iff q i).mp h⟩
    ext H
    simp [MergeKeyR1.mem_seenH, hn]

end
end ShrincsGolfCandidate.J8.Shared

