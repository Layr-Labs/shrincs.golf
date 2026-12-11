import ShrincsGolfCandidate.Match.UnsentPlantUp

/-!
# The signer's search in any tree: T3 to T7 of `RedPlantTree2.lean` for `callsOf`, `pairA`, `chosenA` (`RedPlantUp2.lean`)

From `Unsent4.lean` below the leaves of layers 1 to 3, and from packages B and C in the other trees.
-/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red.Unsent4

/-- Different leaves have different trees below. -/
theorem sub_injA {w w' : WotsLeaf} (h : w.sub = w'.sub) : w = w' := by
  unfold WotsLeaf.sub at h
  obtain ⟨⟨l, hl⟩, t, f⟩ := w
  obtain ⟨⟨l', hl'⟩, t', f'⟩ := w'
  dsimp only at h
  obtain ⟨rfl, hb⟩ : l = l' ∧ WotsLeaf.below ⟨⟨l, hl⟩, t, f⟩ = WotsLeaf.below ⟨⟨l', hl'⟩, t', f'⟩ := by
    by_cases h0 : l = 0 <;> by_cases h0' : l' = 0
    · rw [dif_pos h0, dif_pos h0'] at h
      injection h with e
      exact ⟨h0.trans h0'.symm, Fin.mk.inj e⟩
    · rw [dif_pos h0, dif_neg h0'] at h; cases h
    · rw [dif_neg h0, dif_pos h0'] at h; cases h
    · rw [dif_neg h0, dif_neg h0'] at h
      injection h with e1 e2
      obtain rfl : l = l' := by have := Fin.mk.inj e1; omega
      exact ⟨rfl, Fin.mk.inj (eq_of_heq e2)⟩
  have b1 := lt_of_lt_of_le f.isLt (htN_le_pow l hl)
  have b2 := lt_of_lt_of_le f'.isLt (htN_le_pow l hl)
  unfold WotsLeaf.below at hb
  dsimp only at hb b1 b2
  have e3 := congrArg (· % 2 ^ htHeight l) hb
  have e4 := congrArg (· / 2 ^ htHeight l) hb
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at e3
  simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b1, Nat.div_eq_of_lt b2, Nat.zero_add] at e4
  rw [Fin.ext e3, Fin.ext e4]
/-- The 2,762 form, for files outside `Red*`. -/
theorem sub_inj {w w' : WotsLeaf} (_h0 : w.l.val ≠ 0) (_h0' : w'.l.val ≠ 0) (h : w.sub = w'.sub) : w = w' := sub_injA h

theorem up_some {t : STree} {w : WotsLeaf} (h : t.up = some w) : w.sub = t := by
  unfold STree.up at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact hx.choose_spec
theorem sub_up (w : WotsLeaf) : w.sub.up = some w := by
  have hx : ∃ w' : WotsLeaf, w'.sub = w.sub := ⟨w, rfl⟩
  unfold STree.up
  rw [dif_pos hx, sub_injA hx.choose_spec]
/-- The 2,762 form, for files outside `Red*`. -/
theorem up_sub {w : WotsLeaf} (_h0 : w.l.val ≠ 0) : w.sub.up = some w := sub_up w
/-- The top tree takes its first pair, as before. -/
theorem up_top : topTree.up = none := by
  by_contra h
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  have h1 := up_some hw
  unfold WotsLeaf.sub topTree at h1
  by_cases h0 : w.l.val = 0
  · rw [dif_pos h0] at h1; cases h1
  rw [dif_neg h0] at h1
  injection h1 with e1 e2
  have e := congrArg Fin.val e1
  change w.l.val - 1 = 3 at e
  have := w.l.isLt
  omega
/-- A few-time top hangs below its leaf of layer 0. -/
theorem up_fts (pos : PosN) : (STree.fts pos).up = some (ftsLeaf pos) := by
  rw [← ftsLeaf_sub]; exact sub_up _
section
variable {v v' : CircuitVals} {f f' : TimeN → BitVec 256} {t t' : STree}

theorem callsOf_some {w : WotsLeaf} (h : t.up = some w) : callsOf v f t = callsU (skipOK w.l.val) v (stream f) w := by unfold callsOf; rw [h]
theorem callsOf_none (h : t.up = none) : callsOf v f t = srchCalls v f t := by unfold callsOf; rw [h]
theorem pairA_some {w : WotsLeaf} (h : t.up = some w) : pairA f t = pairU (skipOK w.l.val) (stream f) w := by unfold pairA; rw [h]
theorem pairA_none (h : t.up = none) : pairA f t = pairOf f t := by unfold pairA; rw [h]

/-- T5. Every call is a node call of the tree or the message hash above it. -/
theorem callsOf_ok {q : Query} (h : q ∈ callsOf v f t) : (∃ c : NodeCall, c.Ok ∧ c.t = t ∧ c.q = q) ∨ ∃ w a b, t.up = some w ∧ q = msgQ w a b := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu] at h
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h
    exact .inl (PkB.srchCalls_ok hj)
  · rw [callsOf_some hu] at h
    rcases callsU_ok h with ⟨c, h1, h2, h3⟩ | ⟨a, b, h1⟩
    · exact .inl ⟨c, h1, h2.trans (up_some hu), h3⟩
    · exact .inr ⟨w, a, b, rfl, h1⟩
theorem callsOf_tree {q : Query} (h : q ∈ callsOf v f t) (h' : q ∈ callsOf v' f' t') : t = t' := by
  rcases callsOf_ok h with ⟨c, hc, e, rfl⟩ | ⟨w, a, b, e, rfl⟩ <;> rcases callsOf_ok h' with ⟨d, hd, e', q'⟩ | ⟨w', a', b', e', q'⟩
  · rw [← e, ← e', PkACD.nodeCall_inj hc hd q'.symm]
  · exact absurd q' (node_ne_msg _ _ _ _)
  · exact absurd q' (node_ne_msg _ _ _ _)
  · rw [← (up_some e), ← (up_some e'), (msgQ_inj q').1]
theorem callsOf_site (s : Site) (xs : List Node) (hx : xs.length = (parents s).length) : siteQuery s xs ∉ callsOf v f t := fun h => by
  rcases callsOf_ok h with ⟨c, hc, -, e⟩ | ⟨w, a, b, -, e⟩
  · exact PkACD.node_ne_site hc s xs hx e.symm
  · have e1 := PkACD.queryTag_siteQuery s xs
    rw [e, msgQ, PkACD.queryTag_wotsQuery] at e1
    exact absurd e1 (by decide)
/-- T4. **No input is hashed twice.** -/
theorem callsOf_once (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : (callsOf v f t).Nodup := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu]; exact PkB.search_once v f t
  · rw [callsOf_some hu]; exact once_U _ v _ w
/-- T3. Room for all calls: at most `mTop` message calls and `Tr.hard` node calls. `restU` takes what the lazy phase has left. -/
theorem callsOf_len (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : (callsOf v f t).length ≤ TIMES := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu]; exact (PkB.search_len (ctxOf v t) t.shape t.height (stream f)).trans (PkB.hard_lt t).le
  · rw [callsOf_some hu]
    refine (callsU_len _ v _ w).trans ?_
    have e : ∀ l : Fin 4, (htShape l.val).cap + (htShape l.val).hard ≤ TIMES := by decide +kernel
    unfold WotsLeaf.sub
    split
    · show (ftsShape (posULog w.below)).cap + (ftsShape (posULog w.below)).hard ≤ TIMES
      have h4 : 4 ≤ posULog w.below := Nat.le_add_right _ _
      have h6 := posULog_le w.below
      generalize posULog w.below = u at h4 h6 ⊢
      interval_cases u <;> decide +kernel
    · exact e ⟨w.l.val - 1, by omega⟩
/-- T1. A place depends on earlier answers only. -/
theorem callsOf_dep {n : Nat} (h : ∀ i < n, stream f i = stream f' i) : (callsOf v f t)[n]? = (callsOf v f' t)[n]? := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu, callsOf_none hu]; exact PkB.runS_dep _ h
  · rw [callsOf_some hu, callsOf_some hu]; exact callsU_dep h
/-- T7. **Twin rule**, with the message hash among the calls. -/
theorem chosenA_alone {c : NodeCall} (hk : c.Ok) {j : Nat} {x : VT} (hx : chosenA f c.t c.k c.i = some x) (hc : (callsOf v f c.t)[j]? = some c.q)
    (hv : merkleNodeOf (stream f j) = x.val) : madeOf v c.t c.k c.i x = some (c.n, c.a, c.b) := by
  unfold chosenA at hx
  rcases hu : c.t.up with _ | w
  · rw [callsOf_none hu] at hc; rw [pairA_none hu] at hx
    exact PkB.chosen_alone hk hx hc hv
  · rw [callsOf_some hu] at hc; rw [pairA_some hu] at hx
    have ht := (up_some hu).symm
    exact chosen_aloneU hk ht (by unfold chosenU; rw [← ht]; exact hx) hc hv
/-- T6. Every chosen node is the hash of what lies below it. -/
theorem pairA_good (v : CircuitVals) {h : Hash} {p : VT × VT} (e : pairA f t = some p)
    (hh : ∀ (i : Nat) (q : Query) (c : NodeCall), (callsOf v f t)[i]? = some q → c.Ok → c.q = q → h q = stream f i) : PairGood h (ctxOf v t) t.shape t.height p := by
  rcases hu : t.up with _ | w
  · rw [callsOf_none hu] at hh; rw [pairA_none hu] at e
    exact PkB.pair_good v e fun i q hq => by
      obtain ⟨c, hc, -, e⟩ := PkB.srchCalls_ok hq
      exact hh i q c hq hc e
  · rw [callsOf_some hu] at hh; rw [pairA_some hu] at e
    have g := pairU_good v e hh
    rwa [(up_some hu)] at g
end

/-- The word of a leaf exists exactly when the search below it succeeds. -/
theorem wordU_isSome (l : WotsLeaf) (f : Nat → BitVec 256) : (wordU (skipOK l.l.val) f l).isSome = (pairU (skipOK l.l.val) f l).isSome := by
  rcases h : pairU (skipOK l.l.val) f l with _ | p
  · unfold wordU; rw [h]; rfl
  · have v : CircuitVals := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    have ha := (last_call v h).2
    rw [wordU_eq v h]
    change Option.any _ _ = true at ha
    rcases hd : decodeHWotsTarget l.l.val 0 (f ((callsU (skipOK l.l.val) v f l).length - 1)) with _ | ds
    · rw [hd] at ha; cases ha
    · rfl
/-- It is the answer to the chosen pair, and `skipOK` takes it. -/
theorem wordU_spec {w : WotsLeaf} {f : Nat → BitVec 256} {ds : List Nat} (v : CircuitVals) (h : wordU (skipOK w.l.val) f w = some ds) : skipOK w.l.val ds = true ∧
    ∃ (p : VT × VT) (j : Nat), pairU (skipOK w.l.val) f w = some p ∧ (callsU (skipOK w.l.val) v f w)[j]? = some (msgQ w p.1.val p.2.val) ∧
      decodeHWotsTarget w.l.val 0 (f j) = some ds := by
  rcases hp : pairU (skipOK w.l.val) f w with _ | p
  · unfold wordU at h; rw [hp] at h; cases h
  · obtain ⟨h1, h2⟩ := last_call v hp
    rw [wordU_eq v hp] at h
    change Option.any _ _ = true at h2
    rw [h] at h2
    exact ⟨h2, p, _, rfl, h1, h⟩

end ShrincsGolfCandidate.S2769.Red
