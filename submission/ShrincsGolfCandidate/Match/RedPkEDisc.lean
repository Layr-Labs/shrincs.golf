-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-18 by Kasimir for the paired first-layer row and cover test.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.Match.RedPlantSite2
set_option debug.skipKernelTC true

/-!
# What the signatures show (`PkEDisc.lean`)

Package E, D1 and D2 of `BillLaw.lean`. `disclosed_iff`: exact description of the disclosed labels, as in `S2795/RedDisc.lean`. A leaf is disclosed
exactly when the leaf or its sibling has signed (`LeafK`). Published searches show nothing below the nonce nodes.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Bind2 (signedAt)
open ShrincsGolfCandidate.S2795.Red (EdgeK GuardK EdgeSent SubK guardK_end edgeK_top edgeK_up edgeK_leaf edgeK_of_known edgeK_down_step edgeK_down_node
  edgeK_down_leaf guardK_down edgeK_top_pair knownRev_nonempty sib_iff xor_one_lt xor_one_div cap_pos cap_le roundL_pos roundL_le)

/-! ### Positions -/

theorem htLeaf_nat (p : HTPos) : ∀ l < 4, htLeaf l p.nat = p.leafAt l := by
  have := HTPos.lt p
  intro l hl
  interval_cases l <;> simp only [htLeaf, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] <;> omega
theorem nat_inj {p q : HTPos} (h : p.nat = q.nat) : p = q := by
  have e := fun l hl => (htLeaf_nat p l hl).symm.trans ((congrArg _ h).trans (htLeaf_nat q l hl))
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  cases p; cases q
  simp only [HTPos.leafAt] at e0 e1 e2 e3
  simp only [HTPos.mk.injEq]
  exact ⟨Fin.ext e0, Fin.ext e1, Fin.ext e2, Fin.ext e3⟩
theorem posU_nat (p : HTPos) : posU p.nat = p.U := by
  unfold posU HTPos.U posULog; rw [htLeaf_nat p 1 (by decide), htLeaf_nat p 3 (by decide)]; rfl
theorem below_zero (p : HTPos) : (wotsLeafAt 0 p).below = p.nat := by
  have h : htTree 0 p.nat * 2 ^ htHeight 0 + htLeaf 0 p.nat = p.nat := by change p.nat / 2 ^ 9 * 2 ^ 9 + p.nat / 1 % 2 ^ 9 = p.nat; omega
  rw [htLeaf_nat p 0 (by decide)] at h; exact h
theorem htBitOffset_succ : ∀ l < 3, htBitOffset (l + 1) = htBitOffset l + htHeight l := by decide
theorem below_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).below = htTree l p.nat := by
  have h : htTree (l + 1) p.nat * 2 ^ htHeight (l + 1) + htLeaf (l + 1) p.nat = htTree l p.nat := by
    simp only [htTree, htLeaf, htBitOffset_succ l hl]
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [htLeaf_nat p (l + 1) (by omega)] at h; exact h
/-- A leaf is determined by its layer and by what it signs. -/
theorem below_inj {w w' : WotsLeaf} (hl : w.l = w'.l) (h : w.below = w'.below) : w = w' := by
  obtain ⟨l, t, f⟩ := w
  obtain ⟨l', t', f'⟩ := w'
  obtain rfl : l = l' := hl
  have h1 := lt_of_lt_of_le f.isLt (htN_le_pow l.val l.isLt)
  have h2 := lt_of_lt_of_le f'.isLt (htN_le_pow l.val l.isLt)
  have h : t.val * 2 ^ htHeight l.val + f.val = t'.val * 2 ^ htHeight l.val + f'.val := h
  have hp : 0 < 2 ^ htHeight l.val := by positivity
  have e1 : t.val = t'.val := by
    have := congrArg (· / 2 ^ htHeight l.val) h
    simpa only [Nat.mul_comm _ (2 ^ htHeight l.val), Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero] using this
  have e2 : f.val = f'.val := by rw [e1] at h; omega
  rw [Fin.ext e1, Fin.ext e2]

theorem htW_le (l : Nat) : htW l ≤ 55 := by unfold htW; split <;> decide
theorem htL_pos (l : Nat) : 0 < htL l := by unfold htL; split <;> decide
/-- Leaves come in pairs, deep and shallow ones. -/
theorem leaf_pairs : ∀ l < 4, htDeep l % 4 = 0 ∧ htN l % 2 = 0 := by decide

theorem hist_nat (sd : List PairedVerify.Item) (p : HTPos) : hist sd p.nat = signedAt sd p :=
  Set.ext fun _ => ⟨fun ⟨_, e, h⟩ => nat_inj e ▸ h, fun h => ⟨p, rfl, h⟩⟩
theorem hist_mono {a b : List PairedVerify.Item} (h : ∀ y ∈ a, y ∈ b) (pos : Nat) : hist a pos ⊆ hist b pos := fun _ ⟨p, e, hp⟩ => ⟨p, e, h _ hp⟩

/-! ### Depth (as in `PkA.lean`) -/

theorem depth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelDepth u < labelDepth (.inr s) := labelDepth_parent_lt s hu

/-! ### Description -/

/-- Value after `st` steps of chain `ci` of leaf `w`. -/
def ChainK (sw : Words) (w : WotsLeaf) (ci st : Nat) : Prop := ∃ ds, sw w = some ds ∧ PairedVerify.NewRow.width w.l.val ci - 1 - ds.getD ci 0 ≤ st
/-- The leaf or its sibling has signed. -/
def LeafK (sw : Words) (l : Fin 4) (tree : TreeN l.val) (lf : Nat) : Prop := ∃ lf' : Fin (htN l.val), (sw ⟨l, tree, lf'⟩).isSome ∧ lf'.val / 2 = lf / 2

/-- Closed form of `Disclosed`. -/
def DiscK (sd : List PairedVerify.Item) (sw : Words) : Label → Prop
  | .inl (.inl g) => CodeW.View.GuardK (posU g.pos.val) (hist sd g.pos.val) g.owner.val g.leaf.val 0
  | .inl (.inr c) => ChainK sw ⟨c.l, c.tree, c.leaf⟩ c.ci.val 0
  | .inr (.bgsGuard pos ow x st) => CodeW.View.GuardK (posU pos.val) (hist sd pos.val) ow.val x.val (st.val + 1)
  | .inr (.bgsMerge pos r ow x) => CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val (roundL r.val - 1) x.val 0
  | .inr (.bgsEdge pos r ow d i st) => CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (st.val + 1)
  | .inr (.bgsNode pos r ow d i _) => CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val (d.val - 1) i.val 0
  | .inr (.htF l tree lf ci st) => ChainK sw ⟨l, tree, lf⟩ ci.val (st.val + 1)
  | .inr (.htLeaf l tree lf _) => LeafK sw l tree lf.val

variable {sd : List PairedVerify.Item} {sw : Words}

theorem discK_guard (pos : PosN) (ow : Fin 512) (x : Fin 4) : ∀ st hst, DiscK sd sw (guardLabel pos ow x st hst) ↔
    CodeW.View.GuardK (posU pos.val) (hist sd pos.val) ow.val x.val st
  | 0, _ => Iff.rfl
  | _ + 1, _ => Iff.rfl

theorem discK_edge (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) :
    ∀ st hst, DiscK sd sw (edgeLabel pos r ow d i st hst) ↔ CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st
  | _ + 1, _ => Iff.rfl
  | 0, _ => by
    unfold edgeLabel
    split_ifs with hb h14
    · have h1 : d.val = 1 := by have : roundL r.val = 2 := by rw [h14]; rfl
                                omega
      have key : ∀ r' d', r' = 14 → d' = 1 → (CodeW.View.GuardK (posU pos.val) (hist sd pos.val) ow.val i.val 17 ↔
          CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r' ow.val d' i.val 0) := by rintro _ _ rfl rfl; exact CodeW.View.guardK_end
      exact key _ _ h14 h1
    · have h1 : d.val = roundL r.val - 1 := by omega
      change CodeW.View.EdgeK _ _ _ _ (roundL r.val - 1) _ _ ↔ _
      rw [← h1]
    · exact Iff.rfl

theorem edgeEnd_eq (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) :
    edgeLabel pos r ow d i (CodeW.capAt (posU pos.val) ow.val r.val d.val) le_rfl = edgeEnd pos r ow d i := by
  have key : ∀ st hst, 0 < st → ∀ h', edgeLabel pos r ow d i st hst = .inr (.bgsEdge pos r ow d i ⟨st - 1, h'⟩)
    | 0, _, h, _ => absurd h (lt_irrefl 0)
    | _ + 1, _, _, _ => rfl
  exact key _ _ (owner_cap _ _ r d).1 _
theorem discK_edgeEnd (pos r ow d i) : DiscK sd sw (edgeEnd pos r ow d i) ↔
    CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (CodeW.capAt (posU pos.val) ow.val r.val d.val) := by
  rw [← edgeEnd_eq]; exact discK_edge pos r ow d i (CodeW.capAt (posU pos.val) ow.val r.val d.val) le_rfl

theorem discK_chain (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) :
    ∀ st hst, DiscK sd sw (chainLabel l tree lf ci st hst) ↔ ChainK sw ⟨l, tree, lf⟩ ci.val st
  | 0, _ => Iff.rfl
  | _ + 1, _ => Iff.rfl

theorem auth0Site_eq (w : WotsLeaf) (n : Fin (mNonce w.l.val)) : ∃ lf : Fin (htN w.l.val), auth0Site w n = .htLeaf w.l w.tree lf n ∧ lf.val = w.leaf.val ^^^ 1 := by
  have h : w.leaf.val ^^^ 1 < htN w.l.val := by
    have h2 := (leaf_pairs w.l.val w.l.isLt).2
    have := xor_one_lt (n := htN w.l.val / 2) (lt_of_lt_of_eq w.leaf.isLt (by omega))
    omega
  exact ⟨⟨_, h⟩, dif_pos h, rfl⟩

/-- Every sent value is in the description. -/
theorem discK_of_sent {u : Label} (h : Sent sd sw u) : DiscK sd sw u := by
  cases h with
  | edge pos r ow d i st hst h =>
    obtain ⟨c, hc, ho, e, hs⟩ := h
    exact (discK_edge ..).2 (.inl ⟨c, hc, ho, .inr ⟨e, hs.le⟩⟩)
  | guard pos ow x st hst h =>
    obtain ⟨c, hc, ho, e, hs⟩ := h
    exact (discK_guard ..).2 ⟨c, hc, ho, .inl ⟨e, hs.le⟩⟩
  | chain w ci st hst h =>
    obtain ⟨ds, e, hs⟩ := h
    exact (discK_chain ..).2 ⟨ds, e, hs.le⟩
  | sib w n h =>
    obtain ⟨lf, e, hl⟩ := auth0Site_eq w n
    rw [e]; exact ⟨w.leaf, h, by rw [hl, xor_one_div]⟩

/-- The description is closed under hashing. -/
theorem discK_end (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val)) :
    DiscK sd sw (endLabel l tree lf c) ↔ (sw ⟨l, tree, lf⟩).isSome := by
  rw [endLabel, discK_chain]
  exact ⟨fun ⟨_, e, _⟩ => by rw [e]; rfl, fun h => (Option.isSome_iff_exists.1 h).imp fun _ e => ⟨e, Nat.sub_le _ _⟩⟩

theorem discK_step (s : Site) (h : ∀ u ∈ parents s, DiscK sd sw u) : DiscK sd sw (.inr s) := by
  cases s with
  | bgsGuard pos ow x st => exact ((discK_guard ..).1 (h _ (List.mem_singleton_self _))).next st.isLt
  | bgsMerge pos r ow x =>
    have h0 := (discK_edgeEnd ..).1 (h _ List.mem_cons_self)
    have h1 := (discK_edgeEnd ..).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact CodeW.View.edgeK_leaf r.isLt (CodeW.View.edgeK_top (Nat.succ_lt_succ r.isLt) h0 h1)
  | bgsEdge pos r ow d i st => exact ((discK_edge ..).1 (h _ (List.mem_singleton_self _))).later (Nat.le_succ _)
  | bgsNode pos r ow d i hd =>
    have h0 := (discK_edgeEnd ..).1 (h _ List.mem_cons_self)
    have h1 := (discK_edgeEnd ..).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases d with ⟨_ | d, hd'⟩
    · exact absurd rfl hd
    · exact CodeW.View.edgeK_up hd' h0 h1
  | htF l tree lf ci st =>
    obtain ⟨ds, e, hs⟩ := (discK_chain ..).1 (h _ List.mem_cons_self)
    exact ⟨ds, e, hs.trans (Nat.le_succ _)⟩
  | htLeaf l tree lf n => exact ⟨lf, (discK_end ..).1 (h _ (List.mem_map_of_mem (List.mem_finRange 0))), rfl⟩

theorem forall_pair {p : Label → Prop} {a b : Label} (ha : p a) (hb : p b) : ∀ u ∈ [a, b], p u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ha
  · exact hb

theorem edgeK_tops {pos : PosN} {r : Fin 15} {ow : OwnerN pos.val r.val} (k : CodeW.View.known (posU pos.val) (hist sd pos.val) r.val ow.val) :
    ∀ u ∈ [topEdge pos r ow 0, topEdge pos r ow 1], DiscK sd sw u :=
  forall_pair ((discK_edgeEnd ..).2 (CodeW.View.edgeK_of_known r.isLt Nat.two_pos k)) ((discK_edgeEnd ..).2 (CodeW.View.edgeK_of_known r.isLt Nat.one_lt_two k))

theorem chainK_ends {l : Fin 4} {n : Fin (mNonce l.val)} {tree : TreeN l.val} {lf : Fin (htN l.val)} (h : (sw ⟨l, tree, lf⟩).isSome) :
    ∀ u ∈ parents (.htLeaf l tree lf n), DiscK sd sw u := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 h
  intro u hu
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
  exact (discK_chain ..).2 ⟨ds, e, Nat.sub_le _ _⟩

/-- If a step has a known chain value, all its inputs are known. -/
theorem fold_known {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)} {ci : Fin (htL l.val)} {st : Fin (PairedVerify.NewRow.width l.val ci.val - 1)} (h : ChainK sw ⟨l, tree, lf⟩ ci.val st.val) :
    ∀ u ∈ parents (.htF l tree lf ci st), DiscK sd sw u := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact (discK_chain ..).2 h
  · split_ifs at hu with h1
    · cases hu
    · obtain ⟨c, _, rfl⟩ := mem_foldEnds hu
      obtain ⟨ds, e, _⟩ := h
      exact (discK_end ..).2 (by rw [e]; rfl)

/-- Everything in the description is sent or comes from it by one hash. -/
theorem sent_or_step : ∀ u, DiscK sd sw u → Sent sd sw u ∨ ∃ s, u = .inr s ∧ ∀ p ∈ parents s, DiscK sd sw p
  | .inl (.inl g), h => by
    obtain ⟨c, hc, ho, e | e⟩ := h
    · exact .inl (.guard g.pos g.owner g.leaf 0 (Nat.zero_le _) ⟨c, hc, ho, e.1, by omega⟩)
    · omega
  | .inl (.inr c), h => by
    obtain ⟨ds, e, hs⟩ := h
    exact .inl (.chain ⟨c.l, c.tree, c.leaf⟩ c.ci 0 (Nat.zero_le _) ⟨ds, e, Nat.le_zero.1 hs⟩)
  | .inr (.bgsGuard pos ow x st), h => by
    rcases CodeW.View.guardK_down h with h | ⟨hs, h⟩ | h
    · exact .inl (.guard pos ow x (st.val + 1) st.isLt h)
    · refine .inl ?_
      have hn : nOwners (posU pos.val) 14 = 512 := rfl
      have := Sent.edge (sw := sw) pos 14 ⟨ow.val, lt_of_lt_of_eq ow.isLt hn.symm⟩ ⟨1, by decide⟩ ⟨x.val, x.isLt⟩ 0 (Nat.zero_le _) h
      have e : st = ⟨16, by decide⟩ := Fin.ext (by change st.val = 16; omega)
      rw [e]; exact this
    · exact .inr ⟨_, rfl, fun p hp => by rw [List.mem_singleton.1 hp]; exact (discK_guard ..).2 h⟩
  | .inr (.bgsMerge pos r ow x), h => by
    rcases CodeW.View.edgeK_down_leaf r.isLt x.isLt h with h | h
    · refine .inl ?_
      have hL := roundL_pos r.val
      have hr := r.isLt
      have hx : x.val < 2 ^ (roundL r.val - 1 + 1) := by rw [Nat.sub_add_cancel hL]; exact x.isLt
      have := Sent.edge (sw := sw) pos ⟨r.val, by omega⟩ ow ⟨roundL r.val - 1, Nat.sub_lt hL Nat.one_pos⟩ ⟨x.val, hx⟩ 0 (Nat.zero_le _) h
      unfold edgeLabel at this
      rwa [dif_pos (Nat.sub_add_cancel hL), dif_neg (by dsimp only; omega)] at this
    · exact .inr ⟨_, rfl, edgeK_tops h⟩
  | .inr (.bgsEdge pos r ow d i st), h => by
    rcases CodeW.View.edgeK_down_step h with h | h
    · exact .inl (.edge pos r ow d i (st.val + 1) st.isLt h)
    · exact .inr ⟨_, rfl, fun p hp => by rw [List.mem_singleton.1 hp]; exact (discK_edge ..).2 h⟩
  | .inr (.bgsNode pos r ow ⟨0, hd⟩ i hr), _ => absurd rfl hr
  | .inr (.bgsNode pos r ow ⟨d + 1, hd⟩ i hr), h => by
    have h : CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d i.val 0 := h
    by_cases hs : CodeW.View.EdgeSent (posU pos.val) (hist sd pos.val) r.val ow.val d i.val 0
    · refine .inl ?_
      have := Sent.edge (sw := sw) pos r ow ⟨d, by omega⟩ i 0 (Nat.zero_le _) hs
      unfold edgeLabel at this
      rwa [dif_neg (by dsimp only; omega)] at this
    · exact .inr ⟨_, rfl, forall_pair ((discK_edgeEnd ..).2 ((CodeW.View.edgeK_down_node hd (by dsimp only; omega) h).resolve_left hs))
        ((discK_edgeEnd ..).2 ((CodeW.View.edgeK_down_node hd (by dsimp only; omega) h).resolve_left hs))⟩
  | .inr (.htF l tree lf ci st), h => by
    obtain ⟨ds, e, hs⟩ := h
    rcases Nat.eq_or_lt_of_le hs with hs | hs
    · exact .inl (.chain ⟨l, tree, lf⟩ ci (st.val + 1) st.isLt ⟨ds, e, hs⟩)
    · exact .inr ⟨_, rfl, fold_known ⟨ds, e, Nat.lt_succ_iff.1 hs⟩⟩
  | .inr (.htLeaf l tree lf n), h => by
    obtain ⟨lf', hs, e⟩ := h
    by_cases e' : lf' = lf
    · subst e'; exact .inr ⟨_, rfl, chainK_ends hs⟩
    · refine .inl ?_
      obtain ⟨x, hx, hx'⟩ := auth0Site_eq ⟨l, tree, lf'⟩ n
      have : x = lf := Fin.ext (hx'.trans ((sib_iff _ _).2 ⟨e, fun a => e' (Fin.ext a)⟩))
      rw [← this, ← hx]; exact .sib _ n hs

theorem disclosed_of_discK (u : Label) (h : DiscK sd sw u) : Disclosed sd sw u := by
  induction hn : labelDepth u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases sent_or_step u h with h | ⟨s, rfl, hs⟩
    · exact .sent h
    · exact .step s fun p hp => ih _ (hn ▸ depth_parent_lt s hp) p (hs p hp) rfl

/-- **Exact description of the disclosed sites.** -/
theorem disclosed_iff (u : Label) : Disclosed sd sw u ↔ DiscK sd sw u := by
  refine ⟨fun h => ?_, disclosed_of_discK u⟩
  induction h with
  | sent h => exact discK_of_sent h
  | step s _ ih => exact discK_step s ih

/-! ### Use -/

theorem disclosed_edge (pos r ow d i st hst) : Disclosed sd sw (edgeLabel pos r ow d i st hst) ↔
    CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st := (disclosed_iff _).trans (discK_edge ..)
theorem disclosed_edgeEnd (pos r ow d i) : Disclosed sd sw (edgeEnd pos r ow d i) ↔
    CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (CodeW.capAt (posU pos.val) ow.val r.val d.val) := (disclosed_iff _).trans (discK_edgeEnd ..)
theorem disclosed_guard (pos ow x st hst) : Disclosed sd sw (guardLabel pos ow x st hst) ↔
    CodeW.View.GuardK (posU pos.val) (hist sd pos.val) ow.val x.val st := (disclosed_iff _).trans (discK_guard ..)
/-- Chain values of a hypertree leaf: those at or after the one that its word opened. -/
theorem disclosed_chain (l tree lf ci st hst) : Disclosed sd sw (chainLabel l tree lf ci st hst) ↔
    ∃ ds, sw ⟨l, tree, lf⟩ = some ds ∧ PairedVerify.NewRow.width l.val ci.val - 1 - ds.getD ci.val 0 ≤ st := (disclosed_iff _).trans (discK_chain ..)
/-- **A leaf is disclosed exactly when it or its sibling has signed.** -/
theorem disclosed_htLeaf (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) : Disclosed sd sw (.inr (.htLeaf l tree lf n)) ↔ LeafK sw l tree lf.val := disclosed_iff _

theorem hist_pos {pos : Nat} (h : (hist sd pos).Nonempty) : ∃ p : HTPos, p.nat = pos ∧ hist sd pos = signedAt sd p ∧ posU pos = p.U := by
  obtain ⟨_, p, rfl, _⟩ := h
  exact ⟨p, rfl, hist_nat sd p, posU_nat p⟩

theorem halfBad_of_some {pos : Nat} (h : CodeW.View.someHalf (posU pos) (hist sd pos)) : halfEvent sd := by
  have hn : (hist sd pos).Nonempty := by
    obtain ⟨o, _, b, _, h⟩ := h
    exact (CodeW.View.knownRev_nonempty _ _ (h 0 (by decide))).mono fun _ a => a.1
  obtain ⟨p, _, e1, e2⟩ := hist_pos hn
  rw [e1, e2] at h; exact ⟨p, h⟩

theorem edgeK_nonempty {U : Nat} {S : Set CodeW.Paired.Selection} {o b st : Nat} (h : CodeW.View.EdgeK U S 0 o 0 b st) (hb : b < 2) : S.Nonempty := by
  rcases h with ⟨c, hc, _⟩ | h
  · exact ⟨c, hc⟩
  · refine CodeW.View.knownRev_nonempty _ _ (h.2 (8 * b) (by change _ < 16; omega) ?_)
    change 8 * b / 8 = b; omega

/-- D1. The tree below a leaf is published exactly when the leaf has signed. -/
theorem pub_sub (hc : SignedConsistent sd sw) (w : WotsLeaf) : Pub sd sw w.sub ↔ (sw w).isSome := by
  unfold WotsLeaf.sub
  split_ifs with h0
  · have hl : w.l = 0 := Fin.ext h0
    constructor
    · rintro ⟨c, p, hp, hm⟩
      have : wotsLeafAt 0 p = w := below_inj hl.symm ((below_zero p).trans hp)
      rw [← this]; exact hc.ofDigest _ hm 0
    · intro h
      obtain ⟨g, hg, e⟩ := hc.toDigest w h
      exact ⟨g.c, g.pos, by rw [← below_zero, ← hl, ← e], hg⟩
  · have hl := w.l.isLt
    obtain ⟨m, hm⟩ : ∃ m, w.l.val = m + 1 := ⟨w.l.val - 1, by omega⟩
    have hwl : w.l = ⟨m + 1, by omega⟩ := Fin.ext hm
    have hb : ∀ p : HTPos, (wotsLeafAt w.l p).below = htTree (w.l.val - 1) p.nat := fun p => by
      rw [hm, Nat.add_sub_cancel, hwl]; exact below_succ p (by omega)
    constructor
    · rintro (h | ⟨lf, hs⟩)
      · have := congrArg Fin.val h; change w.l.val - 1 = 3 at this; omega
      · obtain ⟨g, hg, e⟩ := hc.toDigest _ hs
        have e1 : w.below = htTree (w.l.val - 1) g.pos.nat := congrArg (fun x : WotsLeaf => x.tree.val) e
        have : wotsLeafAt w.l g.pos = w := below_inj rfl ((hb _).trans e1.symm)
        rw [← this]; exact hc.ofDigest g hg w.l
    · intro h
      obtain ⟨g, hg, e⟩ := hc.toDigest w h
      have hs := hc.ofDigest g hg ⟨w.l.val - 1, by omega⟩
      have e1 : w.below = htTree (w.l.val - 1) g.pos.nat := by rw [← hb, ← e]
      refine .inr ⟨⟨_, leafAt_lt g.pos (l := w.l.val - 1) (by omega)⟩, ?_⟩
      have key : ∀ t : TreeN (w.l.val - 1), t.val = htTree (w.l.val - 1) g.pos.nat →
          (sw ⟨⟨w.l.val - 1, by omega⟩, t, ⟨_, leafAt_lt g.pos (l := w.l.val - 1) (by omega)⟩⟩).isSome := fun t ht => by
        rw [show t = ⟨htTree (w.l.val - 1) g.pos.nat, htTree_lt (by omega) (HTPos.nat_lt g.pos)⟩ from Fin.ext ht]; exact hs
      exact key _ e1

/-- Even at height one, neither child of an unpublished HT pair
has a disclosed nonce output. -/
theorem unpublished_leaf {l : Fin 4} {tree : TreeN l.val} (ht : ¬ Pub sd sw (.ht l tree))
    (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) :
    ¬ Disclosed sd sw (.inr (.htLeaf l tree lf n)) := by
  intro hd
  obtain ⟨lf', hs, _⟩ := (disclosed_htLeaf ..).mp hd
  exact ht (.inr ⟨lf',hs⟩)

/-- Disclosing the sibling bank does not disclose its absorbing ends. -/
theorem hidden_ends {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)}
    (hu : sw ⟨l,tree,lf⟩ = none) (n : Fin (mNonce l.val)) :
    ∀ a ∈ parents (.htLeaf l tree lf n), ¬ Disclosed sd sw a := by
  intro a ha hd
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  have he := (discK_end ..).mp ((disclosed_iff _).mp hd)
  rw [hu] at he
  cases he

theorem inputs_cases {t : STree} {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u) :
    ∃ (pos : PosN) (_ : t = .fts pos) (hi : i < 8 * posU pos.val),
      k = 0 ∧ u = STree.eighth pos i hi := by
  cases t with
  | ht => cases hu
  | fts pos =>
    simp only [STree.inputs] at hu
    split at hu
    · rename_i h
      exact ⟨pos, rfl, h.2, h.1, (Option.some.inj hu).symm⟩
    · cases hu

theorem eighth_nonempty {U : Nat} {S : Set CodeW.Paired.Selection} {o b st : Nat}
    (h : CodeW.View.EdgeK U S 0 o 3 b st) (hb : b < 16) : S.Nonempty := by
  rcases h with ⟨c, hc, _⟩ | h
  · exact ⟨c,hc⟩
  · exact CodeW.View.knownRev_nonempty _ _ (h.2 b hb (Nat.div_one _))

theorem low_hidden {t : STree} (ht : ¬ Pub sd sw t) {k i : Nat} {u : Label × Label}
    (hu : t.inputs k i = some u) : ¬ Disclosed sd sw u.1 ∧ ¬ Disclosed sd sw u.2 := by
  obtain ⟨pos,rfl,hi,rfl,rfl⟩ := inputs_cases hu
  exact ⟨fun h => ht (eighth_nonempty ((disclosed_edgeEnd ..).mp h)
      (by change 2*(i%8) < 16; omega)),
    fun h => ht (eighth_nonempty ((disclosed_edgeEnd ..).mp h)
      (by change 2*(i%8)+1 < 16; omega))⟩

/-- An asymmetry of the selected root inputs is charged to HalfBad.
This claim is specific to the root, not to the depth-two inputs. -/
theorem low_half (pos : PosN) (o : OwnerN pos.val 0)
    (h : ¬ (CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) 0 o.val 0 0 (cap 0 0) ↔
      CodeW.View.EdgeK (posU pos.val) (hist sd pos.val) 0 o.val 0 1 (cap 0 0))) : halfEvent sd := by
  by_contra hH
  exact h ⟨fun x => (CodeW.View.edgeK_top_pair o.isLt Nat.two_pos Nat.one_lt_two x).resolve_right
      fun a => hH (halfBad_of_some a),
    fun x => (CodeW.View.edgeK_top_pair o.isLt Nat.one_lt_two Nat.two_pos x).resolve_right
      fun a => hH (halfBad_of_some a)⟩

/-- Only a previously signed digit 17 can disclose a field start. -/
theorem guard_start_iff (g : GuardSeed) :
    Disclosed sd sw (.inl (.inl g)) ↔ ∃ c ∈ hist sd g.pos.val,
      CodeW.View.owner (posU g.pos.val) c 14 = g.owner.val ∧ c.leaf 14 = g.leaf.val ∧ c.digit 14 2 = 17 := by
  rw [disclosed_iff]
  exact CodeW.View.guardK_start_iff

/-- Each qualifying signature contributes at most one point. Repeated
signatures at a point cannot consume another dimension of the field. -/
def reveals (sd : List PairedVerify.Item) (p : PosN) : List PairedVerify.Item :=
  sd.filter fun a => a.pos.nat == p.val && a.c.digit 14 2 == 17

def guardPoints (sd : List PairedVerify.Item) (p : PosN) : Finset Nat :=
  ((reveals sd p).map fun a => 4 * CodeW.View.owner (posU p.val) a.c 14 + a.c.leaf 14).toFinset

theorem point_iff (g : GuardSeed) :
    Disclosed sd sw (.inl (.inl g)) ↔ g.idx ∈ guardPoints sd g.pos := by
  rw [guard_start_iff, guardPoints, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c,⟨p,hp,ha⟩,ho,hl,hd⟩
    exact ⟨⟨p,c⟩, List.mem_filter.mpr ⟨ha, by simp [hp,hd]⟩, by simp [ho,hl,GuardSeed.idx]⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨hs,hp⟩ := List.mem_filter.mp ha
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hl : a.c.leaf 14 < 4 := choice_leaf_lt a.ch (by decide : 14 < 15)
    have hg := g.leaf.isLt
    unfold GuardSeed.idx at he
    exact ⟨a.c,⟨a.pos,hp.1,hs⟩, by omega, by omega, hp.2⟩

theorem points_le (sd : List PairedVerify.Item) (p : PosN) :
    (guardPoints sd p).card ≤ (reveals sd p).length := by
  unfold guardPoints
  exact (List.toFinset_card_le _).trans (by rw [List.length_map])

theorem point_signed {p : PosN} (h : (guardPoints sd p).Nonempty) :
    ∃ a ∈ sd, a.pos.nat = p.val ∧ a.c.digit 14 2 = 17 := by
  obtain ⟨i,hi⟩ := h
  rw [guardPoints, List.mem_toFinset, List.mem_map] at hi
  obtain ⟨a,ha,-⟩ := hi
  obtain ⟨ha,e⟩ := List.mem_filter.mp ha
  exact ⟨a,ha, by simpa only [Bool.and_eq_true, beq_iff_eq] using e⟩

theorem points_lt {p : PosN} (h : (reveals sd p).length < 125) :
    (guardPoints sd p).card < 125 := (points_le sd p).trans_lt h

end ShrincsGolfCandidate.S2769.Red.PkE

namespace ShrincsGolfCandidate.S2769.Red

/-- At an ordinary site the label reads just its own raw answer. -/
theorem label_plain (v : CircuitVals) {s : Site} (hp : s.shared = false) :
    labelNode v (.inr s) = siteRed s (v.av s) := by
  simp [labelNode, siteValue, Site.sources, Site.virtual, hp]

theorem Seen.label {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) {u : Label} (hu : Disclosed sd sw u) :
    labelNode w.vals u = labelNode w0.vals u := by
  rcases u with (g | c) | s
  · exact congrArg seedNode (h.gs g hu)
  · exact h.fe c hu
  · cases hp : s.shared with
    | true => exact h.merge s hp hu
    | false =>
      rw [label_plain _ hp, label_plain _ hp]
      exact congrArg (siteRed s) (h.av s ⟨hu, by simp [Site.virtual, hp], .inl hp⟩)

theorem Seen.open_raw {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) {s : Site} (hv : s.virtual = false) (ho : InOpen sd sw s) :
    w.av s = w0.av s :=
  h.av s ⟨.step s ho, hv, .inr ho⟩

/-- Agreement after more signatures also covers all earlier observations. -/
theorem Seen.restrict {sd sd' : List PairedVerify.Item} {sw sw' : Words} {w0 w : Plant}
    (h : Seen sd' sw' w0 w) (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ f ds, sw f = some ds → sw' f = some ds) :
    Seen sd sw w0 w := by
  have pub : ∀ t, Pub sd sw t → Pub sd' sw' t := by
    intro t ht
    cases t with
    | ht l tree =>
      rcases ht with e | ⟨lf, hs⟩
      · exact .inl e
      · obtain ⟨ds,e⟩ := Option.isSome_iff_exists.mp hs
        exact .inr ⟨lf,Option.isSome_iff_exists.mpr ⟨ds, hw _ _ e⟩⟩
    | fts p => exact Set.Nonempty.mono (PkE.hist_mono hd p.val) ht
  refine ⟨fun g hg => h.gs g (disclosed_mono hd hw hg),
    fun c hc => h.fe c (disclosed_mono hd hw hc),
    fun s hs => h.av s (rawVisible_mono hd hw hs),
    fun s hs ho => h.merge s hs (disclosed_mono hd hw ho),
    fun l t hp => h.sr l t (pub _ hp), fun l t hp => h.leaves l t (pub _ hp),
    ?_, h.rt, h.top, h.al, fun l t hp => h.htPair l t (pub _ hp),
    fun f hf => h.offers f (by
      obtain ⟨ds,e⟩ := Option.isSome_iff_exists.mp hf
      exact Option.isSome_iff_exists.mpr ⟨ds,hw _ _ e⟩),
    fun ds ws hd' hw' => h.records ds ws (fun g hg => hd _ (hd' g hg))
      (fun f z hz => hw _ _ (hw' f z hz))⟩
  intro p hp
  obtain ⟨e1,e2,e3⟩ := h.fts p (pub _ hp)
  exact ⟨e1,e2, fun o d i st ho hd' hi hs he =>
    e3 o d i st ho hd' hi hs (CodeW.View.EdgeK.mono (PkE.hist_mono hd _) he)⟩

/-- A hidden output rules out opening the common input pair at any lane. -/
theorem group_closed (sd : List PairedVerify.Item) (sw : Words) (g : MergeGroup) (i : Fin 8)
    (hi : ¬ Disclosed sd sw (.inr (g.site i))) (j : Fin 8) :
    ¬ RawVisible sd sw (g.site j) := by
  rintro ⟨_, _, hp | ho⟩
  · simp [g.shared_site] at hp
  · apply hi
    apply Disclosed.step
    rw [g.parents_eq i j]
    exact ho

end ShrincsGolfCandidate.S2769.Red
