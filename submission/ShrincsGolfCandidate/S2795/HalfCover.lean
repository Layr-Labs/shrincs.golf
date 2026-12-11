import ShrincsGolfCandidate.S2795.HalfHit
import ShrincsGolfCandidate.S2795.FireF4

/-! # Half-known roots: which signatures they need (`HalfCover.lean`)

With 64 round-0 owners, owners `o` and `o + 32` have the same children. A child of an unsigned owner is known from a signature of
this twin, or from its own 16 children in round 2. Without four full groups in round 3, 13 of those 16 were signed. So a half needs
8 twin signatures, or 7 and one such block, or two blocks. -/

namespace ShrincsGolfCandidate.S2795.Half

open ShrincsGolfCandidate.S2795.Fire
open Finset
open scoped Classical

/-- `S` hits every event of `T`. -/
def HS (U : Nat) (S : Set Choice) (T : Finset (Nat × Nat)) : Prop := ∀ s ∈ T, ∃ c ∈ S, ev U s c
/-- The events of `T` exclude each other and have the given probabilities. -/
def Ex (U : Nat) (T : Finset (Nat × Nat)) : Prop := (∀ s ∈ T, okS U s) ∧ ∀ s ∈ T, ∀ s' ∈ T, ∀ c, ev U s c → ev U s' c → s = s'

theorem ev_owner {U r o : Nat} (hr : r ≠ 0) (c : Choice) : ev U (r, o) c ↔ owner U c r = o := by unfold ev; rw [if_neg hr]
theorem ev_twin {U o : Nat} (c : Choice) : ev U (0, o) c ↔ owner U c 0 * 16 + c.leaf 0 = o := Iff.rfl

/-! ### Events -/

/-- Twin signatures for children `a, ..., a + n - 1`, without the one in `X`. -/
def tw (a n : Nat) (X : Finset Nat) : Finset (Nat × Nat) := (range n \ X).image fun y => (0, (a + y + 512) % 1024)
/-- Round-2 owners `Q` below round-1 owners `m` modulo 32. -/
def bl (m : Nat) (Q : Finset Nat) : Finset (Nat × Nat) := Q.image fun z => (2, 16 * m + z)

theorem mem_tw {a n : Nat} {X : Finset Nat} {s} : s ∈ tw a n X ↔ ∃ y, y < n ∧ y ∉ X ∧ s = (0, (a + y + 512) % 1024) := by
  unfold tw; simp only [mem_image, mem_sdiff, mem_range]
  exact ⟨fun ⟨y, h, e⟩ => ⟨y, h.1, h.2, e.symm⟩, fun ⟨y, h1, h2, e⟩ => ⟨y, ⟨h1, h2⟩, e.symm⟩⟩
theorem mem_bl {m : Nat} {Q : Finset Nat} {s} : s ∈ bl m Q ↔ ∃ z ∈ Q, s = (2, 16 * m + z) := by
  unfold bl; simp only [mem_image]; exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩⟩

theorem tw_card {a n : Nat} {X : Finset Nat} (hn : n ≤ 1024) (hX : X ⊆ range n) : (tw a n X).card = n - X.card := by
  unfold tw
  rw [card_image_of_injOn, card_sdiff_of_subset hX, card_range]
  intro y hy z hz h
  simp only [coe_sdiff, coe_range, Set.mem_diff, Set.mem_Iio, Prod.mk.injEq, true_and] at hy hz h
  omega
theorem bl_card (m : Nat) (Q : Finset Nat) : (bl m Q).card = Q.card := by
  unfold bl; exact card_image_of_injective _ fun y z h => by simp only [Prod.mk.injEq, true_and] at h; omega

theorem tw_ex (a n : Nat) (X : Finset Nat) : Ex 64 (tw a n X) := by
  refine ⟨fun s hs => ?_, fun s hs s' hs' c h h' => ?_⟩
  · obtain ⟨y, _, _, rfl⟩ := mem_tw.mp hs; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨y, _, _, rfl⟩ := mem_tw.mp hs; obtain ⟨z, _, _, rfl⟩ := mem_tw.mp hs'
    rw [ev_twin] at h h'; rw [← h, ← h']

theorem two_ex (U m m' : Nat) (Q Q' : Finset Nat) : Ex U (bl m Q ∪ bl m' Q') := by
  have h0 : ∀ s ∈ bl m Q ∪ bl m' Q', s.1 = 2 := fun s hs => by
    rcases mem_union.mp hs with h | h <;> (obtain ⟨z, _, rfl⟩ := mem_bl.mp h; rfl)
  refine ⟨fun s hs => .inr (by rw [h0 s hs]; decide), fun s hs s' hs' c h h' => ?_⟩
  obtain ⟨r, o⟩ := s; obtain ⟨r', o'⟩ := s'
  obtain rfl : r = 2 := h0 _ hs; obtain rfl : r' = 2 := h0 _ hs'
  rw [ev_owner (by decide)] at h h'; rw [← h, ← h']
theorem two_card {m m' : Nat} (h : m ≠ m') {Q Q' : Finset Nat} (hQ : Q ⊆ range 16) (hQ' : Q' ⊆ range 16) : (bl m Q ∪ bl m' Q').card = Q.card + Q'.card := by
  rw [card_union_of_disjoint, bl_card, bl_card]
  refine disjoint_left.mpr fun s hs hs' => ?_
  obtain ⟨y, hy, rfl⟩ := mem_bl.mp hs; obtain ⟨z, hz, e⟩ := mem_bl.mp hs'
  have := mem_range.mp (hQ hy); have := mem_range.mp (hQ' hz)
  simp only [Prod.mk.injEq, true_and] at e
  omega

/-- Seven twins and the block below the eighth child. -/
def one (h x : Nat) (Q : Finset Nat) : Finset (Nat × Nat) := tw (8 * h) 8 {x} ∪ bl ((8 * h + x) % 32) Q

theorem one_ex {h x : Nat} {Q : Finset Nat} (hx : x < 8) (hQ : Q ⊆ range 16) : Ex 64 (one h x Q) := by
  have key : ∀ s ∈ tw (8 * h) 8 {x}, ∀ s' ∈ bl ((8 * h + x) % 32) Q, ∀ c, ev 64 s c → ev 64 s' c → False := fun s hs s' hs' c e e' => by
    obtain ⟨y, hy, hyx, rfl⟩ := mem_tw.mp hs; obtain ⟨z, hz, rfl⟩ := mem_bl.mp hs'
    rw [ev_twin] at e; rw [ev_owner (by decide)] at e'
    have hz := mem_range.mp (hQ hz)
    have hyx : y ≠ x := fun h => hyx (mem_singleton.mpr h)
    have s0 := (step4 64 c (r := 0) (by omega)).1
    have s1 := (dig4 64 c (r := 1) (by omega)).1
    simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1
    omega
  have hb := two_ex 64 ((8 * h + x) % 32) 0 Q ∅
  refine ⟨fun s hs => ?_, fun s hs s' hs' c e e' => ?_⟩
  · rcases mem_union.mp hs with hs | hs
    · exact (tw_ex _ _ _).1 s hs
    · exact hb.1 s (mem_union_left _ hs)
  · rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp hs' with hs' | hs'
    · exact (tw_ex _ _ _).2 s hs s' hs' c e e'
    · exact (key s hs s' hs' c e e').elim
    · exact (key s' hs' s hs c e' e).elim
    · exact hb.2 s (mem_union_left _ hs) s' (mem_union_left _ hs') c e e'

theorem one_disj (h x : Nat) (Q : Finset Nat) : Disjoint (tw (8 * h) 8 {x}) (bl ((8 * h + x) % 32) Q) := disjoint_left.mpr fun s hs hs' => by
  obtain ⟨y, _, _, rfl⟩ := mem_tw.mp hs; obtain ⟨z, _, e⟩ := mem_bl.mp hs'
  simp at e

/-! ### What a half needs -/

/-- One child of an unsigned owner. -/
theorem child_cases {j o x : Nat} {S : Set Choice} (hj : j ≤ 6) (h4 : ¬ F4 (2 ^ j) S) (ho : o < 2 ^ j) (hx : x < 16)
    (hk : known (2 ^ j) {h ∈ S | owner (2 ^ j) h 0 ≠ o} 1 (child 0 o x)) :
    (2 ^ j = 64 ∧ ∃ c ∈ S, ev (2 ^ j) (0, (16 * o + x + 512) % 1024) c) ∨
      ∃ Q ∈ powersetCard 13 (range 16), HS (2 ^ j) S (bl ((16 * o + x) % 32) Q) := by
  have hch : child 0 o x = (16 * o + x) % 512 := by unfold child; rw [roundL_lo (by decide)]; omega
  rw [hch, known_iff _ (by decide)] at hk
  rcases hk with ⟨c, ⟨hc, hne⟩, e⟩ | hk
  · left
    have h1 := step4 (2 ^ j) c (r := 0) (by omega)
    simp only [Nat.zero_add] at h1
    have h2 : owner (2 ^ j) c 0 < 2 ^ j := by rw [owner_zero]; exact Nat.mod_lt _ (by positivity)
    have h3 : 2 ^ j = 64 ∨ 2 ^ j ≤ 32 := by
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact .inl rfl
      · exact .inr (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : j ≤ 5))
    rcases h3 with h3 | h3
    · exact ⟨h3, c, hc, (ev_twin c).mpr (by omega)⟩
    · omega
  · right
    rw [roundL_lo (by decide)] at hk
    have hk' : ∀ z < 16, known (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z) := fun z hz => by
      have := knownRev_mono (T := S) (fun _ h => h.1) _ _ (hk z hz)
      rwa [show child 1 ((16 * o + x) % 512) z = 16 * ((16 * o + x) % 32) + z by unfold child; rw [roundL_lo (by decide)]; omega] at this
    have h3 : (fset (2 ^ j) S 3).card ≤ 3 := by
      by_contra h; exact h4 ⟨3, le_rfl, by decide, by omega⟩
    have hn := full_lt (g := 0) (g' := 0) h3 ((range 16).filter fun z => ¬ opened (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z))
      (fun z => (16 * ((16 * o + x) % 32) + z) % 64) (fun a ha b hb e => by
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb e; omega) (fun z hz => by
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        exact ⟨Nat.mod_lt _ (by decide), full_of le_rfl (by decide) (hk' z (mem_range.mp hz1)) hz2⟩)
    have hs := card_filter_add_card_filter_not (s := range 16) fun z => opened (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z)
    rw [card_range] at hs
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (by omega : 13 ≤ ((range 16).filter fun z => opened (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z)).card)
    refine ⟨Q, mem_powersetCard.mpr ⟨hQ.trans (filter_subset _ _), hQc⟩, fun s hs => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_bl.mp hs
    obtain ⟨c, hc, e⟩ := (mem_filter.mp (hQ hz)).2
    exact ⟨c, hc, (ev_owner (by decide) c).mpr e⟩

/-- The indirect ways to know a half, other than four full groups. -/
def Two (U : Nat) (S : Set Choice) : Prop := ∃ m ∈ range 32, ∃ m' ∈ range 32, m ≠ m' ∧ ∃ Q ∈ powersetCard 13 (range 16), ∃ Q' ∈ powersetCard 13 (range 16),
  HS U S (bl m Q ∪ bl m' Q')
def One (U : Nat) (S : Set Choice) : Prop := ∃ h ∈ range 128, ∃ x ∈ range 8, ∃ Q ∈ powersetCard 13 (range 16), HS U S (one h x Q)

theorem hs_union {U : Nat} {S : Set Choice} {T T' : Finset (Nat × Nat)} (h : HS U S T) (h' : HS U S T') : HS U S (T ∪ T') := fun s hs =>
  (mem_union.mp hs).elim (h s) (h' s)

/-- **A half**: four full groups, two blocks, a block and 7 twin signatures, or 8 twin signatures. -/
theorem half_cases {j o b : Nat} {S : Set Choice} (hj : j ≤ 6) (ho : o < 2 ^ j) (hb : b < 2) (hk : halfKnown (2 ^ j) S o b) :
    (F4 (2 ^ j) S ∨ Two (2 ^ j) S ∨ 2 ^ j = 64 ∧ One (2 ^ j) S) ∨ 2 ^ j = 64 ∧ HS (2 ^ j) S (tw (8 * (2 * o + b)) 8 ∅) := by
  by_cases h4 : F4 (2 ^ j) S
  · exact .inl (.inl h4)
  have hU : 2 ^ j ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have hc := fun x (hx : x < 8) => child_cases hj h4 ho (by omega : 8 * b + x < 16) (hk x hx)
  simp only [show ∀ x, 16 * o + (8 * b + x) = 8 * (2 * o + b) + x from fun x => by omega] at hc
  by_cases ha : ∀ x < 8, 2 ^ j = 64 ∧ ∃ c ∈ S, ev (2 ^ j) (0, (8 * (2 * o + b) + x + 512) % 1024) c
  · refine .inr ⟨(ha 0 (by decide)).1, fun s hs => ?_⟩
    obtain ⟨y, hy, _, rfl⟩ := mem_tw.mp hs
    exact (ha y hy).2
  push Not at ha
  obtain ⟨x, hx, hnx⟩ := ha
  obtain ⟨Q, hQ, hQh⟩ := (hc x hx).resolve_left fun h => h.2.elim fun c h' => hnx h.1 c h'.1 h'.2
  by_cases hb' : ∀ y < 8, y ≠ x → 2 ^ j = 64 ∧ ∃ c ∈ S, ev (2 ^ j) (0, (8 * (2 * o + b) + y + 512) % 1024) c
  · obtain ⟨y, hy, hyx⟩ : ∃ y < 8, y ≠ x := by
      rcases Nat.eq_zero_or_pos x with rfl | h
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by omega⟩
    refine .inl (.inr (.inr ⟨(hb' y hy hyx).1, 2 * o + b, mem_range.mpr (by omega), x, mem_range.mpr hx, Q, hQ, hs_union (fun s hs => ?_) hQh⟩))
    obtain ⟨z, hz, hzx, rfl⟩ := mem_tw.mp hs
    exact (hb' z hz fun h => hzx (mem_singleton.mpr h)).2
  · push Not at hb'
    obtain ⟨y, hy, hyx, hny⟩ := hb'
    obtain ⟨Q', hQ', hQh'⟩ := (hc y hy).resolve_left fun h => h.2.elim fun c h' => hny h.1 c h'.1 h'.2
    exact .inl (.inr (.inl ⟨_, mem_range.mpr (Nat.mod_lt _ (by decide)), _, mem_range.mpr (Nat.mod_lt _ (by decide)), by omega, Q, hQ, Q', hQ', hs_union hQh hQh'⟩))

/-- **A whole root**: an indirect way, or 16 twin signatures. -/
theorem root_cases {j o : Nat} {S : Set Choice} (hj : j ≤ 6) (ho : o < 2 ^ j) (hk : ∀ b < 2, halfKnown (2 ^ j) S o b) :
    (F4 (2 ^ j) S ∨ Two (2 ^ j) S ∨ 2 ^ j = 64 ∧ One (2 ^ j) S) ∨ 2 ^ j = 64 ∧ HS (2 ^ j) S (tw (16 * o) 16 ∅) := by
  rcases half_cases hj ho (by decide) (hk 0 (by decide)) with h | ⟨hU, h0⟩
  · exact .inl h
  rcases half_cases hj ho (by decide) (hk 1 (by decide)) with h | ⟨_, h1⟩
  · exact .inl h
  refine .inr ⟨hU, fun s hs => ?_⟩
  obtain ⟨y, hy, hn, rfl⟩ := mem_tw.mp hs
  by_cases h8 : y < 8
  · exact h0 _ (mem_tw.mpr ⟨y, h8, hn, by rw [show 8 * (2 * o + 0) = 16 * o by omega]⟩)
  · exact h1 _ (mem_tw.mpr ⟨y - 8, by omega, notMem_empty _, by rw [show 8 * (2 * o + 1) + (y - 8) = 16 * o + y by omega]⟩)

/-! ### Four full groups as a list of events -/

/-- The owners that `f4_witness` gives. -/
noncomputable def nd (r : Nat) (A G : Finset Nat) (f : (g : Nat) → g ∈ G → Finset Nat) : Finset (Nat × Nat) :=
  need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅)

/-- They contain 32 events that exclude each other. -/
theorem f4_events (U : Nat) {r : Nat} {A G : Finset Nat} {f : (g : Nat) → g ∈ G → Finset Nat} (hr : r ∈ Icc 3 14) (hA : A ∈ powersetCard 4 (range 64))
    (hf : f ∈ G.pi fun _ => powersetCard 5 (range 8)) (hx : r = 14 → G = ∅) :
    ∃ T : Finset (Nat × Nat), T.card = 32 ∧ Ex U T ∧ (∀ s ∈ T, s.1 ≠ 0) ∧ ∀ S, (∀ s ∈ nd r A G f, opened U S s.1 s.2) → HS U S T := by
  obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq ((Nat.le_add_right 32 G.card).trans
    (need_card r A G (fun g => if hg : g ∈ G then f g hg else ∅) (mem_powersetCard.mp hA).2 fun g hg => by
      have := mem_powersetCard.mp (mem_pi.mp hf g hg); simp only [dif_pos hg]; exact ⟨this.2, this.1⟩))
  have hm : ∀ s ∈ T, (s.1 = r ∧ s.2 % 64 ∉ G) ∨ (s.1 = r + 1 ∧ r < 14 ∧ s.2 / 8 ∈ G) := fun s hs => by
    rcases mem_union.mp (hT hs) with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact .inl ⟨rfl, (mem_filter.mp hp).2⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
      rw [dif_pos hp1] at hp2
      have := mem_range.mp ((mem_powersetCard.mp (mem_pi.mp hf _ hp1)).1 hp2)
      refine .inr ⟨rfl, ?_, by simp only; rwa [show (8 * p.1 + p.2) / 8 = p.1 by omega]⟩
      by_contra h14
      rw [hx (by omega)] at hp1; exact absurd hp1 (notMem_empty _)
  have h3 : ∀ s ∈ T, s.1 ≠ 0 ∧ 2 ≤ s.1 ∧ s.1 ≤ 14 := fun s hs => by rcases hm s hs with h | h <;> omega
  refine ⟨T, hTc, ⟨fun s hs => .inr (h3 s hs).2, fun s hs s' hs' c h1 h2 => ?_⟩, fun s hs => (h3 s hs).1, fun S ho s hs => ?_⟩
  · replace h1 := (ev_owner (h3 s hs).1 c).mp h1
    replace h2 := (ev_owner (h3 s' hs').1 c).mp h2
    have key : ∀ s ∈ T, ∀ s' ∈ T, owner U c s.1 = s.2 → owner U c s'.1 = s'.2 → s.1 = r → s'.1 = r + 1 → False := fun s hs s' hs' h1 h2 h3 h4 => by
      have a := (hm s hs).resolve_right (by omega)
      have b := (hm s' hs').resolve_left (by omega)
      have := (dig3 U c (r := r) (by omega) b.2.1).1
      rw [← h4, h2, ← h3, h1] at this
      exact a.2 (this ▸ b.2.2)
    rcases hm s hs with a | a <;> rcases hm s' hs' with b | b
    · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
    · exact (key s hs s' hs' h1 h2 a.1 b.1).elim
    · exact (key s' hs' s hs h2 h1 b.1 a.1).elim
    · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
  · obtain ⟨c, hc, e⟩ := ho s (hT hs)
    exact ⟨c, hc, (ev_owner (h3 s hs).1 c).mpr e⟩

end ShrincsGolfCandidate.S2795.Half
