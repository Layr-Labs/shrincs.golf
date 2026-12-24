-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantSite1
import ShrincsGolfCandidate.S2795.RedFrame
set_option debug.skipKernelTC true

/-!
# Package A: carry shift, depth and addresses of the sites (`PkA.lean`)

The five statements left open in `PlantSite.lean`, with the same names, in the namespace `PkACD`. Copies of `S2795/RedOverWots.lean`, `RedCircuit.lean` and
`RedFrame.lean` at the new numbers. `decode_shiftAns` is stated for `shiftRaw`, which is what `shiftAns` applies.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkACD

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795 (KIND_BGS_GUARD KIND_BGS_LEAF KIND_F_HT KIND_WOTS_LEAF)
open ShrincsGolfCandidate.S2795.Wire (wireCircuit wireF wireWotsLeaf wireBgsGuard wireBgsMerge wireBgsNode bgsWord1 bgsWord1_lt bgsWord1_inj wireCircuit_inj)
open ShrincsGolfCandidate.S2795.Red (toNat_extract putT putT_lt putT_putT putT_mod putT_digit Addr wireCircuit_addr)

/-! ### Numbers -/

private theorem roundL_le (r : Nat) : roundL r ≤ 4 := by unfold roundL; split_ifs <;> decide
private theorem cap_le : ∀ {r : Nat}, r < 15 → ∀ {d : Nat}, d < roundL r → cap r d ≤ 12 := by decide

theorem htN_le (l : Nat) : htN l ≤ 992 := by unfold htN; split <;> decide
theorem htL_le (l : Nat) : htL l ≤ 22 := by unfold htL; split <;> decide
theorem htW_le (l : Nat) : htW l ≤ 55 := by unfold htW; split <;> decide
theorem htTreeBits_le (l : Nat) : htTreeBits l ≤ 28 := by unfold htTreeBits; split <;> decide
theorem tree_lt (l : Nat) (t : TreeN l) : t.val < 2 ^ 64 :=
  lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) ((htTreeBits_le l).trans (by decide)))
theorem pow_lt_4096 {x k : Nat} (h : x < 2 ^ k) (hk : k ≤ 11) : x < 4096 := lt_of_lt_of_le h ((Nat.pow_le_pow_right (by decide) hk).trans (by decide))
theorem owner_lt {pos r : Nat} (o : OwnerN pos r) : o.val < 2 ^ 16 := lt_of_lt_of_le o.isLt ((nOwners_posU_le pos r).trans (by decide))
theorem w1_inj {p q : PosN} {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (h : bgsWord1 p.val 0 a = bgsWord1 q.val 0 b) : p = q ∧ a = b := by
  have e := bgsWord1_inj (p.isLt.trans (by decide)) (q.isLt.trans (by decide)) (by decide) (by decide) ha hb h
  exact ⟨Fin.ext e.1, e.2.2⟩

/-! ### Swapping two carries -/

theorem nums : ∀ l : Fin 4, 0 < N_HTX l.val ∧ 0 < htCarryT l.val ∧ K_HIT_144 * htCarryT l.val * N_HTX l.val ≤ 2 ^ 144 := by decide +kernel

theorem hWotsX_eq (y : BitVec 256) : hWotsX y = y.toNat % 2 ^ 144 := by unfold hWotsX; rw [toNat_extract]; simp
theorem swapC_lt (l c t : Nat) (ht : t < htCarryT l) : swapC l c t < htCarryT l := by
  unfold swapC; split_ifs with h
  · rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · exact ht
theorem swapC_swapC (l c t : Nat) : swapC l c (swapC l c t) = t := by
  unfold swapC; split_ifs
  · exact congrFun (congrArg DFunLike.coe (Equiv.swap_mul_self 0 c)) t
  · rfl

section
variable (l : Fin 4) (c : Nat)

theorem shiftRaw_fields (y : BitVec 256) (h : hWotsX y < K_HIT_144 * htCarryT l.val * N_HTX l.val) :
    hWotsX (shiftRaw l.val c y) = putT (N_HTX l.val) (htCarryT l.val) (swapC l.val c) (hWotsX y) ∧
      (shiftRaw l.val c y).toNat / 2 ^ 144 = y.toNat / 2 ^ 144 := by
  obtain ⟨h1, h2, h3⟩ := nums l
  have hp := lt_of_lt_of_le ((putT_lt h1 h2 (swapC_lt l.val c) K_HIT_144 (hWotsX y)).2 h) h3
  have hy := y.isLt
  rw [hWotsX_eq (shiftRaw l.val c y), shiftRaw, if_pos h, BitVec.toNat_ofNat]
  generalize putT (N_HTX l.val) (htCarryT l.val) (swapC l.val c) (hWotsX y) = z at *
  generalize y.toNat = n at *
  omega

theorem shiftRaw_shiftRaw (y : BitVec 256) : shiftRaw l.val c (shiftRaw l.val c y) = y := by
  obtain ⟨h1, h2, h3⟩ := nums l
  by_cases h : hWotsX y < K_HIT_144 * htCarryT l.val * N_HTX l.val
  · obtain ⟨e1, e2⟩ := shiftRaw_fields l c y h
    have h' : hWotsX (shiftRaw l.val c y) < K_HIT_144 * htCarryT l.val * N_HTX l.val := by
      rw [e1]; exact (putT_lt h1 h2 (swapC_lt l.val c) _ _).2 h
    obtain ⟨e3, e4⟩ := shiftRaw_fields l c _ h'
    rw [e1, putT_putT h1 h2 (swapC_lt l.val c) (swapC_swapC l.val c), hWotsX_eq, hWotsX_eq] at e3
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Nat.div_add_mod (BitVec.toNat (shiftRaw l.val c (shiftRaw l.val c y))) (2 ^ 144), e3, e4, e2, Nat.div_add_mod]
  · have e : shiftRaw l.val c y = y := if_neg h
    rw [e, e]

variable {c}
/-- `decode_shiftAns`: a shifted answer has the carry `c` if the answer has the carry 0, with the same word. -/
theorem decode_shiftRaw (hc : c < htCarryT l.val) (y : BitVec 256) : decodeHWotsTarget l.val c (shiftRaw l.val c y) = decodeHWotsTarget l.val 0 y := by
  obtain ⟨h1, h2, h3⟩ := nums l
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  by_cases h : hWotsX y < K_HIT_144 * htCarryT l.val * N_HTX l.val
  · obtain ⟨e1, -⟩ := shiftRaw_fields l c y h
    rw [e1, if_pos ((putT_lt h1 h2 (swapC_lt l.val c) _ _).2 h), if_pos h]
    dsimp only
    rw [putT_mod h1, putT_digit h1 h2 (swapC_lt l.val c)]
    have e : swapC l.val c (hWotsX y / N_HTX l.val % htCarryT l.val) = c ↔ hWotsX y / N_HTX l.val % htCarryT l.val = 0 := by
      unfold swapC; rw [if_pos hc]
      exact ⟨fun h => by rw [← Equiv.swap_apply_left 0 c] at h; exact (Equiv.swap 0 c).injective h, fun h => by rw [h, Equiv.swap_apply_left]⟩
    simp only [e]
  · have e : shiftRaw l.val c y = y := if_neg h
    rw [e, if_neg h]
end

theorem offer_shiftRaw (c : Nat) (hc : c < htCarryT 0) (y : BitVec 256) :
    HT0.offer c (shiftRaw 0 c y) = HT0.offer 0 y := by
  have h1 : 0 < N_HTX 0 := by decide
  have h2 : 0 < htCarryT 0 := by decide
  unfold HT0.offer
  by_cases h : hWotsX y < K_HIT_144 * htCarryT 0 * N_HTX 0
  · have e1 : hWotsX (shiftRaw 0 c y) =
        putT (N_HTX 0) (htCarryT 0) (swapC 0 c) (hWotsX y) :=
      (shiftRaw_fields (0 : Fin 4) c y h).1
    have e : swapC 0 c (hWotsX y / N_HTX 0 % htCarryT 0) = c ↔
        hWotsX y / N_HTX 0 % htCarryT 0 = 0 := by
      unfold swapC; rw [if_pos hc]
      exact ⟨fun h => by rw [← Equiv.swap_apply_left 0 c] at h; exact (Equiv.swap 0 c).injective h,
        fun h => by rw [h, Equiv.swap_apply_left]⟩
    have hr : HT0.inRange (shiftRaw 0 c y) := by
      unfold HT0.inRange
      rw [e1]
      exact (putT_lt h1 h2 (swapC_lt 0 c) _ _).2 h
    have hc' : HT0.carry (shiftRaw 0 c y) = c ↔ HT0.carry y = 0 := by
      unfold HT0.carry
      rw [e1, putT_digit h1 h2 (swapC_lt 0 c)]
      exact e
    have he : HT0.rank (shiftRaw 0 c y) = HT0.rank y := by
      unfold HT0.rank
      rw [e1, putT_mod h1]
    have hy : HT0.inRange y := h
    simp only [hr,hy,true_and,hc',he]
  · have e : shiftRaw 0 c y = y := if_neg h
    have hy : ¬HT0.inRange y := h
    simp only [e,hy,false_and,if_false]

/-! ### Depth -/

theorem labelDepth_edgeEnd (pos r owner d idx) : labelDepth (edgeEnd pos r owner d idx) < (14 - r.val) * 100 + 22 + (3 - d.val) * 18 + 16 := by
  have := (owner_cap (posU pos.val) owner.val r d).2
  simp only [edgeEnd, labelDepth]; omega

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) : labelDepth u < labelDepth (.inr s) := by
  cases s with
  | bgsGuard pos ow lf st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨_ | k, hk⟩ <;> simp [guardLabel, labelDepth]
  | bgsMerge pos r ow lf =>
    have hr := r.isLt
    simp only [parents, topEdge, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    all_goals
      refine lt_of_lt_of_le (labelDepth_edgeEnd _ _ _ _ _) ?_
      simp only [labelDepth]; omega
  | bgsEdge pos r ow d idx st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨_ | k, hk⟩
    · have hd := d.isLt; have hl := roundL_le r.val
      simp only [edgeLabel]
      split_ifs with hb h14 <;> simp only [labelDepth] <;> (try split_ifs) <;> omega
    · simp only [edgeLabel, labelDepth]; omega
  | bgsNode pos r ow d idx hr =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact labelDepth_edgeEnd _ _ _ _ _
  | htF l tr lf ci st =>
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases st with ⟨_ | k, hk⟩
      · simp only [chainLabel, labelDepth]; omega
      · simp only [chainLabel, labelDepth]; omega
    · split_ifs at hu with h1
      · cases hu
      · obtain ⟨c, hc, rfl⟩ := mem_foldEnds hu
        exact (labelDepth_end l tr lf c).trans_lt (by simp only [labelDepth]; omega)
  | htLeaf l tr lf _ =>
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hu
    refine (labelDepth_end ..).trans_lt ?_
    have := foldShape l
    simp only [labelDepth]
    omega

theorem labelDepth_le (s : Site) : labelDepth (.inr s) ≤ 2000 := by
  cases s with
  | bgsGuard _ _ _ st => have := st.isLt; simp only [labelDepth]; omega
  | bgsMerge _ r _ _ => simp only [labelDepth]; split_ifs <;> omega
  | bgsEdge p r o d _ st => have := st.isLt; have := (owner_cap (posU p.val) o.val r d).2; simp only [labelDepth]; omega
  | bgsNode => simp only [labelDepth]; omega
  | htF l _ _ ci st => have := st.isLt; have := width_le l ci; have := htL_le l; simp only [labelDepth]; omega
  | htLeaf => simp only [labelDepth]; omega

/-! ### Addresses -/

/-- Number of inputs. An absorbing step also takes one or two ends. -/
def arity : Site → Nat
  | .bgsGuard .. | .bgsEdge .. => 1
  | .htF l _ _ ci st => if ci.val < (PairedVerify.row l.val).plain then 1 else if (PairedVerify.row l).pad ((PairedVerify.row l).ix ci st) then 2 else 3
  | .bgsMerge .. | .bgsNode .. => 2
  | .htLeaf .. => 3
theorem parents_length (s : Site) : (parents s).length = arity s := by
  cases s with
  | htF l _ _ ci st => simp only [parents, foldEnds, arity]; split_ifs <;> rfl
  | htLeaf => simp [parents, arity]
  | _ => rfl

def siteAddr : Site → Addr
  | .bgsGuard pos owner leaf step => ⟨KIND_BGS_GUARD, 14, bgsWord1 pos.val 0 owner.val, leaf.val, 2, step.val⟩
  | .bgsMerge pos r owner leaf => ⟨KIND_BGS_LEAF, r.val, bgsWord1 pos.val 0 owner.val, leaf.val, 0, 0⟩
  | .bgsEdge pos r owner d idx step => ⟨KIND_BGS_GUARD, r.val, bgsWord1 pos.val 0 owner.val, idx.val, d.val, step.val⟩
  | .bgsNode pos r owner d idx _ => ⟨KIND_BGS_NODE, r.val, bgsWord1 pos.val 0 owner.val, idx.val, d.val, 0⟩
  | .htF l tree leaf ci step => ⟨KIND_F_HT, l.val, tree.val, leaf.val, ci.val, step.val⟩
  | .htLeaf l tree leaf n => ⟨KIND_WOTS_LEAF, l.val, tree.val, leaf.val, 0, n.val⟩
def siteBlocks : Site → Nat
  | _ => 1

theorem siteBlocks_pos (s : Site) : 1 ≤ siteBlocks s := by cases s <;> exact Nat.le_of_ble_eq_true rfl
theorem arity_le (s : Site) : arity s ≤ 22 := by
  cases s <;> simp only [arity] <;> (try split_ifs) <;> omega
theorem arity_fits (s : Site) : 2 + 2 * arity s ≤ 8 * siteBlocks s := by
  cases s <;> simp only [arity, siteBlocks] <;> (try split_ifs) <;> omega

theorem siteQuery_eq (s : Site) (xs : List Node) (hx : xs.length = arity s) : siteQuery s xs =
    wireCircuit (siteBlocks s) (siteBlocks_pos s) (siteAddr s).kind (siteAddr s).layer (siteAddr s).w1 (siteAddr s).i1 (siteAddr s).i2
      (siteAddr s).step xs := by
  cases s
  case htLeaf | htF => rfl
  case bgsGuard | bgsEdge => obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hx; rfl
  all_goals obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hx; rfl

theorem siteAddr_ok (s : Site) : (siteAddr s).Ok := by
  cases s with
  | bgsGuard pos ow lf st => exact ⟨Nat.le_of_ble_eq_true rfl, (by decide : 14 < 16), bgsWord1_lt _ _ _, lf.isLt.trans (by decide), (by decide : 2 < 32), st.isLt.trans (by decide)⟩
  | bgsMerge pos r ow lf =>
    exact ⟨Nat.le_of_ble_eq_true rfl, r.isLt.trans (by decide), bgsWord1_lt _ _ _, pow_lt_4096 lf.isLt ((roundL_le _).trans (by decide)), (by decide : 0 < 32), (by decide : 0 < 128)⟩
  | bgsEdge pos r ow d idx st =>
    have h1 := roundL_le r.val; have h2 := d.isLt; have h3 := (owner_cap (posU pos.val) ow.val r d).2; have h4 := st.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, r.isLt.trans (by decide), bgsWord1_lt _ _ _, pow_lt_4096 idx.isLt (by omega), (by omega : d.val < 32), (by omega : st.val < 128)⟩
  | bgsNode pos r ow d idx hr =>
    have h1 := roundL_le r.val; have h2 := d.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, r.isLt.trans (by decide), bgsWord1_lt _ _ _, pow_lt_4096 idx.isLt (by omega), (by omega : d.val < 32), (by decide : 0 < 128)⟩
  | htF l tr lf ci st =>
    have h1 := htN_le l.val; have h2 := lf.isLt; have h3 := htL_le l.val; have h4 := ci.isLt; have h5 := width_le l ci; have h6 := st.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, l.isLt.trans (by decide), tree_lt _ tr, (by omega : lf.val < 4096), (by omega : ci.val < 32), (by omega : st.val < 128)⟩
  | htLeaf l tr lf n =>
    have h1 := htN_le l.val; have h2 := lf.isLt
    exact ⟨Nat.le_of_ble_eq_true rfl, l.isLt.trans (by decide), tree_lt _ tr, (by omega : lf.val < 4096), (by decide : 0 < 32), n.isLt.trans (mNonce_lt _ l.isLt)⟩

/-- Different sites have different addresses. -/
theorem siteAddr_inj {s t : Site} (h : siteAddr s = siteAddr t) : s = t := by
  cases s <;> cases t <;> simp only [siteAddr, Addr.mk.injEq] at h <;> first | exact absurd h.1 (by decide) | skip
  case bgsGuard.bgsGuard p o x s p' o' x' s' =>
    obtain ⟨_, _, hw, hx, _, hs⟩ := h
    obtain ⟨rfl, ho⟩ := w1_inj (o.isLt.trans (by decide)) (o'.isLt.trans (by decide)) hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hx; obtain rfl := Fin.ext hs; rfl
  case bgsGuard.bgsEdge p o x s p' r o' d i s' =>
    have hd := d.isLt
    have : roundL r.val = 2 := by rw [← h.2.1]; rfl
    omega
  case bgsEdge.bgsGuard p' r o' d i s' p o x s =>
    have hd := d.isLt
    have : roundL r.val = 2 := by rw [h.2.1]; rfl
    omega
  case bgsMerge.bgsMerge p r o x p' r' o' x' =>
    obtain ⟨_, hr, hw, hx, _⟩ := h
    obtain rfl := Fin.ext hr
    obtain ⟨rfl, ho⟩ := w1_inj (owner_lt o) (owner_lt o') hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hx; rfl
  case bgsEdge.bgsEdge p r o d i s p' r' o' d' i' s' =>
    obtain ⟨_, hr, hw, hi, hd, hs⟩ := h
    obtain rfl := Fin.ext hr
    obtain ⟨rfl, ho⟩ := w1_inj (owner_lt o) (owner_lt o') hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hi; obtain rfl := Fin.ext hs; rfl
  case bgsNode.bgsNode p r o d i _ p' r' o' d' i' _ =>
    obtain ⟨_, hr, hw, hi, hd, _⟩ := h
    obtain rfl := Fin.ext hr
    obtain ⟨rfl, ho⟩ := w1_inj (owner_lt o) (owner_lt o') hw
    obtain rfl := Fin.ext ho; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hi; rfl
  case htF.htF l t x c s l' t' x' c' s' =>
    obtain ⟨_, hl, ht, hx, hc, hs⟩ := h
    obtain rfl := Fin.ext hl
    obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hx; obtain rfl := Fin.ext hc; obtain rfl := Fin.ext hs; rfl
  case htLeaf.htLeaf l t x n l' t' x' n' =>
    obtain ⟨_, hl, ht, hx, _, hn⟩ := h
    obtain rfl := Fin.ext hl
    obtain rfl := Fin.ext ht; obtain rfl := Fin.ext hx; obtain rfl := Fin.ext hn; rfl

theorem siteQuery_inj {s t : Site} {xs ys : List Node} (hx : xs.length = (parents s).length) (hy : ys.length = (parents t).length)
    (h : siteQuery s xs = siteQuery t ys) : s = t ∧ xs = ys := by
  rw [parents_length] at hx hy
  rw [siteQuery_eq s xs hx, siteQuery_eq t ys hy] at h
  have hs := siteAddr_ok s; have ht := siteAddr_ok t
  obtain rfl := siteAddr_inj (wireCircuit_addr hs ht h)
  have := arity_le s
  exact ⟨rfl, (wireCircuit_inj (hs.kind.trans (by decide)) (hs.kind.trans (by decide)) hs.layer hs.layer hs.w1 hs.w1 hs.i1 hs.i1 hs.i2 hs.i2
    hs.step hs.step (hx.trans hy.symm) (by omega) (by rw [hx]; exact arity_fits s) h).2.2.2.2.2.2.2⟩

end ShrincsGolfCandidate.S2769.Red.PkACD
