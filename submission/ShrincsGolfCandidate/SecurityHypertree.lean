import ShrincsGolfCandidate.SecurityPreplant

/-!
# Honest Hypertree Pre-Planting & `fastSign` Reduction (`SecurityHypertree.lean`)

Parametrizes all honest hypertree hash outputs (Domains 1, 2, 5, 6, 7, 8, 9, 10, 11) as a bijection
`honEquiv : (PubTable × NodeTable) ≃ (HonAddr → BitVec 256)` where:
- `PubTable := PubAddr → BitVec 256` determines `pk`, all Merkle nodes/auth paths, all `grindWots`
  winners `(wctr, d_hon)`, and all honest outputs of Domains 5, 6, 7, 8, 9 (final step), 10, 11.
- `NodeTable := NodeAddr → Node` contains the secret/intermediate 128-bit nodes (`forsSk`, `wotsVal`,
  `wotsHi`, `wotsPad`), forming a finite oracle `NodeSpec := NodeAddr →ₒ Node`.

Main results:
1. `sameDist_presample_honCache`: pre-planting `honCache hp hn sk` with `(hp, hn) ← $ᵗ (PubTable × NodeTable)`
   preserves `SameDist` identically.
2. `prob_not_allWotsGood_le`: `Pr_{hp}[¬ AllWotsGood hp] ≤ 1 / 2^129` across the entire `2^44` hypertree.
3. `honCache_agrees_*`: any total `hash` agreeing with `honCache hp hn sk` agrees with `hp`/`hn`
   on all canonical values (`pk`, FORS/XMSS nodes, `grindWots`, `honForsSk`, `honWotsChainVal`).
4. `runWorld_cached_eq` & `prob_cutWorld_cached_le`: erasing cached `HashSpec` subcomputations.
-/

namespace ShrincsGolfCandidate.SecurityHypertree

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCorrectness ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.Completeness
  ShrincsGolfCandidate.SecurityOccupancy ShrincsGolfCandidate.SecurityContradiction
  ShrincsGolfCandidate.SecurityPreplant

/-! ### 1. Finite address types for `PubAddr`, `NodeAddr`, and `HonAddr` -/

abbrev ForsPos := Fin (2 ^ (HT_HEIGHT - 9)) × Fin 512
abbrev ForsLeafAddr := ForsPos × Fin FORS_TREES × Fin (2 ^ FORS_HEIGHT)
abbrev ForsPairAddr := ForsPos × Fin FORS_TREES × Fin (2 ^ (FORS_HEIGHT - 1))
abbrev ForsNodeAddr :=
  ForsPos × Fin FORS_TREES × (h : Fin FORS_HEIGHT) × Fin (2 ^ (FORS_HEIGHT - 1 - h.val))

abbrev HtLeafAddr :=
  (l : Fin HT_LAYERS) × Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)) × Fin (2 ^ layerHp l.val)
abbrev WotsDigestAddr := HtLeafAddr × Fin WOTS_MAX_CTR
abbrev WotsChainAddr := HtLeafAddr × Fin WOTS_LEN
abbrev WotsStepAddr := (c : WotsChainAddr) × Fin (wotsMaxDigit c.2.val)
abbrev WotsIntAddr := (c : WotsChainAddr) × Fin (wotsMaxDigit c.2.val - 1)
abbrev WotsPairAddr := HtLeafAddr × Fin 11
abbrev XmssNodeAddr :=
  (l : Fin HT_LAYERS) × Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)) ×
    (h : Fin (layerHp l.val)) × Fin (2 ^ (layerHp l.val - 1 - h.val))

/-- Public hypertree addresses (fixing `pk`, all Merkle trees, and all `grindWots` winners). -/
inductive PubAddr where
  | dom5 (a : WotsDigestAddr)
  | dom6 (a : ForsLeafAddr)
  | dom7 (a : ForsNodeAddr)
  | dom8 (a : ForsPos)
  | dom9End (a : WotsChainAddr)
  | dom10 (a : HtLeafAddr)
  | dom11 (a : XmssNodeAddr)
  deriving DecidableEq

/-- Secret/intermediate 128-bit node addresses. -/
inductive NodeAddr where
  | forsSk (a : ForsLeafAddr)
  | wotsVal (a : WotsStepAddr)
  | wotsHi (a : WotsIntAddr)
  | wotsPad (a : HtLeafAddr)
  deriving DecidableEq

/-- All honest hypertree hash-oracle addresses (Domains 1, 2, 5, 6, 7, 8, 9, 10, 11). -/
inductive HonAddr where
  | dom1 (a : ForsPairAddr)
  | dom2 (a : WotsPairAddr)
  | dom5 (a : WotsDigestAddr)
  | dom6 (a : ForsLeafAddr)
  | dom7 (a : ForsNodeAddr)
  | dom8 (a : ForsPos)
  | dom9 (a : WotsStepAddr)
  | dom10 (a : HtLeafAddr)
  | dom11 (a : XmssNodeAddr)
  deriving DecidableEq

def pubAddrEquiv : PubAddr ≃
    WotsDigestAddr ⊕ ForsLeafAddr ⊕ ForsNodeAddr ⊕ ForsPos ⊕
      WotsChainAddr ⊕ HtLeafAddr ⊕ XmssNodeAddr where
  toFun
    | .dom5 a => .inl a
    | .dom6 a => .inr (.inl a)
    | .dom7 a => .inr (.inr (.inl a))
    | .dom8 a => .inr (.inr (.inr (.inl a)))
    | .dom9End a => .inr (.inr (.inr (.inr (.inl a))))
    | .dom10 a => .inr (.inr (.inr (.inr (.inr (.inl a)))))
    | .dom11 a => .inr (.inr (.inr (.inr (.inr (.inr a)))))
  invFun
    | .inl a => .dom5 a
    | .inr (.inl a) => .dom6 a
    | .inr (.inr (.inl a)) => .dom7 a
    | .inr (.inr (.inr (.inl a))) => .dom8 a
    | .inr (.inr (.inr (.inr (.inl a)))) => .dom9End a
    | .inr (.inr (.inr (.inr (.inr (.inl a))))) => .dom10 a
    | .inr (.inr (.inr (.inr (.inr (.inr a))))) => .dom11 a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | a | a | a | a | a | a <;> rfl

def nodeAddrEquiv : NodeAddr ≃
    ForsLeafAddr ⊕ WotsStepAddr ⊕ WotsIntAddr ⊕ HtLeafAddr where
  toFun
    | .forsSk a => .inl a
    | .wotsVal a => .inr (.inl a)
    | .wotsHi a => .inr (.inr (.inl a))
    | .wotsPad a => .inr (.inr (.inr a))
  invFun
    | .inl a => .forsSk a
    | .inr (.inl a) => .wotsVal a
    | .inr (.inr (.inl a)) => .wotsHi a
    | .inr (.inr (.inr a)) => .wotsPad a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | a | a | a <;> rfl

def honAddrEquiv : HonAddr ≃
    ForsPairAddr ⊕ WotsPairAddr ⊕ WotsDigestAddr ⊕ ForsLeafAddr ⊕
      ForsNodeAddr ⊕ ForsPos ⊕ WotsStepAddr ⊕ HtLeafAddr ⊕ XmssNodeAddr where
  toFun
    | .dom1 a => .inl a
    | .dom2 a => .inr (.inl a)
    | .dom5 a => .inr (.inr (.inl a))
    | .dom6 a => .inr (.inr (.inr (.inl a)))
    | .dom7 a => .inr (.inr (.inr (.inr (.inl a))))
    | .dom8 a => .inr (.inr (.inr (.inr (.inr (.inl a)))))
    | .dom9 a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .dom10 a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
    | .dom11 a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))
  invFun
    | .inl a => .dom1 a
    | .inr (.inl a) => .dom2 a
    | .inr (.inr (.inl a)) => .dom5 a
    | .inr (.inr (.inr (.inl a))) => .dom6 a
    | .inr (.inr (.inr (.inr (.inl a)))) => .dom7 a
    | .inr (.inr (.inr (.inr (.inr (.inl a))))) => .dom8 a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => .dom9 a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => .dom10 a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))) => .dom11 a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | a | a | a | a | a | a | a | a <;> rfl

noncomputable instance : Fintype PubAddr := Fintype.ofEquiv _ pubAddrEquiv.symm
noncomputable instance : Fintype NodeAddr := Fintype.ofEquiv _ nodeAddrEquiv.symm
noncomputable instance : Fintype HonAddr := Fintype.ofEquiv _ honAddrEquiv.symm

abbrev PubTable := PubAddr → BitVec 256
abbrev NodeTable := NodeAddr → Node
abbrev NodeSpec : OracleSpec NodeAddr := NodeAddr →ₒ Node

/-! ### 2. Bijection `honEquiv : (PubTable × NodeTable) ≃ (HonAddr → BitVec 256)` -/

theorem hashLoNode_append (hi lo : Node) : hashLoNode (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [hashLoNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add, hi_lt, decide_true, Bool.true_and, ↓reduceIte]

theorem hashHiNode_append (hi lo : Node) : hashHiNode (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  have hge : ¬ (128 + i < 128) := by omega
  simp only [hashHiNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi_lt, decide_true, Bool.true_and, hge, ↓reduceIte, Nat.add_sub_cancel_left]

theorem hashHiNode_append_hashLoNode (v : BitVec 256) : hashHiNode v ++ hashLoNode v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  simp only [hashHiNode, hashLoNode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  split_ifs with h
  · simp [h]
  · have hsub : i - 128 < 128 := by omega
    have hadd : 128 + (i - 128) = i := by omega
    simp [hsub, hadd]

theorem wotsMaxDigit_pos (j : Nat) : 0 < wotsMaxDigit j := by
  unfold wotsMaxDigit; split_ifs <;> decide

private theorem wotsStep_ext {hl : HtLeafAddr} {j₁ j₂ : Fin WOTS_LEN}
    {s₁ : Fin (wotsMaxDigit j₁.val)} {s₂ : Fin (wotsMaxDigit j₂.val)}
    (hj : j₁.val = j₂.val) (hs : s₁.val = s₂.val) :
    (⟨(hl, j₁), s₁⟩ : WotsStepAddr) = ⟨(hl, j₂), s₂⟩ := by
  have hje : j₁ = j₂ := Fin.ext hj
  subst hje
  exact congrArg (Sigma.mk (hl, j₁)) (Fin.ext hs)

/-- Bijection between `(PubTable × NodeTable)` and `(HonAddr → BitVec 256)`. -/
def honEquiv : (PubTable × NodeTable) ≃ (HonAddr → BitVec 256) where
  toFun
    | (hp, hn) => fun
      | .dom1 (pos, t, p) =>
          let i0 : Fin (2 ^ FORS_HEIGHT) := ⟨2 * p.val, by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega⟩
          let i1 : Fin (2 ^ FORS_HEIGHT) := ⟨2 * p.val + 1, by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega⟩
          hn (.forsSk (pos, t, i1)) ++ hn (.forsSk (pos, t, i0))
      | .dom2 (hl, pair) =>
          let j0 : Fin WOTS_LEN := ⟨2 * pair.val, by have := pair.isLt; dsimp [WOTS_LEN]; omega⟩
          let s0 : Fin (wotsMaxDigit j0.val) := ⟨0, wotsMaxDigit_pos _⟩
          let lo := hn (.wotsVal ⟨(hl, j0), s0⟩)
          let hi :=
            if h1 : 2 * pair.val + 1 < WOTS_LEN then
              let j1 : Fin WOTS_LEN := ⟨2 * pair.val + 1, h1⟩
              hn (.wotsVal ⟨(hl, j1), ⟨0, wotsMaxDigit_pos _⟩⟩)
            else
              hn (.wotsPad hl)
          hi ++ lo
      | .dom5 a => hp (.dom5 a)
      | .dom6 a => hp (.dom6 a)
      | .dom7 a => hp (.dom7 a)
      | .dom8 a => hp (.dom8 a)
      | .dom9 ⟨c, s⟩ =>
          if hs : s.val + 1 < wotsMaxDigit c.2.val then
            hn (.wotsHi ⟨c, ⟨s.val, by omega⟩⟩) ++ hn (.wotsVal ⟨c, ⟨s.val + 1, hs⟩⟩)
          else
            hp (.dom9End c)
      | .dom10 a => hp (.dom10 a)
      | .dom11 a => hp (.dom11 a)
  invFun f :=
    (fun
      | .dom5 a => f (.dom5 a)
      | .dom6 a => f (.dom6 a)
      | .dom7 a => f (.dom7 a)
      | .dom8 a => f (.dom8 a)
      | .dom9End c => f (.dom9 ⟨c, ⟨wotsMaxDigit c.2.val - 1, by have := wotsMaxDigit_pos c.2.val; omega⟩⟩)
      | .dom10 a => f (.dom10 a)
      | .dom11 a => f (.dom11 a),
     fun
      | .forsSk (pos, t, idx) =>
          let p : Fin (2 ^ (FORS_HEIGHT - 1)) :=
            ⟨idx.val / 2, by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩
          if idx.val % 2 = 0 then hashLoNode (f (.dom1 (pos, t, p)))
          else hashHiNode (f (.dom1 (pos, t, p)))
      | .wotsVal ⟨c, s⟩ =>
          if hs : s.val = 0 then
            let pair : Fin 11 := ⟨c.2.val / 2, by have := c.2.isLt; dsimp [WOTS_LEN] at *; omega⟩
            if c.2.val % 2 = 0 then hashLoNode (f (.dom2 (c.1, pair)))
            else hashHiNode (f (.dom2 (c.1, pair)))
          else
            hashLoNode (f (.dom9 ⟨c, ⟨s.val - 1, by have := s.isLt; omega⟩⟩))
      | .wotsHi ⟨c, s⟩ =>
          hashHiNode (f (.dom9 ⟨c, ⟨s.val, by have := s.isLt; omega⟩⟩))
      | .wotsPad hl =>
          hashHiNode (f (.dom2 (hl, ⟨10, by decide⟩))))
  left_inv := by
    rintro ⟨hp, hn⟩
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · cases a with
      | dom5 _ => rfl
      | dom6 _ => rfl
      | dom7 _ => rfl
      | dom8 _ => rfl
      | dom9End c =>
        dsimp only
        have hnot : ¬ (wotsMaxDigit c.2.val - 1 + 1 < wotsMaxDigit c.2.val) := by
          have := wotsMaxDigit_pos c.2.val; omega
        rw [dif_neg hnot]
      | dom10 _ => rfl
      | dom11 _ => rfl
    · cases a with
      | forsSk x =>
        rcases x with ⟨pos, t, idx⟩
        dsimp only
        by_cases hm : idx.val % 2 = 0
        · rw [if_pos hm, hashLoNode_append]
          have hfe : (⟨2 * (idx.val / 2), by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩ :
              Fin (2 ^ FORS_HEIGHT)) = idx := Fin.ext (by dsimp only; omega)
          rw [hfe]
        · rw [if_neg hm, hashHiNode_append]
          have hfe : (⟨2 * (idx.val / 2) + 1, by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩ :
              Fin (2 ^ FORS_HEIGHT)) = idx := Fin.ext (by dsimp only; omega)
          rw [hfe]
      | wotsVal x =>
        rcases x with ⟨⟨hl, j⟩, s⟩
        dsimp only
        by_cases hs0 : s.val = 0
        · rw [dif_pos hs0]
          by_cases hm : j.val % 2 = 0
          · rw [if_pos hm, hashLoNode_append]
            exact congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only; omega) hs0.symm)
          · rw [if_neg hm, hashHiNode_append]
            have h1 : 2 * (j.val / 2) + 1 < WOTS_LEN := by have := j.isLt; dsimp [WOTS_LEN] at *; omega
            rw [dif_pos h1]
            exact congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only; omega) hs0.symm)
        · rw [dif_neg hs0]
          have hlt : s.val - 1 + 1 < wotsMaxDigit j.val := by have := s.isLt; dsimp only at *; omega
          rw [dif_pos hlt, hashLoNode_append]
          exact congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext rfl (by dsimp only; omega))
      | wotsHi x =>
        rcases x with ⟨c, s⟩
        dsimp only
        have hlt : s.val + 1 < wotsMaxDigit c.2.val := by have := s.isLt; omega
        rw [dif_pos hlt, hashHiNode_append]
      | wotsPad hl =>
        dsimp only
        rw [hashHiNode_append]
        have hnot : ¬ (2 * 10 + 1 < WOTS_LEN) := by decide
        rw [dif_neg hnot]
  right_inv f := by
    funext a
    cases a with
    | dom1 x =>
      rcases x with ⟨pos, t, p⟩
      dsimp only
      have hm1 : (2 * p.val + 1) % 2 ≠ 0 := by omega
      have hm0 : (2 * p.val) % 2 = 0 := by omega
      rw [if_neg hm1, if_pos hm0]
      have hfe1 : (⟨(2 * p.val + 1) / 2, by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega⟩ :
          Fin (2 ^ (FORS_HEIGHT - 1))) = p := Fin.ext (by dsimp only; omega)
      have hfe0 : (⟨(2 * p.val) / 2, by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega⟩ :
          Fin (2 ^ (FORS_HEIGHT - 1))) = p := Fin.ext (by dsimp only; omega)
      rw [hfe1, hfe0, hashHiNode_append_hashLoNode]
    | dom2 x =>
      rcases x with ⟨hl, pair⟩
      dsimp only
      rw [dif_pos rfl, if_pos (by omega : (2 * pair.val) % 2 = 0)]
      have hp0 : (⟨(2 * pair.val) / 2, by have := pair.isLt; omega⟩ : Fin 11) = pair := Fin.ext (by dsimp only; omega)
      rw [hp0]
      by_cases h1 : 2 * pair.val + 1 < WOTS_LEN
      · rw [dif_pos h1, dif_pos rfl, if_neg (by omega : (2 * pair.val + 1) % 2 ≠ 0)]
        have hp1 : (⟨(2 * pair.val + 1) / 2, by have := pair.isLt; omega⟩ : Fin 11) = pair := Fin.ext (by dsimp only; omega)
        rw [hp1, hashHiNode_append_hashLoNode]
      · rw [dif_neg h1]
        have hp10 : (⟨10, by decide⟩ : Fin 11) = pair := Fin.ext (by have := pair.isLt; dsimp [WOTS_LEN] at h1 ⊢; omega)
        rw [hp10, hashHiNode_append_hashLoNode]
    | dom5 _ => rfl
    | dom6 _ => rfl
    | dom7 _ => rfl
    | dom8 _ => rfl
    | dom9 x =>
      rcases x with ⟨c, s⟩
      dsimp only
      by_cases hs : s.val + 1 < wotsMaxDigit c.2.val
      · rw [dif_pos hs, dif_neg (by omega : s.val + 1 ≠ 0)]
        have hse : (⟨s.val + 1 - 1, by have := s.isLt; omega⟩ : Fin (wotsMaxDigit c.2.val)) = s := Fin.ext (by dsimp only; omega)
        rw [hse, hashHiNode_append_hashLoNode]
      · rw [dif_neg hs]
        have hse : (⟨wotsMaxDigit c.2.val - 1, by have := wotsMaxDigit_pos c.2.val; omega⟩ :
            Fin (wotsMaxDigit c.2.val)) = s := Fin.ext (by have := s.isLt; dsimp only; omega)
        rw [hse]
    | dom10 _ => rfl
    | dom11 _ => rfl

/-! ### 3. Public values & `AllWotsGood` probability bound (`≤ 1 / 2^129`) -/

/-- Canonical FORS node at height `h ≤ FORS_HEIGHT` from `H_pub` alone. -/
def pubForsNodeVal (hp : PubTable) (pos : ForsPos) (t : Fin FORS_TREES) :
    (h : Nat) → h ≤ FORS_HEIGHT → (idx : Nat) → idx < 2 ^ (FORS_HEIGHT - h) → Node
  | 0, _, idx, hidx => hashLoNode (hp (.dom6 (pos, t, ⟨idx, by simpa using hidx⟩)))
  | h + 1, hh, idx, hidx =>
      hashLoNode (hp (.dom7 (pos, t, ⟨⟨h, by omega⟩, ⟨idx, by
        have heq : FORS_HEIGHT - 1 - h = FORS_HEIGHT - (h + 1) := by omega
        dsimp only; rwa [heq]⟩⟩)))

def pubForsRoot (hp : PubTable) (pos : ForsPos) : Node :=
  hashLoNode (hp (.dom8 pos))

/-- Canonical XMSS node at height `h ≤ layerHp l` from `H_pub` alone. -/
def pubXmssNodeVal (hp : PubTable) (l : Fin HT_LAYERS)
    (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val))) :
    (h : Nat) → h ≤ layerHp l.val → (idx : Nat) → idx < 2 ^ (layerHp l.val - h) → Node
  | 0, _, idx, hidx => hashLoNode (hp (.dom10 ⟨l, tree, ⟨idx, by simpa using hidx⟩⟩))
  | h + 1, hh, idx, hidx =>
      hashLoNode (hp (.dom11 ⟨l, tree, ⟨h, by omega⟩, ⟨idx, by
        have heq : layerHp l.val - 1 - h = layerHp l.val - (h + 1) := by omega
        rwa [heq]⟩⟩))

/-- Canonical public key from `H_pub` alone. -/
def pubPk (hp : PubTable) : PublicKey :=
  pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 7 (by decide) 0 (by decide)

private theorem childTree_lt {l : Fin HT_LAYERS} (hl0 : 0 < l.val)
    (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)))
    (leaf : Fin (2 ^ layerHp l.val)) :
    tree.val * 2 ^ layerHp l.val + leaf.val <
      2 ^ (HT_HEIGHT - layerShift (l.val - 1) - layerHp (l.val - 1)) := by
  have h1 : tree.val * 2 ^ layerHp l.val + leaf.val <
      2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val) * 2 ^ layerHp l.val := by
    have ht := tree.isLt; have hl := leaf.isLt
    have hmul : (tree.val + 1) * 2 ^ layerHp l.val ≤
        2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val) * 2 ^ layerHp l.val :=
      Nat.mul_le_mul_right _ ht
    linarith
  rw [← Nat.pow_add] at h1
  have hexp : (HT_HEIGHT - layerShift l.val - layerHp l.val) + layerHp l.val =
      HT_HEIGHT - layerShift (l.val - 1) - layerHp (l.val - 1) := by
    have hlt := l.isLt
    unfold HT_HEIGHT HT_LAYERS layerShift layerHp at *
    interval_cases l.val <;> decide
  rwa [hexp] at h1

private theorem htLeaf_tree_lt_pos0 {l : Fin HT_LAYERS} (hl0 : l.val = 0)
    (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val))) :
    tree.val < 2 ^ (HT_HEIGHT - 9) := by
  have hle : l = ⟨0, by decide⟩ := Fin.ext hl0
  subst hle
  simpa [layerShift, layerHp] using tree.isLt

private theorem htLeaf_leaf_lt_pos0 {l : Fin HT_LAYERS} (hl0 : l.val = 0)
    (leaf : Fin (2 ^ layerHp l.val)) : leaf.val < 512 := by
  have hle : l = ⟨0, by decide⟩ := Fin.ext hl0
  subst hle
  simpa [layerHp] using leaf.isLt

/-- Canonical child root signed by `HtLeafAddr` from `H_pub` alone. -/
def pubChildRoot (hp : PubTable) (a : HtLeafAddr) : Node :=
  match a with
  | ⟨l, tree, leaf⟩ =>
    if hl0 : l.val = 0 then
      pubForsRoot hp (⟨tree.val, htLeaf_tree_lt_pos0 hl0 tree⟩, ⟨leaf.val, htLeaf_leaf_lt_pos0 hl0 leaf⟩)
    else
      let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
      let childTree : Fin (2 ^ (HT_HEIGHT - layerShift l'.val - layerHp l'.val)) :=
        ⟨tree.val * 2 ^ layerHp l.val + leaf.val, childTree_lt (by omega) tree leaf⟩
      pubXmssNodeVal hp l' childTree (layerHp l'.val) le_rfl 0 (by simp)

/-- Public WOTS+C grinding scan over `ctr = 0..65535` on `H_pub.dom5`. -/
def pubGrindWotsLoop (hp : PubTable) (a : HtLeafAddr) : Nat → Nat → Option (BitVec 16 × Node)
  | 0, _ => none
  | rem + 1, ctr =>
      if hc : ctr < WOTS_MAX_CTR then
        let d := hashLoNode (hp (.dom5 (a, ⟨ctr, hc⟩)))
        if wotsDigitSum d == WOTS_TARGET then some (BitVec.ofNat 16 ctr, d)
        else pubGrindWotsLoop hp a rem (ctr + 1)
      else none

def pubGrindWots (hp : PubTable) (a : HtLeafAddr) : Option (BitVec 16 × Node) :=
  pubGrindWotsLoop hp a WOTS_MAX_CTR 0

/-- Event that `pubGrindWots` succeeds at EVERY leaf across the entire `2^44` hypertree. -/
def AllWotsGood (hp : PubTable) : Prop :=
  ∀ a : HtLeafAddr, (pubGrindWots hp a).isSome = true

private theorem pubGrindWotsLoop_none_iff (hp : PubTable) (a : HtLeafAddr) :
    ∀ rem ctr : Nat, ctr + rem = WOTS_MAX_CTR →
      (pubGrindWotsLoop hp a rem ctr = none ↔
        ∀ c : Fin WOTS_MAX_CTR, ctr ≤ c.val →
          wotsDigitSum (hashLoNode (hp (.dom5 (a, c)))) ≠ WOTS_TARGET) := by
  intro rem
  induction rem with
  | zero =>
    intro ctr hsum
    simp only [pubGrindWotsLoop, true_iff]
    intro c hc; have := c.isLt; omega
  | succ rem ih =>
    intro ctr hsum
    have hlt : ctr < WOTS_MAX_CTR := by omega
    rw [pubGrindWotsLoop, dif_pos hlt]
    by_cases hhit : wotsDigitSum (hashLoNode (hp (.dom5 (a, ⟨ctr, hlt⟩)))) = WOTS_TARGET
    · simp only [hhit, beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨⟨ctr, hlt⟩, le_rfl, hhit⟩
    · have hne : (wotsDigitSum (hashLoNode (hp (.dom5 (a, ⟨ctr, hlt⟩)))) == WOTS_TARGET) = false := by
        simp [hhit]
      rw [if_neg (by rw [hne]; decide), ih (ctr + 1) (by omega)]
      constructor
      · intro hall c hc
        by_cases heq : c.val = ctr
        · have hfe : c = ⟨ctr, hlt⟩ := Fin.ext heq; rw [hfe]; exact hhit
        · exact hall c (by omega)
      · intro hall c hc; exact hall c (by omega)

private theorem ennreal_tsum_finset_sum' {α ι : Type} [DecidableEq ι] (S : Finset ι)
    (f : ι → α → ENNReal) :
    (∑' x, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∑' x, f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]

/-- Probability that `pubGrindWots` fails at ANY leaf in the entire hypertree is `≤ 1 / 2^129`! -/
theorem prob_not_allWotsGood_le :
    Pr[fun hp : PubTable => ¬ AllWotsGood hp | ($ᵗ PubTable : ProbComp PubTable)] ≤
      1 / (2 : ENNReal) ^ 129 := by
  classical
  have hsub : Pr[fun hp : PubTable => ¬ AllWotsGood hp | ($ᵗ PubTable : ProbComp PubTable)] ≤
      ∑ a : HtLeafAddr, Pr[fun hp : PubTable => pubGrindWots hp a = none | ($ᵗ PubTable : ProbComp PubTable)] := by
    have hle : Pr[fun hp : PubTable => ¬ AllWotsGood hp | ($ᵗ PubTable : ProbComp PubTable)] ≤
        Pr[fun hp : PubTable => ∃ a : HtLeafAddr, pubGrindWots hp a = none |
          ($ᵗ PubTable : ProbComp PubTable)] := by
      refine probEvent_mono fun hp _ hnot => ?_
      unfold AllWotsGood at hnot
      push Not at hnot
      obtain ⟨a, ha⟩ := hnot
      exact ⟨a, by cases h : pubGrindWots hp a <;> simp [h] at ha ⊢⟩
    refine le_trans hle ?_
    rw [probEvent_eq_tsum_ite]
    simp_rw [probEvent_eq_tsum_ite]
    rw [← ennreal_tsum_finset_sum']
    refine ENNReal.tsum_le_tsum fun hp => ?_
    by_cases h : ∃ a : HtLeafAddr, pubGrindWots hp a = none
    · rw [if_pos h]
      obtain ⟨a, hnone⟩ := h
      have h1 := Finset.single_le_sum (f := fun b : HtLeafAddr =>
        if pubGrindWots hp b = none then Pr[= hp | ($ᵗ PubTable : ProbComp PubTable)] else 0)
        (fun _ _ => zero_le) (Finset.mem_univ a)
      rwa [if_pos hnone] at h1
    · rw [if_neg h]; exact zero_le
  have hsingle : ∀ a : HtLeafAddr,
      Pr[fun hp : PubTable => pubGrindWots hp a = none | ($ᵗ PubTable : ProbComp PubTable)] ≤
        ((1 : ENNReal) - 1 / 431) ^ WOTS_MAX_CTR := by
    intro a
    let S_a : Finset PubAddr := Finset.univ.image fun c : Fin WOTS_MAX_CTR => PubAddr.dom5 (a, c)
    let splitEquiv : PubTable ≃ (Fin WOTS_MAX_CTR → BitVec 256) × ({x : PubAddr // x ∉ S_a} → BitVec 256) :=
      { toFun := fun hp => (fun c => hp (.dom5 (a, c)), fun ⟨x, _⟩ => hp x)
        invFun := fun ⟨g, rest⟩ x =>
          if hx : x ∈ S_a then
            match x with
            | .dom5 (_, c) => g c
            | _ => 0
          else rest ⟨x, hx⟩
        left_inv := fun hp => funext fun x => by
          dsimp only
          by_cases hx : x ∈ S_a
          · rw [dif_pos hx]
            obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx
            subst hc; rfl
          · rw [dif_neg hx]
        right_inv := fun ⟨g, rest⟩ => Prod.ext (funext fun c => by
          dsimp only
          have hm : PubAddr.dom5 (a, c) ∈ S_a := Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
          rw [dif_pos hm]) (funext fun ⟨x, hx⟩ => by dsimp only; rw [dif_neg hx]) }
    have hnone_iff : ∀ hp : PubTable,
        pubGrindWots hp a = none ↔
          ∀ c : Fin WOTS_MAX_CTR,
            decide (wotsDigitSum (hashLoNode (hp (.dom5 (a, c)))) = WOTS_TARGET) = false := by
      intro hp
      rw [pubGrindWots, pubGrindWotsLoop_none_iff hp a WOTS_MAX_CTR 0 (Nat.zero_add _)]
      constructor
      · intro h c; simp [h c (Nat.zero_le _)]
      · intro h c _; have := h c; simpa using this
    let bad : Finset (BitVec 256) :=
      Finset.univ.filter fun v : BitVec 256 => decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET) = false
    have hcard_pub : (Fintype.card PubTable : ENNReal) =
        ((2 : ENNReal) ^ 256) ^ WOTS_MAX_CTR *
          (Fintype.card ({x : PubAddr // x ∉ S_a} → BitVec 256) : ENNReal) := by
      have hc := Fintype.card_congr splitEquiv
      rw [Fintype.card_prod] at hc
      have h1 : Fintype.card (Fin WOTS_MAX_CTR → BitVec 256) = (2 ^ 256) ^ WOTS_MAX_CTR := by
        rw [Fintype.card_fun, Fintype.card_fin, card_bitvec 256]
      rw [h1] at hc
      exact_mod_cast hc
    rw [probEvent_eq_tsum_ite]
    simp_rw [hnone_iff, probOutput_uniformSample]
    rw [← Equiv.tsum_eq splitEquiv.symm, ENNReal.tsum_prod']
    have hcoord : ∀ (g : Fin WOTS_MAX_CTR → BitVec 256) (rest : {x : PubAddr // x ∉ S_a} → BitVec 256)
        (c : Fin WOTS_MAX_CTR), splitEquiv.symm (g, rest) (.dom5 (a, c)) = g c := by
      intro g rest c
      have hm : PubAddr.dom5 (a, c) ∈ S_a := Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
      dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
      rw [dif_pos hm]
    have hinner : ∀ g : Fin WOTS_MAX_CTR → BitVec 256,
        (∑' rest : {x : PubAddr // x ∉ S_a} → BitVec 256,
          if ∀ c : Fin WOTS_MAX_CTR,
              decide (wotsDigitSum (hashLoNode (splitEquiv.symm (g, rest) (.dom5 (a, c)))) = WOTS_TARGET) = false then
            (Fintype.card PubTable : ENNReal)⁻¹
          else 0) =
        if ∀ c : Fin WOTS_MAX_CTR, g c ∈ bad then
          ((2 : ENNReal) ^ 256)⁻¹ ^ WOTS_MAX_CTR
        else 0 := by
      intro g
      have hiff : ∀ rest,
          (∀ c : Fin WOTS_MAX_CTR,
            decide (wotsDigitSum (hashLoNode (splitEquiv.symm (g, rest) (.dom5 (a, c)))) = WOTS_TARGET) = false) ↔
          (∀ c : Fin WOTS_MAX_CTR, g c ∈ bad) := by
        intro rest; simp_rw [hcoord g rest]; simp [bad]
      by_cases hg : ∀ c : Fin WOTS_MAX_CTR, g c ∈ bad
      · rw [if_pos hg]
        have h1 : (∑' rest : {x : PubAddr // x ∉ S_a} → BitVec 256,
            if ∀ c : Fin WOTS_MAX_CTR,
                decide (wotsDigitSum (hashLoNode (splitEquiv.symm (g, rest) (.dom5 (a, c)))) = WOTS_TARGET) = false then
              (Fintype.card PubTable : ENNReal)⁻¹
            else 0) =
            (Fintype.card ({x : PubAddr // x ∉ S_a} → BitVec 256) : ENNReal) * (Fintype.card PubTable : ENNReal)⁻¹ := by
          rw [tsum_congr fun rest => if_pos ((hiff rest).mpr hg), tsum_fintype, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
        rw [h1, hcard_pub, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (pow_ne_zero _ (by norm_num))))
            (Or.inl (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num)))),
          mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one, ENNReal.inv_pow]
      · rw [if_neg hg]
        exact ENNReal.tsum_eq_zero.mpr fun rest => if_neg (mt (hiff rest).mp hg)
    rw [tsum_congr hinner]
    have hcount : (∑' g : Fin WOTS_MAX_CTR → BitVec 256,
        if ∀ c : Fin WOTS_MAX_CTR, g c ∈ bad then ((2 : ENNReal) ^ 256)⁻¹ ^ WOTS_MAX_CTR else 0) =
        ((bad.card : ENNReal) / 2 ^ 256) ^ WOTS_MAX_CTR := by
      rw [tsum_fintype, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun g : Fin WOTS_MAX_CTR → BitVec 256 => ∀ c, g c ∈ bad) =
          Fintype.piFinset (fun _ : Fin WOTS_MAX_CTR => bad) := by
        ext g; simp [Fintype.mem_piFinset]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      rw [← mul_pow, ← div_eq_mul_inv]
    rw [hcount]
    gcongr
    let good : Finset (BitVec 256) :=
      Finset.univ.filter fun v : BitVec 256 => decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET) = true
    have hdisj : Disjoint bad good := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [bad, good, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : bad ∪ good = Finset.univ := by
      ext v; simp only [bad, good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases decide (wotsDigitSum (hashLoNode v) = WOTS_TARGET) <;> simp
    have hsum_card : bad.card + good.card = 2 ^ 256 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_bitvec 256]
    have hsum_prob : (bad.card : ENNReal) / 2 ^ 256 + (good.card : ENNReal) / 2 ^ 256 = 1 := by
      rw [← ENNReal.add_div, ← Nat.cast_add, hsum_card, Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.div_self (pow_ne_zero 256 (by norm_num)) (ENNReal.pow_ne_top (by norm_num))]
    have hgood := wotsHash_prob_ge
    change (1 : ENNReal) / 431 ≤ (good.card : ENNReal) / 2 ^ 256 at hgood
    have hbad_eq : (bad.card : ENNReal) / 2 ^ 256 = 1 - (good.card : ENNReal) / 2 ^ 256 := by
      have hne : (good.card : ENNReal) / 2 ^ 256 ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero 256 (by norm_num))
      exact ENNReal.eq_sub_of_add_eq hne hsum_prob
    rw [hbad_eq]
    exact tsub_le_tsub_left hgood 1
  refine le_trans hsub ?_
  refine le_trans (Finset.sum_le_sum fun a _ => hsingle a) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ht : Fintype.card HtLeafAddr = ∑ l : Fin HT_LAYERS, 2 ^ (HT_HEIGHT - layerShift l.val) := by
    unfold HtLeafAddr
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_add]
    congr 1
    have hlt := l.isLt
    unfold HT_HEIGHT HT_LAYERS layerShift layerHp at *
    interval_cases l.val <;> decide
  rw [hcard_ht]
  exact wots_failure_bound

/-! ### 4. Topological rank, honest query map `honQ`, and `honCache` pre-planting -/

def honRank : HonAddr → Nat
  | .dom1 _ => 0
  | .dom6 _ => 1
  | .dom7 (_, _, ⟨h, _⟩) => 2 + h.val
  | .dom8 _ => 15
  | .dom2 _ => 16
  | .dom9 ⟨_, s⟩ => 17 + s.val
  | .dom10 _ => 145
  | .dom11 ⟨_, _, h, _⟩ => 146 + h.val
  | .dom5 _ => 160

def fForsNodeVal (f : HonAddr → BitVec 256) (pos : ForsPos) (t : Fin FORS_TREES) :
    (h : Nat) → h ≤ FORS_HEIGHT → (idx : Nat) → idx < 2 ^ (FORS_HEIGHT - h) → Node
  | 0, _, idx, hidx => hashLoNode (f (.dom6 (pos, t, ⟨idx, by simpa using hidx⟩)))
  | h + 1, hh, idx, hidx =>
      hashLoNode (f (.dom7 (pos, t, ⟨⟨h, by omega⟩, ⟨idx, by
        have heq : FORS_HEIGHT - 1 - h = FORS_HEIGHT - (h + 1) := by omega
        dsimp only; rwa [heq]⟩⟩)))

def fXmssNodeVal (f : HonAddr → BitVec 256) (l : Fin HT_LAYERS)
    (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val))) :
    (h : Nat) → h ≤ layerHp l.val → (idx : Nat) → idx < 2 ^ (layerHp l.val - h) → Node
  | 0, _, idx, hidx => hashLoNode (f (.dom10 ⟨l, tree, ⟨idx, by simpa using hidx⟩⟩))
  | h + 1, hh, idx, hidx =>
      hashLoNode (f (.dom11 ⟨l, tree, ⟨h, by omega⟩, ⟨idx, by
        have heq : layerHp l.val - 1 - h = layerHp l.val - (h + 1) := by omega
        rwa [heq]⟩⟩))

def honQ (sk : SecretKey) (f : HonAddr → BitVec 256) : HonAddr → Query
  | .dom1 ((tree0, leaf0), t, p) => qPrfFors tree0.val leaf0.val t.val p.val sk
  | .dom2 (⟨l, tree, leaf⟩, pair) => qPrfWots l.val tree.val leaf.val pair.val sk
  | .dom6 ((tree0, leaf0), t, idx) =>
      let p : Fin (2 ^ (FORS_HEIGHT - 1)) :=
        ⟨idx.val / 2, by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩
      let skLeaf :=
        if idx.val % 2 = 0 then hashLoNode (f (.dom1 ((tree0, leaf0), t, p)))
        else hashHiNode (f (.dom1 ((tree0, leaf0), t, p)))
      qForsLeaf tree0.val leaf0.val t.val idx.val skLeaf
  | .dom7 ((tree0, leaf0), t, ⟨h, idx⟩) =>
      have h0 : 2 * idx.val < 2 ^ (FORS_HEIGHT - h.val) := by
        have hlt := idx.isLt
        have hexp : FORS_HEIGHT - h.val = (FORS_HEIGHT - 1 - h.val) + 1 := by
          have := h.isLt; omega
        rw [hexp, Nat.pow_succ]; omega
      have h1 : 2 * idx.val + 1 < 2 ^ (FORS_HEIGHT - h.val) := by
        have hlt := idx.isLt
        have hexp : FORS_HEIGHT - h.val = (FORS_HEIGHT - 1 - h.val) + 1 := by
          have := h.isLt; omega
        rw [hexp, Nat.pow_succ]; omega
      qForsNode tree0.val leaf0.val t.val (h.val + 1) idx.val
        (fForsNodeVal f (tree0, leaf0) t h.val (by omega) (2 * idx.val) h0)
        (fForsNodeVal f (tree0, leaf0) t h.val (by omega) (2 * idx.val + 1) h1)
  | .dom8 (tree0, leaf0) =>
      qForsCompress tree0.val leaf0.val fun t =>
        fForsNodeVal f (tree0, leaf0) t FORS_HEIGHT le_rfl 0 (by simp)
  | .dom9 ⟨(⟨l, tree, leaf⟩, j), s⟩ =>
      let x :=
        if hs : s.val = 0 then
          let pair : Fin 11 := ⟨j.val / 2, by have := j.isLt; dsimp [WOTS_LEN] at *; omega⟩
          if j.val % 2 = 0 then hashLoNode (f (.dom2 (⟨l, tree, leaf⟩, pair)))
          else hashHiNode (f (.dom2 (⟨l, tree, leaf⟩, pair)))
        else
          hashLoNode (f (.dom9 ⟨(⟨l, tree, leaf⟩, j), ⟨s.val - 1, by have := s.isLt; omega⟩⟩))
      qWotsChain l.val tree.val leaf.val j.val s.val x
  | .dom10 ⟨l, tree, leaf⟩ =>
      qWotsCompress l.val tree.val leaf.val fun j =>
        hashLoNode (f (.dom9 ⟨(⟨l, tree, leaf⟩, j), ⟨wotsMaxDigit j.val - 1, by dsimp only; have := wotsMaxDigit_pos j.val; omega⟩⟩))
  | .dom11 ⟨l, tree, h, idx⟩ =>
      have h0 : 2 * idx.val < 2 ^ (layerHp l.val - h.val) := by
        have hlt := idx.isLt
        have hexp : layerHp l.val - h.val = (layerHp l.val - 1 - h.val) + 1 := by
          have := h.isLt; omega
        rw [hexp, Nat.pow_succ]; omega
      have h1 : 2 * idx.val + 1 < 2 ^ (layerHp l.val - h.val) := by
        have hlt := idx.isLt
        have hexp : layerHp l.val - h.val = (layerHp l.val - 1 - h.val) + 1 := by
          have := h.isLt; omega
        rw [hexp, Nat.pow_succ]; omega
      qXmssNode l.val tree.val (h.val + 1) idx.val
        (fXmssNodeVal f l tree h.val (by omega) (2 * idx.val) h0)
        (fXmssNodeVal f l tree h.val (by omega) (2 * idx.val + 1) h1)
  | .dom5 (⟨l, tree, leaf⟩, ctr) =>
      let childRoot :=
        if hl0 : l.val = 0 then
          hashLoNode (f (.dom8 (⟨tree.val, htLeaf_tree_lt_pos0 hl0 tree⟩, ⟨leaf.val, htLeaf_leaf_lt_pos0 hl0 leaf⟩)))
        else
          let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
          let childTree : Fin (2 ^ (HT_HEIGHT - layerShift l'.val - layerHp l'.val)) :=
            ⟨tree.val * 2 ^ layerHp l.val + leaf.val, childTree_lt (by omega) tree leaf⟩
          fXmssNodeVal f l' childTree (layerHp l'.val) le_rfl 0 (by simp)
      qWotsDigest l.val tree.val leaf.val ctr.val childRoot

private theorem fForsNodeVal_congr (f g : HonAddr → BitVec 256) (pos : ForsPos) (t : Fin FORS_TREES)
    (h : Nat) (hh : h ≤ FORS_HEIGHT) (idx : Nat) (hidx : idx < 2 ^ (FORS_HEIGHT - h))
    (hagree : ∀ b, honRank b < 2 + h → f b = g b) :
    fForsNodeVal f pos t h hh idx hidx = fForsNodeVal g pos t h hh idx hidx := by
  cases h with
  | zero =>
    dsimp only [fForsNodeVal]
    rw [hagree (.dom6 _) (by dsimp [honRank]; omega)]
  | succ h' =>
    dsimp only [fForsNodeVal]
    rw [hagree (.dom7 _) (by dsimp [honRank]; omega)]

private theorem fXmssNodeVal_congr (f g : HonAddr → BitVec 256) (l : Fin HT_LAYERS)
    (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)))
    (h : Nat) (hh : h ≤ layerHp l.val) (idx : Nat) (hidx : idx < 2 ^ (layerHp l.val - h))
    (hagree : ∀ b, honRank b < 146 + h → f b = g b) :
    fXmssNodeVal f l tree h hh idx hidx = fXmssNodeVal g l tree h hh idx hidx := by
  cases h with
  | zero =>
    dsimp only [fXmssNodeVal]
    rw [hagree (.dom10 _) (by dsimp [honRank]; omega)]
  | succ h' =>
    dsimp only [fXmssNodeVal]
    rw [hagree (.dom11 _) (by dsimp [honRank]; omega)]

theorem honQ_dep (sk : SecretKey) (f g : HonAddr → BitVec 256) (a : HonAddr)
    (h : ∀ b, honRank b < honRank a → f b = g b) :
    honQ sk f a = honQ sk g a := by
  cases a with
  | dom1 _ => rfl
  | dom2 _ => rfl
  | dom6 x =>
    rcases x with ⟨pos, t, idx⟩
    dsimp only [honQ]
    rw [h (.dom1 (pos, t, _)) (by dsimp [honRank]; omega)]
  | dom7 x =>
    rcases x with ⟨pos, t, ⟨hh, idx⟩⟩
    dsimp only [honQ]
    rw [fForsNodeVal_congr f g (pos.1, pos.2) t hh.val _ (2 * idx.val) _ (fun b hb => h b hb),
      fForsNodeVal_congr f g (pos.1, pos.2) t hh.val _ (2 * idx.val + 1) _ (fun b hb => h b hb)]
  | dom8 pos =>
    dsimp only [honQ]
    congr 1; funext t
    exact fForsNodeVal_congr f g (pos.1, pos.2) t FORS_HEIGHT le_rfl 0 (by simp)
      (fun b hb => h b (by dsimp only [honRank, FORS_HEIGHT] at hb ⊢; omega))
  | dom9 x =>
    rcases x with ⟨⟨hl, j⟩, s⟩
    dsimp only [honQ]
    by_cases hs : s.val = 0
    · rw [dif_pos hs, dif_pos hs, h (.dom2 _) (by dsimp [honRank]; omega)]
    · rw [dif_neg hs, dif_neg hs, h (.dom9 _) (by dsimp [honRank]; omega)]
  | dom10 hl =>
    dsimp only [honQ]
    congr 1; funext j
    rw [h (.dom9 _) (by
      dsimp only [honRank]
      have hmax : wotsMaxDigit j.val ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> decide
      omega)]
  | dom11 x =>
    rcases x with ⟨l, tree, hh, idx⟩
    dsimp only [honQ]
    rw [fXmssNodeVal_congr f g l tree hh.val _ (2 * idx.val) _ (fun b hb => h b hb),
      fXmssNodeVal_congr f g l tree hh.val _ (2 * idx.val + 1) _ (fun b hb => h b hb)]
  | dom5 x =>
    rcases x with ⟨⟨l, tree, leaf⟩, ctr⟩
    dsimp only [honQ]
    by_cases hl0 : l.val = 0
    · rw [dif_pos hl0, dif_pos hl0, h (.dom8 _) (by dsimp [honRank]; omega)]
    · rw [dif_neg hl0, dif_neg hl0]
      congr 1
      let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
      let ct : Fin (2 ^ (HT_HEIGHT - layerShift l'.val - layerHp l'.val)) :=
        ⟨tree.val * 2 ^ layerHp l.val + leaf.val, childTree_lt (by omega) tree leaf⟩
      exact fXmssNodeVal_congr f g l' ct (layerHp l'.val) le_rfl 0 (by simp)
        (fun b hb => h b (by
          dsimp only [honRank] at hb ⊢
          have hle : layerHp l'.val ≤ 9 := by unfold layerHp; split_ifs <;> decide
          omega))

/-- Domain tag of `honQ sk f a` via `Queries.queryDomain`. -/
theorem queryDomain_honQ (sk : SecretKey) (f : HonAddr → BitVec 256) (a : HonAddr) :
    queryDomain (honQ sk f a) = match a with
      | .dom1 _ => 1 | .dom2 _ => 2 | .dom5 _ => 5 | .dom6 _ => 6
      | .dom7 _ => 7 | .dom8 _ => 8 | .dom9 _ => 9 | .dom10 _ => 10 | .dom11 _ => 11 := by
  cases a with
  | dom1 _ => dsimp only [honQ]; exact queryDomain_qPrfFors ..
  | dom2 _ => dsimp only [honQ]; exact queryDomain_qPrfWots ..
  | dom5 _ => dsimp only [honQ]; exact queryDomain_qWotsDigest ..
  | dom6 _ => dsimp only [honQ]; exact queryDomain_qForsLeaf ..
  | dom7 _ => dsimp only [honQ]; exact queryDomain_qForsNode ..
  | dom8 _ => dsimp only [honQ]; exact queryDomain_qForsCompress ..
  | dom9 _ => dsimp only [honQ]; exact queryDomain_qWotsChain ..
  | dom10 _ => dsimp only [honQ]; exact queryDomain_qWotsCompress ..
  | dom11 _ => dsimp only [honQ]; exact queryDomain_qXmssNode ..

private theorem hdr0_fields_eq {d1 f1 a1 b1 d2 f2 a2 b2 : Nat}
    (hd1 : d1 < 256) (hf1 : f1 < 256) (ha1 : a1 < 65536) (hb1 : b1 < 2 ^ 32)
    (hd2 : d2 < 256) (hf2 : f2 < 256) (ha2 : a2 < 65536) (hb2 : b2 < 2 ^ 32)
    (heq : hdr0 d1 f1 a1 b1 = hdr0 d2 f2 a2 b2) :
    d1 = d2 ∧ f1 = f2 ∧ a1 = a2 ∧ b1 = b2 := by
  have h1 := congrArg hdrDom heq
  have h2 := congrArg hdrF1 heq
  have h3 := congrArg hdrF2 heq
  have h4 := congrArg hdrF3 heq
  rw [hdrDom_hdr0, hdrDom_hdr0, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at h1
  rw [hdrF1_hdr0, hdrF1_hdr0, Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at h2
  rw [hdrF2_hdr0, hdrF2_hdr0, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at h3
  rw [hdrF3_hdr0, hdrF3_hdr0, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at h4
  exact ⟨h1, h2, h3, h4⟩

private theorem queryWord_eq_of_query_eq {q1 q2 : Query} (h : q1 = q2) (i : Nat) :
    queryWord q1 i = queryWord q2 i := congrArg (fun q => queryWord q i) h

private theorem queryWord_query1_0 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) :
    queryWord (query1 w0 w1 w2 w3 w4 w5 w6 w7) 0 = w0 := by
  unfold query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩

private theorem queryWord_query1_1 (w0 w1 w2 w3 w4 w5 w6 w7 : U64) :
    queryWord (query1 w0 w1 w2 w3 w4 w5 w6 w7) 1 = w1 := by
  unfold query1; exact queryWord_queryOfWords (k := 0) _ ⟨1, by decide⟩

private theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have hn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
  exact hn

/-- `honQ sk f` is injective on `HonAddr` for EVERY `sk` and EVERY `f`! -/
theorem honQ_inj (sk : SecretKey) (f : HonAddr → BitVec 256) (a b : HonAddr)
    (heq : honQ sk f a = honQ sk f b) : a = b := by
  have hdom : queryDomain (honQ sk f a) = queryDomain (honQ sk f b) := congrArg queryDomain heq
  rw [queryDomain_honQ, queryDomain_honQ] at hdom
  have hw0 := queryWord_eq_of_query_eq heq 0
  have hw1 := queryWord_eq_of_query_eq heq 1
  cases a with
  | dom1 x =>
    cases b with
    | dom1 y =>
      rcases x with ⟨⟨t0, l0⟩, t, p⟩; rcases y with ⟨⟨t0', l0'⟩, t', p'⟩
      dsimp only [honQ, qPrfFors] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      obtain ⟨_, _, htl, hp⟩ := hdr0_fields_eq (by decide) (by decide)
        (by have := t.isLt; have := l0.isLt; dsimp [FORS_TREES] at *; omega)
        (by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega)
        (by decide) (by decide)
        (by have := t'.isLt; have := l0'.isLt; dsimp [FORS_TREES] at *; omega)
        (by have := p'.isLt; dsimp [FORS_HEIGHT] at *; omega) hw0
      have ht : t.val = t'.val := by have := l0.isLt; have := l0'.isLt; omega
      have hl0 : l0.val = l0'.val := by have := l0.isLt; have := l0'.isLt; omega
      have ht0 : t0.val = t0'.val := ofNat64_inj
        (lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide)))
        (lt_of_lt_of_le t0'.isLt (Nat.pow_le_pow_right (by decide) (by decide))) hw1
      rw [Fin.ext ht0, Fin.ext hl0, Fin.ext ht, Fin.ext hp]
    | _ => simp at hdom
  | dom2 x =>
    cases b with
    | dom2 y =>
      rcases x with ⟨⟨l, tr, lf⟩, p⟩; rcases y with ⟨⟨l', tr', lf'⟩, p'⟩
      dsimp only [honQ, qPrfWots] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      have hlf1 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
      have hlf2 : lf'.val < 65536 := lt_of_lt_of_le lf'.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l'.val ≤ 9)) (by decide))
      obtain ⟨_, hl, hlf, hp⟩ := hdr0_fields_eq (by decide) (by have := l.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf1 (by have := p.isLt; omega)
        (by decide) (by have := l'.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf2 (by have := p'.isLt; omega) hw0
      have htr : tr.val = tr'.val := ofNat64_inj
        (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega)))
        (lt_of_lt_of_le tr'.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))) hw1
      have hle : l = l' := Fin.ext hl; subst hle
      rw [Fin.ext htr, Fin.ext hlf, Fin.ext hp]
    | _ => simp at hdom
  | dom5 x =>
    cases b with
    | dom5 y =>
      rcases x with ⟨⟨l, tr, lf⟩, c⟩; rcases y with ⟨⟨l', tr', lf'⟩, c'⟩
      dsimp only [honQ, qWotsDigest] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      have hlf1 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
      have hlf2 : lf'.val < 65536 := lt_of_lt_of_le lf'.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l'.val ≤ 9)) (by decide))
      obtain ⟨_, hl, hlf, hc⟩ := hdr0_fields_eq (by decide) (by have := l.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf1 (by have := c.isLt; dsimp [WOTS_MAX_CTR] at *; omega)
        (by decide) (by have := l'.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf2 (by have := c'.isLt; dsimp [WOTS_MAX_CTR] at *; omega) hw0
      have htr : tr.val = tr'.val := ofNat64_inj
        (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega)))
        (lt_of_lt_of_le tr'.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))) hw1
      have hle : l = l' := Fin.ext hl; subst hle
      rw [Fin.ext htr, Fin.ext hlf, Fin.ext hc]
    | _ => simp at hdom
  | dom6 x =>
    cases b with
    | dom6 y =>
      rcases x with ⟨⟨t0, l0⟩, t, idx⟩; rcases y with ⟨⟨t0', l0'⟩, t', idx'⟩
      dsimp only [honQ, qForsLeaf] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      obtain ⟨_, _, htl, hidx⟩ := hdr0_fields_eq (by decide) (by decide)
        (by have := t.isLt; have := l0.isLt; dsimp [FORS_TREES] at *; omega)
        (by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega)
        (by decide) (by decide)
        (by have := t'.isLt; have := l0'.isLt; dsimp [FORS_TREES] at *; omega)
        (by have := idx'.isLt; dsimp [FORS_HEIGHT] at *; omega) hw0
      have ht : t.val = t'.val := by have := l0.isLt; have := l0'.isLt; omega
      have hl0 : l0.val = l0'.val := by have := l0.isLt; have := l0'.isLt; omega
      have ht0 : t0.val = t0'.val := ofNat64_inj
        (lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide)))
        (lt_of_lt_of_le t0'.isLt (Nat.pow_le_pow_right (by decide) (by decide))) hw1
      rw [Fin.ext ht0, Fin.ext hl0, Fin.ext ht, Fin.ext hidx]
    | _ => simp at hdom
  | dom7 x =>
    cases b with
    | dom7 y =>
      rcases x with ⟨⟨t0, l0⟩, t, ⟨hh, idx⟩⟩; rcases y with ⟨⟨t0', l0'⟩, t', ⟨hh', idx'⟩⟩
      dsimp only [honQ, qForsNode] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      have hidx1 : idx.val < 2 ^ 32 := lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [FORS_HEIGHT]; omega))
      have hidx2 : idx'.val < 2 ^ 32 := lt_of_lt_of_le idx'.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [FORS_HEIGHT]; omega))
      obtain ⟨_, hhh, htl, hidx⟩ := hdr0_fields_eq (by decide)
        (by have := hh.isLt; dsimp [FORS_HEIGHT] at *; omega)
        (by have := t.isLt; have := l0.isLt; dsimp [FORS_TREES] at *; omega) hidx1
        (by decide)
        (by have := hh'.isLt; dsimp [FORS_HEIGHT] at *; omega)
        (by have := t'.isLt; have := l0'.isLt; dsimp [FORS_TREES] at *; omega) hidx2 hw0
      have ht : t.val = t'.val := by have := l0.isLt; have := l0'.isLt; omega
      have hl0 : l0.val = l0'.val := by have := l0.isLt; have := l0'.isLt; omega
      have ht0 : t0.val = t0'.val := ofNat64_inj
        (lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide)))
        (lt_of_lt_of_le t0'.isLt (Nat.pow_le_pow_right (by decide) (by decide))) hw1
      have hhf : hh = hh' := Fin.ext (by omega); subst hhf
      rw [Fin.ext ht0, Fin.ext hl0, Fin.ext ht, Fin.ext hidx]
    | _ => simp at hdom
  | dom8 x =>
    cases b with
    | dom8 y =>
      rcases x with ⟨t0, l0⟩; rcases y with ⟨t0', l0'⟩
      dsimp only [honQ, qForsCompress] at hw0 hw1
      rw [queryWord_queryOfWords (k := 2) _ ⟨0, by decide⟩, queryWord_queryOfWords (k := 2) _ ⟨0, by decide⟩] at hw0
      rw [queryWord_queryOfWords (k := 2) _ ⟨1, by decide⟩, queryWord_queryOfWords (k := 2) _ ⟨1, by decide⟩] at hw1
      dsimp only at hw0 hw1
      obtain ⟨_, _, hl0, _⟩ := hdr0_fields_eq (by decide) (by decide) (by have := l0.isLt; omega) (by decide)
        (by decide) (by decide) (by have := l0'.isLt; omega) (by decide) hw0
      have ht0 : t0.val = t0'.val := ofNat64_inj
        (lt_of_lt_of_le t0.isLt (Nat.pow_le_pow_right (by decide) (by decide)))
        (lt_of_lt_of_le t0'.isLt (Nat.pow_le_pow_right (by decide) (by decide))) hw1
      rw [Fin.ext ht0, Fin.ext hl0]
    | _ => simp at hdom
  | dom9 x =>
    cases b with
    | dom9 y =>
      rcases x with ⟨⟨⟨l, tr, lf⟩, j⟩, s⟩; rcases y with ⟨⟨⟨l', tr', lf'⟩, j'⟩, s'⟩
      dsimp only [honQ, qWotsChain] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      have hlf1 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
      have hlf2 : lf'.val < 65536 := lt_of_lt_of_le lf'.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l'.val ≤ 9)) (by decide))
      have hmax1 : wotsMaxDigit j.val ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> decide
      have hmax2 : wotsMaxDigit j'.val ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> decide
      obtain ⟨_, hl, hlf, hjs⟩ := hdr0_fields_eq (by decide) (by have := l.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf1 (by have := j.isLt; have := s.isLt; dsimp [WOTS_LEN] at *; omega)
        (by decide) (by have := l'.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf2 (by have := j'.isLt; have := s'.isLt; dsimp [WOTS_LEN] at *; omega) hw0
      have hj : j.val = j'.val := by have := s.isLt; have := s'.isLt; omega
      have hs : s.val = s'.val := by have := s.isLt; have := s'.isLt; omega
      have htr : tr.val = tr'.val := ofNat64_inj
        (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega)))
        (lt_of_lt_of_le tr'.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))) hw1
      have hle : l = l' := Fin.ext hl; subst hle
      have hje : j = j' := Fin.ext hj; subst hje
      have htre : tr = tr' := Fin.ext htr; subst htre
      have hlfe : lf = lf' := Fin.ext hlf; subst hlfe
      have hse : s = s' := Fin.ext hs; subst hse
      rfl
    | _ => simp at hdom
  | dom10 x =>
    cases b with
    | dom10 y =>
      rcases x with ⟨l, tr, lf⟩; rcases y with ⟨l', tr', lf'⟩
      dsimp only [honQ, qWotsCompress] at hw0 hw1
      rw [queryWord_queryOfWords (k := 5) _ ⟨0, by decide⟩, queryWord_queryOfWords (k := 5) _ ⟨0, by decide⟩] at hw0
      rw [queryWord_queryOfWords (k := 5) _ ⟨1, by decide⟩, queryWord_queryOfWords (k := 5) _ ⟨1, by decide⟩] at hw1
      dsimp only at hw0 hw1
      have hlf1 : lf.val < 65536 := lt_of_lt_of_le lf.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l.val ≤ 9)) (by decide))
      have hlf2 : lf'.val < 65536 := lt_of_lt_of_le lf'.isLt (le_trans (Nat.pow_le_pow_right (by decide) (by unfold layerHp; split_ifs <;> decide : layerHp l'.val ≤ 9)) (by decide))
      obtain ⟨_, hl, hlf, _⟩ := hdr0_fields_eq (by decide) (by have := l.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf1 (by decide)
        (by decide) (by have := l'.isLt; dsimp [HT_LAYERS] at *; omega)
        hlf2 (by decide) hw0
      have htr : tr.val = tr'.val := ofNat64_inj
        (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega)))
        (lt_of_lt_of_le tr'.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))) hw1
      have hle : l = l' := Fin.ext hl; subst hle
      rw [Fin.ext htr, Fin.ext hlf]
    | _ => simp at hdom
  | dom11 x =>
    cases b with
    | dom11 y =>
      rcases x with ⟨l, tr, hh, idx⟩; rcases y with ⟨l', tr', hh', idx'⟩
      dsimp only [honQ, qXmssNode] at hw0 hw1
      rw [queryWord_query1_0, queryWord_query1_0] at hw0
      rw [queryWord_query1_1, queryWord_query1_1] at hw1
      have hle1 : layerHp l.val ≤ 9 := by unfold layerHp; split_ifs <;> decide
      have hle2 : layerHp l'.val ≤ 9 := by unfold layerHp; split_ifs <;> decide
      have hidx1 : idx.val < 2 ^ 32 := lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have hidx2 : idx'.val < 2 ^ 32 := lt_of_lt_of_le idx'.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨_, hl, hh_eq, hidx⟩ := hdr0_fields_eq (by decide) (by have := l.isLt; dsimp [HT_LAYERS] at *; omega)
        (by have := hh.isLt; omega) hidx1
        (by decide) (by have := l'.isLt; dsimp [HT_LAYERS] at *; omega)
        (by have := hh'.isLt; omega) hidx2 hw0
      have htr : tr.val = tr'.val := ofNat64_inj
        (lt_of_lt_of_le tr.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega)))
        (lt_of_lt_of_le tr'.isLt (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))) hw1
      have hle : l = l' := Fin.ext hl; subst hle
      have hhe : hh = hh' := Fin.ext (by omega); subst hhe
      rw [Fin.ext htr, Fin.ext hidx]
    | _ => simp at hdom

/-- A topological list containing every `HonAddr` exactly once, sorted by `honRank`. -/
noncomputable def honList : List HonAddr :=
  (Finset.univ : Finset HonAddr).toList.mergeSort (fun a b => decide (honRank a ≤ honRank b))

theorem honList_perm : honList.Perm (Finset.univ : Finset HonAddr).toList :=
  List.mergeSort_perm _ _

theorem honList_nodup : honList.Nodup :=
  honList_perm.nodup_iff.mpr (Finset.nodup_toList _)

private theorem mem_honList_aux (s : Finset HonAddr) (h : ∀ x, x ∈ s) (a : HonAddr) :
    a ∈ s.toList.mergeSort (fun x y => decide (honRank x ≤ honRank y)) :=
  (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (h a))

theorem mem_honList (a : HonAddr) : a ∈ honList :=
  mem_honList_aux Finset.univ Finset.mem_univ a

theorem honList_pairwise : honList.Pairwise (fun a b => honRank a ≤ honRank b) := by
  unfold honList
  have h := List.pairwise_mergeSort (le := fun a b => decide (honRank a ≤ honRank b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (Finset.univ : Finset HonAddr).toList
  exact h.imp fun hab => of_decide_eq_true hab

/-- The complete pre-planted honest hypertree cache for `(hp, hn, sk)`. -/
noncomputable def honCache (hp : PubTable) (hn : NodeTable) (sk : SecretKey) :
    QueryCache HashSpec :=
  populateHashCache honList (honQ sk) (honEquiv (hp, hn)) ∅

theorem honCache_apply_honQ (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (a : HonAddr) :
    honCache hp hn sk (honQ sk (honEquiv (hp, hn)) a) = some (honEquiv (hp, hn) a) := by
  unfold honCache
  set f := honEquiv (hp, hn)
  have hgen : ∀ (L : List HonAddr) (init : QueryCache HashSpec),
      L.Nodup → a ∈ L →
      populateHashCache L (honQ sk) f init (honQ sk f a) = some (f a) := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons b rest ih =>
      intro init hnd hmem
      simp only [populateHashCache, List.foldl_cons]
      have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hbm : b ∉ rest := (List.nodup_cons.mp hnd).1
      rcases List.mem_cons.mp hmem with rfl | hr
      · have hpres : ∀ (L' : List HonAddr) (c : QueryCache HashSpec),
            c (honQ sk f a) = some (f a) → (∀ x ∈ L', honQ sk f x ≠ honQ sk f a) →
            populateHashCache L' (honQ sk) f c (honQ sk f a) = some (f a) := by
          intro L'
          induction L' with
          | nil => intro c hc _; exact hc
          | cons y ys ihy =>
            intro c hc hne
            simp only [populateHashCache, List.foldl_cons]
            refine ihy _ ?_ (fun z hz => hne z (List.mem_cons_of_mem _ hz))
            have hny : honQ sk f a ≠ honQ sk f y := Ne.symm (hne y (List.mem_cons_self ..))
            simp [QueryCache.cacheQuery, hny, hc]
        exact hpres rest (init.cacheQuery (honQ sk f a) (f a)) (by simp [QueryCache.cacheQuery])
          (fun x hx heq => hbm ((honQ_inj sk f x a heq) ▸ hx))
      · exact ih (init.cacheQuery (honQ sk f b) (f b)) hnd_r hr
  exact hgen honList ∅ honList_nodup (mem_honList a)

theorem honCache_apply_none (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (q : Query)
    (hnot : ∀ a : HonAddr, honQ sk (honEquiv (hp, hn)) a ≠ q) :
    honCache hp hn sk q = none := by
  unfold honCache
  set f := honEquiv (hp, hn)
  have hgen : ∀ (L : List HonAddr) (init : QueryCache HashSpec),
      init q = none → (∀ a ∈ L, honQ sk f a ≠ q) →
      populateHashCache L (honQ sk) f init q = none := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons b rest ih =>
      intro init hi hn'
      simp only [populateHashCache, List.foldl_cons]
      refine ih _ ?_ (fun x hx => hn' x (List.mem_cons_of_mem _ hx))
      have hne : q ≠ honQ sk f b := Ne.symm (hn' b (List.mem_cons_self ..))
      simp [QueryCache.cacheQuery, hne, hi]
  exact hgen honList ∅ rfl (fun a _ => hnot a)

/-- **Pre-Planting Theorem:** Sampling `(hp, hn) ← $ᵗ (PubTable × NodeTable)` and starting
`HashSpec.randomOracle` from `honCache hp hn sk` has the EXACT SAME distribution as starting from `∅`! -/
theorem sameDist_presample_honCache {α : Type} (sk : SecretKey) (oa : OracleComp World α) :
    SameDist
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
        ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
          runWorld (honCache hp hn sk) oa)
      (runWorld ∅ oa) := by
  have heq_sample : SameDist
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
        ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
          pure (honEquiv (hp, hn)))
      ($ᵗ (HonAddr → BitVec 256) : ProbComp (HonAddr → BitVec 256)) := by
    intro f
    have hcard : (Fintype.card PubTable : ENNReal) * (Fintype.card NodeTable : ENNReal) =
        (Fintype.card (HonAddr → BitVec 256) : ENNReal) := by
      have hc := Fintype.card_congr honEquiv
      rw [Fintype.card_prod] at hc
      exact_mod_cast hc
    rw [probOutput_bind_eq_tsum]
    simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, probOutput_pure]
    have hinner : ∀ hp : PubTable,
        (∑' hn : NodeTable, (Fintype.card NodeTable : ENNReal)⁻¹ *
          if f = honEquiv (hp, hn) then 1 else 0) =
        if hp = (honEquiv.symm f).1 then (Fintype.card NodeTable : ENNReal)⁻¹ else 0 := by
      intro hp
      by_cases hhp : hp = (honEquiv.symm f).1
      · rw [if_pos hhp]
        have hiff : ∀ hn : NodeTable, (f = honEquiv (hp, hn)) ↔ hn = (honEquiv.symm f).2 := by
          intro hn
          constructor
          · intro h; subst h; exact (congrArg Prod.snd (honEquiv.symm_apply_apply (hp, hn))).symm
          · intro h; subst h; rw [hhp]; exact (honEquiv.apply_symm_apply f).symm
        have hcongr : (∑' hn : NodeTable, (Fintype.card NodeTable : ENNReal)⁻¹ *
            if f = honEquiv (hp, hn) then 1 else 0) =
            ∑' hn : NodeTable, (Fintype.card NodeTable : ENNReal)⁻¹ *
              if hn = (honEquiv.symm f).2 then 1 else 0 :=
          tsum_congr fun hn => by
            by_cases h : hn = (honEquiv.symm f).2
            · rw [if_pos ((hiff hn).mpr h), if_pos h]
            · rw [if_neg (mt (hiff hn).mp h), if_neg h]
        rw [hcongr, tsum_eq_single (honEquiv.symm f).2 (fun hn hne => by rw [if_neg hne, mul_zero]),
          if_pos rfl, mul_one]
      · rw [if_neg hhp]
        refine ENNReal.tsum_eq_zero.mpr fun hn => ?_
        have hne : f ≠ honEquiv (hp, hn) := by
          intro h; apply hhp
          have h1 := congrArg (fun g => (honEquiv.symm g).1) h
          rw [honEquiv.symm_apply_apply] at h1
          exact h1.symm
        rw [if_neg hne, mul_zero]
    rw [tsum_congr fun hp => congrArg ((Fintype.card PubTable : ENNReal)⁻¹ * ·) (hinner hp)]
    rw [tsum_eq_single (honEquiv.symm f).1 (fun hp hne => by rw [if_neg hne, mul_zero]), if_pos rfl]
    rw [← hcard, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  have h1 : SameDist
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
        ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
          runWorld (honCache hp hn sk) oa)
      (($ᵗ (HonAddr → BitVec 256) : ProbComp (HonAddr → BitVec 256)) >>= fun f =>
        runWorld (populateHashCache honList (honQ sk) f ∅) oa) := by
    have hb := heq_sample.bind_left (fun f => runWorld (populateHashCache honList (honQ sk) f ∅) oa)
    have hrew : (($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
        ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
          pure (honEquiv (hp, hn))) >>=
        (fun f => runWorld (populateHashCache honList (honQ sk) f ∅) oa) =
        (($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
          ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
            runWorld (honCache hp hn sk) oa) := by
      rw [bind_assoc]
      refine bind_congr fun hp => ?_
      rw [bind_assoc]
      refine bind_congr fun hn => ?_
      rw [pure_bind]; rfl
    rwa [hrew] at hb
  refine h1.trans ?_
  exact presample_dag_hashCache oa (honQ sk) honRank (honQ_dep sk) (honQ_inj sk) ∅
    (fun _ _ => rfl) honList honList_nodup honList_pairwise

attribute [irreducible] honCache

/-! ### 5. Agreement of `honCache` with canonical values & `fastSign` reduction -/

theorem honCache_agrees_forsSk (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (pos : ForsPos) (t : Fin FORS_TREES) (idx : Fin (2 ^ FORS_HEIGHT)) :
    honForsSk hash sk pos.1.val pos.2.val t.val idx.val = hn (.forsSk (pos, t, idx)) := by
  let p : Fin (2 ^ (FORS_HEIGHT - 1)) :=
    ⟨idx.val / 2, by have := idx.isLt; dsimp [FORS_HEIGHT] at *; omega⟩
  have hdom1 := hagree (honCache_apply_honQ hp hn sk (.dom1 (pos, t, p)))
  unfold honForsSk
  have hq : qPrfFors pos.1.val pos.2.val t.val (idx.val / 2) sk =
      honQ sk (honEquiv (hp, hn)) (.dom1 (pos, t, p)) := rfl
  rw [hq, hdom1]
  dsimp only [honEquiv, Equiv.coe_fn_mk]
  by_cases hm : idx.val % 2 = 0
  · rw [if_pos hm, hashLoNode_append]
    have hfe : (⟨2 * p.val, by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega⟩ : Fin (2 ^ FORS_HEIGHT)) = idx :=
      Fin.ext (by dsimp [p]; omega)
    rw [hfe]
  · rw [if_neg hm, hashHiNode_append]
    have hfe : (⟨2 * p.val + 1, by have := p.isLt; dsimp [FORS_HEIGHT] at *; omega⟩ : Fin (2 ^ FORS_HEIGHT)) = idx :=
      Fin.ext (by dsimp [p]; omega)
    rw [hfe]

theorem honCache_agrees_forsNodeVal (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (pos : ForsPos) (t : Fin FORS_TREES) :
    ∀ (h : Nat) (hh : h ≤ FORS_HEIGHT) (idx : Nat) (hidx : idx < 2 ^ (FORS_HEIGHT - h)),
      honForsNodeVal hash sk pos.1.val pos.2.val t.val h idx =
        pubForsNodeVal hp pos t h hh idx hidx := by
  intro h
  induction h with
  | zero =>
    intro hh idx hidx
    have hidx' : idx < 2 ^ FORS_HEIGHT := by simpa using hidx
    unfold honForsNodeVal honForsLeafQ pubForsNodeVal
    rw [honCache_agrees_forsSk hp hn sk hash hagree pos t ⟨idx, hidx'⟩]
    have hq : qForsLeaf pos.1.val pos.2.val t.val idx (hn (.forsSk (pos, t, ⟨idx, hidx'⟩))) =
        honQ sk (honEquiv (hp, hn)) (.dom6 (pos, t, ⟨idx, hidx'⟩)) := by
      dsimp only [honQ, honEquiv, Equiv.coe_fn_mk]
      by_cases hm : idx % 2 = 0
      · rw [if_pos hm, hashLoNode_append]
        have hfe : (⟨2 * (idx / 2), by dsimp [FORS_HEIGHT] at hidx' ⊢; omega⟩ : Fin (2 ^ FORS_HEIGHT)) =
            ⟨idx, hidx'⟩ := Fin.ext (by dsimp only; omega)
        rw [hfe]
      · rw [if_neg hm, hashHiNode_append]
        have hfe : (⟨2 * (idx / 2) + 1, by dsimp [FORS_HEIGHT] at hidx' ⊢; omega⟩ : Fin (2 ^ FORS_HEIGHT)) =
            ⟨idx, hidx'⟩ := Fin.ext (by dsimp only; omega)
        rw [hfe]
    rw [hq, hagree (honCache_apply_honQ hp hn sk (.dom6 (pos, t, ⟨idx, hidx'⟩)))]
    rfl
  | succ h ih =>
    intro hh idx hidx
    have h0 : 2 * idx < 2 ^ (FORS_HEIGHT - h) := by
      have hexp : FORS_HEIGHT - h = (FORS_HEIGHT - (h + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    have h1 : 2 * idx + 1 < 2 ^ (FORS_HEIGHT - h) := by
      have hexp : FORS_HEIGHT - h = (FORS_HEIGHT - (h + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    unfold honForsNodeVal pubForsNodeVal
    rw [ih (by omega) (2 * idx) h0, ih (by omega) (2 * idx + 1) h1]
    have hf_eq : ∀ i (hi : i < 2 ^ (FORS_HEIGHT - h)),
        pubForsNodeVal hp pos t h (by omega) i hi =
          fForsNodeVal (honEquiv (hp, hn)) pos t h (by omega) i hi := by
      intro i hi; cases h <;> rfl
    rw [hf_eq (2 * idx) h0, hf_eq (2 * idx + 1) h1]
    let addr : HonAddr := .dom7 (pos, t, ⟨⟨h, by omega⟩, ⟨idx, by
      have heq : FORS_HEIGHT - 1 - h = FORS_HEIGHT - (h + 1) := by omega
      dsimp only; rwa [heq]⟩⟩)
    exact congrArg hashLoNode (hagree (honCache_apply_honQ hp hn sk addr))

theorem honCache_agrees_forsRoot (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (pos : ForsPos) :
    canonicalForsRoot hash sk pos.1.val pos.2.val = pubForsRoot hp pos := by
  rw [← honForsRoot_eq_canonical hash sk pos.1.val pos.2.val]
  unfold honForsCompressQ pubForsRoot
  have hroots : (fun t : Fin FORS_TREES => honForsNodeVal hash sk pos.1.val pos.2.val t.val FORS_HEIGHT 0) =
      (fun t : Fin FORS_TREES => fForsNodeVal (honEquiv (hp, hn)) pos t FORS_HEIGHT le_rfl 0 (by simp)) := by
    funext t
    rw [honCache_agrees_forsNodeVal hp hn sk hash hagree pos t FORS_HEIGHT le_rfl 0 (by simp)]
    rfl
  rw [hroots]
  exact congrArg hashLoNode (hagree (honCache_apply_honQ hp hn sk (.dom8 pos)))

theorem honCache_agrees_wotsChainVal (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (c : WotsChainAddr) :
    ∀ (s : Nat) (_hs : s ≤ wotsMaxDigit c.2.val),
      honWotsChainVal hash sk c.1.1.val c.1.2.1.val c.1.2.2.val c.2.val s =
        if hlt : s < wotsMaxDigit c.2.val then
          hn (.wotsVal ⟨c, ⟨s, hlt⟩⟩)
        else
          hashLoNode (hp (.dom9End c)) := by
  intro s
  induction s with
  | zero =>
    intro _
    rcases c with ⟨hl, j⟩
    rw [dif_pos (wotsMaxDigit_pos j.val)]
    unfold honWotsChainVal
    let pair : Fin 11 := ⟨j.val / 2, by have := j.isLt; dsimp [WOTS_LEN] at *; omega⟩
    have hdom2 := hagree (honCache_apply_honQ hp hn sk (.dom2 (hl, pair)))
    have hq : qPrfWots hl.1.val hl.2.1.val hl.2.2.val (j.val / 2) sk =
        honQ sk (honEquiv (hp, hn)) (.dom2 (hl, pair)) := rfl
    rw [hq, hdom2]
    dsimp only [honEquiv, Equiv.coe_fn_mk]
    by_cases hm : j.val % 2 = 0
    · rw [if_pos hm, hashLoNode_append]
      exact congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only [pair]; omega) rfl)
    · rw [if_neg hm, hashHiNode_append]
      have h1 : 2 * pair.val + 1 < WOTS_LEN := by have := j.isLt; dsimp [pair, WOTS_LEN] at *; omega
      rw [dif_pos h1]
      exact congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only [pair]; omega) rfl)
  | succ s ih =>
    intro hs
    rcases c with ⟨hl, j⟩
    dsimp only at hs
    have hslt : s < wotsMaxDigit j.val := by omega
    unfold honWotsChainVal
    rw [ih (by dsimp only; omega), dif_pos hslt]
    have hq : qWotsChain hl.1.val hl.2.1.val hl.2.2.val j.val s (hn (.wotsVal ⟨(hl, j), ⟨s, hslt⟩⟩)) =
        honQ sk (honEquiv (hp, hn)) (.dom9 ⟨(hl, j), ⟨s, hslt⟩⟩) := by
      dsimp only [honQ, honEquiv, Equiv.coe_fn_mk]
      by_cases hs0 : s = 0
      · rw [dif_pos hs0]
        by_cases hm : j.val % 2 = 0
        · rw [if_pos hm, hashLoNode_append]
          exact congrArg (qWotsChain hl.1.val hl.2.1.val hl.2.2.val j.val s)
            (congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only; omega) (by dsimp only; omega))).symm
        · rw [if_neg hm, hashHiNode_append]
          have h1 : 2 * (j.val / 2) + 1 < WOTS_LEN := by have := j.isLt; dsimp [WOTS_LEN] at *; omega
          rw [dif_pos h1]
          exact congrArg (qWotsChain hl.1.val hl.2.1.val hl.2.2.val j.val s)
            (congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only; omega) (by dsimp only; omega))).symm
      · rw [dif_neg hs0]
        have hlt1 : s - 1 + 1 < wotsMaxDigit j.val := by omega
        rw [dif_pos hlt1, hashLoNode_append]
        have hse : (⟨s - 1 + 1, hlt1⟩ : Fin (wotsMaxDigit j.val)) = ⟨s, hslt⟩ := Fin.ext (by dsimp only; omega)
        rw [hse]
    rw [hq, hagree (honCache_apply_honQ hp hn sk (.dom9 ⟨(hl, j), ⟨s, hslt⟩⟩))]
    dsimp only [honEquiv, Equiv.coe_fn_mk]
    by_cases hs1 : s + 1 < wotsMaxDigit j.val
    · rw [dif_pos hs1, dif_pos hs1, hashLoNode_append]
    · rw [dif_neg hs1, dif_neg hs1]

theorem honCache_agrees_xmssNodeVal (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (l : Fin HT_LAYERS) (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val))) :
    ∀ (h : Nat) (hh : h ≤ layerHp l.val) (idx : Nat) (hidx : idx < 2 ^ (layerHp l.val - h)),
      honXmssNodeVal hash sk l.val tree.val h idx =
        pubXmssNodeVal hp l tree h hh idx hidx := by
  intro h
  induction h with
  | zero =>
    intro hh idx hidx
    have hidx' : idx < 2 ^ layerHp l.val := by simpa using hidx
    unfold honXmssNodeVal honWotsCompressQ pubXmssNodeVal
    have hends : (fun j : Fin WOTS_LEN =>
        honWotsChainVal hash sk l.val tree.val idx j.val (wotsMaxDigit j.val)) =
      (fun j : Fin WOTS_LEN =>
        hashLoNode (honEquiv (hp, hn) (.dom9 ⟨(⟨l, tree, ⟨idx, hidx'⟩⟩, j),
          ⟨wotsMaxDigit j.val - 1, by dsimp only; have := wotsMaxDigit_pos j.val; omega⟩⟩))) := by
      funext j
      rw [honCache_agrees_wotsChainVal hp hn sk hash hagree (⟨l, tree, ⟨idx, hidx'⟩⟩, j)
        (wotsMaxDigit j.val) le_rfl, dif_neg (Nat.lt_irrefl _)]
      dsimp only [honEquiv, Equiv.coe_fn_mk]
      rw [dif_neg (by have := wotsMaxDigit_pos j.val; omega)]
    rw [hends]
    exact congrArg hashLoNode (hagree (honCache_apply_honQ hp hn sk (.dom10 ⟨l, tree, ⟨idx, hidx'⟩⟩)))
  | succ h ih =>
    intro hh idx hidx
    have h0 : 2 * idx < 2 ^ (layerHp l.val - h) := by
      have hexp : layerHp l.val - h = (layerHp l.val - (h + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    have h1 : 2 * idx + 1 < 2 ^ (layerHp l.val - h) := by
      have hexp : layerHp l.val - h = (layerHp l.val - (h + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    unfold honXmssNodeVal pubXmssNodeVal
    rw [ih (by omega) (2 * idx) h0, ih (by omega) (2 * idx + 1) h1]
    have hf_eq : ∀ i (hi : i < 2 ^ (layerHp l.val - h)),
        pubXmssNodeVal hp l tree h (by omega) i hi =
          fXmssNodeVal (honEquiv (hp, hn)) l tree h (by omega) i hi := by
      intro i hi; cases h <;> rfl
    rw [hf_eq (2 * idx) h0, hf_eq (2 * idx + 1) h1]
    let addr : HonAddr := .dom11 ⟨l, tree, ⟨h, by omega⟩, ⟨idx, by
      have heq : layerHp l.val - 1 - h = layerHp l.val - (h + 1) := by omega
      dsimp only; rwa [heq]⟩⟩
    exact congrArg hashLoNode (hagree (honCache_apply_honQ hp hn sk addr))

theorem honCache_agrees_pk (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) :
    evalWithAnswerFn hash (keygenSpec sk) = pubPk hp := by
  rw [eval_keygenSpec_eq_canonical hash sk, ← honXmssRoot_eq_canonical hash sk 4 0]
  exact honCache_agrees_xmssNodeVal hp hn sk hash hagree ⟨4, by decide⟩ ⟨0, by decide⟩ 7 (by decide) 0 (by decide)

private theorem canonicalChildRoot_zero (hash : Hash) (sk : SecretKey) {l x : Nat} (hl : l = 0) :
    canonicalChildRoot hash sk l x =
      canonicalForsRoot hash sk (x / 2 ^ layerHp 0) (x % 2 ^ layerHp 0) := by
  subst hl; rfl

private theorem canonicalChildRoot_succ (hash : Hash) (sk : SecretKey) {l l' x : Nat} (hl : l = l' + 1) :
    canonicalChildRoot hash sk l x = canonicalXmssRoot hash sk l' x := by
  subst hl; rfl

theorem honCache_agrees_childRoot (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (a : HtLeafAddr) :
    canonicalChildRoot hash sk a.1.val (a.2.1.val * 2 ^ layerHp a.1.val + a.2.2.val) =
      pubChildRoot hp a := by
  rcases a with ⟨l, tree, leaf⟩
  unfold pubChildRoot
  dsimp only
  by_cases hl0 : l.val = 0
  · rw [dif_pos hl0, canonicalChildRoot_zero hash sk hl0]
    have hhp : 2 ^ layerHp l.val = 512 := by
      have : layerHp l.val = layerHp 0 := congrArg layerHp hl0
      rw [this]; decide
    have hlf : leaf.val < 512 := htLeaf_leaf_lt_pos0 hl0 leaf
    have hdiv : (tree.val * 2 ^ layerHp l.val + leaf.val) / 2 ^ layerHp 0 = tree.val := by
      have h0 : 2 ^ layerHp 0 = 512 := by decide
      generalize htv : tree.val = tv
      generalize hlv : leaf.val = lv at hlf ⊢
      rw [hhp, h0]; omega
    have hmod : (tree.val * 2 ^ layerHp l.val + leaf.val) % 2 ^ layerHp 0 = leaf.val := by
      have h0 : 2 ^ layerHp 0 = 512 := by decide
      generalize htv : tree.val = tv
      generalize hlv : leaf.val = lv at hlf ⊢
      rw [hhp, h0]; omega
    rw [hdiv, hmod]
    exact honCache_agrees_forsRoot hp hn sk hash hagree
      (⟨tree.val, htLeaf_tree_lt_pos0 hl0 tree⟩, ⟨leaf.val, hlf⟩)
  · rw [dif_neg hl0]
    obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero hl0
    rw [canonicalChildRoot_succ hash sk hl']
    let lFin : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
    let ct : Fin (2 ^ (HT_HEIGHT - layerShift lFin.val - layerHp lFin.val)) :=
      ⟨tree.val * 2 ^ layerHp l.val + leaf.val, childTree_lt (by omega) tree leaf⟩
    have hl'eq : lFin.val = l' := by dsimp [lFin]; omega
    rw [← hl'eq, ← honXmssRoot_eq_canonical hash sk lFin.val ct.val]
    exact honCache_agrees_xmssNodeVal hp hn sk hash hagree lFin ct (layerHp lFin.val) le_rfl 0 (by simp)

theorem honCache_agrees_grindWots (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (a : HtLeafAddr) :
    evalWithAnswerFn hash (grindWots a.1.val a.2.1.val a.2.2.val (pubChildRoot hp a)) =
      pubGrindWots hp a := by
  unfold grindWots pubGrindWots
  have hloop : ∀ rem ctr : Nat, ctr + rem = WOTS_MAX_CTR →
      evalWithAnswerFn hash (grindWotsLoop a.1.val a.2.1.val a.2.2.val (pubChildRoot hp a) rem ctr) =
        pubGrindWotsLoop hp a rem ctr := by
    intro rem
    induction rem with
    | zero => intro ctr _; rw [grindWotsLoop, evalWithAnswerFn_pure, pubGrindWotsLoop]
    | succ rem ih =>
      intro ctr hsum
      have hc : ctr < WOTS_MAX_CTR := by omega
      rw [grindWotsLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, pubGrindWotsLoop, dif_pos hc]
      have hq : qWotsDigest a.1.val a.2.1.val a.2.2.val ctr (pubChildRoot hp a) =
          honQ sk (honEquiv (hp, hn)) (.dom5 (a, ⟨ctr, hc⟩)) := by
        rcases a with ⟨l, tree, leaf⟩
        dsimp only [pubChildRoot, honQ]
        by_cases hl0 : l.val = 0
        · rw [dif_pos hl0, dif_pos hl0]; rfl
        · rw [dif_neg hl0, dif_neg hl0]
          let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
          let ct : Fin (2 ^ (HT_HEIGHT - layerShift l'.val - layerHp l'.val)) :=
            ⟨tree.val * 2 ^ layerHp l.val + leaf.val, childTree_lt (by omega) tree leaf⟩
          have hfe : ∀ h (hh : h ≤ layerHp l'.val) i (hi : i < 2 ^ (layerHp l'.val - h)),
              pubXmssNodeVal hp l' ct h hh i hi = fXmssNodeVal (honEquiv (hp, hn)) l' ct h hh i hi := by
            intro h; cases h <;> intros <;> rfl
          exact congrArg (qWotsDigest l.val tree.val leaf.val ctr) (hfe (layerHp l'.val) le_rfl 0 (by simp))
      have hev : honEquiv (hp, hn) (.dom5 (a, ⟨ctr, hc⟩)) = hp (.dom5 (a, ⟨ctr, hc⟩)) := rfl
      rw [hq, hagree (honCache_apply_honQ hp hn sk (.dom5 (a, ⟨ctr, hc⟩))), hev]
      by_cases hhit : wotsDigitSum (hashLoNode (hp (.dom5 (a, ⟨ctr, hc⟩)))) = WOTS_TARGET
      · have hbeq : (wotsDigitSum (hashLoNode (hp (.dom5 (a, ⟨ctr, hc⟩)))) == WOTS_TARGET) = true :=
          beq_iff_eq.mpr hhit
        rw [if_pos hhit, if_pos hbeq, evalWithAnswerFn_pure]
      · have hbeq : (wotsDigitSum (hashLoNode (hp (.dom5 (a, ⟨ctr, hc⟩)))) == WOTS_TARGET) = false :=
          beq_false_of_ne hhit
        rw [if_neg hhit, if_neg (by rw [hbeq]; decide)]
        exact ih (ctr + 1) (by omega)
  exact hloop WOTS_MAX_CTR 0 (Nat.zero_add _)

/-! ### 6. Erasing cached subcomputations (`keygenSpec` and `signSpec` body → `fastSign`) -/

/-- Exact evaluation of a pure `HashSpec` subcomputation whose entire trace is already cached in `c`. -/
theorem runWorld_cached_eq {α β : Type} (oa : OracleComp HashSpec α)
    (rest : α → OracleComp World β) (c : QueryCache HashSpec) (hash : Hash)
    (hsub : ∀ q ∈ queryTrace hash oa, c q = some (hash q)) :
    runWorld c (liftM oa >>= rest) = runWorld c (rest (evalWithAnswerFn hash oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
    have hb : (liftM (liftM (OracleSpec.query q) >>= cont) : OracleComp World α) >>= rest =
        worldQuery (Sum.inr q) >>= fun v => (liftM (cont v) : OracleComp World α) >>= rest := by
      rw [liftM_bind, bind_assoc]; rfl
    rw [hb, runWorld_query_inr]
    have hq_mem : q ∈ queryTrace hash (liftM (OracleSpec.query q) >>= cont) := by
      rw [queryTrace_bind]; exact Finset.mem_union_left _ (Finset.mem_singleton_self q)
    rw [hsub q hq_mem]
    have htail : ∀ q' ∈ queryTrace hash (cont (hash q)), c q' = some (hash q') := by
      intro q' hq'
      apply hsub
      rw [queryTrace_bind]
      exact Finset.mem_union_right _ hq'
    exact ih (hash q) htail

/-- Under `cutWorld B`, erasing a pure `HashSpec` subcomputation whose entire trace is already
cached in `c` can ONLY increase or preserve `Pr[= true]` (by `cutWorld` budget monotonicity)! -/
theorem prob_cutWorld_cached_le {α : Type} (oa : OracleComp HashSpec α)
    (rest : α → OracleComp World Bool) (c : QueryCache HashSpec) (hash : Hash)
    (hsub : ∀ q ∈ queryTrace hash oa, c q = some (hash q)) :
    ∀ B : Nat,
      Pr[= true | runWorld c (cutWorld B (liftM oa >>= rest))] ≤
        Pr[= true | runWorld c (cutWorld B (rest (evalWithAnswerFn hash oa)))] := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro B; simp
  | query_bind q cont ih =>
    intro B
    have hb : (liftM (liftM (OracleSpec.query q) >>= cont) : OracleComp World α) >>= rest =
        worldQuery (Sum.inr q) >>= fun v => (liftM (cont v) : OracleComp World α) >>= rest := by
      rw [liftM_bind, bind_assoc]; rfl
    rw [hb]
    cases B with
    | zero =>
      rw [cutWorld_query_inr_zero, runWorld_pure]
      simp
    | succ B' =>
      rw [cutWorld_query_inr_succ, runWorld_query_inr]
      have hq_mem : q ∈ queryTrace hash (liftM (OracleSpec.query q) >>= cont) := by
        rw [queryTrace_bind]; exact Finset.mem_union_left _ (Finset.mem_singleton_self q)
      rw [hsub q hq_mem]
      have htail : ∀ q' ∈ queryTrace hash (cont (hash q)), c q' = some (hash q') := by
        intro q' hq'
        apply hsub
        rw [queryTrace_bind]
        exact Finset.mem_union_right _ hq'
      exact le_trans (ih (hash q) htail B') (prob_cutWorld_mono _ (Nat.le_succ B') c)

private theorem nat_xor_one_lt_pow {n m : Nat} (hn : n < 2 ^ (m + 1)) : (n ^^^ 1) < 2 ^ (m + 1) := by
  have h : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
      by_cases hm : n % 2 = 0
      · rw [if_pos hm, Nat.testBit_zero]; simp [hm, Nat.add_mod]
      · rw [if_neg hm, Nat.testBit_zero]
        have h1 : n % 2 = 1 := by omega
        have hsub : (n - 1) % 2 = 0 := by omega
        simp [h1, hsub]
    | succ k =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp only [show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.bne_false]
      by_cases hm : n % 2 = 0
      · rw [if_pos hm, show (n + 1) / 2 = n / 2 by omega]
      · rw [if_neg hm, show (n - 1) / 2 = n / 2 by omega]
  rw [h]; split_ifs with h0
  · rw [Nat.pow_succ] at hn ⊢; omega
  · omega

def htLeafOfPos (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (l : Fin HT_LAYERS) : HtLeafAddr :=
  ⟨l,
   ⟨layerTree pos l.val, by
     unfold layerTree layerShift layerHp
     by_cases h4 : l.val < 4
     · have hne4 : l.val ≠ 4 := by omega
       simp only [h4, hne4, ↓reduceIte, Nat.shiftRight_eq_div_pow]
       apply Nat.div_lt_of_lt_mul
       rw [← Nat.pow_add, show 9 * (l.val + 1) + (HT_HEIGHT - 9 * l.val - 9) = HT_HEIGHT by
         dsimp [HT_HEIGHT]; omega]
       exact hpos
     · simp only [h4, ↓reduceIte]; exact Nat.pow_pos (by decide)⟩,
   ⟨layerLeaf pos l.val, layerLeaf_lt pos l.val⟩⟩

def pos0OfPos (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) : ForsPos :=
  (⟨layerTree pos 0, by
    unfold layerTree
    simp only [show (0 : Nat) < 4 by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one,
      Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show 9 + (HT_HEIGHT - 9) = HT_HEIGHT by decide]
    exact hpos⟩,
   ⟨layerLeaf pos 0, by have := layerLeaf_lt pos 0; unfold layerHp at this; simpa using this⟩)

private theorem htLeafOfPos_layer (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (l : Fin HT_LAYERS) :
    (htLeafOfPos pos hpos l).1.val = l.val := rfl

private theorem htLeafOfPos_tree (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (l : Fin HT_LAYERS) :
    (htLeafOfPos pos hpos l).2.1.val = layerTree pos l.val := rfl

private theorem htLeafOfPos_leaf (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (l : Fin HT_LAYERS) :
    (htLeafOfPos pos hpos l).2.2.val = layerLeaf pos l.val := rfl

private theorem pos0OfPos_tree (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) :
    (pos0OfPos pos hpos).1.val = layerTree pos 0 := rfl

private theorem pos0OfPos_leaf (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) :
    (pos0OfPos pos hpos).2.val = layerLeaf pos 0 := rfl

private theorem fin_val_mk_eq {n : Nat} (a : Nat) (h : a < n) : (⟨a, h⟩ : Fin n).val = a := rfl

/-- Construct an honest `Sig` directly from `(hp, hn, r, gCtr, dig)` whenever `pubGrindWots`
succeeds on all 5 layers of `digestPos dig`. -/
def makeSigOpt (hp : PubTable) (hn : NodeTable) (r : Node) (gCtr : BitVec 32)
    (dig : BitVec 256) : Option Sig :=
  let pos := digestPos dig
  let hpos : pos < 2 ^ HT_HEIGHT := digestPos_lt dig
  let htLeaf := htLeafOfPos pos hpos
  let g0 := pubGrindWots hp (htLeaf ⟨0, by decide⟩)
  let g1 := pubGrindWots hp (htLeaf ⟨1, by decide⟩)
  let g2 := pubGrindWots hp (htLeaf ⟨2, by decide⟩)
  let g3 := pubGrindWots hp (htLeaf ⟨3, by decide⟩)
  let g4 := pubGrindWots hp (htLeaf ⟨4, by decide⟩)
  match g0, g1, g2, g3, g4 with
  | some p0, some p1, some p2, some p3, some p4 =>
    let pairOf : Fin HT_LAYERS → BitVec 16 × Node := fun l =>
      match l.val with
      | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4
    let pos0 := pos0OfPos pos hpos
    some {
      r := r
      forsSk := fun t => hn (.forsSk (pos0, t, ⟨digestForsIdx dig t.val, digestForsIdx_lt dig t.val⟩))
      forsAuth := fun t k =>
        pubForsNodeVal hp pos0 t k.val (by have := k.isLt; omega)
          ((digestForsIdx dig t.val / 2 ^ k.val) ^^^ 1) (by
            have hidx := digestForsIdx_lt dig t.val
            have hdiv : digestForsIdx dig t.val / 2 ^ k.val < 2 ^ (FORS_HEIGHT - k.val) := by
              apply Nat.div_lt_of_lt_mul
              rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
              exact hidx
            have hpos_k : FORS_HEIGHT - k.val = (FORS_HEIGHT - k.val - 1) + 1 := by
              have := k.isLt; omega
            rw [hpos_k] at hdiv ⊢
            exact nat_xor_one_lt_pow hdiv)
      wotsSig := fun l j =>
        let d := (pairOf l).2
        let step := wotsDigit d j.val
        if hlt : step < wotsMaxDigit j.val then
          hn (.wotsVal ⟨(htLeaf l, j), ⟨step, hlt⟩⟩)
        else
          hashLoNode (hp (.dom9End (htLeaf l, j)))
      htAuth := fun l k =>
        pubXmssNodeVal hp l (htLeaf l).2.1 k.val (by have := k.isLt; omega)
          ((layerLeaf pos l.val / 2 ^ k.val) ^^^ 1) (by
            have hlf := layerLeaf_lt pos l.val
            have hdiv : layerLeaf pos l.val / 2 ^ k.val < 2 ^ (layerHp l.val - k.val) := by
              apply Nat.div_lt_of_lt_mul
              rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
              exact hlf
            have hpos_k : layerHp l.val - k.val = (layerHp l.val - k.val - 1) + 1 := by
              have := k.isLt; omega
            rw [hpos_k] at hdiv ⊢
            exact nat_xor_one_lt_pow hdiv)
      gCtr := gCtr
      wctr := fun l => (pairOf l).1
    }
  | _, _, _, _, _ => none

/-- Fast signing oracle that only queries Domains 0, 3, and 4, reading all honest hypertree
values directly from `(hp, hn)`. -/
def fastSign (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (msg : Message) :
    OracleComp HashSpec (Option (Bytes Params.sizes.signature)) := do
  let r ← hashNode (qPrfMsg sk msg)
  let mHash ← queryH (qPrehash (pubPk hp) msg)
  match ← grindPow r mHash with
  | none => return none
  | some (gCtr, dig) =>
    match makeSigOpt hp hn r gCtr dig with
    | none => return none
    | some sig => return some (encodeSig sig)

/-! ### 7. Honest query traces in `honCache` and reduction to `fastSign` -/

attribute [local irreducible] queryTrace evalWithAnswerFn pubGrindWots

/-- Cache `c` extends `c₀` if every entry present in `c₀` is present with the same value in `c`. -/
def CacheExtends (c₀ c : QueryCache HashSpec) : Prop :=
  ∀ q v, c₀ q = some v → c q = some v

theorem CacheExtends.refl (c : QueryCache HashSpec) : CacheExtends c c :=
  fun _ _ h => h

theorem CacheExtends.cacheQuery_of_none {c₀ c : QueryCache HashSpec} (hext : CacheExtends c₀ c)
    {q : Query} (hnone : c q = none) (v : BitVec 256) :
    CacheExtends c₀ (c.cacheQuery q v) := by
  intro q' v' h'
  have hne : q' ≠ q := by
    intro he; subst he
    have hc := hext q' v' h'
    rw [hnone] at hc; cases hc
  simp [QueryCache.cacheQuery, hne, hext q' v' h']

/-- A canonical total `Hash` agreeing with cache `c`. -/
def hashOfCache (c : QueryCache HashSpec) : Hash :=
  fun q => (c q).getD 0

theorem agreesWithFn_hashOfCache (c : QueryCache HashSpec) :
    c.AgreesWithFn (hashOfCache c) := by
  intro q v hv
  simp [hashOfCache, hv]

theorem CacheExtends.agreesWithFn_hashOfCache {c₀ c : QueryCache HashSpec}
    (hext : CacheExtends c₀ c) :
    c₀.AgreesWithFn (hashOfCache c) := by
  intro q v hv
  exact SecurityHypertree.agreesWithFn_hashOfCache c (hext q v hv)

private theorem in_honCache_of_mem {hp : PubTable} {hn : NodeTable} {sk : SecretKey}
    {hash : Hash} (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (a : HonAddr) {q : Query} (hq : q = honQ sk (honEquiv (hp, hn)) a) :
    honCache hp hn sk q = some (hash q) := by
  subst hq
  have hc := honCache_apply_honQ hp hn sk a
  rw [hagree hc]
  exact hc

private theorem honCache_agrees_evalChain (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (_hagree : (honCache hp hn sk).AgreesWithFn hash) (c : WotsChainAddr) :
    ∀ (s steps : Nat), s + steps ≤ wotsMaxDigit c.2.val →
      evalChain hash c.1.1.val c.1.2.1.val c.1.2.2.val c.2.val s steps
        (honWotsChainVal hash sk c.1.1.val c.1.2.1.val c.1.2.2.val c.2.val s) =
        honWotsChainVal hash sk c.1.1.val c.1.2.1.val c.1.2.2.val c.2.val (s + steps) := by
  intro s steps
  induction steps generalizing s with
  | zero => intro _; simp [evalChain]
  | succ steps ih =>
    intro hle
    simp only [evalChain]
    have h1 := ih (s + 1) (by omega)
    rw [show s + 1 + steps = s + (steps + 1) by omega] at h1
    exact h1

private theorem honCache_trace_wotsChain (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (c : WotsChainAddr) :
    ∀ (s steps : Nat), s + steps ≤ wotsMaxDigit c.2.val →
      ∀ q ∈ queryTrace hash (wotsChain c.1.1.val c.1.2.1.val c.1.2.2.val c.2.val s steps
        (honWotsChainVal hash sk c.1.1.val c.1.2.1.val c.1.2.2.val c.2.val s)),
        honCache hp hn sk q = some (hash q) := by
  intro s steps
  induction steps generalizing s with
  | zero => intro _ q hq; rw [wotsChain, queryTrace_pure] at hq; cases hq
  | succ steps ih =>
    intro hle q hq
    rw [wotsChain, queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode, Finset.mem_union,
      Finset.mem_singleton] at hq
    rcases hq with rfl | htail
    · have hslt : s < wotsMaxDigit c.2.val := by omega
      have hval := honCache_agrees_wotsChainVal hp hn sk hash hagree c s (by omega)
      rw [dif_pos hslt] at hval
      apply in_honCache_of_mem hagree (.dom9 ⟨c, ⟨s, hslt⟩⟩)
      rw [hval]
      rcases c with ⟨hl, j⟩
      dsimp only [honQ, honEquiv, Equiv.coe_fn_mk]
      by_cases hs0 : s = 0
      · rw [dif_pos hs0]
        by_cases hm : j.val % 2 = 0
        · rw [if_pos hm, hashLoNode_append]
          exact congrArg (qWotsChain hl.1.val hl.2.1.val hl.2.2.val j.val s)
            (congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only; omega) (by dsimp only; omega))).symm
        · rw [if_neg hm, hashHiNode_append]
          have h1 : 2 * (j.val / 2) + 1 < WOTS_LEN := by have := j.isLt; dsimp [WOTS_LEN] at *; omega
          rw [dif_pos h1]
          exact congrArg (qWotsChain hl.1.val hl.2.1.val hl.2.2.val j.val s)
            (congrArg (fun z => hn (.wotsVal z)) (wotsStep_ext (by dsimp only; omega) (by dsimp only; omega))).symm
      · rw [dif_neg hs0]
        have hlt1 : s - 1 + 1 < wotsMaxDigit j.val := by dsimp only at hslt; omega
        rw [dif_pos hlt1, hashLoNode_append]
        have hse : (⟨s - 1 + 1, hlt1⟩ : Fin (wotsMaxDigit j.val)) = ⟨s, hslt⟩ := Fin.ext (by dsimp only; omega)
        rw [hse]
    · exact ih (s + 1) (by omega) q htail

private theorem honCache_trace_wotsLeafGen (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (a : HtLeafAddr)
    (capture : Fin WOTS_LEN → Nat) (hcap : ∀ j, capture j ≤ wotsMaxDigit j.val) :
    ∀ q ∈ queryTrace hash (wotsLeafGen a.1.val a.2.1.val a.2.2.val sk capture),
      honCache hp hn sk q = some (hash q) := by
  have hpairs : ∀ (rem p : Nat) (ends caps : Fin WOTS_LEN → Node), p + rem = 11 →
      ∀ q ∈ queryTrace hash (wotsLeafPairs a.1.val a.2.1.val a.2.2.val sk capture rem p ends caps),
        honCache hp hn sk q = some (hash q) := by
    intro rem
    induction rem with
    | zero => intro p ends caps _ q hq; rw [wotsLeafPairs, queryTrace_pure] at hq; cases hq
    | succ rem ih =>
      intro p ends caps hsum q hq
      have hp_lt : p < 11 := by omega
      rw [wotsLeafPairs, dif_pos hp_lt, queryTrace_bind, queryTrace_queryH, evalWithAnswerFn_queryH,
        Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with rfl | hq1
      · exact in_honCache_of_mem hagree (.dom2 (a, ⟨p, hp_lt⟩)) rfl
      · have hj0 : 2 * p < WOTS_LEN := by dsimp [WOTS_LEN]; omega
        have hsk0 : hashLoNode (hash (qPrfWots a.1.val a.2.1.val a.2.2.val p sk)) =
            honWotsChainVal hash sk a.1.val a.2.1.val a.2.2.val (2 * p) 0 := by
          unfold honWotsChainVal
          have hdiv : (2 * p) / 2 = p := by omega
          have hmod : (2 * p) % 2 = 0 := by omega
          rw [if_pos hmod, hdiv]
        rw [queryTrace_bind, Finset.mem_union] at hq1
        rcases hq1 with hmid0 | hq2
        · rw [hsk0] at hmid0
          exact honCache_trace_wotsChain hp hn sk hash hagree (a, ⟨2 * p, hj0⟩) 0
            (capture ⟨2 * p, hj0⟩) (by simpa using hcap ⟨2 * p, hj0⟩) q hmid0
        · rw [evalWithAnswerFn_wotsChain, hsk0,
            honCache_agrees_evalChain hp hn sk hash hagree (a, ⟨2 * p, hj0⟩) 0 _
              (by simpa using hcap ⟨2 * p, hj0⟩), Nat.zero_add,
            queryTrace_bind, Finset.mem_union] at hq2
          rcases hq2 with hend0 | hq3
          · exact honCache_trace_wotsChain hp hn sk hash hagree (a, ⟨2 * p, hj0⟩)
              (capture ⟨2 * p, hj0⟩) (wotsMaxDigit (2 * p) - capture ⟨2 * p, hj0⟩)
              (by have := hcap ⟨2 * p, hj0⟩; dsimp only at this ⊢; omega) q hend0
          · by_cases h1 : 2 * p + 1 < WOTS_LEN
            · rw [dif_pos h1, queryTrace_bind, Finset.mem_union] at hq3
              have hsk1 : hashHiNode (hash (qPrfWots a.1.val a.2.1.val a.2.2.val p sk)) =
                  honWotsChainVal hash sk a.1.val a.2.1.val a.2.2.val (2 * p + 1) 0 := by
                unfold honWotsChainVal
                have hdiv : (2 * p + 1) / 2 = p := by omega
                have hmod : (2 * p + 1) % 2 ≠ 0 := by omega
                rw [if_neg hmod, hdiv]
              rcases hq3 with hmid1 | hq4
              · rw [hsk1] at hmid1
                exact honCache_trace_wotsChain hp hn sk hash hagree (a, ⟨2 * p + 1, h1⟩) 0
                  (capture ⟨2 * p + 1, h1⟩) (by simpa using hcap ⟨2 * p + 1, h1⟩) q hmid1
              · rw [evalWithAnswerFn_wotsChain, hsk1,
                  honCache_agrees_evalChain hp hn sk hash hagree (a, ⟨2 * p + 1, h1⟩) 0 _
                    (by simpa using hcap ⟨2 * p + 1, h1⟩), Nat.zero_add,
                  queryTrace_bind, Finset.mem_union] at hq4
                rcases hq4 with hend1 | hq5
                · exact honCache_trace_wotsChain hp hn sk hash hagree (a, ⟨2 * p + 1, h1⟩)
                    (capture ⟨2 * p + 1, h1⟩) (wotsMaxDigit (2 * p + 1) - capture ⟨2 * p + 1, h1⟩)
                    (by have := hcap ⟨2 * p + 1, h1⟩; dsimp only at this ⊢; omega) q hend1
                · exact ih (p + 1) _ _ (by omega) q hq5
            · rw [dif_neg h1] at hq3
              exact ih (p + 1) _ _ (by omega) q hq3
  intro q hq
  rw [wotsLeafGen, queryTrace_bind, Finset.mem_union] at hq
  rcases hq with h1 | h2
  · exact hpairs 11 0 _ _ rfl q h1
  · rw [queryTrace_bind, queryTrace_hashNode, queryTrace_pure, Finset.union_empty,
      Finset.mem_singleton] at h2
    subst h2
    have hwg := eval_wotsLeafGen hash a.1.val a.2.1.val a.2.2.val sk capture hcap
    have hp1 : (evalWithAnswerFn hash (wotsLeafPairs a.1.val a.2.1.val a.2.2.val sk capture 11 0
        (fun _ => 0) (fun _ => 0))).1 =
        fun j : Fin WOTS_LEN =>
          hashLoNode (honEquiv (hp, hn) (.dom9 ⟨(a, j), ⟨wotsMaxDigit j.val - 1, by
            dsimp only; have := wotsMaxDigit_pos j.val; omega⟩⟩)) := by
      have hpair_eq : ∀ j : Fin WOTS_LEN,
          (evalWithAnswerFn hash (wotsLeafPairs a.1.val a.2.1.val a.2.2.val sk capture 11 0
            (fun _ => 0) (fun _ => 0))).1 j =
          wotsEndpoint hash a.1.val a.2.1.val a.2.2.val j.val sk := by
        have hgo : ∀ (rem p : Nat) (ends caps : Fin WOTS_LEN → Node), p + rem = 11 →
            (∀ j : Fin WOTS_LEN, j.val < 2 * p → ends j = wotsEndpoint hash a.1.val a.2.1.val a.2.2.val j.val sk) →
            ∀ j : Fin WOTS_LEN,
              (evalWithAnswerFn hash (wotsLeafPairs a.1.val a.2.1.val a.2.2.val sk capture rem p ends caps)).1 j =
                wotsEndpoint hash a.1.val a.2.1.val a.2.2.val j.val sk := by
          intro rem
          induction rem with
          | zero =>
            intro p ends caps hsum hinv j
            simp only [wotsLeafPairs, evalWithAnswerFn_pure]
            exact hinv j (by have := j.isLt; dsimp [WOTS_LEN] at this; omega)
          | succ rem ih =>
            intro p ends caps hsum hinv
            have hp_lt : p < 11 := by omega
            simp only [wotsLeafPairs, hp_lt, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
              evalWithAnswerFn_wotsChain]
            have hj0 : 2 * p < WOTS_LEN := by dsimp [WOTS_LEN]; omega
            have h0_eq : evalChain hash a.1.val a.2.1.val a.2.2.val (2 * p) (capture ⟨2 * p, hj0⟩)
                (wotsMaxDigit (2 * p) - capture ⟨2 * p, hj0⟩)
                (evalChain hash a.1.val a.2.1.val a.2.2.val (2 * p) 0 (capture ⟨2 * p, hj0⟩)
                  (hashLoNode (hash (qPrfWots a.1.val a.2.1.val a.2.2.val p sk)))) =
                wotsEndpoint hash a.1.val a.2.1.val a.2.2.val (2 * p) sk := by
              rw [evalChain_add_zero, Nat.add_sub_of_le (hcap ⟨2 * p, hj0⟩)]
              unfold wotsEndpoint wotsSkNode
              rw [if_pos (by omega : (2 * p) % 2 = 0), show (2 * p) / 2 = p by omega]
            by_cases h1 : 2 * p + 1 < WOTS_LEN
            · simp only [h1, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_wotsChain]
              have h1_eq : evalChain hash a.1.val a.2.1.val a.2.2.val (2 * p + 1) (capture ⟨2 * p + 1, h1⟩)
                  (wotsMaxDigit (2 * p + 1) - capture ⟨2 * p + 1, h1⟩)
                  (evalChain hash a.1.val a.2.1.val a.2.2.val (2 * p + 1) 0 (capture ⟨2 * p + 1, h1⟩)
                    (hashHiNode (hash (qPrfWots a.1.val a.2.1.val a.2.2.val p sk)))) =
                  wotsEndpoint hash a.1.val a.2.1.val a.2.2.val (2 * p + 1) sk := by
                rw [evalChain_add_zero, Nat.add_sub_of_le (hcap ⟨2 * p + 1, h1⟩)]
                unfold wotsEndpoint wotsSkNode
                rw [if_neg (by omega : (2 * p + 1) % 2 ≠ 0), show (2 * p + 1) / 2 = p by omega]
              apply ih (p + 1) _ _ (by omega)
              intro j hjlt
              by_cases he1 : j = ⟨2 * p + 1, h1⟩
              · subst he1; simp only [Function.update_self]; exact h1_eq
              · rw [Function.update_of_ne he1]
                by_cases he0 : j = ⟨2 * p, hj0⟩
                · subst he0; simp only [Function.update_self]; exact h0_eq
                · rw [Function.update_of_ne he0]
                  have hn0 : j.val ≠ 2 * p := fun h => he0 (Fin.ext h)
                  have hn1 : j.val ≠ 2 * p + 1 := fun h => he1 (Fin.ext h)
                  exact hinv j (by omega)
            · simp only [h1, ↓reduceDIte]
              apply ih (p + 1) _ _ (by omega)
              intro j hjlt
              by_cases he0 : j = ⟨2 * p, hj0⟩
              · subst he0; simp only [Function.update_self]; exact h0_eq
              · rw [Function.update_of_ne he0]
                have hn0 : j.val ≠ 2 * p := fun h => he0 (Fin.ext h)
                have := j.isLt; dsimp [WOTS_LEN] at h1 this
                exact hinv j (by omega)
        exact hgo 11 0 _ _ rfl (fun _ h => by omega)
      funext j
      rw [hpair_eq j]
      have hwe : wotsEndpoint hash a.1.val a.2.1.val a.2.2.val j.val sk =
          honWotsChainVal hash sk a.1.val a.2.1.val a.2.2.val j.val (wotsMaxDigit j.val) := by
        unfold wotsEndpoint
        have hsk : wotsSkNode hash a.1.val a.2.1.val a.2.2.val j.val sk =
            honWotsChainVal hash sk a.1.val a.2.1.val a.2.2.val j.val 0 := rfl
        rw [hsk, honCache_agrees_evalChain hp hn sk hash hagree (a, j) 0 (wotsMaxDigit j.val)
          (by dsimp only; omega), Nat.zero_add]
      rw [hwe, honCache_agrees_wotsChainVal hp hn sk hash hagree (a, j) (wotsMaxDigit j.val) le_rfl,
        dif_neg (Nat.lt_irrefl _)]
      dsimp only [honEquiv, Equiv.coe_fn_mk]
      rw [dif_neg (by have := wotsMaxDigit_pos j.val; omega)]
    apply in_honCache_of_mem hagree (.dom10 a)
    rw [hp1]
    rcases a with ⟨l, tree, leaf⟩
    rfl

private theorem merkleReduceRow_eval_and_trace (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query) (H level : Nat)
    (nodes : Fin (2 ^ (H + 1)) → Node)
    (c : QueryCache HashSpec)
    (hc : ∀ idx : Fin (2 ^ H),
      c (pairQuery (level + 1) idx.val
          (nodes ⟨2 * idx.val, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)
          (nodes ⟨2 * idx.val + 1, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)) =
        some (hash (pairQuery (level + 1) idx.val
          (nodes ⟨2 * idx.val, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)
          (nodes ⟨2 * idx.val + 1, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)))) :
    let out := evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes (2 ^ H) 0 (fun _ => 0))
    (∀ k : Fin (2 ^ H), out k =
      hashLoNode (hash (pairQuery (level + 1) k.val
        (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
        (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)))) ∧
    (∀ q ∈ queryTrace hash (merkleReduceRow pairQuery H level nodes (2 ^ H) 0 (fun _ => 0)),
      c q = some (hash q)) := by
  have hgo : ∀ (rem idx : Nat) (acc : Fin (2 ^ H) → Node), idx + rem = 2 ^ H →
      (∀ k : Fin (2 ^ H), k.val < idx → acc k =
        hashLoNode (hash (pairQuery (level + 1) k.val
          (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
          (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)))) →
      (∀ k : Fin (2 ^ H), evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes rem idx acc) k =
        hashLoNode (hash (pairQuery (level + 1) k.val
          (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
          (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)))) ∧
      (∀ q ∈ queryTrace hash (merkleReduceRow pairQuery H level nodes rem idx acc), c q = some (hash q)) := by
    intro rem
    induction rem with
    | zero =>
      intro idx acc hsum hinv
      refine ⟨fun k => ?_, fun q hq => by rw [merkleReduceRow, queryTrace_pure] at hq; cases hq⟩
      rw [merkleReduceRow, evalWithAnswerFn_pure]
      exact hinv k (by have := k.isLt; omega)
    | succ rem ih =>
      intro idx acc hsum hinv
      have hi : idx < 2 ^ H := by omega
      have hnext := ih (idx + 1)
        (Function.update acc ⟨idx, hi⟩ (hashLoNode (hash (pairQuery (level + 1) idx
          (nodes ⟨2 * idx, by rw [Nat.pow_succ]; omega⟩)
          (nodes ⟨2 * idx + 1, by rw [Nat.pow_succ]; omega⟩))))) (by omega)
        (fun k hk => by
          by_cases he : k = ⟨idx, hi⟩
          · subst he; simp only [Function.update_self]
          · rw [Function.update_of_ne he]
            have hne : k.val ≠ idx := fun h => he (Fin.ext h)
            exact hinv k (by omega))
      refine ⟨fun k => ?_, fun q hq => ?_⟩
      · rw [merkleReduceRow, dif_pos hi, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
        exact hnext.1 k
      · rw [merkleReduceRow, dif_pos hi, queryTrace_bind, queryTrace_hashNode,
          evalWithAnswerFn_hashNode, Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with rfl | htail
        · exact hc ⟨idx, hi⟩
        · exact hnext.2 q htail
  exact hgo (2 ^ H) 0 (fun _ => 0) (Nat.zero_add _) (fun _ h => by omega)

private theorem nat_div_pow_lt {x h H : Nat} (hx : x < 2 ^ H) (hh : h < H) :
    ((x / 2 ^ h) ^^^ 1) < 2 ^ (H - h) := by
  have hdiv : x / 2 ^ h < 2 ^ (H - h) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hh)]
    exact hx
  have hpos : H - h = (H - h - 1) + 1 := by omega
  rw [hpos] at hdiv ⊢
  exact nat_xor_one_lt_pow hdiv

private theorem honCache_merkleReduce_xmss (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (l : Fin HT_LAYERS) (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val))) :
    ∀ (H level : Nat) (hsum : level + H = layerHp l.val) (target : Nat) (ht : target < 2 ^ H),
      let nodes : Fin (2 ^ H) → Node := fun i =>
        pubXmssNodeVal hp l tree level (by omega) i.val (by rw [show layerHp l.val - level = H by omega]; exact i.isLt)
      let res := evalWithAnswerFn hash (merkleReduce (qXmssNode l.val tree.val) H level nodes target)
      res.1 = pubXmssNodeVal hp l tree (layerHp l.val) le_rfl 0 (by simp) ∧
      (∀ k : Fin H, res.2 k =
        pubXmssNodeVal hp l tree (level + k.val) (by omega) ((target / 2 ^ k.val) ^^^ 1) (by
          have hsub : layerHp l.val - (level + k.val) = H - k.val := by omega
          rw [hsub]; exact nat_div_pow_lt ht k.isLt)) ∧
      (∀ q ∈ queryTrace hash (merkleReduce (qXmssNode l.val tree.val) H level nodes target),
        honCache hp hn sk q = some (hash q)) := by
  intro H
  induction H with
  | zero =>
    intro level hsum target ht
    dsimp only
    rw [merkleReduce, evalWithAnswerFn_pure, queryTrace_pure]
    refine ⟨?_, fun k => Fin.elim0 k, fun q hq => by cases hq⟩
    have hlv : level = layerHp l.val := by omega
    subst hlv; rfl
  | succ H ih =>
    intro level hsum target ht
    let nodes : Fin (2 ^ (H + 1)) → Node := fun i =>
      pubXmssNodeVal hp l tree level (by omega) i.val (by rw [show layerHp l.val - level = H + 1 by omega]; exact i.isLt)
    have hrow_c : ∀ idx : Fin (2 ^ H),
        honCache hp hn sk (qXmssNode l.val tree.val (level + 1) idx.val
            (nodes ⟨2 * idx.val, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)
            (nodes ⟨2 * idx.val + 1, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)) =
          some (hash (qXmssNode l.val tree.val (level + 1) idx.val
            (nodes ⟨2 * idx.val, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)
            (nodes ⟨2 * idx.val + 1, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩))) := by
      intro idx
      have hidx_lt : idx.val < 2 ^ (layerHp l.val - 1 - level) := by
        rw [show layerHp l.val - 1 - level = H by omega]; exact idx.isLt
      apply in_honCache_of_mem hagree (.dom11 ⟨l, tree, ⟨level, by omega⟩, ⟨idx.val, hidx_lt⟩⟩)
      dsimp only [honQ, nodes]
      have hf : ∀ i (hi1 : i < 2 ^ (layerHp l.val - level)),
          pubXmssNodeVal hp l tree level (by omega) i hi1 =
            fXmssNodeVal (honEquiv (hp, hn)) l tree level (by omega) i hi1 := by
        intro i hi1; cases level <;> rfl
      rw [hf, hf]
    have hrow := merkleReduceRow_eval_and_trace hash (qXmssNode l.val tree.val) H level nodes
      (honCache hp hn sk) hrow_c
    have hparents_eq : evalWithAnswerFn hash
        (merkleReduceRow (qXmssNode l.val tree.val) H level nodes (2 ^ H) 0 (fun _ => 0)) =
        (fun i : Fin (2 ^ H) =>
          pubXmssNodeVal hp l tree (level + 1) (by omega) i.val
            (by rw [show layerHp l.val - (level + 1) = H by omega]; exact i.isLt)) := by
      funext k
      rw [hrow.1 k]
      have hidx_lt : k.val < 2 ^ (layerHp l.val - 1 - level) := by
        rw [show layerHp l.val - 1 - level = H by omega]; exact k.isLt
      have hq : qXmssNode l.val tree.val (level + 1) k.val
            (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
            (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩) =
          honQ sk (honEquiv (hp, hn)) (.dom11 ⟨l, tree, ⟨level, by omega⟩, ⟨k.val, hidx_lt⟩⟩) := by
        dsimp only [honQ, nodes]
        have hf : ∀ i (hi1 : i < 2 ^ (layerHp l.val - level)),
            pubXmssNodeVal hp l tree level (by omega) i hi1 =
              fXmssNodeVal (honEquiv (hp, hn)) l tree level (by omega) i hi1 := by
          intro i hi1; cases level <;> rfl
        rw [hf, hf]
      rw [hq, hagree (honCache_apply_honQ hp hn sk (.dom11 ⟨l, tree, ⟨level, by omega⟩, ⟨k.val, hidx_lt⟩⟩))]
      rfl
    have ht_div : target >>> 1 < 2 ^ H := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; rw [Nat.pow_succ] at ht; omega
    have hih := ih (level + 1) (by omega) (target >>> 1) ht_div
    dsimp only
    rw [merkleReduce, evalWithAnswerFn_bind, hparents_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    refine ⟨hih.1, fun k => ?_, fun q hq => ?_⟩
    · dsimp only
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0]
        have hxor_lt : (target ^^^ 1) < 2 ^ (H + 1) := nat_xor_one_lt_pow ht
        have hmod : (target ^^^ 1) % 2 ^ (H + 1) = target ^^^ 1 := Nat.mod_eq_of_lt hxor_lt
        have hsub : ∀ a b (ha : a ≤ layerHp l.val) (hb : b ≤ layerHp l.val)
            x y (hx : x < 2 ^ (layerHp l.val - a)) (hy : y < 2 ^ (layerHp l.val - b)),
            a = b → x = y → pubXmssNodeVal hp l tree a ha x hx = pubXmssNodeVal hp l tree b hb y hy := by
          intro a b ha hb x y hx hy hab hxy; subst hab; subst hxy; rfl
        exact hsub _ _ _ _ _ _ _ _ (by omega) (by simp only [hk0, Nat.pow_zero, Nat.div_one]; exact hmod)
      · rw [dif_neg hk0]
        rw [hih.2.1 ⟨k.val - 1, by have := k.isLt; omega⟩]
        have hdiv_eq : (target >>> 1) / 2 ^ (k.val - 1) = target / 2 ^ k.val := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.div_div_eq_div_mul,
            show 2 * 2 ^ (k.val - 1) = 2 ^ ((k.val - 1) + 1) by rw [Nat.pow_succ'],
            show (k.val - 1) + 1 = k.val by omega]
        have hlv_eq : level + 1 + (k.val - 1) = level + k.val := by omega
        have hsub : ∀ a b (ha : a ≤ layerHp l.val) (hb : b ≤ layerHp l.val)
            x y (hx : x < 2 ^ (layerHp l.val - a)) (hy : y < 2 ^ (layerHp l.val - b)),
            a = b → x = y → pubXmssNodeVal hp l tree a ha x hx = pubXmssNodeVal hp l tree b hb y hy := by
          intro a b ha hb x y hx hy hab hxy; subst hab; subst hxy; rfl
        exact hsub _ _ _ _ _ _ _ _ hlv_eq (congrArg (· ^^^ 1) hdiv_eq)
    · rw [queryTrace_bind, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · exact hrow.2 q h1
      · rw [hparents_eq, queryTrace_bind, queryTrace_pure, Finset.union_empty] at h2
        exact hih.2.2 q h2

private theorem honCache_merkleReduce_fors (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (pos : ForsPos) (t : Nat) (ht_lt : t < FORS_TREES) :
    ∀ (H level : Nat) (hsum : level + H = FORS_HEIGHT) (target : Nat) (ht : target < 2 ^ H)
      (nodes : Fin (2 ^ H) → Node)
      (_hnodes : ∀ i : Fin (2 ^ H), nodes i =
        pubForsNodeVal hp pos ⟨t, ht_lt⟩ level (by omega) i.val
          (by rw [show FORS_HEIGHT - level = H by omega]; exact i.isLt)),
      let res := evalWithAnswerFn hash (merkleReduce (qForsNode pos.1.val pos.2.val t) H level nodes target)
      res.1 = pubForsNodeVal hp pos ⟨t, ht_lt⟩ FORS_HEIGHT le_rfl 0 (by simp) ∧
      (∀ k : Fin H, res.2 k =
        pubForsNodeVal hp pos ⟨t, ht_lt⟩ (level + k.val) (by omega) ((target / 2 ^ k.val) ^^^ 1) (by
          have hsub : FORS_HEIGHT - (level + k.val) = H - k.val := by omega
          rw [hsub]; exact nat_div_pow_lt ht k.isLt)) ∧
      (∀ q ∈ queryTrace hash (merkleReduce (qForsNode pos.1.val pos.2.val t) H level nodes target),
        honCache hp hn sk q = some (hash q)) := by
  intro H
  induction H with
  | zero =>
    intro level hsum target ht nodes hnodes
    dsimp only
    rw [merkleReduce, evalWithAnswerFn_pure, queryTrace_pure]
    refine ⟨?_, fun k => Fin.elim0 k, fun q hq => by cases hq⟩
    rw [hnodes ⟨0, by decide⟩]
    have hlv : level = FORS_HEIGHT := by omega
    subst hlv; rfl
  | succ H ih =>
    intro level hsum target ht nodes hnodes
    have hrow_c : ∀ idx : Fin (2 ^ H),
        honCache hp hn sk (qForsNode pos.1.val pos.2.val t (level + 1) idx.val
            (nodes ⟨2 * idx.val, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)
            (nodes ⟨2 * idx.val + 1, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)) =
          some (hash (qForsNode pos.1.val pos.2.val t (level + 1) idx.val
            (nodes ⟨2 * idx.val, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩)
            (nodes ⟨2 * idx.val + 1, by rw [Nat.pow_succ]; have := idx.isLt; omega⟩))) := by
      intro idx
      have hidx_lt : idx.val < 2 ^ (FORS_HEIGHT - 1 - level) := by
        rw [show FORS_HEIGHT - 1 - level = H by omega]; exact idx.isLt
      apply in_honCache_of_mem hagree (.dom7 (pos, ⟨t, ht_lt⟩, ⟨⟨level, by omega⟩, ⟨idx.val, hidx_lt⟩⟩))
      rw [hnodes, hnodes]
      dsimp only [honQ]
      have hf : ∀ i (hi1 : i < 2 ^ (FORS_HEIGHT - level)),
          pubForsNodeVal hp pos ⟨t, ht_lt⟩ level (by omega) i hi1 =
            fForsNodeVal (honEquiv (hp, hn)) pos ⟨t, ht_lt⟩ level (by omega) i hi1 := by
        intro i hi1; cases level <;> rfl
      rw [hf, hf]
    have hrow := merkleReduceRow_eval_and_trace hash (qForsNode pos.1.val pos.2.val t) H level nodes
      (honCache hp hn sk) hrow_c
    have hparents_eq : ∀ i : Fin (2 ^ H),
        evalWithAnswerFn hash
          (merkleReduceRow (qForsNode pos.1.val pos.2.val t) H level nodes (2 ^ H) 0 (fun _ => 0)) i =
        pubForsNodeVal hp pos ⟨t, ht_lt⟩ (level + 1) (by omega) i.val
          (by rw [show FORS_HEIGHT - (level + 1) = H by omega]; exact i.isLt) := by
      intro k
      rw [hrow.1 k]
      have hidx_lt : k.val < 2 ^ (FORS_HEIGHT - 1 - level) := by
        rw [show FORS_HEIGHT - 1 - level = H by omega]; exact k.isLt
      have hq : qForsNode pos.1.val pos.2.val t (level + 1) k.val
            (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
            (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩) =
          honQ sk (honEquiv (hp, hn)) (.dom7 (pos, ⟨t, ht_lt⟩, ⟨⟨level, by omega⟩, ⟨k.val, hidx_lt⟩⟩)) := by
        rw [hnodes, hnodes]
        dsimp only [honQ]
        have hf : ∀ i (hi1 : i < 2 ^ (FORS_HEIGHT - level)),
            pubForsNodeVal hp pos ⟨t, ht_lt⟩ level (by omega) i hi1 =
              fForsNodeVal (honEquiv (hp, hn)) pos ⟨t, ht_lt⟩ level (by omega) i hi1 := by
          intro i hi1; cases level <;> rfl
        rw [hf, hf]
      rw [hq, hagree (honCache_apply_honQ hp hn sk (.dom7 (pos, ⟨t, ht_lt⟩, ⟨⟨level, by omega⟩, ⟨k.val, hidx_lt⟩⟩)))]
      rfl
    have ht_div : target >>> 1 < 2 ^ H := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; rw [Nat.pow_succ] at ht; omega
    have hih := ih (level + 1) (by omega) (target >>> 1) ht_div
      (evalWithAnswerFn hash (merkleReduceRow (qForsNode pos.1.val pos.2.val t) H level nodes (2 ^ H) 0 (fun _ => 0)))
      hparents_eq
    dsimp only
    rw [merkleReduce, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    refine ⟨hih.1, fun k => ?_, fun q hq => ?_⟩
    · dsimp only
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0, hnodes]
        have hxor_lt : (target ^^^ 1) < 2 ^ (H + 1) := nat_xor_one_lt_pow ht
        have hmod : (target ^^^ 1) % 2 ^ (H + 1) = target ^^^ 1 := Nat.mod_eq_of_lt hxor_lt
        have hsub : ∀ a b (ha : a ≤ FORS_HEIGHT) (hb : b ≤ FORS_HEIGHT)
            x y (hx : x < 2 ^ (FORS_HEIGHT - a)) (hy : y < 2 ^ (FORS_HEIGHT - b)),
            a = b → x = y → pubForsNodeVal hp pos ⟨t, ht_lt⟩ a ha x hx = pubForsNodeVal hp pos ⟨t, ht_lt⟩ b hb y hy := by
          intro a b ha hb x y hx hy hab hxy; subst hab; subst hxy; rfl
        exact hsub _ _ _ _ _ _ _ _ (by omega) (by simp only [hk0, Nat.pow_zero, Nat.div_one]; exact hmod)
      · rw [dif_neg hk0]
        rw [hih.2.1 ⟨k.val - 1, by have := k.isLt; omega⟩]
        have hdiv_eq : (target >>> 1) / 2 ^ (k.val - 1) = target / 2 ^ k.val := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.div_div_eq_div_mul,
            show 2 * 2 ^ (k.val - 1) = 2 ^ ((k.val - 1) + 1) by rw [Nat.pow_succ'],
            show (k.val - 1) + 1 = k.val by omega]
        have hlv_eq : level + 1 + (k.val - 1) = level + k.val := by omega
        have hsub : ∀ a b (ha : a ≤ FORS_HEIGHT) (hb : b ≤ FORS_HEIGHT)
            x y (hx : x < 2 ^ (FORS_HEIGHT - a)) (hy : y < 2 ^ (FORS_HEIGHT - b)),
            a = b → x = y → pubForsNodeVal hp pos ⟨t, ht_lt⟩ a ha x hx = pubForsNodeVal hp pos ⟨t, ht_lt⟩ b hb y hy := by
          intro a b ha hb x y hx hy hab hxy; subst hab; subst hxy; rfl
        exact hsub _ _ _ _ _ _ _ _ hlv_eq (congrArg (· ^^^ 1) hdiv_eq)
    · rw [queryTrace_bind, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · exact hrow.2 q h1
      · rw [queryTrace_bind, queryTrace_pure, Finset.union_empty] at h2
        exact hih.2.2 q h2

private theorem honCache_xmssLeafVal (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (l : Fin HT_LAYERS) (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)))
    (idx : Fin (2 ^ layerHp l.val)) :
    xmssLeafVal hash l.val tree.val idx.val sk =
      pubXmssNodeVal hp l tree 0 (Nat.zero_le _) idx.val (by simp [idx.isLt]) := by
  have h1 := honCache_agrees_xmssNodeVal hp hn sk hash hagree l tree 0 (Nat.zero_le _) idx.val (by simp [idx.isLt])
  rw [← h1]
  unfold xmssLeafVal honXmssNodeVal honWotsCompressQ
  refine congrArg (fun f => hashLoNode (hash (qWotsCompress l.val tree.val idx.val f))) (funext fun j => ?_)
  unfold wotsEndpoint
  have hsk : wotsSkNode hash l.val tree.val idx.val j.val sk =
      honWotsChainVal hash sk l.val tree.val idx.val j.val 0 := rfl
  rw [hsk, honCache_agrees_evalChain hp hn sk hash hagree (⟨l, tree, idx⟩, j) 0 (wotsMaxDigit j.val)
    (by dsimp only; omega), Nat.zero_add]

private theorem honCache_trace_xmssTreeSign (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (l : Fin HT_LAYERS) (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)))
    (target : Fin (2 ^ layerHp l.val)) (d : Node) :
    let res := evalWithAnswerFn hash (xmssTreeSign l.val tree.val target.val d sk)
    res.1 = pubXmssNodeVal hp l tree (layerHp l.val) le_rfl 0 (by simp) ∧
    (∀ k : Fin (layerHp l.val), res.2.1 k =
      pubXmssNodeVal hp l tree k.val (le_of_lt k.isLt) ((target.val / 2 ^ k.val) ^^^ 1) (by
        exact nat_div_pow_lt target.isLt k.isLt)) ∧
    (∀ j : Fin WOTS_LEN, res.2.2 j =
      if hlt : wotsDigit d j.val < wotsMaxDigit j.val then
        hn (.wotsVal ⟨(⟨l, tree, target⟩, j), ⟨wotsDigit d j.val, hlt⟩⟩)
      else
        hashLoNode (hp (.dom9End (⟨l, tree, target⟩, j)))) ∧
    (∀ q ∈ queryTrace hash (xmssTreeSign l.val tree.val target.val d sk),
      honCache hp hn sk q = some (hash q)) := by
  have hleaves_trace : ∀ (rem idx : Nat) (leaves : Fin (2 ^ layerHp l.val) → Node) (wsig : Fin WOTS_LEN → Node),
      idx + rem = 2 ^ layerHp l.val →
      ∀ q ∈ queryTrace hash (xmssLeavesLoop l.val tree.val target.val d sk rem idx leaves wsig),
        honCache hp hn sk q = some (hash q) := by
    intro rem
    induction rem with
    | zero => intro idx leaves wsig _ q hq; rw [xmssLeavesLoop, queryTrace_pure] at hq; cases hq
    | succ rem ih =>
      intro idx leaves wsig hsum q hq
      have hi : idx < 2 ^ layerHp l.val := by omega
      rw [xmssLeavesLoop, dif_pos hi, queryTrace_bind, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · refine honCache_trace_wotsLeafGen hp hn sk hash hagree ⟨l, tree, ⟨idx, hi⟩⟩ _ ?_ q h1
        intro j; split_ifs
        · exact wotsDigit_le d j.val
        · exact Nat.zero_le _
      · exact ih (idx + 1) _ _ (by omega) q h2
  have hev := eval_xmssTreeSign hash l.val tree.val target.val target.isLt d sk
  have hleaves_eq : (fun i : Fin (2 ^ layerHp l.val) => xmssLeafVal hash l.val tree.val i.val sk) =
      (fun i : Fin (2 ^ layerHp l.val) =>
        pubXmssNodeVal hp l tree 0 (Nat.zero_le _) i.val (by simp [i.isLt])) :=
    funext fun i => honCache_xmssLeafVal hp hn sk hash hagree l tree i
  have hm := honCache_merkleReduce_xmss hp hn sk hash hagree l tree (layerHp l.val) 0
    (Nat.zero_add _) target.val target.isLt
  have hl1 : (evalWithAnswerFn hash
      (xmssLeavesLoop l.val tree.val target.val d sk (2 ^ layerHp l.val) 0 (fun _ => 0) (fun _ => 0))).1 =
      (fun i : Fin (2 ^ layerHp l.val) =>
        pubXmssNodeVal hp l tree 0 (Nat.zero_le _) i.val (by simp [i.isLt])) := by
    rw [← hleaves_eq]
    have hgo : ∀ (rem idx : Nat) (leaves : Fin (2 ^ layerHp l.val) → Node) (wsig : Fin WOTS_LEN → Node),
        idx + rem = 2 ^ layerHp l.val →
        (∀ i : Fin (2 ^ layerHp l.val), i.val < idx → leaves i = xmssLeafVal hash l.val tree.val i.val sk) →
        (evalWithAnswerFn hash (xmssLeavesLoop l.val tree.val target.val d sk rem idx leaves wsig)).1 =
          fun i : Fin (2 ^ layerHp l.val) => xmssLeafVal hash l.val tree.val i.val sk := by
      intro rem
      induction rem with
      | zero =>
        intro idx leaves wsig hsum hinv
        rw [xmssLeavesLoop, evalWithAnswerFn_pure]
        exact funext fun i => hinv i (by have := i.isLt; omega)
      | succ rem ih =>
        intro idx leaves wsig hsum hinv
        have hi : idx < 2 ^ layerHp l.val := by omega
        rw [xmssLeavesLoop, dif_pos hi, evalWithAnswerFn_bind]
        have hcap : ∀ j : Fin WOTS_LEN,
            (if idx = target.val then fun j : Fin WOTS_LEN => wotsDigit d j.val else fun _ => 0) j ≤
              wotsMaxDigit j.val := by
          intro j; split_ifs
          · exact wotsDigit_le d j.val
          · exact Nat.zero_le _
        have hwg := (eval_wotsLeafGen hash l.val tree.val idx sk _ hcap).1
        apply ih (idx + 1) _ _ (by omega)
        intro i hilt
        by_cases he : i = ⟨idx, hi⟩
        · subst he; simp only [Function.update_self]; exact hwg
        · rw [Function.update_of_ne he]
          have hne : i.val ≠ idx := fun h => he (Fin.ext h)
          exact hinv i (by omega)
    exact hgo (2 ^ layerHp l.val) 0 _ _ (Nat.zero_add _) (fun _ h => by omega)
  dsimp only
  refine ⟨?_, fun k => ?_, fun j => ?_, fun q hq => ?_⟩
  · rw [hev.1, hleaves_eq]; exact hm.1
  · rw [hev.2.1, hleaves_eq]; simpa using hm.2.1 k
  · rw [hev.2.2 j]
    have hsk : wotsSkNode hash l.val tree.val target.val j.val sk =
        honWotsChainVal hash sk l.val tree.val target.val j.val 0 := rfl
    rw [hsk, honCache_agrees_evalChain hp hn sk hash hagree (⟨l, tree, target⟩, j) 0 (wotsDigit d j.val)
      (by simpa using wotsDigit_le d j.val), Nat.zero_add]
    exact honCache_agrees_wotsChainVal hp hn sk hash hagree (⟨l, tree, target⟩, j) (wotsDigit d j.val)
      (wotsDigit_le d j.val)
  · rw [xmssTreeSign, queryTrace_bind, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · exact hleaves_trace (2 ^ layerHp l.val) 0 _ _ (Nat.zero_add _) q h1
    · rw [hl1, queryTrace_bind, queryTrace_pure, Finset.union_empty] at h2
      exact hm.2.2 q h2

theorem honCache_trace_keygenSpec (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) :
    ∀ q ∈ queryTrace hash (keygenSpec sk), honCache hp hn sk q = some (hash q) := by
  intro q hq
  rw [keygenSpec, queryTrace_bind, queryTrace_pure, Finset.union_empty] at hq
  exact (honCache_trace_xmssTreeSign hp hn sk hash hagree ⟨4, by decide⟩ ⟨0, by decide⟩
    ⟨0, by decide⟩ 0).2.2.2 q hq

attribute [local irreducible] wotsLeafPairs wotsLeafGen merkleReduceRow merkleReduce xmssLeavesLoop xmssTreeSign

private theorem honCache_signTopLeaves (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) :
    evalWithAnswerFn hash (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)) =
      (fun i : Fin (2 ^ 7) =>
        pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val (by simp [layerHp])) ∧
    (∀ q ∈ queryTrace hash (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)),
      honCache hp hn sk q = some (hash q)) := by
  have hgo : ∀ (rem idx : Nat) (leaves : Fin (2 ^ 7) → Node), idx + rem = 2 ^ 7 →
      (∀ i : Fin (2 ^ 7), i.val < idx →
        leaves i = pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val
          (by simp [layerHp])) →
      evalWithAnswerFn hash (signTopLeavesLoop sk rem idx leaves) =
        (fun i : Fin (2 ^ 7) =>
          pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val
            (by simp [layerHp])) ∧
      (∀ q ∈ queryTrace hash (signTopLeavesLoop sk rem idx leaves), honCache hp hn sk q = some (hash q)) := by
    intro rem
    induction rem with
    | zero =>
      intro idx leaves hsum hinv
      refine ⟨?_, fun q hq => by rw [signTopLeavesLoop, queryTrace_pure] at hq; cases hq⟩
      rw [signTopLeavesLoop, evalWithAnswerFn_pure]
      exact funext fun i => hinv i (by have := i.isLt; omega)
    | succ rem ih =>
      intro idx leaves hsum hinv
      have hi : idx < 2 ^ 7 := by omega
      have hwg := eval_wotsLeafGen hash 4 0 idx sk (fun _ => 0) (fun _ => Nat.zero_le _)
      have hleaf : (evalWithAnswerFn hash (wotsLeafGen 4 0 idx sk (fun _ => 0))).1 =
          pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) idx
            (by simpa [layerHp] using hi) := by
        rw [hwg.1]
        exact honCache_xmssLeafVal hp hn sk hash hagree ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨idx, hi⟩
      have hnext := ih (idx + 1) (Function.update leaves ⟨idx, hi⟩
        (evalWithAnswerFn hash (wotsLeafGen 4 0 idx sk (fun _ => 0))).1) (by omega)
        (fun i hilt => by
          by_cases he : i = ⟨idx, hi⟩
          · subst he; simp only [Function.update_self]; exact hleaf
          · rw [Function.update_of_ne he]
            have hne : i.val ≠ idx := fun h => he (Fin.ext h)
            exact hinv i (by omega))
      refine ⟨?_, fun q hq => ?_⟩
      · rw [signTopLeavesLoop, dif_pos hi, evalWithAnswerFn_bind]; exact hnext.1
      · rw [signTopLeavesLoop, dif_pos hi, queryTrace_bind, Finset.mem_union] at hq
        rcases hq with h1 | h2
        · exact honCache_trace_wotsLeafGen hp hn sk hash hagree
            ⟨⟨4, by decide⟩, ⟨0, by decide⟩, ⟨idx, hi⟩⟩ _ (fun _ => Nat.zero_le _) q h1
        · exact hnext.2 q h2
  exact hgo (2 ^ 7) 0 (fun _ => 0) (Nat.zero_add _) (fun _ h => by omega)

attribute [local irreducible] signTopLeavesLoop

private theorem honCache_trace_grindWots (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (a : HtLeafAddr) :
    ∀ q ∈ queryTrace hash (grindWots a.1.val a.2.1.val a.2.2.val (pubChildRoot hp a)),
      honCache hp hn sk q = some (hash q) := by
  have hgo : ∀ rem ctr : Nat, ctr + rem = WOTS_MAX_CTR →
      ∀ q ∈ queryTrace hash (grindWotsLoop a.1.val a.2.1.val a.2.2.val (pubChildRoot hp a) rem ctr),
        honCache hp hn sk q = some (hash q) := by
    intro rem
    induction rem with
    | zero => intro ctr _ q hq; rw [grindWotsLoop, queryTrace_pure] at hq; cases hq
    | succ rem ih =>
      intro ctr hsum q hq
      have hc : ctr < WOTS_MAX_CTR := by omega
      rw [grindWotsLoop, queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode,
        Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with rfl | htail
      · apply in_honCache_of_mem hagree (.dom5 (a, ⟨ctr, hc⟩))
        rcases a with ⟨l, tree, leaf⟩
        dsimp only [pubChildRoot, honQ]
        by_cases hl0 : l.val = 0
        · rw [dif_pos hl0, dif_pos hl0]; rfl
        · rw [dif_neg hl0, dif_neg hl0]
          let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
          let ct : Fin (2 ^ (HT_HEIGHT - layerShift l'.val - layerHp l'.val)) :=
            ⟨tree.val * 2 ^ layerHp l.val + leaf.val, childTree_lt (by omega) tree leaf⟩
          have hfe : ∀ h (hh : h ≤ layerHp l'.val) i (hi : i < 2 ^ (layerHp l'.val - h)),
              pubXmssNodeVal hp l' ct h hh i hi = fXmssNodeVal (honEquiv (hp, hn)) l' ct h hh i hi := by
            intro h; cases h <;> intros <;> rfl
          exact congrArg (qWotsDigest l.val tree.val leaf.val ctr) (hfe (layerHp l'.val) le_rfl 0 (by simp))
      · split_ifs at htail
        · rw [queryTrace_pure] at htail; cases htail
        · exact ih (ctr + 1) (by omega) q htail
  exact hgo WOTS_MAX_CTR 0 (Nat.zero_add _)

attribute [local irreducible] grindWotsLoop grindWots

private theorem honCache_forsPairs (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (pos : ForsPos) (t : Nat) (ht : t < FORS_TREES) (target : Nat) (htgt : target < 2 ^ FORS_HEIGHT) :
    let pres := evalWithAnswerFn hash
      (forsPairsLoop pos.1.val pos.2.val t target sk (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0)
    pres.1 = (fun i : Fin (2 ^ FORS_HEIGHT) =>
      pubForsNodeVal hp pos ⟨t, ht⟩ 0 (Nat.zero_le _) i.val (by simp [i.isLt])) ∧
    pres.2 = hn (.forsSk (pos, ⟨t, ht⟩, ⟨target, htgt⟩)) ∧
    (∀ q ∈ queryTrace hash
        (forsPairsLoop pos.1.val pos.2.val t target sk (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0),
      honCache hp hn sk q = some (hash q)) := by
  have hgo : ∀ (rem p : Nat) (leaves : Fin (2 ^ FORS_HEIGHT) → Node) (chosen : Node),
      p + rem = 2 ^ (FORS_HEIGHT - 1) →
      (∀ i : Fin (2 ^ FORS_HEIGHT), i.val < 2 * p →
        leaves i = pubForsNodeVal hp pos ⟨t, ht⟩ 0 (Nat.zero_le _) i.val (by simp [i.isLt])) →
      (target < 2 * p → chosen = hn (.forsSk (pos, ⟨t, ht⟩, ⟨target, htgt⟩))) →
      (evalWithAnswerFn hash (forsPairsLoop pos.1.val pos.2.val t target sk rem p leaves chosen)).1 =
        (fun i : Fin (2 ^ FORS_HEIGHT) =>
          pubForsNodeVal hp pos ⟨t, ht⟩ 0 (Nat.zero_le _) i.val (by simp [i.isLt])) ∧
      (evalWithAnswerFn hash (forsPairsLoop pos.1.val pos.2.val t target sk rem p leaves chosen)).2 =
        hn (.forsSk (pos, ⟨t, ht⟩, ⟨target, htgt⟩)) ∧
      (∀ q ∈ queryTrace hash (forsPairsLoop pos.1.val pos.2.val t target sk rem p leaves chosen),
        honCache hp hn sk q = some (hash q)) := by
    intro rem
    induction rem with
    | zero =>
      intro p leaves chosen hsum hinv hch
      refine ⟨?_, ?_, fun q hq => by rw [forsPairsLoop, queryTrace_pure] at hq; cases hq⟩
      · rw [forsPairsLoop, evalWithAnswerFn_pure]
        exact funext fun i => hinv i (by have := i.isLt; dsimp [FORS_HEIGHT] at hsum this ⊢; omega)
      · rw [forsPairsLoop, evalWithAnswerFn_pure]
        exact hch (by dsimp [FORS_HEIGHT] at hsum htgt ⊢; omega)
    | succ rem ih =>
      intro p leaves chosen hsum hinv hch
      have hp_lt : p < 2 ^ (FORS_HEIGHT - 1) := by omega
      have h0 : 2 * p < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hp_lt ⊢; omega
      have h1 : 2 * p + 1 < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hp_lt ⊢; omega
      have hdom1 := hagree (honCache_apply_honQ hp hn sk (.dom1 (pos, ⟨t, ht⟩, ⟨p, hp_lt⟩)))
      have hsk0 : hashLoNode (hash (qPrfFors pos.1.val pos.2.val t p sk)) =
          hn (.forsSk (pos, ⟨t, ht⟩, ⟨2 * p, h0⟩)) := by
        have hq : qPrfFors pos.1.val pos.2.val t p sk =
            honQ sk (honEquiv (hp, hn)) (.dom1 (pos, ⟨t, ht⟩, ⟨p, hp_lt⟩)) := rfl
        rw [hq, hdom1]; dsimp only [honEquiv, Equiv.coe_fn_mk]; rw [hashLoNode_append]
      have hsk1 : hashHiNode (hash (qPrfFors pos.1.val pos.2.val t p sk)) =
          hn (.forsSk (pos, ⟨t, ht⟩, ⟨2 * p + 1, h1⟩)) := by
        have hq : qPrfFors pos.1.val pos.2.val t p sk =
            honQ sk (honEquiv (hp, hn)) (.dom1 (pos, ⟨t, ht⟩, ⟨p, hp_lt⟩)) := rfl
        rw [hq, hdom1]; dsimp only [honEquiv, Equiv.coe_fn_mk]; rw [hashHiNode_append]
      have hq0 : qForsLeaf pos.1.val pos.2.val t (2 * p)
            (hashLoNode (hash (qPrfFors pos.1.val pos.2.val t p sk))) =
          honQ sk (honEquiv (hp, hn)) (.dom6 (pos, ⟨t, ht⟩, ⟨2 * p, h0⟩)) := by
        rw [hsk0]; dsimp only [honQ, honEquiv, Equiv.coe_fn_mk]
        rw [if_pos (by omega : (2 * p) % 2 = 0), hashLoNode_append]
        have hfe : (⟨2 * (2 * p / 2), by dsimp [FORS_HEIGHT] at h0 ⊢; omega⟩ : Fin (2 ^ FORS_HEIGHT)) =
            ⟨2 * p, h0⟩ := Fin.ext (by dsimp only; omega)
        rw [hfe]
      have hq1 : qForsLeaf pos.1.val pos.2.val t (2 * p + 1)
            (hashHiNode (hash (qPrfFors pos.1.val pos.2.val t p sk))) =
          honQ sk (honEquiv (hp, hn)) (.dom6 (pos, ⟨t, ht⟩, ⟨2 * p + 1, h1⟩)) := by
        rw [hsk1]; dsimp only [honQ, honEquiv, Equiv.coe_fn_mk]
        rw [if_neg (by omega : (2 * p + 1) % 2 ≠ 0), hashHiNode_append]
        have hfe : (⟨2 * ((2 * p + 1) / 2) + 1, by dsimp [FORS_HEIGHT] at h1 ⊢; omega⟩ : Fin (2 ^ FORS_HEIGHT)) =
            ⟨2 * p + 1, h1⟩ := Fin.ext (by dsimp only; omega)
        rw [hfe]
      have hl0 : hashLoNode (hash (qForsLeaf pos.1.val pos.2.val t (2 * p)
            (hashLoNode (hash (qPrfFors pos.1.val pos.2.val t p sk))))) =
          pubForsNodeVal hp pos ⟨t, ht⟩ 0 (Nat.zero_le _) (2 * p) (by simpa using h0) := by
        rw [hq0, hagree (honCache_apply_honQ hp hn sk (.dom6 (pos, ⟨t, ht⟩, ⟨2 * p, h0⟩)))]; rfl
      have hl1 : hashLoNode (hash (qForsLeaf pos.1.val pos.2.val t (2 * p + 1)
            (hashHiNode (hash (qPrfFors pos.1.val pos.2.val t p sk))))) =
          pubForsNodeVal hp pos ⟨t, ht⟩ 0 (Nat.zero_le _) (2 * p + 1) (by simpa using h1) := by
        rw [hq1, hagree (honCache_apply_honQ hp hn sk (.dom6 (pos, ⟨t, ht⟩, ⟨2 * p + 1, h1⟩)))]; rfl
      have hnext := ih (p + 1)
        (Function.update (Function.update leaves ⟨2 * p, h0⟩
          (hashLoNode (hash (qForsLeaf pos.1.val pos.2.val t (2 * p)
            (hashLoNode (hash (qPrfFors pos.1.val pos.2.val t p sk)))))))
          ⟨2 * p + 1, h1⟩
          (hashLoNode (hash (qForsLeaf pos.1.val pos.2.val t (2 * p + 1)
            (hashHiNode (hash (qPrfFors pos.1.val pos.2.val t p sk)))))))
        (if 2 * p = target then hashLoNode (hash (qPrfFors pos.1.val pos.2.val t p sk))
         else if 2 * p + 1 = target then hashHiNode (hash (qPrfFors pos.1.val pos.2.val t p sk))
         else chosen)
        (by omega)
        (fun i hilt => by
          by_cases he1 : i = ⟨2 * p + 1, h1⟩
          · subst he1; simp only [Function.update_self]; exact hl1
          · rw [Function.update_of_ne he1]
            by_cases he0 : i = ⟨2 * p, h0⟩
            · subst he0; simp only [Function.update_self]; exact hl0
            · rw [Function.update_of_ne he0]
              have hn0 : i.val ≠ 2 * p := fun h => he0 (Fin.ext h)
              have hn1 : i.val ≠ 2 * p + 1 := fun h => he1 (Fin.ext h)
              exact hinv i (by omega))
        (fun htlt => by
          by_cases he0 : 2 * p = target
          · rw [if_pos he0, hsk0]
            exact congrArg (fun x => hn (.forsSk (pos, ⟨t, ht⟩, x))) (Fin.ext he0)
          · rw [if_neg he0]
            by_cases he1 : 2 * p + 1 = target
            · rw [if_pos he1, hsk1]
              exact congrArg (fun x => hn (.forsSk (pos, ⟨t, ht⟩, x))) (Fin.ext he1)
            · rw [if_neg he1]; exact hch (by omega))
      refine ⟨?_, ?_, fun q hq => ?_⟩
      · rw [forsPairsLoop, dif_pos hp_lt, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
          evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
        exact hnext.1
      · rw [forsPairsLoop, dif_pos hp_lt, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
          evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
        exact hnext.2.1
      · rw [forsPairsLoop, dif_pos hp_lt, queryTrace_bind, queryTrace_queryH, evalWithAnswerFn_queryH,
          Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with rfl | hq1
        · exact in_honCache_of_mem hagree (.dom1 (pos, ⟨t, ht⟩, ⟨p, hp_lt⟩)) rfl
        · rw [queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode,
            Finset.mem_union, Finset.mem_singleton] at hq1
          rcases hq1 with rfl | hq2
          · exact in_honCache_of_mem hagree (.dom6 (pos, ⟨t, ht⟩, ⟨2 * p, h0⟩)) hq0
          · rw [queryTrace_bind, queryTrace_hashNode, evalWithAnswerFn_hashNode,
              Finset.mem_union, Finset.mem_singleton] at hq2
            rcases hq2 with rfl | hq3
            · exact in_honCache_of_mem hagree (.dom6 (pos, ⟨t, ht⟩, ⟨2 * p + 1, h1⟩)) hq1
            · exact hnext.2.2 q hq3
  exact hgo (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0 (Nat.zero_add _)
    (fun _ h => by omega) (fun h => by omega)

attribute [local irreducible] forsPairsLoop

private lemma triple_1 {α β γ : Type} (a : α) (b : β) (c : γ) : (a, b, c).1 = a := rfl
private lemma triple_21 {α β γ : Type} (a : α) (b : β) (c : γ) : (a, b, c).2.1 = b := rfl
private lemma triple_22 {α β γ : Type} (a : α) (b : β) (c : γ) : (a, b, c).2.2 = c := rfl

private lemma grindWots_congr {l₁ l₂ t₁ t₂ lf₁ lf₂ : Nat} {r₁ r₂ : Node}
    (hl : l₁ = l₂) (ht : t₁ = t₂) (hlf : lf₁ = lf₂) (hr : r₁ = r₂) :
    grindWots l₁ t₁ lf₁ r₁ = grindWots l₂ t₂ lf₂ r₂ := by
  subst hl; subst ht; subst hlf; subst hr; rfl

private lemma wotsLeafGen_congr {l₁ l₂ t₁ t₂ lf₁ lf₂ : Nat} {sk : SecretKey} {cap : Fin WOTS_LEN → Nat}
    (hl : l₁ = l₂) (ht : t₁ = t₂) (hlf : lf₁ = lf₂) :
    wotsLeafGen l₁ t₁ lf₁ sk cap = wotsLeafGen l₂ t₂ lf₂ sk cap := by
  subst hl; subst ht; subst hlf; rfl

private theorem honCache_forsSign (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (pos : ForsPos) (forsIdx : Fin FORS_TREES → Nat) (hidx : ∀ t, forsIdx t < 2 ^ FORS_HEIGHT) :
    let res := evalWithAnswerFn hash (forsSign pos.1.val pos.2.val forsIdx sk)
    res.1 = pubForsRoot hp pos ∧
    (∀ t : Fin FORS_TREES, res.2.1 t = hn (.forsSk (pos, t, ⟨forsIdx t, hidx t⟩))) ∧
    (∀ (t : Fin FORS_TREES) (k : Fin FORS_HEIGHT), res.2.2 t k =
      pubForsNodeVal hp pos t k.val (le_of_lt k.isLt) ((forsIdx t / 2 ^ k.val) ^^^ 1)
        (nat_div_pow_lt (hidx t) k.isLt)) ∧
    (∀ q ∈ queryTrace hash (forsSign pos.1.val pos.2.val forsIdx sk),
      honCache hp hn sk q = some (hash q)) := by
  have htrees : ∀ (rem t : Nat) (roots sks : Fin FORS_TREES → Node)
      (auths : Fin FORS_TREES → Fin FORS_HEIGHT → Node), t + rem = FORS_TREES →
      (∀ i : Fin FORS_TREES, i.val < t →
        roots i = pubForsNodeVal hp pos i FORS_HEIGHT le_rfl 0 (by simp) ∧
        sks i = hn (.forsSk (pos, i, ⟨forsIdx i, hidx i⟩)) ∧
        ∀ k : Fin FORS_HEIGHT, auths i k =
          pubForsNodeVal hp pos i k.val (le_of_lt k.isLt) ((forsIdx i / 2 ^ k.val) ^^^ 1)
            (nat_div_pow_lt (hidx i) k.isLt)) →
      let tr := evalWithAnswerFn hash (forsTreesLoop pos.1.val pos.2.val forsIdx sk rem t roots sks auths)
      (∀ i : Fin FORS_TREES,
        tr.1 i = pubForsNodeVal hp pos i FORS_HEIGHT le_rfl 0 (by simp) ∧
        tr.2.1 i = hn (.forsSk (pos, i, ⟨forsIdx i, hidx i⟩)) ∧
        ∀ k : Fin FORS_HEIGHT, tr.2.2 i k =
          pubForsNodeVal hp pos i k.val (le_of_lt k.isLt) ((forsIdx i / 2 ^ k.val) ^^^ 1)
            (nat_div_pow_lt (hidx i) k.isLt)) ∧
      (∀ q ∈ queryTrace hash (forsTreesLoop pos.1.val pos.2.val forsIdx sk rem t roots sks auths),
        honCache hp hn sk q = some (hash q)) := by
    intro rem
    induction rem with
    | zero =>
      intro t roots sks auths hsum hinv
      refine ⟨fun i => ?_, fun q hq => by rw [forsTreesLoop, queryTrace_pure] at hq; cases hq⟩
      rw [forsTreesLoop, evalWithAnswerFn_pure]
      exact hinv i (by have := i.isLt; omega)
    | succ rem ih =>
      intro t roots sks auths hsum hinv
      have ht : t < FORS_TREES := by omega
      have hp_t := honCache_forsPairs hp hn sk hash hagree pos t ht (forsIdx ⟨t, ht⟩) (hidx ⟨t, ht⟩)
      have hm_t := honCache_merkleReduce_fors hp hn sk hash hagree pos t ht FORS_HEIGHT 0
        (Nat.zero_add _) (forsIdx ⟨t, ht⟩) (hidx ⟨t, ht⟩)
        (evalWithAnswerFn hash (forsPairsLoop pos.1.val pos.2.val t (forsIdx ⟨t, ht⟩) sk
          (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0)).1
        (fun i => congrFun hp_t.1 i)
      have hinv_next : ∀ i : Fin FORS_TREES, i.val < t + 1 →
          Function.update roots ⟨t, ht⟩ (evalWithAnswerFn hash
            (merkleReduce (qForsNode pos.1.val pos.2.val t) FORS_HEIGHT 0
              (evalWithAnswerFn hash (forsPairsLoop pos.1.val pos.2.val t (forsIdx ⟨t, ht⟩) sk
                (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0)).1 (forsIdx ⟨t, ht⟩))).1 i =
            pubForsNodeVal hp pos i FORS_HEIGHT le_rfl 0 (by simp) ∧
          Function.update sks ⟨t, ht⟩ (evalWithAnswerFn hash
            (forsPairsLoop pos.1.val pos.2.val t (forsIdx ⟨t, ht⟩) sk
              (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0)).2 i =
            hn (.forsSk (pos, i, ⟨forsIdx i, hidx i⟩)) ∧
          ∀ k : Fin FORS_HEIGHT,
            Function.update auths ⟨t, ht⟩ (evalWithAnswerFn hash
              (merkleReduce (qForsNode pos.1.val pos.2.val t) FORS_HEIGHT 0
                (evalWithAnswerFn hash (forsPairsLoop pos.1.val pos.2.val t (forsIdx ⟨t, ht⟩) sk
                  (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0)).1 (forsIdx ⟨t, ht⟩))).2 i k =
              pubForsNodeVal hp pos i k.val (le_of_lt k.isLt) ((forsIdx i / 2 ^ k.val) ^^^ 1)
                (nat_div_pow_lt (hidx i) k.isLt) := by
        intro i hilt
        by_cases he : i = ⟨t, ht⟩
        · subst he
          simp only [Function.update_self]
          exact ⟨hm_t.1, hp_t.2.1, fun k => by simpa only [Nat.zero_add] using hm_t.2.1 k⟩
        · rw [Function.update_of_ne he, Function.update_of_ne he, Function.update_of_ne he]
          have hne : i.val ≠ t := fun h => he (Fin.ext h)
          exact hinv i (by omega)
      have hstep_eq : forsTreesLoop pos.1.val pos.2.val forsIdx sk (rem + 1) t roots sks auths = (do
          let pres ← forsPairsLoop pos.1.val pos.2.val t (forsIdx ⟨t, ht⟩) sk (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0
          let mres ← merkleReduce (qForsNode pos.1.val pos.2.val t) FORS_HEIGHT 0 pres.1 (forsIdx ⟨t, ht⟩)
          forsTreesLoop pos.1.val pos.2.val forsIdx sk rem (t + 1)
            (Function.update roots ⟨t, ht⟩ mres.1)
            (Function.update sks ⟨t, ht⟩ pres.2)
            (Function.update auths ⟨t, ht⟩ mres.2)) := by
        rw [forsTreesLoop, dif_pos ht]
      have hnext := ih (t + 1) _ _ _ (by omega) hinv_next
      refine ⟨fun i => ?_, fun q hq => ?_⟩
      · rw [hstep_eq, evalWithAnswerFn_bind, evalWithAnswerFn_bind]
        exact hnext.1 i
      · rw [hstep_eq, queryTrace_bind, Finset.mem_union] at hq
        rcases hq with h1 | h2
        · exact hp_t.2.2 q h1
        · rw [queryTrace_bind, Finset.mem_union] at h2
          rcases h2 with h2a | h2b
          · exact hm_t.2.2 q h2a
          · exact hnext.2 q h2b
  have hall := htrees FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (Nat.zero_add _)
    (fun _ h => by omega)
  have hroots : (evalWithAnswerFn hash
      (forsTreesLoop pos.1.val pos.2.val forsIdx sk FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0))).1 =
      fun t : Fin FORS_TREES => fForsNodeVal (honEquiv (hp, hn)) pos t FORS_HEIGHT le_rfl 0 (by simp) := by
    funext t; rw [(hall.1 t).1]; rfl
  have hq8 : qForsCompress pos.1.val pos.2.val
      (evalWithAnswerFn hash
        (forsTreesLoop pos.1.val pos.2.val forsIdx sk FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0))).1 =
      honQ sk (honEquiv (hp, hn)) (.dom8 pos) := by
    rw [hroots]; rfl
  dsimp only
  rw [forsSign, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode, evalWithAnswerFn_pure]
  refine ⟨?_, ?_, ?_, fun q hq => ?_⟩
  · rw [triple_1, hq8, hagree (honCache_apply_honQ hp hn sk (.dom8 pos))]; rfl
  · rw [triple_21]; exact fun t => (hall.1 t).2.1
  · rw [triple_22]; exact fun t k => (hall.1 t).2.2 k
  · rw [queryTrace_bind, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · exact hall.2 q h1
    · rw [queryTrace_bind, queryTrace_hashNode, queryTrace_pure, Finset.union_empty,
        Finset.mem_singleton] at h2
      subst h2
      exact in_honCache_of_mem hagree (.dom8 pos) hq8

attribute [local irreducible] forsTreesLoop forsSign

/-- Tail of `signSpec` after `(topLeaves, topTree, r, mHash, grindPow)`. -/
def signSpecTail (sk : SecretKey) (topLeaves : Fin (2 ^ 7) → Node)
    (r : Node) (gCtr : BitVec 32) (dig : BitVec 256) : OracleComp HashSpec (Option Sig) := do
  let pos := digestPos dig
  let tree0 := layerTree pos 0
  let leaf0 := layerLeaf pos 0
  let forsIdx : Fin FORS_TREES → Nat := fun t => digestForsIdx dig t.val
  let forsRes ← forsSign tree0 leaf0 forsIdx sk
  let some (root4, wsigs4, auths4, wctrs4) ←
    signLayersLoop sk pos 4 0 forsRes.1 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) | return none
  let leaf4 := layerLeaf pos 4
  let some (wctr4, d4) ← grindWots 4 0 leaf4 root4 | return none
  let w4 ← wotsLeafGen 4 0 leaf4 sk (fun j => wotsDigit d4 j.val)
  let m4 ← merkleReduce (qXmssNode 4 0) 7 0 topLeaves leaf4
  let wsigsFinal := Function.update wsigs4 ⟨4, by decide⟩ w4.2
  let wctrsFinal := Function.update wctrs4 ⟨4, by decide⟩ wctr4
  let authsFinal : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
    if heq : i = ⟨4, by decide⟩ then heq ▸ m4.2 else auths4 i
  return some {
    r := r
    forsSk := forsRes.2.1
    forsAuth := forsRes.2.2
    wotsSig := wsigsFinal
    htAuth := authsFinal
    gCtr := gCtr
    wctr := wctrsFinal
  }

private theorem signSpec_eq_decomposed (sk : SecretKey) (msg : Message) :
    signSpec sk msg = (do
      let topLeaves ← signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)
      let topTree ← merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0
      let r ← hashNode (qPrfMsg sk msg)
      let mHash ← queryH (qPrehash topTree.1 msg)
      match ← grindPow r mHash with
      | none => return none
      | some (gCtr, dig) => signSpecTail sk topLeaves r gCtr dig) := by
  unfold signSpec signSpecTail
  refine bind_congr fun topLeaves => bind_congr fun topTree => bind_congr fun r =>
    bind_congr fun mHash => bind_congr fun gp => ?_
  cases gp <;> rfl

private theorem htLeaf_of_pos_childRoot (hp : PubTable) (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT)
    (l : Fin HT_LAYERS) :
    pubChildRoot hp (htLeafOfPos pos hpos l) =
      if _hl0 : l.val = 0 then pubForsRoot hp (pos0OfPos pos hpos)
      else
        let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
        pubXmssNodeVal hp l' (htLeafOfPos pos hpos l').2.1 (layerHp l'.val) le_rfl 0 (by simp) := by
  dsimp only [pubChildRoot, htLeafOfPos, pos0OfPos]
  by_cases hl0 : l.val = 0
  · rw [dif_pos hl0, dif_pos hl0]
    congr 1
    apply Prod.ext
    · exact Fin.ext (congrArg (layerTree pos) hl0)
    · exact Fin.ext (congrArg (layerLeaf pos) hl0)
  · rw [dif_neg hl0, dif_neg hl0]
    have htree_eq : layerTree pos l.val * 2 ^ layerHp l.val + layerLeaf pos l.val =
        layerTree pos (l.val - 1) := by
      have hlt := l.isLt
      unfold HT_LAYERS at hlt
      interval_cases hl : l.val
      · exact absurd rfl hl0
      · unfold layerTree layerLeaf layerHp
        simp only [show (1 : Nat) < 4 by decide, show (0 : Nat) < 4 by decide,
          show (1 : Nat) ≠ 4 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
        have := Nat.div_add_mod (pos / 2 ^ 9) (2 ^ 9)
        rw [Nat.div_div_eq_div_mul] at this
        have h18 : 2 ^ 9 * 2 ^ 9 = 2 ^ 18 := by decide
        rw [h18] at this; omega
      · unfold layerTree layerLeaf layerHp
        simp only [show (2 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
          show (2 : Nat) ≠ 4 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
        have := Nat.div_add_mod (pos / 2 ^ 18) (2 ^ 9)
        rw [Nat.div_div_eq_div_mul] at this
        have h27 : 2 ^ 18 * 2 ^ 9 = 2 ^ 27 := by decide
        rw [h27] at this; omega
      · unfold layerTree layerLeaf layerHp
        simp only [show (3 : Nat) < 4 by decide, show (2 : Nat) < 4 by decide,
          show (3 : Nat) ≠ 4 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
        have := Nat.div_add_mod (pos / 2 ^ 27) (2 ^ 9)
        rw [Nat.div_div_eq_div_mul] at this
        have h36 : 2 ^ 27 * 2 ^ 9 = 2 ^ 36 := by decide
        rw [h36] at this; omega
      · unfold layerTree layerLeaf layerHp
        simp only [show ¬ (4 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
          ↓reduceIte, Nat.shiftRight_eq_div_pow]
        have hdiv : pos / 2 ^ 36 < 128 := by
          apply Nat.div_lt_of_lt_mul
          have h43 : 2 ^ 36 * 128 = 2 ^ HT_HEIGHT := by decide
          rw [h43]; exact hpos
        rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hdiv]
    congr 1
    exact Fin.ext htree_eq

private theorem honCache_signSpecTail (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash)
    (r : Node) (gCtr : BitVec 32) (dig : BitVec 256) :
    let topLeaves : Fin (2 ^ 7) → Node := fun i =>
      pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val (by simp [layerHp])
    evalWithAnswerFn hash (signSpecTail sk topLeaves r gCtr dig) =
      makeSigOpt hp hn r gCtr dig ∧
    (∀ q ∈ queryTrace hash (signSpecTail sk topLeaves r gCtr dig),
      honCache hp hn sk q = some (hash q)) := by
  have hpos : digestPos dig < 2 ^ HT_HEIGHT := digestPos_lt dig
  let topLeaves : Fin (2 ^ 7) → Node := fun i =>
    pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val (by simp [layerHp])
  let htLeaf := htLeafOfPos (digestPos dig) hpos
  let pos0 := pos0OfPos (digestPos dig) hpos
  have hfors :
      let res := evalWithAnswerFn hash
        (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
          (fun t => digestForsIdx dig t.val) sk)
      res.1 = pubForsRoot hp pos0 ∧
      (∀ t : Fin FORS_TREES, res.2.1 t = hn (.forsSk (pos0, t, ⟨digestForsIdx dig t.val, digestForsIdx_lt dig t.val⟩))) ∧
      (∀ (t : Fin FORS_TREES) (k : Fin FORS_HEIGHT), res.2.2 t k =
        pubForsNodeVal hp pos0 t k.val (le_of_lt k.isLt) ((digestForsIdx dig t.val / 2 ^ k.val) ^^^ 1)
          (nat_div_pow_lt (digestForsIdx_lt dig t.val) k.isLt)) ∧
      (∀ q ∈ queryTrace hash
          (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
            (fun t => digestForsIdx dig t.val) sk),
        honCache hp hn sk q = some (hash q)) := by
    have h := honCache_forsSign hp hn sk hash hagree pos0
      (fun t => digestForsIdx dig t.val) (fun t => digestForsIdx_lt dig t.val)
    have hfs : forsSign pos0.1.val pos0.2.val (fun t => digestForsIdx dig t.val) sk =
        forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
          (fun t => digestForsIdx dig t.val) sk := by
      congr 1
    rw [hfs] at h
    exact h
  have hcr : ∀ l : Fin HT_LAYERS, pubChildRoot hp (htLeaf l) =
      if hl0 : l.val = 0 then pubForsRoot hp pos0
      else
        let l' : Fin HT_LAYERS := ⟨l.val - 1, by have := l.isLt; omega⟩
        pubXmssNodeVal hp l' (htLeaf l').2.1 (layerHp l'.val) le_rfl 0 (by simp) :=
    fun l => htLeaf_of_pos_childRoot hp (digestPos dig) hpos l
  have hcr0 : pubForsRoot hp pos0 = pubChildRoot hp (htLeaf ⟨0, by decide⟩) := by
    rw [hcr ⟨0, by decide⟩, dif_pos rfl]
  have hcr_succ : ∀ (l : Nat) (hl : l < 4),
      pubXmssNodeVal hp ⟨l, by dsimp [HT_LAYERS]; omega⟩ (htLeaf ⟨l, by dsimp [HT_LAYERS]; omega⟩).2.1
          (layerHp l) le_rfl 0 (by simp) =
        pubChildRoot hp (htLeaf ⟨l + 1, by dsimp [HT_LAYERS]; omega⟩) := by
    intro l hl
    rw [hcr ⟨l + 1, by dsimp [HT_LAYERS]; omega⟩, dif_neg (by dsimp only; omega)]
    rfl
  -- Inductive characterization of `signLayersLoop` for arbitrary remaining layers `rem` (`l + rem = 4`)
  have hloop : ∀ (rem l : Nat) (hsum : l + rem = 4)
      (wsigs : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (auths : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wctrs : Fin HT_LAYERS → BitVec 16),
      (∀ i : Fin HT_LAYERS, i.val < l →
        ∀ p, pubGrindWots hp (htLeaf i) = some p →
          wctrs i = p.1 ∧
          (∀ j : Fin WOTS_LEN, wsigs i j =
            if hlt : wotsDigit p.2 j.val < wotsMaxDigit j.val then
              hn (.wotsVal ⟨(htLeaf i, j), ⟨wotsDigit p.2 j.val, hlt⟩⟩)
            else hashLoNode (hp (.dom9End (htLeaf i, j)))) ∧
          (∀ k : Fin (layerHp i.val), auths i k =
            pubXmssNodeVal hp i (htLeaf i).2.1 k.val (le_of_lt k.isLt)
              ((layerLeaf (digestPos dig) i.val / 2 ^ k.val) ^^^ 1)
              (nat_div_pow_lt (layerLeaf_lt (digestPos dig) i.val) k.isLt))) →
      let sl := signLayersLoop sk (digestPos dig) rem l (pubChildRoot hp (htLeaf ⟨l, by dsimp [HT_LAYERS]; omega⟩))
        wsigs auths wctrs
      (∀ q ∈ queryTrace hash sl, honCache hp hn sk q = some (hash q)) ∧
      ((∀ i : Fin HT_LAYERS, l ≤ i.val → i.val < 4 → (pubGrindWots hp (htLeaf i)).isSome = true) →
        ∃ res, evalWithAnswerFn hash sl = some res ∧
          res.1 = pubChildRoot hp (htLeaf ⟨4, by decide⟩) ∧
          (∀ i : Fin HT_LAYERS, i.val < 4 →
            ∀ p, pubGrindWots hp (htLeaf i) = some p →
              res.2.2.2 i = p.1 ∧
              (∀ j : Fin WOTS_LEN, res.2.1 i j =
                if hlt : wotsDigit p.2 j.val < wotsMaxDigit j.val then
                  hn (.wotsVal ⟨(htLeaf i, j), ⟨wotsDigit p.2 j.val, hlt⟩⟩)
                else hashLoNode (hp (.dom9End (htLeaf i, j)))) ∧
              (∀ k : Fin (layerHp i.val), res.2.2.1 i k =
                pubXmssNodeVal hp i (htLeaf i).2.1 k.val (le_of_lt k.isLt)
                  ((layerLeaf (digestPos dig) i.val / 2 ^ k.val) ^^^ 1)
                  (nat_div_pow_lt (layerLeaf_lt (digestPos dig) i.val) k.isLt)))) ∧
      ((∃ i : Fin HT_LAYERS, l ≤ i.val ∧ i.val < 4 ∧ pubGrindWots hp (htLeaf i) = none) →
        evalWithAnswerFn hash sl = none) := by
    intro rem
    induction rem with
    | zero =>
      intro l hsum wsigs auths wctrs hinv
      have hl4 : l = 4 := by omega
      subst hl4
      refine ⟨fun q hq => (by rw [signLayersLoop, queryTrace_pure] at hq; cases hq),
        fun _ => ⟨_, (by rw [signLayersLoop, evalWithAnswerFn_pure]), rfl, hinv⟩,
        fun ⟨i, hi1, hi2, _⟩ => by omega⟩
    | succ rem ih =>
      intro l hsum wsigs auths wctrs hinv
      have hl4 : l < 4 := by omega
      have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
      let lFin : Fin HT_LAYERS := ⟨l, hl5⟩
      have hgw_ev : evalWithAnswerFn hash
          (grindWots l (layerTree (digestPos dig) l) (layerLeaf (digestPos dig) l) (pubChildRoot hp (htLeaf lFin))) =
          pubGrindWots hp (htLeaf lFin) := by
        have h := honCache_agrees_grindWots hp hn sk hash hagree (htLeaf lFin)
        rw [grindWots_congr (rfl : (htLeaf lFin).1.val = l)
          (rfl : (htLeaf lFin).2.1.val = layerTree (digestPos dig) l)
          (rfl : (htLeaf lFin).2.2.val = layerLeaf (digestPos dig) l) rfl] at h
        exact h
      have hgw_tr : ∀ q ∈ queryTrace hash
          (grindWots l (layerTree (digestPos dig) l) (layerLeaf (digestPos dig) l) (pubChildRoot hp (htLeaf lFin))),
          honCache hp hn sk q = some (hash q) := by
        have h := honCache_trace_grindWots hp hn sk hash hagree (htLeaf lFin)
        rw [grindWots_congr (rfl : (htLeaf lFin).1.val = l)
          (rfl : (htLeaf lFin).2.1.val = layerTree (digestPos dig) l)
          (rfl : (htLeaf lFin).2.2.val = layerLeaf (digestPos dig) l) rfl] at h
        exact h
      cases hgl : pubGrindWots hp (htLeaf lFin) with
      | none =>
        refine ⟨fun q hq => ?_, fun hall => ?_, fun _ => ?_⟩
        · rw [signLayersLoop, dif_pos hl4, queryTrace_bind, Finset.mem_union] at hq
          rcases hq with h1 | h2
          · exact hgw_tr q h1
          · rw [hgw_ev, hgl, queryTrace_pure] at h2; cases h2
        · have hs := hall lFin le_rfl hl4; rw [hgl] at hs; cases hs
        · rw [signLayersLoop, dif_pos hl4, evalWithAnswerFn_bind, hgw_ev, hgl, evalWithAnswerFn_pure]
      | some p =>
        have hx := honCache_trace_xmssTreeSign hp hn sk hash hagree lFin (htLeaf lFin).2.1 (htLeaf lFin).2.2 p.2
        dsimp only [htLeaf, htLeafOfPos, lFin] at hx
        have hroot_next : (evalWithAnswerFn hash
            (xmssTreeSign l (layerTree (digestPos dig) l) (layerLeaf (digestPos dig) l) p.2 sk)).1 =
            pubChildRoot hp (htLeaf ⟨l + 1, by dsimp [HT_LAYERS]; omega⟩) := by
          rw [hx.1]; exact hcr_succ l hl4
        let xres := evalWithAnswerFn hash
          (xmssTreeSign l (layerTree (digestPos dig) l) (layerLeaf (digestPos dig) l) p.2 sk)
        let wsigs' := Function.update wsigs lFin xres.2.2
        let wctrs' := Function.update wctrs lFin p.1
        let auths' : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
          if heq : i = lFin then heq ▸ xres.2.1 else auths i
        have hinv' : ∀ i : Fin HT_LAYERS, i.val < l + 1 →
            ∀ q, pubGrindWots hp (htLeaf i) = some q →
              wctrs' i = q.1 ∧
              (∀ j : Fin WOTS_LEN, wsigs' i j =
                if hlt : wotsDigit q.2 j.val < wotsMaxDigit j.val then
                  hn (.wotsVal ⟨(htLeaf i, j), ⟨wotsDigit q.2 j.val, hlt⟩⟩)
                else hashLoNode (hp (.dom9End (htLeaf i, j)))) ∧
              (∀ k : Fin (layerHp i.val), auths' i k =
                pubXmssNodeVal hp i (htLeaf i).2.1 k.val (le_of_lt k.isLt)
                  ((layerLeaf (digestPos dig) i.val / 2 ^ k.val) ^^^ 1)
                  (nat_div_pow_lt (layerLeaf_lt (digestPos dig) i.val) k.isLt)) := by
          intro i hilt q hqi
          by_cases hei : i = lFin
          · subst hei
            rw [hgl] at hqi; cases hqi
            refine ⟨by simp [wctrs'],
              fun j => by simp only [wsigs', xres, Function.update_self, hx.2.2.1 j]; rfl,
              fun k => by dsimp only [auths']; rw [dif_pos rfl]; exact hx.2.1 k⟩
          · have hlt : i.val < l := by
              have hne : i.val ≠ l := fun h => hei (Fin.ext h)
              omega
            have ho := hinv i hlt q hqi
            refine ⟨by simp [wctrs', Function.update_of_ne hei, ho.1],
              fun j => by simp [wsigs', Function.update_of_ne hei, ho.2.1 j],
              fun k => by dsimp only [auths']; rw [dif_neg hei]; exact ho.2.2 k⟩
        have hrec := ih (l + 1) (by omega) wsigs' auths' wctrs' hinv'
        refine ⟨fun q hq => ?_, fun hall => ?_, fun ⟨i, hi1, hi2, hnone⟩ => ?_⟩
        · rw [signLayersLoop, dif_pos hl4, queryTrace_bind, Finset.mem_union] at hq
          rcases hq with h1 | h2
          · exact hgw_tr q h1
          · rw [hgw_ev, hgl, queryTrace_bind, Finset.mem_union] at h2
            rcases h2 with h2a | h2b
            · exact hx.2.2.2 q h2a
            · rw [hroot_next] at h2b
              exact hrec.1 q h2b
        · obtain ⟨res, hres_ev, hres_r, hres_p⟩ := hrec.2.1 (fun i hi1 hi2 => hall i (by omega) hi2)
          refine ⟨res, ?_, hres_r, hres_p⟩
          rw [signLayersLoop, dif_pos hl4, evalWithAnswerFn_bind, hgw_ev, hgl,
            evalWithAnswerFn_bind, hroot_next]
          exact hres_ev
        · have hne : i.val ≠ l := by
            intro he; have : i = lFin := Fin.ext he; subst this; rw [hgl] at hnone; cases hnone
          rw [signLayersLoop, dif_pos hl4, evalWithAnswerFn_bind, hgw_ev, hgl,
            evalWithAnswerFn_bind, hroot_next]
          exact hrec.2.2 ⟨i, by omega, hi2, hnone⟩
  have hlay := hloop 4 0 rfl (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ h => by omega)
  have hlt4 : layerTree (digestPos dig) 4 = 0 := by unfold layerTree; simp
  let a4 : HtLeafAddr := ⟨⟨4, by decide⟩, ⟨0, by decide⟩, ⟨layerLeaf (digestPos dig) 4, layerLeaf_lt (digestPos dig) 4⟩⟩
  have h4_eq : htLeaf ⟨4, by decide⟩ = a4 := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    · exact hlt4
    · rfl
  have h4_ev : evalWithAnswerFn hash
      (grindWots 4 0 (layerLeaf (digestPos dig) 4) (pubChildRoot hp (htLeaf ⟨4, by decide⟩))) =
      pubGrindWots hp (htLeaf ⟨4, by decide⟩) := by
    rw [h4_eq]
    have h := honCache_agrees_grindWots hp hn sk hash hagree a4
    rw [grindWots_congr (rfl : a4.1.val = 4) (rfl : a4.2.1.val = 0)
      (rfl : a4.2.2.val = layerLeaf (digestPos dig) 4) rfl] at h
    exact h
  have h4_tr : ∀ q ∈ queryTrace hash
      (grindWots 4 0 (layerLeaf (digestPos dig) 4) (pubChildRoot hp (htLeaf ⟨4, by decide⟩))),
      honCache hp hn sk q = some (hash q) := by
    rw [h4_eq]
    have h := honCache_trace_grindWots hp hn sk hash hagree a4
    rw [grindWots_congr (rfl : a4.1.val = 4) (rfl : a4.2.1.val = 0)
      (rfl : a4.2.2.val = layerLeaf (digestPos dig) 4) rfl] at h
    exact h
  by_cases hall4 : ∀ i : Fin HT_LAYERS, i.val < 4 → (pubGrindWots hp (htLeaf i)).isSome = true
  · obtain ⟨⟨root4, wsigs4, auths4, wctrs4⟩, hres4_ev, hres4_r, hres4_p⟩ := hlay.2.1 (fun i _ hi => hall4 i hi)
    dsimp only at hres4_r hres4_p
    obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp (hall4 ⟨0, by decide⟩ (by decide))
    obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.mp (hall4 ⟨1, by decide⟩ (by decide))
    obtain ⟨p2, hp2⟩ := Option.isSome_iff_exists.mp (hall4 ⟨2, by decide⟩ (by decide))
    obtain ⟨p3, hp3⟩ := Option.isSome_iff_exists.mp (hall4 ⟨3, by decide⟩ (by decide))
    cases hg4 : pubGrindWots hp (htLeaf ⟨4, by decide⟩) with
    | none =>
      refine ⟨?_, fun q hq => ?_⟩
      · unfold signSpecTail makeSigOpt
        rw [evalWithAnswerFn_bind, hfors.1, hcr0, evalWithAnswerFn_bind, hres4_ev]
        dsimp only
        rw [hres4_r, evalWithAnswerFn_bind, h4_ev, hg4, evalWithAnswerFn_pure, hp0, hp1, hp2, hp3]
      · unfold signSpecTail at hq
        rw [queryTrace_bind, Finset.mem_union] at hq
        rcases hq with ha | hb
        · exact hfors.2.2.2 q ha
        · rw [hfors.1, hcr0, queryTrace_bind, Finset.mem_union] at hb
          rcases hb with hb1 | hb2
          · exact hlay.1 q hb1
          · rw [hres4_ev] at hb2; dsimp only at hb2
            rw [hres4_r, queryTrace_bind, Finset.mem_union] at hb2
            rcases hb2 with hc1 | hc2
            · exact h4_tr q hc1
            · rw [h4_ev, hg4, queryTrace_pure] at hc2; cases hc2
    | some p4 =>
      have hw4_ev := eval_wotsLeafGen hash 4 0 (layerLeaf (digestPos dig) 4) sk
        (fun j => wotsDigit p4.2 j.val) (fun j => wotsDigit_le p4.2 j.val)
      have hw4_tr : ∀ q ∈ queryTrace hash (wotsLeafGen 4 0 (layerLeaf (digestPos dig) 4) sk (fun j => wotsDigit p4.2 j.val)),
          honCache hp hn sk q = some (hash q) := by
        have h := honCache_trace_wotsLeafGen hp hn sk hash hagree a4
          (fun j => wotsDigit p4.2 j.val) (fun j => wotsDigit_le p4.2 j.val)
        rw [wotsLeafGen_congr (rfl : a4.1.val = 4) (rfl : a4.2.1.val = 0)
          (rfl : a4.2.2.val = layerLeaf (digestPos dig) 4)] at h
        exact h
      have hm4 := honCache_merkleReduce_xmss hp hn sk hash hagree ⟨4, by decide⟩ ⟨0, by decide⟩
        7 0 (by decide) (layerLeaf (digestPos dig) 4)
        (by have := layerLeaf_lt (digestPos dig) 4; unfold layerHp at this; simpa using this)
      refine ⟨?_, fun q hq => ?_⟩
      · unfold signSpecTail makeSigOpt
        rw [evalWithAnswerFn_bind, hfors.1, hcr0, evalWithAnswerFn_bind, hres4_ev]
        dsimp only
        rw [hres4_r, evalWithAnswerFn_bind, h4_ev, hg4, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
          evalWithAnswerFn_pure, hp0, hp1, hp2, hp3]
        dsimp only
        congr 1
        have hpair : ∀ l : Fin HT_LAYERS, l.val < 4 →
            pubGrindWots hp (htLeaf l) = some (match l.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4) := by
          intro l hl4; rcases l with ⟨lv, hlv⟩; interval_cases lv
          · exact hp0
          · exact hp1
          · exact hp2
          · exact hp3
        have hfsk : (evalWithAnswerFn hash (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
            (fun t => digestForsIdx dig t.val) sk)).2.1 =
            fun t => hn (.forsSk (pos0, t, ⟨digestForsIdx dig t.val, digestForsIdx_lt dig t.val⟩)) :=
          funext fun t => hfors.2.1 t
        have hfauth : (evalWithAnswerFn hash (forsSign (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
            (fun t => digestForsIdx dig t.val) sk)).2.2 =
            fun t k => pubForsNodeVal hp pos0 t k.val (by have := k.isLt; omega)
              ((digestForsIdx dig t.val / 2 ^ k.val) ^^^ 1) (nat_div_pow_lt (digestForsIdx_lt dig t.val) k.isLt) :=
          funext fun t => funext fun k => hfors.2.2.1 t k
        have hwsig : Function.update wsigs4 ⟨4, by decide⟩
            (evalWithAnswerFn hash (wotsLeafGen 4 0 (layerLeaf (digestPos dig) 4) sk fun j => wotsDigit p4.2 j.val)).2 =
            fun l j =>
              let d := (match l.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4).2
              if hlt : wotsDigit d j.val < wotsMaxDigit j.val then
                hn (.wotsVal ⟨(htLeaf l, j), ⟨wotsDigit d j.val, hlt⟩⟩)
              else hashLoNode (hp (.dom9End (htLeaf l, j))) := by
          funext l j
          by_cases hl4 : l = ⟨4, by decide⟩
          · subst hl4
            simp only [Function.update_self]
            rw [hw4_ev.2 j, h4_eq]
            have hsk : wotsSkNode hash 4 0 (layerLeaf (digestPos dig) 4) j.val sk =
                honWotsChainVal hash sk 4 0 (layerLeaf (digestPos dig) 4) j.val 0 := rfl
            rw [hsk, honCache_agrees_evalChain hp hn sk hash hagree (a4, j)
              0 (wotsDigit p4.2 j.val) (by simpa using wotsDigit_le p4.2 j.val), Nat.zero_add]
            exact honCache_agrees_wotsChainVal hp hn sk hash hagree (a4, j)
              (wotsDigit p4.2 j.val) (wotsDigit_le p4.2 j.val)
          · rw [Function.update_of_ne hl4]
            have hlt4' : l.val < 4 := by
              have hne : l.val ≠ 4 := fun h => hl4 (Fin.ext h)
              have := l.isLt; dsimp [HT_LAYERS] at this; omega
            exact (hres4_p l hlt4' _ (hpair l hlt4')).2.1 j
        have hhtauth : (fun i : Fin HT_LAYERS =>
            if heq : i = ⟨4, by decide⟩ then heq ▸ (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0 topLeaves (layerLeaf (digestPos dig) 4))).2
            else auths4 i) =
            fun l k => pubXmssNodeVal hp l (htLeaf l).2.1 k.val (by have := k.isLt; omega)
              ((layerLeaf (digestPos dig) l.val / 2 ^ k.val) ^^^ 1)
              (nat_div_pow_lt (layerLeaf_lt (digestPos dig) l.val) k.isLt) := by
          funext l k
          by_cases hl4 : l = ⟨4, by decide⟩
          · subst hl4
            rw [dif_pos rfl]
            have htree4 : (htLeaf ⟨4, by decide⟩).2.1 =
                (⟨0, by decide⟩ : Fin (2 ^ (HT_HEIGHT - layerShift 4 - layerHp 4))) := Fin.ext hlt4
            rw [htree4]
            simpa only [Nat.zero_add] using hm4.2.1 k
          · rw [dif_neg hl4]
            have hlt4' : l.val < 4 := by
              have hne : l.val ≠ 4 := fun h => hl4 (Fin.ext h)
              have := l.isLt; dsimp [HT_LAYERS] at this; omega
            exact (hres4_p l hlt4' _ (hpair l hlt4')).2.2 k
        have hwctr : Function.update wctrs4 ⟨4, by decide⟩ p4.1 =
            fun l => (match l.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4).1 := by
          funext l
          by_cases hl4 : l = ⟨4, by decide⟩
          · subst hl4; simp only [Function.update_self]
          · rw [Function.update_of_ne hl4]
            have hlt4' : l.val < 4 := by
              have hne : l.val ≠ 4 := fun h => hl4 (Fin.ext h)
              have := l.isLt; dsimp [HT_LAYERS] at this; omega
            exact (hres4_p l hlt4' _ (hpair l hlt4')).1
        rw [hfsk, hfauth, hwsig, hhtauth, hwctr]
      · unfold signSpecTail at hq
        rw [queryTrace_bind, Finset.mem_union] at hq
        rcases hq with ha | hb
        · exact hfors.2.2.2 q ha
        · rw [hfors.1, hcr0, queryTrace_bind, Finset.mem_union] at hb
          rcases hb with hb1 | hb2
          · exact hlay.1 q hb1
          · rw [hres4_ev] at hb2; dsimp only at hb2
            rw [hres4_r, queryTrace_bind, Finset.mem_union] at hb2
            rcases hb2 with hc1 | hc2
            · exact h4_tr q hc1
            · rw [h4_ev, hg4, queryTrace_bind, Finset.mem_union] at hc2
              rcases hc2 with hd1 | hd2
              · exact hw4_tr q hd1
              · rw [queryTrace_bind, queryTrace_pure, Finset.union_empty] at hd2
                exact hm4.2.2 q hd2
  · push Not at hall4
    obtain ⟨i, hi4, hi_not⟩ := hall4
    have hi_none : pubGrindWots hp (htLeaf i) = none := by
      cases h : pubGrindWots hp (htLeaf i) <;> simp [h] at hi_not ⊢
    have hnone := hlay.2.2 ⟨i, Nat.zero_le _, hi4, hi_none⟩
    refine ⟨?_, fun q hq => ?_⟩
    · unfold signSpecTail makeSigOpt
      rw [evalWithAnswerFn_bind, hfors.1, hcr0, evalWithAnswerFn_bind, hnone, evalWithAnswerFn_pure]
      dsimp only
      rcases i with ⟨iv, hiv⟩
      interval_cases iv
      · rw [hi_none]
      · rw [hi_none]; split <;> [contradiction; rfl]
      · rw [hi_none]; split <;> [contradiction; rfl]
      · rw [hi_none]; split <;> [contradiction; rfl]
    · unfold signSpecTail at hq
      rw [queryTrace_bind, Finset.mem_union] at hq
      rcases hq with ha | hb
      · exact hfors.2.2.2 q ha
      · rw [hfors.1, hcr0, queryTrace_bind, Finset.mem_union] at hb
        rcases hb with hb1 | hb2
        · exact hlay.1 q hb1
        · rw [hnone, queryTrace_pure] at hb2; cases hb2

/-- Any total `hash` agreeing with `honCache hp hn sk` evaluates `signSpec sk msg` via `makeSigOpt`
once `grindPow` returns `some (gCtr, dig)`. -/
theorem honCache_eval_signSpec (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (hash : Hash) (hagree : (honCache hp hn sk).AgreesWithFn hash) (msg : Message)
    (gCtr : BitVec 32) (dig : BitVec 256)
    (hgp : evalWithAnswerFn hash (grindPow (hashLoNode (hash (qPrfMsg sk msg)))
      (hash (qPrehash (pubPk hp) msg))) = some (gCtr, dig)) :
    evalWithAnswerFn hash (signSpec sk msg) =
      makeSigOpt hp hn (hashLoNode (hash (qPrfMsg sk msg))) gCtr dig := by
  rw [signSpec_eq_decomposed]
  have htop := honCache_signTopLeaves hp hn sk hash hagree
  have hm := honCache_merkleReduce_xmss hp hn sk hash hagree ⟨4, by decide⟩ ⟨0, by decide⟩ 7 0
    (by decide) 0 (by decide)
  have hpk_eq : (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
      (fun i : Fin (2 ^ 7) =>
        pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val (by simp [layerHp])) 0)).1 =
      pubPk hp := hm.1
  rw [evalWithAnswerFn_bind, htop.1, evalWithAnswerFn_bind, hpk_eq, evalWithAnswerFn_bind,
    evalWithAnswerFn_hashNode, evalWithAnswerFn_bind, evalWithAnswerFn_queryH,
    evalWithAnswerFn_bind, hgp]
  exact (honCache_signSpecTail hp hn sk hash hagree (hashLoNode (hash (qPrfMsg sk msg))) gCtr dig).1

/-- Monotonicity of `cutWorld` under `liftM oa >>= k` preserving `CacheExtends c₀`. -/
theorem prob_cutWorld_lift_mono {α : Type} (c₀ : QueryCache HashSpec)
    (oa : OracleComp HashSpec α) (k₁ k₂ : α → OracleComp World Bool)
    (hk : ∀ a B c, CacheExtends c₀ c →
      Pr[= true | runWorld c (cutWorld B (k₁ a))] ≤ Pr[= true | runWorld c (cutWorld B (k₂ a))]) :
    ∀ B c, CacheExtends c₀ c →
      Pr[= true | runWorld c (cutWorld B (liftM oa >>= k₁))] ≤
        Pr[= true | runWorld c (cutWorld B (liftM oa >>= k₂))] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro B c hext
    simp only [liftM_pure, pure_bind]
    exact hk a B c hext
  | query_bind q cont ih =>
    intro B c hext
    have hb : ∀ k : α → OracleComp World Bool,
        (liftM (liftM (OracleSpec.query q) >>= cont) : OracleComp World α) >>= k =
          worldQuery (Sum.inr q) >>= fun v => (liftM (cont v) : OracleComp World α) >>= k :=
      fun k => by rw [liftM_bind, bind_assoc]; rfl
    rw [hb k₁, hb k₂]
    cases B with
    | zero => rw [cutWorld_query_inr_zero, cutWorld_query_inr_zero]
    | succ B' =>
      rw [cutWorld_query_inr_succ, cutWorld_query_inr_succ, runWorld_query_inr, runWorld_query_inr]
      cases hc : c q with
      | some v => exact ih v B' c hext
      | none =>
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun v =>
          mul_le_mul_right (ih v B' (c.cacheQuery q v) (hext.cacheQuery_of_none hc v)) _

/-- Replacing `specProgram .sign sk msg` by `fastSign hp hn sk msg` under `cutWorld` only
increases or preserves `Pr[= true]` whenever `c` extends `honCache hp hn sk`! -/
theorem prob_cutWorld_signSpec_le_fastSign (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (msg : Message) (k : Option (Bytes Params.sizes.signature) → OracleComp World Bool)
    (B : Nat) (c : QueryCache HashSpec) (hext : CacheExtends (honCache hp hn sk) c) :
    Pr[= true | runWorld c (cutWorld B (liftM (specProgram .sign (sk, msg)) >>= k))] ≤
      Pr[= true | runWorld c (cutWorld B (liftM (fastSign hp hn sk msg) >>= k))] := by
  change Pr[= true | runWorld c (cutWorld B (liftM (Option.map encodeSig <$> signSpec sk msg) >>= k))] ≤ _
  have hmap : (liftM (Option.map encodeSig <$> signSpec sk msg) : OracleComp World _) >>= k =
      (liftM (signSpec sk msg) : OracleComp World (Option Sig)) >>= fun o => k (o.map encodeSig) := by
    let k' : Option (Bytes SIG_BYTES) → OracleComp World Bool := k
    change (liftM (Option.map encodeSig <$> signSpec sk msg) : OracleComp World (Option (Bytes SIG_BYTES))) >>= k' =
      (liftM (signSpec sk msg) : OracleComp World (Option Sig)) >>= fun o => k' (o.map encodeSig)
    rw [map_eq_bind_pure_comp, liftM_bind, bind_assoc]
    exact bind_congr fun o => by simp
  rw [hmap, signSpec_eq_decomposed]
  set hash := hashOfCache c
  have hagree : (honCache hp hn sk).AgreesWithFn hash := hext.agreesWithFn_hashOfCache
  have htop := honCache_signTopLeaves hp hn sk hash hagree
  have hm := honCache_merkleReduce_xmss hp hn sk hash hagree ⟨4, by decide⟩ ⟨0, by decide⟩ 7 0
    (by decide) 0 (by decide)
  -- Step 1: erase `signTopLeavesLoop`
  have hrew1 : (liftM (do
      let topLeaves ← signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)
      let topTree ← merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0
      let r ← hashNode (qPrfMsg sk msg)
      let mHash ← queryH (qPrehash topTree.1 msg)
      match ← grindPow r mHash with
      | none => return none
      | some (gCtr, dig) => signSpecTail sk topLeaves r gCtr dig) : OracleComp World (Option Sig)) >>=
      (fun o => k (o.map encodeSig)) =
      (liftM (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)) : OracleComp World _) >>= fun topLeaves =>
        (liftM (merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0) : OracleComp World _) >>= fun topTree =>
          (liftM (do
            let r ← hashNode (qPrfMsg sk msg)
            let mHash ← queryH (qPrehash topTree.1 msg)
            let gp ← grindPow r mHash
            return (r, gp)) : OracleComp World _) >>= fun ⟨r, gp⟩ =>
            match gp with
            | none => k none
            | some (gCtr, dig) =>
              (liftM (signSpecTail sk topLeaves r gCtr dig) : OracleComp World _) >>= fun o =>
                k (o.map encodeSig) := by
    simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind]
    refine bind_congr fun topLeaves => bind_congr fun topTree => bind_congr fun r =>
      bind_congr fun mHash => bind_congr fun gp => ?_
    cases gp with
    | none => rfl
    | some p => simp
  rw [hrew1]
  refine le_trans (prob_cutWorld_cached_le (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)) _ c hash
    (fun q hq => hext q _ (htop.2 q hq)) B) ?_
  rw [htop.1]
  -- Step 2: erase `merkleReduce`
  refine le_trans (prob_cutWorld_cached_le
    (merkleReduce (qXmssNode 4 0) 7 0
      (fun i : Fin (2 ^ 7) =>
        pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val (by simp [layerHp])) 0)
    _ c hash (fun q hq => hext q _ (hm.2.2 q hq)) B) ?_
  have hpk_eq : (evalWithAnswerFn hash (merkleReduce (qXmssNode 4 0) 7 0
      (fun i : Fin (2 ^ 7) =>
        pubXmssNodeVal hp ⟨4, by decide⟩ ⟨0, by decide⟩ 0 (Nat.zero_le _) i.val (by simp [layerHp])) 0)).1 =
      pubPk hp := hm.1
  rw [hpk_eq]
  -- Step 3: step across `(r, mHash, grindPow)` preserving `CacheExtends (honCache hp hn sk)`
  have hfast : liftM (fastSign hp hn sk msg) >>= k =
      (liftM (do
        let r ← hashNode (qPrfMsg sk msg)
        let mHash ← queryH (qPrehash (pubPk hp) msg)
        let gp ← grindPow r mHash
        return (r, gp)) : OracleComp World _) >>= fun ⟨r, gp⟩ =>
        match gp with
        | none => k none
        | some (gCtr, dig) => k ((makeSigOpt hp hn r gCtr dig).map encodeSig) := by
    unfold fastSign
    simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind]
    refine bind_congr fun r => bind_congr fun mHash => bind_congr fun gp => ?_
    cases gp with
    | none => simp
    | some p =>
      rcases p with ⟨gCtr, dig⟩
      dsimp only
      cases hm : makeSigOpt hp hn r gCtr dig <;> simp [Option.map]
  rw [hfast]
  refine prob_cutWorld_lift_mono (honCache hp hn sk) _ _ _ ?_ B c hext
  rintro ⟨r, gp⟩ B' c' hext'
  cases gp with
  | none => exact le_rfl
  | some p =>
    set hash' := hashOfCache c'
    have hagree' : (honCache hp hn sk).AgreesWithFn hash' := hext'.agreesWithFn_hashOfCache
    have htail := honCache_signSpecTail hp hn sk hash' hagree' r p.1 p.2
    refine le_trans (prob_cutWorld_cached_le _ _ c' hash' (fun q hq => hext' q _ (htail.2 q hq)) B') ?_
    rw [htail.1]

private lemma simulateQ_lift_query' {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (liftM (OracleSpec.query (spec := spec) q) : OracleComp spec (spec.Range q)) =
      impl q := by
  rw [simulateQ_query]
  exact id_map (impl q)

private theorem simulateQ_interact_inl'
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (w : World.Domain)
    (cont : World.Range w → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    (simulateQ
      (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
        loggingSignOracle signFn) (advQuery (Sum.inl w) >>= cont)).run =
      worldQuery w >>= fun r =>
        (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) (cont r)).run := by
  unfold advQuery worldQuery
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_lift_query', QueryImpl.add_apply_inl,
    QueryImpl.ofLift_apply]
  have hlift : (liftM (OracleSpec.query (spec := World) w) :
      WriterT (SigningLog Params.sizes) (OracleComp World) (World.Range w)).run =
      (fun r => (r, ([] : SigningLog Params.sizes))) <$>
        (liftM (OracleSpec.query (spec := World) w) : OracleComp World (World.Range w)) := rfl
  rw [hlift]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, List.nil_append]
  refine bind_congr fun r => ?_
  have h1 : ∀ {β : Type} (ma : OracleComp World β), (ma >>= pure ∘ fun x => x) = ma := fun ma => by
    change (ma >>= fun x => pure x) = ma; exact bind_pure ma
  exact h1 _

private theorem simulateQ_interact_inr'
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (m : Message)
    (cont : Option (Bytes Params.sizes.signature) →
      OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    (simulateQ
      (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
        loggingSignOracle signFn) (advQuery (Sum.inr m) >>= cont)).run =
      signFn m >>= fun r =>
        (fun p => (p.1, (⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: p.2)) <$>
          (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle signFn) (cont r)).run := by
  unfold advQuery loggingSignOracle
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_lift_query', QueryImpl.add_apply_inr,
    QueryImpl.withLogging_apply, WriterT.run_bind]
  have hlift : (WriterT.run (liftM (signFn m) :
      WriterT (SigningLog Params.sizes) (OracleComp World) _)) =
      (fun r => (r, ([] : SigningLog Params.sizes))) <$> signFn m := rfl
  change ((WriterT.run (liftM (signFn m) :
      WriterT (SigningLog Params.sizes) (OracleComp World) _) >>= _) >>= _) = _
  rw [hlift]
  simp only [WriterT.run_bind, WriterT.run_tell, WriterT.run_pure, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_apply, pure_bind, List.nil_append, List.singleton_append]
  refine bind_congr fun r => ?_
  change _ >>= (fun x : Option (Forgery Params.sizes) × SigningLog Params.sizes =>
    pure (x.1, (⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: ([] ++ x.2))) = _
  simp only [List.nil_append]; rfl

theorem prob_cutWorld_simulateQ_loggingSign_le (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (B : Nat) (c : QueryCache HashSpec) (_hext : CacheExtends (honCache hp hn sk) c)
      (prefixLog : SigningLog Params.sizes)
      (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → OracleComp World Bool),
      Pr[= true | runWorld c (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle (fun m => liftM (specProgram .sign (sk, m)))) oa).run
        post final (prefixLog ++ log)))] ≤
      Pr[= true | runWorld c (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle (fun m => liftM (fastSign hp hn sk m))) oa).run
        post final (prefixLog ++ log)))] := by
  induction oa using OracleComp.inductionOn with
  | pure r =>
    intro B c _hext prefixLog post
    simp only [simulateQ_pure, WriterT.run_pure, pure_bind]
    exact le_rfl
  | query_bind q cont ih =>
    intro B c hext prefixLog post
    cases q with
    | inl w =>
      change Pr[= true | runWorld c (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle (fun m => liftM (specProgram .sign (sk, m)))) (advQuery (Sum.inl w) >>= cont)).run
        post final (prefixLog ++ log)))] ≤
        Pr[= true | runWorld c (cutWorld B (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun m => liftM (fastSign hp hn sk m))) (advQuery (Sum.inl w) >>= cont)).run
          post final (prefixLog ++ log)))]
      rw [simulateQ_interact_inl', simulateQ_interact_inl', bind_assoc, bind_assoc]
      cases w with
      | inl u =>
        rw [cutWorld_query_inl, cutWorld_query_inl, runWorld_query_inl, runWorld_query_inl,
          probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r B c hext prefixLog post) _
      | inr h =>
        cases B with
        | zero => rw [cutWorld_query_inr_zero, cutWorld_query_inr_zero]
        | succ B' =>
          rw [cutWorld_query_inr_succ, cutWorld_query_inr_succ, runWorld_query_inr, runWorld_query_inr]
          cases hc : c h with
          | some v => exact ih v B' c hext prefixLog post
          | none =>
            rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
            exact ENNReal.tsum_le_tsum fun v =>
              mul_le_mul_right (ih v B' (c.cacheQuery h v) (hext.cacheQuery_of_none hc v) prefixLog post) _
    | inr m =>
      change Pr[= true | runWorld c (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle (fun m => liftM (specProgram .sign (sk, m)))) (advQuery (Sum.inr m) >>= cont)).run
        post final (prefixLog ++ log)))] ≤
        Pr[= true | runWorld c (cutWorld B (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun m => liftM (fastSign hp hn sk m))) (advQuery (Sum.inr m) >>= cont)).run
          post final (prefixLog ++ log)))]
      rw [simulateQ_interact_inr', simulateQ_interact_inr', bind_assoc, bind_assoc]
      refine le_trans (prob_cutWorld_signSpec_le_fastSign hp hn sk m _ B c hext) ?_
      refine prob_cutWorld_lift_mono (honCache hp hn sk) (fastSign hp hn sk m) _ _ ?_ B c hext
      intro r B' c' hext'
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      have hfn : (fun p : Option (Forgery Params.sizes) × SigningLog Params.sizes =>
          post p.1 (prefixLog ++ ((⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: p.2))) =
          (fun p => post p.1 ((prefixLog ++ [(⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range)]) ++ p.2)) :=
        funext fun p => congrArg (post p.1) (by simp)
      rw [hfn]
      exact ih r B' c' hext' (prefixLog ++ [(⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range)]) post

/-- **Main Hypertree Pre-Planting & `fastSign` Reduction:**
For every `adversary` and `Q ≥ 2`:
`Pr[won ∧ calls ≤ Q | specSecurityExperiment adversary]` is bounded by sampling
`(sk, hp, hn)` independently uniformly and running `cutWorld (Q - 2)` on the adversary
interacting with `fastSign hp hn sk` starting from `honCache hp hn sk`! -/
theorem prob_specSecurityExperiment_le_fastSign (adversary : Adversary Params.sizes)
    (Q : Nat) (hQ : 2 ≤ Q) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤
      Pr[= true | (do
        let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
        let hp ← ($ᵗ PubTable : ProbComp PubTable)
        let hn ← ($ᵗ NodeTable : ProbComp NodeTable)
        runWorld (honCache hp hn sk) (cutWorld (Q - 2) (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun msg => liftM (fastSign hp hn sk msg)))
            (capSign LIFETIME (adversary (pubPk hp)))).run
          let some forgery := final | return false
          let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
          return decide log.WithinLifetime && forged)))] := by
  refine le_trans (prob_specSecurityExperiment_le_cut_cap adversary Q hQ) ?_
  have hprob : ∀ (oa : ProbComp SecretKey) (f : SecretKey → OracleComp World Bool),
      runWorld ∅ (liftM oa >>= f) = oa >>= fun sk => runWorld ∅ (f sk) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro f; simp
    | query_bind u k ih =>
      intro f
      have hb : (liftM (liftM (OracleSpec.query u) >>= k) : OracleComp World SecretKey) >>= f =
          worldQuery (Sum.inl u) >>= fun r => (liftM (k r) : OracleComp World SecretKey) >>= f := by
        rw [liftM_bind, bind_assoc]; rfl
      rw [hb, runWorld_query_inl, bind_assoc]
      exact bind_congr fun r => ih r f
  rw [hprob, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun sk => mul_le_mul_right ?_ _
  rw [← (sameDist_presample_honCache sk _ true)]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun hp => mul_le_mul_right ?_ _
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun hn => mul_le_mul_right ?_ _
  set hash := hashOfCache (honCache hp hn sk)
  have hagree : (honCache hp hn sk).AgreesWithFn hash := agreesWithFn_hashOfCache (honCache hp hn sk)
  rw [runWorld_cached_eq (keygenSpec sk) _ (honCache hp hn sk) hash
      (honCache_trace_keygenSpec hp hn sk hash hagree),
    honCache_agrees_pk hp hn sk hash hagree]
  have hspec_eq : specInteract sk (fun pk' => capSign LIFETIME (adversary pk')) (pubPk hp) =
      (simulateQ
        (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
          loggingSignOracle (fun msg => liftM (specProgram .sign (sk, msg))))
        (capSign LIFETIME (adversary (pubPk hp)))).run := rfl
  rw [hspec_eq]
  have h := prob_cutWorld_simulateQ_loggingSign_le hp hn sk
    (capSign LIFETIME (adversary (pubPk hp))) (Q - 2) (honCache hp hn sk)
    (CacheExtends.refl _) []
    (fun final log => do
      let some forgery := final | return false
      let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
      return decide log.WithinLifetime && forged)
  exact h

end ShrincsGolfCandidate.SecurityHypertree
