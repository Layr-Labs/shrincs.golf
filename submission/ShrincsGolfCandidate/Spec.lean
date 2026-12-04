import ShrincsGolfCandidate.Queries

/-!
# Functional Specification (`keygenSpec`, `signSpec`, `verifySpec`) and Correctness

Defines the exact structured signature `Sig`, its bijective 4414-byte wire encoding,
and the `OracleComp HashSpec` functional programs matching our RV64IM images query-for-query.
-/

namespace ShrincsGolfCandidate.Spec

open ShrincsGolf OracleComp ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries

/-! ### Structured 4414-byte signature with zero unused bits -/

structure Sig where
  r : Node
  forsSk : Fin FORS_TREES → Node
  forsAuth : Fin FORS_TREES → Fin FORS_HEIGHT → Node
  wotsSig : Fin HT_LAYERS → Fin WOTS_LEN → Node
  htAuth : (l : Fin HT_LAYERS) → Fin (layerHp l.val) → Node
  gCtr : BitVec 32
  wctr : Fin HT_LAYERS → BitVec 16

/-- Word offset of layer `l`'s WOTS+auth block within the 550-word body (starts at word 254).
Each layer `0..3` takes `42 + 18 = 60` words; layer `4` takes `42 + 14 = 56` words. -/
def layerWordOff (l : Nat) : Nat := 254 + 60 * l

/-- Map a structured signature's 16-byte nodes into the 550 64-bit words (bytes `0..4399`). -/
def sigWords (s : Sig) : Fin 550 → U64 := fun i =>
  let idx := i.val
  if idx = 0 then nodeLo s.r
  else if idx = 1 then nodeHi s.r
  else if h1 : idx < 254 then
    let off := idx - 2
    let t := off / 28
    let rem := off % 28
    have ht : t < FORS_TREES := by dsimp [t, off, FORS_TREES]; omega
    if rem < 2 then
      let nd := s.forsSk ⟨t, ht⟩
      if rem = 0 then nodeLo nd else nodeHi nd
    else
      let hIdx := (rem - 2) / 2
      have hh : hIdx < FORS_HEIGHT := by dsimp [hIdx, rem, FORS_HEIGHT]; omega
      let nd := s.forsAuth ⟨t, ht⟩ ⟨hIdx, hh⟩
      if (rem - 2) % 2 = 0 then nodeLo nd else nodeHi nd
  else
    let off := idx - 254
    let l := off / 60
    let rem := off % 60
    have hl : l < HT_LAYERS := by dsimp [l, off, HT_LAYERS]; omega
    if hrem : rem < 42 then
      let j := rem / 2
      have hj : j < WOTS_LEN := by dsimp [j, WOTS_LEN]; omega
      let nd := s.wotsSig ⟨l, hl⟩ ⟨j, hj⟩
      if rem % 2 = 0 then nodeLo nd else nodeHi nd
    else
      let hIdx := (rem - 42) / 2
      have hh : hIdx < layerHp l := by
        unfold layerHp
        split_ifs with h4
        · dsimp [hIdx, rem, l, off] at *; omega
        · dsimp [hIdx, rem, l, off] at *; omega
      let nd := s.htAuth ⟨l, hl⟩ ⟨hIdx, hh⟩
      if (rem - 42) % 2 = 0 then nodeLo nd else nodeHi nd

/-- Pack the 14-byte counter tail `[gCtr:32 | wctr0:16 | ... | wctr4:16]` into 112 bits. -/
def sigTail (s : Sig) : BitVec 112 :=
  s.wctr ⟨4, by decide⟩ ++ s.wctr ⟨3, by decide⟩ ++ s.wctr ⟨2, by decide⟩ ++
  s.wctr ⟨1, by decide⟩ ++ s.wctr ⟨0, by decide⟩ ++ s.gCtr

/-- Bijective encoding of `Sig` into `Bytes 4414` (`BitVec 35312`). -/
def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  cast (congrArg BitVec (by decide)) (sigTail s ++ packWords (sigWords s))

/-- Read a 16-byte `Node` starting at 64-bit word index `w` in a `Bytes 4414` buffer. -/
def readNodeAtWord (b : Bytes SIG_BYTES) (w : Nat) : Node :=
  mkNode (b.extractLsb' (64 * w) 64) (b.extractLsb' (64 * (w + 1)) 64)

/-- Decode `Bytes 4414` into `Sig`. -/
def decodeSig (b : Bytes SIG_BYTES) : Sig where
  r := readNodeAtWord b 0
  forsSk t := readNodeAtWord b (2 + 28 * t.val)
  forsAuth t h := readNodeAtWord b (2 + 28 * t.val + 2 + 2 * h.val)
  wotsSig l j := readNodeAtWord b (254 + 60 * l.val + 2 * j.val)
  htAuth l h := readNodeAtWord b (254 + 60 * l.val + 42 + 2 * h.val)
  gCtr := b.extractLsb' (8 * 4400) 32
  wctr l := b.extractLsb' (8 * (4404 + 2 * l.val)) 16

private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n)
    (pos len : Nat) (h : pos + len ≤ n) :
    (hi ++ lo).extractLsb' pos len = lo.extractLsb' pos len := by
  ext i hi_lt
  have hi' : pos + i < n := by omega
  simp [BitVec.getLsbD_append, hi']

private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n)
    (off len : Nat) :
    (hi ++ lo).extractLsb' (n + off) len = hi.extractLsb' off len := by
  ext i hi_lt
  have hge : ¬ (n + off + i < n) := by omega
  have hsub : n + off + i - n = off + i := by omega
  simp [BitVec.getLsbD_append, hge, hsub]

private theorem extractLsb'_encodeSig_word (s : Sig) (w : Fin 550) :
    (encodeSig s).extractLsb' (64 * w.val) 64 = sigWords s w := by
  have hcast : ∀ {a b : Nat} (h : a = b) (x : BitVec a) (pos : Nat),
      (cast (congrArg BitVec h) x).extractLsb' pos 64 = x.extractLsb' pos 64 := by
    intro a b h; subst h; intro x pos; rfl
  unfold encodeSig
  rw [hcast (show 112 + 8 * (8 * 550) = 8 * SIG_BYTES by decide)]
  rw [extractLsb'_append_lo (h := by have := w.isLt; omega)]
  exact unpackWord_packWords (sigWords s) w

private theorem extractLsb'_encodeSig_tail (s : Sig) (off len : Nat) :
    (encodeSig s).extractLsb' (8 * 4400 + off) len = (sigTail s).extractLsb' off len := by
  have hcast : ∀ {a b : Nat} (h : a = b) (x : BitVec a) (pos : Nat),
      (cast (congrArg BitVec h) x).extractLsb' pos len = x.extractLsb' pos len := by
    intro a b h; subst h; intro x pos; rfl
  unfold encodeSig
  rw [hcast (show 112 + 8 * (8 * 550) = 8 * SIG_BYTES by decide)]
  rw [show 8 * 4400 + off = 8 * (8 * 550) + off by omega]
  exact extractLsb'_append_hi _ _ off len

theorem decodeSig_encodeSig (s : Sig) : decodeSig (encodeSig s) = s := by
  cases s with
  | mk r forsSk forsAuth wotsSig htAuth gCtr wctr =>
    unfold decodeSig
    congr 1
    · -- r
      unfold readNodeAtWord
      rw [extractLsb'_encodeSig_word _ ⟨0, by decide⟩, extractLsb'_encodeSig_word _ ⟨1, by decide⟩]
      simp [sigWords, mkNode_eta]
    · -- forsSk
      funext t
      unfold readNodeAtWord
      have ht' := t.isLt; dsimp [FORS_TREES] at ht'
      have hw0 : 2 + 28 * t.val < 550 := by omega
      have hw1 : 2 + 28 * t.val + 1 < 550 := by omega
      rw [extractLsb'_encodeSig_word _ ⟨2 + 28 * t.val, hw0⟩,
          extractLsb'_encodeSig_word _ ⟨2 + 28 * t.val + 1, hw1⟩]
      have h0_ne0 : 2 + 28 * t.val ≠ 0 := by omega
      have h0_ne1 : 2 + 28 * t.val ≠ 1 := by omega
      have h1_ne0 : 2 + 28 * t.val + 1 ≠ 0 := by omega
      have h1_ne1 : 2 + 28 * t.val + 1 ≠ 1 := by omega
      have ht254_0 : 2 + 28 * t.val < 254 := by omega
      have ht254_1 : 2 + 28 * t.val + 1 < 254 := by omega
      have hd0 : (2 + 28 * t.val - 2) / 28 = t.val := by omega
      have hd1 : (2 + 28 * t.val + 1 - 2) / 28 = t.val := by omega
      have hr0 : (2 + 28 * t.val - 2) % 28 = 0 := by omega
      have hr1 : (2 + 28 * t.val + 1 - 2) % 28 = 1 := by omega
      simp only [sigWords, h0_ne0, h0_ne1, h1_ne0, h1_ne1, ht254_0, ht254_1, hd0, hd1, hr0, hr1,
        ↓reduceIte, ↓reduceDIte, show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
        show (1 : Nat) ≠ 0 by decide, mkNode_eta]
    · -- forsAuth
      funext t h
      unfold readNodeAtWord
      have ht' := t.isLt; have hh' := h.isLt
      dsimp [FORS_TREES, FORS_HEIGHT] at ht' hh'
      have hw0 : 2 + 28 * t.val + 2 + 2 * h.val < 550 := by omega
      have hw1 : 2 + 28 * t.val + 2 + 2 * h.val + 1 < 550 := by omega
      rw [extractLsb'_encodeSig_word _ ⟨_, hw0⟩, extractLsb'_encodeSig_word _ ⟨_, hw1⟩]
      have h254_0 : 2 + 28 * t.val + 2 + 2 * h.val < 254 := by omega
      have h254_1 : 2 + 28 * t.val + 2 + 2 * h.val + 1 < 254 := by omega
      have hrem0 : (2 + 28 * t.val + 2 + 2 * h.val - 2) % 28 = 2 + 2 * h.val := by omega
      have hrem1 : (2 + 28 * t.val + 2 + 2 * h.val + 1 - 2) % 28 = 3 + 2 * h.val := by omega
      have hdiv0 : (2 + 28 * t.val + 2 + 2 * h.val - 2) / 28 = t.val := by omega
      have hdiv1 : (2 + 28 * t.val + 2 + 2 * h.val + 1 - 2) / 28 = t.val := by omega
      have hne0 : 2 + 28 * t.val + 2 + 2 * h.val ≠ 0 := by omega
      have hne1 : 2 + 28 * t.val + 2 + 2 * h.val ≠ 1 := by omega
      have hne0' : 2 + 28 * t.val + 2 + 2 * h.val + 1 ≠ 0 := by omega
      have hne1' : 2 + 28 * t.val + 2 + 2 * h.val + 1 ≠ 1 := by omega
      have hnlt0 : ¬ (2 + 2 * h.val < 2) := by omega
      have hnlt1 : ¬ (3 + 2 * h.val < 2) := by omega
      have hmod0 : (2 + 2 * h.val - 2) % 2 = 0 := by omega
      have hmod1 : (3 + 2 * h.val - 2) % 2 ≠ 0 := by omega
      have hd0 : (2 + 2 * h.val - 2) / 2 = h.val := by omega
      have hd1 : (3 + 2 * h.val - 2) / 2 = h.val := by omega
      simp only [sigWords, h254_0, h254_1, hrem0, hrem1, hdiv0, hdiv1, hne0, hne1, hne0', hne1',
        hnlt0, hnlt1, hmod0, hmod1, hd0, hd1, ↓reduceDIte, ↓reduceIte, mkNode_eta]
    · -- wotsSig
      funext l j
      unfold readNodeAtWord
      have hl' := l.isLt; have hj' := j.isLt
      dsimp [HT_LAYERS, WOTS_LEN] at hl' hj'
      have hw0 : 254 + 60 * l.val + 2 * j.val < 550 := by omega
      have hw1 : 254 + 60 * l.val + 2 * j.val + 1 < 550 := by omega
      rw [extractLsb'_encodeSig_word _ ⟨_, hw0⟩, extractLsb'_encodeSig_word _ ⟨_, hw1⟩]
      have hge0 : ¬ (254 + 60 * l.val + 2 * j.val < 254) := by omega
      have hge1 : ¬ (254 + 60 * l.val + 2 * j.val + 1 < 254) := by omega
      have hne0 : 254 + 60 * l.val + 2 * j.val ≠ 0 := by omega
      have hne1 : 254 + 60 * l.val + 2 * j.val ≠ 1 := by omega
      have hne0' : 254 + 60 * l.val + 2 * j.val + 1 ≠ 0 := by omega
      have hne1' : 254 + 60 * l.val + 2 * j.val + 1 ≠ 1 := by omega
      have hrem0 : (254 + 60 * l.val + 2 * j.val - 254) % 60 = 2 * j.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hrem1 : (254 + 60 * l.val + 2 * j.val + 1 - 254) % 60 = 2 * j.val + 1 := by
        rw [show 254 + 60 * l.val + 2 * j.val + 1 - 254 = 60 * l.val + (2 * j.val + 1) by omega,
            Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv0 : (254 + 60 * l.val + 2 * j.val - 254) / 60 = l.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div (by decide),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv1 : (254 + 60 * l.val + 2 * j.val + 1 - 254) / 60 = l.val := by
        rw [show 254 + 60 * l.val + 2 * j.val + 1 - 254 = 60 * l.val + (2 * j.val + 1) by omega,
            Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hlt0 : 2 * j.val < 42 := by omega
      have hlt1 : 2 * j.val + 1 < 42 := by omega
      have hmod0 : (2 * j.val) % 2 = 0 := by omega
      have hmod1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hd0 : (2 * j.val) / 2 = j.val := by omega
      have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
      dsimp only [sigWords]
      simp only [hge0, hge1, hne0, hne1, hne0', hne1', hrem0, hrem1, hdiv0, hdiv1,
        hlt0, hlt1, hmod0, hmod1, hd0, hd1, ↓reduceDIte, ↓reduceIte, mkNode_eta]
    · -- htAuth
      funext l h
      have hl' := l.isLt; have hh' := h.isLt
      dsimp [HT_LAYERS] at hl'
      have hhp_lt : layerHp l.val ≤ 9 := by unfold layerHp; split_ifs <;> omega
      have hw0 : 254 + 60 * l.val + 42 + 2 * h.val < 550 := by
        unfold layerHp at hh'; split_ifs at hh' <;> omega
      have hw1 : 254 + 60 * l.val + 42 + 2 * h.val + 1 < 550 := by
        unfold layerHp at hh'; split_ifs at hh' <;> omega
      unfold readNodeAtWord
      rw [extractLsb'_encodeSig_word _ ⟨_, hw0⟩, extractLsb'_encodeSig_word _ ⟨_, hw1⟩]
      have hge0 : ¬ (254 + 60 * l.val + 42 + 2 * h.val < 254) := by omega
      have hge1 : ¬ (254 + 60 * l.val + 42 + 2 * h.val + 1 < 254) := by omega
      have hne0 : 254 + 60 * l.val + 42 + 2 * h.val ≠ 0 := by omega
      have hne1 : 254 + 60 * l.val + 42 + 2 * h.val ≠ 1 := by omega
      have hne0' : 254 + 60 * l.val + 42 + 2 * h.val + 1 ≠ 0 := by omega
      have hne1' : 254 + 60 * l.val + 42 + 2 * h.val + 1 ≠ 1 := by omega
      have hrem0 : (254 + 60 * l.val + 42 + 2 * h.val - 254) % 60 = 42 + 2 * h.val := by
        rw [show 254 + 60 * l.val + 42 + 2 * h.val - 254 = 60 * l.val + (42 + 2 * h.val) by omega,
            Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hrem1 : (254 + 60 * l.val + 42 + 2 * h.val + 1 - 254) % 60 = 43 + 2 * h.val := by
        rw [show 254 + 60 * l.val + 42 + 2 * h.val + 1 - 254 = 60 * l.val + (43 + 2 * h.val) by omega,
            Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv0 : (254 + 60 * l.val + 42 + 2 * h.val - 254) / 60 = l.val := by
        rw [show 254 + 60 * l.val + 42 + 2 * h.val - 254 = 60 * l.val + (42 + 2 * h.val) by omega,
            Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv1 : (254 + 60 * l.val + 42 + 2 * h.val + 1 - 254) / 60 = l.val := by
        rw [show 254 + 60 * l.val + 42 + 2 * h.val + 1 - 254 = 60 * l.val + (43 + 2 * h.val) by omega,
            Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hnlt0 : ¬ (42 + 2 * h.val < 42) := by omega
      have hnlt1 : ¬ (43 + 2 * h.val < 42) := by omega
      have hmod0 : (42 + 2 * h.val - 42) % 2 = 0 := by omega
      have hmod1 : (43 + 2 * h.val - 42) % 2 ≠ 0 := by omega
      have hd0 : (42 + 2 * h.val - 42) / 2 = h.val := by omega
      have hd1 : (43 + 2 * h.val - 42) / 2 = h.val := by omega
      dsimp only [sigWords]
      simp only [hge0, hge1, hne0, hne1, hne0', hne1', hrem0, hrem1, hnlt0, hnlt1,
        hmod0, hmod1, hd0, hd1, ↓reduceDIte, ↓reduceIte]
      have hf0 : (⟨(254 + 60 * l.val + 42 + 2 * h.val - 254) / 60, by dsimp [HT_LAYERS]; omega⟩ : Fin HT_LAYERS) = l :=
        Fin.ext hdiv0
      have hf1 : (⟨(254 + 60 * l.val + 42 + 2 * h.val + 1 - 254) / 60, by dsimp [HT_LAYERS]; omega⟩ : Fin HT_LAYERS) = l :=
        Fin.ext hdiv1
      have hnode : ∀ (l' : Fin HT_LAYERS) (hl_eq : l' = l) (hp' : h.val < layerHp l'.val),
          htAuth l' ⟨h.val, hp'⟩ = htAuth l h := by
        intro l' hl_eq hp'; subst hl_eq; rfl
      rw [hnode _ hf0 _, hnode _ hf1 _, mkNode_eta]
    · -- gCtr
      have := extractLsb'_encodeSig_tail ⟨r, forsSk, forsAuth, wotsSig, htAuth, gCtr, wctr⟩ 0 32
      simp only [Nat.add_zero] at this
      rw [this]; unfold sigTail
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
        decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
    · -- wctr
      funext l
      rcases l with ⟨lv, hlv⟩
      dsimp [HT_LAYERS] at hlv
      have ht0 : ∀ (a4 a3 a2 a1 a0 : BitVec 16) (g : BitVec 32),
          (a4 ++ a3 ++ a2 ++ a1 ++ a0 ++ g).extractLsb' 32 16 = a0 := by
        intros a4 a3 a2 a1 a0 g; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        split_ifs <;> first | omega | (congr 1; omega)
      have ht1 : ∀ (a4 a3 a2 a1 a0 : BitVec 16) (g : BitVec 32),
          (a4 ++ a3 ++ a2 ++ a1 ++ a0 ++ g).extractLsb' 48 16 = a1 := by
        intros a4 a3 a2 a1 a0 g; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        split_ifs <;> first | omega | (congr 1; omega)
      have ht2 : ∀ (a4 a3 a2 a1 a0 : BitVec 16) (g : BitVec 32),
          (a4 ++ a3 ++ a2 ++ a1 ++ a0 ++ g).extractLsb' 64 16 = a2 := by
        intros a4 a3 a2 a1 a0 g; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        split_ifs <;> first | omega | (congr 1; omega)
      have ht3 : ∀ (a4 a3 a2 a1 a0 : BitVec 16) (g : BitVec 32),
          (a4 ++ a3 ++ a2 ++ a1 ++ a0 ++ g).extractLsb' 80 16 = a3 := by
        intros a4 a3 a2 a1 a0 g; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        split_ifs <;> first | omega | (congr 1; omega)
      have ht4 : ∀ (a4 a3 a2 a1 a0 : BitVec 16) (g : BitVec 32),
          (a4 ++ a3 ++ a2 ++ a1 ++ a0 ++ g).extractLsb' 96 16 = a4 := by
        intros a4 a3 a2 a1 a0 g; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
        split_ifs <;> first | omega | (congr 1; omega)
      interval_cases lv
      · rw [show 8 * (4404 + 2 * 0) = 8 * 4400 + 32 by decide, extractLsb'_encodeSig_tail]; exact ht0 ..
      · rw [show 8 * (4404 + 2 * 1) = 8 * 4400 + 48 by decide, extractLsb'_encodeSig_tail]; exact ht1 ..
      · rw [show 8 * (4404 + 2 * 2) = 8 * 4400 + 64 by decide, extractLsb'_encodeSig_tail]; exact ht2 ..
      · rw [show 8 * (4404 + 2 * 3) = 8 * 4400 + 80 by decide, extractLsb'_encodeSig_tail]; exact ht3 ..
      · rw [show 8 * (4404 + 2 * 4) = 8 * 4400 + 96 by decide, extractLsb'_encodeSig_tail]; exact ht4 ..

theorem encodeSig_decodeSig (b : Bytes SIG_BYTES) : encodeSig (decodeSig b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hlt
  by_cases hbody : bit < 8 * 4400
  · let w := bit / 64
    have hw : w < 550 := by omega
    have hword := extractLsb'_encodeSig_word (decodeSig b) ⟨w, hw⟩
    have hsw : sigWords (decodeSig b) ⟨w, hw⟩ = b.extractLsb' (64 * w) 64 := by
      unfold sigWords decodeSig readNodeAtWord
      dsimp only
      by_cases hw0 : w = 0
      · simp [hw0, nodeLo_mkNode]
      · by_cases hw1 : w = 1
        · simp [hw1, nodeHi_mkNode]
        · by_cases hw254 : w < 254
          · simp only [hw0, hw1, hw254, ↓reduceIte, ↓reduceDIte]
            have hdiv_mod : 2 + 28 * ((w - 2) / 28) + (w - 2) % 28 = w := by
              have := Nat.div_add_mod (w - 2) 28; omega
            by_cases hr : (w - 2) % 28 < 2
            · simp only [hr, ↓reduceIte]
              by_cases hr0 : (w - 2) % 28 = 0
              · simp only [hr0, ↓reduceIte, nodeLo_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
              · simp only [hr0, ↓reduceIte, nodeHi_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
            · simp only [hr, ↓reduceIte]
              by_cases hm : ((w - 2) % 28 - 2) % 2 = 0
              · simp only [hm, ↓reduceIte, nodeLo_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
              · simp only [hm, ↓reduceIte, nodeHi_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
          · simp only [hw0, hw1, hw254, ↓reduceIte, ↓reduceDIte]
            have hdiv_mod : 254 + 60 * ((w - 254) / 60) + (w - 254) % 60 = w := by
              have := Nat.div_add_mod (w - 254) 60; omega
            by_cases hr : (w - 254) % 60 < 42
            · simp only [hr, ↓reduceDIte]
              by_cases hm : (w - 254) % 60 % 2 = 0
              · rw [if_pos hm, nodeLo_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
              · rw [if_neg hm, nodeHi_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
            · simp only [hr, ↓reduceDIte]
              by_cases hm : ((w - 254) % 60 - 42) % 2 = 0
              · rw [if_pos hm, nodeLo_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
              · rw [if_neg hm, nodeHi_mkNode]
                exact congrArg (fun k => b.extractLsb' k 64) (by omega)
    rw [hsw] at hword
    have hb := congrArg (fun x : U64 => x.getLsbD (bit % 64)) hword
    have h64 : bit % 64 < 64 := by omega
    have hadd : 64 * w + bit % 64 = bit := by omega
    simpa [BitVec.getLsbD_extractLsb', h64, hadd] using hb
  · have hoff : bit - 8 * 4400 < 112 := by dsimp [SIG_BYTES] at hlt; omega
    have htail : (encodeSig (decodeSig b)).extractLsb' (8 * 4400) 112 =
        b.extractLsb' (8 * 4400) 112 := by
      have h1 := extractLsb'_encodeSig_tail (decodeSig b) 0 112
      simp only [Nat.add_zero] at h1
      rw [h1]
      unfold sigTail decodeSig
      simp only [show 8 * (4404 + 2 * 0) = 8 * 4400 + 32 by decide,
                 show 8 * (4404 + 2 * 1) = 8 * 4400 + 48 by decide,
                 show 8 * (4404 + 2 * 2) = 8 * 4400 + 64 by decide,
                 show 8 * (4404 + 2 * 3) = 8 * 4400 + 80 by decide,
                 show 8 * (4404 + 2 * 4) = 8 * 4400 + 96 by decide]
      have hsub : ∀ (x : BitVec 112),
          (x.extractLsb' 96 16 ++ x.extractLsb' 80 16 ++ x.extractLsb' 64 16 ++
           x.extractLsb' 48 16 ++ x.extractLsb' 32 16 ++ x.extractLsb' 0 32).extractLsb' 0 112 = x := by
        intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add]
        split_ifs <;> (rw [decide_eq_true (by omega)]; simp only [Bool.true_and]; try (congr 1; omega))
      have hex : ∀ (o l : Nat), o + l ≤ 112 →
          b.extractLsb' (8 * 4400 + o) l = (b.extractLsb' (8 * 4400) 112).extractLsb' o l := by
        intro o l hol
        ext k hk
        have hok : o + k < 112 := by omega
        have hadd : 8 * 4400 + (o + k) = 8 * 4400 + o + k := by omega
        simp [hok, hadd]
      rw [hex 96 16 (by decide), hex 80 16 (by decide), hex 64 16 (by decide),
          hex 48 16 (by decide), hex 32 16 (by decide),
          show b.extractLsb' (8 * 4400) 32 = (b.extractLsb' (8 * 4400) 112).extractLsb' 0 32 from
            hex 0 32 (by decide)]
      exact hsub _
    have hb := congrArg (fun x : BitVec 112 => x.getLsbD (bit - 8 * 4400)) htail
    have hadd : 8 * 4400 + (bit - 8 * 4400) = bit := by omega
    simpa [BitVec.getLsbD_extractLsb', hoff, hadd] using hb

/-! ### Functional `OracleComp HashSpec` primitives -/

def queryH (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

@[simp] theorem evalWithAnswerFn_queryH (hash : Hash) (q : Query) :
    evalWithAnswerFn hash (queryH q) = hash q := by
  simp [queryH, evalWithAnswerFn]

def hashNode (q : Query) : OracleComp HashSpec Node :=
  hashLoNode <$> queryH q

@[simp] theorem evalWithAnswerFn_hashNode (hash : Hash) (q : Query) :
    evalWithAnswerFn hash (hashNode q) = hashLoNode (hash q) := by
  simp [hashNode]

/-- WOTS+C chain: starting at step `start`, apply `steps` hashes to `x`. -/
def wotsChain (layer tree leaf chain start : Nat) : Nat → Node → OracleComp HashSpec Node
  | 0, x => pure x
  | steps + 1, x => do
      let next ← hashNode (qWotsChain layer tree leaf chain start x)
      wotsChain layer tree leaf chain (start + 1) steps next

theorem wotsChain_add (layer tree leaf chain start s1 s2 : Nat) (x : Node) :
    (wotsChain layer tree leaf chain start s1 x >>=
      wotsChain layer tree leaf chain (start + s1) s2) =
    wotsChain layer tree leaf chain start (s1 + s2) x := by
  induction s1 generalizing start x with
  | zero => simp [wotsChain]
  | succ s1 ih =>
    simp only [wotsChain, bind_assoc, Nat.succ_add]
    congr 1; funext next
    rw [show start + (s1 + 1) = start + 1 + s1 by omega]
    exact ih (start + 1) next

def wotsLeafPairs (layer tree leaf : Nat) (sk : SecretKey) (capture : Fin WOTS_LEN → Nat) :
    Nat → Nat → (Fin WOTS_LEN → Node) → (Fin WOTS_LEN → Node) →
    OracleComp HashSpec ((Fin WOTS_LEN → Node) × (Fin WOTS_LEN → Node))
  | 0, _, ends, caps => pure (ends, caps)
  | rem + 1, p, ends, caps => do
      if hp : p < 11 then
        let ans ← queryH (qPrfWots layer tree leaf p sk)
        let j0 := 2 * p
        have hj0 : j0 < WOTS_LEN := by dsimp [j0, WOTS_LEN]; omega
        let c0 := capture ⟨j0, hj0⟩
        let m0 := wotsMaxDigit j0
        let mid0 ← wotsChain layer tree leaf j0 0 c0 (hashLoNode ans)
        let end0 ← wotsChain layer tree leaf j0 c0 (m0 - c0) mid0
        let ends1 := Function.update ends ⟨j0, hj0⟩ end0
        let caps1 := Function.update caps ⟨j0, hj0⟩ mid0
        if h1 : 2 * p + 1 < WOTS_LEN then
          let j1 := 2 * p + 1
          let c1 := capture ⟨j1, h1⟩
          let m1 := wotsMaxDigit j1
          let mid1 ← wotsChain layer tree leaf j1 0 c1 (hashHiNode ans)
          let end1 ← wotsChain layer tree leaf j1 c1 (m1 - c1) mid1
          let ends2 := Function.update ends1 ⟨j1, h1⟩ end1
          let caps2 := Function.update caps1 ⟨j1, h1⟩ mid1
          wotsLeafPairs layer tree leaf sk capture rem (p + 1) ends2 caps2
        else
          wotsLeafPairs layer tree leaf sk capture rem (p + 1) ends1 caps1
      else
        pure (ends, caps)

/-- Compute WOTS leaf endpoints for `(layer, tree, leaf)` using 11 paired secret queries,
also returning the intermediate node at step `capture j` for each chain `j` (used in `sign`). -/
def wotsLeafGen (layer tree leaf : Nat) (sk : SecretKey) (capture : Fin WOTS_LEN → Nat) :
    OracleComp HashSpec (Node × (Fin WOTS_LEN → Node)) := do
  let pair ← wotsLeafPairs layer tree leaf sk capture 11 0 (fun _ => 0) (fun _ => 0)
  let leafNode ← hashNode (qWotsCompress layer tree leaf pair.1)
  return (leafNode, pair.2)

def merkleReduceRow (pairQuery : Nat → Nat → Node → Node → Query) (H level : Nat)
    (nodes : Fin (2 ^ (H + 1)) → Node) :
    Nat → Nat → (Fin (2 ^ H) → Node) → OracleComp HashSpec (Fin (2 ^ H) → Node)
  | 0, _, acc => pure acc
  | rem + 1, idx, acc => do
      if hi : idx < 2 ^ H then
        have hl : 2 * idx < 2 ^ (H + 1) := by rw [Nat.pow_succ]; omega
        have hr : 2 * idx + 1 < 2 ^ (H + 1) := by rw [Nat.pow_succ]; omega
        let p ← hashNode (pairQuery (level + 1) idx (nodes ⟨2 * idx, hl⟩) (nodes ⟨2 * idx + 1, hr⟩))
        merkleReduceRow pairQuery H level nodes rem (idx + 1) (Function.update acc ⟨idx, hi⟩ p)
      else
        pure acc

/-- Generic Merkle tree bottom-up reduction of `2^H` nodes, simultaneously extracting the
`H`-node authentication path for `target`. -/
def merkleReduce (pairQuery : Nat → Nat → Node → Node → Query) :
    (H : Nat) → (level : Nat) → (Fin (2 ^ H) → Node) → Nat →
      OracleComp HashSpec (Node × (Fin H → Node))
  | 0, _, nodes, _ => pure (nodes ⟨0, by decide⟩, fun i => Fin.elim0 i)
  | H + 1, level, nodes, target => do
      let sibIdx := (target ^^^ 1) % (2 ^ (H + 1))
      let sib := nodes ⟨sibIdx, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let parents ← merkleReduceRow pairQuery H level nodes (2 ^ H) 0 (fun _ => 0)
      let sub ← merkleReduce pairQuery H (level + 1) parents (target >>> 1)
      let auth : Fin (H + 1) → Node := fun i =>
        if hi0 : i.val = 0 then sib
        else sub.2 ⟨i.val - 1, by omega⟩
      return (sub.1, auth)

/-- Generic Merkle climb from leaf `(node, target)` through `H` siblings. -/
def merkleClimb (pairQuery : Nat → Nat → Node → Node → Query) :
    (H : Nat) → (level : Nat) → Node → Nat → (Fin H → Node) → OracleComp HashSpec Node
  | 0, _, node, _, _ => pure node
  | H + 1, level, node, idx, auth => do
      let sib := auth ⟨0, Nat.succ_pos _⟩
      let (left, right) := if idx % 2 = 0 then (node, sib) else (sib, node)
      let parent ← hashNode (pairQuery (level + 1) (idx >>> 1) left right)
      merkleClimb pairQuery H (level + 1) parent (idx >>> 1)
        (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Merkle climb recovers the exact root computed by `merkleReduce`. -/
theorem eval_merkleClimb_merkleReduce (hash : Hash)
    (pairQuery : Nat → Nat → Node → Node → Query) :
    ∀ (H level : Nat) (nodes : Fin (2 ^ H) → Node) (target : Nat) (ht : target < 2 ^ H),
      let res := evalWithAnswerFn hash (merkleReduce pairQuery H level nodes target)
      evalWithAnswerFn hash (merkleClimb pairQuery H level (nodes ⟨target, ht⟩) target res.2) = res.1 := by
  intro H
  induction H with
  | zero =>
    intro level nodes target ht
    have h0 : target = 0 := by omega
    subst h0
    simp [merkleReduce, merkleClimb]
  | succ H ih =>
    intro level nodes target ht
    have hgo : ∀ (rem idx : Nat) (acc : Fin (2 ^ H) → Node) (k : Fin (2 ^ H)),
        idx + rem = 2 ^ H → idx ≤ k.val →
        evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes rem idx acc) k =
          hashLoNode (hash (pairQuery (level + 1) k.val
            (nodes ⟨2 * k.val, by rw [Nat.pow_succ]; have := k.isLt; omega⟩)
            (nodes ⟨2 * k.val + 1, by rw [Nat.pow_succ]; have := k.isLt; omega⟩))) := by
      intro rem
      induction rem with
      | zero => intro idx acc k hsum hle; have := k.isLt; omega
      | succ rem ih =>
        intro idx acc k hsum hle
        have hlt : idx < 2 ^ H := by omega
        simp only [merkleReduceRow, hlt, ↓reduceDIte, evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
        by_cases heq : idx = k.val
        · subst heq
          have hpres : ∀ (m j : Nat) (a : Fin (2 ^ H) → Node),
              k.val < j →
              evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes m j a) k = a k := by
            intro m
            induction m with
            | zero => intro j a _; simp [merkleReduceRow]
            | succ m ihm =>
              intro j a hgt
              simp only [merkleReduceRow]
              split_ifs with hjlt
              · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hashNode]
                rw [ihm (j + 1) _ (by omega)]
                have hne : k ≠ ⟨j, hjlt⟩ := by intro he; have := congrArg Fin.val he; dsimp only at this; omega
                simp [Function.update_of_ne hne]
              · simp
          rw [hpres rem (k.val + 1) _ (by omega)]
          simp [Function.update_self]
        · exact ih (idx + 1) _ k (by omega) (by omega)
    dsimp only
    simp only [merkleReduce, evalWithAnswerFn_bind, evalWithAnswerFn_pure, merkleClimb,
      evalWithAnswerFn_hashNode]
    have hdiv : target >>> 1 < 2 ^ H := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [Nat.pow_succ] at ht; omega
    have hparent :
        (evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes (2 ^ H) 0 (fun _ => 0)))
          ⟨target >>> 1, hdiv⟩ =
        hashLoNode (hash (pairQuery (level + 1) (target >>> 1)
          (if target % 2 = 0 then nodes ⟨target, ht⟩
           else nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
          (if target % 2 = 0
           then nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
           else nodes ⟨target, ht⟩))) := by
      rw [hgo (2 ^ H) 0 (fun _ => 0) ⟨target >>> 1, hdiv⟩ (Nat.zero_add _) (Nat.zero_le _)]
      have hsh : target >>> 1 = target / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hxor : (target ^^^ 1) = if target % 2 = 0 then target + 1 else target - 1 := by
        apply Nat.eq_of_testBit_eq
        intro b
        cases b with
        | zero =>
          simp only [Nat.testBit_zero]
          split_ifs with h0
          · have h1 : (target + 1) % 2 = 1 := by omega
            simp [h0, h1]
          · have h1 : target % 2 = 1 := by omega
            have h2 : (target - 1) % 2 = 0 := by omega
            simp [h1, h2]
        | succ b =>
          rw [Nat.testBit_xor]
          have h0_1 : (1 : Nat).testBit (b + 1) = false := by
            rw [Nat.testBit_succ]; simp
          rw [h0_1, Bool.xor_false]
          split_ifs with h0
          · rw [Nat.testBit_succ, Nat.testBit_succ, show (target + 1) / 2 = target / 2 by omega]
          · rw [Nat.testBit_succ, Nat.testBit_succ, show (target - 1) / 2 = target / 2 by omega]
      have hxor_lt : (target ^^^ 1) < 2 ^ (H + 1) := by
        rw [hxor]; split_ifs with h0
        · rw [Nat.pow_succ] at ht ⊢; omega
        · omega
      have hfin : (⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
          Fin (2 ^ (H + 1))) = ⟨target ^^^ 1, hxor_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hxor_lt)
      rw [hfin]
      by_cases h0 : target % 2 = 0
      · rw [if_pos h0, if_pos h0]
        congr 3
        · apply congrArg nodes; apply Fin.ext; dsimp only; rw [hsh]; omega
        · apply congrArg nodes; apply Fin.ext; dsimp only; rw [hsh, hxor, if_pos h0]; omega
      · rw [if_neg h0, if_neg h0]
        congr 3
        · apply congrArg nodes; apply Fin.ext; dsimp only; rw [hsh, hxor, if_neg h0]; omega
        · apply congrArg nodes; apply Fin.ext; dsimp only; rw [hsh]; omega
    have htail_eq :
        (fun i : Fin H =>
          (if hi0 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (H + 1)).val = 0 then
            nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          else
            (evalWithAnswerFn hash
              (merkleReduce pairQuery H (level + 1)
                (evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes (2 ^ H) 0 (fun _ => 0)))
                (target >>> 1))).2 ⟨(i.val + 1) - 1, by omega⟩)) =
        (evalWithAnswerFn hash
          (merkleReduce pairQuery H (level + 1)
            (evalWithAnswerFn hash (merkleReduceRow pairQuery H level nodes (2 ^ H) 0 (fun _ => 0)))
            (target >>> 1))).2 := by
      funext i; simp
    have hpair_fst :
        (if target % 2 = 0 then (nodes ⟨target, ht⟩, nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
         else (nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩, nodes ⟨target, ht⟩)).1 =
        (if target % 2 = 0 then nodes ⟨target, ht⟩
         else nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
      split_ifs <;> rfl
    have hpair_snd :
        (if target % 2 = 0 then (nodes ⟨target, ht⟩, nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
         else (nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩, nodes ⟨target, ht⟩)).2 =
        (if target % 2 = 0 then nodes ⟨(target ^^^ 1) % 2 ^ (H + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
         else nodes ⟨target, ht⟩) := by
      split_ifs <;> rfl
    rw [htail_eq]
    simp only [dite_true]
    rw [hpair_fst, hpair_snd, ← hparent]
    exact ih (level + 1) _ (target >>> 1) hdiv

/-! ### Top-level `keygenSpec`, `signSpec`, `verifySpec` -/

def xmssLeavesLoop (layer tree targetLeaf : Nat) (d : Node) (sk : SecretKey) :
    Nat → Nat → (Fin (2 ^ layerHp layer) → Node) → (Fin WOTS_LEN → Node) →
    OracleComp HashSpec ((Fin (2 ^ layerHp layer) → Node) × (Fin WOTS_LEN → Node))
  | 0, _, leaves, wsig => pure (leaves, wsig)
  | rem + 1, idx, leaves, wsig => do
      if hi : idx < 2 ^ layerHp layer then
        let cap : Fin WOTS_LEN → Nat :=
          if idx = targetLeaf then fun j => wotsDigit d j.val else fun _ => 0
        let wres ← wotsLeafGen layer tree idx sk cap
        let leaves' := Function.update leaves ⟨idx, hi⟩ wres.1
        let wsig' := if idx = targetLeaf then wres.2 else wsig
        xmssLeavesLoop layer tree targetLeaf d sk rem (idx + 1) leaves' wsig'
      else
        pure (leaves, wsig)

/-- Build XMSS tree for `(layer, tree)` of height `layerHp layer`, returning root and auth path
for `targetLeaf`, and capturing WOTS+C signature for `targetLeaf` with digest `d`. -/
def xmssTreeSign (layer tree targetLeaf : Nat) (d : Node) (sk : SecretKey) :
    OracleComp HashSpec (Node × (Fin (layerHp layer) → Node) × (Fin WOTS_LEN → Node)) := do
  let lres ← xmssLeavesLoop layer tree targetLeaf d sk (2 ^ layerHp layer) 0 (fun _ => 0) (fun _ => 0)
  let mres ← merkleReduce (qXmssNode layer tree) (layerHp layer) 0 lres.1 targetLeaf
  return (mres.1, mres.2, lres.2)

/-- `keygenSpec`: build top XMSS tree (layer 4, tree 0, height 7) and return its root `pk`. -/
def keygenSpec (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let xres ← xmssTreeSign 4 0 0 0 sk
  return xres.1

def grindPowLoop (r : Node) (mHash : BitVec 256) :
    Nat → Nat → OracleComp HashSpec (Option (BitVec 32 × BitVec 256))
  | 0, _ => return none
  | rem + 1, ctr => do
      let dig ← queryH (qMsgDigest ctr r mHash)
      if powOk dig then
        return some (BitVec.ofNat 32 ctr, dig)
      else
        grindPowLoop r mHash rem (ctr + 1)

/-- PoW counter search in domain 4: returns `some (gCtr, digest)` or `none` after `POW_MAX_CTR`. -/
def grindPow (r : Node) (mHash : BitVec 256) :
    OracleComp HashSpec (Option (BitVec 32 × BitVec 256)) :=
  grindPowLoop r mHash POW_MAX_CTR 0

def grindWotsLoop (layer tree leaf : Nat) (root : Node) :
    Nat → Nat → OracleComp HashSpec (Option (BitVec 16 × Node))
  | 0, _ => return none
  | rem + 1, ctr => do
      let d ← hashNode (qWotsDigest layer tree leaf ctr root)
      if wotsDigitSum d = WOTS_TARGET then
        return some (BitVec.ofNat 16 ctr, d)
      else
        grindWotsLoop layer tree leaf root rem (ctr + 1)

/-- WOTS+C counter search in domain 5: returns `some (wctr, d)` or `none` after `WOTS_MAX_CTR`. -/
def grindWots (layer tree leaf : Nat) (root : Node) :
    OracleComp HashSpec (Option (BitVec 16 × Node)) :=
  grindWotsLoop layer tree leaf root WOTS_MAX_CTR 0

def forsPairsLoop (tree0 leaf0 t target : Nat) (sk : SecretKey) :
    Nat → Nat → (Fin (2 ^ FORS_HEIGHT) → Node) → Node →
    OracleComp HashSpec ((Fin (2 ^ FORS_HEIGHT) → Node) × Node)
  | 0, _, leaves, chosenSk => pure (leaves, chosenSk)
  | rem + 1, p, leaves, chosenSk => do
      if hp : p < 2 ^ (FORS_HEIGHT - 1) then
        let ans ← queryH (qPrfFors tree0 leaf0 t p sk)
        let sk0 := hashLoNode ans
        let sk1 := hashHiNode ans
        have h0 : 2 * p < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hp ⊢; omega
        have h1 : 2 * p + 1 < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT] at hp ⊢; omega
        let l0 ← hashNode (qForsLeaf tree0 leaf0 t (2 * p) sk0)
        let l1 ← hashNode (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1)
        let leaves1 := Function.update (Function.update leaves ⟨2 * p, h0⟩ l0) ⟨2 * p + 1, h1⟩ l1
        let chosen1 := if 2 * p = target then sk0 else if 2 * p + 1 = target then sk1 else chosenSk
        forsPairsLoop tree0 leaf0 t target sk rem (p + 1) leaves1 chosen1
      else
        pure (leaves, chosenSk)

def forsTreesLoop (tree0 leaf0 : Nat) (forsIdx : Fin FORS_TREES → Nat) (sk : SecretKey) :
    Nat → Nat → (Fin FORS_TREES → Node) → (Fin FORS_TREES → Node) →
    (Fin FORS_TREES → Fin FORS_HEIGHT → Node) →
    OracleComp HashSpec ((Fin FORS_TREES → Node) × (Fin FORS_TREES → Node) ×
      (Fin FORS_TREES → Fin FORS_HEIGHT → Node))
  | 0, _, roots, sks, auths => pure (roots, sks, auths)
  | rem + 1, t, roots, sks, auths => do
      if ht : t < FORS_TREES then
        let target := forsIdx ⟨t, ht⟩
        let pres ← forsPairsLoop tree0 leaf0 t target sk (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0
        let mres ← merkleReduce (qForsNode tree0 leaf0 t) FORS_HEIGHT 0 pres.1 target
        forsTreesLoop tree0 leaf0 forsIdx sk rem (t + 1)
          (Function.update roots ⟨t, ht⟩ mres.1)
          (Function.update sks ⟨t, ht⟩ pres.2)
          (Function.update auths ⟨t, ht⟩ mres.2)
      else
        pure (roots, sks, auths)

/-- FORS signing for `(tree0, leaf0)` and 9 leaf indices `forsIdx`: builds all 9 trees of height 13
using 2-seeds-per-compression, returning `(forsRoot, forsSk, forsAuth)`. -/
def forsSign (tree0 leaf0 : Nat) (forsIdx : Fin FORS_TREES → Nat) (sk : SecretKey) :
    OracleComp HashSpec (Node × (Fin FORS_TREES → Node) × (Fin FORS_TREES → Fin FORS_HEIGHT → Node)) := do
  let tres ← forsTreesLoop tree0 leaf0 forsIdx sk FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
  let forsRoot ← hashNode (qForsCompress tree0 leaf0 tres.1)
  return (forsRoot, tres.2.1, tres.2.2)

def signTopLeavesLoop (sk : SecretKey) :
    Nat → Nat → (Fin (2 ^ 7) → Node) → OracleComp HashSpec (Fin (2 ^ 7) → Node)
  | 0, _, leaves => pure leaves
  | rem + 1, idx, leaves => do
      if hi : idx < 2 ^ 7 then
        let wres ← wotsLeafGen 4 0 idx sk (fun _ => 0)
        signTopLeavesLoop sk rem (idx + 1) (Function.update leaves ⟨idx, hi⟩ wres.1)
      else
        pure leaves

def signLayersLoop (sk : SecretKey) (pos : Nat) :
    Nat → Nat → Node →
    (Fin HT_LAYERS → Fin WOTS_LEN → Node) →
    ((i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node) →
    (Fin HT_LAYERS → BitVec 16) →
    OracleComp HashSpec (Option (Node × (Fin HT_LAYERS → Fin WOTS_LEN → Node) ×
      ((i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node) × (Fin HT_LAYERS → BitVec 16)))
  | 0, _, curRoot, wsigs, auths, wctrs => return some (curRoot, wsigs, auths, wctrs)
  | rem + 1, l, curRoot, wsigs, auths, wctrs => do
      if hl : l < 4 then
        let tree := layerTree pos l
        let leaf := layerLeaf pos l
        let some (wctr, d) ← grindWots l tree leaf curRoot | return none
        let xres ← xmssTreeSign l tree leaf d sk
        have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
        let wsigs' := Function.update wsigs ⟨l, hl5⟩ xres.2.2
        let wctrs' := Function.update wctrs ⟨l, hl5⟩ wctr
        let auths' : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
          if heq : i = ⟨l, hl5⟩ then heq ▸ xres.2.1 else auths i
        signLayersLoop sk pos rem (l + 1) xres.1 wsigs' auths' wctrs'
      else
        return some (curRoot, wsigs, auths, wctrs)

/-- Full signing specification. Note: computes layer 4 tree first to obtain `pk` AND keeps its
nodes in memory so layer 4's auth path needs zero recomputation; only leaf 4's WOTS+C signature
is computed once `d_4` is found. -/
def signSpec (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  -- Step 1: Compute top layer (layer 4, tree 0, hp = 7) leaves to get `pk`
  let topLeaves ← signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)
  let topTree ← merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0
  let pk := topTree.1
  -- Step 2: Derive R and M'
  let r ← hashNode (qPrfMsg sk msg)
  let mHash ← queryH (qPrehash pk msg)
  -- Step 3: 17-bit PoW grind
  let some (gCtr, dig) ← grindPow r mHash | return none
  let pos := digestPos dig
  let tree0 := layerTree pos 0
  let leaf0 := layerLeaf pos 0
  let forsIdx : Fin FORS_TREES → Nat := fun t => digestForsIdx dig t.val
  -- Step 4: FORS
  let forsRes ← forsSign tree0 leaf0 forsIdx sk
  -- Step 5: Layers 0..3 (each builds its height-9 XMSS tree while capturing WOTS+C sig)
  let some (root4, wsigs4, auths4, wctrs4) ←
    signLayersLoop sk pos 4 0 forsRes.1 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) | return none
  -- Step 6: Top layer 4 (reuse `topLeaves` for auth path; grind wctr_4 and sign leaf_4)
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

def verifyForsLoop (dig : BitVec 256) (tree0 leaf0 : Nat) (sig : Sig) :
    Nat → Nat → (Fin FORS_TREES → Node) → OracleComp HashSpec (Fin FORS_TREES → Node)
  | 0, _, roots => pure roots
  | rem + 1, t, roots => do
      if ht : t < FORS_TREES then
        let idx := digestForsIdx dig t
        let leaf ← hashNode (qForsLeaf tree0 leaf0 t idx (sig.forsSk ⟨t, ht⟩))
        let tRoot ← merkleClimb (qForsNode tree0 leaf0 t) FORS_HEIGHT 0 leaf idx (sig.forsAuth ⟨t, ht⟩)
        verifyForsLoop dig tree0 leaf0 sig rem (t + 1) (Function.update roots ⟨t, ht⟩ tRoot)
      else
        pure roots

def verifyWotsLoop (sig : Sig) (l : Nat) (hl : l < HT_LAYERS) (tree leaf : Nat) (d : Node) :
    Nat → Nat → (Fin WOTS_LEN → Node) → OracleComp HashSpec (Fin WOTS_LEN → Node)
  | 0, _, ends => pure ends
  | rem + 1, j, ends => do
      if hj : j < WOTS_LEN then
        let dj := wotsDigit d j
        let mj := wotsMaxDigit j
        let e ← wotsChain l tree leaf j dj (mj - dj) (sig.wotsSig ⟨l, hl⟩ ⟨j, hj⟩)
        verifyWotsLoop sig l hl tree leaf d rem (j + 1) (Function.update ends ⟨j, hj⟩ e)
      else
        pure ends

def verifyHtLoop (pos : Nat) (sig : Sig) :
    Nat → Nat → Node → OracleComp HashSpec (Option Node)
  | 0, _, curRoot => return some curRoot
  | rem + 1, l, curRoot => do
      if hl : l < HT_LAYERS then
        let tree := layerTree pos l
        let leaf := layerLeaf pos l
        let d ← hashNode (qWotsDigest l tree leaf (sig.wctr ⟨l, hl⟩).toNat curRoot)
        if wotsDigitSum d != WOTS_TARGET then
          return none
        let ends ← verifyWotsLoop sig l hl tree leaf d WOTS_LEN 0 (fun _ => 0)
        let xLeaf ← hashNode (qWotsCompress l tree leaf ends)
        let nextRoot ← merkleClimb (qXmssNode l tree) (layerHp l) 0 xLeaf leaf (sig.htAuth ⟨l, hl⟩)
        verifyHtLoop pos sig rem (l + 1) nextRoot
      else
        return some curRoot

/-- Full verification specification: checks PoW, climbs all 9 FORS trees, checks fixed WOTS+C sum
830 on each layer BEFORE running WOTS chains, and compares final root to `pk`. -/
def verifySpec (msg : Message) (pk : PublicKey) (sig : Sig) : OracleComp HashSpec Bool := do
  let mHash ← queryH (qPrehash pk msg)
  let dig ← queryH (qMsgDigest sig.gCtr.toNat sig.r mHash)
  if !powOk dig then return false
  let pos := digestPos dig
  let tree0 := layerTree pos 0
  let leaf0 := layerLeaf pos 0
  let forsRoots ← verifyForsLoop dig tree0 leaf0 sig FORS_TREES 0 (fun _ => 0)
  let forsRoot ← hashNode (qForsCompress tree0 leaf0 forsRoots)
  let some topRoot ← verifyHtLoop pos sig HT_LAYERS 0 forsRoot | return false
  return decide (topRoot = pk)

end ShrincsGolfCandidate.Spec
