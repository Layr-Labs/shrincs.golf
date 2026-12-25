-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
import ShrincsGolfCandidate.Match.PairedProg
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.RedPlantUp2
import ShrincsGolfCandidate.Match.SparseCorrect
set_option debug.skipKernelTC true

/-! Cached signing against one family of selected pairs. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)

theorem posULog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  obtain ⟨h0, h1, h2, h3⟩ := HTPos.lt p
  have e1 : htLeaf 1 p.nat = p.lf1.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 9 % 2 ^ 10 = _; omega
  have e3 : htLeaf 3 p.nat = p.lf3.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 28 % 2 ^ 9 = _; omega
  unfold posULog; rw [e1, e3]; rfl
theorem posU_nat (p : HTPos) : posU (posFin p).val = p.U := by unfold posU; rw [show (posFin p).val = p.nat from rfl, posULog_nat]; rfl

theorem xor_one (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h]; exact Nat.xor_one_of_even (Nat.even_iff.2 h)
  · rw [if_neg (by omega)]; exact Nat.xor_one_of_odd (Nat.odd_iff.2 h)

/-- The sibling leaf, by its number and by its index in the tree. -/
theorem sibLeaf {l lf : Nat} (hl : l < 4) (h : lf < htN l) : lf ^^^ 1 < htN l ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 := by
  have e : htDeep l % 4 = 0 ∧ htN l % 2 = 0 ∧ htDeep l ≤ htN l := by interval_cases l <;> decide
  unfold leafAtIdx shallow leafIdx
  rw [xor_one lf]
  split_ifs <;> first | omega | (exfalso; assumption) | (rw [xor_one]; split_ifs <;> omega)

/-! ### Subtrees -/

theorem sub_zero (p : HTPos) : (wotsLeafAt 0 p).sub = .fts (posFin p) := by
  exact (dif_pos rfl).trans (congrArg STree.fts (Fin.ext (PkE.below_zero p)))
theorem sub_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).sub = .ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree := by
  exact (dif_neg (Nat.succ_ne_zero l)).trans (congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (PkE.below_succ p hl)))
theorem top_tree (p : HTPos) : STree.ht 3 (wotsLeafAt 3 p).tree = topTree := by
  have h : (wotsLeafAt 3 p).tree.val < 1 := (wotsLeafAt 3 p).tree.isLt
  exact congrArg (STree.ht 3) (Fin.ext (Nat.lt_one_iff.1 h))

abbrev Pairs := STree → Option (VT × VT)

def here (p : HTPos) (l : Fin 4) := STree.ht l (wotsLeafAt l p).tree

/-- Only selected pairs are used to choose the next carry. The word and
the active chains are needed separately on the success branch. -/
structure Valid (P : Pairs) (c : PrefixCache) : Prop where
  win : ∀ (p : HTPos) (l : Nat) (hl : l < 3) (w : Selected),
    c.wins.lookup (l, htTree l p.nat) = some w → P (here p ⟨l, by omega⟩) = some w.pair
  low : ∀ p : HTPos, htTree 0 p.nat ∈ c.bad1 → P (here p 0) = none
  last : ∀ p : HTPos, p.nat ∈ c.bad0 → P (.fts (posFin p)) = none

variable {P : Pairs} {c : PrefixCache}

theorem init (P : Pairs) : Valid P {} := by
  constructor <;> simp

theorem here_eq {p r : HTPos} {l : Fin 4}
    (h : htTree l.val p.nat = htTree l.val r.nat) : here p l = here r l :=
  congrArg (STree.ht l) (Fin.ext h)

theorem Valid.add (hc : Valid P c) {p : HTPos} {l : Nat} (hl : l < 3) (w : Selected)
    (hw : P (here p ⟨l, by omega⟩) = some w.pair) :
    Valid P { c with wins := ((l,htTree l p.nat), w) :: c.wins } := by
  refine ⟨?_, hc.low, hc.last⟩
  intro r j hj v hv
  dsimp only at hv
  rw [List.lookup_cons] at hv
  cases he : (j,htTree j r.nat) == (l,htTree l p.nat) with
  | false => rw [he] at hv; exact hc.win r j hj v hv
  | true =>
    rw [he] at hv
    obtain rfl := Option.some.inj hv
    obtain ⟨rfl,et⟩ := Prod.mk.inj (eq_of_beq he)
    exact (congrArg P (here_eq (p := r) (r := p) (l := ⟨j, by omega⟩) et)).trans hw

theorem Valid.mark1 (hc : Valid P c) {p : HTPos} (e : P (here p 0) = none) :
    Valid P (c.mark p 1) := by
  refine ⟨hc.win, ?_, hc.last⟩
  intro r hr
  rcases List.mem_cons.1 hr with h | h
  · exact (congrArg P (here_eq (p := r) (r := p) (l := 0) h)).trans e
  · exact hc.low r h

theorem Valid.mark0 (hc : Valid P c) {p : HTPos} (e : P (.fts (posFin p)) = none) :
    Valid P (c.mark p 0) := by
  refine ⟨hc.win, hc.low, ?_⟩
  intro r hr
  rcases List.mem_cons.1 hr with h | h
  · rw [show posFin r = posFin p from Fin.ext h]; exact e
  · exact hc.last r h

def layer (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) :=
  let tree := htTree l p.nat
  let ends := (evalWithAnswerFn h (PairedVerify.NewRow.htLeavesM seed l tree (some (p.leafAt l)))).1
  let cr := (auth0Strip (l + 1) up).2
  let ctx := upCtx (htCtx l tree ends) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))
  evalWithAnswerFn h (fullU ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))

/-- The only two single-search facts needed to handle every cache state. -/
structure Searches (P : Pairs) (h : Hash) (seed : BitVec 128) : Prop where
  ht : ∀ (p : HTPos) (l : Nat) (hl : l < 3) (q : VT × VT),
    P (here p ⟨l+1, by omega⟩) = some q →
    layer h seed p l (sibling p (l+1) q) = P (here p ⟨l, by omega⟩)
  fts : ∀ (gd : PairedVerify.Item) (q : VT × VT), P (here gd.pos 0) = some q →
    evalWithAnswerFn h (PairedVerify.tryFts seed gd (sibling gd.pos 0 q)) = none →
    P (.fts (posFin gd.pos)) = none

variable {h : Hash} {seed : BitVec 128}

def Result (P : Pairs) (p : HTPos) (l : Fin 4) (c : PrefixCache) :
    Option (Selected × Active × PrefixCache) → Prop
  | none => P (here p l) = none
  | some (w,_,c') => P (here p l) = some w.pair ∧ Valid P c' ∧ c'.bad3 = c.bad3 ∧ c'.bad2 = c.bad2

theorem Searches.step (S : Searches P h seed) (hc : Valid P c) (p : HTPos)
    {l : Nat} (hl : l < 3) {q : VT × VT} (hp : P (here p ⟨l+1, by omega⟩) = some q) :
    Result P p ⟨l, by omega⟩ c
      (evalWithAnswerFn h (PairedVerify.NewRow.signTreeM seed p l (sibling p (l+1) q) c)) := by
  have key := S.ht p l hl q hp
  rw [PairedVerify.NewRow.signTreeM]
  dsimp only
  cases hit : c.wins.lookup (l,htTree l p.nat) with
  | some v =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact ⟨hc.win p l hl v hit, hc, rfl, rfl⟩
  | none =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    unfold layer at key
    dsimp only at key
    rw [key]
    cases he : P (here p ⟨l, by omega⟩) with
    | none => rw [evalWithAnswerFn_pure]; exact he
    | some a =>
      dsimp only
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact ⟨he, hc.add hl _ he, rfl, rfl⟩

end ShrincsGolfCandidate.S2769.Red.SignU
