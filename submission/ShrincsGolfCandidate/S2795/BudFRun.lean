-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.BudFTab
import ShrincsGolfCandidate.S2795.RedSignRun

/-!
# The signer's caps (`BudFRun.lean`)

`signPlain` is the signer without the rejection cap and without the lists of failed leaves: it signs the first digest whose four leaves find a
word. `run_link`: the real signer does the same, unless it meets 26 failed leaves, none of layers 2 and 3 twice, before that digest.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Red ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

attribute [local instance 10] Classical.propDecidable

/-! ### The plain signer -/

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

end

/-! ### The search is `Miss` -/

/-! ### The real signer and the plain one -/

theorem leaf_two {p q : HTPos} (e : wotsLeafAt 2 p = wotsLeafAt 2 q) : (p.lf3.val, p.lf2.val) = (q.lf3.val, q.lf2.val) := by
  have h := congrArg WotsLeaf.below e
  rw [below_wotsLeafAt, below_wotsLeafAt] at h
  have := p.lt; have := q.lt
  simp only [HTPos.nat, show ((2 : Fin 4).val) = 2 from rfl, htBitOffset] at h
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

theorem leaf_three {p q : HTPos} (e : wotsLeafAt 3 p = wotsLeafAt 3 q) : p.lf3.val = q.lf3.val := by
  have h := congrArg WotsLeaf.below e
  rw [below_wotsLeafAt, below_wotsLeafAt] at h
  have := p.lt; have := q.lt
  simp only [HTPos.nat, show ((3 : Fin 4).val) = 3 from rfl, htBitOffset] at h
  omega

section
variable (dec : BitVec 256 → Option GoodDigest) (a : Nat → BitVec 256) (W : CWords)

/-- The lists of failed leaves are right and hold the leaves `S` of layers 2 and 3. -/
structure MemoOk (S : Finset WotsLeaf) (bad3 : List Nat) (bad2 : List (Nat × Nat)) : Prop where
  s3 : ∀ p : HTPos, p.lf3.val ∈ bad3 → W (wotsLeafAt 3 p) = none
  s2 : ∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ bad2 → W (wotsLeafAt 2 p) = none
  m3 : ∀ p : HTPos, wotsLeafAt 3 p ∈ S → p.lf3.val ∈ bad3
  m2 : ∀ p : HTPos, wotsLeafAt 2 p ∈ S → (p.lf3.val, p.lf2.val) ∈ bad2

variable {W}

theorem MemoOk.insert {S : Finset WotsLeaf} {bad3 : List Nat} {bad2 : List (Nat × Nat)} (M : MemoOk W S bad3 bad2) {q : HTPos} {l : Fin 4}
    (hl : W (wotsLeafAt l q) = none) : MemoOk W (insert (wotsLeafAt l q) S) (if l.val = 3 then q.lf3.val :: bad3 else bad3)
      (if l.val = 2 then (q.lf3.val, q.lf2.val) :: bad2 else bad2) where
  s3 p hp := by
    split_ifs at hp with h3
    · rcases List.mem_cons.1 hp with hp | hp
      · obtain rfl : l = 3 := Fin.ext h3
        rw [wotsLeafAt_three_congr hp]; exact hl
      · exact M.s3 p hp
    · exact M.s3 p hp
  s2 p hp := by
    split_ifs at hp with h2
    · rcases List.mem_cons.1 hp with hp | hp
      · obtain rfl : l = 2 := Fin.ext h2
        rw [wotsLeafAt_two_congr (congrArg Prod.fst hp) (congrArg Prod.snd hp)]; exact hl
      · exact M.s2 p hp
    · exact M.s2 p hp
  m3 p hp := by
    rcases Finset.mem_insert.1 hp with e | hp
    · obtain rfl : 3 = l := congrArg WotsLeaf.l e
      rw [if_pos (show ((3 : Fin 4).val) = 3 from rfl), leaf_three e]; exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (M.m3 p hp)
      · exact M.m3 p hp
  m2 p hp := by
    rcases Finset.mem_insert.1 hp with e | hp
    · obtain rfl : 2 = l := congrArg WotsLeaf.l e
      rw [if_pos (show ((2 : Fin 4).val) = 2 from rfl), leaf_two e]; exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (M.m2 p hp)
      · exact M.m2 p hp

end

end ShrincsGolfCandidate.S2795.BudF
