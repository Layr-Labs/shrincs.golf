-- 2026-12-18, Kasimir. Paired route projection and codebook caps.
-- Adapted from CodeWBase and S2795/RedDiscFts in Sikloon-btc PR 1008,
-- 95b69c39d6fd, previously modified 2026-12-16 by PiHiker from
-- matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.S2795.RedDiscFts
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.S2769.PairedVerify (weight books midRank edgeRank Books)
open Paired (Selection path energy)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Paired.Selection.leaf (c : Selection) (r : Nat) := (path c).leaf r
def Paired.Selection.lf (c : Selection) := (path c).lf
def View.owner (U : Nat) (c : Selection) := CodeW.owner U (path c)

def Paired.Selection.digitsAt (c : Selection) (U r : Nat) :=
  if 2 ≤ r ∧ r < 14 then (books.table (weight c r)).getD (midRank c r).val []
  else (wordsAt U (View.owner U c r) r).getD (edgeRank c r) []

def Paired.Selection.digitAt (c : Selection) (U r d : Nat) := (c.digitsAt U r).getD d 0
def Paired.Selection.digit (c : Selection) (r d : Nat) := c.digitAt 0 r d

namespace View

theorem digits_match (g : S2769.PairedVerify.Item) (r : Nat) :
    g.c.digitsAt g.pos.U r = S2769.PairedVerify.digits books g r := rfl

theorem owner_match (g : S2769.PairedVerify.Item) (r : Nat) :
    owner g.pos.U g.c r = g.owner r := rfl

private theorem get_book {cs : List Nat} {e n : Nat} {w : List (List Nat)}
    (hw : BookOK cs e n w) (i : Nat) (hi : i < n) :
    let ds := w.getD i []
    ds.length = cs.length ∧ ds.sum = e ∧ ∀ d < ds.length, ds.getD d 0 ≤ cs.getD d 0 := by
  apply hw.2
  have he := hi.trans_eq hw.1.symm
  rw [List.getD_eq_getElem _ _ he]
  exact List.getElem_mem he

theorem digits_spec (U : Nat) (c : Selection) {r : Nat} (hr : r < 15) :
    let ds := c.digitsAt U r
    ds.length = (capsAt U (owner U c r) r).length ∧ ds.sum = weight c r ∧
    ∀ d < ds.length, ds.getD d 0 ≤ (capsAt U (owner U c r) r).getD d 0 := by
  by_cases h : 2 ≤ r ∧ r < 14
  · have hc : capsAt U (owner U c r) r = [8,8,6] := by
      simp only [capsAt, CodeW.caps, if_neg (show r ≠ 1 by omega),
        if_neg (show r ≠ 0 by omega), if_neg (show ¬r < 2 by omega), if_pos h.2]
    have he : weight c r = 8 ∨ weight c r = 9 := by
      simp only [weight, if_pos h, energy]
      split <;> omega
    simp only [Selection.digitsAt, if_pos h, hc]
    rcases he with he | he
    · rw [he]; exact get_book books.eight _ (midRank c r).isLt
    · rw [he]; exact get_book books.nine _ (midRank c r).isLt
  · simp only [Selection.digitsAt, weight, if_neg h]
    apply get_book (wordsAt_ok _ _ _ hr)
    unfold edgeRank roundN
    split_ifs <;> omega


theorem digitAt_le (U : Nat) (c : Selection) {r : Nat} (hr : r < 15) (d : Nat) :
    c.digitAt U r d ≤ capAt U (owner U c r) r d := by
  by_cases hd : d < (c.digitsAt U r).length
  · exact (digits_spec U c hr).2.2 d hd
  · rw [Selection.digitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

theorem digit_le (c : Selection) (hr : 14 < 15) (d : Nat) :
    c.digit 14 d ≤ cap 14 d := digitAt_le 0 c hr d

theorem owner_lt_nOwners {U : Nat} (hU : 0 < U) (c : Selection) :
    ∀ r < 15, owner U c r < nOwners U r := S2769.owner_lt_nOwners hU (path c)

theorem owner_zero (U : Nat) (c : Selection) : owner U c 0 = c.u.val % U := rfl

def meets (r d : Nat) (t h : Selection) : Prop :=
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digit r d ≤ h.digit r d)

/-- Some signature used owner `o` in round `r`. -/
def opened (U : Nat) (S : Set Selection) (r o : Nat) : Prop := ∃ h ∈ S, owner U h r = o

/-- The whole owner is known `k` rounds before the last: opened, or all its children are known. -/
def knownRev (U : Nat) (S : Set Selection) : Nat → Nat → Prop
  | 0, o => opened U S 14 o
  | k + 1, o => opened U S (13 - k) o ∨ ∀ x < 2 ^ roundL (13 - k), knownRev U S k (child (13 - k) o x)

def known (U : Nat) (S : Set Selection) (r o : Nat) : Prop := knownRev U S (14 - r) o

/-- Rounds 0 to 13: at every level a signature of the same owner helps, or all children `K` below the sibling node are known. -/
def coveredAt (U : Nat) (S : Set Selection) (K : Nat → Nat → Prop) (t : Selection) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ meets r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬ agr (roundL r) (d + 1) (t.leaf r) x → K (r + 1) (child r (owner U t r) x)

/-- A target with guard digit 0 needs only the leaf node, and a signature at the sibling leaf with a full level-1 digit sends it. -/
def leafSent (t h : Selection) : Prop := t.digit 14 2 = 0 ∧ agr 2 1 (t.leaf 14) (h.leaf 14) ∧ h.digit 14 1 = cap 14 1

/-- Last round: two edges and the guard. -/
def coveredLast (U : Nat) (S : Set Selection) (t : Selection) : Prop :=
  ∀ d < 3, ∃ h ∈ S, owner U h 14 = owner U t 14 ∧ (meets 14 d t h ∨ d = 2 ∧ leafSent t h)

/-- **True coverage.** -/
def covered (U : Nat) (S : Set Selection) (t : Selection) : Prop :=
  (∀ r < 14, coveredAt U S (known U S) t r) ∧ coveredLast U S t

/-- **Direct coverage**: children count only if a signature opened them, and the target's own owner or its child is opened. -/
def coveredD (U : Nat) (S : Set Selection) (t : Selection) : Prop :=
  (∀ r < 14, coveredAt U S (opened U S) t r ∧ (opened U S r (owner U t r) ∨ opened U S (r + 1) (owner U t (r + 1)))) ∧
    coveredLast U S t

theorem knownRev_mono {U : Nat} {S T : Set Selection} (h : S ⊆ T) : ∀ k o, knownRev U S k o → knownRev U T k o
  | 0, _, ⟨c, hc, e⟩ => ⟨c, h hc, e⟩
  | _ + 1, _, .inl ⟨c, hc, e⟩ => .inl ⟨c, h hc, e⟩
  | k + 1, _, .inr a => .inr fun x hx => knownRev_mono h k _ (a x hx)

theorem covered_mono {U : Nat} {S T : Set Selection} (h : S ⊆ T) {t : Selection} (c : covered U S t) : covered U T t := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · rcases c.1 r hr d hd with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, h hi, e⟩
    · exact .inr fun x hx h1 h2 => knownRev_mono h _ _ (a x hx h1 h2)
  · obtain ⟨i, hi, e⟩ := c.2 d hd
    exact ⟨i, h hi, e⟩

theorem opened_known {U : Nat} {S : Set Selection} {r o : Nat} (hr : r ≤ 14) (h : opened U S r o) : known U S r o := by
  unfold known
  rcases Nat.eq_or_lt_of_le hr with rfl | hr
  · exact h
  · rw [show 14 - r = (13 - r) + 1 by omega]
    exact .inl (by rwa [show 13 - (13 - r) = r by omega])

theorem covered_of_direct {U : Nat} {S : Set Selection} {t : Selection} (c : coveredD U S t) : covered U S t :=
  ⟨fun r hr d hd => (((c.1 r hr).1 d hd)).imp id fun a x hx h1 h2 => opened_known (by omega) (a x hx h1 h2), c.2⟩

theorem not_covered_empty {U : Nat} {t : Selection} : ¬ covered U ∅ t := fun c => by
  obtain ⟨_, h, _⟩ := c.2 0 (by decide); exact h

/-- Half `b` (8 of the 16 children) of round-0 owner `o` is known from signatures of other round-0 owners. -/
def halfKnown (U : Nat) (S : Set Selection) (o b : Nat) : Prop :=
  ∀ x < 8, known U {h ∈ S | owner U h 0 ≠ o} 1 (child 0 o (8 * b + x))

/-- Some half, or both halves, of a round-0 owner are known without a signature of that owner. Both only grow with `S`. -/
def someHalf (U : Nat) (S : Set Selection) : Prop := ∃ o < U, ∃ b < 2, halfKnown U S o b
def someRoot (U : Nat) (S : Set Selection) : Prop := ∃ o < U, ∀ b < 2, halfKnown U S o b


abbrev Ranks := Fin 512 × Fin 512 × (Fin 6 → Fin 2 × Fin 256 × Fin 256) × Paired.Stop

def ofPath {U : Nat} (p : Pth U) (x : Ranks) : Selection where
  u := Fin.ofNat 64 p.1.val
  first := (p.2 0,x.1)
  second := (p.2 1,x.2.1)
  mid j := ((x.2.2.1 j).1,
    (Fin.ofNat 8 (p.2 ⟨2+2*j.val,by omega⟩).val,(x.2.2.1 j).2.1),
    (Fin.ofNat 8 (p.2 ⟨3+2*j.val,by omega⟩).val,(x.2.2.1 j).2.2))
  last := x.2.2.2

section
attribute [local instance 10] Classical.propDecidable
noncomputable def avgSig (q : Nat) (f : Set Selection → ℚ) : ℚ :=
  umean (Fin q → Selection) fun H => f (Set.range H)

namespace Route

def meets (U r d : Nat) (t h : Selection) : Prop :=
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digitAt U r d ≤ h.digitAt U r d)

def coveredAt (U : Nat) (S : Set Selection) (K : Nat → Nat → Prop) (t : Selection) (r : Nat) : Prop :=
  ∀ d < roundL r, (∃ h ∈ S, owner U h r = owner U t r ∧ meets U r d t h) ∨
    ∀ x < 2 ^ roundL r, agr (roundL r) d (t.leaf r) x → ¬ agr (roundL r) (d + 1) (t.leaf r) x → K (r + 1) (child r (owner U t r) x)

def covered (U : Nat) (S : Set Selection) (t : Selection) : Prop :=
  (∀ r < 14, coveredAt U S (known U S) t r) ∧ coveredLast U S t

/-- **Direct coverage**: children count only if a signature opened them, and the target's own owner or its child is opened. -/
def coveredD (U : Nat) (S : Set Selection) (t : Selection) : Prop :=
  (∀ r < 14, coveredAt U S (opened U S) t r ∧ (opened U S r (owner U t r) ∨ opened U S (r + 1) (owner U t (r + 1)))) ∧
    coveredLast U S t

theorem covered_mono {U : Nat} {S T : Set Selection} (h : S ⊆ T) {t : Selection} (c : covered U S t) : covered U T t := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · rcases c.1 r hr d hd with ⟨i, hi, e⟩ | a
    · exact .inl ⟨i, h hi, e⟩
    · exact .inr fun x hx h1 h2 => knownRev_mono h _ _ (a x hx h1 h2)
  · obtain ⟨i, hi, e⟩ := c.2 d hd
    exact ⟨i, h hi, e⟩

theorem covered_of_direct {U : Nat} {S : Set Selection} {t : Selection} (c : coveredD U S t) : covered U S t :=
  ⟨fun r hr d hd => (((c.1 r hr).1 d hd)).imp id fun a x hx h1 h2 => opened_known (by omega) (a x hx h1 h2), c.2⟩

theorem not_covered_empty {U : Nat} {t : Selection} : ¬ covered U ∅ t := fun c => by
  obtain ⟨_, h, _⟩ := c.2 0 (by decide); exact h

noncomputable def pathCov (U : Nat) [NeZero U] (S : Set Selection) (p : Pth U) : ℚ :=
  umean (Ranks) fun x => if coveredD U S (ofPath p x) then 1 else 0

noncomputable def covDir (U : Nat) (S : Set Selection) : ℚ := umean Selection fun t => if coveredD U S t then 1 else 0
noncomputable def covTrue (U : Nat) (S : Set Selection) : ℚ := umean Selection fun t => if covered U S t then 1 else 0

def MeanLe (U q : Nat) (m : ℚ) : Prop := avgSig q (covDir U) ≤ m
def PairLe (U q : Nat) [NeZero U] (b : ℚ) : Prop :=
  avgSig q (fun S => umean (Pth U) fun p => ∑ p' : Pth U, if p' = p then 0 else pathCov U S p * pathCov U S p') ≤ b
def PathLe (U q : Nat) [NeZero U] (a b : ℚ) : Prop :=
  ∃ heavy : (Fin q → Selection) → Pth U → Prop,
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p => if heavy H p then pathCov U (Set.range H) p else 0) ≤ a ∧
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p => if heavy H p then 0 else pathCov U (Set.range H) p ^ 2) ≤ b

end Route
end


open ShrincsGolfCandidate.S2795.Red (sib_eq sib_iff div_level)

/-- All children below node `i` at depth `j` of owner `o` in round `r` are known. The last round has no children. -/
def SubK (U : Nat) (S : Set Selection) (r o j i : Nat) : Prop :=
  r < 14 ∧ ∀ x < 2 ^ roundL r, x / 2 ^ (roundL r - j) = i → known U S (r + 1) (child r o x)

/-- Value after `st` steps of the chain on node `i` of depth `d + 1`: a signature passes through the node, or sends a value of this chain
that is not later, or all children below are known. -/
def EdgeK (U : Nat) (S : Set Selection) (r o d i st : Nat) : Prop :=
  (∃ h ∈ S, owner U h r = o ∧ (h.leaf r / 2 ^ (roundL r - (d + 1)) = i ∨
    h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = i ∧ capAt U o r d - h.digitAt U r d ≤ st)) ∨ SubK U S r o (d + 1) i

/-- Value after `st` steps of the guard chain of leaf `x`. Its end is the leaf node, which a neighbour with a full digit sends too. -/
def GuardK (U : Nat) (S : Set Selection) (o x st : Nat) : Prop :=
  ∃ h ∈ S, owner U h 14 = o ∧ (h.leaf 14 = x ∧ 17 - h.digit 14 2 ≤ st ∨ st = 17 ∧ h.leaf 14 ^^^ 1 = x ∧ cap 14 1 - h.digit 14 1 = 0)

/-- Node `i` at height `k` of the tree over the round-0 owners. -/
def TreeK (U : Nat) (S : Set Selection) (k i : Nat) : Prop :=
  (∃ h ∈ S, owner U h 0 / 2 ^ k = i ∨ owner U h 0 / 2 ^ k ^^^ 1 = i) ∨ ∀ u < U, u / 2 ^ k = i → known U S 0 u

variable {U : Nat} {S T : Set Selection}

theorem roundL_gt (r : Nat) : 1 < roundL r := by unfold roundL; split_ifs <;> decide

/-! ### Numbers -/

theorem leaf_lt (c : Selection) (r : Nat) : c.leaf r < 2 ^ roundL r :=
  S2769.leaf_lt (path c) r

theorem owner_succ (U : Nat) (c : Selection) {r : Nat} (hr : r < 15) :
    owner U c (r + 1) = child r (owner U c r) (c.leaf r) :=
  S2769.owner_succ U (path c) hr

theorem known_last {o : Nat} : known U S 14 o ↔ opened U S 14 o := Iff.rfl
theorem known_step {r o : Nat} (hr : r < 14) : known U S r o ↔ opened U S r o ∨ ∀ x < 2 ^ roundL r, known U S (r + 1) (child r o x) := by
  unfold known
  rw [show 14 - r = (13 - r) + 1 by omega, show 14 - (r + 1) = 13 - r by omega]
  conv_lhs => rw [knownRev]
  rw [show 13 - (13 - r) = r by omega]

theorem known_mono (h : S ⊆ T) {r o : Nat} (k : known U S r o) : known U T r o := knownRev_mono h _ _ k

/-- Nothing is known without a signature. -/
theorem knownRev_nonempty : ∀ k o, knownRev U S k o → S.Nonempty
  | 0, _, ⟨c, hc, _⟩ => ⟨c, hc⟩
  | _ + 1, _, .inl ⟨c, hc, _⟩ => ⟨c, hc⟩
  | k + 1, _, .inr a => knownRev_nonempty k _ (a 0 (by positivity))

/-! ### Monotone -/

theorem SubK.mono (h : S ⊆ T) {r o j i : Nat} (k : SubK U S r o j i) : SubK U T r o j i := ⟨k.1, fun x hx e => known_mono h (k.2 x hx e)⟩
theorem EdgeK.mono (h : S ⊆ T) {r o d i st : Nat} (k : EdgeK U S r o d i st) : EdgeK U T r o d i st :=
  k.imp (fun ⟨c, hc, e⟩ => ⟨c, h hc, e⟩) (SubK.mono h)
theorem GuardK.mono (h : S ⊆ T) {o x st : Nat} : GuardK U S o x st → GuardK U T o x st := fun ⟨c, hc, e⟩ => ⟨c, h hc, e⟩
theorem TreeK.mono (h : S ⊆ T) {k i : Nat} (a : TreeK U S k i) : TreeK U T k i :=
  a.imp (fun ⟨c, hc, e⟩ => ⟨c, h hc, e⟩) fun a u hu e => known_mono h (a u hu e)

/-! ### Hashing leads to nothing else -/

theorem EdgeK.later {r o d i st st' : Nat} (hs : st ≤ st') (k : EdgeK U S r o d i st) : EdgeK U S r o d i st' :=
  k.imp (fun ⟨c, hc, e, h⟩ => ⟨c, hc, e, h.imp id fun h => ⟨h.1, h.2.trans hs⟩⟩) id

theorem subK_up {r o j i : Nat} (hj : j < roundL r) (h0 : SubK U S r o (j + 1) (2 * i)) (h1 : SubK U S r o (j + 1) (2 * i + 1)) :
    SubK U S r o j i := by
  refine ⟨h0.1, fun x hx e => ?_⟩
  rw [div_level hj] at e
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (roundL r - (j + 1))) with h | h
  · exact h0.2 x hx (by omega)
  · exact h1.2 x hx (by omega)

/-- Two chain ends give the node above them. -/
theorem edgeK_up {r o d i st st' s : Nat} (hd : d + 1 < roundL r) (h0 : EdgeK U S r o (d + 1) (2 * i) st)
    (h1 : EdgeK U S r o (d + 1) (2 * i + 1) st') : EdgeK U S r o d i s := by
  have key : ∀ {b st}, b / 2 = i → (∃ h ∈ S, owner U h r = o ∧ (h.leaf r / 2 ^ (roundL r - (d + 1 + 1)) = b ∨
      h.leaf r / 2 ^ (roundL r - (d + 1 + 1)) ^^^ 1 = b ∧ capAt U o r (d + 1) - h.digitAt U r (d + 1) ≤ st)) → EdgeK U S r o d i s := by
    rintro b st hb ⟨h, hS, ho, e⟩
    refine .inl ⟨h, hS, ho, .inl ?_⟩
    rw [div_level hd]
    rcases e with e | ⟨e, _⟩
    · omega
    · have := (sib_iff _ _).1 e; omega
  rcases h0 with h0 | h0
  · exact key (by omega) h0
  rcases h1 with h1 | h1
  · exact key (by omega) h1
  exact .inr (subK_up hd h0 h1)

/-- **The two chain ends on top of an owner are known only if the owner is `known`.** -/
theorem edgeK_top {r o st st' : Nat} (hr : r < 15) (h0 : EdgeK U S r o 0 0 st) (h1 : EdgeK U S r o 0 1 st') : known U S r o := by
  rcases h0 with ⟨h, hS, ho, _⟩ | h0
  · exact opened_known (by omega) ⟨h, hS, ho⟩
  rcases h1 with ⟨h, hS, ho, _⟩ | h1
  · exact opened_known (by omega) ⟨h, hS, ho⟩
  refine (known_step h0.1).2 (.inr fun x hx => ?_)
  refine (subK_up (i := 0) (by have := roundL_gt r; omega) h0 h1).2 x hx ?_
  rw [Nat.sub_zero]; exact Nat.div_eq_of_lt hx

theorem edgeK_of_known {r o b : Nat} (hr : r < 15) (hb : b < 2) (k : known U S r o) : EdgeK U S r o 0 b (capAt U o r 0) := by
  have hop : opened U S r o → EdgeK U S r o 0 b (capAt U o r 0) := by
    rintro ⟨h, hS, ho⟩
    have hl := leaf_lt h r
    have h2 : h.leaf r / 2 ^ (roundL r - (0 + 1)) < 2 := by
      apply Nat.div_lt_of_lt_mul; rw [← pow_succ]; rwa [show roundL r - (0 + 1) + 1 = roundL r by have := roundL_gt r; omega]
    refine .inl ⟨h, hS, ho, ?_⟩
    generalize h.leaf r / 2 ^ (roundL r - (0 + 1)) = q at h2 ⊢
    by_cases e : q = b
    · exact .inl e
    · exact .inr ⟨(sib_iff _ _).2 ⟨by omega, e⟩, Nat.sub_le _ _⟩
  rcases Nat.lt_or_ge r 14 with h14 | h14
  · rcases (known_step h14).1 k with k | k
    · exact hop k
    · exact .inr ⟨h14, fun x hx _ => k x hx⟩
  · obtain rfl : r = 14 := by omega
    exact hop k

/-- The leaf above a known child. -/
theorem edgeK_leaf {r o x st : Nat} (hr : r < 14) (k : known U S (r + 1) (child r o x)) : EdgeK U S r o (roundL r - 1) x st := by
  refine .inr ⟨hr, fun y _ e => ?_⟩
  rw [show roundL r - (roundL r - 1 + 1) = 0 by omega, pow_zero, Nat.div_one] at e
  rwa [e]

/-- The start itself requires the maximal guard digit on this very leaf.
The sibling exception only discloses the endpoint. -/
theorem guardK_start_iff {o x : Nat} :
    GuardK U S o x 0 ↔ ∃ h ∈ S, owner U h 14 = o ∧ h.leaf 14 = x ∧ h.digitAt U 14 2 = 17 := by
  have same (h : Selection) : h.digitAt U 14 2 = h.digit 14 2 := rfl
  constructor
  · rintro ⟨h,hh,ho,⟨hx,hs⟩ | ⟨he,_⟩⟩
    · have hle : h.digit 14 2 ≤ 17 := digit_le h (by decide : 14 < 15) 2
      exact ⟨h,hh,ho,hx,by rw [same]; omega⟩
    · cases he
  · rintro ⟨h,hh,ho,hx,hd⟩
    rw [same] at hd
    exact ⟨h,hh,ho,.inl ⟨hx,by omega⟩⟩

theorem GuardK.next {o x st : Nat} (hs : st < 17) (k : GuardK U S o x st) : GuardK U S o x (st + 1) := by
  obtain ⟨h, hS, ho, e | e⟩ := k
  · exact ⟨h, hS, ho, .inl ⟨e.1, by omega⟩⟩
  · omega

/-- The end of the guard chain is the leaf node of the last round. -/
theorem guardK_end {o x : Nat} : GuardK U S o x 17 ↔ EdgeK U S 14 o 1 x 0 := by
  have e0 : ∀ y, y / 2 ^ (roundL 14 - (1 + 1)) = y := fun y => Nat.div_one y
  constructor
  · rintro ⟨h, hS, ho, e | e⟩
    · exact .inl ⟨h, hS, ho, .inl ((e0 _).trans e.1)⟩
    · exact .inl ⟨h, hS, ho, .inr ⟨by rw [e0]; exact e.2.1, e.2.2.le⟩⟩
  · rintro (⟨h, hS, ho, e⟩ | e)
    · rw [e0] at e
      exact ⟨h, hS, ho, e.imp (fun e => ⟨e, Nat.sub_le _ _⟩) fun e => ⟨rfl, e.1, Nat.le_zero.mp e.2⟩⟩
    · exact absurd e.1 (by decide)

/-- Two nodes of the owner tree give the node above them. -/
theorem treeK_up {k i : Nat} (h0 : TreeK U S k (2 * i)) (h1 : TreeK U S k (2 * i + 1)) : TreeK U S (k + 1) i := by
  have hk : ∀ u, u / 2 ^ (k + 1) = u / 2 ^ k / 2 := fun u => by rw [Nat.div_div_eq_div_mul, pow_succ]
  have key : ∀ {b}, b / 2 = i → (∃ h ∈ S, owner U h 0 / 2 ^ k = b ∨ owner U h 0 / 2 ^ k ^^^ 1 = b) → TreeK U S (k + 1) i := by
    rintro b hb ⟨h, hS, e⟩
    refine .inl ⟨h, hS, .inl ?_⟩
    rw [hk]
    rcases e with e | e
    · omega
    · have := (sib_iff _ _).1 e; omega
  rcases h0 with h0 | h0
  · exact key (by omega) h0
  rcases h1 with h1 | h1
  · exact key (by omega) h1
  refine .inr fun u hu e => ?_
  rw [hk] at e
  rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ k) with h | h
  · exact h0 u hu (by omega)
  · exact h1 u hu (by omega)

theorem treeK_of_known {o : Nat} (k : known U S 0 o) : TreeK U S 0 o := .inr fun u _ e => by
  rw [pow_zero, Nat.div_one] at e; rwa [e]

/-- A node of the owner tree needs a signature. -/
theorem TreeK.nonempty {k i : Nat} (hi : i * 2 ^ k < U) (a : TreeK U S k i) : S.Nonempty := by
  rcases a with ⟨h, hS, _⟩ | a
  · exact ⟨h, hS⟩
  · exact knownRev_nonempty _ _ (a _ hi (Nat.mul_div_cancel _ (by positivity)))

/-! ### Every known value is sent or comes from known values -/

/-- Signature `h` sends the value after `st` steps on node `i` of depth `d + 1`. -/
def EdgeSent (U : Nat) (S : Set Selection) (r o d i st : Nat) : Prop :=
  ∃ h ∈ S, owner U h r = o ∧ h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = i ∧ capAt U o r d - h.digitAt U r d = st

theorem edgeK_down_step {r o d i st : Nat} (k : EdgeK U S r o d i (st + 1)) : EdgeSent U S r o d i (st + 1) ∨ EdgeK U S r o d i st := by
  rcases k with ⟨h, hS, ho, e | ⟨e, hs⟩⟩ | k
  · exact .inr (.inl ⟨h, hS, ho, .inl e⟩)
  · rcases Nat.eq_or_lt_of_le hs with hs | hs
    · exact .inl ⟨h, hS, ho, e, hs⟩
    · exact .inr (.inl ⟨h, hS, ho, .inr ⟨e, by omega⟩⟩)
  · exact .inr (.inr k)

theorem edgeK_down_node {r o d i b : Nat} (hd : d + 1 < roundL r) (hb : b / 2 = i) (k : EdgeK U S r o d i 0) :
    EdgeSent U S r o d i 0 ∨ EdgeK U S r o (d + 1) b (capAt U o r (d + 1)) := by
  rcases k with ⟨h, hS, ho, e | ⟨e, hs⟩⟩ | k
  · rw [div_level hd] at e
    refine .inr (.inl ⟨h, hS, ho, ?_⟩)
    by_cases e' : h.leaf r / 2 ^ (roundL r - (d + 1 + 1)) = b
    · exact .inl e'
    · exact .inr ⟨(sib_iff _ _).2 ⟨by omega, e'⟩, Nat.sub_le _ _⟩
  · exact .inl ⟨h, hS, ho, e, by omega⟩
  · exact .inr (.inr ⟨k.1, fun x hx e => k.2 x hx (by rw [div_level hd]; omega)⟩)

theorem edgeK_down_leaf {r o x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) (k : EdgeK U S r o (roundL r - 1) x 0) :
    EdgeSent U S r o (roundL r - 1) x 0 ∨ known U S (r + 1) (child r o x) := by
  have e0 : ∀ y, y / 2 ^ (roundL r - (roundL r - 1 + 1)) = y := fun y => by
    rw [show roundL r - (roundL r - 1 + 1) = 0 by omega, pow_zero, Nat.div_one]
  rcases k with ⟨h, hS, ho, e | ⟨e, hs⟩⟩ | k
  · rw [e0] at e
    exact .inr (opened_known (by omega) ⟨h, hS, by rw [owner_succ U h (by omega), ho, e]⟩)
  · exact .inl ⟨h, hS, ho, e, by omega⟩
  · exact .inr (k.2 x hx (e0 x))

theorem guardK_down {o x st : Nat} (k : GuardK U S o x (st + 1)) :
    (∃ h ∈ S, owner U h 14 = o ∧ h.leaf 14 = x ∧ 17 - h.digit 14 2 = st + 1) ∨ (st + 1 = 17 ∧ EdgeSent U S 14 o 1 x 0) ∨ GuardK U S o x st := by
  obtain ⟨h, hS, ho, ⟨e, hs⟩ | e⟩ := k
  · rcases Nat.eq_or_lt_of_le hs with hs | hs
    · exact .inl ⟨h, hS, ho, e, hs⟩
    · exact .inr (.inr ⟨h, hS, ho, .inl ⟨e, by omega⟩⟩)
  · exact .inr (.inl ⟨e.1, h, hS, ho, (congrArg (· ^^^ 1) (Nat.div_one _)).trans e.2.1, e.2.2⟩)

theorem treeK_down {k i b : Nat} (hb : b / 2 = i) (a : TreeK U S (k + 1) i) :
    (∃ h ∈ S, owner U h 0 / 2 ^ (k + 1) ^^^ 1 = i) ∨ TreeK U S k b := by
  have hk : ∀ u, u / 2 ^ (k + 1) = u / 2 ^ k / 2 := fun u => by rw [Nat.div_div_eq_div_mul, pow_succ]
  rcases a with ⟨h, hS, e | e⟩ | a
  · rw [hk] at e
    refine .inr (.inl ⟨h, hS, ?_⟩)
    by_cases e' : owner U h 0 / 2 ^ k = b
    · exact .inl e'
    · exact .inr ((sib_iff _ _).2 ⟨by omega, e'⟩)
  · exact .inl ⟨h, hS, e⟩
  · exact .inr (.inr fun u hu e => a u hu (by rw [hk]; omega))

/-- A round-0 root: sent as a neighbour, or its owner is `known`. -/
theorem treeK_zero {o : Nat} (ho : o < U) : TreeK U S 0 o ↔ (∃ h ∈ S, owner U h 0 ^^^ 1 = o) ∨ known U S 0 o := by
  constructor
  · rintro (⟨h, hS, e | e⟩ | a)
    · rw [pow_zero, Nat.div_one] at e; exact .inr (opened_known (by omega) ⟨h, hS, e⟩)
    · rw [pow_zero, Nat.div_one] at e; exact .inl ⟨h, hS, e⟩
    · exact .inr (a o ho (by rw [pow_zero, Nat.div_one]))
  · rintro (⟨h, hS, e⟩ | a)
    · exact .inl ⟨h, hS, .inr (by rw [pow_zero, Nat.div_one]; exact e)⟩
    · exact treeK_of_known a

/-! ### Half-known pairs -/

theorem filter_not_opened {o : Nat} (hn : ¬ opened U S 0 o) : {h ∈ S | owner U h 0 ≠ o} = S :=
  Set.ext fun h => ⟨fun a => a.1, fun a => ⟨a, fun e => hn ⟨h, a, e⟩⟩⟩

/-- Without a signature of round-0 owner `o`, chain end `b` on top of it is known only if half `b` is `halfKnown`. -/
theorem halfKnown_iff {o b st : Nat} (hn : ¬ opened U S 0 o) (hb : b < 2) : EdgeK U S 0 o 0 b st ↔ halfKnown U S o b := by
  unfold halfKnown; rw [filter_not_opened hn]
  have hL : (2 : Nat) ^ roundL 0 = 16 := by decide
  have h8 : (2 : Nat) ^ (roundL 0 - (0 + 1)) = 8 := by decide
  constructor
  · rintro (⟨h, hS, ho, _⟩ | k)
    · exact absurd ⟨h, hS, ho⟩ hn
    · exact fun x hx => k.2 _ (by omega) (by rw [h8]; omega)
  · intro k
    refine .inr ⟨by decide, fun x hx e => ?_⟩
    rw [h8] at e
    have := k (x % 8) (Nat.mod_lt _ (by decide))
    rwa [show 8 * b + x % 8 = x by omega] at this

theorem someHalf_of_edgeK {o b st : Nat} (ho : o < U) (hn : ¬ opened U S 0 o) (hb : b < 2) (k : EdgeK U S 0 o 0 b st) : someHalf U S :=
  ⟨o, ho, b, hb, (halfKnown_iff hn hb).1 k⟩

theorem someRoot_of_known {o : Nat} (ho : o < U) (hn : ¬ opened U S 0 o) (k : known U S 0 o) : someRoot U S :=
  ⟨o, ho, fun _ hb => (halfKnown_iff hn hb).1 (edgeK_of_known (by decide) hb k)⟩

/-- One chain end on top of a round-0 owner without the other: `someHalf`. -/
theorem edgeK_top_pair {o b b' : Nat} (ho : o < U) (hb : b < 2) (hb' : b' < 2) (k : EdgeK U S 0 o 0 b (cap 0 0)) :
    EdgeK U S 0 o 0 b' (cap 0 0) ∨ someHalf U S := by
  by_cases hn : opened U S 0 o
  · exact .inl (edgeK_of_known (by decide) hb' (opened_known (by decide) hn))
  · exact .inr (someHalf_of_edgeK ho hn hb k)

/-- One child of a node of the owner tree without the other: `someRoot`. -/
theorem treeK_pair {k i j : Nat} (hi : i * 2 ^ k < U) (hp : i / 2 = j / 2) (a : TreeK U S k i) : TreeK U S k j ∨ someRoot U S := by
  by_cases hS : ∃ h ∈ S, owner U h 0 / 2 ^ k / 2 = i / 2
  · obtain ⟨h, hS, e⟩ := hS
    refine .inl (.inl ⟨h, hS, ?_⟩)
    by_cases e' : owner U h 0 / 2 ^ k = j
    · exact .inl e'
    · exact .inr ((sib_iff _ _).2 ⟨by omega, e'⟩)
  · rcases a with ⟨h, hS', e | e⟩ | a
    · exact absurd ⟨h, hS', by rw [e]⟩ hS
    · exact absurd ⟨h, hS', ((sib_iff _ _).1 e).1⟩ hS
    · have e := Nat.mul_div_cancel i (show 0 < 2 ^ k by positivity)
      exact .inr (someRoot_of_known hi (fun ⟨h, hS', ho⟩ => hS ⟨h, hS', by rw [ho, e]⟩) (a _ hi e))

/-! ### What a target needs is covered -/

/-- All chain values that a signature with choice `t` would send are known. -/
structure NeedsK (U : Nat) (S : Set Selection) (t : Selection) : Prop where
  edge : ∀ r < 15, ∀ d < roundL r, EdgeK U S r (owner U t r) d (t.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1) (capAt U (owner U t r) r d - t.digitAt U r d)
  guard : GuardK U S (owner U t 14) (t.leaf 14) (17 - t.digit 14 2)

private theorem meets_of_edge {r d : Nat} {t h : Selection} (hd : d < roundL r) (ht : t.digitAt U r d ≤ capAt U (owner U t r) r d)
    (e : h.leaf r / 2 ^ (roundL r - (d + 1)) = t.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 ∨
      h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = t.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 ∧ capAt U (owner U t r) r d - h.digitAt U r d ≤ capAt U (owner U t r) r d - t.digitAt U r d) :
    Route.meets U r d t h := by
  unfold Route.meets agr
  rw [div_level hd, div_level hd (h.leaf r)]
  generalize h.leaf r / 2 ^ (roundL r - (d + 1)) = a at e ⊢
  generalize t.leaf r / 2 ^ (roundL r - (d + 1)) = b at e ⊢
  rcases e with e | ⟨e, hs⟩
  · have := (sib_iff _ _).1 e.symm; exact ⟨by omega, .inl (by omega)⟩
  · have e' : a = b := by
      rw [sib_eq, sib_eq] at e; split_ifs at e <;> omega
    exact ⟨by rw [e'], .inr (by omega)⟩

/-- **Key step**: if everything that the signature of `t` would send is known, then `t` is covered. -/
theorem covered_of_needsK {t : Selection} (k : NeedsK U S t) : Route.covered U S t := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · rcases k.edge r (by omega) d hd with ⟨h, hS, ho, e⟩ | e
    · exact .inl ⟨h, hS, ho, meets_of_edge hd (digitAt_le U t (r := r) (by omega) d) e⟩
    · refine .inr fun x hx h1 h2 => e.2 x hx ?_
      unfold agr at h1 h2
      rw [div_level hd, div_level hd x] at h1
      exact ((sib_iff _ _).2 ⟨h1, h2⟩).symm
  · have hL : roundL 14 = 2 := rfl
    by_cases h2 : d < 2
    · rcases k.edge 14 (by decide) d h2 with ⟨h, hS, ho, e⟩ | e
      · exact ⟨h, hS, ho, .inl (meets_of_edge h2 (digitAt_le U t (r := 14) (by decide) d) e)⟩
      · exact absurd e.1 (by decide)
    · obtain rfl : d = 2 := by omega
      have hc : t.digit 14 2 ≤ cap 14 2 := digit_le t (by decide : 14 < 15) 2
      have hc1 : cap 14 2 = 17 := by decide
      obtain ⟨h, hS, ho, ⟨e, hs⟩ | ⟨hs, e, hf⟩⟩ := k.guard
      · exact ⟨h, hS, ho, .inl ⟨by unfold agr; rw [e], .inr (by omega)⟩⟩
      · refine ⟨h, hS, ho, .inr ⟨rfl, by omega, ?_, ?_⟩⟩
        · have := (sib_iff _ _).1 e; unfold agr; change _ / 2 = _ / 2; omega
        · have : h.digit 14 1 ≤ cap 14 1 := digit_le h (by decide : 14 < 15) 1; omega

end View
end ShrincsGolfCandidate.CodeW
