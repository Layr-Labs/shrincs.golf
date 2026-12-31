import ShrincsGolfCandidate.S2795.RedCircuitFts
import ShrincsGolfCandidate.S2795.Cover
import ShrincsGolfCandidate.Match.CodeWBase
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795
def SubK (U : Nat) (S : Set Choice) (r o j i : Nat) : Prop :=
  r < 14 ∧ ∀ x < 2 ^ roundL r, x / 2 ^ (roundL r - j) = i → known U S (r + 1) (child r o x)
def EdgeK (U : Nat) (S : Set Choice) (r o d i st : Nat) : Prop :=
  (∃ h ∈ S, owner U h r = o ∧ (h.leaf r / 2 ^ (roundL r - (d + 1)) = i ∨
    h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = i ∧ cap r d - h.digit r d ≤ st)) ∨ SubK U S r o (d + 1) i
def GuardK (U : Nat) (S : Set Choice) (o x st : Nat) : Prop :=
  ∃ h ∈ S, owner U h 14 = o ∧ (h.leaf 14 = x ∧ 19 - h.digit 14 2 ≤ st ∨ st = 19 ∧ h.leaf 14 ^^^ 1 = x ∧ cap 14 1 - h.digit 14 1 = 0)
def TreeK (U : Nat) (S : Set Choice) (k i : Nat) : Prop :=
  (∃ h ∈ S, owner U h 0 / 2 ^ k = i ∨ owner U h 0 / 2 ^ k ^^^ 1 = i) ∨ ∀ u < U, u / 2 ^ k = i → known U S 0 u
variable {U : Nat} {S T : Set Choice}
theorem roundL_gt (r : Nat) : 1 < roundL r := by unfold roundL; split_ifs <;> decide
theorem sib_eq (i : Nat) : i ^^^ 1 = if i % 2 = 0 then i + 1 else i - 1 := by
  have hm : (i ^^^ 1) % 2 = (i % 2) ^^^ 1 := Nat.xor_mod_two_pow (a := i) (b := 1) (n := 1)
  have hd : (i ^^^ 1) / 2 = i / 2 := by have := Nat.xor_div_two (a := i) (b := 1); simpa using this
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h] at hm; rw [if_pos h]; have : (0 ^^^ 1 : Nat) = 1 := rfl; omega
  · rw [h] at hm; rw [if_neg (by omega)]; have : (1 ^^^ 1 : Nat) = 0 := rfl; omega
theorem sib_iff (i j : Nat) : i ^^^ 1 = j ↔ i / 2 = j / 2 ∧ i ≠ j := by rw [sib_eq]; split_ifs <;> omega
theorem div_level {L j : Nat} (hj : j < L) (a : Nat) : a / 2 ^ (L - j) = a / 2 ^ (L - (j + 1)) / 2 := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ, show L - (j + 1) + 1 = L - j by omega]
theorem leaf_lt (c : Choice) (r : Nat) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; split_ifs with h
  · exact (c.lf ⟨r, h⟩).isLt
  · positivity
theorem owner_succ (U : Nat) (c : Choice) {r : Nat} (hr : r < 15) : owner U c (r + 1) = child r (owner U c r) (c.leaf r) := by
  unfold Choice.leaf; rw [owner, dif_pos hr, dif_pos hr]
theorem known_step {r o : Nat} (hr : r < 14) : known U S r o ↔ opened U S r o ∨ ∀ x < 2 ^ roundL r, known U S (r + 1) (child r o x) := by
  unfold known
  rw [show 14 - r = (13 - r) + 1 by omega, show 14 - (r + 1) = 13 - r by omega]
  conv_lhs => rw [knownRev]
  rw [show 13 - (13 - r) = r by omega]
theorem knownRev_nonempty : ∀ k o, knownRev U S k o → S.Nonempty
  | 0, _, ⟨c, hc, _⟩ => ⟨c, hc⟩
  | _ + 1, _, .inl ⟨c, hc, _⟩ => ⟨c, hc⟩
  | k + 1, _, .inr a => knownRev_nonempty k _ (a 0 (by positivity))
theorem subK_up {r o j i : Nat} (hj : j < roundL r) (h0 : SubK U S r o (j + 1) (2 * i)) (h1 : SubK U S r o (j + 1) (2 * i + 1)) :
    SubK U S r o j i := by
  refine ⟨h0.1, fun x hx e => ?_⟩
  rw [div_level hj] at e
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (roundL r - (j + 1))) with h | h
  · exact h0.2 x hx (by omega)
  · exact h1.2 x hx (by omega)
theorem edgeK_up {r o d i st st' s : Nat} (hd : d + 1 < roundL r) (h0 : EdgeK U S r o (d + 1) (2 * i) st)
    (h1 : EdgeK U S r o (d + 1) (2 * i + 1) st') : EdgeK U S r o d i s := by
  have key : ∀ {b st}, b / 2 = i → (∃ h ∈ S, owner U h r = o ∧ (h.leaf r / 2 ^ (roundL r - (d + 1 + 1)) = b ∨
      h.leaf r / 2 ^ (roundL r - (d + 1 + 1)) ^^^ 1 = b ∧ cap r (d + 1) - h.digit r (d + 1) ≤ st)) → EdgeK U S r o d i s := by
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
theorem edgeK_top {r o st st' : Nat} (hr : r < 15) (h0 : EdgeK U S r o 0 0 st) (h1 : EdgeK U S r o 0 1 st') : known U S r o := by
  rcases h0 with ⟨h, hS, ho, _⟩ | h0
  · exact opened_known (by omega) ⟨h, hS, ho⟩
  rcases h1 with ⟨h, hS, ho, _⟩ | h1
  · exact opened_known (by omega) ⟨h, hS, ho⟩
  refine (known_step h0.1).2 (.inr fun x hx => ?_)
  refine (subK_up (i := 0) (by have := roundL_gt r; omega) h0 h1).2 x hx ?_
  rw [Nat.sub_zero]; exact Nat.div_eq_of_lt hx
theorem edgeK_of_known {r o b : Nat} (hr : r < 15) (hb : b < 2) (k : known U S r o) : EdgeK U S r o 0 b (cap r 0) := by
  have hop : opened U S r o → EdgeK U S r o 0 b (cap r 0) := by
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
theorem edgeK_leaf {r o x st : Nat} (hr : r < 14) (k : known U S (r + 1) (child r o x)) : EdgeK U S r o (roundL r - 1) x st := by
  refine .inr ⟨hr, fun y _ e => ?_⟩
  rw [show roundL r - (roundL r - 1 + 1) = 0 by omega, pow_zero, Nat.div_one] at e
  rwa [e]
theorem GuardK.next {o x st : Nat} (hs : st < 19) (k : GuardK U S o x st) : GuardK U S o x (st + 1) := by
  obtain ⟨h, hS, ho, e | e⟩ := k
  · exact ⟨h, hS, ho, .inl ⟨e.1, by omega⟩⟩
  · omega
theorem guardK_end {o x : Nat} : GuardK U S o x 19 ↔ EdgeK U S 14 o 1 x 0 := by
  have e0 : ∀ y, y / 2 ^ (roundL 14 - (1 + 1)) = y := fun y => Nat.div_one y
  constructor
  · rintro ⟨h, hS, ho, e | e⟩
    · exact .inl ⟨h, hS, ho, .inl ((e0 _).trans e.1)⟩
    · exact .inl ⟨h, hS, ho, .inr ⟨by rw [e0]; exact e.2.1, by omega⟩⟩
  · rintro (⟨h, hS, ho, e⟩ | e)
    · rw [e0] at e
      exact ⟨h, hS, ho, e.imp (fun e => ⟨e, Nat.sub_le _ _⟩) fun e => ⟨rfl, e.1, by omega⟩⟩
    · exact absurd e.1 (by decide)
def EdgeSent (U : Nat) (S : Set Choice) (r o d i st : Nat) : Prop :=
  ∃ h ∈ S, owner U h r = o ∧ h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = i ∧ cap r d - h.digit r d = st
theorem edgeK_down_step {r o d i st : Nat} (k : EdgeK U S r o d i (st + 1)) : EdgeSent U S r o d i (st + 1) ∨ EdgeK U S r o d i st := by
  rcases k with ⟨h, hS, ho, e | ⟨e, hs⟩⟩ | k
  · exact .inr (.inl ⟨h, hS, ho, .inl e⟩)
  · rcases Nat.eq_or_lt_of_le hs with hs | hs
    · exact .inl ⟨h, hS, ho, e, hs⟩
    · exact .inr (.inl ⟨h, hS, ho, .inr ⟨e, by omega⟩⟩)
  · exact .inr (.inr k)
theorem edgeK_down_node {r o d i b : Nat} (hd : d + 1 < roundL r) (hb : b / 2 = i) (k : EdgeK U S r o d i 0) :
    EdgeSent U S r o d i 0 ∨ EdgeK U S r o (d + 1) b (cap r (d + 1)) := by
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
    (∃ h ∈ S, owner U h 14 = o ∧ h.leaf 14 = x ∧ 19 - h.digit 14 2 = st + 1) ∨ (st + 1 = 19 ∧ EdgeSent U S 14 o 1 x 0) ∨ GuardK U S o x st := by
  obtain ⟨h, hS, ho, ⟨e, hs⟩ | e⟩ := k
  · rcases Nat.eq_or_lt_of_le hs with hs | hs
    · exact .inl ⟨h, hS, ho, e, hs⟩
    · exact .inr (.inr ⟨h, hS, ho, .inl ⟨e, by omega⟩⟩)
  · exact .inr (.inl ⟨e.1, h, hS, ho, (congrArg (· ^^^ 1) (Nat.div_one _)).trans e.2.1, e.2.2⟩)
theorem filter_not_opened {o : Nat} (hn : ¬ opened U S 0 o) : {h ∈ S | owner U h 0 ≠ o} = S :=
  Set.ext fun h => ⟨fun a => a.1, fun a => ⟨a, fun e => hn ⟨h, a, e⟩⟩⟩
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
theorem edgeK_top_pair {o b b' : Nat} (ho : o < U) (hb : b < 2) (hb' : b' < 2) (k : EdgeK U S 0 o 0 b (cap 0 0)) :
    EdgeK U S 0 o 0 b' (cap 0 0) ∨ someHalf U S := by
  by_cases hn : opened U S 0 o
  · exact .inl (edgeK_of_known (by decide) hb' (opened_known (by decide) hn))
  · exact .inr (someHalf_of_edgeK ho hn hb k)
structure NeedsK (U : Nat) (S : Set Choice) (t : Choice) : Prop where
  edge : ∀ r < 15, ∀ d < roundL r, EdgeK U S r (owner U t r) d (t.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1) (cap r d - t.digit r d)
  guard : GuardK U S (owner U t 14) (t.leaf 14) (19 - t.digit 14 2)
end ShrincsGolfCandidate.S2795.Red
namespace ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.S2795.Red (sib_eq sib_iff div_level)
def SubK (U : Nat) (S : Set Choice) (r o j i : Nat) : Prop :=
  r < 14 ∧ ∀ x < 2 ^ roundL r, x / 2 ^ (roundL r - j) = i → known U S (r + 1) (child r o x)
def EdgeK (U : Nat) (S : Set Choice) (r o d i st : Nat) : Prop :=
  (∃ h ∈ S, owner U h r = o ∧ (h.leaf r / 2 ^ (roundL r - (d + 1)) = i ∨
    h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = i ∧ capAt U o r d - h.digitAt U r d ≤ st)) ∨ SubK U S r o (d + 1) i
def GuardK (U : Nat) (S : Set Choice) (o x st : Nat) : Prop :=
  ∃ h ∈ S, owner U h 14 = o ∧ (h.leaf 14 = x ∧ 17 - h.digit 14 2 ≤ st ∨ st = 17 ∧ h.leaf 14 ^^^ 1 = x ∧ cap 14 1 - h.digit 14 1 = 0)
def TreeK (U : Nat) (S : Set Choice) (k i : Nat) : Prop :=
  (∃ h ∈ S, owner U h 0 / 2 ^ k = i ∨ owner U h 0 / 2 ^ k ^^^ 1 = i) ∨ ∀ u < U, u / 2 ^ k = i → known U S 0 u
variable {U : Nat} {S T : Set Choice}
theorem leaf_lt (c : Choice) (r : Nat) : c.leaf r < 2 ^ roundL r := by
  unfold Choice.leaf; split_ifs with h
  · exact (c.lf ⟨r, h⟩).isLt
  · positivity
theorem owner_succ (U : Nat) (c : Choice) {r : Nat} (hr : r < 15) : owner U c (r + 1) = child r (owner U c r) (c.leaf r) := by
  unfold Choice.leaf; rw [owner, dif_pos hr, dif_pos hr]
theorem GuardK.next {o x st : Nat} (hs : st < 17) (k : GuardK U S o x st) : GuardK U S o x (st + 1) := by
  obtain ⟨h, hS, ho, e | e⟩ := k
  · exact ⟨h, hS, ho, .inl ⟨e.1, by omega⟩⟩
  · omega
def EdgeSent (U : Nat) (S : Set Choice) (r o d i st : Nat) : Prop :=
  ∃ h ∈ S, owner U h r = o ∧ h.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1 = i ∧ capAt U o r d - h.digitAt U r d = st
structure NeedsK (U : Nat) (S : Set Choice) (t : Choice) : Prop where
  edge : ∀ r < 15, ∀ d < roundL r, EdgeK U S r (owner U t r) d (t.leaf r / 2 ^ (roundL r - (d + 1)) ^^^ 1) (capAt U (owner U t r) r d - t.digitAt U r d)
  guard : GuardK U S (owner U t 14) (t.leaf 14) (17 - t.digit 14 2)
end ShrincsGolfCandidate.S2769
