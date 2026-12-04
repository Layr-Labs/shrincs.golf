/-
EXT stream (extraction / classification). One exact-sum one-time layer (`big/SPEC.md` 5.3, 9.1, 10 step 3;
`big/SECURITY.md` section 4 step 2).

A one-time key has `l` chains, chain `c` with positions `0 .. w c - 1`. A codeword is a digit vector `x` with
`x c < w c`; its signature carries position `w c - 1 - x c` of chain `c`, and the verifier takes `x c` steps
on chain `c`, then compresses the `l` chain ends.

Combinatorial part (namespace `OtsClosure`, the analogue of `ChildClosure` with chains only):
* `closure_iff_exposed`, `carried_subset_closure_iff`: the forward closure of the slots carried by a set `A`
  of signed digit vectors, and "the slots of the target are in the closure iff on every chain some signed
  vector has a digit at least as large";
* `equal_sum_antichain` (verbatim `Skeleton/Coverage.lean`), `derivableFrom_singleton_iff`: with ONE earlier
  signature of the same digit sum only that codeword is derivable;
* `not_derivableFrom_gives_step`, `other_codeword_gives_step`, `unsigned_key_gives_step`: a signature for a
  different codeword under the same key, or any signature under a key that never signed (`V > 0`), carries a
  slot outside the closure on which the verifier steps: event (B2) of the OSTEP class;
* `exposed_end_iff`: the `l` chain ends (the OPK input) are all in the closure once the key signed, all
  outside before (all-or-nothing).

Hash-level part (namespace `OtsHash`): abstract step functions and public-key compression, the verifier's
recomputation and its calls; `walk_honest` (accepting recomputation: a second-preimage call, or every
transmitted value is honest) and `extraction` (plus: not derivable gives a guess at a chain-step call).
The OPK call only ever yields a second preimage.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Insert
import ShrincsGolfCandidate.BigRung.Sec.Extract.Walk

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

/-- **Two different digit vectors with the same sum: the first exceeds the second on some chain**
(`Skeleton/Coverage.lean`, verbatim). Exact-sum codewords form an antichain. -/
theorem equal_sum_antichain {l : ℕ} (x y : Fin l → ℕ) (h : ∑ c, x c = ∑ c, y c) (hne : x ≠ y) :
    ∃ c, y c < x c := by
  by_contra hno
  have hle : ∀ c, x c ≤ y c := fun c => not_lt.mp fun hc => hno ⟨c, hc⟩
  apply hne
  funext c
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp h c (Finset.mem_univ c)

namespace OtsClosure

variable {l : ℕ} (w : Fin l → ℕ)

/-- A slot of a one-time key: position `pos` of chain `chain`. Position `w c - 1` is the chain end. -/
structure Slot where
  /-- the chain -/
  chain : Fin l
  /-- the position in the chain -/
  pos : Fin (w chain)

variable {w}

/-- The slots that the one-time signature of the digits `x` carries: position `w c - 1 - x c` of chain
`c` (`x c` is the number of steps the verifier takes on chain `c`). -/
def carried (x : Fin l → ℕ) : Set (Slot w) := {y | (y.pos : ℕ) + x y.chain = w y.chain - 1}

/-- Forward closure: a chain step (OSTEP). Nothing leads into a chain from above or from another chain. -/
inductive Closure (S : Set (Slot w)) : Slot w → Prop
  | base {y : Slot w} : y ∈ S → Closure S y
  | step {c : Fin l} {p q : Fin (w c)} : Closure S ⟨c, p⟩ → (p : ℕ) + 1 = (q : ℕ) → Closure S ⟨c, q⟩

/-- The verifier makes a chain-step call on this slot value: the slot is not a chain end. -/
def Stepped (y : Slot w) : Prop := (y.pos : ℕ) + 1 < w y.chain

/-- The slots revealed by the signatures of a set `A` of digit vectors under this key. -/
def revealed (A : Set (Fin l → ℕ)) : Set (Slot w) := {y | ∃ x ∈ A, y ∈ carried x}

variable (w) in
/-- Position `p` of chain `c` is at or above a node carried by some signature of `A`. -/
def Exposed (A : Set (Fin l → ℕ)) (c : Fin l) (p : ℕ) : Prop := ∃ x ∈ A, w c - 1 ≤ p + x c

/-- The digits `target` are derivable (forward hashing only) from the signed digit vectors `A`: on every
chain some signed vector has a digit at least as large. -/
def DerivableFrom (A : Set (Fin l → ℕ)) (target : Fin l → ℕ) : Prop := ∀ c, ∃ x ∈ A, target c ≤ x c

theorem Closure.mono {S T : Set (Slot w)} (hST : S ⊆ T) {y : Slot w} (h : Closure S y) : Closure T y := by
  induction h with
  | base hy => exact .base (hST hy)
  | step _ hpq ih => exact .step ih hpq

theorem Closure.chain_mono {S : Set (Slot w)} {c : Fin l} {p q : Fin (w c)}
    (h : Closure S ⟨c, p⟩) (hpq : (p : ℕ) ≤ (q : ℕ)) : Closure S ⟨c, q⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
  induction d generalizing q with
  | zero =>
    have hq : p = q := Fin.ext (by omega)
    exact hq ▸ h
  | succ d ih =>
    have hq' : (q : ℕ) - 1 < w c := by have := q.isLt; omega
    have hprev : Closure S ⟨c, ⟨(q : ℕ) - 1, hq'⟩⟩ :=
      ih (q := ⟨(q : ℕ) - 1, hq'⟩) (by show (p : ℕ) ≤ (q : ℕ) - 1; omega)
        (by show (q : ℕ) - 1 = (p : ℕ) + d; omega)
    exact .step hprev (by show (q : ℕ) - 1 + 1 = (q : ℕ); omega)

theorem Closure.exposed {A : Set (Fin l → ℕ)} {y : Slot w} (h : Closure (revealed A) y) :
    Exposed w A y.chain y.pos := by
  induction h with
  | @base y hy =>
    obtain ⟨x, hx, hyx⟩ := hy
    have hyx' : (y.pos : ℕ) + x y.chain = w y.chain - 1 := hyx
    exact ⟨x, hx, by omega⟩
  | @step c p q _ hpq ih =>
    obtain ⟨x, hx, hle⟩ := ih
    have hle' : w c - 1 ≤ (p : ℕ) + x c := hle
    exact ⟨x, hx, by show w c - 1 ≤ (q : ℕ) + x c; omega⟩

theorem Exposed.closure {A : Set (Fin l → ℕ)} (hA : ∀ x ∈ A, ∀ c, x c < w c) {y : Slot w}
    (h : Exposed w A y.chain y.pos) : Closure (revealed A) y := by
  obtain ⟨c, p⟩ := y
  obtain ⟨x, hx, hle⟩ := h
  have hle' : w c - 1 ≤ (p : ℕ) + x c := hle
  have hxc := hA x hx c
  have hp0 : w c - 1 - x c < w c := by omega
  refine Closure.chain_mono (p := ⟨w c - 1 - x c, hp0⟩) (.base ⟨x, hx, ?_⟩) ?_
  · show w c - 1 - x c + x c = w c - 1
    omega
  · show w c - 1 - x c ≤ (p : ℕ)
    omega

/-- **The forward closure in closed form**: a slot is in the closure of what the signatures of `A` reveal
iff some signature has a node at or below it on the same chain. -/
theorem closure_iff_exposed {A : Set (Fin l → ℕ)} (hA : ∀ x ∈ A, ∀ c, x c < w c) (y : Slot w) :
    Closure (revealed A) y ↔ Exposed w A y.chain y.pos :=
  ⟨Closure.exposed, Exposed.closure hA⟩

/-- **Forward closure = derivability** for one one-time key: every slot of the target signature lies in
the forward closure of the slots the signatures of `A` carry iff on every chain some signed vector has a
digit at least as large as the target's. -/
theorem carried_subset_closure_iff {A : Set (Fin l → ℕ)} (hA : ∀ x ∈ A, ∀ c, x c < w c)
    (target : Fin l → ℕ) (ht : ∀ c, target c < w c) :
    (∀ y : Slot w, y ∈ carried target → Closure (revealed A) y) ↔ DerivableFrom A target := by
  constructor
  · intro hall c
    have htc := ht c
    have hp0 : w c - 1 - target c < w c := by omega
    have hmem : (⟨c, ⟨w c - 1 - target c, hp0⟩⟩ : Slot w) ∈ carried target := by
      show w c - 1 - target c + target c = w c - 1
      omega
    obtain ⟨x, hx, hle⟩ := (hall _ hmem).exposed
    have hle' : w c - 1 ≤ w c - 1 - target c + x c := hle
    exact ⟨x, hx, by omega⟩
  · intro hder y hy
    have hy' : (y.pos : ℕ) + target y.chain = w y.chain - 1 := hy
    obtain ⟨x, hx, hle⟩ := hder y.chain
    exact Exposed.closure hA ⟨x, hx, by omega⟩

/-- The same for a history given as a list of signed digit vectors (the form of
`ChildClosure.closure_eq_derivable`). -/
theorem closure_eq_derivable {n : ℕ} (h : Fin n → Fin l → ℕ) (hh : ∀ t c, h t c < w c)
    (target : Fin l → ℕ) (ht : ∀ c, target c < w c) :
    (∀ y : Slot w, y ∈ carried target → Closure (⋃ t, carried (h t)) y) ↔
      ∀ c, ∃ t, target c ≤ h t c := by
  have hset : (⋃ t, carried (h t) : Set (Slot w)) = revealed (Set.range h) := by
    ext y
    simp only [Set.mem_iUnion, revealed, Set.mem_ofPred_eq, Set.exists_range_iff]
  have hA : ∀ x ∈ Set.range h, ∀ c, x c < w c := by
    rintro x ⟨t, rfl⟩ c
    exact hh t c
  rw [hset, carried_subset_closure_iff hA target ht]
  simp only [DerivableFrom, Set.exists_range_iff]

/-- With ONE earlier signature of the same digit sum, only that signature's digits are derivable. -/
theorem derivableFrom_singleton_iff (y target : Fin l → ℕ) (hsum : ∑ c, target c = ∑ c, y c) :
    DerivableFrom {y} target ↔ target = y := by
  constructor
  · intro hder
    by_contra hne
    obtain ⟨c, hc⟩ := equal_sum_antichain target y hsum hne
    obtain ⟨x, hx, hle⟩ := hder c
    rw [Set.mem_singleton_iff] at hx
    subst hx
    omega
  · rintro rfl c
    exact ⟨target, rfl, le_rfl⟩

/-- A target that is not derivable has a positive digit on a chain whose carried position is not exposed,
as soon as the key signed before or the target has a positive digit sum (`V > 0`). Natural-number form,
used at the hash level. -/
theorem not_derivableFrom_gives_hidden_digit {A : Set (Fin l → ℕ)} (target : Fin l → ℕ)
    (ht : ∀ c, target c < w c) (hpos : (∃ x, x ∈ A) ∨ 0 < ∑ c, target c)
    (hnot : ¬ DerivableFrom A target) :
    ∃ c, 0 < target c ∧ ¬ Exposed w A c (w c - 1 - target c) := by
  rw [DerivableFrom, not_forall] at hnot
  obtain ⟨c, hc⟩ := hnot
  have hlt : ∀ x ∈ A, x c < target c := by
    intro x hx
    by_contra hle
    exact hc ⟨x, hx, not_lt.mp hle⟩
  by_cases hA : ∃ x, x ∈ A
  · obtain ⟨x₀, hx₀⟩ := hA
    have h0 := hlt x₀ hx₀
    have htc := ht c
    refine ⟨c, by omega, ?_⟩
    rintro ⟨x, hx, hle⟩
    have := hlt x hx
    omega
  · have hsum : 0 < ∑ c, target c := hpos.resolve_left hA
    obtain ⟨c', hc'⟩ : ∃ c', 0 < target c' := by
      by_contra hno
      have hzero : ∑ c, target c = 0 :=
        Finset.sum_eq_zero fun c _ => Nat.eq_zero_of_not_pos fun hp => hno ⟨c, hp⟩
      omega
    exact ⟨c', hc', fun ⟨x, hx, _⟩ => hA ⟨x, hx⟩⟩

/-- **What the extraction uses.** A target that is not derivable carries a slot outside the forward
closure on which the verifier steps, as soon as the key signed before or the target has a positive digit
sum (`V > 0`). -/
theorem not_derivableFrom_gives_step {A : Set (Fin l → ℕ)} (target : Fin l → ℕ)
    (ht : ∀ c, target c < w c) (hpos : (∃ x, x ∈ A) ∨ 0 < ∑ c, target c)
    (hnot : ¬ DerivableFrom A target) :
    ∃ y : Slot w, y ∈ carried target ∧ Stepped y ∧ ¬ Closure (revealed A) y := by
  obtain ⟨c, hc, hexp⟩ := not_derivableFrom_gives_hidden_digit target ht hpos hnot
  have htc := ht c
  have hp0 : w c - 1 - target c < w c := by omega
  refine ⟨⟨c, ⟨w c - 1 - target c, hp0⟩⟩, ?_, ?_, fun hcl => hexp hcl.exposed⟩
  · show w c - 1 - target c + target c = w c - 1
    omega
  · show w c - 1 - target c + 1 < w c
    omega

/-- **A signature for a different codeword under the same one-time key needs a step backward on some
chain**: with the signed digits `y` and a target of the same digit sum, `target ≠ y` puts a transmitted
value strictly below the revealed node of some chain. -/
theorem other_codeword_gives_step (y target : Fin l → ℕ) (ht : ∀ c, target c < w c)
    (hsum : ∑ c, target c = ∑ c, y c) (hne : target ≠ y) :
    ∃ s : Slot w, s ∈ carried target ∧ Stepped s ∧ ¬ Closure (revealed {y}) s :=
  not_derivableFrom_gives_step target ht (Or.inl ⟨y, rfl⟩)
    fun hder => hne ((derivableFrom_singleton_iff y target hsum).1 hder)

/-- A key that never signed: every signature under it with a positive digit sum carries a hidden slot on
which the verifier steps. -/
theorem unsigned_key_gives_step (target : Fin l → ℕ) (ht : ∀ c, target c < w c)
    (hpos : 0 < ∑ c, target c) :
    ∃ s : Slot w, s ∈ carried target ∧ Stepped s ∧ ¬ Closure (revealed (∅ : Set (Fin l → ℕ))) s :=
  not_derivableFrom_gives_step target ht (Or.inr hpos) fun hder => by
    obtain ⟨c, hc⟩ : ∃ c, 0 < target c := by
      by_contra hno
      have hzero : ∑ c, target c = 0 :=
        Finset.sum_eq_zero fun c _ => Nat.eq_zero_of_not_pos fun hp => hno ⟨c, hp⟩
      omega
    obtain ⟨x, hx, -⟩ := hder c
    exact hx

/-- **OPK inputs are all-or-nothing**: a chain end is in the closure iff the key signed at least once, so
the `l` chain ends are all known or all hidden. -/
theorem exposed_end_iff (A : Set (Fin l → ℕ)) (c : Fin l) {p : ℕ} (hp : w c - 1 ≤ p) :
    Exposed w A c p ↔ ∃ x, x ∈ A := by
  constructor
  · rintro ⟨x, hx, -⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx, by omega⟩

/-- The pair form for the rate of the OPK site (`big/PROOF-PLAN.md` 4.7, `tuple_hidden_pair`): if one
chain end is hidden and `l ≥ 2`, two different chain ends are hidden. -/
theorem ends_hidden_pair (hl : 2 ≤ l) (A : Set (Fin l → ℕ))
    (hone : ∃ c, ¬ Exposed w A c (w c - 1)) :
    ∃ c c', c ≠ c' ∧ ¬ Exposed w A c (w c - 1) ∧ ¬ Exposed w A c' (w c' - 1) := by
  obtain ⟨c₀, hc₀⟩ := hone
  have hA : ¬ ∃ x, x ∈ A := fun h => hc₀ ((exposed_end_iff A c₀ le_rfl).2 h)
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
    fun h => hA ((exposed_end_iff A _ le_rfl).1 h), fun h => hA ((exposed_end_iff A _ le_rfl).1 h)⟩

end OtsClosure

/-! ### Hash level -/

/-- The hash functions of one one-time key: the step of chain `c` from position `p` (OSTEP), and the
compression of the `l` chain ends (OPK). -/
structure OtsHash (l : ℕ) (V N : Type*) where
  /-- OSTEP of chain `c` from position `p` -/
  step : Fin l → ℕ → V → V
  /-- OPK: the one-time public key from the `l` chain ends -/
  pk : (Fin l → V) → N

/-- A call of the verifier in one one-time layer (besides the layer digest and the path). -/
inductive OtsCall (l : ℕ) (V : Type*) where
  /-- OSTEP on chain `c`, input position `p`, input value `v` -/
  | step (c : Fin l) (p : ℕ) (v : V)
  /-- OPK on the `l` recomputed chain ends -/
  | pk (ends : Fin l → V)

namespace OtsHash

variable {l : ℕ} {V N : Type*} (F : OtsHash l V N) (w : Fin l → ℕ) (seed : Fin l → V)

/-- The honest value at position `p` of chain `c` (`seed c` is the chain start). -/
def val (c : Fin l) (p : ℕ) : V := chainVal (F.step c) (seed c) p

/-- The honest chain ends. -/
def ends : Fin l → V := fun c => F.val seed c (w c - 1)

/-- The honest one-time public key. -/
def honestPk : N := F.pk (F.ends w seed)

/-- The chain ends the verifier recomputes from the transmitted values `sv` for the digits `x`: `x c`
steps from position `w c - 1 - x c`. -/
def recEnds (x : Fin l → ℕ) (sv : Fin l → V) : Fin l → V :=
  fun c => walk (F.step c) (w c - 1 - x c) (x c) (sv c)

/-- The one-time public key the verifier recomputes. -/
def recPk (x : Fin l → ℕ) (sv : Fin l → V) : N := F.pk (F.recEnds w x sv)

/-- The step calls of chain `c`. -/
def chainCalls (x : Fin l → ℕ) (sv : Fin l → V) (c : Fin l) : List (OtsCall l V) :=
  (walkCalls (F.step c) (w c - 1 - x c) (x c) (sv c)).map fun s => .step c s.pos s.val

/-- The calls of the recomputation in the verifier's order (`big/SPEC.md` section 10 step 3): the chains
in order, then the compression. -/
def calls (x : Fin l → ℕ) (sv : Fin l → V) : List (OtsCall l V) :=
  (List.finRange l).flatMap (F.chainCalls w x sv) ++ [.pk (F.recEnds w x sv)]

variable {F w}

theorem mem_calls {x : Fin l → ℕ} {sv : Fin l → V} {call : OtsCall l V} :
    call ∈ F.calls w x sv ↔
      (∃ c, ∃ s ∈ walkCalls (F.step c) (w c - 1 - x c) (x c) (sv c), call = .step c s.pos s.val) ∨
        call = .pk (F.recEnds w x sv) := by
  simp only [calls, chainCalls, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_singleton]
  constructor
  · rintro (⟨c, s, hs, rfl⟩ | h)
    · exact Or.inl ⟨c, s, hs, rfl⟩
    · exact Or.inr h
  · rintro (⟨c, s, hs, rfl⟩ | h)
    · exact Or.inl ⟨c, s, hs, rfl⟩
    · exact Or.inr h

variable (F w)

/-- The call is on its honest input. -/
def Honest : OtsCall l V → Prop
  | .step c p v => v = F.val seed c p
  | .pk e => e = F.ends w seed

/-- **Second preimage** (event (B1)): the input is not the honest input at this address and the output is
the honest output at this address. -/
def SecondPreimage : OtsCall l V → Prop
  | .step c p v => v ≠ F.val seed c p ∧ F.step c p v = F.val seed c (p + 1)
  | .pk e => e ≠ F.ends w seed ∧ F.pk e = F.honestPk w seed

/-- **Guess** (event (B2)): a chain-step call on the honest value of a slot outside the forward closure
of the signed digit vectors `A`. The compression call has no such event. -/
def Guess (A : Set (Fin l → ℕ)) : OtsCall l V → Prop
  | .step c p v => v = F.val seed c p ∧ ¬ OtsClosure.Exposed w A c p
  | .pk _ => False

/-- A hit on the honest input of the compression while ALL its components are hidden (the key never
signed). The classification never needs this event (`big/SECURITY.md` section 3): it is recorded because
the blind game has to charge it, at `2^(-129 l)`. -/
def TupleGuess (A : Set (Fin l → ℕ)) : OtsCall l V → Prop
  | .step _ _ _ => False
  | .pk e => e = F.ends w seed ∧ ∀ c, ¬ OtsClosure.Exposed w A c (w c - 1)

/-- **`walk_honest` for one one-time key.** If the recomputed public key is the honest one, then some
call of the recomputation is a second preimage, or every transmitted value is the honest value at the
position its digit names and every call is on its honest input. -/
theorem walk_honest (x : Fin l → ℕ) (sv : Fin l → V) (hx : ∀ c, x c < w c)
    (hacc : F.recPk w x sv = F.honestPk w seed) :
    (∃ call ∈ F.calls w x sv, F.SecondPreimage w seed call) ∨
      ((∀ c, sv c = F.val seed c (w c - 1 - x c)) ∧ ∀ call ∈ F.calls w x sv, F.Honest w seed call) := by
  classical
  by_cases hends : F.recEnds w x sv = F.ends w seed
  · by_cases hsp : ∃ c, ∃ s ∈ walkCalls (F.step c) (w c - 1 - x c) (x c) (sv c),
        s.SecondPreimage (F.step c) (seed c)
    · obtain ⟨c, s, hs, hsp⟩ := hsp
      exact Or.inl ⟨.step c s.pos s.val, mem_calls.2 (Or.inl ⟨c, s, hs, rfl⟩), hsp⟩
    · have hall : ∀ c, sv c = F.val seed c (w c - 1 - x c) ∧
          ∀ s ∈ walkCalls (F.step c) (w c - 1 - x c) (x c) (sv c), s.Honest (F.step c) (seed c) := by
        intro c
        have hxc := hx c
        have hc : walk (F.step c) (w c - 1 - x c) (x c) (sv c) =
            chainVal (F.step c) (seed c) (w c - 1 - x c + x c) := by
          have e : w c - 1 - x c + x c = w c - 1 := by omega
          rw [e]
          exact congrFun hends c
        rcases walkCalls_cases _ _ _ _ _ hc with h | ⟨s, hs, hsp'⟩
        · exact h
        · exact absurd ⟨c, s, hs, hsp'⟩ hsp
      refine Or.inr ⟨fun c => (hall c).1, fun call hcall => ?_⟩
      rcases mem_calls.1 hcall with ⟨c, s, hs, rfl⟩ | rfl
      · exact (hall c).2 s hs
      · exact hends
  · exact Or.inl ⟨.pk (F.recEnds w x sv), mem_calls.2 (Or.inr rfl), hends, hacc⟩

/-- **Extraction for one one-time key.** If the recomputed public key is the honest one and the digits
are not derivable from the signed digit vectors `A` (the key signed before, or `V > 0`), then some call of
the recomputation is a second preimage, or some chain-step call is on a hidden honest value. -/
theorem extraction {A : Set (Fin l → ℕ)} (x : Fin l → ℕ) (sv : Fin l → V) (hx : ∀ c, x c < w c)
    (hacc : F.recPk w x sv = F.honestPk w seed) (hpos : (∃ y, y ∈ A) ∨ 0 < ∑ c, x c)
    (hnot : ¬ OtsClosure.DerivableFrom A x) :
    (∃ call ∈ F.calls w x sv, F.SecondPreimage w seed call) ∨
      ∃ call ∈ F.calls w x sv, F.Guess w seed A call := by
  rcases F.walk_honest w seed x sv hx hacc with hsp | ⟨hsv, -⟩
  · exact Or.inl hsp
  · obtain ⟨c, hc, hexp⟩ := OtsClosure.not_derivableFrom_gives_hidden_digit (w := w) x hx hpos hnot
    exact Or.inr ⟨.step c (w c - 1 - x c) (sv c),
      mem_calls.2 (Or.inl ⟨c, ⟨w c - 1 - x c, sv c⟩, head_mem_walkCalls _ _ _ _ hc, rfl⟩),
      hsv c, hexp⟩

end OtsHash

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.equal_sum_antichain
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.OtsClosure.carried_subset_closure_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.OtsClosure.other_codeword_gives_step
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.OtsHash.walk_honest
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.OtsHash.extraction
