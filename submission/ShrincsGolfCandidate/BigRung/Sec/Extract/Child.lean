/-
EXT stream (extraction / classification). Gap (iii) of `big/PROOF-PLAN.md` 5.3, hash-level half for one
HG-WOTS child (`big/SPEC.md` 4.2, 9.1, 10 step 2; `big/SECURITY.md` section 4 step 3).

Abstract hash functions of one child (`ChildHash`): the chain steps (FSTEP), the group compressions
(FGRP), the group-chain steps (FGSTEP) and the public-key compression (FPK). The honest value of every
slot is obtained by iterating them from the chain starts (`cval`, `gval`, `slotVal`); the verifier's
recomputation of the child public key from the values of a child signature is `recPk`, and `calls` lists
its calls in the verifier's order.

Events of one call, exactly as the rate table of `big/SECURITY.md` section 3 names them:
* `SecondPreimage` (B1), any of the four classes: the input is not the honest input at this address and
  the output is the honest output at this address;
* `Guess` (B2), chain-step classes FSTEP / FGSTEP only: the value is the honest value of its position and
  that slot is outside the forward closure of the signed codewords;
* `TupleGuess`, FGRP / FPK: the input is the honest tuple and ALL its components are outside the forward
  closure (the group was never revealed; the child never signed).

Results:
* `walk_honest`: an accepting recomputation has a second-preimage call, or every transmitted value is the
  honest value of the slot its codeword names and every call is on its honest input;
* `extraction` (what `big/SECURITY.md` section 4 step 3 uses; needs `j < k`, `d_g > 0`): if moreover the
  codeword is not derivable from the signed codewords, a second-preimage call or a chain-step `Guess`;
* `hidden_slot_event` (the exact case split, no assumption on `j`, `d_g`): without a second preimage,
  every transmitted value whose slot is hidden is consumed by a chain-step call that is a `Guess` when the
  slot is not a chain end, and when it is a chain end by a compression call on the honest tuple ALL of
  whose inputs are hidden (`TupleGuess`). A compression is never called on an honest tuple that mixes
  known and hidden inputs: its only other event is the second preimage;
* `slotVal_determined`: every value in the forward closure is a function of the revealed values and the
  public functions (the closure is "what forward hashing computes").
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.Closure
import ShrincsGolfCandidate.BigRung.Sec.Extract.Walk

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

open ChildClosure (Slot ExposedChain ExposedGroup)

/-- The hash functions of one HG-WOTS child with all address fields fixed except group, chain and
position. Slot values have type `V` (129 bits in the scheme), the public key type `N` (128 bits). -/
structure ChildHash (P : Cover.Params) (V N : Type*) where
  /-- FSTEP: the step of chain `i` of group `g` from position `p` -/
  step : Fin P.k → Fin P.s → ℕ → V → V
  /-- FGRP: the start of the group chain of `g` from the `s` chain ends -/
  grp : Fin P.k → (Fin P.s → V) → V
  /-- FGSTEP: the step of the group chain of `g` from position `p` -/
  gstep : Fin P.k → ℕ → V → V
  /-- FPK: the child public key from the `k` group-chain ends -/
  pk : (Fin P.k → V) → N

/-- The values of a child signature as the verifier reads them for a codeword: `cv g i` for chain `i` of
a group `g` that the codeword reveals, `gv g` for a group that it hides. Entries that the codeword does
not use are never read. -/
structure ChildSig (P : Cover.Params) (V : Type*) where
  /-- the value transmitted for chain `i` of a revealed group `g` -/
  cv : Fin P.k → Fin P.s → V
  /-- the value transmitted for a hidden group `g` -/
  gv : Fin P.k → V

/-- A call of the verifier inside one child. -/
inductive ChildCall (P : Cover.Params) (V : Type*) where
  /-- FSTEP on chain `i` of group `g`, input position `p`, input value `v` -/
  | step (g : Fin P.k) (i : Fin P.s) (p : ℕ) (v : V)
  /-- FGRP of group `g` on `s` chain ends -/
  | grp (g : Fin P.k) (ends : Fin P.s → V)
  /-- FGSTEP on the group chain of `g`, input position `p`, input value `v` -/
  | gstep (g : Fin P.k) (p : ℕ) (v : V)
  /-- FPK on `k` group-chain ends -/
  | pk (ends : Fin P.k → V)

namespace ChildHash

variable {P : Cover.Params} {V N : Type*} (F : ChildHash P V N) (seed : Fin P.k → Fin P.s → V)

/-! ### Honest values -/

/-- The honest value at position `p` of chain `i` of group `g` (`seed g i` is the chain start). -/
def cval (g : Fin P.k) (i : Fin P.s) (p : ℕ) : V := chainVal (F.step g i) (seed g i) p

/-- The honest chain ends of group `g`. -/
def chainEnds (g : Fin P.k) : Fin P.s → V := fun i => F.cval seed g i (P.w - 1)

/-- The honest value at position `p` of the group chain of `g`; position 0 is the group compression of
the honest chain ends. -/
def gval (g : Fin P.k) (p : ℕ) : V := chainVal (F.gstep g) (F.grp g (F.chainEnds seed g)) p

/-- The honest group-chain ends. -/
def groupEnds : Fin P.k → V := fun g => F.gval seed g (P.w2 - 1)

/-- The honest child public key. -/
def honestPk : N := F.pk (F.groupEnds seed)

/-- The honest value of a slot. -/
def slotVal : Slot P → V
  | .chain g i p => F.cval seed g i p
  | .group g p => F.gval seed g p

theorem cval_succ (g : Fin P.k) (i : Fin P.s) (p : ℕ) :
    F.cval seed g i (p + 1) = F.step g i p (F.cval seed g i p) := chainVal_succ _ _ _

theorem gval_zero (g : Fin P.k) : F.gval seed g 0 = F.grp g (F.chainEnds seed g) := rfl

theorem gval_succ (g : Fin P.k) (p : ℕ) :
    F.gval seed g (p + 1) = F.gstep g p (F.gval seed g p) := chainVal_succ _ _ _

/-- **The forward closure is what forward hashing computes**: two honest structures with the same hash
functions whose values agree on a set `S` of slots agree on the whole forward closure of `S`. So every
value in the closure is a function of the revealed values and the public functions alone. -/
theorem slotVal_determined (seed' : Fin P.k → Fin P.s → V) {S : Set (Slot P)}
    (hS : ∀ y ∈ S, F.slotVal seed y = F.slotVal seed' y) {y : Slot P} (hy : ChildClosure.Closure S y) :
    F.slotVal seed y = F.slotVal seed' y := by
  induction hy with
  | base hy => exact hS _ hy
  | @step g i p q _ hpq ih =>
    have ih' : F.cval seed g i p = F.cval seed' g i p := ih
    show F.cval seed g i q = F.cval seed' g i q
    rw [← hpq, cval_succ, cval_succ, ih']
  | @start g q ends hends _ hq ih =>
    show F.gval seed g q = F.gval seed' g q
    rw [hq, gval_zero, gval_zero]
    congr 1
    funext i
    have hi := hends i
    have ih' : F.cval seed g i (ends i) = F.cval seed' g i (ends i) := ih i
    have he : P.w - 1 = (ends i : ℕ) := by omega
    show F.cval seed g i (P.w - 1) = F.cval seed' g i (P.w - 1)
    rw [he]
    exact ih'
  | @gstep g p q _ hpq ih =>
    have ih' : F.gval seed g p = F.gval seed' g p := ih
    show F.gval seed g q = F.gval seed' g q
    rw [← hpq, gval_succ, gval_succ, ih']

/-! ### The verifier's recomputation and its calls -/

/-- The chain ends the verifier recomputes for a group that the codeword reveals with distances `a`:
`a_i` steps from position `w - 1 - a_i` on chain `i`. -/
def recChainEnds (σ : ChildSig P V) (g : Fin P.k) (a : Cover.ChainTuple P) : Fin P.s → V :=
  fun i => walk (F.step g i) (P.w - 1 - (a.1 i : ℕ)) (a.1 i) (σ.cv g i)

/-- The group-chain end the verifier recomputes for group `g`: for a revealed group, the group
compression of the recomputed chain ends and then the whole group chain; for a hidden group, `b` steps
from position `w2 - 1 - b`. -/
def recGroupEnd (c : Cover.Codeword P) (σ : ChildSig P V) (g : Fin P.k) : V :=
  match c.1 g with
  | .inl a => walk (F.gstep g) 0 (P.w2 - 1) (F.grp g (F.recChainEnds σ g a))
  | .inr b => walk (F.gstep g) (P.w2 - 1 - (b : ℕ)) b (σ.gv g)

/-- The child public key the verifier recomputes. -/
def recPk (c : Cover.Codeword P) (σ : ChildSig P V) : N := F.pk (F.recGroupEnd c σ)

/-- The calls for one group, in the verifier's order (`big/SPEC.md` section 10 step 2): a revealed group
walks its chains in order, compresses, then walks the whole group chain; a hidden group walks the rest
of its group chain. -/
def groupCalls (c : Cover.Codeword P) (σ : ChildSig P V) (g : Fin P.k) : List (ChildCall P V) :=
  match c.1 g with
  | .inl a =>
      (List.finRange P.s).flatMap (fun i =>
          (walkCalls (F.step g i) (P.w - 1 - (a.1 i : ℕ)) (a.1 i) (σ.cv g i)).map
            fun s => ChildCall.step g i s.pos s.val) ++
        ChildCall.grp g (F.recChainEnds σ g a) ::
          (walkCalls (F.gstep g) 0 (P.w2 - 1) (F.grp g (F.recChainEnds σ g a))).map
            fun s => ChildCall.gstep g s.pos s.val
  | .inr b =>
      (walkCalls (F.gstep g) (P.w2 - 1 - (b : ℕ)) b (σ.gv g)).map fun s => ChildCall.gstep g s.pos s.val

/-- The calls of the recomputation of one child: the groups in order, then the public-key compression. -/
def calls (c : Cover.Codeword P) (σ : ChildSig P V) : List (ChildCall P V) :=
  (List.finRange P.k).flatMap (F.groupCalls c σ) ++ [.pk (F.recGroupEnd c σ)]

variable {F}

theorem recGroupEnd_inl {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k}
    {a : Cover.ChainTuple P} (hg : c.1 g = .inl a) :
    F.recGroupEnd c σ g = walk (F.gstep g) 0 (P.w2 - 1) (F.grp g (F.recChainEnds σ g a)) := by
  simp only [recGroupEnd, hg]

theorem recGroupEnd_inr {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k} {b : Fin P.w2}
    (hg : c.1 g = .inr b) :
    F.recGroupEnd c σ g = walk (F.gstep g) (P.w2 - 1 - (b : ℕ)) b (σ.gv g) := by
  simp only [recGroupEnd, hg]

theorem mem_groupCalls_inl {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k}
    {a : Cover.ChainTuple P} (hg : c.1 g = .inl a) {call : ChildCall P V} :
    call ∈ F.groupCalls c σ g ↔
      (∃ i, ∃ s ∈ walkCalls (F.step g i) (P.w - 1 - (a.1 i : ℕ)) (a.1 i) (σ.cv g i),
          call = .step g i s.pos s.val) ∨
        call = .grp g (F.recChainEnds σ g a) ∨
        ∃ s ∈ walkCalls (F.gstep g) 0 (P.w2 - 1) (F.grp g (F.recChainEnds σ g a)),
          call = .gstep g s.pos s.val := by
  simp only [groupCalls, hg, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_cons]
  constructor
  · rintro (⟨i, s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨i, s, hs, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
  · rintro (⟨i, s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨i, s, hs, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)

theorem mem_groupCalls_inr {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k} {b : Fin P.w2}
    (hg : c.1 g = .inr b) {call : ChildCall P V} :
    call ∈ F.groupCalls c σ g ↔
      ∃ s ∈ walkCalls (F.gstep g) (P.w2 - 1 - (b : ℕ)) b (σ.gv g), call = .gstep g s.pos s.val := by
  simp only [groupCalls, hg, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

theorem mem_calls {c : Cover.Codeword P} {σ : ChildSig P V} {call : ChildCall P V} :
    call ∈ F.calls c σ ↔ (∃ g, call ∈ F.groupCalls c σ g) ∨ call = .pk (F.recGroupEnd c σ) := by
  simp only [calls, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_singleton]

variable (F)

/-! ### Events -/

/-- The call is on its honest input. -/
def Honest : ChildCall P V → Prop
  | .step g i p v => v = F.cval seed g i p
  | .grp g e => e = F.chainEnds seed g
  | .gstep g p v => v = F.gval seed g p
  | .pk e => e = F.groupEnds seed

/-- **Second preimage** (event (B1)): the input is not the honest input at this address and the output is
the honest output at this address (the next chain value; the group-chain start; the public key). -/
def SecondPreimage : ChildCall P V → Prop
  | .step g i p v => v ≠ F.cval seed g i p ∧ F.step g i p v = F.cval seed g i (p + 1)
  | .grp g e => e ≠ F.chainEnds seed g ∧ F.grp g e = F.gval seed g 0
  | .gstep g p v => v ≠ F.gval seed g p ∧ F.gstep g p v = F.gval seed g (p + 1)
  | .pk e => e ≠ F.groupEnds seed ∧ F.pk e = F.honestPk seed

/-- **Guess** (event (B2), chain-step classes): the value is the honest value of its position, and that
slot is outside the forward closure of the codewords `A` signed with this child. The compression calls
have no such event. -/
def Guess (A : Set (Cover.Codeword P)) : ChildCall P V → Prop
  | .step g i p v => v = F.cval seed g i p ∧ ¬ ExposedChain A g i p
  | .gstep g p v => v = F.gval seed g p ∧ ¬ ExposedGroup A g p
  | .grp _ _ => False
  | .pk _ => False

/-- A compression call on its honest input tuple while ALL components of that tuple are outside the
forward closure: the `s` chain ends of a group that no signature revealed (FGRP), the `k` group-chain
ends of a child that never signed (FPK). The classification never needs this event when `j < k` and
`d_g > 0`; the blind game charges it at `2^(-129 s)` and `2^(-129 k)`. -/
def TupleGuess (A : Set (Cover.Codeword P)) : ChildCall P V → Prop
  | .grp g e => e = F.chainEnds seed g ∧ ∀ i, ¬ ExposedChain A g i (P.w - 1)
  | .pk e => e = F.groupEnds seed ∧ ∀ g, ¬ ExposedGroup A g (P.w2 - 1)
  | .step _ _ _ _ => False
  | .gstep _ _ _ => False

/-- The values that the signature `σ` carries for the codeword `c` are the honest values of the slots
that `c` names. -/
def HonestSig (c : Cover.Codeword P) (σ : ChildSig P V) : Prop :=
  (∀ g a, c.1 g = .inl a → ∀ i, σ.cv g i = F.cval seed g i (P.w - 1 - (a.1 i : ℕ))) ∧
    ∀ g b, c.1 g = .inr b → σ.gv g = F.gval seed g (P.w2 - 1 - (b : ℕ))

/-! ### `walk_honest` for one child -/

/-- One group: if the recomputed group-chain end is honest, some call of the group is a second preimage,
or the values transmitted for the group are honest and every call of the group is on its honest input. -/
theorem group_walk_honest (c : Cover.Codeword P) (σ : ChildSig P V) (g : Fin P.k)
    (hend : F.recGroupEnd c σ g = F.gval seed g (P.w2 - 1)) :
    (∃ call ∈ F.groupCalls c σ g, F.SecondPreimage seed call) ∨
      (((∀ a, c.1 g = .inl a → ∀ i, σ.cv g i = F.cval seed g i (P.w - 1 - (a.1 i : ℕ))) ∧
          ∀ b, c.1 g = .inr b → σ.gv g = F.gval seed g (P.w2 - 1 - (b : ℕ))) ∧
        ∀ call ∈ F.groupCalls c σ g, F.Honest seed call) := by
  classical
  cases hg : c.1 g with
  | inl a =>
    rw [recGroupEnd_inl hg] at hend
    have hend' : walk (F.gstep g) 0 (P.w2 - 1) (F.grp g (F.recChainEnds σ g a)) =
        chainVal (F.gstep g) (F.grp g (F.chainEnds seed g)) (0 + (P.w2 - 1)) := by
      rw [Nat.zero_add]
      exact hend
    rcases walkCalls_cases _ _ _ _ _ hend' with ⟨hstart, hgcalls⟩ | ⟨s, hs, hsp⟩
    · by_cases hends : F.recChainEnds σ g a = F.chainEnds seed g
      · by_cases hsp : ∃ i, ∃ s ∈ walkCalls (F.step g i) (P.w - 1 - (a.1 i : ℕ)) (a.1 i) (σ.cv g i),
            s.SecondPreimage (F.step g i) (seed g i)
        · obtain ⟨i, s, hs, hsp⟩ := hsp
          exact Or.inl ⟨.step g i s.pos s.val, (mem_groupCalls_inl hg).2 (Or.inl ⟨i, s, hs, rfl⟩), hsp⟩
        · have hall : ∀ i, σ.cv g i = F.cval seed g i (P.w - 1 - (a.1 i : ℕ)) ∧
              ∀ s ∈ walkCalls (F.step g i) (P.w - 1 - (a.1 i : ℕ)) (a.1 i) (σ.cv g i),
                s.Honest (F.step g i) (seed g i) := by
            intro i
            have hai : (a.1 i : ℕ) < P.w := (a.1 i).isLt
            have hc : walk (F.step g i) (P.w - 1 - (a.1 i : ℕ)) (a.1 i) (σ.cv g i) =
                chainVal (F.step g i) (seed g i) (P.w - 1 - (a.1 i : ℕ) + (a.1 i : ℕ)) := by
              have e : P.w - 1 - (a.1 i : ℕ) + (a.1 i : ℕ) = P.w - 1 := by omega
              rw [e]
              exact congrFun hends i
            rcases walkCalls_cases _ _ _ _ _ hc with h | ⟨s, hs, hsp'⟩
            · exact h
            · exact absurd ⟨i, s, hs, hsp'⟩ hsp
          refine Or.inr ⟨⟨fun a' ha' i => ?_, fun b hb => ?_⟩, fun call hcall => ?_⟩
          · obtain rfl : a = a' := Sum.inl.inj ha'
            exact (hall i).1
          · exact absurd hb (by simp)
          · rcases (mem_groupCalls_inl hg).1 hcall with ⟨i, s, hs, rfl⟩ | rfl | ⟨s, hs, rfl⟩
            · exact (hall i).2 s hs
            · exact hends
            · exact hgcalls s hs
      · exact Or.inl ⟨.grp g (F.recChainEnds σ g a), (mem_groupCalls_inl hg).2 (Or.inr (Or.inl rfl)),
          hends, hstart⟩
    · exact Or.inl ⟨.gstep g s.pos s.val, (mem_groupCalls_inl hg).2 (Or.inr (Or.inr ⟨s, hs, rfl⟩)), hsp⟩
  | inr b =>
    rw [recGroupEnd_inr hg] at hend
    have hb : (b : ℕ) < P.w2 := b.isLt
    have hend' : walk (F.gstep g) (P.w2 - 1 - (b : ℕ)) b (σ.gv g) =
        chainVal (F.gstep g) (F.grp g (F.chainEnds seed g)) (P.w2 - 1 - (b : ℕ) + (b : ℕ)) := by
      have e : P.w2 - 1 - (b : ℕ) + (b : ℕ) = P.w2 - 1 := by omega
      rw [e]
      exact hend
    rcases walkCalls_cases _ _ _ _ _ hend' with ⟨hstart, hgcalls⟩ | ⟨s, hs, hsp⟩
    · refine Or.inr ⟨⟨fun a ha => absurd ha (by simp), fun b' hb' => ?_⟩, fun call hcall => ?_⟩
      · obtain rfl : b = b' := Sum.inr.inj hb'
        exact hstart
      · obtain ⟨s, hs, rfl⟩ := (mem_groupCalls_inr hg).1 hcall
        exact hgcalls s hs
    · exact Or.inl ⟨.gstep g s.pos s.val, (mem_groupCalls_inr hg).2 ⟨s, hs, rfl⟩, hsp⟩

/-- **`walk_honest` for one child.** If the recomputed child public key is the honest one, then some call
of the recomputation is a second preimage, or every transmitted value is the honest value of the slot the
codeword names and every call is on its honest input. -/
theorem walk_honest (c : Cover.Codeword P) (σ : ChildSig P V)
    (hacc : F.recPk c σ = F.honestPk seed) :
    (∃ call ∈ F.calls c σ, F.SecondPreimage seed call) ∨
      (F.HonestSig seed c σ ∧ ∀ call ∈ F.calls c σ, F.Honest seed call) := by
  classical
  by_cases hends : F.recGroupEnd c σ = F.groupEnds seed
  · by_cases hsp : ∃ g, ∃ call ∈ F.groupCalls c σ g, F.SecondPreimage seed call
    · obtain ⟨g, call, hcall, hsp⟩ := hsp
      exact Or.inl ⟨call, mem_calls.2 (Or.inl ⟨g, hcall⟩), hsp⟩
    · have hall : ∀ g, ((∀ a, c.1 g = .inl a → ∀ i, σ.cv g i = F.cval seed g i (P.w - 1 - (a.1 i : ℕ))) ∧
            ∀ b, c.1 g = .inr b → σ.gv g = F.gval seed g (P.w2 - 1 - (b : ℕ))) ∧
          ∀ call ∈ F.groupCalls c σ g, F.Honest seed call := by
        intro g
        rcases F.group_walk_honest seed c σ g (congrFun hends g) with ⟨call, hcall, hsp'⟩ | h
        · exact absurd ⟨g, call, hcall, hsp'⟩ hsp
        · exact h
      refine Or.inr ⟨⟨fun g a ha i => (hall g).1.1 a ha i, fun g b hb => (hall g).1.2 b hb⟩,
        fun call hcall => ?_⟩
      rcases mem_calls.1 hcall with ⟨g, hg⟩ | rfl
      · exact (hall g).2 call hg
      · exact hends
  · exact Or.inl ⟨.pk (F.recGroupEnd c σ), mem_calls.2 (Or.inr rfl), hends, hacc⟩

/-! ### Extraction -/

/-- The chain-step call on the value transmitted for chain `i` of a revealed group, when its distance is
positive. -/
theorem step_mem_calls {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k} {a : Cover.ChainTuple P}
    (hg : c.1 g = .inl a) (i : Fin P.s) (hpos : 0 < (a.1 i : ℕ)) :
    ChildCall.step g i (P.w - 1 - (a.1 i : ℕ)) (σ.cv g i) ∈ F.calls c σ :=
  mem_calls.2 (Or.inl ⟨g, (mem_groupCalls_inl hg).2 (Or.inl ⟨i, ⟨P.w - 1 - (a.1 i : ℕ), σ.cv g i⟩,
    head_mem_walkCalls _ _ _ _ hpos, rfl⟩)⟩)

/-- The group-chain step call on the value transmitted for a hidden group, when its distance is
positive. -/
theorem gstep_mem_calls {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k} {b : Fin P.w2}
    (hg : c.1 g = .inr b) (hpos : 0 < (b : ℕ)) :
    ChildCall.gstep g (P.w2 - 1 - (b : ℕ)) (σ.gv g) ∈ F.calls c σ :=
  mem_calls.2 (Or.inl ⟨g, (mem_groupCalls_inr hg).2 ⟨⟨P.w2 - 1 - (b : ℕ), σ.gv g⟩,
    head_mem_walkCalls _ _ _ _ hpos, rfl⟩⟩)

/-- The group compression call of a revealed group. -/
theorem grp_mem_calls {c : Cover.Codeword P} {σ : ChildSig P V} {g : Fin P.k} {a : Cover.ChainTuple P}
    (hg : c.1 g = .inl a) : ChildCall.grp g (F.recChainEnds σ g a) ∈ F.calls c σ :=
  mem_calls.2 (Or.inl ⟨g, (mem_groupCalls_inl hg).2 (Or.inr (Or.inl rfl))⟩)

/-- **Extraction for one child** (`big/SECURITY.md` section 4 step 3). If the recomputed child public key
is the honest one and the codeword is NOT derivable from the codewords `A` signed with this child, then
some call of the recomputation is a second preimage (B1), or some chain-step call (FSTEP or FGSTEP) is on
a hidden honest slot value (B2). Needs a revealed group in every codeword (`j < k`) and `d_g > 0`. -/
theorem extraction (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (A : Set (Cover.Codeword P))
    (c : Cover.Codeword P) (σ : ChildSig P V) (hacc : F.recPk c σ = F.honestPk seed)
    (hnot : ¬ ChildClosure.DerivableFrom A c) :
    (∃ call ∈ F.calls c σ, F.SecondPreimage seed call) ∨
      ∃ call ∈ F.calls c σ, F.Guess seed A call := by
  rcases F.walk_honest seed c σ hacc with hsp | ⟨⟨hcv, hgv⟩, -⟩
  · exact Or.inl hsp
  · obtain ⟨y, hy, hstep, hhid⟩ := ChildClosure.not_derivableFrom_gives_step hs hj hd A c hnot
    cases y with
    | chain g i p =>
      obtain ⟨a, hga, hp⟩ := hy
      have hstep' : (p : ℕ) + 1 < P.w := hstep
      have hpe : (p : ℕ) = P.w - 1 - (a.1 i : ℕ) := by omega
      refine Or.inr ⟨.step g i (P.w - 1 - (a.1 i : ℕ)) (σ.cv g i),
        F.step_mem_calls hga i (by omega), hcv g a hga i, fun hexp => hhid ?_⟩
      rw [← hpe] at hexp
      exact ChildClosure.ExposedChain.closure hexp
    | group g p =>
      obtain ⟨b, hgb, hp⟩ := hy
      have hstep' : (p : ℕ) + 1 < P.w2 := hstep
      have hpe : (p : ℕ) = P.w2 - 1 - (b : ℕ) := by omega
      refine Or.inr ⟨.gstep g (P.w2 - 1 - (b : ℕ)) (σ.gv g),
        F.gstep_mem_calls hgb (by omega), hgv g b hgb, fun hexp => hhid ?_⟩
      rw [← hpe] at hexp
      exact ChildClosure.ExposedGroup.closure hexp

/-- **The exact case split per call class** (no assumption on `j` or `d_g`). In an accepting
recomputation without a second-preimage call, a transmitted value whose slot is outside the forward
closure of `A` is honest and
* if its distance is positive, the chain-step call that consumes it is a `Guess` (FSTEP for a chain of a
  revealed group, FGSTEP for a hidden group);
* if its distance is 0 it is a chain end (group-chain end): the compression that consumes it (FGRP, FPK)
  is called on its honest input tuple and ALL components of that tuple are hidden (`TupleGuess`).
So a compression call has, besides the second preimage, only the event "the full honest tuple of hidden
inputs"; it never sees an honest tuple that mixes known and hidden components. -/
theorem hidden_slot_event (A : Set (Cover.Codeword P)) (c : Cover.Codeword P) (σ : ChildSig P V)
    (hacc : F.recPk c σ = F.honestPk seed) :
    (∃ call ∈ F.calls c σ, F.SecondPreimage seed call) ∨
      ((∀ g a i, c.1 g = .inl a → ¬ ExposedChain A g i (P.w - 1 - (a.1 i : ℕ)) →
          (0 < (a.1 i : ℕ) → ChildCall.step g i (P.w - 1 - (a.1 i : ℕ)) (σ.cv g i) ∈ F.calls c σ ∧
            F.Guess seed A (.step g i (P.w - 1 - (a.1 i : ℕ)) (σ.cv g i))) ∧
          ((a.1 i : ℕ) = 0 → ChildCall.grp g (F.chainEnds seed g) ∈ F.calls c σ ∧
            F.TupleGuess seed A (.grp g (F.chainEnds seed g)))) ∧
        ∀ g b, c.1 g = .inr b → ¬ ExposedGroup A g (P.w2 - 1 - (b : ℕ)) →
          (0 < (b : ℕ) → ChildCall.gstep g (P.w2 - 1 - (b : ℕ)) (σ.gv g) ∈ F.calls c σ ∧
            F.Guess seed A (.gstep g (P.w2 - 1 - (b : ℕ)) (σ.gv g))) ∧
          ((b : ℕ) = 0 → ChildCall.pk (F.groupEnds seed) ∈ F.calls c σ ∧
            F.TupleGuess seed A (.pk (F.groupEnds seed)))) := by
  rcases F.walk_honest seed c σ hacc with hsp | ⟨⟨hcv, hgv⟩, hhon⟩
  · exact Or.inl hsp
  · refine Or.inr ⟨fun g a i hga hhid => ⟨fun hpos => ?_, fun hzero => ?_⟩,
      fun g b hgb hhid => ⟨fun hpos => ?_, fun hzero => ?_⟩⟩
    · exact ⟨F.step_mem_calls hga i hpos, hcv g a hga i, hhid⟩
    · have hmem := F.grp_mem_calls (σ := σ) hga
      have hrec : F.recChainEnds σ g a = F.chainEnds seed g := hhon _ hmem
      rw [hrec] at hmem
      refine ⟨hmem, rfl, fun i' hexp => hhid ?_⟩
      rw [hzero, Nat.sub_zero]
      exact (ChildClosure.exposedChain_end_iff A g i le_rfl).2
        ((ChildClosure.exposedChain_end_iff A g i' le_rfl).1 hexp)
    · exact ⟨F.gstep_mem_calls hgb hpos, hgv g b hgb, hhid⟩
    · have hmem : ChildCall.pk (F.recGroupEnd c σ) ∈ F.calls c σ := mem_calls.2 (Or.inr rfl)
      have hrec : F.recGroupEnd c σ = F.groupEnds seed := hhon _ hmem
      rw [hrec] at hmem
      refine ⟨hmem, rfl, fun g' hexp => hhid ?_⟩
      rw [hzero, Nat.sub_zero]
      exact (ChildClosure.exposedGroup_end_iff A g le_rfl).2
        ((ChildClosure.exposedGroup_end_iff A g' le_rfl).1 hexp)

/-- **Not derivable gives an event**, without any assumption on `j` or `d_g`: an accepting recomputation
for a codeword that is not derivable from `A` contains a second preimage, a chain-step guess, or a
compression call on a full tuple of hidden inputs. With `j < k` and `d_g > 0` the last case is not needed
(`extraction`). -/
theorem event_of_not_derivable (hs : 0 < P.s) (A : Set (Cover.Codeword P)) (c : Cover.Codeword P)
    (σ : ChildSig P V) (hacc : F.recPk c σ = F.honestPk seed)
    (hnot : ¬ ChildClosure.DerivableFrom A c) :
    ∃ call ∈ F.calls c σ,
      F.SecondPreimage seed call ∨ F.Guess seed A call ∨ F.TupleGuess seed A call := by
  rcases F.hidden_slot_event seed A c σ hacc with ⟨call, hcall, hsp⟩ | ⟨hchain, hgroup⟩
  · exact ⟨call, hcall, Or.inl hsp⟩
  · have hnot' : ¬ ∀ y, y ∈ ChildClosure.carried c → ChildClosure.Closure (ChildClosure.revealed A) y :=
      fun hall => hnot ((ChildClosure.carried_subset_closure_iff hs A c).1 hall)
    rw [not_forall] at hnot'
    obtain ⟨y, hy⟩ := hnot'
    rw [Classical.not_imp] at hy
    obtain ⟨hy, hhid⟩ := hy
    cases y with
    | chain g i p =>
      obtain ⟨a, hga, hp⟩ := hy
      have hpe : (p : ℕ) = P.w - 1 - (a.1 i : ℕ) := by omega
      have hunexp : ¬ ExposedChain A g i (P.w - 1 - (a.1 i : ℕ)) := by
        intro hexp
        rw [← hpe] at hexp
        exact hhid (ChildClosure.ExposedChain.closure hexp)
      obtain ⟨hpos, hzero⟩ := hchain g a i hga hunexp
      rcases Nat.eq_zero_or_pos (a.1 i : ℕ) with h0 | h0
      · exact ⟨_, (hzero h0).1, Or.inr (Or.inr (hzero h0).2)⟩
      · exact ⟨_, (hpos h0).1, Or.inr (Or.inl (hpos h0).2)⟩
    | group g p =>
      obtain ⟨b, hgb, hp⟩ := hy
      have hpe : (p : ℕ) = P.w2 - 1 - (b : ℕ) := by omega
      have hunexp : ¬ ExposedGroup A g (P.w2 - 1 - (b : ℕ)) := by
        intro hexp
        rw [← hpe] at hexp
        exact hhid (ChildClosure.ExposedGroup.closure hexp)
      obtain ⟨hpos, hzero⟩ := hgroup g b hgb hunexp
      rcases Nat.eq_zero_or_pos (b : ℕ) with h0 | h0
      · exact ⟨_, (hzero h0).1, Or.inr (Or.inr (hzero h0).2)⟩
      · exact ⟨_, (hpos h0).1, Or.inr (Or.inl (hpos h0).2)⟩

/-- **The first event of the recomputation.** Under the hypotheses of `extraction` the list of calls
splits at a first call that is a second preimage or a chain-step guess; no earlier call is one. -/
theorem first_event (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (A : Set (Cover.Codeword P))
    (c : Cover.Codeword P) (σ : ChildSig P V) (hacc : F.recPk c σ = F.honestPk seed)
    (hnot : ¬ ChildClosure.DerivableFrom A c) :
    ∃ pre call post, F.calls c σ = pre ++ call :: post ∧
      (F.SecondPreimage seed call ∨ F.Guess seed A call) ∧
      ∀ e ∈ pre, ¬ (F.SecondPreimage seed e ∨ F.Guess seed A e) := by
  apply exists_first_of_exists_mem
  rcases F.extraction seed hs hj hd A c σ hacc hnot with ⟨call, hcall, h⟩ | ⟨call, hcall, h⟩
  · exact ⟨call, hcall, Or.inl h⟩
  · exact ⟨call, hcall, Or.inr h⟩

end ChildHash

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildHash.slotVal_determined
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildHash.walk_honest
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildHash.extraction
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildHash.hidden_slot_event
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildHash.event_of_not_derivable
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.ChildHash.first_event
