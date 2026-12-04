/-
GAME-T stream, the layer-digest side of hop H8 (`big/HOPS.md`; condition C8 of `notes/VERIFY-HOPS.md`): the
test of the layer-digest component `Sec/LayerDigest` is EXT's event `LayerMatch`.

Setting: a final state `s` of the layer-digest component (so `LOrigin Spec.LAYER_CUTOFF s`), with the flag down,
and ONE hash function `hash` that extends its table (the final hash function of hop H8). `FS hash sk` is EXT's
scheme of the frozen set (`Sec/Extract/SpecInstance`): `msgH i q` the honest value that key `q` of layer `i`
signs, `octr i q` its honest accepted counter (the first accepted try of the honest search under `hash`, `0`
when it fails), `LayerMatch (.odig i q ctr M)`: "`(ctr, M)` is not the honest accepted pair and the answer
decodes to the honest digits".

* `eval_searchProgram`, `eval_layer_search`: under a hash function that holds a transcript at the inputs tried,
  the search program, and SPEC-B's `Spec.search` of a layer, evaluate to that transcript.
* `honest_search`: if the transcript `t` of the search of key `(i, q)` for its honest value is held by `hash`,
  then EXT's `octr i q` is the number of rejected answers of `t` and the honest accepted answer is the accepted
  answer of `t`; and if `t` has no accepted answer, the key has no honest digits.
* **`no_layerMatch`**: let the ODIG input `odigQuery i q ctr M'` be in the table. Assume the routing discipline
  for this key: every stored search of `(i, q)` was run for the honest value `msgH i q` (`hsearch`), and every
  logged fresh answer at this input was tested against the key `(i, q, msgH i q)` (`hprobe`). Then
  `(FS hash sk).LayerMatch (.odig i q ctr M')` is false.
* **`no_qevent_layerMatch`**: the same for EXT's `QEvent (FS hash sk).LayerMatch Q` on an input `Q` of the
  table (the `FRange` frames), with the discipline stated once for all keys: this is the hypothesis `hno` of
  `Extract.SpecBridge.winning_frozen` for the layer-digest calls.

The discipline is what the rest of the game owes (`Sec/LayerDigest`, header): the value supplied with a probe or
a request addressed to a real key is the label of the root below it. The cutoff is the scheme's
`Spec.LAYER_CUTOFF`; the counter of an in-range ODIG frame is below `2^64` (`FRange`).
-/
import ShrincsGolfCandidate.BigRung.Sec.LayerDigest
import ShrincsGolfCandidate.BigRung.Sec.TapeSplit
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecFrames

namespace ShrincsGolfCandidate.BigRung.Sec.LayerMatch

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest
open ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### A search under one hash function -/

/-- **A search evaluates to the transcript that the hash function holds.** If `t` has the shape of a search of
cutoff `n` and `hash` gives the answers of `t` at the inputs tried, the search program evaluates to `t` under
`hash`. -/
theorem eval_searchProgram (accept : BitVec 256 → Prop) [DecidablePred accept] (hash : Hash)
    (pts : ℕ → Query) (n : ℕ) (t : Transcript) (hshape : Shape accept n t)
    (hstored : ∀ j (hj : j < (answers t).length), hash (pts j) = (answers t)[j]) :
    Spec.eval hash (searchProgram accept pts n) = t := by
  induction n generalizing pts t with
  | zero =>
    obtain ⟨ys, o⟩ := t
    have ho : o = none := by
      by_contra h
      exact absurd (hshape.length_lt h) (Nat.not_lt_zero _)
    subst ho
    have hys : ys = [] := List.length_eq_zero_iff.mp (hshape.length_eq rfl)
    subst hys
    rfl
  | succ n ih =>
    obtain ⟨ys, o⟩ := t
    rw [searchProgram]
    change Spec.eval hash (Spec.ask (pts 0) >>= _) = _
    rw [Spec.eval_ask_bind]
    cases ys with
    | nil =>
      cases o with
      | none => exact absurd (hshape.length_eq rfl) (by simp)
      | some a =>
        have h0 : hash (pts 0) = a := by
          simpa [answers] using hstored 0 (by simp [answers])
        have ha : accept a := hshape.accepted a rfl
        rw [h0, if_pos ha]
        rfl
    | cons y ys =>
      have h0 : hash (pts 0) = y := by
        simpa [answers] using hstored 0 (by simp [answers])
      have hy : ¬ accept y := hshape.rejected y List.mem_cons_self
      have hshape' : Shape accept n (ys, o) :=
        ⟨fun z hz => hshape.rejected z (List.mem_cons_of_mem _ hz), hshape.accepted,
          fun h => Nat.lt_of_succ_lt_succ (hshape.length_lt h),
          fun h => Nat.succ_injective (hshape.length_eq h)⟩
      have hstored' : ∀ j (hj : j < (answers (ys, o)).length),
          hash (pts (j + 1)) = (answers (ys, o))[j] := by
        intro j hj
        have h := hstored (j + 1) (by simpa [answers] using Nat.succ_lt_succ hj)
        simpa [answers] using h
      rw [h0, if_neg hy, Spec.eval_map, ih (fun c => pts (c + 1)) (ys, o) hshape' hstored']
      rfl

/-- **SPEC-B's layer search evaluates to the transcript that the hash function holds.** For a layer `I` of the
frozen set, a key index `q` and a signed value `M`: if `t` has the shape of a search of cutoff
`Spec.LAYER_CUTOFF` with the test of the layer and `hash` gives its answers at the inputs
`lpts (I, q, M)`, the signer's search `Spec.search (Spec.layerInput I q M) (decodeDigits …) 0 (2^b_I)` evaluates
to what `readSearch` reads off `t`. -/
theorem eval_layer_search (hash : Hash) (I : Fin Spec.LAYERS) (q : ℕ) (M : BitVec 128) (t : Transcript)
    (hshape : Shape (Spec.LayerAccept (Spec.layer I)) Spec.LAYER_CUTOFF t)
    (hstored : ∀ j (hj : j < (answers t).length),
      hash (lpts (I, BitVec.ofNat 40 q, M) j) = (answers t)[j]) :
    Spec.eval hash (Spec.search (Spec.layerInput I.val q M) (Spec.decodeDigits (Spec.frozen.layer I.val)) 0
        (2 ^ (Spec.frozen.layer I.val).ctrBits)) =
      TapeSplit.readSearch (Spec.decodeDigits (Spec.frozen.layer I.val)) 0 t := by
  have hcut : 2 ^ (Spec.frozen.layer I.val).ctrBits = Spec.LAYER_CUTOFF := by
    rw [Spec.frozen_layer I]
    exact (Spec.layer_cutoff_eq I).symm
  have hpts : (fun c => Spec.layerInput I.val q M (0 + c)) = lpts (I, BitVec.ofNat 40 q, M) := by
    funext c
    rw [Nat.zero_add]
    rfl
  rw [TapeSplit.spec_search_eq, Spec.eval_map, hcut, hpts,
    TapeSplit.searchProgram_congr _ (Spec.LayerAccept (Spec.layer I))
      (fun a => by rw [Option.isSome_iff_exists]; exact (Option.isSome_iff_exists.symm.trans
        (Spec.frozen_decode_isSome I a))),
    eval_searchProgram _ hash _ _ t hshape hstored]

/-- An answer that the frozen layer decodes is accepted by the layer's test. -/
theorem accept_of_decode {I : Fin Spec.LAYERS} {a : BitVec 256} {β : Type} {f : List ℕ → β} {x : β}
    (h : (Spec.decodeDigits (Spec.frozen.layer I.val) a).map f = some x) :
    Spec.LayerAccept (Spec.layer I) a := by
  apply (Spec.frozen_decode_isSome I a).mp
  cases hd : Spec.decodeDigits (Spec.frozen.layer I.val) a with
  | none =>
    rw [hd] at h
    cases h
  | some v => rfl

/-- **The honest search of a key, read off a transcript that the hash function holds.** If `hash` holds the
transcript `t` of the search of key `(i, q)` for its honest value: when `t` has an accepted answer `a`, EXT's
honest accepted counter is the number of rejected answers of `t` and the answer to the honest accepted input is
`a`; when `t` has none, the key has no honest digits. -/
theorem honest_search (hash : Hash) (sk : SecretKey) {i q : ℕ} (hi : i < Spec.LAYERS) (t : Transcript)
    (hshape : Shape (Spec.LayerAccept (Spec.layer ⟨i, hi⟩)) Spec.LAYER_CUTOFF t)
    (hstored : ∀ j (hj : j < (answers t).length),
      hash (lpts (⟨i, hi⟩, BitVec.ofNat 40 q, (FS hash sk).msgH i q) j) = (answers t)[j]) :
    (t.2 = none → (FS hash sk).hdigits i q = none) ∧
      ∀ a, t.2 = some a → (FS hash sk).octr i q = t.1.length ∧
        hash (Spec.layerInput i q ((FS hash sk).msgH i q) ((FS hash sk).octr i q)) = a := by
  have heval := eval_layer_search hash ⟨i, hi⟩ q ((FS hash sk).msgH i q) t hshape hstored
  have hoctr : (FS hash sk).octr i q =
      ((TapeSplit.readSearch (Spec.decodeDigits (Spec.frozen.layer i)) 0 t).map Prod.fst).getD 0 := by
    change ((Spec.eval hash (Spec.search (Spec.layerInput i q ((FS hash sk).msgH i q))
      (Spec.decodeDigits (Spec.frozen.layer i)) 0 (2 ^ (Spec.frozen.layer i).ctrBits))).map
        Prod.fst).getD 0 = _
    rw [heval]
  obtain ⟨ys, o⟩ := t
  constructor
  · intro hnone
    have ho : o = none := hnone
    subst ho
    have h0 : (FS hash sk).octr i q = 0 := by
      rw [hoctr]
      rfl
    have hlen : ys.length = Spec.LAYER_CUTOFF := hshape.length_eq rfl
    have hpos : 0 < ys.length := by
      rw [hlen]
      decide
    have hy0 : hash (lpts (⟨i, hi⟩, BitVec.ofNat 40 q, (FS hash sk).msgH i q) 0) = ys[0] := by
      simpa [answers] using hstored 0 (by simpa [answers] using hpos)
    have hrej : ¬ Spec.LayerAccept (Spec.layer ⟨i, hi⟩) ys[0] := hshape.rejected _ (List.getElem_mem hpos)
    change (Spec.decodeDigits (Spec.frozen.layer i)
      (hash (Spec.layerInput i q ((FS hash sk).msgH i q) ((FS hash sk).octr i q)))).map _ = none
    rw [h0]
    cases hd : Spec.decodeDigits (Spec.frozen.layer i)
        (hash (Spec.layerInput i q ((FS hash sk).msgH i q) 0)) with
    | none => rfl
    | some v =>
      exfalso
      apply hrej
      rw [← hy0]
      exact (Spec.frozen_decode_isSome ⟨i, hi⟩ _).mp (by
        change (Spec.decodeDigits (Spec.frozen.layer i)
          (hash (Spec.layerInput i q ((FS hash sk).msgH i q) 0))).isSome = true
        rw [hd]
        rfl)
  · intro a ha
    have ho : o = some a := ha
    subst ho
    have hacc : Spec.LayerAccept (Spec.layer ⟨i, hi⟩) a := hshape.accepted a rfl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((Spec.frozen_decode_isSome ⟨i, hi⟩ a).mpr hacc)
    have hv' : Spec.decodeDigits (Spec.frozen.layer i) a = some v := hv
    have h1 : (FS hash sk).octr i q = ys.length := by
      rw [hoctr]
      simp [TapeSplit.readSearch, hv']
    refine ⟨h1, ?_⟩
    rw [h1]
    have hlast : hash (lpts (⟨i, hi⟩, BitVec.ofNat 40 q, (FS hash sk).msgH i q) ys.length) = a := by
      simpa [answers] using hstored ys.length (by simp [answers])
    exact hlast

/-! ### No flag, no layer-digest match -/

/-- **The test of the layer-digest component is EXT's `LayerMatch`.** Let `s` be a state of the component as a
run leaves it, with the flag down, and `hash` a hash function that extends its table. Let the ODIG input
`odigQuery i q ctr M'` be in the table, and assume the routing discipline for the key `(i, q)`: every stored
search of this key was run for its honest value, and every logged fresh answer at this input was tested against
the key with its honest value. Then the call is not a layer-digest match. -/
theorem no_layerMatch (hash : Hash) (sk : SecretKey) {s : LState} (h : LOrigin Spec.LAYER_CUTOFF s)
    (hflag : s.hit = false) (htable : ∀ q y, s.table q = some y → hash q = y) {i q ctr : ℕ}
    {M' : BitVec 128} (hi : i < Spec.LAYERS) (hctr : ctr < 2 ^ 64)
    (hasked : s.table (Spec.odigQuery ⟨i, hi⟩ (BitVec.ofNat 40 q) (BitVec.ofNat 64 ctr) M') ≠ none)
    (hsearch : ∀ M, s.done (⟨i, hi⟩, BitVec.ofNat 40 q, M) ≠ none → M = (FS hash sk).msgH i q)
    (hprobe : ∀ y ko, (Spec.odigQuery ⟨i, hi⟩ (BitVec.ofNat 40 q) (BitVec.ofNat 64 ctr) M', y, ko) ∈ s.fresh →
      ko = some (⟨i, hi⟩, BitVec.ofNat 40 q, (FS hash sk).msgH i q)) :
    ¬ (FS hash sk).LayerMatch (.odig i q ctr M') := by
  intro hLM
  obtain ⟨hne, hpin⟩ := layerMatch_pinned hash sk hi hLM
  obtain ⟨-, x, hx, hhd⟩ := hLM
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hasked
  have hQ : hash (Spec.layerInput i q M' ctr) = y := htable _ y hy
  -- what the stored search of the honest key says about EXT's honest counter and answer
  have key : ∀ t, s.done (⟨i, hi⟩, BitVec.ofNat 40 q, (FS hash sk).msgH i q) = some t →
      t.2 ≠ none ∧ ∀ a, t.2 = some a → (FS hash sk).octr i q = t.1.length ∧
        hash (Spec.layerInput i q ((FS hash sk).msgH i q) ((FS hash sk).octr i q)) = a := by
    intro t ht
    obtain ⟨hshape, hstored⟩ := h.stored _ t ht
    have hs := honest_search hash sk hi t hshape fun j hj => htable _ _ (hstored j hj)
    refine ⟨fun hnone => ?_, hs.2⟩
    rw [hs.1 hnone] at hhd
    cases hhd
  rcases h.origin _ y hy with ⟨k, t, hk, j, hj, hQj, hyj⟩ | ⟨ko, hf⟩
  · -- the input is a try of a stored search: a rejected try, or the honest accepted input
    obtain ⟨h1, h2, h3, h4⟩ := Spec.odigQuery_injective hQj
    have hkeq : k = (⟨i, hi⟩, BitVec.ofNat 40 q, M') := Prod.ext h1.symm (Prod.ext h2.symm h4.symm)
    subst hkeq
    have hM : M' = (FS hash sk).msgH i q := hsearch M' (by rw [hk]; exact Option.some_ne_none _)
    subst hM
    obtain ⟨hshape, -⟩ := h.stored _ t hk
    have hjlt : j < 2 ^ 64 :=
      lt_of_lt_of_le hj (hshape.answers_length_le.trans (by decide))
    have hcj : ctr = j := Spec.ofNat_inj_of_lt hctr hjlt h3
    subst hcj
    obtain ⟨hsome, hacc⟩ := key t hk
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hsome
    obtain ⟨hoctr, -⟩ := hacc a ha
    obtain ⟨ys, o⟩ := t
    have ho : o = some a := ha
    subst ho
    by_cases hlt : ctr < ys.length
    · -- a rejected try does not decode
      have hyv : y = ys[ctr] := by
        rw [hyj]
        exact List.getElem_append_left hlt
      have hrej : ¬ Spec.LayerAccept (Spec.layer ⟨i, hi⟩) y := by
        rw [hyv]
        exact hshape.rejected _ (List.getElem_mem hlt)
      apply hrej
      rw [← hQ]
      exact accept_of_decode (I := ⟨i, hi⟩) hx
    · -- the accepted try is the honest accepted input
      have hceq : ctr = ys.length := by
        simp [answers] at hj
        omega
      exact hne (Prod.ext (hceq.trans hoctr.symm) rfl)
  · -- a fresh answer: it was tested against the honest accepted answer
    have hko := hprobe y ko hf
    subst hko
    obtain ⟨t, hk, hta⟩ := h.tested_ne hflag hf
    obtain ⟨hsome, hacc⟩ := key t hk
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hsome
    obtain ⟨-, hans⟩ := hacc a ha
    apply hta a ha
    change y.extractLsb' 0 128 = a.extractLsb' 0 128
    rw [← hQ, ← hans]
    exact hpin

/-- **No flag, no `QEvent LayerMatch`.** Let `s` be a state of the layer-digest component as a run leaves it,
with the flag down, and `hash` a hash function that extends its table. Assume the routing discipline: every
stored search was run for the honest value of its key, and every logged fresh answer at an in-range ODIG frame
was tested against the addressed key with its honest value. Then no input `Q` of the table is a layer-digest
match in EXT's sense. -/
theorem no_qevent_layerMatch (hash : Hash) (sk : SecretKey) {s : LState}
    (h : LOrigin Spec.LAYER_CUTOFF s) (hflag : s.hit = false)
    (htable : ∀ q y, s.table q = some y → hash q = y) {Q : Query} (hasked : s.table Q ≠ none)
    (hsearch : ∀ (I : Fin Spec.LAYERS) (key : BitVec 40) (M : BitVec 128),
      s.done (I, key, M) ≠ none → M = (FS hash sk).msgH I.val key.toNat)
    (hprobe : ∀ (i q ctr : ℕ) (M' : BitVec 128), FRange (.odig i q ctr M' : FCall) → ∀ y ko,
      (frame Spec.frozen (.odig i q ctr M'), y, ko) ∈ s.fresh →
        ∃ hi : i < Spec.LAYERS, ko = some (⟨i, hi⟩, BitVec.ofNat 40 q, (FS hash sk).msgH i q)) :
    ¬ QEvent (FS hash sk).LayerMatch Q := by
  rintro ⟨c, hr, rfl, hLM⟩
  cases c
  case odig i q ctr M' =>
    obtain ⟨hi, hframe, hq, hc⟩ := frame_odig hr
    have hq40 : (BitVec.ofNat 40 q).toNat = q :=
      Spec.toNat_ofNat_of_lt (lt_trans hq (by decide))
    have hctr : ctr < 2 ^ 64 := by
      rw [← Spec.layer_cutoff_eq ⟨i, hi⟩] at hc
      exact lt_trans hc (by decide)
    rw [hframe] at hasked
    refine no_layerMatch hash sk h hflag htable hi hctr hasked (fun M hM => ?_) (fun y ko hf => ?_) hLM
    · have := hsearch ⟨i, hi⟩ (BitVec.ofNat 40 q) M hM
      rwa [hq40] at this
    · rw [← hframe] at hf
      obtain ⟨hi', hko⟩ := hprobe i q ctr M' hr y ko hf
      exact hko
  all_goals exact False.elim hLM

end ShrincsGolfCandidate.BigRung.Sec.LayerMatch

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerMatch.eval_searchProgram
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerMatch.eval_layer_search
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerMatch.honest_search
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerMatch.no_layerMatch
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerMatch.no_qevent_layerMatch
