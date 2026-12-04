/-
EXT stream (extraction / classification). The frozen set: typed calls, their ranges, events on oracle
inputs, and the history of a signing oracle. The classification theorem about the frozen programs is in
`FrozenMain.lean`.

* `FCall`, `FSig`: the typed calls and the parsed signatures of the frozen set.
* `FRange c`: every address field of the typed call `c` is in the range of the specification
  (`Call.InRange`: `big/SPEC.md` section 2) and the counter of a digest call fits its field of the
  signature layout (`ctrRange`: `ctr_D < 2^25`, `ctr_i < 2^(b_i)`). On such calls the byte framing `frame`
  loses nothing: `SpecFrames.lean` gives the frame of each class in SPEC-A's constructors, which SPEC-A's
  parsers invert.
* `QEvent ev q`: **an event on an oracle input**: `q` is the frame of a typed call in `FRange` that
  satisfies the event `ev` of the scheme `FS hash sk` (`SpecInstance.lean`: every typed hash function is
  the truncated answer of `hash` on the frame).
* `returnedOf hash hist`: the parsed views of the signatures of a history; `digestsOf hash hist`: their
  accepted digests (`mem_digestsOf`).
* `decodeSig_ctr_lt`: the counters of a parsed signature fit their fields.
* `frozen_words`: at the frozen set the unranked words of an admissible digest are list forms of codewords.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecVerify
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecWellFormed

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-- The typed calls of the frozen set. -/
abbrev FCall : Type :=
  Call (shapeOf Spec.frozen) Spec.frozen.child (BitVec 129) (BitVec 128) Message (BitVec 128) ℕ ℕ

/-- The parsed signatures of the frozen set. -/
abbrev FSig : Type :=
  Sig (shapeOf Spec.frozen) Spec.frozen.child (BitVec 129) (BitVec 128) (BitVec 128) ℕ ℕ

/-- The counter of a digest call fits its field of the signature layout: `ctr_D < 2^(b_D)` for MDIG,
`ctr_i < 2^(b_i)` for the ODIG call of layer `i`. (No condition on the other classes.) -/
def ctrRange : FCall → Prop
  | .mdig ctr _ _ => ctr < 2 ^ Spec.frozen.dctrBits
  | .odig i _ ctr _ => ctr < 2 ^ (Spec.frozen.layer i).ctrBits
  | _ => True

/-- Every field of the typed call is in its range: the address fields in the ranges of `big/SPEC.md`
section 2, a digest counter in its field of the signature. -/
def FRange (c : FCall) : Prop := c.InRange ∧ ctrRange c

/-- **An event on an oracle input**: `q` is the frame of a typed call, every field in range, that
satisfies `ev`. -/
def QEvent (ev : FCall → Prop) (q : Query) : Prop :=
  ∃ c : FCall, FRange c ∧ frame Spec.frozen c = q ∧ ev c

/-- The views of the signatures of a history: what the classification calls the returned signatures. -/
def returnedOf (hash : Hash) (hist : List (Message × Bytes Spec.frozen.S)) : Set (Message × FSig) :=
  {x | ∃ e ∈ hist, ∃ p, Spec.decodeSig Spec.frozen e.2 = some p ∧ x = (e.1, frozenView hash e.1 p)}

/-- The accepted digests of the signatures of a history: the answers to their digest inputs. -/
def digestsOf (hash : Hash) (hist : List (Message × Bytes Spec.frozen.S)) : List (BitVec 256) :=
  hist.filterMap fun e =>
    (Spec.decodeSig Spec.frozen e.2).map fun p => hash (Spec.digestInput p.R e.1 p.dctr)

theorem mem_digestsOf (hash : Hash) (sk : SecretKey) (hist : List (Message × Bytes Spec.frozen.S))
    (d : BitVec 256) :
    d ∈ digestsOf hash hist ↔
      ∃ x ∈ returnedOf hash hist, (FS hash sk).mdig x.2.dctr x.2.R x.1 = d := by
  unfold digestsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hd⟩
    cases hp : Spec.decodeSig Spec.frozen e.2 with
    | none =>
      rw [hp] at hd
      exact absurd hd (by simp)
    | some p =>
      rw [hp] at hd
      exact ⟨(e.1, frozenView hash e.1 p), ⟨e, he, p, hp, rfl⟩, Option.some.inj hd⟩
  · rintro ⟨x, ⟨e, he, p, hp, rfl⟩, hd⟩
    exact ⟨e, he, by rw [hp]; exact congrArg some hd⟩

/-- The counters of a parsed signature fit their fields of the layout. -/
theorem decodeSig_ctr_lt {b : Bytes Spec.frozen.S} {p : Spec.SigParts}
    (h : Spec.decodeSig Spec.frozen b = some p) :
    p.dctr < 2 ^ Spec.frozen.dctrBits ∧ ∀ i, p.ctrs.getD i 0 < 2 ^ (Spec.frozen.layer i).ctrBits := by
  rw [Spec.decodeSig_bridge] at h
  rcases hu : Spec.unpack b with _ | s
  · rw [hu] at h
    exact absurd h (by simp)
  rw [hu] at h
  obtain rfl : Spec.partsOf s = p := Option.some.inj h
  constructor
  · show Spec.bitField s.tail 0 Spec.DIGEST_COUNTER_BITS < 2 ^ Spec.DIGEST_COUNTER_BITS
    exact BitVec.isLt _
  · intro i
    show (List.ofFn (Spec.layerCounter s)).getD i 0 < _
    by_cases hi : i < Spec.LAYERS
    · have h1 : (List.ofFn (Spec.layerCounter s)).getD i 0 = Spec.layerCounter s ⟨i, hi⟩ :=
        getD_ofFn_val (Spec.layerCounter s) ⟨i, hi⟩ 0
      have hl : Spec.frozen.layer i = Spec.ofLayer (Spec.layer ⟨i, hi⟩) := Spec.frozen_layer ⟨i, hi⟩
      rw [h1, hl]
      exact BitVec.isLt _
    · have h0 : (List.ofFn (Spec.layerCounter s)).getD i 0 = 0 := by
        rw [List.getD_eq_default]
        rw [List.length_ofFn]
        omega
      rw [h0]
      exact Nat.two_pow_pos _

/-- The ranks of an admissible digest are below the number of codewords. -/
theorem parseDigest_rank_lt (G : Spec.Gen) (d : BitVec 256) (f : Spec.Gen.DigestFields)
    (h : G.parseDigest d = some f) (t : ℕ) (ht : t < G.kt) : f.ranks.getD t 0 < G.ncode := by
  unfold Spec.Gen.parseDigest at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Spec.getD_map_range _ _ _ _ ht]
    exact hc.2 t (List.mem_range.mpr ht)
  · exact absurd h (by simp)

/-- At the frozen set the unranked words of an admissible digest are list forms of the codewords that
`frozenConv` returns (V2, with `Spec.unrankCodeword_bridge`). -/
theorem frozen_words (d : BitVec 256) (f : Spec.Gen.DigestFields)
    (h : Spec.frozen.parseDigest d = some f) (t : ℕ) (ht : t < Spec.frozen.kt) :
    Spec.frozen.unrankCodeword (f.ranks.getD t 0) =
      listForm (frozenConv (Spec.frozen.unrankCodeword (f.ranks.getD t 0))) := by
  have hlt : f.ranks.getD t 0 < Spec.CODEWORDS := by
    have h1 := parseDigest_rank_lt Spec.frozen d f h t ht
    have h2 : Spec.frozen.ncode = Spec.CODEWORDS := Spec.frozen_ncode.2.2.2
    omega
  exact (frozenConv_unrank _ hlt).2.symm

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge
