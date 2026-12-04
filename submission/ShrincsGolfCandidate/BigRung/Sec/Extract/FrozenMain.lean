/-
EXT stream (extraction / classification). **The classification theorem about the real frozen programs.**

`classification_frozen`: fix one hash function `hash` and one secret key `sk`. Let `hist` be a list of
(message, signature) pairs that `Spec.sign` returns under `hash` and `sk`, and let `(msg, sig)` be a pair
that `Spec.verify` accepts under `hash` with the public key that `Spec.keygen` outputs. Then `sig`
parses, its digest input is an oracle input of the verification, and one of five things holds:

* (B1) some oracle input of the verification is a second preimage: `QEvent (FS hash sk).SecondPreimage`;
* (B2) some chain-step input of the verification is on a hidden honest slot value:
  `QEvent ((FS hash sk).HiddenGuess (returnedOf hash hist))`;
* (B3) some layer-digest input of the verification is a layer-digest match:
  `QEvent (FS hash sk).LayerMatch`;
* (B4b) the verifier's digest input is not the digest input of a signature of `hist`, and its answer is
  `Covered` (the coverage stream's predicate on digests, the skeleton's `Covered`) by the accepted digests
  of `hist`;
* (d) `(msg, sig) ∈ hist`: the replay that strong unforgeability excludes.

The events (B1)-(B3) are stated on the oracle inputs that the verifier program asks
(`Spec.qtrace hash (Spec.verify ..)`): `QEvent ev q` says that `q` is the frame of a typed call with
every field in range (`FRange`) that satisfies the event; `SpecFrames.lean` gives that frame in SPEC-A's
constructors, which SPEC-A's parsers invert.

`winning_frozen` is the contrapositive form that the terminal step of the game uses (`big/HOPS.md` H8).

Proof: the abstract classification (`Scheme.classification`), the verify bridge V1 (`verify_accepts`,
`verify_qtrace`), V2 (`frozenConv_unrank`), V3 (`wellFormed_frozen`), H1 (`keygen_eq`), S1
(`sign_isHonest_frozen`), C1 (`canonical_frozen`), the ranges (`Scheme.trace_inRange`, `Scheme.trace_ctr`,
`decodeSig_ctr_lt`) and the coverage bridge K1 of the COVER stream (`Cover.covered_bridge`,
`Cover.frozenSelect_schemeOf`).
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecSign
import ShrincsGolfCandidate.BigRung.Sec.Cover.SpecSelect

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-- The parser of the frozen scheme is SPEC-A's (the coverage stream's `FrozenSelect`, from V2). -/
theorem frozenSelect_FS (hash : Hash) (sk : SecretKey) :
    Cover.FrozenSelect Cover.shapeOf_frozen_kt (FS hash sk) :=
  Cover.frozenSelect_schemeOf hash sk frozenConv _ frozenConv_listForm

/-- The signatures of a history of the signing oracle have honest views. -/
theorem returnedOf_honest (hash : Hash) (sk : SecretKey) (hist : List (Message × Bytes Spec.frozen.S))
    (hhist : ∀ e ∈ hist, Spec.eval hash (Spec.sign Spec.frozen sk e.1) = some e.2) :
    ∀ x ∈ returnedOf hash hist, (FS hash sk).IsHonest x.1 x.2 := by
  rintro x ⟨e, he, p₀, hp₀, rfl⟩
  obtain ⟨p₁, hp₁, hon⟩ := sign_isHonest_frozen hash sk e.1 e.2 (hhist e he)
  rw [hp₀] at hp₁
  obtain rfl := Option.some.inj hp₁
  exact hon

/-- **Classification of an accepting run of the frozen verifier program.** -/
theorem classification_frozen (hash : Hash) (sk : SecretKey)
    (hist : List (Message × Bytes Spec.frozen.S))
    (hhist : ∀ e ∈ hist, Spec.eval hash (Spec.sign Spec.frozen sk e.1) = some e.2)
    (msg : Message) (sig : Bytes Spec.frozen.S)
    (hacc : Spec.eval hash (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig)
      = true) :
    ∃ p, Spec.decodeSig Spec.frozen sig = some p ∧
      Spec.digestInput p.R msg p.dctr ∈ Spec.qtrace hash
        (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig) ∧
      ((∃ q ∈ Spec.qtrace hash
            (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig),
          QEvent (FS hash sk).SecondPreimage q) ∨
        (∃ q ∈ Spec.qtrace hash
            (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig),
          QEvent ((FS hash sk).HiddenGuess (returnedOf hash hist)) q) ∨
        (∃ q ∈ Spec.qtrace hash
            (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig),
          QEvent (FS hash sk).LayerMatch q) ∨
        ((∀ e ∈ hist, ∀ p', Spec.decodeSig Spec.frozen e.2 = some p' →
            Spec.digestInput p'.R e.1 p'.dctr ≠ Spec.digestInput p.R msg p.dctr) ∧
          Cover.Covered (digestsOf hash hist) (hash (Spec.digestInput p.R msg p.dctr))) ∨
        (msg, sig) ∈ hist) := by
  obtain ⟨p, f, hdec, hf, hlay⟩ := verify_accepts Spec.frozen hash sk frozenConv
    (octrOf Spec.frozen hash sk frozenConv) frozen_words hacc
  have Hk : Spec.eval hash (Spec.keygen Spec.frozen sk) = (FS hash sk).pk :=
    keygen_eq Spec.frozen hash sk frozenConv (octrOf Spec.frozen hash sk frozenConv) (by decide)
  have hsel : (FS hash sk).select ((FS hash sk).mdig (frozenView hash msg p).dctr
      (frozenView hash msg p).R msg) = some (selOfFields Spec.frozen frozenConv f) := by
    show (Spec.frozen.parseDigest (hash (Spec.digestInput p.R msg p.dctr))).map _ = _
    rw [hf]
    rfl
  have haccS : (FS hash sk).Accepts msg (frozenView hash msg p) :=
    ⟨_, hsel, by rw [← Hk]; exact hlay⟩
  have hret := returnedOf_honest hash sk hist hhist
  have hwf := wellFormed_frozen hash sk
  obtain ⟨hs, hj, hdg, -, -⟩ := child_facts
  have htr := verify_qtrace Spec.frozen hash sk frozenConv (octrOf Spec.frozen hash sk frozenConv)
    (pk := Spec.eval hash (Spec.keygen Spec.frozen sk)) hdec hf (frozen_words _ f hf)
  have hq : ∀ c ∈ (FS hash sk).trace msg (frozenView hash msg p), frame Spec.frozen c ∈
      Spec.qtrace hash (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig) := by
    intro c hc
    rw [htr]
    exact List.mem_map.2 ⟨c, hc, rfl⟩
  obtain ⟨hb1, hb2⟩ := decodeSig_ctr_lt hdec
  have hrange : ∀ c ∈ (FS hash sk).trace msg (frozenView hash msg p), FRange c := by
    intro c hc
    refine ⟨(FS hash sk).trace_inRange hwf msg _ c hc, ?_⟩
    have hctr := (FS hash sk).trace_ctr msg (frozenView hash msg p) c hc
    cases c with
    | mdig ctr R m =>
      have h1 : ctr = p.dctr := hctr
      show ctr < 2 ^ Spec.frozen.dctrBits
      rw [h1]
      exact hb1
    | odig i q ctr M =>
      have h1 : ctr = p.ctrs.getD i 0 := hctr
      show ctr < 2 ^ (Spec.frozen.layer i).ctrBits
      rw [h1]
      exact hb2 i
    | fstep _ _ _ _ _ _ => trivial
    | fgrp _ _ _ _ => trivial
    | fgstep _ _ _ _ _ => trivial
    | fpk _ _ _ => trivial
    | fnode _ _ _ _ _ => trivial
    | froot _ _ => trivial
    | ostep _ _ _ _ _ => trivial
    | opk _ _ _ => trivial
    | onode _ _ _ _ _ => trivial
  refine ⟨p, hdec, hq _ ((FS hash sk).mdig_mem_trace msg _), ?_⟩
  rcases (FS hash sk).classification (returnedOf hash hist) hs hj hdg hwf hret msg
      (frozenView hash msg p) haccS with
    ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨sel, hsel', hfresh, hcov⟩ | ⟨x, hx, hxm, sel, hsel', hsame⟩
  · exact Or.inl ⟨_, hq c hc, c, hrange c hc, rfl, h⟩
  · exact Or.inr (Or.inl ⟨_, hq c hc, c, hrange c hc, rfl, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, hq c hc, c, hrange c hc, rfl, h⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
    · intro e he p' hp' heq
      refine hfresh (e.1, frozenView hash e.1 p') ⟨e, he, p', hp', rfl⟩ ?_
      obtain ⟨h1, h2, h3⟩ := Spec.mdigQuery_injective heq
      have hc' : p'.dctr < 2 ^ 56 := lt_of_lt_of_le (decodeSig_ctr_lt hp').1 (by decide)
      have hc : p.dctr < 2 ^ 56 := lt_of_lt_of_le hb1 (by decide)
      have h1' : p'.dctr = p.dctr := Spec.ofNat_inj_of_lt hc' hc h1
      show (p'.dctr, p'.R, e.1) = (p.dctr, p.R, msg)
      rw [h1', h2, h3]
    · exact (Cover.covered_bridge Cover.shapeOf_frozen_a (frozenSelect_FS hash sk)
        (returnedOf hash hist) (digestsOf hash hist) (mem_digestsOf hash sk hist)
        (Cover.admissible_of_honest (frozenSelect_FS hash sk) (mem_digestsOf hash sk hist) hret)
        _).mp ⟨sel, hsel', hcov⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    obtain ⟨e, he, p₀, hp₀, rfl⟩ := hx
    rw [hsel] at hsel'
    obtain rfl := Option.some.inj hsel'
    have hm : e.1 = msg := hxm
    subst hm
    have hsig : sig = e.2 := canonical_frozen hash e.1 sig e.2 p p₀ f hdec hp₀ hf hsame
    rw [hsig]
    exact he

/-- **The form the terminal step of the game uses** (`big/HOPS.md` H8): a pair that the frozen verifier
accepts, that is not in the history, and whose verification asks no oracle input that is a second
preimage, a hidden guess or a layer-digest match, has a digest input that is not the digest input of a
signature of the history and whose answer is covered by the accepted digests of the history. -/
theorem winning_frozen (hash : Hash) (sk : SecretKey)
    (hist : List (Message × Bytes Spec.frozen.S))
    (hhist : ∀ e ∈ hist, Spec.eval hash (Spec.sign Spec.frozen sk e.1) = some e.2)
    (msg : Message) (sig : Bytes Spec.frozen.S)
    (hacc : Spec.eval hash (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig)
      = true)
    (hfresh : (msg, sig) ∉ hist)
    (hno : ∀ q ∈ Spec.qtrace hash
        (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig),
      ¬ QEvent (FS hash sk).SecondPreimage q ∧
      ¬ QEvent ((FS hash sk).HiddenGuess (returnedOf hash hist)) q ∧
      ¬ QEvent (FS hash sk).LayerMatch q) :
    ∃ p, Spec.decodeSig Spec.frozen sig = some p ∧
      Spec.digestInput p.R msg p.dctr ∈ Spec.qtrace hash
        (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig) ∧
      (∀ e ∈ hist, ∀ p', Spec.decodeSig Spec.frozen e.2 = some p' →
        Spec.digestInput p'.R e.1 p'.dctr ≠ Spec.digestInput p.R msg p.dctr) ∧
      Cover.Covered (digestsOf hash hist) (hash (Spec.digestInput p.R msg p.dctr)) := by
  obtain ⟨p, hdec, hmem, h⟩ := classification_frozen hash sk hist hhist msg sig hacc
  rcases h with ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨h1, h2⟩ | h
  · exact absurd h (hno q hq).1
  · exact absurd h (hno q hq).2.1
  · exact absurd h (hno q hq).2.2
  · exact ⟨p, hdec, hmem, h1, h2⟩
  · exact absurd h hfresh

/-- **A covered digest has a history digest in its instance** (for the orphan rows of the terminal step,
`big/HOPS.md` H8): nothing is derivable from the empty set, so the child that `d` selects in tree 0 was
used by a digest of the history with the same instance index. -/
theorem covered_nonempty_digest {hist : List (BitVec 256)} {d : BitVec 256}
    (hadm : ∀ e ∈ hist, Spec.Admissible e) (h : Cover.Covered hist d) :
    ∃ e ∈ hist, Spec.digestIndex e = Spec.digestIndex d := by
  obtain ⟨hd, hder⟩ := (Cover.covered_iff hadm).mp h
  have h0 := hder ⟨0, by decide⟩
  rw [← Cover.derivableFrom_iff] at h0
  obtain ⟨w, hw⟩ := ChildClosure.DerivableFrom.nonempty (by decide) h0
  obtain ⟨e, he, -⟩ := List.mem_map.1 hw
  have he' := List.mem_filter.1 he
  exact ⟨e, he'.1, (of_decide_eq_true he'.2).1⟩

/-- The accepted digests of a history of the signing oracle are admissible. -/
theorem digestsOf_admissible (hash : Hash) (sk : SecretKey) (hist : List (Message × Bytes Spec.frozen.S))
    (hhist : ∀ e ∈ hist, Spec.eval hash (Spec.sign Spec.frozen sk e.1) = some e.2) :
    ∀ d ∈ digestsOf hash hist, Spec.Admissible d :=
  Cover.admissible_of_honest (frozenSelect_FS hash sk) (mem_digestsOf hash sk hist)
    (returnedOf_honest hash sk hist hhist)

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.covered_nonempty_digest
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.classification_frozen
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.winning_frozen
