-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedSignRun
import ShrincsGolfCandidate.S2795.RedBillLaw

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

section
variable (v : CircuitVals)

end

section
variable {sd : List GoodDigest} {sw : Words} {g : GoodDigest} {x : Fin 4 → Nat × List Nat}

end

def CWords.words (W : CWords) : Words := fun w => (W w).map Prod.snd

open Classical in
noncomputable def signedWords (T : Words) (sd : List GoodDigest) : Words := fun w => if ∃ g ∈ sd, w = wotsLeafAt w.l g.pos then T w else none

theorem signedWords_at {T : Words} {sd : List GoodDigest} {g : GoodDigest} (hg : g ∈ sd) (l : Fin 4) :
    signedWords T sd (wotsLeafAt l g.pos) = T (wotsLeafAt l g.pos) := if_pos ⟨g, hg, rfl⟩
theorem signedWords_some {T : Words} {sd : List GoodDigest} {w : WotsLeaf} {ds : List Nat} (h : signedWords T sd w = some ds) :
    T w = some ds ∧ ∃ g ∈ sd, w = wotsLeafAt w.l g.pos := by
  unfold signedWords at h
  split_ifs at h with hg
  exact ⟨h, hg⟩
theorem signedWords_mono {T : Words} {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd') (w : WotsLeaf) (ds : List Nat) (h : signedWords T sd w = some ds) :
    signedWords T sd' w = some ds := by
  obtain ⟨e, g, hg, hw⟩ := signedWords_some h
  exact (if_pos ⟨g, hd g hg, hw⟩).trans e

def TabOk (T : Words) : Prop := ∀ w ds, T w = some ds → WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX

theorem skipOk_signed {T : Words} (hT : TabOk T) (sd : List GoodDigest) : SkipOk (signedWords T sd) := fun w ds h => hT w ds (signedWords_some h).1

theorem consistent_signed {T : Words} (hT : TabOk T) {sd : List GoodDigest} (hs : ∀ g ∈ sd, ∀ l, (T (wotsLeafAt l g.pos)).isSome) :
    SignedConsistent sd (signedWords T sd) where
  ofDigest g hg l := by rw [signedWords_at hg]; exact hs g hg l
  toDigest w hw := by obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw; exact (signedWords_some e).2
  valid w ds h := (hT w ds (signedWords_some h).1).1

theorem tabOk_leafWord (h : Hash) (v : CircuitVals) : TabOk (CWords.words (leafWord h v)) := fun w ds e => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (leafWord_spec hx).2.2

def signedAt (h : Hash) (v : CircuitVals) (sk : SecretKey) (msg : Message) : Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat)) :=
  signRun (trialDigest h v (saltOf h sk msg) msg) (leafWord h v) M_FTS 0 0 [] []

end ShrincsGolfCandidate.S2795.Red
