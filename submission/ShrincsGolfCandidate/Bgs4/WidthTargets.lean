import ShrincsGolfCandidate.Bgs4.WidthWotsPatch

namespace ShrincsGolfCandidate.Bgs4.WidthTargets
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame WidthWotsPatch
open scoped ENNReal

def relax {l : Nat} (v : filteredValidWots l) : ValidWots l := ⟨v.1,v.2.1⟩

noncomputable def sample (l : Nat) : ProbComp (ValidWots l) := relax <$> filteredSampleValidWots l

@[simp] theorem failure (l : Nat) : Pr[⊥ | sample l] = 0 := by simp [sample]

theorem supported {l : Nat} {v : ValidWots l} (hv : v ∈ support (sample l)) :
    WidthBook.valid l v.1 := by
  have hm : v ∈ relax '' support (filteredSampleValidWots l) := by simpa [sample] using hv
  obtain ⟨u,_,rfl⟩ := hm
  exact u.2

def patch (w : WotsLeaf) (M : Nat) (raw : Fin M → BitVec 256) (v : ValidWots w.l.val) :=
  if h : WidthBook.valid w.l.val v.1 then filteredPatchWotsPrefix w M raw ⟨v.1,h⟩ else fun _ => 0

@[simp] theorem patch_relax (w : WotsLeaf) (M : Nat) (raw : Fin M → BitVec 256)
    (v : filteredValidWots w.l.val) :
    patch w M raw (relax v) = filteredPatchWotsPrefix w M raw v := by
  simp [patch,relax,v.2]

theorem patch_law (w : WotsLeaf) (M : Nat) :
    𝒮[sampleVec M >>= fun raw => sample w.l.val >>= fun v => pure (patch w M raw v)] =
        𝒮[sampleVec M] := by
  simp only [sample,bind_map_left,patch_relax]
  exact filteredPatchWotsPrefix_law w M

end ShrincsGolfCandidate.Bgs4.WidthTargets
