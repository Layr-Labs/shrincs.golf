import ShrincsGolfCandidate.S2795.RedProjEager
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Eager
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Cost (runO)
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
theorem ehqFresh_setOB (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) (b : Bool) :
    ehqFresh V r m { c with otherBad := b } =
      ((ehqFresh V r m c).1, { (ehqFresh V r m c).2 with otherBad := b }) := by
  rcases c with ⟨cache, mst, sd, bp, tg, er, ob⟩
  unfold ehqFresh
  dsimp only
  cases cache (r, m) with
  | some a => rfl
  | none => cases V (r, m) <;> rfl
theorem ehqLookup_setOB (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) (b : Bool) :
    ehqLookup V r m { c with otherBad := b } =
      ((ehqLookup V r m c).1, { (ehqLookup V r m c).2 with otherBad := b }) := by
  rcases c with ⟨cache, mst, sd, bp, tg, er, ob⟩
  have hF := ehqFresh_setOB V r m ⟨cache, mst, sd, bp, tg, er, ob⟩ b
  unfold ehqLookup
  dsimp only at hF ⊢
  cases mst m with
  | hidden x =>
    dsimp only
    split_ifs
    · cases V (x, m) <;> rfl
    · exact hF
  | earlyHit x g k =>
    dsimp only
    split_ifs
    · rfl
    · exact hF
  | signedFresh x g =>
    dsimp only
    split_ifs
    · rfl
    · exact hF
  | signedEarly x g k =>
    dsimp only
    split_ifs
    · rfl
    · exact hF
  | untouched => exact hF
  | noHon => exact hF
theorem esignLookup_setOB (V : G × Msg → Option D) (m : Msg) (c : Core G Msg D) (b : Bool) :
    esignLookup V m { c with otherBad := b } =
      ((esignLookup V m c).1, { (esignLookup V m c).2 with otherBad := b }) := by
  rcases c with ⟨cache, mst, sd, bp, tg, er, ob⟩
  unfold esignLookup
  dsimp only
  cases mst m with
  | hidden x => dsimp only; cases V (x, m) <;> rfl
  | _ => rfl
structure TInv (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D) : Prop where
  cache : ∀ p a, c.cache p = some a → a = V p
  dig : ∀ m x g, (c.mst m).hon = some x → (c.mst m).dig = some g → V (x, m) = some g
  untouched : ∀ m r, c.mst m = .untouched → c.cache (r, m) = none
  tagged : ∀ p g, c.cache p = some (some g) → (p.1, p.2, g) ∈ c.tag3
  early : ∀ m x g k, c.mst m = .earlyHit x g k → (x, m, g) ∈ c.early
  hon : ∀ m, c.mst m ≠ .untouched → (c.mst m).hon = (ewalk P m (r0t m) V P.T 0 (fun _ => none)).1
  sd : ∀ m x g, (c.mst m = .signedFresh x g ∨ ∃ k, c.mst m = .signedEarly x g k) → g ∈ c.sd
def IsSignedAt (c : Core G Msg D) (m : Msg) (x : G) : Prop :=
  ∃ g, c.mst m = .signedFresh x g ∨ ∃ k, c.mst m = .signedEarly x g k
structure Grow (c c' : Core G Msg D) : Prop where
  seen : ∀ e ∈ advSeen c, e ∈ advSeen c'
  signed : ∀ m x, IsSignedAt c m x → IsSignedAt c' m x
  sd : ∀ y ∈ c.sd, y ∈ c'.sd
theorem Grow.refl (c : Core G Msg D) : Grow c c := ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩
theorem Grow.trans {c1 c2 c3 : Core G Msg D} (h1 : Grow c1 c2) (h2 : Grow c2 c3) : Grow c1 c3 :=
  ⟨fun e h => h2.seen e (h1.seen e h), fun m x h => h2.signed m x (h1.signed m x h), fun y h => h2.sd y (h1.sd y h)⟩
end ShrincsGolfCandidate.S2795.Eager
