import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRouting

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyInv

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung Spec BlindRates AssemblyGame LayerDigest

set_option backward.isDefEq.respectTransparency false

def freshTarget (g : GTable) (q : Query) (ko : Option LKey) : Prop :=
  ∀ f, parseOdig q = some f → f.2.1.toNat < 2 ^ keyBits f.1 →
    ko = some (f.1, f.2.1, low .w128 (g (rootSite f.1 f.2.1)))

def targets (g : GTable) (ls : LState) : Prop :=
  (∀ k, ls.done k ≠ none → keyOK g k) ∧
  (∀ q y ko, (q, y, ko) ∈ ls.fresh → freshTarget g q ko)

theorem routedTarget (g : GTable) (q : Query) :
    (∀ k, target q (signedTarget g q) = some k → keyOK g k) ∧ freshTarget g q (target q (signedTarget g q)) := by
  constructor
  · intro k hk
    cases hp : parseOdig q with
    | none => simp [target, hp] at hk
    | some f =>
      by_cases hr : f.2.1.toNat < 2 ^ keyBits f.1
      · simp only [target, signedTarget, hp, hr, if_true, Option.some.injEq] at hk
        subst k
        exact ⟨hr, rfl⟩
      · simp [target, signedTarget, hp, hr] at hk
  · intro f hp hr
    simp [target, signedTarget, hp, hr]

theorem ensureTargets {g : GTable} (k : LKey) (hk : keyOK g k) (s : LState) (hs : targets g s) :
    ∀ z ∈ support (ensure nL k s), targets g z.2 := by
  intro z hz
  rcases ensure_support hz with ⟨_, he⟩ | ⟨_, w, _, _, he⟩ <;> rw [he]
  · exact hs
  · refine ⟨?_, hs.2⟩
    intro key hkey
    by_cases heq : key = k
    · exact heq ▸ hk
    · exact hs.1 key (by simpa only [Function.update_of_ne heq] using hkey)

theorem answerTargets {g : GTable} (q : Query) (ko : Option (LKey × TapeSearch.Transcript))
    (hk : freshTarget g q (ko.map Prod.fst)) (s : LState) (hs : targets g s) :
    ∀ z ∈ support (LayerDigest.answer q ko s), targets g z.2 := by
  intro z hz
  rcases answer_support hz with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact hs
  · refine ⟨hs.1, ?_⟩
    intro other y key hmem
    rcases List.mem_cons.mp hmem with heq | hold
    · cases heq
      exact hk
    · exact hs.2 _ _ _ hold

theorem stepTargets {g : GTable} (op : LOp) (hl : legal g (fun _ => True) (.inl (.inr op)))
    (s : LState) (hs : targets g s) : ∀ z ∈ support ((LayerDigest.layer nL op).run s), targets g z.2 := by
  cases op with
  | request k => exact ensureTargets k hl s hs
  | probe q val =>
    obtain ⟨_, rfl⟩ := hl
    obtain ⟨hkey, hfresh⟩ := routedTarget g q
    rw [layer_probe, probeStep]
    cases ht : target q (signedTarget g q) with
    | none => exact answerTargets (g := g) q none (by simpa [ht] using hfresh) _ hs
    | some k =>
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨v, hv, hfin⟩ := hz
      exact answerTargets (g := g) q (some (k, v.1)) (by simpa [ht] using hfresh) _
        (ensureTargets k (hkey k ht) s hs v hv) _ hfin

theorem targetsInv : AssemblyStatements.TargetsInv := by
  intro a Q t g w hw
  have hend := (runGuard (g := g) (allow := fun _ => True) (I := fun s => targets g s.1.2) (fun op s hs hl z hz => by
    rcases op with (op | op) | op
    · obtain ⟨_, _, rfl⟩ := siteView g op s z hz
      exact hs
    · obtain ⟨v, hv, rfl⟩ := layerView g op s z hz
      exact stepTargets op hl _ hs _ hv
    · obtain ⟨_, _, rfl⟩ := digestView g op s z hz
      exact hs) _ (guardMarkedProg (cutG a Q)) (st0 t)
      ⟨fun _ h => (h rfl).elim, fun _ _ _ h => (List.not_mem_nil h).elim⟩ w hw).2
  exact ⟨fun i key val => hend.1 (i, key, val), hend.2⟩

#print axioms targetsInv

end ShrincsGolfCandidate.BigRung.Sec.AssemblyInv
