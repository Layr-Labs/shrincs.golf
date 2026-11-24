import ShrincsGolfCandidate.ShrincsSecurityBlindHandler
/-! Characterize the labels a public query can expose. This applies on every branch, including branches following a silent test. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindDisclosure
open ShrincsGolf OracleComp ShrincsSecurityHashSites ShrincsSecurityBlindHandler ShrincsSecurityBlindPayload
open ShrincsSecurityCircuitLabels (Half)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def Within (allowed : Source → Prop) (st : State) : Prop := ∀ u, st.seen u ≠ none → allowed u

theorem parents {seen : Seen} {ps : List Source} {xs : List Node} (h : inspect seen ps xs = .known) :
    ∀ u ∈ ps, seen u ≠ none := by
  induction ps generalizing xs with
  | nil => simp
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases hw : seen w with
      | none => simp [inspect,hw] at h
      | some y =>
        by_cases hy : y = x
        · simp only [inspect,hw,hy,if_true] at h
          intro u hu
          rcases List.mem_cons.mp hu with rfl | ht
          · simp [hw]
          · exact ih h u ht
        · simp [inspect,hw,hy] at h

theorem disclose_seen {allowed : Source → Prop} {u : Source} {st : State} (h : Within allowed st) (hu : allowed u) :
    ∀ z ∈ support (disclose u st), Within allowed z.2 := by
  intro z hz
  rw [disclose,mem_support_bind_iff] at hz
  obtain ⟨v,_,hv⟩ := hz
  rw [mem_support_pure_iff] at hv; subst z
  intro w hw
  by_cases e : w = u
  · exact e ▸ hu
  · apply h w
    simpa only [Function.update_of_ne e] using hw

theorem residual_seen (v : Option Site) (q : Query) (st : State) :
    ∀ z ∈ support (residual v q st), z.2.seen = st.seen := by
  cases hc : st.cache q with
  | some y => simp [ShrincsSecurityBlindHandler.residual,hc]
  | none =>
    simp only [ShrincsSecurityBlindHandler.residual,hc]
    intro z hz
    cases v <;> rw [mem_support_bind_iff] at hz <;> obtain ⟨a,_,ha⟩ := hz <;>
      rw [mem_support_pure_iff] at ha <;> subst z <;> rfl

theorem request_seen {allowed : Source → Prop} (hi : Half) (q : Query) (st : State) (h : Within allowed st)
    (closed : ∀ v, (∀ u ∈ inputs v, allowed u) → allowed (.inr v)) :
    ∀ z ∈ support (request hi q st), Within allowed z.2 := by
  have residual' (v : Option Site) (z) (hz : z ∈ support (residual v q st)) : Within allowed z.2 := by
    intro u hu; rw [residual_seen v q st z hz] at hu; exact h u hu
  cases hf : frame q with
  | none => simpa only [request,hf] using residual' none
  | some pair =>
    obtain ⟨v,xs⟩ := pair
    simp only [request,hf]
    cases he : inspect (visible st) (inputs v) xs with
    | different => exact residual' (some v)
    | guess u x =>
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨_,_,ht⟩ := hz
      exact residual' (some v) z ht
    | known =>
      have hv : allowed (.inr v) := closed v fun u hu => h u fun hn => parents he u hu (by simp [visible,hn])
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨⟨y,s⟩,hs,ht⟩ := hz
      rw [mem_support_pure_iff] at ht; subst z
      exact disclose_seen h hv (y,s) hs

end ShrincsGolfCandidate.ShrincsSecurityBlindDisclosure
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindDisclosure.request_seen
