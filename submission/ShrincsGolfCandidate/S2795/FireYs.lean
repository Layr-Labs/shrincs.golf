import ShrincsGolfCandidate.S2795.FireY
import ShrincsGolfCandidate.S2795.FireF4
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
variable {ι : Type*} {U : Nat} {t : Choice}
theorem L16 (r : Nat) : 2 ^ roundL r ≤ 16 := Nat.pow_le_pow_right (by decide) (roundL_le r).2
theorem St.next {c e0 e1 m B : Nat} {H : ι → Choice} (h : St U t c e0 e1 H) (hc : c = 16 * m + B) (hB : B < 16) (hm : m < 14)
    (ho : known U (Set.range H) (m + 1) B → opened U (Set.range H) (m + 1) B) : St U t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos ⟨by have := hp.1; omega, hp.2⟩]; exact h3
    · rw [if_neg hp] at h3
      split_ifs with hp'
      · have : 16 * r + x = c := by
          by_contra h5; exact hp ⟨by have := hp'.1; omega, hp'.2⟩
        obtain rfl : r = m := by omega
        obtain rfl : x = B := by omega
        exact ho h3
      · exact h3
theorem St.prev {c c' e0 e1 e0' e1' : Nat} {H : ι → Choice} (hc : c ≤ c') (h0 : e0 ≤ e0') (h1 : e1 ≤ e1') (h : St U t c' e0' e1' H) : St U t c e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h2 | h2 | ⟨h2, h3⟩
  · exact .inl h2
  · exact .inr (.inl h2)
  · refine .inr (.inr ⟨fun ha => h2 (by unfold ao at *; omega), fun x hx hb => .inr ?_⟩)
    have h4 := (h3 x hx hb).resolve_left id
    by_cases a : pr c' r x
    · rw [if_pos a] at h4
      split_ifs
      · exact h4
      · exact opened_known (by omega) h4
    · rw [if_neg a] at h4
      rw [if_neg fun b => a ⟨by have := b.1; omega, b.2⟩]
      exact h4
end ShrincsGolfCandidate.S2795.Fire
