-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Lucas primality test for the kernel (`RedFieldLucas.lean`)

Every modular power is one closed `Nat` fact.
-/

namespace ShrincsGolfCandidate.S2795.Red

/-- `acc * b ^ e` modulo `m`, for `e < 2 ^ fuel`. -/
def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => powModGo m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powModGo_cast (m : Nat) : ∀ f b e acc : Nat, e < 2 ^ f → (powModGo m f b e acc : ZMod m) = acc * (b : ZMod m) ^ e
  | 0, b, e, acc, h => by obtain rfl : e = 0 := by simpa using h
                          simp [powModGo]
  | f + 1, b, e, acc, h => by
    rw [powModGo, powModGo_cast m f _ _ _ (by rw [pow_succ] at h; omega)]
    have e2 : (b : ZMod m) ^ e = (b : ZMod m) ^ (e % 2) * ((b : ZMod m) * b) ^ (e / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e2, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

/-- Lucas test of `p` with witness `a`; `qs` are the prime factors of `p - 1`, with multiplicity. -/
def lucasOk (p a : Nat) (qs : List Nat) : Bool :=
  decide (1 < p) && decide (qs.prod = p - 1) && decide (p - 1 < 2 ^ 130) && decide (powModGo p 130 a (p - 1) 1 % p = 1) &&
    qs.all fun q => decide (powModGo p 130 a ((p - 1) / q) 1 % p ≠ 1)

theorem prime_of_lucasOk {p a : Nat} {qs : List Nat} (hq : ∀ q ∈ qs, q.Prime) (h : lucasOk p a qs = true) : p.Prime := by
  simp only [lucasOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hp⟩, hb⟩, h3⟩, h4⟩ := h
  have one : ∀ e, e < 2 ^ 130 → (powModGo p 130 a e 1 % p = 1 ↔ (a : ZMod p) ^ e = 1) := fun e he => by
    have := powModGo_cast p 130 a e 1 he
    rw [Nat.cast_one, one_mul] at this
    rw [← this, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1]
  refine lucas_primality p (a : ZMod p) ((one _ hb).1 h3) fun q hqp hqd => ?_
  rw [← hp] at hqd
  obtain ⟨r, hr, hd⟩ := (Nat.Prime.prime hqp).dvd_prod_iff.1 hqd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hqp (hq r hr)).1 hd
  exact fun hc => h4 q hr ((one _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).2 hc)

end ShrincsGolfCandidate.S2795.Red
