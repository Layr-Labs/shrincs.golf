import ShrincsGolfCandidate.Sparse2928.Proof.NumericDP
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane

/-- Little-endian radix B encoding. No digit bounds needed for linearity. -/
def enc (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + B * enc B n (fun i => f (i+1))

theorem congr {n B : Nat} {f g : Nat → Nat} (h : ∀ i<n, f i = g i) :
    enc B n f = enc B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc]
    rw [h 0 (by omega), ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1)) (by intro i hi; apply h; omega)]

theorem zero (n B : Nat) : enc B n (fun _=>0) = 0 := by
  induction n <;> simp [enc, *]

theorem add (n B : Nat) (f g : Nat → Nat) :
    enc B n (fun i => f i+g i) = enc B n f + enc B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc]
    rw [ih (fun i=>f (i+1)) (fun i=>g (i+1)),Nat.mul_add]
    omega

theorem scale (n B a : Nat) (f : Nat → Nat) :
    enc B n (fun i => a*f i) = a * enc B n f := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc]
    rw [ih (fun i=>f (i+1)), Nat.mul_add]
    ac_rfl

theorem inject {B n : Nat} (hb : 0<B) {f g : Nat→Nat}
    (hf : ∀ i<n,f i<B) (hg : ∀ i<n,g i<B) (h : enc B n f=enc B n g) :
    ∀ i<n,f i=g i := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    change f 0+B*enc B n (fun i=>f (i+1)) = g 0+B*enc B n (fun i=>g (i+1)) at h
    have h0 := congrArg (·%B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega))] at h0
    have hs : enc B n (fun i=>f (i+1))=enc B n (fun i=>g (i+1)) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih (fun j hj=>hf (j+1) (by omega)) (fun j hj=>hg (j+1) (by omega)) hs i (by omega)

def dot : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n+1, w, f => dot n w f + w n * f n

theorem linear (n t B : Nat) (w : Nat→Nat) (f : Nat→Nat→Nat) :
    enc B n (fun i=>dot t w (fun j=>f j i)) = dot t w (fun j=>enc B n (f j)) := by
  induction t with
  | zero => simp [dot,zero]
  | succ t ih =>
    simp only [dot]
    rw [add n B _ _,scale n B (w t) (f t),ih]

/-- Validate every ceiling in a packed row using a single equality, plus bounded remainder digits. -/
theorem rounded {S B n : Nat} (hs : 0<S) (hb : 0<B) (x y rem : Nat→Nat)
    (hx : ∀ i<n,x i+(S-1)<B) (hy : ∀ i<n,S*y i+rem i<B)
    (hr : ∀ i<n,rem i<S)
    (h : enc B n x + (S-1)*enc B n (fun _=>1) =
      S * enc B n y + enc B n rem) :
    ∀ i<n, (x i+(S-1))/S=y i := by
  have a : enc B n (fun i=> x i+(S-1)) = enc B n (fun i=>S*y i+rem i) := by
    have hc := scale n B (S-1) (fun _=>1)
    simp only [Nat.mul_one] at hc
    simpa only [add, scale, hc] using h
  intro i hi
  have e := inject hb hx hy a i hi
  rw [e,Nat.mul_add_div hs,Nat.div_eq_of_lt (hr i hi),Nat.add_zero]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
