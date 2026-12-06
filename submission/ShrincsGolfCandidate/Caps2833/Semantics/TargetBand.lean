import Mathlib.Tactic

set_option Elab.async false
namespace F5Caps2833.TargetBand
set_option autoImplicit false
set_option maxHeartbeats 1500000

def accepts (M b C y : Nat) := b ≤ y%M ∧ y%M < b+C
instance (M b C y : Nat) : Decidable (accepts M b C y) := by unfold accepts;infer_instance
abbrev Slice (R M b C : Nat) := {y : Fin R // accepts M b C y.val}

theorem projected_words (A n high low : Nat) (hl : low < A) :
    (high*A+low) % (n*A) = (high%n)*A+low := by
  by_cases hn : n=0
  · simp [hn]
  have ha : 0<A := by omega
  have rem : (high%n)*A+low < n*A := by
    calc
      _ < (high%n+1)*A := by rw [Nat.add_mul];omega
      _ ≤ n*A := Nat.mul_le_mul_right _ (Nat.mod_lt high (by omega))
  have eq : high*A+low = (high/n)*(n*A)+((high%n)*A+low) := by
    calc
      _ = ((high/n)*n+high%n)*A+low := by rw [Nat.mul_comm (high/n) n,Nat.div_add_mod]
      _ = _ := by ring
  rw [eq,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt rem]

def lift {R M b C : Nat} (hm : 0<M) (hc : b+C≤M) (p : Fin (R/M) × Fin C) :
    Slice R M b C := by
  let i := p.1.val*M+(b+p.2.val)
  have hlo : b+p.2.val<M := by have:=p.2.isLt;omega
  have hi : i<R := calc
    _ < (p.1.val+1)*M := by dsimp [i];rw [Nat.add_mul];omega
    _ ≤ (R/M)*M := Nat.mul_le_mul_right _ p.1.isLt
    _ ≤ R := Nat.div_mul_le_self R M
  refine ⟨⟨i,hi⟩,?_⟩
  have hres : i%M = b+p.2.val := by simp [i,Nat.add_mod,Nat.mod_eq_of_lt hlo]
  unfold accepts;rw [hres];have := p.2.isLt;omega

def peel {R M b C : Nat} (hm : 0<M) (y : Slice R M b C) : Fin (R/M+1) × Fin C := by
  have hy := y.val.isLt
  have lo : b ≤ y.val.val%M := y.property.1
  have hi : y.val.val%M < b+C := y.property.2
  exact (⟨y.val.val/M,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hy))⟩,
         ⟨y.val.val%M-b,by omega⟩)

theorem lift_inj {R M b C : Nat} (hm : 0<M) (hc : b+C≤M) :
    Function.Injective (lift (R:=R) hm hc) := by
  intro p q eq
  have e : p.1.val*M+(b+p.2.val) = q.1.val*M+(b+q.2.val) := congrArg (fun z=>z.val.val) eq
  have hp := p.2.isLt;have hq:=q.2.isLt
  have rp : b+p.2.val < M := by omega
  have rq : b+q.2.val < M := by omega
  have second := congrArg (·%M) e
  simp [Nat.add_mod,Nat.mod_eq_of_lt rp,Nat.mod_eq_of_lt rq] at second
  have a : p.1.val*M=q.1.val*M := by omega
  have he : p.1.val=q.1.val := Nat.eq_of_mul_eq_mul_right hm a
  exact Prod.ext (Fin.ext he) (Fin.ext (by omega))

theorem peel_inj {R M b C : Nat} (hm : 0<M) :
    Function.Injective (peel (R:=R) (b:=b) (C:=C) hm) := by
  intro u v eq
  have p := congrArg (fun z => z.1.val) eq
  have q := congrArg (fun z => z.2.val) eq
  change u.val.val/M=v.val.val/M at p
  change u.val.val%M-b=v.val.val%M-b at q
  have a := u.property.1;have c:=v.property.1
  have rem : u.val.val%M=v.val.val%M := by omega
  apply Subtype.ext;apply Fin.ext
  rw [←Nat.div_add_mod u.val.val M,←Nat.div_add_mod v.val.val M,p,rem]

/-- Every fixed carry target has the same full-copy lower bound, even if a publicly
observed sibling determines it. A fresh uniform raw challenge is the probabilistic premise. -/
theorem counts {R M b C : Nat} (hm : 0<M) (hc : b+C≤M) :
    (R/M)*C ≤ Fintype.card (Slice R M b C) ∧ Fintype.card (Slice R M b C) ≤ (R/M+1)*C := by
  constructor
  · simpa using Fintype.card_le_of_injective (lift (R:=R) hm hc) (lift_inj hm hc)
  · simpa using Fintype.card_le_of_injective (peel (R:=R) (b:=b) (C:=C) hm) (peel_inj hm)

theorem fixed_target {M C D t : Nat} (capacity : D*C<M) (ht : t<D) :
    1+t*C+C ≤ M := by
  have h : (t+1)*C ≤ D*C := Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul] at h;omega

theorem decoder_canonical {C : Nat} (hc : 0<C) (t : Nat) (r : Fin C) :
   ((1+t*C+r.val-1)/C,(1+t*C+r.val-1)%C) = (t,r.val) := by
  have eq : 1+t*C+r.val-1=t*C+r.val := by omega
  rw [eq,Nat.mul_comm t C,Nat.mul_add_div hc,Nat.div_eq_of_lt r.isLt];simp [Nat.add_mod,Nat.mod_eq_of_lt r.isLt]

#print axioms counts
#print axioms projected_words
#print axioms decoder_canonical
end F5Caps2833.TargetBand
