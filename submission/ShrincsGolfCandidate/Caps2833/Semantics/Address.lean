import Mathlib.Tactic

set_option Elab.async false
namespace F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 3000000
abbrev Position := Fin 318 × Fin 536870912

def flat (p : Position) := p.1.val*536870912+p.2.val
abbrev deep (p : Position) := p.1.val<124
def loc (p : Position) := (if deep p then p.1.val else p.1.val-62)*536870912+p.2.val

theorem size : Fintype.card Position = 170724950016 := by simp
theorem flat_bound (p : Position) : flat p < 170724950016 := by
  have:=p.1.isLt;have:=p.2.isLt;unfold flat;omega
theorem flat_injective : Function.Injective flat := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
  simp only [flat] at h
  have hac : a=c := by omega
  have hbd : b=d := by omega
  subst c;subst d;rfl

/-- Position before lower-layer traversal, with the original 8/9-bit top route selector. -/
theorem local_deep (p : Position) (hp : deep p) :
    loc p = flat p ∧ loc p < 66571993088 := by
  have a : p.1.val < 124 := hp;have b:=p.2.isLt
  simp [loc,flat,hp];omega
theorem local_short (p : Position) (hp : ¬ deep p) :
    flat p = loc p + 33285996544 ∧ 33285996544 ≤ loc p ∧ loc p < 137438953472 := by
  have a : ¬p.1.val < 124 := hp;have b:=p.2.isLt;have c:=p.1.isLt
  simp only [loc,flat,if_neg hp];omega

/-- Suffix consumed before the corresponding WOTS leaf, from bottom to top. -/
def stride (l : Fin 4) := match l.val with | 0 => 1 | 1 => 1024 | 2 => 1048576 | _ => 536870912
def heightSize (l : Fin 4) := if l.val=2 then 512 else 1024
def afterSize (l : Fin 4) := stride l * heightSize l
def flag (p : Position) (l : Fin 4) :=
 if deep p then (match l.val with | 0=>268435456 | 1=>262144 | _=>512)
 else (match l.val with | 0=>134217728 | 1=>131072 | _=>256)

/-- A site identifies one WOTS leaf. Below the top, low positions differing only below
this site represent the same subtree and first sibling. -/
def site (p : Position) (l : Fin 4) : Nat × Nat := (p.1.val,p.2.val / stride l)
/-- The shared top tree uses address zero and the complete top-leaf ordinal. -/
def physical (p : Position) (l : Fin 4) : Nat × Nat :=
 if l.val=3 then (0,p.1.val)
 else (flag p l + loc p / afterSize l, (loc p / stride l) % heightSize l)

theorem physical_site (p q : Position) (l : Fin 4) :
     physical p l = physical q l ↔ site p l = site q l := by
  have ab:=p.1.isLt;have cd:=q.1.isLt;have u:=p.2.isLt;have v:=q.2.isLt
  fin_cases l <;> by_cases hp : p.1.val<124 <;> by_cases hq : q.1.val<124 <;>
    simp [physical,site,stride,flag,loc,deep,afterSize,heightSize,hp,hq,Prod.mk.injEq] <;> omega

theorem separate_routes {p q : Position} (hp : deep p) (hq : ¬deep q) (l : Fin 4) :
    physical p l ≠ physical q l := by
  intro h;have eq := (Prod.ext_iff.mp ((physical_site p q l).mp h)).1
  change p.1.val=q.1.val at eq
  exact hq (by change q.1.val<124;rw [←eq];exact hp)

/-- The carry is an actual first-sibling coordinate, so coincident sites use the same
deterministic target even when their full H_MSG positions differ. -/
theorem shared_target {T : Type} (auth : Fin 4 → Nat × Nat → T)
    {p q : Position} {l : Fin 4} (eq : site p l=site q l) :
    auth l (physical p l) = auth l (physical q l) :=
  congrArg (auth l) ((physical_site p q l).mpr eq)

#print axioms flat_injective
#print axioms physical_site
#print axioms shared_target
end F5Caps2833.Address
