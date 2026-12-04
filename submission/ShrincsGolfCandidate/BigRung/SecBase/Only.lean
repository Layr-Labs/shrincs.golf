import VCVio.OracleComp.SimSemantics.SimulateQ
import VCVio.OracleComp.Constructions.SampleableType
/- `Only P p`: every query on every branch of `p` satisfies `P`. The generic head of the reference module
`ShrincsSecurityTrustedFamilies` (lines 14-32), whose tail is about the reference scheme; its helper
lemmas are made public here. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.Only
open OracleComp OracleSpec

variable {I J α β : Type} {s : OracleSpec I} {t : OracleSpec J}

def Only (P : I → Prop) (p : OracleComp s α) : Prop := OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ v, next v) p

theorem ret (P : I → Prop) (a : α) : Only (s:=s) P (pure a) := trivial
theorem qry (P : I → Prop) (q : I) (ok : P q) : Only P (query (spec:=s) q : OracleComp s _) := ⟨ok,fun _ => trivial⟩
theorem bind {P : I → Prop} {p : OracleComp s α} {k : α → OracleComp s β} (hp : Only P p) (hk : ∀ v, Only P (k v)) : Only P (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simpa using hk _
  | query_bind q k' ih => rw [bind_assoc]; exact ⟨hp.1,fun v => ih v (hp.2 v)⟩
theorem vec {P : I → Prop} {n : Nat} (f : Fin n → OracleComp s α) (h : ∀ i, Only P (f i)) : Only P (Vector.ofFnM f) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; apply ret
  | succ n ih => rw [Vector.ofFnM_succ]; exact bind (ih _ (fun i => h i.castSucc)) (fun _ => bind (h _) (fun _ => ret _ _))
theorem translate {P : I → Prop} {Q : J → Prop} (h : QueryImpl s (OracleComp t)) (p : OracleComp s α)
    (ok : ∀ i, P i → Only Q (h i)) (hp : Only P p) : Only Q (simulateQ h p) := by
  induction p using OracleComp.inductionOn with
  | pure v => simp [Only]
  | query_bind q k ih => rw [simulateQ_query_bind]; exact bind (ok q hp.1) (fun v => ih v (hp.2 v))

end ShrincsGolfCandidate.BigRung.SecBase.Only
