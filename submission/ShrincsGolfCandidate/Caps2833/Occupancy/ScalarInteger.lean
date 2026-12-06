import ShrincsGolfCandidate.Caps2833.Occupancy.CertifiedInputs
import ShrincsGolfCandidate.Caps2833.Occupancy.FastTransport

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid.Table
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

def isum (f:Nat→ℤ):Nat→ℤ
| 0=>0
| n+1=>isum f n+f n
private theorem isum_fin (f:Nat→ℤ) (n:Nat):isum f n=∑i:Fin n,f i.val:=by
 rw [Fin.sum_univ_eq_sum_range];induction n with
 | zero=>simp [isum]
 | succ n ih=>rw [isum,ih,Finset.sum_range_succ]

def ordinaryNum (table:Nat→Nat→Nat→Nat) (v o u:Nat):ℤ:=
 isum (fun m=>sgn m * ((table m o v:Nat):ℤ) * (crossing m u:ℤ)) 16
def guardNum (n:Nat) (table:Nat→Nat→Nat→Nat) (v o:Nat):ℤ:=
 isum (fun m=>sgn m * ((table m o v:Nat):ℤ)) n

theorem ordinary_num (tab:Nat→Nat→Nat→Nat) (v o u:Nat) (hu:u<25):
 (∑s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(tab (maskOfFinset4 s) o v:ℤ)*((pCrossL4DP (maskOfFinset4 s) 24).getD u 0:ℤ))=ordinaryNum tab v o u:=by
 have E:=enum4 (fun k=>(tab k o v:ℤ)*(crossing k u:ℤ))
 unfold ordinaryNum;rw [isum_fin]
 simp_rw [mul_assoc]
 rw [←E];apply Finset.sum_congr rfl;intro s _
 rw [show crossing (maskOfFinset4 s) u=(pCrossL4DP (maskOfFinset4 s) 24).getD u 0 from cross_ok ⟨_,maskOfFinset4_lt _⟩ ⟨_,hu⟩]
theorem guard4_num (tab:Nat→Nat→Nat→Nat) (v o:Nat):
 (∑s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card*(tab (maskOfFinset4 s) o v:ℤ))=guardNum 16 tab v o:=by rw [guardNum,isum_fin];exact enum4 (fun k=>(tab k o v:ℤ))
theorem guard5_num (tab:Nat→Nat→Nat→Nat) (v o:Nat):
 (∑s∈(Finset.univ:Finset (Fin 5)).powerset,(-1:ℤ)^s.card*(tab (mask5 s) o v:ℤ))=guardNum 32 tab v o:=by rw [guardNum,isum_fin];exact enum5 (fun k=>(tab k o v:ℤ))

def integer3 (r:Bool) (j N:Nat) (tab:Nat→Nat→Nat→Nat) (v o u:Nat):Prop:=
 ordinaryNum tab v o u * (unit:ℤ) ≤ (FastTable.gl r j v o u:ℤ) * (N^(v+o+1)*15^(o+u):Nat)
def integer2 (r:Bool) (j N rad masks:Nat) (tab:Nat→Nat→Nat→Nat) (v o:Nat):Prop:=
 guardNum masks tab v o * (unit:ℤ) ≤ (FastTable.gu r j (v+o) v:ℤ) * (N^(v+o+1)*rad^o:Nat)
instance (r:Bool) (j N:Nat) (t:Nat→Nat→Nat→Nat) (v o u:Nat):Decidable (integer3 r j N t v o u):=Int.decLe _ _
instance (r:Bool) (j N a n:Nat) (t:Nat→Nat→Nat→Nat) (v o:Nat):Decidable (integer2 r j N a n t v o):=Int.decLe _ _
theorem rational_bound (num:ℤ) (den value:Nat) (pos:0<den) (h:num*(unit:ℤ)≤(value:ℤ)*den):
 (num:ℚ)/(den:ℚ) ≤ interp value:=by
  unfold interp;apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num [unit])).mpr;exact_mod_cast h
#print axioms ordinary_num
#print axioms rational_bound
end
end F5Caps2833.Occupancy.Grid.Table
