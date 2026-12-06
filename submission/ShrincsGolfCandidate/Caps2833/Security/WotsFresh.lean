import ShrincsGolfCandidate.Caps2833.Security.SaltPrice
import ShrincsGolfCandidate.F5_2871.Extraction

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.WotsFresh
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical
open F5_2871.Spec (findCtrAux)
open F5_2871.Extraction (findCtrAux_some findCtrAux_eq_some)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def accept (z:Layer) (target:Nat) (u:Dig) := ((readRank z (project 112 u)).map Prod.fst)==some (target%z.divisor)
def scan (h:Hash) (q:Nat→Query) (z:Layer) (target:Nat):Option Nat:=
 findCtrAux (fun i=>accept z target (h (q i))) (183*z.block) 0

def threat (h:Hash) (wire:Nat→Query) (z:Layer) (target:Nat) (q:Query):Prop:=
 ∃i,scan h wire z target=some i ∧ wire i≠q ∧ project 112 (h q)=project 112 (h (wire i))

/-- The selected counter may itself depend on the caller's sampled digest.
Deleting the requested address from the honest search fixes the only possible
other winning counter, even when signing happens after the fresh SHA read. -/
theorem one (h:Hash) (wire:Nat→Query) (z:Layer) (target:Nat) (q:Query):
 Pr[fun u:Dig=>threat (Function.update h q u) wire z target q | ($ᵗ Dig)]≤
 ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) := by
   let omitted:=fun j=>if wire j=q then false else accept z target (h (wire j))
   have without (u:Dig) (i:Nat) (yes:scan (Function.update h q u) wire z target=some i) (diff:wire i≠q):
      findCtrAux omitted (183*z.block) 0=some i:=by
     let pred:=fun j=>accept z target (Function.update h q u (wire j))
     have ok:findCtrAux pred (183*z.block) 0=some i:=yes
     obtain ⟨start,size,winner,prior⟩:=findCtrAux_some _ _ _ _ ok
     apply findCtrAux_eq_some _ _ _ _ start size
     · simpa only [omitted,if_neg diff,pred,Function.update_of_ne diff] using winner
     · intro j low lt;by_cases eq:wire j=q
       · simp [omitted,eq]
       · simpa only [omitted,if_neg eq,pred,Function.update_of_ne eq] using prior j low lt
   cases real:findCtrAux omitted (183*z.block) 0 with
   | none=>
     refine le_trans (le_of_eq (probEvent_eq_zero_iff.mpr ?_)) (zero_le)
     rintro u _ ⟨i,ok,diff,_⟩
     obtain impossible:=without _ _ ok diff;rw [real] at impossible;contradiction
   | some c=>
     apply le_trans _ (Projection.logical_price false (project 112 (h (wire c))))
     apply probEvent_mono;rintro u _ ⟨i,ok,diff,agree⟩
     have same:=Option.some.inj (real.symm.trans (without u i ok diff));subst i
     simpa only [Function.update_self,Function.update_of_ne diff,Projection.width,Bool.false_eq_true,if_false] using agree

private theorem cell (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) (child:Dig) (a:Nat) (xs:List Nat) (i:Nat):
 (atCounter h s p l child a xs i).isSome=accept (params (route p) l.val) a (h (digestQuery l.val (leafId p l) (treeId p l) i child)) := by
  let z:=params (route p) l.val
  change _=((answerAt h p l child i).map Prod.fst==some (a%z.divisor))
  cases hval:answerAt h p l child i with
  | none=>simp only [atCounter,hval,Option.bind_none];rfl
  | some v=>rcases v with ⟨carry,rank⟩
            by_cases eq:carry=a%z.divisor <;>simp [atCounter,hval,eq,z] at *

/-- The branch tested by the actual S2833 signer is exactly the earliest
accepted counter in the address-deletion calculation above. -/
theorem honest_counter (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) (child:Dig) (o:Opening) (a:Nat) (xs:List Nat)
 (auth:authWith h s p l=a::xs) (signed:signOpening h s p l child=some o):
 scan h (fun i=>digestQuery l.val (leafId p l) (treeId p l) i child) (params (route p) l.val) a=some o.counter := by
   simp only [signOpening,auth] at signed
   obtain ⟨i,start,sz,cut,earlier⟩:=firstSome_hit _ _ _ signed
   rw [WotsInputs.counter_return h s p l child a xs i o cut]
   unfold scan
   apply findCtrAux_eq_some _ _ _ _ start (by simpa only [Nat.mul_comm] using sz)
   · rw [←cell h s p l child a xs i,cut];rfl
   · intro j lo lt;rw [←cell h s p l child a xs j,earlier j lo lt];rfl

#print axioms one
#print axioms honest_counter
end
end ShrincsGolfCandidate.Caps2833.Security.WotsFresh
