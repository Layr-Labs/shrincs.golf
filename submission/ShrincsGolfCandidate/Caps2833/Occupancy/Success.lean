import ShrincsGolfCandidate.Caps2833.Occupancy.PhysicalThin

set_option Elab.async false
namespace F5Caps2833.Occupancy.Path
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical
structure Row (S:Type) where
  Draw:Type
  inst:Fintype Draw
  ok:S→Draw→Prop
  next:S→Draw→S
attribute [instance] Row.inst

abbrev Tape {S:Type} : List (Row S)→Type
 | []=>Unit
 | r::rs=>r.Draw×Tape rs
noncomputable abbrev tapeFinite {S:Type} : (rs:List (Row S))→Fintype (Tape rs)
 | []=>inferInstanceAs (Fintype Unit)
 | r::rs=>@instFintypeProd _ _ r.inst (tapeFinite rs)

attribute [instance] tapeFinite

abbrev pass {S:Type} : (rs:List (Row S))→S→Tape rs→Prop
 | [],_,_=>True
 | r::rs,s,t=>r.ok s t.1 ∧ pass rs (r.next s t.1) t.2

def success {S:Type} (rs:List (Row S)) (s:S) : ℚ := umean (Tape rs) (fun t=>if pass rs s t then 1 else 0)

theorem success_nil {S:Type} (s:S) : success [] s=1 := by
 unfold success
 change @umean Unit _ (fun _=>@ite ℚ True (propDecidable _) 1 0)=1
 simp only [↓reduceIte];exact umean_const _ _

theorem success_cons {S:Type} (r:Row S) (rs:List (Row S)) (s:S) :
 success (r::rs) s = umean r.Draw (fun a=>(if r.ok s a then (1:ℚ) else 0)*success rs (r.next s a)) := by
 unfold success
 change umean (r.Draw×Tape rs) (fun p=>@ite ℚ (r.ok s p.1 ∧ pass rs (r.next s p.1) p.2) (propDecidable _) 1 0)=_
 rw [umean_prod];apply umean_congr;intro a
 by_cases h:r.ok s a
 · simp only [h,true_and,↓reduceIte,one_mul]
 · simp only [pass,h,false_and,↓reduceIte,zero_mul];unfold umean;simp

/-- Each layer's bound may depend on the complete matching history and use a different discrete
word distribution. No independence of acceptance events among layers is assumed. -/
theorem continuation {S:Type} (V:List (Row S)→S→ℚ)
 (last:∀s,1≤V [] s)
 (step:∀r rs s,umean r.Draw (fun a=>(if r.ok s a then (1:ℚ) else 0)*V rs (r.next s a)) ≤ V (r::rs) s) :
 ∀rs s,success rs s ≤ V rs s
 | [],s=>by rw [success_nil];exact last s
 | r::rs,s=>by
   rw [success_cons]
   apply le_trans _ (step r rs s)
   apply umean_mono;intro a
   apply mul_le_mul_of_nonneg_left (continuation V last step rs (r.next s a))
   split <;> norm_num

#print axioms continuation
end
end F5Caps2833.Occupancy.Path
