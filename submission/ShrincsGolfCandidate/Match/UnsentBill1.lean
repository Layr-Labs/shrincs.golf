import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.Match.J3Outputs

/-! Redraw an unpublished hypertree together with its folded leaf outputs.
The signed offers and the visible records at *every* earlier history are
unchanged. A draw in the same success class stays in the same view. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open scoped ENNReal
open Classical

abbrev Strm := TimeN → BitVec 256

namespace HT
abbrev Draw := PkI.Draw

def owns (t : STree) : Site → Prop
  | .htLeaf l tr .. => t = .ht l tr
  | _ => False

noncomputable def patch (t : STree) (a g : Leak.LeafDraw) : Leak.LeafDraw :=
  fun s => if owns t s then g s else a s

noncomputable def put (t : STree) (w : Plant) (x : Draw) : Plant :=
  { w with av := patch t w.av x.1, sr := Function.update w.sr t x.2 }

noncomputable def exchange (t : STree) (z : Plant × Draw) : Plant × Draw :=
  (put t z.1 z.2, patch t z.2.1 z.1.av, z.1.sr t)

theorem twice (t : STree) (z : Plant × Draw) : exchange t (exchange t z) = z := by
  obtain ⟨⟨k,d,b,a,s,r⟩,g,f⟩ := z
  simp only [exchange,put,Function.update_idem,Function.update_self,Function.update_eq_self]
  congr 2
  all_goals funext i; simp only [patch]; split <;> rfl

noncomputable def swap (t : STree) : Plant × Draw ≃ Plant × Draw :=
  ⟨exchange t, exchange t, twice t, twice t⟩

variable {t u : STree} (w : Plant) (x : Draw)

theorem vals (t : STree) :
    (put t w x).vals = Leak.refresh w.vals (patch t w.av x.1) := by
  have he : (Leak.refresh w.vals (patch t w.av x.1)).av = patch t w.av x.1 := by
    funext s; cases s <;> simp [Leak.refresh,patch,owns,Plant.vals,valsOf]
  exact congrArg (CircuitVals.mk w.vals.gs w.vals.st) he.symm

theorem local_run (t : STree) :
    treeRun (put t w x).vals ((put t w x).sr t) t =
      treeRun (Leak.refresh w.vals x.1) x.2 t := by
  rw [vals]
  simp only [put,Function.update_self]
  exact refresh_run _ _ _ _ _ fun l tr lf n he => if_pos he

theorem remote_run (hne : u ≠ t) :
    treeRun (put t w x).vals ((put t w x).sr u) u = treeRun w.vals (w.sr u) u := by
  rw [vals]
  simp only [put,Function.update_of_ne hne]
  exact (refresh_run w.vals (patch t w.av x.1) w.vals.av (w.sr u) u
    fun l tr lf n he => if_neg (fun eq => hne (he.trans eq.symm))).trans
      (by rw [refresh_self])

theorem remote_read (hne : u ≠ t) (q : Query) :
    (put t w x).readAt u q = w.readAt u q := by
  have h : (put t w x).sr u = w.sr u := Function.update_of_ne hne _ _
  unfold Plant.readAt callsOf
  rw [remote_run w x hne,h]

variable {l : Fin 4} {tr : TreeN l.val}
local notation "T" => STree.ht l tr
local notation "W" => put T w x

theorem fts_input (l : Fin 4) (tr : TreeN l.val) (p : PosN) (k i : Nat) :
    (put (.ht l tr) w x).input (.fts p) k i = w.input (.fts p) k i := by
  unfold Plant.input Plant.selected chosenA pairA
  rw [remote_run w x (by simp)]
  congr 1
  funext a
  rw [vals]
  cases a with
  | up => rfl
  | low =>
    simp only [madeOf, STree.inputs]
    split <;> rfl

theorem fts_hash (l : Fin 4) (tr : TreeN l.val) (p : PosN) (q : Query)
    (hq : Unsent4.Inside (.fts p) q) :
    (put (.ht l tr) w x).searchHash (.fts p) q = w.searchHash (.fts p) q := by
  unfold Plant.searchHash callsOf
  rw [remote_run w x (by simp)]
  have he (v : CircuitVals) : fixedLeaf v q = none := by
    rw [← refresh_self v,Leak.slot_eq]
    cases hs : Leak.slot v q with
    | none => rfl
    | some s =>
      obtain ⟨a,b,c,d,rfl⟩ := slot_leaf hs
      cases slot_tree (.inl hq) hs
  change (fixedLeaf _ q).getD _ = (fixedLeaf _ q).getD _
  rw [he,he]
  simp [put]

theorem fts_guard (l : Fin 4) (tr : TreeN l.val) (p : PosN) (o d i st : Nat)
    (hd : d < 2) :
    (put (.ht l tr) w x).guardAt p o d i st = w.guardAt p o d i st := by
  have hs : ∀ k j, (put (.ht l tr) w x).start (.fts p) k j =
      w.start (.fts p) k j := by
    intro k j
    rw [Plant.start,Plant.start,fts_input]
    congr 1
    funext ⟨n,a,b⟩
    exact congrArg chainNodeOf (fts_hash w x l tr p _ (PkACD.node_inside ⟨.fts p,k,j,n,a,b⟩))
  rw [Plant.guardAt,Plant.guardAt]
  rw [hs]
  congr 1
  funext a
  exact Unsent4.eval_congr (fts_hash w x l tr p)
    (BudU.fq_chain (p.isLt.trans (by decide)) _ _ _ (by omega) _ _ _)

variable {sd : List GoodDigest} {sw : Words}

theorem ht_closed (a : Plant) (hu : ¬ Pub sd sw T) (k i n : Nat) (b c : Node) :
    publicReads sd sw a (.inl ⟨T,k,i,n,b,c⟩) = none := by
  simp only [publicReads, EarlyNode, hu, false_and, not_false_eq_true, and_true]
  split
  · rename_i h
    exact if_neg h.2
  · rfl

theorem records (hu : ¬ Pub sd sw T) : publicReads sd sw W = publicReads sd sw w := by
  funext z
  cases z with
  | inl c =>
    by_cases h : c.t = T
    · obtain ⟨u,k,i,n,a,b⟩ := c
      change u = T at h
      subst u
      rw [ht_closed _ hu,ht_closed _ hu]
    have he : EarlyNode sd sw c W = EarlyNode sd sw c w := by
      unfold EarlyNode callsOf
      rw [remote_run w x h]
      cases c.t <;> simp only [fts_input]
    exact if_congr (and_congr Iff.rfl (not_congr (Iff.of_eq he))) (remote_read w x h _) rfl
  | inr a =>
    have he : a.hidden sd W = a.hidden sd w := by
      rw [GuardRead.hidden,GuardRead.hidden,fts_guard w x l tr _ _ _ _ _ a.d.isLt]
    exact if_congr (Iff.of_eq he) rfl (remote_read w x (by simp) _)

/-- The only constraint on the new bank is the success bit of the search. -/
theorem seen (hc : SignedConsistent sd sw) (hu : ¬ Pub sd sw T)
    (hf : (T).up.isSome → (pairA (W).vals ((W).sr T) T).isSome = (pairA w.vals (w.sr T) T).isSome) :
    Seen sd sw w W := by
  have hn {u : STree} (hp : Pub sd sw u) : u ≠ T := fun e => hu (e ▸ hp)
  have he : topTree ≠ T := hn (.inl rfl)
  have hp : pairOf (W).vals ((W).sr topTree) topTree = pairOf w.vals (w.sr topTree) topTree := by
    rw [← pairA_none up_top,← pairA_none up_top,pairA,pairA,remote_run w x he]
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_,fun a b h => Function.update_of_ne (hn h) _ _,
    fun a b h f n => if_neg (hn h).symm,?_,rfl,?_,?_,?_,?_,?_⟩
  · intro s hs
    cases s <;> try exact if_neg (show ¬ False from id)
    case htLeaf a b f n =>
      apply if_neg
      intro eq
      change T = .ht a b at eq
      cases eq
      exact PkE.unpublished_leaf hu _ _ hs.1
  · intro s hs _
    rw [vals]
    cases s <;> try simp [Site.shared] at hs
    all_goals simp only [labelNode,siteValue,Site.sources]; split_ifs <;> rfl
  · intro p _
    refine ⟨?_,fun i => congrArg (Option.map Prod.fst) (fts_input w x l tr p 0 i),?_⟩
    · intro k i _
      unfold Plant.selected chosenA pairA
      rw [remote_run w x (by simp)]
    · intro o d i st _ hd _ _ _
      exact fts_guard w x l tr p o d i st hd
  · simp only [rootPair,topPair,hp]
  · intro f
    by_cases e : f.sub = T
    · rw [e]; exact hf (by rw [← e, sub_up f]; rfl)
    · unfold pairA; rw [remote_run w x e]
  · intro a b h
    unfold pairA; rw [remote_run w x (hn h)]
  · intro f hs a b
    exact remote_read w x (hn ((pub_sub hc f).mpr hs)) _
  · intro ds ws _ hw
    apply records
    rintro (e|⟨lf,hs⟩)
    · exact hu (.inl e)
    · obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hs
      exact hu (.inr ⟨lf,Option.isSome_iff_exists.mpr ⟨z,hw _ z hz⟩⟩)

open S2795.BudF (pr pr_equiv pr_prod pr_mono pr_false sum_div_card_le)
open S2795.Red (Gen.prob_unif)
attribute [local instance 10] Classical.propDecidable

/-- Swap only inside the view. Spare coordinates make the map reversible
even when the old draw and the new one use different physical keys. -/
noncomputable def withinView (S : Plant → Prop) (t : STree)
    (z : {a // S a} × Draw) : {a // S a} × Draw :=
  let b := exchange t (z.1.val,z.2)
  if h : S b.1 then (⟨b.1,h⟩,b.2) else z

theorem withinView_twice (S : Plant → Prop) (t : STree) (z : {a // S a} × Draw) :
    withinView S t (withinView S t z) = z := by
  obtain ⟨⟨a,ha⟩,b⟩ := z
  by_cases hs : S (exchange t (a,b)).1
  · simp only [withinView,dif_pos hs,twice,ha,dif_pos,Prod.mk.eta]
  · simp only [withinView,dif_neg hs]

variable [Fintype Site]

set_option maxHeartbeats 500000 in
/-- Divide a uniform-bank bound by the minimum mass of a redraw
compatible with the observed success bit. -/
theorem cond_le {w0 : Plant} (hc : SignedConsistent sd sw) (hu : ¬ Pub sd sw T)
    (E : Plant → Prop) (m d : ℝ≥0∞) (dz : d ≠ 0) (dt : d ≠ ⊤)
    (lower : ∀ a, Seen sd sw w0 a → 1 / d ≤ pr (fun x : Draw => (T).up.isSome →
      (pairA (Leak.refresh a.vals x.1) x.2 T).isSome = (pairA a.vals (a.sr T) T).isSome))
    (upper : ∀ a, Seen sd sw w0 a → pr (fun x : Draw => E (put T a x)) ≤ m) :
    Pr[E | rem sd sw w0] ≤ d * m := by
  let S := Seen sd sw w0
  let A := {a // S a}
  let _ : Fintype A := Fintype.ofFinite _
  let f : A × Draw ≃ A × Draw := ⟨withinView S T,withinView S T,
    withinView_twice S T,withinView_twice S T⟩
  let F : A × Draw → Prop := fun z => E (put T z.1.val z.2)
  have he : Pr[E | rem sd sw w0] = pr (fun a : A => E a.val) := by
    rw [rem, Gen.prob_unif,pr,← Fintype.card_subtype,← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter S E)]
  rw [he,mul_comm d]
  rw [← ENNReal.div_le_iff dz dt]
  refine le_trans (b := pr fun z => F (f z)) ?_ ?_
  · rw [pr_prod]
    have hsum : (pr fun a : A => E a.val) / d =
        (∑ a : A, if E a.val then 1 / d else 0) / Fintype.card A := by
      rw [pr,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm]
    rw [hsum]
    apply ENNReal.div_le_div_right
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · refine (lower _ a.property).trans (pr_mono fun b hb => ?_)
      have hv : S (exchange T (a.val,b)).1 := a.property.trans (seen a.val b hc hu (by
        intro hup; unfold pairA; rw [local_run]; exact hb hup))
      simp only [f, Equiv.coe_fn_mk, withinView,dif_pos hv,F]
      change E (exchange T (exchange T (a.val,b))).1
      rw [twice]; exact ha
    · exact bot_le
  · rw [pr_equiv f F,pr_prod]
    exact sum_div_card_le (fun a : A => pr fun b : Draw => F (a,b)) m fun a => upper a.val a.property

end HT
end ShrincsGolfCandidate.S2769.Red.PkF
