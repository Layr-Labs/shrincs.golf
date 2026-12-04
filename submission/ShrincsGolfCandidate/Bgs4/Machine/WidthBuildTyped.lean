import ShrincsGolfCandidate.Bgs4.Machine.WidthGateRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf OracleComp OracleSpec Wire Scheme Security.Circuit WidthHooks Budgets
set_option maxHeartbeats 500000
abbrev Typed (q : Query) : Prop := ∀ a,WidthProject.answer q a=WidthAction.reply WidthProjected.wots q a
abbrev Safe {α : Type} (p : OracleComp HashSpec α) := OnlyQueries Typed p
private theorem safeSite (site : Site) (xs : List Node) (hx : xs.length=(parents site).length) :
    Safe (hQuery (siteQuery site xs)) := (onlyQueries_hQuery _ _).mpr
      (answer_frame _ (frame_siteQuery site xs hx))
theorem typed_chain (l : Fin D_LAYERS) (tr : Fin (2^htTreeBits l.val))
    (lf : Fin (2^htHeight l.val)) (ci : Fin (htL l.val)) : ∀ n i nd, i+n≤htW l.val-1 →
    Safe (chainM l.1 tr.1 lf.1 ci.1 i n nd) := by
  intro n;induction n with
  | zero => intro i x _; exact onlyQueries_pure _ _
  | succ n ih =>
    intro i x hl
    unfold chainM
    apply onlyQueries_bind (safeSite (.htF l tr lf ci ⟨i,by omega⟩) [x] rfl)
    intro raw;exact ih (i+1) _ (by omega)

private theorem saved (l : Fin D_LAYERS) (tr : Fin (2^htTreeBits l.val)) (lf : Fin (2^htHeight l.val))
    (ci : Fin (htL l.val)) (sv : Option (Nat → Nat)) (h : validSaveV l.val sv) (nd : Node) :
    Safe (chainWithSave l.1 tr.1 lf.1 ci.1 (htW l.1-1) sv nd) := by
  cases sv with
  | none => exact onlyQueries_bind (typed_chain l tr lf ci _ 0 nd (by omega)) (fun _ => onlyQueries_pure _ _)
  | some vf =>
    have hv := h ci.val ci.isLt
    exact onlyQueries_bind (typed_chain l tr lf ci _ 0 nd (by omega)) (fun mid =>
      onlyQueries_bind (typed_chain l tr lf ci _ _ mid (by omega)) (fun _ => onlyQueries_pure _ _))

private theorem typed_leaf (sk : BitVec 128) (l : Fin D_LAYERS) (tr : Fin (2^htTreeBits l.val))
    (lf : Fin (2^htHeight l.val)) (sv : Option (Nat → Nat)) (valid : validSaveV l.val sv) :
    Safe (leafM sk l.1 tr.1 lf.1 sv) := by
  let L := htL l.1
  let W := htW l.1-1
  let finish := fun (outs : List Node × List Node) => do
    let raw ← hQuery (wireWotsLeaf l.1 tr.1 lf.1 outs.1)
    pure (ansNode raw,outs.2)
  have pairs : ∀ rem pair ends savedList, rem+pair=(L+1)/2 → ends.length=min (2*pair) L →
      Safe (leafM.goPairs sk l.1 tr.1 lf.1 sv L W pair rem ends savedList >>= finish) := by
    intro rem;induction rem with
    | zero =>
      intro pair ends sl count endSize
      rw [leafM.goPairs,pure_bind]
      unfold finish
      have size : ends.reverse.length = htL l.val := by rw [List.length_reverse]; change _=L;omega
      apply onlyQueries_bind (safeSite (.htLeaf l tr lf) ends.reverse (by simpa using size))
      exact fun _ => onlyQueries_pure _ _
    | succ rem ih =>
      intro pair ends sl count endSize
      have c0 : 2*pair<L := by omega
      unfold leafM.goPairs
      rw [bind_assoc]
      apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (answer_prf _ (queryTag_wirePrfHt ..)))
      intro raw
      rw [bind_assoc]
      apply onlyQueries_bind (saved l tr lf ⟨2*pair,c0⟩ sv valid _)
      rintro ⟨e,sv0⟩
      dsimp only
      split_ifs with c1
      · rw [bind_assoc]
        apply onlyQueries_bind (saved l tr lf ⟨2*pair+1,c1⟩ sv valid _)
        rintro ⟨e',sv1⟩
        exact ih (pair+1) _ _ (by omega) (by simp;omega)
      · apply ih (pair+1) _ _ (by omega) (by simp;omega)
  exact pairs ((L+1)/2) 0 [] [] (by omega) (by simp)

theorem typed_tree (sk : BitVec 128) (l : Fin D_LAYERS) (tr : Fin (2^htTreeBits l.val))
    (tl : Option Nat) (sv : Option (Nat → Nat)) (valid : validSaveV l.val sv) :
    ∀ h base, h≤htHeight l.val → base<2^(htHeight l.val-h) →
    Safe (treehashM sk l.1 tr.1 tl sv h base) := by
  intro h;induction h with
  | zero =>
    intro base _ bound
    unfold treehashM
    apply onlyQueries_bind (typed_leaf sk l tr ⟨base,by simpa using bound⟩ _ ?_)
    · exact fun _ => onlyQueries_pure _ _
    · cases tl with
      | none => trivial
      | some t => dsimp only;split_ifs <;> first | exact valid | trivial
  | succ h ih =>
    intro base hh bound
    have eq : htHeight l.val-h=(htHeight l.val-(h+1))+1 := by omega
    have br : 2*base+1<2^(htHeight l.val-h) := by rw [eq,pow_succ];omega
    unfold treehashM
    apply onlyQueries_bind (ih (2*base) (by omega) (by omega))
    rintro ⟨a,al,as'⟩
    apply onlyQueries_bind (ih (2*base+1) (by omega) br)
    rintro ⟨b,bl,bs⟩
    apply onlyQueries_bind (safeSite (.htH l tr ⟨h,by omega⟩ ⟨base,by rwa [show htHeight l.val-1-h=htHeight l.val-(h+1) by omega]⟩) [a,b] rfl)
    intro raw
    cases tl with
    | none => exact onlyQueries_pure _ _
    | some leaf => dsimp only;split_ifs <;> exact onlyQueries_pure _ _

theorem trans_tree (sk : BitVec 128) (l : Fin D_LAYERS) (tr : Fin (2^htTreeBits l.val)) (lf : Nat)
    (vf : Nat → Nat) (hv : validSaveV l.1 (some vf)) :
    let p := treehashM sk l.1 tr.1 (some lf) (some vf) (htHeight l.1) 0
    WidthLift.trans p=WidthProjected.run p :=
  WidthLift.trans_typed _ (typed_tree sk l tr _ _ hv _ 0 le_rfl (by simp))
#print axioms trans_tree
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
