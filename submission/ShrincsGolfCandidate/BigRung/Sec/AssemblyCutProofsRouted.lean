import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung ShrincsGolfCandidate.BigRung.Spec
open BlindRates Sites AssemblyGame
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)
open LayerStatements (Routed3)

set_option backward.isDefEq.respectTransparency false

private theorem onlyAll {ι α : Type} {s : OracleSpec.{0,0} ι} (p : OracleComp s α) :
    Only (fun _ => True) p := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact SecBase.Only.ret _ _
  | query_bind _ _ ih => exact ⟨trivial, ih⟩

private theorem onlyMap {ι α β : Type} {s : OracleSpec.{0,0} ι} {P : ι → Prop}
    {p : OracleComp s α} (hp : Only P p) (f : α → β) : Only P (f <$> p) := by
  rw [map_eq_pure_bind]; exact SecBase.Only.bind hp fun _ => SecBase.Only.ret _ _

private theorem onlyMapM {ι α β : Type} {s : OracleSpec.{0,0} ι} {P : ι → Prop}
    (xs : List α) (f : α → OracleComp s β) (hf : ∀ x, Only P (f x)) : Only P (xs.mapM f) := by
  induction xs with
  | nil => exact SecBase.Only.ret _ _
  | cons x xs ih =>
    rw [List.mapM_cons]; exact SecBase.Only.bind (hf x) fun _ =>
      SecBase.Only.bind ih fun _ => SecBase.Only.ret _ _

def labelProbe : L3.Domain → Option Query
  | .inl (.inl (.inl (.inr q))) | .inl (.inr (.probe q _)) | .inr (.probe q) => some q
  | _ => none

abbrev Quiet (op : L3.Domain) := labelProbe op = none

private def oldNode : Labels.LSpec.Domain → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

private theorem embNode (op : Labels.LSpec.Domain) (h : oldNode op) : Only Quiet (emb op) := by
  rcases op with ((t | (d | v)) | op) <;> try cases h
  exact SecBase.Only.qry _ _ rfl

theorem quietLayers (idx i : ℕ) (M : BitVec 128) (fuel : ℕ) : Only Quiet (layersL3 idx i M fuel) := by
  induction fuel generalizing i M with
  | zero => exact SecBase.Only.ret _ _
  | succ fuel ih =>
    rw [layersL3]; split
    · refine SecBase.Only.bind (by apply SecBase.Only.qry; rfl) ?_; intro tr; split
      · exact SecBase.Only.ret _ _
      · refine SecBase.Only.bind (by apply SecBase.Only.qry; rfl) ?_; intro root
        apply SecBase.Only.bind (ih _ root); intro rest; cases rest <;> exact SecBase.Only.ret _ _
    · exact SecBase.Only.ret _ _

theorem quietSign (m : Message) : Only Quiet (signL3 m) := by
  unfold signL3; refine SecBase.Only.bind (by apply SecBase.Only.qry; rfl) ?_; intro out; split
  · exact SecBase.Only.ret _ _
  · split
    · refine SecBase.Only.bind (by apply SecBase.Only.qry; rfl) ?_; intro root
      apply SecBase.Only.bind (quietLayers _ _ _ _); intro rest; cases rest with
      | none => exact SecBase.Only.ret _ _
      | some ls =>
        refine SecBase.Only.bind (by apply SecBase.Only.qry; rfl) ?_; intro labs
        refine SecBase.Only.bind (SecBase.Only.translate emb _ embNode ?_) ?_
        · apply onlyMapM; intro tree; apply SecBase.Only.bind _ (fun _ => SecBase.Only.ret _ _)
          apply onlyMapM; intro e; exact SecBase.Only.qry _ _ trivial
        intro fp; refine SecBase.Only.bind (SecBase.Only.translate emb _ embNode ?_) ?_
        · apply onlyMapM; intro layer; apply SecBase.Only.bind _ (fun _ => SecBase.Only.ret _ _)
          apply onlyMapM; intro e; exact SecBase.Only.qry _ _ trivial
        intro lp; exact SecBase.Only.ret _ _
    · exact SecBase.Only.ret _ _

theorem quietKeygen : Only Quiet keygenL3 := by
  unfold keygenL3; apply onlyMap; exact SecBase.Only.qry _ _ rfl

theorem quietTarget (q : Query) : Only Quiet (targetL q) := by
  unfold targetL; split
  · split
    · apply onlyMap; exact SecBase.Only.qry _ _ rfl
    · exact SecBase.Only.ret _ _
  · exact SecBase.Only.ret _ _

def routedLabel : L3.Domain → Prop
  | .inl (.inl (.inl (.inr q))) => classOf q ≠ some .mdig ∧ classOf q ≠ some .odig
  | .inl (.inr (.probe q _)) => classOf q = some .odig
  | .inr (.probe q) => classOf q = some .mdig
  | _ => True

private theorem quietRouted {α : Type} {p : LProg3 α} (h : Only Quiet p) : Only routedLabel p := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact SecBase.Only.ret _ _
  | query_bind op next ih =>
    refine ⟨?_, fun v => ih v (h.2 v)⟩
    have hq := h.1
    rcases op with ((((n | q) | (d | v)) | (⟨q, M⟩ | k)) | (q | m)) <;> trivial

theorem onlyRoute (q : Query) : Only routedLabel (routeL q) := by
  unfold routeL; cases hc : classOf q with
  | none => exact SecBase.Only.qry _ _ (by change _ ≠ _ ∧ _ ≠ _; simp [hc])
  | some cl => cases cl <;> first
    | exact SecBase.Only.qry _ _ hc
    | exact SecBase.Only.bind (quietRouted (quietTarget q)) fun _ => SecBase.Only.qry _ _ hc
    | exact SecBase.Only.qry _ _ (by change _ ≠ _ ∧ _ ≠ _; simp [hc])

theorem onlyLabel {α : Type} (p : MProg α) : Only routedLabel (simulateQ labelImpl p) := by
  apply SecBase.Only.translate _ _ _ (onlyAll p)
  rintro ((n | q) | (_ | m)) _
  · exact SecBase.Only.qry _ _ trivial
  · exact onlyRoute q
  · exact quietRouted quietKeygen
  · exact quietRouted (quietSign m)

private theorem onlyJ (val : Table sites.Site) (op : L3.Domain) (h : routedLabel op) :
    Only Routed3 (J3 val op) := by
  rcases op with ((((n | q) | (d | v)) | op) | op)
  · exact SecBase.Only.qry _ _ trivial
  · apply SecBase.Only.qry
    simpa [routedLabel, Routed3, TapeSplit.digestInput, LayerStatements.layerInput] using h
  · exact SecBase.Only.ret _ _
  · exact SecBase.Only.ret _ _
  · cases op <;> exact SecBase.Only.qry _ _ h
  · cases op <;> exact SecBase.Only.qry _ _ h

private theorem onlyEval (todo : List Site) (acc : Table Site)
    (h : ∀ v ∈ todo, sites.kind v ≠ .source) : Only Routed3 (simulateQ worldR (Circuit.eval sites todo acc)) := by
  induction todo generalizing acc with
  | nil => simp only [Circuit.eval, simulateQ_pure]; exact SecBase.Only.ret _ _
  | cons v todo ih =>
    simp only [Circuit.eval, Circuit.hashCall, simulateQ_bind, simulateQ_spec_query]
    apply SecBase.Only.bind _ (fun ans => ih _ fun x hx => h _ (.tail _ hx))
    apply SecBase.Only.qry
    have hc := classOf_wire v acc (h v (.head _))
    simp only [Routed3, TapeSplit.digestInput, LayerStatements.layerInput, hc]
    cases v <;> exact ⟨rfl, rfl⟩

private theorem onlyCoins {α : Type} (p : ProbComp α) : Only Routed3 (liftM p : OracleComp R3 α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rw [liftM_pure]; exact SecBase.Only.ret _ _
  | query_bind n k ih =>
    rw [liftM_bind]; exact SecBase.Only.bind (SecBase.Only.qry _ _ trivial) ih

private theorem onlyFoldlM {ι α β : Type} {s : OracleSpec.{0,0} ι} {P : ι → Prop}
    (todo : List α) (acc : β) (f : β → α → OracleComp s β) (hf : ∀ b x, Only P (f b x)) :
    Only P (todo.foldlM f acc) := by
  induction todo generalizing acc with
  | nil => exact SecBase.Only.ret _ _
  | cons v rest ih =>
    rw [List.foldlM_cons]; exact SecBase.Only.bind (hf _ _) ih

attribute [local irreducible] SecBase.Only.Only

private theorem onlySources : Only Routed3 sourcesR := by
  unfold sourcesR; refine SecBase.Only.bind (onlyCoins ($ᵗ Table sites.Site)) ?_
  intro junk; refine onlyFoldlM (Finset.univ : Finset Site).toList junk _ ?_; intro acc v
  cases v <;> first | exact SecBase.Only.ret _ _ | (apply onlyMap; exact SecBase.Only.qry _ _ ⟨rfl, rfl⟩)

theorem routedGame : AssemblyStatements.RoutedGame := by
  intro a Q
  unfold Pfull; refine SecBase.Only.bind (k := Psplit (MGL a Q)) onlySources ?_; intro start
  unfold Psplit; refine SecBase.Only.bind (onlyEval _ start CircuitScheme.order_spec.not_source) ?_; intro val
  exact SecBase.Only.translate _ _ (onlyJ val) (onlyLabel (cutG a Q))

end ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs.routedGame
