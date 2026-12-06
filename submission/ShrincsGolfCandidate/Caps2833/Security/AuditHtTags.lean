import ShrincsGolfCandidate.Caps2833.Security.AuditTags

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicFlow
open ShrincsGolf OracleComp OracleSpec Signer AuditTags
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section
private theorem fold_ok {α β : Type} (ls : List α) (f : β→α→OracleComp HashSpec β)
    (ok : ∀ a i,Safe (f a i)) (start : β) : Safe (ls.foldlM f start) := by
  induction ls generalizing start with
  | nil=>trivial
  | cons a xs ih=>rw [List.foldlM_cons];exact AuditTags.bind (ok _ _) ih
private theorem batch_ok {α : Type} (f : Nat→OracleComp HashSpec α) (ok : ∀i,Safe (f i))
    (n i : Nat) : Safe (batch f n i) := by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>rw [batch];exact AuditTags.bind (ok i) (fun _=>AuditTags.bind (ih _) (fun _=>trivial))

private theorem chain (l tree lf c n j x : Nat) : Safe (chainProgram l tree lf c n j x) := by
  induction n generalizing j x with
  | zero=>trivial
  | succ n ih=>
    rw [chainProgram]
    apply AuditTags.bind (AuditTags.ask _ (AuditTags.chain ..))
    intro ans
    exact AuditTags.bind (ih _ _) (fun _=>trivial)
private theorem leaf (s : Logical.StartFn) (r : Bool) (l tree lf : Nat) : Safe (leafProgram s r l tree lf) := by
  unfold leafProgram
  exact AuditTags.bind (batch_ok _ (fun _=>chain ..) _ _) (fun cs=>AuditTags.bind (AuditTags.ask _ (AuditTags.leaf ..)) (fun _=>trivial))
private theorem rows (r : Bool) (l tree : Nat) (v : List LeafResult) (n : Nat) : Safe (rowsProgram r l tree v n) := by
  induction n with
  | zero=>trivial
  | succ n ih=>rw [rowsProgram];exact AuditTags.bind ih (fun _=>AuditTags.bind (batch_ok _ (fun _=>AuditTags.ask _ (AuditTags.merge ..)) _ _) (fun _=>trivial))
theorem tree (seeds:Logical.StartFn) (r:Bool) (l site:Nat) (sel:Option Nat):Safe (Labelled.tree seeds r l site sel):=by
 unfold Labelled.tree
 apply AuditTags.bind (batch_ok _ (fun _=>leaf ..) _ _)
 intro leaves;apply AuditTags.bind (rows ..)
 intro _;cases sel <;>trivial
private theorem grind (p : Logical.Position) (l : Fin 4) (child : Logical.Dig) (a : Nat) (outer : List Nat)
    (paths : List (List Nat)) (n c : Nat) : Safe (grindProgram p l child a outer paths n c) := by
  induction n generalizing c with
  | zero=>trivial
  | succ n ih=>rw [grindProgram];apply AuditTags.bind (AuditTags.ask _ (AuditTags.digest ..));intro v;split <;> first | trivial | apply ih
private theorem layer (seeds:Logical.StartFn) (p : Logical.Position) (l : Fin 4) (d : Logical.Dig) : Safe (Labelled.layer seeds p l d) := by
  unfold Labelled.layer;apply AuditTags.bind (tree ..);intro t;split
  · trivial
  · exact AuditTags.bind (grind ..) (fun _=>trivial)
theorem ht (seeds:Logical.StartFn) (p : Logical.Position) (d : Logical.Dig) : Safe (Labelled.ht seeds p d) := by
  unfold Labelled.ht
  apply AuditTags.bind (layer ..)
  rintro ⟨ra,oa⟩
  dsimp only
  cases ha : Logical.capOpening p 0 0 oa with
  | none=>trivial
  | some a=>
    apply AuditTags.bind (layer ..)
    rintro ⟨rb,ob⟩
    dsimp only
    cases hb : Logical.capOpening p 1 (Logical.coarse p 0 a) ob with
    | none=>trivial
    | some b=>
      apply AuditTags.bind (layer ..)
      rintro ⟨rc,oc⟩
      dsimp only
      cases hc : Logical.capOpening p 2 (Logical.coarse p 0 a+Logical.coarse p 1 b) oc with
      | none=>trivial
      | some c=>
        apply AuditTags.bind (layer ..)
        rintro ⟨rd,od⟩
        dsimp only
        cases e : Logical.capOpening p 3 (Logical.coarse p 0 a+Logical.coarse p 1 b+Logical.coarse p 2 c) od <;> trivial



#print axioms ht
end
end ShrincsGolfCandidate.Caps2833.Security.PublicFlow
