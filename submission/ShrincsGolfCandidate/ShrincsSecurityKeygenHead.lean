import ShrincsGolfCandidate.ShrincsSecurityExposure

/-! The first marked call of candidate key generation is an internal private
PRF evaluation. It consumes one measured hash call before any public probe. -/
namespace ShrincsGolfCandidate.ShrincsSecurityKeygenHead
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame
open SLHDSA
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

/- `Head` deliberately states an equality of free programs, so no oracle
implementation, response distribution or table cache is assumed. -/
def Head {ι : Type} (spec : OracleSpec ι) {α : Type} (P : spec.Domain → Prop) (p : OracleComp spec α) : Prop :=
  ∃ q, P q ∧ ∃ k : spec.Range q → OracleComp spec α, p = ((liftM (spec.query q) : OracleComp spec _) >>= k)

private theorem head_bind {ι : Type} {spec : OracleSpec ι} {α β : Type} {P : spec.Domain → Prop}
    {p : OracleComp spec α} (hp : Head spec P p) (k : α → OracleComp spec β) : Head spec P (p >>= k) := by
  obtain ⟨q,hq,next,rfl⟩ := hp
  exact ⟨q,hq,fun v => next v >>= k,bind_assoc ..⟩

private theorem head_map {ι : Type} {spec : OracleSpec ι} {α β : Type} {P : spec.Domain → Prop}
    {p : OracleComp spec α} (hp : Head spec P p) (f : α → β) : Head spec P (f <$> p) := by
  rw [map_eq_bind_pure_comp]; exact head_bind hp _

private theorem ofFn {ι : Type} {s : OracleSpec ι} {P : s.Domain → Prop} {α : Type} (n : Nat)
    (f : Fin (n+1) → OracleComp s α) (hf : ∀ i, Head s P (f i)) : Head s P (Vector.ofFnM f) := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_succ,Vector.ofFnM_zero,pure_bind]
    exact head_bind (hf _) _
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    apply head_bind (ih (fun i => f i.castSucc) (fun i => hf i.castSucc))

private theorem merkle {ι : Type} {s : OracleSpec ι} {P : s.Domain → Prop} {α : Type}
    (leaf : Nat → OracleComp s α) (branch : Nat → Nat → α → α → OracleComp s α)
    (h : ∀ i, Head s P (leaf i)) (n t : Nat) : Head s P (PerfectMerkleTree.merkleRootM leaf branch n t) := by
  induction n generalizing t with
  | zero => exact h _
  | succ n ih => exact head_bind (ih (2*t)) _

private def privateTyped : ShrincsRawOracle.TypedSpec.Domain → Prop
  | .prf _ _ _ => True
  | _ => False

private theorem typed : Head ShrincsRawOracle.TypedSpec privateTyped
    (ShrincsSplitSigning.root ShrincsMachine.publicSeed 0) := by
  unfold ShrincsSplitSigning.root ShrincsFullOracle.xmssRoot
  apply merkle
  intro i
  unfold ShrincsFullOracle.xmssLeaf ShrincsFullOracle.wotsPk
  apply head_bind
  unfold ShrincsFullOracle.wotsTops
  apply ofFn 34
  intro j
  unfold ShrincsFullOracle.prf
  refine ⟨.prf _ _ _,?_,_,rfl⟩
  trivial

def internal : Marked.Domain → Prop
  | .inl (.inr (.inr (.inl _))) => True
  | _ => False

private theorem translate (q : ShrincsRawOracle.TypedSpec.Domain) (hq : privateTyped q) :
    Head Marked internal (raw (ShrincsPrivateSigning.handler q)) := by
  cases q with
  | publicHash op => cases hq
  | prfmsg _ _ _ => cases hq
  | prf pk sk addr =>
    simp only [ShrincsPrivateSigning.handler,raw,world,liftM_bind,liftM_pure,simulateQ_bind,simulateQ_pure]
    exact ⟨.inl (.inr (.inr (.inl (ShrincsRawOracle.addressBytes addr)))),trivial,_,rfl⟩

theorem root : Head Marked internal (raw ShrincsPrivateSigning.root) := by
  obtain ⟨q,hq,k,eq⟩ := typed
  simp only [ShrincsPrivateSigning.root,ShrincsPrivateSigning.lower,eq,simulateQ_query_bind]
  change Head Marked internal (raw ((ShrincsPrivateSigning.handler q) >>= _))
  have bind_eq {α β : Type} (p : OracleComp SplitSpec α) (f : α → OracleComp SplitSpec β) :
      raw (p >>= f) = (raw p >>= fun a => raw (f a)) := by simp only [raw,world,liftM_bind,simulateQ_bind]
  rw [bind_eq]; exact head_bind (translate q hq) _

theorem keygen : Head Marked internal (raw ShrincsPrivateSigning.keygen) := by
  have he : raw ShrincsPrivateSigning.keygen = ShrincsBytes.pack <$> raw ShrincsPrivateSigning.root := by
    simp only [ShrincsPrivateSigning.keygen,raw,world,liftM_map,simulateQ_map]
  rw [he]; exact head_map root _

end ShrincsGolfCandidate.ShrincsSecurityKeygenHead
#print axioms ShrincsGolfCandidate.ShrincsSecurityKeygenHead.keygen
