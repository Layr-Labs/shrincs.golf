import ShrincsGolfCandidate.ShrincsSecurityReifiedTape
import ShrincsGolfCandidate.ShrincsSecurityDisclosureReceipt
/-! Every possible path of the actual trusted keygen, root and signer suffix
uses only a private seed-PRF address or a domain-zero public tree hash. -/
namespace ShrincsGolfCandidate.ShrincsSecurityTrustedFamilies
open ShrincsGolf SLHDSA OracleComp OracleSpec PerfectMerkleTree ShrincsFullOracle
open ShrincsPrivateEncoding (Input)
open ShrincsSecurityDomainRates (tag)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false

variable {I J α β : Type} {s : OracleSpec I} {t : OracleSpec J}

def Only (P : I → Prop) (p : OracleComp s α) : Prop := OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ v, next v) p

private theorem ret (P : I → Prop) (a : α) : Only (s:=s) P (pure a) := trivial
private theorem qry (P : I → Prop) (q : I) (ok : P q) : Only P (query (spec:=s) q : OracleComp s _) := ⟨ok,fun _ => trivial⟩
private theorem bind {P : I → Prop} {p : OracleComp s α} {k : α → OracleComp s β} (hp : Only P p) (hk : ∀ v, Only P (k v)) : Only P (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simpa using hk _
  | query_bind q k' ih => rw [bind_assoc]; exact ⟨hp.1,fun v => ih v (hp.2 v)⟩
private theorem vec {P : I → Prop} {n : Nat} (f : Fin n → OracleComp s α) (h : ∀ i, Only P (f i)) : Only P (Vector.ofFnM f) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; apply ret
  | succ n ih => rw [Vector.ofFnM_succ]; exact bind (ih _ (fun i => h i.castSucc)) (fun _ => bind (h _) (fun _ => ret _ _))
private theorem translate {P : I → Prop} {Q : J → Prop} (h : QueryImpl s (OracleComp t)) (p : OracleComp s α)
    (ok : ∀ i, P i → Only Q (h i)) (hp : Only P p) : Only Q (simulateQ h p) := by
  induction p using OracleComp.inductionOn with
  | pure v => simp [Only]
  | query_bind q k ih => rw [simulateQ_query_bind]; exact bind (ok q hp.1) (fun v => ih v (hp.2 v))

private theorem rootM {P : I → Prop} (l : Nat → OracleComp s α) (h : Nat → Nat → α → α → OracleComp s α)
    (hl : ∀ i, Only P (l i)) (hh : ∀ n i x y, Only P (h n i x y)) (n i : Nat) : Only P (merkleRootM l h n i) := by
  induction n generalizing i with
  | zero => exact hl _
  | succ n ih => exact bind (ih _) (fun _ => bind (ih _) (fun _ => hh ..))
private theorem auth {P : I → Prop} (l : Nat → OracleComp s α) (h : Nat → Nat → α → α → OracleComp s α)
    (hl : ∀ i, Only P (l i)) (hh : ∀ n i x y, Only P (h n i x y)) (n i : Nat) : Only P (intrinsicAuthPathM l h i n) := by
  induction n with
  | zero => apply ret
  | succ n ih => exact bind ih (fun _ => bind (rootM l h hl hh _ _) (fun _ => ret _ _))

private theorem addressed {P : I → Prop} {shape : BinaryTree.Skeleton}
    (h : BinaryTree.SkeletonInternalIndex shape → α → α → OracleComp s α) (hh : ∀ a x y, Only P (h a x y))
    (i : BinaryTree.SkeletonLeafIndex shape) (x : α) (path : List.Vector α i.depth) :
    Only P (AddressedMerkleTree.getPutativeRootAddressedM h i x path) := by
  induction i with
  | ofLeaf => apply ret
  | ofLeft idx ih => exact bind (ih _ (fun a l r => hh _ l r) _) (fun _ => hh ..)
  | ofRight idx ih => exact bind (ih _ (fun a l r => hh _ l r) _) (fun _ => hh ..)
private theorem climb {P : I → Prop} (h : Nat → Nat → α → α → OracleComp s α) (hh : ∀ n i x y, Only P (h n i x y))
    (i : Nat) (x : α) (path : List α) : Only P (climbM h i x path) := addressed _ (fun a l r => hh _ _ l r) _ _ _

variable {p : Params} (c : CorePrimitives p)
def tree : (publicHashSpec c).Domain → Prop | .thash .. => True | .hmsg .. => False
def trusted : (spec c).Domain → Prop | .publicHash w => tree c w | .prf .. => True | .prfmsg .. => False

private theorem chain_ok (pk : c.PkSeed) (a : Adrs) (x : c.Y) (i n : Nat) : Only (tree c) (chainM c pk a x i n : OracleComp (publicHashSpec c) _) := by
  induction n with
  | zero => apply ret
  | succ n ih => exact bind ih (fun _ => qry _ _ trivial)

private theorem public_ok {α : Type} (p : OracleComp (publicHashSpec c) α) (h : Only (tree c) p) : Only (trusted c) (publicProgram c p) :=
  translate _ _ (fun i hi => qry _ _ hi) h
private theorem prf_ok (pk : c.PkSeed) (sk : c.SkSeed) (a : Adrs) : Only (trusted c) (prf c pk sk a) := qry _ _ trivial
private theorem ph (pk : c.PkSeed) (a : Adrs) (xs : List c.Y) : Only (tree c) (PublicHash.tl c pk a xs : OracleComp (publicHashSpec c) _) := qry _ _ trivial

private theorem forest (md : List SLHDSA.Byte) (sk : c.SkSeed) (pk : c.PkSeed) (a : Adrs) : Only (trusted c) (forsSignature c md sk pk a) := by
  apply vec; intro i
  apply bind (auth _ _ (fun j => bind (prf_ok ..) (fun x => public_ok c _ (ph c _ _ [x]))) (fun n j x y => public_ok c _ (ph c _ _ [x,y])) _ _)
  intro path; exact bind (prf_ok ..) (fun _ => ret _ _)
private theorem recover_f (sig : ForsSigCore p c) (md : List SLHDSA.Byte) (pk : c.PkSeed) (a : Adrs) :
    Only (tree c) (forsPkFromSigM c sig md pk a : OracleComp (publicHashSpec c) _) := by
  apply bind (vec _ (fun i => bind (ph c _ _ _) (fun _ => climb _ (fun n j x y => ph c _ _ [x,y]) _ _ _)))
  intro roots; exact ph ..
private theorem wots_pk (sk : c.SkSeed) (pk : c.PkSeed) (a : Adrs) : Only (trusted c) (wotsPk c sk pk a) := by
  apply bind (vec _ (fun i => bind (prf_ok ..) (fun _ => public_ok c _ (chain_ok ..))))
  intro tops; exact public_ok c _ (ph ..)
private theorem xmss_root (sk : c.SkSeed) (pk : c.PkSeed) (a : Adrs) : Only (trusted c) (xmssRoot c sk pk a) :=
  rootM _ _ (fun _ => wots_pk ..) (fun _ _ x y => public_ok c _ (ph c _ _ [x,y])) _ _
private theorem xmss_sig (msg : c.Y) (sk : c.SkSeed) (pk : c.PkSeed) (a : Adrs) (i : Nat) : Only (trusted c) (xmssSignature c msg sk pk a i) := by
  apply bind (auth _ _ (fun j => wots_pk ..) (fun z j x y => public_ok c _ (ph c _ _ [x,y])) _ _)
  intro path; exact bind (vec _ (fun j => bind (prf_ok ..) (fun _ => public_ok c _ (chain_ok ..)))) (fun _ => ret _ _)
private theorem recover_x (i : Nat) (sig : XmssSig p c) (msg : c.Y) (pk : c.PkSeed) (a : Adrs) :
    Only (tree c) (xmssPkFromSigM c i sig msg pk a : OracleComp (publicHashSpec c) _) := by
  apply bind (bind (vec _ (fun i => chain_ok c _ _ _ _ _)) (fun _ => ph c _ _ _))
  intro leaf; exact climb _ (fun n j x y => ph c _ _ [x,y]) _ _ _

private theorem layers (vp : ValidatedParams) (c : CorePrimitives vp.params) (sk : c.SkSeed) (pk : c.PkSeed)
    (fin : Bool) (pos : LayerPosition vp) (n : Nat) (length : pos.layer.val+n=vp.params.d) (m : c.Y) :
    Only (trusted c) (signLayers vp c sk pk fin pos n length m) := by
  induction n using Nat.twoStepInduction generalizing fin pos m with
  | zero => apply ret
  | one =>
    unfold signLayers; apply bind (xmss_sig ..); intro sig
    cases fin with
    | false => apply ret
    | true => exact bind (public_ok c _ (recover_x ..)) (fun _ => ret _ _)
  | more n ih1 ih2 =>
    unfold signLayers; apply bind (xmss_sig ..); intro sig
    apply bind (public_ok c _ (recover_x ..)); intro root
    exact bind (ih2 _ _ _ _) (fun _ => ret _ _)

def family : Input → Prop | .inr (.inl _) => True | .inl q => tag q=0 | _ => False

private theorem down {α : Type} (p : ShrincsCompactOracle.Program α) (hp : Only (trusted ShrincsSha2.primitives.core) p) :
    Only family (ShrincsPrivateSigning.lower p) := by
  apply translate ShrincsPrivateSigning.handler _ _ hp
  intro q h; cases q with
  | publicHash q =>
    cases q with
    | hmsg _ _ _ _ => cases h
    | thash pk a xs =>
      simp only [ShrincsPrivateSigning.handler,ShrincsPrivateSigning.embed,ShrincsRawOracle.handler]
      rw [simulateQ_map,simulateQ_HasQuery_query,map_eq_pure_bind]; apply bind (qry _ _ _) (fun _ => ret _ _)
      exact ShrincsRawEncoding.kind_request (.publicHash (.thash pk a xs))
  | prf _ _ _ => exact bind (qry _ _ trivial) (fun _ => ret _ _)
  | prfmsg _ _ _ => cases h

theorem source (d : ShrincsSecurityExposure.Disclosure) : Only family (ShrincsSecurityDisclosureReceipt.source d) := by
  cases d with
  | keygen =>
    change Only family (ShrincsBytes.pack <$> ShrincsPrivateSigning.root)
    rw [map_eq_pure_bind]; exact bind (down _ (xmss_root ..)) (fun _ => ret _ _)
  | root => exact down _ (xmss_root ..)
  | signature r d =>
    apply down; apply bind (forest ..); intro f
    apply bind (public_ok _ _ (recover_f ..)); intro root
    apply bind (layers ..); intro ht; apply ret

end ShrincsGolfCandidate.ShrincsSecurityTrustedFamilies
#print axioms ShrincsGolfCandidate.ShrincsSecurityTrustedFamilies.source
