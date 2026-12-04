import ShrincsGolfCandidate.Sparse2928.Proof.SparseModel
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTables

namespace Sparse2928
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Requests Spec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000

structure Search (k : Option (Fin 4)) where
  query : Nat → Query
  bounded : ∀ i, (query i).1 < 6
  injective : Function.Injective (fun i : Fin (trialCount k) => query i.val)
  domain : ∀ i, grindDomain k (query i)

def ftsFor (h : Hash) (sk : SecretKey) (msg : Message) : Search none where
  query i := digestQ i ((h (saltQ (sk.extractLsb' 0 128) msg)).extractLsb' 0 128) msg
  bounded _ := by change 0<6; decide
  injective := digest_inj _ _
  domain _ := digest_domain _ _ _

/-- Roots are evaluated using the salt/PRF/ordinary-node hash domains exclusively. -/
abbrev Roots := GuidedHash → SecretKey → (l : Fin 4) → Fin (layerPositions l) → BitVec 129

def wordSearch (l : Fin 4) (leaf : Nat) (address : BitVec 64) (label : BitVec 129) : Search (some l) where
  query i := wordQ l leaf i address label
  bounded _ := by change 0<6; decide
  injective := word_inj l leaf address label
  domain i := word_domain l leaf i address label

def wotsFor (roots : Roots) (h : Hash) (sk : SecretKey) (l : Fin 4) (p : Fin (layerPositions l)) :
    Search (some l) :=
  wordSearch l (p.val % 2^Sparse2928.Digits.htH l) (BitVec.ofNat 64 (p.val / 2^Sparse2928.Digits.htH l))
    (roots (residual h) sk l p)

def Search.pred {k : Option (Fin 4)} (s : Search k) (h : Hash) (i : Nat) : Bool :=
  accepts k (h (s.query i))

def Search.ctr {k : Option (Fin 4)} (s : Search k) (h : Hash) : Option Nat :=
  findCtrAux (s.pred h) (trialCount k) 0

def Search.steps {k : Option (Fin 4)} (s : Search k) (h : Hash) : Nat :=
  findCtrSteps (s.pred h) (trialCount k) 0

def Search.coord {k : Option (Fin 4)} (s : Search k) (i : Fin (trialCount k)) : BoundedQuery :=
  Sparse2928.bounded (s.query i.val) (s.bounded i.val)

theorem Search.coord_injective {k : Option (Fin 4)} (s : Search k) :
    Function.Injective s.coord :=
  fun _ _ he => s.injective (congrArg asQuery he)

theorem Search.answer_eq {k : Option (Fin 4)} (s : Search k) (f : FinHash)
    (i : Fin (trialCount k)) : extend ∅ f (s.query i.val) = f (s.coord i) := by
  simp [extend, s.bounded, Search.coord]

theorem Search.pred_congr {k : Option (Fin 4)} (s : Search k) {h g : Hash}
    (he : ∀ q, grindDomain k q → h q = g q) : s.pred h = s.pred g := by
  funext i
  simp only [Search.pred, he _ (s.domain i)]

theorem Search.pred_merge_other {k : Option (Fin 4)} (s : Search k) (f g : FinHash) :
    s.pred (extend ∅ (merge other f g)) = s.pred (extend ∅ g) := by
  apply s.pred_congr
  intro q hq
  simp [answer_merge, grind_other hq]

theorem residual_merge (f g : FinHash) : residual (extend ∅ (merge other f g)) = residual (extend ∅ f) := by
  classical
  funext q
  simp only [residual,answer_merge,decide_eq_true q.property,if_true]

theorem ftsFor_merge (f g : FinHash) (sk : SecretKey) (msg : Message) :
    ftsFor (extend ∅ (merge other f g)) sk msg = ftsFor (extend ∅ f) sk msg := by
  classical
  unfold ftsFor
  simp only [answer_merge,decide_eq_true (salt_other _ _), if_true]

theorem wotsFor_merge (roots : Roots) (f g : FinHash) (sk : SecretKey) (l : Fin 4)
    (t : Fin (layerPositions l)) :
    wotsFor roots (extend ∅ (merge other f g)) sk l t = wotsFor roots (extend ∅ f) sk l t := by
  exact congrArg (fun r : GuidedHash => wordSearch l (t.val % 2^Sparse2928.Digits.htH l)
    (BitVec.ofNat 64 (t.val / 2^Sparse2928.Digits.htH l)) (roots r sk l t)) (residual_merge f g)

theorem Search.uniform_trials {k : Option (Fin 4)} (s : Search k) :
    𝒮[(fun f => f ∘ s.coord) <$> drawTable] = 𝒮[$ᵗ (Fin (trialCount k) → BitVec 256)] := by
  classical
  rw [map_eq_bind_pure_comp]
  unfold drawTable
  exact @evalSPMF_uniformSample_map_comp_injective (Fin (trialCount k)) BoundedQuery (BitVec 256)
    _ _ _ _ _ _ tableSampler _ s.coord_injective

theorem findCtr_none (p : Nat → Bool) (n start : Nat) :
    findCtrAux p n start = none ↔ ∀ i : Fin n, p (start + i.val) = false := by
  induction n generalizing start with
  | zero => simp [findCtrAux]
  | succ n ih =>
    rw [findCtrAux, Fin.forall_fin_succ]
    cases h : p start <;>
      simp [h, ih, Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]

theorem Search.ctr_none {k : Option (Fin 4)} (s : Search k) (f : FinHash) :
    s.ctr (extend ∅ f) = none ↔ ∀ i, accepts k (f (s.coord i)) ≠ true := by
  rw [Search.ctr, findCtr_none]
  simp only [Nat.zero_add]
  simp only [Search.pred, s.answer_eq, Bool.not_eq_true]



end Sparse2928
