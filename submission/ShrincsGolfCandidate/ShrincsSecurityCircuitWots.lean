import ShrincsGolfCandidate.ShrincsSecurityCircuitCache
import ShrincsGolfCandidate.ShrincsWotsSecurity
/-! Every honest WOTS+ chain prefix and public key in the reference is the lower half of its public circuit label. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCircuitWots
open ShrincsGolf SLHDSA OracleComp
open ShrincsSecurityHashSites ShrincsSecurityHashProgram ShrincsSecurityHashCircuit
open ShrincsSecurityCandidateTargets (wire)
open ShrincsWotsSecurity (rawPrimitives)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev Node := ShrincsSha2.Node
abbrev pub := ShrincsMachine.publicSeed

def secrets (hash : ShrincsGolf.Hash) (seed : Node) : Secrets :=
  fun s => (rawPrimitives hash).PRF pub seed (secretAddress s)

def label (hash : ShrincsGolf.Hash) (seed : Node) (v : Site) : Node := low (row hash (secrets hash seed) v)

theorem address_key (v : Site) : ShrincsSha2.primitives.core.adrsToKey (address v) = ShrincsRawOracle.addressBytes (address v) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed <;> cases v <;>
    simp [address,Adrs.isCanonical,Adrs.Fits,AddrType.ofCode] <;> omega

private theorem map_id {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem value (hash : ShrincsGolf.Hash) (v : Site) (xs : List Node) :
    low (hash (wire (coordinate v xs))) = (rawPrimitives hash).Tl pub (address v) xs := by
  simp only [Primitives.Tl,rawPrimitives,ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers,ShrincsRawOracle.handler,simulateQ_map,simulateQ_HasQuery_query,map_id,ShrincsRawOracle.output]
  rw [address_key]
  rfl

theorem equation (hash : ShrincsGolf.Hash) (seed : Node) (v : Site) :
    label hash seed v = (rawPrimitives hash).Tl pub (address v) (payload (secrets hash seed) (row hash (secrets hash seed)) v) := by
  unfold label
  rw [query_value,value]

def base (l : Fin 5) (t : BitVec 36) (k : BitVec 9) : Adrs := ⟨l.val,t.toNat,0,k.toNat,0,0⟩

theorem chain_prefix (hash : ShrincsGolf.Hash) (seed : Node) (l : Fin 5) (t : BitVec 36) (k : BitVec 9) (i : Fin 35) (j : Fin 15) :
    label hash seed (.chain l t k i j) = chain (rawPrimitives hash) pub (wotsChainAdrs (base l t k) i.val)
      ((rawPrimitives hash).PRF pub seed (wotsSkAdrs (base l t k) i.val)) 0 (j.val+1) := by
  obtain ⟨n,hn⟩ := j
  induction n with
  | zero => rw [equation,chain_succ,chain_zero]; rfl
  | succ n ih =>
    have prev := ih (by omega)
    rw [equation,chain_succ]
    change (rawPrimitives hash).F pub (address (.chain l t k i ⟨n+1,hn⟩)) (label hash seed (.chain l t k i ⟨n,by omega⟩)) = _
    rw [prev,Nat.zero_add]; rfl

theorem wots (hash : ShrincsGolf.Hash) (seed : Node) (l : Fin 5) (t : BitVec 36) (k : BitVec 9) :
    label hash seed (.wots l t k) = wotsPkGen (rawPrimitives hash) seed pub (base l t k) := by
  rw [equation,wotsPkGen_eq_tl,wotsPkGenTops_eq_ofFn,Vector.toList_ofFn]
  apply congrArg ((rawPrimitives hash).Tl pub (address (.wots l t k)))
  change (List.ofFn (fun i : Fin 35 => (Sum.inr (.chain l t k i 14) : Source))).map _ = List.ofFn _
  rw [List.map_ofFn]
  apply congrArg (fun f : Fin 35 → Node => List.ofFn f)
  funext i
  exact chain_prefix hash seed l t k i 14

end ShrincsGolfCandidate.ShrincsSecurityCircuitWots
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitWots.chain_prefix
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitWots.wots
