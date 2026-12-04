import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignSearchCost
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWork
import ShrincsGolfCandidate.Sparse2928.Proof.SparseGateBridge
open Sparse2928.Digits
namespace ShrincsGolfCandidate.Sparse2928.SignCost
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign QueryCost KeygenCost
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

/-- Count actual queries by their public weight on a single fixed random-oracle table. -/
def cost {α : Type} (w : Query→Nat) (h : Hash) (p : M α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => w q+next (h q)) p

theorem pure_cost {α : Type} (w : Query→Nat) (h : Hash) (x : α) : cost w h (pure x)=0 := rfl

theorem query_cost (w : Query→Nat) (h : Hash) (q : Query) : cost w h (V3.Spec.queryH q)=w q := rfl

theorem bind_cost {α β : Type} (w : Query→Nat) (h : Hash) (p : M α) (f : α→M β) :
    cost w h (p >>= f)=cost w h p + cost w h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [cost]
  | query_bind q p ih =>
    rw [bind_assoc,evalWithAnswerFn_bind]
    change w q+cost w h (p (h q) >>= f)=(w q+cost w h (p (h q)))+cost w h (f _)
    rw [ih,Nat.add_assoc];rfl

theorem at_hash {α : Type} {w : Query→Nat} {p : M α} {P : α→Nat→Prop} (h : Hash) (all : All w p P) :
    P (evalWithAnswerFn h p) (cost w h p) := by
  induction p using OracleComp.inductionOn generalizing P with
  | pure x => exact all
  | query_bind q f ih => exact ih (h q) (P:=fun x n => P x (w q+n)) (all (h q))

theorem exact_cost {α : Type} {w : Query→Nat} {p : M α} {n : Nat} (h : Hash) (e : Exact w p n) :
    cost w h p=n := at_hash h e

theorem search_trials {α : Type} (h : Hash) (b : Bool) (q : Nat→Query) (read : BitVec 256→Option α)
    (one : ∀ n,weight b (q n)=1) (fuel start : Nat) : cost (weight b) h (search q read fuel start)=
      V3.Spec.findCtrSteps (fun n => (read (h (q n))).isSome) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [search,bind_cost,query_cost,one,eval_queryH,V3.Spec.findCtrSteps]
    cases r : read (h (q start)) <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      if_false,if_true,pure_cost,Nat.add_zero,ih]

theorem message_gate (a : BitVec 256) : (SampleTape.decode a).isSome=_root_.Sparse2928.accepts none a := by
  simpa only [SampleTape.decode,DigestGate.read,Option.isSome_map,_root_.Sparse2928.accepts] using _root_.Sparse2928.gate_agrees a

theorem fts_trials (h : Hash) (sk : SecretKey) (m : Message)
    :
    cost (weight true) h (search (_root_.Sparse2928.ftsFor h sk m).query SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=
      (_root_.Sparse2928.ftsFor h sk m).steps h := by
  rw [search_trials h true (_root_.Sparse2928.ftsFor h sk m).query SampleTape.decode (fun _=>rfl)]
  unfold _root_.Sparse2928.Search.steps
  congr 1;funext n;exact message_gate _

theorem read_isSome (l : Fin 4) (a : BitVec 256) : (readDigits l a).isSome=_root_.Sparse2928.accepts (some l) a := by
  cases e : wotsAccept l (a.extractLsb' 0 64) (a.extractLsb' 64 64) <;> simp [readDigits,_root_.Sparse2928.accepts,e]

theorem upper_trials (h : Hash) (l : Fin 4) (root : BitVec 129) (leaf : Nat) (address : BitVec 64) :
    cost (weight true) h (search (fun c=>_root_.Sparse2928.wordQ l leaf c address root) (readDigits l)
      (_root_.Sparse2928.trialCount (some l)) 0)=(_root_.Sparse2928.wordSearch l leaf address root).steps h := by
  rw [search_trials h true (fun c=>_root_.Sparse2928.wordQ l leaf c address root) (readDigits l) (fun _=>rfl)]
  unfold _root_.Sparse2928.Search.steps
  congr 1;funext n;exact read_isSome l _

end ShrincsGolfCandidate.Sparse2928.SignCost
#print axioms ShrincsGolfCandidate.Sparse2928.SignCost.search_trials
