import ShrincsGolfCandidate.Caps2833.Verify.LayerProduct
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.OracleProgram
open ShrincsGolf Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem decoded {h : Hash} {raw : Wire.Raw} {msg : Message} {v : Forest.Verified}
    (valid:Forest.verifyForest h raw msg=some v) :
    v.decoded.route=route v.decoded.position ∧ Wire.decode v.decoded.route raw=some v.material := Forest.verifyForest_valid h raw msg v valid

theorem blocks (h : Hash) (pk : PublicKey) (msg : Message) (raw : Wire.Raw) :
    qBlocks h (program pk msg raw)≤2323 := by
  have fee:=Forest.verifyForest_blocks h raw msg
  change qBlocks h (Forest.verifyForestM raw msg)=_ at fee
  rw [program,qBlocks_bind,fee,Forest.verifyForest_eval]
  cases hit:Forest.verifyForest h raw msg with
  | none=>change 1+0≤2323;decide
  | some v=>
    let m:=HtOracle.verify v.decoded.position v.claim (htNodes v.decoded.route v.material)
    change (if v.decoded.route then 526 else 524)+qBlocks h (m >>= _)≤2323
    have shape: v.decoded.route=route v.decoded.position:=(decoded hit).1
    have limit:=OracleCosts.ht_bound h v.decoded.position v.claim v.material
    rw [←shape] at limit
    change qBlocks h m≤_ at limit
    have numeric:(if v.decoded.route then 526 else 524)+qBlocks h m≤2323:=by
      cases r:v.decoded.route <;> rw [r] at limit <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega
    rw [qBlocks_bind]
    cases evalWithAnswerFn h m <;> simpa only [qBlocks_pure,Nat.add_zero] using numeric

#print axioms blocks
end ShrincsGolfCandidate.Caps2833.Verify.OracleProgram
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.QuerySizes
open ShrincsGolf OracleComp OracleSpec Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Spec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev ask (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

private theorem asked (q : Query) (small:q.1<6) : AllQueriesBounded (ask q) := ⟨small,fun _=>trivial⟩

private theorem forestNode (a b c d : Nat) (k : Bool) : AllQueriesBounded (ask (Forest.nodeQuery a b c d k)) := by
  apply asked
  cases k <;> change 0<6 <;> decide

private theorem fold {α β : Type} (f : α → β → OracleComp HashSpec α) (xs : List β) (start : α)
    (each:∀a b,AllQueriesBounded (f a b)) : AllQueriesBounded (xs.foldlM f start) := by
  induction xs generalizing start with
  | nil=>exact trivial
  | cons x xs ih=>exact allQueriesBounded_bind (each start x) ih

private theorem walk (pos tag shift n i v : Nat) : AllQueriesBounded (Forest.chainM ask pos tag shift i v n) := by
  induction n generalizing i v with
  | zero=>exact trivial
  | succ n ih=>exact allQueriesBounded_bind (forestNode _ _ _ _ _) (fun _=>ih _ _)

private theorem row (d : Forest.Decoded) (op : Nat→Nat) (v : Nat) (r : Fin 12) :
    AllQueriesBounded (Forest.rowM ask d op v r) := by
  unfold Forest.rowM
  dsimp only
  split <;> apply allQueriesBounded_bind
  all_goals first | apply walk | exact trivial | skip
  all_goals
    intro g
    apply allQueriesBounded_bind (forestNode _ _ _ _ _)
    intro first
    apply fold
    intro a b
    apply allQueriesBounded_bind (walk _ _ _ _ _ _)
    intro left
    apply allQueriesBounded_bind (walk _ _ _ _ _ _)
    intro right
    apply allQueriesBounded_bind (forestNode _ _ _ _ _)
    intro _;exact trivial

private theorem finish (d : Forest.Decoded) (op : Nat → Nat) (j limit cur n : Nat) :
    AllQueriesBounded (Forest.finishM ask d op j limit cur n) := by
  induction n generalizing j cur with
  | zero=>exact trivial
  | succ n ih=>
    unfold Forest.finishM
    apply allQueriesBounded_bind (forestNode _ _ _ _ _)
    intro _
    split <;>first|exact trivial|apply ih

theorem forest (msg : Message) (raw : Wire.Raw) : AllQueriesBounded (Forest.verifyForestM raw msg) := by
  unfold Forest.verifyForestM
  apply allQueriesBounded_bind (asked _ (by change 0<6;decide))
  intro value
  cases h:Forest.decode value with
  | none=>exact trivial
  | some d=>
    dsimp only
    cases decoded:Wire.decode d.route raw with
    | none=>exact trivial
    | some m=>
      dsimp only
      apply allQueriesBounded_bind
      · unfold Forest.verifyM Forest.verifyWith
        apply allQueriesBounded_bind (fold _ _ _ (row d _))
        intro a
        exact finish d _ _ _ a _
      · intro _;exact trivial

private theorem chain (l lf tree i n step v : Nat) : AllQueriesBounded (HtOracle.chain l lf tree i n step v) := by
  induction n generalizing step v with
  | zero=>exact trivial
  | succ n ih=>exact allQueriesBounded_bind (asked _ (by change 0<6;decide)) (fun _=>ih _ _)

private theorem ends (r : Bool) (l tree lf rank : Nat) (xs : List Nat) : AllQueriesBounded (HtOracle.ends r l tree lf rank xs) := by
  have v {α β : Type} (f : α → OracleComp HashSpec β) (ys : List α) (valid:∀a,AllQueriesBounded (f a)) :
      AllQueriesBounded (HtOracle.vector f ys) := by
    induction ys with
    | nil=>exact trivial
    | cons h t ih=>exact allQueriesBounded_bind (valid h) (fun _=>allQueriesBounded_bind ih (fun _=>trivial))
  exact v _ _ (fun _=>chain _ _ _ _ _ _ _)

private theorem climb (l tree : Nat) (xs : List Nat) (d i : Nat) (v : Dig) : AllQueriesBounded (HtOracle.climb l tree xs d i v) := by
  induction xs generalizing d i v with
  | nil=>exact trivial
  | cons x xs ih=>
    unfold HtOracle.climb
    apply allQueriesBounded_bind (asked _ (by split <;> change 0<6 <;> decide))
    intro _;apply ih

theorem opening (p : Position) (l : Fin 4) (v : Dig) (o : Opening) : AllQueriesBounded (HtOracle.opening p l v o) := by
  unfold HtOracle.opening
  apply allQueriesBounded_bind (asked _ (by change 0<6;decide))
  intro raw
  cases hit:readRank (params (route p) l.val) (project 112 raw) with
  | none=>exact trivial
  | some pair=>
    cases pair with
    | mk carry rank=>
      dsimp only
      split
      · exact trivial
      · apply allQueriesBounded_bind (ends _ _ _ _ _ _)
        intro values
        apply allQueriesBounded_bind (asked _ (by change 5<6;decide))
        intro value
        exact allQueriesBounded_bind (climb _ _ _ _ _ value) (fun _=>trivial)

private theorem bindSome {α β : Type} {m : OracleComp HashSpec (Option α)} {f : α→OracleComp HashSpec (Option β)}
    (main:AllQueriesBounded m) (tail:∀a,AllQueriesBounded (f a)) : AllQueriesBounded (HtOracle.bindSome m f) := by
  apply allQueriesBounded_bind main
  intro o;cases o with
  | none => exact trivial
  | some a => exact tail a

theorem ht (p : Position) (v : Dig) (s : HT) : AllQueriesBounded (HtOracle.verify p v s) :=
  bindSome (opening _ _ _ _) (fun _=>bindSome (opening _ _ _ _) (fun _=>
    bindSome (opening _ _ _ _) (fun _=>opening _ _ _ _)))

#print axioms forest
#print axioms ht
end ShrincsGolfCandidate.Caps2833.Verify.QuerySizes
end
