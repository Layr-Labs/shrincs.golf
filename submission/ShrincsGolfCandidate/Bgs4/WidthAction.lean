import ShrincsGolfCandidate.Bgs4.WidthEdges
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

namespace ShrincsGolfCandidate.Bgs4.WidthAction
open ShrincsGolf OracleComp OracleSpec
open Wire Scheme Security.Circuit

instance (s : Site) : Decidable (WidthEdges.narrow s) := by
  cases s <;> unfold WidthEdges.narrow <;> infer_instance

/-- A site keeps its prescribed low bits. PRF seed halves never pass through this map. -/
def node (s : Site) (n : Node) : Node :=
  if WidthEdges.narrow s then seedNode (nodeLo n) else n

def values (v : CircuitVals) : CircuitVals := {v with nv := fun s => node s (v.nv s)}

@[simp] theorem values_sv (v : CircuitVals) : (values v).sv = v.sv := rfl
@[simp] theorem values_nh (v : CircuitVals) : (values v).nh = v.nh := rfl
@[simp] theorem values_nv (v : CircuitVals) (s : Site) : (values v).nv s = node s (v.nv s) := rfl

theorem node_narrow {s : Site} (hs : WidthEdges.narrow s) (n : Node) :
    node s n = seedNode (nodeLo n) := if_pos hs

theorem node_wide {s : Site} (hs : ¬WidthEdges.narrow s) (n : Node) :
    node s n = n := if_neg hs

@[simp] theorem node_lo (s : Site) (n : Node) : nodeLo (node s n) = nodeLo n := by
  unfold node; split <;> simp [seedNode, nodeLo_mkNode]

/-- Reinstate a true 256-bit reply at the program boundary, retaining every unconsumed bit. -/
def siteReply (s : Site) (raw : BitVec 256) : BitVec 256 :=
  combineSiteAns (node s (ansNode raw)) (raw.extractLsb' 129 127)

@[simp] theorem siteReply_node (s : Site) (raw : BitVec 256) :
    ansNode (siteReply s raw) = node s (ansNode raw) := ansNode_combineSiteAns _ _

@[simp] theorem siteReply_hi (s : Site) (raw : BitVec 256) :
    (siteReply s raw).extractLsb' 129 127 = raw.extractLsb' 129 127 :=
  extractHi_combineSiteAns _ _

theorem siteReply_wide {s : Site} (hs : ¬WidthEdges.narrow s) (raw : BitVec 256) :
    siteReply s raw = raw := by
  rw [siteReply,node_wide hs]
  exact splitSiteAns.left_inv raw

abbrev WotsFilter := Nat → BitVec 256 → BitVec 256

def wotsLayer (q : Query) : Nat := ((unpackWord q.2 0).toNat / 256) % 16

theorem wotsLayer_wire (l tr lf c : Nat) (nd : Node) :
    wotsLayer (wireHWots l tr lf c nd) = l % 16 := by
  have hw0 : unpackWord (wireHWots l tr lf c nd).2 0 =
      BitVec.ofNat 64 (TAG_H_WOTS + l % 16 * 2^8 + lf % 4096 * 2^12 +
          c % 2^24 * 2^24 + nodeHiBit nd * 2^48) := by
    rw [wireHWots, query_word 1 (by decide) _ (by decide)]; rfl
  rw [wotsLayer,hw0,BitVec.toNat_ofNat]
  unfold TAG_H_WOTS
  omega

/-- Site normalization is private to the consuming program. The external oracle observes the
    original bytes and returns its full 256-bit reply. -/
def reply (f : WotsFilter) (q : Query) (raw : BitVec 256) : BitVec 256 :=
  if queryTag q = TAG_H_WOTS then f (wotsLayer q) raw else
    match frame q with
    | some (s, _) => siteReply s raw
    | none => raw

def hash (f : WotsFilter) (h : Hash) : Hash := fun q => reply f q (h q)

theorem reply_frame (f : WotsFilter) {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s,xs)) (raw : BitVec 256) : reply f q raw = siteReply s raw := by
  have ht := queryTag_eq_zero_of_frame hf
  simp [reply,ht,hf,TAG_CIRCUIT,TAG_H_WOTS]

theorem reply_other (f : WotsFilter) {q : Query}
    (hc : queryTag q ≠ TAG_CIRCUIT) (hw : queryTag q ≠ TAG_H_WOTS) (raw : BitVec 256) :
    reply f q raw = raw := by
  cases hf : frame q with
  | none => simp [reply,hw,hf]
  | some p => exact False.elim (hc (queryTag_eq_zero_of_frame hf))

theorem reply_wots (f : WotsFilter) (l tr lf c : Nat) (nd : Node) (raw : BitVec 256) :
    reply f (wireHWots l tr lf c nd) raw = f (l % 16) raw := by
  simp [reply, queryTag_wireHWots, wotsLayer_wire]

/-- Adapt a hash-oracle program without introducing, duplicating or removing queries. -/
def run {α : Type} (f : WotsFilter) (p : OracleComp HashSpec α) : OracleComp HashSpec α :=
  OracleComp.construct pure (fun q _ next => HashSpec.query q >>= fun raw => next (reply f q raw)) p

@[simp] theorem run_pure {α : Type} (f : WotsFilter) (x : α) : run f (pure x) = pure x := rfl

theorem run_query_bind {α : Type} (f : WotsFilter) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    run f (HashSpec.query q >>= k) =
      (hQuery q >>= fun raw => run f (k (reply f q raw))) := rfl

@[simp] theorem eval_run {α : Type} (f : WotsFilter) (h : Hash) (p : OracleComp HashSpec α) :
    evalWithAnswerFn h (run f p) = evalWithAnswerFn (hash f h) p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih => exact ih (reply f q (h q))

theorem blocks_run {α : Type} (f : WotsFilter) (h : Hash) (p : OracleComp HashSpec α) :
    compBlocks h (run f p) = compBlocks (hash f h) p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih => exact congrArg (q.blocks + ·) (ih (reply f q (h q)))

theorem calls_run {α : Type} (f : WotsFilter) (h : Hash) (p : OracleComp HashSpec α) :
    Security.FiniteTable.calls h (run f p) = Security.FiniteTable.calls (hash f h) p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih => exact congrArg (1 + ·) (ih (reply f q (h q)))

/-- Each element is the complete raw SHA query, in execution order. -/
def trace {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem trace_run {α : Type} (f : WotsFilter) (h : Hash) (p : OracleComp HashSpec α) :
    trace h (run f p) = trace (hash f h) p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih => exact congrArg (q :: ·) (ih (reply f q (h q)))

end ShrincsGolfCandidate.Bgs4.WidthAction
