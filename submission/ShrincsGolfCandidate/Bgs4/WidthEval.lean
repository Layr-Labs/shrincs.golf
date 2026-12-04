import ShrincsGolfCandidate.Bgs4.WidthProjected

namespace ShrincsGolfCandidate.Bgs4.WidthEval
open ShrincsGolf Wire Scheme Security.Circuit

/-- Each PRF address returns the seeds of a pair of adjacent chains. -/
def seed (h : Hash) (sk : BitVec 128) (s : Seed) : BitVec 128 :=
  let i := match s with
    | .bgs _ _ _ leaf => leaf.val
    | .ht _ _ _ chain => chain.val
  (h (seedPrfQuery sk s)).extractLsb' (128 * (i % 2)) 128

def parent (sv : Seed → BitVec 128) (nv : Site → Node) : Label → Node
  | .inl z => seedNode (sv z)
  | .inr p => WidthAction.node p (nv p)

/-- Evaluate the raw node with projected parent outputs, cutting the DAG at depth n. -/
def raw (h : Hash) (sv : Seed → BitVec 128) : Nat → Site → Node
  | 0, _ => 0
  | n + 1, s => ansNode (h (siteQuery s ((parents s).map (parent sv (raw h sv n)))))

theorem stable (h : Hash) (sv : Seed → BitVec 128) (n m : Nat) (s : Site)
    (hn : labelDepth (.inr s) < n) (hm : labelDepth (.inr s) < m) :
    raw h sv n s = raw h sv m s := by
  induction n generalizing m s with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [raw]
      apply congrArg (fun xs => ansNode (h (siteQuery s xs)))
      apply List.map_congr_left
      intro z hz
      cases z with
      | inl z => rfl
      | inr p =>
        have hp := labelDepth_parent_lt s hz
        exact congrArg (WidthAction.node p) (ih m p (by omega) (by omega))

def assignment (h : Hash) (sk : BitVec 128) : CircuitVals where
  sv := seed (WidthProjected.hash h) sk
  nv s := raw h (seed (WidthProjected.hash h) sk) (labelDepth (.inr s) + 1) s
  nh _ := 0

private theorem consistent (h : Hash) (sk : BitVec 128) (s : Site) :
    (assignment h sk).nv s =
      ansNode (h (canonicalQuery (WidthAction.values (assignment h sk)) s)) := by
  unfold canonicalQuery
  change raw h _ (labelDepth (.inr s) + 1) s = _
  rw [raw]
  apply congrArg (fun xs => ansNode (h (siteQuery s xs)))
  apply List.map_congr_left
  intro z hz
  cases z with
  | inl z => rfl
  | inr p =>
    apply congrArg (WidthAction.node p)
    exact stable h _ _ _ p (labelDepth_parent_lt s hz) (by omega)

private theorem pair_even (i : Nat) : 2*i/2 = i := by omega
private theorem pair_odd (i : Nat) : (2*i+1)/2 = i := by omega

theorem agrees (h : Hash) (sk : BitVec 128) :
    AgreesOnCircuit (WidthProjected.hash h) sk (WidthAction.values (assignment h sk)) where
  prfBgsLo pos layer owner pair := by
    simp [assignment, seed, seedPrfQuery]
    rw [pair_even pair.val]
  prfBgsHi pos layer owner pair := by
    simp [assignment, seed, seedPrfQuery]
    rw [pair_odd pair.val]
  prfHtLo l tree leaf pair := by
    simp [assignment, seed, seedPrfQuery]
    rw [pair_even pair.val]
  prfHtHi l tree leaf pair hi := by
    simp [assignment, seed, seedPrfQuery]
    rw [pair_odd pair.val]
  site s := by
    let v := assignment h sk
    have hf := frame_siteQuery s ((parents s).map (labelNode (WidthAction.values v))) (List.length_map _)
    change frame (canonicalQuery (WidthAction.values v) s) = _ at hf
    change ansNode (WidthAction.reply WidthProjected.wots (canonicalQuery (WidthAction.values v) s) (h (canonicalQuery (WidthAction.values v) s))) =
      WidthAction.node s (v.nv s)
    rw [WidthAction.reply_frame _ hf,WidthAction.siteReply_node]
    exact congrArg (WidthAction.node s) (consistent h sk s).symm

#print axioms agrees
end ShrincsGolfCandidate.Bgs4.WidthEval
