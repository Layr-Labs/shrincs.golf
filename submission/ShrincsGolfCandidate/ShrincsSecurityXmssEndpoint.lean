import ShrincsGolfCandidate.ShrincsSecurityWotsEndpoint
import ShrincsGolfCandidate.ShrincsSecurityLayerTrajectory
/-! At a joined XMSS layer, identify its WOTS computation or a specific internal hash on the two verification paths. -/
namespace ShrincsGolfCandidate.ShrincsSecurityXmssEndpoint
open SLHDSA ShrincsWotsSecurity ShrincsSecurityClimbQueries ShrincsSecurityForsEndpoint

abbrev Node := ShrincsSha2.Node
abbrev Sig (hash : ShrincsGolf.Hash) := XmssSig ShrincsSha2.params (rawPrimitives hash).core

def leaf (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (i : Nat) (m : Node) (s : Sig hash) : Node :=
  wotsPkFromSig (rawPrimitives hash) s.wots m pk (wotsLeafAdrs a i)

def path (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (i : Nat) (m : Node) (s : Sig hash) :=
  calls (xmssNodeHash (rawPrimitives hash) pk a) s.auth.toList 0 i (leaf hash pk a i m s)

def result (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (i : Nat) (m m' : Node) (s s' : Sig hash) : Prop :=
  ShrincsSecurityWotsEndpoint.result hash pk (wotsLeafAdrs a i) m m' s.wots s'.wots ∨
  ∃ q ∈ path hash pk a i m s, ∃ t ∈ path hash pk a i m' s', q.height=t.height ∧ q.index=t.index ∧
    Hit hash pk (xmssNodeAdrs a q.height q.index) [q.left,q.right] [t.left,t.right]

private theorem node_hit (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs)
    (q t : Call Node) (hh : q.height=t.height) (hi : q.index=t.index) (diff : q ≠ t)
    (same : eval (xmssNodeHash (rawPrimitives hash) pk a) q = eval (xmssNodeHash (rawPrimitives hash) pk a) t) :
    Hit hash pk (xmssNodeAdrs a q.height q.index) [q.left,q.right] [t.left,t.right] := by
  cases q with | mk h i l r =>
    cases t with | mk h' i' l' r' =>
      dsimp only at hh hi
      subst h' i'
      apply raw_public_collision
      · intro hlist
        simp only [List.cons.injEq,and_true] at hlist
        exact diff (by rw [hlist.1,hlist.2])
      · exact same

theorem classify (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (i : Nat) (m m' : Node) (s s' : Sig hash)
    (hd : (m,s) ≠ (m',s')) (same : xmssPkFromSig (rawPrimitives hash) i s m pk a = xmssPkFromSig (rawPrimitives hash) i s' m' pk a) :
    result hash pk a i m m' s s' := by
  by_cases eq : (leaf hash pk a i m s,s.auth.toList) = (leaf hash pk a i m' s',s'.auth.toList)
  · left
    apply ShrincsSecurityWotsEndpoint.classify hash pk (wotsLeafAdrs a i) m m' s.wots s'.wots _ (congrArg Prod.fst eq)
    intro hw
    have hm : m = m' := congrArg Prod.fst hw
    have hsig : s.wots = s'.wots := congrArg Prod.snd hw
    have ha : s.auth = s'.auth := Vector.toList_inj.mp (congrArg Prod.snd eq)
    have hs : s = s' := by cases s; cases s'; cases hsig; cases ha; rfl
    exact hd (Prod.ext hm hs)
  · right
    have roots := (xmssPkFromSig_eq_climb (rawPrimitives hash) i s m pk a).symm.trans
      (same.trans (xmssPkFromSig_eq_climb (rawPrimitives hash) i s' m' pk a))
    obtain ⟨q,hq,t,ht,hh,hi,ne,he⟩ := opening (xmssNodeHash (rawPrimitives hash) pk a) i _ _ _ _ (by simp) eq roots
    exact ⟨q,hq,t,ht,hh,hi,node_hit hash pk a q t hh hi ne he⟩
end ShrincsGolfCandidate.ShrincsSecurityXmssEndpoint
#print axioms ShrincsGolfCandidate.ShrincsSecurityXmssEndpoint.classify
