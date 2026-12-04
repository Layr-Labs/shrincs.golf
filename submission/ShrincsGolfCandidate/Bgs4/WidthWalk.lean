import ShrincsGolfCandidate.Bgs4.WidthLongPath
namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

abbrev Counters := Fin D_LAYERS → BitVec 24
abbrev ReadNodes := List Bool → Fin TOTAL_NODES → Node

def tryWord (h : Hash) (cs : Counters) (n pos : Nat) (nd : Node) : Option WotsDigits :=
  let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
  WidthBook.decode l.val (h (wireHWots l.val (pos/2^htHeight l.val)
    (pos%2^htHeight l.val) (cs l).toNat nd))

def treeOutput (h : Hash) (n pos : Nat) (cw : WotsDigits) (ns : Fin TOTAL_NODES → Node) : Node :=
  let l := D_LAYERS-(n+1)
  evalWithAnswerFn (WidthProjected.hash h) (verifyTreeM l (pos/2^htHeight l) (pos%2^htHeight l)
    (htHeight l) (htVf cw) (sliceNodes ns (htSigBase l) (htL l))
    (sliceNodes ns (htSigBase l+htL l) (htHeight l)))

def walkStep (h : Hash) (cs : Counters) (read : ReadNodes) (n pos : Nat) (nd : Node) (fs : List Bool) :
    Option (Node × List Bool) := do
  let cw ← tryWord h cs n pos nd
  let g := fs ++ WidthFlags.ht (D_LAYERS-(n+1)) cw
  pure (treeOutput h n pos cw (read g),g)

def walk (h : Hash) (cs : Counters) (read : ReadNodes) :
    Nat → Nat → Node → List Bool → Option (Node × List Bool)
  | 0, _, nd, fs => some (nd,fs)
  | n+1,pos,nd,fs => do
    let (root,g) ← walkStep h cs read n pos nd fs
    walk h cs read n (pos/2^htHeight (D_LAYERS-(n+1))) root g

theorem walkStep_shape (h cs read n pos nd fs root g) (hr : n+1≤D_LAYERS)
    (hlen : fs.length=htSigBase (D_LAYERS-(n+1)))
    (hw : walkStep h cs read n pos nd fs=some (root,g)) :
    (∃ extra,g=fs++extra) ∧ g.length=htSigBase (D_LAYERS-n) := by
  unfold walkStep at hw
  cases hd : tryWord h cs n pos nd with
  | none => rw [hd] at hw;cases hw
  | some cw =>
    rw [hd] at hw; cases hw
    exact ⟨⟨_,rfl⟩,by rw [List.length_append,hlen,WidthFlags.ht_len];exact next_len n hr⟩

theorem walkStep_congr (h cs) (a b : ReadNodes) (n pos nd fs root g)
    (hs : ∀ i k, i+k ≤ g.length → sliceNodes (a g) i k = sliceNodes (b g) i k)
    (hr : n+1 ≤ D_LAYERS) (hl : fs.length = htSigBase (D_LAYERS-(n+1)))
    (ha : walkStep h cs a n pos nd fs = some (root,g)) :
    walkStep h cs b n pos nd fs = some (root,g) := by
  unfold walkStep at ha ⊢
  cases hd : tryWord h cs n pos nd with
  | none => rw [hd] at ha;cases ha
  | some cw =>
    rw [hd] at ha
    cases ha
    let l := D_LAYERS-(n+1)
    have hlen : (fs++WidthFlags.ht l cw).length=htSigBase l+(htL l+htHeight l) := by
      rw [List.length_append,hl,WidthFlags.ht_len]
    have e : treeOutput h n pos cw (a (fs++WidthFlags.ht l cw)) = treeOutput h n pos cw (b (fs++WidthFlags.ht l cw)) := by
      unfold treeOutput
      dsimp only
      rw [hs (htSigBase l) (htL l) (by rw [hlen];omega),hs (htSigBase l+htL l) (htHeight l) (by rw [hlen];omega)]
    change some (treeOutput h n pos cw (b (fs++WidthFlags.ht l cw)),_) = some (treeOutput h n pos cw (a (fs++WidthFlags.ht l cw)),_)
    rw [e]

theorem walk_prefix (h cs read) : ∀ n pos nd fs root g, n≤D_LAYERS → fs.length=htSigBase (D_LAYERS-n) →
    walk h cs read n pos nd fs = some (root,g) → ∃ rest,g=fs++rest := by
  intro n;induction n with
  | zero => intro _ _ _ _ _ _ _ he;cases he;exact ⟨[],by simp⟩
  | succ n ih =>
    intro pos nd fs root g hr hl hw;unfold walk at hw
    cases he : walkStep h cs read n pos nd fs with
    | none => rw [he] at hw;cases hw
    | some pair =>
      rcases pair with ⟨x,f⟩; rw [he] at hw
      obtain ⟨⟨ext,hf⟩,hs⟩ := walkStep_shape _ _ _ _ _ _ _ _ _ hr hl he
      obtain ⟨r, hg⟩ := ih _ _ _ _ _ (by omega) hs hw
      exact ⟨ext++r,by rw [hg,hf,List.append_assoc]⟩

theorem walk_transport (h cs) (a b : ReadNodes) (final : List Bool)
    (same : ∀ m, (∃ r,final=m++r) → ∀ i k, i+k≤m.length → sliceNodes (a m) i k = sliceNodes (b m) i k) :
    ∀ n pos nd fs root, n≤D_LAYERS → fs.length=htSigBase (D_LAYERS-n) →
      walk h cs a n pos nd fs=some (root,final) → walk h cs b n pos nd fs=some (root,final) := by
  intro n;induction n with
  | zero => intros;assumption
  | succ n ih =>
    intro pos nd fs root hr hl hw;unfold walk at hw ⊢
    cases he : walkStep h cs a n pos nd fs with
    | none => rw [he] at hw;cases hw
    | some pair =>
      rcases pair with ⟨x,g⟩;rw [he] at hw
      have hg := (walkStep_shape _ _ _ _ _ _ _ _ _ hr hl he).2
      have pre := walk_prefix _ _ _ _ _ _ _ _ _ (by omega : n≤D_LAYERS) hg hw
      rw [walkStep_congr _ _ _ _ _ _ _ _ _ _ (same g pre) hr hl he]
      exact ih _ _ _ _ (by omega) hg hw

end ShrincsGolfCandidate.Bgs4.WidthPublic
