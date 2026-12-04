import ShrincsGolfCandidate.Bgs4.WidthPrefix

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

private theorem forest_layers_eq (gd : GoodDigest) (a b : Fin TOTAL_NODES → Node)
    (hs : ∀ n, sliceNodes a (bgsLayerSigBase n) (BGS_L+1) = sliceNodes b (bgsLayerSigBase n) (BGS_L+1)) :
    ∀ rem child, bgsVerifyLayersM gd a rem child = bgsVerifyLayersM gd b rem child := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ n ih =>
    intro child
    simp only [bgsVerifyLayersM,hs,ih]

private theorem forest_eq (gd : GoodDigest) (a b : Fin TOTAL_NODES → Node)
    (hs : ∀ i n, i+n ≤ 62 → sliceNodes a i n = sliceNodes b i n) :
    bgsVerifyFtsM gd a = bgsVerifyFtsM gd b := by
  have he := forest_layers_eq gd a b fun n => hs _ _ (by unfold bgsLayerSigBase BGS_R BGS_L;omega)
  simp only [bgsVerifyFtsM,he,hs BGS_OTREE_SIG_BASE BGS_U (by decide)]

theorem forest_prefix (s : WidthWire.Short) (gd : GoodDigest) (rest : List Bool) :
    bgsVerifyFtsM gd (parsed (WidthFlags.forest gd++rest) s).nodes =
    bgsVerifyFtsM gd (parsed (WidthFlags.forest gd) s).nodes :=
  forest_eq gd _ _ (fun i n hi => slice_stable s (WidthFlags.forest gd) rest i n (by rw [WidthFlags.forest_len];exact hi))

theorem next_len (n : Nat) (hr : n+1≤D_LAYERS) :
    htSigBase (D_LAYERS-(n+1)) + (htL (D_LAYERS-(n+1))+htHeight (D_LAYERS-(n+1))) =
      htSigBase (D_LAYERS-n) := by
  have h : n ≤ 3 := by unfold D_LAYERS at hr;omega
  interval_cases n <;> decide

end ShrincsGolfCandidate.Bgs4.WidthPublic
