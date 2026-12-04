import ShrincsGolfCandidate.Bgs4.WidthAction

namespace ShrincsGolfCandidate.Bgs4.WidthAction
open ShrincsGolf OracleComp OracleSpec
open Wire Scheme Security.Circuit

/-- Raw 256-bit circuit oracle. The table keeps the unmasked 129th bit at every
    address, even when the honest gate masks that bit in its continuation.
    Addresses are constructed using the projected *parent* labels. -/
def overlay (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (q : Query) : BitVec 256 :=
  match prfFrame skSeed q with
  | some (s0, some s1) => combinePrfAns (v.sv s0) (v.sv s1)
  | some (s0, none) => combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128)
  | none =>
    match frame q with
    | some (s,xs) =>
      if xs = (parents s).map (labelNode (values v)) then combineSiteAns (v.nv s) (v.nh s)
      else base q
    | none => base q

theorem overlay_site (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (s : Site) :
    overlay base skSeed v (canonicalQuery (values v) s) = combineSiteAns (v.nv s) (v.nh s) := by
  have hf := frame_siteQuery s ((parents s).map (labelNode (values v))) (List.length_map _)
  have hp := prfFrame_eq_none_of_frame (skSeed := skSeed) hf
  simp [overlay,canonicalQuery,hp,hf]

theorem overlay_noncanonical (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs))
    (hne : xs ≠ (parents s).map (labelNode (values v))) : overlay base skSeed v q = base q := by
  have hp := prfFrame_eq_none_of_frame (skSeed := skSeed) hf
  simp [overlay,hp,hf,hne]

/-- The program sees exactly the standard circuit overlay on normalized labels.
    This is a pointwise identity for every raw base table, not a distributional approximation. -/
theorem hash_overlay (f : WotsFilter) (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    hash f (overlay base skSeed v) = circuitOverlay (hash f base) skSeed (values v) := by
  funext q
  cases hp : prfFrame skSeed q with
  | some p =>
    have ht := queryTag_eq_prf_of_prfFrame hp
    have hf := reply_other f (q := q) (by rw [ht]; decide) (by rw [ht]; decide)
    rcases p with ⟨s0,os⟩
    cases os <;> simp [hash,overlay,circuitOverlay,hp,hf,values]
  | none =>
    cases hf : frame q with
    | none => simp [hash,overlay,circuitOverlay,hp,hf]
    | some p =>
      rcases p with ⟨s,xs⟩
      by_cases heq : xs = (parents s).map (labelNode (values v))
      · simp [hash,overlay,circuitOverlay,hp,hf,heq,reply_frame f hf,siteReply]
      · simp [hash,overlay,circuitOverlay,hp,hf,heq]

theorem agrees (f : WotsFilter) (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (hash f (overlay base skSeed v)) skSeed (values v) := by
  rw [hash_overlay]
  exact circuitOverlay_agrees _ _ _

theorem honest_keygen (f : WotsFilter) (base : Hash) (sk : SecretKey) (v : CircuitVals) :
    evalWithAnswerFn (overlay base (skSeedOf sk) v) (run f (keygenIdeal sk)) =
       some (nodeLo (v.nv topRootSite)) := by
  rw [eval_run,eval_keygenIdeal_honest (agrees f base (skSeedOf sk) v),values_nv,node_lo]

end ShrincsGolfCandidate.Bgs4.WidthAction
