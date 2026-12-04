import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSplit
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame V3.BlindCore
open V3.SparseSignedCache
open scoped ENNReal
set_option maxHeartbeats 240000
set_option maxRecDepth 5200

theorem no_secret_seed (sk : SecretKey) (l : LowerWords) (u : UpperWords)
    (base : Hash) (q : Query) (clear : ¬UpperSecurity.SecretHit sk q) :
    @Eq (BitVec 256) (seedResidual (Frames.seed sk) l u base q) (base q) := by
  let key:=Frames.seed sk
  have up (b : Hash) : @Eq (BitVec 256) (UpperSecurity.seedBase key u b q) (b q) := by
    unfold UpperSecurity.seedBase
    cases chosen:UpperSecurity.choosePlant key q with
    | none=>rfl
    | some z=>
      cases z with
      | gate=>rfl
      | seed l t i j=>
        have eq:Frames.seedRequest key 0 l i j t=q:=(UpperSecurity.choose_spec key q _ chosen).1
        exact (clear (eq ▸ UpperSecurity.seed_guess_hit sk 0 l i j t)).elim
  apply (up _).trans
  unfold LowerSecurity.seedBase
  cases chosen:LowerSecurity.pickPlant key q with
  | none=>rfl
  | some z=>
    cases z with
    | gate=>rfl
    | seed l t i=>
      have eq:Frames.seedRequest key 1 l i 0 t=q:=(LowerSecurity.choose_spec key q _ chosen).1
      exact (clear (eq ▸ UpperSecurity.seed_guess_hit sk 1 l i 0 t)).elim

noncomputable def plainResidual (normal digest : Hash) (s : V3.SparseAdvance.State) (q : Query) : BitVec 256 :=
  if _root_.Sparse2928.tag q=3 then (s.cache q).getD (digest q) else normal q

theorem secret_free (sk : SecretKey) (l : LowerWords) (u : UpperWords) (normal digest : Hash)
    (s : V3.SparseAdvance.State) (q : Query) (clear : ¬UpperSecurity.SecretHit sk q) :
    @Eq (BitVec 256) (seedResidual (Frames.seed sk) l u (signedHash (splitHash sk normal digest) sk s) q)
      (plainResidual normal digest s q) := by
  rw [no_secret_seed _ _ _ _ _ clear]
  by_cases d:_root_.Sparse2928.tag q=3
  · have region:DigestRegion sk q:=Or.inl d
    simp only [plainResidual,signedHash,splitHash,if_pos d,if_pos region]
  · have no : ¬DigestRegion sk q := by
      rintro (hit|⟨m,rfl⟩)
      · exact d hit
      · exact clear (UpperSecurity.salt_guess_hit sk m)
    rw [signedHash_outside _ _ _ _ no]
    simp only [plainResidual,splitHash,if_neg no,if_neg d]

theorem secret_list (qs : List Query) :
    Pr[fun sk : SecretKey=>∃q∈qs,UpperSecurity.SecretHit sk q | $ᵗ SecretKey]≤(qs.map UpperSecurity.privateRate).sum := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.mem_cons,exists_eq_or_imp,List.map_cons,List.sum_cons]
    exact (probEvent_or_le _ _ _).trans (add_le_add (UpperSecurity.raw_key_guess q) ih)

theorem secret_after {α : Type} (p : ProbComp α) (qs : α→List Query) :
    Pr[fun z : α×SecretKey=>∃q∈qs z.1,UpperSecurity.SecretHit z.2 q |
      p >>= fun z=>(fun sk=>(z,sk)) <$> ($ᵗ SecretKey)]≤
        expectedValue p (fun z=>((qs z).map UpperSecurity.privateRate).sum) := by
  rw [probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro x;rw [probEvent_map];exact secret_list (qs x)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.secret_free
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.secret_after
