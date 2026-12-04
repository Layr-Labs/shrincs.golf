import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointProjection
namespace ShrincsGolfCandidate.Sparse2928.JointOpening
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.SecPlanting V3.SparseSignedCache
open V3.SparsePrefixOpening V3.SparseAdvance JointSecurity
open scoped ENNReal
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
set_option exponentiation.threshold 540

theorem wire_tag (i : Nat) (r : Node) (m : Message) : _root_.Sparse2928.tag (wireDigest i r m)=3 := by
  simp only [wireDigest,_root_.Sparse2928.tag,_root_.Sparse2928.digest_hdr]
  omega

structure DigestMemo (sk : SecretKey) (memo : QueryCache HashSpec)
    (state : SparseAdvance.State) : Prop where
  digest : ∀ q, _root_.Sparse2928.tag q = 3 → memo q = state.cache q
  prf : ∀ m, memo (privateSalt sk m) = (state.signed m).map Prod.fst

theorem DigestMemo.initial (sk : SecretKey) :
    DigestMemo sk ∅ SparseAdvance.initial := by
  constructor <;> simp [SparseAdvance.initial]

theorem digest_prf_ne (sk : SecretKey) (m : Message) {q : Query} (tag : _root_.Sparse2928.tag q = 3) :
    q ≠ privateSalt sk m := by
  intro eq
  rw [eq, private_tag] at tag
  contradiction

theorem DigestMemo.raw {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SparseAdvance.State} (inv : DigestMemo sk memo state)
    (q : Query) (tag : _root_.Sparse2928.tag q = 3) (y : BitVec 256) :
    DigestMemo sk (memo.cacheQuery q y) {state with cache := state.cache.cacheQuery q y} := by
  constructor
  · intro p pt
    by_cases same : p = q
    · subst p
      simp only [QueryCache.cacheQuery_self]
    · simpa only [QueryCache.cacheQuery_of_ne _ _ same] using inv.digest p pt
  · intro m
    simpa only [QueryCache.cacheQuery_of_ne _ _ (Ne.symm (digest_prf_ne sk m tag))] using inv.prf m

def withPrfMemo (sk : SecretKey) (memo : QueryCache HashSpec)
    (state : SparseAdvance.State) (m : Message) (x : BitVec 256) : SparseAdvance.State :=
  {state with cache := memo.cacheQuery (privateSalt sk m) x}

theorem DigestMemo.withPrf_digest {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SparseAdvance.State} (inv : DigestMemo sk memo state)
    (m : Message) (x : BitVec 256) {q : Query} (tag : _root_.Sparse2928.tag q = 3) :
    (withPrfMemo sk memo state m x).cache q = state.cache q := by
  simpa only [withPrfMemo, QueryCache.cacheQuery_of_ne _ _ (digest_prf_ne sk m tag)] using inv.digest q tag

theorem DigestMemo.withPrf_advance {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SparseAdvance.State} (inv : DigestMemo sk memo state)
    (m : Message) (r : Row) :
    SparseAdvance.advance (withPrfMemo sk memo state m r.1) m r ↔ SparseAdvance.advance state m r := by
  unfold SparseAdvance.advance
  apply exists_congr
  intro q
  constructor <;> rintro ⟨matched, cached⟩ <;> refine ⟨matched, ?_⟩
  · obtain ⟨i, rfl⟩ := matched
    simpa only [inv.withPrf_digest m r.1 (wire_tag ..)] using cached
  · obtain ⟨i, rfl⟩ := matched
    simpa only [inv.withPrf_digest m r.1 (wire_tag ..)] using cached

theorem DigestMemo.installed {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SparseAdvance.State} (inv : DigestMemo sk memo state) (m : Message) (r : Row) :
    DigestMemo sk (SparseAdvance.install (withPrfMemo sk memo state m r.1) m r).cache
      (SparseAdvance.install state m r) := by
  constructor
  · intro p tag
    simp only [install_cache, inv.withPrf_digest m r.1 tag]
  · intro n
    have none : programmedAnswer m r (privateSalt sk n) = none := by
      cases h : programmedAnswer m r (privateSalt sk n) with
      | none => rfl
      | some v =>
        obtain ⟨i, eq⟩ := SparseAdvance.programmedAnswer_address h
        have tags := congrArg _root_.Sparse2928.tag eq
        rw [wire_tag, private_tag] at tags
        exact ((by decide : (3 : Nat) ≠ 2) tags).elim
    rw [install_cache, none, Option.none_or]
    simp only [withPrfMemo,SparseAdvance.install]
    by_cases eq : n = m
    · subst n
      simp only [QueryCache.cacheQuery_self, Function.update_self, Option.map_some]
    · simpa only [Function.update_of_ne eq,
        QueryCache.cacheQuery_of_ne _ _ (fun h => eq (salt_message sk h))] using inv.prf n

theorem open_fresh_prf {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (memo : QueryCache HashSpec) (m : Message) (inside : privateSalt sk m ∈ E)
    (fresh : memo (privateSalt sk m) = none) (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := splitHash sk ordinary (SecTransfer.extend E memo words)
      run (h (privateSalt sk m)) h] =
    𝒮[($ᵗ BitVec 256) >>= fun x => ($ᵗ Words E) >>= fun words =>
      run x (splitHash sk ordinary
        (SecTransfer.extend E (memo.cacheQuery (privateSalt sk m) x) words))] := by
  let q := privateSalt sk m
  change memo q = none at fresh
  change 𝒮[($ᵗ Words E) >>= fun words =>
    let h := splitHash sk ordinary (SecTransfer.extend E memo words)
    run (h q) h] = _
  have value (h : Hash) : splitHash sk ordinary h q = h q :=
    if_pos (show DigestRegion sk q from Or.inr ⟨m, rfl⟩)
  simpa only [value, randomOracle.run_eq, fresh, bind_assoc, pure_bind] using
    SecTransfer.extend_sample_query E memo q inside (fun x h => run x (splitHash sk ordinary h))

theorem open_fresh_prefix {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec)
    (state : SparseAdvance.State) (inv : DigestMemo sk memo state) (m : Message) (x : BitVec 256)
    (clear : ¬ SparseAdvance.advance state m (x, fun _ => 0))
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := splitHash sk ordinary (SecTransfer.extend E (withPrfMemo sk memo state m x).cache words)
      run (firstCtr h (saltNode x) m) h] =
    𝒮[($ᵗ (SparseAdvance.Counter → BitVec 256)) >>= fun tape => ($ᵗ Words E) >>= fun words =>
      let row := SparseAdvance.effective state m (x, tape)
      let next := SparseAdvance.install (withPrfMemo sk memo state m x) m row
      run (SparseAdvance.stop row) (splitHash sk ordinary (SecTransfer.extend E next.cache words))] := by
  have eq (h : Hash) :
      firstCtr (splitHash sk ordinary h) (saltNode x) m = firstCtr h (saltNode x) m := by
    unfold firstCtr
    congr 1
    funext c
    rw [splitHash, if_pos (show DigestRegion sk (wireDigest c (saltNode x) m) from
      Or.inl (wire_tag ..))]
  simp only [eq]
  have eff (tape : SparseAdvance.Counter → BitVec 256) :
      SparseAdvance.effective (withPrfMemo sk memo state m x) m (x,tape)=SparseAdvance.effective state m (x,tape) := by
    classical
    have addr : SparseAdvance.cellMemo (withPrfMemo sk memo state m x) m x=SparseAdvance.cellMemo state m x := by
      funext c;exact inv.withPrf_digest m _ (wire_tag ..)
    have adv : SparseAdvance.advance (withPrfMemo sk memo state m x) m (x,tape) ↔
        SparseAdvance.advance state m (x,tape) := inv.withPrf_advance m (x,tape)
    simp only [SparseAdvance.effective,adv,addr]
  simpa only [eff] using openUnadvancedHMsgPrefix E m (withPrfMemo sk memo state m x) (x, fun _ => 0)
    (fun bad => clear ((inv.withPrf_advance m _).mp bad))
    (fun i _ => all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide)))
    (fun ctr h => run ctr (splitHash sk ordinary h))

theorem DigestMemo.signedHash {sk : SecretKey} {memo : QueryCache HashSpec}
    {state : SparseAdvance.State} (inv : DigestMemo sk memo state)
    (ordinary : Hash) (E : Finset Query) (words : Words E) :
    splitHash sk ordinary (SecTransfer.extend E memo words) =
      signedHash (splitHash sk ordinary (SecTransfer.extend E ∅ words)) sk state := by
  classical
  funext q
  by_cases tag : _root_.Sparse2928.tag q = 3
  · have region : DigestRegion sk q := Or.inl tag
    rw [splitHash, if_pos region, V3.SparseSignedCache.signedHash, if_pos tag, splitHash, if_pos region]
    simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, inv.digest q tag]
  · by_cases addr : ∃ m, privateSalt sk m = q
    · have region : DigestRegion sk q := Or.inr addr
      rw [splitHash, if_pos region, V3.SparseSignedCache.signedHash, if_neg tag, dif_pos addr,
        splitHash, if_pos region]
      have prf : memo q = (state.signed (Classical.choose addr)).map Prod.fst := by
        conv_lhs => rw [← Classical.choose_spec addr]
        exact inv.prf _
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, prf]
    · have outside : ¬ DigestRegion sk q := fun reg => reg.elim tag addr
      rw [signedHash_outside _ _ _ _ outside]
      simp only [splitHash, if_neg outside]

theorem installedMemo_inside (sk : SecretKey) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec)
    (state : SparseAdvance.State) (m : Message) (row : Row)
    (inside : ∀ q ∉ E, memo q = none) :
    ∀ q ∉ E, (SparseAdvance.install (withPrfMemo sk memo state m row.1) m row).cache q = none := by
  intro q hq
  have prf : q ≠ privateSalt sk m := by
    rintro rfl
    exact hq (all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide)))
  have digest : programmedAnswer m row q = none := by
    cases eq : programmedAnswer m row q with
    | none => rfl
    | some ans =>
      obtain ⟨ctr, rfl⟩ := SparseAdvance.programmedAnswer_address eq
      exact (hq (all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide)))).elim
  simp only [install_cache, digest, Option.none_or, withPrfMemo,
    QueryCache.cacheQuery_of_ne _ _ prf, inside q hq]

theorem compare_fresh_sign {α β : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec) (state : SparseAdvance.State)
    (agrees : DigestMemo sk memo state) (m : Message) (unsigned : state.signed m = none)
    (ideal : BitVec 256 → Option Nat → Hash → ProbComp α) (blind : Row → ProbComp β)
    (win : α → Prop) (bad : β → Prop)
    (advance : ∀ raw, SparseAdvance.advance state m raw →
      Pr[bad | blind (SparseAdvance.effective state m raw)] = 1)
    (safe : ∀ raw, ¬ SparseAdvance.advance state m raw →
      Pr[win | ($ᵗ Words E) >>= fun words =>
        ideal raw.1 (SparseAdvance.stop (SparseAdvance.effective state m raw)) (splitHash sk ordinary
          (SecTransfer.extend E (SparseAdvance.install (withPrfMemo sk memo state m raw.1) m
            (SparseAdvance.effective state m raw)).cache words))] ≤
      Pr[bad | blind (SparseAdvance.effective state m raw)]) :
    Pr[win | ($ᵗ Words E) >>= fun words =>
      let h := splitHash sk ordinary (SecTransfer.extend E memo words)
      let x := h (privateSalt sk m)
      ideal x (firstCtr h (saltNode x) m) h] ≤
    Pr[bad | SparseAdvance.draw >>= fun r=>blind (SparseAdvance.effective state m r)] := by
  have inside : privateSalt sk m ∈ E :=
    all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide))
  have fresh : memo (privateSalt sk m) = none := by
    rw [agrees.prf m, unsigned, Option.map_none]
  rw [← probEvent_evalSPMF, open_fresh_prf sk ordinary E memo m inside fresh
    (fun x h => ideal x (firstCtr h (saltNode x) m) h), probEvent_evalSPMF]
  simp only [SparseAdvance.draw, bind_assoc, pure_bind, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro x
  by_cases hit : SparseAdvance.advance state m (x, fun _ => 0)
  · have one (ds : SparseAdvance.Counter → BitVec 256) :
        Pr[bad | blind (SparseAdvance.effective state m (x,ds))] = 1 := advance (x,ds) (by exact hit)
    simp only [one, SecCoverage.mean_const]
    rw [← probEvent_bind_eq_expectedValue]
    exact probEvent_le_one
  · rw [← probEvent_bind_eq_expectedValue, ← probEvent_evalSPMF]
    change Pr[win | 𝒮[($ᵗ Words E) >>= fun words =>
      let h := splitHash sk ordinary (SecTransfer.extend E (withPrfMemo sk memo state m x).cache words)
      ideal x (firstCtr h (saltNode x) m) h]] ≤ _
    rw [open_fresh_prefix sk ordinary E all memo state agrees m x hit (ideal x), probEvent_evalSPMF,
      probEvent_bind_eq_expectedValue]
    exact expectedValue_mono _ (fun ds => safe (x,ds) (fun found => hit found))


end ShrincsGolfCandidate.Sparse2928.JointOpening
#print axioms ShrincsGolfCandidate.Sparse2928.JointOpening.compare_fresh_sign
#print axioms ShrincsGolfCandidate.Sparse2928.JointOpening.DigestMemo.signedHash
