/- Adapted from public V3 SecPlantedTransfer and from its selective-salt revision in the
   2,940-byte entry (792bdbac). The stopping rule and every installed query use the sparse
   scheme's actual digest format. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCoverageMonitor
namespace ShrincsGolfCandidate.V3.SparsePrefixOpening
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction
open SecFinalTransfer (ResidualCache)
open SecPlantedTransfer (openPrefix readPrefix readPrefix_replay replayPrefix replayPrefix_stop)
open private replayPrefix_congr from ShrincsGolfCandidate.V3.SecPlantedTransfer
open SparseAdvance (Row)
open SecPlanting (Words)
set_option maxHeartbeats 750000
set_option maxRecDepth 7800

noncomputable def passes (a : BitVec 256) := (Sparse2928.SampleTape.decode a).isSome

noncomputable def firstCtr (h : Hash) (r : Node) (m : Message) :=
  findCtrAux (fun i=>passes (h (SparseAdvance.wireDigest i r m))) (2^25) 0

private theorem wireCounter {i j : Nat} {r s : Node} {m n : Message}
    (eq : SparseAdvance.wireDigest i r m=SparseAdvance.wireDigest j s n) : i%2^25=j%2^25 := by
  have head:=congrArg (fun q=>(word0Of q).toNat) eq
  simp only [SparseAdvance.wireDigest,_root_.Sparse2928.digest_hdr] at head
  omega

private def ActiveIndex (fuel start : Nat) (stop : Option Nat) (i : Nat) : Prop :=
  start ≤ i ∧ i < start + fuel ∧ ∀ n, stop = some n → i ≤ n

private theorem replayPrefix_cache (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (answer : Nat → BitVec 256) (fuel start : Nat) (cache : ResidualCache)
    (distinct : ∀ i j, start ≤ i → j < start + fuel → i < j → wire i ≠ wire j) :
    let out := replayPrefix wire passes answer fuel start cache
    (∀ i, ActiveIndex fuel start out.1 i → out.2 (wire i) = some (answer i)) ∧
      ∀ q, (∀ i, ActiveIndex fuel start out.1 i → wire i ≠ q) → out.2 q = cache q := by
  induction fuel generalizing start cache with
  | zero =>
    exact ⟨fun _ h => by unfold ActiveIndex at h; omega, fun _ _ => rfl⟩
  | succ fuel ih =>
    dsimp only [replayPrefix]
    split
    · refine ⟨?_, ?_⟩
      · intro i hi
        have eq : i = start := Nat.le_antisymm (hi.2.2 start rfl) hi.1
        subst i
        exact QueryCache.cacheQuery_self _ _ _
      · intro q outside
        have ne := outside start ⟨le_rfl, by omega, fun _ he => (Option.some.inj he).le⟩
        exact QueryCache.cacheQuery_of_ne _ _ ne.symm
    · let next := cache.cacheQuery (wire start) (answer start)
      let out := replayPrefix wire passes answer fuel (start + 1) next
      have tail := ih (start + 1) next (fun i j hlo hhi hij => distinct i j (by omega) (by omega) hij)
      have head : ActiveIndex (fuel + 1) start out.1 start :=
        ⟨le_rfl, by omega, fun n h => by
          rw [show out.1 = findCtrAux (passes ∘ answer) fuel (start + 1) from
            replayPrefix_stop wire passes answer fuel (start + 1) next] at h
          exact (Nat.le_succ start).trans (findCtrAux_some _ _ _ _ h).1⟩
      have earlier (i : Nat) (hi : ActiveIndex fuel (start + 1) out.1 i) :
          ActiveIndex (fuel + 1) start out.1 i := ⟨by have := hi.1; omega, by have := hi.2.1; omega, hi.2.2⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        by_cases eq : i = start
        · subst i
          have h := tail.2 (wire start) (fun j hj => distinct start j le_rfl
            (by have := hj.2.1; omega) (by have := hj.1; omega) |>.symm)
          exact h.trans (QueryCache.cacheQuery_self _ _ _)
        · exact tail.1 i ⟨by have := hi.1; omega, by have := hi.2.1; omega, hi.2.2⟩
      · intro q outside
        exact (tail.2 q (fun i hi => outside i (earlier i hi))).trans
          (QueryCache.cacheQuery_of_ne _ _ (outside start head).symm)

attribute [local irreducible] replayPrefix SparseAdvance.install SparseAdvance.stop in
theorem replayHMsg_install (s : SparseAdvance.State) (m : Message) (r : Row) :
    replayPrefix (fun i => SparseAdvance.wireDigest i (saltNode r.1) m) passes
        (fun i => r.2 (Fin.ofNat _ i)) (2 ^ 25) 0 s.cache =
      (SparseAdvance.stop r, (SparseAdvance.install s m r).cache) := by
  classical
  let wire := fun i => SparseAdvance.wireDigest i (saltNode r.1) m
  let answer := fun i => r.2 (Fin.ofNat _ i)
  let out := replayPrefix wire passes answer (2 ^ 25) 0 s.cache
  have stop : out.1 = SparseAdvance.stop r := by
    rw [SparseAdvance.stop]
    exact replayPrefix_stop wire passes answer _ _ _
  have distinct (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j := by
    intro eq
    have h := wireCounter eq
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have cache := replayPrefix_cache wire passes answer (2 ^ 25) 0 s.cache distinct
  change out = _
  refine Prod.ext stop (funext fun q => ?_)
  change out.2 q = (SparseAdvance.install s m r).cache q
  rw [SparseAdvance.install_cache]
  by_cases hit : ∃ c, SparseAdvance.Active r c ∧ SparseAdvance.digestQuery m r c = q
  · obtain ⟨c, active, rfl⟩ := hit
    rw [SparseAdvance.programmedAnswer_at m r c active, Option.some_or]
    have ready : ActiveIndex (2 ^ 25) 0 out.1 c.val :=
      ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using c.isLt, fun n hn => active n (stop.symm.trans hn)⟩
    have val := cache.1 c.val ready
    change out.2 (SparseAdvance.digestQuery m r c) = some (r.2 (Fin.ofNat _ c.val)) at val
    have index : (Fin.ofNat (2 ^ 25) c.val : SparseAdvance.Counter) = c :=
      Fin.ext (Nat.mod_eq_of_lt c.isLt)
    simpa only [index] using val
  · rw [SparseAdvance.programmedAnswer, dif_neg hit, Option.none_or]
    apply cache.2
    intro i hi eq
    have inside : i < 2 ^ 25 := by have := hi.2.1; omega
    exact hit ⟨⟨i, inside⟩, fun n h => hi.2.2 n (stop.trans h), eq⟩

section
open SparseSalt (Answer)

private theorem unchanged_cache (c:ResidualCache) (q:Query) (a:Answer) (seen:c q=some a):
    c.cacheQuery q a=c := by
  funext t
  by_cases eq:t=q
  · subst t;exact (QueryCache.cacheQuery_self ..).trans seen.symm
  · exact QueryCache.cacheQuery_of_ne _ _ eq

/-- Independent row coordinates can replay arbitrarily many prior positive or negative responses.
    Only the previously invisible coordinates are sampled by a genuine lazy random oracle. -/
theorem read_cached {ι:Type} [Fintype ι] [DecidableEq ι] [SampleableType (ι→Answer)]
    (wire:Nat→Query) (site:Nat→ι) (test:Answer→Bool)
    (fuel start:Nat) (cache:ResidualCache)
    (wi:∀ (i j : Nat), start ≤ i → j < start + fuel → i < j → wire i ≠ wire j)
    (si:∀ (i j : Nat), start ≤ i → j < start + fuel → i < j → site i ≠ site j):
    𝒮[readPrefix wire test fuel start cache]=
      𝒮[(fun tape:ι→Answer=>replayPrefix wire test (fun i=>(cache (wire i)).getD (tape (site i)))
        fuel start cache) <$> ($ᵗ (ι→Answer))] := by
  induction fuel generalizing start cache with
  | zero=>
    simp only [readPrefix,replayPrefix,map_eq_bind_pure_comp,Function.comp_def]
    apply evalSPMF_ext;intro x
    rw [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
  | succ n ih=>
    let wtail:=fun (i j : Nat) (hi : start + 1 ≤ i) (hj : j < start + 1 + n) (ij : i < j) => wi i j (by omega) (by omega) ij
    let stail:=fun (i j : Nat) (hi : start + 1 ≤ i) (hj : j < start + 1 + n) (ij : i < j) => si i j (by omega) (by omega) ij
    cases memo:cache (wire start) with
    | some a=>
      have untouched:=unchanged_cache _ _ _ memo
      rw [readPrefix,randomOracle.run_eq,memo,pure_bind]
      simp only [replayPrefix,memo,Option.getD_some,untouched]
      by_cases accept:test a=true
      · simp only [accept,if_true,map_eq_bind_pure_comp,Function.comp_def]
        apply evalSPMF_ext;intro x
        rw [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
      · simp only [if_neg accept];exact ih _ _ wtail stail
    | none=>
      rw [readPrefix,randomOracle.run_eq,memo]
      simp only [bind_assoc,pure_bind,map_eq_bind_pure_comp,Function.comp_def]
      let f:=fun tape:ι→Answer=> (pure (replayPrefix wire test
        (fun i=>(cache (wire i)).getD (tape (site i))) (n+1) start cache):ProbComp _)
      have split:=congrArg (fun d=>d >>= fun tape=>𝒮[f tape])
        (evalSPMF_uniformSample_bind_update (R:=Answer) (site start))
      have law:𝒮[(do let a←$ᵗ Answer;let tape←$ᵗ (ι→Answer); f (Function.update tape (site start) a))]=
          𝒮[($ᵗ (ι→Answer)) >>= f]:=by
        simpa only [evalSPMF_bind,evalSPMF_pure,bind_assoc,pure_bind] using split
      refine Eq.trans ?_ law
      apply evalSPMF_bind_congr' _;intro a
      let after:=cache.cacheQuery (wire start) a
      have step (t:ι→Answer) : f (Function.update t (site start) a)=
          pure (if test a then (some start,after) else replayPrefix wire test
            (fun i=>(after (wire i)).getD (t (site i))) n (start+1) after) := by
        unfold f
        rw [replayPrefix]
        simp only [memo,Option.getD_none,Function.update_self,after]
        split
        · rfl
        · apply congrArg pure;apply replayPrefix_congr
          intro i lo hi
          rw [Function.update_of_ne (si start i le_rfl (by omega) (by omega)).symm,
            QueryCache.cacheQuery_of_ne _ _ (wi start i le_rfl (by omega) (by omega)).symm]
      simp only [step]
      by_cases accept:test a=true
      · simp only [accept,if_true];apply evalSPMF_ext;intro x
        rw [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
      · simp only [if_neg accept]
        simpa only [map_eq_bind_pure_comp,Function.comp_def] using ih (start+1) after wtail stail

end

/-- After opening the private PRF reply, all digest counters for its message, cached or not,
    can be represented by one independent signing tape row read through the cache. -/
theorem openFreshHMsgPrefix {α : Type} (E : Finset Query) (m : Message) (x : BitVec 256)
    (cache : ResidualCache)
    (inside : ∀ i < 2 ^ 25, SparseAdvance.wireDigest i (saltNode x) m ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    let wire := fun i => SparseAdvance.wireDigest i (saltNode x) m
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E cache words
      run (findCtrAux (fun i => passes (h (wire i))) (2 ^ 25) 0) h] =
      𝒮[(do
        let tape ← $ᵗ (SparseAdvance.Counter → BitVec 256)
        let out := replayPrefix wire passes (fun i => (cache (wire i)).getD (tape (Fin.ofNat _ i))) (2 ^ 25) 0 cache
        let words ← $ᵗ Words E
        run out.1 (SecTransfer.extend E out.2 words))] := by
  intro wire
  rw [openPrefix E wire passes _ 0 cache (fun i _ hi => inside i (by simpa using hi))]
  have wires (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j := by
    intro eq
    change SparseAdvance.wireDigest i (saltNode x) m = SparseAdvance.wireDigest j (saltNode x) m at eq
    have h := wireCounter eq
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have sites (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) :
      (Fin.ofNat (2 ^ 25) i : SparseAdvance.Counter) ≠ Fin.ofNat (2 ^ 25) j := by
    intro eq
    have h := congrArg Fin.val eq
    change i % 2 ^ 25 = j % 2 ^ 25 at h
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have law := read_cached wire (Fin.ofNat (2 ^ 25)) passes (2 ^ 25) 0 cache wires sites
  simp only [evalSPMF_bind, law, evalSPMF_map, bind_map_left, Function.comp_def]

private theorem overlay_index (s : SparseAdvance.State) (m : Message) (x : BitVec 256)
    (t : SparseSalt.Answers) (i : Nat) (hi : i < 2 ^ 25) :
    (s.cache (SparseAdvance.wireDigest i (saltNode x) m)).getD (t (Fin.ofNat (2 ^ 25) i)) =
      SparseSalt.overlay (SparseAdvance.cellMemo s m x) t (Fin.ofNat (2 ^ 25) i) := by
  let c : SparseAdvance.Counter := Fin.ofNat (2 ^ 25) i
  have eq : c.val = i := Nat.mod_eq_of_lt hi
  exact congrArg (fun j => (s.cache (SparseAdvance.wireDigest j (saltNode x) m)).getD (t c)) eq.symm

attribute [local irreducible] replayPrefix SparseAdvance.stop SparseAdvance.install in
theorem openUnadvancedHMsgPrefix {α : Type} (E : Finset Query) (m : Message)
    (s : SparseAdvance.State) (r : Row) (clear : ¬ SparseAdvance.advance s m r)
    (inside : ∀ i < 2 ^ 25, SparseAdvance.wireDigest i (saltNode r.1) m ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E s.cache words
      run (firstCtr h (saltNode r.1) m) h] =
      𝒮[(do
        let tape ← $ᵗ (SparseAdvance.Counter → BitVec 256)
        let row := SparseAdvance.effective s m (r.1, tape)
        let words ← $ᵗ Words E
        run (SparseAdvance.stop row) (SecTransfer.extend E (SparseAdvance.install s m row).cache words))] := by
  classical
  let memo := SparseAdvance.cellMemo s m r.1
  let cont (row:Row):ProbComp α := do
    let words ← $ᵗ Words E
    run (SparseAdvance.stop row) (SecTransfer.extend E (SparseAdvance.install s m row).cache words)
  let wire := fun i=>SparseAdvance.wireDigest i (saltNode r.1) m
  have install (tape:SparseSalt.Answers) :
      replayPrefix wire passes (fun i=>(s.cache (wire i)).getD (tape (Fin.ofNat _ i))) (2^25) 0 s.cache =
        (SparseAdvance.stop (r.1, SparseSalt.overlay memo tape),
          (SparseAdvance.install s m (r.1,SparseSalt.overlay memo tape)).cache):=by
    refine Eq.trans ?_ (replayHMsg_install s m (r.1,SparseSalt.overlay memo tape))
    apply replayPrefix_congr
    intro i _ hi
    have less:i<2^25:=by simpa only [Nat.zero_add] using hi
    exact overlay_index s m r.1 tape i less
  have law:=openFreshHMsgPrefix E m r.1 s.cache inside run
  dsimp only at law
  have initial:𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E s.cache words
      run (firstCtr h (saltNode r.1) m) h] =
      𝒮[($ᵗ SparseSalt.Answers) >>=fun t=>cont (r.1,SparseSalt.overlay memo t)]:=by
    simpa only [wire,install,firstCtr,cont] using law
  refine initial.trans ?_
  have exchange:=SparseSalt.transplant_law memo
  have eq:=congrArg (fun dist:SPMF SparseSalt.Answers=>dist >>=fun a=>𝒮[cont (r.1,a)]) exchange.symm
  have safe (a:SparseSalt.Answers):¬SparseAdvance.advance s m (r.1,a):=clear
  simpa only [SparseAdvance.effective,safe,if_false,←evalSPMF_bind,bind_map_left,Function.comp_def,
    memo,cont] using eq


theorem publicSearch (h : Hash) (r : Node) (m : Message) :
    (Sparse2928.PublicSign.run h (Sparse2928.PublicSign.search
      (fun i=>_root_.Sparse2928.digestQ i (packNode16 r) m) Sparse2928.SampleTape.decode
      (_root_.Sparse2928.trialCount none) 0)).map Prod.fst=firstCtr h r m :=
  Sparse2928.PublicSign.search_ctr h _ _ _ 0
end ShrincsGolfCandidate.V3.SparsePrefixOpening
#print axioms ShrincsGolfCandidate.V3.SparsePrefixOpening.openUnadvancedHMsgPrefix
#print axioms ShrincsGolfCandidate.V3.SparsePrefixOpening.publicSearch
