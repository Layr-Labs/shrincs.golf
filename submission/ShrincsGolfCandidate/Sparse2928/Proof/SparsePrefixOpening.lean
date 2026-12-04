/- Adapted from public V3 SecPlantedTransfer. The stopping rule and every
   installed query use the sparse scheme's actual digest format. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCoverageMonitor
namespace ShrincsGolfCandidate.V3.SparsePrefixOpening
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction
open SecFinalTransfer (ResidualCache)
open SecPlantedTransfer (openPrefix readPrefix_replay replayPrefix replayPrefix_stop)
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
    replayPrefix (fun i => SparseAdvance.wireDigest i (loNode r.1) m) passes
        (fun i => r.2 (Fin.ofNat _ i)) (2 ^ 25) 0 s.cache =
      (SparseAdvance.stop r, (SparseAdvance.install s m r).cache) := by
  classical
  let wire := fun i => SparseAdvance.wireDigest i (loNode r.1) m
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

theorem openFreshHMsgPrefix {α : Type} (E : Finset Query) (m : Message) (x : BitVec 256)
    (cache : ResidualCache)
    (inside : ∀ i < 2 ^ 25, SparseAdvance.wireDigest i (loNode x) m ∈ E)
    (fresh : ∀ i < 2 ^ 25, cache (SparseAdvance.wireDigest i (loNode x) m) = none)
    (run : Option Nat → Hash → ProbComp α) :
    let wire := fun i => SparseAdvance.wireDigest i (loNode x) m
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E cache words
      run (findCtrAux (fun i => passes (h (wire i))) (2 ^ 25) 0) h] =
      𝒮[(do
        let tape ← $ᵗ (SparseAdvance.Counter → BitVec 256)
        let out := replayPrefix wire passes (fun i => tape (Fin.ofNat _ i)) (2 ^ 25) 0 cache
        let words ← $ᵗ Words E
        run out.1 (SecTransfer.extend E out.2 words))] := by
  intro wire
  rw [openPrefix E wire passes _ 0 cache (fun i _ hi => inside i (by simpa using hi))]
  have wires (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j := by
    intro eq
    change SparseAdvance.wireDigest i (loNode x) m = SparseAdvance.wireDigest j (loNode x) m at eq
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
  have law := readPrefix_replay wire (Fin.ofNat (2 ^ 25)) passes (2 ^ 25) 0 cache
    (fun i _ hi => fresh i (by simpa using hi)) wires sites
  simp only [evalSPMF_bind, law, evalSPMF_map, bind_map_left, Function.comp_def]

theorem openUnadvancedHMsgPrefix {α : Type} (E : Finset Query) (m : Message)
    (s : SparseAdvance.State) (r : Row) (clear : ¬ SparseAdvance.advance s m r)
    (inside : ∀ i < 2 ^ 25, SparseAdvance.wireDigest i (loNode r.1) m ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E s.cache words
      run (firstCtr h (loNode r.1) m) h] =
      𝒮[(do
        let tape ← $ᵗ (SparseAdvance.Counter → BitVec 256)
        let row : Row := (r.1, tape)
        let words ← $ᵗ Words E
        run (SparseAdvance.stop row) (SecTransfer.extend E (SparseAdvance.install s m row).cache words))] := by
  have fresh (i : Nat) (_ : i < 2 ^ 25) : s.cache (SparseAdvance.wireDigest i (loNode r.1) m) = none := by
    cases hs : s.cache (SparseAdvance.wireDigest i (loNode r.1) m) with
    | none => rfl
    | some x =>
      exact (clear ⟨_, ⟨i, rfl⟩, by simp only [hs, Option.isSome_some]⟩).elim
  have law := openFreshHMsgPrefix E m r.1 s.cache inside fresh run
  dsimp only at law
  have install (tape : SparseAdvance.Counter → BitVec 256) :
      replayPrefix (fun i => SparseAdvance.wireDigest i (loNode r.1) m) passes
        (fun i => tape (Fin.ofNat _ i)) (2 ^ 25) 0 s.cache =
        (SparseAdvance.stop (r.1, tape), (SparseAdvance.install s m (r.1, tape)).cache) :=
    replayHMsg_install s m (r.1, tape)
  simpa only [install, firstCtr] using law


theorem publicSearch (h : Hash) (r : Node) (m : Message) :
    (Sparse2928.PublicSign.run h (Sparse2928.PublicSign.search
      (fun i=>_root_.Sparse2928.digestQ i (packNode16 r) m) Sparse2928.SampleTape.decode
      (_root_.Sparse2928.trialCount none) 0)).map Prod.fst=firstCtr h r m :=
  Sparse2928.PublicSign.search_ctr h _ _ _ 0
end ShrincsGolfCandidate.V3.SparsePrefixOpening
#print axioms ShrincsGolfCandidate.V3.SparsePrefixOpening.openUnadvancedHMsgPrefix
#print axioms ShrincsGolfCandidate.V3.SparsePrefixOpening.publicSearch
