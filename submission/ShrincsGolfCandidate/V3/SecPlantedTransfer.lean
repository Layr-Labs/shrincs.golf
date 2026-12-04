import ShrincsGolfCandidate.V3.SecFinalTransfer
import ShrincsGolfCandidate.V3.Extraction
import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.SecAdvance

namespace ShrincsGolfCandidate.V3.SecPlantedTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction SecCodec BgsCode Digits


open SecFinalTransfer (ResidualCache)
open SecAdvance (Row)
open SecPlanting (Words)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Independent table entries can be exchanged at a specified set of coordinates. -/
private def swapCoordinates {D R : Type} (useSecond : D → Bool) :
    ((D → R) × (D → R)) ≃ ((D → R) × (D → R)) where
  toFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  invFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  left_inv t := by
    apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]
  right_inv t := by
    apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]

theorem mix_uniform {D R : Type} [Fintype D] [Fintype R] [SampleableType (D → R)]
    (useSecond : D → Bool) {α : Type} (run : (D → R) → ProbComp α) :
    𝒮[(do
      let a ← $ᵗ (D → R)
      let b ← $ᵗ (D → R)
      run (fun q => if useSecond q then b q else a q))] =
      𝒮[($ᵗ (D → R)) >>= run] := by
  classical
  let swap := swapCoordinates (R := R) useSecond
  have h : 𝒮[(fun t => (swap t).1) <$> ($ᵗ ((D → R) × (D → R)))] = 𝒮[$ᵗ (D → R)] := by
    calc
      _ = 𝒮[Prod.fst <$> (swap <$> ($ᵗ ((D → R) × (D → R))))] := by
        rw [Functor.map_map]
      _ = _ := by
        rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ swap swap.bijective,
          ← evalSPMF_map, evalSPMF_map_fst_uniformSample_prod]
  calc
    _ = 𝒮[(do let a ← $ᵗ (D → R); let b ← $ᵗ (D → R); pure (a, b)) >>=
          fun t => run (swap t).1] := by
      simp only [evalSPMF_bind, bind_assoc, pure_bind]
      rfl
    _ = 𝒮[($ᵗ ((D → R) × (D → R))) >>= fun t => run (swap t).1] := by
      have law := SecPlanting.Circuit.uniform_product (D → R) (D → R)
      simpa only [← evalSPMF_bind] using
        congrArg (fun m => m >>= fun t => 𝒮[run (swap t).1]) law.symm
    _ = _ := by
      have law := congrArg (fun m => m >>= fun t => 𝒮[run t]) h
      simpa only [← evalSPMF_bind, bind_map_left] using law

/-- Digest queries and the private message PRF use an independent part of
    the residual oracle. -/
def DigestRegion (sk : SecretKey) (q : Query) : Prop :=
  tagOf q = 3 ∨ ∃ m, reqPrfMsg (Spec.skPrfOf sk) m = q

noncomputable def mixTables (sk : SecretKey) (E : Finset Query)
    (ordinary digest : SecPlanting.Words E) : SecPlanting.Words E := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

noncomputable def digestHash (sk : SecretKey) (ordinary digest : Hash) : Hash := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

theorem mixTables_uniform (sk : SecretKey) (E : Finset Query) {α : Type}
    (run : SecPlanting.Words E → ProbComp α) :
    𝒮[(do
      let a ← $ᵗ SecPlanting.Words E
      let b ← $ᵗ SecPlanting.Words E
      run (mixTables sk E a b))] = 𝒮[($ᵗ SecPlanting.Words E) >>= run] := by
  classical
  have same (a b : SecPlanting.Words E) :
      (fun q : E => if decide (DigestRegion sk q) then b q else a q) = mixTables sk E a b := by
    funext q
    by_cases h : DigestRegion sk q
    · rw [if_pos (decide_eq_true h), mixTables, if_pos h]
    · rw [if_neg (fun eq => h (of_decide_eq_true eq)), mixTables, if_neg h]
  have law := mix_uniform (fun q : E => decide (DigestRegion sk q)) run
  simp_rw [same] at law
  exact law

theorem reference_mix (sk : SecretKey) (E : Finset Query)
    (low : BlindCore.Table SecBlindGame.Address)
    (ordinary digest : SecPlanting.Words E) :
    SecBlindGame.reference SecBlindGame.decodeFrame low
      (SecTransfer.extend E ∅ (mixTables sk E ordinary digest)) =
    digestHash sk (SecBlindGame.reference SecBlindGame.decodeFrame low
      (SecTransfer.extend E ∅ ordinary)) (SecTransfer.extend E ∅ digest) := by
  classical
  funext q
  by_cases region : DigestRegion sk q
  · have tag : tagOf q ≠ 0 := by
      rcases region with h | ⟨msg, rfl⟩
      · rw [h]; decide
      · rw [tagOf_reqPrfMsg]; decide
    rw [digestHash, if_pos region, SecBlindGame.reference, SecBlindGame.decodeFrame_nonpublic tag]
    by_cases mem : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
        mixTables, if_pos region]
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
  · have answer : SecTransfer.extend E ∅ (mixTables sk E ordinary digest) q =
        SecTransfer.extend E ∅ ordinary q := by
      by_cases mem : q ∈ E
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
          mixTables, if_neg region]
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
    simp only [digestHash, if_neg region, SecBlindGame.reference, answer]

private theorem prfMsg_injective (key : Node) : Function.Injective (reqPrfMsg key) := by
  intro m n eq
  have words := qBlock1_words (by simpa only [reqPrfMsg] using eq)
  exact message_eq_of_words words.2.2.2.2.1 words.2.2.2.2.2.1
    words.2.2.2.2.2.2.1 words.2.2.2.2.2.2.2

/-- Complete the digest cache with the signing tape's private PRF replies. -/
noncomputable def signedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) : Hash := by
  classical
  exact fun q =>
    if tagOf q = 3 then (s.cache q).getD (base q)
    else if address : ∃ m, reqPrfMsg (skPrfOf sk) m = q then
      ((s.signed (Classical.choose address)).map Prod.fst).getD (base q)
    else base q

theorem signedHash_outside (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (q : Query) (outside : ¬ DigestRegion sk q) : signedHash base sk s q = base q := by
  rw [signedHash, if_neg (fun tag => outside (Or.inl tag)),
    dif_neg (fun prf => outside (Or.inr prf))]

theorem signedHash_prf (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (m : Message) (r : SecAdvance.Row) (entry : s.signed m = some r) :
    signedHash base sk s (reqPrfMsg (skPrfOf sk) m) = r.1 := by
  have address : ∃ n, reqPrfMsg (skPrfOf sk) n = reqPrfMsg (skPrfOf sk) m := ⟨m, rfl⟩
  rw [signedHash, tagOf_reqPrfMsg, if_neg (by decide : (2 : Nat) ≠ 3), dif_pos address,
    prfMsg_injective _ (Classical.choose_spec address), entry]
  rfl

theorem signedHash_digest (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (q : Query) (tag : tagOf q = 3) (x : BitVec 256) (cached : s.cache q = some x) :
    signedHash base sk s q = x := by
  rw [signedHash, if_pos tag, cached, Option.getD_some]

theorem signedHash_row (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (coherent : SecAdvance.Coherent s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) (c : SecAdvance.Counter) (active : SecAdvance.Active r c) :
    signedHash base sk s (SecAdvance.digestQuery m r c) = r.2 c :=
  signedHash_digest base sk s _ (tagOf_reqHMsg ..) _ (coherent m r entry c active)

theorem signedHash_stop (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (coherent : SecAdvance.Coherent s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) :
    findFtsCtrF (signedHash base sk s) (saltNode r.1) m = SecAdvance.stop r := by
  let recorded (j : Nat) := hmsgAccept (r.2 (Fin.ofNat _ j))
  let replayed (j : Nat) := hmsgAccept (signedHash base sk s (reqHMsg j (saltNode r.1) m))
  have replay (j : Nat) (within : j < 2 ^ 25)
      (active : ∀ k, SecAdvance.stop r = some k → j ≤ k) : replayed j = recorded j := by
    let c : SecAdvance.Counter := ⟨j, within⟩
    have idx : Fin.ofNat (2 ^ 25) j = c := Fin.ext (Nat.mod_eq_of_lt within)
    change hmsgAccept (signedHash base sk s (SecAdvance.digestQuery m r c)) =
      hmsgAccept (r.2 (Fin.ofNat _ j))
    rw [signedHash_row base sk s coherent m r entry c active, idx]
  change findCtrAux replayed (2 ^ 25) 0 = SecAdvance.stop r
  cases halt : SecAdvance.stop r with
  | none =>
    cases trial : findCtrAux replayed (2 ^ 25) 0 with
    | none => rfl
    | some j =>
      obtain ⟨start, within, accept, _⟩ := findCtrAux_some _ _ _ _ trial
      have no := findCtrAux_none recorded (2 ^ 25) 0 halt j start within
      rw [replay j within (by simp [halt]), no] at accept
      cases accept
  | some j =>
    obtain ⟨start, within, accept, before⟩ := findCtrAux_some recorded (2 ^ 25) 0 j halt
    have active (k : Nat) (le : k ≤ j) :
        ∀ out, SecAdvance.stop r = some out → k ≤ out := by
      intro out eq
      exact (Option.some.inj (halt.symm.trans eq)) ▸ le
    refine Extraction.findCtrAux_eq_some _ _ _ j start within ?_ ?_
    · rw [replay j within (active j le_rfl), accept]
    · intro k low high
      rw [replay k (by omega) (active k (Nat.le_of_lt high)), before k low high]

/-- The signer installs every rejected counter and at most one accepted counter. -/
def PrefixContains (h : Hash) (r : Node) (m : Message) (ctr : Nat) : Prop :=
  ctr < 2 ^ 25 ∧ ∀ c, findFtsCtrF h r m = some c → ctr ≤ c

theorem accepted_prefix_counter (h : Hash) (r : Node) (m : Message) (ctr : Nat)
    (within : PrefixContains h r m ctr)
    (accept : hmsgAccept (h (reqHMsg ctr r m)) = true) :
    findFtsCtrF h r m = some ctr := by
  cases hs : findFtsCtrF h r m with
  | none =>
    have hn := findCtrAux_none _ _ _ hs ctr (Nat.zero_le _) within.1
    rw [hn] at accept
    cases accept
  | some c =>
    have hu := within.2 c hs
    have hl := hMsg_after_rejected_prefix h r m c hs ctr accept
    rw [Nat.le_antisymm hl hu]

/-- A fresh accepted wire cannot use an H_MSG request installed by a logged signing
    attempt when the verifier trace establishes canonical fields. -/
theorem fresh_hmsg_unprogrammed (h : Hash) (sk : SecretKey) (msg : Message) (wire : Bytes 2935)
    (log : SigningLog Images.expandedSubmission.sizes)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) (decodeSig wire) = true)
    (audit : VerificationAudit h sk msg (decodeSig wire))
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructF h sk e.1).map encodeSig) :
    ¬ ∃ e ∈ log, ∃ ctr,
      let r := saltNode (h (reqPrfMsg (skPrfOf sk) e.1))
      PrefixContains h r e.1 ctr ∧
        reqHMsg ctr r e.1 = reqHMsg (ftsCtr h msg (decodeSig wire)) (decodeSig wire).rand msg := by
  intro hit
  let s := decodeSig wire
  have hvt := verifyStruct_validTrits h msg (v3KeygenF h sk) s accept
  obtain ⟨_, _, hctrLt, haccept⟩ := verifyStruct_ftsCtr h msg (v3KeygenF h sk) s accept
  obtain ⟨e, he, ctr, within, hq⟩ := hit
  let r := saltNode (h (reqPrfMsg (skPrfOf sk) e.1))
  have fields := hMsg_input_injective hq
  have hm : e.1 = msg := fields.2.2
  have hr : r = s.rand := fields.2.1
  have hc : ctr = ftsCtr h msg s := by
    have counters := fields.1
    change ctr % 2 ^ 25 = ftsCtr h msg s % 2 ^ 25 at counters
    rw [Nat.mod_eq_of_lt within.1, Nat.mod_eq_of_lt hctrLt] at counters
    exact counters
  have hp : PrefixContains h s.rand msg (ftsCtr h msg s) := by
    rw [← hc, ← hm, ← hr]
    exact within
  have cr := accepted_prefix_counter h s.rand msg (ftsCtr h msg s) hp haccept
  have rand : s.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := by
    rw [← hm]
    exact hr.symm
  have hs := signing_of_extracted_fields h sk msg s accept audit rand cr
  have entry := logged e he
  rw [hm, hs] at entry
  have hw : e.2 = some (encodeSig s) := entry
  exact fresh ⟨e, he, hm, hw.trans (congrArg some (encodeSig_decodeSig wire hvt))⟩

private theorem commonResidualFootprint {ρ α : Type}
    [SampleableType ρ] (n : Nat) (program : List Row → ρ → OracleComp World α) :
    ∃ E : Finset Query, ∀ tape ∈ support (SecAdvance.sample n),
      ∀ params ∈ support ($ᵗ ρ), SecTransfer.footprint (program tape params) ⊆ E := by
  let afterTape (tape : List Row) := (liftM ($ᵗ ρ) : OracleComp World ρ) >>= program tape
  refine ⟨SecTransfer.footprint ((liftM (SecAdvance.sample n) : OracleComp World _) >>= afterTape), ?_⟩
  intro tape ht params hp
  exact (SecTransfer.footprint_after_coins ($ᵗ ρ) (program tape) params hp).trans
    (SecTransfer.footprint_after_coins _ afterTape tape ht)

/-! Open precisely the coordinates of the signing prefix. The unused suffix
    stays in the uniform completion passed to later adaptive continuations. -/

def readPrefix (wire : Nat → Query) (passes : BitVec 256 → Bool) :
    Nat → Nat → ResidualCache → ProbComp (Option Nat × ResidualCache)
  | 0, _, cache => pure (none, cache)
  | fuel + 1, start, cache => do
    let (answer, cache') ← (HashSpec.randomOracle (wire start)).run cache
    if passes answer then pure (some start, cache')
    else readPrefix wire passes fuel (start + 1) cache'

theorem openPrefix {α : Type} (E : Finset Query) (wire : Nat → Query)
    (passes : BitVec 256 → Bool) (fuel start : Nat) (cache : ResidualCache)
    (within : ∀ i, start ≤ i → i < start + fuel → wire i ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E cache words
      run (findCtrAux (fun i => passes (h (wire i))) fuel start) h] =
    𝒮[readPrefix wire passes fuel start cache >>= fun out =>
      ($ᵗ Words E) >>= fun words => run out.1 (SecTransfer.extend E out.2 words)] := by
  induction fuel generalizing start cache with
  | zero => simp only [findCtrAux, readPrefix, pure_bind]
  | succ fuel ih =>
    simp only [findCtrAux, readPrefix, bind_assoc]
    let next (answer : BitVec 256) (h : Hash) :=
      run (if passes answer then some start else findCtrAux (fun i => passes (h (wire i))) fuel (start + 1)) h
    have head := SecTransfer.extend_sample_query E cache (wire start) (within start le_rfl (by omega)) next
    refine head.trans ?_
    apply evalSPMF_bind_congr' _
    rintro ⟨answer, cache'⟩
    by_cases ok : passes answer = true
    · simp [next, ok]
    · simp only [next, if_neg ok]
      apply ih
      intro i hlo hhi
      exact within i (by omega) (by omega)

/-- Replay a prefix from a tape of answers, installing exactly the queries
    up to and including the first accepted answer. -/
def replayPrefix (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (answer : Nat → BitVec 256) : Nat → Nat → ResidualCache → Option Nat × ResidualCache
  | 0, _, cache => (none, cache)
  | fuel + 1, start, cache =>
    let cache' := cache.cacheQuery (wire start) (answer start)
    if passes (answer start) then (some start, cache')
    else replayPrefix wire passes answer fuel (start + 1) cache'

theorem replayPrefix_stop (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (answer : Nat → BitVec 256) (fuel start : Nat) (cache : ResidualCache) :
    (replayPrefix wire passes answer fuel start cache).1 =
      findCtrAux (passes ∘ answer) fuel start := by
  induction fuel generalizing start cache with
  | zero => rfl
  | succ fuel ih =>
    simp only [replayPrefix, findCtrAux, Function.comp_apply]
    by_cases ok : passes (answer start) = true
    · simp only [if_pos ok]
    · simp only [if_neg ok, ih]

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

attribute [local irreducible] replayPrefix SecAdvance.install SecAdvance.stop in
theorem replayHMsg_install (s : SecAdvance.State) (m : Message) (r : Row) :
    replayPrefix (fun i => reqHMsg i (saltNode r.1) m) hmsgAccept
        (fun i => r.2 (Fin.ofNat _ i)) (2 ^ 25) 0 s.cache =
      (SecAdvance.stop r, (SecAdvance.install s m r).cache) := by
  classical
  let wire := fun i => reqHMsg i (saltNode r.1) m
  let answer := fun i => r.2 (Fin.ofNat _ i)
  let out := replayPrefix wire hmsgAccept answer (2 ^ 25) 0 s.cache
  have stop : out.1 = SecAdvance.stop r := by
    rw [SecAdvance.stop]
    exact replayPrefix_stop wire hmsgAccept answer _ _ _
  have distinct (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j := by
    intro eq
    have h := (hMsg_input_injective eq).1
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have cache := replayPrefix_cache wire hmsgAccept answer (2 ^ 25) 0 s.cache distinct
  change out = _
  refine Prod.ext stop (funext fun q => ?_)
  change out.2 q = (SecAdvance.install s m r).cache q
  rw [SecAdvance.install_cache]
  by_cases hit : ∃ c, SecAdvance.Active r c ∧ SecAdvance.digestQuery m r c = q
  · obtain ⟨c, active, rfl⟩ := hit
    rw [SecAdvance.programmedAnswer_at m r c active, Option.some_or]
    have ready : ActiveIndex (2 ^ 25) 0 out.1 c.val :=
      ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using c.isLt, fun n hn => active n (stop.symm.trans hn)⟩
    have val := cache.1 c.val ready
    change out.2 (SecAdvance.digestQuery m r c) = some (r.2 (Fin.ofNat _ c.val)) at val
    have index : (Fin.ofNat (2 ^ 25) c.val : SecAdvance.Counter) = c :=
      Fin.ext (Nat.mod_eq_of_lt c.isLt)
    simpa only [index] using val
  · rw [SecAdvance.programmedAnswer, dif_neg hit, Option.none_or]
    apply cache.2
    intro i hi eq
    have inside : i < 2 ^ 25 := by have := hi.2.1; omega
    exact hit ⟨⟨i, inside⟩, fun n h => hi.2.2 n (stop.trans h), eq⟩

private theorem replayPrefix_congr (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (a b : Nat → BitVec 256) (fuel start : Nat) (cache : ResidualCache)
    (eq : ∀ i, start ≤ i → i < start + fuel → a i = b i) :
    replayPrefix wire passes a fuel start cache = replayPrefix wire passes b fuel start cache := by
  induction fuel generalizing start cache with
  | zero => rfl
  | succ fuel ih =>
    rw [replayPrefix, replayPrefix, eq start le_rfl (by omega)]
    split
    · rfl
    · exact ih _ _ (fun i hlo hhi => eq i (by omega) (by omega))

/-- Opening a prefix of distinct, fresh requests has the same law as
    replaying the corresponding coordinates of an independent tape. -/
theorem readPrefix_replay {ι : Type} [Fintype ι] [DecidableEq ι] [SampleableType (ι → BitVec 256)]
    (wire : Nat → Query) (site : Nat → ι) (passes : BitVec 256 → Bool)
    (fuel start : Nat) (cache : ResidualCache)
    (fresh : ∀ i, start ≤ i → i < start + fuel → cache (wire i) = none)
    (wire_ne : ∀ i j, start ≤ i → j < start + fuel → i < j → wire i ≠ wire j)
    (site_ne : ∀ i j, start ≤ i → j < start + fuel → i < j → site i ≠ site j) :
    𝒮[readPrefix wire passes fuel start cache] =
      𝒮[(fun tape : ι → BitVec 256 => replayPrefix wire passes (tape ∘ site) fuel start cache) <$>
        ($ᵗ (ι → BitVec 256))] := by
  induction fuel generalizing start cache with
  | zero =>
    simp only [readPrefix, replayPrefix, map_eq_bind_pure_comp, Function.comp_def]
    apply evalSPMF_ext
    intro out
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | succ fuel ih =>
    rw [readPrefix, randomOracle.run_eq, fresh start le_rfl (by omega)]
    simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    let f := fun tape : ι → BitVec 256 =>
      (pure (replayPrefix wire passes (tape ∘ site) (fuel + 1) start cache) : ProbComp _)
    have splitTable := congrArg (fun m => m >>= fun tape => 𝒮[f tape])
      (evalSPMF_uniformSample_bind_update (R := BitVec 256) (site start))
    have law : 𝒮[(do let x ← $ᵗ BitVec 256
                     let tape ← $ᵗ (ι → BitVec 256)
                     f (Function.update tape (site start) x))] =
        𝒮[($ᵗ (ι → BitVec 256)) >>= f] := by
      simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using splitTable
    refine Eq.trans ?_ law
    apply evalSPMF_bind_congr' _
    intro x
    let after := cache.cacheQuery (wire start) x
    have step (tape : ι → BitVec 256) :
        f (Function.update tape (site start) x) =
          pure (if passes x then (some start, after) else
            replayPrefix wire passes (tape ∘ site) fuel (start + 1) after) := by
      unfold f
      rw [replayPrefix]
      simp only [Function.comp_apply, Function.update_self, after]
      split
      · rfl
      · apply congrArg pure
        apply replayPrefix_congr
        intro i hlo hhi
        simp only [Function.comp_apply, Function.update_of_ne
          (site_ne start i le_rfl (by omega) (by omega)).symm]
    simp only [step]
    by_cases accept : passes x = true
    · simp only [accept, if_true]
      apply evalSPMF_ext
      intro out
      rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
    · simp only [if_neg accept]
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih (start + 1) after
        (fun i hlo hhi => (QueryCache.cacheQuery_of_ne _ _
          (wire_ne start i le_rfl (by omega) (by omega)).symm).trans (fresh i (by omega) (by omega)))
        (fun i j hlo hhi hij => wire_ne i j (by omega) (by omega) hij)
        (fun i j hlo hhi hij => site_ne i j (by omega) (by omega) hij)

/-- An adaptive H_MSG read may open the digest table at that query and
    pass only the new memo and the uniform completion to its continuation. -/
theorem openDigestQuery {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (s : SecAdvance.State) (q : Query) (inside : q ∈ E) (tag : tagOf q = 3)
    (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[(do
      let draws ← $ᵗ Words E
      let h := digestHash sk ordinary (SecTransfer.extend E s.cache draws)
      run (h q) h)] =
      𝒮[(do
        let (x, next) ← SecAdvance.raw q s
        let draws ← $ᵗ Words E
        run x (digestHash sk ordinary (SecTransfer.extend E next.cache draws)))] := by
  have hit : DigestRegion sk q := Or.inl tag
  have reply (h : Hash) : digestHash sk ordinary h q = h q := by
    rw [digestHash, if_pos hit]
  simp only [reply, SecAdvance.raw, bind_map_left]
  exact SecTransfer.extend_sample_query E s.cache q inside
    (fun x h => run x (digestHash sk ordinary h))

/-- A fresh WOTS digest can match the low half of a distinct canonical
    first-success digest only with the uniform low-half probability. The
    target can be computed by forcing the fresh coordinate to reject. -/
theorem wots_digest_collision (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : Node) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ BlindCore.risk := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 => wotsAcceptAns l ans
  let omitQuery := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (c : Nat)
      (found : findWotsCtrF (Function.update h q ans) l lf tree canonical = some c)
      (ne : wire c ≠ q) :
      findCtrAux omitQuery (htGm l + 1) 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    change findCtrAux updated (htGm l + 1) 0 = some c at found
    obtain ⟨start, bound, good, earlier⟩ := findCtrAux_some _ _ _ _ found
    apply Extraction.findCtrAux_eq_some _ _ _ _ start bound
    · simpa only [updated, Function.update_of_ne ne, omitQuery, if_neg ne] using good
    · intro j low high
      by_cases eq : wire j = q
      · simp only [omitQuery, if_pos eq]
      · simpa only [updated, Function.update_of_ne eq, omitQuery, if_neg eq] using earlier j low high
  cases target : findCtrAux omitQuery (htGm l + 1) 0 with
  | none =>
    refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun ans _ hit => ?_))).trans zero_le
    obtain ⟨c, found, ne, _⟩ := hit
    have bad := without ans c found ne
    rw [target] at bad
    cases bad
  | some ctr =>
    refine (probEvent_mono (fun ans _ hit => ?_)).trans (SecAdvance.uniform_loNode (loNode (h (wire ctr)))).le
    obtain ⟨c, found, ne, eq⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans c found ne))
    subst c
    exact eq

theorem wots_digest_target_collision (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : Node) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        wotsAcceptAns l ans = true ∧
        (ans.extractLsb' 0 64).toNat % htLimLo l =
          ((h (reqWotsDigest l.val lf c tree canonical)).extractLsb' 0 64).toNat % htLimLo l ∧
        ans.extractLsb' 64 64 = (h (reqWotsDigest l.val lf c tree canonical)).extractLsb' 64 64 |
      ($ᵗ BitVec 256)] ≤ BlindCore.wotsRisk := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 => wotsAcceptAns l ans
  let omitQuery := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (c : Nat)
      (found : findWotsCtrF (Function.update h q ans) l lf tree canonical = some c)
      (ne : wire c ≠ q) :
      findCtrAux omitQuery (htGm l + 1) 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    change findCtrAux updated (htGm l + 1) 0 = some c at found
    obtain ⟨start, bound, good, earlier⟩ := findCtrAux_some _ _ _ _ found
    apply Extraction.findCtrAux_eq_some _ _ _ _ start bound
    · simpa only [updated, Function.update_of_ne ne, omitQuery, if_neg ne] using good
    · intro j low high
      by_cases eq : wire j = q
      · simp only [omitQuery, if_pos eq]
      · simpa only [updated, Function.update_of_ne eq, omitQuery, if_neg eq] using earlier j low high
  cases target : findCtrAux omitQuery (htGm l + 1) 0 with
  | none =>
    refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun ans _ hit => ?_))).trans zero_le
    obtain ⟨c, found, ne, _⟩ := hit
    have bad := without ans c found ne
    rw [target] at bad
    cases bad
  | some ctr =>
    classical
    let tgt := h (wire ctr)
    let r0 := (tgt.extractLsb' 0 64).toNat % htLimLo l
    let hi0 := tgt.extractLsb' 64 64
    have hr0 : r0 < htLimLo l := Nat.mod_lt _ (htLimLo_pos l)
    have hsub : Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        wotsAcceptAns l ans = true ∧
        (ans.extractLsb' 0 64).toNat % htLimLo l =
          ((h (reqWotsDigest l.val lf c tree canonical)).extractLsb' 0 64).toNat % htLimLo l ∧
        ans.extractLsb' 64 64 = (h (reqWotsDigest l.val lf c tree canonical)).extractLsb' 64 64 |
        ($ᵗ BitVec 256)] ≤
      Pr[fun ans : BitVec 256 =>
        (ans.extractLsb' 0 64).toNat < 4 * htLimLo l ∧
        (ans.extractLsb' 0 64).toNat % htLimLo l = r0 ∧
        ans.extractLsb' 64 64 = hi0 ∧
        wotsTritOk (ans.extractLsb' 128 64) (ans.extractLsb' 192 64) = true |
        ($ᵗ BitVec 256)] := by
      apply probEvent_mono
      intro ans _ hit
      obtain ⟨c, found, ne, hacc, hmod, hhi⟩ := hit
      have same := Option.some.inj (target.symm.trans (without ans c found ne))
      subst c
      simp only [wotsAcceptAns, wotsAccept, wotsAccept4Pair, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact ⟨hacc.1.1.1, hmod, hhi, hacc.2⟩
    refine hsub.trans ?_
    rw [BlindCore.probEvent_uniform_bv256, Digits.card_wotsTarget_bv256 l r0 hr0 hi0,
      BlindCore.wotsRisk, ← BlindCore.three_mul_baseUnit, ← mul_assoc,
      ← Nat.cast_ofNat (n := 3), ← Nat.cast_mul]
    refine mul_le_mul' ?_ le_rfl
    have hdiv : 3 * ((2 ^ 128 - 1) / 3) ≤ 2 ^ 128 - 1 := Nat.mul_div_le _ 3
    have hle : (4 * WOTS_TRIT1_COUNT) * 3 ≤ 4 * 2 ^ 128 - 4 := by
      rw [WOTS_TRIT1_COUNT]
      omega
    exact_mod_cast hle

section
open Selective2933 (Answer)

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

/-- After opening the private PRF reply, all unqueried digest counters
    for its message can be represented by one independent signing tape row. -/
theorem openFreshHMsgPrefix {α : Type} (E : Finset Query) (m : Message) (x : BitVec 256)
    (cache : ResidualCache)
    (inside : ∀ i < 2 ^ 25, reqHMsg i (saltNode x) m ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    let wire := fun i => reqHMsg i (saltNode x) m
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E cache words
      run (findCtrAux (fun i => hmsgAccept (h (wire i))) (2 ^ 25) 0) h] =
      𝒮[(do
        let tape ← $ᵗ (SecAdvance.Counter → BitVec 256)
        let out := replayPrefix wire hmsgAccept (fun i => (cache (wire i)).getD (tape (Fin.ofNat _ i))) (2 ^ 25) 0 cache
        let words ← $ᵗ Words E
        run out.1 (SecTransfer.extend E out.2 words))] := by
  intro wire
  rw [openPrefix E wire hmsgAccept _ 0 cache (fun i _ hi => inside i (by simpa using hi))]
  have wires (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j := by
    intro eq
    change reqHMsg i (saltNode x) m = reqHMsg j (saltNode x) m at eq
    have h := (hMsg_input_injective eq).1
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have sites (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) :
      (Fin.ofNat (2 ^ 25) i : SecAdvance.Counter) ≠ Fin.ofNat (2 ^ 25) j := by
    intro eq
    have h := congrArg Fin.val eq
    change i % 2 ^ 25 = j % 2 ^ 25 at h
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have law := read_cached wire (Fin.ofNat (2 ^ 25)) hmsgAccept (2 ^ 25) 0 cache wires sites
  simp only [evalSPMF_bind, law, evalSPMF_map, bind_map_left, Function.comp_def]


end ShrincsGolfCandidate.V3.SecPlantedTransfer
