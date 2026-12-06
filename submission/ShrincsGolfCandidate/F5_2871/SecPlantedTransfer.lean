import ShrincsGolfCandidate.F5_2871.SecFinalTransfer
import ShrincsGolfCandidate.F5_2871.Extraction
import ShrincsGolfCandidate.F5_2871.SecAdvance
import ShrincsGolfCandidate.F5_2871.Wire
import ShrincsGolfCandidate.F5_2871.SecGate

/-!
# F5_2871 Planted-Table / Digest-Region Separation and Folded Salt-Walk Prefix Replay

Adapts `SecPlantedTransfer` to `F5_2871`'s 129-bit folded salt-walk (`FTS_MAX_CTR + 1 = 2^25`,
no transmitted FTS counter), parameterized over `Sizes := { signature := SIG_BYTES }`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecPlantedTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction SecCodec BgsCode Digits GateCarry
open SecFinalTransfer (ResidualCache)
open SecAdvance (Row)
open SecPlanting (Words)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private def swapCoordinates {D R : Type} (useSecond : D → Bool) :
    ((D → R) × (D → R)) ≃ ((D → R) × (D → R)) where
  toFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  invFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  left_inv t := by apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]
  right_inv t := by apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]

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
      _ = 𝒮[Prod.fst <$> (swap <$> ($ᵗ ((D → R) × (D → R))))] := by rw [Functor.map_map]
      _ = _ := by
        rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ swap swap.bijective,
          ← evalSPMF_map, evalSPMF_map_fst_uniformSample_prod]
  calc
    _ = 𝒮[(do let a ← $ᵗ (D → R); let b ← $ᵗ (D → R); pure (a, b)) >>=
          fun t => run (swap t).1] := by
      simp only [evalSPMF_bind, bind_assoc, pure_bind]; rfl
    _ = 𝒮[($ᵗ ((D → R) × (D → R))) >>= fun t => run (swap t).1] := by
      have law := SecPlanting.Circuit.uniform_product (D → R) (D → R)
      simpa only [← evalSPMF_bind] using
        congrArg (fun m => m >>= fun t => 𝒮[run (swap t).1]) law.symm
    _ = _ := by
      have law := congrArg (fun m => m >>= fun t => 𝒮[run t]) h
      simpa only [← evalSPMF_bind, bind_map_left] using law

def DigestRegion (sk : SecretKey) (q : Query) : Prop :=
  tagOf q = 3 ∨ ∃ m, reqPrfMsg (Spec.skPrfOf sk) m = q

noncomputable def mixTables (sk : SecretKey) (E : Finset Query)
    (ordinary digest : SecPlanting.Words E) : SecPlanting.Words E := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

/-! ### Gate relabelling of the digest region

The salt walk and the digest machinery (`SecAdvance`) work on relabelled ("virtual") `H_MSG` answers:
the hash value of a gate site `q` is `relabel τ v` for the virtual value `v`, where `τ` is the honest gate
target (it reads only top-tree queries, outside the digest region). Under this convention the signer's
gate-aware walk is the old walk on virtual values. -/

/-- The honest gate target under `base` (it reads only top-tree queries). -/
noncomputable def baseTarget (base : Hash) (sk : SecretKey) : Nat → Nat := gateTargetF base (skSeedOf sk)

/-- The queries the gate relabelling acts on: structured (at most 7-block) tag-3 queries. -/
def GateSite (q : Query) : Prop := tagOf q = 3 ∧ q.1 < 7

instance (q : Query) : Decidable (GateSite q) := by unfold GateSite; infer_instance

theorem gateSite_hmsg (s : Salt) (m : Message) : GateSite (reqHMsgFolded s m) :=
  ⟨tagOf_reqHMsgFolded .., by change 0 < 7; decide⟩

theorem GateSite.mem {q : Query} (site : GateSite q) {E : Finset Query}
    (all : SecPlanting.structuredQueries ⊆ E) : q ∈ E :=
  all ((SecPlanting.mem_structuredQueries q).mpr site.2)

/-- Relabel the gate sites of a hash. -/
def relabelHash (τ : Nat → Nat) (H : Hash) : Hash :=
  fun q => if GateSite q then SecGate.relabel τ (H q) else H q

@[simp] theorem relabelHash_relabelHash (τ : Nat → Nat) (H : Hash) :
    relabelHash τ (relabelHash τ H) = H := by
  funext q
  by_cases site : GateSite q <;> simp [relabelHash, site]

/-- Relabel the gate sites of a word table. -/
def relabelWords (τ : Nat → Nat) (E : Finset Query) (w : Words E) : Words E :=
  fun q => if GateSite q.val then SecGate.relabel τ (w q) else w q

@[simp] theorem relabelWords_relabelWords (τ : Nat → Nat) (E : Finset Query) (w : Words E) :
    relabelWords τ E (relabelWords τ E w) = w := by
  funext q
  by_cases site : GateSite q.val <;> simp [relabelWords, site]

theorem relabelWords_bijective (τ : Nat → Nat) (E : Finset Query) :
    Function.Bijective (relabelWords τ E) :=
  ⟨fun a b eq => by simpa using congrArg (relabelWords τ E) eq,
   fun w => ⟨relabelWords τ E w, relabelWords_relabelWords τ E w⟩⟩

/-- Relabelling a uniform word table leaves it uniform. -/
theorem relabelWords_uniform (τ : Nat → Nat) (E : Finset Query) {α : Type}
    (run : Words E → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun w => run (relabelWords τ E w)] = 𝒮[($ᵗ Words E) >>= run] := by
  have law : 𝒮[relabelWords τ E <$> ($ᵗ Words E)] = 𝒮[$ᵗ Words E] :=
    evalSPMF_map_bijective_uniform_cross _ (relabelWords τ E) (relabelWords_bijective τ E)
  have := congrArg (fun m => m >>= fun w => 𝒮[run w]) law
  simpa only [← evalSPMF_bind, bind_map_left] using this

/-- An empty-cache extension commutes with relabelling when the gate sites lie in the footprint. -/
theorem extend_relabelWords (τ : Nat → Nat) (E : Finset Query)
    (inside : ∀ q, GateSite q → q ∈ E) (w : Words E) :
    SecTransfer.extend E ∅ (relabelWords τ E w) = relabelHash τ (SecTransfer.extend E ∅ w) := by
  funext q
  by_cases site : GateSite q
  · have mem := inside q site
    simp [SecTransfer.extend, relabelHash, relabelWords, site, mem]
  · by_cases mem : q ∈ E
    · simp [SecTransfer.extend, relabelHash, relabelWords, site, mem]
    · simp [SecTransfer.extend, relabelHash, site, mem]

/-- The old (unrelabelled) digest hash. -/
noncomputable def rawDigestHash (sk : SecretKey) (ordinary digest : Hash) : Hash := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

/-- The hash with digest values from `digest` (virtual on gate sites) and everything else from `ordinary`. -/
noncomputable def digestHash (sk : SecretKey) (ordinary digest : Hash) : Hash := by
  classical
  exact fun q => if DigestRegion sk q then
    (if GateSite q then SecGate.relabel (baseTarget ordinary sk) (digest q) else digest q) else ordinary q

theorem digestHash_eq_raw (sk : SecretKey) (ordinary digest : Hash) :
    digestHash sk ordinary digest = rawDigestHash sk ordinary (relabelHash (baseTarget ordinary sk) digest) := by
  funext q
  by_cases region : DigestRegion sk q <;> simp [digestHash, rawDigestHash, relabelHash, region]

/-- The digest region never contains a top-tree query (tags `0`, `1`). -/
theorem not_digestRegion_of_low {sk : SecretKey} {q : Query} (low : tagOf q ≤ 1) : ¬ DigestRegion sk q := by
  rintro (tag | ⟨m, rfl⟩)
  · omega
  · rw [tagOf_reqPrfMsg] at low; omega

/-- `digestHash` keeps the top tree of `ordinary`, hence its gate target. -/
theorem gateTargetF_digestHash (sk : SecretKey) (ordinary digest : Hash) :
    gateTargetF (digestHash sk ordinary digest) (skSeedOf sk) = baseTarget ordinary sk := by
  refine SecGate.gateTargetF_congr ?_ (skSeedOf sk)
  intro q low
  simp only [digestHash, if_neg (not_digestRegion_of_low low)]

/-- On a gate site, `digestHash` returns the relabelled digest value. -/
theorem digestHash_site (sk : SecretKey) (ordinary digest : Hash) {q : Query} (site : GateSite q) :
    digestHash sk ordinary digest q = SecGate.relabel (baseTarget ordinary sk) (digest q) := by
  have region : DigestRegion sk q := Or.inl site.1
  unfold digestHash
  rw [if_pos region, if_pos site]

/-- The hash value of a digest-region query with virtual value `x`. -/
def gateAnswer (τ : Nat → Nat) (q : Query) (x : BitVec 256) : BitVec 256 :=
  if GateSite q then SecGate.relabel τ x else x

theorem digestHash_region (sk : SecretKey) (ordinary digest : Hash) {q : Query}
    (region : DigestRegion sk q) :
    digestHash sk ordinary digest q = gateAnswer (baseTarget ordinary sk) q (digest q) := by
  unfold digestHash gateAnswer
  rw [if_pos region]

@[simp] theorem gateAnswer_gateAnswer (τ : Nat → Nat) (q : Query) (x : BitVec 256) :
    gateAnswer τ q (gateAnswer τ q x) = x := by
  unfold gateAnswer
  by_cases site : GateSite q <;> simp [site]

theorem gateAnswer_uniform (τ : Nat → Nat) (q : Query) {α : Type} (run : BitVec 256 → ProbComp α) :
    𝒮[($ᵗ BitVec 256) >>= fun x => run (gateAnswer τ q x)] = 𝒮[($ᵗ BitVec 256) >>= run] := by
  by_cases site : GateSite q
  · have law := SecGate.relabel_uniform τ
    have := congrArg (fun m => m >>= fun x => 𝒮[run x]) law
    simpa only [← evalSPMF_bind, bind_map_left, gateAnswer, site, if_true] using this
  · simp only [gateAnswer, site, if_false]

/-- The salt walk on virtual answers: the old `hmsgAccept` walk. -/
def vWalk (h : Hash) (baseSalt : Salt) (m : Message) : Option Nat :=
  findCtrAux (fun i => hmsgAccept (h (reqHMsgFolded (foldSalt baseSalt i) m))) (FTS_MAX_CTR + 1) 0

/-- The signer's walk under `digestHash` is the old walk on the virtual digest values. -/
theorem findFtsCtrF_digestHash (sk : SecretKey) (ordinary digest : Hash) (baseSalt : Salt) (m : Message) :
    findFtsCtrF (digestHash sk ordinary digest) (skSeedOf sk) baseSalt m = vWalk digest baseSalt m := by
  rw [SecGate.findFtsCtrF_eq, gateTargetF_digestHash]
  congr 1
  funext i
  rw [digestHash_site sk ordinary digest (gateSite_hmsg _ _), SecGate.relabel_relabel]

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
    (low : BlindCore.Table SecBlindGame.Address) (high : SecBlindGame.HighTable SecBlindGame.Address)
    (ordinary digest : SecPlanting.Words E) :
    SecBlindGame.reference SecBlindGame.decodeFrame low high
      (SecTransfer.extend E ∅ (mixTables sk E ordinary digest)) =
    rawDigestHash sk (SecBlindGame.reference SecBlindGame.decodeFrame low high
      (SecTransfer.extend E ∅ ordinary)) (SecTransfer.extend E ∅ digest) := by
  classical
  funext q
  by_cases region : DigestRegion sk q
  · have tag : tagOf q ≠ 0 := by
      rcases region with h | ⟨msg, rfl⟩
      · rw [h]; decide
      · rw [tagOf_reqPrfMsg]; decide
    rw [rawDigestHash, if_pos region, SecBlindGame.reference, SecBlindGame.decodeFrame_nonpublic tag]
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
    simp only [rawDigestHash, if_neg region, SecBlindGame.reference, answer]

theorem prfMsg_injective (key : Node) : Function.Injective (reqPrfMsg key) := by
  intro m n eq
  have words := qBlock1_words (by simpa only [reqPrfMsg] using eq)
  exact message_eq_of_words words.2.2.2.2.1 words.2.2.2.2.2.1
    words.2.2.2.2.2.2.1 words.2.2.2.2.2.2.2

/-- Signer's folded `H_MSG` request at walk step `i` under PRF reply `x`. -/
def hmsgWire (m : Message) (x : BitVec 256) (i : Nat) : Query :=
  reqHMsgFolded (foldSalt (saltOf x) i) m

theorem hmsgWire_cell (m : Message) (x : BitVec 256) (c : SecAdvance.Counter) :
    hmsgWire m x c.val = SecAdvance.cellQuery m x c := rfl

theorem hmsgWire_ne (m : Message) (x : BitVec 256) {i j : Nat} (hi : i < 2 ^ 25) (hj : j < 2 ^ 25)
    (ne : i ≠ j) : hmsgWire m x i ≠ hmsgWire m x j := by
  intro eq
  have hs := (hMsg_input_injective eq).1
  exact ne (SecAdvance.foldSalt_injective _ (hi.trans (by decide)) (hj.trans (by decide)) hs)

theorem tagOf_hmsgWire (m : Message) (x : BitVec 256) (i : Nat) : tagOf (hmsgWire m x i) = 3 :=
  tagOf_reqHMsgFolded ..

theorem findFtsCtrF_wire (h : Hash) (skSeed : Node) (x : BitVec 256) (m : Message) :
    findFtsCtrF h skSeed (saltOf x) m =
      findCtrAux (fun i => ftsAcceptG h skSeed (saltOf x) m i) (2 ^ 25) 0 := rfl

theorem vWalk_wire (h : Hash) (x : BitVec 256) (m : Message) :
    vWalk h (saltOf x) m = findCtrAux (fun i => hmsgAccept (h (hmsgWire m x i))) (2 ^ 25) 0 := rfl

/-- The old signer hash: cached digest values, PRF replies from signed rows, `base` elsewhere. -/
noncomputable def rawSignedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) : Hash := by
  classical
  exact fun q =>
    if tagOf q = 3 then (s.cache q).getD (base q)
    else if address : ∃ m, reqPrfMsg (skPrfOf sk) m = q then
      ((s.signed (Classical.choose address)).map Prod.fst).getD (base q)
    else base q

/-- The hash seen by the signer: cached `H_MSG` values of the digest state are virtual, so a cached gate
site is returned through `SecGate.relabel` at the honest target; an uncached query falls back to the
(actual) `base`; PRF replies come from the signed rows. -/
noncomputable def signedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) : Hash := by
  classical
  exact fun q =>
    if GateSite q then ((s.cache q).map (SecGate.relabel (baseTarget base sk))).getD (base q)
    else rawSignedHash base sk s q

theorem signedHash_outside (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (q : Query) (outside : ¬ DigestRegion sk q) : signedHash base sk s q = base q := by
  have site : ¬ GateSite q := fun site => outside (Or.inl site.1)
  rw [signedHash, if_neg site, rawSignedHash, if_neg (fun tag => outside (Or.inl tag)),
    dif_neg (fun prf => outside (Or.inr prf))]

theorem signedHash_prf (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (m : Message) (r : SecAdvance.Row) (entry : s.signed m = some r) :
    signedHash base sk s (reqPrfMsg (skPrfOf sk) m) = r.1 := by
  have address : ∃ n, reqPrfMsg (skPrfOf sk) n = reqPrfMsg (skPrfOf sk) m := ⟨m, rfl⟩
  have site : ¬ GateSite (reqPrfMsg (skPrfOf sk) m) := fun site => by
    have := site.1; rw [tagOf_reqPrfMsg] at this; cases this
  rw [signedHash, if_neg site, rawSignedHash, tagOf_reqPrfMsg, if_neg (by decide : (2 : Nat) ≠ 3),
    dif_pos address, prfMsg_injective _ (Classical.choose_spec address), entry]
  rfl

theorem signedHash_digest (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (q : Query) (site : GateSite q) (x : BitVec 256) (cached : s.cache q = some x) :
    signedHash base sk s q = SecGate.relabel (baseTarget base sk) x := by
  rw [signedHash, if_pos site, cached, Option.map_some, Option.getD_some]

theorem signedHash_row (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (coherent : SecAdvance.Coherent s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) (c : SecAdvance.Counter) (active : SecAdvance.Active r c) :
    signedHash base sk s (SecAdvance.digestQuery m r c) = SecGate.relabel (baseTarget base sk) (r.2 c) :=
  signedHash_digest base sk s _ (gateSite_hmsg _ _) _ (coherent m r entry c active)

/-- `signedHash` keeps the top tree of `base`, hence its gate target. -/
theorem gateTargetF_signedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) :
    gateTargetF (signedHash base sk s) (skSeedOf sk) = baseTarget base sk := by
  refine SecGate.gateTargetF_congr ?_ (skSeedOf sk)
  intro q low
  apply signedHash_outside
  rintro (tag | ⟨m, rfl⟩)
  · omega
  · rw [tagOf_reqPrfMsg] at low; omega

theorem signedHash_stop (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (coherent : SecAdvance.Coherent s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) :
    findFtsCtrF (signedHash base sk s) (skSeedOf sk) (saltOf r.1) m = SecAdvance.stop r := by
  let τ := baseTarget base sk
  let recorded (j : Nat) := hmsgAccept (r.2 (Fin.ofNat _ j))
  let replayed (j : Nat) := hmsgAccept (SecGate.relabel τ (signedHash base sk s (hmsgWire m r.1 j)))
  have replay (j : Nat) (within : j < 2 ^ 25)
      (active : ∀ k, SecAdvance.stop r = some k → j ≤ k) : replayed j = recorded j := by
    let c : SecAdvance.Counter := ⟨j, within⟩
    have idx : Fin.ofNat (2 ^ 25) j = c := Fin.ext (Nat.mod_eq_of_lt within)
    change hmsgAccept (SecGate.relabel τ (signedHash base sk s (SecAdvance.digestQuery m r c))) =
      hmsgAccept (r.2 (Fin.ofNat _ j))
    rw [signedHash_row base sk s coherent m r entry c active, SecGate.relabel_relabel, idx]
  rw [SecGate.findFtsCtrF_eq, gateTargetF_signedHash]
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
    refine findCtrAux_eq_some _ _ _ j start within ?_ ?_
    · rw [replay j within (active j le_rfl), accept]
    · intro k low high
      rw [replay k (by omega) (active k (Nat.le_of_lt high)), before k low high]

/-- The signer installs every rejected walk step and at most one accepted walk step. -/
def PrefixContains (h : Hash) (skSeed : Node) (baseSalt : Salt) (m : Message) (ctr : Nat) : Prop :=
  ctr < 2 ^ 25 ∧ ∀ c, findFtsCtrF h skSeed baseSalt m = some c → ctr ≤ c

theorem accepted_prefix_counter (h : Hash) (skSeed : Node) (baseSalt : Salt) (m : Message) (ctr : Nat)
    (within : PrefixContains h skSeed baseSalt m ctr)
    (accept : ftsAcceptG h skSeed baseSalt m ctr = true) :
    findFtsCtrF h skSeed baseSalt m = some ctr := by
  cases hs : findFtsCtrF h skSeed baseSalt m with
  | none =>
    have hn := findCtrAux_none _ _ _ hs ctr (Nat.zero_le _) within.1
    rw [hn] at accept
    cases accept
  | some c =>
    have hu := within.2 c hs
    have hspec := findCtrAux_some _ _ _ _ hs
    have hl : c ≤ ctr := by
      by_contra hgt
      have hlt : ctr < c := Nat.lt_of_not_ge hgt
      have bad := hspec.2.2.2 ctr (Nat.zero_le _) hlt
      rw [bad] at accept
      cases accept
    rw [Nat.le_antisymm hl hu]

/-- A fresh accepted `F5_2871` wire signature cannot reuse an `H_MSG` request installed by a
    logged signing attempt when verification extraction yields canonical fields. -/
theorem fresh_hmsg_unprogrammed [WireCodec] (h : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes SIG_BYTES) (s : Sig) (rep : WireCodec.encodeSig s = wire)
    (log : SigningLog { signature := SIG_BYTES })
    (accept : verifyStructF h (keygenF h sk) msg s = true)
    (audit : VerificationAudit h sk msg (spliceSig s (gateField h msg s)))
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (signStructF h sk e.1).map WireCodec.encodeSig) :
    ¬ ∃ e ∈ log, ∃ ctr,
      let x := h (reqPrfMsg (skPrfOf sk) e.1)
      PrefixContains h (skSeedOf sk) (saltOf x) e.1 ctr ∧
        hmsgWire e.1 x ctr = reqHMsgFolded s.salt msg := by
  intro hit
  obtain ⟨e, he, ctr, within, hq⟩ := hit
  let x := h (reqPrfMsg (skPrfOf sk) e.1)
  obtain ⟨hsalt, hm⟩ := hMsg_input_injective hq
  have acc : ftsAcceptG h (skSeedOf sk) (saltOf x) e.1 ctr = true := by
    have strict := forged_gate_accept h sk msg s accept audit
    show hmsgAcceptX (gateTargetF h (skSeedOf sk) (decodeHMsg (h (hmsgWire e.1 x ctr))).pos.val)
      (h (hmsgWire e.1 x ctr)) = true
    rw [hq]
    exact strict
  have cr := accepted_prefix_counter h (skSeedOf sk) (saltOf x) e.1 ctr within acc
  have hs := signing_of_extracted_fields h sk msg s accept audit ctr
    (by rw [← hm]; exact hsalt.symm) (by rw [← hm]; exact cr)
  have entry := logged e he
  rw [hm, hs] at entry
  have hw : e.2 = some (WireCodec.encodeSig s) := entry
  exact fresh ⟨e, he, hm, hw.trans (congrArg some rep)⟩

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
    replayPrefix (hmsgWire m r.1) hmsgAccept
        (fun i => r.2 (Fin.ofNat _ i)) (2 ^ 25) 0 s.cache =
      (SecAdvance.stop r, (SecAdvance.install s m r).cache) := by
  classical
  let wire := hmsgWire m r.1
  let answer := fun i => r.2 (Fin.ofNat _ i)
  let out := replayPrefix wire hmsgAccept answer (2 ^ 25) 0 s.cache
  have stop : out.1 = SecAdvance.stop r := by
    rw [SecAdvance.stop]
    exact replayPrefix_stop wire hmsgAccept answer _ _ _
  have distinct (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j :=
    hmsgWire_ne m r.1 (by omega) (by omega) (by omega)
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

theorem replayPrefix_congr (wire : Nat → Query) (passes : BitVec 256 → Bool)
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
        run (gateAnswer (baseTarget ordinary sk) q x)
          (digestHash sk ordinary (SecTransfer.extend E next.cache draws)))] := by
  have hit : DigestRegion sk q := Or.inl tag
  have reply (h : Hash) : digestHash sk ordinary h q = gateAnswer (baseTarget ordinary sk) q (h q) :=
    digestHash_region sk ordinary h hit
  simp only [reply, SecAdvance.raw, bind_map_left]
  exact SecTransfer.extend_sample_query E s.cache q inside
    (fun x h => run (gateAnswer (baseTarget ordinary sk) q x) (digestHash sk ordinary h))

theorem wots_digest_collision (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : BitVec 256) (t : Nat) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        merkleWords ans = merkleWords (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ Rates.rHi := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 => wotsAcceptAns l ans t
  let omitQuery := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (c : Nat)
      (found : findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c)
      (ne : wire c ≠ q) :
      findCtrAux omitQuery (htGm l + 1) 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    unfold findWotsCtrF at found
    change findCtrAux updated (htGm l + 1) 0 = some c at found
    obtain ⟨start, bound, good, earlier⟩ := findCtrAux_some _ _ _ _ found
    apply findCtrAux_eq_some _ _ _ _ start bound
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
    refine (probEvent_mono (fun ans _ hit => ?_)).trans
      ((Rates.uniform_merkleWords (merkleWords (h (wire ctr)))).trans Rates.merkleMass_le_rHi)
    obtain ⟨c, found, ne, eq⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans c found ne))
    subst c
    exact eq

section
open Selective (Answer)

private theorem unchanged_cache (c : ResidualCache) (q : Query) (a : Answer) (seen : c q = some a) :
    c.cacheQuery q a = c := by
  funext t
  by_cases eq : t = q
  · subst t; exact (QueryCache.cacheQuery_self ..).trans seen.symm
  · exact QueryCache.cacheQuery_of_ne _ _ eq

theorem read_cached {ι : Type} [Fintype ι] [DecidableEq ι] [SampleableType (ι → Answer)]
    (wire : Nat → Query) (site : Nat → ι) (test : Answer → Bool)
    (fuel start : Nat) (cache : ResidualCache)
    (wi : ∀ (i j : Nat), start ≤ i → j < start + fuel → i < j → wire i ≠ wire j)
    (si : ∀ (i j : Nat), start ≤ i → j < start + fuel → i < j → site i ≠ site j) :
    𝒮[readPrefix wire test fuel start cache] =
      𝒮[(fun tape : ι → Answer => replayPrefix wire test (fun i => (cache (wire i)).getD (tape (site i)))
        fuel start cache) <$> ($ᵗ (ι → Answer))] := by
  induction fuel generalizing start cache with
  | zero =>
    simp only [readPrefix, replayPrefix, map_eq_bind_pure_comp, Function.comp_def]
    apply evalSPMF_ext; intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | succ n ih =>
    let wtail := fun (i j : Nat) (hi : start + 1 ≤ i) (hj : j < start + 1 + n) (ij : i < j) =>
      wi i j (by omega) (by omega) ij
    let stail := fun (i j : Nat) (hi : start + 1 ≤ i) (hj : j < start + 1 + n) (ij : i < j) =>
      si i j (by omega) (by omega) ij
    cases memo : cache (wire start) with
    | some a =>
      have untouched := unchanged_cache _ _ _ memo
      rw [readPrefix, randomOracle.run_eq, memo, pure_bind]
      simp only [replayPrefix, memo, Option.getD_some, untouched]
      by_cases accept : test a = true
      · simp only [accept, if_true, map_eq_bind_pure_comp, Function.comp_def]
        apply evalSPMF_ext; intro x
        rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      · simp only [if_neg accept]; exact ih _ _ wtail stail
    | none =>
      rw [readPrefix, randomOracle.run_eq, memo]
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      let f := fun tape : ι → Answer => (pure (replayPrefix wire test
        (fun i => (cache (wire i)).getD (tape (site i))) (n + 1) start cache) : ProbComp _)
      have split := congrArg (fun d => d >>= fun tape => 𝒮[f tape])
        (evalSPMF_uniformSample_bind_update (R := Answer) (site start))
      have law : 𝒮[(do let a ← $ᵗ Answer; let tape ← $ᵗ (ι → Answer); f (Function.update tape (site start) a))] =
          𝒮[($ᵗ (ι → Answer)) >>= f] := by
        simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using split
      refine Eq.trans ?_ law
      apply evalSPMF_bind_congr' _; intro a
      let after := cache.cacheQuery (wire start) a
      have step (t : ι → Answer) : f (Function.update t (site start) a) =
          pure (if test a then (some start, after) else replayPrefix wire test
            (fun i => (after (wire i)).getD (t (site i))) n (start + 1) after) := by
        unfold f
        rw [replayPrefix]
        simp only [memo, Option.getD_none, Function.update_self, after]
        split
        · rfl
        · apply congrArg pure; apply replayPrefix_congr
          intro i lo hi
          rw [Function.update_of_ne (si start i le_rfl (by omega) (by omega)).symm,
            QueryCache.cacheQuery_of_ne _ _ (wi start i le_rfl (by omega) (by omega)).symm]
      simp only [step]
      by_cases accept : test a = true
      · simp only [accept, if_true]; apply evalSPMF_ext; intro x
        rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      · simp only [if_neg accept]
        simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih (start + 1) after wtail stail

end

theorem openFreshHMsgPrefix {α : Type} (E : Finset Query) (m : Message) (x : BitVec 256)
    (cache : ResidualCache)
    (inside : ∀ i < 2 ^ 25, hmsgWire m x i ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    let wire := hmsgWire m x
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
  have wires (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j :=
    hmsgWire_ne m x (by omega) (by omega) (by omega)
  have sites (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) :
      (Fin.ofNat (2 ^ 25) i : SecAdvance.Counter) ≠ Fin.ofNat (2 ^ 25) j := by
    intro eq
    have h := congrArg Fin.val eq
    change i % 2 ^ 25 = j % 2 ^ 25 at h
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have law := read_cached wire (Fin.ofNat (2 ^ 25)) hmsgAccept (2 ^ 25) 0 cache wires sites
  simp only [evalSPMF_bind, law, evalSPMF_map, bind_map_left, Function.comp_def]

end ShrincsGolfCandidate.F5_2871.SecPlantedTransfer
