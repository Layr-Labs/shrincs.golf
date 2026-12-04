/-
GAME-F stream, relay 3: **hop H8, the last step**: from ONE hash function that explains an unflagged run of the
blind experiment (`VirtualHash`) to a fresh MDIG answer covered by the tape.

* `histOf hash sk rq`: the signatures `Spec.sign` returns under `hash` for the requested messages.
* `VirtualHash` (statement, to be proved: steps 1, 2 and 4 of the plan in `big/PROGRESS-GAMEF.md`): for an
  unflagged run of the handler of E7 on the game program there is a hash function under which the run IS a run of
  the functional cut game with the key `sk`, that extends the digest table, reproduces the stored digest outcomes,
  under which no probe is an event (B1), (B2), (B3) of the classification, and whose MDIG probes are in the digest
  table.
* `RequestsDigest` (statement): every signing request has a stored digest outcome.
* **`terminalStep_of`**: `VirtualHash`, `RealWin`, `DigestRequests`, `RequestsDigest` give
  `AssemblyStatements.TerminalStep`. Proof: `RealWin` gives the forgery and its verification under the hash
  function; EXT's `winning_frozen` gives the verifier's digest input, fresh, with a covered answer; GAME-T's
  `Origin.classify` on that point of the digest table: a logged fresh answer (then `freshCovered_tape`: the
  returned digests are used rows, at most `2^40` of them), a rejected try (not admissible: not covered), or the
  accepted point of a requested message: a returned signature (excluded by freshness, `sign_digest_frozen`) or an
  orphan row (excluded by `OrphanRow.orphanRow` and `covered_nonempty_digest`).
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyRates
import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestSearch
import ShrincsGolfCandidate.BigRung.Sec.OrphanRow
import ShrincsGolfCandidate.BigRung.Sec.TapeOrigin

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots)
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest (LayerSpec LState LKey layer)
open ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge (FS QEvent returnedOf digestsOf)
open ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
open ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- The signatures `Spec.sign` returns under `hash` and `sk` for the requested messages. -/
def histOf (hash : Hash) (sk : SecretKey) (rq : List Message) : List (Message × Bytes Spec.frozen.S) :=
  rq.filterMap fun m => (Spec.eval hash (Spec.sign Spec.frozen sk m)).map fun s => (m, s)

/-- **One hash function explains an unflagged run** (statement). In a run of the handler of E7 on the game program
with none of the flags (site handler, layer-digest, WIDE) and no hit of the key `sk` on the plain hash calls,
there is a hash function `hash` such that: the result of the run is a result of the functional cut game under
`hash` and `sk`; `hash` extends the digest table; the stored digest outcomes are the honest outcomes under `hash`
and `sk`; when the run was not cut, no probe is a second preimage, a hidden guess with respect to the signatures
returned under `hash`, or a layer-digest match (EXT's events on oracle inputs); every probe of MDIG class has an
entry in the digest table. -/
def VirtualHash : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)), ∀ sk : SecretKey,
      w.2.1.1.2.2.2 = false → w.2.1.2.hit = false → w.2.2.advance = false →
      PrivateRate.hit sk w.2.1.1.1 = false →
      ∃ hash : Hash,
        w.1 ∈ support (simulateQ (SecBase.FiniteTable.fixed hash) (simulateQ (realImpl sk) (cutG a Q))) ∧
        (∀ q y, w.2.2.table q = some y → hash q = y) ∧
        (∀ m o, w.2.2.out m = some o → Labels.honestOutcome hash sk m = o) ∧
        (∀ (b : Bool) (rq : List Message), w.1.1 = some (b, rq) →
          ∀ q ∈ w.1.2.filterMap probeOf,
            ¬ QEvent (FS hash sk).SecondPreimage q ∧
            ¬ QEvent ((FS hash sk).HiddenGuess (returnedOf hash (histOf hash sk rq))) q ∧
            ¬ QEvent (FS hash sk).LayerMatch q) ∧
        (∀ q ∈ w.1.2.filterMap probeOf, classOf q = some .mdig → w.2.2.table q ≠ none)

/-- **Every signing request has a stored digest outcome** (statement). In a run of the handler of E7 on the game
program that was not cut, the digest search of every requested message has been run. -/
def RequestsDigest : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)),
      ∀ (b : Bool) (rq : List Message), w.1.1 = some (b, rq) → ∀ m ∈ rq, w.2.2.out m ≠ none

/-! ### The honest digest outcome -/

/-- The accepted answer of an honest transcript is the hash at the accepted try. -/
theorem transcriptOf_accept (H : Hash) (inp : ℕ → Query) (acc : BitVec 256 → Bool) :
    ∀ (fuel ctr : ℕ) (a : BitVec 256), (Labels.transcriptOf H inp acc ctr fuel).2 = some a →
      a = H (inp (ctr + (Labels.transcriptOf H inp acc ctr fuel).1.length)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr a h
    simp [Labels.transcriptOf] at h
  | succ fuel ih =>
    intro ctr a h
    rw [Labels.transcriptOf] at h ⊢
    by_cases hc : acc (H (inp ctr)) = true
    · rw [if_pos hc] at h ⊢
      simp only [Option.some.injEq] at h
      simp [h]
    · rw [if_neg hc] at h ⊢
      have h' := ih (ctr + 1) a h
      simp only [TapeSearch.reject, List.length_cons]
      rw [h']
      congr 2
      omega

/-- The honest digest search under `hash`, read off the honest outcome: the accepted counter is the number of
rejected answers and the accepted answer is the hash at the accepted input. -/
theorem honest_digest (hash : Hash) (sk : SecretKey) (m : Message) (dctr : ℕ) (f : Spec.Gen.DigestFields)
    (h : Spec.eval hash (Spec.search (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk m))) m)
      Spec.frozen.parseDigest 0 (2 ^ Spec.frozen.dctrBits)) = some (dctr, f)) :
    (Labels.honestOutcome hash sk m).2.1.length = dctr ∧
      (Labels.honestOutcome hash sk m).2.2 =
        some (hash (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk m))) m dctr)) := by
  rw [Labels.digest_search_transcript] at h
  cases hO : (Labels.honestOutcome hash sk m).2.2 with
  | none =>
    rw [hO] at h
    cases h
  | some a =>
    rw [hO] at h
    obtain ⟨f', -, hpair⟩ := Option.map_eq_some_iff.mp h
    have hlen : (Labels.honestOutcome hash sk m).2.1.length = dctr := (Prod.mk.inj hpair).1
    refine ⟨hlen, ?_⟩
    have ha := transcriptOf_accept hash (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk m))) m)
      (fun a => (Spec.frozen.parseDigest a).isSome) (2 ^ Spec.frozen.dctrBits) 0 a hO
    rw [Nat.zero_add] at ha
    rw [ha]
    exact congrArg (fun c => some (hash (Spec.digestInput _ m c))) hlen

/-! ### The last step -/

/-- **Hop H8 from one hash function.** -/
theorem terminalStep_of (hVH : VirtualHash) (hRW : RealWin) (hDR : DigestRequests) (hRD : RequestsDigest) :
    TerminalStep := by
  intro a Q t ht z hz hv hk ha hg
  unfold law at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sk, -, hz⟩ := hz
  rw [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  unfold combinedK at hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨g, -, hw⟩ := hw
  have hflag : w.2.1.1.2.2.2 = false := Bool.eq_false_iff.mpr fun h => hg (Or.inl h)
  have hhit : w.2.1.2.hit = false := Bool.eq_false_iff.mpr fun h => hg (Or.inr h)
  have hadv : w.2.2.advance = false := Bool.eq_false_iff.mpr ha
  have hkey : PrivateRate.hit sk w.2.1.1.1 = false := Bool.eq_false_iff.mpr hk
  obtain ⟨⟨b, rq⟩, hres, hb⟩ := Option.map_eq_some_iff.mp hv
  have hb' : b = true := hb
  subst hb'
  obtain ⟨hash, h1, h2, h3, h4, h5⟩ := hVH a Q t g w hw sk hflag hhit hadv hkey
  obtain ⟨msg, sig, hacc, hfresh, hq, hlen⟩ := hRW a Q hash sk w.1 h1 rq hres
  have hhist2 : ∀ (m : Message) (s : Bytes Spec.frozen.S), (m, s) ∈ histOf hash sk rq →
      Spec.eval hash (Spec.sign Spec.frozen sk m) = some s ∧ m ∈ rq := by
    intro m s he
    obtain ⟨m', hm', hme⟩ := List.mem_filterMap.mp he
    obtain ⟨s', hs', heq⟩ := Option.map_eq_some_iff.mp hme
    cases heq
    exact ⟨hs', hm'⟩
  have hhist : ∀ e ∈ histOf hash sk rq, Spec.eval hash (Spec.sign Spec.frozen sk e.1) = some e.2 :=
    fun e he => (hhist2 e.1 e.2 he).1
  have hrq : ∀ e ∈ histOf hash sk rq, e.1 ∈ rq := fun e he => (hhist2 e.1 e.2 he).2
  have hmemhist : ∀ m s, m ∈ rq → Spec.eval hash (Spec.sign Spec.frozen sk m) = some s →
      (m, s) ∈ histOf hash sk rq := fun m s hm hs =>
    List.mem_filterMap.mpr ⟨m, hm, by rw [hs]; rfl⟩
  have hfresh' : (msg, sig) ∉ histOf hash sk rq := by
    intro hmem
    obtain ⟨hs1, hs2⟩ := hhist2 msg sig hmem
    exact hfresh sig hs2 hs1 rfl
  obtain ⟨p, hdec, hmemq, hne, hcov⟩ := Extract.SpecBridge.winning_frozen hash sk (histOf hash sk rq) hhist
    msg sig hacc hfresh' (fun q hq' => h4 true rq hres q (hq q hq'))
  have hD : Spec.digestInput p.R msg p.dctr = Spec.mdigQuery (BitVec.ofNat 56 p.dctr) p.R msg := rfl
  have hclass : classOf (Spec.digestInput p.R msg p.dctr) = some .mdig := by
    rw [hD]
    exact Spec.classOf_mdig _ _ _
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (h5 _ (hq _ hmemq) hclass)
  have hhy : hash (Spec.digestInput p.R msg p.dctr) = y := h2 _ _ hy
  rw [hhy] at hcov
  have horig := TapeOrigin.origin_run TapeHop.digest_cutoff_le ((hbK g).parallelStateT (layer nL)) (MGL a Q)
    (([], AssemblySites.init0), LState.init) t w hw
  have hadm := Extract.SpecBridge.digestsOf_admissible hash sk (histOf hash sk rq) hhist
  obtain ⟨hyadm, -⟩ := (Cover.covered_iff hadm).mp hcov
  obtain ⟨hDR1, hDR2⟩ := hDR a Q t g w hw true rq hres
  have hRD' := hRD a Q t g w hw true rq hres
  rw [hD] at hy
  rcases TapeOrigin.Origin.classify TapeHop.digest_cutoff_le horig hy with hf | ⟨t', hout, hrej | hacc'⟩
  · -- a logged fresh answer
    have hlen' : w.2.2.used.length ≤ t.length := by
      rw [ht]
      exact hDR2.trans hlen
    have hused : ∀ e ∈ digestsOf hash (histOf hash sk rq), e ∈ w.2.2.used := by
      intro e he
      obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp he
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hxe
      obtain ⟨p'', f, hp'', hR, hs⟩ := Extract.SpecBridge.sign_digest_frozen hash sk x.1 x.2 (hhist x hx)
      rw [hp'] at hp''
      cases hp''
      rw [hR] at hs ⊢
      obtain ⟨-, hacc2⟩ := honest_digest hash sk x.1 p'.dctr f hs
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (hRD' x.1 (hrq x hx))
      have hoe := h3 x.1 o ho
      rw [hoe] at hacc2
      exact horig.accepted_mem_used (m := x.1) (R := o.1) (t := o.2) ho hacc2
    obtain ⟨e, he, hc⟩ := TapeOrigin.freshCovered_tape horig hlen' hused ⟨_, hf, hcov⟩
    exact ⟨e.2, List.mem_map.mpr ⟨e, he, rfl⟩, hc⟩
  · -- a rejected try
    exact absurd hyadm hrej.2
  · -- the accepted point of the message of the forgery
    have hmsg : msg ∈ rq := hDR1 msg (by rw [hout]; exact Option.some_ne_none _)
    have hO : Labels.honestOutcome hash sk msg = (p.R, t') := h3 msg _ hout
    have hRm : Spec.T128 (hash (Spec.randQuery sk msg)) = p.R := congrArg Prod.fst hO
    have hpd : p.dctr < 2 ^ 56 :=
      lt_of_lt_of_le (Extract.SpecBridge.decodeSig_ctr_lt hdec).1 (by decide)
    have hc : p.dctr = t'.1.length := by
      have h := hacc'.1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpd] at h
    cases hsig : Spec.eval hash (Spec.sign Spec.frozen sk msg) with
    | some s =>
      obtain ⟨p'', f, hp'', hR'', hs⟩ := Extract.SpecBridge.sign_digest_frozen hash sk msg s hsig
      rw [hR''] at hs
      obtain ⟨hl, -⟩ := honest_digest hash sk msg p''.dctr f hs
      rw [hO] at hl
      have hcc : p''.dctr = p.dctr := by
        rw [hc]
        exact hl.symm
      exact (hne (msg, s) (hmemhist msg s hmsg hsig) p'' hp'' (by rw [hR'', hRm, hcc])).elim
    | none =>
      obtain ⟨e, he, hidx⟩ := Extract.SpecBridge.covered_nonempty_digest hadm hcov
      obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp he
      obtain ⟨p₂, hp₂, rfl⟩ := Option.map_eq_some_iff.mp hxe
      obtain ⟨p₂', f₂, hp₂', hR₂, hs₂⟩ := Extract.SpecBridge.sign_digest_frozen hash sk x.1 x.2 (hhist x hx)
      rw [hp₂] at hp₂'
      cases hp₂'
      have hparse₂ := (Extract.SpecBridge.search_some hash _ _ _ _ _ _ hs₂).1
      have hf₂ : f₂.idx = (Spec.digestIndex (hash (Spec.digestInput p₂.R x.1 p₂.dctr))).toNat := by
        rw [Spec.parseDigest_bridge] at hparse₂
        split_ifs at hparse₂
        cases hparse₂
        rfl
      have hpy : Spec.frozen.parseDigest y = some ⟨(Spec.digestIndex y).toNat, List.ofFn (Spec.digestChild y),
          List.ofFn (Spec.digestRank y)⟩ := by
        rw [Spec.parseDigest_bridge, if_pos hyadm]
      have hsm : Spec.eval hash (Spec.search (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk msg))) msg)
          Spec.frozen.parseDigest 0 (2 ^ Spec.frozen.dctrBits)) =
          some (t'.1.length, ⟨(Spec.digestIndex y).toNat, List.ofFn (Spec.digestChild y),
            List.ofFn (Spec.digestRank y)⟩) := by
        rw [Labels.digest_search_transcript, hO]
        simp [hacc'.2, hpy]
      rw [hR₂] at hs₂
      have key := OrphanRow.orphanRow hash sk x.1 msg p₂.dctr t'.1.length f₂ _ hs₂ hsm (by
        rw [hf₂, hidx])
      rw [hhist x hx, hsig] at key
      simp at key

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.terminalStep_of
