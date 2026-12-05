import ShrincsGolfCandidate.V3.SpecCarryTop
import ShrincsGolfCandidate.V3.WireCarry
import ShrincsGolfCandidate.V3.Extraction
import ShrincsGolfCandidate.V3.SecAdvance
import ShrincsGolfCandidate.V3.SecTransfer
import ShrincsGolfCandidate.V3.SecCoverage

/-!
# B1 WOTS digest-hit event

The carried payload is fixed before the digest is drawn: it is `htTargetCF`, the low
`htP l` bits of the level-0 authentication node, and that node is an XMSS label.
A kind-9 query is a WOTS digest, so rewriting the oracle there does not change
`xmssAuthF` or the target. The hit itself is still one 128-bit low half, charged at
`BlindCore.risk`, for the fixed target `wotsAcceptC`.

`Security.V3OutputRefines` stays on the S2943 recovering verifier. The B1 program is
`B1OutputRefines`: `v3SignStructCF` / `encodeSigC` / `v3VerifyStructCF` / `decodeSigC`,
with no hypertree counter search.
-/

namespace ShrincsGolfCandidate.V3.SecCarryHit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction Digits BgsCode
open SecTransfer SecCoverage SecPlanting
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem wotsSkF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf ch : Nat) :
    wotsSkF (Function.update h q a) sk l ta lf ch = wotsSkF h sk l ta lf ch := by
  unfold wotsSkF
  have ne : reqPrfWots l.val lf ch ta sk ≠ q := by
    intro eq
    have hk := kindOf_reqPrfWots l.val lf ch ta sk
    rw [eq, kind] at hk
    omega
  rw [Function.update_of_ne ne]

private theorem wotsChainF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    ∀ steps start (node : Node129),
      wotsChainF (Function.update h q a) l lf ch ta node start steps =
        wotsChainF h l lf ch ta node start steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro start node
    simp only [wotsChainF]
    have ne : reqWotsStep l.val lf ch start ta node ≠ q := by
      intro eq
      have hk := kindOf_reqWotsStep l.val lf ch start ta node
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]
    exact ih (start + 1) _

private theorem xmssNodeF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) :
    ∀ height idx,
      xmssNodeF (Function.update h q a) sk l ta height idx = xmssNodeF h sk l ta height idx := by
  intro height
  induction height with
  | zero =>
    intro idx
    have he : (fun c : Fin (htL l) =>
        wotsChainF (Function.update h q a) l idx c.val ta
          (wotsSkF (Function.update h q a) sk l ta idx c.val) 0 (htW l - 1)) =
        (fun c => wotsChainF h l idx c.val ta (wotsSkF h sk l ta idx c.val) 0 (htW l - 1)) := by
      funext c
      rw [wotsSkF_kind9 h q a kind, wotsChainF_kind9 h q a kind]
    simp only [xmssNodeF, wotsLeafRootF]
    rw [he]
    have ne : reqWotsCompress (htL l) (htL_le_22 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta (wotsSkF h sk l ta idx c.val) 0 (htW l - 1)) ≠ q := by
      intro eq
      have hk := kindOf_reqWotsCompress (htL l) (htL_le_22 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta (wotsSkF h sk l ta idx c.val) 0 (htW l - 1))
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]
  | succ n ih =>
    intro idx
    simp only [xmssNodeF]
    split
    · rw [ih, ih]
      have ne : reqXmssNode l.val (n + 1) idx ta
          (xmssNodeF h sk l ta n (2 * idx)) (xmssNodeF h sk l ta n (2 * idx + 1)) ≠ q := by
        intro eq
        have hk := kindOf_reqXmssNode l.val (n + 1) idx ta
          (xmssNodeF h sk l ta n (2 * idx)) (xmssNodeF h sk l ta n (2 * idx + 1))
        rw [eq, kind] at hk
        omega
      rw [Function.update_of_ne ne]
    · exact ih _

/-- An XMSS authentication path does not read a WOTS digest. -/
theorem xmssAuthF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    xmssAuthF (Function.update h q a) sk l ta lf = xmssAuthF h sk l ta lf := by
  funext k
  unfold xmssAuthF
  dsimp only
  split
  · exact xmssNodeF_kind9 h q a kind sk l ta k.val _
  · rfl

/-- The carry target is unchanged by writing a fresh WOTS digest. -/
theorem htTargetCF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    htTargetCF (Function.update h q a) sk l ta lf = htTargetCF h sk l ta lf := by
  unfold htTargetCF
  rw [xmssAuthF_kind9 h q a kind]

theorem siblingTarget_eq_htTarget (h : Hash) (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    carryTarget l (xmssAuthF h sk l ta lf (authZero l)) = htTargetCF h sk l ta lf := rfl

/-- Layer stop against a target fixed before the digest answer is drawn. -/
def wotsStopC (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64) (child : Node) (t : Nat) :
    Option Nat :=
  findWotsCtrCF h l lf tree child t

/-- A fresh WOTS digest matches the low half of one fixed-target first success
only with the uniform low-half probability. `t` is not read from `ans`. -/
theorem wots_digest_collisionC (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : Node) (t : Nat) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrCF (Function.update h q ans) l lf tree canonical t = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ BlindCore.risk := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 =>
    wotsAcceptC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) t
  let omitQuery := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (c : Nat)
      (found : findWotsCtrCF (Function.update h q ans) l lf tree canonical t = some c)
      (ne : wire c ≠ q) :
      findCtrAux omitQuery (htGm l + 1) 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    unfold findWotsCtrCF at found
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
    refine (probEvent_mono (fun ans _ hit => ?_)).trans (SecAdvance.uniform_loNode (loNode (h (wire ctr)))).le
    obtain ⟨c, found, ne, eq⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans c found ne))
    subst c
    exact eq

/-- The same bound for the honest carry target. Kind 9 leaves that target fixed. -/
theorem wots_digest_collisionC_honest (h : Hash) (sk : Node) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : Node) (q : Query) (kind : kindOf q = 9) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrCF (Function.update h q ans) l lf tree canonical
            (htTargetCF (Function.update h q ans) sk l tree lf) = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ BlindCore.risk := by
  have same : (fun ans : BitVec 256 => ∃ c,
      findWotsCtrCF (Function.update h q ans) l lf tree canonical
          (htTargetCF (Function.update h q ans) sk l tree lf) = some c ∧
      reqWotsDigest l.val lf c tree canonical ≠ q ∧
      loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical))) =
      (fun ans => ∃ c,
        findWotsCtrCF (Function.update h q ans) l lf tree canonical
            (htTargetCF h sk l tree lf) = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical))) := by
    funext ans
    rw [htTargetCF_kind9 h q ans kind]
  rw [same]
  exact wots_digest_collisionC h l lf tree canonical (htTargetCF h sk l tree lf) q

def WotsCollisionC (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (canonical : Node) (t : Nat) (q : Query) : Prop :=
  ∃ c, findWotsCtrCF h l lf tree canonical t = some c ∧
    reqWotsDigest l.val lf c tree canonical ≠ q ∧
    loNode (h q) = loNode (h (reqWotsDigest l.val lf c tree canonical))

theorem wots_fresh_chargeC (E : Finset Query) (memo : QueryCache HashSpec)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : Node) (t : Nat)
    (q : Query) (inside : q ∈ E) (fresh : memo q = none) :
    Pr[fun words : Words E =>
      WotsCollisionC (SecTransfer.extend E memo words) l lf tree canonical t q |
      ($ᵗ Words E)] ≤ BlindCore.risk := by
  classical
  let mark : Hash → ProbComp Bool := fun h => pure (decide (WotsCollisionC h l lf tree canonical t q))
  have opened := SecTransfer.extend_sample_query E memo q inside (fun _ h => mark h)
  rw [randomOracle.run_eq, fresh] at opened
  simp only [bind_assoc, pure_bind] at opened
  have swap := evalSPMF_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Words E)
    (fun x words => mark (SecTransfer.extend E (memo.cacheQuery q x) words))
  have law := congrArg (fun law => Pr[(· = true) | law]) (opened.trans swap)
  rw [probEvent_evalSPMF, probEvent_evalSPMF] at law
  simp only [probEvent_bind_eq_expectedValue, mark, probEvent_pure, decide_eq_true_eq] at law
  rw [← SecCoverage.mean_indicator, law]
  refine (expectedValue_mono _ (fun words => ?_)).trans_eq (SecCoverage.mean_const _ _)
  rw [SecCoverage.mean_indicator ($ᵗ BitVec 256) (fun x =>
    WotsCollisionC (SecTransfer.extend E (memo.cacheQuery q x) words) l lf tree canonical t q)]
  have update (x : BitVec 256) :
      SecTransfer.extend E (memo.cacheQuery q x) words =
        Function.update (SecTransfer.extend E memo words) q x := by
    funext p
    by_cases eq : p = q
    · subst p
      simp only [SecTransfer.extend, QueryCache.cacheQuery_self, Option.getD_some, Function.update_self]
    · simp only [SecTransfer.extend, QueryCache.cacheQuery_of_ne _ _ eq, Function.update_of_ne eq]
  refine (probEvent_mono (fun x _ hit => ?_)).trans
    (wots_digest_collisionC (SecTransfer.extend E memo words) l lf tree canonical t q)
  rw [update] at hit
  obtain ⟨c, found, ne, collision⟩ := hit
  exact ⟨c, found, ne, by simpa only [Function.update_self, Function.update_of_ne ne] using collision⟩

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

/-- B1 form of the planted H_MSG freshness fact. The signing log is 2938 bytes wide,
`encodeSigC`, and the verifier is `v3VerifyStructCF`. `Images.sizes` is still 2943,
so this is not the S2943 theorem in `SecPlantedTransfer`. -/
theorem fresh_hmsg_unprogrammedC (h : Hash) (sk : SecretKey) (msg : Message) (wire : CarryShort)
    (s : Sig) (rep : encodeSigC s = wire)
    (log : SigningLog ⟨2938⟩)
    (accept : v3VerifyStructCF h msg (v3KeygenF h sk) s = true)
    (cleared : CarryCleared s)
    (audit : VerificationAudit h sk msg s)
    (fresh : ¬ SigningLog.Contains log msg wire)
    (logged : ∀ e ∈ log, e.2 = (v3SignStructCF h sk e.1).map encodeSigC) :
    ¬ ∃ e ∈ log, ∃ ctr,
      let r := loNode (h (reqPrfMsg (skPrfOf sk) e.1))
      PrefixContains h r e.1 ctr ∧
        reqHMsg ctr r e.1 = reqHMsg s.ctrFts.toNat s.rand msg := by
  intro hit
  obtain ⟨e, he, ctr, within, hq⟩ := hit
  let r := loNode (h (reqPrfMsg (skPrfOf sk) e.1))
  have fields := SecCodec.hMsg_input_injective hq
  have hm : e.1 = msg := fields.2.2
  have hr : r = s.rand := fields.2.1
  have hc : ctr = s.ctrFts.toNat := by
    have counters := fields.1
    change ctr % 2 ^ 25 = s.ctrFts.toNat % 2 ^ 25 at counters
    have small : s.ctrFts.toNat < 2 ^ 25 := s.ctrFts.isLt
    rw [Nat.mod_eq_of_lt within.1, Nat.mod_eq_of_lt small] at counters
    exact counters
  have hp : PrefixContains h s.rand msg s.ctrFts.toNat := by
    rw [← hc, ← hm, ← hr]
    exact within
  have cr := accepted_prefix_counter h s.rand msg s.ctrFts.toNat hp
    (verification_path h sk msg s accept).1
  have rand : s.rand = loNode (h (reqPrfMsg (skPrfOf sk) msg)) := by
    rw [← hm]
    exact hr.symm
  have hs := signing_of_extracted_fields h sk msg s accept cleared audit rand cr
  have entry := logged e he
  rw [hm, hs] at entry
  have hw : e.2 = some (encodeSigC s) := entry
  exact fresh ⟨e, he, hm, hw.trans (congrArg some rep)⟩

/-! ### Wire and the program param-search refines -/

theorem carryCanonical_iff_cleared (s : Sig) : carryCanonical s ↔ CarryCleared s := by
  unfold carryCanonical CarryCleared
  constructor
  · intro h l
    simpa [authZero] using h l
  · intro h l
    simpa [authZero] using h l

theorem decodeSigC_cleared (w : CarryShort) : CarryCleared (decodeSigC w) :=
  (carryCanonical_iff_cleared _).mp (canonical_decodeSigC w)

theorem b1_encode_roundtrip (s : Sig) (cleared : CarryCleared s) :
    decodeSigC (encodeSigC s) = s :=
  decodeSigC_encodeSigC s ((carryCanonical_iff_cleared s).mpr cleared)

/-- Sign and verify shapes for the 2938-byte wire. This is not
`Security.V3OutputRefines`: `Images.sizes` is still 2943, and that predicate still
names the recovering verifier so the S2943 certificate keeps typechecking. -/
def B1SignSpec (h : Hash) (sk : SecretKey) (msg : Message) : Option CarryShort :=
  (v3SignStructCF h sk msg).map encodeSigC

def B1VerifySpec (h : Hash) (msg : Message) (pk : PublicKey) (wire : CarryShort) : Bool :=
  v3VerifyStructCF h msg pk (decodeSigC wire)

def B1OutputRefines
    (signOut : Hash → SecretKey → Message → Option CarryShort)
    (verifyOut : Hash → Message → PublicKey → CarryShort → Option Unit) : Prop :=
  (∀ h sk msg, signOut h sk msg = B1SignSpec h sk msg) ∧
  (∀ h msg pk wire, verifyOut h msg pk wire =
    if B1VerifySpec h msg pk wire then some () else none)

def B1CallsLowerBound
    (signCalls : Hash → SecretKey → Message → Nat)
    (verifyCalls : Hash → Message → CarryShort → Nat) : Prop :=
  (∀ h sk msg, signCallsCF h sk msg ≤ signCalls h sk msg) ∧
  (∀ h msg wire, verifyCallsCF h msg (decodeSigC wire) ≤ verifyCalls h msg wire)

theorem b1_sign_cleared (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructCF h sk msg = some sig) :
    CarryCleared sig ∧ decodeSigC (encodeSigC sig) = sig :=
  ⟨v3SignStructCF_cleared h sk msg sig hs,
    b1_encode_roundtrip sig (v3SignStructCF_cleared h sk msg sig hs)⟩

end ShrincsGolfCandidate.V3.SecCarryHit
