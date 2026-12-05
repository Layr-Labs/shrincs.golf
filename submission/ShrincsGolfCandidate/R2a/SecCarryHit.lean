import ShrincsGolfCandidate.R2a.Extraction
import ShrincsGolfCandidate.R2a.WireIface
import ShrincsGolfCandidate.R2a.SecAdvance
import ShrincsGolfCandidate.R2a.SecTransfer
import ShrincsGolfCandidate.R2a.SecCoverage

/-!
# R2a WOTS digest-hit event

The carried payload is fixed before the digest is drawn: it is `htTargetF`, the low `htP l` bits
of the level-0 authentication node, and that node is an XMSS label. A kind-9 query is a WOTS
digest, so rewriting the oracle there does not change `xmssAuthF` or the target. The hit is one
radix-5 Merkle-form value of the fixed-target first success, charged at `rHi`.
-/

namespace ShrincsGolfCandidate.R2a.SecCarryHit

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
    have ne : reqWotsCompress (htL l) (htL_le_23 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta (wotsSkF h sk l ta idx c.val) 0 (htW l - 1)) ≠ q := by
      intro eq
      have hk := kindOf_reqWotsCompress (htL l) (htL_le_23 l) l.val idx ta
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
theorem htTargetF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    htTargetF (Function.update h q a) sk l ta lf = htTargetF h sk l ta lf := by
  unfold htTargetF
  rw [xmssAuthF_kind9 h q a kind]

theorem siblingTarget_eq_htTarget (h : Hash) (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    carryTarget l (xmssAuthF h sk l ta lf (authZero l)) = htTargetF h sk l ta lf := rfl

/-- Layer stop against a target fixed before the digest answer is drawn. -/
def wotsStopC (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64) (child : BitVec 256) (t : Nat) :
    Option Nat :=
  findWotsCtrF h l lf tree child t

/-- A fresh WOTS digest matches the low half of one fixed-target first success
only with the uniform low-half probability. `t` is not read from `ans`. -/
theorem wots_digest_collisionC (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : BitVec 256) (t : Nat) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ R2aRates.rHi := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 =>
    wotsAcceptC l (loNode ans).1 (loNode ans).2 t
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
    refine (probEvent_mono (fun ans _ hit => ?_)).trans (R2aRates.uniform_loNode (loNode (h (wire ctr))))
    obtain ⟨c, found, ne, eq⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans c found ne))
    subst c
    exact eq

/-- The same bound for the honest carry target. Kind 9 leaves that target fixed. -/
theorem wots_digest_collisionC_honest (h : Hash) (sk : Node) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : BitVec 256) (q : Query) (kind : kindOf q = 9) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical
            (htTargetF (Function.update h q ans) sk l tree lf) = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ R2aRates.rHi := by
  have same : (fun ans : BitVec 256 => ∃ c,
      findWotsCtrF (Function.update h q ans) l lf tree canonical
          (htTargetF (Function.update h q ans) sk l tree lf) = some c ∧
      reqWotsDigest l.val lf c tree canonical ≠ q ∧
      loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical))) =
      (fun ans => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical
            (htTargetF h sk l tree lf) = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        loNode ans = loNode (h (reqWotsDigest l.val lf c tree canonical))) := by
    funext ans
    rw [htTargetF_kind9 h q ans kind]
  rw [same]
  exact wots_digest_collisionC h l lf tree canonical (htTargetF h sk l tree lf) q

def WotsCollisionC (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (canonical : BitVec 256) (t : Nat) (q : Query) : Prop :=
  ∃ c, findWotsCtrF h l lf tree canonical t = some c ∧
    reqWotsDigest l.val lf c tree canonical ≠ q ∧
    loNode (h q) = loNode (h (reqWotsDigest l.val lf c tree canonical))

theorem wots_fresh_chargeC (E : Finset Query) (memo : QueryCache HashSpec)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : BitVec 256) (t : Nat)
    (q : Query) (inside : q ∈ E) (fresh : memo q = none) :
    Pr[fun words : Words E =>
      WotsCollisionC (SecTransfer.extend E memo words) l lf tree canonical t q |
      ($ᵗ Words E)] ≤ R2aRates.rHi := by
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

/-- Decoding the R2a wire clears the carried bits. -/
theorem decodeSig_cleared [WireCodec] (w : Short) : CarryCleared (decodeSig w) :=
  WireCodec.decode_cleared w

end ShrincsGolfCandidate.R2a.SecCarryHit
