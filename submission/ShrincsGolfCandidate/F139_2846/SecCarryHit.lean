import ShrincsGolfCandidate.F139_2846.Completeness
import ShrincsGolfCandidate.F139_2846.Wire
import ShrincsGolfCandidate.F139_2846.SecAdvance
import ShrincsGolfCandidate.F139_2846.SecTransfer
import ShrincsGolfCandidate.F139_2846.SecCoverage

/-!
# F139_2846 WOTS+C Carry Digest-Hit Bound (`wots_digest_collisionC`, `wots_fresh_chargeC`)
-/

namespace ShrincsGolfCandidate.F139_2846.SecCarryHit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Digits DigitsCarry BgsCode Simplex
open SecTransfer SecCoverage SecPlanting
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem wotsChainF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    ∀ steps start (node : NodeC),
      wotsChainF (Function.update h q a) l lf ch ta start node steps =
        wotsChainF h l lf ch ta start node steps := by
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

private theorem xmssNodeMF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) :
    ∀ height idx,
      xmssNodeMF (Function.update h q a) sk l ta height idx = xmssNodeMF h sk l ta height idx := by
  intro height
  induction height with
  | zero =>
    intro idx
    have he : (fun c : Fin (htL l) =>
        wotsChainF (Function.update h q a) l idx c.val ta 0
          (wotsSeedF (Function.update h q a) sk l ta idx c.val) (htW l - 1)) =
        (fun c => wotsChainF h l idx c.val ta 0
          (wotsSeedF h sk l ta idx c.val) (htW l - 1)) := by
      funext c
      have neP : reqPrfWotsPair l.val idx (c.val / 2) ta sk ≠ q := by
        intro eq
        have hk := kindOf_reqPrfWotsPair l.val idx (c.val / 2) ta sk
        rw [eq, kind] at hk
        omega
      have neE : reqPrfWotsExt l.val idx ta sk ≠ q := by
        intro eq
        have hk := kindOf_reqPrfWotsExt l.val idx ta sk
        rw [eq, kind] at hk
        omega
      simp only [wotsSeedF, Function.update_of_ne neP, Function.update_of_ne neE,
        wotsChainF_kind9 h q a kind]
    simp only [xmssNodeMF, wotsLeafF_eq]
    rw [he]
    have ne : reqWotsCompress (htL l) (htL_le_23 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta 0
          (wotsSeedF h sk l ta idx c.val) (htW l - 1)) ≠ q := by
      intro eq
      have hk := kindOf_reqWotsCompress (htL l) (htL_le_23 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta 0
          (wotsSeedF h sk l ta idx c.val) (htW l - 1))
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]
  | succ n ih =>
    intro idx
    simp only [xmssNodeMF]
    rw [ih, ih]
    have ne : reqXmssNode l.val (n + 1) idx ta
        (xmssNodeMF h sk l ta n (2 * idx)) (xmssNodeMF h sk l ta n (2 * idx + 1)) ≠ q := by
      intro eq
      have hk := kindOf_reqXmssNode l.val (n + 1) idx ta
        (xmssNodeMF h sk l ta n (2 * idx)) (xmssNodeMF h sk l ta n (2 * idx + 1))
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]

theorem xmssAuthF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    xmssAuthF (Function.update h q a) sk l ta lf = xmssAuthF h sk l ta lf := by
  funext k
  exact xmssNodeMF_kind9 h q a kind sk l ta k.val _

theorem htTargetF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (pos : Nat) (l : Fin 4) :
    htTargetF (Function.update h q a) sk pos l = htTargetF h sk pos l := by
  unfold htTargetF
  rw [xmssAuthF_kind9 h q a kind]

/-- The collision event accepts any signing limit within the simplex horizon.
If a truncated search succeeds, the selected counter also succeeds in the full search.
-/
def WotsCollisionC (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (canonical : BitVec 256) (t : Nat) (q : Query) : Prop :=
  ∃ limit c, limit ≤ (Kq + 1) * step l ∧
    findWotsCtrF h l lf tree canonical t limit = some c ∧
    reqWotsDigest l.val lf c tree canonical ≠ q ∧
    wotsValidAns l (h q) = true ∧
    wotsRank l (h q) = wotsRank l (h (reqWotsDigest l.val lf c tree canonical)) ∧
    wotsPayload l (h q) = t

theorem wots_digest_collisionC (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : BitVec 256) (t : Nat) (q : Query) :
    Pr[fun ans : BitVec 256 => WotsCollisionC (Function.update h q ans) l lf tree canonical t q |
      ($ᵗ BitVec 256)] ≤ Rates.rHi := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 => wotsAcceptAns l ans t
  let horizon := (Kq + 1) * step l
  let omitted := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (limit c : Nat) (within : limit ≤ horizon)
      (found : findWotsCtrF (Function.update h q ans) l lf tree canonical t limit = some c)
      (ne : wire c ≠ q) : findCtrAux omitted horizon 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    change findCtrAux updated limit 0 = some c at found
    obtain ⟨start, bound, good, earlier⟩ := findCtrAux_spec _ _ _ _ found
    apply Completeness.findCtrAux_of_first _ _ _ _ start (by omega)
    · simpa only [updated, Function.update_of_ne ne, omitted, if_neg ne] using good
    · intro j low high
      by_cases eq : wire j = q
      · simp only [omitted, if_pos eq]
      · simpa only [updated, Function.update_of_ne eq, omitted, if_neg eq] using earlier j low high
  cases target : findCtrAux omitted horizon 0 with
  | none =>
    refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun ans _ hit => ?_))).trans zero_le
    obtain ⟨limit, c, within, found, ne, _⟩ := hit
    have bad := without ans limit c within found ne
    rw [target] at bad
    cases bad
  | some ctr =>
    have hp : t < htT l := by
      have good := (findCtrAux_spec _ _ _ _ target).2.2.1
      have pass : wotsAcceptAns l (h (wire ctr)) t = true := by
        by_cases hit : wire ctr = q
        · simp only [omitted, if_pos hit, Bool.false_eq_true] at good
        · simpa only [omitted, if_neg hit, passes] using good
      exact (wotsAcceptAns_iff l _ t).mp pass |>.2 ▸ wotsPayload_lt l (h (wire ctr))
    refine (probEvent_mono (fun ans _ hit => ?_)).trans
      (uniform_wotsRankPayload_le l (wotsRank l (h (wire ctr))) t hp)
    obtain ⟨limit, c, within, found, ne, hv, hr, ht⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans limit c within found ne))
    subst c
    change wire ctr ≠ q at ne
    change wotsValidAns l (Function.update h q ans q) = true at hv
    change wotsRank l (Function.update h q ans q) = wotsRank l (Function.update h q ans (wire ctr)) at hr
    change wotsPayload l (Function.update h q ans q) = t at ht
    exact ⟨by simpa only [Function.update_self] using hv,
      by simpa only [Function.update_self, Function.update_of_ne ne] using hr,
      by simpa only [Function.update_self] using ht⟩

theorem wots_digest_collisionC_honest (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4)
    (canonical : BitVec 256) (q : Query) (kind : kindOf q = 9) :
    Pr[fun ans : BitVec 256 =>
        WotsCollisionC (Function.update h q ans) l (htLeafIdx pos l) (htTreeAddr pos l) canonical
          (htTargetF (Function.update h q ans) sk pos l) q | ($ᵗ BitVec 256)] ≤ Rates.rHi := by
  simp_rw [htTargetF_kind9 h q _ kind]
  exact wots_digest_collisionC h l (htLeafIdx pos l) (htTreeAddr pos l) canonical (htTargetF h sk pos l) q

theorem wots_fresh_chargeC (E : Finset Query) (memo : QueryCache HashSpec)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : BitVec 256) (t : Nat)
    (q : Query) (inside : q ∈ E) (fresh : memo q = none) :
    Pr[fun words : Words E =>
      WotsCollisionC (SecTransfer.extend E memo words) l lf tree canonical t q |
      ($ᵗ Words E)] ≤ Rates.rHi := by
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
  simp_rw [update]
  exact wots_digest_collisionC (SecTransfer.extend E memo words) l lf tree canonical t q

end ShrincsGolfCandidate.F139_2846.SecCarryHit
