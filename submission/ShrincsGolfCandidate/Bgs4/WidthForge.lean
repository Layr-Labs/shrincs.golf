import ShrincsGolfCandidate.Bgs4.WidthPending
import ShrincsGolfCandidate.Bgs4.WidthRealDomain
import ShrincsGolfCandidate.Bgs4.WidthTargets
import ShrincsGolfCandidate.Bgs4.WidthHonest
import ShrincsGolfCandidate.Bgs4.WidthFullSign

namespace ShrincsGolfCandidate.Bgs4.WidthDetach
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered)
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw extend
theorem outputHit_iff (h : Hash) (v : CircuitVals) {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s,xs)) :
    WidthPending.outputHit s (ansNode (h q)) (v.nv s) = true ↔
    matchesSite (WidthAction.values v) s (ansNode (WidthProjected.hash h q)) := by
  classical
  rw [WidthProjected.binding_target h v hf]
  by_cases hi : s = topRootSite ∨ WidthEdges.narrow s <;>
    simp [WidthPending.outputHit,WidthPending.same,WidthPending.smallOut,WidthPending.isNarrow,hi]

theorem raw_no_forgery {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog bgs4Sizes} {msg : Message} {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit (WidthProjected.hash h_real) (skSeedOf sk) (WidthAction.values v))
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) →
      evalWithAnswerFn h_real
        (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (WidthBook.decode w.l.val) (htMaxCtr w.l.val) 0) = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (WidthProjected.verify (msg, nodeLo (v.nv topRootSite), sig)) = some ())
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (WidthProjected.verify (msg, nodeLo (v.nv topRootSite), sig)), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      WidthPending.outputHit s (ansNode (h_real q)) (v.nv s) = true →
      xs = (parents s).map (labelNode (WidthAction.values v)) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
    (hWots : ∀ q w c nd ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, nd) →
      sw w = some (ctr0, cw0) → WidthBook.decode w.l.val (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ nd = v.nv (honestMsgSite w))
    (hMsg : ∀ q c r m gd, Q_ver q → hMsgFrame q = some (c, r, m) →
      decodeHMsg (h_real q) = some gd → BgsOccupancy.bgsDigestCovered sd gd →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (WidthProjected.sign (sk, m)) = some sig' ∧
        r = (h_real (wirePrfMsg (skPrfOf sk) m)).extractLsb' 0 128 ∧
        (∃ gd', evalWithAnswerFn h_real (searchLoop (fun k => wireHMsg k r m) decodeHMsg M_FTS 0) = some (c, gd'))) :
    log.Contains msg sig := by
  apply no_forgery_when_good (h_real := WidthProjected.hash h_real) (v := WidthAction.values v)
      (sd := sd) (sw := sw) (Q_ver := Q_ver) hag hcons
  · intro w c cw hs
    rw [WidthProjected.honest_message,WidthProjected.eval_search_wots]
    exact hswReal w c cw hs
  · simpa only [WidthProjected.verify,WidthAction.eval_run,WidthAction.values_nv,WidthAction.node_lo] using hver
  · intro q hq
    apply hQver q
    have ht := WidthAction.trace_run WidthProjected.wots h_real (verifyIdeal (msg,nodeLo (v.nv topRootSite),sig))
    change q ∈ WidthAction.trace h_real (WidthAction.run _ _)
    rw [ht]
    simpa only [WidthAction.values_nv,WidthAction.node_lo,WidthAction.trace,queriedOn,WidthProjected.hash] using hq
  · intro q s xs hq hf hm
    exact hCirc q s xs hq hf ((outputHit_iff h_real v hf).mpr hm)
  · intro q w c nd c0 cw hq hf hs hw
    have de : decodeWots w.l.val (WidthProjected.hash h_real q) = WidthBook.decode w.l.val (h_real q) := by
      rw [(wireHWots_of_wotsFrame hf).1,WidthProjected.decode_hash_wots]
    rw [de] at hw
    simpa only [WidthProjected.honest_message] using hWots q w c nd c0 cw hq hf hs hw
  · intro q c r m gd hq hf hd hc
    have he : WidthProjected.hash h_real q = h_real q := by
      rw [(wireHMsg_of_hMsgFrame hf).1,WidthProjected.hash_mdig]
    rw [he] at hd
    simpa only [WidthProjected.sign,WidthAction.eval_run,WidthProjected.hash_prfmsg,WidthProjected.eval_search_mdig]
      using hMsg q c r m gd hq hf hd hc

end ShrincsGolfCandidate.Bgs4.WidthDetach
