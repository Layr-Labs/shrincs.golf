import ShrincsGolfCandidate.F139_2846.SecFinishBgs

/-!
# F139_2846 Final Strong Unforgeability Security Theorem (`f5_security`)

Assembles the verifier trace reads, canonical planted pairs, honest BGS diagonal,
WOTS+C layer audit, guardless+guarded BGS exposure audit, and `terminal_audit`,
discharging `(f5Sub layout image).Security` unconditionally (modulo only the
RV64IM machine refinement hypotheses `F5OutputRefines` and `F5CallsLowerBound`).
-/

namespace ShrincsGolfCandidate.F139_2846.SecFinish

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option backward.isDefEq.respectTransparency false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Digits DigitsCarry Simplex BgsCode Wire Extraction SecCodec SecPlantedTransfer
open SecPlanting (Words)
open SecAdvance (Row)
open SecBlindGame (Address Frame decodeFrame address queryTree chainAt guardAt ownerAt edgeAt topAt xmssAt)
open SecFinalTransfer (chainOracle queryH queryNodeM queryNodeC queryMerkleWords gather
  bgsEdgeOracle4 bgsEdgeOracle3 bgsRoundOracleGL4 bgsRoundOracleG4 bgsRoundOracleG3
  bgsTopOracleM bgsOracle htLayerOracle htPrefixOracle verifyTopOracle xmssOracle)
open OccOwner OccFirewall

/-! ### Part 1: Verifier Trace Reads -/

private theorem queryTrace_map {α β : Type} (h : Hash) (f : α → β)
    (p : OracleComp HashSpec α) :
    queryTrace h (f <$> p) = queryTrace h p := by
  rw [map_eq_pure_bind, queryTrace_bind_final]
  simp only [queryTrace, construct_pure, List.append_nil]

private theorem queryTrace_queryH (h : Hash) (q : Query) :
    queryTrace h (queryH q) = [q] := rfl

private theorem queryTrace_queryNodeC (h : Hash) (q : Query) :
    queryTrace h (queryNodeC q) = [q] := by
  rw [queryNodeC, queryTrace_map, queryTrace_queryH]

private theorem queryTrace_queryNodeM (h : Hash) (q : Query) :
    queryTrace h (queryNodeM q) = [q] := by
  rw [queryNodeM, queryTrace_map, queryTrace_queryH]

private theorem chain_reads (h : Hash) (req : Nat → NodeC → Query) (x y : NodeC)
    (start n : Nat) (p : Query × Query) (mem : p ∈ chainChecks h req x y start n) :
    p.1 ∈ queryTrace h (chainOracle req x start n) := by
  induction n generalizing start x y with
  | zero => cases mem
  | succ n ih =>
    rw [chainOracle, queryTrace_bind_final, SecFinalTransfer.eval_queryNodeC, queryTrace_queryNodeC]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact List.mem_append_left _ (List.mem_singleton_self _)
    · exact List.mem_append_right _ (ih _ _ _ tail)

private theorem trace_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → OracleComp HashSpec α)
    (i : Fin n) (q : Query) (mem : q ∈ queryTrace h (f i)) :
    q ∈ queryTrace h (gather n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [gather, queryTrace_bind_final]
    cases i using Fin.cases with
    | zero => exact List.mem_append_left _ mem
    | succ i =>
      rw [queryTrace_bind_final]
      exact List.mem_append_right _ (List.mem_append_left _ (ih _ _ mem))

private theorem xmss_reads (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (k : Fin (htH l)) (n : Nat) (hn : n ≤ htH l)
    (within : k.val < n) :
    let i := lf / 2 ^ k.val
    let cur := xmssClimbMF h l lf tree auth leaf k.val (Nat.le_of_lt k.isLt)
    mergeRequestM (w0XmssNode l.val (k.val + 1) (i / 2)) tree (ordered i cur (auth k)) ∈
      queryTrace h (xmssOracle l tree lf leaf auth n hn) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [xmssOracle, queryTrace_bind_final, SecFinalTransfer.eval_xmssOracle, queryTrace_queryNodeM]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih (by omega) earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      exact List.mem_singleton_self _

private theorem prefix_reads (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) (auth0 : NodeM)
    (valid : wotsValidAns l (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr
      (htTreeAddr pos l) claim)) = true)
    (splice : carrySplice l s.authQuot (wotsPayload l (h (reqWotsDigest l.val
      (htLeafIdx pos l) s.ctr (htTreeAddr pos l) claim))) = some auth0)
    (p : Query × Query) (mem : p ∈ wotsPrefixChecks h sk pos l s claim auth0) :
    p.1 ∈ queryTrace h (htPrefixOracle pos l s claim) := by
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let digest := h (reqWotsDigest l.val lf s.ctr tree claim)
  let digs := unrankWots l (Digits.wotsRank l digest)
  let req := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let ends := fun c => wotsChainF h l lf c.val tree (htW l - 1 - digs c) (s.wots c) (digs c)
  let chains := fun c : Fin (htL l) =>
    chainOracle (chainRequest (w0WotsStep l.val lf c.val) tree) (s.wots c)
      (htW l - 1 - digs c) (digs c)
  have he : evalWithAnswerFn h (gather (htL l) chains) = ends := by
    rw [SecFinalTransfer.eval_gather]
    funext c
    exact (SecFinalTransfer.eval_chainOracle ..).trans (wots_chain ..)
  rw [htPrefixOracle, queryTrace_bind_final, SecFinalTransfer.eval_queryH]
  apply List.mem_append_right
  simp only [valid, Bool.not_true, Bool.false_eq_true, if_false, splice]
  change p.1 ∈ queryTrace h (gather (htL l) chains >>= fun e => queryNodeM (req e) >>= fun leaf =>
    some <$> xmssOracle l tree lf leaf (authFromFirst l s auth0) (htH l - 1) (Nat.sub_le ..))
  simp only [queryTrace_bind_final, he, SecFinalTransfer.eval_queryNodeM, queryTrace_queryNodeM, queryTrace_map]
  rcases List.mem_cons.mp mem with rfl | tail
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  · rcases List.mem_append.mp tail with xmss | chain
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp xmss
      exact List.mem_append_right _ (List.mem_append_right _
        (xmss_reads h l tree lf (loNodeM (h (req ends))) (authFromFirst l s auth0)
          ⟨j.val, j.isLt.trans_le (Nat.sub_le ..)⟩ _ _ j.isLt))
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp chain
      exact List.mem_append_left _ (trace_gather h _ chains c _ (chain_reads h _ _ _ _ _ p hc))

private theorem lower_read (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (hl : l ≠ 3)
    (s : HtLayerSig l) (claim : BitVec 256) (cur : NodeM)
    (ok : verifyHtPrefixF h pos l claim s = some cur) :
    (lowerTopCheck h sk pos l hl s cur).1 ∈ queryTrace h (htLayerOracle pos l s claim hl) := by
  rw [htLayerOracle, queryTrace_bind_final, SecFinalTransfer.eval_htPrefixOracle, ok]
  apply List.mem_append_right
  rw [queryTrace_map, queryTrace_queryH]
  exact List.mem_singleton_self _

private theorem top_reads (h : Hash) (sk : Node) (pk : PublicKey) (pos payload : Nat)
    (quot : Fin qTopCap) (cur : NodeM) (p : Query × Query)
    (mem : p ∈ topCandidateChecks h sk pos payload quot cur) :
    p.1 ∈ queryTrace h (verifyTopOracle pk pos payload quot cur) := by
  obtain ⟨b, _, pick⟩ := List.mem_filterMap.mp mem
  dsimp only at pick
  split at pick
  · rename_i fits
    cases pick
    rw [verifyTopOracle, queryTrace_bind_final]
    apply List.mem_append_left
    apply trace_gather h _ _ b
    rw [queryTrace_bind_final, queryTrace_queryH]
    exact List.mem_append_left _ (by simpa only [if_pos fits] using List.mem_singleton_self _)
  · cases pick

private theorem bgs_edge_reads4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leaf : NodeC)
    (k : Fin 4) (n : Nat) (within : k.val < n) (p : Query × Query)
    (mem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges
      (bgsClimb4From h tree ri ow lf digs edges leaf k.val) k) :
    p.1 ∈ queryTrace h (bgsEdgeOracle4 tree ri ow lf digs edges leaf n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsEdgeOracle4, queryTrace_bind_final, SecFinalTransfer.eval_bgsEdgeOracle4]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      rw [dif_pos k.isLt]
      simp only [queryTrace_bind_final, SecFinalTransfer.eval_chainOracle, queryTrace_queryNodeC]
      rcases List.mem_cons.mp mem with rfl | rest
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
      · rcases List.mem_append.mp rest with left | right
        · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p left)
        · exact List.mem_append_right _ (List.mem_append_left _ (chain_reads h _ _ _ _ _ p right))

private theorem bgs_levels4_reads (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leaf : NodeC)
    (p : Query × Query)
    (mem : p ∈ bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leaf) :
    p.1 ∈ queryTrace h (bgsEdgeOracle4 tree ri ow lf digs edges leaf 4) := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp mem
  exact bgs_edge_reads4 h sk tree ri ow lf nextRoot digs edges leaf k 4 k.isLt p hk

private theorem bgs_round_readsGL4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (child : NodeC)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecksGL4 h sk tree ri ow lf nextRoot digs edges child) :
    p.1 ∈ queryTrace h (bgsRoundOracleGL4 tree ri ow lf digs edges child) := by
  rw [bgsRoundOracleGL4, queryTrace_bind_final, SecFinalTransfer.eval_queryNodeC, queryTrace_queryNodeC]
  rcases List.mem_cons.mp mem with rfl | lvls
  · exact List.mem_append_left _ (List.mem_singleton_self _)
  · exact List.mem_append_right _ (bgs_levels4_reads h sk tree ri ow lf nextRoot digs edges _ p lvls)

private theorem bgs_round_readsG4 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecksG4 h sk tree ow lf nextRoot digs sg child) :
    p.1 ∈ queryTrace h (bgsRoundOracleG4 tree ow lf digs sg child) := by
  rw [bgsRoundOracleG4, queryTrace_bind_final, SecFinalTransfer.eval_chainOracle,
    queryTrace_bind_final, SecFinalTransfer.eval_queryNodeC, queryTrace_queryNodeC]
  rcases List.mem_cons.mp mem with rfl | rest
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  · rcases List.mem_append.mp rest with guard | lvls
    · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p guard)
    · exact List.mem_append_right _ (List.mem_append_right _
        (bgs_levels4_reads h sk tree 5 ow lf nextRoot _ sg.edges _ p lvls))

private theorem bgs_edge_reads3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leaf : NodeC)
    (k : Fin 3) (n : Nat) (within : k.val < n) (p : Query × Query)
    (mem : p ∈ bgsLevelChecks3 h sk tree ow lf digs edges
      (bgsClimb3From h tree ow lf digs edges leaf k.val) k) :
    p.1 ∈ queryTrace h (bgsEdgeOracle3 tree ow lf digs edges leaf n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsEdgeOracle3, queryTrace_bind_final, SecFinalTransfer.eval_bgsEdgeOracle3]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      rw [dif_pos k.isLt]
      simp only [queryTrace_bind_final, SecFinalTransfer.eval_chainOracle, queryTrace_queryNodeC]
      rcases List.mem_cons.mp mem with rfl | rest
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
      · rcases List.mem_append.mp rest with left | right
        · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p left)
        · exact List.mem_append_right _ (List.mem_append_left _ (chain_reads h _ _ _ _ _ p right))

private theorem bgs_round_readsG3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg) :
    p.1 ∈ queryTrace h (bgsRoundOracleG3 tree ow lf digs sg) := by
  rw [bgsRoundOracleG3, queryTrace_bind_final, SecFinalTransfer.eval_chainOracle,
    queryTrace_bind_final, SecFinalTransfer.eval_queryNodeC, queryTrace_queryNodeC]
  rcases List.mem_cons.mp mem with rfl | rest
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  · rcases List.mem_append.mp rest with guard | lvls
    · exact List.mem_append_left _ (chain_reads h _ _ _ _ _ p guard)
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp lvls
      exact List.mem_append_right _ (List.mem_append_right _
        (bgs_edge_reads3 h sk tree ow lf _ sg.edges _ k 3 k.isLt p hk))

private theorem bgs_top0_reads (h : Hash) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (n : Nat) :
    mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree (ordered u leaf0 uPath0) ∈
      queryTrace h (bgsTopOracleM tree u uPath0 uPath leaf0 n) := by
  induction n with
  | zero =>
    rw [bgsTopOracleM, queryTrace_queryNodeM]
    exact List.mem_singleton_self _
  | succ n ih =>
    rw [bgsTopOracleM, queryTrace_bind_final]
    exact List.mem_append_left _ ih

private theorem bgs_topMid_reads (h : Hash) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC)
    (k : Fin 3) (n : Nat) (within : k.val < n) :
    let idx := u / 2 ^ (k.val + 1)
    mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
      (ordered idx (bgsTopClimbM h tree u uPath0 uPath leaf0 k.val) (uPath ⟨k.val, by omega⟩)) ∈
      queryTrace h (bgsTopOracleM tree u uPath0 uPath leaf0 n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bgsTopOracleM, queryTrace_bind_final, SecFinalTransfer.eval_bgsTopOracleM]
    by_cases earlier : k.val < n
    · exact List.mem_append_left _ (ih earlier)
    · have eq : k.val = n := by omega
      subst n
      apply List.mem_append_right
      rw [dif_pos k.isLt, queryTrace_queryNodeM]
      exact List.mem_singleton_self _

private theorem bgs_reads (h : Hash) (sk : Node) (d : HMsgDecoded) (s : Sig)
    (p : Query × Query)
    (mem : p ∈ bgsChecks h sk d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL) :
    p.1 ∈ queryTrace h (bgsOracle d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL) := by
  unfold bgsOracle
  simp only [queryTrace_bind_final, SecFinalTransfer.eval_bgsRoundOracleG3,
    SecFinalTransfer.eval_bgsRoundOracleGL4, SecFinalTransfer.eval_bgsRoundOracleG4,
    SecFinalTransfer.eval_bgsTopOracleM, queryTrace_queryH]
  unfold bgsChecks at mem
  rcases List.mem_append.mp mem with pre5 | hL
  · rcases List.mem_append.mp pre5 with pre4 | hLo
    · rcases List.mem_append.mp pre4 with pre3 | h5
      · rcases List.mem_append.mp pre3 with pre2 | hHi
        · rcases List.mem_append.mp pre2 with hTop | h0
          · -- cTop
            simp only [List.mem_append]
            right; right; right; right; right; right; right; right; right; right; right; right
            rcases List.mem_cons.mp hTop with rfl | hrest
            · left; exact bgs_top0_reads h (bgsTree d) d.uInit.val s.uPath0 s.uPath _ 3
            · rcases List.mem_cons.mp hrest with rfl | hmid
              · right; exact List.mem_singleton_self _
              · left
                obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmid
                exact bgs_topMid_reads h (bgsTree d) d.uInit.val s.uPath0 s.uPath _ k 3 k.isLt
          · -- c0
            simp only [List.mem_append]
            right; right; right; right; right; right; right; right; right; right; right; left
            exact bgs_round_readsGL4 h sk (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
              _ (r0Digit d.rk0) s.bgs0 _ p h0
        · -- cHi
          obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hHi
          simp only [List.mem_append]
          fin_cases r
          · right; right; right; right; right; right; right; right; right; right; left
            exact bgs_round_readsGL4 h sk (bgsTree d) 1 _ _ _ _ _ _ p hr
          · right; right; right; right; right; right; right; right; right; left
            exact bgs_round_readsGL4 h sk (bgsTree d) 2 _ _ _ _ _ _ p hr
          · right; right; right; right; right; right; right; right; left
            exact bgs_round_readsGL4 h sk (bgsTree d) 3 _ _ _ _ _ _ p hr
          · right; right; right; right; right; right; right; left
            exact bgs_round_readsGL4 h sk (bgsTree d) 4 _ _ _ _ _ _ p hr
      · -- c5
        simp only [List.mem_append]
        right; right; right; right; right; right; left
        exact bgs_round_readsG4 h sk (bgsTree d) _ _ _ _ _ _ p h5
    · -- cLo
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hLo
      simp only [List.mem_append]
      fin_cases r
      · right; right; right; right; right; left
        exact bgs_round_readsGL4 h sk (bgsTree d) 6 _ _ _ _ _ _ p hr
      · right; right; right; right; left
        exact bgs_round_readsGL4 h sk (bgsTree d) 7 _ _ _ _ _ _ p hr
      · right; right; right; left
        exact bgs_round_readsGL4 h sk (bgsTree d) 8 _ _ _ _ _ _ p hr
      · right; right; left
        exact bgs_round_readsGL4 h sk (bgsTree d) 9 _ _ _ _ _ _ p hr
      · right; left
        exact bgs_round_readsGL4 h sk (bgsTree d) 10 _ _ _ _ _ _ p hr
  · -- cL
    exact List.mem_append_left _ (bgs_round_readsG3 h sk (bgsTree d) _ _ _ _ p hL)

private def layerClaim (h : Hash) (d : HMsgDecoded) (s : Sig) (x y z : BitVec 256) :
    Fin 4 → BitVec 256 := ![bgsVerifySigF h d s.toBgsSig, x, y, z]

private structure VerifierReads (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (x y z : BitVec 256) (cur : NodeM) : Prop where
  bgs : ∀ p ∈ bgsChecks h (skSeedOf sk) (decipher h msg s)
      s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL,
    p.1 ∈ queryTrace h (SecFinalTransfer.verifyOracle msg (keygenF h sk) s)
  prefixChecks : let d := decipher h msg s
    ∀ l auth0, ∀ p ∈ wotsPrefixChecks h (skSeedOf sk) d.pos.val l (s.ht l)
        (layerClaim h d s x y z l) auth0,
      carrySplice l (s.ht l).authQuot (wotsPayload l (h (reqWotsDigest l.val (htLeafIdx d.pos.val l)
        (s.ht l).ctr (htTreeAddr d.pos.val l) (layerClaim h d s x y z l)))) = some auth0 →
      p.1 ∈ queryTrace h (SecFinalTransfer.verifyOracle msg (keygenF h sk) s)
  lower : let d := decipher h msg s
    ∀ l (hl : l ≠ 3) node, verifyHtPrefixF h d.pos.val l (layerClaim h d s x y z l) (s.ht l) = some node →
      (lowerTopCheck h (skSeedOf sk) d.pos.val l hl (s.ht l) node).1 ∈
        queryTrace h (SecFinalTransfer.verifyOracle msg (keygenF h sk) s)
  top : let d := decipher h msg s
    ∀ p ∈ topCandidateChecks h (skSeedOf sk) d.pos.val
        (hmsgPayload (h (reqHMsgFolded s.salt msg))) s.topQuot cur,
      p.1 ∈ queryTrace h (SecFinalTransfer.verifyOracle msg (keygenF h sk) s)
  digest : let d := decipher h msg s
    ∀ l, reqWotsDigest l.val (htLeafIdx d.pos.val l) (s.ht l).ctr
        (htTreeAddr d.pos.val l) (layerClaim h d s x y z l) ∈
      queryTrace h (SecFinalTransfer.verifyOracle msg (keygenF h sk) s)

private theorem verifier_reads {h : Hash} {sk : SecretKey} {msg : Message} {s : Sig}
    (hv : s.validTail = true) (accept : hmsgValid (h (reqHMsgFolded s.salt msg)) = true)
    (x y z : BitVec 256) (cur : NodeM) (path : VerifyPath h sk msg s x y z cur) :
    VerifierReads h sk msg s x y z cur := by
  let d := decipher h msg s
  let t := d.pos.val
  let b := bgsVerifySigF h d s.toBgsSig
  let pk := keygenF h sk
  let a := h (reqHMsgFolded s.salt msg)
  let bg := bgsOracle d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  let p0 := htLayerOracle t 0 (s.ht 0) b (by decide)
  let p1 := htLayerOracle t 1 (s.ht 1) x (by decide)
  let p2 := htLayerOracle t 2 (s.ht 2) y (by decide)
  let p3 := htPrefixOracle t 3 (s.ht 3) z
  let top := verifyTopOracle pk t (hmsgPayload a) s.topQuot cur
  obtain ⟨h0, h1, h2, h3, _⟩ := path
  have trace : queryTrace h (SecFinalTransfer.verifyOracle msg pk s) =
      queryTrace h (queryH (reqHMsgFolded s.salt msg)) ++
        (queryTrace h bg ++ (queryTrace h p0 ++ (queryTrace h p1 ++ (queryTrace h p2 ++
          (queryTrace h p3 ++ queryTrace h top))))) := by
    have hit0 : verifyHtLayer256F h t 0 b (s.ht 0) (by decide) = some x := h0
    have hit1 : verifyHtLayer256F h t 1 x (s.ht 1) (by decide) = some y := h1
    have hit2 : verifyHtLayer256F h t 2 y (s.ht 2) (by decide) = some z := h2
    have hit3 : verifyHtPrefixF h t 3 z (s.ht 3) = some cur := h3
    dsimp only [t, b, d, a, decipher, bgsVerifySigF] at hit0 hit1 hit2 hit3
    unfold SecFinalTransfer.verifyOracle
    simp only [hv, accept, Bool.not_true, Bool.false_eq_true, if_false, queryTrace_bind_final,
      SecFinalTransfer.eval_queryH, SecFinalTransfer.eval_bgsOracle, SecFinalTransfer.eval_htLayerOracle,
      SecFinalTransfer.eval_htPrefixOracle, hit0, hit1, hit2, hit3]
    dsimp only [bg, p0, p1, p2, p3, top, t, b, d, a, decipher, bgsVerifySigF]
  have left {l : Fin 4} (hl : l ≠ 3) {q : Query}
      (read : q ∈ queryTrace h (htPrefixOracle t l (s.ht l) (layerClaim h d s x y z l))) :
      q ∈ queryTrace h (htLayerOracle t l (s.ht l) (layerClaim h d s x y z l) hl) := by
    rw [htLayerOracle, queryTrace_bind_final]
    exact List.mem_append_left _ read
  have prefixTrace (l : Fin 4) (q : Query) (read : q ∈
      queryTrace h (htPrefixOracle t l (s.ht l) (layerClaim h d s x y z l))) :
      q ∈ queryTrace h (SecFinalTransfer.verifyOracle msg pk s) := by
    rw [trace]
    simp only [List.mem_append]
    fin_cases l
    · exact Or.inr (Or.inr (Or.inl (left (by decide) read : q ∈ queryTrace h p0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (left (by decide) read : q ∈ queryTrace h p1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (left (by decide) read : q ∈ queryTrace h p2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl read)))))
  have prefOf {l : Fin 4} (hl : l ≠ 3) {claim root}
      (ok : verifyHtLayer256F h t l claim (s.ht l) hl = some root) :
      ∃ node, verifyHtPrefixF h t l claim (s.ht l) = some node := by
    unfold verifyHtLayer256F at ok
    cases eq : verifyHtPrefixF h t l claim (s.ht l)
    · rw [eq] at ok; cases ok
    · exact ⟨_, rfl⟩
  have okPrefix (l : Fin 4) : ∃ node,
      verifyHtPrefixF h t l (layerClaim h d s x y z l) (s.ht l) = some node := by
    fin_cases l
    · exact prefOf (by decide) h0
    · exact prefOf (by decide) h1
    · exact prefOf (by decide) h2
    · exact ⟨cur, h3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p mem
    rw [trace]
    exact List.mem_append_right _ (List.mem_append_left _ (bgs_reads h _ d s p mem))
  · dsimp only
    intro l auth0 p mem splice
    obtain ⟨node, ok⟩ := okPrefix l
    have valid := (verifyHtPrefixF_open h t l _ (s.ht l) node ok).1
    exact prefixTrace l _ (prefix_reads h _ t l _ _ _ valid splice p mem)
  · dsimp only
    intro l hl node ok
    have read := lower_read h (skSeedOf sk) t l hl (s.ht l) (layerClaim h d s x y z l) node ok
    rw [trace]
    simp only [List.mem_append]
    fin_cases l
    · exact Or.inr (Or.inr (Or.inl read))
    · exact Or.inr (Or.inr (Or.inr (Or.inl read)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl read))))
    · exact (hl rfl).elim
  · dsimp only
    intro p mem
    rw [trace]
    simp only [List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (top_reads h _ pk t _ _ cur p mem))))))
  · dsimp only
    intro l
    apply prefixTrace l
    unfold htPrefixOracle
    rw [queryTrace_bind_final, queryTrace_queryH]
    exact List.mem_append_left _ (List.mem_singleton_self _)

/-! ### Part 2: Canonical Planted Pairs (`CanonicalPair t.low p`) -/

private noncomputable def plantedHash (t : Tables) (words : Words t.queries) : Hash :=
  seededReference t.queries t.all t.key t.seeds t.rows words

private def CanonicalPair (g : BlindCore.Table Address) (p : Query × Query) : Prop :=
  ∃ f fc, decode p.1 = some f ∧ decode p.2 = some fc ∧ f.site = fc.site ∧ fc.Matches g

private theorem chain_pairs (h : Hash) (g : BlindCore.Table Address) (req : Nat → NodeC → Query)
    (actual seed : NodeC) (start n : Nat)
    (paired : ∀ j, start ≤ j → j < start + n → ∀ x,
      CanonicalPair g (req j x, req j (chain h req seed 0 j)))
    (p : Query × Query) (mem : p ∈ chainChecks h req actual (chain h req seed 0 start) start n) :
    CanonicalPair g p := by
  induction n generalizing start actual with
  | zero => cases mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact paired start le_rfl (by omega) actual
    · have step : chain h req seed 0 (start + 1) = loNodeC (h (req start (chain h req seed 0 start))) := by
        rw [chain_add h req seed 0 start 1, Nat.zero_add]
        rfl
      rw [← step] at tail
      exact ih _ _ (fun j low high x => paired j (by omega) (by omega) x) tail

private theorem wots_chain_pairs (t : Tables) (words : Words t.queries) (l : Fin 4) (lf : Nat)
    (leaf : lf < 4096) (tree : BitVec 64) (c : Fin (htL l)) (x : NodeC) (start n : Nat)
    (cap : start + n < 257) (p : Query × Query)
    (mem : p ∈ chainChecks (plantedHash t words) (chainRequest (w0WotsStep l.val lf c.val) tree)
      x (chainNode (plantedHash t words) (skSeedOf t.key) l lf tree c start) start n) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let req := chainRequest (w0WotsStep l.val lf c.val) tree
  let seed := wotsSeedF h (skSeedOf t.key) l tree lf c.val
  change p ∈ chainChecks h req x (wotsChainF h l lf c.val tree 0 seed start) start n at mem
  rw [← wots_chain] at mem
  refine chain_pairs h t.low req x seed start n (fun j _ small v => ?_) p mem
  have ch : c.val < 256 := c.isLt.trans_le ((htL_le_23 l).trans (by decide))
  let a := chainAt l.val lf c.val j tree
  let site := address (w0WotsStep l.val lf c.val j) tree
  let canon := chain h req seed 0 j
  let label := fun val => if j = 0 then BlindCore.Label.seed val else .chain val
  have dec (val : NodeC) : decode (req j val) = some ⟨site, [(a, label val)]⟩ :=
    decodeWots l.val lf c.val j (l.isLt.trans (by decide)) leaf ch (by omega) tree val
  refine ⟨_, _, dec v, dec canon, rfl, ?_⟩
  intro entry within
  rw [List.mem_singleton] at within
  subst entry
  have canonEq := wots_planted t.queries t.all t.key t.seeds t.rows words l lf c.val tree leaf
    (c.isLt.trans_le ((htL_le_23 l).trans (by decide))) j (by omega)
  dsimp only at canonEq
  rw [← wots_chain] at canonEq
  by_cases zero : j = 0
  · simpa only [label, if_pos zero, BlindCore.Label.Matches, Tables.low, a, canon, h, req, seed, plantedHash] using canonEq.symm
  · simpa only [label, if_neg zero, BlindCore.Label.Matches, Tables.low, a, canon, h, req, seed, plantedHash] using canonEq.symm

private theorem xmss_pairs (t : Tables) (words : Words t.queries) (l : Fin 4) (tree : BitVec 64)
    (htree : tree.toNat < 2 ^ 40) (lf : Nat) (leaf : lf < 2 ^ htH l) (x : NodeM)
    (auth : Fin (htH l) → NodeM) (p : Query × Query)
    (mem : p ∈ xmssChecks (plantedHash t words) (skSeedOf t.key) l tree lf x auth) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  let i := lf / 2 ^ k.val
  let parent := i / 2
  have hi : i < 2 ^ (htH l - k.val) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k.val)).mpr
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt k.isLt)]
    exact leaf
  have hsub : htH l - k.val = (htH l - (k.val + 1)) + 1 := by omega
  have right : 2 * parent + 1 < 2 ^ (htH l - k.val) := by
    rw [hsub, pow_succ] at hi ⊢; omega
  have left : 2 * parent < 2 ^ (htH l - k.val) := by omega
  have height : htH l ≤ 10 := by fin_cases l <;> decide
  have pow10 : 2 ^ htH l ≤ 1024 := by fin_cases l <;> decide
  have pSmall : parent < 4096 := by
    have : parent < 2 ^ (htH l - (k.val + 1)) := by rw [hsub, pow_succ] at hi; omega
    exact this.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..)).trans
      (pow10.trans (by decide)))
  have valid : SecBlindGame.ValidXmssMerge l.val (k.val + 1) parent := by
    simp only [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta, Nat.add_sub_cancel]
    exact ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt k.isLt, right⟩
  let canon := xmssNodeMF h (skSeedOf t.key) l tree k.val
  let cur := xmssClimbMF h l lf tree auth x k.val (Nat.le_of_lt k.isLt)
  let act := ordered i cur (auth k)
  let ref := ordered i (canon i) (canon (i ^^^ 1))
  have dec (xy : NodeM × NodeM) := decodeXmss l.val (k.val + 1) parent (l.isLt.trans (by decide))
    (by omega) pSmall valid tree xy.1 xy.2
  refine ⟨_, _, dec act, dec ref, rfl, ?_⟩
  intro entry hr
  have order : ref = (canon (2 * parent), canon (2 * parent + 1)) := ordered_nodes i canon
  rw [order, Nat.add_sub_cancel] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (xmss_planted t.queries t.all t.key t.seeds t.rows words l tree htree k.val (2 * parent) k.isLt.le left).symm
  · rw [List.mem_singleton] at hr
    subst entry
    exact (xmss_planted t.queries t.all t.key t.seeds t.rows words l tree htree k.val (2 * parent + 1) k.isLt.le right).symm

private theorem prefix_pairs (t : Tables) (words : Words t.queries) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) (auth0 : NodeM) (p : Query × Query)
    (mem : p ∈ wotsPrefixChecks (plantedHash t words) (skSeedOf t.key) d.pos.val l s claim auth0) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let tree := htTreeAddr d.pos.val l
  let lf := htLeafIdx d.pos.val l
  have htree : tree.toNat < 2 ^ 40 := htTreeAddr_toNat_lt d.pos.val l d.pos.isLt
  have within : lf < 2 ^ htH l := htLeafIdx_lt_pow d.pos.val l
  have leaf : lf < 4096 := within.trans_le (by fin_cases l <;> decide)
  rcases List.mem_cons.mp mem with rfl | rest
  · have dec := decodeCompress l lf leaf tree htree
    refine ⟨_, _, dec _, dec _, rfl, ?_⟩
    intro entry seen
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp seen
    have hn : htW l - 1 ≠ 0 := by fin_cases l <;> decide
    have planted := wots_planted t.queries t.all t.key t.seeds t.rows words
      l lf c.val tree leaf (c.isLt.trans_le ((htL_le_23 l).trans (by decide)))
      (htW l - 1) (by fin_cases l <;> decide)
    dsimp only at planted
    rw [if_neg hn] at planted
    exact planted.symm
  · rcases List.mem_append.mp rest with xmss | chain
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp xmss
      exact xmss_pairs t words l tree htree lf within _ (authFromFirst l s auth0) _
        (List.mem_map.mpr ⟨⟨k.val, k.isLt.trans_le (Nat.sub_le ..)⟩, List.mem_finRange _, rfl⟩)
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp chain
      have width : htW l ≤ 70 := by fin_cases l <;> decide
      let rank := Digits.wotsRank l (h (reqWotsDigest l.val lf s.ctr tree claim))
      let count := unrankWots l rank c
      have countBound : count < htW l := unrankWots_lt l rank c
      exact wots_chain_pairs t words l lf leaf tree c (s.wots c)
        (htW l - 1 - count) count (by omega) p hc

private theorem xmss_top_pair (t : Tables) (words : Words t.queries) (l : Fin 4) (tree : BitVec 64)
    (htree : tree.toNat < 2 ^ 40) (actual : NodeM × NodeM) :
    let h := plantedHash t words
    let node := xmssNodeMF h (skSeedOf t.key) l tree (htH l - 1)
    CanonicalPair t.low (reqXmssNode l.val (htH l) 0 tree actual.1 actual.2,
      reqXmssNode l.val (htH l) 0 tree (node 0) (node 1)) := by
  have pos := htH_pos l
  have valid : SecBlindGame.ValidXmssMerge l.val (htH l) 0 := by
    rw [SecBlindGame.ValidXmssMerge, dif_pos l.isLt, Fin.eta]
    rw [show htH l - (htH l - 1) = 1 by omega]
    exact ⟨pos, le_rfl, by decide⟩
  have dec := decodeXmss l.val (htH l) 0 (l.isLt.trans (by decide))
    (htH_lt_16 l) (by decide) valid tree
  refine ⟨_, _, dec _ _, dec _ _, rfl, ?_⟩
  intro entry mem
  rw [List.mem_cons, List.mem_singleton] at mem
  have width : htH l - (htH l - 1) = 1 := by omega
  rcases mem with rfl | rfl
  · exact (xmss_planted t.queries t.all t.key t.seeds t.rows words l tree htree _ 0
      (Nat.sub_le ..) (by rw [width]; decide)).symm
  · exact (xmss_planted t.queries t.all t.key t.seeds t.rows words l tree htree _ 1
      (Nat.sub_le ..) (by rw [width]; decide)).symm

private theorem lower_pair (t : Tables) (words : Words t.queries) (d : HMsgDecoded) (l : Fin 4) (hl : l ≠ 3)
    (s : HtLayerSig l) (cur : NodeM) :
    CanonicalPair t.low (lowerTopCheck (plantedHash t words) (skSeedOf t.key) d.pos.val l hl s cur) :=
  xmss_top_pair t words l (htTreeAddr d.pos.val l) (htTreeAddr_toNat_lt d.pos.val l d.pos.isLt) _

private theorem top_pairs (t : Tables) (words : Words t.queries) (d : HMsgDecoded) (payload : Nat)
    (quot : Fin qTopCap) (cur : NodeM) (p : Query × Query)
    (mem : p ∈ topCandidateChecks (plantedHash t words) (skSeedOf t.key) d.pos.val payload quot cur) :
    CanonicalPair t.low p := by
  obtain ⟨b, _, eq⟩ := List.mem_filterMap.mp mem
  dsimp only at eq
  split at eq
  · cases eq
    exact xmss_top_pair t words 3 0#64 (by decide) _
  · cases eq

private theorem guard_chain_pairs (t : Tables) (words : Words t.queries)
    (ri ow lf : Nat) (tree : BitVec 64) (round : ri < 12) (owner : ow < 256) (leaf : lf < 16)
    (x : NodeC) (start n : Nat) (cap : start + n ≤ 32) (p : Query × Query)
    (mem : let h := plantedHash t words
      let req := chainRequest (w0BgsGuard ri ow lf) tree
      let seed := loNodeC (h (reqPrfBgs ri ow lf tree (skSeedOf t.key)))
      p ∈ chainChecks h req x (chain h req seed 0 start) start n) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let req := chainRequest (w0BgsGuard ri ow lf) tree
  let seed := loNodeC (h (reqPrfBgs ri ow lf tree (skSeedOf t.key)))
  refine chain_pairs h t.low req x seed start n (fun j _ small v => ?_) p mem
  let a := guardAt ri ow lf j tree
  let site := address (w0BgsGuard ri ow lf j) tree
  let canon := chain h req seed 0 j
  have dec (val : NodeC) : decode (req j val) = some ⟨site, [(a, .chain val)]⟩ :=
    decodeGuard ri ow lf j round owner leaf (by omega) tree val
  refine ⟨_, _, dec v, dec canon, rfl, ?_⟩
  intro entry within
  rw [List.mem_singleton] at within
  subst entry
  change loNodeC (t.low a) = chain h req seed 0 j
  dsimp only [req]
  rw [guard_chain]
  exact (guard_planted t.queries t.all t.key t.seeds t.rows words ri ow lf tree round owner leaf j (by omega)).symm

private theorem edge_chain_pairs (t : Tables) (words : Words t.queries)
    (ri ow d i : Nat) (tree : BitVec 64) (round : ri < 12) (owner : ow < 256)
    (dep : d < rowDepth ri) (index : i < 2 ^ (d + 1))
    (next : Nat → NodeC)
    (nextLabel : ∀ j < 2 ^ rowDepth ri, ri < 11 →
      next j = loNodeC (t.low (ownerAt (ri + 1) ((ow % 16) * 16 + j) 0 0 tree)))
    (endRound : ri = 11 → ∀ j, next j = zeroNodeC)
    (x : NodeC) (start n : Nat) (cap : start + n ≤ 32) (p : Query × Query)
    (mem : let h := plantedHash t words
      let req := chainRequest (w0BgsEdge ri ow d i) tree
      let seed := bgsSubtreeF h (skSeedOf t.key) tree ri ow next (rowDepth ri - 1 - d) i
      p ∈ chainChecks h req x (chain h req seed 0 start) start n) :
    CanonicalPair t.low p := by
  let h := plantedHash t words
  let req := chainRequest (w0BgsEdge ri ow d i) tree
  let seed := bgsSubtreeF h (skSeedOf t.key) tree ri ow next (rowDepth ri - 1 - d) i
  have hD : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
  have idx32 : i < 32 := index.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ 5))
  have hseed : seed = loNodeC (t.low (ownerAt ri ow (d + 1) i tree)) := by
    have hsub : rowDepth ri - (rowDepth ri - 1 - d) = d + 1 := by omega
    have hb := bgsSubtree_planted t.queries t.all t.key t.seeds t.rows words ri ow tree
      round owner next nextLabel endRound (rowDepth ri - 1 - d) i (by omega) (by rw [hsub]; exact index)
    rw [hsub] at hb
    exact hb
  refine chain_pairs h t.low req x seed start n (fun j _ small v => ?_) p mem
  let a := edgeAt ri ow d i j tree
  let site := address (w0BgsEdge ri ow d i j) tree
  let canon := chain h req seed 0 j
  have dec (val : NodeC) : decode (req j val) = some ⟨site, [(a, .chain val)]⟩ :=
    decodeEdge ri ow d i j round owner dep idx32 (by omega) tree val
  refine ⟨_, _, dec v, dec canon, rfl, ?_⟩
  intro entry within
  rw [List.mem_singleton] at within
  subst entry
  change loNodeC (t.low a) = chain h req seed 0 j
  dsimp only [req]
  rw [edge_chain]
  exact (edge_planted t.queries t.all t.key t.seeds t.rows words ri ow d i tree
    round owner dep idx32 seed hseed j (by omega)).symm

private theorem bgs_merge_pair (t : Tables) (words : Words t.queries)
    (ri ow d i : Nat) (tree : BitVec 64) (round : ri < 12) (owner : ow < 256)
    (dep : d < rowDepth ri) (index : i < 2 ^ (d + 1))
    (next : Nat → NodeC)
    (nextLabel : ∀ j < 2 ^ rowDepth ri, ri < 11 →
      next j = loNodeC (t.low (ownerAt (ri + 1) ((ow % 16) * 16 + j) 0 0 tree)))
    (endRound : ri = 11 → ∀ j, next j = zeroNodeC) (x y : NodeC) :
    let h := plantedHash t words
    let seed := bgsSubtreeF h (skSeedOf t.key) tree ri ow next (rowDepth ri - 1 - d)
    let e := fun a => chain h (chainRequest (w0BgsEdge ri ow d a) tree) (seed a) 0 (rowCap ri d)
    let req := mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
    CanonicalPair t.low (req (ordered i x y), req (ordered i (e i) (e (i ^^^ 1)))) := by
  intro h seed e req
  rw [ordered_nodes i e]
  have hD : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
  have right : 2 * (i / 2) + 1 < 2 ^ (d + 1) := by rw [pow_succ] at index ⊢; omega
  have left : 2 * (i / 2) < 2 ^ (d + 1) := by omega
  have p16 : i / 2 < 16 := by
    have : i / 2 < 2 ^ d := by rw [pow_succ] at index; omega
    exact this.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 4))
  have dec (xy : NodeC × NodeC) : decode (req xy) = some
      ⟨address (w0BgsMerge ri ow d (i / 2)) tree, SecBlindGame.mergeInputs ri ow d (i / 2) tree xy.1 xy.2⟩ :=
    decodeMerge ri ow d (i / 2) round owner dep p16 tree xy.1 xy.2
  refine ⟨_, _, dec _, dec _, rfl, ?_⟩
  have hcap := rowCap_le_12 ri d
  have hsub : rowDepth ri - (rowDepth ri - 1 - d) = d + 1 := by omega
  have label (a : Nat) (inside : a < 2 ^ (d + 1)) :
      loNodeC (t.low (edgeAt ri ow d a (rowCap ri d) tree)) = e a := by
    have ha32 : a < 32 := inside.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ 5))
    have hseed : seed a = loNodeC (t.low (ownerAt ri ow (d + 1) a tree)) := by
      have hb := bgsSubtree_planted t.queries t.all t.key t.seeds t.rows words ri ow tree
        round owner next nextLabel endRound (rowDepth ri - 1 - d) a (by omega) (by rw [hsub]; exact inside)
      rw [hsub] at hb
      exact hb
    dsimp only [e]
    rw [edge_chain]
    exact (edge_planted t.queries t.all t.key t.seeds t.rows words ri ow d a tree
      round owner dep ha32 (seed a) hseed (rowCap ri d) (by omega)).symm
  intro inp mem
  simp only [SecBlindGame.mergeInputs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact label _ left
  · exact label _ right

private theorem bgs_leaf_pair (t : Tables) (words : Words t.queries)
    (ri ow lf : Nat) (tree : BitVec 64) (round : ri < 12) (owner : ow < 256)
    (leaf : lf < 2 ^ rowDepth ri)
    (next : Nat → NodeC)
    (nextLabel : ∀ j < 2 ^ rowDepth ri, ri < 11 →
      next j = loNodeC (t.low (ownerAt (ri + 1) ((ow % 16) * 16 + j) 0 0 tree)))
    (endRound : ri = 11 → ∀ j, next j = zeroNodeC)
    (g c : NodeC)
    (valid : ri = 5 ∨ (ri = 11 ∧ c = zeroNodeC) ∨ (ri < 11 ∧ ri ≠ 5 ∧ g = zeroNodeC)) :
    let h := plantedHash t words
    let gCanon := if rowHasGuard ri then
      chain h (chainRequest (w0BgsGuard ri ow lf) tree)
        (loNodeC (h (reqPrfBgs ri ow lf tree (skSeedOf t.key)))) 0 (rowCap ri (rowDepth ri))
      else zeroNodeC
    CanonicalPair t.low (reqBgsLeaf ri ow lf tree g c, reqBgsLeaf ri ow lf tree gCanon (next lf)) := by
  intro h gCanon
  have hD : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
  have hlf16 : lf < 16 := leaf.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hD)
  have validCanon : ri = 5 ∨ (ri = 11 ∧ next lf = zeroNodeC) ∨ (ri < 11 ∧ ri ≠ 5 ∧ gCanon = zeroNodeC) := by
    rcases valid with rfl | ⟨rfl, _⟩ | ⟨hlt11, hne5, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, endRound rfl lf⟩)
    · exact Or.inr (Or.inr ⟨hlt11, hne5, by simp [gCanon, rowHasGuard, hne5, show ri ≠ 11 by omega]⟩)
  refine ⟨_, _, decodeLeaf ri ow lf round owner hlf16 tree g c valid,
    decodeLeaf ri ow lf round owner hlf16 tree gCanon (next lf) validCanon, rfl, ?_⟩
  intro inp mem
  rcases valid with rfl | ⟨rfl, _⟩ | ⟨hlt11, hne5, _⟩
  · simp only [SecBlindGame.leafInputs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · change loNodeC (t.low (guardAt 5 ow lf (rowCap 5 4) tree)) = gCanon
      have hg : gCanon = bgsGuardChainF h 5 ow lf tree 0
          (loNodeC (h (reqPrfBgs 5 ow lf tree (skSeedOf t.key)))) (rowCap 5 4) := by
        dsimp only [gCanon]; simp only [rowHasGuard]; rw [guard_chain]; rfl
      rw [hg]
      exact (guard_planted t.queries t.all t.key t.seeds t.rows words 5 ow lf tree
        (by decide) owner hlf16 (rowCap 5 4) (by decide)).symm
    · exact (nextLabel lf leaf (by decide)).symm
  · simp only [SecBlindGame.leafInputs, show (11 : Nat) ≠ 5 by decide, ↓reduceIte, List.mem_singleton] at mem
    subst inp
    change loNodeC (t.low (guardAt 11 ow lf (rowCap 11 3) tree)) = gCanon
    have hg : gCanon = bgsGuardChainF h 11 ow lf tree 0
        (loNodeC (h (reqPrfBgs 11 ow lf tree (skSeedOf t.key)))) (rowCap 11 3) := by
      dsimp only [gCanon]; simp only [rowHasGuard]; rw [guard_chain]; rfl
    rw [hg]
    exact (guard_planted t.queries t.all t.key t.seeds t.rows words 11 ow lf tree
      (by decide) owner hlf16 (rowCap 11 3) (by decide)).symm
  · have hne11 : ri ≠ 11 := by omega
    simp only [SecBlindGame.leafInputs, hne5, hne11, ↓reduceIte, List.mem_singleton] at mem
    subst inp
    exact (nextLabel lf leaf hlt11).symm

private theorem bgs_levels4_pairs (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri < 11) (owner : ow < 256) (leaf : lf < 16)
    (next : Nat → NodeC)
    (nextLabel : ∀ j < 2 ^ rowDepth ri, ri < 11 →
      next j = loNodeC (t.low (ownerAt (ri + 1) ((ow % 16) * 16 + j) 0 0 tree)))
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (leafVal : NodeC) (p : Query × Query)
    (mem : p ∈ bgsLevels4Checks (plantedHash t words) (skSeedOf t.key) tree ri ow lf next digs edges leafVal) :
    CanonicalPair t.low p := by
  have hD : rowDepth ri = 4 := by unfold rowDepth; rw [if_neg (by omega)]
  have hne11 : ri ≠ 11 := by omega
  have hend : ri = 11 → ∀ j, next j = zeroNodeC := fun h => (hne11 h).elim
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp mem
  let d := 3 - k.val
  let i := lf / 2 ^ k.val
  have hdep : d < rowDepth ri := by rw [hD]; omega
  have hshift : rowDepth ri - 1 - d = k.val := by rw [hD]; omega
  have hix : i < 2 ^ (d + 1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k.val)).mpr
    rw [← pow_add, show d + 1 + k.val = 4 by omega]
    exact leaf
  have hsx : i ^^^ 1 < 2 ^ (d + 1) := by
    rw [show d + 1 = 4 - k.val by omega]
    exact sibling_lt_pow leaf k.isLt
  have hcap := rowCap_le_12 ri d
  have hdig : digs ⟨d, by omega⟩ ≤ rowCap ri d := hle ⟨d, by omega⟩
  rcases List.mem_cons.mp hk with rfl | chains
  · have hm := bgs_merge_pair t words ri ow d i tree (by omega) owner hdep hix next nextLabel hend
      (chain (plantedHash t words) (chainRequest (w0BgsEdge ri ow d i) tree)
        (bgsClimb4From (plantedHash t words) tree ri ow lf digs edges leafVal k.val) 0 (rowCap ri d))
      (chain (plantedHash t words) (chainRequest (w0BgsEdge ri ow d (i ^^^ 1)) tree)
        (edges ⟨d, by omega⟩) (rowCap ri d - digs ⟨d, by omega⟩) (digs ⟨d, by omega⟩))
    simpa only [hshift] using hm
  · rcases List.mem_append.mp chains with path | sibling
    · exact edge_chain_pairs t words ri ow d i tree (by omega) owner hdep hix next nextLabel hend
        _ 0 (rowCap ri d) (by omega) p (by simpa only [hshift, chain] using path)
    · exact edge_chain_pairs t words ri ow d (i ^^^ 1) tree (by omega) owner hdep hsx next nextLabel hend
        _ (rowCap ri d - digs ⟨d, by omega⟩) (digs ⟨d, by omega⟩) (by omega) p (by simpa only [hshift] using sibling)

private theorem bgs_round_pairsGL4 (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri < 11) (hri5 : ri ≠ 5) (owner : ow < 256) (leaf : lf < 16)
    (next : Nat → NodeC)
    (nextLabel : ∀ j < 2 ^ rowDepth ri, ri < 11 →
      next j = loNodeC (t.low (ownerAt (ri + 1) ((ow % 16) * 16 + j) 0 0 tree)))
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (child : NodeC) (p : Query × Query)
    (mem : p ∈ bgsRoundChecksGL4 (plantedHash t words) (skSeedOf t.key) tree ri ow lf next digs edges child) :
    CanonicalPair t.low p := by
  have hD : rowDepth ri = 4 := by unfold rowDepth; rw [if_neg (by omega)]
  have hend : ri = 11 → ∀ j, next j = zeroNodeC := fun h => (by omega)
  rcases List.mem_cons.mp mem with rfl | lvls
  · have hl := bgs_leaf_pair t words ri ow lf tree (by omega) owner (by rw [hD]; exact leaf)
      next nextLabel hend zeroNodeC child (Or.inr (Or.inr ⟨hri11, hri5, rfl⟩))
    have hgF : rowHasGuard ri = false := by simp [rowHasGuard, hri5, show ri ≠ 11 by omega]
    simpa only [hgF, Bool.false_eq_true, ↓reduceIte] using hl
  · exact bgs_levels4_pairs t words tree ri ow lf hri11 owner leaf next nextLabel digs hle edges _ p lvls

private theorem bgs_round_pairsG4 (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (ow lf : Nat) (owner : ow < 256) (leaf : lf < 16)
    (next : Nat → NodeC)
    (nextLabel : ∀ j < 2 ^ rowDepth 5, (5 : Nat) < 11 →
      next j = loNodeC (t.low (ownerAt 6 ((ow % 16) * 16 + j) 0 0 tree)))
    (digs : Fin 5 → Nat) (hle : ∀ j : Fin 5, digs j ≤ capListG j.val)
    (sg : BgsRoundG4Sig) (child : NodeC) (p : Query × Query)
    (mem : p ∈ bgsRoundChecksG4 (plantedHash t words) (skSeedOf t.key) tree ow lf next digs sg child) :
    CanonicalPair t.low p := by
  have hgd : digs ⟨4, by decide⟩ ≤ capListG 4 := hle ⟨4, by decide⟩
  have hcap : capListG 4 = 10 := rfl
  rcases List.mem_cons.mp mem with rfl | rest
  · have hl := bgs_leaf_pair t words 5 ow lf tree (by decide) owner leaf next nextLabel
      (fun h => by cases h)
      (chain (plantedHash t words) (chainRequest (w0BgsGuard 5 ow lf) tree) sg.guard
        (capListG 4 - digs ⟨4, by decide⟩) (digs ⟨4, by decide⟩)) child (Or.inl rfl)
    simpa only [show rowHasGuard 5 = true from rfl, ↓reduceIte,
      show rowCap 5 (rowDepth 5) = capListG 4 from rfl] using hl
  · rcases List.mem_append.mp rest with guard | lvls
    · exact guard_chain_pairs t words 5 ow lf tree (by decide) owner leaf _
        (capListG 4 - digs ⟨4, by decide⟩) (digs ⟨4, by decide⟩) (by omega) p guard
    · exact bgs_levels4_pairs t words tree 5 ow lf (by decide) owner leaf next nextLabel
        (fun d => digs ⟨d.val, by omega⟩) (fun j => hle ⟨j.val, by omega⟩) sg.edges _ p lvls

private theorem bgs_round_pairsG3 (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (ow lf : Nat) (owner : ow < 256) (leaf : lf < 8)
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val)
    (sg : BgsRoundG3Sig) (p : Query × Query)
    (mem : p ∈ bgsRoundChecksG3 (plantedHash t words) (skSeedOf t.key) tree ow lf digs sg) :
    CanonicalPair t.low p := by
  have hgd : digs ⟨3, by decide⟩ ≤ capListL 3 := hle ⟨3, by decide⟩
  have hcapG : capListL 3 = 12 := rfl
  have hnext : ∀ j < 2 ^ rowDepth 11, (11 : Nat) < 11 →
      zeroNodeC = loNodeC (t.low (ownerAt 12 ((ow % 16) * 16 + j) 0 0 tree)) := fun _ _ h => (Nat.lt_irrefl 11 h).elim
  rcases List.mem_cons.mp mem with rfl | rest
  · have hl := bgs_leaf_pair t words 11 ow lf tree (by decide) owner leaf (fun _ => zeroNodeC)
      hnext (fun _ _ => rfl)
      (chain (plantedHash t words) (chainRequest (w0BgsGuard 11 ow lf) tree) sg.guard
        (capListL 3 - digs ⟨3, by decide⟩) (digs ⟨3, by decide⟩)) zeroNodeC (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simpa only [show rowHasGuard 11 = true from rfl, ↓reduceIte,
      show rowCap 11 (rowDepth 11) = capListL 3 from rfl] using hl
  · rcases List.mem_append.mp rest with guard | lvls
    · exact guard_chain_pairs t words 11 ow lf tree (by decide) owner (leaf.trans (by decide)) _
        (capListL 3 - digs ⟨3, by decide⟩) (digs ⟨3, by decide⟩) (by omega) p guard
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp lvls
      let d := 2 - k.val
      let i := lf / 2 ^ k.val
      have hdep : d < rowDepth 11 := by change d < 3; omega
      have hshift : rowDepth 11 - 1 - d = k.val := by change 3 - 1 - (2 - k.val) = k.val; omega
      have hix : i < 2 ^ (d + 1) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k.val)).mpr
        rw [← pow_add, show d + 1 + k.val = 3 by omega]
        exact leaf
      have hsx : i ^^^ 1 < 2 ^ (d + 1) := by
        rw [show d + 1 = 3 - k.val by omega]
        exact sibling_lt_pow leaf k.isLt
      have hrc : rowCap 11 d = capListL d := rfl
      have hcap := rowCap_le_12 11 d
      have hdig : digs ⟨d, by omega⟩ ≤ capListL d := hle ⟨d, by omega⟩
      rcases List.mem_cons.mp hk with rfl | chains
      · have hm := bgs_merge_pair t words 11 ow d i tree (by decide) owner hdep hix
          (fun _ => zeroNodeC) hnext (fun _ _ => rfl)
          (chain (plantedHash t words) (chainRequest (w0BgsEdge 11 ow d i) tree)
            (bgsClimb3From (plantedHash t words) tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges
              (loNodeC (plantedHash t words (reqBgsLeaf 11 ow lf tree
                (chain (plantedHash t words) (chainRequest (w0BgsGuard 11 ow lf) tree) sg.guard
                  (capListL 3 - digs ⟨3, by decide⟩) (digs ⟨3, by decide⟩)) zeroNodeC))) k.val)
            0 (capListL d))
          (chain (plantedHash t words) (chainRequest (w0BgsEdge 11 ow d (i ^^^ 1)) tree)
            (sg.edges ⟨d, by omega⟩) (capListL d - digs ⟨d, by omega⟩) (digs ⟨d, by omega⟩))
        simpa only [hshift, hrc] using hm
      · rcases List.mem_append.mp chains with path | sibling
        · exact edge_chain_pairs t words 11 ow d i tree (by decide) owner hdep hix
            (fun _ => zeroNodeC) hnext (fun _ _ => rfl)
            _ 0 (capListL d) (by omega) p (by simpa only [hshift, chain] using path)
        · exact edge_chain_pairs t words 11 ow d (i ^^^ 1) tree (by decide) owner hdep hsx
            (fun _ => zeroNodeC) hnext (fun _ _ => rfl)
            _ (capListL d - digs ⟨d, by omega⟩) (digs ⟨d, by omega⟩) (by omega) p (by simpa only [hshift] using sibling)

private theorem bgs_top4_pair (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (u : Nat) (hu : u < 32) (x y : NodeC) :
    let canon := bgsTopLeafC (plantedHash t words) (skSeedOf t.key) tree
    let req := mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree
    CanonicalPair t.low (req (ordered u x y), req (ordered u (canon u) (canon (u ^^^ 1)))) := by
  intro canon req
  rw [ordered_nodes u canon]
  have dec (xy : NodeC × NodeC) := decodeTop4 (u / 2) (by omega) tree xy.1 xy.2
  refine ⟨_, _, dec _, dec _, rfl, ?_⟩
  intro entry hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (bgsTopLeafC_planted t.queries t.all t.key t.seeds t.rows words tree (2 * (u / 2)) (by omega)).symm
  · exact (bgsTopLeafC_planted t.queries t.all t.key t.seeds t.rows words tree (2 * (u / 2) + 1) (by omega)).symm

private theorem bgs_top_pair (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (k i : Nat) (hk : k ≤ 3) (idx : i < 2 ^ (4 - k)) (x y : NodeM) :
    let canon := bgsTopNodeM (plantedHash t words) (skSeedOf t.key) tree k
    let req := mergeRequestM (w0BgsTopMerge (3 - k) (i / 2)) tree
    CanonicalPair t.low (req (ordered i x y), req (ordered i (canon i) (canon (i ^^^ 1)))) := by
  intro canon req
  rw [ordered_nodes i canon]
  have h5k : 4 - k = (3 - k) + 1 := by omega
  have parent : i / 2 < 2 ^ (3 - k) := by rw [h5k, pow_succ] at idx; omega
  have left : 2 * (i / 2) < 2 ^ (4 - k) := by omega
  have right : 2 * (i / 2) + 1 < 2 ^ (4 - k) := by rw [h5k, pow_succ] at idx ⊢; omega
  have dec (xy : NodeM × NodeM) := decodeTop (3 - k) (i / 2) (by omega) parent tree xy.1 xy.2
  refine ⟨_, _, dec _, dec _, rfl, ?_⟩
  intro entry hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [show 3 - k + 1 = 4 - k by omega] at hr
  rcases hr with rfl | rfl
  · exact (bgsTopNodeM_planted t.queries t.all t.key t.seeds t.rows words tree k (2 * (i / 2)) hk left).symm
  · exact (bgsTopNodeM_planted t.queries t.all t.key t.seeds t.rows words tree k (2 * (i / 2) + 1) hk right).symm

private theorem bgs_top_pairs (t : Tables) (words : Words t.queries) (tree : BitVec 64)
    (u : Fin 32) (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (p : Query × Query)
    (mem : p ∈ topChecks (plantedHash t words) (skSeedOf t.key) tree u.val uPath0 uPath leaf0) :
    CanonicalPair t.low p := by
  rcases List.mem_cons.mp mem with rfl | hrest
  · exact bgs_top4_pair t words tree u.val u.isLt leaf0 uPath0
  · rcases List.mem_cons.mp hrest with rfl | hmid
    · have hp := bgs_top_pair t words tree 3 (u.val / 16) le_rfl (by have := u.isLt; omega)
        (bgsTopClimbM (plantedHash t words) tree u.val uPath0 uPath leaf0 3) (uPath ⟨3, by decide⟩)
      have h0 : u.val / 16 / 2 = 0 := by have := u.isLt; omega
      simpa only [h0, Nat.sub_self] using hp
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmid
      have hidx : u.val / 2 ^ (k.val + 1) < 2 ^ (4 - k.val) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k.val + 1))).mpr
        rw [← pow_add, show 4 - k.val + (k.val + 1) = 5 by omega]
        exact u.isLt
      exact bgs_top_pair t words tree k.val (u.val / 2 ^ (k.val + 1)) (by omega) hidx _ _

private theorem bgs_pairs (t : Tables) (words : Words t.queries)
    (d : HMsgDecoded) (s : Sig) (p : Query × Query)
    (mem : p ∈ bgsChecks (plantedHash t words) (skSeedOf t.key) d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL) :
    CanonicalPair t.low p := by
  have nextPlanted (ri ow : Nat) (hri : ri < 11) (j : Nat) (hj : j < 2 ^ rowDepth ri) :
      bgsRoundRootC (plantedHash t words) (skSeedOf t.key) (bgsTree d) (10 - ri) ((ow % 16) * 16 + j) =
        loNodeC (t.low (ownerAt (ri + 1) ((ow % 16) * 16 + j) 0 0 (bgsTree d))) := by
    have hD : rowDepth ri = 4 := by unfold rowDepth; rw [if_neg (by omega)]
    have hj16 : j < 16 := by rw [hD] at hj; exact hj
    have hch : (ow % 16) * 16 + j < 256 := by have := Nat.mod_lt ow (by decide : 0 < 16); omega
    have hb := bgsRoundRootC_planted t.queries t.all t.key t.seeds t.rows words (bgsTree d)
      (10 - ri) ((ow % 16) * 16 + j) (by omega) hch
    rw [show 11 - (10 - ri) = ri + 1 by omega] at hb
    exact hb
  unfold bgsChecks at mem
  rcases List.mem_append.mp mem with pre5 | hL
  · rcases List.mem_append.mp pre5 with pre4 | hLo
    · rcases List.mem_append.mp pre4 with pre3 | h5
      · rcases List.mem_append.mp pre3 with pre2 | hHi
        · rcases List.mem_append.mp pre2 with hTop | h0
          · exact bgs_top_pairs t words (bgsTree d) d.uInit s.uPath0 s.uPath _ p hTop
          · exact bgs_round_pairsGL4 t words (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
              (by decide) (by decide) (d.uInit.isLt.trans (by decide)) (d.edges11 ⟨0, by decide⟩).isLt
              _ (fun j hj _ => nextPlanted 0 d.uInit.val (by decide) j hj)
              (r0Digit d.rk0) (fun j => by
                have := r0Digit_le d.rk0 j; fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
              s.bgs0 _ p h0
        · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hHi
          have hri : r.val + 1 < 11 := by omega
          have hne5 : r.val + 1 ≠ 5 := by omega
          exact bgs_round_pairsGL4 t words (bgsTree d) (r.val + 1)
            (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr (d.edges11 ⟨r.val + 1, by omega⟩).val
            hri hne5 (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr_lt
            (d.edges11 ⟨r.val + 1, by omega⟩).isLt _
            (fun j hj _ => by
              simpa only [show 10 - (r.val + 1) = 9 - r.val by omega] using
                nextPlanted (r.val + 1) _ hri j hj)
            (rglDigit (d.rkGL ⟨r.val, by omega⟩))
            (fun j => by
              have := rglDigit_le (d.rkGL ⟨r.val, by omega⟩) j
              unfold rowCap
              simp only [show r.val + 1 ≠ 0 by omega, hne5, show r.val + 1 ≠ 11 by omega, ↓reduceIte]
              fin_cases j <;> simpa [capListGL, rglCaps] using this)
            (s.bgsHi r) _ p hr
      · exact bgs_round_pairsG4 t words (bgsTree d) (bgsOwner d ⟨5, by decide⟩).addr
          (d.edges11 ⟨5, by decide⟩).val (bgsOwner d ⟨5, by decide⟩).addr_lt
          (d.edges11 ⟨5, by decide⟩).isLt _
          (fun j hj _ => nextPlanted 5 _ (by decide) j hj)
          (rgDigit d.rkG5) (fun j => by
            have := rgDigit_le d.rkG5 j; fin_cases j <;> simpa [capListG, rgCaps] using this)
          s.bgs5 _ p h5
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hLo
      have hri : r.val + 6 < 11 := by omega
      have hne5 : r.val + 6 ≠ 5 := by omega
      exact bgs_round_pairsGL4 t words (bgsTree d) (r.val + 6)
        (bgsOwner d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr (d.edges11 ⟨r.val + 6, by omega⟩).val
        hri hne5 (bgsOwner d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr_lt
        (d.edges11 ⟨r.val + 6, by omega⟩).isLt _
        (fun j hj _ => by
          simpa only [show 10 - (r.val + 6) = 4 - r.val by omega] using
            nextPlanted (r.val + 6) _ hri j hj)
        (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩))
        (fun j => by
          have := rglDigit_le (d.rkGL ⟨4 + r.val, by omega⟩) j
          unfold rowCap
          simp only [show r.val + 6 ≠ 0 by omega, hne5, show r.val + 6 ≠ 11 by omega, ↓reduceIte]
          fin_cases j <;> simpa [capListGL, rglCaps] using this)
        (s.bgsLo r) _ p hr
  · exact bgs_round_pairsG3 t words (bgsTree d) (bgsOwner d ⟨11, by decide⟩).addr
      d.edge11.val (bgsOwner d ⟨11, by decide⟩).addr_lt d.edge11.isLt
      (rlDigit d.rkL) (fun j => by
        have := rlDigit_le d.rkL j; fin_cases j <;> simpa [capListL, rlCaps] using this)
      s.bgsL p hL

/-! ### Part 3: Honest BGS Diagonal (`p.1 = p.2`) -/

private theorem chain_diagonal (h : Hash) (req : Nat → NodeC → Query) (x : NodeC)
    (st n : Nat) (p : Query × Query) (mem : p ∈ chainChecks h req x x st n) : p.1 = p.2 := by
  induction n generalizing st x with
  | zero => cases mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · exact ih _ _ tail

private theorem levels4_climb_honest (h : Hash) (sk : Node) (tree : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri ≠ 11) (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val) (k : Nat) (hk : k ≤ 4) :
    bgsClimb4From h tree ri ow lf digs (bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot)
      (bgsSubtreeF h sk tree ri ow nextRoot 0 lf) k =
      bgsSubtreeF h sk tree ri ow nextRoot k (lf / 2 ^ k) := by
  have hD : rowDepth ri = 4 := by unfold rowDepth; rw [if_neg hri11]
  induction k with
  | zero => simp [bgsClimb4From]
  | succ k ih =>
    have hk4 : k < 4 := by omega
    rw [bgsClimb4From, dif_pos hk4, ih (by omega)]
    let d := 3 - k
    let i := lf / 2 ^ k
    let sib := i ^^^ 1
    let cap := rowCap ri d
    let dig := digs ⟨d, by omega⟩
    let raw := bgsSubtreeF h sk tree ri ow nextRoot k
    have hshift : 3 - d = k := by dsimp [d]; omega
    have hadd := bgsEdgeChainF_add h ri ow d sib tree 0 (raw sib) (cap - dig) dig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at hadd
    have hsib : bgsEdgeChainF h ri ow d sib tree (cap - dig)
        (bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot ⟨d, by omega⟩) dig =
        bgsEdgeChainF h ri ow d sib tree 0 (raw sib) cap := by
      simpa only [bgsSignRoundGL4F, hshift] using hadd
    change loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (bgsEdgeChainF h ri ow d i tree 0 (raw i) cap)
          (bgsEdgeChainF h ri ow d sib tree (cap - dig)
            (bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot ⟨d, by omega⟩) dig)))) = _
    rw [hsib, ordered_nodes i (fun x => bgsEdgeChainF h ri ow d x tree 0 (raw x) cap)]
    have hdiv : lf / 2 ^ (k + 1) = i / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hdEq : rowDepth ri - (k + 1) = d := by rw [hD]; dsimp [d]; omega
    conv_rhs => unfold bgsSubtreeF
    rw [hdEq]
    rfl

private theorem levels4_diagonal (h : Hash) (sk : Node) (tree : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri ≠ 11) (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val) (p : Query × Query)
    (mem : p ∈ bgsLevels4Checks h sk tree ri ow lf nextRoot digs
      (bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot)
      (bgsSubtreeF h sk tree ri ow nextRoot 0 lf)) : p.1 = p.2 := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp mem
  let d := 3 - k.val
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let cap := rowCap ri d
  let dig := digs ⟨d, by omega⟩
  let raw := bgsSubtreeF h sk tree ri ow nextRoot k.val
  let rp := chainRequest (w0BgsEdge ri ow d i) tree
  let rs := chainRequest (w0BgsEdge ri ow d sib) tree
  let edges := bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot
  have hcur : bgsClimb4From h tree ri ow lf digs edges (bgsSubtreeF h sk tree ri ow nextRoot 0 lf) k.val =
      raw i := levels4_climb_honest h sk tree ri ow lf hri11 nextRoot digs hle k.val k.isLt.le
  have hshift : 3 - d = k.val := by dsimp [d]; omega
  have hedge : edges ⟨d, by omega⟩ = chain h rs (raw sib) 0 (cap - dig) := by
    dsimp only [edges, rs]
    rw [edge_chain]
    simp only [bgsSignRoundGL4F, hshift, raw, sib, cap, dig, i]
  have hfull : chain h rs (edges ⟨d, by omega⟩) (cap - dig) dig = chain h rs (raw sib) 0 cap := by
    have ha := (chain_add h rs (raw sib) 0 (cap - dig) dig).symm
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at ha
    rw [hedge]
    exact ha
  rcases List.mem_cons.mp hk with rfl | chains
  · change mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp _ 0 cap) (chain h rs (edges ⟨d, by omega⟩) (cap - dig) dig)) =
      mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap))
    rw [hcur, hfull]
  · rcases List.mem_append.mp chains with leftMem | rightMem
    · change p ∈ chainChecks h rp _ (raw i) 0 cap at leftMem
      rw [hcur] at leftMem
      exact chain_diagonal h rp _ _ _ p leftMem
    · change p ∈ chainChecks h rs (edges ⟨d, by omega⟩) (chain h rs (raw sib) 0 (cap - dig)) (cap - dig) dig at rightMem
      rw [← hedge] at rightMem
      exact chain_diagonal h rs _ _ _ p rightMem

private theorem round_diagonalGL4 (h : Hash) (sk : Node) (tree : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri ≠ 11) (hri5 : ri ≠ 5) (nextRoot : Nat → NodeC)
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecksGL4 h sk tree ri ow lf nextRoot digs
      (bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot) (nextRoot lf)) : p.1 = p.2 := by
  rcases List.mem_cons.mp mem with rfl | lvls
  · rfl
  · have hleaf : loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC (nextRoot lf))) =
        bgsSubtreeF h sk tree ri ow nextRoot 0 lf := by
      unfold bgsSubtreeF
      have hg : rowHasGuard ri = false := by simp [rowHasGuard, hri5, hri11]
      rw [hg]; rfl
    rw [hleaf] at lvls
    exact levels4_diagonal h sk tree ri ow lf hri11 nextRoot digs hle p lvls

private theorem round_diagonalG4 (h : Hash) (sk : Node) (tree : BitVec 64)
    (ow lf : Nat) (nextRoot : Nat → NodeC)
    (digs : Fin 5 → Nat) (hle : ∀ j : Fin 5, digs j ≤ capListG j.val)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecksG4 h sk tree ow lf nextRoot digs
      (bgsSignRoundG4F h sk tree ow lf digs nextRoot) (nextRoot lf)) : p.1 = p.2 := by
  let sg := bgsSignRoundG4F h sk tree ow lf digs nextRoot
  let gDig := digs ⟨4, by decide⟩
  let gCap := capListG 4
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  have hguard : sg.guard = chain h rg gSk 0 (gCap - gDig) := by
    dsimp only [sg, rg]; rw [guard_chain]; rfl
  have hgTop : chain h rg sg.guard (gCap - gDig) gDig = chain h rg gSk 0 gCap := by
    have ha := (chain_add h rg gSk 0 (gCap - gDig) gDig).symm
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨4, by decide⟩)] at ha
    rw [hguard]
    exact ha
  have hleaf : loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) (nextRoot lf))) =
      bgsSubtreeF h sk tree 5 ow nextRoot 0 lf := by
    rw [hgTop]; dsimp only [rg]; rw [guard_chain]; rfl
  rcases List.mem_cons.mp mem with rfl | rest
  · exact congrArg (fun x => reqBgsLeaf 5 ow lf tree x (nextRoot lf)) hgTop
  · rcases List.mem_append.mp rest with gp | lvls
    · change p ∈ chainChecks h rg sg.guard (chain h rg gSk 0 (gCap - gDig)) (gCap - gDig) gDig at gp
      rw [← hguard] at gp
      exact chain_diagonal h rg _ _ _ p gp
    · rw [hleaf] at lvls
      have hedges : sg.edges = bgsSignRoundGL4F h sk tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) nextRoot := rfl
      rw [hedges] at lvls
      exact levels4_diagonal h sk tree 5 ow lf (by decide) nextRoot (fun d => digs ⟨d.val, by omega⟩)
        (fun j => hle ⟨j.val, by omega⟩) p lvls

private theorem levels3_climb_honest (h : Hash) (sk : Node) (tree : BitVec 64)
    (ow lf : Nat) (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val)
    (k : Nat) (hk : k ≤ 3) :
    bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩)
      (bgsSignRoundG3F h sk tree ow lf digs).edges
      (bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 0 lf) k =
      bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k (lf / 2 ^ k) := by
  induction k with
  | zero => simp [bgsClimb3From]
  | succ k ih =>
    have hk3 : k < 3 := by omega
    rw [bgsClimb3From, dif_pos hk3, ih (by omega)]
    let d := 2 - k
    let i := lf / 2 ^ k
    let sib := i ^^^ 1
    let cap := capListL d
    let dig := digs ⟨d, by omega⟩
    let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k
    have hshift : 2 - d = k := by dsimp [d]; omega
    have hadd := bgsEdgeChainF_add h 11 ow d sib tree 0 (raw sib) (cap - dig) dig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at hadd
    have hsib : bgsEdgeChainF h 11 ow d sib tree (cap - dig)
        ((bgsSignRoundG3F h sk tree ow lf digs).edges ⟨d, by omega⟩) dig =
        bgsEdgeChainF h 11 ow d sib tree 0 (raw sib) cap := by
      simpa only [bgsSignRoundG3F, hshift] using hadd
    change loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (bgsEdgeChainF h 11 ow d i tree 0 (raw i) cap)
          (bgsEdgeChainF h 11 ow d sib tree (cap - dig)
            ((bgsSignRoundG3F h sk tree ow lf digs).edges ⟨d, by omega⟩) dig)))) = _
    rw [hsib, ordered_nodes i (fun x => bgsEdgeChainF h 11 ow d x tree 0 (raw x) cap)]
    have hdiv : lf / 2 ^ (k + 1) = i / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hdEq : rowDepth 11 - (k + 1) = d := by change 3 - (k + 1) = 2 - k; omega
    conv_rhs => unfold bgsSubtreeF
    rw [hdEq]
    rfl

private theorem round_diagonalG3 (h : Hash) (sk : Node) (tree : BitVec 64)
    (ow lf : Nat) (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val)
    (p : Query × Query)
    (mem : p ∈ bgsRoundChecksG3 h sk tree ow lf digs (bgsSignRoundG3F h sk tree ow lf digs)) :
    p.1 = p.2 := by
  let sg := bgsSignRoundG3F h sk tree ow lf digs
  let gDig := digs ⟨3, by decide⟩
  let gCap := capListL 3
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  have hguard : sg.guard = chain h rg gSk 0 (gCap - gDig) := by
    dsimp only [sg, rg]; rw [guard_chain]; rfl
  have hgTop : chain h rg sg.guard (gCap - gDig) gDig = chain h rg gSk 0 gCap := by
    have ha := (chain_add h rg gSk 0 (gCap - gDig) gDig).symm
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3, by decide⟩)] at ha
    rw [hguard]
    exact ha
  have hleaf : loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) zeroNodeC)) =
      bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 0 lf := by
    rw [hgTop]; dsimp only [rg]; rw [guard_chain]; rfl
  rcases List.mem_cons.mp mem with rfl | rest
  · exact congrArg (fun x => reqBgsLeaf 11 ow lf tree x zeroNodeC) hgTop
  · rcases List.mem_append.mp rest with gp | lvls
    · change p ∈ chainChecks h rg sg.guard (chain h rg gSk 0 (gCap - gDig)) (gCap - gDig) gDig at gp
      rw [← hguard] at gp
      exact chain_diagonal h rg _ _ _ p gp
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp lvls
      let d := 2 - k.val
      let i := lf / 2 ^ k.val
      let sib := i ^^^ 1
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val
      let rp := chainRequest (w0BgsEdge 11 ow d i) tree
      let rs := chainRequest (w0BgsEdge 11 ow d sib) tree
      have hcur : bgsClimb3From h tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges
          (loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) zeroNodeC))) k.val =
          raw i := by
        rw [hleaf]
        exact levels3_climb_honest h sk tree ow lf digs hle k.val k.isLt.le
      have hshift : 2 - d = k.val := by dsimp [d]; omega
      have hedge : sg.edges ⟨d, by omega⟩ = chain h rs (raw sib) 0 (cap - dig) := by
        dsimp only [sg, rs]; rw [edge_chain]
        simp only [bgsSignRoundG3F, hshift, raw, sib, cap, dig, i]
      have hfull : chain h rs (sg.edges ⟨d, by omega⟩) (cap - dig) dig = chain h rs (raw sib) 0 cap := by
        have ha := (chain_add h rs (raw sib) 0 (cap - dig) dig).symm
        rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at ha
        rw [hedge]
        exact ha
      rcases List.mem_cons.mp hk with rfl | chains
      · change mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
            (ordered i (chain h rp _ 0 cap) (chain h rs (sg.edges ⟨d, by omega⟩) (cap - dig) dig)) =
          mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
            (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap))
        rw [hcur, hfull]
      · rcases List.mem_append.mp chains with leftMem | rightMem
        · change p ∈ chainChecks h rp _ (raw i) 0 cap at leftMem
          rw [hcur] at leftMem
          exact chain_diagonal h rp _ _ _ p leftMem
        · change p ∈ chainChecks h rs (sg.edges ⟨d, by omega⟩) (chain h rs (raw sib) 0 (cap - dig)) (cap - dig) dig at rightMem
          rw [← hedge] at rightMem
          exact chain_diagonal h rs _ _ _ p rightMem

private theorem climbGL4_honest (h : Hash) (sk : Node) (tree : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri ≠ 11) (hri5 : ri ≠ 5) (hlf : lf < 16)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val) :
    bgsClimbGL4C h tree ri ow lf digs (bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot) (nextRoot lf) =
      bgsSubtreeF h sk tree ri ow nextRoot 4 0 := by
  rw [bgsClimbGL4C_eq_from]
  have hleaf : loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC (nextRoot lf))) =
      bgsSubtreeF h sk tree ri ow nextRoot 0 lf := by
    unfold bgsSubtreeF
    have hg : rowHasGuard ri = false := by simp [rowHasGuard, hri5, hri11]
    rw [hg]; rfl
  rw [hleaf, levels4_climb_honest h sk tree ri ow lf hri11 nextRoot digs hle 4 le_rfl]
  rw [show lf / 2 ^ 4 = 0 by omega]

private theorem climbG4_honest (h : Hash) (sk : Node) (tree : BitVec 64)
    (ow lf : Nat) (hlf : lf < 16) (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat)
    (hle : ∀ j : Fin 5, digs j ≤ capListG j.val) :
    bgsClimbG4C h tree ow lf digs (bgsSignRoundG4F h sk tree ow lf digs nextRoot) (nextRoot lf) =
      bgsSubtreeF h sk tree 5 ow nextRoot 4 0 := by
  rw [bgsClimbG4C_eq_from]
  have hadd := bgsGuardChainF_add h 5 ow lf tree 0
    (loNodeC (h (reqPrfBgs 5 ow lf tree sk))) (capListG 4 - digs ⟨4, by decide⟩) (digs ⟨4, by decide⟩)
  rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨4, by decide⟩)] at hadd
  have hleaf : loNodeC (h (reqBgsLeaf 5 ow lf tree
      (bgsGuardChainF h 5 ow lf tree (capListG 4 - digs ⟨4, by decide⟩)
        (bgsSignRoundG4F h sk tree ow lf digs nextRoot).guard (digs ⟨4, by decide⟩))
      (nextRoot lf))) = bgsSubtreeF h sk tree 5 ow nextRoot 0 lf := by
    change loNodeC (h (reqBgsLeaf 5 ow lf tree
      (bgsGuardChainF h 5 ow lf tree (capListG 4 - digs ⟨4, by decide⟩)
        (bgsGuardChainF h 5 ow lf tree 0 (loNodeC (h (reqPrfBgs 5 ow lf tree sk)))
          (capListG 4 - digs ⟨4, by decide⟩)) (digs ⟨4, by decide⟩))
      (nextRoot lf))) = _
    rw [hadd]; rfl
  rw [hleaf]
  have hedges : (bgsSignRoundG4F h sk tree ow lf digs nextRoot).edges =
      bgsSignRoundGL4F h sk tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) nextRoot := rfl
  rw [hedges, levels4_climb_honest h sk tree 5 ow lf (by decide) nextRoot _
    (fun j => hle ⟨j.val, by omega⟩) 4 le_rfl, show lf / 2 ^ 4 = 0 by omega]

private theorem climbG3_honest (h : Hash) (sk : Node) (tree : BitVec 64)
    (ow lf : Nat) (hlf : lf < 8) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ capListL j.val) :
    bgsClimbG3C h tree ow lf digs (bgsSignRoundG3F h sk tree ow lf digs) =
      bgsRoundRootC h sk tree 0 ow := by
  rw [bgsClimbG3C_eq_from]
  have hadd := bgsGuardChainF_add h 11 ow lf tree 0
    (loNodeC (h (reqPrfBgs 11 ow lf tree sk))) (capListL 3 - digs ⟨3, by decide⟩) (digs ⟨3, by decide⟩)
  rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3, by decide⟩)] at hadd
  have hleaf : loNodeC (h (reqBgsLeaf 11 ow lf tree
      (bgsGuardChainF h 11 ow lf tree (capListL 3 - digs ⟨3, by decide⟩)
        (bgsSignRoundG3F h sk tree ow lf digs).guard (digs ⟨3, by decide⟩))
      zeroNodeC)) = bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 0 lf := by
    change loNodeC (h (reqBgsLeaf 11 ow lf tree
      (bgsGuardChainF h 11 ow lf tree (capListL 3 - digs ⟨3, by decide⟩)
        (bgsGuardChainF h 11 ow lf tree 0 (loNodeC (h (reqPrfBgs 11 ow lf tree sk)))
          (capListL 3 - digs ⟨3, by decide⟩)) (digs ⟨3, by decide⟩))
      zeroNodeC)) = _
    rw [hadd]; rfl
  rw [hleaf, levels3_climb_honest h sk tree ow lf digs hle 3 le_rfl, show lf / 2 ^ 3 = 0 by omega]
  rfl

private theorem honest_bgs_state (h : Hash) (sk : Node) (d : HMsgDecoded) :
    ∀ k (hk : k ≤ 11),
      bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
        (honestBgsLo h sk d) (honestBgsL h sk d) k =
        bgsRoundRootC h sk (bgsTree d) k (bgsOwner d ⟨11 - k, by unfold BGS_ROUNDS; omega⟩).addr := by
  have hsh (r : Fin 11) :
      (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr =
        ((bgsOwner d ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + (d.edges11 r).val := by
    rw [bgsOwner_succ d r, Owner.shift_addr]
  intro k hk
  induction k with
  | zero =>
    exact climbG3_honest h sk (bgsTree d) (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val
      d.edge11.isLt (rlDigit d.rkL)
      (fun j => by have := rlDigit_le d.rkL j; fin_cases j <;> simpa [capListL, rlCaps] using this)
  | succ k ih =>
    have hprev := ih (by omega)
    rw [bgsVerifyState, hprev]
    have hstepNext (ri : Nat) (hri : ri < 11) (hkEq : 11 - k = ri + 1) :
        bgsRoundRootC h sk (bgsTree d) k (bgsOwner d ⟨11 - k, by unfold BGS_ROUNDS; omega⟩).addr =
          bgsRoundRootC h sk (bgsTree d) k
            (((bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + (d.edges11 ⟨ri, hri⟩).val) := by
      have hidx : (⟨11 - k, by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) = ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩ :=
        Fin.ext hkEq
      rw [hidx, hsh ⟨ri, hri⟩]
    by_cases hk5 : k < 5
    · rw [dif_pos hk5]
      rw [hstepNext (10 - k) (by omega) (by omega)]
      have hgl : bgsClimbGL4C h (bgsTree d) (10 - k)
          (bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr (d.edges11 ⟨10 - k, by omega⟩).val
          (rglDigit (d.rkGL ⟨8 - k, by omega⟩)) (honestBgsLo h sk d ⟨4 - k, by omega⟩)
          (bgsRoundRootC h sk (bgsTree d) k
            (((bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
              (d.edges11 ⟨10 - k, by omega⟩).val)) =
          bgsSubtreeF h sk (bgsTree d) (10 - k)
            (bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr
            (fun x => bgsRoundRootC h sk (bgsTree d) k
              (((bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x)) 4 0 := by
        have h1 : (4 - k) + 6 = 10 - k := by omega
        have h2 : 4 + (4 - k) = 8 - k := by omega
        have h3 : 4 - (4 - k) = k := by omega
        have hlo : honestBgsLo h sk d ⟨4 - k, by omega⟩ =
            bgsSignRoundGL4F h sk (bgsTree d) (10 - k)
              (bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr (d.edges11 ⟨10 - k, by omega⟩).val
              (rglDigit (d.rkGL ⟨8 - k, by omega⟩))
              (fun x => bgsRoundRootC h sk (bgsTree d) k
                (((bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x)) := by
          unfold honestBgsLo; simp only [h1, h2, h3]
        rw [hlo]
        exact climbGL4_honest h sk (bgsTree d) (10 - k) _ _ (by omega) (by omega)
          (d.edges11 ⟨10 - k, by omega⟩).isLt _ _ (fun j => by
            have := rglDigit_le (d.rkGL ⟨8 - k, by omega⟩) j
            unfold rowCap
            simp only [show 10 - k ≠ 0 by omega, show 10 - k ≠ 5 by omega, show 10 - k ≠ 11 by omega, ↓reduceIte]
            fin_cases j <;> simpa [capListGL, rglCaps] using this)
      rw [hgl]
      conv_rhs => unfold bgsRoundRootC; simp only [show 11 - (k + 1) = 10 - k by omega]
    · by_cases heq5 : k = 5
      · subst heq5
        rw [dif_neg (by decide), dif_pos rfl]
        rw [hstepNext 5 (by decide) rfl]
        have hg5 := climbG4_honest h sk (bgsTree d) (bgsOwner d ⟨5, by decide⟩).addr
          (d.edges11 ⟨5, by decide⟩).val (d.edges11 ⟨5, by decide⟩).isLt
          (fun x => bgsRoundRootC h sk (bgsTree d) 5 (((bgsOwner d ⟨5, by decide⟩).addr % 16) * 16 + x))
          (rgDigit d.rkG5) (fun j => by
            have := rgDigit_le d.rkG5 j; fin_cases j <;> simpa [capListG, rgCaps] using this)
        exact hg5
      · by_cases hk10 : k < 10
        · rw [dif_neg hk5, dif_neg heq5, dif_pos hk10]
          rw [hstepNext (10 - k) (by omega) (by omega)]
          have h1 : (9 - k) + 1 = 10 - k := by omega
          have h3 : 9 - (9 - k) = k := by omega
          have hhi : honestBgsHi h sk d ⟨9 - k, by omega⟩ =
              bgsSignRoundGL4F h sk (bgsTree d) (10 - k)
                (bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr (d.edges11 ⟨10 - k, by omega⟩).val
                (rglDigit (d.rkGL ⟨9 - k, by omega⟩))
                (fun x => bgsRoundRootC h sk (bgsTree d) k
                  (((bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x)) := by
            unfold honestBgsHi; simp only [h1, h3]
          rw [hhi]
          have hgl := climbGL4_honest h sk (bgsTree d) (10 - k)
            (bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr (d.edges11 ⟨10 - k, by omega⟩).val
            (by omega) (by omega) (d.edges11 ⟨10 - k, by omega⟩).isLt
            (fun x => bgsRoundRootC h sk (bgsTree d) k
              (((bgsOwner d ⟨10 - k, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x))
            (rglDigit (d.rkGL ⟨9 - k, by omega⟩)) (fun j => by
              have := rglDigit_le (d.rkGL ⟨9 - k, by omega⟩) j
              unfold rowCap
              simp only [show 10 - k ≠ 0 by omega, show 10 - k ≠ 5 by omega, show 10 - k ≠ 11 by omega, ↓reduceIte]
              fin_cases j <;> simpa [capListGL, rglCaps] using this)
          rw [hgl]
          conv_rhs => unfold bgsRoundRootC; simp only [show 11 - (k + 1) = 10 - k by omega]
        · have hk10eq : k = 10 := by omega
          subst hk10eq
          rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), if_pos rfl]
          rw [hstepNext 0 (by decide) rfl, bgsOwner_zero, initOwner_addr]
          have hgl := climbGL4_honest h sk (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
            (by decide) (by decide) (d.edges11 ⟨0, by decide⟩).isLt
            (fun lf => bgsRoundRootC h sk (bgsTree d) 10 ((d.uInit.val % 16) * 16 + lf))
            (r0Digit d.rk0) (fun j => by
              have := r0Digit_le d.rk0 j; fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
          exact hgl

private theorem honest_top_climb (h : Hash) (sk : Node) (tree : BitVec 64) (u : Nat)
    (k : Nat) (hk : k ≤ 3) :
    bgsTopClimbM h tree u (bgsSignUPath0F h sk tree u) (bgsSignUPathF h sk tree u)
      (bgsTopLeafC h sk tree u) k = bgsTopNodeM h sk tree k (u / 2 ^ (k + 1)) := by
  induction k with
  | zero =>
    unfold bgsTopClimbM bgsSignUPath0F
    rw [ordered_nodes u (bgsTopLeafC h sk tree), pow_one]
    rfl
  | succ k ih =>
    have hk3 : k < 3 := by omega
    rw [bgsTopClimbM, dif_pos hk3, ih (by omega)]
    change loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k) (u / 2 ^ (k + 1) / 2)) tree
      (ordered (u / 2 ^ (k + 1)) (bgsTopNodeM h sk tree k (u / 2 ^ (k + 1)))
        (bgsTopNodeM h sk tree k ((u / 2 ^ (k + 1)) ^^^ 1))))) = _
    rw [ordered_nodes (u / 2 ^ (k + 1)) (bgsTopNodeM h sk tree k)]
    have hdiv : u / 2 ^ (k + 1 + 1) = u / 2 ^ (k + 1) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv, show 3 - k = 4 - (k + 1) by omega]
    rfl

private theorem honest_bgs_pairs (h : Hash) (sk : Node) (d : HMsgDecoded) (s : Sig)
    (hU0 : s.uPath0 = bgsSignUPath0F h sk (bgsTree d) d.uInit.val)
    (hU : s.uPath = bgsSignUPathF h sk (bgsTree d) d.uInit.val)
    (h0 : s.bgs0 = honestBgs0 h sk d) (hHi : s.bgsHi = honestBgsHi h sk d)
    (h5 : s.bgs5 = honestBgs5 h sk d) (hLo : s.bgsLo = honestBgsLo h sk d)
    (hL : s.bgsL = honestBgsL h sk d)
    (p : Query × Query)
    (mem : p ∈ bgsChecks h sk d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL) :
    p.1 = p.2 := by
  rw [hU0, hU, h0, hHi, h5, hLo, hL] at mem
  have hsh (r : Fin 11) :
      (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr =
        ((bgsOwner d ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + (d.edges11 r).val := by
    rw [bgsOwner_succ d r, Owner.shift_addr]
  unfold bgsChecks at mem
  rcases List.mem_append.mp mem with pre5 | hCL
  · rcases List.mem_append.mp pre5 with pre4 | hCLo
    · rcases List.mem_append.mp pre4 with pre3 | hC5
      · rcases List.mem_append.mp pre3 with pre2 | hCHi
        · rcases List.mem_append.mp pre2 with hCTop | hC0
          · -- cTop
            have hst11 : bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
                (honestBgsLo h sk d) (honestBgsL h sk d) 11 = bgsTopLeafC h sk (bgsTree d) d.uInit.val := by
              have hb := honest_bgs_state h sk d 11 le_rfl
              exact (by simpa only [Nat.sub_self, bgsOwner_zero, initOwner_addr] using hb :
                bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
                  (honestBgsLo h sk d) (honestBgsL h sk d) 11 = bgsRoundRootC h sk (bgsTree d) 11 d.uInit.val)
            rw [hst11] at hCTop
            dsimp only [topChecks] at hCTop
            rcases List.mem_cons.mp hCTop with rfl | hrest
            · rfl
            · rcases List.mem_cons.mp hrest with rfl | hmid
              · have hc3 := honest_top_climb h sk (bgsTree d) d.uInit.val 3 le_rfl
                change mergeRequestM (w0BgsTopMerge 0 0) (bgsTree d)
                    (ordered (d.uInit.val / 16)
                      (bgsTopClimbM h (bgsTree d) d.uInit.val (bgsSignUPath0F h sk (bgsTree d) d.uInit.val)
                        (bgsSignUPathF h sk (bgsTree d) d.uInit.val) (bgsTopLeafC h sk (bgsTree d) d.uInit.val) 3)
                      (bgsSignUPathF h sk (bgsTree d) d.uInit.val ⟨3, by decide⟩)) = _
                rw [hc3]; rfl
              · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmid
                have hck := honest_top_climb h sk (bgsTree d) d.uInit.val k.val (by omega)
                change mergeRequestM _ (bgsTree d)
                    (ordered (d.uInit.val / 2 ^ (k.val + 1))
                      (bgsTopClimbM h (bgsTree d) d.uInit.val _ _ _ k.val) _) = _
                rw [hck]; rfl
          · -- c0
            have hst10 : bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
                (honestBgsLo h sk d) (honestBgsL h sk d) 10 =
                bgsRoundRootC h sk (bgsTree d) 10 ((d.uInit.val % 16) * 16 + (d.edges11 ⟨0, by decide⟩).val) := by
              have hb := honest_bgs_state h sk d 10 (by decide)
              rw [show (⟨11 - 10, by decide⟩ : Fin BGS_ROUNDS) = ⟨0 + 1, by decide⟩ from rfl,
                hsh ⟨0, by decide⟩, bgsOwner_zero, initOwner_addr] at hb
              exact hb
            rw [hst10] at hC0
            exact round_diagonalGL4 h sk (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
              (by decide) (by decide) _ (r0Digit d.rk0)
              (fun j => by have := r0Digit_le d.rk0 j; fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
              p hC0
        · -- cHi
          obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hCHi
          have hst : bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
              (honestBgsLo h sk d) (honestBgsL h sk d) (9 - r.val) =
              bgsRoundRootC h sk (bgsTree d) (9 - r.val)
                (((bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
                  (d.edges11 ⟨r.val + 1, by omega⟩).val) := by
            have hb := honest_bgs_state h sk d (9 - r.val) (by omega)
            have hi : (⟨11 - (9 - r.val), by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) =
                ⟨(r.val + 1) + 1, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi, hsh ⟨r.val + 1, by omega⟩] at hb
            exact hb
          rw [hst] at hr
          exact round_diagonalGL4 h sk (bgsTree d) (r.val + 1) _ _ (by omega) (by omega) _ _
            (fun j => by
              have := rglDigit_le (d.rkGL ⟨r.val, by omega⟩) j
              unfold rowCap
              simp only [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 5 by omega,
                show r.val + 1 ≠ 11 by omega, ↓reduceIte]
              fin_cases j <;> simpa [capListGL, rglCaps] using this) p hr
      · -- c5
        have hst5 : bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
            (honestBgsLo h sk d) (honestBgsL h sk d) 5 =
            bgsRoundRootC h sk (bgsTree d) 5
              (((bgsOwner d ⟨5, by decide⟩).addr % 16) * 16 + (d.edges11 ⟨5, by decide⟩).val) := by
          have hb := honest_bgs_state h sk d 5 (by decide)
          rw [show (⟨11 - 5, by decide⟩ : Fin BGS_ROUNDS) = ⟨5 + 1, by decide⟩ from rfl, hsh ⟨5, by decide⟩] at hb
          exact hb
        rw [hst5] at hC5
        exact round_diagonalG4 h sk (bgsTree d) _ _ _ (rgDigit d.rkG5)
          (fun j => by have := rgDigit_le d.rkG5 j; fin_cases j <;> simpa [capListG, rgCaps] using this)
          p hC5
    · -- cLo
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hCLo
      have hst : bgsVerifyState h d (honestBgs0 h sk d) (honestBgsHi h sk d) (honestBgs5 h sk d)
          (honestBgsLo h sk d) (honestBgsL h sk d) (4 - r.val) =
          bgsRoundRootC h sk (bgsTree d) (4 - r.val)
            (((bgsOwner d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
              (d.edges11 ⟨r.val + 6, by omega⟩).val) := by
        have hb := honest_bgs_state h sk d (4 - r.val) (by omega)
        have hi : (⟨11 - (4 - r.val), by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) =
            ⟨(r.val + 6) + 1, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi, hsh ⟨r.val + 6, by omega⟩] at hb
        exact hb
      rw [hst] at hr
      exact round_diagonalGL4 h sk (bgsTree d) (r.val + 6) _ _ (by omega) (by omega) _ _
        (fun j => by
          have := rglDigit_le (d.rkGL ⟨4 + r.val, by omega⟩) j
          unfold rowCap
          simp only [show r.val + 6 ≠ 0 by omega, show r.val + 6 ≠ 5 by omega,
            show r.val + 6 ≠ 11 by omega, ↓reduceIte]
          fin_cases j <;> simpa [capListGL, rglCaps] using this) p hr
  · -- cL
    exact round_diagonalG3 h sk (bgsTree d) _ _ (rlDigit d.rkL)
      (fun j => by have := rlDigit_le d.rkL j; fin_cases j <;> simpa [capListL, rlCaps] using this)
      p hCL

/-! ### Part 4: Planted Hash Replay & WOTS+C Hypertree Audit -/

open private coherent_reveal from ShrincsGolfCandidate.F139_2846.SecBlindGame in
private theorem plantedHash_of_run (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (t : Tables)
    (table : t.queries = commonQueries layout image a (residualFootprint a Q))
    (out : Option GameOutput × MonitorState) (run : out ∈ support (executeGame t a Q))
    (clear : ¬ MonitorHit t out.2) :
    ∃ words : Words t.queries, plantedHash t words = signedHash t.base t.key out.2.2.1 := by
  have covers : QueryCover t.queries (queryGame a (packNode16 (loNode (t.low keygenRoot)))) := by
    rw [table]
    exact game_in_common layout image a _ _
  have valid : CircuitValid t (startState t.low Q, SecAdvance.initial (plantedTargets t.low),
      ((startState t.low Q).circuit.seen, false), false) :=
    ⟨rfl, installLabels_coherent t.low t.residual _ (SecBlindGame.initial_coherent decode t.low t.residual) keygenSites⟩
  have digests := fixedRun_digest t _ _ valid
    ⟨SecAdvance.initial_coherent _, fun q _ => QueryCache.empty_apply q, rfl, rfl, by simp [startState, blindStart]⟩
    covers out run clear
  let memo := digestMemoOf t.key out.2.2.1
  let words : Words t.queries := fun q => (SecTransfer.extend t.queries memo (fun r => t.base r.val)) q.val
  have inside := digestMemoOf_inside t out.2.2.1 digests.2.1
  refine ⟨mixTables t.key t.queries t.ordinary words, ?_⟩
  rw [plantedHash, seededReference_mix, ← complete_signedHash]
  change digestHash t.key t.base (SecTransfer.extend t.queries ∅ words) = _
  rw [extend_completion t.queries memo (fun r => t.base r.val) inside]
  rfl

private theorem wots_public (t : Tables) (digestState : SecAdvance.State) (l lf c : Nat)
    (tree : BitVec 64) (claim : BitVec 256) :
    signedHash t.base t.key digestState (reqWotsDigest l lf c tree claim) =
      t.residual (reqWotsDigest l lf c tree claim) := by
  rw [← complete_signedHash]
  exact complete_wots t _ _ l lf c tree claim

private theorem final_layer_audit (z : ObservedWorld × SecretKey) (t : Tables) (words : Words t.queries)
    (replay : plantedHash t words = signedHash t.base t.key z.1.1.coverage.state.1)
    (table : t.low = z.1.2.1)
    (valid : SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit)
    (noWots : ¬ observedWots z) (readAudit : ReadAudit t z.1.1.coverage.value.1.2)
    (sites : GrindWithin t z.1.1.coverage.value.1.2.circuit)
    (d : HMsgDecoded) (l : Fin 4) (s : HtLayerSig l) (claim : BitVec 256)
    (checks : ∀ auth0, carrySplice l s.authQuot (wotsPayload l
        (plantedHash t words (reqWotsDigest l.val (htLeafIdx d.pos.val l) s.ctr
          (htTreeAddr d.pos.val l) claim))) = some auth0 →
      ∀ p ∈ wotsPrefixChecks (plantedHash t words) (skSeedOf t.key) d.pos.val l s claim auth0,
        p.1 ∈ observedTrace z)
    (inner : WotsPrefixClear (plantedHash t words) (skSeedOf t.key) d.pos.val l s claim)
    (lower : ∀ (hl : l ≠ 3) cur, verifyHtPrefixF (plantedHash t words) d.pos.val l claim s = some cur →
      Clear (plantedHash t words) [lowerTopCheck (plantedHash t words) (skSeedOf t.key) d.pos.val l hl s cur])
    (digestRead : reqWotsDigest l.val (htLeafIdx d.pos.val l) s.ctr
      (htTreeAddr d.pos.val l) claim ∈ observedTrace z)
    (ok : verifyHtPrefixF (plantedHash t words) d.pos.val l claim s = some
      (xmssNodeMF (plantedHash t words) (skSeedOf t.key) l (htTreeAddr d.pos.val l)
        (htH l - 1) (htLeafIdx d.pos.val l / 2 ^ (htH l - 1)))) :
    LayerAudit (plantedHash t words) (skSeedOf t.key) d l s claim := by
  let h := plantedHash t words
  let sk := skSeedOf t.key
  let lf := htLeafIdx d.pos.val l
  let tree := htTreeAddr d.pos.val l
  let a := h (reqWotsDigest l.val lf s.ctr tree claim)
  let digs := unrankWots l (Digits.wotsRank l a)
  let canonical := htInput h sk d l
  have sameInput : canonical = t.low (htInputSite d l) :=
    htInput_at t.queries t.all t.key t.seeds t.rows words d l
  have eq (ctr : Nat) (node : BitVec 256) :
      h (reqWotsDigest l.val lf ctr tree node) = t.residual (reqWotsDigest l.val lf ctr tree node) :=
    (congrFun replay _).trans (wots_public t z.1.1.coverage.state.1 _ _ _ _ _)
  have targetEq : htTargetF h sk d.pos.val l = tableCarryTarget t.low d l := by
    rw [show h = plantedHash t words from rfl, replay, ← complete_signedHash]
    exact complete_carry_target t _ _ d l
  have stopEq : findWotsCtrF h l lf tree canonical (htTargetF h sk d.pos.val l) ((Kq + 1) * step l) =
      wotsStop t.low t.residual d l 0 := by
    rw [sameInput, targetEq]
    simp only [findWotsCtrF, wotsStop, wotsFuel, Nat.sub_zero, eq, lf, tree]
  obtain ⟨_, _, _, _, chains⟩ := verifyHtPrefixF_extract h sk d.pos.val l s claim ok inner
  obtain ⟨_, auth0, splice, _⟩ := verifyHtPrefixF_open h d.pos.val l claim s _ ok
  have source (c : Fin (htL l)) (active : 0 < digs c) :
      ∃ ctr, wotsStop t.low t.residual d l 0 = some ctr ∧
        GrindPrefix t z.1.1.coverage.value.1.2.circuit d l ctr ∧
        digs c ≤ unrankWots l (Digits.wotsRank l (t.residual (wotsWire t.low d l ctr))) c := by
    let j := htW l - 1 - digs c
    let q := reqWotsStep l.val lf c.val j tree (s.wots c)
    obtain ⟨p, mem, named⟩ := wots_chain_use h sk d.pos.val l s claim auth0 c active
    have read : q ∈ observedTrace z := by
      change p.1 = q at named
      rw [← named]
      exact checks auth0 splice p mem
    have height : htW l ≤ 70 := by fin_cases l <;> decide
    have leaf : lf < 4096 := (htLeafIdx_lt_pow d.pos.val l).trans_le (by fin_cases l <;> decide)
    have col : c.val < 24 := c.isLt.trans_le ((htL_le_23 l).trans (by decide))
    let inp : Address × BlindCore.Label :=
      (chainAt l.val lf c.val j tree, if j = 0 then .seed (s.wots c) else .chain (s.wots c))
    let f : Frame Address := ⟨address (w0WotsStep l.val lf c.val j) tree, [inp]⟩
    have jWithin : j < htW l := by dsimp [j]; have := htW_pos l; omega
    have decoded : decode q = some f :=
      decodeWots l.val lf c.val j (l.isLt.trans (by decide)) leaf (col.trans (by decide))
        (jWithin.trans_le (height.trans (by decide))) tree (s.wots c)
    have matched : f.Matches t.low := by
      intro entry mem
      rw [List.mem_singleton] at mem
      subst entry
      have enc := wots_planted t.queries t.all t.key t.seeds t.rows words l lf c.val tree leaf col j (by omega)
      have signature := (chains c).trans enc
      by_cases zero : j = 0
      · simpa only [inp, if_pos zero, BlindCore.Label.Matches, Tables.low] using signature.symm
      · simpa only [inp, if_neg zero, BlindCore.Label.Matches, Tables.low] using signature.symm
    have seen := matched_read readAudit read decoded matched inp (List.mem_singleton_self _)
    obtain ⟨ctr, halt, known, le⟩ := wots_opened t _ d l c j jWithin seen sites
    have good : receiptValid l (t.residual (wotsWire t.low d l ctr)) = true := wotsStop_valid halt
    rw [receiptDigit_eq good c] at le
    refine ⟨ctr, halt, known, ?_⟩
    have h₁ := unrankWots_lt l (Digits.wotsRank l a) c
    have h₂ := unrankWots_lt l (Digits.wotsRank l (t.residual (wotsWire t.low d l ctr))) c
    dsimp [j, digs] at le ⊢
    omega
  refine ⟨inner, lower, ?_, ?_⟩
  · intro c active
    obtain ⟨ctr, stop, _, le⟩ := source c active
    change ∃ k, findWotsCtrF h l lf tree canonical (htTargetF h sk d.pos.val l) ((Kq + 1) * step l) = some k ∧
      digs c ≤ unrankWots l (Digits.wotsRank l (h (reqWotsDigest l.val lf k tree canonical))) c
    refine ⟨ctr, stopEq.trans stop, ?_⟩
    rw [sameInput, eq]
    exact le
  · have active : ∃ c, 0 < digs c := by
      by_contra no
      have zero (c : Fin (htL l)) : digs c = 0 :=
        Nat.eq_zero_of_not_pos fun pos => no ⟨c, pos⟩
      have mass : (∑ c, digs c) = htTargetSum l := unrankWots_sum l (Digits.wotsRank l a)
      have positive : 0 < htTargetSum l := by fin_cases l <;> decide
      simp only [zero, Finset.sum_const_zero] at mass
      omega
    obtain ⟨c, active⟩ := active
    obtain ⟨ctr, stop, cached, _⟩ := source c active
    have known : ∀ k, wotsStop t.low t.residual d l 0 = some k →
        GrindPrefix t z.1.1.coverage.value.1.2.circuit d l k := by
      intro k found
      rw [stop, Option.some.injEq] at found
      subst k
      exact cached
    let q := reqWotsDigest l.val lf s.ctr tree claim
    have queried := (readAudit q digestRead).1 (tagOf_reqWotsDigest ..) (kindOf_reqWotsDigest ..)
    change WotsDigestBinding h sk d.pos.val l s claim canonical
    rw [sameInput, show h = plantedHash t words from rfl, replay, ← complete_signedHash]
    exact observedWots_binding z t _ _ d l s claim table.symm valid noWots digestRead queried known

private theorem audit_verified_layers (h : Hash) (sk : Node) (d : HMsgDecoded)
    (s : Sig) (bounded : CtrInBounds s) (b x y z : BitVec 256)
    (p0 : verifyHtLayer256F h d.pos.val 0 b (s.ht 0) (by decide) = some x)
    (p1 : verifyHtLayer256F h d.pos.val 1 x (s.ht 1) (by decide) = some y)
    (p2 : verifyHtLayer256F h d.pos.val 2 y (s.ht 2) (by decide) = some z)
    (p3 : verifyHtPrefixF h d.pos.val 3 z (s.ht 3) = some
      (xmssNodeMF h sk 3 (htTreeAddr d.pos.val 3) (htH 3 - 1)
        (htLeafIdx d.pos.val 3 / 2 ^ (htH 3 - 1))))
    (lower : ∀ l (hl : l ≠ 3) cur, verifyHtPrefixF h d.pos.val l (![b, x, y, z] l) (s.ht l) = some cur →
      Clear h [lowerTopCheck h sk d.pos.val l hl (s.ht l) cur])
    (audit : ∀ l, verifyHtPrefixF h d.pos.val l (![b, x, y, z] l) (s.ht l) = some
        (xmssNodeMF h sk l (htTreeAddr d.pos.val l) (htH l - 1)
          (htLeafIdx d.pos.val l / 2 ^ (htH l - 1))) →
      LayerAudit h sk d l (s.ht l) (![b, x, y, z] l)) :
    LayerAudit h sk d 0 (s.ht 0) b ∧ LayerAudit h sk d 1 (s.ht 1) x ∧
      LayerAudit h sk d 2 (s.ht 2) y ∧ LayerAudit h sk d 3 (s.ht 3) z := by
  let root := htRoot h sk d
  let input := htInput h sk d
  let claim : Fin 4 → BitVec 256 := ![b, x, y, z]
  have aud3 : LayerAudit h sk d 3 (s.ht 3) z := audit 3 p3
  have eq3 : z = root 2 := (ht_layer_extract h sk d.pos.val 3 (s.ht 3) z (input 3) (usedQuot s 3)
    (ctr_lt_layerLimit s bounded 3) p3 aud3.inner
    (by intro j hj; have hb : j.val < 6 := j.isLt; change j.val + 1 = 7 at hj; omega)
    aud3.exposed aud3.binding).1.trans (htInput_three h sk d)
  have lowerAudit (l : Fin 4) (hl : l ≠ 3)
      (ok : verifyHtLayer256F h d.pos.val l (claim l) (s.ht l) hl = some (root l))
      (clear : ∀ node, verifyHtPrefixF h d.pos.val l (claim l) (s.ht l) = some node →
        Clear h [lowerTopCheck h sk d.pos.val l hl (s.ht l) node]) :
      LayerAudit h sk d l (s.ht l) (claim l) ∧ claim l = input l := by
    obtain ⟨pref, last⟩ := lowerTop_extract h sk d.pos.val l hl (s.ht l) (claim l) ok clear
    have audited := audit l pref
    exact ⟨audited, (ht_layer_extract h sk d.pos.val l (s.ht l) (claim l) (input l) (usedQuot s l)
      (ctr_lt_layerLimit s bounded l) pref audited.inner last audited.exposed audited.binding).1⟩
  have ok2 : verifyHtLayer256F h d.pos.val 2 y (s.ht 2) (by decide) = some (root 2) :=
    p2.trans (congrArg some eq3)
  obtain ⟨aud2, eq2⟩ := lowerAudit 2 (by decide) ok2 (lower 2 (by decide))
  have ok1 : verifyHtLayer256F h d.pos.val 1 x (s.ht 1) (by decide) = some (root 1) :=
    p1.trans (congrArg some (eq2.trans (htInput_two h sk d)))
  obtain ⟨aud1, eq1⟩ := lowerAudit 1 (by decide) ok1 (lower 1 (by decide))
  have ok0 : verifyHtLayer256F h d.pos.val 0 b (s.ht 0) (by decide) = some (root 0) :=
    p0.trans (congrArg some (eq1.trans (htInput_one h sk d)))
  obtain ⟨aud0, _⟩ := lowerAudit 0 (by decide) ok0 (lower 0 (by decide))
  exact ⟨aud0, aud1, aud2, aud3⟩

open private ht_top_side from ShrincsGolfCandidate.F139_2846.Extraction in
private theorem final_verification_audit (z : ObservedWorld × SecretKey) (t : Tables) (words : Words t.queries)
    (replay : plantedHash t words = signedHash t.base t.key z.1.1.coverage.state.1)
    (table : t.low = z.1.2.1) (frames : FrameAudit t z.1.1.coverage.value.1.2)
    (valid : SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit)
    (noWots : ¬ observedWots z) (readAudit : ReadAudit t z.1.1.coverage.value.1.2)
    (sites : GrindWithin t z.1.1.coverage.value.1.2.circuit)
    (msg : Message) (s : Sig) (bounded : CtrInBounds s)
    (accept : verifyStructF (plantedHash t words) (keygenF (plantedHash t words) t.key) msg s = true)
    (reads : queryTrace (plantedHash t words)
      (SecFinalTransfer.verifyOracle msg (keygenF (plantedHash t words) t.key) s) ⊆ observedTrace z) :
    VerificationAudit (plantedHash t words) t.key msg s := by
  let h := plantedHash t words
  let sk := skSeedOf t.key
  let d := decipher h msg s
  let ans := h (reqHMsgFolded s.salt msg)
  have clear (pairs : List (Query × Query)) (read : ∀ p ∈ pairs, p.1 ∈ observedTrace z)
      (paired : ∀ p ∈ pairs, CanonicalPair t.low p) : Clear h pairs := by
    rw [show h = plantedHash t words from rfl, replay]
    exact frames.clear z.1.1.coverage.state.1 pairs (fun p mem => ⟨read p mem, paired p mem⟩)
  obtain ⟨hv, accepted, x, y, z', cur, path⟩ := verification_path h t.key msg s accept
  refine ⟨clear _ (fun p mem => reads ((verifier_reads hv accepted x y z' cur path).bgs p mem))
    (bgs_pairs t words d s), ?_⟩
  dsimp only
  intro x y z' cur path
  let claims := layerClaim h d s x y z'
  have r := verifier_reads hv accepted x y z' cur path
  have topClear : Clear h (topCandidateChecks h sk d.pos.val (hmsgPayload ans) s.topQuot cur) :=
    clear _ (fun p mem => reads (r.top p mem)) (top_pairs t words d _ _ _)
  have inner (l : Fin 4) : WotsPrefixClear h sk d.pos.val l (s.ht l) (claims l) := by
    intro auth0 splice
    exact clear _ (fun p mem => reads (r.prefixChecks l auth0 p mem splice)) (prefix_pairs t words d l _ _ _)
  have lower (l : Fin 4) (hl : l ≠ 3) (node : NodeM)
      (ok : verifyHtPrefixF h d.pos.val l (claims l) (s.ht l) = some node) :
      Clear h [lowerTopCheck h sk d.pos.val l hl (s.ht l) node] := by
    apply clear
    · intro p mem
      rw [List.mem_singleton] at mem
      subst p
      exact reads (r.lower l hl node ok)
    · intro p mem
      rw [List.mem_singleton] at mem
      subst p
      exact lower_pair t words d l hl (s.ht l) node
  have audit (l : Fin 4) (ok : verifyHtPrefixF h d.pos.val l (claims l) (s.ht l) = some
        (xmssNodeMF h sk l (htTreeAddr d.pos.val l) (htH l - 1)
          (htLeafIdx d.pos.val l / 2 ^ (htH l - 1)))) :
      LayerAudit h sk d l (s.ht l) (claims l) :=
    final_layer_audit z t words replay table valid noWots readAudit sites d l (s.ht l) (claims l)
      (fun auth0 splice p mem => reads (r.prefixChecks l auth0 p mem splice)) (inner l) (lower l)
      (reads (r.digest l)) ok
  obtain ⟨p0, p1, p2, p3, pt⟩ := path
  obtain ⟨hc, _, _⟩ := verifyTopF_extract h t.key d.pos (hmsgPayload ans)
    (Nat.mod_lt _ (by decide)) s.topQuot cur topClear pt
  have pref3 : verifyHtPrefixF h d.pos.val 3 z' (s.ht 3) = some
      (xmssNodeMF h sk 3 (htTreeAddr d.pos.val 3) (htH 3 - 1)
        (htLeafIdx d.pos.val 3 / 2 ^ (htH 3 - 1))) := by
    rw [ht_top_tree, ht_top_side]
    change verifyHtPrefixF h d.pos.val 3 z' (s.ht 3) = some (topHalfF h sk (d.pos.val / 2 ^ 36))
    change cur = topHalfF h sk (d.pos.val / 2 ^ 36) at hc
    exact p3.trans (congrArg some hc)
  let b := bgsVerifySigF h d s.toBgsSig
  have first : verifyHtLayer256F h d.pos.val 0 b (s.ht 0) (by decide) = some x := by
    simpa only [h, d, b, decipher] using p0
  have audits := audit_verified_layers h sk d s bounded b x y z' first p1 p2 pref3 lower audit
  exact ⟨audits.1, audits.2.1, audits.2.2.1, audits.2.2.2, topClear⟩

/-! ### Part 5: Guard/Edge Visibility & Guardless/Guarded BGS Exposure Audit -/

open private decodeFrame_some publicLayout layoutAt Layout.mk Layout.frame Format.chainWords
  Format.read Format.label slot queryTree_block1 word_qBlock1 readNodeC1_left siteHeader_chain
  from ShrincsGolfCandidate.F139_2846.SecBlindGame in
private theorem guard_leaf_input {f : Frame Address} (ri ow lf : Nat) (tree : BitVec 64) (x y : NodeC)
    (hguard : ri = 5 ∨ ri = 11) (owner : ow < 256) (leaf : lf < 16)
    (decoded : decode (reqBgsLeaf ri ow lf tree x y) = some f) :
    (guardAt ri ow lf (rowCap ri (rowDepth ri)) tree, .chain x) ∈ f.inputs := by
  rcases hguard with rfl | rfl
  · have eq := Option.some.inj (decoded.symm.trans
      (decodeLeaf 5 ow lf (by decide) owner leaf tree x y (Or.inl rfl)))
    rw [eq]
    exact List.mem_cons_self ..
  · let q := reqBgsLeaf 11 ow lf tree x y
    have kind : kindOf q = 2 := kindOf_reqBgsLeaf ..
    have low : (w0BgsLeaf 11 ow lf).toNat < 2 ^ 60 := by
      simp only [w0BgsLeaf, BitVec.toNat_ofNat]
      omega
    have header : SecBlindGame.siteHeader q = w0BgsLeaf 11 ow lf :=
      siteHeader_chain (x := x) (y := y) (by omega) low (word0Of_qBlock1 ..)
    have slots : slot q 8 4 = 11 ∧ slot q 12 8 = ow ∧ slot q 20 4 = lf := by
      unfold slot
      rw [header]
      simp only [w0BgsLeaf, Nat.mod_eq_of_lt (by decide : 11 < 16), Nat.mod_eq_of_lt owner,
        Nat.mod_eq_of_lt leaf, BitVec.toNat_ofNat]
      omega
    have tree_word : queryTree q = tree := by
      rw [queryTree_block1 (by rw [kindOf_reqBgsLeaf]; decide)]
      exact word_qBlock1 _ _ _ _ _ _ _ _ ⟨1, by decide⟩
    obtain ⟨lay, layout, _, rfl⟩ := decodeFrame_some (decode_iff.mp decoded).1
    change publicLayout q = some lay at layout
    simp only [publicLayout, show tagOf q = 0 from tagOf_reqBgsLeaf ..,
      show kindOf q = 2 from kindOf_reqBgsLeaf .., tree_word, layoutAt,
      slots.1, slots.2.1, slots.2.2, show (11 : Nat) ≠ 5 by decide, ne_eq, not_true_eq_false, ↓reduceIte] at layout
    cases layout
    have read : Format.read Format.chainWords q 0 = x :=
      readNodeC1_left (w0BgsLeaf 11 ow lf) tree x y low
    simp only [Layout.frame]
    refine List.mem_map.mpr ⟨0, List.mem_finRange _, ?_⟩
    rw [show (0 : Fin 1).val = 0 from rfl]
    have answer : Format.read Format.chainWords (reqBgsLeaf 11 ow lf tree x y) 0 = x := read
    rw [answer]
    rfl

private theorem guard_use_visible (t : Tables) {s : BlindGameState}
    (reads : ReadAudit t s) {q : Query} (read : q ∈ s.trace) {f : Frame Address}
    (decoded : decode q = some f) (matched : f.Matches t.low)
    (ri ow lf step : Nat) (tree : BitVec 64) (x : NodeC)
    (hguard : ri = 5 ∨ ri = 11) (owner : ow < 256) (leaf : lf < 16)
    (within : step ≤ rowCap ri (rowDepth ri)) (use : GuardUse tree ri ow lf step x q) :
    s.circuit.seen (guardAt ri ow lf step tree) ≠ none := by
  apply matched_read reads read decoded matched (guardAt ri ow lf step tree, .chain x)
  rcases use with rfl | ⟨rfl, y, rfl⟩
  · have hri : ri < 12 := by rcases hguard with rfl | rfl <;> decide
    have hcap := rowCap_le_12 ri (rowDepth ri)
    have eq := Option.some.inj (decoded.symm.trans (decodeGuard ri ow lf step hri owner leaf (by omega) tree x))
    rw [eq]
    exact List.mem_singleton_self _
  · exact guard_leaf_input ri ow lf tree x y hguard owner leaf decoded

private theorem edge_use_visible (t : Tables) {s : BlindGameState}
    (reads : ReadAudit t s) {q : Query} (read : q ∈ s.trace) {f : Frame Address}
    (decoded : decode q = some f) (matched : f.Matches t.low)
    (ri ow dep idx step : Nat) (tree : BitVec 64) (x : NodeC)
    (round : ri < 12) (owner : ow < 256) (depth : dep < rowDepth ri)
    (idxBound : idx < 2 ^ (dep + 1)) (within : step ≤ rowCap ri dep)
    (use : EdgeUse tree ri ow dep idx step x q) :
    s.circuit.seen (edgeAt ri ow dep idx step tree) ≠ none := by
  apply matched_read reads read decoded matched (edgeAt ri ow dep idx step tree, .chain x)
  have hD : rowDepth ri ≤ 4 := by unfold rowDepth; split <;> decide
  have hidx16 : idx < 16 := idxBound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : dep + 1 ≤ 4))
  rcases use with rfl | ⟨rfl, y, rfl⟩
  · have hcap := rowCap_le_12 ri dep
    have eq := Option.some.inj (decoded.symm.trans
      (decodeEdge ri ow dep idx step round owner depth (by omega) (by omega) tree x))
    rw [eq]
    exact List.mem_singleton_self _
  · have eq := Option.some.inj (decoded.symm.trans
      (decodeMerge ri ow dep (idx / 2) round owner depth (by omega) tree
        (ordered idx x y).1 (ordered idx x y).2))
    rw [eq]
    by_cases even : idx % 2 = 0
    · have eq : 2 * (idx / 2) = idx := by omega
      simp only [SecBlindGame.mergeInputs, eq, ordered, if_pos even]
      exact List.mem_cons_self ..
    · have eq : 2 * (idx / 2) + 1 = idx := by omega
      simp only [SecBlindGame.mergeInputs, eq, ordered, if_neg even]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

attribute [local irreducible] tapeObserve observedWithKey plantedHash bgsChecks in
private theorem final_bgs_audit (z : ObservedWorld × SecretKey) (t : Tables) (words : Words t.queries)
    (tape : List Row) (msg : Message) (s : Sig)
    (readAudit : ReadAudit t z.1.1.coverage.value.1.2)
    (sites : SecBlindGame.Within (fun a => BoundedSite a → TapeSites (plantedTargets t.low) tape a) z.1.1.coverage.value.1.2.circuit)
    (accept : verifyStructF (plantedHash t words) (keygenF (plantedHash t words) t.key) msg s = true)
    (bounded : CtrInBounds s) (verification : VerificationAudit (plantedHash t words) t.key msg s)
    (reads : queryTrace (plantedHash t words)
      (SecFinalTransfer.verifyOracle msg (keygenF (plantedHash t words) t.key) s) ⊆ observedTrace z) :
    BgsExposureAudit (plantedHash t words) (skSeedOf t.key) (signingHistory (plantedTargets t.low) tape)
      (decipher (plantedHash t words) msg s) s := by
  let h := plantedHash t words
  let sk := skSeedOf t.key
  let d := decipher h msg s
  let tree := bgsTree d
  let pairs := bgsChecks h sk d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  obtain ⟨_, _, _, hU0, hU, h0, hHi, h5, hLo, hL, _⟩ :=
    accepted_fields h t.key msg s accept bounded verification
  obtain ⟨hv, accepted, x, y, z', cur, path⟩ := verification_path h t.key msg s accept
  have matched (p : Query × Query) (mem : p ∈ pairs) :
      ∃ f, decode p.1 = some f ∧ f.Matches t.low := by
    obtain ⟨f, fc, actual, canon, _, hit⟩ := bgs_pairs t words d s p mem
    have equal := honest_bgs_pairs h sk d s hU0 hU h0 hHi h5 hLo hL p mem
    have same : f = fc := Option.some.inj (actual.symm.trans (by rwa [equal]))
    exact ⟨f, actual, same.symm ▸ hit⟩
  have read (p : Query × Query) (mem : p ∈ pairs) : p.1 ∈ observedTrace z :=
    reads ((verifier_reads hv accepted x y z' cur path).bgs p mem)
  have guard (p : Query × Query) (mem : p ∈ pairs)
      (ri ow lf step : Nat) (node : NodeC)
      (hguard : ri = 5 ∨ ri = 11) (owner : ow < 256) (leaf : lf < 16)
      (cap : step ≤ rowCap ri (rowDepth ri)) (use : GuardUse tree ri ow lf step node p.1) :
      BgsAllowed (signingHistory (plantedTargets t.low) tape) (guardAt ri ow lf step tree) := by
    obtain ⟨f, decoded, known⟩ := matched p mem
    have hri : ri < 12 := by rcases hguard with rfl | rfl <;> decide
    have queried : p.1 ∈ z.1.1.coverage.value.1.2.trace := read p mem
    have exposed := guard_use_visible t (s := z.1.1.coverage.value.1.2) readAudit
      (q := p.1) queried (f := f) decoded known ri ow lf step tree node hguard owner leaf cap use
    exact tape_bgs_allowed (plantedTargets t.low) tape sites exposed (bounded_guard_input ri ow lf step tree hri cap)
      (by have header := guard_header ri ow lf step tree
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header ⊢
          tauto)
  have edge (p : Query × Query) (mem : p ∈ pairs)
      (ri ow dep idx step : Nat) (node : NodeC)
      (round : ri < 12) (owner : ow < 256) (depth : dep < rowDepth ri)
      (index : idx < 2 ^ (dep + 1)) (cap : step ≤ rowCap ri dep)
      (use : EdgeUse tree ri ow dep idx step node p.1) :
      BgsAllowed (signingHistory (plantedTargets t.low) tape) (edgeAt ri ow dep idx step tree) := by
    obtain ⟨f, decoded, known⟩ := matched p mem
    have queried : p.1 ∈ z.1.1.coverage.value.1.2.trace := read p mem
    have exposed := edge_use_visible t (s := z.1.1.coverage.value.1.2) readAudit
      (q := p.1) queried (f := f) decoded known ri ow dep idx step tree node round owner depth index cap use
    exact tape_bgs_allowed (plantedTargets t.low) tape sites exposed (bounded_edge_input ri ow dep idx step tree round depth index cap)
      (by have header := edge_header ri ow dep idx step tree
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at header ⊢
          tauto)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p mem; dsimp only; intro use
    let step := capListG 4 - rgDigit d.rkG5 ⟨4, by decide⟩
    have le : step ≤ capListG 4 := Nat.sub_le _ _
    exact bgsAllowed_guard5 (signingHistory (plantedTargets t.low) tape) d step (le.trans (by decide))
      (guard p mem 5 (bgsOwner d ⟨5, by decide⟩).addr (d.edges11 ⟨5, by decide⟩).val step _
        (Or.inl rfl) (bgsOwner d ⟨5, by decide⟩).addr_lt (d.edges11 ⟨5, by decide⟩).isLt le use)
  · intro dep p mem; dsimp only; intro use
    let step := capListG dep.val - rgDigit d.rkG5 ⟨dep.val, by omega⟩
    have hcap := rowCap_le_12 5 dep.val
    have le : step ≤ rowCap 5 dep.val := Nat.sub_le _ _
    have hidx : ((d.edges11 ⟨5, by decide⟩).val / 2 ^ (3 - dep.val)) ^^^ 1 < 2 ^ (dep.val + 1) := by
      have hs := sibling_lt_pow (d.edges11 ⟨5, by decide⟩).isLt (show 3 - dep.val < 4 by omega)
      simpa only [show 4 - (3 - dep.val) = dep.val + 1 by omega] using hs
    exact bgsAllowed_edge5 (signingHistory (plantedTargets t.low) tape) d dep step (by omega)
      (edge p mem 5 (bgsOwner d ⟨5, by decide⟩).addr dep.val _ step _
        (by decide) (bgsOwner d ⟨5, by decide⟩).addr_lt dep.isLt hidx le use)
  · intro p mem; dsimp only; intro use
    let step := capListL 3 - rlDigit d.rkL ⟨3, by decide⟩
    have le : step ≤ capListL 3 := Nat.sub_le _ _
    exact bgsAllowed_guard11 (signingHistory (plantedTargets t.low) tape) d step (le.trans (by decide))
      (guard p mem 11 (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val step _
        (Or.inr rfl) (bgsOwner d ⟨11, by decide⟩).addr_lt (d.edge11.isLt.trans (by decide)) le use)
  · intro dep p mem; dsimp only; intro use
    let step := capListL dep.val - rlDigit d.rkL ⟨dep.val, by omega⟩
    have hcap := rowCap_le_12 11 dep.val
    have le : step ≤ rowCap 11 dep.val := Nat.sub_le _ _
    have hidx : (d.edge11.val / 2 ^ (2 - dep.val)) ^^^ 1 < 2 ^ (dep.val + 1) := by
      have hs := sibling_lt_pow d.edge11.isLt (show 2 - dep.val < 3 by omega)
      simpa only [show 3 - (2 - dep.val) = dep.val + 1 by omega] using hs
    exact bgsAllowed_edge11 (signingHistory (plantedTargets t.low) tape) d dep step (by omega)
      (edge p mem 11 (bgsOwner d ⟨11, by decide⟩).addr dep.val _ step _
        (by decide) (bgsOwner d ⟨11, by decide⟩).addr_lt dep.isLt hidx le use)
  · intro r hr5 dep p mem; dsimp only; intro use
    let step := rowCap r.val dep.val - bgsWordGL d r hr5 dep
    have hD : rowDepth r.val = 4 := by unfold rowDepth; rw [if_neg (by have := r.isLt; omega)]
    have hcap := rowCap_le_12 r.val dep.val
    have le : step ≤ rowCap r.val dep.val := Nat.sub_le _ _
    have hidx : ((d.edges11 r).val / 2 ^ (3 - dep.val)) ^^^ 1 < 2 ^ (dep.val + 1) := by
      have hs := sibling_lt_pow (d.edges11 r).isLt (show 3 - dep.val < 4 by omega)
      simpa only [show 4 - (3 - dep.val) = dep.val + 1 by omega] using hs
    exact bgsAllowed_edgeGL (signingHistory (plantedTargets t.low) tape) d r hr5 dep step (by omega)
      (edge p mem r.val (bgsOwner d ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr dep.val _ step _
        (r.isLt.trans (by decide)) (bgsOwner d ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr_lt
        (by rw [hD]; exact dep.isLt) hidx le use)

/-! ### Part 6: `terminal_audit` & Top-Level `f5_security` -/

attribute [local irreducible] tapeObserve observedWithKey in
private theorem terminal_audit (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat)
    (_enough : KEYGEN_CALLS ≤ Q) (_small : Q < 2 ^ 127) :
    TerminalAudit layout image a Q := by
  intro z t tape f _ key low _ table drawn online _ run frames coherent
    noKey noAdvance noBinding noWots _ h sig accept reads _
  let out := gameView (advanceView ([], false) z.1.1)
  have clear : ¬ MonitorHit t out.2 := by
    rintro (secret | advanced | bad)
    · apply noKey
      change ∃ q ∈ observedTrace z, Security.SecretRequest t.key q at secret
      rwa [key] at secret
    · exact noAdvance advanced
    · exact noBinding bad
  obtain ⟨words, replay⟩ := plantedHash_of_run layout image a Q t table out run clear
  change plantedHash t words = h at replay
  rw [← replay] at accept reads ⊢
  have exposed := observeGame_tapeSites t.low t.high a Q tape (SecAdvance.sample_length drawn) z.1.1 online
  have readAudit := fixedGame_reads t a Q out run clear
  have grinds := fixedGame_grindSites t a Q out run clear
  have bounded : CtrInBounds sig := WireCodec.decode_ctr f.signature
  have verification := final_verification_audit z t words replay low frames coherent noWots readAudit grinds
    f.message sig bounded accept reads
  have targets := tapeObserve_targets _ _ _ z.1.1 online
  have honestTargets := signingTargets_planted t.queries t.all t.key t.seeds t.rows words
  exact ⟨targets.trans honestTargets.symm, verification, final_bgs_audit z t words tape f.message sig readAudit exposed accept bounded
    verification reads⟩

/-- Unconditional `F139_2846` (`S = 2,846 B`, Pure-Additive Fermat-5, guardless/1-guard 12-round BGS,
    4-layer power-of-2 XMSS+C carry, 129-bit folded salt-walk) strong unforgeability theorem,
    parameterized only by the RV64IM layout, images, and machine refinement hypotheses
    (`F5OutputRefines`, `F5CallsLowerBound`). The 12-round occupancy bound
    `SecCoverage.f5_coverageBound` is discharged unconditionally. -/
theorem f5_security (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image) :
    (f5Sub layout image).Security :=
  security_of_terminal_audit layout image SecCoverage.f5_coverageBound href hcalls
    (terminal_audit layout image)

end ShrincsGolfCandidate.F139_2846.SecFinish
