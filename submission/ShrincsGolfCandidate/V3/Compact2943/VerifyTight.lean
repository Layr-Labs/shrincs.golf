import ShrincsGolfCandidate.V3.VerifyRun
import ShrincsGolfCandidate.V3.Compact2943.VerifyFirst
namespace ShrincsGolfCandidate.V3.Compact2943.VerifyTight
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyInput VerifyBgs VerifyHt VerifyUnrank VerifyRun
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
private abbrev image := Images.verifyImage
open private acceptRoot wots_addr_bound auth_addr_bound lowNode_frame loaded_pk put_top_auth put_ht_wots put_ht_auth put_round_guard put_round_edge round_flag_guard round_flag_edge ht_flag word_address verifyOn_bound from ShrincsGolfCandidate.V3.VerifyRun

theorem hmsg_afterLui (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    let q := reqHMsg (decodeSig sig).ctrFts.toNat (decodeSig sig).rand msg
    let s := loaded msg pk sig
    let t := messageRequest.res.toState s
    Trace image answer 0 (VerifyFirst.afterLui s) 63 192 1 1 (writeHash t (answer 0 q)) := by
  intro q s t
  have p : Steps image s 63 63 t := path_steps messageRequest trivial (init_entry s (loaded_pc msg pk sig))
  have post := VerifyFirst.suffix (loaded_pc msg pk sig) p
  exact Trace.ordinary post
    (Trace.oneHash (path_ecall messageRequest trivial rfl) (loaded_x5 msg pk sig)
      (hashArguments_digest _ rfl rfl rfl) (message_packet msg pk sig) (by change 0 < 6; decide))

theorem verify_fromLui (answer : Tape) (msg : Message) (pk : PublicKey) (bytes : Bytes 2944) :
    let out := verifyOn answer msg pk (decodeSig bytes)
    ∃ k c t, k < 150000 ∧ c + 1 ≤ 542000 ∧
      Trace image answer 0 (VerifyFirst.afterLui (loaded msg pk bytes)) k c out.comps out.calls t ∧ VerifyEnd t out.accepted := by
  intro out
  let sig := decodeSig bytes
  let q := reqHMsg sig.ctrFts.toNat sig.rand msg
  let digest := answer 0 q
  let dec := decodeHMsg digest
  let s := loaded msg pk bytes
  let call := messageRequest.res.toState s
  let hashed := writeHash call digest
  have initial : Trace image answer 0 (VerifyFirst.afterLui s) 63 192 1 1 hashed := hmsg_afterLui answer msg pk bytes
  obtain ⟨kd, a, kdb, check, pc, memChk, src, dst, acceptedRegs⟩ := hmsg_checks call digest rfl rfl rfl
  have before := initial.trans (Trace.ofSteps check)
  by_cases accept : hmsgAccept digest = true
  · let decoded := unpackDigest.res.toState a
    obtain ⟨decomp, val, ds, dd, keep⟩ := hmsg_decode a digest (pc.trans (if_pos accept)) (acceptedRegs accept) accept (dst.trans rfl)
    have inputFrame : ∀ x : Word, x.toNat < 0x2000 → decoded.getMem x = s.getMem x := by
      intro x hx
      rw [keep x (Or.inl (by omega)), memChk]
      rw [writeHash_frame_outside call digest x 0x2220 rfl (by decide)
        (Or.inl (by change x.toNat < 0x2220; omega))]
      exact message_input_frame s x hx
    have unpackFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) : decoded.getMem x = call.getMem x := by
      have ne : x ≠ 0x24d0 := by intro h; rw [h] at hx; revert hx; decide
      rw [keep x (Or.inr ⟨by omega, ne⟩), memChk]
      exact writeHash_frame_above call digest x 0x2220 rfl (by change 0x2238 < x.toNat; omega)
    have startRound : RoundsCursor decoded dec 0 (0, 0, 0) :=
      ⟨val.pc, ds.trans (src.trans rfl), dd.trans (dst.trans rfl), val.tree, val.owner, val.roundReg,
        Prod.ext val.childLo val.childHi, val.childTop⟩
    let mask := signatureFtsMask bytes
    have masks := message_masks msg pk bytes
    have sigmem : RoundSigMemory decoded sig mask := by
      refine ⟨(unpackFrame _ (by decide)).trans masks.1, ?_, ?_, round_flag_guard bytes, round_flag_edge bytes⟩
      · intro r
        exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans (put_round_guard msg pk bytes r)
      · intro r j hj
        have lim : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
        exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans (put_round_edge msg pk bytes r j hj)
    obtain ⟨kr, cr, top, krb, crb, bgs, more, bgsKeep⟩ :=
      rounds_run answer 1 dec sig mask startRound val.leaf val.codeword sigmem 8 (by decide)
    have topMem (j : Fin 4) : nodeAt top (BitVec.ofNat 64 (0x90 + 16 * j.val)) = sig.uPath j := by
      have h := j.isLt
      rw [lowNode_frame bgsKeep.input _ (by omega), lowNode_frame inputFrame _ (by omega)]
      exact put_top_auth msg pk bytes j
    obtain ⟨kt, ct, ht, ktb, ctb, topPath, htPc, htSrc, htDst, htLayer, htTree, htRoot, topFrame⟩ :=
      top_run answer 487 dec more sig.uPath topMem
    let rBgs := topOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
      (node129To128 (roundsOn answer 1 dec sig 8)) 4
    have layerFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) :
        ht.getMem x = call.getMem x := by
      have ne (v : Word) (hv : 0x2430 ≤ v.toNat) : x ≠ v := by intro h; rw [h] at hx; omega
      rw [topFrame _ (Or.inr (by omega)), bgsKeep _ (Or.inr (Or.inr (by omega)))
        (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
      exact unpackFrame x hx
    have low (x : Word) (h : x.toNat < 0x2000) : ht.getMem x = s.getMem x :=
      (topFrame x (Or.inl h)).trans ((bgsKeep.input x h).trans (inputFrame x h))
    have hdata : HtData ht sig := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro l
        let x := BitVec.ofNat 64 (0x23e0 + 8 * l.val)
        have hl := l.isLt
        have addr : x.toNat = 0x23e0 + 8 * l.val := word_address _ (by omega)
        change ht.getMem x = _
        rw [layerFrame _ (by rw [addr]; omega)]
        exact message_counters msg pk bytes l
      · intro l j
        rw [lowNode_frame low _ (wots_addr_bound l j)]
        exact put_ht_wots msg pk bytes l j
      · intro l j
        rw [layerFrame _ (by fin_cases l <;> decide)]
        rw [show call.getMem (topAddr l) = signatureWotsMask bytes l from masks.2 l]
        exact ht_flag bytes l j
      · intro l j
        rw [lowNode_frame low _ (auth_addr_bound l j)]
        exact put_ht_auth msg pk bytes l j
    have htHead : HtCursor ht dec.treeIdx.val 0 rBgs := by
      refine ⟨htPc, htSrc, htDst, htLayer, ?_, htRoot⟩
      intro l h
      have eq : l = 0 := Fin.ext h
      subst l
      simpa only [layerShift, pow_zero, Nat.div_one] using htTree
    have htBound : dec.treeIdx.val < 2 ^ 37 := dec.treeIdx.isLt.trans (by decide : HT_TOTAL_TREES < 2 ^ 37)
    obtain ⟨kh, ch, p, khb, chb, htPath, done, keepHt⟩ :=
      ht_path answer sig dec.treeIdx.val htBound 4 0 491 (by decide) htHead hdata
    let run := htOn answer sig dec.treeIdx.val 4 0 491 rBgs
    change (match (generalizing := false) run.node with
      | none => p.pc = 0x1afc
      | some root => HtCursor p dec.treeIdx.val 4 root) at done
    have all := (((before.trans (.ofSteps decomp)).trans bgs).trans topPath).trans htPath
    have outEq : out = ⟨acceptRoot run.node pk, 491 + run.calls, 491 + run.comps⟩ := by
      change verifyOn answer msg pk sig = _
      unfold verifyOn
      change (if hmsgAccept digest then _ else _) = _
      rw [if_pos accept]
    rw [outEq]
    cases h : run.node with
    | none =>
      have failPc : p.pc = 0x1afc := by simpa only [h] using done
      obtain ⟨tail, halt, service, code⟩ := halt_reject p failPc
      refine ⟨_, _, _, by omega, by omega, all.trans (.ofSteps tail), ?_⟩
      exact ⟨halt, service, by simpa [h, acceptRoot] using code⟩
    | some root =>
      have st : HtCursor p dec.treeIdx.val 4 root := by simpa only [h] using done
      have pkMem : nodeAt p 0x20 = unpackNode16 pk :=
        (lowNode_frame (fun x hx => (keepHt x (Or.inl hx)).trans (low x hx)) 0x20 (by decide)).trans (loaded_pk msg pk bytes)
      obtain ⟨kf, t, kfb, finish, halt⟩ := final_pk st pk pkMem
      refine ⟨_, _, t, by omega, by omega, all.trans (.ofSteps finish), ?_⟩
      simpa only [h, acceptRoot] using halt
  · have outEq : out = ⟨false, 1, 1⟩ := by
      change verifyOn answer msg pk sig = _
      unfold verifyOn
      change (if hmsgAccept digest then _ else _) = _
      rw [if_neg accept]
    obtain ⟨tail, halt, service, code⟩ := halt_reject a (pc.trans (if_neg accept))
    rw [outEq]
    exact ⟨_, _, _, by omega, by omega, before.trans (.ofSteps tail), ⟨halt, service, code⟩⟩

theorem comps (answer : Tape) (msg : Message) (pk : PublicKey) (s : Spec.Sig) :
    (verifyOn answer msg pk s).comps ≤ 2406 := verifyOn_bound answer msg pk s

/-- The same complete verification transcript runs in both entries. -/
theorem baselineCalls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    Spec.hashCalls h (Images.submission.run .verify (msg,pk,sig)) =
      (verifyOn (fun _ => h) msg pk (decodeSig sig)).calls := by
  obtain ⟨k,c,t,hk,hc,path,done⟩ := VerifyRun.verify_trace (fun _ => h) msg pk sig
  let fuel := CYCLE_LIMIT-k-1
  have tot : fuel+1+k=CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT;omega
  have e := path.evaluate (fuel+1)
  rw [tot,execute_halt fuel done.ecall done.service] at e
  unfold Submission.run
  rw [Spec.hashCalls_bind]
  change Spec.hashCalls h (execute Images.verifyImage CYCLE_LIMIT (loaded msg pk sig)) + _ = _
  rw [e.2]
  simp only [Spec.hashCalls_pure,Nat.add_zero]
end ShrincsGolfCandidate.V3.Compact2943.VerifyTight
