import ShrincsGolfCandidate.V3.VerifyRun
import ShrincsGolfCandidate.V3.Compact2942.VerifyFirst
import ShrincsGolfCandidate.V3.Compact2942.VerifyHt2942

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyTight2942
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyInput VerifyBgs VerifyHt VerifyUnrank VerifyRun VerifyHt2942

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := VerifyImage.image

open private acceptRoot next_shift nextLayer_cursor wots_addr_bound auth_addr_bound lowNode_frame loaded_pk put_top_auth put_ht_wots put_ht_auth put_round_guard put_round_edge round_flag_guard round_flag_edge ht_flag word_address from ShrincsGolfCandidate.V3.VerifyRun

structure HtDataFrom (s : MachineState) (sig : Sig) (j : Nat) : Prop where
  ctr : ∀ l : Fin 4, j ≤ l.val → s.getMem (ctrAddr l) = BitVec.ofNat 64 (sig.ht l).ctr.toNat
  wots : ∀ (l : Fin 4) (k : Fin (htL l)),
    nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * k.val)) = node129To128 ((sig.ht l).wots k)
  tops : ∀ (l : Fin 4) (k : Fin (htL l)),
    (s.getMem (topAddr l) >>> k.val) &&& 1 = topBit64 ((sig.ht l).wots k).2.2
  auth : ∀ (l : Fin 4) (k : Fin (htH l)),
    nodeAt s (BitVec.ofNat 64 (authBase l + 16 * k.val)) = (sig.ht l).auth k

private theorem HtDataFrom.advance {s t : MachineState} {sig : Sig} {j : Nat} {l0 : Fin 4}
    (hl0 : l0.val = j) (data : HtDataFrom s sig j) (mem : HtFrame2942 l0 s t) :
    HtDataFrom t sig (j + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    have hne : ctrAddr l ≠ ctrAddr l0 := by
      intro eq; have h1 := congrArg BitVec.toNat eq
      fin_cases l <;> fin_cases l0 <;> simp [ctrAddr] at h1 hl hl0 <;> omega
    rw [mem _ (by fin_cases l <;> decide) hne]
    exact data.ctr l (by omega)
  · intro l k
    have low : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a := fun a ha =>
      mem a (Or.inl ha) (by intro eq; rw [eq] at ha; fin_cases l0 <;> revert ha <;> decide)
    rw [lowNode_frame low _ (wots_addr_bound l k)]
    exact data.wots l k
  · intro l k
    rw [mem _ (by fin_cases l <;> decide) (by fin_cases l <;> fin_cases l0 <;> decide)]
    exact data.tops l k
  · intro l k
    have low : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a := fun a ha =>
      mem a (Or.inl ha) (by intro eq; rw [eq] at ha; fin_cases l0 <;> revert ha <;> decide)
    rw [lowNode_frame low _ (auth_addr_bound l k)]
    exact data.auth l k

structure HtResult2942 where
  node : Option (List Nat × Node)
  calls : Nat
  comps : Nat

def htOn2942 (answer : Tape) (sig : Sig) (treeIdx : Nat) :
    (fuel j i : Nat) → Node → HtResult2942
  | 0, _, _, cur => ⟨some ([], cur), 0, 0⟩
  | fuel + 1, j, i, cur =>
    if hj : j < 4 then
      let l : Fin 4 := ⟨j, hj⟩
      let out := layerOn2942 answer i treeIdx l (sig.ht l) cur
      match out.node with
      | none => ⟨none, out.calls, out.comps⟩
      | some (off, mid) =>
        let tail := htOn2942 answer sig treeIdx fuel (j + 1) (i + out.calls) mid
        ⟨tail.node.map (fun p => (off :: p.1, p.2)), out.calls + tail.calls, out.comps + tail.comps⟩
    else ⟨some ([], cur), 0, 0⟩

private def htCap2942 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, j =>
    if hj : j < 4 then acceptedCalls ⟨j, hj⟩ + 5 + wotsMaxOff ⟨j, hj⟩ + htCap2942 n (j + 1) else 0

theorem htOn2942_comps (answer : Tape) (sig : Sig) (treeIdx : Fin HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : Node) : (htOn2942 answer sig treeIdx.val fuel j i cur).comps ≤ htCap2942 fuel j := by
  induction fuel generalizing j i cur with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [htOn2942, htCap2942]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      let l : Fin 4 := ⟨j, hj⟩
      have cap := layerOn2942_comps answer i treeIdx l (sig.ht l) cur
      split
      · exact cap.trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add cap (ih _ _ _)
    · rw [dif_neg hj, dif_neg hj]

theorem ht_path_2942 (answer : Tape) (sig : Sig) (treeIdx : Nat) (ht : treeIdx < 2 ^ 37)
    (hdiv : ∀ l : Fin 4, (sig.ht l).ctr.toNat % wotsDiv l = 0)
    (fuel j i : Nat) (hn : j + fuel = 4) {s : MachineState} {cur : Node}
    (st : HtCursor s treeIdx j cur) (data : HtDataFrom s sig j) :
    let out := htOn2942 answer sig treeIdx fuel j i cur
    ∃ k c t, k ≤ 25000 * fuel ∧ c ≤ 109000 * fuel ∧ Trace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1f60 | some (_, root) => HtCursor t treeIdx 4 root) ∧
      ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a := by
  intro out
  induction fuel generalizing j i s cur with
  | zero =>
    have h : j = 4 := by omega
    subst j
    exact ⟨0, 0, s, by decide, by decide, .empty _ _, st, fun _ _ => rfl⟩
  | succ fuel ih =>
    let l : Fin 4 := ⟨j, by omega⟩
    let layer := layerOn2942 answer i treeIdx l (sig.ht l) cur
    have first : LayerHead s l treeIdx (sig.ht l).ctr.toNat cur :=
      ⟨st.pc, st.src, st.dst, st.layerReg, st.treeReg l rfl, data.ctr l le_rfl, st.root⟩
    obtain ⟨k, c, u, kb, cb, path, next, frame⟩ :=
      layer_run_2942 answer i (sig.ht l) first ht (hdiv l) (data.wots l) (data.tops l) (data.auth l)
    have lowFrame : ∀ a : Word, a.toNat < 0x2000 → u.getMem a = s.getMem a := fun a ha =>
      frame a (Or.inl ha) (by
        intro eq; rw [eq] at ha
        have hctr : (ctrAddr l).toNat = 0x23e0 + 8 * j := by
          unfold ctrAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)
    have hOut : out = match (generalizing := false) layer.node with
        | none => ⟨none, layer.calls, layer.comps⟩
        | some (off, root) =>
          let tail := htOn2942 answer sig treeIdx fuel (j + 1) (i + layer.calls) root
          ⟨tail.node.map (fun p => (off :: p.1, p.2)), layer.calls + tail.calls, layer.comps + tail.comps⟩ := by
      change htOn2942 answer sig treeIdx (fuel + 1) j i cur = _
      rw [htOn2942, dif_pos l.isLt]
    change Trace image answer i s k c layer.comps layer.calls u at path
    change (match (generalizing := false) layer.node with
      | none => u.pc = 0x1f60
      | some (_, r) => NextLayer u l treeIdx r) at next
    cases hLayer : layer.node with
    | none =>
      simp only [hOut, hLayer]
      exact ⟨k, c, u, by omega, by omega, by simpa only [hLayer] using path,
        by simpa only [hLayer] using next, lowFrame⟩
    | some p =>
      rcases p with ⟨off, root⟩
      have nextHead : HtCursor u treeIdx (j + 1) root :=
        nextLayer_cursor (by simpa only [hLayer] using next)
      obtain ⟨kr, cr, t, krb, crb, rest, done, more⟩ :=
        ih (j + 1) (i + layer.calls) (by omega) nextHead (data.advance rfl frame)
      simp only [hOut, hLayer]
      refine ⟨kr + k, c + cr, t, by omega, by omega, by simpa only [hLayer] using path.trans rest,
        ?_, fun a ha => (more a ha).trans (lowFrame a ha)⟩
      cases ht2 : (htOn2942 answer sig treeIdx fuel (j + 1) (i + layer.calls) root).node with
      | none => simpa only [ht2, Option.map_none] using done
      | some q => simpa only [ht2, Option.map_some] using done

structure VerifyModel2942 where
  accepted : Bool
  calls : Nat
  comps : Nat

def verifyOn2942 (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) : VerifyModel2942 :=
  let digest := answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if hmsgAccept digest then
    let dec := decodeHMsg digest
    let beforeTop := roundsOn answer 1 dec sig 8
    let rBgs := topOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath (node129To128 beforeTop) 4
    let ht := htOn2942 answer sig dec.treeIdx.val 4 0 491 rBgs
    ⟨acceptRoot (ht.node.map Prod.snd) pk, 491 + ht.calls, 491 + ht.comps⟩
  else ⟨false, 1, 1⟩

theorem comps (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (verifyOn2942 answer msg pk sig).comps ≤ 2406 := by
  let digest := answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)
  let dec := decodeHMsg digest
  let rBgs := topOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
    (node129To128 (roundsOn answer 1 dec sig 8)) 4
  unfold verifyOn2942
  change VerifyModel2942.comps (if hmsgAccept digest then _ else _) ≤ 2406
  by_cases accept : hmsgAccept digest = true
  · rw [if_pos accept]
    change 491 + (htOn2942 answer sig dec.treeIdx.val 4 0 491 rBgs).comps ≤ 2406
    have bound := htOn2942_comps answer sig dec.treeIdx 4 0 491 rBgs
    rw [show htCap2942 4 0 = 1915 by decide] at bound
    omega
  · rw [if_neg accept]; decide

structure VerifyEnd2942 (s : MachineState) (accepted : Bool) : Prop where
  ecall : fetch image s = some (.base .ECALL)
  service : s.getReg .x5 = 1
  code : s.getReg .x10 = if accepted then 0 else 1

private theorem hmsg_afterLui_2942 (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    let q := reqHMsg (decodeSig sig).ctrFts.toNat (decodeSig sig).rand msg
    let s := loaded msg pk sig
    let t := messageRequest.res.toState s
    Trace image answer 0 (VerifyFirst.afterLui s) 76 205 1 1 (writeHash t (answer 0 q)) := by
  intro q s t
  have p : Steps Images.verifyImage s 76 76 t := path_steps messageRequest trivial (init_entry s (loaded_pc msg pk sig))
  have post := VerifyFirst.suffix (loaded_pc msg pk sig) p
  have tr0 : Trace Images.verifyImage answer 0 (VerifyFirst.afterLui s) 76 205 1 1 (writeHash t (answer 0 q)) :=
    Trace.ordinary post (Trace.oneHash (path_ecall messageRequest trivial rfl) rfl
      (hashArguments_digest _ rfl rfl rfl) (message_packet msg pk sig) (by change 0 < 6; decide))
  have endPc : (writeHash t (answer 0 q)).pc = 0x1134 := rfl
  exact (VerifyTransfer.trace_nonreject tr0 (by change (0x1004 : Word) ≠ 0x1000; decide)
    (VerifyTransfer.not_trap_of_pc (by rw [endPc]; decide) (by rw [endPc]; decide) (by rw [endPc]; decide))).1

theorem verify_fromLui_2942 (answer : Tape) (msg : Message) (pk : PublicKey) (bytes : Bytes 2944)
    (hdiv : ∀ l : Fin 4, ((decodeSig bytes).ht l).ctr.toNat % wotsDiv l = 0) :
    let out := verifyOn2942 answer msg pk (decodeSig bytes)
    ∃ k c t, k < 160000 ∧ c + 1 ≤ 558000 ∧
      Trace image answer 0 (VerifyFirst.afterLui (loaded msg pk bytes)) k c out.comps out.calls t ∧
      VerifyEnd2942 t out.accepted := by
  intro out
  let sig := decodeSig bytes
  let q := reqHMsg sig.ctrFts.toNat sig.rand msg
  let digest := answer 0 q
  let dec := decodeHMsg digest
  let s := loaded msg pk bytes
  let call := messageRequest.res.toState s
  let hashed := writeHash call digest
  have initial : Trace image answer 0 (VerifyFirst.afterLui s) 76 205 1 1 hashed :=
    hmsg_afterLui_2942 answer msg pk bytes
  obtain ⟨kd, a, kdb, check0, pc, memChk, src, dst, acceptedRegs⟩ := hmsg_checks call digest rfl rfl
  have check := (VerifyTransfer.steps_noDigits check0 (by change VerifyTransfer.noDigits 0x1134; decide)).1
  have before := initial.trans (Trace.ofSteps check)
  by_cases accept : hmsgAccept digest = true
  · let decoded := unpackDigest.res.toState a
    obtain ⟨decomp0, val, ds, dd, keep⟩ := hmsg_decode a digest (pc.trans (if_pos accept)) (acceptedRegs accept) accept
    have decomp := (VerifyTransfer.steps_noDigits decomp0 (by rw [pc.trans (if_pos accept)]; decide)).1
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
    obtain ⟨kr, cr, top, krb, crb, bgs0, more, bgsKeep⟩ :=
      rounds_run answer 1 dec sig mask startRound val.leaf val.codeword sigmem 8 (by decide)
    have bgs := (VerifyTransfer.trace_nonreject bgs0 (by rw [startRound.pc]; decide)
      (VerifyTransfer.not_trap_of_pc (by rw [more.pc]; decide) (by rw [more.pc]; decide) (by rw [more.pc]; decide))).1
    have topMem (j : Fin 4) : nodeAt top (BitVec.ofNat 64 (0x90 + 16 * j.val)) = sig.uPath j := by
      have h := j.isLt
      rw [lowNode_frame bgsKeep.input _ (by omega), lowNode_frame inputFrame _ (by omega)]
      exact put_top_auth msg pk bytes j
    obtain ⟨kt, ct, ht, ktb, ctb, topPath0, htPc, htSrc, htDst, htLayer, htTree, htRoot, topFrame⟩ :=
      top_run answer 487 dec more sig.uPath topMem
    have topPath := (VerifyTransfer.trace_nonreject topPath0 (by rw [more.pc]; decide)
      (VerifyTransfer.not_trap_of_pc (by rw [htPc]; decide) (by rw [htPc]; decide) (by rw [htPc]; decide))).1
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
    have hdata : HtDataFrom ht sig 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro l _
        let x := ctrAddr l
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
      ht_path_2942 answer sig dec.treeIdx.val htBound hdiv 4 0 491 (by decide) htHead hdata
    let run := htOn2942 answer sig dec.treeIdx.val 4 0 491 rBgs
    change (match (generalizing := false) run.node with
      | none => p.pc = 0x1f60
      | some (_, root) => HtCursor p dec.treeIdx.val 4 root) at done
    have all := (((before.trans (.ofSteps decomp)).trans bgs).trans topPath).trans htPath
    have outEq : out = ⟨acceptRoot (run.node.map Prod.snd) pk, 491 + run.calls, 491 + run.comps⟩ := by
      change verifyOn2942 answer msg pk sig = _
      unfold verifyOn2942
      change (if hmsgAccept digest then _ else _) = _
      rw [if_pos accept]
    rw [outEq]
    cases h : run.node with
    | none =>
      have failPc : p.pc = 0x1f60 := by simpa only [h] using done
      obtain ⟨tail0, halt0, service, code⟩ := halt_reject p failPc
      obtain ⟨tail, endNd⟩ := VerifyTransfer.steps_noDigits tail0 (by rw [failPc]; decide)
      refine ⟨_, _, _, by omega, by omega, all.trans (.ofSteps tail), ?_⟩
      exact ⟨VerifyTransfer.fetch_noDigits endNd halt0, service, by simpa [h, acceptRoot] using code⟩
    | some pair =>
      rcases pair with ⟨offs, root⟩
      have st : HtCursor p dec.treeIdx.val 4 root := by simpa only [h] using done
      have pkMem : nodeAt p 0x20 = unpackNode16 pk :=
        (lowNode_frame (fun x hx => (keepHt x hx).trans (low x hx)) 0x20 (by decide)).trans (loaded_pk msg pk bytes)
      obtain ⟨kf, t, kfb, finish0, halt0⟩ := final_pk st pk pkMem
      obtain ⟨finish, endNd⟩ := VerifyTransfer.steps_noDigits finish0 (by rw [st.pc]; decide)
      refine ⟨_, _, t, by omega, by omega, all.trans (.ofSteps finish), ?_⟩
      exact ⟨VerifyTransfer.fetch_noDigits endNd halt0.ecall, halt0.service, by simpa only [h, Option.map_some, acceptRoot] using halt0.code⟩
  · have outEq : out = ⟨false, 1, 1⟩ := by
      change verifyOn2942 answer msg pk sig = _
      unfold verifyOn2942
      change (if hmsgAccept digest then _ else _) = _
      rw [if_neg accept]
    obtain ⟨tail0, halt0, service, code⟩ := halt_reject a (pc.trans (if_neg accept))
    obtain ⟨tail, endNd⟩ := VerifyTransfer.steps_noDigits tail0 (by rw [pc.trans (if_neg accept)]; decide)
    rw [outEq]
    exact ⟨_, _, _, by omega, by omega, before.trans (.ofSteps tail),
      ⟨VerifyTransfer.fetch_noDigits endNd halt0, service, code⟩⟩

end ShrincsGolfCandidate.V3.Compact2942.VerifyTight2942
#print axioms ShrincsGolfCandidate.V3.Compact2942.VerifyTight2942.verify_fromLui_2942
