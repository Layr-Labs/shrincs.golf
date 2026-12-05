import ShrincsGolfCandidate.V3.VerifyHypertree
import ShrincsGolfCandidate.V3.VerifyMessageRetry
import ShrincsGolfCandidate.V3.VerifyBgs
import ShrincsGolfCandidate.V3.VerifyHt

namespace ShrincsGolfCandidate.V3.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyInput VerifyBgs VerifyHt VerifyUnrank

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block finalBranch := pathRun {} image 0x1eb4 3 0x19f0 (pin SymState.init .x8 4)
shrincs_block compareLo := symRunAux {} (Images.verifyCode.drop 941) 0x1eb4 4 SymState.init
shrincs_block compareHi := symRunAux {} (Images.verifyCode.drop 945) 0x1ec4 3 (pin SymState.init .x5 0x2000)
shrincs_block acceptHalt := pathRun {} image 0 3 0x1ed0 SymState.init

structure VerifyEnd (s : MachineState) (accepted : Bool) : Prop where
  ecall : fetch image s = some (.base .ECALL)
  service : s.getReg .x5 = 1
  code : s.getReg .x10 = if accepted then 0 else 1

theorem final_pk {s : MachineState} {treeIdx : Nat} {root : Node} (st : HtCursor s treeIdx 4 root)
    (pk : PublicKey) (pub : nodeAt s 0x20 = unpackNode16 pk) :
    ∃ k t, k ≤ 11 ∧ Steps image s k k t ∧ VerifyEnd t (decide (root = unpackNode16 pk)) := by
  let b := finalBranch.res.toState s
  let m := compareLo.res.toState b
  let p := unpackNode16 pk
  have branch : Steps image s 2 2 b := path_steps finalBranch trivial
    (pin_entry (init_entry s st.pc) st.layerReg)
  have read : Steps image b 4 4 m := block_steps compareLo
    (codeAt_drop image 0x1eb4 941 rfl (by decide)) trivial (init_entry b rfl)
  have lo : m.pc = if root.1 = p.1 then 0x1ec4 else 0x1edc := by
    change (if s.getMem 0x2240 != s.getMem 0x20 then (0x1edc : Word) else 0x1ec4) = _
    rw [show s.getMem 0x2240 = root.1 from congrArg Prod.fst st.root,
      show s.getMem 0x20 = p.1 from congrArg Prod.fst pub]
    by_cases h : root.1 = p.1 <;> simp [h]
  by_cases loEq : root.1 = p.1
  · let n := compareHi.res.toState m
    have readHi : Steps image m 3 3 n := block_steps compareHi
      (codeAt_drop image 0x1ec4 945 rfl (by decide)) trivial
      (pin_entry (init_entry m (lo.trans (if_pos loEq))) (show m.getReg .x5 = 0x2000 from rfl))
    have hi : n.pc = if root.2 = p.2 then 0x1ed0 else 0x1edc := by
      change (if s.getMem 0x2248 != s.getMem 0x28 then (0x1edc : Word) else 0x1ed0) = _
      rw [show s.getMem 0x2248 = root.2 from congrArg Prod.snd st.root,
        show s.getMem 0x28 = p.2 from congrArg Prod.snd pub]
      by_cases h : root.2 = p.2 <;> simp [h]
    have before := (branch.trans read).trans readHi
    by_cases hiEq : root.2 = p.2
    · let t := acceptHalt.res.toState n
      have tail : Steps image n 2 2 t := path_steps acceptHalt trivial (init_entry n (hi.trans (if_pos hiEq)))
      have eq : root = p := Prod.ext loEq hiEq
      refine ⟨11, t, by decide, before.trans tail, ⟨path_ecall acceptHalt trivial rfl, rfl, ?_⟩⟩
      change (0 : Word) = if decide (root = p) then 0 else 1
      simp [eq]
    · have hne : root ≠ p := fun h => hiEq (congrArg Prod.snd h)
      obtain ⟨tail, halt, service, code⟩ := halt_reject n (hi.trans (if_neg hiEq))
      refine ⟨11, _, by decide, before.trans tail, ⟨halt, service, ?_⟩⟩
      rw [code]
      change (1 : Word) = if decide (root = p) then 0 else 1
      simp [hne]
  · have hne : root ≠ p := fun h => loEq (congrArg Prod.fst h)
    obtain ⟨tail, halt, service, code⟩ := halt_reject m (lo.trans (if_neg loEq))
    refine ⟨8, _, by decide, (branch.trans read).trans tail, ⟨halt, service, ?_⟩⟩
    rw [code]
    change (1 : Word) = if decide (root = p) then 0 else 1
    simp [hne]

structure VerifyModel where
  accepted : Bool
  calls : Nat
  comps : Nat

def verifyOn (h : Hash) (msg : Message) (pk : PublicKey) (w : Short) : VerifyModel :=
  if validShort w then
    let sig := decodeSig w
    let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
    match ftsRecCtr h msg sig with
    | none => ⟨false, n, n⟩
    | some c =>
      let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
      let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
      if bgsCanonical dec sig.bgs6 sig.bgs7 then
        let out := htOn h sig dec.treeIdx.val 4 0 (n + 482) root
        ⟨acceptRoot out.node pk, n + 482 + out.calls, n + 482 + out.comps⟩
      else ⟨false, n + 482, n + 482⟩
  else ⟨false, 0, 0⟩

private abbrev longBytes (w : Short) := CounterWire.unpack w (fun _ => 0)

private theorem base_valid (w : Short) (hv : validShort w) : BaseOk (decodeSig w) := by
  refine ⟨decoded_headroom w hv 0, ?_⟩
  intro l
  fin_cases l
  · exact decoded_headroom w hv 1
  · exact decoded_headroom w hv 2
  · exact decoded_headroom w hv 3
  · exact decoded_headroom w hv 4

private theorem loaded_node (msg : Message) (pk : PublicKey) (bytes : Short)
    (off : Nat) (align : off % 8 = 0) (inside : off + 16 ≤ 2912) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + off)) =
      nodeOfPrefix (CounterWire.readLong (longBytes bytes)).1.nodes off := by
  have hpay : (CounterWire.readLong (longBytes bytes)).1 = (CounterWire.readShort bytes).1 := by
    simp only [longBytes, CounterWire.unpack, CounterWire.read_writeLong]
  have hnodes : (CounterWire.readLong (longBytes bytes)).1.nodes = bytes.extractLsb' 0 23296 := by
    rw [hpay]
    simp (discharger := decide) only [CounterWire.readShort, CounterWire.splitAt, CounterWire.extract_inside,
      Nat.zero_add, Nat.reduceAdd]
  rw [hnodes]
  apply Prod.ext
  · change (loaded msg pk bytes).getMem (BitVec.ofNat 64 (0x80 + off)) =
      (bytes.extractLsb' 0 23296).extractLsb' (8 * off) 64
    exact (signature_word msg pk bytes off align (by omega)).trans
      (by simpa only [Nat.zero_add] using (CounterWire.extract_inside bytes 0 23296 (8 * off) 64 (by omega)).symm)
  · change (loaded msg pk bytes).getMem (BitVec.ofNat 64 (0x80 + off) + BitVec.ofNat 64 8) =
      (bytes.extractLsb' 0 23296).extractLsb' (8 * off + 64) 64
    rw [ofNat64_add, Nat.add_assoc]
    have h8 : 8 * (off + 8) = 8 * off + 64 := by omega
    rw [← h8]
    exact (signature_word msg pk bytes (off + 8) (by omega) (by omega)).trans
      (by simpa only [Nat.zero_add] using (CounterWire.extract_inside bytes 0 23296 (8 * (off + 8)) 64 (by omega)).symm)

private theorem loaded_pk (msg : Message) (pk : PublicKey) (bytes : Short) :
    nodeAt (loaded msg pk bytes) 0x20 = unpackNode16 pk :=
  Prod.ext (publicKey_word msg pk bytes 0) (publicKey_word msg pk bytes 1)

private theorem put_top_auth (msg : Message) (pk : PublicKey) (bytes : Short) (j : Fin 4) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x90 + 16 * j.val)) = (decodeSig bytes).uPath j := by
  have hj := j.isLt
  change nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + 16 + 16 * j.val)) = _
  rw [Nat.add_assoc]
  exact loaded_node msg pk bytes _ (by omega) (by omega)

private theorem put_ht_wots (msg : Message) (pk : PublicKey) (bytes : Short)
    (l : Fin 4) (j : Fin (htL l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) =
      ((decodeSig bytes).ht l).wots j := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l ≤ 2912 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  rw [Nat.add_assoc]
  exact (loaded_node msg pk bytes _ (by omega) (by omega)).trans (by fin_cases l <;> rfl)

private theorem put_ht_auth (msg : Message) (pk : PublicKey) (bytes : Short)
    (l : Fin 4) (j : Fin (htH l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (authBase l + 16 * j.val)) =
      ((decodeSig bytes).ht l).auth j := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l + 16 * htH l ≤ 2912 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  unfold authBase
  rw [show 0x80 + htSigOff l + 16 * htL l + 16 * j.val =
    0x80 + (htSigOff l + 16 * htL l + 16 * j.val) by omega]
  exact (loaded_node msg pk bytes (htSigOff l + 16 * htL l + 16 * j.val) (by omega) (by omega)).trans
    (by fin_cases l <;> rfl)

private theorem put_round_guard (msg : Message) (pk : PublicKey) (bytes : Short) (r : Fin 8) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r)) = roundGuardLow (decodeSig bytes) r := by
  have hr := r.isLt
  have h := loaded_node msg pk bytes (80 + 112 * r.val) (by omega) (by omega)
  rw [show roundPtr r = 0x80 + (80 + 112 * r.val) by unfold roundPtr; omega, h]
  unfold roundGuardLow
  by_cases ri : r.val < 7
  · rw [dif_pos ri]; rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r; rfl

private theorem put_round_edge (msg : Message) (pk : PublicKey) (bytes : Short)
    (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1))) =
      roundAuthLow (decodeSig bytes) r j := by
  have hr := r.isLt
  have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
  rw [show roundPtr r + 16 * (j + 1) = 0x80 + (80 + 112 * r.val + 16 + 16 * j) by unfold roundPtr; omega,
    loaded_node msg pk bytes _ (by omega) (by omega)]
  unfold roundAuthLow
  by_cases ri : r.val < 7
  · rw [dif_pos ri, dif_pos jb]; rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rw [dif_pos (show j < 5 from hj)]; rfl

private theorem bgs_hi_extract (bytes : Short) (ri : Fin 8) :
    (shortFtsMask bytes >>> (5 * ri.val)) &&& BitVec.ofNat 64 (if ri.val = 7 then 15 else 31) =
      (roundHiBits (decodeSig bytes) ri).zeroExtend 64 := by
  have hbgs : (CounterWire.readLong (longBytes bytes)).1.bgs = (CounterWire.readShort bytes).1.bgs := by
    simp only [longBytes, CounterWire.unpack, CounterWire.read_writeLong]
  have hsub (i a b : Nat) (h : a = b) (x : BitVec a) : (cast (congrArg BitVec h) x).getLsbD i = x.getLsbD i := by
    subst h; rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shortFtsMask, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth]
  by_cases h7 : ri.val = 7
  · have hri : ri = 7 := Fin.ext h7
    subst hri
    have hcast : (roundHiBits (decodeSig bytes) 7).getLsbD i =
        ((CounterWire.readShort bytes).1.bgs.extractLsb' 35 4).getLsbD i := by
      unfold roundHiBits
      rw [dif_pos (by decide : (7 : Fin 8).val = 7), hsub i 4 (roundCap 7) rfl]
      change ((CounterWire.readLong (longBytes bytes)).1.bgs.extractLsb' 35 4).getLsbD i = _
      rw [hbgs]
    rw [if_pos h7, hcast]
    by_cases hlt : i < 4
    · have hm : (BitVec.ofNat 64 15).getLsbD i = true := by interval_cases i <;> decide
      have h35 : 5 * (7 : Fin 8).val + i = 35 + i := by rfl
      rw [hm, h35]
      simp [hlt, hi, BitVec.getLsbD_extractLsb', show 35 + i < 64 by omega, show 35 + i < 39 by omega]
    · have hpow : 16 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega); omega
      have hm : (BitVec.ofNat 64 15).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
        simp [hi]
      rw [hm]
      simp [hlt, hi, BitVec.getLsbD_extractLsb']
  · have hr : ri.val < 7 := by have := ri.isLt; omega
    have hcast : (roundHiBits (decodeSig bytes) ri).getLsbD i =
        ((CounterWire.readShort bytes).1.bgs.extractLsb' (5 * ri.val) 5).getLsbD i := by
      unfold roundHiBits
      rw [dif_neg h7]
      have hcap : roundCap ri = 5 := by simp [roundCap, h7]
      rw [hsub i 5 (roundCap ri) hcap.symm]
      change ((CounterWire.readLong (longBytes bytes)).1.bgs.extractLsb' (5 * ri.val) 5).getLsbD i = _
      rw [hbgs]
    rw [if_neg h7, hcast]
    by_cases hlt : i < 5
    · have hm : (BitVec.ofNat 64 31).getLsbD i = true := by interval_cases i <;> decide
      rw [hm]
      simp [hlt, hi, BitVec.getLsbD_extractLsb', show 5 * ri.val + i < 64 by omega,
        show 5 * ri.val + i < 39 by omega]
    · have hpow : 32 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega); omega
      have hm : (BitVec.ofNat 64 31).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
        simp [hi]
      rw [hm]
      simp [hlt, hi, BitVec.getLsbD_extractLsb']

private theorem wots_hi_eq (bytes : Short) (l : Fin 4) :
    signatureWotsMask bytes l = ((decodeSig bytes).ht l).hi.zeroExtend 64 := by
  have hpay : (CounterWire.readLong (longBytes bytes)).1 = (CounterWire.readShort bytes).1 := by
    simp only [longBytes, CounterWire.unpack, CounterWire.read_writeLong]
  have hw02 : (CounterWire.readLong (longBytes bytes)).1.w02 = (bytes.extractLsb' 23296 64).extractLsb' 22 21 := by
    rw [hpay]
    simp (discharger := decide) only [CounterWire.readShort, CounterWire.splitAt, CounterWire.extract_inside,
      Nat.zero_add, Nat.reduceAdd]
  have hw13 : (CounterWire.readLong (longBytes bytes)).1.w13 = (bytes.extractLsb' 23296 64).extractLsb' 0 22 := by
    rw [hpay]
    simp (discharger := decide) only [CounterWire.readShort, CounterWire.splitAt, CounterWire.extract_inside,
      Nat.zero_add, Nat.reduceAdd]
  fin_cases l
  · change sliceWord (bytes.extractLsb' 23296 64) 22 11 =
      ((CounterWire.readLong (longBytes bytes)).1.w02.extractLsb' 0 11).zeroExtend 64
    rw [hw02, sliceWord, CounterWire.extract_inside _ 22 21 0 11 (by decide)]
  · change sliceWord (bytes.extractLsb' 23296 64) 0 11 =
      ((CounterWire.readLong (longBytes bytes)).1.w13.extractLsb' 0 11).zeroExtend 64
    rw [hw13, sliceWord, CounterWire.extract_inside _ 0 22 0 11 (by decide)]
  · change sliceWord (bytes.extractLsb' 23296 64) 33 10 =
      ((CounterWire.readLong (longBytes bytes)).1.w02.extractLsb' 11 10).zeroExtend 64
    rw [hw02, sliceWord, CounterWire.extract_inside _ 22 21 11 10 (by decide)]
  · change sliceWord (bytes.extractLsb' 23296 64) 11 11 =
      ((CounterWire.readLong (longBytes bytes)).1.w13.extractLsb' 11 11).zeroExtend 64
    rw [hw13, sliceWord, CounterWire.extract_inside _ 0 22 11 11 (by decide)]

private theorem word_address (a : Nat) (h : a < 0x4000) : (BitVec.ofNat 64 a).toNat = a :=
  Nat.mod_eq_of_lt (lt_trans h (by decide))

theorem verify_trace (h : Hash) (msg : Message) (pk : PublicKey) (bytes : Short) :
    let out := verifyOn h msg pk bytes
    ∃ k c t, k < 170000 ∧ c + 1 ≤ 586593 ∧
      Trace image (fun _ => h) 0 (Selective2940Loader.afterWiden (loaded msg pk bytes) bytes) k c out.comps out.calls t ∧
      VerifyEnd t out.accepted := by
  intro out
  let answer : Tape := fun _ => h
  let sig := decodeSig bytes
  let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
  let s := loaded msg pk bytes
  let s0 := Selective2940Loader.afterWiden s bytes
  obtain ⟨km, cm, a, kmb, cmb, before, finished⟩ := VerifyMessageRetry.message_trace h msg pk bytes
  by_cases hv : validShort bytes
  · rw [if_pos hv] at before finished
    change (match ftsRecCtr h msg sig with
      | none => a.pc = 0x1edc
      | some c => ∃ start, StartupState msg pk bytes start ∧
          VerifyMessageRetry.Accepted start (h (reqHMsg c sig.rand msg)) a) at finished
    cases found : ftsRecCtr h msg sig with
    | none =>
      rw [found] at finished
      have pc : a.pc = 0x1edc := finished
      have outEq : out = ⟨false, n, n⟩ := by dsimp only [out, verifyOn]; rw [if_pos hv, found]
      obtain ⟨tail, halt, service, code⟩ := halt_reject a pc
      rw [outEq]
      exact ⟨_, _, _, by omega, by omega, before.trans (.ofSteps tail), ⟨halt, service, code⟩⟩
    | some c =>
      rw [found] at finished
      let digest := h (reqHMsg c sig.rand msg)
      let dec := decodeHMsg digest
      obtain ⟨start, hst, recovered⟩ := finished
      let decoded := unpackDigest.res.toState a
      obtain ⟨kd, cd, kdb, cdb, decomp, val, ds, dd, keep⟩ := hmsg_decode a digest recovered.pc recovered.words recovered.passed
      have inputFrame : ∀ x : Word, x.toNat < 0x2000 → decoded.getMem x = s.getMem x := by
        intro x hx
        exact (keep x (Or.inl (by omega))).trans ((recovered.preserves x (Or.inl hx)).trans (hst.lowMem x hx))
      have unpackFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) : decoded.getMem x = start.getMem x := by
        have ne0 : x ≠ 0x24d0 := by intro e; rw [e] at hx; revert hx; decide
        have ne1 : x ≠ 0x2450 := by intro e; rw [e] at hx; revert hx; decide
        exact (keep x (Or.inr ⟨by omega, ne0, ne1⟩)).trans (recovered.preserves x (Or.inr hx))
      have startRound : RoundsCursor decoded dec sig 0 (0, 0, 0) :=
        ⟨val.pc, ds.trans recovered.src, dd.trans recovered.dst, val.tree, val.owner, val.roundReg,
          Prod.ext val.childLo val.childHi, val.childTop, by
            rw [val.bgsBad]; constructor <;> intro _ <;> [intro j hj; rfl]; omega⟩
      let mask := shortFtsMask bytes
      have sigmem : RoundSigMemory decoded sig mask := by
        refine ⟨(unpackFrame _ (by decide)).trans hst.ftsMask, ?_, ?_, bgs_hi_extract bytes⟩
        · intro r
          exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans
            (put_round_guard msg pk bytes r)
        · intro r j hj
          have lim : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
          exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans
            (put_round_edge msg pk bytes r j hj)
      obtain ⟨kr, cr, top, krb, crb, bgs, more, bgsKeep⟩ :=
        rounds_run answer n dec sig mask startRound val.leaf val.codeword sigmem 8 (by decide)
      have topMem (j : Fin 4) : nodeAt top (BitVec.ofNat 64 (0x90 + 16 * j.val)) = sig.uPath j := by
        have h := j.isLt
        rw [lowNode_frame bgsKeep.input _ (by omega), lowNode_frame inputFrame _ (by omega)]
        exact put_top_auth msg pk bytes j
      obtain ⟨kt, ct, ht, ktb, ctb, topPath, topRes⟩ :=
        top_run answer (n + 478) dec sig more sig.uPath topMem
      have ready := (before.trans (.ofSteps decomp)).costs rfl rfl (Nat.add_zero n) (Nat.add_zero n)
      rw [show roundsCalls 8 = 478 by decide] at bgs
      have bgs0 : Trace image answer (0 + n) decoded kr cr 478 478 top := by
        simpa only [Nat.zero_add] using bgs
      have top0 : Trace image answer (0 + (n + 478)) top kt ct 4 4 ht := by
        simpa only [Nat.zero_add] using topPath
      have up := ((ready.trans bgs0).trans top0).costs rfl rfl
        (show n + 478 + 4 = n + 482 by omega) (show n + 478 + 4 = n + 482 by omega)
      by_cases hcan : bgsCanonical dec sig.bgs6 sig.bgs7 = true
      · rw [if_pos hcan] at topRes
        obtain ⟨htPc, htSrc, htDst, htLayer, htTree, htRoot, topFrame⟩ := topRes
        let rBgs := topOn answer (n + 478) (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
          (node129To128 (roundsOn answer n dec sig 8)) 4
        have layerFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) :
            ht.getMem x = start.getMem x := by
          have ne (v : Word) (hv : 0x2430 ≤ v.toNat) : x ≠ v := by intro h'; rw [h'] at hx; omega
          rw [topFrame _ (Or.inr (by omega)), bgsKeep _ (Or.inr (Or.inr (by omega)))
            (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
            (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
          exact unpackFrame x hx
        have low (x : Word) (hx : x.toNat < 0x2000) : ht.getMem x = s.getMem x :=
          (topFrame x (Or.inl hx)).trans ((bgsKeep.input x hx).trans (inputFrame x hx))
        have hdata : HtData ht sig := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro l
            let x := BitVec.ofNat 64 (0x23e0 + 8 * l.val)
            have hl := l.isLt
            have addr : x.toNat = 0x23e0 + 8 * l.val := word_address _ (by omega)
            change ht.getMem x = _
            rw [layerFrame _ (by rw [addr]; omega)]
            exact hst.counters l
          · intro l j
            rw [lowNode_frame low _ (wots_addr_bound l j)]
            exact put_ht_wots msg pk bytes l j
          · intro l
            rw [layerFrame _ (by fin_cases l <;> decide)]
            exact (hst.wotsMask l).trans (wots_hi_eq bytes l)
          · intro l j
            rw [lowNode_frame low _ (auth_addr_bound l j)]
            exact put_ht_auth msg pk bytes l j
        have htHead : HtCursor ht dec.treeIdx.val 0 rBgs := by
          refine ⟨htPc, htSrc, htDst, htLayer, ?_, htRoot⟩
          intro l h'
          have eq : l = 0 := Fin.ext h'
          subst l
          simpa only [layerShift, pow_zero, Nat.div_one] using htTree
        have htBound : dec.treeIdx.val < 2 ^ 37 := dec.treeIdx.isLt.trans (by decide : HT_TOTAL_TREES < 2 ^ 37)
        obtain ⟨kh, ch, p, khb, chb, htPath, done, keepHt⟩ :=
          ht_path h sig dec.treeIdx.val htBound (base_valid bytes hv) 4 0 (n + 482) (by decide) htHead hdata
        let run := htOn h sig dec.treeIdx.val 4 0 (n + 482) rBgs
        change (match (generalizing := false) run.node with
          | none => p.pc = 0x1edc
          | some root => HtCursor p dec.treeIdx.val 4 root) at done
        have ht0 : Trace image answer (0 + (n + 482)) ht kh ch run.comps run.calls p := by
          simpa only [Nat.zero_add] using htPath
        have all := up.trans ht0
        have rootEq : rBgs = bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7 := by
          dsimp only [rBgs, answer]
          rw [roundsOn_const, topOn_const]
          rfl
        have outEq : out = ⟨acceptRoot run.node pk, n + 482 + run.calls, n + 482 + run.comps⟩ := by
          change verifyOn h msg pk bytes = _
          unfold verifyOn
          rw [if_pos hv]
          dsimp only
          change (match ftsRecCtr h msg sig with | none => _ | some c => _) = _
          rw [found]
          dsimp only
          change (if bgsCanonical dec sig.bgs6 sig.bgs7 = true then _ else _) = _
          rw [if_pos hcan]
          rw [← rootEq]
        rw [outEq]
        cases hnode : run.node with
        | none =>
          have failPc : p.pc = 0x1edc := by simpa only [hnode] using done
          obtain ⟨tail, halt, service, code⟩ := halt_reject p failPc
          refine ⟨_, _, _, by omega, by omega, all.trans (.ofSteps tail), ?_⟩
          exact ⟨halt, service, by simpa [hnode, acceptRoot] using code⟩
        | some root =>
          have st : HtCursor p dec.treeIdx.val 4 root := by simpa only [hnode] using done
          have pkMem : nodeAt p 0x20 = unpackNode16 pk :=
            (lowNode_frame (fun x hx => (keepHt x (Or.inl hx)).trans (low x hx)) 0x20 (by decide)).trans
              (loaded_pk msg pk bytes)
          obtain ⟨kf, t, kfb, finish, halt⟩ := final_pk st pk pkMem
          refine ⟨_, _, t, by omega, by omega, all.trans (.ofSteps finish), ?_⟩
          simpa only [hnode, acceptRoot] using halt
      · rw [if_neg hcan] at topRes
        obtain ⟨tail, halt, service, code⟩ := halt_reject ht topRes
        have outEq : out = ⟨false, n + 482, n + 482⟩ := by
          change verifyOn h msg pk bytes = _
          unfold verifyOn
          rw [if_pos hv]
          dsimp only
          change (match ftsRecCtr h msg sig with | none => _ | some c => _) = _
          rw [found]
          dsimp only
          change (if bgsCanonical dec sig.bgs6 sig.bgs7 = true then _ else _) = _
          rw [if_neg hcan]
        rw [outEq]
        exact ⟨_, _, _, by omega, by omega, up.trans (.ofSteps tail), ⟨halt, service, code⟩⟩
  · rw [if_neg hv] at before finished
    obtain ⟨tail, halt, service, code⟩ := halt_reject a finished
    have outEq : out = ⟨false, 0, 0⟩ := by dsimp only [out, verifyOn]; rw [if_neg hv]
    rw [outEq]
    exact ⟨_, _, _, by omega, by omega, before.trans (.ofSteps tail), ⟨halt, service, code⟩⟩

theorem verifyOn_bound (h : Hash) (msg : Message) (pk : PublicKey) (w : Short) :
    (verifyOn h msg pk w).comps ≤ 2405 := by
  unfold verifyOn
  by_cases hv : validShort w
  · rw [if_pos hv]
    let sig := decodeSig w
    let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
    have cap : n ≤ 10 := RetryTrace.steps_le _ kFts _
    cases hfound : ftsRecCtr h msg (decodeSig w) with
    | none =>
      dsimp only
      rw [hfound]
      exact cap.trans (by decide : 10 ≤ 2405)
    | some c =>
      dsimp only
      rw [hfound]
      dsimp only
      let d := decodeHMsg (h (reqHMsg c (decodeSig w).rand msg))
      let r := bgsVerifyF h d (decodeSig w).uPath (decodeSig w).bgs6 (decodeSig w).bgs7
      by_cases hcan : bgsCanonical d (decodeSig w).bgs6 (decodeSig w).bgs7 = true
      · rw [if_pos hcan]
        change n + 482 + (htOn h (decodeSig w) d.treeIdx.val 4 0 (n + 482) r).comps ≤ 2405
        have ub := htOn_compressions h (decodeSig w) d.treeIdx 4 0 (n + 482) r
        change (htOn h (decodeSig w) d.treeIdx.val 4 0 (n + 482) r).comps ≤ 1913 at ub
        omega
      · rw [if_neg hcan]
        change n + 482 ≤ 2405
        omega
  · rw [if_neg hv]; decide

end ShrincsGolfCandidate.V3.VerifyRun
