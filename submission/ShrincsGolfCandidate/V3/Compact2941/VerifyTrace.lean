import ShrincsGolfCandidate.V3.Compact2941.VerifyHypertree
import ShrincsGolfCandidate.V3.Compact2941.VerifyMessageRetry
import ShrincsGolfCandidate.V3.Compact2941.VerifyBgs
import ShrincsGolfCandidate.V3.Compact2941.VerifyHt

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyInput VerifyBgs VerifyHt VerifyUnrank

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

shrincs_block finalBranch := pathRun {} image 0x1f30 3 0x19b8 (pin SymState.init .x8 4)
shrincs_block compareLo := symRunAux {} (Images.verifyCode.drop 972) 0x1f30 7 SymState.init
shrincs_block compareHi := symRunAux {} (Images.verifyCode.drop 978) 0x1f48 3 (pin (pin SymState.init .x5 0x2240) .x6 32)
shrincs_block acceptHalt := pathRun {} image 0 3 0x1f54 SymState.init

structure VerifyEnd (s : MachineState) (accepted : Bool) : Prop where
  ecall : fetch image s = some (.base .ECALL)
  service : s.getReg .x5 = 1
  code : s.getReg .x10 = if accepted then 0 else 1

theorem final_pk {s : MachineState} {treeIdx : Nat} {root : Node} (st : HtCursor s treeIdx 4 root)
    (pk : PublicKey) (pub : nodeAt s 0x20 = unpackNode16 pk) :
    ∃ k t, k ≤ 13 ∧ Steps image s k k t ∧ VerifyEnd t (decide (root = unpackNode16 pk)) := by
  let b := finalBranch.res.toState s
  let m := compareLo.res.toState b
  let p := unpackNode16 pk
  have branch : Steps image s 2 2 b := path_steps finalBranch trivial
    (pin_entry (init_entry s st.pc) st.layerReg)
  have read : Steps image b 6 6 m := block_steps compareLo
    (codeAt_drop image 0x1f30 972 rfl (by decide)) trivial (init_entry b rfl)
  have lo : m.pc = if root.1 = p.1 then 0x1f48 else 0x1f60 := by
    change (if s.getMem 0x2240 != s.getMem 0x20 then (0x1f60 : Word) else 0x1f48) = _
    rw [show s.getMem 0x2240 = root.1 from congrArg Prod.fst st.root,
      show s.getMem 0x20 = p.1 from congrArg Prod.fst pub]
    by_cases h : root.1 = p.1 <;> simp [h]
  by_cases loEq : root.1 = p.1
  · let n := compareHi.res.toState m
    have readHi : Steps image m 3 3 n := block_steps compareHi
      (codeAt_drop image 0x1f48 978 rfl (by decide)) trivial
      (pin_entry (pin_entry (init_entry m (lo.trans (if_pos loEq))) (show m.getReg .x5 = 0x2240 from rfl))
        (show m.getReg .x6 = 32 from rfl))
    have hi : n.pc = if root.2 = p.2 then 0x1f54 else 0x1f60 := by
      change (if s.getMem 0x2248 != s.getMem 0x28 then (0x1f60 : Word) else 0x1f54) = _
      rw [show s.getMem 0x2248 = root.2 from congrArg Prod.snd st.root,
        show s.getMem 0x28 = p.2 from congrArg Prod.snd pub]
      by_cases h : root.2 = p.2 <;> simp [h]
    have before := (branch.trans read).trans readHi
    by_cases hiEq : root.2 = p.2
    · let t := acceptHalt.res.toState n
      have tail : Steps image n 2 2 t := path_steps acceptHalt trivial (init_entry n (hi.trans (if_pos hiEq)))
      have eq : root = p := Prod.ext loEq hiEq
      refine ⟨13, t, by decide, before.trans tail, ⟨path_ecall acceptHalt trivial rfl, rfl, ?_⟩⟩
      change (0 : Word) = if decide (root = p) then 0 else 1
      simp [eq]
    · have hne : root ≠ p := fun h => hiEq (congrArg Prod.snd h)
      obtain ⟨tail, halt, service, code⟩ := halt_reject n (hi.trans (if_neg hiEq))
      refine ⟨13, _, by decide, before.trans tail, ⟨halt, service, ?_⟩⟩
      rw [code]
      change (1 : Word) = if decide (root = p) then 0 else 1
      simp [hne]
  · have hne : root ≠ p := fun h => loEq (congrArg Prod.fst h)
    obtain ⟨tail, halt, service, code⟩ := halt_reject m (lo.trans (if_neg loEq))
    refine ⟨10, _, by decide, (branch.trans read).trans tail, ⟨halt, service, ?_⟩⟩
    rw [code]
    change (1 : Word) = if decide (root = p) then 0 else 1
    simp [hne]

structure VerifyModel where
  accepted : Bool
  calls : Nat
  comps : Nat

def verifyOn (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) : VerifyModel :=
  let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
  match ftsRecCtr h msg sig with
  | none => ⟨false, n, n⟩
  | some c =>
    let dec := decodeHMsg (h (reqHMsg c sig.rand msg))
    let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    let out := htOn h sig dec.treeIdx.val 4 0 (n+473) root
    ⟨acceptRoot out.node pk, n+473+out.calls, n+473+out.comps⟩

private abbrev longBytes := ShortModel.longBytes
private abbrev Short := Wire.Short

def signatureWotsMask (w : Wire.Long) (l : Fin 4) : Word :=
  if l.val = 0 then sliceWord (w.extractLsb' (8 * 2912) 64) 0 21
  else if l.val = 1 then sliceWord (w.extractLsb' (8 * 2920) 64) 0 22
  else if l.val = 2 then sliceWord (w.extractLsb' (8 * 2912) 64) 21 20
  else sliceWord (w.extractLsb' (8 * 2920) 64) 22 22
def signatureFtsMask (w : Wire.Long) : Word := sliceWord (w.extractLsb' (8 * 2936) 64) 0 55

private theorem loaded_node (msg : Message) (pk : PublicKey) (bytes : Short)
    (off : Nat) (align : off % 8 = 0) (inside : off + 16 ≤ 2912) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + off)) = nodeOfBytes (longBytes bytes) off := by
  apply Prod.ext
  · exact (signature_word msg pk bytes off align (by omega)).trans (ShortModel.low bytes _ 64 (by omega)).symm
  · change (loaded msg pk bytes).getMem (BitVec.ofNat 64 (0x80 + off) + BitVec.ofNat 64 8) = _
    rw [ofNat64_add, Nat.add_assoc]
    exact (signature_word msg pk bytes (off + 8) (by omega) (by omega)).trans (ShortModel.low bytes _ 64 (by omega)).symm

private theorem loaded_pk (msg : Message) (pk : PublicKey) (bytes : Short) :
    nodeAt (loaded msg pk bytes) 0x20 = unpackNode16 pk :=
  Prod.ext (publicKey_word msg pk bytes 0) (publicKey_word msg pk bytes 1)

private theorem put_top_auth (msg : Message) (pk : PublicKey) (bytes : Short) (j : Fin 4) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x90 + 16 * j.val)) = (ShortModel.signature bytes).uPath j := by
  have hj := j.isLt
  change nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + 16 + 16 * j.val)) = _
  rw [Nat.add_assoc]
  exact loaded_node msg pk bytes _ (by omega) (by omega)

private theorem put_ht_wots (msg : Message) (pk : PublicKey) (bytes : Short)
    (l : Fin 4) (j : Fin (htL l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) =
      node129To128 (((ShortModel.signature bytes).ht l).wots j) := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l ≤ 2912 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  rw [Nat.add_assoc]
  exact loaded_node msg pk bytes _ (by omega) (by omega)

private theorem put_ht_auth (msg : Message) (pk : PublicKey) (bytes : Short)
    (l : Fin 4) (j : Fin (htH l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (authBase l + 16 * j.val)) =
      ((ShortModel.signature bytes).ht l).auth j := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l + 16 * htH l ≤ 2912 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  unfold authBase
  rw [show 0x80 + htSigOff l + 16 * htL l + 16 * j.val =
    0x80 + (htSigOff l + 16 * htL l + 16 * j.val) by omega]
  exact loaded_node msg pk bytes (htSigOff l + 16 * htL l + 16 * j.val) (by omega) (by omega)


private theorem sliceWord_bit (w : Word) (k n j : Nat) (hj : j < n) (hn : n ≤ 64) :
    (sliceWord w k n >>> j) &&& 1 = topBit64 ((w.extractLsb' k n).extractLsb' j 1) := by
  change (sliceWord w k n >>> j) &&& BitVec.ofNat 64 (2 ^ 1 - 1) = _
  rw [sliceWord_mask _ j 1 (by decide), sliceWord_ofNat]
  apply congrArg (fun x : BitVec 1 => BitVec.ofNat 64 x.toNat)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq : i = 0 := by omega
  subst i
  simp only [sliceWord, BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
    Nat.add_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show j < 64 by omega, hj]

private theorem put_round_guard (msg : Message) (pk : PublicKey) (bytes : Short) (r : Fin 8) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r)) = node129To128 (roundGuard (ShortModel.signature bytes) r) := by
  have hr := r.isLt
  have h := loaded_node msg pk bytes (80 + 112 * r.val) (by omega) (by omega)
  rw [show roundPtr r = 0x80 + (80 + 112 * r.val) by unfold roundPtr; omega, h]
  unfold roundGuard
  by_cases ri : r.val < 7
  · rw [dif_pos ri]
    rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rfl

private theorem put_round_edge (msg : Message) (pk : PublicKey) (bytes : Short)
    (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1))) =
      node129To128 (roundAuth (ShortModel.signature bytes) r j) := by
  have hr := r.isLt
  have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
  rw [show roundPtr r + 16 * (j + 1) = 0x80 + (80 + 112 * r.val + 16 + 16 * j) by unfold roundPtr; omega,
    loaded_node msg pk bytes _ (by omega) (by omega)]
  unfold roundAuth
  by_cases ri : r.val < 7
  · rw [dif_pos ri, dif_pos jb]
    rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rw [dif_pos (show j < 5 from hj)]
    rfl

private theorem round_flag_guard (bytes : Bytes 2944) (r : Fin 8) :
    flagWord (signatureFtsMask bytes) (7 * r.val) = topBit64 (roundGuard (decodeSig bytes) r).2.2 := by
  have hr := r.isLt
  have h := sliceWord_bit (bytes.extractLsb' (8 * 2936) 64) 0 55 (7 * r.val) (by omega) (by decide)
  change flagWord (signatureFtsMask bytes) _ = _ at h
  rw [h]
  unfold roundGuard
  by_cases ri : r.val < 7
  · rw [dif_pos ri]
    rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rfl

private theorem round_flag_edge (bytes : Bytes 2944) (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    flagWord (signatureFtsMask bytes) (7 * r.val + (j + 1)) = topBit64 (roundAuth (decodeSig bytes) r j).2.2 := by
  have hr := r.isLt
  have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
  have small : 7 * r.val + (j + 1) < 55 := by
    by_cases h : r.val = 7 <;> simp only [bgsDepth, h, if_true, if_false] at hj <;> omega
  have h := sliceWord_bit (bytes.extractLsb' (8 * 2936) 64) 0 55 (7 * r.val + (j + 1)) small (by decide)
  change flagWord (signatureFtsMask bytes) _ = _ at h
  rw [h]
  unfold roundAuth
  by_cases ri : r.val < 7
  · rw [dif_pos ri, dif_pos jb]
    change topBit64 (((bytes.extractLsb' (8 * 2936) 64).extractLsb' 0 55).extractLsb' (7 * r.val + (j + 1)) 1) =
      topBit64 (((bytes.extractLsb' (8 * 2936) 64).extractLsb' 0 55).extractLsb' (7 * r.val + 1 + j) 1)
    rw [Nat.add_comm j 1, Nat.add_assoc]
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rw [dif_pos (show j < 5 from hj)]
    change topBit64 (((bytes.extractLsb' (8 * 2936) 64).extractLsb' 0 55).extractLsb' (49 + (j + 1)) 1) =
      topBit64 (((bytes.extractLsb' (8 * 2936) 64).extractLsb' 0 55).extractLsb' (50 + j) 1)
    rw [show 49 + (j + 1) = 50 + j by omega]

private theorem ht_flag (bytes : Bytes 2944) (l : Fin 4) (j : Fin (htL l)) :
    (signatureWotsMask bytes l >>> j.val) &&& 1 = topBit64 (((decodeSig bytes).ht l).wots j).2.2 := by
  have hj := j.isLt
  fin_cases l
  · exact sliceWord_bit (bytes.extractLsb' (8 * 2912) 64) 0 21 j.val hj (by decide)
  · exact sliceWord_bit (bytes.extractLsb' (8 * 2920) 64) 0 22 j.val hj (by decide)
  · exact sliceWord_bit (bytes.extractLsb' (8 * 2912) 64) 21 20 j.val hj (by decide)
  · exact sliceWord_bit (bytes.extractLsb' (8 * 2920) 64) 22 22 j.val hj (by decide)

private theorem word_address (a : Nat) (h : a < 0x4000) : (BitVec.ofNat 64 a).toNat = a :=
  Nat.mod_eq_of_lt (lt_trans h (by decide))

open private topBgs_slice top02_slice top13_slice nested from ShrincsGolfCandidate.V3.Compact2941.Views

private theorem flags_fts (w : Short) : (Wire.compactView w).bgs.setWidth 64=signatureFtsMask (longBytes w) := by
  change _=((longBytes w).extractLsb' 23488 64 |>.extractLsb' 0 55 |>.setWidth 64)
  rw [← topBgs_slice,ShortModel.baseParts]
  rfl

private theorem flags_wots (w : Short) (l : Fin 4) :
    VerifierPrelude.mask (Wire.compactView w) l = signatureWotsMask (longBytes w) l := by
  have m02 := congrArg Wire.Parts.w02 (ShortModel.baseParts w)
  have m13 := congrArg Wire.Parts.w13 (ShortModel.baseParts w)
  change (Wire.longView (longBytes w)).w02=(Wire.compactView w).w02 at m02
  change (Wire.longView (longBytes w)).w13=(Wire.compactView w).w13 at m13
  rw [top02_slice] at m02
  rw [top13_slice] at m13
  fin_cases l
  · change ((Wire.compactView w).w02.extractLsb' 0 21).setWidth 64=(((longBytes w).extractLsb' 23296 64).extractLsb' 0 21).setWidth 64
    rw [←m02]
    simp (disch:=decide) only [nested,Nat.zero_add,Nat.add_zero] <;> rfl
  · change ((Wire.compactView w).w13.extractLsb' 0 22).setWidth 64=(((longBytes w).extractLsb' 23360 64).extractLsb' 0 22).setWidth 64
    rw [←m13]
    simp (disch:=decide) only [nested,Nat.zero_add,Nat.add_zero] <;> rfl
  · change ((Wire.compactView w).w02.extractLsb' 21 20).setWidth 64=(((longBytes w).extractLsb' 23296 64).extractLsb' 21 20).setWidth 64
    rw [←m02]
    simp (disch:=decide) only [nested,Nat.zero_add,Nat.add_zero] <;> rfl
  · change ((Wire.compactView w).w13.extractLsb' 22 22).setWidth 64=(((longBytes w).extractLsb' 23360 64).extractLsb' 22 22).setWidth 64
    rw [←m13]
    simp (disch:=decide) only [nested,Nat.zero_add,Nat.add_zero] <;> rfl

private theorem trace_valid (h : Hash) (msg : Message) (pk : PublicKey) (bytes : Short)
    (source : MachineState) (room : Wire.usable (Wire.compactView bytes)) (kp cp : Nat) (call : MachineState)
    (kpB : kp≤2320) (cpB : cp≤4250) (pre : Steps image source kp cp call)
    (first : VerifierPrelude.Ready msg pk bytes call) :
    let out := verifyOn h msg pk (ShortModel.signature bytes)
    ∃ k c t, k < 170000 ∧ c + 1 ≤ 587800 ∧
      Trace image (fun _ => h) 0 source k c out.comps out.calls t ∧ VerifyEnd t out.accepted := by
  intro out
  let answer : Tape := fun _ => h
  let sig := ShortModel.signature bytes
  let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
  let s := loaded msg pk bytes
  obtain ⟨km, cm, a, kmb, cmb, trials, finished⟩ := VerifyMessageRetry.message_trace_from h msg pk bytes call first room
  have before := Trace.ordinary pre trials
  change Trace image answer 0 source (km+kp) (cp+cm) n n a at before
  change (match ftsRecCtr h msg sig with
    | none => a.pc = 0x1f60
    | some c => VerifyMessageRetry.Accepted call (h (reqHMsg c sig.rand msg)) a) at finished
  cases found : ftsRecCtr h msg sig with
  | none =>
    have pc : a.pc = 0x1f60 := by simpa only [found] using finished
    have outEq : out = ⟨false, n, n⟩ := by dsimp only [out, verifyOn]; rw [found]
    obtain ⟨tail, halt, service, code⟩ := halt_reject a pc
    rw [outEq]
    exact ⟨_, _, _, by omega, by omega, before.trans (.ofSteps tail), ⟨halt, service, code⟩⟩
  | some c =>
    let digest := h (reqHMsg c sig.rand msg)
    let dec := decodeHMsg digest
    have recovered : VerifyMessageRetry.Accepted call digest a := by simpa only [found] using finished
    let decoded := unpackDigest.res.toState a
    obtain ⟨decomp, val, ds, dd, keep⟩ := hmsg_decode a digest recovered.pc recovered.words recovered.passed
    have inputFrame : ∀ x : Word, x.toNat < 0x2000 → decoded.getMem x = s.getMem x := by
      intro x hx
      exact (keep x (Or.inl (by omega))).trans ((recovered.preserves x (Or.inl hx)).trans (first.low x hx))
    have unpackFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) : decoded.getMem x = call.getMem x := by
      have ne : x ≠ 0x24d0 := by intro e; rw [e] at hx; revert hx; decide
      exact (keep x (Or.inr ⟨by omega, ne⟩)).trans (recovered.preserves x (Or.inr hx))
    have startRound : RoundsCursor decoded dec 0 (0, 0, 0) :=
      ⟨val.pc, ds.trans recovered.src, dd.trans recovered.dst, val.tree, val.owner, val.roundReg,
        Prod.ext val.childLo val.childHi, val.childTop⟩
    let mask := signatureFtsMask (longBytes bytes)
    have sigmem : RoundSigMemory decoded sig mask := by
      refine ⟨(unpackFrame _ (by decide)).trans (first.flags.trans (flags_fts bytes)), ?_, ?_, round_flag_guard (longBytes bytes), round_flag_edge (longBytes bytes)⟩
      · intro r
        exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans (put_round_guard msg pk bytes r)
      · intro r j hj
        have lim : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
        exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans (put_round_edge msg pk bytes r j hj)
    obtain ⟨kr, cr, top, krb, crb, bgs, more, bgsKeep⟩ :=
      rounds_run answer n dec sig mask startRound val.leaf val.codeword sigmem 8 (by decide)
    have topMem (j : Fin 4) : nodeAt top (BitVec.ofNat 64 (0x90 + 16 * j.val)) = sig.uPath j := by
      have h := j.isLt
      rw [lowNode_frame bgsKeep.input _ (by omega), lowNode_frame inputFrame _ (by omega)]
      exact put_top_auth msg pk bytes j
    obtain ⟨kt, ct, ht, ktb, ctb, topPath, htPc, htSrc, htDst, htLayer, htTree, htRoot, topFrame⟩ :=
      top_run answer (n+469) dec more sig.uPath topMem
    let rBgs := topOn answer (n+469) (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
      (node129To128 (roundsOn answer n dec sig 8)) 4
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
        exact first.counters l
      · intro l j
        rw [lowNode_frame low _ (wots_addr_bound l j)]
        exact put_ht_wots msg pk bytes l j
      · intro l j
        rw [layerFrame _ (by fin_cases l <;> decide)]
        rw [show call.getMem (topAddr l) = VerifierPrelude.mask (Wire.compactView bytes) l from first.masks l]
        rw [flags_wots bytes l]
        exact ht_flag (longBytes bytes) l j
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
      ht_path h sig dec.treeIdx.val htBound (ShortModel.headroom bytes room) 4 0 (n+473) (by decide) htHead hdata
    let run := htOn h sig dec.treeIdx.val 4 0 (n+473) rBgs
    change (match (generalizing := false) run.node with
      | none => p.pc = 0x1f60
      | some root => HtCursor p dec.treeIdx.val 4 root) at done
    have ready := (before.trans (Trace.ofSteps decomp)).costs rfl rfl (Nat.add_zero n) (Nat.add_zero n)
    rw [show roundsCalls 8 = 469 by decide] at bgs
    have bgs0 : Trace image answer (0+n) decoded kr cr 469 469 top := by
      simpa only [Nat.zero_add] using bgs
    have top0 : Trace image answer (0+(n+469)) top kt ct 4 4 ht := by
      simpa only [Nat.zero_add] using topPath
    have up := ((ready.trans bgs0).trans top0).costs rfl rfl
      (show n+469+4 = n+473 by omega) (show n+469+4 = n+473 by omega)
    have ht0 : Trace image answer (0+(n+473)) ht kh ch run.comps run.calls p := by
      simpa only [Nat.zero_add] using htPath
    have all := up.trans ht0
    have rootEq : rBgs = bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7 := by
      dsimp only [rBgs, answer]
      rw [roundsOn_const, topOn_const]
      rfl
    have outEq : out = ⟨acceptRoot run.node pk, n+473+run.calls, n+473+run.comps⟩ := by
      change verifyOn h msg pk sig = _
      simp only [verifyOn, found]
      rw [← rootEq]

    rw [outEq]
    cases h : run.node with
    | none =>
      have failPc : p.pc = 0x1f60 := by simpa only [h] using done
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
def model (h : Hash) (m : Message) (pk : PublicKey) (w : Wire.Short) : VerifyModel :=
  if Wire.usable (Wire.compactView w) then verifyOn h m pk (ShortModel.signature w) else ⟨false,0,0⟩

theorem verify_trace (entry : VerifierPrelude.Engine) (h : Hash) (m : Message) (pk : PublicKey) (b : Selective2940.Public) :
    let w:=Selective2940.widen b
    let out := model h m pk w
    ∃ k c t, k < 170000 ∧ c+1 ≤ 587800 ∧
      Trace image (fun _ => h) 0 (initialState SaltImages.submission .verify (m,pk,b)) k c out.comps out.calls t ∧ VerifyEnd t out.accepted := by
  intro w out
  obtain ⟨kp,cp,s,hp,hc,pre,result⟩ := entry m pk b
  change (if Wire.usable (Wire.compactView w) then VerifierPrelude.Ready m pk w s else s.pc=0x1f60) at result
  by_cases ok : Wire.usable (Wire.compactView w)
  · simpa only [out,model,if_pos ok] using trace_valid h m pk w (initialState SaltImages.submission .verify (m,pk,b)) ok kp cp s hp hc pre
      (by simpa only [if_pos ok] using result)
  · have pc : s.pc = 0x1f60 := by simpa only [if_neg ok] using result
    obtain ⟨tail,halt,service,code⟩:=halt_reject s pc
    simp only [out,model,if_neg ok]
    exact ⟨_,_,_,by omega,by omega,Trace.ofSteps (pre.trans tail),⟨halt,service,code⟩⟩

theorem verifyOn_bound (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (verifyOn h msg pk sig).comps ≤ 2410 := by
  let n := findCtrSteps (ftsPass h sig.rand msg) kFts sig.ctrFts.toNat
  have cap : n ≤ 16 := RetryTrace.steps_le _ kFts _
  unfold verifyOn
  cases ftsRecCtr h msg sig with
  | none => exact cap.trans (by decide)
  | some c =>
    let d := decodeHMsg (h (reqHMsg c sig.rand msg))
    let r := bgsVerifyF h d sig.uPath sig.bgs6 sig.bgs7
    change n+473+(htOn h sig d.treeIdx.val 4 0 (n+473) r).comps ≤ 2410
    have ub := htOn_compressions h sig d.treeIdx 4 0 (n+473) r
    change (htOn h sig d.treeIdx.val 4 0 (n+473) r).comps ≤ 1921 at ub
    omega


end ShrincsGolfCandidate.V3.Compact2941.VerifyRun
