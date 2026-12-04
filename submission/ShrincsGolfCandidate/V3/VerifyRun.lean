import ShrincsGolfCandidate.V3.VerifyInput
import ShrincsGolfCandidate.V3.VerifyBgs
import ShrincsGolfCandidate.V3.VerifyHt

namespace ShrincsGolfCandidate.V3.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyInput VerifyBgs VerifyHt VerifyUnrank

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

structure HtData (s : MachineState) (sig : Sig) : Prop where
  ctr : ∀ l : Fin 4, s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
    BitVec.ofNat 64 (sig.ht l).ctr.toNat
  wots : ∀ (l : Fin 4) (j : Fin (htL l)),
    nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) = node129To128 ((sig.ht l).wots j)
  tops : ∀ (l : Fin 4) (j : Fin (htL l)),
    (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 ((sig.ht l).wots j).2.2
  auth : ∀ (l : Fin 4) (j : Fin (htH l)),
    nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = (sig.ht l).auth j

structure HtCursor (s : MachineState) (treeIdx n : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x19b8
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 n
  treeReg : ∀ l : Fin 4, l.val = n →
    s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift l)
  root : nodeAt s 0x2240 = cur

private theorem next_shift (a b : Fin 4) (h : b.val = a.val + 1) :
    layerShift a + htH a = layerShift b := by
  have shifts : ∀ a b : Fin 4, b.val = a.val + 1 → layerShift a + htH a = layerShift b := by decide
  exact shifts a b h

private theorem nextLayer_cursor {s : MachineState} {treeIdx : Nat} {a : Fin 4} {root : Node}
    (st : NextLayer s a treeIdx root) : HtCursor s treeIdx (a.val + 1) root :=
  ⟨st.pc, st.src, st.dst, st.layerReg, fun b h => by rw [st.treeReg, htTreeAddr, next_shift a b h], st.rootMem⟩

private theorem wots_addr_bound (l : Fin 4) (j : Fin (htL l)) :
    0x80 + htSigOff l + 16 * j.val + 8 < 0x2000 := by
  have hj := j.isLt
  have all : 0x80 + htSigOff l + 16 * htL l ≤ 0x2000 := by fin_cases l <;> decide
  omega

private theorem auth_addr_bound (l : Fin 4) (j : Fin (htH l)) :
    authBase l + 16 * j.val + 8 < 0x2000 := by
  have hj := j.isLt
  have all : authBase l + 16 * htH l ≤ 0x2000 := by fin_cases l <;> decide
  omega

private theorem lowNode_frame {s t : MachineState} (mem : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a)
    (addr : Nat) (bound : addr + 8 < 0x2000) :
    nodeAt t (BitVec.ofNat 64 addr) = nodeAt s (BitVec.ofNat 64 addr) := by
  apply Prod.ext
  · apply mem
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · apply mem
    change (BitVec.ofNat 64 addr + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact bound

private theorem HtData.frame {s t : MachineState} {sig : Sig} (data : HtData s sig)
    (mem : HtFrame s t) : HtData t sig := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    have hl := l.isLt
    rw [mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact data.ctr l
  · intro l j
    rw [lowNode_frame (fun a h => mem a (Or.inl h)) _ (wots_addr_bound l j)]
    exact data.wots l j
  · intro l j
    rw [mem _ (by fin_cases l <;> decide)]
    exact data.tops l j
  · intro l j
    rw [lowNode_frame (fun a h => mem a (Or.inl h)) _ (auth_addr_bound l j)]
    exact data.auth l j

structure HtResult where
  node : Option Node
  calls : Nat
  comps : Nat

def htOn (answer : Tape) (sig : Sig) (treeIdx : Nat) :
    (fuel j i : Nat) → Node → HtResult
  | 0, _, _, cur => ⟨some cur, 0, 0⟩
  | fuel + 1, j, i, cur =>
    if hj : j < 4 then
      let l : Fin 4 := ⟨j, hj⟩
      let out := layerOn answer i treeIdx l (sig.ht l) cur
      let calls := out.calls
      let comps := out.comps
      match out.node with
      | none => ⟨none, calls, comps⟩
      | some mid =>
        let tail := htOn answer sig treeIdx fuel (j + 1) (i + calls) mid
        ⟨tail.node, calls + tail.calls, comps + tail.comps⟩
    else ⟨some cur, 0, 0⟩

private def htCap : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, j =>
    if hj : j < 4 then acceptedCalls ⟨j, hj⟩ + 5 + htCap n (j + 1) else 0

theorem htOn_compressions (answer : Tape) (sig : Sig) (treeIdx : Fin HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : Node) : (htOn answer sig treeIdx.val fuel j i cur).comps ≤ htCap fuel j := by
  induction fuel generalizing j i cur with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [htOn, htCap]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      let l : Fin 4 := ⟨j, hj⟩
      have cap := (layerOn_bounds answer i treeIdx l (sig.ht l) cur).2.1
      split
      · change (layerOn answer i treeIdx.val l (sig.ht l) cur).comps ≤ _
        exact cap.trans (Nat.le_add_right _ _)
      · dsimp only
        apply Nat.add_le_add cap
        exact ih _ _ _
    · rw [dif_neg hj, dif_neg hj]

theorem ht_path (answer : Tape) (sig : Sig) (treeIdx : Nat) (ht : treeIdx < 2 ^ 37)
    (fuel j i : Nat) (hn : j + fuel = 4) {s : MachineState} {cur : Node}
    (st : HtCursor s treeIdx j cur) (data : HtData s sig) :
    let out := htOn answer sig treeIdx fuel j i cur
    ∃ k c t, k ≤ 23000 * fuel ∧ c ≤ 105000 * fuel ∧ Trace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1f60 | some root => HtCursor t treeIdx 4 root) ∧ HtFrame s t := by
  intro out
  induction fuel generalizing j i s cur with
  | zero =>
    have h : j = 4 := by omega
    subst j
    exact ⟨0, 0, s, by decide, by decide, .empty _ _, st, fun _ _ => rfl⟩
  | succ fuel ih =>
    let l : Fin 4 := ⟨j, by omega⟩
    let layer := layerOn answer i treeIdx l (sig.ht l) cur
    have first : LayerHead s l treeIdx (sig.ht l).ctr.toNat cur :=
      ⟨st.pc, st.src, st.dst, st.layerReg, st.treeReg l rfl, data.ctr l, st.root⟩
    obtain ⟨k, c, u, kb, cb, path, next, frame⟩ :=
      layer_run answer i (sig.ht l) first ht (data.wots l) (data.tops l) (data.auth l)
    have hOut : out = match (generalizing := false) layer.node with
        | none => ⟨none, layer.calls, layer.comps⟩
        | some root =>
          let tail := htOn answer sig treeIdx fuel (j + 1) (i + layer.calls) root
          ⟨tail.node, layer.calls + tail.calls, layer.comps + tail.comps⟩ := by
      change htOn answer sig treeIdx (fuel + 1) j i cur = _
      rw [htOn, dif_pos l.isLt]
    change Trace image answer i s k c (layer.comps) (layer.calls) u at path
    change (match (generalizing := false) layer.node with
      | none => u.pc = 0x1f60
      | some r => NextLayer u l treeIdx r) at next
    cases hLayer : layer.node with
    | none =>
      simp only [hOut, hLayer]
      exact ⟨k, c, u, by omega, by omega, by simpa only [hLayer] using path,
        by simpa only [hLayer] using next, frame⟩
    | some root =>
      have nextHead : HtCursor u treeIdx (j + 1) root :=
        nextLayer_cursor (by simpa only [hLayer] using next)
      obtain ⟨kr, cr, t, krb, crb, rest, done, more⟩ :=
        ih (j + 1) (i + layer.calls) (by omega) nextHead (data.frame frame)
      simp only [hOut, hLayer]
      exact ⟨kr + k, c + cr, t, by omega, by omega, by simpa only [hLayer] using path.trans rest,
        by simpa only [hLayer] using done, frame.trans more⟩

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

private def acceptRoot (node : Option Node) (pk : PublicKey) : Bool :=
  match node with
  | none => false
  | some root => decide (root = unpackNode16 pk)

structure VerifyModel where
  accepted : Bool
  calls : Nat
  comps : Nat

def verifyOn (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) : VerifyModel :=
  let digest := answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if hmsgAccept digest then
    let dec := decodeHMsg digest
    let beforeTop := roundsOn answer 1 dec sig 8
    let rBgs := topOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath (node129To128 beforeTop) 4
    let ht := htOn answer sig dec.treeIdx.val 4 0 491 rBgs
    ⟨acceptRoot ht.node pk, 491 + ht.calls, 491 + ht.comps⟩
  else ⟨false, 1, 1⟩

private theorem loaded_node (msg : Message) (pk : PublicKey) (bytes : Bytes 2944)
    (off : Nat) (align : off % 8 = 0) (inside : off + 8 < 2944) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + off)) = nodeOfBytes bytes off := by
  apply Prod.ext
  · exact signature_word msg pk bytes off align (by omega)
  · change (loaded msg pk bytes).getMem (BitVec.ofNat 64 (0x80 + off) + BitVec.ofNat 64 8) = _
    rw [ofNat64_add, Nat.add_assoc]
    exact signature_word msg pk bytes (off + 8) (by omega) inside

private theorem loaded_pk (msg : Message) (pk : PublicKey) (bytes : Bytes 2944) :
    nodeAt (loaded msg pk bytes) 0x20 = unpackNode16 pk :=
  Prod.ext (publicKey_word msg pk bytes 0) (publicKey_word msg pk bytes 1)

private theorem put_top_auth (msg : Message) (pk : PublicKey) (bytes : Bytes 2944) (j : Fin 4) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x90 + 16 * j.val)) = (decodeSig bytes).uPath j := by
  have hj := j.isLt
  change nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + 16 + 16 * j.val)) = _
  rw [Nat.add_assoc]
  exact loaded_node msg pk bytes _ (by omega) (by omega)

private theorem put_ht_wots (msg : Message) (pk : PublicKey) (bytes : Bytes 2944)
    (l : Fin 4) (j : Fin (htL l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val)) =
      node129To128 (((decodeSig bytes).ht l).wots j) := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l ≤ 2944 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  rw [Nat.add_assoc]
  exact loaded_node msg pk bytes _ (by omega) (by omega)

private theorem put_ht_auth (msg : Message) (pk : PublicKey) (bytes : Bytes 2944)
    (l : Fin 4) (j : Fin (htH l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (authBase l + 16 * j.val)) =
      ((decodeSig bytes).ht l).auth j := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l + 16 * htH l ≤ 2944 := by fin_cases l <;> decide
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

private theorem put_round_guard (msg : Message) (pk : PublicKey) (bytes : Bytes 2944) (r : Fin 8) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r)) = node129To128 (roundGuard (decodeSig bytes) r) := by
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

private theorem put_round_edge (msg : Message) (pk : PublicKey) (bytes : Bytes 2944)
    (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1))) =
      node129To128 (roundAuth (decodeSig bytes) r j) := by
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

theorem verify_trace (answer : Tape) (msg : Message) (pk : PublicKey) (bytes : Bytes 2944) :
    let out := verifyOn answer msg pk (decodeSig bytes)
    ∃ k c t, k < 150000 ∧ c + 1 ≤ 588800 ∧
      Trace image answer 0 (loaded msg pk bytes) k c out.comps out.calls t ∧ VerifyEnd t out.accepted := by
  intro out
  let sig := decodeSig bytes
  let q := reqHMsg sig.ctrFts.toNat sig.rand msg
  let digest := answer 0 q
  let dec := decodeHMsg digest
  let s := loaded msg pk bytes
  let call := messageRequest.res.toState s
  let hashed := writeHash call digest
  have initial : Trace image answer 0 s 77 206 1 1 hashed := hmsg_trace answer msg pk bytes
  obtain ⟨kd, a, kdb, check, pc, memChk, src, dst, acceptedRegs⟩ := hmsg_checks call digest rfl rfl
  have before := initial.trans (Trace.ofSteps check)
  by_cases accept : hmsgAccept digest = true
  · let decoded := unpackDigest.res.toState a
    obtain ⟨decomp, val, ds, dd, keep⟩ := hmsg_decode a digest (pc.trans (if_pos accept)) (acceptedRegs accept) accept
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
      | none => p.pc = 0x1f60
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
  · have outEq : out = ⟨false, 1, 1⟩ := by
      change verifyOn answer msg pk sig = _
      unfold verifyOn
      change (if hmsgAccept digest then _ else _) = _
      rw [if_neg accept]
    obtain ⟨tail, halt, service, code⟩ := halt_reject a (pc.trans (if_neg accept))
    rw [outEq]
    exact ⟨_, _, _, by omega, by omega, before.trans (.ofSteps tail), ⟨halt, service, code⟩⟩

private theorem verifyOn_bound (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (verifyOn answer msg pk sig).comps ≤ 2390 := by
  let digest := answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)
  let dec := decodeHMsg digest
  let rBgs := topOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
    (node129To128 (roundsOn answer 1 dec sig 8)) 4
  unfold verifyOn
  change VerifyModel.comps (if hmsgAccept digest then _ else _) ≤ 2390
  by_cases accept : hmsgAccept digest = true
  · rw [if_pos accept]
    change 491 + (htOn answer sig dec.treeIdx.val 4 0 491 rBgs).comps ≤ 2390
    have bound := htOn_compressions answer sig dec.treeIdx 4 0 491 rBgs
    rw [show htCap 4 0 = 1899 by decide] at bound
    omega
  · rw [if_neg accept]
    decide

private def htSpec (h : Hash) (sig : Sig) (treeIdx : Nat) : (fuel j : Nat) → Node → Option Node × Nat
  | 0, _, cur => (some cur, 0)
  | fuel + 1, j, cur =>
    if hj : j < 4 then
      let l : Fin 4 := ⟨j, hj⟩
      match v3VerifyHtLayerF h treeIdx l (sig.ht l) cur with
      | none => (none, 1)
      | some mid =>
        let tail := htSpec h sig treeIdx fuel (j + 1) mid
        (tail.1, successfulCalls l treeIdx + tail.2)
    else (some cur, 0)

private theorem htOn_correct (h : Hash) (sig : Sig) (treeIdx : Fin HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : Node) :
    let actual := htOn (fun _ => h) sig treeIdx.val fuel j i cur
    let required := htSpec h sig treeIdx.val fuel j cur
    actual.node = required.1 ∧ required.2 ≤ actual.calls := by
  induction fuel generalizing j i cur with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ fuel ih =>
    dsimp only
    rw [htOn, htSpec]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      let l : Fin 4 := ⟨j, hj⟩
      let step := layerOn (fun _ => h) i treeIdx.val l (sig.ht l) cur
      have correct : step.node = _ := layerOn_const h i treeIdx.val l (sig.ht l) cur
      have bounds := layerOn_bounds (fun _ => h) i treeIdx l (sig.ht l) cur
      change HtResult.node (match step.node with | none => _ | some _ => _) = _ ∧
        _ ≤ HtResult.calls (match step.node with | none => _ | some _ => _)
      rw [← correct]
      cases out : step.node with
      | none => exact ⟨rfl, bounds.1⟩
      | some mid =>
        have thisStep : step.calls = successfulCalls l treeIdx.val := bounds.2.2 (by rw [out]; rfl)
        obtain ⟨node, rest⟩ := ih (j + 1) (i + step.calls) mid
        exact ⟨node, thisStep ▸ Nat.add_le_add_left rest (successfulCalls l treeIdx.val)⟩
    · rw [dif_neg hj, dif_neg hj]
      exact ⟨rfl, Nat.le_refl _⟩

private theorem totalHt_spec (h : Hash) (sig : Sig) (treeIdx : Nat) (root : Node) (pk : PublicKey) :
    let ht := htSpec h sig treeIdx 4 0 root
    let layer := fun (l : Fin 4) r => v3VerifyHtLayerF h treeIdx l (sig.ht l) r
    (acceptRoot ht.1 pk = match layer 0 root with
      | none => false
      | some r0 => match layer 1 r0 with
        | none => false
        | some r1 => match layer 2 r1 with
          | none => false
          | some r2 => acceptRoot (layer 3 r2) pk) ∧
    (ht.2 = match layer 0 root with
      | none => 1
      | some r0 => 480 + match layer 1 r0 with
        | none => 1
        | some r1 => 427 + match layer 2 r1 with
          | none => 1
          | some r2 => 557 + match layer 3 r2 with
            | none => 1
            | some _ => if htLeafIdx treeIdx (3 : Fin 4) < 256 then 415 else 414) := by
  intro ht layer
  have l0 : successfulCalls 0 treeIdx = 480 := rfl
  have l1 : successfulCalls 1 treeIdx = 427 := rfl
  have l2 : successfulCalls 2 treeIdx = 557 := rfl
  have l3 : successfulCalls 3 treeIdx = if htLeafIdx treeIdx (3 : Fin 4) < 256 then 415 else 414 := by
    change 415 - (if (3 : Nat) = 3 ∧ 256 ≤ htLeafIdx treeIdx (3 : Fin 4) then 1 else 0) = _
    by_cases h : htLeafIdx treeIdx (3 : Fin 4) < 256
    · rw [if_pos h, if_neg (by omega : ¬ ((3 : Nat) = 3 ∧ 256 ≤ htLeafIdx treeIdx (3 : Fin 4)))]
    · rw [if_neg h, if_pos ⟨rfl, by omega⟩]
  have step (l : Fin 4) (n : Nat) (r : Node) :
      htSpec h sig treeIdx (n + 1) l.val r = match layer l r with
      | none => (none, 1)
      | some mid =>
        let tail := htSpec h sig treeIdx n (l.val + 1) mid
        (tail.1, successfulCalls l treeIdx + tail.2) := by
    exact dif_pos l.isLt
  dsimp only [ht]
  rw [show htSpec h sig treeIdx 4 0 root = _ from step 0 3 root]
  cases h0 : layer 0 root with
  | none => simp only [h0, acceptRoot, and_self]
  | some r0 =>
    simp only [h0, l0, show (0 : Fin 4).val + 1 = 1 from rfl]
    rw [show htSpec h sig treeIdx 3 1 r0 = _ from step 1 2 r0]
    cases h1 : layer 1 r0 with
    | none => simp only [h1, acceptRoot, and_self]
    | some r1 =>
      simp only [h1, l1, show (1 : Fin 4).val + 1 = 2 from rfl]
      rw [show htSpec h sig treeIdx 2 2 r1 = _ from step 2 1 r1]
      cases h2 : layer 2 r1 with
      | none => simp only [h2, acceptRoot, and_self]
      | some r2 =>
        simp only [h2, l2, show (2 : Fin 4).val + 1 = 3 from rfl]
        rw [show htSpec h sig treeIdx 1 3 r2 = _ from step 3 0 r2]
        cases h3 : layer 3 r2 <;> simp only [h3, l3, htSpec, Nat.add_zero, acceptRoot, and_self]

theorem verifyOn_const (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let out := verifyOn (fun _ => h) msg pk sig
    out.accepted = v3VerifyStructF h msg pk sig ∧ verifyCallsF h msg sig ≤ out.calls := by
  let digest := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  let dec := decodeHMsg digest
  unfold verifyOn v3VerifyStructF verifyCallsF
  dsimp only
  by_cases accept : hmsgAccept digest = true
  · change VerifyModel.accepted (if hmsgAccept digest then _ else _) = (if !hmsgAccept digest then _ else _) ∧
        (if !hmsgAccept digest then _ else _) ≤ VerifyModel.calls (if hmsgAccept digest then _ else _)
    rw [accept]
    simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [roundsOn_const, topOn_const]
    let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    have correct := htOn_correct h sig dec.treeIdx 4 0 491 root
    have shape := totalHt_spec h sig dec.treeIdx.val root pk
    let layer := fun (l : Fin 4) r => v3VerifyHtLayerF h dec.treeIdx.val l (sig.ht l) r
    have finish (r2 : Node) : acceptRoot (layer 3 r2) pk = (match layer 3 r2 with
        | none => false | some r3 => decide (r3 = unpackNode16 pk)) := by cases layer 3 r2 <;> rfl
    constructor
    · change acceptRoot (htOn (fun _ => h) sig dec.treeIdx.val 4 0 491 root).node pk = _
      rw [correct.1, shape.1]
      change (match layer 0 root with
        | none => false
        | some r0 => match layer 1 r0 with
          | none => false
          | some r1 => match layer 2 r1 with
            | none => false
            | some r2 => acceptRoot (layer 3 r2) pk) = (match layer 0 root with
        | none => false
        | some r0 => match layer 1 r0 with
          | none => false
          | some r1 => match layer 2 r1 with
            | none => false
            | some r2 => match layer 3 r2 with
              | none => false
              | some r3 => decide (r3 = unpackNode16 pk))
      simp only [finish]
    · change _ ≤ 491 + (htOn (fun _ => h) sig dec.treeIdx.val 4 0 491 root).calls
      exact (congrArg (fun n => 491 + n) shape.2).symm.le.trans (Nat.add_le_add_left correct.2 491)
  · have no : hmsgAccept digest = false := Bool.eq_false_iff.mpr accept
    change VerifyModel.accepted (if hmsgAccept digest then _ else _) = (if !hmsgAccept digest then _ else _) ∧
        (if !hmsgAccept digest then _ else _) ≤ VerifyModel.calls (if hmsgAccept digest then _ else _)
    rw [no]
    exact ⟨rfl, Nat.le_refl _⟩

private theorem verify_run_summary (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    let p := Images.submission.run .verify (msg, pk, sig)
    (evalWithAnswerFn h p).output =
      (if v3VerifyStructF h msg pk (decodeSig sig) then some () else none) ∧
    (evalWithAnswerFn h p).cycles ≤ 588800 ∧
    (evalWithAnswerFn h p).compressions ≤ 2390 ∧
    verifyCallsF h msg (decodeSig sig) ≤ hashCalls h p := by
  intro p
  let out := verifyOn (fun _ => h) msg pk (decodeSig sig)
  obtain ⟨k, c, t, hk, hc, path, done⟩ := verify_trace (fun _ => h) msg pk sig
  have model : out.accepted = v3VerifyStructF h msg pk (decodeSig sig) ∧
      verifyCallsF h msg (decodeSig sig) ≤ out.calls := verifyOn_const h msg pk (decodeSig sig)
  have hb : out.comps ≤ 2390 := verifyOn_bound _ _ _ _
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have finish := execute_halt fuel done.ecall done.service
  have evaluated := path.evaluate (fuel + 1)
  rw [steps, finish] at evaluated
  unfold p Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .verify) CYCLE_LIMIT
    (initialState Images.submission .verify (msg, pk, sig))) = _ ∧
    Spec.hashCalls h (execute (Images.submission.image .verify) CYCLE_LIMIT
      (initialState Images.submission .verify (msg, pk, sig))) = _ at evaluated
  rw [evaluated.1, evaluated.2]
  refine ⟨?_, hc, ?_, ?_⟩
  · rw [← model.1, done.code]
    cases out.accepted <;> rfl
  · change out.comps + 0 ≤ 2390
    simpa only [Nat.add_zero] using hb
  · simpa only [hashCalls_pure, Nat.add_zero] using model.2

theorem output_eq (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if v3VerifyStructF h msg pk (decodeSig sig) then some () else none :=
  (verify_run_summary h msg pk sig).1

theorem cycles_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).cycles ≤ 588800 :=
  (verify_run_summary h msg pk sig).2.1

theorem compressions_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).compressions ≤ 2390 :=
  (verify_run_summary h msg pk sig).2.2.1

theorem calls_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    verifyCallsF h msg (decodeSig sig) ≤ hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  (verify_run_summary h msg pk sig).2.2.2

private theorem layerOn_calls_le_comps (answer : Tape) (i treeIdx : Nat) (l : Fin 4)
    (sig : HtLayerSig l) (cur : Node) :
    (layerOn answer i treeIdx l sig cur).calls ≤ (layerOn answer i treeIdx l sig cur).comps := by
  unfold layerOn
  dsimp only
  split
  · change _ + 2 + _ ≤ _ + 7 + _
    omega
  · exact Nat.le_refl 1

private theorem htOn_calls_le_comps (answer : Tape) (sig : Sig) (treeIdx fuel j i : Nat) (cur : Node) :
    (htOn answer sig treeIdx fuel j i cur).calls ≤ (htOn answer sig treeIdx fuel j i cur).comps := by
  induction fuel generalizing j i cur with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [htOn]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      have h1 := layerOn_calls_le_comps answer i treeIdx ⟨j, hj⟩ (sig.ht ⟨j, hj⟩) cur
      cases h : (layerOn answer i treeIdx ⟨j, hj⟩ (sig.ht ⟨j, hj⟩) cur).node with
      | none => exact h1
      | some mid => exact Nat.add_le_add h1 (ih (j + 1) _ mid)
    · simp only [dif_neg hj]
      exact Nat.le_refl 0

private theorem verifyOn_calls_le_comps (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (verifyOn answer msg pk sig).calls ≤ (verifyOn answer msg pk sig).comps := by
  unfold verifyOn
  dsimp only
  by_cases ha : hmsgAccept (answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)) = true
  · simp only [ha, if_true]
    exact Nat.add_le_add_left (htOn_calls_le_comps _ _ _ _ _ _ _) 491
  · simp only [ha, if_false]
    exact Nat.le_refl 1

theorem calls_le_upper (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    hashCalls h (Images.submission.run .verify (msg, pk, sig)) ≤ 2390 := by
  let out := verifyOn (fun _ => h) msg pk (decodeSig sig)
  obtain ⟨k, c, t, hk, _, path, done⟩ := verify_trace (fun _ => h) msg pk sig
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have finish := execute_halt fuel done.ecall done.service
  have evaluated := path.evaluate (fuel + 1)
  rw [steps, finish] at evaluated
  unfold Submission.run
  simp only [Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .verify) CYCLE_LIMIT
    (initialState Images.submission .verify (msg, pk, sig))) = _ ∧
    Spec.hashCalls h (execute (Images.submission.image .verify) CYCLE_LIMIT
      (initialState Images.submission .verify (msg, pk, sig))) = _ at evaluated
  rw [evaluated.2, Spec.hashCalls_pure, Nat.add_zero]
  exact (verifyOn_calls_le_comps _ _ _ _).trans (verifyOn_bound _ _ _ _)

end ShrincsGolfCandidate.V3.VerifyRun
