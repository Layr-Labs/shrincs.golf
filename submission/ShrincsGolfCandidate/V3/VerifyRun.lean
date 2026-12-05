import ShrincsGolfCandidate.V3.VerifyInput
import ShrincsGolfCandidate.V3.VerifyBgs
import ShrincsGolfCandidate.V3.VerifyHt
import ShrincsGolfCandidate.R2a.CarryFacts

/-!
# R2a verifier: whole run

From the wire: the unpack (`VerifyUnpack`), H_MSG and its checks, the eight BGS rounds, the
Merkle-form top climb with the raw BGS root, four hypertree layers each ending in a raw 256-bit
root, and the public-key compare on the low 128 bits of the last root. A non-canonical wire is
rejected by the unpack before any hash call.
-/

namespace ShrincsGolfCandidate.V3.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyInput VerifyBgs VerifyHt VerifyUnrank R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.BgsCode
open ShrincsGolfCandidate.R2a.Spec

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

instance (b : UnpackSpec.Wire) : Decidable (UnpackSpec.canonical b) := by
  unfold UnpackSpec.canonical; infer_instance

structure HtData (s : MachineState) (sig : Sig) : Prop where
  ctr : ∀ l : Fin 4, s.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
    BitVec.ofNat 64 (sig.ht l).ctr.toNat
  wots : ∀ (l : Fin 4) (j : Fin (htL l)),
    nodeAt s (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * j.val)) = node129To128 ((sig.ht l).wots j)
  tops : ∀ (l : Fin 4) (j : Fin (htL l)),
    (s.getMem (topAddr l) >>> j.val) &&& 1 = topBit64 ((sig.ht l).wots j).2.2
  auth : ∀ (l : Fin 4) (j : Fin (htH l)),
    nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = (sig.ht l).auth j
  cleared : CarryCleared sig

structure HtCursor (s : MachineState) (treeIdx n : Nat) (cur : BitVec 256) : Prop where
  pc : s.pc = 0x1808
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 n
  treeReg : ∀ l : Fin 4, l.val = n →
    s.getReg .x9 = BitVec.ofNat 64 (treeIdx / 2 ^ layerShift l)
  root : RawAt s 0x2240 cur

private theorem next_shift (a b : Fin 4) (h : b.val = a.val + 1) :
    layerShift a + htH a = layerShift b := by
  have shifts : ∀ a b : Fin 4, b.val = a.val + 1 → layerShift a + htH a = layerShift b := by decide
  exact shifts a b h

private theorem nextLayer_cursor {s : MachineState} {treeIdx : Nat} {a : Fin 4} {root : BitVec 256}
    (st : NextLayer s a treeIdx root) : HtCursor s treeIdx (a.val + 1) root :=
  ⟨st.pc, st.src, st.dst, st.layerReg, fun b h => by rw [st.treeReg, htTreeAddr, next_shift a b h], st.rootMem⟩

private theorem wots_addr_bound (l : Fin 4) (j : Fin (htL l)) :
    0x80 + htSigOffR2a l + 16 * j.val + 8 < 0x2000 := by
  have hj := j.isLt
  have all : 0x80 + htSigOffR2a l + 16 * htL l ≤ 0x2000 := by fin_cases l <;> decide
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
  refine ⟨?_, ?_, ?_, ?_, data.cleared⟩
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
  node : Option (BitVec 256)
  calls : Nat
  comps : Nat

def htOn (answer : Tape) (sig : Sig) (treeIdx : Nat) :
    (fuel j i : Nat) → BitVec 256 → HtResult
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
    if hj : j < 4 then acceptedCalls ⟨j, hj⟩ + compressBlocks ⟨j, hj⟩ - 1 + htCap n (j + 1) else 0

theorem htOn_compressions (answer : Tape) (sig : Sig) (treeIdx : Fin HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : BitVec 256) : (htOn answer sig treeIdx.val fuel j i cur).comps ≤ htCap fuel j := by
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
    (fuel j i : Nat) (hn : j + fuel = 4) {s : MachineState} {cur : BitVec 256}
    (st : HtCursor s treeIdx j cur) (data : HtData s sig) :
    let out := htOn answer sig treeIdx fuel j i cur
    ∃ k c t, k ≤ 27000 * fuel ∧ c ≤ 105000 * fuel ∧ VTrace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1c8c | some root => HtCursor t treeIdx 4 root) ∧ HtFrame s t := by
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
      layer_run answer i (sig.ht l) first ht (data.wots l) (data.tops l) (data.auth l) (data.cleared l)
    have hOut : out = match (generalizing := false) layer.node with
        | none => ⟨none, layer.calls, layer.comps⟩
        | some root =>
          let tail := htOn answer sig treeIdx fuel (j + 1) (i + layer.calls) root
          ⟨tail.node, layer.calls + tail.calls, layer.comps + tail.comps⟩ := by
      change htOn answer sig treeIdx (fuel + 1) j i cur = _
      rw [htOn, dif_pos l.isLt]
    change VTrace image answer i s k c (layer.comps) (layer.calls) u at path
    change (match (generalizing := false) layer.node with
      | none => u.pc = 0x1c8c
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

shrincs_block finalBranch := pathRun {} image 0x1c60 3 0x1808 (pin SymState.init .x8 4)
shrincs_block compareLo := symRunAux {} (Images.verifyCode.drop 792) 0x1c60 6 (pin SymState.init .x3 0x2200)
shrincs_block compareHi := symRunAux {} (Images.verifyCode.drop 797) 0x1c74 3 (pin (pin SymState.init .x5 0x2240) .x6 32)
shrincs_block acceptHalt := pathRun {} image 0 3 0x1c80 SymState.init

structure VerifyEnd (s : MachineState) (accepted : Bool) : Prop where
  ecall : fetch image s = some (.base .ECALL)
  service : s.getReg .x5 = 1
  code : s.getReg .x10 = if accepted then 0 else 1

theorem final_pk {s : MachineState} {treeIdx : Nat} {root : BitVec 256} (st : HtCursor s treeIdx 4 root)
    (pk : PublicKey) (pub : nodeAt s 0x20 = unpackNode16 pk) :
    ∃ k t, k ≤ 13 ∧ Steps image s k k t ∧ VerifyEnd t (decide (rawNode root = unpackNode16 pk)) := by
  let b := finalBranch.res.toState s
  let m := compareLo.res.toState b
  let p := unpackNode16 pk
  let r := rawNode root
  have branch : Steps image s 2 2 b := path_steps finalBranch trivial
    (pin_entry (init_entry s st.pc) st.layerReg)
  have read : Steps image b 5 5 m := block_steps compareLo
    (codeAt_drop image 0x1c60 792 rfl (by decide)) trivial (pin_entry (init_entry b rfl) st.dst)
  have r0 : s.getMem 0x2240 = r.1 := st.root.w0
  have r1 : s.getMem 0x2248 = r.2 := st.root.w1
  have lo : m.pc = if r.1 = p.1 then 0x1c74 else 0x1c8c := by
    change (if s.getMem 0x2240 != s.getMem 0x20 then (0x1c8c : Word) else 0x1c74) = _
    rw [r0, show s.getMem 0x20 = p.1 from congrArg Prod.fst pub]
    by_cases h : r.1 = p.1 <;> simp [h]
  by_cases loEq : r.1 = p.1
  · let n := compareHi.res.toState m
    have readHi : Steps image m 3 3 n := block_steps compareHi
      (codeAt_drop image 0x1c74 797 rfl (by decide)) trivial
      (pin_entry (pin_entry (init_entry m (lo.trans (if_pos loEq))) (show m.getReg .x5 = 0x2240 from rfl))
        (show m.getReg .x6 = 32 from rfl))
    have hi : n.pc = if r.2 = p.2 then 0x1c80 else 0x1c8c := by
      change (if s.getMem 0x2248 != s.getMem 0x28 then (0x1c8c : Word) else 0x1c80) = _
      rw [r1, show s.getMem 0x28 = p.2 from congrArg Prod.snd pub]
      by_cases h : r.2 = p.2 <;> simp [h]
    have before := (branch.trans read).trans readHi
    by_cases hiEq : r.2 = p.2
    · let t := acceptHalt.res.toState n
      have tail : Steps image n 2 2 t := path_steps acceptHalt trivial (init_entry n (hi.trans (if_pos hiEq)))
      have eq : r = p := Prod.ext loEq hiEq
      refine ⟨12, t, by decide, before.trans tail, ⟨path_ecall acceptHalt trivial rfl, rfl, ?_⟩⟩
      change (0 : Word) = if decide (r = p) then 0 else 1
      simp [eq]
    · have hne : r ≠ p := fun h => hiEq (congrArg Prod.snd h)
      obtain ⟨tail, halt, service, code⟩ := halt_reject n (hi.trans (if_neg hiEq))
      refine ⟨12, _, by decide, before.trans tail, ⟨halt, service, ?_⟩⟩
      rw [code]
      change (1 : Word) = if decide (r = p) then 0 else 1
      simp [hne]
  · have hne : r ≠ p := fun h => loEq (congrArg Prod.fst h)
    obtain ⟨tail, halt, service, code⟩ := halt_reject m (lo.trans (if_neg loEq))
    refine ⟨9, _, by decide, (branch.trans read).trans tail, ⟨halt, service, ?_⟩⟩
    rw [code]
    change (1 : Word) = if decide (r = p) then 0 else 1
    simp [hne]

private def acceptRoot (node : Option (BitVec 256)) (pk : PublicKey) : Bool :=
  match node with
  | none => false
  | some root => decide (rawNode root = unpackNode16 pk)

structure VerifyModel where
  accepted : Bool
  calls : Nat
  comps : Nat

def verifyOn (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) : VerifyModel :=
  let digest := answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if hmsgAccept digest then
    let dec := decodeHMsg digest
    let beforeTop := roundsOn answer 1 dec sig 8
    let rBgs := topRawOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
      (chainToMerkle beforeTop)
    let ht := htOn answer sig dec.treeIdx.val 4 0 491 rBgs
    ⟨acceptRoot ht.node pk, 491 + ht.calls, 491 + ht.comps⟩
  else ⟨false, 1, 1⟩

/-! ### The unpacked slots as the BGS and layer proofs read them -/

section Slots

variable (msg : Message) (pk : PublicKey) (b : Wire)

private theorem slot_nodeAt {k : Nat} (hk : k < 182) :
    nodeAt (unpacked msg pk b) (BitVec.ofNat 64 (0x80 + 16 * k)) = R2aSigWire.nodeOf b k := by
  refine Prod.ext (R2aSigWire.slot_lo msg pk b hk) ?_
  change (unpacked msg pk b).getMem (BitVec.ofNat 64 (0x80 + 16 * k) + BitVec.ofNat 64 8) = _
  rw [ofNat64_add, show 0x80 + 16 * k + 8 = 0x88 + 16 * k by omega]
  exact R2aSigWire.slot_hi msg pk b hk

private theorem put_top_auth (j : Fin 4) :
    nodeAt (unpacked msg pk b) (BitVec.ofNat 64 (0x90 + 16 * j.val)) = (R2aSigWire.decodeSig b).uPath j := by
  have hj := j.isLt
  rw [show 0x90 + 16 * j.val = 0x80 + 16 * (1 + j.val) by omega, slot_nodeAt msg pk b (by omega)]
  rfl

private theorem put_round_guard (r : Fin 8) :
    nodeAt (unpacked msg pk b) (BitVec.ofNat 64 (roundPtr r)) =
      node129To128 (roundGuard (R2aSigWire.decodeSig b) r) := by
  have hr := r.isLt
  rw [show roundPtr r = 0x80 + 16 * (5 + 7 * r.val) by unfold roundPtr; omega, slot_nodeAt msg pk b (by omega)]
  unfold roundGuard
  by_cases ri : r.val < 7
  · rw [dif_pos ri]
    rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rfl

private theorem put_round_edge (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    nodeAt (unpacked msg pk b) (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1))) =
      node129To128 (roundAuth (R2aSigWire.decodeSig b) r j) := by
  have hr := r.isLt
  have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
  unfold roundAuth
  by_cases ri : r.val < 7
  · rw [show roundPtr r + 16 * (j + 1) = 0x80 + 16 * (5 + 7 * r.val + 1 + j) by unfold roundPtr; omega,
      slot_nodeAt msg pk b (by omega), dif_pos ri, dif_pos jb]
    rfl
  · have he : r = 7 := Fin.ext (by omega)
    subst r
    have j5 : j < 5 := hj
    rw [show roundPtr 7 + 16 * (j + 1) = 0x80 + 16 * (55 + j) by unfold roundPtr; omega,
      slot_nodeAt msg pk b (by omega), dif_neg (by decide), dif_pos j5]
    rfl

private theorem round_flag_guard (r : Fin 8) :
    flagWord ((unpacked msg pk b).getMem 0x2408) (7 * r.val) =
      topBit64 (roundGuard (R2aSigWire.decodeSig b) r).2.2 := by
  have hr := r.isLt
  unfold flagWord
  rw [R2aSigWire.bgs_flag msg pk b (i := 7 * r.val) (by omega)]
  unfold roundGuard
  by_cases ri : r.val < 7
  · rw [dif_pos ri]
    rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rfl

private theorem round_flag_edge (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    flagWord ((unpacked msg pk b).getMem 0x2408) (7 * r.val + (j + 1)) =
      topBit64 (roundAuth (R2aSigWire.decodeSig b) r j).2.2 := by
  have hr := r.isLt
  have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
  have small : 7 * r.val + (j + 1) < 55 := by
    by_cases h : r.val = 7 <;> simp only [bgsDepth, h, if_true, if_false] at hj <;> omega
  unfold flagWord
  rw [R2aSigWire.bgs_flag msg pk b small]
  unfold roundAuth
  by_cases ri : r.val < 7
  · rw [dif_pos ri, dif_pos jb]
    change topBit64 (R2aSigWire.topOf b (5 + (7 * r.val + (j + 1)))) =
      topBit64 (R2aSigWire.topOf b (5 + 7 * r.val + 1 + j))
    rw [show 5 + (7 * r.val + (j + 1)) = 5 + 7 * r.val + 1 + j by omega]
  · have he : r = 7 := Fin.ext (by omega)
    subst r
    have j5 : j < 5 := hj
    rw [dif_neg (by decide), dif_pos j5]
    change topBit64 (R2aSigWire.topOf b (5 + (7 * 7 + (j + 1)))) = topBit64 (R2aSigWire.topOf b (55 + j))
    rw [show 5 + (7 * 7 + (j + 1)) = 55 + j by omega]

private theorem put_ht_wots (l : Fin 4) (j : Fin (htL l)) :
    nodeAt (unpacked msg pk b) (BitVec.ofNat 64 (0x80 + htSigOffR2a l + 16 * j.val)) =
      node129To128 (((R2aSigWire.decodeSig b).ht l).wots j) := by
  have hj := j.isLt
  have hs : htSigOffR2a l = 16 * R2aSigWire.wotsSlot l := by fin_cases l <;> rfl
  have room : R2aSigWire.wotsSlot l + htL l ≤ 182 := by fin_cases l <;> decide
  rw [hs, show 0x80 + 16 * R2aSigWire.wotsSlot l + 16 * j.val = 0x80 + 16 * (R2aSigWire.wotsSlot l + j.val) by ring,
    slot_nodeAt msg pk b (by omega)]
  rfl

private theorem put_ht_auth (l : Fin 4) (j : Fin (htH l)) :
    nodeAt (unpacked msg pk b) (BitVec.ofNat 64 (authBase l + 16 * j.val)) =
      ((R2aSigWire.decodeSig b).ht l).auth j := by
  have hj := j.isLt
  have hs : authBase l = 0x80 + 16 * R2aSigWire.authSlot l := by fin_cases l <;> rfl
  have room : R2aSigWire.authSlot l + htH l ≤ 182 := by fin_cases l <;> decide
  rw [hs, show 0x80 + 16 * R2aSigWire.authSlot l + 16 * j.val = 0x80 + 16 * (R2aSigWire.authSlot l + j.val) by ring,
    slot_nodeAt msg pk b (by omega)]
  rfl

private theorem ht_flag (l : Fin 4) (j : Fin (htL l)) :
    ((unpacked msg pk b).getMem (topAddr l) >>> j.val) &&& 1 =
      topBit64 (((R2aSigWire.decodeSig b).ht l).wots j).2.2 := by
  exact R2aSigWire.wots_flag msg pk b l j.isLt

private theorem put_counter (l : Fin 4) :
    (unpacked msg pk b).getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
      BitVec.ofNat 64 ((R2aSigWire.decodeSig b).ht l).ctr.toNat := by
  have word : ∀ l : Fin 4, (BitVec.ofNat 64 (0x23e0 + 8 * l.val), R2aSigWire.ctrPos l, htCtrBits l) ∈ VerifyUnpack.ctrT := by
    decide
  rw [R2aSigWire.ctr_word msg pk b (word l)]
  apply BitVec.eq_of_toNat_eq
  have hb := bitsW_lt b (R2aSigWire.ctrPos l) (htCtrBits l)
  have h24 : htCtrBits l ≤ 24 := by fin_cases l <;> decide
  show _ = (BitVec.ofNat 64 (BitVec.ofNat (htCtrBits l)
    (UnpackSpec.bitsW b (R2aSigWire.ctrPos l) (htCtrBits l)).toNat).toNat).toNat
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem decodeSig_cleared : CarryCleared (R2aSigWire.decodeSig b) := by
  intro l
  have hs : (R2aSigWire.fieldAt (R2aSigWire.authSlot l + 0)).shift = htP l := by fin_cases l <;> rfl
  show ((R2aSigWire.fieldAt (R2aSigWire.authSlot l + 0)).lo b).toNat % 2 ^ htP l = 0
  unfold UnpackSpec.Field.lo
  rw [hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hp : htP l ≤ 64 := by fin_cases l <;> decide
  have dvd : 2 ^ htP l ∣ 2 ^ 64 := pow_dvd_pow 2 hp
  rw [Nat.mod_mod_of_dvd _ dvd, Nat.mul_mod_left]

end Slots

/-! ### Verifier trace from the unpacked state -/

private theorem word_address (a : Nat) (h : a < 0x4000) : (BitVec.ofNat 64 a).toNat = a :=
  Nat.mod_eq_of_lt (lt_trans h (by decide))

theorem verify_trace_unpacked (answer : Tape) (msg : Message) (pk : PublicKey) (bytes : Wire) :
    let out := verifyOn answer msg pk (R2aSigWire.decodeSig bytes)
    ∃ k c t, k < 160000 ∧ c ≤ 545000 ∧
      VTrace image answer 0 (unpacked msg pk bytes) k c out.comps out.calls t ∧ VerifyEnd t out.accepted := by
  intro out
  let sig := R2aSigWire.decodeSig bytes
  let q := reqHMsg sig.ctrFts.toNat sig.rand msg
  let digest := answer 0 q
  let dec := decodeHMsg digest
  let s := unpacked msg pk bytes
  let call := messageRequest.res.toState s
  let hashed := writeHash call digest
  have initial : Trace image answer 0 s 23 152 1 1 hashed := hmsg_trace answer msg pk bytes
  obtain ⟨kd, a, kdb, check, pc, memChk, src, dst, acceptedRegs⟩ := hmsg_checks call digest rfl rfl rfl
  have before := initial.trans (Trace.ofSteps check)
  have msgFrame (x : Word) (hx : x.toNat < 0x2000 ∨ 0x2040 ≤ x.toNat) : call.getMem x = s.getMem x :=
    result_frame_outside_constants messageRequest.res s 0x2000 0x2040 x hx (by decide)
  by_cases accept : hmsgAccept digest = true
  · let decoded := unpackDigest.res.toState a
    obtain ⟨decomp, val, ds, dd, keep⟩ := hmsg_decode a digest (pc.trans (if_pos accept)) (acceptedRegs accept) accept (dst.trans rfl)
    have inputFrame : ∀ x : Word, x.toNat < 0x2000 → decoded.getMem x = s.getMem x := by
      intro x hx
      rw [keep x (Or.inl (by omega)), memChk]
      rw [writeHash_frame_outside call digest x 0x2220 rfl (by decide)
        (Or.inl (by change x.toNat < 0x2220; omega))]
      exact message_input_frame s x hx
    have unpackFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) : decoded.getMem x = s.getMem x := by
      have ne : x ≠ 0x24d0 := by intro h; rw [h] at hx; revert hx; decide
      rw [keep x (Or.inr ⟨by omega, ne⟩), memChk,
        writeHash_frame_above call digest x 0x2220 rfl (by change 0x2238 < x.toNat; omega)]
      exact msgFrame x (Or.inr (by omega))
    have startRound : RoundsCursor decoded dec 0 (0, 0, 0) :=
      ⟨val.pc, ds.trans (src.trans rfl), dd.trans (dst.trans rfl), val.tree, val.owner, val.roundReg,
        Prod.ext val.childLo val.childHi, val.childTop⟩
    let mask := s.getMem 0x2408
    have sigmem : RoundSigMemory decoded sig mask := by
      refine ⟨unpackFrame _ (by decide), ?_, ?_, round_flag_guard msg pk bytes,
        round_flag_edge msg pk bytes⟩
      · intro r
        exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans
          (put_round_guard msg pk bytes r)
      · intro r j hj
        have lim : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
        exact (lowNode_frame inputFrame _ (by have := r.isLt; unfold roundPtr; omega)).trans
          (put_round_edge msg pk bytes r j hj)
    obtain ⟨kr, cr, top, krb, crb, bgs, more, bgsKeep⟩ :=
      rounds_run answer 1 dec sig mask startRound val.leaf val.codeword sigmem 8 (by decide)
    have topMem (j : Fin 4) : nodeAt top (BitVec.ofNat 64 (0x90 + 16 * j.val)) = sig.uPath j := by
      have h := j.isLt
      rw [lowNode_frame bgsKeep.input _ (by omega), lowNode_frame inputFrame _ (by omega)]
      exact put_top_auth msg pk bytes j
    obtain ⟨kt, ct, ht, ktb, ctb, topPath, htPc, htSrc, htDst, htLayer, htTree, htRoot, topFrame⟩ :=
      top_run answer 487 dec more sig.uPath topMem
    let rBgs := topRawOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
      (chainToMerkle (roundsOn answer 1 dec sig 8))
    have layerFrame (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2430) :
        ht.getMem x = s.getMem x := by
      have ne (v : Word) (hv : 0x2430 ≤ v.toNat) : x ≠ v := by intro h; rw [h] at hx; omega
      rw [topFrame _ (Or.inr (by omega)), bgsKeep _ (Or.inr (Or.inr (by omega)))
        (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
      exact unpackFrame x hx
    have low (x : Word) (h : x.toNat < 0x2000) : ht.getMem x = s.getMem x :=
      (topFrame x (Or.inl h)).trans ((bgsKeep.input x h).trans (inputFrame x h))
    have hdata : HtData ht sig := by
      refine ⟨?_, ?_, ?_, ?_, decodeSig_cleared bytes⟩
      · intro l
        let x := BitVec.ofNat 64 (0x23e0 + 8 * l.val)
        have hl := l.isLt
        have addr : x.toNat = 0x23e0 + 8 * l.val := word_address _ (by omega)
        change ht.getMem x = _
        rw [layerFrame _ (by rw [addr]; omega)]
        exact put_counter msg pk bytes l
      · intro l j
        rw [lowNode_frame low _ (wots_addr_bound l j)]
        exact put_ht_wots msg pk bytes l j
      · intro l j
        rw [layerFrame _ (by fin_cases l <;> decide)]
        exact ht_flag msg pk bytes l j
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
      | none => p.pc = 0x1c8c
      | some root => HtCursor p dec.treeIdx.val 4 root) at done
    have all := (Trace.toV (((before.trans (.ofSteps decomp)).trans bgs).trans topPath)).trans htPath
    have outEq : out = ⟨acceptRoot run.node pk, 491 + run.calls, 491 + run.comps⟩ := by
      change verifyOn answer msg pk sig = _
      unfold verifyOn
      change (if hmsgAccept digest then _ else _) = _
      rw [if_pos accept]
    rw [outEq]
    cases h : run.node with
    | none =>
      have failPc : p.pc = 0x1c8c := by simpa only [h] using done
      obtain ⟨tail, halt, service, code⟩ := halt_reject p failPc
      refine ⟨_, _, _, by omega, by omega, all.trans (.ofSteps tail), ?_⟩
      exact ⟨halt, service, by simpa [h, acceptRoot] using code⟩
    | some root =>
      have st : HtCursor p dec.treeIdx.val 4 root := by simpa only [h] using done
      have pkMem : nodeAt p 0x20 = unpackNode16 pk :=
        (lowNode_frame (fun x hx => (keepHt x (Or.inl hx)).trans (low x hx)) 0x20 (by decide)).trans
          (Prod.ext (unpacked_publicKey_word msg pk bytes 0) (unpacked_publicKey_word msg pk bytes 1))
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
    exact ⟨_, _, _, by omega, by omega, Trace.toV (before.trans (.ofSteps tail)), ⟨halt, service, code⟩⟩

/-! ### Model against the R2a specification -/

private theorem verifyOn_bound (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (verifyOn answer msg pk sig).comps ≤ 2389 := by
  let digest := answer 0 (reqHMsg sig.ctrFts.toNat sig.rand msg)
  let dec := decodeHMsg digest
  let rBgs := topRawOn answer 487 (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath
    (chainToMerkle (roundsOn answer 1 dec sig 8))
  unfold verifyOn
  change VerifyModel.comps (if hmsgAccept digest then _ else _) ≤ 2389
  by_cases accept : hmsgAccept digest = true
  · rw [if_pos accept]
    change 491 + (htOn answer sig dec.treeIdx.val 4 0 491 rBgs).comps ≤ 2389
    have bound := htOn_compressions answer sig dec.treeIdx 4 0 491 rBgs
    rw [show htCap 4 0 = 1898 by decide] at bound
    omega
  · rw [if_neg accept]
    decide

private def htSpec (h : Hash) (sig : Sig) (treeIdx : Nat) :
    (fuel j : Nat) → BitVec 256 → Option (BitVec 256) × Nat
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
    (fuel j i : Nat) (cur : BitVec 256) :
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

private theorem totalHt_spec (h : Hash) (sig : Sig) (treeIdx : Nat) (root : BitVec 256) (pk : PublicKey) :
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
      | some r0 => 545 + match layer 1 r0 with
        | none => 1
        | some r1 => 423 + match layer 2 r1 with
          | none => 1
          | some r2 => 545 + match layer 3 r2 with
            | none => 1
            | some _ => if htLeafIdx treeIdx (3 : Fin 4) < 384 then 364 else 363) := by
  intro ht layer
  have l0 : successfulCalls 0 treeIdx = 545 := rfl
  have l1 : successfulCalls 1 treeIdx = 423 := rfl
  have l2 : successfulCalls 2 treeIdx = 545 := rfl
  have l3 : successfulCalls 3 treeIdx = if htLeafIdx treeIdx (3 : Fin 4) < 384 then 364 else 363 := by
    change 364 - (if (3 : Nat) = 3 ∧ 384 ≤ htLeafIdx treeIdx (3 : Fin 4) then 1 else 0) = _
    by_cases h : htLeafIdx treeIdx (3 : Fin 4) < 384
    · rw [if_pos h, if_neg (by omega : ¬ ((3 : Nat) = 3 ∧ 384 ≤ htLeafIdx treeIdx (3 : Fin 4)))]
    · rw [if_neg h, if_pos ⟨rfl, by omega⟩]
  have step (l : Fin 4) (n : Nat) (r : BitVec 256) :
      htSpec h sig treeIdx (n + 1) l.val r = match layer l r with
      | none => (none, 1)
      | some mid =>
        let tail := htSpec h sig treeIdx n (l.val + 1) mid
        (tail.1, successfulCalls l treeIdx + tail.2) := by
    exact dif_pos l.isLt
  dsimp only [ht]
  rw [show htSpec h sig treeIdx 4 0 root = _ from step 0 3 root]
  cases h0 : layer 0 root with
  | none => simp only [acceptRoot, and_self]
  | some r0 =>
    simp only [l0, show (0 : Fin 4).val + 1 = 1 from rfl]
    rw [show htSpec h sig treeIdx 3 1 r0 = _ from step 1 2 r0]
    cases h1 : layer 1 r0 with
    | none => simp only [acceptRoot, and_self]
    | some r1 =>
      simp only [l1, show (1 : Fin 4).val + 1 = 2 from rfl]
      rw [show htSpec h sig treeIdx 2 2 r1 = _ from step 2 1 r1]
      cases h2 : layer 2 r1 with
      | none => simp only [acceptRoot, and_self]
      | some r2 =>
        simp only [l2, show (2 : Fin 4).val + 1 = 3 from rfl]
        rw [show htSpec h sig treeIdx 1 3 r2 = _ from step 3 0 r2]
        cases h3 : layer 3 r2 <;> simp only [l3, htSpec, Nat.add_zero, acceptRoot, and_self]

private theorem topRawOn_const (h : Hash) (i : Nat) (dec : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) (root : Node129)
    (hr : root = bgsVerifyRoundsF h dec bgs6 bgs7 8) :
    topRawOn (fun _ => h) i (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val uPath (chainToMerkle root) =
      bgsVerifyF h dec uPath bgs6 bgs7 := by
  subst hr
  unfold topRawOn bgsVerifyF
  rw [topOn_const]
  rfl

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
    rw [topRawOn_const h 487 dec sig.uPath sig.bgs6 sig.bgs7 _ (roundsOn_const h 1 dec sig 8)]
    let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    have correct := htOn_correct h sig dec.treeIdx 4 0 491 root
    have shape := totalHt_spec h sig dec.treeIdx.val root pk
    let layer := fun (l : Fin 4) r => v3VerifyHtLayerF h dec.treeIdx.val l (sig.ht l) r
    have finish (r2 : BitVec 256) : acceptRoot (layer 3 r2) pk = (match layer 3 r2 with
        | none => false | some r3 => decide (rawNode r3 = unpackNode16 pk)) := by cases layer 3 r2 <;> rfl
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
              | some r3 => decide (rawNode r3 = unpackNode16 pk))
      simp only [finish]
    · change _ ≤ 491 + (htOn (fun _ => h) sig dec.treeIdx.val 4 0 491 root).calls
      exact (congrArg (fun n => 491 + n) shape.2).symm.le.trans (Nat.add_le_add_left correct.2 491)
  · have no : hmsgAccept digest = false := Bool.eq_false_iff.mpr accept
    change VerifyModel.accepted (if hmsgAccept digest then _ else _) = (if !hmsgAccept digest then _ else _) ∧
        (if !hmsgAccept digest then _ else _) ≤ VerifyModel.calls (if hmsgAccept digest then _ else _)
    rw [no]
    exact ⟨rfl, Nat.le_refl _⟩

/-! ### The whole run on the wire -/

/-- The verifier model on the wire: a non-canonical wire is rejected by the unpack with no hash call. -/
def wireOn (answer : Tape) (msg : Message) (pk : PublicKey) (b : Wire) : VerifyModel :=
  if UnpackSpec.canonical b then verifyOn answer msg pk (R2aSigWire.decodeSig b) else ⟨false, 0, 0⟩

theorem verify_trace (answer : Tape) (msg : Message) (pk : PublicKey) (b : Wire) :
    let out := wireOn answer msg pk b
    ∃ k c t, k < 180000 ∧ c ≤ 566000 ∧
      VTrace image answer 0 (VerifyUnpack.loaded msg pk b) k c out.comps out.calls t ∧ VerifyEnd t out.accepted := by
  intro out
  by_cases hc : UnpackSpec.canonical b
  · have outEq : out = verifyOn answer msg pk (R2aSigWire.decodeSig b) := if_pos hc
    rw [outEq]
    obtain ⟨steps, _, _⟩ := VerifyUnpack.unpack_accept msg pk b hc
    obtain ⟨k, c, t, hk, hcb, path, done⟩ := verify_trace_unpacked answer msg pk b
    have sizes : VerifyUnpack.acceptSteps = 18253 ∧ VerifyUnpack.acceptCycles = 20425 := by
      constructor <;> decide
    refine ⟨_, _, t, ?_, ?_, VTrace.ordinary steps path, done⟩
    · omega
    · omega
  · have outEq : out = ⟨false, 0, 0⟩ := if_neg hc
    rw [outEq]
    obtain ⟨steps, pc⟩ := VerifyUnpack.unpack_reject msg pk b hc
    obtain ⟨tail, halt, service, code⟩ := halt_reject _ pc
    have sizes : VerifyUnpack.rejectSteps = 3071 ∧ VerifyUnpack.rejectCycles = 3614 := by
      constructor <;> decide
    refine ⟨_, _, _, ?_, ?_, VTrace.ofSteps (steps.trans tail), ⟨halt, service, code⟩⟩
    · omega
    · omega

theorem wireOn_const (h : Hash) (msg : Message) (pk : PublicKey) (b : Wire) :
    let out := wireOn (fun _ => h) msg pk b
    out.accepted = (decide (UnpackSpec.canonical b) && v3VerifyStructF h msg pk (R2aSigWire.decodeSig b)) ∧
      (if UnpackSpec.canonical b then verifyCallsF h msg (R2aSigWire.decodeSig b) else 0) ≤ out.calls := by
  by_cases hc : UnpackSpec.canonical b
  · have m := verifyOn_const h msg pk (R2aSigWire.decodeSig b)
    simp only [wireOn, if_pos hc, decide_eq_true hc, Bool.true_and]
    exact m
  · simp only [wireOn, if_neg hc, decide_eq_false hc, Bool.false_and]
    exact ⟨trivial, Nat.le_refl _⟩

private theorem wireOn_bound (answer : Tape) (msg : Message) (pk : PublicKey) (b : Wire) :
    (wireOn answer msg pk b).comps ≤ 2389 := by
  unfold wireOn
  split
  · exact verifyOn_bound _ _ _ _
  · exact Nat.zero_le _

private theorem verify_run_summary (h : Hash) (msg : Message) (pk : PublicKey) (sig : Wire) :
    let p := Images.submission.run .verify (msg, pk, sig)
    (evalWithAnswerFn h p).output =
      (if (decide (UnpackSpec.canonical sig) && v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
        then some () else none) ∧
    (evalWithAnswerFn h p).cycles ≤ 584000 ∧
    (evalWithAnswerFn h p).compressions ≤ 2389 ∧
    (if UnpackSpec.canonical sig then verifyCallsF h msg (R2aSigWire.decodeSig sig) else 0) ≤ hashCalls h p := by
  intro p
  let out := wireOn (fun _ => h) msg pk sig
  obtain ⟨k, c, t, hk, hc, path, done⟩ := verify_trace (fun _ => h) msg pk sig
  have model := wireOn_const h msg pk sig
  have hb : out.comps ≤ 2389 := wireOn_bound _ _ _ _
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have finish := execute_halt fuel done.ecall done.service
  have evaluated := path.evaluate (fuel + 1)
  rw [steps, finish] at evaluated
  unfold p Submission.run
  simp only [evalWithAnswerFn_bind, hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .verify) CYCLE_LIMIT
    (initialState Images.submission .verify (msg, pk, sig))) = _ ∧
    hashCalls h (execute (Images.submission.image .verify) CYCLE_LIMIT
      (initialState Images.submission .verify (msg, pk, sig))) = _ at evaluated
  rw [evaluated.1, evaluated.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← model.1, done.code]
    cases out.accepted <;> rfl
  · change c + 1 ≤ 584000
    omega
  · change out.comps + 0 ≤ 2389
    simpa only [Nat.add_zero] using hb
  · simpa only [hashCalls_pure, Nat.add_zero] using model.2

theorem output_eq (h : Hash) (msg : Message) (pk : PublicKey) (sig : Wire) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if (decide (UnpackSpec.canonical sig) && v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
        then some () else none :=
  (verify_run_summary h msg pk sig).1

theorem cycles_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Wire) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).cycles ≤ 584000 :=
  (verify_run_summary h msg pk sig).2.1

theorem compressions_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Wire) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).compressions ≤ 2389 :=
  (verify_run_summary h msg pk sig).2.2.1

theorem calls_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Wire) :
    (if UnpackSpec.canonical sig then verifyCallsF h msg (R2aSigWire.decodeSig sig) else 0) ≤
      hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  (verify_run_summary h msg pk sig).2.2.2

/-- Every HASH query of a verifier run reads at most seven blocks, for every answer tape. -/
theorem queries_bounded (msg : Message) (pk : PublicKey) (sig : Wire) :
    R2a.Spec.AllQueriesBounded (Images.submission.run .verify (msg, pk, sig)) := by
  unfold Submission.run
  apply R2a.Spec.allQueriesBounded_bind _ (fun _ => R2a.Spec.allQueriesBounded_pure _)
  apply R2aVerifyCommon.allQueriesBounded_of_tapes _ 0
  intro answer
  obtain ⟨k, c, t, hk, _, path, done⟩ := verify_trace answer msg pk sig
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  change R2aVerifyCommon.boundedOn (execute (Images.submission.image .verify) CYCLE_LIMIT
    (initialState Images.submission .verify (msg, pk, sig))) answer 0 = true
  rw [← steps]
  apply path.boundedOn
  rw [execute_halt fuel done.ecall done.service]
  rfl

end ShrincsGolfCandidate.V3.VerifyRun
