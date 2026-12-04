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
    maskedNode (nodeAt s (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) = node129To128 ((sig.ht l).wots j)
  trits : ∀ (l : Fin 4) (j : Fin (htL l)),
    s.getMem (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))) = topBit64 ((sig.ht l).wots j).2.2
  auth : ∀ (l : Fin 4) (j : Fin (htH l)),
    nodeAt s (BitVec.ofNat 64 (authBase l + 16 * j.val)) = (sig.ht l).auth j

structure HtCursor (s : MachineState) (treeIdx n : Nat) (cur : Node) : Prop where
  pc : s.pc = 0x1aa0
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

private theorem trit_addr_bound (l : Fin 4) (j : Fin (htL l)) :
    0x24f0 ≤ 0x2500 + 8 * (htTritOff l + j.val) ∧ 0x2500 + 8 * (htTritOff l + j.val) < 0x3800 := by
  have hj := j.isLt
  have all : htTritOff l + htL l ≤ 140 := by fin_cases l <;> decide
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
    rw [mem _ (Or.inr (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))]
    exact data.ctr l
  · intro l j
    rw [lowNode_frame (fun a h => mem a (Or.inl h)) _ (wots_addr_bound l j)]
    exact data.wots l j
  · intro l j
    have hb := trit_addr_bound l j
    rw [mem _ (Or.inr (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))]
    exact data.trits l j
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
    if hj : j < 4 then acceptedCalls ⟨j, hj⟩ + 1 + htH ⟨j, hj⟩ + 13 + htCap n (j + 1) else 0

theorem htOn_compressions (answer : Tape) (sig : Sig) (treeIdx : Fin BgsCode.HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : Node) : (htOn answer sig treeIdx.val fuel j i cur).comps ≤ htCap fuel j := by
  induction fuel generalizing j i cur with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [htOn, htCap]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      let l : Fin 4 := ⟨j, hj⟩
      have cap0 := (layerOn_bounds answer i treeIdx l (sig.ht l) cur).2.1
      have hsucc : successfulCalls l treeIdx.val ≤ acceptedCalls l + 1 + htH l := by
        unfold successfulCalls; omega
      have cap : (layerOn answer i treeIdx.val l (sig.ht l) cur).comps ≤ acceptedCalls l + 1 + htH l + 13 :=
        cap0.trans (by omega)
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
    ∃ k c t, k ≤ 25000 * fuel ∧ c ≤ 105000 * fuel ∧ Trace image answer i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x20bc | some root => HtCursor t treeIdx 4 root) ∧ HtFrame s t := by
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
      layer_run answer i treeIdx ht l (sig.ht l) first (data.wots l) (data.trits l) (data.auth l)
    have hOut : out = match (generalizing := false) layer.node with
        | none => ⟨none, layer.calls, layer.comps⟩
        | some root =>
          let tail := htOn answer sig treeIdx fuel (j + 1) (i + layer.calls) root
          ⟨tail.node, layer.calls + tail.calls, layer.comps + tail.comps⟩ := by
      change htOn answer sig treeIdx (fuel + 1) j i cur = _
      rw [htOn, dif_pos l.isLt]
    change Trace image answer i s k c layer.comps layer.calls u at path
    change (match (generalizing := false) layer.node with
      | none => u.pc = 0x20bc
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

shrincs_block finalBranch := pathRun {} image 0x2094 3 0x1aa0 (pin SymState.init .x8 4)
shrincs_block compareLo := symRunAux {} (Images.verifyCode.drop 1061) 0x2094 4 (pin SymState.init .x3 0x2200)
shrincs_block compareHi := symRunAux {} (Images.verifyCode.drop 1065) 0x20a4 3 (pin (pin SymState.init .x3 0x2200) .x6 32)
shrincs_block acceptHalt := pathRun {} image 0 3 0x20b0 SymState.init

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
    (codeAt_drop image 0x2094 1061 rfl (by decide)) trivial (pin_entry (init_entry b rfl) st.dst)
  have lo : m.pc = if root.1 = p.1 then 0x20a4 else 0x20bc := by
    change (if s.getMem 0x2240 != s.getMem 0x20 then (0x20bc : Word) else 0x20a4) = _
    rw [show s.getMem 0x2240 = root.1 from congrArg Prod.fst st.root,
      show s.getMem 0x20 = p.1 from congrArg Prod.fst pub]
    by_cases h : root.1 = p.1 <;> simp [h]
  by_cases loEq : root.1 = p.1
  · let n := compareHi.res.toState m
    have readHi : Steps image m 3 3 n := block_steps compareHi
      (codeAt_drop image 0x20a4 1065 rfl (by decide)) trivial
      (pin_entry (pin_entry (init_entry m (lo.trans (if_pos loEq))) (show m.getReg .x3 = 0x2200 from rfl))
        (show m.getReg .x6 = 32 from rfl))
    have hi : n.pc = if root.2 = p.2 then 0x20b0 else 0x20bc := by
      change (if s.getMem 0x2248 != s.getMem 0x28 then (0x20bc : Word) else 0x20b0) = _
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

private def acceptRoot (node : Option Node) (pk : PublicKey) : Bool :=
  match node with
  | none => false
  | some root => decide (root = unpackNode16 pk)

structure VerifyModel where
  accepted : Bool
  calls : Nat
  comps : Nat

def verifyOn (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) : VerifyModel :=
  if !sig.validTrits then ⟨false, 0, 0⟩
  else
    let search := hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0
    match search.found with
    | none => ⟨false, search.calls, search.calls⟩
    | some (_, digest) =>
      let dec := decodeHMsg digest
      let beforeTop := roundsOn answer search.calls dec sig 8
      let rBgs := topOn answer (search.calls + 486) (BitVec.ofNat 64 dec.treeIdx.val)
        dec.uIdx.val sig.uPath (node129RootTo128 beforeTop) 4
      let ht := htOn answer sig dec.treeIdx.val 4 0 (search.calls + 490) rBgs
      ⟨acceptRoot ht.node pk, search.calls + 490 + ht.calls, search.calls + 490 + ht.comps⟩

private theorem loaded_node (msg : Message) (pk : PublicKey) (bytes : Bytes 2935)
    (off : Nat) (align : off % 8 = 0) (inside : off + 8 < 2935) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + off)) = nodeOfBytes bytes off := by
  apply Prod.ext
  · exact signature_word msg pk bytes off align (by omega)
  · change (loaded msg pk bytes).getMem (BitVec.ofNat 64 (0x80 + off) + BitVec.ofNat 64 8) = _
    rw [ofNat64_add, Nat.add_assoc]
    exact signature_word msg pk bytes (off + 8) (by omega) inside

private theorem masked_nodeOfBytes (bytes : Bytes 2935) (off : Nat) (tr : Fin 3) :
    maskedNode (nodeOfBytes bytes off) = node129To128 (node129OfBytes bytes off tr) := by
  apply Prod.ext
  · rfl
  · change ((bytes.extractLsb' (8 * (off + 8)) 64 <<< (1 : Nat)) >>> (1 : Nat)) =
      (bytes.extractLsb' (8 * (off + 8)) 63).zeroExtend 64
    rw [word_lo63_shift, extract_extract _ _ 0 64 63 (by decide), Nat.add_zero]

private theorem loaded_pk (msg : Message) (pk : PublicKey) (bytes : Bytes 2935) :
    nodeAt (loaded msg pk bytes) 0x20 = unpackNode16 pk :=
  Prod.ext (publicKey_word msg pk bytes 0) (publicKey_word msg pk bytes 1)

private theorem put_top_auth (msg : Message) (pk : PublicKey) (bytes : Bytes 2935) (j : Fin 4) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x90 + 16 * j.val)) = (decodeSig bytes).uPath j := by
  have hj := j.isLt
  change nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + 16 + 16 * j.val)) = _
  rw [Nat.add_assoc]
  exact loaded_node msg pk bytes _ (by omega) (by omega)

private theorem put_ht_wots (msg : Message) (pk : PublicKey) (bytes : Bytes 2935)
    (l : Fin 4) (j : Fin (htL l)) :
    maskedNode (nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (0x80 + htSigOff l + 16 * j.val))) =
      node129To128 (((decodeSig bytes).ht l).wots j) := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l ≤ 2935 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  rw [Nat.add_assoc, loaded_node msg pk bytes _ (by omega) (by omega)]
  fin_cases l <;> exact masked_nodeOfBytes bytes _ _

private theorem ht_trit_eq (bytes : Bytes 2935) (l : Fin 4) (j : Fin (htL l)) :
    sigTritAt bytes (htTritOff l + j.val) = (((decodeSig bytes).ht l).wots j).2.2 := by
  fin_cases l <;> rfl

private theorem put_ht_auth (msg : Message) (pk : PublicKey) (bytes : Bytes 2935)
    (l : Fin 4) (j : Fin (htH l)) :
    nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (authBase l + 16 * j.val)) =
      ((decodeSig bytes).ht l).auth j := by
  have hj := j.isLt
  have room : htSigOff l + 16 * htL l + 16 * htH l ≤ 2935 := by fin_cases l <;> decide
  have aligned : htSigOff l % 8 = 0 := by fin_cases l <;> decide
  unfold authBase
  rw [show 0x80 + htSigOff l + 16 * htL l + 16 * j.val =
    0x80 + (htSigOff l + 16 * htL l + 16 * j.val) by omega]
  exact loaded_node msg pk bytes (htSigOff l + 16 * htL l + 16 * j.val) (by omega) (by omega)

private theorem put_round_guard (msg : Message) (pk : PublicKey) (bytes : Bytes 2935) (r : Fin 8) :
    sigNode128At (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r)) = node129To128 (roundGuard (decodeSig bytes) r) := by
  have hr := r.isLt
  have h := loaded_node msg pk bytes (80 + 112 * r.val) (by omega) (by omega)
  change maskedNode (nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r))) = _
  rw [show roundPtr r = 0x80 + (80 + 112 * r.val) by unfold roundPtr; omega, h]
  unfold roundGuard
  by_cases ri : r.val < 7
  · rw [dif_pos ri]
    exact masked_nodeOfBytes bytes _ _
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    exact masked_nodeOfBytes bytes _ _

private theorem put_round_edge (msg : Message) (pk : PublicKey) (bytes : Bytes 2935)
    (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    sigNode128At (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1))) =
      node129To128 (roundAuth (decodeSig bytes) r j) := by
  have hr := r.isLt
  have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
  change maskedNode (nodeAt (loaded msg pk bytes) (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1)))) = _
  rw [show roundPtr r + 16 * (j + 1) = 0x80 + (80 + 112 * r.val + 16 + 16 * j) by unfold roundPtr; omega,
    loaded_node msg pk bytes _ (by omega) (by omega)]
  unfold roundAuth
  by_cases ri : r.val < 7
  · rw [dif_pos ri, dif_pos jb]
    exact masked_nodeOfBytes bytes _ _
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rw [dif_pos (show j < 5 from hj)]
    exact masked_nodeOfBytes bytes _ _

private theorem round_guard_trit (bytes : Bytes 2935) (r : Fin 8) :
    sigTritAt bytes (7 * r.val) = (roundGuard (decodeSig bytes) r).2.2 := by
  unfold roundGuard
  by_cases ri : r.val < 7
  · rw [dif_pos ri]; rfl
  · rw [dif_neg ri]
    have he : r = 7 := Fin.ext (by omega)
    subst r
    rfl

private theorem round_edge_trit (bytes : Bytes 2935) (r : Fin 8) (j : Nat) (hj : j < bgsDepth r.val) :
    sigTritAt bytes (7 * r.val + (j + 1)) = (roundAuth (decodeSig bytes) r j).2.2 := by
  unfold roundAuth
  by_cases ri : r.val < 7
  · have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
    rw [dif_pos ri, dif_pos jb, show 7 * r.val + (j + 1) = 7 * r.val + 1 + j by omega]
    rfl
  · rw [dif_neg ri]
    have hr7 : r.val = 7 := by omega
    have hj5 : j < 5 := by rw [hr7] at hj; exact hj
    rw [hr7, show 7 * 7 + (j + 1) = 50 + j by omega]
    have he : r = 7 := Fin.ext hr7
    subst r
    rw [dif_pos hj5]
    rfl

private theorem word_address (a : Nat) (h : a < 0x4000) : (BitVec.ofNat 64 a).toNat = a :=
  Nat.mod_eq_of_lt (lt_trans h (by decide))

set_option linter.constructorNameAsVariable false in
theorem verify_trace (answer : Tape) (msg : Message) (pk : PublicKey) (bytes : Bytes 2935) :
    let out := verifyOn answer msg pk (decodeSig bytes)
    ∃ k c t, k < 150000 ∧ c + 20 ≤ 586600 ∧
      Trace image answer 0 (Selective2933Loader.afterLui (loaded msg pk bytes)) k c out.comps out.calls t ∧
        VerifyEnd t out.accepted := by
  intro out
  let sig := decodeSig bytes
  let search := hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0
  let s := loaded msg pk bytes
  obtain ⟨ki, ci, t0, hki, hci, pInput, nextInput⟩ := verify_input_run answer msg pk bytes
  by_cases hvalid : sig.validTrits = true
  · rw [if_pos hvalid] at nextInput
    have outValid : out = match search.found with
        | none => ⟨false, search.calls, search.calls⟩
        | some (_, digest) =>
          let dec := decodeHMsg digest
          let beforeTop := roundsOn answer search.calls dec sig 8
          let rBgs := topOn answer (search.calls + 486) (BitVec.ofNat 64 dec.treeIdx.val)
            dec.uIdx.val sig.uPath (node129RootTo128 beforeTop) 4
          let ht := htOn answer sig dec.treeIdx.val 4 0 (search.calls + 490) rBgs
          ⟨acceptRoot ht.node pk, search.calls + 490 + ht.calls, search.calls + 490 + ht.comps⟩ := by
      change verifyOn answer msg pk sig = _
      unfold verifyOn
      simp [hvalid, search]
    cases hfound : search.found with
    | none =>
      have hf' : (hmsgSearchOn answer 0 (8 * (decodeSig bytes).ctrFts.toNat) (decodeSig bytes).rand msg 8 0).found = none := hfound
      rw [hf'] at nextInput
      have pc0 : t0.pc = 0x20bc := nextInput
      have pInput' : Trace image answer 0 (Selective2933Loader.afterLui s) ki ci search.calls search.calls t0 := by
        rw [if_pos hvalid] at pInput; exact pInput
      obtain ⟨tail, halt, service, code⟩ := halt_reject t0 pc0
      rw [outValid, hfound]
      exact ⟨_, _, _, by omega, by omega, pInput'.trans (.ofSteps tail), ⟨halt, service, code⟩⟩
    | some pair =>
      rcases pair with ⟨a, digest⟩
      have hf' : (hmsgSearchOn answer 0 (8 * (decodeSig bytes).ctrFts.toNat) (decodeSig bytes).rand msg 8 0).found = some (a, digest) := hfound
      rw [hf'] at nextInput
      have hdec : t0.pc = 0x13dc ∧ DigestDecoded t0 digest ∧ hmsgAccept digest = true ∧
          t0.getReg .x31 = 0x2000 ∧ t0.getReg .x3 = 0x2200 ∧
          (∀ l : Fin 4, t0.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
            BitVec.ofNat 64 (sig.ht l).ctr.toNat) ∧
          (∀ j : Fin 140, t0.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) =
            topBit64 (sigTritAt bytes j.val)) ∧
          (∀ a : Word, a.toNat < 0x2000 → t0.getMem a = s.getMem a) := nextInput
      obtain ⟨pc0, decT, acc, x31_0, x3_0, mht0, mtrits0, flow0⟩ := hdec
      let dec := decodeHMsg digest
      have pInput' : Trace image answer 0 (Selective2933Loader.afterLui s) ki ci search.calls search.calls t0 := by
        rw [if_pos hvalid] at pInput; exact pInput
      have startRound : RoundsCursor t0 dec 0 (0, 0, 0) :=
        ⟨decT.pc, x31_0, x3_0, decT.tree, decT.owner, decT.roundReg,
          Prod.ext decT.childLo decT.childHi, decT.childTop⟩
      have sigmem : RoundSigMemory t0 sig := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r
          have hr := r.isLt
          have lo := flow0 (BitVec.ofNat 64 (roundPtr r)) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold roundPtr; omega)]; unfold roundPtr; omega)
          have hi : t0.getMem (BitVec.ofNat 64 (roundPtr r) + 8#64) = s.getMem (BitVec.ofNat 64 (roundPtr r) + 8#64) := by
            rw [ofNat64_add]; exact flow0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold roundPtr; omega)]; unfold roundPtr; omega)
          change (t0.getMem _, (t0.getMem _ <<< (1 : Nat)) >>> (1 : Nat)) = _
          rw [show (8 : Word) = 8#64 from rfl, lo, hi]
          exact put_round_guard msg pk bytes r
        · intro r j hj
          have hr := r.isLt
          have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
          have lo := flow0 (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1))) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold roundPtr; omega)]; unfold roundPtr; omega)
          have hi : t0.getMem (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1)) + 8#64) =
              s.getMem (BitVec.ofNat 64 (roundPtr r + 16 * (j + 1)) + 8#64) := by
            rw [ofNat64_add]; exact flow0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold roundPtr; omega)]; unfold roundPtr; omega)
          change (t0.getMem _, (t0.getMem _ <<< (1 : Nat)) >>> (1 : Nat)) = _
          rw [show (8 : Word) = 8#64 from rfl, lo, hi]
          exact put_round_edge msg pk bytes r j hj
        · intro r
          have hr := r.isLt
          rw [mtrits0 ⟨7 * r.val, by omega⟩, round_guard_trit]
        · intro r j hj
          have hr := r.isLt
          have jb : j < 6 := by unfold bgsDepth at hj; split_ifs at hj <;> omega
          rw [mtrits0 ⟨7 * r.val + (j + 1), by omega⟩, round_edge_trit bytes r j hj]
      obtain ⟨kr, cr, top, krb, crb, bgs, more, bgsKeep⟩ :=
        rounds_run answer search.calls dec sig startRound decT.leaf decT.codeword sigmem 8 (by decide)
      have hrc8 : roundsCalls 8 = 486 := by decide
      rw [hrc8] at bgs
      have bgsLow (x : Word) (h : x.toNat < 0x2000) : top.getMem x = s.getMem x :=
        (bgsKeep x (Or.inl h) (by intro e; rw [e] at h; revert h; decide)
          (by intro e; rw [e] at h; revert h; decide)
          (by intro e; rw [e] at h; revert h; decide)
          (by intro e; rw [e] at h; revert h; decide)).trans (flow0 x h)
      have topMem (j : Fin 4) : nodeAt top (BitVec.ofNat 64 (0x90 + 16 * j.val)) = sig.uPath j := by
        have h := j.isLt
        rw [lowNode_frame bgsLow _ (by omega)]
        exact put_top_auth msg pk bytes j
      obtain ⟨kt, ct, ht, ktb, ctb, topPath, htPc, htSrc, htDst, htLayer, htTree, htRoot, topFrm⟩ :=
        top_run answer (search.calls + 486) dec more sig.uPath topMem
      let beforeTop := roundsOn answer search.calls dec sig 8
      let rBgs := topOn answer (search.calls + 486) (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val
        sig.uPath (node129RootTo128 beforeTop) 4
      have low (x : Word) (h : x.toNat < 0x2000) : ht.getMem x = s.getMem x :=
        (topFrm x (Or.inl h)).trans (bgsLow x h)
      have keepHigh (x : Word) (hx : 0x23e0 ≤ x.toNat ∧ x.toNat < 0x2408 ∨
          0x2500 ≤ x.toNat ∧ x.toNat < 0x2960) : ht.getMem x = t0.getMem x := by
        have h2260 : 0x2260 ≤ x.toNat := by omega
        have h2318 : 0x2318 ≤ x.toNat := by omega
        have ne1 : x ≠ 0x24b8 := by intro e; rw [e] at hx; revert hx; decide
        have ne2 : x ≠ 0x24c0 := by intro e; rw [e] at hx; revert hx; decide
        have ne3 : x ≠ 0x24d0 := by intro e; rw [e] at hx; revert hx; decide
        have ne4 : x ≠ 0x24d8 := by intro e; rw [e] at hx; revert hx; decide
        exact (topFrm x (Or.inr h2260)).trans (bgsKeep x (Or.inr (Or.inr h2318)) ne1 ne2 ne3 ne4)
      have hdata : HtData ht sig := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro l
          have hl := l.isLt
          have addr : (BitVec.ofNat 64 (0x23e0 + 8 * l.val)).toNat = 0x23e0 + 8 * l.val := word_address _ (by omega)
          rw [keepHigh _ (Or.inl (by rw [addr]; omega))]
          exact mht0 l
        · intro l j
          rw [lowNode_frame low _ (wots_addr_bound l j)]
          exact put_ht_wots msg pk bytes l j
        · intro l j
          have hb := trit_addr_bound l j
          have ha : htTritOff l + j.val < 140 := by
            have hj := j.isLt; have := (by fin_cases l <;> decide : htTritOff l + htL l ≤ 140); omega
          have addr : (BitVec.ofNat 64 (0x2500 + 8 * (htTritOff l + j.val))).toNat =
              0x2500 + 8 * (htTritOff l + j.val) := word_address _ (by omega)
          rw [keepHigh _ (Or.inr (by rw [addr]; omega)),
            mtrits0 ⟨htTritOff l + j.val, ha⟩, ht_trit_eq]
        · intro l j
          rw [lowNode_frame low _ (auth_addr_bound l j)]
          exact put_ht_auth msg pk bytes l j
      have htHead : HtCursor ht dec.treeIdx.val 0 rBgs := by
        refine ⟨htPc, htSrc, htDst, htLayer, ?_, htRoot⟩
        intro l h
        have eq : l = 0 := Fin.ext h
        subst l
        simpa only [layerShift, pow_zero, Nat.div_one] using htTree
      have htBound : dec.treeIdx.val < 2 ^ 37 := dec.treeIdx.isLt.trans (by decide : BgsCode.HT_TOTAL_TREES < 2 ^ 37)
      obtain ⟨kh, ch, p, khb, chb, htPath, done, keepHt⟩ :=
        ht_path answer sig dec.treeIdx.val htBound 4 0 (search.calls + 490) (by decide) htHead hdata
      let run := htOn answer sig dec.treeIdx.val 4 0 (search.calls + 490) rBgs
      change (match (generalizing := false) run.node with
        | none => p.pc = 0x20bc
        | some root => HtCursor p dec.treeIdx.val 4 root) at done
      let bgs' : Trace image answer (0 + search.calls) t0 kr cr 486 486 top := by
        simpa only [Nat.zero_add] using bgs
      let topPath' : Trace image answer (0 + (search.calls + 486)) top kt ct 4 4 ht := by
        simpa only [Nat.zero_add] using topPath
      let htPath' : Trace image answer (0 + (search.calls + 486 + 4)) ht kh ch run.comps run.calls p := by
        simpa only [Nat.zero_add, Nat.add_assoc] using htPath
      have all := ((pInput'.trans bgs').trans topPath').trans htPath'
      rw [outValid, hfound]
      dsimp only
      cases h : run.node with
      | none =>
        have failPc : p.pc = 0x20bc := by simpa only [h] using done
        obtain ⟨tail, halt, service, code⟩ := halt_reject p failPc
        refine ⟨_, _, _, by omega, by omega,
          (all.trans (.ofSteps tail)).costs rfl rfl (by dsimp only [run, dec, rBgs, beforeTop]; omega)
            (by dsimp only [run, dec, rBgs, beforeTop]; omega), ?_⟩
        exact ⟨halt, service, by simpa [h, acceptRoot] using code⟩
      | some root =>
        have st : HtCursor p dec.treeIdx.val 4 root := by simpa only [h] using done
        have pkMem : nodeAt p 0x20 = unpackNode16 pk :=
          (lowNode_frame (fun x hx => (keepHt x (Or.inl hx)).trans (low x hx)) 0x20 (by decide)).trans (loaded_pk msg pk bytes)
        obtain ⟨kf, t, kfb, finish, halt⟩ := final_pk st pk pkMem
        refine ⟨_, _, t, by omega, by omega,
          (all.trans (.ofSteps finish)).costs rfl rfl (by dsimp only [run, dec, rBgs, beforeTop]; omega)
            (by dsimp only [run, dec, rBgs, beforeTop]; omega), ?_⟩
        simpa only [h, acceptRoot] using halt
  · rw [if_neg hvalid] at pInput nextInput
    have hfalse : sig.validTrits = false := Bool.eq_false_iff.mpr hvalid
    have outInvalid : out = ⟨false, 0, 0⟩ := by
      change verifyOn answer msg pk sig = _
      unfold verifyOn
      simp [hfalse]
    obtain ⟨tail, halt, service, code⟩ := halt_reject t0 nextInput
    rw [outInvalid]
    exact ⟨_, _, _, by omega, by omega, pInput.trans (.ofSteps tail), ⟨halt, service, code⟩⟩

private theorem verifyOn_bound (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Sig) :
    (verifyOn answer msg pk sig).comps ≤ 2405 := by
  let search := hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0
  have hsLe : search.calls ≤ 8 := by
    have gen (fuel off j : Nat) : (hmsgSearchOn answer j (8 * sig.ctrFts.toNat) sig.rand msg fuel off).calls ≤ fuel := by
      induction fuel generalizing off j with
      | zero => rfl
      | succ fuel ih =>
        rw [hmsgSearchOn]
        dsimp only
        split
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · have := ih (off + 1) (j + 1); dsimp only; omega
    exact gen 8 0 0
  unfold verifyOn
  by_cases hvalid : sig.validTrits = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfound : (hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0).found with
    | none => exact hsLe.trans (by decide)
    | some pair =>
      rcases pair with ⟨_, digest⟩
      dsimp only
      let dec := decodeHMsg digest
      let beforeTop := roundsOn answer (hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0).calls dec sig 8
      let rBgs := topOn answer ((hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0).calls + 486)
        (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val sig.uPath (node129RootTo128 beforeTop) 4
      have bound := htOn_compressions answer sig dec.treeIdx 4 0
        ((hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0).calls + 490) rBgs
      rw [show htCap 4 0 = 1907 by decide] at bound
      change (hmsgSearchOn answer 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0).calls + 490 +
        (htOn answer sig dec.treeIdx.val 4 0 _ rBgs).comps ≤ 2405
      dsimp only [search] at hsLe
      omega
  · have hfalse : sig.validTrits = false := Bool.eq_false_iff.mpr hvalid
    simp [hfalse]

private def htSpec (h : Hash) (sig : Sig) (treeIdx : Nat) : (fuel j : Nat) → Node → Option Node × Nat
  | 0, _, cur => (some cur, 0)
  | fuel + 1, j, cur =>
    if hj : j < 4 then
      let l : Fin 4 := ⟨j, hj⟩
      let lf := htLeafIdx treeIdx l
      let ta := htTreeAddr treeIdx l
      let s := findCtrSteps (fun c => wotsAcceptAns l (h (reqWotsDigest l.val lf c ta cur)))
        8 (8 * (sig.ht l).ctr.toNat)
      match v3VerifyHtLayerF h treeIdx l (sig.ht l) cur with
      | none => (none, s)
      | some mid =>
        let tail := htSpec h sig treeIdx fuel (j + 1) mid
        (tail.1, s + successfulCalls l treeIdx + tail.2)
    else (some cur, 0)

private theorem htOn_correct (h : Hash) (sig : Sig) (treeIdx : Fin BgsCode.HT_TOTAL_TREES)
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
      have bounds := layerOn_bounds (fun _ => h) i ⟨treeIdx.val, treeIdx.isLt⟩ l (sig.ht l) cur
      have hs := (digestSearchOn_const h i l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l)
        cur 8 (8 * (sig.ht l).ctr.toNat)).2
      change HtResult.node (match step.node with | none => _ | some _ => _) = _ ∧
        _ ≤ HtResult.calls (match step.node with | none => _ | some _ => _)
      rw [← correct]
      cases out : step.node with
      | none =>
        refine ⟨rfl, ?_⟩
        dsimp only [step, layerOn] at out ⊢
        cases hd : (digestSearchOn (fun _ => h) i l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l)
            cur 8 (8 * (sig.ht l).ctr.toNat)).1 with
        | none =>
          dsimp only [l] at hs
          simp only
          exact hs.ge
        | some p =>
          dsimp only [l] at hs
          simp only [← hs]
          omega
      | some mid =>
        have thisStep : step.calls =
            findCtrSteps (fun c => wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx treeIdx.val l) c
              (htTreeAddr treeIdx.val l) cur))) 8 (8 * (sig.ht l).ctr.toNat) +
              successfulCalls l treeIdx.val := by
          rw [bounds.2.2 (by rw [out]; rfl), hs]
        obtain ⟨node, rest⟩ := ih (j + 1) (i + step.calls) mid
        exact ⟨node, thisStep ▸ Nat.add_le_add_left rest _⟩
    · rw [dif_neg hj, dif_neg hj]
      exact ⟨rfl, Nat.le_refl _⟩

private theorem totalHt_spec (h : Hash) (sig : Sig) (treeIdx : Nat) (root : Node) (pk : PublicKey) :
    let ht := htSpec h sig treeIdx 4 0 root
    let layer := fun (l : Fin 4) r => v3VerifyHtLayerF h treeIdx l (sig.ht l) r
    let sCtr := fun (l : Fin 4) r => findCtrSteps (fun c =>
      wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx treeIdx l) c (htTreeAddr treeIdx l) r)))
      8 (8 * (sig.ht l).ctr.toNat)
    (acceptRoot ht.1 pk = match layer 0 root with
      | none => false
      | some r0 => match layer 1 r0 with
        | none => false
        | some r1 => match layer 2 r1 with
          | none => false
          | some r2 => acceptRoot (layer 3 r2) pk) ∧
    (ht.2 = sCtr 0 root + match layer 0 root with
      | none => 0
      | some r0 => 474 + sCtr 1 r0 + match layer 1 r0 with
        | none => 0
        | some r1 => 428 + sCtr 2 r1 + match layer 2 r1 with
          | none => 0
          | some r2 => 544 + sCtr 3 r2 + match layer 3 r2 with
            | none => 0
            | some _ => if htLeafIdx treeIdx 3 < 256 then 409 else 408) := by
  intro ht layer sCtr
  have l0 : successfulCalls 0 treeIdx = 474 := rfl
  have l1 : successfulCalls 1 treeIdx = 428 := rfl
  have l2 : successfulCalls 2 treeIdx = 544 := rfl
  have l3 : successfulCalls 3 treeIdx = if htLeafIdx treeIdx 3 < 256 then 409 else 408 := by
    change 399 + 1 + (9 - if (3 : Nat) = 3 ∧ 256 ≤ htLeafIdx treeIdx 3 then 1 else 0) = _
    by_cases hlt : htLeafIdx treeIdx 3 < 256
    · rw [if_pos hlt, if_neg (by omega)]
    · rw [if_neg hlt, if_pos ⟨rfl, by omega⟩]
  have step (l : Fin 4) (n : Nat) (r : Node) :
      htSpec h sig treeIdx (n + 1) l.val r = match layer l r with
      | none => (none, sCtr l r)
      | some mid =>
        let tail := htSpec h sig treeIdx n (l.val + 1) mid
        (tail.1, sCtr l r + successfulCalls l treeIdx + tail.2) := by
    exact dif_pos l.isLt
  dsimp only [ht]
  rw [show htSpec h sig treeIdx 4 0 root = _ from step 0 3 root]
  cases h0 : layer 0 root with
  | none => simp only [acceptRoot, Nat.add_zero, and_self]
  | some r0 =>
    simp only [l0, show (0 : Fin 4).val + 1 = 1 from rfl]
    rw [show htSpec h sig treeIdx 3 1 r0 = _ from step 1 2 r0]
    cases h1 : layer 1 r0 with
    | none => simp only [acceptRoot, Nat.add_zero, Nat.add_assoc, and_self]
    | some r1 =>
      simp only [l1, show (1 : Fin 4).val + 1 = 2 from rfl]
      rw [show htSpec h sig treeIdx 2 2 r1 = _ from step 2 1 r1]
      cases h2 : layer 2 r1 with
      | none => simp only [acceptRoot, Nat.add_zero, Nat.add_assoc, and_self]
      | some r2 =>
        simp only [l2, show (2 : Fin 4).val + 1 = 3 from rfl]
        rw [show htSpec h sig treeIdx 1 3 r2 = _ from step 3 0 r2]
        cases h3 : layer 3 r2 <;>
          simp only [l3, htSpec, Nat.add_zero, Nat.add_assoc, acceptRoot, and_self]

theorem verifyOn_const (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let out := verifyOn (fun _ => h) msg pk sig
    out.accepted = v3VerifyStructF h msg pk sig ∧ verifyCallsF h msg sig ≤ out.calls := by
  unfold verifyOn v3VerifyStructF verifyCallsF
  by_cases hvalid : sig.validTrits = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hs := hmsgSearchOn_const h 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0
    rw [Nat.add_zero] at hs
    let search := hmsgSearchOn (fun _ => h) 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0
    unfold findGroupCtr
    cases hf : (hmsgSearchOn (fun _ => h) 0 (8 * sig.ctrFts.toNat) sig.rand msg 8 0).found with
    | none =>
      have hnone : findCtrAux (fun c => hmsgAccept (h (reqHMsg c sig.rand msg))) 8 (8 * sig.ctrFts.toNat) = none := by
        simpa [search, hf] using hs.1.symm
      rw [hnone]
      dsimp only
      exact ⟨rfl, hs.2.1.ge⟩
    | some pair =>
      rcases pair with ⟨ctrFts, digest⟩
      have hsome : findCtrAux (fun c => hmsgAccept (h (reqHMsg c sig.rand msg))) 8 (8 * sig.ctrFts.toNat) = some ctrFts := by
        simpa [search, hf] using hs.1.symm
      have hdig : digest = h (reqHMsg ctrFts sig.rand msg) := (hs.2.2 ctrFts digest hf).1
      rw [hsome, hdig]
      dsimp only
      let dec := decodeHMsg (h (reqHMsg ctrFts sig.rand msg))
      rw [roundsOn_const, topOn_const]
      let root := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
      have correct := htOn_correct h sig dec.treeIdx 4 0 (search.calls + 490) root
      have shape := totalHt_spec h sig dec.treeIdx.val root pk
      let layer := fun (l : Fin 4) r => v3VerifyHtLayerF h dec.treeIdx.val l (sig.ht l) r
      have finish (r2 : Node) : acceptRoot (layer 3 r2) pk = (match layer 3 r2 with
          | none => false | some r3 => decide (r3 = unpackNode16 pk)) := by cases layer 3 r2 <;> rfl
      constructor
      · change acceptRoot (htOn (fun _ => h) sig dec.treeIdx.val 4 0 (search.calls + 490) root).node pk = _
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
      · change _ ≤ search.calls + 490 + (htOn (fun _ => h) sig dec.treeIdx.val 4 0 (search.calls + 490) root).calls
        have hsEq : findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr sig.rand msg))) 8 (8 * sig.ctrFts.toNat) =
            search.calls := hs.2.1.symm
        have hle := Nat.add_le_add_left correct.2 (search.calls + 490)
        rw [shape.2] at hle
        dsimp only at hle
        dsimp only [dec, root] at hle
        rw [show (0 : Fin 4) = ⟨0, by decide⟩ from rfl,
          show (1 : Fin 4) = ⟨1, by decide⟩ from rfl,
          show (2 : Fin 4) = ⟨2, by decide⟩ from rfl,
          show (3 : Fin 4) = ⟨3, by decide⟩ from rfl,
          show ((⟨0, by decide⟩ : Fin 4).val) = 0 from rfl,
          show ((⟨1, by decide⟩ : Fin 4).val) = 1 from rfl,
          show ((⟨2, by decide⟩ : Fin 4).val) = 2 from rfl,
          show ((⟨3, by decide⟩ : Fin 4).val) = 3 from rfl] at hle
        rw [hsEq, Nat.add_assoc (search.calls + 490)]
        exact hle
  · have hfalse : sig.validTrits = false := Bool.eq_false_iff.mpr hvalid
    simp [hfalse]

private theorem image_eq : Images.submission.image .verify = image := rfl

private theorem verifyRun_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if (evalWithAnswerFn h (execute image CYCLE_LIMIT
        (initialState Images.submission .verify (msg, pk, sig)))).exit = .success
      then some () else none := by
  unfold Submission.run; rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, image_eq]; rfl

private theorem verifyRun_cycles (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).cycles =
      (evalWithAnswerFn h (execute image CYCLE_LIMIT
        (initialState Images.submission .verify (msg, pk, sig)))).cycles := by
  unfold Submission.run; rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, image_eq]

private theorem verifyRun_comps (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).compressions =
      (evalWithAnswerFn h (execute image CYCLE_LIMIT
        (initialState Images.submission .verify (msg, pk, sig)))).compressions := by
  unfold Submission.run; rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, image_eq]

private theorem verifyRun_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) =
      Spec.hashCalls h (execute image CYCLE_LIMIT (initialState Images.submission .verify (msg, pk, sig))) := by
  unfold Submission.run
  rw [Spec.hashCalls_bind, Spec.hashCalls_pure, Nat.add_zero, image_eq]

private theorem charge_exit (e : Execution) (c b : Nat) : (e.charge c b).exit = e.exit := rfl
private theorem charge_cycles (e : Execution) (c b : Nat) : (e.charge c b).cycles = c + e.cycles := rfl
private theorem charge_comps (e : Execution) (c b : Nat) :
    (e.charge c b).compressions = b + e.compressions := rfl

private theorem trace_halt_eval {img : Image} {h : Hash} {s t : MachineState} {k c b q : Nat}
    (path : Trace img (fun _ => h) 0 s k c b q t)
    (hk : k < CYCLE_LIMIT) (ecall : fetch img t = some (.base .ECALL)) (service : t.getReg .x5 = 1) :
    evalWithAnswerFn h (execute img CYCLE_LIMIT s) =
      (⟨if t.getReg .x10 = 0 then Exit.success else .failure, t, 1, 0⟩ : Execution).charge c b ∧
    Spec.hashCalls h (execute img CYCLE_LIMIT s) = q := by
  unfold CYCLE_LIMIT at hk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have finish := execute_halt fuel ecall service
  have evaluated := path.evaluate (fuel + 1)
  rw [steps, finish, evalWithAnswerFn_pure, Spec.hashCalls_pure, Nat.add_zero] at evaluated
  exact evaluated

/-- Run the 2,933-byte public wire: the loader widens it, then the shared verifier runs. -/
private theorem verify_exec_eval (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    let out := verifyOn (fun _ => h) msg pk (decodeSig (Selective2933.widen sig))
    ∃ c t, c + 1 ≤ 586600 ∧
      evalWithAnswerFn h (execute image CYCLE_LIMIT (initialState Images.submission .verify (msg, pk, sig))) =
        (⟨if t.getReg .x10 = 0 then Exit.success else .failure, t, 1, 0⟩ : Execution).charge c out.comps ∧
      Spec.hashCalls h (execute image CYCLE_LIMIT (initialState Images.submission .verify (msg, pk, sig))) =
        out.calls ∧
      VerifyEnd t out.accepted :=
  Exists.elim (verify_trace (fun _ => h) msg pk (Selective2933.widen sig)) fun k hk0 =>
  Exists.elim hk0 fun c hc0 =>
  Exists.elim hc0 fun t ⟨hk, hc, path, done⟩ =>
  have full : Trace image (fun _ => h) 0 (initialState Images.submission .verify (msg, pk, sig))
      (k + 19) (19 + c) _ _ t :=
    Trace.ordinary (Selective2933Loader.run msg pk sig) path
  have hlt : k + 19 < CYCLE_LIMIT := by unfold CYCLE_LIMIT; omega
  have ev := trace_halt_eval full hlt done.ecall done.service
  ⟨19 + c, t, by omega, ev.1, ev.2, done⟩

theorem output_eq (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if v3VerifyStructF h msg pk (decodeSig (Selective2933.widen sig)) then some () else none :=
  Exists.elim (verify_exec_eval h msg pk sig) fun c hc =>
  Exists.elim hc fun t ⟨_, ev, _, done⟩ => by
    have model := (verifyOn_const h msg pk (decodeSig (Selective2933.widen sig))).1
    rw [verifyRun_output, ev, charge_exit, done.code]
    dsimp only
    rw [model]
    generalize v3VerifyStructF h msg pk (decodeSig (Selective2933.widen sig)) = res
    cases res <;> rfl

theorem cycles_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).cycles ≤ 586600 :=
  Exists.elim (verify_exec_eval h msg pk sig) fun c hc =>
  Exists.elim hc fun t ⟨hc', ev, _, _⟩ => by
    rw [verifyRun_cycles, ev, charge_cycles]
    exact hc'

theorem compressions_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).compressions ≤ 2405 :=
  Exists.elim (verify_exec_eval h msg pk sig) fun c hc =>
  Exists.elim hc fun t ⟨_, ev, _, _⟩ => by
    rw [verifyRun_comps, ev, charge_comps, Nat.add_zero]
    exact verifyOn_bound _ _ _ _

theorem calls_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    verifyCallsF h msg (decodeSig (Selective2933.widen sig)) ≤
      hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  Exists.elim (verify_exec_eval h msg pk sig) fun c hc =>
  Exists.elim hc fun t ⟨_, _, calls, _⟩ => by
    rw [verifyRun_calls, calls]
    exact (verifyOn_const h msg pk (decodeSig (Selective2933.widen sig))).2

end ShrincsGolfCandidate.V3.VerifyRun
