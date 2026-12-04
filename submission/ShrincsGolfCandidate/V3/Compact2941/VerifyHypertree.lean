import ShrincsGolfCandidate.V3.Compact2941.VerifyHt

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv RvCommon Requests Digits BgsCode Spec VerifyHt

set_option maxRecDepth 24000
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

theorem wots_addr_bound (l : Fin 4) (j : Fin (htL l)) :
    0x80 + htSigOff l + 16 * j.val + 8 < 0x2000 := by
  have hj := j.isLt
  have all : 0x80 + htSigOff l + 16 * htL l ≤ 0x2000 := by fin_cases l <;> decide
  omega

theorem auth_addr_bound (l : Fin 4) (j : Fin (htH l)) :
    authBase l + 16 * j.val + 8 < 0x2000 := by
  have hj := j.isLt
  have all : authBase l + 16 * htH l ≤ 0x2000 := by fin_cases l <;> decide
  omega

theorem lowNode_frame {s t : MachineState} (mem : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a)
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

def htOn (h : Hash) (sig : Sig) (treeIdx : Nat) :
    (fuel j i : Nat) → Node → HtResult
  | 0, _, _, cur => ⟨some cur, 0, 0⟩
  | fuel + 1, j, i, cur =>
    if hj : j < 4 then
      let l : Fin 4 := ⟨j, hj⟩
      let out := layerRecOn h i treeIdx l (sig.ht l) cur
      let calls := out.calls
      let comps := out.comps
      match out.node with
      | none => ⟨none, calls, comps⟩
      | some mid =>
        let tail := htOn h sig treeIdx fuel (j + 1) (i + calls) mid
        ⟨tail.node, calls + tail.calls, comps + tail.comps⟩
    else ⟨some cur, 0, 0⟩

private def htCap : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, j =>
    if hj : j < 4 then acceptedCalls ⟨j, hj⟩ + 5 + (kHt ⟨j, hj⟩ - 1) + htCap n (j + 1) else 0

theorem htOn_compressions (h : Hash) (sig : Sig) (treeIdx : Fin HT_TOTAL_TREES)
    (fuel j i : Nat) (cur : Node) : (htOn h sig treeIdx.val fuel j i cur).comps ≤ htCap fuel j := by
  induction fuel generalizing j i cur with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [htOn, htCap]
    by_cases hj : j < 4
    · simp only [dif_pos hj]
      let l : Fin 4 := ⟨j, hj⟩
      have cap := (layer_rec_bounds h i treeIdx l (sig.ht l) cur).2.1
      split
      · change (layerRecOn h i treeIdx.val l (sig.ht l) cur).comps ≤ _
        exact cap.trans (Nat.le_add_right _ _)
      · dsimp only
        apply Nat.add_le_add cap
        exact ih _ _ _
    · rw [dif_neg hj, dif_neg hj]

theorem ht_path (h : Hash) (sig : Sig) (treeIdx : Nat) (ht : treeIdx < 2 ^ 37) (headroom : BaseOk sig)
    (fuel j i : Nat) (hn : j + fuel = 4) {s : MachineState} {cur : Node}
    (st : HtCursor s treeIdx j cur) (data : HtData s sig) :
    let out := htOn h sig treeIdx fuel j i cur
    ∃ k c t, k ≤ 27000 * fuel ∧ c ≤ 110000 * fuel ∧ Trace image (fun _ => h) i s k c out.comps out.calls t ∧
      (match out.node with | none => t.pc = 0x1f60 | some root => HtCursor t treeIdx 4 root) ∧ HtFrame s t := by
  intro out
  induction fuel generalizing j i s cur with
  | zero =>
    have h : j = 4 := by omega
    subst j
    exact ⟨0, 0, s, by decide, by decide, .empty _ _, st, fun _ _ => rfl⟩
  | succ fuel ih =>
    let l : Fin 4 := ⟨j, by omega⟩
    let layer := layerRecOn h i treeIdx l (sig.ht l) cur
    have first : LayerHead s l treeIdx (sig.ht l).ctr.toNat cur :=
      ⟨st.pc, st.src, st.dst, st.layerReg, st.treeReg l rfl, data.ctr l, st.root⟩
    obtain ⟨k, c, u, kb, cb, path, next, frame⟩ :=
      layer_rec_run h i (sig.ht l) first ht (headroom.2 l) (data.wots l) (data.tops l) (data.auth l)
    have hOut : out = match (generalizing := false) layer.node with
        | none => ⟨none, layer.calls, layer.comps⟩
        | some root =>
          let tail := htOn h sig treeIdx fuel (j + 1) (i + layer.calls) root
          ⟨tail.node, layer.calls + tail.calls, layer.comps + tail.comps⟩ := by
      change htOn h sig treeIdx (fuel + 1) j i cur = _
      rw [htOn, dif_pos l.isLt]
    change Trace image (fun _ => h) i s k c (layer.comps) (layer.calls) u at path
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

def acceptRoot (node : Option Node) (pk : PublicKey) : Bool :=
  match node with
  | none => false
  | some root => decide (root = unpackNode16 pk)


end ShrincsGolfCandidate.V3.Compact2941.VerifyRun
