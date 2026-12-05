import ShrincsGolfCandidate.V3.CarryVerifyAuthPromote

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

structure XmssResult where
  node : Option Node
  calls : Nat

/-- The XMSS climb consumes a tape answer precisely at levels with a present sibling. -/
def xmssOn (answer : Tape) (i : Nat) (layer : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Nat → Node) (leafNode : Node) : Nat → XmssResult
  | 0 => ⟨some leafNode, 0⟩
  | n + 1 =>
    let r := xmssOn answer i layer leaf tree auth leafNode n
    match r.node with
    | none => r
    | some cur =>
      let idx := leaf / 2 ^ n
      if (idx ^^^ 1) < xmssLevelCount (htN layer) n then
        ⟨some (loNode (answer (i + r.calls) (xmssQuery layer (n + 1) idx tree cur (auth n)))), r.calls + 1⟩
      else if auth n = (0, 0) then r else ⟨none, r.calls⟩

theorem xmssOn_const (h : Hash) (i : Nat) (layer : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Fin (htH layer) → Node) (leafNode : Node) (n : Nat) (hn : n ≤ htH layer) :
    (xmssOn (fun _ => h) i layer leaf tree (fun j => if hj : j < htH layer then auth ⟨j, hj⟩ else (0, 0))
        leafNode n).node = xmssClimbOptF h layer tree leaf leafNode auth n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < htH layer := by omega
    let a : Nat → Node := fun j => if hj : j < htH layer then auth ⟨j, hj⟩ else (0, 0)
    have ha : a n = auth ⟨n, hlt⟩ := dif_pos hlt
    let r := xmssOn (fun _ => h) i layer leaf tree a leafNode n
    have prev : r.node = xmssClimbOptF h layer tree leaf leafNode auth n := ih (by omega)
    rw [xmssClimbOptF, ← prev]
    change (match r.node with | none => r | some cur => _).node = _
    cases hnode : r.node with
    | none => exact hnode
    | some cur =>
      have bind (f : Node → Option Node) : (some cur >>= f) = f cur := rfl
      rw [bind, dif_pos hlt]
      change (if (leaf / 2 ^ n ^^^ 1) < xmssLevelCount (htN layer) n then
        { node := some (loNode (h (xmssQuery layer (n + 1) (leaf / 2 ^ n) tree cur (a n)))), calls := r.calls + 1 }
        else if a n = (0, 0) then r else { node := none, calls := r.calls }).node =
        (if (leaf / 2 ^ n ^^^ 1) < xmssLevelCount (htN layer) n then
          some (loNode (h (xmssQuery layer (n + 1) (leaf / 2 ^ n) tree cur (auth ⟨n, hlt⟩))))
          else if auth ⟨n, hlt⟩ = (0, 0) then some cur else none)
      rw [ha]
      split
      · rfl
      · split
        · exact hnode
        · rfl

theorem xmss_steps (answer : Tape) (i : Nat) (layer : Fin 4) (index ptr : Nat)
    (tree : Word) (node : Node) (s : MachineState) (head : XmssHead s layer 1 index ptr tree node)
    (hi : index < 1024) (align : ptr % 8 = 0) (bound : ptr + 16 * htH layer ≤ 0x2000)
    (n : Nat) (hn : n ≤ htH layer) :
    let res := xmssOn answer i layer index tree (fun j => CarryAuth.read s (j+1) (ptr+16*j)) node n
    ∃ k c t, k ≤ 53 * n ∧ c ≤ 188 * n ∧ Trace image answer i s k c res.calls res.calls t ∧
      (match res.node with
        | none => t.pc = 0x1e10
        | some root => XmssHead t layer (n + 1) (index / 2 ^ n) (ptr + 16 * n) tree root) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction n with
  | zero =>
    exact ⟨0, 0, s, by decide, by decide, .empty _ _, by simpa only [pow_zero, Nat.div_one,
      Nat.mul_zero, Nat.add_zero, xmssOn] using head, fun _ _ => rfl⟩
  | succ n ih =>
    let auth := fun j => CarryAuth.read s (j+1) (ptr+16*j)
    let prev := xmssOn answer i layer index tree auth node n
    obtain ⟨k, c, mid, hk, hc, part, last, keep⟩ := ih (by omega)
    change Trace image answer i s k c prev.calls prev.calls mid at part
    change (match prev.node with | none => _ | some _ => _) at last
    cases hv : prev.node with
    | none =>
      rw [hv] at last
      change ∃ k c t, _ ∧ _ ∧ Trace image answer i s k c
        (xmssOn answer i layer index tree auth node (n + 1)).calls
        (xmssOn answer i layer index tree auth node (n + 1)).calls t ∧ _
      rw [xmssOn, show xmssOn answer i layer index tree auth node n = prev from rfl, hv, hv]
      exact ⟨k, c, mid, by omega, by omega, part, last, keep⟩
    | some root =>
      rw [hv] at last
      let idx := index / 2 ^ n
      let p := ptr + 16 * n
      let a := BitVec.ofNat 64 p
      have hptr : p + 16 ≤ 0x2000 := by dsimp [p]; omega
      have hidx : idx < 1024 := (Nat.div_le_self _ _).trans_lt hi
      have low : a.toNat < 0x2000 := by
        change (BitVec.ofNat 64 p).toNat < _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p < 0x2000) (by decide))]
        omega
      have high : (a + 8).toNat < 0x2000 := by
        change (BitVec.ofNat 64 p + BitVec.ofNat 64 8).toNat < _
        rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (by omega : p + 8 < 0x2000) (by decide))]
        omega
      have memNode : nodeAt mid a = nodeAt s a := Prod.ext (keep _ (Or.inl low)) (keep _ (Or.inl high))
      have same : CarryAuth.read mid (n+1) p = auth n := by
        change CarryAuth.merged _ _ (nodeAt mid a) = CarryAuth.merged _ _ (nodeAt s a)
        rw [memNode, keep 0x10060 (by decide)]
      have nextIdx : idx / 2 = index / 2 ^ (n + 1) := by dsimp [idx]; rw [Nat.div_div_eq_div_mul, pow_succ]
      have nextPtr : p + 16 = ptr + 16 * (n + 1) := by dsimp [p]; omega
      have resEq : xmssOn answer i layer index tree auth node (n + 1) =
          if (idx ^^^ 1) < xmssLevelCount (htN layer) n then
            ⟨some (loNode (answer (i + prev.calls) (xmssQuery layer (n + 1) idx tree root (auth n)))), prev.calls + 1⟩
          else if auth n = (0, 0) then prev else ⟨none, prev.calls⟩ := by
        rw [xmssOn, show xmssOn answer i layer index tree auth node n = prev from rfl, hv]
      dsimp only
      change ∃ k c t, _ ∧ _ ∧ Trace image answer i s k c
        (xmssOn answer i layer index tree auth node (n + 1)).calls
        (xmssOn answer i layer index tree auth node (n + 1)).calls t ∧ _
      rw [resEq]
      by_cases paired : (idx ^^^ 1) < xmssLevelCount (htN layer) n
      · simp only [if_pos paired]
        obtain ⟨t, trace, head', _, mem⟩ := xmss_step answer (i + prev.calls) last hn (by omega)
          (by simpa only [Nat.add_sub_cancel] using paired) hidx (by omega) hptr
        rw [nextIdx, nextPtr, same] at head'
        have lim : (if index / 2 ^ n % 2 = 0 then 51 else 50) ≤ 53 := by split <;> decide
        refine ⟨_, _, t, ?_, ?_, part.trans trace, head', fun addr ha => (mem addr ha).trans (keep addr ha)⟩
        · omega
        · omega
      · rw [if_neg paired]
        obtain ⟨k', t, small, path, mem, ready⟩ := xmss_promote last hn (by omega) hidx
          (by simpa only [Nat.add_sub_cancel] using paired) (by omega) hptr
        rw [same] at ready
        by_cases zero : auth n = (0, 0)
        · rw [if_pos zero] at ready ⊢
          rw [nextIdx, nextPtr] at ready
          refine ⟨_, _, t, by omega, by omega, (part.trans (.ofSteps path)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),
            ?_, fun addr ha => (mem addr).trans (keep addr ha)⟩
          rwa [hv]
        · rw [if_neg zero] at ready ⊢
          exact ⟨_, _, t, by omega, by omega, (part.trans (.ofSteps path)).costs rfl rfl (Nat.add_zero _) (Nat.add_zero _),
            ready, fun addr ha => (mem addr).trans (keep addr ha)⟩

theorem xmss_finish {s : MachineState} {layer : Fin 4} {idx ptr : Nat} {tree : Word} {node : Node}
    (head : XmssHead s layer (htH layer + 1) idx ptr tree node) :
    let b := xmssBranch.res.toState s
    let t := xmssExit.res.toState b
    Steps image s 2 2 t ∧ t.pc = 0x1dcc ∧
      t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
      t.getReg .x8 = BitVec.ofNat 64 layer.val ∧ t.getReg .x9 = tree ∧
      (t.getReg .x23, t.getReg .x24) = node ∧ ∀ a : Word, t.getMem a = s.getMem a := by
  intro b t
  have branch : Steps image s 1 1 b := xmssBranch_path s head.pc
  have next : b.pc = 0x1d24 :=
    (xmssBranch_pc head (Nat.le_refl _)).trans (if_neg (by omega))
  have finish : Steps image b 1 1 t := path_steps xmssExit trivial (init_entry b next)
  exact ⟨branch.trans finish, rfl, head.source, head.dest, head.layerReg, head.treeReg,
    Prod.ext head.low head.high, fun _ => rfl⟩




end ShrincsGolfCandidate.V3.VerifyHt
