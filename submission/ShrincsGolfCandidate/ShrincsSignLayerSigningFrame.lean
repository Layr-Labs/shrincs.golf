import ShrincsGolfCandidate.ShrincsSignWotsSignatureLoop
import ShrincsGolfCandidate.ShrincsSignXmssSiblingValues
import ShrincsGolfCandidate.ShrincsSignLayerSigning
/-! One complete signing layer preserves every earlier output word and its own authentication path. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSigningFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsInvariant (Invariant)
open ShrincsSignWotsLoop (run)
open ShrincsSignLayerSigning (trace prepared siblings)
set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem loop_outside (hash : Hash) (n i : Nat) (bound : i+n ≤ 35) (s : MachineState) (hs : Invariant i s)
    (base : Nat) (hb : base+560 ≤ 6000) (hptr : s.getReg .x21 = BitVec.ofNat 64 base)
    (addr : Word) (ha : addr.toNat < 6000) (ho : addr.toNat < base+16*i ∨ base+16*(i+n) ≤ addr.toNat) :
    (run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    have hd := hs.digits j
    rw [ShrincsSignWotsSignatureLoop.run_succ_state hash n i s hi hd]
    exact (ih (i+1) (by omega) _ (ShrincsSignWotsInvariant.next hash s j hd hs)
      ((ShrincsSignWotsInvariant.pointer hash s j hd hs).trans hptr) (by omega)).trans
      (ShrincsSignWotsInputMemory.iteration hash s j hd hs base hptr hb addr ha (by dsimp [j]; omega))

theorem decode (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsDecode.prepare.res.toState s).getMem addr = s.getMem addr :=
  ShrincsForsAuthInputMemory.preserves_input ShrincsSignWotsDecode.prepare.res (by shrincs_eval) s addr ha

theorem signed_outside (hash : Hash) (l : Fin 5) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant l s)
    (addr : Word) (ha : addr.toNat < 6000) (ho : addr.toNat < 2480+704*l.val ∨ 3040+704*l.val ≤ addr.toNat) :
    (trace hash l s).state.getMem addr = (siblings hash l s).getMem addr := by
  have h := ShrincsSignLayerInvariant.siblings hash l s hs
  have hp := ShrincsSignLayerInvariant.decode_pointer l _ h
  exact (loop_outside hash 35 0 (by decide) (prepared hash l s) (ShrincsSignLayerSigning.prepared_invariant hash l s hs)
    (2480+704*l.val) (by have := l.isLt; omega) hp addr ha (by omega)).trans (decode _ addr ha)

theorem whole_outside (hash : Hash) (l : Fin 5) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant l s)
    (addr : Word) (ha : addr.toNat < 6000) (ho : addr.toNat < 2480+704*l.val ∨ 3184+704*l.val ≤ addr.toNat) :
    (trace hash l s).state.getMem addr = s.getMem addr :=
  (signed_outside hash l s hs addr ha (by omega)).trans (ShrincsSignXmssSiblingValues.path_outside hash l 9 0 s addr ha
    (by unfold ShrincsSignXmssSiblingValues.slot; omega))

theorem auth (hash : Hash) (l : Fin 5) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant l s) :
    (ShrincsSignatureMemory.xmss (trace hash l s).state l).auth = (ShrincsSignatureMemory.xmss (siblings hash l s) l).auth := by
  apply Vector.ext
  intro k hk
  change k < 9 at hk
  have atWord (v : Nat) (hv : 3040+704*l.val ≤ v) (hmax : v < 6000) :
      (trace hash l s).state.getMem (BitVec.ofNat 64 v) = (siblings hash l s).getMem (BitVec.ofNat 64 v) := by
    have hn : (BitVec.ofNat 64 v).toNat = v := Nat.mod_eq_of_lt (by omega)
    exact signed_outside hash l s hs _ (hn.trans_lt hmax) (Or.inr (by rwa [hn]))
  have hl := l.isLt
  simp only [ShrincsSignatureMemory.xmss,Vector.getElem_ofFn,ShrincsForsAuthRoot.inputNode]
  rw [atWord (3040+704*l.val+16*k+8) (by omega) (by omega),atWord (3040+704*l.val+16*k) (by omega) (by omega)]
end ShrincsGolfCandidate.ShrincsSignLayerSigningFrame
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSigningFrame.whole_outside
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSigningFrame.auth
