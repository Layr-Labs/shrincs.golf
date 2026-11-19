import ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved
import ShrincsGolfCandidate.ShrincsSignWotsFirstLayer
import ShrincsGolfCandidate.ShrincsSignXmssRecovery
import ShrincsGolfCandidate.ShrincsSignLayerControl

/-! The compiled signer's caller state between hypertree layers. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

structure Context (layer : Fin 5) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  layerIndex : s.getReg .x18 = BitVec.ofNat 64 layer.val
  base : s.getReg .x23 = 16776424
  heightLimit : s.getReg .x24 = 9
  wotsLimit : s.getReg .x26 = 35
  chainLimit : s.getReg .x27 = 15
  signatureSlot : s.getMem 16776168 = BitVec.ofNat 64 (2256+704*layer.val)
  pathSlot : s.getMem 16776144 = BitVec.ofNat 64 (3047+704*layer.val)
  returnSlot : s.getMem 16777208 = 4104

structure Invariant (layer : Fin 5) (s : MachineState) : Prop extends Context layer s where
  siblings : ShrincsSignXmssSiblingIteration.Invariant layer 0 s
  decoderEnd : s.getReg .x20 = 16776457

structure Signed (layer : Fin 5) (s : MachineState) : Prop extends Context layer s where
  pointer : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)
  pc : s.pc = 6840

def reg (r : Fin 5) : Reg :=
  match r.val with
  | 0 => .x18 | 1 => .x23 | 2 => .x24 | 3 => .x26 | _ => .x27

def slot (i : Fin 3) : Word :=
  match i.val with | 0 => 16776168 | 1 => 16776144 | _ => 16777208

theorem transfer (layer : Fin 5) (s t : MachineState) (hs : Context layer s)
    (hsp : t.getReg .x2 = 16776128)
    (hr : ∀ r : Fin 5, t.getReg (reg r) = s.getReg (reg r))
    (hm : ∀ i : Fin 3, t.getMem (slot i) = s.getMem (slot i)) : Context layer t :=
  ⟨hsp, (hr 0).trans hs.layerIndex, (hr 1).trans hs.base,
    (hr 2).trans hs.heightLimit, (hr 3).trans hs.wotsLimit, (hr 4).trans hs.chainLimit,
    (hm 0).trans hs.signatureSlot, (hm 1).trans hs.pathSlot, (hm 2).trans hs.returnSlot⟩

def wotsReg (r : Fin 5) : Fin 9 :=
  match r.val with | 0 => 2 | 1 => 5 | 2 => 6 | 3 => 7 | _ => 8

theorem wots_reg (r : Fin 5) : ShrincsSignWotsLoopPreserved.reg (wotsReg r) = reg r := by
  fin_cases r <;> rfl

theorem siblings (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Invariant layer s) :
    Context layer (ShrincsSignXmssSiblingLoop.run hash layer 9 0 s) := by
  have he := ShrincsSignXmssSiblingLoop.end_invariant hash layer 9 0 s (by decide) hs.siblings
  apply transfer layer s _ hs.toContext he.stack
  · intro r
    fin_cases r
    · simpa only [reg, ShrincsSignXmssSiblingPreserved.reg] using
        ShrincsSignXmssSiblingPreserved.loop hash layer 9 0 s (⟨2,by decide⟩ : Fin 9)
    · simpa only [reg, ShrincsSignXmssSiblingPreserved.reg] using
        ShrincsSignXmssSiblingPreserved.loop hash layer 9 0 s (⟨5,by decide⟩ : Fin 9)
    · exact he.limit.trans hs.heightLimit.symm
    · simpa only [reg, ShrincsSignXmssSiblingPreserved.reg] using
        ShrincsSignXmssSiblingPreserved.loop hash layer 9 0 s (⟨7,by decide⟩ : Fin 9)
    · simpa only [reg, ShrincsSignXmssSiblingPreserved.reg] using
        ShrincsSignXmssSiblingPreserved.loop hash layer 9 0 s (⟨8,by decide⟩ : Fin 9)
  · intro i
    exact ShrincsSignXmssSiblingPreserved.loop_memory hash layer 9 0 s (slot i) (by fin_cases i <;> decide)

theorem decode_memory (s : MachineState) (i : Fin 3) :
    (ShrincsSignWotsDecode.prepare.res.toState s).getMem (slot i) = s.getMem (slot i) := by
  have hr : readMem {} ⟨none,slot i⟩ ShrincsSignWotsDecode.prepare.res.st.mem =
      some (.ld (.c (slot i)),[]) := by fin_cases i <;> rfl
  exact Result.toState_getMem_of_read ShrincsSignWotsDecode.prepare.res s hr (by simp [Oblig.all])

theorem decode (layer : Fin 5) (s : MachineState) (hs : Context layer s) :
    Context layer (ShrincsSignWotsDecode.prepare.res.toState s) := by
  apply transfer layer s _ hs rfl
  · intro r; fin_cases r <;> rfl
  · exact decode_memory s

theorem decode_pointer (layer : Fin 5) (s : MachineState) (hs : Context layer s) :
    (ShrincsSignWotsDecode.prepare.res.toState s).getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val) := by
  change s.getMem 16776168+224 = _
  rw [hs.signatureSlot]
  fin_cases layer <;> rfl

theorem signing (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Context layer s)
    (hi : ShrincsSignWotsInvariant.Invariant 0 s) :
    Context layer (ShrincsSignWotsLoop.run hash 35 0 s).state := by
  apply transfer layer s _ hs (ShrincsSignWotsLoop.invariant hash 35 0 s (by decide) hi).stack
  · intro r
    simpa only [wots_reg] using ShrincsSignWotsLoopPreserved.signing hash 35 0 s (by decide) hi (wotsReg r)
  · intro i
    exact ShrincsSignWotsLoopPreserved.signing_memory hash 35 0 s (by decide) hi (slot i) (by fin_cases i <;> decide)

theorem recovery_decode_memory (s : MachineState) (i : Fin 3) :
    (ShrincsSignWotsRecoveryDecode.prepare.res.toState s).getMem (slot i) = s.getMem (slot i) := by
  have hr : readMem {} ⟨none,slot i⟩ ShrincsSignWotsRecoveryDecode.prepare.res.st.mem =
      some (.ld (.c (slot i)),[]) := by fin_cases i <;> rfl
  exact Result.toState_getMem_of_read ShrincsSignWotsRecoveryDecode.prepare.res s hr (by simp [Oblig.all])

theorem recovery_decode (layer : Fin 5) (s : MachineState) (hs : Context layer s) :
    Context layer (ShrincsSignWotsRecoveryDecode.prepare.res.toState s) := by
  apply transfer layer s _ hs rfl
  · intro r; fin_cases r <;> rfl
  · exact recovery_decode_memory s

theorem recovery_prepared (layer : Fin 5) (s : MachineState) (hs : Context layer s)
    (hp : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) :
    ShrincsSignWotsRecoveryInvariant.Invariant 0 (ShrincsSignWotsRecoveryDecode.prepare.res.toState s) := by
  refine ⟨rfl,rfl,hs.base,hs.wotsLimit,hs.chainLimit,?_,?_,ShrincsSignWotsRecoveryChecksumDigits.all_digits_bound s⟩
  · change (s.getReg .x21).toNat+560 ≤ 6000
    rw [hp]; fin_cases layer <;> decide
  · change (s.getReg .x21).toNat % 8 = 0
    rw [hp]; fin_cases layer <;> decide

theorem recovery (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Context layer s)
    (hi : ShrincsSignWotsRecoveryInvariant.Invariant 0 s) :
    Context layer (ShrincsSignWotsRecoveryLoop.run hash 35 0 s).state := by
  apply transfer layer s _ hs (ShrincsSignWotsRecoveryLoop.invariant hash 35 0 s (by decide) hi).stack
  · intro r
    simpa only [wots_reg] using ShrincsSignWotsLoopPreserved.recovery hash 35 0 s (by decide) hi (wotsReg r)
  · intro i
    exact ShrincsSignWotsLoopPreserved.recovery_memory hash 35 0 s (by decide) hi (slot i) (by fin_cases i <;> decide)

theorem root (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Context layer s)
    (hp : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) :
    Context layer (ShrincsSignXmssRecovery.result hash s) := by
  apply transfer layer s _ hs (ShrincsSignXmssRecovery.result_stack hash s layer hp)
  · intro r
    fin_cases r
    · simpa only [reg, ShrincsSignAuthExit.savedReg] using
        ShrincsSignXmssRecovery.result_register hash s layer hp (⟨9,by decide⟩ : Fin 12)
    · simpa only [reg, ShrincsSignAuthExit.savedReg] using
        ShrincsSignXmssRecovery.result_register hash s layer hp (⟨4,by decide⟩ : Fin 12)
    · simpa only [reg, ShrincsSignAuthExit.savedReg] using
        ShrincsSignXmssRecovery.result_register hash s layer hp (⟨3,by decide⟩ : Fin 12)
    · simpa only [reg, ShrincsSignAuthExit.savedReg] using
        ShrincsSignXmssRecovery.result_register hash s layer hp (⟨1,by decide⟩ : Fin 12)
    · simpa only [reg, ShrincsSignAuthExit.savedReg] using
        ShrincsSignXmssRecovery.result_register hash s layer hp (⟨0,by decide⟩ : Fin 12)
  · intro i
    exact ShrincsSignXmssRecovery.result_memory hash s (slot i) (by fin_cases i <;> decide)

theorem branch (layer : Fin 5) (s : MachineState) (hs : Context layer s) :
    Context layer ((ShrincsSignLayerControl.branch layer).toState s) := by
  apply transfer layer s _ hs
  · fin_cases layer <;> exact hs.stack
  · intro r; fin_cases r <;> fin_cases layer <;> first | exact hs.layerIndex.symm | rfl
  · intro i; fin_cases layer <;> rfl

end ShrincsGolfCandidate.ShrincsSignLayerInvariant
#print axioms ShrincsGolfCandidate.ShrincsSignLayerInvariant.signing
#print axioms ShrincsGolfCandidate.ShrincsSignLayerInvariant.root
