import ShrincsGolfCandidate.ShrincsSignForsDecodeIndices
import ShrincsGolfCandidate.ShrincsSignForsDecodePosition
import ShrincsGolfCandidate.ShrincsSignForsDecodeSelection
import ShrincsGolfCandidate.ShrincsSignForsSiblingArguments
/-! The signing entry uses the H_msg response for every FORS index and the initial sibling call. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDecodeEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignForsDecodeIndices (afterDigest)
open ShrincsSignForsDecodeSelection (localIndex)
open ShrincsSignMessageHashExecution (randomizer)
open ShrincsForsIndices (indexBits)
open ShrincsForsDecodedIndices (globalBits)
open ShrincsForsLoaded (treeBits leafBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def digestAnswer (hash : Hash) (s : MachineState) : BitVec 256 :=
  ShrincsSignDigestFrame.answer hash (randomizer hash s)

theorem table (hash : Hash) (s : MachineState) (i : Fin 10) :
    localIndex (ShrincsSignForsEntry.result hash s) i = indexBits (digestAnswer hash s) i := by
  rw [ShrincsSignForsDecodeSelection.local_word]
  change ((ShrincsSignForsEntry.prepare.res.toState (afterDigest (randomizer hash s) (digestAnswer hash s))).getMem
    (BitVec.ofNat 64 (16776208 + 8 * (i.val / 2)))).extractLsb' (32 * (i.val % 2)) 32 = _
  rw [ShrincsSignForsDecodeIndices.index_words (randomizer hash s) (digestAnswer hash s) ⟨i.val/2,by omega⟩]
  fin_cases i <;>
    norm_num only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] <;>
    simp only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

theorem positions (hash : Hash) (s : MachineState) :
    (ShrincsSignForsEntry.result hash s).getReg .x8 = (treeBits (digestAnswer hash s)).setWidth 64 ∧
    (ShrincsSignForsEntry.result hash s).getReg .x9 = (leafBits (digestAnswer hash s)).setWidth 64 :=
  ShrincsSignForsDecodePosition.positions (afterDigest (randomizer hash s) (digestAnswer hash s))
    (digestAnswer hash s) (ShrincsSignForsDecodeIndices.after_words (randomizer hash s) (digestAnswer hash s) 2)

theorem selected (hash : Hash) (s : MachineState) :
    (ShrincsSignForsEntry.result hash s).getReg .x27 = (globalBits (digestAnswer hash s) 0).setWidth 64 :=
  ShrincsSignForsDecodeSelection.first_selected (afterDigest (randomizer hash s) (digestAnswer hash s))
    (digestAnswer hash s) (table hash s 0)

theorem first_sibling (index : BitVec 17) :
    (((index.setWidth 64).setWidth 32).signExtend 64 ^^^ 1) =
      BitVec.ofNat 64 (ShrincsSignForsSiblingArguments.siblingIndex index.toNat 0) := by
  have h := ShrincsSignForsSiblingArguments.sibling_word index.toNat 0 index.isLt (by decide)
  simpa only [BitVec.ushiftRight_zero, BitVec.ofNat_toNat] using h

theorem arguments (hash : Hash) (s : MachineState) :
    let t := ShrincsSignForsEntry.result hash s
    let a := digestAnswer hash s
    t.getReg .x10 = (treeBits a).setWidth 64 ∧ t.getReg .x11 = (leafBits a).setWidth 64 ∧
    t.getReg .x13 = BitVec.ofNat 64 (ShrincsSignForsSiblingArguments.siblingIndex (globalBits a 0).toNat 0) := by
  dsimp only
  obtain ⟨ht,hl,hi⟩ := ShrincsSignForsDecodeSelection.first_arguments (ShrincsSignMessageHashExecution.result hash s)
  change (ShrincsSignForsEntry.result hash s).getReg .x13 =
    (((ShrincsSignForsEntry.result hash s).getReg .x27).setWidth 32).signExtend 64 ^^^ 1 at hi
  have hp := positions hash s
  refine ⟨ht.trans hp.1, hl.trans hp.2, hi.trans ?_⟩
  rw [selected, first_sibling]

theorem following_arguments (a : BitVec 256) (s : MachineState) (i : Fin 9)
    (he : localIndex s ⟨i.val+1,by omega⟩ = indexBits a ⟨i.val+1,by omega⟩) :
    let t := (ShrincsSignForsSecretStore.frame ⟨i.val,by omega⟩).toState s
    t.getReg .x10 = t.getReg .x8 ∧ t.getReg .x11 = t.getReg .x9 ∧
    t.getReg .x13 = BitVec.ofNat 64 (ShrincsSignForsSiblingArguments.siblingIndex
      (globalBits a ⟨i.val+1,by omega⟩).toNat 0) := by
  dsimp only
  obtain ⟨ht,hl,hi⟩ := ShrincsSignForsDecodeSelection.next_arguments s i
  refine ⟨ht, hl, hi.trans ?_⟩
  rw [ShrincsSignForsDecodeSelection.next_selected s a i he, first_sibling]
end ShrincsGolfCandidate.ShrincsSignForsDecodeEntry
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeEntry.table
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeEntry.arguments
