import ShrincsGolfCandidate.V3.LongPrefix
import ShrincsGolfCandidate.V3.SignPayload

namespace ShrincsGolfCandidate.V3.SignWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Spec CounterWire SignCommon Requests

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] Spec.encodeSigLong Requests.packWords ShrincsGolf.Riscv.readBuffer

theorem readPrefix (s : MachineState) (sig : Sig)
    (nodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (sigNode sig i)) :
    readBuffer s 128 2912 = (sigPayload sig).nodes := by
  change _ = (encodeSigLong sig).extractLsb' 0 23296
  rw [prefixWords]
  apply SignCommon.readBuffer_packWords (m := 364) s 128
    (fun k : Fin 364 => sigWord sig ⟨k.val, by have := k.isLt; omega⟩) (by decide) (by decide)
  intro k
  let i : Fin 182 := ⟨k.val / 2, by have := k.isLt; omega⟩
  have low : 128 + 8 * k.val = 128 + 16 * i.val + 8 * (k.val % 2) := by dsimp [i]; omega
  rw [low]
  change MemWord s _ (sigWord sig ⟨k.val, by have := k.isLt; omega⟩)
  simp only [sigWord, k.isLt, ↓reduceDIte]
  by_cases odd : k.val % 2 = 1
  · simpa only [odd, ↓reduceIte, Nat.mul_one] using (nodes i).2
  · have even : k.val % 2 = 0 := by omega
    simpa only [even, if_neg (by decide : (0 : Nat) ≠ 1), Nat.mul_zero, Nat.add_zero] using (nodes i).1

theorem readShortSignature (s : MachineState) (sig : Sig)
    (nodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (sigNode sig i))
    (words : ∀ i : Fin 4, MemWord s (3040 + 8*i.val)
      (shortWord (sigPayload sig) (compress (sigRaw sig)) i)) :
    readBuffer s 128 2942 = encodeSig sig := by
  rw [encoded, short_words, ← readPrefix s sig nodes]
  have w (i : Fin 4) : readBuffer s (3040 + 8*i.val) 8 =
      shortWord (sigPayload sig) (compress (sigRaw sig)) i :=
    (readBuffer_word _ _ (by omega) (by have := i.isLt; omega)).trans (words i)
  have last : readBuffer s 3064 6 = ((shortWord (sigPayload sig) (compress (sigRaw sig)) 3).extractLsb' 0 48) := by
    have q := readBuffer_extract s 3064 8 0 6 (by decide)
    change (readBuffer s 3064 8).extractLsb' 0 48 = readBuffer s 3064 6 at q
    exact q.symm.trans (congrArg (fun x : Word => x.extractLsb' 0 48) (w 3))
  rw [readBuffer_append s 128 2936 6, readBuffer_append s 128 2928 8,
    readBuffer_append s 128 2920 8, readBuffer_append s 128 2912 8]
  exact congrArg₂ HAppend.hAppend last (congrArg₂ HAppend.hAppend (w 2)
    (congrArg₂ HAppend.hAppend (w 1) (congrArg (fun x : Word => x ++ readBuffer s 128 2912) (w 0))))

end ShrincsGolfCandidate.V3.SignWire
