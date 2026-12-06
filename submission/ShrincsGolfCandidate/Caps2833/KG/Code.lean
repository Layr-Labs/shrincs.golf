import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Machine.Rv

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.KG.Code
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def rom (i : Nat) : BitVec 32 :=
  .ofNat 32 ((keygenCodeChunks.getD (i/64) 0) >>> (32*(i%64)))

def window (start n : Nat) := (List.range n).map fun i => rom (start+i)

theorem codeAt (start : Nat) (ws : List (BitVec 32)) (inside : start+ws.length≤814)
    (wordsMatch : ∀ i : Fin ws.length, ws[i]=rom (start+i.val)) :
    CodeAt keygenImage (.ofNat 64 (4096+4*start)) ws := by
  have hn : (BitVec.ofNat 64 (4096+4*start)).toNat=4096+4*start := Nat.mod_eq_of_lt (by omega)
  have length := keygenCode_length
  have span : (keygenCode.drop start).take ws.length=ws := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop]; omega
    · intro i hi h
      rw [List.getElem_take,List.getElem_drop]
      simp only [keygenCode_literal,sectionWords_getElem]
      exact (wordsMatch ⟨i,h⟩).symm
  unfold CodeAt
  rw [hn,show (4096+4*start-4096)/4=start by omega]
  exact ⟨by omega,by omega,by omega,span ▸ List.take_prefix ws.length (keygenCode.drop start)⟩

theorem window_at (start n : Nat) (inside : start+n≤814) :
    CodeAt keygenImage (.ofNat 64 (4096+4*start)) (window start n) := by
  apply codeAt
  · simpa [window] using inside
  · intro i
    change ((List.range n).map (fun i => rom (start+i)))[i.val]=_
    rw [List.getElem_map,List.getElem_range]

#print axioms codeAt
end ShrincsGolfCandidate.Caps2833.KG.Code
