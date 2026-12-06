import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Machine.Rv

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Verify.Code
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def rom (i : Nat) : BitVec 32 :=
  .ofNat 32 ((verifyCodeChunks.getD (i/64) 0) >>> (32*(i%64)))

def window (start n : Nat) := (List.range n).map fun i => rom (start+i)

theorem codeAt (start : Nat) (ws : List (BitVec 32)) (inside : start+ws.length≤2376)
    (wordsMatch : ∀ i : Fin ws.length, ws[i]=rom (start+i.val)) :
    CodeAt verifyImage (.ofNat 64 (4096+4*start)) ws := by
  have hn : (BitVec.ofNat 64 (4096+4*start)).toNat=4096+4*start := Nat.mod_eq_of_lt (by omega)
  have length := verifyCode_length
  have span : (verifyCode.drop start).take ws.length=ws := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop]; omega
    · intro i hi h
      rw [List.getElem_take,List.getElem_drop]
      simp only [verifyCode_literal,sectionWords_getElem]
      exact (wordsMatch ⟨i,h⟩).symm
  unfold CodeAt
  rw [hn,show (4096+4*start-4096)/4=start by omega]
  exact ⟨by omega,by omega,by omega,span ▸ List.take_prefix ws.length (verifyCode.drop start)⟩

theorem window_at (start n : Nat) (inside : start+n≤2376) :
    CodeAt verifyImage (.ofNat 64 (4096+4*start)) (window start n) := by
  apply codeAt
  · simpa [window] using inside
  · intro i
    change ((List.range n).map (fun i => rom (start+i)))[i.val]=_
    rw [List.getElem_map,List.getElem_range]

def entry := window 0 8
theorem codeAt_entry : CodeAt verifyImage 0x1000#64 entry := window_at 0 8 (by decide)

def decode_hash := window 1605 55
theorem codeAt_decode_hash : CodeAt verifyImage 0x2914#64 decode_hash := window_at 1605 55 (by decide)

def decode_msg := window 2149 227
theorem codeAt_decode_msg : CodeAt verifyImage 0x3194#64 decode_msg := window_at 2149 227 (by decide)

def decode_wire := window 972 633
theorem codeAt_decode_wire : CodeAt verifyImage 0x1f30#64 decode_wire := window_at 972 633 (by decide)

def forest_verify := window 1660 489
theorem codeAt_forest_verify : CodeAt verifyImage 0x29f0#64 forest_verify := window_at 1660 489 (by decide)

def leaf := window 667 200
theorem codeAt_leaf : CodeAt verifyImage 0x1a6c#64 leaf := window_at 667 200 (by decide)

def read_salt := window 867 105
theorem codeAt_read_salt : CodeAt verifyImage 0x1d8c#64 read_salt := window_at 867 105 (by decide)

def unrank := window 8 273
theorem codeAt_unrank : CodeAt verifyImage 0x1020#64 unrank := window_at 8 273 (by decide)

def vf_entry := window 281 386
theorem codeAt_vf_entry : CodeAt verifyImage 0x1464#64 vf_entry := window_at 281 386 (by decide)

#print axioms codeAt
end ShrincsGolfCandidate.Caps2833.Verify.Code
