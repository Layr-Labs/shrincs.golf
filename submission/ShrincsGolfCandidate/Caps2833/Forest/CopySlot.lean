import ShrincsGolfCandidate.Caps2833.KeygenRodata

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem word32_other_byte (w:Word) (p b:Nat) (v:BitVec 8) (hp:p<2) (hb:b<8) (other:b/4≠p) :
    extractWord32 (replaceByte w b v) p = extractWord32 w p := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  rw [PacketMemory.extractWord32_getLsbD,PacketMemory.extractWord32_getLsbD,
    replaceByte_getLsbD w b v hb (p*32+i) (by omega)]
  have out:¬ (b*8≤p*32+i ∧ p*32+i<b*8+8):=by omega
  simp [hi,out]

theorem byte_other_word32 (w:Word) (p b:Nat) (v:BitVec 32) (hp:p<8) (hb:b<2) (other:p/4≠b) :
    extractByte (replaceWord32 w b v) p = extractByte w p := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  rw [extractByte_getLsbD,extractByte_getLsbD,PacketMemory.replaceWord32_getLsbD w b v hb (p*8+i) (by omega)]
  have out:¬ (b*32≤p*8+i ∧ p*8+i<b*32+32):=by omega
  simp [hi,out]

def from32 (p:Nat) : E → Option E
  | .bin (.st .w b) old v =>
    if b<8 then if b/4=p then some v else from32 p old else none
  | .bin (.st .b b) old _ => if b<8 ∧ b/4≠p then from32 p old else none
  | _ => none

def from8 (p:Nat) : E → Option E
  | .bin (.st .b b) old v =>
    if b<8 then if b=p then some v else from8 p old else none
  | .bin (.st .w b) old _ => if b<8 ∧ p/4≠b/4 then from8 p old else none
  | _ => none

theorem from32_sound (s:MachineState) (p:Nat) (hp:p<2) (e v:E) (h:from32 p e=some v) :
    extractWord32 (e.eval s) p=(v.eval s).truncate 32 :=by
  induction e with
  | bin op a b ih _ =>
    cases op <;> try contradiction
    rename_i k j
    cases k <;> try contradiction
    · simp only [from32] at h
      split at h <;> try contradiction
      rename_i hj
      split at h
      · rename_i eq
        cases h
        rw [←eq];exact PacketMemory.extractWord32_replaceWord32_eq _ _ _ (by omega)
      · rename_i ne
        change extractWord32 (replaceWord32 _ (j/4) _) p=_
        rw [PacketMemory.extractWord32_replaceWord32_ne _ _ _ _ (by omega) hp ne]
        exact ih h
    · simp only [from32] at h
      split at h <;> try contradiction
      rename_i hj
      change extractWord32 (replaceByte _ j _) p=_
      rw [word32_other_byte _ _ _ _ hp hj.1 hj.2]
      exact ih h
  | _ => contradiction

theorem from8_sound (s:MachineState) (p:Nat) (hp:p<8) (e v:E) (h:from8 p e=some v) :
    extractByte (e.eval s) p=(v.eval s).truncate 8 :=by
  induction e with
  | bin op a b ih _ =>
    cases op <;> try contradiction
    rename_i k j
    cases k <;> try contradiction
    · simp only [from8] at h
      split at h <;> try contradiction
      rename_i hj
      change extractByte (replaceWord32 _ (j/4) _) p=_
      rw [byte_other_word32 _ _ _ _ hp (by have := hj.1;omega) hj.2]
      exact ih h
    · simp only [from8] at h
      split at h <;> try contradiction
      rename_i hj
      split at h
      · rename_i eq
        cases h
        rw [←eq];exact extractByte_replaceByte_eq _ _ _ hj
      · rename_i ne
        change extractByte (replaceByte _ j _) p=_
        rw [extractByte_replaceByte_ne _ _ _ _ hj hp ne]
        exact ih h
  | _ => contradiction

def exprAt (a:Word) (mem:SymMem) : Option E :=
  match readMem {} ⟨none,a⟩ mem with
  | some (e,[]) => some e
  | _ => none

theorem exprAt_sound {a:Word} {mem:SymMem} {e:E} (s:MachineState) (h:exprAt a mem=some e) :
    memEval s mem a=e.eval s :=by
  unfold exprAt at h
  split at h <;> try contradiction
  rename_i v eq
  cases h
  exact readMem_sound eq s (by simp)

def testExpr (v:E) (e:Option E) : Bool := e.any (E.beq v)
theorem matches_some {v:E} {e:Option E} (h:testExpr v e=true) : e=some v :=by
  cases e with
  | none => contradiction
  | some y =>
    change E.beq v y=true at h
    exact congrArg some (E.beq_eq h).symm

theorem mem32_cert (s:MachineState) (res:Result) (a:Word) (x:E)
    (cert : testExpr x ((exprAt (alignToDword a) res.st.mem).bind (from32 (byteOffset a/4)))=true) :
    (res.toState s).getWord32 a=(x.eval s).truncate 32 :=by
  have ok:=matches_some cert
  cases h:exprAt (alignToDword a) res.st.mem with
  | none => rw [h] at ok;contradiction
  | some e =>
    rw [h] at ok
    change extractWord32 (memEval s res.st.mem _) _=_
    rw [exprAt_sound s h]
    exact from32_sound s _ (by have := F5_2871.Machine.Base.byteOffset_lt_8 a;omega) _ _ ok

theorem mem8_cert (s:MachineState) (res:Result) (a:Word) (x:E)
    (cert : testExpr x ((exprAt (alignToDword a) res.st.mem).bind (from8 (byteOffset a)))=true) :
    (res.toState s).getByte a=(x.eval s).truncate 8 :=by
  have ok:=matches_some cert
  cases h:exprAt (alignToDword a) res.st.mem with
  | none => rw [h] at ok;contradiction
  | some e =>
    rw [h] at ok
    change extractByte (memEval s res.st.mem _) _=_
    rw [exprAt_sound s h]
    exact from8_sound s _ (F5_2871.Machine.Base.byteOffset_lt_8 a) _ _ ok

#print axioms mem32_cert
#print axioms mem8_cert
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
