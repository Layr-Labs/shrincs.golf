import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Machine.Rv

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Code
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def rom (i : Nat) : BitVec 32 :=
  .ofNat 32 ((signCodeChunks.getD (i/64) 0) >>> (32*(i%64)))

def window (start n : Nat) := (List.range n).map fun i => rom (start+i)

theorem codeAt (start : Nat) (ws : List (BitVec 32)) (inside : start+ws.length≤3329)
    (wordsMatch : ∀ i : Fin ws.length, ws[i]=rom (start+i.val)) :
    CodeAt signImage (.ofNat 64 (4096+4*start)) ws := by
  have hn : (BitVec.ofNat 64 (4096+4*start)).toNat=4096+4*start := Nat.mod_eq_of_lt (by omega)
  have length := signCode_length
  have span : (signCode.drop start).take ws.length=ws := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop]; omega
    · intro i hi h
      rw [List.getElem_take,List.getElem_drop]
      simp only [signCode_literal,sectionWords_getElem]
      exact (wordsMatch ⟨i,h⟩).symm
  unfold CodeAt
  rw [hn,show (4096+4*start-4096)/4=start by omega]
  exact ⟨by omega,by omega,by omega,span ▸ List.take_prefix ws.length (signCode.drop start)⟩

theorem window_at (start n : Nat) (inside : start+n≤3329) :
    CodeAt signImage (.ofNat 64 (4096+4*start)) (window start n) := by
  apply codeAt
  · simpa [window] using inside
  · intro i
    change ((List.range n).map (fun i => rom (start+i)))[i.val]=_
    rw [List.getElem_map,List.getElem_range]

#print axioms codeAt
end ShrincsGolfCandidate.Caps2833.Signer.Code
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.ForestMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 800000
/-- Only aligned words inside guest memory are accessible as raw storage. -/
def invisible (a:Word) := a.toNat%8≠0 ∨ MEMORY_BYTES≤a.toNat
private theorem small_ne {a b:Word}{n:Nat}(dead:invisible a)(ok:accessValid b n)(pos:0<n): a≠alignToDword b:=by
  rintro rfl
  simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [invisible,alignToDword_toNat] at dead
  omega
private theorem full_ne {a b:Word}(dead:invisible a)(ok:accessValid b 8): a≠b:=by
  rintro rfl
  simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold invisible at dead
  omega

private theorem pcget (s:MachineState)(pc a:Word):(s.setPC pc).getMem a=s.getMem a:=rfl
private theorem regget (s:MachineState)(r:Reg)(v a:Word):(s.setReg r v).getMem a=s.getMem a:=by cases r <;>rfl
private theorem writeget (s:MachineState)(a b v:Word)(ne:a≠b):(s.setMem b v).getMem a=s.getMem a:=by
  simp [MachineState.setMem,MachineState.getMem,ne]

private theorem ite_some {b:Bool}{s t:MachineState}(h:(if b then some s else none)=some t):b=true ∧ s=t:=by
  cases b <;>simp_all
private theorem next (s t:MachineState)(ins:Instruction)(step:ordinaryStep s ins=some t)(a:Word)(dead:invisible a):t.getMem a=s.getMem a:=by
  cases ins with
  | word op rd r z=>cases step;exact (pcget ..).trans (regget ..)
  | sraiw rd x n=>cases step;exact (pcget ..).trans (regget ..)
  | base i=>
    cases i <;> simp only [ordinaryStep,memoryArgumentsValid,memAccess,Bool.true_eq,if_true] at step <;>
      first
      | contradiction
      | (cases step;solve | simp only [execInstrBr,pcget,regget] | (simp only [execInstrBr];split <;> rfl))
      | (obtain ⟨ok,rfl⟩:=ite_some step
         simp only [execInstrBr,pcget,regget,MachineState.setByte,MachineState.setHalfword,MachineState.setWord32]
         first | done | exact writeget _ _ _ _ (full_ne dead ok) | exact writeget _ _ _ _ (small_ne dead ok (by decide)))

theorem frame {img:Image}{s t:MachineState}{n c:Nat} (run:Steps img s n c t)(a:Word)(dead:invisible a):t.getMem a=s.getMem a:=by
 induction run with
 | refl=>rfl
 | step _ e _ ih=>exact ih.trans (next _ _ _ e _ dead)
#print axioms frame
end ShrincsGolfCandidate.Caps2833.Signer.ForestMemory
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.KGCode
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
end ShrincsGolfCandidate.Caps2833.Signer.KGCode
end
