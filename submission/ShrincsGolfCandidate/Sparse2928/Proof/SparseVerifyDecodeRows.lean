import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRow
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord VerifyDecodeDivide VerifyDecodeRowHead
open VerifyDecodeRowLoop (writeAll)
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

shrincs_block advance := symRunAux {} (Images.verifyCode.drop 174) 0x12b8 3 SymState.init
theorem steps (s : MachineState) (pc:s.pc=0x12b8) :
    Steps Images.verifyImage s 3 3 (advance.res.toState s) :=
  block_steps advance (codeAt_drop Images.verifyImage 0x12b8 174 rfl (by decide)) trivial (init_entry s pc)
private theorem ifs (p q : Prop) [Decidable p] [Decidable q] (u v : Word) (h:p↔q) :
    (if p then u else v)=(if q then u else v) := by
  by_cases a:p
  · simp only [if_pos a,if_pos (h.mp a)]
  · simp only [if_neg a,if_neg (fun b => a (h.mpr b))]

theorem nextPC (s : MachineState) (j : Fin 11) (hj:s.getReg .x10=W j.val) (last:s.getReg .x29=11) :
    (advance.res.toState s).pc=(if j.val+1=11 then 0x141c else 0x12c4) := by
  have e : advance.res.pc=E.ite .eq (.bin .add (.reg .x10) (.c 1)) (.reg .x29) (.c 0x141c) (.c 0x12c4) :=rfl
  simp only [Result.toState,SymState.toState_pc,e,E.eval,CmpOp.eval,BinOp.eval]
  apply ifs
  rw [hj,last]
  have b : ∀ i : Fin 11,(W i.val+1 == (11:Word))=true ↔ i.val+1=11 := by decide +kernel
  exact b j

theorem nextRow (s : MachineState) (j : Fin 11) (hj:s.getReg .x10=W j.val) :
    (advance.res.toState s).getReg .x10=W (j.val+1) := by
  change s.getReg .x10+1#64=_
  rw [hj];exact BitVec.ofNat_add_ofNat _ _

theorem preserve (s : MachineState) : preserves s (advance.res.toState s) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

def word (work : Nat→Nat) (j : Nat) := RankedWords.unrank (decide (j=10)) 0 (amount j)
  (work j%den j) (VerifyDecodePut.count j)
def writeRows (work : Nat→Nat) (m : Word→Word) (j : Nat) : Nat → Word→Word
  | 0 => m
  | n+1 => writeRows work (writeAll j 0 m (word work j)) (j+1) n

theorem loop (work : Nat→Nat) (succ : ∀ i, i<10 → work i/1190=work (i+1))
    (fuel j : Nat) (s : MachineState) (pc:s.pc=0x12c4) (x10:s.getReg .x10=W j)
    (fix : Fixed s) (tab : VerifyDecodeData.Present s) (numEq:num (input s)=work j)
    (count:j+fuel=11) (more:0<fuel) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤703*fuel ∧ c≤703*fuel ∧ t.pc=0x141c ∧
      t.mem=writeRows work s.mem j fuel ∧ preserves s t := by
  induction fuel generalizing j s with
  | zero => omega
  | succ n ih =>
    let jj : Fin 11:=⟨j,by omega⟩
    obtain ⟨k,c,t,body,kb,cb,done,mem,numQ,jr,pr,tt⟩:=VerifyDecodeRow.row s jj pc x10 fix tab
    rw [numEq] at mem numQ
    have ft:=keep_fixed pr fix
    let a:=advance.res.toState t
    have path:=body.trans (steps t done)
    have apc:=nextPC t jj jr ft.x29
    have aset:=nextRow t jj jr
    have fa:=keep_fixed (preserve t) ft
    have ta:VerifyDecodeData.Present a := tt
    have fr:preserves s a := fun r hr => (preserve t r hr).trans (pr r hr)
    have am:a.mem=writeAll j 0 s.mem (word work j) := mem
    change (advance.res.toState t).pc=(if j+1=11 then _ else _) at apc
    cases n with
    | zero =>
      rw [if_pos (by omega)] at apc
      exact ⟨k+3,c+3,a,path,by omega,by omega,apc,am,fr⟩
    | succ n =>
      rw [if_neg (by omega)] at apc
      have eq : num (input a)=work (j+1) := by
        change num (output t)=_
        change num (output t)=work j/den j at numQ
        rw [numQ,den,if_neg (by omega)]
        exact succ j (by omega)
      obtain ⟨k',c',u,p',ku,cu,pc',mu,fu⟩:=ih (j+1) a apc aset fa ta eq (by omega) (by omega)
      rw [am] at mu
      exact ⟨_,_,u,path.trans p',by omega,by omega,pc',mu,fun r h => (fu r h).trans (fr r h)⟩
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRows
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeRows.loop
