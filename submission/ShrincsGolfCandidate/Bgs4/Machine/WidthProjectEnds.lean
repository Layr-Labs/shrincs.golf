import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectRows
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
def oldPc (j : Fin 5) : Word := ([0x1030,0x1090,0x1188,0x12e4,0x13d8] : List Word).getD j.val 0
def oldIndex (k : Nat) : Option (Fin 5) :=
  if k=12 then some 0 else if k=36 then some 1 else if k=98 then some 2 else if k=185 then some 3
  else if k=246 then some 4 else none
def oldAgree (k : Fin 264) : Bool :=
  match oldIndex k with
  | none => decide (Images.keygenCode[k.val]? = image.code[k.val]? ∧ Images.keygenCode[k.val]? ≠ some 0x73#32)
  | some j => decide (Images.keygenCode[k.val]? = some 0x73#32 ∧ BitVec.ofNat 64 (4096+4*k.val) = oldPc j)
theorem old_agree : ∀ k, oldAgree k=true := by decide
theorem jump_in (j : Fin 5) : Op image (oldPc j) (.jal .x0 (start j - oldPc j)) := by fin_cases j <;> rfl
theorem check_in (j : Fin 5) : Op image (start j) (.branch .ne .x5 .x0 644) := by fin_cases j <;> rfl
theorem zero_w (j : Fin 5) : Op image (loc j 604) (.alu .x5 .add (.reg .x0) (.imm 0)) := by fin_cases j <;> rfl
theorem wide_back (j : Fin 5) : Op image (loc j 612) (.jal .x0 ((oldPc j+4)-loc j 612)) := by fin_cases j <;> rfl
theorem zero_n (j : Fin 5) : Op image (loc j 616) (.alu .x5 .add (.reg .x0) (.imm 0)) := by fin_cases j <;> rfl
theorem load_n (j : Fin 5) : Op image (loc j 624) (.load .d .x5 .x12 16) := by fin_cases j <;> rfl
theorem mask_n (j : Fin 5) : Op image (loc j 628) (.alu .x5 .and (.reg .x5) (.imm (~~~1#64))) := by fin_cases j <;> rfl
theorem store_n (j : Fin 5) : Op image (loc j 632) (.store .d .x12 .x5 16) := by fin_cases j <;> rfl
theorem reset_n (j : Fin 5) : Op image (loc j 636) (.alu .x5 .add (.reg .x0) (.imm 0)) := by fin_cases j <;> rfl
theorem back_n (j : Fin 5) : Op image (loc j 640) (.jal .x0 ((oldPc j+4)-loc j 640)) := by fin_cases j <;> rfl
def hookHash (j : Fin 5) (b : Bool) := if b then loc j 620 else loc j 608
theorem hash_fetch (j : Fin 5) (b : Bool) (s : MachineState) (pc : s.pc=hookHash j b) :
    fetch image s=some (.base .ECALL) := by
  unfold fetch
  rw [pc]
  fin_cases j <;> cases b <;> rfl
theorem other_fetch (j : Fin 5) (s : MachineState) (pc : s.pc=loc j 644) :
    fetch image s=some (.base .ECALL) := by unfold fetch;rw [pc];fin_cases j <;> rfl

theorem old_split (s : MachineState) (i : Instruction) (hf : fetch Images.keygenImage s=some i) :
    (∃ j, s.pc=oldPc j ∧ i=.base .ECALL) ∨ (fetch image s=some i ∧ i≠.base .ECALL) := by
  unfold fetch at hf
  split_ifs at hf with hp
  · let idx := (s.pc.toNat-4096)/4
    cases hw : Images.keygenImage.code[idx]? with
    | none =>
      change (match Images.keygenImage.code[idx]? with | some w => decodeInstruction w | none => none) = some i at hf
      rw [hw] at hf;cases hf
    | some w =>
      change (match Images.keygenImage.code[idx]? with | some w => decodeInstruction w | none => none) = some i at hf
      rw [hw] at hf;dsimp only at hf
      have len : idx<264 := by
        exact (List.getElem?_eq_some_iff.mp hw).choose
      have ok := old_agree ⟨idx,len⟩
      unfold oldAgree at ok
      cases hx : oldIndex idx with
      | some j =>
        simp only [hx,decide_eq_true_eq] at ok
        change Images.keygenCode[idx]?=some w at hw
        have ww : w=0x73#32 := Option.some.inj (hw.symm.trans ok.1)
        refine Or.inl ⟨j,?_,?_⟩
        · rw [←ok.2];apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat];dsimp [idx] at *;omega
        · subst w;exact (Option.some.inj hf).symm
      | none =>
        simp only [hx,decide_eq_true_eq] at ok
        have nw : image.code[idx]?=some w := ok.1.symm.trans hw
        refine Or.inr ⟨?_,?_⟩
        · unfold fetch;rw [if_pos hp]
          change (match image.code[idx]? with | some w => decodeInstruction w | none => none)=_
          rw [nw];exact hf
        · intro eq;subst i
          apply ok.2
          -- The dispatcher recognizes ECALL only at its exact singleton encoding.
          have yes : ∀ j : Fin 264, ((Images.keygenCode[j.val]?.bind decodeInstruction).map isEcall = some true) →
              Images.keygenCode[j.val]?=some 0x73#32 := by decide
          apply yes ⟨idx,len⟩
          change Images.keygenCode[idx]?=some w at hw
          rw [hw];change (decodeInstruction w).map isEcall=some true;rw [hf];rfl
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
