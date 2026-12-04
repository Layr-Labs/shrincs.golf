import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 20000

/-- Every instruction that takes an ordinary step is shared with the final image. -/
def compatible : List (BitVec 32) → List (BitVec 32) → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => (x==0x73#32 || x==y) && compatible xs ys

private theorem at_compatible {l r : List (BitVec 32)} (ok : compatible l r=true)
    {k : Nat} {w : BitVec 32} (hw : l[k]?=some w) : w=0x73#32 ∨ r[k]?=some w := by
  induction l generalizing r k with
  | nil => simp at hw
  | cons x xs ih =>
    cases r with
    | nil => simp [compatible] at ok
    | cons y ys =>
      simp only [compatible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
      cases k with
      | zero =>
        have eq : x=w := Option.some.inj hw
        rcases ok.1 with a|a
        · exact .inl (eq.symm.trans a)
        · exact .inr (congrArg some (a.symm.trans eq))
      | succ k => exact ih ok.2 hw

theorem ordinary_of_compatible {a b : Image} (ok : compatible a.code b.code=true)
    {s t n c} (p : Steps a s n c t) : Steps b s n c t := by
  induction p with
  | refl => exact .refl _
  | @step s t u i k c hf hs _ ih =>
    apply Steps.step (i:=i) _ hs ih
    unfold fetch at hf ⊢
    split_ifs at hf ⊢ with h
    let j := (s.pc.toNat-4096)/4
    cases hw : a.code[j]? with
    | none =>
      change (match a.code[j]? with | some w => decodeInstruction w | none => none)=some i at hf
      rw [hw] at hf;cases hf
    | some w =>
      change (match a.code[j]? with | some w => decodeInstruction w | none => none)=some i at hf
      rw [hw] at hf
      change decodeInstruction w=some i at hf
      obtain rfl|eq := at_compatible ok hw
      · exact (ordinaryStep_ne_ecall hs (Option.some.inj hf).symm).elim
      · change (match b.code[j]? with | some w => decodeInstruction w | none => none)=some i
        rw [eq];exact hf

/-- The signer changes two ordinary call sites outside its existing algorithmic subroutines. -/
def signMirror : Image := ⟨(Images.signCode.set 69 0x73#32).set 216 0x73#32,[]⟩
/-- The verifier changes its startup and two decoder call sites. -/
def verifyMirror : Image := ⟨((Images.verifyCode.set 2 0x73#32).set 44 0x73#32).set 297 0x73#32,[]⟩

theorem compatible_sign : compatible signMirror.code WidthImages.signImage.code=true := rfl
theorem compatible_verify : compatible verifyMirror.code WidthImages.verifyImage.code=true := rfl
theorem ordinary_sign {s t n c} (p : Steps signMirror s n c t) : Steps WidthImages.signImage s n c t :=
  ordinary_of_compatible compatible_sign p
theorem ordinary_verify {s t n c} (p : Steps verifyMirror s n c t) : Steps WidthImages.verifyImage s n c t :=
  ordinary_of_compatible compatible_verify p
#print axioms ordinary_verify
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
