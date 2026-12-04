import ShrincsGolfCandidate.BigRung.M.Sig.Fields
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE
import ShrincsGolfCandidate.BigRung.Skeleton.Spec

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (DATA SIG)

theorem data_zero (p : Program) (a : Word) (ha : a.toNat < DATA.base) : (dataState p).getMem a = 0 := by
  by_cases hp : p = .keygen
  · subst p
    have hd : (Image.submission.image .keygen).data = [] := rfl
    simp only [dataState, hd, MachineState.writeBytesAsWords] <;> rfl
  have hb : dataBase (Image.submission.image p) = 16776800 := Image.dataBase_image p hp
  have hd : (Image.submission.image p).data = Image.tableData := Image.image_data p hp
  dsimp only [dataState]
  rw [hb, hd, Image.wbw_frame _ _ _ (by rw [Image.tableData_length]; decide) _
    (Or.inl (by change a.toNat < 16776288 at ha; omega))]; rfl

theorem verify_zero (msg : Message) (pk : PublicKey) (sig : SignatureBytes) (a : Word)
    (hm : 32 ≤ a.toNat) (hp : a.toNat < 64 ∨ 80 ≤ a.toNat)
    (hs : a.toNat < SIG.base ∨ SIG.base + SIG.size ≤ a.toNat) (hd : a.toNat < DATA.base) :
    (verifyInitial msg pk sig).getMem a = 0 := by
  change (writeInput (writeInput (writeInput (dataState .verify) 0 msg) 64 pk) 2048 sig).getMem a = 0
  rw [writeInput_frame _ 2048 sig a (by decide) hs, writeInput_frame _ 64 pk a (by decide) hp,
    writeInput_frame _ 0 msg a (by decide) (Or.inr hm), data_zero _ _ hd]

theorem verify_padding_program (msg : Message) (pk : PublicKey) (sig : SignatureBytes)
    (bad : Rv.tailDw (verifyInitial msg pk sig) 3 >>> 62 ≠ 0) :
    Skeleton.Spec.program .verify (msg, pk, sig) = pure none := by
  have hf := (verify_sigWords msg pk sig).verify_bad_padding msg pk bad
  change (Spec.verify Spec.frozen msg pk sig >>= fun accepted => pure (if accepted then some () else none)) = _
  rw [hf, pure_bind]; rfl

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_zero
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_padding_program
