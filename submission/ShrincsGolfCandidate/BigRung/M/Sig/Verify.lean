import ShrincsGolfCandidate.BigRung.M.Sig.Fields
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE
import ShrincsGolfCandidate.BigRung.Skeleton.Spec

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (DATA SIG)

theorem data_zero (p : Program) (a : Word) (ha : a.toNat < DATA.base) (hp : p ≠ .keygen := by decide) :
    (dataState p).getMem a = 0 := by
  have hb : dataBase (Image.submission.image p) = DATA.base := Image.dataBase_image p hp
  have hd : (Image.submission.image p).data = Image.dataBytes := by
    cases p
    · exact absurd rfl hp
    · rfl
    · rfl
  dsimp only [dataState]
  rw [hb, hd, Image.wbw_frame _ _ _ (by rw [Image.dataBytes_length]; decide) _ (Or.inl ha)]; rfl

theorem verify_zero (msg : Message) (pk : PublicKey) (sig : SignatureBytes) (a : Word)
    (hm : 32 ≤ a.toNat) (hp : a.toNat < 64 ∨ 80 ≤ a.toNat)
    (hs : a.toNat < SIG.base ∨ SIG.base + SIG.size ≤ a.toNat) (hd : a.toNat < DATA.base) :
    (verifyInitial msg pk sig).getMem a = 0 := by
  change (writeInput (writeInput (writeInput (dataState .verify) 0 msg) 64 pk) 2048 sig).getMem a = 0
  rw [writeInput_frame _ 2048 sig a (by decide) hs, writeInput_frame _ 64 pk a (by decide) hp,
    writeInput_frame _ 0 msg a (by decide) (Or.inr hm), data_zero .verify _ hd]

theorem verify_padding_program (msg : Message) (pk : PublicKey) (sig : SignatureBytes)
    (bad : Rv.tailDw (verifyInitial msg pk sig) 3 >>> 62 ≠ 0) :
    Skeleton.Spec.program .verify (msg, pk, sig) = pure none := by
  have hf := (verify_sigWords msg pk sig).verify_bad_padding msg pk bad
  change (Spec.verify Spec.frozen msg pk sig >>= fun accepted => pure (if accepted then some () else none)) = _
  rw [hf, pure_bind]; rfl

section

open Image (verifyImage)

shrincs_block paddingFront := pathRun {} verifyImage 0x1010 5 0x1000 SymState.init
shrincs_block paddingEnd := pathRun {} verifyImage 0x1118 3 0x110c SymState.init

theorem verify_padding_run (msg : Message) (pk : PublicKey) (sig : SignatureBytes)
    (hu : Spec.unpack sig = none) : ∃ t : MachineState, ∀ fuel : ℕ,
    Riscv.execute verifyImage (fuel + 8) (verifyInitial msg pk sig) =
      pure { exit := .failure, state := t, cycles := 8, compressions := 0 } := by
  let s := verifyInitial msg pk sig
  have bad : Rv.tailDw s 3 >>> 62 ≠ 0 := fun hz => by
    have ok := (verify_sigWords msg pk sig).padding_ok.mp hz
    simp [hu] at ok
  have pc : s.pc = 0x1000 := by
    simp only [s, verifyInitial, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.pc_setReg, MachineState.pc_writeBytesAsWords, initialMachine]
  have front := (Lib.block paddingFront s pc (by simp [paddingFront.res])).1
  let m := paddingFront.res.toState s
  have fetchBr : fetch verifyImage m = some (.base (.BNE .x6 .x0 0xfc)) := by
    unfold fetch; rw [show m.pc = 0x1010 from rfl]; rfl
  have br := Dig.DECODE.bne_steps fetchBr
  have ne : m.getReg .x6 ≠ m.getReg .x0 := bad
  rw [if_pos ne, show m.pc + signExtend13 0xfc = 0x110c from rfl] at br
  have last := Lib.block paddingEnd (m.setPC 0x110c) rfl (by simp [paddingEnd.res])
  let t := paddingEnd.res.toState (m.setPC 0x110c)
  have path : Steps verifyImage s 7 7 t := front.trans (br.trans last.1)
  have hf : fetch verifyImage t = some (.base .ECALL) := last.2 rfl
  have halt (fuel : ℕ) : Riscv.execute verifyImage (fuel + 1) t =
      pure { exit := .failure, state := t, cycles := 1, compressions := 0 } := by
    simp [Riscv.execute, hf, show t.getReg .x5 = 1 from rfl, show t.getReg .x10 = 1 from rfl]
  refine ⟨t, fun fuel => ?_⟩
  change Riscv.execute verifyImage ((fuel + 1) + 7) s = _
  rw [Rv.Steps.execute path, halt]; simp [Execution.charge]

end

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_zero
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_padding_program
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_padding_run
