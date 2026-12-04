import ShrincsGolfCandidate.BigRung.Image.Loaded
import ShrincsGolfCandidate.BigRung.Rv.Words
import ShrincsGolfCandidate.ShrincsLoading

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv

abbrev SignatureBytes := Bytes Spec.SIGNATURE_BYTES

abbrev verifyInitial (msg : Message) (pk : PublicKey) (sig : SignatureBytes) : MachineState :=
  initialState Image.submission .verify (msg, pk, sig)

def SigWords (s : MachineState) (sig : SignatureBytes) : Prop :=
  ∀ j < SIG.size / 8, s.getMem (SIG.dw j) = sig.extractLsb' (64 * j) 64

theorem SigWords.congr {s t : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    (same : ∀ a, SIG.contains a → t.getMem a = s.getMem a) : SigWords t sig := by
  intro j hj
  rw [same _ (SIG.dw_contains j (by change j < 414 at hj; change 8 * j < 3312; omega) (by decide)), h j hj]

theorem SigWords.frame {s t : MachineState} {sig : SignatureBytes} {r : Region}
    (h : SigWords s sig) (hf : Frame s t r) (hd : r.Disjoint SIG) : SigWords t sig :=
  h.congr fun a ha => hf a (fun hr => (Region.ne_of_disjoint hd hr ha) rfl)

def writeInput {n : ℕ} (s : MachineState) (base : ℕ) (v : Bytes n) : MachineState :=
  s.writeBytesAsWords (BitVec.ofNat 64 base) (bytes v)

def dataState (p : Program) : MachineState :=
  let im := Image.submission.image p
  Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase im)) im.data

theorem writeInput_word {n : ℕ} (s : MachineState) (base : ℕ) (v : Bytes n) (j : ℕ)
    (hj : 8 * j + 8 ≤ n) (hb : base + n + 8 < 2 ^ 64) :
    (writeInput s base v).getMem (BitVec.ofNat 64 (base + 8 * j)) = v.extractLsb' (64 * j) 64 :=
  ShrincsLoading.written_value v j s base hj hb

theorem writeInput_frame {n : ℕ} (s : MachineState) (base : ℕ) (v : Bytes n) (a : Word)
    (hb : base + 8 * ((n + 7) / 8) < 2 ^ 64)
    (ha : a.toNat < base ∨ base + 8 * ((n + 7) / 8) ≤ a.toNat) :
    (writeInput s base v).getMem a = s.getMem a := by
  apply Image.wbw_frame <;> simpa only [bytes, List.length_map, List.length_range] using ‹_›

private theorem verify_mem (msg : Message) (pk : PublicKey) (sig : SignatureBytes) (a : Word) :
    (verifyInitial msg pk sig).getMem a =
      (writeInput (writeInput (writeInput (dataState .verify) 0 msg) 64 pk) 2048 sig).getMem a := rfl

theorem verify_sigWords (msg : Message) (pk : PublicKey) (sig : SignatureBytes) :
    SigWords (verifyInitial msg pk sig) sig := by
  intro j hj
  rw [verify_mem]
  apply writeInput_word
  · change j < 414 at hj; change 8 * j + 8 ≤ 3312; omega
  · decide

theorem verify_msg (msg : Message) (pk : PublicKey) (sig : SignatureBytes) (j : ℕ) (hj : j < 4) :
    (verifyInitial msg pk sig).getMem (MSG.dw j) = msg.extractLsb' (64 * j) 64 := by
  have ha : (MSG.dw j).toNat < 64 := by
    change (0 + 8 * j) % 2 ^ 64 < 64; omega
  rw [verify_mem, writeInput_frame _ 2048 _ _ (by decide) (Or.inl (by omega)),
    writeInput_frame _ 64 _ _ (by decide) (Or.inl ha)]
  exact writeInput_word _ 0 msg j (by omega) (by decide)

theorem verify_pk (msg : Message) (pk : PublicKey) (sig : SignatureBytes) (j : ℕ) (hj : j < 2) :
    (verifyInitial msg pk sig).getMem (PK.dw j) = pk.extractLsb' (64 * j) 64 := by
  have ha : (PK.dw j).toNat < 2048 := by
    change (64 + 8 * j) % 2 ^ 64 < 2048; omega
  rw [verify_mem, writeInput_frame _ 2048 _ _ (by decide) (Or.inl ha)]
  exact writeInput_word _ 64 pk j (by omega) (by decide)

theorem verify_pk128 (msg : Message) (pk : PublicKey) (sig : SignatureBytes) :
    read128 (verifyInitial msg pk sig) 64 = pk := by
  change (verifyInitial msg pk sig).getMem (PK.dw 1) ++ (verifyInitial msg pk sig).getMem (PK.dw 0) = pk
  rw [verify_pk _ _ _ 1 (by decide), verify_pk _ _ _ 0 (by decide)]
  exact hi64_append_lo64 pk

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_sigWords
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_msg
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_pk128
