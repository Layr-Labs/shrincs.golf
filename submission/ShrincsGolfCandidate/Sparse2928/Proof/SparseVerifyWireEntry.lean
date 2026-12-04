import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWirePrep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireCounters
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyCaller
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireFields
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option exponentiation.threshold 30000

abbrev loaded := PublicPadding.start
def withMsg (m : Message) := VerifyDecodeData.embedded.writeBytesAsWords 48 (bytes m)
def withKey (m : Message) (pk : PublicKey) := (withMsg m).writeBytesAsWords 32 (bytes pk)

theorem loaded_mem (m : Message) (pk : PublicKey) (w : Wire.Signature) (a : Word) :
    (loaded m pk w).getMem a=((withKey m pk).writeBytesAsWords 80 (bytes w)).getMem a := rfl

theorem written_out {n : Nat} (x : Bytes n) (s : MachineState) (base : Nat) (a : Word)
    (bound : base+8*n<2^64) (out : a.toNat<base ∨ base+n≤a.toNat) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) (bytes x)).getMem a=s.getMem a := by
  have h:=written_frame (bytes x) s base a.toNat (by simpa only [bytes_length] using bound)
    a.isLt (by simpa only [bytes_length] using out)
  simpa using h

theorem data (m : Message) (pk : PublicKey) (w : Wire.Signature) : VerifyDecodeData.Present (loaded m pk w) := by
  intro a ha
  rw [loaded_mem]
  exact (written_out w (withKey m pk) 80 a (by decide) (by omega)).trans <|
    (written_out pk (withMsg m) 32 a (by decide) (by omega)).trans <|
      written_out m VerifyDecodeData.embedded 48 a (by decide) (by omega)

theorem message (m : Message) (pk : PublicKey) (w : Wire.Signature) (i : Fin 4) :
    (loaded m pk w).getMem (BitVec.ofNat 64 (48+8*i.val))=_root_.Sparse2928.mword m i.val := by
  let a:=BitVec.ofNat 64 (48+8*i.val)
  have eq:a.toNat=48+8*i.val := Nat.mod_eq_of_lt (by omega)
  rw [loaded_mem]
  apply (written_out w (withKey m pk) 80 a (by decide) (by rw [eq];omega)).trans
  apply (written_out pk (withMsg m) 32 a (by decide) (by rw [eq];omega)).trans
  unfold _root_.Sparse2928.mword
  rw [show 64*i.val=8*(8*i.val) by omega]
  exact written_value 32 m 48 (8*i.val) VerifyDecodeData.embedded (by decide) (by omega) (by omega)

theorem key (m : Message) (pk : PublicKey) (w : Wire.Signature) (i : Fin 2) :
    (loaded m pk w).getMem (BitVec.ofNat 64 (32+8*i.val))=pk.extractLsb' (64*i.val) 64 := by
  let a:=BitVec.ofNat 64 (32+8*i.val)
  have eq:a.toNat=32+8*i.val := Nat.mod_eq_of_lt (by omega)
  rw [loaded_mem]
  apply (written_out w (withKey m pk) 80 a (by decide) (by rw [eq];omega)).trans
  rw [show 64*i.val=8*(8*i.val) by omega]
  exact written_value 16 pk 32 (8*i.val) (withMsg m) (by decide) (by omega) (by omega)

def publicLocation (a : Word) := a.toNat<0xffecb0 ∨ 0xfffe00≤a.toNat
theorem guard (m : Message) (pk : PublicKey) (w : Wire.Signature) (p : Wire.Decoded) (decoded : Wire.decodeNodes w=some p) :
    let s:=loaded m pk w
    ∃ t,Steps Images.verifyImage s 21 21 t ∧ VerifyWirePrep.Input t ∧ t.getMem 0xfffdf8=0x1014 ∧
      (∀ a : Word,publicLocation a→t.getMem a=s.getMem a) := by
  intro s
  have good : VerifyGuard.invalid s=false := by
    cases hg:VerifyGuard.invalid s with
    | false => rfl
    | true =>
      have no:Wire.decode w=none := (PublicPadding.padding m pk w).mp hg
      simp [Wire.decodeNodes,no] at decoded
  have pc : (VerifyGuard.check.res.toState s).pc=0x2364 := by rw [VerifyGuard.guard_pc,good];rfl
  refine ⟨_,VerifyGuard.toGuard s (initialState_pc _ _ _) rfl,⟨pc,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  intro a h;apply result_frame_outside_constants VerifyGuard.check.res s 0xffecb0 0xfffe00 a h (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.VerifyWireEntry
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireEntry.guard
