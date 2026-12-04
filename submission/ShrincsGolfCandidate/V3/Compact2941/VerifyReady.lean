import ShrincsGolfCandidate.V3.Selective2940Loader
import ShrincsGolfCandidate.V3.Compact2941.VerifyInput
import ShrincsGolfCandidate.V3.Compact2941.ShortModel

namespace ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Spec Requests Wire VerifyInput
def mask (q : ShortParts) (l : Fin 4) : Word :=
  ![(q.w02.extractLsb' 0 21).setWidth 64,(q.w13.extractLsb' 0 22).setWidth 64,
    (q.w02.extractLsb' 21 20).setWidth 64,(q.w13.extractLsb' 22 22).setWidth 64] l
structure Ready (m : Message) (pk : PublicKey) (w : Short) (s : MachineState) : Prop where
  call : RetryMachine.Call .message s 15
  packet : hashInput s = reqHMsg (ShortModel.signature w).ctrFts.toNat (ShortModel.signature w).rand m
  low : ∀ a : Word, a.toNat<0x2000 → s.getMem a = (loaded m pk w).getMem a
  flags : s.getMem 0x2408 = (compactView w).bgs.setWidth 64
  masks : ∀ l : Fin 4, s.getMem (BitVec.ofNat 64 (0x2410+8*l.val))=mask (compactView w) l
  counters : ∀ l : Fin 4, s.getMem (BitVec.ofNat 64 (0x23e0+8*l.val)) = BitVec.ofNat 64 ((ShortModel.signature w).ht l).ctr.toNat


def Engine : Prop := ∀ (m : Message) (pk : PublicKey) (b : Selective2940.Public),
  let w := Selective2940.widen b
  ∃ k cy t, k≤2320 ∧ cy≤4250 ∧ Steps Images.verifyImage (initialState SaltImages.submission .verify (m,pk,b)) k cy t ∧
  (if usable (compactView w) then Ready m pk w t else t.pc=0x1f60)

end ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
