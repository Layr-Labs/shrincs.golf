import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeCut
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRead

namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeBlocks
set_option maxRecDepth 10000
set_option maxHeartbeats 450000

def words (s : MachineState) (d : BitVec 256) : Prop :=
  ∀ i : Fin 4, s.getMem (BitVec.ofNat 64 (0xffeae8+8*i.val)) = d.extractLsb' (64*i.val) 64

structure Constants (s : MachineState) : Prop where
  top : s.getMem 0xfffe00=VerifyDecodeCut.cap3
  low : s.getMem 0xfffe08=VerifyDecodeCut.cap0
  mid : s.getMem 0xfffe10=VerifyDecodeCut.cap1
  upper : s.getMem 0xfffe18=VerifyDecodeCut.cap2

private theorem split (x : BitVec 256) :
    VerifyDecodeCut.value (x.extractLsb' 0 64) (x.extractLsb' 64 64)
      (x.extractLsb' 128 64) (x.extractLsb' 192 64) = x.toNat := by
  simp only [VerifyDecodeCut.value,BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  have h:=x.isLt
  omega

theorem run (s : MachineState) (d : BitVec 256) (pc : s.pc=0x1020) (sp : s.getReg .x2=0xffea70)
    (buf : s.getReg .x10=0xffeae8) (mem : words s d) (tables : Constants s) :
    let a := loadDigest.res.toState s
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤140 ∧ c≤140 ∧ VerifyDecodeCut.Frame a t ∧
      (if (DigestGate.decode d).isSome then t.pc=0x11fc else t.pc=0x1420 ∧ t.getReg .x10=0) := by
  intro a
  have r:=VerifyDecodeRead.read s
  obtain ⟨k,c,t,path,hk,hc,fr,sel⟩ := VerifyDecodeCut.gate a r.pc r.stack
    ⟨r.cmp.trans tables.top,(r.constant 2).trans tables.upper,(r.constant 1).trans tables.mid,
      (r.constant 0).trans tables.low⟩
  have eq : VerifyDecodeCut.value (a.getMem 0xffea08) (a.getMem 0xffea10) (a.getMem 0xffea18)
      (a.getReg .x17)=d.toNat := by
    rw [show a.getMem 0xffea08=_ from r.d0,show a.getMem 0xffea10=_ from r.d1,
      show a.getMem 0xffea18=_ from r.d2,show a.getReg .x17=_ from r.upper]
    exact (congrArg (fun v => VerifyDecodeCut.value v _ _ _) (mem 0)).trans <|
      (congrArg (fun v => VerifyDecodeCut.value _ v _ _) (mem 1)).trans <|
      (congrArg (fun v => VerifyDecodeCut.value _ _ v _) (mem 2)).trans <|
      (congrArg (fun v => VerifyDecodeCut.value _ _ _ v) (mem 3)).trans (split d)
  change (if VerifyDecodeCut.value (a.getMem 0xffea08) (a.getMem 0xffea10) (a.getMem 0xffea18)
      (a.getReg .x17)<DigestGate.limit then _ else _ ) at sel
  rw [eq] at sel
  refine ⟨_,_,t,(loadDigest_steps s pc sp buf).trans path,?_,?_,fr,?_⟩
  · change 104+k≤140;omega
  · change 104+c≤140;omega
  · by_cases h : (DigestGate.decode d).isSome
    · rw [if_pos h]; rwa [if_pos ((DigestGate.accept d).mp h)] at sel
    · rw [if_neg h]; rwa [if_neg (fun hl => h ((DigestGate.accept d).mpr hl))] at sel

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeGate
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeGate.run
