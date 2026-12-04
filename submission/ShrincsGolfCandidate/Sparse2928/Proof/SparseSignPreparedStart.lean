import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPreparedCarry
namespace ShrincsGolfCandidate.Sparse2928.SignFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignSaltMemcpy
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
theorem start_ra (sk : SecretKey) (msg : Message) :
    let s:=loaded sk msg
    ∃ t,Steps Images.signImage s launch.res.steps launch.res.cycles t ∧ SignPrep.In t ∧ SignPacket.Words t sk msg ∧
      t.getReg .x1=0x2df8 ∧ t.getReg .x8=80 ∧ t.getMem 0xfffde8=0x1010 := by
  intro s
  let t:=launch.res.toState s
  have path:=path_steps (s:=s) launch trivial (pin_entry (init_entry s (initialState_pc _ _ _)) rfl)
  have m (a : Word) (ha:a.toNat<0xfffde0 ∨ 0xfffdf0≤a.toNat) : t.getMem a=s.getMem a :=
    result_frame_outside_constants launch.res s 0xfffde0 0xfffdf0 a ha (by decide +kernel)
  have w:=actual sk msg
  refine ⟨t,path,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro i;exact (m _ (by fin_cases i <;> exact Or.inl (by decide))).trans (w.key i)
  · intro i;exact (m _ (by fin_cases i <;> exact Or.inl (by decide))).trans (w.msg i)
  · intro a ha;exact (m _ (Or.inr ha)).trans (w.data a ha)


end ShrincsGolfCandidate.Sparse2928.SignFront
