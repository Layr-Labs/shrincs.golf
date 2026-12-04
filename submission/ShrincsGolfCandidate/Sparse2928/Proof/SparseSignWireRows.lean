import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireStream
namespace ShrincsGolfCandidate.Sparse2928.SignWireRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireState
set_option maxRecDepth 18000
set_option maxHeartbeats 850000
theorem rows (s : MachineState) (w : Wire.Signature) (raw : Raw s w) (start : Loop s 0)
    (initial : Stream s w 2 23168) (n : Nat) (cap:n≤180) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤72*n ∧ c≤72*n ∧ Loop t n ∧
      Stream t w (2+2*n) (SignWireHigh.writtenBit n) ∧ ∀ a,outside a→t.getMem a=s.getMem a := by
  induction n with
  | zero => exact ⟨0,0,s,.refl s,by decide,by decide,start,initial,fun _ _=>rfl⟩
  | succ n ih =>
    obtain ⟨k,c,t,path,kb,cb,loop,acc,unchanged⟩:=ih (by omega)
    let j:Fin 180:=⟨n,by omega⟩
    obtain ⟨q,e,v,step,qb,eb,next,m⟩:=SignWireSlotNative.run t j loop
    have good:=slot_stream t w j (raw.frame unchanged) acc
    refine ⟨_,_,v,path.trans step,by omega,by omega,next,?_,?_⟩
    · change Stored v.mem w _ _;rw [m];exact good
    · intro a out;exact ((congrFun m a).trans (slot_outside t j a out)).trans (unchanged a out)

theorem full (s : MachineState) (w : Wire.Signature) (raw : Raw s w) (start : Loop s 0)
    (initial : Stream s w 2 23168) : ∃ k c t,Steps Images.signImage s k c t ∧ k≤12960 ∧ c≤12960 ∧
      Loop t 180 ∧ Stream t w 362 23306 ∧ ∀ a,outside a→t.getMem a=s.getMem a := rows s w raw start initial 180 (by decide)
end ShrincsGolfCandidate.Sparse2928.SignWireRows
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireRows.full
