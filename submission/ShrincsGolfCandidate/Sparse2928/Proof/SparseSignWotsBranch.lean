import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsControl
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeReadbackWord
namespace ShrincsGolfCandidate.Sparse2928.SignWotsBranch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsCall SignWotsControl
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

theorem fromUnchanged {s t l} (saved:SignWotsExit.Saved s t) (m:t.mem=s.mem) : Frame s t l :=
  ⟨saved,congrArg (fun mem=>SignDecodeReadback.read32 mem (neighbor l)) m,fun a _ _=> congrFun m a⟩
theorem touched {s t l n} (m:t.mem=updated s l (W n)) :
    ctr t l n ∧ t.getWord32 (neighbor l)=s.getWord32 (neighbor l) ∧
    ∀ a,a≠alignToDword (addr l)→t.getMem a=s.getMem a := by
  have rd (a : Word) : t.getWord32 a=(s.setWord32 (addr l) ((W n).truncate 32)).getWord32 a :=
    congrArg (fun mem=> SignDecodeReadback.read32 mem a) m
  have t32 : (W n).truncate 32 = BitVec.ofNat 32 n:=by apply BitVec.eq_of_toNat_eq;simp [BitVec.truncate,BitVec.toNat_ofNat]
  constructor
  · unfold ctr;rw [rd];fin_cases l
    · exact (SignDecodeReadback.word_halves _ _ (1:Fin 2) (1:Fin 2)).trans (by rw [if_pos rfl];exact t32)
    · exact (SignDecodeReadback.word_halves _ _ (0:Fin 2) (0:Fin 2)).trans (by rw [if_pos rfl];exact t32)
    · exact (SignDecodeReadback.word_halves _ _ (1:Fin 2) (1:Fin 2)).trans (by rw [if_pos rfl];exact t32)
    · exact (SignDecodeReadback.word_halves _ _ (0:Fin 2) (0:Fin 2)).trans (by rw [if_pos rfl];exact t32)
  constructor
  · rw [rd];fin_cases l
    · exact (SignDecodeReadback.word_halves (s.getMem 16773720) ((W n).truncate 32) (0:Fin 2) (1:Fin 2)).trans (if_neg (by decide))
    · exact (SignDecodeReadback.word_halves (s.getMem 16773728) ((W n).truncate 32) (1:Fin 2) (0:Fin 2)).trans (if_neg (by decide))
    · exact (SignDecodeReadback.word_halves (s.getMem 16773728) ((W n).truncate 32) (0:Fin 2) (1:Fin 2)).trans (if_neg (by decide))
    · exact (SignDecodeReadback.word_halves (s.getMem 16773736) ((W n).truncate 32) (1:Fin 2) (0:Fin 2)).trans (if_neg (by decide))
  · intro a ne
    change t.mem a=s.mem a
    rw [m];change (if a==alignToDword (addr l) then _ else _)=_
    simp only [beq_iff_eq,if_neg ne]

def checkState (l:Fin 4) := pin (pin SymState.init .x25 1) .x27 (W (htCtrBits l))
shrincs_block check0 := symRunAux {} (Images.signCode.drop 1658) 0x29e8 2 (checkState 0)
shrincs_block check1 := symRunAux {} (Images.signCode.drop 1658) 0x29e8 2 (checkState 1)
shrincs_block check2 := symRunAux {} (Images.signCode.drop 1658) 0x29e8 2 (checkState 2)
shrincs_block check3 := symRunAux {} (Images.signCode.drop 1658) 0x29e8 2 (checkState 3)

theorem check (s:MachineState) (l:Fin 4) (n:Nat) (pc:s.pc=0x29e8) (one:s.getReg .x25=1)
    (bits:s.getReg .x27=W (htCtrBits l)) (rr:s.getReg .x14=W n) (small:n≤cap l) :
    ∃ t,Steps Images.signImage s 2 2 t ∧ t.pc=(if n=cap l then 0x2a70 else 0x29f0) ∧
      t.getReg .x14=W n ∧ t.getReg .x2=s.getReg .x2 ∧ SignWotsExit.Saved s t ∧ t.mem=s.mem := by
  have lim:=caps l
  have wiff : W n = W (cap l) ↔ n=cap l := by
    constructor
    · intro e;have h:=congrArg BitVec.toNat e
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :n<2^64),Nat.mod_eq_of_lt (by omega : cap l<2^64)] using h
    · intro e;rw [e]
  fin_cases l
  · refine ⟨_,block_steps check0 (codeAt_drop Images.signImage 0x29e8 1658 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) one) bits),?_,rr,rfl,?_,rfl⟩
    · change (if s.getReg .x14==W (cap (0:Fin 4)) then (0x2a70:Word) else 0x29f0)=(if n=cap (0:Fin 4) then 0x2a70 else 0x29f0)
      change (W n=W (cap (0:Fin 4)) ↔ n=cap (0:Fin 4)) at wiff
      rw [rr];simp only [beq_iff_eq,wiff]
    · intro r hr;cases r <;> first | rfl | exact one.symm | exact bits.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,block_steps check1 (codeAt_drop Images.signImage 0x29e8 1658 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) one) bits),?_,rr,rfl,?_,rfl⟩
    · change (if s.getReg .x14==W (cap (1:Fin 4)) then (0x2a70:Word) else 0x29f0)=(if n=cap (1:Fin 4) then 0x2a70 else 0x29f0)
      change (W n=W (cap (1:Fin 4)) ↔ n=cap (1:Fin 4)) at wiff
      rw [rr];simp only [beq_iff_eq,wiff]
    · intro r hr;cases r <;> first | rfl | exact one.symm | exact bits.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,block_steps check2 (codeAt_drop Images.signImage 0x29e8 1658 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) one) bits),?_,rr,rfl,?_,rfl⟩
    · change (if s.getReg .x14==W (cap (2:Fin 4)) then (0x2a70:Word) else 0x29f0)=(if n=cap (2:Fin 4) then 0x2a70 else 0x29f0)
      change (W n=W (cap (2:Fin 4)) ↔ n=cap (2:Fin 4)) at wiff
      rw [rr];simp only [beq_iff_eq,wiff]
    · intro r hr;cases r <;> first | rfl | exact one.symm | exact bits.symm | exact False.elim (absurd hr (by decide))
  · refine ⟨_,block_steps check3 (codeAt_drop Images.signImage 0x29e8 1658 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) one) bits),?_,rr,rfl,?_,rfl⟩
    · change (if s.getReg .x14==W (cap (3:Fin 4)) then (0x2a70:Word) else 0x29f0)=(if n=cap (3:Fin 4) then 0x2a70 else 0x29f0)
      change (W n=W (cap (3:Fin 4)) ↔ n=cap (3:Fin 4)) at wiff
      rw [rr];simp only [beq_iff_eq,wiff]
    · intro r hr;cases r <;> first | rfl | exact one.symm | exact bits.symm | exact False.elim (absurd hr (by decide))

shrincs_block failed := pathRun {} Images.signImage 0x2a78 3 0x2a70 SymState.init
theorem halt (s : MachineState) (pc:s.pc=0x2a70) :
    ∃ t,Steps Images.signImage s 2 2 t ∧ t.pc=0x2a78 ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 ∧
      t.getReg .x2=s.getReg .x2 ∧ SignWotsExit.Saved s t ∧ t.mem=s.mem := by
  refine ⟨_,path_steps failed (s:=s) trivial (init_entry s pc),rfl,rfl,rfl,rfl,?_,rfl⟩
  intro r hr;cases r <;> first | rfl | exact False.elim (absurd hr (by decide))
end ShrincsGolfCandidate.Sparse2928.SignWotsBranch
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsBranch.touched
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsBranch.check
