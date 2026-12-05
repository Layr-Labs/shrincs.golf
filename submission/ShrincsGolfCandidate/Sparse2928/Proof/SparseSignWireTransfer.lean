import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireCopy
namespace ShrincsGolfCandidate.Sparse2928.SignWireCopy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxRecDepth 12000
def written (a : Word) (start n : Nat) := start ≤ a.toNat ∧ a.toNat<start+n
instance (a : Word) (start n : Nat) : Decidable (written a start n) := by unfold written;infer_instance
structure Copied (s t : MachineState) (src dst n : Nat) : Prop where
  regs : ∀ r,keep r→t.getReg r=s.getReg r
  mem : ∀ a, t.getByte a = if written a dst n then get s (src+(a.toNat-dst)) else s.getByte a

theorem copies (s : MachineState) (src dst total : Nat) (srcLim : src+total≤2^24) (dstLim : dst+total≤2^24)
    (disjoint : src+total≤dst ∨ dst+total≤src) (cur : Cursor s src dst total 0) (n : Nat) (bound:n≤total) :
    ∃ t,Steps Images.signImage s (n*6) (n*6) t ∧ Cursor t src dst total n ∧ Copied s t src dst n := by
  induction n with
  | zero =>
    exact ⟨s,.refl s,cur,fun _ _ => rfl,fun a=>by simp [written]⟩
  | succ n ih =>
    obtain ⟨t,path,now,copied⟩:=ih (by omega)
    obtain ⟨u,extra,next,regs,bytes⟩:=one t src dst total n (by omega) srcLim dstLim now
    have srcW:(W (src+n)).toNat=src+n:=Nat.mod_eq_of_lt (by omega)
    have dstW:(W (dst+n)).toNat=dst+n:=Nat.mod_eq_of_lt (by omega)
    refine ⟨u,(path.trans extra).of_eq (Nat.succ_mul n 6).symm (Nat.succ_mul n 6).symm,next,
      fun r hr=>(regs r hr).trans (copied.regs r hr),?_⟩
    intro a
    rw [bytes]
    by_cases eq:a=W (dst+n)
    · subst a;rw [if_pos rfl,if_pos (show written _ dst (n+1) by unfold written;rw [dstW];omega),dstW,
        Nat.add_sub_cancel_left]
      unfold get
      rw [copied.mem,if_neg]
      intro inc;unfold written at inc;rw [srcW] at inc;omega
    · rw [if_neg eq,copied.mem]
      have neq:a.toNat≠dst+n := fun h=>eq (BitVec.eq_of_toNat_eq (h.trans dstW.symm))
      have same:written a dst n↔written a dst (n+1):=by unfold written;omega
      rw [if_congr same rfl rfl]

theorem full (s : MachineState) (src dst total : Nat) (srcLim : src+total≤2^24) (dstLim : dst+total≤2^24)
    (disjoint : src+total≤dst ∨ dst+total≤src) (cur : Cursor s src dst total 0) :
    ∃ t,Steps Images.signImage s (total*6) (total*6) t ∧ t.pc=0x2e64 ∧ Copied s t src dst total := by
  obtain ⟨t,path,done,copied⟩:=copies s src dst total srcLim dstLim disjoint cur total (by omega)
  exact ⟨t,path,done.pc.trans (if_pos rfl),copied⟩

theorem Copied.buffer {s t src dst total} (copied : Copied s t src dst total) (ok:dst+total≤2^24) :
    readBuffer t dst total = readBuffer s src total := by
  apply SignCommon.buffer_ext;intro i hi
  rw [SignCommon.readBuffer_byte _ _ _ _ hi,SignCommon.readBuffer_byte _ _ _ _ hi,copied.mem]
  have eq:(W (dst+i)).toNat=dst+i:=Nat.mod_eq_of_lt (by omega)
  rw [if_pos (show written _ dst total by unfold written;rw [eq];omega),eq,Nat.add_sub_cancel_left]
  rfl

theorem Copied.other_word {s t src dst total} (copied : Copied s t src dst total) (a : Nat) (align : a%8=0)
    (bound : a+8≤2^64) (outside : a+8≤dst ∨ dst+total≤a) : t.getMem (W a)=s.getMem (W a) := by
  rw [←SignCommon.readBuffer_word t a align bound,←SignCommon.readBuffer_word s a align bound]
  apply SignCommon.buffer_ext;intro j hj
  rw [SignCommon.readBuffer_byte _ _ _ _ hj,SignCommon.readBuffer_byte _ _ _ _ hj,copied.mem,if_neg]
  unfold written
  change ¬ (dst≤(W (a+j)).toNat ∧ (W (a+j)).toNat<dst+total)
  have eq:(W (a+j)).toNat=a+j:=Nat.mod_eq_of_lt (by omega)
  rw [eq];omega
end ShrincsGolfCandidate.Sparse2928.SignWireCopy
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireCopy.full
