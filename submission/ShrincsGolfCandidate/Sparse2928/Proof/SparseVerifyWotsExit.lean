import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsMath
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWotsDigitStep
set_option maxRecDepth 14000
set_option maxHeartbeats 500000

def ready := pin (pin SymState.init .x1 0x219c) .x2 VerifyWotsBlocks.sp
shrincs_block reject := pathRun {} Images.verifyImage 0x219c 10 0x15ec ready
shrincs_block finish := pathRun {} Images.verifyImage 0x219c 10 0x1698 ready

/-- The callee-saved and global register set used by the compiled four-layer loop. -/
def Saved (s t : MachineState) : Prop :=
  ∀ r:Reg, r∈[Reg.x3,.x4,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] →
    t.getReg r=s.getReg r

theorem reject_run (s : MachineState) (pc:s.pc=0x15ec) (ra:s.getReg .x1=0x219c)
    (sp:s.getReg .x2=VerifyWotsBlocks.sp) :
    let t:=reject.res.toState s
    Steps Images.verifyImage s 7 7 t ∧ t.pc=0x219c ∧ t.getReg .x2=VerifyWotsBlocks.caller ∧
      t.getReg .x10=0 ∧ t.mem=s.mem ∧ Saved s t := by
  intro t
  refine ⟨path_steps reject trivial (pin_entry (pin_entry (init_entry s pc) ra) sp),rfl,rfl,?_,rfl,?_⟩
  · change (0#64 &&& _) = 0
    exact BitVec.zero_and
  · intro r h;cases r <;> first | rfl | contradiction

private theorem word_eq (a b : Nat) (ha:a<2^64) (hb:b<2^64) :
    W a = W b ↔ a=b := by
  constructor
  · intro h; have q:=congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using q
  · exact congrArg W

private theorem nonzero (a : Word) : a.ult 1 = decide (a=0) := by
  apply Bool.eq_iff_iff.mpr
  change decide (a.toNat < 1)=true ↔ decide (a=0)=true
  simp only [decide_eq_true_eq,Nat.lt_one_iff]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => h ▸ rfl⟩

theorem high_run (s : MachineState) (pc:s.pc=0x1698) (ra:s.getReg .x1=0x219c)
    (sp:s.getReg .x2=VerifyWotsBlocks.sp) (rem sum goal : Nat)
    (z:s.getReg .x17=W rem) (ss:s.getReg .x11=W sum) (g:s.getReg .x14=W goal)
    (hr:rem<2^64) (hs:sum<2^64) (hg:goal<2^64) :
    let t:=finish.res.toState s
    Steps Images.verifyImage s 7 7 t ∧ t.pc=0x219c ∧ t.getReg .x2=VerifyWotsBlocks.caller ∧
      t.getReg .x10=(if rem=0 ∧ sum=goal then 1 else 0) ∧ t.mem=s.mem ∧ Saved s t := by
  intro t
  refine ⟨path_steps finish trivial (pin_entry (pin_entry (init_entry s pc) ra) sp),rfl,rfl,?_,rfl,?_⟩
  · change (if (s.getReg .x17).ult 1 then 1#64 else 0) &&&
       (if (s.getReg .x11 ^^^ s.getReg .x14).ult 1 then 1 else 0) = _
    simp only [z,ss,g,nonzero,decide_eq_true_eq,BitVec.xor_eq_zero_iff]
    have hrem : W rem=0 ↔ rem=0 := word_eq rem 0 hr (by decide)
    simp only [hrem,word_eq sum goal hs hg]
    by_cases r:rem=0 <;> by_cases h:sum=goal <;> simp [r,h,word_eq sum goal hs hg]
  · intro r h;cases r <;> first | rfl | contradiction

end ShrincsGolfCandidate.Sparse2928.VerifyWotsExit
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsExit.high_run
