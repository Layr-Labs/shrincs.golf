import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireMemory
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireReturn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireRows
namespace ShrincsGolfCandidate.Sparse2928.SignWireStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireState
open SignWireBit (W origin)
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

def init := pin (pin SymState.init .x2 SignWireReturn.wrapperSP) .x8 80
shrincs_block push := pathRun {} Images.signImage 0x2f0c 32 0x2e84 init
def nonceInit := pin (pin (pin SymState.init .x1 0x2b44) .x8 (W origin)) .x9 (W input)
shrincs_block toNonce := pathRun {} Images.signImage 0x2ee4 20 0x2f1c nonceInit
shrincs_block toRows := pathRun {} Images.signImage 0x2be4 18 0x2efc (pin (pin (pin SymState.init .x1 0x2b58) .x8 (W origin)) .x9 (W input))

structure Saves (s : MachineState) : Prop where
  caller : s.getMem 0xffe158=0x2e9c
  out : s.getMem 0xffe150=80
  ret : s.getMem 0xfffde8=0x1014

theorem afterPush (s : MachineState) (pc:s.pc=0x2e84) (sp:s.getReg .x2=SignWireReturn.wrapperSP) (dst:s.getReg .x8=80) :
    Steps Images.signImage s push.res.steps push.res.cycles (push.res.toState s) := path_steps push trivial (pin_entry (pin_entry (init_entry s pc) sp) dst)

theorem saves_frame {s t : MachineState} (h:Saves s) (f:∀ a,outside a→t.getMem a=s.getMem a) : Saves t :=
  ⟨(f _ (by decide +kernel)).trans h.caller,(f _ (by decide +kernel)).trans h.out,(f _ (by decide +kernel)).trans h.ret⟩

def wordBound (a : Word) := a.toNat%8=0 ∧ input≤a.toNat ∧ a.toNat+8≤origin
instance (a : Word) : Decidable (wordBound a) := by unfold wordBound;infer_instance
theorem raw_bounded {s t : MachineState} {w : Wire.Signature} (raw:Raw s w)
    (f:∀ a,wordBound a→t.getMem a=s.getMem a) : Raw t w := by
  constructor
  · intro i;exact (f _ (by revert i;decide +kernel)).trans (raw.nonce _)
  · intro i;exact (f _ (by revert i;decide +kernel)).trans (raw.lows _)
  · intro i;exact (f _ (by revert i;decide +kernel)).trans (raw.highs _)
  · intro i;exact (congrArg (fun x : Word=>x.getLsbD 0) (f _ (by revert i;decide +kernel))).trans (raw.tops _)
  · intro i;exact (congrArg (fun x=>extractWord32 x (byteOffset (W (0xfff258+4*i.val))/4))
      (f _ (show wordBound (alignToDword (W (0xfff258+4*i.val))) by revert i;decide +kernel))).trans (raw.ctrs _)

def saved (a : Word) := a=0xffe150 ∨ a=0xffe158 ∨ a=0xfffde8
instance (a : Word) : Decidable (saved a) := by unfold saved;infer_instance
theorem start (s : MachineState) (w : Wire.Signature) (pc:s.pc=0x2e84) (sp:s.getReg .x2=SignWireReturn.wrapperSP)
    (dst:s.getReg .x8=80) (ret:s.getMem 0xfffde8=0x1014) (raw:Raw s w) :
    ∃ k c t, Steps Images.signImage s k c t ∧ k≤11900 ∧ c≤11900 ∧
      Loop t 0 ∧ Stream t w 2 23168 ∧ Raw t w ∧ Saves t := by
  let u:=push.res.toState s
  have step:=afterPush s pc sp dst
  have ufr (a : Word) (h:a.toNat<0xffe140 ∨ 0xffe160≤a.toNat) : u.getMem a=s.getMem a :=
    result_frame_outside_constants push.res s 0xffe140 0xffe160 a h (by decide +kernel)
  have ur:Raw u w:=raw_bounded raw (fun a ⟨_,h,_⟩=>ufr a (Or.inr (by unfold input at h;omega)))
  have saved0:Saves u:=⟨rfl,rfl,(ufr _ (Or.inr (by decide))).trans ret⟩
  obtain ⟨v,zero,ready,clean⟩:=SignWireZero.full u origin 2928 (by decide) ⟨rfl,rfl,rfl,rfl⟩
  let z:=toNonce.res.toState v
  have nstep:=path_steps toNonce (s:=v) trivial (pin_entry (pin_entry (pin_entry (init_entry v ready)
    (clean.regs .x1 (by decide))) (clean.regs .x8 (by decide))) (clean.regs .x9 (by decide)))
  obtain ⟨y,copy,back,copied⟩:=SignWireCopy.full z input origin 16 (by decide) (by decide) (Or.inl (by decide)) ⟨rfl,rfl,rfl,rfl⟩
  have x8:y.getReg .x8=W origin:=copied.regs _ (by decide)
  have x9:y.getReg .x9=W input:=copied.regs _ (by decide)
  have retY:y.getReg .x1=0x2b58:=copied.regs _ (by decide)
  let t:=toRows.res.toState y
  have nrd:=path_steps toRows (s:=y) trivial (pin_entry (pin_entry (pin_entry (init_entry y back) retY) x8) x9)
  have sy (r:Reg) (h: r∈[Reg.x2,.x18]) : t.getReg r=u.getReg r := by
    apply Eq.trans _ ((copied.regs r (by rcases List.mem_cons.mp h with rfl|h <;> simp_all [SignWireCopy.keep])).trans
      (Eq.trans _ (clean.regs r (by rcases List.mem_cons.mp h with rfl|h <;> simp_all [SignWireZero.held]))))
    all_goals rcases List.mem_cons.mp h with rfl|h <;> first | rfl | simp only [List.mem_singleton] at h;subst r;rfl
  have fr (a:Word) (ha:wordBound a ∨ saved a) : t.getMem a=u.getMem a := by
    have good:a.toNat%8=0 ∧ a.toNat+8≤2^64 ∧ (a.toNat+8≤origin ∨ origin+2928≤a.toNat) := by
      rcases ha with h|h
      · unfold wordBound at h;exact ⟨h.1,by unfold origin at *;omega,Or.inl h.2.2⟩
      · rcases h with rfl|rfl|rfl <;> decide
    have m:=copied.other_word a.toNat good.1 good.2.1 (by rcases good.2.2 with h|h;exact Or.inl h;exact Or.inr (by omega))
    have n:=SignWireMemory.other_word clean a.toNat good.1 good.2.1 good.2.2
    have eq:SignWireCopy.W a.toNat=a:=by simp [SignWireCopy.W]
    rw [eq] at m n
    exact m.trans n
  refine ⟨_,_,t,(((step.trans zero).trans nstep).trans copy).trans nrd,by decide +kernel,by decide +kernel,
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sy .x2 (by decide),sy .x18 (by decide)⟩,
    ⟨?_,?_⟩,raw_bounded ur (fun a h=>fr a (Or.inl h)),⟨(fr _ (by right;decide)).trans saved0.caller,
      (fr _ (by right;decide)).trans saved0.out,(fr _ (by right;decide)).trans saved0.ret⟩⟩
  · intro n hn
    have cp:=SignWireMemory.copied_word copied (8*n) (by omega) (by unfold input;omega) (by unfold origin;omega) (by decide) (by decide)
    have z0:=SignWireMemory.other_word clean (input+8*n) (by unfold input;omega) (by unfold input;omega)
      (Or.inl (by unfold input origin;omega))
    exact cp.trans (z0.trans (ur.nonce ⟨n,hn⟩))
  · intro q lo hi
    have savedW:=copied.other_word (origin+8*(q/64)) (by unfold origin;omega) (by unfold origin;omega) (Or.inr (by omega))
    have clearW:=SignWireMemory.zero_word clean (origin+8*(q/64)) (by unfold origin;omega) (by omega) (by omega) (by unfold origin;omega)
    change (y.getMem (SignWireCopy.W (origin+8*(q/64)))).getLsbD _=_
    rw [savedW]
    change (v.getMem (SignWireCopy.W (origin+8*(q/64)))).getLsbD _=_
    rw [clearW]
    simp [show ¬q<23168 by omega]
end ShrincsGolfCandidate.Sparse2928.SignWireStart
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireStart.start
