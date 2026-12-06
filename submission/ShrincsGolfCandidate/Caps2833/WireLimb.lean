import ShrincsGolfCandidate.Caps2833.PacketArith
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body14
import ShrincsGolfCandidate.Caps2833.WirePackProof.Mul2
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WireHighDivide
import ShrincsGolfCandidate.Caps2833.Wire
import ShrincsGolfCandidate.Caps2833.Images

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireLimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketArith
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def limbCode : List (BitVec 32) := [0x00c70833#32, 0x00086883#32, 0x02059593#32, 0x0115e5b3#32, 0x02d5b8b3#32, 0x00f8d893#32, 0x01182023#32, 0x02f88833#32, 0xffc60613#32, 0x00b805b3#32]

private theorem alu (s : MachineState) (i : Instruction) (rd : Reg) (op : BinOp) (a b : Src) (u v z pc : Word)
    (hc : classify i = some (.alu rd op a b)) (ha : a.eval s = u) (hb : b.eval s = v)
    (hv : op.eval u v = z) (hp : s.pc + 4 = pc) :
    ordinaryStep s i = some ((s.setReg rd z).setPC pc) := by
  rw [classify_sound hc]; simp only [Micro.exec,ha,hb,hv,hp]

private theorem load (s : MachineState) (i : Instruction) (rd rs : Reg) (a v pc : Word)
    (hc : classify i = some (.load .wu rd rs 0)) (hr : s.getReg rs = a) (hv : accessValid a 4 = true)
    (hw : (s.getWord32 a).zeroExtend 64 = v) (hp : s.pc + 4 = pc) :
    ordinaryStep s i = some ((s.setReg rd v).setPC pc) := by
  rw [classify_sound hc]; simp only [Micro.exec,hr,LoadKind.width,LoadKind.read,hp]
  rw [show (a+(0:Word))=a by bv_omega,hv]
  change some ((s.setReg rd ((s.getWord32 a).zeroExtend 64)).setPC pc) = _
  rw [hw]

private theorem store (s : MachineState) (i : Instruction) (rs rt : Reg) (a v pc : Word)
    (hc : classify i = some (.store .w rs rt 0)) (hr : s.getReg rs = a) (ht : s.getReg rt = v)
    (hv : accessValid a 4 = true) (hp : s.pc + 4 = pc) :
    ordinaryStep s i = some ((s.setWord32 a (v.truncate 32)).setPC pc) := by
  rw [classify_sound hc]; simp only [Micro.exec,hr,ht,StoreKind.width,StoreKind.write,hp]
  rw [show (a+(0:Word))=a by bv_omega,hv]
  rfl

theorem run {image : Image} {B : Word} (hc : CodeAt image B limbCode) (s : MachineState) (hp : s.pc = B)
    (hcarr : (s.getReg .x11).toNat < radix) (hmag : s.getReg .x13 = BitVec.ofNat 64 magic)
    (hneg : s.getReg .x15 = BitVec.ofInt 64 (-36079))
    (hvalid : accessValid (s.getReg .x14+s.getReg .x12) 4 = true) :
    let addr := s.getReg .x14+s.getReg .x12
    let digit := (s.getWord32 addr).toNat
    let dividend := (s.getReg .x11).toNat*limbBase+digit
    ∃ t, Steps image s 10 16 t ∧ t.pc = B+40#64 ∧
      (t.getReg .x11).toNat = dividend%radix ∧ (t.getReg .x17).toNat = dividend/radix ∧
      t.getReg .x12 = s.getReg .x12 - 4 ∧
      (∀ a, t.getMem a = (s.setWord32 addr (BitVec.ofNat 32 (dividend/radix))).getMem a) ∧
      RegsPreserved [.x11,.x12,.x16,.x17] s t := by
  dsimp only
  let addr := s.getReg .x14 + s.getReg .x12
  let w : Word := (s.getWord32 addr).zeroExtend 64
  let v : Word := (s.getReg .x11 <<< 32) ||| w
  let quotient : Word := rv64_mulhu v (BitVec.ofNat 64 magic) >>> 15
  have hw : w.toNat = (s.getWord32 addr).toNat := by
    have h := (s.getWord32 addr).isLt
    simp [w,BitVec.toNat_setWidth] <;> omega
  have div := physical_div (s.getReg .x11) w hcarr (by rw [hw]; exact (s.getWord32 addr).isLt)
  change quotient.toNat = _ ∧ (quotient * BitVec.ofInt 64 (-36079)+v).toNat = _ ∧ _ at div
  rw [hw] at div

  let s1 := (s.setReg .x16 (addr)).setPC (B+4#64)
  have h0 : Steps image s 1 1 s1 := by
    have hf : fetch image s = some (.base (.ADD .x16 .x14 .x12)) :=
      (CodeAt.fetch_at hc 0 0x00c70833#32 rfl s (by simpa using hp)).trans rfl
    have he : ordinaryStep s (.base (.ADD .x16 .x14 .x12)) = some s1 := by
      exact alu s _ .x16 .add (.reg .x14) (.reg .x12) (s.getReg .x14) (s.getReg .x12) addr (B+4#64) rfl rfl rfl rfl (by rw [hp];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s2 := (s1.setReg .x17 (w)).setPC (B+8#64)
  have h1 : Steps image s1 1 1 s2 := by
    have hf : fetch image s1 = some (.base (.LWU .x17 .x16 0)) :=
      (CodeAt.fetch_at hc 1 0x00086883#32 rfl s1 (by rfl)).trans rfl
    have he : ordinaryStep s1 (.base (.LWU .x17 .x16 0)) = some s2 := by
      exact load s1 _ .x17 .x16 addr w (B+8#64) rfl rfl hvalid rfl (show (s1.pc+4) = (B+8#64) by change (B+4#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s3 := (s2.setReg .x11 (s.getReg .x11 <<< 32)).setPC (B+12#64)
  have h2 : Steps image s2 1 1 s3 := by
    have hf : fetch image s2 = some (.base (.SLLI .x11 .x11 32)) :=
      (CodeAt.fetch_at hc 2 0x02059593#32 rfl s2 (by rfl)).trans rfl
    have he : ordinaryStep s2 (.base (.SLLI .x11 .x11 32)) = some s3 := by
      exact alu s2 _ .x11 .sll (.reg .x11) (.imm 32) (s.getReg .x11) 32 (s.getReg .x11 <<< 32) (B+12#64) rfl rfl rfl rfl (show (s2.pc+4) = (B+12#64) by change (B+8#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s4 := (s3.setReg .x11 (v)).setPC (B+16#64)
  have h3 : Steps image s3 1 1 s4 := by
    have hf : fetch image s3 = some (.base (.OR .x11 .x11 .x17)) :=
      (CodeAt.fetch_at hc 3 0x0115e5b3#32 rfl s3 (by rfl)).trans rfl
    have he : ordinaryStep s3 (.base (.OR .x11 .x11 .x17)) = some s4 := by
      exact alu s3 _ .x11 .or (.reg .x11) (.reg .x17) (s.getReg .x11 <<< 32) w v (B+16#64) rfl rfl rfl rfl (show (s3.pc+4) = (B+16#64) by change (B+12#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s5 := (s4.setReg .x17 (rv64_mulhu v (BitVec.ofNat 64 magic))).setPC (B+20#64)
  have h4 : Steps image s4 1 4 s5 := by
    have hf : fetch image s4 = some (.base (.MULHU .x17 .x11 .x13)) :=
      (CodeAt.fetch_at hc 4 0x02d5b8b3#32 rfl s4 (by rfl)).trans rfl
    have he : ordinaryStep s4 (.base (.MULHU .x17 .x11 .x13)) = some s5 := by
      exact alu s4 _ .x17 .mulhu (.reg .x11) (.reg .x13) v (BitVec.ofNat 64 magic) (rv64_mulhu v (BitVec.ofNat 64 magic)) (B+20#64) rfl rfl hmag rfl (show (s4.pc+4) = (B+20#64) by change (B+16#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s6 := (s5.setReg .x17 (quotient)).setPC (B+24#64)
  have h5 : Steps image s5 1 1 s6 := by
    have hf : fetch image s5 = some (.base (.SRLI .x17 .x17 15)) :=
      (CodeAt.fetch_at hc 5 0x00f8d893#32 rfl s5 (by rfl)).trans rfl
    have he : ordinaryStep s5 (.base (.SRLI .x17 .x17 15)) = some s6 := by
      exact alu s5 _ .x17 .srl (.reg .x17) (.imm 15) (rv64_mulhu v (BitVec.ofNat 64 magic)) 15 quotient (B+24#64) rfl rfl rfl rfl (show (s5.pc+4) = (B+24#64) by change (B+20#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s7 := (s6.setWord32 addr (quotient.truncate 32)).setPC (B+28#64)
  have h6 : Steps image s6 1 1 s7 := by
    have hf : fetch image s6 = some (.base (.SW .x16 .x17 0)) :=
      (CodeAt.fetch_at hc 6 0x01182023#32 rfl s6 (by rfl)).trans rfl
    have he : ordinaryStep s6 (.base (.SW .x16 .x17 0)) = some s7 := by
      exact store s6 _ .x16 .x17 addr quotient (B+28#64) rfl rfl rfl hvalid (show (s6.pc+4) = (B+28#64) by change (B+24#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s8 := (s7.setReg .x16 (quotient * BitVec.ofInt 64 (-36079))).setPC (B+32#64)
  have h7 : Steps image s7 1 4 s8 := by
    have hf : fetch image s7 = some (.base (.MUL .x16 .x17 .x15)) :=
      (CodeAt.fetch_at hc 7 0x02f88833#32 rfl s7 (by rfl)).trans rfl
    have he : ordinaryStep s7 (.base (.MUL .x16 .x17 .x15)) = some s8 := by
      exact alu s7 _ .x16 .mul (.reg .x17) (.reg .x15) quotient (BitVec.ofInt 64 (-36079)) (quotient * BitVec.ofInt 64 (-36079)) (B+32#64) rfl rfl hneg rfl (show (s7.pc+4) = (B+32#64) by change (B+28#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s9 := (s8.setReg .x12 (s.getReg .x12 + 0xfffffffffffffffc#64)).setPC (B+36#64)
  have h8 : Steps image s8 1 1 s9 := by
    have hf : fetch image s8 = some (.base (.ADDI .x12 .x12 4092)) :=
      (CodeAt.fetch_at hc 8 0xffc60613#32 rfl s8 (by rfl)).trans rfl
    have he : ordinaryStep s8 (.base (.ADDI .x12 .x12 4092)) = some s9 := by
      exact alu s8 _ .x12 .add (.reg .x12) (.imm 0xfffffffffffffffc#64) (s.getReg .x12) 0xfffffffffffffffc#64 (s.getReg .x12 + 0xfffffffffffffffc#64) (B+36#64) rfl rfl rfl rfl (show (s8.pc+4) = (B+36#64) by change (B+32#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  let s10 := (s9.setReg .x11 (quotient * BitVec.ofInt 64 (-36079) + v)).setPC (B+40#64)
  have h9 : Steps image s9 1 1 s10 := by
    have hf : fetch image s9 = some (.base (.ADD .x11 .x16 .x11)) :=
      (CodeAt.fetch_at hc 9 0x00b805b3#32 rfl s9 (by rfl)).trans rfl
    have he : ordinaryStep s9 (.base (.ADD .x11 .x16 .x11)) = some s10 := by
      exact alu s9 _ .x11 .add (.reg .x16) (.reg .x11) (quotient * BitVec.ofInt 64 (-36079)) v (quotient * BitVec.ofInt 64 (-36079)+v) (B+40#64) rfl rfl rfl rfl (show (s9.pc+4) = (B+40#64) by change (B+36#64)+4 = _; rw [BitVec.add_assoc];rfl)
    exact (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨s10,(((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9),rfl,?_,?_,?_,?_,?_⟩
  · exact div.2.1
  · exact div.1
  · change s.getReg .x12 + 0xfffffffffffffffc#64 = _; bv_omega
  · intro a
    have heq : quotient.truncate 32 = BitVec.ofNat 32 (((s.getReg .x11).toNat*limbBase+(s.getWord32 addr).toNat)/radix) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, div.1]
    change (s.setWord32 addr (quotient.truncate 32)).getMem a = _
    rw [heq]
  · intro r hr; cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem actual : CodeAt verifyImage 0x1e68#64 limbCode :=
  Verify.Code.codeAt 922 limbCode (by decide) (by decide +kernel)

#print axioms actual
#print axioms run
end ShrincsGolfCandidate.Caps2833.WireLimb
end

section
namespace ShrincsGolfCandidate.Caps2833.WireMemset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

def words : List (BitVec 32) := [0x60c63,0xc50633,0x50693,0xb68023,0x168693,0xfec69ce3,0x8067]
abbrev base : Word := 0x1020

theorem physical : CodeAt signImage base words := Signer.Code.codeAt 8 words (by decide) (by decide +kernel)

theorem at0 (s : MachineState) (pc : s.pc = base) :
    fetch signImage s=some (.base (.BEQ .x12 .x0 24)) := CodeAt.fetch_at physical 0 0x60c63 (by rfl) s pc
theorem at1 (s : MachineState) (pc : s.pc = base+4) :
    fetch signImage s=some (.base (.ADD .x12 .x10 .x12)) := CodeAt.fetch_at physical 1 0xc50633 (by rfl) s pc
theorem at2 (s : MachineState) (pc : s.pc = base+8) :
    fetch signImage s=some (.base (.ADDI .x13 .x10 0)) := CodeAt.fetch_at physical 2 0x50693 (by rfl) s pc
theorem at3 (s : MachineState) (pc : s.pc = base+12) :
    fetch signImage s=some (.base (.SB .x13 .x11 0)) := CodeAt.fetch_at physical 3 0xb68023 (by rfl) s pc
theorem at4 (s : MachineState) (pc : s.pc = base+16) :
    fetch signImage s=some (.base (.ADDI .x13 .x13 1)) := CodeAt.fetch_at physical 4 0x168693 (by rfl) s pc
theorem at5 (s : MachineState) (pc : s.pc = base+20) :
    fetch signImage s=some (.base (.BNE .x13 .x12 8184)) := CodeAt.fetch_at physical 5 0xfec69ce3 (by rfl) s pc

end ShrincsGolfCandidate.Caps2833.WireMemset
end

section
namespace ShrincsGolfCandidate.Caps2833.WireMemset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

theorem enter (s : MachineState) (pc : s.pc=base) :
    Steps signImage s 1 1 (s.setPC (if s.getReg .x12=0 then base+24 else base+4)) := by
  apply Steps.step (at0 s pc) _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,MachineState.getReg,signExtend13,base]
  split <;> simp_all

theorem endpoint (s : MachineState) (pc : s.pc=base+4) :
    Steps signImage s 1 1 ((s.setReg .x12 (s.getReg .x10 + s.getReg .x12)).setPC (base+8)) := by
  apply Steps.step (at1 s pc) _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,base]

theorem pointer (s : MachineState) (pc : s.pc=base+8) :
    Steps signImage s 1 1 ((s.setReg .x13 (s.getReg .x10)).setPC (base+12)) := by
  apply Steps.step (at2 s pc) _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,base,signExtend12]

theorem store (s : MachineState) (pc : s.pc=base+12)
    (ok : accessValid (s.getReg .x13) 1=true) :
    Steps signImage s 1 1 ((s.setByte (s.getReg .x13) ((s.getReg .x11).truncate 8)).setPC (base+16)) := by
  have st := Steps.of_sb (at3 s pc) (by simpa [signExtend12] using ok)
  simpa [pc,base,signExtend12] using st

theorem advance (s : MachineState) (pc : s.pc=base+16) :
    Steps signImage s 1 1 ((s.setReg .x13 (s.getReg .x13+1)).setPC (base+20)) := by
  apply Steps.step (at4 s pc) _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,base,signExtend12]

theorem next (s : MachineState) (pc : s.pc=base+20) :
    Steps signImage s 1 1 (s.setPC (if s.getReg .x13=s.getReg .x12 then base+24 else base+12)) := by
  apply Steps.step (at5 s pc) _ (Steps.refl _)
  by_cases eq : s.getReg .x13=s.getReg .x12 <;>
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,base,signExtend13,eq]

theorem ret (s : MachineState) (pc : s.pc=base+24) :
    Steps signImage s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := Steps.of_ret physical 6 rfl s pc

end ShrincsGolfCandidate.Caps2833.WireMemset
end

section
namespace ShrincsGolfCandidate.Caps2833.WireMemset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def update (s : MachineState) (last : Bool) : MachineState :=
  ((s.setByte (s.getReg .x13) ((s.getReg .x11).truncate 8)).setReg .x13 (s.getReg .x13+1)).setPC
    (if last then base+24 else base+12)

theorem update_reg (s : MachineState) (last : Bool) (r : Reg) (other : r ≠ .x13) :
    (update s last).getReg r = s.getReg r := by
  unfold update
  rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ other.symm]
  rfl

theorem update_ptr (s : MachineState) (last : Bool) :
    (update s last).getReg .x13 = s.getReg .x13+1 := by
  unfold update
  rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]

theorem update_byte (s : MachineState) (last : Bool) (addr : Word) :
    (update s last).getByte addr = if addr=s.getReg .x13 then (s.getReg .x11).truncate 8 else s.getByte addr := by
  change (s.setByte _ _).getByte addr = _
  split
  · rename_i e; rw [e,getByte_setByte_eq]
  · rename_i e; exact getByte_setByte_ne _ _ _ _ e

theorem iteration (s : MachineState) (pc : s.pc=base+12) (ok : accessValid (s.getReg .x13) 1=true) :
    Steps signImage s 3 3 (update s (decide (s.getReg .x13+1=s.getReg .x12))) := by
  let w := (s.setByte (s.getReg .x13) ((s.getReg .x11).truncate 8)).setPC (base+16)
  let t := (w.setReg .x13 (w.getReg .x13+1)).setPC (base+20)
  have hs : Steps signImage s 1 1 w := store s pc ok
  have ha : Steps signImage w 1 1 t := advance w rfl
  have hn := next t (by rfl)
  have e1 : t.getReg .x13=s.getReg .x13+1 := by rw [show t=(w.setReg .x13 (w.getReg .x13+1)).setPC (base+20) from rfl,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)];rfl
  have e2 : t.getReg .x12=s.getReg .x12 := by rw [show t=(w.setReg .x13 (w.getReg .x13+1)).setPC (base+20) from rfl,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by decide)];rfl
  rw [e1,e2] at hn
  have steps := (hs.trans ha).trans hn
  have state (p : Word) : t.setPC p =
      ((s.setByte (s.getReg .x13) ((s.getReg .x11).truncate 8)).setReg .x13 (s.getReg .x13+1)).setPC p := by rfl
  rw [state] at steps
  simpa only [update,decide_eq_true_eq] using steps

/-- The state after exactly n successive byte stores, retaining the final return-site PC. -/
def fill : Nat → MachineState → MachineState
  | 0,s => s
  | n+1,s => fill n (update s (decide (n=0)))

theorem fill_reg (n : Nat) (s : MachineState) (r : Reg) (other : r ≠ .x13) :
    (fill n s).getReg r=s.getReg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans (update_reg _ _ _ other)

def address (a : Nat) := BitVec.ofNat 64 a

theorem fill_steps (n a : Nat) (s : MachineState) (positive : 0<n) (endOk : a+n≤MEMORY_BYTES)
    (pc : s.pc=base+12) (ptr : s.getReg .x13=address a) (limit : s.getReg .x12=address (a+n)) :
    Steps signImage s (3*n) (3*n) (fill n s) ∧ (fill n s).pc=base+24 := by
  induction n generalizing a s with
  | zero => omega
  | succ n ih =>
    have small : a+n+1<2^64 := by unfold MEMORY_BYTES at endOk;omega
    have ok : accessValid (s.getReg .x13) 1=true := by
      rw [ptr];apply accessValid_of_nat
      · simp only [address,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a<2^64)];omega
      · exact Nat.mod_one _
    have inc : s.getReg .x13+1=address (a+1) := by rw [ptr]; simp [address,BitVec.ofNat_add]
    have equal : (s.getReg .x13+1=s.getReg .x12) ↔ n=0 := by
      rw [inc,limit];constructor
      · intro e
        have e' := congrArg BitVec.toNat e
        simp only [address,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a+1<2^64),
          Nat.mod_eq_of_lt (by omega : a+(n+1)<2^64)] at e';omega
      · rintro rfl;rfl
    have st := iteration s pc ok
    simp only [equal] at st
    cases n with
    | zero => exact ⟨st,rfl⟩
    | succ k =>
      let u := update s false
      change Steps signImage s 3 3 u at st
      have up : u.getReg .x13=address (a+1) := (update_ptr _ _).trans inc
      have ulim : u.getReg .x12=address ((a+1)+(k+1)) :=
        (update_reg _ _ _ (by decide)).trans (limit.trans (congrArg address (by omega)))
      obtain ⟨tail,done⟩ := ih (a+1) u (by omega) (by omega) rfl up ulim
      exact ⟨(st.trans tail).of_eq (by omega) (by omega),done⟩

end ShrincsGolfCandidate.Caps2833.WireMemset
end

section

namespace ShrincsGolfCandidate.Caps2833.WireMemset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false

private theorem successor_ptr (s : MachineState) (last : Bool) (a : Nat)
    (ptr : s.getReg .x13 = address a) :
    (update s last).getReg .x13 = address (a+1) := by
  calc
    _ = s.getReg .x13 + 1 := update_ptr s last
    _ = address a + 1 := congrArg (fun x : Word => x + 1) ptr
    _ = address (a+1) := by simp [address, BitVec.ofNat_add]

/-- The final write cursor, including the zero-length case. -/
theorem fill_ptr (n a : Nat) (s : MachineState) (ptr : s.getReg .x13 = address a) :
    (fill n s).getReg .x13 = address (a+n) := by
  induction n generalizing a s with
  | zero => simpa only [fill, Nat.add_zero] using ptr
  | succ n ih =>
    change (fill n (update s (decide (n=0)))).getReg .x13 = _
    have h := ih (a+1) (update s (decide (n=0))) (successor_ptr s (decide (n=0)) a ptr)
    exact h.trans (congrArg address (by omega))

/-- Each address in the destination interval contains the low byte of a1. Every
    other address retains its original byte, even in a partially written word. -/
theorem fill_byte (n a : Nat) (s : MachineState) (endOk : a+n ≤ MEMORY_BYTES)
    (ptr : s.getReg .x13 = address a) (q : Word) :
    (fill n s).getByte q =
      if a ≤ q.toNat ∧ q.toNat < a+n then (s.getReg .x11).truncate 8 else s.getByte q := by
  induction n generalizing a s with
  | zero =>
    have empty : ¬ (a ≤ q.toNat ∧ q.toNat < a+0) := by omega
    rw [fill, if_neg empty]
  | succ n ih =>
    have bound : a < 2^64 := by unfold MEMORY_BYTES at endOk; omega
    have natAddr : (address a).toNat = a := by
      simp only [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have isHead : q = address a ↔ q.toNat = a :=
      ⟨fun h => (congrArg BitVec.toNat h).trans natAddr,
       fun h => BitVec.eq_of_toNat_eq (h.trans natAddr.symm)⟩
    change (fill n (update s (decide (n=0)))).getByte q = _
    rw [ih (a+1) _ (by omega) (successor_ptr s _ a ptr)]
    rw [update_reg s _ .x11 (by decide), update_byte, ptr]
    simp only [isHead]
    split_ifs <;> first | rfl | omega

/-- The word-valued memory map can also be inspected at arbitrary keys. Only keys aligned
    to a byte actually written by the loop can change. -/
theorem fill_word (n a : Nat) (s : MachineState) (ptr : s.getReg .x13=address a)
    (q : Word) (outside : ∀j<n, q ≠ alignToDword (address (a+j))) :
    (fill n s).getMem q=s.getMem q := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    let t := update s (decide (n=0))
    have skip : ∀ j<n,q ≠ alignToDword (address ((a+1)+j)) := by
      intro j hj
      rw [show (a+1)+j=a+(j+1) by omega]
      exact outside (j+1) (by omega)
    have rest := ih (a+1) t (successor_ptr s _ a ptr) skip
    have first : q ≠ alignToDword (s.getReg .x13) := by
      rw [ptr]; simpa using outside 0 (by omega)
    exact rest.trans (getMem_setByte_ne s _ _ q first)

end ShrincsGolfCandidate.Caps2833.WireMemset
end

section

namespace ShrincsGolfCandidate.Caps2833.WireMemset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000

private def setup (s : MachineState) : MachineState :=
  let b := s.setPC (base+4)
  let e := (b.setReg .x12 (b.getReg .x10 + b.getReg .x12)).setPC (base+8)
  (e.setReg .x13 (e.getReg .x10)).setPC (base+12)

private theorem setup_steps (s : MachineState) (pc : s.pc = base) (nz : s.getReg .x12 ≠ 0) :
    Steps signImage s 3 3 (setup s) := by
  let b := s.setPC (base+4)
  let e := (b.setReg .x12 (b.getReg .x10 + b.getReg .x12)).setPC (base+8)
  have h := enter s pc
  rw [if_neg nz] at h
  exact (h.trans (endpoint b rfl)).trans (pointer e rfl)

private theorem setup_reg (s : MachineState) (r : Reg) (h12 : r ≠ .x12) (h13 : r ≠ .x13) :
    (setup s).getReg r = s.getReg r := by
  simp only [setup,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ h13.symm,
    MachineState.getReg_setReg_ne _ _ _ _ h12.symm]

/-- The empty call executes the entry branch and return. A nonempty call executes
    the two pointer initializers and three instructions per byte in addition. -/
def callCost (n : Nat) := if n = 0 then 2 else 4+3*n

/-- Exact ordinary execution through the actual indirect return, with the full
    byte-level memory frame and the postconditions for both scratch registers. -/
theorem memset_with_word_frame (a n : Nat) (s : MachineState) (pc : s.pc = base)
    (dst : s.getReg .x10 = address a) (len : s.getReg .x12 = address n)
    (valid : a+n ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s (callCost n) (callCost n) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      (∀ r : Reg, r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) ∧
      t.getReg .x12 = (if n = 0 then s.getReg .x12 else address (a+n)) ∧
      t.getReg .x13 = (if n = 0 then s.getReg .x13 else address (a+n)) ∧
      (∀ q : Word, t.getByte q = if a ≤ q.toNat ∧ q.toNat < a+n
        then (s.getReg .x11).truncate 8 else s.getByte q) ∧
      ∀ q : Word, (∀j<n, q ≠ alignToDword (address (a+j))) → t.getMem q=s.getMem q := by
  cases n with
  | zero =>
    have hz : s.getReg .x12 = 0 := len
    have h := enter s pc
    rw [if_pos hz] at h
    have done := h.trans (ret (s.setPC (base+24)) rfl)
    refine ⟨_,done,rfl,fun _ _ _ => rfl,rfl,rfl,?_,fun _ _ => rfl⟩
    intro q
    have empty : ¬ (a ≤ q.toNat ∧ q.toNat < a+0) := by omega
    rw [if_neg empty]; rfl
  | succ k =>
    have small : k+1 < 2^64 := by unfold MEMORY_BYTES at valid; omega
    have nz : s.getReg .x12 ≠ 0 := by
      intro h
      have e := congrArg BitVec.toNat (len.symm.trans h)
      simp only [address,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at e
      change k+1=0 at e
      omega
    let b := setup s
    let w := fill (k+1) b
    have ptr : b.getReg .x13 = address a := dst
    have lim : b.getReg .x12 = address (a+(k+1)) := by
      change s.getReg .x10 + s.getReg .x12 = _
      rw [dst,len]; simp [address,BitVec.ofNat_add]
    have st := setup_steps s pc nz
    obtain ⟨fs,fp⟩ := fill_steps (k+1) a b (by omega) valid rfl ptr lim
    have done := (st.trans fs).trans (ret w fp)
    have reg (r : Reg) (h12 : r ≠ .x12) (h13 : r ≠ .x13) : w.getReg r = s.getReg r :=
      (fill_reg (k+1) b r h13).trans (setup_reg s r h12 h13)
    refine ⟨_,done.of_eq (by simp [callCost]; omega) (by simp [callCost]; omega),?_,?_,?_,?_,?_,?_⟩
    · exact congrArg (fun v : Word => v &&& ~~~1#64) (reg .x1 (by decide) (by decide))
    · exact reg
    · exact (fill_reg (k+1) b .x12 (by decide)).trans lim
    · exact fill_ptr (k+1) a b ptr
    · intro q
      exact fill_byte (k+1) a b valid ptr q

    · intro q outside
      exact fill_word (k+1) a b ptr q outside

theorem memset_spec (a n : Nat) (s : MachineState) (pc : s.pc = base)
    (dst : s.getReg .x10 = address a) (len : s.getReg .x12 = address n)
    (valid : a+n ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s (callCost n) (callCost n) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      (∀ r : Reg, r ≠ .x12 → r ≠ .x13 → t.getReg r = s.getReg r) ∧
      t.getReg .x12 = (if n = 0 then s.getReg .x12 else address (a+n)) ∧
      t.getReg .x13 = (if n = 0 then s.getReg .x13 else address (a+n)) ∧
      ∀ q : Word, t.getByte q = if a ≤ q.toNat ∧ q.toNat < a+n
        then (s.getReg .x11).truncate 8 else s.getByte q := by
  obtain ⟨t,run,retPC,regs,r12,r13,bytes,_⟩:=memset_with_word_frame a n s pc dst len valid
  exact ⟨t,run,retPC,regs,r12,r13,bytes⟩

#print axioms memset_with_word_frame
/-- The conservative per-call charge used for a 384-byte WOTS endpoint buffer. -/
theorem endpoint_buffer_cost : callCost 384 = 1156 := by decide

#print axioms memset_spec

end ShrincsGolfCandidate.Caps2833.WireMemset
end

section
namespace ShrincsGolfCandidate.Caps2833.WireOps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 85000

theorem lw (s : MachineState) (i : Instruction) (rd rs : Reg) (off pc : Word)
    (hc : classify i=some (.load .w rd rs off)) (hp : s.pc+4=pc)
    (hv : accessValid (s.getReg rs+off) 4=true) : ordinaryStep s i=
    some ((s.setReg rd ((s.getWord32 (s.getReg rs+off)).signExtend 64)).setPC pc) := by
  rw [classify_sound hc];simp only [Micro.exec,hp,LoadKind.read,LoadKind.width,hv] <;> rfl

theorem sw (s : MachineState) (i : Instruction) (rs rt : Reg) (off pc : Word)
    (hc : classify i=some (.store .w rs rt off)) (hp : s.pc+4=pc)
    (hv : accessValid (s.getReg rs+off) 4=true) : ordinaryStep s i=
    some ((s.setWord32 (s.getReg rs+off) ((s.getReg rt).truncate 32)).setPC pc) := by
  rw [classify_sound hc];simp only [Micro.exec,hp,StoreKind.write,StoreKind.width,hv] <;> rfl

theorem lw0 (s : MachineState) (i : Instruction) (rd rs : Reg) (pc : Word)
    (hc : classify i=some (.load .w rd rs 0)) (hp : s.pc+4=pc)
    (hv : accessValid (s.getReg rs) 4=true) : ordinaryStep s i=
    some ((s.setReg rd ((s.getWord32 (s.getReg rs)).signExtend 64)).setPC pc) := by
  have z : s.getReg rs+0=s.getReg rs := by simp
  have inside := (congrArg (fun a : Word=>accessValid a 4) z).trans hv
  have H := lw s i rd rs 0 pc hc hp inside
  exact H.trans (congrArg (fun a : Word=>some ((s.setReg rd ((s.getWord32 a).signExtend 64)).setPC pc)) z)
end ShrincsGolfCandidate.Caps2833.WireOps
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
structure Lane where
  pc : Word
  pointer : Reg
  carryReg : Reg
  radixReg : Reg
  counter : Reg
  sizeReg : Reg
  temp : Reg
  step : MachineState → MachineState
def signature : Fin 9 → Lane
  | 0 => ⟨0x2b9c#64,.x25,.x21,.x24,.x23,.x22,.x29,Mul0.state⟩
  | 1 => ⟨0x2bf4#64,.x25,.x23,.x21,.x24,.x22,.x29,Mul1.state⟩
  | 2 => ⟨0x2c4c#64,.x25,.x23,.x21,.x24,.x22,.x29,Mul2.state⟩
  | 3 => ⟨0x2ca4#64,.x25,.x23,.x21,.x24,.x22,.x29,Mul3.state⟩
  | 4 => ⟨0x2cfc#64,.x25,.x21,.x22,.x24,.x23,.x29,Mul4.state⟩
  | 5 => ⟨0x2d54#64,.x25,.x21,.x22,.x24,.x23,.x29,Mul5.state⟩
  | 6 => ⟨0x2dac#64,.x25,.x21,.x22,.x24,.x23,.x29,Mul6.state⟩
  | 7 => ⟨0x2e04#64,.x24,.x22,.x21,.x23,.x25,.x29,Mul7.state⟩
  | _ => ⟨0x2e88#64,.x26,.x24,.x20,.x25,.x27,.x29,Mul8.state⟩

def Lane.changes (v : Lane) := [v.pointer,v.carryReg,v.counter,v.sizeReg,v.temp]
def Lane.value (v : Lane) (s : MachineState) : Word :=
  (s.getWord32 (s.getReg v.pointer)).zeroExtend 64 * s.getReg v.radixReg + s.getReg v.carryReg
def Lane.written (v : Lane) (s : MachineState) :=
  s.setWord32 (s.getReg v.pointer) ((v.value s).truncate 32)
def Lane.top (v : Lane) (s : MachineState) : Word :=
  ((v.written s).getWord32 (s.getReg .x2+112)).zeroExtend 64

theorem legal_regs (id : Fin 9) : .x2 ∉ (signature id).changes ∧ (signature id).radixReg ∉ (signature id).changes := by
  fin_cases id <;> decide

theorem lane_run (id : Fin 9) (s : MachineState) (p : s.pc = (signature id).pc)
    (pa : accessValid (s.getReg (signature id).pointer) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 ((signature id).step s) := by
  fin_cases id
  · exact Mul0.run s p pa sp
  · exact Mul1.run s p pa sp
  · exact Mul2.run s p pa sp
  · exact Mul3.run s p pa sp
  · exact Mul4.run s p pa sp
  · exact Mul5.run s p pa sp
  · exact Mul6.run s p pa sp
  · exact Mul7.run s p pa sp
  · exact Mul8.run s p pa sp

theorem lane_effect (id : Fin 9) (s : MachineState) :
    let v:=signature id
    let t:=v.step s
    t.getReg v.carryReg=v.value s >>> 32 ∧ t.getReg v.pointer=s.getReg v.pointer+4 ∧
    t.getReg v.counter=s.getReg v.counter+1 ∧ t.getReg v.sizeReg=v.top s ∧
    (∀q,t.getMem q=(v.written s).getMem q) ∧
    t.pc=(if (s.getReg v.counter+1).ult (v.top s) then v.pc else v.pc+36) := by
  fin_cases id
  · exact Mul0.effect s
  · exact Mul1.effect s
  · exact Mul2.effect s
  · exact Mul3.effect s
  · exact Mul4.effect s
  · exact Mul5.effect s
  · exact Mul6.effect s
  · exact Mul7.effect s
  · exact Mul8.effect s

theorem lane_regs (id : Fin 9) (s : MachineState) : RegsPreserved (signature id).changes s ((signature id).step s) := by
  intro r h
  fin_cases id <;> cases r <;> first | rfl | exact False.elim (h (by decide))
#print axioms lane_run
#print axioms lane_effect
#print axioms lane_regs
end ShrincsGolfCandidate.Caps2833.WirePackProof
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
private def words : List (BitVec 32) := [0x020e1513#32, 0x03f53533#32, 0x02d55513#32, 0x028504b3#32, 0x409e0e3b#32]
private theorem actual : CodeAt verifyImage 0x2198#64 words := Verify.Code.codeAt 1126 words (by decide) (by decide +kernel)
shrincs_block block := symRun {} words 0x2198 5
abbrev out (s : MachineState) := block.res.toState s

private theorem extend (p : BitVec 32) (h : p.toNat < 2^31) : (p.signExtend 64).toNat=p.toNat := by
  have sign : p.msb=false := by
    rw [BitVec.msb_eq_decide]
    simp;exact h
  rw [BitVec.signExtend_eq_setWidth_of_msb_false sign,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega : p.toNat<2^64)]

theorem separate (s : MachineState) (p : s.pc=0x2198#64) (bound : (s.getReg .x28).toNat<36079*36079)
    (magic : s.getReg .x31=0x3a206d3700000000#64) (radix : s.getReg .x8=36079) :
    Steps verifyImage s 5 11 (out s) ∧ (out s).pc=0x21ac ∧
      ((out s).getReg .x10).toNat=(s.getReg .x28).toNat/36079 ∧
      ((out s).getReg .x28).toNat=(s.getReg .x28).toNat%36079 ∧
      RegsPreserved [.x9,.x10,.x28] s (out s) ∧ ∀ a,(out s).getMem a=s.getMem a := by
  have st : Steps verifyImage s 5 11 (out s) := symRun_sound block actual s p (by trivial)
  obtain ⟨q,r⟩:=physical_split (s.getReg .x28) bound
  refine ⟨st,rfl,?_,?_,SymState.regsPreserved (st:=block.res.st) (by decide) s _,fun _=>rfl⟩
  · simp only [out,Result.toState_getReg,block.res,RegFile.get,E.eval,BinOp.eval,magic]
    exact q
  · simp only [out,Result.toState_getReg,block.res,RegFile.get,E.eval,BinOp.eval,magic,radix]
    exact (extend _ (r.trans_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)))).trans r
#print axioms separate
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section

namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false

def atWord (s : MachineState) (a v : Nat) : Prop := s.getMem (.ofNat 64 a) = .ofNat 64 v

def saltAt (s : MachineState) (v : Nat) : Prop :=
  ∀ i : Fin 3, atWord s (0x10a0+8*i.val) (v/2^(64*i.val))

def routeN (r : Bool) := if r then 1 else 0
def slot (r : Bool) (i : Nat) :=
  if i<50 then 0x190000+24*i else if i<136 then 0x11000+24*(i-50)
  else if i<138+routeN r then 0x190000+24*(50+i-136)
  else 0x11000+3072+24*(i-(138+routeN r))
def shift (r : Bool) (i : Nat) :=
  if i<50 then 14 else if i<136 then 1 else if i<138+routeN r then 13 else 0

def nodeAt (s : MachineState) (r : Bool) (i : Nat) (v : Nat) :=
  let a := slot r i
  let k := shift r i
  let top := v / nodeBase
  atWord s a v ∧ atWord s (a+8) (v/2^64%2^48+(top%2^k)*2^48) ∧ atWord s (a+16) (top/2^k)

def outputAt (s : MachineState) (r : Bool) (m : Material) : Prop :=
  (∀ i, nodeAt s r i.val (m.nodes i)) ∧ (∀ i : Fin 4,
    let j := 3-i.val
    atWord s (0x11000+2976+16*j) (m.quotients i) ∧
    atWord s (0x11000+2984+16*j) (m.quotients i/2^64) ∧
    atWord s (0x11000+3040+8*j) (m.counters i))

def wireAt (s : MachineState) (raw : Raw) : Prop := readBuffer s 80 2833=raw

def constantsAt (im : Image) (s : MachineState) : Prop :=
  ∀ i, i < im.data.length → s.getByte (.ofNat 64 (dataBase im)+BitVec.ofNat 64 i)=im.data.getD i 0

def stackOK (s : MachineState) :=
  let sp := (s.getReg .x2).toNat
  sp%16=0 ∧ 0xc00000≤sp ∧ sp≤0xe00000 ∧ (s.getReg .x1).toNat%2=0

def returned (s t : MachineState) :=
  t.pc=s.getReg .x1 ∧ RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
    .x28,.x29,.x30,.x31] s t

def ReadSaltSpec : Prop := ∀ (s : MachineState) (raw : Raw),
  s.pc=0x1d8c#64 → stackOK s → constantsAt verifyImage s → wireAt s raw →
  ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤c ∧ c≤1030 ∧
    returned s t ∧ t.getReg .x10=0 ∧ saltAt t (readSalt (readPlane raw)) ∧
    MemEqOutside [((s.getReg .x2).toNat-80,(s.getReg .x2).toNat),(0x10a0,0x10b8)] s t

def DecodeSpec : Prop := ∀ (s : MachineState) (r : Bool) (raw : Raw),
  s.pc=0x1f30#64 → stackOK s → constantsAt verifyImage s → wireAt s raw →
  s.getReg .x10=.ofNat 64 (routeN r) →
  ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤c ∧ c≤38761 ∧
    returned s t ∧ MemEqOutside [((s.getReg .x2).toNat-256,(s.getReg .x2).toNat),
      (0x1c0000,0x1c0000+4248),(0x190000,0x190000+53*24),(0x11000,0x11000+3888)] s t ∧
    (match decode r raw with
    | none => t.getReg .x10=1
    | some m => t.getReg .x10=0 ∧ outputAt t r m)

def PackSpec : Prop := ∀ (s : MachineState) (r : Bool) (m : Material) (pos : Word),
  s.pc=0x25b8#64 → stackOK s → constantsAt signImage s → Valid r m →
  s.getMem 0x1100#64=pos → decide (62*2^30≤pos.toNat)=r → saltAt s m.salt → outputAt s r m →
  ∃ (t : MachineState) (k c : Nat), Steps signImage s k c t ∧ k≤c ∧ c≤300000 ∧
    returned s t ∧ t.getReg .x10=0 ∧ wireAt t (encode r m) ∧
    MemEqOutside [((s.getReg .x2).toNat-944,(s.getReg .x2).toNat),(80,2920)] s t

end F5Caps2833.Wire.RV
end
