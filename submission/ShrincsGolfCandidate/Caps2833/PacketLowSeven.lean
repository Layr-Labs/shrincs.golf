import ShrincsGolfCandidate.Caps2833.PacketDisposition
import ShrincsGolfCandidate.Caps2833.PacketModel
import ShrincsGolfCandidate.Caps2833.PacketArray
import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode
import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Machine.Base

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketLowSeven
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketGather
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def code : List (BitVec 32) := [0x0019ca83#32, 0x0009cb03#32, 0x0029cb83#32, 0x0039cc03#32, 0x008a9a93#32, 0x016aeab3#32, 0x010b9b93#32, 0x018c1c13#32, 0x017c6b33#32, 0x0049cb83#32, 0x0059cc03#32, 0x015b6ab3#32, 0x0069c983#32, 0x020b9b93#32, 0x028c1c13#32, 0x017c6b33#32, 0x03099993#32, 0x0169e9b3#32, 0x0159e9b3#32]
theorem keygen_at : CodeAt keygenImage 0x1ac0#64 code := KG.Code.codeAt 688 code (by decide) (by decide +kernel)
theorem sign_at : CodeAt signImage 0x3e80#64 code := Signer.Code.codeAt 2976 code (by decide) (by decide +kernel)

def packed (b : Nat→Word) : Word := (((b 6 <<< 48) ||| ((b 5 <<< 40) ||| (b 4 <<< 32))) ||| (((b 3 <<< 24) ||| (b 2 <<< 16)) ||| ((b 1 <<< 8) ||| b 0)))
private theorem alu (s : MachineState) (i : Instruction) (rd : Reg) (op : BinOp) (a b : Src) (u v z pc : Word)
    (hc : classify i = some (.alu rd op a b)) (ha : a.eval s = u) (hb : b.eval s = v)
    (hv : op.eval u v = z) (hp : s.pc+4=pc) : ordinaryStep s i=some ((s.setReg rd z).setPC pc) :=by
  rw [classify_sound hc]; simp only [Micro.exec,ha,hb,hv,hp]
private theorem load (s : MachineState) (i : Instruction) (rd rs : Reg) (disp addr pc answer : Word)
    (hc : classify i=some (.load .bu rd rs disp)) (hr : s.getReg rs+disp=addr)
    (hv : accessValid addr 1=true) (hw : (s.getByte addr).zeroExtend 64=answer) (hp : s.pc+4=pc) :
  ordinaryStep s i=some ((s.setReg rd answer).setPC pc) :=by
  rw [classify_sound hc];simp only [Micro.exec,hr,LoadKind.width,hv,if_true,LoadKind.read,hp,hw]

/-- The nonaligned, little-endian raw input window is read byte-for-byte from original memory. -/
theorem run {image : Image} {B : Word} (hc : CodeAt image B code) (s : MachineState) (p : Word)
    (hp : s.pc=B) (ptr : s.getReg .x19=p) (valid : ∀ j : Fin 7,accessValid (p+BitVec.ofNat 64 j.val) 1=true) :
  ∃ t,Steps image s 19 19 t ∧ t.pc=B+76#64 ∧ t.getReg .x19=packed (atByte s p) ∧
       RegsPreserved [.x19, .x21, .x22, .x23, .x24] s t ∧ ∀ a,t.getMem a=s.getMem a :=by
  let v0 : Word := atByte s p 1
  let s1:=(s.setReg .x21 v0).setPC (B+4#64)
  have h0 : Steps image s 1 1 s1 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s=some (.base (.LBU .x21 .x19 1#12)) :=
      (CodeAt.fetch_at hc 0 0x0019ca83#32 rfl s (by simpa using hp)).trans rfl
    have pc : s.pc+4=B+4#64 :=by rw [hp];rfl
    exact (Steps.step fetch (load s _ .x21 .x19 1#64 (p+1#64) _ _ rfl (show s.getReg .x19+1#64=p+1#64 by change s.getReg .x19+1#64=_;rw [ptr]) (valid 1) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v1 : Word := atByte s p 0
  let s2:=(s1.setReg .x22 v1).setPC (B+8#64)
  have h1 : Steps image s1 1 1 s2 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s1=some (.base (.LBU .x22 .x19 0#12)) :=
      (CodeAt.fetch_at hc 1 0x0009cb03#32 rfl s1 (by rfl)).trans rfl
    have pc : s1.pc+4=B+8#64 :=by change (B+4#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s1 _ .x22 .x19 0#64 (p+0#64) _ _ rfl (show s1.getReg .x19+0#64=p+0#64 by change s.getReg .x19+0#64=_;rw [ptr]) (valid 0) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v2 : Word := atByte s p 2
  let s3:=(s2.setReg .x23 v2).setPC (B+12#64)
  have h2 : Steps image s2 1 1 s3 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s2=some (.base (.LBU .x23 .x19 2#12)) :=
      (CodeAt.fetch_at hc 2 0x0029cb83#32 rfl s2 (by rfl)).trans rfl
    have pc : s2.pc+4=B+12#64 :=by change (B+8#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s2 _ .x23 .x19 2#64 (p+2#64) _ _ rfl (show s2.getReg .x19+2#64=p+2#64 by change s.getReg .x19+2#64=_;rw [ptr]) (valid 2) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v3 : Word := atByte s p 3
  let s4:=(s3.setReg .x24 v3).setPC (B+16#64)
  have h3 : Steps image s3 1 1 s4 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s3=some (.base (.LBU .x24 .x19 3#12)) :=
      (CodeAt.fetch_at hc 3 0x0039cc03#32 rfl s3 (by rfl)).trans rfl
    have pc : s3.pc+4=B+16#64 :=by change (B+12#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s3 _ .x24 .x19 3#64 (p+3#64) _ _ rfl (show s3.getReg .x19+3#64=p+3#64 by change s.getReg .x19+3#64=_;rw [ptr]) (valid 3) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v4 : Word := v0 <<< 8
  let s5:=(s4.setReg .x21 v4).setPC (B+20#64)
  have h4 : Steps image s4 1 1 s5 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s4=some (.base (.SLLI .x21 .x21 8#6)) :=
      (CodeAt.fetch_at hc 4 0x008a9a93#32 rfl s4 (by rfl)).trans rfl
    have pc : s4.pc+4=B+20#64 :=by change (B+16#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s4 _ .x21 .sll (.reg .x21) (.imm 8) v0 8 v4 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v5 : Word := v4 ||| v1
  let s6:=(s5.setReg .x21 v5).setPC (B+24#64)
  have h5 : Steps image s5 1 1 s6 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s5=some (.base (.OR .x21 .x21 .x22)) :=
      (CodeAt.fetch_at hc 5 0x016aeab3#32 rfl s5 (by rfl)).trans rfl
    have pc : s5.pc+4=B+24#64 :=by change (B+20#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s5 _ .x21 .or (.reg .x21) (.reg .x22) v4 v1 v5 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v6 : Word := v2 <<< 16
  let s7:=(s6.setReg .x23 v6).setPC (B+28#64)
  have h6 : Steps image s6 1 1 s7 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s6=some (.base (.SLLI .x23 .x23 16#6)) :=
      (CodeAt.fetch_at hc 6 0x010b9b93#32 rfl s6 (by rfl)).trans rfl
    have pc : s6.pc+4=B+28#64 :=by change (B+24#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s6 _ .x23 .sll (.reg .x23) (.imm 16) v2 16 v6 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v7 : Word := v3 <<< 24
  let s8:=(s7.setReg .x24 v7).setPC (B+32#64)
  have h7 : Steps image s7 1 1 s8 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s7=some (.base (.SLLI .x24 .x24 24#6)) :=
      (CodeAt.fetch_at hc 7 0x018c1c13#32 rfl s7 (by rfl)).trans rfl
    have pc : s7.pc+4=B+32#64 :=by change (B+28#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s7 _ .x24 .sll (.reg .x24) (.imm 24) v3 24 v7 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v8 : Word := v7 ||| v6
  let s9:=(s8.setReg .x22 v8).setPC (B+36#64)
  have h8 : Steps image s8 1 1 s9 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s8=some (.base (.OR .x22 .x24 .x23)) :=
      (CodeAt.fetch_at hc 8 0x017c6b33#32 rfl s8 (by rfl)).trans rfl
    have pc : s8.pc+4=B+36#64 :=by change (B+32#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s8 _ .x22 .or (.reg .x24) (.reg .x23) v7 v6 v8 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v9 : Word := atByte s p 4
  let s10:=(s9.setReg .x23 v9).setPC (B+40#64)
  have h9 : Steps image s9 1 1 s10 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s9=some (.base (.LBU .x23 .x19 4#12)) :=
      (CodeAt.fetch_at hc 9 0x0049cb83#32 rfl s9 (by rfl)).trans rfl
    have pc : s9.pc+4=B+40#64 :=by change (B+36#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s9 _ .x23 .x19 4#64 (p+4#64) _ _ rfl (show s9.getReg .x19+4#64=p+4#64 by change s.getReg .x19+4#64=_;rw [ptr]) (valid 4) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v10 : Word := atByte s p 5
  let s11:=(s10.setReg .x24 v10).setPC (B+44#64)
  have h10 : Steps image s10 1 1 s11 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s10=some (.base (.LBU .x24 .x19 5#12)) :=
      (CodeAt.fetch_at hc 10 0x0059cc03#32 rfl s10 (by rfl)).trans rfl
    have pc : s10.pc+4=B+44#64 :=by change (B+40#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s10 _ .x24 .x19 5#64 (p+5#64) _ _ rfl (show s10.getReg .x19+5#64=p+5#64 by change s.getReg .x19+5#64=_;rw [ptr]) (valid 5) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v11 : Word := v8 ||| v5
  let s12:=(s11.setReg .x21 v11).setPC (B+48#64)
  have h11 : Steps image s11 1 1 s12 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s11=some (.base (.OR .x21 .x22 .x21)) :=
      (CodeAt.fetch_at hc 11 0x015b6ab3#32 rfl s11 (by rfl)).trans rfl
    have pc : s11.pc+4=B+48#64 :=by change (B+44#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s11 _ .x21 .or (.reg .x22) (.reg .x21) v8 v5 v11 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v12 : Word := atByte s p 6
  let s13:=(s12.setReg .x19 v12).setPC (B+52#64)
  have h12 : Steps image s12 1 1 s13 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s12=some (.base (.LBU .x19 .x19 6#12)) :=
      (CodeAt.fetch_at hc 12 0x0069c983#32 rfl s12 (by rfl)).trans rfl
    have pc : s12.pc+4=B+52#64 :=by change (B+48#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s12 _ .x19 .x19 6#64 (p+6#64) _ _ rfl (show s12.getReg .x19+6#64=p+6#64 by change s.getReg .x19+6#64=_;rw [ptr]) (valid 6) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v13 : Word := v9 <<< 32
  let s14:=(s13.setReg .x23 v13).setPC (B+56#64)
  have h13 : Steps image s13 1 1 s14 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s13=some (.base (.SLLI .x23 .x23 32#6)) :=
      (CodeAt.fetch_at hc 13 0x020b9b93#32 rfl s13 (by rfl)).trans rfl
    have pc : s13.pc+4=B+56#64 :=by change (B+52#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s13 _ .x23 .sll (.reg .x23) (.imm 32) v9 32 v13 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v14 : Word := v10 <<< 40
  let s15:=(s14.setReg .x24 v14).setPC (B+60#64)
  have h14 : Steps image s14 1 1 s15 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s14=some (.base (.SLLI .x24 .x24 40#6)) :=
      (CodeAt.fetch_at hc 14 0x028c1c13#32 rfl s14 (by rfl)).trans rfl
    have pc : s14.pc+4=B+60#64 :=by change (B+56#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s14 _ .x24 .sll (.reg .x24) (.imm 40) v10 40 v14 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v15 : Word := v14 ||| v13
  let s16:=(s15.setReg .x22 v15).setPC (B+64#64)
  have h15 : Steps image s15 1 1 s16 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s15=some (.base (.OR .x22 .x24 .x23)) :=
      (CodeAt.fetch_at hc 15 0x017c6b33#32 rfl s15 (by rfl)).trans rfl
    have pc : s15.pc+4=B+64#64 :=by change (B+60#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s15 _ .x22 .or (.reg .x24) (.reg .x23) v14 v13 v15 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v16 : Word := v12 <<< 48
  let s17:=(s16.setReg .x19 v16).setPC (B+68#64)
  have h16 : Steps image s16 1 1 s17 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s16=some (.base (.SLLI .x19 .x19 48#6)) :=
      (CodeAt.fetch_at hc 16 0x03099993#32 rfl s16 (by rfl)).trans rfl
    have pc : s16.pc+4=B+68#64 :=by change (B+64#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s16 _ .x19 .sll (.reg .x19) (.imm 48) v12 48 v16 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v17 : Word := v16 ||| v15
  let s18:=(s17.setReg .x19 v17).setPC (B+72#64)
  have h17 : Steps image s17 1 1 s18 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s17=some (.base (.OR .x19 .x19 .x22)) :=
      (CodeAt.fetch_at hc 17 0x0169e9b3#32 rfl s17 (by rfl)).trans rfl
    have pc : s17.pc+4=B+72#64 :=by change (B+68#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s17 _ .x19 .or (.reg .x19) (.reg .x22) v16 v15 v17 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v18 : Word := v17 ||| v11
  let s19:=(s18.setReg .x19 v18).setPC (B+76#64)
  have h18 : Steps image s18 1 1 s19 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s18=some (.base (.OR .x19 .x19 .x21)) :=
      (CodeAt.fetch_at hc 18 0x0159e9b3#32 rfl s18 (by rfl)).trans rfl
    have pc : s18.pc+4=B+76#64 :=by change (B+72#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s18 _ .x19 .or (.reg .x19) (.reg .x21) v17 v11 v18 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  exact ⟨s19,((((((((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16).trans h17).trans h18),rfl,rfl,fun r hr=>by cases r <;> first | exact False.elim (hr (by decide)) | rfl,fun _=>rfl⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketLowSeven
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketLowWords
open ShrincsGolf RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem append_nat {m n : Nat} (high : BitVec m) (low : BitVec n) :
  (high++low).toNat=low.toNat+2^n*high.toNat := by
  rw [BitVec.toNat_append,Nat.or_comm,F5_2871.Machine.Base.nat_lor_eq_add_of_shift low.isLt,Nat.mul_comm]

private theorem bitsEight (b : Nat→BitVec 8) :
  PacketLowEight.packed (fun i=>(b i).zeroExtend 64)=b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0 :=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp [PacketLowEight.packed,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append,BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge]

theorem packedEight (b : Nat→BitVec 8) :
  (PacketLowEight.packed (fun i=>(b i).zeroExtend 64)).toNat=PacketWindow.gather (fun i=>(b i).toNat) 0 8 :=by
  rw [bitsEight];simp only [append_nat,PacketWindow.gather,Nat.zero_add,BitVec.toNat_ofNat]
  norm_num [Nat.shiftLeft_eq] <;> ring

private theorem bitsSeven (b : Nat→BitVec 8) :
  PacketLowSeven.packed (fun i=>(b i).zeroExtend 64)=0#8 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0 :=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp [PacketLowSeven.packed,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append,BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge]

theorem packedSeven (b : Nat→BitVec 8) :
  (PacketLowSeven.packed (fun i=>(b i).zeroExtend 64)).toNat=PacketWindow.gather (fun i=>(b i).toNat) 0 7 :=by
  rw [bitsSeven];simp only [append_nat,PacketWindow.gather,Nat.zero_add,BitVec.toNat_ofNat]
  norm_num [Nat.shiftLeft_eq] <;> ring

theorem byte_window (raw start n : Nat) (bs : Nat→BitVec 8) (rep : ∀ i<n,(bs i).toNat=PacketWindow.byte raw (start+i)) :
 PacketWindow.gather (fun i=>(bs i).toNat) 0 n=PacketWindow.gather (PacketWindow.byte raw) start n :=by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [PacketWindow.gather,PacketWindow.gather,ih (fun i h=>rep i (by omega)),Nat.zero_add,rep n (by omega)]

#print axioms packedEight
#print axioms packedSeven
end ShrincsGolfCandidate.Caps2833.PacketLowWords
end

section

namespace ShrincsGolfCandidate.Caps2833.PacketQuotient
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel PacketLongDiv PacketArray
set_option autoImplicit false
set_option maxHeartbeats 500000

def contracts (image : Image) (ip : Word) : Prop :=
  ∀ (base : Word) (n : Nat) (s : MachineState), 0<n→base.toNat%4=0→base.toNat+4*n+4≤MEMORY_BYTES→
  s.pc=ip→s.getReg .x7=base→s.getReg .x19=.ofNat 64 (4*n)→s.getReg .x9=0→
  s.getReg .x30=.ofNat 64 magic→s.getReg .x8=.ofInt 64 (-36079)→
  ∃ t,Steps image s (11*n) (17*n) t ∧ t.pc=ip+44#64 ∧ t.getReg .x19=0 ∧
    (t.getReg .x9).toNat=value (reads s base n)%radix ∧ value (reads t base n)=value (reads s base n)/radix ∧
    RegsPreserved PacketPass.clob s t ∧ (∀ a,t.getMem a=(writes s base (pass (reads s base n) 0).1).getMem a)

theorem run {image : Image} {B : Word} (hc : CodeAt image B PacketLimb.limbCode)
  (hb : CodeAt image (B+40#64) [0xfc099ce3#32]) : contracts image B := by
  intro base n s positive aligned room pc baseReg off carry magicReg neg
  have y:=PacketPass.loop hc hb base aligned n s (by simpa [PacketPass.bound,Nat.ne_of_gt positive] using pc)
    baseReg off (by rw [carry];decide) magicReg neg room
  simp only [carry,BitVec.toNat_zero] at y
  obtain ⟨t,run,final,delta,rem,frame,mem⟩:=y
  have h:=pass_spec (reads s base n) 0 (by decide) (words_bounded s base n)
  have length:=(pass_length (reads s base n) 0).trans (reads_length s base n)
  have qr:=pass_divmod (reads s base n) (words_bounded s base n)
  have state:=reads_congr (writes s base (pass (reads s base n) 0).1) t base n mem
  have get:=read_after_write s base (pass (reads s base n) 0).1 aligned (by
    rw [length]; change base.toNat+4*n+4≤16777216 at room;omega) h.2.1
  rw [length] at get
  exact ⟨t,run,final,delta,rem.trans qr.2,(congrArg value (state.trans get)).trans qr.1,frame,mem⟩

theorem keygen : contracts keygenImage 0x1b3c#64 := run PacketSites.keygen_limb PacketSites.keygen_branch
theorem sign : contracts signImage 0x3efc#64 := run PacketSites.sign_limb PacketSites.sign_branch

#print axioms keygen
#print axioms sign
end ShrincsGolfCandidate.Caps2833.PacketQuotient
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSetupKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
theorem high_setup (s : MachineState) (g : Nat) (input frame : Word) (ok : g=512 ∨ g=44 ∨ g=296)
    (pc : s.pc=0x1a24#64) (stack : s.getReg .x2=frame) (raw : s.getReg .x10=input)
    (off : s.getReg .x16=BitVec.ofNat 64 (32*lowWords g)) (count : s.getReg .x15=BitVec.ofNat 64 (8*highWords g)) :
  let t:=b1a24 s
  Steps keygenImage s 5 5 t ∧ t.pc=0x1a38#64 ∧ t.getReg .x16=(input+BitVec.ofNat 64 (32*lowWords g))+3#64 ∧
  t.getReg .x17=(frame+12#64)+4#64 ∧ t.getReg .x5=addr ((frame+12#64)+4#64) (8*highWords g) ∧
  RegsPreserved [.x5,.x16,.x17] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  have shift : (s.getReg .x15 <<< 2) =BitVec.ofNat 64 (4*(8*highWords g)) :=by
    rw [count];rcases ok with rfl|rfl|rfl <;> decide
  have stk : s.getReg .x2+16#64=(frame+12#64)+4#64 :=by rw [stack,BitVec.add_assoc];rfl
  refine ⟨b1a24_steps s pc (by trivial),rfl,?_,stk,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (s.getReg .x16+s.getReg .x10)+3#64=_;rw [raw,off,BitVec.add_comm (BitVec.ofNat 64 _) input]
  · change (s.getReg .x2+16#64)+(s.getReg .x15 <<< 2)=_;rw [stk,shift];rfl

/-- All fixed registers required by long division, the nine-byte gather and the three-slot stores. -/
theorem constants (s : MachineState) (g : Nat) (input frame : Word) (ok : g=512 ∨ g=44 ∨ g=296)
    (pc : s.pc=0x1a70#64) (stack : s.getReg .x2=frame) (raw : s.getReg .x10=input)
    (group : s.getReg .x11=BitVec.ofNat 64 g) (mag : s.getMem 0xffff60#64=BitVec.ofNat 64 magic) :
  let t:=b1a74 (b1a70 s)
  Steps keygenImage s 14 14 t ∧ t.pc=0x1b28#64 ∧ t.getReg .x17=0 ∧ t.getReg .x5=input+8#64 ∧
  t.getReg .x16=BitVec.ofNat 64 (g*2^32) ∧ t.getReg .x6=BitVec.ofNat 64 g ∧
  t.getReg .x7=frame+12#64 ∧ t.getReg .x28=113#64 ∧ t.getReg .x29=72#64 ∧
  t.getReg .x30=BitVec.ofNat 64 magic ∧ t.getReg .x31=24#64 ∧ t.getReg .x8=BitVec.ofInt 64 (-36079) ∧
  RegsPreserved [.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let a:=b1a70 s
  have inside : a.pc=0x1a74#64 :=by
    change (if s.getReg .x11==0#64 then 0x1c80#64 else 0x1a74#64)=_
    rw [group];rcases ok with rfl|rfl|rfl <;> decide
  have valid : b1a74Sym.res.obligs a :=by
    simp [Result.obligs,b1a74Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide
  have x16 : (s.getReg .x11 <<< 32)=BitVec.ofNat 64 (g*2^32) :=by rw [group];rcases ok with rfl|rfl|rfl <;> decide
  have x6 : (s.getReg .x11 <<< 32) >>> 32=BitVec.ofNat 64 g :=by rw [group];rcases ok with rfl|rfl|rfl <;> decide
  have r0 : RegsPreserved [.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] s a:=SymState.regsPreserved (by decide) s _
  have r1 : RegsPreserved [.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] a (b1a74 a):=SymState.regsPreserved (by decide) a _
  exact ⟨(b1a70_steps s pc (by trivial)).trans (b1a74_steps a inside valid),rfl,rfl,congrArg (·+8#64) raw,x16,x6,
    congrArg (·+12#64) stack,rfl,rfl,mag,rfl,rfl,fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
#print axioms high_setup
#print axioms constants
end ShrincsGolfCandidate.Caps2833.PacketSetupKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSetupSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
theorem high_setup (s : MachineState) (g : Nat) (input frame : Word) (ok : g=512 ∨ g=44 ∨ g=296)
    (pc : s.pc=0x3de4#64) (stack : s.getReg .x2=frame) (raw : s.getReg .x10=input)
    (off : s.getReg .x16=BitVec.ofNat 64 (32*lowWords g)) (count : s.getReg .x15=BitVec.ofNat 64 (8*highWords g)) :
  let t:=b1a24 s
  Steps signImage s 5 5 t ∧ t.pc=0x3df8#64 ∧ t.getReg .x16=(input+BitVec.ofNat 64 (32*lowWords g))+3#64 ∧
  t.getReg .x17=(frame+12#64)+4#64 ∧ t.getReg .x5=addr ((frame+12#64)+4#64) (8*highWords g) ∧
  RegsPreserved [.x5,.x16,.x17] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  have shift : (s.getReg .x15 <<< 2) =BitVec.ofNat 64 (4*(8*highWords g)) :=by
    rw [count];rcases ok with rfl|rfl|rfl <;> decide
  have stk : s.getReg .x2+16#64=(frame+12#64)+4#64 :=by rw [stack,BitVec.add_assoc];rfl
  refine ⟨b1a24_steps s pc (by trivial),rfl,?_,stk,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (s.getReg .x16+s.getReg .x10)+3#64=_;rw [raw,off,BitVec.add_comm (BitVec.ofNat 64 _) input]
  · change (s.getReg .x2+16#64)+(s.getReg .x15 <<< 2)=_;rw [stk,shift];rfl

/-- All fixed registers required by long division, the nine-byte gather and the three-slot stores. -/
theorem constants (s : MachineState) (g : Nat) (input frame : Word) (ok : g=512 ∨ g=44 ∨ g=296)
    (pc : s.pc=0x3e30#64) (stack : s.getReg .x2=frame) (raw : s.getReg .x10=input)
    (group : s.getReg .x11=BitVec.ofNat 64 g) (mag : s.getMem 0xffc668#64=BitVec.ofNat 64 magic) :
  let t:=b1a74 (b1a70 s)
  Steps signImage s 14 14 t ∧ t.pc=0x3ee8#64 ∧ t.getReg .x17=0 ∧ t.getReg .x5=input+8#64 ∧
  t.getReg .x16=BitVec.ofNat 64 (g*2^32) ∧ t.getReg .x6=BitVec.ofNat 64 g ∧
  t.getReg .x7=frame+12#64 ∧ t.getReg .x28=113#64 ∧ t.getReg .x29=72#64 ∧
  t.getReg .x30=BitVec.ofNat 64 magic ∧ t.getReg .x31=24#64 ∧ t.getReg .x8=BitVec.ofInt 64 (-36079) ∧
  RegsPreserved [.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let a:=b1a70 s
  have inside : a.pc=0x3e34#64 :=by
    change (if s.getReg .x11==0#64 then 0x4040#64 else 0x3e34#64)=_
    rw [group];rcases ok with rfl|rfl|rfl <;> decide
  have valid : b1a74Sym.res.obligs a :=by
    simp [Result.obligs,b1a74Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide
  have x16 : (s.getReg .x11 <<< 32)=BitVec.ofNat 64 (g*2^32) :=by rw [group];rcases ok with rfl|rfl|rfl <;> decide
  have x6 : (s.getReg .x11 <<< 32) >>> 32=BitVec.ofNat 64 g :=by rw [group];rcases ok with rfl|rfl|rfl <;> decide
  have r0 : RegsPreserved [.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] s a:=SymState.regsPreserved (by decide) s _
  have r1 : RegsPreserved [.x17,.x5,.x16,.x6,.x7,.x28,.x29,.x30,.x31,.x8] a (b1a74 a):=SymState.regsPreserved (by decide) a _
  exact ⟨(b1a70_steps s pc (by trivial)).trans (b1a74_steps a inside valid),rfl,rfl,congrArg (·+8#64) raw,x16,x6,
    congrArg (·+12#64) stack,rfl,rfl,mag,rfl,rfl,fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
#print axioms high_setup
#print axioms constants
end ShrincsGolfCandidate.Caps2833.PacketSetupSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSplice
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000

/-- Only the lowest shift bits of the optional ninth byte survive its 64-bit left shift. -/
theorem merge (lo : Word) (b : BitVec 8) (s : Fin 8) :
    (((b.zeroExtend 64 <<< (64-s.val)) ||| (lo >>> s.val))).toNat =
    ((lo.toNat/2^s.val)+b.toNat*2^(64-s.val))%2^64 :=by
  let k:=64-s.val
  let a:=lo.toNat/2^s.val
  let upper:=b.toNat%2^s.val
  have limits:=lo.isLt
  have bytes:=b.isLt
  have small : a<2^k :=by dsimp only [a,k];fin_cases s <;> norm_num <;> omega
  have fits : upper*2^k<2^64 :=by dsimp only [upper,k];fin_cases s <;> norm_num <;> omega
  have split : b.toNat*2^k%2^64=(upper*2^k)%2^64 :=by
    dsimp only [upper,k];fin_cases s <;> norm_num <;> omega
  have sum : (a+upper*2^k)%2^64=(a+b.toNat*2^k)%2^64 :=by
    rw [Nat.add_mod a (upper*2^k),Nat.add_mod a (b.toNat*2^k),split]
  have low : (lo >>> s.val)=BitVec.ofNat 64 a :=by
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    have room:=Nat.div_le_self lo.toNat (2^s.val)
    exact (Nat.mod_eq_of_lt (lt_of_le_of_lt room limits)).symm
  have high : b.zeroExtend 64 <<< k=(BitVec.ofNat 64 upper) <<< k :=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    have smallByte : b.toNat<2^64:=by omega
    have smallU : upper<2^64 :=lt_of_le_of_lt (Nat.mod_le _ _) smallByte
    simp only [Nat.mod_eq_of_lt smallByte,Nat.mod_eq_of_lt smallU]
    exact split
  change (((b.zeroExtend 64 <<< k) ||| (lo >>> s.val))).toNat=_
  rw [high,low,BitVec.or_comm,bv_or_shift_eq_add small (by dsimp [k];omega) fits,BitVec.toNat_ofNat]
  exact sum

theorem word (raw start : Nat) (s : Fin 8) (lo : Word) (b : BitVec 8)
    (low : lo.toNat=PacketWindow.gather (PacketWindow.byte raw) start 8)
    (upper : b.toNat=PacketWindow.byte raw (start+8)) :
    (if s.val=0 then lo else (b.zeroExtend 64 <<< (64-s.val)) ||| (lo >>> s.val)).toNat =
      raw/2^(8*start+s.val)%2^64 :=by
  rw [←PacketWindow.low64 raw start s.val s.isLt]
  by_cases z : s.val=0
  · rw [if_pos z,if_pos z,low]
  · rw [if_neg z,if_neg z,merge,low,upper]

theorem high (raw start : Nat) (s : Fin 8) (word : Word)
    (rep : word.toNat=PacketWindow.gather (PacketWindow.byte raw) (start+8) 7) :
    (PacketCellFacts.masked word s.val).toNat=raw/2^(8*start+s.val+64)%2^49 :=by
  rw [PacketCellFacts.masked_nat,rep,PacketWindow.high49 raw start s.val s.isLt]

#print axioms word
#print axioms high
end ShrincsGolfCandidate.Caps2833.PacketSplice
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketStack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def saveCode : List (BitVec 32) := [0xba010113#32, 0x44813c23#32, 0x44913823#32, 0x45213423#32, 0x45313023#32, 0x43413c23#32, 0x43513823#32, 0x43613423#32, 0x43713023#32, 0x41813c23#32, 0x41913823#32]
theorem keygen_save : CodeAt keygenImage 0x19f8#64 saveCode := KG.Code.codeAt 638 saveCode (by decide) (by decide +kernel)
theorem sign_save : CodeAt signImage 0x3db8#64 saveCode := Signer.Code.codeAt 2926 saveCode (by decide) (by decide +kernel)

def restoreCode : List (BitVec 32) := [0x45813403#32, 0x45013483#32, 0x44813903#32, 0x44013983#32, 0x43813a03#32, 0x43013a83#32, 0x42813b03#32, 0x42013b83#32, 0x41813c03#32, 0x41013c83#32, 0x46010113#32, 0x00068513#32, 0x00008067#32]
theorem keygen_restore : CodeAt keygenImage 0x1c84#64 restoreCode := KG.Code.codeAt 801 restoreCode (by decide) (by decide +kernel)
theorem sign_restore : CodeAt signImage 0x4044#64 restoreCode := Signer.Code.codeAt 3089 restoreCode (by decide) (by decide +kernel)

def saved (s : MachineState) (frame : Word) : MachineState :=
  ((((((((((s.setMem (frame+1112#64) (s.getReg .x8)).setMem (frame+1104#64) (s.getReg .x9)).setMem (frame+1096#64) (s.getReg .x18)).setMem (frame+1088#64) (s.getReg .x19)).setMem (frame+1080#64) (s.getReg .x20)).setMem (frame+1072#64) (s.getReg .x21)).setMem (frame+1064#64) (s.getReg .x22)).setMem (frame+1056#64) (s.getReg .x23)).setMem (frame+1048#64) (s.getReg .x24)).setMem (frame+1040#64) (s.getReg .x25))

abbrev saveRegs : List Reg := [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]

structure Free (frame : Word) : Prop where
  align : frame.toNat%8=0
  room : frame.toNat+1120≤MEMORY_BYTES

theorem Free.access (frame : Word) (free : Free frame) (offset : Nat) (lim : offset≤1112) (mult : offset%8=0) :
  accessValid (frame+BitVec.ofNat 64 offset) 8=true := by
  have range : frame.toNat+1120≤16777216:=free.room
  have nat : (frame+BitVec.ofNat 64 offset).toNat=frame.toNat+offset :=by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  exact accessValid_of_nat _ _ (by change _≤16777216;omega) (by have a:=free.align;omega)

private theorem store (s : MachineState) (i : Instruction) (r : Reg) (disp addr w pc : Word)
    (hc : classify i=some (.store .d .x2 r disp)) (hr : s.getReg .x2+disp=addr)
    (hv : accessValid addr 8=true) (value : s.getReg r=w) (hp : s.pc+4=pc) :
  ordinaryStep s i=some ((s.setMem addr w).setPC pc) :=by
  rw [classify_sound hc];simp only [Micro.exec,StoreKind.width,StoreKind.write,hr,hv,if_true,value,hp]

private theorem load (s : MachineState) (i : Instruction) (r : Reg) (disp addr w pc : Word)
    (hc : classify i=some (.load .d r .x2 disp)) (hr : s.getReg .x2+disp=addr)
    (hv : accessValid addr 8=true) (value : s.getMem addr=w) (hp : s.pc+4=pc) :
  ordinaryStep s i=some ((s.setReg r w).setPC pc) :=by
  rw [classify_sound hc];simp only [Micro.exec,LoadKind.width,LoadKind.read,hr,hv,if_true,value,hp]

theorem push {image : Image} {B : Word} (hc : CodeAt image B saveCode) (s : MachineState) (frame : Word)
    (pc : s.pc=B) (stack : s.getReg .x2=frame+1120#64) (free : Free frame) :
    ∃ t,Steps image s 11 11 t ∧ t.pc=B+44#64 ∧ t.getReg .x2=frame ∧ RegsPreserved [.x2] s t ∧ ∀ x,t.getMem x=(saved s frame).getMem x :=by
  let s1:=(s.setReg .x2 frame).setPC (B+4#64)
  have h0 : Steps image s 1 1 s1 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s=some (.base (.ADDI .x2 .x2 2976#12)) :=
      (CodeAt.fetch_at hc 0 0xba010113#32 rfl s (by simpa using pc)).trans rfl
    have ip : s.pc+4=(B+4#64) :=by rw [pc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.alu .x2 .add (.reg .x2) (.imm (.ofInt 64 (-1120)))) rfl]
    change some ((s.setReg .x2 (s.getReg .x2+BitVec.ofInt 64 (-1120))).setPC (s.pc+4))=_
    rw [stack,BitVec.add_assoc,show 1120#64+BitVec.ofInt 64 (-1120)=0#64 from rfl,BitVec.add_zero,ip]
  let s2:=(s1.setMem (frame+1112#64) (s.getReg .x8)).setPC (B+8#64)
  have h1 : Steps image s1 1 1 s2 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s1=some (.base (.SD .x2 .x8 1112#12)) :=
      (CodeAt.fetch_at hc 1 0x44813c23#32 rfl s1 (by rfl)).trans rfl
    have ip : s1.pc+4=(B+8#64) :=by change (B+4#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s1 _ .x8 1112#64 (frame+1112#64) (s.getReg .x8) _ rfl rfl (Free.access frame free 1112 (by decide) (by decide)) rfl ip
  let s3:=(s2.setMem (frame+1104#64) (s.getReg .x9)).setPC (B+12#64)
  have h2 : Steps image s2 1 1 s3 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s2=some (.base (.SD .x2 .x9 1104#12)) :=
      (CodeAt.fetch_at hc 2 0x44913823#32 rfl s2 (by rfl)).trans rfl
    have ip : s2.pc+4=(B+12#64) :=by change (B+8#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s2 _ .x9 1104#64 (frame+1104#64) (s.getReg .x9) _ rfl rfl (Free.access frame free 1104 (by decide) (by decide)) rfl ip
  let s4:=(s3.setMem (frame+1096#64) (s.getReg .x18)).setPC (B+16#64)
  have h3 : Steps image s3 1 1 s4 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s3=some (.base (.SD .x2 .x18 1096#12)) :=
      (CodeAt.fetch_at hc 3 0x45213423#32 rfl s3 (by rfl)).trans rfl
    have ip : s3.pc+4=(B+16#64) :=by change (B+12#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s3 _ .x18 1096#64 (frame+1096#64) (s.getReg .x18) _ rfl rfl (Free.access frame free 1096 (by decide) (by decide)) rfl ip
  let s5:=(s4.setMem (frame+1088#64) (s.getReg .x19)).setPC (B+20#64)
  have h4 : Steps image s4 1 1 s5 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s4=some (.base (.SD .x2 .x19 1088#12)) :=
      (CodeAt.fetch_at hc 4 0x45313023#32 rfl s4 (by rfl)).trans rfl
    have ip : s4.pc+4=(B+20#64) :=by change (B+16#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s4 _ .x19 1088#64 (frame+1088#64) (s.getReg .x19) _ rfl rfl (Free.access frame free 1088 (by decide) (by decide)) rfl ip
  let s6:=(s5.setMem (frame+1080#64) (s.getReg .x20)).setPC (B+24#64)
  have h5 : Steps image s5 1 1 s6 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s5=some (.base (.SD .x2 .x20 1080#12)) :=
      (CodeAt.fetch_at hc 5 0x43413c23#32 rfl s5 (by rfl)).trans rfl
    have ip : s5.pc+4=(B+24#64) :=by change (B+20#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s5 _ .x20 1080#64 (frame+1080#64) (s.getReg .x20) _ rfl rfl (Free.access frame free 1080 (by decide) (by decide)) rfl ip
  let s7:=(s6.setMem (frame+1072#64) (s.getReg .x21)).setPC (B+28#64)
  have h6 : Steps image s6 1 1 s7 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s6=some (.base (.SD .x2 .x21 1072#12)) :=
      (CodeAt.fetch_at hc 6 0x43513823#32 rfl s6 (by rfl)).trans rfl
    have ip : s6.pc+4=(B+28#64) :=by change (B+24#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s6 _ .x21 1072#64 (frame+1072#64) (s.getReg .x21) _ rfl rfl (Free.access frame free 1072 (by decide) (by decide)) rfl ip
  let s8:=(s7.setMem (frame+1064#64) (s.getReg .x22)).setPC (B+32#64)
  have h7 : Steps image s7 1 1 s8 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s7=some (.base (.SD .x2 .x22 1064#12)) :=
      (CodeAt.fetch_at hc 7 0x43613423#32 rfl s7 (by rfl)).trans rfl
    have ip : s7.pc+4=(B+32#64) :=by change (B+28#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s7 _ .x22 1064#64 (frame+1064#64) (s.getReg .x22) _ rfl rfl (Free.access frame free 1064 (by decide) (by decide)) rfl ip
  let s9:=(s8.setMem (frame+1056#64) (s.getReg .x23)).setPC (B+36#64)
  have h8 : Steps image s8 1 1 s9 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s8=some (.base (.SD .x2 .x23 1056#12)) :=
      (CodeAt.fetch_at hc 8 0x43713023#32 rfl s8 (by rfl)).trans rfl
    have ip : s8.pc+4=(B+36#64) :=by change (B+32#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s8 _ .x23 1056#64 (frame+1056#64) (s.getReg .x23) _ rfl rfl (Free.access frame free 1056 (by decide) (by decide)) rfl ip
  let s10:=(s9.setMem (frame+1048#64) (s.getReg .x24)).setPC (B+40#64)
  have h9 : Steps image s9 1 1 s10 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s9=some (.base (.SD .x2 .x24 1048#12)) :=
      (CodeAt.fetch_at hc 9 0x41813c23#32 rfl s9 (by rfl)).trans rfl
    have ip : s9.pc+4=(B+40#64) :=by change (B+36#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s9 _ .x24 1048#64 (frame+1048#64) (s.getReg .x24) _ rfl rfl (Free.access frame free 1048 (by decide) (by decide)) rfl ip
  let s11:=(s10.setMem (frame+1040#64) (s.getReg .x25)).setPC (B+44#64)
  have h10 : Steps image s10 1 1 s11 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s10=some (.base (.SD .x2 .x25 1040#12)) :=
      (CodeAt.fetch_at hc 10 0x41913823#32 rfl s10 (by rfl)).trans rfl
    have ip : s10.pc+4=(B+44#64) :=by change (B+40#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact store s10 _ .x25 1040#64 (frame+1040#64) (s.getReg .x25) _ rfl rfl (Free.access frame free 1040 (by decide) (by decide)) rfl ip
  exact ⟨s11,((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10),rfl,rfl,fun r hr=>by cases r <;> first | exact False.elim (hr (by decide)) | rfl,fun _=>rfl⟩


theorem pop {image : Image} {B : Word} (hc : CodeAt image B restoreCode) (s : MachineState) (frame : Word)
    (pc : s.pc=B) (stack : s.getReg .x2=frame) (free : Free frame) :
    ∃ t,Steps image s 13 13 t ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ t.getReg .x2=frame+1120#64 ∧ t.getReg .x10=s.getReg .x13 ∧
       t.getReg .x8=s.getMem (frame+1112#64) ∧ t.getReg .x9=s.getMem (frame+1104#64) ∧ t.getReg .x18=s.getMem (frame+1096#64) ∧ t.getReg .x19=s.getMem (frame+1088#64) ∧ t.getReg .x20=s.getMem (frame+1080#64) ∧ t.getReg .x21=s.getMem (frame+1072#64) ∧ t.getReg .x22=s.getMem (frame+1064#64) ∧ t.getReg .x23=s.getMem (frame+1056#64) ∧ t.getReg .x24=s.getMem (frame+1048#64) ∧ t.getReg .x25=s.getMem (frame+1040#64) ∧
       RegsPreserved (.x2::.x10::saveRegs) s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let s1:=(s.setReg .x8 (s.getMem (frame+1112#64))).setPC (B+4#64)
  have h0 : Steps image s 1 1 s1 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s=some (.base (.LD .x8 .x2 1112#12)) :=
      (CodeAt.fetch_at hc 0 0x45813403#32 rfl s (by simpa using pc)).trans rfl
    have ip : s.pc+4=(B+4#64) :=by rw [pc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s _ .x8 1112#64 (frame+1112#64) (s.getMem (frame+1112#64)) _ rfl (show s.getReg .x2+1112#64=frame+1112#64 by change s.getReg .x2+1112#64=_;rw [stack]) (Free.access frame free 1112 (by decide) (by decide)) rfl ip
  let s2:=(s1.setReg .x9 (s.getMem (frame+1104#64))).setPC (B+8#64)
  have h1 : Steps image s1 1 1 s2 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s1=some (.base (.LD .x9 .x2 1104#12)) :=
      (CodeAt.fetch_at hc 1 0x45013483#32 rfl s1 (by rfl)).trans rfl
    have ip : s1.pc+4=(B+8#64) :=by change (B+4#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s1 _ .x9 1104#64 (frame+1104#64) (s.getMem (frame+1104#64)) _ rfl (show s1.getReg .x2+1104#64=frame+1104#64 by change s.getReg .x2+1104#64=_;rw [stack]) (Free.access frame free 1104 (by decide) (by decide)) rfl ip
  let s3:=(s2.setReg .x18 (s.getMem (frame+1096#64))).setPC (B+12#64)
  have h2 : Steps image s2 1 1 s3 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s2=some (.base (.LD .x18 .x2 1096#12)) :=
      (CodeAt.fetch_at hc 2 0x44813903#32 rfl s2 (by rfl)).trans rfl
    have ip : s2.pc+4=(B+12#64) :=by change (B+8#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s2 _ .x18 1096#64 (frame+1096#64) (s.getMem (frame+1096#64)) _ rfl (show s2.getReg .x2+1096#64=frame+1096#64 by change s.getReg .x2+1096#64=_;rw [stack]) (Free.access frame free 1096 (by decide) (by decide)) rfl ip
  let s4:=(s3.setReg .x19 (s.getMem (frame+1088#64))).setPC (B+16#64)
  have h3 : Steps image s3 1 1 s4 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s3=some (.base (.LD .x19 .x2 1088#12)) :=
      (CodeAt.fetch_at hc 3 0x44013983#32 rfl s3 (by rfl)).trans rfl
    have ip : s3.pc+4=(B+16#64) :=by change (B+12#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s3 _ .x19 1088#64 (frame+1088#64) (s.getMem (frame+1088#64)) _ rfl (show s3.getReg .x2+1088#64=frame+1088#64 by change s.getReg .x2+1088#64=_;rw [stack]) (Free.access frame free 1088 (by decide) (by decide)) rfl ip
  let s5:=(s4.setReg .x20 (s.getMem (frame+1080#64))).setPC (B+20#64)
  have h4 : Steps image s4 1 1 s5 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s4=some (.base (.LD .x20 .x2 1080#12)) :=
      (CodeAt.fetch_at hc 4 0x43813a03#32 rfl s4 (by rfl)).trans rfl
    have ip : s4.pc+4=(B+20#64) :=by change (B+16#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s4 _ .x20 1080#64 (frame+1080#64) (s.getMem (frame+1080#64)) _ rfl (show s4.getReg .x2+1080#64=frame+1080#64 by change s.getReg .x2+1080#64=_;rw [stack]) (Free.access frame free 1080 (by decide) (by decide)) rfl ip
  let s6:=(s5.setReg .x21 (s.getMem (frame+1072#64))).setPC (B+24#64)
  have h5 : Steps image s5 1 1 s6 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s5=some (.base (.LD .x21 .x2 1072#12)) :=
      (CodeAt.fetch_at hc 5 0x43013a83#32 rfl s5 (by rfl)).trans rfl
    have ip : s5.pc+4=(B+24#64) :=by change (B+20#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s5 _ .x21 1072#64 (frame+1072#64) (s.getMem (frame+1072#64)) _ rfl (show s5.getReg .x2+1072#64=frame+1072#64 by change s.getReg .x2+1072#64=_;rw [stack]) (Free.access frame free 1072 (by decide) (by decide)) rfl ip
  let s7:=(s6.setReg .x22 (s.getMem (frame+1064#64))).setPC (B+28#64)
  have h6 : Steps image s6 1 1 s7 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s6=some (.base (.LD .x22 .x2 1064#12)) :=
      (CodeAt.fetch_at hc 6 0x42813b03#32 rfl s6 (by rfl)).trans rfl
    have ip : s6.pc+4=(B+28#64) :=by change (B+24#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s6 _ .x22 1064#64 (frame+1064#64) (s.getMem (frame+1064#64)) _ rfl (show s6.getReg .x2+1064#64=frame+1064#64 by change s.getReg .x2+1064#64=_;rw [stack]) (Free.access frame free 1064 (by decide) (by decide)) rfl ip
  let s8:=(s7.setReg .x23 (s.getMem (frame+1056#64))).setPC (B+32#64)
  have h7 : Steps image s7 1 1 s8 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s7=some (.base (.LD .x23 .x2 1056#12)) :=
      (CodeAt.fetch_at hc 7 0x42013b83#32 rfl s7 (by rfl)).trans rfl
    have ip : s7.pc+4=(B+32#64) :=by change (B+28#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s7 _ .x23 1056#64 (frame+1056#64) (s.getMem (frame+1056#64)) _ rfl (show s7.getReg .x2+1056#64=frame+1056#64 by change s.getReg .x2+1056#64=_;rw [stack]) (Free.access frame free 1056 (by decide) (by decide)) rfl ip
  let s9:=(s8.setReg .x24 (s.getMem (frame+1048#64))).setPC (B+36#64)
  have h8 : Steps image s8 1 1 s9 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s8=some (.base (.LD .x24 .x2 1048#12)) :=
      (CodeAt.fetch_at hc 8 0x41813c03#32 rfl s8 (by rfl)).trans rfl
    have ip : s8.pc+4=(B+36#64) :=by change (B+32#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s8 _ .x24 1048#64 (frame+1048#64) (s.getMem (frame+1048#64)) _ rfl (show s8.getReg .x2+1048#64=frame+1048#64 by change s.getReg .x2+1048#64=_;rw [stack]) (Free.access frame free 1048 (by decide) (by decide)) rfl ip
  let s10:=(s9.setReg .x25 (s.getMem (frame+1040#64))).setPC (B+40#64)
  have h9 : Steps image s9 1 1 s10 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s9=some (.base (.LD .x25 .x2 1040#12)) :=
      (CodeAt.fetch_at hc 9 0x41013c83#32 rfl s9 (by rfl)).trans rfl
    have ip : s9.pc+4=(B+40#64) :=by change (B+36#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    exact load s9 _ .x25 1040#64 (frame+1040#64) (s.getMem (frame+1040#64)) _ rfl (show s9.getReg .x2+1040#64=frame+1040#64 by change s.getReg .x2+1040#64=_;rw [stack]) (Free.access frame free 1040 (by decide) (by decide)) rfl ip
  let s11:=(s10.setReg .x2 (frame+1120#64)).setPC (B+44#64)
  have h10 : Steps image s10 1 1 s11 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s10=some (.base (.ADDI .x2 .x2 1120#12)) :=
      (CodeAt.fetch_at hc 10 0x46010113#32 rfl s10 (by rfl)).trans rfl
    have ip : s10.pc+4=(B+44#64) :=by change (B+40#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.alu .x2 .add (.reg .x2) (.imm 1120)) rfl]
    change some ((s10.setReg .x2 (s.getReg .x2+1120#64)).setPC (s10.pc+4))=_
    rw [stack,ip]
  let s12:=(s11.setReg .x10 (s.getReg .x13)).setPC (B+48#64)
  have h11 : Steps image s11 1 1 s12 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s11=some (.base (.ADDI .x10 .x13 0#12)) :=
      (CodeAt.fetch_at hc 11 0x00068513#32 rfl s11 (by rfl)).trans rfl
    have ip : s11.pc+4=(B+48#64) :=by change (B+44#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.alu .x10 .add (.reg .x13) (.imm 0)) rfl]
    change some ((s11.setReg .x10 (s.getReg .x13+0#64)).setPC (s11.pc+4))=_
    rw [BitVec.add_zero,ip]
  let s13:=s12.setPC (s.getReg .x1 &&& 0xfffffffffffffffe#64)
  have h12 : Steps image s12 1 1 s13 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s12=some (.base (.JALR .x0 .x1 0#12)) :=
      (CodeAt.fetch_at hc 12 0x00008067#32 rfl s12 (by rfl)).trans rfl
    have ip : s12.pc+4=(B+52#64) :=by change (B+48#64)+4#64=_;rw [BitVec.add_assoc];rfl
    refine (Steps.step fetch ?_ (.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.jalr .x0 .x1 0) rfl]
    change some (s12.setPC ((s.getReg .x1+0#64) &&& 0xfffffffffffffffe#64))=_
    rw [BitVec.add_zero]
  exact ⟨s13,((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r hr=>by cases r <;> first | exact False.elim (hr (by decide)) | rfl,fun _=>rfl⟩


#print axioms push
#print axioms pop
end ShrincsGolfCandidate.Caps2833.PacketStack
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketRanges
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketContract
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem addr_nat (frame : Word) (range : frame.toNat+1120≤MEMORY_BYTES)
    (n : Nat) (bound : n≤1120) :
    (frame+BitVec.ofNat 64 n).toNat=frame.toNat+n :=by
  change _≤16777216 at range
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega

/-- All four-byte updates start within the 1024-byte limb buffer, whose ends are
    aligned to eight bytes. The separately stored register frame starts at 1040. -/
theorem subword (frame a x : Word) (al : frame.toNat%8=0)
    (low : frame.toNat+16≤a.toNat) (high : a.toNat<frame.toNat+1040)
    (ext : away x (frame.toNat+16) 1024) : x≠alignToDword a :=by
  intro eq
  have ab:=alignToDword_add_byteOffset a
  have modoff:=byteOffset_eq a
  have same:=congrArg BitVec.toNat eq
  rcases ext with h|h <;> omega

theorem writes_away (s : MachineState) (frame : Word) (qs : List Nat) (x : Word)
    (al : frame.toNat%8=0) (room : frame.toNat+1120≤MEMORY_BYTES)
    (inside : qs.length≤256) (outside : away x (frame.toNat+16) 1024) :
    (writes s (frame+12#64) qs).getMem x=s.getMem x :=by
  induction qs generalizing s with
  | nil=>rfl
  | cons q qs ih=>
    have h : qs.length+1≤256:=inside
    have d : (addr (frame+12#64) (qs.length+1)).toNat=frame.toNat+12+4*(qs.length+1) :=by
      have fr:=addr_nat frame room 12 (by decide)
      change (frame+12#64).toNat=frame.toNat+12 at fr
      rw [PacketMemory.addr_nat _ _ (by have size : frame.toNat+1120≤16777216:=room;omega),fr]
    rw [writes,ih _ (by omega)]
    exact getMem_setWord32_ne _ _ _ _ (subword frame _ x al (by omega) (by omega) outside)

theorem fill_away (s : MachineState) (frame p d x : Word) (n : Nat)
    (al : frame.toNat%8=0) (room : frame.toNat+1120≤MEMORY_BYTES)
    (lower : frame.toNat+16≤d.toNat) (upper : d.toNat+4*n≤frame.toNat+1040)
    (outside : away x (frame.toNat+16) 1024) :
    (PacketHigh.fillMem s p d n).getMem x=s.getMem x :=by
  induction n generalizing s p d with
  | zero=>rfl
  | succ n ih=>
    have size : frame.toNat+1120≤16777216:=room
    have fr : (d+4#64).toNat=d.toNat+4 :=by
      simp only [BitVec.toNat_add];change (d.toNat+4)%2^64=d.toNat+4;omega
    rw [PacketHigh.fillMem,ih _ _ _ (by omega) (by omega)]
    exact getMem_setWord32_ne _ _ _ _ (subword frame _ x al lower (by omega) outside)

theorem save_away (s : MachineState) (frame x : Word) (room : frame.toNat+1120≤MEMORY_BYTES)
    (outside : away x (frame.toNat+1040) 80) : (PacketStack.saved s frame).getMem x=s.getMem x :=by
  have ne (n : Nat) (lo : 1040≤n) (hi : n≤1112) : x≠frame+BitVec.ofNat 64 n :=by
    intro eq
    have exactAddr:=(congrArg BitVec.toNat eq).trans (addr_nat frame room n (by omega))
    rcases outside with h|h <;> omega
  simp only [PacketStack.saved,MachineState.getMem_setMem_ne
    (ne 1040 (by decide) (by decide)),MachineState.getMem_setMem_ne (ne 1048 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 1056 (by decide) (by decide)),MachineState.getMem_setMem_ne (ne 1064 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 1072 (by decide) (by decide)),MachineState.getMem_setMem_ne (ne 1080 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 1088 (by decide) (by decide)),MachineState.getMem_setMem_ne (ne 1096 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 1104 (by decide) (by decide)),MachineState.getMem_setMem_ne (ne 1112 (by decide) (by decide))]

#print axioms writes_away
#print axioms fill_away
end ShrincsGolfCandidate.Caps2833.PacketRanges
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSaved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketContract PacketStack
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem get8 (s : MachineState) (p : Word) : (saved s p).getMem (p+1112#64)=s.getReg .x8 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1112#64≠p+1104#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1096#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1088#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1080#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1072#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1064#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1112#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get9 (s : MachineState) (p : Word) : (saved s p).getMem (p+1104#64)=s.getReg .x9 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1104#64≠p+1096#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1088#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1080#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1072#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1064#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1104#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get18 (s : MachineState) (p : Word) : (saved s p).getMem (p+1096#64)=s.getReg .x18 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1096#64≠p+1088#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1096#64≠p+1080#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1096#64≠p+1072#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1096#64≠p+1064#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1096#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1096#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1096#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get19 (s : MachineState) (p : Word) : (saved s p).getMem (p+1088#64)=s.getReg .x19 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1088#64≠p+1080#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1088#64≠p+1072#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1088#64≠p+1064#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1088#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1088#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1088#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get20 (s : MachineState) (p : Word) : (saved s p).getMem (p+1080#64)=s.getReg .x20 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1080#64≠p+1072#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1080#64≠p+1064#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1080#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1080#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1080#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get21 (s : MachineState) (p : Word) : (saved s p).getMem (p+1072#64)=s.getReg .x21 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1072#64≠p+1064#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1072#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1072#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1072#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get22 (s : MachineState) (p : Word) : (saved s p).getMem (p+1064#64)=s.getReg .x22 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1064#64≠p+1056#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1064#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1064#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get23 (s : MachineState) (p : Word) : (saved s p).getMem (p+1056#64)=s.getReg .x23 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1056#64≠p+1048#64 by bv_omega),MachineState.getMem_setMem_ne (show p+1056#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get24 (s : MachineState) (p : Word) : (saved s p).getMem (p+1048#64)=s.getReg .x24 :=by
  simp only [saved,MachineState.getMem_setMem_ne (show p+1048#64≠p+1040#64 by bv_omega),MachineState.getMem_setMem_eq]
theorem get25 (s : MachineState) (p : Word) : (saved s p).getMem (p+1040#64)=s.getReg .x25 :=by
  simp only [saved,MachineState.getMem_setMem_eq]

/-- The expanded group fits below the saved callee words for every supported layout. -/
theorem separated (frame output : Word) (g n : Nat) (room : frame.toNat+1120≤MEMORY_BYTES)
    (below : output.toNat+24*g+8≤frame.toNat) (start : 1040≤n) (stop : n≤1112) :
  away (frame+BitVec.ofNat 64 n) output.toNat (24*g) ∧ away (frame+BitVec.ofNat 64 n) (frame.toNat+16) 1024 :=by
  have addr:=PacketRanges.addr_nat frame room n (by omega)
  exact ⟨Or.inr (by omega),Or.inr (by omega)⟩
#print axioms get8
#print axioms get25
end ShrincsGolfCandidate.Caps2833.PacketSaved
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketLayout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

def octet (chunks : Array Nat) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((chunks.getD (i/256) 0) >>> (8*(i%256)))

def natByte (w i : Nat) := BitVec.ofNat 8 (w >>> (8*i))

theorem static_byte (chunk v off n i : Nat) (inside : i<n)
    (value : (chunk >>> (8*off)) % 2^(8*n) = v) : natByte chunk (off+i) = natByte v i := by
  apply BitVec.eq_of_toNat_eq
  simp only [natByte,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  rw [←value,Nat.shiftRight_eq_div_pow]
  have fac : 2^(8*n)=2^(8*(n-i))*2^(8*i) := by rw [←pow_add];congr 1;omega
  have dvd : 2^8 ∣ 2^(8*(n-i)) := Nat.pow_dvd_pow _ (by omega)
  rw [fac,Nat.mod_mul_left_div_self _ (2^(8*i)) (2^(8*(n-i))),Nat.mod_mod_of_dvd _ dvd,
    Nat.div_div_eq_div_mul,←pow_add,Nat.mul_add]


end ShrincsGolfCandidate.Caps2833.PacketLayout
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketLayout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel
set_option maxHeartbeats 600000
set_option exponentiation.threshold 16384
theorem keygen_data_at (i : Nat) (hi : i < keygenData.length) : keygenData[i] = octet keygenDataChunks i := by
  simp only [keygenData_literal,sectionWords_getElem] <;> rfl

private theorem keygen_magic_chunk3 : keygenDataChunks.getD 3 0 = 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 := by decide +kernel
private theorem keygen_magic_val : magic = 0xe881b4dbb4d0cebd := by decide +kernel
theorem keygen_magic : ∀ i < 8, octet keygenDataChunks (800+i) = natByte magic i := by
  intro i hi
  unfold octet
  rw [show (800+i)/256=3 by omega,keygen_magic_chunk3,show (800+i)%256=32+i by omega,keygen_magic_val]
  exact static_byte 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 0xe881b4dbb4d0cebd 32 8 i hi (by decide +kernel)


private theorem keygen_limit512_chunk3 : keygenDataChunks.getD 3 0 = 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 := by decide +kernel
private theorem keygen_limit512_val : (limit 512) = 0x1dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7b := by decide +kernel
theorem keygen_limit512 : ∀ i < 56, octet keygenDataChunks (808+i) = natByte (limit 512) i := by
  intro i hi
  unfold octet
  rw [show (808+i)/256=3 by omega,keygen_limit512_chunk3,show (808+i)%256=40+i by omega,keygen_limit512_val]
  exact static_byte 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 0x1dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7b 40 56 i hi (by decide +kernel)


private theorem keygen_limit44_chunk3 : keygenDataChunks.getD 3 0 = 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 := by decide +kernel
private theorem keygen_limit44_val : (limit 44) = 0x3b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e := by decide +kernel
theorem keygen_limit44 : ∀ i < 48, octet keygenDataChunks (864+i) = natByte (limit 44) i := by
  intro i hi
  unfold octet
  rw [show (864+i)/256=3 by omega,keygen_limit44_chunk3,show (864+i)%256=96+i by omega,keygen_limit44_val]
  exact static_byte 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 0x3b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e 96 48 i hi (by decide +kernel)


private theorem keygen_limit296_chunk3 : keygenDataChunks.getD 3 0 = 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 := by decide +kernel
private theorem keygen_limit296_val : (limit 296) = 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd21778 := by decide +kernel
theorem keygen_limit296 : ∀ i < 48, octet keygenDataChunks (912+i) = natByte (limit 296) i := by
  intro i hi
  unfold octet
  rw [show (912+i)/256=3 by omega,keygen_limit296_chunk3,show (912+i)%256=144+i by omega,keygen_limit296_val]
  exact static_byte 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd217780000003b49789d36baaa5e97a3a49219f8131467fd340b0d31ad12118faceb7de3937eb65afa2c7b154753f94e4bb29e01dcf170b265e6f4eab97ebe00b0422aa761293409b78f388431e8a32070a3318bf2f0fec277286bac43188c266008e1178678e5b5ed9a7be881b4dbb4d0cebd0000000000000000000000000000004100000041000000410000004100000041 0x76ee0cd134437433f8e6bb04e65b2cc8be3320988d0cebe07159e19a669dfd28e0f0d54db26133b4f26f48196fd21778 144 48 i hi (by decide +kernel)

end ShrincsGolfCandidate.Caps2833.PacketLayout
end
