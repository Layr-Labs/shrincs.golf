import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireTransfer
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireOffsets
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltWire
namespace ShrincsGolfCandidate.Sparse2928.SignWireReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon SignWireCopy
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
abbrev base : Nat := 0xfff270
abbrev wrapperSP : Word := 0xffe160
def init := pin (pin SymState.init .x2 wrapperSP) .x8 80
shrincs_block beginCopy := pathRun {} Images.signImage 0x2e4c 12 0x2e0c init
def entry := pin (pin SymState.init .x1 0x2e24) .x2 wrapperSP
shrincs_block ret := pathRun {} Images.signImage 0x20c4 10 0x2e64 entry
/- The return to the entry code now runs an appended stub before halting: it stores the last two
   bytes of the internal wire (bytes 2926 and 2927) in the two zero bytes above the 112-bit nonce
   (bytes 14 and 15), so that the first 2,926 bytes of the buffer are the transmitted signature. -/
shrincs_block halt := pathRun {} Images.signImage 0 16 0x1010 (pin SymState.init .x10 1)
shrincs_block jump := pathRun {} Images.signImage 0x1010 1 0x20c4 (pin SymState.init .x1 0x1010)
def GoodEnd (t : MachineState) (sig : Wire.Signature) : Prop :=
  fetch Images.signImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=0 ∧
    readBuffer t 80 2926=Wire.compact sig

private theorem mix_low (x v : Word) (j : Nat) (hj : j < 6) :
    (((x <<< 16) >>> 16) ||| ((v >>> 48) <<< 48)).extractLsb' (8*j) 8=x.extractLsb' (8*j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  have a : 16+(8*j+k)<64 := by omega
  have b : ¬16+(8*j+k)<16 := by omega
  have c : 16+(8*j+k)-16=8*j+k := by omega
  have d : 8*j+k<48 := by omega
  have e : 8*j+k<64 := by omega
  simp [hk,a,b,c,d,e]

private theorem mix_high (x v : Word) (j : Nat) (lo : 6≤j) (hj : j < 8) :
    (((x <<< 16) >>> 16) ||| ((v >>> 48) <<< 48)).extractLsb' (8*j) 8=v.extractLsb' (8*j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  have a : ¬16+(8*j+k)<64 := by omega
  have d : ¬8*j+k<48 := by omega
  have e : 8*j+k<64 := by omega
  have f : 48+(8*j+k-48)=8*j+k := by omega
  simp [hk,a,d,e,f]

/-- After the final stub the first 2,926 bytes of the buffer are the transmitted form of the
    2,928-byte internal wire that was in the buffer before it. -/
theorem compacted (y : MachineState) :
    readBuffer (halt.res.toState y) 80 2926=Wire.compact (readBuffer y 80 2928) := by
  let t:=halt.res.toState y
  have mem (a : Word) : t.getMem a=if a=88 then
      ((y.getMem 88 <<< 16) >>> 16) ||| ((y.getMem 3000 >>> 48) <<< 48) else y.getMem a := rfl
  apply SignCommon.buffer_ext
  intro i hi
  rw [SignCommon.readBuffer_byte _ _ _ _ hi,Wire.compact_byte _ _ hi]
  have split : 80+i=(80+8*(i/8))+i%8 := by omega
  have al : (80+8*(i/8))%8=0 := by omega
  have jlt : i%8<8 := Nat.mod_lt _ (by decide)
  rw [split,SignCommon.getByte_at_word t _ _ al jlt (by omega),mem]
  by_cases top : 14 ≤ i ∧ i < 16
  · rw [if_pos top,SignCommon.readBuffer_byte y 80 2928 (i+2912) (by omega)]
    have s2 : 80+(i+2912)=3000+i%8 := by omega
    have q : 80+8*(i/8)=88 := by omega
    rw [s2,SignCommon.getByte_at_word y 3000 _ (by decide) jlt (by decide),q,
      if_pos (show BitVec.ofNat 64 88=(88 : Word) from rfl)]
    exact mix_high _ _ _ (by omega) jlt
  · rw [if_neg top,SignCommon.readBuffer_byte y 80 2928 i (by omega),split,
      SignCommon.getByte_at_word y _ _ al jlt (by omega)]
    by_cases mid : 8 ≤ i ∧ i < 14
    · have q : 80+8*(i/8)=88 := by omega
      rw [q,if_pos (show BitVec.ofNat 64 88=(88 : Word) from rfl)]
      exact mix_low _ _ _ (by omega)
    · have ne : BitVec.ofNat 64 (80+8*(i/8))≠BitVec.ofNat 64 88 := ofNat64_ne (by omega) (by decide) (by omega)
      rw [if_neg (show ¬BitVec.ofNat 64 (80+8*(i/8))=(88 : Word) from ne)]

theorem run (s : MachineState) (sig : Wire.Signature) (pc:s.pc=0x2e0c)
    (sp:s.getReg .x2=wrapperSP) (out:s.getReg .x8=80) (ra:s.getMem 0xfffde8=0x1010)
    (result:readBuffer s base 2928=sig) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤17600 ∧ c≤17600 ∧ GoodEnd t sig := by
  let v:=beginCopy.res.toState s
  have a:=path_steps beginCopy (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) sp) out)
  have same: v.mem=s.mem:=rfl
  obtain ⟨z,b,pcz,cp⟩:=full v base 80 2928 (by decide) (by decide) (Or.inr (by decide)) ⟨rfl,rfl,rfl,rfl⟩
  have regs:z.getReg .x1=0x2e24:=cp.regs _ (by decide)
  have stack:z.getReg .x2=wrapperSP:=cp.regs _ (by decide)
  have saved:z.getMem 0xfffde8=0x1010 := (cp.other_word 0xfffde8 (by decide) (by decide) (Or.inr (by decide))).trans ra
  let u:=ret.res.toState z
  have c:=path_steps ret (s:=z) trivial (pin_entry (pin_entry (init_entry z pcz) regs) stack)
  have retPC : u.pc=0x20c4:=rfl
  have r : u.getReg .x1=0x1010:=saved
  have d:=path_steps jump (s:=u) trivial (pin_entry (init_entry u retPC) r)
  let y:=jump.res.toState u
  have e:=path_steps halt (s:=y) trivial (pin_entry (init_entry y rfl) rfl)
  let t:=halt.res.toState y
  have b' : readBuffer y 80 2928 = readBuffer z 80 2928 := rfl
  have start : readBuffer v base 2928 = readBuffer s base 2928 := rfl
  exact ⟨_,_,t,((((a.trans b).trans c).trans d).trans e),by decide +kernel,by decide +kernel,
    path_ecall halt trivial rfl,rfl,rfl,
    (compacted y).trans (congrArg Wire.compact (b'.trans ((cp.buffer (by decide)).trans (start.trans result))))⟩
end ShrincsGolfCandidate.Sparse2928.SignWireReturn
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireReturn.run
