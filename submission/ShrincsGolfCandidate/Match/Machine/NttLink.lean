import ShrincsGolfCandidate.Match.Machine.NttLoaded
import ShrincsGolfCandidate.Match.Machine.Rod
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.NttBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeField Survive
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
def packed (entry back : BitVec 32) (im : Image) (suffix : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver back),suffix⟩
variable {entry back : BitVec 32} {dst : Word} {im : Image} {suffix : List Byte}
theorem packed_code {pc : Word} {ws : List (BitVec 32)} (h : CodeAt im pc ws)
    (start : 0x1004 ≤ pc.toNat) : CodeAt (packed entry back im suffix) pc ws := by
  obtain ⟨l,al,end',p⟩ := h
  refine ⟨l,al,end',?_⟩
  let j := (pc.toNat-0x1000)/4
  have e : (pc.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: (im.code.drop 1 ++ driver back)).drop _
  rw [e,List.drop_succ_cons,List.drop_append,List.drop_drop,
    show 1+(j-1) = (pc.toNat-0x1000)/4 by unfold j; omega]
  exact p.trans (List.prefix_append _ _)
theorem packed_length (n : Nat) (hn : 0 < n) (len : im.code.length = n) :
    (packed entry back im suffix).code.length = n+136 := by
  simp only [packed,List.length_cons,List.length_append,List.length_drop,len,driver_length]
  omega
theorem packed_links (n : Nat) (hn : 0 < n) (len : im.code.length = n)
    (fit : 4096+4*(n+136) < 2^64) :
    CodeAt (packed entry back im suffix) 0x1000 [entry] ∧
    CodeAt (packed entry back im suffix) (W (4096+4*n)) (driver back) := by
  have body : (entry :: im.code.drop 1).length = n := by
    rw [List.length_cons,List.length_drop,len]
    omega
  constructor
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ driver back)
    · rfl
    · rfl
    · change 4096+4*(0+1)<2^64
      decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=[])
    · simp only [packed,List.append_nil,List.cons_append]
    · rw [body,W,bv_ofNat_toNat_of_lt (by omega)]
    · rw [body,driver_length]
      omega
structure Jumps (entry back : BitVec 32) (n : Nat) (dst : Word) : Prop where
  front : ∃ d, decodeInstruction entry = some (.base (.JAL .x0 d)) ∧
    0x1000#64+signExtend21 d = W (4096+4*n)
  rear : ∃ d, decodeInstruction back = some (.base (.JAL .x0 d)) ∧
    W (4096+4*n)+232#64+signExtend21 d = dst
theorem kg_jumps : Jumps 0x0150106f#32 0xae1fe06f#32 1541 0x13dc#64 :=
  ⟨⟨6164#21,rfl,rfl⟩,⟨2091744#21,rfl,rfl⟩⟩
theorem sg_jumps : Jumps 0x0110606f#32 0xae5f906f#32 6660 0x13dc#64 :=
  ⟨⟨26640#21,rfl,rfl⟩,⟨2071268#21,rfl,rfl⟩⟩
private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)
abbrev bootSteps := 13300001
abbrev bootCycles := 13300004
theorem boot {n a : Nat} {s : MachineState}
    (jumps : Jumps entry back n dst) (hn : 0 < n) (len : im.code.length = n)
    (fit : 4096+4*(n+136) < 2^64)
    (hp : s.pc = 0x1000#64) (hr : s.getReg .x2 = W (a+74624))
    (ha : a%8 = 0) (hb : a+74624+suffix.length ≤ MEMORY_BYTES)
    (pad : s.getMem (W (a+74616)) = 0#64) (ss : DataAt suffix (a+74624) s) :
    ∃ t steps cost, Steps (packed entry back im suffix) s steps cost t ∧
      steps ≤ bootSteps ∧ cost ≤ bootCycles ∧
      t.pc = dst ∧ t.getReg .x2 = W a ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ suffix) a t ∧
      MemEqOutside [(a,a+74616)] s t := by
  obtain ⟨hf,hc⟩ := packed_links (entry:=entry) (back:=back) (suffix:=suffix) n hn len fit
  obtain ⟨d,dec,rel⟩ := jumps.front
  let u := s.setPC (W (4096+4*n))
  have su : Steps (packed entry back im suffix) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp,rel])
  obtain ⟨v,i,c,uv,hi,hc',vp,vr,vd,vm⟩ :=
    install (s:=u) (a:=a) (suffix:=suffix) hc jumps.rear rfl hr ha hb pad ss
  exact ⟨v,_,_,su.trans uv,by unfold bootSteps;omega,by unfold bootCycles;omega,
    vp,vr,vd,fun q h => vm q h⟩
end ShrincsGolfCandidate.S2769.Machine.NttBoot
