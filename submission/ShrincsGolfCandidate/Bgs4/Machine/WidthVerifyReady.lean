import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyArgs
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.WidthFit
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyReady
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme Codebook WidthVerifyPublic WidthVerifyArgs WidthVerifyStart
open WidthVerifyInterface TablesAndCtrs CodebookHelpers
open private tailBit from ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyPublic
local instance : NeZero D_LAYERS := ⟨by decide⟩
open private parts from ShrincsGolfCandidate.Bgs4.WidthFit
open private decode_spec from ShrincsGolfCandidate.Bgs4.WidthCounter
open private htParams_of_memEqOutside ccap_of_memEqOutside from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 30000

private theorem raw_decoded (v : BitVec 113) :
    WidthCounter.raw (WidthCounter.longTail (WidthCounter.decoded v))=WidthCounter.decoded v := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := WidthCounter.compact.symm.surjective v
  let h := CompactColex.decode r.toNat
  have hf := (decode_spec r).1
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤13 at hf
  have _ := f.isLt;have _ := a.isLt;have _ := b.isLt; have _ := c.isLt; have _ := d.isLt
  simp only [WidthCounter.decoded,WidthCounter.raw,WidthCounter.longTail,Equiv.apply_symm_apply]
  change ((BitVec.ofNat 26 f.toNat).toNat,(BitVec.ofNat 23 (524288*h.h0+a.toNat)).toNat,
      (BitVec.ofNat 23 (524288*h.h1+b.toNat)).toNat,(BitVec.ofNat 24 (524288*h.h2+c.toNat)).toNat,
      (BitVec.ofNat 24 (1048576*h.h3+d.toNat)).toNat)=_
  simp (disch:=omega) only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  rfl

private theorem selectCounter (p : ParsedSig) (u : WidthCounter.Five)
    (hu : u=(p.ctrFts.toNat,(p.ctrsHt 0).toNat,(p.ctrsHt 1).toNat,(p.ctrsHt 2).toNat,(p.ctrsHt 3).toNat))
    (i : Fin D_LAYERS) : WidthInit.ctr u i=(p.ctrsHt i).toNat := by
  subst u
  have iv : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by have h : i.val<4 := i.isLt;omega
  rcases iv with e|e|e|e
  · obtain rfl : i=0 := Fin.ext e;rfl
  · obtain rfl : i=1 := Fin.ext e;rfl
  · obtain rfl : i=2 := Fin.ext e;rfl
  · obtain rfl : i=3 := Fin.ext e;rfl

private theorem dec_tail (sig : WidthWire.Short) :
    WidthCounter.decoded (WidthWire.short sig).2.2=WidthCounter.raw (WidthWire.long (WidthWire.expand [] sig)).2.2 := by
  have eqn : (WidthWire.long (WidthWire.expand [] sig)).2.2=WidthCounter.longTail (WidthCounter.decoded (WidthWire.short sig).2.2) := by
    exact congrArg (fun t : WidthWire.Prefix × BitVec 184 × BitVec 120=>t.2.2) (WidthWire.long.apply_symm_apply _)
  exact (raw_decoded _).symm.trans (congrArg WidthCounter.raw eqn.symm)

private theorem ctrs_view (sig : WidthWire.Short) (i : Fin D_LAYERS) :
    WidthInit.ctr (WidthCounter.decoded (WidthWire.short sig).2.2) i=((WidthPublic.parsed [] sig).ctrsHt i).toNat :=
  selectCounter (WidthPublic.parsed [] sig) _ ((dec_tail sig).trans (parts (WidthWire.expand [] sig))) i

private theorem tables {s₀ s} (h : WidthVerifySetup.Setup s₀ s) :
    HtParamsTableAt (good s) ∧ CCapTableAt (good s) ∧ BgsDpTableAt (good s) := by
  let ranges : List (Nat × Nat) := [(3040,3064),(4944,4984),(131072,131112)]
  have hm : MemEqOutside ranges s (good s) := by
    intro a ha
    apply good_mem
    intro mem
    have nm := List.mem_map_of_mem (f:=BitVec.toNat) mem
    change a.toNat∈([3040,3048,3056,4944,4952,4960,4968,4976,131072,131080,131088,131096,131104] : List Nat) at nm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at nm
    have one := ha (3040,3064) (by simp [ranges])
    have two := ha (4944,4984) (by simp [ranges])
    have three := ha (131072,131112) (by simp [ranges])
    dsimp at one two three;omega
  have al : ∀ r∈ranges, r.1%8=0 ∧ r.2%8=0 := by decide
  refine ⟨htParams_of_memEqOutside h.ht hm (by decide),ccap_of_memEqOutside h.ccap hm al (by decide),?_⟩
  intro m mlt n nlt
  have nv : n≤11 := nlt
  rw [hm.getHalfword al]
  · exact h.dpTable m mlt n nlt
  · have bn : (Images.ADDR_DP+BitVec.ofNat 64 (32*m+2*n)).toNat=5120+32*m+2*n := by
      change (BitVec.ofNat 64 5120+BitVec.ofNat 64 _).toNat=_
      rw [bv_ofNat_add,BitVec.toNat_ofNat];omega
    intro r hr
    simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> rw [bn] <;> dsimp <;> omega

private theorem byteBit (s : MachineState) (base j : Nat) (al : base%8=0) (bound : base+j<2^64) :
    (s.getByte (BitVec.ofNat 64 (base+j/8))).getLsbD (j%8)=WidthEmit.atBit s.getMem base j := by
  have a : alignToDword (BitVec.ofNat 64 (base+j/8))=BitVec.ofNat 64 (base+8*(j/64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have o : byteOffset (BitVec.ofNat 64 (base+j/8))=j/8%8 := by
    rw [byteOffset_eq,BitVec.toNat_ofNat];omega
  rw [MachineState.getByte,a,o,extractByte_getLsbD]
  simp only [decide_eq_true (Nat.mod_lt j (by decide : 0<8)),Bool.true_and,WidthEmit.atBit]
  congr 1;omega

private theorem saved {sig s} (hs : SigBytes s sig) : WidthEmit.Packed (good s).getMem (WidthWire.short sig).2.1 := by
  intro j hj
  rw [←byteBit _ _ _ (by decide) (by omega)]
  have b := WidthInit.output_saved (input s) (j/8) (by omega)
  have t : (good s).getByte (BitVec.ofNat 64 (0x20000+j/8))=
      s.getByte (BitVec.ofNat 64 (3040+j/8)) := by simpa only [MachineState.getByte,good_output,pre_mem] using b
  rw [t,show 3040+j/8=80+(2960+j/8) by omega,hs _ (by omega)]
  rw [BitVec.getLsbD_extractLsb',decide_eq_true (Nat.mod_lt j (by decide : 0<8)),Bool.true_and]
  rw [show 8*(2960+j/8)+j%8=23680+j by omega,←tailBit sig j (by omega),BitVec.getLsbD_append]
  simp only [if_pos hj]

theorem view (msg : Message) (pk : PublicKey) (sig : WidthWire.Short) (s : MachineState)
    (small : WidthCounter.rankField (WidthWire.short sig).2.2<1820)
    (setup : WidthVerifySetup.Setup (initialState WidthImages.submission .verify (msg,pk,sig)) s) (bytes : SigBytes s sig) :
    HtInputs sig pk [] (good s) ∧ CCapTableAt (good s) ∧ BgsDpTableAt (good s) := by
  obtain ⟨ht,cc,dp⟩:=tables setup
  refine ⟨⟨small,?_,?_,ht,?_,saved bytes,?_,?_⟩,cc,dp⟩
  · intro i hi
    rw [good_bytes _ _ (by omega),setup.inputs _ (by rw [BitVec.toNat_ofNat];omega)]
    exact initialState_verify_pk msg pk sig i hi
  · intro j i hi
    have hj : j.val<184:=j.isLt
    have addr : 96+16*j.val+8*i=80+8*(2+2*j.val+i) := by omega
    rw [good_bytes _ _ (by omega),addr,sig_word sig s bytes _ (by omega),prefix_word _ _ (by omega)]
    congr 1;omega
  · intro j
    have hq:=public_load sig s bytes 2
    have hr:=public_load sig s bytes 3
    change s.getMem 3056=(WidthInit.wireWords _ _ _).extractLsb' 128 64 at hq
    change s.getMem 3064=(WidthInit.wireWords _ _ _).extractLsb' 192 64 at hr
    have eqn:=WidthInit.actual_ht (input s) (WidthWire.short sig).2.2 (WidthWire.short sig).2.1
      ((s.getMem 3064).extractLsb' 40 24) (by rw [pre_mem];exact hq) (by rw [pre_mem];exact hr) j
    rw [good_output,←ctrs_view]
    have addr : BitVec.ofNat 64 (4944+8*(j.val+1))=4952+BitVec.ofNat 64 (8*j.val) := by
      rw [show (4952 : Word)=BitVec.ofNat 64 4952 by rfl,bv_ofNat_add];congr 1;omega
    rwa [addr]
  · change (((((good s).getMem 131104).extractLsb' 0 32).zeroExtend 64).toNat)=0
    rw [good_output,WidthInit.output_cursor];rfl
  · intro j hj
    rw [←byteBit _ _ _ (by decide) (by omega)]
    have eqn:= WidthInit.output_clear (input s) (j/8) (by omega)
    have t : (good s).getByte (BitVec.ofNat 64 (3040+j/8))=0 := by
      simpa only [MachineState.getByte,good_output] using eqn
    rw [t];simp [WidthBits.scatter]
#print axioms view
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyReady
