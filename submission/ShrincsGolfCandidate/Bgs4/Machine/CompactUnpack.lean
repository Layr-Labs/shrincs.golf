import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackCorrect
import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackRegs
import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackFields

namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base CompactBlocks Images TablesAndCtrs
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem initLo (s : MachineState) : (vr0.res.toState s).getReg .x10 = vLo s := rfl
private theorem initHi (s : MachineState) : (vr0.res.toState s).getReg .x11 = vHi s := rfl
private theorem initRank (s : MachineState) : (vr0.res.toState s).getReg .x12 =
    (((vHi s >>> 37) <<< 53) >>> 53) := rfl
private theorem initBar (s : MachineState) : (vr0.res.toState s).getReg .x13=3 := rfl
private theorem initAmount (s : MachineState) : (vr0.res.toState s).getReg .x30=0 := rfl
private theorem initAcc (s : MachineState) : (vr0.res.toState s).getReg .x5=0 := rfl

private theorem store (s : MachineState) (i : Fin 5) :
    (vr4.res.toState s).getMem (ADDR_CTRS+BitVec.ofNat 64 (8*i.val)) =
      counterWord i (s.getReg .x10) (s.getReg .x11) (s.getReg .x5) := by
  fin_cases i <;> rfl

private theorem frame (s : MachineState) : MemEqOutside unpackCtrsMem s (vr4.res.toState s) := by
  intro a avoid
  have outside : a.toNat<0x1350 ∨ 0x1378≤a.toNat := avoid (0x1350,0x1378) (by decide)
  apply Result.toState_getMem_frame
  intro kv hk eq
  have ha : kv.1 ∈ vr4.res.st.mem.map Prod.fst := List.mem_map_of_mem hk
  change kv.1 ∈ [⟨none,0x1370⟩,⟨none,0x1368⟩,⟨none,0x1360⟩,⟨none,0x1358⟩,⟨none,0x1350⟩] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ha|ha|ha|ha|ha <;> rw [eq,ha] at outside
  · exact (show ¬((0x1370#64).toNat<0x1350 ∨ 0x1378≤(0x1370#64).toNat) by decide) outside
  · exact (show ¬((0x1368#64).toNat<0x1350 ∨ 0x1378≤(0x1368#64).toNat) by decide) outside
  · exact (show ¬((0x1360#64).toNat<0x1350 ∨ 0x1378≤(0x1360#64).toNat) by decide) outside
  · exact (show ¬((0x1358#64).toNat<0x1350 ∨ 0x1378≤(0x1358#64).toNat) by decide) outside
  · exact (show ¬((0x1350#64).toNat<0x1350 ∨ 0x1378≤(0x1350#64).toNat) by decide) outside

theorem unpackCtrs_spec : CompactContracts.Unpack := by
  intro v s pc bytes
  let s0 := vr0.res.toState s
  let s1 := vr1.res.toState s0
  let s2 := vr2.res.toState s1
  let s3 := vr3.res.toState s2
  let final := vr4.res.toState s3
  let input := (vRank v).zeroExtend 64
  have inputOk : s0.getReg .x12=input := (initRank s).trans (rank_load v s bytes)
  have q4 : s1.getReg .x12 = step4 input := by
    rw [vr1_x12,inputOk,initAmount]; rfl
  have b4 : s1.getReg .x14 = bar4 input 3 := by
    rw [vr1_x14,inputOk,initBar]
  have q3 : s2.getReg .x12 = step3 (step4 input) := by
    rw [vr2_x12,q4,vr1_x30]; rfl
  have b3 : s2.getReg .x14 = bar3 (step4 input) 2 := by
    rw [vr2_x14,q4,vr1_x13]
  have acc : s2.getReg .x5 = 0#64 ||| ((bar4 input 3-bar3 (step4 input) 2+18446744073709551615) <<< 12) := by
    rw [vr2_x5,vr1_x5,initAcc,b4,q4,vr1_x13]
    exact congrArg (fun x : Word => x ||| _) (show (0:Word) = 0#64 by rfl)
  have nibbles : s3.getReg .x5 = hPacked v := by
    calc
      _ = gaps input := by
        rw [vr3_x5,acc,b3,q3,vr2_x13,vr2_x30]; rfl
      _ = hPacked v := gaps_decode (vRank v)
  have lo : s3.getReg .x10=vLo s := (vr3_keep_x10 s2).trans ((vr2_keep_x10 s1).trans ((vr1_keep_x10 s0).trans (initLo s)))
  have hi : s3.getReg .x11=vHi s := (vr3_keep_x11 s2).trans ((vr2_keep_x11 s1).trans ((vr1_keep_x11 s0).trans (initHi s)))
  have read (i : Fin 5) : final.getMem (ADDR_CTRS+BitVec.ofNat 64 (8*i.val)) = BitVec.ofNat 64 (counterAt (CompactWire.decoded v) i) := by
    rw [store,lo,hi,nibbles]; exact counter_spec v s bytes i
  have path := ((((vr0_steps s pc (vr0_valid s)).trans (vr1_steps s0 (vr0_pc s) (vr1_valid s0))).trans
    (vr2_steps s1 (vr1_pc s0) (vr2_valid s1))).trans (vr3_steps s2 (vr2_pc s1) (vr3_valid s2))).trans
    (vr4_steps s3 (vr3_pc s2) (vr4_valid s3))
  refine ⟨final,path,vr4_pc s3,?_,read 0,read 1,read 2,read 3,read 4,?_⟩
  · exact (vr4_keep_x2 s3).trans ((vr3_keep_x2 s2).trans ((vr2_keep_x2 s1).trans ((vr1_keep_x2 s0).trans (vr0_keep_x2 s))))
  · intro a ha
    exact (frame s3 a ha).trans ((vr3_mem s2 a).trans ((vr2_mem s1 a).trans ((vr1_mem s0 a).trans (vr0_mem s a))))

end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactCodec.unpackCtrs_spec
