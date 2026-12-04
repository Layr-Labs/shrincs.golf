import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyStart
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme OracleComp OracleSpec
open Images (ADDR_HBUF ADDR_DIG)
open WidthImages
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

private def vrBlkHMsg0 : List (BitVec 32) := [0x00001337#32, 0x000012b7#32, 0x35028293#32, 0x0002b383#32, 0x02039393#32, 0x0033e393#32, 0x00733023#32, 0x05003383#32, 0x05803e03#32, 0x00733423#32, 0x01c33823#32, 0x03003383#32, 0x00733c23#32, 0x03803383#32, 0x02733023#32, 0x04003383#32, 0x02733423#32, 0x04803383#32, 0x02733823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x24060613#32]
shrincs_block vrSymHMsg0      := symRun {} vrBlkHMsg0      0x1000#64 32
private theorem vrIndepHMsg0      : allPcIndep vrBlkHMsg0      = true := rfl
private theorem vrPresHMsg0      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] vrSymHMsg0.res.st.regs = true := rfl
private theorem pack_wireHMsg_w0 (ctrFts : BitVec 26) :
    ((ctrFts.zeroExtend 64 <<< 32) ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctrFts.toNat % 2 ^ 32) * 2 ^ 32) := by
  have hlt26 : ctrFts.toNat < 2 ^ 26 := ctrFts.isLt
  have hlt32 : ctrFts.toNat < 2 ^ 32 := lt_trans hlt26 (by decide)
  have hze : ctrFts.zeroExtend 64 = BitVec.ofNat 64 ctrFts.toNat := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 ctrFts).toNat = (BitVec.ofNat 64 ctrFts.toNat).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hmul : ctrFts.toNat * 2 ^ 32 < 2 ^ 64 := by
    calc ctrFts.toNat * 2 ^ 32 ≤ (2 ^ 26 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hlt26)
      _ < 2 ^ 64 := by norm_num
  rw [hze, BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
  rw [bv_or_shift_eq_add (by decide : 3 < 2 ^ 32) (by decide) hmul, Nat.mod_eq_of_lt hlt32]
  unfold TAG_H_MSG; rfl

private theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide


def DigValid (mAns : BitVec 256) (s : MachineState) : Prop :=
  ∀ k<4, s.getMem (ADDR_DIG + BitVec.ofNat 64 (8*k))=mAns.extractLsb' (64*k) 64

structure Ready (msg : Message) (p : ParsedSig) (s : MachineState) : Prop where
  pc : s.pc=0x100c
  f : s.getMem 4944=p.ctrFts.zeroExtend 64
  r : ∀ i<2, s.getMem (BitVec.ofNat 64 (80+8*i))=p.r.extractLsb' (64*i) 64
  message : ∀ i<4, s.getMem (BitVec.ofNat 64 (48+8*i))=msg.extractLsb' (64*i) 64

def Post (s t : MachineState) (ans : BitVec 256) (c : ExecCost) : Prop :=
  t.pc=0x1074 ∧ t.getReg .x2=s.getReg .x2 ∧ DigValid ans t ∧
  MemEqOutside [(0x1000,0x1040),(0x1240,0x1260)] s t ∧ c.cycles=25+ORACLE_QUERY_RISCV_CYCLES

theorem run (msg : Message) (p : ParsedSig) (s3 : MachineState) (args : Ready msg p s3) :
    SimRun verifyImage s3 (qQuery (wireHMsg p.ctrFts.toNat p.r msg)) 26 (Post s3) := by
  have hpc3' : s3.pc=0x1000#64 + BitVec.ofNat 64 (4*3) := args.pc
  have hsubHM0 : CodeAt verifyImage (0x1000#64+BitVec.ofNat 64 (4*3)) vrBlkHMsg0 :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hstHM0 : Steps verifyImage s3 25 25 _ := symRun_reloc vrSymHMsg0 vrIndepHMsg0 hsubHM0 s3 hpc3' trivial
  set s4 := vrSymHMsg0.res.st.toState s3
    (vrSymHMsg0.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 3) - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s3 s4 :=
    SymState.regsPreserved vrPresHMsg0 s3 _
  have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
    simp only [s4, SymState.toState_pc, vrSymHMsg0.res, E.eval]; decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [s4, vrSymHMsg0.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcallHM : fetch verifyImage s4 = some (.base .ECALL) := by
    change fetch verifyImage (initialMachine.setPC s4.pc) = _
    rw [hpc4]
    rfl
  have hvalidHM : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hctrW : s3.getMem 4944#64 = p.ctrFts.zeroExtend 64 := args.f
  have hqueryHM : hashInput s4 = wireHMsg p.ctrFts.toNat p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hctrW, hsh32, ↓reduceIte]
      exact pack_wireHMsg_w0 p.ctrFts
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact args.r 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact args.r 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact args.message 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact args.message 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact args.message 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact args.message 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]

  refine (SimRun.steps_then hstHM0 (SimRun.of_hash hfEcallHM hs4_5 hvalidHM hqueryHM)).conseq
    (m₂ := 26) (by decide) ?_
  rintro t ans c ⟨d, ⟨rfl, rfl⟩, _, rfl⟩ _
  refine ⟨?_,?_,?_,?_,rfl⟩
  · rw [writeHash_pc,hpc4]; decide
  · rw [writeHash_getReg,hregs4 .x2 (by decide)]
  · have hw := writeHash_getMem_words s4 ans
    rw [hs4_12] at hw
    intro k hk
    interval_cases k
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2
  · intro a ha
    rw [writeHash_memEqOutside_dig s4 ans hs4_12 a (fun r hr => ha r (List.mem_cons_of_mem _ hr))]
    exact hm4 a (fun r hr => ha r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; exact List.mem_cons.mpr (Or.inl hr)))

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHash
