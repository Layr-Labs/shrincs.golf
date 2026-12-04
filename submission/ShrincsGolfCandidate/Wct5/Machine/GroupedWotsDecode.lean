import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
namespace ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Wire Scheme Codebook
open Images Rv Helpers CodebookHelpers GroupedVerifyRetry

/-- Decode the digest written by HASH. The public inputs and all 64 bytes of the
    assembled hash frame lie below the digest output and decoder working memory. -/
theorem after_answer {s : MachineState} {l tree leaf i : Nat} {cur : Node}
    (st : HashState s l tree leaf i cur) (ans : BitVec 256) :
    ∃ t k c, Steps verifyImage (writeHash s ans) k c t ∧ k ≤ 142 ∧ c ≤ 262 ∧
      RegsPreserved clobbered s t ∧ (∀ a : Word, a.toNat < 0x1040 → t.getMem a = s.getMem a) ∧
      match decodeWots l ans with
      | none => t.pc = 0x1afc#64
      | some d => t.pc = 0x1288#64 ∧ ∀ j : Fin 21, j.val < htL l → (t.getByte (ADDR_DIGITS+BitVec.ofNat 64 j.val)).toNat = (d j).val := by
  let written := writeHash s ans
  have rpc : written.pc = 0x1280#64 := by rw [show written.pc=s.pc+4#64 from writeHash_pc .., st.pc]; decide
  have jal : fetch verifyImage written = some (.base (.JAL .x1 0x6d0#21)) := by
    unfold fetch; rw [rpc]; rfl
  let entry := (written.setReg .x1 (written.pc+4#64)).setPC (written.pc+signExtend21 0x6d0#21)
  have atDecoder : entry.pc = VR_PC_vdecode_wots_l := by change written.pc+signExtend21 0x6d0#21 = _; rw [rpc]; decide
  have ret : entry.getReg .x1 = 0x1284#64 := by
    dsimp only [entry]; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),rpc]; decide
  have out := writeHash_getMem_words s ans
  rw [st.dest] at out
  obtain ⟨k,c,u,hk,hc,steps,pc,post,regs,mem⟩ := decodeWotsL_verify_spec l st.layer_lt ans entry atDecoder
    (by dsimp only [entry, written]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),writeHash_getReg]; exact st.layer)
    (by simpa only [entry, MachineState.getMem_setPC, MachineState.getMem_setReg, written] using out.1)
    (by simpa only [entry, MachineState.getMem_setPC, MachineState.getMem_setReg, written] using out.2.1)
  have pcU : u.pc=0x1284#64 := by rw [pc,ret]; decide
  let t := wotsPostState u
  have poststep : Steps verifyImage u 1 1 t := wotsPostSteps u pcU
  have jump : Steps verifyImage written 1 1 entry := Steps.of_jal_ra jal
  refine ⟨t,1+k+1,1+c+1,(jump.trans steps).trans poststep,by omega,by omega,?_,?_,?_⟩
  · have r1 : RegsPreserved [.x1] written entry :=
      (setReg_regsPreserved (by decide) _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r2 : RegsPreserved clobbered s entry :=
      (writeHash_regsPreserved [] s ans).trans r1 (by decide) (by decide)
    have r3 : RegsPreserved clobbered s u := r2.trans regs (fun _ h => h) (by decide)
    exact r3.trans (SymState.regsPreserved (clob := []) (st := wotsPostSym.res.st) rfl u _)
      (fun _ h => h) (by decide)
  · intro a ha
    have clean : u.getMem a=entry.getMem a := mem a (by
      intro rr hr; simp [decodeWotsMem] at hr; subst rr; exact Or.inl (by change a.toNat<4864;omega))
    have outside (b : Word) (hb : 0x1040 ≤ b.toNat) : a ≠ b := by intro eq; subst a; omega
    change u.getMem a=s.getMem a
    rw [clean]
    dsimp only [entry, MachineState.getMem_setPC, MachineState.getMem_setReg,written]
    apply writeHash_getMem_ne <;> rw [st.dest] <;> exact outside _ (by decide)
  · cases choice : decodeWots l ans with
    | none =>
      rw [choice] at post
      rw [show t.pc=(wotsPostState u).pc from rfl,wotsPost_pc,if_pos post]
    | some digits =>
      rw [choice] at post
      refine ⟨?_,?_⟩
      · rw [show t.pc=(wotsPostState u).pc from rfl,wotsPost_pc,post.1]; decide
      · exact post.2

end ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
