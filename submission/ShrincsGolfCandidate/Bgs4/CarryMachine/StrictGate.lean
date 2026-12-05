import ShrincsGolfCandidate.Bgs4.CarryMachine.StrictClear
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignMemo
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeDefs

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.StrictGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook HMsgCarry
open Machine.Rv Machine.Base Machine.BuildTree Machine.CodebookHelpers
open CarryMachine.Images CarryMachine.GateData CarryMachine.GateBits CarryMachine.SignMemo
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

def Accept (cache : TopCache.Table) (m : MemoPR) (ans : BitVec 256) : Prop :=
  answerByte ans = selectedByte (TopCache.halves cache) ans ∧
    hmsgGateOk (setByte ans 0) ∧ memoSkip m (extractPos ans).toNat = false
instance (cache : TopCache.Table) (m : MemoPR) (ans : BitVec 256) : Decidable (Accept cache m ans) := by
  unfold Accept; infer_instance

def clob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x17,.x28]
shrincs_block failSym := symRun {} (block 30 1) 0x1000#64 4

theorem strict_spec (cache : TopCache.Table) (ans : BitVec 256) (m : MemoPR) (s : MachineState)
    (hpc : s.pc = PC 0)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG+8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG+16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG+24#64) = hMsgW3 ans)
    (hmemo : MemoAt s m) (hc : Machine.CarryCache.CacheAt s cache) :
    ∃ k c t, k ≤ 99 ∧ c ≤ 99 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if Accept cache m ans then 1#64 else 0#64) ∧
      RegsPreserved clob s t ∧
      (∀ a, t.getMem a = if a = ADDR_DIG then hMsgW0 (setByte ans 0) else if a = ADDR_DIG+8#64 then hMsgW1 (setByte ans 0) else s.getMem a) := by
  obtain ⟨hrd,hpc1,h6,h28,h7,h5,hr1,hmr⟩ := read_spec cache ans s hpc hm0 hm1 hc
  obtain ⟨hcl,hpc2,hr2,hmc⟩ := clear_spec cache ans (readState s) hpc1 h5 h7 h6 h28 (by rw [hmr]; exact hm0)
  set u := clearState (readState s)
  have hs : Steps signImage s 29 29 u := hrd.trans hcl
  have hr : RegsPreserved clob s u := hr1.trans hr2 (by decide) (by decide)
  have hm : ∀ a, u.getMem a = if a = ADDR_DIG then hMsgW0 (setByte ans 0) else if a = ADDR_DIG+8#64 then hMsgW1 (setByte ans 0) else s.getMem a := by
    intro a; rw [hmc,hmr]
  have hra : u.getReg .x1 = s.getReg .x1 := hr .x1 (by decide)
  by_cases he : answerByte ans = selectedByte (TopCache.halves cache) ans
  · have hpu : u.pc = PC 29 := by simpa only [if_pos he] using hpc2
    have hf : fetch signImage u = some (.base (.JAL .x0 0x1feda4#21)) := by
      rw [CodeAt.fetch_at codeAt 29 _ (show strictCode[29]? = some 0xda5fe06f#32 from rfl) u hpu]
      rfl
    have hj : Steps signImage u 1 1 (u.setPC Machine.AutoLayout.SG_PC_memo_hmsg) := by
      have hh := Steps.of_j0 hf
      rwa [hpu,show PC 29+signExtend21 0x1feda4#21 = Machine.AutoLayout.SG_PC_memo_hmsg by decide] at hh
    have hmemo' : MemoAt (u.setPC Machine.AutoLayout.SG_PC_memo_hmsg) m := by
      apply hmemo.of_getMem_eq
      intro a ha hb
      rw [MachineState.getMem_setPC,hm,if_neg,if_neg]
      · intro heq; rw [heq] at ha; change 65536 ≤ 4680 at ha; omega
      · intro heq; rw [heq] at ha; change 65536 ≤ 4672 at ha; omega
    have hd0 : u.getMem ADDR_DIG = hMsgW0 (setByte ans 0) := by rw [hm,if_pos rfl]
    have hd1 : u.getMem (ADDR_DIG+8#64) = hMsgW1 (setByte ans 0) := by rw [hm,if_neg (by decide),if_pos rfl]
    have hd2 : u.getMem (ADDR_DIG+16#64) = hMsgW2 (setByte ans 0) := by rw [hm,if_neg (by decide),if_neg (by decide),hm2,word2_clear]
    have hd3 : u.getMem (ADDR_DIG+24#64) = hMsgW3 (setByte ans 0) := by rw [hm,if_neg (by decide),if_neg (by decide),hm3,word3_clear]
    obtain ⟨k,c,t,hk,hc',hst,hpt,ht10,hrt,hmt⟩ := memoHMsg_spec (setByte ans 0) m
      (u.setPC Machine.AutoLayout.SG_PC_memo_hmsg) rfl hd0 hd1 hd2 hd3 hmemo'
    refine ⟨29+1+k,29+1+c,t,by omega,by omega,(hs.trans hj).trans hst,?_,?_,?_,?_⟩
    · simpa only [MachineState.getReg_setPC,hra] using hpt
    · simpa only [Accept,he,true_and,extractPos_setByte] using ht10
    · intro r hnot
      rw [hrt r (fun hh => hnot ((show ∀ r ∈ memoHMsgClob, r ∈ clob by decide) r hh)),MachineState.getReg_setPC]
      exact hr r hnot
    · intro a; rw [hmt,MachineState.getMem_setPC,hm]
  · have hpu : u.pc = PC 30 := by simpa only [if_neg he] using hpc2
    have hsf := symRun_reloc failSym (show allPcIndep (block 30 1) = true from rfl)
      (CodeAt.sub codeAt 30 1 (by decide)) u hpu trivial
    set v := failSym.res.st.toState u (failSym.res.pc.eval u+(PC 30-0x1000#64))
    have hpv : v.pc = PC 31 := by change 0x1004#64+(PC 30-0x1000#64)=PC 31; decide
    have hret := Steps.of_ret codeAt 31 rfl v hpv
    have hrv : RegsPreserved [.x10] u v := SymState.regsPreserved (show regFilePreserved [.x10] failSym.res.st.regs = true from rfl) u _
    have hmv : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil (show failSym.res.st.mem = [] from rfl) u _
    refine ⟨31,31,v.setPC (v.getReg .x1 &&& ~~~1#64),by decide,by decide,
      Steps.of_eq ((hs.trans hsf).trans hret) rfl rfl,?_,?_,?_,?_⟩
    · change v.getReg .x1 &&& ~~~1#64 = _
      rw [hrv .x1 (by decide),hra]
    · simp only [Accept,he,false_and,if_false,MachineState.getReg_setPC]
      rfl
    · intro r hn
      rw [MachineState.getReg_setPC,hrv r (fun hh => hn (by simp only [List.mem_singleton] at hh; subst r; simp [clob]))]
      exact hr r hn
    · intro a; rw [MachineState.getMem_setPC,hmv,hm]

end ShrincsGolfCandidate.Bgs4.CarryMachine.StrictGate
