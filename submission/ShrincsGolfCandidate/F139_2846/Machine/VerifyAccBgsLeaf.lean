import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def levelPC (n : Nat) : Word := if n = 0 then 0x2198#64 else 0x2028#64

structure LevelRegs (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (n idx : Nat) (cur : NodeC) : Prop where
  pc : s.pc = levelPC n
  count : s.getReg .x25 = lo n
  level : s.getReg .x14 = lo n - 1#64
  sigIndex : s.getReg .x8 = lo (n + (guarded r).toNat) - 1#64
  index : s.getReg .x18 = lo idx
  roundSlot : s.getMem (stack + 32#64) = lo r.val
  sigSlot : s.getMem (stack + 48#64) = sigPtr r
  digitSlot : s.getMem (stack + 56#64) = digitPtr r
  edgeSlot : s.getMem (stack + 64#64) = roundHeader d r + 12#64
  capSlot : s.getMem (stack + 72#64) = capAddr r
  mergeSlot : s.getMem (stack + 80#64) = roundHeader d r
  cur0 : s.getReg .x27 = (chainSlot cur).1
  cur1 : s.getReg .x23 = (chainSlot cur).2.1
  cur2 : s.getReg .x24 = (chainSlot cur).2.2

private def leafState : SymState := seed [(.x2, stack), (.x8, digest)]
shrincs_block leafArgs := symRunAux {} verify_block_1f44 0x1f44#64 22 leafState

private theorem leaf_prep (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (g child : NodeC)
    (hpc : s.pc = 0x1f44#64) (hs : Saved s) (h : LeafRegs s d r child)
    (hd : At s d) (hg : SlotAt s guardOut g) :
    let t := leafArgs.res.toState s
    Steps verifyImage s 21 21 t ∧
      MergeArgs t 0x1f98#64 (w0BgsLeaf r.val (owner d r) (leaf d r)) (tree d) g child false ∧
      t.getReg .x26 = lo (guarded r).toNat ∧ MemEqOutside bodyRanges s t := by
  have he : leafState.toState s 0x1f44#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext j
    cases j <;> first | rfl | exact hs.sp.symm | exact h.treePtr.symm
  have hstep := (symRunAux_sound {} verifyImage s verify_block_1f44 0x1f44#64 22 leafState
    leafArgs.res leafArgs codeAt_verify_block_1f44 (by simp [leafArgs.res])).1
  rw [he] at hstep
  refine ⟨hstep, ⟨rfl, rfl, rfl, ?_, hd.pos, rfl, rfl, rfl, hg, ⟨h.child0, h.child1, h.child2⟩⟩,
    ?_, result_frame bodyRanges [] _ s rfl (by simp)⟩
  · change (s.getReg .x21 ||| s.getReg .x25) + 8#64 = _
    rw [h.leafWord, h.header, leaf_header]
  · rw [Result.toState_getReg]
    simp only [leafArgs.res, RegFile.get, E.eval, BinOp.eval, h.round, h.last]
    fin_cases r <;> rfl

theorem mask_word (w : Word) : w &&& 0x00ffffffffffffff#64 = (w <<< 8) >>> 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0x00ffffffffffffff#64).getLsbD i = decide (i < 56) := by
    interval_cases i <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hm]
  by_cases h : i < 56 <;> simp [h, show 8 + i < 64 ↔ i < 56 by omega]

private def readyState (last : Bool) : SymState :=
  seed [(.x2, stack), (.x9, if last then 3#64 else 4#64)]

shrincs_block ready3 := pathRun {} verifyImage 0x2028#64 40 0x1f98#64 (readyState true)
shrincs_block ready4 := pathRun {} verifyImage 0x2028#64 40 0x1f98#64 (readyState false)

private def ready (b : Bool) : Result := if b then ready3.res else ready4.res

private theorem ready_path (b : Bool) :
    pathRun {} verifyImage 0x2028#64 40 0x1f98#64 (readyState b) = some (ready b) := by
  cases b
  · exact ready4
  · exact ready3

private theorem sig_pointer (r : Fin 12) :
    ((lo (offset r) * 24#64) ||| 0x2000#64) = sigPtr r := by
  fin_cases r <;> decide

private theorem digit_pointer (r : Fin 12) :
    digest + lo (36 + r.val) + lo (4 * r.val) = digitPtr r := by
  fin_cases r <;> decide

private theorem leaf_ready (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (a : BitVec 256)
    (hpc : s.pc = 0x1f98#64) (hs : Saved s) (ha : AnswerAt s a)
    (hcount : s.getReg .x9 = lo (depth r))
    (hf : s.getReg .x26 = lo (guarded r).toNat)
    (hh : s.getReg .x25 = roundHeader d r)
    (h20 : s.getReg .x20 = digest + lo (36 + r.val))
    (h22 : s.getReg .x22 = lo (4 * r.val))
    (hcap : s.getMem (stack + 72#64) = capAddr r)
    (hoff : s.getMem (stack + 80#64) = lo (offset r))
    (hl : s.getMem (stack + 104#64) = lo (leaf d r))
    (hround : s.getMem (stack + 32#64) = lo r.val) :
    ∃ t, Steps verifyImage s 36 48 t ∧ Saved t ∧
      LevelRegs t d r (depth r) (leaf d r) (loNodeC a) ∧ MemEqOutside bodyRanges s t := by
  let b := decide (r = 11)
  let t := (ready b).toState s
  have hcount' : s.getReg .x9 = (if b then 3#64 else 4#64) := by
    rw [hcount]
    fin_cases r <;> rfl
  have he : (readyState b).toState s 0x1f98#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext j
    cases j <;> first | rfl | exact hs.sp.symm | exact hcount'.symm
  have hobl : (ready b).st.obl = [] := by cases b <;> rfl
  have hstep := (pathRun_sound {} verifyImage 0x2028#64 s 40 0x1f98#64 (readyState b)
    (ready b) (ready_path b) (by rw [hobl]; simp)).1
  rw [he] at hstep
  have hm : MemEqOutside bodyRanges s t := result_frame bodyRanges [] _ s (by cases b <;> rfl) (by simp)
  have hp : t.pc = levelPC (depth r) := by fin_cases r <;> rfl
  have h8 : t.getReg .x8 = (lo (depth r) - 1#64) + s.getReg .x26 := by
    rw [BitVec.add_comm]
    fin_cases r <;> rfl
  have hsp : t.getReg .x2 = stack := by dsimp only [t]; cases b <;> rfl
  have h55 : t.getReg .x23 = digitWord (s.getMem 0x1190#64) (s.getMem 0x1198#64) <<< 56 |||
      (s.getMem 0x1188#64 &&& s.getMem (stack + 96#64)) := by dsimp only [t]; cases b <;> rfl
  have hslot2 : t.getReg .x24 = (s.getMem 0x1188#64 <<< 7) >>> 63 := by dsimp only [t]; cases b <;> rfl
  have hsig : t.getMem (stack + 48#64) = ((s.getMem (stack + 80#64) * 24#64) ||| 0x2000#64) := by
    dsimp only [t]
    cases b <;> rfl
  have hDigit : t.getMem (stack + 56#64) = s.getReg .x20 + s.getReg .x22 := by dsimp only [t]; cases b <;> rfl
  have hMerge : t.getMem (stack + 80#64) = s.getReg .x25 := by dsimp only [t]; cases b <;> rfl
  have hEdge : t.getMem (stack + 64#64) = s.getReg .x25 + 12#64 := by dsimp only [t]; cases b <;> rfl
  have hrl : t.getMem (stack + 32#64) = s.getMem (stack + 32#64) := by dsimp only [t]; cases b <;> rfl
  have hc : t.getMem (stack + 72#64) = s.getMem (stack + 72#64) := by dsimp only [t]; cases b <;> rfl
  have hi : t.getReg .x18 = s.getMem (stack + 104#64) := by dsimp only [t]; cases b <;> rfl
  refine ⟨t, hstep.of_eq (by cases b <;> decide) (by cases b <;> decide), hs.of_frame hm hsp,
    ⟨hp, ?_, ?_, ?_, hi.trans hl, hrl.trans hround, ?_, ?_, hEdge.trans (congrArg (· + 12#64) hh),
    hc.trans hcap, hMerge.trans hh, ?_, ?_, ?_⟩, hm⟩
  · fin_cases r <;> rfl
  · fin_cases r <;> rfl
  · rw [h8, hf]; fin_cases r <;> rfl
  · rw [hsig, hoff, sig_pointer]
  · rw [hDigit, h20, h22, digit_pointer]
  · rw [chainSlot_answer]
    exact (show t.getReg .x27 = s.getMem 0x1180#64 by dsimp only [t]; cases b <;> rfl).trans ha.1
  · rw [h55, hs.lowMask, ha.2.1, ha.2.2.1, ha.2.2.2, mask_word, chainSlot_answer, BitVec.or_comm]
  · rw [hslot2, ha.2.1, chainSlot_answer]

theorem leaf_run (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (g child : NodeC)
    (hpc : s.pc = 0x1f44#64) (hs : Saved s) (h : LeafRegs s d r child)
    (hd : At s d) (hg : SlotAt s guardOut g) :
    SimRun verifyImage s (VerifyBgsRound.leaf (tree d) r.val (owner d r) (leaf d r) g child) 95
      (fun t cur c => Saved t ∧ LevelRegs t d r (depth r) (leaf d r) cur ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 236 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  let u := leafArgs.res.toState s
  obtain ⟨hstep, hargs, hguard, hframe⟩ := leaf_prep s d r g child hpc hs h hd hg
  have hhdr : (w0BgsLeaf r.val (owner d r) (leaf d r)).toNat < 2 ^ 60 := by
    have hr := Nat.mod_lt r.val (by decide : 0 < 16)
    have ho := Nat.mod_lt (owner d r) (by decide : 0 < 256)
    have hl := Nat.mod_lt (leaf d r) (by decide : 0 < 16)
    simp only [w0BgsLeaf, BitVec.toNat_ofNat]
    omega
  have hMerge := call_merge hargs (by decide) hhdr
  have hpre := SimRun.steps_then hstep hMerge
  have hpost := hpre.then_steps_var (M := 36)
      (Q := fun t a c => Saved t ∧ LevelRegs t d r (depth r) (leaf d r) (loNodeC a) ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 236 ∧ c.blocks = 1 ∧ c.calls = 1) (by
    rintro t a c ⟨c', ⟨htPc, htA, htRegs, htMem, htCyc, hb, hCalls⟩, _, rfl⟩ _
    have htFrame := hframe.trans (merge_frame htMem)
    have htSave := hs.of_frame htFrame ((htRegs _ (by decide)).trans hargs.sp)
    obtain ⟨v, hsteps, hvS, hv, hm⟩ := leaf_ready t d r a htPc htSave htA
      ((htRegs _ (by decide)).trans h.depthWord) ((htRegs _ (by decide)).trans hguard)
      ((htRegs _ (by decide)).trans h.header) ((htRegs _ (by decide)).trans h.digitHalf)
      ((htRegs _ (by decide)).trans h.digitStride)
      ((htMem _ (by decide)).trans h.capPtr) ((htMem _ (by decide)).trans h.sigOffset)
      ((htMem _ (by decide)).trans h.leafSlot) ((htMem _ (by decide)).trans h.round)
    exact ⟨36, 48, v, le_rfl, hsteps, hvS, hv, htFrame.trans hm,
      by simp only [ExecCost.add]; omega, by simpa [ExecCost.add], by simpa [ExecCost.add]⟩)
  have hmapped := hpost.map loNodeC
  refine hmapped.conseq le_rfl ?_
  rintro t x c ⟨a, hpost, rfl⟩ _
  exact hpost

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLeaf
