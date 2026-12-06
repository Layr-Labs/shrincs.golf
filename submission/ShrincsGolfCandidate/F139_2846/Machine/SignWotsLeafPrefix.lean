import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafSigned
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid SavedAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafSigned (slotRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (last)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private chain_frame call_frame from ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

shrincs_block advanceBlock := symRun {} sign_block_2060 0x2060#64 2
shrincs_block returnBranch := symRun {} sign_block_2068 0x2068#64 1

abbrev advanceClobbers := [Reg.x18]

theorem advance (s : MachineState) (ch len : Nat) (hc : ch < len) (hl : len ≤ 23)
    (hpc : s.pc = 0x2060#64) (hCh : s.getReg .x18 = BitVec.ofNat 64 ch)
    (hLen : s.getReg .x9 = BitVec.ofNat 64 len) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if ch + 1 = len then 0x2068#64 else 0x1f50#64) ∧
      t.getReg .x18 = BitVec.ofNat 64 (ch + 1) ∧ RegsPreserved advanceClobbers s t ∧ t.mem = s.mem := by
  let t := advanceBlock.res.toState s
  have htCh : t.getReg .x18 = BitVec.ofNat 64 (ch + 1) := by
    change s.getReg .x18 + 1#64 = _
    rw [hCh, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hEq : BitVec.ofNat 64 (ch + 1) = BitVec.ofNat 64 len ↔ ch + 1 = len := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hh
      exact hh
    · rintro rfl
      rfl
  refine ⟨t, symRun_sound advanceBlock codeAt_sign_block_2060 s hpc (by simp [Result.obligs, advanceBlock.res, Oblig.all]),
    ?_, htCh, SymState.regsPreserved (st := advanceBlock.res.st) rfl s _, rfl⟩
  have htPc : t.pc = (if t.getReg .x18 = s.getReg .x9 then 0x2068#64 else 0x1f50#64) := by
    simp [t, advanceBlock.res, RegFile.get, E.eval, CmpOp.eval] <;> rfl
  simp only [htPc, htCh, hLen, hEq]

private theorem finish_entry (s : MachineState) (hpc : s.pc = 0x2068#64)
    (hMode : s.getReg .x19 ≠ 0#64) :
    ∃ t, Steps signImage s 22 31 t ∧ t.pc = 0x20bc#64 ∧
      RegsPreserved SignWotsLeafFinish.convertClobbers s t ∧ t.mem = s.mem := by
  let u := returnBranch.res.toState s
  have hsu := symRun_sound returnBranch codeAt_sign_block_2068 s hpc
    (by simp [Result.obligs, returnBranch.res, Oblig.all])
  have huPc : u.pc = 0x2088#64 := by
    change (if CmpOp.eval .ne (s.getReg .x19) 0#64 then _ else _) = _
    simp [CmpOp.eval, E.eval, hMode]
  have huReg : RegsPreserved [] s u := SymState.regsPreserved (st := returnBranch.res.st) rfl s _
  have ho : ∀ o ∈ SignWotsLeafFinish.answerBlock.res.st.obl, o.holds u := by
    simp [SignWotsLeafFinish.answerBlock.res]
  obtain ⟨hut, _, _⟩ := pathRun_sound {} signImage 0x20bc#64 u 22 0x2088#64 SymState.init
    SignWotsLeafFinish.answerBlock.res SignWotsLeafFinish.answerBlock ho
  rw [← huPc, SymState.init_toState] at hut
  have htReg : RegsPreserved SignWotsLeafFinish.convertClobbers u
      (SignWotsLeafFinish.answerBlock.res.toState u) :=
    SymState.regsPreserved (st := SignWotsLeafFinish.answerBlock.res.st) rfl u _
  exact ⟨_, hsu.trans hut, rfl, huReg.trans htReg (by simp) (fun _ x => x), rfl⟩

/-- Prefix-only mode skips endpoint compression and returns without any
    additional oracle queries. -/
theorem finish (s caller : MachineState) (p : Word) (hp : StackValid p)
    (hpc : s.pc = 0x2068#64) (hMode : s.getReg .x19 ≠ 0#64) (hSp : s.getReg .x2 = p)
    (hSave : SavedAt s p caller) :
    ∃ t, Steps signImage s 37 46 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 736#64 ∧
      (∀ j : Fin 13, t.getReg (SignWotsLeafFrame.savedReg j) = caller.getReg (SignWotsLeafFrame.savedReg j)) ∧
      RegsPreserved SignWotsLeafFinish.clobbers s t ∧ t.mem = s.mem := by
  obtain ⟨u, hsu, huPc, huReg, huMem⟩ := finish_entry s hpc hMode
  obtain ⟨t, hut, htPc, htSp, htSave, htReg, htMem⟩ := SignWotsLeafFrame.finish u caller p hp huPc
    ((huReg .x2 (by decide)).trans hSp) (by simpa only [SavedAt, MachineState.getMem, huMem] using hSave)
  exact ⟨t, hsu.trans hut, htPc, htSp, htSave, huReg.trans htReg
    (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x), htMem.trans huMem⟩

abbrev stepClobbers : List Reg := [.x18, .x21, .x26, .x27, .x1] ++ SignChainEnter.callerClobbers

structure LoopRegs (s : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch : Nat)
    (tree : Word) : Prop where
  stack : s.getReg .x2 = p
  lenReg : s.getReg .x9 = BitVec.ofNat 64 (htL l)
  counter : s.getReg .x18 = BitVec.ofNat 64 ch
  mode : s.getReg .x19 ≠ 0#64
  base : s.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24)
  digitsReg : s.getReg .x22 = digits
  lastReg : s.getReg .x23 = BitVec.ofNat 64 (last l)
  stride : s.getReg .x25 = 0x100000000#64
  treeWord : s.getReg .x8 = tree
  sigBase : s.getMem (p + 24#64) = sig

abbrev writesSlot (sig : Word) (ch : Nat) := sig + BitVec.ofNat 64 (24 * ch)

abbrev frame (p sig : Word) (ch : Nat) :=
  SignWotsLeafLoop.frame p ch 1 ++ slotRange (writesSlot sig ch)

structure StepPost (s t : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch : Nat)
    (tree : Word) (n : Nat) (node : NodeC) (c : ExecCost) : Prop where
  pc : t.pc = (if ch + 1 = htL l then 0x2068#64 else 0x1f50#64)
  loop : LoopRegs t p digits sig l lf (ch + 1) tree
  slot : SlotAt t (writesSlot sig ch) node
  regs : RegsPreserved stepClobbers s t
  mem : MemEqOutside (frame p sig ch) s t
  cycles : c.cycles ≤ 72 + 173 * n
  blocks : c.blocks = n
  calls : c.calls = n

/-- Run one chain in prefix-only mode and publish its result before advancing. -/
theorem step (s : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch d : Nat)
    (tree : Word) (node : NodeC) (hp : StackValid p) (hlo : 0x1320 + 8 ≤ p.toNat)
    (hlf : lf < 4096) (hc : ch < htL l) (hpc : s.pc = 0x1f50#64)
    (h : LoopRegs s p digits sig l lf ch tree) (hs : SlotAt s (seedSlot p ch) node)
    (hDigits : digits ≠ 0#64) (hAccess : accessValid (digits + BitVec.ofNat 64 ch) 1 = true)
    (hByte : s.getByte (digits + BitVec.ofNat 64 ch) = BitVec.ofNat 8 d) (hd : d ≤ last l)
    (hSig : SlotValid (writesSlot sig ch))
    (hSep : (writesSlot sig ch).toNat + 24 ≤ p.toNat + 24 ∨
      p.toNat + 80 ≤ (writesSlot sig ch).toNat) :
    SimRun signImage s (VerifyHtIdeal.chain l lf ch tree 0 node (last l - d))
      (66 + 35 * (last l - d))
      (fun t x c => StepPost s t p digits sig l lf ch tree (last l - d) x c) := by
  have hLen := htL_le_23 l
  have hStop : last l ≤ 69 := by fin_cases l <;> decide
  have hp0 := slotted p hp 32 (by decide) (by decide)
  have hp1 := slotted p hp 56 (by decide) (by decide)
  have ⟨hv, hvLo, hvSep⟩ := chainSaved p hp hlo
  obtain ⟨u, hsu, huPc, huRa, _, _, huOffset, huArgs, huReg, huMem⟩ :=
    SignWotsLeafSigned.first s p digits l lf ch (last l) d tree node hp hlf (by omega) hpc
      h.stack h.counter h.base h.lastReg h.treeWord h.stride h.digitsReg hDigits hAccess hByte hd hStop hs
  have hChain := SignChain.wots u (source p) (target p) p l lf ch tree 0 (last l - d) node hp0 hp1
    hv hvLo (.inl hvSep) (Nat.zero_le _) (by omega) huPc huArgs
  simp only [Nat.sub_zero] at hChain
  have hAfter := hChain.then_steps_var (M := 12)
    (Q := fun t x c => StepPost s t p digits sig l lf ch tree (last l - d) x ((ExecCost.mk 26 29 0 0).add c)) (by
    rintro v x c ⟨hvPost, hvTime, hvBlocks, hvCalls⟩ _
    have hvPc : v.pc = 0x1fb8#64 := by rw [hvPost.pc, huRa]; rfl
    have hvRegs : RegsPreserved stepClobbers s v :=
      huReg.trans hvPost.regs (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x)
    have hvMem := (call_frame p ch huMem).trans (chain_frame p ch hp hvPost.mem)
    have hSigNat : (p + 24#64).toNat = p.toNat + 24 :=
      SignWotsSeedLoop.address_toNat p 24 (by have := hp.2.2; omega)
    have hvSig : v.getMem (p + 24#64) = sig := by
      rw [hvMem _ ?_, h.sigBase]
      intro r hr
      rw [hSigNat]
      have hStack := hp.1
      have ht := htL_le_23 l
      simp only [SignWotsLeafLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
    have hvOffset : v.getReg .x21 = BitVec.ofNat 64 (24 * ch) :=
      (hvPost.regs .x21 (by decide)).trans huOffset
    obtain ⟨w, hvw, hwPc, hwSlot, hwReg, hwMem⟩ := SignWotsLeafSigned.store v p sig ch x true hp hSig hvPc
      ((hvRegs .x2 (by decide)).trans h.stack)
      (by rw [hvRegs .x22 (by decide), h.digitsReg]; exact hDigits) hvSig hvOffset
      (by rw [hvRegs .x19 (by decide)]; simp [h.mode]) hvPost.slot
    have hwRegs : RegsPreserved stepClobbers s w :=
      hvRegs.trans hwReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    obtain ⟨t, hwt, htPc, htCh, htReg, htMem⟩ := advance w ch (htL l) hc hLen (by simpa only [if_true] using hwPc)
      ((hwReg .x18 (by decide)).trans ((hvPost.regs .x18 (by decide)).trans
        ((huReg .x18 (by decide)).trans h.counter))) ((hwRegs .x9 (by decide)).trans h.lenReg)
    have hRegs := hwRegs.trans htReg (fun _ x => x)
      (fun _ x => reg_mem_of_subset (by decide) x : ∀ r ∈ advanceClobbers, r ∈ stepClobbers)
    have htSig : t.getMem (p + 24#64) = sig := by
      have he : t.getMem (p + 24#64) = w.getMem (p + 24#64) := by simp only [MachineState.getMem, htMem]
      rw [he, hwMem _ ?_, hvSig]
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      rw [hSigNat]
      change p.toNat + 24 < (writesSlot sig ch).toNat ∨ (writesSlot sig ch).toNat + 24 ≤ p.toNat + 24
      rcases hSep with hl | hh
      · exact Or.inr hl
      · exact Or.inl (lt_of_lt_of_le (by omega) hh)
    refine ⟨12, 12, t, le_rfl, hvw.trans hwt, htPc,
      ⟨(hRegs .x2 (by decide)).trans h.stack, (hRegs .x9 (by decide)).trans h.lenReg, htCh,
        by rw [hRegs .x19 (by decide)]; exact h.mode,
        (hRegs .x20 (by decide)).trans h.base, (hRegs .x22 (by decide)).trans h.digitsReg,
        (hRegs .x23 (by decide)).trans h.lastReg, (hRegs .x25 (by decide)).trans h.stride,
        (hRegs .x8 (by decide)).trans h.treeWord, htSig⟩,
      by simpa only [SlotAt, MachineState.getMem, htMem] using hwSlot,
      hRegs, ?_, ?_, by simpa [ExecCost.add] using hvBlocks, by simpa [ExecCost.add] using hvCalls⟩
    · intro a ha
      have he : t.getMem a = w.getMem a := by simp only [MachineState.getMem, htMem]
      exact he.trans ((hvMem.append hwMem) a ha)
    · change 29 + (c.cycles + 12) ≤ 72 + 173 * (last l - d)
      omega)
  refine (SimRun.steps_then hsu hAfter).conseq (by omega) ?_
  rintro t x c ⟨_, ht, _, rfl⟩ _
  exact ht

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix
