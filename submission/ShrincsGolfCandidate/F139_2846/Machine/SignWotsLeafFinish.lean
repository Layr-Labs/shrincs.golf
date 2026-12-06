import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop
import ShrincsGolfCandidate.F139_2846.Machine.SignCompress

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid SavedAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls (word_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (LoopRegs)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (digitWord)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint (EndpointAt endpointAddress)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

structure Metadata (s : MachineState) (p : Word) (l : Fin 4) (lf : Nat) : Prop where
  layer : s.getMem p = BitVec.ofNat 64 l.val
  len : s.getMem (p + 8#64) = BitVec.ofNat 64 (htL l)
  leaf : s.getMem (p + 16#64) = BitVec.ofNat 64 lf

private def prepare : SymState := { SymState.init with regs := RegFile.init.set .x19 (.c 0#64) }
shrincs_block compressCall := pathRun {} signImage sign_pc_compress 9 0x2068#64 prepare
shrincs_block answerBlock := pathRun {} signImage 0x20bc#64 22 0x2088#64 SymState.init

private theorem prepare_eq (s : MachineState) (hp : s.pc = 0x2068#64)
    (hz : s.getReg .x19 = 0#64) : prepare.toState s 0x2068#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hz.symm

private theorem compression_slots (s : MachineState) (l : Fin 4) (ends : Fin (htL l) → NodeC)
    (h : ∀ i : Fin (htL l), EndpointAt s i.val (ends i)) :
    ∀ i : Fin 48, ∀ _hpos : 0 < i.val, ∀ hi : i.val < 1 + 2 * htL l,
      s.getMem (SignCompress.source + BitVec.ofNat 64 (8 * i.val)) =
        let c : Fin (htL l) := ⟨(i.val - 1) / 2, by omega⟩
        let w := wotsSlotWords (ends c)
        if (i.val - 1) % 2 = 0 then w.1 else w.2 := by
  intro i hi hMax
  let c : Fin (htL l) := ⟨(i.val - 1) / 2, by omega⟩
  have hBase : SignCompress.source = BitVec.ofNat 64 0x11a0 := rfl
  change _ = if (i.val - 1) % 2 = 0 then (nodeCWords (ends c)).1 else (nodeCWords (ends c)).2
  split
  · rename_i hEven
    rw [hBase, bv_ofNat_add]
    have hAddr : 0x11a0 + 8 * i.val = 0x11a8 + 16 * c.val := by dsimp [c]; omega
    rw [hAddr]
    exact (h c).1
  · rename_i hOdd
    rw [hBase, bv_ofNat_add]
    have hAddr : 0x11a0 + 8 * i.val = 0x11a8 + 16 * c.val + 8 := by dsimp [c]; omega
    rw [hAddr, ← bv_ofNat_add]
    exact (h c).2

abbrev convertClobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

open private merkleHigh fixed_remu from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer in
private theorem convert (s : MachineState) (a : BitVec 256) (hp : s.pc = 0x2088#64)
    (ha : AnswerAt s a) :
    ∃ t, Steps signImage s 21 30 t ∧ t.pc = 0x20bc#64 ∧
      t.getReg .x10 = (packNodeM (loNodeM a)).1 ∧ t.getReg .x11 = (packNodeM (loNodeM a)).2 ∧
      RegsPreserved convertClobbers s t ∧ t.mem = s.mem := by
  have ho : ∀ o ∈ answerBlock.res.st.obl, o.holds s := by simp [answerBlock.res]
  obtain ⟨hs, _, _⟩ := pathRun_sound {} signImage 0x20bc#64 s 22 0x2088#64 SymState.init
    answerBlock.res answerBlock ho
  rw [← hp, SymState.init_toState] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨answerBlock.res.toState s, hs, rfl, h0, ?_,
    SymState.regsPreserved (st := answerBlock.res.st) rfl s _, rfl⟩
  simpa (config := {decide := true}) [answerBlock.res, RegFile.get, E.eval, BinOp.eval,
    h1, h2, h3, fixed_remu, digitWord] using merkleHigh a

abbrev clobbers : List Reg :=
  [.x1, .x2, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
abbrev frame : List (Nat × Nat) := [(0x11a0, 0x1320), (0x1180, 0x11a0)]

structure Post (s caller t : MachineState) (p : Word) (node : NodeM) (c : ExecCost) : Prop where
  pc : t.pc = (caller.getReg .x1 &&& ~~~1#64)
  sp : t.getReg .x2 = p + 736#64
  low : t.getReg .x10 = (packNodeM node).1
  high : t.getReg .x11 = (packNodeM node).2
  saved : ∀ j : Fin 13, t.getReg (SignWotsLeafFrame.savedReg j) = caller.getReg (SignWotsLeafFrame.savedReg j)
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside frame s t
  time : c.cycles ≤ 883
  blocks : c.blocks = 6
  calls : c.calls = 1

theorem run (s caller : MachineState) (p : Word) (l : Fin 4) (lf : Nat) (tree : Word)
    (ends : Fin (htL l) → NodeC) (hp : StackValid p) (hlf : lf < 4096) (htree : tree.toNat < 2 ^ 40)
    (hpc : s.pc = 0x2068#64) {digitsPtr : Word}
    (h : LoopRegs s p l lf (htL l) tree (wotsOverflowMask ends) digitsPtr)
    (hMeta : Metadata s p l lf) (hEnds : ∀ i : Fin (htL l), EndpointAt s i.val (ends i))
    (hSave : SavedAt s p caller) :
    SimRun signImage s (loNodeM <$> qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)) 95
      (fun t node c => Post s caller t p node c) := by
  let u := compressCall.res.toState s
  have ho : ∀ o ∈ compressCall.res.st.obl, o.holds s := by
    intro o ho
    simp only [compressCall.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, h.stack]
    all_goals first
      | exact word_valid p hp 0 (by decide) (by decide)
      | exact word_valid p hp 8 (by decide) (by decide)
      | exact word_valid p hp 16 (by decide) (by decide)
  obtain ⟨hs, _, _⟩ := pathRun_sound {} signImage sign_pc_compress s 9 0x2068#64
    prepare compressCall.res compressCall ho
  rw [prepare_eq s hpc h.full] at hs
  have huLen : u.getReg .x10 = BitVec.ofNat 64 (htL l) := by
    change s.getMem (s.getReg .x2 + 8#64) = _
    rw [h.stack]
    exact hMeta.len
  have huLayer : u.getReg .x11 = BitVec.ofNat 64 l.val := by
    change s.getMem (s.getReg .x2) = _
    rw [h.stack]
    exact hMeta.layer
  have huLf : u.getReg .x12 = BitVec.ofNat 64 lf := by
    change s.getMem (s.getReg .x2 + 16#64) = _
    rw [h.stack]
    exact hMeta.leaf
  have huReg : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x19] s u :=
    SymState.regsPreserved (st := compressCall.res.st) rfl s _
  have hCall := SignCompress.hash_endpoints u l lf tree ends rfl hlf htree huLen huLayer huLf
    h.treeWord h.bits (compression_slots u l ends hEnds)
  have hRun := hCall.then_steps_var (M := 36)
    (Q := fun t a c => Post s caller t p (loNodeM a) ((ExecCost.mk 8 8 0 0).add c)) (by
    rintro v a c ⟨hvPc, hvAns, hvReg, hvMem, hvTime, hvBlocks, hvCalls⟩ _
    have huRa : u.getReg .x1 = 0x2088#64 := rfl
    have hvPc' : v.pc = 0x2088#64 := by rw [hvPc, huRa] <;> rfl
    obtain ⟨w, hvw, hwPc, hw0, hw1, hwReg, hwMem⟩ := convert v a hvPc' hvAns
    have hwSp := (hwReg .x2 (by decide)).trans ((hvReg .x2 (by decide)).trans
      ((huReg .x2 (by decide)).trans h.stack))
    have hwSave : SavedAt w p caller := by
      intro i
      have hh := hp.2.2
      have hl := hp.1
      have hi := i.isLt
      rw [MachineState.getMem, hwMem, ← MachineState.getMem, hvMem _ ?_]
      · exact hSave i
      · intro r hr
        simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [SignWotsSeedLoop.address_toNat p _ (by omega)]
        rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
    obtain ⟨t, hwt, htPc, htSp, htSave, htReg, htMem⟩ := SignWotsLeafFrame.finish w caller p hp hwPc hwSp hwSave
    refine ⟨36, 45, t, le_rfl, hvw.trans hwt, htPc, htSp,
      (htReg .x10 (by decide)).trans hw0, (htReg .x11 (by decide)).trans hw1, htSave, ?_, ?_, ?_,
      by simpa [ExecCost.add] using hvBlocks, by simpa [ExecCost.add] using hvCalls⟩
    · have hRegs : RegsPreserved clobbers s v :=
        huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x)
          (fun _ x => reg_mem_of_subset (by decide) x)
      exact (hRegs.trans hwReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans
        htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    · intro w hw
      rw [MachineState.getMem, htMem, hwMem, ← MachineState.getMem, hvMem w hw]
      rfl
    · change 8 + (c.cycles + 45) ≤ 883
      omega)
  refine ((SimRun.steps_then hs hRun).map loNodeM).conseq (by decide) ?_
  rintro t node c ⟨_, ⟨_, ht, _, rfl⟩, rfl⟩ _
  exact ht

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish
