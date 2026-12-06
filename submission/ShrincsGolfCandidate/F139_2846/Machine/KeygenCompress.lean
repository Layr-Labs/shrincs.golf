import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenCompress

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

private abbrev requestAddress : Word := 0x11a0#64

shrincs_block compressSetup :=
  pathRun {} keygenImage 0x1560#64 40 keygen_pc_compress SymState.init

/-- The layer-3 compression setup installs the header, clears the six
    unused word slots, and places the overflow mask in the last word. -/
theorem prepare (s : MachineState) (leaf : Word) (overflow : Word)
    (hpc : s.pc = keygen_pc_compress)
    (hf : s.getReg .x10 = leaf) (hm : s.getReg .x11 = overflow) :
    ∃ t, Steps keygenImage s 38 38 t ∧
      fetch keygenImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = requestAddress ∧
      t.getReg .x11 = 384#64 ∧ t.getReg .x12 = 0x1180#64 ∧
      t.getMem requestAddress = ((leaf <<< 32) >>> 20) + 796#64 ∧
      (∀ j : Fin 6, t.getMem (requestAddress + BitVec.ofNat 64 (8 * (41 + j.val))) = 0#64) ∧
      t.getMem (requestAddress + 376#64) = overflow ∧
      t.pc = 0x155c#64 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (∀ j : Fin 40, t.getMem (requestAddress + BitVec.ofNat 64 (8 * (j.val + 1))) =
        s.getMem (requestAddress + BitVec.ofNat 64 (8 * (j.val + 1)))) ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x13] s t ∧
      MemEqOutside [(0x11a0, 0x1320)] s t := by
  have ho : ∀ o ∈ compressSetup.res.st.obl, o.holds s := by
    simp [compressSetup.res]
  obtain ⟨hstep, _, hecall⟩ :=
    pathRun_sound {} keygenImage 0x1560#64 s 40 keygen_pc_compress SymState.init
      compressSetup.res compressSetup ho
  rw [← hpc, SymState.init_toState] at hstep
  refine ⟨compressSetup.res.toState s, hstep, hecall rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_,
    Base.SymState.regsPreserved (st := compressSetup.res.st) rfl s _, ?_⟩
  · simp (config := {decide := true}) [compressSetup.res, requestAddress, memEval, Addr.eval,
      E.eval, BinOp.eval, hf]
  · intro j
    fin_cases j <;> rfl
  · simp (config := {decide := true}) [compressSetup.res, requestAddress, memEval, Addr.eval,
      E.eval, hm]
  · intro j
    fin_cases j <;> rfl
  · apply SymState.memEqOutside
    simp only [compressSetup.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk w hw
    have h := hw (0x11a0, 0x1320) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval] <;> intro he <;> simpa [he] using h

private theorem compression_header (leaf : Nat) (hl : leaf < 256) :
    (((BitVec.ofNat 64 leaf) <<< 32) >>> 20) + 796#64 =
      w0WotsCompress 3 leaf 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, w0WotsCompress]
  omega

/-- Issue one six-block WOTS compression request from the forty prepared
    chain words and the caller's overflow mask. -/
theorem hash_endpoints (s : MachineState) (leaf : Nat) (hl : leaf < 256)
    (ends : Fin 20 → NodeC) (hpc : s.pc = keygen_pc_compress)
    (hLeaf : s.getReg .x10 = BitVec.ofNat 64 leaf)
    (hBits : s.getReg .x11 = wotsOverflowMask ends)
    (hSlots : ∀ i : Fin 48, 0 < i.val → ∀ h : i.val < 41,
      s.getMem (requestAddress + BitVec.ofNat 64 (8 * i.val)) =
        let c : Fin 20 := ⟨(i.val - 1) / 2, by omega⟩
        let w := wotsSlotWords (ends c)
        if (i.val - 1) % 2 = 0 then w.1 else w.2) :
    SimRun keygenImage s (qQuery (reqWotsCompress 20 (by decide) 3 leaf 0#64 ends)) 40
      (fun t ans cost =>
        t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
        t.getMem 0x1180#64 = ans.extractLsb' 0 64 ∧
        t.getMem (0x1180#64 + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (0x1180#64 + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (0x1180#64 + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x13] s t ∧
        MemEqOutside [(0x11a0, 0x1320), (0x1180, 0x11a0)] s t ∧
        cost = ⟨40, 819, 6, 1⟩) := by
  obtain ⟨u, hstep, hf, ht0, ha0, ha1, ha2, hHeader, hPad, hMask, huPC, huLink, hFrame, huReg, huMem⟩ :=
    prepare s (BitVec.ofNat 64 leaf) (wotsOverflowMask ends) hpc hLeaf hBits
  have hv := hashArgumentsValid_of u requestAddress 0x1180#64 6 ha0 ha1 ha2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqWotsCompress 20 (by decide) 3 leaf 0#64 ends := by
    unfold reqWotsCompress
    apply hashInput_eq_qBlock6 u requestAddress 20 (by decide) _ ends ha0 ha1
      (by decide) (by decide)
    intro i
    by_cases hz : i.val = 0
    · have hzero : i = 0 := Fin.ext hz
      subst i
      change u.getMem requestAddress = w0WotsCompress 3 leaf 0#64
      exact hHeader.trans (compression_header leaf hl)
    · by_cases hi : i.val < 41
      · simp only [hz, ↓reduceDIte, hi]
        let j : Fin 40 := ⟨i.val - 1, by omega⟩
        have hj : j.val + 1 = i.val := by dsimp [j]; omega
        have hf := hFrame j
        rw [hj] at hf
        rw [hf]
        exact hSlots i (by omega) hi
      · by_cases ht : i.val = 47
        · have hlast : i = ⟨47, by decide⟩ := Fin.ext ht
          subst i
          exact hMask
        · simp only [hz, ↓reduceDIte, hi, ht]
          let j : Fin 6 := ⟨i.val - 41, by have := i.isLt; omega⟩
          have hj : 41 + j.val = i.val := by dsimp [j]; omega
          have hp := hPad j
          rwa [hj] at hp
  have hprefix := SimRun.steps_then hstep (SimRun.of_hash hf ht0 hv hq)
  have hret (a : BitVec 256) :
      Steps keygenImage (writeHash u a) 1 1
        ((writeHash u a).setPC ((writeHash u a).getReg .x1 &&& ~~~1#64)) := by
    apply Base.Steps.of_ret codeAt_keygen_block_1560 0 rfl
    simp [writeHash, huPC, MachineState.writeWords, MachineState.setMem, MachineState.setPC]
  have hrun := SimRun.then_steps (k := 1) (cyc := 1)
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) hprefix (by
      intro t a c hc _
      obtain ⟨_, ⟨he, _⟩, _, _⟩ := hc
      rw [he]
      exact hret a)
  refine hrun.conseq le_rfl ?_
  rintro t ans cost ⟨_, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have ⟨h0, h1, h2, h3⟩ := writeHash_getMem_words u ans
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · have hh : (writeHash u ans).getReg .x1 = u.getReg .x1 := rfl
    change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [hh, huLink]
  · simpa only [ha2, MachineState.getMem_setPC] using h0
  · simpa only [ha2, MachineState.getMem_setPC] using h1
  · simpa only [ha2, MachineState.getMem_setPC] using h2
  · simpa only [ha2, MachineState.getMem_setPC] using h3
  · intro r hr
    rw [MachineState.getReg_setPC, writeHash_getReg]
    exact huReg r hr
  · exact huMem.append (writeHash_memEqOutside u ans 0x1180#64 ha2 (by decide))

end ShrincsGolfCandidate.F139_2846.Machine.KeygenCompress
