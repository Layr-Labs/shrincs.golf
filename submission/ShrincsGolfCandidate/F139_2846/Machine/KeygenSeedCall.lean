import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedLoop

set_option maxRecDepth 8000

abbrev clobbers : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30]

shrincs_block seedSetup := symRun {} keygen_block_1564 0x1564#64 16

private theorem baseHeader (lf : Nat) (hl : lf < 256) :
    ((BitVec.ofNat 64 lf <<< 32) >>> 20) + 773#64 = w0PrfWotsPair 3 lf 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, w0PrfWotsPair]
  omega

private theorem setup (s : MachineState) (p : Word) (seed : Node) (lf : Nat)
    (hl : lf < 256) (hpc : s.pc = keygen_pc_wots_seed_pairs)
    (hLeaf : s.getReg .x10 = BitVec.ofNat 64 lf) (hArg : s.getReg .x11 = p)
    (h0 : s.getMem 0#64 = seed.1) (h1 : s.getMem 8#64 = seed.2) :
    ∃ t, Steps keygenImage s 15 15 t ∧ t.pc = 0x15a0#64 ∧
      SeedState t p seed lf 0 ∧ RegsPreserved clobbers s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  let t := seedSetup.res.toState s
  have ho : seedSetup.res.obligs s := by simp [Result.obligs, seedSetup.res, Oblig.all]
  refine ⟨t, symRun_sound seedSetup codeAt_keygen_block_1564 s hpc ho, rfl, ?_,
    Base.SymState.regsPreserved (st := seedSetup.res.st) rfl s _, fun _ => rfl⟩
  have hp : t.getReg .x7 = p + 24#64 := by
    change s.getReg .x11 + 24#64 = p + 24#64
    rw [hArg]
  have hb : t.getReg .x6 = w0PrfWotsPair 3 lf 0 := by
    change ((s.getReg .x10 <<< 32) >>> 20) + 773#64 = _
    rw [hLeaf]
    exact baseHeader lf hl
  exact ⟨hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, h0, h1⟩

/-- Generate all ten paired answers and store the twenty WOTS seeds in
    their three-word representation. -/
theorem call (s : MachineState) (p : Word) (seed : Node) (lf : Nat)
    (hl : lf < 256) (hpc : s.pc = keygen_pc_wots_seed_pairs)
    (hLeaf : s.getReg .x10 = BitVec.ofNat 64 lf) (hArg : s.getReg .x11 = p)
    (hLow : 0x1320 ≤ p.toNat) (hAlign : p.toNat % 8 = 0) (hHigh : p.toNat + 480 ≤ MEMORY_BYTES)
    (h0 : s.getMem 0#64 = seed.1) (h1 : s.getMem 8#64 = seed.2) :
    SimRun keygenImage s (KeygenIdeal.seedPairs seed lf 10 0) 426 (fun t pairs c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ PairsAt t p pairs ∧
      RegsPreserved clobbers s t ∧ MemEqOutside (frame p 10) s t ∧
      c = ⟨426, 1716, 10, 10⟩) := by
  obtain ⟨u, huSteps, huPc, huState, huReg, huMem⟩ := setup s p seed lf hl hpc hLeaf hArg h0 h1
  have hLoop := loop p seed lf 10 0 u (by decide) hLow hAlign hHigh (by simpa using huPc) huState
  have hPref := SimRun.steps_then huSteps hLoop
  have hRet := hPref.then_steps (k := 1) (cyc := 1)
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (by
      rintro t pairs c ⟨_, ⟨htPc, _, _, _, _⟩, _, _⟩ _
      exact Steps.of_ret codeAt_keygen_block_1644 0 rfl _ htPc)
  refine hRet.conseq le_rfl ?_
  rintro t pairs c ⟨v, _, ⟨_, ⟨_, hvAt, hvReg, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hreg : RegsPreserved clobbers s v :=
    huReg.trans hvReg (fun _ hr => hr) (by intro r hr; simp at hr ⊢; tauto)
  refine ⟨?_, hvAt, hreg, fun a ha => (hvMem a ha).trans (huMem a), rfl⟩
  change v.getReg .x1 &&& ~~~1#64 = _
  rw [hreg .x1 (by decide)]

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedCall
