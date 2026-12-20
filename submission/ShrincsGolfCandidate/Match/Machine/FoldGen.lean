import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.VdpStart
namespace ShrincsGolfCandidate.S2769.Machine.FoldGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
def kgGlueCode : List (BitVec 32) := [0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32]
def kgResetCode : List (BitVec 32) := [0x00fff137#32, 0x69010113#32, 0xcfdff06f#32]
def kgGenCode : List (BitVec 32) := kgGlueCode ++ (tabBody ++ kgResetCode)
theorem kgGenCode_length : kgGenCode.length = 34 := rfl
def kgDesc : List Byte := [0x48#8, 0x3a#8, 0x38#8, 0x01#8, 0x29#8, 0x00#8] ++ descBytes descOdd ++ List.replicate 8 0
theorem kgDesc_length : kgDesc.length = 32 := rfl
theorem kgDesc_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((kgDesc.drop (8 * ((i + 3) / 4))).take 8)) ((i + 3) % 4)).toNat =
      descOdd.getD i 0 := by
  decide
shrincs_block kgG2Block := symRun {} kgGlueCode 0x1000#64 4
theorem dataAt_drop {xs ys : List Byte} {base : Nat} {s : MachineState} (h : DataAt (xs ++ ys) base s)
    (hx : xs.length % 8 = 0) : DataAt ys (base + xs.length) s := by
  intro i hi
  have := h (xs.length / 8 + i) (by rw [List.length_append]; omega)
  rw [show base + 8 * (xs.length / 8 + i) = base + xs.length + 8 * i by omega,
    show 8 * (xs.length / 8 + i) = xs.length + 8 * i by omega, ← List.drop_drop, List.drop_left] at this
  exact this
def resetCode : List (BitVec 32) := (kgGenCode.drop 31).take 3
shrincs_block resetBlock := symRun {} resetCode 0x290c#64 3
theorem kg_gen_run {im : Image} (hc : CodeAt im 0x2890#64 kgGenCode) (s : MachineState)
    (hpc : s.pc = 0x2890#64) (hx2 : s.getReg .x2 = W 0xffffe6) (hx10 : s.getReg .x10 = W 0xfff9f0)
    (hD : DataAt kgDesc 0xffffe0 s) :
    ∃ t, Steps im s 5392 7660 t ∧ t.pc = 0x2610#64 ∧ t.getReg .x2 = W 0xfff690 ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 t ∧
      (∀ k : Word, k.toNat < 0xfff9f0 ∨ 0x1000000 ≤ k.toNat → t.getMem k = s.getMem k) := by
  have hmem := mem24
  have hcT : CodeAt im 0x28a0#64 tabBody := CodeAt.sub hc 4 27 (by decide)
  have hc3 : CodeAt im 0x2890#64 kgGlueCode := CodeAt.sub hc 0 4 (by decide)
  let u3 := kgG2Block.res.st.toState s (kgG2Block.res.pc.eval s + (0x2890#64 - 0x1000#64))
  have hr3 : Steps im s 4 4 u3 := symRun_reloc kgG2Block (by decide) hc3 s hpc trivial
  have hu3_pc : u3.pc = 0x28a0#64 := by simp only [u3, SymState.toState_pc, kgG2Block.res, E.eval]; rfl
  have hu3_pres : RegsPreserved [.x12, .x13, .x30, .x31] s u3 := SymState.regsPreserved rfl s _
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu3_12 : u3.getReg .x12 = W 42 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_13 : u3.getReg .x13 = W 7 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_30 : u3.getReg .x30 = W 32768 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_31 : u3.getReg .x31 = W 72 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hdesc : ∀ i < 9, (u3.getHalfword (W (0xffffe6 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u3.getHalfword (W (0xffffe6 + 2 * i)) = s.getHalfword (W (0xffffe0 + 2 * (i + 3))) := by
      unfold MachineState.getHalfword
      rw [hu3_mem, show 0xffffe6 + 2 * i = 0xffffe0 + 2 * (i + 3) by omega]
    rw [e0, half_of_dataAt hD (by decide) (by rw [kgDesc_length]; decide) (i + 3) (by rw [kgDesc_length]; omega),
      kgDesc_halves i hi]
  obtain ⟨u5, hr5, hu5_pc, hw5, -, -, -⟩ :=
    tab_body_run hcT (m := 7) (w := 43) (base := 0xfff9f0) (dp := 0xffffe6) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u3 hu3_pc
      (by rw [hu3_pres .x2 (by decide), hx2])
      (by rw [hu3_pres .x10 (by decide), hx10])
      hu3_12 hu3_13 hu3_30 hu3_31 hdesc
  have hu5_pc' : u5.pc = 0x290c#64 := by rw [hu5_pc]; rfl
  have hdr : CodeAt im 0x290c#64 resetCode := CodeAt.sub hc 31 3 (by decide)
  have hj2 := symRun_sound resetBlock hdr u5 hu5_pc' trivial
  let v := resetBlock.res.toState u5
  have hmem6 : ∀ q, v.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
  refine ⟨v, Steps.of_eq (hr3.trans (hr5.trans hj2))
    (by rw [show resetBlock.res.steps = 3 from rfl]; unfold tabBodySteps; norm_num)
    (by rw [show resetBlock.res.cycles = 3 from rfl]; unfold tabBodyCycles; norm_num), rfl, rfl,
    ?_, ?_⟩
  · intro i hi
    rw [hmem6, ← tabWords_odd3]
    rw [← tabWords_odd3] at hi
    exact dataAt_of_cells (t := u5) hw5.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    have hk5 : u5.getMem k = u3.getMem k := by
      refine hw5.keys k ?_
      rw [tabCells_length _ _ _ (by decide)]
      change k.toNat < 0xfff9f0 ∨ 0x1000000 ≤ k.toNat
      omega
    rw [hmem6, hk5, hu3_mem]
end ShrincsGolfCandidate.S2769.Machine.FoldGen
