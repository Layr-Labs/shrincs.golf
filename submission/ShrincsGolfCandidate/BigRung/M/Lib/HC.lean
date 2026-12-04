/-
M.Lib.HC (MLIB). The 129-bit hash wrapper HC (CONTRACTS.md 5, leaves; 8 instructions, link t6, one HASH
site), shared by the three images. Code:

    +0  li t0, 0          +4  li a2, CB+16      +8  ecall (HASH a0, a1 -> CB+16)
    +12 ld t1, CB+32      +16 andi t1, t1, 1    +20 sd t1, CB+32      +24 sd zero, CB+40
    +28 jalr zero, 0(t6)

Contract (`contract`): from `a1 = 64`, `a0` 8-aligned with 64 bytes in memory, an even return address:
8 steps, 137 cycles, ONE oracle input `query s` (the 64 bytes at `a0`, as `queryOfWords 0`), and `Post`:
CB[16..47] = `T129(answer)` in normal form (`Post.value`), nothing else written, registers preserved
except t0 (= 0), t1, a2 (= CB+16).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib.HC

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Base
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region CB writeHash_getMem
  read129 t129 t129_words)

/-- The path equations of one instance of HC (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  /-- `li t0, 0; li a2, CB+16`, stopping at the HASH `ecall`. -/
  pre : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 2 2 t ∧
    fetch image t = some (.base .ECALL) ∧ t.pc = entry + 8 ∧ t.getReg .x5 = 0 ∧ t.getReg .x12 = 0x90 ∧
    (∀ r, r ≠ .x5 → r ≠ .x12 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  /-- The normalisation after the HASH, stopping at the return. -/
  post : ∀ s : MachineState, s.pc = entry + 12 → ∃ t, Steps image s 4 4 t ∧ t.pc = entry + 28 ∧
    (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 168 then 0 else if a = 160 then s.getMem 160 &&& 1#64 else s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 28 → fetch image s = some (.base (.JALR .x0 .x31 0))
  /-- The return address lies past the HASH (a fact of the literal `entry`). -/
  pc12 : entry + 8 + 4 = entry + 12

/-- The oracle input of HC: the 64 bytes at `a0`, one block. -/
def query (s : MachineState) : Query := queryOfWords 0 (s.readWords (s.getReg .x10) 8)

/-- What HC leaves, for the answer `a`. -/
structure Post (a : BitVec 256) (s t : MachineState) : Prop where
  w0 : t.getMem 0x90 = a.extractLsb' 0 64
  w1 : t.getMem 0x98 = a.extractLsb' 64 64
  w2 : t.getMem 0xa0 = a.extractLsb' 128 64 &&& 1#64
  w3 : t.getMem 0xa8 = 0
  frame : Frame s t (CB.sub 16 32)
  regs : RegsPreserved s t [.x5, .x6, .x12]
  t0 : t.getReg .x5 = 0
  a2 : t.getReg .x12 = 0x90

/-- The value field after HC is `T129` of the answer. -/
theorem Post.value {a : BitVec 256} {s t : MachineState} (h : Post a s t) : read129 t 0x90 = t129 a := by
  rw [← t129_words]
  simp only [read129, ShrincsGolfCandidate.BigRung.Rv.read128]
  rw [show (0x90 : Word) + 16 = 0xa0 from rfl, show (0x90 : Word) + 8 = 0x98 from rfl, h.w0, h.w1, h.w2]

/-- Preconditions: `a1 = 64`, `a0` 8-aligned with its 64 bytes in memory, an even return address. -/
structure Pre (s : MachineState) : Prop where
  a1 : s.getReg .x11 = 64
  a0_align : (s.getReg .x10).toNat % 8 = 0
  a0_range : (s.getReg .x10).toNat + 64 ≤ MEMORY_BYTES
  link : (s.getReg .x31).toNat % 2 = 0

/-- **HC**: 8 instructions, 137 cycles, one oracle input `query s`. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x31 Pre (fun _ => 8) (fun _ => 137) (fun s => [query s])
      (fun s t => Post (H (query s)) s t) := by
  intro s hpc hp
  obtain ⟨s₁, hst₁, hf, hpc₁, h5, h12, hreg₁, hmem₁⟩ := B.pre s hpc
  have h10 : s₁.getReg .x10 = s.getReg .x10 := hreg₁ .x10 (by decide) (by decide)
  have h11 : s₁.getReg .x11 = s.getReg .x11 := hreg₁ .x11 (by decide) (by decide)
  have hv : hashArgumentsValid s₁ = true := by
    have := hp.a0_range
    simp only [hashArgumentsValid, h10, h11, h12, hp.a1, hp.a0_align, rangeValid, MEMORY_BYTES] at this ⊢
    simp; omega
  have hq : hashInput s₁ = query s := by
    rw [hashInput_eq_words s₁ 0 (by rw [h11, hp.a1]; rfl) (by decide)
      (by rw [h10]; exact hp.a0_align), h10]
    simp only [query]
    congr 1
    exact ShrincsGolfCandidate.BigRung.Rv.readWords_congr _ _ (fun j _ => hmem₁ _)
  have r₁ := Reaches.of_steps (H := H) hst₁
  have r₂ := Reaches.hash (H := H) hf h5 hv
  set s₂ := writeHash s₁ (H (hashInput s₁)) with hs₂
  have hpc₂ : s₂.pc = B.entry + 12 := by
    rw [hs₂, ShrincsGolfCandidate.BigRung.Rv.writeHash_pc, hpc₁, B.pc12]
  obtain ⟨s₃, hst₃, hpc₃, hreg₃, hmem₃⟩ := B.post s₂ hpc₂
  have r₃ := Reaches.of_steps (H := H) hst₃
  have r₄ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret s₃ hpc₃))
  refine ⟨_, ((r₁.trans r₂).trans r₃).trans r₄ |>.of_eq rfl ?_ ?_, ?_, ?_⟩
  · simp [hq, Query.blocks, query, queryOfWords, ORACLE_QUERY_RISCV_CYCLES]
  · simp [hq]
  · show (s₃.getReg .x31 &&& ~~~1#64) = _
    rw [hreg₃ .x31 (by decide), hs₂, ShrincsGolfCandidate.BigRung.Rv.writeHash_getReg,
      hreg₁ .x31 (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp.link
  · have hw : ∀ j < 4, s₂.getMem (0x90 + BitVec.ofNat 64 (8 * j)) =
        (H (query s)).extractLsb' (64 * j) 64 := by
      intro j hj
      rw [← h12, hs₂, writeHash_getMem _ _ j hj, hq]
    have hfr := ShrincsGolfCandidate.BigRung.Rv.writeHash_frame s₁ (H (hashInput s₁))
      (by rw [h12]; decide)
    rw [h12] at hfr
    have hreg : ∀ r, r ≠ .x6 → (s₃.setPC (s₃.getReg .x31 &&& ~~~1#64)).getReg r = s₁.getReg r := by
      intro r h6
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hreg₃ r h6, hs₂,
        ShrincsGolfCandidate.BigRung.Rv.writeHash_getReg]
    have hmem : ∀ a, (s₃.setPC (s₃.getReg .x31 &&& ~~~1#64)).getMem a =
        if a = 168 then 0 else if a = 160 then s₂.getMem 160 &&& 1#64 else s₂.getMem a := by
      intro a
      rw [ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hmem₃]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem]; simpa using hw 0 (by decide)
    · rw [hmem]; simpa using hw 1 (by decide)
    · rw [hmem]; simpa using congrArg (· &&& 1#64) (hw 2 (by decide))
    · rw [hmem]; simp
    · intro a ha
      have h168 : a ≠ 168 := by rintro rfl; exact ha (by decide)
      have h160 : a ≠ 160 := by rintro rfl; exact ha (by decide)
      rw [hmem, if_neg h168, if_neg h160, hfr a ha, hmem₁]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hreg r hr.2.1, hreg₁ r hr.1 hr.2.2]
    · rw [hreg _ (by decide), h5]
    · rw [hreg _ (by decide), h12]

end ShrincsGolfCandidate.BigRung.M.Lib.HC

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.HC.contract
