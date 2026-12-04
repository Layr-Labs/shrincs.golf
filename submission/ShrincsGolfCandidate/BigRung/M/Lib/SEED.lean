/-
M.Lib.SEED (MLIB). The chain-seed routine SEED (CONTRACTS.md 5, level t5; 14 instructions, link t5; sign,
keygen), shared by the images that contain it. Code: `CB[0] := a0; CB[8] := a1; CB[16..47] := sk (the four
doublewords at SK); a0 := CB; a1 := 64; HC; return`.

Contract (`contract`): from an even return address in t5: 22 steps, 151 cycles, ONE oracle input
`query s = queryOfWords 0 [a0, a1, sk0, sk1, sk2, sk3, CB[48], CB[56]]` (the seed format; with the CB
invariant `CB[48..63] = 0` it is the OSEED / FSEED input), and `Post`: CB = `[a0, a1, T129(answer) in
normal form, CB[48], CB[56]]`, nothing else written, registers preserved except t0, t1, a0, a1, a2, t6.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.HC

namespace ShrincsGolfCandidate.BigRung.M.Lib.SEED

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Base
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region CB)

/-- The path equations of one instance of SEED (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  hc : HC.Blocks image
  /-- The stores and the call `jal t6, HC` (13 instructions). -/
  call : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 13 13 t ∧ t.pc = hc.entry ∧
    t.getReg .x31 = entry + 52 ∧ t.getReg .x10 = 0x80 ∧ t.getReg .x11 = 64 ∧
    (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 0xa8 then s.getMem 0x38 else if a = 0xa0 then s.getMem 0x30 else
      if a = 0x98 then s.getMem 0x28 else if a = 0x90 then s.getMem 0x20 else
      if a = 0x88 then s.getReg .x11 else if a = 0x80 then s.getReg .x10 else s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 52 → fetch image s = some (.base (.JALR .x0 .x30 0))
  link_even : (entry + 52).toNat % 2 = 0

/-- The seed-format input words. -/
def seedWords (s : MachineState) : List Word :=
  [s.getReg .x10, s.getReg .x11, s.getMem 0x20, s.getMem 0x28, s.getMem 0x30, s.getMem 0x38,
    s.getMem 0xb0, s.getMem 0xb8]

/-- The oracle input of SEED. -/
def query (s : MachineState) : Query := queryOfWords 0 (seedWords s)

/-- What SEED leaves, for the answer `a`. -/
structure Post (a : BitVec 256) (s t : MachineState) : Prop where
  cb : cbWords t = [s.getReg .x10, s.getReg .x11, a.extractLsb' 0 64, a.extractLsb' 64 64,
    a.extractLsb' 128 64 &&& 1#64, 0, s.getMem 0xb0, s.getMem 0xb8]
  frame : Frame s t CB
  regs : RegsPreserved s t [.x5, .x6, .x10, .x11, .x12, .x31]

def Pre (s : MachineState) : Prop := (s.getReg .x30).toNat % 2 = 0

/-- **SEED**: 22 instructions, 151 cycles, one oracle input `query s`. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) :
    Routine H image B.entry .x30 Pre (fun _ => 22) (fun _ => 151) (fun s => [query s])
      (fun s t => Post (H (query s)) s t) := by
  intro s hpc hp
  obtain ⟨s₁, hst₁, hpc₁, h31, h10, h11, hreg₁, hmem₁⟩ := B.call s hpc
  have r₁ := Reaches.of_steps (H := H) hst₁
  have hpre : HC.Pre s₁ := ⟨h11, by rw [h10]; rfl, by rw [h10]; decide, by rw [h31]; exact B.link_even⟩
  obtain ⟨s₂, r₂, hpc₂, hpost⟩ := (HC.contract B.hc H).call r₁ hpc₁ hpre
  have hq : HC.query s₁ = query s := by
    simp only [HC.query, query, h10]
    congr 1
    simp only [MachineState.readWords, hmem₁, seedWords]
    rfl
  rw [h31] at hpc₂
  have r₃ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret s₂ hpc₂))
  refine ⟨_, (r₂.trans r₃).of_eq rfl rfl (by simp [hq]), ?_, ?_⟩
  · show (s₂.getReg .x30 &&& ~~~1#64) = _
    rw [hpost.regs .x30 (by decide), hreg₁ .x30 (by decide) (by decide) (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hp
  · rw [hq] at hpost
    have hm : ∀ a, ¬ (CB.sub 16 32).contains a → s₂.getMem a = s₁.getMem a := hpost.frame
    refine ⟨?_, ?_, ?_⟩
    · show [s₂.getMem 0x80, s₂.getMem 0x88, s₂.getMem 0x90, s₂.getMem 0x98, s₂.getMem 0xa0,
        s₂.getMem 0xa8, s₂.getMem 0xb0, s₂.getMem 0xb8] = _
      rw [hm 0x80 (by decide), hm 0x88 (by decide), hm 0xb0 (by decide), hm 0xb8 (by decide),
        hpost.w0, hpost.w1, hpost.w2, hpost.w3, hmem₁, hmem₁, hmem₁, hmem₁]
      simp
    · intro a ha
      show s₂.getMem a = _
      have hsub : ¬ (CB.sub 16 32).contains a := fun h => ha (Region.contains_of_subset (by decide) h)
      rw [hm a hsub, hmem₁]
      repeat rw [if_neg (by rintro rfl; exact ha (by decide))]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h5, h6, h10', h11', h12, h31'⟩ := hr
      show s₂.getReg r = _
      rw [hpost.regs r (by simp [h5, h6, h12]), hreg₁ r h6 h10' h11' h31']

end ShrincsGolfCandidate.BigRung.M.Lib.SEED

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.SEED.contract
