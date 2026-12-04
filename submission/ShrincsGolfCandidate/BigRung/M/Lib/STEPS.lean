/-
M.Lib.STEPS (MLIB). The chain-step loop STEPS (CONTRACTS.md 5, level t5; 10 instructions, link t5),
shared by the three images (INFRA validated it on the verify image: `Rv.Validate.STEPS`). Code:

    +0 li a0, CB   +4 li a1, 64   +8 loop: beq a3, zero, end   +12 jal t6, HC
    +16 ld t2, CB+8   +20 addi t2, t2, 256   +24 sd t2, CB+8   +28 addi a3, a3, -1   +32 j loop
    +36 end: jalr zero, 0(t5)

Contract (`contract`): from an even return address in t5, with `n = a3`: `4 + 15 n` steps,
`4 + 144 n` cycles, the `n` chain-step inputs `stepInputs H (cbWords s) n` in order, and `Post`: the chain
buffer advanced `n` steps (`(stepCB H)^[n]`), `a3 = 0`, nothing written outside CB; registers preserved
except t0, t1, t2, a0 (= CB), a1 (= 64), a2, a3, t6.
-/
import ShrincsGolfCandidate.BigRung.M.Lib.HC

namespace ShrincsGolfCandidate.BigRung.M.Lib.STEPS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Base
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved Frame Region CB)

/-- The path equations of one instance of STEPS (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  hc : HC.Blocks image
  init : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 8 ∧
    t.getReg .x10 = 0x80 ∧ t.getReg .x11 = 64 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  head : ∀ s : MachineState, s.pc = entry + 8 → fetch image s = some (.base (.BEQ .x13 .x0 0x1c))
  call : ∀ s : MachineState, s.pc = entry + 12 → ∃ t, Steps image s 1 1 t ∧ t.pc = hc.entry ∧
    t.getReg .x31 = entry + 16 ∧ (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  back : ∀ s : MachineState, s.pc = entry + 16 → ∃ t, Steps image s 5 5 t ∧ t.pc = entry + 8 ∧
    t.getReg .x13 = s.getReg .x13 + 0xffffffffffffffff ∧
    (∀ r, r ≠ .x7 → r ≠ .x13 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 136 then s.getMem 136 + 256 else s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 36 → fetch image s = some (.base (.JALR .x0 .x30 0))
  pcExit : entry + 8 + 0x1c = entry + 36
  pcBody : entry + 8 + 4 = entry + 12
  link_even : (entry + 16).toNat % 2 = 0

/-- One chain step on the buffer: hash the 64 bytes, leave `T129` of the answer in normal form, advance
the position field (`CB[8] += 256`). -/
def stepCB (H : Hash) (ws : List Word) : List Word :=
  let a := H (queryOfWords 0 ws)
  [ws.getD 0 0, ws.getD 1 0 + 256, a.extractLsb' 0 64, a.extractLsb' 64 64,
    a.extractLsb' 128 64 &&& 1#64, 0, ws.getD 6 0, ws.getD 7 0]

/-- The oracle inputs of `n` steps from the buffer `ws`. -/
def stepInputs (H : Hash) (ws : List Word) (n : ℕ) : List Query :=
  (List.range n).map fun j => queryOfWords 0 ((stepCB H)^[j] ws)

/-- The number of chain steps asked for: `a3`. -/
def count (s : MachineState) : ℕ := (s.getReg .x13).toNat

def Pre (s : MachineState) : Prop := (s.getReg .x30).toNat % 2 = 0

/-- What STEPS leaves. -/
structure Post (H : Hash) (s t : MachineState) : Prop where
  cb : cbWords t = (stepCB H)^[count s] (cbWords s)
  a3 : t.getReg .x13 = 0
  frame : Frame s t CB
  regs : RegsPreserved s t [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x31]
  a0 : t.getReg .x10 = 0x80
  a1 : t.getReg .x11 = 64

section
variable {image : Image} (B : Blocks image)

/-- The loop head `beq a3, zero, end`. -/
theorem head_steps (s : MachineState) (hpc : s.pc = B.entry + 8) :
    Steps image s 1 1 (s.setPC (if s.getReg .x13 = 0 then B.entry + 36 else B.entry + 12)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.head s hpc)
    (show classify (.base (.BEQ .x13 .x0 0x1c)) = some (.branch .eq .x13 .x0 28) from rfl) rfl
  rw [hpc, B.pcExit, B.pcBody] at h
  convert h using 2
  have hx0 : s.getReg .x0 = 0 := rfl
  by_cases h0 : s.getReg .x13 = 0 <;> simp [h0, hx0, CmpOp.eval]

/-- What the loop keeps at its head. -/
structure Head (L : Word) (t : MachineState) : Prop where
  pc : t.pc = B.entry + 8
  a0 : t.getReg .x10 = 0x80
  a1 : t.getReg .x11 = 64
  link : t.getReg .x30 = L

theorem iteration (H : Hash) (L : Word) (t : MachineState) (ht : Head B L t) (hn : t.getReg .x13 ≠ 0) :
    ∃ u, Reaches H image t u 15 144 [queryOfWords 0 (cbWords t)] ∧ Head B L u ∧
      u.getReg .x13 = t.getReg .x13 + 0xffffffffffffffff ∧ cbWords u = stepCB H (cbWords t) ∧
      Frame t u CB ∧ RegsPreserved t u [.x5, .x6, .x7, .x12, .x13, .x31] := by
  have r₁ := Reaches.of_steps (H := H) (head_steps B t ht.pc)
  rw [if_neg hn] at r₁
  obtain ⟨t₂, hst₂, hpc₂, h31, hreg₂, hmem₂⟩ := B.call (t.setPC (B.entry + 12)) rfl
  have r₂ := Reaches.of_steps (H := H) hst₂
  have hreg₂' : ∀ r, r ≠ .x31 → t₂.getReg r = t.getReg r := fun r h => by
    rw [hreg₂ r h]; rfl
  have hpre : HC.Pre t₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hreg₂' _ (by decide)]; exact ht.a1
    · rw [hreg₂' _ (by decide), ht.a0]; rfl
    · rw [hreg₂' _ (by decide), ht.a0]; decide
    · rw [h31]; exact B.link_even
  obtain ⟨t₃, r₃, hpc₃, hpost⟩ := (HC.contract B.hc H).call (r₁.trans r₂) hpc₂ hpre
  have hq : HC.query t₂ = queryOfWords 0 (cbWords t) := by
    simp only [HC.query, hreg₂' _ (show Reg.x10 ≠ .x31 by decide), ht.a0, cbWords]
    congr 1
    exact ShrincsGolfCandidate.BigRung.Rv.readWords_congr _ _ (fun j _ => by rw [hmem₂]; rfl)
  rw [h31] at hpc₃
  obtain ⟨t₄, hst₄, hpc₄, h13, hreg₄, hmem₄⟩ := B.back t₃ hpc₃
  have r₄ := Reaches.of_steps (H := H) hst₄
  have hreg₃ : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x12 → r ≠ .x31 → t₃.getReg r = t.getReg r := by
    intro r h5 h6 h12 h31
    rw [hpost.regs r (by simp [h5, h6, h12]), hreg₂' r h31]
  have hmem₃ : ∀ a, ¬ (CB.sub 16 32).contains a → t₃.getMem a = t.getMem a := fun a ha => by
    rw [hpost.frame a ha, hmem₂]; rfl
  refine ⟨t₄, (r₃.trans r₄).of_eq rfl rfl (by simp [hq]), ⟨hpc₄, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hreg₄ _ (by decide) (by decide), hreg₃ _ (by decide) (by decide) (by decide) (by decide), ht.a0]
  · rw [hreg₄ _ (by decide) (by decide), hreg₃ _ (by decide) (by decide) (by decide) (by decide), ht.a1]
  · rw [hreg₄ _ (by decide) (by decide), hreg₃ _ (by decide) (by decide) (by decide) (by decide), ht.link]
  · rw [h13, hreg₃ _ (by decide) (by decide) (by decide) (by decide)]
  · rw [cbWords_eq, cbWords_eq]
    simp only [hmem₄, stepCB]
    simp only [show ¬ (0x80 : Word) = 136 from by decide, show ¬ (0x90 : Word) = 136 from by decide,
      show ¬ (0x98 : Word) = 136 from by decide, show ¬ (0xa0 : Word) = 136 from by decide,
      show ¬ (0xa8 : Word) = 136 from by decide, show ¬ (0xb0 : Word) = 136 from by decide,
      show ¬ (0xb8 : Word) = 136 from by decide, if_true, if_false,
      hpost.w0, hpost.w1, hpost.w2, hpost.w3]
    rw [hmem₃ 0x80 (by decide), hmem₃ 136 (by decide), hmem₃ 0xb0 (by decide), hmem₃ 0xb8 (by decide), hq,
      cbWords_eq]
    rfl
  · intro a ha
    have h136 : a ≠ 136 := by rintro rfl; exact ha (by decide)
    rw [hmem₄, if_neg h136]
    exact hmem₃ a (fun h => ha (Region.contains_of_subset (by decide) h))
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h5, h6, h7, h12, h13', h31'⟩ := hr
    rw [hreg₄ r h7 h13', hreg₃ r h5 h6 h12 h31']

/-- The loop invariant at the head, with the costs and trace accumulated since the head. -/
def Inv (H : Hash) (s : MachineState) (t : MachineState) (k c : ℕ) (qs : List Query) : Prop :=
  ∃ i, i ≤ count s ∧ Head B (s.getReg .x30) t ∧ count t = count s - i ∧
    cbWords t = (stepCB H)^[i] (cbWords s) ∧ k = 15 * i ∧ c = 144 * i ∧
    qs = stepInputs H (cbWords s) i ∧ Frame s t CB ∧ RegsPreserved s t [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x31]

/-- **STEPS**: `4 + 15 n` instructions, `4 + 144 n` cycles, the `n` chain-step inputs in order. -/
theorem contract (H : Hash) :
    Routine H image B.entry .x30 Pre (fun s => 4 + 15 * count s) (fun s => 4 + 144 * count s)
      (fun s => stepInputs H (cbWords s) (count s)) (Post H) := by
  intro s hpc hpre
  obtain ⟨s₀, hst₀, hpc₀, h10, h11, hreg₀, hmem₀⟩ := B.init s hpc
  have r₀ := Reaches.of_steps (H := H) hst₀
  have hcb₀ : cbWords s₀ = cbWords s := by
    simp only [cbWords]; exact ShrincsGolfCandidate.BigRung.Rv.readWords_congr _ _ (fun j _ => hmem₀ _)
  have hinit : Inv B H s₀ s₀ 0 0 [] :=
    ⟨0, Nat.zero_le _, ⟨hpc₀, h10, h11, rfl⟩, by simp, rfl, rfl, rfl, by simp [stepInputs],
      ShrincsGolfCandidate.BigRung.Rv.Frame.refl _ _, fun _ _ => rfl⟩
  obtain ⟨t, k, c, qs, rl, ⟨i, hi, ht, hcnt, hcb, hk, hc, hqs, hfr, hrg⟩, hdone⟩ :=
    Reaches.loop (Inv B H s₀) (fun t => t.getReg .x13 = 0) count hinit
      (by
        intro t k c qs _ ⟨i, hi, ht, hcnt, hcb, hk, hc, hqs, hfr, hrg⟩ hnd
        obtain ⟨u, ru, hu, hx13, hcbu, hfru, hrgu⟩ := iteration B H _ t ht hnd
        have hcu : count u = count t - 1 := by simp only [count, hx13]; exact toNat_sub_one _ hnd
        have hpos : count t ≠ 0 := fun e => hnd (BitVec.eq_of_toNat_eq (by simpa [count] using e))
        refine ⟨u, 15, 144, _, ru, ⟨i + 1, by omega, hu, by omega, ?_, by omega, by omega, ?_,
          hfr.trans hfru, ?_⟩, by omega⟩
        · rw [hcbu, hcb, Function.iterate_succ_apply']
        · rw [hqs, stepInputs, stepInputs, List.range_succ, List.map_append, hcb]
          rfl
        · intro r hr
          rw [hrgu r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)), hrg r hr])
  have hc0 : count s₀ = count s := by
    simp only [count, hreg₀ .x13 (by decide) (by decide)]
  have hin : i = count s₀ := by
    have : count t = 0 := by simp [count, hdone]
    omega
  subst hin
  have r₁ := Reaches.of_steps (H := H) (head_steps B t ht.pc)
  rw [if_pos hdone] at r₁
  have r₂ := Reaches.of_steps (H := H)
    (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret (t.setPC (B.entry + 36)) rfl))
  have hl : s₀.getReg .x30 = s.getReg .x30 := hreg₀ .x30 (by decide) (by decide)
  refine ⟨_, (((r₀.trans rl).trans r₁).trans r₂).of_eq ?_ ?_ ?_, ?_, ?_⟩
  · beta_reduce; rw [hk, hc0]; omega
  · beta_reduce; rw [hc, hc0]; omega
  · rw [hqs, hcb₀, hc0]; simp
  · show ((t.setPC (B.entry + 36)).getReg .x30 &&& ~~~1#64) = _
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, ht.link, hl]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hpre
  · refine ⟨?_, hdone, ?_, ?_, ?_, ?_⟩
    · show cbWords t = _; rw [hcb, hcb₀, hc0]
    · intro a ha; show t.getMem a = s.getMem a; rw [hfr a ha, hmem₀]
    · intro r hr
      show t.getReg r = s.getReg r
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hrg r (by simp; tauto), hreg₀ r hr.2.2.2.1 hr.2.2.2.2.1]
    · show t.getReg .x10 = _; exact ht.a0
    · show t.getReg .x11 = _; exact ht.a1

end

end ShrincsGolfCandidate.BigRung.M.Lib.STEPS

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.STEPS.contract
