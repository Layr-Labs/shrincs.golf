/-
M.Dig.UTUPLE (MLIB). `UNRANK_TUPLE` of SPEC 5.1 (CONTRACTS.md 5, leaves; 20 instructions, link t6; sign,
verify). In: a0 = rho < cnt(r, w, e), a1 = r, a2 = table (row r' at `a2 + 64 r'`, halfword `e'` =
`cnt(r', w, e')`), a3 = e, a4 = out. Code (offsets from the entry):

    +0 t1 := ((a1 - 1) << 6) + a2          +12 T: beq a1, zero, END        +16 t2 := 0
    +20 V: t3 := ((a3 - t2) << 1) + t1     +32 lhu t3, 0(t3)               +36 bltu a0, t3, VEND
    +40 a0 -= t3; t2 += 1; j V             +52 VEND: sb t2, 0(a4)
    +56 a4 += 1; a3 -= t2; t1 -= 64; a1 -= 1; j T                          +76 END: jalr zero, 0(t6)

Contract (`contract`, for any radix `w` and any table holding the counts it reads): out[i] =
`unrankTuple r w e rho i` for `i < r`; exactly `5 + 13 r + 8 e` steps and as many cycles (the inner
loop runs `e + r` tests in total: the digits sum to `e`); every other byte and every doubleword that
holds no output byte unchanged; registers preserved except a0, a1, a3, a4, t1..t3.
The `lhu` and `sb` (unaligned symbolic bases) are stepped by hand (`M.Lib.Bytes`).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Bytes
import ShrincsGolfCandidate.BigRung.Spec.Tuples

namespace ShrincsGolfCandidate.BigRung.M.Dig.UTUPLE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved)
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec (cnt cntTerm scan unrankTuple scan_spec)

/-- The path equations of one instance of UTUPLE (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  init : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 12 ∧
    t.getReg .x6 = ((s.getReg .x11 + 0xffffffffffffffff) <<< 6) + s.getReg .x12 ∧
    (∀ r, r ≠ .x6 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  head : ∀ s : MachineState, s.pc = entry + 12 → fetch image s = some (.base (.BEQ .x11 .x0 0x40))
  outer : ∀ s : MachineState, s.pc = entry + 16 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 20 ∧
    t.getReg .x7 = 0 ∧ (∀ r, r ≠ .x7 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  inner : ∀ s : MachineState, s.pc = entry + 20 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 32 ∧
    t.getReg .x28 = ((s.getReg .x13 - s.getReg .x7) <<< 1) + s.getReg .x6 ∧
    (∀ r, r ≠ .x28 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  lhu : ∀ s : MachineState, s.pc = entry + 32 → fetch image s = some (.base (.LHU .x28 .x28 0))
  test : ∀ s : MachineState, s.pc = entry + 36 → fetch image s = some (.base (.BLTU .x10 .x28 0x10))
  back : ∀ s : MachineState, s.pc = entry + 40 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 20 ∧
    t.getReg .x7 = s.getReg .x7 + 1 ∧ t.getReg .x10 = s.getReg .x10 - s.getReg .x28 ∧
    (∀ r, r ≠ .x7 → r ≠ .x10 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  sb : ∀ s : MachineState, s.pc = entry + 52 → fetch image s = some (.base (.SB .x14 .x7 0))
  next : ∀ s : MachineState, s.pc = entry + 56 → ∃ t, Steps image s 5 5 t ∧ t.pc = entry + 12 ∧
    t.getReg .x6 = s.getReg .x6 + 0xffffffffffffffc0 ∧ t.getReg .x11 = s.getReg .x11 + 0xffffffffffffffff ∧
    t.getReg .x13 = s.getReg .x13 - s.getReg .x7 ∧ t.getReg .x14 = s.getReg .x14 + 1 ∧
    (∀ r, r ≠ .x6 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 76 → fetch image s = some (.base (.JALR .x0 .x31 0))
  pcEnd : entry + 12 + 0x40 = entry + 76
  pcOuter : entry + 12 + 4 = entry + 16
  pcTest : entry + 32 + 4 = entry + 36
  pcVend : entry + 36 + 0x10 = entry + 52
  pcBack : entry + 36 + 4 = entry + 40
  pcNext : entry + 52 + 4 = entry + 56

/-- `unrankTuple`, as a function of a natural index (0 out of range). -/
def ut (r w e ρ i : ℕ) : ℕ := if h : i < r then unrankTuple r w e ρ ⟨i, h⟩ else 0

def rr (s : MachineState) : ℕ := (s.getReg .x11).toNat
def ee (s : MachineState) : ℕ := (s.getReg .x13).toNat
def rho (s : MachineState) : ℕ := (s.getReg .x10).toNat

/-- Precondition, for the radix `w`. -/
structure Pre (w : ℕ) (s : MachineState) : Prop where
  rho : rho s < cnt (rr s) w (ee s)
  table_align : (s.getReg .x12).toNat % 8 = 0
  range : (s.getReg .x12).toNat + 64 * rr s + 2 * ee s ≤ MEMORY_BYTES + 62
  out_below : (s.getReg .x14).toNat + rr s ≤ (s.getReg .x12).toNat
  table : ∀ r' < rr s, ∀ e' ≤ ee s,
    s.getHalfword (s.getReg .x12 + BitVec.ofNat 64 (64 * r' + 2 * e')) = BitVec.ofNat 16 (cnt r' w e')
  fits : ∀ r' < rr s, ∀ e' ≤ ee s, cnt r' w e' < 2 ^ 16
  link : (s.getReg .x31).toNat % 2 = 0

/-- What UTUPLE leaves. -/
structure Post (w : ℕ) (s t : MachineState) : Prop where
  out : ∀ i < rr s, t.getByte (s.getReg .x14 + BitVec.ofNat 64 i) = BitVec.ofNat 8 (ut (rr s) w (ee s) (rho s) i)
  bytes : ∀ a : Word, (∀ i < rr s, a.toNat ≠ (s.getReg .x14).toNat + i) → t.getByte a = s.getByte a
  mem : ∀ x : Word, (∀ i < rr s, x ≠ alignToDword (s.getReg .x14 + BitVec.ofNat 64 i)) → t.getMem x = s.getMem x
  regs : RegsPreserved s t [.x6, .x7, .x10, .x11, .x13, .x14, .x28]

/-! ### Arithmetic helpers -/

theorem toNat_W {n : ℕ} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem add_W_toNat (a : Word) (n : ℕ) (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, toNat_W (by omega), Nat.mod_eq_of_lt h]

/-- One coordinate of `UNRANK_TUPLE`: the digit and the remaining rank. -/
def ustep (n w e ρ : ℕ) : ℕ × ℕ := scan (cntTerm n w e) w ρ 0

theorem ut_zero (n w e ρ : ℕ) :
    ut (n + 1) w e ρ 0 = (ustep n w e ρ).1 := by
  simp [ut, unrankTuple, ustep]

theorem ut_succ (n w e ρ j : ℕ) :
    ut (n + 1) w e ρ (j + 1) =
      ut n w (e - (ustep n w e ρ).1) (ustep n w e ρ).2 j := by
  unfold ut
  by_cases h : j < n
  · rw [dif_pos (by omega), dif_pos h]
    simp only [unrankTuple]
    exact Fin.cons_succ (n := n) (α := fun _ => ℕ) _ _ ⟨j, h⟩
  · rw [dif_neg (by omega), dif_neg h]

/-- The scan of one coordinate stops at a digit `v ≤ e`, `v < w`, with the rest below the next count. -/
theorem scan_facts (n w e ρ : ℕ) (h : ρ < cnt (n + 1) w e) :
    (ustep n w e ρ).1 ≤ e ∧ (ustep n w e ρ).1 < w ∧ (ustep n w e ρ).2 < cnt n w (e - (ustep n w e ρ).1) ∧
      ρ = ∑ u ∈ Finset.Ico 0 (ustep n w e ρ).1, cntTerm n w e u + (ustep n w e ρ).2 := by
  rw [Spec.cnt_succ, Spec.sumTo_eq, Finset.range_eq_Ico] at h
  obtain ⟨-, h2, h3, h4⟩ := scan_spec (cntTerm n w e) w 0 ρ (by simpa using h)
  unfold ustep
  have hve : (scan (cntTerm n w e) w ρ 0).1 ≤ e := by
    by_contra hc; simp only [cntTerm, if_neg hc] at h3; omega
  refine ⟨hve, by simpa using h2, ?_, h4⟩
  simpa only [cntTerm, if_pos hve] using h3

theorem getHalfword_frame {s t : MachineState} {b addr : Word} (hb : b.toNat % 8 = 0)
    (hle : b.toNat ≤ addr.toNat) (hf : ∀ x : Word, b.toNat ≤ x.toNat → t.getMem x = s.getMem x) :
    t.getHalfword addr = s.getHalfword addr := by
  unfold MachineState.getHalfword
  rw [hf]
  rw [align_eq, toNat_W (by have := addr.isLt; omega)]
  omega

section
variable {image : Image} (B : Blocks image) (H : Hash) (w : ℕ)

theorem branch_head (s : MachineState) (hpc : s.pc = B.entry + 12) :
    Steps image s 1 1 (s.setPC (if s.getReg .x11 = 0 then B.entry + 76 else B.entry + 16)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.head s hpc)
    (show classify (.base (.BEQ .x11 .x0 0x40)) = some (.branch .eq .x11 .x0 64) from rfl) rfl
  rw [hpc, B.pcEnd, B.pcOuter] at h
  convert h using 2
  have hx0 : s.getReg .x0 = 0 := rfl
  by_cases h0 : s.getReg .x11 = 0 <;> simp [h0, hx0, CmpOp.eval]

theorem branch_test (s : MachineState) (hpc : s.pc = B.entry + 36) :
    Steps image s 1 1 (s.setPC (if (s.getReg .x10).toNat < (s.getReg .x28).toNat then B.entry + 52
      else B.entry + 40)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.test s hpc)
    (show classify (.base (.BLTU .x10 .x28 0x10)) = some (.branch .ltu .x10 .x28 16) from rfl) rfl
  rw [hpc, B.pcVend, B.pcBack] at h
  convert h using 2
  simp [CmpOp.eval, BitVec.ult]

/-- The facts of the current coordinate, at the outer head. -/
structure Cur (s u : MachineState) (r' e' ρ' : ℕ) : Prop where
  pc : u.pc = B.entry + 12
  r : (u.getReg .x11).toNat = r'
  e : (u.getReg .x13).toNat = e'
  rho : (u.getReg .x10).toNat = ρ'
  t1 : 1 ≤ r' → u.getReg .x6 = s.getReg .x12 + BitVec.ofNat 64 (64 * (r' - 1))
  regs : ∀ x, x ∉ [Reg.x6, .x7, .x10, .x11, .x13, .x14, .x28] → u.getReg x = s.getReg x
  memhi : ∀ x : Word, (s.getReg .x12).toNat ≤ x.toNat → u.getMem x = s.getMem x

/-- **One coordinate** (the outer iteration): `13 + 8 v` steps and cycles, where `v` is the digit. -/
theorem iteration (s u : MachineState) (hs : Pre w s) (r' e' ρ' : ℕ) (hc : Cur B s u (r' + 1) e' ρ')
    (hr : r' + 1 ≤ rr s) (he : e' ≤ ee s) (hρ : ρ' < cnt (r' + 1) w e')
    (hout : (u.getReg .x14).toNat + (r' + 1) ≤ (s.getReg .x12).toNat) :
    ∃ v, Reaches H image u v (13 + 8 * (ustep r' w e' ρ').1) (13 + 8 * (ustep r' w e' ρ').1) [] ∧
      Cur B s v r' (e' - (ustep r' w e' ρ').1) (ustep r' w e' ρ').2 ∧
      v.getReg .x14 = u.getReg .x14 + 1 ∧
      (∀ x : Word, x ≠ alignToDword (u.getReg .x14) → v.getMem x = u.getMem x) ∧
      (∀ a : Word, a.toNat ≠ (u.getReg .x14).toNat → v.getByte a = u.getByte a) ∧
      v.getByte (u.getReg .x14) = BitVec.ofNat 8 (ustep r' w e' ρ').1 := by
  obtain ⟨hve, hvw, hρ'', hsum⟩ := scan_facts r' w e' ρ' hρ
  set p := ustep r' w e' ρ' with hp
  set vs := p.1
  set f := cntTerm r' w e'
  have hlt := hs.range
  simp only [MEMORY_BYTES] at hlt
  -- the head branch falls through
  have hne : u.getReg .x11 ≠ 0 := fun h => by have := hc.r; rw [h] at this; simp at this
  have r₁ := Reaches.of_steps (H := H) (branch_head B u hc.pc)
  rw [if_neg hne] at r₁
  obtain ⟨u₂, hst₂, hpc₂, h7₂, hreg₂, hmem₂⟩ := B.outer (u.setPC (B.entry + 16)) rfl
  have r₂ := Reaches.of_steps (H := H) hst₂
  -- values the inner loop needs
  have ht1 := hc.t1 (by omega)
  have ha2 : u.getReg .x12 = s.getReg .x12 := hc.regs .x12 (by decide)
  -- the table entry of digit candidate `x ≤ e'`
  have hf : ∀ x, x ≤ e' → ∀ t : MachineState, (∀ y : Word, (s.getReg .x12).toNat ≤ y.toNat →
      t.getMem y = s.getMem y) →
      ((t.getHalfword (s.getReg .x12 + BitVec.ofNat 64 (64 * r' + 2 * (e' - x)))).zeroExtend 64).toNat
        = f x := by
    intro x hx t hfr
    rw [getHalfword_frame hs.table_align (by rw [add_W_toNat _ _ (by omega)]; omega) hfr,
      hs.table r' (by omega) (e' - x) (by omega)]
    simp only [f, cntTerm, if_pos hx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := hs.fits r' (by omega) (e' - x) (by omega)
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  -- inner loop invariant at V (pc +20)
  let Inv : MachineState → ℕ → ℕ → List Query → Prop := fun t k c qs =>
    ∃ x, x ≤ vs ∧ t.pc = B.entry + 20 ∧ t.getReg .x7 = BitVec.ofNat 64 x ∧
      (t.getReg .x10).toNat = p.2 + ∑ y ∈ Finset.Ico x vs, f y ∧
      (∀ q, q ≠ .x7 → q ≠ .x10 → q ≠ .x28 → t.getReg q = u.getReg q) ∧
      (∀ a, t.getMem a = u.getMem a) ∧ k = 8 * x ∧ c = 8 * x ∧ qs = []
  -- the address the inner block computes, at candidate x
  have haddr : ∀ t : MachineState, (∀ q, q ≠ .x7 → q ≠ .x10 → q ≠ .x28 → t.getReg q = u.getReg q) →
      ∀ x, x ≤ e' → t.getReg .x7 = BitVec.ofNat 64 x →
      ((t.getReg .x13 - t.getReg .x7) <<< 1) + t.getReg .x6 =
        s.getReg .x12 + BitVec.ofNat 64 (64 * r' + 2 * (e' - x)) := by
    intro t ht x hx h7
    rw [ht .x13 (by decide) (by decide) (by decide), ht .x6 (by decide) (by decide) (by decide), ht1, h7]
    apply BitVec.eq_of_toNat_eq
    have he13 := hc.e
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, he13, toNat_W (by omega),
      add_W_toNat _ _ (by omega), add_W_toNat _ _ (by omega), Nat.shiftLeft_eq]
    have h2 : (2 ^ 64 - x + e') % 2 ^ 64 = e' - x := by
      rw [show 2 ^ 64 - x + e' = (e' - x) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hinit : Inv u₂ 0 0 [] := by
    refine ⟨0, Nat.zero_le _, hpc₂, by rw [h7₂]; rfl, ?_, ?_, hmem₂, rfl, rfl, rfl⟩
    · rw [hreg₂ .x10 (by decide), show (u.setPC (B.entry + 16)).getReg .x10 = u.getReg .x10 from by
        simp, hc.rho, hsum]
      omega
    · intro q h7 h10 h28; rw [hreg₂ q h7]; simp
  obtain ⟨t₃, k₃, c₃, qs₃, rl, ⟨x, hx, hpc₃, h7₃, h10₃, hreg₃, hmem₃, hk₃, hc₃, hq₃⟩, hdone⟩ :=
    Reaches.loop (H := H) Inv (fun t => (t.getReg .x7).toNat = vs) (fun t => vs - (t.getReg .x7).toNat) hinit
      (by
        intro t k c qs _ ⟨x, hx, hpc, h7, h10, hreg, hmem, hk, hc', hq⟩ hnd
        have hx7 : (t.getReg .x7).toNat = x := by rw [h7, toNat_W (n := x) (by omega)]
        have hxv : x < vs := by omega
        obtain ⟨t₁, hst₁, hpc₁, h28₁, hreg₁, hmem₁⟩ := B.inner t hpc
        have hav : accessValid (t₁.getReg .x28 + signExtend12 0) 2 = true := by
          rw [h28₁, haddr t hreg x (by omega) h7]
          have e1 := add_W_toNat (s.getReg .x12) (64 * r' + 2 * (e' - x)) (by omega)
          simp only [show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero, accessValid,
            rangeValid, MEMORY_BYTES, e1]
          have := hs.table_align
          simp; omega
        have st₂ := Steps.lhu (B.lhu t₁ hpc₁) hav
        set t₂ := (t₁.setReg .x28 ((t₁.getHalfword (t₁.getReg .x28 + signExtend12 0)).zeroExtend 64)).setPC
          (t₁.pc + 4)
        have hpc₂ : t₂.pc = B.entry + 36 := by show t₁.pc + 4 = _; rw [hpc₁, B.pcTest]
        have h28 : (t₂.getReg .x28).toNat = f x := by
          simp only [t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
          rw [show (t₁.setReg .x28 _).getReg .x28 = _ from rfl]
          rw [h28₁, haddr t hreg x (by omega) h7, show signExtend12 (0 : BitVec 12) = 0 from rfl,
            add_zero]
          exact hf x (by omega) t₁ (fun y hy => by rw [hmem₁, hmem, hc.memhi y hy])
        have h10₂ : (t₂.getReg .x10).toNat = (t.getReg .x10).toNat := by
          simp only [t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
          rw [show (t₁.setReg .x28 _).getReg .x10 = t₁.getReg .x10 from rfl, hreg₁ .x10 (by decide)]
        have st₃ := branch_test B t₂ hpc₂
        have hge : ¬ (t₂.getReg .x10).toNat < (t₂.getReg .x28).toNat := by
          rw [h10₂, h10, h28, Finset.sum_eq_sum_Ico_succ_bot hxv]; omega
        rw [if_neg hge] at st₃
        obtain ⟨t₄, hst₄, hpc₄, h7₄, h10₄, hreg₄, hmem₄⟩ := B.back (t₂.setPC (B.entry + 40)) rfl
        refine ⟨t₄, 8, 8, [], ((((Reaches.of_steps hst₁).trans (Reaches.of_steps st₂)).trans
          (Reaches.of_steps st₃)).trans (Reaches.of_steps hst₄)).of_eq rfl rfl rfl,
          ⟨x + 1, hxv, hpc₄, ?_, ?_, ?_, ?_, by omega, by omega, by simp [hq]⟩, ?_⟩
        · rw [h7₄]; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, t₂]
          rw [show (t₁.setReg .x28 _).getReg .x7 = t₁.getReg .x7 from rfl, hreg₁ .x7 (by decide), h7]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, toNat_W (n := x) (by omega), toNat_W (n := x + 1) (by omega)]; simp; omega
        · rw [h10₄, BitVec.toNat_sub]
          simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
          have hv := (t.getReg .x10).isLt
          rw [h10₂, h28, h10, Finset.sum_eq_sum_Ico_succ_bot hxv]
          rw [h10, Finset.sum_eq_sum_Ico_succ_bot hxv] at hv
          generalize f x = F at *
          generalize (∑ k ∈ Finset.Ico (x + 1) vs, f k) = S at *
          rw [show 2 ^ 64 - F + (p.2 + (F + S)) = (p.2 + S) + 2 ^ 64 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · intro q h7' h10' h28'
          rw [hreg₄ q h7' h10']; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, t₂]
          rw [show (t₁.setReg .x28 _).getReg q = t₁.getReg q from by cases q <;> first | exact absurd rfl h28' | rfl,
            hreg₁ q h28', hreg q h7' h10' h28']
        · intro a; rw [hmem₄]; simp only [ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, t₂]
          rw [show (t₁.setReg .x28 _).getMem a = t₁.getMem a from rfl, hmem₁, hmem]
        · rw [h7₄]; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, t₂]
          rw [show (t₁.setReg .x28 _).getReg .x7 = t₁.getReg .x7 from rfl, hreg₁ .x7 (by decide), h7]
          rw [BitVec.toNat_add, toNat_W (n := x) (by omega)]; simp; omega)
  have hxv : x = vs := by rw [h7₃, toNat_W (n := x) (by omega)] at hdone; exact hdone
  subst hxv
  -- the exit test: inner block, lhu, branch taken
  obtain ⟨t₁, hst₁, hpc₁, h28₁, hreg₁, hmem₁⟩ := B.inner t₃ hpc₃
  have hav : accessValid (t₁.getReg .x28 + signExtend12 0) 2 = true := by
    rw [h28₁, haddr t₃ hreg₃ vs hve h7₃]
    have e1 := add_W_toNat (s.getReg .x12) (64 * r' + 2 * (e' - vs)) (by omega)
    simp only [show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero, accessValid,
      rangeValid, MEMORY_BYTES, e1]
    have := hs.table_align
    simp; omega
  have st₂ := Steps.lhu (B.lhu t₁ hpc₁) hav
  set t₂ := (t₁.setReg .x28 ((t₁.getHalfword (t₁.getReg .x28 + signExtend12 0)).zeroExtend 64)).setPC
    (t₁.pc + 4)
  have hpc₂ : t₂.pc = B.entry + 36 := by show t₁.pc + 4 = _; rw [hpc₁, B.pcTest]
  have h28 : (t₂.getReg .x28).toNat = f vs := by
    simp only [t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [show (t₁.setReg .x28 _).getReg .x28 = _ from rfl]
    rw [h28₁, haddr t₃ hreg₃ vs hve h7₃, show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero]
    exact hf vs hve t₁ (fun y hy => by rw [hmem₁, hmem₃, hc.memhi y hy])
  have h10₂ : (t₂.getReg .x10).toNat = p.2 := by
    simp only [t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [show (t₁.setReg .x28 _).getReg .x10 = t₁.getReg .x10 from rfl, hreg₁ .x10 (by decide), h10₃]
    simp
  have st₃ := branch_test B t₂ hpc₂
  have hlt' : (t₂.getReg .x10).toNat < (t₂.getReg .x28).toNat := by
    rw [h10₂, h28]; simpa [f, cntTerm, hve] using hρ''
  rw [if_pos hlt'] at st₃
  -- the store
  set t₄ := t₂.setPC (B.entry + 52)
  have h14₄ : t₄.getReg .x14 = u.getReg .x14 := by
    simp only [t₄, t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [show (t₁.setReg .x28 _).getReg .x14 = t₁.getReg .x14 from rfl, hreg₁ .x14 (by decide),
      hreg₃ .x14 (by decide) (by decide) (by decide)]
  have h7₄ : t₄.getReg .x7 = BitVec.ofNat 64 vs := by
    simp only [t₄, t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [show (t₁.setReg .x28 _).getReg .x7 = t₁.getReg .x7 from rfl, hreg₁ .x7 (by decide), h7₃]
  have hsv : accessValid (t₄.getReg .x14 + signExtend12 0) 1 = true := by
    rw [h14₄, show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero]
    simp only [accessValid, rangeValid, MEMORY_BYTES]; simp; omega
  have st₅ := Steps.sb (B.sb t₄ rfl) hsv
  rw [show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero, h14₄, h7₄] at st₅
  set t₅ := (t₄.setByte (u.getReg .x14) ((BitVec.ofNat 64 vs).truncate 8)).setPC (t₄.pc + 4)
  have hpc₅ : t₅.pc = B.entry + 56 := by show B.entry + 52 + 4 = _; rw [B.pcNext]
  obtain ⟨v, hst₆, hpc₆, h6₆, h11₆, h13₆, h14₆, hreg₆, hmem₆⟩ := B.next t₅ hpc₅
  -- registers and memory of the chain t₃ → t₅
  have hregu : ∀ q, q ≠ .x7 → q ≠ .x10 → q ≠ .x28 → t₅.getReg q = u.getReg q := by
    intro q h7 h10 h28
    simp only [t₅, t₄, t₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]
    rw [show (t₁.setReg .x28 _).getReg q = t₁.getReg q from by cases q <;> first | exact absurd rfl h28 | rfl,
      hreg₁ q h28, hreg₃ q h7 h10 h28]
  have h10₅ : (t₅.getReg .x10).toNat = p.2 := by
    simp only [t₅, t₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]; exact h10₂
  have h7₅ : t₅.getReg .x7 = BitVec.ofNat 64 vs := by
    simp only [t₅, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]; exact h7₄
  have hmem₄ : ∀ a, t₄.getMem a = u.getMem a := by
    intro a
    simp only [t₄, t₂, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]
    rw [show (t₁.setReg .x28 _).getMem a = t₁.getMem a from rfl, hmem₁, hmem₃]
  have hmem₅ : ∀ a, a ≠ alignToDword (u.getReg .x14) → t₅.getMem a = u.getMem a := by
    intro a ha
    simp only [t₅, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]
    rw [getMem_setByte _ _ _ _ ha, hmem₄]
  have hbyte₄ : ∀ a, t₄.getByte a = u.getByte a := by
    intro a; simp only [MachineState.getByte]; rw [hmem₄]
  have hbyte₅ : ∀ a, t₅.getByte a = if (u.getReg .x14).toNat = a.toNat then BitVec.ofNat 8 vs
      else u.getByte a := by
    intro a
    simp only [t₅, MachineState.getByte, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]
    have := getByte_setByte t₄ (u.getReg .x14) a ((BitVec.ofNat 64 vs).truncate 8)
    simp only [MachineState.getByte] at this
    rw [this]
    split
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd _ (by norm_num)
    · exact hbyte₄ a
  have hgetByte : ∀ (a b : MachineState), (∀ x, a.getMem x = b.getMem x) → ∀ y, a.getByte y = b.getByte y := by
    intro a b h y; simp only [MachineState.getByte]; rw [h]
  have hal : ∀ x : Word, (s.getReg .x12).toNat ≤ x.toNat → x ≠ alignToDword (u.getReg .x14) := by
    intro x hx e
    have := congrArg BitVec.toNat e
    rw [align_eq, toNat_W (by have := (u.getReg .x14).isLt; omega)] at this
    have := Nat.div_mul_le_self (u.getReg .x14).toNat 8
    omega
  have h6u : u.getReg .x6 = s.getReg .x12 + BitVec.ofNat 64 (64 * r') := by simpa using ht1
  refine ⟨v, (((((((r₁.trans r₂).trans rl).trans (Reaches.of_steps hst₁)).trans (Reaches.of_steps st₂)).trans
    (Reaches.of_steps st₃)).trans (Reaches.of_steps st₅)).trans (Reaches.of_steps hst₆)).of_eq
    (by rw [hk₃]; ring) (by rw [hc₃]; ring) (by simp [hq₃]), ⟨hpc₆, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [h11₆, hregu .x11 (by decide) (by decide) (by decide), BitVec.toNat_add, hc.r]
    rw [show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 from rfl]; omega
  · rw [h13₆, BitVec.toNat_sub, hregu .x13 (by decide) (by decide) (by decide), hc.e, h7₅, toNat_W (n := vs) (by omega)]
    rw [show 2 ^ 64 - vs + e' = (e' - vs) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hreg₆ .x10 (by decide) (by decide) (by decide) (by decide), h10₅]
  · intro h1
    rw [h6₆, hregu .x6 (by decide) (by decide) (by decide), h6u]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, add_W_toNat _ _ (by omega), add_W_toNat _ _ (by omega),
      show (0xffffffffffffffc0 : Word).toNat = 2 ^ 64 - 64 from rfl,
      show (s.getReg .x12).toNat + 64 * r' + (2 ^ 64 - 64) = (s.getReg .x12).toNat + 64 * (r' - 1) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨h6, h7, h10, h11, h13, h14, h28⟩ := hq
    rw [hreg₆ q h6 h11 h13 h14, hregu q h7 h10 h28, hc.regs q (by simp [h6, h7, h10, h11, h13, h14, h28])]
  · intro x hx
    rw [hmem₆, hmem₅ x (hal x hx), hc.memhi x hx]
  · rw [h14₆, hregu .x14 (by decide) (by decide) (by decide)]
  · intro x hx; rw [hmem₆, hmem₅ x hx]
  · intro a ha
    rw [hgetByte v t₅ hmem₆, hbyte₅, if_neg (fun h => ha h.symm)]
  · rw [hgetByte v t₅ hmem₆, hbyte₅, if_pos rfl]

/-- The outer-loop invariant at T (pc +12), with the costs accumulated since T was first reached. -/
def Inv (s t : MachineState) (k c : ℕ) (qs : List Query) : Prop :=
  ∃ i r' e' ρ', i + r' = rr s ∧ Cur B s t r' e' ρ' ∧ ρ' < cnt r' w e' ∧ e' ≤ ee s ∧
    t.getReg .x14 = s.getReg .x14 + BitVec.ofNat 64 i ∧
    (∀ j, ut (rr s) w (ee s) (rho s) (i + j) = ut r' w e' ρ' j) ∧
    (∀ j < i, t.getByte (s.getReg .x14 + BitVec.ofNat 64 j) = BitVec.ofNat 8 (ut (rr s) w (ee s) (rho s) j)) ∧
    (∀ a : Word, (∀ j < i, a.toNat ≠ (s.getReg .x14).toNat + j) → t.getByte a = s.getByte a) ∧
    (∀ x : Word, (∀ j < i, x ≠ alignToDword (s.getReg .x14 + BitVec.ofNat 64 j)) → t.getMem x = s.getMem x) ∧
    k = 13 * i + 8 * (ee s - e') ∧ c = 13 * i + 8 * (ee s - e') ∧ qs = []

/-- **UTUPLE**: `5 + 13 r + 8 e` steps and cycles, no oracle input; out[i] = `unrankTuple r w e rho i`. -/
theorem contract : Routine H image B.entry .x31 (Pre w) (fun s => 5 + 13 * rr s + 8 * ee s)
    (fun s => 5 + 13 * rr s + 8 * ee s) (fun _ => []) (Post w) := by
  intro s hpc hs
  have hlt := hs.range
  have hob := hs.out_below
  simp only [MEMORY_BYTES] at hlt
  have h14lt := (s.getReg .x14).isLt
  obtain ⟨s₀, hst₀, hpc₀, h6₀, hreg₀, hmem₀⟩ := B.init s hpc
  have r₀ := Reaches.of_steps (H := H) hst₀
  have hinit : Inv B w s s₀ 0 0 [] := by
    refine ⟨0, rr s, ee s, rho s, by omega, ⟨hpc₀, ?_, ?_, ?_, ?_, ?_, ?_⟩, hs.rho, le_rfl, ?_, by simp, by simp,
      fun a _ => by simp only [MachineState.getByte]; rw [hmem₀], by simp [hmem₀], by simp, by simp, rfl⟩
    · rw [hreg₀ .x11 (by decide)]; rfl
    · rw [hreg₀ .x13 (by decide)]; rfl
    · rw [hreg₀ .x10 (by decide)]; rfl
    · intro h1
      rw [h6₀]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, add_W_toNat _ _ (by omega), BitVec.toNat_shiftLeft, BitVec.toNat_add,
        show (0xffffffffffffffff : Word).toNat = 2 ^ 64 - 1 from rfl, Nat.shiftLeft_eq]
      have hr : (s.getReg .x11).toNat = rr s := rfl
      rw [hr, show rr s + (2 ^ 64 - 1) = (rr s - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · intro q hq; exact hreg₀ q (fun h => hq (by simp [h]))
    · intro x _; exact hmem₀ x
    · rw [hreg₀ .x14 (by decide)]; simp
  obtain ⟨t, k, c, qs, rl, ⟨i, r', e', ρ', hir, hc, hρ, he, h14, hdig, hbytes, hbf, hmf, hk, hcc, hq⟩, hdone⟩ :=
    Reaches.loop (H := H) (Inv B w s) (fun t => t.getReg .x11 = 0) (fun t => (t.getReg .x11).toNat) hinit
      (by
        intro t k c qs _ ⟨i, r', e', ρ', hir, hc, hρ, he, h14, hdig, hbytes, hbf, hmf, hk, hcc, hq⟩ hnd
        obtain ⟨n, rfl⟩ : ∃ n, r' = n + 1 := ⟨r' - 1, by
          have : r' ≠ 0 := fun h => hnd (BitVec.eq_of_toNat_eq (by rw [hc.r, h]; rfl)); omega⟩
        have h14n : (t.getReg .x14).toNat = (s.getReg .x14).toNat + i := by
          rw [h14, add_W_toNat _ _ (by omega)]
        obtain ⟨v, rv, hcv, h14v, hmv, hbv, hvb⟩ :=
          iteration B H w s t hs n e' ρ' hc (by omega) he hρ (by rw [h14n]; omega)
        obtain ⟨hve, -, hρ'', -⟩ := scan_facts n w e' ρ' hρ
        refine ⟨v, _, _, _, rv, ⟨i + 1, n, e' - (ustep n w e' ρ').1, (ustep n w e' ρ').2, by omega, hcv, hρ'',
          by omega, ?_, ?_, ?_, ?_, ?_, by rw [hk]; omega, by rw [hcc]; omega, by simp [hq]⟩, ?_⟩
        · rw [h14v, h14]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, add_W_toNat _ _ (by omega), add_W_toNat _ _ (by omega)]; simp; omega
        · intro j; rw [show i + 1 + j = i + (j + 1) by omega, hdig, ut_succ]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [hbv _ (by rw [add_W_toNat _ _ (by omega), h14n]; omega), hbytes j hj]
          · rw [← h14, hvb, show j = j + 0 from rfl, hdig, ut_zero]
        · intro a ha
          rw [hbv a (by rw [h14n]; exact ha i (by omega)), hbf a (fun j hj => ha j (by omega))]
        · intro x hx
          rw [hmv x (by rw [h14]; exact hx i (by omega)), hmf x (fun j hj => hx j (by omega))]
        · rw [hcv.r, hc.r]; omega)
  have hr0 : r' = 0 := by rw [← hc.r, hdone]; rfl
  subst hr0
  have he0 : e' = 0 := by
    by_contra h; simp [cnt, h] at hρ
  subst he0
  have r₁ := Reaches.of_steps (H := H) (branch_head B t hc.pc)
  rw [if_pos hdone] at r₁
  have r₂ := Reaches.of_steps (H := H)
    (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret (t.setPC (B.entry + 76)) rfl))
  refine ⟨_, (((r₀.trans rl).trans r₁).trans r₂).of_eq ?_ ?_ (by simp [hq]), ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce; rw [hk]; omega
  · beta_reduce; rw [hcc]; omega
  · show ((t.setPC (B.entry + 76)).getReg .x31 &&& ~~~1#64) = _
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hc.regs .x31 (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hs.link
  · intro j hj; exact hbytes j (by omega)
  · intro a ha; exact hbf a (fun j hj => ha j (by omega))
  · intro x hx; exact hmf x (fun j hj => hx j (by omega))
  · intro q hq
    show (t.setPC _).getReg q = _
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hc.regs q hq

end

end ShrincsGolfCandidate.BigRung.M.Dig.UTUPLE

#print axioms ShrincsGolfCandidate.BigRung.M.Dig.UTUPLE.contract
