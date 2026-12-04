/-
M.Dig.UNRANK (MLIB). `UNRANK_CODEWORD` of SPEC 5.2 (CONTRACTS.md 5, level ra; 51 instructions, link ra;
sign, verify; calls UTUPLE twice per revealed group... once for the hidden tuple and once per revealed
group). In: a0 = rho < |C|. Out: REV[g] (bytes 1384..1390) = 1 iff group g is revealed, REV[7] = 0;
WORD[4g + i] (bytes 1392..1419): the chain distances `a_g` (i < 3) of a revealed group, the group-chain
distance `b_g` (i = 3) of a hidden group, every other byte 0 (`revByte`, `wordByte` of
`Spec.unrankCodeword`); HT (1424..1428) holds the hidden tuple as scratch.

Code (offsets from the entry; `T(c) = c (c+1) / 2`):

    +0   r_set = rho mod 21; q = rho div 21; r_h = q mod 20176; rest = q div 20176; t1 = 1; t2 = 1
    +36  S: bltu s2, t2, SEND; t1 += 1; t2 += t1; j S          (subset loop: t1 = hi, t2 = T(hi))
    +52  SEND: t2 = r_set - (t2 - t1); zero REV, WORD; t3 = 1  (+84, +88: sb t3, REV(t1); sb t3, REV(t2))
    +92  UTUPLE(r_h, 5, CNTB, 25, HT)                          +116 s2 = 0; s3 = HT
    +124 G: lbu t1, REV(s2); beq t1, zero, HID
    +132 UTUPLE(rest mod 528, 3, CNTA, 31, WORD + 4 s2); rest = rest div 528; j NEXT
    +172 HID: lbu t1, 0(s3); s3 += 1; t2 = 4 s2; sb t1, WORD+3(t2)
    +188 NEXT: s2 += 1; bne s2, 7, G                            +200 jalr zero, 0(ra)
-/
import ShrincsGolfCandidate.BigRung.M.Dig.UTUPLE
import ShrincsGolfCandidate.BigRung.Spec.ChildCodec
import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.M.Dig.UNRANK

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved)
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec

/-- The path equations of one instance of UNRANK (generated per image). -/
structure Blocks (image : Image) where
  entry : Word
  utuple : UTUPLE.Blocks image
  init : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 9 21 t ∧ t.pc = entry + 36 ∧
    t.getReg .x6 = 1 ∧ t.getReg .x7 = 1 ∧ t.getReg .x10 = rv64_divu (s.getReg .x10) 21 ∧
    t.getReg .x18 = rv64_remu (s.getReg .x10) 21 ∧
    t.getReg .x19 = rv64_remu (rv64_divu (s.getReg .x10) 21) 20176 ∧
    t.getReg .x20 = rv64_divu (rv64_divu (s.getReg .x10) 21) 20176 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  sHead : ∀ s : MachineState, s.pc = entry + 36 → fetch image s = some (.base (.BLTU .x18 .x7 0x10))
  sBody : ∀ s : MachineState, s.pc = entry + 40 → ∃ t, Steps image s 3 3 t ∧ t.pc = entry + 36 ∧
    t.getReg .x6 = s.getReg .x6 + 1 ∧ t.getReg .x7 = s.getReg .x7 + s.getReg .x6 + 1 ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  mid : ∀ s : MachineState, s.pc = entry + 52 → ∃ t, Steps image s 8 8 t ∧ t.pc = entry + 84 ∧
    t.getReg .x7 = s.getReg .x18 - (s.getReg .x7 - s.getReg .x6) ∧ t.getReg .x28 = 1 ∧
    (∀ r, r ≠ .x7 → r ≠ .x28 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = if a = 1416 then 0 else if a = 1408 then 0 else if a = 1400 then 0 else
      if a = 1392 then 0 else if a = 1384 then 0 else s.getMem a
  sb1 : ∀ s : MachineState, s.pc = entry + 84 → fetch image s = some (.base (.SB .x6 .x28 0x568))
  sb2 : ∀ s : MachineState, s.pc = entry + 88 → fetch image s = some (.base (.SB .x7 .x28 0x568))
  call1 : ∀ s : MachineState, s.pc = entry + 92 → ∃ t, Steps image s 6 6 t ∧ t.pc = utuple.entry ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = 5 ∧ t.getReg .x12 = s.getReg .x2 + 312 ∧
    t.getReg .x13 = 25 ∧ t.getReg .x14 = 1424 ∧ t.getReg .x31 = entry + 116 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  gInit : ∀ s : MachineState, s.pc = entry + 116 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 124 ∧
    t.getReg .x18 = 0 ∧ t.getReg .x19 = 1424 ∧
    (∀ r, r ≠ .x18 → r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  lbuRev : ∀ s : MachineState, s.pc = entry + 124 → fetch image s = some (.base (.LBU .x6 .x18 0x568))
  gTest : ∀ s : MachineState, s.pc = entry + 128 → fetch image s = some (.base (.BEQ .x6 .x0 0x2c))
  call2 : ∀ s : MachineState, s.pc = entry + 132 → ∃ t, Steps image s 9 15 t ∧ t.pc = utuple.entry ∧
    t.getReg .x6 = 528 ∧ t.getReg .x10 = rv64_remu (s.getReg .x20) 528 ∧ t.getReg .x11 = 3 ∧
    t.getReg .x12 = s.getReg .x2 + 120 ∧ t.getReg .x13 = 31 ∧
    t.getReg .x14 = (s.getReg .x18 <<< 2) + 1392 ∧ t.getReg .x20 = rv64_divu (s.getReg .x20) 528 ∧
    t.getReg .x31 = entry + 168 ∧
    (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x20 → r ≠ .x31 →
      t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  jnext : ∀ s : MachineState, s.pc = entry + 168 → ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 188 ∧
    (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  lbuHid : ∀ s : MachineState, s.pc = entry + 172 → fetch image s = some (.base (.LBU .x6 .x19 0))
  hid : ∀ s : MachineState, s.pc = entry + 176 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 184 ∧
    t.getReg .x19 = s.getReg .x19 + 1 ∧ t.getReg .x7 = s.getReg .x18 <<< 2 ∧
    (∀ r, r ≠ .x7 → r ≠ .x19 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  sbHid : ∀ s : MachineState, s.pc = entry + 184 → fetch image s = some (.base (.SB .x7 .x6 0x573))
  next : ∀ s : MachineState, s.pc = entry + 188 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 196 ∧
    t.getReg .x18 = s.getReg .x18 + 1 ∧ t.getReg .x6 = 7 ∧
    (∀ r, r ≠ .x6 → r ≠ .x18 → t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a
  gBack : ∀ s : MachineState, s.pc = entry + 196 → fetch image s = some (.base (.BNE .x18 .x6 0x1fb8))
  ret : ∀ s : MachineState, s.pc = entry + 200 → fetch image s = some (.base (.JALR .x0 .x1 0))
  pcS1 : entry + 36 + 0x10 = entry + 52
  pcS2 : entry + 36 + 4 = entry + 40
  pcB1 : entry + 84 + 4 = entry + 88
  pcB2 : entry + 88 + 4 = entry + 92
  pcG1 : entry + 124 + 4 = entry + 128
  pcG2 : entry + 128 + 0x2c = entry + 172
  pcG3 : entry + 128 + 4 = entry + 132
  pcH1 : entry + 172 + 4 = entry + 176
  pcH2 : entry + 184 + 4 = entry + 188
  pcN1 : entry + 196 + 0xffffffffffffffb8 = entry + 124
  pcN2 : entry + 196 + 4 = entry + 200
  link1 : (entry + 116).toNat % 2 = 0
  link2 : (entry + 168).toNat % 2 = 0

/-! ### The specification side -/

/-- Triangular numbers. -/
def tri (c : ℕ) : ℕ := c * (c + 1) / 2

/-- The larger revealed group of subset rank `r < 21`: the `c` with `T(c-1) ≤ r < T(c)`. -/
def hiOf (r : ℕ) : ℕ := ((List.range 7).filter (fun c => tri c ≤ r)).length

/-- The smaller revealed group. -/
def loOf (r : ℕ) : ℕ := r - tri (hiOf r - 1)

/-- Group `g` is revealed for subset rank `r`. -/
def isRev (r g : ℕ) : Bool := g = loOf r || g = hiOf r

/-- Revealed groups below `g`. -/
def nrev (r g : ℕ) : ℕ := (if loOf r < g then 1 else 0) + (if hiOf r < g then 1 else 0)

/-- `slotNat` for the frozen child, as the machine computes it. -/
theorem slotNat_eq : ∀ r < 21, ∀ g < 7,
    slotNat 7 2 r g = if isRev r g then (true, if g = hiOf r then 1 else 0) else (false, g - nrev r g) := by
  decide

theorem subset_facts : ∀ r < 21, 1 ≤ hiOf r ∧ hiOf r ≤ 6 ∧ loOf r < hiOf r ∧ tri (hiOf r - 1) ≤ r ∧
    r < tri (hiOf r) := by decide

/-- The subset loop: from `c ≤ hi`, `T(c) ≤ r` exactly when `c < hi`. -/
theorem subset_step : ∀ r < 21, ∀ c, 1 ≤ c → c ≤ hiOf r → (tri c ≤ r ↔ c < hiOf r) := by
  intro r hr c h1 h2
  have : c < 7 := by have := (subset_facts r hr).2.1; omega
  revert r c; decide

/-- The codeword of the rank `rho` (`rho mod |C|`). -/
def cw (ρ : ℕ) : Cover.Codeword child :=
  unrankCodeword ⟨ρ % CODEWORDS, Nat.mod_lt _ (by decide)⟩

/-- REV[g]. -/
def revByte (ρ : ℕ) (g : Fin child.k) : ℕ :=
  match (cw ρ).1 g with
  | .inl _ => 1
  | .inr _ => 0

/-- WORD[4g + i]. -/
def wordByte (ρ : ℕ) (g : Fin child.k) (i : ℕ) : ℕ :=
  match (cw ρ).1 g with
  | .inl a => if h : i < 3 then (a.1 ⟨i, h⟩ : ℕ) else 0
  | .inr b => if i = 3 then (b : ℕ) else 0

/-- The digits of a rank, as the machine takes them. -/
theorem rankDigits_val (ρ : ℕ) (h : ρ < CODEWORDS) :
    ((rankDigits ⟨ρ, h⟩).1 : ℕ) = ρ % 21 ∧ ((rankDigits ⟨ρ, h⟩).2.1 : ℕ) = ρ / 21 % 20176 ∧
      ((rankDigits ⟨ρ, h⟩).2.2.1 : ℕ) = ρ / 21 / 20176 % 528 ∧
      ((rankDigits ⟨ρ, h⟩).2.2.2 : ℕ) = ρ / 21 / 20176 / 528 := by
  simp [rankDigits, splitLow, nsets_eq, nh_eq, ng_eq]

theorem cw_rev (ρ : ℕ) (h : ρ < CODEWORDS) (g : Fin child.k) (hg : isRev (ρ % 21) g = true) :
    ∃ a, (cw ρ).1 g = .inl a ∧ ∀ i : Fin 3, (a.1 i : ℕ) =
      UTUPLE.ut 3 32 31 (if (g : ℕ) = hiOf (ρ % 21) then ρ / 21 / 20176 / 528 else ρ / 21 / 20176 % 528) i := by
  obtain ⟨d1, d2, d3, d4⟩ := rankDigits_val ρ h
  have hr : ρ % 21 < 21 := Nat.mod_lt _ (by norm_num)
  have hs := slotNat_eq (ρ % 21) hr g g.isLt
  simp only [cw, Nat.mod_eq_of_lt h, unrankCodeword, build, assemble, slot]
  have hk : child.k = 7 := rfl
  have hR : REVEALED = 2 := rfl
  simp only [hk, hR, d1, hs, hg, if_true]
  by_cases hhi : (g : ℕ) = hiOf (ρ % 21)
  · simp only [hhi, if_true, show (1 : ℕ) < 2 from by norm_num, dif_pos]
    refine ⟨_, rfl, fun i => ?_⟩
    simp only [pairFn, UTUPLE.ut, dif_pos i.isLt]; simp
    exact congrArg (fun x => unrankTuple 3 32 31 x i) d4
  · simp only [hhi, if_false, show (0 : ℕ) < 2 from by norm_num, dif_pos]
    refine ⟨_, rfl, fun i => ?_⟩
    simp only [pairFn, UTUPLE.ut, dif_pos i.isLt]; simp
    exact congrArg (fun x => unrankTuple 3 32 31 x i) d3

theorem cw_hid (ρ : ℕ) (h : ρ < CODEWORDS) (g : Fin child.k) (hg : isRev (ρ % 21) g = false) :
    ∃ b, (cw ρ).1 g = .inr b ∧ (b : ℕ) = UTUPLE.ut 5 16 25 (ρ / 21 % 20176) (g - nrev (ρ % 21) g) := by
  obtain ⟨d1, d2, d3, d4⟩ := rankDigits_val ρ h
  have hr : ρ % 21 < 21 := Nat.mod_lt _ (by norm_num)
  have hs := slotNat_eq (ρ % 21) hr g g.isLt
  have hlt : (g : ℕ) - nrev (ρ % 21) g < 5 := by
    have := g.isLt
    have hh : ∀ r < 21, ∀ g < 7, isRev r g = false → g - nrev r g < 5 := by decide
    exact hh _ hr _ this hg
  simp only [cw, Nat.mod_eq_of_lt h, unrankCodeword, build, assemble, slot]
  have hk : child.k = 7 := rfl
  have hj : child.j = 5 := rfl
  have hR : REVEALED = 2 := rfl
  simp only [hk, hj, hR, d1, hs, hg, Bool.false_eq_true, if_false, hlt, dif_pos]
  refine ⟨_, rfl, ?_⟩
  rw [UTUPLE.ut, dif_pos hlt]
  exact congrArg (fun x => unrankTuple 5 16 25 x ⟨_, hlt⟩) d2

/-! ### Machine helpers -/

open ShrincsGolfCandidate.BigRung.Image (Loaded dataHalf dataDw data_cnta data_cntb cnt_fits)
open UTUPLE (toNat_W add_W_toNat ut)

abbrev DB : ℕ := Rv.DATA.base

theorem divu_toNat (a b : Word) (hb : b ≠ 0) : (rv64_divu a b).toNat = a.toNat / b.toNat := by
  unfold rv64_divu
  split
  · rename_i h; simp at h; exact absurd h hb
  · exact BitVec.toNat_udiv

theorem remu_toNat (a b : Word) (hb : b ≠ 0) : (rv64_remu a b).toNat = a.toNat % b.toNat := by
  unfold rv64_remu
  split
  · rename_i h; simp at h; exact absurd h hb
  · exact BitVec.toNat_umod

theorem getByte_W (s : MachineState) (n : ℕ) (h : n < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 n) = extractByte (s.getMem (BitVec.ofNat 64 (n / 8 * 8))) (n % 8) := by
  simp only [MachineState.getByte, align_eq, ShrincsGolfCandidate.BigRung.M.Lib.byteOffset_eq, toNat_W h]

theorem extractByte_zero (p : ℕ) : extractByte 0 p = 0 := by
  simp [extractByte]

/-- A halfword of the data table, read through memory. -/
theorem tableHalf (u : MachineState) (hL : Loaded u) (off : ℕ) (hoff : off < 632) :
    u.getHalfword (BitVec.ofNat 64 (DB + off)) = dataHalf off := by
  unfold MachineState.getHalfword dataHalf
  rw [align_eq, ShrincsGolfCandidate.BigRung.M.Lib.byteOffset_eq, toNat_W (by simp [DB, Rv.DATA]; omega)]
  have e1 : (DB + off) / 8 * 8 = DB + 8 * (off / 8) := by simp [DB, Rv.DATA]; omega
  have e2 : (DB + off) % 8 = off % 8 := by simp [DB, Rv.DATA]; omega
  rw [e1, e2, hL (off / 8) (by omega)]

theorem W_add (n m : ℕ) (h : n + m < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 m = BitVec.ofNat 64 (n + m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_W (by omega), toNat_W (by omega), toNat_W h, Nat.mod_eq_of_lt h]

/-- The UTUPLE call of the hidden tuple meets UTUPLE's precondition. -/
theorem pre_hid (u : MachineState) (hL : Loaded u) (h2 : u.getReg .x2 = BitVec.ofNat 64 DB)
    (h10 : (u.getReg .x10).toNat < 20176) (h11 : u.getReg .x11 = 5) (h12 : u.getReg .x12 = u.getReg .x2 + 312)
    (h13 : u.getReg .x13 = 25) (h14 : u.getReg .x14 = 1424) (h31 : (u.getReg .x31).toNat % 2 = 0) :
    UTUPLE.Pre 16 u := by
  have hr : UTUPLE.rr u = 5 := by simp [UTUPLE.rr, h11]
  have he : UTUPLE.ee u = 25 := by simp [UTUPLE.ee, h13]
  have h12' : u.getReg .x12 = BitVec.ofNat 64 (DB + 312) := by
    rw [h12, h2, show (312 : Word) = BitVec.ofNat 64 312 from rfl, W_add _ _ (by simp [DB, Rv.DATA])]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h31⟩
  · rw [hr, he]; show (u.getReg .x10).toNat < cnt 5 16 25
    have : cnt 5 16 25 = 20176 := nh_eq
    omega
  · rw [h12', toNat_W (by simp [DB, Rv.DATA])]; simp [DB, Rv.DATA]
  · rw [h12', toNat_W (by simp [DB, Rv.DATA]), hr, he]; simp only [DB, Rv.DATA, MEMORY_BYTES]; norm_num
  · rw [h12', toNat_W (by simp [DB, Rv.DATA]), hr, h14]; simp [DB, Rv.DATA]
  · intro r' hr' e' he'
    rw [hr] at hr'; rw [he] at he'
    rw [h12', W_add _ _ (by simp [DB, Rv.DATA]; omega), Nat.add_assoc, tableHalf u hL _ (by omega)]
    have := data_cntb ⟨r', hr'⟩ ⟨e', by omega⟩
    simp only [ShrincsGolfCandidate.BigRung.Image.CNTB_OFFSET, Nat.add_assoc] at this
    rw [this, if_pos (by rw [Fin.le_def]; simp; omega)]
  · intro r' hr' e' he'
    rw [hr] at hr'; rw [he] at he'
    exact cnt_fits.2 ⟨r', hr'⟩ ⟨e', by omega⟩

/-- The UTUPLE call of a revealed group meets UTUPLE's precondition. -/
theorem pre_rev (u : MachineState) (hL : Loaded u) (h2 : u.getReg .x2 = BitVec.ofNat 64 DB)
    (h10 : (u.getReg .x10).toNat < 528) (h11 : u.getReg .x11 = 3) (h12 : u.getReg .x12 = u.getReg .x2 + 120)
    (h13 : u.getReg .x13 = 31) (h14 : (u.getReg .x14).toNat + 3 ≤ 1424) (h31 : (u.getReg .x31).toNat % 2 = 0) :
    UTUPLE.Pre 32 u := by
  have hr : UTUPLE.rr u = 3 := by simp [UTUPLE.rr, h11]
  have he : UTUPLE.ee u = 31 := by simp [UTUPLE.ee, h13]
  have h12' : u.getReg .x12 = BitVec.ofNat 64 (DB + 120) := by
    rw [h12, h2, show (120 : Word) = BitVec.ofNat 64 120 from rfl, W_add _ _ (by simp [DB, Rv.DATA])]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h31⟩
  · rw [hr, he]; show (u.getReg .x10).toNat < cnt 3 32 31
    have : cnt 3 32 31 = 528 := ng_eq
    omega
  · rw [h12', toNat_W (by simp [DB, Rv.DATA])]; simp [DB, Rv.DATA]
  · rw [h12', toNat_W (by simp [DB, Rv.DATA]), hr, he]; simp only [DB, Rv.DATA, MEMORY_BYTES]; norm_num
  · rw [h12', toNat_W (by simp [DB, Rv.DATA]), hr]; simp [DB, Rv.DATA]; omega
  · intro r' hr' e' he'
    rw [hr] at hr'; rw [he] at he'
    rw [h12', W_add _ _ (by simp [DB, Rv.DATA]; omega), Nat.add_assoc, tableHalf u hL _ (by omega)]
    have := data_cnta ⟨r', hr'⟩ ⟨e', by omega⟩
    simp only [ShrincsGolfCandidate.BigRung.Image.CNTA_OFFSET, Nat.add_assoc] at this
    exact this
  · intro r' hr' e' he'
    rw [hr] at hr'; rw [he] at he'
    exact cnt_fits.1 ⟨r', hr'⟩ ⟨e', by omega⟩

theorem tri_succ (c : ℕ) : tri (c + 1) = tri c + (c + 1) := by
  unfold tri
  rw [show (c + 1) * (c + 1 + 1) = c * (c + 1) + 2 * (c + 1) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

/-! ### The machine proof -/

def rhoN (s : MachineState) : ℕ := (s.getReg .x10).toNat

/-- Precondition: `rho < |C|`, `sp` at the data table, the table in memory, an even return address. -/
structure Pre (s : MachineState) : Prop where
  rho : rhoN s < CODEWORDS
  sp : s.getReg .x2 = BitVec.ofNat 64 DB
  loaded : Loaded s
  link : (s.getReg .x1).toNat % 2 = 0

/-- WORD[4g + i] as the machine assembles it. -/
def mword (ρ g i : ℕ) : ℕ :=
  if isRev (ρ % 21) g then
    (if i < 3 then ut 3 32 31 (if g = hiOf (ρ % 21) then ρ / 21 / 20176 / 528 else ρ / 21 / 20176 % 528) i
      else 0)
  else (if i = 3 then ut 5 16 25 (ρ / 21 % 20176) (g - nrev (ρ % 21) g) else 0)

/-- The state at the group-loop head `G` before group `g`. -/
structure GI (s t : MachineState) (g : ℕ) : Prop where
  x18 : t.getReg .x18 = BitVec.ofNat 64 g
  x19 : t.getReg .x19 = BitVec.ofNat 64 (1424 + (g - nrev (rhoN s % 21) g))
  x20 : (t.getReg .x20).toNat = rhoN s / 21 / 20176 / 528 ^ nrev (rhoN s % 21) g
  regs : ∀ x, x ∉ [Reg.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x18, .x19, .x20, .x28, .x31] →
    t.getReg x = s.getReg x
  rev : ∀ g' < 8, t.getByte (BitVec.ofNat 64 (1384 + g')) =
    BitVec.ofNat 8 (if isRev (rhoN s % 21) g' then 1 else 0)
  word : ∀ g' < 7, ∀ i < 4, t.getByte (BitVec.ofNat 64 (1392 + 4 * g' + i)) =
    BitVec.ofNat 8 (if g' < g then mword (rhoN s) g' i else 0)
  ht : ∀ j < 5, t.getByte (BitVec.ofNat 64 (1424 + j)) = BitVec.ofNat 8 (ut 5 16 25 (rhoN s / 21 % 20176) j)
  mem : ∀ x : Word, (x.toNat < 1384 ∨ 1432 ≤ x.toNat) → t.getMem x = s.getMem x

theorem loaded_of_frame {s t : MachineState} (hL : Loaded s)
    (h : ∀ x : Word, (x.toNat < 1384 ∨ 1432 ≤ x.toNat) → t.getMem x = s.getMem x) : Loaded t := by
  intro j hj
  rw [h _ (Or.inr (by rw [toNat_W (by simp [DB, Rv.DATA]; omega)]; simp [Rv.DATA]; omega)), hL j hj]

theorem getByte_congr {s t : MachineState} (h : ∀ x, t.getMem x = s.getMem x) (a : Word) :
    t.getByte a = s.getByte a := by
  simp only [MachineState.getByte]; rw [h]

section
variable {image : Image} (B : Blocks image) (H : Hash)

theorem branch_s (s : MachineState) (hpc : s.pc = B.entry + 36) :
    Steps image s 1 1 (s.setPC (if (s.getReg .x18).toNat < (s.getReg .x7).toNat then B.entry + 52
      else B.entry + 40)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.sHead s hpc)
    (show classify (.base (.BLTU .x18 .x7 0x10)) = some (.branch .ltu .x18 .x7 16) from rfl) rfl
  rw [hpc, B.pcS1, B.pcS2] at h
  convert h using 2
  simp [CmpOp.eval, BitVec.ult]

theorem branch_g (s : MachineState) (hpc : s.pc = B.entry + 128) :
    Steps image s 1 1 (s.setPC (if s.getReg .x6 = 0 then B.entry + 172 else B.entry + 132)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.gTest s hpc)
    (show classify (.base (.BEQ .x6 .x0 0x2c)) = some (.branch .eq .x6 .x0 44) from rfl) rfl
  rw [hpc, B.pcG2, B.pcG3] at h
  convert h using 2
  have hx0 : s.getReg .x0 = 0 := rfl
  by_cases h0 : s.getReg .x6 = 0 <;> simp [h0, hx0, CmpOp.eval]

theorem branch_n (s : MachineState) (hpc : s.pc = B.entry + 196) :
    Steps image s 1 1 (s.setPC (if s.getReg .x18 ≠ s.getReg .x6 then B.entry + 124 else B.entry + 200)) := by
  have h := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.gBack s hpc)
    (show classify (.base (.BNE .x18 .x6 0x1fb8)) = some (.branch .ne .x18 .x6 0xffffffffffffffb8) from rfl) rfl
  rw [hpc, B.pcN1, B.pcN2] at h
  convert h using 2
  by_cases h0 : s.getReg .x18 = s.getReg .x6 <;> simp [h0, CmpOp.eval]

end

section
variable {image : Image} (B : Blocks image) (H : Hash)

/-- **Before the group loop**: the digits, the subset loop (`hi - 1` iterations), REV/WORD cleared and the
two revealed groups marked, the hidden tuple into HT. `294 + 4 hi` steps, `306 + 4 hi` cycles. -/
theorem phaseA (s : MachineState) (hpc : s.pc = B.entry) (hs : Pre s) :
    ∃ G, Reaches H image s G (294 + 4 * hiOf (rhoN s % 21)) (306 + 4 * hiOf (rhoN s % 21)) [] ∧
      G.pc = B.entry + 124 ∧ GI s G 0 := by
  have hρ := hs.rho
  set ρ := rhoN s with hρdef
  have hrs : ρ % 21 < 21 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hhi1, hhi6, hlohi, htlo, hthi⟩ := subset_facts (ρ % 21) hrs
  set rs := ρ % 21
  set hi := hiOf rs
  set lo := loOf rs
  have hcw : CODEWORDS = 118119665664 := rfl
  -- init
  obtain ⟨s₁, hst₁, hpc₁, h6₁, h7₁, h10₁, h18₁, h19₁, h20₁, hreg₁, hmem₁⟩ := B.init s hpc
  have e18 : (s₁.getReg .x18).toNat = rs := by rw [h18₁, remu_toNat _ _ (by decide)]; rfl
  have e19 : (s₁.getReg .x19).toNat = ρ / 21 % 20176 := by
    rw [h19₁, remu_toNat _ _ (by decide), divu_toNat _ _ (by decide)]; rfl
  have e20 : (s₁.getReg .x20).toNat = ρ / 21 / 20176 := by
    rw [h20₁, divu_toNat _ _ (by decide), divu_toNat _ _ (by decide)]; rfl
  -- subset loop
  let P : MachineState → ℕ → ℕ → List Query → Prop := fun t k c qs =>
    ∃ x, 1 ≤ x ∧ x ≤ hi ∧ t.pc = B.entry + 36 ∧ t.getReg .x6 = BitVec.ofNat 64 x ∧
      t.getReg .x7 = BitVec.ofNat 64 (tri x) ∧ (∀ q, q ≠ .x6 → q ≠ .x7 → t.getReg q = s₁.getReg q) ∧
      (∀ a, t.getMem a = s.getMem a) ∧ k = 4 * (x - 1) ∧ c = 4 * (x - 1) ∧ qs = []
  have htri : ∀ x, x ≤ 7 → tri x ≤ 28 := by decide
  have htri2 : ∀ x, x ≤ 7 → x ≤ tri x := by decide
  obtain ⟨t, k, c, qs, rl, ⟨x, hx1, hxh, hpct, h6t, h7t, hregt, hmemt, hk, hc, hq⟩, hdone⟩ :=
    Reaches.loop (H := H) P (fun t => (t.getReg .x6).toNat = hi) (fun t => hi - (t.getReg .x6).toNat)
      ⟨1, le_rfl, hhi1, hpc₁, h6₁, h7₁, fun q h6 h7 => rfl, hmem₁, rfl, rfl, rfl⟩
      (by
        intro t k c qs _ ⟨x, hx1, hxh, hpct, h6t, h7t, hregt, hmemt, hk, hc, hq⟩ hnd
        have hx6 : (t.getReg .x6).toNat = x := by rw [h6t, toNat_W (by omega)]
        have hxlt : x < hi := by omega
        have hle : tri x ≤ rs := (subset_step rs hrs x hx1 hxh).2 hxlt
        have st := branch_s B t hpct
        rw [if_neg (by rw [hregt .x18 (by decide) (by decide), e18, h7t, toNat_W (by have := htri x (by omega); omega)]; omega)] at st
        obtain ⟨u, hstu, hpcu, h6u, h7u, hregu, hmemu⟩ := B.sBody (t.setPC (B.entry + 40)) rfl
        refine ⟨u, 4, 4, [], ((Reaches.of_steps st).trans (Reaches.of_steps hstu)).of_eq rfl rfl rfl,
          ⟨x + 1, by omega, by omega, hpcu, ?_, ?_, ?_, ?_, by omega, by omega, by simp [hq]⟩, ?_⟩
        · rw [h6u, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, h6t, show (1 : Word) = BitVec.ofNat 64 1 from rfl,
            W_add _ _ (by omega)]
        · rw [h7u, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, h7t, h6t,
            W_add _ _ (by have := htri x (by omega); omega), show (1 : Word) = BitVec.ofNat 64 1 from rfl,
            W_add _ _ (by have := htri x (by omega); omega), tri_succ, Nat.add_assoc]
        · intro q h6 h7; rw [hregu q h6 h7, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hregt q h6 h7]
        · intro a; rw [hmemu, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hmemt]
        · show hi - (u.getReg .x6).toNat < hi - (t.getReg .x6).toNat
          rw [hx6, h6u, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, h6t,
            show (1 : Word) = BitVec.ofNat 64 1 from rfl, W_add _ _ (by omega), toNat_W (n := x + 1) (by omega)]
          omega)
  have hxhi : x = hi := by rw [h6t, toNat_W (by omega)] at hdone; exact hdone
  subst hxhi
  have st₂ := branch_s B t hpct
  rw [if_pos (by rw [hregt .x18 (by decide) (by decide), e18, h7t, toNat_W (by have := htri hi (by omega); omega)]; exact hthi)] at st₂
  -- clear REV/WORD, compute lo
  obtain ⟨s₃, hst₃, hpc₃, h7₃, h28₃, hreg₃, hmem₃⟩ := B.mid (t.setPC (B.entry + 52)) rfl
  have htsub : tri hi - hi = tri (hi - 1) := by
    have := tri_succ (hi - 1); rw [show hi - 1 + 1 = hi by omega] at this; omega
  have e7₃ : s₃.getReg .x7 = BitVec.ofNat 64 lo := by
    rw [h7₃]
    simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    rw [hregt .x18 (by decide) (by decide), h7t, h6t]
    apply BitVec.eq_of_toNat_eq
    have ht7 := htri hi (by omega)
    have ht8 := htri2 hi (by omega)
    have i1 : (BitVec.ofNat 64 (tri hi) - BitVec.ofNat 64 hi).toNat = tri (hi - 1) := by
      rw [BitVec.toNat_sub, toNat_W (n := hi) (by omega), toNat_W (n := tri hi) (by omega),
        show 2 ^ 64 - hi + tri hi = (tri hi - hi) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), htsub]
    have hlo : lo = rs - tri (hi - 1) := rfl
    rw [BitVec.toNat_sub, i1, e18, toNat_W (n := lo) (by omega),
      show 2 ^ 64 - tri (hi - 1) + rs = (rs - tri (hi - 1)) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    exact hlo.symm
  have e6₃ : s₃.getReg .x6 = BitVec.ofNat 64 hi := by
    rw [hreg₃ .x6 (by decide) (by decide)]; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact h6t
  -- the two marks
  have se : signExtend12 (0x568 : BitVec 12) = BitVec.ofNat 64 1384 := rfl
  have hv1 : accessValid (s₃.getReg .x6 + signExtend12 0x568) 1 = true := by
    rw [e6₃, se, W_add _ _ (by omega)]; simp only [accessValid, rangeValid, MEMORY_BYTES]
    rw [toNat_W (by omega)]; simp; omega
  have st₄ := Steps.sb (B.sb1 s₃ hpc₃) hv1
  rw [e6₃, se, W_add _ _ (by omega), h28₃] at st₄
  set s₄ := (s₃.setByte (BitVec.ofNat 64 (hi + 1384)) ((1 : Word).truncate 8)).setPC (s₃.pc + 4)
  have hpc₄ : s₄.pc = B.entry + 88 := by show s₃.pc + 4 = _; rw [hpc₃, B.pcB1]
  have e7₄ : s₄.getReg .x7 = BitVec.ofNat 64 lo := by
    simp only [s₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]; exact e7₃
  have e28₄ : s₄.getReg .x28 = 1 := by
    simp only [s₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]; exact h28₃
  have hv2 : accessValid (s₄.getReg .x7 + signExtend12 0x568) 1 = true := by
    rw [e7₄, se, W_add _ _ (by omega)]; simp only [accessValid, rangeValid, MEMORY_BYTES]
    rw [toNat_W (by omega)]; simp; omega
  have st₅ := Steps.sb (B.sb2 s₄ hpc₄) hv2
  rw [e7₄, se, W_add _ _ (by omega), e28₄] at st₅
  set s₅ := (s₄.setByte (BitVec.ofNat 64 (lo + 1384)) ((1 : Word).truncate 8)).setPC (s₄.pc + 4)
  have hpc₅ : s₅.pc = B.entry + 92 := by show s₄.pc + 4 = _; rw [hpc₄, B.pcB2]
  have hreg₅ : ∀ q, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → s₅.getReg q = s₁.getReg q := by
    intro q h6 h7 h28
    simp only [s₅, s₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]
    rw [hreg₃ q h7 h28]; simp only [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hregt q h6 h7
  -- memory of s₅
  have hmem₃' : ∀ a : Word, (a.toNat < 1384 ∨ 1424 ≤ a.toNat) → s₃.getMem a = s.getMem a := by
    intro a ha
    rw [hmem₃]
    repeat rw [if_neg (fun e => by subst e; revert ha; decide)]
    simp only [ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]; exact hmemt a
  have halign : ∀ n, 1384 ≤ n → n < 1392 → alignToDword (BitVec.ofNat 64 n) = BitVec.ofNat 64 1384 := by
    intro n h1 h2; rw [align_eq, toNat_W (by omega), show n / 8 * 8 = 1384 by omega]
  have hmem₅ : ∀ a : Word, (a.toNat < 1384 ∨ 1424 ≤ a.toNat) → s₅.getMem a = s.getMem a := by
    intro a ha
    have hne : ∀ n, 1384 ≤ n → n < 1392 → a ≠ alignToDword (BitVec.ofNat 64 n) := by
      intro n h1 h2 e; rw [halign n h1 h2] at e; subst e; rw [toNat_W (by omega)] at ha; omega
    simp only [s₅, s₄, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]
    rw [getMem_setByte _ _ _ _ (hne _ (by omega) (by omega)), ShrincsGolfCandidate.BigRung.Rv.getMem_setPC,
      getMem_setByte _ _ _ _ (hne _ (by omega) (by omega)), hmem₃' a ha]
  have hzero : ∀ n, 1384 ≤ n → n < 1424 → s₃.getByte (BitVec.ofNat 64 n) = 0 := by
    intro n h1 h2
    rw [getByte_W _ _ (by omega), hmem₃]
    have : (BitVec.ofNat 64 (n / 8 * 8) : Word) = 1416 ∨ (BitVec.ofNat 64 (n / 8 * 8) : Word) = 1408 ∨
        (BitVec.ofNat 64 (n / 8 * 8) : Word) = 1400 ∨ (BitVec.ofNat 64 (n / 8 * 8) : Word) = 1392 ∨
        (BitVec.ofNat 64 (n / 8 * 8) : Word) = 1384 := by
      have : n / 8 * 8 = 1416 ∨ n / 8 * 8 = 1408 ∨ n / 8 * 8 = 1400 ∨ n / 8 * 8 = 1392 ∨ n / 8 * 8 = 1384 := by omega
      rcases this with h | h | h | h | h <;> rw [h] <;> simp
    rcases this with h | h | h | h | h <;> simp [h] <;> exact extractByte_zero _
  have hbyte₅ : ∀ n, 1384 ≤ n → n < 1424 → s₅.getByte (BitVec.ofNat 64 n) =
      BitVec.ofNat 8 (if n = 1384 + lo ∨ n = 1384 + hi then 1 else 0) := by
    intro n h1 h2
    have k1 : ∀ (t : MachineState) p a, (t.setPC p).getByte a = t.getByte a := fun _ _ _ => rfl
    simp only [s₅, s₄]
    rw [k1, getByte_setByte, k1, getByte_setByte, toNat_W (by omega), toNat_W (by omega), toNat_W (by omega)]
    have hz := hzero n h1 h2
    by_cases ha : lo + 1384 = n
    · rw [if_pos ha, if_pos (Or.inl (by omega))]; rfl
    · rw [if_neg ha]
      by_cases hb : hi + 1384 = n
      · rw [if_pos hb, if_pos (Or.inr (by omega))]; rfl
      · rw [if_neg hb, if_neg (by omega), hz]; rfl
  -- the hidden tuple
  obtain ⟨s₆, hst₆, hpc₆, h10₆, h11₆, h12₆, h13₆, h14₆, h31₆, hreg₆, hmem₆⟩ := B.call1 s₅ hpc₅
  have hsp₆ : s₆.getReg .x2 = BitVec.ofNat 64 DB := by
    rw [hreg₆ .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg₅ .x2 (by decide) (by decide) (by decide), hreg₁ .x2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
    exact hs.sp
  have hL₆ : Loaded s₆ := loaded_of_frame hs.loaded (fun x hx => by
    rw [hmem₆, hmem₅ x (by omega)])
  have e10₆ : (s₆.getReg .x10).toNat = ρ / 21 % 20176 := by
    rw [h10₆, hreg₅ .x19 (by decide) (by decide) (by decide), e19]
  have hpre₆ := pre_hid s₆ hL₆ hsp₆ (by rw [e10₆]; omega) h11₆ (by rw [h12₆, hreg₆ .x2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]) h13₆ h14₆ (by rw [h31₆]; exact B.link1)
  obtain ⟨s₇, r₇, hpc₇, hpost₇⟩ := (UTUPLE.contract B.utuple H 16).call
    (((((((Reaches.of_steps hst₁).trans rl).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps hst₃)).trans
      (Reaches.of_steps st₄)).trans (Reaches.of_steps st₅)).trans (Reaches.of_steps hst₆)) hpc₆ hpre₆
  rw [h31₆] at hpc₇
  obtain ⟨G, hstG, hpcG, h18G, h19G, hregG, hmemG⟩ := B.gInit s₇ hpc₇
  have hr6 : UTUPLE.rr s₆ = 5 := by simp [UTUPLE.rr, h11₆]
  have he6 : UTUPLE.ee s₆ = 25 := by simp [UTUPLE.ee, h13₆]
  refine ⟨G, (r₇.trans (Reaches.of_steps hstG)).of_eq ?_ ?_ (by simp [hk, hq]), hpcG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hk, hr6, he6]; omega
  · simp only [hc, hr6, he6]; omega
  · rw [h18G]; rfl
  · rw [h19G]; simp [nrev]
  · rw [hregG .x20 (by decide) (by decide), hpost₇.regs .x20 (by decide),
      hreg₆ .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg₅ .x20 (by decide) (by decide) (by decide), e20]
    simp [nrev]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨h6, h7, h10, h11, h12, h13, h14, h18, h19, h20, h28, h31⟩ := hq
    rw [hregG q h18 h19, hpost₇.regs q (by simp [h6, h7, h10, h11, h13, h14, h28]),
      hreg₆ q h10 h11 h12 h13 h14 h31, hreg₅ q h6 h7 h28, hreg₁ q h6 h7 h10 h18 h19 h20]
  · intro g' hg'
    rw [getByte_congr hmemG, hpost₇.bytes _ (by rw [hr6, h14₆]; intro i hi'; rw [toNat_W (by omega)]; simp; omega),
      getByte_congr hmem₆, hbyte₅ _ (by omega) (by omega)]
    by_cases hc : isRev rs g' = true
    · rw [if_pos hc, if_pos (by simp only [isRev, Bool.or_eq_true, decide_eq_true_eq] at hc; omega)]
    · rw [if_neg hc, if_neg (by simp only [isRev, Bool.or_eq_true, decide_eq_true_eq] at hc; omega)]
  · intro g' hg' i hi'
    rw [getByte_congr hmemG, hpost₇.bytes _ (by rw [hr6, h14₆]; intro j hj; rw [toNat_W (by omega)]; simp; omega),
      getByte_congr hmem₆, hbyte₅ _ (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro j hj
    rw [getByte_congr hmemG]
    have := hpost₇.out j (by rw [hr6]; exact hj)
    rw [h14₆, show (1424 : Word) = BitVec.ofNat 64 1424 from rfl, W_add _ _ (by omega)] at this
    rw [this, hr6, he6]
    simp only [UTUPLE.rho, e10₆]; rfl
  · intro x hx
    rw [hmemG, hpost₇.mem x (by
        intro i hi' e
        rw [hr6] at hi'
        rw [h14₆, show (1424 : Word) = BitVec.ofNat 64 1424 from rfl, W_add _ _ (by omega), align_eq,
          toNat_W (by omega)] at e
        subst e; rw [toNat_W (by omega)] at hx; omega),
      hmem₆, hmem₅ x (by omega)]

end

theorem nrev_succ : ∀ r < 21, ∀ g < 7, nrev r (g + 1) = nrev r g + (if isRev r g then 1 else 0) := by decide
theorem nrev_le : ∀ r < 21, ∀ g < 8, nrev r g ≤ g := by decide
theorem nrev_hi : ∀ r < 21, ∀ g < 7, isRev r g = true → g = hiOf r → nrev r g = 1 := by decide
theorem nrev_lo : ∀ r < 21, ∀ g < 7, isRev r g = true → g ≠ hiOf r → nrev r g = 0 := by decide
theorem hid_lt : ∀ r < 21, ∀ g < 7, isRev r g = false → g - nrev r g < 5 := by decide
theorem nrev_seven : ∀ r < 21, nrev r 7 = 2 := by decide

section
variable {image : Image} (B : Blocks image) (H : Hash)

/-- Cost of group `g` (steps; up to the loop branch). -/
def gsteps (r g : ℕ) : ℕ := if isRev r g then 306 else 8
/-- Cost of group `g` (cycles). -/
def gcyc (r g : ℕ) : ℕ := if isRev r g then 312 else 8

/-- **One group** of the group loop, from `G` to the loop branch. -/
theorem giter (s G : MachineState) (hs : Pre s) (g : ℕ) (hg : g < 7) (hG : GI s G g)
    (hpc : G.pc = B.entry + 124) :
    ∃ G', Reaches H image G G' (gsteps (rhoN s % 21) g) (gcyc (rhoN s % 21) g) [] ∧
      G'.pc = B.entry + 196 ∧ G'.getReg .x6 = 7 ∧ GI s G' (g + 1) := by
  have hρ := hs.rho
  have hrs : rhoN s % 21 < 21 := Nat.mod_lt _ (by norm_num)
  have hcw : CODEWORDS = 118119665664 := rfl
  have se : signExtend12 (0x568 : BitVec 12) = BitVec.ofNat 64 1384 := rfl
  have k1 : ∀ (t : MachineState) p a, (t.setPC p).getByte a = t.getByte a := fun _ _ _ => rfl
  have k2 : ∀ (t : MachineState) r v a, (t.setReg r v).getByte a = t.getByte a := by
    intro t r v a; cases r <;> rfl
  have k3 : ∀ (t : MachineState) r v a, (t.setReg r v).getMem a = t.getMem a := by
    intro t r v a; cases r <;> rfl
  -- lbu REV[g]
  have hv1 : accessValid (G.getReg .x18 + signExtend12 0x568) 1 = true := by
    rw [hG.x18, se, W_add _ _ (by omega)]; simp only [accessValid, rangeValid, MEMORY_BYTES]
    rw [toNat_W (by omega)]; simp; omega
  have st₁ := Steps.lbu (B.lbuRev G hpc) hv1
  rw [hG.x18, se, W_add _ _ (by omega), show g + 1384 = 1384 + g by omega, hG.rev g (by omega)] at st₁
  set G₁ := (G.setReg .x6 ((BitVec.ofNat 8 (if isRev (rhoN s % 21) g then 1 else 0)).zeroExtend 64)).setPC (G.pc + 4)
  have hpc₁ : G₁.pc = B.entry + 128 := by show G.pc + 4 = _; rw [hpc, B.pcG1]
  have h6₁ : G₁.getReg .x6 = (BitVec.ofNat 8 (if isRev (rhoN s % 21) g then 1 else 0)).zeroExtend 64 := by
    simp only [G₁, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; rfl
  have hreg₁ : ∀ q, q ≠ .x6 → G₁.getReg q = G.getReg q := by
    intro q h; simp only [G₁, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    cases q <;> first | exact absurd rfl h | rfl
  have hmem₁ : ∀ a, G₁.getMem a = G.getMem a := fun a => rfl
  have st₂ := branch_g B G₁ hpc₁
  have hlo : ∀ x : Word, (x.toNat < 1384 ∨ 1432 ≤ x.toNat) → G₁.getMem x = s.getMem x := fun x hx => by
    rw [hmem₁, hG.mem x hx]
  by_cases hrev : isRev (rhoN s % 21) g = true
  · ---------------- revealed group
    rw [if_neg (by rw [h6₁, if_pos hrev]; decide)] at st₂
    obtain ⟨u, hstu, hpcu, h6u, h10u, h11u, h12u, h13u, h14u, h20u, h31u, hregu, hmemu⟩ :=
      B.call2 (G₁.setPC (B.entry + 132)) rfl
    have hgetu : ∀ q, q ≠ .x6 → (G₁.setPC (B.entry + 132)).getReg q = G.getReg q := fun q h => by
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hreg₁ q h]
    have e14 : u.getReg .x14 = BitVec.ofNat 64 (1392 + 4 * g) := by
      rw [h14u, hgetu .x18 (by decide), hG.x18]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_W (by omega), toNat_W (by omega), Nat.shiftLeft_eq,
        show (1392 : Word).toNat = 1392 from rfl]
      omega
    have hx20 : (G.getReg .x20).toNat = rhoN s / 21 / 20176 / 528 ^ nrev (rhoN s % 21) g := hG.x20
    have e10 : (u.getReg .x10).toNat = rhoN s / 21 / 20176 / 528 ^ nrev (rhoN s % 21) g % 528 := by
      rw [h10u, hgetu .x20 (by decide), remu_toNat _ _ (by decide), hx20]; rfl
    have hsp : u.getReg .x2 = BitVec.ofNat 64 DB := by
      rw [hregu .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgetu .x2 (by decide), hG.regs .x2 (by decide)]; exact hs.sp
    have hLu : Loaded u := loaded_of_frame hs.loaded (fun x hx => by
      rw [hmemu, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hlo x hx])
    have hpre := pre_rev u hLu hsp (by rw [e10]; omega) h11u
      (by rw [h12u, hregu .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]) h13u (by rw [e14, toNat_W (by omega)]; omega) (by rw [h31u]; exact B.link2)
    obtain ⟨u₂, r₂, hpc₂, hpost⟩ := (UTUPLE.contract B.utuple H 32).call
      (((Reaches.of_steps st₁).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps hstu)) hpcu hpre
    rw [h31u] at hpc₂
    obtain ⟨u₃, hst₃, hpc₃, hreg₃, hmem₃⟩ := B.jnext u₂ hpc₂
    obtain ⟨G', hstG, hpcG, h18G, h6G, hregG, hmemG⟩ := B.next u₃ hpc₃
    have hr3 : UTUPLE.rr u = 3 := by simp [UTUPLE.rr, h11u]
    have he3 : UTUPLE.ee u = 31 := by simp [UTUPLE.ee, h13u]
    have hnr := nrev_succ (rhoN s % 21) hrs g hg
    rw [if_pos hrev] at hnr
    have hnl := nrev_le (rhoN s % 21) hrs g (by omega)
    -- the memory of G' against G
    have hbyteG : ∀ a, G'.getByte a = u₂.getByte a := fun a => by
      rw [getByte_congr hmemG, getByte_congr hmem₃]
    have hfr : ∀ a : Word, (∀ i < 3, a.toNat ≠ 1392 + 4 * g + i) → G'.getByte a = G.getByte a := by
      intro a ha
      rw [hbyteG, hpost.bytes a (by rw [hr3, e14, toNat_W (by omega)]; exact ha), getByte_congr hmemu, k1, k1, k2]
    refine ⟨G', ((r₂.trans (Reaches.of_steps hst₃)).trans (Reaches.of_steps hstG)).of_eq ?_ ?_ (by simp),
      hpcG, h6G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [gsteps, if_pos hrev, hr3, he3]
    · simp only [gcyc, if_pos hrev, hr3, he3]
    · rw [h18G, hreg₃, hpost.regs .x18 (by decide),
        hregu .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgetu .x18 (by decide), hG.x18, show (1 : Word) = BitVec.ofNat 64 1 from rfl, W_add _ _ (by omega)]
    · rw [hregG .x19 (by decide) (by decide), hreg₃, hpost.regs .x19 (by decide),
        hregu .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgetu .x19 (by decide), hG.x19, hnr, show g + 1 - (nrev (rhoN s % 21) g + 1) = g - nrev (rhoN s % 21) g by omega]
    · show (G'.getReg .x20).toNat = _
      rw [hregG .x20 (by decide) (by decide), hreg₃, hpost.regs .x20 (by decide), h20u, hgetu .x20 (by decide),
        divu_toNat _ _ (by decide), hx20, hnr, pow_succ, Nat.div_div_eq_div_mul]
      rfl
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      obtain ⟨h6, h7, h10, h11, h12, h13, h14, h18, h19, h20, h28, h31⟩ := hq
      rw [hregG q h6 h18, hreg₃, hpost.regs q (by simp [h6, h7, h10, h11, h13, h14, h28]),
        hregu q h6 h10 h11 h12 h13 h14 h20 h31, hgetu q h6, hG.regs q (by simp [*])]
    · intro g' hg'
      rw [hfr _ (by intro i hi; rw [toNat_W (by omega)]; omega), hG.rev g' hg']
    · intro g' hg' i hi
      by_cases hgg : g' = g
      · subst hgg
        by_cases hi3 : i < 3
        · rw [hbyteG]
          have := hpost.out i (by rw [hr3]; exact hi3)
          rw [e14, W_add _ _ (by omega)] at this
          rw [this, hr3, he3, if_pos (by omega)]
          simp only [mword, if_pos hrev, if_pos hi3, UTUPLE.rho, e10]
          by_cases hh : g' = hiOf (rhoN s % 21)
          · rw [if_pos hh, nrev_hi (rhoN s % 21) hrs g' hg hrev hh, pow_one]
            rw [Nat.mod_eq_of_lt (by
              have : rhoN s / 21 / 20176 < 528 * 528 := by
                rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
              exact Nat.div_lt_of_lt_mul this)]
          · rw [if_neg hh, nrev_lo (rhoN s % 21) hrs g' hg hrev hh, pow_zero, Nat.div_one]
        · rw [hfr _ (by intro j hj; rw [toNat_W (by omega)]; omega), hG.word g' hg' i hi, if_neg (by omega),
            if_pos (by omega)]
          simp only [mword, if_pos hrev, if_neg hi3]
      · rw [hfr _ (by intro j hj; rw [toNat_W (by omega)]; omega), hG.word g' hg' i hi]
        by_cases hlt : g' < g
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro j hj
      rw [hfr _ (by intro i hi; rw [toNat_W (by omega)]; omega), hG.ht j hj]
    · intro x hx
      rw [hmemG, hmem₃, hpost.mem x (by
          intro i hi e
          rw [hr3] at hi
          rw [e14, W_add _ _ (by omega), align_eq, toNat_W (by omega)] at e
          subst e; rw [toNat_W (by omega)] at hx; omega),
        hmemu, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hlo x hx]
  · ---------------- hidden group
    have hrevf : isRev (rhoN s % 21) g = false := by simpa using hrev
    rw [if_pos (by rw [h6₁, if_neg hrev]; decide)] at st₂
    have hb := hid_lt (rhoN s % 21) hrs g hg hrevf
    have hnl := nrev_le (rhoN s % 21) hrs g (by omega)
    set G₂ := G₁.setPC (B.entry + 172)
    have hv3 : accessValid (G₂.getReg .x19 + signExtend12 0) 1 = true := by
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hreg₁ .x19 (by decide), hG.x19,
        show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero]
      simp only [accessValid, rangeValid, MEMORY_BYTES]; rw [toNat_W (by omega)]; simp; omega
    have st₃ := Steps.lbu (B.lbuHid G₂ rfl) hv3
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hreg₁ .x19 (by decide), hG.x19,
      show signExtend12 (0 : BitVec 12) = 0 from rfl, add_zero, k1, getByte_congr hmem₁,
      hG.ht _ (by omega)] at st₃
    set hv := ut 5 16 25 (rhoN s / 21 % 20176) (g - nrev (rhoN s % 21) g)
    set G₃ := (G₂.setReg .x6 ((BitVec.ofNat 8 hv).zeroExtend 64)).setPC (G₂.pc + 4)
    obtain ⟨u, hstu, hpcu, h19u, h7u, hregu, hmemu⟩ := B.hid G₃ (by show G₂.pc + 4 = _; exact B.pcH1)
    have hgetu : ∀ q, q ≠ .x6 → G₃.getReg q = G.getReg q := fun q h => by
      simp only [G₃, G₂, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
      rw [show (G₁.setPC (B.entry + 172)).setReg .x6 _ = (G₁.setReg .x6 ((BitVec.ofNat 8 hv).zeroExtend 64)).setPC
        (B.entry + 172) from by cases G₁; rfl]
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
      rw [show (G₁.setReg .x6 _).getReg q = G₁.getReg q from by cases q <;> first | exact absurd rfl h | rfl,
        hreg₁ q h]
    have h6₃ : G₃.getReg .x6 = (BitVec.ofNat 8 hv).zeroExtend 64 := by
      simp only [G₃, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; rfl
    have e7 : u.getReg .x7 = BitVec.ofNat 64 (4 * g) := by
      rw [h7u, hgetu .x18 (by decide), hG.x18]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, toNat_W (by omega), toNat_W (by omega), Nat.shiftLeft_eq]; omega
    have se2 : signExtend12 (0x573 : BitVec 12) = BitVec.ofNat 64 1395 := rfl
    have hv4 : accessValid (u.getReg .x7 + signExtend12 0x573) 1 = true := by
      rw [e7, se2, W_add _ _ (by omega)]; simp only [accessValid, rangeValid, MEMORY_BYTES]
      rw [toNat_W (by omega)]; simp; omega
    have st₄ := Steps.sb (B.sbHid u hpcu) hv4
    rw [e7, se2, W_add _ _ (by omega), hregu .x6 (by decide) (by decide), h6₃] at st₄
    set u₄ := (u.setByte (BitVec.ofNat 64 (4 * g + 1395)) (((BitVec.ofNat 8 hv).zeroExtend 64).truncate 8)).setPC
      (u.pc + 4)
    obtain ⟨G', hstG, hpcG, h18G, h6G, hregG, hmemG⟩ := B.next u₄ (by show u.pc + 4 = _; rw [hpcu, B.pcH2])
    have hnr := nrev_succ (rhoN s % 21) hrs g hg
    rw [if_neg hrev, add_zero] at hnr
    have hval : ((BitVec.ofNat 8 hv).zeroExtend 64).truncate 8 = BitVec.ofNat 8 hv := by
      apply BitVec.eq_of_toNat_eq; simp
    have hmemu₄ : ∀ x, x ≠ alignToDword (BitVec.ofNat 64 (4 * g + 1395)) → G'.getMem x = G.getMem x := by
      intro x hx
      rw [hmemG]; simp only [u₄, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]
      rw [getMem_setByte _ _ _ _ hx, hmemu]
      simp only [G₃, G₂, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC]; rw [k3]; rfl
    have hbyteu₄ : ∀ a : Word, G'.getByte a = if 4 * g + 1395 = a.toNat then BitVec.ofNat 8 hv else G.getByte a := by
      intro a
      rw [getByte_congr hmemG]; simp only [u₄]
      rw [k1, getByte_setByte, toNat_W (by omega), hval, getByte_congr hmemu]
      simp only [G₃, G₂]; rw [k1, k2, k1]
      simp only [G₁]; rw [k1, k2]
    refine ⟨G', ((((((Reaches.of_steps st₁).trans (Reaches.of_steps st₂)).trans (Reaches.of_steps st₃)).trans
      (Reaches.of_steps hstu)).trans (Reaches.of_steps st₄)).trans (Reaches.of_steps hstG)).of_eq
      (by simp [gsteps, hrevf]) (by simp [gcyc, hrevf]) (by simp), hpcG, h6G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h18G]; simp only [u₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]
      rw [hregu .x18 (by decide) (by decide), hgetu .x18 (by decide), hG.x18,
        show (1 : Word) = BitVec.ofNat 64 1 from rfl, W_add _ _ (by omega)]
    · rw [hregG .x19 (by decide) (by decide)]; simp only [u₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC,
        getReg_setByte]
      rw [h19u, hgetu .x19 (by decide), hG.x19, show (1 : Word) = BitVec.ofNat 64 1 from rfl,
        W_add _ _ (by omega), hnr, show 1424 + (g - nrev (rhoN s % 21) g) + 1 = 1424 + (g + 1 - nrev (rhoN s % 21) g) by omega]
    · show (G'.getReg .x20).toNat = _
      rw [hregG .x20 (by decide) (by decide)]; simp only [u₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC,
        getReg_setByte]
      rw [hregu .x20 (by decide) (by decide), hgetu .x20 (by decide), hG.x20, hnr]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      obtain ⟨h6, h7, h10, h11, h12, h13, h14, h18, h19, h20, h28, h31⟩ := hq
      rw [hregG q h6 h18]; simp only [u₄, ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, getReg_setByte]
      rw [hregu q h7 h19, hgetu q h6, hG.regs q (by simp [*])]
    · intro g' hg'
      rw [hbyteu₄, toNat_W (by omega), if_neg (by omega), hG.rev g' hg']
    · intro g' hg' i hi
      rw [hbyteu₄, toNat_W (by omega), hG.word g' hg' i hi]
      by_cases h3 : 4 * g + 1395 = 1392 + 4 * g' + i
      · have hgg : g' = g := by omega
        have hi3 : i = 3 := by omega
        subst hgg; subst hi3
        rw [if_pos h3, if_pos (by omega)]
        simp only [mword, hrevf, if_true, Bool.false_eq_true, if_false]
        rfl
      · rw [if_neg h3]
        by_cases hgg : g' = g
        · subst hgg
          rw [if_neg (by omega), if_pos (by omega)]
          simp only [mword, hrevf, Bool.false_eq_true, if_false, if_neg (show i ≠ 3 by omega)]
        · by_cases hlt : g' < g
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
    · intro j hj
      rw [hbyteu₄, toNat_W (by omega), if_neg (by omega), hG.ht j hj]
    · intro x hx
      rw [hmemu₄ x (by
          rw [align_eq, toNat_W (by omega)]; intro e; subst e; rw [toNat_W (by omega)] at hx; omega),
        hG.mem x hx]

end

theorem group_costs : ∀ r < 21, (∑ g ∈ Finset.range 7, (gsteps r g + 1)) = 659 ∧
    (∑ g ∈ Finset.range 7, (gcyc r g + 1)) = 671 := by decide

theorem revByte_eq (ρ : ℕ) (h : ρ < CODEWORDS) (g : Fin child.k) :
    revByte ρ g = if isRev (ρ % 21) g then 1 else 0 := by
  by_cases hr : isRev (ρ % 21) g = true
  · obtain ⟨a, ha, -⟩ := cw_rev ρ h g hr; simp [revByte, ha, hr]
  · obtain ⟨b, hb, -⟩ := cw_hid ρ h g (by simpa using hr); simp [revByte, hb, hr]

theorem wordByte_eq (ρ : ℕ) (h : ρ < CODEWORDS) (g : Fin child.k) (i : ℕ) :
    wordByte ρ g i = mword ρ g i := by
  by_cases hr : isRev (ρ % 21) g = true
  · obtain ⟨a, ha, hav⟩ := cw_rev ρ h g hr
    simp only [wordByte, ha, mword, hr, if_true]
    by_cases hi : i < 3
    · rw [dif_pos hi, if_pos hi]; exact hav ⟨i, hi⟩
    · rw [dif_neg hi, if_neg hi]
  · have hf : isRev (ρ % 21) g = false := by simpa using hr
    obtain ⟨b, hb, hbv⟩ := cw_hid ρ h g hf
    simp only [wordByte, hb, mword, hf, Bool.false_eq_true, if_false]
    by_cases hi : i = 3
    · rw [if_pos hi, if_pos hi, hbv]
    · rw [if_neg hi, if_neg hi]

/-- What UNRANK leaves (REV, WORD as `Spec.unrankCodeword`, see `revByte`, `wordByte`). -/
structure Post (s t : MachineState) : Prop where
  rev : ∀ g : Fin child.k, t.getByte (BitVec.ofNat 64 (1384 + g)) = BitVec.ofNat 8 (revByte (rhoN s) g)
  rev7 : t.getByte (BitVec.ofNat 64 1391) = 0
  word : ∀ g : Fin child.k, ∀ i < 4,
    t.getByte (BitVec.ofNat 64 (1392 + 4 * g + i)) = BitVec.ofNat 8 (wordByte (rhoN s) g i)
  mem : ∀ x : Word, (x.toNat < 1384 ∨ 1432 ≤ x.toNat) → t.getMem x = s.getMem x
  regs : RegsPreserved s t [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x18, .x19, .x20, .x28, .x31]

section
variable {image : Image} (B : Blocks image) (H : Hash)

/-- **UNRANK**: `954 + 4 hi` steps and `978 + 4 hi` cycles (`hi` = the larger revealed group, `1 ≤ hi ≤ 6`;
the subset loop runs `hi - 1` times), no oracle input. -/
theorem contract :
    Routine H image B.entry .x1 Pre (fun s => 954 + 4 * hiOf (rhoN s % 21))
      (fun s => 978 + 4 * hiOf (rhoN s % 21)) (fun _ => []) Post := by
  intro s hpc hs
  have hrs : rhoN s % 21 < 21 := Nat.mod_lt _ (by norm_num)
  obtain ⟨G, rA, hpcG, hGI⟩ := phaseA B H s hpc hs
  let P : MachineState → ℕ → ℕ → List Query → Prop := fun t k c qs =>
    ∃ g ≤ 7, ((g < 7 ∧ t.pc = B.entry + 124) ∨ (g = 7 ∧ t.pc = B.entry + 200)) ∧ GI s t g ∧
      k = ∑ x ∈ Finset.range g, (gsteps (rhoN s % 21) x + 1) ∧
      c = ∑ x ∈ Finset.range g, (gcyc (rhoN s % 21) x + 1) ∧ qs = []
  obtain ⟨t, k, c, qs, rl, ⟨g, hg7, hpct, hGt, hk, hc, hq⟩, hdone⟩ :=
    Reaches.loop (H := H) P (fun t => (t.getReg .x18).toNat = 7) (fun t => 7 - (t.getReg .x18).toNat)
      ⟨0, by omega, Or.inl ⟨by omega, hpcG⟩, hGI, by simp, by simp, rfl⟩
      (by
        intro t k c qs _ ⟨g, hg7, hpct, hGt, hk, hc, hq⟩ hnd
        have hx18 : (t.getReg .x18).toNat = g := by rw [hGt.x18, toNat_W (by omega)]
        have hg : g < 7 := by omega
        have hpc124 : t.pc = B.entry + 124 := by rcases hpct with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
        obtain ⟨G', r', hpc', h6', hGI'⟩ := giter B H s t hs g hg hGt hpc124
        have st := branch_n B G' hpc'
        have hne : (G'.getReg .x18 ≠ G'.getReg .x6) ↔ g + 1 ≠ 7 := by
          rw [hGI'.x18, h6', show (7 : Word) = BitVec.ofNat 64 7 from rfl]
          constructor
          · intro h e; exact h (by rw [e])
          · intro h e; have := congrArg BitVec.toNat e; rw [toNat_W (by omega), toNat_W (by omega)] at this
            exact h this
        refine ⟨G'.setPC (if G'.getReg .x18 ≠ G'.getReg .x6 then B.entry + 124 else B.entry + 200), _, _, [],
          (r'.trans (Reaches.of_steps st)).of_eq rfl rfl rfl,
          ⟨g + 1, by omega, ?_, ?_, ?_, ?_, by simp [hq]⟩, ?_⟩
        · by_cases h : g + 1 = 7
          · right; refine ⟨h, ?_⟩; show (if _ then _ else _) = _; rw [if_neg (by rw [hne]; omega)]
          · left; refine ⟨by omega, ?_⟩; show (if _ then _ else _) = _; rw [if_pos (by rw [hne]; exact h)]
        · exact { x18 := by rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hGI'.x18
                  x19 := by rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hGI'.x19
                  x20 := by rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hGI'.x20
                  regs := fun q hq => by rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]; exact hGI'.regs q hq
                  rev := fun g' hg' => hGI'.rev g' hg'
                  word := fun g' hg' i hi => hGI'.word g' hg' i hi
                  ht := fun j hj => hGI'.ht j hj
                  mem := fun x hx => hGI'.mem x hx }
        · rw [hk, Finset.sum_range_succ]
        · rw [hc, Finset.sum_range_succ]
        · show 7 - ((G'.setPC _).getReg .x18).toNat < 7 - (t.getReg .x18).toNat
          rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hGI'.x18, toNat_W (by omega), hx18]; omega)
  have hg : g = 7 := by rw [hGt.x18, toNat_W (by omega)] at hdone; exact hdone
  subst hg
  have hpc200 : t.pc = B.entry + 200 := by rcases hpct with ⟨h, _⟩ | ⟨_, h⟩; omega; exact h
  have r₂ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t hpc200))
  obtain ⟨cs, cc⟩ := group_costs _ hrs
  refine ⟨_, ((rA.trans rl).trans r₂).of_eq ?_ ?_ (by simp [hq]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce; rw [hk, cs]; omega
  · beta_reduce; rw [hc, cc]; omega
  · show (t.getReg .x1 &&& ~~~1#64) = _
    rw [hGt.regs .x1 (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hs.link
  · intro g'
    show (t.setPC _).getByte _ = _
    rw [show ∀ (u : MachineState) p a, (u.setPC p).getByte a = u.getByte a from fun _ _ _ => rfl,
      hGt.rev g' (by have := g'.isLt; simp only [show child.k = 7 from rfl] at this; omega),
      revByte_eq _ hs.rho]
  · show (t.setPC _).getByte _ = _
    rw [show ∀ (u : MachineState) p a, (u.setPC p).getByte a = u.getByte a from fun _ _ _ => rfl]
    have := hGt.rev 7 (by omega)
    have h7 : isRev (rhoN s % 21) 7 = false := by
      have : ∀ r < 21, isRev r 7 = false := by decide
      exact this _ hrs
    rw [show (1384 + 7 : ℕ) = 1391 from rfl, h7] at this
    rw [this]; rfl
  · intro g' i hi
    have hg' : (g' : ℕ) < 7 := g'.isLt
    show (t.setPC _).getByte _ = _
    rw [show ∀ (u : MachineState) p a, (u.setPC p).getByte a = u.getByte a from fun _ _ _ => rfl,
      hGt.word g' hg' i hi, if_pos hg', wordByte_eq _ hs.rho]
  · intro x hx; exact hGt.mem x hx
  · intro q hq
    show (t.setPC _).getReg q = _
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC]
    exact hGt.regs q (by simpa using hq)

end

end ShrincsGolfCandidate.BigRung.M.Dig.UNRANK

#print axioms ShrincsGolfCandidate.BigRung.M.Dig.UNRANK.contract
