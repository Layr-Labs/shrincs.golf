/-
M.Ver.VLAYERPre (VERIFY-M). VLAYER's precondition, the layer's signature part as the machine reads it, and
the prefix +0 .. +108: q, the counter (GETBITS), the layer digest ODIG (HN), DECODE.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERChains

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Frame Region CB PB NB DB XD read128 read129 tailDw
  tailBit DATA)
open ShrincsGolfCandidate.BigRung.Spec (LAYERS layer frozen)

/-! ### What VLAYER reads -/

/-- `q = idx >> o_i`. -/
def qOf (s : MachineState) (i : Fin LAYERS) : ℕ := (s.getMem 1280).toNat / 2 ^ Spec.offset i

/-- Address of the tail doubleword holding the layer counter's first bit. -/
def ctrAddr (i : Fin LAYERS) : Word := BitVec.ofNat 64 (5328 + 8 * ((le i).counterBit / 64))

/-- The layer counter as GETBITS reads it. -/
def ctrOf (s : MachineState) (i : Fin LAYERS) : ℕ :=
  Lib.field (s.getMem (ctrAddr i)) (s.getMem (ctrAddr i + 8)) ((le i).counterBit % 64) 23

/-- The `l` transmitted values. -/
def valsOf (s : MachineState) (i : Fin LAYERS) : List (BitVec 129) :=
  (List.range (layer i).chains).map fun c => valAt s ((le i).slot + 16 * c) ((le i).extraBit + c)

/-- The authentication path. -/
def pathOf (s : MachineState) (i : Fin LAYERS) : List (BitVec 128) :=
  (List.range (layer i).height).map fun e =>
    read128 s (BitVec.ofNat 64 ((le i).slot + 16 * (layer i).chains + 16 * e))

/-- The layer program VLAYER runs from `s`. -/
def prog (s : MachineState) (i : Fin LAYERS) : Spec.Prog (Option (BitVec 128)) :=
  layerProg i (qOf s i) (read128 s 0xc8) (ctrOf s i) (valsOf s i) (pathOf s i)

/-- VLAYER's precondition. -/
structure Pre (i : Fin LAYERS) (s : MachineState) : Prop where
  a0 : s.getReg .x10 = BitVec.ofNat 64 i
  sp : s.getReg .x2 = BitVec.ofNat 64 DATA.base
  loaded : Image.Loaded s
  idx : (s.getMem 1280).toNat < 2 ^ 39
  zDB : s.getMem 352 = 0 ∧ s.getMem 360 = 0 ∧ s.getMem 368 = 0 ∧ s.getMem 376 = 0
  zNB : s.getMem 232 = 0 ∧ s.getMem 240 = 0 ∧ s.getMem 248 = 0
  zCB : s.getMem 176 = 0 ∧ s.getMem 184 = 0
  zPB : ∀ k < 6, s.getMem (BitVec.ofNat 64 (1232 + 8 * k)) = 0
  link : (s.getReg .x1).toNat % 2 = 0

/-- The memory VLAYER may write. -/
def Writes (a : Word) : Prop :=
  (DB.sub 0 32).contains a ∨ (NB.sub 0 40).contains a ∨ CB.contains a ∨ (PB.sub 0 400).contains a ∨
    XD.contains a

/-- The registers VLAYER may change (all but ra, sp, tp, s0, s1). -/
def clobbers : List Reg := [.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19,
  .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-! ### Word facts -/

theorem or_low (x b : Word) (k : ℕ) (hk : k ≤ 64) (hb : b.toNat < 2 ^ k) (hx : x.toNat % 2 ^ k = 0) :
    (x ||| b).toNat = x.toNat + b.toNat := by
  have h := or_shl b (x >>> k) k hb (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := x.isLt
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hx); omega)
  have hx' : x >>> k <<< k = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hx), Nat.mod_eq_of_lt x.isLt]
  rw [hx', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hx)] at h
  rw [BitVec.or_comm, h]; omega

theorem srl_eq (x : Word) (n : ℕ) (hn : n < 64) :
    BinOp.eval .srl x (BitVec.ofNat 64 n) = BitVec.ofNat 64 (x.toNat / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt (by omega : n < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt hn, toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

/-- The ONODE word CLIMB forms for layer `i`: `(e << 16 | y << 24) | (4 | i << 8)`. -/
theorem onode_word (i e y : ℕ) (hi : i < 4) (he : e < 256) (hy : y < 2 ^ 39) :
    (CLIMB.word (BitVec.ofNat 64 (4 + 256 * i)) 16 24 e y).toNat = Spec.onodeWord i e y := by
  have h1 : (BitVec.ofNat 64 e <<< 16 ||| BitVec.ofNat 64 y <<< 24).toNat = 2 ^ 16 * e + 2 ^ 24 * y := by
    rw [or_shl _ _ _ (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_ofNat_lt (by omega)]; omega)
      (by rw [toNat_ofNat_lt (by omega)]; omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have e16 : (16 : Word).toNat % 64 = 16 := rfl
  have e24 : (24 : Word).toNat % 64 = 24 := rfl
  simp only [CLIMB.word, BinOp.eval, e16, e24]
  rw [or_low _ _ 16 (by norm_num) (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [h1]; omega), h1,
    toNat_ofNat_lt (by omega), Spec.onodeWord, Spec.wordAH]
  ring

/-! ### The prefix -/

/-- `s4 = i << 8 | q << 24` from the numbers. -/
def s4 (i q : ℕ) : Word :=
  BinOp.eval .or (BinOp.eval .sll (BitVec.ofNat 64 i) 8) (BinOp.eval .sll (BitVec.ofNat 64 q) 24)


theorem decode_steps_le (i : Fin LAYERS) (t : MachineState) :
    Dig.DECODE.steps (layer i) t ≤ 184 ∧ Dig.DECODE.cycles (layer i) t ≤ 328 := by
  obtain ⟨-, -, -, -, -, hl24, -⟩ := consts i
  have hs : (layer i).split ≤ (layer i).chains := (Dig.DECODE.layerOk i).split_le
  unfold Dig.DECODE.steps Dig.DECODE.cycles
  constructor <;> split_ifs <;> omega

/-- The ODIG input from the buffer words. -/
theorem odig_eq (i : Fin LAYERS) (q ctr : ℕ) (hq : q < 2 ^ 39) (m0 m1 : Word) :
    queryOfWords 0 [BinOp.eval .or (s4 i q) 5, BitVec.ofNat 64 ctr, m0, m1, 0, 0, 0, 0] =
      Spec.layerInput i q (m1 ++ m0) ctr := by
  have hw : BinOp.eval .or (s4 i q) 5 = Spec.AH 5#8 i 0#8 (BitVec.ofNat 40 q) := by
    apply BitVec.eq_of_toNat_eq
    have := ah_word i q 5 i.isLt hq (by norm_num)
    rw [show BinOp.eval .or (s4 i q) 5 = BinOp.eval .or (s4 i q) (BitVec.ofNat 64 5) from rfl]
    simp only [s4] at *
    rw [this, Spec.wordAH_toNat 5 i 0 q (by norm_num) (by norm_num) (by omega)]
  have h0 : m0 = ShrincsGolfCandidate.BigRung.Rv.lo64 (m1 ++ m0) := (ShrincsGolfCandidate.BigRung.Rv.lo64_append _ _).symm
  have h1 : m1 = ShrincsGolfCandidate.BigRung.Rv.hi64 (m1 ++ m0) := (ShrincsGolfCandidate.BigRung.Rv.hi64_append _ _).symm
  have := Lib.odig_words i (BitVec.ofNat 40 q) (BitVec.ofNat 64 ctr) (m1 ++ m0)
  rw [ShrincsGolfCandidate.BigRung.Rv.lo64_append, ShrincsGolfCandidate.BigRung.Rv.hi64_append] at this
  rw [hw, this]
  rfl

section
variable {image : Image} (B : Blocks image)

/-- The input retained in the digest buffer for subsequent candidate counters. -/
structure TrialWords (i : Fin LAYERS) (s t : MachineState) (counter : Nat) : Prop where
  header : t.getMem 320 = BinOp.eval .or (s4 i (qOf s i)) 5
  ctr : t.getMem 328 = BitVec.ofNat 64 counter
  lo : t.getMem 336 = s.getMem 200
  hi : t.getMem 344 = s.getMem 208

/-- The state at the rejection test (+108). -/
structure AtTest (H : Hash) (i : Fin LAYERS) (s t : MachineState) (counter : Nat := ctrOf s i) : Prop where
  pc : t.pc = B.entry + 108
  x18 : t.getReg .x18 = E i
  x19 : t.getReg .x19 = BitVec.ofNat 64 (qOf s i)
  x20 : t.getReg .x20 = s4 i (qOf s i)
  w0 : t.getMem 0xc8 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) counter)).extractLsb' 0 64
  w1 : t.getMem 0xd0 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) counter)).extractLsb' 64 64
  res : t.getReg .x10 = if Spec.AcceptWords (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat then 0 else 1
  digits : Spec.AcceptWords (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat → ∀ c < (layer i).chains,
    t.getByte (Dig.DECODE.xdAddr c) =
      BitVec.ofNat 8 (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat c)
  frame : ∀ a, ¬ Writes a → t.getMem a = s.getMem a
  nb : ∀ a, ¬ (NB.sub 8 32).contains a → ¬ (DB.sub 0 32).contains a → ¬ XD.contains a → t.getMem a = s.getMem a
  regs : RegsPreserved s t [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x28, .x29, .x31]

  held : TrialWords i s t counter

set_option maxHeartbeats 1000000 in
theorem pre_hn (H : Hash) (i : Fin LAYERS) (s : MachineState) (hpc : s.pc = B.entry) (hs : Pre i s) :
    ∃ t₃ t₄, Reaches H image s t₄ 44 (43 + (3 + 130 * (Lib.HN.blocks t₃ + 1)))
        [Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i)] ∧ Lib.HN.blocks t₃ = 0 ∧
      t₄.pc = B.entry + 100 ∧ t₄.getReg .x18 = E i ∧ t₄.getReg .x19 = BitVec.ofNat 64 (qOf s i) ∧
      t₄.getReg .x20 = s4 i (qOf s i) ∧
      t₄.getMem 0xc8 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))).extractLsb' 0 64 ∧
      t₄.getMem 0xd0 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))).extractLsb' 64 64 ∧
      TrialWords i s t₄ (ctrOf s i) ∧
      (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x28, .x29, .x31] →
        t₄.getReg r = s.getReg r) ∧
      (∀ a, ¬ (NB.sub 8 32).contains a → ¬ (DB.sub 0 32).contains a → t₄.getMem a = s.getMem a) := by
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hi4 : (i : ℕ) < 4 := i.isLt
  have hD : DATA.base = 16776576 := rfl
  have hent : ent s = E i := by
    apply BitVec.eq_of_toNat_eq
    rw [ent, hs.sp, hs.a0, E_toNat]
    simp only [BinOp.eval, BitVec.toNat_add, BitVec.toNat_mul, toNat_ofNat_lt (by simp only [DATA]; omega :
      DATA.base < 2 ^ 64), toNat_ofNat_lt (by omega : (i : ℕ) < 2 ^ 64), show (24 : Word).toNat = 24 from rfl,
      show (512 : Word).toNat = 512 from rfl]
    rw [hD]; omega
  have fO : BigRung.Rv.hw (s.getMem (E i + 8)) 1 = BitVec.ofNat 64 (Spec.offset i) := by
    have := entry_word i s hs.loaded 5 (by norm_num); rw [← ho]; exact this
  have fC : BigRung.Rv.hw (s.getMem (E i + 16)) 1 = BitVec.ofNat 64 (le i).counterBit :=
    entry_word i s hs.loaded 9 (by norm_num)
  have hq : qW s = BitVec.ofNat 64 (qOf s i) := by
    rw [qW, hent, fO, srl_eq _ _ (by omega)]; rfl
  have hqlt : qOf s i < 2 ^ 39 := lt_of_le_of_lt (Nat.div_le_self _ _) hs.idx
  have h4 : s4W s = s4 i (qOf s i) := by rw [s4W, hq, hs.a0]; rfl
  -- A
  obtain ⟨t₁, hst₁, hpc₁, h10₁, h11₁, h12₁, h18₁, h19₁, h20₁, h31₁, hreg₁, hmem₁⟩ := B.start s hpc (by
    rw [OblA, hent]
    refine ⟨?_, E_valid2 i 18 (by norm_num) (by norm_num), E_align i, E_valid2 i 10 (by norm_num) (by norm_num)⟩
    rw [show E i + 16 = E i + BitVec.ofNat 64 16 from rfl, E_add i 16 (by norm_num)]
    exact CLIMB.ne_lit (n := 320) (by rw [toNat_ofNat_lt (by rw [hD]; omega)]; rw [hD]; omega) (by norm_num))
  have r₁ := Reaches.of_steps (H := H) hst₁
  -- GETBITS
  have hpos : Lib.GETBITS.pos t₁ = (le i).counterBit := by
    rw [Lib.GETBITS.pos, h11₁, hent, fC, toNat_ofNat_lt (n := (le i).counterBit) (by omega)]
  obtain ⟨t₂, r₂, hpc₂, hpost₂⟩ := (Lib.GETBITS.contract B.getbits H).call r₁ hpc₁ (by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Lib.GETBITS.width, h12₁]; decide
    · rw [h10₁]; decide
    · rw [h10₁, hpos, show (5328 : Word).toNat = 5328 from rfl]; simp only [MEMORY_BYTES]; omega
    · rw [h31₁]; exact B.even68)
  rw [h31₁] at hpc₂
  have hbase : Lib.GETBITS.base t₁ = ctrAddr i := by
    rw [hpost₂.addr, h10₁, hpos, ctrAddr]
    exact ofNat_add 5328 (8 * ((le i).counterBit / 64)) (by omega)
  have hctr : t₂.getReg .x10 = BitVec.ofNat 64 (ctrOf s i) := by
    rw [hpost₂.value, hbase, hpos, ctrOf]
    have n1 : ctrAddr i ≠ 320 := by
      rw [ctrAddr]; exact CLIMB.ne_lit (n := 320) (by rw [toNat_ofNat_lt (by omega)]; omega) (by norm_num)
    have n2 : ctrAddr i + 8 ≠ 320 := by
      have e : ctrAddr i + 8 = BitVec.ofNat 64 (5328 + 8 * ((le i).counterBit / 64) + 8) :=
        ofNat_add (5328 + 8 * ((le i).counterBit / 64)) 8 (by omega)
      rw [e]; exact CLIMB.ne_lit (n := 320) (by rw [toNat_ofNat_lt (by omega)]; omega) (by norm_num)
    rw [hmem₁, if_neg n1, hmem₁, if_neg n2, Lib.GETBITS.width, h12₁]; rfl
  have hr₂ : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x28, .x29, .x31] →
      t₂.getReg r = s.getReg r := fun r h => by
    rw [hpost₂.regs r (fun hm => h (by simp at hm ⊢; tauto)), hreg₁ r (fun hm => h (by simp at hm ⊢; tauto))]
  have hm₂ : ∀ a, t₂.getMem a = if a = 320 then BinOp.eval .or (s4 i (qOf s i)) 5 else s.getMem a := by
    intro a; rw [hpost₂.mem, hmem₁, h4]
  -- B: DB words, HN(DB, 64)
  obtain ⟨t₃, hst₃, hpc₃, h10₃, h11₃, h31₃, hreg₃, hmem₃⟩ := B.dig t₂ hpc₂
  have r₃ := Reaches.of_steps (H := H) hst₃
  obtain ⟨t₄, r₄, hpc₄, hpost₄⟩ := (Lib.HN.contract B.hn H).call (r₂.trans r₃) hpc₃
    ⟨by rw [h11₃]; decide, by rw [h11₃]; decide, by rw [h10₃]; decide, by rw [h10₃, h11₃]; decide,
      by rw [h31₃]; exact B.even100⟩
  rw [h31₃] at hpc₄
  have e320 : t₃.getMem 320 = BinOp.eval .or (s4 i (qOf s i)) 5 := by
    rw [hmem₃, if_neg (by decide), if_neg (by decide), if_neg (by decide), hm₂, if_pos rfl]
  have e328 : t₃.getMem 328 = BitVec.ofNat 64 (ctrOf s i) := by
    rw [hmem₃, if_neg (by decide), if_neg (by decide), if_pos rfl, hctr]
  have e336 : t₃.getMem 336 = s.getMem 200 := by
    rw [hmem₃, if_neg (by decide), if_pos rfl, hm₂, if_neg (by decide)]
  have e344 : t₃.getMem 344 = s.getMem 208 := by
    rw [hmem₃, if_pos rfl, hm₂, if_neg (by decide)]
  have hq₄ : Lib.HN.query t₃ = Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i) := by
    have hb : Lib.HN.blocks t₃ = 0 := by simp [Lib.HN.blocks, h11₃]
    rw [Lib.HN.query, hb, h10₃]
    change queryOfWords 0 [t₃.getMem 320, t₃.getMem 328, t₃.getMem 336, t₃.getMem 344, t₃.getMem 352,
      t₃.getMem 360, t₃.getMem 368, t₃.getMem 376] = _
    obtain ⟨z1, z2, z3, z4⟩ := hs.zDB
    have ez : ∀ a : Word, a ≠ 344 → a ≠ 336 → a ≠ 328 → a ≠ 320 → t₃.getMem a = s.getMem a := by
      intro a h1 h2 h3 h4
      rw [hmem₃, if_neg h1, if_neg h2, if_neg h3, hm₂, if_neg h4]
    rw [e320, e328, e336, e344, ez 352 (by decide) (by decide) (by decide) (by decide),
      ez 360 (by decide) (by decide) (by decide) (by decide), ez 368 (by decide) (by decide) (by decide) (by decide),
      ez 376 (by decide) (by decide) (by decide) (by decide), z1, z2, z3, z4, odig_eq i _ _ hqlt]
    rfl
  have hr₄ : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x28, .x29, .x31] →
      t₄.getReg r = s.getReg r := fun r h => by
    rw [hpost₄.regs r (fun hm => h (by simp at hm ⊢; tauto)), hreg₃ r (fun hm => h (by simp at hm ⊢; tauto)),
      hr₂ r (fun hm => h (by simp at hm ⊢; tauto))]
  have hm₄ : ∀ a, ¬ (NB.sub 8 32).contains a → ¬ (DB.sub 0 32).contains a → t₄.getMem a = s.getMem a := by
    intro a h1 h2
    have : a ≠ 320 ∧ a ≠ 328 ∧ a ≠ 336 ∧ a ≠ 344 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h2 (by decide))
    rw [hpost₄.frame a h1, hmem₃, if_neg this.2.2.2, if_neg this.2.2.1, if_neg this.2.1, hm₂, if_neg this.1]
  have hb : Lib.HN.blocks t₃ = 0 := by simp [Lib.HN.blocks, h11₃]
  refine ⟨t₃, t₄, r₄.of_eq rfl rfl (by simp [hq₄]), hb, hpc₄, ?_, ?_, ?_, ?_, ?_, ?_, hr₄, hm₄⟩
  · rw [hpost₄.regs .x18 (by decide), hreg₃ .x18 (by decide), hpost₂.regs .x18 (by decide), h18₁, hent]
  · rw [hpost₄.regs .x19 (by decide), hreg₃ .x19 (by decide), hpost₂.regs .x19 (by decide), h19₁, hq]
  · rw [hpost₄.regs .x20 (by decide), hreg₃ .x20 (by decide), hpost₂.regs .x20 (by decide), h20₁, h4]
  · rw [hpost₄.w0, hq₄]
  · rw [hpost₄.w1, hq₄]

  · exact ⟨(hpost₄.frame 320 (by decide)).trans e320, (hpost₄.frame 328 (by decide)).trans e328,
      (hpost₄.frame 336 (by decide)).trans e336, (hpost₄.frame 344 (by decide)).trans e344⟩

set_option maxRecDepth 20000 in
theorem decode_hash_state (H : Hash) (i : Fin LAYERS) (s t₄ : MachineState) (hs : Pre i s)
    (counter : Nat) (hpc₄ : t₄.pc = B.entry+100) (h18₄ : t₄.getReg .x18 = E i)
    (h19₄ : t₄.getReg .x19 = BitVec.ofNat 64 (qOf s i)) (h20₄ : t₄.getReg .x20 = s4 i (qOf s i))
    (w0₄ : t₄.getMem 200 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) counter)).extractLsb' 0 64)
    (w1₄ : t₄.getMem 208 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) counter)).extractLsb' 64 64)
    (held : TrialWords i s t₄ counter)
    (hr₄ : RegsPreserved s t₄ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x28, .x29, .x31])
    (hm₄ : ∀ a, ¬ (NB.sub 8 32).contains a → ¬ (DB.sub 0 32).contains a → ¬ XD.contains a → t₄.getMem a = s.getMem a) :
    ∃ t k c, Reaches H image t₄ t k c [] ∧ k ≤ 186 ∧ c ≤ 330 ∧ AtTest B H i s t counter := by
  have hD : DATA.base = 16776576 := rfl
  -- C: DECODE
  obtain ⟨t₅, hst₅, hpc₅, h10₅, h31₅, hreg₅, hmem₅⟩ := B.dec t₄ hpc₄
  have r₅ := Reaches.of_steps (H := H) hst₅
  have hload : Image.Loaded t₅ := by
    intro j hj
    have hv : (BitVec.ofNat 64 (DATA.base + 8 * j)).toNat = DATA.base + 8 * j :=
      toNat_ofNat_lt (by rw [hD]; omega)
    have n1 : ¬ (NB.sub 8 32).contains (BitVec.ofNat 64 (DATA.base + 8 * j)) := by
      simp only [Region.contains, Region.sub, NB, hv]; rw [hD]; omega
    have n2 : ¬ (DB.sub 0 32).contains (BitVec.ofNat 64 (DATA.base + 8 * j)) := by
      simp only [Region.contains, Region.sub, DB, hv]; rw [hD]; omega
    rw [hmem₅, hm₄ _ n1 n2 (by simp only [Region.contains, XD, hv]; rw [hD]; omega)]
    exact hs.loaded j hj
  obtain ⟨t₆, r₆, hpc₆, hpost₆⟩ := (Dig.DECODE.contract_layer B.decode H i).call r₅ hpc₅
    ⟨by rw [h10₅, h18₄, E, Image.entryOffset, Nat.add_assoc], hload, by rw [h31₅]; exact B.even108⟩
  rw [h31₅] at hpc₆
  have hcost := decode_steps_le i t₅
  have hm₆ : ∀ a, ¬ XD.contains a → t₆.getMem a = t₄.getMem a := fun a h => by rw [hpost₆.frame a h, hmem₅]
  have w0₆ : t₆.getMem 0xc8 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) counter)).extractLsb' 0 64 := by
    rw [hm₆ _ (by decide), w0₄]
  have w1₆ : t₆.getMem 0xd0 = (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) counter)).extractLsb' 64 64 := by
    rw [hm₆ _ (by decide), w1₄]
  have hlo : Dig.DECODE.lo t₅ = (t₆.getMem 0xc8).toNat := by
    rw [Dig.DECODE.lo, hmem₅, ← hm₆ _ (by decide)]
  have hhi : Dig.DECODE.hi t₅ = (t₆.getMem 0xd0).toNat := by
    rw [Dig.DECODE.hi, hmem₅, ← hm₆ _ (by decide)]
  refine ⟨t₆, _, _, (r₆.of_eq rfl rfl (by simp)), ?_, ?_, ⟨hpc₆, ?_, ?_, ?_, w0₆, w1₆, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hcost.1; omega
  · have := hcost.2; omega
  · rw [hpost₆.regs .x18 (by decide), hreg₅ .x18 (by decide), h18₄]
  · rw [hpost₆.regs .x19 (by decide), hreg₅ .x19 (by decide), h19₄]
  · rw [hpost₆.regs .x20 (by decide), hreg₅ .x20 (by decide), h20₄]
  · rw [hpost₆.result, hlo, hhi]
  · intro hacc c hc
    rw [← hlo, ← hhi] at hacc ⊢
    exact hpost₆.digits hacc c hc
  · intro a ha
    simp only [Writes, not_or] at ha
    rw [hm₆ a ha.2.2.2.2, hm₄ a (fun h => ha.2.1 (Region.contains_of_subset (by decide) h)) ha.1 ha.2.2.2.2]
  · intro a h1 h2 h3
    rw [hm₆ a h3, hm₄ a h1 h2 h3]
  · intro r hr
    rw [hpost₆.regs r (fun hm => hr (by simp at hm ⊢; tauto)), hreg₅ r (fun hm => hr (by simp at hm ⊢; tauto)),
      hr₄ r (fun hm => hr (by simp at hm ⊢; tauto))]
  · exact ⟨(hm₆ 320 (by decide)).trans held.header, (hm₆ 328 (by decide)).trans held.ctr,
      (hm₆ 336 (by decide)).trans held.lo, (hm₆ 344 (by decide)).trans held.hi⟩

theorem pre_run (H : Hash) (i : Fin LAYERS) (s : MachineState) (hpc : s.pc = B.entry) (hs : Pre i s) :
    ∃ t k c, Reaches H image s t k c [Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i)] ∧
      k ≤ 230 ∧ c ≤ 506 ∧ AtTest B H i s t := by
  have hD : DATA.base = 16776576 := rfl
  have hi4 : (i : ℕ) < 4 := i.isLt
  obtain ⟨t₃, t₄, r₄, hb3, hpc₄, h18₄, h19₄, h20₄, w0₄, w1₄, held, hr₄, hm₄⟩ := pre_hn B H i s hpc hs
  obtain ⟨t,k,c,run,hk,hc,ht⟩ := decode_hash_state B H i s t₄ hs _ hpc₄ h18₄ h19₄ h20₄
    w0₄ w1₄ held (fun r hr => hr₄ r (fun hm => hr (by simp at hm ⊢; tauto))) (fun a h1 h2 _ => hm₄ a h1 h2)
  refine ⟨t,_,_,(r₄.trans run).of_eq rfl rfl (by simp),by omega,?_,ht⟩
  rw [hb3]; omega

end

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
