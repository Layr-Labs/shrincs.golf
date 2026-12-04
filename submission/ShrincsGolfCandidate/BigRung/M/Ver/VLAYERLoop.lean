/-
M.Ver.VLAYERLoop (VERIFY-M). One iteration of VLAYER's chain loop (+152 .. +252): LOADV of chain `c`, the
digit from XD, `CB[8] := CW(c, w-1-x)`, STEPS(x) = `Spec.walk`, the end value into PB slot `c`, its extra bit
into the bitmap. 44 + 15 x steps, 44 + 144 x cycles.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERAux

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Frame Region CB PB read128 read129 tailDw tailBit DATA)
open ShrincsGolfCandidate.BigRung.Spec (LAYERS layer frozen)

theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e; apply h
  have := congrArg BitVec.toNat e
  rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this

theorem ofNat_add (a b : ℕ) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add a b).symm

theorem sll4 (n : ℕ) (h : n < 2 ^ 59) : BinOp.eval .sll (BitVec.ofNat 64 n) 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt (by omega)
  have h2 : (BitVec.ofNat 64 (16 * n)).toNat = 16 * n := toNat_ofNat_lt (by omega)
  have h4 : (4 : Word).toNat % 64 = 4 := rfl
  simp only [BinOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h4, h1, h2]
  omega

theorem notCB {a : Word} (h : 192 ≤ a.toNat) : ¬ (CB.sub 0 48).contains a := by
  simp only [Region.contains, Region.sub, CB]; omega

theorem notCB16 {a : Word} (h : 192 ≤ a.toNat) : ¬ (CB.sub 16 32).contains a := by
  simp only [Region.contains, Region.sub, CB]; omega

theorem E_add (i : Fin LAYERS) (k : ℕ) (hk : k < 1000) :
    E i + BitVec.ofNat 64 k = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + k) := by
  have := i.isLt; simp only [LAYERS] at this
  exact ofNat_add _ _ (by simp only [DATA]; omega)

theorem E_add_toNat (i : Fin LAYERS) (k : ℕ) (hk : k < 1000) :
    (E i + BitVec.ofNat 64 k).toNat = DATA.base + 512 + 24 * i + k := by
  have := i.isLt; simp only [LAYERS] at this
  rw [E_add i k hk, toNat_ofNat_lt (by simp only [DATA]; omega)]

theorem E_valid2 (i : Fin LAYERS) (k : ℕ) (hk : k ≤ 22) (h2 : k % 2 = 0) :
    accessValid (E i + BitVec.ofNat 64 k) 2 = true := by
  have := i.isLt; simp only [LAYERS] at this
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    E_add_toNat i k (by omega), DATA]
  omega

theorem E_valid (i : Fin LAYERS) (k : ℕ) (hk : k ≤ 16) (h8 : k % 8 = 0) :
    accessValid (E i + BitVec.ofNat 64 k) 8 = true := by
  have := i.isLt; simp only [LAYERS] at this
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    E_add_toNat i k (by omega), DATA]
  omega

/-- The value of chain `c` as LOADV reads it. -/
def valAt (t : MachineState) (slot bit : ℕ) : BitVec 129 :=
  Spec.mk129 (read128 t (BitVec.ofNat 64 slot)) (tailBit t bit)

/-- The `CW` word the code builds. -/
theorem cw_word (w x c : ℕ) (hx : x < w) (hw : w ≤ 256) (hc : c < 256) :
    BinOp.eval .or (BinOp.eval .sll (BinOp.eval .sub (BinOp.eval .add (BitVec.ofNat 64 w) 18446744073709551615)
      (BitVec.ofNat 64 x)) 8) (BitVec.ofNat 64 c) =
      Spec.CW (BitVec.ofNat 8 c) (BitVec.ofNat 8 (w - 1 - x)) := by
  have e1 : BinOp.eval .sub (BinOp.eval .add (BitVec.ofNat 64 w) 18446744073709551615) (BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (w - 1 - x) := by
    have e : BinOp.eval .sub (BinOp.eval .add (BitVec.ofNat 64 w) 18446744073709551615) (BitVec.ofNat 64 x) =
      BitVec.ofNat 64 w + 18446744073709551615 - BitVec.ofNat 64 x := rfl
    have a1 : (18446744073709551615 : Word).toNat = 2 ^ 64 - 1 := rfl
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, a1, toNat_ofNat_lt (by omega : w < 2 ^ 64),
      toNat_ofNat_lt (by omega : x < 2 ^ 64), toNat_ofNat_lt (by omega : w - 1 - x < 2 ^ 64)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [e1, BinOp.eval, BitVec.or_comm, BinOp.eval, show (8 : Word).toNat % 64 = 8 from rfl,
    or_shl _ _ _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega),
    toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  simp only [Spec.CW, Lib.toNat_append_add, BitVec.toNat_ofNat, show (0#48).toNat = 0 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 8), Nat.mod_eq_of_lt (by omega : w - 1 - x < 2 ^ 8)]
  ring

/-- The registers one iteration may change. -/
def iterClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

section
variable {image : Image} (B : Blocks image)

/-- Hypotheses on the loop head with chain `c` next. -/
structure HeadAt (i : Fin LAYERS) (c x : ℕ) (w0 : Word) (t : MachineState) : Prop where
  pc : t.pc = B.entry + 152
  c_lt : c < (layer i).chains
  x_lt : x < (layer i).radix
  x16 : t.getReg .x16 = BitVec.ofNat 64 c
  x14 : t.getReg .x14 = BitVec.ofNat 64 ((le i).slot + 16 * c)
  x15 : t.getReg .x15 = BitVec.ofNat 64 ((le i).extraBit + c)
  x18 : t.getReg .x18 = E i
  loaded : Image.Loaded t
  xd : t.getByte (Dig.DECODE.xdAddr c) = BitVec.ofNat 8 x
  w0 : t.getMem 0x80 = w0
  z176 : t.getMem 176 = 0
  z184 : t.getMem 184 = 0

/-- From the loop head to the STEPS entry: the buffer is in step format with chain `c`'s value. -/
theorem chain_pre (H : Hash) (i : Fin LAYERS) (c x : ℕ) (w0 : Word) (t : MachineState)
    (ht : HeadAt B i c x w0 t) :
    ∃ t₄, Reaches H image t t₄ 24 24 [] ∧ t₄.pc = B.steps.entry ∧ t₄.getReg .x30 = B.entry + 188 ∧
      Lib.STEPS.count t₄ = x ∧
      Lib.cbWords t₄ = Lib.stepWords w0 (BitVec.ofNat 8 c) (BitVec.ofNat 8 ((layer i).radix - 1 - x))
        (valAt t ((le i).slot + 16 * c) ((le i).extraBit + c)) ∧
      RegsPreserved t t₄ [.x6, .x7, .x13, .x28, .x30, .x31] ∧
      ∀ a, ¬ (CB.sub 0 48).contains a → t₄.getMem a = t.getMem a := by
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hc := ht.c_lt; have hx := ht.x_lt
  have fW : BigRung.Rv.hw (t.getMem (E i)) 3 = BitVec.ofNat 64 (layer i).radix := by
    have := entry_word0 i t ht.loaded 3 (by norm_num); rw [← hw]; exact this
  obtain ⟨t₁, hst₁, hpc₁, h31₁, hreg₁, hmem₁⟩ := B.callLoadv t ht.pc
  have r₁ := Reaches.of_steps (H := H) hst₁
  have hr₁ : ∀ r, r ≠ .x31 → t₁.getReg r = t.getReg r := fun r h => hreg₁ r (by simp [h])
  have hslot : Lib.SlotAddr (t₁.getReg .x14) := by
    rw [hr₁ _ (by decide), ht.x14]
    refine ⟨?_, ?_, ?_⟩ <;> rw [toNat_ofNat_lt (by omega)] <;> omega
  have hbit : Lib.LOADV.bit t₁ < 256 := by
    rw [Lib.LOADV.bit, hr₁ _ (by decide), ht.x15, toNat_ofNat_lt (by omega)]; omega
  obtain ⟨t₂, r₂, hpc₂, hpost₂⟩ := (Lib.LOADV.contract B.loadv H).call r₁ hpc₁
    ⟨hslot, hbit, by rw [h31₁]; exact B.even156⟩
  rw [h31₁] at hpc₂
  have hr₂ : ∀ r, r ∉ [.x6, .x7, .x28, .x31] → t₂.getReg r = t.getReg r := fun r h => by
    rw [hpost₂.regs r (fun hm => h (by simp at hm ⊢; tauto)), hr₁ r (fun e => h (by simp [e]))]
  have hm₂ : ∀ a, ¬ (CB.sub 16 32).contains a → t₂.getMem a = t.getMem a := fun a ha => by
    rw [hpost₂.frame a ha, hmem₁]
  have hval : read129 t₂ 0x90 = valAt t ((le i).slot + 16 * c) ((le i).extraBit + c) := by
    rw [Lib.LOADV.Post.value hpost₂, valAt, Spec.mk129]
    have e1 : Lib.LOADV.bit t₁ = (le i).extraBit + c := by
      rw [Lib.LOADV.bit, hr₁ _ (by decide), ht.x15, toNat_ofNat_lt (by omega)]
    have e2 : t₁.getReg .x14 = BitVec.ofNat 64 ((le i).slot + 16 * c) := by rw [hr₁ _ (by decide), ht.x14]
    simp only [e1, e2, tailBit, tailDw, read128, hmem₁]
  -- lbu a3, XD(a6)
  have hxa : t₂.getReg .x16 + signExtend12 0x548 = Dig.DECODE.xdAddr c := by
    rw [hr₂ _ (by decide), ht.x16, Dig.DECODE.xdAddr, show signExtend12 0x548 = BitVec.ofNat 64 1352 from rfl,
      ofNat_add _ _ (by omega), Nat.add_comm]
  have hst₃ := Lib.Steps.lbu (B.digit t₂ hpc₂) (by
    rw [hxa, accessValid, rangeValid, Dig.DECODE.xdAddr_toNat c (by omega)]; simp [MEMORY_BYTES]; omega)
  have r₃ := Reaches.of_steps (H := H) hst₃
  set t₃ := (t₂.setReg .x13 ((t₂.getByte (t₂.getReg .x16 + signExtend12 0x548)).zeroExtend 64)).setPC
    (t₂.pc + 4) with ht₃
  have hxd₂ : t₂.getByte (Dig.DECODE.xdAddr c) = BitVec.ofNat 8 x := by
    rw [← ht.xd]
    simp only [MachineState.getByte]
    rw [hm₂ _ (by
      rw [Lib.align_eq, Dig.DECODE.xdAddr_toNat c (by omega)]
      simp only [Region.contains, Region.sub, CB, toNat_ofNat_lt (by omega : (1352 + c) / 8 * 8 < 2 ^ 64)]
      omega)]
  have h13₃ : t₃.getReg .x13 = BitVec.ofNat 64 x := by
    change (t₂.getByte (t₂.getReg .x16 + signExtend12 0x548)).zeroExtend 64 = _
    rw [hxa, hxd₂]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hr₃ : ∀ r, r ≠ .x13 → t₃.getReg r = t₂.getReg r := by
    intro r h; rw [ht₃]; cases r <;> first | exact absurd rfl h | rfl
  have hm₃ : ∀ a, t₃.getMem a = t₂.getMem a := fun a => by rw [ht₃]; rfl
  have hpc₃ : t₃.pc = B.entry + 160 := by rw [ht₃]; show t₂.pc + 4 = _; rw [hpc₂, B.pcDigit]
  obtain ⟨t₄, hst₄, hpc₄, h30₄, hreg₄, hmem₄⟩ := B.callSteps t₃ hpc₃ (by
    rw [hr₃ _ (by decide), hr₂ _ (by decide), ht.x18]; exact ⟨E_align i, E_valid2 i 6 (by norm_num) (by norm_num)⟩)
  have r₄ := Reaches.of_steps (H := H) hst₄
  have hE24 : ¬ (CB.sub 16 32).contains (E i) := notCB16 (by
    rw [E_toNat]; simp only [DATA]; omega)
  have hcw : t₄.getMem 136 = Spec.CW (BitVec.ofNat 8 c) (BitVec.ofNat 8 ((layer i).radix - 1 - x)) := by
    rw [hmem₄, if_pos rfl, hr₃ _ (by decide), hr₂ _ (by decide), ht.x18, hm₃, hm₂ _ hE24, fW, h13₃,
      hr₃ _ (by decide), hr₂ _ (by decide), ht.x16]
    exact cw_word _ _ _ hx (by omega) (by omega)
  have hm₄ : ∀ a, a ≠ 136 → t₄.getMem a = t₂.getMem a := fun a ha => by rw [hmem₄, if_neg ha, hm₃]
  refine ⟨t₄, ((r₂.trans r₃).trans r₄).of_eq rfl rfl rfl, hpc₄, h30₄, ?_, ?_, ?_, ?_⟩
  · rw [Lib.STEPS.count, hreg₄ .x13 (by decide), h13₃, toNat_ofNat_lt (by omega)]
  · have n0 : ¬ (CB.sub 16 32).contains 0x80 := by decide
    have n176 : ¬ (CB.sub 16 32).contains 176 := by decide
    have n184 : ¬ (CB.sub 16 32).contains 184 := by decide
    have k1 := hm₄ 0x80 (by decide)
    have k2 := hm₄ 0xa0 (by decide)
    have k3 := hm₄ 0xa8 (by decide)
    have k4 := hm₄ 176 (by decide)
    have k5 := hm₄ 184 (by decide)
    have hc := cb_stepWords t₄ w0 (BitVec.ofNat 8 c) (BitVec.ofNat 8 ((layer i).radix - 1 - x))
      (by rw [k1, hm₂ _ n0]; exact ht.w0) hcw
      (by rw [k2, hpost₂.w2, BitVec.and_assoc, BitVec.and_self])
      (by rw [k3]; exact hpost₂.w3)
      (by rw [k4, hm₂ _ n176]; exact ht.z176)
      (by rw [k5, hm₂ _ n184]; exact ht.z184)
    have hr : read129 t₄ 0x90 = read129 t₂ 0x90 := by
      have j0 := hm₄ 0x90 (by decide)
      have j1 : t₄.getMem (0x90 + 8) = t₂.getMem (0x90 + 8) := hm₄ _ (by decide)
      have j2 : t₄.getMem (0x90 + 16) = t₂.getMem (0x90 + 16) := hm₄ _ (by decide)
      unfold read129 read128
      rw [j0, j1, j2]
    rw [hc, hr, hval]
  · intro r hr
    rw [hreg₄ r (fun hm => hr (by simp at hm ⊢; tauto)), hr₃ r (fun e => hr (by simp [e])),
      hr₂ r (fun hm => hr (by simp at hm ⊢; tauto))]
  · intro a ha
    have h136 : a ≠ 136 := fun e => ha (by subst e; decide)
    rw [hm₄ a h136, hm₂ a (fun h => ha (Region.contains_of_subset (by decide) h))]


theorem cb_index {t : MachineState} {ws : List Word} (h : Lib.cbWords t = ws) :
    t.getMem 0x80 = ws.getD 0 0 ∧ t.getMem 0x90 = ws.getD 2 0 ∧ t.getMem 0x98 = ws.getD 3 0 ∧
      t.getMem 0xa0 = ws.getD 4 0 ∧ t.getMem 0xb0 = ws.getD 6 0 ∧ t.getMem 0xb8 = ws.getD 7 0 := by
  rw [Lib.cbWords_eq] at h; subst h; simp

set_option maxRecDepth 20000 in
/-- **One chain**, from the loop head to the loop test (+252). -/
theorem chain (H : Hash) (i : Fin LAYERS) (c x : ℕ) (w0 : Word) (t : MachineState)
    (ht : HeadAt B i c x w0 t) :
    let v := Spec.eval H (Spec.walk w0.toNat c ((layer i).radix - 1 - x)
          (valAt t ((le i).slot + 16 * c) ((le i).extraBit + c)) x)
    ∃ u, Reaches H image t u (44 + 15 * x) (44 + 144 * x)
        (Spec.qtrace H (Spec.walk w0.toNat c ((layer i).radix - 1 - x)
          (valAt t ((le i).slot + 16 * c) ((le i).extraBit + c)) x)) ∧
      u.pc = B.entry + 252 ∧ u.getReg .x16 = BitVec.ofNat 64 (c + 1) ∧
      u.getReg .x14 = BitVec.ofNat 64 ((le i).slot + 16 * (c + 1)) ∧
      u.getReg .x15 = BitVec.ofNat 64 ((le i).extraBit + (c + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (layer i).chains ∧ RegsPreserved t u iterClob ∧
      u.getMem (BitVec.ofNat 64 (840 + 16 * c)) = (Spec.lo v).extractLsb' 0 64 ∧
      u.getMem (BitVec.ofNat 64 (848 + 16 * c)) = (Spec.lo v).extractLsb' 64 64 ∧
      u.getMem (BitVec.ofNat 64 (840 + 16 * (layer i).chains)) =
        t.getMem (BitVec.ofNat 64 (840 + 16 * (layer i).chains)) ||| (Lib.W (Spec.xbit v) <<< c) ∧
      u.getMem 0x80 = w0 ∧ u.getMem 176 = 0 ∧ u.getMem 184 = 0 ∧
      (∀ a, ¬ CB.contains a → a ≠ BitVec.ofNat 64 (840 + 16 * c) →
        a ≠ BitVec.ofNat 64 (848 + 16 * c) → a ≠ BitVec.ofNat 64 (840 + 16 * (layer i).chains) →
        u.getMem a = t.getMem a) := by
  intro v
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hc := ht.c_lt; have hx := ht.x_lt
  have hD : DATA.base = 16776576 := rfl
  have hi4 : (i : ℕ) < 4 := i.isLt
  obtain ⟨t₄, r₄, hpc₄, h30₄, hcnt, hcb₄, hreg₄, hmem₄⟩ := chain_pre B H i c x w0 t ht
  obtain ⟨t₅, r₅, hpc₅, hpost₅⟩ := (Lib.STEPS.contract B.steps H).call r₄ hpc₄
    (show (t₄.getReg .x30).toNat % 2 = 0 by rw [h30₄]; exact B.even188)
  rw [h30₄] at hpc₅
  have hp : (BitVec.ofNat 8 ((layer i).radix - 1 - x)).toNat = (layer i).radix - 1 - x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcn : (BitVec.ofNat 8 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hw1, hw2'⟩ := steps_walk H w0 (BitVec.ofNat 8 c) x (BitVec.ofNat 8 ((layer i).radix - 1 - x))
    (valAt t ((le i).slot + 16 * c) ((le i).extraBit + c)) (by rw [hp]; omega)
  rw [hp, hcn] at hw1 hw2'
  have hcb₅ := hpost₅.cb
  rw [hcnt, hcb₄, hw2'] at hcb₅
  obtain ⟨c0, c2, c3, c4, c6, c7⟩ := cb_index hcb₅
  simp only [Lib.stepWords, List.getD_cons_zero, List.getD_cons_succ] at c0 c2 c3 c4 c6 c7
  -- the store block
  have h18₅ : t₅.getReg .x18 = E i := by
    rw [hpost₅.regs .x18 (by decide), hreg₄ .x18 (by decide)]; exact ht.x18
  have h16₅ : t₅.getReg .x16 = BitVec.ofNat 64 c := by
    rw [hpost₅.regs .x16 (by decide), hreg₄ .x16 (by decide)]; exact ht.x16
  have hE16 : (E i).toNat = DATA.base + 512 + 24 * i := E_toNat i
  have hm₅ : ∀ a, ¬ CB.contains a → t₅.getMem a = t.getMem a := fun a ha => by
    rw [hpost₅.frame a ha, hmem₄ a (fun h => ha (Region.contains_of_subset (by decide) h))]
  have fL : BigRung.Rv.hw (t₅.getMem (E i)) 2 = BitVec.ofNat 64 (layer i).chains := by
    rw [hm₅ _ (by simp only [Region.contains, CB]; simp only [DATA] at hE16; omega)]
    have := entry_word0 i t ht.loaded 2 (by norm_num); rw [← hl']; exact this
  have hbm : bmA t₅ = BitVec.ofNat 64 (840 + 16 * (layer i).chains) := by
    rw [bmA, h18₅, fL, sll4 _ (by omega)]; exact (ofNat_add _ 840 (by omega)).trans (congrArg _ (Nat.add_comm _ _))
  have hsa : slA t₅ = BitVec.ofNat 64 (840 + 16 * c) := by
    rw [slA, h16₅, sll4 _ (by omega)]; exact (ofNat_add _ 840 (by omega)).trans (congrArg _ (Nat.add_comm _ _))
  have hsb : slB t₅ = BitVec.ofNat 64 (848 + 16 * c) := by
    rw [slB, h16₅, sll4 _ (by omega)]; exact (ofNat_add _ 848 (by omega)).trans (congrArg _ (Nat.add_comm _ _))
  have hE0 : E i + 0 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i) := by simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]; rfl
  have hE4 : E i + 4 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + 4) := E_add i 4 (by norm_num)
  have l80 : (0x80 : Word).toNat = 128 := rfl
  have l176 : (176 : Word).toNat = 176 := rfl
  have l184 : (184 : Word).toNat = 184 := rfl
  have v8 : ∀ n, n % 8 = 0 → n + 8 ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 n) 8 = true := by
    intro n h1 h2
    have hn : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt (by omega)
    simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, hn]
    omega
  have v2 : ∀ n, n % 2 = 0 → n + 2 ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 n) 2 = true := by
    intro n h1 h2
    have hn : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt (by omega)
    simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, hn]
    omega
  have hobl : OblH t₅ := by
    rw [OblH, h18₅, hsa, hsb, hbm, hE0, hE4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (apply v8 <;> (try simp only [hD]) <;> omega)
      | (apply v2 <;> (try simp only [hD]) <;> omega)
      | (apply ofNat_ne <;> (try simp only [hD]) <;> omega)
      | (show BitVec.ofNat 64 160 ≠ _; apply ofNat_ne <;> omega)
      | exact E_align i
  obtain ⟨u, hstu, hpcu, h6u, h15u, h16u, h14u, hregu, hmemu⟩ := B.store t₅ hpc₅ hobl
  have ru := Reaches.of_steps (H := H) hstu
  have hr5 : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x30, .x31] → t₅.getReg r = t.getReg r :=
    fun r h => by
      rw [hpost₅.regs r (fun hm => h (by simp at hm ⊢; tauto)), hreg₄ r (fun hm => h (by simp at hm ⊢; tauto))]
  refine ⟨u, (r₅.trans ru).of_eq (by show 24 + (4 + 15 * Lib.STEPS.count t₄) + 16 = _; rw [hcnt]; omega)
    (by show 24 + (4 + 144 * Lib.STEPS.count t₄) + 16 = _; rw [hcnt]; omega)
    (by show [] ++ Lib.STEPS.stepInputs H (Lib.cbWords t₄) (Lib.STEPS.count t₄) ++ [] = _
        rw [hcnt, hcb₄, hw1]; simp), hpcu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h16u, h16₅]; exact ofNat_add c 1 (by omega)
  · rw [h14u, hr5 _ (by decide), ht.x14]; exact (ofNat_add _ 16 (by omega)).trans (congrArg _ (by ring))
  · rw [h15u, hr5 _ (by decide), ht.x15]; exact (ofNat_add _ 1 (by omega)).trans (congrArg _ (by ring))
  · rw [h6u, h18₅, fL]
  · intro r hr
    simp only [iterClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hregu r (by simp; tauto), hr5 r (by simp; tauto)]
  · have l80 : (0x80 : Word).toNat = 128 := rfl
    have l176 : (176 : Word).toNat = 176 := rfl
    have l184 : (184 : Word).toNat = 184 := rfl
    clear l80 l176 l184
    rw [hmemu, ← hsa, if_neg (by rw [hsa, hbm]; (apply ofNat_ne <;> omega)),
      if_neg (by rw [hsa, hsb]; (apply ofNat_ne <;> omega)), if_pos rfl, c2]
  · rw [hmemu, ← hsb, if_neg (by rw [hsb, hbm]; (apply ofNat_ne <;> omega)), if_pos rfl, c3]
  · rw [hmemu, ← hbm, if_pos rfl, hbm, hm₅ _ (by simp only [Region.contains, CB]; rw [toNat_ofNat_lt (by omega)]; omega),
      c4, h16₅, sll_eq _ _ (by omega)]; rfl
  · rw [hmemu, if_neg (by rw [hbm]; exact CLIMB.ne_lit (by rw [l80]; omega) (by omega)),
      if_neg (by rw [hsb]; exact CLIMB.ne_lit (by rw [l80]; omega) (by omega)),
      if_neg (by rw [hsa]; exact CLIMB.ne_lit (by rw [l80]; omega) (by omega)), c0]
  · rw [hmemu, if_neg (by rw [hbm]; exact CLIMB.ne_lit (by rw [l176]; omega) (by omega)),
      if_neg (by rw [hsb]; exact CLIMB.ne_lit (by rw [l176]; omega) (by omega)),
      if_neg (by rw [hsa]; exact CLIMB.ne_lit (by rw [l176]; omega) (by omega)), c6]
  · rw [hmemu, if_neg (by rw [hbm]; exact CLIMB.ne_lit (by rw [l184]; omega) (by omega)),
      if_neg (by rw [hsb]; exact CLIMB.ne_lit (by rw [l184]; omega) (by omega)),
      if_neg (by rw [hsa]; exact CLIMB.ne_lit (by rw [l184]; omega) (by omega)), c7]
  · intro a ha h1 h2 h3
    rw [hmemu, ← hbm, ← hsa, ← hsb] at *
    rw [if_neg h3, if_neg h2, if_neg h1, hm₅ a ha]

end

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
