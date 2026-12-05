import ShrincsGolfCandidate.V3.RvCommon

/-!
# R2a wire unpack: specification and generic semantics

Machine-level meaning of the frozen-v3 unpack routine. The wire is the `SIG_BYTES`-byte signature read LSB first;
`bitsW sig p w` is its bit field `[p, p + w)`. The unpack writes, for every field of `fields` (wire order), the V3
slot words `Field.lo` / `Field.hi` (radix-5 node encodings, the digit of node `i` being
`(limb_(i / 27) / 5 ^ (i % 27)) % 5`), the chain top-bit masks (`maskVal`) and the five counters, and rejects exactly
the non-`canonical` wires. The symbolic terms (`readT`, `digitT`, `Field.loT/hiT`, `maskT`, `flagT`) are exactly the
terms `pathRun` produces; their `E.eval` lemmas below turn the kernel-checked blocks into these values.
-/

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.V3 Rv RvCommon

namespace ShrincsGolfCandidate.V3.UnpackSpec

theorem window_bits {n : Nat} (sig : BitVec n) (q r w : Nat) (hr : r < 64) :
    ((sig.extractLsb' (64 * q) 64 >>> (r % 64)) |||
        ((sig.extractLsb' (64 * (q + 1)) 64 <<< (1 % 64)) <<< ((63 - r) % 64))) &&&
      BitVec.ofNat 64 (2 ^ w - 1) =
    (sig.extractLsb' (64 * q + r) w).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : (BitVec.ofNat 64 (2 ^ w - 1)).getLsbD i = decide (i < w) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  rw [BitVec.zeroExtend_eq_setWidth]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hmask, Nat.mod_eq_of_lt hr,
    show 1 % 64 = 1 from rfl, Nat.mod_eq_of_lt (show 63 - r < 64 by omega), hi, decide_true, Bool.true_and]
  rcases Nat.lt_or_ge (r + i) 64 with h | h
  · rw [show 64 * q + (r + i) = 64 * q + r + i by omega]
    by_cases h3 : i < 63 - r
    · simp [h, h3, Bool.and_comm]
    · have h4 : i - (63 - r) < 1 := by omega
      simp [h, h3, h4, Bool.and_comm]
  · have e : 64 * (q + 1) + (i - (63 - r) - 1) = 64 * q + r + i := by omega
    simp [show ¬ (r + i < 64) by omega, show ¬ (i < 63 - r) by omega, show ¬ (i - (63 - r) < 1) by omega,
      show i - (63 - r) < 64 by omega, show i - (63 - r) - 1 < 64 by omega, e, Bool.and_comm]

/-- The R2a signature (wire) bytes. -/
abbrev Wire := Bytes Images.SIG_BYTES

def copyAddr (q : Nat) : Word := BitVec.ofNat 64 (0x4000 + 8 * q)

/-- The reader with an explicit mask (the form used before the mask became two shifts). -/
def readM (p w : Nat) : E :=
  .bin .and
    (.bin .or (.bin .srl (.ld (.c (copyAddr (p / 64)))) (.c (BitVec.ofNat 64 (p % 64))))
      (.bin .sll (.bin .sll (.ld (.c (copyAddr (p / 64 + 1)))) (.c 1)) (.c (BitVec.ofNat 64 (63 - p % 64)))))
    (.c (BitVec.ofNat 64 (2 ^ w - 1)))

/-- The copy of the wire at `0x4000` (366 words copied; the signature fills words `0..364`, words 365 and 366 are
zero memory beyond it). -/
def CopyAt (s : MachineState) (sig : Wire) : Prop :=
  ∀ q, q ≤ 366 → s.getMem (copyAddr q) = sig.extractLsb' (64 * q) 64

def bitsW (sig : Wire) (p w : Nat) : Word := (sig.extractLsb' p w).zeroExtend 64

theorem readM_eval {s : MachineState} {sig : Wire} (h : CopyAt s sig) (p w : Nat) (hp : p / 64 + 1 ≤ 366) :
    (readM p w).eval s = bitsW sig p w := by
  have r64 : p % 64 < 64 := Nat.mod_lt _ (by decide)
  have e1 : (BitVec.ofNat 64 (p % 64)).toNat = p % 64 := Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 (63 - p % 64)).toNat = 63 - p % 64 := Nat.mod_eq_of_lt (by omega)
  have e3 : (1 : Word).toNat = 1 := rfl
  simp only [readM, E.eval, BinOp.eval, e1, e2, e3, h (p / 64) (by omega), h (p / 64 + 1) hp]
  rw [window_bits sig (p / 64) (p % 64) w r64, show 64 * (p / 64) + p % 64 = p by omega]
  rfl

/-- Shift amount `64 - w` as the machine computes it (`0 - w`). -/
def shAmt (w : Nat) : Word := BitVec.ofNat 64 (18446744073709551616 - w)

/-- The reader as the machine computes it: the window shifted up by `64 - w` and back down. -/
def readS (p w : Nat) : E :=
  .bin .srl (.bin .sll
    (.bin .or (.bin .srl (.ld (.c (copyAddr (p / 64)))) (.c (BitVec.ofNat 64 (p % 64))))
      (.bin .sll (.bin .sll (.ld (.c (copyAddr (p / 64 + 1)))) (.c 1)) (.c (BitVec.ofNat 64 (63 - p % 64)))))
    (.c (shAmt w))) (.c (shAmt w))

/-- The symbolic term of a `w`-bit read at bit `p`. Every width the verifier uses is in `1..64`. -/
def readT (p w : Nat) : E := if 1 ≤ w ∧ w ≤ 64 then readS p w else readM p w

theorem shAmt_mod (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) : (shAmt w).toNat % 64 = 64 - w := by
  unfold shAmt
  rw [BitVec.toNat_ofNat]
  omega

theorem shl_shr_mask (x : Word) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) :
    (x <<< (64 - w)) >>> (64 - w) = x &&& BitVec.ofNat 64 (2 ^ w - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : (BitVec.ofNat 64 (2 ^ w - 1)).getLsbD i = decide (i < w) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hmask]
  by_cases hw : i < w
  · have e : 64 - w + i - (64 - w) = i := by omega
    simp [hw, e, show 64 - w + i < 64 by omega]
  · simp [hw, show ¬ (64 - w + i < 64) by omega]

theorem readT_eval {s : MachineState} {sig : Wire} (h : CopyAt s sig) (p w : Nat) (hp : p / 64 + 1 ≤ 366) :
    (readT p w).eval s = bitsW sig p w := by
  unfold readT
  split
  · rename_i hw
    have key := readM_eval h p w hp
    simp only [readM, E.eval, BinOp.eval] at key
    simp only [readS, E.eval, BinOp.eval, shAmt_mod w hw.1 hw.2]
    rw [shl_shr_mask _ w hw.1 hw.2]
    exact key
  · exact readM_eval h p w hp

def limbPos (g : Nat) : Nat := 22829 + 63 * g
def limbW (g : Nat) : Nat := if g < 6 then 63 else 45

def digitT (i : Nat) : E :=
  .bin .remu (.bin .divu (readT (limbPos (i / 27)) (limbW (i / 27))) (.c (BitVec.ofNat 64 (5 ^ (i % 27))))) (.c 5)

def limbVal (sig : Wire) (g : Nat) : Nat := (sig.extractLsb' (limbPos g) (limbW g)).toNat
def digit (sig : Wire) (i : Nat) : Nat := limbVal sig (i / 27) / 5 ^ (i % 27) % 5

theorem bitsW_toNat (sig : Wire) (p w : Nat) (hw : w ≤ 64) : (bitsW sig p w).toNat = (sig.extractLsb' p w).toNat := by
  unfold bitsW
  rw [BitVec.toNat_setWidth]  -- zeroExtend = setWidth
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hw))

theorem digitT_eval {s : MachineState} {sig : Wire} (h : CopyAt s sig) (i : Nat) (hi : i < 181) :
    (digitT i).eval s = BitVec.ofNat 64 (digit sig i) := by
  have hg : limbPos (i / 27) / 64 + 1 ≤ 366 := by unfold limbPos; omega
  have hw : limbW (i / 27) ≤ 64 := by unfold limbW; split <;> omega
  have hpow : 5 ^ (i % 27) < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))) (by decide)
  simp only [digitT, E.eval, BinOp.eval, readT_eval h _ _ hg]
  apply BitVec.eq_of_toNat_eq
  rw [show (5 : Word) = BitVec.ofNat 64 5 from rfl, wordRem_toNat _ 5 (by decide) (by decide),
    wordDiv_toNat _ _ (Nat.pow_pos (by decide)) hpow, bitsW_toNat _ _ _ hw]
  unfold digit limbVal
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

structure Field where
  slot : Nat
  kind : Nat
  pos : Nat
  shift : Nat
  hiW : Nat
  dig : Nat
  bit : Nat

namespace Field
def loAddr (f : Field) : Word := BitVec.ofNat 64 (0x80 + 16 * f.slot)
def hiAddr (f : Field) : Word := BitVec.ofNat 64 (0x88 + 16 * f.slot)
def hiPos (f : Field) : Nat := f.pos + (64 - f.shift)
def topW (f : Field) : Nat := if f.kind = 1 then 61 else 62
def loT (f : Field) : E := .bin .sll (readT f.pos (64 - f.shift)) (.c (BitVec.ofNat 64 f.shift))
def hiT (f : Field) : E :=
  if f.kind = 0 then readT f.hiPos f.hiW
  else .bin .or (readT f.hiPos f.topW) (.bin .sll (digitT f.dig) (.c (BitVec.ofNat 64 f.topW)))
def lo (sig : Wire) (f : Field) : Word := bitsW sig f.pos (64 - f.shift) <<< f.shift
def hi (sig : Wire) (f : Field) : Word :=
  if f.kind = 0 then bitsW sig f.hiPos f.hiW
  else bitsW sig f.hiPos f.topW ||| (BitVec.ofNat 64 (digit sig f.dig) <<< f.topW)
/-- Side conditions every table field satisfies (checked by `decide`). -/
def ok (f : Field) : Bool :=
  f.pos / 64 + 1 ≤ 366 && f.hiPos / 64 + 1 ≤ 366 && f.shift < 64 && f.dig < 181

theorem loT_eval {s : MachineState} {sig : Wire} (h : CopyAt s sig) (f : Field) (hf : f.ok = true) :
    f.loT.eval s = f.lo sig := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hf
  have e : (BitVec.ofNat 64 f.shift).toNat % 64 = f.shift := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f.shift < 2 ^ 64 from lt_trans hf.1.2 (by decide)),
      Nat.mod_eq_of_lt hf.1.2]
  simp only [loT, lo, E.eval, BinOp.eval, readT_eval h _ _ hf.1.1.1, e]

theorem hiT_eval {s : MachineState} {sig : Wire} (h : CopyAt s sig) (f : Field) (hf : f.ok = true) :
    f.hiT.eval s = f.hi sig := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hf
  have ht : f.topW < 64 := by unfold topW; split <;> omega
  have e : (BitVec.ofNat 64 f.topW).toNat % 64 = f.topW := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f.topW < 2 ^ 64 from lt_trans ht (by decide)),
      Nat.mod_eq_of_lt ht]
  unfold hiT hi
  split
  · exact readT_eval h _ _ hf.1.1.2
  · simp only [E.eval, BinOp.eval, readT_eval h _ _ hf.1.1.2, digitT_eval h _ hf.2, e]
end Field

def memLookup : SymMem → Word → Option E
  | [], _ => none
  | (k, v) :: ws, a => if k.base.isNone && k.off.toNat == a.toNat then some v else memLookup ws a

def allLit (m : SymMem) : Bool := m.all (fun p => p.1.base.isNone)

theorem memEval_lookup (s : MachineState) : ∀ (m : SymMem) (a : Word) (e : E),
    allLit m = true → memLookup m a = some e → memEval s m a = e.eval s
  | [], _, _, _, h => by simp [memLookup] at h
  | (k, v) :: ws, a, e, hl, h => by
    simp only [allLit, List.all_cons, Bool.and_eq_true] at hl
    have kb : k.base = none := by simpa using hl.1
    have keval : k.eval s = k.off := by simp [Addr.eval, kb]
    simp only [memLookup, kb, Option.isNone_none, Bool.true_and] at h
    rw [memEval_cons, keval]
    by_cases hk : k.off.toNat = a.toNat
    · have : a = k.off := BitVec.eq_of_toNat_eq hk.symm
      simp only [hk, beq_self_eq_true, if_true, Option.some.injEq] at h
      subst h; simp [this]
    · have hne : a ≠ k.off := fun e => hk (by rw [e])
      simp only [show (k.off.toNat == a.toNat) = false from by simpa using hk, Bool.false_eq_true, if_false] at h
      rw [if_neg hne]
      exact memEval_lookup s ws a e hl.2 h

theorem memEval_miss (s : MachineState) : ∀ (m : SymMem) (a : Word),
    allLit m = true → memLookup m a = none → memEval s m a = s.getMem a
  | [], _, _, _ => rfl
  | (k, v) :: ws, a, hl, h => by
    simp only [allLit, List.all_cons, Bool.and_eq_true] at hl
    have kb : k.base = none := by simpa using hl.1
    have keval : k.eval s = k.off := by simp [Addr.eval, kb]
    simp only [memLookup, kb, Option.isNone_none, Bool.true_and] at h
    rw [memEval_cons, keval]
    by_cases hk : k.off.toNat = a.toNat
    · simp [hk] at h
    · have hne : a ≠ k.off := fun e => hk (by rw [e])
      simp only [show (k.off.toNat == a.toNat) = false from by simpa using hk, Bool.false_eq_true, if_false] at h
      rw [if_neg hne]
      exact memEval_miss s ws a hl.2 h

/-! ### Chain-top masks -/

def maskStep (f : Field) (acc : E) : E :=
  .bin .or acc (.bin .sll (.bin .srl (digitT f.dig) (.c 2)) (.c (BitVec.ofNat 64 f.bit)))

def maskT : List Field → E → E
  | [], acc => acc
  | f :: fs, acc => maskT fs (maskStep f acc)

def maskVal (sig : Wire) : List Field → Word → Word
  | [], acc => acc
  | f :: fs, acc => maskVal sig fs (acc ||| ((BitVec.ofNat 64 (digit sig f.dig) >>> 2) <<< f.bit))

theorem maskT_eval {s : MachineState} {sig : Wire} (h : CopyAt s sig) :
    ∀ (fs : List Field) (acc : E), (fs.all fun f => f.ok && decide (f.bit < 64)) = true →
      (maskT fs acc).eval s = maskVal sig fs (acc.eval s)
  | [], _, _ => rfl
  | f :: fs, acc, hf => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hok := hf.1.1
    simp only [Field.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have eb : (BitVec.ofNat 64 f.bit).toNat % 64 = f.bit := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f.bit < 2 ^ 64 from lt_trans hf.1.2 (by decide)),
        Nat.mod_eq_of_lt hf.1.2]
    simp only [maskT, maskVal]
    rw [maskT_eval h fs _ (by simpa using hf.2)]
    simp only [maskStep, E.eval, BinOp.eval, digitT_eval h _ hok.2, eb]
    rfl

/-! ### The canonicity flag -/

def limbK (g : Nat) : Nat := if g < 6 then 27 else 19

def flagStep (g : Nat) (acc : E) : E :=
  .bin .or acc (.bin .xor (.bin .sltu (readT (limbPos g) (limbW g)) (.c (BitVec.ofNat 64 (5 ^ limbK g)))) (.c 1))

def flagAcc : List Nat → E → E
  | [], acc => acc
  | g :: gs, acc => flagAcc gs (flagStep g acc)

/-- The bit right after the last counter. The stream ends at bit `23360 = 8 * SIG_BYTES`, so this is the first bit
beyond the signature; the unpack still reads it (from zero memory) and it is always zero. -/
def PAD_POS : Nat := 23360

def flagT : E := .bin .or (flagAcc [0, 1, 2, 3, 4, 5, 6] (.c 0)) (readT PAD_POS 1)

/-- Canonical wire: every base-5 limb is below `5^k` (and the bit after the stream, which lies outside the wire, is
zero; see `pad_zero`). -/
def canonical (sig : Wire) : Prop :=
  (∀ g, g < 7 → limbVal sig g < 5 ^ limbK g) ∧ (sig.extractLsb' PAD_POS 1).toNat = 0

/-- The bit after the stream is outside the wire. -/
theorem pad_zero (sig : Wire) : (sig.extractLsb' PAD_POS 1).toNat = 0 := by
  have h : sig.extractLsb' PAD_POS 1 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge sig _ (by unfold PAD_POS; simp [Images.SIG_BYTES])]
    simp
  rw [h]; rfl

theorem canonical_iff (sig : Wire) : canonical sig ↔ ∀ g, g < 7 → limbVal sig g < 5 ^ limbK g :=
  ⟨fun h => h.1, fun h => ⟨h, pad_zero sig⟩⟩

theorem word_or_eq_zero (x y : Word) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have := congrArg (fun z => z.getLsbD i) h <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

theorem flagStep_zero {s : MachineState} {sig : Wire} (h : CopyAt s sig) (g : Nat) (hg : g < 7) (acc : E) :
    (flagStep g acc).eval s = 0 ↔ acc.eval s = 0 ∧ limbVal sig g < 5 ^ limbK g := by
  have hp : limbPos g / 64 + 1 ≤ 366 := by unfold limbPos; omega
  have hw : limbW g ≤ 64 := by unfold limbW; split <;> omega
  have hk : 5 ^ limbK g < 2 ^ 64 := by unfold limbK; split <;> decide
  simp only [flagStep, E.eval, BinOp.eval, readT_eval h _ _ hp, word_or_eq_zero]
  apply and_congr_right
  intro _
  have hv : (bitsW sig (limbPos g) (limbW g)).toNat = limbVal sig g := bitsW_toNat _ _ _ hw
  have hlt : BitVec.ult (bitsW sig (limbPos g) (limbW g)) (BitVec.ofNat 64 (5 ^ limbK g)) =
      decide (limbVal sig g < 5 ^ limbK g) := by
    rw [BitVec.ult, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  rw [hlt]
  by_cases hc : limbVal sig g < 5 ^ limbK g <;> simp [hc]

theorem flagAcc_zero {s : MachineState} {sig : Wire} (h : CopyAt s sig) :
    ∀ (gs : List Nat) (acc : E), (∀ g ∈ gs, g < 7) →
      ((flagAcc gs acc).eval s = 0 ↔ acc.eval s = 0 ∧ ∀ g ∈ gs, limbVal sig g < 5 ^ limbK g)
  | [], acc, _ => by simp [flagAcc]
  | g :: gs, acc, hg => by
    simp only [flagAcc]
    rw [flagAcc_zero h gs _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)),
      flagStep_zero h g (hg g List.mem_cons_self) acc]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem flagT_zero {s : MachineState} {sig : Wire} (h : CopyAt s sig) :
    flagT.eval s = 0 ↔ canonical sig := by
  have hp : PAD_POS / 64 + 1 ≤ 366 := by decide
  simp only [flagT, E.eval, BinOp.eval, word_or_eq_zero, readT_eval h _ _ hp]
  rw [flagAcc_zero h _ _ (by decide)]
  unfold canonical
  have hpad : bitsW sig PAD_POS 1 = 0 ↔ (sig.extractLsb' PAD_POS 1).toNat = 0 := by
    rw [← bitsW_toNat _ _ _ (by decide)]
    constructor
    · intro e; rw [e]; rfl
    · intro e; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl)
  rw [hpad]
  simp only [show (E.c 0).eval s = 0 from rfl, true_and]
  constructor
  · rintro ⟨hl, hpd⟩
    exact ⟨fun g hg => hl g (by simp; omega), hpd⟩
  · rintro ⟨hl, hpd⟩
    exact ⟨fun g hg => hl g (by simp at hg; omega), hpd⟩

/-! ### The field table (wire order; generated from the 18:10 wire with the 112-bit salt) -/

def fields : List Field := [
  ⟨0, 0, 0, 0, 48, 0, 0⟩,
  ⟨1, 1, 112, 0, 61, 0, 0⟩,
  ⟨2, 1, 237, 0, 61, 1, 0⟩,
  ⟨3, 1, 362, 0, 61, 2, 0⟩,
  ⟨4, 1, 487, 0, 61, 3, 0⟩,
  ⟨80, 1, 612, 12, 61, 4, 0⟩,
  ⟨81, 1, 725, 0, 61, 5, 0⟩,
  ⟨82, 1, 850, 0, 61, 6, 0⟩,
  ⟨83, 1, 975, 0, 61, 7, 0⟩,
  ⟨84, 1, 1100, 0, 61, 8, 0⟩,
  ⟨85, 1, 1225, 0, 61, 9, 0⟩,
  ⟨86, 1, 1350, 0, 61, 10, 0⟩,
  ⟨87, 1, 1475, 0, 61, 11, 0⟩,
  ⟨88, 1, 1600, 0, 61, 12, 0⟩,
  ⟨111, 1, 1725, 13, 61, 13, 0⟩,
  ⟨112, 1, 1837, 0, 61, 14, 0⟩,
  ⟨113, 1, 1962, 0, 61, 15, 0⟩,
  ⟨114, 1, 2087, 0, 61, 16, 0⟩,
  ⟨115, 1, 2212, 0, 61, 17, 0⟩,
  ⟨116, 1, 2337, 0, 61, 18, 0⟩,
  ⟨117, 1, 2462, 0, 61, 19, 0⟩,
  ⟨118, 1, 2587, 0, 61, 20, 0⟩,
  ⟨119, 1, 2712, 0, 61, 21, 0⟩,
  ⟨120, 1, 2837, 0, 61, 22, 0⟩,
  ⟨141, 1, 2962, 12, 61, 23, 0⟩,
  ⟨142, 1, 3075, 0, 61, 24, 0⟩,
  ⟨143, 1, 3200, 0, 61, 25, 0⟩,
  ⟨144, 1, 3325, 0, 61, 26, 0⟩,
  ⟨145, 1, 3450, 0, 61, 27, 0⟩,
  ⟨146, 1, 3575, 0, 61, 28, 0⟩,
  ⟨147, 1, 3700, 0, 61, 29, 0⟩,
  ⟨148, 1, 3825, 0, 61, 30, 0⟩,
  ⟨149, 1, 3950, 0, 61, 31, 0⟩,
  ⟨173, 1, 4075, 11, 61, 32, 0⟩,
  ⟨174, 1, 4189, 0, 61, 33, 0⟩,
  ⟨175, 1, 4314, 0, 61, 34, 0⟩,
  ⟨176, 1, 4439, 0, 61, 35, 0⟩,
  ⟨177, 1, 4564, 0, 61, 36, 0⟩,
  ⟨178, 1, 4689, 0, 61, 37, 0⟩,
  ⟨179, 1, 4814, 0, 61, 38, 0⟩,
  ⟨180, 1, 4939, 0, 61, 39, 0⟩,
  ⟨181, 1, 5064, 0, 61, 40, 0⟩,
  ⟨5, 2, 5189, 0, 62, 41, 0⟩,
  ⟨6, 2, 5315, 0, 62, 42, 1⟩,
  ⟨7, 2, 5441, 0, 62, 43, 2⟩,
  ⟨8, 2, 5567, 0, 62, 44, 3⟩,
  ⟨9, 2, 5693, 0, 62, 45, 4⟩,
  ⟨10, 2, 5819, 0, 62, 46, 5⟩,
  ⟨11, 2, 5945, 0, 62, 47, 6⟩,
  ⟨12, 2, 6071, 0, 62, 48, 7⟩,
  ⟨13, 2, 6197, 0, 62, 49, 8⟩,
  ⟨14, 2, 6323, 0, 62, 50, 9⟩,
  ⟨15, 2, 6449, 0, 62, 51, 10⟩,
  ⟨16, 2, 6575, 0, 62, 52, 11⟩,
  ⟨17, 2, 6701, 0, 62, 53, 12⟩,
  ⟨18, 2, 6827, 0, 62, 54, 13⟩,
  ⟨19, 2, 6953, 0, 62, 55, 14⟩,
  ⟨20, 2, 7079, 0, 62, 56, 15⟩,
  ⟨21, 2, 7205, 0, 62, 57, 16⟩,
  ⟨22, 2, 7331, 0, 62, 58, 17⟩,
  ⟨23, 2, 7457, 0, 62, 59, 18⟩,
  ⟨24, 2, 7583, 0, 62, 60, 19⟩,
  ⟨25, 2, 7709, 0, 62, 61, 20⟩,
  ⟨26, 2, 7835, 0, 62, 62, 21⟩,
  ⟨27, 2, 7961, 0, 62, 63, 22⟩,
  ⟨28, 2, 8087, 0, 62, 64, 23⟩,
  ⟨29, 2, 8213, 0, 62, 65, 24⟩,
  ⟨30, 2, 8339, 0, 62, 66, 25⟩,
  ⟨31, 2, 8465, 0, 62, 67, 26⟩,
  ⟨32, 2, 8591, 0, 62, 68, 27⟩,
  ⟨33, 2, 8717, 0, 62, 69, 28⟩,
  ⟨34, 2, 8843, 0, 62, 70, 29⟩,
  ⟨35, 2, 8969, 0, 62, 71, 30⟩,
  ⟨36, 2, 9095, 0, 62, 72, 31⟩,
  ⟨37, 2, 9221, 0, 62, 73, 32⟩,
  ⟨38, 2, 9347, 0, 62, 74, 33⟩,
  ⟨39, 2, 9473, 0, 62, 75, 34⟩,
  ⟨40, 2, 9599, 0, 62, 76, 35⟩,
  ⟨41, 2, 9725, 0, 62, 77, 36⟩,
  ⟨42, 2, 9851, 0, 62, 78, 37⟩,
  ⟨43, 2, 9977, 0, 62, 79, 38⟩,
  ⟨44, 2, 10103, 0, 62, 80, 39⟩,
  ⟨45, 2, 10229, 0, 62, 81, 40⟩,
  ⟨46, 2, 10355, 0, 62, 82, 41⟩,
  ⟨47, 2, 10481, 0, 62, 83, 42⟩,
  ⟨48, 2, 10607, 0, 62, 84, 43⟩,
  ⟨49, 2, 10733, 0, 62, 85, 44⟩,
  ⟨50, 2, 10859, 0, 62, 86, 45⟩,
  ⟨51, 2, 10985, 0, 62, 87, 46⟩,
  ⟨52, 2, 11111, 0, 62, 88, 47⟩,
  ⟨53, 2, 11237, 0, 62, 89, 48⟩,
  ⟨54, 2, 11363, 0, 62, 90, 49⟩,
  ⟨55, 2, 11489, 0, 62, 91, 50⟩,
  ⟨56, 2, 11615, 0, 62, 92, 51⟩,
  ⟨57, 2, 11741, 0, 62, 93, 52⟩,
  ⟨58, 2, 11867, 0, 62, 94, 53⟩,
  ⟨59, 2, 11993, 0, 62, 95, 54⟩,
  ⟨60, 2, 12119, 0, 62, 96, 0⟩,
  ⟨61, 2, 12245, 0, 62, 97, 1⟩,
  ⟨62, 2, 12371, 0, 62, 98, 2⟩,
  ⟨63, 2, 12497, 0, 62, 99, 3⟩,
  ⟨64, 2, 12623, 0, 62, 100, 4⟩,
  ⟨65, 2, 12749, 0, 62, 101, 5⟩,
  ⟨66, 2, 12875, 0, 62, 102, 6⟩,
  ⟨67, 2, 13001, 0, 62, 103, 7⟩,
  ⟨68, 2, 13127, 0, 62, 104, 8⟩,
  ⟨69, 2, 13253, 0, 62, 105, 9⟩,
  ⟨70, 2, 13379, 0, 62, 106, 10⟩,
  ⟨71, 2, 13505, 0, 62, 107, 11⟩,
  ⟨72, 2, 13631, 0, 62, 108, 12⟩,
  ⟨73, 2, 13757, 0, 62, 109, 13⟩,
  ⟨74, 2, 13883, 0, 62, 110, 14⟩,
  ⟨75, 2, 14009, 0, 62, 111, 15⟩,
  ⟨76, 2, 14135, 0, 62, 112, 16⟩,
  ⟨77, 2, 14261, 0, 62, 113, 17⟩,
  ⟨78, 2, 14387, 0, 62, 114, 18⟩,
  ⟨79, 2, 14513, 0, 62, 115, 19⟩,
  ⟨89, 2, 14639, 0, 62, 116, 0⟩,
  ⟨90, 2, 14765, 0, 62, 117, 1⟩,
  ⟨91, 2, 14891, 0, 62, 118, 2⟩,
  ⟨92, 2, 15017, 0, 62, 119, 3⟩,
  ⟨93, 2, 15143, 0, 62, 120, 4⟩,
  ⟨94, 2, 15269, 0, 62, 121, 5⟩,
  ⟨95, 2, 15395, 0, 62, 122, 6⟩,
  ⟨96, 2, 15521, 0, 62, 123, 7⟩,
  ⟨97, 2, 15647, 0, 62, 124, 8⟩,
  ⟨98, 2, 15773, 0, 62, 125, 9⟩,
  ⟨99, 2, 15899, 0, 62, 126, 10⟩,
  ⟨100, 2, 16025, 0, 62, 127, 11⟩,
  ⟨101, 2, 16151, 0, 62, 128, 12⟩,
  ⟨102, 2, 16277, 0, 62, 129, 13⟩,
  ⟨103, 2, 16403, 0, 62, 130, 14⟩,
  ⟨104, 2, 16529, 0, 62, 131, 15⟩,
  ⟨105, 2, 16655, 0, 62, 132, 16⟩,
  ⟨106, 2, 16781, 0, 62, 133, 17⟩,
  ⟨107, 2, 16907, 0, 62, 134, 18⟩,
  ⟨108, 2, 17033, 0, 62, 135, 19⟩,
  ⟨109, 2, 17159, 0, 62, 136, 20⟩,
  ⟨110, 2, 17285, 0, 62, 137, 21⟩,
  ⟨121, 2, 17411, 0, 62, 138, 0⟩,
  ⟨122, 2, 17537, 0, 62, 139, 1⟩,
  ⟨123, 2, 17663, 0, 62, 140, 2⟩,
  ⟨124, 2, 17789, 0, 62, 141, 3⟩,
  ⟨125, 2, 17915, 0, 62, 142, 4⟩,
  ⟨126, 2, 18041, 0, 62, 143, 5⟩,
  ⟨127, 2, 18167, 0, 62, 144, 6⟩,
  ⟨128, 2, 18293, 0, 62, 145, 7⟩,
  ⟨129, 2, 18419, 0, 62, 146, 8⟩,
  ⟨130, 2, 18545, 0, 62, 147, 9⟩,
  ⟨131, 2, 18671, 0, 62, 148, 10⟩,
  ⟨132, 2, 18797, 0, 62, 149, 11⟩,
  ⟨133, 2, 18923, 0, 62, 150, 12⟩,
  ⟨134, 2, 19049, 0, 62, 151, 13⟩,
  ⟨135, 2, 19175, 0, 62, 152, 14⟩,
  ⟨136, 2, 19301, 0, 62, 153, 15⟩,
  ⟨137, 2, 19427, 0, 62, 154, 16⟩,
  ⟨138, 2, 19553, 0, 62, 155, 17⟩,
  ⟨139, 2, 19679, 0, 62, 156, 18⟩,
  ⟨140, 2, 19805, 0, 62, 157, 19⟩,
  ⟨150, 2, 19931, 0, 62, 158, 0⟩,
  ⟨151, 2, 20057, 0, 62, 159, 1⟩,
  ⟨152, 2, 20183, 0, 62, 160, 2⟩,
  ⟨153, 2, 20309, 0, 62, 161, 3⟩,
  ⟨154, 2, 20435, 0, 62, 162, 4⟩,
  ⟨155, 2, 20561, 0, 62, 163, 5⟩,
  ⟨156, 2, 20687, 0, 62, 164, 6⟩,
  ⟨157, 2, 20813, 0, 62, 165, 7⟩,
  ⟨158, 2, 20939, 0, 62, 166, 8⟩,
  ⟨159, 2, 21065, 0, 62, 167, 9⟩,
  ⟨160, 2, 21191, 0, 62, 168, 10⟩,
  ⟨161, 2, 21317, 0, 62, 169, 11⟩,
  ⟨162, 2, 21443, 0, 62, 170, 12⟩,
  ⟨163, 2, 21569, 0, 62, 171, 13⟩,
  ⟨164, 2, 21695, 0, 62, 172, 14⟩,
  ⟨165, 2, 21821, 0, 62, 173, 15⟩,
  ⟨166, 2, 21947, 0, 62, 174, 16⟩,
  ⟨167, 2, 22073, 0, 62, 175, 17⟩,
  ⟨168, 2, 22199, 0, 62, 176, 18⟩,
  ⟨169, 2, 22325, 0, 62, 177, 19⟩,
  ⟨170, 2, 22451, 0, 62, 178, 20⟩,
  ⟨171, 2, 22577, 0, 62, 179, 21⟩,
  ⟨172, 2, 22703, 0, 62, 180, 22⟩
]

theorem fields_ok : (fields.all fun f => f.ok && decide (f.bit < 64)) = true := by decide

end ShrincsGolfCandidate.V3.UnpackSpec
