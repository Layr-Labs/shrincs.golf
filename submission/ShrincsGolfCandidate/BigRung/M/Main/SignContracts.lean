/-
M.Main.SignContracts (SIGN-M). The contracts of STREEF (forest tree, worker MSCH) and STREE (hypertree
tree, worker MRED) in the shape the sign image's `_start` consumes them. Until the workers' contracts are
built, the sign `_start` proof takes `StreefSpec` / `StreeSpec` as hypotheses; the workers' theorems are to
imply them (any stronger form is fine).

What `_start` needs from one call, in specification terms:
* the root in LV[0..15] = the root of `Spec.forestTree frozen sk idx t c_t (some word_t)` /
  `Spec.otsTree (frozen.layer i) sk i tau sel (some digits)`;
* the recorded values (low 128 bits in the slot, bit 128 in the tail) and the path nodes in the signature
  buffer at the slots of tree `t` / layer `i`; no other signature slot changed, and in the tail only the
  extra bits of tree `t` / layer `i` (ORed into zero bits);
* oracle inputs = `qtrace` of the same program, in order;
* registers sp (x2), s0 (x8), s1 (x9), s5 (x21, STREE only) preserved; everything else may change;
* memory outside the writable portions of CB, NB, GB, FB, PB and LV, the signature tree part and the
  tail unchanged (in particular the digest fields, RTB, the zero padding and the data table);
* costs: some steps/cycles bounded by a constant (for the `< 2^36` total).
-/
import ShrincsGolfCandidate.BigRung.M.Main.SignDSearch
import ShrincsGolfCandidate.BigRung.M.Dig.UNRANK
import ShrincsGolfCandidate.BigRung.Image.Sign

namespace ShrincsGolfCandidate.BigRung.M.Main.SignContracts

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine read128 tailBit LV)

/-- The 16-byte signature slot `j` (slot 0 = R), as two doublewords. -/
def sigSlot (t : MachineState) (j : ℕ) : BitVec 128 := read128 t (BitVec.ofNat 64 (2048 + 16 * j))

/-- A recorded 129-bit value: low 128 bits in slot `j`, bit 128 at tail bit `b`. -/
def Recorded (t : MachineState) (j b : ℕ) (v : BitVec 129) : Prop :=
  sigSlot t j = v.extractLsb' 0 128 ∧ tailBit t b = v.getLsbD 128

/-- Common scratch allowance of the two tree calls; excludes live roots, digest fields and padding. -/
def Scratch (a : Word) : Prop := (128 ≤ a.toNat ∧ a.toNat < 176) ∨
  (192 ≤ a.toNat ∧ a.toNat < 232) ∨ (512 ≤ a.toNat ∧ a.toNat < 704) ∨
  (832 ≤ a.toNat ∧ a.toNat < 1232) ∨ LV.contains a

/-- Signature doublewords of slots `[j0, j0 + n)`. -/
def InSlots (j0 n : ℕ) (a : Word) : Prop := 2048 + 16 * j0 ≤ a.toNat ∧ a.toNat < 2048 + 16 * (j0 + n)

/-- Tail doublewords (bits 0..255). -/
def InTail (a : Word) : Prop := 5328 ≤ a.toNat ∧ a.toNat < 5360

/-- The tail outside bits `[b0, b0 + n)` is unchanged. -/
def TailFrame (s t : MachineState) (b0 n : ℕ) : Prop :=
  ∀ b < 256, (b < b0 ∨ b0 + n ≤ b) → tailBit t b = tailBit s b

/-- The forest tree of tree `t` as `_start` sees it: child index `c` = CT[t], codeword of RHO[t]. -/
def forestProg (sk : SecretKey) (idx t c rho : ℕ) :
    Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)) :=
  forestTree frozen sk idx t c (some (frozen.unrankCodeword rho))

/-- **Expected STREEF contract** (sign image, entry `entry`, link ra). `Pre` at the call: a0 = t < 4,
sp = data table and table loaded, IDX = idx, CT[t] = c (< 128), RHO[t] = rho (< |C|), REV / WORD = UNRANK
of rho, SK = sk, the slots of tree `t` zero and its extra tail bits zero, CB[48..63] = 0, NB[40..63] = 0,
ra even. Post as in the module header. -/
def StreefSpec (H : Hash) (entry : Word) (sk : SecretKey) : Prop :=
  ∀ (s : MachineState) (t idx c rho : ℕ), s.pc = entry → t < FOREST_TREES →
    s.getReg .x10 = BitVec.ofNat 64 t →
    s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base → Image.Loaded s → (s.getReg .x1).toNat % 2 = 0 →
    s.getMem 0x500 = BitVec.ofNat 64 idx → idx < 2 ^ HYPERTREE_BITS →
    s.getMem (BitVec.ofNat 64 (1288 + 8 * t)) = BitVec.ofNat 64 c → c < CHILDREN →
    rho < CODEWORDS →
    (∀ g : Fin child.k, s.getByte (BitVec.ofNat 64 (1384 + g)) =
      BitVec.ofNat 8 (M.Dig.UNRANK.revByte rho g)) →
    (∀ g : Fin child.k, ∀ k < 4, s.getByte (BitVec.ofNat 64 (1392 + 4 * g + k)) =
      BitVec.ofNat 8 (M.Dig.UNRANK.wordByte rho g k)) →
    (∀ j : Fin 4, s.getMem (BitVec.ofNat 64 (32 + 8 * j)) = sk.extractLsb' (64 * j) 64) →
    (∀ a, InSlots (1 + (CHILD_VALUES + FOREST_HEIGHT) * t) (CHILD_VALUES + FOREST_HEIGHT) a →
      s.getMem a = 0) →
    (∀ u < CHILD_VALUES, tailBit s (FOREST_EXTRA_BIT + CHILD_VALUES * t + u) = false) →
    (∀ k < 2, s.getMem (BitVec.ofNat 64 (176 + 8 * k)) = 0) →
    (∀ k < 3, s.getMem (BitVec.ofNat 64 (232 + 8 * k)) = 0) →
    ∃ u k cy, Reaches H ShrincsGolfCandidate.BigRung.Image.signImage s u k cy (qtrace H (forestProg sk idx t c rho)) ∧
      k ≤ 2 ^ 30 ∧ cy ≤ 2 ^ 31 ∧
      u.pc = s.getReg .x1 ∧
      read128 u (BitVec.ofNat 64 LV.base) = (eval H (forestProg sk idx t c rho)).1 ∧
      (∀ v < CHILD_VALUES, Recorded u (1 + (CHILD_VALUES + FOREST_HEIGHT) * t + v)
        (FOREST_EXTRA_BIT + CHILD_VALUES * t + v) (((eval H (forestProg sk idx t c rho)).2.1).getD v 0)) ∧
      (∀ e < FOREST_HEIGHT, sigSlot u (1 + (CHILD_VALUES + FOREST_HEIGHT) * t + CHILD_VALUES + e) =
        ((eval H (forestProg sk idx t c rho)).2.2).getD e 0) ∧
      TailFrame s u (FOREST_EXTRA_BIT + CHILD_VALUES * t) CHILD_VALUES ∧
      (∀ a, ¬ Scratch a → ¬ InSlots (1 + (CHILD_VALUES + FOREST_HEIGHT) * t) (CHILD_VALUES + FOREST_HEIGHT) a →
        ¬ InTail a → u.getMem a = s.getMem a) ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9

/-- The hypertree tree of layer `i` as `_start` sees it. -/
def layerProg (sk : SecretKey) (i : Fin LAYERS) (tau sel : ℕ) (digits : List ℕ) :
    Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)) :=
  otsTree (frozen.layer i) sk i tau sel (some digits)

/-- First signature slot of layer `i` (slot 0 = R). -/
def layerSlot0 (i : Fin LAYERS) : ℕ := layerOffset i / 16

/-- **Expected STREE contract** (sign image, entry `entry`, link gp). `Pre` at the call: s5 = layer entry
`i`, a1 = tau, a2 = sel < 2^h, a3 = address of layer `i`'s path slots, XD = the accepted digits, sp /
table / SK as for STREEF, the layer's slots and extra tail bits zero, gp even. -/
def StreeSpec (H : Hash) (entry : Word) (sk : SecretKey) : Prop :=
  ∀ (s : MachineState) (i : Fin LAYERS) (tau sel : ℕ) (digits : List ℕ), s.pc = entry →
    s.getReg .x21 = LSearch.entryAddr i →
    s.getReg .x11 = BitVec.ofNat 64 tau → tau < 2 ^ (HYPERTREE_BITS - offset i - (layer i).height) →
    s.getReg .x12 = BitVec.ofNat 64 sel → sel < 2 ^ (layer i).height →
    s.getReg .x13 = BitVec.ofNat 64 (2048 + layerOffset i + 16 * (layer i).chains) →
    digits.length = (layer i).chains →
    (∀ c < (layer i).chains, digits.getD c 0 < (layer i).radix) →
    (∀ c < (layer i).chains, s.getByte (M.Dig.DECODE.xdAddr c) = BitVec.ofNat 8 (digits.getD c 0)) →
    s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base → Image.Loaded s → (s.getReg .x3).toNat % 2 = 0 →
    (∀ j : Fin 4, s.getMem (BitVec.ofNat 64 (32 + 8 * j)) = sk.extractLsb' (64 * j) 64) →
    (∀ a, InSlots (layerSlot0 i) ((layer i).chains + (layer i).height) a → s.getMem a = 0) →
    (∀ c < (layer i).chains, tailBit s (Image.layerExtraBit i + c) = false) →
    (∀ k < 2, s.getMem (BitVec.ofNat 64 (176 + 8 * k)) = 0) →
    (∀ k < 3, s.getMem (BitVec.ofNat 64 (232 + 8 * k)) = 0) →
    (∀ k < 6, s.getMem (BitVec.ofNat 64 (1232 + 8 * k)) = 0) →
    ∃ u k cy, Reaches H ShrincsGolfCandidate.BigRung.Image.signImage s u k cy (qtrace H (layerProg sk i tau sel digits)) ∧
      k ≤ 2 ^ 31 ∧ cy ≤ 2 ^ 32 ∧
      u.pc = s.getReg .x3 ∧
      read128 u (BitVec.ofNat 64 LV.base) = (eval H (layerProg sk i tau sel digits)).1 ∧
      (∀ c < (layer i).chains, Recorded u (layerSlot0 i + c) (Image.layerExtraBit i + c)
        (((eval H (layerProg sk i tau sel digits)).2.1).getD c 0)) ∧
      (∀ e < (layer i).height, sigSlot u (layerSlot0 i + (layer i).chains + e) =
        ((eval H (layerProg sk i tau sel digits)).2.2).getD e 0) ∧
      TailFrame s u (Image.layerExtraBit i) (layer i).chains ∧
      (∀ a, ¬ Scratch a → ¬ InSlots (layerSlot0 i) ((layer i).chains + (layer i).height) a →
        ¬ InTail a → u.getMem a = s.getMem a) ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧
      u.getReg .x21 = s.getReg .x21

end ShrincsGolfCandidate.BigRung.M.Main.SignContracts
