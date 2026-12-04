/-
M.Ver.VLAYERAux (VERIFY-M). What the VLAYER contract is stated against, and the word/entry arithmetic:

* `layerProg i q M ctr vals P`: one layer of `Spec.verifyLayers` at the frozen set (the layer digest, DECODE with
  its rejection, the chain walks, OPK, the climb), returning the next message or `none`;
* `valsOf`, `pathOf`, `ctrOf`: the layer's part of the signature as the machine reads it (slots, tail bits, the
  counter field), for the caller to identify with SPEC-A's accessors;
* the machine words of VLAYER (`AH` words, `CW`, the ONODE words of CLIMB) as SPEC-B's numbers.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERBlocks
import ShrincsGolfCandidate.BigRung.M.Ver.Walk
import ShrincsGolfCandidate.BigRung.Spec.Bridge
import ShrincsGolfCandidate.BigRung.Image.Data

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (read128 tailDw tailBit DATA)
open ShrincsGolfCandidate.BigRung.Spec (LAYERS layer frozen)

/-! ### The functional layer -/

/-- One layer of the verifier (the body of `Spec.verifyLayers`). -/
def layerProg (i : Fin LAYERS) (q : ℕ) (M : BitVec 128) (ctr : ℕ) (vals : List (BitVec 129))
    (P : List (BitVec 128)) : Spec.Prog (Option (BitVec 128)) := do
  let L := frozen.layer i
  let a ← Spec.ask (Spec.layerInput i q M ctr)
  match Spec.decodeDigits L a with
  | none => pure none
  | some x => do
    let ends ← (List.range L.l).mapM fun c =>
      Spec.walk (Spec.wordAH 2 i 0 q) c (L.radix c - 1 - x.getD c 0) (vals.getD c 0) (x.getD c 0)
    let b ← Spec.ask (Spec.packQuery (Spec.wordAH 3 i 0 q) ends)
    let node ← Spec.climb (Spec.onodeWord i) q P 0 (Spec.T128 b) L.h
    pure (some node)

/-- `verifyLayers` one layer at a time. -/
theorem verifyLayers_succ (idx : ℕ) (p : Spec.SigParts) (i : Fin LAYERS) (M : BitVec 128) (fuel : ℕ) :
    Spec.verifyLayers frozen idx p i M (fuel + 1) =
      layerProg i (idx / 2 ^ frozen.off i) M (p.ctrs.getD i 0) (p.lparts.getD i ([], [])).1
          (p.lparts.getD i ([], [])).2 >>= fun r =>
        match r with
        | none => pure none
        | some node => Spec.verifyLayers frozen idx p (i + 1) node fuel := by
  simp only [Spec.verifyLayers, layerProg, bind_assoc]
  congr 1; funext a
  cases Spec.decodeDigits (frozen.layer i) a <;> simp [bind_assoc]

/-! ### Layer constants -/

/-- The layer entry. -/
abbrev le (i : Fin LAYERS) : Image.LayerEntry := Image.layerEntry i

/-- Entry address. -/
def E (i : Fin LAYERS) : Word := BitVec.ofNat 64 (DATA.base + 512 + 24 * i)

theorem E_toNat (i : Fin LAYERS) : (E i).toNat = DATA.base + 512 + 24 * i := by
  have := i.isLt; simp only [LAYERS] at this
  rw [E, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [DATA]; omega)]

/-- The table holds the entry's fields (halfword `k`, as `lhu` reads it). -/
theorem entry_word (i : Fin LAYERS) (s : MachineState) (hl : Image.Loaded s) (k : ℕ) (hk : k < 11) :
    BigRung.Rv.hw (s.getMem (E i + BitVec.ofNat 64 (8 * (k / 4)))) (k % 4) =
      BitVec.ofNat 64 ((le i).fields.getD k 0) := by
  have hi : (i : ℕ) < 4 := i.isLt
  have e : E i + BitVec.ofNat 64 (8 * (k / 4)) = BitVec.ofNat 64 (DATA.base + 8 * (64 + 3 * i + k / 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [E, BitVec.toNat_add, BitVec.toNat_ofNat, show DATA.base = 16776576 from rfl]
    omega
  rw [e, hl _ (by omega), BigRung.Rv.hw, Image.data_entries i ⟨k, hk⟩]
  exact Image.hw_ofNat16 _ (Image.fields_lt i ⟨k, hk⟩)

/-- Fields `k < 4` (doubleword 0 of the entry). -/
theorem entry_word0 (i : Fin LAYERS) (s : MachineState) (hl : Image.Loaded s) (k : ℕ) (hk : k < 4) :
    BigRung.Rv.hw (s.getMem (E i)) k = BitVec.ofNat 64 ((le i).fields.getD k 0) := by
  have := entry_word i s hl k (by omega)
  rw [show k / 4 = 0 by omega, show k % 4 = k by omega, Nat.mul_zero] at this
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
  exact this

theorem E_align (i : Fin LAYERS) : (E i).toNat % 8 = 0 := by
  have := i.isLt; simp only [LAYERS] at this
  rw [E_toNat]; simp only [DATA]; omega

/-- The constants of the four layers. -/
theorem consts (i : Fin LAYERS) :
    (le i).height = (layer i).height ∧ (le i).chains = (layer i).chains ∧ (le i).radix = (layer i).radix ∧
    (le i).offset = Spec.offset i ∧ 1 ≤ (layer i).chains ∧ (layer i).chains ≤ 24 ∧ (layer i).height ≤ 10 ∧
    2 ≤ (layer i).radix ∧ (layer i).radix ≤ 37 ∧ Spec.offset i ≤ 30 ∧ Spec.offset i = 10 * i ∧
    3216 ≤ (le i).slot ∧ (le i).slot + 16 * (layer i).chains + 16 * (layer i).height ≤ 5328 ∧
    (le i).slot % 16 = 0 ∧ (le i).extraBit + (layer i).chains ≤ 254 ∧ (le i).counterBit % 64 + 23 ≤ 128 ∧
    (le i).counterBit < 256 ∧ (le i).opkLength = 64 * Spec.opkBlocks (layer i) ∧
    8 + 16 * (layer i).chains + 8 ≤ (le i).opkLength ∧ (le i).opkLength ≤ 448 ∧
    1 ≤ Spec.opkBlocks (layer i) := by
  revert i; decide

theorem frozen_l (i : Fin LAYERS) : (frozen.layer i).l = (layer i).chains := by
  rw [Spec.frozen_layer]; simp [Spec.ofLayer, Spec.LayerP.l]

theorem frozen_h (i : Fin LAYERS) : (frozen.layer i).h = (layer i).height := by
  rw [Spec.frozen_layer]; rfl

theorem frozen_radix (i : Fin LAYERS) (c : ℕ) (hc : c < (layer i).chains) :
    (frozen.layer i).radix c = (layer i).radix := by
  rw [Spec.frozen_layer]; simp [Spec.ofLayer, Spec.LayerP.radix, hc]

/-! ### Words -/

theorem or_shl (a c : Word) (k : ℕ) (ha : a.toNat < 2 ^ k) (hc : c.toNat * 2 ^ k < 2 ^ 64) :
    (a ||| (c <<< k)).toNat = a.toNat + c.toNat * 2 ^ k := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hc, Nat.lor_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  ring

theorem sll_eq (x : Word) (k : ℕ) (hk : k < 64) : BinOp.eval .sll x (BitVec.ofNat 64 k) = x <<< k := by
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

theorem toNat_ofNat_lt {n : ℕ} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `i << 8 | q << 24` as a number. -/
theorem s4_toNat (i q : ℕ) (hi : i < 4) (hq : q < 2 ^ 39) :
    (BinOp.eval .or (BinOp.eval .sll (BitVec.ofNat 64 i) 8) (BinOp.eval .sll (BitVec.ofNat 64 q) 24)).toNat =
      2 ^ 8 * i + 2 ^ 24 * q := by
  have e1 : BinOp.eval .sll (BitVec.ofNat 64 i) 8 = BitVec.ofNat 64 (2 ^ 8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (8 : Word).toNat % 64 = 8 from rfl]; omega
  rw [e1, BinOp.eval, BinOp.eval, show (24 : Word).toNat % 64 = 24 from rfl, or_shl _ _ _ (by
    rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega),
    toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  ring

/-- `s4 | tag` as a number. -/
theorem or_tag (x : Word) (t : ℕ) (ht : t < 256) (hx : x.toNat % 256 = 0) :
    (BinOp.eval .or x (BitVec.ofNat 64 t)).toNat = x.toNat + t := by
  have h := or_shl (BitVec.ofNat 64 t) (x >>> 8) 8 (by rw [toNat_ofNat_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega)
  have hx' : x >>> 8 <<< 8 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have := x.isLt; omega
  rw [hx', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt (by omega)] at h
  rw [BinOp.eval, BitVec.or_comm, h]; omega

theorem wordAH_lt (tag i e g : ℕ) (ht : tag < 256) (hi : i < 256) (he : e < 256) (hg : g < 2 ^ 40) :
    Spec.wordAH tag i e g < 2 ^ 64 := by unfold Spec.wordAH; omega

/-- The `AH` word the code builds: `s4 | tag`. -/
theorem ah_word (i q tag : ℕ) (hi : i < 4) (hq : q < 2 ^ 39) (ht : tag < 256) :
    (BinOp.eval .or (BinOp.eval .or (BinOp.eval .sll (BitVec.ofNat 64 i) 8)
      (BinOp.eval .sll (BitVec.ofNat 64 q) 24)) (BitVec.ofNat 64 tag)).toNat = Spec.wordAH tag i 0 q := by
  rw [or_tag _ _ ht (by rw [s4_toNat i q hi hq]; omega), s4_toNat i q hi hq, Spec.wordAH]; ring

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER
