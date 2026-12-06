import ShrincsGolfCandidate.Bgs4.Machine.GcTable

/-!
# Stage 2 (`U-T`): the per-layer carry target of the signer's HT search (`SignHtTgt.lean`)

`gtgt` (`15` words, image-generic, called from sign word `266` with `jal ra, gtgt`) computes the `H_wots` carry target
of HT layer `l = gp` from the stage-1 top table `TBL` (`GcTable.TblAt`) and the `HT2[l]` row at `0x5e000 + 128 l`
(msign's `ht2_init`): with `A = HT2[l]+0`, `B = HT2[l]+8`, `T = HT2[l]+112`,

```
slli t0, gp, 7;  lui t1, 0x5e;  add t0, t0, t1      -- t0 = HT2[l]
ld t1, 0(t0);    srl t1, tp, t1;  xori t1, t1, 1     -- j = (tp >> A) ^ 1
slli t1, t1, 5;  ld t2, 8(t0);    add t1, t1, t2     -- &TBL node (k, j) word 8 = B + 32 j
ld t1, 0(t1);    srli t1, t1, 43                     -- (node lo1) >> 43 = node >> 107
ld t2, 112(t0);  remu s6, t1, t2                     -- s6 = (node >> 107) % T
li s0, 0;        ret
```

`gtgt_spec` is generic in the per-layer constants: `d` (shift from the layer position `tp` to the top leaf,
`htBitOffset 3 - htBitOffset l`), `k` (top-tree level of the carrying auth node, `htCarryLevel l`) and the modulus
`T` (`htCarryT l`); `A = d + k`, `B = 0x20000 + 32 · 2^(9-k) + 8`. Result: `s6 = (TBL node (k, (leaf3 / 2^k) ^^^ 1))
/ 2^107 % T` with `leaf3 = tp / 2^d % 2^9` (`Scheme.topLeafOf`), i.e. `htCarryOf l` of `auth[3][k]` of the top leaf.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHtTgt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- Base of the stage-2 HT parameter table `HT2` (`4 × 128 B`). -/
def HT2_BASE : Nat := 0x5e000

/-- `gtgt` (`15` words). -/
def gtgtCode : List (BitVec 32) :=
  [0x00719293#32, 0x0005e337#32, 0x006282b3#32, 0x0002b303#32, 0x00625333#32, 0x00134313#32, 0x00531313#32,
   0x0082b383#32, 0x00730333#32, 0x00033303#32, 0x02b35313#32, 0x0702b383#32, 0x02737b33#32, 0x00000413#32,
   0x00008067#32]

/-- The straight-line part (words `0..14`, before `ret`). -/
def gtgtBlk : List (BitVec 32) := (gtgtCode.drop 0).take 14

shrincs_block tSymTgt := symRun {} gtgtBlk 0x1000#64 20

theorem tIndepTgt : allPcIndep gtgtBlk = true := rfl
theorem tPresTgt : regFilePreserved [.x5, .x6, .x7, .x8, .x22] tSymTgt.res.st.regs = true := rfl
theorem tMemNilTgt : tSymTgt.res.st.mem = [] := rfl

/-- Row base of `TBL` level `k`, word `8` (`GcTable.tblW k 0 8`). -/
def tgtRow (k : Nat) : Nat := GcTable.TBL_BASE + 32 * 2 ^ (9 - k) + 8

/-- The `HT2[l]` fields read by `gtgt`: `+0` shift `A`, `+8` row base `B`, `+112` modulus `T`. -/
def Ht2TgtFields (s : MachineState) (l A B T : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (HT2_BASE + 128 * l)) = BitVec.ofNat 64 A ∧
  s.getMem (BitVec.ofNat 64 (HT2_BASE + 128 * l + 8)) = BitVec.ofNat 64 B ∧
  s.getMem (BitVec.ofNat 64 (HT2_BASE + 128 * l + 112)) = BitVec.ofNat 64 T

/-- Top leaf `tp / 2^d % 2^9` and the level-`k` sibling index read by `gtgt`. -/
def tgtSib (d k remPos : Nat) : Nat := (remPos / 2 ^ d % 2 ^ 9 / 2 ^ k) ^^^ 1

/-- The target computed by `gtgt`. -/
def tgtVal (tbl : Nat → Nat → BitVec 256) (d k T remPos : Nat) : Nat :=
  (merkleNodeOf (tbl k (tgtSib d k remPos))).toNat / 2 ^ 107 % T

/-! ### Arithmetic -/

theorem sh7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
theorem sh43 : (43#64 : Word).toNat % 64 = 43 := rfl

theorem bv_xor_one (a : Nat) :
    BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_one, Nat.testBit_xor,
    hi, decide_true, Bool.true_and]

theorem ht2_addr (l c off : Nat) (hl : l < 4) (hc : c = 385024 + off) (hoff : off < 128) :
    BitVec.ofNat 64 l <<< 7 + BitVec.ofNat 64 c = BitVec.ofNat 64 (HT2_BASE + 128 * l + off) := by
  subst hc
  rw [bv_ofNat_shl, bv_ofNat_add]; unfold HT2_BASE; congr 1; omega

theorem ht2_valid (l off : Nat) (hl : l < 4) (hoff : off < 128) (h8 : off % 8 = 0) :
    accessValid (BitVec.ofNat 64 (HT2_BASE + 128 * l + off)) 8 = true :=
  accessValid_of_nat _ 8 (by unfold HT2_BASE; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
    (by unfold HT2_BASE; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem xor_one_lt_pow {a m : Nat} (ha : a < 2 ^ m) (hm : 1 ≤ m) : a ^^^ 1 < 2 ^ m :=
  Nat.xor_lt_two_pow ha (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm))

theorem tgtSib_lt (d k remPos : Nat) (hk : k < 9) : tgtSib d k remPos < 2 ^ (9 - k) := by
  unfold tgtSib
  apply xor_one_lt_pow _ (by omega)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, show 9 - k + k = 9 by omega]
  exact Nat.mod_lt _ (by decide)

theorem tblW_toNat' (k j off : Nat) (hj : j < 2 ^ (9 - k)) (hoff : off < 32) :
    (GcTable.tblW k j off).toNat = 0x20000 + 32 * (2 ^ (9 - k) + j) + off := by
  have h : 2 ^ (9 - k) ≤ 512 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le 9 k)) (by decide)
  unfold GcTable.tblW GcTable.TBL_BASE
  rw [bv_ofNat_toNat_of_lt (by omega)]

/-- `gtgt`'s table address `((tp >> A) ^ 1) << 5 + B` is `TBL` node `(k, tgtSib d k tp)` word `8`. -/
theorem tgt_addr (d k remPos : Nat) (hk : k < 9) (hd : d ≤ 28) (hrp : remPos < 2 ^ (d + 9)) :
    (BitVec.ofNat 64 remPos >>> ((BitVec.ofNat 64 (d + k)).toNat % 64) ^^^ 1#64) <<< ((5#64 : Word).toNat % 64) +
      BitVec.ofNat 64 (tgtRow k) = GcTable.tblW k (tgtSib d k remPos) 8 := by
  have hr64 : remPos < 2 ^ 64 :=
    lt_of_lt_of_le hrp (Nat.pow_le_pow_right (by decide) (by omega))
  have hA : (BitVec.ofNat 64 (d + k)).toNat % 64 = d + k := by
    rw [bv_ofNat_toNat_of_lt (n := d + k) (by omega)]; omega
  have hdiv : remPos / 2 ^ (d + k) = remPos / 2 ^ d % 2 ^ 9 / 2 ^ k := by
    have hlt : remPos / 2 ^ d < 2 ^ 9 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← Nat.pow_add, Nat.add_comm 9 d]; exact hrp
    rw [Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [hA, bv_ofNat_shr hr64, bv_xor_one, sh5, bv_ofNat_shl, bv_ofNat_add, hdiv]
  unfold GcTable.tblW tgtRow tgtSib
  generalize (remPos / 2 ^ d % 2 ^ 9 / 2 ^ k) ^^^ 1 = X
  generalize 2 ^ (9 - k) = P
  congr 1; omega

/-- `(lo1 >> 43) % T` of a node below `2^128` is `(node >> 107) % T`. -/
theorem tgt_val (n : Node) (hn : n.toNat < 2 ^ 128) (T : Nat) (hT : 0 < T) (hT' : T < 2 ^ 64) :
    rv64_remu (nodeLo1 n >>> ((43#64 : Word).toNat % 64)) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 (n.toNat / 2 ^ 107 % T) := by
  have hne : (BitVec.ofNat 64 T == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hT'] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  unfold rv64_remu
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hlt : n.toNat / 2 ^ 107 % T < 2 ^ 64 := lt_trans (Nat.mod_lt _ hT) hT'
  rw [BitVec.toNat_umod, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hT', bv_ofNat_toNat_of_lt hlt, sh43]
  unfold nodeLo1
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  congr 1
  have h1 : n.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), ← Nat.pow_add]; exact hn
  rw [Nat.mod_eq_of_lt h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem merkleNodeOf_lt (a : BitVec 256) : (merkleNodeOf a).toNat < 2 ^ 128 := by
  rw [merkleNodeOf_toNat]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 138 < 138 := Nat.mod_lt _ (by decide)
  have : ((a.extractLsb' 128 64).toNat % 138) * 2 ^ 120 ≤ 137 * 2 ^ 120 := Nat.mul_le_mul_right _ (by omega)
  calc _ < 2 ^ 120 + 137 * 2 ^ 120 := by omega
    _ ≤ 2 ^ 128 := by norm_num

/-! ### `gtgt` -/

/-- **`gtgt`**: from `pc = base` with `gp = l`, `tp = remPos` (`remPos < 2^(d + 9)`), the `HT2[l]` fields and the top
    table, `15` steps / `18` cycles later the machine is at the return address with `s6 = tgtVal tbl d k T remPos`,
    `s0 = 0`; only `t0, t1, t2, s0, s6` change, memory is untouched. -/
theorem gtgt_spec {image : Image} {base : Word} (hcode : CodeAt image base gtgtCode)
    (tbl : Nat → Nat → BitVec 256) (l d k T remPos : Nat) (hl : l < 4) (hk : k < 9) (hd : d ≤ 28)
    (hT : 0 < T) (hT' : T < 2 ^ 64) (hrp : remPos < 2 ^ (d + 9))
    (s : MachineState) (hpc : s.pc = base) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hht : Ht2TgtFields s l (d + k) (tgtRow k) T) (htbl : GcTable.TblAt s tbl) :
    ∃ t, Steps image s 15 18 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x22 = BitVec.ofNat 64 (tgtVal tbl d k T remPos) ∧ t.getReg .x8 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x22] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hblk : CodeAt image base gtgtBlk := by
    have h := CodeAt.sub hcode 0 14 (by decide)
    simpa [gtgtBlk] using h
  obtain ⟨m0, m8, m112⟩ := hht
  have a0 := ht2_addr l 385024 0 hl rfl (by decide)
  have a8 := ht2_addr l 385032 8 hl rfl (by decide)
  have a112 := ht2_addr l 385136 112 hl rfl (by decide)
  rw [Nat.add_zero] at a0
  have hj := tgtSib_lt d k remPos hk
  have hta := tgt_addr d k remPos hk hd hrp
  have h512 : 2 ^ (9 - k) ≤ 512 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le 9 k)) (by decide)
  have hto := tblW_toNat' k (tgtSib d k remPos) 8 hj (by decide)
  obtain ⟨_, t8, _⟩ := htbl k _ hk hj
  have hobl : tSymTgt.res.obligs s := by
    simp only [Result.obligs, tSymTgt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, hx4, sh7,
      a0, a8, a112, m0, m8, hta, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | exact ht2_valid l 0 hl (by decide) (by decide)
      | exact ht2_valid l 8 hl (by decide) (by decide)
      | exact ht2_valid l 112 hl (by decide) (by decide)
      | exact accessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)
  have hst := symRun_reloc tSymTgt tIndepTgt hblk s hpc hobl
  set u := tSymTgt.res.st.toState s (tSymTgt.res.pc.eval s + (base - 0x1000#64)) with hu
  have hpcu : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [u, SymState.toState_pc, tSymTgt.res, E.eval]; bv_omega
  have hret := Steps.of_ret hcode 14 rfl u hpcu
  have hregs : RegsPreserved [.x5, .x6, .x7, .x8, .x22] s u := SymState.regsPreserved tPresTgt s _
  have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilTgt s _
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, u, SymState.toState_getReg, tSymTgt.res, RegFile.get, E.eval, BinOp.eval,
      hx3, hx4, sh7, a0, a8, a112, m0, m8, m112, hta, t8, BitVec.add_zero]
    exact tgt_val _ (merkleNodeOf_lt _) T hT hT'
  · simp [MachineState.getReg_setPC, u, tSymTgt.res, RegFile.get, E.eval]
  · exact hregs.trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; simp only [MachineState.getMem_setPC]; exact hmem a

end ShrincsGolfCandidate.Bgs4.Machine.SignHtTgt
