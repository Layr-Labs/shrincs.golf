import ShrincsGolfCandidate.BigRung.M.Main.SignLayersState

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec

def keyIndex (idx : ℕ) (i : Fin LAYERS) := idx / 2 ^ offset i
def treeNo (q : ℕ) (i : Fin LAYERS) := q / 2 ^ (layer i).height
def leafNo (q : ℕ) (i : Fin LAYERS) := q % 2 ^ (layer i).height

theorem q_lt {idx} (hi : idx < 2 ^ HYPERTREE_BITS) (i : Fin LAYERS) : keyIndex idx i < 2^40 :=
  lt_of_le_of_lt (Nat.div_le_self ..) (lt_of_lt_of_le hi (by decide))

theorem tau_lt {idx} (hi : idx < 2 ^ HYPERTREE_BITS) (i : Fin LAYERS) :
    treeNo (keyIndex idx i) i < 2^(HYPERTREE_BITS - offset i - (layer i).height) := by
  have par : (2^(HYPERTREE_BITS - offset i - (layer i).height) * 2^(layer i).height) * 2^offset i =
      2 ^ HYPERTREE_BITS := by revert i; decide
  unfold treeNo keyIndex; rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.div_lt_iff_lt_mul (by positivity), par]; exact hi

theorem shift_nat (x k : ℕ) (hx : x < 2^64) : BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ofNat_toNat_lt hx,
    ofNat_toNat_lt (lt_of_le_of_lt (Nat.div_le_self ..) hx)]

theorem mask_nat (x : ℕ) (i : Fin LAYERS) (hx : x < 2^64) :
    BitVec.ofNat 64 x &&& ((1#64 <<< (layer i).height) + 0xffffffffffffffff) = BitVec.ofNat 64 (leafNo x i) := by
  have hm : ((1#64 <<< (layer i).height) + 0xffffffffffffffff).toNat = 2^(layer i).height - 1 := by revert i; decide
  apply BitVec.eq_of_toNat_eq
  rw [leafNo, BitVec.toNat_and, ofNat_toNat_lt hx, hm, Nat.and_two_pow_sub_one_eq_mod,
    ofNat_toNat_lt (lt_of_le_of_lt (Nat.mod_le ..) hx)]

theorem header (i : Fin LAYERS) (q : ℕ) (hq : q < 2^40) :
    ((BitVec.ofNat 64 i.val <<< 8) ||| (BitVec.ofNat 64 q <<< 24)) ||| 5 = AH 5#8 i 0#8 (BitVec.ofNat 40 q) := by
  have hi : i.val < 4 := i.isLt
  apply BitVec.eq_of_toNat_eq
  rw [← wordAH_toNat 5 i 0 q (by decide) (by decide) hq]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega : i.val < 2^64),
    ofNat_toNat_lt (by omega : q < 2^64), Nat.mod_eq_of_lt (by omega : i.val * 2^8 < 2^64),
    Nat.mod_eq_of_lt (by omega : q * 2^24 < 2^64), show (5 : Word).toNat = 5 from rfl]
  rw [Nat.or_comm (i.val * 2^8), Nat.mul_comm q, ← Nat.two_pow_add_eq_or_of_lt (by omega : i.val * 2^8 < 2^24)]
  have eq : 2^24*q+i.val*2^8 = 2^8*(65536*q+i.val) := by omega
  rw [eq, ← Nat.two_pow_add_eq_or_of_lt (by decide : 5 < 2^8)]; unfold wordAH; omega

theorem table (s : MachineState) (hs : Image.Loaded s) (i : Fin LAYERS) (k : ℕ) (hk : k < 11) :
    BigRung.Rv.hw (s.getMem (LSearch.entryAddr i + BitVec.ofNat 64 (8 * (k / 4)))) (k % 4) =
      BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have hi : i.val < 4 := i.isLt
  have eq : LSearch.entryAddr i + BitVec.ofNat 64 (8 * (k / 4)) = BitVec.ofNat 64 (Rv.DATA.base + 8*(64+3*i.val+k/4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [LSearch.entryAddr, BitVec.toNat_add, BitVec.toNat_ofNat, show Rv.DATA.base = 16776576 from rfl, Image.entryOffset]; omega
  rw [eq, hs _ (by omega), BigRung.Rv.hw, Image.data_entries i ⟨k, hk⟩]
  exact Image.hw_ofNat16 _ (Image.fields_lt i ⟨k, hk⟩)

theorem table0 (s : MachineState) (hs : Image.Loaded s) (i : Fin LAYERS) (k : ℕ) (hk : k < 4) :
    BigRung.Rv.hw (s.getMem (LSearch.entryAddr i)) k = BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have := table s hs i k (by omega)
  rw [show k / 4 = 0 by omega, show k % 4 = k by omega, Nat.mul_zero] at this
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
  exact this

theorem setup_obl {s : MachineState} {i : Fin LAYERS} (he : rawEntry s = LSearch.entryAddr i) :
    ShrincsGolfCandidate.ShrincsRv.Oblig.all s [.align8 EntE, .valid ⟨some EntE, 10⟩ 2] := by
  show (rawEntry s).toNat % 8 = 0 ∧ accessValid (rawEntry s + 10) 2 = true
  rw [he]; clear he; revert i; decide

theorem put_obl {s : MachineState} {i : Fin LAYERS} (h5 : s.getReg .x21 = LSearch.entryAddr i) :
    ShrincsGolfCandidate.ShrincsRv.Oblig.all s [.align8 (.reg .x21), .valid ⟨some (.reg .x21), 18⟩ 2] := by
  show (s.getReg .x21).toNat % 8 = 0 ∧ accessValid (s.getReg .x21 + 18) 2 = true
  rw [h5]; clear h5; revert i; decide

theorem tree_obl {s : MachineState} {i : Fin LAYERS} (h5 : s.getReg .x21 = LSearch.entryAddr i) :
    ShrincsGolfCandidate.ShrincsRv.Oblig.all s [.valid ⟨some (.reg .x21), 4⟩ 2, .valid ⟨some (.reg .x21), 12⟩ 2,
      .align8 (.reg .x21), .valid ⟨some (.reg .x21), 2⟩ 2] := by
  show accessValid (s.getReg .x21 + 4) 2 = true ∧ accessValid (s.getReg .x21 + 12) 2 = true ∧
    (s.getReg .x21).toNat % 8 = 0 ∧ accessValid (s.getReg .x21 + 2) 2 = true
  rw [h5]; clear h5; revert i; decide

theorem setup_entry {s : MachineState} {i : Fin LAYERS} (sp : s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base)
    (reg : s.getReg .x8 = BitVec.ofNat 64 i.val) : rawEntry s = LSearch.entryAddr i := by
  rw [rawEntry, sp, reg]; exact (by decide : ∀ j : Fin LAYERS,
    BitVec.ofNat 64 Rv.DATA.base + 512 + BitVec.ofNat 64 j.val * 24 = LSearch.entryAddr j) i

theorem setup_q {s : MachineState} {sk idx} {i : Fin LAYERS} (fix : Fixed sk idx s) (he : rawEntry s = LSearch.entryAddr i) :
    rawQ s = BitVec.ofNat 64 (keyIndex idx i) := by
  have off : BigRung.Rv.hw (s.getMem (LSearch.entryAddr i + 8)) 1 = BitVec.ofNat 64 (offset i) :=
    table s fix.loaded i 5 (by norm_num)
  have h := (by decide : ∀ j : Fin LAYERS, offset j < 64) i
  rw [rawQ, he, off, fix.idxMem, ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt h]
  exact shift_nat _ _ (lt_trans fix.idxBound (by decide : 2^HYPERTREE_BITS < 2^64))

theorem counter_pos {s : MachineState} (i : Fin LAYERS) (hs : Image.Loaded s) (h5 : s.getReg .x21 = LSearch.entryAddr i) :
    BigRung.Rv.hw (s.getMem (s.getReg .x21 + 16)) 1 = BitVec.ofNat 64 (layerCounterBit i) := by
  rw [h5]; exact table s hs i 9 (by norm_num)

theorem tree_args {s : MachineState} (i : Fin LAYERS) (q : ℕ) (hq : q < 2^40)
    (hs : Image.Loaded s) (h5 : s.getReg .x21 = LSearch.entryAddr i) (h1 : s.getReg .x9 = BitVec.ofNat 64 q) :
    s.getReg .x9 >>> rawH s = BitVec.ofNat 64 (treeNo q i) ∧
    s.getReg .x9 &&& ((1#64 <<< rawH s)+0xffffffffffffffff) = BitVec.ofNat 64 (leafNo q i) ∧
    BigRung.Rv.hw (s.getMem (s.getReg .x21 + 8)) 2 + (BigRung.Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4) =
      BitVec.ofNat 64 (2048+layerOffset i+16*(layer i).chains) := by
  have hh : BigRung.Rv.hw (s.getMem (LSearch.entryAddr i)) 1 = BitVec.ofNat 64 (layer i).height := table0 s hs i 1 (by norm_num)
  have hl : BigRung.Rv.hw (s.getMem (LSearch.entryAddr i)) 2 = BitVec.ofNat 64 (layer i).chains := table0 s hs i 2 (by norm_num)
  have ha : BigRung.Rv.hw (s.getMem (LSearch.entryAddr i + 8)) 2 = BitVec.ofNat 64 (2048+layerOffset i) :=
    table s hs i 6 (by norm_num)
  have heightBound := (by decide : ∀ j : Fin LAYERS, (layer j).height < 64) i
  have hraw : rawH s = (layer i).height := by rw [rawH, h5, hh, ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt heightBound]
  rw [h5, ha, hl, hraw, h1]
  exact ⟨shift_nat _ _ (by omega), mask_nat _ _ (by omega), (by decide : ∀ i : Fin LAYERS,
    BitVec.ofNat 64 (2048+layerOffset i) + (BitVec.ofNat 64 (layer i).chains <<< 4) =
      BitVec.ofNat 64 (2048+layerOffset i+16*(layer i).chains)) i⟩

end ShrincsGolfCandidate.BigRung.M.Main.Layers
