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

theorem table (s : MachineState) (hs : Image.Loaded s) (i : Fin LAYERS) (k : Fin 12) :
    s.getMem (LSearch.entryAddr i + BitVec.ofNat 64 (8*k.val)) = BitVec.ofNat 64 ((Image.layerEntry i).fields.getD k 0) := by
  have hi : i.val < 4 := i.isLt; have hk := k.isLt
  have eq : LSearch.entryAddr i + BitVec.ofNat 64 (8*k.val) = BitVec.ofNat 64 (Rv.DATA.base + 8*(12*i.val+k.val)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [LSearch.entryAddr, BitVec.toNat_add, BitVec.toNat_ofNat, show Rv.DATA.base = 16776288 from rfl, Image.entryOffset]; omega
  rw [eq, hs _ (by omega), Image.data_entries i k]

theorem table_access (i : Fin LAYERS) :
    accessValid (LSearch.entryAddr i+40) 8 = true ∧ accessValid (LSearch.entryAddr i+72) 8 = true ∧
    accessValid (LSearch.entryAddr i+16) 8 = true ∧ accessValid (LSearch.entryAddr i+48) 8 = true ∧
    accessValid (LSearch.entryAddr i+8) 8 = true := by revert i; decide

theorem setup_entry {s : MachineState} {i : Fin LAYERS} (sp : s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base)
    (reg : s.getReg .x8 = BitVec.ofNat 64 i.val) : rawEntry s = LSearch.entryAddr i := by
  rw [rawEntry, sp, reg]; exact (by decide : ∀ j : Fin LAYERS,
    BitVec.ofNat 64 Rv.DATA.base + BitVec.ofNat 64 j.val * 96 = LSearch.entryAddr j) i

theorem setup_q {s : MachineState} {sk idx} {i : Fin LAYERS} (fix : Fixed sk idx s) (he : rawEntry s = LSearch.entryAddr i) :
    rawQ s = BitVec.ofNat 64 (keyIndex idx i) := by
  have off : s.getMem (LSearch.entryAddr i+40) = BitVec.ofNat 64 (offset i) := by
    simpa [Image.layerEntry, Image.LayerEntry.fields] using table s fix.loaded i 5
  have h := (by decide : ∀ j : Fin LAYERS, offset j < 64) i
  rw [rawQ, he, off, fix.idxMem, ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt h]
  exact shift_nat _ _ (lt_trans fix.idxBound (by decide : 2^HYPERTREE_BITS < 2^64))

theorem counter_pos {s : MachineState} (i : Fin LAYERS) (hs : Image.Loaded s) (h5 : s.getReg .x21 = LSearch.entryAddr i) :
    s.getMem (s.getReg .x21+72) = BitVec.ofNat 64 (layerCounterBit i) := by
  rw [h5]; simpa [Image.layerEntry, Image.LayerEntry.fields] using table s hs i 9

theorem tree_args {s : MachineState} (i : Fin LAYERS) (q : ℕ) (hq : q < 2^40)
    (hs : Image.Loaded s) (h5 : s.getReg .x21 = LSearch.entryAddr i) (h1 : s.getReg .x9 = BitVec.ofNat 64 q) :
    s.getReg .x9 >>> rawH s = BitVec.ofNat 64 (treeNo q i) ∧
    s.getReg .x9 &&& ((1#64 <<< rawH s)+0xffffffffffffffff) = BitVec.ofNat 64 (leafNo q i) ∧
    s.getMem (s.getReg .x21+48) + (s.getMem (s.getReg .x21+16) <<< 4) =
      BitVec.ofNat 64 (2048+layerOffset i+16*(layer i).chains) := by
  have ht := table s hs i
  have hh : s.getMem (LSearch.entryAddr i+8) = BitVec.ofNat 64 (layer i).height := by simpa [Image.layerEntry, Image.LayerEntry.fields] using ht 1
  have hl : s.getMem (LSearch.entryAddr i+16) = BitVec.ofNat 64 (layer i).chains := by simpa [Image.layerEntry, Image.LayerEntry.fields] using ht 2
  have ha : s.getMem (LSearch.entryAddr i+48) = BitVec.ofNat 64 (2048+layerOffset i) := by simpa [Image.layerEntry, Image.LayerEntry.fields] using ht 6
  have heightBound := (by decide : ∀ j : Fin LAYERS, (layer j).height < 64) i
  have hraw : rawH s = (layer i).height := by rw [rawH, h5, hh, ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt heightBound]
  rw [h5, ha, hl, hraw, h1]
  exact ⟨shift_nat _ _ (by omega), mask_nat _ _ (by omega), (by decide : ∀ i : Fin LAYERS,
    BitVec.ofNat 64 (2048+layerOffset i) + (BitVec.ofNat 64 (layer i).chains <<< 4) =
      BitVec.ofNat 64 (2048+layerOffset i+16*(layer i).chains)) i⟩

end ShrincsGolfCandidate.BigRung.M.Main.Layers
