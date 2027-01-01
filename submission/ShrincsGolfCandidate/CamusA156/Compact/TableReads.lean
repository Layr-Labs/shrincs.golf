-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Rom

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
namespace Rebuilt.VerifyHT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open A156.Flow A156.VerifyHT A156.VerifyHT.Tables Rebuilt.Clock.Local.Layer
attribute [local irreducible] verifyImage

theorem static_layer_record {s : MachineState} (hs : StaticData s) (l : Layer) (j : Fin 6) :
    s.getMem (word (0xfce768 + 48 * l.val + 8 * j.val))=Data.record l.val j.val:=by
  have hk : 8 * Data.slot l.val j.val < 203136:=by
    fin_cases l <;> fin_cases j <;> decide
  have heq : word (0xfce768 + 48 * l.val + 8 * j.val)=word (0xfce680 + 8 * Data.slot l.val j.val):=by
    unfold Data.slot; congr 1; omega
  rw [heq,original hs _ hk (by left; unfold Data.slot; omega)]
  exact Data.named_bytes l j
private theorem layer_table_bounds (l : Layer) :
  8 * (countsWordBase l + ((lengthAt l + 1) / 2) * (sumAt l + 1) + sumAt l) < 203136 ∧
  8 * (cumulWordBase l + 2 * (sumAt l + 1) + 1) < 203136:=by
 fin_cases l <;> decide
theorem static_counts_mem {s : MachineState} (hs : StaticData s) (l : Layer)
    (k j : Nat) (hk : k ≤ (lengthAt l + 1) / 2) (hj : j ≤ sumAt l) :
    s.getMem (word (countsPtr l + 8 * (k * (sumAt l + 1) + j))) =
      word (count (layerTable l) k j) ∧
    count (layerTable l) k j < 2 ^ 64:=by
  have hb:=(layer_table_bounds l).1
  have hmul : k * (sumAt l + 1) ≤ ((lengthAt l + 1) / 2) * (sumAt l + 1) :=
    Nat.mul_le_mul_right _ hk
  have hlt : 8 * (countsWordBase l + k * (sumAt l + 1) + j) < 203136:=by omega
  have haddr : word (countsPtr l + 8 * (k * (sumAt l + 1) + j)) =
      word (0xfce680 + 8 * (countsWordBase l + k * (sumAt l + 1) + j)):=by
    unfold countsPtr; congr 1; omega
  have : 8192 ≤ countsWordBase l := by fin_cases l <;> decide
  rw [haddr,original hs _ hlt (by right; omega)]
  exact (verifyImage_tables_all l).1 k j hk hj
theorem static_cumul_mem {s : MachineState} (hs : StaticData s) (l : Layer)
    (j : Nat) (hj : j ≤ sumAt l + 1) :
    (s.getMem (word (cumulPtr l + 16 * j))).toNat +
      2 ^ 64 * (s.getMem (word (cumulPtr l + 16 * j + 8))).toNat =
      cumSpec l j:=by
  have hb:=(layer_table_bounds l).2
  have hlt0 : 8 * (cumulWordBase l + 2 * j) < 203136:=by omega
  have hlt1 : 8 * (cumulWordBase l + 2 * j + 1) < 203136:=by omega
  have ha0 : word (cumulPtr l + 16 * j)=word (0xfce680 + 8 * (cumulWordBase l + 2 * j)):=by
    unfold cumulPtr; congr 1; omega
  have ha1 : word (cumulPtr l + 16 * j + 8)=word (0xfce680 + 8 * (cumulWordBase l + 2 * j + 1)):=by
    unfold cumulPtr; congr 1; omega
  have : 8192 ≤ cumulWordBase l := by fin_cases l <;> decide
  rw [ha0,ha1,original hs _ hlt0 (by right;omega),original hs _ hlt1 (by right;omega)]
  exact (verifyImage_tables_all l).2.1 j hj

theorem HTPreserves.staticData {s t : MachineState} (h : HTPreserves s t) (hs : StaticData s) :
    StaticData t := by
  intro k hk
  have ha := (A156.Clock.Local.Layer.aligned_data k hk).2
  exact (h.mem _ (by unfold HTScratch; omega)).trans (hs k hk)

end Rebuilt.VerifyHT
specialize_rom "A156.VerifyHT.static_layer_w A156.VerifyHT.static_layer_n A156.VerifyHT.static_layer_countsPtr"
