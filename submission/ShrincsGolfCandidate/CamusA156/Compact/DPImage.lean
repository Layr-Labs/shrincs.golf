-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPBoot
import ShrincsGolfCandidate.CamusA156.Signer.Emit

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
open A156.Images
open A156.Compact.Graph (routine redirect)
def emit : Instr → BitVec 32
  | .JALR d r n => BitVec.ofNat 32 (Emit.imm 103 0 d r n.toNat)
  | i => Emit.instruction i

def patched := (verifyImage.code.set 0 (emit launch)).set 478 (emit redirect)
def extra := routine ++ startup
def image : Image := ⟨patched ++ extra.map emit,data⟩

theorem len : verifyImage.code.length=2755 := by decide +kernel
theorem routine_len : routine.length=84 := rfl
theorem extra_len : extra.length = 999 := by
  rw [extra,startup,List.length_append,routine_len,List.length_append,engine_len,
    List.length_append,List.length_append,code_len]
  rfl

attribute [local irreducible] verifyImage
theorem patch_len : patched.length = 2755 := by rw [patched,List.length_set,List.length_set,len]
theorem image_size : image.byteSize = 16536 := by
  simp only [Image.byteSize,image,List.length_append,patch_len,List.length_map,extra_len,data_len]

attribute [local irreducible] patched extra

theorem preserve {i : Nat} {op : BitVec 32} (a : 0 ≠ i) (b : 478 ≠ i)
    (e : verifyImage.code[i]? = some op) : image.code[i]? = some op := by
  have u : i < verifyImage.code.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at e
    contradiction
  rw [len] at u
  change (patched ++ extra.map emit)[i]? = _
  rw [List.getElem?_append_left (by rw [patch_len];omega),patched,
    List.getElem?_set_ne b,List.getElem?_set_ne a,e]

theorem patch : Graph.Patch image := by
  intro s op h0 h1 ok
  unfold fetch at ok ⊢
  split at ok
  · rename_i hi
    rw [if_pos hi]
    have x : s.pc.toNat ≠ 4096 := fun e => h0 (BitVec.eq_of_toNat_eq e)
    have y : s.pc.toNat ≠ 6008 := fun e => h1 (BitVec.eq_of_toNat_eq e)
    cases e : verifyImage.code[(s.pc.toNat-4096)/4]? with
    | none => rw [e] at ok; contradiction
    | some v =>
      rw [e] at ok
      rw [preserve (by omega) (by omega) e]
      exact ok
  · contradiction

theorem place_entry : Here image 0 launch := by
  intro s eq
  unfold fetch
  rw [eq]
  change (match image.code[0]? with | some v => decodeInstruction v | none => none) = _
  change (match (patched ++ extra.map emit)[0]? with | some v => decodeInstruction v | none => none) = _
  rw [List.getElem?_append_left (by rw [patch_len];decide),patched,
    List.getElem?_set_ne (by decide : 478 ≠ 0),List.getElem?_set_self (by rw [len];decide)]
  rfl

theorem place_redirect : Here image 478 redirect := by
  intro s eq
  unfold fetch
  rw [eq]
  change (match (patched ++ extra.map emit)[478]? with | some v => decodeInstruction v | none => none) = _
  rw [List.getElem?_append_left (by rw [patch_len];decide),patched,
    List.getElem?_set_self (by rw [List.length_set,len];decide)]
  rfl

theorem decoded : extra.all (fun op => decide (asBase (emit op) = some op)) = true := by
  decide +kernel

theorem place_extra : Located image 2755 extra := by
  apply Located.index (by rw [extra_len];decide)
  intro k op e
  have sound := of_decide_eq_true (List.all_eq_true.mp decoded op (List.mem_of_getElem? e))
  change (patched ++ extra.map emit)[2755+k]?.bind asBase = _
  rw [List.getElem?_append_right (by rw [patch_len];omega),patch_len,Nat.add_sub_cancel_left,
    List.getElem?_map,e]
  exact sound

theorem verified : Price.Boots image 69966 := by
  have add := place_extra
  rw [extra,Located.append,routine_len] at add
  exact boots ⟨patch,place_redirect,add.1⟩ place_entry add.2 rfl
end DP
end A156.Compact
