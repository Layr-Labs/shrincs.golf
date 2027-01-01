-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Release
import ShrincsGolfCandidate.CamusA156.Compact.Entry

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Depot
open A156.Shrink
attribute [local irreducible] Close.image
variable {u : Bundle} {im : Image}

def code (u : Bundle) := header ++ (middle u ++ loader)
def image (u : Bundle) : Image := ⟨(code u).map emit,data⟩

theorem middle_len (h : u.newCode.length = 14355) : (middle u).length = 14353 := by
  rw [as_middle,List.length_append,show enter.length=2 from rfl] at h
  omega
theorem code_len (h : u.newCode.length = 14355) : (code u).length = 14597 := by
  rw [code,List.length_append,List.length_append,middle_len h]
  rfl
theorem image_size (h : u.newCode.length = 14355) : (image u).byteSize = 66828 := by
  simp only [Image.byteSize,image,List.length_map,code_len h,data_len]

theorem header_ok : decodes header = true := by decide +kernel
theorem loader_ok : decodes loader = true := by decide +kernel
theorem located (h : u.newCode.length = 14355) (d : decodes u.newCode = true) :
    Located (image u) 0 header ∧ Located (image u) 2 (middle u) ∧ Located (image u) start loader := by
  rw [as_middle,decodes,List.all_append,Bool.and_eq_true] at d
  have ok : decodes (code u) = true := by
    rw [code,decodes,List.all_append,List.all_append,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨header_ok,d.2,loader_ok⟩
  have l : Located (image u) 0 (code u) := faithful ok (by rw [code_len h];decide)
  rw [code,Located.append,Located.append,middle_len h] at l
  exact l

def extra := 4+delta
theorem extra_le : 68652367879+extra < CYCLE_LIMIT := by decide +kernel
theorem pc_start {s : MachineState} (h : s.pc = addr 0) : s.setPC (addr 0) = s := by
  rw [← h]; rfl

theorem start_prepend {a b : Image} {s t : MachineState} {h : Hash}
    (core : Refines a b h CYCLE_LIMIT 4 s (stamp s 2 allowance stack))
    (init : Goes b 0 2 t (stamp s 2 allowance stack) delta) (pc : t.pc=addr 0) :
    Refines a b h CYCLE_LIMIT extra s t := by
  obtain ⟨n,c,le,g⟩ := init
  rw [pc_start pc] at g
  have same : (stamp s 2 allowance stack).setPC (addr 2) = stamp s 2 allowance stack := rfl
  rw [same] at g
  exact (precede g core).mono le_rfl (Nat.add_le_add_left le 4)

theorem refines (checked : u.ready 6 = true) (sourceCode : Located Close.image 0 u.oldCode)
    (head : Located im 0 header) (body : Located im 2 (middle u)) (tail : Located im start loader)
    (d : im.data=data) (sk : SecretKey) (msg : ShrincsGolf.Message) (h : Hash) :
    Refines Close.image im h CYCLE_LIMIT extra (first Close.image sk msg) (first im sk msg) := by
  have body_ok := paired (h:=h) (k:=CYCLE_LIMIT) checked sourceCode body
    (first_pc Close.image sk msg) (oldStack sk msg)
  exact start_prepend body_ok (run_loader head tail d sk msg) (first_pc im sk msg)

theorem simulation (checked : u.ready 6 = true)
    (sourceCode : u.oldCode = Boot.allCode Close.task)
    (width : u.newCode.length = 14355) (decoded : decodes u.newCode = true) :
    Simulation (image u) extra := by
  have left : Located Close.image 0 u.oldCode := by rw [sourceCode]; exact oldLocated
  obtain ⟨head,body,tail⟩ := located width decoded
  have run (sk : SecretKey) (m : ShrincsGolf.Message) (h : Hash) :
      Agrees extra (observe Close.image h (first Close.image sk m) CYCLE_LIMIT)
        (observe (image u) h (first (image u) sk m) CYCLE_LIMIT) := by
    have cost : (observe Close.image h (first Close.image sk m) CYCLE_LIMIT).time ≤
        68652367879 := (obsTime Close.image sk m h).trans_le (oldCap sk m h)
    have q := refines checked left head body tail rfl sk m h
    exact q CYCLE_LIMIT le_rfl (cost.trans_lt (by decide)) CYCLE_LIMIT
      ((Nat.add_le_add_right cost extra).trans_lt extra_le)
  have ar (sk : SecretKey) (m : ShrincsGolf.Message) (h : Hash) :=
    alignViews Close.image (image u) sk m h extra (run sk m h)
  exact ⟨fun sk m h => (ar sk m h).1,fun sk m h => (ar sk m h).2.1,
    fun sk m h => (ar sk m h).2.2.1,fun sk m h => (ar sk m h).2.2.2⟩

end Depot
end A156.Compact
