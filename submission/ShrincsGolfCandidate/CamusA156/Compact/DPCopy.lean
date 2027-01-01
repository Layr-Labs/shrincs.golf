-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPProgram
import ShrincsGolfCandidate.CamusA156.Compact.BootBytes

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def data := Boot.encode (head ++ tail)
def copies := Copy.code (pos 25202) (pos 0) 132 ++ Copy.code (pos 25334) (pos 8192) 58
theorem data_len : data.length = 1520 := by
  rw [data,Boot.encode_length,List.length_append,head_len,tail_len]

theorem first_words : fast 0 132 = head := by
  rw [fast_eq,slice,List.drop_zero,book,List.take_append_of_le_length (by rw [head_len]),
    List.take_of_length_le (by rw [head_len])]

theorem second_words : fast 8192 58 = tail := by
  rw [fast_eq,slice,drop_old 8192 le_rfl]
  rfl

theorem empty_space : (fast 132 (8192-132)).all (· == 0) = true := by decide +kernel

variable {im : Image} {s : MachineState}
attribute [local irreducible] head tail orig book

theorem init (loc : Located im 2969 copies) (read : Words s (pos 25202) (head++tail))
    (zero : Cursor s 0) :
    ∃ t, Goes im 2969 2991 s t 962 ∧ Window s t 0xfce680 (2^24) ∧ Cursor t 8250 := by
  unfold copies at loc
  rw [Words.append,head_len] at read
  have f1 : Copy.Fit (pos 25202) (pos 0) 132 :=
    ⟨by decide,by decide,by decide,by decide,.inr (by decide)⟩
  have f2 : Copy.Fit (pos 25334) (pos 8192) 58 :=
    ⟨by decide,by decide,by decide,by decide,.inr (by decide)⟩
  obtain ⟨v,g,_,done⟩ := Copy.sound (front loc) (by decide +kernel) f1 (by decide) head_len read.1
  have win := done.window
  rw [head_len] at win
  have next : Words v (pos 25334) tail :=
    read.2.localize win.plain (by rw [tail_len];decide) (.inr (by decide))
  obtain ⟨t,g',_,more⟩ := Copy.sound (after loc) (by decide +kernel) f2 (by decide) tail_len next
  have win' := more.window
  rw [tail_len] at win'
  rw [← first_words] at done
  rw [← second_words] at more
  have c : Cursor v 132 := zero.extend (n:=132) (by decide) done
  have c' : Cursor v 8192 := c.pad (by decide) (by decide) empty_space
  exact ⟨t,g.trans g',(win.widen (by decide) (by decide)).trans (win'.widen (by decide) (by decide)),
    c'.extend (n:=58) (by decide) more⟩

end DP
end A156.Compact
