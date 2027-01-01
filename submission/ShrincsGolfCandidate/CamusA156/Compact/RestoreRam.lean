-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Stages

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Depot
open A156.Sign
attribute [local irreducible] Close.image
variable {im : Image} {b : Nat} {s t u : MachineState} {sk : SecretKey} {msg : ShrincsGolf.Message}

def zeros := List.replicate 1055 0
theorem zero_len : zeros.length = 1055 := List.length_replicate
def save := Copy.code source work 1055
def clear := Copy.code 0xef0000 work 1055
def build := save ++ (expand ++ clear)
def price := (6+5*1055)+charge+(6+5*1055)

theorem bounds (d : im.data=data) : dataBase im + im.data.length = stop := by
  rw [base d,d,data_len]
  rfl

theorem before (sk : SecretKey) (msg : ShrincsGolf.Message) (d : im.data=data) :
    Window (first Close.image sk msg) (first im sk msg) origin stop := by
  exact sign_window _ _ _ _ original_base.symm.le (by rw [original_base,Close.data_length];decide)
    (by rw [base d];decide) (bounds d).le (by decide)

theorem restored (d : im.data=data)
    (a : Wrote (first im sk msg) s work book)
    (f : Wrote s t origin full) (z : Wrote t u work zeros) :
    u.mem = (first Close.image sk msg).mem := by
  have e := before sk msg d
  have aa := a.window
  have bb := f.window
  have cc := z.window
  rw [book_len] at aa
  rw [full_len] at bb
  rw [zero_len] at cc
  have old : Words (first Close.image sk msg) origin full :=
    sign_words sk msg original_data original_base (by decide) (by rw [full_len];decide)
  have empty : Words (first Close.image sk msg) work zeros :=
    sign_zero _ _ _ (by decide) (by rw [original_base];decide)
      (by rw [original_base,Close.data_length];decide)
  have final : Words u origin full :=
    f.words.localize cc.plain (by rw [full_len];decide) (Or.inr (by decide))
  funext x
  have hx := x.isLt
  suffices rd u x.toNat = rd (first Close.image sk msg) x.toNat by
    rwa [rd,rd,Trees.nat_word] at this
  by_cases in1 : x.toNat%8=0 ∧ work ≤ x.toNat ∧ x.toNat < work+8*1055
  · exact z.words.unique empty (by decide) in1.1 in1.2.1 (by rw [zero_len];exact in1.2.2)
  by_cases in2 : x.toNat%8=0 ∧ origin ≤ x.toNat ∧ x.toNat < stop
  · exact final.unique old (by decide) in2.1 in2.2.1 (by rw [full_len];exact in2.2.2)
  have o1 : x.toNat%8 ≠ 0 ∨ x.toNat < work ∨ work+8*1055 ≤ x.toNat := by omega
  have o2 : x.toNat%8 ≠ 0 ∨ x.toNat < origin ∨ stop ≤ x.toNat := by omega
  exact (cc _ hx o1).trans ((bb _ hx o2).trans ((aa _ hx o1).trans (e _ hx o2)))

theorem ready (loc : Located im b build) (d : im.data=data) (sk : SecretKey) (msg : ShrincsGolf.Message) :
    ∃ u, Goes im b (b+211) (first im sk msg) u price ∧ Fixed (first im sk msg) u ∧
      u.mem = (first Close.image sk msg).mem := by
  unfold build save clear at loc
  have loaded := sign_words (xs:=book) sk msg d (base d) (by decide) (by rw [book_len];decide)
  have free : Words (first im sk msg) 0xef0000 zeros :=
    sign_zero _ _ _ (by decide) (by rw [base d];decide) ((bounds d).le.trans (by decide))
  obtain ⟨s,g,k,w1⟩ := Copy.sound (front loc) (by decide +kernel)
    (fit_of (by decide)) (by decide) book_len loaded
  obtain ⟨t,g',k',w2⟩ := expansion (front (after loc)) w1.words
  have still := w2.after (w1.after free (by rw [zero_len];decide)) (by rw [zero_len];decide)
  obtain ⟨u,g'',k'',w3⟩ := Copy.sound (after (after loc)) (by decide +kernel)
    (fit_of (by decide)) (by decide) zero_len still
  exact ⟨_,(g.trans g').trans g'',(k.trans k').trans k'',restored d w1 w2 w3⟩

end Depot
end A156.Compact
