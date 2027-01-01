-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TreeLoop
import ShrincsGolfCandidate.CamusA156.Compact.RootRows
import ShrincsGolfCandidate.CamusA156.Compact.BootBytes

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign

theorem Wrote.thenAt {p q : Nat} {s t u : MachineState} {xs ys : List Nat}
    (h : Wrote s t p xs) (e : p+8*xs.length=q) (g : Wrote t u q ys) :
    Wrote s u p (xs++ys) := by
  subst q
  exact h.append g

namespace Depot
open A156.Sign
def constants := Entry.constants 0 ++ (Entry.constants 1 ++ (Entry.constants 2 ++ Entry.constants 3))
def literals := Root.tailPages ++ constants
def book := Root.cells ++ (Trees.records ++ (Trees.top ++ (Trees.rest ++ (literals ++ [0]))))
def full := Setup.pages .top ++ (Root.pages 0 8112 ++ (literals ++ Trees.later))
def origin := 0xfd0d50
def work := 0xf00000
def source := 0xffdf00
def stop := 0xfffff8

theorem const_len : constants.length = 52 := by
  simp only [constants,List.length_append,show ∀ l, (Entry.constants l).length = 13 from
    fun l => (Entry.fits l).1]
theorem lit_len : literals.length = 167 := by
  rw [literals,List.length_append,Root.tail_len,const_len]
theorem book_len : book.length = 1055 := by
  simp only [book,List.length_append,Root.size,Trees.records_len,Trees.top_len,Trees.rest_len,
    lit_len,List.length_singleton]
theorem top_len : (Setup.pages .top).length = 2466 := by
  rw [Setup.pages_len]
  rfl
theorem later_len : Trees.later.length = 13404 := by
  simp only [Trees.later,List.length_append,Setup.pages_len,List.length_nil]
  rfl
theorem full_len : full.length = 24149 := by
  simp only [full,List.length_append,top_len,Root.pages_len,lit_len,later_len]
theorem original_book : full = Passage.completeBook := by
  simp only [full,Passage.completeBook,Passage.library,Root.split,constants,literals,
    Trees.later,List.append_assoc,List.append_nil]
theorem original_data : Close.image.data = Boot.encode full := by
  rw [original_book]
  rfl
theorem original_base : dataBase Close.image = origin := by
  rw [dataBase,Close.data_length]
  rfl

def data := Boot.encode book
theorem data_len : data.length = 8440 := by rw [data,Boot.encode_length,book_len]
theorem base {im : Image} (d : im.data=data) : dataBase im = source := by
  rw [dataBase,d,data_len]
  rfl

variable {s t : MachineState} {p : Nat} {xs : List Nat}
def Stock (s : MachineState) := Words s work book
theorem Stock.preserve (h : Stock s) (w : Wrote s t p xs) (lo : origin ≤ p) : Stock t := by
  exact w.after h (by rw [book_len];unfold origin at lo;unfold work;omega)
theorem Stock.split (h : Stock s) :
    Words s work Root.cells ∧ Words s 0xf00198 Trees.records ∧ Words s 0xf01158 Trees.top ∧
    Words s 0xf012f8 Trees.rest ∧ Words s 0xf01bb8 literals := by
  unfold Stock book at h
  simp only [Words.append,Root.size,Trees.records_len,Trees.top_len,Trees.rest_len] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem Stock.top (h : Stock s) :
    Trees.Context s 0xf01158 0xf00198 origin Trees.sym1 := by
  refine ⟨(Trees.Tokens.read h.split.2.2.1 (by decide) ?_).take 411,h.split.2.1,?_,
    by decide,by decide,by decide,?_,Trees.valid1⟩
  · rw [Trees.top_len]; decide
  · rw [Trees.len1]; decide
  · rw [Trees.len1]; decide

theorem Stock.rest (h : Stock s) :
    Trees.Context s 0xf012f8 0xf00198 0xfe5d18 Trees.sym2 := by
  refine ⟨(Trees.Tokens.read h.split.2.2.2.1 (by decide) ?_).take 2234,h.split.2.1,?_,
    by decide,by decide,by decide,?_,Trees.valid2⟩
  · rw [Trees.rest_len]; decide
  · rw [Trees.len2]; decide
  · rw [Trees.len2]; decide

end Depot
end A156.Compact
