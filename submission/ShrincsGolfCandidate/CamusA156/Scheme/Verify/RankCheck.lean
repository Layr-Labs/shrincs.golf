-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
abbrev Data (s : MachineState) :=
 ∀ k,8*k < 71456→ s.getMem (word (0xfee8e0 + 8*k)) =
  bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
theorem ordinary_book : consume halfRead 4 0 (c52List.map foldDigits) (jumpBytes 14832)=true:=by
 decide +kernel
theorem terminal_book : consume halfRead 4 2 (c178List.map foldDigits) (jumpBytes 14672)=true:=by
 decide +kernel
def tripleAddr (i : Nat):=word (0xff22d0 + 2*i)
def lastAddr (i : Nat):=word (0xff2234 + 2*i)
variable {s : MachineState}
theorem book_aligned (h : Data s) (a : Word) {n : Nat}
    (ok : bookValid a n = true) :
    s.getMem (alignToDword a) = bookWord a := by
  simp only [bookValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have lo := ok.2.1
  have hi := ok.2.2
  have addr : alignToDword a = word (0xfee8e0 + 8 * bookSlot a) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,word_num (by omega)]
    unfold bookSlot
    omega
  rw [addr,h _ (by omega),bookWord,cell_word _ hi]

theorem book_access {a : Word} {n : Nat} (ok : bookValid a n = true) :
    accessValid a n = true := by
  rw [bookValid,Bool.and_eq_true] at ok
  exact ok.1

theorem book_half (h : Data s) (a : Word) (ok : bookValid a 2 = true) :
    LoadKind.hu.read s a = bookHalf a := by
  rw [LoadKind.read,MachineState.getHalfword,book_aligned h a ok] <;> rfl

theorem book_double (h : Data s) (a : Word) (ok : bookValid a 8 = true) :
    LoadKind.d.read s a = bookWord a := by
  have ha := book_access ok
  simp only [accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq] at ha
  have eq : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    omega
  have he := book_aligned h a ok
  rw [eq] at he
  exact he

theorem half_entry (h : Data s) (base l : Nat) (rows : List (List Nat))
   (cert : consume halfRead 4 l (rows.map foldDigits) (jumpBytes (8*base))=true)
   (bound : 8*base + 2*(l + rows.length) ≤ 71456) (hl : l < 4)
   (i : Nat) (hi : i < rows.length) :
   let addr:=word (0xfee8e0 + 8*base + 2*(l+i))
   accessValid addr 2=true∧(s.getHalfword addr).toNat=foldDigits (rows.getD i []):=by
 let addr:=word (0xfee8e0 + 8*base + 2*(l+i))
 have z : addr.toNat=0xfee8e0 + 8*base + 2*(l+i):=word_num (by omega)
 have row:=consume_at halfRead 4 (.inr rfl) _ _ _ i hl (by rw [List.length_map];exact hi) cert
 rw [jump_exact (by omega),List.drop_drop,packed_at] at row
 change accessValid addr 2=true∧(s.getHalfword addr).toNat=_
 refine ⟨?_,?_⟩
 · simp only [accessValid,rangeValid,MEMORY_BYTES,z,Bool.and_eq_true,decide_eq_true_eq];omega
 let k:=base + ((l+i)/4)
 have adr : alignToDword addr=word (0xfee8e0+8*k):=by
   apply BitVec.eq_of_toNat_eq
   unfold k
   rw [alignToDword_toNat,z,word_num (by omega)]
   omega
 have off : byteOffset addr / 2=(l+i)%4:=by rw [byteOffset_eq,z];omega
 have eq : 8*k=8*base + 8*((l+i)/4):=by unfold k;omega
 rw [MachineState.getHalfword,adr,off,h _ (by omega),eq]
 exact row
theorem triple_entry (h : Data s) (i : Nat) (hi : i<52) :
   accessValid (tripleAddr i) 2=true ∧
   (s.getHalfword (tripleAddr i)).toNat=foldDigits (c52List.getD i []):=by
 have y := half_entry h 1854 0 c52List ordinary_book (by rw [c52_length];decide) (by decide) i
   (by rw [c52_length];exact hi)
 simpa only [Nat.zero_add,tripleAddr] using y
theorem last_entry (h : Data s) (i : Nat) (hi : i<78) :
   accessValid (lastAddr i) 2=true ∧
   (s.getHalfword (lastAddr i)).toNat=foldDigits (c178List.getD i []):=by
 have y := half_entry h 1834 2 c178List terminal_book (by rw [c178_length];decide) (by decide) i
   (by rw [c178_length];exact hi)
 rw [show lastAddr i=word (0xfee8e0+8*1834+2*(2+i)) by
   apply congrArg word;omega]
 exact y
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
abbrev Payload:=Nat→ Word
def Marked (s t : MachineState) : Prop :=
 ∀ a : Word,a ≠ word 0xfed580→ (a.toNat < 0xfed5c8∨0xfed5f8 ≤ a.toNat)→
  t.getMem a=s.getMem a
variable {s t u : MachineState}
theorem Marked.join (a : Marked s t) (b : Marked t u) : Marked s u :=
 fun k ne out=>(b k ne out).trans (a k ne out)
theorem Marked.static (h : Marked s t) (d : Data s) : Data t:=by
 intro k hk
 have ha : 0xfee8e0 ≤ (word (0xfee8e0+8*k)).toNat:=by rw [word_num (by omega)];omega
 apply Eq.trans _ (d k hk)
 apply h
 · intro e;rw [e] at ha;revert ha;decide
 · omega
def Check (s : MachineState) (k : LoadKind) (rs : Reg) (x : Word) :=
 accessValid (s.getReg rs) k.width=true∧k.read s (s.getReg rs)=x
def takeRow (s : MachineState) (rd : Reg) (x next : Word):=(s.setReg rd x).setPC next
theorem read_pair {r out : Reg} {pc x : Word}
    (hp : s.pc=pc) (hf : fetch verifyImage s=some (.base (.LD out r 0)))
    (hc : Check s .d r x) : Steps verifyImage s 1 1 (takeRow s out x (pc+4)):=by
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .load .d out r 0#64) rfl]
  rw [Micro.exec]
  simp only [BitVec.add_zero,hc.1,hc.2,hp,↓reduceIte]
  rfl
theorem read_more {r out : Reg} {pc x : Word}
    (hp : s.pc=pc) (hf : fetch verifyImage s=some (.base (.LHU out r 0)))
    (hc : Check s .hu r x) : Steps verifyImage s 1 1 (takeRow s out x (pc+4)):=by
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .load .hu out r 0#64) rfl]
  rw [Micro.exec]
  simp only [BitVec.add_zero,hc.1,hc.2,hp,↓reduceIte]
  rfl
end A156.VerifyWalk.Ranks
end
