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
 ∀ k,8*k < 272768→ s.getMem (word (0xfbd680 + 8*k)) =
  bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
theorem ordinary_book : consume halfRead 4 0 (c52List.map foldDigits) (jumpBytes 78184)=true:=by
 decide +kernel
theorem terminal_book : consume halfRead 4 2 (c178List.map foldDigits) (jumpBytes 77824)=true:=by
 decide +kernel
def rootAddr (g i : Nat):=word (0xfbd90c + 4*(3264*g+i))
def tripleAddr (i : Nat):=word (0xfd07e8 + 2*i)
def lastAddr (i : Nat):=word (0xfd0684 + 2*i)
variable {s : MachineState}
theorem root_entry (h : Data s) (g : Nat) (hg : g<2) (i : Fin 3264) :
   accessValid (rootAddr g i) 4=true ∧
   (s.getWord32 (rootAddr g i)).toNat=foldDigits (rootWord g i):=by
 have z : (rootAddr g i).toNat=0xfbd90c + 4*(3264*g+i.val):=word_num (by omega)
 have row : ExactRow g i:=by
   rcases (show g=0∨g=1 by omega) with rfl | rfl
   · exact covered0 i
   · exact covered1 i
 refine ⟨?_,?_⟩
 · simp only [accessValid,rangeValid,MEMORY_BYTES,z,Bool.and_eq_true,decide_eq_true_eq];omega
 let k:=81 + ((1+3264*g+i.val)/2)
 have adr : alignToDword (rootAddr g i)=word (0xfbd680+8*k):=by
   apply BitVec.eq_of_toNat_eq
   unfold k
   rw [alignToDword_toNat,z,word_num (by omega)]
   omega
 have off : byteOffset (rootAddr g i) / 4=(1+3264*g+i.val)%2:=by rw [byteOffset_eq,z];omega
 have eq : 8*k=648 + 8*((1+3264*g+i.val)/2):=by unfold k;omega
 rw [MachineState.getWord32,adr,off,h _ (by omega),eq]
 exact row
theorem half_entry (h : Data s) (base l : Nat) (rows : List (List Nat))
   (cert : consume halfRead 4 l (rows.map foldDigits) (jumpBytes (8*base))=true)
   (bound : 8*base + 2*(l + rows.length) ≤ 79872) (hl : l < 4)
   (i : Nat) (hi : i < rows.length) :
   let addr:=word (0xfbd680 + 8*base + 2*(l+i))
   accessValid addr 2=true∧(s.getHalfword addr).toNat=foldDigits (rows.getD i []):=by
 let addr:=word (0xfbd680 + 8*base + 2*(l+i))
 have z : addr.toNat=0xfbd680 + 8*base + 2*(l+i):=word_num (by omega)
 have row:=consume_at halfRead 4 (.inr rfl) _ _ _ i hl (by rw [List.length_map];exact hi) cert
 rw [jump_exact (by omega),List.drop_drop,packed_at] at row
 change accessValid addr 2=true∧(s.getHalfword addr).toNat=_
 refine ⟨?_,?_⟩
 · simp only [accessValid,rangeValid,MEMORY_BYTES,z,Bool.and_eq_true,decide_eq_true_eq];omega
 let k:=base + ((l+i)/4)
 have adr : alignToDword addr=word (0xfbd680+8*k):=by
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
 have y := half_entry h 9773 0 c52List ordinary_book (by rw [c52_length];decide) (by decide) i
   (by rw [c52_length];exact hi)
 simpa only [Nat.zero_add,tripleAddr] using y
theorem last_entry (h : Data s) (i : Nat) (hi : i<78) :
   accessValid (lastAddr i) 2=true ∧
   (s.getHalfword (lastAddr i)).toNat=foldDigits (c178List.getD i []):=by
 have y := half_entry h 9728 2 c178List terminal_book (by rw [c178_length];decide) (by decide) i
   (by rw [c178_length];exact hi)
 rw [show lastAddr i=word (0xfbd680+8*9728+2*(2+i)) by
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
 ∀ a : Word,a ≠ word 0xfbc320→ (a.toNat < 0xfbc368∨0xfbc398 ≤ a.toNat)→
  t.getMem a=s.getMem a
variable {s t u : MachineState}
theorem Marked.join (a : Marked s t) (b : Marked t u) : Marked s u :=
 fun k ne out=>(b k ne out).trans (a k ne out)
theorem Marked.static (h : Marked s t) (d : Data s) : Data t:=by
 intro k hk
 have ha : 0xfbd680 ≤ (word (0xfbd680+8*k)).toNat:=by rw [word_num (by omega)];omega
 apply Eq.trans _ (d k hk)
 apply h
 · intro e;rw [e] at ha;revert ha;decide
 · omega
def Check (s : MachineState) (k : LoadKind) (rs : Reg) (x : Word) :=
 accessValid (s.getReg rs) k.width=true∧k.read s (s.getReg rs)=x
def takeRow (s : MachineState) (rd : Reg) (x next : Word):=(s.setReg rd x).setPC next
theorem read_first {r out : Reg} {pc x : Word}
    (hp : s.pc=pc) (hf : fetch verifyImage s=some (.base (.LW out r 0)))
    (hc : Check s .w r x) : Steps verifyImage s 1 1 (takeRow s out x (pc+4)):=by
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .load .w out r 0#64) rfl]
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
