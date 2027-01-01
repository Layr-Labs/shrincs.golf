-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkMerkleGuards
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
theorem guard_1_2048 : page 1 11 2048 512=true:=by
 decide +kernel
theorem guard_1_2560 : page 1 13 2560 512=true:=by
 decide +kernel
theorem guard_1_3072 : page 1 17 3072 512=true:=by
 decide +kernel
theorem guard_1_3584 : page 1 22 3584 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_1_4096 : page 1 25 4096 512=true:=by
 decide +kernel
theorem guard_1_4608 : page 1 33 4608 512=true:=by
 decide +kernel
theorem guard_1_5120 : page 1 35 5120 512=true:=by
 decide +kernel
theorem guard_1_5632 : page 1 44 5632 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_1_6144 : page 1 48 6144 512=true:=by
 decide +kernel
theorem guard_1_6656 : page 1 57 6656 512=true:=by
 decide +kernel
theorem guard_1_7168 : page 1 68 7168 512=true:=by
 decide +kernel
theorem guard_1_7680 : page 1 87 7680 432=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem covered0 (i : Fin 8112) : ExactRow 0 i:=by
 by_cases h0 : i.val < 512
 · exact page_at guard_0_0 (by decide) (by decide) i (by omega) (by omega)
 by_cases h512 : i.val < 1024
 · exact page_at guard_0_512 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1024 : i.val < 1536
 · exact page_at guard_0_1024 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1536 : i.val < 2048
 · exact page_at guard_0_1536 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2048 : i.val < 2560
 · exact page_at guard_0_2048 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2560 : i.val < 3072
 · exact page_at guard_0_2560 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3072 : i.val < 3584
 · exact page_at guard_0_3072 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3584 : i.val < 4096
 · exact page_at guard_0_3584 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4096 : i.val < 4608
 · exact page_at guard_0_4096 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4608 : i.val < 5120
 · exact page_at guard_0_4608 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5120 : i.val < 5632
 · exact page_at guard_0_5120 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5632 : i.val < 6144
 · exact page_at guard_0_5632 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6144 : i.val < 6656
 · exact page_at guard_0_6144 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6656 : i.val < 7168
 · exact page_at guard_0_6656 (by decide) (by decide) i (by omega) (by omega)
 by_cases h7168 : i.val < 7680
 · exact page_at guard_0_7168 (by decide) (by decide) i (by omega) (by omega)
 exact page_at guard_0_7680 (by decide) (by decide) i (by omega) (by omega)
theorem covered1 (i : Fin 8112) : ExactRow 1 i:=by
 by_cases h0 : i.val < 512
 · exact page_at guard_1_0 (by decide) (by decide) i (by omega) (by omega)
 by_cases h512 : i.val < 1024
 · exact page_at guard_1_512 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1024 : i.val < 1536
 · exact page_at guard_1_1024 (by decide) (by decide) i (by omega) (by omega)
 by_cases h1536 : i.val < 2048
 · exact page_at guard_1_1536 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2048 : i.val < 2560
 · exact page_at guard_1_2048 (by decide) (by decide) i (by omega) (by omega)
 by_cases h2560 : i.val < 3072
 · exact page_at guard_1_2560 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3072 : i.val < 3584
 · exact page_at guard_1_3072 (by decide) (by decide) i (by omega) (by omega)
 by_cases h3584 : i.val < 4096
 · exact page_at guard_1_3584 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4096 : i.val < 4608
 · exact page_at guard_1_4096 (by decide) (by decide) i (by omega) (by omega)
 by_cases h4608 : i.val < 5120
 · exact page_at guard_1_4608 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5120 : i.val < 5632
 · exact page_at guard_1_5120 (by decide) (by decide) i (by omega) (by omega)
 by_cases h5632 : i.val < 6144
 · exact page_at guard_1_5632 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6144 : i.val < 6656
 · exact page_at guard_1_6144 (by decide) (by decide) i (by omega) (by omega)
 by_cases h6656 : i.val < 7168
 · exact page_at guard_1_6656 (by decide) (by decide) i (by omega) (by omega)
 by_cases h7168 : i.val < 7680
 · exact page_at guard_1_7168 (by decide) (by decide) i (by omega) (by omega)
 exact page_at guard_1_7680 (by decide) (by decide) i (by omega) (by omega)
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
abbrev Data (s : MachineState) :=
 ∀ k,8*k < 203136→ s.getMem (word (0xfce680 + 8*k)) =
  bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
theorem ordinary_book : consume halfRead 4 0 (c52List.map foldDigits) (jumpBytes 65896)=true:=by
 decide +kernel
theorem terminal_book : consume halfRead 4 2 (c178List.map foldDigits) (jumpBytes 65536)=true:=by
 decide +kernel
def rootAddr (g i : Nat):=word (0xfce904 + 4*(8112*g+i))
def tripleAddr (i : Nat):=word (0xfde7e8 + 2*i)
def lastAddr (i : Nat):=word (0xfde684 + 2*i)
variable {s : MachineState}
theorem root_entry (h : Data s) (g : Nat) (hg : g<2) (i : Fin 8112) :
   accessValid (rootAddr g i) 4=true ∧
   (s.getWord32 (rootAddr g i)).toNat=foldDigits (rootWord g i):=by
 have z : (rootAddr g i).toNat=0xfce904 + 4*(8112*g+i.val):=word_num (by omega)
 have row : ExactRow g i:=by
   rcases (show g=0∨g=1 by omega) with rfl | rfl
   · exact covered0 i
   · exact covered1 i
 refine ⟨?_,?_⟩
 · simp only [accessValid,rangeValid,MEMORY_BYTES,z,Bool.and_eq_true,decide_eq_true_eq];omega
 let k:=80 + 4056*g + ((1+i.val)/2)
 have adr : alignToDword (rootAddr g i)=word (0xfce680+8*k):=by
   apply BitVec.eq_of_toNat_eq
   unfold k
   rw [alignToDword_toNat,z,word_num (by omega)]
   omega
 have off : byteOffset (rootAddr g i) / 4=(1+i.val)%2:=by rw [byteOffset_eq,z];omega
 have eq : 8*k=640 + 4*8112*g + 8*((1+i.val)/2):=by unfold k;omega
 rw [MachineState.getWord32,adr,off,h _ (by omega),eq]
 exact row
theorem half_entry (h : Data s) (base l : Nat) (rows : List (List Nat))
   (cert : consume halfRead 4 l (rows.map foldDigits) (jumpBytes (8*base))=true)
   (bound : 8*base + 2*(l + rows.length) ≤ 66560) (hl : l < 4)
   (i : Nat) (hi : i < rows.length) :
   let addr:=word (0xfce680 + 8*base + 2*(l+i))
   accessValid addr 2=true∧(s.getHalfword addr).toNat=foldDigits (rows.getD i []):=by
 let addr:=word (0xfce680 + 8*base + 2*(l+i))
 have z : addr.toNat=0xfce680 + 8*base + 2*(l+i):=word_num (by omega)
 have row:=consume_at halfRead 4 (.inr rfl) _ _ _ i hl (by rw [List.length_map];exact hi) cert
 rw [jump_exact (by omega),List.drop_drop,packed_at] at row
 change accessValid addr 2=true∧(s.getHalfword addr).toNat=_
 refine ⟨?_,?_⟩
 · simp only [accessValid,rangeValid,MEMORY_BYTES,z,Bool.and_eq_true,decide_eq_true_eq];omega
 let k:=base + ((l+i)/4)
 have adr : alignToDword addr=word (0xfce680+8*k):=by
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
 have y := half_entry h 8237 0 c52List ordinary_book (by rw [c52_length];decide) (by decide) i
   (by rw [c52_length];exact hi)
 simpa only [Nat.zero_add,tripleAddr] using y
theorem last_entry (h : Data s) (i : Nat) (hi : i<178) :
   accessValid (lastAddr i) 2=true ∧
   (s.getHalfword (lastAddr i)).toNat=foldDigits (c178List.getD i []):=by
 have y := half_entry h 8192 2 c178List terminal_book (by rw [c178_length];decide) (by decide) i
   (by rw [c178_length];exact hi)
 rw [show lastAddr i=word (0xfce680+8*8192+2*(2+i)) by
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
open A156.VerifyWalk.Terminal
abbrev Payload:=Nat→ Word
def Marked (s t : MachineState) : Prop :=
 ∀ a : Word,a ≠ word 0xfcd320→ (a.toNat < 0xfcd368∨0xfcd398 ≤ a.toNat)→
  t.getMem a=s.getMem a
variable {s t u : MachineState}
theorem Marked.join (a : Marked s t) (b : Marked t u) : Marked s u :=
 fun k ne out=>(b k ne out).trans (a k ne out)
theorem Marked.static (h : Marked s t) (d : Data s) : Data t:=by
 intro k hk
 have ha : 0xfce680 ≤ (word (0xfce680+8*k)).toNat:=by rw [word_num (by omega)];omega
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
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
shrincs_block move0:=pathRun {} verifyImage 0x1778 63 0x1680 digestInit
def span0 (s : MachineState):=move0.res.toState s
def before0 (s : MachineState) (_q : Payload):=span0 s
def row0 (s : MachineState) (q : Payload) :=
 takeRow (before0 s q) .x8 (q 0) 0x177c
def chk0 (s : MachineState) (q : Payload) :=
 Check (before0 s q) .w .x16 (q 0)
theorem span0_steps (s : MachineState) (hp : s.pc=0x1680)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 62 101 (span0 s) :=
 stack_path move0 hp sp (by change Oblig.all s [];trivial)
theorem preserved0 (s : MachineState) : Marked s (span0 s) :=
 fun _ _ _=>rfl
theorem mark0 (s : MachineState) (q : Payload) : Marked s (before0 s q) :=
 (preserved0 s)
theorem row0_steps (s : MachineState) (q : Payload) (h : chk0 s q) :
  Steps verifyImage (before0 s q) 1 1 (row0 s q) :=
 read_first (pc:=0x1778) (out:=.x8) rfl
  (show fetch verifyImage (before0 s q)=some (.base (.LW .x8 .x16 0)) by
   unfold fetch; rw [show (before0 s q).pc=0x1778 by rfl];rfl) h
shrincs_block move1:=pathRun {} verifyImage 0x1804 35 0x177c digestInit
def span1 (s : MachineState):=move1.res.toState s
def before1 (s : MachineState) (q : Payload):=span1 (row0 s q)
def row1 (s : MachineState) (q : Payload) :=
 takeRow (before1 s q) .x15 (q 1) 0x1808
def chk1 (s : MachineState) (q : Payload) :=
 Check (before1 s q) .hu .x15 (q 1)
theorem span1_steps (s : MachineState) (hp : s.pc=0x177c)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 34 46 (span1 s) :=
 stack_path move1 hp sp (by change Oblig.all s [];trivial)
theorem preserved1 (s : MachineState) : Marked s (span1 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move1.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;>
  first | exact avoid eq | rw [eq] at outside;revert outside;decide
theorem mark1 (s : MachineState) (q : Payload) : Marked s (before1 s q) :=
 (mark0 s q).join (preserved1 (row0 s q))
theorem row1_steps (s : MachineState) (q : Payload) (h : chk1 s q) :
  Steps verifyImage (before1 s q) 1 1 (row1 s q) :=
 read_more (pc:=0x1804) (out:=.x15) rfl
  (show fetch verifyImage (before1 s q)=some (.base (.LHU .x15 .x15 0)) by
   unfold fetch; rw [show (before1 s q).pc=0x1804 by rfl];rfl) h
shrincs_block move2:=pathRun {} verifyImage 0x1844 16 0x1808 digestInit
def span2 (s : MachineState):=move2.res.toState s
def before2 (s : MachineState) (q : Payload):=span2 (row1 s q)
def row2 (s : MachineState) (q : Payload) :=
 takeRow (before2 s q) .x7 (q 2) 0x1848
def chk2 (s : MachineState) (q : Payload) :=
 Check (before2 s q) .hu .x7 (q 2)
theorem span2_steps (s : MachineState) (hp : s.pc=0x1808)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 15 18 (span2 s) :=
 stack_path move2 hp sp (by change Oblig.all s [];trivial)
theorem preserved2 (s : MachineState) : Marked s (span2 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move2.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark2 (s : MachineState) (q : Payload) : Marked s (before2 s q) :=
 (mark1 s q).join (preserved2 (row1 s q))
theorem row2_steps (s : MachineState) (q : Payload) (h : chk2 s q) :
  Steps verifyImage (before2 s q) 1 1 (row2 s q) :=
 read_more (pc:=0x1844) (out:=.x7) rfl
  (show fetch verifyImage (before2 s q)=some (.base (.LHU .x7 .x7 0)) by
   unfold fetch; rw [show (before2 s q).pc=0x1844 by rfl];rfl) h
shrincs_block move3:=pathRun {} verifyImage 0x1888 17 0x1848 digestInit
def span3 (s : MachineState):=move3.res.toState s
def before3 (s : MachineState) (q : Payload):=span3 (row2 s q)
def row3 (s : MachineState) (q : Payload) :=
 takeRow (before3 s q) .x30 (q 3) 0x188c
def chk3 (s : MachineState) (q : Payload) :=
 Check (before3 s q) .hu .x30 (q 3)
theorem span3_steps (s : MachineState) (hp : s.pc=0x1848)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 16 22 (span3 s) :=
 stack_path move3 hp sp (by change Oblig.all s [];trivial)
theorem preserved3 (s : MachineState) : Marked s (span3 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move3.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark3 (s : MachineState) (q : Payload) : Marked s (before3 s q) :=
 (mark2 s q).join (preserved3 (row2 s q))
theorem row3_steps (s : MachineState) (q : Payload) (h : chk3 s q) :
  Steps verifyImage (before3 s q) 1 1 (row3 s q) :=
 read_more (pc:=0x1888) (out:=.x30) rfl
  (show fetch verifyImage (before3 s q)=some (.base (.LHU .x30 .x30 0)) by
   unfold fetch; rw [show (before3 s q).pc=0x1888 by rfl];rfl) h
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
shrincs_block move4:=pathRun {} verifyImage 0x18d8 20 0x188c digestInit
def span4 (s : MachineState):=move4.res.toState s
def before4 (s : MachineState) (q : Payload):=span4 (row3 s q)
def row4 (s : MachineState) (q : Payload) :=
 takeRow (before4 s q) .x15 (q 4) 0x18dc
def chk4 (s : MachineState) (q : Payload) :=
 Check (before4 s q) .hu .x15 (q 4)
theorem span4_steps (s : MachineState) (hp : s.pc=0x188c)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 19 25 (span4 s) :=
 stack_path move4 hp sp (by change Oblig.all s [];trivial)
theorem preserved4 (s : MachineState) : Marked s (span4 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move4.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark4 (s : MachineState) (q : Payload) : Marked s (before4 s q) :=
 (mark3 s q).join (preserved4 (row3 s q))
theorem row4_steps (s : MachineState) (q : Payload) (h : chk4 s q) :
  Steps verifyImage (before4 s q) 1 1 (row4 s q) :=
 read_more (pc:=0x18d8) (out:=.x15) rfl
  (show fetch verifyImage (before4 s q)=some (.base (.LHU .x15 .x15 0)) by
   unfold fetch; rw [show (before4 s q).pc=0x18d8 by rfl];rfl) h
shrincs_block move5:=pathRun {} verifyImage 0x1924 19 0x18dc digestInit
def span5 (s : MachineState):=move5.res.toState s
def before5 (s : MachineState) (q : Payload):=span5 (row4 s q)
def row5 (s : MachineState) (q : Payload) :=
 takeRow (before5 s q) .x29 (q 5) 0x1928
def chk5 (s : MachineState) (q : Payload) :=
 Check (before5 s q) .hu .x29 (q 5)
theorem span5_steps (s : MachineState) (hp : s.pc=0x18dc)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 18 27 (span5 s) :=
 stack_path move5 hp sp (by change Oblig.all s [];trivial)
theorem preserved5 (s : MachineState) : Marked s (span5 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move5.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;>
  first | exact avoid eq | rw [eq] at outside;revert outside;decide
theorem mark5 (s : MachineState) (q : Payload) : Marked s (before5 s q) :=
 (mark4 s q).join (preserved5 (row4 s q))
theorem row5_steps (s : MachineState) (q : Payload) (h : chk5 s q) :
  Steps verifyImage (before5 s q) 1 1 (row5 s q) :=
 read_more (pc:=0x1924) (out:=.x29) rfl
  (show fetch verifyImage (before5 s q)=some (.base (.LHU .x29 .x29 0)) by
   unfold fetch; rw [show (before5 s q).pc=0x1924 by rfl];rfl) h
shrincs_block move6:=pathRun {} verifyImage 0x1970 19 0x1928 digestInit
def span6 (s : MachineState):=move6.res.toState s
def before6 (s : MachineState) (q : Payload):=span6 (row5 s q)
def row6 (s : MachineState) (q : Payload) :=
 takeRow (before6 s q) .x15 (q 6) 0x1974
def chk6 (s : MachineState) (q : Payload) :=
 Check (before6 s q) .hu .x15 (q 6)
theorem span6_steps (s : MachineState) (hp : s.pc=0x1928)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 18 27 (span6 s) :=
 stack_path move6 hp sp (by change Oblig.all s [];trivial)
theorem preserved6 (s : MachineState) : Marked s (span6 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move6.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark6 (s : MachineState) (q : Payload) : Marked s (before6 s q) :=
 (mark5 s q).join (preserved6 (row5 s q))
theorem row6_steps (s : MachineState) (q : Payload) (h : chk6 s q) :
  Steps verifyImage (before6 s q) 1 1 (row6 s q) :=
 read_more (pc:=0x1970) (out:=.x15) rfl
  (show fetch verifyImage (before6 s q)=some (.base (.LHU .x15 .x15 0)) by
   unfold fetch; rw [show (before6 s q).pc=0x1970 by rfl];rfl) h
shrincs_block move7:=pathRun {} verifyImage 0x19c4 21 0x1974 digestInit
def span7 (s : MachineState):=move7.res.toState s
def before7 (s : MachineState) (q : Payload):=span7 (row6 s q)
def row7 (s : MachineState) (q : Payload) :=
 takeRow (before7 s q) .x17 (q 7) 0x19c8
def chk7 (s : MachineState) (q : Payload) :=
 Check (before7 s q) .hu .x17 (q 7)
theorem span7_steps (s : MachineState) (hp : s.pc=0x1974)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 20 29 (span7 s) :=
 stack_path move7 hp sp (by change Oblig.all s [];trivial)
theorem preserved7 (s : MachineState) : Marked s (span7 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move7.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark7 (s : MachineState) (q : Payload) : Marked s (before7 s q) :=
 (mark6 s q).join (preserved7 (row6 s q))
theorem row7_steps (s : MachineState) (q : Payload) (h : chk7 s q) :
  Steps verifyImage (before7 s q) 1 1 (row7 s q) :=
 read_more (pc:=0x19c4) (out:=.x17) rfl
  (show fetch verifyImage (before7 s q)=some (.base (.LHU .x17 .x17 0)) by
   unfold fetch; rw [show (before7 s q).pc=0x19c4 by rfl];rfl) h
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
shrincs_block move8:=pathRun {} verifyImage 0x1a04 16 0x19c8 digestInit
def span8 (s : MachineState):=move8.res.toState s
def before8 (s : MachineState) (q : Payload):=span8 (row7 s q)
def row8 (s : MachineState) (q : Payload) :=
 takeRow (before8 s q) .x6 (q 8) 0x1a08
def chk8 (s : MachineState) (q : Payload) :=
 Check (before8 s q) .hu .x15 (q 8)
theorem span8_steps (s : MachineState) (hp : s.pc=0x19c8)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 15 18 (span8 s) :=
 stack_path move8 hp sp (by change Oblig.all s [];trivial)
theorem preserved8 (s : MachineState) : Marked s (span8 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move8.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;>
  first | exact avoid eq | rw [eq] at outside;revert outside;decide
theorem mark8 (s : MachineState) (q : Payload) : Marked s (before8 s q) :=
 (mark7 s q).join (preserved8 (row7 s q))
theorem row8_steps (s : MachineState) (q : Payload) (h : chk8 s q) :
  Steps verifyImage (before8 s q) 1 1 (row8 s q) :=
 read_more (pc:=0x1a04) (out:=.x6) rfl
  (show fetch verifyImage (before8 s q)=some (.base (.LHU .x6 .x15 0)) by
   unfold fetch; rw [show (before8 s q).pc=0x1a04 by rfl];rfl) h
shrincs_block move9:=pathRun {} verifyImage 0x1a8c 34 0x1a08 digestInit
def span9 (s : MachineState):=move9.res.toState s
def before9 (s : MachineState) (q : Payload):=span9 (row8 s q)
def row9 (s : MachineState) (q : Payload) :=
 takeRow (before9 s q) .x17 (q 9) 0x1a90
def chk9 (s : MachineState) (q : Payload) :=
 Check (before9 s q) .hu .x17 (q 9)
theorem span9_steps (s : MachineState) (hp : s.pc=0x1a08)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 33 51 (span9 s) :=
 stack_path move9 hp sp (by change Oblig.all s [];trivial)
theorem preserved9 (s : MachineState) : Marked s (span9 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move9.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark9 (s : MachineState) (q : Payload) : Marked s (before9 s q) :=
 (mark8 s q).join (preserved9 (row8 s q))
theorem row9_steps (s : MachineState) (q : Payload) (h : chk9 s q) :
  Steps verifyImage (before9 s q) 1 1 (row9 s q) :=
 read_more (pc:=0x1a8c) (out:=.x17) rfl
  (show fetch verifyImage (before9 s q)=some (.base (.LHU .x17 .x17 0)) by
   unfold fetch; rw [show (before9 s q).pc=0x1a8c by rfl];rfl) h
shrincs_block move10:=pathRun {} verifyImage 0x1acc 16 0x1a90 digestInit
def span10 (s : MachineState):=move10.res.toState s
def before10 (s : MachineState) (q : Payload):=span10 (row9 s q)
def row10 (s : MachineState) (q : Payload) :=
 takeRow (before10 s q) .x11 (q 10) 0x1ad0
def chk10 (s : MachineState) (q : Payload) :=
 Check (before10 s q) .hu .x11 (q 10)
theorem span10_steps (s : MachineState) (hp : s.pc=0x1a90)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 15 21 (span10 s) :=
 stack_path move10 hp sp (by change Oblig.all s [];trivial)
theorem preserved10 (s : MachineState) : Marked s (span10 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move10.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark10 (s : MachineState) (q : Payload) : Marked s (before10 s q) :=
 (mark9 s q).join (preserved10 (row9 s q))
theorem row10_steps (s : MachineState) (q : Payload) (h : chk10 s q) :
  Steps verifyImage (before10 s q) 1 1 (row10 s q) :=
 read_more (pc:=0x1acc) (out:=.x11) rfl
  (show fetch verifyImage (before10 s q)=some (.base (.LHU .x11 .x11 0)) by
   unfold fetch; rw [show (before10 s q).pc=0x1acc by rfl];rfl) h
shrincs_block move11:=pathRun {} verifyImage 0x1b28 23 0x1ad0 digestInit
def span11 (s : MachineState):=move11.res.toState s
def before11 (s : MachineState) (q : Payload):=span11 (row10 s q)
def row11 (s : MachineState) (q : Payload) :=
 takeRow (before11 s q) .x10 (q 11) 0x1b2c
def chk11 (s : MachineState) (q : Payload) :=
 Check (before11 s q) .hu .x10 (q 11)
theorem span11_steps (s : MachineState) (hp : s.pc=0x1ad0)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 22 31 (span11 s) :=
 stack_path move11 hp sp (by change Oblig.all s [];trivial)
theorem preserved11 (s : MachineState) : Marked s (span11 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move11.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark11 (s : MachineState) (q : Payload) : Marked s (before11 s q) :=
 (mark10 s q).join (preserved11 (row10 s q))
theorem row11_steps (s : MachineState) (q : Payload) (h : chk11 s q) :
  Steps verifyImage (before11 s q) 1 1 (row11 s q) :=
 read_more (pc:=0x1b28) (out:=.x10) rfl
  (show fetch verifyImage (before11 s q)=some (.base (.LHU .x10 .x10 0)) by
   unfold fetch; rw [show (before11 s q).pc=0x1b28 by rfl];rfl) h
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
shrincs_block move12:=pathRun {} verifyImage 0x1b68 16 0x1b2c digestInit
def span12 (s : MachineState):=move12.res.toState s
def before12 (s : MachineState) (q : Payload):=span12 (row11 s q)
def row12 (s : MachineState) (q : Payload) :=
 takeRow (before12 s q) .x11 (q 12) 0x1b6c
def chk12 (s : MachineState) (q : Payload) :=
 Check (before12 s q) .hu .x11 (q 12)
theorem span12_steps (s : MachineState) (hp : s.pc=0x1b2c)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 15 18 (span12 s) :=
 stack_path move12 hp sp (by change Oblig.all s [];trivial)
theorem preserved12 (s : MachineState) : Marked s (span12 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move12.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark12 (s : MachineState) (q : Payload) : Marked s (before12 s q) :=
 (mark11 s q).join (preserved12 (row11 s q))
theorem row12_steps (s : MachineState) (q : Payload) (h : chk12 s q) :
  Steps verifyImage (before12 s q) 1 1 (row12 s q) :=
 read_more (pc:=0x1b68) (out:=.x11) rfl
  (show fetch verifyImage (before12 s q)=some (.base (.LHU .x11 .x11 0)) by
   unfold fetch; rw [show (before12 s q).pc=0x1b68 by rfl];rfl) h
shrincs_block move13:=pathRun {} verifyImage 0x1b9c 13 0x1b6c digestInit
def span13 (s : MachineState):=move13.res.toState s
def before13 (s : MachineState) (q : Payload):=span13 (row12 s q)
def row13 (s : MachineState) (q : Payload) :=
 takeRow (before13 s q) .x15 (q 13) 0x1ba0
def chk13 (s : MachineState) (q : Payload) :=
 Check (before13 s q) .hu .x10 (q 13)
theorem span13_steps (s : MachineState) (hp : s.pc=0x1b6c)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 12 12 (span13 s) :=
 stack_path move13 hp sp (by change Oblig.all s [];trivial)
theorem preserved13 (s : MachineState) : Marked s (span13 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move13.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;>
  first | exact avoid eq | rw [eq] at outside;revert outside;decide
theorem mark13 (s : MachineState) (q : Payload) : Marked s (before13 s q) :=
 (mark12 s q).join (preserved13 (row12 s q))
theorem row13_steps (s : MachineState) (q : Payload) (h : chk13 s q) :
  Steps verifyImage (before13 s q) 1 1 (row13 s q) :=
 read_more (pc:=0x1b9c) (out:=.x15) rfl
  (show fetch verifyImage (before13 s q)=some (.base (.LHU .x15 .x10 0)) by
   unfold fetch; rw [show (before13 s q).pc=0x1b9c by rfl];rfl) h
shrincs_block move14:=pathRun {} verifyImage 0x1bd4 14 0x1ba0 digestInit
def span14 (s : MachineState):=move14.res.toState s
def before14 (s : MachineState) (q : Payload):=span14 (row13 s q)
theorem span14_steps (s : MachineState) (hp : s.pc=0x1ba0)
  (sp : s.getReg .x2=word 0xfcd250) : Steps verifyImage s 13 13 (span14 s) :=
 stack_path move14 hp sp (by change Oblig.all s [];trivial)
theorem preserved14 (s : MachineState) : Marked s (span14 s):=by
 intro a avoid outside
 apply memEval_frame
 intro p hp
 simp only [move14.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst p
 simp only [Addr.eval]
 intro eq
 rw [eq] at outside;revert outside;decide
theorem mark14 (s : MachineState) (q : Payload) : Marked s (before14 s q) :=
 (mark13 s q).join (preserved14 (row13 s q))
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
structure Contract (s : MachineState) (q : Payload) : Prop where
 addr0 : chk0 s q
 addr1 : chk1 s q
 addr2 : chk2 s q
 addr3 : chk3 s q
 addr4 : chk4 s q
 addr5 : chk5 s q
 addr6 : chk6 s q
 addr7 : chk7 s q
 addr8 : chk8 s q
 addr9 : chk9 s q
 addr10 : chk10 s q
 addr11 : chk11 s q
 addr12 : chk12 s q
 addr13 : chk13 s q
theorem march (s : MachineState) (q : Payload) (c : Contract s q)
  (pc : s.pc=0x1680) (sp : s.getReg .x2=word 0xfcd250) :
  Steps verifyImage s 341 473 (before14 s q):=by
 have p0:=(span0_steps s pc sp).trans (row0_steps s q c.addr0)
 have p1:=(p0.trans (span1_steps (row0 s q) rfl rfl)).trans (row1_steps s q c.addr1)
 have p2:=(p1.trans (span2_steps (row1 s q) rfl rfl)).trans (row2_steps s q c.addr2)
 have p3:=(p2.trans (span3_steps (row2 s q) rfl rfl)).trans (row3_steps s q c.addr3)
 have p4:=(p3.trans (span4_steps (row3 s q) rfl rfl)).trans (row4_steps s q c.addr4)
 have p5:=(p4.trans (span5_steps (row4 s q) rfl rfl)).trans (row5_steps s q c.addr5)
 have p6:=(p5.trans (span6_steps (row5 s q) rfl rfl)).trans (row6_steps s q c.addr6)
 have p7:=(p6.trans (span7_steps (row6 s q) rfl rfl)).trans (row7_steps s q c.addr7)
 have p8:=(p7.trans (span8_steps (row7 s q) rfl rfl)).trans (row8_steps s q c.addr8)
 have p9:=(p8.trans (span9_steps (row8 s q) rfl rfl)).trans (row9_steps s q c.addr9)
 have p10:=(p9.trans (span10_steps (row9 s q) rfl rfl)).trans (row10_steps s q c.addr10)
 have p11:=(p10.trans (span11_steps (row10 s q) rfl rfl)).trans (row11_steps s q c.addr11)
 have p12:=(p11.trans (span12_steps (row11 s q) rfl rfl)).trans (row12_steps s q c.addr12)
 have p13:=(p12.trans (span13_steps (row12 s q) rfl rfl)).trans (row13_steps s q c.addr13)
 have p14:=p13.trans (span14_steps (row13 s q) rfl rfl)
 exact p14
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
def u0 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x11) (s.getMem (word 0xfce758))
def u1 (s : MachineState) : Word:=(u0 s) >>> (38:Nat)
def u2 (s : MachineState) : Word:=(u1 s) * 1431655766#64
def u3 (s : MachineState) : Word:=(u2 s) >>> (32:Nat)
def u4 (s : MachineState) : Word:=(u3 s) <<< (1:Nat)
def u5 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u1 s) (u3 s)
def u6 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u5 s) (u4 s)
def u7 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x10) (s.getMem (word 0xfce680))
def u8 (s : MachineState) : Word:=(u7 s) >>> (31:Nat)
def u9 (s : MachineState) : Word:=(u8 s) * 38495658240#64
def u10 (s : MachineState) : Word:=(s.getReg .x10) - (u9 s)
def u11 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x29) (s.getMem (word 0xfce750))
def u12 (s : MachineState) : Word:=(u11 s) >>> (26:Nat)
def u13 (s : MachineState) : Word:=rv64_mulhu (u10 s) (s.getMem (word 0xfce718))
def u14 (s : MachineState) : Word:=(u13 s) * 82595525#64
def u15 (s : MachineState) : Word:=(u14 s) >>> (32:Nat)
def u16 (s : MachineState) : Word:=(u15 s) * 52#64
def u17 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u13 s) (u16 s)
def u18 (s : MachineState) : Word:=rv64_mulhu (u10 s) (s.getMem (word 0xfce6a8))
def u19 (s : MachineState) : Word:=(u18 s) * 82595525#64
def u20 (s : MachineState) : Word:=(u19 s) >>> (32:Nat)
def u21 (s : MachineState) : Word:=(u20 s) * 52#64
def u22 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u18 s) (u21 s)
def u23 (s : MachineState) : Word:=(u17 s) * 52#64
def u24 (s : MachineState) : Word:=(u23 s) + (u22 s)
def u25 (s : MachineState) : Word:=(u24 s) <<< (1:Nat)
def u26 (s : MachineState) : Word:=(u24 s) + (u6 s)
def u27 (s : MachineState) : Word:=(u25 s) + (u26 s)
def u28 (s : MachineState) : Word:=(s.getReg .x16) * 8112#64
def u29 (s : MachineState) : Word:=BinOp.eval (.w .add) (u28 s) (u27 s)
def u30 (s : MachineState) : Word:=(u29 s) <<< (2:Nat)
def u31 (s : MachineState) : Word:=(u30 s) + 16574724#64
def u32 (s : MachineState) : Word:=(u12 s) * 19770609664#64
def u33 (s : MachineState) : Word:=(s.getReg .x29) - (u32 s)
def u43 (s : MachineState) : Word:=rv64_mulhu (u10 s) 1295730434439#64
def u44 (s : MachineState) : Word:=(u43 s) * 10083#64
def u45 (s : MachineState) : Word:=(u44 s) >>> (19:Nat)
def u46 (s : MachineState) : Word:=(u45 s) * 52#64
def u47 (s : MachineState) : Word:=(u43 s) - (u46 s)
def u48 (s : MachineState) : Word:=(u47 s) &&& 65535#64
def u49 (s : MachineState) : Word:=(u48 s) <<< (1:Nat)
def u50 (s : MachineState) : Word:=(u49 s) + 16639976#64
def u56 (s : MachineState) : Word:=rv64_mulhu (u10 s) 24917892970#64
def u57 (s : MachineState) : Word:=(u56 s) <<< (1:Nat)
def u58 (s : MachineState) : Word:=16639976#64 + (u57 s)
def u64 (s : MachineState) : Word:=rv64_mulhu (u33 s) (s.getMem (word 0xfce738))
def u65 (s : MachineState) : Word:=(u64 s) >>> (4:Nat)
def u66 (s : MachineState) : Word:=(u65 s) * 52#64
def u67 (s : MachineState) : Word:=(u33 s) - (u66 s)
def u68 (s : MachineState) : Word:=(u67 s) <<< (1:Nat)
def u69 (s : MachineState) : Word:=16639976#64 + (u68 s)
def u75 (s : MachineState) : Word:=(u64 s) <<< (28:Nat)
def u76 (s : MachineState) : Word:=(u75 s) >>> (32:Nat)
def u77 (s : MachineState) : Word:=(u76 s) * 1321528399#64
def u78 (s : MachineState) : Word:=(u77 s) >>> (36:Nat)
def u79 (s : MachineState) : Word:=(u78 s) * 52#64
def u80 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u65 s) (u79 s)
def u81 (s : MachineState) : Word:=(u80 s) <<< (32:Nat)
def u82 (s : MachineState) : Word:=(u81 s) >>> (31:Nat)
def u83 (s : MachineState) : Word:=16639976#64 + (u82 s)
def u89 (s : MachineState) : Word:=rv64_mulhu (u33 s) (s.getMem (word 0xfce720))
def u90 (s : MachineState) : Word:=(u89 s) * 82595525#64
def u91 (s : MachineState) : Word:=(u90 s) >>> (32:Nat)
def u92 (s : MachineState) : Word:=(u91 s) * 52#64
def u93 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u89 s) (u92 s)
def u94 (s : MachineState) : Word:=(u93 s) <<< (32:Nat)
def u95 (s : MachineState) : Word:=(u94 s) >>> (31:Nat)
def u96 (s : MachineState) : Word:=16639976#64 + (u95 s)
def u102 (s : MachineState) : Word:=rv64_mulhu (u33 s) (s.getMem (word 0xfce740))
def u103 (s : MachineState) : Word:=(u102 s) * 82595525#64
def u104 (s : MachineState) : Word:=(u103 s) >>> (32:Nat)
def u105 (s : MachineState) : Word:=(u104 s) * 52#64
def u106 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u102 s) (u105 s)
def u107 (s : MachineState) : Word:=(u106 s) <<< (32:Nat)
def u108 (s : MachineState) : Word:=(u107 s) >>> (31:Nat)
def u109 (s : MachineState) : Word:=16639976#64 + (u108 s)
def u115 (s : MachineState) : Word:=rv64_mulhu (u33 s) 2522936663210#64
def u116 (s : MachineState) : Word:=(u115 s) * 10083#64
def u117 (s : MachineState) : Word:=(u116 s) >>> (19:Nat)
def u118 (s : MachineState) : Word:=(u117 s) * 52#64
def u119 (s : MachineState) : Word:=(u115 s) - (u118 s)
def u120 (s : MachineState) : Word:=(u119 s) &&& 65535#64
def u121 (s : MachineState) : Word:=(u120 s) <<< (1:Nat)
def u122 (s : MachineState) : Word:=16639976#64 + (u121 s)
def u128 (s : MachineState) : Word:=rv64_mulhu (u33 s) 48518012755#64
def u129 (s : MachineState) : Word:=(u128 s) <<< (1:Nat)
def u130 (s : MachineState) : Word:=16639976#64 + (u129 s)
def u136 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x12) (s.getMem (word 0xfce708))
def u137 (s : MachineState) : Word:=(u136 s) >>> (25:Nat)
def u138 (s : MachineState) : Word:=(u137 s) * 1301467648#64
def u139 (s : MachineState) : Word:=(s.getReg .x12) - (u138 s)
def u140 (s : MachineState) : Word:=BinOp.eval (.w .srl) (u139 s) 8#64
def u141 (s : MachineState) : Word:=(u140 s) * 601515#64
def u142 (s : MachineState) : Word:=(u141 s) >>> (34:Nat)
def u143 (s : MachineState) : Word:=(u142 s) * 7311616#64
def u144 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u139 s) (u143 s)
def u145 (s : MachineState) : Word:=(u144 s) <<< (32:Nat)
def u146 (s : MachineState) : Word:=(u145 s) >>> (32:Nat)
def u147 (s : MachineState) : Word:=(u146 s) * 1321528399#64
def u148 (s : MachineState) : Word:=(u147 s) >>> (36:Nat)
def u149 (s : MachineState) : Word:=(u148 s) * 52#64
def u150 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u144 s) (u149 s)
def u151 (s : MachineState) : Word:=(u150 s) <<< (1:Nat)
def u152 (s : MachineState) : Word:=16639976#64 + (u151 s)
def u158 (s : MachineState) : Word:=(u148 s) * 82595525#64
def u159 (s : MachineState) : Word:=(u158 s) >>> (32:Nat)
def u160 (s : MachineState) : Word:=(u159 s) * 52#64
def u161 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u148 s) (u160 s)
def u162 (s : MachineState) : Word:=(u161 s) <<< (32:Nat)
def u163 (s : MachineState) : Word:=(u162 s) >>> (31:Nat)
def u164 (s : MachineState) : Word:=16639976#64 + (u163 s)
def u170 (s : MachineState) : Word:=rv64_mulhu (u145 s) 0x60f25deb00000000#64
def u171 (s : MachineState) : Word:=(u170 s) >>> (42:Nat)
def u172 (s : MachineState) : Word:=(u171 s) <<< (48:Nat)
def u173 (s : MachineState) : Word:=rv64_mulhu (u172 s) 1321533440#64
def u174 (s : MachineState) : Word:=(u173 s) >>> (20:Nat)
def u175 (s : MachineState) : Word:=(u174 s) * 52#64
def u176 (s : MachineState) : Word:=(u171 s) - (u175 s)
def u177 (s : MachineState) : Word:=(u176 s) &&& 65535#64
def u178 (s : MachineState) : Word:=(u177 s) <<< (1:Nat)
def u179 (s : MachineState) : Word:=16639976#64 + (u178 s)
def u185 (s : MachineState) : Word:=rv64_mulhu (u145 s) 0x7751aeab00000000#64
def u186 (s : MachineState) : Word:=(u185 s) >>> (47:Nat)
def u187 (s : MachineState) : Word:=(u186 s) &&& 0xfffffffffffffffe#64
def u188 (s : MachineState) : Word:=16639976#64 + (u187 s)
def u194 (s : MachineState) : Word:=(u142 s) <<< (1:Nat)
def u195 (s : MachineState) : Word:=(u194 s) + 16639620#64
theorem pick0 (s : MachineState) (q : Payload) : (before0 s q).getReg .x16=u31 s:=rfl
theorem pick1 (s : MachineState) (q : Payload) : (before1 s q).getReg .x15=u50 s:=rfl
theorem pick2 (s : MachineState) (q : Payload) : (before2 s q).getReg .x7=u58 s:=rfl
theorem pick3 (s : MachineState) (q : Payload) : (before3 s q).getReg .x30=u69 s:=rfl
theorem pick4 (s : MachineState) (q : Payload) : (before4 s q).getReg .x15=u83 s:=rfl
theorem pick5 (s : MachineState) (q : Payload) : (before5 s q).getReg .x29=u96 s:=rfl
theorem pick6 (s : MachineState) (q : Payload) : (before6 s q).getReg .x15=u109 s:=rfl
theorem pick7 (s : MachineState) (q : Payload) : (before7 s q).getReg .x17=u122 s:=rfl
theorem pick8 (s : MachineState) (q : Payload) : (before8 s q).getReg .x15=u130 s:=rfl
theorem pick9 (s : MachineState) (q : Payload) : (before9 s q).getReg .x17=u152 s:=rfl
theorem pick10 (s : MachineState) (q : Payload) : (before10 s q).getReg .x11=u164 s:=rfl
theorem pick11 (s : MachineState) (q : Payload) : (before11 s q).getReg .x10=u179 s:=rfl
theorem pick12 (s : MachineState) (q : Payload) : (before12 s q).getReg .x11=u188 s:=rfl
theorem pick13 (s : MachineState) (q : Payload) : (before13 s q).getReg .x10=u195 s:=rfl
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
variable {s : MachineState}
theorem const27 (d : Data s) :
  (s.getMem (word 0xfce758)).toNat=0x6f3a14e59dd4f17d:=by
 rw [show 0xfce758=0xfce680 + 8*27 by decide,d _ (by decide)]
 decide +kernel
theorem const0 (d : Data s) :
  (s.getMem (word 0xfce680)).toNat=0xe47ee74b6150517:=by
 rw [show 0xfce680=0xfce680 + 8*0 by decide,d _ (by decide)]
 decide +kernel
theorem const26 (d : Data s) :
  (s.getMem (word 0xfce750)).toNat=0xde7429cb3ba9e3:=by
 rw [show 0xfce750=0xfce680 + 8*26 by decide,d _ (by decide)]
 decide +kernel
theorem const19 (d : Data s) :
  (s.getMem (word 0xfce718)).toNat=0xc728e45561c7f:=by
 rw [show 0xfce718=0xfce680 + 8*19 by decide,d _ (by decide)]
 decide +kernel
theorem const5 (d : Data s) :
  (s.getMem (word 0xfce6a8)).toNat=67377982590802:=by
 rw [show 0xfce6a8=0xfce680 + 8*5 by decide,d _ (by decide)]
 decide +kernel
theorem const23 (d : Data s) :
  (s.getMem (word 0xfce738)).toNat=0x4ec4ec4ec4ec4ec5:=by
 rw [show 0xfce738=0xfce680 + 8*23 by decide,d _ (by decide)]
 decide +kernel
theorem const20 (d : Data s) :
  (s.getMem (word 0xfce720)).toNat=6822020737318622:=by
 rw [show 0xfce720=0xfce680 + 8*20 by decide,d _ (by decide)]
 decide +kernel
theorem const24 (d : Data s) :
  (s.getMem (word 0xfce740)).toNat=0x7751aeaad271:=by
 rw [show 0xfce740=0xfce680 + 8*24 by decide,d _ (by decide)]
 decide +kernel
theorem const17 (d : Data s) :
  (s.getMem (word 0xfce708)).toNat=0x699a6180d692163:=by
 rw [show 0xfce708=0xfce680 + 8*17 by decide,d _ (by decide)]
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
structure Feed (s : MachineState) (f g h w a : Nat) : Prop where
 data : Data s
 fReg : (s.getReg .x10).toNat=f
 wReg : (s.getReg .x11).toNat=w
 hReg : (s.getReg .x12).toNat=h
 aReg : (s.getReg .x16).toNat=a
 gReg : (s.getReg .x29).toNat=g
 fBound : f < 2^60
 gBound : g < 2^59
 hBound : h < 2^60
 aBound : a < 2
 wBound : w < 2^64
 joined : w/32=g
theorem narrow_sign (x : BitVec 32) (h : x.toNat < 2^31) :
  (x.signExtend 64).toNat=x.toNat:=by
 rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,
  decide_eq_false (by omega : ¬ 2^(32-1) ≤ x.toNat)]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 omega
theorem sub32 (x y : Word) (hy : y.toNat ≤ x.toNat) (b : x.toNat-y.toNat < 2^31) :
  (BinOp.eval (.w .sub) x y).toNat=x.toNat-y.toNat:=by
 rw [BinOp.eval,sub_word,narrow_sign]
 all_goals rw [BitVec.toNat_setWidth,BitVec.toNat_sub];omega
theorem add32 (x y : Word) (b : x.toNat+y.toNat < 2^31) :
   (BinOp.eval (.w .add) x y).toNat=x.toNat+y.toNat:=by
 rw [BinOp.eval,wordResult,BitVec.truncate,← BitVec.setWidth_add _ _ (by decide),
   narrow_sign]
 all_goals rw [BitVec.toNat_setWidth,BitVec.toNat_add];omega
theorem shr32 (x : Word) (b : x.toNat < 2^32) :
  (BinOp.eval (.w .srl) x 8#64).toNat=x.toNat/256:=by
 change ((x.setWidth 32 >>> (8:Nat)).signExtend 64).toNat=_
 rw [narrow_sign]
 all_goals rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth];omega
theorem clear_low (x : Word) : (x &&& 0xfffffffffffffffe#64).toNat=x.toNat/2*2:=by
 have h : x &&& 0xfffffffffffffffe#64=((x >>> (1:Nat)) <<< (1:Nat)):=by
   apply BitVec.eq_of_getLsbD_eq;intro i hi
   have mask : (0xfffffffffffffffe#64).getLsbD i=decide (1 ≤ i):=by revert i;decide
   rw [BitVec.getLsbD_and,mask,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
   by_cases h0 : i=0
   · subst i;simp
   simp [hi,show ¬ i < 1 by omega,show 1 ≤ i by omega,show 1+(i-1)=i by omega]
 rw [h,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u0_nat : (u0 s).toNat=w*0x6f3a14e59dd4f17d/0x10000000000000000:=by
 have hw:=p.wBound
 rw [u0,mulhu_toNat,p.wReg,const27 p.data]
 omega
theorem u1_nat : (u1 s).toNat=g/19770609664:=by
 have hg:=p.gBound
 have hw:=p.wBound
 have joined:=p.joined
 have floor : w*0x6f3a14e59dd4f17d/2^102=w/632659509248 :=
  scaled_floor (d:=262574571520) (by decide) (by decide) (by omega)
 rw [u1,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u0_nat p]
 omega
theorem u2_nat : (u2 s).toNat=(g/19770609664)*1431655766:=by
 have hg:=p.gBound
 rw [u2,BitVec.toNat_mul,u1_nat p,show (1431655766#64).toNat=1431655766 from rfl]
 omega
theorem u3_nat : (u3 s).toNat=(g/19770609664)/3:=by
 have hg:=p.gBound
 have floor : (g/19770609664)*1431655766/2^32=(g/19770609664)/3 :=
  scaled_floor (d:=2) (by decide) (by decide) (by omega)
 rw [u3,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u2_nat p]
 omega
theorem u4_nat : (u4 s).toNat=((g/19770609664)/3)*2:=by
 have hg:=p.gBound
 rw [u4,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u3_nat p]
 omega
theorem u5_nat : (u5 s).toNat=(g/19770609664)-((g/19770609664)/3):=by
 have hg:=p.gBound
 rw [u5,sub32] <;> rw [u1_nat p,u3_nat p]
 all_goals omega
theorem u6_nat : (u6 s).toNat=(g/19770609664)%3:=by
 have hg:=p.gBound
 rw [u6,sub32] <;> rw [u5_nat p,u4_nat p]
 all_goals omega
theorem u7_nat : (u7 s).toNat=f*0xe47ee74b6150517/0x10000000000000000:=by
 have hf:=p.fBound
 rw [u7,mulhu_toNat,p.fReg,const0 p.data]
 omega
theorem u8_nat : (u8 s).toNat=f/38495658240:=by
 have hf:=p.fBound
 have floor : f*0xe47ee74b6150517/2^95=f/38495658240 :=
  scaled_floor (d:=1956312832) (by decide) (by decide) (by omega)
 rw [u8,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u7_nat p]
 omega
theorem u9_nat : (u9 s).toNat=(f/38495658240)*38495658240:=by
 have hf:=p.fBound
 rw [u9,BitVec.toNat_mul,u8_nat p,show (38495658240#64).toNat=38495658240 from rfl]
 omega
theorem u10_nat : (u10 s).toNat=f%38495658240:=by
 have hf:=p.fBound
 rw [u10,BitVec.toNat_sub,p.fReg,u9_nat p]
 omega
theorem u11_nat : (u11 s).toNat=g*0xde7429cb3ba9e3/0x10000000000000000:=by
 have hg:=p.gBound
 rw [u11,mulhu_toNat,p.gReg,const26 p.data]
 omega
theorem u12_nat : (u12 s).toNat=g/19770609664:=by
 have hg:=p.gBound
 have floor : g*0xde7429cb3ba9e3/2^90=g/19770609664 :=
  scaled_floor (d:=527478784) (by decide) (by decide) (by omega)
 rw [u12,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u11_nat p]
 omega
theorem u13_nat : (u13 s).toNat=(f%38495658240)/5265:=by
 have hf:=p.fBound
 have floor : (f%38495658240)*0xc728e45561c7f/2^64=(f%38495658240)/5265 :=
  scaled_floor (d:=4079) (by decide) (by decide) (by omega)
 rw [u13,mulhu_toNat,u10_nat p,const19 p.data]
 omega
theorem u14_nat : (u14 s).toNat=((f%38495658240)/5265)*82595525:=by
 have hf:=p.fBound
 rw [u14,BitVec.toNat_mul,u13_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u15_nat : (u15 s).toNat=((f%38495658240)/5265)/52:=by
 have hf:=p.fBound
 have floor : ((f%38495658240)/5265)*82595525/2^32=((f%38495658240)/5265)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u15,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u14_nat p]
 omega
theorem u16_nat : (u16 s).toNat=(((f%38495658240)/5265)/52)*52:=by
 have hf:=p.fBound
 rw [u16,BitVec.toNat_mul,u15_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u17_nat : (u17 s).toNat=((f%38495658240)/5265)%52:=by
 have hf:=p.fBound
 rw [u17,sub32] <;> rw [u13_nat p,u16_nat p]
 all_goals omega
theorem u18_nat : (u18 s).toNat=(f%38495658240)/273780:=by
 have hf:=p.fBound
 have floor : (f%38495658240)*67377982590802/2^64=(f%38495658240)/273780 :=
  scaled_floor (d:=219944) (by decide) (by decide) (by omega)
 rw [u18,mulhu_toNat,u10_nat p,const5 p.data]
 omega
theorem u19_nat : (u19 s).toNat=((f%38495658240)/273780)*82595525:=by
 have hf:=p.fBound
 rw [u19,BitVec.toNat_mul,u18_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u20_nat : (u20 s).toNat=((f%38495658240)/273780)/52:=by
 have hf:=p.fBound
 have floor : ((f%38495658240)/273780)*82595525/2^32=((f%38495658240)/273780)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u20,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u19_nat p]
 omega
theorem u21_nat : (u21 s).toNat=(((f%38495658240)/273780)/52)*52:=by
 have hf:=p.fBound
 rw [u21,BitVec.toNat_mul,u20_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u22_nat : (u22 s).toNat=((f%38495658240)/273780)%52:=by
 have hf:=p.fBound
 rw [u22,sub32] <;> rw [u18_nat p,u21_nat p]
 all_goals omega
theorem u23_nat : (u23 s).toNat=(((f%38495658240)/5265)%52)*52:=by
 have hf:=p.fBound
 rw [u23,BitVec.toNat_mul,u17_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u24_nat : (u24 s).toNat=((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52):=by
 have hf:=p.fBound
 rw [u24,BitVec.toNat_add,u23_nat p,u22_nat p]
 omega
theorem u25_nat : (u25 s).toNat=(((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))*2:=by
 have hf:=p.fBound
 rw [u25,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u24_nat p]
 omega
theorem u26_nat : (u26 s).toNat=(((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))+((g/19770609664)%3):=by
 have hf:=p.fBound
 have hg:=p.gBound
 rw [u26,BitVec.toNat_add,u24_nat p,u6_nat p]
 omega
theorem u27_nat : (u27 s).toNat=((((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))*2)+((((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))+((g/19770609664)%3)):=by
 have hf:=p.fBound
 have hg:=p.gBound
 rw [u27,BitVec.toNat_add,u25_nat p,u26_nat p]
 omega
theorem u28_nat : (u28 s).toNat=a*8112:=by
 have ha:=p.aBound
 rw [u28,BitVec.toNat_mul,p.aReg,show (8112#64).toNat=8112 from rfl]
 omega
theorem u29_nat : (u29 s).toNat=(a*8112)+(((((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))*2)+((((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))+((g/19770609664)%3))):=by
 have hf:=p.fBound
 have hg:=p.gBound
 have ha:=p.aBound
 rw [u29,add32] <;> rw [u28_nat p,u27_nat p]
 all_goals omega
theorem u30_nat : (u30 s).toNat=((a*8112)+(((((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))*2)+((((((f%38495658240)/5265)%52)*52)+(((f%38495658240)/273780)%52))+((g/19770609664)%3))))*4:=by
 have hf:=p.fBound
 have hg:=p.gBound
 have ha:=p.aBound
 rw [u30,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u29_nat p]
 omega
theorem u31_nat : (u31 s).toNat=16574724 + 4*(8112*a+whichRoot (f%38495658240) (g/19770609664%3)):=by
 have hf:=p.fBound
 have hg:=p.gBound
 have hh:=p.hBound
 have ha:=p.aBound
 have hw:=p.wBound
 rw [u31,BitVec.toNat_add,u30_nat p,show (16574724#64).toNat=16574724 from rfl]
 unfold whichRoot
 rw [Nat.div_div_eq_div_mul,show 5265*52=273780 by rfl]
 omega
theorem u32_nat : (u32 s).toNat=(g/19770609664)*19770609664:=by
 have hg:=p.gBound
 rw [u32,BitVec.toNat_mul,u12_nat p,show (19770609664#64).toNat=19770609664 from rfl]
 omega
theorem u33_nat : (u33 s).toNat=g%19770609664:=by
 have hg:=p.gBound
 rw [u33,BitVec.toNat_sub,p.gReg,u32_nat p]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u43_nat : (u43 s).toNat=(f%38495658240)/14236560:=by
 have hf:=p.fBound
 have floor : (f%38495658240)*1295730434439/2^64=(f%38495658240)/14236560 :=
  scaled_floor (d:=7338224) (by decide) (by decide) (by omega)
 rw [u43,mulhu_toNat,u10_nat p,show (1295730434439#64).toNat=1295730434439 from rfl]
 omega
theorem u44_nat : (u44 s).toNat=((f%38495658240)/14236560)*10083:=by
 have hf:=p.fBound
 rw [u44,BitVec.toNat_mul,u43_nat p,show (10083#64).toNat=10083 from rfl]
 omega
theorem u45_nat : (u45 s).toNat=((f%38495658240)/14236560)/52:=by
 have hf:=p.fBound
 have floor : ((f%38495658240)/14236560)*10083/2^19=((f%38495658240)/14236560)/52 :=
  scaled_floor (d:=28) (by decide) (by decide) (by omega)
 rw [u45,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u44_nat p]
 omega
theorem u46_nat : (u46 s).toNat=(((f%38495658240)/14236560)/52)*52:=by
 have hf:=p.fBound
 rw [u46,BitVec.toNat_mul,u45_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u47_nat : (u47 s).toNat=((f%38495658240)/14236560)%52:=by
 have hf:=p.fBound
 rw [u47,BitVec.toNat_sub,u43_nat p,u46_nat p]
 omega
theorem u48_nat : (u48 s).toNat=((f%38495658240)/14236560)%52:=by
 have hf:=p.fBound
 rw [u48,BitVec.toNat_and,show (65535#64).toNat=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,u47_nat p]
 omega
theorem u49_nat : (u49 s).toNat=(((f%38495658240)/14236560)%52)*2:=by
 have hf:=p.fBound
 rw [u49,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u48_nat p]
 omega
theorem u50_nat : (u50 s).toNat=16639976+2*((f%38495658240)/14236560%52):=by
 have hf:=p.fBound
 rw [u50,BitVec.toNat_add,u49_nat p,show (16639976#64).toNat=16639976 from rfl]
 omega
theorem u56_nat : (u56 s).toNat=(f%38495658240)/740301120:=by
 have hf:=p.fBound
 have floor : (f%38495658240)*24917892970/2^64=(f%38495658240)/740301120 :=
  scaled_floor (d:=21574784) (by decide) (by decide) (by omega)
 rw [u56,mulhu_toNat,u10_nat p,show (24917892970#64).toNat=24917892970 from rfl]
 omega
theorem u57_nat : (u57 s).toNat=((f%38495658240)/740301120)*2:=by
 have hf:=p.fBound
 rw [u57,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u56_nat p]
 omega
theorem u58_nat : (u58 s).toNat=16639976+2*((f%38495658240)/740301120%52):=by
 have hf:=p.fBound
 rw [u58,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u57_nat p]
 omega
theorem u64_nat : (u64 s).toNat=(g%19770609664)*0x4ec4ec4ec4ec4ec5/0x10000000000000000:=by
 have hg:=p.gBound
 rw [u64,mulhu_toNat,u33_nat p,const23 p.data]
 omega
theorem u65_nat : (u65 s).toNat=(g%19770609664)/52:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*0x4ec4ec4ec4ec4ec5/2^68=(g%19770609664)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u65,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u64_nat p]
 omega
theorem u66_nat : (u66 s).toNat=((g%19770609664)/52)*52:=by
 have hg:=p.gBound
 rw [u66,BitVec.toNat_mul,u65_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u67_nat : (u67 s).toNat=(g%19770609664)%52:=by
 have hg:=p.gBound
 rw [u67,BitVec.toNat_sub,u33_nat p,u66_nat p]
 omega
theorem u68_nat : (u68 s).toNat=((g%19770609664)%52)*2:=by
 have hg:=p.gBound
 rw [u68,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u67_nat p]
 omega
theorem u69_nat : (u69 s).toNat=16639976+2*((g%19770609664)/1%52):=by
 have hg:=p.gBound
 rw [u69,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u68_nat p]
 omega
theorem u75_nat : (u75 s).toNat=((g%19770609664)*0x4ec4ec4ec4ec4ec5/0x10000000000000000)*268435456:=by
 have hg:=p.gBound
 rw [u75,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u64_nat p]
 omega
theorem u76_nat : (u76 s).toNat=(g%19770609664)/52:=by
 have hg:=p.gBound
 rw [u76,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u75_nat p]
 omega
theorem u77_nat : (u77 s).toNat=((g%19770609664)/52)*1321528399:=by
 have hg:=p.gBound
 rw [u77,BitVec.toNat_mul,u76_nat p,show (1321528399#64).toNat=1321528399 from rfl]
 omega
theorem u78_nat : (u78 s).toNat=((g%19770609664)/52)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/52)*1321528399/2^36=((g%19770609664)/52)/52 :=
  scaled_floor (d:=12) (by decide) (by decide) (by omega)
 rw [u78,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u77_nat p]
 omega
theorem u79_nat : (u79 s).toNat=(((g%19770609664)/52)/52)*52:=by
 have hg:=p.gBound
 rw [u79,BitVec.toNat_mul,u78_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u80_nat : (u80 s).toNat=((g%19770609664)/52)%52:=by
 have hg:=p.gBound
 rw [u80,sub32] <;> rw [u65_nat p,u79_nat p]
 all_goals omega
theorem u81_nat : (u81 s).toNat=(((g%19770609664)/52)%52)*4294967296:=by
 have hg:=p.gBound
 rw [u81,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u80_nat p]
 omega
theorem u82_nat : (u82 s).toNat=(((g%19770609664)/52)%52)*2:=by
 have hg:=p.gBound
 rw [u82,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u81_nat p]
 omega
theorem u83_nat : (u83 s).toNat=16639976+2*((g%19770609664)/52%52):=by
 have hg:=p.gBound
 rw [u83,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u82_nat p]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u89_nat : (u89 s).toNat=(g%19770609664)/2704:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*6822020737318622/2^64=(g%19770609664)/2704 :=
  scaled_floor (d:=2272) (by decide) (by decide) (by omega)
 rw [u89,mulhu_toNat,u33_nat p,const20 p.data]
 omega
theorem u90_nat : (u90 s).toNat=((g%19770609664)/2704)*82595525:=by
 have hg:=p.gBound
 rw [u90,BitVec.toNat_mul,u89_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u91_nat : (u91 s).toNat=((g%19770609664)/2704)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/2704)*82595525/2^32=((g%19770609664)/2704)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u91,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u90_nat p]
 omega
theorem u92_nat : (u92 s).toNat=(((g%19770609664)/2704)/52)*52:=by
 have hg:=p.gBound
 rw [u92,BitVec.toNat_mul,u91_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u93_nat : (u93 s).toNat=((g%19770609664)/2704)%52:=by
 have hg:=p.gBound
 rw [u93,sub32] <;> rw [u89_nat p,u92_nat p]
 all_goals omega
theorem u94_nat : (u94 s).toNat=(((g%19770609664)/2704)%52)*4294967296:=by
 have hg:=p.gBound
 rw [u94,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u93_nat p]
 omega
theorem u95_nat : (u95 s).toNat=(((g%19770609664)/2704)%52)*2:=by
 have hg:=p.gBound
 rw [u95,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u94_nat p]
 omega
theorem u96_nat : (u96 s).toNat=16639976+2*((g%19770609664)/2704%52):=by
 have hg:=p.gBound
 rw [u96,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u95_nat p]
 omega
theorem u102_nat : (u102 s).toNat=(g%19770609664)/140608:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*0x7751aeaad271/2^64=(g%19770609664)/140608 :=
  scaled_floor (d:=61760) (by decide) (by decide) (by omega)
 rw [u102,mulhu_toNat,u33_nat p,const24 p.data]
 omega
theorem u103_nat : (u103 s).toNat=((g%19770609664)/140608)*82595525:=by
 have hg:=p.gBound
 rw [u103,BitVec.toNat_mul,u102_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u104_nat : (u104 s).toNat=((g%19770609664)/140608)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/140608)*82595525/2^32=((g%19770609664)/140608)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u104,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u103_nat p]
 omega
theorem u105_nat : (u105 s).toNat=(((g%19770609664)/140608)/52)*52:=by
 have hg:=p.gBound
 rw [u105,BitVec.toNat_mul,u104_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u106_nat : (u106 s).toNat=((g%19770609664)/140608)%52:=by
 have hg:=p.gBound
 rw [u106,sub32] <;> rw [u102_nat p,u105_nat p]
 all_goals omega
theorem u107_nat : (u107 s).toNat=(((g%19770609664)/140608)%52)*4294967296:=by
 have hg:=p.gBound
 rw [u107,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u106_nat p]
 omega
theorem u108_nat : (u108 s).toNat=(((g%19770609664)/140608)%52)*2:=by
 have hg:=p.gBound
 rw [u108,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u107_nat p]
 omega
theorem u109_nat : (u109 s).toNat=16639976+2*((g%19770609664)/140608%52):=by
 have hg:=p.gBound
 rw [u109,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u108_nat p]
 omega
theorem u115_nat : (u115 s).toNat=(g%19770609664)/7311616:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*2522936663210/2^64=(g%19770609664)/7311616 :=
  scaled_floor (d:=3295744) (by decide) (by decide) (by omega)
 rw [u115,mulhu_toNat,u33_nat p,show (2522936663210#64).toNat=2522936663210 from rfl]
 omega
theorem u116_nat : (u116 s).toNat=((g%19770609664)/7311616)*10083:=by
 have hg:=p.gBound
 rw [u116,BitVec.toNat_mul,u115_nat p,show (10083#64).toNat=10083 from rfl]
 omega
theorem u117_nat : (u117 s).toNat=((g%19770609664)/7311616)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/7311616)*10083/2^19=((g%19770609664)/7311616)/52 :=
  scaled_floor (d:=28) (by decide) (by decide) (by omega)
 rw [u117,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u116_nat p]
 omega
theorem u118_nat : (u118 s).toNat=(((g%19770609664)/7311616)/52)*52:=by
 have hg:=p.gBound
 rw [u118,BitVec.toNat_mul,u117_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u119_nat : (u119 s).toNat=((g%19770609664)/7311616)%52:=by
 have hg:=p.gBound
 rw [u119,BitVec.toNat_sub,u115_nat p,u118_nat p]
 omega
theorem u120_nat : (u120 s).toNat=((g%19770609664)/7311616)%52:=by
 have hg:=p.gBound
 rw [u120,BitVec.toNat_and,show (65535#64).toNat=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,u119_nat p]
 omega
theorem u121_nat : (u121 s).toNat=(((g%19770609664)/7311616)%52)*2:=by
 have hg:=p.gBound
 rw [u121,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u120_nat p]
 omega
theorem u122_nat : (u122 s).toNat=16639976+2*((g%19770609664)/7311616%52):=by
 have hg:=p.gBound
 rw [u122,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u121_nat p]
 omega
theorem u128_nat : (u128 s).toNat=(g%19770609664)/380204032:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*48518012755/2^64=(g%19770609664)/380204032 :=
  scaled_floor (d:=368876544) (by decide) (by decide) (by omega)
 rw [u128,mulhu_toNat,u33_nat p,show (48518012755#64).toNat=48518012755 from rfl]
 omega
theorem u129_nat : (u129 s).toNat=((g%19770609664)/380204032)*2:=by
 have hg:=p.gBound
 rw [u129,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u128_nat p]
 omega
theorem u130_nat : (u130 s).toNat=16639976+2*((g%19770609664)/380204032%52):=by
 have hg:=p.gBound
 rw [u130,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u129_nat p]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u136_nat : (u136 s).toNat=h*0x699a6180d692163/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u136,mulhu_toNat,p.hReg,const17 p.data]
 omega
theorem u137_nat : (u137 s).toNat=h/1301467648:=by
 have hh:=p.hBound
 have floor : h*0x699a6180d692163/2^89=h/1301467648 :=
  scaled_floor (d:=249116160) (by decide) (by decide) (by omega)
 rw [u137,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u136_nat p]
 omega
theorem u138_nat : (u138 s).toNat=(h/1301467648)*1301467648:=by
 have hh:=p.hBound
 rw [u138,BitVec.toNat_mul,u137_nat p,show (1301467648#64).toNat=1301467648 from rfl]
 omega
theorem u139_nat : (u139 s).toNat=h%1301467648:=by
 have hh:=p.hBound
 rw [u139,BitVec.toNat_sub,p.hReg,u138_nat p]
 omega
theorem u140_nat : (u140 s).toNat=(h%1301467648)/256:=by
 have hh:=p.hBound
 rw [u140,shr32] <;> rw [u139_nat p]
 all_goals omega
theorem u141_nat : (u141 s).toNat=((h%1301467648)/256)*601515:=by
 have hh:=p.hBound
 rw [u141,BitVec.toNat_mul,u140_nat p,show (601515#64).toNat=601515 from rfl]
 omega
theorem u142_nat : (u142 s).toNat=(h%1301467648)/7311616:=by
 have hh:=p.hBound
 have floor : ((h%1301467648)/256)*601515/2^34=((h%1301467648)/256)/28561 :=
  scaled_floor (d:=731) (by decide) (by decide) (by omega)
 rw [u142,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u141_nat p]
 omega
theorem u143_nat : (u143 s).toNat=((h%1301467648)/7311616)*7311616:=by
 have hh:=p.hBound
 rw [u143,BitVec.toNat_mul,u142_nat p,show (7311616#64).toNat=7311616 from rfl]
 omega
theorem u144_nat : (u144 s).toNat=(h%1301467648)%7311616:=by
 have hh:=p.hBound
 rw [u144,sub32] <;> rw [u139_nat p,u143_nat p]
 all_goals omega
theorem u145_nat : (u145 s).toNat=((h%1301467648)%7311616)*4294967296:=by
 have hh:=p.hBound
 rw [u145,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u144_nat p]
 omega
theorem u146_nat : (u146 s).toNat=(h%1301467648)%7311616:=by
 have hh:=p.hBound
 rw [u146,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u145_nat p]
 omega
theorem u147_nat : (u147 s).toNat=((h%1301467648)%7311616)*1321528399:=by
 have hh:=p.hBound
 rw [u147,BitVec.toNat_mul,u146_nat p,show (1321528399#64).toNat=1321528399 from rfl]
 omega
theorem u148_nat : (u148 s).toNat=((h%1301467648)%7311616)/52:=by
 have hh:=p.hBound
 have floor : ((h%1301467648)%7311616)*1321528399/2^36=((h%1301467648)%7311616)/52 :=
  scaled_floor (d:=12) (by decide) (by decide) (by omega)
 rw [u148,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u147_nat p]
 omega
theorem u149_nat : (u149 s).toNat=(((h%1301467648)%7311616)/52)*52:=by
 have hh:=p.hBound
 rw [u149,BitVec.toNat_mul,u148_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u150_nat : (u150 s).toNat=((h%1301467648)%7311616)%52:=by
 have hh:=p.hBound
 rw [u150,sub32] <;> rw [u144_nat p,u149_nat p]
 all_goals omega
theorem u151_nat : (u151 s).toNat=(((h%1301467648)%7311616)%52)*2:=by
 have hh:=p.hBound
 rw [u151,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u150_nat p]
 omega
theorem u152_nat : (u152 s).toNat=16639976+2*(((h%1301467648)%7311616)/1%52):=by
 have hh:=p.hBound
 rw [u152,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u151_nat p]
 omega
theorem u158_nat : (u158 s).toNat=(((h%1301467648)%7311616)/52)*82595525:=by
 have hh:=p.hBound
 rw [u158,BitVec.toNat_mul,u148_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u159_nat : (u159 s).toNat=(((h%1301467648)%7311616)/52)/52:=by
 have hh:=p.hBound
 have floor : (((h%1301467648)%7311616)/52)*82595525/2^32=(((h%1301467648)%7311616)/52)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u159,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u158_nat p]
 omega
theorem u160_nat : (u160 s).toNat=((((h%1301467648)%7311616)/52)/52)*52:=by
 have hh:=p.hBound
 rw [u160,BitVec.toNat_mul,u159_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u161_nat : (u161 s).toNat=(((h%1301467648)%7311616)/52)%52:=by
 have hh:=p.hBound
 rw [u161,sub32] <;> rw [u148_nat p,u160_nat p]
 all_goals omega
theorem u162_nat : (u162 s).toNat=((((h%1301467648)%7311616)/52)%52)*4294967296:=by
 have hh:=p.hBound
 rw [u162,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u161_nat p]
 omega
theorem u163_nat : (u163 s).toNat=((((h%1301467648)%7311616)/52)%52)*2:=by
 have hh:=p.hBound
 rw [u163,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u162_nat p]
 omega
theorem u164_nat : (u164 s).toNat=16639976+2*(((h%1301467648)%7311616)/52%52):=by
 have hh:=p.hBound
 rw [u164,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u163_nat p]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u170_nat : (u170 s).toNat=(((h%1301467648)%7311616)*4294967296)*0x60f25deb00000000/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u170,mulhu_toNat,u145_nat p,show (0x60f25deb00000000#64).toNat=0x60f25deb00000000 from rfl]
 omega
theorem u171_nat : (u171 s).toNat=((h%1301467648)%7311616)/2704:=by
 have hh:=p.hBound
 have floor : ((h%1301467648)%7311616)*0x60f25deb00000000/2^74=((h%1301467648)%7311616)/2704 :=
  scaled_floor (d:=2405181685760) (by decide) (by decide) (by omega)
 rw [u171,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u170_nat p]
 omega
theorem u172_nat : (u172 s).toNat=(((h%1301467648)%7311616)/2704)*281474976710656:=by
 have hh:=p.hBound
 rw [u172,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u171_nat p]
 omega
theorem u173_nat : (u173 s).toNat=((((h%1301467648)%7311616)/2704)*281474976710656)*1321533440/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u173,mulhu_toNat,u172_nat p,show (1321533440#64).toNat=1321533440 from rfl]
 omega
theorem u174_nat : (u174 s).toNat=(((h%1301467648)%7311616)/2704)/52:=by
 have hh:=p.hBound
 have floor : (((h%1301467648)%7311616)/2704)*1321533440/2^36=(((h%1301467648)%7311616)/2704)/52 :=
  scaled_floor (d:=262144) (by decide) (by decide) (by omega)
 rw [u174,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u173_nat p]
 omega
theorem u175_nat : (u175 s).toNat=((((h%1301467648)%7311616)/2704)/52)*52:=by
 have hh:=p.hBound
 rw [u175,BitVec.toNat_mul,u174_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u176_nat : (u176 s).toNat=(((h%1301467648)%7311616)/2704)%52:=by
 have hh:=p.hBound
 rw [u176,BitVec.toNat_sub,u171_nat p,u175_nat p]
 omega
theorem u177_nat : (u177 s).toNat=(((h%1301467648)%7311616)/2704)%52:=by
 have hh:=p.hBound
 rw [u177,BitVec.toNat_and,show (65535#64).toNat=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,u176_nat p]
 omega
theorem u178_nat : (u178 s).toNat=((((h%1301467648)%7311616)/2704)%52)*2:=by
 have hh:=p.hBound
 rw [u178,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u177_nat p]
 omega
theorem u179_nat : (u179 s).toNat=16639976+2*(((h%1301467648)%7311616)/2704%52):=by
 have hh:=p.hBound
 rw [u179,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u178_nat p]
 omega
theorem u185_nat : (u185 s).toNat=(((h%1301467648)%7311616)*4294967296)*0x7751aeab00000000/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u185,mulhu_toNat,u145_nat p,show (0x7751aeab00000000#64).toNat=0x7751aeab00000000 from rfl]
 omega
theorem u186_nat : (u186 s).toNat=((h%1301467648)%7311616)/70304:=by
 have hh:=p.hBound
 have floor : ((h%1301467648)%7311616)*0x7751aeab00000000/2^79=((h%1301467648)%7311616)/70304 :=
  scaled_floor (d:=53738630807552) (by decide) (by decide) (by omega)
 rw [u186,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u185_nat p]
 omega
theorem u187_nat : (u187 s).toNat=((h%1301467648)%7311616)/140608*2:=by
 have hh:=p.hBound
 rw [u187,clear_low,u186_nat p]
 omega
theorem u188_nat : (u188 s).toNat=16639976+2*(((h%1301467648)%7311616)/140608%52):=by
 have hh:=p.hBound
 rw [u188,BitVec.toNat_add,show (16639976#64).toNat=16639976 from rfl,u187_nat p]
 omega
theorem u194_nat : (u194 s).toNat=((h%1301467648)/7311616)*2:=by
 have hh:=p.hBound
 rw [u194,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u142_nat p]
 omega
theorem u195_nat : (u195 s).toNat=16639620+2*((h%1301467648)/7311616):=by
 have hh:=p.hBound
 rw [u195,BitVec.toNat_add,u194_nat p,show (16639620#64).toNat=16639620 from rfl]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
def index (f g h : Nat):=whichOrdinary (f%38495658240) (g%19770609664) (h%1301467648)
def indexed (f g h j : Nat) :=
 if j<2 then (f%38495658240)/(5265*2704*52^j)%52
 else if j<8 then (g%19770609664)/52^(j-2)%52
 else ((h%1301467648)%7311616)/52^(j-8)%52
theorem inner {v x n i : Nat} (h : v%52^n=x) (hi : i<n) :
    v/52^i%52=x/52^i%52:=by
  have dv : 52^i*52 ∣ 52^n:=by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow 52 hi
  rw [← h,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv]
theorem index_match (f g h j : Nat) :
   index f g h / 52^j % 52=indexed f g h j:=by
 let A:=(f%38495658240)/5265/2704
 let B:=g%19770609664
 let C:=(h%1301467648)%7311616
 have ha : A<52^2:=by unfold A;omega
 have hb : B<52^6:=by unfold B;omega
 have lo : index f g h % 52^2=A:=takeLow ha (B+52^6*C)
 have mid : index f g h / 52^2=B+52^6*C:=takeHigh ha (B+52^6*C)
 unfold indexed
 split
 · rename_i lt
   rw [inner lo lt]
   unfold A
   rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_assoc]
 next ge =>
   split
   · rename_i lt
     have low : (B+52^6*C)%52^6=B:=takeLow hb C
     have e : 52^j=52^2*52^(j-2):=by rw [←Nat.pow_add,show 2+(j-2)=j by omega]
     rw [e,←Nat.div_div_eq_div_mul,mid,inner low (by omega)]
   · rename_i ge'
     have high : (B+52^6*C)/52^6=C:=takeHigh hb C
     have e : 52^j=52^2*52^6*52^(j-8):=by
       rw [←Nat.pow_add,←Nat.pow_add,show 2+6+(j-8)=j by omega]
     rw [e,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,mid,high]
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
def strip (d : Draw) (i : Nat) :=
 if i=0 then rootWord (guard d) d.root.val
 else if i=13 then terminalWord d else ordinaryTriple d (i-1)
def payload (d : Draw) : Payload:=fun i=>word (foldDigits (strip d i))
def Short (xs : List Nat) := ∀ k < xs.length,xs.getD k 0 < 16
theorem fold_spec {xs : List Nat} (h : Short xs) :
    foldDigits xs < 16^xs.length ∧ ∀ i < xs.length,foldDigits xs / 16^i % 16=xs.getD i 0:=by
  induction xs with
  | nil=>simp [foldDigits]
  | cons x xs ih =>
    have hx:=h 0 (by simp)
    rw [List.getD_cons_zero] at hx
    have th : Short xs:=by
      intro k hk
      exact h (k+1) (by simp [hk])
    obtain ⟨b,a⟩:=ih th
    simp only [foldDigits,List.length_cons]
    refine ⟨?_,?_⟩
    · rw [Nat.pow_succ];omega
    intro i hi
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,List.getD_cons_zero]
    | succ i =>
      have div : (x+16*foldDigits xs)/16=foldDigits xs:=by omega
      rw [Nat.pow_succ,Nat.mul_comm _ 16,← Nat.div_div_eq_div_mul,div,List.getD_cons_succ]
      exact a i (by omega)
theorem root_len (d : Draw) :
  (strip d 0).length=6∧Short (strip d 0):=by
 refine ⟨(rootWord_spec _ d.root).1,?_⟩
 intro k _
 exact Nat.lt_of_le_of_lt (rootDigit_le d k) (by decide)
def nice (n : Nat) (xs : List Nat) :=
 xs.length == n && (List.range n).all (fun k=>decide (xs.getD k 0 < 16))
theorem nice_ok {xs : List Nat} {n : Nat} (h : nice n xs=true) :
    xs.length=n∧Short xs:=by
  simp only [nice,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,fun i hi=>of_decide_eq_true (List.all_eq_true.mp h.2 i
    (List.mem_range.mpr (by rw [← h.1];exact hi)))⟩
theorem triple_len (d : Draw) (j : Nat) :
  (ordinaryTriple d j).length=3∧Short (ordinaryTriple d j):=by
 have h : (List.range 52).all (fun i=>nice 3 (c52List.getD i []))=true:=by decide +kernel
 exact nice_ok (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
theorem last_len (d : Draw) :
  (terminalWord d).length=4∧Short (terminalWord d):=by
 have h : (List.range 178).all (fun i=>nice 4 (c178List.getD i []))=true:=by decide +kernel
 exact nice_ok (List.all_eq_true.mp h _ (List.mem_range.mpr d.terminal.isLt))
theorem fold_lt {xs : List Nat} {n : Nat} (h : xs.length=n∧Short xs) :
    foldDigits xs < 16^n:=h.1 ▸ (fold_spec h.2).1
variable {s : MachineState} {r : Reg}
theorem root_read (h : Data s) (d : Draw) (a : s.getReg r=rootAddr (guard d) d.root.val) :
  Check s .w r (payload d 0):=by
 obtain ⟨ac,eq⟩:=root_entry h (guard d) (by unfold A156.Sampling.guard;omega) d.root
 unfold Check
 rw [a]
 refine ⟨ac,?_⟩
 have b : foldDigits (rootWord (guard d) d.root.val) < 16^6:=fold_lt (root_len d)
 apply BitVec.eq_of_toNat_eq
 rw [LoadKind.read,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,eq]
 rw [decide_eq_false (by omega : ¬ 2^(32-1) ≤ foldDigits (rootWord (guard d) d.root.val))]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 change _=(word (foldDigits (rootWord (guard d) d.root.val))).toNat
 rw [word_num (by omega)];omega
theorem read_half {w : BitVec 16} {p : Nat} (e : w.toNat=p) :
    w.zeroExtend 64=word p:=by
  subst p
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,word_num (by omega)];omega
theorem triple_read (h : Data s) (d : Draw) (j : Nat) (hj : j < 12)
  (a : s.getReg r=tripleAddr (d.ordinary.val / 52^j % 52)) :
  Check s .hu r (payload d (j+1)):=by
 obtain ⟨ac,eq⟩:=triple_entry h _ (Nat.mod_lt (d.ordinary.val / 52^j) (by decide))
 unfold Check
 rw [a,payload,strip,if_neg (by omega),if_neg (by omega)]
 exact ⟨ac,read_half eq⟩
theorem last_read (h : Data s) (d : Draw) (a : s.getReg r=lastAddr d.terminal.val) :
  Check s .hu r (payload d 13):=by
 obtain ⟨ac,eq⟩:=last_entry h _ d.terminal.isLt
 unfold Check
 rw [a]
 exact ⟨ac,read_half eq⟩
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
theorem select_rows {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
    (d : Draw) (gEq : guard d=a)
    (rEq : d.root.val=whichRoot (f%38495658240) (g/19770609664%3))
    (oEq : d.ordinary.val=index f g h)
    (tEq : d.terminal.val=(h%1301467648)/7311616) :
    Contract s (payload d):=by
  constructor
  · apply root_read (r:=.x16) ((mark0 s (payload d)).static p.data) d
    rw [pick0,rootAddr,gEq,rEq]
    exact asWord (u31_nat p)
  · apply triple_read (r:=.x15) ((mark1 s (payload d)).static p.data) d 0 (by decide)
    rw [pick1,tripleAddr,oEq,index_match]
    exact asWord (u50_nat p)
  · apply triple_read (r:=.x7) ((mark2 s (payload d)).static p.data) d 1 (by decide)
    rw [pick2,tripleAddr,oEq,index_match]
    exact asWord (u58_nat p)
  · apply triple_read (r:=.x30) ((mark3 s (payload d)).static p.data) d 2 (by decide)
    rw [pick3,tripleAddr,oEq,index_match]
    exact asWord (u69_nat p)
  · apply triple_read (r:=.x15) ((mark4 s (payload d)).static p.data) d 3 (by decide)
    rw [pick4,tripleAddr,oEq,index_match]
    exact asWord (u83_nat p)
  · apply triple_read (r:=.x29) ((mark5 s (payload d)).static p.data) d 4 (by decide)
    rw [pick5,tripleAddr,oEq,index_match]
    exact asWord (u96_nat p)
  · apply triple_read (r:=.x15) ((mark6 s (payload d)).static p.data) d 5 (by decide)
    rw [pick6,tripleAddr,oEq,index_match]
    exact asWord (u109_nat p)
  · apply triple_read (r:=.x17) ((mark7 s (payload d)).static p.data) d 6 (by decide)
    rw [pick7,tripleAddr,oEq,index_match]
    exact asWord (u122_nat p)
  · apply triple_read (r:=.x15) ((mark8 s (payload d)).static p.data) d 7 (by decide)
    rw [pick8,tripleAddr,oEq,index_match]
    exact asWord (u130_nat p)
  · apply triple_read (r:=.x17) ((mark9 s (payload d)).static p.data) d 8 (by decide)
    rw [pick9,tripleAddr,oEq,index_match]
    exact asWord (u152_nat p)
  · apply triple_read (r:=.x11) ((mark10 s (payload d)).static p.data) d 9 (by decide)
    rw [pick10,tripleAddr,oEq,index_match]
    exact asWord (u164_nat p)
  · apply triple_read (r:=.x10) ((mark11 s (payload d)).static p.data) d 10 (by decide)
    rw [pick11,tripleAddr,oEq,index_match]
    exact asWord (u179_nat p)
  · apply triple_read (r:=.x11) ((mark12 s (payload d)).static p.data) d 11 (by decide)
    rw [pick12,tripleAddr,oEq,index_match]
    exact asWord (u188_nat p)
  · apply last_read (r:=.x10) ((mark13 s (payload d)).static p.data) d
    rw [pick13,lastAddr,tEq]
    exact asWord (u195_nat p)
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
def nib (x : Word) (j : Nat) : Word :=
 if j=0 then x &&& 15 else (x <<< (60 - 4*j)) >>> (60 : Nat)
def value (q : Payload) (i : Nat) :=
 if i < 6 then nib (q 0) i else
 if i < 42 then nib (q ((i-6)/3 + 1)) ((i-6)%3)
 else if i=45 then q 13 >>> (12 : Nat) else nib (q 13) (i-42)
def pack (w : Word) (q : Payload) (start : Nat) : Nat→ Word
 | 0=>w
 | k+1=>StoreKind.b.merge (pack w q start k) k (value q (start+k))
def cell (k : Nat):=word (0xfcd368 + 8*k)
def packed (s : MachineState) (q : Payload) (k : Nat) :=
 (before14 s q).getMem (cell k)=pack (s.getMem (cell k)) q (8*k) (min 8 (46-8*k))
variable (s : MachineState) (q : Payload)
theorem stored (k : Nat) (hk : k<6) : packed s q k:=by
 have cases : k=0∨k=1∨k=2∨k=3∨k=4∨k=5:=by omega
 rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem kept_index : (before14 s q).getMem (word 0xfcd320) =
  StoreKind.w.merge (s.getMem (word 0xfcd320)) 4 ((before0 s q).getReg .x15):=rfl
theorem kept_u : (before14 s q).getReg .x10=value q 44:=rfl
theorem kept_v : (before14 s q).getReg .x15=value q 45:=rfl
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
private theorem mask32_getLsbD (k : Nat) (hk : k < 64) :
  (0xffffffff#64 : BitVec 64).getLsbD k=decide (k < 32):=by
 revert k; decide
private theorem mask8_getLsbD (k : Nat) (hk : k < 64) :
  (0xff#64 : BitVec 64).getLsbD k=decide (k < 8):=by
 revert k; decide
private theorem extractWord32_replaceWord32_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 2) (hp2 : p2 < 2)
   (hne : p1 ≠ p2) (v : BitVec 32) :
   extractWord32 (replaceWord32 w p1 v) p2=extractWord32 w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 32 + i < 64:=by omega
 by_cases hle : p1 * 32 ≤ p2 * 32 + i
 · have hbig : 32 ≤ p2 * 32 + i - p1 * 32 := by omega
   have hv : v.getLsbD (p2 * 32 + i - p1 * 32)=false:=BitVec.getLsbD_of_ge v _ hbig
   have hm:=mask32_getLsbD (p2 * 32 + i - p1 * 32) (by omega)
   simp [hlt,show ¬ (p2 * 32 + i < p1 * 32) by omega,show ¬ (p2 * 32 + i - p1 * 32 < 32) by omega,hm,hv]
 · simp [hlt,show p2 * 32 + i < p1 * 32 by omega]
private theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (hpos : pos < 8) (b : BitVec 8) :
  extractByte (replaceByte w pos b) pos=b:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractByte,replaceByte,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : pos * 8 + i < 64:=by omega
 have hsub : pos * 8 + i - pos * 8=i:=by omega
 have hi64 : i < 64:=by omega
 have hm:=mask8_getLsbD i hi64
 simp [hlt,hsub,hi,hi64,hm]
private theorem extractByte_replaceByte_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 8) (hp2 : p2 < 8)
   (hne : p1 ≠ p2) (b : BitVec 8) :
   extractByte (replaceByte w p1 b) p2=extractByte w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractByte,replaceByte,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 8 + i < 64:=by omega
 by_cases hle : p1 * 8 ≤ p2 * 8 + i
 · have hbig : 8 ≤ p2 * 8 + i - p1 * 8 := by omega
   have hb : b.getLsbD (p2 * 8 + i - p1 * 8)=false:=BitVec.getLsbD_of_ge b _ hbig
   have hm:=mask8_getLsbD (p2 * 8 + i - p1 * 8) (by omega)
   simp [hlt,show ¬ (p2 * 8 + i < p1 * 8) by omega,show ¬ (p2 * 8 + i - p1 * 8 < 8) by omega,hm,hb]
 · simp [hlt,show p2 * 8 + i < p1 * 8 by omega]
private theorem extractHalfword_replaceByte_high (w : Word) (j : Nat)
  (hj : j < 6) (b : BitVec 8) :
  extractHalfword (replaceByte w j b) 3=extractHalfword w 3:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractHalfword,replaceByte,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
  BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
  BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : 3*16+i<64:=by omega
 have hb : 8 ≤ 3*16+i-j*8:=by omega
 have hv:=BitVec.getLsbD_of_ge b _ hb
 have hm:=mask8_getLsbD (3*16+i-j*8) (by omega)
 simp [hlt,show ¬ (3*16+i < j*8) by omega,show ¬ (3*16+i-j*8 < 8) by omega,hm,hv]
theorem unpack (w : Word) (q : Payload) (start k i : Nat) (hk : k ≤ 8) (hi : i < k) :
   extractByte (pack w q start k) i=(value q (start+i)).truncate 8:=by
 induction k with
 | zero=>omega
 | succ k ih =>
   rw [pack,StoreKind.merge]
   by_cases he : i=k
   · subst i;apply extractByte_replaceByte_eq;omega
   rw [extractByte_replaceByte_ne _ _ _ (by omega) (by omega) (by omega)]
   exact ih (by omega) (by omega)
theorem high_cell (w : Word) (q : Payload) (k : Nat) (hk : k ≤ 6) :
  extractHalfword (pack w q 40 k) 3=extractHalfword w 3:=by
 induction k with
 | zero=>rfl
 | succ k ih =>
  rw [pack,StoreKind.merge,extractHalfword_replaceByte_high _ _ (by omega)]
  exact ih (by omega)
variable (s : MachineState) (q : Payload)
theorem owner_same : mapped (before14 s q)=mapped s:=by
 change (extractWord32 ((before14 s q).getMem (word 0xfcd320)) 0).zeroExtend 64 =
  (extractWord32 (s.getMem (word 0xfcd320)) 0).zeroExtend 64
 rw [kept_index,StoreKind.merge,extractWord32_replaceWord32_ne _ _ _ (by decide) (by decide) (by decide)]
theorem site_same : (before14 s q).getHalfword (word 0xfcd396)=s.getHalfword (word 0xfcd396):=by
 change extractHalfword ((before14 s q).getMem (cell 5)) 3=extractHalfword (s.getMem (cell 5)) 3
 have hs:=stored s q 5 (by decide)
 unfold packed at hs
 rw [hs]
 exact high_cell _ _ 6 (by decide)
theorem written (i : Nat) (hi : i<46) :
  (before14 s q).getByte (word (0xfcd368+i))=(value q i).truncate 8:=by
 have n : (word (0xfcd368+i)).toNat=0xfcd368+i:=word_num (by omega)
 have adr : alignToDword (word (0xfcd368+i))=cell (i/8):=by
  apply BitVec.eq_of_toNat_eq
  unfold cell
  rw [alignToDword_toNat,n,word_num (by omega)];omega
 have off : byteOffset (word (0xfcd368+i))=i%8:=by rw [byteOffset_eq,n];omega
 have hs:=stored s q (i/8) (by omega)
 unfold packed at hs
 rw [MachineState.getByte,adr,off,hs,unpack _ _ _ _ _ (by omega) (by omega),Nat.div_add_mod]
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
theorem nib_num (x : Word) (j : Nat) (hj : j<6) :
   (nib x j).toNat=x.toNat / 16^j % 16:=by
 by_cases hz : j=0
 · subst j
   rw [nib,if_pos rfl,BitVec.toNat_and,Nat.pow_zero,Nat.div_one]
   exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
 rw [nib,if_neg hz,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   Nat.shiftRight_eq_div_pow,show 2^64=2^60 * 16 by decide,Nat.mod_mul_right_div_self]
 have pw : 2^60=2^(60-4*j) * 16^j:=by
   have hh : j=1∨j=2∨j=3∨j=4∨j=5:=by omega
   rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
 rw [pw,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]
theorem nib_at {xs : List Nat} {j n : Nat} (h : xs.length=n∧Short xs) (hn : n≤6) (hj : j<n) :
    nib (word (foldDigits xs)) j=word (xs.getD j 0):=by
  have b:=fold_lt h
  have hb:=Nat.pow_le_pow_right (by decide : 0<16) hn
  have k : j < xs.length:=by omega
  have small:=h.2 _ k
  apply BitVec.eq_of_toNat_eq
  rw [nib_num _ _ (by omega),word_num (by omega),(fold_spec h.2).2 _ k,word_num (by omega)]
theorem from_root (d : Draw) (j : Nat) (hj : j<6) :
  value (payload d) j=word (rootDigit d j):=by
 rw [value,if_pos hj]
 exact nib_at (root_len d) (by decide) hj
theorem from_triple (d : Draw) (j : Nat) (lo : 6 ≤ j) (hi : j < 42) :
   value (payload d) j=word (ringDigit d (j-6)):=by
 rw [value,if_neg (by omega),if_pos hi,payload,strip,if_neg (by omega),if_neg (by omega),
   ringDigit,if_pos (by omega),Nat.add_sub_cancel]
 exact nib_at (triple_len d _) (by decide) (by omega)
theorem from_terminal (d : Draw) (j : Nat) (lo : 42 ≤ j) (hi : j < 45) :
  value (payload d) j=word ((terminalWord d).getD (j-42) 0):=by
 rw [value,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
 exact nib_at (last_len d) (by decide) (by omega)
theorem from_last (d : Draw) :
  value (payload d) 45=word (termDigit2 d):=by
 have h:=last_len d
 have b:=fold_lt h
 have e:=(fold_spec h.2).2 3 (by omega)
 have sm:=h.2 3 (by omega)
 change word (foldDigits (terminalWord d)) >>> (12:Nat)=word ((terminalWord d).getD 3 0)
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,word_num (by omega),word_num (by omega)]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Fts
variable {s : MachineState} {z : BitVec 256} {i : Nat}
structure Running (s : MachineState) (z : BitVec 256) (i : Nat) : Prop where
 pc : s.pc=if i=38 then 0x1680 else 0x163c
 sp : s.getReg .x2=word 0xfcd250
 cap : s.getReg .x5=2052
 sub : s.getReg .x6=63483
 count : s.getReg .x7=word i
 f : (s.getReg .x10).toNat=(splitOf z).v.f₁
 w2 : s.getReg .x11 = z.extractLsb' 128 64
 j : (s.getReg .x12).toNat=(splitOf z).v.f₃
 workspace : s.getReg .x13=word 0xfce360
 route : s.getReg .x14=word (readDraw z).route.val
 powers : s.getReg .x15=powAddr i
 guarded : s.getReg .x16=word (guard (readDraw z))
 sites : s.getReg .x17=siteAddr (i+1)
 countEnd : s.getReg .x28=38
 g : (s.getReg .x29).toNat=(splitOf z).v.f₂
 site : (s.getReg .x30).toNat%65536=ringSite (readDraw z) i
 chain : s.getReg .x31=word 0xfcd880
 stored : SiteRows s z i
 powersRead : Weights s
theorem Running.init (p : RingRegs s z) (w : s.getReg .x11 = z.extractLsb' 128 64)
  (a : PackedRows s z) (b : Weights s) : Running s z 0:=by
 refine ⟨p.pc,p.sp,p.cap,p.sub,p.count,p.f,w,p.j,p.workspace,p.route,p.powers,p.guarded,
  p.sites,p.countEnd,p.g,?_,p.chain,SiteRows.init a,b⟩
 have lim:=ringSite_lt (readDraw z) 0
 rw [p.site,word_num (by omega),Nat.mod_eq_of_lt (by omega)]
theorem Running.value (p : Running s z i) (hi : i < 38) :
  (answerStep s).toNat%65536=ringSite (readDraw z) (i+1):=by
 rw [answerStep,p.route,p.count,p.powers,p.cap,p.sub]
 exact updated_num _ _ hi _ _ (weight_read p.powersRead hi) p.site
theorem Running.next (p : Running s z i) (hi : i < 38) :
   Running (tick s) z (i+1):=by
 have t:=tick_state s
 have v:=p.value hi
 have out:=tick_mem hi p.sites
 refine ⟨?_,t.sp.trans p.sp,t.cap.trans p.cap,t.sub.trans p.sub,?_,?_,?_,?_,
   t.workspace.trans p.workspace,t.route.trans p.route,?_,t.guarded.trans p.guarded,
   ?_,t.countEnd.trans p.countEnd,?_,?_,t.chain.trans p.chain,p.stored.next hi p.sites v,
   p.powersRead.keep out⟩
 · rw [t.pc,p.count,p.countEnd]
   simp only [count_eq hi]
 · rw [t.count,p.count]
   exact word_add i 1
 · rw [t.f,p.f]
 · exact p.w2
 · rw [t.j,p.j]
 · rw [t.powers,p.powers,next_weight]
 · rw [t.sites,p.sites,next_site]
 · rw [t.g,p.g]
 · rw [t.site,v]
theorem Running.advance (p : Running s z i) (hi : i < 38) :
  Steps verifyImage s 17 17 (tick s)∧Running (tick s) z (i+1) ∧
  Entry.Outside 0xfcd398 0xfcd3e8 s (tick s):=by
 have pc : s.pc=0x163c:=p.pc.trans (if_neg (by omega))
 exact ⟨tick_run hi pc p.powers p.sites,p.next hi,tick_mem hi p.sites⟩
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Fts
variable {s : MachineState} {z : BitVec 256}
theorem run_to (base : Running s z 0) (n : Nat) (hn : n ≤ 38) :
  ∃ t,Steps verifyImage s (17*n) (17*n) t∧Running t z n ∧
   Entry.Outside 0xfcd398 0xfcd3e8 s t:=by
 induction n with
 | zero=>exact ⟨s,.refl s,base,fun _ _=>rfl⟩
 | succ n ih =>
  obtain ⟨t,walk,p,out⟩:=ih (by omega)
  obtain ⟨step,post,keep⟩:=p.advance hn
  exact ⟨tick t,walk.trans step,post,fun a h=>(keep a h).trans (out a h)⟩
theorem finish_ring (base : Running s z 0) :
  ∃ t,Steps verifyImage s 646 646 t∧Running t z 38 ∧
   Entry.Outside 0xfcd398 0xfcd3e8 s t:=run_to base 38 (by decide)
theorem ready_pc (p : Running s z 38) : s.pc=0x1680:=p.pc
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
variable {s : MachineState} {d : Draw} {x : Node}
theorem Stable.pc_only (p : Stable s d) (pc : Word) : Stable (s.setPC pc) d :=
 ⟨⟨p.fix.sp,p.fix.ptr,p.fix.opening⟩,p.five,p.four,p.low,p.site,p.matchWord,p.stride,p.mask,p.owner,
  p.digit,p.magic,p.spill,p.tree,p.tail4,p.tail5,p.tail6,p.tail7⟩
theorem Triple.pc_only (p : Triple s x) (pc : Word) : Triple (s.setPC pc) x :=
 ⟨p.lo,p.mid,p.hi⟩
theorem Stable.ready (p : Stable s d) : Stable (active s) d :=
 ⟨⟨rfl,rfl,rfl⟩,p.five,p.four,p.low,p.site,p.matchWord,p.stride,p.mask,p.owner,
  p.digit,p.magic,p.spill,p.tree,p.tail4,p.tail5,p.tail6,p.tail7⟩
theorem Triple.ready (p : Triple s x) : Triple (active s) x:=⟨p.lo,p.mid,p.hi⟩
theorem ready_live {i : Nat} (hi : i ≤ 5) (p : Stable s d) (r : Triple s x)
    (step : s.getReg .x10=word i) : Live (active s) d i x:=by
  refine ⟨rfl,p.ready,r.ready,rfl,?_,?_,rfl,p.magic⟩
  · change s.getReg .x10 + 1#64=_
    rw [step]
    exact word_add i 1
  · change baseReg (s.getReg .x10) (s.getReg .x16) 268437504#64=_
    rw [step,p.site,marker,show 268437504#64=word (8*2^8+1*2^28) by decide]
    exact baseReg_ok (here d) 1 i (ringSite_lt _ _) (by decide) hi
theorem start_counter (a : Source s d x) : (staged s).getReg .x10=word (5-termDigit1 d):=by
 change 5#64 - s.getReg .x10=_
 rw [a.fst,start_num _ (termDigit1_le d)]
theorem prepare_zero (a : Source s d x) (zero : termDigit1 d=0) :
  ∃ t,Steps verifyImage s 19 19 t∧Writing s t∧Done t d x:=by
 have step:=entry_test (s:=staged s) rfl rfl _ (termDigit1_le d) (start_counter a)
 rw [if_pos zero] at step
 exact ⟨_,(start_steps a.pc a.fix).trans step,staged_writes s,
  ⟨rfl,(staged_stable a).pc_only _,(staged_cells a).pc_only _,a.snd⟩⟩
theorem prepare_pos (a : Source s d x) (pos : termDigit1 d ≠ 0) :
  ∃ t,Steps verifyImage s 29 29 t∧Writing s t∧Live t d (5-termDigit1 d) x:=by
 have step:=entry_test (s:=staged s) rfl rfl _ (termDigit1_le d) (start_counter a)
 rw [if_neg pos] at step
 have k:=(staged_stable a).pc_only 0x1c20
 have last:=ready_steps rfl k.fix
 refine ⟨_,((start_steps a.pc a.fix).trans step).trans last,?_,
  ready_live (by omega) k ((staged_cells a).pc_only _) (start_counter a)⟩
 exact fun addr ha h=>staged_writes s addr ha h
end A156.VerifyWalk.Terminal
end
