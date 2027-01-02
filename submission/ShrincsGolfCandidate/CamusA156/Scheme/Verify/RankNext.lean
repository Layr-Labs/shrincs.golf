-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankFirst
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
shrincs_block move8:=pathRun {} verifyImage 0x1a04 16 0x19c8 digestInit
def span8 (s : MachineState):=move8.res.toState s
def before8 (s : MachineState) (q : Payload):=span8 (row7 s q)
def row8 (s : MachineState) (q : Payload) :=
 takeRow (before8 s q) .x6 (q 8) 0x1a08
def chk8 (s : MachineState) (q : Payload) :=
 Check (before8 s q) .hu .x15 (q 8)
theorem span8_steps (s : MachineState) (hp : s.pc=0x19c8)
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 15 18 (span8 s) :=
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
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 33 51 (span9 s) :=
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
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 15 21 (span10 s) :=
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
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 22 31 (span11 s) :=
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
