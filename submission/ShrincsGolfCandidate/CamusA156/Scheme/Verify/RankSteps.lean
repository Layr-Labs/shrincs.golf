-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankNext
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
shrincs_block move12:=pathRun {} verifyImage 0x1b68 16 0x1b2c digestInit
def span12 (s : MachineState):=move12.res.toState s
def before12 (s : MachineState) (q : Payload):=span12 (row11 s q)
def row12 (s : MachineState) (q : Payload) :=
 takeRow (before12 s q) .x11 (q 12) 0x1b6c
def chk12 (s : MachineState) (q : Payload) :=
 Check (before12 s q) .hu .x11 (q 12)
theorem span12_steps (s : MachineState) (hp : s.pc=0x1b2c)
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 15 18 (span12 s) :=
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
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 12 12 (span13 s) :=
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
  (sp : s.getReg .x2=word 0xfed3f0) : Steps verifyImage s 13 13 (span14 s) :=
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
  (pc : s.pc=0x1680) (sp : s.getReg .x2=word 0xfed3f0) :
  Steps verifyImage s 332 449 (before14 s q):=by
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
