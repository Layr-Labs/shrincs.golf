-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankCheck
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
shrincs_block move0:=pathRun {} verifyImage 0x174c 52 0x1680 digestInit
def span0 (s : MachineState):=move0.res.toState s
def before0 (s : MachineState) (_q : Payload):=span0 s
def keyIndex (s : MachineState) := (span0 s).getReg .x16
def selectedState (s : MachineState) :=
 takeRow (span0 s) .x8 (bookHalf (selectorAt (keyIndex s))) 0x1750
shrincs_block pairPath:=pathRun {} verifyImage 0x175c 4 0x1750 digestInit
def atPair (s : MachineState) := pairPath.res.toState (selectedState s)
def pairState (s : MachineState) :=
 takeRow (atPair s) .x8 (bookWord (pairAt (keyIndex s))) 0x1760
shrincs_block suffixPath:=pathRun {} verifyImage 0x176c 4 0x1760 digestInit
def atSuffix (s : MachineState) := suffixPath.res.toState (pairState s)
def suffixState (s : MachineState) :=
 takeRow (atSuffix s) .x16 (bookHalf (suffixAt (keyIndex s))) 0x1770
shrincs_block joinPath:=pathRun {} verifyImage 0x1778 3 0x1770 digestInit
def atJoin (s : MachineState) := joinPath.res.toState (suffixState s)
def row0 (s : MachineState) (q : Payload) :=
 takeRow (atJoin s) .x8 (q 0) 0x177c
def chk0 (s : MachineState) (q : Payload) :=
 Data (before0 s q) ∧ bookOK ((before0 s q).getReg .x16) (q 0) = true

theorem span0_steps (s : MachineState) (hp : s.pc=0x1680)
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 42 66 (span0 s) :=
 stack_path move0 hp sp (by change Oblig.all s [];trivial)
theorem preserved0 (s : MachineState) : Marked s (span0 s) :=
 fun _ _ _=>rfl
theorem mark0 (s : MachineState) (q : Payload) : Marked s (before0 s q) :=
 preserved0 s
theorem selected_reg (s : MachineState) :
 (span0 s).getReg .x8 = selectorAt (keyIndex s) := rfl
/-- Abstract the three fetched words before reducing any register expressions. -/
private def pairRegs (t : MachineState) (a : Word) :=
 pairPath.res.toState (takeRow t .x8 a 0x1750)
private def suffixRegs (t : MachineState) (a b : Word) :=
 suffixPath.res.toState (takeRow (pairRegs t a) .x8 b 0x1760)
private def joinRegs (t : MachineState) (a b c : Word) :=
 joinPath.res.toState (takeRow (suffixRegs t a b) .x16 c 0x1770)
private theorem pair_value (t : MachineState) (a : Word) :
 (pairRegs t a).getReg .x8 =
   ((a + t.getReg .x16) &&& 0xfffffffffffffff8#64) + t.getReg .x6 := rfl
private theorem suffix_value (t : MachineState) (a b : Word) :
 (suffixRegs t a b).getReg .x16 =
   (t.getReg .x16 <<< (1:Nat)) + (b >>> (8:Nat)) := rfl
private theorem join_value (t : MachineState) (a b c : Word) :
 (joinRegs t a b c).getReg .x16 + (joinRegs t a b c).getReg .x8 =
   (c <<< (8:Nat)) + (b &&& 255#64) := rfl
private theorem pair_base (s : MachineState) :
 (span0 s).getReg .x6 = 0xfe9000#64 := rfl
theorem pair_reg (s : MachineState) :
 (atPair s).getReg .x8 = pairAt (keyIndex s) := by
 unfold atPair selectedState pairAt
 have h := pair_value (span0 s) (bookHalf (selectorAt (keyIndex s)))
 rw [pair_base] at h
 exact h
theorem suffix_reg (s : MachineState) :
 (atSuffix s).getReg .x16 = suffixAt (keyIndex s) := by
 unfold atSuffix pairState atPair selectedState suffixAt
 exact suffix_value (span0 s) (bookHalf (selectorAt (keyIndex s))) (bookWord (pairAt (keyIndex s)))
theorem joined_regs (s : MachineState) :
 (atJoin s).getReg .x16 + (atJoin s).getReg .x8 = rejoin (keyIndex s) := by
 unfold atJoin suffixState atSuffix pairState atPair selectedState rejoin
 exact join_value (span0 s) (bookHalf (selectorAt (keyIndex s)))
   (bookWord (pairAt (keyIndex s))) (bookHalf (suffixAt (keyIndex s)))

theorem finish_root {u : MachineState} {v : Word} (hp : u.pc=0x1778)
 (he : u.getReg .x16 + u.getReg .x8 = v) :
 Steps verifyImage u 1 1 (takeRow u .x8 v 0x177c) := by
 have hf : fetch verifyImage u=some (.base (.ADD .x8 .x16 .x8)) := by
   unfold fetch; rw [hp]; rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .alu .x8 .add (.reg .x16) (.reg .x8)) rfl]
 simp only [Micro.exec,Src.eval,BinOp.eval,he,hp] <;> rfl

theorem row0_steps (s : MachineState) (q : Payload) (h : chk0 s q) :
  Steps verifyImage (before0 s q) 12 12 (row0 s q) := by
  have hd : Data (span0 s) := h.1
  have ok : bookOK (keyIndex s) (q 0) = true := h.2
  simp only [bookOK,Bool.and_eq_true,beq_iff_eq] at ok
  have sel : Steps verifyImage (span0 s) 1 1 (selectedState s) := by
    refine read_more (s:=span0 s) (r:=.x8) (out:=.x8) (pc:=0x174c)
      (x:=bookHalf (selectorAt (keyIndex s))) rfl ?_ ?_
    · unfold fetch; rw [show (span0 s).pc=0x174c by rfl]; rfl
    · unfold Check
      rw [selected_reg]
      exact ⟨book_access ok.1,book_half hd _ ok.1⟩
  have p1 : Steps verifyImage (selectedState s) 3 3 (atPair s) :=
    stack_path pairPath rfl rfl (by change Oblig.all _ [];trivial)
  have hd1 : Data (atPair s) := fun k hk => hd k hk
  have pair : Steps verifyImage (atPair s) 1 1 (pairState s) := by
    refine read_pair (s:=atPair s) (r:=.x8) (out:=.x8) (pc:=0x175c)
      (x:=bookWord (pairAt (keyIndex s))) rfl ?_ ?_
    · unfold fetch; rw [show (atPair s).pc=0x175c by rfl]; rfl
    · unfold Check
      rw [pair_reg]
      exact ⟨book_access ok.2.1,book_double hd1 _ ok.2.1⟩
  have p2 : Steps verifyImage (pairState s) 3 3 (atSuffix s) :=
    stack_path suffixPath rfl rfl (by change Oblig.all _ [];trivial)
  have hd2 : Data (atSuffix s) := fun k hk => hd k hk
  have suffix : Steps verifyImage (atSuffix s) 1 1 (suffixState s) := by
    refine read_more (s:=atSuffix s) (r:=.x16) (out:=.x16) (pc:=0x176c)
      (x:=bookHalf (suffixAt (keyIndex s))) rfl ?_ ?_
    · unfold fetch; rw [show (atSuffix s).pc=0x176c by rfl]; rfl
    · unfold Check
      rw [suffix_reg]
      exact ⟨book_access ok.2.2.1,book_half hd2 _ ok.2.2.1⟩
  have p3 : Steps verifyImage (suffixState s) 2 2 (atJoin s) :=
    stack_path joinPath rfl rfl (by change Oblig.all _ [];trivial)
  have joined : Steps verifyImage (atJoin s) 1 1 (row0 s q) :=
    finish_root (u:=atJoin s) (v:=q 0) rfl ((joined_regs s).trans ok.2.2.2)
  exact ((((((sel.trans p1).trans pair).trans p2).trans suffix).trans p3).trans joined)
shrincs_block move1:=pathRun {} verifyImage 0x1804 35 0x177c digestInit
def span1 (s : MachineState):=move1.res.toState s
def before1 (s : MachineState) (q : Payload):=span1 (row0 s q)
def row1 (s : MachineState) (q : Payload) :=
 takeRow (before1 s q) .x15 (q 1) 0x1808
def chk1 (s : MachineState) (q : Payload) :=
 Check (before1 s q) .hu .x15 (q 1)
theorem span1_steps (s : MachineState) (hp : s.pc=0x177c)
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 34 46 (span1 s) :=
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
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 15 18 (span2 s) :=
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
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 16 22 (span3 s) :=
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
shrincs_block move4:=pathRun {} verifyImage 0x18d8 20 0x188c digestInit
def span4 (s : MachineState):=move4.res.toState s
def before4 (s : MachineState) (q : Payload):=span4 (row3 s q)
def row4 (s : MachineState) (q : Payload) :=
 takeRow (before4 s q) .x15 (q 4) 0x18dc
def chk4 (s : MachineState) (q : Payload) :=
 Check (before4 s q) .hu .x15 (q 4)
theorem span4_steps (s : MachineState) (hp : s.pc=0x188c)
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 19 25 (span4 s) :=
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
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 18 27 (span5 s) :=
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
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 18 27 (span6 s) :=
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
  (sp : s.getReg .x2=word 0xfed4b0) : Steps verifyImage s 20 29 (span7 s) :=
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
