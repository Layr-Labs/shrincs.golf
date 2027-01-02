-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkMerkleGuards
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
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
 sp : s.getReg .x2=word 0xfc9250
 cap : s.getReg .x5=2052
 sub : s.getReg .x6=63483
 count : s.getReg .x7=word i
 f : (s.getReg .x10).toNat=(splitOf z).v.f₁
 w2 : s.getReg .x11 = z.extractLsb' 128 64
 j : (s.getReg .x12).toNat=(splitOf z).v.f₃
 workspace : s.getReg .x13=word 0xfca360
 route : s.getReg .x14=word (readDraw z).route.val
 powers : s.getReg .x15=powAddr i
 guarded : s.getReg .x16=word (guard (readDraw z))
 sites : s.getReg .x17=siteAddr (i+1)
 countEnd : s.getReg .x28=38
 g : (s.getReg .x29).toNat=(splitOf z).v.f₂
 site : (s.getReg .x30).toNat%65536=ringSite (readDraw z) i
 chain : s.getReg .x31=word 0xfc9880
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
  Entry.Outside 0xfc9398 0xfc93e8 s (tick s):=by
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
   Entry.Outside 0xfc9398 0xfc93e8 s t:=by
 induction n with
 | zero=>exact ⟨s,.refl s,base,fun _ _=>rfl⟩
 | succ n ih =>
  obtain ⟨t,walk,p,out⟩:=ih (by omega)
  obtain ⟨step,post,keep⟩:=p.advance hn
  exact ⟨tick t,walk.trans step,post,fun a h=>(keep a h).trans (out a h)⟩
theorem finish_ring (base : Running s z 0) :
  ∃ t,Steps verifyImage s 646 646 t∧Running t z 38 ∧
   Entry.Outside 0xfc9398 0xfc93e8 s t:=run_to base 38 (by decide)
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
theorem ready_live {i : Nat} (hi : i ≤ 14) (p : Stable s d) (r : Triple s x)
    (step : s.getReg .x10=word i) : Live (active s) d i x:=by
  refine ⟨rfl,p.ready,r.ready,rfl,?_,?_,rfl,p.magic⟩
  · change s.getReg .x10 + 1#64=_
    rw [step]
    exact word_add i 1
  · change baseReg (s.getReg .x10) (s.getReg .x16) 268437504#64=_
    rw [step,p.site,marker,show 268437504#64=word (8*2^8+1*2^28) by decide]
    exact baseReg_ok (here d) 1 i (ringSite_lt _ _) (by decide) (by omega)
theorem start_counter (a : Source s d x) : (staged s).getReg .x10=word (14-termDigit1 d):=by
 change 14#64 - s.getReg .x10=_
 rw [a.fst,start_num _ (termDigit1_le d)]
theorem prepare_pos (a : Source s d x) :
  ∃ t,Steps verifyImage s 29 29 t∧Writing s t∧Live t d (14-termDigit1 d) x:=by
 have step:=entry_test (s:=staged s) rfl rfl _ (termDigit1_le d) (start_counter a)
 have k:=(staged_stable a).pc_only 0x1c20
 have last:=ready_steps rfl k.fix
 refine ⟨_,((start_steps a.pc a.fix).trans step).trans last,?_,
  ready_live (by omega) k ((staged_cells a).pc_only _) (start_counter a)⟩
 exact fun addr ha h=>staged_writes s addr ha h
end A156.VerifyWalk.Terminal
end
