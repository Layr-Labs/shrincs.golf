import ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Child0

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
abbrev entrySp (n : Fin 5) : Word := .ofNat 64 (0xdffea0 - 432 * n.val)
abbrev frameSp (n : Fin 5) : Word := .ofNat 64 (0xdffea0 - 432 * (n.val+1))
abbrev cell (n : Fin 5) (k : Nat) : Word := frameSp n + .ofNat 64 k
def slot : Reg → Option Nat
  | .x1 => some 424 | .x8 => some 416 | .x9 => some 408 | .x18 => some 400
  | .x19 => some 392 | .x20 => some 384 | .x21 => some 376 | .x22 => some 368
  | .x23 => some 360 | .x24 => some 352 | .x25 => some 344 | .x26 => some 336
  | .x27 => some 328 | _ => none
def Saved (n : Fin 5) (caller t : MachineState) : Prop :=
  ∀ r k, slot r=some k → t.getMem (cell n k)=caller.getReg r
def Outside (n : Fin 5) (a : Word) : Prop :=
  a.toNat<(frameSp n).toNat ∨ (entrySp n).toNat≤a.toNat
theorem childSp (n : Fin 5) (h : n.val<4) :
    entrySp ⟨n.val+1,by omega⟩=frameSp n :=rfl
theorem nextSp : ∀ n : Fin 5, entrySp n+0xfffffffffffffe50#64=frameSp n := by decide +kernel
theorem priorSp : ∀ n : Fin 5, frameSp n+432#64=entrySp n := by decide +kernel
theorem inFrame : ∀ (n : Fin 5) (i : Fin 13), ¬Outside n (cell n (424-8*i.val)) :=by
  unfold Outside
  decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeBlocks.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

structure BeforeChild (n:Fin 5) (s t:MachineState) : Prop where
  pc : t.pc=0x3708#64
  ra : t.getReg .x1=0x38dc#64
  sp : t.getReg .x2=frameSp n
  dest : t.getReg .x10=cell n 128
  hgt : t.getReg .x11=s.getReg .x31
  level : t.getReg .x12=s.getMem (cell n 88)
  tree : t.getReg .x13=s.getMem (cell n 80)
  child : t.getReg .x14=((s.getReg .x15 ||| s.getReg .x25).truncate 32).signExtend 64
  index : t.getReg .x9=s.getReg .x15 ||| s.getReg .x25
  heightCopy : t.getReg .x20=s.getReg .x31
  mem : ∀ a,t.getMem a=s.getMem a

theorem callChild (n:Fin 5) (s:MachineState) (p:s.pc=0x38b8#64) (stk:s.getReg .x2=frameSp n) :
    Steps signImage s 9 9 (b38b8 s) ∧ BeforeChild n s (b38b8 s) :=by
  have steps:=b38b8_steps s p (by simp [Result.obligs,b38b8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk] <;>fin_cases n <;>decide +kernel)
  refine ⟨steps,rfl,rfl,stk,?_,rfl,?_,?_,?_,rfl,rfl,fun _=>rfl⟩
  · change s.getReg .x2+128#64=_;rw [stk]
  · change s.getMem (s.getReg .x2+88#64)=_;rw [stk]
  · change s.getMem (s.getReg .x2+80#64)=_;rw [stk]
  · change (((s.getReg .x15 ||| s.getReg .x25).truncate 32) + 0#32).signExtend 64=_
    rw [BitVec.add_zero]

structure Bank (s:MachineState) (a:Word) (lo mid hi:Word) : Prop where
  low : s.getMem a=lo
  middle : s.getMem (a+8#64)=mid
  high : s.getMem (a+16#64)=hi

abbrev childBank (n:Fin 5) (second:Bool) :=cell n (if second then 176 else 152)
theorem saveChild (n:Fin 5) (s:MachineState) (second:Bool) (p:s.pc=0x3898#64)
    (stk:s.getReg .x2=frameSp n) (dst:s.getReg .x8=childBank n second)
    (phase:s.getReg .x24=if second then 0#64 else 1#64) :
    let t:=b3898 s
    Steps signImage s 8 8 t ∧ t.pc=(if second then 0x39f0#64 else 0x38b8#64) ∧
    Bank t (childBank n second) (s.getReg .x11) (s.getReg .x12) (s.getReg .x10) ∧
    t.getReg .x8=cell n 176 ∧ t.getReg .x15=1 ∧ t.getReg .x24=0 ∧
    (∀ a, a≠childBank n second → a≠childBank n second+8#64 → a≠childBank n second+16#64 →
      t.getMem a=s.getMem a) :=by
  have steps:=b3898_steps s p (by simp [Result.obligs,b3898Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst] <;>cases second <;>fin_cases n <;>decide +kernel)
  dsimp only
  refine ⟨steps,?_,?_,?_,rfl,rfl,?_⟩
  · change (if ((s.getReg .x24 &&& 1#64) == 0#64) then _ else _)=_
    rw [phase];cases second <;>rfl
  · constructor <;> simp only [b3898,Result.toState_getMem,b3898Sym.res,memEval,Addr.eval,E.eval,dst,BitVec.add_zero]
    all_goals cases second <;>fin_cases n <;>rfl
  · change s.getReg .x2+176#64=_;rw [stk]
  · intro a h0 h1 h2
    simp only [b3898,Result.toState_getMem,b3898Sym.res,memEval,Addr.eval,E.eval,dst,BitVec.add_zero,if_neg h0,if_neg h1,if_neg h2]

theorem loadChild (n:Fin 5) (s:MachineState) (p:s.pc=0x3900#64) (stk:s.getReg .x2=frameSp n) :
    let t:=b3900 s
    Steps signImage s 7 7 t ∧
    t.pc=(if s.getReg .x17=0 then 0x39d4#64 else 0x391c#64) ∧
    t.getReg .x11=s.getMem (cell n 128) ∧ t.getReg .x12=s.getMem (cell n 136) ∧
    t.getReg .x10=s.getMem (cell n 144) ∧ (∀ a,t.getMem a=s.getMem a) :=by
  have steps:=b3900_steps s p (by simp [Result.obligs,b3900Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk] <;>fin_cases n <;>decide +kernel)
  dsimp only
  refine ⟨steps,?_,?_,?_,?_,fun _=>rfl⟩
  · change (if s.getReg .x17 == 0#64 then 0x39d4#64 else 0x391c#64)=_
    simp
  all_goals change s.getMem (s.getReg .x2+_) = _;rw [stk] <;>rfl

theorem loadPair (n:Fin 5) (s:MachineState) (p:s.pc=0x3a10#64) (stk:s.getReg .x2=frameSp n)
    (pos:s.getReg .x22=0x1b00d8#64) :
    let t:=b3a10 s
    Steps signImage s 8 8 t ∧ t.pc=0x3a30#64 ∧
    t.getReg .x11=s.getMem (cell n 152) ∧ t.getReg .x12=s.getMem (cell n 160) ∧
    t.getReg .x13=s.getMem (cell n 168) ∧ t.getReg .x14=s.getMem (cell n 176) ∧
    t.getReg .x15=s.getMem (cell n 184) ∧ t.getReg .x16=s.getMem (cell n 192) ∧
    t.getReg .x10=s.getMem 0x1b00d8#64 ∧ t.getMem (cell n 264)=s.getReg .x10 ∧
    (∀ a, a≠cell n 264 → t.getMem a=s.getMem a) :=by
  have steps:=b3a10_steps s p (by simp [Result.obligs,b3a10Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk,pos] <;>fin_cases n <;>decide +kernel)
  dsimp only
  refine ⟨steps,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (change s.getMem (s.getReg .x2+_) = _;rw [stk] <;>rfl) | skip
  · change s.getMem (s.getReg .x22) = _;rw [pos]
  · simp only [b3a10,Result.toState_getMem,b3a10Sym.res,memEval,Addr.eval,E.eval,stk,cell,if_true]
  · intro a h
    simp only [b3a10,Result.toState_getMem,b3a10Sym.res,memEval,Addr.eval,E.eval,stk,cell] at h ⊢
    rw [if_neg h]
#print axioms callChild
#print axioms saveChild
#print axioms loadChild
#print axioms loadPair
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeBlocks.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev entered (s:MachineState) := b372c (b3708 s)
private def table0 (n:Fin 5) (s:MachineState) (x:Word) : Word :=
  if x=cell n 368 then s.getReg .x22 else
  if x=cell n 376 then s.getReg .x21 else
  if x=cell n 384 then s.getReg .x20 else
  if x=cell n 392 then s.getReg .x19 else
  if x=cell n 400 then s.getReg .x18 else
  if x=cell n 408 then s.getReg .x9 else
  if x=cell n 416 then s.getReg .x8 else
  if x=cell n 424 then s.getReg .x1 else
  s.getMem x
private theorem read0 (n:Fin 5) (s:MachineState) (stk:s.getReg .x2=entrySp n) (x:Word):
    (b3708 s).getMem x=table0 n s x:=by
  simp only [b3708,Result.toState_getMem,b3708Sym.res,memEval,Addr.eval,E.eval,stk,table0] <;> fin_cases n <;> rfl
private def table1 (n:Fin 5) (s:MachineState) (x:Word) : Word :=
  if x=cell n 328 then s.getReg .x27 else
  if x=cell n 336 then s.getReg .x26 else
  if x=cell n 344 then s.getReg .x25 else
  if x=cell n 352 then s.getReg .x24 else
  if x=cell n 360 then s.getReg .x23 else
  s.getMem x
private theorem read1 (n:Fin 5) (s:MachineState) (stk:s.getReg .x2=frameSp n) (x:Word):
    (b372c s).getMem x=table1 n s x:=by
  simp only [b372c,Result.toState_getMem,b372cSym.res,memEval,Addr.eval,E.eval,stk,table1] <;> fin_cases n <;> rfl
structure Entered (n:Fin 5) (s t:MachineState) : Prop where
  pc : t.pc=0x3740#64
  sp : t.getReg .x2=frameSp n
  regs : ∀ q, q≠.x2 → t.getReg q=s.getReg q
  saved : Saved n s t
  mem : ∀ a, (∀ i : Fin 13, a ≠ cell n (424-8*i.val)) → t.getMem a=s.getMem a

theorem enter (n:Fin 5) (s:MachineState) (pc:s.pc=0x3708#64) (stk:s.getReg .x2=entrySp n):
    Steps signImage s 14 14 (entered s) ∧ Entered n s (entered s):=by
  let t:=b3708 s
  have one:=b3708_steps s pc (by simp [Result.obligs,b3708Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk] <;> fin_cases n <;>decide +kernel)
  have st:t.getReg .x2=frameSp n:=by change s.getReg .x2+0xfffffffffffffe50#64=_;rw [stk,nextSp]
  have two:=b372c_steps t rfl (by simp [Result.obligs,b372cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st] <;> fin_cases n <;>decide +kernel)
  have rd(a:Word):(entered s).getMem a=table1 n t a:=read1 n t st a
  have fr(a:Word):t.getMem a=table0 n s a:=read0 n s stk a
  refine ⟨one.trans two,rfl,st,?_,?_,?_⟩
  · intro q nq
    cases q <;> first | contradiction | rfl
  · intro q off h
    cases q <;> simp [slot] at h <;> subst off <;> rw [rd] <;>
      simp only [table1,fr,table0] <;> fin_cases n <;> rfl
  · intro a h
    rw [rd]
    have h0:a≠cell n 424:=h 0
    have h1:a≠cell n 416:=h 1
    have h2:a≠cell n 408:=h 2
    have h3:a≠cell n 400:=h 3
    have h4:a≠cell n 392:=h 4
    have h5:a≠cell n 384:=h 5
    have h6:a≠cell n 376:=h 6
    have h7:a≠cell n 368:=h 7
    have h8:a≠cell n 360:=h 8
    have h9:a≠cell n 352:=h 9
    have h10:a≠cell n 344:=h 10
    have h11:a≠cell n 336:=h 11
    have h12:a≠cell n 328:=h 12
    simp only [table1,fr,table0,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12]
theorem outside_mem {n:Fin 5} {s t:MachineState} (e:Entered n s t) (a:Word) (h:Outside n a) :
    t.getMem a=s.getMem a:=by
  apply e.mem
  intro i eq
  exact inFrame n i (eq ▸ h)
#print axioms enter
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeBlocks.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev left (s:MachineState) := b3d38 (b3d14 s)
structure Returned (n:Fin 5) (caller s t:MachineState) : Prop where
  pc : t.pc=caller.getReg .x1 &&& 0xfffffffffffffffe#64
  sp : t.getReg .x2=entrySp n
  saved : ∀ q off, slot q=some off → t.getReg q=caller.getReg q
  retained : ∀ q, slot q=none → q≠.x2 → t.getReg q=s.getReg q
  mem : ∀ a,t.getMem a=s.getMem a

theorem leave (n:Fin 5) (caller s:MachineState) (p:s.pc=0x3d14#64)
    (stk:s.getReg .x2=frameSp n) (spills:Saved n caller s) :
    Steps signImage s 15 15 (left s) ∧ Returned n caller s (left s) :=by
  let t:=b3d14 s
  have one:=b3d14_steps s p (by simp [Result.obligs,b3d14Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk] <;> fin_cases n <;> decide +kernel)
  have st:t.getReg .x2=frameSp n:=stk
  have two:=b3d38_steps t rfl (by simp [Result.obligs,b3d38Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st] <;> fin_cases n <;> decide +kernel)
  have base:(left s).getReg .x2=entrySp n:=by change s.getReg .x2+432#64=_;rw [stk,priorSp]
  have regs(q:Reg)(off:Nat)(saved:slot q=some off):(left s).getReg q=caller.getReg q:=by
    obtain keep:=spills q off saved
    cases q <;> simp [slot] at saved <;> subst off <;>
      exact (by change s.getMem (s.getReg .x2+_) = _;rw [stk];exact keep)
  have ra:(left s).pc=(caller.getReg .x1 &&& 0xfffffffffffffffe#64):=by
    change (s.getMem (s.getReg .x2+424#64) &&& 0xfffffffffffffffe#64)=_
    rw [stk,show s.getMem (frameSp n+424#64)=caller.getReg .x1 from spills .x1 424 rfl]
  refine ⟨one.trans two,ra,base,regs,?_,fun _=>rfl⟩
  intro q h hsp
  cases q <;> simp [slot] at h <;> first | rfl | contradiction

theorem returnPc {n : Fin 5} {caller s t : MachineState} (ret : Returned n caller s t)
    (ra : caller.getReg .x1=0x33e4#64 ∨ caller.getReg .x1=0x38dc#64) :
    t.pc=caller.getReg .x1 :=by
  rw [ret.pc]; rcases ra with h|h <;> rw [h] <;> rfl
#print axioms leave
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem child_outside_parent_cell (d : Fin 4) (off : Fin 432) :
    Outside (Fin.succ d) (cell ⟨d.val,by omega⟩ off.val) :=by
  right
  have b:=off.isLt
  fin_cases d <;> simp [cell,entrySp,frameSp,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem enter_preserves_parent {s t : MachineState} (d : Fin 4) (e : Entered (Fin.succ d) s t)
    (off : Fin 432) : t.getMem (cell ⟨d.val,by omega⟩ off.val) =
      s.getMem (cell ⟨d.val,by omega⟩ off.val) :=
  outside_mem e _ (child_outside_parent_cell d off)

theorem saved_of_mem {n : Fin 5} {caller s t : MachineState} (was : Saved n caller s)
    (same : ∀ q k, slot q=some k → t.getMem (cell n k)=s.getMem (cell n k)) :
    Saved n caller t :=fun q k h=>(same q k h).trans (was q k h)

#print axioms enter
#print axioms leave
#print axioms returnPc
#print axioms callChild
#print axioms saveChild
#print axioms loadChild
#print axioms loadPair
#print axioms enter_preserves_parent
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeFrame
end
