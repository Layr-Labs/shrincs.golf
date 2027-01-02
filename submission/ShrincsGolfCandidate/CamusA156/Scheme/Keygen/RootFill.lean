-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.NodesRoot
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
open A156.Frozen hiding small
abbrev Rec:=Finish.Record
def addr (k : Nat):=word (8447336+4*k)
def which (s : MachineState) (k : Nat):=(s.getWord32 (addr k)).zeroExtend 64
structure Segment (s : MachineState) (o : Nat) (X : List VT) : Prop where
 fits : o + X.length ≤ 51918
 read : ∀ k x,X[k]? = some x→ Rec s (which s (o+k)) x.val
structure PairBase (s : MachineState) : Prop where
 stackEq : s.getReg .x2=stack .key
 left : s.getReg .x8=Finish.choice
 right : s.getReg .x9=Finish.choice
structure Params where
 left : Nat
 right : Nat
 rows : Nat
 cols : Nat
structure Home (a s : MachineState) (p : Params) (i : Nat) : Prop extends PairBase s where
 same : s.mem=a.mem
 rows : s.getReg .x10=word p.rows
 index : s.getReg .x11=word i
 leftOffset : s.getReg .x12=word p.left
 cols : s.getReg .x13=word p.cols
 rightOffset : s.getReg .x14=word p.right
 mask : s.getReg .x15=524287
 chosen : s.getReg .x16=8447336
 bank : s.getReg .x17=2107048
variable {a : MachineState} {p : Params} {o : Nat} {v : Word}
theorem head (r : Segment s o (x::X)) : Rec s (which s o) x.val:=r.read 0 x rfl
theorem tail (r : Segment s o (x::X)) : Segment s (o+1) X:=by
 refine ⟨by have:=r.fits;simp only [List.length_cons] at this;omega,?_⟩
 intro k y h
 rw [show o+1+k=o+(k+1) by omega]
 exact r.read (k+1) y h
theorem recSame {v : Node} {id : Word} (h : Rec a id v) (m : s.mem=a.mem) :
    Rec s id v:=by
  refine ⟨h.valid,?_⟩
  have cut:=h.read
  unfold loadAt MachineState.getMem at cut ⊢
  rw [m];exact cut
theorem savedSame (m : s.mem=a.mem) (saved : Saved a) : Saved s :=
 ⟨(congrFun m _).trans saved.pair,(congrFun m _).trans saved.ret,(congrFun m _).trans saved.abi⟩
theorem validAddr (lim : k<51918) : accessValid (addr k) 4=true:=by
 have pos : (addr k).toNat=8447336+4*k:=by
  rw [addr,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,pos]
 change 8447336+4*k+4 ≤ 16777216∧_
 omega
theorem stepAddress (lim : k<51918) :
   (8447336:Word) + ((word k <<< (32:Nat)) >>> (30:Nat))=addr k:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   Nat.shiftRight_eq_div_pow]
 simp only [addr,word,BitVec.toNat_ofNat]
 rw [show (8447336:Word).toNat=8447336 by rfl, Nat.mod_eq_of_lt (show k<2^64 by omega),
   Nat.mod_eq_of_lt (show k*2^32<2^64 by omega)]
 omega
theorem sumAddress (lim : j+k<51918) :
  (8447336:Word) + (((word j + word k) <<< (32:Nat)) >>> (30:Nat))=addr (j+k):=by
 have e : word j + word k=word (j+k):=by unfold word;rw [BitVec.ofNat_add]
 rw [e,stepAddress lim]
theorem entrySafe {x : Node} (e : Rec a v x) :
    accessValid ((2107048:Word) + (v <<< (5:Nat))) 8=true:=by
  rw [BitVec.add_comm]
  exact (Finish.entry_field e.valid (b:=2107048) (by decide) (by decide)).ok
theorem entryRead {x : Node} (e : Rec a v x) (m : s.mem=a.mem) :
    s.getMem ((2107048:Word) + (v <<< (5:Nat)))=(splitNode x).x:=by
  rw [BitVec.add_comm]
  exact congrArg Triple.x (recSame e m).read
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
def treeInit:={ SymState.init with regs:=SymState.init.regs.set .x15 (.c 8424808) }
theorem startTree (ptr : s.getReg .x15=8424808) : treeInit.toState s s.pc=s:=by
 unfold treeInit
 rw [← SymState.toState_setReg,SymState.init_toState]
 exact KeyPrefix.set_same _ _ _ (by decide) ptr
shrincs_block k6276:=Finish.code 6276 7 SymState.init
def s6276 (s : MachineState):=k6276.res.toState s
theorem step6276 (pc : s.pc=word 6276) :
   Steps keygenImage s 7 7 (s6276 s) :=
 Finish.step k6276 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6304:=Finish.code 6304 1 SymState.init
def s6304 (s : MachineState):=k6304.res.toState s
theorem step6304 (pc : s.pc=word 6304) :
   Steps keygenImage s 1 1 (s6304 s) :=
 Finish.step k6304 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6308:=Finish.code 6308 3 SymState.init
def s6308 (s : MachineState):=k6308.res.toState s
theorem step6308 (pc : s.pc=word 6308) :
   Steps keygenImage s 3 3 (s6308 s) :=
 Finish.step k6308 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6320:=Finish.code 6320 3 SymState.init
def s6320 (s : MachineState):=k6320.res.toState s
theorem step6320 (pc : s.pc=word 6320) :
   Steps keygenImage s 3 3 (s6320 s) :=
 Finish.step k6320 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6332:=Finish.code 6332 4 SymState.init
def s6332 (s : MachineState):=k6332.res.toState s
theorem step6332 (pc : s.pc=word 6332) :
   Steps keygenImage s 4 4 (s6332 s) :=
 Finish.step k6332 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6348:=Finish.code 6348 10 treeInit
def s6348 (s : MachineState):=k6348.res.toState s
theorem step6348 (pc : s.pc=word 6348) (ptr : s.getReg .x15=8424808) :
   Steps keygenImage s 10 10 (s6348 s) :=
 Finish.step k6348 (by decide) (by decide) (by decide) pc
   (startTree ptr) (by trivial)
shrincs_block k6388:=Finish.code 6388 2 SymState.init
def s6388 (s : MachineState):=k6388.res.toState s
theorem step6388 (pc : s.pc=word 6388) :
   Steps keygenImage s 2 2 (s6388 s) :=
 Finish.step k6388 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6396:=Finish.code 6396 1 SymState.init
def s6396 (s : MachineState):=k6396.res.toState s
theorem step6396 (pc : s.pc=word 6396) :
   Steps keygenImage s 1 1 (s6396 s) :=
 Finish.step k6396 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6400:=Finish.code 6400 4 SymState.init
def s6400 (s : MachineState):=k6400.res.toState s
theorem step6400 (pc : s.pc=word 6400) :
   Steps keygenImage s 4 4 (s6400 s) :=
 Finish.step k6400 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6420:=Finish.code 6420 5 SymState.init
def s6420 (s : MachineState):=k6420.res.toState s
theorem step6420 (pc : s.pc=word 6420) (ok : k6420.res.obligs s) :
   Steps keygenImage s 5 5 (s6420 s) :=
 Finish.step k6420 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) ok
shrincs_block k6440:=Finish.code 6440 3 SymState.init
def s6440 (s : MachineState):=k6440.res.toState s
theorem step6440 (pc : s.pc=word 6440) :
   Steps keygenImage s 3 3 (s6440 s) :=
 Finish.step k6440 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6456:=Finish.code 6456 6 SymState.init
def s6456 (s : MachineState):=k6456.res.toState s
theorem step6456 (pc : s.pc=word 6456) (ok : k6456.res.obligs s) :
   Steps keygenImage s 6 6 (s6456 s) :=
 Finish.step k6456 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) ok
shrincs_block k6480:=Finish.code 6480 3 SymState.init
def s6480 (s : MachineState):=k6480.res.toState s
theorem step6480 (pc : s.pc=word 6480) :
   Steps keygenImage s 3 3 (s6480 s) :=
 Finish.step k6480 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6492:=Finish.code 6492 1 SymState.init
def s6492 (s : MachineState):=k6492.res.toState s
theorem step6492 (pc : s.pc=word 6492) :
   Steps keygenImage s 1 1 (s6492 s) :=
 Finish.step k6492 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
shrincs_block k6496:=Finish.code 6496 5 SymState.init
def s6496 (s : MachineState):=k6496.res.toState s
theorem step6496 (pc : s.pc=word 6496) :
   Steps keygenImage s 5 5 (s6496 s) :=
 Finish.step k6496 (by decide) (by decide) (by decide) pc
   (SymState.init_toState s) (by trivial)
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
def inPlace (s : MachineState) (r : Reg) (v : Word) :=
 (s.setReg r v).setPC (s.pc + 4)
def singleOp (w : BitVec 32) :=
 (decodeInstruction w).bind fun i=>(classify i).map fun op=>(op,instructionCycles i)
theorem lwu {pc : Nat} {r : Reg} {w : BitVec 32}
    (code : Site.key.chunk pc 1=[w])
    (op : singleOp w=some (.load .wu r r 0#64,1))
    (lo : 4096 ≤ pc) (hi : pc + 4 ≤ 10000) (al : pc % 4=0)
    (atPC : s.pc=word pc) (same : s.mem=a.mem)
    (ptr : s.getReg r=addr k) (lim : k<51918) :
    Steps keygenImage s 1 1 (inPlace s r (which a k)):=by
  have fetch:=Site.key.loc pc 1 lo hi al
  rw [code] at fetch
  have read:=fetch.fetch s atPC
  have run : (Micro.load .wu r r 0#64).exec s=some (inPlace s r (which a k)):=by
    rw [Micro.exec,ptr,BitVec.add_zero,show LoadKind.wu.width=4 by rfl,validAddr lim,if_pos rfl]
    have out : LoadKind.wu.read s (addr k)=which a k:=by
      unfold LoadKind.read which MachineState.getWord32 MachineState.getMem
      rw [same]
    rw [out];rfl
  unfold singleOp at op
  cases e : decodeInstruction w with
  | none=>rw [e] at op; contradiction
  | some ins =>
    rw [e] at op read
    cases d : classify ins with
    | none=>simp [d] at op
    | some x =>
      simp only [Option.bind_some,d,Option.map_some,Option.some.injEq,Prod.mk.injEq] at op
      obtain ⟨rfl,c⟩:=op
      exact (Steps.step read ((classify_sound d s).trans run) (.refl _)).of_eq rfl (by omega)
theorem step6416 (pc : s.pc=word 6416) (same : s.mem=a.mem)
  (ptr : s.getReg .x5=addr k) (lim : k<51918) :
  Steps keygenImage s 1 1 (inPlace s .x5 (which a k)) :=
 lwu (w:=0x0002e283) (by rfl) (by rfl) (by decide) (by decide) (by decide) pc same ptr lim
theorem step6452 (pc : s.pc=word 6452) (same : s.mem=a.mem)
  (ptr : s.getReg .x29=addr k) (lim : k<51918) :
  Steps keygenImage s 1 1 (inPlace s .x29 (which a k)) :=
 lwu (w:=0x000eee83) (by rfl) (by rfl) (by decide) (by decide) (by decide) pc same ptr lim
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
theorem idFits (h : v.toNat < 150810) : (v.truncate 32).zeroExtend 64=v:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.zeroExtend_eq_setWidth,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
  BitVec.toNat_setWidth]
 omega
theorem leftID (h : (s.getReg .x5).toNat < 150810) :
   Finish.idAt (s6496 s) 0=s.getReg .x5:=by
 change (extractWord32 (replaceWord32
   (replaceWord32 (s.getMem Finish.choice) 0 ((s.getReg .x5).truncate 32))
   1 ((s.getReg .x29).truncate 32)) 0).zeroExtend 64=_
 rw [extractWord32_replaceWord32_other _ _ _ (by decide) (by decide) (by decide),
   extractWord32_replaceWord32_same _ _ (by decide),idFits h]
theorem rightID (h : (s.getReg .x29).toNat < 150810) :
  Finish.idAt (s6496 s) 4=s.getReg .x29:=by
 change (extractWord32 (replaceWord32
  (replaceWord32 (s.getMem Finish.choice) 0 ((s.getReg .x5).truncate 32))
  1 ((s.getReg .x29).truncate 32)) 1).zeroExtend 64=_
 rw [extractWord32_replaceWord32_same _ _ (by decide),idFits h]
theorem stillThere (s : MachineState) (_h : v.toNat < 150810) (lo : 2107048 ≤ b) (hi : b ≤ 2107064) :
  (s6496 s).getMem (Finish.field v b)=s.getMem (Finish.field v b):=by
 have diferent : Finish.field v b ≠ Finish.choice:=by
  intro e
  have f:=congrArg BitVec.toNat e
  rw [Finish.field,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
   show Finish.choice.toNat=2097152 by rfl] at f
  omega
 change (if Finish.field v b=Finish.choice then
  StoreKind.w.merge (StoreKind.w.merge (s.getMem Finish.choice) 0 (s.getReg .x5))
   4 (s.getReg .x29) else s.getMem (Finish.field v b))=_
 rw [if_neg diferent]
theorem intact {x : Node} (e : Rec s v x) : Rec (s6496 s) v x:=by
  refine ⟨e.valid,?_⟩
  rw [← Finish.stored_eq,Finish.stored,stillThere s e.valid (by decide) (by decide),
    stillThere s e.valid (by decide) (by decide),stillThere s e.valid (by decide) (by decide)]
  exact (Finish.stored_eq s v).trans e.read
theorem commit (pc : s.pc=word 6496) (ptr : PairBase s) (save : Saved s)
   (left : Rec s (s.getReg .x5) x.val) (right : Rec s (s.getReg .x29) y.val) :
   ∃ t,Steps keygenImage s 5 5 t∧Finish.Decided t (some (x,y)):=by
 have keep : Saved (s6496 s):=⟨save.pair,save.ret,save.abi⟩
 refine ⟨_,step6496 pc,⟨rfl,ptr.stackEq,keep,ptr.left,ptr.right,?_,?_⟩⟩
 · rw [leftID left.valid];exact intact left
 · rw [rightID right.valid];exact intact right
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
structure Line (a s : MachineState) (p : Params) (i : Nat) (x : VT) (j n : Nat) : Prop extends Home a s p i where
 item : Rec a (s.getReg .x5) x.val
 lowX : s.getReg .x6=(splitNode x.val).x
 col : s.getReg .x7=word j
 count : s.getReg .x28=word n
theorem nextID (h : Line a s p i x j n) (pc : s.pc=word 6440)
  (lst : Segment a j (y::Y)) :
  ∃ t,Steps keygenImage s 4 4 t∧t.pc=word 6456∧Line a t p i x j n ∧
   Rec a (t.getReg .x29) y.val:=by
 have lim : j<51918:=by
  have q:=lst.fits
  simp only [List.length_cons] at q
  omega
 have ptr : (s6440 s).getReg .x29 =
   s.getReg .x16 + ((s.getReg .x7 <<< (32:Nat)) >>> (30:Nat)):=rfl
 rw [h.chosen,h.col,stepAddress lim] at ptr
 have w:=step6452 (s:=s6440 s) rfl h.same ptr lim
 exact ⟨_,(step6440 pc).trans w,rfl,⟨⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,h.index,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩,h.item,h.lowX,h.col,h.count⟩,head lst⟩
theorem compareEntry (h : Line a s p i x j n) (pc : s.pc=word 6456)
  (v : Rec a (s.getReg .x29) y.val) :
  ∃ t,Steps keygenImage s 6 6 t ∧
   t.pc=(if agree 19 x.val y.val then word 6496 else word 6480) ∧
   Line a t p i x j n∧Rec a (t.getReg .x29) y.val:=by
 have ok : k6456.res.obligs s:=by
  change accessValid (s.getReg .x17 + (s.getReg .x29 <<< (5:Nat)) + 0#64) 8=true
  rw [BitVec.add_zero,h.bank,entrySafe v]
 have check : (s6456 s).pc=if (((s.getMem (s.getReg .x17 + (s.getReg .x29 <<< (5:Nat))) ^^^
   s.getReg .x6) &&& s.getReg .x15) == 0) then word 6496 else word 6480:=rfl
 rw [h.bank,entryRead v h.same,h.lowX,h.mask] at check
 change (s6456 s).pc=if lowMatch 19 (splitNode x.val).x (splitNode y.val).x then word 6496 else
  word 6480 at check
 rw [lowMatch_ok 19 (by decide)] at check
 exact ⟨_,step6456 pc ok,check,⟨⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,h.index,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩,h.item,h.lowX,h.col,h.count⟩,v⟩
theorem probe (h : Line a s p i x j n) (pc : s.pc=word 6440)
  (lst : Segment a j (y::Y)) :
  ∃ t,Steps keygenImage s 10 10 t ∧
   t.pc=(if agree 19 x.val y.val then word 6496 else word 6480) ∧
   Line a t p i x j n∧Rec a (t.getReg .x29) y.val:=by
 obtain ⟨_,u,e,k,v⟩:=nextID h pc lst
 obtain ⟨_,w,q,g,b⟩:=compareEntry k e v
 exact ⟨_,u.trans w,q,g,b⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
theorem word_succ (n : Nat) : word n + 1#64=word (n+1):=by
 unfold word;rw [BitVec.ofNat_add]
theorem word_pred (n : Nat) : word (n+1) + 0xffffffffffffffff#64=word n:=by
 rw [← word_succ,BitVec.add_assoc,show 1#64 + 0xffffffffffffffff#64=0#64 by rfl,BitVec.add_zero]
theorem word_injective (hm : m≤51918) (hn : n≤51918) : word m=word n ↔ m=n:=by
 rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
  Nat.mod_eq_of_lt (show m<2^64 by omega),Nat.mod_eq_of_lt (show n<2^64 by omega)]
theorem nonzero (hn : n≤51918) : (word n != (0:Word))=decide (n≠0):=by
 apply Bool.eq_iff_iff.mpr
 change (word n != word 0)=true ↔ _
 simp only [bne_iff_ne,ne_eq,word_injective hn (show 0≤51918 by decide),decide_eq_true_eq]
theorem decr (h : Line a s p i x j (n+1)) (pc : s.pc=word 6480)
  (hn : n≤51918) :
  ∃ t,Steps keygenImage s 3 3 t ∧
   t.pc=(if n=0 then word 6492 else word 6440)∧Line a t p i x (j+1) n:=by
 have r:=step6480 pc
 have cnt : (s6480 s).getReg .x28=s.getReg .x28 + 0xffffffffffffffff#64:=rfl
 have col : (s6480 s).getReg .x7=s.getReg .x7 + 1#64:=rfl
 let w:=E.bin .add (.reg .x28) (.c 0xffffffffffffffff#64)
 have pcDef : k6480.res.pc = .ite .ne w (.c 0#64) (.c (word 6440)) (.c (word 6492)):=by rfl
 rw [h.count,word_pred] at cnt
 rw [h.col,word_succ] at col
 have calcVal : w.eval s=word n:=cnt
 have test : CmpOp.ne.eval (w.eval s) (E.eval s (.c 0#64))=decide (n≠0):=by
  rw [calcVal];exact nonzero hn
 have atEnd : (s6480 s).pc=if n=0 then word 6492 else word 6440:=by
  rw [s6480,Result.toState_pc,pcDef,E.eval]
  rw [test]
  simp only [decide_eq_true_eq,ne_eq,ite_not,E.eval]
 exact ⟨_,r,atEnd,⟨⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,h.index,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩,h.item,h.lowX,col,cnt⟩⟩
def Verdict (a t : MachineState) (p : Params) (i : Nat) : Option Pick→ Prop
 | none=>t.pc=word 6388∧Home a t p i
 | some z=>Finish.Decided t (some z)
theorem doneRow (h : Home a s p i) (pc : s.pc=word 6492) :
  ∃ t,Steps keygenImage s 1 1 t∧Verdict a t p i none :=
 ⟨_,step6492 pc,rfl,⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,h.index,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
theorem inner (saved : Saved a) (lst : Segment a j Y) (non : Y ≠ [])
   (h : Line a s p i x j Y.length) (pc : s.pc=word 6440) :
   ∃ t n,Steps keygenImage s n n t∧n ≤ 13 * Y.length + 5 ∧
     Verdict a t p i (firstRight 19 x Y):=by
 induction Y generalizing j s with
 | nil=>contradiction
 | cons y Y ih =>
   obtain ⟨t,r,e,k,b⟩:=probe h pc lst
   rw [first_cons]
   by_cases hit : agree 19 x.val y.val=true
   · rw [if_pos hit] at e ⊢
     obtain ⟨u,w,f⟩:=commit e k.toPairBase (savedSame k.same saved)
       (recSame k.item k.same) (recSame b k.same)
     exact ⟨_,_,r.trans w,by simp only [List.length_cons];omega,f⟩
   rw [if_neg hit] at e ⊢
   have bound : Y.length ≤ 51918:=by
     have:=lst.fits;simp only [List.length_cons] at this;omega
   obtain ⟨u,m,q,v⟩:=decr k e bound
   by_cases nil : Y=[]
   · subst Y
     rw [List.length_nil,if_pos rfl] at q
     obtain ⟨_,w,f⟩:=doneRow v.toHome q
     exact ⟨_,_,(r.trans m).trans w,by simp,f⟩
   rw [if_neg (fun z=>nil (List.length_eq_zero_iff.mp z))] at q
   obtain ⟨_,_,w,lim,f⟩:=ih (tail lst) nil v q
   exact ⟨_,_,(r.trans m).trans w,by simp only [List.length_cons];omega,f⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
theorem chooseRow (h : Home a s p i) (pc : s.pc=word 6396) (n : p.cols≤51918) :
  ∃ t,Steps keygenImage s 1 1 t ∧
   t.pc=(if p.cols=0 then word 6388 else word 6400)∧Home a t p i:=by
 have next : (s6396 s).pc =
   if (s.getReg .x13 == word 0) then word 6388 else word 6400:=by rfl
 rw [h.cols] at next
 simp only [beq_iff_eq,word_injective n (show 0≤51918 by decide)] at next
 exact ⟨_,step6396 pc,next,⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,h.index,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩⟩
theorem startRow (h : Home a s p i) (pc : s.pc=word 6400)
  (lst : Segment a (p.left+i) (x::X)) :
  ∃ t,Steps keygenImage s 10 10 t∧t.pc=word 6440∧Line a t p i x p.right p.cols:=by
 have lim : p.left+i<51918:=by
  have q:=lst.fits
  simp only [List.length_cons] at q
  omega
 have ptr : (s6400 s).getReg .x5=s.getReg .x16 +
   (((s.getReg .x12 + s.getReg .x11) <<< (32:Nat)) >>> (30:Nat)):=by rfl
 rw [h.chosen,h.leftOffset,h.index,sumAddress lim] at ptr
 have xstep:=step6416 (s:=s6400 s) rfl h.same ptr lim
 let u:=inPlace (s6400 s) .x5 (which a (p.left+i))
 have e : Rec a (u.getReg .x5) x.val:=head lst
 have ok : k6420.res.obligs u:=by
  change accessValid (s.getReg .x17 + (u.getReg .x5 <<< (5:Nat)) + 0#64) 8=true
  rw [BitVec.add_zero,h.bank,entrySafe e]
 have ystep:=step6420 (s:=u) rfl ok
 have lowX : (s6420 u).getReg .x6=s.getMem (s.getReg .x17 + (u.getReg .x5 <<< (5:Nat))):=by rfl
 rw [h.bank,entryRead e h.same] at lowX
 exact ⟨_,((step6400 pc).trans xstep).trans ystep,
  rfl,⟨⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,h.index,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩,e,lowX,h.rightOffset,h.cols⟩⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
theorem row (h : Home a s p i) (pc : s.pc=word 6396) (sv : Saved a)
   (left : Segment a (p.left+i) (x::X)) (right : Segment a p.right Y) (eq : p.cols=Y.length) :
   ∃ t n,Steps keygenImage s n n t∧n ≤ 16+13*Y.length∧Verdict a t p i (firstRight 19 x Y):=by
 have size : p.cols≤51918:=by have:=right.fits;omega
 obtain ⟨t,w,c,k⟩:=chooseRow h pc size
 by_cases zero : Y=[]
 · subst Y
   rw [List.length_nil] at eq
   rw [if_pos eq] at c
   exact ⟨_,_,w,by decide,c,k⟩
 rw [if_neg (fun e=>zero (List.length_eq_zero_iff.mp (eq.symm.trans e)))] at c
 obtain ⟨u,q,d,r⟩:=startRow k c left
 rw [eq] at r
 obtain ⟨_,_,m,fee,out⟩:=inner sv right zero r d
 exact ⟨_,_,(w.trans q).trans m,by omega,out⟩
theorem advanceRow (h : Home a s p i) (pc : s.pc=word 6388)
  (hr : i+1≤p.rows) (lim : p.rows≤51918) :
  ∃ t,Steps keygenImage s 2 2 t ∧
   t.pc=(if i+1=p.rows then word 6664 else word 6396)∧Home a t p (i+1):=by
 have idx : (s6388 s).getReg .x11=s.getReg .x11 + 1#64:=rfl
 have c : (s6388 s).pc =
   if (s.getReg .x11 + 1#64 == s.getReg .x10) then word 6664 else word 6396:=by rfl
 rw [h.index,word_succ] at idx
 rw [h.index,word_succ,h.rows] at c
 simp only [beq_iff_eq,word_injective (hr.trans lim) lim] at c
 exact ⟨_,step6388 pc,c,⟨⟨h.stackEq,h.left,h.right⟩,h.same,h.rows,idx,h.leftOffset,h.cols,h.rightOffset,h.mask,h.chosen,h.bank⟩⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
theorem outer (h : Home a s p i) (pc : s.pc=word 6396) (sv : Saved a)
   (left : Segment a (p.left+i) X) (right : Segment a p.right Y)
   (live : X ≠ []) (rows : i+X.length=p.rows) (cols : p.cols=Y.length) :
   ∃ t n,Steps keygenImage s n n t∧n ≤ X.length*(18+13*Y.length) ∧
     Finish.Decided t (pairs 19 X Y).head? := by
 induction X generalizing s i with
 | nil=>contradiction
 | cons x X ih =>
   obtain ⟨t,n,w,cost,k⟩:=row h pc sv left right cols
   rw [pairs_cons]
   cases hit : firstRight 19 x Y with
   | some xy =>
     rw [hit] at k
     exact ⟨_,_,w,by rw [List.length_cons,Nat.succ_mul];omega,k⟩
   | none =>
     rw [hit] at k
     obtain ⟨c,e⟩:=k
     have lim:=left.fits
     simp only [List.length_cons] at lim rows
     obtain ⟨u,r,d,b⟩:=advanceRow e c (by omega) (by omega)
     by_cases last : X=[]
     · subst X
       simp only [List.length_nil] at rows
       rw [if_pos rows] at d
       exact ⟨_,_,w.trans r,by simp only [List.length_cons,List.length_nil,zero_add,one_mul];omega,
         d,b.stackEq,savedSame b.same sv⟩
     have nz : X.length≠0:=fun eq=>last (List.length_eq_zero_iff.mp eq)
     rw [if_neg (by omega)] at d
     have rest : Segment a (p.left+(i+1)) X:=by rw [← Nat.add_assoc];exact tail left
     obtain ⟨_,_,q,fee,out⟩:=ih b d rest last (by omega)
     exact ⟨_,_,(w.trans r).trans q,by rw [List.length_cons,Nat.succ_mul];omega,out⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
def cursorField (s : MachineState) (k j : Nat):=s.getWord32 (cellAt .key k j)
structure Lists (a : MachineState) (l r : Nat) (X Y : List VT) : Prop where
 left : Segment a l X
 right : Segment a r Y
 leftOffset : cursorField a 2 6=small l
 rightOffset : cursorField a 3 6=small r
 rows : cursorField a 2 10=small X.length
 cols : cursorField a 3 10=small Y.length
 mask : cursorField a 1 3=small 524287
structure Fallback (s : MachineState) (X Y : List VT) : Prop extends PairBase s where
 pc : s.pc=word 6332
 save : Saved s
 layout : ∃ l r,Lists s l r X Y
 leftBound : X.length≤7183
 rightBound : Y.length≤7183
variable {l r : Nat}
theorem widen (smallN : n≤51918) : (small n).setWidth 64=word n:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_setWidth,word,small,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
  Nat.mod_eq_of_lt (show n<2^32 by omega)]
theorem widenSigned (smallN : n≤51918) : (small n).signExtend 64=word n:=by
 have e : (small n).msb=false:=by
  rw [BitVec.msb_eq_decide,small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n<2^32 by omega)]
  apply decide_eq_false
  omega
 rw [BitVec.signExtend_eq_setWidth_of_msb_false e,widen smallN]
theorem checkLeft (_f : Fallback a X Y) (r : Lists a l m X Y) :
  let t:=s6332 a
  t.pc=(if X.length=0 then word 6664 else word 6348) ∧
  t.getReg .x10=word X.length∧t.getReg .x15=8424808:=by
 have cap:=r.left.fits
 have lim : X.length ≤ 51918:=by omega
 have value : (cursorField a 2 10).zeroExtend 64=word X.length:=by
  rw [r.rows];exact widen lim
 have test : (s6332 a).pc =
   if ((cursorField a 2 10).zeroExtend 64 == word 0) then word 6664 else word 6348:=by rfl
 rw [value] at test
 simp only [beq_iff_eq,word_injective lim (show 0≤51918 by decide)] at test
 exact ⟨test,value,rfl⟩
theorem initFields (f : Fallback a X Y) (r : Lists a l m X Y) :
  Home a (s6348 (s6332 a)) ⟨l,m,X.length,Y.length⟩ 0:=by
 have L:=r.left.fits
 have R:=r.right.fits
 have p : (cursorField a 2 6).signExtend 64=word l:=by
  rw [r.leftOffset,widenSigned (by omega)]
 have q : (cursorField a 3 6).signExtend 64=word m:=by
  rw [r.rightOffset,widenSigned (by omega)]
 have t : (cursorField a 3 10).zeroExtend 64=word Y.length:=by
  rw [r.cols];exact widen (by omega)
 have mask : (cursorField a 1 3).zeroExtend 64=524287:=by rw [r.mask];rfl
 exact ⟨⟨f.stackEq,f.left,f.right⟩,rfl,(checkLeft f r).2.1,rfl,p,t,q,mask,rfl,rfl⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
theorem selection (f : Fallback a X Y) :
   ∃ t n,Steps keygenImage a n n t∧n ≤ 14 + X.length*(18 + 13*Y.length) ∧
     Finish.Decided t (pairs 19 X Y).head? := by
 obtain ⟨l,r,data⟩:=f.layout
 obtain ⟨ptr,_,table⟩:=checkLeft f data
 have e:=step6332 f.pc
 by_cases nil : X=[]
 · subst X
   rw [List.length_nil,if_pos rfl] at ptr
   exact ⟨_,_,e,by simp,ptr,f.stackEq,savedSame (a:=a) rfl f.save⟩
 rw [if_neg (fun h=>nil (List.length_eq_zero_iff.mp h))] at ptr
 have j:=step6348 ptr table
 obtain ⟨t,n,w,cost,last⟩:=outer (initFields f data) rfl f.save data.left data.right
   nil (Nat.zero_add _) rfl
 exact ⟨_,_,(e.trans j).trans w,by omega,last⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
def watch {A : Type} (h : Hash) (p : CoreJob A):=play h p.run
theorem watch_bind {A B : Type} (h : Hash) (p : CoreJob A) (k : A→ CoreJob B) :
    watch h (p >>= k) =
      let r:=watch h p
      let t:=watch h (k r.2)
      (r.1 ++ t.1,t.2) :=
  play_link p.run (fun x=>(k x).run) h
theorem watch_pure {A : Type} (h : Hash) (x : A) : watch h (pure x)=([],x):=rfl
def initialFill (c : Ctx) (l r : Tr) :=
 fillM 19 (nextM c l 8 0) (nextM c r 8 1) (l.cap+r.cap)
  ⟨St.init l,St.init r,[],[],[]⟩
def completeLists (h : Hash) (c : Ctx) (l r : Tr) (e : Half) : Paid.Log × Option Pick :=
 let left:=watch h (batchM c l 8 0 e.l)
 let right:=watch h (batchM c r 8 1 e.r)
 (left.1 ++ right.1,(pairs 19 left.2.2 right.2.2).head?)
def decided (h : Hash) (c : Ctx) (l r : Tr) (e : Half) : Paid.Log × Option Pick :=
 match e.q with
 | p :: _=>([],some p)
 | []=>completeLists h c l r e
theorem search (h : Hash) (c : Ctx) (l r : Tr) :
   watch h (searchM c (.join 19 1 l r) 9) =
     let f:=watch h (initialFill c l r)
     let u:=decided h c l r f.2.2
     (f.1 ++ u.1,u.2):=by
 rw [searchM,watch_bind]
 change (let w := watch h (initialFill c l r)
         let f := watch h (match w.2.2.q with
           | p :: _=>pure (some p)
           | []=>do
             let L ← batchM c l 8 0 w.2.2.l
             let R ← batchM c r 8 1 w.2.2.r
             pure (pairs 19 L.2 R.2).head?)
         (w.1 ++ f.1,f.2))=_
 generalize watch h (initialFill c l r)=z
 obtain ⟨t,_,v⟩:=z
 dsimp only
 unfold decided
 cases e : v.q with
 | cons p xs=>rfl
 | nil =>
   simp only [completeLists,watch_bind,watch_pure,List.append_nil]
def side (j : Nat):=shape 3 156 7 1 j
def context (xs : List Node):=treeCtx 3 0 xs
def front (h : Hash) (xs : List Node):=watch h (initialFill (context xs) (side 0) (side 1))
theorem entry_expansion (xs : List Node) : topMatch xs=searchM (context xs) (.join 19 1 (side 0) (side 1)) 9:=by
 have e : htShape 3 = .join 19 1 (side 0) (side 1):=by rfl
 rw [topMatch,e,show ht 3=9 by rfl]
 rfl
attribute [local irreducible] watch searchM play side initialFill context
set_option maxHeartbeats 70000 in
theorem pick_split (h : Hash) (xs : List Node) :
  picked h xs =
   let f:=front h xs
   let u:=decided h (context xs) (side 0) (side 1) f.2.2
   (f.1 ++ u.1,u.2):=by
 have s:=search h (context xs) (side 0) (side 1)
 rw [picked,entry_expansion]
 unfold watch at s
 unfold front watch
 exact s
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
def fillArg (s : MachineState):=s6276 s
def batchLeft (s : MachineState):=s6308 (s6304 s)
def batchRight (s : MachineState):=s6320 s
structure Entry (s : MachineState) : Prop extends PairBase s where
 save : Saved s
 pc : s.pc=word 7464
 ra : s.getReg .x1=word 6304
 root : s.getReg .x10=1
 x : s.getReg .x11=Finish.choice
 y : s.getReg .x12=Finish.choice + 4
structure ReturnAt (s : MachineState) (pc' : Nat) : Prop extends PairBase s where
 save : Saved s
 pc : s.pc=word pc'
structure BatchArg (s : MachineState) (i ra' : Nat) : Prop extends PairBase s where
 save : Saved s
 pc : s.pc=word 7912
 ra : s.getReg .x1=word ra'
 side : s.getReg .x10=word i
theorem launchFill (pc : s.pc=word 6276) (sp : s.getReg .x2=stack .key) (sv : Saved s) :
  Steps keygenImage s 7 7 (fillArg s)∧Entry (fillArg s)∧(fillArg s).mem=s.mem :=
 ⟨step6276 pc,⟨⟨sp,rfl,rfl⟩,savedSame (a:=s) rfl sv,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
theorem dispatch (_h : ReturnAt s 6304) :
  (s6304 s).pc=if s.getReg .x10=0 then word 6308 else word 6516:=by
 have next : (s6304 s).pc=if (s.getReg .x10 != 0) then word 6516 else word 6308:=by rfl
 simpa only [bne_iff_ne,ne_eq,ite_not] using next
theorem launchLeft (h : ReturnAt s 6304) (zero : s.getReg .x10=0) :
  Steps keygenImage s 4 4 (batchLeft s)∧BatchArg (batchLeft s) 2 6320 ∧
  (batchLeft s).mem=s.mem:=by
 have pc:=dispatch h
 rw [if_pos zero] at pc
 exact ⟨(step6304 h.pc).trans (step6308 pc),⟨⟨h.stackEq,h.left,h.right⟩,
  savedSame (a:=s) rfl h.save,rfl,rfl,rfl⟩,rfl⟩
theorem launchRight (h : ReturnAt s 6320) :
  Steps keygenImage s 3 3 (batchRight s)∧BatchArg (batchRight s) 3 6332 ∧
  (batchRight s).mem=s.mem :=
 ⟨step6320 h.pc,⟨⟨h.stackEq,h.left,h.right⟩,
  savedSame (a:=s) rfl h.save,rfl,rfl,rfl⟩,rfl⟩
theorem lazyHit (h : ReturnAt s 6304) (nonzero : s.getReg .x10 ≠ 0)
  (left : Rec s (Finish.idAt s 0) x.val) (right : Rec s (Finish.idAt s 4) y.val) :
  Steps keygenImage s 1 1 (s6304 s)∧Finish.Decided (s6304 s) (some (x,y)):=by
 have pc:=dispatch h
 rw [if_neg nonzero] at pc
 exact ⟨step6304 h.pc,⟨pc,h.stackEq,savedSame (a:=s) rfl h.save,h.left,h.right,
  recSame left rfl,recSame right rfl⟩⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
def allowed:=68597871620
def rowCap (X Y : List VT):=14 + X.length*(18+13*Y.length)
def finalPair (X Y : List VT):=(pairs 19 X Y).head?
def TwoCalls (h : Hash) (s : MachineState) (fee : Nat) (L R : Paid.Log) (X Y : List VT) :=
 ∃ u t i d b j f k,
  Walk keygenImage h (batchLeft s) u L i d b∧ReturnAt u 6320 ∧
  Walk keygenImage h (batchRight u) t R j f k∧Fallback t X Y ∧
  fee + (4+d+3+f+rowCap X Y) + Finish.tailFee (finalPair X Y) ≤ allowed
def Remainder (h : Hash) (s : MachineState) (fee : Nat) (l : Paid.Log) (p : Option Pick) :=
 ∃ u n c b,Walk keygenImage h s u l n c b∧Finish.Decided u p ∧
  fee + c + Finish.tailFee p ≤ allowed
variable {h : Hash} {L R : Paid.Log} {fee : Nat}
theorem afterTwo (r : ReturnAt s 6304) (zero : s.getReg .x10=0)
  (calls : TwoCalls h s fee L R X Y) :
  Remainder h s fee (L ++ R) (finalPair X Y):=by
 obtain ⟨u,t,_,_,_,_,_,_,left,next,right,arr,lim⟩:=calls
 obtain ⟨_,_,done,bound,final⟩:=selection arr
 have one:=(Walk.ordinary (launchLeft r zero).1).trans left
 have two:=(one.trans (Walk.ordinary (launchRight next).1)).trans right
 have run:=two.trans (Walk.ordinary done)
 simp only [List.nil_append,List.append_nil] at run
 unfold rowCap at lim
 exact ⟨_,_,_,_,run,final,by omega⟩
def Await (h : Hash) (c : Ctx) (l r : Tr) (e : Half) (s : MachineState) (fee : Nat) : Prop :=
 match e.q with
 | p :: _ =>
  s.getReg .x10 ≠ 0∧Rec s (Finish.idAt s 0) p.1.val∧Rec s (Finish.idAt s 4) p.2.val ∧
   fee + 1 + 37 ≤ allowed
 | [] =>
  let left:=watch h (batchM c l 8 0 e.l)
  let right:=watch h (batchM c r 8 1 e.r)
  s.getReg .x10=0∧TwoCalls h s fee left.1 right.1 left.2.2 right.2.2
attribute [local irreducible] watch batchM play
theorem afterFill {e : Half} {c : Ctx} {l r : Tr} (ret : ReturnAt s 6304)
    (state : Await h c l r e s fee) :
    Remainder h s fee (decided h c l r e).1 (decided h c l r e).2:=by
  unfold Await at state
  unfold decided
  cases eq : e.q with
  | nil =>
    rw [eq] at state
    exact afterTwo ret state.1 state.2
  | cons p xs =>
    rw [eq] at state
    obtain ⟨nonzero,a,b,cost⟩:=state
    obtain ⟨x,y⟩:=p
    obtain ⟨w,ok⟩:=lazyHit ret nonzero a b
    exact ⟨_,_,_,_,Walk.ordinary w,ok,cost⟩
end A156.KG.Root
end
section
namespace A156.KG.Root
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {p : Params} {o m n : Nat} {v w : Word}
open A156.Frozen hiding small
attribute [local irreducible] topRows afterFiveRows picked play watch side context front decided
def During (h : Hash) (c : Ctx) (l r : Tr) (f : Paid.Log × (Bool × Half)) (s : MachineState) :=
 ∃ t n fee b,Walk keygenImage h s t f.1 n fee b∧ReturnAt t 6304 ∧
  Await h c l r f.2.2 t (7+fee)
def CallsAt (h : Hash) (xs : List Node) (s : MachineState) :=
 During h (context xs) (side 0) (side 1) (front h xs) s
def Calls : Prop := ∀ (h : Hash) (xs : List Node) (s t : MachineState),
 KeyPrepared s xs→ Installed .key s t xs→ Entry (fillArg t)→ CallsAt h xs (fillArg t)
def Total (h : Hash) (t : MachineState) (r : Paid.Log × Option Pick) :=
 ∃ u n c b,Walk keygenImage h t u r.1 n c b∧Finish.Decided u r.2 ∧
  c + Finish.tailFee r.2 ≤ allowed
theorem connect {h : Hash} {c : Ctx} {l r : Tr} {f : Paid.Log × (Bool × Half)}
    (enter : Steps keygenImage s 7 7 t) (calls : During h c l r f t) :
    Total h s (f.1 ++ (decided h c l r f.2.2).1,(decided h c l r f.2.2).2):=by
  obtain ⟨_,_,_,_,w,ret,state⟩:=calls
  obtain ⟨_,_,_,_,q,ok,cost⟩:=afterFill ret state
  have path:=((Walk.ordinary enter).trans w).trans q
  rw [List.nil_append] at path
  exact ⟨_,_,_,_,path,ok,cost⟩
theorem realize (h : Hash) (xs : List Node) (enter : Steps keygenImage s 7 7 t)
  (calls : CallsAt h xs t) : Total h s (picked h xs):=by
 rw [pick_split]
 exact connect enter calls
end A156.KG.Root
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat} {p : Pick} {z : St}
def last (xs : List VT):=xs.getLast?.getD default
def tapeAt (X Y : List VT) : List Pick :=
 if X.length=Y.length then X.map fun x=>(x,last Y)
 else Y.map fun y=>(last X,y)
def check (b : Nat) (p : Pick):=agree b p.1.val p.2.val
structure Lane (b : Nat) (e : Half) (pos : Nat) : Prop where
 bal : e.xs.length=e.ys.length∨e.xs.length=e.ys.length + 1
 bound : pos ≤ e.ys.length
 queue : e.q=((tapeAt e.xs e.ys).drop pos).filter (check b)
def pushL (b : Nat) (e : Half) (z : St) (x : VT) : Half :=
 { e with l:=z,xs:=e.xs ++ [x],q:=(e.ys.filter fun y=>agree b x.val y.val).map fun y=>(x,y) }
def pushR (b : Nat) (e : Half) (z : St) (y : VT) : Half :=
 { e with r:=z,ys:=e.ys ++ [y],q:=(e.xs.filter fun x=>agree b x.val y.val).map fun x=>(x,y) }
theorem start (l r : St) (b : Nat) : Lane b ⟨l,r,[],[],[]⟩ 0 :=
 ⟨Or.inl rfl,Nat.le_refl _,rfl⟩
theorem Lane.size (_v : Lane b e n) : (tapeAt e.xs e.ys).length=e.ys.length:=by
 unfold tapeAt
 split <;> simp_all only [List.length_map]
theorem Lane.push_left (_v : Lane b e n) (eq : e.xs.length=e.ys.length) (x : VT) (z : St) :
   Lane b (pushL b e z x) 0:=by
 refine ⟨Or.inr ?_,Nat.zero_le _,?_⟩
 · simp only [pushL,List.length_append,List.length_cons,List.length_nil,eq]
 · simp only [pushL,tapeAt,List.length_append,List.length_cons,List.length_nil,eq,
     Nat.add_one_ne_self,if_false,last,List.getLast?_concat,Option.getD_some,List.drop_zero,
     List.filter_map]
   rfl
theorem Lane.push_right (v : Lane b e n) (ne : e.xs.length≠e.ys.length) (y : VT) (z : St) :
   Lane b (pushR b e z y) 0:=by
 have eq:=v.bal.resolve_left ne
 refine ⟨Or.inl ?_,Nat.zero_le _,?_⟩
 · simp only [pushR,List.length_append,List.length_cons,List.length_nil,eq]
 · simp only [pushR,tapeAt,List.length_append,List.length_cons,List.length_nil,eq,
     if_true,last,List.getLast?_concat,Option.getD_some,List.drop_zero,List.filter_map]
   rfl
theorem Lane.exhausted (v : Lane b e n) (done : e.ys.length ≤ n) : e.q=[]:=by
 rw [v.queue,List.drop_eq_nil_of_le (v.size ▸ done : (tapeAt e.xs e.ys).length ≤ n)]
 rfl
theorem Lane.compare (v : Lane b e n) (read : (tapeAt e.xs e.ys)[n]? = some p) :
   if check b p then ∃ tail,e.q=p::tail∧Lane b {e with q:=tail} (n+1)
   else Lane b e (n+1):=by
 obtain ⟨lt,val⟩:=List.getElem?_eq_some_iff.mp read
 have le : n+1 ≤ e.ys.length:=by rwa [← v.size]
 have step:=v.queue
 rw [List.drop_eq_getElem_cons lt,val,List.filter_cons] at step
 split
 · rename_i hit
   rw [if_pos hit] at step
   exact ⟨_,step,⟨v.bal,le,rfl⟩⟩
 · rename_i miss
   rw [if_neg miss] at step
   exact ⟨v.bal,le,step⟩
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
def seen : St→ Nat
 | .tip xs=>xs.length
 | .join xs _ _ _ _ _=>xs.length
def room (t : Tr) (s : St):=t.cap - seen s
def enough (l r : Tr) (e : Half) (fuel : Nat):=room l e.l + room r e.r ≤ fuel
variable {h : Hash} {c : Ctx} {l r tr : Tr} {e : Half} {v w : St}
variable {n fuel : Nat} {events : Paid.Log}
theorem adequate (e : Half) (l r : Tr) : enough l r e (l.cap + r.cap) :=
 Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)
theorem silent (zero : room tr v=0) (c : Ctx) (k i : Nat) :
  nextM c tr k i v=pure (none,v):=by
 cases tr <;> cases v <;> simp only [room,seen,Tr.cap] at zero <;> rw [nextM]
 all_goals first | rfl | exact if_neg (by omega) | simp
theorem next_some
   (ok : watch h (nextM c tr k i v)=(events,some x,w)) :
   room tr v=room tr w + 1:=by
 cases tr with
 | tip n =>
   cases v with
   | join=>rw [nextM,watch_pure] at ok <;> cases ok
   | tip xs =>
     rw [nextM] at ok
     split at ok
     · simp only [watch_bind,watch_pure,List.append_nil,Prod.mk.injEq] at ok
       rw [← ok.2.2]
       simp only [room,seen,Tr.cap,List.length_append,List.length_singleton]
       omega
     · rw [watch_pure] at ok;cases ok
 | join b n l r =>
   cases v with
   | tip=>rw [nextM,watch_pure] at ok <;> cases ok
   | join xs a d X Y q =>
     rw [nextM] at ok
     split at ok
     · rw [watch_bind] at ok
       generalize watch h (fillM ..)=mid at ok
       obtain ⟨calls,flag,l2,r2,xs2,ys2,q2⟩:=mid
       dsimp only at ok
       cases flag <;> cases q2 <;> simp only [watch_bind,watch_pure,List.append_nil,
         Prod.mk.injEq,reduceCtorEq,and_false,false_and] at ok
       rw [← ok.2.2]
       simp only [room,seen,Tr.cap,List.length_append,List.length_singleton]
       omega
     · rw [watch_pure] at ok;cases ok
theorem enough.left (a : enough l r e fuel)
  (ok : watch h (nextM c l k i e.l)=(events,some x,v)) :
  enough l r (pushL b e v x) (fuel-1):=by
 have:=next_some ok
 unfold enough at *
 simp only [pushL]
 omega
theorem enough.right (a : enough l r e fuel)
  (ok : watch h (nextM c r k i e.r)=(events,some y,v)) :
  enough l r (pushR b e v y) (fuel-1):=by
 have:=next_some ok
 unfold enough at *
 simp only [pushR]
 omega
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {h : Hash} {c : Ctx} {l r : Tr} {e : Half} {v : St}
variable {fuel : Nat} {calls : Paid.Log} {q : List Pick} {p : Pick}
abbrev Status:=Paid.Log × Bool × Half
def go (h : Hash) (c : Ctx) (b : Nat) (l r : Tr) (k i fuel : Nat) (e : Half) : Status :=
 watch h (fillM b (nextM c l (k-1) (2*i)) (nextM c r (k-1) (2*i+1)) fuel e)
def add (calls : Paid.Log) (w : Status) : Status:=(calls ++ w.1,w.2)
theorem hit (pending : e.q=p::q) :
  go h c b l r k i fuel e=([],true,e):=by
 unfold go
 cases fuel <;> simp only [fillM,pending,List.isEmpty_cons,Bool.not_false,if_true,watch_pure]
theorem left (a : enough l r e fuel) (empty : e.q=[]) (eq : e.xs.length=e.ys.length) :
   go h c b l r k i fuel e =
     let call:=watch h (nextM c l (k-1) (2*i) e.l)
     add call.1 (match call.2.1 with
       | none=>([],false,{ e with l:=call.2.2 })
       | some x=>go h c b l r k i (fuel-1) (pushL b e call.2.2 x)):=by
 cases fuel with
 | zero =>
   have last : room l e.l=0:=by unfold enough at a; omega
   rw [go,fillM,silent last,watch_pure,show (!e.q.isEmpty)=false by rw [empty]; rfl]
   rfl
 | succ n =>
   rw [go,fillM,empty,if_neg (by decide),if_pos eq,watch_bind]
   generalize watch h (nextM c l (k-1) (2*i) e.l)=d
   obtain ⟨log,o,s⟩:=d
   cases o <;> rfl
theorem right (a : enough l r e fuel) (empty : e.q=[]) (ne : e.xs.length≠e.ys.length) :
   go h c b l r k i fuel e =
     let call:=watch h (nextM c r (k-1) (2*i+1) e.r)
     add call.1 (match call.2.1 with
       | none=>([],false,{ e with r:=call.2.2 })
       | some y=>go h c b l r k i (fuel-1) (pushR b e call.2.2 y)):=by
 cases fuel with
 | zero =>
   have last : room r e.r=0:=by unfold enough at a; omega
   rw [go,fillM,silent last,watch_pure,show (!e.q.isEmpty)=false by rw [empty]; rfl]
   rfl
 | succ n =>
   rw [go,fillM,empty,if_neg (by decide),if_neg ne,watch_bind]
   generalize watch h (nextM c r (k-1) (2*i+1) e.r)=d
   obtain ⟨log,o,s⟩:=d
   cases o <;> rfl
theorem root_go (h : Hash) (xs : List Node) :
  front h xs=go h (context xs) 19 (side 0) (side 1) 9 0 ((side 0).cap+(side 1).cap)
   ⟨St.init (side 0),St.init (side 1),[],[],[]⟩:=rfl
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
def machine : List (BitVec 32) := [
  0xfa010113, 0x04113c23, 0x04813823, 0x04913423, 0x05213023, 0x03313c23, 0x03413823, 0x03513423,
  0x03613023, 0x01713c23, 0x01813823, 0x01913423, 0x00060413, 0x00058493, 0x02051593, 0x0205d593,
  0x0015191b, 0x02091513, 0x02055513, 0x02c00613, 0x02c50a33, 0x00809537, 0xd6850513, 0x01450a33,
  0x01ca0a93, 0x014a0b13, 0x02c585b3, 0x00b50533, 0x02050b93, 0x00c50c13, 0x00190993, 0x00202537,
  0x6a850c93, 0x000aa503, 0x048a2583, 0x06b51663, 0x0c050663, 0x040a2583, 0x00b50533, 0xfff50513,
  0x00a42023, 0x000ba503, 0x000aa583, 0x0ab57863, 0x000b2583, 0x00150613, 0x00cba023, 0x00a58533,
  0x00a4a023, 0x00046583, 0x02051513, 0x01b55513, 0x00ac8533, 0x00053503, 0x00559593, 0x00bc85b3,
  0x0005b583, 0x000c6603, 0x00a5c533, 0x00c57533, 0xfa051ae3, 0x0940006f, 0x000b2583, 0x00b50533,
  0xfff50513, 0x00a4a023, 0x000ba503, 0x048a2583, 0x06b57063, 0x040a2583, 0x00150613, 0x00cba023,
  0x00a58533, 0x00a42023, 0x0004e583, 0x00559593, 0x00bc85b3, 0x0005b583, 0x02051513, 0x01b55513,
  0x00ac8533, 0x00053503, 0x000c6603, 0x00b54533, 0x00c57533, 0xfa051ae3, 0x0300006f, 0x00090513,
  0x00001097, 0x8dc080e7, 0x00051c63, 0x0200006f, 0x00098513, 0x00001097, 0x8c8080e7, 0x00050863,
  0x000ba023, 0xf01ff06f, 0x00100513, 0x05813083, 0x05013403, 0x04813483, 0x04013903, 0x03813983,
  0x03013a03, 0x02813a83, 0x02013b03, 0x01813b83, 0x01013c03, 0x00813c83, 0x06010113, 0x00008067]
theorem page : CodeAt keygenImage (word 7464) machine := by
  have e : machine = Site.key.chunk 7464 112 := by unfold machine; rfl
  rw [e]
  exact Site.key.loc _ _ (by decide) (by decide) (by decide)
def cut (p : Nat) := machine.drop ((p-7464)/4)
def placed (p : Nat) := 7464 ≤ p ∧ p<7912 ∧ p%4=0
theorem placed.atPC {p : Nat} (a : placed p) : CodeAt keygenImage (word p) (cut p) := by
  have len : machine.length = 112 := rfl
  have cap : (cut p).length ≤ 112 := by unfold cut;rw [List.length_drop];omega
  unfold placed at a
  have pc : (word p).toNat = p := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [pc,show (p-4096)/4 = ((word 7464).toNat-4096)/4 + (p-7464)/4 by
    rw [show (word 7464).toNat=7464 by rfl];omega,← List.drop_drop]
  obtain ⟨ys,e⟩ := page.2.2.2
  rw [← e,List.drop_append]
  exact List.prefix_append _ _
def raw (p : Nat) := (cut p).head?.bind singleOp
variable {p n c : Nat} {op : Micro} {res : Result}
theorem instruction (a : placed p) (e : raw p = some (op,c))
    (pc : s.pc = word p) (r : op.exec s = some t) : Steps keygenImage s 1 c t := by
  have site := a.atPC
  unfold raw at e
  cases shape : cut p with
  | nil => rw [shape] at e;contradiction
  | cons w l =>
    rw [shape] at site e
    have read := site.fetch s pc
    simp only [List.head?_cons,Option.bind_some,singleOp] at e
    cases h : decodeInstruction w with
    | none => rw [h] at e; contradiction
    | some ins =>
      rw [h] at read e
      cases hc : classify ins with
      | none => simp [hc] at e
      | some m =>
        simp only [Option.bind_some,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact (Steps.step read ((classify_sound hc s).trans r) (.refl _)).of_eq rfl (Nat.add_zero _)
def run (p n : Nat) := symRun {} (cut p) (word p) n
theorem block (a : placed p) (e : run p n = some res)
    (pc : s.pc = word p) (ok : res.obligs s) :
    Steps keygenImage s res.steps res.cycles (res.toState s) :=
  symRun_sound e a.atPC s pc ok
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
structure Plan where
 id : Nat
 xout : Word
 yout : Word
 bx : Nat
 byId : Nat
 bits : Nat
inductive Cell where
 | x | y | pos | countX | countY | baseX | baseY | mask
 deriving DecidableEq
def childPtr (p : Plan):=word (8424808 + 88*p.id)
def selfPtr (p : Plan):=word (8424808 + 44*p.id)
def Plan.loc (p : Plan) : Cell→ Word
 | .x=>p.xout
 | .y=>p.yout
 | .pos=>selfPtr p + word 32
 | .countX=>childPtr p + word 28
 | .countY=>childPtr p + word 72
 | .baseX=>childPtr p + word 20
 | .baseY=>childPtr p + word 64
 | .mask=>selfPtr p + word 12
def Outside (x : Word) : Prop:=x.toNat < 2107048∨8447336 ≤ x.toNat
structure Legal (p : Plan) : Prop where
 id : 1 ≤ p.id∧p.id < 256
 bits : p.bits ≤ 19
 xok : accessValid p.xout 4=true
 yok : accessValid p.yout 4=true
 xd : Outside p.xout
 yd : Outside p.yout
 neq : p.xout ≠ p.yout
variable {p : Plan} {j1 j2 : Cell}
theorem Legal.valid (a : Legal p) (c : Cell) : accessValid (p.loc c) 4=true:=by
 have:=a.id
 cases c with
 | x=>exact a.xok
 | y=>exact a.yok
 | _ =>
  simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,Plan.loc,childPtr,
   selfPtr,word,← BitVec.ofNat_add,BitVec.toNat_ofNat]
  change _ + 4 ≤ 16777216∧_
  rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)]
  omega
theorem Legal.aligned (a : Legal p) (c : Cell) : (p.loc c).toNat % 4=0:=by
 have h:=a.valid c
 rw [accessValid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact h.2
theorem Legal.apart (a : Legal p) (ne : j1 ≠ j2) : p.loc j1 ≠ p.loc j2:=by
 intro eq
 have f:=congrArg BitVec.toNat eq
 have id:=a.id
 have hx:=a.xd
 have hy:=a.yd
 unfold Outside at hx hy
 cases j1 <;> cases j2
 all_goals first
  | exact ne rfl
  | exact a.neq eq
  | exact a.neq eq.symm
  | (simp only [Plan.loc,childPtr,selfPtr,word,← BitVec.ofNat_add,BitVec.toNat_ofNat
    ] at f; repeat rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)] at f; omega)
def Changed (c : Cell):=c=.x∨c=.y∨c=.pos
theorem Legal.bank (a : Legal p) (w : Changed j1) :
   (p.loc j1).toNat < 2107048∨8424808 ≤ (p.loc j1).toNat:=by
 rcases w with rfl | rfl | rfl
 · change p.xout.toNat < _∨_ ≤ p.xout.toNat
   have:=a.xd;unfold Outside at this;omega
 · change p.yout.toNat < _∨_ ≤ p.yout.toNat
   have:=a.yd;unfold Outside at this;omega
 · have:=a.id
   simp only [Plan.loc,selfPtr,word,← BitVec.ofNat_add,BitVec.toNat_ofNat]
   rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)]
   omega
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
structure Shield (p : Plan) (s t : MachineState) : Prop where
 word32 : ∀ x : Word,x.toNat%4=0→ (∀ j,Changed j→ x ≠ p.loc j)→
  t.getWord32 x=s.getWord32 x
 rest : ∀ x : Word,(∀ j,Changed j→ x ≠ alignToDword (p.loc j))→
  t.getMem x=s.getMem x
def writeAt (s : MachineState) (p : Plan) (j : Cell) (n q : Nat) :=
 (s.setWord32 (p.loc j) (small n)).setPC (word q)
def holds (s : MachineState) (p : Plan) (j : Cell) (n : Nat) :=
 s.getWord32 (p.loc j)=small n
variable {f : Nat} {o' : Cell}
theorem Shield.plain (p : Plan) (m : t.mem=s.mem) : Shield p s t:=by
 constructor <;> intros <;> simp only [MachineState.getWord32,MachineState.getMem,m]
theorem Shield.trans (x : Shield p a s) (y : Shield p s t) : Shield p a t :=
 ⟨fun j h k=>(y.word32 j h k).trans (x.word32 j h k),
  fun j h=>(y.rest j h).trans (x.rest j h)⟩
theorem Shield.write (a : Legal p) (c : Changed o) : Shield p s (writeAt s p o n f):=by
 constructor
 · intro x ax dis
   change (s.setWord32 (p.loc o) (small n)).getWord32 x=_
   rw [Nodes.read_after_write _ _ (a.aligned o) ax,if_neg (dis o c)]
 · intro x dis
   rw [writeAt,MachineState.getMem_setPC,MachineState.setWord32,
     MachineState.getMem_setMem_ne (dis o c)]
theorem Shield.unchanged (u : Shield p s t) (k : Legal p)
  (fixed : ¬Changed o) (h : holds s p o n) : holds t p o n:=by
 rw [holds,u.word32 _ (k.aligned o) (fun j c=>k.apart (fun eq=>fixed (eq ▸ c)))]
 exact h
theorem Shield.keep (u : Shield p s t) (k : Legal p) (smallId : v.toNat < 150810)
  (lo : 2107048 ≤ b) (hi : b ≤ 2107064) :
  t.getMem (Finish.field v b)=s.getMem (Finish.field v b):=by
 apply u.rest
 intro j c eq
 have d:=k.bank c
 have e:=congrArg BitVec.toNat eq
 rw [Finish.field,alignToDword_toNat,BitVec.toNat_add,BitVec.toNat_shiftLeft,
  Nat.shiftLeft_eq,BitVec.toNat_ofNat] at e
 omega
theorem Shield.record {z : Node} (a : Shield p s t) (k : Legal p) (h : Rec s v z) :
    Rec t v z:=by
  refine ⟨h.valid,?_⟩
  rw [← Finish.stored_eq,Finish.stored,a.keep k h.valid (by decide) (by decide),
    a.keep k h.valid (by decide) (by decide),a.keep k h.valid (by decide) (by decide)]
  exact (Finish.stored_eq s v).trans h.read
theorem holds.updated (a : Legal p) : holds (writeAt s p o n f) p o n:=by
 change (s.setWord32 (p.loc o) (small n)).getWord32 (p.loc o)=_
 rw [Nodes.read_after_write _ _ (a.aligned o) (a.aligned o),if_pos rfl]
theorem holds.other (h : holds s p o n) (a : Legal p) (ne : o ≠ o') :
  holds (writeAt s p o' k f) p o n := by
 change (s.setWord32 (p.loc o') (small k)).getWord32 (p.loc o)=_
 rw [Nodes.read_after_write _ _ (a.aligned o') (a.aligned o),if_neg (a.apart ne)]
 exact h
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
structure Regs (p : Plan) (s : MachineState) : Prop where
 y : s.getReg .x8=p.yout
 x : s.getReg .x9=p.xout
 l : s.getReg .x18=word (2*p.id)
 r : s.getReg .x19=word (2*p.id+1)
 ch : s.getReg .x20=childPtr p
 nx : s.getReg .x21=p.loc .countX
 bx : s.getReg .x22=p.loc .baseX
 ps : s.getReg .x23=p.loc .pos
 ms : s.getReg .x24=p.loc .mask
 ds : s.getReg .x25=2107048
structure Bank (m : Nat) (s : MachineState) (X : List VT) : Prop where
 fits : m + X.length ≤ 150810
 items : ∀ i x,X[i]?=some x→ Rec s (word (m+i)) x.val
structure Readout (p : Plan) (s : MachineState) (e : Half) : Prop where
 legal : Legal p
 leftBound : e.xs.length ≤ 7183
 rightBound : e.ys.length ≤ 7183
 lenX : holds s p .countX e.xs.length
 lenY : holds s p .countY e.ys.length
 baseX : holds s p .baseX p.bx
 baseY : holds s p .baseY p.byId
 mask : holds s p .mask (2^p.bits-1)
 bankX : Bank p.bx s e.xs
 bankY : Bank p.byId s e.ys
structure Fixed (p : Plan) (s : MachineState) (e : Half) : Prop extends Regs p s,Readout p s e
def Kept (s t : MachineState) : Prop :=
 ∀ r,r ≠ .x10→ r ≠ .x11→ r ≠ .x12→ t.getReg r=s.getReg r
structure Piece (p : Plan) (s t : MachineState) (n : Nat) : Prop where
 steps : Steps keygenImage s n n t
 memory : Shield p s t
 preserved : Kept s t
variable {m : Nat}
theorem Piece.trans (x : Piece p s t n) (y : Piece p t u m) : Piece p s u (n+m) :=
 ⟨x.steps.trans y.steps,x.memory.trans y.memory,fun r f g h =>
  (y.preserved r f g h).trans (x.preserved r f g h)⟩
theorem Regs.transfer (r : Regs p s) (k : Kept s t) : Regs p t :=
 ⟨(k .x8 (by decide) (by decide) (by decide)).trans r.y,
  (k .x9 (by decide) (by decide) (by decide)).trans r.x,
  (k .x18 (by decide) (by decide) (by decide)).trans r.l,
  (k .x19 (by decide) (by decide) (by decide)).trans r.r,
  (k .x20 (by decide) (by decide) (by decide)).trans r.ch,
  (k .x21 (by decide) (by decide) (by decide)).trans r.nx,
  (k .x22 (by decide) (by decide) (by decide)).trans r.bx,
  (k .x23 (by decide) (by decide) (by decide)).trans r.ps,
  (k .x24 (by decide) (by decide) (by decide)).trans r.ms,
  (k .x25 (by decide) (by decide) (by decide)).trans r.ds⟩
theorem Bank.transfer (w : Bank m s X) (k : Legal p) (u : Shield p s t) : Bank m t X :=
 ⟨w.fits,fun i x h=>u.record k (w.items i x h)⟩
theorem Readout.transfer (r : Readout p s e) (u : Shield p s t) : Readout p t e :=
 ⟨r.legal,r.leftBound,r.rightBound,
  u.unchanged r.legal (by unfold Changed;decide) r.lenX,
  u.unchanged r.legal (by unfold Changed;decide) r.lenY,
  u.unchanged r.legal (by unfold Changed;decide) r.baseX,
  u.unchanged r.legal (by unfold Changed;decide) r.baseY,
  u.unchanged r.legal (by unfold Changed;decide) r.mask,
  r.bankX.transfer r.legal u,r.bankY.transfer r.legal u⟩
theorem Piece.transfer (u : Piece p s t n) (r : Fixed p s e) : Fixed p t e :=
 ⟨r.toRegs.transfer u.preserved,r.toReadout.transfer u.memory⟩
theorem holds.same (a : holds s p o n) (m : t.mem=s.mem) : holds t p o n:=by
 unfold holds MachineState.getWord32 MachineState.getMem at *
 rw [m];exact a
theorem Bank.last {l : Nat} (r : Bank m s X) (n : X.length=l+1) :
    Rec s (word (m+l)) (last X).val:=by
  have ex : l < X.length:=by omega
  have eq : X.getLast? = X[l]? := by
    rw [List.getLast?_eq_getElem?,n,Nat.add_sub_cancel]
  have read:=List.getElem?_eq_getElem ex
  rw [Fill.last,eq,read,Option.getD_some]
  exact r.items l _ read
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
def see (s : MachineState) (k : Nat) (rd : Reg) (n : Nat) :=
 (s.setReg rd (word n)).setPC (word (k+4))
variable {rd rs : Reg} {δ : Word} {l : LoadKind}
theorem load32 (legal : Legal p) (a : placed k)
   (code : raw k=some (.load l rd rs δ,1)) (rdOk : rd=.x10∨rd=.x11∨rd=.x12)
   (pc : s.pc=word k) (atAddr : s.getReg rs + δ = p.loc o)
   (contents : holds s p o n) (cap : n < 2^31) (lw : l=.w∨l=.wu) :
   Piece p s (see s k rd n) 1:=by
 have widen : (small n).setWidth 64=word n:=by
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_setWidth,word,small,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
     Nat.mod_eq_of_lt (show n<2^32 by omega)]
 have out : l.read s (p.loc o)=word n:=by
   unfold holds at contents
   rcases lw with rfl | rfl
   · have e : (small n).msb=false:=by
       rw [BitVec.msb_eq_decide,small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n<2^32 by omega)]
       apply decide_eq_false;omega
     rw [LoadKind.read,contents,BitVec.signExtend_eq_setWidth_of_msb_false e,widen]
   · rw [LoadKind.read,contents];exact widen
 refine ⟨instruction a code pc ?_,Shield.plain _ (by funext addr; change (see s k rd n).getMem addr=s.getMem addr; rw [see,MachineState.getMem_setPC,MachineState.getMem_setReg]),?_⟩
 · have width : l.width = 4 := by rcases lw with rfl | rfl <;> rfl
   rw [Micro.exec,atAddr,width,legal.valid,if_pos rfl,out,pc,show word k + 4=word (k+4) by
     unfold word;rw [BitVec.ofNat_add];rfl]
   rfl
 · intro r x y z
   rw [see,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]
   rcases rdOk with rfl | rfl | rfl <;> apply Ne.symm <;> assumption
theorem store32 (legal : Legal p) (a : placed k)
   (code : raw k=some (.store .w rs rd δ,1)) (write : Changed o)
   (pc : s.pc=word k) (atAddr : s.getReg rs + δ = p.loc o)
   (contents : s.getReg rd=word n) :
   Piece p s (writeAt s p o n (k+4)) 1:=by
 refine ⟨instruction a code pc ?_,Shield.write legal write,fun _ _ _ _=>rfl⟩
 rw [Micro.exec,atAddr,show StoreKind.w.width = 4 by rfl,legal.valid,if_pos rfl,
   contents,StoreKind.write,Nodes.truncate,pc,show word k + 4=word (k+4) by
     unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem arithmetic {res : Result} (a : placed k) (code : run k n=some res) (pc : s.pc=word k)
    (ok : res.obligs s) (len : res.steps=n) (cost : res.cycles=n)
    (reg : regFilePreserved [.x10,.x11,.x12] res.st.regs=true) (mem : res.st.mem=[]) :
    Piece p s (res.toState s) n:=by
  refine ⟨(block a code pc ok).of_eq len cost,Shield.plain _ ?_,?_⟩
  · funext j
    change (res.toState s).getMem j=s.getMem j
    rw [Result.toState_getMem,mem];rfl
  · intro r x y z
    exact SymState.regsPreserved reg s _ r (by simp [x,y,z])
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
theorem part7596 (h : Fixed p s e) (pc : s.pc=word 7596)
   (read : holds s p .countX n) (lim : n < 2^31) :
   Piece p s (see s 7596 .x10 n) 1 :=
 load32 (rs:=.x21) (δ:=0#64) (o:=.countX) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.nx,BitVec.add_zero]) read lim (by decide)
theorem part7600 (h : Fixed p s e) (pc : s.pc=word 7600)
   (read : holds s p .countY n) (lim : n < 2^31) :
   Piece p s (see s 7600 .x11 n) 1 :=
 load32 (rs:=.x20) (δ:=72#64) (o:=.countY) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ch];rfl) read lim (by decide)
theorem part7612 (h : Fixed p s e) (pc : s.pc=word 7612)
   (read : holds s p .baseY n) (lim : n < 2^31) :
   Piece p s (see s 7612 .x11 n) 1 :=
 load32 (rs:=.x20) (δ:=64#64) (o:=.baseY) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ch];rfl) read lim (by decide)
theorem part7624 (h : Fixed p s e) (pc : s.pc=word 7624)
   (value : s.getReg .x10=word n) :
   Piece p s (writeAt s p .y n 7628) 1 :=
 store32 (rs:=.x8) (δ:=0#64) (o:=.y) (rd:=.x10) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.y,BitVec.add_zero];rfl) value
theorem part7628 (h : Fixed p s e) (pc : s.pc=word 7628)
   (read : holds s p .pos n) (lim : n < 2^31) :
   Piece p s (see s 7628 .x10 n) 1 :=
 load32 (rs:=.x23) (δ:=0#64) (o:=.pos) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ps,BitVec.add_zero]) read lim (by decide)
theorem part7632 (h : Fixed p s e) (pc : s.pc=word 7632)
   (read : holds s p .countX n) (lim : n < 2^31) :
   Piece p s (see s 7632 .x11 n) 1 :=
 load32 (rs:=.x21) (δ:=0#64) (o:=.countX) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.nx,BitVec.add_zero]) read lim (by decide)
theorem part7640 (h : Fixed p s e) (pc : s.pc=word 7640)
   (read : holds s p .baseX n) (lim : n < 2^31) :
   Piece p s (see s 7640 .x11 n) 1 :=
 load32 (rs:=.x22) (δ:=0#64) (o:=.baseX) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.bx,BitVec.add_zero]) read lim (by decide)
theorem part7648 (h : Fixed p s e) (pc : s.pc=word 7648)
   (value : s.getReg .x12=word n) :
   Piece p s (writeAt s p .pos n 7652) 1 :=
 store32 (rs:=.x23) (δ:=0#64) (o:=.pos) (rd:=.x12) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.ps,BitVec.add_zero]) value
theorem part7656 (h : Fixed p s e) (pc : s.pc=word 7656)
   (value : s.getReg .x10=word n) :
   Piece p s (writeAt s p .x n 7660) 1 :=
 store32 (rs:=.x9) (δ:=0#64) (o:=.x) (rd:=.x10) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.x,BitVec.add_zero];rfl) value
theorem part7660 (h : Fixed p s e) (pc : s.pc=word 7660)
   (read : holds s p .y n) (lim : n < 2^31) :
   Piece p s (see s 7660 .x11 n) 1 :=
 load32 (rs:=.x8) (δ:=0#64) (o:=.y) (l:=.wu) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.y,BitVec.add_zero];rfl) read lim (by decide)
theorem part7692 (h : Fixed p s e) (pc : s.pc=word 7692)
   (read : holds s p .mask n) (lim : n < 2^31) :
   Piece p s (see s 7692 .x12 n) 1 :=
 load32 (rs:=.x24) (δ:=0#64) (o:=.mask) (l:=.wu) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ms,BitVec.add_zero]) read lim (by decide)
theorem part7712 (h : Fixed p s e) (pc : s.pc=word 7712)
   (read : holds s p .baseX n) (lim : n < 2^31) :
   Piece p s (see s 7712 .x11 n) 1 :=
 load32 (rs:=.x22) (δ:=0#64) (o:=.baseX) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.bx,BitVec.add_zero]) read lim (by decide)
theorem part7724 (h : Fixed p s e) (pc : s.pc=word 7724)
   (value : s.getReg .x10=word n) :
   Piece p s (writeAt s p .x n 7728) 1 :=
 store32 (rs:=.x9) (δ:=0#64) (o:=.x) (rd:=.x10) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.x,BitVec.add_zero];rfl) value
theorem part7728 (h : Fixed p s e) (pc : s.pc=word 7728)
   (read : holds s p .pos n) (lim : n < 2^31) :
   Piece p s (see s 7728 .x10 n) 1 :=
 load32 (rs:=.x23) (δ:=0#64) (o:=.pos) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ps,BitVec.add_zero]) read lim (by decide)
theorem part7732 (h : Fixed p s e) (pc : s.pc=word 7732)
   (read : holds s p .countY n) (lim : n < 2^31) :
   Piece p s (see s 7732 .x11 n) 1 :=
 load32 (rs:=.x20) (δ:=72#64) (o:=.countY) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ch];rfl) read lim (by decide)
theorem part7740 (h : Fixed p s e) (pc : s.pc=word 7740)
   (read : holds s p .baseY n) (lim : n < 2^31) :
   Piece p s (see s 7740 .x11 n) 1 :=
 load32 (rs:=.x20) (δ:=64#64) (o:=.baseY) (l:=.w) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ch];rfl) read lim (by decide)
theorem part7748 (h : Fixed p s e) (pc : s.pc=word 7748)
   (value : s.getReg .x12=word n) :
   Piece p s (writeAt s p .pos n 7752) 1 :=
 store32 (rs:=.x23) (δ:=0#64) (o:=.pos) (rd:=.x12) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.ps,BitVec.add_zero]) value
theorem part7756 (h : Fixed p s e) (pc : s.pc=word 7756)
   (value : s.getReg .x10=word n) :
   Piece p s (writeAt s p .y n 7760) 1 :=
 store32 (rs:=.x8) (δ:=0#64) (o:=.y) (rd:=.x10) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.y,BitVec.add_zero];rfl) value
theorem part7760 (h : Fixed p s e) (pc : s.pc=word 7760)
   (read : holds s p .x n) (lim : n < 2^31) :
   Piece p s (see s 7760 .x11 n) 1 :=
 load32 (rs:=.x9) (δ:=0#64) (o:=.x) (l:=.wu) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.x,BitVec.add_zero];rfl) read lim (by decide)
theorem part7792 (h : Fixed p s e) (pc : s.pc=word 7792)
   (read : holds s p .mask n) (lim : n < 2^31) :
   Piece p s (see s 7792 .x12 n) 1 :=
 load32 (rs:=.x24) (δ:=0#64) (o:=.mask) (l:=.wu) h.legal (by unfold placed;decide) (by rfl)
   (by decide) pc (by rw [h.ms,BitVec.add_zero]) read lim (by decide)
theorem part7848 (h : Fixed p s e) (pc : s.pc=word 7848)
   (value : s.getReg .x0=word n) :
   Piece p s (writeAt s p .pos n 7852) 1 :=
 store32 (rs:=.x23) (δ:=0#64) (o:=.pos) (rd:=.x0) h.legal (by unfold placed;decide) (by rfl)
   (by unfold Changed;decide) pc (by rw [h.ps,BitVec.add_zero]) value
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
shrincs_block ins7604:=run 7604 1
def calc7604 (s : MachineState):=ins7604.res.toState s
theorem part7604 (pc : s.pc=word 7604) :
  Piece p s (calc7604 s) 1 :=
 arithmetic (by unfold placed;decide) ins7604 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7608:=run 7608 1
def calc7608 (s : MachineState):=ins7608.res.toState s
theorem part7608 (pc : s.pc=word 7608) :
  Piece p s (calc7608 s) 1 :=
 arithmetic (by unfold placed;decide) ins7608 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7616:=run 7616 2
def calc7616 (s : MachineState):=ins7616.res.toState s
theorem part7616 (pc : s.pc=word 7616) :
  Piece p s (calc7616 s) 2 :=
 arithmetic (by unfold placed;decide) ins7616 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7636:=run 7636 1
def calc7636 (s : MachineState):=ins7636.res.toState s
theorem part7636 (pc : s.pc=word 7636) :
  Piece p s (calc7636 s) 1 :=
 arithmetic (by unfold placed;decide) ins7636 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7644:=run 7644 1
def calc7644 (s : MachineState):=ins7644.res.toState s
theorem part7644 (pc : s.pc=word 7644) :
  Piece p s (calc7644 s) 1 :=
 arithmetic (by unfold placed;decide) ins7644 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7652:=run 7652 1
def calc7652 (s : MachineState):=ins7652.res.toState s
theorem part7652 (pc : s.pc=word 7652) :
  Piece p s (calc7652 s) 1 :=
 arithmetic (by unfold placed;decide) ins7652 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7664:=run 7664 7
def calc7664 (s : MachineState):=ins7664.res.toState s
theorem part7664 (pc : s.pc=word 7664) (ok : ins7664.res.obligs s) :
  Piece p s (calc7664 s) 7 :=
 arithmetic (by unfold placed;decide) ins7664 pc ok rfl rfl rfl rfl
shrincs_block ins7696:=run 7696 3
def calc7696 (s : MachineState):=ins7696.res.toState s
theorem part7696 (pc : s.pc=word 7696) :
  Piece p s (calc7696 s) 3 :=
 arithmetic (by unfold placed;decide) ins7696 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7708:=run 7708 1
def calc7708 (s : MachineState):=ins7708.res.toState s
theorem part7708 (pc : s.pc=word 7708) :
  Piece p s (calc7708 s) 1 :=
 arithmetic (by unfold placed;decide) ins7708 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7716:=run 7716 2
def calc7716 (s : MachineState):=ins7716.res.toState s
theorem part7716 (pc : s.pc=word 7716) :
  Piece p s (calc7716 s) 2 :=
 arithmetic (by unfold placed;decide) ins7716 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7736:=run 7736 1
def calc7736 (s : MachineState):=ins7736.res.toState s
theorem part7736 (pc : s.pc=word 7736) :
  Piece p s (calc7736 s) 1 :=
 arithmetic (by unfold placed;decide) ins7736 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7744:=run 7744 1
def calc7744 (s : MachineState):=ins7744.res.toState s
theorem part7744 (pc : s.pc=word 7744) :
  Piece p s (calc7744 s) 1 :=
 arithmetic (by unfold placed;decide) ins7744 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7752:=run 7752 1
def calc7752 (s : MachineState):=ins7752.res.toState s
theorem part7752 (pc : s.pc=word 7752) :
  Piece p s (calc7752 s) 1 :=
 arithmetic (by unfold placed;decide) ins7752 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7764:=run 7764 7
def calc7764 (s : MachineState):=ins7764.res.toState s
theorem part7764 (pc : s.pc=word 7764) (ok : ins7764.res.obligs s) :
  Piece p s (calc7764 s) 7 :=
 arithmetic (by unfold placed;decide) ins7764 pc ok rfl rfl rfl rfl
shrincs_block ins7796:=run 7796 3
def calc7796 (s : MachineState):=ins7796.res.toState s
theorem part7796 (pc : s.pc=word 7796) :
  Piece p s (calc7796 s) 3 :=
 arithmetic (by unfold placed;decide) ins7796 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7808:=run 7808 1
def calc7808 (s : MachineState):=ins7808.res.toState s
theorem part7808 (pc : s.pc=word 7808) :
  Piece p s (calc7808 s) 1 :=
 arithmetic (by unfold placed;decide) ins7808 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7824:=run 7824 1
def calc7824 (s : MachineState):=ins7824.res.toState s
theorem part7824 (pc : s.pc=word 7824) :
  Piece p s (calc7824 s) 1 :=
 arithmetic (by unfold placed;decide) ins7824 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7828:=run 7828 1
def calc7828 (s : MachineState):=ins7828.res.toState s
theorem part7828 (pc : s.pc=word 7828) :
  Piece p s (calc7828 s) 1 :=
 arithmetic (by unfold placed;decide) ins7828 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7844:=run 7844 1
def calc7844 (s : MachineState):=ins7844.res.toState s
theorem part7844 (pc : s.pc=word 7844) :
  Piece p s (calc7844 s) 1 :=
 arithmetic (by unfold placed;decide) ins7844 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7852:=run 7852 1
def calc7852 (s : MachineState):=ins7852.res.toState s
theorem part7852 (pc : s.pc=word 7852) :
  Piece p s (calc7852 s) 1 :=
 arithmetic (by unfold placed;decide) ins7852 pc (by trivial) rfl rfl rfl rfl
shrincs_block ins7856:=run 7856 1
def calc7856 (s : MachineState):=ins7856.res.toState s
theorem part7856 (pc : s.pc=word 7856) :
  Piece p s (calc7856 s) 1 :=
 arithmetic (by unfold placed;decide) ins7856 pc (by trivial) rfl rfl rfl rfl
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
theorem entryShift (h : v.toNat < 150810) :
  ((v <<< (32:Nat)) >>> (27:Nat))=(v <<< (5:Nat)):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
 omega
theorem probe7664 (h : Fixed p s e) (pc : s.pc=word 7664)
  (a : Rec s (s.getReg .x10) x.val) (b : Rec s (s.getReg .x11) y.val) :
  ∃ t,Piece p s t 11∧t.mem=s.mem ∧
   t.pc=if agree p.bits x.val y.val then word 7708 else word 7628:=by
 have ok : ins7664.res.obligs s:=by
  change accessValid ((s.getReg .x25 + (s.getReg .x11 <<< (5:Nat))) + 0#64) 8=true∧accessValid ((s.getReg .x25 + ((s.getReg .x10 <<< (32:Nat)) >>> (27:Nat))) + 0#64) 8=true
  rw [BitVec.add_zero,BitVec.add_zero,h.ds,entryShift a.valid,entrySafe a,entrySafe b]
  trivial
 have one:=part7664 (p:=p) pc ok
 have fix:=one.transfer h
 have size : 2^p.bits-1 < 2^31:=by
  have lim:=Nat.pow_le_pow_right (n:=2) (by decide) h.legal.bits
  omega
 have two:=part7692 fix rfl fix.mask size
 let r:=see (calc7664 s) 7692 .x12 (2^p.bits-1)
 have three:=part7696 (p:=p) (s:=r) rfl
 have tx : r.getReg .x10=s.getMem (s.getReg .x25 + ((s.getReg .x10 <<< (32:Nat)) >>> (27:Nat))):=rfl
 have ty : r.getReg .x11=s.getMem (s.getReg .x25 + (s.getReg .x11 <<< (5:Nat))):=rfl
 rw [h.ds,entryShift a.valid,entryRead a (a:=s) rfl] at tx
 rw [h.ds,entryRead b (a:=s) rfl] at ty
 have m : r.getReg .x12=word (2^p.bits-1):=rfl
 have test : (calc7696 r).pc=if (((r.getReg .x11 ^^^ r.getReg .x10) &&& r.getReg .x12) != 0)
   then word 7628 else word 7708:=rfl
 rw [tx,ty,m] at test
 have same:=lowMatch_ok p.bits (by have:=h.legal.bits;omega) x.val y.val
 rw [← same]
 simp only [lowMatch,bne_iff_ne,beq_iff_eq,ne_eq,ite_not] at test ⊢
 exact ⟨_,(one.trans two).trans three,rfl,test⟩
theorem probe7764 (h : Fixed p s e) (pc : s.pc=word 7764)
  (a : Rec s (s.getReg .x11) x.val) (b : Rec s (s.getReg .x10) y.val) :
  ∃ t,Piece p s t 11∧t.mem=s.mem ∧
   t.pc=if agree p.bits x.val y.val then word 7808 else word 7728:=by
 have ok : ins7764.res.obligs s:=by
  change accessValid ((s.getReg .x25 + ((s.getReg .x10 <<< (32:Nat)) >>> (27:Nat))) + 0#64) 8=true∧accessValid ((s.getReg .x25 + (s.getReg .x11 <<< (5:Nat))) + 0#64) 8=true
  rw [BitVec.add_zero,BitVec.add_zero,h.ds,entryShift b.valid,entrySafe a,entrySafe b]
  trivial
 have one:=part7764 (p:=p) pc ok
 have fix:=one.transfer h
 have size : 2^p.bits-1 < 2^31:=by
  have lim:=Nat.pow_le_pow_right (n:=2) (by decide) h.legal.bits
  omega
 have two:=part7792 fix rfl fix.mask size
 let r:=see (calc7764 s) 7792 .x12 (2^p.bits-1)
 have three:=part7796 (p:=p) (s:=r) rfl
 have tx : r.getReg .x11=s.getMem (s.getReg .x25 + (s.getReg .x11 <<< (5:Nat))):=rfl
 have ty : r.getReg .x10=s.getMem (s.getReg .x25 + ((s.getReg .x10 <<< (32:Nat)) >>> (27:Nat))):=rfl
 rw [h.ds,entryRead a (a:=s) rfl] at tx
 rw [h.ds,entryShift b.valid,entryRead b (a:=s) rfl] at ty
 have m : r.getReg .x12=word (2^p.bits-1):=rfl
 have test : (calc7796 r).pc=if (((r.getReg .x10 ^^^ r.getReg .x11) &&& r.getReg .x12) != 0)
   then word 7728 else word 7808:=rfl
 rw [tx,ty,m] at test
 have same:=lowMatch_ok p.bits (by have:=h.legal.bits;omega) x.val y.val
 rw [← same]
 simp only [lowMatch,bne_iff_ne,beq_iff_eq,ne_eq,ite_not] at test ⊢
 exact ⟨_,(one.trans two).trans three,rfl,test⟩
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
theorem guard7628 (r : Fixed p s e) (pc : s.pc=word 7628)
   (pos : holds s p .pos n) (le : n ≤ e.xs.length) :
   ∃ t,Piece p s t 3∧t.mem=s.mem∧t.getReg .x10=word n ∧
     t.pc=if n < e.xs.length then word 7640 else word 7812:=by
 have lim:=r.leftBound
 have a:=part7628 r pc pos (by omega)
 have b:=part7632 (a.transfer r) rfl (a.transfer r).lenX (by omega)
 let t:=see (see s 7628 .x10 n) 7632 .x11 e.xs.length
 have c:=part7636 (s:=t) (p:=p) rfl
 have test : (calc7636 t).pc =
     if !BitVec.ult (word n) (word e.xs.length) then word 7812 else word 7640:=by rfl
 rw [BitVec.ult_eq_decide,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (show n<2^64 by omega),Nat.mod_eq_of_lt (show e.xs.length<2^64 by omega)] at test
 refine ⟨_,(a.trans b).trans c,rfl,rfl,?_⟩
 rw [test]
 by_cases lt : n < e.xs.length
 · rw [if_pos lt,decide_eq_true lt];rfl
 · rw [if_neg lt,decide_eq_false lt];rfl
theorem guard7728 (r : Fixed p s e) (pc : s.pc=word 7728)
   (pos : holds s p .pos n) (le : n ≤ e.ys.length) :
   ∃ t,Piece p s t 3∧t.mem=s.mem∧t.getReg .x10=word n ∧
     t.pc=if n < e.ys.length then word 7740 else word 7832:=by
 have lim:=r.rightBound
 have a:=part7728 r pc pos (by omega)
 have b:=part7732 (a.transfer r) rfl (a.transfer r).lenY (by omega)
 let t:=see (see s 7728 .x10 n) 7732 .x11 e.ys.length
 have c:=part7736 (s:=t) (p:=p) rfl
 have test : (calc7736 t).pc =
     if !BitVec.ult (word n) (word e.ys.length) then word 7832 else word 7740:=by rfl
 rw [BitVec.ult_eq_decide,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (show n<2^64 by omega),Nat.mod_eq_of_lt (show e.ys.length<2^64 by omega)] at test
 refine ⟨_,(a.trans b).trans c,rfl,rfl,?_⟩
 rw [test]
 by_cases lt : n < e.ys.length
 · rw [if_pos lt,decide_eq_true lt];rfl
 · rw [if_neg lt,decide_eq_false lt];rfl
end A156.KG.Fill
end
