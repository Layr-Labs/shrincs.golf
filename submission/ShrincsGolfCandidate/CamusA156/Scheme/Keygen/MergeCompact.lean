-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.LookupMerge
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkBeforeSteps
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkMerkleGuards
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.PolyChain
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRanksPrepare
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.Upstream.VerifyTerminalBase
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.Upstream.Rv64Machine
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
def free : List Reg:=[.x0,.x1,.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
def Saved (rs : List Reg) (s t : MachineState) :=
 ∀ reg,reg∉free→ reg∉rs→ t.getReg reg=s.getReg reg
variable {rs rs' : List Reg} {op : Result} {rd src : Reg} {δ : Word} {mode : LoadKind}
theorem Saved.trans (p : Saved rs s t) (q : Saved rs t u) : Saved rs s u :=
 fun r h f=>(q r h f).trans (p r h f)
theorem Saved.narrow (p : Saved [] s t) (rs : List Reg) : Saved rs s t :=
 fun r h _=>p r h (by simp)
theorem Saved.more (p : Saved rs s t) (q : rs⊆rs') : Saved rs' s t :=
 fun r h f=>p r h (fun z=>f (q z))
theorem Saved.post (r : Return s t) : Saved [] s t:=by
 intro reg h _
 cases reg <;> first | exact (False.elim (h (by decide))) | skip
 · exact (r.stack)
 · exact (r.saved 12 (by decide) (by decide))
 · exact (r.saved 11 (by decide) (by decide))
 · exact (r.saved 10 (by decide) (by decide))
 · exact (r.saved 9 (by decide) (by decide))
 · exact (r.saved 8 (by decide) (by decide))
 · exact (r.saved 7 (by decide) (by decide))
 · exact (r.saved 6 (by decide) (by decide))
 · exact (r.saved 5 (by decide) (by decide))
 · exact (r.saved 4 (by decide) (by decide))
 · exact (r.saved 3 (by decide) (by decide))
 · exact (r.saved 2 (by decide) (by decide))
 · exact (r.saved 1 (by decide) (by decide))
structure Part (rs : List Reg) (s t : MachineState) (n : Nat) : Prop where
 path : Steps keygenImage s n n t
 same : t.mem=s.mem
 regs : Saved rs s t
theorem Part.trans (p : Part rs s t n) (q : Part rs t u m) : Part rs s u (n+m) :=
 ⟨p.path.trans q.path,q.same.trans p.same,p.regs.trans q.regs⟩
theorem Part.widen (p : Part [] s t n) (rs : List Reg) : Part rs s t n :=
 ⟨p.path,p.same,p.regs.narrow rs⟩
theorem part (a : Complete.placed k) (code : Complete.run k n=some op)
   (pc : s.pc=word k) (ok : op.obligs s) (len : op.steps=n) (cost : op.cycles=n)
   (reg : regFilePreserved (rs++free) op.st.regs=true) (mem : op.st.mem=[]) :
   Part rs s (op.toState s) n:=by
 refine ⟨(Complete.block a code pc ok).of_eq len cost,?_,?_⟩
 · funext j
   change (op.toState s).getMem j=s.getMem j
   rw [Result.toState_getMem,mem];rfl
 · intro x hx hf
   exact SymState.regsPreserved reg s _ x (fun h=>(List.mem_append.mp h).elim hf hx)
theorem load_part (d : rd∈rs∨rd∈free)
  (p : Steps keygenImage s 1 1 (Fill.see s k rd n)) : Part rs s (Fill.see s k rd n) 1:=by
 refine ⟨p,by cases rd <;> rfl,?_⟩
 intro reg h f
 rw [Fill.see,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]
 exact Ne.symm fun e=>d.elim (fun q=>f (e ▸ q)) (fun q=>h (e ▸ q))
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
inductive Mode where
 | chosen
 | even
 | odd
 deriving DecidableEq
def Mode.point : Mode→ Nat
 | .chosen=>8788
 | .even=>9804
 | .odd=>10004
def Mode.back : Mode→ Nat
 | .chosen=>8812
 | .even=>9824
 | .odd=>10024
def Mode.first : Mode→ Reg
 | .chosen => .x9
 | .even => .x21
 | .odd => .x10
def Mode.second : Mode→ Reg
 | .chosen => .x18
 | .even => .x12
 | .odd => .x9
def Mode.room (mode : Mode) (g : Stem) (fs cs : List Pair) :=
 match mode with
 | .chosen=>cs.length<g.cap
 | _=>fs.length<g.cap
structure SiteAt (mode : Mode) (g : Stem) (s : MachineState) (b a₁ a₂ : Nat) : Prop where
 pc : s.pc=word mode.point
 sp : s.getReg .x2=word b
 cursor : s.getMem (frameAt b 6)=Child.ptr g.code
 left : s.getReg mode.first=word a₁
 right : s.getReg mode.second=word a₂
variable {mode : Mode}
shrincs_block b8788:=Complete.run 8788 6
shrincs_block b9804:=Complete.run 9804 5
shrincs_block b10004:=Complete.run 10004 5
theorem signed (h : j<150810) : (BinOp.w .add).eval (word j) 0#64=word j:=by
 rw [Child.word_add32,BitVec.add_zero,Child.word_small (by omega)]
theorem enter (site : SiteAt mode g s b a₁ a₂) (f : Frame g b)
   (lo : a₁<150810) (hi : a₂<150810) :
   ∃ t n,Part [] s t n∧n≤6∧Lookup.Args t b g.code a₁ a₂ ∧
     retPC (t.getReg .x1)=word mode.back:=by
 have ok : accessValid (savedPtr.eval s) 8=true:=by
   rw [ptrAddr site.sp];exact f.room.valid (by decide)
 have cell:=site.cursor
 rw [←ptrAddr site.sp] at cell
 cases mode with
 | chosen =>
   have p:=part (rs:=[.x18]) (by unfold placed;decide) b8788 site.pc ok rfl rfl rfl rfl
   have fixed : (b8788.res.toState s).getReg .x18=s.getReg .x18:=by
     change (BinOp.w .add).eval (s.getReg Mode.chosen.second) 0#64=s.getReg Mode.chosen.second
     rw [site.right,signed hi]
   refine ⟨_,6,⟨p.path,p.same,?_⟩,by decide,
       ⟨rfl,site.sp,cell,site.left,fixed.trans site.right⟩,by rw [show (b8788.res.toState s).getReg .x1=word 8812 by rfl];decide⟩
   intro reg h _
   by_cases eq : reg=.x18
   · subst reg;exact fixed
   · exact p.regs _ h (by simpa using eq)
 | even =>
   have p:=part (rs:=[]) (by unfold placed;decide) b9804 site.pc ok rfl rfl rfl rfl
   refine ⟨_,5,p,by decide,⟨rfl,site.sp,cell,site.left,?_⟩,by rw [show (b9804.res.toState s).getReg .x1=word 9824 by rfl];decide⟩
   change (BinOp.w .add).eval (s.getReg Mode.even.second) 0#64=_
   rw [site.right,signed hi]
 | odd =>
   have p:=part (rs:=[]) (by unfold placed;decide) b10004 site.pc ok rfl rfl rfl rfl
   refine ⟨_,5,p,by decide,⟨rfl,site.sp,cell,?_,site.right⟩,by rw [show (b10004.res.toState s).getReg .x1=word 10024 by rfl];decide⟩
   change (BinOp.w .add).eval (s.getReg Mode.odd.first) 0#64=_
   rw [site.left,signed lo]
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
theorem invoke (h : Hash) (f : Frame g b) (site : SiteAt mode g s b a₁ a₂)
   (r : Lists g s old fs cs) (q : Children g s a₁ a₂ key) (lt : mode.room g fs cs) :
   ∃ t n c d,Walk keygenImage h s t (Lookup.trace h g key old) n c d ∧
     c+304≤lookupFee g.cap∧t.pc=word mode.back ∧
     t.getReg .x10=word (g.base+Lookup.slot key old)∧Guard g b s t∧Saved [] s t ∧
     Pending g t (Lookup.update h g key old) fs cs key (Lookup.slot key old) fs.length ∧
     Children g t a₁ a₂ key:=by
 have lo:=fits_id (r.bank.ok.left r.bank.fork) q.ownL
 have hi:=fits_id (r.bank.ok.right r.bank.fork) q.ownR
 obtain ⟨u,i,p,price,call,ret⟩:=enter site f lo hi
 have st:=r.same p.same
 have child : Children g u a₁ a₂ key :=
   ⟨q.ownL,q.ownR,recSame q.left p.same,recSame q.right p.same⟩
 have pending : fs.length<g.cap∨cs.length<g.cap:=by
   cases mode
   · exact .inr lt
   · exact .inl lt
   · exact .inl lt
 obtain ⟨t,n,c,d,w,cost,exit_,id,delta,next,after⟩:=st.query h f pending child call
 exact ⟨_,_,_,_,(Walk.ordinary p.path).trans w,by omega,exit_.pc.trans ret,id,
     (Guard.same p.same).trans delta,p.regs.trans (Saved.post exit_),next,after⟩
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
shrincs_block b8812:=Complete.run 8812 2
shrincs_block b8824:=Complete.run 8824 1
def beforeLinks (s : MachineState) (off : Nat) :=
 b8824.res.toState (Fill.see (b8812.res.toState s) 8820 .x12 off)
theorem links_ready (pc : s.pc=word 8812)
   (ok : g.Fits) (off : cursorField s g.code 6=small g.off)
   (index : s.getReg .x10=word idx) (fit : idx<150810)
   (atOff : s.getReg .x26=cellAt .key g.code 6)
   (store : s.getReg .x8=word 2107048) :
   let t:=beforeLinks s g.off
   Part [] s t 4∧t.pc=word 8828∧t.getReg .x10=word idx ∧
   t.getReg .x11=Finish.entry (word idx)∧t.getReg .x12=word g.off:=by
 have p:=part (rs:=[]) (by unfold placed;decide) b8812 pc (by trivial) rfl rfl rfl rfl
 let u:=b8812.res.toState s
 have pos:=(rank_lower g).trans ok.ranks
 have q := load_part (rs:=[]) (rd:=.x12) (.inr (by decide)) <|
   BTip.fieldB (s:=u) (m:=8820) (rs:=.x26) (by unfold placed;decide) rfl rfl
     atOff ok.lt (by decide) (show cursorField u g.code 6=small g.off from off) (by omega)
 have w := part (s:=Fill.see u 8820 .x12 g.off) (rs:=[]) (by unfold placed;decide)
   b8824 rfl (by trivial) rfl rfl rfl rfl
 refine ⟨(p.trans q).trans w,rfl,index,?_,rfl⟩
 change s.getReg .x8+((s.getReg .x10 <<< (32:Nat)) >>> (27:Nat))=_
 rw [store,index,Request.offset fit,BitVec.add_comm];rfl
theorem links_written (pc : s.pc=word 8828) (fit : idx<150810)
  (dest : s.getReg .x11=Finish.entry (word idx))
  (left : s.getReg .x9=word a₁) (right : s.getReg .x18=word a₂) :
  Steps keygenImage s 2 2 (relink s idx a₁ a₂):=by
 have q:=BTip.storeB (s:=s) (k:=8828) (rs:=.x11) (rd:=.x18) (δ:=28#64)
  (x32:=small a₂) (by unfold placed;decide) rfl pc (by rw [dest];rfl)
  (rec_safe32 fit (show 28<32 by decide) (by decide))
  (by rw [right,Nodes.truncate])
 have p:=BTip.storeB (s:=writeRight s idx a₂) (k:=8832) (rs:=.x11) (rd:=.x9) (δ:=24#64)
  (x32:=small a₁) (by unfold placed;decide) rfl rfl
  (by change s.getReg .x11+24#64=_; rw [dest];rfl)
  (rec_safe32 fit (show 24<32 by decide) (by decide))
  (by change (s.getReg .x9).truncate 32=_; rw [left,Nodes.truncate])
 exact q.trans p
theorem refreshed (pc : s.pc=word 8812) (p : Pending g s old fs cs key idx fs.length)
   (fr : Frame g b) (q : Children g s a₁ a₂ key)
   (off : cursorField s g.code 6=small g.off)
   (index : s.getReg .x10=word (g.base+idx))
   (atOff : s.getReg .x26=cellAt .key g.code 6) (store : s.getReg .x8=word 2107048)
   (left : s.getReg .x9=word a₁) (right : s.getReg .x18=word a₂) :
   ∃ t,Steps keygenImage s 6 6 t∧Guard g b s t∧Saved [] s t ∧
     Pending g t old fs cs key idx fs.length∧PairAt t (g.base+idx) (small a₁) (small a₂) ∧
     t.pc=word 8836∧t.getReg .x10=word (g.base+idx)∧t.getReg .x12=word g.off:=by
 have fit:=fits_id p.bank.ok p.row
 obtain ⟨w,next,id,addr,offset⟩:=links_ready pc p.bank.ok off index fit atOff store
 let u:=beforeLinks s g.off
 have z := links_written next fit addr ((w.regs _ (by decide) (by decide)).trans left)
   ((w.regs _ (by decide) (by decide)).trans right)
 have u₀ : Children g u a₁ a₂ key:=⟨q.ownL,q.ownR,recSame q.left w.same,recSame q.right w.same⟩
 obtain ⟨delta,st,links⟩:=(p.same w.same).refresh fr u₀
 refine ⟨_,w.path.trans z,(Guard.same w.same).trans delta,?_,st,links,rfl,id,offset⟩
 intro r h ne
 exact w.regs _ h ne
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
theorem hi_addr (g : Stem) (j : Nat) :
  Child.ptr g.lo.code + word (44+4*j)=cellAt .key g.hi.code j:=by
 rw [← Child.field,show g.hi.code=g.lo.code+1 by rw [g.lo_code,g.hi_code]]
 rw [Child.ptr,Child.ptr,Nat.mul_succ,word,word,word,word,BitVec.ofNat_add,BitVec.ofNat_add,
  BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
theorem right_load {rd : Reg} {mode : LoadKind}
    (a : Complete.placed m)
    (code : Complete.raw m=some (.load mode rd .x20 (word (44+4*j)),1))
    (pc : s.pc=word m) (base : s.getReg .x20=Child.ptr g.lo.code)
    (ok : g.hi.Fits) (hj : j<11) (val : cursorField s g.hi.code j=small n)
    (lt : n<2^31) (lw : mode=.w∨mode=.wu) :
    Steps keygenImage s 1 1 (Fill.see s m rd n) :=
  loadB a code pc (by rw [base,hi_addr]) (Child.access32 ok.lt hj) val lt lw
theorem next32 (lt : k<150810) : (BinOp.w .add).eval (word k) 1#64=word (k+1):=by
 rw [Child.word_add32,word_succ,Child.word_small (by omega)]
theorem count_limit (ok : g.Fits) (lt : k≤g.cap) : k<2^31:=by have:=ok.level.2;omega
shrincs_block b8836:=Complete.run 8836 3
shrincs_block b8852:=Complete.run 8852 2
shrincs_block b8864:=Complete.run 8864 1
theorem prepC (pc : s.pc=word 8836) (r : Fixed g s e left right)
   (cursor : s.getReg .x20=Child.ptr g.lo.code) (off : s.getReg .x12=word g.off)
   (count : s.getReg .x19=word j) (lt : j<g.cap)
   (target : s.getReg .x27=word 8447336) :
   ∃ t,Part [.x19] s t 6∧t.pc=word 8860∧t.getReg .x11=word right.2.2.length ∧
    t.getReg .x10=s.getReg .x10∧t.getReg .x19=word (j+1) ∧
    t.getReg .x12=Complete.ptr true (g.off+j):=by
 have p:=part (rs:=[.x19]) (by unfold placed;decide) b8836 pc (by trivial) rfl rfl rfl rfl
 let u:=b8836.res.toState s
 let v:=Fill.see u 8848 .x11 right.2.2.length
 have q := load_part (rs:=[.x19]) (rd:=.x11) (.inr (by decide)) <|
   right_load (s:=u) (g:=g) (mode:=.w) (m:=8848) (j:=10) (by unfold placed;decide)
     rfl rfl cursor r.rhs.ok (by decide)
     (show cursorField u g.hi.code 10=small right.2.2.length from r.rhs.c)
     (count_limit r.rhs.ok r.rhs.use_bound) (.inl rfl)
 have w:=part (s:=v) (rs:=[.x19]) (by unfold placed;decide) b8852 rfl (by trivial) rfl rfl rfl rfl
 have:=r.ok.level.2
 have:=(rank_room r.ok r.deep).2
 refine ⟨_,(p.trans q).trans w,rfl,rfl,rfl,?_,?_⟩
 · change (BinOp.w .add).eval (s.getReg .x19) 1#64=_
   rw [count,next32 (by omega)]
 · change s.getReg .x27+(((s.getReg .x12+s.getReg .x19) <<< (32:Nat)) >>> (30:Nat))=_
   rw [target,off,count,BitVec.add_comm]
   exact BTip.channel_index true _ _ (by omega)
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
theorem finishC (pc : s.pc=word 8836) (r : Fixed g s e left right)
  (f : Frame g b) (p : Pending g s old fs cs key idx fs.length)
  (cursor : s.getReg .x20=Child.ptr g.lo.code) (off : s.getReg .x12=word g.off)
  (id : s.getReg .x10=word (g.base+idx))
  (count : s.getReg .x19=word cs.length) (lt : cs.length<g.cap)
  (target : s.getReg .x27=word 8447336) :
  ∃ t,Steps keygenImage s 8 8 t∧Guard g b s t∧Saved [.x19] s t ∧
   Lists g t old fs (cs++[key])∧t.pc=word 8716 ∧
   t.getReg .x11=word right.2.2.length∧t.getReg .x19=word (cs.length+1):=by
 obtain ⟨u,q,go,cap,xid,tick,loc⟩:=prepC pc r cursor off count lt target
 have:=(rank_room r.ok r.deep).2
 have fit : g.off+cs.length<51918:=by omega
 let v:=BTip.putTag u true (g.off+cs.length) (g.base+idx) 8860
 have w:=BTip.storeB (s:=u) (k:=8860) (rs:=.x12) (rd:=.x10) (δ:=0#64)
  (x32:=small (g.base+idx)) (by unfold placed;decide) rfl go (by rw [BitVec.add_zero,loc])
  (BTip.ptrValid true fit) (by rw [xid,id,Nodes.truncate])
 have last:=part (s:=v) (rs:=[.x19]) (by unfold placed;decide) b8864 rfl (by trivial) rfl rfl rfl rfl
 have delta : Guard g b u v:=Guard.tag f r.ok r.deep lt
 have cs' : Lists g v old fs (cs++[key]) := (p.same q.same).pushC f lt
 have reg : Saved [.x19] s v:=by intro x h ne;exact q.regs x h ne
 exact ⟨_,(q.path.trans w).trans last.path,
  ((Guard.same q.same).trans delta).trans (Guard.same last.same),reg.trans last.regs,
  cs'.same last.same,rfl,cap,tick⟩
structure CStore (g : Stem) (s : MachineState) (n : Nat) : Prop where
 cursor : s.getReg .x20=Child.ptr g.lo.code
 atOff : s.getReg .x26=cellAt .key g.code 6
 store : s.getReg .x8=word 2107048
 target : s.getReg .x27=word 8447336
 count : s.getReg .x19=word n
theorem oneC (h : Hash) (f : Frame g b) (site : SiteAt .chosen g s b a₁ a₂)
   (buf : CStore g s cs.length) (r : Fixed g s e left right) (ls : Lists g s old fs cs)
   (q : Children g s a₁ a₂ key) (lt : cs.length<g.cap) :
   ∃ t n c d,Walk keygenImage h s t (Lookup.trace h g key old) n c d ∧
     c+290≤lookupFee g.cap∧Guard g b s t∧Saved [.x19] s t ∧
     Lists g t (Lookup.update h g key old) fs (cs++[key])∧t.pc=word 8716 ∧
     t.getReg .x11=word right.2.2.length∧t.getReg .x19=word (cs.length+1):=by
 obtain ⟨u,n,c,d,w,fee,here,id,e₀,z,p,q'⟩:=invoke h f site ls q lt
 have r₀ := r.move e₀
 obtain ⟨v,a,e₁,y,next,_,go,id',off⟩ :=
   refreshed here p f q' r₀.off id
     ((z _ (by decide) (by decide)).trans buf.atOff) ((z _ (by decide) (by decide)).trans buf.store)
     ((z .x9 (by decide) (by decide)).trans site.left) ((z .x18 (by decide) (by decide)).trans site.right)
 have step:=e₀.trans e₁
 have reg:=z.trans y
 obtain ⟨t,last,e₂,x,result,pc',len,ct⟩ :=
   finishC go (r.move step) f next ((reg _ (by decide) (by decide)).trans buf.cursor)
     off id' ((reg _ (by decide) (by decide)).trans buf.count) lt
     ((reg _ (by decide) (by decide)).trans buf.target)
 have path:=w.trans (Walk.ordinary (a.trans last))
 rw [List.append_nil] at path
 exact ⟨t,_,_,_,path,by omega,step.trans e₂,(reg.narrow _).trans x,result,pc',len,ct⟩
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
structure FStore (g : Stem) (b : Nat) (s : MachineState) : Prop where
 dest : s.getReg .x24=cellAt .key g.code 9
 target : s.getReg .x22=word 8718816
 off : s.getMem (frameAt b 4)=cellAt .key g.code 6
def offAddr : Addr:=⟨some (.reg .x2),word 32⟩
theorem offFrame (sp : s.getReg .x2=word b) : offAddr.eval s=frameAt b 4:=by
 change s.getReg .x2 + word 32=word (b+32)
 rw [sp,word,word,word,BitVec.ofNat_add]
theorem FStore.move (f : Frame g b) (buf : FStore g b s)
   (q : Guard g b s t) (reg : Saved [] s t) : FStore g b t :=
 ⟨(reg _ (by decide) (by decide)).trans buf.dest,(reg _ (by decide) (by decide)).trans buf.target,
   (q.stack _ (by rw [f.room.addr (by decide)];omega)).trans buf.off⟩
shrincs_block b9828:=Complete.run 9828 1
shrincs_block b9836:=Complete.run 9836 1
shrincs_block b9844:=Complete.run 9844 4
theorem finishEven (pc : s.pc=word 9824) (r : Fixed g s e left right)
   (f : Frame g b) (p : Pending g s old fs cs key idx fs.length)
   (sp : s.getReg .x2=word b) (buf : FStore g b s)
   (id : s.getReg .x10=word (g.base+idx)) (lt : fs.length<g.cap) :
   ∃ t,Steps keygenImage s 10 10 t∧Guard g b s t∧Saved [] s t ∧
     Lists g t old (fs++[key]) cs∧t.pc=word 9864∧t.getReg .x11=word (fs.length+1):=by
 have:=r.ok.level.2
 have pos:=(rank_lower g).trans r.ok.ranks
 have:=(rank_room r.ok r.deep).2
 have fit : g.off+fs.length<51918:=by omega
 have a := load_part (rs:=[]) (rd:=.x12) (.inr (by decide)) <|
   BTip.fieldB (s:=s) (m:=9824) (rs:=.x24) (by unfold placed;decide) rfl pc
     buf.dest r.ok.lt (by decide) p.count (by omega)
 let s₁ := Fill.see s 9824 .x12 fs.length
 have ok : accessValid (offAddr.eval s₁) 8=true:=by
   rw [offFrame (s:=s₁) (b:=b) sp];exact f.room.valid (by decide)
 have a' := part (s:=s₁) (rs:=[]) (by unfold placed;decide) b9828 rfl ok rfl rfl rfl rfl
 let s₂ := b9828.res.toState s₁
 have adr : s₂.getReg .x11=cellAt .key g.code 6:=by
   change s₁.getMem (offAddr.eval s₁)=_
   rw [offFrame (s:=s₁) (b:=b) sp]
   exact buf.off
 have c := load_part (rs:=[]) (rd:=.x13) (.inr (by decide)) <|
   BTip.fieldB (s:=s₂) (m:=9832) (rs:=.x11) (by unfold placed;decide) rfl rfl
     adr r.ok.lt (by decide) (show cursorField s₂ g.code 6=small g.off from r.off) (by omega)
 let s₃ := Fill.see s₂ 9832 .x13 g.off
 have d:=part (s:=s₃) (rs:=[]) (by unfold placed;decide) b9836 rfl (by trivial) rfl rfl rfl rfl
 let s₄ := b9836.res.toState s₃
 have tick : s₄.getReg .x11=word (fs.length+1):=next32 (by omega)
 have a₀ := ((a.trans a').trans c).trans d
 have w:=BTip.storeB (s:=s₄) (k:=9840) (rs:=.x24) (rd:=.x11) (δ:=0#64)
   (x32:=small (fs.length+1)) (by unfold placed;decide) rfl rfl
   (by rw [BitVec.add_zero];exact buf.dest) (Child.access32 r.ok.lt (show 9<11 by decide))
   (by rw [tick,Nodes.truncate])
 let s₅ := BTip.setCount s₄ g 9 (fs.length+1) 9840
 have d₀ : Guard g b s₄ s₅ := Guard.count f r.ok
 have p' : Pending g s₅ old fs cs key idx (fs.length+1) := (p.same a₀.same).increment f
 have t:=part (s:=s₅) (rs:=[]) (by unfold placed;decide) b9844 rfl (by trivial) rfl rfl rfl rfl
 let s₆ := b9844.res.toState s₅
 have loc : s₆.getReg .x12=Complete.ptr false (g.off+fs.length):=by
   change s.getReg .x22+(((word fs.length+word g.off) <<< (32:Nat)) >>> (30:Nat))=_
   rw [buf.target,BitVec.add_comm,BitVec.add_comm (word fs.length)]
   exact BTip.channel_index false _ _ fit
 have st:=BTip.storeB (s:=s₆) (k:=9860) (rs:=.x12) (rd:=.x10) (δ:=0#64)
   (x32:=small (g.base+idx)) (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
   (BTip.ptrValid false fit) (by change (s.getReg .x10).truncate 32=_;rw [id,Nodes.truncate])
 have reg : Saved [] s s₅ := by intro x h ne;exact a₀.regs x h ne
 refine ⟨_,((a₀.path.trans w).trans t.path).trans st,
   (((Guard.same a₀.same).trans d₀).trans (Guard.same t.same)).trans (Guard.tag f r.ok r.deep lt),
   ?_,(p'.same t.same).pushF f lt,rfl,tick⟩
 intro x h ne
 exact (reg.trans t.regs) x h ne
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
shrincs_block b10028:=Complete.run 10028 1
shrincs_block b10036:=Complete.run 10036 1
shrincs_block b10044:=Complete.run 10044 4
theorem finishOdd (pc : s.pc=word 10024) (r : Fixed g s e left right)
   (f : Frame g b) (p : Pending g s old fs cs key idx fs.length)
   (sp : s.getReg .x2=word b) (buf : FStore g b s)
   (id : s.getReg .x10=word (g.base+idx)) (lt : fs.length<g.cap) :
   ∃ t,Steps keygenImage s 10 10 t∧Guard g b s t∧Saved [] s t ∧
     Lists g t old (fs++[key]) cs∧t.pc=word 10064∧t.getReg .x11=word (fs.length+1):=by
 have:=r.ok.level.2
 have pos:=(rank_lower g).trans r.ok.ranks
 have:=(rank_room r.ok r.deep).2
 have fit : g.off+fs.length<51918:=by omega
 have a := load_part (rs:=[]) (rd:=.x12) (.inr (by decide)) <|
   BTip.fieldB (s:=s) (m:=10024) (rs:=.x24) (by unfold placed;decide) rfl pc
     buf.dest r.ok.lt (by decide) p.count (by omega)
 let s₁ := Fill.see s 10024 .x12 fs.length
 have ok : accessValid (offAddr.eval s₁) 8=true:=by
   rw [offFrame (s:=s₁) (b:=b) sp];exact f.room.valid (by decide)
 have a' := part (s:=s₁) (rs:=[]) (by unfold placed;decide) b10028 rfl ok rfl rfl rfl rfl
 let s₂ := b10028.res.toState s₁
 have adr : s₂.getReg .x11=cellAt .key g.code 6:=by
   change s₁.getMem (offAddr.eval s₁)=_
   rw [offFrame (s:=s₁) (b:=b) sp]
   exact buf.off
 have c := load_part (rs:=[]) (rd:=.x13) (.inr (by decide)) <|
   BTip.fieldB (s:=s₂) (m:=10032) (rs:=.x11) (by unfold placed;decide) rfl rfl
     adr r.ok.lt (by decide) (show cursorField s₂ g.code 6=small g.off from r.off) (by omega)
 let s₃ := Fill.see s₂ 10032 .x13 g.off
 have d:=part (s:=s₃) (rs:=[]) (by unfold placed;decide) b10036 rfl (by trivial) rfl rfl rfl rfl
 let s₄ := b10036.res.toState s₃
 have tick : s₄.getReg .x11=word (fs.length+1):=next32 (by omega)
 have a₀ := ((a.trans a').trans c).trans d
 have w:=BTip.storeB (s:=s₄) (k:=10040) (rs:=.x24) (rd:=.x11) (δ:=0#64)
   (x32:=small (fs.length+1)) (by unfold placed;decide) rfl rfl
   (by rw [BitVec.add_zero];exact buf.dest) (Child.access32 r.ok.lt (show 9<11 by decide))
   (by rw [tick,Nodes.truncate])
 let s₅ := BTip.setCount s₄ g 9 (fs.length+1) 10040
 have d₀ : Guard g b s₄ s₅ := Guard.count f r.ok
 have p' : Pending g s₅ old fs cs key idx (fs.length+1) := (p.same a₀.same).increment f
 have t:=part (s:=s₅) (rs:=[]) (by unfold placed;decide) b10044 rfl (by trivial) rfl rfl rfl rfl
 let s₆ := b10044.res.toState s₅
 have loc : s₆.getReg .x12=Complete.ptr false (g.off+fs.length):=by
   change s.getReg .x22+(((word fs.length+word g.off) <<< (32:Nat)) >>> (30:Nat))=_
   rw [buf.target,BitVec.add_comm,BitVec.add_comm (word fs.length)]
   exact BTip.channel_index false _ _ fit
 have st:=BTip.storeB (s:=s₆) (k:=10060) (rs:=.x12) (rd:=.x10) (δ:=0#64)
   (x32:=small (g.base+idx)) (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
   (BTip.ptrValid false fit) (by change (s.getReg .x10).truncate 32=_;rw [id,Nodes.truncate])
 have reg : Saved [] s s₅ := by intro x h ne;exact a₀.regs x h ne
 refine ⟨_,((a₀.path.trans w).trans t.path).trans st,
   (((Guard.same a₀.same).trans d₀).trans (Guard.same t.same)).trans (Guard.tag f r.ok r.deep lt),
   ?_,(p'.same t.same).pushF f lt,rfl,tick⟩
 intro x h ne
 exact (reg.trans t.regs) x h ne
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
variable {mode : Mode}
theorem finishF (pick : mode≠.chosen) (pc : s.pc=word mode.back) (r : Fixed g s e left right)
  (f : Frame g b) (p : Pending g s old fs cs key idx fs.length)
  (sp : s.getReg .x2=word b) (buf : FStore g b s)
  (id : s.getReg .x10=word (g.base+idx)) (lt : fs.length<g.cap) :
  ∃ t,Steps keygenImage s 10 10 t∧Guard g b s t∧Saved [] s t ∧
   Lists g t old (fs++[key]) cs∧t.pc=word (mode.back+40)∧t.getReg .x11=word (fs.length+1):=by
 cases mode with
 | chosen=>exact False.elim (pick rfl)
 | even=>exact finishEven pc r f p sp buf id lt
 | odd=>exact finishOdd pc r f p sp buf id lt
theorem oneF (h : Hash) (f : Frame g b) (site : SiteAt mode g s b a₁ a₂) (pick : mode≠.chosen)
   (buf : FStore g b s) (r : Fixed g s e left right) (ls : Lists g s old fs cs)
   (q : Children g s a₁ a₂ key) (lt : fs.length<g.cap) :
   ∃ t n c d,Walk keygenImage h s t (Lookup.trace h g key old) n c d ∧
     c+294≤lookupFee g.cap∧Guard g b s t∧Saved [] s t ∧
     Lists g t (Lookup.update h g key old) (fs++[key]) cs∧t.pc=word (mode.back+40) ∧
     t.getReg .x11=word (fs.length+1):=by
 have room : mode.room g fs cs:=by cases mode <;> first | exact lt | exact False.elim (pick rfl)
 obtain ⟨u,n,c,d,w,fee,here,id,e₀,z,p,_⟩:=invoke h f site ls q room
 obtain ⟨t,last,e₁,x,result,pc',ct⟩ :=
   finishF pick here (r.move e₀) f p ((z _ (by decide) (by decide)).trans site.sp)
     (buf.move f e₀ z) id lt
 have path:=w.trans (Walk.ordinary last)
 rw [List.append_nil] at path
 exact ⟨t,_,_,_,path,by omega,e₀.trans e₁,z.trans x,result,pc',ct⟩
end A156.KG.Merge
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
structure Delta (g : Stem) (b : Nat) (s t : MachineState) : Prop extends Area g b s t where
 f : cursorField t g.code 9=cursorField s g.code 9
theorem Delta.same (e : t.mem=s.mem) : Delta g b s t :=
 ⟨Area.same e,by simp only [cursorField,MachineState.getWord32,MachineState.getMem,e]⟩
theorem Delta.trans (p : Delta g b s t) (q : Delta g b t u) : Delta g b s u :=
 ⟨p.toArea.trans q.toArea,q.f.trans p.f⟩
structure Edit (g : Stem) (b j : Nat) (s t : MachineState) : Prop extends Delta g b s t where
 tail : ∀ i,g.off+j < i→ i<51918→ Complete.tag t true i=Complete.tag s true i
theorem Edit.same (e : t.mem=s.mem) : Edit g b j s t :=
 ⟨Delta.same e,fun _ _ _=>by simp only [Complete.tag,MachineState.getWord32,MachineState.getMem,e]⟩
theorem Edit.trans (p : Edit g b j s t) (q : Edit g b j t u) : Edit g b j s u :=
 ⟨p.toDelta.trans q.toDelta,fun _ a l=>(q.tail _ a l).trans (p.tail _ a l)⟩
theorem Edit.count (ok : g.Fits) (fr : Frame g b) :
   Edit g b j s (BTip.setCount s g 10 n pc) :=
 ⟨⟨BTip.area_count ok fr (.inr rfl),BTip.count_there ok (by decide) ok.lt
   (by decide) (.inr (by decide))⟩,fun _ _ hi=>BTip.count_array ok (by decide) hi⟩
theorem Edit.tag (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
   (prev : k≤j) (lt : k<g.cap) :
   Edit g b j s (BTip.putTag s true (g.off+k) idx pc):=by
 have:=(rank_room ok nd).2
 have fit : g.off+k<51918:=by omega
 exact ⟨⟨BTip.area_tag ok nd fr lt,BTip.tag_cursor fit ok.lt (by decide)⟩,
   fun _ gt hi=>BTip.tag_there fit hi (.inr (by omega))⟩
structure Unread (g : Stem) (s : MachineState) (vs : List Node) (j : Nat) (todo : List Node) : Prop where
 len : j+todo.length≤g.cap
 row : ∀ i x,todo[i]?=some x→ ∃ k,
  Complete.tag s true (g.off+(j+i))=small (g.base+k)∧vs[k]?=some x
theorem Unread.start (ix : Indexes g s old true cs) :
  Unread g s (old.map Prod.snd) 0 (cs.map (answerAt old)):=by
 refine ⟨by simp only [Nat.zero_add,List.length_map];exact ix.cap,?_⟩
 intro i x hit
 rw [List.getElem?_map,Option.map_eq_some_iff] at hit
 obtain ⟨key,pr,rfl⟩:=hit
 rw [Nat.zero_add]
 exact ix.position pr
theorem Unread.first (p : Unread g s vs j (x::todo)) :
  ∃ k,Complete.tag s true (g.off+j)=small (g.base+k)∧vs[k]?=some x :=
 p.row 0 x rfl
theorem Unread.next (ok : g.Fits) (nd : 0<g.dep) (p : Unread g s vs j (x::todo))
  (step : Edit g b j s t) : Unread g t vs (j+1) todo:=by
 have lim:=p.len
 rw [List.length_cons] at lim
 have:=(rank_room ok nd).2
 refine ⟨by omega,?_⟩
 intro i y get
 obtain ⟨k,r,v⟩:=p.row (i+1) y get
 have hi:=(List.getElem?_eq_some_iff.mp get).1
 rw [show j+1+i=j+(i+1) by omega]
 exact ⟨_,(step.tail _ (by omega) (by omega)).trans r,v⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
structure Regs (g : Stem) (b n len j : Nat) (s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 bank : s.getReg .x5=word 2107048
 loc : s.getReg .x6=Finish.field (word g.base) 2107064
 start : s.getReg .x7=word g.base
 count : s.getReg .x10=word n
 idx : s.getReg .x11=word j
 offset : s.getReg .x12=word g.off
 last : s.getReg .x13=word (g.base+n)
 stop : s.getReg .x14=word (g.base+n)
 dest : s.getReg .x15=cellAt .key g.code 10
 size : s.getReg .x16=word len
 first : s.getReg .x17=word (g.base+1)
 chosen : s.getReg .x28=word 8447336
 one : s.getReg .x29=1#64
theorem Regs.sweep (r : Regs g b n len j s) (p : Sweep s t k) : Regs g b n len j t :=
 ⟨(p.keep _ (by decide)).trans r.sp,
   (p.keep _ (by decide)).trans r.bank,
   (p.keep _ (by decide)).trans r.loc,
   (p.keep _ (by decide)).trans r.start,
   (p.keep _ (by decide)).trans r.count,
   (p.keep _ (by decide)).trans r.idx,
   (p.keep _ (by decide)).trans r.offset,
   (p.keep _ (by decide)).trans r.last,
   (p.keep _ (by decide)).trans r.stop,
   (p.keep _ (by decide)).trans r.dest,
   (p.keep _ (by decide)).trans r.size,
   (p.keep _ (by decide)).trans r.first,
   (p.keep _ (by decide)).trans r.chosen,
   (p.keep _ (by decide)).trans r.one⟩
def location (j len : Nat) : Word:=if j=len then word 9472 else word 9336
shrincs_block b9328:=Complete.run 9328 2
shrincs_block b9336:=Complete.run 9336 4
theorem advance (r : Regs g b n len j s) (pc : s.pc=word 9328)
   (lt : j<len) (bound : len≤51918) :
   ∃ t,Steps keygenImage s 2 2 t∧t.mem=s.mem∧Regs g b n len (j+1) t ∧
     t.pc=location (j+1) len:=by
 let t:=b9328.res.toState s
 have next : t.getReg .x11=word (j+1):=by
   change s.getReg .x11+1#64=_
   rw [r.idx,Root.word_succ]
 have br : t.pc=if t.getReg .x11==s.getReg .x16 then word 9472 else word 9336:=rfl
 have eq : word (j+1)=word len ↔ j+1=len:=by
   rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
 refine ⟨t,block (by unfold placed;decide) b9328 pc (by trivial),rfl,
   ⟨r.sp,r.bank,r.loc,r.start,r.count,next,r.offset,r.last,r.stop,r.dest,r.size,r.first,r.chosen,r.one⟩,?_⟩
 rw [br,next,r.size,location]
 simp only [beq_iff_eq,eq]
theorem candidate (r : Regs g b n len j s) (pc : s.pc=word 9336)
  (lt : g.off+j<51918) (id : Complete.tag s true (g.off+j)=small idx) (hi : idx<150810) :
  ∃ t,Steps keygenImage s 5 5 t∧t.mem=s.mem∧Regs g b n len j t ∧
   t.pc=word 9356∧t.getReg .x30=word idx:=by
 let u:=b9336.res.toState s
 have p:=block (by unfold placed;decide) b9336 pc (by trivial)
 have adr : u.getReg .x30=Complete.ptr true (g.off+j):=by
  change s.getReg .x28+(((s.getReg .x12+s.getReg .x11) <<< (32:Nat)) >>> (30:Nat))=_
  rw [r.chosen,r.offset,r.idx,BitVec.add_comm]
  exact BTip.channel_index true _ _ lt
 have q:=loadB (rd:=.x30) (rs:=.x30) (kind:=.wu) (δ:=0#64) (m:=9352) (s:=u) (n:=idx)
  (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,adr])
  (BTip.ptrValid true lt) id (by omega) (.inr rfl)
 exact ⟨_,p.trans q,rfl,⟨r.sp,r.bank,r.loc,r.start,r.count,r.idx,r.offset,r.last,r.stop,r.dest,r.size,r.first,r.chosen,r.one⟩,rfl,rfl⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
shrincs_block b9356:=Complete.run 9356 1
shrincs_block b9360:=Complete.run 9360 8
shrincs_block b9460:=Complete.run 9460 2
theorem loaded (r : Regs g b (n+1) len j s) (pc : s.pc=word 9356)
  (id : s.getReg .x30=word idx) (hi : idx<150810)
  (room : g.base+n<150810) :
  ∃ t,Steps keygenImage s 9 9 t∧t.mem=s.mem∧Regs g b (n+1) len j t ∧
   t.pc=word 9416∧t.getReg .x30=word idx∧Compare false t g.base n idx:=by
 let u:=b9356.res.toState s
 have p:=block (by unfold placed;decide) b9356 pc (by trivial)
 have br : u.pc=if !BitVec.ult (s.getReg .x7) (s.getReg .x13) then word 9296 else word 9360:=rfl
 rw [r.start,r.last,BTip.u_lit (by omega) (by omega),decide_eq_true (by omega : g.base < g.base+(n+1))] at br
 have q:=block (s:=u) (by unfold placed;decide) b9360 br (by trivial)
 let t:=b9360.res.toState u
 have goal : t.getReg .x8=Finish.entry (word idx):=by
  change s.getReg .x5+(s.getReg .x30 <<< (5:Nat))=_
  rw [r.bank,id,BitVec.add_comm];rfl
 have neg : t.getReg .x9=0#64-word idx:=by
  change 0#64-s.getReg .x30=_
  rw [id]
 exact ⟨_,p.trans q,rfl,⟨r.sp,r.bank,r.loc,r.start,r.count,r.idx,r.offset,r.last,r.stop,r.dest,r.size,r.first,r.chosen,r.one⟩,rfl,id,
  ⟨room,hi,rfl,r.count,by rw [Nat.add_assoc];exact r.stop,r.loc,r.first,neg,goal,fun _=>r.one⟩⟩
theorem decision (r : Regs g b n len j s) (pc : s.pc=word 9460)
   (id : s.getReg .x30=word idx) (flag : s.getReg .x31=(if k=1 then 1#64 else 0#64)) :
   ∃ t,Steps keygenImage s 2 2 t∧t.mem=s.mem∧Regs g b n len j t ∧
     t.pc=(if k=1 then word 9296 else word 9468)∧t.getReg .x30=word idx:=by
 have br : (b9460.res.toState s).pc=
   (if !((s.getReg .x31 &&& 1#64)==0#64) then word 9296 else word 9468):=rfl
 refine ⟨_,block (by unfold placed;decide) b9460 pc (by trivial),rfl,
   ⟨r.sp,r.bank,r.loc,r.start,r.count,r.idx,r.offset,r.last,r.stop,r.dest,r.size,r.first,r.chosen,r.one⟩,?_,id⟩
 rw [br,flag]
 split <;> rfl
theorem classify (r : Regs g b vs.length len j s) (pc : s.pc=word 9336)
   (lt : g.off+j<51918) (tag : Complete.tag s true (g.off+j)=small (g.base+k))
   (bank : Child.stores s g.base vs) (get : vs[k]?=some x)
   (lim : g.base+vs.length≤150810) :
   ∃ t d,Steps keygenImage s d d t∧d≤16+18*vs.length∧t.mem=s.mem ∧
     Regs g b vs.length len j t∧t.pc=(if vs.count x=1 then word 9296 else word 9468) ∧
     t.getReg .x30=word (g.base+k):=by
 have hk:=(List.getElem?_eq_some_iff.mp get).1
 have hi : g.base+k<150810:=by omega
 obtain ⟨u,p,m,ctrl,loc,id⟩:=candidate r pc lt tag hi
 obtain ⟨n,hlen⟩ : ∃ n,vs.length=n+1:=⟨vs.length-1,by omega⟩
 rw [hlen] at ctrl
 obtain ⟨v,q,a,reg,point,xid,arg⟩:=loaded ctrl loc id hi (by omega)
 have same:=a.trans m
 have data : Child.stores v g.base vs:=(Area.same (b:=b) (g:=g) same).stored lim bank
 obtain ⟨w,d,path,fee,here,flag⟩:=BTip.single_join arg point data get hlen
 obtain ⟨t,z,e,l,end_,chosen⟩ :=
   decision (reg.sweep path) here ((path.keep _ (by decide)).trans xid) flag
 rw [← hlen] at l
 exact ⟨_,_,((p.trans q).trans path.path).trans z,by omega,
   e.trans (path.mem.trans same),l,end_,chosen⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
shrincs_block b9300:=Complete.run 9300 1
shrincs_block b9308:=Complete.run 9308 4
shrincs_block b9468:=Complete.run 9468 1
theorem insert (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
  (r : Regs g b n len j s) (pc : s.pc=word 9296)
  (id : s.getReg .x30=word idx)
  (ch : Channels g s xs ys ys.length) (le : ys.length≤j) (lt : j<g.cap)
  (own : rowOf g idx) (val : Rec s (word idx) x) :
  ∃ t,Steps keygenImage s 8 8 t∧Edit g b j s t∧Regs g b n len j t ∧
   Channels g t xs (ys++[x]) (ys.length+1)∧t.pc=word 9328:=by
 have lim:=(rank_room ok nd).2
 have fits : g.off+ys.length<51918:=by omega
 have room:=le.trans_lt lt
 let a:=Fill.see s 9296 .x31 ys.length
 let u:=b9300.res.toState a
 let v:=BTip.setCount u g 10 (ys.length+1) 9304
 let w:=b9308.res.toState v
 let t:=BTip.putTag w true (g.off+ys.length) idx 9324
 have read:=BTip.fieldB (m:=9296) (rs:=.x15) (rd:=.x31) (j:=10)
  (by unfold placed;decide) rfl pc r.dest ok.lt (by decide) ch.count (by omega)
 have inc:=block (s:=a) (by unfold placed;decide) b9300 rfl (by trivial)
 have tick : u.getReg .x8=word (ys.length+1):=Root.word_succ _
 have write:=BTip.storeB (s:=u) (k:=9304) (rs:=.x15) (rd:=.x8) (δ:=0#64)
  (v:=cellAt .key g.code 10) (x32:=small (ys.length+1))
  (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero];exact r.dest)
  (Child.access32 ok.lt (by decide)) (by rw [tick];exact Nodes.truncate _)
 have slide:=block (s:=v) (by unfold placed;decide) b9308 rfl (by trivial)
 have slot : w.getReg .x31=Complete.ptr true (g.off+ys.length):=by
  change s.getReg .x28+(((word ys.length+s.getReg .x12) <<< (32:Nat)) >>> (30:Nat))=_
  rw [r.chosen,r.offset,BitVec.add_comm (word ys.length),BitVec.add_comm]
  exact BTip.channel_index true _ _ fits
 have send:=BTip.storeB (s:=w) (k:=9324) (rs:=.x31) (rd:=.x30) (δ:=0#64)
  (v:=Complete.ptr true (g.off+ys.length)) (x32:=small idx)
  (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,slot]) (BTip.ptrValid true fits)
  (by change (s.getReg .x30).truncate 32=_;rw [id,Nodes.truncate])
 have p : Edit g b j s u:=Edit.same rfl
 have q : Edit g b j u v:=Edit.count ok fr
 have a₀ : Edit g b j v w:=Edit.same rfl
 have z : Edit g b j w t:=Edit.tag ok nd fr le room
 have before:=(p.trans q).trans a₀
 have stored:=before.toArea.record (fits_id ok own) val
 have mid : Channels g w xs ys (ys.length+1) :=
  ((ch.same (t:=u) ok nd rfl).setC (n:=ys.length+1) (pc:=9304) ok nd fr).same ok nd rfl
 exact ⟨_,(((read.trans inc).trans write).trans slide).trans send,
  before.trans z,⟨r.sp,r.bank,r.loc,r.start,r.count,r.idx,r.offset,r.last,r.stop,r.dest,r.size,r.first,r.chosen,r.one⟩,mid.addC ok nd fr rfl room own stored,rfl⟩
theorem choose (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
   (r : Regs g b n len j s) (pc : s.pc=(if vs.count x=1 then word 9296 else word 9468))
   (id : s.getReg .x30=word idx)
   (ch : Channels g s xs ys ys.length) (le : ys.length≤j) (lt : j<g.cap)
   (own : rowOf g idx) (val : Rec s (word idx) x) :
   let out:=appendUnique vs ys x
   ∃ t d,Steps keygenImage s d d t∧d≤8∧Edit g b j s t∧Regs g b n len j t ∧
     Channels g t xs out out.length∧t.pc=word 9328:=by
 dsimp only [appendUnique]
 by_cases unique : vs.count x=1
 · rw [if_pos unique] at pc ⊢
   rw [List.length_append,List.length_singleton]
   obtain ⟨t,p,q,h,c,w⟩:=insert ok nd fr r pc id ch le lt own val
   exact ⟨t,8,p,le_rfl,q,h,c,w⟩
 · rw [if_neg unique] at pc ⊢
   have p:=block (by unfold placed;decide) b9468 pc (by trivial)
   exact ⟨_,1,p,by decide,Edit.same rfl,⟨r.sp,r.bank,r.loc,r.start,r.count,r.idx,r.offset,r.last,r.stop,r.dest,r.size,r.first,r.chosen,r.one⟩,ch.same ok nd rfl,rfl⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
theorem passOne (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
   (r : Regs g b vs.length len j s) (pc : s.pc=location j len)
   (ch : Channels g s xs ys ys.length) (le : ys.length≤j)
   (bank : Child.stores s g.base vs) (fit : g.base+vs.length≤g.lo.base)
   (unread : Unread g s vs j (x::todo)) (last : j+(x::todo).length=len) :
   let out:=appendUnique vs ys x
   ∃ t d,Steps keygenImage s d d t∧d≤26+18*vs.length∧Edit g b j s t ∧
     Regs g b vs.length len (j+1) t∧t.pc=location (j+1) len ∧
     Channels g t xs out out.length:=by
 have lim:=unread.len
 rw [List.length_cons] at last lim
 have lt : j<g.cap:=by omega
 have:=(rank_room ok nd).2
 have bound:=fit.trans (g.cut.trans ok.entries)
 obtain ⟨k,tag,get⟩:=unread.first
 have hk:=(List.getElem?_eq_some_iff.mp get).1
 have own : rowOf g (g.base+k):=⟨Nat.le_add_right _ _,by omega⟩
 rw [location,if_neg (by omega : j≠len)] at pc
 obtain ⟨u,m,p,fee,same,reg,next,id⟩ :=
   classify r pc (by omega) tag bank get bound
 obtain ⟨v,a,q,cost,delta,ctrl,kept,here⟩ :=
   choose ok nd fr reg next id (ch.same ok nd same) le lt own (recSame (bank _ _ get) same)
 obtain ⟨t,w,e,after,dest⟩:=advance ctrl here (by omega) (by omega)
 exact ⟨t,_,(p.trans q).trans w,by omega,
   ((Edit.same same).trans delta).trans (Edit.same e),after,dest,kept.same ok nd e⟩
theorem survey (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
   (r : Regs g b vs.length len j s) (pc : s.pc=location j len)
   (ch : Channels g s xs ys ys.length) (le : ys.length≤j)
   (bank : Child.stores s g.base vs) (fit : g.base+vs.length≤g.lo.base)
   (unread : Unread g s vs j todo) (last : j+todo.length=len) :
   let out:=ys++screened vs todo
   ∃ t d,Steps keygenImage s d d t∧d≤(26+18*vs.length)*todo.length∧Delta g b s t ∧
     Regs g b vs.length len len t∧t.pc=word 9472∧Channels g t xs out out.length:=by
 induction todo generalizing j s ys with
 | nil =>
   simp only [List.length_nil,Nat.add_zero] at last
   subst j
   rw [location,if_pos rfl] at pc
   simp only [screened,List.filter_nil,List.append_nil]
   exact ⟨_,0,Steps.refl _,Nat.zero_le _,Delta.same rfl,r,pc,ch⟩
 | cons x todo ih =>
   obtain ⟨u,i,p,cost,edit,reg,next,kept⟩:=passOne ok nd fr r pc ch le bank fit unread last
   have rest:=unread.next ok nd edit
   have same:=edit.toArea.stored (fit.trans (g.cut.trans ok.entries)) bank
   rw [List.length_cons] at last
   obtain ⟨t,k,q,fee,delta,regs,addr,final⟩ :=
     ih reg next kept (BTip.append_lim le) same rest (by omega)
   rw [BTip.append_screen] at final
   exact ⟨_,_,p.trans q,by rw [List.length_cons,Nat.mul_succ];omega,edit.toDelta.trans delta,
     regs,addr,final⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
structure Begin (g : Stem) (b len : Nat) (s : MachineState) : Prop where
 pc : s.pc=word 9184
 sp : s.getReg .x2=word b
 code : s.getMem (frameAt b 3)=word g.code
 count : s.getReg .x19=word len
def codeAddr : Addr:=⟨some (.reg .x2),word 24⟩
theorem codeFrame (sp : s.getReg .x2=word b) : codeAddr.eval s=frameAt b 3:=by
 change s.getReg .x2 + word 24=word (b+24)
 rw [sp,word,word,word,BitVec.ofNat_add]
shrincs_block b9184:=Complete.run 9184 2
shrincs_block b9192:=Complete.run 9192 5
shrincs_block b9220:=Complete.run 9220 1
theorem begin (g₀ : Begin g b len s) (fr : Frame g b) (lt : len≤51918) :
  ∃ t,Steps keygenImage s 2 2 t∧t.mem=s.mem∧t.getReg .x2=word b ∧
   t.getReg .x11=word g.code∧t.getReg .x19=word len ∧
   t.pc=(if len=0 then word 9472 else word 9192):=by
 have ok : accessValid (codeAddr.eval s) 8=true:=by
  rw [codeFrame g₀.sp];exact fr.room.valid (by decide)
 have data:=g₀.code
 rw [← codeFrame g₀.sp] at data
 have br : (b9184.res.toState s).pc=if s.getReg .x19==0#64 then word 9472 else word 9192:=rfl
 have eq : word len=0#64 ↔ len=0:=by
  rw [BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
 refine ⟨_,block (by unfold placed;decide) b9184 g₀.pc ok,rfl,g₀.sp,data,g₀.count,?_⟩
 rw [br,g₀.count]
 simp only [beq_iff_eq,eq]
structure Fields (g : Stem) (b n len : Nat) (s : MachineState) : Prop where
 pc : s.pc=word 9228
 sp : s.getReg .x2=word b
 total : s.getReg .x19=word len
 start : s.getReg .x7=word g.base
 count : s.getReg .x10=word n
 zero : s.getReg .x11=0#64
 off : s.getReg .x12=word g.off
 addr : s.getReg .x15=Child.ptr g.code
theorem fields (pc : s.pc=word 9192) (sp : s.getReg .x2=word b)
  (code : s.getReg .x11=word g.code) (total : s.getReg .x19=word len)
  (st : StateAt g s old) (off : cursorField s g.code 6=small g.off) :
  ∃ t,Steps keygenImage s 9 12 t∧t.mem=s.mem∧Fields g b old.length len t:=by
 have ok:=st.ok
 have room:=(reserve_join ok st.deep st.fork).2
 have:=st.len
 have addr:=(rank_room ok st.deep).2
 let a:=b9192.res.toState s
 have p:=block (by unfold placed;decide) b9192 pc (by trivial)
 have loc : a.getReg .x15=Child.ptr g.code:=by
  change BTip.mul44 (s.getReg .x11)+cursorBase .key=_
  rw [code,BTip.mul44_eq,BitVec.add_comm];rfl
 have q:=loadB (s:=a) (m:=9212) (n:=g.base) (rd:=.x7) (rs:=.x15) (kind:=.wu) (δ:=20#64)
  (by unfold placed;decide) rfl rfl (by rw [loc];exact Child.field _ 5)
  (Child.access32 ok.lt (show 5<11 by decide)) st.base (by omega) (.inr rfl)
 let u:=Fill.see a 9212 .x7 g.base
 have z:=readB (s:=u) (k:=g.code) (n:=old.length) (j:=7) (m:=9216) (rd:=.x10) (rs:=.x15)
  (by unfold placed;decide) rfl rfl loc ok.lt (by decide) st.count (by omega)
 let v:=Fill.see u 9216 .x10 old.length
 have w:=block (s:=v) (by unfold placed;decide) b9220 rfl (by trivial)
 let y:=b9220.res.toState v
 have end_:=readB (s:=y) (k:=g.code) (n:=g.off) (j:=6) (m:=9224) (rd:=.x12) (rs:=.x15)
  (by unfold placed;decide) rfl rfl loc ok.lt (by decide) off (by omega)
 exact ⟨_,(((p.trans q).trans z).trans w).trans end_,rfl,⟨rfl,sp,total,rfl,rfl,rfl,rfl,loc⟩⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
shrincs_block b9228:=Complete.run 9228 17
theorem registers (r : Fields g b n len s)
   (lim : g.base+n≤150810) (lt : len≤51918) :
   ∃ t,Steps keygenImage s 17 17 t∧t.mem=s.mem∧Regs g b n len 0 t ∧
     t.pc=word 9336:=by
 let t:=b9228.res.toState s
 have p:=block (by unfold placed;decide) b9228 r.pc (by trivial)
 have sum : t.getReg .x13=word (g.base+n):=by
   change (BinOp.w .add).eval (s.getReg .x10) (s.getReg .x7)=_
   rw [r.count,r.start,Child.add32 (by omega),Nat.add_comm]
 refine ⟨t,p,rfl,⟨r.sp,rfl,?_,?_,r.count,r.zero,r.off,sum,?_,?_,?_,?_,rfl,rfl⟩,rfl⟩
 · rw [← r.start];rfl
 · change (BinOp.w .add).eval (s.getReg .x7) 0#64=_
   rw [r.start,Child.word_add32,BitVec.add_zero,Child.word_small (by omega)]
 · change Child.zext (t.getReg .x13)=_
   rw [sum,Child.zext_word lim]
 · rw [← Child.field,← r.addr];rfl
 · change Child.zext (s.getReg .x19)=_
   rw [r.total,Child.zext_word (by omega)]
 · change s.getReg .x7+1#64=_
   rw [r.start,Root.word_succ]
theorem prepare (r : Begin g b len s) (fr : Frame g b)
  (st : StateAt g s old) (off : cursorField s g.code 6=small g.off)
  (active : len≠0) (cap : len≤g.cap) :
  ∃ t,Steps keygenImage s 28 31 t∧t.mem=s.mem∧Regs g b old.length len 0 t ∧
   t.pc=location 0 len:=by
 have:=(rank_room st.ok st.deep).2
 have hi : len≤51918:=by omega
 obtain ⟨u,p,m,sp,id,c,pc⟩:=begin r fr hi
 rw [if_neg active] at pc
 obtain ⟨v,q,h,f⟩:=fields pc sp id c (st.same m)
  (by simpa only [cursorField,MachineState.getWord32,MachineState.getMem,m] using off)
 have:=(reserve_join st.ok st.deep st.fork).2
 have:=st.len
 obtain ⟨t,a,k,reg,dest⟩:=registers f (by omega) hi
 rw [location,if_neg (Ne.symm active)]
 exact ⟨t,(p.trans q).trans a,k.trans (h.trans m),reg,dest⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
theorem compress (r : Begin g b cs.length s) (fr : Frame g b)
   (ls : Lists g s old fs cs) (off : cursorField s g.code 6=small g.off)
   (zero : cursorField s g.code 10=0) :
   let out:=screened (old.map Prod.snd) (cs.map (answerAt old))
   ∃ t i cost,Steps keygenImage s i cost t ∧
     cost≤31+(26+18*old.length)*cs.length∧Delta g b s t ∧
     t.pc=word 9472∧t.getReg .x2=word b ∧
     Channels g t (fs.map (answerAt old)) out out.length:=by
 have ok:=ls.bank.ok
 have nd:=ls.bank.deep
 have ch : Channels g s (fs.map (answerAt old)) [] 0 :=
   ⟨ls.f.line ls.bank,BTip.line_nil _ _ _,zero⟩
 by_cases empty : cs.length=0
 · have no:=List.length_eq_zero_iff.mp empty
   subst cs
   obtain ⟨t,p,mem,sp,_,_,end_⟩:=begin r fr (by decide)
   rw [if_pos empty] at end_
   exact ⟨_,2,2,p,by omega,Delta.same mem,end_,sp,ch.same ok nd mem⟩
 obtain ⟨u,p,mem,reg,pc⟩:=prepare r fr ls.bank off empty ls.c.cap
 have after:=ls.same mem
 have fit : g.base+(old.map Prod.snd).length≤g.lo.base:=by
   have:=(reserve_join ok nd ls.bank.fork).1
   have:=ls.bank.len
   rw [List.length_map];omega
 have len : (old.map Prod.snd).length=old.length:=by rw [List.length_map]
 rw [←len] at reg
 obtain ⟨t,d,walk,fee,out,re,go,channels⟩ :=
   survey ok nd fr reg pc (ch.same ok nd mem) (Nat.zero_le _) after.bank.ledger.bank fit
     (Unread.start after.c) (by simp)
 rw [List.length_map,List.length_map] at fee
 exact ⟨_,_,_,p.trans walk,by omega,(Delta.same mem).trans out,go,re.sp,channels⟩
theorem budget {fee : Nat} (bound : fee≤31+(26+18*old.length)*cs.length)
    (ls : Lists g s old fs cs) :
    fee≤31+g.cap*filterFee g.cap:=by
  have:=ls.bank.len
  rw [Nat.mul_comm g.cap (filterFee _)]
  refine bound.trans (Nat.add_le_add_left (Nat.mul_le_mul ?_ ls.c.cap) _)
  unfold filterFee;omega
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
attribute [local irreducible] watch context
def collect (h : Hash) (rows : List Node) (g : Stem) (ks : List Pair) (old : Past) :=
 watch h (addM (context rows) (9-g.dep) g.seqn ks old)
theorem collect_nil : collect h rows g [] old=([],old):=by
 rw [collect,addM,watch_pure]
theorem collect_cons :
  collect h rows g (key::ks) old =
   let next:=collect h rows g ks (Lookup.update h g key old)
   (Lookup.trace h g key old ++ next.1,next.2) :=
 Lookup.bind h rows g key ks old
theorem collect_append :
  collect h rows g (ks++qs) old =
   let first:=collect h rows g ks old
   let next:=collect h rows g qs first.2
   (first.1++next.1,next.2):=by
 induction ks generalizing old with
 | nil=>rw [List.nil_append,collect_nil];rfl
 | cons y ys ih =>
  rw [List.cons_append,collect_cons,collect_cons,ih]
  simp only [List.append_assoc]
theorem collect_keep (get : old[j]?=some entry) (h : Hash) (rows : List Node)
  (g : Stem) (ks : List Pair) :
  (collect h rows g ks old).2[j]?=some entry:=by
 induction ks generalizing old with
 | nil=>rw [collect_nil];exact get
 | cons y ys ih =>
  rw [collect_cons]
  exact ih (Lookup.at_update get _ _ y)
theorem keep_old (st : StateAt g s (collect h rows g ks old).2) :
  Child.stores s g.base (values (putJoin old e)):=by
 intro j x get
 change (old.map Prod.snd)[j]?=some x at get
 rw [List.getElem?_map,Option.map_eq_some_iff] at get
 obtain ⟨item,pos,rfl⟩:=get
 exact st.ledger.bank _ _ (by rw [List.getElem?_map,collect_keep pos];rfl)
theorem usable_values (old : Past) (pairs : List (VT × VT)) :
  (lone (old.map Prod.snd) (pairs.map (unpack old))).map VT.val =
   screened (old.map Prod.snd) ((pairs.map edges).map (answerAt old)):=by
 rw [BTip.screened_map,List.map_map,List.map_map];rfl
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
def Entry (g : Stem) (b : Nat) (s : MachineState) (cs : List Pair) :=
 Begin g b cs.length s∨(cs=[]∧s.pc=word 9472∧s.getReg .x2=word b)
theorem output (r : Entry g b s cs) (fr : Frame g b)
   (ls : Lists g s old fs cs) (off : cursorField s g.code 6=small g.off)
   (zero : cursorField s g.code 10=0) :
   let out:=screened (old.map Prod.snd) (cs.map (answerAt old))
   ∃ t i cost,Steps keygenImage s i cost t∧cost≤31+g.cap*filterFee g.cap ∧
     Delta g b s t∧t.pc=word 9472∧t.getReg .x2=word b ∧
     Channels g t (fs.map (answerAt old)) out out.length:=by
 rcases r with r|⟨rfl,pc,sp⟩
 · obtain ⟨t,i,cost,walk,h,rest_⟩:=compress r fr ls off zero
   exact ⟨_,_,_,walk,budget h ls,rest_⟩
 · exact ⟨_,_,_,Steps.refl s,Nat.zero_le _,Delta.same rfl,pc,sp,
     ls.f.line ls.bank,BTip.line_nil _ _ _,zero⟩
variable {prs : List (VT × VT)}
theorem emit (h : Hash) (rows : List Node)
  (f : Frame g b) (fixed : Fixed g s e left right) (small_ : old.length≤g.cap)
  (info : Lists g s (collect h rows g (fs++prs.map edges) old).2 fs (prs.map edges))
  (r : Entry g b s (prs.map edges)) :
  let z:=(collect h rows g (fs++prs.map edges) old).2
  ∃ t n cost,Steps keygenImage s n cost t∧cost≤31+g.cap*filterFee g.cap ∧
   t.pc=word 9472∧t.getReg .x2=word b∧Held b s t∧Complete.Away g s t ∧
   Built g t (putJoin old e) (fs.map (answerAt z)) (lone (z.map Prod.snd) (prs.map (unpack z))):=by
 intro z
 obtain ⟨t,n,c,p,fee,eff,pc,sp,ch⟩:=output r f info fixed.off fixed.zero
 have keep:=keep_old (e:=e) info.bank
 have fit : g.base+(values (putJoin old e)).length≤150810:=by
  have:=(reserve_join fixed.ok fixed.deep fixed.fork).2
  change g.base+(old.map Prod.snd).length≤150810
  rw [List.length_map];omega
 have frCount : cursorField t g.code 9=small (fs.map (answerAt z)).length:=by
  rw [List.length_map];exact eff.f.trans info.count
 have final : Channels g t (fs.map (answerAt z)) ((lone (z.map Prod.snd)
   (prs.map (unpack z))).map VT.val) (lone (z.map Prod.snd) (prs.map (unpack z))).length:=by
  rw [←List.length_map (f:=VT.val) (as:=lone _ _),usable_values]
  exact ch
 have length : (values (putJoin old e)).length≤g.cap:=by
  change (old.map Prod.snd).length≤g.cap
  rw [List.length_map];exact small_
 exact ⟨_,_,_,p,fee,pc,sp,eff.held,eff.far,fixed.ok,fixed.deep,eff.toArea.stored fit keep,
  length,(eff.slot _ (by decide) (by decide) (by decide)).trans fixed.off,frCount,
  final.count,final.f,final.c⟩
end A156.KG.Compact
end
section
namespace A156.KG.Compact
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
attribute [local irreducible] watch context
def pairFee (n x y : Nat):=4919+200*(x+1)*(y+1)+n*(2*lookupFee n)
theorem price (n x y : Nat) :
  pairFee n x y + (31+n*filterFee n) + 50=joinFee n x y:=by
 unfold pairFee joinFee
 rw [Nat.mul_add n (2*lookupFee n)]
 omega
def PairWork :=
 ∀ (h : Hash) (rows : List Node) (g : Stem) (b : Nat) (s : MachineState)
  (old : Past) (e : Half) (l r : Output),
  0<g.dep→ g.terminal=false→ Frame g b→ Completed g b s old e l r→
  HasReciprocal s→
  let F:=discoveries g l r
  let C:=(candidates g l r).map edges
  let v:=collect h rows g (F++C) old
  ∃ t n c d,Walk keygenImage h s t v.1 n c d ∧
   c≤pairFee g.cap g.lo.tree.cap g.hi.tree.cap ∧
   Held b s t∧Complete.Away g s t ∧
   Fixed g t e l r∧Lists g t v.2 F C∧Entry g b t C
theorem merges (pairs : PairWork) : MergeWork:=by
 intro h rows g b s old e l r nd fork fr init magic _
 obtain ⟨u,n,c,d,run,cost,stack,far,fixed,lists,entry⟩ :=
  pairs h rows g b s old e l r nd fork fr init magic
 obtain ⟨t,i,k,last,fee,pc,sp,held,memory,built⟩ :=
  emit (prs:=candidates g l r) h rows fr fixed init.head.count lists entry
 have w:=run.trans (Walk.ordinary last)
 rw [List.append_nil] at w
 refine ⟨_,_,_,_,w,?_,pc,sp,stack.trans held,far.trans memory,built⟩
 rw [← price]
 exact Nat.add_le_add_right (Nat.add_le_add cost fee) 50
theorem with_pairs (pairs : PairWork) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 BTip.with_merges (merges pairs)
end A156.KG.Compact
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
open A156.KeyPrefix
variable {s t : MachineState} {m : ShrincsGolf.Message} {pk : PublicKey}
  {sig : Bytes 2745} {r : BitVec 97}
theorem digest_match (salt : SaltWords s r) (msg : Data.Stored s 48 m) :
  hashInput (digestState s)=Flow.hashMsg r m:=by
 obtain ⟨_,_,_,_,a,b,_⟩:=digest_regs s
 unfold hashInput
 rw [a,b]
 change (⟨0,readBuffer (digestState s) (word 0xfcc410).toNat (8*8)⟩ : Query) =
  ⟨0,digestBytes r m⟩
 exact Sigma.ext rfl (heq_of_eq (aligned_read (digestState s) (word 0xfcc410)
  8 (digestBytes r m) (by decide) (by decide) (digest_cells salt msg)))
def afterDigest (s : MachineState) (z : BitVec 256):=writeHash (digestState s) z
theorem digest_call (h : Hash) (pc : s.pc=0x10b4)
  (sp : s.getReg .x2=word 0xfcc250)
  (salt : SaltWords s r) (msg : Data.Stored s 48 m) :
  let q:=Flow.hashMsg r m
  Walk verifyImage h s (afterDigest s (h q)) [(q,h q)] 104 233 1:=by
 obtain ⟨path,ec⟩:=digest_body s pc sp
 have h0:=(digest_regs s).2.2.2.1
 have one:=Walk.hash (h:=h) (s:=digestState s) ec h0 (digest_admissible s) (digest_match salt msg)
 exact (Walk.ordinary path).trans one
structure AnswerWords (s : MachineState) (z : BitVec 256) : Prop where
 w0 : s.getMem (word 0xfcc3f0) = z.extractLsb' 0 64
 w1 : s.getMem (word 0xfcc3f8) = z.extractLsb' 64 64
 w2 : s.getMem (word 0xfcc400) = z.extractLsb' 128 64
 w3 : s.getMem (word 0xfcc408) = z.extractLsb' 192 64
theorem answer_words (s : MachineState) (z : BitVec 256) :
  AnswerWords (afterDigest s z) z:=by
 obtain ⟨h0,h1,h2,h3⟩:=writeHash_getMem_words (digestState s) z
 exact ⟨h0,h1,h2,h3⟩
theorem after_protect (s : MachineState) (z : BitVec 256) :
  Entry.Outside 0xfcc3f0 0xfcc450 s (afterDigest s z):=by
 intro a ha
 have equality : (afterDigest s z).getMem a=(digestState s).getMem a:=by
  apply writeHash_getMem_ne
  all_goals
   rw [(digest_regs s).2.2.2.2.2.2]
   intro e
   subst a
   exact (by decide : ¬ _) ha
 exact equality.trans (digest_protect s a (by omega))
structure AnswerFrame (s : MachineState) (m : ShrincsGolf.Message)
  (pk : PublicKey) (sig : Bytes 2745) (z : BitVec 256) : Prop where
 pc : s.pc=0x1254
 sp : s.getReg .x2=word 0xfcc250
 s0 : s.getReg .x8=word 0xfcc450
 kept : Entry.Kept s m pk sig
 words : AnswerWords s z
theorem after_frame (x8 : s.getReg .x8=word 0xfcc450) (live : Entry.Kept s m pk sig)
  (z : BitVec 256) : AnswerFrame (afterDigest s z) m pk sig z :=
 ⟨rfl,rfl,x8,live.keep (after_protect s z) (by decide) (by decide),answer_words s z⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit
variable {s : MachineState} {d : Draw} {x : Node} {i : Nat}
theorem bg_zero (d : Draw) : bg (pos d) 0 0=pos d:=by
 unfold bg pos
 rw [Nat.mod_eq_of_lt (positionWord_lt_40 d.pos)]
 simp
theorem primary_header (h : Live s d i x) (hi : i < 5) :
  (issued s).getMem src=word (hdr 0 8 0 (here d) 1 i (A156.Flow.hi [x])):=by
 change s.getReg .x18 ||| (s.getReg .x8 <<< (40:Nat))=_
 rw [h.hdr,h.cells.hi,head_mask (here d) 1 i x (ringSite_lt _ _) (by decide) (by omega)]
theorem primary_query (h : Live s d i x) (hi : i < 5) : hashInput (issued s)=askA d i x:=by
 apply words_request (k:=8) (l:=0) (t:=bg (pos d) 0 0) (i:=here d) (j:=1) (n:=i)
     (xs:=[x]) (by decide) (show 1 ≤ 3 by decide) rfl rfl
 intro u hu
 rw [bg_zero]
 interval_cases u
 · exact primary_header h hi
 · exact h.common.tree
 · exact h.cells.lo
 · exact h.cells.mid
 · exact h.common.tail4
 · exact h.common.tail5
 · exact h.common.tail6
 · exact h.common.tail7
theorem primary_admissible (s : MachineState) : hashArgumentsValid (issued s)=true:=by
 have a : (issued s).getReg .x10=src:=rfl
 have b : (issued s).getReg .x11=64:=rfl
 have c : (issued s).getReg .x12=dst:=rfl
 rw [hashArgumentsValid,a,b,c]
 decide +kernel
def replied (s : MachineState) (a : A156.Sampling.Answer):=writeHash (issued s) a
theorem primary_call (h : Live s d i x) (hi : i < 5) (oracle : Hash) :
  let q:=askA d i x
  Walk verifyImage oracle s (replied s (oracle q)) [(q,oracle q)] 13 142 1:=by
 obtain ⟨path,ec⟩:=issue_steps h.pc h.common.fix
 have hash:=Walk.hash (h:=oracle) ec h.mode (primary_admissible s) (primary_query h hi)
 exact (Walk.ordinary path).trans hash
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit
variable {s : MachineState} {d : Draw} {x : Node} {i : Nat}
def posted (s : MachineState) (a : A156.Sampling.Answer):=received (replied s a)
theorem posted_writes (s : MachineState) (a : A156.Sampling.Answer) : Writing s (posted s a):=by
 intro k _ out
 have ne : (replied s a).getMem k=(issued s).getMem k:=by
  have dst_eq : (issued s).getReg .x12=dst:=rfl
  apply A156.KeyPrefix.writeHash_getMem_ne
  all_goals rw [dst_eq]; intro he; rw [he] at out; revert out; decide
 exact ne.trans (issue_mem _ k (by omega))
theorem posted_common (h : Stable s d) (a : A156.Sampling.Answer) : Stable (posted s a) d:=by
 exact ⟨⟨rfl,rfl,rfl⟩,h.five,h.four,h.low,h.site,h.matchWord,h.stride,h.mask,h.owner,h.digit,
  h.magic,h.spill,h.tree,h.tail4,h.tail5,h.tail6,h.tail7⟩
def reduced (z c r : Word):=z - (rv64_mulhu (z >>> (1:Nat)) c >>> (5:Nat)) * r
theorem posted_cells (h : Live s d i x) (a : A156.Sampling.Answer) : Triple (posted s a) (project 121 a):=by
 have ⟨m0,m1,m2,_⟩:=writeHash_getMem_words (issued s) a
 change (replied s a).getMem dst=_ at m0
 change (replied s a).getMem (dst + 8)=_ at m1
 change (replied s a).getMem (dst + 16)=_ at m2
 have ⟨low,mid,top⟩:=project121 a
 constructor
 · exact m0.trans low
 · change ((replied s a).getMem (dst + 8) &&& s.getReg .x14) |||
     (reduced ((replied s a).getMem (dst + 16)) (s.getReg .x29) (s.getReg .x19) <<< (57:Nat))=_
   rw [m1,m2,h.common.low,h.magic,h.radix,residue_mask]
   exact mid
 · change reduced ((replied s a).getMem (dst + 16)) (s.getReg .x29) (s.getReg .x19) >>> (7:Nat)=_
   rw [m2,h.magic,h.radix]
   exact top
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit
variable {s : MachineState} {d : Draw} {x : Node} {i : Nat}
theorem posted_test (h : Live s d i x) (hi : i<5) (a : A156.Sampling.Answer) :
  let u:=posted s a
  Steps verifyImage (replied s a) 16 22 (u.setPC (if i+1=5 then 0x1cbc else 0x1c48)):=by
 have post:=posted_common h.common a
 have ctr : (posted s a).getReg .x10=word (i+1):=by
  change s.getReg .x15 &&& s.getReg .x28=_
  rw [h.next,h.common.mask,counter_mask _ hi]
 exact (recv_steps (s:=replied s a) rfl ⟨rfl,rfl,rfl⟩).trans
  (repeat_test rfl post.five _ hi ctr)
theorem posted_loop (h : Live s d i x) (a : A156.Sampling.Answer) :
   Live ((posted s a).setPC 0x1c48) d (i+1) (project 121 a):=by
 refine ⟨rfl,(posted_common h.common a).pc_only _,(posted_cells h a).pc_only _,h.mode,?_,?_,
   h.radix,h.magic⟩
 · change s.getReg .x15 + 1#64=_
   rw [h.next]
   exact word_add (i+1) 1
 · change s.getReg .x18 + s.getReg .x23=_
   rw [h.hdr,h.common.stride,head_increment]
theorem after_move (h : Stable s d) (t : Triple s x) : Done (moved s) d x:=by
 exact ⟨rfl,⟨⟨rfl,rfl,rfl⟩,h.five,h.four,h.low,h.site,h.matchWord,h.stride,h.mask,h.owner,h.digit,
  h.magic,h.spill,h.tree,h.tail4,h.tail5,h.tail6,h.tail7⟩,⟨t.lo,t.mid,t.hi⟩,h.digit⟩
theorem first_more (oracle : Hash) (h : Live s d i x) (hi : i+1<5) :
   let q:=askA d i x
   ∃ t,Walk verifyImage oracle s t [(q,oracle q)] 29 164 1∧Writing s t ∧
      Live t d (i+1) (project 121 (oracle q)):=by
 let a:=oracle (askA d i x)
 have back:=posted_test h (by omega) a
 dsimp only at back
 rw [if_neg hi.ne] at back
 exact ⟨_,(primary_call h (by omega) oracle).trans (.ordinary back),
   fun addr diff out=>posted_writes s a addr diff out,posted_loop h a⟩
theorem first_last (oracle : Hash) (h : Live s d i x) (hi : i+1=5) :
   let q:=askA d i x
   ∃ t,Walk verifyImage oracle s t [(q,oracle q)] 30 165 1∧Writing s t ∧
      Done t d (project 121 (oracle q)):=by
 let a:=oracle (askA d i x)
 have back:=posted_test h (by omega) a
 dsimp only at back
 rw [if_pos hi] at back
 have common:=(posted_common h.common a).pc_only 0x1cbc
 have endpath:=back.trans (last_steps rfl common.fix)
 exact ⟨_,(primary_call h (by omega) oracle).trans (.ordinary endpath),
   fun addr diff out=>posted_writes s a addr diff out,
   after_move common ((posted_cells h a).pc_only _)⟩
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit A156.Trace
theorem iterate_call (h : Hash) (mk : Nat→ Node→ A156.Window.Query)
   (L : MachineState→ Nat→ Node→ Prop) (D : MachineState→ Node→ Prop)
   (steps cost extra : Nat)
   (more : ∀ {s i x},L s i x→ i+1<5→
     let q:=mk i x
     ∃ t,Walk verifyImage h s t [(q,h q)] steps cost 1∧Writing s t ∧
       L t (i+1) (project 121 (h q)))
   (last : ∀ {s i x},L s i x→ i+1=5→
     let q:=mk i x
     ∃ t,Walk verifyImage h s t [(q,h q)] (steps+extra) (cost+extra) 1∧Writing s t ∧
       D t (project 121 (h q)))
   (n i : Nat) (x : Node) (s : MachineState) (hs : L s i x) (len : i+(n+1)=5) :
   let job:=play h (chain mk (n+1) i x)
   ∃ t,Walk verifyImage h s t job.1 (steps*(n+1)+extra) (cost*(n+1)+extra) (n+1) ∧
     Writing s t∧D t job.2:=by
 induction n generalizing i x s with
 | zero =>
   rw [Nat.zero_add,Nat.mul_one,Nat.mul_one,chain,play,chain,play]
   exact last hs len
 | succ n ih =>
   obtain ⟨u,a,b,c⟩:=more hs (by omega)
   obtain ⟨t,e,f,g⟩:=ih _ _ _ c (by omega)
   rw [chain,play]
   refine ⟨t,?_,b.trans f,g⟩
   · have aux (k : Nat) : k * (n+1+1)+extra=k + (k*(n+1)+extra):=by
       rw [Nat.mul_succ k (n+1),Nat.add_comm (k*(n+1)),Nat.add_assoc]
     have path:=a.trans e
     rw [← aux steps,← aux cost,Nat.add_comm 1 (n+1)] at path
     rw [List.singleton_append] at path
     exact path
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
open A156.LinkedDecode A156.CodecMachine A156.Clock.Local.Layer
abbrev Wire (v : Codec.CodecValue) (s : MachineState) :=
 MemWire s (toWireABI v)
abbrev Decoder:=DecodePath Wire
def WithData (v : Codec.CodecValue) (s : MachineState):=Wire v s∧StaticData s
variable {s t : MachineState} {v : Codec.CodecValue}
theorem salt_from_wire (wire : Wire v s) : SaltWords s (BitVec.ofFin v.salt):=by
 constructor
 · rw [wire.salt0]
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
   change v.salt.val % 2^64 % 2^64=(v.salt.val / 2^0) % 2^64
   rw [Nat.mod_mod,Nat.pow_zero,Nat.div_one]
 · rw [wire.salt1]
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
   rfl
theorem wire_keep (wire : Wire v s) (out : Entry.Outside 0xfcc3f0 0xfcc450 s t) :
   Wire v t:=by
 constructor
 · exact (out _ (.inr (by decide))).trans wire.salt0
 · exact (out _ (.inr (by decide))).trans wire.salt1
 · intro k
   rw [out]
   · exact wire.chainLo k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.chainHi k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.chainTop k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.stream k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [Outside.getByte (by decide) (by decide) out]
   · exact wire.matched k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [Outside.getByte (by decide) (by decide) out]
   · exact wire.nonce k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.quotLo k
   · right; rw [word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.quotHi k
   · right; rw [word_toNat (by omega)]; omega
theorem data_keep (p : WithData v s) (out : Entry.Outside 0xfcc3f0 0xfcc450 s t) :
  WithData v t:=⟨wire_keep p.1 out,static_frame p.2 out⟩
theorem decoder_data (d : Decoder) : DecodePath WithData:=by
 intro m pk sig
 obtain ⟨st,n,c,path,pc,sp,decoded⟩:=d m pk sig
 refine ⟨st,n,c,path,pc,sp,?_⟩
 cases hv : Codec.decode sig with
 | none =>
  rw [hv] at decoded
  exact decoded
 | some v =>
  rw [hv] at decoded
  obtain ⟨flag,s0,keep,wire⟩:=decoded
  exact ⟨flag,s0,keep,wire,data_return keygenImage scanImage m pk sig path⟩
theorem verified_of_paths (d : Decoder) (ok : GoodPath WithData) :
  Assembly.VerifySimulation :=
 discharge scan_reads (split_parser (Payload:=WithData)
  (fun _ _ _ cur eq=>data_keep cur (fun a _=>congrFun eq a)) (decoder_data d) ok)
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
open A156.Clock.Local.Layer
attribute [local irreducible] A156.Frozen.verifier Flow.verify
def digestQuery (m : ShrincsGolf.Message) (v : Codec.CodecValue) : Query :=
 Flow.hashMsg (BitVec.ofFin v.salt) m
def afterAccepted (pk : PublicKey) (v : Codec.CodecValue) (h : Hash) (z : BitVec 256) : Reply :=
 let path := Flow.paths Frozen.verifier pk v (Sampling.readDraw z)
   (Flow.joinAt v .top (Flow.carry z).val)
 let out:=play h path
 (out.1,Port.verdict out.2)
def afterReply (pk : PublicKey) (v : Codec.CodecValue) (h : Hash) (z : BitVec 256) : Reply :=
 if Flow.validTop v z then afterAccepted pk v h z else ([],none)
theorem first_reference (h : Hash) (m : ShrincsGolf.Message) (pk : PublicKey)
   (sig : Bytes 2745) (v : Codec.CodecValue) (decoded : Codec.decode sig=some v) :
   let q:=digestQuery m v
   play h (Port.reference (.verify m pk sig)) =
     prepend [(q,h q)] (afterReply pk v h (h q)):=by
 rw [Port.verify_run,Flow.verify,decoded,Flow.check,play]
 dsimp only [afterReply,digestQuery]
 split
 · rfl
 · rw [play]; rfl
def AfterFirst : Prop :=
 ∀ m pk sig v,Codec.decode sig=some v→ ∀ (h : Hash) z,h (digestQuery m v)=z→
  ∀ s,AnswerFrame s m pk sig z→ WithData v s→ Settles h s (afterReply pk v h z)
theorem consume_answer (post : AfterFirst) : GoodPath WithData:=by
 intro m pk sig v hv s pc sp x8 live p h
 let q:=digestQuery m v
 have walk : Walk verifyImage h s (afterDigest s (h q)) [(q,h q)] 104 233 1 :=
  digest_call h pc sp (salt_from_wire p.1) live.message
 have rows:=after_frame x8 live (h q)
 have suffix:=post m pk sig v hv h (h q) rfl _ rows (data_keep p (after_protect s _))
 have pre:=before_walk walk suffix
 obtain ⟨n,agree⟩:=pre
 exact ⟨n,fun f=>(agree f).trans (first_reference h m pk sig v hv).symm⟩
theorem verified (decoder : Decoder) (post : AfterFirst) : Assembly.VerifySimulation :=
 verified_of_paths decoder (consume_answer post)
theorem cost (decoder : Decoder) (post : AfterFirst) :
  (Assembly.candidate scanImage).VerificationCycles 549000 ∧
  (Assembly.candidate scanImage).VerificationCompressionLimit :=
 scan_cost (verified decoder post)
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit A156.Trace
variable {s : MachineState} {d : Draw} {x : Node}
def firstSteps (u : Nat):=if u=0 then 19 else 29+(29*u+1)
def firstCost (u : Nat):=if u=0 then 19 else 29+(164*u+1)
def first (d : Draw) (x : Node):=chain (askA d) (termDigit1 d) (5-termDigit1 d) x
theorem first_execution (h : Hash) (a : Source s d x) :
  let u:=termDigit1 d
  let job:=play h (first d x)
  ∃ t,Walk verifyImage h s t job.1 (firstSteps u) (firstCost u) u ∧
   Writing s t∧Done t d job.2:=by
 dsimp only [first]
 cases he : termDigit1 d with
 | zero =>
  obtain ⟨t,path,out,result⟩:=prepare_zero a he
  rw [chain,play]
  exact ⟨t,.ordinary path,out,result⟩
 | succ n =>
  obtain ⟨r,path,out,start⟩:=prepare_pos a (by omega)
  have bound:=termDigit1_le d
  rw [he] at start bound
  obtain ⟨t,go,w,finish⟩:=iterate_call h (askA d) (fun t=>Live t d) (fun t=>Done t d)
   29 164 1 (first_more h) (first_last h) n _ x r start (by omega)
  refine ⟨t,?_,out.trans w,finish⟩
  simpa only [firstSteps,firstCost,Nat.succ_ne_zero,↓reduceIte,List.nil_append,Nat.zero_add]
   using (Walk.ordinary path).trans go
end A156.VerifyWalk.Terminal
end
