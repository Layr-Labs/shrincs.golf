-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.Traverse
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
theorem stream_small (fixed : Fixed g s e left right) (odd : Bool) :
   (stream odd left right).length≤7183:=by
 cases odd
 · exact fixed.rhs.discovery.cap.trans fixed.rhs.ok.level.2
 · exact fixed.lhs.discovery.cap.trans fixed.lhs.ok.level.2
def stepPC (odd : Bool):=if odd then word 10068 else word 9868
def leavePC (odd : Bool):=if odd then word 10080 else word 9880
shrincs_block b9744:=Complete.run 9744 1
shrincs_block b9864:=Complete.run 9864 1
shrincs_block b9880:=Complete.run 9880 1
shrincs_block b9940:=Complete.run 9940 1
shrincs_block b10064:=Complete.run 10064 1
shrincs_block b10080:=Complete.run 10080 1
theorem gate (pc : s.pc=enterPC odd) (r : Cycle odd g b stage n j lim piv x s)
   (fixed : Fixed g s e left right) (ct : n≤g.cap) :
   ∃ t,Part [] s t 2∧t.getReg .x11=s.getReg .x11 ∧
     t.pc=(if n<g.cap then dataPC odd else word 9620):=by
 have:=fixed.ok.level.2
 cases odd
 · have a := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
     BTip.fieldB (s:=s) (m:=9740) (rs:=.x26) (by unfold placed;decide) rfl pc r.cap
       fixed.ok.lt (by decide) fixed.cap (by omega)
   let u:=Fill.see s 9740 .x10 g.cap
   have d:=part (s:=u) (rs:=[]) (by unfold placed;decide) b9744 rfl (by trivial) rfl rfl rfl rfl
   refine ⟨_,a.trans d,rfl,?_⟩
   change (if !BitVec.ult (s.getReg .x11) (word g.cap) then word 9620 else word 9748)=_
   rw [r.count,compared (by omega) (by omega)]
   rfl
 · have a := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
     BTip.fieldB (s:=s) (m:=9936) (rs:=.x26) (by unfold placed;decide) rfl pc r.cap
       fixed.ok.lt (by decide) fixed.cap (by omega)
   let u:=Fill.see s 9936 .x10 g.cap
   have d:=part (s:=u) (rs:=[]) (by unfold placed;decide) b9940 rfl (by trivial) rfl rfl rfl rfl
   refine ⟨_,a.trans d,rfl,?_⟩
   change (if !BitVec.ult (s.getReg .x11) (word g.cap) then word 9620 else word 9944)=_
   rw [r.count,compared (by omega) (by omega)]
   rfl
theorem at_end (pc : s.pc=tickPC odd) (r : Cycle odd g b stage n j lim piv x s)
   (lo : j<lim) (hi : lim≤67870) :
   ∃ t,Part [] s t 1∧t.getReg .x11=s.getReg .x11 ∧
     t.pc=(if j+1<lim then stepPC odd else word 9620):=by
 have inv : word (lim-1)=word j ↔ lim-1=j:=word_injective (by omega) (by omega)
 have br : (if word (lim-1)==word j then word 9620 else stepPC odd)=
     (if j+1<lim then stepPC odd else word 9620):=by
   simp only [beq_iff_eq,inv]
   split <;> split <;> first | rfl | omega
 cases odd
 · have p := part (rs:=[]) (by unfold placed;decide) b9864
     (show s.pc=word 9864 from pc) (by trivial) rfl rfl rfl rfl
   refine ⟨_,p,rfl,?_⟩
   change (if s.getReg (endReg false)==s.getReg (scanReg false) then word 9620 else stepPC false)=_
   rw [r.end_,r.index,br]
 · have p := part (rs:=[]) (by unfold placed;decide) b10064
     (show s.pc=word 10064 from pc) (by trivial) rfl rfl rfl rfl
   refine ⟨_,p,rfl,?_⟩
   change (if s.getReg (endReg true)==s.getReg (scanReg true) then word 9620 else stepPC true)=_
   rw [r.end_,r.index,br]
theorem escape (pc : s.pc=leavePC odd) :
   ∃ t,Part [] s t 1∧t.getReg .x11=s.getReg .x11∧t.pc=word 9620:=by
 cases odd
 · exact ⟨_,part (by unfold placed;decide) b9880 (show s.pc=word 9880 from pc)
     (by trivial) rfl rfl rfl rfl,rfl,rfl⟩
 · exact ⟨_,part (by unfold placed;decide) b10080 (show s.pc=word 10080 from pc)
     (by trivial) rfl rfl rfl rfl,rfl,rfl⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
theorem half (h : n<197430) :
  (BinOp.w .srl).eval (word n) 1#64=word (n/2):=by
 have part_ : (word n).truncate 32 >>> (1:Nat)=(word (n/2)).setWidth 32:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.truncate_eq_setWidth,
   BitVec.toNat_setWidth,BitVec.toNat_setWidth,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega
 change ((word n).truncate 32 >>> (1:Nat)).signExtend 64=_
 rw [part_,Child.word_small (by omega)]
theorem parity (h : n<197430) :
   (word n &&& 1#64)=word (n%2):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_and,show (1#64).toNat=1 by rfl,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (by omega : n<2^64),Nat.mod_eq_of_lt (by omega : n%2<2^64)]
 exact Nat.and_two_pow_sub_one_eq_mod _ 1
theorem horizon (pos : 0<n) (lim : n<197430) :
   (((if BitVec.ult (word n) 2#64 then 1#64 else 0#64)+0xffffffffffffffff#64)
    &&& (word n+0xffffffffffffffff#64))=word (n-1):=by
 by_cases h : n=1
 · subst n;rfl
 rw [show 2#64=word 2 by rfl,BTip.u_lit (by omega) (by decide),
   decide_eq_false (by omega : ¬ n<2)]
 have eq : word n+0xffffffffffffffff#64=word (n-1):=by
   have p:=word_pred (n-1)
   rw [Nat.sub_add_cancel pos] at p
   exact p
 rw [eq]
 exact BitVec.allOnes_and
theorem len_sum (fixed : Fixed g s e left right) :
  left.2.1.length+right.2.1.length≤14366:=by
 have a : left.2.1.length≤7183:=stream_small fixed true
 have c : right.2.1.length≤7183:=stream_small fixed false
 omega
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
structure Turn (g : Stem) (b stage n : Nat) (left right : Output)
  (s : MachineState) : Prop extends Live g b stage n s where
 x : s.getReg .x10=word left.2.1.length
 y : s.getReg .x12=word right.2.1.length
shrincs_block b9644:=Complete.run 9644 1
shrincs_block b9648:=Complete.run 9648 3
shrincs_block b9628:=Complete.run 9628 3
theorem capacity (pc : s.pc=word 9640) (fr : Frame g b)
   (r : Turn g b stage n left right s) (fixed : Fixed g s e left right) (lim : n≤g.cap) :
   ∃ t,Part [] s t 2∧Turn g b stage n left right t ∧
     t.pc=(if n<g.cap then word 9648 else word 8520):=by
 have:=fixed.ok.level.2
 have p := load_part (rs:=[]) (rd:=.x13) (.inr (by decide)) <|
   BTip.fieldB (s:=s) (m:=9640) (rs:=.x26) (by unfold placed;decide) rfl pc
     r.cap fixed.ok.lt (by decide) fixed.cap (by omega)
 let u:=Fill.see s 9640 .x13 g.cap
 have q:=part (s:=u) (rs:=[]) (by unfold placed;decide) b9644 rfl (by trivial) rfl rfl rfl rfl
 have a:=p.trans q
 refine ⟨_,a,⟨r.toLive.move fr (Guard.same a.same) (a.regs.narrow _) r.count,r.x,r.y⟩,?_⟩
 change (if !BitVec.ult (s.getReg .x11) (word g.cap) then word 8520 else word 9648)=_
 rw [r.count,compared (by omega) (by omega)]
theorem dispatch (pc : s.pc=word 9648) (fr : Frame g b) (r : Turn g b stage n left right s)
   (size : stage<14366) : ∃ t,Part flexible s t 3∧Turn g b stage n left right t ∧
     t.getReg .x21=word (stage/2) ∧
     t.pc=(if stage%2=0 then word 9660 else word 9884):=by
 have p:=part (rs:=flexible) (by unfold placed;decide) b9648 pc (by trivial) rfl rfl rfl rfl
 refine ⟨_,p,⟨r.toLive.move fr (Guard.same p.same) p.regs r.count,r.x,r.y⟩,?_,?_⟩
 · change (BinOp.w .srl).eval (s.getReg .x23) 1#64=_
   rw [r.pos,half (by omega)]
 · change (if (s.getReg .x23 &&& 1#64) != word 0 then word 9884 else word 9660)=_
   rw [r.pos,parity (by omega)]
   simp only [bne_iff_ne,ne_eq,word_injective (m:=stage%2) (n:=0) (by omega) (by decide),ite_not]
theorem next (pc : s.pc=word 9620) (fixed : Fixed g s e left right)
   (r : Live g b stage n s) (size : stage<14366) :
   ∃ t,Steps keygenImage s 5 5 t∧t.mem=s.mem∧Turn g b (stage+1) n left right t ∧
     t.pc=(if stage+1<left.2.1.length+right.2.1.length then word 9640 else word 8520):=by
 have:=len_sum fixed
 have p := BTip.fieldB (s:=s) (m:=9620) (rd:=.x10) (rs:=.x25) (by unfold placed;decide)
   rfl pc r.total fixed.lhs.ok.lt (by decide) fixed.lhs.f (by omega)
 let u:=Fill.see s 9620 .x10 left.2.1.length
 have q:=right_load (s:=u) (g:=g) (mode:=.w) (m:=9624) (rd:=.x12) (j:=9)
   (by unfold placed;decide) rfl rfl r.cursor fixed.rhs.ok (by decide)
   (show cursorField u g.hi.code 9=small right.2.1.length from fixed.rhs.f) (by omega) (.inl rfl)
 let v:=Fill.see u 9624 .x12 right.2.1.length
 have z:=block (s:=v) (by unfold placed;decide) b9628 rfl (by trivial)
 have adv : (BinOp.w .add).eval (s.getReg .x23) 1#64=word (stage+1):=by
   rw [r.pos,next32 (by omega)]
 refine ⟨_,(p.trans q).trans z,rfl,⟨⟨r.toStored.same (t:=b9628.res.toState v) rfl rfl rfl,r.mask,r.store,r.target,adv,r.dest,r.total,
   r.cap,r.off,r.lob,r.count⟩,rfl,rfl⟩,?_⟩
 change (if !BitVec.ult ((BinOp.w .add).eval (s.getReg .x23) 1#64)
   ((BinOp.w .add).eval (word right.2.1.length) (word left.2.1.length))
   then word 8520 else word 9640)=_
 rw [adv,Child.add32 (by omega),Nat.add_comm right.2.1.length,compared (by omega) (by omega)]
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9680:=Complete.run 9680 1
shrincs_block b9688:=Complete.run 9688 6
theorem pivot_even (fr : Frame g b) (pc : s.pc=word 9680) (r : Fixed g s e left right)
   (q : Live g b stage n s) (which : s.getReg .x21=word j) (get : left.2.1[j]?=some y) :
   ∃ t k,Part [.x9] s t 9∧t.pc=word 9716∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg .x10=word k∧t.getReg .x9=0#64∧t.getReg .x12=word j+0xffffffffffffffff#64 ∧
     t.getReg .x21=word j∧rowOf g.lo k∧Rec s (word k) y:=by
 obtain ⟨k,h,tag,rec_⟩:=r.lhs.discovery.data j y get
 have hlt:=id_lt r.lhs.ok h
 have valid:=bound r.lhs.ok r.lhs.deep (lt_of_lt_of_le
   (List.getElem?_eq_some_iff.mp get).1 r.lhs.discovery.cap)
 have ok : accessValid (lengthAddr.eval s) 8=true:=by
   rw [lengthFrame q.sp];exact fr.room.valid (by decide)
 have a := part (rs:=[.x9]) (by unfold placed;decide) b9680 pc
   ok rfl rfl rfl rfl
 let z:=b9680.res.toState s
 have off : z.getReg .x10=cellAt .key g.lo.code 6:=by
   have eq : z.getReg .x10=s.getMem (lengthAddr.eval s):=rfl
   rw [eq,lengthFrame q.sp,q.lob]
 have p := load_part (rs:=[.x9]) (rd:=.x10) (.inr (by decide)) <|
   BTip.fieldB (s:=z) (m:=9684) (rs:=.x10) (by unfold placed;decide) rfl rfl
     off r.lhs.ok.lt (by decide)
     (show cursorField z g.lo.code 6=small g.lo.off from r.lhs.offset) (by omega)
 let u:=Fill.see z 9684 .x10 g.lo.off
 have step:=part (s:=u) (rs:=[.x9]) (by unfold placed;decide) b9688 rfl (by trivial) rfl rfl rfl rfl
 let v:=b9688.res.toState u
 have loc : v.getReg .x10=Complete.ptr false (g.lo.off+j):=by
   have cur:=which
   change s.getReg .x22+(((word g.lo.off+s.getReg .x21) <<< (32:Nat)) >>> (30:Nat))=_
   rw [cur,q.target,BitVec.add_comm]
   exact BTip.channel_index false _ _ valid
 have last := load_part (rs:=[.x9]) (rd:=.x10) (.inr (by decide)) <|
   loadB (s:=v) (m:=9712) (rs:=.x10) (kind:=.wu) (δ:=0#64) (n:=k)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
     (BTip.ptrValid false valid) tag (by omega) (.inr rfl)
 refine ⟨_,k,((a.trans p).trans step).trans last,rfl,rfl,rfl,rfl,?_,which,h,rec_⟩
 change s.getReg .x21+0xffffffffffffffff#64=_
 rw [which]
shrincs_block b9900:=Complete.run 9900 4
theorem pivot_odd (pc : s.pc=word 9896) (r : Fixed g s e left right)
   (q : Live g b stage n s) (which : s.getReg .x21=word j) (get : right.2.1[j]?=some y) :
   ∃ t k,Part [] s t 6∧t.pc=word 9920∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg .x10=word k∧rowOf g.hi k∧Rec s (word k) y:=by
 obtain ⟨k,h,tag,rec_⟩:=r.rhs.discovery.data j y get
 have hlt:=id_lt r.rhs.ok h
 have valid:=bound r.rhs.ok r.rhs.deep (lt_of_lt_of_le
   (List.getElem?_eq_some_iff.mp get).1 r.rhs.discovery.cap)
 have p := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   right_load (s:=s) (g:=g) (mode:=.w) (m:=9896) (j:=6) (by unfold placed;decide)
     rfl pc q.cursor r.rhs.ok (by decide) r.rhs.offset (by omega) (.inl rfl)
 let u:=Fill.see s 9896 .x10 g.hi.off
 have step:=part (s:=u) (rs:=[]) (by unfold placed;decide) b9900 rfl (by trivial) rfl rfl rfl rfl
 let v:=b9900.res.toState u
 have loc : v.getReg .x10=Complete.ptr false (g.hi.off+j):=by
   have cur:=which
   change s.getReg .x22+(((word g.hi.off+s.getReg .x21) <<< (32:Nat)) >>> (30:Nat))=_
   rw [cur,q.target,BitVec.add_comm]
   exact BTip.channel_index false _ _ valid
 have last := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   loadB (s:=v) (m:=9916) (rs:=.x10) (kind:=.wu) (δ:=0#64) (n:=k)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
     (BTip.ptrValid false valid) tag (by omega) (.inr rfl)
 exact ⟨_,k,(p.trans step).trans last,rfl,rfl,rfl,h,rec_⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9716:=Complete.run 9716 6
shrincs_block b9920:=Complete.run 9920 4
theorem start_even (fr : Frame g b) (pc : s.pc=word 9680)
   (fixed : Fixed g s e left right) (r : Live g b stage n s)
   (which : s.getReg .x21=word j) (positive : 0<j) (get : left.2.1[j]?=some x) :
   ∃ t k,Steps keygenImage s 15 15 t∧t.mem=s.mem∧t.pc=enterPC false ∧
     Cycle false g b stage n 0 j k x t:=by
 obtain ⟨u,k,p,go,ct,id,ix,ad,here,own,val⟩:=pivot_even fr pc fixed r which get
 have lim:=id_lt fixed.lhs.ok own
 have bound_:=(List.getElem?_eq_some_iff.mp get).1
 have:=fixed.lhs.discovery.cap
 have:=fixed.lhs.ok.level.2
 have q:=part (rs:=flexible) (by unfold placed;decide) b9716 go (by trivial) rfl rfl rfl rfl
 have same:=q.same.trans p.same
 have saved:=(p.regs.more (show [Reg.x9]⊆flexible by simp [flexible])).trans q.regs
 have loc : u.getReg .x19=word 2107048 :=
   (p.regs _ (by decide) (by decide)).trans r.store
 refine ⟨_,k,p.path.trans q.path,same,rfl,
   ⟨r.move fr (Guard.same same) saved (ct.trans r.count),?_,?_,ix,?_,own,recSame val same⟩⟩
 · change (((if BitVec.ult (u.getReg .x21) 2#64 then 1#64 else 0#64)+0xffffffffffffffff#64)
     &&& u.getReg .x12)=_
   rw [here,ad,horizon positive (by omega)]
 · change (BinOp.w .add).eval (u.getReg .x10) 0#64=_
   rw [id,signed lim]
 · change u.getReg .x19+(u.getReg .x10 <<< (5:Nat))=_
   rw [loc,id,BitVec.add_comm];rfl
theorem start_odd (fr : Frame g b) (pc : s.pc=word 9896)
   (fixed : Fixed g s e left right) (r : Live g b stage n s)
   (which : s.getReg .x21=word j) (get : right.2.1[j]?=some x) :
   ∃ t k,Steps keygenImage s 10 10 t∧t.mem=s.mem∧t.pc=enterPC true ∧
     Cycle true g b stage n 0 (j+1) k x t:=by
 obtain ⟨u,k,p,go,ct,id,own,val⟩:=pivot_odd pc fixed r which get
 have lim:=id_lt fixed.rhs.ok own
 have q:=part (rs:=flexible) (by unfold placed;decide) b9920 go (by trivial) rfl rfl rfl rfl
 have same:=q.same.trans p.same
 have loc : u.getReg .x19=word 2107048 :=
   (p.regs _ (by decide) (by decide)).trans r.store
 refine ⟨_,k,p.path.trans q.path,same,rfl,
   ⟨r.move fr (Guard.same same) ((p.regs.narrow _).trans q.regs) (ct.trans r.count),
    (p.regs .x21 (by decide) (by decide)).trans which,?_,rfl,?_,own,recSame val same⟩⟩
 · change (BinOp.w .add).eval (u.getReg .x10) 0#64=_
   rw [id,signed lim]
 · change u.getReg .x19+(u.getReg .x10 <<< (5:Nat))=_
   rw [loc,id,BitVec.add_comm];rfl
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9660:=Complete.run 9660 1
shrincs_block b9664:=Complete.run 9664 2
shrincs_block b9676:=Complete.run 9676 1
shrincs_block b9884:=Complete.run 9884 1
shrincs_block b9892:=Complete.run 9892 1
theorem even_gate (pc : s.pc=word 9660) (r : Live g b stage n s)
   (fixed : Fixed g s e left right) (size : stage<14366)
   (which : s.getReg .x21=word (stage/2)) (count : s.getReg .x10=word left.2.1.length) :
   ∃ t k,Part [] s t k∧k≤5∧t.getReg .x11=s.getReg .x11 ∧
     t.pc=(if stage/2<left.2.1.length∧0<stage/2∧0<right.2.1.length
       then word 9680 else word 9620):=by
 have:=len_sum fixed
 have p:=part (rs:=[]) (by unfold placed;decide) b9660 pc (by trivial) rfl rfl rfl rfl
 let u:=b9660.res.toState s
 have go : u.pc=if !BitVec.ult (s.getReg .x21) (s.getReg .x10)
     then word 9620 else word 9664:=rfl
 rw [which,count,compared (by omega) (by omega)] at go
 by_cases active : stage/2<left.2.1.length
 · rw [if_pos active] at go
   have q:=part (rs:=[]) (by unfold placed;decide) b9664 go (by trivial) rfl rfl rfl rfl
   let v:=b9664.res.toState u
   have here : v.pc=if BitVec.ult (s.getReg .x23) (word 2) then word 9620 else word 9672:=rfl
   rw [r.pos,BTip.u_lit (by omega) (by decide)] at here
   by_cases nonzero : 0<stage/2
   · simp only [decide_eq_false (by omega : ¬stage<2),Bool.false_eq_true,if_false] at here
     have z := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
       right_load (s:=v) (g:=g) (mode:=.w) (m:=9672) (j:=9) (by unfold placed;decide)
         rfl here r.cursor fixed.rhs.ok (by decide)
         (show cursorField v g.hi.code 9=small right.2.1.length from fixed.rhs.f) (by omega) (.inl rfl)
     let a:=Fill.see v 9672 .x10 right.2.1.length
     have last:=part (s:=a) (rs:=[]) (by unfold placed;decide) b9676 rfl (by trivial) rfl rfl rfl rfl
     refine ⟨_,_,((p.trans q).trans z).trans last,by decide,rfl,?_⟩
     change (if word right.2.1.length==word 0 then word 9620 else word 9680)=_
     simp only [beq_iff_eq,word_injective (m:=right.2.1.length) (n:=0) (by omega) (by decide)]
     split <;> split <;> first | rfl | omega
   · rw [decide_eq_true (by omega : stage<2)] at here
     refine ⟨_,_,p.trans q,by decide,rfl,?_⟩
     rw [if_neg (by omega : ¬(stage/2<left.2.1.length∧0<stage/2∧0<right.2.1.length))]
     exact here
 · rw [if_neg active] at go
   exact ⟨_,_,p,by decide,rfl,by simp only [active,false_and,if_false];exact go⟩
theorem odd_gate (pc : s.pc=word 9884) (r : Live g b stage n s)
   (fixed : Fixed g s e left right) (size : stage<14366)
   (which : s.getReg .x21=word (stage/2)) (count : s.getReg .x12=word right.2.1.length) :
   ∃ t k,Part [] s t k∧k≤3∧t.getReg .x11=s.getReg .x11 ∧
     t.pc=(if stage/2<right.2.1.length∧0<left.2.1.length
       then word 9896 else word 9620):=by
 have:=len_sum fixed
 have p:=part (rs:=[]) (by unfold placed;decide) b9884 pc (by trivial) rfl rfl rfl rfl
 let u:=b9884.res.toState s
 have go : u.pc=if !BitVec.ult (s.getReg .x21) (s.getReg .x12)
     then word 9620 else word 9888:=rfl
 rw [which,count,compared (by omega) (by omega)] at go
 by_cases active : stage/2<right.2.1.length
 · rw [if_pos active] at go
   have z := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
     BTip.fieldB (s:=u) (m:=9888) (rs:=.x25) (by unfold placed;decide)
       rfl go r.total fixed.lhs.ok.lt (by decide)
       (show cursorField u g.lo.code 9=small left.2.1.length from fixed.lhs.f) (by omega)
   let a:=Fill.see u 9888 .x10 left.2.1.length
   have q:=part (s:=a) (rs:=[]) (by unfold placed;decide) b9892 rfl (by trivial) rfl rfl rfl rfl
   refine ⟨_,_,(p.trans z).trans q,by decide,rfl,?_⟩
   change (if word left.2.1.length==word 0 then word 9620 else word 9896)=_
   simp only [beq_iff_eq,word_injective (m:=left.2.1.length) (n:=0) (by omega) (by decide)]
   split <;> split <;> first | rfl | omega
 · rw [if_neg active] at go
   exact ⟨_,_,p,by decide,rfl,by simp only [active,false_and,if_false];exact go⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9872:=Complete.run 9872 2
shrincs_block b10072:=Complete.run 10072 2
theorem increment (pc : s.pc=stepPC odd) (r : Cycle odd g b stage n j lim piv x s)
   (fixed : Fixed g s e left right) (lt : j<(stream odd left right).length) :
   ∃ t,Part [scanReg odd] s t 3∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg (scanReg odd)=word (j+1) ∧
     t.pc=(if j+1<(stream odd left right).length then enterPC odd else leavePC odd):=by
 have:=stream_small fixed odd
 cases odd
 · simp only [stream,Bool.false_eq_true,if_false] at lt this ⊢
   have a := load_part (rs:=[.x9]) (rd:=.x10) (.inr (by decide)) <|
     right_load (s:=s) (g:=g) (mode:=.w) (m:=9868) (j:=9) (by unfold placed;decide)
       rfl pc r.cursor fixed.rhs.ok (by decide) fixed.rhs.f (by omega) (.inl rfl)
   let u:=Fill.see s 9868 .x10 right.2.1.length
   have d := part (s:=u) (rs:=[.x9]) (by unfold placed;decide) b9872 rfl
     (by trivial) rfl rfl rfl rfl
   have adv : (b9872.res.toState u).getReg .x9=word (j+1):=by
     change (BinOp.w .add).eval (s.getReg (scanReg false)) 1#64=_
     rw [r.index,next32 (by omega)]
   refine ⟨_,a.trans d,rfl,adv,?_⟩
   change (if BitVec.ult ((b9872.res.toState u).getReg .x9) (word right.2.1.length)
     then enterPC false else leavePC false)=_
   rw [adv,BTip.u_lit (by omega) (by omega)]
   simp only [decide_eq_true_eq]
 · simp only [stream,if_true] at lt this ⊢
   have a := load_part (rs:=[.x27]) (rd:=.x10) (.inr (by decide)) <|
     BTip.fieldB (s:=s) (m:=10068) (rs:=.x25) (by unfold placed;decide) rfl pc r.total
       fixed.lhs.ok.lt (by decide) fixed.lhs.f (by omega)
   let u:=Fill.see s 10068 .x10 left.2.1.length
   have d := part (s:=u) (rs:=[.x27]) (by unfold placed;decide) b10072 rfl
     (by trivial) rfl rfl rfl rfl
   have adv : (b10072.res.toState u).getReg .x27=word (j+1):=by
     change (BinOp.w .add).eval (s.getReg (scanReg true)) 1#64=_
     rw [r.index,next32 (by omega)]
   refine ⟨_,a.trans d,rfl,adv,?_⟩
   change (if BitVec.ult ((b10072.res.toState u).getReg .x27) (word left.2.1.length)
     then enterPC true else leavePC true)=_
   rw [adv,BTip.u_lit (by omega) (by omega)]
   simp only [decide_eq_true_eq]
theorem carry {k : Nat} (p : Part [] s t k) (ct : t.getReg .x11=s.getReg .x11)
    (fr : Frame g b) (fixed : Fixed g s e left right) (r : Cycle odd g b stage n j lim piv x s) :
    Cycle odd g b stage n j lim piv x t :=
  r.move fr fixed (Guard.same p.same) (p.regs.narrow _) (ct.trans r.count)
    ((p.regs _ (by cases odd <;> decide) (by simp)).trans r.index)
def More (odd : Bool) (g : Stem) (b stage n j lim piv : Nat) (x : Node)
  (s : MachineState) (len : Nat) :=
 if j < min len lim then s.pc=enterPC odd∧Cycle odd g b stage n j lim piv x s
 else s.pc=word 9620∧Live g b stage n s
theorem tick (pc : s.pc=tickPC odd) (r : Cycle odd g b stage n j lim piv x s)
   (fr : Frame g b) (fixed : Fixed g s e left right)
   (lt : j < min (stream odd left right).length lim) (hi : lim≤67870) :
   ∃ t k,Steps keygenImage s k k t∧t.mem=s.mem∧k≤5 ∧
     More odd g b stage n (j+1) lim piv x t (stream odd left right).length:=by
 obtain ⟨u,a,ct,go⟩:=at_end pc r (by omega) hi
 have r₁ := carry a ct fr fixed r
 unfold More
 by_cases more : j+1<lim
 · rw [if_pos more] at go
   obtain ⟨v,d,cnt,ix,here⟩:=increment go r₁ (fixed.same a.same) (by omega)
   have p:=(a.widen _).trans d
   have z:=r.move fr fixed (Guard.same p.same) p.regs (cnt.trans (ct.trans r.count)) ix
   split at here <;> rename_i len
   · simp only [if_pos (by omega : j+1 < min (stream odd left right).length lim)]
     exact ⟨_,_,p.path,p.same,by decide,here,z⟩
   · simp only [if_neg (by omega : ¬ j+1 < min (stream odd left right).length lim)]
     obtain ⟨t,last,live,end_⟩:=escape here
     exact ⟨_,_,p.path.trans last.path,last.same.trans p.same,by decide,end_,
       (carry last live fr (fixed.same p.same) z).toLive⟩
 · simp only [if_neg more] at go
   simp only [if_neg (by omega : ¬ j+1 < min (stream odd left right).length lim)]
   exact ⟨_,_,a.path,a.same,by decide,go,r₁.toLive⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
theorem run_suffix (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (state : More odd g b stage fs.length j lim piv x s (stream odd left right).length)
   (hi : lim≤67870)
   (tail : ((stream odd left right).take lim).drop j=ys) :
   let ks:=(slice g odd x ys).take (g.cap-fs.length)
   ∃ t,Span g b s t h rows old ks (22*ys.length) ∧
     Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
     Live g b stage (fs++ks).length t∧t.pc=word 9620:=by
 induction ys generalizing s old fs j with
 | nil =>
   have zero:=congrArg List.length tail
   rw [List.length_drop,List.length_take,List.length_nil] at zero
   rw [More,if_neg (by omega : ¬ j < min (stream odd left right).length lim)] at state
   simp only [slice,List.filter_nil,List.map_nil,List.take_nil,List.length_nil,Nat.mul_zero,
     collect_nil,List.append_nil]
   exact ⟨_,Span.skip h rows g b s old,ls,state.2,state.1⟩
 | cons y ys ih =>
   obtain ⟨get,rem_,len⟩:=drop_more tail
   rw [List.length_take] at len
   have lt : j < min (stream odd left right).length lim:=by omega
   rw [List.getElem?_take_of_lt (by omega : j<lim)] at get
   rw [More,if_pos lt] at state
   obtain ⟨u,p,ct,go⟩:=gate state.1 state.2 fixed ls.f.cap
   have r:=carry p ct fr fixed state.2
   by_cases room : fs.length<g.cap
   · rw [if_pos room] at go
     obtain ⟨v,w,next,z,here⟩:=one h rows fr go r (fixed.same p.same) (ls.same p.same) room get
     have q:=Span.pre p.path p.same w
     have f:=fixed.move q.delta
     obtain ⟨a,k,d,same,small_,atNext⟩:=tick here z fr f lt hi
     obtain ⟨t,last,out,ctrl,end_⟩:=ih (f.same same) (next.same same) atNext rem_
     have whole:=(q.post d same).join last
     dsimp only
     rw [slice_cons room,List.length_cons,Nat.mul_succ]
     refine ⟨_,whole.weaken (by omega),?_,?_,end_⟩
     · rw [collect_append,←List.append_assoc];exact out
     · rw [←List.append_assoc];exact ctrl
   · rw [if_neg room] at go
     simp only [show g.cap-fs.length=0 by omega,List.take_zero,collect_nil,List.append_nil]
     exact ⟨_,(Span.nil p.path p.same).weaken (by rw [List.length_cons];omega),ls.same p.same,
            r.toLive,go⟩
theorem run_slice (h : Hash) (rows : List Node) (fr : Frame g b)
  (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
  (r : Cycle odd g b stage fs.length 0 lim piv x s) (pc : s.pc=enterPC odd)
  (hi : lim≤67870) (pos : 0<lim) (more : 0<(stream odd left right).length) :
  let ks:=(slice g odd x ((stream odd left right).take lim)).take (g.cap-fs.length)
  ∃ t,Span g b s t h rows old ks (22*(stream odd left right).length) ∧
   Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
   Live g b stage (fs++ks).length t∧t.pc=word 9620:=by
 have init : More odd g b stage fs.length 0 lim piv x s (stream odd left right).length:=by
  rw [More,if_pos (by omega : 0 < min (stream odd left right).length lim)]
  exact ⟨pc,r⟩
 obtain ⟨t,p,next,z,go⟩:=run_suffix h rows fr fixed ls init hi List.drop_zero
 exact ⟨_,p.weaken (by rw [List.length_take];omega),next,z,go⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
def outgoing (g : Stem) (left right : Output) (stage : Nat) :=
 newp (agree g.bits) left.2.1 right.2.1 stage
theorem even_pivot (parity : stage%2=0) (get : left.2.1[stage/2]?=some x) :
  outgoing g left right stage =
   slice g false x ((stream false left right).take (stage/2)):=by
 rw [outgoing,newp,if_pos parity,get,Option.toList_some,List.flatMap_cons,
  List.flatMap_nil,List.append_nil]
 rfl
theorem even_none (parity : stage%2=0) (off : ¬(stage/2<left.2.1.length∧0<stage/2∧0<right.2.1.length)) :
   outgoing g left right stage=[]:=by
 by_cases active : stage/2<left.2.1.length
 · rw [even_pivot parity (List.getElem?_eq_getElem active)]
   by_cases nil : stage/2=0
   · rw [show (stream false left right).take (stage/2)=[] by rw [nil];rfl];rfl
   have eq : stream false left right=[]:=List.length_eq_zero_iff.mp
     (show right.2.1.length=0 by omega)
   rw [eq,List.take_nil];rfl
 · rw [outgoing,newp,if_pos parity,List.getElem?_eq_none (by omega : left.2.1.length ≤ stage/2)]
   rfl
theorem odd_pivot (parity : stage%2≠0) (get : right.2.1[stage/2]?=some x) :
  outgoing g left right stage =
   slice g true x ((stream true left right).take (stage/2+1)):=by
 rw [outgoing,newp,if_neg parity,get,Option.toList_some,List.flatMap_cons,
  List.flatMap_nil,List.append_nil]
 rfl
theorem odd_none (parity : stage%2≠0) (off : ¬(stage/2<right.2.1.length∧0<left.2.1.length)) :
   outgoing g left right stage=[]:=by
 by_cases active : stage/2<right.2.1.length
 · rw [odd_pivot parity (List.getElem?_eq_getElem active)]
   have eq : stream true left right=[]:=List.length_eq_zero_iff.mp
     (show left.2.1.length=0 by omega)
   rw [eq,List.take_nil];rfl
 · rw [outgoing,newp,if_neg parity,List.getElem?_eq_none (by omega : right.2.1.length ≤ stage/2)]
   rfl
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
def visits (x y i : Nat) :=
 if i%2=0 then (if i/2<x then y else 0)
 else if i/2<y then x else 0
def priceAt (x y i : Nat) :=
 40*(x+y-i)+22*((x-(i+1)/2)*y+(y-i/2)*x)
theorem shift (x y i : Nat) :
   (if i<x then y else 0)+(x-(i+1))*y=(x-i)*y:=by
 by_cases lt : i<x
 · rw [if_pos lt,show x-i=x-(i+1)+1 by omega,Nat.succ_mul,Nat.add_comm]
 · rw [if_neg lt,show x-i=0 by omega,show x-(i+1)=0 by omega,Nat.zero_add]
theorem drop_price (x y i : Nat) (available : i<x+y) :
   40+22*visits x y i+priceAt x y (i+1)=priceAt x y i:=by
 unfold priceAt visits
 by_cases parity : i%2=0
 · rw [if_pos parity,show (i+1+1)/2=i/2+1 by omega,show (i+1)/2=i/2 by omega]
   have cost:=shift x y (i/2)
   omega
 · rw [if_neg parity,show (i+1+1)/2=i/2+1 by omega,show (i+1)/2=i/2+1 by omega]
   have cost:=shift y x (i/2)
   omega
theorem price_start (r : Fixed g s e left right) :
   22+priceAt left.2.1.length right.2.1.length 0 ≤ discoveryFee g.lo.cap g.hi.cap:=by
 have a:=r.lhs.discovery.cap
 have b:=r.rhs.discovery.cap
 have c:=Nat.mul_le_mul a b
 unfold priceAt discoveryFee
 rw [show (0+1)/2=0 by decide,Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,
   Nat.mul_comm right.2.1.length,Nat.mul_succ _ g.hi.cap,Nat.mul_succ _ g.lo.cap,Nat.add_mul,Nat.mul_assoc]
 omega
def morePairs (g : Stem) (xs ys : List Node) (i : Nat) : Nat→ List Pair
 | 0=>[]
 | k+1=>newp (agree g.bits) xs ys i ++ morePairs g xs ys (i+1) k
theorem later (g : Stem) (xs ys : List Node) (i k : Nat) :
   disc (agree g.bits) xs ys (i+k) =
     disc (agree g.bits) xs ys i ++ morePairs g xs ys i k:=by
 induction k generalizing i with
 | zero=>rw [Nat.add_zero,morePairs,List.append_nil]
 | succ k ih =>
   rw [show i+(k+1)=i+1+k by omega,ih (i+1),disc,
     morePairs,List.append_assoc]
theorem all_pairs (g : Stem) (xs ys : List Node) :
  morePairs g xs ys 0 (xs.length+ys.length) =
   disc (agree g.bits) xs ys (xs.length+ys.length):=by
 have q:=later g xs ys 0 (xs.length+ys.length)
 rw [Nat.zero_add,disc,List.nil_append] at q
 exact q.symm
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
def phaseFee (left right : Output) (stage : Nat) :=
 20+22*visits left.2.1.length right.2.1.length stage
theorem even_phase (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (r : Live g b stage fs.length s) (pc : s.pc=word 9660) (size : stage<14366)
   (parity : stage%2=0) (which : s.getReg .x21=word (stage/2))
   (count : s.getReg .x10=word left.2.1.length) :
   let ks:=(outgoing g left right stage).take (g.cap-fs.length)
   ∃ t,Span g b s t h rows old ks (phaseFee left right stage) ∧
     Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
     Live g b stage (fs++ks).length t∧t.pc=word 9620:=by
 obtain ⟨u,k,p,fee,ct,go⟩:=even_gate pc r fixed size which count
 have first:=r.move fr (Guard.same p.same) (p.regs.narrow _) (ct.trans r.count)
 by_cases enable : stage/2<left.2.1.length∧0<stage/2∧0<right.2.1.length
 · rw [if_pos enable] at go
   have hit:=List.getElem?_eq_getElem enable.1
   have selected:=(p.regs _ (by decide) (by decide)).trans which
   obtain ⟨v,k',q,mem,here,state⟩ :=
     start_even fr go (fixed.same p.same) first selected enable.2.1 hit
   have same:=mem.trans p.same
   obtain ⟨t,w,next,z,end_⟩:=run_slice h rows fr (fixed.same same) (ls.same same)
     state here (by omega) (by omega) enable.2.2
   dsimp only
   rw [even_pivot parity hit]
   refine ⟨_,(Span.pre (p.path.trans q) same w).weaken ?_,next,z,end_⟩
   rw [phaseFee,visits,if_pos parity,if_pos enable.1]
   change k+15+22*right.2.1.length ≤ _
   omega
 · rw [if_neg enable] at go
   simp only [even_none parity enable,List.take_nil,collect_nil,List.append_nil]
   exact ⟨_,(Span.nil p.path p.same).weaken (by unfold phaseFee;omega),ls.same p.same,first,go⟩
theorem odd_phase (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (r : Live g b stage fs.length s) (pc : s.pc=word 9884) (size : stage<14366)
   (parity : stage%2≠0) (which : s.getReg .x21=word (stage/2))
   (count : s.getReg .x12=word right.2.1.length) :
   let ks:=(outgoing g left right stage).take (g.cap-fs.length)
   ∃ t,Span g b s t h rows old ks (phaseFee left right stage) ∧
     Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
     Live g b stage (fs++ks).length t∧t.pc=word 9620:=by
 obtain ⟨u,k,p,fee,ct,go⟩:=odd_gate pc r fixed size which count
 have first:=r.move fr (Guard.same p.same) (p.regs.narrow _) (ct.trans r.count)
 by_cases enable : stage/2<right.2.1.length∧0<left.2.1.length
 · rw [if_pos enable] at go
   have hit:=List.getElem?_eq_getElem enable.1
   have selected:=(p.regs _ (by decide) (by decide)).trans which
   obtain ⟨v,k',q,mem,here,state⟩ :=
     start_odd fr go (fixed.same p.same) first selected hit
   have same:=mem.trans p.same
   obtain ⟨t,w,next,z,end_⟩:=run_slice h rows fr (fixed.same same) (ls.same same)
     state here (by omega) (by omega) enable.2
   dsimp only
   rw [odd_pivot parity hit]
   refine ⟨_,(Span.pre (p.path.trans q) same w).weaken ?_,next,z,end_⟩
   rw [phaseFee,visits,if_neg parity,if_pos enable.1]
   change k+10+22*left.2.1.length ≤ _
   omega
 · rw [if_neg enable] at go
   simp only [odd_none parity enable,List.take_nil,collect_nil,List.append_nil]
   exact ⟨_,(Span.nil p.path p.same).weaken (by unfold phaseFee;omega),ls.same p.same,first,go⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
theorem phase (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (r : Turn g b stage fs.length left right s) (pc : s.pc=word 9648) (size : stage<14366) :
   let ks:=(outgoing g left right stage).take (g.cap-fs.length)
   ∃ t,Span g b s t h rows old ks (3+phaseFee left right stage) ∧
     Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
     Live g b stage (fs++ks).length t∧t.pc=word 9620:=by
 obtain ⟨u,p,q,ix,go⟩:=dispatch pc fr r size
 by_cases even_ : stage%2=0
 · rw [if_pos even_] at go
   obtain ⟨v,w,z,ct,here⟩ :=
     even_phase h rows fr (fixed.same p.same) (ls.same p.same) q.toLive go size even_ ix q.x
   exact ⟨_,Span.pre p.path p.same w,z,ct,here⟩
 · rw [if_neg even_] at go
   obtain ⟨v,w,z,ct,here⟩ :=
     odd_phase h rows fr (fixed.same p.same) (ls.same p.same) q.toLive go size even_ ix q.y
   exact ⟨_,Span.pre p.path p.same w,z,ct,here⟩
theorem fold (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (r : Turn g b stage fs.length left right s)
   (len : stage+k=left.2.1.length+right.2.1.length)
   (pc : s.pc=if stage<left.2.1.length+right.2.1.length then word 9640 else word 8520) :
   let ks:=(morePairs g left.2.1 right.2.1 stage k).take (g.cap-fs.length)
   ∃ t,Span g b s t h rows old ks (priceAt left.2.1.length right.2.1.length stage) ∧
     Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
     Stored g b t∧t.pc=word 8520:=by
 induction k generalizing stage s fs old with
 | zero =>
   have stop : ¬stage<left.2.1.length+right.2.1.length:=by omega
   rw [if_neg stop] at pc
   simp only [morePairs,List.take_nil,List.append_nil,collect_nil]
   exact ⟨_,(Span.skip h rows g b s old).weaken (Nat.zero_le _),ls,r.toStored,pc⟩
 | succ k ih =>
   have lt : stage<left.2.1.length+right.2.1.length:=by omega
   have size:=lt.trans_le (len_sum fixed)
   have price:=drop_price _ _ _ lt
   rw [if_pos lt] at pc
   obtain ⟨u,p,ctrl,go⟩:=capacity pc fr r fixed ls.f.cap
   by_cases room : fs.length<g.cap
   · rw [if_pos room] at go
     obtain ⟨v,q,info,r',here⟩ :=
       phase h rows fr (fixed.same p.same) (ls.same p.same) ctrl go size
     have first:=Span.pre p.path p.same q
     have f:=fixed.move first.delta
     obtain ⟨a,z,same,tick,step⟩ := next here f r' size
     obtain ⟨t,last,out,keep,exit⟩ :=
       ih (f.same same) (info.same same) tick (by omega) step
     have whole:=(first.post z same).join last
     dsimp only
     rw [morePairs,join_keys]
     refine ⟨_,whole.weaken ?_,?_,keep,exit⟩
     · unfold phaseFee;omega
     · dsimp only
       rw [collect_append,←List.append_assoc]
       exact out
   · rw [if_neg room] at go
     simp only [show g.cap-fs.length=0 by omega,List.take_zero,List.append_nil,collect_nil]
     exact ⟨_,(Span.nil p.path p.same).weaken (by omega),ls.same p.same,ctrl.toStored,go⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
def idxAddr : Addr:=⟨some (.reg .x2),word 8⟩
def lhsAddr : Addr:=⟨some (.reg .x2),word 16⟩
theorem idx_frame (sp : s.getReg .x2=word b) : idxAddr.eval s=frameAt b 1:=by
 change s.getReg .x2+word 8=word (b+8)
 rw [sp,word,word,word,BitVec.ofNat_add]
theorem lhs_frame (sp : s.getReg .x2=word b) : lhsAddr.eval s=frameAt b 2:=by
 change s.getReg .x2+word 16=word (b+16)
 rw [sp,word,word,word,BitVec.ofNat_add]
theorem addr_val (i j : Nat) :
  word (44*i)+(cursorBase .key+word (4*j))=cellAt .key i j:=by
 rw [←BitVec.add_assoc,BitVec.add_comm (word (44*i))]
 exact Child.field i j
shrincs_block b9532:=Complete.run 9532 16
shrincs_block b9600:=Complete.run 9600 5
theorem initialise (r : Traverse.Ready g b left.2.1.length right.2.1.length s)
   (pc : s.pc=word 9532) (fr : Frame g b) (fixed : Fixed g s e left right)
   (ls : Lists g s old [] []) :
   ∃ t,Steps keygenImage s 22 22 t∧Scratch b s t ∧
     Turn g b 0 0 left right t∧t.pc=word 9640:=by
 have a4 : accessValid (offAddr.eval s) 8=true:=by
   rw [offFrame r.sp];exact fr.room.valid (by decide)
 have a5 : accessValid (lengthAddr.eval s) 8=true:=by
   rw [lengthFrame r.sp];exact fr.room.valid (by decide)
 have a2 : accessValid (lhsAddr.eval s) 8=true:=by
   rw [lhs_frame r.sp];exact fr.room.valid (by decide)
 have a1 : accessValid (idxAddr.eval s) 8=true:=by
   rw [idx_frame r.sp];exact fr.room.valid (by decide)
 have p:=block (by unfold placed;decide) b9532 pc ⟨a4,a5,a2,a1⟩
 let u:=b9532.res.toState s
 have save:=saves (i:=4) (j:=5) (op:=b9532.res) fr r.sp (by decide) (by decide) (by decide) rfl
 have stay:=saved_base save r.toStored rfl rfl
 have a : s.getMem (idxAddr.eval s)=word (44*g.code):=by rw [idx_frame r.sp,r.addr]
 have z : s.getMem (lhsAddr.eval s)=word (44*g.lo.code):=by rw [lhs_frame r.sp,r.link]
 have c : u.getReg .x24=cellAt .key g.code 9:=by
   change s.getReg .x8+s.getMem (idxAddr.eval s)+36#64=_
   rw [r.table,a]
   exact Child.field _ 9
 have lst:=save.private_.lists fr ls
 have q:=BTip.fieldB (s:=u) (rd:=.x11) (rs:=.x24) (m:=9596) (n:=0)
   (by unfold placed;decide) rfl rfl c fixed.ok.lt (by decide) lst.count (by decide)
 let v:=Fill.see u 9596 .x11 0
 let t:=b9600.res.toState v
 have last:=block (s:=v) (by unfold placed;decide) b9600 rfl (by trivial)
 have prev : Stored g b t:=stay.same rfl rfl rfl
 refine ⟨t,(p.trans q).trans last,save.private_,
   ⟨⟨prev,?_,rfl,rfl,rfl,c,?_,?_,?_,?_,rfl⟩,r.x,r.y⟩,rfl⟩
 · change s.getMem (idxAddr.eval s)+8424820#64=_
   rw [a];exact addr_val _ 3
 · change s.getReg .x20+36#64=_
   rw [r.cursor];exact Child.field _ 9
 · change s.getMem (idxAddr.eval s)+8424824#64=_
   rw [a];exact addr_val _ 4
 · change u.getMem (frameAt b 4)=_
   rw [save.first]
   change s.getMem (idxAddr.eval s)+8424832#64=_
   rw [a];exact addr_val _ 6
 · change u.getMem (frameAt b 5)=_
   rw [save.second]
   change s.getMem (lhsAddr.eval s)+8424832#64=_
   rw [z];exact addr_val _ 6
end A156.KG.Discover
end
