-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.LeafGroup
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 22000
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
structure Produced (z : Site) (i n : Nat) (h : Hash) (s t : MachineState) (a : Log)
  (q c b : Nat) : Prop where
 run : Walk z.image h s t a q c b
 keep : RegsPreserved (finalRegs z) s t
 mem : Shield z i n s t
def cost (z : Site):=239564 + extra z + more z
variable {z : Site} {s t u : MachineState} {g v i j n m q c b f d k : Nat} {h : Hash} {a l : Log}
theorem Produced.trans (p : Produced z i n h s t a q c b)
  (r : Produced z (i+n) m h t u l f d k) :
  Produced z i (n+m) h s u (a++l) (q+f) (c+d) (b+k) :=
 ⟨p.run.trans r.run,fun x hx=>(r.keep x hx).trans (p.keep x hx),p.mem.trans r.mem⟩
theorem Produced.pre (p : Produced z i n h t u a q c b) (r : Steps z.image s f d t)
  (keep : RegsPreserved (finalRegs z) s t) (mem : ∀ x,safe z x→ t.getMem x=s.getMem x) :
  Produced z i n h s u a (f+q) (d+c) b:=by
 have run:=(Walk.ordinary r).trans p.run
 rw [Nat.zero_add] at run
 exact ⟨run,fun x hx=>(p.keep x hx).trans (keep x hx),
  fun x hx ex=>(p.mem x hx ex).trans (mem x hx)⟩
theorem advance (a : Ready z s g v j) (hj : j<4) (h : Hash) :
  let r:=play h (topLeaf v (4*g+j))
  ∃ t q c,Produced z (4*g+j) 1 h s t r.1 q c 926∧c ≤ cost z ∧
   Ready z t g v (j+1)∧loadAt t (rowAt z (4*g+j))=splitNode r.2:=by
 obtain ⟨r,k,m,p⟩:=setup a hj
 obtain ⟨t,q,c,w,cap,pc,count,keep,out⟩ :=
  full_leaf p.base p.start p.rid p.target p.counter h
 obtain ⟨sh,pins,high⟩:=from_leaf p.base.lfBound out
 have ready:=p.kept.lift keep pins high
 have e : (4*g+j)%4=j:=by omega
 rw [e] at pc count
 have c0:=Produced.pre ⟨w,keep,sh⟩ r k m
 exact ⟨_,_,_,c0,by unfold cost;omega,⟨ready,pc,count⟩,out.wrote⟩
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] topLeaf
def leaves (g v j : Nat):=topLeaf v (4*g+j)
def groupCost (z : Site):=11 + cost z * 4
variable {z : Site} {s t u : MachineState} {g v i j n : Nat}
theorem chain (a : Ready z s g v j) (hj : j+n≤4) (h : Hash) :
   let r:=play h (series (leaves g v) n j)
   ∃ t q c,Produced z (4*g+j) n h s t r.1 q c (926*n)∧c ≤ cost z*n ∧
     Ready z t g v (j+n)∧ResultRows z t (4*g+j) n r.2:=by
 induction n generalizing s j with
 | zero =>
   exact ⟨s,0,0,⟨.ordinary (.refl _),.refl _ _,.refl _ _ _ _⟩,by simp,a,
     ⟨rfl,fun _ h=>(Nat.not_lt_zero _ h).elim⟩⟩
 | succ n ih =>
   obtain ⟨u,q,c,w,cap,ready,row⟩:=advance a (by omega) h
   obtain ⟨t,p,d,rest,cap2,finish,rows⟩:=ih ready (by omega)
   have bound:=a.bound
   have e : 4*g+(j+1)=4*g+j+1:=by omega
   rw [e] at rest rows
   have run:=w.trans rest
   rw [Nat.add_comm 1,Nat.add_comm 926,← Nat.mul_succ] at run
   rw [show j+1+n=j+(n+1) by omega] at finish
   rw [series_cons]
   exact ⟨_,_,_,run,by rw [Nat.mul_succ];omega,finish,rows.add rest.mem row (by omega)⟩
theorem full_group (a : AtGroup z s g v) (h : Hash) :
  let r:=play h (series (leaves g v) 4 0)
  ∃ t q c,Produced z (4*g) 4 h s t r.1 q c 3704∧c ≤ groupCost z ∧
   t.pc=z.addr 4304∧t.getMem (cell z 64)=BitVec.ofNat 64 g ∧
   Core z t∧ResultRows z t (4*g) 4 r.2:=by
 obtain ⟨r,k,m,ready⟩:=preamble a
 obtain ⟨t,q,c,w,cap,last,rows⟩:=chain ready (show 0+4≤4 by decide) h
 exact ⟨_,_,_,w.pre r k m,Nat.add_le_add_left cap 11,last.pc,last.group,last.toCore,rows⟩
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
def edge (z : Site) (i : Nat):=if i=103 then point z 6236 else z.addr 4324
structure Current (z : Site) (s : MachineState) (g : Nat) : Prop extends Core z s where
 pc : s.pc=edge z g
 index : s.getReg .x7=BitVec.ofNat 64 g
 nine : s.getReg .x18=9
shrincs_block key4304:=fixedEval .key (old .key 4304) 5
shrincs_block scn4304:=fixedEval .scan (old .scan 4304) 5
def res4304 : Site→ Result
 | .key=>key4304.res
 | .scan=>scn4304.res
def st4304 (z : Site) (s : MachineState):=(res4304 z).toState s
theorem block4304 (z : Site) :
   Verified z (old z 4304) 5 (res4304 z) (finalRegs z) 0 0:=by
 cases z
 · exact ⟨key4304,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4304,by decide,by decide,by decide,rfl,rfl,rfl⟩
variable {z : Site} {s t u : MachineState} {g v i j n : Nat}
theorem increment (a : Core z s) (pc : s.pc=z.addr 4304)
   (saved : s.getMem (cell z 64)=BitVec.ofNat 64 g) (hg : g < 103) :
   let t:=st4304 z s
   Steps z.image s 5 5 t∧RegsPreserved (finalRegs z) s t ∧
     (∀ x,t.getMem x=s.getMem x)∧Current z t (g+1):=by
 let t:=st4304 z s
 have loc : Here z (old z 4304) s:=by cases z <;> exact pc
 have q:=(block4304 z).run loc a.ptr (by cases z <;> trivial)
 have r := q.1.adjust (show (res4304 z).steps=5 by cases z <;> rfl)
   (show (res4304 z).cycles=5 by cases z <;> rfl)
 have inc : t.getReg .x7=s.getMem (cell z 64) + 1:=by cases z <;> rfl
 have atPC : t.pc=if t.getReg .x7 == 103 then point z 6236 else z.addr 4324:=by
   cases z <;> simp only [t,st4304,res4304,Result.toState_pc,Result.toState_getReg] <;> rfl
 rw [saved,show (1:Word)=BitVec.ofNat 64 1 by rfl,← BitVec.ofNat_add] at inc
 have iff0 : (BitVec.ofNat 64 (g+1) == 103)=true ↔ g+1=103:=by
   rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (103:Word).toNat=103 by rfl,
     Nat.mod_eq_of_lt (by omega)]
 rw [inc,if_congr iff0 rfl rfl] at atPC
 exact ⟨r.run,r.keep,by cases z <;> exact fun _ => rfl,⟨shield_regs r.keep a (by cases z <;> rfl),
   atPC,inc,by cases z <;> rfl⟩⟩
theorem group_next (a : AtGroup z s g v) (h : Hash) :
  let r:=play h (series (leaves g v) 4 0)
  ∃ t q c,Produced z (4*g) 4 h s t r.1 q c 3704∧c ≤ groupCost z + 5 ∧
   Current z t (g+1)∧ResultRows z t (4*g) 4 r.2:=by
 obtain ⟨u,n,c,w,cap,pc,k,b,rows⟩:=full_group a h
 obtain ⟨step,keep,mem,last⟩:=increment b pc k a.bound
 have p:=w.run.trans (.ordinary step)
 rw [List.append_nil] at p
 refine ⟨_,_,_,⟨p,fun x hx=>(keep x hx).trans (w.keep x hx),
  fun x hx ex=>(mem x).trans (w.mem x hx ex)⟩,by omega,last,rows.1,?_⟩
 intro i hi
 rw [loadAt,mem,mem,mem]
 exact rows.2 i hi
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
structure Feed (z : Site) (s : MachineState) (g : Nat) : Prop extends Core z s where
 pc : s.pc=z.addr 4692
 index : s.getReg .x7=BitVec.ofNat 64 g
 nine : s.getReg .x18=9
 bound : g < 103
def fromWords (z : Site):=201567 + (groupCost z + 5)
variable {z : Site} {s t u : MachineState} {g v i j n : Nat}
theorem layouts (z : Site) : Space (rowBank z) (bank z):=by
 cases z <;> exact ⟨by decide,by decide,by decide,by decide⟩
theorem slots_free (z : Site) (x : Word) (ok : safe z x) :
  Away x (rowBank z) 20∧Away x (bank z) 27:=by
 have a : ∀ k : Fin 20,¬safe z (slot (rowBank z) k.val):=by
  unfold safe clear
  cases z <;> decide +kernel
 have b : ∀ k : Fin 27,¬safe z (slot (bank z) k.val):=by
  unfold safe clear
  cases z <;> decide +kernel
 exact ⟨fun k hk he=>a ⟨k,hk⟩ (he ▸ ok),fun k hk he=>b ⟨k,hk⟩ (he ▸ ok)⟩
theorem destination_saved (same : ∀ x,safe z x→ t.getMem x=s.getMem x) :
   destination z t=destination z s:=by
 cases z
 · exact same _ (Or.inr rfl)
 · have ok : safe .scan global := by unfold safe clear;decide
   exact congrArg₂ (·+·) (same _ ok) (same _ (Or.inr rfl))
theorem into_group (a : Feed z s g) (loc : z.pc 4936 t) (kept : RegsPreserved z.coeff s t)
  (out : Outside (rowBank z) (bank z) s t) (dg : ∀ i < 9,digit t (bank z) i=limbOf v i) :
  AtGroup z t g v∧RegsPreserved (finalRegs z) s t ∧
   (∀ x,safe z x→ t.getMem x=s.getMem x):=by
 have stable : RegsPreserved (finalRegs z) s t :=
  kept.mono (by intro r;cases z <;> cases r <;> decide)
 have mem : ∀ x,safe z x→ t.getMem x=s.getMem x :=
  fun x h=>out _ (slots_free z x h).1 (slots_free z x h).2
 exact ⟨⟨shield_regs stable a.toCore (destination_saved mem),loc,
  (kept _ (by cases z <;> decide)).trans a.index,a.bound,dg⟩,stable,mem⟩
theorem from_words (a : Feed z s g) (answers : read s (rowBank z) 20=v) (h : Hash) :
  let r:=play h (series (leaves g v) 4 0)
  ∃ t q c,Produced z (4*g) 4 h s t r.1 q c 3704∧c ≤ fromWords z ∧
   Current z t (g+1)∧ResultRows z t (4*g) 4 r.2:=by
 have par : Params z s (rowBank z) (bank z) :=
  ⟨⟨a.rows,a.const.modulus,a.const.unit⟩,a.dst,a.pitch,a.nine⟩
 obtain ⟨u,n,lim,run,pc,keep,out,dg⟩:=digits a.pc par (layouts z)
 rw [answers] at dg
 obtain ⟨e,k,m⟩:=into_group (v:=v) a pc keep out dg
 obtain ⟨t,q,c,w,cap,last,rows⟩:=group_next e h
 exact ⟨_,_,_,w.pre run k m,Nat.add_le_add lim cap,last,rows⟩
theorem limits : fromWords .key=1159839∧fromWords .scan=1159859:=by decide
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix A156.KeyBytes
theorem read_head (s : MachineState) (bs : List (BitVec 8)) (n : bs.length=80) :
   (s.writeBytesAsWords sp bs).getMem sp=bytesToWordLE (bs.take 8):=by
 cases bs with
 | nil=>contradiction
 | cons b bs =>
   rw [MachineState.writeBytesAsWords]
   rw [getMem_writeBytesAsWords_ne]
   · exact MachineState.getMem_setMem_eq
   intro k hk he
   have h:=congrArg BitVec.toNat he
   rw [List.length_drop,n] at hk
   rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (sp+8).toNat=16777144 by rfl,
     show sp.toNat=16777136 by rfl] at h
   omega
theorem loaded_magic (sk : SecretKey) : (A156.KeyPrefix.start sk).getMem sp=magic:=by
 simp only [A156.KeyPrefix.start,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,
   MachineState.getMem_setReg]
 change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage))
   keygenImage.data).writeBytesAsWords 0 (bytes sk)).getMem sp=_
 have at0 : BitVec.ofNat 64 (dataBase keygenImage)=sp:=by
   rw [dataBase,data_size]
   rfl
 rw [at0,getMem_writeBytesAsWords_ne,read_head _ _ data_size]
 · unfold keygenImage
   rfl
 intro k hk e
 have a : (bytes sk).length=32:=by simp [ShrincsGolf.bytes]
 have h:=congrArg BitVec.toNat e
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (0:Word).toNat=0 by rfl,show sp.toNat=16777136 by rfl] at h
 omega
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
theorem saved_base (s : MachineState) : (prf0.res.toState s).getMem 16775832=2097160 :=
 rfl
theorem initial_destination (h : Hash) (sk : SecretKey) :
  destination .key (done4 h sk)=imageBase .key :=
 (keep4 h sk 16775832 (by unfold Protected;decide)).trans (saved_base (A156.KeyPrefix.start sk))
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
def starts (s : MachineState) (a b c d e : BitVec 256) :=
 let t:=writeHash (prf0.res.toState s) a
 let t:=writeHash (prf1.res.toState t) b
 let t:=writeHash (prf2.res.toState t) c
 let t:=writeHash (prf3.res.toState t) d
 writeHash (prf4.res.toState t) e
variable (s : MachineState) (a b c d e : BitVec 256)
theorem simple_inputs (magic_word : s.getMem sp=magic)
  (base : destination .key (starts s a b c d e)=imageBase .key) :
  Feed .key (starts s a b c d e) 0:=by
 have highEq : H (starts s a b c d e)=high:=by
  have raw : (starts s a b c d e).getReg .x16=0x3800000000000000:=rfl
  rw [H,raw]
  rfl
 exact ⟨⟨rfl,rfl,rfl,rfl,magic_word,rfl,rfl,rfl,⟨rfl,highEq,rfl⟩,rfl,base⟩,
  rfl,rfl,rfl,by decide⟩
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
theorem initial_feed (h : Hash) (sk : SecretKey) : Feed .key (done4 h sk) 0 :=
 simple_inputs (A156.KeyPrefix.start sk) (h (A156.KeyPrefix.request sk 0))
  (h (A156.KeyPrefix.request sk 1)) (h (A156.KeyPrefix.request sk 2))
  (h (A156.KeyPrefix.request sk 3)) (h (A156.KeyPrefix.request sk 4))
  (loaded_magic sk) (initial_destination h sk)
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
attribute [local irreducible] done4 firstFive play topLeaf
def firstValues (h : Hash) (sk : SecretKey):=Flow.joinRaw (play h (firstFive sk)).2
def firstRows (h : Hash) (sk : SecretKey):=series (leaves 0 (firstValues h sk)) 4 0
theorem first_from_coeffs (h : Hash) (sk : SecretKey) (s : MachineState) (m : Nat)
  (first : First h sk s m) :
  let r:=play h (firstRows h sk)
  ∃ t q c,Produced .key 0 4 h s t r.1 q c 3704∧c ≤ 958272 ∧
   Current .key t 1∧ResultRows .key t 0 4 r.2 ∧
   (∀ x,safe .key x→ s.getMem x=(done4 h sk).getMem x):=by
 obtain ⟨e,_,mem⟩:=into_group (v:=firstValues h sk) (initial_feed h sk)
  first.pc first.stable first.outside first.values
 obtain ⟨t,n,c,w,l,k,rows⟩:=group_next e h
 exact ⟨_,_,_,w,l,k,rows,mem⟩
end A156.KG.Group
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
def tag (g j : Nat):=BitVec.ofNat 64 (hdr 1 0 3 g j 0 0)
def ask (sk : SecretKey) (g j : Nat):=groupKey (seedOf sk) 3 0 g j
def raw (sk : SecretKey) (g j : Nat):=(seedOf sk ++ (0#64 ++ tag g j)).setWidth 512
def payloadOK (z : Site) (s : MachineState) (sk : SecretKey) : Prop :=
 ∀ i < 8,i ≠ 0→ s.getMem (slot (srcBuf z) i)=keyWord sk 0 i
theorem tag_low (g : Nat) (hg : g < 103) :
  fld g 16 ||| (12289 : Word)=tag g 0:=by
 rw [show (12289:Word)=BitVec.ofNat 64 12289 by rfl,join_at _ _ _ (by decide),tag]
 apply congrArg (BitVec.ofNat 64)
 unfold hdr
 omega
theorem tag_high (g j : Nat) (hg : g < 103) (hj : j < 5) :
  fld g 16 ||| header j=tag g j:=by
 have orig : header j=fld j 28 ||| BitVec.ofNat 64 12289:=by
  rw [join_at _ _ _ (by decide),header]
  apply congrArg (BitVec.ofNat 64)
  unfold hdr
  omega
 rw [orig,← BitVec.or_assoc,BitVec.or_comm (fld g 16),BitVec.or_assoc,
  join_at g _ _ (by decide),join_at _ _ _ (by omega),tag]
 apply congrArg (BitVec.ofNat 64)
 unfold hdr
 omega
theorem as_query (sk : SecretKey) (g j : Nat) : ask sk g j=asQuery (raw sk g j):=by
 have hh : hdr 1 0 3 g j 0 0 < 2^64:=by unfold hdr;omega
 have h0 : hdr 1 0 3 g j 0 0 + 0%2^64*2^64=hdr 1 0 3 g j 0 0:=by simp
 exact (congrArg (fun a=>Flow.one (a + (seedOf sk).toNat*2^128)) h0).trans
  (congrArg asQuery (pack _ _ hh))
theorem raw_zero (sk : SecretKey) (g j : Nat) :
  (raw sk g j).extractLsb' 0 64 = tag g j := by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 simp only [raw,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append,
  Nat.zero_add,hi,show i<512 by omega,show i<128 by omega,decide_true,Bool.true_and,if_true]
theorem assembled {z : Site} {s : MachineState} {sk : SecretKey} {g j : Nat}
    (source : s.getReg .x10=srcBuf z) (len : s.getReg .x11=64)
    (head : s.getMem (srcBuf z)=tag g j) (payload : payloadOK z s sk) :
    hashInput s=ask sk g j:=by
  rw [hashInput,source,len,as_query]
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine aligned_read s (srcBuf z) 8 _ (by cases z <;> decide) (by cases z <;> decide) ?_
  intro i hi
  by_cases h : i=0
  · subst i
    rw [show srcBuf z + BitVec.ofNat 64 (8*0)=srcBuf z by cases z <;> decide]
    exact head.trans (raw_zero sk g j).symm
  · exact (payload i hi h).trans ((key_extract sk 0 i hi).symm.trans
      (high_bits (seedOf sk) (header 0) (tag g j) i h))
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
def sourceCell (z : Site) (j : Nat):=cell z (56-8*j)
def finalCell (z : Site) (j : Nat):=slot (rowBank z) (4*j)
structure Seeded (z : Site) (s : MachineState) (sk : SecretKey) : Prop where
 root : s.getMem (cell z 56)=0
 low : s.getMem 16 = sk.extractLsb' 128 64
 high : s.getMem 24 = sk.extractLsb' 192 64
 heads : ∀ j,0 < j→ j < 5→ s.getMem (sourceCell z j)=header j
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g i j n m : Nat}
theorem slot_clear (z : Site) (k : Nat) (hk : k ≤ 56) :
  safe z (cell z k)∧15704880 ≤ (cell z k).toNat:=by
 have h : ∀ i : Fin 57,safe z (cell z i.val)∧15704880 ≤ (cell z i.val).toNat:=by
  unfold safe clear
  cases z <;> decide +kernel
 exact h ⟨k,Nat.lt_succ_of_le hk⟩
theorem Seeded.kept (e : Seeded z s sk) (a : Shield z i n s t) (h : i+n≤412) : Seeded z t sk:=by
 have same (k : Nat) (hk : k ≤ 56) : t.getMem (cell z k)=s.getMem (cell z k):=by
   have p:=slot_clear z k hk
   exact a _ p.1 (Or.inr (by have ok:=base_below z;omega))
 have low := a 16 (by unfold safe clear;cases z <;> decide)
   (Or.inl (by cases z <;> exact lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)))
 have high := a 24 (by unfold safe clear;cases z <;> decide)
   (Or.inl (by cases z <;> exact lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)))
 exact ⟨(same 56 (by decide)).trans e.root,low.trans e.low,high.trans e.high,
   fun j a b=>(same (56-8*j) (by omega)).trans (e.heads j a b)⟩
theorem Seeded.saved (e : Seeded z s sk) (a : ∀ x,safe z x→ t.getMem x=s.getMem x) :
  Seeded z t sk :=
 e.kept (i:=0) (n:=0) (fun x h _=>a x h) (by decide)
theorem root_kept (s : MachineState) :
  (prf0.res.toState s).getMem (cell .key 56)=0 ∧
  (prf0.res.toState s).getMem 16=s.getMem 16 ∧
  (prf0.res.toState s).getMem 24=s.getMem 24:=⟨rfl,rfl,rfl⟩
theorem raw_seed (sk : SecretKey) : Seeded .key (fstState sk) sk:=by
 let s:=A156.KeyPrefix.start sk
 have a:=root_kept s
 refine ⟨a.1,a.2.1.trans (start_word sk 2 (by decide)),a.2.2.trans (start_word sk 3 (by decide)),?_⟩
 intro j p q
 rcases (show j=1∨j=2∨j=3∨j=4 by omega) with rfl|rfl|rfl|rfl
 · exact spill1 s
 · exact spill2 s
 · exact spill3 s
 · exact spill4 s
theorem first_seed (h : Hash) (sk : SecretKey) : Seeded .key (done4 h sk) sk:=by
 apply (raw_seed sk).saved
 intro x hx
 apply keep4 h sk
 rcases hx with e | rfl
 · change x.toNat < 16775760+64∨16775760+1048 ≤ x.toNat at e
   unfold Protected
   omega
 · unfold Protected
   decide
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
def io : List Reg:=[.x5,.x10,.x11,.x12,.x13,.x14]
structure Anchor (z : Site) (s : MachineState) (g : Nat) (sk : SecretKey) :
  Prop extends Core z s where
 index : s.getReg .x7=BitVec.ofNat 64 g
 nine : s.getReg .x18=9
 bound : g < 103
 seed : Seeded z s sk
def Held (z : Site) (s t : MachineState) :=
 ∀ x,safe z x→ t.getMem x=s.getMem x
structure Trip (z : Site) (h : Hash) (s t : MachineState) (l : Log) (n c b : Nat) : Prop where
 run : Walk z.image h s t l n c b
 keep : RegsPreserved io s t
 mem : Held z s t
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g i j n m c d b k lo hi : Nat}
  {h : Hash} {l l' : Log} {x : Word}
theorem io_ok (z : Site) (r : Reg) : r ∈ io→ r ∈ finalRegs z:=by
 cases z <;> cases r <;> decide
theorem Anchor.kept (a : Anchor z s g sk) (reg : RegsPreserved io s t) (mem : Held z s t) :
  Anchor z t g sk :=
 ⟨shield_regs (reg.mono (io_ok z)) a.toCore (destination_saved mem),
  (reg _ (by decide)).trans a.index,(reg _ (by decide)).trans a.nine,
  a.bound,a.seed.saved mem⟩
theorem Anchor.finish (a : Anchor z s g sk) (pc : t.pc=z.addr 4692)
  (q : Trip z h s t l n c b) : Feed z t g:=by
 have r:=a.kept q.keep q.mem
 exact ⟨r.toCore,pc,r.index,r.nine,r.bound⟩
theorem Trip.trans (p : Trip z h s t l n c b) (q : Trip z h t u l' m d k) :
  Trip z h s u (l++l') (n+m) (c+d) (b+k) :=
 ⟨p.run.trans q.run,fun x hx=>(q.keep x hx).trans (p.keep x hx),
  fun x hx=>(q.mem x hx).trans (p.mem x hx)⟩
theorem Trip.mute (r : Chain.Segment z io lo hi s t n c)
  (ok : 360 ≤ lo) (ok' : hi ≤ 1048) : Trip z h s t [] n c 0 := by
 refine ⟨.ordinary r.run,r.keep,?_⟩
 intro x hx
 apply r.mem
 have b:=(safe_outer z x hx).2
 unfold clear at b ⊢
 omega
theorem bank_unmodified (r : Preserves z 920 928 s t) {ys : List Answer}
    (len : ys.length ≤ 5) (old : AnswerBank (rowBank z) s ys) :
    AnswerBank (rowBank z) t ys:=by
  apply Eq.trans _ old
  apply read_agree
  intro i hi
  have ok : ∀ k : Fin 20,clear z 920 928 (slot (rowBank z) k.val):=by
    unfold clear
    cases z <;> decide +kernel
  exact r _ (ok ⟨i,by omega⟩)
theorem payload_unmodified (r : Preserves z 920 928 s t) (old : payloadOK z s sk) :
  payloadOK z t sk:=by
 intro i hi ni
 have ok : ∀ i : Fin 8,i.val ≠ 0→ clear z 920 928 (slot (srcBuf z) i.val):=by
  unfold clear
  cases z <;> decide +kernel
 exact (r _ (ok ⟨i,hi⟩ ni)).trans (old i hi ni)
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
shrincs_block key4324:=fixedEval .key (old .key 4324) 2
shrincs_block scn4324:=fixedEval .scan (old .scan 4324) 2
def res4324 : Site→ Result | .key=>key4324.res | .scan=>scn4324.res
def st4324 (z : Site) (s : MachineState):=(res4324 z).toState s
theorem block4324 (z : Site) :
   Verified z (old z 4324) 2 (res4324 z) io 920 984:=by
 cases z
 · exact ⟨key4324,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4324,by decide,by decide,by decide,rfl,rfl,rfl⟩
def init14 (z : Site) : SymState :=
 { (fixedInit z) with regs:=(fixedInit z).regs.set .x14 (.c 0) }
def read14 (z : Site) :=
 symRunAux {} (z.chunk 4332 58) (z.addr 4332) 58 (init14 z)
shrincs_block key4332:=read14 .key
shrincs_block scn4332:=read14 .scan
def res4332 : Site→ Result | .key=>key4332.res | .scan=>scn4332.res
def st4332 (z : Site) (s : MachineState):=(res4332 z).toState s
variable {z : Site} {s : MachineState} {sk : SecretKey} {g : Nat}
theorem run4324 (loc : s.pc=z.addr 4324) (a : Anchor z s g sk) :
  let t:=st4324 z s
  Chain.Segment z io 920 984 s t 2 2∧t.pc=z.addr 4332∧t.getReg .x14=0 ∧
  t.getMem (slot (srcBuf z) 1)=0:=by
 have pc : Here z (old z 4324) s:=by cases z <;> exact loc
 have q:=(block4324 z).run pc a.ptr (by cases z <;> trivial)
 have e : (res4324 z).steps=2∧(res4324 z).cycles=2:=by cases z <;> exact ⟨rfl,rfl⟩
 exact ⟨q.1.adjust e.1 e.2,by cases z <;> rfl,by cases z <;> exact a.seed.root,by cases z <;> rfl⟩
theorem run4332 (loc : s.pc=z.addr 4332) (ptr : s.getReg .x2=stack z) (zero : s.getReg .x14=0) :
   let t:=st4332 z s
   Chain.Segment z io 920 984 s t 57 57∧fetch z.image t=some (.base .ECALL):=by
 let r:=res4332 z
 have b : read14 z=some r:=by cases z;exact key4332;exact scn4332
 have ok : r.obligs s:=by cases z <;> trivial
 have t:=symRunAux_sound {} z.image s _ _ _ _ _ b
   (z.loc _ _ (by decide) (by decide) (by decide)) ((Oblig.all_iff s _).mp ok)
 have eq : (init14 z).toState s (z.addr 4332)=s:=by
   unfold init14 fixedInit
   rw [← loc,← SymState.toState_setReg,← SymState.toState_setReg,SymState.init_toState,
     KeyPrefix.set_same _ _ _ (by decide) (show s.getReg .x2=(E.c (stack z)).eval s from ptr)]
   exact KeyPrefix.set_same _ _ _ (by decide) zero
 rw [eq] at t
 have reg : regFilePreserved (.x2::io) r.st.regs=true:=by cases z <;> rfl
 have sp : r.st.regs.get .x2 = .c (stack z):=by cases z <;> rfl
 have mem : r.st.mem.all (fun kv=>inside z 920 984 kv.1)=true:=by cases z <;> rfl
 refine ⟨⟨t.1.of_eq (by cases z <;> rfl) (by cases z <;> rfl),?_,?_⟩,
   t.2.2 (by cases z <;> rfl)⟩
 · intro x hx
   by_cases ee : x = .x2
   · subst x
     rw [st4332,Result.toState_getReg,show (res4332 z).st.regs.get .x2=_ from sp,ptr]
     rfl
   · exact SymState.regsPreserved reg s _ x (by simp [hx,ee])
 · intro x hx
   apply Result.toState_getMem_frame
   intro kv hkv e
   have hi:=List.all_eq_true.mp mem kv hkv
   subst x
   unfold inside at hi
   cases et : kv.1.base with
   | none =>
     simp only [et,decide_eq_true_eq] at hi
     unfold clear Addr.eval at hx
     simp only [et] at hx
     omega
   | some a=>simp [et] at hi
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
def returnPC (z : Site) (j : Nat):=z.addr (4532+32*j)
structure Call (z : Site) (s : MachineState) (sk : SecretKey) (g j : Nat) : Prop where
 pc : s.pc=z.addr (4560+32*j)
 instr : fetch z.image s=some (.base .ECALL)
 call : s.getReg .x5=0
 valid : hashArgumentsValid s=true
 arg : hashInput s=ask sk g j
 dst : s.getReg .x12=finalCell z j
 phase : s.getReg .x13=fld g 16
 payload : payloadOK z s sk
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g j : Nat}
theorem valid_args (hj : j < 5) (src : s.getReg .x10=srcBuf z)
  (len : s.getReg .x11=64) (dst : s.getReg .x12=finalCell z j) :
  hashArgumentsValid s=true:=by
 unfold hashArgumentsValid
 rw [src,len,dst]
 cases z <;> interval_cases j <;> decide +kernel
theorem assembled0 (zero : s.getMem (slot (srcBuf z) 1)=0)
   (a : Anchor z s g sk) : payloadOK z (st4332 z s) sk:=by
 intro i hi ni
 have pre:=a.seed
 have y : (st4332 z s).getMem (slot (srcBuf z) 2)=KeyPrefix.repack (s.getMem 16) :=
   by cases z <;> rfl
 have z' : (st4332 z s).getMem (slot (srcBuf z) 3) = KeyPrefix.repack (s.getMem 24) :=
   by cases z <;> rfl
 have same : (st4332 z s).getMem (slot (srcBuf z) 1)=s.getMem (slot (srcBuf z) 1) :=
   by cases z <;> rfl
 rw [KeyPrefix.repacked,pre.low] at y
 rw [KeyPrefix.repacked,pre.high] at z'
 interval_cases i
 · exact (ni rfl).elim
 · exact same.trans zero
 · exact y
 · exact z'
 all_goals cases z <;> rfl
theorem make0 (loc : s.pc=z.addr 4332) (zero : s.getReg .x14=0)
   (pad : s.getMem (slot (srcBuf z) 1)=0) (a : Anchor z s g sk) :
   let t:=st4332 z s
   Chain.Segment z io 920 984 s t 57 57∧Call z t sk g 0:=by
 let t:=st4332 z s
 obtain ⟨seg,r⟩:=run4332 loc a.ptr zero
 have key : t.getMem (srcBuf z)=(s.getReg .x7 <<< (16:Nat)) ||| s.getReg .x28 :=
   by cases z <;> rfl
 have phase : t.getReg .x13=s.getReg .x7 <<< (16:Nat):=by cases z <;> rfl
 rw [a.index,shl16,a.kind,tag_low _ a.bound] at key
 rw [a.index,shl16] at phase
 have src : t.getReg .x10=srcBuf z:=by cases z <;> rfl
 have len : t.getReg .x11=64:=by cases z <;> rfl
 have dst : t.getReg .x12=finalCell z 0:=by cases z <;> rfl
 have body:=assembled0 pad a
 exact ⟨seg,⟨by cases z <;> rfl,r,by cases z <;> rfl,valid_args (by decide) src len dst,
   assembled src len key body,dst,phase,body⟩⟩
theorem post0 (loc : s.pc=z.addr 4324) (a : Anchor z s g sk) :
  ∃ t,Chain.Segment z io 920 984 s t 59 59∧Call z t sk g 0:=by
 obtain ⟨seg,pc,zero,pad⟩:=run4324 loc a
 have trip:=Trip.mute (h:=fun _=>0) seg (by decide) (by decide)
 obtain ⟨q,call⟩:=make0 pc zero pad (a.kept seg.keep trip.mem)
 exact ⟨_,seg.trans q,call⟩
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
structure Paused (z : Site) (s : MachineState) (sk : SecretKey) (g j : Nat)
  (ys : List Answer) : Prop where
 pc : s.pc=returnPC z j
 phase : s.getReg .x13=fld g 16
 payload : payloadOK z s sk
 len : ys.length=j
 bank : AnswerBank (rowBank z) s ys
def replyAt (h : Hash) (sk : SecretKey) (g j : Nat) : Answer:=h (ask sk g j)
def askLog (h : Hash) (sk : SecretKey) (g j : Nat):=[(ask sk g j,h (ask sk g j))]
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g j : Nat} {ys : List Answer}
theorem after_write (hj : j < 5) (dst : s.getReg .x12=finalCell z j) (ans : Answer) :
  Preserves z 360 520 s (writeHash s ans):=by
 intro x hx
 apply KeyPrefix.writeHash_getMem_ne
 all_goals
  rw [dst]
  intro e
  subst x
  unfold clear at hx
  cases z <;> interval_cases j <;> revert hx <;> decide +kernel
theorem response (call : Call z s sk g j) (hj : j<5)
   (len : ys.length=j) (bank : AnswerBank (rowBank z) s ys) (h : Hash) :
   let t:=writeHash s (h (ask sk g j))
   Trip z h s t (askLog h sk g j) 1 130 1∧Paused z t sk g (j+1) (ys++[replyAt h sk g j]):=by
 let a : Answer:=h (ask sk g j)
 let t:=writeHash s a
 have outside:=after_write hj call.dst a
 have old : Held z s t:=by
   intro x hx
   apply outside
   have b:=(safe_outer z x hx).2
   unfold clear at b ⊢
   omega
 have payload : payloadOK z t sk:=by
   intro i hi ni
   have ok : ∀ k : Fin 8,clear z 360 520 (slot (srcBuf z) k.val):=by
     unfold clear
     cases z <;> decide +kernel
   exact (outside _ (ok ⟨i,hi⟩)).trans (call.payload i hi ni)
 have run:=Walk.hash (h:=h) call.instr call.call call.valid call.arg
 have pc : t.pc=s.pc + 4:=rfl
 have next : t.pc=returnPC z (j+1):=by
   rw [pc,call.pc]
   cases z <;> interval_cases j <;> rfl
 exact ⟨⟨run,fun _ _ => rfl,old⟩,⟨next,call.phase,payload,by simp [len],
   bank.snoc a (by omega) (by rw [len];exact call.dst)⟩⟩
theorem first_reply (loc : s.pc=z.addr 4324) (a : Anchor z s g sk) (h : Hash) :
  ∃ t,Trip z h s t (askLog h sk g 0) 60 189 1∧Paused z t sk g 1 [h (ask sk g 0)]:=by
 obtain ⟨u,seg,call⟩:=post0 loc a
 obtain ⟨p,q⟩:=response (ys:=[]) call (by decide) rfl (by rfl) h
 exact ⟨_,(Trip.mute seg (by decide) (by decide)).trans p,q⟩
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
shrincs_block key4564:=fixedEval .key (old .key 4564) 8
shrincs_block key4596:=fixedEval .key (old .key 4596) 8
shrincs_block key4628:=fixedEval .key (old .key 4628) 8
shrincs_block key4660:=fixedEval .key (old .key 4660) 8
shrincs_block scn4564:=fixedEval .scan (old .scan 4564) 8
shrincs_block scn4596:=fixedEval .scan (old .scan 4596) 8
shrincs_block scn4628:=fixedEval .scan (old .scan 4628) 8
shrincs_block scn4660:=fixedEval .scan (old .scan 4660) 8
def later : Site→ Nat→ Result
 | .key,1=>key4564.res
 | .key,2=>key4596.res
 | .key,3=>key4628.res
 | .key,_=>key4660.res
 | .scan,1=>scn4564.res
 | .scan,2=>scn4596.res
 | .scan,3=>scn4628.res
 | .scan,_=>scn4660.res
def laterState (z : Site) (j : Nat) (s : MachineState):=(later z j).toState s
theorem later_block (z : Site) (j : Nat) (one : 0 < j) (small : j < 5) :
   Verified z (old z (4532+32*j)) 8 (later z j) io 920 928:=by
 cases z <;> interval_cases j
 · exact ⟨key4564,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨key4596,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨key4628,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨key4660,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4564,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4596,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4628,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4660,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem later_run {z : Site} {s : MachineState} {j : Nat}
    (one : 0 < j) (small : j < 5) (pc : s.pc=returnPC z j) (ptr : s.getReg .x2=stack z) :
    Chain.Segment z io 920 928 s (laterState z j s) 7 7 ∧
    fetch z.image (laterState z j s)=some (.base .ECALL):=by
  have loc : Here z (old z (4532+32*j)) s:=by cases z <;> interval_cases j <;> exact pc
  have e : (later z j).steps=7∧(later z j).cycles=7:=by
    cases z <;> interval_cases j <;> exact ⟨rfl,rfl⟩
  have q:=(later_block z j one small).run loc ptr (by cases z <;> interval_cases j <;> trivial)
  exact ⟨q.1.adjust e.1 e.2,q.2 (by cases z <;> interval_cases j <;> rfl)⟩
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g j : Nat} {ys : List Answer}
theorem post_later (a : Anchor z s g sk) (p : Paused z s sk g j ys)
   (one : 0 < j) (small : j < 5) :
   let t:=laterState z j s
   Chain.Segment z io 920 928 s t 7 7∧Call z t sk g j∧AnswerBank (rowBank z) t ys:=by
 let t:=laterState z j s
 obtain ⟨run,ec⟩:=later_run one small p.pc a.ptr
 have raw : t.getMem (srcBuf z)=s.getReg .x13 ||| s.getMem (sourceCell z j) :=
   by unfold t;cases z <;> interval_cases j <;> rfl
 rw [p.phase,a.seed.heads j one small,tag_high g j a.bound small] at raw
 have src : t.getReg .x10=srcBuf z:=by unfold t;cases z <;> interval_cases j <;> rfl
 have len : t.getReg .x11=64:=by unfold t;cases z <;> interval_cases j <;> rfl
 have dst : t.getReg .x12=finalCell z j:=by unfold t;cases z <;> interval_cases j <;> rfl
 have phase : t.getReg .x13=s.getReg .x13:=by unfold t;cases z <;> interval_cases j <;> rfl
 have body:=payload_unmodified run.mem p.payload
 exact ⟨run,⟨by cases z <;> interval_cases j <;> rfl,ec,
   by cases z <;> interval_cases j <;> rfl,valid_args small src len dst,
   assembled src len raw body,dst,phase.trans p.phase,body⟩,
   bank_unmodified run.mem (by rw [p.len];omega) p.bank⟩
theorem more_reply (a : Anchor z s g sk) (p : Paused z s sk g j ys)
  (one : 0 < j) (small : j < 5) (h : Hash) :
  ∃ t,Trip z h s t (askLog h sk g j) 8 137 1 ∧
   Paused z t sk g (j+1) (ys++[replyAt h sk g j]):=by
 obtain ⟨seg,call,bank⟩:=post_later a p one small
 obtain ⟨p,q⟩:=response call small p.len bank h
 exact ⟨_,(Trip.mute seg (by decide) (by decide)).trans p,q⟩
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
def batch (sk : SecretKey) (g : Nat):=series (fun j=>Flow.query (ask sk g j)) 5 0
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g i j n m c d b k : Nat}
  {h : Hash} {l l' : Log}
theorem five (loc : s.pc=z.addr 4324) (a : Anchor z s g sk) (h : Hash) :
  let p:=play h (batch sk g)
  ∃ t,Trip z h s t p.1 92 737 5∧Feed z t g ∧
   read t (rowBank z) 20=joinRaw p.2:=by
 obtain ⟨s0,p0,c0⟩:=first_reply loc a h
 obtain ⟨s1,p1,c1⟩:=more_reply (a.kept p0.keep p0.mem) c0 (by decide) (by decide) h
 have q1:=p0.trans p1
 obtain ⟨s2,p2,c2⟩:=more_reply (a.kept q1.keep q1.mem) c1 (by decide) (by decide) h
 have q2:=q1.trans p2
 obtain ⟨s3,p3,c3⟩:=more_reply (a.kept q2.keep q2.mem) c2 (by decide) (by decide) h
 have q3:=q2.trans p3
 obtain ⟨s4,p4,c4⟩:=more_reply (a.kept q3.keep q3.mem) c3 (by decide) (by decide) h
 have q4:=q3.trans p4
 have loc4 : s4.pc=z.addr 4692:=c4.pc
 exact ⟨s4,q4,a.finish loc4 q4,c4.bank⟩
theorem Trip.then_rows (p : Trip z h s t l n c b)
  (q : Produced z i j h t u l' m d k) :
  Produced z i j h s u (l++l') (n+m) (c+d) (b+k) :=
 ⟨p.run.trans q.run,fun x hx=>(q.keep x hx).trans (p.keep.mono (io_ok z) x hx),
  fun x hx ex=>(q.mem x hx ex).trans (p.mem x hx)⟩
def due (z : Site):=737 + fromWords z
theorem limits : due .key=1160576∧due .scan=1160596:=by decide
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {i j n m g : Nat} {xs ys : List Node}
theorem rows_union (p : ResultRows z s i n xs) (q : ResultRows z t (i+n) m ys)
   (safe : Shield z (i+n) m s t) (bound : i+n≤412) :
   ResultRows z t i (n+m) (xs++ys):=by
 refine ⟨by rw [List.length_append,p.1,q.1],?_⟩
 intro k hk
 by_cases h : k<n
 · rw [List.getD_append _ _ _ _ (by rw [p.1];exact h)]
   exact (safe.before (j:=i+k) (by omega) (by omega)).trans (p.2 k h)
 · rw [List.getD_append_right _ _ _ _ (by rw [p.1];omega),p.1]
   rw [show i+k=i+n+(k-n) by omega]
   exact q.2 _ (by omega)
theorem sequence_next (h : Hash) (f : Nat→ Job (List Node)) (i n : Nat) :
  play h (series f (n+1) i) =
   let one:=play h (f i)
   let tail:=play h (series f n (i+1))
   (one.1 ++ tail.1,one.2::tail.2):=by
 rw [series,play_link]
 simp only [play_link,play,List.append_nil]
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] Flow.topLeaf Flow.series play Flow.topGroup
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g j : Nat}
theorem with_queries (seed : Seeded z s sk) (hg : g < 103) (h : Hash)
   (p : Job (List Answer)) (k : List Answer→ Job (List Node))
   (first : let a := play h p
     ∃ t,Trip z h s t a.1 92 737 5∧Feed z t g∧read t (rowBank z) 20=joinRaw a.2)
   (rest : ∀ u ys,Feed z u g→ read u (rowBank z) 20=joinRaw ys→
     let a:=play h (k ys)
     ∃ t q c,Produced z (4*g) 4 h u t a.1 q c 3704∧c ≤ fromWords z ∧
       Current z t (g+1)∧ResultRows z t (4*g) 4 a.2) :
   let r:=play h (link p k)
   ∃ t q c,Produced z (4*g) 4 h s t r.1 q c 3709∧c ≤ due z ∧
     Current z t (g+1)∧Seeded z t sk∧ResultRows z t (4*g) 4 r.2:=by
 obtain ⟨u,a,e,w⟩:=first
 obtain ⟨t,q,c,r,cap,last,rows⟩:=rest u _ e w
 have path:=a.then_rows r
 rw [play_link]
 exact ⟨_,_,_,path,Nat.add_le_add_left cap 737,last,seed.kept path.mem (by omega),rows⟩
theorem group (a : Current z s g) (seed : Seeded z s sk) (hg : g < 103) (h : Hash) :
  let r:=play h (topGroup (seedOf sk) g)
  ∃ t q c,Produced z (4*g) 4 h s t r.1 q c 3709∧c ≤ due z ∧
   Current z t (g+1)∧Seeded z t sk∧ResultRows z t (4*g) 4 r.2:=by
 have entry:=a.pc
 rw [edge,if_neg (show g≠103 by omega)] at entry
 rw [topGroup]
 exact with_queries seed hg h (batch sk g) (fun ys=>series (leaves g (joinRaw ys)) 4 0)
  (five entry ⟨a.toCore,a.index,a.nine,hg,seed⟩ h) (fun _ _ e w=>from_words e w h)
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] topGroup topLeaf
variable {z : Site} {s t u : MachineState} {sk : SecretKey} {g n : Nat}
theorem sweep (a : Current z s g) (seed : Seeded z s sk) (hg : g+n ≤ 103) (h : Hash) :
   let r:=play h (series (topGroup (seedOf sk)) n g)
   ∃ t q c,Produced z (4*g) (4*n) h s t r.1 q c (3709*n)∧c ≤ due z*n ∧
     Current z t (g+n)∧Seeded z t sk∧ResultRows z t (4*g) (4*n) r.2.flatten:=by
 induction n generalizing g s with
 | zero =>
   exact ⟨s,0,0,⟨.ordinary (.refl _),.refl _ _,.refl _ _ _ _⟩,by simp,a,seed,
     ⟨rfl,fun _ h=>(Nat.not_lt_zero _ h).elim⟩⟩
 | succ n ih =>
   obtain ⟨u,q,c,w,cap,go,e,rows⟩:=group a seed (by omega) h
   obtain ⟨t,k,d,r,cap',end',e',xs⟩:=ih go e (by omega)
   rw [Nat.mul_succ] at r xs
   have p:=w.trans r
   have y:=rows_union rows xs r.mem (by omega)
   rw [Nat.add_comm 4,← Nat.mul_succ] at p y
   rw [Nat.add_comm 3709,← Nat.mul_succ] at p
   rw [show g+1+n=g+(n+1) by omega] at end'
   rw [sequence_next]
   exact ⟨_,_,_,p,by rw [Nat.mul_succ];omega,end',e',y⟩
theorem flatten_run (h : Hash) (p : Job (List (List Node))) :
  play h (link p (fun xs => .done xs.flatten)) =
   ((play h p).1,(play h p).2.flatten):=by
 rw [play_link]
 simp only [play,List.append_nil]
attribute [local irreducible] Flow.series play
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
attribute [local irreducible] Flow.series topGroup topLeaf done4 firstRows play
def afterFiveRows (h : Hash) (sk : SecretKey) : Log × List Node :=
 let a:=play h (firstRows h sk)
 let t:=play h (series (topGroup (seedOf sk)) 102 1)
 (a.1 ++ t.1,a.2 ++ t.2.flatten)
structure BeforeMatch (h : Hash) (sk : SecretKey) (t : MachineState) (xs : List Node) :
  Prop extends Current .key t 103 where
 initial : Shield .key 0 412 (done4 h sk) t
 seed : Seeded .key t sk
 rowsOK : ResultRows .key t 0 412 xs
theorem from_coeffs (h : Hash) (sk : SecretKey) (s : MachineState) (m : Nat)
  (first : First h sk s m) :
  let r:=afterFiveRows h sk
  ∃ t q c,Produced .key 0 412 h s t r.1 q c 382022∧c ≤ 119337024 ∧
   BeforeMatch h sk t r.2:=by
 obtain ⟨u,n,a,w,cap,cur,rows,mem⟩:=first_from_coeffs h sk s m first
 have e:=((first_seed h sk).saved mem).kept w.mem (by decide)
 obtain ⟨t,f,b,r,cap',last,e',xs⟩:=sweep cur e (show 1+102≤103 by decide) h
 have path:=w.trans r
 have all:=rows_union rows xs r.mem (by decide)
 have ok : Shield .key 0 412 (done4 h sk) t :=
  fun x hx ex=>(path.mem x hx ex).trans (mem x hx)
 rw [limits.1] at cap'
 exact ⟨_,_,_,path,by omega,⟨last,ok,e',all⟩⟩
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
attribute [local irreducible] Flow.topLeaf
theorem first_log (h : Hash) (sk : SecretKey) :
  (play h (firstFive sk)).1=queries h sk:=by
 rfl
theorem first_group (h : Hash) (sk : SecretKey) :
  play h (topGroup (seedOf sk) 0) =
   let a:=play h (firstRows h sk)
   (queries h sk ++ a.1,a.2):=by
 have v:=play_link (firstFive sk) (fun ys=>series (leaves 0 (joinRaw ys)) 4 0) h
 dsimp only at v
 rw [first_log] at v
 exact v
attribute [local irreducible] topGroup Flow.series play
theorem rows_prefix (h : Hash) (sk : SecretKey) :
  play h (topRows (seedOf sk)) =
   let r:=afterFiveRows h sk
   (queries h sk ++ r.1,r.2):=by
 rw [topRows,flatten_run,sequence_next h _ 0 102,first_group]
 dsimp only [afterFiveRows]
 rw [List.append_assoc,List.flatten_cons]
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
def picked (h : Hash) (xs : List Node):=play h (Frozen.topMatch xs).run
def pairOf : Option Frozen.Pick→ Flow.Pair
 | none=>(0,0)
 | some p=>Frozen.nodes p
theorem pair_of (xs : List Node) (p : Option Frozen.Pick) :
  Flow.root (Frozen.forget (xs,p))=pairOf p:=by
 cases p <;> rfl
theorem witness (h : Hash) (p : Job (List Node)) (f : List Node→ Job (Option Frozen.Pick)) :
  play h (Frozen.witnessRows p f) =
   let r:=play h p
   let m:=play h (f r.2)
   (r.1++m.1,(r.2,m.2)):=by
 rw [Frozen.witnessRows,play_link]
 simp only [play_link,play,List.append_nil]
theorem picked_result (h : Hash) (p : Job (List Node)) :
  play h (Frozen.witnessRows p (fun xs=>(Frozen.topMatch xs).run)) =
   let r:=play h p
   let m:=picked h r.2
   (r.1++m.1,(r.2,m.2)) :=
 witness h p (fun xs=>(Frozen.topMatch xs).run)
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
attribute [local irreducible] topRows afterFiveRows picked play
theorem middle_rows (h : Hash) (sk : SecretKey) :
  let r:=afterFiveRows h sk
  let m:=picked h r.2
  middleLog h sk=r.1 ++ m.1∧KeyExit.pair h sk=pairOf m.2:=by
 have a:=(retained_tail h sk).symm
 rw [Frozen.retained,picked_result,rows_prefix] at a
 dsimp only at a
 rw [List.append_assoc] at a
 have e:=Prod.mk.inj a
 refine ⟨List.append_cancel_left e.1,?_⟩
 unfold KeyExit.pair
 rw [e.2,pair_of]
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] topRows afterFiveRows picked play KeyExit.pair KeyExit.middleLog
def Matcher : Prop := ∀ (h : Hash) (sk : SecretKey) (t : MachineState),
 let rows:=(afterFiveRows h sk).2
 BeforeMatch h sk t rows→
  let r:=picked h rows
  ∃ u n c b,Walk keygenImage h t u r.1 n c b∧KeyExit.Frame u (pairOf r.2) ∧
   c ≤ 68599937025
theorem after_table (a : Matcher) : FromCoeffs:=by
 intro h sk s m first
 obtain ⟨t,n,c,w,cap,ready⟩:=from_coeffs h sk s m first
 obtain ⟨u,f,d,b,r,stop,fee⟩:=a h sk t ready
 obtain ⟨logs,root⟩:=middle_rows h sk
 rw [logs,root]
 have lim:=first.cap
 have cost : (m+27)+(c+d)+1119 < CYCLE_LIMIT:=by
  change (m+27)+(c+d)+1119 < 2^36
  omega
 exact ⟨_,_,_,_,w.run.trans r,stop,cost⟩
theorem certified (a : Matcher) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 KG.result (after_table a)
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix
structure Saved (s : MachineState) : Prop where
 pair : s.getMem 16775776=16776952
 ret : s.getMem 16776904=6724
 abi : s.getMem 16777128=4104
theorem initial_saved (s : MachineState) : Saved (prf0.res.toState s):=⟨rfl,rfl,rfl⟩
theorem pre_region (s : MachineState) (x : Word)
  (d : x.toNat < 16775760∨16777136 ≤ x.toNat) : (prf0.res.toState s).getMem x=s.getMem x:=by
 have all : prf0.res.st.mem.all (fun kv=>inside .key 0 1376 kv.1)=true:=rfl
 apply Result.toState_getMem_frame
 intro kv hkv e
 have ok:=List.all_eq_true.mp all kv hkv
 subst x
 unfold inside at ok
 cases et : kv.1.base with
 | none =>
  simp only [et,decide_eq_true_eq,show (stack .key).toNat=16775760 by rfl] at ok
  simp only [Addr.eval,et] at d
  omega
 | some a=>simp [et] at ok
variable {s : MachineState} {h : Hash} {sk : SecretKey} {xs : List Node} {x : Word}
theorem BeforeMatch.keep (a : BeforeMatch h sk s xs)
  (ok : safe .key x) (out : outside .key 0 412 x) (prot : Protected x) :
  s.getMem x=(fstState sk).getMem x :=
 (a.initial _ ok out).trans (keep4 h sk _ prot)
theorem BeforeMatch.saved (a : BeforeMatch h sk s xs) : Saved s:=by
 have src:=initial_saved (A156.KeyPrefix.start sk)
 refine ⟨(a.keep ?_ ?_ ?_).trans src.pair,(a.keep ?_ ?_ ?_).trans src.ret,
  (a.keep ?_ ?_ ?_).trans src.abi⟩
 all_goals first | (unfold safe clear;decide) | (unfold outside;decide) |
  (unfold Protected;decide)
theorem BeforeMatch.image (a : BeforeMatch h sk s xs) (high : 16777136 ≤ x.toNat) :
  s.getMem x=(A156.KeyPrefix.start sk).getMem x:=by
 have safe0 : safe .key x:=Or.inl (Or.inr (show 16775760+1048 ≤ x.toNat by omega))
 have out : outside .key 0 412 x:=Or.inr (show 2097160+24*412 ≤ x.toNat by omega)
 exact (a.keep safe0 out (Or.inr (by omega))).trans (pre_region _ x (Or.inr high))
theorem BeforeMatch.below (a : BeforeMatch h sk s xs) (low : x.toNat < 16775760)
  (out : outside .key 0 412 x) : s.getMem x=(A156.KeyPrefix.start sk).getMem x:=by
 have ok : safe .key x:=Or.inl (Or.inl (show x.toNat < 16775760+64 by omega))
 exact (a.keep ok out (Or.inl (by omega))).trans (pre_region _ x (Or.inl low))
end A156.KG.Table
end
section
namespace A156.KG.Table
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group
attribute [local irreducible] keygenImage scanImage
open A156.KeyPrefix A156.KeyBytes
def loaded:=initialMachine.writeBytesAsWords sp keygenImage.data
theorem start_data (sk : SecretKey) (x : Word) (lo : 32 ≤ x.toNat) :
   (A156.KeyPrefix.start sk).getMem x=loaded.getMem x:=by
 simp only [A156.KeyPrefix.start,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,
   MachineState.getMem_setReg]
 change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage))
   keygenImage.data).writeBytesAsWords 0 (ShrincsGolf.bytes sk)).getMem x=_
 have at0 : BitVec.ofNat 64 (dataBase keygenImage)=sp:=by
   rw [dataBase,data_size]
   rfl
 rw [at0,getMem_writeBytesAsWords_ne]
 · rfl
 intro k hk e
 have a : (ShrincsGolf.bytes sk).length=32:=by simp [ShrincsGolf.bytes]
 have h:=congrArg BitVec.toNat e
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (0:Word).toNat=0 by rfl] at h
 omega
theorem loaded_blank (x : Word) (lt : x.toNat < 16777136) : loaded.getMem x=0:=by
 rw [loaded,getMem_writeBytesAsWords_ne]
 · rfl
 intro k hk e
 rw [data_size] at hk
 have h:=congrArg BitVec.toNat e
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,show sp.toNat=16777136 by rfl] at h
 omega
variable {s : MachineState} {h : Hash} {sk : SecretKey} {xs : List Node} {x : Word}
theorem BeforeMatch.statics (a : BeforeMatch h sk s xs) (high : 16777136 ≤ x.toNat) :
  s.getMem x=loaded.getMem x :=
 (a.image high).trans (start_data _ _ (by omega))
theorem BeforeMatch.blank (a : BeforeMatch h sk s xs) (lo : 32 ≤ x.toNat)
  (hi : x.toNat < 16775760) (out : outside .key 0 412 x) : s.getMem x=0 :=
 (a.below hi out).trans ((start_data _ _ lo).trans (loaded_blank x (by omega)))
end A156.KG.Table
end
