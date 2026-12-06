import ShrincsGolfCandidate.Caps2833.Forest.SignerTopData
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.TreeChildRequest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def bankRange (i:Nat) : List (Nat×Nat):=[(0x680000+24*i,0x680000+24*i+24)]
def pointerFacts (i:Nat):Facts:=[(.x9,w i<<<32),(.x14,24#64),(.x16,0x680000#64)]
theorem bank_address (s:MachineState) (p:s.pc=0x3578#64) (f:Fixed s) (i:Fin 8)
 (ix:s.getReg .x9=w i.val<<<32):
 let t:=b3578 s
 Steps signImage s 3 6 t ∧ t.pc=0x3584#64 ∧ t.getReg .x9=bank i.val ∧ RegsPreserved [.x9] s t ∧ ∀q,t.getMem q=s.getMem q := by
 have hs:Holds s (pointerFacts i.val):=holds_cons ix (holds_cons f.stride (holds_cons f.bankp (holds_nil _)))
 have tab:∀i:Fin 8,evaluate (pointerFacts i.val) (b3578Sym.res.st.regs.get .x9)=some (bank i.val):=by decide +kernel
 exact ⟨b3578_steps s p (by trivial),rfl,regval s _ hs _ _ _ (tab i),SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
def storeFacts (n i:Nat):Facts:=[(.x9,bank i),(.x31,w i),(.x30,w n)]
def output (i:Fin 3):Reg:=if i.val=0 then .x10 else if i.val=1 then .x11 else .x12
theorem store (s:MachineState) (p:s.pc=0x35b0#64) (n:Fin 4) (i:Fin 8) (x:Nat)
 (bounded:i.val<2^n.val) (ix:s.getReg .x31=w i.val) (nr:s.getReg .x30=w n.val) (ptr:s.getReg .x9=bank i.val)
 (l:s.getReg .x10=nodeLo x) (m:s.getReg .x11=mid x true) (h:s.getReg .x12=hp x true):
 let t:=b35b0 s
 Steps signImage s 6 6 t ∧ t.pc=(if i.val+1=2^n.val then 0x35c8#64 else 0x34ac#64) ∧ t.getReg .x31=w (i.val+1) ∧
 NodeMem t (bank i.val) true x ∧ RegsPreserved [.x10,.x31] s t ∧ MemEqOutside (bankRange i.val) s t := by
 have hs:Holds s (storeFacts n.val i.val):=holds_cons ptr (holds_cons ix (holds_cons nr (holds_nil _)))
 have ck:∀n:Fin 4,∀i:Fin 8,i.val<2^n.val →
   let f:=storeFacts n.val i.val
   let r:=b35b0Sym.res
   r.st.obl.all (checkOb f)=true ∧ r.st.mem.all (inRange f (0x680000+24*i.val) (0x680000+24*i.val+24))=true ∧
   (∀k:Fin 3,memoryOrigin f (bank i.val+w (8*k.val)) r.st.mem=some (.reg (output k))) ∧
   evaluate f r.pc=some (if i.val+1=2^n.val then 0x35c8#64 else 0x34ac#64) ∧ evaluate f (r.st.regs.get .x31)=some (w (i.val+1)):=by decide +kernel
 obtain ⟨v,f,words,pc,counter⟩:=ck n i bounded
 have mm (k:Fin 3):(b35b0 s).getMem (bank i.val+w (8*k.val))=s.getReg (output k):=memory_value s _ hs b35b0Sym.res _ _ (words k)
 have m0:=mm 0
 rw [show bank i.val+w (8*(0:Fin 3).val)=bank i.val from BitVec.add_zero _] at m0
 exact ⟨b35b0_steps s p (valid s _ hs _ v),pcval s _ hs _ _ pc,regval s _ hs _ _ _ counter,
   ⟨m0.trans l,(mm 1).trans m,(mm 2).trans h⟩,SymState.regsPreserved (by decide) s _,store_frame _ hs _ _ _ f⟩
theorem next_level (s:MachineState) (p:s.pc=0x35c8#64) (f:Fixed s) (n:Fin 4) (nz:0<n.val) (lev:s.getReg .x28=w (n.val+1)):
 ∃t,Steps signImage s 1 1 t ∧ t.pc=0x343c#64 ∧ RegsPreserved [] s t ∧ ∀q,t.getMem q=s.getMem q := by
 have tab:∀n:Fin 4,0<n.val → evaluate [(.x7,1#64),(.x28,w (n.val+1))] b35c8Sym.res.pc=some 0x343c#64:=by decide +kernel
 exact ⟨b35c8 s,b35c8_steps s p (by trivial),pcval s _ (holds_cons f.one (holds_cons lev (holds_nil _))) _ _ (tab n nz),
   SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
theorem last_jump (s:MachineState) (p:s.pc=0x34a4#64) (zero:s.getReg .x31=0#64):
 ∃t,Steps signImage s 2 2 t ∧ t.pc=0x35cc#64 ∧ t.getReg .x31=1#64 ∧ RegsPreserved [.x31] s t ∧ ∀q,t.getMem q=s.getMem q := by
 exact ⟨b34a4 s,b34a4_steps s p (by trivial),pcval s _ (holds_cons zero (holds_nil _)) b34a4Sym.res _ (by decide +kernel),
   regval s _ (holds_cons zero (holds_nil _)) b34a4Sym.res .x31 1#64 (by decide +kernel),SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
#print axioms store
#print axioms next_level
#print axioms last_jump
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def pairChanges:List Reg:=.x31::queryClobber
abbrev tempRange:List (Nat×Nat):=[(0xdffea0,0xdfff98)]
def pairRanges (i:Nat):List (Nat×Nat):=bankRange i++tempRange
theorem hash_foot {s t:MachineState} (i:Nat) (f:MemEqOutside hashFrame s t):MemEqOutside (pairRanges i) s t :=
 frame_widen f (by intro q h;have :=h (0xdffea0,0xdfff98) (by simp [pairRanges,tempRange]);omega)
theorem last_foot {s t:MachineState} (i:Nat) (f:MemEqOutside lastRange s t):MemEqOutside (pairRanges i) s t :=
 frame_widen f (by intro q h;have :=h (0xdffea0,0xdfff98) (by simp [pairRanges,tempRange]);omega)
theorem bank_foot {s t:MachineState} (i:Nat) (f:MemEqOutside (bankRange i) s t):MemEqOutside (pairRanges i) s t :=
 f.mono (by intro q h a ha;apply h;exact List.mem_append_left _ ha)
structure Control (h n i:Nat) (s:MachineState):Prop extends Fixed s where
  height:s.getReg .x29=w h
  level:s.getReg .x28=w (n+1)
  remainder:s.getReg .x30=w n
  tag:s.getReg .x8=w (20+256*n)
  index:s.getReg .x31=w i
theorem Control.keep {s t:MachineState} {h n i:Nat} (c:Control h n i s) (r:RegsPreserved queryClobber s t):Control h n i t :=
 ⟨fixed_keep c.toFixed r,(r _ (by decide)).trans c.height,(r _ (by decide)).trans c.level,(r _ (by decide)).trans c.remainder,
 (r _ (by decide)).trans c.tag,(r _ (by decide)).trans c.index⟩
theorem Control.increment {s t:MachineState} {h n i:Nat} (c:Control h n i s) (r:RegsPreserved pairChanges s t)
 (new:t.getReg .x31=w (i+1)):Control h n (i+1) t := by
 refine ⟨c.toFixed.keep (by intro j hj;apply r;revert hj;cases j <;>decide),?_,?_,?_,?_,new⟩
 exact (r _ (by decide)).trans c.height
 exact (r _ (by decide)).trans c.level
 exact (r _ (by decide)).trans c.remainder
 exact (r _ (by decide)).trans c.tag
def nextPC (n i:Nat):Word:=if i+1=2^n then (if n=0 then 0x35cc#64 else 0x343c#64) else 0x34ac#64
structure PairDone (s t:MachineState) (h n i:Nat) (x:BitVec 256):Prop where
 pc:t.pc=nextPC n i
 ctl:Control h n (i+1) t
 ram:MemEqOutside (pairRanges i) s t
 slot:0<n → NodeMem t (bank i) true (project true x)
 last:n=0 → LastAt t x

theorem interior (s:MachineState) (p:s.pc=0x3578#64) (h:Nat) (n:Fin 4) (i:Fin 8) (nz:0<n.val) (room:i.val<2^n.val)
 (ctl:Control h n.val i.val s) (ix:s.getReg .x9=w i.val<<<32) (x:BitVec 256) (raw:Received s x):
 ∃t k,Steps signImage s k (k+15) t ∧ k≤21 ∧ PairDone s t h n.val i.val x := by
 let a:=b3578 s
 obtain ⟨A,pa,ar,ra,ma⟩:=bank_address s p ctl.toFixed i ix
 have ca:=ctl.keep (ra.trans (RegsPreserved.refl [] a) (by decide) (by decide))
 let b:=b3584 a
 obtain ⟨B,pb,xl,xm,xh,rb,mb⟩:=project_regs a pa ca.toFixed x ⟨raw.a,raw.b,raw.c,raw.d⟩
 have rab:RegsPreserved queryClobber s b:=ra.trans rb (by decide) (by decide)
 have cb:=ctl.keep rab
 let c:=b35b0 b
 obtain ⟨C,pc,ic,node,rc,mc⟩:=store b pb n i _ room cb.index cb.remainder ((rb _ (by decide)).trans ar) xl xm xh
 have rabc:RegsPreserved pairChanges s c:=rab.trans rc (by decide) (by decide)
 have cc:=ctl.increment rabc ic
 have frame:MemEqOutside (pairRanges i.val) s c:=fun q out=>((bank_foot i.val mc) q out).trans ((mb _).trans (ma _))
 by_cases done:i.val+1=2^n.val
 · have pc':c.pc=0x35c8#64:=by rw [if_pos done] at pc; exact pc
   obtain ⟨t,D,pt,rd,md⟩:=next_level c pc' cc.toFixed n nz cc.level
   have rtc:RegsPreserved queryClobber c t:=rd.trans (RegsPreserved.refl [] t) (by decide) (by decide)
   exact ⟨t,21,((A.trans B).trans C).trans D,by decide,⟨by simpa [nextPC,done,Nat.ne_of_gt nz] using pt,
     cc.keep rtc,fun q hq=>(md q).trans (frame q hq),
     fun _=>node_at_keep c t _ _ _ node (fun _=>md _),fun no=>False.elim ((Nat.ne_of_gt nz) no)⟩⟩
 · exact ⟨c,20,(A.trans B).trans C,by decide,⟨by unfold nextPC;rw [if_neg done];rw [if_neg done] at pc;exact pc,cc,frame,
     fun _=>node,fun no=>False.elim ((Nat.ne_of_gt nz) no)⟩⟩
#print axioms interior
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure Fields (s:MachineState) (d:Decoded):Prop where
 height:s.getWord32 0x1b0000#64=.ofNat 32 (3+d.route.toNat)
 owner:s.getWord32 0x1b0004#64=.ofNat 32 d.owner
 pos:s.getMem 0x1b00d8#64=w (F5Caps2833.Address.flat d.position)
theorem Fields.of_decoded {s:MachineState} {d:Decoded} (e:DecodedState s d):Fields s d:=⟨e.height,e.owner,e.position⟩
theorem Fields.keep {s t:MachineState} {d:Decoded} (e:Fields s d) (m:MemEqOutside frameRanges s t):Fields t d:=by
 refine ⟨?_,?_,(m 0x1b00d8#64 (by decide +kernel)).trans e.pos⟩
 · rw [←e.height];unfold MachineState.getWord32;rw [m _ (by decide +kernel)]
 · rw [←e.owner];unfold MachineState.getWord32;rw [m _ (by decide +kernel)]
def Wide (s t:MachineState):Prop:=MemEqOutside frameRanges s t
theorem pair_wide {s t:MachineState} (i:Fin 8) (m:MemEqOutside (pairRanges i.val) s t):Wide s t := by
 apply m.mono
 intro q h r hr
 have b:=h (0x680000,0x680180) (by decide)
 have a:=h (0xdffea0,0xdfff98) (by decide)
 simp only [pairRanges,bankRange,tempRange,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hr
 rcases hr with rfl|rfl
 · have hi:=i.isLt;dsimp at b ⊢;omega
 · exact a
theorem slot_wide {s t:MachineState} (j:Fin 4) (m:MemEqOutside (slotRange j.val) s t):Wide s t:=by
 apply frame_widen m
 intro q h
 have a:=h (0x190498,0x1904f8) (by decide)
 have hj:=j.isLt
 dsimp at a ⊢;omega
theorem claim_wide {s t:MachineState} (m:MemEqOutside [(0x1080,0x10a0)] s t):Wide s t:=
 frame_widen m (by intro q h;exact h (0x1080,0x10a0) (by decide))
theorem bank_unchanged {s t:MachineState} (i:Fin 8) (k:Fin 16) (ne:k.val≠i.val)
 (m:MemEqOutside (pairRanges i.val) s t) (top:Bool) (x:Nat) (v:NodeMem s (bank k.val) top x):NodeMem t (bank k.val) top x:=by
 apply node_at_keep _ _ _ _ _ v
 intro a;apply m
 exact (show ∀i:Fin 8,∀k:Fin 16,k.val≠i.val → ∀a:Fin 3,∀b∈pairRanges i.val,
   (bank k.val+w (8*a.val)).toNat<b.1 ∨ b.2≤(bank k.val+w (8*a.val)).toNat by decide +kernel) i k ne a
theorem bank_after_slot {s t:MachineState} (j:Fin 4) (k:Fin 16) (m:MemEqOutside (slotRange j.val) s t)
 (top:Bool) (x:Nat) (v:NodeMem s (bank k.val) top x):NodeMem t (bank k.val) top x:=by
 apply node_at_keep _ _ _ _ _ v
 intro a;apply m
 exact (show ∀j:Fin 4,∀k:Fin 16,∀a:Fin 3,∀b∈slotRange j.val,
   (bank k.val+w (8*a.val)).toNat<b.1 ∨ b.2≤(bank k.val+w (8*a.val)).toNat by decide +kernel) j k a
abbrev openBase (i:Nat):Word:=w (0x190000+24*i)
theorem opened_keep {s t:MachineState} (i v:Nat) (o:Signer.forestOpenedAt s i v)
 (m:∀k:Fin 3,t.getMem (openBase i+w (8*k.val))=s.getMem (openBase i+w (8*k.val))):Signer.forestOpenedAt t i v:=by
 have zero:=m 0
 rw [show openBase i+w (8*(0:Fin 3).val)=openBase i from BitVec.add_zero _] at zero
 have off (n:Nat):openBase i+w n = w (0x190000+24*i+n):= (BitVec.ofNat_add ..).symm
 have one:=m 1;have two:=m 2
 rw [off] at one two
 exact ⟨zero.trans o.1,one.trans o.2.1,two.trans o.2.2⟩
theorem open_after_pair {s t:MachineState} (k:Fin 8) (i:Fin 53) (v:Nat)
 (m:MemEqOutside (pairRanges k.val) s t) (o:Signer.forestOpenedAt s i.val v):Signer.forestOpenedAt t i.val v:=by
 apply opened_keep _ _ o
 intro a;apply m
 exact (show ∀k:Fin 8,∀i:Fin 53,∀a:Fin 3,∀b∈pairRanges k.val,
   (openBase i.val+w (8*a.val)).toNat<b.1 ∨ b.2≤(openBase i.val+w (8*a.val)).toNat by decide +kernel) k i a
theorem open_after_slot {s t:MachineState} (j:Fin 4) (i:Fin 53) (ne:i.val≠49+j.val) (v:Nat)
 (m:MemEqOutside (slotRange j.val) s t) (o:Signer.forestOpenedAt s i.val v):Signer.forestOpenedAt t i.val v:=by
 apply opened_keep _ _ o
 intro a;apply m
 exact (show ∀j:Fin 4,∀i:Fin 53,i.val≠49+j.val → ∀a:Fin 3,∀b∈slotRange j.val,
   (openBase i.val+w (8*a.val)).toNat<b.1 ∨ b.2≤(openBase i.val+w (8*a.val)).toNat by decide +kernel) j i ne a

theorem merkle_lt (x:BitVec 256):project true x<2^128:= (project_lt true x).trans (by decide +kernel)
#print axioms bank_unchanged
#print axioms open_after_slot
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev valAt (a:Array Nat) (i:Nat):Nat:=a[i]?.getD 0
def SavedAt (s:MachineState) (k:Nat) (saved:Saved):Prop:=∀i,i<k→Signer.forestOpenedAt s i (savedValue saved i)
def cursorPC (n i:Nat):Word:=if i=2^n then (if n=0 then 0x35cc#64 else 0x343c#64) else 0x34ac#64
structure Inventory (d:Decoded) (v:Array Nat) (saved:Saved) (j n i:Nat) (a:Array Nat) (x:BitVec 256) (s:MachineState):Prop where
 pc:s.pc=cursorPC n i
 ctl:Control (j+(n+1)) n i s
 data:Fields s d
 opened:SavedAt s (49+j+1) saved
 old:∀k,2*i≤k→k<2^(n+1)→NodeMem s (bank k) (decide (0<j)) (valAt v k)
 new:∀k,k < i → 0 < n → NodeMem s (bank k) true (valAt a k)
 count:a.size=i
 bound:BoundArray a (2^128)
 last:i=2^n→n=0→LastAt s x

theorem Inventory.advance {d:Decoded} {v:Array Nat} {saved:Saved} (j n:Fin 4) (i:Fin 8)
 {a:Array Nat} {x y:BitVec 256} {s t:MachineState} (state:Inventory d v saved j.val n.val i.val a x s)
 (post:PairDone s t (j.val+(n.val+1)) n.val i.val y):
 Inventory d v saved j.val n.val (i.val+1) (a.push (project true y)) y t := by
 have levelCap : 2^(n.val+1)≤16 := (show ∀z:Fin 4,2^(z.val+1)≤16 by decide) n
 have fin:=i.isLt
 have jn:=j.isLt
 refine ⟨post.pc,post.ctl,state.data.keep (pair_wide i post.ram),?_,?_,?_,by rw [Array.size_push,state.count],
          bound_push a _ _ state.bound (merkle_lt y),fun _ h=>post.last h⟩
 · intro k hk;exact open_after_pair i ⟨k,by omega⟩ _ post.ram (state.opened k hk)
 · intro k lower upper
   exact bank_unchanged i ⟨k,by omega⟩ (by dsimp;omega) post.ram _ _
    (state.old k (by omega) upper)
 · intro k hk nz
   by_cases eq:k=i.val
   · subst k
     have read:valAt (a.push (project true y)) i.val=project true y:=by unfold valAt;rw [Array.getElem?_push,if_pos state.count.symm];rfl
     rw [read];exact post.slot nz
   · have read:valAt (a.push (project true y)) k=valAt a k:=by simp [valAt,Array.getElem?_push,state.count,eq]
     rw [read];exact bank_unchanged i ⟨k,by omega⟩ eq post.ram true _ (state.new k (by omega) nz)

structure LayerAt (d:Decoded) (j remaining:Nat) (v:Array Nat) (saved:Saved) (s:MachineState) : Prop where
 pc:s.pc=0x343c#64
 fixed:Fixed s
 remain:s.getReg .x30=w remaining
 fields:Fields s d
 opens:SavedAt s (49+j) saved
 values:∀k,k<2^remaining→NodeMem s (bank k) (decide (0<j)) (valAt v k)
 bound:0 < j → BoundArray v (2^128)

theorem Inventory.next {d:Decoded} {v a:Array Nat} {saved:Saved} {j n:Nat} {x:BitVec 256} {s:MachineState}
 (pr:Inventory d v saved j n (2^n) a x s) (nz:0<n):LayerAt d (j+1) n a saved s:=by
 refine ⟨?_,pr.ctl.toFixed,pr.ctl.remainder,pr.data,?_,?_,fun _=>pr.bound⟩
 · rw [pr.pc];simp [cursorPC,Nat.ne_of_gt nz]
 · simpa only [Nat.add_assoc] using pr.opened
 · intro k hk;simpa using pr.new k hk nz
#print axioms Inventory.advance
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def more (d:Decoded) (v:Array Nat) (saved:Saved) (j:Nat):Saved:=(49+j,valAt v (sibling d.owner j))::saved
theorem start_layer (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (s:MachineState)
 (height:j.val+(n.val+1)=3+d.route.toNat) (own:d.owner<2^(3+d.route.toNat)) (pr:LayerAt d j.val (n.val+1) v saved s):
 ∃t,Steps signImage s 26 32 t ∧ Inventory d v (more d v saved j.val) j.val n.val 0 #[] 0 t ∧ Wide s t := by
 have cap : 3+d.route.toNat<5:=by cases d.route <;>decide
 have ncap:2^(n.val+1)≤16:=(show ∀n:Fin 4,2^(n.val+1)≤16 by decide) n
 have boundH:2^(3+d.route.toNat)≤16:=by cases d.route <;>decide
 let o:Fin 16:=⟨d.owner,by omega⟩
 have off:sibling d.owner j.val<2^(n.val+1):=by
   have ck : ∀j n:Fin 4,∀o:Fin 16,o.val<2^(j.val+(n.val+1)) → sibling o.val j.val<2^(n.val+1):=by decide +kernel
   apply ck j n o;rw [height];exact own
 let z:Fin 16:=⟨sibling d.owner j.val,by omega⟩
 obtain ⟨a,A,pa,fa,an,ah,al,ao,ma⟩:=read_header s pr.pc pr.fixed (3+d.route.toNat) n.val d.owner o.isLt pr.remain cap pr.fields.height pr.fields.owner
 obtain ⟨B,pb,src,dst,rb,mb⟩:=level_address a pa fa j n o ao an (by rw [height];exact ah)
 let b:=Forest.SignerTop.Block.b3448 a
 have fb:Fixed b:=fa.keep (by intro k hk;apply rb;revert hk;cases k <;>decide)
 have valb:NodeMem b (bank z.val) (decide (0<j.val)) (valAt v z.val):=
    node_at_keep s b _ _ _ (pr.values _ off) (fun _=>(mb _).trans (ma _))
 obtain ⟨C,pc,cn,ci,ct,vout,rc,mc⟩:=save_sibling b pb fb j n z _ src dst ((rb _ (by decide)).trans an) valb
 let t:=Forest.SignerTop.Joined.b346c b
 have same:MemEqOutside (slotRange j.val) s t:=fun q h=>(mc q h).trans ((mb q).trans (ma q))
 have wide:=slot_wide j same
 have fc:Fixed t:=fb.keep (by intro k hk;apply rc;revert hk;cases k <;>decide)
 have count:Control (j.val+(n.val+1)) n.val 0 t:=⟨fc,
   by rw [height];exact (rc _ (by decide)).trans ((rb _ (by decide)).trans ah),
   (rc _ (by decide)).trans ((rb _ (by decide)).trans al),cn,ct,ci⟩
 have size:0<2^n.val:=Nat.two_pow_pos _
 refine ⟨t,(A.trans B).trans C,⟨?_,count,pr.fields.keep wide,?_,?_,?_,rfl,bound_empty _ (by decide),?_⟩,wide⟩
 · unfold cursorPC;rw [if_neg (Nat.ne_of_lt size)];exact pc
 · intro k hk
   by_cases e:k=49+j.val
   · subst k
     have eq:savedValue (more d v saved j.val) (49+j.val)=valAt v z.val:=by simp [savedValue,more,z]
     rw [eq];exact node_open _ _ _ vout
   · have eq:savedValue (more d v saved j.val) k=savedValue saved k:=by simp [savedValue,more,Ne.symm e]
     rw [eq];have hj:=j.isLt
     exact open_after_slot j ⟨k,by omega⟩ e _ same (pr.opens k (by omega))
 · intro k _ hk;exact bank_after_slot j ⟨k,by omega⟩ same _ _ (pr.values k hk)
 · intro k hk;omega
 · intro impossible;omega
#print axioms start_layer
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerTop.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Outer Verify.Projection OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem pair_run (s:MachineState) (p:s.pc=0x34ac#64) (j n:Fin 4) (i:Fin 8) (room:i.val<2^n.val)
 (ctl:Control (j.val+(n.val+1)) n.val i.val s) (pos x y:Nat) (loc:s.getMem 0x1b00d8#64=w pos)
 (xb:0<j.val → x<2^128) (yb:0<j.val → y<2^128)
 (l:NodeMem s (bank (2*i.val)) (decide (0<j.val)) x) (r:NodeMem s (bank (2*i.val+1)) (decide (0<j.val)) y):
 SimRun signImage s (qQuery (nodeQuery pos (20+256*n.val+4096*i.val) x y (decide (0<j.val)))) 80
 (fun t ans fee=> PairDone s t (j.val+(n.val+1)) n.val i.val ans ∧ fee.steps≤fee.cycles ∧ fee.cycles≤250 ∧ fee.calls=1 ∧ fee.blocks=1) := by
 let h:=j.val+(n.val+1)
 have flag:(s.getReg .x28==s.getReg .x29)=(!decide (0<j.val)):=by
  rw [ctl.level,ctl.height]
  exact (show ∀j n:Fin 4,(w (n.val+1)==w (j.val+(n.val+1)))=(!decide (0<j.val)) by decide +kernel) j n
 have e:=issue s p ctl.toFixed n i pos x y _ (fun b=>xb (of_decide_eq_true b)) (fun b=>yb (of_decide_eq_true b)) ctl.index ctl.tag loc flag l r
 apply (e.then_steps_var (M:=38) (Q:=(fun t ans fee=>PairDone s t h n.val i.val ans ∧ fee.steps≤fee.cycles ∧ fee.cycles≤250 ∧ fee.calls=1 ∧ fee.blocks=1)) ?_)
 rintro a ans fee ⟨pc,raw,ra,addr,ma,rfl⟩ _
 have ca:=ctl.keep ra
 obtain ⟨A,pb,last,recv,rr,mr⟩:=receive a pc ca.stack n ca.remainder ans raw
 let b:=b3554 a
 have rab:RegsPreserved queryClobber s b:=ra.trans rr (by decide) (by decide)
 have cb:=ctl.keep rab
 have mf:MemEqOutside (pairRanges i.val) s b:=(hash_foot i.val ma).trans (last_foot i.val mr)
 by_cases zero:n.val=0
 · have iz:i.val=0:=by simpa [zero] using room
   have count:b.getReg .x31=0#64:=by rw [cb.index,iz]
   obtain ⟨t,B,pt,it,rt,mt⟩:=last_jump b (by rw [if_pos zero] at pb;exact pb) count
   have ic:t.getReg .x31=w (i.val+1):=by rw [iz];exact it
   have endreg:RegsPreserved pairChanges s t:=rab.trans rt (by decide) (by decide)
   have done:PairDone s t h n.val i.val ans:=⟨by simpa [nextPC,zero,iz] using pt,ctl.increment endreg ic,fun q hq=>(mt q).trans (mf q hq),
    fun bad=>by omega,fun _ k=>(mt _).trans (last k)⟩
   refine ⟨11,11,t,by decide,A.trans B,done,?_,?_,rfl,rfl⟩ <;>fin_cases j <;>decide
 · have posn:0<n.val:=Nat.pos_of_ne_zero zero
   obtain ⟨t,k,B,le,hs⟩:=interior b (by rw [if_neg zero] at pb;exact pb) h n i posn room cb ((rr _ (by decide)).trans addr) ans recv
   refine ⟨9+k,9+(k+15),t,by omega,A.trans B,⟨hs.pc,hs.ctl,mf.trans hs.ram,hs.slot,hs.last⟩,?_,?_,rfl,rfl⟩
   all_goals simp only [ExecCost.add,show ORACLE_QUERY_RISCV_CYCLES=130 by rfl];cases decide (0<j.val) <;>simp <;>omega
#print axioms pair_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev Child := Array Nat × BitVec 256
abbrev queryAt (d:Decoded) (v:Array Nat) (j n i:Nat) : Query :=nodeQuery (F5Caps2833.Address.flat d.position)
 (20+256*n+4096*i) (valAt v (2*i)) (valAt v (2*i+1)) (decide (0<j))
def pairStep (d:Decoded) (v:Array Nat) (j n:Nat) (a:Child) (i:Nat):OracleComp HashSpec Child:=do
 let x ← HashSpec.query (queryAt d v j n i)
 pure (a.1.push (project true x),x)
def pairs (d:Decoded) (v:Array Nat) (j n k:Nat):OracleComp HashSpec Child:=
 (List.range k).foldlM (pairStep d v j n) (#[],0)
theorem pairs_next (d:Decoded) (v:Array Nat) (j n k:Nat):
 pairs d v j n (k+1)=pairs d v j n k >>= fun a=>pairStep d v j n a k:=by
 simp [pairs,List.range_succ,List.foldlM_append]
structure Bill (q ceiling:Nat) (c:ExecCost):Prop where
 order:c.steps≤c.cycles
 bound:c.cycles≤ceiling
 calls:c.calls=q
 blocks:c.blocks=q
theorem Bill.add {q n r m:Nat} {a b:ExecCost} (x:Bill q n a) (y:Bill r m b):Bill (q+r) (n+m) (a.add b):=
 ⟨Nat.add_le_add x.order y.order,Nat.add_le_add x.bound y.bound,by simp [ExecCost.add,x.calls,y.calls],by simp [ExecCost.add,x.blocks,y.blocks]⟩
theorem single (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (k:Fin 8) (s:MachineState) (a:Child)
 (room:k.val<2^n.val) (inv:Inventory d v saved j.val n.val k.val a.1 a.2 s) (vb:0<j.val → BoundArray v (2^128)):
 SimRun signImage s (pairStep d v j.val n.val a k.val) 80
 (fun t ans fee=>Inventory d v saved j.val n.val (k.val+1) ans.1 ans.2 t ∧ Wide s t ∧ Bill 1 250 fee):=by
 have p:s.pc=0x34ac#64:=by rw [inv.pc];exact if_neg (Nat.ne_of_lt room)
 have bnd:2*k.val+1<2^(n.val+1):=by rw [pow_succ];omega
 have E:=pair_run s p j n k room inv.ctl _ _ _ inv.data.pos (fun h=>vb h _) (fun h=>vb h _)
   (inv.old _ (by omega) (by omega)) (inv.old _ (by omega) bnd)
 let fn:BitVec 256→Child:=fun y=>(a.1.push (project true y),y)
 have eq:pairStep d v j.val n.val a k.val=fn <$> qQuery (queryAt d v j.val n.val k.val):=by
   rw [map_eq_bind_pure_comp];rfl
 rw [eq]
 apply (SimRun.map fn E).conseq le_rfl
 rintro t ans fee ⟨y,⟨endp,ord,cycles,calls,blocks⟩,rfl⟩ _
 exact ⟨inv.advance j n k endp,pair_wide k endp.ram,ord,cycles,calls,blocks⟩

theorem fold (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (s:MachineState)
 (initial:Inventory d v saved j.val n.val 0 #[] 0 s) (vb:0<j.val → BoundArray v (2^128)) (k:Nat) (bound:k≤2^n.val):
 SimRun signImage s (pairs d v j.val n.val k) (80*k)
 (fun t a fee=> Inventory d v saved j.val n.val k a.1 a.2 t ∧ Wide s t ∧ Bill k (250*k) fee):=by
 induction k with
 |zero=>
   apply (SimRun.of_steps_val ((#[],0):Child) (Steps.refl (image:=signImage) s)).conseq (by decide)
   rintro t a c ⟨rfl,rfl,rfl⟩ _
   exact ⟨initial,MemEqOutside.refl _ _,by constructor <;>decide⟩
 |succ k ih=>
   have room:k<2^n.val:=by omega
   have cap:2^n.val≤8:=(show ∀z:Fin 4,2^z.val≤8 by decide) n
   let i:Fin 8:=⟨k,by omega⟩
   rw [pairs_next]
   have left:=ih (by omega)
   have combined:=left.bind (P₂:=fun t _ _ u (a:Child) c=>Inventory d v saved j.val n.val (k+1) a.1 a.2 u ∧ Wide t u ∧ Bill 1 250 c)
     (fun t a c pr _=>single d v saved j n i t a room pr.1 vb)
   apply combined.conseq (by omega)
   rintro u a c ⟨t,z,c1,c2,⟨_,m1,p1⟩,_,⟨out,m2,p2⟩,_,rfl⟩ _
   exact ⟨out,m1.trans m2,by simpa only [Nat.mul_succ] using p1.add p2⟩
#print axioms fold
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem single_bounded (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (k:Fin 8) (s:MachineState) (a:Child)
 (room:k.val<2^n.val) (ab:BoundArray a.1 mLimit) (inv:Inventory d v saved j.val n.val k.val a.1 a.2 s) (vb:0<j.val → BoundArray v (2^128)):
 SimRun signImage s (pairStep d v j.val n.val a k.val) 80
 (fun t ans fee=>Inventory d v saved j.val n.val (k.val+1) ans.1 ans.2 t ∧ BoundArray ans.1 mLimit ∧ Wide s t ∧ Bill 1 250 fee):=by
 have p:s.pc=0x34ac#64:=by rw [inv.pc];exact if_neg (Nat.ne_of_lt room)
 have bnd:2*k.val+1<2^(n.val+1):=by rw [pow_succ];omega
 have E:=pair_run s p j n k room inv.ctl _ _ _ inv.data.pos (fun h=>vb h _) (fun h=>vb h _)
   (inv.old _ (by omega) (by omega)) (inv.old _ (by omega) bnd)
 let fn:BitVec 256→Child:=fun y=>(a.1.push (project true y),y)
 have eq:pairStep d v j.val n.val a k.val=fn <$> qQuery (queryAt d v j.val n.val k.val):=by
   rw [map_eq_bind_pure_comp];rfl
 rw [eq]
 apply (SimRun.map fn E).conseq le_rfl
 rintro t ans fee ⟨y,⟨endp,ord,cycles,calls,blocks⟩,rfl⟩ _
 exact ⟨inv.advance j n k endp,bound_push _ _ _ ab (project_lt true y),pair_wide k endp.ram,ord,cycles,calls,blocks⟩

theorem fold_bounded (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (s:MachineState)
 (initial:Inventory d v saved j.val n.val 0 #[] 0 s) (vb:0<j.val → BoundArray v (2^128)) (k:Nat) (bound:k≤2^n.val):
 SimRun signImage s (pairs d v j.val n.val k) (80*k)
 (fun t a fee=> Inventory d v saved j.val n.val k a.1 a.2 t ∧ BoundArray a.1 mLimit ∧ Wide s t ∧ Bill k (250*k) fee):=by
 induction k with
 |zero=>
   apply (SimRun.of_steps_val ((#[],0):Child) (Steps.refl (image:=signImage) s)).conseq (by decide)
   rintro t a c ⟨rfl,rfl,rfl⟩ _
   exact ⟨initial,bound_empty _ (by decide),MemEqOutside.refl _ _,by constructor <;>decide⟩
 |succ k ih=>
   have room:k<2^n.val:=by omega
   have cap:2^n.val≤8:=(show ∀z:Fin 4,2^z.val≤8 by decide) n
   let i:Fin 8:=⟨k,by omega⟩
   rw [pairs_next]
   have left:=ih (by omega)
   have combined:=left.bind (P₂:=fun t _ _ u (a:Child) c=>Inventory d v saved j.val n.val (k+1) a.1 a.2 u ∧ BoundArray a.1 mLimit ∧ Wide t u ∧ Bill 1 250 c)
     (fun t a c pr _=>single_bounded d v saved j n i t a room pr.2.1 pr.1 vb)
   apply combined.conseq (by omega)
   rintro u a c ⟨t,z,c1,c2,⟨_,_,m1,p1⟩,_,⟨out,ab,m2,p2⟩,_,rfl⟩ _
   exact ⟨out,ab,m1.trans m2,by simpa only [Nat.mul_succ] using p1.add p2⟩
#print axioms fold_bounded
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev askM (q:Query):OracleComp HashSpec (BitVec 256):=HashSpec.query q
theorem unfold_top (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Nat):
 topBuild askM d j v saved (n+1)=pairs d v j n (2^n) >>= fun a=>
   if n=0 then pure (a.2,more d v saved j) else topBuild askM d (j+1) a.1 (more d v saved j) n := rfl
structure Finished (d:Decoded) (s:MachineState) (x:BitVec 256×Saved):Prop where
 pc:s.pc=0x35f0#64
 stack:s.getReg .x2=sp
 ok:s.getReg .x10=0#64
 claim:Claim s x.1
 saved:SavedAt s (52+d.route.toNat) x.2

theorem level (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (s:MachineState)
 (height:j.val+(n.val+1)=3+d.route.toNat) (own:d.owner<2^(3+d.route.toNat)) (pr:LayerAt d j.val (n.val+1) v saved s):
 SimRun signImage s (pairs d v j.val n.val (2^n.val)) (26+80*2^n.val)
  (fun t a fee=>Inventory d v (more d v saved j.val) j.val n.val (2^n.val) a.1 a.2 t ∧
   Wide s t ∧ Bill (2^n.val) (32+250*2^n.val) fee) :=by
 obtain ⟨t,A,start,w⟩:=start_layer d v saved j n s height own pr
 have h:=fold d v _ j n t start pr.bound _ le_rfl
 apply (SimRun.steps_then A h).conseq le_rfl
 rintro u a c ⟨c',⟨out,wide,bl⟩,_,rfl⟩ _
 exact ⟨out,w.trans wide,by simpa only [Nat.zero_add] using (show Bill 0 32 ⟨26,32,0,0⟩ from ⟨by decide,le_rfl,rfl,rfl⟩).add bl⟩

theorem finish (d:Decoded) (v:Array Nat) (saved:Saved) (j:Nat) (s:MachineState) (a:Child)
 (height:j+1=3+d.route.toNat) (pr:Inventory d v saved j 0 1 a.1 a.2 s):
 SimRun signImage s (pure (a.2,saved)) 9
 (fun t out fee=>Finished d t out ∧ Wide s t ∧ Bill 0 9 fee) :=by
 have pc:s.pc=0x35cc#64:=pr.pc
 obtain ⟨A,pt,st,flag,claim,mem⟩:=save_claim s pc pr.ctl.toHeader a.2 (pr.last rfl rfl)
 apply (SimRun.of_steps_val (a.2,saved) A).conseq le_rfl
 rintro t out c ⟨rfl,rfl,rfl⟩ _
 refine ⟨⟨pt,st,flag,claim,?_⟩,claim_wide mem,by constructor <;>decide⟩
 intro k hk
 apply opened_keep k _ (pr.opened k (by omega))
 have lim:k<53:=by cases e:d.route <;>simp [e] at hk <;>omega
 intro a;apply mem
 exact (show ∀k:Fin 53,∀a:Fin 3,∀b∈([(0x1080,0x10a0)]:List (Nat×Nat)),
   (openBase k.val+w (8*a.val)).toNat<b.1 ∨ b.2≤(openBase k.val+w (8*a.val)).toNat by decide +kernel) ⟨k,lim⟩ a

def gas (n:Nat):Nat:=26*n+80*(2^n-1)+9
def feeCap (n:Nat):Nat:=32*n+250*(2^n-1)+9
def post (d:Decoded) (s:MachineState) (n:Nat) (t:MachineState) (out:BitVec 256×Saved) (fee:ExecCost):Prop:=
 Finished d t out ∧ Wide s t ∧ Bill (2^n-1) (feeCap n) fee

theorem levels (d:Decoded) (own:d.owner<2^(3+d.route.toNat)) (n:Nat) :
 ∀(j:Nat)(v:Array Nat)(saved:Saved)(s:MachineState),0<n→j+n=3+d.route.toNat→LayerAt d j n v saved s→
 SimRun signImage s (topBuild askM d j v saved n) (gas n) (post d s n) :=by
 induction n with
 |zero=>intro j v saved s z;omega
 |succ n ih=>
  intro j v saved s _ height pr
  have max:3+d.route.toNat≤4:=by cases d.route <;>decide
  let jf:Fin 4:=⟨j,by omega⟩
  let nf:Fin 4:=⟨n,by omega⟩
  let outSaved:=more d v saved j
  have L:=level d v saved jf nf s height own pr
  rw [unfold_top]
  have rest (t:MachineState) (a:Child) (inv:Inventory d v outSaved j n (2^n) a.1 a.2 t):
    SimRun signImage t (if n=0 then pure (a.2,outSaved) else topBuild askM d (j+1) a.1 outSaved n) (gas n) (post d t n) :=by
    by_cases zero:n=0
    · subst n;rw [if_pos rfl];exact finish d v outSaved j t a height inv
    · rw [if_neg zero];exact ih (j+1) a.1 outSaved t (by omega) (by omega) (inv.next (by omega))
  have C:=L.bind (P₂:=fun t _ _ u out c=>post d t n u out c) (fun t a c h _=>rest t a h.1)
  have positive:=Nat.two_pow_pos n
  apply C.conseq (by change 26+80*2^n+gas n≤gas (n+1);unfold gas;rw [pow_succ];omega)
  rintro t out c ⟨u,a,c1,c2,⟨_,m1,p1⟩,_,⟨done,m2,p2⟩,_,rfl⟩ _
  refine ⟨done,m1.trans m2,?_⟩
  have sum:=p1.add p2
  have q:2^nf.val+(2^n-1)=2^(n+1)-1:=by change 2^n+(2^n-1)=_;rw [pow_succ];omega
  have f:32+250*2^nf.val+feeCap n=feeCap (n+1):=by change 32+250*2^n+feeCap n=_;unfold feeCap;rw [pow_succ];omega
  rwa [q,f] at sum
#print axioms levels
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem level_bounded (d:Decoded) (v:Array Nat) (saved:Saved) (j n:Fin 4) (s:MachineState)
 (height:j.val+(n.val+1)=3+d.route.toNat) (own:d.owner<2^(3+d.route.toNat)) (pr:LayerAt d j.val (n.val+1) v saved s):
 SimRun signImage s (pairs d v j.val n.val (2^n.val)) (26+80*2^n.val)
  (fun t a fee=>Inventory d v (more d v saved j.val) j.val n.val (2^n.val) a.1 a.2 t ∧ BoundArray a.1 mLimit ∧
   Wide s t ∧ Bill (2^n.val) (32+250*2^n.val) fee) :=by
 obtain ⟨t,A,start,w⟩:=start_layer d v saved j n s height own pr
 have h:=fold_bounded d v _ j n t start pr.bound _ le_rfl
 apply (SimRun.steps_then A h).conseq le_rfl
 rintro u a c ⟨c',⟨out,ab,wide,bl⟩,_,rfl⟩ _
 exact ⟨out,ab,w.trans wide,by simpa only [Nat.zero_add] using (show Bill 0 32 ⟨26,32,0,0⟩ from ⟨by decide,le_rfl,rfl,rfl⟩).add bl⟩


def OpenBounds (k:Nat) (saved:Saved):Prop:=∀i,i<k → savedValue saved i < limitAt i
def RowBounds (j:Nat) (v:Array Nat):Prop:=BoundArray v (if j=0 then cLimit else mLimit)
theorem more_bounded (d:Decoded) (v:Array Nat) (saved:Saved) (j:Nat) (row:RowBounds j v)
 (openings:OpenBounds (49+j) saved):OpenBounds (49+j+1) (more d v saved j):=by
 intro k hk
 by_cases eq:k=49+j
 · subst k
   have hv:=row (sibling d.owner j)
   change valAt v (sibling d.owner j)<(if j=0 then cLimit else mLimit) at hv
   have val:savedValue (more d v saved j) (49+j)=valAt v (sibling d.owner j):=by simp [savedValue,more]
   rw [val];by_cases z:j=0
   · subst j;exact hv
   · have ha:¬49+j<50:=by omega
     simpa [limitAt,ha,z] using hv
 · have e:savedValue (more d v saved j) k=savedValue saved k:=by simp [savedValue,more,Ne.symm eq]
   rw [e];exact openings k (by omega)
theorem levels_bounded (d:Decoded) (own:d.owner<2^(3+d.route.toNat)) (n:Nat) :
 ∀(j:Nat)(v:Array Nat)(saved:Saved)(s:MachineState),0<n→j+n=3+d.route.toNat→LayerAt d j n v saved s→RowBounds j v→OpenBounds (49+j) saved→
 SimRun signImage s (topBuild askM d j v saved n) (gas n) (fun t out c=>post d s n t out c ∧ OpenBounds (52+d.route.toNat) out.2) :=by
 induction n with
 |zero=>intro j v saved s z;omega
 |succ n ih=>
  intro j v saved s _ height pr vb ob
  have max:3+d.route.toNat≤4:=by cases d.route <;>decide
  let jf:Fin 4:=⟨j,by omega⟩
  let nf:Fin 4:=⟨n,by omega⟩
  let outSaved:=more d v saved j
  have L:=level_bounded d v saved jf nf s height own pr
  rw [unfold_top]
  have moreOK:=more_bounded d v saved j vb ob
  have rest (t:MachineState) (a:Child) (inv:Inventory d v outSaved j n (2^n) a.1 a.2 t) (ab:BoundArray a.1 mLimit):
    SimRun signImage t (if n=0 then pure (a.2,outSaved) else topBuild askM d (j+1) a.1 outSaved n) (gas n) (fun u out c=>post d t n u out c ∧ OpenBounds (52+d.route.toNat) out.2) :=by
    by_cases zero:n=0
    · subst n;rw [if_pos rfl];apply (SimRun.of_steps_val (a.2,outSaved) (save_claim t inv.pc inv.ctl.toHeader a.2 (inv.last rfl rfl)).1).conseq le_rfl
      rintro u out c ⟨rfl,rfl,rfl⟩ _
      obtain ⟨A,pt,st,flag,claim,mem⟩:=save_claim t inv.pc inv.ctl.toHeader a.2 (inv.last rfl rfl)
      have oq:49+j+1=52+d.route.toNat:=by omega
      refine ⟨⟨⟨pt,st,flag,claim,?_⟩,claim_wide mem,by constructor <;>decide⟩,by simpa only [←oq] using moreOK⟩
      intro k hk;apply opened_keep _ _ (inv.opened k (by omega));have lim:k<53:=by cases e:d.route <;>simp [e] at hk <;>omega
      intro b;apply mem
      exact (show ∀k:Fin 53,∀a:Fin 3,∀b∈([(0x1080,0x10a0)]:List (Nat×Nat)),(openBase k.val+w (8*a.val)).toNat<b.1 ∨ b.2≤(openBase k.val+w (8*a.val)).toNat by decide +kernel) ⟨k,lim⟩ b
    · rw [if_neg zero];exact ih (j+1) a.1 outSaved t (by omega) (by omega) (inv.next (by omega)) (by simpa [RowBounds] using ab) (by simpa [Nat.add_assoc] using moreOK)
  have C:=L.bind (P₂:=fun t _ _ u out c=>post d t n u out c ∧ OpenBounds (52+d.route.toNat) out.2) (fun t a c h _=>rest t a h.1 h.2.1)
  have positive:=Nat.two_pow_pos n
  apply C.conseq (by change 26+80*2^n+gas n≤gas (n+1);unfold gas;rw [pow_succ];omega)
  rintro t out c ⟨u,a,c1,c2,⟨_,_,m1,p1⟩,_,⟨⟨done,m2,p2⟩,ob'⟩,_,rfl⟩ _
  refine ⟨⟨done,m1.trans m2,?_⟩,ob'⟩
  have sum:=p1.add p2
  have q:2^nf.val+(2^n-1)=2^(n+1)-1:=by change 2^n+(2^n-1)=_;rw [pow_succ];omega
  have f:32+250*2^nf.val+feeCap n=feeCap (n+1):=by change 32+250*2^n+feeCap n=_;unfold feeCap;rw [pow_succ];omega
  rwa [q,f] at sum
#print axioms levels_bounded
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleSpec OracleComp
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem run_legal (d:Decoded) (v:Array Nat) (saved:Saved) (s:MachineState)
 (pc:s.pc=0x3410#64) (env:Header s) (data:DecodedState s d) (own:d.owner<2^(3+d.route.toNat))
 (bankIn:∀i,i<2^(3+d.route.toNat)→NodeMem s (bank i) false (valAt v i))
 (opened:SavedAt s 49 saved) (rowsBound:BoundArray v cLimit) (priorBound:OpenBounds 49 saved):
 SimRun signImage s (topBuild askM d 0 v saved (3+d.route.toNat)) (11+gas (3+d.route.toNat))
 (fun t out c=>Finished d t out ∧ Wide s t ∧ Bill (2^(3+d.route.toNat)-1) (11+feeCap (3+d.route.toNat)) c ∧ OpenBounds (52+d.route.toNat) out.2) := by
 let n:=3+d.route.toNat
 obtain ⟨a,A,pa,fix,an,mem⟩:=enter s pc env d.route data.height
 have same:Wide s a:=fun q _=>mem q
 have initial:LayerAt d 0 n v saved a:=by
  refine ⟨pa,fix,an,(Fields.of_decoded data).keep same,?_,?_,by omega⟩
  · intro k hk;exact opened_keep k _ (opened k hk) (fun _=>mem _)
  · intro k hk;exact node_at_keep s a _ _ _ (bankIn k hk) (fun _=>mem _)
 have E:=levels_bounded d own n 0 v saved a (by unfold n;omega) (Nat.zero_add _) initial rowsBound priorBound
 apply (SimRun.steps_then A E).conseq le_rfl
 rintro t out c ⟨c',⟨⟨done,m,p⟩,ob⟩,_,rfl⟩ _
 exact ⟨done,same.trans m,by simpa only [Nat.zero_add] using (show Bill 0 11 ⟨11,11,0,0⟩ from ⟨le_rfl,le_rfl,rfl,rfl⟩).add p,ob⟩

#print axioms run_legal
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem internal_projection (s:MachineState) (n:Fin 5) (pc:s.pc=0x3a60#64) (sp:s.getReg .x2=scratch n)
 (factor:s.getReg .x23=22193#64) (raw:BitVec 256)
 (h0:s.getMem (addr n 96)=wordAt raw 0)
 (h1:s.getMem (addr n 104)=wordAt raw 1)
 (h2:s.getMem (addr n 112)=wordAt raw 2)
 (h3:s.getMem (addr n 120)=wordAt raw 3) (out:s.getMem (addr n 32)=w (dest n)):
 let t:=internalProj s
 Steps signImage s 12 24 t ∧ t.pc=0x3a90#64 ∧ t.getReg .x15=w (dest n) ∧
 t.getReg .x13=wordAt raw 0 ∧ t.getReg .x14=wordAt raw 1 ∧ t.getReg .x10=residue (wordAt raw 2) (wordAt raw 3) ∧
 RegsPreserved changed s t ∧ ∀q,t.getMem q=s.getMem q := by
 refine ⟨internalProj_steps s pc ?_,rfl,?_,?_,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
 · let facts (j:Fin 5):SignerTop.Facts:=[(.x2,scratch j)]
   have cert:∀j:Fin 5,internalProjSym.res.st.obl.all (SignerTop.checkOb (facts j))=true:=by decide +kernel
   exact SignerTop.valid s _ (SignerTop.holds_cons sp (SignerTop.holds_nil _)) _ (cert n)
 all_goals simp only [internalProj,Result.toState_getReg,internalProjSym.res,RegFile.get,E.eval,BinOp.eval,sp,factor,Addr.eval,addr] at *
 all_goals first|exact out|exact h0|exact h1|(rw [h2,h3];unfold residue;rw [BitVec.add_comm])

theorem internal_store (s:MachineState) (n:Fin 5) (pc:s.pc=0x3a90#64) (d:s.getReg .x15=w (dest n))
 (mask:s.getReg .x21=0x1ffffffffffff#64) (raw:BitVec 256)
 (h0:s.getReg .x13=wordAt raw 0) (h1:s.getReg .x14=wordAt raw 1) (hq:s.getReg .x10=residue (wordAt raw 2) (wordAt raw 3)):
 let t:=internalOut s
 Steps signImage s 9 9 t ∧ t.pc=0x3d14#64 ∧ NodeAt t (w (dest n)) (project false raw) ∧
 RegsPreserved changed s t ∧ MemEqOutside (outFrame n) s t := by
 refine ⟨internalOut_steps s pc ?_,rfl,?_,SymState.regsPreserved (by decide) s _,?_⟩
 · let facts (j:Fin 5):SignerTop.Facts:=[(.x15,w (dest j))]
   have cert:∀j:Fin 5,internalOutSym.res.st.obl.all (SignerTop.checkOb (facts j))=true:=by decide +kernel
   exact SignerTop.valid s _ (SignerTop.holds_cons d (SignerTop.holds_nil _)) _ (cert n)
 · obtain ⟨low,middle,high⟩:=projected_chain raw
   unfold NodeAt
   constructor
   · simp [internalOut,Result.toState_getMem,internalOutSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d,h0,h1,hq,mask] <;>exact low
   constructor
   · simp [internalOut,Result.toState_getMem,internalOutSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d,h0,h1,hq,mask] <;>exact middle
   · simp [internalOut,Result.toState_getMem,internalOutSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d,h0,h1,hq,mask] <;>exact high
 · let facts (j:Fin 5):SignerTop.Facts:=[(.x15,w (dest j))]
   have cert:∀j:Fin 5,internalOutSym.res.st.mem.all (SignerTop.inRange (facts j) (dest j) (dest j+24))=true:=by decide +kernel
   exact SignerTop.store_frame _ (SignerTop.holds_cons d (SignerTop.holds_nil _)) _ _ _ (cert n)
#print axioms internal_projection
#print axioms internal_store
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem leaf_projection (s:MachineState) (n:Fin 5) (pc:s.pc=0x3cc8#64) (sp:s.getReg .x2=scratch n)
 (factor:s.getReg .x23=22193#64) (raw:BitVec 256)
 (h0:s.getMem (addr n 200)=wordAt raw 0)
 (h1:s.getMem (addr n 208)=wordAt raw 1)
 (h2:s.getMem (addr n 216)=wordAt raw 2)
 (h3:s.getMem (addr n 224)=wordAt raw 3) (out:s.getReg .x19=w (dest n)):
 let t:=leafProj s
 Steps signImage s 11 23 t ∧ t.pc=0x3cf4#64 ∧ t.getReg .x19=w (dest n) ∧
 t.getReg .x13=wordAt raw 0 ∧ t.getReg .x14=wordAt raw 1 ∧ t.getReg .x10=residue (wordAt raw 2) (wordAt raw 3) ∧
 RegsPreserved changed s t ∧ ∀q,t.getMem q=s.getMem q := by
 refine ⟨leafProj_steps s pc ?_,rfl,?_,?_,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
 · let facts (j:Fin 5):SignerTop.Facts:=[(.x2,scratch j)]
   have cert:∀j:Fin 5,leafProjSym.res.st.obl.all (SignerTop.checkOb (facts j))=true:=by decide +kernel
   exact SignerTop.valid s _ (SignerTop.holds_cons sp (SignerTop.holds_nil _)) _ (cert n)
 all_goals simp only [leafProj,Result.toState_getReg,leafProjSym.res,RegFile.get,E.eval,BinOp.eval,sp,factor,Addr.eval,addr] at *
 all_goals first|exact out|exact h0|exact h1|(rw [h2,h3];unfold residue;rw [BitVec.add_comm])

theorem leaf_store (s:MachineState) (n:Fin 5) (pc:s.pc=0x3cf4#64) (d:s.getReg .x19=w (dest n))
 (mask:s.getReg .x21=0x1ffffffffffff#64) (raw:BitVec 256)
 (h0:s.getReg .x13=wordAt raw 0) (h1:s.getReg .x14=wordAt raw 1) (hq:s.getReg .x10=residue (wordAt raw 2) (wordAt raw 3)):
 let t:=leafOut s
 Steps signImage s 8 8 t ∧ t.pc=0x3d14#64 ∧ NodeAt t (w (dest n)) (project false raw) ∧
 RegsPreserved changed s t ∧ MemEqOutside (outFrame n) s t := by
 refine ⟨leafOut_steps s pc ?_,rfl,?_,SymState.regsPreserved (by decide) s _,?_⟩
 · let facts (j:Fin 5):SignerTop.Facts:=[(.x19,w (dest j))]
   have cert:∀j:Fin 5,leafOutSym.res.st.obl.all (SignerTop.checkOb (facts j))=true:=by decide +kernel
   exact SignerTop.valid s _ (SignerTop.holds_cons d (SignerTop.holds_nil _)) _ (cert n)
 · obtain ⟨low,middle,high⟩:=projected_chain raw
   unfold NodeAt
   constructor
   · simp [leafOut,Result.toState_getMem,leafOutSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d,h0,h1,hq,mask] <;>exact low
   constructor
   · simp [leafOut,Result.toState_getMem,leafOutSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d,h0,h1,hq,mask] <;>exact middle
   · simp [leafOut,Result.toState_getMem,leafOutSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d,h0,h1,hq,mask] <;>exact high
 · let facts (j:Fin 5):SignerTop.Facts:=[(.x19,w (dest j))]
   have cert:∀j:Fin 5,leafOutSym.res.st.mem.all (SignerTop.inRange (facts j) (dest j) (dest j+24))=true:=by decide +kernel
   exact SignerTop.store_frame _ (SignerTop.holds_cons d (SignerTop.holds_nil _)) _ _ _ (cert n)
#print axioms leaf_projection
#print axioms leaf_store
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def reqFacts (j:Fin 5):SignerTop.Facts:=[(.x2,scratch j),(.x22,0x1b00d8#64)]
def found (f:SignerTop.Facts) (q:Word) : SymMem → Nat → Bool
 | [],_=>false
 | (k,_)::_,0=>SignerTop.addrValue f k==some q
 | (k,_)::tail,i+1=>((SignerTop.addrValue f k).any (· != q)) && found f q tail i
def indexed : SymMem → Nat → E
 | [],_=>.c 0
 | (_,v)::_,0=>v
 | _::tail,i+1=>indexed tail i

theorem read_sound (s:MachineState) (f:SignerTop.Facts) (h:SignerTop.Holds s f) (q:Word) :
 ∀xs i,found f q xs i=true→memEval s xs q=(indexed xs i).eval s := by
 intro xs
 induction xs with
 | nil=>simp [found]
 | cons kv tail ih=>
  obtain ⟨k,v⟩:=kv
  intro i hit
  cases i with
  | zero=>
   have a:SignerTop.addrValue f k=some q:=by simpa [found] using hit
   simp [memEval,SignerTop.addr_sound s f h k q a,indexed]
  | succ i=>
   have both:((SignerTop.addrValue f k).any (· != q))=true ∧ found f q tail i=true := by simpa only [found,Bool.and_eq_true] using hit
   cases e:SignerTop.addrValue f k with
   | none=>simp [e] at both
   | some a=>
    have ne:a≠q:=by simpa [e] using both.1
    simp [memEval,SignerTop.addr_sound s f h k a e,Ne.symm ne,indexed,ih i both.2]

theorem observe {s:MachineState} (n:Fin 5) (sp:s.getReg .x2=scratch n) (ptr:s.getReg .x22=0x1b00d8#64) (r:Result) (off i:Nat) (cert:∀j:Fin 5,found (reqFacts j) (addr j 264+w off) r.st.mem i=true):
 (r.toState s).getMem (addr n 264+w off)=(indexed r.st.mem i).eval s := by
 rw [Result.toState_getMem]
 exact read_sound s _ (SignerTop.holds_cons sp (SignerTop.holds_cons ptr (SignerTop.holds_nil _))) _ _ _ (cert n)

theorem ranges {dst:Nat} (off:dst=96∨dst=200) (n:Fin 5):
 (addr n 264).toNat%8=0 ∧ (addr n 264).toNat+64≤MEMORY_BYTES ∧ (addr n dst).toNat%8=0 ∧
 (addr n dst).toNat+32≤MEMORY_BYTES ∧ (addr n 264).toNat+64<2^64 := by
 rcases off with rfl|rfl <;>fin_cases n <;>decide
#print axioms observe
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end
