import ShrincsGolfCandidate.Caps2833.Signer.Caller.AdvanceABI
import ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
import ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
theorem grind_input {s u t : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey} {ans : TreeResult} {child:Dig}
   (layer : s.getReg .x20=word k.val) (tables : Boot.Tables s p) (h : Output s u sk p k) (tree : Stage.Complete u t p k ans)
   (old : GrindSetup.Message s child) (tweak : s.getReg .x18=word (36+256*k.val)) : GrindSetup.Input t p k child := by
  obtain ⟨pc,ptr,_,quota,bptr,c,ro,_⟩:=reader_full layer tables h tree old tweak
  exact ⟨pc,ptr,c,quota,bptr,ro⟩
theorem safe_quiet (r:Bool) (k:Fin 4) (x:Word)
    (coins:x.toNat<0x11ba0 ∨ 0x11be0≤x.toNat)
    (chain:x.toNat<0x11000 ∨ 0x11810≤x.toNat)
    (stack:x.toNat<0xdffdf0 ∨ (0xdffe70≤x.toNat ∧ x.toNat≠0xdffe78 ∧ x.toNat<0xdfff38) ∨ 0xe00000≤x.toNat) :
    GrindSetup.quiet r k x := by
  have quotas(k:Fin 4) : (0x11ba0≤(LimbDivision.store k).toNat ∧ (LimbDivision.store k).toNat<0x11be0) ∧
                         (0x11ba0≤(LimbDivision.store k+8#64).toNat ∧ (LimbDivision.store k+8#64).toNat<0x11be0) := by fin_cases k <;> decide +kernel
  obtain ⟨l,h⟩:=quotas k
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩
  · intro eq;rw [eq] at coins;omega
  · intro eq;rw [eq] at coins;omega
  · change x.toNat<0xdfff38 ∨ 0xdfff98≤x.toNat;omega
  · intro eq;rw [eq] at stack;change 0xdffe78<0xdffdf0 ∨ (0xdffe70≤0xdffe78 ∧ 0xdffe78≠0xdffe78 ∧ 0xdffe78<0xdfff38) ∨ 0xe00000≤0xdffe78 at stack;omega
  · unfold UnrankCall.outsideArea;omega
  · rintro ⟨j,hj,b,rfl⟩;have sz:=(CopyDigit.sizes r k).2.2;have bj:=b.isLt
    rw [CopyDigit.outVal _ _ (by omega)] at chain;omega
theorem auth_transfer {s t:MachineState} (idx:Nat) (xs:List Nat) (space:idx+xs.length≤38) (old:Heap.material s idx xs)
    (fr:∀x:Word,0x11810≤x.toNat → x.toNat<0x11ba0 → t.getMem x=s.getMem x) : Heap.material t idx xs := by
  induction xs generalizing idx with
  | nil=>trivial
  | cons a xs ih=>
    have lim:idx<38:=by simp at space;omega
    have free(i:Fin 3) : t.getMem (Heap.output idx+word (8*i.val))=s.getMem (Heap.output idx+word (8*i.val)):=by
      have b:=i.isLt
      apply fr <;>simp only [Heap.output,word,←BitVec.ofNat_add,BitVec.toNat_ofNat] <;>rw [Nat.mod_eq_of_lt (by omega)] <;>omega
    have lo:t.getMem (Heap.output idx)=s.getMem (Heap.output idx):=by simpa using free 0
    exact ⟨(Prod.ext lo (Prod.ext (free 1) (free 2))).trans old.1,ih (idx+1) (by simp at space;omega) old.2⟩
theorem from_hit {s u v t:MachineState} {sk:SecretKey} {p:Logical.Position} {k:Fin 4} {old a:Nat} {os:List Nat} {ans:TreeResult} {o:Opening}
    (initial:Caller.Input s sk p k) (tables:Boot.Tables s p) (total:s.getReg .x15=word old) (paid:old≤182)
    (neg:s.getReg .x19=0#64-word k.val) (prep:Caller.Output s u sk p k) (tree:Stage.Complete u v p k ans) (auth:ans.auth=a::os)
    (hit:GrindSetup.Hit v t p k a os o) : Input t sk p k o.counter old a o.outer ans.root := by
  let r:=route p
  have prepTab:=tables_at_call tables prep
  have through(q:Reg)(off:Nat)(hf:Stage.slot q=some off)(keep:q∈GrindSetup.liveRegs) : t.getReg q=u.getReg q := (hit.kept q keep).trans (tree.regs q off hf)
  have st(i:Fin 25)(not1:i.val≠1) : t.getMem (slot (8*i.val))=v.getMem (slot (8*i.val)) := by
    apply hit.frame;apply safe_quiet
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> first | contradiction | decide +kernel
  have held(i:Fin 17)(not1:i.val≠1) : t.getMem (slot (8*i.val))=u.getMem (slot (8*i.val)) :=
     (st ⟨i.val,by have z:=i.isLt;omega⟩ not1).trans (tree.mem _ (live_slot p k ⟨i.val,by have z:=i.isLt;omega⟩ (Or.inl i.isLt)))
  have pre(i:Fin 17)(not1:i.val≠1)(keep:slot (8*i.val)∉[slot 96,slot 104,slot 112,slot 120,slot 128]) :
    t.getMem (slot (8*i.val))=s.getMem (slot (8*i.val)) := (held i not1).trans (prep.mem _ keep)
  have table:Boot.Tables t p:=⟨(held 11 (by decide)).trans prepTab.savedMask,(held 7 (by decide)).trans prepTab.baseHeight,(held 6 (by decide)).trans prepTab.baseDivisor,
    (through .x8 208 rfl (by decide)).trans prepTab.packedDest,(through .x26 128 rfl (by decide)).trans prepTab.stride,(held 5 (by decide)).trans prepTab.highBase,
    (held 4 (by decide)).trans prepTab.boundsBase,(held 2 (by decide)).trans prepTab.countBase,(held 3 (by decide)).trans prepTab.row,(held 0 (by decide)).trans prepTab.routeOffset,
    (through .x22 160 rfl (by decide)).trans prepTab.bin,(through .x24 144 rfl (by decide)).trans prepTab.rbase,(through .x25 136 rfl (by decide)).trans prepTab.rsecond⟩
  have sf:Frame u t:=by
    intro x hx
    have z:=hx;rw [sign_dataBase] at z
    have q:=safe_quiet r k x (by omega) (by omega) (by omega)
    apply (hit.frame x q).trans (tree.mem x ⟨?_,?_,?_⟩)
    · unfold Stage.safe;omega
    · rcases z with lo|hi
      · unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside
        refine ⟨Or.inl (by change x.toNat<0xdffb30;omega),Or.inl (by omega),?_,Or.inl (by omega)⟩;intro j eq;rw [eq] at lo;fin_cases j <;> contradiction
      · exact Stage.untouchedHigh x (by omega)
    · rcases z with lo|hi
      · rintro ⟨j,hj,i,rfl⟩;have room:=(Heap.room r k).1;have b:=i.isLt
        change Heap.firstSlot r k+(params r k.val).height≤38 at room
        change j<(params r k.val).height at hj
        change (Heap.output (Heap.firstSlot r k+j)+word (8*i.val)).toNat<80 at lo
        simp only [Heap.output,word,←BitVec.ofNat_add,BitVec.toNat_ofNat] at lo;rw [Nat.mod_eq_of_lt (by omega)] at lo;omega
      · exact Stage.missed_high p k x (by omega)
  have oldauth:=tree.auth;have n:=tree.length;rw [auth] at oldauth n
  have space: first p k+(a::os).length≤38 := n ▸ (Heap.room (route p) k).1
  obtain ⟨rl,r1,r2,r3⟩:=tree.raw
  refine ⟨hit.pc,hit.stack,hit.ctr,hit.block,(through .x20 176 rfl (by decide)).trans ((prep.regs _ (by decide)).trans initial.layer),
    (through .x19 184 rfl (by decide)).trans ((prep.regs _ (by decide)).trans neg),hit.tweak,hit.addr,hit.stop,
    (held 16 (by decide)).trans (prep.saved15.trans total),(held 14 (by decide)).trans prep.heightAt,(held 12 (by decide)).trans prep.parentAt,
    (held 13 (by decide)).trans prep.remainAt,(pre 8 (by decide) (by decide)).trans initial.hh,(pre 9 (by decide) (by decide)).trans initial.maskAt,
    (pre 10 (by decide) (by decide)).trans initial.routeAt,table,(frame_sk _ _ sf).trans prep.args.secret,frame_rodata _ _ prep.args.rom sf,
    Nat.le_of_lt hit.inside,paid,by rw [hit.next];exact n,⟨(st 17 (by decide)).trans rl,(st 18 (by decide)).trans r1,(st 19 (by decide)).trans r2,(st 20 (by decide)).trans r3⟩,?_⟩
  rw [hit.next];apply auth_transfer _ _ space oldauth;intro x lo hi
  exact hit.frame _ (safe_quiet r k _ (by omega) (by omega) (by omega))
#print axioms from_hit
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
abbrev cb (r:Bool) (k:Fin 4) := CopyDigit.countBase r k
abbrev ce (r:Bool) (k:Fin 4) := cb r k+(params r k.val).len
abbrev mb (r:Bool) (k:Fin 4) := Heap.firstSlot r k-k.val
abbrev me (r:Bool) (k:Fin 4) := mb r k+((params r k.val).height-1)
def Cells (r:Bool) (k:Fin 4) (x:Word) : Prop :=
 (0x11000+24*cb r k≤x.toNat ∧ x.toNat<0x11000+24*ce r k) ∨
 (0x11c00+24*mb r k≤x.toNat ∧ x.toNat<0x11c00+24*me r k) ∨
 (0x11ba0+16*k.val≤x.toNat ∧ x.toNat<0x11ba0+16*(k.val+1)) ∨
 (0x11be0+8*k.val≤x.toNat ∧ x.toNat<0x11be0+8*(k.val+1))
theorem limits(r:Bool)(k:Fin 4) : ce r k≤86 ∧ me r k≤34 := by decide +revert +kernel
theorem sorted(r:Bool)(l k:Fin 4)(prior:l.val<k.val) : ce r l≤cb r k ∧ me r l≤mb r k := by decide +revert +kernel
theorem cells_bounds (r:Bool)(k:Fin 4)(x:Word)(c:Cells r k x) :
  (0x11000≤x.toNat ∧ x.toNat<0x11810) ∨ (0x11ba0≤x.toNat ∧ x.toNat<0x11f30) := by
  obtain ⟨cl,ml⟩:=limits r k;have K:=k.isLt
  unfold Cells at c;omega
private theorem native_chain(r:Bool)(k:Fin 4)(j:Nat)(b:Fin 3)(live:j<(params r k.val).len) :
   Cells r k (CopyDigit.dest (cb r k+j)+word (8*b.val)) := by
  left
  have cap:cb r k+(params r k.val).len≤86:=(limits r k).1
  change _≤(CopyDigit.atOut (cb r k+j) b).toNat ∧ (CopyDigit.atOut (cb r k+j) b).toNat<_
  rw [CopyDigit.outVal _ _ (by omega)];unfold ce;have B:=b.isLt;omega
private theorem native_outer(r:Bool)(k:Fin 4)(j:Nat)(b:Fin 3)(live:j<(params r k.val).height-1) :
   Cells r k (Advance.dest (mb r k+j)+word (8*b.val)) := by
  right;left;have B:=b.isLt;have cap:= (limits r k).2
  change mb r k+((params r k.val).height-1)≤34 at cap
  simp only [Advance.dest,word,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)];unfold me;omega
theorem transport {s t:MachineState} (p:Logical.Position)(k:Fin 4)(o:Opening)(old:LayerAt s p k o)
    (fr:∀x,Cells (route p) k x→t.getMem x=s.getMem x) : LayerAt t p k o := by
  let r:=route p
  have t0:s.getMem (word (0x11ba0+16*k.val))=word o.quotient:=old.quotient0
  have q0:Cells r k (word (0x11ba0+16*k.val)):=by right;right;left;fin_cases k <;> decide +kernel
  have q1:Cells r k (word (0x11ba8+16*k.val)):=by right;right;left;fin_cases k <;> decide +kernel
  have ct:Cells r k (Advance.counterAddr k):=by right;right;right;fin_cases k <;> decide +kernel
  refine ⟨?_,?_,old.chainLength,old.outerLength,(fr _ q0).trans t0,(fr _ q1).trans old.quotient1,(fr _ ct).trans old.counter⟩
  · intro j
    let x:=CopyDigit.dest (cb r k+j.val)
    have h(b:Fin 3) : t.getMem (x+word (8*b.val))=s.getMem (x+word (8*b.val)):=fr _ (native_chain r k j.val b (old.chainLength ▸ j.isLt))
    have z:t.getMem x=s.getMem x:=by simpa only [show word (8*(0:Fin 3).val)=0#64 from rfl,BitVec.add_zero] using h 0
    exact (Prod.ext z (Prod.ext (h 1) (h 2))).trans (old.chains j)
  · intro j
    let x:=Advance.dest (mb r k+j.val)
    have h(b:Fin 3) : t.getMem (x+word (8*b.val))=s.getMem (x+word (8*b.val)):=fr _ (native_outer r k j.val b (old.outerLength ▸ j.isLt))
    have z:t.getMem x=s.getMem x:=by simpa only [show word (8*(0:Fin 3).val)=0#64 from rfl,BitVec.add_zero] using h 0
    exact (Prod.ext z (Prod.ext (h 1) (h 2))).trans (old.outer j)
theorem free_tree (p:Logical.Position)(l k:Fin 4)(x:Word)(c:Cells (route p) l x) : Stage.frame p k x := by
  have z:=cells_bounds _ _ _ c
  refine ⟨by unfold Stage.safe;omega,?_,?_⟩
  · unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside
    refine ⟨Or.inl (by change x.toNat<0xdffb30;omega),Or.inl (by omega),?_,Or.inl (by omega)⟩
    intro b eq;have hi:=(show x.toNat<0x20000 by omega);rw [eq] at hi;fin_cases b <;> contradiction
  · rintro ⟨i,hi,b,eq⟩;have B:=b.isLt;have room:=(Heap.room (route p) k).1
    rw [eq] at z
    simp only [Heap.output,←BitVec.ofNat_add,BitVec.toNat_ofNat] at z
    rw [Nat.mod_eq_of_lt (by omega)] at z;omega
theorem free_grind (r:Bool)(l k:Fin 4)(prior:l.val<k.val)(x:Word)(c:Cells r l x) : GrindSetup.quiet r k x := by
  have z:=cells_bounds r l x c
  obtain ⟨cbefore,mbefore⟩:=sorted r l k prior
  have ⟨cl,ml⟩:=limits r l;have ⟨ck,mk⟩:=limits r k
  have L:=l.isLt;have K:=k.isLt
  have q0:(LimbDivision.store k).toNat=0x11ba0+16*k.val:=by fin_cases k <;> decide +kernel
  have q1:(LimbDivision.store k+8#64).toNat=0x11ba8+16*k.val:=by fin_cases k <;> decide +kernel
  refine ⟨⟨?_,?_⟩,Or.inl (by change x.toNat<0xdfff38;omega),UnrankCall.untouched_low _ (by omega),?_⟩
  · intro eq;have a:=congrArg BitVec.toNat eq;rw [q0] at a;unfold Cells at c;omega
  · intro eq;have a:=congrArg BitVec.toNat eq;rw [q1] at a;unfold Cells at c;omega
  · rintro ⟨j,hj,b,eq⟩;have B:=b.isLt
    have low:cb r k+j<86:=by change cb r k+(params r k.val).len≤86 at ck;omega
    have e:=congrArg BitVec.toNat eq;rw [CopyDigit.outVal _ _ low] at e
    change x.toNat=69632+24*(cb r k+j)+8*b.val at e;unfold Cells at c;omega
theorem free_advance (p:Logical.Position)(l k:Fin 4)(prior:l.val<k.val)(x:Word)(c:Cells (route p) l x) : ¬Advance.written p k x := by
  let r:=route p
  have z:=cells_bounds r l x c
  obtain ⟨cbefore,mbefore⟩:=sorted r l k prior
  have ⟨cl,ml⟩:=limits r l;have ⟨ck,mk⟩:=limits r k
  have L:=l.isLt;have K:=k.isLt
  change Cells r l x at c;unfold Cells at c
  rintro (eq|stk|⟨j,hj,b,eq⟩)
  · have e:=congrArg BitVec.toNat eq;have v:(Advance.counterAddr k).toNat=0x11be0+8*k.val:=by fin_cases k <;> decide +kernel
    rw [v] at e;omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stk;have lo:x.toNat<0x20000:=by omega
    rcases stk with rfl|rfl|rfl|rfl <;>contradiction
  · have e:=congrArg BitVec.toNat eq;have B:=b.isLt
    change x.toNat=(Advance.dest (mb r k+j)+word (8*b.val)).toNat at e
    change j<(params r k.val).height-1 at hj
    change mb r k+((params r k.val).height-1)≤34 at mk
    simp only [Advance.dest,word,←BitVec.ofNat_add,BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega)] at e;omega
#print axioms transport
#print axioms free_grind
#print axioms free_advance
end ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
theorem earlier {s u v w t:MachineState} {p:Logical.Position} {k l:Fin 4} {old a:Nat} {os:List Nat} {ans:TreeResult} {o prev:Opening}
    {sk:SecretKey} (prior:l.val<k.val) (saved:LayerAt s p l prev) (prep:Caller.Output s u sk p k) (tree:Stage.Complete u v p k ans)
    (hit:GrindSetup.Hit v w p k a os o) (done:Advance.Success w t sk p k o.counter old o.outer ans.root) : LayerAt t p l prev := by
  apply transport _ _ _ saved
  intro x c
  have B:=cells_bounds _ _ _ c
  have lo:x.toNat<0x20000:=by omega
  apply (done.frame x (free_advance p l k prior x c)).trans ((hit.frame x (free_grind _ l k prior x c)).trans ((tree.mem x (free_tree p l k x c)).trans (prep.mem x ?_)))
  simp only [List.mem_cons,List.not_mem_nil,or_false];rintro (rfl|rfl|rfl|rfl|rfl) <;> contradiction
theorem low_free (p:Logical.Position)(k:Fin 4)(x:Word)(lo:x.toNat<0x11be0) : ¬Advance.written p k x := by
  rintro (eq|stk|cp)
  · rw [eq] at lo;fin_cases k <;> contradiction
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stk;rcases stk with rfl|rfl|rfl|rfl <;> contradiction
  · have z:=(Advance.copy_addr p k x cp).1;omega
theorem current {v w t:MachineState} {p:Logical.Position} {k:Fin 4} {old a:Nat} {os:List Nat} {ans:TreeResult} {o:Opening}
    {sk:SecretKey} (hit:GrindSetup.Hit v w p k a os o) (done:Advance.Success w t sk p k o.counter old o.outer ans.root)
    (chainLength:o.chains.length=(params (route p) k.val).len) (outerLength:o.outer.length=(params (route p) k.val).height-1) : LayerAt t p k o := by
  let r:=route p
  have q0: (word (0x11ba0+16*k.val)).toNat<0x11be0:=by fin_cases k <;> decide +kernel
  have q1: (word (0x11ba8+16*k.val)).toNat<0x11be0:=by fin_cases k <;> decide +kernel
  have hi:w.getMem (word (0x11ba8+16*k.val))=word (o.quotient/2^64):=by
    have eq:word (0x11ba8+16*k.val)=LimbDivision.store k+8#64:=by fin_cases k <;> decide +kernel
    rw [eq];exact hit.high
  refine ⟨?_,done.outerAt,chainLength,outerLength,(done.frame _ (low_free _ _ _ q0)).trans hit.low,(done.frame _ (low_free _ _ _ q1)).trans hi,done.counter⟩
  intro j
  let b:=cb r k+j.val
  have length:j.val<(params r k.val).len:=chainLength ▸ j.isLt
  have sz:=limits r k;have cbounds:cb r k+(params r k.val).len≤86:=sz.1
  have bound:b<86:=by dsimp[b];omega
  have wordKeep(i:Fin 3) : t.getMem (CopyDigit.atOut b i)=w.getMem (CopyDigit.atOut b i):=by
    apply done.frame;apply low_free;rw [CopyDigit.outVal _ _ bound];have I:=i.isLt;omega
  have z:t.getMem (CopyDigit.dest b)=w.getMem (CopyDigit.dest b):=by simpa only [CopyDigit.atOut,show BitVec.ofNat 64 (8*(0:Fin 3).val)=0#64 from rfl,BitVec.add_zero] using wordKeep 0
  exact (Prod.ext z (Prod.ext (wordKeep 1) (wordKeep 2))).trans (hit.val j)
#print axioms earlier
#print axioms current
end ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
def protectedWord (x:Word) : Prop := x.toNat<0x11000 ∨ (0x190000≤x.toNat ∧ x.toNat<0x1a0000) ∨ x=HtEntry.savedRA
private theorem quiet (r:Bool)(k:Fin 4)(x:Word)(live:protectedWord x) : GrindSetup.quiet r k x := by
  rcases live with tiny|zone|rfl
  · exact Advance.safe_quiet _ _ _ (by omega) (by omega) (by omega)
  · exact Advance.safe_quiet _ _ _ (by omega) (by omega) (by omega)
  · refine ⟨GrindSetup.different k _ (by decide),Or.inr (by decide),?_,?_⟩
    · unfold UnrankCall.untouched UnrankCall.outsideArea;decide +kernel
    · apply CopyDigit.high_out _ _ (CopyDigit.sizes r k).2.2 _ (by decide)
private theorem duringTree (p:Logical.Position)(k:Fin 4)(x:Word)(live:protectedWord x) : Stage.frame p k x := by
  have H:=live
  rcases live with tiny|zone|rfl
  · refine ⟨by unfold Stage.safe;omega,?_,?_⟩
    · unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside
      refine ⟨Or.inl (by change x.toNat<0xdffb30;omega),Or.inl (by omega),?_,Or.inl (by omega)⟩
      intro b eq;rw [eq] at tiny;fin_cases b <;>contradiction
    · rintro ⟨j,hj,b,rfl⟩;have sz:=(Heap.room (route p) k).1;have B:=b.isLt
      simp only [Heap.output,←BitVec.ofNat_add,BitVec.toNat_ofNat] at tiny;rw [Nat.mod_eq_of_lt (by omega)] at tiny;omega
  · refine ⟨by unfold Stage.safe;omega,?_,Stage.missed_high _ _ _ (by omega)⟩
    unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside
    refine ⟨Or.inl (by change x.toNat<0xdffb30;omega),Or.inl (by omega),?_,Or.inr (by omega)⟩
    intro b eq;rw [eq] at zone;fin_cases b <;> contradiction
  · refine ⟨?_,?_,Stage.missed_high _ _ _ (by decide)⟩
    · unfold Stage.safe;decide +kernel
    · unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside;decide +kernel
private theorem duringAdvance (p:Logical.Position)(k:Fin 4)(x:Word)(live:protectedWord x) : ¬Advance.written p k x := by
  have low : (x.toNat<0x11000 ∨ 0x190000≤x.toNat) := by rcases live with h|h|rfl <;> first | omega | exact Or.inr (by decide)
  rintro (eq|stk|cp)
  · rw [eq] at low;fin_cases k <;> contradiction
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stk
    rcases stk with rfl|rfl|rfl|rfl <;>exact absurd live (by unfold protectedWord;decide +kernel)
  · have z:=Advance.copy_addr p k x cp;omega
theorem forest_keep {s t:MachineState} (f:Forest.Signed) (m:ForestMaterial s f) (fr:∀x,protectedWord x→t.getMem x=s.getMem x) : ForestMaterial t f := by
  have atw(a n:Nat)(lo:a<0x11000 ∨ (0x190000≤a ∧ a<0x1a0000))(w:wordAt s a n):wordAt t a n:=by
    apply (fr _ ?_).trans w;unfold protectedWord;change (word a).toNat<0x11000 ∨ ((0x190000≤(word a).toNat ∧ (word a).toNat<0x1a0000) ∨ _)
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a<2^64)];tauto
  refine ⟨atw _ _ (by omega) m.position,fun i=>atw _ _ (by have z:=i.isLt;omega) (m.claim i),fun i=>atw _ _ (by have z:=i.isLt;omega) (m.salt i),?_⟩
  intro i
  have r:f.decode.route.toNat≤1:=by cases f.decode.route <;> decide
  have z:=i.isLt;have opening:=m.opened i
  exact ⟨atw _ _ (by omega) opening.1,atw _ _ (by omega) opening.2.1,atw _ _ (by omega) opening.2.2⟩
theorem base_keep {s u v:MachineState} {p:Logical.Position} {k:Fin 4} {sk:SecretKey} {ans:TreeResult}
    (prep:Caller.Output s u sk p k)(tree:Stage.Complete u v p k ans)(x:Word)(live:protectedWord x) : v.getMem x=s.getMem x := by
  apply (tree.mem _ (duringTree _ _ _ live)).trans (prep.mem _ ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false];rintro (rfl|rfl|rfl|rfl|rfl) <;> exact absurd live (by unfold protectedWord;decide +kernel)
theorem searched {s u v t:MachineState} {p:Logical.Position} {k:Fin 4} {sk:SecretKey} {ans:TreeResult} {a:Nat} {os:List Nat} {o:Option Opening}
    (prep:Caller.Output s u sk p k)(tree:Stage.Complete u v p k ans)(endp:GrindSetup.stop v t p k a os o)(x:Word)(live:protectedWord x) :
    t.getMem x=s.getMem x := by
  have q:=quiet (route p) k x live
  apply Eq.trans _ (base_keep prep tree _ live)
  cases o with
  | none=>exact endp.2.2 _ q.1 q.2.1
  | some _=>exact endp.frame x q
theorem completed {s u v w t:MachineState} {p:Logical.Position} {k:Fin 4} {old a:Nat} {os:List Nat} {ans:TreeResult} {o:Opening}
    {sk:SecretKey} (prep:Caller.Output s u sk p k) (tree:Stage.Complete u v p k ans) (hit:GrindSetup.Hit v w p k a os o)
    (done:Advance.Success w t sk p k o.counter old o.outer ans.root) (x:Word)(live:protectedWord x) : t.getMem x=s.getMem x :=
  (done.frame _ (duringAdvance p k _ live)).trans (searched (o:=some o) prep tree hit x live)
#print axioms completed
#print axioms forest_keep
end ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
end
