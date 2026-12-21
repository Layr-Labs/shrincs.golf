import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Machine.SparseAt
local notation "ED"=>BitVec.ofNat 64
local notation "F7"=>RiscvZkvm.Rv64.MachineState
local notation "HM"=>ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
local notation "IT"=>BitVec.add_zero
local notation "IZ"=>BitVec.toNat_ofNat
local notation "JG"=>ShrincsGolf.MEMORY_BYTES
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
structure SparseCacheAt (s : F7) (t3 : Scheme.Top) : Prop where
 range : ∀ lf < htN 3, ∀ c < htL 3, ∀ k < 7,InChain (Sparse.read (t3.cache.getD lf []) c k)
 nodes : ∀ lf < htN 3, ∀ c < htL 3, ∀ k < 7,
  NodeAt s (ED (SparseAt.addr lf c k)) (Sparse.read (t3.cache.getD lf []) c k)
theorem SparseCacheAt.frame {s t : F7} {t3 : Scheme.Top} (h : SparseCacheAt s t3)
  (hm : ∀ a : Word,0xde0000≤a.toNat∧a.toNat < 0xfcfb00→t.getMem a=s.getMem a) :
  SparseCacheAt t t3:=by
 refine ⟨h.range,fun lf hl c hc k hk => ?_⟩
 have hi:=(SparseAt.bounds hl hc hk).2.2.1
 have lo : 0xde0000≤SparseAt.addr lf c k:=by unfold SparseAt.addr;omega
 obtain ⟨x,y,z⟩:=h.nodes lf hl c hc k hk
 refine ⟨(hm _ ?_).trans x,(hm _ ?_).trans y,(hm _ ?_).trans z⟩
 all_goals simp only [BitVec.toNat_add,IZ];omega
namespace Retry
def base (i : Nat) : Nat:=SFit.retry i
def heap (l i : Nat) : Nat:=base i+(if l=0 then 0 else if l=1 then 0x8000 else 0x18000)
def recordAt (l i : Nat) : Nat:=base i+0x20000+256*l
theorem record_room {i : Nat} (hi : i≤REJ_CAP) :
  0xb80000≤heap 0 i∧heap 0 i+64*tip0 0≤heap 1 i ∧
  heap 1 i+64*tip0 1≤heap 2 i∧heap 2 i+64*tip0 2≤recordAt 0 i ∧
  (∀ l < 3,recordAt l i+8*(1+htL (l+1))≤recordAt (l+1) i) ∧
  recordAt 3 i≤base (i+1)∧base (i+1)≤0xeda000:=by
 have words : ∀ l < 3,8*(1+htL (l+1))≤256:=by decide
 unfold heap recordAt base SFit.retry
 simp only [tip0,htN,ite_true,ite_false,Nat.reduceLT,Nat.reduceEqDiff] at *
 unfold REJ_CAP at hi
 refine ⟨by omega,by omega,by omega,by omega,fun l hl => ?_,by omega,by omega⟩
 have:=words l hl
 omega
theorem separate {i j : Nat} (h : i < j) : base (i+1)≤base j:=by unfold base SFit.retry;omega
def wins (l : Nat) : List ((Nat × Nat) × Selected)→List (Nat × Selected)
 | [] => []
 | ((k,tree),w) :: xs => if l=k then (tree,w) :: wins l xs else wins l xs
theorem lookup (l tree : Nat) : ∀ xs,(wins l xs).lookup tree=xs.lookup (l,tree)
  | [] => rfl
  | ((k,tr),w) :: xs => by
    by_cases h : l=k
    · subst k
      by_cases ht : tree=tr
      · subst tr;simp [wins]
      · simp [wins,List.lookup,beq_eq_false_iff_ne.mpr ht,beq_eq_false_iff_ne.mpr (show (l,tree)≠(l,tr) by simp [ht]),lookup l tree xs]
    · simp [wins,h,beq_eq_false_iff_ne.mpr (show (l,tree)≠(k,tr) by simp [h]),List.lookup,lookup l tree xs]
def cell (s : F7) (a : Nat) : Word:=s.getMem (ED a)
structure WinAt (s : F7) (l i tree : Nat) (w : Selected) : Prop where
 bound : tree < 2 ^ 64
 key : cell s (recordAt l i)=ED tree
 pair : PairAt s (ED (heap l i)) (htShape l) w.pair
 size : w.word.length=htL (l+1)
 digit : ∀ c < htL (l+1),w.word.getD c 0 < htW (l+1) ∧
  cell s (recordAt l i+8*(1+c))=ED (w.word.getD c 0)
def WinList (s : F7) (l : Nat) : List (Nat × Selected)→Prop
 | [] => True
 | (key,w) :: xs => WinAt s l xs.length key w∧WinList s l xs
def BadList (s : F7) (a : Nat) : List Nat→Prop
 | [] => True
 | x :: xs => x < 2 ^ 64∧cell s (a+8*xs.length)=ED x∧BadList s a xs
def bit (s : F7) (a i : Nat) : Bool:=(cell s (a+8*(i / 64))).getLsbD (i % 64)
structure PrefixAt (s : F7) (n : Nat) (c : PrefixCache) : Prop where
 count : n≤REJ_CAP+1
 b3 : ∀ i < 512,bit s 0x10000 i=c.bad3.contains i
 b2 : ∀ i < 2 ^ 18,bit s 0x10040 i=c.bad2.contains (i / 512,i % 512)
 b1 : c.bad1.length≤n∧cell s 0x18058=ED c.bad1.length∧BadList s 0x18100 c.bad1
 b0 : c.bad0.length≤n∧cell s 0x18060=ED c.bad0.length∧BadList s 0x18200 c.bad0
 win : ∀ l < 3,(wins l c.wins).length≤n ∧
  cell s (0x18040+8*l)=ED (wins l c.wins).length∧WinList s l (wins l c.wins)
theorem lower_room :
 0x18100+8*(REJ_CAP+1)≤0x18200∧0x18200+8*(REJ_CAP+1)≤0x19000 ∧
 0x10040+8*(2 ^ 18 / 64)=0x18040∧0x18040+5*8≤0x18100∧0x19000+412*8≤0x20000:=by decide
theorem PrefixAt.banned {s : F7} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c) (p : HTPos) :
    (bit s 0x10000 p.lf3.val || bit s 0x10040 (512*p.lf3.val+p.lf2.val))=c.banned p:=by
  have h3 : p.lf3.val < 412:=p.lf3.isLt
  have h2 : p.lf2.val < 512:=p.lf2.isLt
  rw [hc.b3 _ (by omega),hc.b2 _ (by omega),show (512*p.lf3.val+p.lf2.val) / 512=p.lf3.val by omega,
    show (512*p.lf3.val+p.lf2.val) % 512=p.lf2.val by omega]
  rfl
theorem PrefixAt.empty {s : F7} (h3 : ∀ i < 512,bit s 0x10000 i=false)
  (h2 : ∀ i < 2 ^ 18,bit s 0x10040 i=false)
  (hz : ∀ i < 5,cell s (0x18040+8*i)=0#64) : PrefixAt s 0 {} :=
 ⟨Nat.zero_le _,h3,h2,⟨le_rfl,hz 3 (by decide),trivial⟩,⟨le_rfl,hz 4 (by decide),trivial⟩,
  fun l hl => ⟨le_rfl,hz l (by omega),trivial⟩⟩
def scan (s : F7) (addr : Nat→Nat) (key : Word) : Nat→Option Nat
 | 0 => none
 | i+1 => if cell s (addr i)=key then some i else scan s addr key i
private theorem qGj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
   ED x=ED y↔x=y:=by
 constructor
 · intro e
   simpa only [IZ,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using congrArg BitVec.toNat e
 · intro e;rw [e]
def Found (s : F7) (l tree : Nat) : Option Nat→Option Selected→Prop
 | none,none => True
 | some i,some w => WinAt s l i tree w
 | _,_ => False
theorem qGg {s : F7} {l tree : Nat} (ht : tree < 2 ^ 64) :
    ∀ xs,WinList s l xs→Found s l tree
      (scan s (recordAt l) (ED tree) xs.length) (xs.lookup tree)
  | [],_ => trivial
  | (key,w) :: xs,hw => by
    obtain ⟨entry,rest⟩:=hw
    rw [List.length_cons,scan,entry.key]
    simp only [qGj entry.bound ht]
    by_cases h : key=tree
    · subst key
      simpa [List.lookup,Found] using entry
    · rw [if_neg h,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm h)]
      exact qGg ht xs rest
theorem PrefixAt.lookup {s : F7} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c)
  {l tree : Nat} (hl : l < 3) (ht : tree < 2 ^ 64) :
  Found s l tree (scan s (recordAt l) (ED tree) (cell s (0x18040+8*l)).toNat)
   (c.wins.lookup (l,tree)):=by
 obtain ⟨bound,len,data⟩:=hc.win l hl
 have hn:=hc.count
 unfold REJ_CAP at hn
 rw [len,IZ,Nat.mod_eq_of_lt (by omega),← Retry.lookup]
 exact qGg ht _ data
theorem qGf {s : F7} {a key : Nat} (ht : key < 2 ^ 64) :
    ∀ xs,BadList s a xs→(scan s (fun i => a+8*i) (ED key) xs.length).isSome =
      xs.contains key
  | [],_ => rfl
  | x :: xs,h => by
    obtain ⟨bound,stored,rest⟩:=h
    rw [List.length_cons,scan,stored]
    simp only [qGj bound ht]
    by_cases he : x=key
    · subst x;simp
    · simpa [he,Ne.symm he,List.contains_cons,beq_eq_false_iff_ne.mpr (Ne.symm he)] using
        qGf ht xs rest
def lowerHit (s : F7) (countAddr start key : Nat) : Bool :=
 (scan s (fun i => start+8*i) (ED key) (cell s countAddr).toNat).isSome
theorem PrefixAt.failed {s : F7} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c)
  (p : HTPos) :
  (lowerHit s 0x18058 0x18100 (htTree 0 p.nat) || lowerHit s 0x18060 0x18200 p.nat) =
   c.failed p:=by
 have hp : p.nat < 2 ^ 64:=by
  have h0 : p.lf0.val < 512:=p.lf0.isLt
  have h1 : p.lf1.val < 992:=p.lf1.isLt
  have h2 : p.lf2.val < 512:=p.lf2.isLt
  have h3 : p.lf3.val < 412:=p.lf3.isLt
  unfold HTPos.nat
  omega
 have ht : htTree 0 p.nat < 2 ^ 64:=lt_of_le_of_lt (Nat.div_le_self _ _) hp
 have h0:=hc.b0.1
 have h1:=hc.b1.1
 have hn:=hc.count
 unfold REJ_CAP at hn
 unfold lowerHit PrefixCache.failed
 rw [hc.b1.2.1,hc.b0.2.1,IZ,IZ,
  Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
  qGf ht _ hc.b1.2.2,qGf hp _ hc.b0.2.2]
end Retry
def SG_TRY2 : Nat:=Sr.UO.Retry.Lower.SFit2.attempt
end ShrincsGolfCandidate.S2769.Machine
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Release
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w)
open Retry (cell PrefixAt)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
variable {im : Image} {pc : Word} {s t : F7} {a b n : Nat}
def moveCode : List (BitVec 32) :=
 [0x00053283#32,0x0055b023#32,0x00850513#32,0x00858593#32,0xfec518e3#32]
shrincs_block moveBlock:=symRun {} moveCode 0x1000#64 5
abbrev cl:=[Reg.x5,.x10,.x11]
theorem turn (hc : CodeAt im pc moveCode) (hp : s.pc=pc)
   (x : s.getReg .x10=w a) (y : s.getReg .x11=w b)
   {d : Nat} (z : s.getReg .x12=w d) (aa : a%8=0) (ba : b%8=0)
   (len : a+8≤d) (lo : d≤JG) (hi : b+8≤JG) :
   ∃ t,Steps im s 5 5 t∧t.pc=(if a+8=d then pc+20 else pc) ∧
     t.getReg .x10=w (a+8)∧t.getReg .x11=w (b+8)∧cell t b=cell s a ∧
     RegsPreserved cl s t∧MemEqOutside [(b,b+8)] s t:=by
 have bound : JG=2^24:=rfl
 have e : s.getReg .x10+8#64=w (a+8):=by rw [x];exact bv_ofNat_add _ 8
 have f : s.getReg .x11+8#64=w (b+8):=by rw [y];exact bv_ofNat_add _ 8
 refine ⟨_,symRun_reloc moveBlock rfl hc s hp ?_,?_,e,f,?_,SymState.regsPreserved rfl s _,?_⟩
 · simp only [Result.obligs,moveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x,y,
     IT]
   constructor <;> apply accessValid_of_nat <;>
     rw [HM (by omega)] <;> omega
 · have eq : w (a+8)=w d↔a+8=d:=by
     rw [← BitVec.toNat_inj,w,w,HM (by omega),HM (by omega)]
   simp only [SymState.toState_pc,moveBlock.res,E.eval,BinOp.eval,CmpOp.eval,e,z,bne_iff_ne,ne_eq,eq]
   by_cases h : a+8=d
   · rw [if_neg (by simp [h]),if_pos h];exact bv_reloc_pc0 pc 20
   · rw [if_pos h,if_neg h];simp
 · simp [cell,SymState.toState_getMem,moveBlock.res,memEval,Addr.eval,E.eval,x,y,w]
 · intro p out
   rw [SymState.toState_getMem,memEval_eq_of_ne]
   intro kv he
   simp only [moveBlock.res,List.mem_singleton] at he
   subst kv
   simp only [Addr.eval,E.eval,y,IT]
   rintro rfl
   simp only [List.forall_mem_singleton,w,HM (by omega : b < 2^64)] at out
   omega
def Copied (s t : F7) (a b n : Nat) : Prop :=
 ∀ k < n,cell t (b+8*k)=cell s (a+8*k)
theorem move_run (hc : CodeAt im pc moveCode) (hp : s.pc=pc) (len : 0 < n)
    (x : s.getReg .x10=w a) (y : s.getReg .x11=w b)
    (z : s.getReg .x12=w (a+8*n)) (aa : a%8=0) (ba : b%8=0)
    (sep : a+8*n≤b∨b+8*n≤a) (lo : a+8*n≤JG) (hi : b+8*n≤JG) :
    ∃ t,Steps im s (5*n) (5*n) t∧t.pc=pc+20 ∧
      RegsPreserved cl s t∧MemEqOutside [(b,b+8*n)] s t∧Copied s t a b n:=by
  induction n generalizing a b s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,su,pos,src,dst,get,reg,mem⟩:=turn hc hp x y z aa ba (by omega) lo (by omega)
    by_cases h : n=0
    · subst n
      rw [if_pos (by omega)] at pos
      refine ⟨_,su,pos,reg,mem,fun k hk => ?_⟩
      obtain rfl : k=0:=by omega
      exact get
    rw [if_neg (by omega)] at pos
    obtain ⟨v,uv,pv,rv,mv,cp⟩:=ih pos (by omega) src dst
      (by rw [reg _ (by decide),z];congr 1;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 5*(n+1)=5+5*n by omega]
    refine ⟨_,su.trans uv,pv,reg.trans rv (by decide) (by decide),?_,?_⟩
    · intro p out
      simp only [List.forall_mem_singleton] at out
      rw [mv p (by simp;omega),mem p (by simp;omega)]
    · unfold MEMORY_BYTES at hi lo
      rintro (_|k) hk
      · exact (mv (w b) (by simp only [List.forall_mem_singleton,w,HM (by omega : b < 2^64)];omega)).trans get
      · rw [show b+8*(k+1)=b+8+8*k by omega,show a+8*(k+1)=a+8+8*k by omega,cp k (by omega)]
        apply mem
        rw [HM (by omega)]
        simp;omega
def depth : Tr→Nat
 | .tip _ => 0
 | .join _ _ l r => max (depth l) (depth r)+1
theorem qGh {l : Nat} (hl : l < 4) (m d i : Nat) :
    depth (shape l (htDeep l) m d i)≤m:=by
  induction m generalizing d i with
  | zero => rw [shape,if_neg (by omega)];exact le_rfl
  | succ m ih =>
    rw [shape]
    split
    · exact Nat.zero_le _
    · change max (depth _) (depth _)+1≤_
      exact Nat.succ_le_succ (max_le (ih _ _) (ih _ _))
theorem qGk {l : Nat} (hl : l < 4) : depth (htShape l)≤htHeight l :=
 qGh hl _ _ _
variable {l : Nat}
theorem relocate {N : Nat} (cp : Copied s t a b (8*N)) :
    ∀ (v : VT) (tr : Tr) (i m : Nat),depth tr≤m→Fit tr v →
      (i+1)*2^m≤2*N→VTAt s (w a) v i→VTAt t (w b) v i:=by
  have move : ∀ i,i+1≤2*N → ∀ j < 4,
      cell t (b+(32*i+8*j))=cell s (a+(32*i+8*j)):=by
    intro i hi j hj
    rw [show 32*i+8*j=8*(4*i+j) by omega]
    exact cp _ (by omega)
  have node : ∀ i,i+1≤2*N → ∀ x,NodeAt s (w a+w (32*i)) x→NodeAt t (w b+w (32*i)) x:=by
    intro i hi x h
    simp only [NodeAt,w,bv_ofNat_add,Nat.add_assoc] at h ⊢
    exact ⟨(move i hi 0 (by decide)).trans h.1,(move i hi 1 (by decide)).trans h.2.1,
      (move i hi 2 (by decide)).trans h.2.2⟩
  have small : ∀ i m,(i+1)*2^m≤2*N→i+1≤2*N :=
    fun i m h => (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)).trans h
  intro v
  induction v with
  | low x n mid =>
    intro tr i m _ _ hi h
    have le:=small i m hi
    refine ⟨node i le x h.1,?_⟩
    have read:=h.2
    simp only [w,bv_ofNat_add] at read ⊢
    exact (move i le 3 (by decide)).trans read
  | up x vl vr mid ihl ihr =>
    intro tr i m hd hf hi h
    cases tr with
    | tip => exact hf.elim
    | join w n tl tr =>
      simp only [depth] at hd
      obtain ⟨m,rfl⟩ : ∃ k,m=k+1:=⟨m-1,by omega⟩
      have le:=small i _ hi
      rw [Nat.pow_succ] at hi
      have right : (2*i+1+1)*2^m≤2*N:=by
        rw [show (2*i+1+1)*2^m=(i+1)*(2^m*2) by ring]
        exact hi
      exact ⟨node i le x h.1,ihl tl _ m (by omega) hf.2.1
        ((Nat.mul_le_mul_right _ (by omega)).trans right) h.2.1,
        ihr tr _ m (by omega) hf.2.2 right h.2.2⟩
abbrev words (l : Nat):=8*2 ^ htHeight l
theorem pair {q : VT × VT} (hl : l < 4) (cp : Copied s t a b (words l))
    (h : PairAt s (w a) (htShape l) q) : PairAt t (w b) (htShape l) q:=by
  obtain ⟨fit,left,right⟩:=h
  have dep:=qGk hl
  have ht : 0 < htHeight l:=by interval_cases l <;> decide
  have eq : 2*2 ^ htHeight l=4*2 ^ (htHeight l - 1):=by
    obtain ⟨m,hm⟩ : ∃ m,htHeight l=m+1:=⟨htHeight l-1,by omega⟩
    rw [hm,Nat.add_sub_cancel,Nat.pow_succ];ring
  refine ⟨fit,?_,?_⟩
  all_goals
    revert fit dep
    cases htShape l with
    | tip => exact fun h => h.elim
    | join w n tl tr =>
      intro f d
      simp only [depth] at d
      first
      | exact relocate cp q.1 tl 2 (htHeight l-1) (by omega) f.1 (by omega) left
      | exact relocate cp q.2 tr 3 (htHeight l-1) (by omega) f.2 (by omega) right
theorem retry_room {i : Nat} (hi : i≤REJ_CAP) (hl : l < 3) :
  0xb80000≤Retry.heap l i∧Retry.heap l i % 8=0 ∧
  Retry.heap l i+8*words l≤(if l=2 then Retry.recordAt 0 i else Retry.heap (l+1) i) ∧
  Retry.recordAt 0 i+4096=SFit.retry (i+1)∧SFit.retry (i+1)≤0xeda000:=by
 change i≤25 at hi
 interval_cases l <;>
  simp [Retry.heap,Retry.recordAt,Retry.base,SFit.retry,words,htHeight] <;> omega
def gate : List (BitVec 32):=[0x00051863#32]
def fail : List (BitVec 32):=[0x00100513#32,0x00100293#32,0x00000073#32]
def args : List (BitVec 32):=[0x00060537#32,0x000205b7#32,0x00068637#32]
def setup : List (BitVec 32):=[0x00010337#32,0x000183b7#32,0x06838393#32]
def code:=gate ++ (fail ++ (args ++ (moveCode ++ (setup ++ Sr.Packed.clearCode))))
shrincs_block gateBlock:=symRun {} gate 0x1000#64 1
shrincs_block failBlock:=symRun {} (fail.take 2) 0x1000#64 2
shrincs_block argsBlock:=symRun {} args 0x1000#64 3
shrincs_block setupBlock:=symRun {} setup 0x1000#64 3
theorem dispatch (hc : CodeAt im pc gate) (hp : s.pc=pc) :
   ∃ t,Steps im s 1 1 t∧t.pc=(if s.getReg .x10=0 then pc+4 else pc+16) ∧
    t.getReg .x2=s.getReg .x2 ∧ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_reloc gateBlock rfl hc s hp trivial,?_,rfl,fun _ => rfl⟩
 simp only [SymState.toState_pc,gateBlock.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
 change (if s.getReg .x10=0 then 4100#64 else 4112#64)+(pc - 4096#64)=_
 split
 · exact bv_reloc_pc0 pc 4
 · exact bv_reloc_pc0 pc 16
theorem failure (hc : CodeAt im pc fail) (hp : s.pc=pc) :
  ∃ t,Steps im s 2 2 t∧fetch im t=some (.base .ECALL) ∧
   t.getReg .x5=1∧t.getReg .x10=1:=by
 have h:=CodeAt.sub hc 0 2 (by decide)
 rw [show pc+BitVec.ofNat 64 (4*0)=pc from IT _] at h
 refine ⟨_,symRun_reloc failBlock rfl h s hp trivial,?_,rfl,rfl⟩
 exact (CodeAt.fetch_at hc 2 0x73#32 rfl _ (bv_reloc_pc0 pc 8)).trans decode_ecall
def frame:=[(0x10000,0x18068),(0x20000,0x28000)]
theorem cleared (hc : CodeAt im pc (setup ++ Sr.Packed.clearCode)) (hp : s.pc=pc) :
   ∃ t,Steps im s 12330 12330 t∧t.pc=pc+24∧t.getReg .x2=s.getReg .x2 ∧
    MemEqOutside [(0x10000,0x18068)] s t∧PrefixAt t 0 {}:=by
 obtain ⟨h,c⟩:=Fold91.split_code hc
 let u:=setupBlock.res.st.toState s (setupBlock.res.pc.eval s+(pc - 0x1000#64))
 have start : Steps im s 3 3 u:=symRun_reloc setupBlock rfl h s hp trivial
 obtain ⟨t,run,pos,_,reg,zero,mem⟩:=Sr.Packed.clear_run c 4109 (by decide)
   0x10000 0x18068 (by decide) (by decide) rfl u (bv_reloc_pc0 pc 12) rfl rfl
 refine ⟨_,start.trans run,pos.trans (BitVec.add_assoc pc 12 12),reg _ (by decide),mem,?_⟩
 apply PrefixAt.empty
 · intro i hi
   unfold Retry.bit cell
   rw [zero _ (by omega)]
   simp
 · intro i hi
   unfold Retry.bit cell
   rw [show 0x10040+8*(i/64)=0x10000+8*(8+i/64) by omega,zero _ (by omega)]
   simp
 · intro i hi
   unfold cell
   rw [show 0x18040+8*i=0x10000+8*(4104+i) by omega]
   exact zero _ (by omega)
theorem saved (hc : CodeAt im pc (args ++ (moveCode ++ (setup ++ Sr.Packed.clearCode))))
   (hp : s.pc=pc) {q : VT × VT} (h : PairAt s 0x60000 (htShape 3) q) :
   ∃ t,Steps im s 32813 32813 t∧t.pc=pc+56∧t.getReg .x2=s.getReg .x2 ∧
    MemEqOutside frame s t∧PrefixAt t 0 {}∧PairAt t 0x20000 (htShape 3) q:=by
 obtain ⟨a,c⟩:=Fold91.split_code hc
 obtain ⟨m,b⟩:=Fold91.split_code c
 let v:=argsBlock.res.st.toState s (argsBlock.res.pc.eval s+(pc - 0x1000#64))
 have init : Steps im s 3 3 v:=symRun_reloc argsBlock rfl a s hp trivial
 obtain ⟨u,run,pos,reg,mem,cp⟩:=move_run (s:=v) (a:=0x60000) (b:=0x20000) (n:=4096)
   m (bv_reloc_pc0 pc 12) (by decide) rfl rfl rfl (by decide) (by decide)
   (by decide) (by decide) (by decide)
 obtain ⟨t,ut,last,sp,fr,empty⟩:=cleared b pos
 refine ⟨_,(init.trans run).trans ut,last.trans ?_,sp.trans (reg _ (by decide)),?_,empty,
   pair (a:=0x60000) (b:=0x20000) (by decide) ?_ h⟩
 · change pc+12+20+24=pc+56
   rw [BitVec.add_assoc,BitVec.add_assoc];rfl
 · intro a ha
   exact (fr a fun r hr => ha r (by rw [List.mem_singleton] at hr;exact List.mem_cons.mpr (.inl hr))).trans
    (mem a fun r hr => ha r (List.mem_cons_of_mem _ hr))
 · intro k hk
   change k < 4096 at hk
   exact (fr (w (0x20000+8*k)) (by rw [w,HM (by omega)];simp;omega)).trans (cp k hk)
open Starts (Parts)
open Sr.UO.Retry (Lower.route)
open ShrincsGolfCandidate.S2795.Machine.Specs
def entry (children : List (BitVec 32)) : Word:=Fold91.next 0x41d4 children
structure At (im : Image) (pc : Word) : Prop where
 enter : ∀ s : F7,s.pc=0x3484→Steps im s 1 1 (s.setPC pc)
 body : CodeAt im pc code
variable {p : Parts} {sk : SecretKey} {msg : Message}
theorem linked (h : p.Fits) (children tail : List (BitVec 32))
  (rest : p.rest=children ++ (code ++ tail)) (d : BitVec 21)
  (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
  (target : 0x3484+signExtend21 d=entry children) :
  At p.image (entry children)∧CodeAt p.image 0x41d4 children ∧
  CodeAt p.image (entry children+72) tail:=by
 have link:=p.link h
 have gate:=(Sr.UO.Retry.Lower.routed link.lower link.route).1
 have after:=link.rest
 rw [rest] at after
 obtain ⟨child,q⟩:=Fold91.split_code after
 obtain ⟨copy,next⟩:=Fold91.split_code q
 refine ⟨⟨fun s hp => ?_,copy⟩,child,next⟩
 have go:=Sr.UO.Retry.jump gate d dec hp
 rwa [target] at go
theorem size (h : p.Fits) (children tail : List (BitVec 32))
  (rest : p.rest=children ++ (code ++ tail)) :
  p.image.byteSize=14692+4*(children.length+tail.length)+p.extra.length:=by
 rw [p.byteSize h,rest,List.length_append,List.length_append,show code.length=18 from rfl]
 omega
theorem inputs (h : p.Fits) (inp : p.Inputs s sk msg)
  (mem : ∀ a : Word,a.toNat < 80∨0xfa0000≤a.toNat→t.getMem a=s.getMem a) :
  p.Inputs t sk msg:=by
 have base : 0xfa2660≤dataBase p.runtime:=by
  rw [p.image_eq]
  exact (Link.linked (Link.conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
 have bound : dataBase p.runtime+p.runtime.data.length=2^24:=(p.layout h).2
 refine ⟨fun i hi => (mem _ ?_).trans (inp.1 i hi),fun i hi => (mem _ ?_).trans (inp.2.1 i hi),
  fun i hi => (mem _ ?_).trans (inp.2.2.1 i hi),fun i hi => (mem _ ?_).trans (inp.2.2.2 i hi)⟩
 all_goals rw [HM (by omega)];omega
structure Ready (p : Parts) (s : F7) (sk : SecretKey) (msg : Message)
  (top : Scheme.Top) : Prop where
 stack : s.getReg .x2=0xfa0000
 inp : p.Inputs s sk msg
 heap : PairAt s 0x20000 (htShape 3) top.pair
 cache : Fold91.Trace.TopLoop.CacheAt s top.cache
 empty : PrefixAt s 0 {}
theorem Ready.preserve {top : Scheme.Top} (h : p.Fits) (r : Ready p s sk msg top)
   (sp : t.getReg .x2=s.getReg .x2)
   (mem : ∀ a : Word,a.toNat < 0x1000∨(0x1060≤a.toNat∧a.toNat < 0x19000) ∨
     0x19ce0≤a.toNat→t.getMem a=s.getMem a) :
   Ready p t sk msg top:=by
 refine ⟨sp.trans r.stack,inputs h r.inp (fun a ha => mem a (by omega)),
   pair (a:=0x20000) (b:=0x20000) (by decide) ?_ r.heap,
   r.cache.keep fun a lo _ => mem a (by omega),?_⟩
 · intro k hk
   change k < 4096 at hk
   apply mem
   rw [HM (by omega)]
   omega
 · apply PrefixAt.empty
   · intro i hi
     have e:=r.empty.b3 i hi
     unfold Retry.bit cell at *
     rw [mem _ (by rw [HM (by omega)];omega)]
     exact e
   · intro i hi
     have e:=r.empty.b2 i hi
     unfold Retry.bit cell at *
     rw [mem _ (by rw [HM (by omega)];omega)]
     exact e
   · intro i hi
     unfold cell
     rw [mem _ (by rw [HM (by omega)];omega)]
     by_cases hl : i < 3
     · exact (r.empty.win i hl).2.1
     rcases (show i=3∨i=4 by omega) with rfl | rfl
     · exact r.empty.b1.2.1
     · exact r.empty.b0.2.1
theorem Ready.keep {top : Scheme.Top} (h : p.Fits) (r : Ready p s sk msg top)
  (sp : t.getReg .x2=s.getReg .x2)
  (mem : ∀ a : Word,a.toNat < 0x1000∨0x1060≤a.toNat→t.getMem a=s.getMem a) :
  Ready p t sk msg top:=by
 exact r.preserve h sp (fun a ha => mem a (by omega))
def ResultAt (p : Parts) (pc : Word) (sk : SecretKey) (msg : Message)
  (t : F7) (z : TreeOut × Sparse.Cache) : Prop :=
 match z.1.top with
 | none => fetch p.image t=some (.base .ECALL)∧t.getReg .x5=1∧t.getReg .x10=1
 | some q => t.pc=pc+72∧Ready p t sk msg ⟨q,z.2⟩
theorem qGi (h : p.Fits) (hc : At p.image pc)
    {z : TreeOut × Sparse.Cache} (picked : Sr.TopE.Picked 0x3484 0xfa0000 s z.1.top)
    (fit : ∀ q,z.1.top=some q→FitPair (htShape 3) q)
    (cache : Fold91.Trace.TopLoop.CacheAt s z.2) (inp : p.Inputs s sk msg) :
    ∃ k t,k≤32815∧Steps p.image s k k t∧ResultAt p pc sk msg t z:=by
  obtain ⟨g,c⟩:=Fold91.split_code hc.body
  obtain ⟨f,m⟩:=Fold91.split_code c
  obtain ⟨pos,stack,flag⟩:=picked
  have start:=hc.enter _ pos
  obtain ⟨u,run,up,sp,mem⟩:=dispatch (s:=s.setPC pc) g rfl
  change u.pc=(if s.getReg .x10=0 then pc+4 else pc+16) at up
  unfold ResultAt
  cases eq : z.1.top with
  | none =>
    rw [eq] at flag
    change s.getReg .x10=0 at flag
    rw [if_pos flag] at up
    obtain ⟨t,ut,exit⟩:=failure f up
    exact ⟨4,_,by decide,(start.trans run).trans ut,exit⟩
  | some q =>
    rw [eq] at flag
    obtain ⟨one,left,right⟩:=flag
    rw [if_neg (by rw [one];decide)] at up
    have old : PairAt s 0x60000 (htShape 3) q:=⟨fit q eq,left,right⟩
    have kept : PairAt u 0x60000 (htShape 3) q :=
      pair (s:=s) (a:=0x60000) (b:=0x60000) (by decide) (fun _ _ => mem _) old
    have addr : Fold91.next (Fold91.next pc gate) fail=pc+16:=BitVec.add_assoc pc 4 12
    rw [addr] at m
    obtain ⟨t,ut,last,stack',fr,empty,heap⟩:=saved m up kept
    refine ⟨_,_,le_rfl,(start.trans run).trans ut,last.trans (BitVec.add_assoc pc 16 56),
      stack'.trans (sp.trans stack),inputs h inp ?_,heap,cache.keep ?_,empty⟩
    · intro a ha
      exact (fr a (by simp [frame];omega)).trans (mem a)
    · intro a ha _
      exact (fr a (by simp [frame];omega)).trans (mem a)
def budget:=Starts.Parts.preSteps+(Starts.steps 3+2+(Sr.UO.Retry.Lower.topLoopSteps+3)+SFit.lists 3)+32815
theorem start_run (h : p.Fits) (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) (hc : At p.image pc) {sub : Submission}
  (lay : sub.layout=layout69) (image : sub.image .sign=p.image)
  (children : Sr.TopE.Select.Children p.image 0x3488 0xfa0000) (sk : SecretKey) (msg : Message) :
  SimRun p.image (initialState sub .sign (sk,msg)) (Sparse.treeM searchP (skSeedOf sk)) budget
   fun t z c => ResultAt p pc sk msg t z∧c.blocks≤492598∧c.cycles≤Sr.UO.Retry.Lower.SFit2.layer 3+13622836:=by
 refine (p.sparseTree_spec h embeddedAt lay image children sk msg).then_steps_var ?_
 rintro s z c ⟨pick,fit,cache,inp,_,blocks,cap⟩ _
 have bootCap : Starts.Parts.preCycles=13590021:=by decide
 obtain ⟨k,t,hk,run,post⟩:=qGi h hc pick fit cache inp
 refine ⟨k,k,t,hk,run,post,?_,?_⟩ <;> simp only [ExecCost.add,Nat.add_zero] <;> omega
end ShrincsGolfCandidate.S2769.Machine.Survive.Release
