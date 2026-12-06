import ShrincsGolfCandidate.Caps2833.KG.Call
import ShrincsGolfCandidate.Caps2833.KG.PacketCopy
import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.KG.Caps
import ShrincsGolfCandidate.Caps2833.KG.CohortTransfers
import ShrincsGolfCandidate.Caps2833.PacketZeroKeygen

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KeygenBoot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

shrincs_block path := pathRun {} literalImage 0x114c#64 47 0x1094#64 Call.bootPath.res.st

private def small (w : Addr×E) : Bool := w.1.base.isNone && decide (w.1.off.toNat<0xfffc40)
private theorem only_stack : path.res.st.mem.all small = true :=by decide +kernel

/-- Only the saved caller frame, tree frame and request scratch have been initialized:
every byte of the immutable keygen data segment still has its original value. -/
theorem rom (s : MachineState) (x : Word) (high : 0xfffc40≤x.toNat) :
    (path.res.toState s).getMem x=s.getMem x :=by
  apply Result.toState_getMem_frame
  intro w hw
  have sm:=List.all_eq_true.mp only_stack w hw
  rcases w with ⟨⟨b,off⟩,v⟩
  cases b with
  | none=>
    change (true && decide (off.toNat<0xfffc40))=true at sm
    have low : off.toNat<0xfffc40:=of_decide_eq_true sm
    change x≠off
    intro e;rw [e] at high;omega
  | some _=>contradiction

theorem entry (sk : SecretKey) :
   let t:=path.res.toState (KeygenState.start sk)
   Steps keygenImage (Call.entered sk) 46 49 t ∧ Round.Ready t sk 0 ∧ t.getReg .x9=0x220000#64 ∧
   t.getReg .x13=0 ∧ t.getReg .x22=24 ∧ t.getReg .x2=0xdffee0#64 :=by
   let s:=KeygenState.start sk
   obtain ⟨pc,lo,hi⟩:=KeygenState.secret sk
   have run := (pathRun_sound {} literalImage 0x114c#64 s 47 0x1094#64 Call.bootPath.res.st path.res path (by simp [path.res])).1
   rw [literal_eq] at run
   exact ⟨run,⟨rfl,⟨rfl,rfl,rfl,lo,hi,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem contains_rom (sk : SecretKey) (x : Word) (high : 0xfffc40≤x.toNat) {n : Nat} (i : Fin n) (room : n≤258) :
    Round.Outside i.val x :=by
  have ix:=i.isLt
  refine ⟨?_,?_,?_⟩
  · intro eq;rw [eq] at high;norm_num [PacketCopy.src,PacketCopy.sp] at high
  · intro j eq;have ej:=congrArg BitVec.toNat eq;have bound:=j.isLt
    simp [PacketCopy.dst,PacketCopy.sp,BitVec.toNat_add] at ej;omega
  · intro j eq;have ej:=congrArg BitVec.toNat eq;rw [PacketFrame.cell_nat _ (by omega) _] at ej;have bound:=j.isLt;omega

#print axioms entry
#print axioms rom
end ShrincsGolfCandidate.Caps2833.KG.TreeBoot
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Prepared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000

structure Input (sk : SecretKey) (s : MachineState) (a : List (BitVec 256)) : Prop where
  pc : s.pc=0x1990#64
  raw : s.getReg .x10=0x160000#64
  group : s.getReg .x11=512#64
  out : s.getReg .x12=0x220000#64
  ret : s.getReg .x1=0x11ac#64
  stack : s.getReg .x2=0xdffee0#64
  len : a.length=258
  tape (j : Fin 258) (k : Fin 4) : s.getMem (PacketFrame.cellWord j k)=PacketFrame.dataWord (a[j.val]?.getD 0) k
  rom (x : Word) (high : 0xfffc40≤x.toNat) : s.getMem x=(KeygenState.start sk).getMem x

theorem first (sk : SecretKey) : SimRun keygenImage (Call.entered sk)
    (Signer.batch (fun j=>Signer.ask (Logical.privateQuery sk 45 3 0 j)) 258 0) 4696 (fun s a c=>
      Input sk s a ∧ c=⟨4696,58+(17+ORACLE_QUERY_RISCV_CYCLES)*258,258,258⟩) := by
  obtain ⟨toLoop,ready,pool,off,width,sp⟩:=TreeBoot.entry sk
  have sources:=SimRun.steps_then toLoop (Batch.run sk 0 258 (by decide) _ ready)
  apply sources.then_steps_var (M:=6)
  rintro s a c ⟨c1,⟨next,rfl,len,regs,tape,memory⟩,_,rfl⟩ _
  obtain ⟨step,pc,p,g,o,ret,stk,m⟩:=ExpandCall.first s next.pc
    ((regs .x9 (by decide)).trans pool) ((regs .x13 (by decide)).trans off) ((regs .x22 (by decide)).trans width)
  refine ⟨6,9,_,by decide,step,⟨pc,p,g,o,ret,stk.trans ((regs .x2 (by decide)).trans sp),len,?_,?_⟩,rfl⟩
  · intro j k;exact (m _).trans (by simpa only [Nat.zero_add] using tape j k)
  · intro x high
    apply (m x).trans
    apply (memory x ?_).trans (TreeBoot.rom _ x high)
    intro idx;simpa only [Nat.zero_add] using TreeBoot.contains_rom sk x high idx (by decide)
#print axioms first
end ShrincsGolfCandidate.Caps2833.KG.Prepared
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Prepared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketContract
set_option autoImplicit false
set_option maxHeartbeats 280000

theorem arguments {s : MachineState} {sk : SecretKey} {ans : List (BitVec 256)} (arg : Input sk s ans) :
  Arguments s 512 0x160000#64 0x220000#64 0xdffa80#64 (keygenTables 512) 0xffff60#64 (fun i=>ans[i]?.getD 0) :=by
  refine ⟨arg.raw,arg.group,arg.out,arg.stack,Or.inl rfl,by decide,by decide,by decide,by decide,
    ⟨by decide⟩,⟨by decide⟩,⟨by decide⟩,⟨by decide⟩,by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi k
    have idx := arg.tape ⟨i,hi⟩ k
    have eq : PacketFrame.cellWord i k=0x160000#64+BitVec.ofNat 64 (32*i+8*k.val) :=by
      unfold PacketFrame.cellWord PacketCopy.cell
      rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc]
    rw [eq] at idx;exact idx
  · exact Threshold.congr _ _ _ (Or.inl rfl) (Threshold.loaded sk 512 (Or.inl rfl)) arg.rom
  · exact (arg.rom _ (by decide)).trans (Rom.magic_word sk)

/-- First 512 completed labels of physical key generation, with the decoder contract isolated. -/
theorem first_expansion (sk : SecretKey) (decoder : KeygenCall) :
  SimRun keygenImage (Call.entered sk)
    (Signer.batch (fun j=>Signer.ask (Logical.privateQuery sk 45 3 0 j)) 258 0) (4696+3500000) (fun u ans c=>
      u.pc=0x11ac#64 ∧ NodesAt u 0x220000#64 512 (fun i=>ans[i]?.getD 0) ∧ c.calls=258 ∧ c.blocks=258 ∧
      c.cycles≤58+(17+ORACLE_QUERY_RISCV_CYCLES)*258+5000000) :=by
  apply (first sk).then_steps_var (M:=3500000)
  rintro s ans c ⟨arg,rfl⟩ _
  obtain ⟨k,cy,u,steps,limit,cost,out⟩:=decoder s 512 0x160000#64 0x220000#64 0xdffa80#64
    (fun i=>ans[i]?.getD 0) arg.pc (arguments arg)
  exact ⟨k,cy,u,limit,steps,by rw [out.pc,arg.ret];rfl,out.nodes,rfl,rfl,by simp only [ExecCost.add];omega⟩
#print axioms arguments
#print axioms first_expansion
end ShrincsGolfCandidate.Caps2833.KG.Prepared
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketContract Cohorts
set_option autoImplicit false
set_option maxHeartbeats 320000

abbrev group (i : Fin 14) := (cohort i.val).size
structure Passing (s : MachineState) (sk : SecretKey) (i : Fin 14) (answers : List Logical.Dig) : Prop where
  pc : s.pc=0x1990#64
  raw : s.getReg .x10=0x160000#64
  count : s.getReg .x11=BitVec.ofNat 64 (group i)
  out : s.getReg .x12=dest i.val
  stack : s.getReg .x2=0xdffee0#64
  tape : ∀ j:Fin (queryCount i.val),∀ k:Fin 4,s.getMem (PacketFrame.cellWord j.val k)=PacketFrame.dataWord (answers[j.val]?.getD 0) k
  rom : ∀ x:Word,0xfffc40≤x.toNat→s.getMem x=(KeygenState.start sk).getMem x

private theorem area : ∀ i:Fin 14,
   let p:=dest i.val
   let g:=group i
   let tbl:=keygenTables g
   (g=512 ∨ g=44 ∨ g=296) ∧ p.toNat%8=0 ∧ tbl.toNat%4=0 ∧
   (0x160000:Nat)+32*physicalCount g≤MEMORY_BYTES ∧ p.toNat+24*g≤MEMORY_BYTES ∧
   tbl.toNat+4*PacketAlgorithm.boundWidth g≤MEMORY_BYTES ∧
   0x160000+32*physicalCount g+8≤0xdffa80 ∧ p.toNat+24*g+8≤0xdffa80 ∧
   0x160000+32*physicalCount g+8≤p.toNat ∧ 0xdffa80+1120≤tbl.toNat :=by decide +kernel

theorem args (s : MachineState) (sk : SecretKey) (i : Fin 14) (answers : List Logical.Dig) (h : Passing s sk i answers) :
  Arguments s (group i) 0x160000#64 (dest i.val) 0xdffa80#64 (keygenTables (group i)) 0xffff60#64 (fun j=>answers[j]?.getD 0) :=by
  obtain ⟨ok,align,ta,source,output,table,sb,ob,so,st⟩:=area i
  refine ⟨h.raw,h.count,h.out,h.stack,ok,by decide,by decide,align,ta,⟨source⟩,⟨output⟩,⟨by decide⟩,⟨table⟩,
    sb,ob,so,⟨st,by decide⟩,?_,Threshold.congr _ _ _ ok (Threshold.loaded sk _ ok) h.rom,(h.rom _ (by decide)).trans (Rom.magic_word sk)⟩
  intro j hj k
  have found:=h.tape ⟨j,hj⟩ k
  have eq:PacketFrame.cellWord j k=0x160000#64+BitVec.ofNat 64 (32*j+8*k.val):=by
    unfold PacketFrame.cellWord PacketCopy.cell;rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq] at found;exact found

theorem run (decoder : KeygenCall) (s : MachineState) (sk : SecretKey) (i : Fin 14) (answers : List Logical.Dig)
    (h : Passing s sk i answers) : ∃ k cy t,Steps keygenImage s k cy t ∧ k≤3500000 ∧ cy≤5000000 ∧
    Result s t (group i) (dest i.val) 0xdffa80#64 (fun j=>answers[j]?.getD 0) :=
  decoder s _ _ _ _ _ h.pc (args s sk i answers h)
#print axioms args
#print axioms run
end ShrincsGolfCandidate.Caps2833.KG.CohortTransfer
end

section

namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.MergeBlock
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
abbrev sp : Word := 0xdffee0#64
abbrev src : Word := sp+72
abbrev dst : Word := sp+40

def qBlock (w tree a b c d : Word) : Query := qBlock1 w tree a b c d 0 0
/-- Shared merge layout; the same query layout occurs in the verifier and signer. -/
theorem logical (l level j tree left right : Nat) :
    qBlock (.ofNat 64 (32+256*l+4096*level+65536*j)) (.ofNat 64 tree)
      (.ofNat 64 left) (.ofNat 64 (left/2^64)) (.ofNat 64 right) (.ofNat 64 (right/2^64))
      =Logical.mergeQuery l level j tree left right := by
  unfold qBlock Logical.mergeQuery Logical.oneBlock qBlock1
  apply congrArg (fun x : BitVec 512=>(⟨0,x⟩ : Query))
  unfold packWords
  apply congrArg (BitVec.ofNat 512)
  simp [Fin.sum_univ_succ,BitVec.toNat_ofNat,Logical.packWords]
  ring

def frame (s : MachineState) := qBlock (s.getMem src) (s.getMem (src+8))
  (s.getMem (src+16)) (s.getMem (src+24)) (s.getMem (src+32)) (s.getReg .x11)

theorem input (s : MachineState) (stack : s.getReg .x2=sp) : hashInput (b14f8 s)=frame s := by
  apply hashInput_eq_qBlock1 _ src
  · change s.getReg .x2+72#64=src;rw [stack];rfl
  · rfl
  · decide
  · decide
  all_goals simp [b14f8,Result.toState_getMem,b14f8Sym.res,memEval,Addr.eval,E.eval,stack,src,sp,BinOp.eval]

theorem query (s : MachineState) (pc : s.pc=0x14f8#64) (stack : s.getReg .x2=sp) (l level j tree left right : Nat)
    (header : s.getMem src=BitVec.ofNat 64 (32+256*l+4096*level+65536*j))
    (treeId : s.getMem (src+8)=BitVec.ofNat 64 tree)
    (a : s.getMem (src+16)=BitVec.ofNat 64 left)
    (b : s.getMem (src+24)=BitVec.ofNat 64 (left/2^64))
    (c : s.getMem (src+32)=BitVec.ofNat 64 right)
    (d : s.getReg .x11=BitVec.ofNat 64 (right/2^64)) :
    SimRun keygenImage s (qQuery (Logical.mergeQuery l level j tree left right)) 8 (fun t ans z=>
      t=writeHash (b14f8 s) ans ∧ t.pc=0x1518#64 ∧ z=⟨8,7+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b14f8 s
  have us:u.getReg .x10=src:=by change s.getReg .x2+72#64=src;rw [stack];rfl
  have ud:u.getReg .x12=dst:=by change s.getReg .x2+40#64=dst;rw [stack];rfl
  have valid:=hashArgumentsValid_of u src dst 1 us rfl ud (by decide) (by decide) (by decide) (by decide) (by decide)
  have inp:hashInput u=Logical.mergeQuery l level j tree left right := by
    rw [input _ stack,frame,header,treeId,a,b,c,d,logical]
  have front:=b14f8_steps s pc (by simp [Result.obligs,b14f8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack,sp];decide)
  apply (SimRun.steps_then front (SimRun.of_hash (b1514_fetch u rfl) rfl valid inp)).conseq (by decide)
  rintro t raw z ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,rfl,rfl⟩

#print axioms query
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end
