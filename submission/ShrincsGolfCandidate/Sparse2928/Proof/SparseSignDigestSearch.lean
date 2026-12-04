import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestAttempt
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestBranch
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicSign
namespace ShrincsGolfCandidate.Sparse2928.SignDigestSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignDigestAttempt
set_option maxRecDepth 64000
set_option maxHeartbeats 800000
local instance (a : Word) : Decidable (SignDigestAttempt.outside a) := by
  unfold SignDigestAttempt.outside SignDecodeFrame.outside;infer_instance

def scan (answer : Tape) (m : Message) (salt : BitVec 128) (i n : Nat) :
    Nat→Option (Nat×DigestGate.Coordinates) × Nat
  | 0 => (none,0)
  | fuel+1 => match DigestGate.read (answer i (_root_.Sparse2928.digestQ n salt m)) with
    | some coord => (some (n,coord),1)
    | none => let next:=scan answer m salt (i+1) (n+1) fuel
              (next.1,next.2+1)

structure Frame (s t : MachineState) : Prop where
  regs : ∀ r,keep r → t.getReg r=s.getReg r
  mem : ∀ a,SignDigestAttempt.outside a → a≠ctrAddr → t.getMem a=s.getMem a

theorem Frame.trans {s t u : MachineState} (a:Frame s t) (b:Frame t u) : Frame s u :=
  ⟨fun r h=>(b.regs r h).trans (a.regs r h),fun addr h hn=>(b.mem addr h hn).trans (a.mem addr h hn)⟩
theorem kept {s t} (f:Frame s t) (reg:Registers s) : Registers t :=
  ⟨(f.regs .x2 (by decide)).trans reg.stack,(f.regs .x8 (by decide)).trans reg.tag,(f.regs .x9 (by decide)).trans reg.sig,
   (f.regs .x19 (by decide)).trans reg.msg,(f.regs .x20 (by decide)).trans reg.dest1,(f.regs .x21 (by decide)).trans reg.dest2,
   (f.regs .x23 (by decide)).trans reg.counter⟩

theorem sources {s t m salt} (f:Frame s t) (fields:Sources s m salt) : Sources t m salt := by
  refine ⟨(f.mem _ (by decide +kernel) (by decide)).trans fields.salt0,
    (f.mem _ (by decide +kernel) (by decide)).trans fields.salt1,?_⟩
  intro i
  exact (f.mem _ (by fin_cases i <;> decide +kernel) (by fin_cases i <;> decide)).trans (fields.msg i)

theorem table {s t} (f:Frame s t) (d:SignDecodeData.Present s) : SignDecodeData.Present t := by
  intro a h
  have outside:SignDigestAttempt.outside a := by
    unfold SignDigestAttempt.outside SignDecodeFrame.outside;omega
  have ne:a≠ctrAddr := by intro eq;rw [eq] at h;contradiction
  exact (f.mem a outside ne).trans (d a h)

def Post (t : MachineState) : Option (Nat×DigestGate.Coordinates)→Prop
  | none => t.pc=0x2afc ∧ t.getReg .x11=W (2^25) ∧ SignDigestTail.counter t (2^25)
  | some (n,coord) => t.pc=0x2998 ∧ t.getReg .x11=W n ∧ SignDigestTail.counter t n ∧ SignDecodeView.Reader t coord

private theorem reader_congr {s t c} (v : SignDecodeView.Reader s c) (hm:t.mem=s.mem) : SignDecodeView.Reader t c := by
  have w (a : Word) : t.getWord32 a=s.getWord32 a := congrArg (fun m=>SignDecodeReadback.read32 m a) hm
  exact ⟨⟨(congrFun hm _).trans v.pos,(congrArg BitVec.toNat (w _)).trans v.initial,
    fun j=>(congrArg BitVec.toNat (w _)).trans (v.owners j),fun j=>(congrArg BitVec.toNat (w _)).trans (v.edges j)⟩,
    fun j k=>(congrArg BitVec.toNat (w _)).trans (v.middle j k),fun k=>(congrArg BitVec.toNat (w _)).trans (v.terminal k)⟩
theorem driver (answer : Tape) (m : Message) (salt : BitVec 128) (fuel : Nat) (i n : Nat) (s : MachineState)
    (count : n+fuel=2^25) (nonzero:0<fuel) (pc:s.pc=0x28d0) (reg:Registers s)
    (src:Sources s m salt) (table0:SignDecodeData.Present s)
    (r:s.getReg .x11=W n) (c:SignDigestTail.counter s n) :
    let v:=scan answer m salt i n fuel
    ∃ k cost t, Trace Images.signImage answer i s k cost v.2 v.2 t ∧ k≤8650*v.2 ∧ cost≤8650*v.2 ∧
      v.2≤fuel ∧ Frame s t ∧ Post t v.1 := by
  induction fuel generalizing n i s with
  | zero => omega
  | succ g ih =>
    dsimp only
    have bound:n<2^25:=by omega
    obtain ⟨k,cost,t,path,kb,cb,pc',pf,sel⟩:=SignDigestAttempt.attempt answer i s m salt n pc reg src r bound table0
    have tp:Frame s t:=⟨pf.regs,fun a h _=>pf.mem a h⟩
    have tr:=kept tp reg
    have copy:SignDigestTail.counter t n := by
      unfold SignDigestTail.counter at *
      rw [pf.mem ctrAddr (by decide +kernel)];exact c
    cases hit:DigestGate.read (answer i (_root_.Sparse2928.digestQ n salt m)) with
    | some co =>
      rw [hit] at sel
      obtain ⟨u,done,pcu,ru,regs,mem⟩:=SignDigestBranch.yes_run t n pc' tr.counter sel.1 copy bound
      have past:=path.trans (Trace.ofSteps done)
      simp only [scan,hit]
      have f:Frame t u:=⟨regs,fun a _ _ => congrFun mem a⟩
      exact ⟨_,_,u,past,by omega,by omega,by omega,tp.trans f,pcu,ru,
        (congrArg (fun m : Word→Word => (m ctrAddr).extractLsb' 0 32) mem).trans copy,reader_congr sel.2 mem⟩
    | none =>
      rw [hit] at sel
      obtain ⟨u,branch,bpc,ur,uc,uf⟩:=SignDigestBranch.no_run t n pc' tr.counter sel copy bound
      have past:=path.trans (Trace.ofSteps branch)
      have fr:Frame s u:=tp.trans ⟨uf.regs,fun a _ ne=>uf.mem a ne⟩
      cases g with
      | zero =>
        have full:n+1=2^25:=by omega
        rw [if_neg (by omega)] at bpc
        have ur':u.getReg .x11=W (2^25) := ur.trans (congrArg W full)
        obtain ⟨endst,terminal,fin,x11,rg,me⟩:=SignDigestBranch.exhausted u bpc ur'
        have finished:=past.trans (Trace.ofSteps terminal)
        simp only [scan,hit]
        refine ⟨_,_,_,finished,by omega,by omega,by omega,fr.trans ⟨rg,fun a _ _ => congrFun me a⟩,fin,x11,?_⟩
        exact (congrArg (fun m : Word→Word=>(m ctrAddr).extractLsb' 0 32) me).trans (full ▸ uc)
      | succ g =>
        rw [if_pos (by omega)] at bpc
        obtain ⟨k2,c2,v,tail,hk,hc,hq,fr2,post⟩:=ih (i+1) (n+1) u (by omega) (by omega) bpc (kept fr reg)
          (sources fr src) (table fr table0) ur uc
        have whole:=past.trans tail
        have unroll : scan answer m salt i n (g+1+1)=
            ((scan answer m salt (i+1) (n+1) (g+1)).1,(scan answer m salt (i+1) (n+1) (g+1)).2+1) := by
          rw [scan,hit]
        rw [unroll];dsimp only
        have one (q : Nat):1+q=q+1 := by omega
        exact ⟨_,_,v,by simpa only [one] using whole,by omega,by omega,by omega,fr.trans fr2,post⟩

end ShrincsGolfCandidate.Sparse2928.SignDigestSearch
#print axioms ShrincsGolfCandidate.Sparse2928.SignDigestSearch.driver
