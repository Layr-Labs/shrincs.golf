import ShrincsGolfCandidate.Caps2833.Forest.GuardStore
import ShrincsGolfCandidate.Caps2833.Signer.Ordered

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev after (s : MachineState) (a : BitVec 256) := b113c (b110c (writeHash (b10f8 s) a))

theorem slot_ne (j : Fin 258) (k : Fin 4) (m : Fin 8) :
    src+BitVec.ofNat 64 (8*m.val)≠slot j+BitVec.ofNat 64 (8*k.val) := by
  intro eq
  have v:=congrArg BitVec.toNat eq
  have hi:=j.isLt
  have hk:=k.isLt
  have x : (src+BitVec.ofNat 64 (8*m.val)).toNat=0xdffe08+8*m.val := by fin_cases m <;> decide
  rw [x] at v
  simp only [slot,BitVec.toNat_add,BitVec.toNat_ofNat] at v
  omega

theorem slot_inj (a b : Nat) (ha : a≤258) (hb : b≤258) : slot a=slot b ↔ a=b := by
  constructor
  · intro h
    have e:=congrArg BitVec.toNat h
    simp only [slot,BitVec.toNat_ofNat] at e;omega
  · rintro rfl;rfl

private theorem tag_advance (l i : Nat) :
    BitVec.ofNat 64 (46+256*l+4096*i)+4096#64=BitVec.ofNat 64 (46+256*l+4096*(i+1)) := by
  rw [show 4096#64=BitVec.ofNat 64 4096 from rfl,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

private theorem next_pc (t : MachineState) (a b : Nat) (ha : a≤258) (hb : b≤258)
    (pa : t.getReg .x14=slot a) (pb : t.getReg .x24=slot b) :
    (b113c t).pc=(if a=b then 0x1140#64 else 0x10f8#64) := by
  change (if t.getReg .x14 != t.getReg .x24 then 0x10f8#64 else 0x1140#64)=_
  rw [pa,pb];by_cases eq:a=b
  · subst b;simp
  · have ne:=mt (slot_inj a b ha hb).1 eq
    simp [eq,ne]

/-- All 18 actual instructions in one addressed packet PRF iteration. -/
theorem one (s : MachineState) (pc : s.pc=0x10f8#64) (sk : SecretKey) (l tree i : Nat)
    (j : Fin 258) (endIdx : Nat) (le : endIdx≤258)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x24=slot endIdx) (inc : s.getReg .x23=4096#64) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 46 l tree i)) 18 (fun t ans c=>
      t=after s ans ∧ t.pc=(if j.val+1=endIdx then 0x1140#64 else 0x10f8#64) ∧
      t.getReg .x14=slot (j.val+1) ∧ t.getReg .x24=slot endIdx ∧ t.getReg .x23=4096#64 ∧
      Input t sk l tree (i+1) ∧
      (∀ k : Fin 4,t.getMem (slot j+BitVec.ofNat 64 (8*k.val))=ans.extractLsb' (64*k.val) 64) ∧
      (∀ x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
        (∀k:Fin 4,x≠slot j+BitVec.ofNat 64 (8*k.val))→ t.getMem x=s.getMem x) ∧
      c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (query s pc sk l tree i input).then_steps_var (M:=13)
  rintro t raw c ⟨rfl,cp,ss,q0,q1,q2,q3,keep,rfl⟩ _
  let u:=writeHash (b10f8 s) raw
  let v:=b110c u
  have ua : u.getReg .x14=slot j := addr
  obtain ⟨mem,header,pointer,fr⟩:=copy_words u ss j ua
  have copy:=step12 u cp ss j ua
  have branch:=b113c_steps v (by rfl) (by trivial)
  have st : v.getReg .x24=slot endIdx:=stop
  have add : u.getReg .x23=4096#64:=inc
  have keepSrc (m : Fin 8) : u.getMem (src+BitVec.ofNat 64 (8*m.val))=s.getMem (src+BitVec.ofNat 64 (8*m.val)) := by
    apply keep <;> fin_cases m <;> decide
  have unchanged (m : Fin 8) (nz : m.val≠0) :
      v.getMem (src+BitVec.ofNat 64 (8*m.val))=s.getMem (src+BitVec.ofNat 64 (8*m.val)) := by
    apply Eq.trans _ (keepSrc m)
    apply fr
    · revert m;decide
    · exact fun k=>slot_ne j k m
  have h0 : u.getMem src=s.getMem src := by simpa using keepSrc 0
  have tag : v.getMem src=BitVec.ofNat 64 (46+256*l+4096*(i+1)) := by
    rw [header,h0,input.addr,add,tag_advance]
  have pinj:=slot_inj (j.val+1) endIdx (by have :=j.isLt;omega) le
  refine ⟨13,13,after s raw,by decide,copy.trans branch,rfl,?_,pointer,stop,inc,?_,?_,?_,rfl⟩
  · exact next_pc v _ _ (by have :=j.isLt;omega) le pointer st
  · refine ⟨input.ptr,tag,(unchanged 1 (by decide)).trans input.treeId,(unchanged 2 (by decide)).trans input.key0,
      (unchanged 3 (by decide)).trans input.key1,(unchanged 4 (by decide)).trans input.z0,
      (unchanged 5 (by decide)).trans input.z1,(unchanged 6 (by decide)).trans input.z2,(unchanged 7 (by decide)).trans input.z3⟩
  · intro k
    apply (mem k).trans
    fin_cases k <;> first | simpa using q0 | exact q1 | exact q2 | exact q3
  · intro x hs hd hk
    have h:=fr x hs hk
    have d0:=hd 0
    exact h.trans (keep x (by simpa using d0) (hd 1) (hd 2) (hd 3))

#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open Signer ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def location (j : Nat) (k : Fin 4) := slot j+BitVec.ofNat 64 (8*k.val)
def region (j n : Nat) (x : Word) := ∃ i,i<n ∧ ∃ k : Fin 4,x=location (j+i) k
def stored (s : MachineState) (j : Nat) : List (BitVec 256) → Prop
 | [] => True
 | a::xs => (∀k:Fin 4,s.getMem (location j k)=a.extractLsb' (64*k.val) 64) ∧ stored s (j+1) xs

private theorem nextRegion (j n : Nat) (x : Word) :
    region j (n+1) x ↔ (∃ k : Fin 4,x=location j k) ∨ region (j+1) n x := by
  constructor
  · rintro ⟨i,hi,k,h⟩;cases i with
    | zero=>exact .inl ⟨k,by simpa using h⟩
    | succ i=>exact .inr ⟨i,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩
  · rintro (⟨k,h⟩|⟨i,hi,k,h⟩)
    · exact ⟨0,by omega,k,by simpa using h⟩
    · exact ⟨i+1,by omega,k,by simpa only [show j+1+i=j+(i+1) by omega] using h⟩

private theorem disjoint (j n : Nat) (k : Fin 4) (lim : j+n<258) : ¬ region (j+1) n (location j k) := by
  rintro ⟨i,hi,m,eq⟩
  have en:=congrArg BitVec.toNat eq
  have hk:=k.isLt;have hm:=m.isLt
  simp only [location,slot,BitVec.toNat_add,BitVec.toNat_ofNat] at en
  omega

def keep (s t : MachineState) (j n : Nat) := ∀x,x≠src→(∀k:Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val))→
    ¬region j n x→t.getMem x=s.getMem x

def clobbered : List Reg := [.x5,.x10,.x11,.x12,.x14]

theorem round_regs (s:MachineState) (x:BitVec 256) : RegsPreserved clobbered s (after s x) :=by
  intro r h
  cases r <;> first |rfl |simp [clobbered] at h

structure Done (sk : SecretKey) (l tree i j n : Nat) (s t : MachineState) (xs : List (BitVec 256)) (c : ExecCost) : Prop where
  pc : t.pc=0x1140#64
  ptr : t.getReg .x14=slot (j+n)
  stop : t.getReg .x24=slot (j+n)
  inc : t.getReg .x23=4096#64
  afterInput : Input t sk l tree (i+n)
  vals : stored t j xs
  frame : keep s t j n
  regs : RegsPreserved clobbered s t
  length : xs.length=n
  cost : c=⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem hash_loop (sk : SecretKey) (l tree n i j : Nat) (s : MachineState) (bound : j+n≤258)
    (pc : s.pc=if n=0 then 0x1140#64 else 0x10f8#64)
    (input : Input s sk l tree i) (addr : s.getReg .x14=slot j)
    (stop : s.getReg .x24=slot (j+n)) (inc : s.getReg .x23=4096#64) :
    SimRun signImage s (batch (fun b=>ask (Logical.privateQuery sk 46 l tree b)) n i)
      (18*n) (fun t xs c=>Done sk l tree i j n s t xs c) := by
  induction n generalizing i j s with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([] : List (BitVec 256)) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,addr,stop,inc,input,trivial,fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | succ n ih=>
    let k : Fin 258:=⟨j,by omega⟩
    have one':=one s (by simpa using pc) sk l tree i k (j+(n+1)) bound input addr stop inc
    let cont (a : BitVec 256) := do
      let xs ← batch (fun b=>ask (Logical.privateQuery sk 46 l tree b)) n (i+1)
      pure (a::xs)
    have full:=one'.bind (m₂:=18*n) (ideal₂:=cont)
      (P₂:=fun t a _ u ys c=>∃xs,ys=a::xs ∧ Done sk l tree (i+1) (j+1) n t u xs c) (fun t raw z h _=>by
        obtain ⟨_,atPc,pointer,end',inc',inp,_,_,_⟩:=h
        have eq:(j+1=j+(n+1)) ↔ n=0:=by omega
        have next:t.pc=(if n=0 then 0x1140#64 else 0x10f8#64) := by simpa only [k,eq] using atPc
        have rest:=ih (i+1) (j+1) t (by omega) next inp pointer (by simpa only [show (j+1+n)=j+(n+1) by omega] using end') inc'
        have mapped:=rest.map (fun xs : List (BitVec 256)=>raw::xs)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨xs,pr,rfl⟩ _;exact ⟨xs,rfl,pr⟩)
    rw [batch]
    apply full.conseq (by omega)
    rintro t ys z ⟨u,raw,c1,c2,⟨stepState,_,_,_,_,_,single,preserve,rfl⟩,_,⟨xs,rfl,rest⟩,_,rfl⟩ _
    have jEq:j+1+n=j+(n+1):=by omega
    have iEq:i+1+n=i+(n+1):=by omega
    refine ⟨rest.pc,by simpa only [jEq] using rest.ptr,by simpa only [jEq] using rest.stop,rest.inc,
      by simpa only [iEq] using rest.afterInput,⟨?_,rest.vals⟩,?_,?_,by simp [rest.length],?_⟩
    · intro m
      have g:=valid_slots k m
      have ds : location j m≠src := g.2 4
      exact (rest.frame _ ds (fun a=>g.2 ⟨a.val,by omega⟩) (disjoint j n m (by omega))).trans (single m)
    · intro x hs hd no
      have both := not_or.mp (fun h=>no ((nextRegion j n x).2 h))
      exact (rest.frame x hs hd both.2).trans (preserve x hs hd (fun k he=>both.1 ⟨k,he⟩))
    · intro r hr
      exact (rest.regs r hr).trans (stepState ▸ round_regs s raw r hr)
    · rw [rest.cost]
      simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms hash_loop
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end
