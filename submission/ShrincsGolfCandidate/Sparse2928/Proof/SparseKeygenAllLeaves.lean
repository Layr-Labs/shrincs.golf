import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeafRound
namespace ShrincsGolfCandidate.Sparse2928.KeygenAllLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain KeygenLeafRound
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

def area (a : Word) := outside a ∧ (a.toNat<0xff9ce8 ∨ 0xffb4e8≤a.toNat)
def atWord (j k : Nat) := KeygenLeafStore.slot j+BitVec.ofNat 64 (8*k)
def limb (root : Node) (k : Fin 3) : Word := if k.val=0 then root.1 else if k.val=1 then root.2 else 0
def leaves (answer : Tape) (i : Nat) (sk : SecretKey) (l : Fin 256) :=
  leafOn answer (i+1421*l.val) sk l

structure Row (s t : MachineState) (leaves : Fin 256→Node) (n : Nat) : Prop where
  pc : t.pc=KeygenLeafStore.next n
  counter : t.getReg .x9=20
  index : t.getReg .x18=BitVec.ofNat 64 n
  regs (r) : KeygenLeafStart.held r → t.getReg r=s.getReg r
  mem (a) : area a → t.getMem a=s.getMem a
  words (l : Fin 256) (h : l.val<n) (k : Fin 3) : t.getMem (atWord l.val k.val)=limb (leaves l) k

private theorem addrVal (l : Fin 256) (k : Fin 3) : (atWord l.val k.val).toNat=0xff9ce8+24*l.val+8*k.val := by
  unfold atWord KeygenLeafStore.slot
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem apart (a : Word) (l : Fin 256) (h : a.toNat<0xff9ce8 ∨ 0xffb4e8≤a.toNat) : outsideRow a l.val := by
  have each (k : Fin 3) : a≠atWord l.val k.val := by intro eq;rw [eq,addrVal] at h;omega
  exact ⟨fun e=>each 0 (e.trans (BitVec.add_zero _).symm),each 1,each 2⟩

private theorem slots (a b : Fin 256) (lt : a.val<b.val) (k : Fin 3) :
    outsideRow (atWord a.val k.val) b.val := by
  have each (q : Fin 3) : atWord a.val k.val≠atWord b.val q.val := by
    intro eq;have x:=congrArg BitVec.toNat eq;rw [addrVal,addrVal] at x;omega
  exact ⟨fun e=>each 0 (e.trans (BitVec.add_zero _).symm),each 1,each 2⟩

private theorem external (i : Fin 256) (j : Fin 3) : outside (atWord i.val j.val) := by
  unfold outside;rw [addrVal]
  refine ⟨Or.inr (by omega),Or.inl (by omega),Or.inl (by omega),?_,?_⟩
  · intro e;have n:=congrArg BitVec.toNat e;rw [addrVal] at n;change 0xff9ce8+24*i.val+8*j.val=0xff9a38 at n;omega
  · intro e;have n:=congrArg BitVec.toNat e;rw [addrVal] at n;change 0xff9ce8+24*i.val+8*j.val=0xff9a40 at n;omega

private theorem cfg (s t : MachineState) (sk : SecretKey) (n : Nat) (roots : Fin 256→Node)
    (c : Config s sk) (row : Row s t roots n) : Config t sk := by
  let R (r : Reg) (h : KeygenLeafStart.held r) :=row.regs r h
  let M (a : Word) (h : area a) :=row.mem a h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  any_goals first | exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.stack |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.one |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.tree |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.sub |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.steps |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.buf |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.pad |
    exact (R _ (by unfold KeygenLeafStart.held;decide)).trans c.limit
  any_goals first | exact (M _ (by unfold area outside;decide)).trans c.base |
    exact (M _ (by unfold area outside;decide)).trans c.unselected |
    exact (M _ (by unfold area outside;decide)).trans c.layer |
    exact (M _ (by unfold area outside;decide)).trans c.secret |
    exact (M _ (by unfold area outside;decide)).trans c.low |
    exact (M _ (by unfold area outside;decide)).trans c.high |
    exact (M _ (by unfold area outside;decide)).trans c.null |
    exact (M _ (by unfold area outside;decide)).trans c.count |
    exact (M _ (by unfold area outside;decide)).trans c.type |
    exact (M _ (by unfold area outside;decide)).trans c.length |
    exact (M _ (by unfold area outside;decide)).trans c.stop |
    exact (M _ (by unfold area outside;decide)).trans c.out |
    exact (M _ (by unfold area outside;decide)).trans c.nwords |
    exact (M _ (by unfold area outside;decide)).trans c.padded |
    exact (M _ (by unfold area outside;decide)).trans c.leaves
  intro j;apply (M _ ?_).trans (c.treeBytes j)
  unfold area outside;clear * - j;revert j;decide +kernel

theorem run (answer : Tape) (i : Nat) (sk : SecretKey) (s : MachineState) (config : Config s sk)
    (pc : s.pc=0x1270) (count : s.getReg .x9=20) (idx : s.getReg .x18=0) (n : Nat) (bound : n≤256) :
    ∃ k c t,Trace Images.keygenImage answer i s k c (1426*n) (1421*n) t ∧
      k≤45000*n ∧ c≤258000*n ∧ Row s t (leaves answer i sk) n := by
  induction n with
  | zero =>
    exact ⟨0,0,s,Trace.empty i s,by decide,by decide,pc,count,idx,fun _ _=>rfl,fun _ _=>rfl,fun _ bad=>False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨k,c,u,heads,hk,hc,row⟩:=ih (by omega)
    let l : Fin 256:=⟨n,by omega⟩
    obtain ⟨kk,cc,t,one,hn,he,leaf⟩:=KeygenLeafRound.run answer (i+1421*n) sk l u (cfg s u sk n _ config row)
      (row.pc.trans (if_neg (by omega))) row.counter row.index
    have tr:=heads.trans one
    refine ⟨_,_,t,tr.costs rfl rfl (by omega) (by omega),by omega,by omega,leaf.pc,leaf.counter,leaf.leaf,
      fun r hr=>(leaf.regs r hr).trans (row.regs r hr),fun a ha=>(leaf.mem a ha.1 (apart a l ha.2)).trans (row.mem a ha),?_⟩
    intro j hj b
    by_cases eq : j=l
    · subst j;fin_cases b
      · exact (congrArg t.getMem (BitVec.add_zero (KeygenLeafStore.slot l.val))).trans leaf.low
      · exact leaf.high
      · exact leaf.top
    · have lt : j.val<l.val := by have ne : j.val≠n:=fun h=>eq (Fin.ext h);change j.val<n;omega
      exact (leaf.mem _ (external j b) (slots j l lt b)).trans (row.words j lt b)

theorem fixed (h : Hash) (i : Nat) (sk : SecretKey) (l : Fin 256) :
    leaves (fun _ => h) i sk l=Frames.topLeaf h sk l.val :=
  (KeygenLeafRound.fixed_leaf h _ sk l).trans (PublicKeygen.eval_leaf h sk l.val)
end ShrincsGolfCandidate.Sparse2928.KeygenAllLeaves
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenAllLeaves.run
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenAllLeaves.fixed
