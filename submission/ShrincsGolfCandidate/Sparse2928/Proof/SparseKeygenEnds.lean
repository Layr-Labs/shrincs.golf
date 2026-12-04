import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenTip
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenStore
namespace ShrincsGolfCandidate.Sparse2928.KeygenEnds
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

def regHeld (r : Reg) := KeygenTip.kept r ∧ r≠.x20
def memHeld (a : Word) := KeygenTip.outside a ∧ (a.toNat<0xff9aa8 ∨ 0xff9c88≤a.toNat)
def atWord (j k : Nat) := KeygenStore.slot j+BitVec.ofNat 64 (8*k)
def word (x : Node129) (k : Fin 3) := if k.val=0 then x.1 else if k.val=1 then x.2.1 else topBit64 x.2.2
def ends (answer : Tape) (i : Nat) (sk : SecretKey) (l : Nat) (d : Fin 20) :=
  KeygenTip.endpoint answer (i+71*d.val) sk l d.val

structure Row (s t : MachineState) (v : Fin 20→Node129) (n : Nat) : Prop where
  pc : t.pc=KeygenStore.next n
  counter : t.getReg .x20=BitVec.ofNat 64 n
  regs (r : Reg) : regHeld r → t.getReg r=s.getReg r
  mem (a : Word) : memHeld a → t.getMem a=s.getMem a
  words (d : Fin 20) (h : d.val<n) (k : Fin 3) : t.getMem (atWord d.val k.val)=word (v d) k

private theorem outside_slot (a : Word) (j : Fin 20) (hi : a.toNat<0xff9aa8 ∨ 0xff9c88≤a.toNat) (k : Fin 3) :
    a≠atWord j.val k.val := by
  have lim : 0xff9aa8≤(atWord j.val k.val).toNat ∧ (atWord j.val k.val).toNat<0xff9c88 := by
    clear * - j k;revert j k;decide +kernel
  intro eq;rw [eq] at hi;omega

private theorem split_slot (j d : Fin 20) (k m : Fin 3) (ne : j.val<d.val) :
    atWord j.val k.val≠atWord d.val m.val := by
  revert j d k m;decide +kernel

private theorem outside_scratch (j : Fin 20) (k : Fin 3) : KeygenTip.outside (atWord j.val k.val) := by
  unfold KeygenTip.outside;revert j k;decide +kernel

theorem tipInput (s t : MachineState) (sk : SecretKey) (l : Nat) (n : Fin 20) (v : Fin 20→Node129)
    (h : KeygenTip.Input s sk l 0) (row : Row s t v n.val) : KeygenTip.Input t sk l n.val := by
  have regs (r : Reg) (hr : regHeld r) := row.regs r hr
  have mem (a : Word) (ha : memHeld a) := row.mem a ha
  refine ⟨⟨?_,?_,?_,?_,?_,row.counter,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact row.pc.trans (if_neg (by omega))
  any_goals first | apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.stack |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.sub |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.buf |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.core |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.leafReg |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.one |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.tree |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.keep |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.count |
    apply (regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans h.padding
  any_goals first | exact (mem _ (by unfold memHeld KeygenTip.outside;decide)).trans h.layer |
    exact (mem _ (by unfold memHeld KeygenTip.outside;decide)).trans h.secret |
    exact (mem _ (by unfold memHeld KeygenTip.outside;decide)).trans h.low |
    exact (mem _ (by unfold memHeld KeygenTip.outside;decide)).trans h.high |
    exact (mem _ (by unfold memHeld KeygenTip.outside;decide)).trans h.null
  intro j;apply (mem _ ?_).trans (h.treeBytes j)
  unfold memHeld KeygenTip.outside;clear * - j;revert j;decide +kernel

theorem advance (answer : Tape) (i : Nat) (sk : SecretKey) (l : Nat) (d : Fin 20)
    (s t : MachineState) (v : Fin 20→Node129) (ev : v=ends answer i sk l)
    (h : KeygenTip.Input s sk l 0) (last : s.getReg .x27=20) (hl : l<256) (row : Row s t v d.val) :
    ∃ k c u, Trace Images.keygenImage answer (i+71*d.val) t k c 71 71 u ∧
      k≤2097 ∧ c≤12707 ∧ Row s u v (d.val+1) := by
  have hh:=tipInput s t sk l d v h row
  obtain ⟨k,c,z,hz,nk,nc,tip⟩:=KeygenTip.run answer (i+71*d.val) t sk l d.val hl d.isLt hh
  have h27 : t.getReg .x27=20 := (row.regs _ (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide)).trans last
  obtain ⟨st,store⟩:=KeygenStore.run z d _ tip.pc
    ((tip.frame.regs _ (by unfold KeygenTip.kept KeygenSeedHead.holds;decide)).trans hh.stack)
    ((tip.frame.regs _ (by unfold KeygenTip.kept KeygenSeedHead.holds;decide)).trans hh.digitReg)
    tip.idx ((tip.frame.regs _ (by unfold KeygenTip.kept KeygenSeedHead.holds;decide)).trans h27) tip.lo tip.hi tip.top
  let u:=KeygenStore.store.res.toState z
  have mem (a : Word) (no : ∀ k : Fin 3,a≠atWord d.val k.val) : u.getMem a=z.getMem a := by
    apply store.frame a _ (no 1) (no 2)
    simpa [atWord] using no 0
  refine ⟨_,_,u,hz.trans (Trace.ofSteps st),by omega,by omega,store.pc,store.index,?_,?_,?_⟩
  · intro r hr
    apply (store.regs r ?_).trans ((tip.frame.regs r hr.1).trans (row.regs r hr))
    cases r <;> first | rfl | exact False.elim (absurd hr (by unfold regHeld KeygenTip.kept KeygenSeedHead.holds;decide))
  · intro a ha
    exact (mem a (outside_slot a d ha.2)).trans ((tip.frame.mem _ ha.1).trans (row.mem a ha))
  · intro j hj b
    by_cases eq : j=d
    · subst j;rw [ev];fin_cases b
      · change u.getMem (KeygenStore.slot d.val+0)=_
        exact (congrArg u.getMem (BitVec.add_zero (KeygenStore.slot d.val))).trans store.low
      · exact store.high
      · exact store.top
    · have lt : j.val<d.val := by have ne : j.val≠d.val:=fun he=>eq (Fin.ext he);omega
      exact (mem _ (fun p=>split_slot j d b p lt)).trans ((tip.frame.mem _ (outside_scratch j b)).trans (row.words j lt b))

theorem run (answer : Tape) (i : Nat) (sk : SecretKey) (l : Nat) (s : MachineState) (hl : l<256)
    (h : KeygenTip.Input s sk l 0) (last : s.getReg .x27=20) (n : Nat) (hn : n≤20) :
    ∃ k c t, Trace Images.keygenImage answer i s k c (71*n) (71*n) t ∧
      k≤2097*n ∧ c≤12707*n ∧ Row s t (ends answer i sk l) n := by
  induction n with
  | zero =>
    refine ⟨0,0,s,Trace.empty i s,by decide,by decide,h.pc,h.digitReg,fun _ _=>rfl,fun _ _=>rfl,?_⟩
    intro d hd;omega
  | succ n ih =>
    obtain ⟨k,c,t,tr,hnk,hnc,row⟩:=ih (by omega)
    obtain ⟨kk,cc,u,up,hk,hc,rs⟩:=advance answer i sk l ⟨n,by omega⟩ s t _ rfl h last hl row
    have tt:=tr.trans up
    refine ⟨_,_,u,tt.costs rfl rfl (by omega) (by omega),by omega,by omega,rs⟩
end ShrincsGolfCandidate.Sparse2928.KeygenEnds
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenEnds.run
