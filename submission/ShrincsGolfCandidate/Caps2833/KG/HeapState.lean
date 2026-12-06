import ShrincsGolfCandidate.Caps2833.KG.Heap
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSpills
import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.TreeNodes Logical
set_option autoImplicit false
set_option maxHeartbeats 260000

def free (idx : Nat) (x : Word) : Prop := ∀ j : Fin 3,x≠arena idx+BitVec.ofNat 64 (8*j.val)
structure Write (s t : MachineState) (idx : Nat) (raw : Dig) : Prop where
  node : has t idx raw
  other (x : Word) (arenaWord : x.toNat<0x30000) (unused : free idx x) : t.getMem x=s.getMem x

private theorem slot_nat (i : Nat) (inside : i<2048) (k : Fin 3) :
    (arena i+BitVec.ofNat 64 (8*k.val)).toNat=0x20000+24*i+8*k.val :=by
  have:=k.isLt;simp only [arena,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem free_slot (i j : Nat) (hi : i<2048) (hj : j<2048) (ne : i≠j) (k : Fin 3) :
    free j (arena i+BitVec.ofNat 64 (8*k.val)) :=by
  intro b eq;have eq':=congrArg BitVec.toNat eq;rw [slot_nat i hi k,slot_nat j hj b] at eq'
  have:=k.isLt;have:=b.isLt;omega

theorem Write.keeps {s t : MachineState} {j : Nat} {raw : Dig} (w : Write s t j raw) (hj : j<2048)
    {i : Nat} {v : Dig} (hi : i<2048) (ne : i≠j) (old : has s i v) : has t i v :=by
  unfold has at old ⊢
  have low (k : Fin 3) : (arena i+BitVec.ofNat 64 (8*k.val)).toNat<0x30000 :=(span ⟨i,hi⟩ k).2
  have h0:=w.other _ (low 0) (free_slot i j hi hj ne 0)
  rw [show (arena i+BitVec.ofNat 64 (8*(0:Fin 3).val))=arena i by simp] at h0
  have h1:=w.other _ (low 1) (free_slot i j hi hj ne 1)
  have h2:=w.other _ (low 2) (free_slot i j hi hj ne 2)
  change t.getMem (arena i+8)=s.getMem (arena i+8) at h1
  change t.getMem (arena i+16)=s.getMem (arena i+16) at h2
  rw [h0,h1,h2];exact old

def count (d : Nat) := if d=0 then 124 else 2^(9-d)
def Ready (s : MachineState) (d : Nat) (vals : Nat→Dig) : Prop :=
  ∀ i<count d,has s (node d i) (vals i)
def Tail (s : MachineState) (leaves : List LeafResult) : Prop :=
  ∀ i,62≤ i→i<256→has s (node 1 i) ((leaves[i+62]?).getD default).raw
def Loaded (s : MachineState) (leaves : List LeafResult) : Prop :=
  ∀ i,i<318→has s (leaf i) ((leaves[i]?).getD default).raw

theorem enter {s : MachineState} {leaves : List LeafResult} (allLoad : Loaded s leaves) :
    Ready s 0 (fun i=>((leaves[i]?).getD default).raw) ∧ Tail s leaves :=by
  constructor
  · intro j h
    have lim : j<124:=h
    rw [←leaf_deep j lim];exact allLoad j (by omega)
  · intro j lo hi;rw [←leaf_short j lo hi];exact allLoad _ (by omega)

theorem rowGeometry (d : Fin 9) :
    ∀ i<count d,∀ j<rowWidth false 3 (d.val+1),
     node d i<2048 ∧ node (d.val+1) j<node d i ∧ node (d.val+1) j<2048 :=by
  fin_cases d <;> simp [count,node,rowWidth,height] <;> omega

theorem children {s : MachineState} (d : Fin 9) {vals : Nat→Dig} (old : Ready s d vals)
    (j : Nat) (room : j<rowWidth false 3 (d.val+1)) :
  has s (2*node (d.val+1) j) (vals (2*j)) ∧ has s (2*node (d.val+1) j+1) (vals (2*j+1)) :=by
  have enough : 2*j+1<count d :=by fin_cases d <;> simp [count,rowWidth,height] at * <;> omega
  constructor
  · rw [←(child_addr d j).1];exact old _ (by omega)
  · rw [←(child_addr d j).2];exact old _ enough

theorem keep_row {s t : MachineState} {vals : Nat→Dig} (d : Fin 9) (j : Nat)
    (room : j<rowWidth false 3 (d.val+1)) {v : Dig} (w : Write s t (node (d.val+1) j) v)
    (old : Ready s d vals) : Ready t d vals :=by
  intro i hi;have bounds:=rowGeometry d i hi j room
  exact w.keeps bounds.2.2 bounds.1 (by omega) (old i hi)

theorem keep_tail {s t : MachineState} (j : Nat) (room : j<62) {raw : Dig} {leaves : List LeafResult}
    (w : Write s t (node 1 j) raw) (old : Tail s leaves) : Tail t leaves :=by
  intro i lo bound
  apply w.keeps (by simp [node];omega) (by simp [node];omega) _ (old i lo bound)
  simp [node];omega

theorem mixed_row {s : MachineState} (vals : Nat→Dig) (leaves : List LeafResult)
    (computed : ∀ i<62,has s (node 1 i) (vals i)) (tail : Tail s leaves) :
  Ready s 1 (fun i=>if 62≤ i then ((leaves[i+62]?).getD default).raw else vals i) :=by
  intro i bound
  have bound' : i<256:=bound
  dsimp only
  by_cases long : 62≤ i
  · rw [if_pos long];exact tail _ long bound'
  · rw [if_neg long];exact computed _ (by omega)

#print axioms children
#print axioms mixed_row
end ShrincsGolfCandidate.Caps2833.KG.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.LeafCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffee0#64
abbrev unused : Word := 0xffffffffffffffff#64
structure Cursor (s : MachineState) (i : Nat) : Prop where
  index : s.getReg .x21=.ofNat 64 i
  count : s.getReg .x22=318#64
  stride : s.getReg .x8=24#64
  pool : s.getReg .x9=0x20000#64
  layer : s.getReg .x20=3#64
  tree : s.getReg .x18=0#64
  skip : s.getReg .x24=unused
  stack : s.getReg .x2=sp

structure Input (t : MachineState) (i : Nat) : Prop where
  pc : t.pc=0x1670#64
  ra : t.getReg .x1=0x1420#64
  result : t.getReg .x10=0xdfff28#64
  shape : t.getReg .x11=(if i<124 then 0#64 else 1#64)
  layer : t.getReg .x12=3#64
  leaf : t.getReg .x13=.ofNat 64 i
  tree : t.getReg .x14=0#64
  selected : t.getReg .x15=unused
  digits : t.getReg .x16=0#64
  capture : t.getReg .x17=0#64
  dst : t.getReg .x23=arena (Heap.leaf i)
  stack : t.getReg .x2=sp

private def ltWord (a : Word) : Word := BinOp.eval .sltu a 124#64
private def dest (a stride pool : Word) : Word :=
  (BinOp.eval (.w .add) (a+((ltWord a+0xffffffffffffffff#64) &&& 0xfffffffffffffec2#64)) 512#64)*stride+pool
private theorem index_math : ∀ i:Fin 318,dest (.ofNat 64 i.val) 24#64 0x20000#64=arena (Heap.leaf i.val) ∧
  ltWord (.ofNat 64 i.val) ^^^ 1#64=(if i.val<124 then 0#64 else 1#64) :=by decide +kernel

theorem enter (s : MachineState) (i : Fin 318) (pc:s.pc=0x13dc#64) (c:Cursor s i.val) :
  let t:=b140c (b13dc s)
  Steps keygenImage s 17 20 t ∧ Input t i.val ∧ RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x23] s t ∧
    ∀ x,t.getMem x=s.getMem x :=by
  let u:=b13dc s
  let t:=b140c u
  refine ⟨(b13dc_steps s pc (by trivial)).trans (b140c_steps _ rfl (by trivial)),?_,?_,fun _=>rfl⟩
  · refine ⟨rfl,rfl,?_,?_,c.layer,c.index,c.tree,c.skip,rfl,rfl,?_,c.stack⟩
    · change s.getReg .x2+72#64=_;rw [c.stack];rfl
    · change ltWord (s.getReg .x21) ^^^ 1#64=_;rw [c.index];exact (index_math i).2
    · change dest (s.getReg .x21) (s.getReg .x8) (s.getReg .x9)=_
      rw [c.index,c.stride,c.pool];exact (index_math i).1
  · intro j h
    have a : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x23] s u:=SymState.regsPreserved (by decide) s _
    have b : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x23] u t:=SymState.regsPreserved (by decide) u _
    exact (b j h).trans (a j h)
#print axioms enter
end ShrincsGolfCandidate.Caps2833.KG.LeafCaller
end
