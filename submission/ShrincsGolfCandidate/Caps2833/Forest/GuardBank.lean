import ShrincsGolfCandidate.Caps2833.Forest.RowMask
import ShrincsGolfCandidate.Caps2833.Forest.GuardProgram

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer OracleComp OracleSpec WotsRank.Machine F5Caps2833.Address
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev wide : List (Nat×Nat):=[(0x160000,0x162040),(0x610000,0x628000),(0xdff980,0xdffea0)]
abbrev cell (i k:Nat):Word:=w (0x610000+24*i+8*k)
abbrev value (pool:Array Nat) (i:Nat):Nat:=pool[i]?.getD 0
attribute [local irreducible] groupValues PacketModel.node PacketContract.field
structure Bank (pool:Array Nat) (g:Nat) (s:MachineState):Prop where
  size:pool.size=512*g
  cells:∀i,i<512*g→∀k:Fin 3,s.getMem (cell i k.val)=PacketContract.field (value pool i) k.val
  bound:∀i,i<512*g→value pool i<2^113*36079

theorem widen {s t:MachineState} (g:Fin 8) (fr:Frame g.val s t):MemEqOutside wide s t:=by
  intro a ha;apply fr;have first:=ha (0x160000,0x162040) (by decide);have second:=ha (0x610000,0x628000) (by decide);have last:=ha (0xdff980,0xdffea0) (by decide)
  have ig:=g.isLt;dsimp at first second last;unfold Far PacketContract.away;omega

theorem cellNat (i:Nat) (k:Fin 3) (hi:i<4096):(cell i k.val).toNat=0x610000+24*i+8*k.val:=by
  have hk:=k.isLt;simp only [cell,w,BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by omega)

theorem subcell (g i:Nat) (k:Fin 3) :
    PacketContract.slot (groupDest g) i k.val=cell (512*g+i) k.val:=by
  unfold PacketContract.slot groupDest cell w;rw [←BitVec.ofNat_add];congr 1;omega

theorem bank_next {s t:MachineState} {r:Fin 12} {tree:Nat} {g:Fin 8} {xs:List (BitVec 256)} {c:ExecCost}
    (pool:Array Nat) (old:Bank pool g.val s) (h:GroupOutput r tree g s t xs c):Bank (pool++groupValues xs) (g.val+1) t:=by
  have f (i:Nat) (hi:i<512*g.val) (k:Fin 3):t.getMem (cell i k.val)=s.getMem (cell i k.val):=by
    apply h.frame;have hg:=g.isLt;have hk:=k.isLt;unfold Far PacketContract.away;rw [cellNat _ k (by omega)];omega
  have v (i:Nat) (small:512*g.val≤ i) (lim:i<512*(g.val+1)):value (pool++groupValues xs) i=PacketModel.node 512 (answer xs) (i-512*g.val):=by
    have right:=Array.getElem?_append_right (xs:=pool) (ys:=groupValues xs) (i:=i) (old.size ▸ small)
    have read:=congrArg (fun o:Option Nat=>o.getD 0) right
    rw [old.size] at read
    exact read.trans (group_get xs (i-512*g.val) (by omega))
  refine ⟨by rw [Array.size_append,old.size,group_size];omega,?_,?_⟩
  · intro i hi k;by_cases before:i<512*g.val
    · rw [f i before k,old.cells i before k];unfold value;rw [Array.getElem?_append_left (by rw [old.size];omega)]
    · have eq:512*g.val+(i-512*g.val)=i:=by omega
      have node:=h.nodes (i-512*g.val) (by omega) k
      rw [subcell,eq] at node
      rw [v i (by omega) hi];exact node
  · intro i hi;by_cases before:i<512*g.val
    · unfold value;rw [Array.getElem?_append_left (by rw [old.size];omega)];exact old.bound i before
    · rw [v i (by omega) hi];exact PacketModel.node_lt _ _ _

structure Ready (entry:MachineState) (sk:SecretKey) (d:Decoded) (r:Fin 12) (g:Nat) (s:MachineState) (pool:Array Nat):Prop where
  pc:s.pc=if g=groups r then 0x1160#64 else 0x10b8#64
  control:Control s r (flat d.position) g
  savedRegs:saved entry s
  bank:Bank pool g s
  key:s.getMem 0=sk.extractLsb' 0 64 ∧ s.getMem 8=sk.extractLsb' 64 64
  rom:Loaded true s

theorem liftSaved {entry s t:MachineState} (g:Fin 8) (fr:Frame g.val s t) (h:saved entry s)
    (r26:t.getReg .x26=s.getReg .x26) (r27:t.getReg .x27=s.getReg .x27):saved entry t:=by
  refine ⟨?_,r26.trans h.2.1,r27.trans h.2.2⟩
  intro j;apply Eq.trans (fr _ ?_) (h.1 j)
  have span:∀i:Fin 11,0xdffe48≤(savedSlot i).toNat ∧ (savedSlot i).toNat<0xdffea0:=by decide
  have hj:=span j;have hg:=g.isLt;unfold Far PacketContract.away;omega

theorem ready_next {entry s t:MachineState} {sk:SecretKey} {d:Decoded} {r:Fin 12} {g:Fin 8} {pool:Array Nat}
    {xs:List (BitVec 256)} {c:ExecCost} (old:Ready entry sk d r g.val s pool) (h:GroupOutput r (flat d.position) g s t xs c):
    Ready entry sk d r (g.val+1) t (pool++groupValues xs):=by
  have clean (a:Word) (small:a.toNat≤8):Far g.val a:=by unfold Far PacketContract.away;omega
  exact ⟨h.pc,h.control,liftSaved g h.frame old.savedRegs h.x26 h.x27,bank_next pool old.bank h,
    ⟨(h.frame 0 (clean 0 (by decide))).trans old.key.1,(h.frame 8 (clean 8 (by decide))).trans old.key.2⟩,loaded_far g old.rom h.frame⟩
#print axioms ready_next
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
