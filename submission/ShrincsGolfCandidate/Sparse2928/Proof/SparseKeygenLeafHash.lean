import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeafControl
namespace ShrincsGolfCandidate.Sparse2928.KeygenLeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

structure Input (s : MachineState) (l : Nat) (v : Fin 20→Node129) : Prop where
  pc : s.pc=0x147c
  stack : s.getReg .x2=sp
  buf : s.getReg .x24=BitVec.ofNat 64 src
  tree : s.getReg .x19=0
  counter : s.getReg .x27=20
  count : s.getMem 0xff99f8=20
  leaf : s.getMem 0xff9a40=BitVec.ofNat 64 l
  shift : s.getMem 0xff9a38=BitVec.ofNat 64 (65536*l)
  type : s.getMem 0xff9a18=12544
  len : s.getMem 0xff9a10=384
  stop : s.getMem 0xff99e8=0xfffe68
  padding : s.getMem 0xff9a08=0xfffe38
  nwords : s.getMem 0xff9a30=42
  padded : s.getMem 0xff9a28=48
  low (i : Fin 20) : s.getMem (KeygenLeafPack.slot i.val 0)=(v i).1
  high (i : Fin 20) : s.getMem (KeygenLeafPack.slot i.val 1)=(v i).2.1
  top (i : Fin 20) : s.getMem (KeygenLeafPack.slot i.val 2)=topBit64 (v i).2.2

structure Output (s t : MachineState) (l : Nat) (y : BitVec 256) : Prop where
  pc : t.pc=0x123c
  low : t.getMem 0xfffea8=y.extractLsb' 0 64
  high : t.getMem 0xfffeb0=y.extractLsb' 64 64
  count : t.getReg .x9=20
  leaf : t.getReg .x18=BitVec.ofNat 64 l
  regs (r) : KeygenLeafControl.keep r→t.getReg r=s.getReg r
  mem (a : Word) : (a.toNat<0xfffce8 ∨ 0xfffe68≤a.toNat) →
     (a.toNat<0xfffea8 ∨ 0xfffec8≤a.toNat) → t.getMem a=s.getMem a

private theorem words {s t : MachineState} (ends : Fin 20→Node129) {z : MachineState}
    (pack : KeygenLeafPack.Output s z ends) (pad : KeygenLeafControl.Padded z t) (l : Nat)
    (i : Fin 48) (h : 2 ≤ i.val) : t.getMem (BitVec.ofNat 64 (src+8*i.val))=Frames.leafWords 3 l 0 ends i := by
  fin_cases i
  · exact False.elim ((by decide : ¬ (2 ≤ (0 : Nat))) h)
  · exact False.elim ((by decide : ¬ (2 ≤ (1 : Nat))) h)
  · exact (pad.mem _ (by decide)).trans (pack.low 0)
  · exact (pad.mem _ (by decide)).trans (pack.high 0)
  · exact (pad.mem _ (by decide)).trans (pack.low 1)
  · exact (pad.mem _ (by decide)).trans (pack.high 1)
  · exact (pad.mem _ (by decide)).trans (pack.low 2)
  · exact (pad.mem _ (by decide)).trans (pack.high 2)
  · exact (pad.mem _ (by decide)).trans (pack.low 3)
  · exact (pad.mem _ (by decide)).trans (pack.high 3)
  · exact (pad.mem _ (by decide)).trans (pack.low 4)
  · exact (pad.mem _ (by decide)).trans (pack.high 4)
  · exact (pad.mem _ (by decide)).trans (pack.low 5)
  · exact (pad.mem _ (by decide)).trans (pack.high 5)
  · exact (pad.mem _ (by decide)).trans (pack.low 6)
  · exact (pad.mem _ (by decide)).trans (pack.high 6)
  · exact (pad.mem _ (by decide)).trans (pack.low 7)
  · exact (pad.mem _ (by decide)).trans (pack.high 7)
  · exact (pad.mem _ (by decide)).trans (pack.low 8)
  · exact (pad.mem _ (by decide)).trans (pack.high 8)
  · exact (pad.mem _ (by decide)).trans (pack.low 9)
  · exact (pad.mem _ (by decide)).trans (pack.high 9)
  · exact (pad.mem _ (by decide)).trans (pack.low 10)
  · exact (pad.mem _ (by decide)).trans (pack.high 10)
  · exact (pad.mem _ (by decide)).trans (pack.low 11)
  · exact (pad.mem _ (by decide)).trans (pack.high 11)
  · exact (pad.mem _ (by decide)).trans (pack.low 12)
  · exact (pad.mem _ (by decide)).trans (pack.high 12)
  · exact (pad.mem _ (by decide)).trans (pack.low 13)
  · exact (pad.mem _ (by decide)).trans (pack.high 13)
  · exact (pad.mem _ (by decide)).trans (pack.low 14)
  · exact (pad.mem _ (by decide)).trans (pack.high 14)
  · exact (pad.mem _ (by decide)).trans (pack.low 15)
  · exact (pad.mem _ (by decide)).trans (pack.high 15)
  · exact (pad.mem _ (by decide)).trans (pack.low 16)
  · exact (pad.mem _ (by decide)).trans (pack.high 16)
  · exact (pad.mem _ (by decide)).trans (pack.low 17)
  · exact (pad.mem _ (by decide)).trans (pack.high 17)
  · exact (pad.mem _ (by decide)).trans (pack.low 18)
  · exact (pad.mem _ (by decide)).trans (pack.high 18)
  · exact (pad.mem _ (by decide)).trans (pack.low 19)
  · exact (pad.mem _ (by decide)).trans (pack.high 19)
  · exact pad.zero 0
  · exact pad.zero 1
  · exact pad.zero 2
  · exact pad.zero 3
  · exact pad.zero 4
  · exact pad.zero 5

theorem run (answer : Tape) (i l : Nat) (ends : Fin 20→Node129) (s : MachineState)
    (hl : l<256) (h : Input s l ends) :
    ∃ k c t,Trace Images.keygenImage answer i s k c 6 1 t ∧ k≤275 ∧ c≤1055 ∧
      Output s t l (answer i (Frames.leafRequest 3 l 0 ends)) := by
  obtain ⟨u,hu,b⟩:=KeygenLeafControl.begin_pack s h.pc h.stack h.count
  obtain ⟨hz,p⟩:=KeygenLeafPack.run u ends b.pc b.zero b.ix b.src b.dst
    ((b.regs _ (by unfold KeygenLeafControl.keep;decide)).trans h.counter)
    (fun j=>(b.mem _).trans (h.low j)) (fun j=>(b.mem _).trans (h.high j)) (fun j=>(b.mem _).trans (h.top j))
  let z:=KeygenLeafPack.loop.res.toState u
  have regs (r : Reg) (keep : KeygenLeafControl.keep r) : z.getReg r=s.getReg r := by
    apply (p.regs r ?_).trans (b.regs r keep)
    cases r <;> first | rfl | exact False.elim (absurd keep (by unfold KeygenLeafControl.keep;decide))
  have small (a : Word) (sm : a.toNat<0xfffcf8) : z.getMem a=s.getMem a := (p.mem _ (Or.inl sm)).trans (b.mem a)
  obtain ⟨v,hv,w⟩:=KeygenLeafControl.pad z p.pc ((regs _ (by unfold KeygenLeafControl.keep;decide)).trans h.stack)
    ((p.regs .x20 rfl).trans (b.stop.trans h.stop))
    ((small _ (by decide)).trans h.padding) ((small _ (by decide)).trans h.nwords) ((small _ (by decide)).trans h.padded)
  have stable (r : Reg) (hr : KeygenLeafControl.keep r) : v.getReg r=s.getReg r := by
    apply (w.regs _ ?_).trans (regs r hr)
    cases r <;> first | (unfold KeygenLeafControl.kept;decide) | exact False.elim (absurd hr (by unfold KeygenLeafControl.keep;decide))
  have old (a : Word) (ha : a.toNat<0xfffcf8) : v.getMem a=s.getMem a :=
    (w.mem _ (Or.inl (by omega))).trans (small a ha)
  have head : (v.getMem 0xff9a18+v.getReg .x14)+v.getReg .x10=Frames.header (Frames.base 0 1 3 l 0 0) (wotsTopMask ends) := by
    rw [(old _ (by decide)).trans h.type,w.index,(small _ (by decide)).trans h.shift,w.mask,p.mask,KeygenLeafControl.header l hl]
  obtain ⟨call,fetch,svc,valid,pkt,dstReg⟩:=KeygenLeaf.packet v l ends w.pc
    ((stable _ (by unfold KeygenLeafControl.keep;decide)).trans h.stack)
    ((stable _ (by unfold KeygenLeafControl.keep;decide)).trans h.buf)
    ((stable _ (by unfold KeygenLeafControl.keep;decide)).trans h.tree)
    ((old _ (by decide)).trans h.len) head (words ends p w l)
  let a:=answer i (Frames.leafRequest 3 l 0 ends)
  let e:=KeygenLeaf.call.res.toState v
  have hash : Trace Images.keygenImage answer i e 1 (ORACLE_QUERY_RISCV_CYCLES*6) 6 1 (writeHash e a) :=
    Trace.oneHash fetch svc valid pkt (show 5<6 by decide)
  have actual:=Trace.ordinary (((hu.trans hz).trans hv).trans call) hash
  have bits:=writeHash_words e a (BitVec.ofNat 64 dst) dstReg
  refine ⟨_,_,_,actual,by decide +kernel,by decide +kernel,rfl,by rw [bits];rfl,by rw [bits];rfl,?_,?_,?_,?_⟩
  · exact (w.regs .x9 (by unfold KeygenLeafControl.kept;decide)).trans ((p.regs .x9 rfl).trans b.reg9)
  · exact (w.regs .x18 (by unfold KeygenLeafControl.kept;decide)).trans ((p.regs .x18 rfl).trans (b.leaf.trans h.leaf))
  · intro r hr
    apply Eq.trans _ (stable r hr)
    cases r <;> first | exact False.elim (absurd hr (by unfold KeygenLeafControl.keep;decide)) | exact ((stable .x2 (by unfold KeygenLeafControl.keep;decide)).trans h.stack).symm | exact ((stable .x24 (by unfold KeygenLeafControl.keep;decide)).trans h.buf).symm | rfl
  · intro addr h1 h2
    apply (writeHash_frame_outside e a addr (BitVec.ofNat 64 dst) dstReg (by decide) ?_).trans
    · apply (result_frame_outside_constants KeygenLeaf.call.res v 0xfffce8 0xfffcf8 addr (by omega) (by decide +kernel)).trans
      exact (w.mem addr (by omega)).trans ((p.mem addr (by omega)).trans (b.mem addr))
    · change addr.toNat<0xfffea8 ∨ 0xfffea8+24<addr.toNat;omega
end ShrincsGolfCandidate.Sparse2928.KeygenLeafHash
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafHash.run
