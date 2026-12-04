import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireEntry
namespace ShrincsGolfCandidate.Sparse2928.KeygenLoader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
abbrev loaded (sk : SecretKey) := initialState Images.submission .keygen sk
def embedded := initialMachine.writeBytesAsWords 0xffffc0 Images.keygenData
shrincs_block enter := pathRun {} Images.keygenImage 0x17f0 22 0x1000 (pin SymState.init .x2 0xffffc0)
def prepare := pin (pin (pin (pin SymState.init .x2 0xffff30) .x1 0x1704) .x8 32) .x9 16
shrincs_block setup := pathRun {} Images.keygenImage 0x10b8 55 0x1800 prepare

structure First (t : MachineState) (sk : SecretKey) : Prop where
  pc : t.pc=0x10b8
  stack : t.getReg .x2=0xff99b0
  layer : t.getReg .x13=3
  ctr : t.getReg .x9=20
  height : t.getReg .x25=8
  digits : t.getReg .x27=20
  width : t.getReg .x23=71
  tree : t.getReg .x19=0
  root : t.getReg .x22=0xffff90
  buf : t.getReg .x24=0xfffce8
  target : t.getReg .x15=0xffffffffffffffff
  cursor : t.getReg .x10=0xff9cf8
  endPtr : t.getReg .x11=0xfffcf8
  guard : t.getMem 0xff9aa0=0
  secret : t.getMem 0xff9a98=16
  low : t.getMem 16=(Frames.seed sk).1
  high : t.getMem 24=(Frames.seed sk).2
  htreeRet : t.getMem 0xffff28=0x1728
  keygenRet : t.getMem 0xffffb8=0x1010
  dest : t.getMem 0xffff20=32

theorem original (sk : SecretKey) : (loaded sk).getMem 16=(Frames.seed sk).1 ∧
    (loaded sk).getMem 24=(Frames.seed sk).2 ∧
    (loaded sk).getMem 0xfffff0=0x1400000008 ∧ (loaded sk).getMem 0xfffff8=0x21000000047 := by
  have same (a : Word) : (loaded sk).getMem a=(embedded.writeBytesAsWords 0 (bytes sk)).getMem a := rfl
  have table (a : Word) (ha : 32≤a.toNat) : (loaded sk).getMem a=embedded.getMem a :=
    (same a).trans (VerifyWireEntry.written_out sk embedded 0 a (by decide) (Or.inr (by omega)))
  refine ⟨(same _).trans (written_value 32 sk 0 16 _ (by decide) (by decide) (by decide)),
    (same _).trans (written_value 32 sk 0 24 _ (by decide) (by decide) (by decide)),
    (table _ (by decide)).trans (by decide +kernel),(table _ (by decide)).trans (by decide +kernel)⟩

theorem run (sk : SecretKey) :
    ∃ k t,Steps Images.keygenImage (loaded sk) k k t ∧ k≤470 ∧ First t sk := by
  let s:=loaded sk
  let u:=enter.res.toState s
  have ep:=path_steps enter (s:=s) trivial (pin_entry (init_entry s (initialState_pc _ _ _)) (show s.getReg .x2=0xffffc0 from rfl))
  have init : KeygenClear.Byte 0xffff30 96 u 0 := ⟨rfl,rfl,rfl⟩
  obtain ⟨v,body,f,done⟩:=KeygenClear.loop 0xffff30 96 (by decide) (by decide) u init 96 (by decide)
  have sp : v.getReg .x2=0xffff30 :=(f.regs .x2 (by unfold KeygenClear.keep;decide)).trans rfl
  have lr : v.getReg .x1=0x1704 :=(f.regs .x1 (by unfold KeygenClear.keep;decide)).trans rfl
  have save : v.getReg .x8=32 :=(f.regs .x8 (by unfold KeygenClear.keep;decide)).trans rfl
  have key : v.getReg .x9=16 :=(f.regs .x9 (by unfold KeygenClear.keep;decide)).trans rfl
  have rp:=path_steps setup (s:=v) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry v done.pc) sp) lr) save) key)
  obtain ⟨low,high,p₀,p₁⟩:=original sk
  have d0 : v.getMem 0xfffff0=0x1400000008 := (f.mem _ (by decide)).trans p₀
  have d1 : v.getMem 0xfffff8=0x21000000047 := (f.mem _ (by decide)).trans p₁
  let t:=setup.res.toState v
  refine ⟨_,t,(ep.trans body).trans rp,by decide +kernel,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    (f.mem _ (by decide)).trans low,(f.mem _ (by decide)).trans high,rfl,?_,rfl⟩
  · change BinOp.eval (.w .add) (LoadKind.wu.fromWord (v.getMem 0xfffff0) 4) 0=_
    rw [d0];rfl
  · change LoadKind.w.fromWord (v.getMem 0xfffff0) 0=_;rw [d0];rfl
  · change LoadKind.wu.fromWord (v.getMem 0xfffff0) 4=_;rw [d0];rfl
  · change LoadKind.w.fromWord (v.getMem 0xfffff8) 0=_;rw [d1];rfl
  · exact f.mem _ (by decide)
end ShrincsGolfCandidate.Sparse2928.KeygenLoader
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLoader.run
