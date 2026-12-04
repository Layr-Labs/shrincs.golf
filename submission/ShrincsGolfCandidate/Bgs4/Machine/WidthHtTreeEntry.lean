import ShrincsGolfCandidate.Bgs4.Machine.WidthHtHead
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem CodebookHelpers VerTree WidthVerifyInterface
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

structure TreeAt (l p : Nat) (s : MachineState) : Prop where
  pc : s.pc=VR_PC_ht_ver_tree
  ra : s.getReg .x1=0x14c0#64
  sp : s.getReg .x2=SP_INIT
  gp : s.getReg .x3=BitVec.ofNat 64 l
  layer : s.getReg .x9=BitVec.ofNat 64 l
  tree : s.getReg .x18=BitVec.ofNat 64 (tr l p)
  height : s.getReg .x19=BitVec.ofNat 64 (htHeight l)
  leaf : s.getReg .x20=BitVec.ofNat 64 (lf l p)
  idx : s.getReg .x21=BitVec.ofNat 64 (htSigBase l)
  len : s.getReg .x24=BitVec.ofNat 64 (htL l)
  w : s.getReg .x25=BitVec.ofNat 64 (htW l-1)

theorem treeEntry {sig pk fs p v s} (l : L) (pc : s.pc=0x14ac#64) (h : Kept l.val p s)
    (hi : HtInputs sig pk fs s) (d : WidthRoute.Digits l v s) :
    ∃ t,Steps VImage s 5 5 t ∧ TreeAt l.val p t ∧ HtInputs sig pk fs t ∧ WidthRoute.Digits l v t := by
  let u := vrSymHtCallVt.res.st.toState s (vrSymHtCallVt.res.pc.eval s+(0x14ac#64-0x1000#64))
  obtain ⟨ob,u9,u24,u25⟩ := htCallVt_facts s l.val l.isLt h.layer h.table hi.ht (vrSymHtCallVt.res.pc.eval s+(0x14ac#64-0x1000#64))
  have U : Steps VImage s 4 4 u := symRun_reloc vrSymHtCallVt vrIndepHtCallVt codeHtCallVt s pc ob
  have ru : RegsPreserved [.x9,.x24,.x25] s u := SymState.regsPreserved vrPresHtCallVt s _
  have um : ∀ a,u.getMem a=s.getMem a := SymState.memEq_of_nil vrMemNilHtCallVt s _
  have uPC : u.pc=0x14bc#64 := rfl
  have jCode : CodeAt VImage 0x14bc#64 [0x6d8000ef#32] := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have jOp : fetch VImage u=some (.base (.JAL .x1 0x6d8#21)) := by
    rw [CodeAt.fetch_at jCode 0 0x6d8000ef#32 (by decide) u uPC];rfl
  let t := (u.setReg .x1 (u.pc+4#64)).setPC (u.pc+signExtend21 0x6d8#21)
  have st : Steps VImage u 1 1 t := Steps.of_jal_ra jOp
  have tm : ∀ a,t.getMem a=s.getMem a := fun a => (show t.getMem a=u.getMem a from rfl).trans (um a)
  have rt : RegsPreserved [.x1] u t := regs_jal u _ _
  have ra : t.getReg .x1 = 0x14c0#64 := by
    simp only [t,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x1≠.x0),uPC];rfl
  refine ⟨t,U.trans st,⟨?_,ra,(rt _ (by decide)).trans ((ru _ (by decide)).trans h.sp),
    (rt _ (by decide)).trans ((ru _ (by decide)).trans h.layer),(rt _ (by decide)).trans u9,
    (rt _ (by decide)).trans ((ru _ (by decide)).trans h.tree),(rt _ (by decide)).trans ((ru _ (by decide)).trans h.height),
    (rt _ (by decide)).trans ((ru _ (by decide)).trans h.leaf),(rt _ (by decide)).trans ((ru _ (by decide)).trans h.idx),
    (rt _ (by decide)).trans u24,(rt _ (by decide)).trans u25⟩,same hi tm,?_⟩
  · change u.pc+signExtend21 0x6d8#21=_;rw [uPC];decide
  · intro i;rw [MachineState.getByte,tm];exact d i

def rootProg (sig : WidthWire.Short) (flags : List Bool) (l : L) (p : Nat) (v : WotsDigits) :=
  let ns := (WidthPublic.parsed flags sig).nodes
  let b := htSigBase l.val
  WidthProjected.run (verifyTreeM l.val (tr l.val p) (lf l.val p) (htHeight l.val) (htVf v)
    (sliceNodes ns b (htL l.val)) (sliceNodes ns (b+htL l.val) (htHeight l.val)))

structure TreeRet (l p : Nat) (root : Node) (t : MachineState) : Prop where
  pc : t.pc=0x14c0#64
  sp : t.getReg .x2=SP_INIT
  gp : t.getReg .x3=BitVec.ofNat 64 l
  tree : t.getReg .x18=BitVec.ofNat 64 (tr l p)
  idx : t.getReg .x21=BitVec.ofNat 64 (htSigBase (l+1))
  lo : t.getReg .x14=nodeLo0 root
  hi : t.getReg .x15=nodeLo1 root
  top : t.getReg .x16=BitVec.ofNat 64 (nodeHiBit root)

def SubRun : Prop :=
  ∀ sig pk flags (l : L) p v s, p<2^(37-htBitOffset l.val) → wotsValid l.val v →
    TreeAt l.val p s → HtInputs sig pk flags s → WidthRoute.Digits l v s →
    SimRun VImage s (rootProg sig flags l p v) (treeSteps l.val)
      (fun t root c => TreeRet l.val p root t ∧ HtInputs sig pk flags t ∧ c.cycles≤treeCycles l.val)

def Done (sig : WidthWire.Short) (pk : PublicKey) (fs : List Bool) (root : Node) (s : MachineState) :=
  s.pc=0x14dc#64 ∧ s.getReg .x23=nodeLo0 root ∧ s.getReg .x24=nodeLo1 root ∧
  fs.length=184 ∧ HtInputs sig pk fs s

theorem afterTree {sig pk fs root s} (l : L) (p : Nat) (h : TreeRet l.val p root s)
    (ha : HtInputs sig pk fs s) (cnt : fs.length=htSigBase (l.val+1)) :
    ∃ t,Steps VImage s 7 7 t ∧ HtInputs sig pk fs t ∧
      (if l.val=3 then Done sig pk fs root t else At (l.val+1) (tr l.val p) root t) := by
  let t := vrSymHtPost.res.st.toState s (vrSymHtPost.res.pc.eval s+(0x14c0#64-0x1000#64))
  have T : Steps VImage s 7 7 t := symRun_reloc vrSymHtPost vrIndepHtPost codeHtPost s h.pc trivial
  have keep : RegsPreserved [.x3,.x4,.x5,.x23,.x24,.x25] s t := SymState.regsPreserved vrPresHtPost s _
  have mem : ∀ a,t.getMem a=s.getMem a := SymState.memEq_of_nil vrMemNilHtPost s _
  have eqpc : t.pc = if l.val=3 then 0x14dc#64 else VR_PC_ver_ht_loop := by
    simp only [t,SymState.toState_pc,vrSymHtPost.res,E.eval,CmpOp.eval,BinOp.eval,h.gp]
    exact (by decide : ∀ j:L,
      (if BitVec.slt (BitVec.ofNat 64 j.val+1#64) 4#64 then 0xf40#64 else 0x101c#64)+(0x14c0#64-0x1000#64) =
        if j.val=3 then 0x14dc#64 else VR_PC_ver_ht_loop) l
  have low : t.getReg .x23=nodeLo0 root := by change s.getReg .x14=_;exact h.lo
  have high : t.getReg .x24=nodeLo1 root := by change s.getReg .x15=_;exact h.hi
  refine ⟨t,T,same ha mem,?_⟩
  split <;> rename_i last
  · exact ⟨eqpc.trans (if_pos last),low,high,by rw [cnt,last];rfl,same ha mem⟩
  · refine ⟨eqpc.trans (if_neg last),(keep _ (by decide)).trans h.sp,?_,?_,(keep _ (by decide)).trans h.idx,low,high,?_⟩
    · change s.getReg .x3+1#64=_;rw [h.gp,BitVec.ofNat_add]
    · change s.getReg .x18=_;exact h.tree
    · change s.getReg .x16=_;exact h.top

end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
