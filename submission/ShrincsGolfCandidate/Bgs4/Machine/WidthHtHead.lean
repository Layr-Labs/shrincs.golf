import ShrincsGolfCandidate.Bgs4.Machine.WidthHtFrame
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem CodebookHelpers VerTree WidthVerifyInterface
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
abbrev VImage := WidthImages.verifyImage
abbrev L := Fin D_LAYERS
def tr (l p : Nat) := p/2^htHeight l
def lf (l p : Nat) := p%2^htHeight l
def ctr (sig : WidthWire.Short) (l : L) := ((WidthPublic.parsed [] sig).ctrsHt l).toNat
structure At (l p : Nat) (root : Node) (s : MachineState) : Prop where
  pc : s.pc=VR_PC_ver_ht_loop
  sp : s.getReg .x2=SP_INIT
  layer : s.getReg .x3=BitVec.ofNat 64 l
  pos : s.getReg .x4=BitVec.ofNat 64 p
  index : s.getReg .x21=BitVec.ofNat 64 (htSigBase l)
  lo : s.getReg .x23=nodeLo0 root
  high : s.getReg .x24=nodeLo1 root
  top : s.getReg .x25=BitVec.ofNat 64 (nodeHiBit root)

structure Kept (l p : Nat) (s : MachineState) : Prop where
  sp : s.getReg .x2=SP_INIT
  layer : s.getReg .x3=BitVec.ofNat 64 l
  tree : s.getReg .x18=BitVec.ofNat 64 (tr l p)
  height : s.getReg .x19=BitVec.ofNat 64 (htHeight l)
  leaf : s.getReg .x20=BitVec.ofNat 64 (lf l p)
  idx : s.getReg .x21=BitVec.ofNat 64 (htSigBase l)
  table : s.getReg .x26=ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)

theorem Kept.next {l p s t} (h : Kept l p s) (regs : RegsPreserved WidthRoute.routeClob s t) : Kept l p t :=
  ⟨(regs _ (by decide)).trans h.sp,(regs _ (by decide)).trans h.layer,(regs _ (by decide)).trans h.tree,
   (regs _ (by decide)).trans h.height,(regs _ (by decide)).trans h.leaf,(regs _ (by decide)).trans h.idx,(regs _ (by decide)).trans h.table⟩

theorem head (sig : WidthWire.Short) (pk : PublicKey) (fs : List Bool) (l : L) (p : Nat) (root : Node)
    (s : MachineState) (atS : At l.val p root s) (hp : p<2^37) (hin : HtInputs sig pk fs s) :
    ∃ t,Steps VImage s 39 39 t ∧ t.pc=0x149c#64 ∧ hashInput t=wireHWots l.val (tr l.val p) (lf l.val p) (ctr sig l) root ∧
      hashArgumentsValid t=true ∧ t.getReg .x5=0#64 ∧ t.getReg .x12=ADDR_HOUT ∧ Kept l.val p t ∧ HtInputs sig pk fs t := by
  have a := symRun_reloc vrSymHtAddr vrIndepHtAddr codeHtAddr s atS.pc (htAddr_obligs _ _ l.isLt atS.layer)
  let u := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (VR_PC_ver_ht_loop-0x1000#64))
  have ua : Steps VImage s 16 16 u := a
  have ur : RegsPreserved [.x5,.x6,.x7,.x18,.x19,.x20,.x26] s u := SymState.regsPreserved vrPresHtAddr s _
  have um : ∀ x,u.getMem x=s.getMem x := SymState.memEq_of_nil vrMemNilHtAddr s _
  obtain ⟨tab,hgt,leaf,tree,ctrW⟩ := htAddr_facts s l.val p l.isLt hp atS.layer atS.pos hin.ht (vrSymHtAddr.res.pc.eval s+(VR_PC_ver_ht_loop-0x1000#64))
  have k : Kept l.val p u := ⟨(ur _ (by decide)).trans atS.sp,(ur _ (by decide)).trans atS.layer,
    tree,hgt,leaf,(ur _ (by decide)).trans atS.index,tab⟩
  have ut : u.getReg .x7=BitVec.ofNat 64 (ctr sig l) := ctrW.trans (hin.ctrs l)
  have lfBound : lf l.val p<4096 := by
    have a := Nat.mod_lt p (Nat.two_pow_pos (htHeight l.val))
    have b := (by decide : ∀ j:L,2^htHeight j.val≤4096) l
    exact lt_of_lt_of_le a b
  have l16 : l.val<16 := lt_of_lt_of_le l.isLt (by decide)
  have up : u.pc=0x1440#64 := rfl
  let t := vrSymHtHdr.res.st.toState u (vrSymHtHdr.res.pc.eval u+(0x1440#64-0x1000#64))
  have ta : Steps VImage u 23 23 t := symRun_reloc vrSymHtHdr vrIndepHtHdr codeHtHdr u up trivial
  obtain ⟨hash,valid,tag,out,mem⟩ := htHdr_facts u l.val (lf l.val p) (ctr sig l) (tr l.val p) root l16 lfBound
      ((WidthPublic.parsed [] sig).ctrsHt l).isLt k.layer k.leaf ut ((ur _ (by decide)).trans atS.top) k.tree
      ((ur _ (by decide)).trans atS.lo) ((ur _ (by decide)).trans atS.high) (vrSymHtHdr.res.pc.eval u+(0x1440#64-0x1000#64))
  have kept : RegsPreserved WidthRoute.routeClob u t := (SymState.regsPreserved vrPresHtHdr u _).mono (by decide)
  exact ⟨t,ua.trans ta,rfl,hash,valid,tag,out,k.next kept,scratch (same hin um) mem (by unfold Safe;decide)⟩

theorem rawBody (sig : WidthWire.Short) (pk : PublicKey) (fs : List Bool) (l : L) (p : Nat) (ans : BitVec 256)
    (s : MachineState) (pc : s.pc=0x149c#64) (out : s.getReg .x12=ADDR_HOUT) (k : Kept l.val p s)
    (count : fs.length=htSigBase l.val) (hin : HtInputs sig pk fs s) :
    ∃ m c t,m≤1652 ∧ c≤1792 ∧ Steps VImage (writeHash s ans) m c t ∧ Kept l.val p t ∧
      (match WidthBook.decode l.val ans with
       | none => t.pc=VR_PC_ver_fail
       | some v => t.pc=0x14ac#64 ∧ WidthRoute.Digits l v t ∧ HtInputs sig pk (fs++WidthFlags.ht l.val v) t) := by
  let h := writeHash s ans
  have hpc : h.pc=0x14a0#64 := by change s.pc+4#64=_;rw [pc];decide
  let u := vrSymHtCallDw.res.st.toState h (vrSymHtCallDw.res.pc.eval h+(0x14a0#64-0x1000#64))
  have U : Steps VImage h 1 1 u := symRun_reloc vrSymHtCallDw vrIndepHtCallDw codeHtCallDw h hpc trivial
  have ur : RegsPreserved [.x10] h u := SymState.regsPreserved vrPresHtCallDw h _
  have um : ∀ x,u.getMem x=h.getMem x := SymState.memEq_of_nil vrMemNilHtCallDw h _
  have kh := k.next ((writeHash_regsPreserved [] s ans).mono (by decide))
  have ku := kh.next (ur.mono (by decide))
  have h10 : u.getReg .x10=BitVec.ofNat 64 l.val := by change h.getReg .x3=_;exact kh.layer
  have hh := writeHash_getMem_words s ans
  rw [out] at hh
  obtain ⟨m,c,w,mb,cb,W,wp,wr,_,z⟩ := WidthRoute.routed_verify_inputs sig pk fs l ans u rfl h10 ku.layer
      ((um _).trans hh.1) ((um _).trans hh.2.1) count
      (same (scratch hin (writeHash_memEqOutside_hout s ans out) (by unfold Safe;decide)) um)
  let t := vrSymHtChk.res.st.toState w (vrSymHtChk.res.pc.eval w+(0x14a8#64-0x1000#64))
  have T : Steps VImage w 1 1 t := symRun_reloc vrSymHtChk vrIndepHtChk codeHtChk w wp trivial
  have tm : ∀ x,t.getMem x=w.getMem x := SymState.memEq_of_nil vrMemNilHtChk w _
  have tr' : RegsPreserved [] w t := SymState.regsPreserved vrPresHtChk w _
  refine ⟨_,_,t,by omega,by omega,(U.trans W).trans T, (ku.next wr).next (tr'.mono (by decide)),?_⟩
  change (match WidthBook.decode l.val ans with | none => _ | some _ => _) at z ⊢
  cases hv : WidthBook.decode l.val ans with
  | none =>
    rw [hv] at z
    change (if w.getReg .x10==0#64 then 0x1050#64 else 0x1004#64)+(0x14a8#64-0x1000#64)=VR_PC_ver_fail
    rw [z.1];decide
  | some v =>
    rw [hv] at z
    refine ⟨?_,?_,same z.2.2 tm⟩
    · change (if w.getReg .x10==0#64 then 0x1050#64 else 0x1004#64)+(0x14a8#64-0x1000#64)=0x14ac#64
      rw [z.1];decide
    · intro i;rw [MachineState.getByte,tm];exact z.2.1 i

end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
