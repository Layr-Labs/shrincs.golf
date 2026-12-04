import ShrincsGolfCandidate.Bgs4.Machine.WidthHtRunBounds
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem CodebookHelpers VerTree WidthVerifyInterface
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
def Final (sig : WidthWire.Short) (pk : PublicKey) (s : MachineState) : Option (Node × List Bool) → Prop
  | none => s.pc=VR_PC_ver_fail
  | some (r,fs) => Done sig pk fs r s

theorem fromHash {sig pk fs s root p} (j : L) (atS : At j.val p root s)
    (hp : p<2^(37-htBitOffset j.val)) (hin : HtInputs sig pk fs s) :
    ∃ u,u.pc=0x149c#64 ∧ u.getReg .x12=ADDR_HOUT ∧ Kept j.val p u ∧ HtInputs sig pk fs u ∧
      BRun s (hQuery (wireHWots j.val (tr j.val p) (lf j.val p) (ctr sig j) root))
        40 169 (fun t ans=> t=writeHash u ans) := by
  have hb : p<2^37 := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  obtain ⟨u,st,pc,q,v,t0,dst,keep,inv⟩:=head sig pk fs j p root s atS hb hin
  have ca : CodeAt VImage 0x149c#64 [0x00000073#32] := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hf : fetch VImage u=some (.base .ECALL) := by rw [CodeAt.fetch_at ca 0 0x73#32 (by decide) u pc];rfl
  refine ⟨u,pc,dst,keep,inv,(SimRun.steps_then st (SimRun.of_hash hf t0 v q)).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,by change 39+ORACLE_QUERY_RISCV_CYCLES*1≤169;decide⟩

theorem loop_of_tree (tree : SubRun) (sig : WidthWire.Short) (pk : PublicKey) :
    ∀ (rem l p : Nat) root flags s, 0<rem → l+rem=D_LAYERS → p<2^(37-htBitOffset l) →
      flags.length=htSigBase l → At l p root s → HtInputs sig pk flags s →
      BRun s (WidthPublic.scanHt sig rem p root flags) (stepsLeft rem) (cyclesLeft rem) (Final sig pk) := by
  intro rem
  induction rem with
  | zero => intro l p root flags s h;omega
  | succ r ih =>
    intro l p root flags s _ lr pos count atS hin
    have hl : l<D_LAYERS := by omega
    let j : L := ⟨l,hl⟩
    obtain ⟨u,pc,out,kept,inv,hq⟩:=fromHash j atS pos hin
    have leq : D_LAYERS-(r+1)=l := by omega
    rw [WidthPublic.scanHt]
    simp only [leq]
    apply BRun.widen (k:=40+(1710+treeSteps l+stepsLeft r)) (c:=169+(1931+treeCycles l+cyclesLeft r)) ?_
      (by simp only [stepsLeft,leq];omega) (by simp only [cyclesLeft,leq];omega)
    apply hq.bind
    rintro _ ans rfl
    obtain ⟨k,c,t,kb,cb,st,kt,part⟩:=rawBody sig pk flags j p ans u pc out kept count inv
    cases dec : WidthBook.decode l ans with
    | none =>
      rw [show WidthBook.decode j.val ans=none from dec] at part
      exact (BRun.steps st none (show Final sig pk t none from part)).widen (by omega) (by omega)
    | some v =>
      rw [show WidthBook.decode j.val ans=some v from dec] at part
      obtain ⟨wp,digits,hit⟩:=part
      obtain ⟨w,sw,wt,hw,dw⟩:=treeEntry j wp kt hit digits
      let ext := flags++WidthFlags.ht l v
      have nExt : ext.length=htSigBase (l+1) := by
        rw [← htSigBase_step l hl]
        simp [ext,WidthFlags.ht_len,count,Nat.add_assoc]
      have hr := tree sig pk ext j p v w pos ((WidthBook.some_iff _ _ _).mp dec).2.1 wt hw dw
      have hb : BRun w (rootProg sig ext j p v) (treeSteps l) (treeCycles l)
          (fun tt a => TreeRet l p a tt ∧ HtInputs sig pk ext tt) :=
        hr.conseq le_rfl (fun _ _ _ ⟨h1,h2,h3⟩ _ => ⟨⟨h1,h2⟩,h3⟩)
      apply BRun.widen (k:=k+5+(treeSteps l+(7+stepsLeft r))) (c:=c+5+(treeCycles l+(7+cyclesLeft r)))
        (BRun.thenSteps (st.trans sw) ?_) (by omega) (by omega)
      apply hb.bind
      rintro tt a ⟨ret,hitt⟩
      obtain ⟨z,sz,hiz,endz⟩:=afterTree j p ret hitt nExt
      cases r with
      | zero =>
        have last : j.val=3 := by change l=3;unfold D_LAYERS at lr;omega
        rw [if_pos last] at endz
        exact BRun.steps sz (some (a,ext)) (show Final sig pk z (some (a,ext)) from endz)
      | succ r =>
        have earlier : j.val≠3 := by change l≠3;unfold D_LAYERS at lr;omega
        rw [if_neg earlier] at endz
        exact BRun.thenSteps sz (ih (l+1) (tr l p) a ext z (by omega) (by omega) (pos_next l p hl pos).2 nExt endz hiz)
end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
