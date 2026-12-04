import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtEndsState
namespace ShrincsGolfCandidate.Sparse2928.SignHtEnds
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

theorem tipInput {s t:MachineState} {sk:SecretKey} {l:Fin 4} {leaf:Nat} {ds:Fin (htL l)→Fin 71} {hit:Bool} {tree:Word}
    (d:Fin (htL l)) (v:Fin (htL l)→Node129×Option Node129) (c:Config s sk l leaf ds hit tree)
    (row:Row s t l v d.val) : SignHtTip.Input t sk l leaf (asDigit d) (length l) (ds d) hit tree :=by
  let h:=c.base
  have mem (a:Word) (p:protectedMem a) (h:a.toNat<0xffe178):t.getMem a=s.getMem a:=inherited row _ p h
  refine ⟨⟨row.pc.trans (if_neg (Nat.ne_of_lt d.isLt)),?_,?_,?_,?_,row.digit,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  any_goals first
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.stack
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.sub
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.buf
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.core
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.leafReg
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.one
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.address
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.selected
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.count
    | exact (row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans h.pad
  any_goals first
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.layer
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.secret
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.low
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.high
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.mask
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.save
    | exact (mem _ (by unfold protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans h.ptr
  · intro j;apply (mem _ ?_ ?_).trans (h.treeBytes j)
    · unfold protectedMem SignHtSeedDraw.protectedMem;clear * - j;revert j;decide +kernel
    · clear * - j;revert j;decide +kernel
  · apply Eq.trans _ (c.words d)
    let j:=asDigit d
    have ok (e:Fin 22) : protectedMem (alignToDword (SignHtSeedChoice.loc e.val)) ∧
        (alignToDword (SignHtSeedChoice.loc e.val)).toNat<0xffe178 :=by
      unfold protectedMem SignHtSeedDraw.protectedMem;clear * - e;revert e;decide +kernel
    exact congrArg (fun w=>extractWord32 w (byteOffset (SignHtSeedChoice.loc d.val)/4)) (mem _ (ok j).1 (ok j).2)

theorem advance (ans:Tape) (atCall:Nat) (sk:SecretKey) (l:Fin 4) (i:Nat) (ds:Fin (htL l)→Fin 71) (hit:Bool) (tree:Word)
    (s t:MachineState) (d:Fin (htL l)) (hi:i<1024) (good:∀ j,(ds j).val≤(length l).val)
    (cfg:Config s sk l i ds hit tree) (row:Row s t l (arms ans atCall sk l i ds hit tree) d.val) :
    ∃ u k c,Trace Images.signImage ans (atCall+(1+(length l).val)*d.val) t k c (1+(length l).val) (1+(length l).val) u ∧
      k≤199+28*(length l).val ∧ c≤328+157*(length l).val ∧ Row s u l (arms ans atCall sk l i ds hit tree) (d.val+1) :=by
  let v:=arms ans atCall sk l i ds hit tree
  have h:=tipInput d v cfg row
  obtain ⟨z,k,c,path,ks,cs,tip⟩:=SignHtTip.run ans (atCall+(1+(length l).val)*d.val) sk t l i (asDigit d) (length l) (ds d) hit tree hi (good d) h
  have limit : z.getReg .x27=W (htL l):=(tip.regs _ (by unfold SignHtSeedHead.holds;decide)).trans ((row.regs _ (by unfold regHeld SignHtSeedHead.holds;decide)).trans cfg.limit)
  obtain ⟨st,store⟩:=SignHtStore.run z (asDigit d) (count l) (v d).1 tip.pc
    ((tip.regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.stack)
    ((tip.regs _ (by unfold SignHtSeedHead.holds;decide)).trans h.digitReg) tip.off limit tip.low tip.high tip.top
  let u:=SignHtStore.store.res.toState z
  have copied (a:Word) (no:∀ k:Fin 3,a≠atWord d.val k):u.getMem a=z.getMem a:=by
    apply store.frame a _ (no 1) (no 2);exact fun eq=>no 0 (eq.trans (BitVec.add_zero _).symm)
  refine ⟨u,_,_,path.trans (Trace.ofSteps st),by omega,by omega,store.pc,store.index,?_,?_,?_,?_⟩
  · intro r hr;apply (store.regs r ?_).trans ((tip.regs r hr.1).trans (row.regs r hr))
    cases r <;> first | rfl | exact False.elim (absurd hr (by unfold regHeld SignHtSeedHead.holds;decide))
  · intro a safe no
    exact (copied a (aboveWork a safe.2 (asDigit d))).trans ((tip.mem a safe.1 (no d (by omega))).trans (row.mem a safe (fun e he=>no e (by omega))))
  · intro e he q
    by_cases same:e=d
    · subst e;fin_cases q
      · exact (congrArg u.getMem (BitVec.add_zero _)).trans store.low
      · exact store.high
      · exact store.top
    · have ne:asDigit e≠asDigit d:=fun eq=>same (Fin.ext (congrArg (Fin.val (n:=22)) eq))
      have lt:e.val<d.val:=by have diff:e.val≠d.val:=fun x=>same (Fin.ext x);omega
      exact (copied _ (fun p=>splitWork (asDigit e) (asDigit d) q p ne)).trans
        ((tip.mem _ (inputLane (asDigit e) q) (beforeResult _ (workVS _ _) _)).trans (row.tips e lt q))
  · intro e he q
    have ay:=protectedLane (resultSlot e) q
    apply (copied _ (aboveWork _ ay.2 (asDigit d))).trans
    by_cases same:e=d
    · subst e
      have before : t.getMem (lane (resultSlot d) q)=s.getMem (lane (resultSlot d) q):=
        row.mem _ ay (fun e h=>splitSaved d e q (fun eq=>by subst e;omega))
      have open_:=tip.opened q
      change z.getMem (lane (resultSlot d) q)=(match (v d).2 with | none=>_ | some y=>_) at open_ ⊢
      split <;> rename_i eq <;> rw [eq] at open_
      · exact open_.trans before
      · exact open_
    · have lt:e.val<d.val:=by have diff:e.val≠d.val:=fun x=>same (Fin.ext x);omega
      exact (tip.mem _ ay.1 (splitSaved e d q same)).trans (row.opened e lt q)

theorem run (ans:Tape) (atCall:Nat) (sk:SecretKey) (l:Fin 4) (i:Nat) (ds:Fin (htL l)→Fin 71) (hit:Bool) (tree:Word)
    (s:MachineState) (hi:i<1024) (good:∀ j,(ds j).val≤(length l).val)
    (cfg:Config s sk l i ds hit tree) (n:Nat) (bound:n≤htL l) :
    ∃ t k c,Trace Images.signImage ans atCall s k c ((1+(length l).val)*n) ((1+(length l).val)*n) t ∧
      k≤(199+28*(length l).val)*n ∧ c≤(328+157*(length l).val)*n ∧ Row s t l (arms ans atCall sk l i ds hit tree) n :=by
  induction n with
  | zero =>
    have pos:htL l≠0:=by clear * - l;revert l;decide +kernel
    refine ⟨s,0,0,Trace.empty _ _,by simp,by simp,?_,cfg.initial,fun _ _=>rfl,fun _ _ _=>rfl,?_,?_⟩
    · rw [SignHtStore.next,if_neg (Ne.symm pos)];exact cfg.pc
    · intro e he;omega
    · intro e he;omega
  | succ n ih =>
    obtain ⟨t,k,c,p,kb,cb,row⟩:=ih (by omega)
    obtain ⟨u,kk,cc,more,kb',cb',row'⟩:=advance ans atCall sk l i ds hit tree s t ⟨n,by omega⟩ hi good cfg row
    have tr:=p.trans more
    refine ⟨u,_,_,tr.costs rfl rfl ?_ ?_,?_,?_,row'⟩
    all_goals rw [Nat.mul_succ] <;> omega

end ShrincsGolfCandidate.Sparse2928.SignHtEnds
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtEnds.run
