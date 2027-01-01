import ShrincsGolfCandidate.Match.Machine.SignTop
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
def rereadCode : List (BitVec 32):=[
  0x00001537#32, 0x0e853283#32, 0x00c29293#32, 0x00428293#32, 0x00553023#32,
  0x0e053283#32, 0x0092d293#32, 0x00553423#32, 0x02053823#32, 0x02053c23#32, 0x1140206f#32,
  0x000012b7#32, 0x00550463#32, 0x1890106f#32, 0xcb9fe06f#32,
  0x5002bc03#32, 0x00000a13#32, 0x20000a93#32, 0x00600b93#32, 0x00000d93#32, 0x4110006f#32,
  0x002b3293#32, 0x005a91b3#32, 0x000b0fb7#32, 0xb70fe06f#32
]
theorem reread_fits : rereadCode.length ≤ 25:=by decide
namespace RvsRead
private def pre1Code : List (BitVec 32):=rereadCode.take 11
private def pre2Code : List (BitVec 32):=(Loop.Store.shared.drop 2).take 12
private def post1Code : List (BitVec 32):=(Loop.Store.shared.drop 15).take 1
private def post2Code : List (BitVec 32):=(rereadCode.drop 11).take 2
private def post3Code : List (BitVec 32):=(rereadCode.drop 14).take 1
shrincs_block pre1Block:=symRun {} pre1Code 0x2f58#64 11
shrincs_block pre2Block:=symRun { noAlias := true } pre2Code 0x5094#64 12
shrincs_block post1Block:=symRun {} post1Code 0x50c8#64 1
shrincs_block post2Block:=symRun {} post2Code 0x2f84#64 2
shrincs_block post3Block:=symRun {} post3Code 0x2f90#64 1
private theorem post1MemNil : post1Block.res.st.mem=[]:=rfl
private theorem post2MemNil : post2Block.res.st.mem=[]:=rfl
private theorem post3MemNil : post3Block.res.st.mem=[]:=rfl
private theorem sh12 : (12#64 : Word).toNat % 64=12:=rfl
private theorem sh9 : (9#64 : Word).toNat % 64=9:=rfl
private theorem ffit_merkle {h : Nat} {tr : Tr} {v : VT} (hh : 2 ≤ h) (hf : FFit (h+1) tr v) :
    InMerkle v.val:=by
  cases tr with
  | tip _ => cases v <;> exact False.elim hf
  | join _ _ _ _ =>
    cases v with
    | low _ _ _ => exact False.elim hf
    | up val _ _ _ =>
      simp only [FFit,show ¬ h ≤ 1 by omega,↓reduceIte] at hf
      exact hf.1
private theorem vtAt_node {s : MachineState} {heap : Word} {v : VT} {i : Nat}
    (h : VTAt s heap v i) : NodeAt s (heap+BitVec.ofNat 64 (32*i)) v.val:=by
  cases v with
  | low _ _ _ => exact h.1
  | up _ _ _ _ => exact h.1
private theorem pairF_roots {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT}
    (hpair : PairFAt s 0x60000 gd.pos.uLog q) :
    InMerkle q.1.val /\ InMerkle q.2.val /\
    NodeAt s 0x60040#64 q.1.val /\ NodeAt s 0x60060#64 q.2.val:=by
  have hu:=FtsSignP.uLog_mem gd.pos
  have hfit:=hpair.fit
  have hmk : InMerkle q.1.val /\ InMerkle q.2.val:=by
    cases eq : ftsShape gd.pos.uLog with
    | tip _ => rw [eq] at hfit;exact False.elim hfit
    | join _ _ a b =>
      rw [eq] at hfit
      exact ⟨ffit_merkle (h:=gd.pos.uLog+1) (by omega) hfit.1,
             ffit_merkle (h:=gd.pos.uLog+1) (by omega) hfit.2⟩
  have h1:=vtAt_node hpair.left
  have h2:=vtAt_node hpair.right
  rw [show (0x60000 : Word)+BitVec.ofNat 64 (32*2)=0x60040#64 from by decide] at h1
  rw [show (0x60000 : Word)+BitVec.ofNat 64 (32*3)=0x60060#64 from by decide] at h2
  exact ⟨hmk.1,hmk.2,h1,h2⟩
private theorem pre1_eval (s : MachineState) :
    let u0:=pre1Block.res.toState s
    u0.pc=0x5094#64 /\
    u0.getReg .x10=0x1000#64 /\
    u0.getMem 0x1000#64=(s.getMem 0x10e8#64 <<< 12)+4#64 /\
    u0.getMem 0x1008#64=s.getMem 0x10e0#64 >>> 9 /\
    u0.getMem 0x1030#64=0#64 /\
    u0.getMem 0x1038#64=0#64:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Result.toState_pc,pre1Block.res,E.eval]
  · simp only [Result.toState_getReg,pre1Block.res,RegFile.get,E.eval]
  all_goals
    simp only [Result.toState_getMem,pre1Block.res,memEval,Addr.eval,E.eval,BinOp.eval,sh12,sh9]
    repeat (first | rw [if_true] | rw [if_neg (by decide)])
private theorem pre2_eval (u0 : MachineState) (h10 : u0.getReg .x10=0x1000#64) :
    let u:=pre2Block.res.toState u0
    u.pc=0x50c4#64 /\
    u.getReg .x5=0#64 /\
    u.getReg .x10=0x1000#64 /\
    u.getReg .x11=64#64 /\
    u.getReg .x12=0x1040#64 /\
    u.getMem 0x1010#64=u0.getMem 0x60040#64 /\
    u.getMem 0x1018#64=u0.getMem 0x60048#64 /\
    u.getMem 0x1020#64=u0.getMem 0x60060#64 /\
    u.getMem 0x1028#64=u0.getMem 0x60068#64:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Result.toState_pc,pre2Block.res,E.eval]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval,h10]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval,h10]; rfl
  all_goals
    simp only [Result.toState_getMem,pre2Block.res,memEval,Addr.eval,E.eval,h10]
    repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
private theorem add_8_eq :
    (0x60040#64 : Word)+8#64=0x60048#64 /\
    (0x60060#64 : Word)+8#64=0x60068#64 /\
    (0x10e0#64 : Word)+8#64=0x10e8#64 /\
    (0x508c : Word)+BitVec.ofNat 64 (4*14)=0x50c4#64 /\
    (0x508c : Word)+BitVec.ofNat 64 (4*15)=0x50c8#64 /\
    (0x50c4#64 : Word)+4#64=0x50c8#64:=by
  decide
private theorem hbuf_addrs :
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*0)=0x1000#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*1)=0x1008#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*2)=0x1010#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*3)=0x1018#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*4)=0x1020#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*5)=0x1028#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*6)=0x1030#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*7)=0x1038#64:=by
  decide
end RvsRead
theorem reread_run {im : Image} (hc : CodeAt im 0x2f58 rereadCode)
    (hs : CodeAt im 0x508c Loop.Store.shared) : ReadSpec im:=by
  open RvsRead ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
    ShrincsGolfCandidate.S2795.Scheme in
  intro s gd q g es ds hpc hdig hpair
  obtain ⟨hmk1,hmk2,hq1,hq2⟩:=pairF_roots hpair
  have hpos : s.getMem 0x10e0#64=w gd.pos.nat:=hdig.pos
  have hlf : s.getMem 0x10e8#64=w (gd.pos.leafAt 0):=by
    have h:=hdig.leaf 0 (by decide)
    rw [show (ADDR_POS : Word)+BitVec.ofNat 64 (8+8*0)=0x10e8#64 from add_8_eq.2.2.1] at h
    exact h
  have hlf_lt : gd.pos.leafAt 0 < 512:=gd.pos.lf0.isLt
  have hq1_1 : s.getMem 0x60048#64=nodeLo1 q.1.val:=by
    have h:=hq1.2.1;rw [add_8_eq.1] at h;exact h
  have hq2_1 : s.getMem 0x60068#64=nodeLo1 q.2.val:=by
    have h:=hq2.2.1;rw [add_8_eq.2.1] at h;exact h
  have hhdr : (s.getMem 0x10e8#64 <<< 12)+4#64 =
      BitVec.ofNat 64 (TAG_H_WOTS+(0 % 16)*2 ^ 8+(gd.pos.leafAt 0 % 4096)*2 ^ 12 +
        (0 % 2 ^ 24)*2 ^ 24+nodeHiBit q.1.val*2 ^ 48+nodeHiBit q.2.val*2 ^ 49):=by
    have hsum : TAG_H_WOTS+(0 % 16)*2 ^ 8+(gd.pos.leafAt 0 % 4096)*2 ^ 12 +
        (0 % 2 ^ 24)*2 ^ 24+nodeHiBit q.1.val*2 ^ 48+nodeHiBit q.2.val*2 ^ 49 =
        4+gd.pos.leafAt 0*2 ^ 12:=by
      rw [merkle_hiBit_zero hmk1,merkle_hiBit_zero hmk2,
        Nat.mod_eq_of_lt (by omega : gd.pos.leafAt 0 < 4096)]
      unfold TAG_H_WOTS;omega
    rw [hsum,hlf,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),
      show (4#64 : Word)=BitVec.ofNat 64 4 from rfl,bv_ofNat_add,Nat.add_comm]
  have htr : s.getMem 0x10e0#64 >>> 9=BitVec.ofNat 64 (htTree 0 gd.pos.nat):=by
    rw [hpos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)];rfl
  have hsub_pre1 : CodeAt im 0x2f58#64 pre1Code:=by
    simpa [pre1Code] using CodeAt.sub hc 0 11 (by decide)
  have hpre1 : Steps im s 11 11 (pre1Block.res.toState s) :=
    symRun_sound pre1Block hsub_pre1 s hpc (by simp only [Result.obligs,pre1Block.res,Oblig.all])
  set u0:=pre1Block.res.toState s with hu0_def
  obtain ⟨hu0pc,hu0_10,hm0_0,hm0_1,hm0_6,hm0_7⟩:=pre1_eval s
  rw [← hu0_def] at hu0pc hu0_10 hm0_0 hm0_1 hm0_6 hm0_7
  have hm_pre1 : MemEqOutside [(0x1000,0x1040)] s u0:=by
    refine SymState.memEqOutside _ _ fun kv hkv a ha => ?_
    have out:=ha _ (List.mem_cons_self ..)
    simp only [pre1Block.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp [Addr.eval] at out
  have hsub_pre2 : CodeAt im 0x5094#64 pre2Code:=by
    simpa [pre2Code] using CodeAt.sub hs 2 12 (by decide)
  have hpre2 : Steps im u0 12 12 (pre2Block.res.toState u0) :=
    symRun_sound pre2Block hsub_pre2 u0 hu0pc (by
      simp only [Result.obligs,pre2Block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hu0_10]; decide)
  set u:=pre2Block.res.toState u0 with hu_def
  obtain ⟨hupc,hu5,hu10,hu11,hu12,hm2_2,hm2_3,hm2_4,hm2_5⟩:=pre2_eval u0 hu0_10
  rw [← hu_def] at hupc hu5 hu10 hu11 hu12 hm2_2 hm2_3 hm2_4 hm2_5
  have hm_pre2 : MemEqOutside [(0x1010,0x1030)] u0 u:=by
    refine SymState.memEqOutside _ _ fun kv hkv a ha => ?_
    have out:=ha _ (List.mem_cons_self ..)
    simp only [pre2Block.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval,E.eval,BinOp.eval,hu0_10]; rintro rfl; revert out; decide)
  have hpre : Steps im s 23 23 u := hpre1.trans hpre2
  have hm_pre : MemEqOutside [(0x1000,0x1040)] s u := by
    intro a ha
    have hlo : a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat := ha _ (List.mem_cons_self ..)
    exact (hm_pre2 a (by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; subst hr; omega)).trans
      (hm_pre1 a ha)
  have hm0 : u.getMem 0x1000#64=(s.getMem 0x10e8#64 <<< 12)+4#64 :=
    (hm_pre2 0x1000#64 (by decide)).trans hm0_0
  have hm1 : u.getMem 0x1008#64=s.getMem 0x10e0#64 >>> 9 :=
    (hm_pre2 0x1008#64 (by decide)).trans hm0_1
  have hm2 : u.getMem 0x1010#64=s.getMem 0x60040#64 :=
    hm2_2.trans (hm_pre1 0x60040#64 (by decide))
  have hm3 : u.getMem 0x1018#64=s.getMem 0x60048#64 :=
    hm2_3.trans (hm_pre1 0x60048#64 (by decide))
  have hm4 : u.getMem 0x1020#64=s.getMem 0x60060#64 :=
    hm2_4.trans (hm_pre1 0x60060#64 (by decide))
  have hm5 : u.getMem 0x1028#64=s.getMem 0x60068#64 :=
    hm2_5.trans (hm_pre1 0x60068#64 (by decide))
  have hm6 : u.getMem 0x1030#64=0#64 :=
    (hm_pre2 0x1030#64 (by decide)).trans hm0_6
  have hm7 : u.getMem 0x1038#64=0#64 :=
    (hm_pre2 0x1038#64 (by decide)).trans hm0_7
  have hwords : ∀ j < 8,u.getMem (0x1000#64+BitVec.ofNat 64 (8*j)) =
      (if j=0 then BitVec.ofNat 64 (TAG_H_WOTS+(0 % 16)*2 ^ 8 +
          (gd.pos.leafAt 0 % 4096)*2 ^ 12+(0 % 2 ^ 24)*2 ^ 24 +
          nodeHiBit q.1.val*2 ^ 48+nodeHiBit q.2.val*2 ^ 49)
       else if j=1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat)
       else if j=2 then nodeLo0 q.1.val
       else if j=3 then nodeLo1 q.1.val
       else if j=4 then nodeLo0 q.2.val
       else if j=5 then nodeLo1 q.2.val
       else 0):=by
    intro j hj
    interval_cases j
    · rw [hbuf_addrs.1,hm0,hhdr];rfl
    · rw [hbuf_addrs.2.1,hm1,htr];rfl
    · rw [hbuf_addrs.2.2.1,hm2,hq1.1];rfl
    · rw [hbuf_addrs.2.2.2.1,hm3,hq1_1];rfl
    · rw [hbuf_addrs.2.2.2.2.1,hm4,hq2.1];rfl
    · rw [hbuf_addrs.2.2.2.2.2.1,hm5,hq2_1];rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.1,hm6];rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.2,hm7];rfl
  have hfetch : fetch im u=some (.base .ECALL) :=
    (CodeAt.fetch_at hs 14 0x00000073#32 rfl u (hupc.trans add_8_eq.2.2.2.1.symm)).trans decode_ecall
  have hvalid : hashArgumentsValid u=true :=
    hashArgumentsValid_of u 0x1000#64 0x1040#64 1 hu10 hu11 hu12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u=wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val:=by
    unfold wireHWots
    exact hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ hu10 hu11 (by decide) (by decide) hwords
  have hhash:=SimRun.of_hash hfetch hu5 hvalid hq
  have hsub_post1 : CodeAt im 0x50c8#64 post1Code:=by
    have h:=CodeAt.sub hs 15 1 (by decide)
    rw [add_8_eq.2.2.2.2.1] at h
    simpa [post1Code] using h
  have hsub_post2 : CodeAt im 0x2f84#64 post2Code:=by
    simpa [post2Code] using CodeAt.sub hc 11 2 (by decide)
  have hsub_post3 : CodeAt im 0x2f90#64 post3Code:=by
    simpa [post3Code] using CodeAt.sub hc 14 1 (by decide)
  have htop : (openFts (PairedVerify.old gd) q g es).top=(q.1.val,q.2.val):=rfl
  rw [askFts,htop]
  have hbind:=hhash.bind (m₂:=4)
    (P₂:=fun _ _ _ t y c₂ =>
      t.pc=0x1c48#64 /\ y=some (openFts (PairedVerify.old gd) q g es,ds) /\ c₂=⟨4,4,0,0⟩ /\
      MemEqOutside [(0x1040,0x1060)] u t)
    (fun v ans _ hv _ => by
      obtain ⟨rfl,_⟩:=hv
      have hvpc : (writeHash u ans).pc=0x50c8#64:=by
        rw [writeHash_pc,hupc,add_8_eq.2.2.2.2.2]
      have hpost1 : Steps im (writeHash u ans) 1 1 (post1Block.res.toState (writeHash u ans)) :=
        symRun_sound post1Block hsub_post1 (writeHash u ans) hvpc
          (by simp only [Result.obligs,post1Block.res,Oblig.all])
      set p1 := post1Block.res.toState (writeHash u ans)
      have hp1_10 : p1.getReg .x10 = 0x1000#64 := (SymState.regsPreserved (clob := []) rfl (writeHash u ans) _ .x10 (by simp)).trans ((writeHash_getReg u ans .x10).trans hu10)
      have hpost2 : Steps im p1 2 2 (post2Block.res.toState p1) :=
        symRun_sound post2Block hsub_post2 p1 rfl (by simp only [Result.obligs,post2Block.res,Oblig.all])
      set p2 := post2Block.res.toState p1
      have hp2pc : p2.pc = 0x2f90#64 := by
        simp only [p2, Result.toState_pc, post2Block.res, E.eval, CmpOp.eval, hp1_10]; rfl
      have hpost3 : Steps im p2 1 1 (post3Block.res.toState p2) :=
        symRun_sound post3Block hsub_post3 p2 hp2pc (by simp only [Result.obligs,post3Block.res,Oblig.all])
      have hm_post : ∀ a,(post3Block.res.toState p2).getMem a = (writeHash u ans).getMem a := fun a =>
        (SymState.memEq_of_nil post3MemNil p2 _ a).trans
          ((SymState.memEq_of_nil post2MemNil p1 _ a).trans (SymState.memEq_of_nil post1MemNil (writeHash u ans) _ a))
      refine (SimRun.of_steps_val (some (openFts (PairedVerify.old gd) q g es,ds)) ((hpost1.trans hpost2).trans hpost3)).conseq le_rfl ?_
      rintro t y c₂ ⟨rfl,rfl,rfl⟩ _
      refine ⟨rfl,rfl,rfl,fun a ha => ?_⟩
      have out:=ha _ (List.mem_cons_self ..)
      rw [hm_post a]
      apply writeHash_getMem_ne <;> rw [hu12] <;> rintro rfl <;> revert out <;> decide)
  refine (SimRun.steps_then hpre hbind).conseq (by decide) ?_
  rintro t y c ⟨c',⟨v,ans,c₁,c₂,⟨_,rfl⟩,_,⟨htpc,hy,rfl,hm_hi⟩,_,rfl⟩,_,rfl⟩ _
  refine ⟨by simp only [ExecCost.add,wireHWots,mkQuery_blocks,ORACLE_QUERY_RISCV_CYCLES];omega,
    htpc,hy,fun a ha => ?_⟩
  have hlo : a.toNat < 0x1000 \/ 0x1060 ≤ a.toNat:=ha (0x1000,0x1060) (List.mem_cons_self ..)
  have h1 : t.getMem a=u.getMem a:=hm_hi a (by
    intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;subst hr;omega)
  have h2 : u.getMem a=s.getMem a:=hm_pre a (by
    intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;subst hr;omega)
  exact h1.trans h2
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
