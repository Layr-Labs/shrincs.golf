-- Modified 2026-12-20: graft RKursatV 9,156 B verifier from accepted submission 979dcf0d (commit 21b6e26) onto graft-pr1048-kg.
-- Shadowed verifier DP schedule/install and startup (`verify_start_init`) from 979dcf0d (21b6e26).
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.FoldStream
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.VdpStart
import ShrincsGolfCandidate.Match.Machine.VfVdpA
local notation "qB6" => BitVec.ofNat 64
namespace ShrincsGolfCandidate.S2769.Machine.V21.Vdp
open ShrincsGolfCandidate.S2769.Machine.Vdp
open ShrincsGolfCandidate.S2769.Machine.Survive
section S_VdpSchedule
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
def seedACode:List (BitVec 32):=[0x100513#32,0x341000ef#32]
shrincs_block seedABlock:=symRun {} seedACode 0x21fc#64 3
def jumpACode:List (BitVec 32):=[0x3550006f#32]
shrincs_block jumpABlock:=symRun {} jumpACode 0x220c#64 2
theorem loopA_head :
   decodeInstruction 0xea858613#32=some (.base (.ADDI .x12 .x11 3752#12))∧
   decodeInstruction 0xb0513#32=some (.base (.ADDI .x10 .x22 0#12))∧
   decodeInstruction 0xf51ff0ef#32=some (.base (.JAL .x1 2096976#21))∧
   signExtend12 3752#12=-W (8*43)∧signExtend12 0#12=0#64∧
   addr 0x2d60 2+signExtend21 2096976#21=0x2cb8∧
   ((addr 0x2d60 2+4#64)&&&~~~1#64)=addr 0x2d60 3:=
 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem loopA_last:widthAt 43 11 (0+9)=43∧dpSpan 43 11 (0+9+1)+21=232:=by
 decide
def jumpLCode:List (BitVec 32):=[0xa60ff06f#32]
shrincs_block jumpLBlock:=symRun {} jumpLCode 0x2d74#64 2
def lastACode:List (BitVec 32):=[0xea858613#32,0x18f00513#32,0x4dd000ef#32]
theorem lastA_calls:∀ i < 1,Call lastACode 0x1fd4 i 43 11 (10+i):=by
 intro i hi
 rw [show i=0 by omega]
 exact ⟨0xea858613#32,0x18f00513#32,0x4dd000ef#32,3752#12,399#12,3292#21,
   rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def tailBCode:List (BitVec 32):=
 [0xeb058613#32,0xd200513#32,0x4c9000ef#32,
  0xeb058613#32,0x18f00513#32,0x4bd000ef#32]
theorem tailB_calls:∀ i < 2,Call tailBCode 0x1fe8 i 43 9 (9+i):=by
 intro i hi
 have h:i=0∨i=1:=by omega
 rcases h with rfl | rfl
 · exact ⟨0xeb058613#32,0xd200513#32,0x4c9000ef#32,3760#12,210#12,3272#21,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 · exact ⟨0xeb058613#32,0x18f00513#32,0x4bd000ef#32,3760#12,399#12,3260#21,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def jumpBCode:List (BitVec 32):=[0x5790006f#32]
shrincs_block jumpBBlock:=symRun {} jumpBCode 0x2000#64 2
shrincs_block resumeCBlock:=symRun {} resumeCCode 0x2d78#64 3
shrincs_block seedCBlock:=symRun {} seedCCode 0x2d80#64 3
shrincs_block setCBlock:=symRun {} setCCode 0x2d88#64 5
theorem loopC_head :
   decodeInstruction 0xe5058613#32=some (.base (.ADDI .x12 .x11 3664#12))∧
   decodeInstruction 0xb0513#32=some (.base (.ADDI .x10 .x22 0#12))∧
   decodeInstruction 0xf19ff0ef#32=some (.base (.JAL .x1 2096920#21))∧
   signExtend12 3664#12=-W (8*54)∧signExtend12 0#12=0#64∧
   addr 0x2d98 2+signExtend21 2096920#21=0x2cb8∧
   ((addr 0x2d98 2+4#64)&&&~~~1#64)=addr 0x2d98 3:=
 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem lastC_calls:∀ i < 2,Call lastCCode 0x2db0 i 54 10 (9+i):=by
 intro i hi
 have h:i=0∨i=1:=by omega
 rcases h with rfl | rfl
 · exact ⟨0xe5058613#32,0x1bc00513#32,0xf01ff0ef#32,3664#12,444#12,2096896#21,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 · exact ⟨0xe5858613#32,0x1bc00513#32,0xef5ff0ef#32,3672#12,444#12,2096884#21,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def handoffJump:List (BitVec 32):=[0x8a1fe06f#32]
shrincs_block handoffJumpBlock:=symRun {} handoffJump 0x3030#64 2
def synthCode:=runtimeCode ++ loopACode ++ jumpLCode ++
 resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
 RankBoot.vsgCode ++ handoffJump
theorem synth_length:synthCode.length=223:=by rfl
def holeACode:=[0x75b023#32,0x1b640513#32] ++ prepareCode ++ seedACode ++ setACode ++ jumpACode
def holeBCode:=lastACode ++ resumeBCode ++ tailBCode ++ jumpBCode
structure Schedule (im:Image):Prop where
 engine:Engine im
 prepare:CodeAt im 0x21f8 prepareCode
 prepB:CodeAt im 0x1d14 prepareB
 seedA:CodeAt im 0x21fc seedACode
 setA:CodeAt im 0x2204 setACode
 jumpA:CodeAt im 0x220c jumpACode
 loopA:CodeAt im 0x2d60 loopACode
 jumpL:CodeAt im 0x2d74 jumpLCode
 lastA:CodeAt im 0x1fd4 lastACode
 resumeB:CodeAt im 0x1fe0 resumeBCode
 tailB:CodeAt im 0x1fe8 tailBCode
 jumpB:CodeAt im 0x2000 jumpBCode
 resumeC:CodeAt im 0x2d78 resumeCCode
 seedC:CodeAt im 0x2d80 seedCCode
 setC:CodeAt im 0x2d88 setCCode
 loopC:CodeAt im 0x2d98 loopCCode
 lastC:CodeAt im 0x2db0 lastCCode
 ranks:CodeAt im 0x2dc8 RankBoot.vsgCode
 handoffJ:CodeAt im 0x3030 handoffJump
 handoff:CodeAt im 0x18d0 handoffCode
theorem schedule {im:Image} (hc:CodeAt im 0x2cb8 synthCode)
   (hh:CodeAt im 0x18d0 handoffCode) (hB:CodeAt im 0x1d14 prepareB)
   (hx:CodeAt im 0x21f0 holeACode) (hy:CodeAt im 0x1fd4 holeBCode):Schedule im:=
 ⟨engine (CodeAt.sub hc 0 42 (by decide)),
  CodeAt.sub hx 2 1 (by decide),
  hB,
  CodeAt.sub hx 3 2 (by decide),
  CodeAt.sub hx 5 2 (by decide),
  CodeAt.sub hx 7 1 (by decide),
  CodeAt.sub hc 42 5 (by decide),
  CodeAt.sub hc 47 1 (by decide),
  CodeAt.sub hy 0 3 (by decide),
  CodeAt.sub hy 3 2 (by decide),
  CodeAt.sub hy 5 6 (by decide),
  CodeAt.sub hy 11 1 (by decide),
  CodeAt.sub hc 48 2 (by decide),
  CodeAt.sub hc 50 2 (by decide),
  CodeAt.sub hc 52 4 (by decide),
  CodeAt.sub hc 56 6 (by decide),
  CodeAt.sub hc 62 6 (by decide),
  CodeAt.sub hc 68 154 (by decide),
  CodeAt.sub hc 222 1 (by decide),
  hh⟩
end S_VdpSchedule
section S_VdpPrepare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {im:Image} {s t:MachineState}
theorem init_prefix (h:Schedule im) (hp:s.pc=0x1d14) :
   ∃ u,Steps im s 5 5 u∧u.pc=0x21fc∧u.getReg .x9=s.getReg .x9∧
    u.getReg .x11=W (scratch 0)∧u.getMem (W (scratch 0))=1#64∧
    MemEqOutside [(scratch 0,scratch 0+8)] s u:=by
 have sb:=symRun_sound prepareBBlock h.prepB s hp (by simp only [prepareBBlock.res,Result.obligs,Oblig.all])
 let b:=prepareBBlock.res.toState s
 have b11:b.getReg .x11=W (scratch 0):=by
   simp only [b,Result.toState_getReg,SymState.toState_getReg,prepareBBlock.res,
    RegFile.get,E.eval,BinOp.eval]
   rfl
 have st:=symRun_sound prepareBlock h.prepare b rfl (by
   simp only [prepareBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,b11]
   decide)
 let u:=prepareBlock.res.toState b
 have bm:∀ x,b.getMem x=s.getMem x:=fun _=>rfl
 refine ⟨u,sb.trans st,rfl,rfl,b11,?_,?_⟩
 · rw [show u=prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b) from rfl,
     SymState.toState_getMem]
   rfl
 · have tail:MemEqOutside [(scratch 0,scratch 0+8)] b u:=by
    change MemEqOutside _ b (prepareBlock.res.st.toState b (prepareBlock.res.pc.eval b))
    apply SymState.memEqOutside
    intro kv hk c hc
    simp only [prepareBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    have out:=hc _ (List.mem_cons_self ..)
    rintro rfl
    exact (by decide : ¬((W (scratch 0)).toNat < scratch 0∨
     scratch 0+8≤(W (scratch 0)).toNat)) out
   intro x hx
   exact (tail x hx).trans (bm x)
theorem copy_prefix (h:Schedule im) (hp:s.pc=0x1d14)
   (r9:s.getReg .x9=W 0xff4a40) (empty:Blank s)
   (ld:DataAt FoldStream.dst 0xff3c90 s) :
   ∃ t,Steps im s 5 5 t∧t.pc=0x21fc∧t.getReg .x11=W (scratch 0)∧
    t.getReg .x9=W 0xff4a40∧(∀ w p,CellRow t w p 0)∧
    Pad t∧(∀ j,0 < j→ j≤11→∀ i < 444,t.getMem (W (scratch j+8*i))=0#64)∧
    DataAt FoldStream.dst 0xff3c90 t∧
    MemEqOutside [(scratch 0,scratch 0+8),(0xff3c90,0xff4a40)] s t:=by
 obtain ⟨t,st,tp,t9,tr,t0,tm⟩:=init_prefix h hp
 have zero:∀ q,0xfe05f0≤ q→ q < 0xff3c90→
    (q < scratch 0∨scratch 0+8≤ q)→ t.getMem (W q)=0#64:=by
   intro q l v e
   rw [read_away tm (by unfold MEMORY_BYTES;omega) e,empty q l v]
 have keep:DataAt FoldStream.dst 0xff3c90 t:=by
   apply DpBoot.keep_data ld _ (by rw [FoldStream.dst_len];decide)
   intro x hx _
   exact tm x (by simp [scratch];omega)
 refine ⟨t,st,tp,tr,t9.trans r9,?_,?_,?_,keep,?_⟩
 · intro w p
   change CellRow t w p 0
   intro i hi
   rw [WDp.count,Nat.zero_sub]
   cases i with
   | zero=>exact t0
   | succ i =>
    rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
    rfl
 · intro k hk j hj l
   exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
 · intro j h1 h2 i hi
   exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by unfold scratch;omega))
 · intro x hx
   simp only [List.forall_mem_cons] at hx
   exact tm x (by simpa using hx.1)
end S_VdpPrepare
section S_VdpGroups
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {im:Image} {s u t:MachineState} {d e f w p:Nat}
theorem block0 (w p:Nat) :
   dpPack w p (widths w p 11)=segment w p 0 ++ chunks w p 0 11:=by
 have a:=chunks_pack w p 0 11
 rw [a]
 congr 1
 simp only [DpBoot.segment,DpBoot.last,widths,Nat.zero_sub,Nat.zero_min,List.replicate_zero,List.nil_append]
 rfl
theorem table_body {a P:Word} {n G:Nat}
   (h:Engine im) (hp:s.pc=0x2d40) (ret:s.getReg .x1&&&~~~1#64=a)
   (ha:s.getReg .x11=W (scratch 0)) (hd:s.getReg .x9=W d)
   (hn:s.getReg .x10=W 1) (b:CellRow s w p 0) (pad:Pad s)
   (hw:1 < w) (lim:w≤54) (ad:d%8=0) (dl:0xff4a40≤ d)
   (du:d+8+n≤0xffcf70) (len:(chunks w p 0 11).length=n)
   (fresh:∀ j,0 < j→ j≤11→ Stale w p j s)
   (body:∀ u:MachineState,u.pc=a→ u.getReg .x11=W (scratch 0)→
    u.getReg .x9=W (d+8)→ CellRow u w p 0→ Pad u→(∀ j,0 < j→ j≤11→ Stale w p j u)→
    ∃ t,Steps im u G G t∧t.pc=P∧RowGrp w p 0 11 (d+8) u t) :
   ∃ t,Steps im s (8+G) (8+G) t∧
    t.pc=P∧t.getReg .x9=W (d+8+n)∧Pad t∧
    (∀ j≤11,CellRow t w p j)∧DataAt (dpPack w p (widths w p 11)) d t∧Work d (d+8+n) s t:=by
 obtain ⟨u,su,up,u11,u9,_,ud,um⟩:=emit h hp ha hd (by rw [wp_zero];exact hn)
   b hw (by decide) ad dl (by rw [wp_zero];omega)
 rw [wp_zero] at su u9 um
 have ub:CellRow u w p 0:=by
   intro i hi
   rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
   exact b i hi
 have uz:Pad u:=by
   intro j hj i hi hi'
   rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
   exact pad j hj i hi hi'
 have uf:∀ j,0 < j→ j≤11→ Stale w p j u:=by
   intro j h1 h2 i hi hi'
   rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
   exact fresh j h1 h2 i hi hi'
 obtain ⟨t,ut,tp,t9,tr,tz,td,tm⟩:=body u (up.trans ret) u11 (by rw [u9]) ub uz uf
 rw [len] at t9 tm
 have work:Work (d+8) (d+8+n) u t:=tm
 have sz:(segment w p 0).length=8:=by rw [segment_length hw,wp_zero]
 have old:=work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES;omega)
 refine ⟨t,Steps.of_eq (su.trans ut) (by unfold emitCost;omega) (by unfold emitCost;omega),tp,t9,tz,
   fun j hj=>tr j (by omega) (by omega),?_,work.initial um (by omega)⟩
 rw [block0]
 exact joinData old td (by rw [sz]) (by rw [sz])
end S_VdpGroups
section S_VdpTables
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {im:Image} {s:MachineState}
theorem tail_start:middle=chunks 43 9 9 2:=by
 have d:dpBytes 43 2 11=dpPack 43 9 (widths 43 9 (9+2)):=rfl
 have l:(dpPack 43 9 (widths 43 9 9)).length=7640:=by
   rw [dpPack_length,widths_length]
   rfl
 rw [middle,d,chunks_pack,← l,List.drop_left]
theorem plain_body (h:Schedule im) {u:MachineState} (up:u.pc=0x2204)
   (u11:u.getReg .x11=W (scratch 0)) (u9:u.getReg .x9=W (0xff4a40+8))
   (uc:CellRow u 43 11 0) (uz:Pad u) (uf:∀ j,0 < j→ j≤11→ Stale 43 11 j u) :
   ∃ t,Steps im u 26387 26387 t∧t.pc=0x1fe0∧RowGrp 43 11 0 11 (0xff4a40+8) u t:=by
 have sv:=symRun_sound setABlock h.setA u up trivial
 have sj:=symRun_sound jumpABlock h.jumpA (setABlock.res.toState u) rfl trivial
 obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6⟩:=loopA_head
 obtain ⟨t,vt,tp,t11,g1⟩:=loopK_all (s:=jumpABlock.res.toState (setABlock.res.toState u)) h.engine h.loopA hd0 hd1 hd2
   hd3 hd4 hd5 hd6 (lo:=0) (d:=0xff4a40+8) (L:=232) 9 loopA_spans loopA_last rfl
   u11 u9 rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
   (by rw [chunks_len_eq];decide) (by decide) (fun j h1 h2=>uf j h1 (by omega))
 have sl:=symRun_sound jumpLBlock h.jumpL t (by rw [tp];rfl) trivial
 obtain ⟨x,tx,xp,g2⟩:=rows_grp (s:=jumpLBlock.res.toState t) h.engine h.lastA (lo:=10)
   (d:=0xff4a40+8+(chunks 43 11 0 (9+1)).length) 1 lastA_calls rfl t11 g1.1
   (g1.2.1 10 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
   (by rw [chunks_len_eq];decide) (by rw [chunks_len_eq];decide)
   (by rw [chunks_len_eq,chunks_len_eq];decide)
   (fun j h1 h2=>stale_keep g1.2.2.2.2 (uf j (by omega) (by omega)) (by omega) (by omega) (by decide))
 have g2' : RowGrp 43 11 10 1 (0xff4a40+8+(chunks 43 11 0 (9+1)).length) t x :=
   ⟨g2.1,g2.2.1,g2.2.2.1,g2.2.2.2.1,fun a ha=>g2.2.2.2.2 a ha⟩
 have all := join_groups g1 g2' (by decide) (by decide) (by rw [chunks_len_eq]; decide)
 have n2:setABlock.res.steps=2:=rfl
 have c2:setABlock.res.cycles=2:=rfl
 have n1:jumpABlock.res.steps=1:=rfl
 have c1:jumpABlock.res.cycles=1:=rfl
 have m1:jumpLBlock.res.steps=1:=rfl
 have d1:jumpLBlock.res.cycles=1:=rfl
 rw [n2,c2] at sv
 rw [n1,c1] at sj
 rw [m1,d1] at sl
 have xp' : x.pc = 0x1fe0 := by rw [xp]; decide
 have e11:9+1+1=11:=rfl
 rw [e11] at all
 have all' : RowGrp 43 11 0 11 (0xff4a40+8) u x := all
 have pc:=plain_cycles
 exact ⟨x,Steps.of_eq ((((sv.trans sj).trans vt).trans sl).trans tx) (by omega) (by omega),xp',all'⟩
theorem plain_run (h:Schedule im) (hp:s.pc=0x21fc)
   (ha:s.getReg .x11=W (scratch 0)) (hd:s.getReg .x9=W 0xff4a40)
   (z:CellRow s 43 11 0) (pad:Pad s) (fresh:∀ j,0 < j→ j≤11→ Stale 43 11 j s) :
   ∃ t,Steps im s 26397 26397 t∧t.pc=0x1fe0∧t.getReg .x9=W 0xff7b28∧Pad t∧
    CellRow t 43 9 9∧(∀ j≤11,CellRow t 43 11 j)∧DataAt (dpBytes 43 0 11) 0xff4a40 t∧
    Work 0xff4a40 0xff7b28 s t:=by
 have su:=symRun_sound seedABlock h.seedA s hp trivial
 obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩:=table_body (s:=seedABlock.res.toState s) (G:=26387)
   h.engine rfl (by rw [show (seedABlock.res.toState s).getReg .x1=0x2204#64 from rfl];rfl) ha hd rfl z pad (by decide) (by decide) (by decide)
   (by decide) (by decide) plain_length fresh
   (fun _ up u11 u9 uc uz uf=>plain_body h up u11 u9 uc uz uf)
 exact ⟨t,su.trans ut,tp,t9,tz,tr 9 (by decide),tr,td,tm⟩
theorem middle_run (h:Schedule im) (hp:s.pc=0x1fe0)
   (hd:s.getReg .x9=W 0xff7b28) (z:CellRow s 43 9 9) (pad:Pad s)
   (low:∀ j≤9,CellRow s 43 11 j) (fresh:∀ j,9 < j→ j≤11→ Stale 43 9 j s) :
   ∃ t,Steps im s 8894 8894 t∧t.pc=0x2d78∧t.getReg .x9=W 0xff8e30∧Pad t∧
    (∀ j≤9,CellRow t 43 11 j)∧CellRow t 43 9 10∧CellRow t 43 9 11∧
    DataAt middle 0xff7b28 t∧Work 0xff7b28 0xff8e30 s t:=by
 have su:=symRun_sound resumeBBlock h.resumeB s hp trivial
 obtain ⟨t,ut,tp,_,t9,tc,tz,td,tm⟩:=rows (s:=resumeBBlock.res.toState s)
   h.engine h.tailB 2 tailB_calls rfl rfl hd z pad (by decide) (by decide)
   (by decide) (by decide) (by decide) (by rw [tailB_length];decide) fresh
 rw [tailB_cycles] at ut
 rw [tailB_length] at t9 tm
 rw [tail_start]
 have keep:∀ j≤9,CellRow t 43 11 j:=by
   intro j hj i hi
   have x:(W (scratch j+8*i)).toNat=scratch j+8*i:=
    bv_ofNat_toNat_of_lt (by unfold scratch;omega)
   rw [tm _ (by simp only [List.forall_mem_cons,x];exact
    ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
   exact low j hj i hi
 have sj:=symRun_sound jumpBBlock h.jumpB t (by rw [tp];rfl) trivial
 have n1:jumpBBlock.res.steps=1:=rfl
 have c1:jumpBBlock.res.cycles=1:=rfl
 rw [n1,c1] at sj
 refine ⟨jumpBBlock.res.toState t,(su.trans ut).trans sj,rfl,t9,tz,keep,tc 10 (by decide) (by decide),
   tc 11 (by decide) (by decide),td,?_⟩
 intro x hx
 apply tm
 simp [scratch] at hx ⊢
 omega
theorem broad_body (h:Schedule im) {u:MachineState} (up:u.pc=0x2d88)
   (u11:u.getReg .x11=W (scratch 0)) (u9:u.getReg .x9=W (0xff8e30+8))
   (uc:CellRow u 54 10 0) (uz:Pad u) (uf:∀ j,0 < j→ j≤11→ Stale 54 10 j u) :
   ∃ t,Steps im u 32366 32366 t∧t.pc=0x2dc8∧RowGrp 54 10 0 11 (0xff8e30+8) u t:=by
 have sv:=symRun_sound setCBlock h.setC u up trivial
 obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6⟩:=loopC_head
 obtain ⟨t,vt,tp,t11,g1⟩:=loop_all (s:=setCBlock.res.toState u) h.engine h.loopC hd0 hd1 hd2
   hd3 hd4 hd5 hd6 (lo:=0) (d:=0xff8e30+8) (v:=27) (c:=53) (L:=266) 8 loopC_spans loopC_last rfl
   u11 u9 rfl rfl rfl rfl uc uz (by decide) (by decide) (by decide) (by decide) (by decide)
   (by rw [chunks_len_eq];decide) (by decide) (by decide) (by decide)
   (fun j h1 h2=>uf j h1 (by omega))
 obtain ⟨x,tx,xp,g2⟩:=rows_grp (s:=t) h.engine h.lastC (lo:=9)
   (d:=0xff8e30+8+(chunks 54 10 0 (8+1)).length) 2 lastC_calls (by rw [tp];rfl) t11 g1.1
   (g1.2.1 9 (by decide) (by decide)) g1.2.2.1 (by decide) (by decide) (by decide)
   (by rw [chunks_len_eq];decide) (by rw [chunks_len_eq];decide)
   (by rw [chunks_len_eq,chunks_len_eq];decide)
   (fun j h1 h2=>stale_keep g1.2.2.2.2 (uf j (by omega) (by omega)) (by omega) (by omega) (by decide))
 have all:=join_groups g1 g2 (by decide) (by decide) (by rw [chunks_len_eq];decide)
 have n4:setCBlock.res.steps=4:=rfl
 have c4:setCBlock.res.cycles=4:=rfl
 rw [n4,c4] at sv
 have xp' : x.pc = 0x2dc8 := by rw [xp]; decide
 have e11:8+1+2=11:=rfl
 rw [e11] at all
 have all' : RowGrp 54 10 0 11 (0xff8e30+8) u x := all
 exact ⟨x,Steps.of_eq ((sv.trans vt).trans tx) broad_cycles broad_cycles,xp',all'⟩
theorem broad_run (h:Schedule im) (hp:s.pc=0x2d78) (hd:s.getReg .x9=W 0xff8e30)
   (z:CellRow s 54 10 0) (pad:Pad s) (fresh:∀ j,0 < j→ j≤11→ Stale 54 10 j s) :
   ∃ t,Steps im s 32378 32378 t∧t.pc=0x2dc8∧t.getReg .x9=W 0xffcf70∧
    DataAt (dpBytes 54 1 11) 0xff8e30 t∧Work 0xff8e30 0xffcf70 s t:=by
 have sb:=symRun_sound resumeCBlock h.resumeC s hp trivial
 let b:=resumeCBlock.res.toState s
 have bu:=symRun_sound seedCBlock h.seedC b rfl trivial
 obtain ⟨t,ut,tp,t9,_,_,td,tm⟩:=table_body (s:=seedCBlock.res.toState b) (G:=32366)
   h.engine rfl (by rw [show (seedCBlock.res.toState b).getReg .x1=0x2d88#64 from rfl];rfl) rfl hd rfl z pad (by decide) (by decide) (by decide)
   (by decide) (by decide) broad_length fresh
   (fun _ up u11 u9 uc uz uf=>broad_body h up u11 u9 uc uz uf)
 exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩
end S_VdpTables
section S_VdpJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
open DpBoot (tables plain_bytes)
theorem tables_run {im:Image} {s:MachineState} (h:Schedule im) (hp:s.pc=0x21fc)
   (ha:s.getReg .x11=W (scratch 0)) (hd:s.getReg .x9=W 0xff4a40)
   (z:∀ w p,CellRow s w p 0) (pad:Pad s)
   (empty:∀ j,0 < j→ j≤11→∀ i < 444,s.getMem (W (scratch j+8*i))=0#64) :
   ∃ t,Steps im s 67669 67669 t∧t.pc=0x2dc8∧
    DataAt tables 0xff4a40 t∧Work 0xff4a40 0xffcf70 s t:=by
 obtain ⟨u,su,up,u9,uz,ur,ul,ud,um⟩:=plain_run h hp ha hd (z 43 11) pad
   (fun j h1 h2 i _ hi=>empty j h1 h2 i hi)
 obtain ⟨v,uv,vp,v9,vz,vl,v10,v11,vd,vm⟩:=middle_run h up u9 ur uz (fun j hj=>ul j (by omega))
   (fun j h1 h2=>by
    rcases (show j=10∨j=11 by omega) with rfl | rfl
    · exact stale_of (ul 10 (by decide)) (by decide) (by decide)
    · exact stale_of (ul 11 (by decide)) (by decide) (by decide))
 have x:=um.link vm (by decide) (by decide)
 have fresh:∀ j,0 < j→ j≤11→ Stale 54 10 j v:=by
   intro j h1 h2
   rcases (show j≤9∨j=10∨j=11 by omega) with c | rfl | rfl
   · exact stale_of (vl j c) (by decide) (by interval_cases j <;> decide)
   · exact stale_of v10 (by decide) (by decide)
   · exact stale_of v11 (by decide) (by decide)
 obtain ⟨t,vt,tp,_,td,tm⟩:=broad_run h vp v9 (x.base (z 54 10) (by decide)) vz fresh
 have y:=vm.link tm (by decide) (by decide)
 have dl:=y.keep ud (by decide) (by rw [plain_bytes]) (by decide)
 have dm:=tm.keep vd (by decide) (by rw [middle_bytes]) (by decide)
 have both:=joinData dl dm (by rw [plain_bytes]) (by rw [plain_bytes])
 refine ⟨t,(su.trans uv).trans vt,tp,?_,x.link tm (by decide) (by decide)⟩
 exact joinData both td (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])
   (by rw [List.length_append,plain_bytes,DpBoot.middle_bytes])
end S_VdpJoin
section S_VdpInstall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
open DpBoot (tables fixedTail split_data table_bytes tail_len)
variable {im:Image} {s t:MachineState}
theorem restore (h:Schedule im) (hp:s.pc=0x1d14) (r9:s.getReg .x9=W 0xff4a40)
   (empty:Blank s) (pre0:DataAt FoldStream.dst 0xff3c90 s)
   (end0:DataAt RankBoot.vsgCompact 0xfffd48 s) :
   ∃ t,Steps im s synthSteps synthSteps t∧t.pc=0x2210∧
    t.getReg .x1=0x1004∧t.getReg .x2=0xfa0000∧
    DataAt (FoldStream.dst ++ tables ++ fixedTail) 0xff3c90 t∧
    MemEqOutside [(0xfe05f0,0x1000000)] s t:=by
 have len:=FoldStream.dst_len
 obtain ⟨u,su,up,ur,ud,uz,pad,emp,pref,um⟩:=copy_prefix h hp r9 empty pre0
 obtain ⟨v,uv,vp,vd,vm⟩:=tables_run h up ur ud uz pad emp
 have together:MemEqOutside [(0xfe05f0,0xffcf70)] s v:=by
   intro x hx
   simp at hx
   exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
 have d:=vm.keep pref (by decide) (by rw [len]) (by decide)
 have r:=joinData d vd (by rw [len]) (by rw [len])
 have packed:DataAt RankBoot.vsgCompact 0xfffd48 v:=by
   apply keep_data end0 _ (by rw [RankBoot.vsgCompact_len];decide)
   intro x hx _
   exact together x (by simp;omega)
 obtain ⟨w,vw,wp,fin,wf⟩:=RankBoot.vsg_install h.ranks vp packed
 have wj:=symRun_sound handoffJumpBlock h.handoffJ w wp trivial
 have wt:=symRun_sound handoffBlock h.handoff (handoffJumpBlock.res.toState w) rfl trivial
 have saved:DataAt (FoldStream.dst ++ tables) 0xff3c90 w:=by
   apply keep_data r _ (by rw [List.length_append,len,table_bytes];decide)
   intro x _ hi
   rw [List.length_append,len,table_bytes] at hi
   exact wf x (by simp;omega)
 have frame:MemEqOutside [(0xfe05f0,0x1000000)] s w:=by
   intro x hx
   simp at hx
   exact (wf x (by simp;omega)).trans (together x (by simp;omega))
 have a:=joinData saved fin (by rw [List.length_append,len,table_bytes])
   (by rw [List.length_append,len,table_bytes])
 exact ⟨_,((su.trans uv).trans vw).trans (wj.trans wt),rfl,rfl,rfl,a,frame⟩
end S_VdpInstall
end ShrincsGolfCandidate.S2769.Machine.V21.Vdp
namespace ShrincsGolfCandidate.S2769.Machine.V21.FoldGen
open ShrincsGolfCandidate.S2769.Machine.FoldGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.V21.Survive (verifyImage
 codeAt_routines routineWords routineWords_length codeAt_gen)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
def vfGlueA:List (BitVec 32):=[0xff4537#32,0xc9050513#32,0x2a00613#32,0x7780006f#32]
def vfGlueB:List (BitVec 32):=[0x700693#32,0x8f37#32,0x4800f93#32,0x745000ef#32,
 0x3500613#32,0x600693#32,0x739000ef#32,0x450493#32,0xc11ff06f#32]
abbrev vfB1Code:List (BitVec 32):=(vfGlueB.drop 0).take 4
abbrev vfB2Code:List (BitVec 32):=(vfGlueB.drop 4).take 3
abbrev vfB3Code:List (BitVec 32):=(vfGlueB.drop 7).take 2
shrincs_block vfABlock:=symRun {} vfGlueA 0x1960#64 5
shrincs_block vfB1Block:=symRun {} vfB1Code 0x20e4#64 5
shrincs_block vfB2Block:=symRun {} vfB2Code 0x20f4#64 4
shrincs_block vfB3Block:=symRun {} vfB3Code 0x2100#64 3
theorem vf_glueA_at:CodeAt verifyImage 0x1960 vfGlueA:=by
 have link:=CodeAt.sub codeAt_routines 538 4 (by rw [routineWords_length];decide)
 rw [show (routineWords.drop 538).take 4=vfGlueA by decide +kernel] at link
 exact link
theorem vf_glueB_at:CodeAt verifyImage 0x20e4 vfGlueB:=by
 have link:=CodeAt.sub codeAt_routines 1019 9 (by rw [routineWords_length];decide)
 rw [show (routineWords.drop 1019).take 9=vfGlueB by decide +kernel] at link
 exact link
theorem vf_tab_at:CodeAt verifyImage 0x3034 tabCode:=by
 have h:ShrincsGolfCandidate.S2769.Machine.V21.VTape.gen=tabCode:=by decide
 rw [← h]
 exact codeAt_gen
theorem vf_desc_odd:∀ i < 9,
   (extractHalfword (bytesToWordLE ((ShrincsGolfCandidate.S2769.Machine.V21.VTape.payload.drop (8*(i / 4))).take 8))
    (i%4)).toNat=descOdd.getD i 0:=by
 decide +kernel
theorem vf_desc_even:∀ i < 9,
   (extractHalfword (bytesToWordLE ((ShrincsGolfCandidate.S2769.Machine.V21.VTape.payload.drop (8*((9+i) / 4))).take 8))
    ((9+i)%4)).toNat=descEven.getD i 0:=by
 decide +kernel
theorem vf_fold_run (s:MachineState) (hpc:s.pc=0x1960#64) (hx2:s.getReg .x2=W 0xfffce0)
   (hD:DataAt ShrincsGolfCandidate.S2769.Machine.V21.VTape.payload 0xfffce0 s)
   (hz:∀ k:Word,0xff3c90≤ k.toNat→ k.toNat < 0xff4a40→ s.getMem k=0#64) :
   ∃ t,Steps verifyImage s 12171 17301 t∧t.pc=0x1d14#64∧t.getReg .x9=W 0xff4a40∧
    DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t∧
    (∀ k:Word,(k.toNat < 0xff3c90∨0xff4a40≤ k.toNat)→ t.getMem k=s.getMem k):=by
 have hmem:MEMORY_BYTES=2^24:=rfl
 have hlen:ShrincsGolfCandidate.S2769.Machine.V21.VTape.payload.length=40:=
   ShrincsGolfCandidate.S2769.Machine.V21.VTape.payload_length
 have lenO:(tabCells 7 43 descOdd).length=388:=by rw [tabCells_length _ _ _ (by decide)];rfl
 have lenE:(tabCells 6 54 descEven).length=487:=by rw [tabCells_length _ _ _ (by decide)];rfl
 have hT:=vf_tab_at
 have stA:=symRun_sound vfABlock vf_glueA_at s hpc (by simp only [vfABlock.res,Result.obligs,Oblig.all])
 let u1:=vfABlock.res.toState s
 have hu1_mem:∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil (st:=vfABlock.res.st) rfl s _
 have hB1:CodeAt verifyImage 0x20e4 vfB1Code:=CodeAt.sub vf_glueB_at 0 4 (by decide)
 have st1:=symRun_sound vfB1Block hB1 u1 rfl (by simp only [vfB1Block.res,Result.obligs,Oblig.all])
 let u2:=vfB1Block.res.toState u1
 have hu2_pc:u2.pc=0x3034#64:=rfl
 have hu2_mem:∀ a,u2.getMem a=s.getMem a:=fun a =>
   (SymState.memEq_of_nil (st:=vfB1Block.res.st) rfl u1 _ a).trans (hu1_mem a)
 have hu2_2:u2.getReg .x2=W 0xfffce0:=hx2
 have hu2_10:u2.getReg .x10=W 0xff3c90:=rfl
 have hu2_12:u2.getReg .x12=W 42:=rfl
 have hu2_13:u2.getReg .x13=W 7:=rfl
 have hu2_30:u2.getReg .x30=W 32768:=rfl
 have hu2_31:u2.getReg .x31=W 72:=rfl
 have hu2_ra:u2.getReg .x1=0x20f4#64:=rfl
 have hdescO:∀ i < 9,(u2.getHalfword (W (0xfffce0+2*i))).toNat=descOdd.getD i 0:=by
   intro i hi
   have e0:u2.getHalfword (W (0xfffce0+2*i))=s.getHalfword (W (0xfffce0+2*i)):=by
    unfold MachineState.getHalfword;rw [hu2_mem]
   rw [e0,half_of_dataAt hD (by decide) (by rw [hlen];decide) i (by rw [hlen];omega),vf_desc_odd i hi]
 obtain ⟨u3,hr3,hu3_pc,hw3,hu3_10,hu3_2,hu3_pres⟩:=
   tab_run hT (m:=7) (w:=43) (base:=0xff3c90) (dp:=0xfffce0) (ds:=descOdd) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
    hu2_2 hu2_10 hu2_12 hu2_13 hu2_30 hu2_31 hdescO
 have hu3_pc' : u3.pc = 0x20f4#64 := by rw [hu3_pc, hu2_ra]; rfl
 have hB2:CodeAt verifyImage 0x20f4 vfB2Code:=CodeAt.sub vf_glueB_at 4 3 (by decide)
 have st2 := symRun_sound vfB2Block hB2 u3 hu3_pc' (by simp only [vfB2Block.res, Result.obligs, Oblig.all])
 let u4:=vfB2Block.res.toState u3
 have hu4_pc:u4.pc=0x3034#64:=rfl
 have hu4_mem:∀ a,u4.getMem a=u3.getMem a:=SymState.memEq_of_nil (st:=vfB2Block.res.st) rfl u3 _
 have hu4_2:u4.getReg .x2=W 0xfffcf2:=hu3_2
 have hu4_10:u4.getReg .x10=W 0xff42a0:=hu3_10
 have hu4_12:u4.getReg .x12=W 53:=rfl
 have hu4_13:u4.getReg .x13=W 6:=rfl
 have hu4_30:u4.getReg .x30=W 32768:=(hu3_pres .x30 (by decide)).trans hu2_30
 have hu4_31:u4.getReg .x31=W 72:=(hu3_pres .x31 (by decide)).trans hu2_31
 have hu4_ra:u4.getReg .x1=0x2100#64:=rfl
 have hdescE:∀ i < 9,(u4.getHalfword (W (0xfffcf2+2*i))).toNat=descEven.getD i 0:=by
   intro i hi
   have e0:u4.getHalfword (W (0xfffcf2+2*i))=s.getHalfword (W (0xfffce0+2*(9+i))):=by
    rw [show 0xfffcf2+2*i=0xfffce0+2*(9+i) by omega]
    have e1:u4.getHalfword (W (0xfffce0+2*(9+i)))=u3.getHalfword (W (0xfffce0+2*(9+i))):=by
     unfold MachineState.getHalfword;rw [hu4_mem]
    rw [e1,hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
    unfold MachineState.getHalfword;rw [hu2_mem]
   rw [e0,half_of_dataAt hD (by decide) (by rw [hlen];decide) (9+i) (by rw [hlen];omega),vf_desc_even i hi]
 obtain ⟨u5,hr5,hu5_pc,hw5,hu5_10,-,-⟩:=
   tab_run hT (m:=6) (w:=54) (base:=0xff42a0) (dp:=0xfffcf2) (ds:=descEven) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u4 hu4_pc
    hu4_2 hu4_10 hu4_12 hu4_13 hu4_30 hu4_31 hdescE
 have hu5_pc' : u5.pc = 0x2100#64 := by rw [hu5_pc, hu4_ra]; rfl
 have hB3:CodeAt verifyImage 0x2100 vfB3Code:=CodeAt.sub vf_glueB_at 7 2 (by decide)
 have st3 := symRun_sound vfB3Block hB3 u5 hu5_pc' (by simp only [vfB3Block.res, Result.obligs, Oblig.all])
 let u6:=vfB3Block.res.toState u5
 have hm6:∀ a,u6.getMem a=u5.getMem a:=SymState.memEq_of_nil (st:=vfB3Block.res.st) rfl u5 _
 have hu6_9:u6.getReg .x9=W 0xff4a40:=by
   simp only [u6,Result.toState_getReg,SymState.toState_getReg,vfB3Block.res,RegFile.get,E.eval,BinOp.eval]
   rw [hu5_10]
   rfl
 have cellsO:∀ g < (tabCells 7 43 descOdd).length,
    w32 u6 (0xff3c90+4*g)=(tabCells 7 43 descOdd).getD g 0:=by
   intro g hg
   rw [lenO] at hg
   rw [w32_congr hm6,hw5.out (0xff3c90+4*g) (by omega) (by omega) (Or.inl (by omega)),
    w32_congr hu4_mem,hw3.cells g (by rw [lenO];exact hg)]
 have cellsE:∀ g < (tabCells 6 54 descEven ++ [0]).length,
    w32 u6 (0xff42a0+4*g)=(tabCells 6 54 descEven ++ [0]).getD g 0:=by
   intro g hg
   rw [List.length_append,lenE] at hg
   rw [w32_congr hm6,List.getD_eq_getElem?_getD]
   by_cases hg' : g < 487
   · rw [List.getElem?_append_left (by rw [lenE]; exact hg'), ← List.getD_eq_getElem?_getD]
     exact hw5.cells g (by rw [lenE]; exact hg')
   · have h7:g=487:=by simp at hg;omega
     subst h7
     rw [List.getElem?_append_right (by rw [lenE] <;> omega),lenE]
     simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
     rw [hw5.out (0xff42a0+4*487) (by omega) (by omega) (Or.inr (by rw [lenE] <;> omega)),
      w32_congr hu4_mem,
      hw3.out (0xff42a0+4*487) (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega)),
      w32_congr hu2_mem,w32_def s (by omega) (by omega),
      hz (W (0xff42a0+4*487 - (0xff42a0+4*487)%8)) (by decide) (by decide)]
     all_goals rfl
 have dO:DataAt (paddedFoldTable (row91 1)) 0xff3c90 u6:=by
   rw [← tabWords_odd1]
   exact dataAt_of_cells cellsO (by decide) (by rw [lenO];decide)
 have dE:DataAt (paddedFoldTable (row91 0)) 0xff42a0 u6:=by
   rw [← tabWords_even]
   exact dataAt_of_cells cellsE (by decide) (by rw [List.length_append,lenE];decide)
 have lpO:(paddedFoldTable (row91 1)).length=1552:=by
   rw [← tabWords_odd1, wordsLE_length', pairWords_length, lenO] <;> rfl
 refine ⟨u6,Steps.of_eq (((((stA.trans st1).trans hr3).trans st2).trans hr5).trans st3)
   (by decide) (by decide),rfl,hu6_9,NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]),?_⟩
 intro k hk
 rw [hm6,hw5.keys k (by rw [lenE];omega),hu4_mem,hw3.keys k (by rw [lenO];omega),hu2_mem]
theorem vf_fold_dst:FoldStream.dst=paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0):=by
 decide +kernel
end ShrincsGolfCandidate.S2769.Machine.V21.FoldGen
namespace ShrincsGolfCandidate.S2769.Machine.V21
open ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
namespace Survive
open NttBoot
set_option maxHeartbeats 2500000
private theorem vdp_at:CodeAt verifyImage VF_PC_boot Vdp.synthCode:=by
 have code:bootWords=Vdp.synthCode:=by decide +kernel
 rw [← code]
 exact codeAt_boot
private theorem handoff_at:CodeAt verifyImage 0x18d0 Vdp.handoffCode:=by
 have link:=CodeAt.sub codeAt_routines 502 4 (by rw [routineWords_length];decide)
 rw [show (routineWords.drop 502).take 4=Vdp.handoffCode by decide +kernel] at link
 exact link
private theorem holeA_at:CodeAt verifyImage 0x21f0 Vdp.holeACode:=by
 have link:=CodeAt.sub codeAt_routines 1086 8 (by rw [routineWords_length] <;> decide)
 rw [show (routineWords.drop 1086).take 8=Vdp.holeACode by decide +kernel] at link
 exact link
private theorem holeB_at:CodeAt verifyImage 0x1fd4 Vdp.holeBCode:=by
 have link:=CodeAt.sub codeAt_routines 951 12 (by rw [routineWords_length];decide)
 rw [show (routineWords.drop 951).take 12=Vdp.holeBCode by decide +kernel] at link
 exact link
private theorem prepB_at:CodeAt verifyImage 0x1d14 Vdp.prepareB:=by
 have link:=CodeAt.sub codeAt_routines 775 4 (by rw [routineWords_length];decide)
 rw [show (routineWords.drop 775).take 4=Vdp.prepareB by decide +kernel] at link
 exact link
private theorem vdp_keep_sig {s t:MachineState} {ranges:List (Nat × Nat)}
   (hm:MemEqOutside ranges s t) (hal:∀ r ∈ ranges,r.1%8=0∧r.2%8=0)
   (hlo:∀ r ∈ ranges,2834≤ r.1) :
   readBuffer t 80 2754=readBuffer s 80 2754:=by
 unfold readBuffer
 apply congrArg (BitVec.ofNat (8*2754))
 apply Finset.sum_congr rfl
 intro j hj
 rw [hm.getByte hal]
 intro rng hrng
 have hj' := Finset.mem_range.mp hj
 rw [bv_ofNat_toNat_of_lt (by omega)]
 exact .inl (by have:=hlo rng hrng;omega)
private abbrev STUB:Word:=VF_PC_unpack_sig+BitVec.ofNat 64 (4*149)
private def stubCut (k n:Nat):List (BitVec 32):=(stubCode.drop k).take n
private theorem codeAt_stubCut (k n:Nat) (h:k+n≤9) :
   CodeAt verifyImage (STUB+qB6 (4*k)) (stubCut k n):=
 CodeAt.sub codeAt_stub k n h
shrincs_block stubSetup:=symRun {} (stubCut 0 3) STUB 3
shrincs_block stubJump:=symRun {} (stubCut 8 1) (STUB+BitVec.ofNat 64 (4*8)) 1
private def stubSeed (i:Nat):SymState:=
 let r:=RegFile.init.set .x5 (.c (qB6 (diskBase+40+8*i)))
 ⟨(r.set .x6 (.c 0x1000#64)).set .x7 (.c (qB6 (0xfc0+8*i))),[],[]⟩
private def stubNext (i:Nat):Word:=
 if i+1 < 8 then STUB+qB6 (4*3) else STUB+qB6 (4*8)
private def StubOK (i:Nat):Prop:=
 ∃ rf,symRunAux {} (stubCut 3 5) (STUB+qB6 (4*3)) 5 (stubSeed i)=
    some ⟨⟨rf,[(⟨none,qB6 (0xfc0+8*i)⟩,.ld (.c (qB6 (diskBase+40+8*i))))],[]⟩,
     .c (stubNext i),.branch,5,5⟩∧
   regFilePreserved [.x5,.x6,.x7,.x28] rf=true∧
   rf.get .x5=.c (qB6 (diskBase+40+8*(i+1)))∧
   rf.get .x6=.c 0x1000#64∧rf.get .x7=.c (qB6 (0xfc0+8*(i+1)))
private theorem stub_checked (i:Fin 8):StubOK i.val:=by
 fin_cases i <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
private theorem stub_loop (s:MachineState) (hp:s.pc=STUB+qB6 (4*3))
   (h5:s.getReg .x5=qB6 (diskBase+40)) (h6:s.getReg .x6=0x1000#64)
   (h7:s.getReg .x7=0xfc0#64) :
   ∀ i≤8,∃ t,Steps verifyImage s (5*i) (5*i) t∧
    (i < 8→ t.pc=STUB+qB6 (4*3))∧(i=8→ t.pc=STUB+qB6 (4*8))∧
    t.getReg .x5=qB6 (diskBase+40+8*i)∧t.getReg .x6=0x1000#64∧
    t.getReg .x7=qB6 (0xfc0+8*i)∧RegsPreserved [.x5,.x6,.x7,.x28] s t∧
    (∀ a:Word,(a.toNat < 0xfc0∨0xfc0+8*i≤ a.toNat)→ t.getMem a=s.getMem a)∧
    ∀ j < i,t.getMem (qB6 (0xfc0+8*j))=s.getMem (qB6 (diskBase+40+8*j)):=by
 intro i
 induction i with
 | zero =>
   intro _
   exact ⟨s,Steps.refl s,fun _=>hp,fun h=>absurd h (by decide),h5,h6,h7,fun _ _=>rfl,
    fun _ _=>rfl,by intros;omega⟩
 | succ i ih =>
   intro hi
   obtain ⟨u,su,pu,_,u5,u6,u7,ru,mu,old⟩:=ih (by omega)
   obtain ⟨rf,hc,hreg,r5,r6,r7⟩:=stub_checked ⟨i,by omega⟩
   have hseed:(stubSeed i).toState u (STUB+qB6 (4*3))=u:=by
    refine MachineState.ext' ?_ rfl rfl (pu (by omega)).symm rfl rfl rfl rfl
    funext x
    cases x <;> first | rfl | exact u5.symm | exact u6.symm | exact u7.symm
   have run:=(symRunAux_sound {} verifyImage u _ _ _ _ _ hc (codeAt_stubCut 3 5 (by decide))
    (by simp)).1
   rw [hseed] at run
   let t:=Result.toState ⟨⟨rf,[(⟨none,qB6 (0xfc0+8*i)⟩,
    .ld (.c (qB6 (diskBase+40+8*i))))],[]⟩,.c (stubNext i),.branch,5,5⟩ u
   have hmem (a:Word):t.getMem a=
     if a=qB6 (0xfc0+8*i) then u.getMem (qB6 (diskBase+40+8*i))
     else u.getMem a:=rfl
   have hne (a:Word) (ha:a.toNat < 0xfc0∨0xfc0+8*(i+1)≤ a.toNat∨a.toNat < 0xfc0+8*i) :
     a≠qB6 (0xfc0+8*i):=by
    rintro rfl
    rw [bv_ofNat_toNat_of_lt (by omega)] at ha
    omega
   refine ⟨t,(su.trans run).of_eq (by show 5*i+5=5*(i+1);omega) (by show 5*i+5=5*(i+1);omega),fun h=>?_,fun h=>?_,?_,?_,?_,
    ru.trans (SymState.regsPreserved hreg u _) (fun _ h=>h) (fun _ h=>h),?_,?_⟩
   · change stubNext i=_
     rw [stubNext,if_pos h]
   · change stubNext i=_
     rw [stubNext,if_neg (by omega)]
   · exact congrArg (fun e:E=>e.eval u) r5
   · exact congrArg (fun e:E=>e.eval u) r6
   · exact congrArg (fun e:E=>e.eval u) r7
   · intro a ha
     rw [hmem,if_neg (hne a (by omega))]
     exact mu a (by omega)
   · intro j hj
     rw [hmem]
     by_cases e:j=i
     · subst e
       rw [if_pos rfl]
       exact mu _ (by rw [bv_ofNat_toNat_of_lt (by unfold diskBase;omega)];unfold diskBase;omega)
     · rw [if_neg (hne _ (by rw [bv_ofNat_toNat_of_lt (by omega)];omega))]
       exact old j (by omega)
theorem verify_start_init (msg:Message) (pk:PublicKey) (sig:Bytes 2754) :
   let s:=initialState vfSub .verify (msg,pk,sig)
   ∃ t,Steps verifyImage s 105774 110904 t∧t.pc=VF_PC_unpack_sig∧
    t.getReg .x1=0x1004#64∧t.getReg .x2=qB6 STACK_TOP∧
    PkInMem t pk∧MsgInMem t msg∧readBuffer t 80 2754=sig∧RodataAt t∧TableAt t∧
    ∀ a:Word,2834≤ a.toNat→ a.toNat < 0xfe05f0→(a.toNat < 0xfc0∨0x1000≤ a.toNat)→ t.getMem a=0:=by
 intro s
 obtain ⟨hpc,hr,hpk,hmsg,hsig,hro,hzero⟩:=verify_init msg pk sig
 let e:=surviveEntry.res.toState s
 have he:=symRun_sound surviveEntry codeAt_entry s hpc
   (by simp [Result.obligs,surviveEntry.res,Oblig.all])
 let e1:=stubSetup.res.toState e
 have he1:=symRun_sound stubSetup (by simpa using codeAt_stubCut 0 3 (by decide)) e rfl
   (by simp [Result.obligs,stubSetup.res,Oblig.all])
 have e1_5:e1.getReg .x5=qB6 (diskBase+40):=by
   change s.getReg .x2+40#64=_
   rw [hr];rfl
 obtain ⟨e2,he2,_,pe2,_,_,_,re2,me2,copied⟩:=stub_loop e1 rfl e1_5 rfl rfl 8 le_rfl
 have he3:=symRun_sound stubJump (codeAt_stubCut 8 1 (by decide)) e2 (pe2 rfl)
   (by simp [Result.obligs,stubJump.res,Oblig.all])
 let u:=stubJump.res.toState e2
 have hum:∀ a,u.getMem a=e2.getMem a:=SymState.memEq_of_nil (st:=stubJump.res.st) rfl e2 _
 have keep (a:Word) (ha:a.toNat < 0xfc0∨0x1000≤ a.toNat):u.getMem a=s.getMem a:=
   (hum a).trans (me2 a (by omega))
 have hu2:u.getReg .x2=qB6 diskBase:=by
   change e2.getReg .x2=_
   rw [re2 .x2 (by decide)]
   exact hr
 obtain ⟨desc,rest⟩:=DpBoot.split_data (b:=0xfffd08) hro (by rw [VTape.payload_length]) (by rw [VTape.payload_length])
 obtain ⟨table,ranks⟩:=DpBoot.split_data (b:=0xfffd48) rest (by rw [scriptTable_length]) (by rw [scriptTable_length])
 have blank:Vdp.Blank u:=by
   intro a ha hb
   rw [keep _ (by right;rw [W,bv_ofNat_toNat_of_lt (by omega)];omega)]
   apply hzero
   · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
   · rw [W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega
 have udesc:DataAt VTape.payload 0xfffce0 u:=
   Vdp.keep_data desc (fun x lo _=>keep x (.inr (by omega))) (by rw [VTape.payload_length];decide)
 have uranks:DataAt RankBoot.vsgCompact 0xfffd48 u:=
   Vdp.keep_data ranks (fun x lo _=>keep x (.inr (by omega))) (by rw [RankBoot.vsgCompact_len];decide)
 have tz:∀ k:Word,0xff3c90≤ k.toNat→ k.toNat < 0xff4a40→ u.getMem k=0#64:=by
   intro k lo hi
   rw [keep k (.inr (by omega))]
   exact hzero k (by omega) (by unfold diskBase;omega)
 obtain ⟨w,uw,wp,w9,tabs,decoded⟩:=FoldGen.vf_fold_run u rfl hu2 udesc tz
 have fresh:Vdp.Blank w:=by
   intro q hq hlt
   have qnat:(W q).toNat=q:=bv_ofNat_toNat_of_lt (by omega)
   exact (decoded (W q) (.inl (by rw [qnat];omega))).trans (blank q hq hlt)
 have packed:DataAt RankBoot.vsgCompact 0xfffd48 w:=by
   apply Vdp.keep_data uranks _ (by rw [RankBoot.vsgCompact_len];decide)
   intro x lo _
   exact decoded x (.inr (by omega))
 have load:DataAt FoldStream.dst 0xff3c90 w:=by
   rw [FoldGen.vf_fold_dst]
   exact tabs
 obtain ⟨t,ht,hentry,hra,hsp,data,frame⟩:=
   Vdp.restore (Vdp.schedule vdp_at handoff_at prepB_at holeA_at holeB_at) (s:=w) wp w9 fresh load packed
 have hs:MemEqOutside [(0xfe05f0,0x1000000)] u t:=by
   intro a ha
   have before:t.getMem a=w.getMem a:=frame a ha
   simp at ha
   exact before.trans (decoded a (by omega))
 have eq (a : Word) (h : a.toNat < 0xfe05f0) (h' : a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat) : t.getMem a = s.getMem a :=
   (hs a (by simp [h])).trans (keep a h')
 refine ⟨t,Steps.of_eq ((((he.trans he1).trans he2).trans he3).trans (uw.trans ht)) (by decide) (by decide),
   hentry,hra,hsp,
   ⟨(eq _ (by decide) (by decide)).trans hpk.1,(eq _ (by decide) (by decide)).trans hpk.2⟩,?_,?_,?_,?_,?_⟩
 · intro i hi
   have l:(qB6 (48+8*i)).toNat < 0xfe05f0:=by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
   exact (eq _ l (by rw [bv_ofNat_toNat_of_lt (by omega)];omega)).trans (hmsg i hi)
 · have hall:MemEqOutside [(0xfc0,0x1000),(0xfe05f0,0x1000000)] s t:=by
    intro a ha
    have h1:a.toNat < 0xfc0∨0x1000≤ a.toNat:=ha (0xfc0,0x1000) (by simp)
    have h2:a.toNat < 0xfe05f0∨0x1000000≤ a.toNat:=ha (0xfe05f0,0x1000000) (by simp)
    have hb:a.toNat < 2^64:=a.isLt
    rcases h2 with h2 | h2
    · exact eq a h2 h1
    · exact (hs a (by simp;omega)).trans (keep a h1)
   exact (vdp_keep_sig hall (by simp) (by simp)).trans hsig
 · unfold RodataAt ShrincsGolfCandidate.S2769.Machine.Survive.RodataAt
   rw [DpBoot.original]
   exact data
 · intro j hj
   have hj8:j < 8:=by rw [scriptTable_length] at hj;omega
   rw [hs _ (by simp;omega),hum,copied j hj8]
   exact table j hj
 · intro a lo hi out
   exact (eq a hi out).trans (hzero a lo (by unfold diskBase;omega))
end Survive
end ShrincsGolfCandidate.S2769.Machine.V21
