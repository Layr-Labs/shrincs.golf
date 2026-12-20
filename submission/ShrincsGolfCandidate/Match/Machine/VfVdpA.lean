-- Modified 2026-12-20: graft RKursatV 9,156 B verifier from accepted submission 979dcf0d (commit 21b6e26) onto graft-pr1048-kg.
-- Shadowed verifier DP routines and calls (0x2cb8 layout) from 979dcf0d (21b6e26).
import ShrincsGolfCandidate.Match.Machine.VdpBulk
import ShrincsGolfCandidate.Match.Machine.VdpCalls
import ShrincsGolfCandidate.Match.Machine.VfImg
local notation "qMS" => RiscvZkvm.Rv64.MachineState
namespace ShrincsGolfCandidate.S2769.Machine.V21.Vdp
open ShrincsGolfCandidate.S2769.Machine.Vdp
open ShrincsGolfCandidate.S2769.Machine.Survive
section S_VdpRoutines
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
shrincs_block rowABlock:=symRun {} rowACode 0x2cb8#64 6
shrincs_block clampBlock:=symRun {} clampCode 0x2ccc#64 2
shrincs_block rowBBlock:=symRun {} rowBCode 0x2cd0#64 5
shrincs_block takeRowBlock:=symRun {} takeRowCode 0x2d40#64 2
shrincs_block copyExitBlock:=symRun {} copyExitCode 0x2d5c#64 2
structure Engine (im:Image):Prop where
 rowA:CodeAt im 0x2cb8 rowACode
 clamp:CodeAt im 0x2ccc clampCode
 rowB:CodeAt im 0x2cd0 rowBCode
 scan:CodeAt im 0x2ce0 quadLoop
 take:CodeAt im 0x2d40 takeRowCode
 copy:CodeAt im 0x2d44 moveCode
 done : CodeAt im 0x2d5c copyExitCode
variable {im:Image}
theorem engine (hc:CodeAt im 0x2cb8 runtimeCode):Engine im:=
 ⟨CodeAt.sub hc 0 5 (by decide),CodeAt.sub hc 5 1 (by decide),
  CodeAt.sub hc 6 4 (by decide),
  CodeAt.sub hc 10 24 (by decide),CodeAt.sub hc 34 1 (by decide),
  CodeAt.sub hc 35 6 (by decide),CodeAt.sub hc 41 1 (by decide)⟩
private theorem shl4 {m:Nat} (hm:m≤444):W m <<< ((4#64).toNat%64)=W (16*m):=by
 apply BitVec.eq_of_toNat_eq
 simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
 rw [Nat.mod_eq_of_lt (show m<2^64 by omega)]
 show m*2^4%2^64=16*m%2^64
 rw [Nat.mul_comm]
theorem row_setup (hc:Engine im) {s:qMS} {k m:Nat}
   (hp:s.pc=0x2cb8) (ha:s.getReg .x11=W (scratch k)) (hn:s.getReg .x10=W m)
   (hm:m≤444) :
   ∃ u,Steps im s (setupCost m) (setupCost m) u∧u.pc=0x2ce0∧
    u.getReg .x11=W (scratch (k+1))∧u.getReg .x8=W (scratch k)∧
    u.getReg .x13=W (scratch (k+1))∧u.getReg .x14=W (scratch (k+1)+min (16*m) 3520)∧
    u.getReg .x15=0#64∧
    RegsPreserved setupUsed s u∧(∀ q,u.getMem q=s.getMem q):=by
 have sa:=symRun_sound rowABlock hc.rowA s hp trivial
 let a:=rowABlock.res.toState s
 have a14:a.getReg .x14=W (16*m):=by
   change s.getReg .x10 <<< ((4#64).toNat%64)=_
   rw [hn,shl4 hm]
 have apr:RegsPreserved setupUsed s a:=SymState.regsPreserved rfl s _
 have cnd:(W (16*m)).ult 3520#64=decide (16*m<3520):=by
   simp only [BitVec.ult,W,BitVec.toNat_ofNat]
   rw [Nat.mod_eq_of_lt (by omega)]
 have fin:∀ b:qMS,b.pc=0x2cd0→ b.getReg .x14=W (min (16*m) 3520)→
    b.getReg .x11=W (scratch k)→ b.getReg .x13=4096#64→ b.getReg .x8=W (scratch k)→
    RegsPreserved setupUsed s b→(∀ q,b.getMem q=s.getMem q)→
    ∃ u,Steps im b 4 4 u∧u.pc=0x2ce0∧
     u.getReg .x11=W (scratch (k+1))∧u.getReg .x8=W (scratch k)∧
     u.getReg .x13=W (scratch (k+1))∧u.getReg .x14=W (scratch (k+1)+min (16*m) 3520)∧
     u.getReg .x15=0#64∧RegsPreserved setupUsed s u∧(∀ q,u.getMem q=s.getMem q):=by
   intro b bp b14 b11 b13 b8 bpr bm
   have sb:=symRun_sound rowBBlock hc.rowB b bp trivial
   have e13:b.getReg .x11+b.getReg .x13=W (scratch (k+1)):=by
    rw [b11,b13];exact next_scratch k
   refine ⟨_,sb,rfl,e13,b8,e13,?_,rfl,
    bpr.trans (SymState.regsPreserved rfl b _) (fun _ h=>h) (fun _ h=>h),fun q=>bm q⟩
   change (b.getReg .x11+b.getReg .x13)+b.getReg .x14=_
   rw [e13,b14,W,W,W,bv_ofNat_add]
 by_cases c:16*m<3520
 · have ap:a.pc=0x2cd0:=by
    simp only [a,Result.toState_pc,rowABlock.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [hn,shl4 hm,cnd,c,decide_true,if_true] <;> rfl
   obtain ⟨u,au,up,u11,u8,u13,u14,u15,upr,um⟩:=fin a ap
    (by rw [a14,min_eq_left (by omega)]) ((show a.getReg .x11=s.getReg .x11 from rfl).trans ha) rfl
    (by change s.getReg .x11=_;exact ha) apr (fun _=>rfl)
   refine ⟨u,Steps.of_eq (sa.trans au) ?_ ?_,up,u11,u8,u13,u14,u15,upr,um⟩
   · unfold setupCost;rw [if_pos c];rfl
   · unfold setupCost;rw [if_pos c];rfl
 · have ap:a.pc=0x2ccc:=by
    simp only [a,Result.toState_pc,rowABlock.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [hn,shl4 hm,cnd,c,decide_false,Bool.false_eq_true,if_false] <;> rfl
   have sc:=symRun_sound clampBlock hc.clamp a ap trivial
   let b:=clampBlock.res.toState a
   obtain ⟨u,bu,up,u11,u8,u13,u14,u15,upr,um⟩:=fin b rfl
    (by rw [min_eq_right (by omega)];rfl) ((show a.getReg .x11=s.getReg .x11 from rfl).trans ha) rfl
    (by change s.getReg .x11=_;exact ha)
    (apr.trans (SymState.regsPreserved rfl a _) (fun _ h=>h) (fun _ h=>h)) (fun _=>rfl)
   refine ⟨u,Steps.of_eq ((sa.trans sc).trans bu) ?_ ?_,up,u11,u8,u13,u14,u15,upr,um⟩
   · unfold setupCost;rw [if_neg c];rfl
   · unfold setupCost;rw [if_neg c];rfl
theorem evaluate (hc:Engine im) {s:qMS} {w p k:Nat}
   (hp:s.pc=0x2cb8) (ha:s.getReg .x11=W (scratch k))
   (hb:s.getReg .x12=W (scratch k - 8*widthAt w p k))
   (hn:s.getReg .x10=W (dpSpan w p (k+1)))
   (h:CellRow s w p k) (pad:Pad s) (hw:1<w) (lim:w≤54) (hk:k<11)
   (stale:∀ i,4*turns (dpSpan w p (k+1))≤ i→ i<444→
    s.getMem (W (scratch (k+1)+8*i))=0#64) :
   ∃ t,Steps im s (evalCost (dpSpan w p (k+1))) (evalCost (dpSpan w p (k+1))) t∧
    t.pc=0x2d40∧t.getReg .x11=W (scratch (k+1))∧RegsPreserved rowUsed s t∧
    CellRow t w p (k+1)∧MemEqOutside [(scratch (k+1),scratch (k+1)+3552)] s t:=by
 obtain ⟨n1,n2⟩:=spanBounds w p (k+1)
 obtain ⟨u,su,up,u11,u8,u13,u14,u15,upr,um⟩:=row_setup hc hp ha hn n2
 have ur:QuadRegs u (scratch k) (scratch k - 8*widthAt w p k) (scratch (k+1))
    (scratch (k+1)+min (16*dpSpan w p (k+1)) 3520) 0:=
   ⟨u8,(upr .x12 (by decide)).trans hb,u13,u14,u15⟩
 have hu:CellRow u w p k:=fun i hi=>(um _).trans (h i hi)
 have pu:Pad u:=fun k hk j h1 h2=>(um _).trans (pad k hk j h1 h2)
 have tn:=turns_le (dpSpan w p (k+1))
 have t1:32*turns (dpSpan w p (k+1))≤ min (16*dpSpan w p (k+1)) 3520+32∧
    min (16*dpSpan w p (k+1)) 3520<32*turns (dpSpan w p (k+1)):=by
   unfold turns;omega
 obtain ⟨v,uv,vp,vr,vw,vm⟩:=build_row (n:=turns (dpSpan w p (k+1))) hc.scan up tn.1 tn.2 ur
   (by omega) (by omega) hu pu hw lim hk
   (fun i h1 h2=>(um _).trans (stale i h1 h2)) (cells_zero hw p (k+1))
 refine ⟨v,Steps.of_eq (su.trans uv) (by unfold evalCost;rfl) (by unfold evalCost;rfl),
   by rw [vp];rfl,(vr .x11 (by decide)).trans u11,
   upr.trans vr (by decide) (by decide),vw,
   fun q hq=>(vm q hq).trans (um q)⟩
theorem emit (hc:Engine im) {s:qMS} {w p k d:Nat}
   (hp:s.pc=0x2d40) (ha:s.getReg .x11=W (scratch k))
   (hd:s.getReg .x9=W d) (hn:s.getReg .x10=W (dpSpan w p k))
   (h:CellRow s w p k) (hw:1<w) (hk:k≤11)
   (ad:d%8=0) (dl:0xff4a40≤ d) (du:d+8*dpSpan w p k≤0xffcf70) :
   ∃ t,Steps im s (emitCost (dpSpan w p k)) (emitCost (dpSpan w p k)) t∧
    t.pc=(s.getReg .x1&&&~~~1#64)∧t.getReg .x11=W (scratch k)∧
    t.getReg .x9=W (d+8*dpSpan w p k)∧RegsPreserved moveUsed s t∧
    DataAt (segment w p k) d t∧MemEqOutside [(d,d+8*dpSpan w p k)] s t:=by
 have load:=symRun_sound takeRowBlock hc.take s hp trivial
 let u:=takeRowBlock.res.toState s
 have upr:RegsPreserved moveUsed s u:=SymState.regsPreserved rfl s _
 obtain ⟨hn1,hn2⟩:=spanBounds w p k
 obtain ⟨v,uv,vp,vr,v9,vw,vm⟩:=move_run hc.copy (dpSpan w p k) (s:=u) (a:=scratch k) (d:=d)
   (by rw [if_neg (by omega)];rfl) ⟨(show u.getReg .x8=s.getReg .x11 from rfl).trans ha,hd,hn⟩
   (by unfold scratch;omega) ad (by unfold scratch MEMORY_BYTES;omega) (by unfold MEMORY_BYTES;omega)
   (by unfold Apart scratch;omega)
 have done:=symRun_sound copyExitBlock hc.done v (by rw [vp];rfl) trivial
 have dpr:RegsPreserved moveUsed v (copyExitBlock.res.toState v):=
   SymState.regsPreserved rfl v _
 have run:=(load.trans uv).trans done
 have n1:takeRowBlock.res.steps=1:=rfl
 have n2:copyExitBlock.res.steps=1:=rfl
 have c1:takeRowBlock.res.cycles=1:=rfl
 have c2:copyExitBlock.res.cycles=1:=rfl
 rw [n1,n2,c1,c2] at run
 refine ⟨_,Steps.of_eq run (by unfold emitCost;omega) (by unfold emitCost;omega),?_,
   (dpr .x11 (by decide)).trans ((vr .x11 (by decide)).trans ha),v9,
   (upr.trans vr (fun _ h=>h) (fun _ h=>h)).trans dpr (fun _ h=>h) (fun _ h=>h),
   ?_,fun q hq=>vm q hq⟩
 · change v.getReg .x1&&&~~~1#64=_
   rw [vr .x1 (by decide)];rfl
 · exact emit_segment hw (fun i hi=>(vw i hi).trans (h i (by omega)))
end S_VdpRoutines
section S_VdpCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
 segment emit_segment spanBounds segment_length last)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {im:Image} {a:Word} {code:List (BitVec 32)}
def Call (code:List (BitVec 32)) (a:Word) (i w p k:Nat):=
 ∃ u v z e f g,
   code[3*i]?=some u∧code[3*i+1]?=some v∧code[3*i+2]?=some z∧
   decodeInstruction u=some (.base (.ADDI .x12 .x11 e))∧
   decodeInstruction v=some (.base (.ADDI .x10 .x0 f))∧
   decodeInstruction z=some (.base (.JAL .x1 g))∧
   signExtend12 e=-W (8*widthAt w p k)∧signExtend12 f=W (dpSpan w p (k+1))∧
   addr a (3*i+2)+signExtend21 g=0x2cb8∧
   ((addr a (3*i+2)+4#64)&&&~~~1#64)=addr a (3*(i+1))
def Stale (w p j:Nat) (s:MachineState):=
 ∀ i,4*turns (dpSpan w p j)≤ i→ i<444→ s.getMem (W (scratch j+8*i))=0#64
theorem stale_keep {s u:qMS} {w p lo n d z j:Nat}
   (f:MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+z)] s u)
   (h:Stale w p j s) (hj:lo+n<j) (hr:j≤11) (hd:0xff4a40≤ d):Stale w p j u:=by
 intro i h1 h2
 have:=f (W (scratch j+8*i))
 rw [this]
 · exact h i h1 h2
 · rw [List.forall_mem_cons]
   simp only [List.forall_mem_cons,W,bv_ofNat_toNat_of_lt (n:=scratch j+8*i) (by unfold scratch;omega)]
   exact ⟨Or.inr (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩
theorem stale_of {s : qMS} {w p w' p' j : Nat} (h : CellRow s w' p' j) (hw : 1 < w')
   (hd : dpDegree w' p' j < 4*turns (dpSpan w p j) ∨ 444 ≤ 4*turns (dpSpan w p j)) :
   Stale w p j s:=by
 intro i h1 h2
 rw [h i h2]
 rcases hd with hd | hd
 · rw [count_beyond hw p' j i (by omega)]
 · omega
theorem launch {s:qMS} {i w p k:Nat} (hc:CodeAt im a code)
   (c:Call code a i w p k) (hp:s.pc=addr a (3*i))
   (r:s.getReg .x11=W (scratch k)) (hw:w≤54) (hk:k<11) :
   ∃ t,Steps im s 3 3 t∧t.pc=0x2cb8∧
    (t.getReg .x1&&&~~~1#64)=addr a (3*(i+1))∧
    t.getReg .x9=s.getReg .x9∧t.getReg .x10=W (dpSpan w p (k+1))∧
    t.getReg .x11=W (scratch k)∧
    t.getReg .x12=W (scratch k - 8*widthAt w p k)∧∀ q,t.getMem q=s.getMem q:=by
 obtain ⟨u,v,z,e,f,g,h0,h1,h2,d0,d1,d2,se,sf,sg,back⟩:=c
 let b:=(s.setReg .x12 (s.getReg .x11+signExtend12 e)).setPC (addr a (3*i+1))
 have sb:Steps im s 1 1 b:=by
   refine Steps.step ((CodeAt.fetch_at hc (3*i) u h0 s hp).trans d0) ?_ (Steps.refl _)
   unfold b
   rw [← addr_succ,← hp]
   rfl
 let l:=(b.setReg .x10 (b.getReg .x0+signExtend12 f)).setPC (addr a (3*i+2))
 have bl:Steps im b 1 1 l:=by
   refine Steps.step ((CodeAt.fetch_at hc (3*i+1) v h1 b rfl).trans d1) ?_ (Steps.refl _)
   unfold l
   rw [show addr a (3*i+2)=b.pc+4#64 from (addr_succ a (3*i+1)).symm]
   rfl
 have lt:=Steps.of_jal_ra ((CodeAt.fetch_at hc (3*i+2) z h2 l rfl).trans d2)
 refine ⟨_,(sb.trans bl).trans lt,sg,back,rfl,?_,r,?_,fun _=>rfl⟩
 · change 0#64+signExtend12 f=_
   rw [BitVec.zero_add,sf]
 · change s.getReg .x11+signExtend12 e=_
   rw [r,se,← BitVec.sub_eq_add_neg]
   have lim:widthAt w p k≤54:=by unfold widthAt;split <;> omega
   exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
theorem one_row (he:Engine im) {s:qMS} {i w p k d:Nat}
   (hc:CodeAt im a code) (c:Call code a i w p k) (hp:s.pc=addr a (3*i))
   (r:s.getReg .x11=W (scratch k)) (q:s.getReg .x9=W d)
   (h:CellRow s w p k) (pad:Pad s) (hw:1<w) (lim:w≤54) (hk:k<11)
   (ad:d%8=0) (dl:0xff4a40≤ d) (du:d+8*dpSpan w p (k+1)≤0xffcf70)
   (z:Stale w p (k+1) s) :
   ∃ t,Steps im s (runCost w p k) (runCost w p k) t∧
    t.pc=addr a (3*(i+1))∧t.getReg .x11=W (scratch (k+1))∧
    t.getReg .x9=W (d+8*dpSpan w p (k+1))∧
    CellRow t w p (k+1)∧Pad t∧DataAt (segment w p (k+1)) d t∧
    MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t:=by
 obtain ⟨b,sb,bp,ret,b9,b10,b11,b12,bm⟩:=launch hc c hp r lim hk
 have bv:CellRow b w p k:=fun i hi=>(bm _).trans (h i hi)
 have bp' : Pad b := fun k hk i hi hj => (bm _).trans (pad k hk i hi hj)
 obtain ⟨u,bu,up,u11,ur,uh,um⟩ := evaluate he bp b11 b12 b10 bv bp' hw lim hk
   (fun i h1 h2=>(bm _).trans (z i h1 h2))
 obtain ⟨t,ut,tp,t11,t9,_,td,tm⟩:=
   emit he up u11 ((ur .x9 (by decide)).trans (b9.trans q)) ((ur .x10 (by decide)).trans b10) uh hw hk
    ad dl du
 rw [ur .x1 (by decide),ret] at tp
 unfold runCost
 refine ⟨t,(sb.trans bu).trans ut,tp,t11,t9,?_,?_,td,?_⟩
 · intro i hi
   rw [read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
   exact uh i hi
 · intro j hj i hi hi'
   rw [read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
   exact pad_write bp' um j hj i hi hi'
 · intro v hv
   simp only [List.forall_mem_cons] at hv
   exact (tm v (by simpa using hv.2)).trans ((um v (by simpa using hv.1)).trans (bm v))
private theorem extend_frame {s u t:qMS} {lo n d len z:Nat}
   (f:MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+len)] s u)
   (g:MemEqOutside [(scratch (lo+n+1),scratch (lo+n+1)+3552),(d+len,d+len+z)] u t) :
   MemEqOutside [(scratch (lo+1),scratch (lo+n+1)+3552),(d,d+(len+z))] s t:=by
 intro x hx
 simp at hx
 have a:scratch (lo+1)≤ scratch (lo+n+1):=by unfold scratch;omega
 have b:scratch (lo+n)+3552≤ scratch (lo+n+1)+3552:=by unfold scratch;omega
 refine (g x ?_).trans (f x ?_)
 · simp only [List.forall_mem_cons]
   refine ⟨hx.1.imp_left (fun h=>lt_of_lt_of_le h a),?_,by simp⟩
   rw [Nat.add_assoc]
   exact hx.2.imp_left (fun h=>lt_of_lt_of_le h (Nat.le_add_right ..))
 · simp only [List.forall_mem_cons]
   refine ⟨hx.1.imp_right (fun h=>le_trans b h),?_,by simp⟩
   exact hx.2.imp_right (fun h=>le_trans (Nat.add_le_add_left (Nat.le_add_right ..) d) h)
private theorem older {u t:qMS} {j r d z w p:Nat}
   (f:MemEqOutside [(scratch r,scratch r+3552),(d,d+z)] u t)
   (h:CellRow u w p j) (hj:j<r) (hr:r≤11) (hd:0xff4a40≤ d) :
   CellRow t w p j:=by
 intro i hi
 have:=f (W (scratch j+8*i))
 rw [this]
 · exact h i hi
 · rw [List.forall_mem_cons]
   simp only [List.forall_mem_cons,W,bv_ofNat_toNat_of_lt (n:=scratch j+8*i) (by unfold scratch;omega)]
   exact ⟨Or.inl (by unfold scratch;omega),Or.inl (by unfold scratch;omega),by simp⟩
theorem rows (he:Engine im) (hc:CodeAt im a code) {w p lo d:Nat}
   (n:Nat) {s:qMS} (calls:∀ i<n,Call code a i w p (lo+i))
   (hp:s.pc=a) (r:s.getReg .x11=W (scratch lo)) (q:s.getReg .x9=W d)
   (h:CellRow s w p lo) (pad:Pad s) (hw:1<w) (lim:w≤54)
   (hk:lo+n≤11) (ad:d%8=0) (dl:0xff4a40≤ d)
   (du:d+(chunks w p lo n).length≤0xffcf70) (fresh:∀ j,lo<j→ j≤ lo+n→ Stale w p j s) :
   ∃ t,Steps im s (groupCost w p lo n) (groupCost w p lo n) t∧
    t.pc=addr a (3*n)∧t.getReg .x11=W (scratch (lo+n))∧
    t.getReg .x9=W (d+(chunks w p lo n).length)∧
    (∀ j,lo≤ j→ j≤ lo+n→ CellRow t w p j)∧Pad t∧DataAt (chunks w p lo n) d t∧
    MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,d+(chunks w p lo n).length)] s t:=by
 induction n with
 | zero =>
   refine ⟨s,Steps.refl _,?_,r,q,?_,pad,?_,fun _ _=>rfl⟩
   · change s.pc=a+0#64
     rw [hp,BitVec.add_zero]
   · intro j hj hj'
     rwa [show j=lo by omega]
   · intro i hi;change 8*i<0 at hi;omega
 | succ n ih =>
   rw [chunks,List.length_append,segment_length hw] at du
   have al:(chunks w p lo n).length%8=0:=by have:=chunks_size w p lo n;omega
   obtain ⟨u,su,up,ur,uq,uh,uz,ut,um⟩:=
    ih (fun i hi=>calls i (by omega)) (by omega) (by omega) (fun j h1 h2=>fresh j h1 (by omega))
   obtain ⟨t,step,tp,tr,tq,th,tz,td,tm⟩:=
    one_row he hc (calls n (by omega)) up ur uq (uh _ (by omega) le_rfl) uz hw lim (by omega)
     (by omega) (by omega) (by omega) (stale_keep um (fresh _ (by omega) (by omega)) (by omega) (by omega) dl)
   have before:DataAt (chunks w p lo n) d t:=by
    apply keep_data ut _ (by unfold MEMORY_BYTES;omega)
    intro x hx hx'
    apply tm
    simp [scratch]
    omega
   have b:=joinData before td rfl al
   refine ⟨t,su.trans step,tp,tr,?_,?_,tz,b,?_⟩
   · rw [chunks,List.length_append,segment_length hw,← Nat.add_assoc]
     exact tq
   · intro j hj hj'
     by_cases e:j=lo+n+1
     · rwa [e]
     · exact older tm (uh j hj (by omega)) (by omega) (by omega) (by omega)
   · rw [chunks,List.length_append,segment_length hw]
     exact extend_frame um tm
private theorem bv_ne {x y:Nat} (hx:x<2^64) (hy:y<2^64) :
   W x=W y↔x=y:=by
 constructor
 · intro e
   have:=congrArg BitVec.toNat e
   rwa [W,W,bv_ofNat_toNat_of_lt hx,bv_ofNat_toNat_of_lt hy] at this
 · intro e
   rw [e]
theorem loop_row (he:Engine im) {c0 c1 c2:BitVec 32} {e f:BitVec 12} {g:BitVec 21} {wd:Nat}
   (hc:CodeAt im a (c0 :: c1 :: c2 :: stepCode))
   (d0:decodeInstruction c0=some (.base (.ADDI .x12 .x11 e)))
   (d1:decodeInstruction c1=some (.base (.ADDI .x10 .x22 f)))
   (d2:decodeInstruction c2=some (.base (.JAL .x1 g)))
   (se:signExtend12 e=-W (8*wd)) (sf:signExtend12 f=0#64)
   (sg:addr a 2+signExtend21 g=0x2cb8)
   (back:((addr a 2+4#64)&&&~~~1#64)=addr a 3)
   {s:qMS} {w p k d v c L:Nat}
   (hp:s.pc=addr a 0) (r:s.getReg .x11=W (scratch k)) (q:s.getReg .x9=W d)
   (hn:s.getReg .x22=W (dpSpan w p (k+1))) (h6:s.getReg .x23=W v)
   (h7:s.getReg .x24=W c) (h5:s.getReg .x25=W L) (hwd:widthAt w p k=wd)
   (h:CellRow s w p k) (pad:Pad s) (hw:1<w) (lim:w≤54) (hk:k<11)
   (ad:d%8=0) (dl:0xff4a40≤ d) (dh:d+8*dpSpan w p (k+1)≤0xffcf70)
   (vc:v≤ c) (cb:c≤2^32) (Lb:L<2^32) (z:Stale w p (k+1) s) :
   ∃ t,Steps im s (loopCost w p k) (loopCost w p k) t∧
    t.pc=(if dpSpan w p (k+1)+v=L then addr a 6 else addr a 0)∧
    t.getReg .x11=W (scratch (k+1))∧t.getReg .x9=W (d+8*dpSpan w p (k+1))∧
    t.getReg .x22=W (dpSpan w p (k+1)+v)∧t.getReg .x23=W (c - v)∧
    t.getReg .x24=W c∧t.getReg .x25=W L∧
    CellRow t w p (k+1)∧Pad t∧DataAt (segment w p (k+1)) d t∧
    MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t:=by
 obtain ⟨sp1,sp2⟩:=spanBounds w p (k+1)
 have wdl:wd≤54:=by rw [← hwd];unfold widthAt;split <;> omega
 let b:=(s.setReg .x12 (s.getReg .x11+signExtend12 e)).setPC (addr a 1)
 have sb:Steps im s 1 1 b:=by
   refine Steps.step ((CodeAt.fetch_at hc 0 c0 rfl s hp).trans d0) ?_ (Steps.refl _)
   unfold b
   rw [← addr_succ,← hp]
   rfl
 let l:=(b.setReg .x10 (b.getReg .x22+signExtend12 f)).setPC (addr a 2)
 have bl:Steps im b 1 1 l:=by
   refine Steps.step ((CodeAt.fetch_at hc 1 c1 rfl b rfl).trans d1) ?_ (Steps.refl _)
   unfold l
   rw [show addr a 2=b.pc+4#64 from (addr_succ a 1).symm]
   rfl
 have lj:=Steps.of_jal_ra ((CodeAt.fetch_at hc 2 c2 rfl l rfl).trans d2)
 let j:=(l.setReg .x1 (l.pc+4#64)).setPC (l.pc+signExtend21 g)
 have jp:j.pc=0x2cb8:=sg
 have j12:j.getReg .x12=W (scratch k - 8*widthAt w p k):=by
   change s.getReg .x11+signExtend12 e=_
   rw [r,se,hwd,← BitVec.sub_eq_add_neg]
   exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
 have j10:j.getReg .x10=W (dpSpan w p (k+1)):=by
   change s.getReg .x22+signExtend12 f=_
   rw [hn,sf,BitVec.add_zero]
 obtain ⟨m,jm,mp,m11,mr,mh,mm⟩:=evaluate he jp r j12 j10 h pad hw lim hk z
 have m1:m.getReg .x1=j.getReg .x1:=mr .x1 (by decide)
 have m9:m.getReg .x9=j.getReg .x9:=mr .x9 (by decide)
 have m10:m.getReg .x10=W (dpSpan w p (k+1)):=(mr .x10 (by decide)).trans j10
 obtain ⟨t,mt,tp,t11,t9,tr,td,tm⟩:=
   emit he mp m11 (m9.trans q) m10 mh hw hk ad dl dh
 have tp' : t.pc = a + 12#64 := by
   rw [tp,m1]
   exact back
 have sc:CodeAt im (a+12#64) stepCode:=CodeAt.sub hc 3 3 (by simp [stepCode])
 have run := symRun_reloc stepBlock step_indep sc t tp' trivial
 let x:=stepBlock.res.st.toState t (stepBlock.res.pc.eval t+((a+12#64) - 0x1000#64))
 have t22:t.getReg .x22=W (dpSpan w p (k+1)):=
   (tr .x22 (by decide)).trans ((mr .x22 (by decide)).trans hn)
 have t23:t.getReg .x23=W v:=(tr .x23 (by decide)).trans ((mr .x23 (by decide)).trans h6)
 have t24:t.getReg .x24=W c:=(tr .x24 (by decide)).trans ((mr .x24 (by decide)).trans h7)
 have t25:t.getReg .x25=W L:=(tr .x25 (by decide)).trans ((mr .x25 (by decide)).trans h5)
 have sum:t.getReg .x22+t.getReg .x23=W (dpSpan w p (k+1)+v):=by
   rw [t22,t23,W,W,W,bv_ofNat_add]
 have x22:x.getReg .x22=W (dpSpan w p (k+1)+v):=by
   change t.getReg .x22+t.getReg .x23=_
   exact sum
 have x23:x.getReg .x23=W (c - v):=by
   change t.getReg .x24 - t.getReg .x23=_
   rw [t24,t23]
   exact bv_ofNat_sub vc (by omega)
 have xp:x.pc=(if dpSpan w p (k+1)+v=L then addr a 6 else addr a 0):=by
   have hz:W (dpSpan w p (k+1)+v)=W L↔dpSpan w p (k+1)+v=L:=bv_ne (by omega) (by omega)
   dsimp only [x,SymState.toState_pc]
   simp only [stepBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,sum,t25,hz]
   split_ifs
   · show _=a+24#64
     exact bv_reloc_off a 12#64 0x100c#64 24#64 rfl
   · show _=a+0#64
     exact bv_reloc_off a 12#64 0xff4#64 0#64 rfl
 have xm:∀ q,x.getMem q=t.getMem q:=fun _=>rfl
 have n3:stepBlock.res.steps=3:=rfl
 have c3:stepBlock.res.cycles=3:=rfl
 rw [n3,c3] at run
 have all:=((((sb.trans bl).trans lj).trans jm).trans mt).trans run
 have lpad:Pad j:=pad
 refine ⟨x,Steps.of_eq all (by unfold loopCost runCost;omega) (by unfold loopCost runCost;omega),
   xp,t11,t9,x22,x23,t24,t25,?_,?_,td,?_⟩
 · intro i hi
   rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
   exact mh i hi
 · intro j hj i hi hi'
   rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
   exact pad_write lpad mm j hj i hi hi'
 · intro v hv
   simp only [List.forall_mem_cons] at hv
   rw [xm]
   exact (tm v (by simpa using hv.2)).trans (mm v (by simpa using hv.1))
theorem join_groups {w p lo m n d:Nat} {s u t:qMS}
   (f:RowGrp w p lo m d s u) (g:RowGrp w p (lo+m) n (d+(chunks w p lo m).length) u t)
   (hk:lo+m+n≤11) (dl:0xff4a40≤ d)
   (du:d+(chunks w p lo (m+n)).length≤0xffcf70):RowGrp w p lo (m+n) d s t:=by
 obtain ⟨u9,uc,_,ud,um⟩:=f
 obtain ⟨t9,tc,tz,td,tm⟩:=g
 have a1:scratch (lo+1)≤ scratch (lo+m+1):=scratch_mono (by omega)
 have a2:scratch (lo+m)+3552≤ scratch (lo+(m+n))+3552:=
   Nat.add_le_add_right (scratch_mono (by omega)) _
 have e:=chunks_append w p lo m n
 have le:=congrArg List.length e
 rw [List.length_append] at le
 refine ⟨?_,?_,tz,?_,?_⟩
 · rw [t9,le,Nat.add_assoc]
 · intro j lj hj
   by_cases c:lo+m≤ j
   · exact tc j c (by omega)
   · intro i hi
     have x:(W (scratch j+8*i)).toNat=scratch j+8*i:=
      bv_ofNat_toNat_of_lt (by unfold scratch;omega)
     rw [tm _ (by simp only [List.forall_mem_cons,x];exact
      ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
     exact uc j lj (by omega) i hi
 · rw [e]
   refine joinData ?_ td rfl (chunks_len8 w p lo m)
   rw [le] at du
   apply keep_data ud _ (by unfold MEMORY_BYTES;omega)
   intro x hx hx'
   exact tm x (by simp only [List.forall_mem_cons];exact
    ⟨.inr (by unfold scratch;omega),.inl hx',by simp⟩)
 · intro x hx
   rw [le] at hx
   simp only [List.forall_mem_cons] at hx
   refine (tm x ?_).trans (um x ?_)
   · simp only [List.forall_mem_cons]
     refine ⟨?_,?_,by simp⟩
     · rcases hx.1 with h | h
       · exact .inl (lt_of_lt_of_le h a1)
       · exact .inr (by rw [show lo+m+n=lo+(m+n) by omega];exact h)
     · rcases hx.2.1 with h | h
       · exact .inl (by omega)
       · exact .inr (by omega)
   · simp only [List.forall_mem_cons]
     refine ⟨?_,?_,by simp⟩
     · rcases hx.1 with h | h
       · exact .inl h
       · exact .inr (le_trans a2 h)
     · rcases hx.2.1 with h | h
       · exact .inl h
       · exact .inr (by omega)
theorem rows_grp (he:Engine im) (hc:CodeAt im a code) {w p lo d:Nat}
   (n:Nat) {s:qMS} (calls:∀ i<n,Call code a i w p (lo+i))
   (hp:s.pc=a) (r:s.getReg .x11=W (scratch lo)) (q:s.getReg .x9=W d)
   (h:CellRow s w p lo) (pad:Pad s) (hw:1<w) (lim:w≤54)
   (hk:lo+n≤11) (ad:d%8=0) (dl:0xff4a40≤ d)
   (du:d+(chunks w p lo n).length≤0xffcf70) (fresh:∀ j,lo<j→ j≤ lo+n→ Stale w p j s) :
   ∃ t,Steps im s (groupCost w p lo n) (groupCost w p lo n) t∧
    t.pc=addr a (3*n)∧RowGrp w p lo n d s t:=by
 obtain ⟨t,st,tp,_,t9,tc,tz,td,tm⟩:=rows he hc n calls hp r q h pad hw lim hk ad dl du fresh
 exact ⟨t,st,tp,t9,tc,tz,td,tm⟩
section loop
variable {c0 c1 c2:BitVec 32} {e f:BitVec 12} {g:BitVec 21} {wd:Nat}
theorem loop_cont (he:Engine im) (hc:CodeAt im a (c0 :: c1 :: c2 :: stepCode))
   (d0:decodeInstruction c0=some (.base (.ADDI .x12 .x11 e)))
   (d1:decodeInstruction c1=some (.base (.ADDI .x10 .x22 f)))
   (d2:decodeInstruction c2=some (.base (.JAL .x1 g)))
   (se:signExtend12 e=-W (8*wd)) (sf:signExtend12 f=0#64)
   (sg:addr a 2+signExtend21 g=0x2cb8)
   (back:((addr a 2+4#64)&&&~~~1#64)=addr a 3)
   {w p lo d v c L:Nat} (n:Nat) {s:qMS}
   (spans:∀ i<n,widthAt w p (lo+i)=wd∧
    dpSpan w p (lo+i+1)+tog v c i=dpSpan w p (lo+i+2)∧dpSpan w p (lo+i+2)≠L)
   (hp:s.pc=addr a 0) (r:s.getReg .x11=W (scratch lo)) (q:s.getReg .x9=W d)
   (hn:s.getReg .x22=W (dpSpan w p (lo+1))) (h6:s.getReg .x23=W v)
   (h7:s.getReg .x24=W c) (h5:s.getReg .x25=W L)
   (h:CellRow s w p lo) (pad:Pad s) (hw:1<w) (lim:w≤54)
   (hk:lo+n<11) (ad:d%8=0) (dl:0xff4a40≤ d)
   (dh:d+(chunks w p lo n).length≤0xffcf70) (vc:v≤ c) (cb:c≤2^32) (Lb:L<2^32)
   (fresh:∀ j,lo<j→ j≤ lo+n→ Stale w p j s) :
   ∃ t,Steps im s (groupCost w p lo n+3*n) (groupCost w p lo n+3*n) t∧
    t.pc=addr a 0∧t.getReg .x11=W (scratch (lo+n))∧
    t.getReg .x22=W (dpSpan w p (lo+n+1))∧t.getReg .x23=W (tog v c n)∧
    t.getReg .x24=W c∧t.getReg .x25=W L∧RowGrp w p lo n d s t:=by
 induction n with
 | zero =>
   refine ⟨s,Steps.refl _,hp,r,hn,h6,h7,h5,q,?_,pad,?_,fun _ _=>rfl⟩
   · intro j hj hj'
     rwa [show j=lo by omega]
   · intro i hi;change 8*i<0 at hi;omega
 | succ n ih =>
   rw [chunks,List.length_append,segment_length hw] at dh
   obtain ⟨sp1,sp2,sp3⟩:=spans n (by omega)
   obtain ⟨u',su,up,ur,un,u6,u7,u5,uq,uh,uz,ut,um⟩ :=
    ih (fun i hi=>spans i (by omega)) (by omega) (by omega) (fun j h1 h2=>fresh j h1 (by omega))
   obtain ⟨t,step,tp,tr,tq,t10,t6,t7,t5,th,tz,td,tm⟩:=
    loop_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u6 u7 u5 sp1
     (uh _ (by omega) le_rfl) uz hw lim (by omega) (by have:=chunks_len8 w p lo n;omega)
     (by omega) (by omega) (tog_le vc n) cb Lb
     (stale_keep um (fresh _ (by omega) (by omega)) (by omega) (by omega) dl)
   rw [if_neg (by rw [sp2];exact sp3)] at tp
   have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
    refine ⟨?_,?_,tz,?_,?_⟩
    · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
    · intro j' hj hj'
      by_cases e : j' = lo+n+1
      · rw [e];exact th
      · rw [show j' = lo+n by omega]
        intro i hi
        have x:(W (scratch (lo+n)+8*i)).toNat=scratch (lo+n)+8*i:=
         bv_ofNat_toNat_of_lt (by unfold scratch;omega)
        rw [tm _ (by simp only [List.forall_mem_cons,x];exact
         ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
        exact uh _ (by omega) le_rfl i hi
    · rw [chunks,chunks,List.nil_append,Nat.add_zero]
      exact td
    · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
      exact tm
   have all:=join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
    (by rw [chunks,List.length_append,segment_length hw];omega)
   have gc:groupCost w p lo (n+1)=groupCost w p lo n+runCost w p (lo+n):=rfl
   refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc];unfold loopCost;omega)
    (by rw [gc];unfold loopCost;omega),tp,tr,?_,?_,t7,t5,all⟩
   · rw [t10,sp2,show lo+(n+1)+1=lo+n+2 by omega]
   · rw [t6,tog_succ vc]
theorem loop_all (he:Engine im) (hc:CodeAt im a (c0 :: c1 :: c2 :: stepCode))
   (d0:decodeInstruction c0=some (.base (.ADDI .x12 .x11 e)))
   (d1:decodeInstruction c1=some (.base (.ADDI .x10 .x22 f)))
   (d2:decodeInstruction c2=some (.base (.JAL .x1 g)))
   (se:signExtend12 e=-W (8*wd)) (sf:signExtend12 f=0#64)
   (sg:addr a 2+signExtend21 g=0x2cb8)
   (back:((addr a 2+4#64)&&&~~~1#64)=addr a 3)
   {w p lo d v c L:Nat} (n:Nat) {s:qMS}
   (spans:∀ i<n,widthAt w p (lo+i)=wd∧
    dpSpan w p (lo+i+1)+tog v c i=dpSpan w p (lo+i+2)∧dpSpan w p (lo+i+2)≠L)
   (last:widthAt w p (lo+n)=wd∧dpSpan w p (lo+n+1)+tog v c n=L)
   (hp:s.pc=addr a 0) (r:s.getReg .x11=W (scratch lo)) (q:s.getReg .x9=W d)
   (hn:s.getReg .x22=W (dpSpan w p (lo+1))) (h6:s.getReg .x23=W v)
   (h7:s.getReg .x24=W c) (h5:s.getReg .x25=W L)
   (h:CellRow s w p lo) (pad:Pad s) (hw:1<w) (lim:w≤54)
   (hk:lo+n<11) (ad:d%8=0) (dl:0xff4a40≤ d)
   (dh:d+(chunks w p lo (n+1)).length≤0xffcf70) (vc:v≤ c) (cb:c≤2^32) (Lb:L<2^32)
   (fresh:∀ j,lo<j→ j≤ lo+(n+1)→ Stale w p j s) :
   ∃ t,Steps im s (groupCost w p lo (n+1)+3*(n+1)) (groupCost w p lo (n+1)+3*(n+1)) t∧
    t.pc=addr a 6∧t.getReg .x11=W (scratch (lo+(n+1)))∧RowGrp w p lo (n+1) d s t:=by
 rw [chunks,List.length_append,segment_length hw] at dh
 obtain ⟨sp1,sp2⟩:=last
 obtain ⟨u',su,up,ur,un,u6,u7,u5,uq,uh,uz,ut,um⟩ :=
   loop_cont he hc d0 d1 d2 se sf sg back n spans hp r q hn h6 h7 h5 h pad hw lim hk ad dl
    (by omega) vc cb Lb (fun j h1 h2=>fresh j h1 (by omega))
 obtain ⟨t,step,tp,tr,tq,t10,t6,t7,t5,th,tz,td,tm⟩:=
   loop_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u6 u7 u5 sp1
    (uh _ (by omega) le_rfl) uz hw lim (by omega) (by have:=chunks_len8 w p lo n;omega)
    (by omega) (by omega) (tog_le vc n) cb Lb
    (stale_keep um (fresh _ (by omega) (by omega)) (by omega) (by omega) dl)
 rw [if_pos sp2] at tp
 have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
   refine ⟨?_,?_,tz,?_,?_⟩
   · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
   · intro j' hj hj'
     by_cases e : j' = lo+n+1
     · rw [e];exact th
     · rw [show j' = lo+n by omega]
       intro i hi
       have x:(W (scratch (lo+n)+8*i)).toNat=scratch (lo+n)+8*i:=
        bv_ofNat_toNat_of_lt (by unfold scratch;omega)
       rw [tm _ (by simp only [List.forall_mem_cons,x];exact
        ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
       exact uh _ (by omega) le_rfl i hi
   · rw [chunks,chunks,List.nil_append,Nat.add_zero]
     exact td
   · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
     exact tm
 have all:=join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
   (by rw [chunks,List.length_append,segment_length hw];omega)
 have gc:groupCost w p lo (n+1)=groupCost w p lo n+runCost w p (lo+n):=rfl
 refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc];unfold loopCost;omega)
   (by rw [gc];unfold loopCost;omega),tp,?_,all⟩
 rw [tr,show lo+(n+1)=lo+n+1 by omega]
end loop
theorem loopK_row (he:Engine im) {c0 c1 c2:BitVec 32} {e f:BitVec 12} {g:BitVec 21} {wd:Nat}
   (hc:CodeAt im a (c0 :: c1 :: c2 :: stepKCode))
   (d0:decodeInstruction c0=some (.base (.ADDI .x12 .x11 e)))
   (d1:decodeInstruction c1=some (.base (.ADDI .x10 .x22 f)))
   (d2:decodeInstruction c2=some (.base (.JAL .x1 g)))
   (se:signExtend12 e=-W (8*wd)) (sf:signExtend12 f=0#64)
   (sg:addr a 2+signExtend21 g=0x2cb8)
   (back:((addr a 2+4#64)&&&~~~1#64)=addr a 3)
   {s:qMS} {w p k d L:Nat}
   (hp:s.pc=addr a 0) (r:s.getReg .x11=W (scratch k)) (q:s.getReg .x9=W d)
   (hn:s.getReg .x22=W (dpSpan w p (k+1))) (h5:s.getReg .x25=W L)
   (hwd:widthAt w p k=wd)
   (h:CellRow s w p k) (pad:Pad s) (hw:1<w) (lim:w≤54) (hk:k<11)
   (ad:d%8=0) (dl:0xff4a40≤ d) (dh:d+8*dpSpan w p (k+1)≤0xffcf70) (Lb:L<2^32)
   (z:Stale w p (k+1) s) :
   ∃ t,Steps im s (loopKCost w p k) (loopKCost w p k) t∧
    t.pc=(if dpSpan w p (k+1)+21=L then addr a 5 else addr a 0)∧
    t.getReg .x11=W (scratch (k+1))∧t.getReg .x9=W (d+8*dpSpan w p (k+1))∧
    t.getReg .x22=W (dpSpan w p (k+1)+21)∧t.getReg .x25=W L∧
    CellRow t w p (k+1)∧Pad t∧DataAt (segment w p (k+1)) d t∧
    MemEqOutside [(scratch (k+1),scratch (k+1)+3552),(d,d+8*dpSpan w p (k+1))] s t:=by
 obtain ⟨sp1,sp2⟩:=spanBounds w p (k+1)
 have wdl:wd≤54:=by rw [← hwd];unfold widthAt;split <;> omega
 let b:=(s.setReg .x12 (s.getReg .x11+signExtend12 e)).setPC (addr a 1)
 have sb:Steps im s 1 1 b:=by
   refine Steps.step ((CodeAt.fetch_at hc 0 c0 rfl s hp).trans d0) ?_ (Steps.refl _)
   unfold b
   rw [← addr_succ,← hp]
   rfl
 let l:=(b.setReg .x10 (b.getReg .x22+signExtend12 f)).setPC (addr a 2)
 have bl:Steps im b 1 1 l:=by
   refine Steps.step ((CodeAt.fetch_at hc 1 c1 rfl b rfl).trans d1) ?_ (Steps.refl _)
   unfold l
   rw [show addr a 2=b.pc+4#64 from (addr_succ a 1).symm]
   rfl
 have lj:=Steps.of_jal_ra ((CodeAt.fetch_at hc 2 c2 rfl l rfl).trans d2)
 let j:=(l.setReg .x1 (l.pc+4#64)).setPC (l.pc+signExtend21 g)
 have jp:j.pc=0x2cb8:=sg
 have j12:j.getReg .x12=W (scratch k - 8*widthAt w p k):=by
   change s.getReg .x11+signExtend12 e=_
   rw [r,se,hwd,← BitVec.sub_eq_add_neg]
   exact bv_ofNat_sub (by unfold scratch;omega) (by unfold scratch;omega)
 have j10:j.getReg .x10=W (dpSpan w p (k+1)):=by
   change s.getReg .x22+signExtend12 f=_
   rw [hn,sf,BitVec.add_zero]
 obtain ⟨m,jm,mp,m11,mr,mh,mm⟩:=evaluate he jp r j12 j10 h pad hw lim hk z
 have m1:m.getReg .x1=j.getReg .x1:=mr .x1 (by decide)
 have m9:m.getReg .x9=j.getReg .x9:=mr .x9 (by decide)
 have m10:m.getReg .x10=W (dpSpan w p (k+1)):=(mr .x10 (by decide)).trans j10
 obtain ⟨t,mt,tp,t11,t9,tr,td,tm⟩:=
   emit he mp m11 (m9.trans q) m10 mh hw hk ad dl dh
 have tp' : t.pc = a + 12#64 := by
   rw [tp,m1]
   exact back
 have sc:CodeAt im (a+12#64) stepKCode:=CodeAt.sub hc 3 2 (by simp [stepKCode])
 have run := symRun_reloc stepKBlock stepK_indep sc t tp' trivial
 let x:=stepKBlock.res.st.toState t (stepKBlock.res.pc.eval t+((a+12#64) - 0x1000#64))
 have t22:t.getReg .x22=W (dpSpan w p (k+1)):=
   (tr .x22 (by decide)).trans ((mr .x22 (by decide)).trans hn)
 have t5:t.getReg .x25=W L:=(tr .x25 (by decide)).trans ((mr .x25 (by decide)).trans h5)
 have sum:t.getReg .x22+21#64=W (dpSpan w p (k+1)+21):=by
   rw [t22,show (21#64:BitVec 64)=W 21 from rfl,W,W,bv_ofNat_add]
 have x10:x.getReg .x22=W (dpSpan w p (k+1)+21):=by
   change t.getReg .x22+21#64=_
   exact sum
 have xp:x.pc=(if dpSpan w p (k+1)+21=L then addr a 5 else addr a 0):=by
   have hz:W (dpSpan w p (k+1)+21)=W L↔dpSpan w p (k+1)+21=L:=
    bv_ne (by omega) (by omega)
   dsimp only [x,SymState.toState_pc]
   simp only [stepKBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,sum,t5,hz]
   split_ifs
   · show _=a+20#64
     exact bv_reloc_off a 12#64 0x1008#64 20#64 rfl
   · show _=a+0#64
     exact bv_reloc_off a 12#64 0xff4#64 0#64 rfl
 have xm:∀ q,x.getMem q=t.getMem q:=fun _=>rfl
 have n2:stepKBlock.res.steps=2:=rfl
 have c2:stepKBlock.res.cycles=2:=rfl
 rw [n2,c2] at run
 have all:=((((sb.trans bl).trans lj).trans jm).trans mt).trans run
 have lpad:Pad j:=pad
 refine ⟨x,Steps.of_eq all (by unfold loopKCost runCost;omega) (by unfold loopKCost runCost;omega),
   xp,t11,t9,x10,t5,?_,?_,td,?_⟩
 · intro i hi
   rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
   exact mh i hi
 · intro j hj i hi hi'
   rw [xm,read_away tm (by unfold scratch MEMORY_BYTES;omega) (.inl (by unfold scratch;omega))]
   exact pad_write lpad mm j hj i hi hi'
 · intro v hv
   simp only [List.forall_mem_cons] at hv
   rw [xm]
   exact (tm v (by simpa using hv.2)).trans (mm v (by simpa using hv.1))
section loopK
variable {c0 c1 c2:BitVec 32} {e f:BitVec 12} {g:BitVec 21} {wd:Nat}
theorem loopK_cont (he:Engine im) (hc:CodeAt im a (c0 :: c1 :: c2 :: stepKCode))
   (d0:decodeInstruction c0=some (.base (.ADDI .x12 .x11 e)))
   (d1:decodeInstruction c1=some (.base (.ADDI .x10 .x22 f)))
   (d2:decodeInstruction c2=some (.base (.JAL .x1 g)))
   (se:signExtend12 e=-W (8*wd)) (sf:signExtend12 f=0#64)
   (sg:addr a 2+signExtend21 g=0x2cb8)
   (back:((addr a 2+4#64)&&&~~~1#64)=addr a 3)
   {w p lo d L:Nat} (n:Nat) {s:qMS}
   (spans:∀ i<n,widthAt w p (lo+i)=wd∧
    dpSpan w p (lo+i+1)+21=dpSpan w p (lo+i+2)∧dpSpan w p (lo+i+2)≠L)
   (hp:s.pc=addr a 0) (r:s.getReg .x11=W (scratch lo)) (q:s.getReg .x9=W d)
   (hn:s.getReg .x22=W (dpSpan w p (lo+1))) (h5:s.getReg .x25=W L)
   (h:CellRow s w p lo) (pad:Pad s) (hw:1<w) (lim:w≤54)
   (hk:lo+n<11) (ad:d%8=0) (dl:0xff4a40≤ d)
   (dh:d+(chunks w p lo n).length≤0xffcf70) (Lb:L<2^32)
   (fresh:∀ j,lo<j→ j≤ lo+n→ Stale w p j s) :
   ∃ t,Steps im s (groupCost w p lo n+2*n) (groupCost w p lo n+2*n) t∧
    t.pc=addr a 0∧t.getReg .x11=W (scratch (lo+n))∧
    t.getReg .x22=W (dpSpan w p (lo+n+1))∧t.getReg .x25=W L∧RowGrp w p lo n d s t:=by
 induction n with
 | zero =>
   refine ⟨s,Steps.refl _,hp,r,hn,h5,q,?_,pad,?_,fun _ _=>rfl⟩
   · intro j hj hj'
     rwa [show j=lo by omega]
   · intro i hi;change 8*i<0 at hi;omega
 | succ n ih =>
   rw [chunks,List.length_append,segment_length hw] at dh
   obtain ⟨sp1,sp2,sp3⟩:=spans n (by omega)
   obtain ⟨u',su,up,ur,un,u5,uq,uh,uz,ut,um⟩ :=
    ih (fun i hi=>spans i (by omega)) (by omega) (by omega) (fun j h1 h2=>fresh j h1 (by omega))
   obtain ⟨t,step,tp,tr,tq,t10,t5,th,tz,td,tm⟩:=
    loopK_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u5 sp1 (uh _ (by omega) le_rfl)
     uz hw lim (by omega) (by have:=chunks_len8 w p lo n;omega) (by omega) (by omega) Lb
     (stale_keep um (fresh _ (by omega) (by omega)) (by omega) (by omega) dl)
   rw [if_neg (by rw [sp2];exact sp3)] at tp
   have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
    refine ⟨?_,?_,tz,?_,?_⟩
    · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
    · intro j' hj hj'
      by_cases e : j' = lo+n+1
      · rw [e];exact th
      · rw [show j' = lo+n by omega]
        intro i hi
        have x:(W (scratch (lo+n)+8*i)).toNat=scratch (lo+n)+8*i:=
         bv_ofNat_toNat_of_lt (by unfold scratch;omega)
        rw [tm _ (by simp only [List.forall_mem_cons,x];exact
         ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
        exact uh _ (by omega) le_rfl i hi
    · rw [chunks,chunks,List.nil_append,Nat.add_zero]
      exact td
    · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
      exact tm
   have all:=join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
    (by rw [chunks,List.length_append,segment_length hw];omega)
   have gc:groupCost w p lo (n+1)=groupCost w p lo n+runCost w p (lo+n):=rfl
   refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc];unfold loopKCost;omega)
    (by rw [gc];unfold loopKCost;omega),tp,tr,?_,t5,all⟩
   rw [t10,sp2,show lo+(n+1)+1=lo+n+2 by omega]
theorem loopK_all (he:Engine im) (hc:CodeAt im a (c0 :: c1 :: c2 :: stepKCode))
   (d0:decodeInstruction c0=some (.base (.ADDI .x12 .x11 e)))
   (d1:decodeInstruction c1=some (.base (.ADDI .x10 .x22 f)))
   (d2:decodeInstruction c2=some (.base (.JAL .x1 g)))
   (se:signExtend12 e=-W (8*wd)) (sf:signExtend12 f=0#64)
   (sg:addr a 2+signExtend21 g=0x2cb8)
   (back:((addr a 2+4#64)&&&~~~1#64)=addr a 3)
   {w p lo d L:Nat} (n:Nat) {s:qMS}
   (spans:∀ i<n,widthAt w p (lo+i)=wd∧
    dpSpan w p (lo+i+1)+21=dpSpan w p (lo+i+2)∧dpSpan w p (lo+i+2)≠L)
   (last:widthAt w p (lo+n)=wd∧dpSpan w p (lo+n+1)+21=L)
   (hp:s.pc=addr a 0) (r:s.getReg .x11=W (scratch lo)) (q:s.getReg .x9=W d)
   (hn:s.getReg .x22=W (dpSpan w p (lo+1))) (h5:s.getReg .x25=W L)
   (h:CellRow s w p lo) (pad:Pad s) (hw:1<w) (lim:w≤54)
   (hk:lo+n<11) (ad:d%8=0) (dl:0xff4a40≤ d)
   (dh:d+(chunks w p lo (n+1)).length≤0xffcf70) (Lb:L<2^32)
   (fresh:∀ j,lo<j→ j≤ lo+(n+1)→ Stale w p j s) :
   ∃ t,Steps im s (groupCost w p lo (n+1)+2*(n+1)) (groupCost w p lo (n+1)+2*(n+1)) t∧
    t.pc=addr a 5∧t.getReg .x11=W (scratch (lo+(n+1)))∧RowGrp w p lo (n+1) d s t:=by
 rw [chunks,List.length_append,segment_length hw] at dh
 obtain ⟨sp1,sp2⟩:=last
 obtain ⟨u',su,up,ur,un,u5,uq,uh,uz,ut,um⟩ :=
   loopK_cont he hc d0 d1 d2 se sf sg back n spans hp r q hn h5 h pad hw lim hk ad dl (by omega) Lb
    (fun j h1 h2=>fresh j h1 (by omega))
 obtain ⟨t,step,tp,tr,tq,t10,t5,th,tz,td,tm⟩:=
   loopK_row he hc d0 d1 d2 se sf sg back (k:=lo+n) up ur uq un u5 sp1 (uh _ (by omega) le_rfl)
    uz hw lim (by omega) (by have:=chunks_len8 w p lo n;omega) (by omega) (by omega) Lb
    (stale_keep um (fresh _ (by omega) (by omega)) (by omega) (by omega) dl)
 rw [if_pos sp2] at tp
 have j : RowGrp w p (lo+n) 1 (d+(chunks w p lo n).length) u' t := by
   refine ⟨?_,?_,tz,?_,?_⟩
   · rw [tq,chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
   · intro j' hj hj'
     by_cases e : j' = lo+n+1
     · rw [e];exact th
     · rw [show j' = lo+n by omega]
       intro i hi
       have x:(W (scratch (lo+n)+8*i)).toNat=scratch (lo+n)+8*i:=
        bv_ofNat_toNat_of_lt (by unfold scratch;omega)
       rw [tm _ (by simp only [List.forall_mem_cons,x];exact
        ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)]
       exact uh _ (by omega) le_rfl i hi
   · rw [chunks,chunks,List.nil_append,Nat.add_zero]
     exact td
   · rw [chunks,chunks,List.nil_append,segment_length hw,Nat.add_zero]
     exact tm
 have all:=join_groups ⟨uq,uh,uz,ut,um⟩ j (by omega) dl
   (by rw [chunks,List.length_append,segment_length hw];omega)
 have gc:groupCost w p lo (n+1)=groupCost w p lo n+runCost w p (lo+n):=rfl
 refine ⟨t,Steps.of_eq (su.trans step) (by rw [gc];unfold loopKCost;omega)
   (by rw [gc];unfold loopKCost;omega),tp,?_,all⟩
 rw [tr,show lo+(n+1)=lo+n+1 by omega]
end loopK
end S_VdpCalls
end ShrincsGolfCandidate.S2769.Machine.V21.Vdp
