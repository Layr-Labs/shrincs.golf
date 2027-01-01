import ShrincsGolfCandidate.Match.Machine.SignTop
set_option debug.skipKernelTC true
/-! # `chainsCode` at `0x20f8` (Yukon R-e: in the lower search's old walk words;idea: RKursatV,submission 9f8877ef): copy active chains (layers 0..2) and reconstruct T3 points
Copies the selected chain points for layers 0..2 from the active slabs (`SFit.activeBase l`,
24-byte wide entries) and reconstructs layer 3 points from the T3 compact cache
(`0x100000` low 128 bits+`0x6f2780` 1-bit high bitmap) into `slotA 47 .. slotA 132`.
Uses branchless saturating subtraction so even a cached maximal digit on a shortened chain
produces index `0`. Exits via an absolute jump (`lui`+`jalr`) to `0x3ff4`. -/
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
set_option maxRecDepth 8000
def chainsCode : List (BitVec 32):=[
  0x00002537#32, 0x5e050513#32, 0x000285b7#32, 0x0001a8b7#32, 0x01800f93#32, 0x00001637#32, 0x26060613#32, 0x01500713#32,
  0x03600793#32, 0x00c00813#32, 0x0b8000ef#32, 0x0488b603#32, 0x01600713#32, 0x02b00793#32, 0x00200813#32, 0x0a0000ef#32,
  0x0508b603#32, 0x01500713#32, 0x03600793#32, 0x00100813#32, 0x08c000ef#32, 0x000012b7#32, 0x1002b583#32, 0x3b200293#32,
  0x025585b3#32, 0x0588b603#32, 0x00860613#32, 0x00000693#32, 0x01600713#32, 0x001007b7#32, 0x006f2837#32, 0x78080813#32,
  0x00063283#32, 0x02a00313#32, 0x40530333#32, 0x00b30333#32, 0x00431393#32, 0x00f383b3#32, 0x00635293#32, 0x00329293#32,
  0x010282b3#32, 0x0003be03#32, 0x0083be83#32, 0x0002bf03#32, 0x006f5f33#32, 0x001f7f13#32, 0x01c53023#32, 0x01d53423#32,
  0x01e53823#32, 0x02b58593#32, 0x02050513#32, 0x00860613#32, 0x00168693#32, 0xfae6e6e3#32, 0x6250106f#32, 0x00860613#32,
  0x00000693#32, 0x0106b2b3#32, 0x405782b3#32, 0xfff28313#32, 0x00063383#32, 0x0063be33#32, 0x41c00e33#32, 0x40730333#32,
  0x01c37333#32, 0x03f303b3#32, 0x007583b3#32, 0x0003be03#32, 0x0083be83#32, 0x0103bf03#32, 0x01c53023#32, 0x01d53423#32,
  0x01e53823#32, 0x03f283b3#32, 0x007585b3#32, 0x02050513#32, 0x00860613#32, 0x00168693#32, 0xfae6e6e3#32, 0x00008067#32
]
theorem chains_fits : chainsCode.length ≤ 80:=by decide
namespace RvsChains
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 nodeHiBit)
abbrev pcC (i : Nat) : Word:=0x20f8#64+BitVec.ofNat 64 (4*i)
abbrev cc (i n : Nat):=(chainsCode.drop i).take n
shrincs_block bL0     :=symRun {} (cc  0 11) (pcC  0) 11
shrincs_block bL1     :=symRun {} (cc 11  5) (pcC 11)  5
shrincs_block bL2     :=symRun {} (cc 16  5) (pcC 16)  5
shrincs_block bL3Init :=symRun {} (cc 21 11) (pcC 21) 11
shrincs_block bT3A    :=symRun {} (cc 32  9) (pcC 32)  9
shrincs_block bT3B    :=symRun {} (cc 41 13) (pcC 41) 13
shrincs_block bExit   :=symRun {} (cc 54  1) (pcC 54)  1
shrincs_block bActPre :=symRun {} (cc 55  1) (pcC 55)  1
shrincs_block bActZero:=symRun {} (cc 56  1) (pcC 56)  1
shrincs_block bActA   :=symRun {} (cc 57 10) (pcC 57) 10
shrincs_block bActB   :=symRun {} (cc 67 12) (pcC 67) 12
private theorem blk {im : Image} {s : MachineState} {cfg : Config} {i k f : Nat} {r : Result}
    (hr : symRun cfg (cc i k) (pcC i) f=some r)
    (hc : CodeAt im 0x20f8 chainsCode) (hk : i+k ≤ 80) (hpc : s.pc=pcC i) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub hc i k hk) s hpc ho
private theorem valid_ofNat {a : Nat} (h8 : a % 8=0) (hhi : a+8 ≤ MEMORY_BYTES) :
    accessValid (w a) 8=true:=by
  apply accessValid_of_nat
  · rw [w,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi;omega)];exact hhi
  · rw [w,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi;omega)];exact h8
private theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (w a) (w b)=decide (a < b):=by
  simp only [BitVec.ult,w,bv_ofNat_toNat_of_lt ha,bv_ofNat_toNat_of_lt hb]
private theorem satSub_bv {T D : Nat} (hT : T < 2 ^ 64) (hD : D < 2 ^ 64) :
    (w T - w D) &&& (0#64 - if BitVec.ult (w D) (w T) then 1 else 0)=w (T - D):=by
  rw [ult_ofNat hD hT]
  by_cases h : D < T
  · rw [decide_eq_true h,if_pos rfl]
    change (w T - w D) &&& BitVec.allOnes 64=w (T - D)
    rw [BitVec.and_allOnes]
    exact bv_ofNat_sub (by omega) hT
  · rw [decide_eq_false h,if_neg Bool.false_ne_true]
    simp [show T - D=0 by omega]
private theorem width_bv {W c cut : Nat} (hW : 1 ≤ W) (hW64 : W < 2 ^ 64)
    (hc : c < 2 ^ 64) (hcut : cut < 2 ^ 64) :
    w W - (if BitVec.ult (w c) (w cut) then 1 else 0) =
      w (W - if c < cut then 1 else 0):=by
  rw [ult_ofNat hc hcut]
  by_cases h : c < cut
  · rw [decide_eq_true h,if_pos rfl,if_pos h]
    exact bv_ofNat_sub hW hW64
  · rw [decide_eq_false h,if_neg Bool.false_ne_true,if_neg h,Nat.sub_zero]
    simp
private theorem add_neg1_bv {x : Nat} (hx : 1 ≤ x) (hx64 : x < 2 ^ 64) :
    w x+18446744073709551615#64=w (x - 1):=by
  have h1 : (18446744073709551615#64 : Word)=-1#64:=rfl
  rw [h1,← BitVec.sub_eq_add_neg]
  exact bv_ofNat_sub hx hx64
private theorem shl_ofNat {x k : Nat} (h : x*2 ^ k < 2 ^ 64) :
    w x <<< k=w (x*2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  have hx : x < 2 ^ 64:=lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)) h
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,w,bv_ofNat_toNat_of_lt hx,
    Nat.mod_eq_of_lt h,bv_ofNat_toNat_of_lt h]
private theorem shr_ofNat {x k : Nat} (hx : x < 2 ^ 64) :
    w x >>> k=w (x / 2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  have hq : x / 2 ^ k < 2 ^ 64:=lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w,
    bv_ofNat_toNat_of_lt hx,bv_ofNat_toNat_of_lt hq]
private theorem mul24_bv {x : Nat} (hx : 24*x < 2 ^ 64) :
    w x * 24#64=w (24*x):=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul,w,bv_ofNat_toNat_of_lt (by omega : x < 2 ^ 64),
    show (24#64 : Word).toNat=24 from rfl,bv_ofNat_toNat_of_lt hx,Nat.mod_eq_of_lt (by omega : x*24 < 2 ^ 64)]
  omega
private theorem sub42_bv {d : Nat} (hd : d < 43) :
    42#64 - w d=w (42 - d):=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub,w,bv_ofNat_toNat_of_lt (by omega : d < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 42 - d < 2 ^ 64),show (42#64 : Word).toNat=42 from rfl]
  omega
private theorem div64_mul8_bv {x : Nat} (hx : x < 2 ^ 64) :
    (w x >>> 6) <<< 3=w (8*(x / 64)):=by
  rw [shr_ofNat hx,shl_ofNat (by omega)]
  congr 1;omega
private theorem hiBit_extract {bw : Word} {idx : Nat} {z : Node}
    (hidx : idx < 2 ^ 64) (hbit : bw.getLsbD (idx % 64)=z.getLsbD 128) :
    (bw >>> ((w idx).toNat % 64)) &&& 1#64=w (nodeHiBit z):=by
  rw [w,bv_ofNat_toNat_of_lt hidx]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight]
  by_cases h0 : i=0
  · subst h0
    rw [Nat.add_zero,hbit]
    unfold nodeHiBit
    cases z.getLsbD 128 <;> decide
  · have h1 : (1#64 : Word).getLsbD i=false:=by
      rw [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
      simp only [BitVec.toNat_ofNat]
      have : 1 / 2 ^ i=0:=Nat.div_eq_of_lt (Nat.one_lt_pow h0 (by decide))
      rw [this];decide
    have h2 : (w (nodeHiBit z)).getLsbD i=false:=by
      unfold nodeHiBit
      cases z.getLsbD 128
      · simp only [Bool.false_eq_true,↓reduceIte,w];exact BitVec.getLsbD_zero
      · simp only [↓reduceIte,w];exact h1
    rw [h1,Bool.and_false,h2]
private theorem memEqOutside_of_slot {s t : MachineState} {m lo hi : Nat}
    (hlo : lo ≤ m) (hhi : m < hi) (hhi200 : hi ≤ 200)
    (hmem : ∀ a : Word,a ≠ w (slotA m) -> a ≠ w (slotA m+8) -> a ≠ w (slotA m+16) ->
      t.getMem a=s.getMem a) :
    MemEqOutside [(slotA lo,slotA hi)] s t:=by
  intro a ha
  have hout:=ha _ (List.mem_singleton_self _)
  apply hmem <;> (intro h;subst a;simp only [w,slotA,
    bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+8 < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+16 < 2 ^ 64)] at hout;omega)
private theorem nodeAt_frame_slot {s t : MachineState} {m lo hi : Nat} {nd : Node}
    (hm : m < lo \/ hi ≤ m) (hm200 : m < 200)
    (hfr : MemEqOutside [(slotA lo,slotA hi)] s t)
    (hnd : NodeAt s (w (slotA m)) nd) : NodeAt t (w (slotA m)) nd:=by
  refine ⟨(hfr _ ?_).trans hnd.1,(hfr _ ?_).trans hnd.2.1,(hfr _ ?_).trans hnd.2.2⟩
  · intro r hr;rw [List.mem_singleton.mp hr]
    simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m < 2 ^ 64)];omega
  · intro r hr;rw [List.mem_singleton.mp hr]
    rw [show w (slotA m)+8#64=w (slotA m+8) from bv_ofNat_add _ 8]
    simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+8 < 2 ^ 64)];omega
  · intro r hr;rw [List.mem_singleton.mp hr]
    rw [show w (slotA m)+16#64=w (slotA m+16) from bv_ofNat_add _ 16]
    simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+16 < 2 ^ 64)];omega
private theorem memEqOutside_grow {s t : MachineState} {a b c d : Nat}
    (h1 : c ≤ a) (h2 : b ≤ d) (h : MemEqOutside [(a,b)] s t) :
    MemEqOutside [(c,d)] s t :=
  h.mono fun _ hx _ hr => by
    have:=hx _ (List.mem_singleton_self _)
    rw [List.mem_singleton.mp hr];omega
private theorem layer_params (l : Fin 3) :
    47 ≤ 1+htChainOff l /\ 1+htChainOff l+htL l ≤ 133 /\
    htL l ≤ 22 /\ htW l ≤ 54 /\ 2 ≤ htW l /\ PairedVerify.NewRow.cuts l ≤ 12 /\
    Fold91.Trace.isTop (Winner.layer l)=false /\
    (Fold91.row91 (Winner.layer l)).size=htL l:=by
  fin_cases l <;> decide
private theorem offset_le_count (l : Fin 3) {c : Nat} (hc : c ≤ htL l) :
    Fold91.Trace.offset (Winner.layer l) c ≤ SFit.activeCount l:=by
  have hsz:=(layer_params l).2.2.2.2.2.2.2
  have hmono:=Fold91.Trace.offset_mono (Winner.layer l) (i:=c) (j:=htL l) hc
  have hcnt:=Fold91.Trace.count (Winner.layer l)
  rw [hsz] at hcnt
  exact hmono.trans (le_of_eq hcnt)
private theorem offset_succ_eq (l : Fin 3) (c : Nat) :
    Fold91.Trace.offset (Winner.layer l) (c+1) =
      Fold91.Trace.offset (Winner.layer l) c+PairedVerify.NewRow.width l c:=by
  rw [Fold91.Trace.offset,Nat.add_assoc,Fold91.Trace.width]
private theorem recorded_keep_slot {l : Fin 3} {lf : Nat} {a : Active} {s t : MachineState}
    {lo hi : Nat} (hhi : hi ≤ 133)
    (hfr : MemEqOutside [(slotA lo,slotA hi)] s t)
    (hrec : Fold91.Trace.Recorded (Winner.layer l) lf a s) :
    Fold91.Trace.Recorded (Winner.layer l) lf a t:=by
  obtain ⟨_,_,_,_,_,_,htop,_⟩:=layer_params l
  obtain ⟨hroom,_,htopEnd⟩:=SFit.active_room l l.isLt
  refine ⟨hrec.len,hrec.size,fun c hc j hj => ?_⟩
  have hp:=hrec.point c hc j hj
  simp only [Fold91.Trace.Point,htop,Bool.false_eq_true,↓reduceIte,
    Fold91.Trace.first,Nat.zero_add] at hp ⊢
  change c < htL l at hc
  change j < PairedVerify.NewRow.width l c at hj
  have hoff : Fold91.Trace.offset (Winner.layer l) c+j < SFit.activeCount l:=by
    have:=offset_le_count l (show c+1 ≤ htL l by omega)
    rw [offset_succ_eq] at this;omega
  have hbase : 0x28000 ≤ SFit.activeBase l:=by fin_cases l <;> decide
  set addr:=Fold91.Trace.wide (Winner.layer l) (Fold91.Trace.offset (Winner.layer l) c+j)
  have haddrEq : addr=SFit.activeBase l+24*(Fold91.Trace.offset (Winner.layer l) c+j):=rfl
  have haddrLo : 0x28000 ≤ addr:=by rw [haddrEq];omega
  have haddrHi : addr+24 ≤ 0x3acf0:=by rw [haddrEq];omega
  refine ⟨(hfr _ ?_).trans hp.1,(hfr _ ?_).trans hp.2.1,(hfr _ ?_).trans hp.2.2⟩
  · intro r hr;rw [List.mem_singleton.mp hr]
    simp only [Fold91.Trace.W,slotA,bv_ofNat_toNat_of_lt (by omega : addr < 2 ^ 64)];omega
  · intro r hr;rw [List.mem_singleton.mp hr]
    rw [show Fold91.Trace.W addr+8#64=w (addr+8) from bv_ofNat_add addr 8]
    simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : addr+8 < 2 ^ 64)];omega
  · intro r hr;rw [List.mem_singleton.mp hr]
    rw [show Fold91.Trace.W addr+16#64=w (addr+16) from bv_ofNat_add addr 16]
    simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : addr+16 < 2 ^ 64)];omega
private theorem copyActive_step {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    (l : Fin 3) {lf c digBase : Nat} {a : Active} {ds : List Nat} {retPC : Word} {s : MachineState}
    (hclt : c < htL l)
    (hpc : s.pc=pcC 57)
    (hr1 : s.getReg .x1=retPC)
    (h10 : s.getReg .x10=w (slotA (1+htChainOff l+c)))
    (h11 : s.getReg .x11=w (SFit.activeBase l+24*Fold91.Trace.offset (Winner.layer l) c))
    (h12 : s.getReg .x12=w (digBase+8*c))
    (h13 : s.getReg .x13=w c)
    (h14 : s.getReg .x14=w (htL l))
    (h15 : s.getReg .x15=w (htW l))
    (h16 : s.getReg .x16=w (PairedVerify.NewRow.cuts l))
    (h17 : s.getReg .x17=0x1a000#64)
    (h31 : s.getReg .x31=24#64)
    (hdigAl : digBase % 8=0)
    (hdigHi : digBase+8*htL l ≤ MEMORY_BYTES)
    (hdigVal : ds.getD c 0 < htW l /\ s.getMem (w (digBase+8*c))=w (ds.getD c 0))
    (hrec : Fold91.Trace.Recorded (Winner.layer l) lf a s) :
    ∃ t,Steps im s 22 28 t /\
      t.pc=(if c+1 < htL l then pcC 57 else pcC 79) /\
      t.getReg .x1=retPC /\
      t.getReg .x10=w (slotA (1+htChainOff l+(c+1))) /\
      t.getReg .x11=w (SFit.activeBase l+24*Fold91.Trace.offset (Winner.layer l) (c+1)) /\
      t.getReg .x12=w (digBase+8*(c+1)) /\
      t.getReg .x13=w (c+1) /\
      t.getReg .x14=w (htL l) /\
      t.getReg .x15=w (htW l) /\
      t.getReg .x16=w (PairedVerify.NewRow.cuts l) /\
      t.getReg .x17=0x1a000#64 /\
      t.getReg .x31=24#64 /\
      MemEqOutside [(slotA (1+htChainOff l+c),slotA (1+htChainOff l+(c+1)))] s t /\
      NodeAt t (w (slotA (1+htChainOff l+c)))
        ((a.getD c []).getD (PairedVerify.NewRow.width l c - 1 - ds.getD c 0) 0):=by
  obtain ⟨hOffLo,hOffHi,hLle,hWle,hWge,hCutLe,htop,_⟩:=layer_params l
  obtain ⟨hroom,hbaseAl,hbaseHi⟩:=SFit.active_room l l.isLt
  have hWval : PairedVerify.NewRow.width l c=htW l - if c < PairedVerify.NewRow.cuts l then 1 else 0:=rfl
  have hWpos : 1 ≤ PairedVerify.NewRow.width l c:=by rw [hWval];split <;> omega
  have hWle' : PairedVerify.NewRow.width l c ≤ 54:=by rw [hWval];omega
  set d:=ds.getD c 0
  set j:=PairedVerify.NewRow.width l c - 1 - d
  have hjlt : j < PairedVerify.NewRow.width l c:=by omega
  have hoffNext : Fold91.Trace.offset (Winner.layer l) c+PairedVerify.NewRow.width l c ≤ SFit.activeCount l:=by
    rw [← offset_succ_eq];exact offset_le_count l (by omega)
  set idx:=Fold91.Trace.offset (Winner.layer l) c+j
  have hidxLt : idx < SFit.activeCount l:=by omega
  set src:=SFit.activeBase l+24*idx
  have hsrcAl : src % 8=0:=by unfold src;omega
  have hsrcHi : src+24 ≤ MEMORY_BYTES:=by unfold src MEMORY_BYTES;omega
  set m:=1+htChainOff l+c
  have hmLo : 47 ≤ m:=by omega
  have hmHi : m < 133:=by omega
  have hdstAl : slotA m % 8=0:=by unfold slotA;omega
  have hdstHi : slotA m+24 ≤ MEMORY_BYTES:=by unfold slotA MEMORY_BYTES;omega
  have hoblA : bActA.res.obligs s:=by
    simp only [Result.obligs,bActA.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BitVec.add_zero,h12]
    exact valid_ofNat (by omega) (by omega)
  have hstA:=blk bActA hc (by decide) hpc hoblA
  set u:=bActA.res.toState s
  have hu_pc : u.pc=pcC 67:=by
    simp only [u,Result.toState,SymState.toState_pc,bActA.res,E.eval];decide
  have hu_mem : ∀ q,u.getMem q=s.getMem q:=fun _ => rfl
  have hu_t0 : u.getReg .x5=w (PairedVerify.NewRow.width l c):=by
    simp only [u,Result.toState,SymState.toState_getReg,bActA.res,RegFile.get,E.eval,
      BinOp.eval,h13,h15,h16]
    exact width_bv (by omega) (by omega) (by omega) (by omega)
  have hu_t2 : u.getReg .x7=w src:=by
    have hwEq:=width_bv (W:=htW l) (c:=c) (cut:=PairedVerify.NewRow.cuts l) (by omega) (by omega) (by omega) (by omega)
    have htopEq : w (PairedVerify.NewRow.width l c)+18446744073709551615#64=w (PairedVerify.NewRow.width l c - 1) :=
      add_neg1_bv hWpos (by omega)
    have hsat : (w (PairedVerify.NewRow.width l c - 1) - w d) &&&
        (0#64 - if BitVec.ult (w d) (w (PairedVerify.NewRow.width l c - 1)) then 1 else 0)=w j :=
      satSub_bv (by omega) (by omega)
    have h24 : w j * 24#64=w (24*j):=mul24_bv (by omega)
    simp only [u,Result.toState,SymState.toState_getReg,bActA.res,RegFile.get,E.eval,
      BinOp.eval,h11,h12,h13,h15,h16,h31,hdigVal.2]
    rw [hwEq,← hWval,htopEq,hsat,h24,w,w,w,bv_ofNat_add]
    congr 1;unfold src idx;omega
  have hu_r1 : u.getReg .x1=retPC:=hr1
  have hu_10 : u.getReg .x10=w (slotA m):=h10
  have hu_11 : u.getReg .x11=w (SFit.activeBase l+24*Fold91.Trace.offset (Winner.layer l) c):=h11
  have hu_12 : u.getReg .x12=w (digBase+8*c):=h12
  have hu_13 : u.getReg .x13=w c:=h13
  have hu_14 : u.getReg .x14=w (htL l):=h14
  have hu_15 : u.getReg .x15=w (htW l):=h15
  have hu_16 : u.getReg .x16=w (PairedVerify.NewRow.cuts l):=h16
  have hu_17 : u.getReg .x17=0x1a000#64:=h17
  have hu_31 : u.getReg .x31=24#64:=h31
  have hoblB : bActB.res.obligs u:=by
    simp only [Result.obligs,bActB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BitVec.add_zero,hu_t2,hu_10,
      show w src+8#64=w (src+8) from bv_ofNat_add _ 8,
      show w src+16#64=w (src+16) from bv_ofNat_add _ 16,
      show w (slotA m)+8#64=w (slotA m+8) from bv_ofNat_add _ 8,
      show w (slotA m)+16#64=w (slotA m+16) from bv_ofNat_add _ 16]
    exact ⟨valid_ofNat (by omega) (by omega),valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega),valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega),valid_ofNat (by omega) (by omega)⟩
  have hstB:=blk bActB hc (by decide) hu_pc hoblB
  set t:=bActB.res.toState u
  have hpt : NodeAt s (w src) ((a.getD c []).getD j 0):=by
    have hp:=hrec.point c hclt j hjlt
    simp only [Fold91.Trace.Point,htop,Bool.false_eq_true,↓reduceIte,
      Fold91.Trace.first,Nat.zero_add,Fold91.Trace.wide,Fold91.Trace.W] at hp
    exact hp
  have hnd : NodeAt t (w (slotA m)) ((a.getD c []).getD j 0):=by
    have ha8 : w src+8#64=w (src+8):=bv_ofNat_add _ 8
    have ha16 : w src+16#64=w (src+16):=bv_ofNat_add _ 16
    have hb8 : w (slotA m)+8#64=w (slotA m+8):=bv_ofNat_add _ 8
    have hb16 : w (slotA m)+16#64=w (slotA m+16):=bv_ofNat_add _ 16
    have hne01 : w (slotA m) ≠ w (slotA m+8):=by
      intro h;have:=congrArg BitVec.toNat h
      simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+8 < 2 ^ 64)] at this;omega
    have hne02 : w (slotA m) ≠ w (slotA m+16):=by
      intro h;have:=congrArg BitVec.toNat h
      simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+16 < 2 ^ 64)] at this;omega
    have hne12 : w (slotA m+8) ≠ w (slotA m+16):=by
      intro h;have:=congrArg BitVec.toNat h
      simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+16 < 2 ^ 64)] at this;omega
    refine ⟨?_,?_,?_⟩
    · simp only [t,Result.toState,SymState.toState_getMem,bActB.res,memEval,Addr.eval,E.eval,
        BitVec.add_zero,hu_10,hu_t2,hb8,hb16,hne01,hne02,↓reduceIte,hu_mem]
      exact hpt.1
    · rw [hb8]
      simp only [t,Result.toState,SymState.toState_getMem,bActB.res,memEval,Addr.eval,E.eval,
        hu_10,hu_t2,hb8,hb16,hne12,↓reduceIte,hu_mem]
      exact hpt.2.1
    · rw [hb16]
      simp only [t,Result.toState,SymState.toState_getMem,bActB.res,memEval,Addr.eval,E.eval,
        hu_10,hu_t2,hb16,↓reduceIte,hu_mem]
      exact hpt.2.2
  have hfr : MemEqOutside [(slotA m,slotA (m+1))] s t:=by
    apply memEqOutside_of_slot le_rfl (by omega) (by omega)
    intro q h0 h8 h16
    have hb8 : w (slotA m)+8#64=w (slotA m+8):=bv_ofNat_add _ 8
    have hb16 : w (slotA m)+16#64=w (slotA m+16):=bv_ofNat_add _ 16
    simp only [t,Result.toState,SymState.toState_getMem,bActB.res,memEval,Addr.eval,E.eval,
      BitVec.add_zero,hu_10,hb8,hb16,h0,h8,h16,↓reduceIte,hu_mem]
  have ht_pc : t.pc=if c+1 < htL l then pcC 57 else pcC 79:=by
    have hc1 : w c+1#64=w (c+1):=bv_ofNat_add c 1
    simp only [t,Result.toState,SymState.toState_pc,bActB.res,E.eval,BinOp.eval,CmpOp.eval,
      hu_13,hu_14,hc1,ult_ofNat (by omega : c+1 < 2 ^ 64) (by omega : htL l < 2 ^ 64)]
    by_cases hlt : c+1 < htL l
    · rw [decide_eq_true hlt,if_pos rfl,if_pos hlt];decide
    · rw [decide_eq_false hlt,if_neg Bool.false_ne_true,if_neg hlt];decide
  have ht_10 : t.getReg .x10=w (slotA (m+1)):=by
    simp only [t,Result.toState,SymState.toState_getReg,bActB.res,RegFile.get,E.eval,
      BinOp.eval,hu_10,w,bv_ofNat_add];congr 1
  have ht_11 : t.getReg .x11 =
      w (SFit.activeBase l+24*Fold91.Trace.offset (Winner.layer l) (c+1)):=by
    have h24 : w (PairedVerify.NewRow.width l c) * 24#64=w (24*PairedVerify.NewRow.width l c) :=
      mul24_bv (by omega)
    simp only [t,Result.toState,SymState.toState_getReg,bActB.res,RegFile.get,E.eval,
      BinOp.eval,hu_11,hu_t0,hu_31,h24,w,bv_ofNat_add]
    congr 1;rw [offset_succ_eq];omega
  have ht_12 : t.getReg .x12=w (digBase+8*(c+1)):=by
    simp only [t,Result.toState,SymState.toState_getReg,bActB.res,RegFile.get,E.eval,
      BinOp.eval,hu_12,w,bv_ofNat_add];congr 1
  have ht_13 : t.getReg .x13=w (c+1):=by
    simp only [t,Result.toState,SymState.toState_getReg,bActB.res,RegFile.get,E.eval,
      BinOp.eval,hu_13,w,bv_ofNat_add]
  refine ⟨t,Steps.of_eq (hstA.trans hstB) (by decide) (by decide),ht_pc,
    hu_r1,ht_10,ht_11,ht_12,ht_13,hu_14,hu_15,hu_16,hu_17,hu_31,?_,hnd⟩
  simpa only [m,Nat.add_assoc] using hfr
private theorem copyActive_loop {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    (l : Fin 3) {lf digBase : Nat} {a : Active} {ds : List Nat} {retPC : Word}
    (hdigAl : digBase % 8=0)
    (hdigHi : digBase+8*htL l ≤ MEMORY_BYTES)
    (hdigDisj : digBase+8*htL l ≤ slotA 47 \/ slotA 133 ≤ digBase)
    (hret : retPC &&& ~~~1#64=retPC) :
    ∀ rem c (s : MachineState),1 ≤ rem -> c+rem=htL l ->
      s.pc=pcC 57 -> s.getReg .x1=retPC ->
      s.getReg .x10=w (slotA (1+htChainOff l+c)) ->
      s.getReg .x11=w (SFit.activeBase l+24*Fold91.Trace.offset (Winner.layer l) c) ->
      s.getReg .x12=w (digBase+8*c) ->
      s.getReg .x13=w c -> s.getReg .x14=w (htL l) ->
      s.getReg .x15=w (htW l) -> s.getReg .x16=w (PairedVerify.NewRow.cuts l) ->
      s.getReg .x17=0x1a000#64 -> s.getReg .x31=24#64 ->
      (∀ b < htL l,ds.getD b 0 < htW l /\ s.getMem (w (digBase+8*b))=w (ds.getD b 0)) ->
      Fold91.Trace.Recorded (Winner.layer l) lf a s ->
      ∃ t,Steps im s (22*rem+1) (28*rem+1) t /\
        t.pc=retPC /\
        t.getReg .x10=w (slotA (1+htChainOff l+htL l)) /\
        t.getReg .x11=w (SFit.activeBase (l.val+1)) /\
        t.getReg .x17=0x1a000#64 /\
        t.getReg .x31=24#64 /\
        MemEqOutside [(slotA (1+htChainOff l+c),slotA (1+htChainOff l+htL l))] s t /\
        ∀ b,c ≤ b -> b < htL l -> NodeAt t (w (slotA (1+htChainOff l+b)))
          ((a.getD b []).getD (PairedVerify.NewRow.width l b - 1 - ds.getD b 0) 0):=by
  obtain ⟨hOffLo,hOffHi,_,_,_,_,_,hsz⟩:=layer_params l
  obtain ⟨hroom,_,_⟩:=SFit.active_room l l.isLt
  intro rem
  induction rem with
  | zero => intro _ _ h;omega
  | succ rem ih =>
    intro c s _ hcr hpc hr1 h10 h11 h12 h13 h14 h15 h16 h17 h31 hdig hrec
    obtain ⟨u,hst,hupc,hur1,hu10,hu11,hu12,hu13,hu14,hu15,hu16,hu17,hu31,hufr,hund⟩ :=
      copyActive_step hc l (by omega) hpc hr1 h10 h11 h12 h13 h14 h15 h16 h17 h31 hdigAl hdigHi
        (hdig c (by omega)) hrec
    cases rem with
    | zero =>
      have hce : c+1=htL l:=by omega
      rw [if_neg (by omega)] at hupc
      have hretSt:=Steps.of_ret hc 79 rfl u hupc
      set t:=u.setPC (u.getReg .x1 &&& ~~~1#64)
      have hcnt : Fold91.Trace.offset (Winner.layer l) (htL l)=SFit.activeCount l:=by
        have:=Fold91.Trace.count (Winner.layer l);rwa [hsz] at this
      refine ⟨t,Steps.of_eq (hst.trans hretSt) (by omega) (by omega),?_,?_,?_,?_,?_,?_,?_⟩
      · change u.getReg .x1 &&& ~~~1#64=retPC;rw [hur1,hret]
      · simp only [t,MachineState.getReg_setPC,hu10,hce]
      · simp only [t,MachineState.getReg_setPC,hu11,hce,hcnt,hroom]
      · simp only [t,MachineState.getReg_setPC,hu17]
      · simp only [t,MachineState.getReg_setPC,hu31]
      · rw [← hce];exact hufr
      · intro b hcb hblt
        have hbc : b=c:=by omega
        subst hbc;exact hund
    | succ rem' =>
      rw [if_pos (by omega)] at hupc
      have hdig' : ∀ b < htL l,ds.getD b 0 < htW l /\
          u.getMem (w (digBase+8*b))=w (ds.getD b 0):=by
        intro b hb
        refine ⟨(hdig b hb).1,(hufr _ ?_).trans (hdig b hb).2⟩
        intro r hr;rw [List.mem_singleton.mp hr]
        have hlt64 : digBase+8*b < 2 ^ 64:=by unfold MEMORY_BYTES at hdigHi;omega
        rw [w,bv_ofNat_toNat_of_lt hlt64]
        unfold slotA at hdigDisj ⊢;omega
      have hrec':=recorded_keep_slot (by omega) hufr hrec
      obtain ⟨t,hst2,htpc,ht10,ht11,ht17,ht31,htfr,htnd⟩ :=
        ih (c+1) u (by omega) (by omega) hupc hur1 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hu31 hdig' hrec'
      have hfrAll : MemEqOutside
          [(slotA (1+htChainOff l+c),slotA (1+htChainOff l+htL l))] s t :=
        (memEqOutside_grow le_rfl (by unfold slotA;omega) hufr).trans
          (memEqOutside_grow (by unfold slotA;omega) le_rfl htfr)
      refine ⟨t,Steps.of_eq (hst.trans hst2) (by omega) (by omega),htpc,ht10,ht11,ht17,ht31,hfrAll,?_⟩
      intro b hcb hblt
      by_cases hbc : b=c
      · subst hbc
        exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) htfr hund
      · exact htnd b (by omega) hblt
private theorem cacheAt_keep_slot {cache : Sparse.Cache} {s t : MachineState} {lo hi : Nat}
    (hhi : hi ≤ 133)
    (hfr : MemEqOutside [(slotA lo,slotA hi)] s t)
    (hca : Fold91.Trace.TopLoop.CacheAt s cache) :
    Fold91.Trace.TopLoop.CacheAt t cache:=by
  apply hca.keep
  intro a haLo _
  apply hfr
  intro r hr;rw [List.mem_singleton.mp hr]
  unfold slotA;omega
private theorem t3_step {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    {lf3 c digBase : Nat} {cache : Sparse.Cache} {ds : List Nat} {s : MachineState}
    (hlf : lf3 < 412) (hclt : c < 22)
    (hpc : s.pc=pcC 32)
    (h10 : s.getReg .x10=w (slotA (111+c)))
    (h11 : s.getReg .x11=w (lf3*946+c*43))
    (h12 : s.getReg .x12=w (digBase+8*c))
    (h13 : s.getReg .x13=w c)
    (h14 : s.getReg .x14=w 22)
    (h15 : s.getReg .x15=w 0x100000)
    (h16 : s.getReg .x16=w SFit.bitmap)
    (hdigAl : digBase % 8=0)
    (hdigHi : digBase+8*22 ≤ MEMORY_BYTES)
    (hdigVal : ds.getD c 0 < 43 /\ s.getMem (w (digBase+8*c))=w (ds.getD c 0))
    (hca : Fold91.Trace.TopLoop.CacheAt s cache) :
    ∃ t,Steps im s 22 22 t /\
      t.pc=(if c+1 < 22 then pcC 32 else pcC 54) /\
      t.getReg .x10=w (slotA (111+(c+1))) /\
      t.getReg .x11=w (lf3*946+(c+1)*43) /\
      t.getReg .x12=w (digBase+8*(c+1)) /\
      t.getReg .x13=w (c+1) /\
      t.getReg .x14=w 22 /\
      t.getReg .x15=w 0x100000 /\
      t.getReg .x16=w SFit.bitmap /\
      MemEqOutside [(slotA (111+c),slotA (111+(c+1)))] s t /\
      NodeAt t (w (slotA (111+c)))
        (Sparse.read (cache.getD lf3 []) c (42 - ds.getD c 0)):=by
  set d:=ds.getD c 0
  set j:=42 - d
  have hjlt : j < 43:=by omega
  set idx:=Fold91.Trace.TopLoop.index lf3 c j
  have hidxEq : j+(lf3*946+c*43)=idx:=by
    unfold idx Fold91.Trace.TopLoop.index;omega
  have hidxLt : idx < SFit.points:=by
    have : SFit.points=389752:=rfl
    omega
  obtain ⟨hdHi,hbHi,hce,hceLe⟩:=SFit.cache_room idx hidxLt
  set dAddr:=Fold91.Trace.dataAddr idx
  set bAddr:=Fold91.Trace.bitAddr idx
  have hdAl : dAddr % 8=0:=by unfold dAddr Fold91.Trace.dataAddr;omega
  have hdLt : dAddr+16 ≤ MEMORY_BYTES:=by
    unfold dAddr Fold91.Trace.dataAddr MEMORY_BYTES
    have : SFit.bitmap=0x6f2780:=rfl;omega
  have hbAl : bAddr % 8=0:=by
    unfold bAddr Fold91.Trace.bitAddr
    have : SFit.bitmap=0x6f2780:=rfl;omega
  have hbLt : bAddr+8 ≤ MEMORY_BYTES:=by
    unfold bAddr Fold91.Trace.bitAddr MEMORY_BYTES;omega
  set m:=111+c
  have hdstAl : slotA m % 8=0:=by unfold slotA;omega
  have hdstHi : slotA m+24 ≤ MEMORY_BYTES:=by unfold slotA MEMORY_BYTES;omega
  have hoblA : bT3A.res.obligs s:=by
    simp only [Result.obligs,bT3A.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BitVec.add_zero,h12]
    exact valid_ofNat (by omega) (by omega)
  have hstA:=blk bT3A hc (by decide) hpc hoblA
  set u:=bT3A.res.toState s
  have hu_pc : u.pc=pcC 41:=by
    simp only [u,Result.toState,SymState.toState_pc,bT3A.res,E.eval];decide
  have hu_mem : ∀ q,u.getMem q=s.getMem q:=fun _ => rfl
  have hsub : 42#64 - w d=w j:=sub42_bv hdigVal.1
  have haddIdx : w j+w (lf3*946+c*43)=w idx:=by
    rw [w,w,w,bv_ofNat_add,hidxEq]
  have hu_t1 : u.getReg .x6=w idx:=by
    simp only [u,Result.toState,SymState.toState_getReg,bT3A.res,RegFile.get,E.eval,
      BinOp.eval,h11,h12,hdigVal.2]
    rw [hsub,haddIdx]
  have hu_t2 : u.getReg .x7=w dAddr:=by
    have h16m : w idx <<< 4=w (16*idx):=by
      rw [shl_ofNat (by omega)];congr 1;omega
    simp only [u,Result.toState,SymState.toState_getReg,bT3A.res,RegFile.get,E.eval,
      BinOp.eval,h11,h12,h15,hdigVal.2,
      show (4#64 : Word).toNat % 64=4 from rfl]
    rw [hsub,haddIdx,h16m,w,w,w,bv_ofNat_add]
    unfold dAddr Fold91.Trace.dataAddr; congr 1; omega
  have hu_t0 : u.getReg .x5=w bAddr:=by
    have hdm : (w idx >>> 6) <<< 3=w (8*(idx / 64)):=div64_mul8_bv (by omega)
    simp only [u,Result.toState,SymState.toState_getReg,bT3A.res,RegFile.get,E.eval,
      BinOp.eval,h11,h12,h16,hdigVal.2,
      show (6#64 : Word).toNat % 64=6 from rfl,
      show (3#64 : Word).toNat % 64=3 from rfl]
    rw [hsub,haddIdx,hdm,w,w,w,bv_ofNat_add]
    unfold bAddr Fold91.Trace.bitAddr; congr 1; omega
  have hu_10 : u.getReg .x10=w (slotA m):=h10
  have hu_11 : u.getReg .x11=w (lf3*946+c*43):=h11
  have hu_12 : u.getReg .x12=w (digBase+8*c):=h12
  have hu_13 : u.getReg .x13=w c:=h13
  have hu_14 : u.getReg .x14=w 22:=h14
  have hu_15 : u.getReg .x15=w 0x100000:=h15
  have hu_16 : u.getReg .x16=w SFit.bitmap:=h16
  have hoblB : bT3B.res.obligs u:=by
    simp only [Result.obligs,bT3B.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BitVec.add_zero,hu_t0,hu_t2,hu_10,
      show w dAddr+8#64=w (dAddr+8) from bv_ofNat_add _ 8,
      show w (slotA m)+8#64=w (slotA m+8) from bv_ofNat_add _ 8,
      show w (slotA m)+16#64=w (slotA m+16) from bv_ofNat_add _ 16]
    exact ⟨valid_ofNat (by omega) (by omega),valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega),valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega),valid_ofNat (by omega) (by omega)⟩
  have hstB:=blk bT3B hc (by decide) hu_pc hoblB
  set t:=bT3B.res.toState u
  have hcached:=hca.2 lf3 hlf c hclt j hjlt
  set nd:=Sparse.read (cache.getD lf3 []) c j
  have hnd : NodeAt t (w (slotA m)) nd:=by
    have hd8 : w dAddr+8#64=w (dAddr+8):=bv_ofNat_add _ 8
    have hb8 : w (slotA m)+8#64=w (slotA m+8):=bv_ofNat_add _ 8
    have hb16 : w (slotA m)+16#64=w (slotA m+16):=bv_ofNat_add _ 16
    have hne01 : w (slotA m) ≠ w (slotA m+8):=by
      intro h;have:=congrArg BitVec.toNat h
      simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+8 < 2 ^ 64)] at this;omega
    have hne02 : w (slotA m) ≠ w (slotA m+16):=by
      intro h;have:=congrArg BitVec.toNat h
      simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+16 < 2 ^ 64)] at this;omega
    have hne12 : w (slotA m+8) ≠ w (slotA m+16):=by
      intro h;have:=congrArg BitVec.toNat h
      simp only [w,slotA,bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000+32*m+16 < 2 ^ 64)] at this;omega
    refine ⟨?_,?_,?_⟩
    · simp only [t,Result.toState,SymState.toState_getMem,bT3B.res,memEval,Addr.eval,E.eval,
        BitVec.add_zero,hu_10,hu_t2,hb8,hb16,hne01,hne02,↓reduceIte,hu_mem]
      exact hcached.1.1
    · rw [hb8]
      simp only [t,Result.toState,SymState.toState_getMem,bT3B.res,memEval,Addr.eval,E.eval,
        BinOp.eval,hu_10,hu_t2,hb8,hb16,hne12,↓reduceIte,hu_mem]
      rw [hd8];exact hcached.1.2
    · rw [hb16]
      simp only [t,Result.toState,SymState.toState_getMem,bT3B.res,memEval,Addr.eval,E.eval,
        BinOp.eval,hu_10,hu_t0,hu_t1,hb16,↓reduceIte,hu_mem]
      exact hiBit_extract (by omega) hcached.2
  have hfr : MemEqOutside [(slotA m,slotA (m+1))] s t:=by
    apply memEqOutside_of_slot le_rfl (by omega) (by omega)
    intro q h0 h8 h16
    have hb8 : w (slotA m)+8#64=w (slotA m+8):=bv_ofNat_add _ 8
    have hb16 : w (slotA m)+16#64=w (slotA m+16):=bv_ofNat_add _ 16
    simp only [t,Result.toState,SymState.toState_getMem,bT3B.res,memEval,Addr.eval,E.eval,
      BitVec.add_zero,hu_10,hb8,hb16,h0,h8,h16,↓reduceIte,hu_mem]
  have ht_pc : t.pc=if c+1 < 22 then pcC 32 else pcC 54:=by
    have hc1 : w c+1#64=w (c+1):=bv_ofNat_add c 1
    simp only [t,Result.toState,SymState.toState_pc,bT3B.res,E.eval,BinOp.eval,CmpOp.eval,
      hu_13,hu_14,hc1,ult_ofNat (by omega : c+1 < 2 ^ 64) (by decide : 22 < 2 ^ 64)]
    by_cases hlt : c+1 < 22
    · rw [decide_eq_true hlt,if_pos rfl,if_pos hlt];decide
    · rw [decide_eq_false hlt,if_neg Bool.false_ne_true,if_neg hlt];decide
  have ht_10 : t.getReg .x10=w (slotA (m+1)):=by
    simp only [t,Result.toState,SymState.toState_getReg,bT3B.res,RegFile.get,E.eval,
      BinOp.eval,hu_10,w,bv_ofNat_add];congr 1
  have ht_11 : t.getReg .x11=w (lf3*946+(c+1)*43):=by
    simp only [t,Result.toState,SymState.toState_getReg,bT3B.res,RegFile.get,E.eval,
      BinOp.eval,hu_11,w,bv_ofNat_add];congr 1;omega
  have ht_12 : t.getReg .x12=w (digBase+8*(c+1)):=by
    simp only [t,Result.toState,SymState.toState_getReg,bT3B.res,RegFile.get,E.eval,
      BinOp.eval,hu_12,w,bv_ofNat_add];congr 1
  have ht_13 : t.getReg .x13=w (c+1):=by
    simp only [t,Result.toState,SymState.toState_getReg,bT3B.res,RegFile.get,E.eval,
      BinOp.eval,hu_13,w,bv_ofNat_add]
  refine ⟨t,Steps.of_eq (hstA.trans hstB) (by decide) (by decide),ht_pc,
    ht_10,ht_11,ht_12,ht_13,hu_14,hu_15,hu_16,?_,hnd⟩
  simpa only [m,Nat.add_assoc] using hfr
private theorem t3_loop {im : Image} (hc : CodeAt im 0x20f8 chainsCode)
    {lf3 digBase : Nat} {cache : Sparse.Cache} {ds : List Nat}
    (hlf : lf3 < 412)
    (hdigAl : digBase % 8=0)
    (hdigHi : digBase+8*22 ≤ MEMORY_BYTES)
    (hdigDisj : slotA 133 ≤ digBase) :
    ∀ rem c (s : MachineState),1 ≤ rem -> c+rem=22 ->
      s.pc=pcC 32 ->
      s.getReg .x10=w (slotA (111+c)) ->
      s.getReg .x11=w (lf3*946+c*43) ->
      s.getReg .x12=w (digBase+8*c) ->
      s.getReg .x13=w c -> s.getReg .x14=w 22 ->
      s.getReg .x15=w 0x100000 -> s.getReg .x16=w SFit.bitmap ->
      (∀ b < 22,ds.getD b 0 < 43 /\ s.getMem (w (digBase+8*b))=w (ds.getD b 0)) ->
      Fold91.Trace.TopLoop.CacheAt s cache ->
      ∃ t,Steps im s (22*rem) (22*rem) t /\
        t.pc=pcC 54 /\
        MemEqOutside [(slotA (111+c),slotA 133)] s t /\
        ∀ b,c ≤ b -> b < 22 -> NodeAt t (w (slotA (111+b)))
          (Sparse.read (cache.getD lf3 []) b (42 - ds.getD b 0)):=by
  intro rem
  induction rem with
  | zero => intro _ _ h;omega
  | succ rem ih =>
    intro c s _ hcr hpc h10 h11 h12 h13 h14 h15 h16 hdig hca
    obtain ⟨u,hst,hupc,hu10,hu11,hu12,hu13,hu14,hu15,hu16,hufr,hund⟩ :=
      t3_step hc hlf (by omega) hpc h10 h11 h12 h13 h14 h15 h16 hdigAl hdigHi
        (hdig c (by omega)) hca
    cases rem with
    | zero =>
      have hce : 111+(c+1)=133:=by omega
      rw [if_neg (by omega)] at hupc
      refine ⟨u,Steps.of_eq hst (by omega) (by omega),hupc,?_,?_⟩
      · rwa [hce] at hufr
      · intro b hcb hblt
        have hbc : b=c:=by omega
        subst hbc;exact hund
    | succ rem' =>
      rw [if_pos (by omega)] at hupc
      have hdig' : ∀ b < 22,ds.getD b 0 < 43 /\
          u.getMem (w (digBase+8*b))=w (ds.getD b 0):=by
        intro b hb
        refine ⟨(hdig b hb).1,(hufr _ ?_).trans (hdig b hb).2⟩
        intro r hr;rw [List.mem_singleton.mp hr]
        have hlt64 : digBase+8*b < 2 ^ 64:=by unfold MEMORY_BYTES at hdigHi;omega
        rw [w,bv_ofNat_toNat_of_lt hlt64]
        unfold slotA at hdigDisj ⊢;omega
      have hca':=cacheAt_keep_slot (by omega) hufr hca
      obtain ⟨t,hst2,htpc,htfr,htnd⟩ :=
        ih (c+1) u (by omega) (by omega) hupc hu10 hu11 hu12 hu13 hu14 hu15 hu16 hdig' hca'
      have hfrAll : MemEqOutside [(slotA (111+c),slotA 133)] s t :=
        (memEqOutside_grow le_rfl (by unfold slotA;omega) hufr).trans
          (memEqOutside_grow (by unfold slotA;omega) le_rfl htfr)
      refine ⟨t,Steps.of_eq (hst.trans hst2) (by omega) (by omega),htpc,hfrAll,?_⟩
      intro b hcb hblt
      by_cases hbc : b=c
      · subst hbc
        exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) htfr hund
      · exact htnd b (by omega) hblt
private theorem recordAt_bounds {l : Fin 3} {k : Nat} (hk : k < 26) :
    (Retry.recordAt l k+8) % 8=0 /\
    Retry.recordAt l k+8+8*htL (l.val+1) ≤ MEMORY_BYTES /\
    slotA 133 ≤ Retry.recordAt l k+8:=by
  have hroom:=Retry.record_room (i:=k) (by omega)
  have h1:=hroom.1
  have h2:=hroom.2.1
  have h3:=hroom.2.2.1
  have h4:=hroom.2.2.2.1
  have h5:=hroom.2.2.2.2.1 l l.isLt
  have h6:=hroom.2.2.2.2.2.1
  have h7:=hroom.2.2.2.2.2.2
  have hrecLo : 0xb80000 ≤ Retry.recordAt l k:=by
    unfold Retry.recordAt Retry.base SFit.retry;omega
  have hrecHi : Retry.recordAt l k+8*(1+htL (l.val+1)) ≤ 0xeda000:=by
    have hstep : Retry.recordAt (l.val+1) k ≤ Retry.recordAt 3 k:=by
      unfold Retry.recordAt;fin_cases l <;> omega
    omega
  refine ⟨?_,?_,?_⟩
  · unfold Retry.recordAt Retry.base SFit.retry;omega
  · unfold MEMORY_BYTES;omega
  · unfold slotA;omega
private theorem winAt_digits {s : MachineState} {l : Fin 3} {k tree : Nat} {win : Selected}
    (hw : Retry.WinAt s l k tree win) :
    ∀ b < htL (l.val+1),win.word.getD b 0 < htW (l.val+1) /\
      s.getMem (w (Retry.recordAt l k+8+8*b))=w (win.word.getD b 0):=by
  intro b hb
  obtain ⟨h1,h2⟩:=hw.digit b hb
  refine ⟨h1,?_⟩
  rw [show Retry.recordAt l k+8+8*b=Retry.recordAt l k+8*(1+b) by omega]
  exact h2
private theorem wotsOK0_lt {ds : List Nat} (hok : ZeroWord ds) :
    ∀ b < htL 0,ds.getD b 0 < htW 0:=by
  intro b hb
  have hv : ds.getD b 0 < S54F.Row.SelectorClip.r.width b:=hok.2.1.1 b hb
  have hw : S54F.Row.SelectorClip.r.width b ≤ htW 0:=by
    unfold S54F.Row.width
    have hlay : htW (S54F.Row.SelectorClip.r.layer : Nat)=htW 0:=rfl
    rw [hlay];omega
  omega
private theorem mem_frame_out {s t : MachineState} {lo hi : Nat} {a : Nat}
    (hfr : MemEqOutside [(slotA lo,slotA hi)] s t) (hlo : 47 ≤ lo) (hhi : hi ≤ 133)
    (ha64 : a < 2 ^ 64) (hout : a < slotA 47 \/ slotA 133 ≤ a) :
    t.getMem (w a)=s.getMem (w a):=by
  apply hfr
  intro r hr;rw [List.mem_singleton.mp hr]
  rw [w,bv_ofNat_toNat_of_lt ha64]
  unfold slotA at hout ⊢;omega
private theorem chains_getD_open (p : HTPos) (l : Nat) (win : Selected) (a : Active)
    (ds : List Nat) {b : Nat} (hb : b < htL l) :
    (PairedVerify.NewRow.openLayer p l win a ds).chains.getD b 0 =
      (a.getD b []).getD ((PairedVerify.row l).width b - 1 - ds.getD b 0) 0:=by
  simp [PairedVerify.NewRow.openLayer,List.getD_eq_getElem?_getD,hb]
private theorem chains_getD_top (p : HTPos) (top : Scheme.Top) (ds : List Nat)
    {b : Nat} (hb : b < htL 3) :
    (topLayer p top ds).chains.getD b 0 =
      Sparse.read (top.cache.getD (p.leafAt 3) []) b (42 - ds.getD b 0):=by
  have hw : htWidth 3 b - 1=42:=by unfold htWidth htW htCut;simp
  simp [topLayer,List.getD_eq_getElem?_getD,hb,hw]
end RvsChains
theorem chains_words : chainsCode=Sr.UO.Retry.chainsWords.take 80:=by decide
theorem chains_run {im : Image} (hc : CodeAt im 0x20f8 chainsCode) : ChainsSpec im:=by
  open RvsChains in
  intro p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds hret hpc hwdig hwok
  obtain ⟨k0,hk0,hptr0,hwin0⟩:=hret.zero.record
  obtain ⟨k1,hk1,hptr1,hwin1⟩:=hret.one.record
  obtain ⟨k2,hk2,hptr2,hwin2⟩:=hret.two.record
  have hst0a:=blk bL0 hc (by decide) hpc trivial
  set s0a:=bL0.res.toState s
  have hs0a_pc : s0a.pc=pcC 56:=by simp only [s0a,Result.toState,SymState.toState_pc,bL0.res,E.eval];decide
  have hst0z:=blk bActZero hc (by decide) hs0a_pc trivial
  set s0:=bActZero.res.toState s0a
  have hs0_mem : ∀ q,s0.getMem q=s.getMem q:=fun _ => rfl
  have hdig0 : ∀ b < htL 0,ds.getD b 0 < htW 0 /\
      s0.getMem (w (0x1260+8*b))=w (ds.getD b 0):=by
    intro b hb
    refine ⟨wotsOK0_lt hwok b hb,?_⟩
    rw [hs0_mem,show w (0x1260+8*b)=ADDR_WOTS_DIGS+w (8*b) from (bv_ofNat_add _ _).symm]
    exact hwdig b hb
  obtain ⟨s1,hst0b,hs1_pc,hs1_10,hs1_11,hs1_17,hs1_31,hs1_fr,hs1_nd0⟩ :=
    copyActive_loop hc 0 (digBase:=0x1260) (ds:=ds) (retPC:=pcC 11)
      (by decide) (by decide) (by unfold slotA;decide) (by decide)
      21 0 s0 (by decide) (by decide)
      (by simp only [s0,Result.toState,SymState.toState_pc,bActZero.res,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval])
      (by simp only [s0,Result.toState,SymState.toState_getReg,bActZero.res,RegFile.get,E.eval])
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval];decide)
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval])
      (by simp only [s0,s0a,Result.toState,SymState.toState_getReg,bActZero.res,bL0.res,RegFile.get,E.eval])
      hdig0 (recorded_keep_slot (s:=s) (t:=s0) (lo:=47) (hi:=47) (by decide)
        (fun _ _ => rfl) hret.zero.trace)
  have hfr01 : MemEqOutside [(slotA 47,slotA 68)] s s1:=hs1_fr
  have hst1a:=blk bL1 hc (by decide) hs1_pc (by simp only [Result.obligs,bL1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs1_17];decide)
  set s1a:=bL1.res.toState s1
  have hs1a_pc : s1a.pc=pcC 55:=by simp only [s1a,Result.toState,SymState.toState_pc,bL1.res,E.eval];decide
  have hst1p:=blk bActPre hc (by decide) hs1a_pc trivial
  set s1p:=bActPre.res.toState s1a
  have hs1p_pc : s1p.pc=pcC 56:=by simp only [s1p,Result.toState,SymState.toState_pc,bActPre.res,E.eval];decide
  have hst1z:=blk bActZero hc (by decide) hs1p_pc trivial
  set s1':=bActZero.res.toState s1p
  have hs1'_mem : ∀ q,s1'.getMem q=s1.getMem q:=fun _ => rfl
  have hptr0_s1 : s1.getMem 0x1a048#64=w (Retry.recordAt 0 k0) :=
    (mem_frame_out hfr01 (by decide) (by decide) (by decide) (by unfold slotA;decide)).trans hptr0
  obtain ⟨hr0Al,hr0Hi,hr0Disj⟩:=recordAt_bounds (l:=0) hk0
  have hdig1 : ∀ b < htL 1,w0.word.getD b 0 < htW 1 /\
      s1'.getMem (w (Retry.recordAt 0 k0+8+8*b))=w (w0.word.getD b 0):=by
    intro b hb
    obtain ⟨h1,h2⟩:=winAt_digits (l:=0) hwin0 b hb
    refine ⟨h1,?_⟩
    rw [hs1'_mem]
    change b < 22 at hb
    change Retry.recordAt 0 k0+8+8*22 ≤ MEMORY_BYTES at hr0Hi
    change slotA 133 ≤ Retry.recordAt 0 k0+8 at hr0Disj
    exact (mem_frame_out hfr01 (by decide) (by decide)
      (by unfold MEMORY_BYTES at hr0Hi;omega) (Or.inr (by omega))).trans h2
  have hrec1 : Fold91.Trace.Recorded (Winner.layer 1) (gd.pos.leafAt 1) a1 s1' :=
    recorded_keep_slot (by decide) hfr01 hret.one.trace
  obtain ⟨s2,hst1b,hs2_pc,hs2_10,hs2_11,hs2_17,hs2_31,hs2_fr,hs2_nd1⟩ :=
    copyActive_loop hc 1 (digBase:=Retry.recordAt 0 k0+8) (ds:=w0.word) (retPC:=pcC 16)
      hr0Al hr0Hi (Or.inr hr0Disj) (by decide)
      22 0 s1' (by decide) (by decide)
      (by simp only [s1',Result.toState,SymState.toState_pc,bActZero.res,E.eval];decide)
      (by simp only [s1',s1p,s1a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL1.res,RegFile.get,E.eval];decide)
      hs1_10 hs1_11
      (by simp only [s1',s1p,s1a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL1.res,RegFile.get,E.eval,
            BinOp.eval,hs1_17,show (0x1a000#64 : Word)+72#64=0x1a048#64 from rfl,hptr0_s1,w,bv_ofNat_add])
      (by simp only [s1',Result.toState,SymState.toState_getReg,bActZero.res,RegFile.get,E.eval])
      (by simp only [s1',s1p,s1a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL1.res,RegFile.get,E.eval];decide)
      (by simp only [s1',s1p,s1a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL1.res,RegFile.get,E.eval];decide)
      (by simp only [s1',s1p,s1a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL1.res,RegFile.get,E.eval];decide)
      hs1_17 hs1_31
      hdig1 hrec1
  have hfr02 : MemEqOutside [(slotA 47,slotA 90)] s s2 :=
    (memEqOutside_grow le_rfl (by unfold slotA;decide) hfr01).trans
      (memEqOutside_grow (by unfold slotA;decide) le_rfl hs2_fr)
  have hst2a:=blk bL2 hc (by decide) hs2_pc (by simp only [Result.obligs,bL2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs2_17];decide)
  set s2a:=bL2.res.toState s2
  have hs2a_pc : s2a.pc=pcC 55:=by simp only [s2a,Result.toState,SymState.toState_pc,bL2.res,E.eval];decide
  have hst2p:=blk bActPre hc (by decide) hs2a_pc trivial
  set s2p:=bActPre.res.toState s2a
  have hs2p_pc : s2p.pc=pcC 56:=by simp only [s2p,Result.toState,SymState.toState_pc,bActPre.res,E.eval];decide
  have hst2z:=blk bActZero hc (by decide) hs2p_pc trivial
  set s2':=bActZero.res.toState s2p
  have hs2'_mem : ∀ q,s2'.getMem q=s2.getMem q:=fun _ => rfl
  have hptr1_s2 : s2.getMem 0x1a050#64=w (Retry.recordAt 1 k1) :=
    (mem_frame_out hfr02 (by decide) (by decide) (by decide) (by unfold slotA;decide)).trans hptr1
  obtain ⟨hr1Al,hr1Hi,hr1Disj⟩:=recordAt_bounds (l:=1) hk1
  have hdig2 : ∀ b < htL 2,w1.word.getD b 0 < htW 2 /\
      s2'.getMem (w (Retry.recordAt 1 k1+8+8*b))=w (w1.word.getD b 0):=by
    intro b hb
    obtain ⟨h1,h2⟩:=winAt_digits (l:=1) hwin1 b hb
    refine ⟨h1,?_⟩
    rw [hs2'_mem]
    change b < 21 at hb
    change Retry.recordAt 1 k1+8+8*21 ≤ MEMORY_BYTES at hr1Hi
    change slotA 133 ≤ Retry.recordAt 1 k1+8 at hr1Disj
    exact (mem_frame_out hfr02 (by decide) (by decide)
      (by unfold MEMORY_BYTES at hr1Hi;omega) (Or.inr (by omega))).trans h2
  have hrec2 : Fold91.Trace.Recorded (Winner.layer 2) (gd.pos.leafAt 2) a2 s2' :=
    recorded_keep_slot (by decide) hfr02 hret.two.trace
  obtain ⟨s3,hst2b,hs3_pc,hs3_10,_,hs3_17,_,hs3_fr,hs3_nd2⟩ :=
    copyActive_loop hc 2 (digBase:=Retry.recordAt 1 k1+8) (ds:=w1.word) (retPC:=pcC 21)
      hr1Al hr1Hi (Or.inr hr1Disj) (by decide)
      21 0 s2' (by decide) (by decide)
      (by simp only [s2',Result.toState,SymState.toState_pc,bActZero.res,E.eval];decide)
      (by simp only [s2',s2p,s2a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL2.res,RegFile.get,E.eval];decide)
      hs2_10 hs2_11
      (by simp only [s2',s2p,s2a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL2.res,RegFile.get,E.eval,
            BinOp.eval,hs2_17,show (0x1a000#64 : Word)+80#64=0x1a050#64 from rfl,hptr1_s2,w,bv_ofNat_add])
      (by simp only [s2',Result.toState,SymState.toState_getReg,bActZero.res,RegFile.get,E.eval])
      (by simp only [s2',s2p,s2a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL2.res,RegFile.get,E.eval];decide)
      (by simp only [s2',s2p,s2a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL2.res,RegFile.get,E.eval];decide)
      (by simp only [s2',s2p,s2a,Result.toState,SymState.toState_getReg,bActZero.res,bActPre.res,bL2.res,RegFile.get,E.eval];decide)
      hs2_17 hs2_31
      hdig2 hrec2
  have hfr03 : MemEqOutside [(slotA 47,slotA 111)] s s3 :=
    (memEqOutside_grow le_rfl (by unfold slotA;decide) hfr02).trans
      (memEqOutside_grow (by unfold slotA;decide) le_rfl hs3_fr)
  have hst3a:=blk bL3Init hc (by decide) hs3_pc (by simp only [Result.obligs,bL3Init.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs3_17];decide)
  set s3':=bL3Init.res.toState s3
  have hs3'_mem : ∀ q,s3'.getMem q=s3.getMem q:=fun _ => rfl
  have hlf3 : gd.pos.leafAt 3 < 412:=gd.pos.lf3.isLt
  have hlf3_s3 : s3.getMem 0x1100#64=w (gd.pos.leafAt 3) :=
    (mem_frame_out hfr03 (by decide) (by decide) (by decide) (by unfold slotA;decide)).trans
      (hret.digest.leaf 3 (by decide))
  have hptr2_s3 : s3.getMem 0x1a058#64=w (Retry.recordAt 2 k2) :=
    (mem_frame_out hfr03 (by decide) (by decide) (by decide) (by unfold slotA;decide)).trans hptr2
  obtain ⟨hr2Al,hr2Hi,hr2Disj⟩:=recordAt_bounds (l:=2) hk2
  have hdig3 : ∀ b < 22,w2.word.getD b 0 < 43 /\
      s3'.getMem (w (Retry.recordAt 2 k2+8+8*b))=w (w2.word.getD b 0):=by
    intro b hb
    obtain ⟨h1,h2⟩:=winAt_digits (l:=2) hwin2 b hb
    refine ⟨h1,?_⟩
    rw [hs3'_mem]
    change Retry.recordAt 2 k2+8+8*22 ≤ MEMORY_BYTES at hr2Hi
    change slotA 133 ≤ Retry.recordAt 2 k2+8 at hr2Disj
    exact (mem_frame_out hfr03 (by decide) (by decide)
      (by unfold MEMORY_BYTES at hr2Hi;omega) (Or.inr (by omega))).trans h2
  have hca3 : Fold91.Trace.TopLoop.CacheAt s3' top.cache :=
    cacheAt_keep_slot (by decide) hfr03 hret.saved.saves
  have hmul946 : w (gd.pos.leafAt 3)*946#64=w (gd.pos.leafAt 3*946+0*43):=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul,w,bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by decide : 946 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3*946+0*43 < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mul,Nat.add_zero]
  obtain ⟨s4,hst3b,hs4_pc,hs4_fr,hs4_nd3⟩ :=
    t3_loop hc hlf3 hr2Al hr2Hi hr2Disj 22 0 s3' (by decide) (by decide)
      (by simp only [s3',Result.toState,SymState.toState_pc,bL3Init.res,E.eval];decide)
      hs3_10
      (by simp only [s3',Result.toState,SymState.toState_getReg,bL3Init.res,RegFile.get,E.eval,
            BinOp.eval,hlf3_s3];exact hmul946)
      (by simp only [s3',Result.toState,SymState.toState_getReg,bL3Init.res,RegFile.get,E.eval,
            BinOp.eval,hs3_17,show (0x1a000#64 : Word)+88#64=0x1a058#64 from rfl,hptr2_s3,w,bv_ofNat_add];rfl)
      (by simp only [s3',Result.toState,SymState.toState_getReg,bL3Init.res,RegFile.get,E.eval])
      (by simp only [s3',Result.toState,SymState.toState_getReg,bL3Init.res,RegFile.get,E.eval])
      (by simp only [s3',Result.toState,SymState.toState_getReg,bL3Init.res,RegFile.get,E.eval])
      (by simp only [s3',Result.toState,SymState.toState_getReg,bL3Init.res,RegFile.get,E.eval];decide)
      hdig3 hca3
  have hstEx:=blk bExit hc (by decide) hs4_pc trivial
  set t:=bExit.res.toState s4
  have ht_pc : t.pc=0x3ff4#64:=by
    simp only [t,Result.toState,SymState.toState_pc,bExit.res,E.eval]
  have hfr14 : MemEqOutside [(slotA 68,slotA 133)] s1 s4 :=
    (memEqOutside_grow le_rfl (by unfold slotA;decide) hs2_fr).trans
      ((memEqOutside_grow (by unfold slotA;decide) (by unfold slotA;decide) hs3_fr).trans
        (memEqOutside_grow (by unfold slotA;decide) le_rfl hs4_fr))
  have hfr24 : MemEqOutside [(slotA 90,slotA 133)] s2 s4 :=
    (memEqOutside_grow le_rfl (by unfold slotA;decide) hs3_fr).trans
      (memEqOutside_grow (by unfold slotA;decide) le_rfl hs4_fr)
  have hfrAll : MemEqOutside [(slotA 47,slotA 133)] s t :=
    (memEqOutside_grow le_rfl (by unfold slotA;decide) hfr03).trans
      (memEqOutside_grow (by unfold slotA;decide) le_rfl hs4_fr)
  have hfrOut : MemEqOutside chainWrites s t :=
    hfrAll.mono fun q hq r hr => by
      rw [List.mem_singleton.mp hr]
      exact hq _ (List.mem_cons_self ..)
  have hstepsAll : Steps im s 1933 2320 t :=
    Steps.of_eq
      ((((((((((hst0a.trans hst0z).trans hst0b).trans hst1a).trans hst1p).trans hst1z).trans
        hst1b).trans hst2a).trans hst2p).trans hst2z).trans hst2b |>.trans hst3a |>.trans hst3b |>.trans hstEx)
      (by simp [bL0.res,bL1.res,bL2.res,bL3Init.res,bExit.res,bActPre.res,bActZero.res])
      (by simp [bL0.res,bL1.res,bL2.res,bL3Init.res,bExit.res,bActPre.res,bActZero.res])
  refine ⟨t,1933,2320,by decide,by decide,hstepsAll,ht_pc,hfrOut,?_⟩
  intro l hl b hb
  interval_cases l
  · change b < 21 at hb
    change NodeAt t (w (slotA (47+b))) ((PairedVerify.NewRow.openLayer gd.pos 0 w0 a0 ds).chains.getD b 0)
    rw [chains_getD_open gd.pos 0 w0 a0 ds hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hfr14
      (hs1_nd0 b (Nat.zero_le _) hb)
  · change b < 22 at hb
    change NodeAt t (w (slotA (68+b))) ((PairedVerify.NewRow.openLayer gd.pos 1 w1 a1 w0.word).chains.getD b 0)
    rw [chains_getD_open gd.pos 1 w1 a1 w0.word hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hfr24
      (hs2_nd1 b (Nat.zero_le _) hb)
  · change b < 21 at hb
    change NodeAt t (w (slotA (90+b))) ((PairedVerify.NewRow.openLayer gd.pos 2 w2 a2 w1.word).chains.getD b 0)
    rw [chains_getD_open gd.pos 2 w2 a2 w1.word hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hs4_fr
      (hs3_nd2 b (Nat.zero_le _) hb)
  · change b < 22 at hb
    change NodeAt t (w (slotA (111+b))) ((topLayer gd.pos top w2.word).chains.getD b 0)
    rw [chains_getD_top gd.pos top w2.word hb]
    exact hs4_nd3 b (Nat.zero_le _) hb
theorem chains_run_at {im : Image} (hc : CodeAt im 0x20f8 Sr.UO.Retry.chainsWords) : ChainsSpec im :=
  chains_run (by rw [chains_words]; exact CodeAt.sub hc 0 80 (by decide))
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
