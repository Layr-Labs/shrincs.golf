import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Unpack
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.PathP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
abbrev wd (N P : Nat) : Word := BitVec.ofNat 64 (N / 2 ^ P)
theorem wd_bit (N P i : Nat) : (wd N P).getLsbD i = (decide (i < 64) && N.testBit (P + i)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.add_comm]
theorem funnel (N P : Nat) : wd N (64 * (P / 64)) >>> (P % 64) ||| (wd N (64 * (P / 64) + 64) <<< 1) <<< (63 - P % 64) = wd N P := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, wd_bit, hi, decide_true, Bool.true_and]
  by_cases h : P % 64 + i < 64
  · have h2 : i < 63 - P % 64 ∨ i - (63 - P % 64) < 1 := by omega
    rw [show 64 * (P / 64) + (P % 64 + i) = P + i by omega]
    rcases h2 with h2 | h2 <;> simp [h, h2]
  · have h1 : ¬ i < 63 - P % 64 := by omega
    have h2 : ¬ i - (63 - P % 64) < 1 := by omega
    have h3 : i - (63 - P % 64) < 64 := by omega
    have h4 : i - (63 - P % 64) - 1 < 64 := by omega
    rw [show 64 * (P / 64) + 64 + (i - (63 - P % 64) - 1) = P + i by omega]
    simp [h, h1, h2, h3, h4]
def row (a b : Nat) : List Nat := (List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
  (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
    mBit l (if j + 1 = 1 then htHeight l - 1 else htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))
theorem sh_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide
theorem slotBits_eq (p : HTPos) : slotBits p = row (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have e : ∀ l < 4, shallow l (p.leafAt l) = if l = 1 then shallow 1 p.lf1.val else if l = 3 then shallow 3 p.lf3.val else 0 := by
    intro l hl
    interval_cases l
    exacts [h0, rfl, h2, rfl]
  unfold slotBits row
  refine congrArg₂ _ rfl ?_
  refine List.flatMap_congr fun l hl => ?_
  have hl4 := List.mem_range.mp hl
  simp only [layLen, layBits, pathLen, e l hl4, Nat.succ_ne_zero, if_false]
def offs (a b j : Nat) : Nat := (((row a b).take j).map fun x => 120 - x).sum
theorem slotOff_eq (p : HTPos) (j : Nat) : slotOff p j = offs (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) j := by rw [slotOff, slotBits_eq]; rfl
end ShrincsGolfCandidate.S2769.Machine.PathP
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
local notation "W6" => BitVec.ofNat 64
local notation "BN" => bv_ofNat_toNat_of_lt
local notation "RG" => Result.toState_getReg
local notation "RP" => Result.toState_pc
local notation "MS" => MachineState
local notation "SV" => Steps verifyImage
local notation "BTO" => BitVec.toNat_ofNat
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => MachineState.getReg_setPC
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
private def route (p : HTPos) : Fin 4:=⟨p.flags,(slot_mod_spec p).1⟩
private def PathDigits (s : MS) (p : ParsedSig) :=
  ∀ i : Fin N_MERKLE,s.getMem (W6 (0x4000+8*(143+i.val)))=W6 (p.hi i)
private def cursor (i : Nat) : Word:=W6 (0x3000+32*i)
private def routeMask (f : Fin 4) : Nat:=3*(1+(1 - f.val % 2)+2*(1 - f.val / 2))
private abbrev SKIP_MASK : Nat:=0x21111080
private def slotActive (f : Fin 4) (t : Nat) : Bool :=
  let b:=(pathDisk.getD t 0#8).toNat
  if b<128 then true else ((routeMask f) >>> (b % 64)) % 2 == 1
private def slotEffByte (t : Nat) : Nat :=
  let b:=(pathDisk.getD t 0#8).toNat
  if b<128 then b else 5
private def nextA7 (c : Nat) : Nat :=
  let c1:=c+1
  c1+(SKIP_MASK >>> c1) % 2
private def simState (f : Fin 4) : Nat→Nat × Nat
  | 0 => (0,0)
  | t+1 =>
    let (i,c):=simState f t
    if slotActive f t then
      let eb:=slotEffByte t
      if eb / 16=0 then (i+1,nextA7 c) else (i+1,c)
    else (i,c)
private def iterSteps (f : Fin 4) (t : Nat) : Nat :=
  let b:=(pathDisk.getD t 0#8).toNat
  if b<128 then
    if b / 16=0 then 3+7+6+40+2
    else if t=0 then 3+7+3+40+2
    else 3+7+2+40+2
  else if slotActive f t then 3+3+1+7+6+40+2
  else 3+3+2
private def iterCyc (f : Fin 4) (t : Nat) : Nat :=
  iterSteps f t+if slotActive f t then 12 else 0
private def simSteps (f : Fin 4) : Nat→Nat
  | 0 => 0
  | t+1 => simSteps f t+iterSteps f t
private def simCyc (f : Fin 4) : Nat→Nat
  | 0 => 0
  | t+1 => simCyc f t+iterCyc f t
private theorem sim_end : ∀ f : Fin 4,
    (simState f 38).1=36∧simSteps f 38≤2531∧simCyc f 38≤2531:=by
  decide +kernel
private theorem sim_le : ∀ (f : Fin 4) (t : Fin 39),(simState f t.val).1≤36:=by
  decide +kernel
private theorem sim_active_props : ∀ (f : Fin 4) (t : Fin 38),
    slotActive f t.val=true →
      let (i,c):=simState f t.val
      let eb:=slotEffByte t.val
      let b:=eb % 16
      let mi:=eb / 16
      let m:=(pathDisk.getD (38+mi) 0#8).toNat
      let didx:=if mi=0 then c+4 else if t.val=0 then 0 else t.val - 2
      i<36∧mi<6∧b≤10∧(mi=0→c<32) ∧
      120 - b=pathWidth f i ∧
      m*2 ^ b=(routeMods f).getD i 1 ∧
      didx=(routeDigitIndices f).getD i 0 ∧
      0<m*2 ^ b∧m*2 ^ b<2 ^ 64 ∧
      pathOff f (i+1)=pathOff f i+(120 - b):=by
  decide +kernel
private theorem pathOff_zero (f : Fin 4) : pathOff f 0 - 16384=300:=by
  fin_cases f <;> decide +kernel
private theorem align_f90 : ∀ k : Fin 48,
    alignToDword (W6 (0xf90+k.val))=W6 (0xf90+8*(k.val / 8)):=by
  decide
private theorem byte_of_pathDisk : ∀ k : Fin 48,
    extractByte (bytesToWordLE ((pathDisk.drop (8*(k.val / 8))).take 8))
      (byteOffset (W6 (0xf90+k.val)))=pathDisk.getD k.val 0#8:=by
  decide +kernel
private theorem pathDisk_byte {s : MS} (h : DataAt pathDisk 0xf90 s) {k : Nat} (hk : k<48) :
    s.getByte (W6 (0xf90+k))=pathDisk.getD k 0#8:=by
  unfold MachineState.getByte
  rw [align_f90 ⟨k,hk⟩,h (k / 8) (by rw [pathDisk_length]; om)]
  exact byte_of_pathDisk ⟨k,hk⟩
private theorem step_lb_one {s : MS} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch verifyImage s=some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1+signExtend12 off) 1=true) :
    SV s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).signExtend 64)).setPC (s.pc+4#64)):=by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).signExtend 64)).setPC (s.pc+4#64)):=by
    rw [classify_sound (m:=.load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec,hv,LoadKind.read,LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)
private theorem step_lbu_one {s : MS} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch verifyImage s=some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1+signExtend12 off) 1=true) :
    SV s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).zeroExtend 64)).setPC (s.pc+4#64)):=by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1+signExtend12 off)).zeroExtend 64)).setPC (s.pc+4#64)):=by
    rw [classify_sound (m:=.load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec,hv,LoadKind.read,LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)
private abbrev plSlice (k n : Nat) : List (BitVec 32):=(pathLoopCode.drop k).take n
private theorem codeAt_pl (k n : Nat) (h : k+n≤64) (p : Word)
    (hp : VF_PC_path_slots+W6 (4*k)=p) : CodeAt verifyImage p (plSlice k n):=by
  have hc:=CodeAt.sub codeAt_pathLoop k n (by rw [pathLoopCode_length]; exact h)
  rwa [hp] at hc
shrincs_block setupB     :=symRun {} (plSlice 0 18)  0x22ac#64 18
shrincs_block fetchAddB  :=symRun {} (plSlice 18 1)  0x22f4#64 1
shrincs_block fetchBrB   :=symRun {} (plSlice 20 1)  0x22fc#64 1
shrincs_block condB      :=symRun {} (plSlice 21 3)  0x2300#64 3
shrincs_block condTakeB  :=symRun {} (plSlice 24 1)  0x230c#64 1
shrincs_block uncondPreB :=symRun {} (plSlice 25 2)  0x2310#64 2
shrincs_block uncondPostB:=symRun {} (plSlice 28 4)  0x231c#64 4
shrincs_block m1B        :=symRun {} (plSlice 32 6)  0x232c#64 6
shrincs_block mgtB       :=symRun {} (plSlice 38 2)  0x2344#64 2
shrincs_block mgtZeroB   :=symRun {} (plSlice 40 1)  0x234c#64 1
shrincs_block coreLoadB  :=follow {} 0x2350#64 (plSlice 41 4) SymState.init [(0x21d0#64,vfFunnel),(0x2360#64,plSlice 45 7)]
shrincs_block coreMulB   :=follow {} 0x237c#64 (plSlice 52 1) SymState.init [(mulPC,mulBody),(0x2380#64,plSlice 53 7)]
shrincs_block nextB      :=symRun {} (plSlice 60 2)  0x239c#64 2
shrincs_block retB       :=symRun {} (plSlice 62 2)  0x23a4#64 2
private def loopClob : List Reg :=
  [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x21,.x28]
private def allPathClob : List Reg :=
  [.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x21,.x28,.x29,.x30,.x31]
private theorem cursor_next (i : Nat) : cursor i+32#64=cursor (i+1):=by
  unfold cursor
  rw [show (32#64 : Word)=W6 32 from rfl,bv_ofNat_add]
  congr 1
private theorem keep_slot {s t : MS} {j v m : Nat}
    (h : SlotAt s (mnodeA j) v m) (hj : j<36)
    (keep : ∀ a : Word,a.toNat<mnodeA (j+1)→t.getMem a=s.getMem a) :
    SlotAt t (mnodeA j) v m:=by
  obtain ⟨hl,hh,hm,hr⟩:=h
  constructor <;> rw [keep] <;> first | assumption |
    (unfold mnodeA; rw [BN (by om)]; om)
private theorem path_store {s t : MS} {i v m : Nat} (hi : i<36)
    (hm : ∀ a,t.getMem a =
        if a=W6 (mnodeA i+24) then W6 (2 ^ 64 % m)
        else if a=W6 (mnodeA i+16) then W6 m
        else if a=W6 (mnodeA i+8) then W6 (v / 2 ^ 64)
        else if a=W6 (mnodeA i) then W6 v else s.getMem a) :
    SlotAt t (mnodeA i) v m ∧
      ∀ a : Word,a.toNat<mnodeA i ∨ mnodeA (i+1)≤a.toNat→t.getMem a=s.getMem a:=by
  have ha : mnodeA i<0x3520:=by unfold mnodeA; om
  have ne {j k : Nat} (hj : j≤24) (hk : k≤24) (hn : j ≠ k) :
      W6 (mnodeA i+j) ≠ W6 (mnodeA i+k):=by
    intro he
    have:=congrArg BitVec.toNat he
    rw [BN (by om),BN (by om)] at this
    omega
  constructor
  · have z (k : Nat) (hk : k≤24) (hp : 0<k) :
        W6 (mnodeA i) ≠ W6 (mnodeA i+k) :=
      ne (j:=0) (by dc) hk (by om)
    constructor <;> simp only [hm,if_true,z 24 (by dc) (by dc),z 16 (by dc) (by dc),
      z 8 (by dc) (by dc),ne (j:=8) (k:=24) (by dc) (by dc) (by dc),
      ne (j:=8) (k:=16) (by dc) (by dc) (by dc),
      ne (j:=16) (k:=24) (by dc) (by dc) (by dc),if_false]
  · intro a hout
    have : mnodeA (i+1)=mnodeA i+32:=by unfold mnodeA; om
    rw [hm,if_neg,if_neg,if_neg,if_neg] <;> rintro rfl <;>
      rw [BN (by om)] at hout <;> omega
private theorem neg_remu (m : Nat) (h0 : 0<m) (h1 : m<2 ^ 64) :
    rv64_remu (0#64 - W6 m) (W6 m)=W6 (2 ^ 64 % m):=by
  have hne : W6 m ≠ 0#64:=by
    intro he; have:=congrArg BitVec.toNat he; rw [BN h1] at this; change m=0 at this; om
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ hne,BitVec.toNat_sub,BN h1]
  have hz : (0#64 : Word).toNat=0:=rfl
  rw [hz]
  have hsub : (2 ^ 64 - m+0) % 2 ^ 64=2 ^ 64 - m:=by om
  rw [hsub]
  have hmod : (2 ^ 64 - m) % m=2 ^ 64 % m:=by
    have:=Nat.add_mod_right (2 ^ 64 - m) m
    rw [Nat.sub_add_cancel (by om)] at this
    exact this.symm
  rw [hmod,BN (Nat.lt_trans (Nat.mod_lt _ h0) h1)]
private theorem core_step {s : MS} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    {i : Nat} (hi : i<36)
    (hpc : s.pc=0x2350#64) (hs : readBuffer s 80 2753=raw) (hd : decodeSig raw=some sg)
    (h8 : s.getReg .x8=0xc50#64) (h9 : s.getReg .x9=0x4000#64)
    (h18 : s.getReg .x18=cursor i) (hg : PathDigits s sg)
    (h12 : s.getReg .x12=W6 (pathOff (route p) i - 16384))
    (h19 : s.getReg .x19=W6 (slotIndex p i))
    (h14 : s.getReg .x14=W6 (128 - slotWidth p i))
    (h28 : s.getReg .x28=W6 (slotMod p i)) :
    ∃ t,SV s 40 52 t∧t.pc=0x239c#64 ∧
      RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x18,.x19,.x21] s t ∧
      t.getReg .x18=cursor (i+1) ∧
      t.getReg .x12=W6 (pathOff (route p) (i+1) - 16384) ∧
      SlotAt t (mnodeA i) (slotBase p sg i) (slotMod p i) ∧
      ∀ a : Word,a.toNat<mnodeA i ∨ mnodeA (i+1)≤a.toNat→t.getMem a=s.getMem a:=by
  let off:=OFF_STREAM+slotOff p i
  let w:=slotWidth p i
  let idx:=slotIndex p i
  let m:=slotMod p i
  have hmodSpec:=slot_mod_spec p
  have hbits : slotBits p=routeBits (route p):=(route_layout p).2
  have hoff_eq : pathOff (route p) i=off:=by
    change OFF_STREAM+(((routeBits (route p)).take i).map (fun b => 120 - b)).sum=OFF_STREAM+slotOff p i
    unfold slotOff; rw [hbits]
  have hoff_next : pathOff (route p) (i+1)=off+w:=by
    have hlen : (slotBits p).length=36:=(stream_route p).1
    have hstep : slotOff p (i+1)=slotOff p i+slotWidth p i:=by
      simp only [slotOff,slotWidth,List.take_succ_eq_append_getElem (by om : i<(slotBits p).length),
        List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by om : i<(slotBits p).length),
        Option.getD_some]
    change OFF_STREAM+(((routeBits (route p)).take (i+1)).map (fun b => 120 - b)).sum=_
    rw [← hbits]; change OFF_STREAM+slotOff p (i+1)=_; rw [hstep]; om
  have hk : idx<N_MERKLE:=((slot_order_spec _ hmodSpec.1).1 _ hi).1
  have hidx36 : idx<36:=hk
  have hw : 64<w∧w<128:=by
    have:=slotBits_le p i; unfold w slotWidth; om
  have ho_lo : 16384≤off:=by change 16384≤16684+slotOff p i; om
  have ho_hi : off+w≤22024:=by
    have h:=slot_end p hi; change slotOff p i+slotWidth p i≤4136 at h
    change 16684+slotOff p i+slotWidth p i≤22024; om
  have hm_pos : 0<m:=(hmodSpec.2.2 i hi).1
  have hm_lt : m<2 ^ 64:=(slotMod_le p hi).trans_lt (by dc)
  have h12' : s.getReg .x12=W6 (off - 16384):=hoff_eq ▸ h12
  have hdigAddr : (s.getReg .x9+s.getReg .x19 <<< ((3#64 : Word).toNat % 64))+1144#64 =
      W6 (0x4000+8*(143+idx)):=by
    rw [h9,h19]; apply BitVec.eq_of_toNat_eq
    have : ∀ k : Fin 36,
        ((0x4000#64+W6 k.val <<< ((3#64 : Word).toNat % 64))+1144#64).toNat =
        (W6 (0x4000+8*(143+k.val))).toNat:=by dc
    exact this ⟨idx,hidx36⟩
  have hbase : s.getReg .x8+(s.getReg .x12 >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64) =
      W6 (1104+8*(off / 64)):=by
    rw [h8,h12']; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BTO]
    rw [NML (show off - 16384<2 ^ 64 by om),
        show (6 % 64 : Nat)=6 from rfl,show (3 % 64 : Nat)=3 from rfl,
        Nat.shiftRight_eq_div_pow,show (off - 16384) / 2 ^ 6=off / 64 - 256 by om,
        Nat.shiftLeft_eq,NML (show (off / 64 - 256)*2 ^ 3<2 ^ 64 by om)]
    omega
  have hs0 : (s.getReg .x8+(s.getReg .x12 >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64))+18446744073709550592#64 =
      W6 (80+8*(off / 64)):=by
    rw [hbase]; apply BitVec.eq_of_toNat_eq
    have h0 : (18446744073709550592#64 : Word).toNat = 2^64 - 1024 := rfl
    rw [BitVec.toNat_add, BN (by om), h0, BN (by om)]; omega
  have hs1 : (s.getReg .x8+(s.getReg .x12 >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64))+18446744073709550600#64 =
      W6 (80+8*(off / 64+1)):=by
    rw [hbase]; apply BitVec.eq_of_toNat_eq
    have h1 : (18446744073709550600#64 : Word).toNat = 2^64 - 1016 := rfl
    rw [BitVec.toNat_add, BN (by om), h1, BN (by om)]; omega
  have hs2 : (s.getReg .x8+(s.getReg .x12 >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64))+18446744073709550608#64 =
      W6 (80+8*(off / 64+2)):=by
    rw [hbase]; apply BitVec.eq_of_toNat_eq
    have h2 : (18446744073709550608#64 : Word).toNat = 2^64 - 1008 := rfl
    rw [BitVec.toNat_add, BN (by om), h2, BN (by om)]; omega
  have hoblL : coreLoadB.res.obligs s:=by
    simp only [Result.obligs,coreLoadB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      hs2,hs1,hs0,hdigAddr]
    exact ⟨accessValid_of_align8 (by om) (by unfold MEMORY_BYTES; om),
      accessValid_of_align8 (by om) (by unfold MEMORY_BYTES; om),
      accessValid_of_align8 (by om) (by unfold MEMORY_BYTES; om),
      accessValid_of_align8 (by om) (by unfold MEMORY_BYTES; om)⟩
  set u:=coreLoadB.res.toState s
  have hstL : SV s 27 27 u :=
    follow_run coreLoadB (codeAt_pl 41 4 (by dc) _ (by dc))
      ⟨codeAt_vfFunnel, codeAt_pl 45 7 (by dc) _ (by dc), trivial⟩ s hpc hoblL
  have hu_m : ∀ a,u.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  have hu_r : RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13,.x16,.x19,.x21] s u:=SymState.regsPreserved rfl s _
  have hsh : (W6 (off - 16384)).toNat % 64=off % 64:=by
    rw [BN (by om)]; om
  have hinv : (W6 (off - 16384) ^^^ 63#64).toNat % 64=63 - off % 64:=by
    have hlt : off % 64<64:=Nat.mod_lt _ (by dc)
    have heq : (W6 (off - 16384) ^^^ 63#64).toNat % 64 = (W6 (off % 64) ^^^ 63#64).toNat % 64 := by
      have h1 : (W6 (off - 16384) ^^^ 63#64).toNat % 64 = ((off - 16384) ^^^ 63) % 64 := by
        rw [BitVec.toNat_xor, BN (by om), show (63#64 : Word).toNat = 63 from rfl]
      have h2 : (W6 (off % 64) ^^^ 63#64).toNat % 64 = ((off % 64) ^^^ 63) % 64 := by
        rw [BitVec.toNat_xor, BN (by om), show (63#64 : Word).toNat = 63 from rfl]
      rw [h1, h2]
      have hmod : (off - 16384) % 64 = off % 64 := by omega
      have hxor : ∀ a b : Nat, (a ^^^ b) % 64 = ((a % 64) ^^^ (b % 64)) % 64 := fun a b => by
        rw [← Nat.and_two_pow_sub_one_eq_mod _ 6, ← Nat.and_two_pow_sub_one_eq_mod _ 6,
            ← Nat.and_two_pow_sub_one_eq_mod _ 6, ← Nat.and_two_pow_sub_one_eq_mod _ 6]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_xor]
        cases (2^6 - 1).testBit k <;> simp
      rw [hxor (off - 16384) 63, hxor (off % 64) 63, hmod, Nat.mod_mod]
    rw [heq]
    have : ∀ x : Fin 64,(W6 x.val ^^^ 63#64).toNat % 64=63 - x.val:=by dc
    exact this ⟨off % 64,hlt⟩
  have hsh128 : (128#64 - W6 (128 - w)).toNat % 64=w - 64:=by
    rw [BitVec.toNat_sub,BN (by om)]
    change (2 ^ 64 - (128 - w)+128) % 2 ^ 64 % 64=w - 64; om
  have h14sh : (W6 (128 - w)).toNat % 64=128 - w:=by
    rw [BN (by om)]; om
  have hdig : s.getMem ((s.getReg .x9+s.getReg .x19 <<< ((3#64 : Word).toNat % 64))+1144#64) =
      W6 (sg.hi ⟨idx,hk⟩):=by
    rw [hdigAddr]; exact hg ⟨idx,hk⟩
  obtain ⟨hppLo,hppHi⟩:=path_pair h8 hs hw.1 hw.2 ho_hi
  simp only [pathPart,pathHigh,E.eval,BinOp.eval,Addr.toE_eval,src_eq 3072#64 h8,
    Nat.add_zero,Nat.zero_add,show (1 : Nat)+1=2 from rfl,
    show (W6 (off % 64)).toNat % 64=off % 64 by rw [BN (by om)]; om,
    show (W6 (63 - off % 64)).toNat % 64=63 - off % 64 by rw [BN (by om)]; om,
    show (1#64 : Word).toNat % 64=1 from rfl,h14sh] at hppLo hppHi
  have hu_6 : u.getReg .x6=W6 (raw.extractLsb' off w).toNat:=by
    simp only [u,RG,coreLoadB.res,RegFile.get,E.eval,BinOp.eval,hs0,hs1]
    simp only [h12',hsh,hinv,show (1#64 : Word).toNat % 64=1 from rfl,hppLo]
  have hu_7 : u.getReg .x7 =
      W6 ((raw.extractLsb' off w).toNat / 2 ^ 64) |||
        W6 (sg.hi ⟨idx,hk⟩) <<< (w - 64):=by
    simp only [u,RG,coreLoadB.res,RegFile.get,E.eval,BinOp.eval,hs1,hs2,hdig]
    have h14' : s.getReg .x14=W6 (128 - w):=h14
    simp only [h12',h14',hsh,hinv,h14sh,hsh128,show (1#64 : Word).toNat % 64=1 from rfl,hppHi]
  have hu_18 : u.getReg .x18=cursor i:=(hu_r .x18 (by dc)).trans h18
  have hu_28 : u.getReg .x28=W6 m:=(hu_r .x28 (by dc)).trans h28
  have hu_12 : u.getReg .x12=W6 (pathOff (route p) (i+1) - 16384):=by
    simp only [u,RG,coreLoadB.res,RegFile.get,E.eval,BinOp.eval,h12',h14]
    rw [hoff_next]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BTO]
    rw [NML (show off - 16384<2 ^ 64 by om),
        NML (show 128 - w<2 ^ 64 by om),
        show (2 ^ 64 - (128 - w)+128) % 2 ^ 64=w by om]
    omega
  have hu_pc : u.pc = 0x237c#64 := rfl
  clear_value u
  have hud0 : u.getReg .x18+160#64=W6 (mnodeA i):=by
    rw [hu_18,cursor,show (160#64 : Word)=W6 160 from rfl,bv_ofNat_add]; exact congrArg W6 (by unfold mnodeA; om)
  have hud1 : u.getReg .x18+168#64=W6 (mnodeA i+8):=by
    rw [hu_18,cursor,show (168#64 : Word)=W6 168 from rfl,bv_ofNat_add]; exact congrArg W6 (by unfold mnodeA; om)
  have hud2 : u.getReg .x18+176#64=W6 (mnodeA i+16):=by
    rw [hu_18,cursor,show (176#64 : Word)=W6 176 from rfl,bv_ofNat_add]; exact congrArg W6 (by unfold mnodeA; om)
  have hud3 : u.getReg .x18+184#64=W6 (mnodeA i+24):=by
    rw [hu_18,cursor,show (184#64 : Word)=W6 184 from rfl,bv_ofNat_add]; exact congrArg W6 (by unfold mnodeA; om)
  have hoblM : coreMulB.res.obligs u:=by
    simp only [Result.obligs,coreMulB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hud0,hud1,hud2,hud3]
    exact ⟨accessValid_of_align8 (by unfold mnodeA; om) (by unfold mnodeA MEMORY_BYTES; om),
      accessValid_of_align8 (by unfold mnodeA; om) (by unfold mnodeA MEMORY_BYTES; om),
      accessValid_of_align8 (by unfold mnodeA; om) (by unfold mnodeA MEMORY_BYTES; om),
      accessValid_of_align8 (by unfold mnodeA; om) (by unfold mnodeA MEMORY_BYTES; om)⟩
  let t:=coreMulB.res.toState u
  have hstM : SV u 13 25 t :=
    follow_run coreMulB (codeAt_pl 52 1 (by dc) _ (by dc))
      ⟨mulAt, codeAt_pl 53 7 (by dc) _ (by dc), trivial⟩ u hu_pc hoblM
  have ht_r : RegsPreserved [.x6,.x7,.x10,.x15,.x16,.x18] u t:=SymState.regsPreserved rfl u _
  have ht18 : t.getReg .x18=cursor (i+1):=by
    simp only [t,RG,coreMulB.res,RegFile.get,E.eval,BinOp.eval,hu_18,cursor_next]
  have ht12 : t.getReg .x12=W6 (pathOff (route p) (i+1) - 16384) :=
    (ht_r .x12 (by dc)).trans hu_12
  refine ⟨t,hstL.trans hstM,rfl,
    hu_r.trans ht_r (by dc) (by dc),ht18,ht12,path_store hi ?_⟩
  intro a
  have hrem:=neg_remu m hm_pos hm_lt
  obtain ⟨hprodLo,hprodHi⟩:=slot_product hd p hi hk
  have hprodLo' : W6 (raw.extractLsb' off w).toNat*W6 m=W6 (slotBase p sg i):=hprodLo
  have hprodHi' : (W6 ((raw.extractLsb' off w).toNat / 2 ^ 64) |||
        W6 (sg.hi ⟨idx,hk⟩) <<< (w - 64))*W6 m +
      rv64_mulhu (W6 (raw.extractLsb' off w).toNat) (W6 m) =
      W6 (slotBase p sg i / 2 ^ 64):=hprodHi
  simp only [t,Result.toState_getMem,coreMulB.res,memEval,Addr.eval,E.eval,BinOp.eval,
    hud0,hud1,hud2,hud3,hu_6,hu_7,hu_28,hu_m,hrem,hprodLo',hprodHi']; rfl
private theorem setup_run (s : MS) (p : HTPos)
    (hpc : s.pc=VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64=W6 p.lf1.val)
    (h3 : s.getMem 0x1100#64=W6 p.lf3.val)
    (hpd : DataAt pathDisk 0xf90 s) :
    ∃ u,SV s 18 18 u∧u.pc=0x22f4#64 ∧
      RegsPreserved allPathClob s u∧(∀ a,u.getMem a=s.getMem a) ∧
      u.getReg .x8=0xc50#64∧u.getReg .x9=0x4000#64 ∧
      u.getReg .x18=cursor 0∧u.getReg .x12=W6 (pathOff (route p) 0 - 16384) ∧
      u.getReg .x29=0xfb6#64∧u.getReg .x30=W6 SKIP_MASK ∧
      u.getReg .x31=W6 (routeMask (route p)) ∧
      u.getReg .x5=W6 (2 ^ 64 - 38)∧u.getReg .x17=0#64:=by
  have hobl : setupB.res.obligs s:=by
    simp only [Result.obligs,setupB.res,Oblig.all,Addr.eval,E.eval,BinOp.eval]
  let u:=setupB.res.toState s
  have hst : SV s 18 18 u :=
    symRun_sound setupB (codeAt_pl 0 18 (by dc) _ (by dc)) s hpc hobl
  have hfl : (route p).val=shallow 1 p.lf1.val+2*shallow 3 p.lf3.val:=rfl
  have hsh1 : (if (W6 p.lf1.val).ult 960#64 then (1 : Word) else 0) =
      W6 (1 - (route p).val % 2):=by
    have hlt1 : p.lf1.val<2 ^ 64:=lt_trans p.lf1.isLt (by dc)
    have hmod : (route p).val % 2=shallow 1 p.lf1.val:=by
      rw [hfl]; have:=PathP.sh_lt 1 p.lf1.val; om
    rw [BitVec.ult_eq_decide,BN hlt1,hmod]
    by_cases h : p.lf1.val<960 <;>
      simp [shallow,htDeep,h,Nat.not_le_of_lt,Nat.le_of_not_gt]
  have hsh3 : (if (W6 p.lf3.val).ult 312#64 then (1 : Word) else 0) =
      W6 (1 - (route p).val / 2):=by
    have hlt3 : p.lf3.val<2 ^ 64:=lt_trans p.lf3.isLt (by dc)
    have hdiv : (route p).val / 2=shallow 3 p.lf3.val:=by
      rw [hfl]; have:=PathP.sh_lt 1 p.lf1.val; om
    rw [BitVec.ult_eq_decide,BN hlt3,hdiv]
    by_cases h : p.lf3.val<312 <;>
      simp [shallow,htDeep,h,Nat.not_le_of_lt,Nat.le_of_not_gt]
  refine ⟨u,hst,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _,
    rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl⟩
  · rw [pathOff_zero]; rfl
  · simp only [u,RG,setupB.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,Addr.eval]
    rw [show (4024#64 : Word)=W6 (0xf90+8*5) from rfl,
        hpd 5 (by rw [pathDisk_length]; dc)]
    decide +kernel
  · simp only [u,RG,setupB.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,
      show (0x1000#64 : Word)+240#64=0x10f0#64 from rfl,
      show (0x1000#64 : Word)+256#64=0x1100#64 from rfl,h1,h3,hsh1,hsh3]
    generalize (route p)=f
    fin_cases f <;> decide
private theorem next_run {s : MS} {t : Nat} (ht : t<38)
    (hpc : s.pc=0x239c#64) (h5 : s.getReg .x5=W6 (2 ^ 64 - 38+t)) :
    ∃ u,SV s 2 2 u ∧
      u.pc=(if t=37 then 0x23a4#64 else 0x22f4#64) ∧
      RegsPreserved [.x5] s u∧(∀ a,u.getMem a=s.getMem a) ∧
      u.getReg .x5=W6 (2 ^ 64 - 38+(t+1)):=by
  let u:=nextB.res.toState s
  have hst : SV s 2 2 u :=
    symRun_sound nextB (codeAt_pl 60 2 (by dc) _ (by dc)) s hpc trivial
  have h5' : s.getReg .x5+1#64=W6 (2 ^ 64 - 38+(t+1)):=by
    rw [h5,show (1#64 : Word)=W6 1 from rfl,bv_ofNat_add]; congr 1
  refine ⟨u,hst,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _,h5'⟩
  simp only [u,RP,nextB.res,E.eval,BinOp.eval,CmpOp.eval,h5']
  by_cases h37 : t=37
  · rw [if_pos h37,h37]; rfl
  · rw [if_neg h37,if_pos]
    rw [bne_iff_ne]
    intro he
    have:=congrArg BitVec.toNat he
    rw [BTO,show (0#64 : Word).toNat=0 from rfl] at this
    omega
private theorem fetch_run {s : MS} {t : Nat} (ht : t<38)
    (hpc : s.pc=0x22f4#64) (hpd : DataAt pathDisk 0xf90 s)
    (h29 : s.getReg .x29=0xfb6#64) (h5 : s.getReg .x5=W6 (2 ^ 64 - 38+t)) :
    ∃ u1,SV s 3 3 u1 ∧
      u1.pc=(if (pathDisk.getD t 0#8).toNat<128 then 0x2310#64 else 0x2300#64) ∧
      RegsPreserved [.x10] s u1∧(∀ a,u1.getMem a=s.getMem a) ∧
      u1.getReg .x10=(pathDisk.getD t 0#8).signExtend 64:=by
  let s1:=fetchAddB.res.toState s
  have hs1 : SV s 1 1 s1 :=
    symRun_sound fetchAddB (codeAt_pl 18 1 (by dc) _ (by dc)) s hpc trivial
  have hs1_m : ∀ a,s1.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  have hs1_r : RegsPreserved [.x10] s s1:=SymState.regsPreserved rfl s _
  have hs1_10 : s1.getReg .x10=W6 (0xf90+t):=by
    simp only [s1,RG,fetchAddB.res,RegFile.get,E.eval,BinOp.eval,h29,h5]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,BTO]; om
  have hfLb : fetch verifyImage s1=some (.base (.LB .x10 .x10 0#12)):=by
    have hc:=codeAt_pl 19 1 (by dc) 0x22f8#64 (by dc)
    rw [CodeAt.fetch_at hc 0 (pathLoopCode.getD 19 0#32) rfl s1 rfl]; rfl
  have hvLb : accessValid (s1.getReg .x10+signExtend12 0#12) 1=true:=by
    rw [hs1_10,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    have : ∀ k : Fin 38,accessValid (W6 (0xf90+k.val)) 1=true:=by dc
    exact this ⟨t,ht⟩
  let s2:=(s1.setReg .x10 ((s1.getByte (s1.getReg .x10+signExtend12 0#12)).signExtend 64)).setPC (s1.pc+4#64)
  have hs2 : SV s1 1 1 s2:=step_lb_one hfLb hvLb
  have hs2_m : ∀ a,s2.getMem a=s.getMem a:=fun a => hs1_m a
  have hs2_r : RegsPreserved [.x10] s1 s2:=fun r hr => by
    simp only [s2,MGR]
    exact MachineState.getReg_setReg_ne s1 _ _ _ (fun he => hr (he ▸ List.mem_cons_self))
  have hs2_10 : s2.getReg .x10=(pathDisk.getD t 0#8).signExtend 64:=by
    simp only [s2,MGR,MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0),
      hs1_10,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    have hpd1 : DataAt pathDisk 0xf90 s1:=fun k hk => (hs1_m _).trans (hpd k hk)
    rw [pathDisk_byte hpd1 (by om)]
  have hs2_pc : s2.pc=0x22fc#64:=rfl
  let u1:=fetchBrB.res.toState s2
  have hu1 : SV s2 1 1 u1 :=
    symRun_sound fetchBrB (codeAt_pl 20 1 (by dc) _ (by dc)) s2 hs2_pc trivial
  have hu1_r : RegsPreserved [.x10] s2 u1:=SymState.regsPreserved rfl s2 _
  have hge_iff : (!BitVec.slt ((pathDisk.getD t 0#8).signExtend 64) 0#64)=decide ((pathDisk.getD t 0#8).toNat<128):=by
    generalize pathDisk.getD t 0#8=x
    have : ∀ b : BitVec 8,(!BitVec.slt (b.signExtend 64) 0#64)=decide (b.toNat<128):=by dc
    exact this x
  refine ⟨u1,(hs1.trans hs2).trans hu1,?_,
    (hs1_r.trans hs2_r (fun _ h => h) (fun _ h => h)).trans hu1_r (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil rfl s2 _ a).trans (hs2_m a),
    by simp only [u1,RG,fetchBrB.res,RegFile.get,E.eval,hs2_10]⟩
  simp only [u1,RP,fetchBrB.res,E.eval,CmpOp.eval,hs2_10,hge_iff]
  by_cases hlt : (pathDisk.getD t 0#8).toNat<128 <;> simp [hlt]
private theorem uncond_run {v : MS} {eb mi b : Nat}
    (hv_pc : v.pc=0x2310#64) (hpd : DataAt pathDisk 0xf90 v)
    (hv_29 : v.getReg .x29=0xfb6#64) (hv_10 : v.getReg .x10=W6 eb)
    (heb : eb<128) (hmi : mi=eb / 16) (hb : b=eb % 16) (hmi6 : mi<6) (hb10 : b≤10) :
    ∃ v1,SV v 7 7 v1 ∧
      v1.pc=(if mi=0 then 0x232c#64 else 0x2344#64) ∧
      RegsPreserved [.x11,.x14,.x28] v v1∧(∀ a,v1.getMem a=v.getMem a) ∧
      v1.getReg .x28=W6 ((pathDisk.getD (38+mi) 0#8).toNat*2 ^ b) ∧
      v1.getReg .x14=W6 (b+8):=by
  let s1:=uncondPreB.res.toState v
  have hs1 : SV v 2 2 s1 :=
    symRun_sound uncondPreB (codeAt_pl 25 2 (by dc) _ (by dc)) v hv_pc trivial
  have hs1_m : ∀ a,s1.getMem a=v.getMem a:=SymState.memEq_of_nil rfl v _
  have hs1_r : RegsPreserved [.x11,.x28] v s1:=SymState.regsPreserved rfl v _
  have hs1_11 : s1.getReg .x11=W6 mi:=by
    simp only [s1,RG,uncondPreB.res,RegFile.get,E.eval,BinOp.eval,hv_10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BTO,Nat.shiftRight_eq_div_pow]
    rw [show (4 % 64 : Nat)=4 from rfl,NML (by om),NML (by om),hmi]
  have hs1_28 : s1.getReg .x28=W6 (0xf90+(38+mi)):=by
    simp only [s1,RG,uncondPreB.res,RegFile.get,E.eval,BinOp.eval,hv_29]
    have : v.getReg .x10 >>> ((4#64 : Word).toNat % 64)=W6 mi:=hs1_11
    rw [this,bv_ofNat_add]; congr 1; om
  have hfLbu : fetch verifyImage s1=some (.base (.LBU .x28 .x28 0#12)):=by
    have hc:=codeAt_pl 27 1 (by dc) 0x2318#64 (by dc)
    rw [CodeAt.fetch_at hc 0 (pathLoopCode.getD 27 0#32) rfl s1 rfl]; rfl
  have hvLbu : accessValid (s1.getReg .x28+signExtend12 0#12) 1=true:=by
    rw [hs1_28,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    have : ∀ k : Fin 6,accessValid (W6 (0xf90+(38+k.val))) 1=true:=by dc
    exact this ⟨mi,hmi6⟩
  let s2:=(s1.setReg .x28 ((s1.getByte (s1.getReg .x28+signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc+4#64)
  have hs2 : SV s1 1 1 s2:=step_lbu_one hfLbu hvLbu
  have hs2_m : ∀ a,s2.getMem a=v.getMem a:=fun a => hs1_m a
  have hs2_r : RegsPreserved [.x28] s1 s2:=fun r hr => by
    simp only [s2,MGR]
    exact MachineState.getReg_setReg_ne s1 _ _ _ (fun he => hr (he ▸ List.mem_cons_self))
  have hs2_28 : s2.getReg .x28=(pathDisk.getD (38+mi) 0#8).zeroExtend 64:=by
    simp only [s2,MGR,MachineState.getReg_setReg_eq (by decide : Reg.x28 ≠ .x0),
      hs1_28,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    have hpd1 : DataAt pathDisk 0xf90 s1:=fun k hk => (hs1_m _).trans (hpd k hk)
    rw [pathDisk_byte hpd1 (by om)]
  have hs2_10 : s2.getReg .x10=W6 eb :=
    (hs2_r .x10 (by dc)).trans ((hs1_r .x10 (by dc)).trans hv_10)
  have hs2_11 : s2.getReg .x11=W6 mi:=(hs2_r .x11 (by dc)).trans hs1_11
  have hs2_pc : s2.pc=0x231c#64:=rfl
  let v1:=uncondPostB.res.toState s2
  have hv1 : SV s2 4 4 v1 :=
    symRun_sound uncondPostB (codeAt_pl 28 4 (by dc) _ (by dc)) s2 hs2_pc trivial
  have hv1_r : RegsPreserved [.x14,.x28] s2 v1:=SymState.regsPreserved rfl s2 _
  have hb_eq : s2.getReg .x10 &&& 15#64=W6 b:=by
    rw [hs2_10]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BTO]
    rw [NML (by om),show (15 % 2 ^ 64 : Nat)=15 from rfl,
        Nat.and_two_pow_sub_one_eq_mod _ 4,← hb,NML (by om)]
  refine ⟨v1,(hs1.trans hs2).trans hv1,?_,
    (hs1_r.trans (c:=[.x11,.x14,.x28]) hs2_r (by dc) (by dc)).trans hv1_r (fun _ h => h) (by dc),
    fun a => (SymState.memEq_of_nil rfl s2 _ a).trans (hs2_m a),?_,?_⟩
  · simp only [v1,RP,uncondPostB.res,E.eval,CmpOp.eval,hs2_11]
    by_cases h0 : mi=0
    · rw [if_pos h0,h0]; rfl
    · rw [if_neg h0,if_pos]; rw [bne_iff_ne]; intro he
      have:=congrArg BitVec.toNat he
      rw [BN (by om)] at this; exact h0 this
  · simp only [v1,RG,uncondPostB.res,RegFile.get,E.eval,BinOp.eval,hs2_28,hb_eq]
    have hze : ∀ x : BitVec 8,(x.zeroExtend 64).toNat=x.toNat:=by dc
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,hze,BTO]
    rw [NML (show b<2 ^ 64 by om),NML (show b<64 by om),Nat.shiftLeft_eq]
  · simp only [v1,RG,uncondPostB.res,RegFile.get,E.eval,BinOp.eval,hb_eq]
    rw [show (8#64 : Word)=W6 8 from rfl,bv_ofNat_add]
private theorem iter_step {s : MS} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    {t : Nat} (ht : t<38)
    (hpc : s.pc=0x22f4#64) (hs : readBuffer s 80 2753=raw) (hd : decodeSig raw=some sg)
    (hpd : DataAt pathDisk 0xf90 s)
    (h8 : s.getReg .x8=0xc50#64) (h9 : s.getReg .x9=0x4000#64) (hg : PathDigits s sg)
    (h29 : s.getReg .x29=0xfb6#64) (h30 : s.getReg .x30=W6 SKIP_MASK)
    (h31 : s.getReg .x31=W6 (routeMask (route p)))
    (h5 : s.getReg .x5=W6 (2 ^ 64 - 38+t))
    (h18 : s.getReg .x18=cursor (simState (route p) t).1)
    (h19 : s.getReg .x12=W6 (pathOff (route p) (simState (route p) t).1 - 16384))
    (h17 : s.getReg .x17=W6 (simState (route p) t).2) :
    ∃ u,SV s (iterSteps (route p) t) (iterCyc (route p) t) u ∧
      u.pc=(if t=37 then 0x23a4#64 else 0x22f4#64) ∧
      RegsPreserved loopClob s u ∧
      u.getReg .x5=W6 (2 ^ 64 - 38+(t+1)) ∧
      u.getReg .x18=cursor (simState (route p) (t+1)).1 ∧
      u.getReg .x12=W6 (pathOff (route p) (simState (route p) (t+1)).1 - 16384) ∧
      u.getReg .x17=W6 (simState (route p) (t+1)).2 ∧
      (if slotActive (route p) t then
        SlotAt u (mnodeA (simState (route p) t).1)
          (slotBase p sg (simState (route p) t).1) (slotMod p (simState (route p) t).1) ∧
        ∀ a : Word,a.toNat<mnodeA (simState (route p) t).1 ∨
          mnodeA ((simState (route p) t).1+1)≤a.toNat→u.getMem a=s.getMem a
      else ∀ a,u.getMem a=s.getMem a):=by
  obtain ⟨u1,hu1,hu1_pc,hu1_r,hu1_m,hu1_10⟩:=fetch_run ht hpc hpd h29 h5
  have run_uncond (v : MS) (hact : slotActive (route p) t=true)
      (hv_pc : v.pc=0x2310#64) (hv_m : ∀ a,v.getMem a=s.getMem a)
      (hv_r : RegsPreserved [.x10,.x11] s v)
      (hv_10 : v.getReg .x10=W6 (slotEffByte t)) :
      let eb:=slotEffByte t
      let k:=if eb / 16=0 then 7+6+40+2 else if t=0 then 7+3+40+2 else 7+2+40+2
      ∃ u,SV v k (k+12) u ∧
        u.pc=(if t=37 then 0x23a4#64 else 0x22f4#64) ∧
        RegsPreserved loopClob v u ∧
        u.getReg .x5=W6 (2 ^ 64 - 38+(t+1)) ∧
        u.getReg .x18=cursor (simState (route p) (t+1)).1 ∧
        u.getReg .x12=W6 (pathOff (route p) (simState (route p) (t+1)).1 - 16384) ∧
        u.getReg .x17=W6 (simState (route p) (t+1)).2 ∧
        SlotAt u (mnodeA (simState (route p) t).1)
          (slotBase p sg (simState (route p) t).1) (slotMod p (simState (route p) t).1) ∧
        ∀ a : Word,a.toNat<mnodeA (simState (route p) t).1 ∨
          mnodeA ((simState (route p) t).1+1)≤a.toNat→u.getMem a=s.getMem a:=by
    obtain ⟨hi36,hmi6,hb10,hc32,hwid,hmod,hdidx,hmpos,hmlt,hpoff⟩ :=
      sim_active_props (route p) ⟨t,ht⟩ hact
    dsimp only at hi36 hmi6 hb10 hc32 hwid hmod hdidx hmpos hmlt hpoff
    set i:=(simState (route p) t).1
    set c:=(simState (route p) t).2
    set eb:=slotEffByte t
    set b:=eb % 16
    set mi:=eb / 16
    have heb : eb<128:=by
      show slotEffByte t<128; unfold slotEffByte; dsimp only; split_ifs with h <;> omega
    have hv_pd : DataAt pathDisk 0xf90 v:=fun k hk => (hv_m _).trans (hpd k hk)
    have hv_29 : v.getReg .x29=0xfb6#64:=(hv_r .x29 (by dc)).trans h29
    have hv_8 : v.getReg .x8=0xc50#64:=(hv_r .x8 (by dc)).trans h8
    have hv_9 : v.getReg .x9=0x4000#64:=(hv_r .x9 (by dc)).trans h9
    have hv_18 : v.getReg .x18=cursor i:=(hv_r .x18 (by dc)).trans h18
    have hv_19 : v.getReg .x12=W6 (pathOff (route p) i - 16384):=(hv_r .x12 (by dc)).trans h19
    have hv_17 : v.getReg .x17=W6 c:=(hv_r .x17 (by dc)).trans h17
    have hv_30 : v.getReg .x30=W6 SKIP_MASK:=(hv_r .x30 (by dc)).trans h30
    have hv_5 : v.getReg .x5=W6 (2 ^ 64 - 38+t):=(hv_r .x5 (by dc)).trans h5
    obtain ⟨v1,hv1,hv1_pc,hv1_r,hv1_m',hv1_28',hv1_14'⟩ :=
      uncond_run hv_pc hv_pd hv_29 hv_10 heb rfl rfl hmi6 hb10
    have hv1_m : ∀ a,v1.getMem a=s.getMem a:=fun a => (hv1_m' a).trans (hv_m a)
    have hmod_p : slotMod p i=(pathDisk.getD (38+mi) 0#8).toNat*2 ^ b:=by
      rw [slotMod,(route_layout p).1]
      change (routeMods (route p)).getD i 1=_; rw [← hmod]
    have hwid_p : slotWidth p i=120 - b:=by
      unfold slotWidth; rw [(route_layout p).2]; exact hwid.symm
    have hidx_p : slotIndex p i=(if mi=0 then c+4 else if t=0 then 0 else t - 2):=by
      have : slotIndex p i=(routeDigitIndices (route p)).getD i 0:=rfl
      rw [this,← hdidx]
    have hv1_28 : v1.getReg .x28=W6 (slotMod p i):=hmod_p.symm ▸ hv1_28'
    have hv1_14 : v1.getReg .x14=W6 (128 - slotWidth p i):=by
      rw [hv1_14',hwid_p]; congr 1; om
    have run_after_didx (v2 : MS) (kd : Nat) (hst12 : SV v1 kd kd v2)
        (hv2_pc : v2.pc=0x2350#64) (hv2_m : ∀ a,v2.getMem a=s.getMem a)
        (hv2_r : RegsPreserved [.x11,.x19,.x17] v1 v2)
        (hv2_12 : v2.getReg .x19=W6 (slotIndex p i))
        (hv2_17 : v2.getReg .x17=W6 (simState (route p) (t+1)).2) :
        ∃ u,SV v (7+kd+40+2) (7+kd+40+2+12) u ∧
          u.pc=(if t=37 then 0x23a4#64 else 0x22f4#64) ∧
          RegsPreserved loopClob v u ∧
          u.getReg .x5=W6 (2 ^ 64 - 38+(t+1)) ∧
          u.getReg .x18=cursor (simState (route p) (t+1)).1 ∧
          u.getReg .x12=W6 (pathOff (route p) (simState (route p) (t+1)).1 - 16384) ∧
          u.getReg .x17=W6 (simState (route p) (t+1)).2 ∧
          SlotAt u (mnodeA i) (slotBase p sg i) (slotMod p i) ∧
          ∀ a : Word,a.toNat<mnodeA i ∨ mnodeA (i+1)≤a.toNat→u.getMem a=s.getMem a:=by
      have hv2_raw : readBuffer v2 80 2753=raw :=
        (keep_sig (ranges:=[]) (fun a _ => hv2_m a) (by dc) (by dc)).trans hs
      have hv2_g : PathDigits v2 sg:=fun j => (hv2_m _).trans (hg j)
      have hv2_8 : v2.getReg .x8=0xc50#64:=(hv2_r .x8 (by dc)).trans ((hv1_r .x8 (by dc)).trans hv_8)
      have hv2_9 : v2.getReg .x9=0x4000#64:=(hv2_r .x9 (by dc)).trans ((hv1_r .x9 (by dc)).trans hv_9)
      have hv2_18 : v2.getReg .x18=cursor i:=(hv2_r .x18 (by dc)).trans ((hv1_r .x18 (by dc)).trans hv_18)
      have hv2_19 : v2.getReg .x12=W6 (pathOff (route p) i - 16384) :=
        (hv2_r .x12 (by dc)).trans ((hv1_r .x12 (by dc)).trans hv_19)
      have hv2_14 : v2.getReg .x14=W6 (128 - slotWidth p i):=(hv2_r .x14 (by dc)).trans hv1_14
      have hv2_28 : v2.getReg .x28=W6 (slotMod p i):=(hv2_r .x28 (by dc)).trans hv1_28
      have hv2_5 : v2.getReg .x5=W6 (2 ^ 64 - 38+t) :=
        (hv2_r .x5 (by dc)).trans ((hv1_r .x5 (by dc)).trans hv_5)
      obtain ⟨v3,hv3,hv3_pc,hv3_r,hv3_18,hv3_19,hv3_sl,hv3_out⟩ :=
        core_step p hi36 hv2_pc hv2_raw hd hv2_8 hv2_9 hv2_18 hv2_g hv2_19 hv2_12 hv2_14 hv2_28
      obtain ⟨u,hu,hu_pc,hu_r,hu_m,hu_5⟩ :=
        next_run ht hv3_pc ((hv3_r .x5 (by dc)).trans hv2_5)
      have hsim1 : (simState (route p) (t+1)).1=i+1:=by
        simp only [simState,hact,↓reduceIte]; split_ifs <;> rfl
      refine ⟨u,(((hv1.trans hst12).trans hv3).trans hu).of_eq (by om) (by om),hu_pc,?_,
        hu_5,?_,?_,?_,?_,?_⟩
      · exact ((hv1_r.trans (c:=loopClob) hv2_r (by dc) (by dc)).trans hv3_r
          (fun _ h => h) (by dc)).trans hu_r (fun _ h => h) (by dc)
      · rw [hsim1,hu_r .x18 (by dc),hv3_18]
      · rw [hsim1,hu_r .x12 (by dc),hv3_19]
      · rw [hu_r .x17 (by dc),hv3_r .x17 (by dc),hv2_17]
      · exact ⟨(hu_m _).trans hv3_sl.lo,(hu_m _).trans hv3_sl.hi,
               (hu_m _).trans hv3_sl.modulusWord,(hu_m _).trans hv3_sl.radixResidue⟩
      · intro a ha; exact (hu_m a).trans ((hv3_out a ha).trans (hv2_m a))
    dsimp only
    by_cases hmi0 : mi=0
    · rw [if_pos hmi0] at hv1_pc ⊢
      let v2:=m1B.res.toState v1
      have hv2 : SV v1 6 6 v2 :=
        symRun_sound m1B (codeAt_pl 32 6 (by dc) _ (by dc)) v1 hv1_pc trivial
      have hv1_17 : v1.getReg .x17=W6 c:=(hv1_r .x17 (by dc)).trans hv_17
      have hv1_30 : v1.getReg .x30=W6 SKIP_MASK:=(hv1_r .x30 (by dc)).trans hv_30
      have hv2_12 : v2.getReg .x19=W6 (slotIndex p i):=by
        simp only [v2,RG,m1B.res,RegFile.get,E.eval,BinOp.eval,hv1_17]
        rw [hidx_p,if_pos hmi0,show (4#64 : Word)=W6 4 from rfl,bv_ofNat_add]
      have hv2_17 : v2.getReg .x17=W6 (simState (route p) (t+1)).2:=by
        have hsim2 : (simState (route p) (t+1)).2=nextA7 c:=by
          simp only [simState,hact,↓reduceIte]; change (if mi=0 then (i+1,nextA7 c) else (i+1,c)).2=_
          rw [if_pos hmi0]
        rw [hsim2]
        have hc':=hc32 hmi0
        simp only [v2,RG,m1B.res,RegFile.get,E.eval,BinOp.eval,hv1_17,hv1_30]
        have : ∀ k : Fin 32,
            (W6 k.val+1#64)+((W6 SKIP_MASK >>> ((W6 k.val+1#64).toNat % 64)) &&& 1#64) =
            W6 (nextA7 k.val):=by dc
        exact this ⟨c,hc'⟩
      exact run_after_didx v2 6 hv2 rfl (fun a => (SymState.memEq_of_nil rfl v1 _ a).trans (hv1_m a))
        (SymState.regsPreserved rfl v1 _) hv2_12 hv2_17
    · rw [if_neg hmi0] at hv1_pc ⊢
      have hsim2 : (simState (route p) (t+1)).2=c:=by
        simp only [simState,hact,↓reduceIte]; change (if mi=0 then (i+1,nextA7 c) else (i+1,c)).2=_
        rw [if_neg hmi0]
      let v2a:=mgtB.res.toState v1
      have hv2a : SV v1 2 2 v2a :=
        symRun_sound mgtB (codeAt_pl 38 2 (by dc) _ (by dc)) v1 hv1_pc trivial
      have hv1_5 : v1.getReg .x5=W6 (2 ^ 64 - 38+t):=(hv1_r .x5 (by dc)).trans hv_5
      have hv1_17 : v1.getReg .x17=W6 c:=(hv1_r .x17 (by dc)).trans hv_17
      by_cases ht0 : t=0
      · rw [if_pos ht0]
        have hv2a_pc : v2a.pc=0x234c#64:=by
          simp only [v2a,RP,mgtB.res,E.eval,BinOp.eval,CmpOp.eval,hv1_5,ht0]; dc
        let v2:=mgtZeroB.res.toState v2a
        have hv2 : SV v2a 1 1 v2 :=
          symRun_sound mgtZeroB (codeAt_pl 40 1 (by dc) _ (by dc)) v2a hv2a_pc trivial
        have hv2_12 : v2.getReg .x19=W6 (slotIndex p i):=by
          rw [hidx_p,if_neg hmi0,if_pos ht0]; rfl
        have hv2_17 : v2.getReg .x17=W6 (simState (route p) (t+1)).2:=by
          rw [hsim2]; exact ((SymState.regsPreserved (clob:=[.x19]) rfl v2a _ .x17 (by dc)).trans
            (SymState.regsPreserved (clob:=[.x19]) rfl v1 _ .x17 (by dc))).trans hv1_17
        have hv2_r : RegsPreserved [.x11,.x19,.x17] v1 v2 :=
          (SymState.regsPreserved (clob:=[.x19]) rfl v1 _).trans
            (SymState.regsPreserved (clob:=[.x19]) rfl v2a _) (by dc) (by dc)
        exact run_after_didx v2 3 (hv2a.trans hv2) rfl
          (fun a => (SymState.memEq_of_nil rfl v2a _ a).trans ((SymState.memEq_of_nil rfl v1 _ a).trans (hv1_m a)))
          hv2_r hv2_12 hv2_17
      · rw [if_neg ht0]
        have ht_ge2 : 2≤t:=by
          by_contra hlt2
          have ht1 : t=1:=by om
          apply hmi0; show slotEffByte t / 16=0; rw [ht1]; rfl
        have hv2a_pc : v2a.pc=0x2350#64:=by
          simp only [v2a,RP,mgtB.res,E.eval,BinOp.eval,CmpOp.eval,hv1_5]
          have hadd : W6 (2 ^ 64 - 38+t)+36#64=W6 (t - 2):=by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,BTO]; om
          rw [hadd]
          have : ∀ k : Fin 36,(!BitVec.slt (W6 k.val) 0#64)=true:=by dc
          rw [this ⟨t - 2,by om⟩]; rfl
        have hv2a_12 : v2a.getReg .x19=W6 (slotIndex p i):=by
          simp only [v2a,RG,mgtB.res,RegFile.get,E.eval,BinOp.eval,hv1_5]
          rw [hidx_p,if_neg hmi0,if_neg ht0]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,BTO]; om
        have hv2a_17 : v2a.getReg .x17=W6 (simState (route p) (t+1)).2:=by
          rw [hsim2]; exact (SymState.regsPreserved (clob:=[.x19]) rfl v1 _ .x17 (by dc)).trans hv1_17
        exact run_after_didx v2a 2 hv2a hv2a_pc
          (fun a => (SymState.memEq_of_nil rfl v1 _ a).trans (hv1_m a))
          (SymState.regsPreserved rfl v1 _) hv2a_12 hv2a_17
  by_cases hlt : (pathDisk.getD t 0#8).toNat<128
  · rw [if_pos hlt] at hu1_pc
    have hact : slotActive (route p) t=true:=by unfold slotActive; rw [if_pos hlt]
    have heb : slotEffByte t=(pathDisk.getD t 0#8).toNat:=by unfold slotEffByte; rw [if_pos hlt]
    have hu1_10' : u1.getReg .x10=W6 (slotEffByte t):=by
      rw [hu1_10,heb]
      have : ∀ b : BitVec 8,b.toNat<128→b.signExtend 64=W6 b.toNat:=by dc
      exact this _ hlt
    obtain ⟨u,hu,hu_pc,hu_r,hu_5,hu_18,hu_19,hu_17,hu_sl,hu_out⟩ :=
      run_uncond u1 hact hu1_pc hu1_m (fun r hr => hu1_r r (by intro h; apply hr; simp_all)) hu1_10'
    refine ⟨u,(hu1.trans hu).of_eq ?_ ?_,hu_pc,
      hu1_r.trans hu_r (by dc) (fun _ h => h),hu_5,hu_18,hu_19,hu_17,?_⟩
    · unfold iterSteps; rw [if_pos hlt,heb]; split_ifs <;> omega
    · unfold iterCyc iterSteps; rw [if_pos hlt,if_pos hact,heb]; split_ifs <;> omega
    · rw [if_pos hact]; exact ⟨hu_sl,hu_out⟩
  · rw [if_neg hlt] at hu1_pc
    let u2:=condB.res.toState u1
    have hu2 : SV u1 3 3 u2 :=
      symRun_sound condB (codeAt_pl 21 3 (by dc) _ (by dc)) u1 hu1_pc trivial
    have hu2_m : ∀ a,u2.getMem a=s.getMem a:=fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (hu1_m a)
    have hu2_r : RegsPreserved [.x10,.x11] s u2 :=
      hu1_r.trans (SymState.regsPreserved (clob:=[.x11]) rfl u1 _) (by dc) (by dc)
    have hu1_31 : u1.getReg .x31=W6 (routeMask (route p)):=(hu1_r .x31 (by dc)).trans h31
    have hbit : ((u1.getReg .x31 >>> ((u1.getReg .x10).toNat % 64)) &&& 1#64 == 0#64)=!slotActive (route p) t:=by
      rw [hu1_31,hu1_10]; unfold slotActive; rw [if_neg hlt]
      have hsh : ((pathDisk.getD t 0#8).signExtend 64).toNat % 64=(pathDisk.getD t 0#8).toNat % 64:=by
        have : ∀ b : BitVec 8,(b.signExtend 64).toNat % 64=b.toNat % 64:=by dc
        exact this _
      rw [hsh]
      have hb64 : (pathDisk.getD t 0#8).toNat % 64<64:=Nat.mod_lt _ (by dc)
      generalize route p=f
      have : ∀ (f : Fin 4) (k : Fin 64),
          ((W6 (routeMask f) >>> k.val) &&& 1#64 == 0#64) =
          !((routeMask f >>> k.val) % 2 == 1):=by dc
      exact this f ⟨(pathDisk.getD t 0#8).toNat % 64,hb64⟩
    by_cases hact : slotActive (route p) t=true
    · have hu2_pc : u2.pc=0x230c#64:=by
        simp only [u2,RP,condB.res,E.eval,BinOp.eval,CmpOp.eval,hbit,hact]; rfl
      let u3:=condTakeB.res.toState u2
      have hu3 : SV u2 1 1 u3 :=
        symRun_sound condTakeB (codeAt_pl 24 1 (by dc) _ (by dc)) u2 hu2_pc trivial
      have hu3_m : ∀ a,u3.getMem a=s.getMem a:=fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (hu2_m a)
      have hu3_r : RegsPreserved [.x10,.x11] s u3 :=
        hu2_r.trans (SymState.regsPreserved (clob:=[.x10]) rfl u2 _) (fun _ h => h) (by dc)
      have hu3_10 : u3.getReg .x10=W6 (slotEffByte t):=by
        unfold slotEffByte; rw [if_neg hlt]; rfl
      obtain ⟨u,hu,hu_pc,hu_r,hu_5,hu_18,hu_19,hu_17,hu_sl,hu_out⟩ :=
        run_uncond u3 hact rfl hu3_m hu3_r hu3_10
      have heb5 : slotEffByte t / 16=0:=by unfold slotEffByte; rw [if_neg hlt]
      rw [if_pos heb5] at hu
      refine ⟨u,(((hu1.trans hu2).trans hu3).trans hu).of_eq ?_ ?_,hu_pc,
        hu3_r.trans hu_r (by dc) (fun _ h => h),hu_5,hu_18,hu_19,hu_17,?_⟩
      · unfold iterSteps; rw [if_neg hlt,if_pos hact]
      · unfold iterCyc iterSteps; simp only [if_neg hlt,if_pos hact]
      · rw [if_pos hact]; exact ⟨hu_sl,hu_out⟩
    · have hactF : slotActive (route p) t=false:=Bool.eq_false_iff.mpr hact
      have hu2_pc : u2.pc=0x239c#64:=by
        simp only [u2,RP,condB.res,E.eval,BinOp.eval,CmpOp.eval,hbit,hactF]; rfl
      obtain ⟨u,hu,hu_pc,hu_r,hu_m,hu_5⟩ :=
        next_run ht hu2_pc ((hu2_r .x5 (by dc)).trans h5)
      have hsim : simState (route p) (t+1)=simState (route p) t:=by
        simp only [simState,hactF,Bool.false_eq_true,↓reduceIte]
      refine ⟨u,((hu1.trans hu2).trans hu).of_eq ?_ ?_,hu_pc,
        hu2_r.trans (c:=loopClob) hu_r (by dc) (by dc),hu_5,
        by rw [hsim,hu_r .x18 (by dc),hu2_r .x18 (by dc),h18],
        by rw [hsim,hu_r .x12 (by dc),hu2_r .x12 (by dc),h19],
        by rw [hsim,hu_r .x17 (by dc),hu2_r .x17 (by dc),h17],?_⟩
      · unfold iterSteps; rw [if_neg hlt,hactF]; rfl
      · unfold iterCyc iterSteps; rw [if_neg hlt,hactF]; rfl
      · rw [hactF]; exact fun a => (hu_m a).trans (hu2_m a)
private theorem loop_run {s : MS} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    (hpc : s.pc=0x22f4#64) (hs : readBuffer s 80 2753=raw) (hd : decodeSig raw=some sg)
    (hpd : DataAt pathDisk 0xf90 s)
    (h8 : s.getReg .x8=0xc50#64) (h9 : s.getReg .x9=0x4000#64) (hg : PathDigits s sg)
    (h29 : s.getReg .x29=0xfb6#64) (h30 : s.getReg .x30=W6 SKIP_MASK)
    (h31 : s.getReg .x31=W6 (routeMask (route p)))
    (h5 : s.getReg .x5=W6 (2 ^ 64 - 38))
    (h18 : s.getReg .x18=cursor 0) (h19 : s.getReg .x12=W6 (pathOff (route p) 0 - 16384))
    (h17 : s.getReg .x17=0#64) :
    ∀ t≤38,∃ u,SV s (simSteps (route p) t) (simCyc (route p) t) u ∧
      u.pc=(if t=38 then 0x23a4#64 else 0x22f4#64) ∧
      RegsPreserved loopClob s u ∧
      u.getReg .x5=W6 (2 ^ 64 - 38+t) ∧
      u.getReg .x18=cursor (simState (route p) t).1 ∧
      u.getReg .x12=W6 (pathOff (route p) (simState (route p) t).1 - 16384) ∧
      u.getReg .x17=W6 (simState (route p) t).2 ∧
      MemEqOutside [(0x30a0,0x3520)] s u ∧
      ∀ j<(simState (route p) t).1,SlotAt u (mnodeA j) (slotBase p sg j) (slotMod p j):=by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨s,Steps.refl s,by rw [if_neg (by dc)]; exact hpc,RegsPreserved.refl _ s,h5,h18,h19,h17,
      MemEqOutside.refl _ s,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    intro ht
    obtain ⟨u,hst,upc,ur,u5,u18,u19,u17,um,usl⟩:=ih (by om)
    rw [if_neg (by om)] at upc
    have upd : DataAt pathDisk 0xf90 u:=fun k hk => by
      have hk6 : k<6:=by rw [pathDisk_length] at hk; om
      exact (um _ (by intro r hr; rw [List.mem_singleton.1 hr,BN (by om)]; left; om)).trans (hpd k hk)
    have ug : PathDigits u sg:=fun j => by
      have hj36 : j.val<36:=j.isLt
      exact (um _ (by intro r hr; rw [List.mem_singleton.1 hr,BN (by om)]; right; om)).trans (hg j)
    have usig : readBuffer u 80 2753=raw:=(keep_sig um (by dc) (by dc)).trans hs
    obtain ⟨v,hst',vpc,vr,v5,v18,v19,v17,vmem⟩ :=
      iter_step p (by om) upc usig hd upd
        ((ur .x8 (by dc)).trans h8) ((ur .x9 (by dc)).trans h9) ug
        ((ur .x29 (by dc)).trans h29) ((ur .x30 (by dc)).trans h30)
        ((ur .x31 (by dc)).trans h31) u5 u18 u19 u17
    have vpc' : v.pc=if t+1=38 then 0x23a4#64 else 0x22f4#64:=by
      rw [vpc]; by_cases h37 : t=37 <;> simp [h37]
    refine ⟨v,hst.trans hst',vpc',ur.trans vr (fun _ h => h) (fun _ h => h),v5,v18,v19,v17,?_,?_⟩
    · by_cases hact : slotActive (route p) t=true
      · rw [if_pos hact] at vmem
        have hi36 : (simState (route p) t).1<36:=(sim_active_props (route p) ⟨t,by om⟩ hact).1
        refine um.trans (fun a ha => vmem.2 a ?_)
        have hh:=ha _ List.mem_cons_self
        unfold mnodeA; om
      · rw [if_neg hact] at vmem
        exact um.trans (fun a _ => vmem a)
    · intro j hj
      by_cases hact : slotActive (route p) t=true
      · rw [if_pos hact] at vmem
        have hi36 : (simState (route p) t).1<36:=(sim_active_props (route p) ⟨t,by om⟩ hact).1
        have hsim1 : (simState (route p) (t+1)).1=(simState (route p) t).1+1:=by
          simp only [simState,hact,↓reduceIte]; split_ifs <;> rfl
        rw [hsim1] at hj
        by_cases ej : j=(simState (route p) t).1
        · subst j; exact vmem.1
        · exact keep_slot (usl j (by om)) (by om)
            (fun a ha => vmem.2 a (.inl (by unfold mnodeA at *; om)))
      · rw [if_neg hact] at vmem
        have hi36 : (simState (route p) t).1≤36:=sim_le (route p) ⟨t,by om⟩
        have hsim1 : (simState (route p) (t+1)).1=(simState (route p) t).1:=by
          simp only [simState,Bool.eq_false_iff.mpr hact,Bool.false_eq_true,↓reduceIte]
        rw [hsim1] at hj
        exact keep_slot (usl j hj) (by om) (fun a _ => vmem a)
theorem pathSlots_spec : PathSpec:=by
  intro s raw sg p hp hs hd h1 h3 hg hpd
  obtain ⟨u,hsu,upc,ur,um,u8,u9,u18,u19,u29,u30,u31,u5,u17⟩:=setup_run s p hp h1 h3 hpd
  have upd : DataAt pathDisk 0xf90 u:=fun k hk => (um _).trans (hpd k hk)
  have ug : PathDigits u sg:=fun j => (um _).trans (hg j)
  have usig : readBuffer u 80 2753=raw :=
    (keep_sig (ranges:=[]) (fun a _ => um a) (by dc) (by dc)).trans hs
  obtain ⟨v,hsv,vpc,vr,_,_,_,_,vm,vsl⟩ :=
    loop_run p upc usig hd upd u8 u9 ug u29 u30 u31 u5 u18 u19 u17 38 le_rfl
  rw [if_pos rfl] at vpc
  let t:=retB.res.toState v
  have hst : SV v 2 2 t :=
    symRun_sound retB (codeAt_pl 62 2 (by dc) _ (by dc)) v vpc trivial
  have tr : RegsPreserved [.x10] v t:=SymState.regsPreserved rfl v _
  have tm : ∀ a,t.getMem a=v.getMem a:=SymState.memEq_of_nil rfl v _
  obtain ⟨h36,hkLe,hcLe⟩:=sim_end (route p)
  refine ⟨t,18+simSteps (route p) 38+2,18+simCyc (route p) 38+2,by om,by om,
    (hsu.trans hsv).trans hst,⟨?_,?_,?_⟩,rfl,?_⟩
  · change v.getReg .x1 &&& ~~~1#64=_
    rw [vr .x1 (by dc),ur .x1 (by dc)]
  · exact (ur.trans (c:=allClob) vr (by dc) (by dc)).trans tr (fun _ h => h) (by dc)
  · exact MemEqOutside.trans (fun a _ => um a) (vm.trans (fun a _ => tm a))
  · intro j hj
    rw [← h36] at hj
    exact keep_slot (vsl j hj) (by om) (fun a _ => tm a)
end ShrincsGolfCandidate.S2769.Machine.Survive
