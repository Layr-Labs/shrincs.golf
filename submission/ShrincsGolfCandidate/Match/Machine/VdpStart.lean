-- Modified 2026-12-17 (Yukon, link W2b): verifier fold indices and dictionary decoded from a packed tape at start-up, after ty-perbole's PR 1006 (submission d31e404c); pieces adapted from their files; base Yukon link W2a on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U2 = our T1): verifier row-call block as counted loops; base Yukon link U1 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, verifier rank tables generated at start-up): the disk is the fold stream and the signer's rank part (`RankBoot.sgCompact`) at 0xfff630; the start-up takes 107,898 steps (was 106,230).
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Install a verifier-only generated table prefix.
import ShrincsGolfCandidate.Match.Machine.VdpInstall
import ShrincsGolfCandidate.Match.Machine.Lz

/-! ### From ty-perbole's PR 1006 (d31e404c), `VTapeIndex.lean`, adapted: decoder pcs +0xe0, data addresses +0x600.
Their file header:
  Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
  Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
  Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
  Modified 2026-12-16. Count the mask loop and share the pair-output routines.
  Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
  Copyright 2026 PiHiker. Distributed under the Apache License, Version 2.0.
  Byte store and readback lemmas from Sikloon-btc's Lz, PR 983.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VTape

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive (DataAt wordsLE)
open Lz (W BytesAt byteOf)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

namespace Index

/- One record at each SB. The seven bytes give the next input cursor,
the reset stride, the reset threshold, the token end (two bytes) and
the remaining step count (two bytes). Every field is checked below. -/
def records : Nat := 0x000701b8010174000d01b8010174001b01b6670172002901b5220370002e01b5220370003301b5220370003901b5220370003e01b5220370004301b5220370004901b5220370004e01b5220370005301b5220370005901b5220370005e01b5220370006301b5220370006901b5220370006e01b5220370007301b5220370007901b5220370007e01b5220370008301b5220370008901b5220370008e01b5220370009301b522037000a101a022016e00af019f66036c00b4019f66036c00b9019f66036c00c7019c5c026a00cc019c5c026a00d9019a22036800de019a22036800e4019a22036800e9019a22036800ee019a22036800f4019a22036800f9019a22036800fe019a2203680104019a2203680109019a220368010e019a2203680114019a2203680119019a220368011e019a2203680124019a2203680129019a220368012e019a2203680134019a2203680139019a220368013e019a220368014c018622026601510186220266015f01846304640164018463046401690184630464016e0184630464017c01805b01620189017f220360018f017f2203600194017f2203600199017f220360019f017f22036001a4017f22036001a9017f22036001af017f22036001b4017f22036001b9017f22036001bf017f22036001c4017f22036001c9017f22036001cf017f22036001d4017f22036001d9017f22036001df017f22036001e4017f22036001e9017f22036001ef017f22036001f4017f22036001f9017f220360020701695f055e020c01695f055e021101695f055e021601695f055e021b01695f055e022801645a035c022d01645a035c023301645a035c023801645a035c023d01645a035c024301645a035c024801645a035c024d01645a035c025301645a035c025801645a035c025d01645a035c026301645a035c026801645a035c026d01645a035c027301645a035c027801645a035c027d01645a035c028301645a035c028801645a035c028d01645a035c029b01505a065a02a001505a065a02a501505a065a02aa01505a065a02af01505a065a02b401505a065a02c2014a18015802cf014954035602d4014954035602da014954035602df014954035602e4014954035602ea014954035602ef014954035602f4014954035602fa014954035602ff014954035603040149540356030a0149540356030f014954035603140149540356031a0149540356031f014954035603240149540356032a0149540356032f0149540356033401495403560342013554075403470135540754034c01355407540351013554075403560135540754035b013554075403600135540754036d012e4a03520373012e4a03520378012e4a0352037d012e4a03520383012e4a03520388012e4a0352038d012e4a03520393012e4a03520398012e4a0352039d012e4a035203a3012e4a035203a8012e4a035203ad012e4a035203b3012e4a035203b8012e4a035203bd012e4a035203c3012e4a035203c8012e4a035203cd012e4a035203d3012e4a035203d8012e4a035203dd012e4a035203ea01184d055003ef01184d055003f501184d055003fa01184d055003ff01184d0550040401184d0550040901184d0550041601114a034e041c01114a034e042101114a034e042601114a034e042c01114a034e043101114a034e043601114a034e043c01114a034e044101114a034e044601114a034e044c01114a034e045101114a034e045601114a034e045c01114a034e046101114a034e046601114a034e046c01114a034e047101114a034e047601114a034e048400fe4a064c048900fe4a064c048e00fe4a064c049300fe4a064c049800fe4a064c049d00fe4a064c04aa00f841034a04b000f841034a04b500f841034a04ba00f841034a04c000f841034a04c500f841034a04ca00f841034a04d000f841034a04d500f841034a04da00f841034a04e000f841034a04e500f841034a04ea00f841034a04f000f841034a04f500f841034a04fa00f841034a050000f841034a050500f841034a050a00f841034a051000f841034a051500f841034a051a00f841034a052700e2440548052c00e2440548053200e2440548053700e2440548053c00e2440548054100e2440548054600e2440548055300db410346055900db410346055e00db410346056300db410346056900db410346056e00db410346057300db410346057900db410346057e00db410346058300db410346058900db410346058e00db410346059300db410346059900db410346059e00db41034605a300db41034605a900db41034605ae00db41034605b300db41034605b900db41034605be00db41034605c300db41034605d100c503034405d600c503034405db00c503034405e900c23e014205f600c134074005fb00c1340740060000c1340740060500c1340740060a00c1340740061000c1340740061500c1340740061a00c1340740061f00c1340740062400c1340740062900c1340740062e00c1340740063c00b534043e064100b534043e064600b534043e064b00b534043e065900b13d033c065e00b13d033c066300b13d033c067100ae2a023a067600ae2a023a068300ac340738068800ac340738068d00ac340738069200ac340738069800ac340738069d00ac34073806a200ac34073806a700ac34073806ac00ac34073806b100ac34073806b600ac34073806c400a134053606c900a134053606ce00a134053606d300a134053606d800a134053606e6009c3a063406eb009c3a063406f0009c3a063406f5009c3a063406fa009c3a063406ff009c3a0634070c00963407320711009634073207170096340732071c00963407320721009634073207260096340732072b00963407320730009634073207350096340732073b00963407320740009634073207450096340732074a0096340732074f00963407320754009634073207590096340732076700862d0530076c00862d0530077100862d0530077600862d0530077b00862d05300789008123072e078e008123072e0793008123072e0798008123072e079d008123072e07a2008123072e07a7008123072e07ad008123072e07b2008123072e07b7008123072e07bc008123072e07c1008123072e07c6008123072e07cb008123072e07d9007323032c07de007323032c07e3007323032c07f1007028052a07f6007028052a07fb007028052a0800007028052a0805007028052a0812006b2307280817006b230728081d006b2307280822006b2307280827006b230728082c006b2307280831006b2307280836006b230728083b006b2307280841006b2307280846006b230728084b006b2307280850006b2307280855006b230728085a006b230728085f006b230728086d005b1c05260872005b1c05260877005b1c0526087c005b1c05260881005b1c0526088e00560b0724089300560b0724089800560b0724089d00560b072408a200560b072408a700560b072408ad00560b072408b200560b072408b700560b072408bc00560b072408c100560b072408c600560b072408cb00560b072408d900490b052208de00490b052208e300490b052208e800490b052208ed00490b052208fb00441704200900004417042009050044170420090a0044170420091700400b071e091c00400b071e092100400b071e092600400b071e092b00400b071e093100400b071e093600400b071e093b00400b071e094000400b071e094500400b071e094a00400b071e094f00400b071e095d00340b051c096200340b051c096700340b051c096c00340b051c097100340b051c097f002f13041a0984002f13041a0989002f13041a098e002f13041a099b002b0b071809a1002b0b071809a6002b0b071809ab002b0b071809b0002b0b071809b5002b0b071809ba002b0b071809bf002b0b071809c5002b0b071809ca002b0b071809cf002b0b071809d4002b0b071809d9002b0b071809de002b0b071809e3002b0b071809f1001c0b031609f6001c0b031609fb001c0b03160a0900190f04140a0e00190f04140a1300190f04140a1800190f04140a2500150b07120a2a00150b07120a2f00150b07120a3500150b07120a3a00150b07120a3f00150b07120a4400150b07120a4900150b07120a4e00150b07120a5300150b07120a5900150b07120a5e00150b07120a6300150b07120a6800150b07120a6d00150b07120a7200150b07120a7700150b07120a8500040404100a8a00040404100a8f00040404100a940004040410
def result : Nat := 0x00006621201f21201f21201f21201f21201f21201f21201f216564635b5a201f21201f21201f21201f21201f21201f21201f21206261605f5a1f21201f21201f21201f21201f21201f21201f21201f5e5d5c5b5a5857595857595857595857595857595857595857595857565554175251535251535251535251535251535251535251535251504f4e4d4749484749484749484749484749484749484749484749484c4b4a4948474948474948474948474948474948474948474948474645443e403f3e403f3e403f3e403f3e403f3e403f3e403f3e403f434241403f3e403f3e403f3e403f3e403f3e403f3e403f3e403f3e0201003d31302f2e2d333231302f2e2d333231303c3b3a2928302f2e2d333231302f2e2d333231302f3938373635342e2d333231302f2e2d333231302f2e2d2c2b2a29282221201f1e1d1c2221201f1e1d1c22212027262524231d1c2221201f1e1d1c2221201f1e1d1c1b1a1918170908070605040a0908070605040a090807061615141308070605040a0908070605040a090807061211100f040a0908070605040a0908070605040a09080e0d0c0b0605040a0908070605040a09080706050403020100

def ptr (i : Nat) := W (0xfff630+i)
def src (r : Nat) := W (0xfff910+r)
def rd (i : Nat) := byteOf records (7*i)
def stride (i : Nat) := W (byteOf records (7*i+1))
def threshold (i : Nat) := W (byteOf records (7*i+2))
def stop (i : Nat) := ptr ((records >>> (8*(7*i+3))) % 65536)
def cost (i : Nat) := (records >>> (8*(7*i+5))) % 65536
def x (i : Nat) := W (byteOf result i)
def after (i : Nat) := if x i+1 = threshold i then x i+1-stride i else x i+1
def pay (i : Nat) := if x i+1 = threshold i then 6 else 5
def input (r : Nat) : Word := (payload[r]?.getD 0).zeroExtend 64

abbrev Header (i r : Nat) : Prop :=
  r+1 < 528 ∧ rd i = r+2 ∧ x i = input r ∧ stride i = input (r+1) >>> 5 ∧
  threshold i = input r + (input (r+1) >>> 5) ∧ stop i = (input (r+1) &&& 31) + ptr i

def valid (i : Nat) : Bool :=
  if ptr (i+1) = stop i then
    if ptr (i+1) = W 0xfff7e8 then
      decide (i+1 = 440 ∧ rd i = 116 ∧ cost i = pay i+1)
    else
      decide (i+1 < 440 ∧ Header (i+1) (rd i) ∧ cost i = pay i+1+7+cost (i+1))
  else
    decide (i+1 < 440 ∧ rd (i+1) = rd i ∧ x (i+1) = after i ∧
      stride (i+1) = stride i ∧ threshold (i+1) = threshold i ∧
      stop (i+1) = stop i ∧ cost i = pay i + cost (i+1))

theorem checked {i : Nat} (hi : i < 440) : valid i = true := by
  have h : (List.range 440).all valid = true := by decide +kernel
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem initial : Header 0 14 ∧ 4+7+cost 0 = 2719 := by decide +kernel

theorem target : Lz.bytesMatch (wordsLE (FoldStream.cells.take 55)) result 0 = true := by
  decide +kernel

abbrev span : List (Nat × Nat) := [(0xfff630,0xfff7e8)]

structure Mem (s : MachineState) (i : Nat) : Prop where
  ld : DataAt payload 0xfff910 s
  out : BytesAt s 0xfff630 i result

variable {im : Image} {s t : MachineState} {i r : Nat}

theorem Mem.keep (h : Mem s i) (m : ∀ a, t.getMem a = s.getMem a) : Mem t i :=
  ⟨fun j hj => (m _).trans (h.ld j hj),h.out.congr m⟩

theorem Mem.store (h : Mem s i) (hi : i < 440) :
    Mem (s.setByte (ptr i) (BitVec.ofNat 8 (byteOf result i))) (i+1) ∧
    MemEqOutside span s (s.setByte (ptr i) (BitVec.ofNat 8 (byteOf result i))) := by
  have out : MemEqOutside span s (s.setByte (ptr i) (BitVec.ofNat 8 (byteOf result i))) :=
    Lz.setByte_outside (B := 0xfff630) s (by decide) (by decide) hi _
  refine ⟨⟨?_,?_⟩,out⟩
  · intro j hj
    refine (out _ ?_).trans (h.ld j hj)
    have len : payload.length = 528 := rfl
    rw [len] at hj
    simp only [span,List.forall_mem_singleton,bv_ofNat_toNat_of_lt (by omega : 0xfff910+8*j < 2^64)]
    omega
  · intro j hj
    unfold ptr W
    by_cases eq : j = i
    · subst j; exact getByte_setByte_eq ..
    rw [getByte_setByte_ne _ _ _ _ (fun e => eq (by
      have := Lz.W_inj (a:=0xfff630+j) (b:=0xfff630+i) (by omega) (by omega) e
      omega))]
    exact h.out j (by omega)

structure BaseAt (s : MachineState) (i r : Nat) : Prop where
  sp : s.getReg .x2 = W 0xfff630
  wp : s.getReg .x10 = ptr i
  lim : s.getReg .x11 = W 0xfff7e8
  rp : s.getReg .x28 = src r
  mem : Mem s i

structure Row (s : MachineState) (i : Nat) (v : Word) (j : Nat) : Prop extends BaseAt s j (rd i) where
  val : s.getReg .x6 = v
  last : s.getReg .x7 = stop i
  delta : s.getReg .x12 = stride i
  bound : s.getReg .x13 = threshold i

def setup := indices.take 4
def head := (indices.drop 6).take 5
def bump := (indices.drop 12).take 3
def reset := (indices.drop 15).take 1
def more := (indices.drop 16).take 1
def nextToken := (indices.drop 17).take 1

shrincs_block setupB := symRun {} setup 0x1000#64 4
shrincs_block headB := symRun {} head 0x1000#64 5
shrincs_block bumpB := symRun {} bump 0x1000#64 3
shrincs_block resetB := symRun {} reset 0x1000#64 1
shrincs_block moreB := symRun {} more 0x1000#64 1
shrincs_block nextB := symRun {} nextToken 0x1000#64 1

theorem setup_run (hc : CodeAt im 0x33e4 indices) (hp : s.pc = 0x33e4)
    (hr : s.getReg .x2 = W 0xfff910) (ld : DataAt payload 0xfff910 s) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x33f4 ∧ BaseAt t 0 14 ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x33e4 setup := CodeAt.sub hc 0 4 (by decide)
  refine ⟨_,symRun_reloc setupB rfl c s hp trivial,rfl,
    ⟨?_,?_,?_,?_,⟨fun j hj => ld j hj,fun j hj => by omega⟩⟩,fun _ => rfl⟩
  all_goals simp only [SymState.toState_getReg,setupB.res,RegFile.get,E.eval,BinOp.eval,hr]; rfl

theorem get_input (h : DataAt payload 0xfff910 s) (hr : r < 528) :
    (s.getByte (src r)).zeroExtend 64 = input r := by
  have len : payload.length = 528 := rfl
  unfold src input
  rw [Lz.getByte_of_dataAt (D := 0xfff910) (by decide) h r (by rw [len]; omega) (by omega)]

theorem head_run (hc : CodeAt im 0x33e4 indices) (hp : s.pc = 0x33f4)
    (h : BaseAt s i r) (ok : Header i r) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x3410 ∧ Row t i (x i) i ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hr,er,ex,ed,eb,es⟩ := ok
  have a0 : s.getReg .x28 + signExtend12 0#12 = src r := by rw [h.rp]; exact BitVec.add_zero _
  have v0 : accessValid (s.getReg .x28 + signExtend12 0#12) 1 = true := by
    rw [a0]
    refine accessValid_of_nat _ 1 ?_ (Nat.mod_one _)
    unfold src W MEMORY_BYTES
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have one := Steps.of_lbu (rd := .x6) (rs1 := .x28) (off := 0#12)
    ((CodeAt.fetch_at hc 4 0x000e4303#32 rfl s hp).trans rfl) v0
  rw [a0,get_input (r:=r) h.mem.ld (by omega)] at one
  let u := (s.setReg .x6 (input r)).setPC (s.pc+4)
  have pu : u.pc = 0x33f8 := by change s.pc + 4 = _; rw [hp]; rfl
  have a1 : u.getReg .x28 + signExtend12 1#12 = src (r+1) := by
    change s.getReg .x28 + 1#64 = _
    rw [h.rp,src,src,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  have v1 : accessValid (u.getReg .x28 + signExtend12 1#12) 1 = true := by
    rw [a1]
    refine accessValid_of_nat _ 1 ?_ (Nat.mod_one _)
    unfold src W MEMORY_BYTES
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have two := Steps.of_lbu (rd := .x7) (rs1 := .x28) (off := 1#12)
    ((CodeAt.fetch_at hc 5 0x001e4383#32 rfl u pu).trans rfl) v1
  have ld : DataAt payload 0xfff910 u := fun j hj => h.mem.ld j hj
  rw [a1,get_input ld hr] at two
  let v := (u.setReg .x7 (input (r+1))).setPC (u.pc+4)
  have pv : v.pc = 0x33fc := by change u.pc + 4 = _; rw [pu]; rfl
  have c : CodeAt im 0x33fc head := CodeAt.sub hc 6 5 (by decide)
  have three := symRun_reloc headB rfl c v pv trivial
  refine ⟨_,(one.trans two).trans three,rfl,
    ⟨⟨h.sp,h.wp,h.lim,?_,h.mem.keep (fun _ => rfl)⟩,ex.symm,Eq.trans ?_ es.symm,ed.symm,eb.symm⟩,
    fun _ => rfl⟩
  · change s.getReg .x28 + 2#64 = _
    rw [h.rp,er,src,src,← Nat.add_assoc]
    exact bv_ofNat_add _ 2
  · change (input (r+1) &&& 31) + s.getReg .x10 = _
    rw [h.wp]

theorem write_run (hc : CodeAt im 0x33e4 indices) (hp : s.pc = 0x3410)
    (h : Row s i (x i) i) (hi : i < 440) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if x i+1 = threshold i then 0x3420 else 0x3424) ∧
      Row t i (x i+1) (i+1) ∧ MemEqOutside span s t := by
  have store := Lz.sb_step hc 11 (w := 0x00650023#32) (rs1 := .x10) (rs2 := .x6)
    rfl rfl hp (B := 0xfff630) (n:=440) (x:=byteOf result i) (by decide) hi h.wp h.val
  let u := (s.setByte (ptr i) (BitVec.ofNat 8 (byteOf result i))).setPC (s.pc+4)
  have pu : u.pc = 0x3414 := by change s.pc+4 = _; rw [hp]; rfl
  obtain ⟨mu,fr⟩ := h.mem.store hi
  have c : CodeAt im 0x3414 bump := CodeAt.sub hc 12 3 (by decide)
  have run := symRun_reloc bumpB rfl c u pu trivial
  have add : s.getReg .x10+1#64 = ptr (i+1) := by
    rw [h.wp,ptr,ptr,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  have val : s.getReg .x6+1#64 = x i+1 := by rw [h.val]; rfl
  refine ⟨_,store.trans run,?_,⟨⟨h.sp,add,h.lim,h.rp,mu.keep (fun _ => rfl)⟩,
    val,h.last,h.delta,h.bound⟩,fun a ha => fr a ha⟩
  change (if (s.getReg .x6+1#64 != s.getReg .x13) = true then 4112#64 else 4108#64) +
    (0x3414#64 - 0x1000#64) = _
  simp only [val,h.bound,bne_iff_ne]
  by_cases e : x i+1 = threshold i
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem emit_run (hc : CodeAt im 0x33e4 indices) (hp : s.pc = 0x3410)
    (h : Row s i (x i) i) (hi : i < 440) :
    ∃ t, Steps im s (pay i) (pay i) t ∧ t.pc = (if ptr (i+1) = stop i then 0x3428 else 0x3410) ∧
      Row t i (after i) (i+1) ∧ MemEqOutside span s t := by
  obtain ⟨u,pre,pu,hu,fr⟩ := write_run hc hp h hi
  have midway : ∃ v, Steps im s (pay i-1) (pay i-1) v ∧ v.pc = 0x3424 ∧
      Row v i (after i) (i+1) ∧ MemEqOutside span s v := by
    by_cases e : x i+1 = threshold i
    · rw [if_pos e] at pu
      have c : CodeAt im 0x3420 reset := CodeAt.sub hc 15 1 (by decide)
      have go := symRun_reloc resetB rfl c u pu trivial
      rw [pay,after,if_pos e,if_pos e]
      refine ⟨_,pre.trans go,rfl,⟨⟨hu.sp,hu.wp,hu.lim,hu.rp,hu.mem.keep (fun _ => rfl)⟩,
        ?_,hu.last,hu.delta,hu.bound⟩,fun a ha => fr a ha⟩
      change u.getReg .x6 - u.getReg .x12 = _
      rw [hu.val,hu.delta]
    · rw [if_neg e] at pu
      rw [pay,after,if_neg e,if_neg e]
      exact ⟨u,pre,pu,hu,fr⟩
  obtain ⟨v,run,pv,hv,out⟩ := midway
  have c : CodeAt im 0x3424 more := CodeAt.sub hc 16 1 (by decide)
  have go := symRun_reloc moreB rfl c v pv trivial
  have k : pay i-1+1 = pay i := by unfold pay; split <;> decide
  refine ⟨_,(run.trans go).of_eq k k,?_,⟨⟨hv.sp,hv.wp,hv.lim,hv.rp,hv.mem.keep (fun _ => rfl)⟩,
    hv.val,hv.last,hv.delta,hv.bound⟩,fun a ha => out a ha⟩
  change (if (v.getReg .x10 != v.getReg .x7) = true then 4076#64 else 4100#64) +
    (0x3424#64 - 0x1000#64) = _
  simp only [hv.wp,hv.last,bne_iff_ne]
  by_cases e : ptr (i+1) = stop i
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem token_run (hc : CodeAt im 0x33e4 indices) (hp : s.pc = 0x3428) (h : BaseAt s i r) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if ptr i = W 0xfff7e8 then 0x342c else 0x33f4) ∧
      BaseAt t i r ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3428 nextToken := CodeAt.sub hc 17 1 (by decide)
  refine ⟨_,symRun_reloc nextB rfl c s hp trivial,?_,⟨h.sp,h.wp,h.lim,h.rp,h.mem.keep (fun _ => rfl)⟩,
    fun _ => rfl⟩
  change (if (s.getReg .x10 != s.getReg .x11) = true then 4044#64 else 4100#64) +
    (0x3428#64 - 0x1000#64) = _
  simp only [h.wp,h.lim,bne_iff_ne]
  by_cases e : ptr i = W 0xfff7e8
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem loop_run (hc : CodeAt im 0x33e4 indices) (n : Nat) (endEq : i+n=440) (hi : i < 440)
    (hp : s.pc = 0x3410) (h : Row s i (x i) i) :
    ∃ t, Steps im s (cost i) (cost i) t ∧ t.pc = 0x342c ∧ BaseAt t 440 116 ∧
      MemEqOutside span s t := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have ok := checked hi
    obtain ⟨u,pre,pu,hu,fr⟩ := emit_run hc hp h hi
    unfold valid at ok
    by_cases e : ptr (i+1) = stop i
    · rw [if_pos e] at ok pu
      obtain ⟨v,step,pv,hv,mv⟩ := token_run hc pu hu.toBaseAt
      by_cases done : ptr (i+1) = W 0xfff7e8
      · rw [if_pos done] at ok pv
        obtain ⟨ie,re,ce⟩ := of_decide_eq_true ok
        rw [ie,re] at hv
        exact ⟨v,(pre.trans step).of_eq ce.symm ce.symm,pv,hv,
          fun a ha => (mv a).trans (fr a ha)⟩
      · rw [if_neg done] at ok pv
        obtain ⟨lt,c,ce⟩ := of_decide_eq_true ok
        obtain ⟨w,go,pw,hw,mw⟩ := head_run hc pv hv c
        obtain ⟨t,rest,pt,ht,mt⟩ := ih (i := i+1) (by omega) lt pw hw
        exact ⟨t,(((pre.trans step).trans go).trans rest).of_eq ce.symm ce.symm,pt,ht,
          fun a ha => (mt a ha).trans ((mw a).trans ((mv a).trans (fr a ha)))⟩
    · rw [if_neg e] at ok pu
      obtain ⟨lt,re,xe,de,be,se,ce⟩ := of_decide_eq_true ok
      have row : Row u (i+1) (x (i+1)) (i+1) := by
        refine ⟨?_,hu.val.trans xe.symm,hu.last.trans se.symm,hu.delta.trans de.symm,
          hu.bound.trans be.symm⟩
        rw [re]
        exact hu.toBaseAt
      obtain ⟨t,rest,pt,ht,mt⟩ := ih (i := i+1) (by omega) lt pu row
      exact ⟨t,(pre.trans rest).of_eq ce.symm ce.symm,pt,ht,fr.trans mt⟩

end Index

theorem index_run {im : Image} {s : MachineState} (hc : CodeAt im 0x33e4 indices)
    (hp : s.pc = 0x33e4) (hr : s.getReg .x2 = W 0xfff910) (ld : DataAt payload 0xfff910 s) :
    ∃ t, Steps im s 2719 2719 t ∧ t.pc = 0x342c ∧ t.getReg .x2 = W 0xfff630 ∧
      t.getReg .x10 = W 0xfff7e8 ∧ t.getReg .x28 = W 0xfff984 ∧
      DataAt (wordsLE (FoldStream.cells.take 55)) 0xfff630 t ∧
      MemEqOutside [(0xfff630,0xfff7e8)] s t := by
  obtain ⟨u,pre,pu,hu,mu⟩ := Index.setup_run hc hp hr ld
  obtain ⟨v,go,pv,hv,mv⟩ := Index.head_run hc pu hu Index.initial.1
  obtain ⟨t,rest,pt,ht,mt⟩ := Index.loop_run hc 440 rfl (by decide) pv hv
  exact ⟨t,((pre.trans go).trans rest).of_eq Index.initial.2 Index.initial.2,
    pt,ht.sp,ht.wp,ht.rp,ht.mem.out.dataAt (by decide) (by decide) (by decide) rfl Index.target,
    fun a ha => (mt a ha).trans ((mv a).trans (mu a))⟩

end ShrincsGolfCandidate.S2769.Machine.VTape

/-! ### From ty-perbole's PR 1006 (d31e404c), `VTapeDict.lean`, adapted: decoder pcs +0xe0, data addresses +0x600.
Their file header:
  Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
  Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
  Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
  Modified 2026-12-16. Count the mask loop and share the pair-output routines.
  Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
  Yukon, 2026-12-16. Expand the verifier fold dictionary in place.
  Word framing adapted from PiHiker's RankMemory and RankBytes and
  matejbester's SrRead (PR 974). All checks use the Lean kernel.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VTape

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive
open Lz (W)

set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

namespace Dict

def src (i : Nat) := 0xfff984 + 2*i
def dst (i : Nat) := 0xfff7e8 + 4*i

def key (i : Nat) : Word :=
  let a := 116 + 2*i
  let m := bytesToWordLE ((payload.drop (8*(a/8))).take 8)
  (extractHalfword m (a%8/2)).zeroExtend 64

def decode (x : Word) : Word :=
  let y := (x &&& 63#64) <<< (3 : Nat)
  ((x >>> (6 : Nat)) <<< (16 : Nat)) + (y + (y <<< (3 : Nat))) + 0x3608#64

def value (i : Nat) : Word := if key i = 0#64 then 0 else decode (key i)
def price (i : Nat) : Nat := if key i = 0#64 then 2 else 10
def bill : Nat → Nat
  | 0 => 0
  | n+1 => bill n + (price n + 1 + 3)

theorem bill_eq : bill 206 = 2756 := by decide +kernel

def out := wordsLE (FoldStream.cells.drop 55)
def expected (j : Nat) := bytesToWordLE ((out.drop (8*j)).take 8)

theorem verified (j : Nat) (hj : j < 103) :
    (value (2*j)).truncate 32 = extractWord32 (expected j) 0 ∧
    (value (2*j+1)).truncate 32 = extractWord32 (expected j) 1 := by
  have checked : (List.range 103).all (fun k => decide (
      (value (2*k)).truncate 32 = extractWord32 (expected k) 0 ∧
      (value (2*k+1)).truncate 32 = extractWord32 (expected k) 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked j (List.mem_range.mpr hj))

def read (s : MachineState) (p : Nat) := s.getWord32 (W p)

structure Frame (a b : Nat) (s t : MachineState) : Prop where
  slot : ∀ i, i%4=0 → i+4 ≤ MEMORY_BYTES → (i < a ∨ b ≤ i) → read t i = read s i
  mem : ∀ q : Word, (q.toNat < a-a%8 ∨ b ≤ q.toNat) → t.getMem q = s.getMem q

private theorem halves (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0 = v ∧
    extractWord32 (replaceWord32 w 1 v) 1 = v ∧
    extractWord32 (replaceWord32 w 1 v) 0 = extractWord32 w 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp [extractWord32, replaceWord32, hi,
      show 32+i < 64 by omega, show i < 64 by omega]
  · rw [show 4294967295#64 = (BitVec.allOnes 32).zeroExtend 64 by rfl]
    rw [BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · rw [show 4294967295#32 = BitVec.allOnes 32 by rfl]
    simp only [BitVec.getElem_allOnes, implies_true]

private theorem keepHigh (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1 = extractWord32 w 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractWord32, replaceWord32, hi, show 32+i < 64 by omega, show i < 64 by omega,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
  rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
  simp

theorem put (s : MachineState) (p : Nat) (v : BitVec 32)
    (ha : p%4 = 0) (hz : p+4 ≤ MEMORY_BYTES) :
    let t := s.setWord32 (W p) v
    read t p = v ∧ Frame p (p+4) s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pt : (W p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
  intro t
  have off : p%8/4=0 ∨ p%8/4=1 := by omega
  refine ⟨?_,?_,?_⟩
  · simp only [read,t,MachineState.getWord32,MachineState.setWord32,
      MachineState.getMem_setMem_eq,byteOffset_eq,pt]
    rcases off with e|e <;> rw [e]
    · exact (halves _ _).1
    · exact (halves _ _).2.1
  · intro i hi hn ho
    have it : (W i).toNat = i := bv_ofNat_toNat_of_lt (by omega)
    simp only [read,t,MachineState.getWord32,MachineState.setWord32,byteOffset_eq,pt,it]
    by_cases he : alignToDword (W i) = alignToDword (W p)
    · have back := congrArg BitVec.toNat he
      rw [alignToDword_toNat,alignToDword_toNat,pt,it] at back
      rw [he,MachineState.getMem_setMem_eq]
      rcases off with e|e
      · rw [e,show i%8/4=1 by omega,keepHigh]
      · rw [e,show i%8/4=0 by omega,(halves _ _).2.2]
    · rw [MachineState.getMem_setMem_ne he]
  · intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,← BitVec.toNat_inj,alignToDword_toNat,pt]
    omega

private theorem half32 (w : Word) (d : Nat) (hd : d < 8) :
    (extractHalfword w (d/2)).toNat =
    (extractWord32 w (d/4)).toNat / 2^(16*(d%4/2)) % 65536 := by
  interval_cases d <;>
    simp [extractHalfword, extractWord32, BitVec.toNat_ushiftRight] <;> omega

private theorem unique (w v : Word)
    (lo : extractWord32 w 0 = extractWord32 v 0)
    (hi : extractWord32 w 1 = extractWord32 v 1) : w = v := by
  have a := congrArg BitVec.toNat lo
  have b := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight] at a b
  apply BitVec.eq_of_toNat_eq
  omega


variable {s t : MachineState} {i : Nat} {im : Image}

structure Data (s : MachineState) (i : Nat) : Prop where
  wrote : ∀ j < i, read s (dst j) = (value j).truncate 32
  next : ∀ j, i ≤ j → j < 206 → (s.getHalfword (W (src j))).zeroExtend 64 = key j

theorem initial (ld : DataAt payload 0xfff910 s) : Data s 0 := by
  refine ⟨by intro j hj; omega,?_⟩
  intro j _ hj
  have sl : (W (src j)).toNat = src j := bv_ofNat_toNat_of_lt (by unfold src; omega)
  have align : alignToDword (W (src j)) = W (0xfff910+8*((116+2*j)/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sl,bv_ofNat_toNat_of_lt (by omega)]
    unfold src; omega
  have len : payload.length = 528 := by decide +kernel
  rw [MachineState.getHalfword,align,byteOffset_eq,sl,ld _ (by rw [len]; omega),
      show src j % 8 = (116+2*j)%8 by unfold src; omega]
  rfl

theorem Data.keep (d : Data s i) (h : ∀ q, t.getMem q = s.getMem q) : Data t i := by
  constructor
  · intro j hj
    simp only [read,MachineState.getWord32,h]
    exact d.wrote j hj
  · intro j lo hi
    simp only [MachineState.getHalfword,h]
    exact d.next j lo hi

/-- The store and the last unread LHU can share a dword. They are
    always in distinct 32-bit slots, even on the penultimate pass. -/
theorem Data.step (d : Data s i) (hi : i < 206)
    (write : read t (dst i) = (value i).truncate 32)
    (fr : Frame (dst i) (dst i+4) s t) : Data t (i+1) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  constructor
  · intro j hj
    by_cases eq : j = i
    · exact eq.symm ▸ write
    · exact (fr.slot (dst j) (by unfold dst; omega) (by unfold dst; omega)
        (.inl (by unfold dst; omega))).trans (d.wrote j (by omega))
  · intro j lo hj
    have keep := fr.slot (src j - src j%4) (by unfold src; omega)
      (by unfold src; omega) (.inr (by unfold src dst; omega))
    have h : t.getHalfword (W (src j)) = s.getHalfword (W (src j)) := by
      have sl : (W (src j)).toNat = src j := bv_ofNat_toNat_of_lt (by unfold src; omega)
      have al : (W (src j-src j%4)).toNat = src j-src j%4 :=
        bv_ofNat_toNat_of_lt (by unfold src; omega)
      have ae : alignToDword (W (src j-src j%4)) = alignToDword (W (src j)) := by
        apply BitVec.eq_of_toNat_eq
        rw [alignToDword_toNat,alignToDword_toNat,sl,al]; omega
      simp only [read,MachineState.getWord32,ae,byteOffset_eq,al,
        show (src j-src j%4)%8/4=src j%8/4 by omega] at keep
      apply BitVec.eq_of_toNat_eq
      simp only [MachineState.getHalfword,byteOffset_eq,sl,
        half32 _ (src j%8) (by omega),keep]
    rw [h]
    exact d.next j (by omega) hj

theorem Data.result (d : Data s 206) : DataAt out 0xfff7e8 s := by
  intro j hj
  have len : out.length = 824 := by rw [out,wordsLE_length,List.length_drop,FoldStream.cells_len]
  rw [len] at hj
  have lo := d.wrote (2*j) (by omega)
  have hi := d.wrote (2*j+1) (by omega)
  have cv := verified j (by omega)
  have a (k : Nat) (hk : k < 206) : (W (dst k)).toNat = dst k :=
    bv_ofNat_toNat_of_lt (by unfold dst; omega)
  have eq (k : Nat) (hk : k < 206) (he : k/2=j) :
      alignToDword (W (dst k)) = W (0xfff7e8+8*j) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,a k hk,bv_ofNat_toNat_of_lt (by omega)]
    unfold dst; omega
  rw [read,MachineState.getWord32,eq _ (by omega) (by omega),byteOffset_eq,a _ (by omega),
    show dst (2*j)%8/4 = 0 by unfold dst; omega] at lo
  rw [read,MachineState.getWord32,eq _ (by omega) (by omega),byteOffset_eq,a _ (by omega),
    show dst (2*j+1)%8/4 = 1 by unfold dst; omega] at hi
  exact unique _ _ (lo.trans cv.1) (hi.trans cv.2)

shrincs_block setupBlock := symRun {} ((dictionary.drop 0).take 2) 0x342c#64 2
shrincs_block mathBlock := symRun {} ((dictionary.drop 4).take 8) 0x343c#64 8
shrincs_block advanceBlock := symRun {} ((dictionary.drop 13).take 3) 0x3460#64 3
shrincs_block doneBlock := symRun {} ((dictionary.drop 16).take 1) 0x346c#64 1

structure Regs (s : MachineState) (i : Nat) : Prop where
  sp : s.getReg .x2 = W 0xfff630
  base : s.getReg .x11 = 0x3608#64
  dest : s.getReg .x10 = W (dst i)
  ptr : s.getReg .x28 = W (src i)

def pos (i : Nat) : Word := if i=206 then 0x346c#64 else 0x3434#64

theorem load (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3434)
    (hi : i < 206) (r : Regs s i) (d : Data s i) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = 0x3438 ∧ Regs u i ∧
      u.getReg .x6 = key i ∧ ∀ q, u.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.LHU .x6 .x28 0)) :=
    (CodeAt.fetch_at hc 2 0x000e5303#32 rfl s hp).trans rfl
  have addr : s.getReg .x28 + signExtend12 0#12 = W (src i) := by
    rw [r.ptr]; exact BitVec.add_zero _
  have acc : accessValid (W (src i)) 2 = true := by
    have hm : MEMORY_BYTES = 2^24 := rfl
    unfold src
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setReg .x6 ((s.getHalfword (W (src i))).zeroExtend 64)).setPC (s.pc+4)
  have st : ordinaryStep s (.base (.LHU .x6 .x28 0)) = some u := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,u]
  refine ⟨u,Steps.step hf st (Steps.refl _),?_,⟨r.sp,r.base,r.dest,r.ptr⟩,?_,fun _ => rfl⟩
  · change s.pc+4 = _
    rw [hp]; rfl
  · exact d.next i le_rfl hi

theorem front (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3434)
    (hi : i < 206) (r : Regs s i) (d : Data s i) :
    ∃ u, Steps im s (price i) (price i) u ∧ u.pc = 0x345c ∧ Regs u i ∧
      u.getReg .x6 = value i ∧ ∀ q, u.getMem q = s.getMem q := by
  obtain ⟨v,sv,pv,rv,x,m⟩ := load hc hp hi r d
  have hf : fetch im v = some (.base (.BEQ .x6 .x0 36)) :=
    (CodeAt.fetch_at hc 3 0x02030263#32 rfl v pv).trans rfl
  let w := v.setPC (if key i = 0#64 then 0x345c else 0x343c)
  have br : Steps im v 1 1 w := by
    refine Steps.step hf ?_ (Steps.refl _)
    change some (if (v.getReg .x6 == 0#64) = true then v.setPC (v.pc+36)
      else v.setPC (v.pc+4)) = some w
    simp only [x,beq_iff_eq,pv,w]
    split <;> rfl
  by_cases z : key i = 0#64
  · rw [price,if_pos z,value,if_pos z]
    exact ⟨w,sv.trans br,if_pos z,⟨rv.sp,rv.base,rv.dest,rv.ptr⟩,x.trans z,m⟩
  · rw [price,if_neg z,value,if_neg z]
    have pw : w.pc = 0x343c := if_neg z
    have run := symRun_sound mathBlock (CodeAt.sub hc 4 8 (by decide)) w pw trivial
    refine ⟨_,(sv.trans br).trans run,rfl,⟨rv.sp,rv.base,rv.dest,rv.ptr⟩,?_,m⟩
    have w6 : w.getReg .x6 = key i := x
    have w11 : w.getReg .x11 = 0x3608#64 := rv.base
    simp only [Result.toState,SymState.toState_getReg,mathBlock.res,RegFile.get,RegFile.set,
      E.eval,BinOp.eval,w6,w11]
    rfl

theorem store (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x345c)
    (hi : i < 206) (r : Regs s i) (x : s.getReg .x6 = value i) (d : Data s i) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x3460 ∧ Regs t i ∧ Data t (i+1) ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  have hf : fetch im s = some (.base (.SW .x10 .x6 0)) :=
    (CodeAt.fetch_at hc 12 0x00652023#32 rfl s hp).trans rfl
  have addr : s.getReg .x10 + signExtend12 0#12 = W (dst i) := by
    rw [r.dest]; exact BitVec.add_zero _
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (W (dst i)) 4 = true := by
    unfold dst
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let t := (s.setWord32 (W (dst i)) ((value i).truncate 32)).setPC (s.pc+4)
  have st : ordinaryStep s (.base (.SW .x10 .x6 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,t,x]
  obtain ⟨wr,fr⟩ := put s (dst i) ((value i).truncate 32)
    (by unfold dst; omega) (by unfold dst; omega)
  refine ⟨t,Steps.step hf st (Steps.refl _),?_,⟨r.sp,r.base,r.dest,r.ptr⟩,?_,?_⟩
  · change s.pc+4 = _
    rw [hp]; rfl
  · exact d.step hi wr ⟨fr.slot,fr.mem⟩
  · intro q hq
    apply fr.mem
    have bound := hq (0xfff7e8,0xfffb20) (List.mem_singleton.mpr rfl)
    dsimp only at bound
    unfold dst; omega

theorem advance (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3460)
    (hi : i < 206) (r : Regs s i) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pos (i+1) ∧ Regs t (i+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  have run := symRun_sound advanceBlock (CodeAt.sub hc 13 3 (by decide)) s hp trivial
  have a : s.getReg .x28 + 2#64 = W (src (i+1)) := by
    rw [r.ptr,show src (i+1) = src i+2 by unfold src; omega]
    exact bv_ofNat_add _ 2
  have b : s.getReg .x10 + 4#64 = W (dst (i+1)) := by
    rw [r.dest,show dst (i+1) = dst i+4 by unfold dst; omega]
    exact bv_ofNat_add _ 4
  have done : s.getReg .x28 + 2#64 = s.getReg .x10 + 4#64 ↔ i+1 = 206 := by
    rw [a,b,← BitVec.toNat_inj]
    unfold src dst
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨_,run,?_,⟨r.sp,r.base,b,a⟩,fun _ => rfl⟩
  change (if s.getReg .x28 + 2#64 != s.getReg .x10 + 4#64 then 0x3434#64 else 0x346c#64)
    = pos (i+1)
  simp only [bne_iff_ne,ne_eq,done,ite_not,pos]

theorem loop (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x3434)
    (r : Regs s 0) (d : Data s 0) (n : Nat) (hn : n ≤ 206) :
    ∃ t, Steps im s (bill n) (bill n) t ∧ t.pc = pos n ∧ Regs t n ∧ Data t n ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  induction n with
  | zero => exact ⟨s,Steps.refl _,hp,r,d,MemEqOutside.refl _ _⟩
  | succ n ih =>
    obtain ⟨u,su,pu,ru,du,mu⟩ := ih (by omega)
    rw [pos,if_neg (by omega)] at pu
    obtain ⟨v,uv,pv,rv,x,mv⟩ := front hc pu hn ru du
    obtain ⟨w,vw,pw,rw',dw,mw⟩ := store hc pv hn rv x (du.keep mv)
    obtain ⟨t,wt,pt,rt,mt⟩ := advance hc pw hn rw'
    refine ⟨t,su.trans ((uv.trans vw).trans wt),pt,rt,dw.keep mt,?_⟩
    exact fun q hq => (mt q).trans ((mw q hq).trans ((mv q).trans (mu q hq)))

end Dict

theorem dict_run {im : Image} {s : MachineState}
    (hc : CodeAt im 0x342c dictionary) (hp : s.pc = 0x342c)
    (hr : s.getReg .x2 = W 0xfff630) (h10 : s.getReg .x10 = W 0xfff7e8)
    (h28 : s.getReg .x28 = W 0xfff984) (ld : DataAt payload 0xfff910 s) :
    ∃ t, Steps im s 2759 2759 t ∧ t.pc = 0x30d8 ∧ t.getReg .x2 = W 0xfff630 ∧
      DataAt (wordsLE (FoldStream.cells.drop 55)) 0xfff7e8 t ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  have pre := symRun_sound Dict.setupBlock (CodeAt.sub hc 0 2 (by decide)) s hp trivial
  let u := Dict.setupBlock.res.toState s
  have r : Dict.Regs u 0 := ⟨hr,rfl,h10,h28⟩
  have d : Dict.Data u 0 := (Dict.initial ld).keep (fun _ => rfl)
  obtain ⟨v,uv,pv,rv,dv,m⟩ := Dict.loop hc rfl r d 206 le_rfl
  rw [Dict.bill_eq] at uv
  have endPC : v.pc = 0x346c := pv
  have post := symRun_sound Dict.doneBlock (CodeAt.sub hc 16 1 (by decide)) v endPC trivial
  refine ⟨_,(pre.trans uv).trans post,rfl,rv.sp,?_,?_⟩
  · exact fun i hi => dv.result i hi
  · exact fun q hq => m q hq

end ShrincsGolfCandidate.S2769.Machine.VTape

namespace ShrincsGolfCandidate.S2769.Machine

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

private theorem vdp_at : CodeAt verifyImage VF_PC_boot Vdp.synthCode := by
  have code : bootWords = Vdp.synthCode := by decide +kernel
  rw [← code]
  exact codeAt_boot

private theorem vdp_keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
    readBuffer t 80 2754 = readBuffer s 80 2754 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2754))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

/-- Reconstruct the table loader's input (after ty-perbole's PR 1006). The index pass ends before the
stored payload. The dictionary pass starts immediately after the index output and stops before the
generated-rank seeds. -/
private theorem tape_restore {u : MachineState}
    (pc : u.pc = 0x33e4) (sp : u.getReg .x2 = W 0xfff910)
    (blank : Vdp.Blank u)
    (ld : DataAt (VTape.payload ++ RankBoot.sgCompact) 0xfff910 u) :
    ∃ w, Steps verifyImage u 5478 5478 w ∧ w.pc = 0x30d8 ∧
      w.getReg .x2 = W 0xfff630 ∧ Vdp.Blank w ∧
      DataAt (FoldStream.src ++ RankBoot.sgCompact) 0xfff630 w ∧
      MemEqOutside [(0xfff630,0xfffb20)] u w := by
  obtain ⟨tape,ranks⟩ := DpBoot.split_data (b := 0xfffb20) ld
    (by rw [VTape.payload_length]) (by rw [VTape.payload_length])
  obtain ⟨v,uv,vp,vs,v10,v28,idx,vm⟩ :=
    VTape.index_run codeAt_indices pc sp tape
  have packet : DataAt VTape.payload 0xfff910 v := by
    apply Vdp.keep_data tape _ (by rw [VTape.payload_length]; decide)
    intro x lo _
    exact vm x (by simp; omega)
  obtain ⟨w,vw,wp,ws,dict,wm⟩ :=
    VTape.dict_run codeAt_dictionary vp vs v10 v28 packet
  have frame : MemEqOutside [(0xfff630,0xfffb20)] u w := by
    intro x hx
    simp at hx
    exact (wm x (by simp; omega)).trans (vm x (by simp; omega))
  have fresh : Vdp.Blank w := by
    intro q hq hlt
    have qnat : (W q).toNat = q := bv_ofNat_toNat_of_lt (by omega)
    exact (frame (W q) (by simp only [List.mem_singleton,forall_eq]; rw [qnat]; omega)).trans (blank q hq hlt)
  have len : (wordsLE (FoldStream.cells.take 55)).length = 440 := by
    rw [wordsLE_length,List.length_take,FoldStream.cells_len,Nat.min_eq_left (by decide)]
  have idx' : DataAt (wordsLE (FoldStream.cells.take 55)) 0xfff630 w := by
    apply Vdp.keep_data idx _ (by rw [len]; decide)
    intro x _ hi
    rw [len] at hi
    exact wm x (by simp; omega)
  have fold : DataAt FoldStream.src 0xfff630 w := by
    have both := joinData idx' dict (by rw [len]) (by rw [len])
    unfold wordsLE at both
    rw [← List.flatMap_append,List.take_append_drop] at both
    exact both
  have packed : DataAt RankBoot.sgCompact 0xfffb20 w := by
    apply Vdp.keep_data ranks _ (by rw [RankBoot.sgCompact_len]; decide)
    intro x lo _
    exact frame x (by simp; omega)
  exact ⟨w,uv.trans vw,wp,ws,fresh,
    joinData fold packed (by rw [FoldStream.src_len]) (by rw [FoldStream.src_len]),frame⟩

/-- Recover the old logical verifier data. The compact image has a higher
load address. Below the scratch region, all initial zeroes are preserved. -/
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 113429 113429 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ RodataAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  intro s
  obtain ⟨hpc, hr, hpk, hmsg, hsig, hro, hzero⟩ := verify_init msg pk sig
  let u := surviveEntry.res.toState s
  have he := symRun_sound surviveEntry codeAt_entry s hpc
    (by simp [Result.obligs, surviveEntry.res, Oblig.all])
  have blank : Vdp.Blank u := by
    intro a ha hb
    change s.getMem (W a) = _
    apply hzero
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega
  have packet : DataAt (VTape.payload ++ RankBoot.sgCompact) 0xfff910 u := by
    intro i hi
    exact hro i hi
  obtain ⟨w,uw,wp,ws,fresh,load,decoded⟩ := tape_restore (u := u) rfl hr blank packet
  obtain ⟨t,ht,hentry,hra,hsp,data,frame⟩ :=
    Vdp.restore (Vdp.schedule vdp_at) (s := w) wp ws fresh load
  have hs : MemEqOutside [(0xfe05f0,0x1000000)] s t := by
    intro a ha
    have before : t.getMem a = w.getMem a := frame a ha
    simp at ha
    exact before.trans (decoded a (by simp; omega))
  have eq (a : Word) (h : a.toNat < 0xfe05f0) : t.getMem a = s.getMem a :=
    hs a (by simp [h])
  refine ⟨t,(he.trans uw).trans ht,hentry,hra,hsp,
    ⟨(eq _ (by decide)).trans hpk.1,(eq _ (by decide)).trans hpk.2⟩,?_,?_,?_,?_⟩
  · intro i hi
    have l : (BitVec.ofNat 64 (48+8*i)).toNat < 0xfe05f0 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (eq _ l).trans (hmsg i hi)
  · exact (vdp_keep_sig hs (by simp) (by simp)).trans hsig
  · unfold RodataAt
    rw [DpBoot.original]
    exact data
  · intro a lo hi
    exact (eq a hi).trans (hzero a lo (by unfold diskBase;omega))

end Survive
end ShrincsGolfCandidate.S2769.Machine
