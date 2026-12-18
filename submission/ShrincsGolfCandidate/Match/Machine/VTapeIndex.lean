-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); it replaces bruce-104's PR 1025 version (compact verifier entry and scaled dictionary arithmetic, 10,508 bytes) together with its header line; verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the index decoder moved down by 6 words to 0x3430; the setup's jump back follows.
-- Modified 2026-12-18 (Yukon, verify tramp): the first three setup words run at 0x1960 and jump back to the fourth at 0x3448 (5 steps for 4; 2,720 in all); the index decoder moved down by 6 words.
-- Modified 2026-12-18 (Yukon, verify foldhole): the index decoder moved down by 9 words to 0x3454; its addresses follow.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the payload is read at 0xfffc40; the pass subtracts 1,552 from x2; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): the payload (264 bytes) is read at 0xfffb70; the pass subtracts 1,344 from x2; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the payload is read at 0xfffa60; the pass subtracts 1,072 from x2; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the payload is read at 0xfffa10; the pass subtracts 992 from x2; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the payload is read at 0xfff990 (the disk is 128 bytes shorter); the pass subtracts 864 from x2; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk starts at 0xfff910 (0x600 higher: the rank part is 1,536 bytes shorter) and the decoder moved up by 56 words to 0x33e4; its addresses follow.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Copyright 2026 PiHiker. Distributed under the Apache License, Version 2.0.
-- Byte store and readback lemmas from Sikloon-btc's Lz, PR 983.
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.Machine.Lz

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
def src (r : Nat) := W (0xfffc40+r)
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
  r+1 < 264 ∧ rd i = r+2 ∧ x i = input r ∧ stride i = input (r+1) >>> 5 ∧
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

theorem initial : Header 0 14 ∧ 5+7+cost 0 = 2720 := by decide +kernel

theorem target : Lz.bytesMatch (wordsLE (FoldStream.cells.take 55)) result 0 = true := by
  decide +kernel

abbrev span : List (Nat × Nat) := [(0xfff630,0xfff7e8)]

structure Mem (s : MachineState) (i : Nat) : Prop where
  ld : DataAt payload 0xfffc40 s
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
    have len : payload.length = 264 := rfl
    rw [len] at hj
    simp only [span,List.forall_mem_singleton,bv_ofNat_toNat_of_lt (by omega : 0xfffc40+8*j < 2^64)]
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

/-- The first three setup words and the jump back to the fourth, in dead words of bgs_verify. -/
def setupHead : List (BitVec 32) := [0x00e10e13#32, 0x9f010113#32, 0x00010513#32, 0x2c50106f#32]
def setup := indices.take 1
def head := (indices.drop 3).take 5
def bump := (indices.drop 9).take 3
def reset := (indices.drop 12).take 1
def more := (indices.drop 13).take 1
def nextToken := (indices.drop 14).take 1

shrincs_block setupH := symRun {} setupHead 0x1960#64 5
shrincs_block setupB := symRun {} setup 0x1000#64 1
shrincs_block headB := symRun {} head 0x1000#64 5
shrincs_block bumpB := symRun {} bump 0x1000#64 3
shrincs_block resetB := symRun {} reset 0x1000#64 1
shrincs_block moreB := symRun {} more 0x1000#64 1
shrincs_block nextB := symRun {} nextToken 0x1000#64 1

theorem setup_run (hh : CodeAt im 0x1960 setupHead) (hc : CodeAt im 0x3430 indices) (hp : s.pc = 0x1960)
    (hr : s.getReg .x2 = W 0xfffc40) (ld : DataAt payload 0xfffc40 s) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = 0x3434 ∧ BaseAt t 0 14 ∧ ∀ a, t.getMem a = s.getMem a := by
  have one := symRun_sound setupH hh s hp trivial
  have c : CodeAt im 0x3430 setup := CodeAt.sub hc 0 1 (by decide)
  have two := symRun_reloc setupB rfl c (setupH.res.toState s) rfl trivial
  refine ⟨_,one.trans two,rfl,
    ⟨?_,?_,?_,?_,⟨fun j hj => ld j hj,fun j hj => by omega⟩⟩,fun _ => rfl⟩
  all_goals simp only [SymState.toState_getReg,Result.toState_getReg,setupB.res,setupH.res,RegFile.get,
    E.eval,BinOp.eval,hr]; rfl

theorem get_input (h : DataAt payload 0xfffc40 s) (hr : r < 264) :
    (s.getByte (src r)).zeroExtend 64 = input r := by
  have len : payload.length = 264 := rfl
  unfold src input
  rw [Lz.getByte_of_dataAt (D := 0xfffc40) (by decide) h r (by rw [len]; omega) (by omega)]

theorem head_run (hc : CodeAt im 0x3430 indices) (hp : s.pc = 0x3434)
    (h : BaseAt s i r) (ok : Header i r) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x3450 ∧ Row t i (x i) i ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hr,er,ex,ed,eb,es⟩ := ok
  have a0 : s.getReg .x28 + signExtend12 0#12 = src r := by rw [h.rp]; exact BitVec.add_zero _
  have v0 : accessValid (s.getReg .x28 + signExtend12 0#12) 1 = true := by
    rw [a0]
    refine accessValid_of_nat _ 1 ?_ (Nat.mod_one _)
    unfold src W MEMORY_BYTES
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have one := Steps.of_lbu (rd := .x6) (rs1 := .x28) (off := 0#12)
    ((CodeAt.fetch_at hc 1 0x000e4303#32 rfl s hp).trans rfl) v0
  rw [a0,get_input (r:=r) h.mem.ld (by omega)] at one
  let u := (s.setReg .x6 (input r)).setPC (s.pc+4)
  have pu : u.pc = 0x3438 := by change s.pc + 4 = _; rw [hp]; rfl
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
    ((CodeAt.fetch_at hc 2 0x001e4383#32 rfl u pu).trans rfl) v1
  have ld : DataAt payload 0xfffc40 u := fun j hj => h.mem.ld j hj
  rw [a1,get_input ld hr] at two
  let v := (u.setReg .x7 (input (r+1))).setPC (u.pc+4)
  have pv : v.pc = 0x343c := by change u.pc + 4 = _; rw [pu]; rfl
  have c : CodeAt im 0x343c head := CodeAt.sub hc 3 5 (by decide)
  have three := symRun_reloc headB rfl c v pv trivial
  refine ⟨_,(one.trans two).trans three,rfl,
    ⟨⟨h.sp,h.wp,h.lim,?_,h.mem.keep (fun _ => rfl)⟩,ex.symm,Eq.trans ?_ es.symm,ed.symm,eb.symm⟩,
    fun _ => rfl⟩
  · change s.getReg .x28 + 2#64 = _
    rw [h.rp,er,src,src,← Nat.add_assoc]
    exact bv_ofNat_add _ 2
  · change (input (r+1) &&& 31) + s.getReg .x10 = _
    rw [h.wp]

theorem write_run (hc : CodeAt im 0x3430 indices) (hp : s.pc = 0x3450)
    (h : Row s i (x i) i) (hi : i < 440) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if x i+1 = threshold i then 0x3460 else 0x3464) ∧
      Row t i (x i+1) (i+1) ∧ MemEqOutside span s t := by
  have store := Lz.sb_step hc 8 (w := 0x00650023#32) (rs1 := .x10) (rs2 := .x6)
    rfl rfl hp (B := 0xfff630) (n:=440) (x:=byteOf result i) (by decide) hi h.wp h.val
  let u := (s.setByte (ptr i) (BitVec.ofNat 8 (byteOf result i))).setPC (s.pc+4)
  have pu : u.pc = 0x3454 := by change s.pc+4 = _; rw [hp]; rfl
  obtain ⟨mu,fr⟩ := h.mem.store hi
  have c : CodeAt im 0x3454 bump := CodeAt.sub hc 9 3 (by decide)
  have run := symRun_reloc bumpB rfl c u pu trivial
  have add : s.getReg .x10+1#64 = ptr (i+1) := by
    rw [h.wp,ptr,ptr,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  have val : s.getReg .x6+1#64 = x i+1 := by rw [h.val]; rfl
  refine ⟨_,store.trans run,?_,⟨⟨h.sp,add,h.lim,h.rp,mu.keep (fun _ => rfl)⟩,
    val,h.last,h.delta,h.bound⟩,fun a ha => fr a ha⟩
  change (if (s.getReg .x6+1#64 != s.getReg .x13) = true then 4112#64 else 4108#64) +
    (0x3454#64 - 0x1000#64) = _
  simp only [val,h.bound,bne_iff_ne]
  by_cases e : x i+1 = threshold i
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem emit_run (hc : CodeAt im 0x3430 indices) (hp : s.pc = 0x3450)
    (h : Row s i (x i) i) (hi : i < 440) :
    ∃ t, Steps im s (pay i) (pay i) t ∧ t.pc = (if ptr (i+1) = stop i then 0x3468 else 0x3450) ∧
      Row t i (after i) (i+1) ∧ MemEqOutside span s t := by
  obtain ⟨u,pre,pu,hu,fr⟩ := write_run hc hp h hi
  have midway : ∃ v, Steps im s (pay i-1) (pay i-1) v ∧ v.pc = 0x3464 ∧
      Row v i (after i) (i+1) ∧ MemEqOutside span s v := by
    by_cases e : x i+1 = threshold i
    · rw [if_pos e] at pu
      have c : CodeAt im 0x3460 reset := CodeAt.sub hc 12 1 (by decide)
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
  have c : CodeAt im 0x3464 more := CodeAt.sub hc 13 1 (by decide)
  have go := symRun_reloc moreB rfl c v pv trivial
  have k : pay i-1+1 = pay i := by unfold pay; split <;> decide
  refine ⟨_,(run.trans go).of_eq k k,?_,⟨⟨hv.sp,hv.wp,hv.lim,hv.rp,hv.mem.keep (fun _ => rfl)⟩,
    hv.val,hv.last,hv.delta,hv.bound⟩,fun a ha => out a ha⟩
  change (if (v.getReg .x10 != v.getReg .x7) = true then 4076#64 else 4100#64) +
    (0x3464#64 - 0x1000#64) = _
  simp only [hv.wp,hv.last,bne_iff_ne]
  by_cases e : ptr (i+1) = stop i
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem token_run (hc : CodeAt im 0x3430 indices) (hp : s.pc = 0x3468) (h : BaseAt s i r) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if ptr i = W 0xfff7e8 then 0x346c else 0x3434) ∧
      BaseAt t i r ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3468 nextToken := CodeAt.sub hc 14 1 (by decide)
  refine ⟨_,symRun_reloc nextB rfl c s hp trivial,?_,⟨h.sp,h.wp,h.lim,h.rp,h.mem.keep (fun _ => rfl)⟩,
    fun _ => rfl⟩
  change (if (s.getReg .x10 != s.getReg .x11) = true then 4044#64 else 4100#64) +
    (0x3468#64 - 0x1000#64) = _
  simp only [h.wp,h.lim,bne_iff_ne]
  by_cases e : ptr i = W 0xfff7e8
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem loop_run (hc : CodeAt im 0x3430 indices) (n : Nat) (endEq : i+n=440) (hi : i < 440)
    (hp : s.pc = 0x3450) (h : Row s i (x i) i) :
    ∃ t, Steps im s (cost i) (cost i) t ∧ t.pc = 0x346c ∧ BaseAt t 440 116 ∧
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

theorem index_run {im : Image} {s : MachineState} (hh : CodeAt im 0x1960 Index.setupHead)
    (hc : CodeAt im 0x3430 indices)
    (hp : s.pc = 0x1960) (hr : s.getReg .x2 = W 0xfffc40) (ld : DataAt payload 0xfffc40 s) :
    ∃ t, Steps im s 2720 2720 t ∧ t.pc = 0x346c ∧ t.getReg .x2 = W 0xfff630 ∧
      t.getReg .x10 = W 0xfff7e8 ∧ t.getReg .x28 = W 0xfffcb4 ∧
      DataAt (wordsLE (FoldStream.cells.take 55)) 0xfff630 t ∧
      MemEqOutside [(0xfff630,0xfff7e8)] s t := by
  obtain ⟨u,pre,pu,hu,mu⟩ := Index.setup_run hh hc hp hr ld
  obtain ⟨v,go,pv,hv,mv⟩ := Index.head_run hc pu hu Index.initial.1
  obtain ⟨t,rest,pt,ht,mt⟩ := Index.loop_run hc 440 rfl (by decide) pv hv
  exact ⟨t,((pre.trans go).trans rest).of_eq Index.initial.2 Index.initial.2,
    pt,ht.sp,ht.wp,ht.rp,ht.mem.out.dataAt (by decide) (by decide) (by decide) rfl Index.target,
    fun a ha => (mt a ha).trans ((mv a).trans (mu a))⟩

end ShrincsGolfCandidate.S2769.Machine.VTape
