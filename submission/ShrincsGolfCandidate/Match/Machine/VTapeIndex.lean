-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the index pass is at 0x3408.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the index pass is at 0x3418.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the index pass is at 0x3430; the set-up's jump back is re-encoded.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the index pass is at 0x3448 from its fourth word; its first three words and a jump back are `setupPre` at 0x1960 (bgs_verify's dead words); `index_run` takes 2,720 steps.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the index pass is at 0x3454.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): the payload (216 bytes) is read at 0xfffc70 from offset 0 (cursor table moved down by 14); the escapes start at 0xfffcd6.
-- Modified 2026-12-18 (Yukon, E1: fold dictionary escapes): the payload (232 bytes) is read at 0xfffc60; the escapes start at 0xfffcd4.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the payload is read at 0xfffc40; the pass subtracts 1,552 from x2; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): the payload (264 bytes) is read at 0xfffb70; the pass subtracts 1,344 from x2; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the payload is read at 0xfffa60; the pass subtracts 1,072 from x2; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the payload is read at 0xfffa10; the pass subtracts 992 from x2; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the payload is read at 0xfff990 (the disk is 128 bytes shorter); the pass subtracts 864 from x2; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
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
def records : Nat := 0x701b8010166000d01b8010166001b01b6670164002901b5220362002e01b5220362003301b5220362003901b5220362003e01b5220362004301b5220362004901b5220362004e01b5220362005301b5220362005901b5220362005e01b5220362006301b5220362006901b5220362006e01b5220362007301b5220362007901b5220362007e01b5220362008301b5220362008901b5220362008e01b5220362009301b522036200a101a022016000af019f66035e00b4019f66035e00b9019f66035e00c7019c5c025c00cc019c5c025c00d9019a22035a00de019a22035a00e4019a22035a00e9019a22035a00ee019a22035a00f4019a22035a00f9019a22035a00fe019a22035a0104019a22035a0109019a22035a010e019a22035a0114019a22035a0119019a22035a011e019a22035a0124019a22035a0129019a22035a012e019a22035a0134019a22035a0139019a22035a013e019a22035a014c018622025801510186220258015f01846304560164018463045601690184630456016e0184630456017c01805b01540189017f220352018f017f2203520194017f2203520199017f220352019f017f22035201a4017f22035201a9017f22035201af017f22035201b4017f22035201b9017f22035201bf017f22035201c4017f22035201c9017f22035201cf017f22035201d4017f22035201d9017f22035201df017f22035201e4017f22035201e9017f22035201ef017f22035201f4017f22035201f9017f220352020701695f0550020c01695f0550021101695f0550021601695f0550021b01695f0550022801645a034e022d01645a034e023301645a034e023801645a034e023d01645a034e024301645a034e024801645a034e024d01645a034e025301645a034e025801645a034e025d01645a034e026301645a034e026801645a034e026d01645a034e027301645a034e027801645a034e027d01645a034e028301645a034e028801645a034e028d01645a034e029b01505a064c02a001505a064c02a501505a064c02aa01505a064c02af01505a064c02b401505a064c02c2014a18014a02cf014954034802d4014954034802da014954034802df014954034802e4014954034802ea014954034802ef014954034802f4014954034802fa014954034802ff014954034803040149540348030a0149540348030f014954034803140149540348031a0149540348031f014954034803240149540348032a0149540348032f0149540348033401495403480342013554074603470135540746034c01355407460351013554074603560135540746035b013554074603600135540746036d012e4a03440373012e4a03440378012e4a0344037d012e4a03440383012e4a03440388012e4a0344038d012e4a03440393012e4a03440398012e4a0344039d012e4a034403a3012e4a034403a8012e4a034403ad012e4a034403b3012e4a034403b8012e4a034403bd012e4a034403c3012e4a034403c8012e4a034403cd012e4a034403d3012e4a034403d8012e4a034403dd012e4a034403ea01184d054203ef01184d054203f501184d054203fa01184d054203ff01184d0542040401184d0542040901184d0542041601114a0340041c01114a0340042101114a0340042601114a0340042c01114a0340043101114a0340043601114a0340043c01114a0340044101114a0340044601114a0340044c01114a0340045101114a0340045601114a0340045c01114a0340046101114a0340046601114a0340046c01114a0340047101114a0340047601114a0340048400fe4a063e048900fe4a063e048e00fe4a063e049300fe4a063e049800fe4a063e049d00fe4a063e04aa00f841033c04b000f841033c04b500f841033c04ba00f841033c04c000f841033c04c500f841033c04ca00f841033c04d000f841033c04d500f841033c04da00f841033c04e000f841033c04e500f841033c04ea00f841033c04f000f841033c04f500f841033c04fa00f841033c050000f841033c050500f841033c050a00f841033c051000f841033c051500f841033c051a00f841033c052700e244053a052c00e244053a053200e244053a053700e244053a053c00e244053a054100e244053a054600e244053a055300db410338055900db410338055e00db410338056300db410338056900db410338056e00db410338057300db410338057900db410338057e00db410338058300db410338058900db410338058e00db410338059300db410338059900db410338059e00db41033805a300db41033805a900db41033805ae00db41033805b300db41033805b900db41033805be00db41033805c300db41033805d100c503033605d600c503033605db00c503033605e900c23e013405f600c134073205fb00c1340732060000c1340732060500c1340732060a00c1340732061000c1340732061500c1340732061a00c1340732061f00c1340732062400c1340732062900c1340732062e00c1340732063c00b5340430064100b5340430064600b5340430064b00b5340430065900b13d032e065e00b13d032e066300b13d032e067100ae2a022c067600ae2a022c068300ac34072a068800ac34072a068d00ac34072a069200ac34072a069800ac34072a069d00ac34072a06a200ac34072a06a700ac34072a06ac00ac34072a06b100ac34072a06b600ac34072a06c400a134052806c900a134052806ce00a134052806d300a134052806d800a134052806e6009c3a062606eb009c3a062606f0009c3a062606f5009c3a062606fa009c3a062606ff009c3a0626070c00963407240711009634072407170096340724071c00963407240721009634072407260096340724072b00963407240730009634072407350096340724073b00963407240740009634072407450096340724074a0096340724074f00963407240754009634072407590096340724076700862d0522076c00862d0522077100862d0522077600862d0522077b00862d052207890081230720078e00812307200793008123072007980081230720079d008123072007a2008123072007a7008123072007ad008123072007b2008123072007b7008123072007bc008123072007c1008123072007c6008123072007cb008123072007d9007323031e07de007323031e07e3007323031e07f1007028051c07f6007028051c07fb007028051c0800007028051c0805007028051c0812006b23071a0817006b23071a081d006b23071a0822006b23071a0827006b23071a082c006b23071a0831006b23071a0836006b23071a083b006b23071a0841006b23071a0846006b23071a084b006b23071a0850006b23071a0855006b23071a085a006b23071a085f006b23071a086d005b1c05180872005b1c05180877005b1c0518087c005b1c05180881005b1c0518088e00560b0716089300560b0716089800560b0716089d00560b071608a200560b071608a700560b071608ad00560b071608b200560b071608b700560b071608bc00560b071608c100560b071608c600560b071608cb00560b071608d900490b051408de00490b051408e300490b051408e800490b051408ed00490b051408fb00441704120900004417041209050044170412090a0044170412091700400b0710091c00400b0710092100400b0710092600400b0710092b00400b0710093100400b0710093600400b0710093b00400b0710094000400b0710094500400b0710094a00400b0710094f00400b0710095d00340b050e096200340b050e096700340b050e096c00340b050e097100340b050e097f002f13040c0984002f13040c0989002f13040c098e002f13040c099b002b0b070a09a1002b0b070a09a6002b0b070a09ab002b0b070a09b0002b0b070a09b5002b0b070a09ba002b0b070a09bf002b0b070a09c5002b0b070a09ca002b0b070a09cf002b0b070a09d4002b0b070a09d9002b0b070a09de002b0b070a09e3002b0b070a09f1001c0b030809f6001c0b030809fb001c0b03080a0900190f04060a0e00190f04060a1300190f04060a1800190f04060a2500150b07040a2a00150b07040a2f00150b07040a3500150b07040a3a00150b07040a3f00150b07040a4400150b07040a4900150b07040a4e00150b07040a5300150b07040a5900150b07040a5e00150b07040a6300150b07040a6800150b07040a6d00150b07040a7200150b07040a7700150b07040a8500040404020a8a00040404020a8f00040404020a940004040402
def result : Nat := 0x00006621201f21201f21201f21201f21201f21201f21201f216564635b5a201f21201f21201f21201f21201f21201f21201f21206261605f5a1f21201f21201f21201f21201f21201f21201f21201f5e5d5c5b5a5857595857595857595857595857595857595857595857565554175251535251535251535251535251535251535251535251504f4e4d4749484749484749484749484749484749484749484749484c4b4a4948474948474948474948474948474948474948474948474645443e403f3e403f3e403f3e403f3e403f3e403f3e403f3e403f434241403f3e403f3e403f3e403f3e403f3e403f3e403f3e403f3e0201003d31302f2e2d333231302f2e2d333231303c3b3a2928302f2e2d333231302f2e2d333231302f3938373635342e2d333231302f2e2d333231302f2e2d2c2b2a29282221201f1e1d1c2221201f1e1d1c22212027262524231d1c2221201f1e1d1c2221201f1e1d1c1b1a1918170908070605040a0908070605040a090807061615141308070605040a0908070605040a090807061211100f040a0908070605040a0908070605040a09080e0d0c0b0605040a0908070605040a09080706050403020100

def ptr (i : Nat) := W (0xfff630+i)
def src (r : Nat) := W (0xfffc70+r)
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
  r+1 < 216 ∧ rd i = r+2 ∧ x i = input r ∧ stride i = input (r+1) >>> 5 ∧
  threshold i = input r + (input (r+1) >>> 5) ∧ stop i = (input (r+1) &&& 31) + ptr i

def valid (i : Nat) : Bool :=
  if ptr (i+1) = stop i then
    if ptr (i+1) = W 0xfff7e8 then
      decide (i+1 = 440 ∧ rd i = 102 ∧ cost i = pay i+1)
    else
      decide (i+1 < 440 ∧ Header (i+1) (rd i) ∧ cost i = pay i+1+7+cost (i+1))
  else
    decide (i+1 < 440 ∧ rd (i+1) = rd i ∧ x (i+1) = after i ∧
      stride (i+1) = stride i ∧ threshold (i+1) = threshold i ∧
      stop (i+1) = stop i ∧ cost i = pay i + cost (i+1))

theorem checked {i : Nat} (hi : i < 440) : valid i = true := by
  have h : (List.range 440).all valid = true := by decide +kernel
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem initial : Header 0 0 ∧ 5+7+cost 0 = 2720 := by decide +kernel

theorem target : Lz.bytesMatch (wordsLE (FoldStream.cells.take 55)) result 0 = true := by
  decide +kernel

abbrev span : List (Nat × Nat) := [(0xfff630,0xfff7e8)]

structure Mem (s : MachineState) (i : Nat) : Prop where
  ld : DataAt payload 0xfffc70 s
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
    have len : payload.length = 216 := rfl
    rw [len] at hj
    simp only [span,List.forall_mem_singleton,bv_ofNat_toNat_of_lt (by omega : 0xfffc70+8*j < 2^64)]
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

/-- Yukon V13 (RKursatV, submission b9562a43): the first three set-up words and a jump back to the fourth sit in dead
words of `bgs_verify` at 0x1960. -/
def setupPre : List (BitVec 32) := [0x00010e13#32, 0x9c010113#32, 0x00010513#32, 0x29d0106f#32]
def setup := indices.take 1
def head := (indices.drop 3).take 5
def bump := (indices.drop 9).take 3
def reset := (indices.drop 12).take 1
def more := (indices.drop 13).take 1
def nextToken := (indices.drop 14).take 1

shrincs_block setupPreB := symRun {} setupPre 0x1960#64 4
shrincs_block setupB := symRun {} setup 0x3408#64 1
shrincs_block headB := symRun {} head 0x1000#64 5
shrincs_block bumpB := symRun {} bump 0x1000#64 3
shrincs_block resetB := symRun {} reset 0x1000#64 1
shrincs_block moreB := symRun {} more 0x1000#64 1
shrincs_block nextB := symRun {} nextToken 0x1000#64 1

theorem setup_run (hs : CodeAt im 0x1960 setupPre) (hc : CodeAt im 0x3408 indices) (hp : s.pc = 0x1960)
    (hr : s.getReg .x2 = W 0xfffc70) (ld : DataAt payload 0xfffc70 s) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = 0x340c ∧ BaseAt t 0 0 ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3408 setup := CodeAt.sub hc 0 1 (by decide)
  have r1 := symRun_sound setupPreB hs s hp trivial
  have r2 := symRun_sound setupB c (setupPreB.res.toState s) rfl trivial
  refine ⟨_,r1.trans r2,rfl,
    ⟨?_,?_,?_,?_,⟨fun j hj => ld j hj,fun j hj => by omega⟩⟩,fun _ => rfl⟩
  all_goals simp only [Result.toState,SymState.toState_getReg,setupB.res,setupPreB.res,RegFile.get,E.eval,
    BinOp.eval,hr]; rfl

theorem get_input (h : DataAt payload 0xfffc70 s) (hr : r < 216) :
    (s.getByte (src r)).zeroExtend 64 = input r := by
  have len : payload.length = 216 := rfl
  unfold src input
  rw [Lz.getByte_of_dataAt (D := 0xfffc70) (by decide) h r (by rw [len]; omega) (by omega)]

theorem head_run (hc : CodeAt im 0x3408 indices) (hp : s.pc = 0x340c)
    (h : BaseAt s i r) (ok : Header i r) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x3428 ∧ Row t i (x i) i ∧ ∀ a, t.getMem a = s.getMem a := by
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
  have pu : u.pc = 0x3410 := by change s.pc + 4 = _; rw [hp]; rfl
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
  have ld : DataAt payload 0xfffc70 u := fun j hj => h.mem.ld j hj
  rw [a1,get_input ld hr] at two
  let v := (u.setReg .x7 (input (r+1))).setPC (u.pc+4)
  have pv : v.pc = 0x3414 := by change u.pc + 4 = _; rw [pu]; rfl
  have c : CodeAt im 0x3414 head := CodeAt.sub hc 3 5 (by decide)
  have three := symRun_reloc headB rfl c v pv trivial
  refine ⟨_,(one.trans two).trans three,rfl,
    ⟨⟨h.sp,h.wp,h.lim,?_,h.mem.keep (fun _ => rfl)⟩,ex.symm,Eq.trans ?_ es.symm,ed.symm,eb.symm⟩,
    fun _ => rfl⟩
  · change s.getReg .x28 + 2#64 = _
    rw [h.rp,er,src,src,← Nat.add_assoc]
    exact bv_ofNat_add _ 2
  · change (input (r+1) &&& 31) + s.getReg .x10 = _
    rw [h.wp]

theorem write_run (hc : CodeAt im 0x3408 indices) (hp : s.pc = 0x3428)
    (h : Row s i (x i) i) (hi : i < 440) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if x i+1 = threshold i then 0x3438 else 0x343c) ∧
      Row t i (x i+1) (i+1) ∧ MemEqOutside span s t := by
  have store := Lz.sb_step hc 8 (w := 0x00650023#32) (rs1 := .x10) (rs2 := .x6)
    rfl rfl hp (B := 0xfff630) (n:=440) (x:=byteOf result i) (by decide) hi h.wp h.val
  let u := (s.setByte (ptr i) (BitVec.ofNat 8 (byteOf result i))).setPC (s.pc+4)
  have pu : u.pc = 0x342c := by change s.pc+4 = _; rw [hp]; rfl
  obtain ⟨mu,fr⟩ := h.mem.store hi
  have c : CodeAt im 0x342c bump := CodeAt.sub hc 9 3 (by decide)
  have run := symRun_reloc bumpB rfl c u pu trivial
  have add : s.getReg .x10+1#64 = ptr (i+1) := by
    rw [h.wp,ptr,ptr,← Nat.add_assoc]
    exact bv_ofNat_add _ 1
  have val : s.getReg .x6+1#64 = x i+1 := by rw [h.val]; rfl
  refine ⟨_,store.trans run,?_,⟨⟨h.sp,add,h.lim,h.rp,mu.keep (fun _ => rfl)⟩,
    val,h.last,h.delta,h.bound⟩,fun a ha => fr a ha⟩
  change (if (s.getReg .x6+1#64 != s.getReg .x13) = true then 4112#64 else 4108#64) +
    (0x342c#64 - 0x1000#64) = _
  simp only [val,h.bound,bne_iff_ne]
  by_cases e : x i+1 = threshold i
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem emit_run (hc : CodeAt im 0x3408 indices) (hp : s.pc = 0x3428)
    (h : Row s i (x i) i) (hi : i < 440) :
    ∃ t, Steps im s (pay i) (pay i) t ∧ t.pc = (if ptr (i+1) = stop i then 0x3440 else 0x3428) ∧
      Row t i (after i) (i+1) ∧ MemEqOutside span s t := by
  obtain ⟨u,pre,pu,hu,fr⟩ := write_run hc hp h hi
  have midway : ∃ v, Steps im s (pay i-1) (pay i-1) v ∧ v.pc = 0x343c ∧
      Row v i (after i) (i+1) ∧ MemEqOutside span s v := by
    by_cases e : x i+1 = threshold i
    · rw [if_pos e] at pu
      have c : CodeAt im 0x3438 reset := CodeAt.sub hc 12 1 (by decide)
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
  have c : CodeAt im 0x343c more := CodeAt.sub hc 13 1 (by decide)
  have go := symRun_reloc moreB rfl c v pv trivial
  have k : pay i-1+1 = pay i := by unfold pay; split <;> decide
  refine ⟨_,(run.trans go).of_eq k k,?_,⟨⟨hv.sp,hv.wp,hv.lim,hv.rp,hv.mem.keep (fun _ => rfl)⟩,
    hv.val,hv.last,hv.delta,hv.bound⟩,fun a ha => out a ha⟩
  change (if (v.getReg .x10 != v.getReg .x7) = true then 4076#64 else 4100#64) +
    (0x343c#64 - 0x1000#64) = _
  simp only [hv.wp,hv.last,bne_iff_ne]
  by_cases e : ptr (i+1) = stop i
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem token_run (hc : CodeAt im 0x3408 indices) (hp : s.pc = 0x3440) (h : BaseAt s i r) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if ptr i = W 0xfff7e8 then 0x3444 else 0x340c) ∧
      BaseAt t i r ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3440 nextToken := CodeAt.sub hc 14 1 (by decide)
  refine ⟨_,symRun_reloc nextB rfl c s hp trivial,?_,⟨h.sp,h.wp,h.lim,h.rp,h.mem.keep (fun _ => rfl)⟩,
    fun _ => rfl⟩
  change (if (s.getReg .x10 != s.getReg .x11) = true then 4044#64 else 4100#64) +
    (0x3440#64 - 0x1000#64) = _
  simp only [h.wp,h.lim,bne_iff_ne]
  by_cases e : ptr i = W 0xfff7e8
  · rw [if_neg (not_not.mpr e),if_pos e] <;> rfl
  · rw [if_pos e,if_neg e] <;> rfl

theorem loop_run (hc : CodeAt im 0x3408 indices) (n : Nat) (endEq : i+n=440) (hi : i < 440)
    (hp : s.pc = 0x3428) (h : Row s i (x i) i) :
    ∃ t, Steps im s (cost i) (cost i) t ∧ t.pc = 0x3444 ∧ BaseAt t 440 102 ∧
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

theorem index_run {im : Image} {s : MachineState} (hs : CodeAt im 0x1960 Index.setupPre)
    (hc : CodeAt im 0x3408 indices) (hp : s.pc = 0x1960) (hr : s.getReg .x2 = W 0xfffc70) (ld : DataAt payload 0xfffc70 s) :
    ∃ t, Steps im s 2720 2720 t ∧ t.pc = 0x3444 ∧ t.getReg .x2 = W 0xfff630 ∧
      t.getReg .x10 = W 0xfff7e8 ∧ t.getReg .x28 = W 0xfffcd6 ∧
      DataAt (wordsLE (FoldStream.cells.take 55)) 0xfff630 t ∧
      MemEqOutside [(0xfff630,0xfff7e8)] s t := by
  obtain ⟨u,pre,pu,hu,mu⟩ := Index.setup_run hs hc hp hr ld
  obtain ⟨v,go,pv,hv,mv⟩ := Index.head_run hc pu hu Index.initial.1
  obtain ⟨t,rest,pt,ht,mt⟩ := Index.loop_run hc 440 rfl (by decide) pv hv
  exact ⟨t,((pre.trans go).trans rest).of_eq Index.initial.2 Index.initial.2,
    pt,ht.sp,ht.wp,ht.rp,ht.mem.out.dataAt (by decide) (by decide) (by decide) rfl Index.target,
    fun a ha => (mt a ha).trans ((mv a).trans (mu a))⟩

end ShrincsGolfCandidate.S2769.Machine.VTape
