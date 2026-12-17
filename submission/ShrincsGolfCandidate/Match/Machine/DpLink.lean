-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): the signer code is 6,867 words (third unpack pass in place of the tail unpacker); the data segment is 3,069 bytes at 0xfff400; restore is bounded.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the signer code is 6,895 words (the rank install is PR 996's generator); the data segment is 3,024 bytes at 0xfff430.
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): the entry word jumps to the start words at 0x7878; the data segment is the packed one of LzSg (4,384 bytes at 0xffeee0); the code is 6,839 words; the start-up runs the two unpack passes (`activate`) before restore and install.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.LzSigner

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


def entry := 0x03d0606f#32
def rear := 0xd71ff06f#32

/-- The executable prefix contains the conversion, NTT and unpacking routines.
Only the DP generator needs an appended region; the data segment is the packed one of `LzSg`. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ synthCode),LzSg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  obtain ⟨l,al,end',h⟩ := hc
  refine ⟨l,al,end',?_⟩
  let j := (p.toNat-0x1000)/4
  have e : (p.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: (im.code.drop 1 ++ synthCode)).drop _
  rw [e,List.drop_succ_cons,List.drop_append,List.drop_drop,
    show 1+(j-1) = (p.toNat-0x1000)/4 by unfold j; omega]
  exact h.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 6660) :
    (program im pre).code.length = 6810 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,len,synth_length]

theorem program_at (len : im.code.length = 6660) (hr : CodeAt im 0x2414 rowHole) :
    CodeAt (program im pre) 0x1000 [entry] ∧ Schedule (program im pre) := by
  have body : (entry :: im.code.drop 1).length = 6660 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,schedule ?_ (code_at hr (by decide))⟩
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ synthCode)
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=[])
    · simp only [program,List.append_nil,List.cons_append]
    · rw [body];rfl
    · rw [body,synth_length];decide

theorem jointRear : ∃ off, decodeInstruction rear = some (.base (.JAL .x0 off)) ∧
    0x1584#64+232#64+signExtend21 off = 0x13dc#64 :=
  ⟨2096496#21,rfl,rfl⟩

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps

/-- Link U3: `hrow` is the row/emit routine in the runtime's spare guard words. -/
theorem startup {s : MachineState} (len : im.code.length = 6660) (hrow : CodeAt im 0x2414 rowHole)
    (nc : CodeAt im 0x1584 (driver rear)) (hd : CodeAt im 0x156c LzSg.headPad)
    (lc : CodeAt im 0x17a4 LzSg.slotCode)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xfff400)
    (empty : Blank s) (ld : DataAt LzSg.data 0xfff400 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff400 ∨ 0xfffffd ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨hf,h⟩ := program_at (pre:=pre) len hrow
  have hc := code_at (pre:=pre) nc (by decide)
  have hh := code_at (pre:=pre) hd (by decide)
  have ha := code_at (pre:=pre) lc (by decide)
  let u := s.setPC 0x783c
  have dec : decodeInstruction entry = some (.base (.JAL .x0 26684#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨w,j,uw,hj,wp,we,wd,wc,wm⟩ :=
    activate (s:=u) (CodeAt.sub h.prepare 0 3 (by decide)) hh ha rfl
      (MachineState.getReg_setPC.trans hr)
      (fun q lq uq => MachineState.getMem_setPC.trans (empty q lq uq))
      (fun i hi => MachineState.getMem_setPC.trans (ld i hi))
      (fun a lo hi => MachineState.getMem_setPC.trans (hz a lo hi))
  obtain ⟨v,kv,hkv,wv,vp,vr,vz,vd,vm⟩ := restore (s:=w) h ha wp we wd wc np full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) hc jointRear vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,((su.trans uw).trans wv).trans vx,?_,?_,xp,xr,xd,?_⟩
  · unfold setupSteps synthSteps bootSteps;unfold synthSteps at hkv;omega
  · unfold setupCycles synthSteps bootCycles;unfold synthSteps at hkv;omega
  · intro q hq
    exact (xm q (by simp at hq ⊢;omega)).trans ((vm q hq).trans ((wm q hq).trans MachineState.getMem_setPC))

end ShrincsGolfCandidate.S2769.Machine.DpBoot
