-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the keygen tail moves by -324.
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-17. Relink signer startup for the 6,451-word runtime after integrating the PR 1007 header with PR 1008.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16. Integrate PiHiker PR 993 key generation with the independently packed signer.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); PR 998 already shares the sorter, so the sorter change above is superseded.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
import ShrincsGolfCandidate.Match.Machine.NttLoaded
import ShrincsGolfCandidate.Match.Machine.Rod

/-! # Replace the fixed entry jump and append the shared setup after the old code -/

namespace ShrincsGolfCandidate.S2769.Machine.NttBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeField Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000


/-- Code at every old PC above the entry retains its address. -/
def packed (entry back : BitVec 32) (im : Image) (suffix : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver back),suffix⟩

variable {entry back : BitVec 32} {im : Image} {suffix : List Byte}

theorem packed_code {pc : Word} {ws : List (BitVec 32)} (h : CodeAt im pc ws)
    (start : 0x1004 ≤ pc.toNat) : CodeAt (packed entry back im suffix) pc ws := by
  obtain ⟨l,al,end',p⟩ := h
  refine ⟨l,al,end',?_⟩
  let j := (pc.toNat-0x1000)/4
  have e : (pc.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: (im.code.drop 1 ++ driver back)).drop _
  rw [e,List.drop_succ_cons,List.drop_append,List.drop_drop,
    show 1+(j-1) = (pc.toNat-0x1000)/4 by unfold j; omega]
  exact p.trans (List.prefix_append _ _)

theorem packed_length (n : Nat) (hn : 0 < n) (len : im.code.length = n) :
    (packed entry back im suffix).code.length = n+136 := by
  simp only [packed,List.length_cons,List.length_append,List.length_drop,len,driver_length]
  omega

theorem packed_links (n : Nat) (hn : 0 < n) (len : im.code.length = n)
    (fit : 4096+4*(n+136) < 2^64) :
    CodeAt (packed entry back im suffix) 0x1000 [entry] ∧
    CodeAt (packed entry back im suffix) (W (4096+4*n)) (driver back) := by
  have body : (entry :: im.code.drop 1).length = n := by
    rw [List.length_cons,List.length_drop,len]
    omega
  constructor
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ driver back)
    · rfl
    · rfl
    · change 4096+4*(0+1)<2^64
      decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=[])
    · simp only [packed,List.append_nil,List.cons_append]
    · rw [body,W,bv_ofNat_toNat_of_lt (by omega)]
    · rw [body,driver_length]
      omega

structure Jumps (entry back : BitVec 32) (n : Nat) : Prop where
  front : ∃ d, decodeInstruction entry = some (.base (.JAL .x0 d)) ∧
    0x1000#64+signExtend21 d = W (4096+4*n)
  rear : ∃ d, decodeInstruction back = some (.base (.JAL .x0 d)) ∧
    W (4096+4*n)+232#64+signExtend21 d = 0x13dc#64

theorem kg_jumps : Jumps 0x6100106f#32 0xce5fe06f#32 1412 :=
  ⟨⟨5648#21,rfl,rfl⟩,⟨2092260#21,rfl,rfl⟩⟩

theorem sg_jumps : Jumps 0x4cc0606f#32 0xe29f906f#32 6451 :=
  ⟨⟨25804#21,rfl,rfl⟩,⟨2072104#21,rfl,rfl⟩⟩

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev bootSteps := 13300001
abbrev bootCycles := 13300004

/-- The two jumps together with the entire loader. All of the old memory
is restored from the generated bytes and the unchanged image suffix. -/
theorem boot {n a : Nat} {s : MachineState}
    (jumps : Jumps entry back n) (hn : 0 < n) (len : im.code.length = n)
    (fit : 4096+4*(n+136) < 2^64)
    (hp : s.pc = 0x1000#64) (hr : s.getReg .x2 = W (a+74624))
    (ha : a%8 = 0) (hb : a+74624+suffix.length ≤ MEMORY_BYTES)
    (pad : s.getMem (W (a+74616)) = 0#64) (ss : DataAt suffix (a+74624) s) :
    ∃ t steps cost, Steps (packed entry back im suffix) s steps cost t ∧
      steps ≤ bootSteps ∧ cost ≤ bootCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W a ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ suffix) a t ∧
      MemEqOutside [(a,a+74616)] s t := by
  obtain ⟨hf,hc⟩ := packed_links (entry:=entry) (back:=back) (suffix:=suffix) n hn len fit
  obtain ⟨d,dec,rel⟩ := jumps.front
  let u := s.setPC (W (4096+4*n))
  have su : Steps (packed entry back im suffix) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp,rel])
  obtain ⟨v,i,c,uv,hi,hc',vp,vr,vd,vm⟩ :=
    install (s:=u) (a:=a) (suffix:=suffix) hc jumps.rear rfl hr ha hb pad ss
  exact ⟨v,_,_,su.trans uv,by unfold bootSteps;omega,by unfold bootCycles;omega,
    vp,vr,vd,fun q h => vm q h⟩

end ShrincsGolfCandidate.S2769.Machine.NttBoot
