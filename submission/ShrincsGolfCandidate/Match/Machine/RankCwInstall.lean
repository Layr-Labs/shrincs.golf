-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): `sg_install_split`: the entry words of the generator at 0x5268 and its final word at 0x52d8 (in the words of the old pair install), its loop appended at 0x7810 (`CwGen.cw_install_split`), then the unchanged tail unpacker at 0x52dc (24,369 steps).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): taken from our level m (work993m), where it came from yukonautominer's public PR 996 (submission d3e68eb1); no other change.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the signer's rank install from the generator and the tail unpacker (`install` of RankInstall.lean of PR 996, here `sg_install` next to the verifier's unchanged `install`; the generated cells are matched with PiHiker's rank stream by `cw_ranks`); adapted to the PR 993 layout.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwGen
import ShrincsGolfCandidate.Match.Machine.Lz
set_option debug.skipKernelTC true
/-! # The signer's rank install (`RankCwInstall`)

The signer no longer stores PiHiker's pair dictionary: its second unpack pass leaves
`sgCompact` (the masks, the 352-byte generator packet of PR 996 and the packed tail, 1,248 bytes)
at `0xfffb20`, and `sgCode` (the 85-word generator of PR 996 followed by the 32-word tail
unpacker) restores the original fixed tail from it.  The verifier keeps `compact`, `code` and
`install` of `RankInstall`.
-/
namespace ShrincsGolfCandidate.S2769.Machine.RankBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {im : Image} {pc : Word} {s t : MachineState}
def sgCompact := masks ++ (CwGen.packet ++ Tail.packed)
def sgCode := CwGen.code ++ Tail.code
theorem sgCompact_len : sgCompact.length = 1248 := by
  rw [sgCompact,List.length_append,List.length_append,masks_len,CwGen.packet_len,Tail.len]
theorem sgCode_len : sgCode.length = 117 := by
  rw [sgCode,List.length_append,CwGen.code_len,Tail.code_len]
/-- The generated cells are PiHiker's rank stream (both are the nine rank sections). -/
theorem cw_ranks : serial CwGen.expectedCells = ranks := by
  rw [CwGen.expected_serial_eq,ranks_parts]
  rfl
theorem sg_install (hc : CodeAt im pc sgCode) (hp : s.pc = pc)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24367 24367 t ∧ t.pc = pc+468 ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have hcw : CodeAt im pc CwGen.code := by
    have h := CodeAt.sub hc 0 85 (by rw [sgCode_len]; decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have htail : CodeAt im (pc+340) Tail.code := CodeAt.sub hc 85 32 (by rw [sgCode_len])
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install hcw hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install htail tp tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,vp.trans (BitVec.add_assoc _ _ _),
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩
private theorem jump0 {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)
theorem sg_install_split (hE : CodeAt im 0x5268 (CwGen.sl 0 13)) (hjA : CodeAt im 0x529c [0x5740206f#32])
    (hL : CodeAt im 0x7810 (CwGen.sl 13 71)) (hjB : CodeAt im 0x792c [0x9adfd06f#32])
    (hF : CodeAt im 0x52d8 (CwGen.sl 84 1)) (ht : CodeAt im 0x52dc Tail.code) (hp : s.pc = 0x5268)
    (d : DataAt sgCompact 0xfffb20 s) :
    ∃ t, Steps im s 24369 24369 t ∧ t.pc = 0x535c ∧ DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0x1000000)] s t := by
  have djA : decodeInstruction 0x5740206f#32 = some (.base (.JAL .x0 9588#21)) := rfl
  have djB : decodeInstruction 0x9adfd06f#32 = some (.base (.JAL .x0 2087340#21)) := rfl
  rw [sgCompact] at d
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xfffb30) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x,y⟩ := DpBoot.split_data (b:=0xfffc90) z (by rw [CwGen.packet_len])
    (by rw [CwGen.packet_len])
  obtain ⟨t,st,tp,tm,td,ft,tx8,tx9⟩ := CwGen.cw_install_split (pcB := 0x77dc) (pcF := 0x52d8) hE
    (fun u hu => jump0 ((CodeAt.fetch_at hjA 0 0x5740206f#32 rfl u hu).trans djA) (by rw [hu]; rfl))
    hL
    (fun u hu => jump0 ((CodeAt.fetch_at hjB 0 0x9adfd06f#32 rfl u hu).trans djB) (by rw [hu]; rfl))
    hF hp m x
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have ty := Tail.keep y ft (by rw [Tail.len];decide) (by right;decide)
  have tp' : t.pc = 0x52dc := by rw [tp]; rfl
  obtain ⟨v,tv,vp,vr,vf⟩ := Tail.install ht tp' tx8 tx9 ty
  have vm := Tail.keep tm vf (by rw [masks_len];decide) (by left;rw [masks_len];decide)
  have vd := Tail.keep td vf (by rw [ranks_len];decide) (by left;rw [ranks_len])
  rw [orig,show rest=Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  exact ⟨v,st.trans tv,by rw [vp]; rfl,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]),Tail.merge ft vf (by decide) (by decide)⟩
end ShrincsGolfCandidate.S2769.Machine.RankBoot

/-! ## Rodec (PC-polymorphic 103w + 21w, 725 B compact packet) -/

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (read_away)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {im : Image} {s t : MachineState} {i : Nat}

-- LZ06: only the packed signer input moves down one word. The decoded rank layout stays fixed.
def rodec : List Byte := [
  0xad#8, 0x04#8, 0xa4#8, 0xa4#8, 0xb9#8, 0xda#8, 0x03#8, 0xdf#8, 0x02#8, 0x70#8, 0x84#8, 0xb0#8, 0x15#8, 0x65#8, 0x37#8, 0x73#8,
  0xc4#8, 0x05#8, 0x53#8, 0x73#8, 0x73#8, 0x00#8, 0x6b#8, 0x1a#8, 0x38#8, 0xe1#8, 0x2e#8, 0x7e#8, 0x41#8, 0x5e#8, 0x7c#8, 0x10#8,
  0xca#8, 0x01#8, 0x2e#8, 0x2b#8, 0x52#8, 0x0a#8, 0x21#8, 0x55#8, 0x7a#8, 0x35#8, 0xba#8, 0x07#8, 0x7f#8, 0x03#8, 0xb4#8, 0x98#8,
  0x4c#8, 0x84#8, 0x35#8, 0x7f#8, 0x6c#8, 0x76#8, 0x00#8, 0x07#8, 0x7f#8, 0x03#8, 0xac#8, 0xae#8, 0x08#8, 0x84#8, 0xad#8, 0xba#8,
  0xcf#8, 0x03#8, 0xb2#8, 0x03#8, 0x3b#8, 0xdb#8, 0xa6#8, 0x1a#8, 0x23#8, 0x3d#8, 0x18#8, 0xd9#8, 0x01#8, 0x39#8, 0x25#8, 0x6b#8,
  0x1e#8, 0x7f#8, 0x68#8, 0x39#8, 0x00#8, 0xab#8, 0x26#8, 0x7c#8, 0x01#8, 0x68#8, 0x47#8, 0x4c#8, 0xe8#8, 0x01#8, 0x52#8, 0x1c#8,
  0x06#8, 0x1b#8, 0x0b#8, 0x1c#8, 0x7f#8, 0x3e#8, 0x98#8, 0x04#8, 0x62#8, 0x00#8, 0x07#8, 0x7e#8, 0x03#8, 0xdc#8, 0x07#8, 0xe4#8,
  0x51#8, 0xa4#8, 0x2a#8, 0x7f#8, 0x5b#8, 0x56#8, 0x00#8, 0x07#8, 0x7d#8, 0x76#8, 0xc4#8, 0xad#8, 0x90#8, 0xb7#8, 0xb9#8, 0xda#8,
  0x84#8, 0x84#8, 0xa5#8, 0x84#8, 0x84#8, 0x84#8, 0x84#8, 0x84#8, 0x98#8, 0x56#8, 0xe4#8, 0x84#8, 0xad#8, 0x03#8, 0xc0#8, 0xc0#8,
  0xba#8, 0xcf#8, 0x84#8, 0x03#8, 0x2f#8, 0x87#8, 0xa4#8, 0x19#8, 0x43#8, 0x3d#8, 0x21#8, 0x9d#8, 0x01#8, 0x3b#8, 0x26#8, 0x40#8,
  0x31#8, 0x18#8, 0x12#8, 0x77#8, 0x69#8, 0xb5#8, 0x28#8, 0x0e#8, 0x46#8, 0x04#8, 0x10#8, 0x60#8, 0xf3#8, 0x01#8, 0x4c#8, 0x1c#8,
  0x10#8, 0x4d#8, 0x3c#8, 0x22#8, 0x5b#8, 0x01#8, 0x90#8, 0x07#8, 0x7d#8, 0x5d#8, 0xd4#8, 0x02#8, 0xdc#8, 0x5c#8, 0x84#8, 0x84#8,
  0x07#8, 0x7f#8, 0x7f#8, 0x64#8, 0x73#8, 0xb1#8, 0x3f#8, 0x7d#8, 0x34#8, 0x2c#8, 0x5d#8, 0x27#8, 0x5d#8, 0xa7#8, 0x51#8, 0x79#8,
  0x93#8, 0x3e#8, 0x41#8, 0x6e#8, 0x60#8, 0x3b#8, 0x74#8, 0xa5#8, 0x04#8, 0x0c#8, 0xb9#8, 0x33#8, 0x16#8, 0x0c#8, 0x1d#8, 0x89#8,
  0x05#8, 0x7d#8, 0xf4#8, 0x01#8, 0x7f#8, 0x7f#8, 0x72#8, 0x1a#8, 0x0b#8, 0x08#8, 0x5e#8, 0x10#8, 0xb9#8, 0xa4#8, 0xa4#8, 0xa4#8,
  0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0xa4#8, 0x01#8, 0x00#8,
  0x00#8, 0x00#8, 0x40#8, 0x40#8, 0x20#8, 0x0c#8, 0xa8#8, 0x05#8, 0x00#8, 0x00#8, 0x00#8, 0x40#8, 0x28#8, 0x1c#8, 0x0c#8, 0xaa#8,
  0x09#8, 0x00#8, 0x00#8, 0x00#8, 0x30#8, 0x00#8, 0x18#8, 0x10#8, 0xac#8, 0xa3#8, 0xa3#8, 0xa3#8, 0xa3#8, 0xa3#8, 0xa3#8, 0xa3#8,
  0xa3#8, 0xa3#8, 0xa3#8, 0xa3#8, 0x2d#8, 0x00#8, 0x00#8, 0x00#8, 0x30#8, 0x00#8, 0x44#8, 0x18#8, 0xad#8
]

def rodecPad : List Byte := rodec ++ [0#8, 0#8, 0#8]
def vdivCells : List (BitVec 32) := divCells.take 10 ++ (divCells.drop 41).take 2
def vpackedPad : List Byte := limit ++ (serial vdivCells ++ rodecPad)

theorem hvdiv : vdivCells.length = 12 := by decide +kernel
theorem hvdivs : (serial vdivCells).length = 48 := by rw [size, hvdiv]
theorem hstream : rodec.length = 301 := by decide +kernel
theorem hstreamPad : rodecPad.length = 304 := by rw [rodecPad, List.length_append, hstream]; rfl
theorem vlenPad : vpackedPad.length = 360 := by
  rw [vpackedPad, List.length_append, List.length_append, hlimit, hvdivs, hstreamPad]

def vhead18 : List (BitVec 32) := [
  0x00043283#32, 0x0054b023#32, 0x01048493#32, 0x2b048513#32,
  0x0a048593#32, 0x29048613#32,
  0x00846283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x00b4e463#32,
  0xfec4e6e3#32, 0x00440413#32, 0xfea492e3#32,
  0x00300e93#32, 0x038e9e93#32, 0xfa300f13#32]

def vtail21 : List (BitVec 32) := [
  0x34048f93#32, 0x00000293#32, 0x00840383#32, 0x00140413#32, 0x00729293#32,
  0x007282b3#32, 0xfe03d8e3#32, 0x05c28e13#32, 0x007e6c63#32, 0x003e1e13#32,
  0x009e0e33#32, 0x000e3e03#32, 0x01e39463#32, 0x01de0e33#32, 0x01c4b023#32,
  0x00848493#32, 0xfdf4e2e3#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32,
  0xfea49ce3#32]

theorem vhead18_len : vhead18.length = 17 := rfl
theorem vtail21_len : vtail21.length = 21 := rfl

shrincs_block headV     := symRun {} (vhead18.take 6) 0x1000#64 6
shrincs_block divV      := symRun {} ((vhead18.drop 7).take 4) 0x1000#64 4
shrincs_block testV     := symRun {} ((vhead18.drop 11).take 1) 0x1000#64 1
shrincs_block advV      := symRun {} ((vhead18.drop 12).take 2) 0x1000#64 2
shrincs_block setupV    := symRun {} ((vhead18.drop 14).take 3) 0x1000#64 3
shrincs_block endV      := symRun {} (vtail21.take 1) 0x1000#64 1
shrincs_block resetV    := symRun {} ((vtail21.drop 1).take 1) 0x1000#64 1
shrincs_block digitV    := symRun {} ((vtail21.drop 3).take 4) 0x1000#64 4
shrincs_block dispatchV := symRun {} ((vtail21.drop 7).take 2) 0x1000#64 2
shrincs_block copyV     := symRun {} ((vtail21.drop 9).take 4) 0x1000#64 4
shrincs_block bumpV     := symRun {} ((vtail21.drop 13).take 1) 0x1000#64 1
shrincs_block storeV    := symRun {} ((vtail21.drop 14).take 3) 0x1000#64 3
shrincs_block padV      := symRun {} ((vtail21.drop 17).take 1) 0x1000#64 1
shrincs_block clearV    := symRun {} ((vtail21.drop 18).take 3) 0x1000#64 3

def rows := infoBlock ++ (List.replicate 136 0 ++ rounds)
theorem rows_len : rows.length = 832 := by
  rw [rows, List.length_append, List.length_append, hmeta, hrnd, List.length_replicate]

def row (i : Nat) : Word := bytesToWordLE ((rows.drop (8*i)).take 8)
def start (i : Nat) : Nat := ([0, 1, 3, 4, 5, 6, 8, 11, 12, 17, 26, 33, 43, 47, 48, 50, 59, 60, 62, 63, 64, 65, 67, 70, 71, 76, 86, 93, 103, 110, 112, 114, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 143, 144, 145, 146, 147, 150, 151, 156, 166, 173, 183, 187, 189, 191, 192, 198, 206, 209, 216, 219, 224, 227, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 263, 272, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 301] : List Nat).getD i 0
def digits (i : Nat) := start (i+1) - start i - 1
def digit (p : Nat) : Word := (rodec[p]?.getD 0).signExtend 64
def more (p : Nat) := !BitVec.slt (digit p) 0#64
def acc (p : Nat) : Nat → Word
  | 0 => 0
  | n+1 => (acc p n <<< 7) + digit (p+n)
def lastDigit (i : Nat) := digit (start i + digits i)
def encoded (i : Nat) := acc (start i) (digits i + 1) + 92#64
def plain (i : Nat) := BitVec.ult (encoded i) (lastDigit i)
def bump (i : Nat) := lastDigit i == 0xffffffffffffffa3#64
def refIndex (i : Nat) := i - (-(encoded i)).toNat
def dispatchCost (i : Nat) := if plain i then 2 else if bump i then 7 else 6
def rowCost (i : Nat) := 1 + 5 * (digits i + 1) + dispatchCost i + 3
def bill : Nat → Nat
  | 0 => 0
  | i+1 => bill i + rowCost i

theorem boundaries : ∀ i < 104,
    start i + digits i + 1 = start (i+1) ∧ start (i+1) ≤ 301 ∧
    (∀ j < digits i, more (start i+j) = true) ∧ more (start i + digits i) = false := by
  decide +kernel

theorem values : ∀ i < 104,
    if plain i then encoded i = row i else
      refIndex i < i ∧ (encoded i <<< 3) + W (0xfffa70 + 8*i) = W (0xfffa70 + 8*refIndex i) ∧
      (if bump i then row (refIndex i) + 0x0300000000000000#64 else row (refIndex i)) = row i := by
  decide +kernel

theorem bill_eq : bill 104 = 2236 := by decide +kernel

private theorem reloc_const (pc a b c : Word) (h : a - 0x1000#64 + b = c) :
    a + (pc + b - 0x1000#64) = pc + c := by
  subst h; bv_omega

private theorem rodecPad_get (p : Nat) (hp : p < 301) :
    rodecPad[p]?.getD 0 = rodec[p]?.getD 0 := by
  have h1 : p < rodec.length := by rw [hstream]; exact hp
  simp only [rodecPad, List.getElem?_append_left h1]

structure Fixed (s : MachineState) (i : Nat) : Prop where
  dst : s.getReg .x9 = W (0xfffa70 + 8*i)
  inc : s.getReg .x29 = 0x0300000000000000#64
  tag : s.getReg .x30 = 0xffffffffffffffa3#64
  stop : s.getReg .x31 = W 0xfffdb0

structure Input (s : MachineState) (i j : Nat) : Prop extends Fixed s i where
  src : s.getReg .x8 = W (0xfffeb8 + (start i + j))
  val : s.getReg .x5 = acc (start i) j

theorem oneDigit {pcT : Word} (hc : CodeAt im pcT vtail21) (hp : s.pc = pcT + 8#64)
    (ld : DataAt rodecPad 0xfffec0 s) {j : Nat} (r : Input s i j) (hb : start i + j < 301) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if more (start i+j) then pcT + 8#64 else pcT + 28#64) ∧
      Input t i (j+1) ∧ t.getReg .x7 = digit (start i+j) ∧ ∀ q, t.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.LB .x7 .x8 8#12)) :=
    (CodeAt.fetch_at hc 2 0x00840383#32 rfl s hp).trans rfl
  have a : s.getReg .x8 + signExtend12 8#12 = W (0xfffec0 + (start i+j)) := by
    rw [r.src, show signExtend12 8#12 = W 8 from rfl, W, W, W, bv_ofNat_add]
    congr 1; omega
  have valid : accessValid (s.getReg .x8 + signExtend12 8#12) 1 = true := by
    rw [a]
    apply accessValid_of_nat _ 1 _ (Nat.mod_one _)
    rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
  let u := (s.setReg .x7 (digit (start i+j))).setPC (pcT + 12#64)
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    rw [classify_sound (m := .load .b .x7 .x8 (signExtend12 8#12)) rfl s]
    rw [a] at valid
    have hb' := Lz.getByte_of_dataAt (by decide : 0xfffec0 % 8 = 0) ld (start i+j)
      (by rw [hstreamPad]; omega) (by omega)
    simp only [Micro.exec, LoadKind.width, valid, if_true, LoadKind.read, a, hp, hb']
    have hpc' : pcT + 8#64 + 4 = pcT + 12#64 := by bv_omega
    rw [hpc', rodecPad_get _ hb]
    rfl
  have hcD : CodeAt im (pcT + 12#64) ((vtail21.drop 3).take 4) := CodeAt.sub hc 3 4 (by decide)
  have go := symRun_reloc digitV rfl hcD u rfl trivial
  let p := digitV.res.pc.eval u + (pcT + 12#64 - 0x1000#64)
  let t := digitV.res.st.toState u p
  have h7 : u.getReg .x7 = digit (start i+j) := rfl
  refine ⟨t, su.trans go, ?_, ⟨⟨r.dst, r.inc, r.tag, r.stop⟩, ?_, ?_⟩, h7, fun _ => rfl⟩
  · change (if !BitVec.slt (u.getReg .x7) 0#64 then 0xffc#64 else 0x1010#64) + (pcT + 12#64 - 0x1000#64) = _
    rw [h7]; change (if more (start i+j) then 0xffc#64 else 0x1010#64) + _ = _
    cases more (start i+j) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> bv_omega
  · change s.getReg .x8 + 1#64 = _
    rw [r.src, ← Nat.add_assoc, ← Nat.add_assoc]; exact bv_ofNat_add _ 1
  · change (s.getReg .x5 <<< 7) + u.getReg .x7 = _
    rw [r.val, h7, acc]

theorem readRow {pcT : Word} (hc : CodeAt im pcT vtail21) (hp : s.pc = pcT + 8#64)
    (ld : DataAt rodecPad 0xfffec0 s) (hi : i < 104) (r : Input s i 0) :
    ∃ t, Steps im s (5*(digits i+1)) (5*(digits i+1)) t ∧ t.pc = pcT + 28#64 ∧
      Input t i (digits i+1) ∧ t.getReg .x7 = lastDigit i ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨h1, h2, h3, h4⟩ := boundaries i hi
  have run : ∀ n ≤ digits i, ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = pcT + 8#64 ∧
      Input t i n ∧ ∀ q, t.getMem q = s.getMem q := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, Steps.refl _, hp, r, fun _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, su, up, ru, mu⟩ := ih (by omega)
      obtain ⟨v, uv, vp, rv, _, mv⟩ := oneDigit hc up (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
      rw [h3 n hn, if_pos rfl] at vp
      rw [Nat.mul_succ]
      exact ⟨v, su.trans uv, vp, rv, fun q => (mv q).trans (mu q)⟩
  obtain ⟨u, su, up, ru, mu⟩ := run _ le_rfl
  obtain ⟨v, uv, vp, rv, v7, mv⟩ := oneDigit hc up (fun j hj => (mu _).trans (ld j hj)) ru (by omega)
  rw [h4, if_neg (by decide)] at vp
  rw [Nat.mul_succ]
  exact ⟨v, su.trans uv, vp, rv, v7, fun q => (mv q).trans (mu q)⟩

def WrittenRows (s : MachineState) (i : Nat) : Prop :=
  ∀ j < i, s.getMem (W (0xfffa70 + 8*j)) = row j

theorem dispatch {pcT : Word} (hc : CodeAt im pcT vtail21)
    (hp : s.pc = pcT + 28#64) (hi : i < 104) (r : Input s i (digits i+1))
    (h7 : s.getReg .x7 = lastDigit i) (w : WrittenRows s i) :
    ∃ t, Steps im s (dispatchCost i) (dispatchCost i) t ∧ t.pc = pcT + 56#64 ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffeb8 + start (i+1)) ∧ t.getReg .x28 = row i ∧
      ∀ q, t.getMem q = s.getMem q := by
  have h8 : s.getReg .x8 = W (0xfffeb8 + start (i+1)) := by
    rw [r.src, ← Nat.add_assoc (start i), (boundaries i hi).1]
  have hcD : CodeAt im (pcT + 28#64) ((vtail21.drop 7).take 2) := CodeAt.sub hc 7 2 (by decide)
  have su := symRun_reloc dispatchV rfl hcD s hp trivial
  let pu := dispatchV.res.pc.eval s + (pcT + 28#64 - 0x1000#64)
  let u := dispatchV.res.st.toState s pu
  have up : u.pc = if plain i then pcT + 56#64 else pcT + 36#64 := by
    change (if BitVec.ult (s.getReg .x5 + 92#64) (s.getReg .x7) then 0x101c#64 else 0x1008#64) +
      (pcT + 28#64 - 0x1000#64) = _
    rw [r.val, h7]; change (if plain i then 0x101c#64 else 0x1008#64) + _ = _
    cases plain i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> bv_omega
  have uv : u.getReg .x28 = encoded i := by
    change s.getReg .x5 + 92#64 = _; rw [r.val]; rfl
  have ok := values i hi
  unfold dispatchCost
  split
  next h =>
    rw [if_pos h] at ok up
    exact ⟨u, su, up, ⟨r.dst, r.inc, r.tag, r.stop⟩, h8, uv.trans ok, fun _ => rfl⟩
  next h =>
    rw [if_neg h] at ok up
    obtain ⟨lt, addr, out⟩ := ok
    have a : (u.getReg .x28 <<< 3) + u.getReg .x9 = W (0xfffa70 + 8*refIndex i) := by
      rw [uv, show u.getReg .x9 = _ from r.dst, addr]
    have hvalid : accessValid ((u.getReg .x28 <<< 3) + u.getReg .x9 + 0#64) 8 = true := by
      rw [a]; exact safeWord (off := 0) (by omega) (by decide) (by unfold MEMORY_BYTES; omega)
    have hcC : CodeAt im (pcT + 36#64) ((vtail21.drop 9).take 4) := CodeAt.sub hc 9 4 (by decide)
    have step := symRun_reloc copyV rfl hcC u up (by exact hvalid)
    let pv := copyV.res.pc.eval u + (pcT + 36#64 - 0x1000#64)
    let v := copyV.res.st.toState u pv
    have vv : v.getReg .x28 = row (refIndex i) := by
      change u.getMem ((u.getReg .x28 <<< 3) + u.getReg .x9) = _
      rw [a]; exact w _ lt
    have vp : v.pc = if bump i then pcT + 52#64 else pcT + 56#64 := by
      change (if (s.getReg .x7 != s.getReg .x30) then 0x1014#64 else 0x1010#64) +
        (pcT + 36#64 - 0x1000#64) = _
      rw [h7, r.tag]
      simp only [bne, bump, Bool.not_eq_true']
      by_cases b : (lastDigit i == 0xffffffffffffffa3#64) = true
      · simp only [b, Bool.true_eq_false, ↓reduceIte]; bv_omega
      · simp only [Bool.eq_false_iff.mpr b, Bool.false_eq_true, ↓reduceIte]; bv_omega
    split
    next b =>
      rw [if_pos b] at out vp
      have hcB : CodeAt im (pcT + 52#64) ((vtail21.drop 13).take 1) := CodeAt.sub hc 13 1 (by decide)
      have bx := symRun_reloc bumpV rfl hcB v vp trivial
      let px := bumpV.res.pc.eval v + (pcT + 52#64 - 0x1000#64)
      let x := bumpV.res.st.toState v px
      have xp : x.pc = pcT + 56#64 := by
        change 0x1004#64 + (pcT + 52#64 - 0x1000#64) = _; bv_omega
      refine ⟨x, (su.trans step).trans bx, xp, ⟨r.dst, r.inc, r.tag, r.stop⟩, h8, ?_, fun _ => rfl⟩
      change v.getReg .x28 + s.getReg .x29 = _
      rw [vv, r.inc, out]
    next b =>
      rw [if_neg b] at out vp
      exact ⟨v, su.trans step, vp, ⟨r.dst, r.inc, r.tag, r.stop⟩, h8, vv.trans out, fun _ => rfl⟩

theorem writeRow {pcT : Word} (hc : CodeAt im pcT vtail21) (hp : s.pc = pcT + 56#64)
    (hi : i < 104) (r : Fixed s i) (hv : s.getReg .x28 = row i)
    (w : WrittenRows s i) (h8 : s.getReg .x8 = W (0xfffeb8 + start (i+1))) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if i+1 < 104 then pcT + 4#64 else pcT + 68#64) ∧
      Fixed t (i+1) ∧ t.getReg .x8 = W (0xfffeb8 + start (i+1)) ∧ WrittenRows t (i+1) ∧
      MemEqOutside [(0xfffa70+8*i, 0xfffa70+8*(i+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hcS : CodeAt im (pcT + 56#64) ((vtail21.drop 14).take 3) := CodeAt.sub hc 14 3 (by decide)
  have st := symRun_reloc storeV rfl hcS s hp (by
    change accessValid (s.getReg .x9 + 0#64) 8 = true
    rw [r.dst]; exact safeWord (off := 0) (by omega) (by decide) (by omega))
  let pt := storeV.res.pc.eval s + (pcT + 56#64 - 0x1000#64)
  let t := storeV.res.st.toState s pt
  have dn : s.getReg .x9 + 8#64 = W (0xfffa70 + 8*(i+1)) := by
    rw [r.dst, Nat.mul_succ, ← Nat.add_assoc]; exact bv_ofNat_add _ 8
  have f : MemEqOutside [(0xfffa70+8*i, 0xfffa70+8*(i+1))] s t := by
    rw [Nat.mul_succ, ← Nat.add_assoc]
    apply region s _ .x9 r.dst (len:=8) (by omega)
    intro kv hk; simp only [storeV.res, List.mem_singleton] at hk; exact ⟨0, by decide, hk ▸ rfl⟩
  refine ⟨t, st, ?_, ⟨dn, r.inc, r.tag, r.stop⟩, h8, ?_, f⟩
  · change (if BitVec.ult (s.getReg .x9 + 8#64) (s.getReg .x31) then 0xfcc#64 else 0x100c#64) +
      (pcT + 56#64 - 0x1000#64) = _
    rw [dn, r.stop, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | bv_omega | omega
  · intro j hj
    by_cases eq : j = i
    · subst j
      simp only [t, SymState.toState_getMem, storeV.res, memEval, Addr.eval, E.eval, r.dst, hv, BitVec.add_zero, if_true]
    · exact (read_away f (by omega) (.inl (by omega))).trans (w j (by omega))

theorem runRows {pcT : Word} (hc : CodeAt im pcT vtail21) (hp : s.pc = pcT + 4#64) (r : Fixed s 0)
    (src : s.getReg .x8 = W 0xfffeb8) (ld : DataAt rodecPad 0xfffec0 s) :
    ∃ t, Steps im s 2236 2236 t ∧ t.pc = pcT + 68#64 ∧ t.getReg .x9 = W 0xfffdb0 ∧
      DataAt rows 0xfffa70 t ∧ MemEqOutside [(0xfffa70, 0xfffdb0)] s t := by
  have run : ∀ i ≤ 104, ∃ t, Steps im s (bill i) (bill i) t ∧
      t.pc = (if i < 104 then pcT + 4#64 else pcT + 68#64) ∧ Fixed t i ∧
      t.getReg .x8 = W (0xfffeb8 + start i) ∧ WrittenRows t i ∧
      MemEqOutside [(0xfffa70, 0xfffa70+8*i)] s t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s, Steps.refl _, hp, r, src, fun _ h => by omega, fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, su, up, ru, u8, wu, fu⟩ := ih (by omega)
      rw [if_pos (show i < 104 from hi)] at up
      have lu := keep ld fu (by rw [hstreamPad]; decide) (.inr (by omega))
      have hcR : CodeAt im (pcT + 4#64) ((vtail21.drop 1).take 1) := CodeAt.sub hc 1 1 (by decide)
      have uv := symRun_reloc resetV rfl hcR u up trivial
      let pv := resetV.res.pc.eval u + (pcT + 4#64 - 0x1000#64)
      let v := resetV.res.st.toState u pv
      have vp : v.pc = pcT + 8#64 := by change 0x1004#64 + (pcT + 4#64 - 0x1000#64) = _; bv_omega
      have rv : Input v i 0 := ⟨⟨ru.dst, ru.inc, ru.tag, ru.stop⟩, u8, rfl⟩
      obtain ⟨a, va, ap, ra, a7, ma⟩ := readRow hc vp (fun j hj => lu j hj) hi rv
      obtain ⟨b, ab, bp, rb, b8, b28, mb⟩ := dispatch hc ap hi ra a7
        (fun j hj => (ma _).trans (wu j hj))
      obtain ⟨t, bt, tp, rt, t8, wt, ft⟩ := writeRow hc bp hi rb b28
        (fun j hj => (mb _).trans ((ma _).trans (wu j hj))) b8
      have fb : MemEqOutside [(0xfffa70, 0xfffa70+8*i)] s b :=
        fun q hq => (mb q).trans ((ma q).trans (fu q hq))
      exact ⟨t, su.trans (((uv.trans va).trans ab).trans bt), tp, rt, t8, wt, merge fb ft (by omega) (by omega)⟩
  obtain ⟨t, st, tp, rt, _, wt, ft⟩ := run 104 le_rfl
  rw [bill_eq] at st
  refine ⟨t, st, tp, rt.dst, ?_, ft⟩
  intro j hj; rw [rows_len] at hj; exact wt j (by omega)

theorem clearEnd {pcT : Word} (hc : CodeAt im pcT vtail21) (hp : s.pc = pcT + 68#64)
    (h9 : s.getReg .x9 = W 0xfffdb0) :
    ∃ t, Steps im s 223 223 t ∧ t.pc = pcT + 84#64 ∧ DataAt (List.replicate 592 0) 0xfffdb0 t ∧
      MemEqOutside [(0xfffdb0, 0x1000000)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run : ∀ i ≤ 74, ∃ t, Steps im s (1+3*i) (1+3*i) t ∧
      t.pc = (if i < 74 then pcT + 72#64 else pcT + 84#64) ∧
      t.getReg .x9 = W (0xfffdb0+8*i) ∧ t.getReg .x10 = W 0x1000000 ∧
      (∀ j < i, t.getMem (W (0xfffdb0+8*j)) = 0) ∧
      MemEqOutside [(0xfffdb0, 0xfffdb0+8*i)] s t := by
    intro i
    induction i with
    | zero =>
      intro _
      have hcP : CodeAt im (pcT + 68#64) ((vtail21.drop 17).take 1) := CodeAt.sub hc 17 1 (by decide)
      have go := symRun_reloc padV rfl hcP s hp trivial
      let pu := padV.res.pc.eval s + (pcT + 68#64 - 0x1000#64)
      let u := padV.res.st.toState s pu
      refine ⟨u, go, by rw [if_pos (by decide)]; change 0x1004#64 + (pcT + 68#64 - 0x1000#64) = _; bv_omega, h9, ?_,
        fun _ h => by omega, fun _ _ => rfl⟩
      change s.getReg .x9 + 592#64 = _; rw [h9]; rfl
    | succ i ih =>
      intro hi
      obtain ⟨u, su, up, u9, u10, wu, fu⟩ := ih (by omega)
      rw [if_pos (show i < 74 from hi)] at up
      have hcC : CodeAt im (pcT + 72#64) ((vtail21.drop 18).take 3) := CodeAt.sub hc 18 3 (by decide)
      have ut := symRun_reloc clearV rfl hcC u up (by
        change accessValid (u.getReg .x9 + 0#64) 8 = true
        rw [u9]; exact safeWord (off := 0) (by omega) (by decide) (by omega))
      let pt := clearV.res.pc.eval u + (pcT + 72#64 - 0x1000#64)
      let t := clearV.res.st.toState u pt
      have dn : u.getReg .x9 + 8#64 = W (0xfffdb0 + 8*(i+1)) := by
        rw [u9, Nat.mul_succ, ← Nat.add_assoc]; exact bv_ofNat_add _ 8
      have f : MemEqOutside [(0xfffdb0+8*i, 0xfffdb0+8*(i+1))] u t := by
        rw [Nat.mul_succ, ← Nat.add_assoc]
        apply region u _ .x9 u9 (len:=8) (by omega)
        intro kv hk; simp only [clearV.res, List.mem_singleton] at hk; exact ⟨0, by decide, hk ▸ rfl⟩
      have st : Steps im s (1+3*(i+1)) (1+3*(i+1)) t := by
        rw [Nat.mul_succ, ← Nat.add_assoc]; exact su.trans ut
      refine ⟨t, st, ?_, dn, u10, ?_, merge fu f (by omega) (by omega)⟩
      · change (if (u.getReg .x9 + 8#64 != u.getReg .x10) then 0x1000#64 else 0x100c#64) +
          (pcT + 72#64 - 0x1000#64) = _
        simp only [dn, u10, bne_iff_ne, ne_eq, ← BitVec.toNat_inj]
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
        split_ifs <;> first | bv_omega | omega
      · intro j hj
        by_cases eq : j = i
        · subst j
          simp only [t, SymState.toState_getMem, clearV.res, memEval, Addr.eval, E.eval, u9, BitVec.add_zero, if_true]; rfl
        · exact (read_away f (by omega) (.inl (by omega))).trans (wu j (by omega))
  obtain ⟨t, st, tp, _, _, wt, ft⟩ := run 74 le_rfl
  refine ⟨t, st, tp, ?_, ft⟩
  intro j hj
  rw [List.length_replicate] at hj
  rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
  exact wt j (by omega)

def vix (i : Nat) : Nat := if i < 10 then i else if i < 41 then 9 else i-31
def divCost (i : Nat) := if i+1 < 10 then 7 else if i+1 < 41 then 6 else 8
def divBill : Nat → Nat
  | 0 => 0
  | i+1 => divBill i + divCost i

theorem vcell : ∀ i < 43, divCells.getD i 0 = vdivCells.getD (vix i) 0 := by decide +kernel
theorem divBill_eq : divBill 43 = 273 := by decide +kernel

structure Dregs (s : MachineState) (i : Nat) : Prop where
  src : s.getReg .x8 = W (0xfffe88 + 4*vix i)
  dst : s.getReg .x9 = W (0xfff7c0 + 16*i)
  stop : s.getReg .x10 = W 0xfffa70
  lo : s.getReg .x11 = W 0xfff860
  hi : s.getReg .x12 = W 0xfffa50

theorem divNext {pcM : Word} (hc : CodeAt im pcM vhead18) (hi : i < 43)
    (hp : s.pc = if i+1 < 10 then pcM + 48#64 else pcM + 44#64)
    (hx : s.getReg .x8 = W (0xfffe88 + 4*vix i))
    (hd : s.getReg .x9 = W (0xfff7c0 + 16*(i+1)))
    (he : s.getReg .x10 = W 0xfffa70) (hl : s.getReg .x11 = W 0xfff860)
    (hh : s.getReg .x12 = W 0xfffa50) :
    ∃ t, Steps im s (divCost i - 5) (divCost i - 5) t ∧
      t.pc = (if i+1 < 43 then pcM + 24#64 else pcM + 56#64) ∧ Dregs t (i+1) ∧
      ∀ q, t.getMem q = s.getMem q := by
  have adv : ∀ u : MachineState, u.pc = pcM + 48#64 →
      u.getReg .x8 = W (0xfffe88 + 4*vix i) →
      u.getReg .x9 = W (0xfff7c0+16*(i+1)) → u.getReg .x10 = W 0xfffa70 →
      u.getReg .x11 = W 0xfff860 → u.getReg .x12 = W 0xfffa50 →
      vix (i+1) = vix i + 1 →
      ∃ t, Steps im u 2 2 t ∧ t.pc = (if i+1 < 43 then pcM + 24#64 else pcM + 56#64) ∧
        Dregs t (i+1) ∧ ∀ q, t.getMem q = u.getMem q := by
    intro u up u8 u9 u10 u11 u12 shift
    have hcA : CodeAt im (pcM + 48#64) ((vhead18.drop 12).take 2) := CodeAt.sub hc 12 2 (by decide)
    have go := symRun_reloc advV rfl hcA u up trivial
    let pt := advV.res.pc.eval u + (pcM + 48#64 - 0x1000#64)
    let t := advV.res.st.toState u pt
    refine ⟨t, go, ?_, ⟨?_, u9, u10, u11, u12⟩, fun _ => rfl⟩
    · change (if u.getReg .x9 != u.getReg .x10 then 0xfe8#64 else 0x1008#64) +
        (pcM + 48#64 - 0x1000#64) = _
      simp only [u9, u10, bne_iff_ne, ne_eq, ← BitVec.toNat_inj]
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
      split_ifs <;> first | bv_omega | omega
    · change u.getReg .x8 + 4#64 = _
      rw [u8, shift, Nat.mul_succ, ← Nat.add_assoc]; exact bv_ofNat_add _ 4
  unfold divCost
  split
  next h =>
    rw [if_pos h] at hp
    exact adv s hp hx hd he hl hh (by unfold vix; split_ifs <;> omega)
  next h =>
    rw [if_neg h] at hp
    have hcT : CodeAt im (pcM + 44#64) ((vhead18.drop 11).take 1) := CodeAt.sub hc 11 1 (by decide)
    have su := symRun_reloc testV rfl hcT s hp trivial
    let pu := testV.res.pc.eval s + (pcM + 44#64 - 0x1000#64)
    let u := testV.res.st.toState s pu
    have up : u.pc = if i+1 < 41 then pcM + 24#64 else pcM + 48#64 := by
      change (if BitVec.ult (s.getReg .x9) (s.getReg .x12) then 0xfec#64 else 0x1004#64) +
        (pcM + 44#64 - 0x1000#64) = _
      rw [hd, hh, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
      simp only [decide_eq_true_eq]
      split_ifs <;> first | bv_omega | omega
    split
    next h' =>
      rw [if_pos h'] at up
      rw [if_pos (by omega : i+1 < 43)]
      refine ⟨u, su, up, ⟨?_, hd, he, hl, hh⟩, fun _ => rfl⟩
      rw [show vix (i+1) = vix i by unfold vix; split_ifs <;> omega]
      exact hx
    next h' =>
      rw [if_neg h'] at up
      obtain ⟨t, ut, tp, rt, mt⟩ := adv u up hx hd he hl hh (by unfold vix; split_ifs <;> omega)
      exact ⟨t, su.trans ut, tp, rt, fun q => mt q⟩

def DivRows (s : MachineState) (i : Nat) : Prop :=
  ∀ j < i, s.getMem (W (0xfff7c0+16*j)) = (divCells.getD j 0).zeroExtend 64 ∧
    s.getMem (W (0xfff7c0+16*j+8)) = 0

theorem divBody {pcM : Word} (hc : CodeAt im pcM vhead18) (hi : i < 43)
    (hp : s.pc = pcM + 24#64) (r : Dregs s i) (w : DivRows s i)
    (ld : DataAt (serial vdivCells) 0xfffe90 s) :
    ∃ t, Steps im s (divCost i) (divCost i) t ∧
      t.pc = (if i+1 < 43 then pcM + 24#64 else pcM + 56#64) ∧ Dregs t (i+1) ∧ DivRows t (i+1) ∧
      MemEqOutside [(0xfff7c0+16*i, 0xfff7c0+16*(i+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hk : vix i < 12 := by unfold vix; split_ifs <;> omega
  have c := (serial_iff vdivCells (a:=0xfffe90) (by decide)
    (by rw [hvdiv]; decide) (by rw [hvdiv])).mp ld
  have val : read s (0xfffe90 + 4*vix i) = divCells.getD i 0 := by
    have idx : vix i < vdivCells.length := by rw [hvdiv]; exact hk
    rw [vcell i hi, c _ idx, List.getD_eq_getElem _ _ idx]
  have hf : fetch im s = some (.base (.LWU .x5 .x8 8#12)) :=
    (CodeAt.fetch_at hc 6 0x00846283#32 rfl s hp).trans rfl
  have a : s.getReg .x8 + 8#64 = W (0xfffe90+4*vix i) := by
    rw [r.src, show (8#64 : Word) = W 8 from rfl, W, W, W, bv_ofNat_add]; congr 1; omega
  have hv : accessValid (W (0xfffe90+4*vix i)) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setReg .x5 ((divCells.getD i 0).zeroExtend 64)).setPC (pcM + 28#64)
  have su : Steps im s 1 1 u := by
    refine Steps.step hf ?_ (Steps.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      show signExtend12 8#12 = 8#64 from rfl, a, hv, if_true, hp, u, ← val, read]
    have hpc' : pcM + 24#64 + 4 = pcM + 28#64 := by bv_omega
    rw [hpc']
  have u9 : u.getReg .x9 = W (0xfff7c0+16*i) := r.dst
  have hcDv : CodeAt im (pcM + 28#64) ((vhead18.drop 7).take 4) := CodeAt.sub hc 7 4 (by decide)
  have uv := symRun_reloc divV rfl hcDv u rfl (by
    simp only [Result.obligs, divV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u9, W]
    repeat' first | apply And.intro | apply safeWord <;> first | decide | omega)
  let pv := divV.res.pc.eval u + (pcM + 28#64 - 0x1000#64)
  let v := divV.res.st.toState u pv
  have dn : u.getReg .x9 + 16#64 = W (0xfff7c0+16*(i+1)) := by
    rw [u9, Nat.mul_succ, ← Nat.add_assoc]; exact bv_ofNat_add _ 16
  have vp : v.pc = if i+1 < 10 then pcM + 48#64 else pcM + 44#64 := by
    change (if BitVec.ult (u.getReg .x9 + 16#64) (s.getReg .x11) then 0x1014#64 else 0x1010#64) +
      (pcM + 28#64 - 0x1000#64) = _
    rw [dn, r.lo, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | bv_omega | omega
  have f : MemEqOutside [(0xfff7c0+16*i, 0xfff7c0+16*(i+1))] s v := by
    rw [Nat.mul_succ, ← Nat.add_assoc]
    change MemEqOutside _ u v
    apply region u _ .x9 u9 (len:=16) (by omega)
    intro kv hk'
    simp only [divV.res, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  obtain ⟨t, vt, tp, rt, mt⟩ := divNext hc hi vp r.src dn r.stop r.lo r.hi
  have st : Steps im s (divCost i) (divCost i) t := by
    have total := (su.trans uv).trans vt
    have n : 1 + divV.res.steps + (divCost i - 5) = divCost i := by
      change 1 + 4 + (divCost i - 5) = _; unfold divCost; split_ifs <;> decide
    change Steps im s (1 + divV.res.steps + (divCost i - 5)) (1 + divV.res.steps + (divCost i - 5)) t at total
    rwa [n] at total
  refine ⟨t, st, tp, rt, ?_, fun q hq => (mt q).trans (f q hq)⟩
  intro j hj
  rw [mt, mt]
  by_cases eq : j = i
  · subst j
    have ne : W (0xfff7c0+16*i) ≠ W (0xfff7c0+16*i+8) := by
      rw [ne_eq, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      omega
    have add : W (0xfff7c0+16*i) + 8#64 = W (0xfff7c0+16*i+8) := bv_ofNat_add _ 8
    simp only [v, SymState.toState_getMem, divV.res, memEval, Addr.eval, E.eval, u9, BitVec.add_zero,
      add, ne, Ne.symm ne, if_true, if_false]
    exact ⟨rfl, rfl⟩
  · rw [read_away f (by omega) (.inl (by omega)), read_away f (by omega) (.inl (by omega))]
    exact w j (by omega)

theorem divRun {pcM : Word} (hc : CodeAt im pcM vhead18) (hp : s.pc = pcM + 24#64) (r : Dregs s 0)
    (ld : DataAt (serial vdivCells) 0xfffe90 s) :
    ∃ t, Steps im s 273 273 t ∧ t.pc = pcM + 56#64 ∧ Dregs t 43 ∧ DataAt (part 17) 0xfff7c0 t ∧
      MemEqOutside [(0xfff7c0, 0xfffa70)] s t := by
  have run : ∀ i ≤ 43, ∃ t, Steps im s (divBill i) (divBill i) t ∧
      t.pc = (if i < 43 then pcM + 24#64 else pcM + 56#64) ∧ Dregs t i ∧ DivRows t i ∧
      MemEqOutside [(0xfff7c0, 0xfff7c0+16*i)] s t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨s, Steps.refl _, hp, r, fun _ h => by omega, fun _ _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, su, up, ru, wu, fu⟩ := ih (by omega)
      rw [if_pos (show i < 43 from hi)] at up
      have lu := keep ld fu (by rw [hvdivs]; decide) (.inr (by omega))
      obtain ⟨v, uv, vp, rv, wv, fv⟩ := divBody hc hi up ru wu lu
      exact ⟨v, su.trans uv, vp, rv, wv, merge fu fv (by omega) (by omega)⟩
  obtain ⟨t, st, tp, rt, wt, ft⟩ := run 43 le_rfl
  rw [divBill_eq] at st
  refine ⟨t, st, tp, rt, ?_, ft⟩
  intro j hj
  rw [hwide] at hj
  rw [div_value j (by omega)]
  obtain ⟨lo, high⟩ := wt (j/2) (by omega)
  split
  · rw [show 0xfff7c0+8*j = 0xfff7c0+16*(j/2) by omega]; exact lo
  · rw [show 0xfff7c0+8*j = 0xfff7c0+16*(j/2)+8 by omega]; exact high

theorem vinstall_split {pcM pcT : Word} (hM : CodeAt im pcM vhead18)
    (hJ : ∀ u : MachineState, u.pc = pcM + 68#64 → Steps im u 1 1 (u.setPC pcT))
    (hT : CodeAt im pcT vtail21)
    (hp : s.pc = pcM) (hx8 : s.getReg .x8 = W 0xfffe88) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (hz7b8 : s.getMem (W 0xfff7b8) = 0#64) (ld : DataAt vpackedPad 0xfffe88 s) :
    ∃ t, Steps im s 2743 2743 t ∧ t.pc = pcT + 84#64 ∧ DataAt layout 0xfff7b0 t ∧
      MemEqOutside [(0xfff7b0, 0x1000000)] s t := by
  unfold vpackedPad at ld
  obtain ⟨l, x⟩ := DpBoot.split_data (b := 0xfffe90) ld (by rw [hlimit]) (by rw [hlimit])
  obtain ⟨d, m⟩ := DpBoot.split_data (b := 0xfffec0) x (by rw [hvdivs]) (by rw [hvdivs])
  have hcH : CodeAt im pcM (vhead18.take 6) := by
    have h := CodeAt.sub hM 0 6 (by decide)
    rw [show pcM + BitVec.ofNat 64 (4*0) = pcM from BitVec.add_zero pcM] at h; exact h
  have su := symRun_reloc headV rfl hcH s hp (by
    simp only [Result.obligs, headV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx8, hx9]
    decide)
  let pu := headV.res.pc.eval s + (pcM - 0x1000#64)
  let u := headV.res.st.toState s pu
  have up : u.pc = pcM + 24#64 := by change 0x1018#64 + (pcM - 0x1000#64) = _; bv_omega
  have fu : MemEqOutside [(0xfff7b0, 0xfff7c0)] s u := by
    apply region s _ .x9 hx9 (len:=16) (by decide)
    intro kv hk
    simp only [headV.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    exact ⟨0, by decide, rfl⟩
  have top : DataAt (part 16) 0xfff7b0 u := by
    intro i hi
    rw [htop] at hi
    have h0 := l 0 (by rw [hlimit]; decide)
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · simp only [u, SymState.toState_getMem, headV.res, memEval, Addr.eval, E.eval, BinOp.eval, hx9, hx8, BitVec.add_zero, ↓reduceIte]
      exact h0
    · simp only [u, SymState.toState_getMem, headV.res, memEval, Addr.eval, E.eval, BinOp.eval, hx9, hx8, BitVec.add_zero]
      split_ifs with heq
      · exfalso; exact (by decide : W 0xfff7b0 ≠ W (0xfff7b0 + 8 * 1)) heq.symm
      · exact hz7b8
  have ru : Dregs u 0 := by
    constructor <;> simp only [u, SymState.toState_getReg, headV.res, RegFile.get,
      E.eval, BinOp.eval, hx9, hx8] <;> rfl
  obtain ⟨a, ua, ap, ra, divs, fa⟩ := divRun hM up ru
    (keep d fu (by rw [hvdivs]; decide) (.inr (by decide)))
  have hcSu : CodeAt im (pcM + 56#64) ((vhead18.drop 14).take 3) := CodeAt.sub hM 14 3 (by decide)
  have ab := symRun_reloc setupV rfl hcSu a ap trivial
  let pb := setupV.res.pc.eval a + (pcM + 56#64 - 0x1000#64)
  let b := setupV.res.st.toState a pb
  have bp : b.pc = pcM + 68#64 := by change 0x100c#64 + (pcM + 56#64 - 0x1000#64) = _; bv_omega
  have bj : Steps im b 1 1 (b.setPC pcT) := hJ b bp
  let b' := b.setPC pcT
  have hcE : CodeAt im pcT (vtail21.take 1) := by
    have h := CodeAt.sub hT 0 1 (by decide)
    rw [show pcT + BitVec.ofNat 64 (4*0) = pcT from BitVec.add_zero pcT] at h; exact h
  have bc := symRun_reloc endV rfl hcE b' rfl trivial
  let pc' := endV.res.pc.eval b' + (pcT - 0x1000#64)
  let c := endV.res.st.toState b' pc'
  have cp : c.pc = pcT + 4#64 := by change 0x1004#64 + (pcT - 0x1000#64) = _; bv_omega
  have rc : Fixed c 0 := by
    refine ⟨ra.dst, rfl, rfl, ?_⟩
    change a.getReg .x9 + 832#64 = _; rw [ra.dst]; rfl
  have fc : MemEqOutside [(0xfff7c0, 0xfffa70)] u c := fun q hq => fa q hq
  have mc := keep m (merge fu fc (by decide) (by decide)) (by rw [hstreamPad]; decide) (.inr (by decide))
  obtain ⟨e, ce, ep, e9, rowsE, fe⟩ := runRows hT cp rc ra.src mc
  obtain ⟨t, et, tp, zeros, ft⟩ := clearEnd hT ep e9
  have fct := merge fe ft (by decide) (by decide)
  have fvt := merge fc fct (by decide) (by decide)
  have zrows := keep rowsE ft (by rw [rows_len]; decide) (.inl (by rw [rows_len]))
  have zdivs := keep divs fct (by rw [hwide]; decide) (.inl (by rw [hwide]))
  have ztop := keep top fvt (by rw [htop]; decide) (.inl (by rw [htop]))
  have j := joinData zrows zeros (by rw [rows_len]) (by rw [rows_len])
  have k := joinData zdivs j (by rw [hwide]) (by rw [hwide])
  refine ⟨t, (((((su.trans ua).trans ab).trans bj).trans bc).trans ce).trans et, tp, ?_,
    merge fu fvt (by decide) (by decide)⟩
  have out := joinData ztop k (by rw [htop]) (by rw [htop])
  simpa only [rows, layout, List.append_assoc] using out

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open NttBoot Survive

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def vsgCompactPad : List Byte := masks ++ (CwGen.packet ++ Tail.vpackedPad)
def vsgEntry : List (BitVec 32) := [0x04410413#32]
def vsgHead : List (BitVec 32) := vsgEntry ++ (CwGen.coreCode76 ++ Tail.vhead18)
abbrev vsgTail : List (BitVec 32) := Tail.vtail21

theorem vsgCompactPad_len : vsgCompactPad.length = 728 := by
  rw [vsgCompactPad, List.length_append, List.length_append, masks_len, CwGen.packet_len, Tail.vlenPad]

theorem vsgHead_len : vsgHead.length = 94 := by
  rw [vsgHead, List.length_append, List.length_append, CwGen.coreCode76_len, Tail.vhead18_len]; rfl

theorem vsgTail_len : vsgTail.length = 21 := Tail.vtail21_len

shrincs_block vsgEntryBlk := symRun {} vsgEntry 0x1000#64 1

theorem vsg_install_split {im : Image} {pcH pcT : Word} {s : MachineState}
    (hcH : CodeAt im pcH vsgHead)
    (hJ : ∀ u : MachineState, u.pc = pcH + 376#64 → Steps im u 1 1 (u.setPC pcT))
    (hcT : CodeAt im pcT vsgTail)
    (hp : s.pc = pcH) (hsp : s.getReg .x2 = W 0xfffce4)
    (hzero : ∀ a : Word, a.toNat % 8 = 0 → 0xffcf80 ≤ a.toNat → a.toNat < 0xfff7c0 → s.getMem a = 0#64)
    (d : DataAt vsgCompactPad 0xfffd18 s) :
    ∃ t steps, steps ≤ 26135 ∧ Steps im s steps steps t ∧ t.pc = pcT + 84#64 ∧
      DataAt DpBoot.fixedTail 0xffcf70 t ∧
      MemEqOutside [(0xffcf70, 0x1000000)] s t := by
  have he : CodeAt im pcH vsgEntry := by
    have h := CodeAt.sub hcH 0 1 (by rw [vsgHead_len]; decide)
    rw [show pcH + BitVec.ofNat 64 (4 * 0) = pcH from BitVec.add_zero pcH] at h
    exact h
  have hcore : CodeAt im (pcH + 4#64) CwGen.coreCode76 := by
    have h := CodeAt.sub hcH 1 76 (by rw [vsgHead_len]; decide)
    have hs : (vsgHead.drop 1).take 76 = CwGen.coreCode76 := by decide +kernel
    rwa [hs] at h
  have hmid : CodeAt im (pcH + 308#64) Tail.vhead18 := by
    have h := CodeAt.sub hcH 77 17 (by rw [vsgHead_len])
    have hs : (vsgHead.drop 77).take 17 = Tail.vhead18 := by decide +kernel
    rwa [hs] at h
  rw [vsgCompactPad] at d
  obtain ⟨m, z⟩ := DpBoot.split_data (b := 0xfffd28) d (by rw [masks_len]) (by rw [masks_len])
  obtain ⟨x, y⟩ := DpBoot.split_data (b := 0xfffe88) z (by rw [CwGen.packet_len]) (by rw [CwGen.packet_len])
  have e1 := symRun_reloc vsgEntryBlk rfl he s hp trivial
  let p := vsgEntryBlk.res.pc.eval s + (pcH - 0x1000#64)
  let u := vsgEntryBlk.res.st.toState s p
  have up : u.pc = pcH + 4#64 := by change 0x1004#64 + (pcH - 0x1000#64) = _; bv_omega
  have u8 : u.getReg .x8 = W 0xfffd28 := by
    simp only [u, SymState.toState_getReg, vsgEntryBlk.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have um : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have m' : DataAt (part 6) (0xfffd28 - 16) u := fun i hi => (um _).trans (m i hi)
  have x' : DataAt CwGen.packet 0xfffd28 u := fun i hi => (um _).trans (x i hi)
  have y' : DataAt Tail.vpackedPad 0xfffe88 u := fun i hi => (um _).trans (y i hi)
  have hblank : CwGen.Clean u 0xffcf80 := by
    intro i hi hlo hhi
    unfold RankBoot.read MachineState.getWord32
    rw [um]
    have ha : (alignToDword (W i)).toNat = i - i % 8 := by
      have := alignToDword_toNat (W i)
      rw [bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega)] at this; exact this
    have hz := hzero (alignToDword (W i)) (by omega) (by omega) (by omega)
    rw [hz]; simp [extractWord32]
  obtain ⟨t, st_c, hst_le, st, tp, tm, td, ft, tx8, tx9⟩ :=
    CwGen.cw_install_core76 hcore up (by decide) (by decide) (by decide) u8 hblank m' x'
  change DataAt masks 0xffcf70 t at tm
  rw [cw_ranks] at td
  have tp' : t.pc = pcH + 308#64 := by rw [tp]; bv_omega
  have ty := Tail.keep y' ft (by rw [Tail.vlenPad]; decide) (by right; decide)
  have hJ' : ∀ w : MachineState, w.pc = (pcH + 308#64) + 68#64 → Steps im w 1 1 (w.setPC pcT) := by
    intro w hw; exact hJ w (by rw [hw]; bv_omega)
  have htz7b8 : t.getMem (W 0xfff7b8) = 0#64 :=
    (ft (W 0xfff7b8) (by decide)).trans ((um _).trans (hzero (W 0xfff7b8) (by decide) (by decide) (by decide)))
  obtain ⟨v, tv, vp, vr, vf⟩ := Tail.vinstall_split hmid hJ' hcT tp' tx8 tx9 htz7b8 ty
  have vm := Tail.keep tm vf (by rw [masks_len]; decide) (by left; rw [masks_len]; decide)
  have vd := Tail.keep td vf (by rw [ranks_len]; decide) (by left; rw [ranks_len])
  rw [orig, show rest = Tail.layout from Tail.output_eq]
  have vxy := joinData vd vr (by rw [ranks_len]) (by rw [ranks_len])
  refine ⟨v, 1 + st_c + 2743, by omega, (e1.trans st).trans tv, vp,
    joinData vm vxy (by rw [masks_len]) (by rw [masks_len]), ?_⟩
  exact fun q hq => (Tail.merge ft vf (by decide) (by decide) q hq).trans (um q)

end ShrincsGolfCandidate.S2769.Machine.RankBoot
